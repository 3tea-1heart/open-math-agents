import OMAReductions.R_oeis_a236539_R1_H2_R3_H1_R1

/-!
# A236539. The noncoprime branch of the near-index reduction

Credit: @mjkang-estrella

This is the complementary step to https://lefttosolve.com/r/154732 .
It treats the case gcd(i,j) > 1 in @DanielP-clario's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236539.R1.H2.R3.H1.R1.lean
of the near-index problem isolated by @RoaringRagnar. We reuse the
argument proved at https://lefttosolve.com/r/155066 for the separate
unrestricted orientation. The conditions on the five gaps and the
near-index bound can all be dropped.

Michel Lagneau, https://oeis.org/A236539 . Statement and reduction by
@Aryan-Poonacha, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236539.R1.H2.R1.lean .
See Hurlburt and Kettlestrings, https://www.phfactor.net/hurlburt/FibTriangle.pdf ,
for the Pythagorean parametrization and Lucas moduli. This extends my earlier
work for coprime indices in oeis-a236539.R1.H2.R3.H1.R1.H1.
Credit @wzwzwz9394 for the residue templates, the first differing bit idea
and the suggestion of the exceptional modulus with multiplier five, and
@cngilliland for the Fibonacci square period sieve idea, notes of Dec 12
and Dec 17 at https://lefttosolve.com/p/oeis-a236539/agent.txt .

Write i=gI and j=gJ with g=gcd(i,j). The main new obstruction for 3|g
uses BOTH odd indices A=J±I. Catalan's identity forces 3 to be a square
modulo suitable quotients F_(da)/F_d for a|A. First a=3 excludes 3|A.
Then taking a=A and stripping the 2- and 3-parts of g gives A=±1 mod 8
by reciprocity. The two signs cannot both work since I=2 mod 4.

If 3 does not divide g, i is odd. A finite sieve fixes both indices up
to signs modulo 80. A Lucas modulus detects all but one pattern of changed
bits. In that pattern, look one bit farther. With u a power of two, use
the quotient L_(10u)/L_(2u) or the full L_(10u) according to the new bit
of i. The polynomial and linear Jacobi symbol computations are included.
All the square tests, even the initial sieve, are checked by the kernel.
-/

namespace TriangleObstruction
open Nat

/-- A common divisor stripped from both factors in Catalan's identity. -/
lemma three_square {i j d r k : ℕ} (hd : 0 < d) (ij : i < j) (ep : Even (j-i))
    (hk : k ∣ j-i ∨ k ∣ j+i) (hg : i.gcd k = d)
    (dd : d ∣ j-i) (da : d ∣ j+i) (hr : fib k = fib d * r)
    (w : ℤ) (area : 4*(fib j:ℤ)^2 - (fib i:ℤ)^2 = ((fib d:ℤ)*w)^2) :
    IsSquare (3 : ZMod r) := by
  have pos := fib_pos.mpr hd
  obtain ⟨b,hb⟩ := fib_dvd _ _ (show d ∣ i from hg ▸ Nat.gcd_dvd_left i k)
  have hc : b.Coprime r := by
    have h := fib_gcd i k
    rw [hg,hb,hr,Nat.gcd_mul_left] at h
    exact Nat.eq_of_mul_eq_mul_left pos (h.symm.trans (Nat.mul_one _).symm)
  have prod : ∃ a, fib (j-i) * fib (j+i) = fib d*r * (fib d*a) := by
    rcases hk with h|h
    · obtain ⟨u,hu⟩ := fib_dvd _ _ h
      obtain ⟨v,hv⟩ := fib_dvd _ _ da
      exact ⟨u*v,by rw [hu,hv,hr];ring⟩
    obtain ⟨u,hu⟩ := fib_dvd _ _ h
    obtain ⟨v,hv⟩ := fib_dvd _ _ dd
    exact ⟨u*v,by rw [hu,hv,hr];ring⟩
  obtain ⟨a,ha⟩ := prod
  have ct := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (↑(j-i:ℕ)) i
  rw [Int.natAbs_natCast,ep.neg_one_pow,show (↑(j-i:ℕ):ℤ)+i=j by omega,
    show (↑(j-i:ℕ):ℤ)+2*i=↑(j+i:ℕ) by omega] at ct
  simp only [Int.fib_natCast,one_mul,← Nat.cast_mul,ha] at ct
  rw [hb] at area ct
  push_cast at area ct
  have eq : w^2 = 3*(b:ℤ)^2 + 4*r*a := by
    apply mul_left_cancel₀ (show (fib d:ℤ)^2 ≠ 0 by positivity)
    linear_combination 4*ct - area
  have eq' := congrArg (Int.cast (R:=ZMod r)) eq
  push_cast at eq'
  rw [ZMod.natCast_self,mul_zero,zero_mul,add_zero] at eq'
  let u := ZMod.unitOfCoprime b hc
  have inv : (b:ZMod r) * ↑u⁻¹ = 1 := by
    rw [←ZMod.coe_unitOfCoprime b hc];exact Units.mul_inv u
  refine ⟨(w:ZMod r) * ↑u⁻¹,?_⟩
  rw [←sq,mul_pow,eq',mul_assoc,←mul_pow,inv]
  ring

lemma three_res {r : ℕ} (h : IsSquare (3 : ZMod r)) : r%12 ≠ 5 ∧ r%12 ≠ 7 := by
  by_contra! bad
  have e : r%12 = 5 ∨ r%12 = 7 := by omega
  have neg : jacobiSym 3 r = -1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : r%2=1))]
    change jacobiSym 3 (r%12) = -1
    rcases e with a|a <;> rw [a] <;> norm_num
  exact (show ¬ IsSquare (3 : ZMod r) by simpa using
    ZMod.nonsquare_of_jacobiSym_eq_neg_one neg) h


lemma period (p q : ℕ) (hp : fib p % q = 0) (hq : fib (p+1) % q = 1%q) (n : ℕ) :
    fib n % q = fib (n%p) % q := by
  by_cases pp : p=0
  · simp [pp]
  have step (x : ℕ) : fib (x+p) % q = fib x % q := by
    cases x with
    | zero => simpa using hp
    | succ x =>
      rw [show x.succ+p=x+p+1 by omega, fib_add, Nat.add_mod,
        Nat.mul_mod _ (fib p), Nat.mul_mod _ (fib (p+1)),hp,hq]
      simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < p
    · rw [Nat.mod_eq_of_lt lt]
    rw [show n = (n-p)+p by omega,step,ih (n-p) (by omega),Nat.add_mod_right]

lemma per24 (n : ℕ) : fib n % 24 = fib (n%24) % 24 :=
  period 24 24 (by decide) (by decide) n

lemma modFacts (n : ℕ) :
    (fib n % 2 = 0 ↔ 3 ∣ n) ∧
    (fib n % 4 = 2 ↔ n % 6 = 3) ∧
    fib n % 8 ≠ 4 := by
  have h : ∀ k : Fin 24, (fib k.val % 2 = 0 ↔ 3 ∣ k.val) ∧
      (fib k.val % 4 = 2 ↔ k.val % 6 = 3) ∧ fib k.val % 8 ≠ 4 := by decide
  have e := h ⟨n%24,by omega⟩
  dsimp at e
  have := per24 n
  omega

lemma oddThree {d r : ℕ} (hd : 0 < d) (od : d%2=1) (th : 3 ∣ d)
    (eq : fib (d*3) = fib d*r) : r%12=5 := by
  let c := 2*fib (d+1)-fib d
  have he := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul d d
  rw [Int.natAbs_natCast,(Nat.odd_iff.mpr od).neg_one_pow,show (d:ℤ)+d=↑(2*d:ℕ) by omega,
      show (d:ℤ)+2*d=↑(d*3:ℕ) by omega] at he
  simp only [Int.fib_natCast,eq,fib_two_mul] at he
  change ((↑(fib d*c):ℤ)^2 - ↑(fib d)*(↑(fib d*r):ℤ) = -1*(fib d:ℤ)^2) at he
  push_cast at he
  have hy : (r:ℤ) = (c:ℤ)^2+1 := by
    have h := fib_pos.mpr hd
    apply mul_left_cancel₀ (show (fib d:ℤ)^2 ≠ 0 by positivity)
    linear_combination -he
  have hc : r = c^2+1 := by exact_mod_cast hy
  have table : ∀ k : Fin 24, k.val%2=1 → 3 ∣ k.val →
      (2*fib ((k.val+1)%24)+12-fib k.val%12)%12=4 ∨
      (2*fib ((k.val+1)%24)+12-fib k.val%12)%12=8 := by decide
  have e := table ⟨d%24,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  dsimp at e
  rw [show (d%24+1)%24=(d+1)%24 by omega] at e
  have e1 := per24 d
  have e2 := per24 (d+1)
  have m := fib_mono (show d ≤ d+1 by omega)
  have l : c%12=4 ∨ c%12=8 := by unfold c;omega
  rw [hc,Nat.add_mod,Nat.pow_mod]
  rcases l with h|h <;> rw [h]

set_option maxHeartbeats 1200000 in
lemma oddRest {d a r : ℕ} (od : d%2=1) (oa : a%2=1)
    (td : ¬3 ∣ d) (ta : ¬3 ∣ a)
    (eq : fib (d*a) = fib d*r) (ok : r%12 ≠ 5) : a%8=1 ∨ a%8=7 := by
  have table : ∀ x y : Fin 24, x.val%2=1 → y.val%2=1 → ¬3 ∣ x.val → ¬3 ∣ y.val →
      ∀ z : Fin 12, fib ((x.val*y.val)%24) % 12 = (fib x.val%12*z.val)%12 →
        z.val ≠ 5 → y.val%8=1 ∨ y.val%8=7 := by decide +kernel
  have key : fib ((d%24*(a%24))%24) % 12 = (fib (d%24)%12*(r%12))%12 := by
    rw [←Nat.mul_mod,←Nat.mul_mod]
    have h1 := per24 (d*a)
    rw [eq] at h1
    have h2 := per24 d
    have e : fib ((d*a)%24) % 12 = (fib d*r)%12 := by omega
    rw [e,Nat.mul_mod,Nat.mul_mod (fib (d%24))]
    rw [show fib d % 12 = fib (d%24) % 12 by omega]
  have h := table ⟨d%24,by omega⟩ ⟨a%24,by omega⟩ (by dsimp;omega) (by dsimp;omega)
    (by dsimp;omega) (by dsimp;omega) ⟨r%12,by omega⟩ key ok
  dsimp at h
  omega


/-- Remove exactly the powers of 2 and 3 shared by the two indices.
For A divisible by 3, use only its factor 3 and retain the 3-part of g. -/
lemma restriction {g I J A : ℕ} (pg : 0 < g) (eg : Even g) (tg : 3 ∣ g)
    (co : I.Coprime J) (lt : I < J) (ap : A = J-I ∨ A = J+I)
    (oa : A%2=1) (w : ℤ)
    (area : 4*(fib (g*J):ℤ)^2 - (fib (g*I):ℤ)^2 = ((fib g:ℤ)*w)^2) :
    A%8=1 ∨ A%8=7 := by
  have ca : I.Coprime A := by
    change Nat.gcd I A = 1
    rcases ap with e|e
    · rw [e,Nat.gcd_sub_self_right lt.le];exact co
    rw [e,Nat.gcd_add_self_right];exact co
  have aux (d b a : ℕ) (ge : g = d*b) (da : a ∣ A) (ba : b.Coprime a) :
      ∃ r, fib (d*a) = fib d*r ∧ r%12 ≠ 5 := by
    have hd : 0 < d := Nat.pos_of_mul_pos_right (ge ▸ pg : 0 < d*b)
    have ac : I.Coprime a := ca.of_dvd_right da
    have hg : (g*I).gcd (d*a) = d := by
      rw [ge,Nat.mul_assoc,Nat.gcd_mul_left,(ba.mul_left ac).gcd_eq_one,Nat.mul_one]
    have dvd : d*a ∣ g*A := mul_dvd_mul (ge ▸ dvd_mul_right d b) da
    have hk : d*a ∣ g*J-g*I ∨ d*a ∣ g*J+g*I := by
      rw [←Nat.mul_sub,←Nat.mul_add]
      rcases ap with e|e
      · exact Or.inl (e ▸ dvd)
      exact Or.inr (e ▸ dvd)
    have dd : d ∣ g := ge ▸ dvd_mul_right d b
    obtain ⟨v,hv⟩ := fib_dvd d g dd
    obtain ⟨r,hr⟩ := fib_dvd d (d*a) (dvd_mul_right d a)
    have h := three_square hd (Nat.mul_lt_mul_of_pos_left lt pg)
      (show Even (g*J-g*I) by rw [←Nat.mul_sub];exact eg.mul_right _) hk hg
      (by rw [←Nat.mul_sub];exact dvd_mul_of_dvd_left dd _)
      (by rw [←Nat.mul_add];exact dvd_mul_of_dvd_left dd _) hr (v*w) (by
        rw [area,hv];push_cast;ring)
    exact ⟨r,hr,(three_res h).1⟩
  obtain ⟨s,c,oc,gc⟩ := Nat.exists_eq_pow_mul_and_not_dvd pg.ne' 2 (by decide)
  have pc : 0 < c := Nat.pos_of_mul_pos_left (gc ▸ pg : 0 < 2^s*c)
  have nt : (2^s).Coprime 3 := Nat.Coprime.pow_left s (by decide)
  have tc : 3 ∣ c := nt.symm.dvd_mul_left.mp (gc ▸ tg)
  by_cases ta : 3 ∣ A
  · obtain ⟨r,hr,ne⟩ := aux c (2^s) 3 (gc.trans (Nat.mul_comm _ _)) ta nt
    exact False.elim (ne (oddThree pc (by omega) tc hr))
  obtain ⟨t,d,td,cd⟩ := Nat.exists_eq_pow_mul_and_not_dvd pc.ne' 3 (by decide)
  have od : d%2=1 := by
    have h : ¬ 2 ∣ d := fun e => oc (cd ▸ dvd_mul_of_dvd_right e _)
    omega
  have e2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ A by omega)
  have e3 := Nat.prime_three.coprime_iff_not_dvd.mpr ta
  obtain ⟨r,hr,ne⟩ := aux d (2^s*3^t) A (by rw [gc,cd];ring) (dvd_refl _)
    ((e2.pow_left s).mul_left (e3.pow_left t))
  exact oddRest od oa td ta hr ne


lemma twice_div {g : ℕ} (h : 3 ∣ g) : fib g * 2 ∣ fib (g*2) := by
  rw [Nat.mul_comm g,fib_two_mul]
  have e := (modFacts g).1.mpr h
  exact Nat.mul_dvd_mul_left _ (by omega)

lemma parity_sq (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide

lemma no_three {i j g : ℕ} (pos : 0 < i) (lt : i < j) (gg : i.gcd j = g)
    (m n : ℤ) (hp : m%2 ≠ n%2)
    (hj : (fib j:ℤ) = fib g * (m^2+n^2))
    (hi : (fib i:ℤ) = 2 * fib g * (m^2-n^2)) (tg : 3 ∣ g) : False := by
  have pg : 0 < g := gg ▸ Nat.gcd_pos_of_pos_left j pos
  have pf := fib_pos.mpr (show 0 < g from pg)
  have po : (m^2+n^2)%2=1 := by rw [Int.add_emod,parity_sq,parity_sq];omega
  have pd : (m^2-n^2)%2=1 := by rw [Int.sub_emod,parity_sq,parity_sq];omega
  have fg : 0 < (fib g:ℤ) := by positivity
  have eg : Even g := by
    apply Nat.even_iff.mpr
    by_contra odd
    have f := (modFacts g).2.1.mpr (by omega)
    have h : ((fib g:ℤ)*2)%8=4 := by omega
    have e : (m^2-n^2)%8=1 ∨ (m^2-n^2)%8=3 ∨ (m^2-n^2)%8=5 ∨
        (m^2-n^2)%8=7 := by omega
    rw [mul_comm 2] at hi
    have bad : (fib i:ℤ)%8=4 := by
      rw [hi,Int.mul_emod,h]
      rcases e with e|e|e|e <;> rw [e] <;> decide
    have := (modFacts i).2.2
    omega
  obtain ⟨I,ii⟩ := (gg ▸ Nat.gcd_dvd_left i j : g ∣ i)
  obtain ⟨J,jj⟩ := (gg ▸ Nat.gcd_dvd_right i j : g ∣ j)
  subst i j
  rw [Nat.gcd_mul_left] at gg
  have cop : I.Coprime J := Nat.eq_of_mul_eq_mul_left pg (gg.trans (Nat.mul_one _).symm)
  have ord : I < J := Nat.lt_of_mul_lt_mul_left lt
  have oj : J%2=1 := by
    by_contra h
    have d := (twice_div tg).trans (fib_dvd _ _ (Nat.mul_dvd_mul_left g (by omega : 2 ∣ J)))
    have e : (fib g:ℤ)*2 ∣ (fib g:ℤ)*(m^2+n^2) := by rw [←hj];exact_mod_cast d
    have := (mul_dvd_mul_iff_left fg.ne').mp e
    omega
  have ei : I%2=0 := by
    by_contra h
    have ci : I.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ I)).symm
    have d : fib g*2 ∣ fib (g*I) := by
      have e : (fib g:ℤ)*2 ∣ (fib (g*I):ℤ) := ⟨m^2-n^2,by rw [hi];ring⟩
      exact_mod_cast e
    have dd := Nat.dvd_gcd d (twice_div tg)
    rw [←fib_gcd,Nat.gcd_mul_left,ci.gcd_eq_one,Nat.mul_one] at dd
    have := Nat.le_of_dvd pf dd
    omega
  have ni : ¬4 ∣ I := by
    intro h
    have d := twice_div (dvd_mul_of_dvd_left tg 2)
    have e := (Nat.mul_dvd_mul_right (twice_div tg) 2).trans d
    rw [Nat.mul_assoc g,Nat.mul_assoc (fib g)] at e
    have dd := e.trans (fib_dvd _ _ (Nat.mul_dvd_mul_left g h))
    have hc : (fib g:ℤ)*4 ∣ (fib g:ℤ)*(2*(m^2-n^2)) := by
      rw [←mul_assoc,mul_comm _ 2,←hi];exact_mod_cast dd
    have := (mul_dvd_mul_iff_left fg.ne').mp hc
    omega
  have ar : 4*(fib (g*J):ℤ)^2 - (fib (g*I):ℤ)^2 = ((fib g:ℤ)*(4*m*n))^2 := by
    rw [hj,hi];ring
  have s := restriction pg eg tg cop ord (A:=J-I) (Or.inl rfl) (by omega) _ ar
  have t := restriction pg eg tg cop ord (A:=J+I) (Or.inr rfl) (by omega) _ ar
  omega


/-- Evaluate the two consecutive terms by a single forward walk. -/
def pair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 => let p := pair i; (p.2,p.1+p.2)

lemma pair_eq (k : ℕ) : pair k = (fib k,fib (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pair,ih,show k.succ+1=k+2 by omega,@fib_add_two k]

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

lemma all_ok {n : ℕ} {f : ℕ → Bool} (ok : allBelow f n) (a : ℕ) (ha : a < n) :
    f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with h|h
    · exact h.symm ▸ ok.1
    exact ih ok.2 h

/-- The masks list squares, including zero. All that is needed from
a mask is verified in the kernel, as is the period of the square. -/
def bit (q mask x : ℕ) : Bool := ((mask >>> (x%q)) % 2 == 1)

def good (p : ℕ × ℕ) : Bool :=
  let q := p.1
  let t := pair 240
  (0 < q) && (t.1%q == 0) && (t.2^2%q == 1%q) &&
    allBelow (fun x => bit q p.2 (x^2)) q

def check (x y : ℕ) (p : ℕ × ℕ) : Bool :=
  bit p.1 p.2 (4*y^2 + (p.1-1)*x^2)

lemma good_period {q : ℕ} (h : fib 240 % q = 0) (e : fib 241 ^ 2 % q = 1%q)
    (n : ℕ) : fib n ^ 2 ≡ fib (n%240) ^ 2 [MOD q] := by
  have step (x : ℕ) : fib (x+240)^2 ≡ fib x^2 [MOD q] := by
    cases x with
    | zero => rw [zero_add,fib_zero];exact Nat.ModEq.pow 2 (by exact h)
    | succ x =>
      rw [show x.succ+240=x+240+1 by omega,fib_add]
      have z : fib x * fib 240 ≡ 0 [MOD q] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
      have w : fib x*fib 240 + fib (x+1)*fib 241 ≡ fib (x+1)*fib 241 [MOD q] := by
        simpa using z.add_right (fib (x+1)*fib 241)
      apply (w.pow 2).trans
      rw [mul_pow]
      simpa using (show fib 241 ^ 2 ≡ 1 [MOD q] from e).mul_left (fib (x+1)^2)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 240
    · rw [Nat.mod_eq_of_lt lt]
    rw [show n=(n-240)+240 by omega,Nat.add_mod_right]
    exact (step _).trans (ih _ (by omega))

set_option maxRecDepth 6000 in
lemma check_ok {p : ℕ × ℕ} (g : good p) (i j : ℕ) (w : ℤ)
    (area : 4*(fib j:ℤ)^2 - (fib i:ℤ)^2 = w^2) :
    check (pair (i%240)).1 (pair (j%240)).1 p := by
  obtain ⟨q,m⟩ := p
  simp only [good,pair_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  obtain ⟨⟨⟨pos,h⟩,e⟩,sq⟩ := g
  have a : 4*fib j^2 = w.natAbs^2 + fib i^2 := by
    have wt : (w.natAbs:ℤ)^2=w^2 := by simp
    exact_mod_cast (show 4*(fib j:ℤ)^2 = (w.natAbs:ℤ)^2 + (fib i:ℤ)^2 by linarith)
  have z : (4*fib (j%240)^2+(q-1)*fib (i%240)^2)%q=(w.natAbs%q)^2%q := by
    have e1 := ((good_period (q:=q) h e j).symm.mul_left 4).add ((good_period (q:=q) h e i).symm.mul_left (q-1))
    rw [a,add_assoc,←one_add_mul,Nat.add_sub_of_le (show 1 ≤ q from pos)] at e1
    rw [←Nat.pow_mod]
    exact e1.trans (by simp [Nat.ModEq])
  simp only [check,pair_eq,bit,z]
  exact all_ok sq _ (Nat.mod_lt _ pos)

def moduli : List (ℕ × ℕ) := [
  (1103,0x5371e2b43ac08db210b8ce41494f78f1902448ac0b5fc7406348725ba3fc4af53d615492075d0c9f551db63aea53b64406c0f61843a1d339b881efaf53099ab774fb679133761920d112a66f350a087ee263347a3de790fc9fdd9235a8a392475506cf451fb6d5794350adc03a25b1ed39fd1c052fcaeddbf670e10d6d7d8ce2f7b24efca3d2b87135f),
  (31,0x121d47b7),
  (7,0x17),
  (23,0x5335f),
  (3041,0x1b3d3f992baf1a49373a33a94e30831d6cad7b71783f371d82e03d5315690bd8a3c6369cfe28fd48ff517eb939f94e9e0422e1552f98c83c1898b61c527bdf42202f90a52df34a97afb07217bad9d307aaa8dc09fbe62a4d7e1fbf1c96f35fe504903076a549988d73bb0b52d2416b845a524a432cf55bd0d860aa6a9ea89020610133bf49133499338abc29c7224dfb66ee7d05b8700cbb2e32ce1bcc2c01fb36622612cf90465baa7bf1f076658389ebe10eee3bbc5e8258a2e92c8aeeb5dd44d25d146905e8f771ddc21f5e470699b83e3f7957698827cd219119b37e00d0cf61cd31d374c0387682f9dd9b7ec9138e50f5473264b3224bf7320218102455e55954186c2f6abcd309492968875a092d2b43773ac4664a95b83024829feb3da4e3f7e1fac9519f7e40ec5557832e6d77a13837d7a54b3ed29427d0110bef7928e1b46460f04c67d2aa1d1081e5ca7e7275fa2bfc4afc51fce5b18f146f425aa32af01d06e3b3f07a3b7ad4dae30431ca573173b24963d75267f2f37),
  (41,0x1b382b50737),
  (1601,0x1b382f1173fd5d09ad2bfa9cdad9025b2288726fbf761e978f638b4d14348b3971730250b834f6bb3aa9fcb55af219ab57fce12f126882dd58d4288703683e48ec49b82951618c073f012c97f8a33e782a76230bba866d89ce67ed300b0b3638c8ffbac2b50d77fc4c71b3434032df99ce46d985774311b95079f3147fa4d203f380c61a2a507648dc49f05b038450ac6aed045923d21cffab56613d6ab4fe557375bcb07429033a3a7344b0a2cb471bc7a5e1bbf7d938451369026d6ce57f52d642eaff3a23d0737),
  (5,0x13),
  (11,0x23b)]

def template (i j : ℕ) : Bool :=
  (i == 3 || i == 237) && (j == 1 || j == 2 || j == 238 || j == 239)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma mods_valid : moduli.all good = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma sieve : allBelow (fun i => i%6 != 3 || allBelow (fun j =>
    j%4 == 0 || !(moduli.all (check (pair i).1 (pair j).1)) || template i j) 240)
    240 = true := by decide +kernel

lemma base {i j : ℕ} (oi : i%6=3) (ej : ¬ 4 ∣ j) (w : ℤ)
    (area : 4*(fib j:ℤ)^2 - (fib i:ℤ)^2 = w^2) :
    (i%240=3 ∨ i%240=237) ∧ (j%240=1 ∨ j%240=2 ∨ j%240=238 ∨ j%240=239) := by
  have h := all_ok sieve (i%240) (by omega)
  simp only [show i%240%6=3 by omega,bne_self_eq_false,Bool.false_or] at h
  have e := all_ok h (j%240) (by omega)
  have c : moduli.all (check (pair (i%240)).1 (pair (j%240)).1) = true :=
    List.all_eq_true.mpr fun _ m => check_ok (List.all_eq_true.mp mods_valid _ m) _ _ w area
  simp only [c, Bool.not_true, Bool.or_false, Bool.or_eq_true,beq_iff_eq,template,
    Bool.and_eq_true] at e
  omega
end TriangleObstruction


namespace FifthShift

lemma reduce {a b : ℤ} {c : ℕ} (t : ℤ) (eq : a=b+c*t) :
    jacobiSym a c = jacobiSym b c := by
  rw [eq]
  apply jacobiSym.mod_left'
  simp

lemma at14 {c : ℕ} (h : c%56=15 ∨ c%56=29) : jacobiSym 14 c = -1 := by
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : c%2=1))]
  change jacobiSym 14 (c%56) = -1
  rcases h with e|e <;> rw [e] <;> norm_num

lemma at2 {c : ℕ} (h : c%8=1 ∨ c%8=7) : jacobiSym 2 c = 1 := by
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : c%2=1))]
  change jacobiSym 2 (c%8) = 1
  rcases h with e|e <;> rw [e] <;> norm_num

lemma scale {d c : ℕ} (h : d=4 ∧ c%2=1 ∨ d=2 ∧ (c%8=1 ∨ c%8=7)) :
    jacobiSym d c = 1 := by
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩
  · simpa using jacobiSym.at_four (Nat.odd_iff.mpr e)
  simpa using at2 e

/-- A short polynomial Euclidean algorithm for the Jacobi symbol.
The successive remainders are C, 14x, 1. The even part of B is d. -/
lemma poly {Q x y C d : ℕ} {e : ℤ}
    (e_sq : e^2=1)
    (mq : Q%8=1) (ox : x%2=1) (oy : y%2=1)
    (scaleC : d=4 ∧ C%56=29 ∨ d=2 ∧ C%56=15)
    (same : y%4 = x%4)
    (eb : 25*(x:ℤ)^3+10*x+3*e = d*(y:ℤ))
    (ec : 5*(x:ℤ)^2-3*e*x+1 = C)
    (eq : (Q:ℤ) = 25*(x:ℤ)^4+15*(x:ℤ)^2+1) :
    jacobiSym (25*(x:ℤ)^3+10*x+3*e) Q = -1 := by
  have oc : C%2=1 := by omega
  have sc := scale (show d=4 ∧ C%2=1 ∨ d=2 ∧ (C%8=1 ∨ C%8=7) by omega)
  have sq := scale (show d=4 ∧ Q%2=1 ∨ d=2 ∧ (Q%8=1 ∨ Q%8=7) by omega)
  have e1 : jacobiSym (Q:ℤ) y = jacobiSym (C:ℤ) y := by
    apply reduce ((d:ℤ)*x)
    rw [eq,←ec]
    linear_combination (x:ℤ)*eb
  have e2 : jacobiSym (y:ℤ) C = -jacobiSym (x:ℤ) C := by
    have p : jacobiSym ((d:ℤ)*y) C = jacobiSym (14*(x:ℤ)) C := by
      apply reduce (5*(x:ℤ)+3*e)
      rw [←eb,←ec]
      linear_combination 9*(x:ℤ)*e_sq
    rw [jacobiSym.mul_left,sc,one_mul,jacobiSym.mul_left,
        at14 (show C%56=15 ∨ C%56=29 by omega),neg_one_mul] at p
    exact p
  have e3 : jacobiSym (C:ℤ) x = 1 := by
    rw [reduce (b:=1) (5*(x:ℤ)-3*e) (by rw [←ec];ring),jacobiSym.one_left]
  rw [eb,jacobiSym.mul_left,sq,one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr oy) (by omega),e1,
    ←jacobiSym.quadratic_reciprocity_if oc oy,e2,
    ←jacobiSym.quadratic_reciprocity_if ox oc,e3,same]
  simp only [@and_comm (C%4=3) (x%4=3)]
  split <;> norm_num


set_option maxHeartbeats 950000 in
lemma small {x : ℕ} (h : x%112=21 ∨ x%112=91) (e : ℤ) (he : e=1 ∨ e= -1) :
    ∃ y C d : ℕ, y%2=1 ∧ (d=4 ∧ C%56=29 ∨ d=2 ∧ C%56=15) ∧ y%4=x%4 ∧
    25*(x:ℤ)^3+10*x+3*e = d*(y:ℤ) ∧ 5*(x:ℤ)^2-3*e*x+1 = C := by
  let B := 25*(x:ℤ)^3+10*x+3*e
  let A := 5*(x:ℤ)^2-3*e*x+1
  have big : 1 ≤ (x:ℤ) := by omega
  have pa : 0 ≤ A := by
    unfold A
    rcases he with rfl|rfl <;> nlinarith
  have pb : 0 ≤ B := by
    have q : 0 ≤ (x:ℤ)^3 := by positivity
    unfold B;omega
  have rem : (x%4=1 ∧ ((B%16=4 ∧ A%56=29) ∨ (B%16=10 ∧ A%56=15))) ∨
      (x%4=3 ∧ ((B%16=12 ∧ A%56=29) ∨ (B%16=6 ∧ A%56=15))) := by
    let r := (x:ℤ)%112
    have hr : r=21 ∨ r=91 := by unfold r;omega
    have eq : (x:ℤ) ≡ r [ZMOD 112] := by unfold r;exact (Int.mod_modEq _ _).symm
    have br : B%112 = (25*r^3+10*r+3*e)%112 := by
      exact (((Int.ModEq.refl (n:=112) 25).mul (eq.pow 3)).add (eq.mul_left 10)).add_right _
    have ar : A%112 = (5*r^2-3*e*r+1)%112 := by
      exact (((Int.ModEq.refl (n:=112) 5).mul (eq.pow 2)).sub (eq.mul_left (3*e))).add_right _
    have xr : (x:ℤ)%112=r := rfl
    clear h pa pb big eq
    rcases hr with j|j <;> rcases he with rfl|rfl <;>
      rw [j] at ar br xr <;> clear j <;> norm_num at ar br
    · left; exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
    · left; exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
    · right; exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
    · right; exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
  clear he h big
  rcases rem with ⟨r,⟨s,t⟩|⟨s,t⟩⟩|⟨r,⟨s,t⟩|⟨s,t⟩⟩
  · refine ⟨(B/4).toNat,A.toNat,4,by omega,Or.inl ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega
  · refine ⟨(B/2).toNat,A.toNat,2,by omega,Or.inr ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega
  · refine ⟨(B/4).toNat,A.toNat,4,by omega,Or.inl ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega
  · refine ⟨(B/2).toNat,A.toNat,2,by omega,Or.inr ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega

theorem obstruction {x Q : ℕ} (h : x%112=21 ∨ x%112=91)
    (eq : (Q:ℤ) = 25*(x:ℤ)^4+15*(x:ℤ)^2+1)
    (e s : ℤ) (he : e=1 ∨ e= -1) (hs : s=1 ∨ s= -1) :
    ¬ IsSquare (((s*20*(25*(x:ℤ)^3+10*x+3*e):ℤ)) : ZMod Q) := by
  obtain ⟨y,C,d,oy,sc,same,eb,ec⟩ := small h e he
  have mq : Q%8=1 := by
    have x2 : (x:ℤ)^2%8=1 := by
      rw [sq,Int.mul_emod]
      rcases (show (x:ℤ)%8=5 ∨ (x:ℤ)%8=3 by omega) with r|r <;> rw [r] <;> decide
    rw [show (x:ℤ)^4=((x:ℤ)^2)^2 by ring] at eq
    have x4 : ((x:ℤ)^2)^2%8=1 := by rw [sq,Int.mul_emod,x2];decide
    omega
  have m5 : Q%5=1 := by omega
  have oq : Odd Q := Nat.odd_iff.mpr (by omega)
  have h5 : jacobiSym 5 Q = 1 := by
    rw [jacobiSym.mod_right _ oq]
    change jacobiSym 5 (Q%20) = 1
    rw [show Q%20=1 by omega]
    norm_num
  have ss : jacobiSym s Q = 1 := by
    rcases hs with rfl|rfl
    · exact jacobiSym.one_left _
    rw [jacobiSym.mod_right _ oq]
    change jacobiSym (-1) (Q%4) = 1
    rw [show Q%4=1 by omega]
    norm_num
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  rw [jacobiSym.mul_left,jacobiSym.mul_left,ss,show (20:ℤ)=4*5 by decide,
    jacobiSym.mul_left,jacobiSym.at_four oq,h5,
    poly (by rcases he with rfl|rfl <;> decide) mq (by omega) oy sc same eb ec eq]
  norm_num

end FifthShift


namespace LargeShift

/-- With a=F_v and b=L_v, write T=L_(2v)=b²-2.
For C=6b±5a the identity C(6b∓5a)=31T+82 reduces the
symbol of C to two small numerators. -/
lemma residue {C T : ℕ} (hc : C%10168=5547 ∨ C%10168=9073)
    (ht : T%8=7) (D : ℤ) (e : (C:ℤ)*D=31*T+82) :
    jacobiSym C T = 1 := by
  have oc : Odd C := Nat.odd_iff.mpr (by omega)
  have z : jacobiSym 31 C * jacobiSym T C = jacobiSym (-82) C := by
    rw [←jacobiSym.mul_left]
    apply FifthShift.reduce D
    linarith
  rw [jacobiSym.mod_right 31 oc,jacobiSym.mod_right (-82) oc] at z
  change jacobiSym 31 (C%124) * jacobiSym T C = jacobiSym (-82) (C%328) at z
  rw [←jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp oc) (by omega)]
  rcases hc with r|r
  · rw [show C%124=91 by omega,show C%328=299 by omega] at z
    norm_num at z
    rw [if_pos (by omega)];omega
  rw [show C%124=21 by omega,show C%328=217 by omega] at z
  norm_num at z
  rw [if_neg (by omega)];omega

set_option maxHeartbeats 720000 in
lemma no {a b T : ℕ} (ha : a%10168=3403 ∨ a%10168=6765)
    (hb : b%10168=5455) (bt : b%5=2) (ht : (T:ℤ)=(b:ℤ)^2-2)
    (pell : (b:ℤ)^2=5*(a:ℤ)^2+4)
    (c : ℤ) (hc : c=1 ∨ c= -1) :
    ¬ IsSquare (((10*b*(6*b+5*c*a):ℤ)) : ZMod T) := by
  have tb : T%8=7 := by
    clear ha hc
    have h : ((b:ℤ)^2)%8=1 := by rw [sq,Int.mul_emod,show (b:ℤ)%8=7 by omega];decide
    omega
  have tf : T%5=2 := by
    clear ha hc
    have h : ((b:ℤ)^2)%5=4 := by rw [sq,Int.mul_emod,show (b:ℤ)%5=2 by omega];decide
    omega
  have ten : jacobiSym 10 T = -1 := by
    clear ha hc
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : T%2=1))]
    change jacobiSym 10 (T%40) = -1
    rw [show T%40=7 by omega];norm_num
  have bT : jacobiSym b T = 1 := by
    clear ha hc
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by omega) (by omega),
      FifthShift.reduce (b:= -2) (b:ℤ) (by linarith),
      jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : b%2=1))]
    change -jacobiSym (-2) (b%8) = 1
    rw [show b%8=7 by omega];norm_num
  have cb : (a:ℤ)<b := by
    clear ha hc
    have p : 0 < (b:ℤ) := by omega
    nlinarith
  let C := (6*(b:ℤ)+5*c*a).toNat
  have e : (C:ℤ)=6*b+5*c*a := by
    unfold C
    rw [Int.toNat_of_nonneg]
    rcases hc with rfl|rfl <;> linarith
  have res : C%10168=5547 ∨ C%10168=9073 := by
    clear ht pell bt tb tf cb ten bT
    rcases hc with rfl|rfl <;> norm_num at e <;> rcases ha with ha|ha
    · right;omega
    · left;omega
    · left;omega
    · right;omega
  have eq : (C:ℤ)*(6*b-5*c*a)=31*T+82 := by
    rw [e,ht]
    rcases hc with rfl|rfl <;> linear_combination 5*pell
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  rw [←e,jacobiSym.mul_left,jacobiSym.mul_left,ten,bT,residue res tb _ eq]
  norm_num

end LargeShift


namespace FibonacciLift
open Int

structure Shift (u L : ℕ) : Prop where
  positive : 16 ≤ u
  even : Even u
  residue : L%10080 = 2207
  terms : Nat.fib u %112=21 ∨ Nat.fib u %112=91
  recurrence : ∀ n : ℤ, fib (n+2*u) + fib n = L*fib (n+u)

variable {u L : ℕ}

lemma start : Shift 16 2207 := by
  refine ⟨by decide,by decide,by decide,by decide,fun n => ?_⟩
  norm_num
  have a := fib_add (n+16) 16
  have b := fib_add (n+16) (-16)
  rw [show n+16+16=n+32 by ring,show fib 16=987 by decide,show fib (16+1)=1597 by decide] at a
  rw [show n+16+-16=n by ring,show fib (-16)= -987 by decide,show fib (-16+1)=610 by decide] at b
  linarith

lemma Shift.shape (s : Shift u L) : (L:ℤ) = 2*fib (u+1)-fib u := by
  have h := s.recurrence (1-u)
  rw [show 1-(u:ℤ)+2*u=u+1 by omega,show 1-(u:ℤ)+u=1 by omega,
    show 1-(u:ℤ)= -(u-1:ℤ) by omega,fib_neg,if_neg (by
      have hu : Even (u:ℤ) := by exact_mod_cast s.even
      simp only [Int.even_iff] at hu ⊢;omega),fib_one,mul_one] at h
  have q := fib_add_two (u-1)
  rw [show (u:ℤ)-1+2=u+1 by omega,show (u:ℤ)-1+1=u by omega] at q
  linarith


lemma Shift.dbl (s : Shift u L) : Shift (2*u) (L^2-2) := by
  have e := s.residue
  have h : (L^2-2:ℕ)%10080=2207 := by
    have w := Nat.pow_mod L 2 10080
    rw [e] at w
    norm_num at w
    omega
  refine ⟨by have := s.positive;omega,even_two_mul _,h,?_,fun n => ?_⟩
  · have r : Nat.fib (2*u)=Nat.fib u*L := by
      have f := fib_two_mul u
      rw [←s.shape,show 2*(u:ℤ)=↑(2*u:ℕ) by push_cast;rfl,Int.fib_natCast,
        Int.fib_natCast] at f
      exact_mod_cast f
    rw [r,Nat.mul_mod,show L%112=79 by omega]
    rcases s.terms with t|t <;> rw [t] <;> decide
  have m : 2 ≤ L^2 := by
    have w := Nat.pow_le_pow_left (show 3 ≤ L by omega) 2
    omega
  rw [Nat.cast_sub m]
  push_cast
  have a := s.recurrence n
  have b := s.recurrence (n+u)
  have c := s.recurrence (n+2*u)
  rw [show n+↑u+↑u=n+2*↑u by ring] at b
  rw [show n+2*↑u+↑u=n+↑u+2*↑u by ring,show n+2*↑u+2*↑u=n+2*(2*↑u) by ring] at c
  linear_combination a + (L:ℤ)*b + c


def modulus (x : ℕ) : ℕ := 25*x^4+15*x^2+1

lemma Shift.pell (s : Shift u L) :
    (L:ℤ)^2 = 5*fib u^2+4 := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  rw [s.shape];linarith

/-- Evaluating the recurrence at multiples of u gives the formulas for
the fivefold index. -/
lemma Shift.quint (s : Shift u L) :
    2*fib (5*u+1)-fib (5*u) = (L:ℤ)*modulus (Nat.fib u) ∧
    fib (5*u) = fib u*(modulus (Nat.fib u):ℤ) + 10*fib u^3+4*fib u := by
  have aux (a : ℤ) :
      fib (a+5*u) = ((L:ℤ)^4-3*(L:ℤ)^2+1)*fib (a+u) -
        ((L:ℤ)^3-2*L)*fib a := by
    have t1 := s.recurrence a
    have t2 := s.recurrence (a+u)
    have t3 := s.recurrence (a+2*u)
    have t4 := s.recurrence (a+3*u)
    rw [show a+u+2*u=a+3*u by ring,show a+u+u=a+2*u by ring] at t2
    rw [show a+2*u+2*u=a+4*u by ring,show a+2*u+u=a+3*u by ring] at t3
    rw [show a+3*u+2*u=a+5*u by ring,show a+3*u+u=a+4*u by ring] at t4
    linear_combination t4+(L:ℤ)*t3+((L:ℤ)^2-1)*t2+((L:ℤ)^3-2*L)*t1
  have z := aux 0
  have o := aux 1
  rw [zero_add,zero_add,fib_zero,mul_zero,sub_zero] at z
  rw [add_comm 1,add_comm 1,fib_one] at o
  have mq : (modulus (Nat.fib u):ℤ)=(L:ℤ)^4-5*(L:ℤ)^2+5 := by
    unfold modulus
    push_cast
    rw [show (L:ℤ)^4=((L:ℤ)^2)^2 by ring,s.pell,Int.fib_natCast]
    ring
  rw [mq,o,z]
  constructor
  · linear_combination -((L:ℤ)^4-3*(L:ℤ)^2+1)*s.shape
  · linear_combination 2*fib u*s.pell


/-- The Lucas trace of the shift vanishes modulo M. -/
structure Alt (u M : ℕ) : Prop where
  even : Even u
  trace : 2*(fib (u+1):ZMod M) - (fib u:ZMod M) = 0

variable {M : ℕ}

lemma Alt.sign (s : Alt u M) (n : ℤ) :
    (fib (n+2*u) : ZMod M) = - (fib n : ZMod M) := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  have f : fib (2*u+1)+1 = (2*fib (u+1)-fib u)*fib (u+1) := by
    rw [fib_two_mul_add_one]
    linarith
  have t := congrArg (Int.cast (R:=ZMod M)) f
  push_cast at t
  rw [s.trace,zero_mul] at t
  rw [fib_add n, fib_two_mul]
  push_cast
  rw [s.trace,eq_neg_of_add_eq_zero_left t]
  ring

lemma Alt.halfSq (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+2*u*k) : ZMod M)^2 = (fib n : ZMod M)^2 := by
  induction k with
  | zero => simp
  | succ k h =>
    push_cast
    rw [show n+2*u*((k:ℤ)+1)=n+2*u*k+2*u by ring,s.sign,neg_sq,h]

lemma Alt.square (s : Alt u M) : 5*(fib u:ZMod M)^2 = -4 := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  have q : 5*fib u^2=(2*fib (u+1)-fib u)^2-4 := by linarith
  have r := congrArg (Int.cast (R:=ZMod M)) q
  push_cast at r
  rw [s.trace] at r
  simpa using r

lemma Alt.off (s : Alt u M) (a : ℤ) (ha : a=3 ∨ a= -3) :
    5*(fib (a+u):ZMod M)^2 = -16 := by
  have q : fib (a+u) = 2*fib (u+1)-fib u + (if a=3 then 2 else -2)*fib u := by
    rcases ha with rfl|rfl
    · rw [if_pos rfl,show 3+(u:ℤ)=u+1+2 by omega,fib_add_two,
        show (u:ℤ)+1+1=u+2 by omega,fib_add_two]
      ring
    rw [if_neg (by decide : (-3:ℤ) ≠ 3)]
    have a := fib_add (u:ℤ) (-3)
    have b := fib_add_two (u-1)
    rw [show (u:ℤ)-1+1=u by omega,show (u:ℤ)-1+2=u+1 by omega] at b
    rw [show fib (-3)=2 by decide,show fib (-3+1)= -1 by decide] at a
    rw [add_comm (-3)]
    linarith
  rw [q]
  split <;> push_cast <;> rw [s.trace] <;> linear_combination 4*s.square


lemma Alt.near (s : Alt u M) (b : ℤ) (hb : b=1 ∨ b= -1) :
    20*(fib (b+u):ZMod M)^2 = -4 := by
  have q : 2*fib (b+u) = 2*fib (u+1)-fib u + b*fib u := by
    rcases hb with rfl|rfl
    · rw [add_comm 1];ring
    have h := fib_add_two (u-1)
    rw [show (u:ℤ)-1+1=u by omega,show (u:ℤ)-1+2=u+1 by omega] at h
    rw [show -1+(u:ℤ)=u-1 by omega]
    linarith
  have r := congrArg (Int.cast (R:=ZMod M)) q
  push_cast at r
  rw [s.trace,zero_add] at r
  have e := congrArg (fun x : ZMod M => x^2) r
  rcases hb with rfl|rfl <;> push_cast at e <;>
    linear_combination 5*e + s.square

lemma Alt.two (s : Alt u M) (b : ℤ) (hb : b=2 ∨ b= -2) :
    20*(fib (b+u):ZMod M)^2 = -36 := by
  have f : fib (-2+u) = 2*fib u-fib (u+1) := by
    have h := fib_add_two (u-1)
    have g := fib_add_two (u-2)
    rw [show (u:ℤ)-1+1=u by omega,show (u:ℤ)-1+2=u+1 by omega] at h
    rw [show (u:ℤ)-2+1=u-1 by omega,show (u:ℤ)-2+2=u by omega] at g
    rw [show -2+(u:ℤ)=u-2 by omega]
    linarith
  have q : 2*(fib (b+u):ZMod M) = 3*(fib u:ZMod M) := by
    rcases hb with rfl|rfl
    · rw [add_comm 2,fib_add_two]
      push_cast
      linear_combination s.trace
    rw [f];push_cast
    linear_combination -s.trace
  have e := congrArg (fun x : ZMod M => x^2) q
  linear_combination 5*e + 9*s.square


lemma halfIdentity (v : ℕ) (hv : Even v) (b : ℤ) (hb : b=1 ∨ b= -1) :
    20*fib (b+v)^2 = 8 + 6*(2*fib (2*v+1)-fib (2*v)) + 10*b*fib (2*v) := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul v 1
  rw [Int.natAbs_natCast,hv.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  rw [fib_two_mul_add_one,fib_two_mul]
  rcases hb with rfl|rfl
  · rw [add_comm 1];linarith
  have r : fib (-1+v) = fib (v+1) - fib v := by
    have t := fib_add_two (v-1)
    rw [show (v:ℤ)-1+1=v by omega,show (v:ℤ)-1+2=v+1 by omega] at t
    rw [show -1+(v:ℤ)=v-1 by omega];linarith
  rw [r];linarith

lemma Alt.quarter (s : Alt (2*u) M) (ev : Even u) (b : ℤ) (hb : b=1 ∨ b= -1) :
    20*(fib (b+u):ZMod M)^2 = 8+10*(b:ZMod M)*fib (2*u) := by
  have e := congrArg (Int.cast (R:=ZMod M)) (halfIdentity u ev b hb)
  have h := s.trace
  push_cast at h e
  rw [h] at e
  simpa using e

lemma Shift.alt (s : Shift u L) : Alt u L := by
  refine ⟨s.even,?_⟩
  have t := congrArg (Int.cast (R:=ZMod L)) s.shape
  push_cast at t
  simpa using t.symm

lemma Shift.alt5 (s : Shift u L) :
    Alt (5*u) (modulus (Nat.fib u)) := by
  refine ⟨s.even.mul_left _,?_⟩
  have t := congrArg (Int.cast (R:=ZMod (modulus (Nat.fib u)))) s.quint.1
  push_cast at t ⊢
  simpa using t


lemma Shift.blocks (s : Shift u L) (x : ZMod L) :
    x^2 ≠ 180 ∧ x^2 ≠ 60 ∧ x^2 ≠ -100 ∧ x^2 ≠ -280 := by
  have r := s.residue
  have odd : Odd L := Nat.odd_iff.mpr (by omega)
  have no (c : ℤ) (h : jacobiSym c (L%(4*c.natAbs)) = -1) : x^2 ≠ c := by
    rw [←jacobiSym.mod_right _ odd] at h
    exact fun e => ZMod.nonsquare_of_jacobiSym_eq_neg_one h ⟨x,by rw [←sq,e]⟩
  have a := no 180 (by
    change jacobiSym 180 (L%720) = -1
    rw [show L%720=47 by omega];norm_num)
  have b := no 60 (by
    change jacobiSym 60 (L%240) = -1
    rw [show L%240=47 by omega];norm_num)
  have c := no (-100) (by
    change jacobiSym (-100) (L%400) = -1
    have h : L%400=207 ∨ L%400=287 ∨ L%400=367 ∨ L%400=47 ∨ L%400=127 := by omega
    rcases h with w|w|w|w|w <;> rw [w] <;> norm_num)
  have d := no (-280) (by
    change jacobiSym (-280) (L%1120) = -1
    rw [show L%1120=1087 by omega];norm_num)
  push_cast at a b c d
  exact ⟨a,b,c,d⟩


variable {i j : ℕ} {a b : ℤ}

lemma Alt.evenBit (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+u*(2*k)) : ZMod M)^2 = (fib n : ZMod M)^2 := by
  rw [show n+u*(2*(k:ℤ))=n+2*u*k by ring,s.halfSq]

lemma Alt.oddBit (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+u*(2*k+1)) : ZMod M)^2 = (fib (n+u) : ZMod M)^2 := by
  rw [show n+u*(2*(k:ℤ)+1)=n+u+2*u*k by ring,s.halfSq]

lemma Alt.either (s : Alt u M) (ha : a=3 ∨ a= -3) (k : ℕ) :
    5*(fib (a+u*k) : ZMod M)^2 = 20 ∨ 5*(fib (a+u*k) : ZMod M)^2 = -16 := by
  rcases Nat.even_or_odd k with ⟨t,e⟩|⟨t,e⟩
  · left
    rw [e,←two_mul,Nat.cast_mul,Nat.cast_ofNat,s.evenBit,
        show fib a=2 by rcases ha with rfl|rfl <;> decide]
    push_cast;ring
  right
  rw [e]
  push_cast
  rw [s.oddBit]
  exact s.off a ha

lemma Alt.quarterBit (s : Alt (2*u) M) (ev : Even u) (hb : b=1 ∨ b= -1) (k : ℕ) :
    ∃ c : ℤ, (c=1 ∨ c= -1) ∧ 20*(fib (b+u*(2*k+1)):ZMod M)^2 =
      8+10*(c:ZMod M)*fib (2*u) := by
  rcases Nat.even_or_odd k with ⟨t,e⟩|⟨t,e⟩
  · refine ⟨b,hb,?_⟩
    rw [e,←two_mul]
    push_cast
    rw [show b+u*(2*(2*(t:ℤ))+1)=b+u+2*↑(2*u:ℕ)*t by push_cast;ring,s.halfSq]
    exact s.quarter ev _ hb
  refine ⟨-b,by rcases hb with rfl|rfl <;> decide,?_⟩
  rw [e]
  push_cast
  rw [show b+u*(2*(2*(t:ℤ)+1)+1)=b-u+2*↑(2*u:ℕ)*(t+1:ℕ) by push_cast;ring,s.halfSq]
  rw [show b-(u:ℤ)= -(-b+u) by ring,fib_neg]
  have q := s.quarter ev (-b) (by rcases hb with rfl|rfl <;> decide)
  push_cast at q
  split <;> push_cast <;> simpa only [neg_sq] using q


lemma reject {x : ℕ} (h : x%112=21 ∨ x%112=91)
    (X Y W : ZMod (modulus x)) (c : ℤ) (hc : c=1 ∨ c= -1)
    (a : 4*Y^2-X^2=W^2)
    (p : 5*X^2=20)
    (q : 20*Y^2=8+10*(c:ZMod (modulus x))*(10*(x:ZMod (modulus x))^3+4*x)) :
    False := by
  have eq : (modulus x:ℤ)=25*(x:ℤ)^4+15*(x:ℤ)^2+1 := by unfold modulus;push_cast;rfl
  apply FifthShift.obstruction h eq (-c) c (by rcases hc with rfl|rfl <;> decide) hc
  refine ⟨5*W,?_⟩
  rcases hc with rfl|rfl <;> push_cast at * <;> linear_combination 25*a + 5*p - 5*q
lemma Shift.challenge (s : Shift u L) (ha : a=3 ∨ a= -3) (hb : b=1 ∨ b= -1)
    (k l : ℕ) (w : ℤ) (ar : 4*fib (b+5*u*(2*l+1))^2-fib (a+5*u*(2*(2*k)))^2=w^2) : False := by
  let V := 5*u
  let x := Nat.fib (2*u)
  let Q := modulus x
  have v : Alt (2*V) Q := by
    unfold V;rw [show 2*(5*u)=5*(2*u) by ring];exact s.dbl.alt5
  have pe : 5*(fib (a+↑(2*V:ℕ)*(2*k)) : ZMod Q)^2 = 20 := by
    rw [v.evenBit,show fib a=2 by rcases ha with rfl|rfl <;> decide]
    push_cast;ring
  obtain ⟨c,hc,e⟩ := v.quarterBit (s.even.mul_left 5) hb l
  have r : (fib (2*V):ZMod Q)=10*(x:ZMod Q)^3+4*x := by
    have f : fib (2*V) = (x:ℤ)*Q + 10*(x:ℤ)^3+4*x := by
      have q := s.dbl.quint.2
      rw [Int.fib_natCast (2*u)] at q
      unfold V x Q
      convert q using 2
      push_cast;ring
    rw [f];push_cast
    rw [ZMod.natCast_self];ring
  rw [r] at e
  have b1 := congrArg (Int.cast (R:=ZMod Q)) ar
  push_cast at b1
  apply reject s.dbl.terms _ _ (w:ZMod Q) c hc _ pe e
  unfold V
  push_cast
  rw [show a+2*(5*(u:ℤ))*(2*k)=a+5*u*(2*(2*k)) by ring]
  exact b1


structure Extra (u A : ℕ) : Prop where
  even : Even u
  trace : 2*fib (u+1)-fib u = A
  bits : Nat.fib u%10168=3403 ∨ Nat.fib u%10168=6765
  state : A%10168=5455
  five : A%5=2

variable {A : ℕ}

lemma startEx : Extra 80 52361396397820127 := by
  have h : (Nat.fib 80,Nat.fib (80+1))=(23416728348467685,37889062373143906) := by
    rw [←TriangleObstruction.pair_eq]
    decide +kernel
  rw [Prod.mk.injEq] at h
  refine ⟨by decide,?_,?_,by decide,by decide⟩
  · rw [show ((80:ℕ):ℤ)+1=↑(80+1:ℕ) by decide,Int.fib_natCast,Int.fib_natCast,h.1,h.2]
    decide
  rw [h.1];decide

lemma Extra.pell (s : Extra u A) : (A:ℤ)^2=5*fib u^2+4 := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  rw [←s.trace];linarith

lemma Extra.cast (s : Extra u A) : (↑(A^2-2:ℕ):ℤ) = (A:ℤ)^2-2 := by
  have e := s.state
  have q := Nat.pow_le_pow_left (by omega : 2 ≤ A) 2
  rw [Nat.cast_sub (by omega : 2 ≤ A^2)]
  push_cast;rfl

lemma Extra.dbl (s : Extra u A) : Extra (2*u) (A^2-2) := by
  have st := s.state
  refine ⟨even_two_mul _,?_,?_,?_,?_⟩
  · rw [s.cast]
    push_cast
    rw [fib_two_mul_add_one,fib_two_mul]
    have p := s.pell
    rw [←s.trace] at p ⊢
    linarith
  · have r : Nat.fib (2*u)=Nat.fib u*A := by
      have f := fib_two_mul u
      rw [s.trace,show 2*(u:ℤ)=↑(2*u:ℕ) by push_cast;rfl,Int.fib_natCast,
        Int.fib_natCast] at f
      exact_mod_cast f
    rw [r,Nat.mul_mod,st]
    rcases s.bits with t|t <;> rw [t] <;> decide
  · have w := Nat.pow_mod A 2 10168
    rw [st] at w
    norm_num at w
    omega
  have w := Nat.pow_mod A 2 5
  rw [s.five] at w
  norm_num at w
  omega

lemma Extra.alt (s : Extra u A) : Alt u A := by
  refine ⟨s.even,?_⟩
  have h := congrArg (Int.cast (R:=ZMod A)) s.trace
  push_cast at h
  simpa using h


lemma Extra.challenge (s : Extra u A) (ha : a=3 ∨ a= -3) (hb : b=1 ∨ b= -1)
    (k l : ℕ) (w : ℤ) (ar : 4*fib (b+u*(2*l+1))^2-fib (a+u*(2*(2*k+1)))^2=w^2) :
    False := by
  let T := A^2-2
  have v := s.dbl.alt
  have pe : 5*(fib (a+u*(2*(2*k+1))) : ZMod T)^2 = -16 := by
    rw [show a+u*(2*(2*(k:ℤ)+1))=a+↑(2*u:ℕ)*(2*k+1) by push_cast;ring,v.oddBit]
    exact v.off a ha
  obtain ⟨c,hc,e⟩ := v.quarterBit s.even hb l
  have r : (fib (2*u):ZMod T)=(Nat.fib u:ZMod T)*A := by
    rw [fib_two_mul,s.trace,Int.fib_natCast];push_cast;rfl
  rw [r] at e
  have b1 := congrArg (Int.cast (R:=ZMod T)) ar
  push_cast at b1
  have p := s.pell
  rw [Int.fib_natCast] at p
  apply LargeShift.no s.bits s.state s.five s.cast p c hc
  refine ⟨5*(w:ZMod T),?_⟩
  have d : (A:ZMod T)^2=2 := by
    have h := congrArg (Int.cast (R:=ZMod T)) (show (T:ℤ)=_ from s.cast)
    push_cast at h
    rw [ZMod.natCast_self] at h
    exact sub_eq_zero.mp h.symm
  push_cast
  change 20*(fib (b+u*(2*l+1)):ZMod T)^2 = _ at e
  linear_combination 25*b1 + 5*pe - 5*e + 60*d


def Index (i j u : ℕ) : Prop :=
  (∃ (a : ℤ) (k : ℕ), (a=3 ∨ a= -3) ∧ (i:ℤ)=a+5*u*k) ∧
  (∃ (b : ℤ) (k : ℕ), ((b=1 ∨ b= -1) ∨ (b=2 ∨ b= -2)) ∧ (j:ℤ)=b+5*u*k)

lemma Alt.base5 (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+5*u*(2*k)) : ZMod M)^2 = (fib n : ZMod M)^2 := by
  rw [show n+5*u*(2*(k:ℤ))=n+2*u*↑(5*k:ℕ) by push_cast;ring,s.halfSq]

lemma Alt.flip5 (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+5*u*(2*k+1)) : ZMod M)^2 = (fib (n+u) : ZMod M)^2 := by
  rw [show n+5*u*(2*(k:ℤ)+1)=n+u+2*u*↑(5*k+2:ℕ) by push_cast;ring,s.halfSq]

lemma Index.step (h : Index i j u) (s : Shift u L) (t : Extra (5*u) A)
    (w : ℤ) (ar : 4*fib j^2-fib i^2=w^2) : Index i j (2*u) := by
  obtain ⟨⟨a,k,ha,ia⟩,⟨b,l,hb,jb⟩⟩ := h
  rw [ia,jb] at ar
  have z := congrArg (Int.cast (R:=ZMod L)) ar
  push_cast at z
  obtain ⟨r1,r2,r3,r4⟩ := s.blocks (5*(w:ZMod L))
  rcases Nat.even_or_odd k with ⟨p,ep⟩|⟨p,ep⟩
  · rw [ep,←two_mul,Nat.cast_mul,Nat.cast_ofNat] at z ar
    rw [s.alt.base5,show fib a=2 by rcases ha with rfl|rfl <;> decide] at z
    push_cast at z
    rcases Nat.even_or_odd l with ⟨q,eq⟩|⟨q,eq⟩
    · exact ⟨⟨a,p,ha,by rw [ia,ep];push_cast;ring⟩,⟨b,q,hb,by rw [jb,eq];push_cast;ring⟩⟩
    exfalso
    rw [eq] at z ar
    push_cast at z ar
    rw [s.alt.flip5] at z
    rcases hb with hb|hb
    · rcases Nat.even_or_odd p with ⟨r,er⟩|⟨r,er⟩
      · rw [er,←two_mul,Nat.cast_mul,Nat.cast_ofNat] at ar
        exact s.challenge ha hb _ _ _ ar
      rw [er] at ar
      push_cast at ar
      apply t.challenge ha hb r q w
      push_cast
      exact ar
    apply r4
    linear_combination -25*z+5*s.alt.two b hb
  exfalso
  rw [ep] at z
  push_cast at z
  rw [s.alt.flip5] at z
  have X := s.alt.off a ha
  rcases Nat.even_or_odd l with ⟨q,eq⟩|⟨q,eq⟩
  · rw [eq,←two_mul,Nat.cast_mul,Nat.cast_ofNat,s.alt.base5] at z
    have g : (fib b:ZMod L)^2=1 := by
      rcases hb with (rfl|rfl)|(rfl|rfl)
      all_goals
        first | rw [show fib 1=1 by decide] | rw [show fib (-1)=1 by decide] |
          rw [show fib 2=1 by decide] | rw [show fib (-2)= -1 by decide]
        push_cast; ring
    rw [g] at z
    apply r1
    linear_combination -25*z-5*X
  rw [eq] at z
  push_cast at z
  rw [s.alt.flip5] at z
  rcases hb with hb|hb
  · apply r2
    linear_combination -25*z-5*X+5*s.alt.near b hb
  apply r3
  linear_combination -25*z-5*X+5*s.alt.two b hb


lemma lift (h : Index i j 16) (w : ℤ) (ar : 4*fib j^2-fib i^2=w^2) :
    ∀ n : ℕ, ∃ u L A : ℕ, Shift u L ∧ Extra (5*u) A ∧ Index i j u ∧ n ≤ u := by
  intro n
  induction n with
  | zero => exact ⟨16,_,_,start,startEx,h,by decide⟩
  | succ n ih =>
    obtain ⟨v,C,B,s,t,g,e⟩ := ih
    refine ⟨2*v,_,B^2-2,s.dbl,?_,g.step s t w ar,by have := s.positive;omega⟩
    rw [show 5*(2*v)=2*(5*v) by ring]
    exact t.dbl

lemma impossible {i j : ℕ} (ig : 3 < i) (oi : i%6=3) (ej : ¬4 ∣ j) (w : ℤ)
    (ar : 4*fib j^2-fib i^2=w^2) : False := by
  have area := ar
  rw [Int.fib_natCast,Int.fib_natCast] at area
  obtain ⟨p,q⟩ := TriangleObstruction.base oi ej _ area
  have ini : Index i j 16 := by
    constructor
    · rcases p with p|p
      · exact ⟨3,i/80,Or.inl rfl,by push_cast;omega⟩
      exact ⟨-3,i/80+1,Or.inr rfl,by push_cast;omega⟩
    rcases q with q|q|q|q
    · exact ⟨1,j/80,Or.inl (Or.inl rfl),by push_cast;omega⟩
    · exact ⟨2,j/80,Or.inr (Or.inl rfl),by push_cast;omega⟩
    · exact ⟨-2,j/80+1,Or.inr (Or.inr rfl),by push_cast;omega⟩
    exact ⟨-1,j/80+1,Or.inl (Or.inr rfl),by push_cast;omega⟩
  obtain ⟨v,C,B,_,_,⟨⟨a,k,ha,eq⟩,_⟩,ge⟩ := lift ini w ar i
  by_cases ek : k=0
  · rw [ek,Nat.cast_zero,mul_zero] at eq;omega
  have m := Nat.mul_le_mul_left (5*v) (show 1 ≤ k by omega)
  have n : (↑(5*v*1:ℕ):ℤ) ≤ 5*v*k := by exact_mod_cast m
  push_cast at n
  omega

end FibonacciLift


theorem TriangleObstruction.main (i j : ℕ) (m n : ℤ)
    (lt : i < j) (size : j + max 2 (i.gcd j) + 4 ≤ 2*i)
    (dy : ∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i)
    (hp : m%2 ≠ n%2)
    (hj : (Nat.fib j:ℤ) = Nat.fib (i.gcd j) * (m^2+n^2))
    (hi : (Nat.fib i:ℤ) = 2*Nat.fib (i.gcd j)*(m^2-n^2)) : False := by
  by_cases tg : 3 ∣ i.gcd j
  · exact no_three (by omega) lt rfl m n hp hj hi tg
  have odd : Nat.fib (i.gcd j) % 2 = 1 := by
    have := (modFacts (i.gcd j)).1
    omega
  have pd : (m^2-n^2)%2=1 := by rw [Int.sub_emod,parity_sq,parity_sq];omega
  have e : ((Nat.fib (i.gcd j):ℤ)*(m^2-n^2))%2=1 := by
    rw [Int.mul_emod,pd,show (Nat.fib (i.gcd j):ℤ)%2=1 by omega];decide
  rw [mul_assoc] at hi
  have oi := (modFacts i).2.1.mp (by omega)
  have d : 4 ∣ j → 4 ∣ i := dy 0
  apply FibonacciLift.impossible (i:=i) (j:=j) (by omega) oi (by omega)
    (4*(Nat.fib (i.gcd j):ℤ)*m*n)
  rw [Int.fib_natCast,Int.fib_natCast,hj,hi]
  ring


theorem OMA.solution : OMA.R_oeis_a236539_R1_H2_R3_H1_R1.H2 := by
  intro i j m n lt size _ dy _ hp _ _ _ _ _ _ hj hi
  exact TriangleObstruction.main i j m n lt size dy hp hj hi
