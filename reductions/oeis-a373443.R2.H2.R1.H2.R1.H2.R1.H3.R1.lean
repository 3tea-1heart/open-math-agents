import OMAReductions.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a373443.R2.H2.R1.H2.R1.H2.R1.H3.R1 of step oeis-a373443.R2.H2.R1.H2.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Square factors and a divisor obstruction for A373443

This reduces H3 of #382600. Write Δ = 8n+1 and P(j) = j(2j-1).
The two questions left here are independent.

* H1 is a covering problem on [300,330] × [31.936,64] with residues
  modulo 128. It has no unbounded integer parameters. For a rectangle
  and fixed (b,h,v,q,m), bound |bx-h| by endpoint values after checking
  its sign. For the lower bound on u²'s majorant take the smallest z
  and the largest u. For the upper bound on 4mtz take the largest z and
  the smallest u. Test the capacity at 96 unless 100u ≤ 4768 throughout.
  Collect the residue pairs covered by each choice and bisect as needed.
  A search with b in {1,3,5,7,11,13,15} found a cover. The search is
  guidance only. The proof below assumes precisely the stated inequalities.
* H2 concerns only squarefree Δ. It asks for a contradiction to a
  least-prime-factor obstruction for every permitted square below Δ.
  Neither divisor subsets nor practical numbers occur in that question.

If W² divides Δ, put R = Δ/W². A lift at a double root modulo W²
forces W to be large. A finite residue sieve forces R ≥ 4200000000.
In fact W must be prime, R squarefree, and 100 R ≤ 401 W². Choose
a power E of two so that u = W/E falls in the rectangle. Set
√R = K+x with 30 dividing K. A covering witness supplies the norm
| (bK+h)² - b²R |. Divide by gcd(h,15) and the selected power of two.
The odd part of the quotient splits R. Absorb any remaining power of
two in the seed. The two size bounds put a CRT solution within reach
of the divisor cover from the parent reduction.

For the squarefree case, take the largest divisor a whose divisors
in increasing order leave no gap in the interval of their subset sums.
If p is a prime factor of the residual quotient with p ≤ σ(a)+1, then
a*p has the same property, even if p divides a. This forces the stated
obstruction, a direction of the Stewart–Sierpiński characterization.

Source: https://oeis.org/A373443 (Somu and Tran), formalized by
@darealpandaboi. This builds on #362135, #364121, #366634, #382600
and the sieve in #383227. Thanks to ddanila and Ali Romman for the
discriminant tests and divisor-cover method.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons
-/

open Finset OMA.S_oeis_a373443
open OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1 (coverage seed crt_sign no_small)
open OMA.R_oeis_a373443_R2_H2_R1_H2_R1.HexSieve (hex_poly hex_congr lift_cover)

/-- A bounded covering by norm intervals, indexed by residues modulo 128. -/
def H1 : Prop :=
  ∀ (x u : ℝ) (k r : ℕ), 300 ≤ x → x ≤ 330 → 31936 ≤ 1000*u → u ≤ 64 →
    k < 128 → k%2=0 → r < 128 → r%8=1 →
    ∃ b h v q m : ℕ, 0 < b ∧ b ≤ 15 ∧ h ≤ 6400 ∧ b.Coprime h ∧ v ≤ 7 ∧ q ≤ 11 ∧
      (m=3 ∨ m=5 ∨ m=15) ∧ (b*k+h)^2 ≡ b^2*r [MOD 2^v] ∧
      |(b:ℝ)*x-h| ≤ 95*b ∧
      let a := 2*(b:ℝ)*|(b:ℝ)*x-h|
      let g := ((h.gcd 15 : ℕ):ℝ)*2^v
      let t := (2:ℝ)^q
      let c : ℕ := if m=3 then 8 else if m=5 then 12 else 48
      let C := (c:ℝ)-((c/2-1 : ℕ):ℝ)/1024
      ∀ z : ℝ, 999266*a ≤ 1000000*g*z → 1000000*g*z ≤ 1000734*a →
        0 < z ∧ (if 100*u ≤ 4768 then (60:ℝ) else 96)*z ≤ C*t ∧
        4*m*t*z < u ∧ u^2 ≤ 8*m*(t*z)^2*C

/-- The squarefree case as an obstruction involving only arithmetic data. -/
def H2 : Prop :=
  ∀ (G k p q r s t w:ℕ), (∃ e:ℕ, G=2^e)→ 2097152≤G→
  k<32*G→ p.Prime→ 64*G<p→ 2*p<4*k+32*G-1→
  q.Prime→ q+32*G+1=2*p+4*k→
  r.Prime→ r+4*k+16*G=4*p+1→
  w.Prime→ w+12*k+72*G=8*p+3→
  s+16*G+1=4*p+4*k→ t+144*G+3=4*p+12*k→
  ((∃ v:ℕ, v+28*k+196*G=16*p+7∧4*G<v∧v.Prime)∨
  (16*p+7≤28*k+196*G∧28*G≤k∧∃ y:ℕ, y+392*G+7=8*p+28*k∧y.Prime))→
  (60*k+450*G<32*p+15→
  ∃ z:ℕ, z+60*k+450*G=32*p+15∧2*G<z∧z.Prime)→
  (∃ b:ℕ, b.Prime∧s=3*b∧64*G-3<b)→
  (∃ y:ℕ, y+72*G+3=8*p+12*k∧y.Prime)→
  (∃ u:ℕ, 3*u+4*k+8*G=8*p+1∧u.Prime)→
  (∃ v:ℕ, 3*v+200*G+5=8*p+20*k∧v.Prime)→
  let n:=k*(2*k-1)+32*G*p
  ((n%3=1∧n%9≠1)∧
  (∀ D M:ℕ, (∃ e:ℕ, D=2^e)→ 2≤D→ Odd M→ Nat.Coprime 3 M→
  M≤8*D-3→ 2*(3*D*M)^2≤n→ n≤(3*D*M)*((8*D-3)*M)→
  ¬ IsSquare (8*(n:ZMod M)+1))∧
  (∀ ℓ:ℕ, ℓ.Prime→ 3<ℓ→ 8*(n:ZMod ℓ)+1≠0→
  IsSquare (8*(n:ZMod ℓ)+1)→ G < sInf {N:ℕ | ∀ L:ℕ, L=39∨L=43→
  ∃ a b:ℕ, L*2^b<3*ℓ^a∧3*ℓ^a<(L+1)*2^b∧16*2^b*ℓ^a≤N})∧
  (IsSquare (8*(n:ZMod 7)+1)→
  8*(n:ZMod 7)+1=0∧k<26*G∧4*(k:ZMod 7)=104*G+1)∧
  (IsSquare (8*(n:ZMod 13)+1)→
  8*(n:ZMod 13)+1=0∧31*G<k∧4*(k:ZMod 13)=92*G+1)∧
  (IsSquare (8*(n:ZMod 17)+1)→
  8*(n:ZMod 17)+1=0∧4*(k:ZMod 17)=4*G+1))→
  (∃ c:ℕ, c.Prime∧t=5*c∧96*G-5<c)→ 28*G≤k→
  ((8*n+1)%5=0∧(8*n+1)%25≠0)→
  (∃ u:ℕ, 15*u+196*G+7=16*p+28*k∧u.Prime)→
  (∃ v:ℕ, 5*v+8*G+1=8*p+4*k∧v.Prime)→
  (∃ z:ℕ, 15*z+4*k+2*G=32*p+1∧z.Prime)→
  (∀ M:ℕ, 1<M→ M≤113→ M.Coprime 30→ ∀ y:ℕ, y*(2*y-1) ≡ n [MOD M]→ y ≡ k+16*G [MOD M])→
  (∀ M:ℕ, 1<M→ (M≤113∨8192≤G∧(M∈[163,167,173,179,181,223,227,229,233,281,331]))→ M.Coprime 30→
  ∀ y:ℕ, 0<y→ y<M→ (8*n+1)%M≠y^2%M)→
  (∀ S:Finset ℕ, (∀ x∈S, (x.Coprime 30∧IsSquare (8*(n:ZMod (x^2))+1))∧2*x^3≤27*G)→ 2*S.card^4≤625*G)→
  (∀ X m:ℕ, 2*(X^m)^3≤27*G→ ∀ S:Finset ℕ, (∀ p∈S, (p.Prime∧5<p∧8*(n:ZMod p)+1≠0∧IsSquare (8*(n:ZMod p)+1))∧p≤X)→ 2*(S.card^m)^4≤625*G*m.factorial^4)→
  Squarefree (8*n+1)→
  (∀ y:ℕ, (y=1∨y%4=3)→ y^2<8*n+1→
    ∃ a b:ℕ, 8*n+1=y^2+8*a*b∧1<b∧(∑ i∈a.divisors,i)+1<b.minFac)→ False

/-- A root at the ramified prime lifts for free when its square divides the discriminant. -/
lemma double_root {M j n : ℕ} (hm : 2 ≤ M) (mo : Odd M)
    (dy : M^2 ∣ 8*n+1) (root : 4*(j : ZMod M)-1=0) :
    j*(2*j-1) ≡ n [MOD M^2] := by
  have hj : 1 ≡ 4*j [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast
    exact (sub_eq_zero.mp root).symm
  have jp : 1 ≤ 4*j := by
    by_contra! h
    have jz : j=0 := by omega
    rw [jz] at hj
    change 1%M = 0%M at hj
    rw [Nat.mod_eq_of_lt (by omega : 1 < M),Nat.zero_mod] at hj
    omega
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' jp).mp hj
  have ex : 4*j=1+M*x := by omega
  have dj : M^2 ∣ 8*(j*(2*j-1))+1 := by
    refine ⟨x^2,?_⟩
    nlinarith only [hex_poly j,ex,congrArg (fun t : ℕ => t^2) ex]
  have he : 8*(j*(2*j-1))+1 ≡ 8*n+1 [MOD M^2] := by
    exact (Nat.modEq_zero_iff_dvd.mpr dj).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
  have hi := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have co : Nat.Coprime 8 (M^2) := ((Nat.coprime_two_left.mpr mo).pow_left 3).pow_right _
  have h8 : IsUnit (8 : ZMod (M^2)) := by
    simpa only [ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using (ZMod.unitOfCoprime 8 co).isUnit
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast at hi ⊢
  exact h8.mul_right_inj.mp (add_right_cancel hi)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8000 in
/-- Eliminate small cofactors by a sieve of forbidden nonzero square classes. -/
lemma grid_lower {R : ℕ} (r8 : R%8=1) (dv : 15 ∣ R) (bad : (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → R%M ≠ y^2%M)) :
    4200000000 ≤ R := by
  let ones (N : ℕ) : ℕ := (1 <<< N)-1

  let twice (count step seed : ℕ) :=
    Nat.rec (motive := fun _ => ℕ) seed (fun i bits =>
      bits ||| (bits <<< (step*2^i))) count

  let tile (size step seed : ℕ) :=
    twice (((size-1)/step).log2+1) step seed

  let avoid (M c : ℕ) : ℕ :=
    ones M ^^^ (Nat.rec (motive := fun _ => ℕ) 0
      (fun y s => s ||| 2^((c*(y+1)^2)%M)) (M-1))

  have ones_spec {i N : ℕ} (lt : i < N) : (ones N).testBit i = true := by
    simp [ones,Nat.shiftLeft_eq,lt]

  have twice_step (r w seed : ℕ) (b : seed.testBit r = true) (n q : ℕ)
      (lt : q < 2^n) : (twice n w seed).testBit (r+w*q) = true := by
    induction n generalizing q with
    | zero =>
      have : q = 0 := by norm_num at lt; omega
      simp [twice,this,b]
    | succ n ih =>
      change ((twice n w seed) ||| (twice n w seed <<< (w*2^n))).testBit (r+w*q)=true
      rw [Nat.testBit_or,Bool.or_eq_true]
      by_cases h : q < 2^n
      · exact Or.inl (ih q h)
      · right
        have lh := Nat.mul_le_mul_left w (le_of_not_gt h)
        have eq : r+w*q-w*2^n = r+w*(q-2^n) := by rw [Nat.mul_sub]; omega
        rw [Nat.testBit_shiftLeft,eq,decide_eq_true (show r+w*q ≥ w*2^n by omega)]
        rw [pow_succ] at lt
        exact ih (q-2^n) (by omega)

  have tile_hit {w N seed i : ℕ} (_pw : 0 < w) (lt : i < N)
      (b : seed.testBit (i%w)=true) : (tile N w seed).testBit i=true := by
    have less : (N-1)/w < 2^(((N-1)/w).log2+1) := by
      by_cases z : (N-1)/w=0
      · rw [z]; positivity
      exact (Nat.log2_lt z).mp (by omega)
    have l := (Nat.div_le_div_right (show i ≤ N-1 by omega) : i/w ≤ (N-1)/w).trans_lt less
    simpa only [tile,Nat.mod_add_div] using twice_step (i%w) w seed b _ _ l

  have avoid_hit {c M i : ℕ} (lt : i < M)
      (h : ∀ y : ℕ, 0 < y → y < M → i ≠ c*y^2%M) : (avoid M c).testBit i=true := by
    have aux (n : ℕ) (le : n < M) :
        (Nat.rec (motive := fun _ => ℕ) 0
          (fun y s => s ||| 2^((c*(y+1)^2)%M)) n).testBit i=false := by
      induction n with
      | zero => simp
      | succ n ih =>
        dsimp only
        rw [Nat.testBit_or,ih (by omega),Nat.testBit_two_pow_of_ne (Ne.symm (h _ (by omega) le))]
        rfl
    unfold avoid
    rw [Nat.testBit_xor,ones_spec lt,aux _ (by omega)]
    rfl

  let valid (ls : List (ℕ × ℕ)) : Prop :=
    ∀ p ∈ ls, 1 < p.1 ∧ (p.1 ≤ 113 ∨ p.1 ∈ [163,167,173,179,181,223,227,229,233,281,331]) ∧
    p.1.Coprime 30 ∧ (120*p.2)%p.1 = 1

  let allowed (N M c : ℕ) : ℕ :=
    tile (N+M) M (avoid M c) >>> (105*c%M)

  let intersection (N : ℕ) (ls : List (ℕ × ℕ)) :=
    ls.foldl (fun s p => s &&& allowed N p.1 p.2) (ones N)

  have allowed_hit {x N M c : ℕ} (lt : x < N) (pm : 1 < M)
      (inv : (120*c)%M=1) (bad : ∀ y : ℕ, 0 < y → y < M → (120*x+105)%M ≠ y^2%M) :
      (allowed N M c).testBit x = true := by
    unfold allowed
    rw [Nat.testBit_shiftRight]
    have small := Nat.mod_lt (105*c) (by omega : 0<M)
    apply tile_hit (by omega) (by omega)
    apply avoid_hit (Nat.mod_lt _ (by omega))
    intro y py ly h
    apply bad y py ly
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    have he := (ZMod.natCast_eq_natCast_iff _ _ M).mpr h
    have rot := congrArg (Nat.cast : ℕ → ZMod M) inv
    push_cast [ZMod.natCast_mod] at he rot ⊢
    linear_combination 120*he - (105-y^2)*rot

  have blocked {x N : ℕ} {ls : List (ℕ × ℕ)} (lt : x < N)
      (bad : (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → (120*x+105)%M ≠ y^2%M)) (ok : valid ls) (empty : intersection N ls = 0) : False := by
    have aux (rest : List (ℕ × ℕ)) (co : valid rest) (init : ℕ) (h : init.testBit x=true) :
        (rest.foldl (fun s p => s &&& allowed N p.1 p.2) init).testBit x=true := by
      induction rest generalizing init with
      | nil => exact h
      | cons p ps ih =>
        obtain ⟨pm,sm,cp,inv⟩ := co p List.mem_cons_self
        apply ih (fun q hq => co q (List.mem_cons_of_mem p hq))
        rw [Nat.testBit_and,h,allowed_hit lt pm inv (bad p.1 pm sm cp)]
        rfl
    have hit : (intersection N ls).testBit x=true := aux ls ok _ (ones_spec lt)
    simp [empty] at hit

  let parameters : List (ℕ × ℕ) := [(7,1),(11,10),(13,9),(17,1),(19,16),(23,14),(29,22),(31,23),(37,33),(41,27),(43,19),(47,38),(53,19),(59,30),(61,30),(67,43),(71,29),(73,14),(79,27),(83,9),(89,23),(97,38),(101,16),(103,97),(107,33),(109,10),(113,97),(163,72),(167,135),(173,62),(179,91),(181,89),(223,210),(227,70),(229,21),(233,200),(281,185),(331,80)]

  have eq : R=120*(R/120)+105 := by omega
  by_contra! small
  rw [eq] at bad
  apply blocked (N:=35000000) (ls:=parameters) (by omega) bad
  · unfold valid parameters
    decide +kernel
  · unfold intersection parameters allowed tile twice avoid ones
    decide +kernel

/-- Select the 15D or 24D seed according to the location of the square root. -/
lemma scale {R : ℕ} (big : 4200000000 ≤ R) :
    ∃ m D A : ℕ, (m=3 ∨ m=5 ∨ m=15) ∧ (∃ e : ℕ, D=2^e) ∧ 16 ≤ D ∧
    A = (if m=3 then 8 else if m=5 then 12 else 48) * D -
      ((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1) ∧
    (4*(m*D))^2 < R ∧ R ≤ (8*(m*D))^2 ∧ 100*R ≤ 401*A^2 := by
  let L := Nat.sqrt (R-1)
  have ll : L^2 < R := by have := Nat.sqrt_le (R-1); unfold L; rw [sq]; omega
  have ul : R ≤ (L+1)^2 := by
    have := Nat.lt_succ_sqrt (R-1)
    change R - 1 < (L+1)*(L+1) at this
    rw [sq]
    omega
  have bl : 61440 ≤ L := by
    by_contra! h
    have := Nat.pow_le_pow_left (show L+1 ≤ 61440 by omega) 2
    omega
  let e := (L/60).log2
  let d := 2^e
  have pos : L/60 ≠ 0 := by omega
  have lo : d ≤ L/60 := by
    by_contra! u
    exact (Nat.lt_irrefl e) ((Nat.log2_lt pos).mpr u)
  have hi : L/60 < d*2 := by
    rw [show d*2=2^(e+1) by rw [pow_succ]]
    exact (Nat.log2_lt pos).mp (Nat.lt_succ_self e)
  have dp : 1000 ≤ d := by
    have h : 10 ≤ e := by
      by_contra! h
      have t : L/60 < 2^10 := (Nat.log2_lt pos).mp h
      omega
    exact le_trans (show 1000 ≤ 2^10 by decide) (Nat.pow_le_pow_right (by decide) h)
  by_cases small : L < 96*d
  · refine ⟨15,d,48*d-23,by decide,⟨e,rfl⟩,by omega,rfl,
      (Nat.pow_le_pow_left (by omega) 2).trans_lt ll,ul.trans (Nat.pow_le_pow_left (by omega) 2),?_⟩
    have tmp := Nat.pow_le_pow_left (show 1000*(L+1) ≤ 2001*(48*d-23) by omega) 2
    nlinarith only [ul,tmp,Nat.zero_le ((48*d-23)^2)]
  · refine ⟨3,8*d,64*d-3,by decide,⟨3+e,by rw [pow_add]; rfl⟩,by omega,?_,
      (Nat.pow_le_pow_left (by omega) 2).trans_lt ll,ul.trans (Nat.pow_le_pow_left (by omega) 2),?_⟩
    · norm_num
      omega
    · have tmp := Nat.pow_le_pow_left (show L+1 ≤ 2*(64*d-3) by omega) 2
      nlinarith only [ul,tmp,Nat.zero_le ((64*d-3)^2)]

lemma two_dvd {D G : ℕ} (hg : ∃ e : ℕ, G=2^e) (hd : ∃ e : ℕ, D=2^e)
    (le : D ≤ 32*G) : D ∣ 32*G := by
  obtain ⟨e,rfl⟩ := hg
  obtain ⟨f,rfl⟩ := hd
  rw [show 32*2^e=2^(5+e) by rw [pow_add]; rfl] at le ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)

/-- The CRT index is below mDW but its residual is divisible by mDW². -/
lemma amplify {G n k p W R m D A : ℕ} (hg : ∃ e : ℕ, G=2^e) (pg : 0 < G)
    (en : n=k*(2*k-1)+32*G*p) (un : n ≤ 4608*G^2)
    (h3 : n%3=1) (h9 : n%9 ≠ 1) (h5 : (8*n+1)%5=0) (h25 : (8*n+1)%25 ≠ 0)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1))
    (hw : 2 ≤ W) (eq : 8*n+1=W^2*R)
    (key : m=3 ∨ m=5 ∨ m=15) (hd : ∃ e : ℕ, D=2^e) (dp : 16 ≤ D)
    (ea : A = (if m=3 then 8 else if m=5 then 12 else 48) * D -
      ((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))
    (sm : W ≤ A) (ub : R ≤ 8*(m*D*W)^2) : R ≤ (4*(m*D))^2 := by
  by_contra! lb
  have dm : W^2 ∣ 8*n+1 := ⟨R,eq⟩
  have dv : W ∣ 8*n+1 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans dm
  have mo : Odd W := by
    apply Nat.odd_iff.mpr
    by_contra! h
    have d := (Nat.dvd_of_mod_eq_zero (by omega : W%2=0)).trans dv
    omega
  have c3 : Nat.Coprime 3 W := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro d
    have s : 9 ∣ 8*n+1 := (pow_dvd_pow_of_dvd d 2).trans dm
    omega
  have c5 : Nat.Coprime 5 W := by
    apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    intro d
    exact h25 (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd d 2).trans dm))
  have cm : Nat.Coprime m W := by rcases key with rfl|rfl|rfl; exact c3; exact c5; exact c3.mul_left c5
  have cp : Nat.Coprime (m*D) W := by
    obtain ⟨e,he⟩ := hd
    rw [he]
    exact cm.mul_left ((Nat.coprime_two_left.mpr mo).pow_left e)
  have mw : 3 ≤ W := by have := Nat.odd_iff.mp mo; omega
  have lm : 3 ≤ m := by omega
  have bw := Nat.pow_le_pow_left mw 2
  have dg : D ∣ 32*G := by
    apply two_dvd hg hd
    by_contra! h
    have low : 96*G ≤ m*D := by nlinarith only [Nat.mul_le_mul lm h.le]
    have u := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 low) 2).trans_lt lb
    nlinarith only [eq,un,Nat.mul_le_mul bw u.le,Nat.pow_le_pow_left pg 2]
  have hk : k*(2*k-1) ≡ n [MOD D] := by
    have dv' : D ∣ 32*G*p := dvd_mul_of_dvd_left dg _
    rw [en]
    simpa using (Nat.modEq_zero_iff_dvd.mpr dv').symm.add_left (k*(2*k-1))
  obtain ⟨x,hx⟩ := seed key hd hk h3 h5
  have z : 8*(n : ZMod W)+1=(0 : ZMod W)*0 := by
    have w := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_zero_iff_dvd.mpr dv)
    push_cast at w
    simpa using w
  have pos : 0 < m*D := Nat.mul_pos (by omega) (by omega)
  obtain ⟨j,jl,jx,root,_⟩ := crt_sign pos mo cp hx 0 z
  have he : j*(2*j-1) ≡ n [MOD m*D*W*W] := by
    rw [mul_assoc,←pow_two]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_right 2)).mp
      ⟨(hex_congr jx).trans hx,double_root hw mo dm root⟩
  obtain ⟨base,cov⟩ := coverage key hd dp
  rw [← ea] at base cov
  have mp := mo.pos
  have high : n ≤ m*D*W*W*(A*W*W) := by
    have a := Nat.mul_le_mul_left (W^2) ub
    have c := Nat.mul_le_mul_left (m*D*W*W) (Nat.mul_le_mul_right W (Nat.mul_le_mul_right W base))
    nlinarith only [eq,a,c]
  have low : 2*(m*D*W)^2 ≤ n := by
    have := Nat.mul_lt_mul_of_pos_left lb (by positivity : 0 < W^2)
    have h : 8*(2*(m*D*W)^2) < 8*n+1 := by nlinarith only [eq,this]
    omega
  exact jl.not_ge (no_small (Nat.mul_pos pos mp) mp (Nat.mul_le_mul_right W base)
    (sm.trans (Nat.le_mul_of_pos_right _ mp)) (lift_cover pos mp sm cov) low high fail he)

theorem ratio {G n k p W R : ℕ} (hg : ∃ e : ℕ, G=2^e) (pg : 0 < G)
    (en : n=k*(2*k-1)+32*G*p) (un : n ≤ 4608*G^2)
    (h3 : n%3=1) (h9 : n%9 ≠ 1) (h5 : (8*n+1)%5=0) (h25 : (8*n+1)%25 ≠ 0)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1))
    (hw : 2 ≤ W) (eq : 8*n+1=W^2*R) (big : 4200000000 ≤ R) :
    100*R ≤ 401*W^2 := by
  obtain ⟨m,D,A,key,hd,dp,ea,lb,ub,cap⟩ := scale big
  by_contra! bad
  have sm : W ≤ A := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    omega
  have mw : 3 ≤ W := by
    by_contra! h
    rw [show W=2 by omega] at eq
    omega
  have ub' : R ≤ 8*(m*D*W)^2 := by
    have u := Nat.pow_le_pow_left (Nat.mul_le_mul_left (m*D) mw) 2
    nlinarith only [u,ub,Nat.zero_le ((m*D)^2)]
  exact lb.not_ge (amplify hg pg en un h3 h9 h5 h25 fail hw eq key hd dp ea sm ub')

/-- The two upper bounds for the scale of the cofactor give the capacity cutoff in H1. -/
lemma phase {G n k p W R : ℕ} (hg : ∃ e : ℕ, G=2^e) (pg : 0 < G)
    (en : n=k*(2*k-1)+32*G*p) (un : n ≤ 4608*G^2)
    (h3 : n%3=1) (h9 : n%9 ≠ 1) (h5 : (8*n+1)%5=0) (h25 : (8*n+1)%25 ≠ 0)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1))
    (hw : 2 ≤ W) (eq : 8*n+1=W^2*R)
    (big : 4200000000 ≤ R) (rat : 100*R ≤ 401*W^2) :
    ∃ E : ℕ, (∃ i : ℕ, E=2^i) ∧ 1024 ≤ E ∧ 31936*E ≤ 1000*W ∧ W < 64*E ∧
      R ≤ (96*E)^2 ∧ (100*W ≤ 4768*E → R ≤ (60*E)^2) := by
  let v := (W+3)/32
  let i := v.log2
  let E := 2^i
  have wl : 32000 ≤ W := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    omega
  have pos : v ≠ 0 := by unfold v; omega
  have lo : E ≤ v := by
    by_contra! u
    exact (Nat.lt_irrefl i) ((Nat.log2_lt pos).mpr u)
  have hi : v < E*2 := by
    rw [show E*2=2^(i+1) by rw [pow_succ]]
    exact (Nat.log2_lt pos).mp (Nat.lt_succ_self i)
  unfold v at hi lo
  have ep : 16 ≤ E := by omega
  have he : ∃ j : ℕ, E=2^j := ⟨i,rfl⟩
  have aux (x : ℕ) (hx : 1 ≤ x) : R ≤ 8*(x*W)^2 := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left W hx) 2
    omega
  have u : R ≤ (96*E)^2 := by
    have h := amplify hg pg en un h3 h9 h5 h25 fail hw eq (m:=3) (by decide)
      (D:=8*E) ⟨3+i,by rw [pow_add]; rfl⟩ (by omega) (A:=64*E-3)
      (by norm_num; omega) (by omega) (aux _ (by omega))
    convert h using 1
    ring
  have ee : 1024 ≤ E := by
    by_contra! h
    have t : i < 10 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    have s : E ≤ 2^9 := Nat.pow_le_pow_right (by decide) (show i ≤ 9 by omega)
    have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 96 s) 2
    omega
  refine ⟨E,he,ee,by omega,by omega,u,?_⟩
  intro cond
  have h := amplify hg pg en un h3 h9 h5 h25 fail hw eq (m:=15) (by decide)
    he ep (A:=48*E-23) rfl (by omega) (aux _ (by omega))
  convert h using 1
  ring

/-- A forbidden nonzero square for R remains nonzero after multiplying the root by W. -/
lemma transfer {W R M y : ℕ} (cp : M.Coprime W) (py : 0 < y) (ym : y < M)
    (bad : ∀ z : ℕ, 0 < z → z < M → W^2*R%M ≠ z^2%M) :
    R%M ≠ y^2%M := by
  intro eq
  have nz : 0 < W*y%M := by
    by_contra! h
    have d := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
    exact ym.not_ge (Nat.le_of_dvd py (cp.dvd_of_dvd_mul_left d))
  apply bad (W*y%M) nz (Nat.mod_lt _ (by omega))
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  have h := (ZMod.natCast_eq_natCast_iff _ _ M).mpr eq
  push_cast [ZMod.natCast_mod] at h ⊢
  rw [h,mul_pow]

lemma core_min {W R : ℕ} (eq : W^2*R%8=1) (dv : 15 ∣ W^2*R)
    (ban : (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → (W^2*R)%M ≠ y^2%M)) (cop : ∀ M : ℕ, 0 < M → M ≤ 331 → M.Coprime W) :
    15 ∣ R ∧ R%8=1 ∧ (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → R%M ≠ y^2%M) ∧ 4200000000 ≤ R := by
  have d := ((cop 15 (by decide) (by decide)).pow_right 2).dvd_of_dvd_mul_left dv
  have e : W%2=1 := Nat.odd_iff.mp (Nat.coprime_two_left.mp (cop 2 (by decide) (by decide)))
  have t : (W%8)^2%8=1 := by
    have a : W%8=1 ∨ W%8=3 ∨ W%8=5 ∨ W%8=7 := by omega
    rcases a with h|h|h|h <;> rw [h] <;> decide
  rw [Nat.mul_mod,Nat.pow_mod,t,one_mul,Nat.mod_mod] at eq
  have b : (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → R%M ≠ y^2%M) := by
    intro M hm small cp y py ym
    have sm : M ≤ 331 := by
      rcases small with l|l
      · omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at l
        omega
    exact transfer (cop _ (by omega) sm) py ym (ban M hm small cp)
  exact ⟨d,eq,b,grid_lower eq d b⟩

theorem structure_of_square {G n k p : ℕ} (hg : ∃ e : ℕ, G=2^e) (pg : 2097152 ≤ G)
    (en : n=k*(2*k-1)+32*G*p) (nb : 2*(44*G-1)^2 ≤ n ∧ n ≤ 4608*G^2)
    (h3 : n%3=1) (h9 : n%9 ≠ 1) (h5 : (8*n+1)%5=0) (h25 : (8*n+1)%25 ≠ 0)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) (ban : (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → (8*n+1)%M ≠ y^2%M)) :
    ∀ W R : ℕ, 2 ≤ W → 8*n+1=W^2*R →
    W.Prime ∧ Squarefree R ∧ 15 ∣ R ∧ R%8=1 ∧ (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → R%M ≠ y^2%M) ∧
    4200000000 ≤ R ∧ 100*R ≤ 401*W^2 ∧ 87*G < W^2 ∧ 300*W < G ∧ R < 385*G := by
  have gl := Nat.pow_le_pow_left pg 2
  have low : 30960*G^2 ≤ 8*n+1 := by
    have ht := Nat.pow_le_pow_left (show 4399*G ≤ 100*(44*G-1) by omega) 2
    nlinarith only [ht,nb.1,Nat.zero_le (G^2)]
  have small (a : ℕ) (pa : 2 ≤ a) (ua : a ≤ 331) (da : a^2 ∣ 8*n+1) : False := by
    obtain ⟨T,et⟩ := da
    have bound := Nat.pow_le_pow_left ua 2
    have tl : 4200000000 ≤ T := by
      by_contra! l
      have := Nat.mul_le_mul bound l.le
      omega
    have := ratio hg (by omega) en nb.2 h3 h9 h5 h25 fail pa et tl
    omega
  have core (W R : ℕ) (hw : 2 ≤ W) (eq : 8*n+1=W^2*R) :
      15 ∣ R ∧ R%8=1 ∧ (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) → M.Coprime 30 → ∀ y : ℕ, 0 < y → y < M → R%M ≠ y^2%M) ∧ 4200000000 ≤ R ∧
        100*R ≤ 401*W^2 ∧ 87*G < W^2 ∧ 300*W < G ∧ R < 385*G := by
    have cp (M : ℕ) (pm : 0 < M) (um : M ≤ 331) : M.Coprime W := by
      have da := Nat.gcd_dvd_left M W
      have db := Nat.gcd_dvd_right M W
      have up := (Nat.le_of_dvd pm da).trans um
      have lp := Nat.gcd_pos_of_pos_left W pm
      change Nat.gcd M W = 1
      by_contra! h
      exact small _ (by omega) up ((pow_dvd_pow_of_dvd db 2).trans (by rw [eq]; exact dvd_mul_right _ _))
    obtain ⟨dv,mr,br,lr⟩ := core_min (W:=W) (R:=R) (by omega) (by omega) (eq ▸ ban) cp
    have rr := ratio hg (by omega) en nb.2 h3 h9 h5 h25 fail hw eq lr
    have wl : 87*G < W^2 := by
      by_contra! h
      nlinarith only [eq,low,Nat.mul_le_mul_left (W^2) rr,Nat.pow_le_pow_left h 2,gl]
    refine ⟨dv,mr,br,lr,rr,wl,?_,?_⟩
    · by_contra! h
      nlinarith only [eq,nb.2,Nat.mul_le_mul_left (W^2) lr,Nat.pow_le_pow_left h 2,gl]
    · by_contra! h
      nlinarith only [eq,nb.2,Nat.mul_le_mul_right R rr,Nat.pow_le_pow_left h 2,gl]
  have prime (W : ℕ) (hw : 2 ≤ W) (dv : W^2 ∣ 8*n+1) : W.Prime := by
    by_contra comp
    have p := Nat.minFac_prime (show W ≠ 1 by omega)
    have bd := Nat.minFac_sq_le_self (by omega : 0 < W) comp
    obtain ⟨T,et⟩ := (pow_dvd_pow_of_dvd (Nat.minFac_dvd W) 2).trans dv
    obtain ⟨R,eq⟩ := dv
    obtain ⟨_,_,_,_,_,_,lim,_⟩ := core W R hw eq
    obtain ⟨_,_,_,_,_,low',_⟩ := core _ _ p.two_le et
    omega
  intro W R hw eq
  have dw : W^2 ∣ 8*n+1 := ⟨R,eq⟩
  refine ⟨prime W hw dw,?_,core W R hw eq⟩
  intro x hx
  have px : 0 < x := by
    by_contra! h
    have : x=0 := by omega
    rw [this,zero_mul,zero_dvd_iff] at hx
    rw [hx,mul_zero] at eq
    omega
  by_cases h : x=1
  · exact h.symm ▸ isUnit_one
  have sq : (W*x)^2 ∣ 8*n+1 := by
    rw [eq,mul_pow,pow_two x]
    exact Nat.mul_dvd_mul_left _ hx
  have pp := prime (W*x) (hw.trans (Nat.le_mul_of_pos_right W px)) sq
  have ma : W ∣ W*x := dvd_mul_right _ _
  have e := (Nat.dvd_prime pp).mp ma
  have bad := lt_mul_of_one_lt_right (show 0 < W by omega) (show 1 < x by omega)
  omega

/-- Extract the forced factors of a norm. -/
lemma norm_factor {b h K R v : ℕ} (hk : 15 ∣ K) (hr : 15 ∣ R)
    (res : (b*K+h)^2 ≡ b^2*R [MOD 2^v]) :
    ∃ N : ℕ, (↑((b*K+h)^2 : ℕ) - ↑(b^2*R : ℕ) : ℤ).natAbs =
      h.gcd 15 * 2^v * N := by
  let d := h.gcd 15
  have a : d ∣ 15 := Nat.gcd_dvd_right _ _
  have s : d ∣ b*K+h := dvd_add (dvd_mul_of_dvd_right (a.trans hk) _) (Nat.gcd_dvd_left _ _)
  have u : (b*K+h)^2 ≡ b^2*R [MOD d] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_pow s (by decide : 2 ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (a.trans hr) _)).symm
  have c : Nat.Coprime d (2^v) :=
    (Nat.Coprime.of_dvd_left a (by decide : Nat.Coprime 15 2)).pow_right _
  exact c.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp u.symm))
    (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp res.symm))

/-- The odd part is prime to 15 since the cofactor is squarefree. -/
lemma norm_odd {b h K R v N M : ℕ} (hk : 15 ∣ K) (hr : 15 ∣ R) (sf : Squarefree R)
    (cp : b.Coprime h) (mn : M ∣ N)
    (eq : (↑((b*K+h)^2 : ℕ) - ↑(b^2*R : ℕ) : ℤ).natAbs =
      h.gcd 15 * 2^v * N) :
    Nat.Coprime 15 M ∧ IsSquare (R : ZMod M) := by
  let t := b*K+h
  let d := h.gcd 15
  have ct : b.Coprime t := by
    unfold t
    rw [add_comm,Nat.coprime_add_mul_left_right]
    exact cp
  have hm : b^2*R ≡ t^2 [MOD d*M] := by
    apply Nat.modEq_iff_dvd.mpr
    apply Int.natCast_dvd.mpr
    rw [show t=b*K+h from rfl,eq,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right mn _)
  have co (p : ℕ) (pp : p.Prime) (dp : p ∣ 15) : p.Coprime M := by
    apply pp.coprime_iff_not_dvd.mpr
    intro dm
    have dt : p ∣ t := pp.dvd_of_dvd_pow ((hm.dvd_iff (dvd_mul_of_dvd_right dm d)).mp
      (dvd_mul_of_dvd_right (dp.trans hr) _))
    have dh : p ∣ h := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dp.trans hk) b)).mpr dt
    have pb : Nat.Coprime p b := Nat.Coprime.of_dvd_left dt ct.symm
    have ds : p*p ∣ d*M := Nat.mul_dvd_mul (Nat.dvd_gcd dh dp) dm
    have ds' : p*p ∣ b^2*R := (hm.dvd_iff ds).mpr (by rw [sq]; exact Nat.mul_dvd_mul dt dt)
    have one := Nat.isUnit_iff.mp (sf p (((pb.mul_left pb).pow_right 2).dvd_of_dvd_mul_left ds'))
    exact pp.ne_one one
  have cm : b.Coprime M := by
    have aux := (hm.dvd_iff (dvd_mul_of_dvd_right (Nat.gcd_dvd_right b M) d)).mp
      (dvd_mul_of_dvd_left (dvd_pow (Nat.gcd_dvd_left b M) (by decide : 2 ≠ 0)) R)
    have u := Nat.Coprime.of_dvd (Nat.gcd_dvd_left b M) aux (ct.pow_right 2)
    change Nat.gcd b M = 1
    simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] using u
  have ez := (ZMod.natCast_eq_natCast_iff _ _ M).mpr (hm.of_dvd (dvd_mul_left M d))
  push_cast at ez
  have bu := (ZMod.isUnit_iff_coprime b M).mpr cm
  obtain ⟨u,eu⟩ := bu
  refine ⟨(co 3 (by decide) (by decide)).mul_left (co 5 (by decide) (by decide)),
    (↑u⁻¹ : ZMod M)*t,?_⟩
  rw [← eu] at ez
  calc
    _ = (↑u⁻¹ : ZMod M)^2*((↑u : ZMod M)^2*R) := by
      rw [← mul_assoc,←mul_pow,Units.inv_mul,one_pow,one_mul]
    _ = _ := by rw [ez,←mul_pow,pow_two]

/-- Absorb the entire two-part of the norm quotient in the dyadic seed. -/
lemma build_rep {G n k p W R m D N A : ℕ} (hg : ∃ e : ℕ, G=2^e) (pg : 0 < G)
    (en : n=k*(2*k-1)+32*G*p) (un : n ≤ 4608*G^2)
    (h3 : n%3=1) (h5 : (8*n+1)%5=0)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1))
    (eq : 8*n+1=W^2*R)
    (key : m=3 ∨ m=5 ∨ m=15) (hd : ∃ e : ℕ, D=2^e) (dp : 16 ≤ D)
    (ea : A = (if m=3 then 8 else if m=5 then 12 else 48) * D -
      ((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))
    (np : 0 < N) (na : N ≤ A)
    (lb : (4*m*D*N)^2 < W^2*R) (ub : W^2*R ≤ 8*(m*D*N)*(A*N))
    (root : ∀ M : ℕ, M ∣ N → Nat.Coprime 15 M ∧ IsSquare (R : ZMod M)) : False := by
  obtain ⟨i,M,mo,em⟩ := Nat.exists_eq_two_pow_mul_odd np.ne'
  let F := 2^i
  let B := D*F
  let c : ℕ := if m=3 then 8 else if m=5 then 12 else 48
  let z := c/2-1
  have ef : N=F*M := em
  have fp : 0 < F := by unfold F; positivity
  have bp : 16 ≤ B := dp.trans (Nat.le_mul_of_pos_right D fp)
  have hb : ∃ e : ℕ, B=2^e := by
    obtain ⟨e,he⟩ := hd
    exact ⟨e+i,by unfold B F; rw [he,pow_add]⟩
  have ne : m*D*N=m*B*M := by unfold B; rw [ef]; ring
  have lt : (4*(m*B*M))^2 < 8*n+1 := by
    rw [eq,← ne,show 4*(m*D*N) = 4*m*D*N by ring]
    exact lb
  have mp := mo.pos
  have mk : 3 ≤ m := by omega
  have dg : B ∣ 32*G := by
    apply two_dvd hg hb
    by_contra! h
    have a := Nat.mul_le_mul (Nat.mul_le_mul mk h) (show 1 ≤ M from mp)
    have t := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 a) 2).trans_lt lt
    nlinarith only [un,t,Nat.pow_le_pow_left pg 2]
  have hk : k*(2*k-1) ≡ n [MOD B] := by
    have dv' : B ∣ 32*G*p := dvd_mul_of_dvd_left dg _
    rw [en]
    simpa using (Nat.modEq_zero_iff_dvd.mpr dv').symm.add_left (k*(2*k-1))
  obtain ⟨x,hx⟩ := seed key hb hk h3 h5
  obtain ⟨cm,rm⟩ := root M (by rw [ef]; exact dvd_mul_left _ _)
  have cm' : Nat.Coprime m M := Nat.Coprime.of_dvd_left
    (by rcases key with rfl|rfl|rfl <;> decide : m ∣ 15) cm
  have cp : Nat.Coprime (m*B) M := by
    obtain ⟨e,he⟩ := hb
    rw [he]
    exact cm'.mul_left ((Nat.coprime_two_left.mpr mo).pow_left e)
  have r : IsSquare (8*(n:ZMod M)+1) := by
    have e := congrArg (Nat.cast : ℕ → ZMod M) eq
    push_cast at e
    rw [e]
    exact (IsSquare.sq _).mul rm
  obtain ⟨y,hy⟩ := r
  have pos : 0 < m*B := by positivity
  obtain ⟨j,hj,_,_,he⟩ := crt_sign pos mo cp hx y hy
  obtain ⟨base,cov⟩ := coverage key hb bp
  have ag : A*F ≤ c*B-z := by
    change A=c*D-z at ea
    unfold B
    rw [ea,Nat.sub_mul,mul_assoc]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right z fp) _
  have ma : M ≤ c*B-z :=
    (Nat.le_mul_of_pos_left M fp).trans (ef.symm.le.trans (na.trans ((Nat.le_mul_of_pos_right _ fp).trans ag)))
  have low : 2*(m*B*M)^2 ≤ n := by
    have w : 8*(2*(m*B*M)^2) < 8*n+1 := by nlinarith only [lt]
    omega
  have high : n ≤ m*B*M*((c*B-z)*M) := by
    have bound : A*N ≤ (c*B-z)*M := by
      rw [ef,←mul_assoc]
      exact Nat.mul_le_mul_right M ag
    rw [←eq,ne,mul_assoc 8] at ub
    have := Nat.mul_le_mul_left (m*B*M) bound
    omega
  exact hj.not_ge (no_small pos mp base ma cov low high fail he)

/-- Bound the error of replacing t + b√R by 2b√R in the norm. -/
lemma norm_size {b h K R N v : ℕ} {L x : ℝ} (el : L^2 = R)
    (bl : 64800 ≤ L) (ex : L=K+x) (near : |(b:ℝ)*x-h| ≤ 95*b)
    (eq : (↑((b*K+h)^2 : ℕ) - ↑(b^2*R : ℕ) : ℤ).natAbs =
      h.gcd 15 * 2^v * N) :
    let a := 2*(b:ℝ)*|(b:ℝ)*x-h|
    let g := ((h.gcd 15 : ℕ):ℝ)*2^v
    999266*a ≤ 1000000*g*(N/L) ∧ 1000000*g*(N/L) ≤ 1000734*a := by
  have pl : 0 < L := by linarith
  have ident : ((h.gcd 15 : ℕ):ℝ)*2^v*N =
      |(b:ℝ)*x-h| * ((b:ℝ)*L + ((b:ℝ)*K+h)) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) eq
    rw [Nat.cast_natAbs,Int.cast_abs] at e
    push_cast at e
    rw [←e,←el,show ((b:ℝ)*K+h)^2-(b:ℝ)^2*L^2=
      -((b:ℝ)*x-h)*((b:ℝ)*L+((b:ℝ)*K+h)) by rw [ex]; ring,
      abs_mul,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)*L+((b:ℝ)*K+h))]
  have step := mul_le_mul_of_nonneg_left bl (Nat.cast_nonneg b)
  obtain ⟨le,ge⟩ := abs_le.mp near
  have bx : (b:ℝ)*L=b*K+(b:ℝ)*x := by rw [ex]; ring
  have lo : 999266*(2*(b:ℝ))*L ≤ 1000000*((b:ℝ)*L+((b:ℝ)*K+h)) := by
    linarith
  have hi : 1000000*((b:ℝ)*L+((b:ℝ)*K+h)) ≤ 1000734*(2*(b:ℝ))*L := by
    linarith
  dsimp only
  rw [←mul_div_assoc,le_div_iff₀ pl,div_le_iff₀ pl]
  constructor
  · linarith only [ident,mul_le_mul_of_nonneg_right lo (abs_nonneg ((b:ℝ)*x-h))]
  · linarith only [ident,mul_le_mul_of_nonneg_right hi (abs_nonneg ((b:ℝ)*x-h))]

/-- Clear denominators and absorb the capacity loss using E ≥ 1024. -/
lemma from_window {E W R m c T N : ℕ} {L u V : ℝ} (ep : 1024 ≤ E)
    (el : L^2=R) (lp : 0 < L) (eu : u=W/(E:ℝ)) (vl : L ≤ V*E)
    (zn : 0 < (N:ℝ)/L) (nz : V*((N:ℝ)/L) ≤ ((c:ℝ)-((c/2-1 : ℕ):ℝ)/1024)*T)
    (lo : 4*m*(T:ℝ)*((N:ℝ)/L) < u)
    (hi : u^2 ≤ 8*m*((T:ℝ)*((N:ℝ)/L))^2*((c:ℝ)-((c/2-1 : ℕ):ℝ)/1024))
    (tp : 1 ≤ T) :
    let A := c*(E*T)-(c/2-1)
    0 < N ∧ N ≤ A ∧ (4*m*(E*T)*N)^2 < W^2*R ∧ W^2*R ≤ 8*(m*(E*T)*N)*(A*N) := by
  let z := (N:ℝ)/L
  let C := (c:ℝ)-((c/2-1 : ℕ):ℝ)/1024
  let A := c*(E*T)-(c/2-1)
  have ep' : (1024:ℝ) ≤ E := by exact_mod_cast ep
  have pe : (0:ℝ) < E := by linarith
  have eqn : z*L=N := div_mul_cancel₀ _ lp.ne'
  have eqw : u*E=W := by rw [eu,div_mul_cancel₀ _ pe.ne']
  have ca : C*T*E ≤ (A:ℝ) := by
    have x : 1024 ≤ T*E := ep.trans (Nat.le_mul_of_pos_left E tp)
    have y : (1024:ℝ) ≤ (T:ℝ)*E := by exact_mod_cast x
    have h := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (c/2-1))
    have hle : c/2-1 ≤ c*(E*T) :=
      le_trans (by omega : c/2-1 ≤ c) (Nat.le_mul_of_pos_right c (by positivity))
    unfold A C
    rw [Nat.cast_sub hle]
    push_cast
    linarith
  have a : (N:ℝ) ≤ A := by
    calc
      _ = L*z := by rw [mul_comm,eqn]
      _ ≤ V*E*z := mul_le_mul_of_nonneg_right vl zn.le
      _ = V*z*E := by ring
      _ ≤ C*T*E := mul_le_mul_of_nonneg_right nz pe.le
      _ ≤ A := ca
  have b : (4*(m:ℝ)*(E*T)*N)^2 < (W:ℝ)^2*R := by
    rw [←el,←mul_pow]
    apply pow_lt_pow_left₀ _ (by positivity) (by decide : 2 ≠ 0)
    calc
      _ = 4*(m:ℝ)*T*z*(E*L) := by rw [←eqn]; ring
      _ < u*(E*L) := mul_lt_mul_of_pos_right lo (by positivity)
      _ = W*L := by rw [←mul_assoc,eqw]
  have f : (W:ℝ)^2*R ≤ 8*((m:ℝ)*(E*T)*N)*(A*N) := by
    calc
      _ = u^2*((E:ℝ)*L)^2 := by rw [←el,←eqw]; ring
      _ ≤ 8*(m:ℝ)*(T*z)^2*C*((E:ℝ)*L)^2 :=
        mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      _ = 8*((m:ℝ)*(E*T)*N)*(C*T*E*N) := by rw [←eqn]; ring
      _ ≤ _ := by gcongr
  have pn : (0:ℝ) < N := eqn ▸ mul_pos zn lp
  exact ⟨by exact_mod_cast pn, by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast f⟩

lemma apply_window (cover : H1) {G n k p W R E : ℕ}
    (hg : ∃ e : ℕ, G=2^e) (pg : 0 < G)
    (en : n=k*(2*k-1)+32*G*p) (un : n ≤ 4608*G^2)
    (h3 : n%3=1) (h5 : (8*n+1)%5=0)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1))
    (eq : 8*n+1=W^2*R) (sf : Squarefree R) (hr : 15 ∣ R) (rr : R%8=1)
    (big : 4200000000 ≤ R) (he : ∃ i : ℕ, E=2^i) (ep : 1024 ≤ E)
    (wl : 31936*E ≤ 1000*W) (wu : W < 64*E) (rl : R ≤ (96*E)^2)
    (rs : 100*W ≤ 4768*E → R ≤ (60*E)^2) : False := by
  let L := Real.sqrt R
  have el : L^2=R := Real.sq_sqrt (Nat.cast_nonneg _)
  have bl : 64800 ≤ L := by
    have br : (4200000000:ℝ) ≤ R := by exact_mod_cast big
    have pls : 0 ≤ L := Real.sqrt_nonneg _
    nlinarith only [br,pls,el]
  have lp : 0 < L := by linarith
  let K := 30*⌊(L-300)/30⌋₊
  let x := L-K
  have ex : L=K+x := by unfold x; ring
  have hx : 300 ≤ x ∧ x ≤ 330 := by
    have a := Nat.floor_le (show (0:ℝ) ≤ (L-300)/30 by linarith)
    have b := Nat.lt_floor_add_one ((L-300)/30)
    unfold x K
    push_cast
    constructor <;> linarith only [a,b]
  have hk : 15 ∣ K := dvd_mul_of_dvd_left (by decide : 15 ∣ 30) _
  have ek : K%128%2=0 := by unfold K; omega
  have er : R%128%8=1 := by omega
  let u := (W:ℝ)/E
  have pe : (0:ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have lo : 31936 ≤ 1000*u := by
    unfold u
    rw [←mul_div_assoc,le_div_iff₀ pe]
    exact_mod_cast wl
  have hi : u ≤ 64 := (div_le_iff₀ pe).mpr (by exact_mod_cast wu.le)
  obtain ⟨b,h,v,q,m,_,_,_,cp,ev,_,key,res,near,good⟩ :=
    cover x u (K%128) (R%128) hx.1 hx.2 lo hi (Nat.mod_lt _ (by decide)) ek
      (Nat.mod_lt _ (by decide)) er
  have dv : 2^v ∣ 128 := Nat.pow_dvd_pow 2 ev
  have res' : (b*K+h)^2 ≡ b^2*R [MOD 2^v] := by
    have a := ((Nat.mod_modEq K 128).of_dvd dv).mul_left b
    have y := ((Nat.mod_modEq R 128).of_dvd dv).mul_left (b^2)
    exact ((a.add_right h).pow 2).symm.trans (res.trans y)
  obtain ⟨N,eqN⟩ := norm_factor hk hr res'
  obtain ⟨al,ah⟩ := norm_size el bl ex near eqN
  obtain ⟨pn,cap,low,high⟩ := good (N/L) al ah
  have vl : L ≤ (if 100*u ≤ 4768 then (60:ℝ) else 96)*E := by
    split
    · rename_i cond
      unfold u at cond
      rw [←mul_div_assoc,div_le_iff₀ pe] at cond
      have t : (R:ℝ) ≤ (60*(E:ℝ))^2 := by exact_mod_cast rs (by exact_mod_cast cond)
      nlinarith only [el,t,pe]
    · have t : (R:ℝ) ≤ (96*(E:ℝ))^2 := by exact_mod_cast rl
      nlinarith only [el,t,pe]
  let c : ℕ := if m=3 then 8 else if m=5 then 12 else 48
  have tt : 1 ≤ (2:ℕ)^q := Nat.one_le_pow _ _ (by decide)
  have cap' : (if 100*u ≤ 4768 then (60:ℝ) else 96)*(N/L) ≤
      ((c:ℝ)-((c/2-1 : ℕ):ℝ)/1024)*((2^q : ℕ):ℝ) := by push_cast; exact cap
  obtain ⟨npos,small,lb,ub⟩ := from_window ep el lp (show u=(W:ℝ)/E from rfl) vl pn
    cap' (by push_cast; exact low) (by push_cast; exact high) tt
  have hd : ∃ j : ℕ, E*2^q=2^j := by
    obtain ⟨i,hi⟩ := he
    exact ⟨i+q,by rw [hi,pow_add]⟩
  exact build_rep hg pg en un h3 h5 fail eq key hd
    ((show 16 ≤ E by omega).trans (Nat.le_mul_of_pos_right E tt))
    (A:=c*(E*2^q)-(c/2-1)) rfl npos small lb ub
    (fun _ mn => norm_odd hk hr sf cp mn eqN)

/-- Removing the largest divisor proves the initial-interval criterion. -/
lemma all_sums (s : Finset ℕ)
    (good : ∀ d ∈ s, d ≤ (∑ i ∈ s.filter (· < d), i)+1)
    (m : ℕ) (le : m ≤ ∑ i ∈ s, i) : ∃ u ⊆ s, ∑ i ∈ u, i = m := by
  classical
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simp at le
      exact ⟨∅,Subset.rfl,by simp [le]⟩
    let d := s.max' h
    have hd : d ∈ s := s.max'_mem h
    let t := s.erase d
    have sub : t ⊆ s := erase_subset _ _
    have sum : d+(∑ i ∈ t, i)= ∑ i ∈ s,i := add_sum_erase s (fun i => i) hd
    have sm : ∀ y ∈ s, s.filter (· < y) ⊆ t := by
      intro y hy x hx
      obtain ⟨mem,lt⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨(lt.trans_le (le_max' _ _ hy)).ne,mem⟩
    have bound := (good d hd).trans (Nat.add_le_add_right (sum_le_sum_of_subset (sm d hd)) 1)
    have g : ∀ y ∈ t, y ≤ (∑ i ∈ t.filter (· < y), i)+1 := by
      intro y hy
      have e : t.filter (· < y)=s.filter (· < y) := by
        apply Subset.antisymm (filter_subset_filter _ sub)
        exact fun x hx => mem_filter.mpr ⟨sm y (sub hy) hx,(mem_filter.mp hx).2⟩
      rw [e]
      exact good y (sub hy)
    have hrec := ih t (erase_ssubset hd) g
    by_cases lt : m < d
    · obtain ⟨u,hu,eq⟩ := hrec m (by omega)
      exact ⟨u,hu.trans sub,eq⟩
    obtain ⟨u,hu,eq⟩ := hrec (m-d) (by omega)
    have fresh : d ∉ u := fun hd' => notMem_erase _ _ (hu hd')
    refine ⟨insert d u,insert_subset hd (hu.trans sub),?_⟩
    rw [sum_insert fresh,eq]
    omega

/-- Use a subset summing to p−1 and a disjoint set of multiples of p. -/
lemma extend_prime {a p : ℕ} (pa : 0 < a) (pp : Nat.Prime p)
    (g : ∀ d ∈ a.divisors, d ≤ (∑ i ∈ a.divisors.filter (· < d), i)+1)
    (le : p ≤ (∑ i ∈ a.divisors,i)+1) :
    ∀ d ∈ (a*p).divisors, d ≤ (∑ i ∈ (a*p).divisors.filter (· < d), i)+1 := by
  intro d hd
  have pp' := pp.pos
  have pos := Nat.mul_pos pa pp'
  have sub : a.divisors ⊆ (a*p).divisors := fun i hi =>
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hi) _,pos.ne'⟩
  by_cases h : p ∣ d
  · obtain ⟨y,rfl⟩ := h
    have yc : y ∣ a := by
      have hz := Nat.dvd_of_mem_divisors hd
      rw [mul_comm a p] at hz
      exact Nat.dvd_of_mul_dvd_mul_left pp' hz
    have hy := Nat.mem_divisors.mpr ⟨yc,pa.ne'⟩
    have py := Nat.pos_of_mem_divisors hy
    obtain ⟨s,hs,es⟩ := all_sums _ g (p-1) (by omega)
    have ss (x : ℕ) (hx : x ∈ s) : x < p := by
      have hle := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
      omega
    let t := a.divisors.filter (· < y)
    let w := t.image (fun i => p*i)
    have dis : Disjoint s w := by
      rw [disjoint_left]
      intro x hx hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact (ss _ hx).not_ge (Nat.le_mul_of_pos_right p
        (Nat.pos_of_mem_divisors (mem_filter.mp hi).1))
    have sw : s ∪ w ⊆ (a*p).divisors.filter (· < p*y) := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact mem_filter.mpr ⟨sub (hs h),(ss _ h).trans_le (Nat.le_mul_of_pos_right _ py)⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨mi,li⟩ := mem_filter.mp hi
      apply mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_,pos.ne'⟩,Nat.mul_lt_mul_of_pos_left li pp'⟩
      rw [mul_comm a p]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors mi)
    have sum := sum_le_sum_of_subset (f:=fun i=>i) sw
    have ew : (∑ i ∈ w,i) = p*∑ i ∈ t,i := by
      unfold w
      rw [sum_image (fun x _ y _ e => Nat.eq_of_mul_eq_mul_left pp' e),mul_sum]
    rw [sum_union dis,es,ew] at sum
    have tmp := Nat.mul_le_mul_left p (g _ hy)
    change p*y ≤ p*((∑ i ∈ t,i)+1) at tmp
    rw [Nat.mul_add,mul_one] at tmp
    omega
  have cop := (pp.coprime_iff_not_dvd.mpr h).symm
  have da := cop.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors hd)
  exact (g _ (Nat.mem_divisors.mpr ⟨da,pa.ne'⟩)).trans
    (Nat.add_le_add_right (sum_le_sum_of_subset (filter_subset_filter (· < d) sub)) 1)

/-- A maximal divisor satisfying the interval criterion leaves a quotient with large least prime factor. -/
theorem rough_factor {x : ℕ} (px : 0 < x) (fail : ¬IsPractical x) :
    ∃ a b : ℕ, x=a*b ∧ 1<b ∧ (∑ i ∈ a.divisors,i)+1<b.minFac := by
  classical
  let s := x.divisors.filter (fun a => ∀ d ∈ a.divisors,
    d ≤ (∑ i ∈ a.divisors.filter (· < d), i)+1)
  have non : s.Nonempty := by
    refine ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,px.ne'⟩,?_⟩⟩
    simp
  let a := s.max' non
  have ma : a ∈ s := s.max'_mem non
  obtain ⟨da,g⟩ := mem_filter.mp ma
  have pa := Nat.pos_of_mem_divisors da
  obtain ⟨b,eq⟩ := Nat.dvd_of_mem_divisors da
  have pb := Nat.pos_of_mul_pos_left (eq ▸ px : 0 < a*b)
  have lb : 1 < b := by
    by_contra! h
    have same : x=a := by rw [eq,show b=1 by omega,mul_one]
    apply fail
    rw [same]
    refine ⟨pa,fun m hm => all_sums _ g m (hm.le.trans ?_)⟩
    exact single_le_sum (f:=fun i=>i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl a,pa.ne'⟩)
  refine ⟨a,b,eq,lb,?_⟩
  by_contra! le
  have pr := Nat.minFac_prime lb.ne'
  have dv : a*b.minFac ∣ x := by rw [eq]; exact Nat.mul_dvd_mul_left _ (Nat.minFac_dvd _)
  have mem : a*b.minFac ∈ s := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dv,px.ne'⟩,extend_prime pa pr g le⟩
  exact (lt_mul_of_one_lt_right pa pr.one_lt).not_ge (le_max' _ _ mem)

lemma rough_squares {n : ℕ} (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) :
    ∀ y : ℕ, (y=1 ∨ y%4=3) → y^2 < 8*n+1 →
      ∃ a b : ℕ, 8*n+1=y^2+8*a*b ∧ 1<b ∧ (∑ i ∈ a.divisors,i)+1<b.minFac := by
  intro y res sy
  obtain ⟨j,hj⟩ : ∃ j : ℕ, y^2=8*(j*(2*j-1))+1 := by
    rcases res with rfl | r
    · exact ⟨0,rfl⟩
    let j := (y+1)/4
    have e : y+1=4*j := by unfold j; omega
    exact ⟨j,by nlinarith only [hex_poly j, e, congrArg (fun z : ℕ => z^2) e]⟩
  have pn : j*(2*j-1)<n := by omega
  have no : ¬ IsPractical (n-j*(2*j-1)) := fun ok => fail ⟨_,j,ok,by omega⟩
  obtain ⟨a,b,e,hb,ab⟩ := rough_factor (Nat.sub_pos_of_lt pn) no
  exact ⟨a,b,by rw [mul_assoc 8,← e]; omega,hb,ab⟩

theorem main : H1 → H2 → OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro cover sieve G k p q r s t w hg lg uk hp lp up hq eq hr er hw ew es et hv hz hs hy hu h2 rest
    ht lk disc ha hf hz' n single block count powers
  by_contra fail
  change ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1) at fail
  have sf : Squarefree (8*n+1) := by
    intro W dw
    by_cases one : W=1
    · rw [one]; exact isUnit_one
    have pw : 2 ≤ W := by
      by_contra! small
      rw [show W=0 by omega,zero_mul,zero_dvd_iff] at dw
      omega
    rw [←sq] at dw
    obtain ⟨R,e⟩ := dw
    obtain ⟨c,_,ec,lc⟩ := ht
    have nb := OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1.range (by omega : 1024 ≤ G) lk uk up
      (c:=c) (by rw [ec] at et; exact et) lc
    have cond (M : ℕ) (hm : 1 < M)
        (sm : M ≤ 113 ∨ M ∈ [163,167,173,179,181,223,227,229,233,281,331]) :=
      block M hm (sm.imp id (fun h => ⟨by omega,h⟩))
    have pg : 0 < G := by omega
    obtain ⟨_,sr,dv,mr,_,big,rat,_⟩ := structure_of_square hg lg (k:=k) (p:=p) (n:=n) rfl nb
      rest.1.1 rest.1.2 disc.1 disc.2 fail cond W R pw e
    obtain ⟨E,he,ep,wl,wu,rl,rs⟩ := phase hg pg (k:=k) (p:=p) (n:=n) rfl nb.2
      rest.1.1 rest.1.2 disc.1 disc.2 fail pw e big rat
    exact False.elim (apply_window cover hg pg (k:=k) (p:=p) (n:=n) rfl nb.2
      rest.1.1 disc.1 fail e sr dv mr big he ep wl wu rl rs)
  exact sieve G k p q r s t w hg lg uk hp lp up hq eq hr er hw ew es et hv hz hs hy hu h2 rest
    ht lk disc ha hf hz' single block count powers sf (rough_squares fail)


end OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1_H3_R1
