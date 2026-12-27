import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# A237588. The one-doubling equation with five distinct odd prime bases

Source: https://oeis.org/A237588
Credit: @sntntHb for the problem, @TheLightFramework (PR 181733) for the
reduction, and @Topgrace (PR 274730) for the four-prime interval argument
and the precise five-prime question answered here.

This uses the geometric prime-power factors from the Number Rosette
divisor-sum arguments. There is no period computation in this step.
Write N = b². With the exponents of some primes fixed, keep coefficients
A = 3 times their divisor sums and B = 4 times their powers. Each slot
(p,e) still allows every half-exponent at least e. Its lower divisor
ratio is (1 + p + ... + p^(2e)) / p^(2e) and its upper ratio is p/(p-1).
The remaining, unchosen primes are strictly ordered.

A next prime must exceed l/(n-l) for the current lower ratio l/n.
One can strengthen that test using the first three terms of its factor.
For r future primes at least z the upper factor is (z/(z-1))^r, and
the correction 1/(4N) is at most 1/(n*z^(2r)). Integer cross-products
keep this correction in every branch. We split either a finite range
of next primes or a half-exponent into its least value and its tail.
The thresholds 26 and 96 only affect the order of splitting. With one
prime left its exact integer upper bound follows from the correction.
The proof carries A and B as witnesses and maintains the four cached
products l, n, u and v when extending either a prime or an exponent.
Running out of fuel returns false and cannot certify anything.

The induction "sound" below works for any fuel and any such tree.
The numerical lemmas at the end split the calculation into small
kernel evaluations. Each junction checks its exact child states.
-/

namespace FivePrime

/-- A prime base and a lower bound on its half-exponent. -/
structure T where
  p : ℕ
  e : ℕ

def T.t (b : T) := Nat.pow b.p (Nat.mul 2 b.e)

def T.s (b : T) : ℕ := Nat.div (Nat.sub (Nat.mul b.t b.p) 1) (Nat.sub b.p 1)
def T.up (b : T) : T := ⟨b.p,Nat.add b.e 1⟩

/-- Process the least p^(2e+1) first. Soundness needs only permutation invariance. -/
def ins (x : T) : List T → List T
  | [] => [x]
  | y::r => bif Nat.ble (Nat.mul x.t x.p) (Nat.mul y.t y.p) then x::y::r else y::ins x r

/-- Lower ratio l/n and upper ratio u/v from the unresolved slots. -/
structure Stats where
  l : ℕ
  n : ℕ
  u : ℕ
  v : ℕ

def stat : List T → Stats
  | [] => ⟨1,1,1,1⟩
  | b::r => let s := stat r; ⟨Nat.mul b.s s.l,Nat.mul b.t s.n,Nat.mul b.p s.u,Nat.mul (Nat.sub b.p 1) s.v⟩

def enough (u v n : ℕ) : Bool := Nat.ble (Nat.mul v n) (Nat.add (Nat.mul u n) v)
def more (r u v n y : ℕ) : Bool :=
  let a := Nat.pow y r
  enough (Nat.mul u a) (Nat.mul v (Nat.pow (Nat.sub y 1) r)) (Nat.mul (Nat.mul n a) a)

def first (a b : ℕ) := let k := max b a; k+(1-k%2)

-- The product only has to divide the factorial. A missed composite is harmless.
def sieve : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

def couldPrime (j : ℕ) : Bool :=
  Nat.beq (Nat.gcd j sieve) 1 ||
    (Nat.ble j 251 &&
      (Nat.beq (Nat.gcd j 200560490130) 1 ||
        (Nat.ble j 31 && (decide j.Prime))))

def advance : ℕ → ℕ → ℕ
  | 0,j => j
  | n+1,j => bif couldPrime j then j else advance n (Nat.add j 2)

/-- There are r future primes. A zero cap leaves the next prime unbounded. -/
structure Node where
  r : ℕ
  lo : ℕ
  cap : ℕ
  l : ℕ
  n : ℕ
  u : ℕ
  v : ℕ
  slots : List T

inductive Move where
  | done (flag : Bool)
  | fork (s t : Node)
  | push (s : Node)

def addPrime (r l n u v : ℕ) (E : List T) (q : ℕ) : Node :=
  ⟨Nat.sub r 1,Nat.add q 2,0,
   Nat.mul l (Nat.add (Nat.mul q (Nat.add q 1)) 1),Nat.mul n (Nat.mul q q),
   Nat.mul u q,Nat.mul v (Nat.sub q 1),ins ⟨q,1⟩ E⟩

def refineNode (r next cap l n u v : ℕ) (E : List T) : Move :=
  match E with
  | [] => .done false
  | x::xs =>
    .fork
      ⟨r,next,cap,l,n,Nat.mul (Nat.div u x.p) x.s,
        Nat.mul (Nat.div v (Nat.sub x.p 1)) x.t,xs⟩
      ⟨r,next,cap,Nat.mul (Nat.div l x.s) x.up.s,
        Nat.mul n (Nat.mul x.p x.p),u,v,ins x.up xs⟩

def step : Node → Move
  | ⟨r,next,cap,l,n,u,v,E⟩ =>
    bif Nat.ble n l then .done true else
    let minp := first (Nat.add (Nat.div l (Nat.sub n l)) 1) next

    let refineE := refineNode r next cap l n u v E
    let choose := fun (q : ℕ) => Move.push (addPrime r l n u v E q)
    bif Nat.beq r 0 then
      bif enough u v n then refineE else .done true
    else bif Nat.beq r 1 then
      let beginQ := bif Nat.ble (Nat.mul n (Nat.mul minp minp))
          (Nat.mul l (Nat.add (Nat.add (Nat.mul minp minp) minp) 1))
        then Nat.add minp 2 else minp
      bif Nat.ble v u then refineE else
      let last := Nat.div v (Nat.sub v u)
      bif Nat.ble beginQ last then
        bif Nat.ble (Nat.add beginQ 26) last then refineE else
        let q := advance 10 beginQ
        bif Nat.ble q last then
          let s := Nat.add q 2
          bif Nat.ble s last && Nat.ble (advance 10 s) last then refineE else choose q
        else .done true
      else .done true
    else
      let q := advance 10 minp
      let endp := Nat.add (Nat.mul q 9) 1
      bif (!(Nat.beq cap 0) && !(Nat.ble q cap)) || !(more r u v n q) then .done true else
      bif Nat.beq cap 0 && more r u v n endp then refineE else
      let top := bif Nat.beq cap 0 then Nat.sub endp 1 else cap
      bif Nat.ble (Nat.add q 2) top then
        bif Nat.ble top (Nat.add q 96) then
          .fork (addPrime r l n u v E q)
             ⟨r,Nat.add q 2,top,l,n,u,v,E⟩
        else
          let cut := Nat.div (Nat.add q top) 2
          .fork ⟨r,q,cut,l,n,u,v,E⟩ ⟨r,Nat.add cut 1,top,l,n,u,v,E⟩
      else choose q

/-- Only a tree whose every leaf explicitly succeeds is a certificate. -/
def check : ℕ → Node → Bool
  | 0,_ => false
  | f+1,x => match step x with
    | .done z => z
    | .fork s t => check f s && check f t
    | .push s => check f s

private theorem binary {f : ℕ} {x y z : Node} (hy : check f y = true)
    (hz : check f z = true) (h : step x = .fork y z) : check (f+1) x = true := by
  simp only [check, h, hy, hz, Bool.and_self]

private theorem unary {f : ℕ} {x y : Node} (hy : check f y = true)
    (h : step x = .push y) : check (f+1) x = true := by
  rw [check,h]; exact hy

def start (k : ℕ) := check 240 ⟨k,5,0,3,4,3,4,[]⟩
open Finset ArithmeticFunction

private theorem ordinary {x y : ℕ} : Nat.div x y = x / y := rfl

private theorem geom {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (p-1)*(∑ i ∈ range n, p^i)+1=p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih,
        add_comm, ←Nat.succ_mul, show (p-1).succ = p by omega, pow_succ']

private theorem T.sum_rule (b : T) (hp : 2 ≤ b.p) :
    b.s = ∑ i ∈ range (2*b.e+1), b.p^i := by
  simp only [s,t,Nat.mul_eq,Nat.pow_eq,Nat.sub_eq,ordinary]
  rw [← pow_succ,←geom hp (2*b.e+1),Nat.add_sub_cancel]
  exact Nat.div_eq_of_eq_mul_right (by omega) rfl

private theorem T.identity (b : T) (hp : 2 ≤ b.p) :
    (b.p-1)*b.s+1=b.p*b.t := by
  rw [T.sum_rule b hp,geom hp,pow_succ'];rfl

private theorem T.pos (b : T) (hp : 2 ≤ b.p) : 0 < b.t := by
  exact pow_pos (by omega : 0<b.p) _

private theorem grow {p i j : ℕ} (hp : 2 ≤ p) (h : i ≤ j) :
    (T.mk p i).t ≤ (T.mk p j).t ∧
    (T.mk p i).s*(T.mk p j).t ≤ (T.mk p i).t*(T.mk p j).s := by
  let a := T.mk p i
  let b := T.mk p j
  have ht : a.t ≤ b.t := Nat.pow_le_pow_right (by omega : 0 < p) (Nat.mul_le_mul_left 2 h)
  have ea : (p-1)*a.s+1 = p*a.t := a.identity hp
  have eb : (p-1)*b.s+1 = p*b.t := b.identity hp
  have eq : (p-1)*(a.s*b.t)+b.t = (p-1)*(a.t*b.s)+a.t := by
    calc
      _ = ((p-1)*a.s+1)*b.t := by ring
      _ = ((p-1)*b.s+1)*a.t := by rw [ea,eb];ring
      _ = _ := by ring
  refine ⟨ht,Nat.le_of_mul_le_mul_left ?_ (by omega : 0<p-1)⟩
  change (p-1)*(a.s*b.t) ≤ (p-1)*(a.t*b.s)
  omega

private theorem compare {p z i : ℕ} (hz : 2 ≤ z) (hle : z ≤ p) :
    (T.mk p i).s * (z-1) ≤ (T.mk p i).t * z := by
  let b := T.mk p i
  have hp : 2 ≤ p := by omega
  have id : (p-1)*b.s+1=p*b.t := b.identity hp
  have rel : p*(z-1) ≤ (p-1)*z := by
    rw [Nat.mul_sub_left_distrib,Nat.sub_mul,one_mul,mul_one];omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<p-1)
  calc
    _ = (p-1)*b.s * (z-1) := by rw [mul_assoc]
    _ ≤ p*b.t * (z-1) := Nat.mul_le_mul_right _ (by omega)
    _ = p*(z-1)*b.t := by ring
    _ ≤ (p-1)*z*b.t := Nat.mul_le_mul_right _ rel
    _ = (p-1)*(b.t*z) := by ring

private theorem base12 {p i : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) :
    p*p ≤ (T.mk p i).t ∧
    (p*p+p+1)*(T.mk p i).t ≤ p*p*(T.mk p i).s := by
  have h := grow hp hi
  have s : (T.mk p 1).s = p*p+p+1 := by
    rw [T.sum_rule _ hp]
    change (∑ i ∈ range 3,p^i) = _
    simp [Finset.sum_range_succ]
    ring
  rw [s,show (T.mk p 1).t=p*p from pow_two p] at h
  exact h

private def zs (V : ℕ → ℕ) (P : List ℕ) : ℕ :=
  (P.map fun p => (T.mk p (V p)).s).prod
private def zt (V : ℕ → ℕ) (P : List ℕ) : ℕ :=
  (P.map fun p => (T.mk p (V p)).t).prod

private theorem zs_cons (V : ℕ → ℕ) (p : ℕ) (P : List ℕ) :
    zs V (p::P) = (T.mk p (V p)).s * zs V P := by simp [zs]
private theorem zt_cons (V : ℕ → ℕ) (p : ℕ) (P : List ℕ) :
    zt V (p::P) = (T.mk p (V p)).t * zt V P := by simp [zt]

private def Valid (V : ℕ → ℕ) (E : List T) : Prop :=
    ∀ x ∈ E, 2 ≤ x.p ∧ 1 ≤ x.e ∧ x.e ≤ V x.p

private def Future (V : ℕ → ℕ) (P : List ℕ) : Prop :=
    ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ 1 ≤ V p

private theorem perm_ins (x : T) (E : List T) : (ins x E).Perm (x::E) := by
  induction E with
  | nil => simp [ins]
  | cons y E ih =>
    rw [ins,Bool.cond_eq_ite]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y E)

private theorem ins_ok {V : ℕ → ℕ} {x : T} {E : List T} (h : Valid V E)
    (hx : 2 ≤ x.p ∧ 1 ≤ x.e ∧ x.e ≤ V x.p) : Valid V (ins x E) := by
  intro w hw
  rcases List.mem_cons.mp ((perm_ins x E).mem_iff.mp hw) with rfl|hw
  · exact hx
  · exact h w hw

private theorem ins_s (V : ℕ → ℕ) (x : T) (E : List T) :
    zs V ((ins x E).map T.p) = (T.mk x.p (V x.p)).s * zs V (E.map T.p) := by
  rw [←zs_cons]
  exact (((perm_ins x E).map T.p).map (fun p => (T.mk p (V p)).s)).prod_eq

private theorem ins_t (V : ℕ → ℕ) (x : T) (E : List T) :
    zt V ((ins x E).map T.p) = (T.mk x.p (V x.p)).t * zt V (E.map T.p) := by
  rw [←zt_cons]
  exact (((perm_ins x E).map T.p).map (fun p => (T.mk p (V p)).t)).prod_eq

private theorem cross {a b c d w x y z : ℕ} (h : a*b ≤ c*d) (g : w*x ≤ y*z) :
    a*w * (b*x) ≤ c*y * (d*z) := by
  rw [mul_mul_mul_comm a w b x, mul_mul_mul_comm c y d z]
  exact Nat.mul_le_mul h g

private theorem valid_estimates {V : ℕ → ℕ} {E : List T} (h : Valid V E) :
    0 < (stat E).n ∧ (stat E).n ≤ zt V (E.map T.p) ∧
    (stat E).l * zt V (E.map T.p) ≤ (stat E).n * zs V (E.map T.p) ∧
    zs V (E.map T.p) * (stat E).v ≤ zt V (E.map T.p) * (stat E).u := by
  induction E with
  | nil => simp [stat,zs,zt]
  | cons x E ih =>
    obtain ⟨hp,_,hi⟩ := h x (by simp)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    obtain ⟨ht,hg⟩ := grow hp hi
    simp only [stat,List.map_cons,zs_cons,zt_cons]
    exact ⟨Nat.mul_pos (x.pos hp) h₁,Nat.mul_le_mul ht h₂,cross hg h₃,
      cross (compare hp (le_refl x.p)) h₄⟩

private theorem future_gt {V : ℕ → ℕ} {P : List ℕ} (h : Future V P) :
    0 < zt V P ∧ zt V P ≤ zs V P := by
  induction P with
  | nil => simp [zs,zt]
  | cons p P ih =>
    have hp : 2 ≤ p := (h p (by simp)).1.two_le
    obtain ⟨ht,hs⟩ := ih fun x hx => h x (List.mem_cons_of_mem p hx)
    have he := (grow hp (Nat.zero_le (V p))).2
    have e0 : (T.mk p 0).s = 1 := by rw [T.sum_rule _ hp]; simp
    rw [e0,show (T.mk p 0).t=1 by simp [T.t],one_mul,one_mul] at he
    rw [zt_cons,zs_cons]
    exact ⟨Nat.mul_pos (T.pos _ hp) ht,Nat.mul_le_mul he hs⟩

private theorem future_min {V : ℕ → ℕ} {p : ℕ} {P : List ℕ} (h : Future V (p::P)) :
    (p*p+p+1)*zt V (p::P) ≤ p*p*zs V (p::P) := by
  obtain ⟨hp,_,hi⟩ := h p (by simp)
  have ht := (future_gt (V:=V) (P:=P) fun x hx => h x (List.mem_cons_of_mem p hx)).2
  rw [zt_cons,zs_cons,←mul_assoc,←mul_assoc _ _ (zs V P)]
  exact Nat.mul_le_mul (base12 hp.two_le hi).2 ht

private theorem future_max {V : ℕ → ℕ} {P : List ℕ} (h : Future V P)
    {z : ℕ} (hz : 2 ≤ z) (hle : ∀ p ∈ P, z ≤ p) :
    z^P.length * z^P.length ≤ zt V P ∧
    zs V P * (z-1)^P.length ≤ zt V P * z^P.length := by
  induction P with
  | nil => simp [zs,zt]
  | cons p P ih =>
    obtain ⟨hp,_,hi⟩ := h p (by simp)
    have hzp := hle p (by simp)
    obtain ⟨ht,hs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem p hx))
      (fun x hx => hle x (List.mem_cons_of_mem p hx))
    simp only [List.length_cons,pow_succ',zt_cons,zs_cons]
    rw [mul_mul_mul_comm z _ z]
    exact ⟨Nat.mul_le_mul ((Nat.mul_le_mul hzp hzp).trans (base12 hp.two_le hi).1) ht,
      cross (compare hz hzp) hs⟩

private def Sol (V : ℕ → ℕ) (A B : ℕ) (E : List T) (P : List ℕ) : Prop :=
  A * zs V (E.map T.p) * zs V P + 1 = B * zt V (E.map T.p) * zt V P

-- Combine the slot lower bound with the contribution of all future primes.
private theorem low {V : ℕ → ℕ} {A B : ℕ} {E : List T} {P : List ℕ}
    (h : Sol V A B E P) (good : Valid V E) {a b : ℕ} (hb : 0 < b)
    (ht : a*zt V P ≤ b*zs V P) :
    A*(stat E).l*a < B*(stat E).n*b := by
  obtain ⟨hs,_,hc,_⟩ := valid_estimates good
  let X := zs V (E.map T.p)
  let Y := zt V (E.map T.p)
  let s := stat E
  have hlt : A*X*zs V P < B*Y*zt V P := Nat.lt_of_succ_le (le_of_eq h)
  apply Nat.lt_of_mul_lt_mul_right (a:=Y*zt V P)
  calc
    A*s.l*a*(Y*zt V P) = A*(s.l*a*(Y*zt V P)) := by ring
    _ ≤ A*(s.n*b*(X*zs V P)) := Nat.mul_le_mul_left A (cross hc ht)
    _ = A*X*zs V P*(s.n*b) := by ring
    _ < B*Y*zt V P*(s.n*b) := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hs hb)
    _ = _ := by ring

-- Preserve the +1 correction at a smaller denominator.
private theorem scale {m a u v w : ℕ} (h : a+1=m) (hw : w ≤ m) (ha : a*v ≤ m*u) :
    enough u v w = true := by
  have hm : 0 < m := by omega
  have d : m*v ≤ m*u+v := by rw [←h,add_mul,one_mul]; rw [←h] at ha;omega
  unfold enough
  simp only [Nat.ble_eq,Nat.mul_eq,Nat.add_eq]
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m*(v*w) = m*v*w := by ring
    _ ≤ (m*u+v)*w := Nat.mul_le_mul_right _ d
    _ = m*(u*w)+v*w := by ring
    _ ≤ m*(u*w)+v*m := Nat.add_le_add_left (Nat.mul_le_mul_left v hw) _
    _ = _ := by ring

private theorem high {V : ℕ → ℕ} {A B : ℕ} {E : List T} {P : List ℕ}
    (h : Sol V A B E P) (good : Valid V E) (future : Future V P)
    {z : ℕ} (hz : 2 ≤ z) (hle : ∀ p ∈ P, z ≤ p) :
    more P.length (A*(stat E).u) (B*(stat E).v) (B*(stat E).n) z = true := by
  obtain ⟨_,hn,_,hc⟩ := valid_estimates good
  obtain ⟨ht,hu⟩ := future_max future hz hle
  let X := zs V (E.map T.p)
  let Y := zt V (E.map T.p)
  let s := stat E
  simp only [more,Nat.pow_eq,Nat.mul_eq,Nat.sub_eq]
  apply scale h
  · rw [mul_assoc (B * (stat E).n)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left B hn) ht
  · calc
      A*X*zs V P*(B*s.v*(z-1)^P.length) =
          A*B*((X*zs V P)*(s.v*(z-1)^P.length)) := by ring
      _ ≤ A*B*((Y*zt V P)*(s.u*z^P.length)) := Nat.mul_le_mul_left _ (cross hc hu)
      _ = _ := by ring

set_option maxRecDepth 8192 in
private theorem sieve_dvd : sieve ∣ Nat.factorial 251 := by decide +kernel

private theorem could (j : ℕ) (hp : j.Prime) : couldPrime j = true := by
  simp only [couldPrime,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq]
  by_cases h : j ≤ 251
  · refine Or.inr ⟨h,?_⟩
    by_cases h' : j ≤ 31
    · exact Or.inr ⟨h',hp⟩
    · have hh : 200560490130 ∣ Nat.factorial 31 := by decide +kernel
      exact Or.inl (hp.coprime_iff_not_dvd.mpr
        (fun hd => h' (hp.dvd_factorial.mp (dvd_trans hd hh)))).gcd_eq_one
  · exact Or.inl (hp.coprime_iff_not_dvd.mpr
      (fun hd => h (hp.dvd_factorial.mp (dvd_trans hd sieve_dvd)))).gcd_eq_one

private theorem advance_min (k j : ℕ) : j ≤ advance k j ∧ advance k j % 2 = j % 2 := by
  induction k generalizing j with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ k ih =>
    rw [advance,Bool.cond_eq_ite,Nat.add_eq]
    split
    · simp
    · have := ih (j+2); omega

private theorem advance_le {j p : ℕ} (k : ℕ) (hp : p.Prime) (ho : p%2=1)
    (hj : j%2=1) (hle : j ≤ p) : advance k j ≤ p := by
  induction k generalizing j with
  | zero => exact hle
  | succ k ih =>
    rw [advance,Bool.cond_eq_ite,Nat.add_eq]
    split
    · exact hle
    · rename_i hd
      have hne : j ≠ p := by
        rintro rfl
        exact hd (could j hp)
      exact ih (by omega) (by omega)

private theorem first_ok {l n k p : ℕ} (ho : p%2=1)
    (hk : k ≤ p) (hn : l < n) (hb : l*(p*p+p+1)<n*(p*p)) :
    let q := first (l/(n-l)+1) k
    k ≤ q ∧ q%2=1 ∧ q ≤ p := by
  have hh : p*l < p*(p*(n-l)) := by
    have e : p*(p*(n-l)) = n*(p*p)-l*(p*p) := by
      rw [←mul_assoc p p,Nat.mul_sub_left_distrib,mul_comm _ n,mul_comm _ l]
    rw [e,mul_comm p l]
    rw [Nat.mul_add,Nat.mul_add,mul_one] at hb
    omega
  have hv : l/(n-l) < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_of_mul_lt_mul_left hh)
  unfold first
  dsimp only
  omega

private theorem next_ok {l n k p r : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hk : k ≤ p) (hn : l < n) (hb : l*(p*p+p+1)<n*(p*p)) :
    let d := first (l/(n-l)+1) k
    let q := advance 10 (if r=1 ∧ n*(d*d) ≤ l*(d*d+d+1) then d+2 else d)
    k ≤ q ∧ q%2=1 ∧ q ≤ p := by
  let d := first (l/(n-l)+1) k
  have info : k ≤ d ∧ d%2=1 ∧ d ≤ p := first_ok ho hk hn hb
  let u := if r=1 ∧ n*(d*d) ≤ l*(d*d+d+1) then d+2 else d
  have aux : k ≤ u ∧ u%2=1 ∧ u ≤ p := by
    unfold u
    split
    · rename_i h
      have : d ≠ p := by intro he; rw [he] at h; omega
      omega
    · exact info
  obtain ⟨ha,hj⟩ := advance_min 10 u
  exact ⟨aux.1.trans ha, hj.trans aux.2.1, advance_le _ hp ho aux.2.1 aux.2.2⟩

-- Propagate an actual factorization through the computed search tree.
private structure Fits (V : ℕ → ℕ) (P : List ℕ) (r k b A B : ℕ) (E : List T) : Prop where
  good : Valid V E
  future : Future V P
  pairs : P.Pairwise (· < ·)
  len : P.length = r
  lower : 2 ≤ k
  head : ∀ p ∈ P, k ≤ p
  cap : ∀ p ps, P = p::ps → b = 0 ∨ p ≤ b
  last : r = 1 → b = 0
  sol : Sol V A B E P

private def state (r k b A B : ℕ) (E : List T) : Node :=
  ⟨r,k,b,A*(stat E).l,B*(stat E).n,A*(stat E).u,B*(stat E).v,E⟩

private def Alive (x : Node) : Prop :=
  ∃ V P r k b A B E, Fits V P r k b A B E ∧ x = state r k b A B E

private theorem alive {V : ℕ → ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V P r k b A B E) : Alive (state r k b A B E) :=
  ⟨_,_,_,_,_,_,_,_,h,rfl⟩

private theorem stat_ins (x : T) (E : List T) :
    stat (ins x E) = stat (x::E) := by
  induction E with
  | nil => rfl
  | cons y E ih =>
    rw [ins,Bool.cond_eq_ite]
    split
    · rfl
    · rw [stat,ih]
      simp only [stat,Nat.mul_eq,Nat.sub_eq]
      congr 1 <;> ring

private theorem vn {V : ℕ → ℕ} {E : List T} (h : Valid V E) : (stat E).v ≤ (stat E).n := by
  induction E with
  | nil => exact le_rfl
  | cons x E ih =>
    obtain ⟨hp,hi,_⟩ := h x (by simp)
    have hp' : x.p ≤ x.t := by
      change x.p ≤ x.p ^ (2*x.e)
      exact (pow_one x.p).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.mul_le_mul (Nat.le_trans (Nat.sub_le x.p 1) hp')
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem add_eq (r A B q : ℕ) (E : List T) (hq : 2 ≤ q) :
    addPrime r (A*(stat E).l) (B*(stat E).n) (A*(stat E).u) (B*(stat E).v) E q =
      state (r-1) (q+2) 0 A B (ins ⟨q,1⟩ E) := by
  have hs : (T.mk q 1).s = q*(q+1)+1 := by
    rw [T.sum_rule _ hq]
    change (∑ i ∈ Finset.range 3, q^i) = _
    simp [Finset.sum_range_succ]
    ring
  have ht : (T.mk q 1).t = q*q := pow_two q
  unfold addPrime state
  rw [stat_ins,stat]
  simp only [hs,ht,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  congr 1 <;> ring

private def Remains : Move → Prop
  | .done z => z = false
  | .fork x y => Alive x ∨ Alive y
  | .push x => Alive x


private theorem positive_s (x : T) (hp : 2 ≤ x.p) : 0 < x.s := by
  have h := x.identity hp
  have ht := x.pos hp
  have hv := Nat.mul_le_mul hp ht
  by_contra! no
  rw [Nat.eq_zero_of_le_zero no,mul_zero] at h
  omega

private theorem refine_exp {V : ℕ → ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V P r k b A B E) :
    Remains (refineNode r k b (A*(stat E).l) (B*(stat E).n)
      (A*(stat E).u) (B*(stat E).v) E) := by
  cases E with
  | nil => rfl
  | cons x xs =>
    obtain ⟨hp,hi,hv⟩ := h.good x (by simp)
    have gg : Valid V xs := fun y hy => h.good y (List.mem_cons_of_mem x hy)
    have he := h.sol
    simp only [Sol,List.map_cons,zs_cons,zt_cons] at he
    rw [refineNode,Remains]
    by_cases hd : x.e = V x.p
    · left
      have pin : Fits V P r k b (A*x.s) (B*x.t) xs := by
        refine ⟨gg,h.future,h.pairs,h.len,h.lower,h.head,h.cap,h.last,?_⟩
        rw [←hd] at he
        unfold Sol
        simpa only [mul_assoc] using he
      have cut (a c z : ℕ) (hz : 0 < z) : a*(z*c)/z = a*c := by
        rw [mul_left_comm, Nat.mul_div_cancel_left _ hz]
      have hu := cut A (stat xs).u x.p (by omega)
      have hw := cut B (stat xs).v (x.p-1) (by omega)
      have ha := alive pin
      simp only [state,stat,Nat.mul_eq,Nat.sub_eq,ordinary,hu,hw] at ha ⊢
      simpa only [mul_comm,mul_assoc,mul_left_comm] using ha
    · right
      have hh : 2 ≤ x.up.p ∧ 1 ≤ x.up.e ∧ x.up.e ≤ V x.p := by
        simp only [T.up,Nat.add_eq]
        omega
      have tail : Fits V P r k b A B (ins x.up xs) := by
        refine ⟨ins_ok gg hh,h.future,h.pairs,h.len,h.lower,h.head,h.cap,h.last,?_⟩
        rw [Sol,ins_s,ins_t]
        exact he
      have div : A*(x.s*(stat xs).l)/x.s = A*(stat xs).l := by
        rw [mul_left_comm,Nat.mul_div_cancel_left _ (positive_s x hp)]
      have ht : x.up.t = x.t*(x.p*x.p) := by
        change x.p ^ (2*(x.e+1)) = x.p^(2*x.e) * (x.p*x.p)
        rw [mul_add,mul_one,pow_add,pow_two]
      have hx : x.up.p=x.p := rfl
      have ha := alive tail
      simp only [state,stat_ins,stat,Nat.mul_eq,Nat.sub_eq,ordinary,div,ht,hx] at ha ⊢
      simpa only [mul_comm,mul_assoc,mul_left_comm] using ha

private theorem commit {V : ℕ → ℕ} {p : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) :
    Alive (state (r-1) (p+2) 0 A B (ins ⟨p,1⟩ E)) := by
  obtain ⟨hp,h5,hi⟩ := h.future p (by simp)
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have pair := List.pairwise_cons.mp h.pairs
  have future : Future V P := fun x hx => h.future x (List.mem_cons_of_mem p hx)
  have gx : Valid V (ins ⟨p,1⟩ E) := ins_ok h.good ⟨hp.two_le,le_rfl,hi⟩
  apply alive (V:=V) (P:=P)
  refine ⟨gx,future,pair.2,?_,?_,?_,fun _ _ _ => Or.inl rfl,fun _ => rfl,?_⟩
  · have hh := h.len
    rw [List.length_cons] at hh
    omega
  · exact Nat.le_add_left _ _
  · intro x hx
    obtain ⟨px,hx5,_⟩ := future x hx
    have := px.eq_two_or_odd.resolve_left (by omega)
    have := pair.1 x hx
    change p+2 ≤ x
    omega
  · have he := h.sol
    rw [Sol,zs_cons,zt_cons] at he
    rw [Sol,ins_s,ins_t]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using he

private theorem head_lo {p : ℕ} {P : List ℕ}
    (h : (p::P).Pairwise (· < ·)) {q : ℕ} (hle : q ≤ p) :
    ∀ j ∈ p::P, q ≤ j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hle
  · exact hle.trans ((List.pairwise_cons.mp h).1 j hj).le

private theorem head_more {V : ℕ → ℕ} {p : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) {z : ℕ} (hz : 2 ≤ z) (hle : z ≤ p) :
    more r (A*(stat E).u) (B*(stat E).v) (B*(stat E).n) z = true := by
  rw [← h.len]
  exact high h.sol h.good h.future hz (head_lo h.pairs hle)

-- When a last prime is still missing, the positive correction is smaller
-- than one unit of the cross product. This gives an integer upper endpoint.
private theorem last_bound {V : ℕ → ℕ} {p : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) (hr : r=1)
    (hu : A*(stat E).u < B*(stat E).v) :
    p ≤ (B*(stat E).v)/(B*(stat E).v - A*(stat E).u) := by
  let u := A*(stat E).u
  let v := B*(stat E).v
  let n := B*(stat E).n
  have hle : v ≤ n := Nat.mul_le_mul_left _ (vn h.good)
  have hq := (h.future p (by simp)).1.two_le
  have he := head_more h hq (le_refl p)
  rw [hr] at he
  simp only [more,enough,Nat.ble_eq,Nat.pow_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,pow_one] at he
  change v*(p-1)*(n*p*p) ≤ u*p*(n*p*p)+v*(p-1) at he
  change u < v at hu
  have hh : v*(p-1) < n*p*p := by
    calc
      v*(p-1) < v*p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ n*p := Nat.mul_le_mul_right _ hle
      _ ≤ n*p*p := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : v*(p-1) ≤ u*p := by
    by_contra! bad
    have hz := Nat.mul_le_mul_right (n*p*p) (show u*p+1 ≤ v*(p-1) from bad)
    rw [add_mul,one_mul] at hz
    omega
  change p ≤ v/(v-u)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_sub_left_distrib,mul_comm p v,mul_comm p u]
  rw [Nat.mul_sub_left_distrib,mul_one] at h₁
  omega

private theorem last_possible {V : ℕ → ℕ} {p : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) (hr : r=1) (hn : A*(stat E).l < B*(stat E).n) :
    let l := A*(stat E).l
    let n := B*(stat E).n
    let u := A*(stat E).u
    let v := B*(stat E).v
    let d := first (l/(n-l)+1) k
    let z := if n*(d*d) ≤ l*(d*d+d+1) then d+2 else d
    let last := v/(v-u)
    let q := advance 10 z
    z ≤ q ∧ q%2=1 ∧ 2 ≤ q ∧ q ≤ p ∧
       (u < v → p ≤ last) ∧ (q ≠ p → advance 10 (q+2) ≤ p) := by
  obtain ⟨hp,hp5,_⟩ := h.future p (by simp)
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have ht := low h.sol h.good (b:=p*p) (Nat.mul_pos hp.pos hp.pos) (future_min h.future)
  have hq := next_ok (r:=1) hp ho (h.head p (by simp)) hn ht
  simp only [true_and] at hq
  dsimp only
  refine ⟨(advance_min 10 _).1,hq.2.1,h.lower.trans hq.1,hq.2.2,last_bound h hr,?_⟩
  intro hne
  exact advance_le _ hp ho (by omega) (by omega)

private theorem narrow {V : ℕ → ℕ} {p : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) (hr : r ≠ 1)
    {z c : ℕ} (hz : 2 ≤ z) (hle : z ≤ p) (hc : p ≤ c) :
    Alive (state r z c A B E) := by
  apply alive (V:=V) (P:=p::P)
  refine ⟨h.good,h.future,h.pairs,h.len,hz,head_lo h.pairs hle,?_,fun e => (hr e).elim,h.sol⟩
  intro x xs hx
  cases hx
  exact Or.inr hc

private theorem partition {V : ℕ → ℕ} {p q top : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) (hr : r ≠ 1)
    (hq : 2 ≤ q) (ho : q%2=1) (hle : q ≤ p) (htop : p ≤ top) :
    let l := A*(stat E).l
    let n := B*(stat E).n
    let u := A*(stat E).u
    let v := B*(stat E).v
    let cut := (q+top)/2
    Remains (if q+2 ≤ top then
      if top ≤ q+96 then
        Move.fork (addPrime r l n u v E q) (state r (q+2) top A B E)
      else Move.fork (state r q cut A B E) (state r (cut+1) top A B E)
    else .push (addPrime r l n u v E q)) := by
  dsimp only
  rw [add_eq r A B q E hq]
  obtain ⟨hp,h5,_⟩ := h.future p (by simp)
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  split
  · split
    · rcases eq_or_ne q p with rfl | hne
      · exact Or.inl (commit h)
      · exact Or.inr (narrow h hr (by omega) (by omega) htop)
    · by_cases hc : p ≤ (q+top)/2
      · exact Or.inl (narrow h hr hq hle hc)
      · exact Or.inr (narrow h hr (by omega) (by omega) htop)
  · have eq : q=p := by omega
    subst q
    exact commit h

private theorem many_range {V : ℕ → ℕ} {p q : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) (hr : r ≠ 1)
    (hq : 2 ≤ q) (ho : q%2=1) (hle : q ≤ p) :
    let l := A*(stat E).l
    let n := B*(stat E).n
    let u := A*(stat E).u
    let v := B*(stat E).v
    let y := q*9+1
    let top := if b=0 then y-1 else b
    let cut := (q+top)/2
    Remains (if (b≠0 ∧ b<q) ∨ more r u v n q = false then Move.done true else
      if b=0 ∧ more r u v n y = true then refineNode r k b l n u v E else
      if q+2 ≤ top then
        if top ≤ q+96 then
          Move.fork (addPrime r l n u v E q) (state r (q+2) top A B E)
        else Move.fork (state r q cut A B E) (state r (cut+1) top A B E)
      else .push (addPrime r l n u v E q)) := by
  let y := q*9+1
  let top := if b=0 then y-1 else b
  let n := B*(stat E).n
  let u := A*(stat E).u
  let v := B*(stat E).v
  have hy : 2 ≤ y := by unfold y;omega
  have cap := h.cap p P rfl
  have ok : ¬ ((b≠0 ∧ b<q) ∨ more r u v n q = false) := by
    rintro (h₁|h₂)
    · omega
    · exact Bool.noConfusion ((head_more h hq hle).symm.trans h₂)
  dsimp only
  rw [if_neg ok]
  by_cases hc : b=0 ∧ more r u v n y = true
  · rw [if_pos hc]
    exact refine_exp h
  · rw [if_neg hc]
    have ht : p ≤ top := by
      have hx : b=0 → p<y := fun hb => Nat.lt_of_not_ge fun hge => hc ⟨hb,head_more h hy hge⟩
      unfold top
      split <;> omega
    exact partition h hr hq ho hle ht

private theorem beq_false (a b : ℕ) : (Nat.beq a b = false) = (a ≠ b) := by
  rw [←Bool.not_eq_true,Nat.beq_eq]

private theorem ble_false (a b : ℕ) : (Nat.ble a b = false) = (b < a) := by
  rw [←Bool.not_eq_true,Nat.ble_eq,Nat.not_le]

private theorem end_range {V : ℕ → ℕ} {p : ℕ} {P : List ℕ} {r k b A B : ℕ} {E : List T}
    (h : Fits V (p::P) r k b A B E) (hr : r=1) (hn : A*(stat E).l < B*(stat E).n) :
    let l := A*(stat E).l
    let n := B*(stat E).n
    let u := A*(stat E).u
    let v := B*(stat E).v
    let d := first (l/(n-l)+1) k
    let z := if n*(d*d) ≤ l*(d*d+d+1) then d+2 else d
    let last := v/(v-u)
    let q := advance 10 z
    Remains (if v ≤ u then refineNode r k b l n u v E else
      if z ≤ last then
        if z+26 ≤ last then refineNode r k b l n u v E else
        if q ≤ last then
          if q+2 ≤ last ∧ advance 10 (q+2) ≤ last then refineNode r k b l n u v E
          else Move.push (addPrime r l n u v E q)
        else Move.done true
      else Move.done true) := by
  let l := A*(stat E).l
  let n := B*(stat E).n
  let u := A*(stat E).u
  let v := B*(stat E).v
  let d := first (l/(n-l)+1) k
  let z := if n*(d*d) ≤ l*(d*d+d+1) then d+2 else d
  let last := v/(v-u)
  let q := advance 10 z
  have data : z ≤ q ∧ q%2=1 ∧ 2 ≤ q ∧ q ≤ p ∧
      (u < v → p ≤ last) ∧ (q ≠ p → advance 10 (q+2) ≤ p) := last_possible h hr hn
  obtain ⟨hz,_,hq,hp,hmax,hnext⟩ := data
  dsimp only
  by_cases hv : v ≤ u
  · rw [if_pos hv]
    exact refine_exp h
  rw [if_neg hv]
  have htop := hmax (Nat.lt_of_not_ge hv)
  rw [if_pos (hz.trans (hp.trans htop))]
  by_cases hw : z+26 ≤ last
  · rw [if_pos hw]
    exact refine_exp h
  rw [if_neg hw, if_pos (hp.trans htop)]
  by_cases hc : q+2 ≤ last ∧ advance 10 (q+2) ≤ last
  · rw [if_pos hc]
    exact refine_exp h
  rw [if_neg hc]
  have he : q=p := by
    by_contra ne
    have ha := (hnext ne).trans htop
    exact hc ⟨(advance_min 10 _).1.trans ha,ha⟩
  rw [add_eq r A B q E hq,he]
  exact commit h

private theorem step_sol {x : Node} (hx : Alive x) : Remains (step x) := by
  obtain ⟨V,P,r,k,b,A,B,E,h,rfl⟩ := hx
  have hz := low h.sol h.good (a:=1) (b:=1) (by decide)
    (by simpa using (future_gt h.future).2)
  rw [mul_one,mul_one] at hz
  unfold state
  rw [step.eq_def]
  simp only [Bool.cond_eq_ite,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Nat.ble_eq,Nat.beq_eq,beq_false,ble_false,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,ordinary]
  rw [if_neg (Nat.not_le.mpr hz)]
  cases P with
  | nil =>
    have hr : r=0 := h.len.symm
    have hy := high h.sol h.good h.future (z:=2) (by decide) (by simp)
    simp only [List.length_nil,more,Nat.mul_eq,Nat.pow_eq,pow_zero,mul_one] at hy
    rw [if_pos hr,if_pos hy]
    exact refine_exp h
  | cons p P =>
    have hr : r ≠ 0 := by have := h.len; rw [List.length_cons] at this; omega
    rw [if_neg hr]
    by_cases hs : r=1
    · rw [if_pos hs]
      exact end_range h hs hz
    rw [if_neg hs]
    obtain ⟨hp,hp5,_⟩ := h.future p (by simp)
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    have ht := low h.sol h.good (b:=p*p) (Nat.mul_pos hp.pos hp.pos) (future_min h.future)
    have hq := next_ok (r:=r) hp ho (h.head p (by simp)) hz ht
    simp only [hs,false_and,if_false] at hq
    exact many_range h hs (h.lower.trans hq.1) hq.2.1 hq.2.2

private theorem sound {f : ℕ} {x : Node} (hx : Alive x) (hc : check f x = true) :
    False := by
  induction f generalizing x with
  | zero => simp [check] at hc
  | succ f ih =>
    have h := step_sol hx
    rw [check] at hc
    cases he : step x with
    | done z => rw [he,Remains] at h; simp [he,h] at hc
    | fork a b =>
      rw [he,Remains] at h
      simp only [he,Bool.and_eq_true] at hc
      exact h.elim (fun ha => ih ha hc.1) (fun hb => ih hb hc.2)
    | push a =>
      rw [he,Remains] at h
      rw [he] at hc
      exact ih h hc

open ArithmeticFunction

-- Normalize the divisor sum and the square using unique factorization.
private theorem promote (b : ℕ) (hb : b ≠ 0)
    (hmin : 3 < (b*b).minFac) (card : (b*b).primeFactors.card = 5)
    (eq : 3 * sigma 1 (b*b) + 1 = 4*(b*b)) : Alive (state 5 5 0 3 4 []) := by
  let P := b.primeFactors.sort (· ≤ ·)
  let V := fun p => b.factorization p
  have hn := pow_ne_zero 2 hb
  have hσ : zs V P = sigma 1 (b^2) := by
    unfold zs P
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset,
      sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
      Nat.primeFactors_pow b (by decide)]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [T.sum_rule _ (Nat.prime_of_mem_primeFactors hp).two_le]
    simp [Nat.factorization_pow,V]
  have ht : zt V P = b^2 := by
    unfold zt P
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
    have h := Nat.prod_primeFactors_pow_factorization hn
    rw [Nat.primeFactors_pow b (by decide)] at h
    simpa [Nat.factorization_pow,T.t,Nat.pow_eq,Nat.mul_eq,V] using h.symm
  rw [←pow_two,Nat.primeFactors_pow b (by decide)] at card
  apply alive (V:=V) (P:=P)
  refine ⟨?_,?_,b.primeFactors.sortedLT_sort.pairwise,?_,by decide,
    ?_,fun _ _ _ => Or.inl rfl,fun _ => rfl,?_⟩
  · exact fun x hx => False.elim (List.not_mem_nil hx)
  · intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_sort (· ≤ ·) |>.mp hp)
    have hlt := Nat.minFac_le_of_dvd h.two_le (dvd_mul_of_dvd_left hd b)
    have := h.eq_two_or_odd
    exact ⟨h,by omega,h.factorization_pos_of_dvd hb hd⟩
  · simpa [P] using card
  · intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_sort (· ≤ ·) |>.mp hp)
    have hlt := Nat.minFac_le_of_dvd h.two_le (dvd_mul_of_dvd_left hd b)
    have := h.eq_two_or_odd
    change 5 ≤ p
    omega
  · rw [Sol,hσ,ht,pow_two]
    simpa [zs,zt] using eq

theorem exclude (cert : start 5 = true) (b : ℕ) (hb : 1 < b)
    (hmin : 3 < (b*b).minFac) (card : (b*b).primeFactors.card = 5) :
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b) :=
  fun eq => sound (promote b (by omega) hmin card eq) (f:=240) cert

end FivePrime

-- Evaluation certificates and their exact junctions.
namespace FivePrime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert0 : check 225 ⟨2,33311,37474,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert1 : check 225 ⟨2,37475,41638,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert2 : check 226 ⟨2,33311,41638,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  binary cert0 cert1 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert3 : check 226 ⟨2,41639,49966,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert4 : check 227 ⟨2,33311,49966,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  binary cert2 cert3 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert5 : check 226 ⟨2,49987,58304,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert6 : check 226 ⟨2,58305,66622,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert7 : check 227 ⟨2,49967,66622,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  binary cert5 cert6 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert8 : check 228 ⟨2,33311,66622,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  binary cert4 cert7 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert9 : check 228 ⟨2,66623,99933,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert10 : check 229 ⟨2,33311,99933,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  binary cert8 cert9 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert11 : check 229 ⟨2,99934,166555,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert12 : check 230 ⟨2,33311,166555,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  binary cert10 cert11 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert13 : check 230 ⟨2,166556,299799,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert14 : check 231 ⟨2,85,0,199086123,199092100,2369733,2369800,[⟨83,1⟩]⟩ = true :=
  binary cert12 cert13 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert15 : check 231 ⟨2,85,0,57547562349,57537616900,131223,131200,[⟨83,1⟩, ⟨17,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert16 : check 232 ⟨2,85,0,199086123,199092100,131223,131200,[⟨17,1⟩, ⟨83,1⟩]⟩ = true :=
  binary cert14 cert15 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert17 : check 231 ⟨2,91,0,228722061,228916900,140709,140800,[⟨17,1⟩, ⟨89,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert18 : check 230 ⟨2,99,0,271434357,271920100,153357,153600,[⟨17,1⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert19 : check 230 ⟨3,99,166,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert20 : check 231 ⟨3,91,166,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  binary cert18 cert19 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert21 : check 232 ⟨3,85,166,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  binary cert17 cert20 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert22 : check 233 ⟨3,83,166,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  binary cert16 cert21 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert23 : check 233 ⟨3,167,249,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert24 : check 234 ⟨3,83,249,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  binary cert22 cert23 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert25 : check 234 ⟨3,250,415,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert26 : check 235 ⟨3,83,415,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  binary cert24 cert25 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert27 : check 235 ⟨3,416,747,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert28 : check 236 ⟨3,19,0,28551,28900,1581,1600,[⟨17,1⟩]⟩ = true :=
  binary cert26 cert27 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert29 : check 222 ⟨2,44293,49829,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert30 : check 222 ⟨2,49830,55366,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert31 : check 223 ⟨2,44293,55366,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  binary cert29 cert30 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert32 : check 223 ⟨2,55367,66439,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert33 : check 224 ⟨2,44293,66439,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  binary cert31 cert32 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert34 : check 223 ⟨2,66449,77517,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert35 : check 223 ⟨2,77518,88586,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert36 : check 224 ⟨2,66440,88586,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  binary cert34 cert35 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert37 : check 225 ⟨2,44293,88586,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  binary cert33 cert36 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert38 : check 225 ⟨2,88587,132879,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert39 : check 226 ⟨2,44293,132879,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  binary cert37 cert38 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert40 : check 226 ⟨2,132880,221465,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert41 : check 227 ⟨2,44293,221465,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  binary cert39 cert40 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert42 : check 227 ⟨2,221466,398637,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert43 : check 228 ⟨2,229,0,37228861857,37229702500,163281327,163285000,[⟨227,1⟩]⟩ = true :=
  binary cert41 cert42 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert44 : check 228 ⟨2,229,0,10761323876391,10759384022500,9041637,9040000,[⟨17,2⟩, ⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert45 : check 229 ⟨2,229,0,37228861857,37229702500,9041637,9040000,[⟨17,1⟩, ⟨227,1⟩]⟩ = true :=
  binary cert43 cert44 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert46 : check 229 ⟨2,229,0,931007555607,930742562500,57885,57856,[⟨17,1⟩, ⟨5,3⟩, ⟨227,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert47 : check 230 ⟨2,229,0,37228861857,37229702500,57885,57856,[⟨5,2⟩, ⟨17,1⟩, ⟨227,1⟩]⟩ = true :=
  binary cert45 cert46 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert48 : check 223 ⟨2,16339,24508,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert49 : check 223 ⟨2,24509,32678,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert50 : check 224 ⟨2,16339,32678,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  binary cert48 cert49 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert51 : check 224 ⟨2,32679,49017,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert52 : check 225 ⟨2,16339,49017,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  binary cert50 cert51 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert53 : check 225 ⟨2,49018,81695,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert54 : check 226 ⟨2,16339,81695,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  binary cert52 cert53 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert55 : check 226 ⟨2,81696,147051,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert56 : check 227 ⟨2,231,0,37886302971,37888622500,164719929,164730000,[⟨229,1⟩]⟩ = true :=
  binary cert54 cert55 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert57 : check 227 ⟨2,231,0,10951362905373,10949811902500,9121299,9120000,[⟨17,2⟩, ⟨229,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert58 : check 228 ⟨2,231,0,37886302971,37888622500,9121299,9120000,[⟨17,1⟩, ⟨229,1⟩]⟩ = true :=
  binary cert56 cert57 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert59 : check 228 ⟨2,231,0,947448634221,947215562500,58395,58368,[⟨17,1⟩, ⟨5,3⟩, ⟨229,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert60 : check 229 ⟨2,231,0,37886302971,37888622500,58395,58368,[⟨5,2⟩, ⟨17,1⟩, ⟨229,1⟩]⟩ = true :=
  binary cert58 cert59 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert61 : check 228 ⟨2,235,0,39218448423,39223802500,59415,59392,[⟨5,2⟩, ⟨17,1⟩, ⟨233,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert62 : check 225 ⟨2,241,0,41259824661,41269922500,171912939,171955000,[⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert63 : check 219 ⟨2,23899,26886,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert64 : check 219 ⟨2,26887,29873,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert65 : check 220 ⟨2,23899,29873,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert63 cert64 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert66 : check 219 ⟨2,29879,32863,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert67 : check 219 ⟨2,32864,35848,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert68 : check 220 ⟨2,29874,35848,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert66 cert67 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert69 : check 221 ⟨2,23899,35848,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert65 cert68 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert70 : check 219 ⟨2,35851,38837,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert71 : check 219 ⟨2,38838,41824,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert72 : check 220 ⟨2,35851,41824,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert70 cert71 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert73 : check 219 ⟨2,41843,44820,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert74 : check 219 ⟨2,44821,47798,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert75 : check 220 ⟨2,41825,47798,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert73 cert74 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert76 : check 221 ⟨2,35849,47798,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert72 cert75 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert77 : check 222 ⟨2,23899,47798,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert69 cert76 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert78 : check 222 ⟨2,47799,71697,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert79 : check 223 ⟨2,23899,71697,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert77 cert78 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert80 : check 223 ⟨2,71698,119495,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert81 : check 224 ⟨2,23899,119495,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert79 cert80 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert82 : check 224 ⟨2,119496,215091,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert83 : check 225 ⟨2,241,0,11926508469843,11927007602500,9519609,9520000,[⟨17,2⟩, ⟨239,1⟩]⟩ = true :=
  binary cert81 cert82 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert84 : check 226 ⟨2,241,0,41259824661,41269922500,9519609,9520000,[⟨17,1⟩, ⟨239,1⟩]⟩ = true :=
  binary cert62 cert83 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert85 : check 226 ⟨2,241,0,1031812593411,1031748062500,60945,60928,[⟨17,1⟩, ⟨5,3⟩, ⟨239,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert86 : check 227 ⟨2,241,0,41259824661,41269922500,60945,60928,[⟨5,2⟩, ⟨17,1⟩, ⟨239,1⟩]⟩ = true :=
  binary cert84 cert85 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert87 : check 223 ⟨2,3581,10743,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert88 : check 222 ⟨2,10753,14329,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert89 : check 221 ⟨2,14341,16123,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert90 : check 221 ⟨2,16124,17905,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert91 : check 222 ⟨2,14330,17905,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  binary cert89 cert90 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert92 : check 223 ⟨2,10744,17905,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  binary cert88 cert91 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert93 : check 224 ⟨2,3581,17905,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  binary cert87 cert92 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert94 : check 222 ⟨2,17909,21489,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert95 : check 222 ⟨2,21490,25069,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert96 : check 223 ⟨2,17909,25069,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  binary cert94 cert95 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert97 : check 223 ⟨2,25070,32229,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert98 : check 224 ⟨2,17906,32229,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  binary cert96 cert97 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert99 : check 225 ⟨2,243,0,41951792223,41963522500,9599271,9600000,[⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  binary cert93 cert98 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert100 : check 225 ⟨2,243,0,1049117098473,1049088062500,61455,61440,[⟨17,1⟩, ⟨5,3⟩, ⟨241,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert101 : check 226 ⟨2,243,0,41951792223,41963522500,61455,61440,[⟨5,2⟩, ⟨17,1⟩, ⟨241,1⟩]⟩ = true :=
  binary cert99 cert100 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert102 : check 221 ⟨2,2251,4502,45497946153,45518222500,9997581,10000000,[⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert103 : check 221 ⟨2,4503,6753,45497946153,45518222500,9997581,10000000,[⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert104 : check 222 ⟨2,2251,6753,45497946153,45518222500,9997581,10000000,[⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  binary cert102 cert103 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert105 : check 222 ⟨2,6754,11255,45497946153,45518222500,9997581,10000000,[⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert106 : check 223 ⟨2,2251,11255,45497946153,45518222500,9997581,10000000,[⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  binary cert104 cert105 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert107 : check 223 ⟨2,11256,20259,45497946153,45518222500,9997581,10000000,[⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert108 : check 224 ⟨2,253,0,45497946153,45518222500,9997581,10000000,[⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  binary cert106 cert107 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert109 : check 218 ⟨2,7237,9046,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert110 : check 218 ⟨2,9047,10855,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert111 : check 219 ⟨2,7237,10855,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  binary cert109 cert110 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert112 : check 218 ⟨2,10859,12666,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert113 : check 218 ⟨2,12667,14474,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert114 : check 219 ⟨2,10856,14474,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  binary cert112 cert113 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert115 : check 220 ⟨2,7237,14474,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  binary cert111 cert114 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert116 : check 220 ⟨2,14475,21711,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert117 : check 221 ⟨2,7237,21711,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  binary cert115 cert116 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert118 : check 221 ⟨2,21712,36185,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert119 : check 222 ⟨2,7237,36185,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  binary cert117 cert118 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert120 : check 222 ⟨2,36186,65133,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert121 : check 223 ⟨2,253,0,1137798189903,1137955562500,1155855,1156000,[⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  binary cert119 cert120 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert122 : check 223 ⟨2,253,0,328890388176489,328869157562500,64005,64000,[⟨5,3⟩, ⟨17,2⟩, ⟨251,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert123 : check 224 ⟨2,253,0,1137798189903,1137955562500,64005,64000,[⟨17,1⟩, ⟨5,3⟩, ⟨251,1⟩]⟩ = true :=
  binary cert121 cert122 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert124 : check 225 ⟨2,253,0,45497946153,45518222500,64005,64000,[⟨5,2⟩, ⟨17,1⟩, ⟨251,1⟩]⟩ = true :=
  binary cert108 cert123 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert125 : check 223 ⟨2,259,0,47694691407,47720402500,10236567,10240000,[⟨17,1⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert126 : check 218 ⟨2,4327,6490,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert127 : check 218 ⟨2,6491,8654,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert128 : check 219 ⟨2,4327,8654,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  binary cert126 cert127 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert129 : check 219 ⟨2,8655,12981,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert130 : check 220 ⟨2,4327,12981,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  binary cert128 cert129 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert131 : check 220 ⟨2,12982,21635,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert132 : check 221 ⟨2,4327,21635,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  binary cert130 cert131 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert133 : check 221 ⟨2,21636,38943,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert134 : check 222 ⟨2,259,0,1192733697657,1193010062500,1183485,1183744,[⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  binary cert132 cert133 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert135 : check 215 ⟨2,34703,36871,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert136 : check 215 ⟨2,36872,39040,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert137 : check 216 ⟨2,34703,39040,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert135 cert136 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert138 : check 215 ⟨2,39041,41209,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert139 : check 215 ⟨2,41210,43378,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert140 : check 216 ⟨2,39041,43378,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert138 cert139 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert141 : check 217 ⟨2,34703,43378,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert137 cert140 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert142 : check 215 ⟨2,43391,45556,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert143 : check 215 ⟨2,45557,47722,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert144 : check 216 ⟨2,43391,47722,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert142 cert143 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert145 : check 215 ⟨2,47737,49895,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert146 : check 215 ⟨2,49896,52054,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert147 : check 216 ⟨2,47723,52054,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert145 cert146 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert148 : check 217 ⟨2,43379,52054,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert144 cert147 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert149 : check 218 ⟨2,34703,52054,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert141 cert148 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert150 : check 215 ⟨2,52057,54225,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert151 : check 215 ⟨2,54226,56394,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert152 : check 216 ⟨2,52057,56394,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert150 cert151 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert153 : check 215 ⟨2,56401,58566,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert154 : check 215 ⟨2,58567,60731,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert155 : check 216 ⟨2,56395,60731,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert153 cert154 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert156 : check 217 ⟨2,52057,60731,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert152 cert155 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert157 : check 214 ⟨2,60733,61817,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert158 : check 214 ⟨2,61818,62901,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert159 : check 215 ⟨2,60733,62901,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert157 cert158 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert160 : check 213 ⟨2,62903,63444,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert161 : check 213 ⟨2,63445,63986,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert162 : check 214 ⟨2,62903,63986,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert160 cert161 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert163 : check 213 ⟨2,63997,64533,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert164 : check 213 ⟨2,64534,65069,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert165 : check 214 ⟨2,63987,65069,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert163 cert164 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert166 : check 215 ⟨2,62902,65069,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert162 cert165 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert167 : check 216 ⟨2,60733,65069,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert159 cert166 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert168 : check 212 ⟨2,65071,65341,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert169 : check 211 ⟨2,65353,65482,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert170 : check 210 ⟨2,65497,65554,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert171 : check 210 ⟨2,65555,65612,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert172 : check 211 ⟨2,65483,65612,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert170 cert171 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert173 : check 212 ⟨2,65342,65612,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert169 cert172 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert174 : check 213 ⟨2,65071,65612,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert168 cert173 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert175 : check 211 ⟨2,65617,65751,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert176 : check 211 ⟨2,65752,65885,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert177 : check 212 ⟨2,65617,65885,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert175 cert176 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert178 : check 212 ⟨2,65886,66154,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert179 : check 213 ⟨2,65613,66154,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert177 cert178 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert180 : check 214 ⟨2,65071,66154,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert174 cert179 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert181 : check 212 ⟨2,66161,66430,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert182 : check 212 ⟨2,66431,66699,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert183 : check 213 ⟨2,66161,66699,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert181 cert182 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert184 : check 212 ⟨2,66701,66969,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert185 : check 212 ⟨2,66970,67238,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert186 : check 213 ⟨2,66700,67238,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert184 cert185 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert187 : check 214 ⟨2,66155,67238,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert183 cert186 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert188 : check 215 ⟨2,65071,67238,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert180 cert187 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert189 : check 212 ⟨2,67247,67516,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert190 : check 212 ⟨2,67517,67786,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert191 : check 213 ⟨2,67247,67786,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert189 cert190 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert192 : check 212 ⟨2,67789,68057,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert193 : check 212 ⟨2,68058,68326,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert194 : check 213 ⟨2,67787,68326,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert192 cert193 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert195 : check 214 ⟨2,67247,68326,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert191 cert194 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert196 : check 212 ⟨2,68329,68598,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert197 : check 212 ⟨2,68599,68867,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert198 : check 213 ⟨2,68329,68867,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert196 cert197 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert199 : check 212 ⟨2,68879,69142,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert200 : check 212 ⟨2,69143,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert201 : check 213 ⟨2,68868,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert199 cert200 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert202 : check 214 ⟨2,68327,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert198 cert201 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert203 : check 215 ⟨2,67239,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert195 cert202 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert204 : check 216 ⟨2,65070,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert188 cert203 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert205 : check 217 ⟨2,60732,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert167 cert204 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert206 : check 218 ⟨2,52055,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert156 cert205 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert207 : check 219 ⟨2,34703,69406,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert149 cert206 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert208 : check 213 ⟨2,69427,69968,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert209 : check 212 ⟨2,69989,70249,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert210 : check 212 ⟨2,70250,70510,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert211 : check 213 ⟨2,69969,70510,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert209 cert210 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert212 : check 214 ⟨2,69427,70510,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert208 cert211 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert213 : check 213 ⟨2,70529,71061,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert214 : check 213 ⟨2,71062,71594,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert215 : check 214 ⟨2,70511,71594,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert213 cert214 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert216 : check 215 ⟨2,69427,71594,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert212 cert215 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert217 : check 213 ⟨2,71597,72138,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert218 : check 213 ⟨2,72139,72679,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert219 : check 214 ⟨2,71597,72679,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert217 cert218 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert220 : check 213 ⟨2,72689,73225,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert221 : check 213 ⟨2,73226,73762,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert222 : check 214 ⟨2,72680,73762,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert220 cert221 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert223 : check 215 ⟨2,71595,73762,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert219 cert222 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert224 : check 216 ⟨2,69427,73762,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert216 cert223 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert225 : check 213 ⟨2,73771,74311,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert226 : check 213 ⟨2,74312,74852,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert227 : check 214 ⟨2,73771,74852,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert225 cert226 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert228 : check 213 ⟨2,74857,75395,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert229 : check 213 ⟨2,75396,75934,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert230 : check 214 ⟨2,74853,75934,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert228 cert229 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert231 : check 215 ⟨2,73771,75934,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert227 cert230 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert232 : check 213 ⟨2,75937,76477,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert233 : check 213 ⟨2,76478,77017,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert234 : check 214 ⟨2,75937,77017,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert232 cert233 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert235 : check 213 ⟨2,77023,77560,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert236 : check 213 ⟨2,77561,78097,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert237 : check 214 ⟨2,77018,78097,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert235 cert236 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert238 : check 215 ⟨2,75935,78097,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert234 cert237 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert239 : check 216 ⟨2,73763,78097,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert231 cert238 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert240 : check 217 ⟨2,69427,78097,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert224 cert239 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert241 : check 213 ⟨2,78101,78642,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert242 : check 213 ⟨2,78643,79184,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert243 : check 214 ⟨2,78101,79184,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert241 cert242 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert244 : check 213 ⟨2,79187,79727,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert245 : check 213 ⟨2,79728,80267,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert246 : check 214 ⟨2,79185,80267,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert244 cert245 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert247 : check 215 ⟨2,78101,80267,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert243 cert246 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert248 : check 213 ⟨2,80273,80813,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert249 : check 213 ⟨2,80814,81353,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert250 : check 214 ⟨2,80273,81353,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert248 cert249 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert251 : check 213 ⟨2,81359,81896,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert252 : check 213 ⟨2,81897,82434,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert253 : check 214 ⟨2,81354,82434,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert251 cert252 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert254 : check 215 ⟨2,80268,82434,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert250 cert253 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert255 : check 216 ⟨2,78101,82434,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert247 cert254 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert256 : check 213 ⟨2,82457,82995,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert257 : check 213 ⟨2,82996,83534,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert258 : check 214 ⟨2,82457,83534,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert256 cert257 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert259 : check 213 ⟨2,83537,84074,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert260 : check 213 ⟨2,84075,84611,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert261 : check 214 ⟨2,83535,84611,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert259 cert260 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert262 : check 215 ⟨2,82455,84611,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert258 cert261 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert263 : check 213 ⟨2,84629,85163,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert264 : check 213 ⟨2,85164,85698,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert265 : check 214 ⟨2,84629,85698,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert263 cert264 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert266 : check 213 ⟨2,85703,86235,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert267 : check 213 ⟨2,86236,86768,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert268 : check 214 ⟨2,85699,86768,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert266 cert267 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert269 : check 215 ⟨2,84612,86768,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert265 cert268 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert270 : check 216 ⟨2,82435,86768,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert262 cert269 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert271 : check 217 ⟨2,78098,86768,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert255 cert270 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert272 : check 218 ⟨2,69427,86768,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert240 cert271 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert273 : check 213 ⟨2,86771,87312,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert274 : check 213 ⟨2,87313,87854,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert275 : check 214 ⟨2,86771,87854,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert273 cert274 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert276 : check 213 ⟨2,87869,88403,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert277 : check 213 ⟨2,88404,88938,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert278 : check 214 ⟨2,87855,88938,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert276 cert277 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert279 : check 215 ⟨2,86771,88938,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert275 cert278 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert280 : check 213 ⟨2,88951,89489,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert281 : check 213 ⟨2,89490,90028,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert282 : check 214 ⟨2,88951,90028,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert280 cert281 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert283 : check 213 ⟨2,90031,90568,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert284 : check 213 ⟨2,90569,91105,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert285 : check 214 ⟨2,90029,91105,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert283 cert284 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert286 : check 215 ⟨2,88939,91105,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert282 cert285 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert287 : check 216 ⟨2,86771,91105,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert279 cert286 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert288 : check 213 ⟨2,91121,91660,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert289 : check 213 ⟨2,91661,92200,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert290 : check 214 ⟨2,91121,92200,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert288 cert289 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert291 : check 213 ⟨2,92203,92741,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert292 : check 213 ⟨2,92742,93280,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert293 : check 214 ⟨2,92201,93280,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert291 cert292 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert294 : check 215 ⟨2,91121,93280,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert290 cert293 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert295 : check 213 ⟨2,93281,93820,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert296 : check 213 ⟨2,93821,94360,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert297 : check 214 ⟨2,93281,94360,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert295 cert296 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert298 : check 213 ⟨2,94379,94909,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert299 : check 213 ⟨2,94910,95440,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert300 : check 214 ⟨2,94361,95440,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert298 cert299 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert301 : check 215 ⟨2,93281,95440,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert297 cert300 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert302 : check 216 ⟨2,91106,95440,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert294 cert301 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert303 : check 217 ⟨2,86771,95440,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert287 cert302 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert304 : check 213 ⟨2,95441,95982,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert305 : check 213 ⟨2,95983,96524,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert306 : check 214 ⟨2,95441,96524,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert304 cert305 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert307 : check 213 ⟨2,96527,97067,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert308 : check 213 ⟨2,97068,97608,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert309 : check 214 ⟨2,96525,97608,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert307 cert308 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert310 : check 215 ⟨2,95441,97608,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert306 cert309 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert311 : check 213 ⟨2,97609,98150,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert312 : check 213 ⟨2,98151,98692,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert313 : check 214 ⟨2,97609,98692,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert311 cert312 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert314 : check 213 ⟨2,98711,99243,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert315 : check 213 ⟨2,99244,99775,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert316 : check 214 ⟨2,98693,99775,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert314 cert315 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert317 : check 215 ⟨2,97609,99775,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert313 cert316 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert318 : check 216 ⟨2,95441,99775,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert310 cert317 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert319 : check 213 ⟨2,99787,100327,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert320 : check 213 ⟨2,100328,100867,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert321 : check 214 ⟨2,99787,100867,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert319 cert320 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert322 : check 213 ⟨2,100879,101413,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert323 : check 213 ⟨2,101414,101948,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert324 : check 214 ⟨2,100868,101948,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert322 cert323 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert325 : check 215 ⟨2,99787,101948,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert321 cert324 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert326 : check 213 ⟨2,101951,102490,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert327 : check 213 ⟨2,102491,103030,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert328 : check 214 ⟨2,101951,103030,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert326 cert327 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert329 : check 213 ⟨2,103043,103576,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert330 : check 213 ⟨2,103577,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert331 : check 214 ⟨2,103031,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert329 cert330 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert332 : check 215 ⟨2,101949,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert328 cert331 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert333 : check 216 ⟨2,99776,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert325 cert332 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert334 : check 217 ⟨2,95441,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert318 cert333 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert335 : check 218 ⟨2,86769,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert303 cert334 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert336 : check 219 ⟨2,69407,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert272 cert335 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert337 : check 220 ⟨2,34703,104109,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert207 cert336 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert338 : check 213 ⟨2,104113,104655,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert339 : check 213 ⟨2,104656,105197,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert340 : check 214 ⟨2,104113,105197,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert338 cert339 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert341 : check 213 ⟨2,105199,105740,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert342 : check 213 ⟨2,105741,106281,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert343 : check 214 ⟨2,105198,106281,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert341 cert342 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert344 : check 215 ⟨2,104113,106281,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert340 cert343 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert345 : check 213 ⟨2,106291,106830,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert346 : check 213 ⟨2,106831,107370,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert347 : check 214 ⟨2,106291,107370,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert345 cert346 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert348 : check 213 ⟨2,107377,107913,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert349 : check 213 ⟨2,107914,108450,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert350 : check 214 ⟨2,107371,108450,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert348 cert349 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert351 : check 215 ⟨2,106282,108450,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert347 cert350 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert352 : check 216 ⟨2,104113,108450,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert344 cert351 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert353 : check 213 ⟨2,108457,108998,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert354 : check 213 ⟨2,108999,109539,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert355 : check 214 ⟨2,108457,109539,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert353 cert354 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert356 : check 213 ⟨2,109541,110081,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert357 : check 213 ⟨2,110082,110622,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert358 : check 214 ⟨2,109540,110622,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert356 cert357 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert359 : check 215 ⟨2,108457,110622,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert355 cert358 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert360 : check 213 ⟨2,110623,111164,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert361 : check 213 ⟨2,111165,111705,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert362 : check 214 ⟨2,110623,111705,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert360 cert361 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert363 : check 213 ⟨2,111721,112254,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert364 : check 213 ⟨2,112255,112788,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert365 : check 214 ⟨2,111706,112788,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert363 cert364 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert366 : check 215 ⟨2,110623,112788,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert362 cert365 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert367 : check 216 ⟨2,108451,112788,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert359 cert366 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert368 : check 217 ⟨2,104113,112788,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert352 cert367 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert369 : check 213 ⟨2,112799,113340,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert370 : check 213 ⟨2,113341,113882,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert371 : check 214 ⟨2,112799,113882,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert369 cert370 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert372 : check 213 ⟨2,113891,114428,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert373 : check 213 ⟨2,114429,114965,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert374 : check 214 ⟨2,113883,114965,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert372 cert373 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert375 : check 215 ⟨2,112799,114965,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert371 cert374 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert376 : check 213 ⟨2,114967,115508,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert377 : check 213 ⟨2,115509,116049,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert378 : check 214 ⟨2,114967,116049,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert376 cert377 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert379 : check 213 ⟨2,116063,116597,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert380 : check 213 ⟨2,116598,117131,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert381 : check 214 ⟨2,116050,117131,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert379 cert380 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert382 : check 215 ⟨2,114966,117131,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert378 cert381 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert383 : check 216 ⟨2,112799,117131,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert375 cert382 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert384 : check 213 ⟨2,117133,117674,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert385 : check 213 ⟨2,117675,118215,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert386 : check 214 ⟨2,117133,118215,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert384 cert385 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert387 : check 213 ⟨2,118219,118758,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert388 : check 213 ⟨2,118759,119298,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert389 : check 214 ⟨2,118216,119298,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert387 cert388 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert390 : check 215 ⟨2,117133,119298,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert386 cert389 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert391 : check 213 ⟨2,119299,119840,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert392 : check 213 ⟨2,119841,120381,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert393 : check 214 ⟨2,119299,120381,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert391 cert392 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert394 : check 213 ⟨2,120383,120923,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert395 : check 213 ⟨2,120924,121463,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert396 : check 214 ⟨2,120382,121463,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert394 cert395 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert397 : check 215 ⟨2,119299,121463,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert393 cert396 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert398 : check 216 ⟨2,117132,121463,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert390 cert397 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert399 : check 217 ⟨2,112789,121463,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert383 cert398 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert400 : check 218 ⟨2,104113,121463,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert368 cert399 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert401 : check 213 ⟨2,121469,122011,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert402 : check 213 ⟨2,122012,122553,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert403 : check 214 ⟨2,121469,122553,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert401 cert402 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert404 : check 213 ⟨2,122557,123097,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert405 : check 213 ⟨2,123098,123637,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert406 : check 214 ⟨2,122554,123637,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert404 cert405 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert407 : check 215 ⟨2,121469,123637,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert403 cert406 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert408 : check 213 ⟨2,123653,124191,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert409 : check 213 ⟨2,124192,124729,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert410 : check 214 ⟨2,123653,124729,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert408 cert409 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert411 : check 214 ⟨2,124730,125805,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert412 : check 215 ⟨2,123638,125805,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert410 cert411 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert413 : check 216 ⟨2,121469,125805,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert407 cert412 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert414 : check 214 ⟨2,125813,126895,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert415 : check 214 ⟨2,126896,127977,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert416 : check 215 ⟨2,125813,127977,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert414 cert415 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert417 : check 214 ⟨2,127979,129060,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert418 : check 214 ⟨2,129061,130141,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert419 : check 215 ⟨2,127978,130141,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert417 cert418 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert420 : check 216 ⟨2,125806,130141,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert416 cert419 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert421 : check 217 ⟨2,121469,130141,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert413 cert420 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert422 : check 217 ⟨2,130142,138814,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert423 : check 218 ⟨2,121464,138814,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert421 cert422 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert424 : check 219 ⟨2,104113,138814,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert400 cert423 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert425 : check 219 ⟨2,138815,173515,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert426 : check 220 ⟨2,104110,173515,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert424 cert425 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert427 : check 221 ⟨2,34703,173515,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert337 cert426 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert428 : check 221 ⟨2,173516,312327,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert429 : check 222 ⟨2,259,0,344769970891791,344779908062500,65535,65536,[⟨5,3⟩, ⟨17,2⟩, ⟨257,1⟩]⟩ = true :=
  binary cert427 cert428 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert430 : check 223 ⟨2,259,0,1192733697657,1193010062500,65535,65536,[⟨17,1⟩, ⟨5,3⟩, ⟨257,1⟩]⟩ = true :=
  binary cert134 cert429 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert431 : check 224 ⟨2,259,0,47694691407,47720402500,65535,65536,[⟨5,2⟩, ⟨17,1⟩, ⟨257,1⟩]⟩ = true :=
  binary cert125 cert430 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert432 : check 222 ⟨2,265,0,49943226333,49974602500,10475553,10480000,[⟨17,1⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert433 : check 218 ⟨2,3119,4678,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert434 : check 218 ⟨2,4679,6238,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert435 : check 219 ⟨2,3119,6238,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert433 cert434 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert436 : check 219 ⟨2,6239,9357,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert437 : check 220 ⟨2,3119,9357,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert435 cert436 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert438 : check 216 ⟨2,9371,9760,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert439 : check 216 ⟨2,9761,10149,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert440 : check 217 ⟨2,9371,10149,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert438 cert439 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert441 : check 216 ⟨2,10151,10539,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert442 : check 216 ⟨2,10540,10927,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert443 : check 217 ⟨2,10150,10927,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert441 cert442 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert444 : check 218 ⟨2,9371,10927,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert440 cert443 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert445 : check 217 ⟨2,10937,11710,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert446 : check 217 ⟨2,11711,12483,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert447 : check 218 ⟨2,10928,12483,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert445 cert446 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert448 : check 219 ⟨2,9371,12483,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert444 cert447 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert449 : check 217 ⟨2,12487,13264,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert450 : check 217 ⟨2,13265,14041,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert451 : check 218 ⟨2,12487,14041,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert449 cert450 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert452 : check 217 ⟨2,14051,14823,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert453 : check 217 ⟨2,14824,15595,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert454 : check 218 ⟨2,14042,15595,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert452 cert453 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert455 : check 219 ⟨2,12484,15595,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert451 cert454 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert456 : check 220 ⟨2,9358,15595,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert448 cert455 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert457 : check 221 ⟨2,3119,15595,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert437 cert456 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert458 : check 217 ⟨2,15601,16380,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert459 : check 217 ⟨2,16381,17159,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert460 : check 218 ⟨2,15601,17159,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert458 cert459 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert461 : check 217 ⟨2,17167,17942,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert462 : check 217 ⟨2,17943,18718,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert463 : check 218 ⟨2,17160,18718,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert461 cert462 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert464 : check 219 ⟨2,15601,18718,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert460 cert463 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert465 : check 219 ⟨2,18719,21836,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert466 : check 220 ⟨2,15601,21836,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert464 cert465 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert467 : check 220 ⟨2,21837,28071,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert468 : check 221 ⟨2,15596,28071,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert466 cert467 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert469 : check 222 ⟨2,265,0,1248964345083,1249365062500,67065,67072,[⟨17,1⟩, ⟨5,3⟩, ⟨263,1⟩]⟩ = true :=
  binary cert457 cert468 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert470 : check 223 ⟨2,265,0,49943226333,49974602500,67065,67072,[⟨5,2⟩, ⟨17,1⟩, ⟨263,1⟩]⟩ = true :=
  binary cert432 cert469 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert471 : check 219 ⟨2,1409,2818,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert472 : check 219 ⟨2,2819,4227,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert473 : check 220 ⟨2,1409,4227,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert471 cert472 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert474 : check 218 ⟨2,4229,4933,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert475 : check 217 ⟨2,4937,5287,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert476 : check 217 ⟨2,5288,5637,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert477 : check 218 ⟨2,4934,5637,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert475 cert476 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert478 : check 219 ⟨2,4229,5637,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert474 cert477 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert479 : check 218 ⟨2,5639,6342,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert480 : check 218 ⟨2,6343,7045,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert481 : check 219 ⟨2,5638,7045,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert479 cert480 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert482 : check 220 ⟨2,4228,7045,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert478 cert481 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert483 : check 221 ⟨2,1409,7045,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert473 cert482 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert484 : check 218 ⟨2,7057,7760,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert485 : check 218 ⟨2,7761,8463,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert486 : check 219 ⟨2,7057,8463,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert484 cert485 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert487 : check 218 ⟨2,8467,9168,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert488 : check 218 ⟨2,9169,9869,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert489 : check 219 ⟨2,8464,9869,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert487 cert488 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert490 : check 220 ⟨2,7057,9869,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert486 cert489 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert491 : check 220 ⟨2,9870,12681,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert492 : check 221 ⟨2,7046,12681,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert490 cert491 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert493 : check 222 ⟨2,271,0,52243550931,52280822500,68595,68608,[⟨5,2⟩, ⟨17,1⟩, ⟨269,1⟩]⟩ = true :=
  binary cert483 cert492 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert494 : check 218 ⟨2,1361,2722,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert495 : check 218 ⟨2,2723,4083,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert496 : check 219 ⟨2,1361,4083,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert494 cert495 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert497 : check 217 ⟨2,4091,4769,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert498 : check 217 ⟨2,4770,5448,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert499 : check 218 ⟨2,4091,5448,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert497 cert498 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert500 : check 217 ⟨2,5449,6127,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert501 : check 217 ⟨2,6128,6805,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert502 : check 218 ⟨2,5449,6805,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert500 cert501 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert503 : check 219 ⟨2,4084,6805,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert499 cert502 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert504 : check 220 ⟨2,1361,6805,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert496 cert503 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert505 : check 218 ⟨2,6823,8179,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert506 : check 218 ⟨2,8180,9536,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert507 : check 219 ⟨2,6823,9536,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert505 cert506 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert508 : check 219 ⟨2,9537,12249,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert509 : check 220 ⟨2,6806,12249,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert507 cert508 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert510 : check 221 ⟨2,273,0,53021834613,53061122500,69105,69120,[⟨5,2⟩, ⟨17,1⟩, ⟨271,1⟩]⟩ = true :=
  binary cert504 cert509 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert511 : check 217 ⟨2,1223,2446,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert512 : check 216 ⟨2,2447,3058,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert513 : check 216 ⟨2,3059,3669,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert514 : check 217 ⟨2,2447,3669,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  binary cert512 cert513 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert515 : check 218 ⟨2,1223,3669,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  binary cert511 cert514 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert516 : check 216 ⟨2,3671,4282,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert517 : check 216 ⟨2,4283,4893,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert518 : check 217 ⟨2,3671,4893,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  binary cert516 cert517 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert519 : check 217 ⟨2,4894,6115,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert520 : check 218 ⟨2,3670,6115,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  binary cert518 cert519 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert521 : check 219 ⟨2,1223,6115,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  binary cert515 cert520 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert522 : check 219 ⟨2,6116,11007,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert523 : check 220 ⟨2,279,0,55391212107,55436702500,70635,70656,[⟨5,2⟩, ⟨17,1⟩, ⟨277,1⟩]⟩ = true :=
  binary cert521 cert522 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert524 : check 216 ⟨2,1151,2302,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert525 : check 215 ⟨2,2309,2881,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert526 : check 215 ⟨2,2882,3453,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert527 : check 216 ⟨2,2303,3453,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  binary cert525 cert526 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert528 : check 217 ⟨2,1151,3453,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  binary cert524 cert527 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert529 : check 216 ⟨2,3457,4606,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert530 : check 216 ⟨2,4607,5755,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert531 : check 217 ⟨2,3454,5755,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  binary cert529 cert530 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert532 : check 218 ⟨2,1151,5755,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  binary cert528 cert531 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert533 : check 218 ⟨2,5756,10359,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert534 : check 219 ⟨2,283,0,56999569143,57049322500,71655,71680,[⟨5,2⟩, ⟨17,1⟩, ⟨281,1⟩]⟩ = true :=
  binary cert532 cert533 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert535 : check 215 ⟨2,1117,2234,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert536 : check 214 ⟨2,2237,2794,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert537 : check 214 ⟨2,2795,3351,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert538 : check 215 ⟨2,2235,3351,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  binary cert536 cert537 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert539 : check 216 ⟨2,1117,3351,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  binary cert535 cert538 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert540 : check 215 ⟨2,3359,4472,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert541 : check 215 ⟨2,4473,5585,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert542 : check 216 ⟨2,3352,5585,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  binary cert540 cert541 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert543 : check 217 ⟨2,1117,5585,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  binary cert539 cert542 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert544 : check 217 ⟨2,5586,10053,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert545 : check 218 ⟨2,285,0,57812379273,57864302500,72165,72192,[⟨5,2⟩, ⟨17,1⟩, ⟨283,1⟩]⟩ = true :=
  binary cert543 cert544 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert546 : check 219 ⟨3,283,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  unary cert545 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert547 : check 220 ⟨3,279,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert534 cert546 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert548 : check 221 ⟨3,273,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert523 cert547 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert549 : check 222 ⟨3,271,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert510 cert548 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert550 : check 223 ⟨3,265,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert493 cert549 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert551 : check 224 ⟨3,259,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert470 cert550 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert552 : check 225 ⟨3,253,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert431 cert551 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert553 : check 226 ⟨3,243,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert124 cert552 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert554 : check 227 ⟨3,241,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert101 cert553 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert555 : check 228 ⟨3,235,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert86 cert554 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert556 : check 229 ⟨3,231,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert61 cert555 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert557 : check 230 ⟨3,229,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert60 cert556 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert558 : check 231 ⟨3,227,283,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert47 cert557 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert559 : check 227 ⟨2,983,1966,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert560 : check 226 ⟨2,1973,2461,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert561 : check 226 ⟨2,2462,2949,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert562 : check 227 ⟨2,1967,2949,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  binary cert560 cert561 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert563 : check 228 ⟨2,983,2949,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  binary cert559 cert562 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert564 : check 228 ⟨2,2950,4915,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert565 : check 229 ⟨2,983,4915,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  binary cert563 cert564 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert566 : check 229 ⟨2,4916,8847,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert567 : check 230 ⟨2,295,0,61962746043,62025902500,74715,74752,[⟨5,2⟩, ⟨17,1⟩, ⟨293,1⟩]⟩ = true :=
  binary cert565 cert566 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert568 : check 226 ⟨2,853,1706,68014944657,68094902500,78285,78336,[⟨5,2⟩, ⟨17,1⟩, ⟨307,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert569 : check 226 ⟨2,1707,2559,68014944657,68094902500,78285,78336,[⟨5,2⟩, ⟨17,1⟩, ⟨307,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert570 : check 227 ⟨2,853,2559,68014944657,68094902500,78285,78336,[⟨5,2⟩, ⟨17,1⟩, ⟨307,1⟩]⟩ = true :=
  binary cert568 cert569 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert571 : check 227 ⟨2,2560,4265,68014944657,68094902500,78285,78336,[⟨5,2⟩, ⟨17,1⟩, ⟨307,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert572 : check 228 ⟨2,853,4265,68014944657,68094902500,78285,78336,[⟨5,2⟩, ⟨17,1⟩, ⟨307,1⟩]⟩ = true :=
  binary cert570 cert571 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert573 : check 228 ⟨2,4266,7677,68014944657,68094902500,78285,78336,[⟨5,2⟩, ⟨17,1⟩, ⟨307,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert574 : check 229 ⟨2,309,0,68014944657,68094902500,78285,78336,[⟨5,2⟩, ⟨17,1⟩, ⟨307,1⟩]⟩ = true :=
  binary cert572 cert573 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert575 : check 225 ⟨2,823,1646,69795933933,69880922500,79305,79360,[⟨5,2⟩, ⟨17,1⟩, ⟨311,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert576 : check 225 ⟨2,1647,2469,69795933933,69880922500,79305,79360,[⟨5,2⟩, ⟨17,1⟩, ⟨311,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert577 : check 226 ⟨2,823,2469,69795933933,69880922500,79305,79360,[⟨5,2⟩, ⟨17,1⟩, ⟨311,1⟩]⟩ = true :=
  binary cert575 cert576 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert578 : check 226 ⟨2,2470,4115,69795933933,69880922500,79305,79360,[⟨5,2⟩, ⟨17,1⟩, ⟨311,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert579 : check 227 ⟨2,823,4115,69795933933,69880922500,79305,79360,[⟨5,2⟩, ⟨17,1⟩, ⟨311,1⟩]⟩ = true :=
  binary cert577 cert578 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert580 : check 227 ⟨2,4116,7407,69795933933,69880922500,79305,79360,[⟨5,2⟩, ⟨17,1⟩, ⟨311,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert581 : check 228 ⟨2,313,0,69795933933,69880922500,79305,79360,[⟨5,2⟩, ⟨17,1⟩, ⟨311,1⟩]⟩ = true :=
  binary cert579 cert580 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert582 : check 224 ⟨2,809,1618,70695060183,70782602500,79815,79872,[⟨5,2⟩, ⟨17,1⟩, ⟨313,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert583 : check 224 ⟨2,1619,2427,70695060183,70782602500,79815,79872,[⟨5,2⟩, ⟨17,1⟩, ⟨313,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert584 : check 225 ⟨2,809,2427,70695060183,70782602500,79815,79872,[⟨5,2⟩, ⟨17,1⟩, ⟨313,1⟩]⟩ = true :=
  binary cert582 cert583 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert585 : check 225 ⟨2,2428,4045,70695060183,70782602500,79815,79872,[⟨5,2⟩, ⟨17,1⟩, ⟨313,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert586 : check 226 ⟨2,809,4045,70695060183,70782602500,79815,79872,[⟨5,2⟩, ⟨17,1⟩, ⟨313,1⟩]⟩ = true :=
  binary cert584 cert585 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert587 : check 226 ⟨2,4046,7281,70695060183,70782602500,79815,79872,[⟨5,2⟩, ⟨17,1⟩, ⟨313,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert588 : check 227 ⟨2,315,0,70695060183,70782602500,79815,79872,[⟨5,2⟩, ⟨17,1⟩, ⟨313,1⟩]⟩ = true :=
  binary cert586 cert587 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert589 : check 223 ⟨2,787,1574,72510575907,72603302500,80835,80896,[⟨5,2⟩, ⟨17,1⟩, ⟨317,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert590 : check 223 ⟨2,1575,2361,72510575907,72603302500,80835,80896,[⟨5,2⟩, ⟨17,1⟩, ⟨317,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert591 : check 224 ⟨2,787,2361,72510575907,72603302500,80835,80896,[⟨5,2⟩, ⟨17,1⟩, ⟨317,1⟩]⟩ = true :=
  binary cert589 cert590 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert592 : check 224 ⟨2,2362,3935,72510575907,72603302500,80835,80896,[⟨5,2⟩, ⟨17,1⟩, ⟨317,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert593 : check 225 ⟨2,787,3935,72510575907,72603302500,80835,80896,[⟨5,2⟩, ⟨17,1⟩, ⟨317,1⟩]⟩ = true :=
  binary cert591 cert592 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert594 : check 225 ⟨2,3936,7083,72510575907,72603302500,80835,80896,[⟨5,2⟩, ⟨17,1⟩, ⟨317,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert595 : check 226 ⟨2,319,0,72510575907,72603302500,80835,80896,[⟨5,2⟩, ⟨17,1⟩, ⟨317,1⟩]⟩ = true :=
  binary cert593 cert594 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert596 : check 225 ⟨2,333,0,79046144793,79157822500,84405,84480,[⟨5,2⟩, ⟨17,1⟩, ⟨331,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert597 : check 225 ⟨3,333,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert598 : check 226 ⟨3,319,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert596 cert597 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert599 : check 227 ⟨3,315,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert595 cert598 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert600 : check 228 ⟨3,313,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert588 cert599 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert601 : check 229 ⟨3,309,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert581 cert600 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert602 : check 230 ⟨3,295,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert574 cert601 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert603 : check 231 ⟨3,284,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert567 cert602 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert604 : check 232 ⟨3,227,340,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert558 cert603 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert605 : check 230 ⟨2,349,0,86860630857,86995502500,88485,88576,[⟨5,2⟩, ⟨17,1⟩, ⟨347,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert606 : check 229 ⟨2,351,0,87863336451,88001222500,88995,89088,[⟨5,2⟩, ⟨17,1⟩, ⟨349,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert607 : check 228 ⟨2,355,0,89886010863,90030002500,90015,90112,[⟨5,2⟩, ⟨17,1⟩, ⟨353,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert608 : check 227 ⟨2,361,0,92963180541,93116522500,91545,91648,[⟨5,2⟩, ⟨17,1⟩, ⟨359,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert609 : check 226 ⟨2,369,0,97146635157,97312802500,93585,93696,[⟨5,2⟩, ⟨17,1⟩, ⟨367,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert610 : check 225 ⟨2,375,0,100344647403,100520702500,95115,95232,[⟨5,2⟩, ⟨17,1⟩, ⟨373,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert611 : check 224 ⟨2,381,0,103594449321,103780622500,96645,96768,[⟨5,2⟩, ⟨17,1⟩, ⟨379,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert612 : check 223 ⟨2,385,0,105789755973,105982802500,97665,97792,[⟨5,2⟩, ⟨17,1⟩, ⟨383,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert613 : check 222 ⟨2,391,0,109125874011,109329422500,99195,99328,[⟨5,2⟩, ⟨17,1⟩, ⟨389,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert614 : check 222 ⟨3,391,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert615 : check 223 ⟨3,385,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert613 cert614 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert616 : check 224 ⟨3,381,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert612 cert615 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert617 : check 225 ⟨3,375,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert611 cert616 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert618 : check 226 ⟨3,369,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert610 cert617 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert619 : check 227 ⟨3,361,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert609 cert618 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert620 : check 228 ⟨3,355,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert608 cert619 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert621 : check 229 ⟨3,351,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert607 cert620 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert622 : check 230 ⟨3,349,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert606 cert621 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert623 : check 231 ⟨3,347,400,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert605 cert622 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert624 : check 230 ⟨2,403,0,115953479103,116178722500,102255,102400,[⟨5,2⟩, ⟨17,1⟩, ⟨401,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert625 : check 229 ⟨2,411,0,120620303991,120860522500,104295,104448,[⟨5,2⟩, ⟨17,1⟩, ⟨409,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert626 : check 228 ⟨2,421,0,126583309281,126842822500,106845,107008,[⟨5,2⟩, ⟨17,1⟩, ⟨419,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert627 : check 227 ⟨2,423,0,127793173563,128056622500,107355,107520,[⟨5,2⟩, ⟨17,1⟩, ⟨421,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert628 : check 226 ⟨2,433,0,133928811093,134212322500,109905,110080,[⟨5,2⟩, ⟨17,1⟩, ⟨431,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert629 : check 225 ⟨2,435,0,135173201823,135460802500,110415,110592,[⟨5,2⟩, ⟨17,1⟩, ⟨433,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert630 : check 224 ⟨2,441,0,138940900461,139240922500,111945,112128,[⟨5,2⟩, ⟨17,1⟩, ⟨439,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert631 : check 224 ⟨3,441,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert632 : check 225 ⟨3,435,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert630 cert631 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert633 : check 226 ⟨3,433,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert629 cert632 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert634 : check 227 ⟨3,423,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert628 cert633 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert635 : check 228 ⟨3,421,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert627 cert634 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert636 : check 229 ⟨3,411,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert626 cert635 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert637 : check 230 ⟨3,403,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert625 cert636 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert638 : check 231 ⟨3,401,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert624 cert637 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert639 : check 232 ⟨3,341,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert623 cert638 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert640 : check 233 ⟨3,227,454,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert604 cert639 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert641 : check 230 ⟨2,459,0,150554734407,150893402500,116535,116736,[⟨5,2⟩, ⟨17,1⟩, ⟨457,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert642 : check 229 ⟨2,463,0,153198884883,153546422500,117555,117760,[⟨5,2⟩, ⟨17,1⟩, ⟨461,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert643 : check 228 ⟨2,465,0,154529591733,154881602500,118065,118272,[⟨5,2⟩, ⟨17,1⟩, ⟨463,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert644 : check 227 ⟨2,469,0,157208268657,157569302500,119085,119296,[⟨5,2⟩, ⟨17,1⟩, ⟨467,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert645 : check 226 ⟨2,481,0,165382405221,165771122500,122145,122368,[⟨5,2⟩, ⟨17,1⟩, ⟨479,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert646 : check 225 ⟨2,489,0,170946917757,171354602500,124185,124416,[⟨5,2⟩, ⟨17,1⟩, ⟨487,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert647 : check 224 ⟨2,493,0,173763700473,174181022500,125205,125440,[⟨5,2⟩, ⟨17,1⟩, ⟨491,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert648 : check 224 ⟨3,493,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert649 : check 225 ⟨3,489,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert647 cert648 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert650 : check 226 ⟨3,481,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert646 cert649 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert651 : check 227 ⟨3,469,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert645 cert650 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert652 : check 228 ⟨3,465,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert644 cert651 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert653 : check 229 ⟨3,463,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert643 cert652 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert654 : check 230 ⟨3,459,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert642 cert653 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert655 : check 231 ⟨3,457,513,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert641 cert654 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert656 : check 230 ⟨2,523,0,195623257863,196116122500,132855,133120,[⟨5,2⟩, ⟨17,1⟩, ⟨521,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert657 : check 229 ⟨2,525,0,197126596953,197624702500,133365,133632,[⟨5,2⟩, ⟨17,1⟩, ⟨523,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert658 : check 229 ⟨3,525,569,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert659 : check 230 ⟨3,523,569,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert657 cert658 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert660 : check 231 ⟨3,514,569,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert656 cert659 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert661 : check 232 ⟨3,457,569,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert655 cert660 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert662 : check 230 ⟨2,573,0,234933057513,235564622500,145605,145920,[⟨5,2⟩, ⟨17,1⟩, ⟨571,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert663 : check 229 ⟨2,579,0,239891918607,240541202500,147135,147456,[⟨5,2⟩, ⟨17,1⟩, ⟨577,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert664 : check 229 ⟨3,579,626,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert665 : check 230 ⟨3,573,626,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert663 cert664 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert666 : check 231 ⟨3,571,626,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert662 cert665 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert667 : check 231 ⟨3,627,681,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert668 : check 232 ⟨3,570,681,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert666 cert667 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert669 : check 233 ⟨3,455,681,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert661 cert668 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert670 : check 234 ⟨3,227,681,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert640 cert669 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert671 : check 234 ⟨3,682,1135,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert672 : check 235 ⟨3,227,1135,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert670 cert671 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert673 : check 235 ⟨3,1136,2043,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert674 : check 236 ⟨3,19,0,719301,722500,255,256,[⟨5,2⟩, ⟨17,1⟩]⟩ = true :=
  binary cert672 cert673 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert675 : check 237 ⟨3,19,0,28551,28900,255,256,[⟨5,1⟩, ⟨17,1⟩]⟩ = true :=
  binary cert28 cert674 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert676 : check 232 ⟨2,61,0,125468253,125664100,16815,16704,[⟨5,1⟩, ⟨19,1⟩, ⟨59,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert677 : check 231 ⟨2,63,0,134043039,134328100,17385,17280,[⟨5,1⟩, ⟨19,1⟩, ⟨61,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert678 : check 230 ⟨2,69,0,161468181,162052900,19095,19008,[⟨5,1⟩, ⟨19,1⟩, ⟨67,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert679 : check 229 ⟨2,73,0,181168929,181980100,20235,20160,[⟨5,1⟩, ⟨19,1⟩, ⟨71,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert680 : check 228 ⟨2,75,0,191444499,192376900,20805,20736,[⟨5,1⟩, ⟨19,1⟩, ⟨73,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert681 : check 227 ⟨2,81,0,223971993,225300100,22515,22464,[⟨5,1⟩, ⟨19,1⟩, ⟨79,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert682 : check 226 ⟨2,85,0,247074309,248692900,23655,23616,[⟨5,1⟩, ⟨19,1⟩, ⟨83,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert683 : check 225 ⟨2,91,0,283853763,285948100,25365,25344,[⟨5,1⟩, ⟨19,1⟩, ⟨89,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert684 : check 223 ⟨2,99,0,336861531,339664900,171399,172800,[⟨19,1⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert685 : check 222 ⟨2,99,0,8486737281,8491622500,4318149,4320000,[⟨19,1⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert686 : check 218 ⟨2,3733,5599,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert687 : check 218 ⟨2,5600,7466,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert688 : check 219 ⟨2,3733,7466,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert686 cert687 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert689 : check 217 ⟨2,7477,8407,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert690 : check 216 ⟨2,8419,8878,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert691 : check 216 ⟨2,8879,9338,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert692 : check 217 ⟨2,8408,9338,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert690 cert691 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert693 : check 218 ⟨2,7477,9338,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert689 cert692 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert694 : check 216 ⟨2,9341,9805,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert695 : check 216 ⟨2,9806,10270,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert696 : check 217 ⟨2,9341,10270,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert694 cert695 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert697 : check 216 ⟨2,10271,10735,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert698 : check 216 ⟨2,10736,11199,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert699 : check 217 ⟨2,10271,11199,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert697 cert698 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert700 : check 218 ⟨2,9339,11199,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert696 cert699 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert701 : check 219 ⟨2,7467,11199,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert693 cert700 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert702 : check 220 ⟨2,3733,11199,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert688 cert701 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert703 : check 217 ⟨2,11213,12144,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert704 : check 217 ⟨2,12145,13076,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert705 : check 218 ⟨2,11213,13076,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert703 cert704 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert706 : check 217 ⟨2,13093,14016,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert707 : check 217 ⟨2,14017,14939,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert708 : check 218 ⟨2,13077,14939,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert706 cert707 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert709 : check 219 ⟨2,11213,14939,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert705 cert708 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert710 : check 217 ⟨2,14947,15876,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert711 : check 217 ⟨2,15877,16806,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert712 : check 218 ⟨2,14947,16806,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert710 cert711 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert713 : check 218 ⟨2,16807,18665,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert714 : check 219 ⟨2,14940,18665,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert712 cert713 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert715 : check 220 ⟨2,11200,18665,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert709 cert714 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert716 : check 221 ⟨2,3733,18665,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert702 cert715 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert717 : check 221 ⟨2,18666,33597,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert718 : check 222 ⟨2,99,0,212233631031,212290562500,27645,27648,[⟨19,1⟩, ⟨5,3⟩, ⟨97,1⟩]⟩ = true :=
  binary cert716 cert717 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert719 : check 223 ⟨2,99,0,8486737281,8491622500,27645,27648,[⟨5,2⟩, ⟨19,1⟩, ⟨97,1⟩]⟩ = true :=
  binary cert685 cert718 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert720 : check 224 ⟨2,99,0,336861531,339664900,27645,27648,[⟨5,1⟩, ⟨19,1⟩, ⟨97,1⟩]⟩ = true :=
  binary cert684 cert719 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert721 : check 222 ⟨2,103,0,365066199,368256100,178467,180000,[⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert722 : check 219 ⟨2,1013,2026,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert723 : check 218 ⟨2,2027,2533,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert724 : check 218 ⟨2,2534,3039,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert725 : check 219 ⟨2,2027,3039,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  binary cert723 cert724 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert726 : check 220 ⟨2,1013,3039,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  binary cert722 cert725 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert727 : check 220 ⟨2,3040,5065,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert728 : check 221 ⟨2,1013,5065,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  binary cert726 cert727 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert729 : check 221 ⟨2,5066,9117,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert730 : check 222 ⟨2,103,0,9197312949,9206402500,28785,28800,[⟨5,2⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  binary cert728 cert729 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert731 : check 223 ⟨2,103,0,365066199,368256100,28785,28800,[⟨5,1⟩, ⟨19,1⟩, ⟨101,1⟩]⟩ = true :=
  binary cert721 cert730 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert732 : check 221 ⟨2,105,0,379593729,382984900,182001,183600,[⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert733 : check 218 ⟨2,853,1706,9563312979,9574622500,29355,29376,[⟨5,2⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert734 : check 218 ⟨2,1707,2559,9563312979,9574622500,29355,29376,[⟨5,2⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert735 : check 219 ⟨2,853,2559,9563312979,9574622500,29355,29376,[⟨5,2⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  binary cert733 cert734 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert736 : check 219 ⟨2,2560,4265,9563312979,9574622500,29355,29376,[⟨5,2⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert737 : check 220 ⟨2,853,4265,9563312979,9574622500,29355,29376,[⟨5,2⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  binary cert735 cert736 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert738 : check 220 ⟨2,4266,7677,9563312979,9574622500,29355,29376,[⟨5,2⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert739 : check 221 ⟨2,105,0,9563312979,9574622500,29355,29376,[⟨5,2⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  binary cert737 cert738 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert740 : check 222 ⟨2,105,0,379593729,382984900,29355,29376,[⟨5,1⟩, ⟨19,1⟩, ⟨103,1⟩]⟩ = true :=
  binary cert732 cert739 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert741 : check 220 ⟨2,109,0,409499181,413308900,189069,190800,[⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert742 : check 217 ⟨2,647,1294,10316737431,10332722500,30495,30528,[⟨5,2⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert743 : check 217 ⟨2,1295,1941,10316737431,10332722500,30495,30528,[⟨5,2⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert744 : check 218 ⟨2,647,1941,10316737431,10332722500,30495,30528,[⟨5,2⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  binary cert742 cert743 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert745 : check 218 ⟨2,1942,3235,10316737431,10332722500,30495,30528,[⟨5,2⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert746 : check 219 ⟨2,647,3235,10316737431,10332722500,30495,30528,[⟨5,2⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  binary cert744 cert745 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert747 : check 219 ⟨2,3236,5823,10316737431,10332722500,30495,30528,[⟨5,2⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert748 : check 220 ⟨2,109,0,10316737431,10332722500,30495,30528,[⟨5,2⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  binary cert746 cert747 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert749 : check 221 ⟨2,109,0,409499181,413308900,30495,30528,[⟨5,1⟩, ⟨19,1⟩, ⟨107,1⟩]⟩ = true :=
  binary cert741 cert748 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert750 : check 220 ⟨2,111,0,424877103,428904100,31065,31104,[⟨5,1⟩, ⟨19,1⟩, ⟨109,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert751 : check 220 ⟨3,111,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert752 : check 221 ⟨3,109,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert750 cert751 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert753 : check 222 ⟨3,105,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert749 cert752 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert754 : check 223 ⟨3,103,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert740 cert753 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert755 : check 224 ⟨3,99,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert731 cert754 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert756 : check 225 ⟨3,91,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert720 cert755 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert757 : check 226 ⟨3,85,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert683 cert756 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert758 : check 227 ⟨3,81,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert682 cert757 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert759 : check 228 ⟨3,75,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert681 cert758 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert760 : check 229 ⟨3,73,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert680 cert759 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert761 : check 230 ⟨3,69,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert679 cert760 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert762 : check 231 ⟨3,63,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert678 cert761 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert763 : check 232 ⟨3,61,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert677 cert762 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert764 : check 233 ⟨3,59,118,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert676 cert763 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert765 : check 232 ⟨2,129,0,576034281,582256900,36195,36288,[⟨5,1⟩, ⟨19,1⟩, ⟨127,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert766 : check 231 ⟨2,133,0,612742869,619512100,37335,37440,[⟨5,1⟩, ⟨19,1⟩, ⟨131,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert767 : check 230 ⟨2,139,0,669931731,677560900,39045,39168,[⟨5,1⟩, ⟨19,1⟩, ⟨137,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert768 : check 229 ⟨2,141,0,689561613,697488100,39615,39744,[⟨5,1⟩, ⟨19,1⟩, ⟨139,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert769 : check 228 ⟨2,151,0,791962983,801456100,42465,42624,[⟨5,1⟩, ⟨19,1⟩, ⟨149,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert770 : check 228 ⟨3,151,177,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert771 : check 229 ⟨3,141,177,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert769 cert770 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert772 : check 230 ⟨3,139,177,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert768 cert771 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert773 : check 231 ⟨3,133,177,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert767 cert772 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert774 : check 232 ⟨3,129,177,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert766 cert773 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert775 : check 233 ⟨3,119,177,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert765 cert774 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert776 : check 234 ⟨3,59,177,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert764 cert775 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert777 : check 233 ⟨3,179,237,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert778 : check 233 ⟨3,238,295,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert779 : check 234 ⟨3,178,295,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert777 cert778 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert780 : check 235 ⟨3,59,295,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert776 cert779 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert781 : check 235 ⟨3,296,531,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert782 : check 236 ⟨3,21,0,35433,36100,285,288,[⟨5,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert780 cert781 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert783 : check 232 ⟨2,39,0,72360603,72420100,12765,12672,[⟨5,1⟩, ⟨23,1⟩, ⟨37,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert784 : check 231 ⟨2,43,0,88612167,88924900,14145,14080,[⟨5,1⟩, ⟨23,1⟩, ⟨41,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert785 : check 230 ⟨2,45,0,97355097,97812100,14835,14784,[⟨5,1⟩, ⟨23,1⟩, ⟨43,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert786 : check 229 ⟨2,49,0,116075253,116856100,16215,16192,[⟨5,1⟩, ⟨23,1⟩, ⟨47,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert787 : check 227 ⟨2,55,0,147241227,148596100,113367,114400,[⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert788 : check 224 ⟨2,691,1382,3709528977,3714902500,18285,18304,[⟨5,2⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert789 : check 224 ⟨2,1383,2073,3709528977,3714902500,18285,18304,[⟨5,2⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert790 : check 225 ⟨2,691,2073,3709528977,3714902500,18285,18304,[⟨5,2⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  binary cert788 cert789 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert791 : check 225 ⟨2,2074,3455,3709528977,3714902500,18285,18304,[⟨5,2⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert792 : check 226 ⟨2,691,3455,3709528977,3714902500,18285,18304,[⟨5,2⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  binary cert790 cert791 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert793 : check 226 ⟨2,3456,6219,3709528977,3714902500,18285,18304,[⟨5,2⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert794 : check 227 ⟨2,55,0,3709528977,3714902500,18285,18304,[⟨5,2⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  binary cert792 cert793 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert795 : check 228 ⟨2,55,0,147241227,148596100,18285,18304,[⟨5,1⟩, ⟨23,1⟩, ⟨53,1⟩]⟩ = true :=
  binary cert787 cert794 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert796 : check 227 ⟨2,61,0,182110089,184144900,20355,20416,[⟨5,1⟩, ⟨23,1⟩, ⟨59,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert797 : check 226 ⟨2,63,0,194555907,196840900,21045,21120,[⟨5,1⟩, ⟨23,1⟩, ⟨61,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert798 : check 225 ⟨2,69,0,234361953,237468100,23115,23232,[⟨5,1⟩, ⟨23,1⟩, ⟨67,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert799 : check 225 ⟨3,69,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert800 : check 226 ⟨3,63,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert798 cert799 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert801 : check 227 ⟨3,61,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert797 cert800 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert802 : check 228 ⟨3,55,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert796 cert801 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert803 : check 229 ⟨3,49,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert795 cert802 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert804 : check 230 ⟨3,45,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert786 cert803 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert805 : check 231 ⟨3,43,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert785 cert804 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert806 : check 232 ⟨3,39,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert784 cert805 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert807 : check 233 ⟨3,37,111,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert783 cert806 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert808 : check 233 ⟨3,112,185,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert809 : check 234 ⟨3,37,185,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert807 cert808 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert810 : check 234 ⟨3,186,333,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert811 : check 235 ⟨3,25,0,51429,52900,345,352,[⟨5,1⟩, ⟨23,1⟩]⟩ = true :=
  binary cert809 cert810 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert812 : check 231 ⟨2,33,0,80435979,80820100,13485,13440,[⟨5,1⟩, ⟨29,1⟩, ⟨31,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert813 : check 230 ⟨2,39,0,113971221,115132900,16095,16128,[⟨5,1⟩, ⟨29,1⟩, ⟨37,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert814 : check 230 ⟨3,39,93,81003,84100,435,448,[⟨5,1⟩, ⟨29,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert815 : check 231 ⟨3,33,93,81003,84100,435,448,[⟨5,1⟩, ⟨29,1⟩]⟩ = true :=
  binary cert813 cert814 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert816 : check 232 ⟨3,31,93,81003,84100,435,448,[⟨5,1⟩, ⟨29,1⟩]⟩ = true :=
  binary cert812 cert815 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert817 : check 232 ⟨3,94,155,81003,84100,435,448,[⟨5,1⟩, ⟨29,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert818 : check 233 ⟨3,31,155,81003,84100,435,448,[⟨5,1⟩, ⟨29,1⟩]⟩ = true :=
  binary cert816 cert817 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert819 : check 233 ⟨3,156,279,81003,84100,435,448,[⟨5,1⟩, ⟨29,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert820 : check 234 ⟨3,31,0,81003,84100,435,448,[⟨5,1⟩, ⟨29,1⟩]⟩ = true :=
  binary cert818 cert819 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert821 : check 233 ⟨3,33,0,92349,96100,465,480,[⟨5,1⟩, ⟨31,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert822 : check 233 ⟨4,33,85,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert823 : check 234 ⟨4,31,85,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  binary cert821 cert822 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert824 : check 235 ⟨4,25,85,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  binary cert820 cert823 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert825 : check 236 ⟨4,21,85,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  binary cert811 cert824 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert826 : check 237 ⟨4,19,85,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  binary cert782 cert825 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert827 : check 238 ⟨4,17,85,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  binary cert675 cert826 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert828 : check 238 ⟨4,86,153,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert829 : check 239 ⟨4,7,0,93,100,15,16,[⟨5,1⟩]⟩ = true :=
  binary cert827 cert828 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert830 : check 234 ⟨2,31,0,19809153,19945156,6699,6720,[⟨7,1⟩, ⟨11,1⟩, ⟨29,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert831 : check 234 ⟨3,31,87,22743,23716,231,240,[⟨7,1⟩, ⟨11,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert832 : check 235 ⟨3,29,87,22743,23716,231,240,[⟨7,1⟩, ⟨11,1⟩]⟩ = true :=
  binary cert830 cert831 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert833 : check 235 ⟨3,88,145,22743,23716,231,240,[⟨7,1⟩, ⟨11,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert834 : check 236 ⟨3,29,145,22743,23716,231,240,[⟨7,1⟩, ⟨11,1⟩]⟩ = true :=
  binary cert832 cert833 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert835 : check 236 ⟨3,146,261,22743,23716,231,240,[⟨7,1⟩, ⟨11,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert836 : check 237 ⟨3,13,0,22743,23716,231,240,[⟨7,1⟩, ⟨11,1⟩]⟩ = true :=
  binary cert834 cert835 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert837 : check 233 ⟨2,21,0,11922633,11957764,42237,42336,[⟨13,1⟩, ⟨19,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert838 : check 227 ⟨2,12197,18295,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert839 : check 227 ⟨2,18296,24394,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert840 : check 228 ⟨2,12197,24394,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert838 cert839 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert841 : check 227 ⟨2,24407,30499,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert842 : check 227 ⟨2,30500,36591,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert843 : check 228 ⟨2,24395,36591,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert841 cert842 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert844 : check 229 ⟨2,12197,36591,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert840 cert843 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert845 : check 227 ⟨2,36599,42695,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert846 : check 226 ⟨2,42697,45744,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert847 : check 226 ⟨2,45745,48792,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert848 : check 227 ⟨2,42696,48792,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert846 cert847 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert849 : check 228 ⟨2,36599,48792,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert845 cert848 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert850 : check 226 ⟨2,48799,51845,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert851 : check 226 ⟨2,51846,54892,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert852 : check 227 ⟨2,48799,54892,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert850 cert851 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert853 : check 226 ⟨2,54907,57946,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert854 : check 226 ⟨2,57947,60985,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert855 : check 227 ⟨2,54893,60985,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert853 cert854 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert856 : check 228 ⟨2,48793,60985,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert852 cert855 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert857 : check 229 ⟨2,36592,60985,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert849 cert856 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert858 : check 230 ⟨2,12197,60985,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert844 cert857 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert859 : check 226 ⟨2,61001,64049,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert860 : check 226 ⟨2,64050,67097,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert861 : check 227 ⟨2,61001,67097,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert859 cert860 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert862 : check 226 ⟨2,67103,70148,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert863 : check 226 ⟨2,70149,73194,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert864 : check 227 ⟨2,67098,73194,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert862 cert863 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert865 : check 228 ⟨2,61001,73194,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert861 cert864 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert866 : check 226 ⟨2,73235,76268,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert867 : check 226 ⟨2,76269,79301,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert868 : check 227 ⟨2,73215,79301,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert866 cert867 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert869 : check 226 ⟨2,79309,82348,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert870 : check 226 ⟨2,82349,85387,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert871 : check 227 ⟨2,79302,85387,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert869 cert870 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert872 : check 228 ⟨2,73195,85387,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert868 cert871 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert873 : check 229 ⟨2,61001,85387,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert865 cert872 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert874 : check 229 ⟨2,85388,109773,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert875 : check 230 ⟨2,60986,109773,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert873 cert874 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert876 : check 231 ⟨2,21,0,585882369,585930436,1464183,1464216,[⟨7,2⟩]⟩ = true :=
  binary cert858 cert875 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert877 : check 231 ⟨2,21,0,211534290189,211520887396,73017,73008,[⟨7,2⟩, ⟨19,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert878 : check 232 ⟨2,21,0,585882369,585930436,73017,73008,[⟨19,1⟩, ⟨7,2⟩]⟩ = true :=
  binary cert876 cert877 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert879 : check 232 ⟨2,21,0,99058941963,99022243684,5187,5184,[⟨19,1⟩, ⟨7,2⟩, ⟨13,2⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert880 : check 233 ⟨2,21,0,585882369,585930436,5187,5184,[⟨13,1⟩, ⟨19,1⟩, ⟨7,2⟩]⟩ = true :=
  binary cert878 cert879 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert881 : check 234 ⟨2,21,0,11922633,11957764,5187,5184,[⟨7,1⟩, ⟨13,1⟩, ⟨19,1⟩]⟩ = true :=
  binary cert837 cert880 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert882 : check 234 ⟨3,21,95,31293,33124,273,288,[⟨7,1⟩, ⟨13,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert883 : check 235 ⟨3,19,95,31293,33124,273,288,[⟨7,1⟩, ⟨13,1⟩]⟩ = true :=
  binary cert881 cert882 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert884 : check 235 ⟨3,96,171,31293,33124,273,288,[⟨7,1⟩, ⟨13,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert885 : check 236 ⟨3,15,0,31293,33124,273,288,[⟨7,1⟩, ⟨13,1⟩]⟩ = true :=
  binary cert883 cert884 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert886 : check 236 ⟨4,15,99,171,196,21,24,[⟨7,1⟩]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert887 : check 237 ⟨4,13,99,171,196,21,24,[⟨7,1⟩]⟩ = true :=
  binary cert885 cert886 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert888 : check 238 ⟨4,9,0,171,196,21,24,[⟨7,1⟩]⟩ = true :=
  binary cert836 cert887 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert889 : check 238 ⟨5,9,45,3,4,3,4,[]⟩ = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert890 : check 239 ⟨5,7,45,3,4,3,4,[]⟩ = true :=
  binary cert888 cert889 rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem cert891 : check 240 ⟨5,5,0,3,4,3,4,[]⟩ = true :=
  binary cert829 cert890 rfl

private theorem checked : check 240 ⟨5,5,0,3,4,3,4,[]⟩ = true := cert891

end FivePrime

theorem OMA.solution : OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro b _ hb hmin hc _
  exact FivePrime.exclude FivePrime.checked b hb hmin hc
