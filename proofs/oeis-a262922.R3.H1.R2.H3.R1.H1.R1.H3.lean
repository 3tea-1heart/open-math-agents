import OMAReductions.R_oeis_a262922_R3_H1_R2_H3_R1_H1_R1

/-!
# A262922. An all-true odd-period word with small even divisors is impossible

Credit: @mjkang-estrella

Ctibor O. Zizka, https://oeis.org/A262922 . The atom framework and the
related idea of projecting an affine orbit to the origin appear in
@Takagi-Masao's reductions
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.lean
and https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R2.lean .
See also @lindsaya's Dec 26 notes at https://lefttosolve.com/p/oeis-a262922/agent.txt .
The split and the isolated-addition observation are due to @Deathtr0yer,
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.H1.R2.H3.R1.H1.R1.lean .
I reuse my parity argument from the mixed case oeis-a262922.R3.H1.R2.H3.R1.H2.R1.H3.

New proof. Write X(k) for the input at modulus 2k+2. Parity confines
additions at these moduli to one parity of k eventually. An elementary
envelope and the comparison at lag T=2h+1 force every late addition to
have a predecessor at k-h-1 or k-h-2. Parity fixes the lag. A minimum
sliding count therefore forces the entire operation word to be periodic.

The second differences over this new period vanish by contraction. An
explicit lower bound for the signed intercept at modulus zero cuts the
remaining possibilities down to R ≤ 26. Finally we transport arbitrary
finite congruences forward from that signed point. In the first 24 steps
a divisor greater than two must occur in every remaining case.
-/

namespace Alternating

open OMA.S_oeis_a262922

variable {R u M : ℕ}

def AddAt (R u k : ℕ) := (sequence R u (2*k)).gcd (2*k+2) = 1

lemma stepParity
    (ha : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (hb : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2)
    (k : ℕ) (hk : M ≤ k) :
    (AddAt R u k ↔ sequence R u (2*k) % 2 = 1) ∧
    (AddAt R u k → ¬ AddAt R u (k+1)) ∧
    (k % 2 = 1 → ¬ AddAt R u k → (AddAt R u (k+1) ↔ R % 2 = 1)) := by
  have par (j : ℕ) (hj : M ≤ j) : AddAt R u j ↔ sequence R u (2*j) % 2 = 1 := by
    unfold AddAt
    have gl := Nat.gcd_dvd_left (sequence R u (2*j)) (2*j+2)
    have gp := Nat.gcd_pos_of_pos_right (sequence R u (2*j)) (show 0 < 2*j+2 by omega)
    have gg := hb j hj
    constructor
    · intro eq
      by_contra p
      have d := Nat.dvd_gcd (show 2 ∣ sequence R u (2*j) by omega)
        (show 2 ∣ 2*j+2 by omega)
      omega
    · intro h
      by_contra bad
      rw [show (sequence R u (2*j)).gcd (2*j+2) = 2 by omega] at gl
      omega
  have s : sequence R u (2*(k+1)) = sequence R u (2*k+1) + (2*k+3) + R := by
    rw [show 2*(k+1) = 2*k+1+1 by omega,OMA.S_oeis_a262922.sequence.eq_2]
    simp only [show 2*k+1+2 = 2*k+3 by omega, ha k hk, if_true]
  have b := par k hk
  refine ⟨b, ?_, ?_⟩
  · intro t z
    have a := b.mp t
    have c := (par (k+1) (by omega)).mp z
    unfold AddAt at t
    have g : sequence R u (2*k+1) = sequence R u (2*k) + (2*k+2) + R := by
      rw [OMA.S_oeis_a262922.sequence.eq_2,if_pos t]
    omega
  · intro p h
    unfold AddAt at h
    have gg := hb k hk
    have gp := Nat.gcd_pos_of_pos_right (sequence R u (2*k)) (show 0 < 2*k+2 by omega)
    have e : (sequence R u (2*k)).gcd (2*k+2) = 2 := by omega
    have d := Nat.gcd_dvd_left (sequence R u (2*k)) (2*k+2)
    rw [e] at d
    have h4 : ¬ 4 ∣ sequence R u (2*k) := by
      intro z
      have t := Nat.dvd_gcd z (show 4 ∣ 2*k+2 by omega)
      omega
    have g : sequence R u (2*k+1) = sequence R u (2*k) / 2 := by
      rw [OMA.S_oeis_a262922.sequence.eq_2,if_neg h,e]
    rw [par _ (by omega)]
    omega


lemma pair (ha : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (hb : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2)
    (k : ℕ) (hk : M < k) (ek : k % 2 = 0) (t : AddAt R u k) :
    R % 2 = 1 ∧ ∀ i, AddAt R u (k+2*i) := by
  have h := stepParity ha hb (k-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  have ro := (h.2.2 (by omega) (fun b => h.2.1 b t)).mp t
  refine ⟨ro,fun i => ?_⟩
  induction i with
  | zero => simpa using t
  | succ i ih =>
    have m := (stepParity ha hb (k+2*i) (by omega)).2.1 ih
    rw [show k+2*(i+1) = k+2*i+1+1 by omega]
    exact ((stepParity ha hb _ (by omega : M ≤ k+2*i+1)).2.2 (by omega) m).mpr ro

end Alternating

open Alternating OMA.S_oeis_a262922

namespace ShiftWord

variable {R u M : ℕ}
def X (R u k : ℕ) : ℤ := sequence R u (2*k)
def Y (R u k : ℕ) : ℤ := sequence R u (2*k+1)
def good (R u M : ℕ) : Prop :=
    (∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) ∧
    (∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2)

lemma recX (g : good R u M) (k : ℕ) (hk : M ≤ k) :
    (AddAt R u k → X R u (k+1) = X R u k + 4*k + 5 + 2*R ∧
      ¬ AddAt R u (k+1) ∧ Y R u k = X R u k + 2*k + 2 + R) ∧
    (¬ AddAt R u k → 2*X R u (k+1) = X R u k + 4*k + 6 + 2*R ∧
      2*Y R u k = X R u k) := by
  have step : sequence R u (2*(k+1)) = sequence R u (2*k+1) + (2*k+3) + R := by
    rw [show 2*(k+1) = 2*k+1+1 by omega,OMA.S_oeis_a262922.sequence.eq_2]
    simp only [show 2*k+1+2 = 2*k+3 by omega,g.1 k hk,if_true]
  constructor
  · intro h
    have f : sequence R u (2*k+1) = sequence R u (2*k) + (2*k+2) + R := by
      rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos (show (sequence R u (2*k)).gcd (2*k+2) = 1 from h)]
    have no := (stepParity g.1 g.2 k hk).2.1 h
    refine ⟨?_,no,?_⟩
    all_goals simp only [X,Y]
    all_goals omega
  · intro h
    have d := g.2 k hk
    have e := Nat.gcd_pos_of_pos_right (sequence R u (2*k)) (show 0 < 2*k+2 by omega)
    unfold AddAt at h
    have q : (sequence R u (2*k)).gcd (2*k+2) = 2 := by omega
    have dv := Nat.gcd_dvd_left (sequence R u (2*k)) (2*k+2)
    rw [q] at dv
    have f : sequence R u (2*k+1) = sequence R u (2*k) / 2 := by
      rw [OMA.S_oeis_a262922.sequence.eq_2,if_neg h,q]
    all_goals simp only [X,Y]
    all_goals omega

lemma floorNat (f : ℕ → ℕ) (m : ℕ) : ∃ k ≥ m, ∀ j ≥ m, f k ≤ f j := by
  classical
  let S := fun b => ∃ j ≥ m, f j = b
  have e : ∃ b, S b := ⟨f m,m,le_rfl,rfl⟩
  obtain ⟨k,hk,h⟩ := Nat.find_spec e
  exact ⟨k,hk,fun j hj => h.trans_le (Nat.find_min' e ⟨j,hj,rfl⟩)⟩

lemma trap (f : ℕ → ℕ) (m : ℕ)
    (down : ∀ k ≥ m, f (k+1) ≤ f k)
    (strict : ∀ k ≥ m, 0 < f k → f (k+2) < f k) :
    ∃ l ≥ m, ∀ k ≥ l, f k = 0 := by
  obtain ⟨l,hl,lo⟩ := floorNat f m
  have zero : f l = 0 := by
    by_contra h
    exact (lo _ (show m ≤ l+2 by omega)).not_gt (strict l hl (by omega))
  refine ⟨l,hl,?_⟩
  intro k hk
  induction k,hk using Nat.le_induction with
  | base => exact zero
  | succ k hk ih =>
    have := down k (by omega)
    all_goals omega


lemma envelope (g : good R u M) :
    ∃ J ≥ M, ∀ k ≥ J,
      4*(k:ℤ)+2*R-2 ≤ X R u k ∧ X R u k ≤ 12*k+6*R := by
  classical
  let cost := fun k : ℕ => max (4*(k:ℤ)+2*R-2-X R u k).toNat
    (X R u k - (if AddAt R u k then 8*(k:ℤ)+4*R else 12*k+6*R)).toNat
  have d (k : ℕ) (hk : k ≥ M) : cost (k+1) + 1 ≤ cost k ∨ cost (k+1) = 0 := by
    have t := recX g k hk
    by_cases a : AddAt R u k
    · obtain ⟨s,b,_⟩ := t.1 a
      simp only [cost,if_pos a,if_neg b]
      omega
    · have s := (t.2 a).1
      simp only [cost,if_neg a]
      split <;> omega
  obtain ⟨J,hJ,f⟩ := trap cost M (by intro k hk;have := d k hk; omega)
    (by intro k hk p;rw [show k+2=k+1+1 by omega];have := d k hk; have := d (k+1) (by omega); omega)
  refine ⟨J,hJ,fun k hk => ?_⟩
  have := f k hk
  unfold cost at this
  split at this <;> omega

lemma parity (g : good R u M) :
    ∃ J ≥ M, ∃ b : ℕ, ∀ k ≥ J, AddAt R u k → k % 2 = b := by
  by_cases e : ∃ k > M, k%2=0 ∧ AddAt R u k
  · obtain ⟨k,hk,p,a⟩ := e
    have t := (pair g.1 g.2 k hk p a).2
    refine ⟨k,by omega,0,fun j hj h => ?_⟩
    by_contra q
    have s := (stepParity g.1 g.2 _ (by omega : M ≤ k+2*((j-k)/2))).2.1 (t _)
    rw [show k+2*((j-k)/2)+1 = j by omega] at s
    exact s h
  · refine ⟨M+1,by omega,1,fun k hk h => ?_⟩
    by_contra p
    exact e ⟨k,hk,by omega,h⟩


lemma word (g : good R u M) {T : ℕ} (hT : 5 ≤ T) (odd : Odd T)
    (all : ∀ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∨
       sequence R u (n+1+T) ≤ sequence R u (n+1)) :
    ∃ p > 0, ∃ K ≥ M, ∀ k ≥ K, AddAt R u (k+p) ↔ AddAt R u k := by
  classical
  obtain ⟨J,hJ,E⟩ := envelope g
  obtain ⟨L,hL,b,P⟩ := parity g
  obtain ⟨h,rfl⟩ := odd
  let p := if h%2=1 then h+1 else h+2
  have shape : h+1=p ∨ h+2=p := by unfold p;split <;> omega
  have pe : p%2=0 := by unfold p;split <;> omega
  let m := J+L+2
  have back (k : ℕ) (hk : k ≥ m) (a : AddAt R u (k+p)) : AddAt R u k := by
    have q := P (k+p) (by unfold m at hk;omega) a
    have l := (E (k+p) (by unfold m at hk;omega)).1
    have d := ((recX g (k+p) (by unfold m at hk;omega)).1 a).2.2
    let j := k+p-h
    have j0 : j+h=k+p ∧ (j=k+1 ∨ j=k+2) := by unfold j;omega
    have jm : J+2 ≤ j ∧ L+2 ≤ j := by unfold m at hk;omega
    have c : Y R u (k+p) ≤ X R u j := by
      have t := all (2*j-1) (by omega)
      rw [show 2*j-1+1 = 2*j by omega,show 2*j-1 = 2*(j-1)+1 by omega,
        show 2*(j-1)+1+2 = 2*(j-1)+3 by omega, g.1 _ (by omega),
        show 2*j+(2*h+1) = 2*(k+p)+1 by omega] at t
      unfold Y X
      exact_mod_cast t.resolve_left (by simp)
    have either : AddAt R u (j-2) ∨ AddAt R u (j-1) := by
      by_contra! hn
      have v := (E (j-2) (by omega)).2
      have s := ((recX g (j-2) (by omega)).2 hn.1).1
      have t := ((recX g (j-1) (by omega)).2 hn.2).1
      rw [show j-2+1=j-1 by omega] at s
      rw [show j-1+1=j by omega] at t
      omega
    rcases either with a'|a'
    · have := P (j-2) (by omega) a'
      rwa [show j-2 = k by omega] at a'
    · have := P (j-1) (by omega) a'
      rwa [show j-1 = k by omega] at a'
  let f (i : ℕ) := if AddAt R u i then 1 else 0
  let count (k : ℕ) := ∑ i ∈ Finset.range p, f (k+i)
  have bal (k : ℕ) : count (k+1)+f k = count k + f (k+p) := by
    unfold count
    conv_rhs => rw [← Finset.sum_range_succ (fun i => f (k+i))]
    simp only [Finset.sum_range_succ',Nat.add_zero]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => congrArg f (by omega))
  obtain ⟨K,hK,minK⟩ := floorNat count m
  have eq (k : ℕ) (hk : K ≤ k) : count k = count K := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have l := minK (k+1) (by omega)
      have t := bal k
      by_cases a : AddAt R u (k+p)
      · simp only [f,if_pos a,if_pos (back k (by omega) a)] at t
        omega
      · have : f (k+p) = 0 := if_neg a
        omega
  refine ⟨p,by omega,K,by unfold m at hK;omega,fun k hk => ⟨back k (by omega),?_⟩⟩
  intro a
  by_contra hn
  have t := bal k
  rw [eq k hk,eq (k+1) (by omega),show f k = 1 from if_pos a,
    show f (k+p) = 0 from if_neg hn] at t
  omega


variable {p K : ℕ}

def delta (R u p k : ℕ) := X R u (k+p) - X R u k

lemma shift (g : good R u M) (hK : K ≥ M)
    (per : ∀ k ≥ K, AddAt R u (k+p) ↔ AddAt R u k) (k : ℕ) (hk : K ≤ k) :
    (AddAt R u k → delta R u p (k+1) = delta R u p k + 4*p) ∧
    (¬ AddAt R u k → 2*delta R u p (k+1) = delta R u p k + 4*p) := by
  have a := recX g k (by omega)
  have b := recX g (k+p) (by omega)
  unfold delta
  rw [show k+1+p = k+p+1 by omega]
  constructor
  · intro s
    have e := (a.1 s).1
    have f := (b.1 ((per k hk).mpr s)).1
    omega
  · intro s
    have e := (a.2 s).1
    have f := (b.2 (mt (per k hk).mp s)).1
    omega

lemma linear (g : good R u M) (hK : K ≥ M) (hp : p > 0)
    (per : ∀ k ≥ K, AddAt R u (k+p) ↔ AddAt R u k) :
    ∃ J ≥ K, ∀ k ≥ J, (∀ q : ℕ, X R u (k+q*p) = X R u k + q*delta R u p k) ∧
      0 ≤ delta R u p k ∧ delta R u p k ≤ 12*p := by
  let d := delta R u p
  let z (k : ℕ) := (d (k+p) - d k).natAbs
  have step (k : ℕ) (hk : K ≤ k) :
      z (k+1) ≤ z k ∧ (¬ AddAt R u k → 2*z (k+1) = z k) := by
    have a := shift g hK per k hk
    have b := shift g hK per (k+p) (by omega)
    unfold z d
    rw [show k+1+p = k+p+1 by omega]
    by_cases t : AddAt R u k
    · have e := a.1 t
      have f := b.1 ((per k hk).mpr t)
      exact ⟨by omega,fun r => (r t).elim⟩
    · have e := a.2 t
      have f := b.2 (mt (per k hk).mp t)
      omega
  obtain ⟨J,hJ,h⟩ := trap z K (fun k hk => (step k hk).1) (by
    intro k hk hz
    obtain ⟨v,w⟩ := step k hk
    obtain ⟨v',w'⟩ := step (k+1) (by omega)
    rw [show k+2=k+1+1 by omega]
    by_cases a : AddAt R u k
    · have := w' (((recX g k (by omega)).1 a).2.1)
      omega
    · have := w a
      omega)
  obtain ⟨L,hL,F⟩ := envelope g
  refine ⟨max J L,by omega,fun k hk => ?_⟩
  have eq (q : ℕ) : X R u (k+q*p) = X R u k + q*d k ∧ d (k+q*p)=d k := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, Nat.cast_succ]
      have v := h (k+q*p) (by omega)
      unfold z at v
      have w : X R u (k+q*p+p) = X R u (k+q*p) + d (k+q*p) := by unfold d delta;ring
      rw [add_mul,one_mul]
      omega
  refine ⟨fun q => (eq q).1,?_⟩
  let q := (X R u k).natAbs + 12*k + 6*R + 3
  have U := F (k+q*p) (by omega)
  have v := (eq q).1
  rw [Nat.cast_add,Nat.cast_mul] at U
  change 0 ≤ d k ∧ d k ≤ 12*p
  constructor
  · by_contra h0
    have t := mul_le_mul_of_nonneg_left (show d k ≤ -1 by omega) (Nat.cast_nonneg (α:=ℤ) q)
    unfold q at *
    omega
  · by_contra h0
    have t := mul_le_mul_of_nonneg_left (show 12*(p:ℤ)+1 ≤ d k by omega) (Nat.cast_nonneg (α:=ℤ) q)
    rw [mul_add,mul_one,show (q:ℤ)*(12*p)=12*((q:ℤ)*p) by ring] at t
    unfold q at *
    omega


lemma origin (g : good R u M) (hK : K ≥ M) (hp : p > 0)
    (per : ∀ k ≥ K, AddAt R u (k+p) ↔ AddAt R u k) :
    ∃ v d : ℤ, ∃ Q : ℕ, 2*R-48 ≤ v ∧
      ∀ q ≥ Q, X R u (q*p-1) = v + q*d := by
  classical
  obtain ⟨J,hJ,bd⟩ := linear g hK hp per
  let D := delta R u p
  let E (k : ℕ) := (k:ℤ)*D k - p*X R u k + 2*(p:ℤ)*R
  let f (k : ℕ) := (E k - (if AddAt R u k then 24*(p:ℤ) else 36*p)).toNat
  have bound (k : ℕ) (hk : J ≤ k) : f (k+1) < f k ∨ f (k+1) = 0 := by
    have ub : D k ≤ 12*p := (bd k hk).2.2
    have x := recX g k (by omega)
    have d := shift g hK per k (by omega)
    by_cases h : AddAt R u k
    · obtain ⟨ex,no,_⟩ := x.1 h
      have e : E (k+1) = E k + D k - p - 2*(p:ℤ)*R := by
        unfold E D
        rw [ex,d.1 h,Nat.cast_add,Nat.cast_one]
        ring
      have nn : 0 ≤ 2*(p:ℤ)*R := by positivity
      simp only [f,if_pos h,if_neg no]
      omega
    · have e : 2 * E (k+1) = E k + D k - 2*p := by
        unfold E D
        rw [Nat.cast_add,Nat.cast_one]
        linear_combination ((k:ℤ)+1) * d.2 h - (p:ℤ) * (x.2 h).1
      simp only [f,if_neg h]
      split <;> omega
  obtain ⟨L,hL,minL⟩ := floorNat f J
  let b := L+1
  let k := b*p-1
  have be : k+1 = b*p := by
    have := Nat.le_mul_of_pos_right b hp
    unfold k b at *
    omega
  have hk : J ≤ k := by
    have t := Nat.le_mul_of_pos_right b hp
    unfold b at *
    omega
  have z : f L = 0 := by
    have t := minL (L+1) (by omega)
    have := bound L hL
    omega
  have z' : f k = 0 := by
    have lk : L ≤ k := by
      have t := Nat.le_mul_of_pos_right b hp
      unfold b at *
      omega
    suffices ∀ i ≥ L, f i = 0 from this k lk
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact z
    | succ k lk ih =>
      have := bound k (by omega)
      omega
  have cap : E k ≤ 36*p := by
    unfold f at z'
    split at z' <;> omega
  let v := X R u k - b*D k
  have e : (p:ℤ)*v = 2*(p:ℤ)*R - E k - D k := by
    unfold v E
    have : (k:ℤ)+1 = b*p := by exact_mod_cast be
    linear_combination D k * this
  refine ⟨v,D k,b,?_,?_⟩
  · have t : D k ≤ 12*p := (bd k hk).2.2
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ) by omega)
    rw [mul_sub,show (p:ℤ)*(2*R) = 2*(p:ℤ)*R by ring]
    omega
  · intro q hq
    have h := (bd k hk).1 (q-b)
    have s : q*p-1=k+(q-b)*p := by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right p hq;omega
    rw [s,h,Nat.cast_sub hq]
    unfold v D
    ring


/-- Every finite precision at the proposed signed point is matched by
an actual term, with its update modulus matched at the same time. -/
def Near (R u M m : ℕ) (v : ℤ) :=
  ∀ l : ℕ, 0 < l → ∃ n ≥ 2*M,
    (l:ℤ) ∣ (n:ℤ)+2-m ∧ (l:ℤ) ∣ (sequence R u n : ℤ)-v

lemma near_zero (g : good R u M) (hK : K ≥ M) (hp : p > 0)
    (per : ∀ k ≥ K, AddAt R u (k+p) ↔ AddAt R u k) :
    ∃ v : ℤ, 2*R-48 ≤ v ∧ Near R u M 0 v := by
  obtain ⟨v,d,Q,hv,F⟩ := origin g hK hp per
  refine ⟨v,hv,fun l hl => ?_⟩
  let q := l*(M+Q+1)
  have lo : M+Q+1 ≤ q := Nat.le_mul_of_pos_left _ hl
  have t := Nat.le_mul_of_pos_right q hp
  have b : 1 ≤ q*p := by omega
  refine ⟨2*(q*p-1),by omega,?_,?_⟩
  · rw [Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_sub b]
    refine ⟨2*((M:ℤ)+Q+1)*p,?_⟩
    unfold q
    push_cast
    ring
  · change (l:ℤ) ∣ X R u (q*p-1) - v
    rw [F q (by omega)]
    refine ⟨((M:ℤ)+Q+1)*d,?_⟩
    unfold q
    push_cast
    ring

lemma actual (g : good R u M) (n : ℕ) (hn : 2*M ≤ n) :
    (sequence R u n).gcd (n+2) ≤ 2 := by
  rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · rw [show n = 2*k by omega]
    exact g.2 k (by omega)
  · rw [h,show 2*k+1+2=2*k+3 by omega,g.1 k (by omega)]
    decide

lemma small (g : good R u M) {m : ℕ} {v : ℤ} (t : Near R u M m v) :
    0 < Int.gcd v m ∧ Int.gcd v m ≤ 2 := by
  have bound (l : ℕ) (hl : 0 < l) (a : (l:ℤ) ∣ v) (b : (l:ℤ) ∣ m) : l ≤ 2 := by
    obtain ⟨n,hn,hm,hv⟩ := t l hl
    have aa : l ∣ sequence R u n := by exact_mod_cast (dvd_sub_left a).mp hv
    have bb : l ∣ n+2 := by exact_mod_cast (dvd_sub_left b).mp hm
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (show 0 < n+2 by omega))
      (Nat.dvd_gcd aa bb)).trans (actual g n hn)
  have h0 : 0 < Int.gcd v m := by
    by_contra! f
    have j : Int.gcd v m = 0 := by omega
    have a := Int.gcd_dvd_left v (m:ℤ)
    have b := Int.gcd_dvd_right v (m:ℤ)
    rw [j,Nat.cast_zero,zero_dvd_iff] at a b
    have := bound 3 (by decide) (by rw [a];simp) (by rw [b];simp)
    omega
  exact ⟨h0,bound _ h0 (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)⟩


def act (R m : ℕ) (v : ℤ) : ℤ :=
  if 2 ∣ v ∧ 2 ∣ m then v/2 else v+m+R

lemma advance (g : good R u M) {m : ℕ} {v : ℤ} (t : Near R u M m v) :
    Near R u M (m+1) (act R m v) := by
  intro l hl
  obtain ⟨n,hn,h1,h2⟩ := t (2*l) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h1 h2
  have a : 2 ∣ (n:ℤ)+2-m := dvd_trans (dvd_mul_right ..) h1
  have b : 2 ∣ (sequence R u n : ℤ)-v := dvd_trans (dvd_mul_right ..) h2
  have d := actual g n hn
  have e := Nat.gcd_pos_of_pos_right (sequence R u n) (show 0 < n+2 by omega)
  obtain ⟨s,hs⟩ := h1
  obtain ⟨r,hr⟩ := h2
  refine ⟨n+1,by omega,⟨2*s,?_⟩,?_⟩
  · push_cast
    linear_combination hs
  · unfold act
    rw [OMA.S_oeis_a262922.sequence.eq_2]
    by_cases f : 2 ∣ v ∧ 2 ∣ m
    · have c := Nat.dvd_gcd (show 2 ∣ sequence R u n by omega) (show 2 ∣ n+2 by omega)
      rw [if_pos f, if_neg (by omega : ¬ (sequence R u n).gcd (n+2) = 1),
        show (sequence R u n).gcd (n+2) = 2 by omega]
      refine ⟨r,?_⟩
      rw [mul_assoc] at hr
      omega
    · have da := Nat.gcd_dvd_left (sequence R u n) (n+2)
      have db := Nat.gcd_dvd_right (sequence R u n) (n+2)
      have c : (sequence R u n).gcd (n+2) = 1 := by
        by_contra bad
        have w : (sequence R u n).gcd (n+2) = 2 := by omega
        rw [w] at da db
        omega
      rw [if_neg f,if_pos c]
      refine ⟨2*(r+s),?_⟩
      push_cast
      linear_combination hr + hs

def test (R : ℕ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | j+1, m, v => decide (0 < Int.gcd v m ∧ Int.gcd v m ≤ 2) &&
    test R j (m+1) (act R m v)

lemma force (g : good R u M) {m : ℕ} {v : ℤ} (t : Near R u M m v) (j : ℕ) :
    test R j m v = true := by
  induction j generalizing m v with
  | zero => rfl
  | succ j ih =>
    rw [test,Bool.and_eq_true]
    exact ⟨decide_eq_true (small g t),ih (advance g t)⟩

set_option maxHeartbeats 4000000 in
lemma short (R : ℕ) (h4 : 4 ≤ R) (h26 : R ≤ 26)
    (v : ℤ) (l : -2 ≤ v) (h : v ≤ 2) :
    test R 24 0 v = false := by
  interval_cases R <;> interval_cases v <;> decide +kernel

lemma impossible (g : good R u M) {T : ℕ} (hT : 5 ≤ T) (odd : Odd T)
    (all : ∀ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∨
       sequence R u (n+1+T) ≤ sequence R u (n+1)) (hR : 4 ≤ R) : False := by
  obtain ⟨p,hp,K,hK,per⟩ := word g hT odd all
  obtain ⟨v,l,t⟩ := near_zero g hK hp per
  have f := (small g t).2
  simp at f
  have bad := force g t 24
  rw [short R hR (by omega) v (by omega) (by omega)] at bad
  contradiction

end ShiftWord

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H3_R1_H1_R1.H3 := by
  intro R u T N M hr _ ht odd hm _ h ha hb _
  exact ShiftWord.impossible (R:=R) (u:=u) (M:=M) ⟨ha,hb⟩ ht odd
    (fun n hn => h n (hm.trans hn)) hr
