import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1

-- Reduction Arxiv.2501.03234.conjecture_4_2.R1.H2.R1.H1.R1.H2.R1 of step Arxiv.2501.03234.conjecture_4_2.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1_H2_R1

open Finset

/-!
Write B(a,b) for the sum of the signs indexed by floor(aj/b), 1 ≤ j < b.
The odd-row identity below is due to @bigdegenenergy. We prove a signed
Euclidean algorithm for these rows. Subtracting k copies of a from b
earns exactly k. Folding a modulo twice the new denominator preserves the
sign or reverses it. Each nonterminal step at least halves the denominator.

The initial quotients already supply (6 + t/3)p where t counts doublings
from 100000. We prove this by pairing reciprocal terms on dyadic intervals,
then counting the first twelve quotient levels beyond the prefix.
The two remaining estimates concern disjoint digits. One has no iteration.
The other starts at smaller denominators and uses a bounded recurrence.
Neither estimate refers to the theta sum or its harmonic comparison.
-/

/-- First correction, just one signed quotient per odd integer. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    -((15 + (Nat.log 2 (p/100000) : ℤ)) * p) ≤
      6 * ∑ i ∈ range (p/2),
        let a := 2*i+1
        let r := (p-1)%a+1
        let s := a%(2*r)
        let w := min s (2*r-s)
        (if s ≤ r then (1:ℤ) else -1) * (((r-1)/w:ℕ):ℤ)

/-- Only digits from the third onwards. The two preceding divisions have
already reduced the second argument to at most a quarter of p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    let E := Nat.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
      (fun _ f x y =>
        let r := (y-1)%x+1
        let s := x%(2*r)
        (((y-1)/x:ℕ):ℤ)+(if s ≤ r then 1 else -1) * f (min s (2*r-s)) r);
    -((9 + (Nat.log 2 (p/100000) : ℤ)) * p) <
      6 * ∑ i ∈ range (p/2),
        let a := 2*i+1
        let r := (p-1)%a+1
        let s := a%(2*r)
        let w := min s (2*r-s)
        let u := (r-1)%w+1
        let v := w%(2*u)
        (if s ≤ r then (1:ℤ) else -1) * (if v ≤ u then 1 else -1) *
          E (Nat.log 2 p) (min v (2*u-v)) u

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.lean#L35-L143 (via LTS Wiki)
lemma floor_nat_div (a j p : ℕ) : ⌊(a * j : ℚ) / p⌋₊ = a * j / p := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.lean#L35-L143 (via LTS Wiki)
private lemma quotient_reflect (p h j : ℕ) (hp : p.Prime)
    (hh : h ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hh
  obtain ⟨j1, j2⟩ := mem_Ico.mp hj
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with hdiv | hdiv
    · exact (not_le_of_gt h2) (Nat.le_of_dvd h1 hdiv)
    · exact (not_le_of_gt j2) (Nat.le_of_dvd j1 hdiv)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by
    rw [← add_mul, Nat.sub_add_cancel h2.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  set r1 := h * j % p
  set r2 := (p - h) * j % p
  have key : p * (q1 + q2) + (r1 + r2) = p * j := by
    rw [← hsum, ← e1, ← e2]
    ring
  have hlt : q1 + q2 < j := by
    by_contra hc
    rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc
    rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.lean#L35-L143 (via LTS Wiki)
private lemma sum_Ico_reflect_one (p : ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ Ico 1 p, f (p - a) = ∑ a ∈ Ico 1 p, f a := by
  simpa using (Finset.sum_Ico_reflect f 1 (m := p) (n := p) (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.lean#L35-L143 (via LTS Wiki)
private lemma S_eq_floor_rows (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S
  rw [← sum_Ico_reflect_one p (fun a => Arxiv.«2501.03234».S' a p)]
  apply sum_congr rfl
  intro a ha
  unfold Arxiv.«2501.03234».S'
  apply sum_congr rfl
  intro j hj
  rw [floor_nat_div]
  have hq := quotient_reflect p a j hp ha hj
  have he : j + 1 + (p - a) * j / p = a * j / p + 2 * ((p - a) * j / p + 1) := by omega
  rw [he, pow_add, pow_mul]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.lean#L35-L143 (via LTS Wiki)
private lemma floor_row_even (p a : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) (he : Even a) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) = 0 := by
  have hpair : (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p)) =
      -(∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hq := quotient_reflect p j a hp hj ha
    rw [mul_comm (p - j) a, mul_comm j a] at hq
    obtain ⟨b, hb⟩ := he
    have hmod : (a * (p - j) / p + a * j / p) % 2 = 1 := by omega
    by_cases h0 : (a * j / p) % 2 = 0
    · have h1 : (a * (p - j) / p) % 2 = 1 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h0, h1]
    · have h1 : (a * j / p) % 2 = 1 := by omega
      have h2 : (a * (p - j) / p) % 2 = 0 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h1, h2]
  have hs : (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) =
      -(∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) := by
    calc
      _ = ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) :=
        (sum_Ico_reflect_one p (fun j => (-1 : ℤ) ^ (a * j / p))).symm
      _ = _ := hpair
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.lean#L35-L143 (via LTS Wiki)
private lemma split_Ico_odd_even {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ a ∈ Ico 1 (2 * n + 1), f a =
      (∑ i ∈ range n, f (2 * i + 1)) + ∑ i ∈ range n, f (2 * i + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih,
      sum_range_succ, sum_range_succ]
    ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.lean#L35-L143 (via LTS Wiki)
lemma S_eq_odd_floor_rows (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    Arxiv.«2501.03234».S p =
      ∑ i ∈ range (p / 2), ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) := by
  obtain ⟨n, hn⟩ := ho
  have hp_eq : p = 2 * n + 1 := by omega
  subst p
  rw [S_eq_floor_rows (2 * n + 1) hp, split_Ico_odd_even, show (2 * n + 1) / 2 = n by omega]
  have hz : (∑ i ∈ range n, ∑ j ∈ Ico 1 (2 * n + 1),
      (-1 : ℤ) ^ ((2 * i + 2) * j / (2 * n + 1))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    exact floor_row_even (2 * n + 1) (2 * i + 2) hp
      (mem_Ico.mpr ⟨by omega, by omega⟩) ⟨i + 1, by omega⟩
  rw [hz, add_zero]

lemma below {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : m ≤ a) :
    ((Ico 1 b).filter (fun j => a*j/b < m)).card = (m*b-1)/a := by
  by_cases z : m=0
  · simp [z]
  have e : (Ico 1 b).filter (fun j => a*j/b < m) = Icc 1 ((m*b-1)/a) := by
    ext j
    rw [mem_filter,mem_Ico,mem_Icc,Nat.div_lt_iff_lt_mul hb,Nat.le_div_iff_mul_le ha,mul_comm j a]
    have ep : 0 < m*b := by positivity
    constructor
    · rintro ⟨⟨hj,_⟩,lt⟩
      exact ⟨hj,by omega⟩
    · rintro ⟨hj,lt⟩
      have ab := Nat.mul_le_mul_right b hm
      have jb : j < b := Nat.lt_of_mul_lt_mul_left (by omega : a*j < a*b)
      exact ⟨⟨hj,jb⟩,by omega⟩
  simp [e,Nat.card_Icc]

lemma level {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (h : m < a) :
    ((Ico 1 b).filter (fun j => a*j/b = m)).card + (m*b-1)/a = ((m+1)*b-1)/a := by
  rw [←below ha hb h.le,←below ha hb h]
  let s := Ico 1 b
  let f := fun j : ℕ => a*j/b
  have eq : s.filter (fun j => f j < m+1) =
      s.filter (fun j => f j=m) ∪ s.filter (fun j => f j < m) := by
    ext j
    by_cases hj : j ∈ s <;> simp only [mem_filter,mem_union,hj,true_and,false_and,or_self]
    omega
  have dis : Disjoint (s.filter (fun j => f j=m)) (s.filter (fun j => f j < m)) := by
    rw [disjoint_left]
    intro j x y
    exact (mem_filter.mp y).2.ne (mem_filter.mp x).2
  exact (card_union_of_disjoint dis).symm.trans (congrArg card eq.symm)

lemma by_level {a b : ℕ} (pa : 0 < a) (hb : 0 < b) :
    (∑ j ∈ Ico 1 b, (-1:ℤ)^(a*j/b)) =
    ∑ m ∈ range a, (((Ico 1 b).filter (fun j => a*j/b=m)).card:ℤ)*(-1:ℤ)^m := by
  have map (j : ℕ) (hj : j ∈ Ico 1 b) : a*j/b ∈ range a := by
    rw [mem_range,Nat.div_lt_iff_lt_mul hb]
    exact Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hj).2 (by omega)
  rw [←sum_fiberwise_of_maps_to (g:=fun j=>a*j/b) map (fun j=>(-1:ℤ)^(a*j/b))]
  apply sum_congr rfl
  intro m _
  calc
    _ = ∑ _j ∈ (Ico 1 b).filter (fun j => a*j/b=m), (-1:ℤ)^m :=
      sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    _ = _ := by simp

/-- Translation of the denominator contributes an exact integer. -/
lemma advance {a b : ℕ} (ha : Odd a) (hb : 0 < b) (k : ℕ) :
    (∑ j ∈ Ico 1 (b+k*a), (-1:ℤ)^(a*j/(b+k*a))) =
    (k:ℤ) + ∑ j ∈ Ico 1 b, (-1:ℤ)^(a*j/b) := by
  have pa := ha.pos
  have p : 0 < b+k*a := by omega
  have adv (m : ℕ) : (m*(b+k*a)-1)/a = (m*b-1)/a+m*k := by
    by_cases zm : m=0
    · simp [zm]
    have pm : 0 < m*b := by positivity
    rw [show m*(b+k*a)-1 = m*b-1+m*k*a by rw [mul_add,←mul_assoc];omega,Nat.add_mul_div_right _ _ pa]
  have alt : (∑ m ∈ range a, (-1:ℤ)^m)=1 := by
    obtain ⟨n,rfl⟩ := ha
    clear pa p adv
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1=2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,pow_succ _ (2*n+1)]
      ring
  rw [by_level pa p,by_level pa hb,show (k:ℤ)=(k:ℤ)*∑ m ∈ range a,(-1:ℤ)^m by rw [alt,mul_one],
    mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have h := level pa p (mem_range.mp hm)
  have g := level pa hb (mem_range.mp hm)
  rw [adv,adv,add_mul m 1 k,one_mul] at h
  rw [←add_mul]
  congr 1
  omega

lemma periodic {a b : ℕ} (pb : 0 < b) :
    (∑ j ∈ Ico 1 b, (-1:ℤ)^(a*j/b)) =
      ∑ j ∈ Ico 1 b, (-1:ℤ)^((a%(2*b))*j/b) := by
  apply sum_congr rfl
  intro j _
  have aj : a*j=a%(2*b)*j+2*(a/(2*b)*j)*b := by
    have e := congrArg (fun x : ℕ => x*j) (Nat.mod_add_div a (2*b))
    nlinarith only [e]
  rw [aj,Nat.add_mul_div_right _ _ pb,pow_add,pow_mul]
  simp

lemma reflected {a b : ℕ} (pb : 0 < b) (lt : a < 2*b) (co : a.Coprime b) :
    (∑ j ∈ Ico 1 b, (-1:ℤ)^(a*j/b)) =
      -∑ j ∈ Ico 1 b, (-1:ℤ)^((2*b-a)*j/b) := by
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨pj,lj⟩ := mem_Ico.mp hj
  have nz : 0 < a*j%b := by
    by_contra! h
    have d := co.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h))
    exact lj.not_ge (Nat.le_of_dvd pj d)
  let u := a*j/b
  let v := (2*b-a)*j/b
  have e : b*(u+v) + (a*j%b+(2*b-a)*j%b) = b*(2*j) := by
    have t := Nat.div_add_mod (a*j) b
    have s := Nat.div_add_mod ((2*b-a)*j) b
    have f := congrArg (fun x : ℕ => x*j) (Nat.sub_add_cancel lt.le)
    unfold u v
    nlinarith only [t,s,f]
  have lo : u+v < 2*j := Nat.lt_of_mul_lt_mul_left (by omega : b*(u+v)<b*(2*j))
  have hi : 2*j < u+v+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_add]
    have := Nat.mod_lt (a*j) pb
    have := Nat.mod_lt ((2*b-a)*j) pb
    omega
  change (-1:ℤ)^u = -(-1:ℤ)^v
  by_cases h : u%2=0
  · simp [neg_one_pow_eq_pow_mod_two,h,show v%2=1 by omega]
  · simp [neg_one_pow_eq_pow_mod_two,show u%2=1 by omega,show v%2=0 by omega]

/-- One division followed by a fold, with the contraction invariant. -/
lemma turn {a b : ℕ} (ha : Odd a) (ab : a ≤ b) (co : a.Coprime b) :
    let k := (b-1)/a
    let r := (b-1)%a+1
    let s := a%(2*r)
    let w := min s (2*r-s)
    let ε : ℤ := if s ≤ r then 1 else -1
    Odd w ∧ w ≤ r ∧ w.Coprime r ∧ (r=1 ∨ 2*r ≤ b) ∧
      (∑ j ∈ Ico 1 b, (-1:ℤ)^(a*j/b)) =
        (k:ℤ)+ε*(∑ j ∈ Ico 1 r, (-1:ℤ)^(w*j/r)) := by
  intro k r s w ε
  have pa := ha.pos
  have pr : 0 < r := Nat.succ_pos _
  have er : b=r+k*a := by
    have := Nat.mod_add_div (b-1) a
    unfold k r
    rw [mul_comm ((b-1)/a) a]
    omega
  have cr : a.Coprime r := (Nat.coprime_add_mul_right_right a r k).mp (er ▸ co)
  have es : a=s+r*(2*(a/(2*r))) := by
    unfold s
    rw [←mul_assoc,mul_comm r 2,Nat.mod_add_div]
  have cs : r.Coprime s := (Nat.coprime_add_mul_left_right r s (2*(a/(2*r)))).mp
    (by rw [←es]; exact cr.symm)
  have os : Odd s := by
    have := Nat.odd_iff.mp ha
    rw [show r*(2*(a/(2*r)))=2*(r*(a/(2*r))) by ring] at es
    exact Nat.odd_iff.mpr (by omega)
  have less : s < 2*r := Nat.mod_lt _ (by omega)
  have ry : r=1 ∨ 2*r ≤ b := by
    by_cases h : k=0
    · rw [h,zero_mul,add_zero] at er
      have rb : r ≤ a := by have := Nat.mod_lt (b-1) pa; unfold r; omega
      have ar : a=r := by omega
      have one := cr
      rw [ar,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at one
      exact Or.inl one
    · have rb : r ≤ a := by have := Nat.mod_lt (b-1) pa; unfold r; omega
      have := Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero h)
      right
      omega
  have h := advance ha pr k
  rw [←er,periodic (a:=a) pr] at h
  by_cases l : s ≤ r
  · have m : w=s := min_eq_left (by omega)
    refine ⟨m.symm ▸ os,by omega,by rw [m];exact cs.symm,ry,?_⟩
    rw [m,show ε=1 by simp [ε,l],one_mul]
    exact h
  · have m : w=2*r-s := min_eq_right (by omega)
    have cw : w.Coprime r := by
      let d := w.gcd r
      have da : d ∣ w := Nat.gcd_dvd_left _ _
      have db : d ∣ r := Nat.gcd_dvd_right _ _
      have ds : d ∣ s := (Nat.dvd_sub_iff_right less.le (dvd_mul_of_dvd_right db 2)).mp (m ▸ da)
      have u := Nat.Coprime.of_dvd db ds cs
      change d=1
      simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] using u
    refine ⟨Nat.odd_iff.mpr (by have := Nat.odd_iff.mp os; omega),by omega,cw,ry,?_⟩
    rw [m,show ε = -1 by simp [ε,l],neg_one_mul]
    exact h.trans (congrArg (fun t : ℤ => (k:ℤ)+t) (reflected pr less cs.symm))

lemma evaluate {n a b : ℕ} (ha : Odd a) (ab : a ≤ b) (co : a.Coprime b)
    (bound : b < 2^(n+1)) :
    (∑ j ∈ Ico 1 b, (-1:ℤ)^(a*j/b)) =
    Nat.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
      (fun _ f x y =>
        let r := (y-1)%x+1
        let s := x%(2*r)
        (((y-1)/x:ℕ):ℤ)+(if s ≤ r then 1 else -1) * f (min s (2*r-s)) r) n a b := by
  induction n generalizing a b with
  | zero =>
    have pa := ha.pos
    have one : b=1 := by omega
    simp [one]
  | succ n ih =>
    have h := turn ha ab co
    dsimp only at h
    obtain ⟨ow,wr,cw,small,eq⟩ := h
    have ep : 1 < (2:ℕ)^(n+1) := one_lt_pow₀ (by decide) (by omega)
    have lim : (b-1)%a+1 < 2^(n+1) := by
      rw [pow_succ _ (n+1)] at bound
      omega
    rw [eq,ih ow wr cw lim]



/-- Pair the two ends of the new block when the prefix length doubles. -/
lemma double_harmonic (m : ℕ) (pm : 0 < m) :
    (∑ i ∈ range m, (1:ℚ)/(2*i+1)) + 1/3 ≤
    ∑ i ∈ range (2*m), (1:ℚ)/(2*i+1) := by
  rw [two_mul,sum_range_add]
  apply add_le_add_right
  let f (i : ℕ) : ℚ := 1/(2*((m+i:ℕ):ℚ)+1)
  have pair : ∀ i ∈ range m, (2:ℚ)/(3*m) ≤ f i + f (m-1-i) := by
    intro i hi
    have eq : m-1-i+i+1=m := by have := mem_range.mp hi; omega
    let a : ℚ := 2*((m+i:ℕ):ℚ)+1
    let b : ℚ := 2*((m+(m-1-i):ℕ):ℚ)+1
    have t : a+b=6*m := by
      have u := congrArg (Nat.cast : ℕ → ℚ) eq
      unfold a b
      push_cast at u ⊢
      linarith
    change (2:ℚ)/(3*m) ≤ 1/a+1/b
    rw [show (3:ℚ)*m=(a+b)/2 by linarith]
    have pa : 0<a := by unfold a; positivity
    have pb : 0<b := by unfold b; positivity
    field_simp
    nlinarith [sq_nonneg (a-b)]
  have a := sum_le_sum pair
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_range_reflect] at a
  have eq : (m:ℚ)*(2/(3*m))=2/3 := by field_simp
  rw [eq] at a
  change (1:ℚ)/3 ≤ ∑ i ∈ range m, f i
  linarith

set_option maxHeartbeats 500000 in
lemma oddPrefix (t : ℕ) : 5+(t:ℚ)/3 ≤ ∑ i ∈ range (4096*2^t), (1:ℚ)/(2*i+1) := by
  have aux (x : ℕ) : (7:ℚ)/3+x/3 ≤ ∑ i ∈ range (16*2^x), (1:ℚ)/(2*i+1) := by
    induction x with
    | zero =>
      change (7:ℚ)/3+0/3 ≤ ∑ i ∈ range 16, (1:ℚ)/(2*i+1)
      norm_num [sum_range_succ]
    | succ n ih =>
      rw [show 16*2^(n+1)=2*(16*2^n) by ring]
      apply le_trans _ (double_harmonic _ (by positivity))
      push_cast
      linarith
  have h := aux (8+t)
  rw [pow_add,←mul_assoc,show 16*2^8=4096 by decide] at h
  push_cast at h
  linarith

lemma oddPrefix_bound {p t n : ℕ} (pp : 0 < p) (nn : n=4096*2^t) :
    (15+t)*p ≤ 3*(∑ i ∈ range n, (p-1)/(2*i+1))+3*n := by
  have s (i : ℕ) (_ : i ∈ range n) :
      (p:ℚ)*(1/(2*i+1)) ≤ (((p-1)/(2*i+1):ℕ):ℚ)+1 := by
    have e := Nat.mod_add_div (p-1) (2*i+1)
    have u := Nat.mod_lt (p-1) (show 0 < 2*i+1 by omega)
    have z : p ≤ (((p-1)/(2*i+1):ℕ)+1)*(2*i+1) := by
      rw [Nat.add_mul,one_mul,mul_comm ((p-1)/(2*i+1))]
      omega
    rw [←mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast z)
  have a := sum_le_sum s
  rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at a
  have h := oddPrefix t
  rw [←nn] at h
  have u := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) p)
  have d : (15+(t:ℚ))*p ≤ 3*(∑ i ∈ range n, (((p-1)/(2*i+1):ℕ):ℚ))+3*n := by
    linarith only [a,u]
  exact_mod_cast d

set_option maxHeartbeats 500000 in
lemma tail_bound {p n : ℕ} (pp : 100000 ≤ p) (small : 100000*n ≤ 4096*p) :
    p+n ≤ ∑ i ∈ Ico n (p/2), (p-1)/(2*i+1) := by
  let R := Ico n (p/2)
  let term (j i : ℕ) := if i < p/(2*(j+1)) then 1 else 0
  have each (i : ℕ) (_ : i ∈ R) :
      (∑ j ∈ range 12, term j i) ≤ (p-1)/(2*i+1) := by
    let s := (range 12).filter (fun j => i < p/(2*(j+1)))
    have sub : s ⊆ range ((p-1)/(2*i+1)) := by
      intro j hj
      have d := (mem_filter.mp hj).2
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < 2*(j+1))).mp
        (show i+1 ≤ p/(2*(j+1)) from d)
      rw [mem_range]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*i+1)).mpr
      have h' : (j+1)*(2*i+1)+1 ≤ p := by nlinarith only [h,Nat.zero_le j]
      exact Nat.le_sub_one_of_lt h'
    have h := card_le_card sub
    rw [card_range] at h
    unfold term
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact h
  have count (j : ℕ) (_ : j ∈ range 12) :
      p/(2*(j+1)) ≤ (∑ i ∈ R, term j i)+n := by
    have e : R.filter (fun i => i<p/(2*(j+1))) = Ico n (p/(2*(j+1))) := by
      have l : p/(2*(j+1)) ≤ p/2 := Nat.div_le_div_left (by omega) (by decide)
      ext x
      simp only [R,mem_filter,mem_Ico]
      omega
    unfold term
    rw [←sum_filter,e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_id]
    omega
  have h := sum_le_sum count
  rw [sum_add_distrib,sum_comm,sum_const,card_range,nsmul_eq_mul] at h
  have low : p+13*n ≤ ∑ j ∈ range 12, p/(2*(j+1)) := by
    have harm : (31:ℚ)/20 ≤ ∑ j ∈ range 12, (1:ℚ)/(2*((j:ℚ)+1)) := by
      norm_num [sum_range_succ]
    have lt (j : ℕ) (_ : j ∈ range 12) :
        (p:ℚ)*(1/(2*((j:ℚ)+1))) ≤ ((p/(2*(j+1)):ℕ):ℚ)+1 := by
      have h := Nat.lt_mul_div_succ p (by omega : 0<2*(j+1))
      rw [←mul_div_assoc,mul_one]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_comm _ (2*((j:ℚ)+1))]
      exact_mod_cast h.le
    have h := sum_le_sum lt
    rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
    have ll : (100000:ℚ)*n ≤ 4096*p := by exact_mod_cast small
    have bound : (100000:ℚ) ≤ p := by exact_mod_cast pp
    have e : (p:ℚ)+13*n ≤ ∑ j ∈ range 12, ((p/(2*(j+1)):ℕ):ℚ) := by
      linarith only [bound,ll,h,mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℚ) p)]
    exact_mod_cast e
  have := sum_le_sum each
  change p+n ≤ ∑ i ∈ R, (p-1)/(2*i+1)
  omega

/-- Uniform lower bound for the contribution of the first divisions. -/
lemma bank (p t : ℕ) (lp : 100000*2^t ≤ p) :
    (18+t)*p ≤ 3*(∑ i ∈ range (p/2), (p-1)/(2*i+1)) := by
  let n := 4096*2^t
  have pp : 100000 ≤ p := (Nat.le_mul_of_pos_right 100000 (by positivity)).trans lp
  have small : 100000*n ≤ 4096*p := by unfold n;omega
  have h := oddPrefix_bound (by omega : 0 < p) (show n=4096*2^t from rfl)
  have u := tail_bound pp small
  rw [←sum_range_add_sum_Ico (f:=fun i=>(p-1)/(2*i+1)) (by omega : n ≤ p/2)]
  rw [show (18+t)*p=(15+t)*p+3*p by ring]
  omega

lemma combine (p : ℕ) (hp : p.Prime) (lp : 100000 ≤ p) (h1 : H1) (h2 : H2) :
    2*(p:ℤ) < ∑ i ∈ range (p/2), ∑ j ∈ Ico 1 p, (-1:ℤ)^((2*i+1)*j/p) := by
  let t := Nat.log 2 (p/100000)
  let E := Nat.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
      (fun _ f x y =>
        let r := (y-1)%x+1
        let s := x%(2*r)
        (((y-1)/x:ℕ):ℤ)+(if s ≤ r then 1 else -1) * f (min s (2*r-s)) r)
  let first (i : ℕ) : ℕ := (p-1)/(2*i+1)
  let nextQ (i : ℕ) : ℤ :=
    let a := 2*i+1
    let r := (p-1)%a+1
    let s := a%(2*r)
    let w := min s (2*r-s)
    (if s ≤ r then (1:ℤ) else -1) * (((r-1)/w:ℕ):ℤ)
  let rest (i : ℕ) : ℤ :=
    let a := 2*i+1
    let r := (p-1)%a+1
    let s := a%(2*r)
    let w := min s (2*r-s)
    let u := (r-1)%w+1
    let v := w%(2*u)
    (if s ≤ r then (1:ℤ) else -1) * (if v ≤ u then 1 else -1) *
      E (Nat.log 2 p) (min v (2*u-v)) u
  have terms (i : ℕ) (hi : i ∈ range (p/2)) :
      (∑ j ∈ Ico 1 p, (-1:ℤ)^((2*i+1)*j/p)) = (first i:ℤ)+nextQ i+rest i := by
    have h := mem_range.mp hi
    have small : 2*i+1 < p := by omega
    have co : (2*i+1).Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun hd => small.not_ge (Nat.le_of_dvd (by omega) hd))).symm
    have bound : p < 2^(Nat.log 2 p + 2 + 1) := by
      apply Nat.lt_pow_of_log_lt (by decide)
      omega
    rw [evaluate ⟨i,rfl⟩ small.le co bound]
    let a := 2*i+1
    let r := (p-1)%a+1
    let s := a%(2*r)
    let w := min s (2*r-s)
    let u := (r-1)%w+1
    let v := w%(2*u)
    let e : ℤ := if s ≤ r then 1 else -1
    let f : ℤ := if v ≤ u then 1 else -1
    let q : ℤ := ((r-1)/w:ℕ)
    let z := E (Nat.log 2 p) (min v (2*u-v)) u
    change (first i:ℤ)+e*(q+f*z) = (first i:ℤ)+e*q+e*f*z
    ring
  rw [sum_congr rfl terms,sum_add_distrib,sum_add_distrib]
  have ht : 100000*2^t ≤ p := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0<100000)).mp
      (Nat.pow_log_le_self 2 (by omega : p/100000 ≠ 0))
  have h0 : (18+(t:ℤ))*p ≤ 3*(∑ i ∈ range (p/2), (first i:ℤ)) := by
    exact_mod_cast bank p t ht
  have hq : -((15+(t:ℤ))*p) ≤ 6*(∑ i ∈ range (p/2), nextQ i) := h1 p hp lp
  have hz : -((9+(t:ℤ))*p) < 6*(∑ i ∈ range (p/2), rest i) := h2 p hp lp
  linarith only [h0,hq,hz]

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p _ hp lp _ _
  rw [S_eq_odd_floor_rows p hp (hp.odd_of_ne_two (by omega))]
  exact combine p hp lp h1 h2

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1_H2_R1
