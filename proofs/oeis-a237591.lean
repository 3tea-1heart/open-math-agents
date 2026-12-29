import OMAStatements.S_oeis_a237591
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b026ef39a922149a274fc810048838017a0e917/proofs/oeis-a237593.lean (staircase and divisor pairing)

/-! # Consecutive partitions and staircase lengths

A partition into k consecutive positive parts is specified uniquely
by its smallest part. Its sum is k times that part plus 0+...+(k-1).
The length of the kth staircase segment is the difference between two
successive cumulative counts.
-/

namespace Staircase
open Finset Filter OMA.S_oeis_a237591
open scoped Topology

def tri (k : ℕ) := k*(k+1)/2
def base (k : ℕ) := k*(k-1)/2

lemma base_sum (k : ℕ) : base k=∑ i∈range k, i := (sum_range_id k).symm

lemma base_succ (k : ℕ) : base (k+1)=base k+k := by rw [base_sum,sum_range_succ,←base_sum]
lemma base_next (k : ℕ) : base (k+1)=tri k := by simp [base,tri,Nat.mul_comm]
lemma tri_succ (k : ℕ) : tri (k+1)=tri k+(k+1) := by rw [←base_next,base_succ,base_next]
lemma twice_tri (k : ℕ) : 2*tri k=k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri_succ,Nat.mul_add,ih]; ring
lemma le_tri (k : ℕ) : k≤tri k := by cases k with | zero => decide | succ k => rw [tri_succ]; omega
def levels (n k : ℕ) := (n-base k)/k
lemma le_rank {n k : ℕ} : k ≤ r n ↔ tri k ≤ n := by
  unfold r
  have h : 1 ≤ (8*n+1).sqrt := Nat.le_sqrt.mpr (by omega)
  rw [show k ≤ ((8*n+1).sqrt-1)/2 ↔ 2*k+1 ≤ (8*n+1).sqrt by omega,Nat.le_sqrt,
    show (2*k+1)*(2*k+1)=4*(k*(k+1))+1 by ring,←twice_tri]
  omega

lemma rank_le (n : ℕ) : tri (r n) ≤ n := le_rank.mp le_rfl
lemma rank_lt (n : ℕ) : n < tri (r n+1) := lt_of_not_ge fun h => by
  have := le_rank.mpr h
  omega

def starts (n k : ℕ) := (Icc 1 n).filter fun a => (List.range' a k).sum≤n

lemma part_sum (k a : ℕ) : (List.range' a k).sum=k*a+base k := by simp [List.sum_range',base]

lemma level_ge {n k a : ℕ} (hk : 0<k) (ha : 0<a) :
    a≤levels n k ↔ k*a+base k≤n := by
  rw [levels,Nat.le_div_iff_mul_le hk,Nat.mul_comm a k]
  have hp := Nat.mul_pos hk ha
  omega

lemma starts_eq (n k : ℕ) (hk : 0<k) : starts n k=Icc 1 (levels n k) := by
  ext a
  simp only [starts,mem_filter,mem_Icc,part_sum]
  by_cases ha : 1≤a
  · have h := level_ge (n:=n) hk ha
    have hh : a≤k*a := Nat.le_mul_of_pos_left _ hk
    omega
  · tauto

lemma count_starts (n k : ℕ) (hk : 0<k) : (starts n k).card=levels n k := by
  rw [starts_eq n k hk,Nat.card_Icc]
  omega

lemma card_parts (n k : ℕ) (hk : 0<k) :
    (parts n k).card=levels n k := by
  change ((starts n k).image (fun a => List.range' a k)).card=_
  rw [card_image_of_injective,count_starts n k hk]
  intro a b eq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (List.cons.inj eq).1

lemma level_zero {n k : ℕ} (hk : 0<k) (h : n<tri k) : levels n k=0 := by
  have a := level_ge (n:=n) (a:=1) hk (by decide)
  rw [Nat.mul_one] at a
  rw [←base_next,base_succ] at h
  omega

lemma level_down (n k : ℕ) (hk : 0<k) : levels n (k+1)≤levels n k := by
  rcases Nat.eq_zero_or_pos (levels n (k+1)) with h|h
  · omega
  apply (level_ge hk h).mpr
  have t := (level_ge (n:=n) (k:=k+1) (by omega) h).mp le_rfl
  rw [base_succ,Nat.add_mul,Nat.one_mul] at t
  omega

lemma entry_sum {n k m : ℕ} (hk : 0<k) :
    (lengths n k m).sum+levels n (k+m)=levels n k := by
  induction m generalizing k with
  | zero => simp [lengths]
  | succ m ih =>
    have t := ih (k:=k+1) (by omega)
    have h := level_down n k hk
    rw [lengths,List.sum_cons,f,card_parts _ _ hk,card_parts _ _ (by omega),
      show k+(m+1)=k+1+m by omega]
    omega

def det (p q : Point) := p.1*q.2-p.2*q.1
def alt (F : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | d::ds => F (d+ds.sum)-alt F ds

abbrev squareAlt := alt (fun a => (a:ℤ)^2)

lemma shoelace_walk (ds : List ℕ) (v : Bool) (y : ℤ) :
    let c : ℤ := ds.sum
    let p : Point := (y+c,y)
    crossSum p (walk p v ds)=y*c+(if v then squareAlt ds else c^2-squareAlt ds) := by
  induction ds generalizing v y with
  | nil => cases v <;> simp [walk,crossSum,squareAlt,alt]
  | cons d ds ih =>
    cases v
    · have h := ih true y
      simp only [walk,crossSum,step,Bool.false_eq_true,if_false,Bool.not_false,
        List.sum_cons,Nat.cast_add,if_true,squareAlt,alt] at h ⊢
      rw [show y+(d+ds.sum)-d=y+ds.sum by ring,h]
      ring
    · have h := ih false (y+d)
      simp only [walk,crossSum,step,if_true,Bool.not_true,List.sum_cons,Nat.cast_add,
        Bool.false_eq_true,if_false,squareAlt,alt] at h ⊢
      rw [show y+(d+ds.sum)=y+d+ds.sum by ring,h]
      ring

def turnSign (k : ℕ) : ℤ := -(-1:ℤ)^k
lemma turn_next (k : ℕ) : turnSign (k+1)= -turnSign k := by simp [turnSign,pow_succ]
lemma signed (F : ℕ → ℤ) {n k m : ℕ} (hk : 0<k) (he : levels n (k+m)=0) :
    turnSign k*alt F (lengths n k m)=
      ∑ j∈range m, turnSign (k+j)*F (levels n (k+j)) := by
  induction m generalizing k with
  | zero => simp [lengths,alt]
  | succ m ih =>
    have e := ih (k:=k+1) (by omega) ((show k+(m+1)=k+1+m by omega) ▸ he)
    have sum := entry_sum (n:=n) (k:=k) (m:=m+1) hk
    rw [he,Nat.add_zero] at sum
    change f n k+(lengths n (k+1) m).sum=levels n k at sum
    rw [sum_range_succ']
    simp only [lengths,alt,sum,Nat.add_zero]
    have a : (∑ j∈range m,turnSign (k+(j+1))*F (levels n (k+(j+1)))) =
        turnSign (k+1)*alt F (lengths n (k+1) m) := by
      rw [e]
      exact sum_congr rfl fun j _ => by rw [show k+(j+1)=k+1+j by omega]
    rw [a,turn_next]
    ring

@[simp] lemma edge_close (p : Point) (qs : List Point) :
    crossSum p (qs++[(0,0)])=crossSum p qs := by
  induction qs generalizing p with
  | nil => simp [crossSum]
  | cons q qs ih => simp [crossSum,ih]

lemma polygon_sum (n : ℕ) : crossSum (0,0) (polygon n)=
    ∑ j∈range (r n), turnSign (1+j)*(levels n (1+j):ℤ)^2 := by
  have terminal : levels n (1+r n)=0 := level_zero (by omega) (by
    rw [Nat.add_comm]; exact rank_lt n)
  have start : levels n 1=n := by simp [levels,base]
  have sum := entry_sum (n:=n) (k:=1) (m:=r n) (by decide)
  rw [terminal,start,Nat.add_zero] at sum
  have h := shoelace_walk (lengths n 1 (r n)) true 0
  simp only [sum,zero_add,zero_mul,if_true] at h
  have h' := signed (fun a => (a:ℤ)^2) (k:=1) (by decide) terminal
  rw [show turnSign 1=1 by decide,one_mul] at h'
  simpa [polygon,crossSum,squareAlt] using h.trans h'

/-! # Consecutive partitions and odd divisors

A partition with smallest part a and length k has twice its sum equal
to k(2a+k−1). Its two factors have opposite parities. The smaller one
is k, so the odd factor determines both k and a.
-/

def total (p : ℕ×ℕ) := p.1*p.2+base p.1
def long (k a : ℕ) := 2*a+k-1
def encode (p : ℕ×ℕ) : ℕ×ℕ :=
  if Odd p.1 then (p.1,long p.1 p.2/2) else (long p.1 p.2,p.1/2)
def decode (q : ℕ×ℕ) : ℕ×ℕ :=
  if q.1<2*q.2 then (q.1,(2*q.2-q.1+1)/2) else (2*q.2,(q.1-2*q.2+1)/2)

lemma factor_sum {k a : ℕ} (hk : 0<k) (ha : 0<a) :
    2*total (k,a)=k*long k a := by
  have h := twice_tri k
  rw [←base_next,base_succ] at h
  have eq : long k a +1=2*a+k := by unfold long; omega
  have t := congrArg (k*·) eq
  change 2*(k*a+base k)=_
  nlinarith

lemma enc_props {k a : ℕ} (hk : 0<k) (ha : 0<a) :
    let q := encode (k,a)
    Odd q.1 ∧ 0<q.2 ∧ q.1*q.2=total (k,a) ∧ decode q=(k,a) ∧
      turnSign k*(2*(a:ℤ)-1)=2*(q.2:ℤ)-q.1 := by
  have fs := factor_sum hk ha
  have ll : k<long k a := by unfold long; omega
  have eq : long k a+1=2*a+k := by unfold long; omega
  by_cases h : Odd k
  · have ko := Nat.odd_iff.mp h
    have e : 2*(long k a/2)=long k a := by omega
    have t := congrArg (k*·) e
    simp only [encode,h,if_true,decode,Prod.fst,Prod.snd]
    rw [if_pos (show k<2*(long k a/2) by omega),turnSign,h.neg_one_pow]
    refine ⟨trivial,by omega,by nlinarith,by congr 1 <;> omega,?_⟩
    omega
  · have ko : k%2=0 := by rw [Nat.odd_iff] at h; omega
    have e : 2*(k/2)=k := by omega
    have t := congrArg (·*long k a) e
    have ho : Odd (long k a) := Nat.odd_iff.mpr (by omega)
    have he : Even k := Nat.even_iff.mpr ko
    simp only [encode,h,if_false,decode,Prod.fst,Prod.snd]
    rw [if_neg (show ¬long k a<2*(k/2) by omega),turnSign,he.neg_one_pow]
    refine ⟨ho,by omega,by nlinarith,by congr 1 <;> omega,?_⟩
    omega

lemma dec_props {d b : ℕ} (hd : Odd d) (hb : 0<b) :
    let p := decode (d,b)
    0<p.1 ∧ 0<p.2 ∧ encode p=(d,b) ∧ total p=d*b := by
  have odd := Nat.odd_iff.mp hd
  have nz : 0<d := by omega
  by_cases h : d<2*b
  · let a := (2*b-d+1)/2
    have ha : 0<a := by dsimp [a]; omega
    have l : long d a=2*b := by dsimp [long,a]; omega
    have e : encode (d,a)=(d,b) := by simp [encode,hd,l]
    have eq := (enc_props nz ha).2.2.1
    rw [e] at eq
    simpa only [decode,Prod.fst,Prod.snd,h,if_true] using
      (show 0<d ∧ 0<a ∧ encode (d,a)=(d,b) ∧ total (d,a)=d*b from ⟨nz,ha,e,eq.symm⟩)
  · let a := (d-2*b+1)/2
    have ha : 0<a := by dsimp [a]; omega
    have l : long (2*b) a=d := by dsimp [long,a]; omega
    have he : ¬Odd (2*b) := by rw [Nat.odd_iff]; omega
    have e : encode (2*b,a)=(d,b) := by simp [encode,he,l]
    have hz : 0<2*b := by omega
    have eq := (enc_props hz ha).2.2.1
    rw [e] at eq
    simpa only [decode,Prod.fst,Prod.snd,h,if_false] using
      (show 0<2*b ∧ 0<a ∧ encode (2*b,a)=(d,b) ∧ total (2*b,a)=d*b from ⟨hz,ha,e,eq.symm⟩)

def counted (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => total p≤n
def oddFactors (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p : ℕ×ℕ => Odd p.1 ∧ p.1*p.2≤n

lemma mem_counted {n k a : ℕ} : (k,a)∈counted n ↔ 0<k ∧ 0<a ∧ total (k,a)≤n := by
  rw [counted,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  change (((1≤k ∧ k≤n) ∧ 1≤a ∧ a≤n) ∧ k*a+base k≤n) ↔ 0<k ∧ 0<a ∧ k*a+base k≤n
  constructor
  · rintro ⟨⟨⟨hk,_⟩,ha,_⟩,h⟩; exact ⟨hk,ha,h⟩
  · rintro ⟨hk,ha,h⟩
    have := Nat.le_mul_of_pos_left a hk
    have := Nat.le_mul_of_pos_right k ha
    exact ⟨⟨⟨hk,by omega⟩,⟨ha,by omega⟩⟩,h⟩

lemma mem_factors {n d b : ℕ} : (d,b)∈oddFactors n ↔ Odd d ∧ 0<b ∧ d*b≤n := by
  simp only [oddFactors,mem_filter,mem_product,mem_Icc,Prod.fst,Prod.snd]
  constructor
  · tauto
  · rintro ⟨o,bp,h⟩
    have dp : 0<d := by have := Nat.odd_iff.mp o; omega
    have := Nat.le_mul_of_pos_left b dp
    have := Nat.le_mul_of_pos_right d bp
    exact ⟨⟨⟨dp,by omega⟩,⟨bp,by omega⟩⟩,o,h⟩

lemma sum_odd_factors {M : Type*} [AddCommMonoid M] (n : ℕ) (F G : ℕ×ℕ → M)
    (h : ∀ k a, 0<k → 0<a → F (k,a)=G (encode (k,a))) :
    ∑ p∈counted n, F p=∑ q∈oddFactors n, G q := by
  apply sum_bij' (fun p _ => encode p) (fun q _ => decode q)
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,hn⟩ := mem_counted.mp m
    obtain ⟨o,hp,eq,_,_⟩ := enc_props hk ha
    exact mem_factors.mpr ⟨o,hp,eq.le.trans hn⟩
  · rintro ⟨d,b⟩ m
    obtain ⟨ho,hb,hn⟩ := mem_factors.mp m
    obtain ⟨hk,ha,_,eq⟩ := dec_props ho hb
    exact mem_counted.mpr ⟨hk,ha,eq.le.trans hn⟩
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,_⟩ := mem_counted.mp m
    exact (enc_props hk ha).2.2.2.1
  · rintro ⟨d,b⟩ m
    obtain ⟨ho,hb,_⟩ := mem_factors.mp m
    exact (dec_props ho hb).2.2.1
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,_⟩ := mem_counted.mp m
    exact h k a hk ha

/-! # Signed odd divisor weights

Divisor complementation permutes all divisors of m. On the even
divisors, d ↦ 2(m/d) is another involution. Splitting the first sum
by parity and using the second involution evaluates the signed sum.
-/

lemma even_partner {m d : ℕ} (h : d∈m.divisors.filter (fun i => ¬Odd i)) :
    2*(m/d)∈m.divisors.filter (fun i => ¬Odd i) ∧ 2*(m/(2*(m/d)))=d := by
  obtain ⟨hm,ho⟩ := mem_filter.mp h
  obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hm
  obtain ⟨b,eq⟩ := dv
  have hd : 0<d := Nat.pos_of_dvd_of_pos ⟨b,eq⟩ (by omega)
  have hb : 0<b := by
    by_contra! hh
    have hz : b=0 := by omega
    rw [hz,Nat.mul_zero] at eq
    exact nz eq
  have even : Even d := Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
  obtain ⟨a,ha⟩ := even
  have m₁ : m=(2*b)*a := by rw [eq,ha]; ring
  have quot : m/d=b := by rw [eq,Nat.mul_div_cancel_left _ hd]
  rw [quot]
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨a,m₁⟩,nz⟩,?_⟩,?_⟩
  · rw [Nat.odd_iff]; omega
  · rw [m₁,Nat.mul_div_cancel_left _ (by omega)]; omega

lemma odd_weight (m : ℕ) :
    (∑ d∈m.divisors.filter Odd, (2*((m/d:ℕ):ℤ)-(d:ℤ)))=∑ d∈m.divisors, (d:ℤ) := by
  let E := m.divisors.filter (fun d => ¬Odd d)
  have ev : (∑ d∈E, 2*((m/d:ℕ):ℤ))=∑ d∈E, (d:ℤ) := by
    apply sum_bij' (fun d _ => 2*(m/d)) (fun d _ => 2*(m/d))
    · exact fun d h => (even_partner h).1
    · exact fun d h => (even_partner h).1
    · exact fun d h => (even_partner h).2
    · exact fun d h => (even_partner h).2
    · intro d _; push_cast; rfl
  have allq := Nat.sum_div_divisors m (fun d => (d:ℤ))
  have q := sum_filter_add_sum_filter_not m.divisors Odd (fun d => ((m/d:ℕ):ℤ))
  have a := sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d:ℤ))
  change (∑ d∈E, 2*((m/d:ℕ):ℤ))=∑ d∈E, (d:ℤ) at ev
  rw [←mul_sum] at ev
  unfold E at ev
  rw [sum_sub_distrib,←mul_sum]
  linarith

lemma factors_by_total (n : ℕ) (F : ℕ×ℕ → ℤ) :
    (∑ p∈oddFactors n, F p)=∑ m∈Icc 1 n, ∑ d∈m.divisors.filter Odd, F (d,m/d) := by
  let prod := fun p : ℕ×ℕ => p.1*p.2
  have hm : ∀ p∈oddFactors n, prod p∈Icc 1 n := by
    rintro ⟨d,b⟩ h
    obtain ⟨o,hb,hn⟩ := mem_factors.mp h
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    exact mem_Icc.mpr ⟨Nat.mul_pos hd hb,hn⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro m h
  obtain ⟨hp,hn⟩ := mem_Icc.mp h
  apply sum_bij' (fun p _ => p.1) (fun d _ => (d,m/d))
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨o,_,_⟩ := mem_factors.mp h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b,e.symm⟩,by omega⟩,o⟩
  · intro d h
    obtain ⟨hd,o⟩ := mem_filter.mp h
    have dv := (Nat.mem_divisors.mp hd).1
    have e := Nat.mul_div_cancel' dv
    have hb : 0<m/d := Nat.div_pos (Nat.le_of_dvd hp dv) (Nat.pos_of_dvd_of_pos dv hp)
    exact mem_filter.mpr ⟨mem_factors.mpr ⟨o,hb,e.le.trans hn⟩,e⟩
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    have o := (mem_factors.mp h).1
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    change d*b=m at e
    simp [←e,Nat.mul_div_cancel_left _ hd]
  · intro _ _; rfl
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    have o := (mem_factors.mp h).1
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    change d*b=m at e
    simp [←e,Nat.mul_div_cancel_left _ hd]

/-! # Area from cumulative divisor sums -/

lemma shift_sum {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    (∑ j∈range r, f (1+j))=∑ k∈Icc 1 r, f k := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,sum_Icc_succ_top (by omega),ih,Nat.add_comm 1 r]

lemma sum_counted {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ×ℕ → M) :
    (∑ p∈counted n, F p)=∑ k∈Icc 1 n, ∑ a∈Icc 1 (levels n k), F (k,a) := by
  rw [counted,sum_filter,sum_product]
  apply sum_congr rfl
  intro k hk
  have hpos := (mem_Icc.mp hk).1
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  change a∈(Icc 1 n).filter (fun a => total (k,a)≤n) ↔ _
  rw [mem_filter,mem_Icc,mem_Icc]
  have hh := level_ge (n:=n) (a:=a) hpos
  change (1≤a ∧ a≤n) ∧ k*a+base k≤n ↔ 1≤a ∧ a≤levels n k
  have := Nat.le_mul_of_pos_left a hpos
  by_cases ha : 0<a
  · specialize hh ha; omega
  · omega

lemma odd_sum_square (c : ℕ) : (∑ a∈Icc 1 c, (2*(a:ℤ)-1))=(c:ℤ)^2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

lemma stair_weight (n : ℕ) :
    crossSum (0,0) (polygon n) =
      ∑ p∈counted n, turnSign p.1*(2*(p.2:ℤ)-1) := by
  rw [polygon_sum,shift_sum (r n) (fun k => turnSign k*(levels n k:ℤ)^2),sum_counted]
  simp_rw [←mul_sum,odd_sum_square]
  apply sum_subset
  · apply Icc_subset_Icc le_rfl
    exact (le_tri _).trans (rank_le n)
  · intro k hk hn
    have hp := (mem_Icc.mp hk).1
    have notr : ¬k≤r n := fun h => hn (mem_Icc.mpr ⟨hp,h⟩)
    have hz := level_zero hp (show n<tri k by have := le_rank (n:=n) (k:=k); omega)
    simp [hz]

def sigmaSum (n : ℕ) : ℤ := ∑ m∈Icc 1 n, ∑ d∈m.divisors, (d:ℤ)

lemma signed_area (n : ℕ) : crossSum (0,0) (polygon n)=sigmaSum n := by
  rw [stair_weight,sum_odd_factors n _ (fun p => 2*(p.2:ℤ)-p.1),factors_by_total]
  · exact sum_congr rfl fun m _ => odd_weight m
  · intro k a hk ha
    exact (enc_props hk ha).2.2.2.2

lemma part_two (n k : ℕ) (hk : 0<k) (hkr : k≤r n) (hn : n≤k*(k+1)) :
    f n k=1 ∨ f n k=2 := by
  have lo := le_rank.mp hkr
  let m := n - tri k
  have h : n-base k=m+k := by
    have e : base k+k=tri k := (base_succ k).symm.trans (base_next k)
    unfold m
    omega
  have hm : m < k*(k+1) := by
    have := twice_tri k
    have := le_tri k
    unfold m
    omega
  rw [f,card_parts _ _ hk,card_parts _ _ (by omega),levels,levels,base_next,h,Nat.add_div_right m hk]
  change m/k+1-m/(k+1)=1 ∨ m/k+1-m/(k+1)=2
  have a := Nat.mul_div_le m (k+1)
  have b : m/(k+1) ≤ m/k := (Nat.le_div_iff_mul_le hk).mpr (by nlinarith)
  have c : m/(k+1) < k := by nlinarith
  have d := Nat.lt_mul_div_succ m (Nat.succ_pos k)
  have e := Nat.mul_div_le m k
  have : m/k<m/(k+1)+2 := by nlinarith
  omega

lemma tendsto_card_parts_div (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((parts n k).card : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
  set T := base k
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hinv : Tendsto (fun n : ℕ => (((T + k : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_lim :
      Tendsto (fun n : ℕ => 1 / (k : ℝ) - (((T + k : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ))
        atTop (𝓝 (1 / (k : ℝ))) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (T + 1)] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    rw [card_parts n k hk,levels]
    set q := (n - T) / k
    have hlt : n - T < k * q + k := by
      simpa [Nat.mul_add, Nat.mul_one] using Nat.lt_mul_div_succ (n - T) hk
    have hnat : n ≤ (T + k) + k * q := by omega
    have hreal : (n : ℝ) ≤ ((T + k : ℕ) : ℝ) + (k : ℝ) * (q : ℝ) := by exact_mod_cast hnat
    have hlhs : 1 / (k : ℝ) - (((T + k : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ) =
        ((n : ℝ) - ((T + k : ℕ) : ℝ)) / ((k : ℝ) * (n : ℝ)) := by
      field_simp
    rw [hlhs, div_le_div_iff₀ (mul_pos hkR hnR) hnR]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    rw [card_parts n k hk,levels]
    set q := (n - T) / k
    have hmul : k * q ≤ n := le_trans (Nat.mul_div_le (n - T) k) (Nat.sub_le n T)
    have hreal : (k : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
    rw [div_le_div_iff₀ hnR hkR]
    linarith

lemma tendsto_f_div_n (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := by
  have h1 := tendsto_card_parts_div k hk
  have h2 := tendsto_card_parts_div (k + 1) (by omega)
  have hsub := h1.sub h2
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hle : (parts n (k+1)).card ≤ (parts n k).card := by
    rw [card_parts _ _ hk,card_parts _ _ (Nat.succ_pos k)]
    exact level_down n k hk
  unfold f
  rw [Nat.cast_sub hle, sub_div]

lemma part_three (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (f n (k + 1) : ℝ) / (f n k : ℝ))
      atTop (𝓝 ((k : ℝ) / ((k : ℝ) + 2))) := by
  have hnum := tendsto_f_div_n (k + 1) (by omega)
  have hden := tendsto_f_div_n k hk
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hden_ne : (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≠ 0 := by
    push_cast
    intro h
    have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hmul : (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) * ((k : ℝ) * ((k : ℝ) + 1)) = 1 := by
      field_simp
      ring
    rw [h, zero_mul] at hmul
    norm_num at hmul
  have hdiv := hnum.div hden hden_ne
  have hlim_eq :
      (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ)) /
        (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      (k : ℝ) / ((k : ℝ) + 2) := by
    push_cast
    field_simp
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact div_div_div_cancel_right₀ hn0 (f n (k + 1) : ℝ) (f n k : ℝ)

end Staircase
open Staircase in
theorem OMA.solution : type_of% @OMA.S_oeis_a237591.main := by
  refine ⟨fun n => ?_,part_two,part_three⟩
  rw [signed_area,sigmaSum]
  exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Int.ofNat_nonneg _)
