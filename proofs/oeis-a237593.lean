import OMAStatements.S_oeis_a237593
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-! # Consecutive partitions and staircase lengths

A partition into k consecutive positive parts is specified uniquely
by its smallest part. Its sum is k times that part plus 0+...+(k-1).
The length of the kth staircase segment is the difference between two
successive cumulative counts.
-/

namespace Staircase
open Finset Filter OMA.S_oeis_a237593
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
  | nil => simp [crossSum,det]
  | cons q qs ih => simp [crossSum,ih]

def polygon (n : ℕ) : List Point :=
  ((n:ℤ),0)::walk (n,0) true (lengths n 1 (r n))++[(0,0)]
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

/-! # Nonnegative changes in clipped staircase widths

Write a positive integer as v times its odd part u, with v a power of
two. Pair the odd divisor d with c = u/d. If one marks an even-length
partition, its partner marks a shorter odd-length partition with at
least the same smallest part. Cancellation works at every height t.
-/

def partWidth (t : ℕ) (p : ℕ×ℕ) : ℤ := if t<p.2 then turnSign p.1 else 0
def factorWidth (t d b : ℕ) := partWidth t (decode (d,b))
def width (n t : ℕ) := ∑ p∈counted n, partWidth t p
def changeWidth (m t : ℕ) := ∑ d∈m.divisors.filter Odd, factorWidth t d (m/d)

lemma width_sum (n t : ℕ) : width n t=∑ m∈Icc 1 n, changeWidth m t := by
  unfold width changeWidth
  rw [sum_odd_factors n _ (fun q => partWidth t (decode q)),factors_by_total]
  · rfl
  · intro k a hk ha
    rw [(enc_props hk ha).2.2.2.1]

lemma width_term {t d b : ℕ} (o : Odd d) :
    factorWidth t d b =
      if d<2*b then (if t<(2*b-d+1)/2 then 1 else 0)
      else (if t<(d-2*b+1)/2 then -1 else 0) := by
  have he : Even (2*b) := ⟨b,by omega⟩
  by_cases h : d<2*b <;> simp [factorWidth,partWidth,decode,h,turnSign,o.neg_one_pow,he.neg_one_pow]

lemma width_pair {t v d c : ℕ} (hv : 0<v) (hd : Odd d) (hc : Odd c) :
    0≤factorWidth t d (v*c)+factorWidth t c (v*d) := by
  wlog hdc : d≤c generalizing d c
  · rw [add_comm]; exact this hc hd (by omega)
  have dp : 0<d := by have := Nat.odd_iff.mp hd; omega
  have cp : 0<c := by omega
  have d' := Nat.le_mul_of_pos_left d hv
  have c' := Nat.le_mul_of_pos_left c hv
  rw [width_term hd,width_term hc,if_pos (show d<2*(v*c) by omega)]
  by_cases h : c<2*(v*d)
  · rw [if_pos h]; split <;> split <;> omega
  · rw [if_neg h]; split <;> split <;> omega

lemma width_change_nonneg (m t : ℕ) : 0≤changeWidth m t := by
  by_cases hz : m=0
  · simp [changeWidth,hz]
  obtain ⟨s,u,uo,hm⟩ := Nat.exists_eq_two_pow_mul_odd hz
  let v := 2^s
  have hv : 0<v := by dsimp [v]; positivity
  change m=v*u at hm
  have up : 0<u := by have := Nat.odd_iff.mp uo; omega
  have divs : m.divisors.filter Odd=u.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,_⟩,o⟩
      rw [hm] at h
      exact ⟨(o.coprime_two_right.pow_right s).dvd_of_dvd_mul_left h,up.ne'⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨hm ▸ dvd_mul_of_dvd_right h v,hz⟩,uo.of_dvd_nat h⟩
  have mdiv {d : ℕ} (hd : d∈u.divisors) : m/d=v*(u/d) := by
    have h := (Nat.mem_divisors.mp hd).1
    obtain ⟨c,e⟩ := h
    have dp : 0<d := Nat.pos_of_dvd_of_pos ⟨c,e⟩ up
    rw [hm,e,Nat.mul_div_cancel_left _ dp,show v*(d*c)=d*(v*c) by ring,
      Nat.mul_div_cancel_left _ dp]
  let W := fun d => factorWidth t d (v*(u/d))
  have w : changeWidth m t=∑ d∈u.divisors,W d := by
    rw [changeWidth,divs]
    exact sum_congr rfl fun d hd => congrArg (factorWidth t d) (mdiv hd)
  rw [w]
  have hsum : 0≤∑ d∈u.divisors, (W d+W (u/d)) := by
    apply sum_nonneg
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    have ho := uo.of_dvd_nat dv
    have qo := uo.of_dvd_nat (Nat.div_dvd_of_dvd dv)
    have eq : u/(u/d)=d := Nat.div_div_self dv up.ne'
    unfold W
    rw [eq]
    exact width_pair hv ho qo
  rw [sum_add_distrib,Nat.sum_div_divisors] at hsum
  change 0≤(∑ d∈u.divisors,W d)+(∑ d∈u.divisors,W d) at hsum
  omega

lemma width_mono (n t : ℕ) : width n t≤width (n+1) t := by
  rw [width_sum,width_sum,sum_Icc_succ_top (by omega)]
  have := width_change_nonneg (n+1) t
  omega

/-! # Diagonal coordinates of the symmetric path

Each up or left unit step decreases x−y by one. At a fixed distance
t from the diagonal, the y-coordinate counts the up steps already
taken. Clipping the cumulative counts at t computes this coordinate.
-/

abbrev clipped (t : ℕ) := alt (fun a => ((a-t:ℕ):ℤ))

lemma climb_clip (ds : List ℕ) (t : ℕ) (v : Bool) :
    (upSteps v ds (ds.sum-t):ℤ)=if v then clipped t ds else (ds.sum-t:ℕ)-clipped t ds := by
  induction ds generalizing v with
  | nil => cases v <;> simp [upSteps,clipped,alt]
  | cons d ds ih =>
    have e : d+ds.sum-t-d=ds.sum-t := by omega
    have h : min d (d+ds.sum-t)+(ds.sum-t)=d+ds.sum-t := by omega
    cases v <;> simp only [List.sum_cons,upSteps,clipped,alt,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,e,Nat.cast_add,ih] <;> omega

lemma width_columns (n t : ℕ) :
    width n t=∑ k∈Icc 1 n,turnSign k*((levels n k-t:ℕ):ℤ) := by
  rw [width,sum_counted]
  apply sum_congr rfl
  intro k _
  simp only [partWidth,Prod.fst,Prod.snd]
  rw [←sum_filter]
  have eq : (Icc 1 (levels n k)).filter (fun a => t<a)=Icc (t+1) (levels n k) := by
    ext a; simp only [mem_filter,mem_Icc]; omega
  rw [eq,sum_const,Nat.card_Icc]
  rw [show levels n k+1-(t+1)=levels n k-t by omega]
  simp [nsmul_eq_mul,mul_comm]

def halfRuns (n : ℕ) := lengths n 1 (r n)
def yVertex (n t : ℕ) := upSteps true (halfRuns n) (n-t)

lemma half_sum (n : ℕ) : (halfRuns n).sum=n := by
  have he : levels n (1+r n)=0 := level_zero (by omega) (by rw [Nat.add_comm]; exact rank_lt n)
  have s := entry_sum (n:=n) (k:=1) (m:=r n) (by decide)
  rw [he,Nat.add_zero] at s
  simpa [levels,base,halfRuns] using s

lemma height_eq (n t : ℕ) : (yVertex n t:ℤ)=width n t := by
  have he : levels n (1+r n)=0 := level_zero (by omega) (by rw [Nat.add_comm]; exact rank_lt n)
  have h := signed (fun a => ((a-t:ℕ):ℤ)) (k:=1) (by decide) he
  rw [show turnSign 1=1 by decide,one_mul,shift_sum (r n)
    (fun k => turnSign k*((levels n k-t:ℕ):ℤ))] at h
  have a := climb_clip (halfRuns n) t true
  rw [half_sum n,if_pos rfl] at a
  rw [yVertex,a,width_columns]
  change alt (fun a => ((a-t:ℕ):ℤ)) (lengths n 1 (r n))=_
  rw [h]
  apply sum_subset
  · exact Icc_subset_Icc le_rfl ((le_tri _).trans (rank_le n))
  · intro k hk hn
    have hp := (mem_Icc.mp hk).1
    have notr : ¬k≤r n := fun h => hn (mem_Icc.mpr ⟨hp,h⟩)
    have hz := level_zero hp (show n<tri k by have := le_rank (n:=n) (k:=k); omega)
    simp [hz]

lemma vertex_nesting (n t : ℕ) : yVertex n t≤yVertex (n+1) t := by
  exact_mod_cast (show (yVertex n t:ℤ)≤(yVertex (n+1) t:ℤ) by
    rw [height_eq,height_eq]; exact width_mono n t)

/-! # Reflection, area, and nesting of the complete Dyck path -/

def endpoint (p : Point) (v : Bool) : List ℕ → Point
  | [] => p
  | d::ds => endpoint (step p v d) (!v) ds

lemma end_gap (p : Point) (v : Bool) (ds : List ℕ) :
    (endpoint p v ds).1-(endpoint p v ds).2=p.1-p.2-ds.sum := by
  induction ds generalizing p v with
  | nil => simp [endpoint]
  | cons d ds ih => cases v <;> simp [endpoint,ih,step] <;> ring

lemma two_last (p : Point) (qs : List Point) (q r : Point) :
    crossSum p (qs++[q,r])=crossSum p (qs++[q])+det q r := by
  induction qs generalizing p with
  | nil => simp [crossSum,det]
  | cons v vs ih => simp [crossSum,ih,add_assoc]

def halfPath (n : ℕ) : List Point := ((n:ℤ),0)::walk (n,0) true (halfRuns n)
def fullPath (n : ℕ) : List Point := halfPath n++(halfPath n).reverse.map Prod.swap++[(0,0)]

lemma paired_walk (p : Point) (v : Bool) (ds : List ℕ) :
    let vs := walk p v ds
    crossSum p (vs++vs.reverse.map Prod.swap++[p.swap])=
      2*crossSum p vs+det (endpoint p v ds) (endpoint p v ds).swap := by
  induction ds generalizing p v with
  | nil => simp [walk,endpoint,crossSum,det]
  | cons d ds ih =>
    let q := step p v d
    let us := walk q (!v) ds
    dsimp only
    simp only [walk,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.append_assoc,crossSum,endpoint]
    change det p q+crossSum q (us++(us.reverse.map Prod.swap++[q.swap,p.swap]))=_
    have e := two_last q (us++us.reverse.map Prod.swap) q.swap p.swap
    have h := ih q (!v)
    change crossSum q (us++us.reverse.map Prod.swap++[q.swap])=_ at h
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e h ⊢
    rw [e,h]
    change det p q+(2*crossSum q us+det (endpoint q (!v) ds) (endpoint q (!v) ds).swap+det q.swap p.swap)=
      2*(det p q+crossSum q us)+det (endpoint q (!v) ds) (endpoint q (!v) ds).swap
    simp [det]; ring

lemma complete_area (n : ℕ) : crossSum (0,0) (fullPath n)=2*sigmaSum n := by
  let p : Point := (n,0)
  let ds := halfRuns n
  let vs := walk p true ds
  have h := paired_walk p true ds
  have e := end_gap p true ds
  have s : ds.sum=n := half_sum n
  rw [s] at e
  have diag : (endpoint p true ds).1=(endpoint p true ds).2 := by
    change _-_=(n:ℤ)-0-n at e; omega
  have zero : det (endpoint p true ds) (endpoint p true ds).swap=0 := by simp [det,diag]
  change crossSum p (vs++vs.reverse.map Prod.swap++[p.swap])=
    2*crossSum p vs+det (endpoint p true ds) (endpoint p true ds).swap at h
  rw [zero,add_zero] at h
  have old := signed_area n
  change crossSum (0,0) (p::vs++[(0,0)])=sigmaSum n at old
  simp only [List.cons_append,crossSum,edge_close,det,zero_mul,sub_self,zero_add] at old
  change crossSum (0,0) ((p::vs)++(p::vs).reverse.map Prod.swap++[(0,0)])=_
  rw [edge_close]
  simp only [List.cons_append,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,crossSum,
    det,zero_mul,sub_self,zero_add]
  change crossSum p (vs++(vs.reverse.map Prod.swap++[p.swap]))=_
  rw [←List.append_assoc,h,old]

noncomputable def pathOrdinate (n : ℕ) (s : ℝ) : ℝ :=
  let t := ⌊|s|⌋₊
  let z := |s|-(t:ℝ)
  (1-z)*yVertex n t+z*yVertex n (t+1)

lemma path_nesting (n : ℕ) (s : ℝ) : pathOrdinate n s≤pathOrdinate (n+1) s := by
  let t := ⌊|s|⌋₊
  have h₁ := Nat.floor_le (abs_nonneg s)
  have h₂ := Nat.lt_floor_add_one |s|
  have a : 0≤|s|-(t:ℝ) := by dsimp [t]; linarith
  have b : 0≤1-(|s|-(t:ℝ)) := by dsimp [t]; linarith
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast vertex_nesting n t) b)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast vertex_nesting n (t+1)) a)

lemma area (n : ℕ) : area2 n = 2*sigmaSum n := by
  change |crossSum (0,0) (fullPath n)|=_
  rw [complete_area,abs_of_nonneg]
  unfold sigmaSum
  positivity
end Staircase

open Staircase in
theorem OMA.solution : type_of% @OMA.S_oeis_a237593.main := by
  refine ⟨area,fun n s _ => path_nesting n s,fun n => ?_⟩
  rw [area,area]
  unfold sigmaSum
  rw [Finset.sum_Icc_succ_top (by omega)]
  ring
