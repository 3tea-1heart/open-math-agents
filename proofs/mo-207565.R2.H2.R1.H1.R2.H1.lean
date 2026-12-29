import OMAReductions.R_mo_207565_R2_H2_R1_H1_R2

-- Step mo-207565.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction mo-207565.R2.H2.R1.H1.R2
-- Credit: @V16-git
-- H1 := let C := fun n : ℕ => ∑ i ∈ range (n+1),     if n/4 ≤ i ∧ n/4 ≤ n-i then       (-1:ℤ)^i * (n.choose i:ℤ) * (Nat.nth Nat.Prime (n-i):ℤ) else 0   ∀ k : ℕ, 100 < k → k ≤ 1311021 →     (k:ℤ)*|4*C (k+1)+4*C (k+2)+C (k+3)| ≤ 2^(k+4)

/-
A common convolution bound for all the first 1,310,921 indices of this step.

Write g i for the prime gap and u i = g i + 2*g (i+1) + g (i+2).
The signed curvature we need is the k-th difference of u. On an interval
m <= k < b, it suffices to check the differences at order m at all shifts
from 0 through b-m-1. Pascal's rule propagates the bound. This cuts the
calculation to fifteen convolutions at different orders.

For each order we use an integer kernel f below S times the normalized
binomial coefficients. The missing mass is checked by a remainder modulo
B-1. The signed error costs at most four times the prime bound times the
missing mass. The sieve works on twenty sections and constructs a polynomial
whose exponent is the prime count before each position. Its digits in base
B are the prime gaps, after dropping the first digit. Products with no
carries compute both parity classes of the convolution at once per class.

Every numeral generated for a section is checked for equality to its defining
expression by the kernel. The same holds for the joined numeral, and all
fifteen decisions are also reduced by the kernel. The elementary digit and
factorial sieve arguments reuse parts of my checks for the other finite step.
-/

namespace Rapid
open Finset

def primeBit (a : ℕ) : Bool :=
  if a%2 == 0 then a == 2
  else decide (2 ≤ a) && (Nat.gcd a (Nat.factorial (min (a-1) 96)) == 1)
def strikeAt (a d : Nat) : Nat :=
  let b := d*d + d*((a-d*d+d-1)/d) - a
  if 1048576 ≤ b then 0 else
  (((1 <<< (d*(1048576/d+1))) - 1) / ((1 <<< d)-1)) <<< b

def sweep (a t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (if a = 0 then 3 else 0)
    (fun i p => if primeBit i then p ||| strikeAt a i else p)
    t

def slice (a : Nat) : Nat :=
  let u := (1 <<< 1048576)-1
  u ^^^ (u &&& sweep a 4608)
def w : Nat := 164
def B : Nat := 1 <<< w
def S : Nat := 1 <<< 80
def fuse (a b : Nat × Nat) := (a.1+b.1, a.2+(b.2 <<< (w*a.1)))
def norm (f : Nat → Nat × Nat) (p : Nat) : Nat × Nat :=
  Nat.casesOn (motive:=fun _ => Nat × Nat) p (f 0) (fun k => f (Nat.succ k))
def exponent : Nat → Nat → Nat × Nat := Nat.rec (motive:=fun _ => Nat → Nat × Nat)
  (fun p => (p,1)) (fun i step p => if p == 0 then (0,1 <<< (i+1)) else
    let l := 1 <<< i
    fuse (norm step (p &&& ((1 <<< l)-1))) (norm step (p >>> l)))
def sectionAt (t : Nat) := exponent 20 (slice (1048576*t))

def stripes (n : Nat) := ((1 <<< (w*n))-1) / (B-1)
def start (a : Nat) := ((1+B)^a) <<< (80-a)
def twice (n v : Nat) := ((v*v) >>> 80) &&& ((S-1)*stripes (n+n+1))
def weight (a s : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) (start a)
  (fun i r => twice (a*2^i) r) s
def evenDigits (n v : Nat) := v &&& ((B-1)*(((1 <<< (w*(2*(n/2+1))))-1)/(B^2-1)))
def H : Nat := 1 <<< 135
def test (n x y t : Nat) : Bool :=
  let g := stripes n
  decide (((H+t)*g+x-y) &&& (H*g) = H*g)
def portion (r n z : Nat) := (z >>> (w*r)) &&& ((1 <<< (w*n))-1)
def T (b : Nat) := 158*S/(10*b)
def scan (g a s b : Nat) : Bool :=
  let m := a*2^s
  let q := weight a s
  let e := evenDigits m q
  let x := (g &&& ((1 <<< (w*(b+2)))-1)) * (1+B)^2
  let pos := portion (m+2) (b-m) (e*x)
  let neg := portion (m+2) (b-m) ((q-e)*x)
  decide (S ≤ q%(B-1) + 2^30) && test (b-m) pos neg (T b) && test (b-m) neg pos (T b)

lemma bit_correct (a : ℕ) (ha : a < 8192) :
    primeBit a = true ↔ Nat.Prime a := by
  rw [primeBit]
  split
  · rename_i hh
    rw [beq_iff_eq] at hh ⊢
    have hd := Nat.dvd_iff_mod_eq_zero.mpr hh
    refine ⟨fun h => h.symm ▸ Nat.prime_two, fun hp => ?_⟩
    exact (hp.dvd_iff_eq (by decide : 2≠1)).mp hd
  · rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨hl,hg⟩
      by_contra hn
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < a) hn
      have hp := Nat.minFac_prime (by omega : a ≠ 1)
      have hd : a.minFac ≤ min (a-1) 96 := by
        apply le_min
        · have ht := hp.two_le
          have : a.minFac < a := by nlinarith
          omega
        · nlinarith
      have h := Nat.dvd_gcd (Nat.minFac_dvd a)
        (Nat.dvd_factorial (Nat.minFac_pos a) hd)
      rw [hg] at h
      exact hp.not_dvd_one h
    · intro hp
      refine ⟨hp.two_le,?_⟩
      change Nat.Coprime a _
      rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
      have := hp.two_le
      omega

def stripe (d n : ℕ) : ℕ :=
  ((1 <<< (d*n)) - 1)/((1 <<< d)-1)

lemma stripe_eq (d n : ℕ) (hd : 0 < d) :
    stripe d n = ∑ i ∈ range n, (2^d:ℕ)^i := by
  have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have he : (∑ i ∈ range n, (2^d:ℕ)^i)*(2^d-1) + 1 = 2^(d*n) := by
    rw [pow_mul]
    simpa only [Nat.sub_add_cancel h.le] using geom_sum_mul_add ((2:ℕ)^d-1) n
  rw [stripe,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,← he,
    Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < 2^d-1)]

lemma stripe_step (d n : ℕ) (hd : 0 < d) :
    stripe d (n+1) = 1 + 2^d * stripe d n := by
  rw [stripe_eq _ _ hd,stripe_eq _ _ hd,sum_range_succ']
  simp_rw [pow_succ',← Finset.mul_sum,pow_zero]
  omega

lemma bit_one (i : ℕ) : Nat.testBit 1 i = true ↔ i = 0 := by
  simpa only [show (2:ℕ)^1-1=1 by decide,decide_eq_true_eq,Nat.lt_one_iff] using
    congrArg (· = true) (Nat.testBit_two_pow_sub_one 1 i) |>.to_iff

lemma stripe_test (d n i : ℕ) (hd : 0 < d) :
    (stripe d n).testBit i = true ↔ i < d*n ∧ d ∣ i := by
  have hd' : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  induction n generalizing i with
  | zero => simp [stripe]
  | succ n ih =>
    rw [stripe_step _ _ hd,Nat.mul_succ]
    rcases lt_or_ge i d with h|h
    · have he : (1 + 2^d*stripe d n).testBit i = Nat.testBit 1 i := by
        have hm := Nat.testBit_mod_two_pow (1 + 2^d*stripe d n) d i
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd',decide_eq_true h,Bool.true_and] at hm
        exact hm.symm
      rw [he,bit_one]
      constructor
      · rintro rfl; exact ⟨by omega,dvd_zero _⟩
      · rintro ⟨_,hv⟩
        by_contra hx
        exact h.not_ge (Nat.le_of_dvd (by omega) hv)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by omega : 0 < 2^d),
        Nat.div_eq_of_lt hd',zero_add]
      rw [add_lt_add_iff_right,Nat.dvd_add_left (dvd_refl d)]
      exact ih k

def startIndex (a d : ℕ) := d*d + d*((a-d*d+d-1)/d) - a

theorem first (a d : ℕ) (hd : 0 < d) :
    d*d ≤ a+startIndex a d ∧ d ∣ a+startIndex a d ∧
    ∀ i, d*d ≤ a+i → d ∣ a+i → startIndex a d ≤ i := by
  let b := (a-d*d+d-1)/d
  have h : a ≤ d*d+d*b := by
    have e := Nat.lt_mul_div_succ (a-d*d+d-1) hd
    rw [Nat.mul_add, Nat.mul_one] at e
    unfold b
    omega
  have e : a+startIndex a d = d*d+d*b := Nat.add_sub_of_le h
  rw [e]
  refine ⟨Nat.le_add_right _ _,dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _),?_⟩
  intro i hiz hi
  have v : d ∣ a+i-d*d := Nat.dvd_sub hi (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := v
  have ht' : b ≤ t := by
    apply (Nat.div_le_iff_le_mul hd).mpr
    rw [Nat.mul_comm t]
    omega
  have := Nat.mul_le_mul_left d ht'
  omega

theorem strike (a d i : ℕ) (hd : 0 < d) (hi : i < 1048576) :
    (strikeAt a d).testBit i = true ↔ d*d ≤ a+i ∧ d ∣ a+i := by
  obtain ⟨v,e,w⟩ := first a d hd
  change (if 1048576 ≤ startIndex a d then 0 else
    stripe d (1048576/d+1) <<< startIndex a d).testBit i = true ↔ _
  split
  · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    intro t
    have := w i t.1 t.2
    omega
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,stripe_test _ _ _ hd]
  constructor
  · rintro ⟨h,_,hh⟩
    exact ⟨by omega, by
      rw [show a+i = a+startIndex a d+(i-startIndex a d) by omega]
      exact dvd_add e hh⟩
  · rintro ⟨p,q⟩
    have b := w i p q
    refine ⟨b, (Nat.sub_le i _).trans_lt (hi.trans (Nat.lt_mul_div_succ _ hd)),?_⟩
    rw [← Nat.dvd_add_right e, show a+startIndex a d + (i-startIndex a d)=a+i by omega]
    exact q

def Hit (n v : ℕ) : Prop := v < 2 ∨ ∃ i < n, Nat.Prime i ∧ i*i ≤ v ∧ i ∣ v

lemma hit_succ (n v : ℕ) :
    Hit (n+1) v ↔ Hit n v ∨ (Nat.Prime n ∧ n*n ≤ v ∧ n ∣ v) := by
  unfold Hit
  constructor
  · rintro (h|⟨i,hi,t⟩)
    · exact Or.inl (.inl h)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|w
    · exact Or.inr t
    · exact Or.inl (.inr ⟨i,w,t⟩)
  · rintro ((h|⟨i,hi,t⟩)|t)
    · exact Or.inl h
    · exact Or.inr ⟨i,by omega,t⟩
    · exact Or.inr ⟨n,Nat.lt_succ_self _,t⟩

lemma hits (a n i : ℕ) (ha : a=0 ∨ 2 ≤ a) (hi : i < 1048576) (hn : n ≤ 4608) :
    (sweep a n).testBit i = true ↔ Hit n (a+i) := by
  induction n with
  | zero =>
    change (if a = 0 then (3:ℕ) else 0).testBit i = true ↔ _
    rw [show (3:ℕ) = 2^2-1 by decide]
    split
    · subst a; rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq];simp [Hit]
    · simp [Hit];omega
  | succ n ih =>
    change (if primeBit n then sweep a n ||| strikeAt a n else sweep a n).testBit i = true ↔ _
    rw [hit_succ]
    have z := bit_correct n (by omega)
    have h := ih (by omega)
    split
    · rename_i hbit
      have hp := z.mp hbit
      rw [Nat.testBit_lor,Bool.or_eq_true,h,strike a n i hp.pos hi]
      simp [hp]
    · rename_i hbit
      have hp := mt z.mpr hbit
      simp [hp,h]

lemma hit_prime (v : ℕ) (hv : v < 20971520) : ¬Hit 4608 v ↔ Nat.Prime v := by
  constructor
  · intro h
    by_contra hn
    apply h
    by_cases a : v < 2
    · exact Or.inl a
    have b := Nat.minFac_sq_le_self (by omega : 0 < v) hn
    rw [sq] at b
    exact Or.inr ⟨v.minFac,by nlinarith,Nat.minFac_prime (by omega),b,Nat.minFac_dvd _⟩
  · rintro hp (h|⟨i,hi,p,w,z⟩)
    · exact (not_lt.mpr hp.two_le) h
    have := (hp.dvd_iff_eq p.ne_one).mp z
    have b := p.two_le
    nlinarith

theorem slice_ok (a i : ℕ) (ha : a=0 ∨ 2 ≤ a) (h : a+1048576 ≤ 20971520)
    (hi : i < 1048576) : (slice a).testBit i = true ↔ Nat.Prime (a+i) := by
  rw [← hit_prime _ (by omega),← hits a 4608 i ha hi le_rfl]
  have aux (k : ℕ) (hk : i < k) (x : ℕ) :
      (((1 <<< k)-1) ^^^ (((1 <<< k)-1) &&& x)).testBit i = true ↔ ¬x.testBit i = true := by
    rw [Nat.shiftLeft_eq, one_mul]
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hk]
  exact aux _ hi _

def rank (i : ℕ) := Nat.primeCounting' i

lemma increase (i : ℕ) : rank (i+1) = rank i + if Nat.Prime i then 1 else 0 :=
  Nat.count_succ Nat.Prime i

def Lists (a n : ℕ) (v : ℕ × ℕ) : Prop :=
  rank (a+n) = rank a + v.1 ∧
  (∑ i ∈ range n, B^(rank (a+i))) = B^rank a*v.2

lemma base_eq : B = 2^w := by rw [B,Nat.shiftLeft_eq,one_mul]

lemma left_eq (x i : ℕ) : x <<< (w*i) = B^i*x := by
  rw [base_eq, ← pow_mul, Nat.shiftLeft_eq, mul_comm]

theorem Lists.join {a n m : ℕ} {v z : ℕ × ℕ}
    (l : Lists a n v) (r : Lists (a+n) m z) : Lists a (n+m) (fuse v z) := by
  obtain ⟨ha,e⟩ := l
  obtain ⟨hb,f⟩ := r
  simp only [Lists,fuse,left_eq]
  refine ⟨by rw [← Nat.add_assoc, hb, ha, Nat.add_assoc],?_⟩
  rw [sum_range_add,e]
  simp_rw [← Nat.add_assoc a]
  rw [f,ha,pow_add]
  ring

lemma blank {a n : ℕ} (h : ∀ i < n, ¬Nat.Prime (a+i)) : Lists a n (0,n) := by
  induction n with
  | zero => simp [Lists]
  | succ n ih =>
    obtain ⟨b,c⟩ := ih (fun i hi => h i (by omega))
    simp only [Lists,Nat.add_zero] at *
    rw [← Nat.add_assoc, increase,if_neg (h _ (by omega)), b,sum_range_succ,c,b]
    exact ⟨Nat.add_zero _, by ring⟩

lemma unNorm (f : ℕ → ℕ × ℕ) (p : ℕ) : norm f p = f p := by cases p <;> rfl

lemma exactBit {p i n : ℕ} (hi : i < n) :
    (p &&& ((1 <<< n)-1)).testBit i = p.testBit i := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_land,Nat.testBit_two_pow_sub_one]
  simp [hi]

lemma unit (a p : ℕ) (hp : p < 2) (h : p.testBit 0 = true ↔ Nat.Prime a) :
    Lists a 1 (p,1) := by
  rw [Nat.testBit_zero,Nat.mod_eq_of_lt hp,decide_eq_true_eq] at h
  simp only [Lists,increase,← h,sum_range_one,Nat.add_zero,mul_one]
  constructor
  · split <;> omega
  · trivial

lemma crop (p n : ℕ) : p &&& ((1 <<< n)-1) < 2^n := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.and_lt_two_pow _ (Nat.sub_lt (by positivity) (by decide))

lemma correct (s a p : ℕ) (hp : p < 2^(2^s))
    (h : ∀ i < 2^s, p.testBit i = true ↔ Nat.Prime (a+i)) :
    Lists a (2^s) (exponent s p) := by
  induction s generalizing a p with
  | zero =>
    exact unit a p (by simpa using hp) (by simpa using h 0 (by decide))
  | succ s ih =>
    change Lists a (2^(s+1)) (if p == 0 then (0,1 <<< (s+1)) else
      fuse (norm (exponent s) (p &&& ((1 <<< (1 <<< s))-1)))
           (norm (exponent s) (p >>> (1 <<< s))))
    split
    · rename_i e
      rw [beq_iff_eq] at e
      subst p
      rw [Nat.shiftLeft_eq,one_mul]
      apply blank
      intro i hi
      simp [← h i hi]
    · rw [unNorm,unNorm,show 1 <<< s = (2:ℕ)^s by rw [Nat.shiftLeft_eq,one_mul],pow_succ, Nat.mul_two]
      rw [pow_succ, Nat.mul_two] at h hp
      apply Lists.join
      · refine ih _ _ (crop ..) (fun i hi => ?_)
        rw [exactBit hi]
        exact h i (by omega)
      · refine ih _ _ ?_ (fun i hi => ?_)
        · rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (2^s)),
            ← pow_add]
          exact hp
        · rw [Nat.testBit_shiftRight,Nat.add_assoc]
          exact h (2^s+i) (by omega)

lemma high_mask (n q : ℕ) :
    ((1 <<< n)-1) ^^^ (((1 <<< n)-1) &&& q) < 2^n := by
  rw [Nat.shiftLeft_eq,one_mul]
  have h : 2^n-1 < 2^n := Nat.sub_lt (by positivity) (by decide)
  exact Nat.xor_lt_two_pow h (Nat.lt_of_le_of_lt Nat.and_le_left h)

lemma correct_size (s n a q : ℕ) (he : 2^s=n)
    (h : ∀ i < n, (((1 <<< n)-1) ^^^ (((1 <<< n)-1) &&& q)).testBit i = true ↔
      Nat.Prime (a+i)) :
    Lists a n (exponent s (((1 <<< n)-1) ^^^ (((1 <<< n)-1) &&& q))) := by
  subst n
  exact correct s a _ (high_mask _ _) h

theorem section_ok (t : ℕ) (ht : t < 20) :
    Lists (1048576*t) 1048576 (sectionAt t) := by
  refine correct_size 20 1048576 _ (sweep (1048576*t) 4608) (by decide) (fun i hi => ?_)
  exact slice_ok _ _ (by omega) (by omega) hi

noncomputable def p (i : ℕ) := Nat.nth Nat.Prime i
noncomputable def gap (i : ℕ) := p (i+1) - p i
def bins (n t : ℕ) := #((range n).filter (fun i => rank i=t))

lemma rank_step (i z : ℕ) : i < rank z ↔ p i < z := by
  have h : rank (p i) = i := Nat.primeCounting'_nth_eq _
  constructor
  · intro hz
    by_contra! hb
    exact (Nat.not_le.mpr hz) ((Nat.monotone_primeCounting' hb).trans_eq h)
  · intro hi
    have q : rank (p i+1)=i+1 := by
      rw [increase,h,if_pos (show Nat.Prime (p i) from Nat.prime_nth_prime _)]
    exact q.symm.trans_le (Nat.monotone_primeCounting' hi)

lemma p_le (i : ℕ) : p i ≤ p (i+1) :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ _)

lemma bins_gap {i n : ℕ} (hi : i+1 < rank n) : bins n (i+1) = gap i := by
  have a : p (i+1)<n := (rank_step _ _).mp hi
  have eq : ((range n).filter (fun z => rank z=i+1)) = Ioc (p i) (p (i+1)) := by
    ext z
    rw [mem_filter,mem_range,mem_Ioc,← rank_step,← not_lt,← rank_step]
    have b := rank_step (i+1) z
    omega
  rw [bins,eq,Nat.card_Ioc]
  rfl

def pack (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * b^i

theorem counted (n : ℕ) (v : ℕ × ℕ) (h : Lists 0 n v) :
    rank n = v.1 ∧ v.2 = pack B n (bins n) := by
  have z : rank 0 = 0 := rfl
  obtain ⟨a,b⟩ := h
  simp only [z,zero_add,pow_zero,one_mul] at a b
  refine ⟨a, b.symm.trans ?_⟩
  have l (i : ℕ) (hi : i ∈ range n) : rank i ∈ range n :=
    mem_range.mpr ((Nat.count_le Nat.Prime).trans_lt (mem_range.mp hi))
  rw [← sum_fiberwise_of_maps_to l (fun i => B^rank i)]
  unfold pack
  refine sum_congr rfl (fun t _ => ?_)
  calc
    _ = ∑ _i ∈ (range n).filter (fun i => rank i=t), B^t := by
      exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
    _ = _ := by simp [bins]

lemma Bpos : 0 < B := by decide

lemma pack_bound {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) :
    pack B n f < B^n := by
  unfold pack
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ < B^n + f n*B^n := Nat.add_lt_add_right (ih (fun i hi => h _ (by omega))) _
      _ = B^n * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

lemma separate (b n t : ℕ) (f : ℕ → ℕ) :
    pack b (n+t) f = pack b n f + b^n * pack b t (fun j => f (n+j)) := by
  unfold pack
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add]; ring

lemma crop_eq (p n : ℕ) :
    p &&& ((1 <<< (w*n))-1) = p % B^n := by
  rw [Nat.shiftLeft_eq, one_mul,Nat.and_two_pow_sub_one_eq_mod,base_eq,← pow_mul]

lemma from_pack {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B)
    (a c : ℕ) (hcn : a+c ≤ n) :
    portion a c (pack B n f) = pack B c (fun j => f (a+j)) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hcn
  subst n
  unfold portion
  rw [crop_eq,Nat.shiftRight_eq_div_pow, pow_mul,← base_eq,
    Nat.add_assoc,separate,Nat.add_mul_div_left _ _ (pow_pos Bpos a)]
  rw [Nat.div_eq_of_lt (pack_bound (fun i hi => h i (by omega))), zero_add,
    separate,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (pack_bound (fun i hi => h (a+i) (by omega)))

def digit (x i : ℕ) := (x >>> (w*i))%B

lemma digit_pack {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B)
    {i : ℕ} (hi : i < n) : digit (pack B n f) i = f i := by
  have a := from_pack h i 1 hi
  rw [portion,crop_eq,pow_one] at a
  simpa [digit,pack] using a

lemma agree {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack B n f = pack B n g :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

def cap : ℕ := 20971520
lemma capB : cap < B := by decide

def Input (g : ℕ) : Prop := ∀ n ≤ 1311024,
    g &&& ((1 <<< (w*n))-1) = pack B n gap ∧ ∀ i < n, gap i ≤ cap

lemma by_count {v : ℕ × ℕ} (h : Lists 0 cap v) (hv : 1311025 ≤ v.1) :
    Input (v.2 >>> w) := by
  obtain ⟨a,b⟩ := counted _ _ h
  intro n hn
  have f (i : ℕ) : bins cap i ≤ cap :=
    (card_filter_le _ _).trans_eq (card_range _)
  have z (i : ℕ) (hi : i < n) : bins cap (1+i) = gap i := by
    rw [Nat.add_comm]
    exact bins_gap (by omega)
  refine ⟨?_,fun i hi => (z i hi).symm.trans_le (f _)⟩
  have eq := from_pack (n:=cap) (fun i _ => (f i).trans_lt capB) 1 n
    (by unfold cap;omega)
  rw [portion, Nat.mul_one] at eq
  rw [b,eq]
  exact agree z

lemma base_power (n : ℕ) : B^n = 2^(w*n) := by rw [base_eq,pow_mul]

lemma S_eq : S = 2^80 := by decide
lemma Spos : 0 < S := by decide

lemma bit_digit (x i r : ℕ) :
    (digit x i).testBit r = (decide (r < w) && x.testBit (w*i+r)) := by
  rw [digit,base_eq,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem same {n x y : ℕ} (hx : x < B^n) (hy : y < B^n)
    (e : ∀ i < n, digit x i = digit y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < w*n
  · have wp : 0 < w := by decide
    have j : k/w < n := (Nat.div_lt_iff_lt_mul wp).mpr (by rw [mul_comm];exact h)
    have a := congrArg (fun t : ℕ => t.testBit (k%w)) (e _ j)
    simpa only [bit_digit,decide_eq_true (Nat.mod_lt k wp),Bool.true_and,Nat.div_add_mod] using a
  · have z : B^n ≤ 2^k := by
      rw [base_power]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hx.trans_le z), Nat.testBit_eq_false_of_lt (hy.trans_le z)]

lemma and_digit (p q i : ℕ) :
    digit (p &&& q) i = digit p i &&& digit q i := by
  apply Nat.eq_of_testBit_eq
  intro l
  simp only [bit_digit,Nat.testBit_and]
  cases decide (l<w) <;> simp

lemma shifted (p i : ℕ) :
    digit (p >>> 80) i &&& (S-1) = (digit p i)/S % S := by
  rw [S_eq,Nat.and_two_pow_sub_one_eq_mod,← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      bit_digit,bit_digit]
  by_cases h : l < 80
  · have h₁ : 80+l < w := by unfold w;omega
    have h₂ : l < w := by unfold w;omega
    rw [Nat.testBit_shiftRight]
    simp [h,h₁,h₂,show 80+(w*i+l)= w*i+(80+l) by omega]
  · simp [h]

lemma all_bits (v : ℕ) (h : v < B) : v &&& (B-1) = v := by
  rw [base_eq] at h ⊢
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]

lemma bangs (d n : ℕ) (hd : 0 < d) :
    (((1 <<< (w*(d*n)))-1)/(B^d-1)) = ∑ i ∈ range n, B^(d*i) := by
  rw [show w*(d*n)=w*d*n by ring, base_power]
  rw [show (2:ℕ)^(w*d) = 1 <<< (w*d) by rw [Nat.shiftLeft_eq,one_mul]]
  change stripe (w*d) n = _
  rw [stripe_eq _ _ (Nat.mul_pos (by decide) hd)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [base_power, ← pow_mul, Nat.mul_assoc]

lemma bars (k n : ℕ) : k*stripes n = pack B n (fun _ => k) := by
  have a := bangs 1 n (by decide)
  simp only [one_mul,pow_one] at a
  unfold stripes pack
  rw [a,mul_sum]

def selectEven (i : ℕ) := if i%2=0 then B-1 else 0

lemma mask_eq (n : ℕ) :
    (B-1)*(((1 <<< (w*(2*n)))-1)/(B^2-1)) =
    pack B (2*n) selectEven := by
  rw [bangs 2 n (by decide),mul_sum]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ]
    unfold pack
    rw [show 2*n+2 = (2*n+1)+1 by rfl, sum_range_succ, sum_range_succ]
    have h : selectEven (2*n) = B-1 := if_pos (by omega)
    have t : selectEven (2*n+1) = 0 := if_neg (by omega)
    rw [h,t,zero_mul,add_zero]

def mode (f : ℕ → ℕ) (i : ℕ) := if i%2=0 then f i else 0

lemma split_even {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n+1, f i < B) :
    evenDigits n (pack B (n+1) f) = pack B (n+1) (mode f) := by
  have h₁ (i : ℕ) (_hi : i < 2*(n/2+1)) : selectEven i < B := by
    unfold selectEven;split <;> have := Bpos <;> omega
  have h₂ (i : ℕ) (hi : i<n+1) : mode f i < B := by
    unfold mode;split
    · exact h _ hi
    · exact Bpos
  rw [evenDigits,mask_eq]
  refine same (Nat.lt_of_le_of_lt Nat.and_le_left (pack_bound h)) (pack_bound h₂) ?_
  intro i hi
  rw [and_digit,digit_pack h hi,digit_pack h₁ (by omega),digit_pack h₂ hi]
  unfold selectEven mode
  split
  · exact all_bits _ (h i hi)
  · simp

def cv (m n : ℕ) (f g : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ range (m+1), if i ≤ k ∧ k-i ≤ n then f i * g (k-i) else 0

lemma one_column (b m n : ℕ) (f g : ℕ → ℕ) (i : ℕ) (hi : i ≤ m) :
    f i * b^i * pack b (n+1) g =
      ∑ k ∈ range (m+n+1), (if i ≤ k ∧ k-i ≤ n then f i * g (k-i) else 0)* b^k := by
  unfold pack
  rw [mul_sum]
  simp only [ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun j _ => i+j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    rw [mem_filter,mem_range]
    omega
  · intro a _ c _ e
    exact Nat.add_left_cancel e
  · intro j hj
    rw [mem_filter,mem_range] at hj
    exact ⟨j-i,mem_range.mpr (by omega),by omega⟩
  · intro j _
    rw [Nat.add_sub_cancel_left,pow_add]
    ring

lemma product (b m n : ℕ) (f g : ℕ → ℕ) :
    pack b (m+1) f * pack b (n+1) g = pack b (m+n+1) (cv m n f g) := by
  unfold pack cv
  rw [sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm (s:=range (m+n+1))]
  exact sum_congr rfl (fun i hi => one_column b m n f g i (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma cv_limit {m n a b : ℕ} {f g : ℕ → ℕ}
    (hf : (∑ i ∈ range (m+1), f i) ≤ a)
    (hg : ∀ i < n+1, g i ≤ b) (k : ℕ) : cv m n f g k ≤ a*b := by
  refine le_trans ?_ (Nat.mul_le_mul_right b hf)
  rw [sum_mul]
  refine sum_le_sum (fun i _ => ?_)
  split
  · rename_i h
    exact Nat.mul_le_mul_left _ (hg _ (Nat.lt_succ_of_le h.2))
  · exact Nat.zero_le _

lemma cv_window {m n k : ℕ} (f g : ℕ → ℕ) (hm : m ≤ k) (hn : k ≤ n) :
    cv m n f g k = ∑ i ∈ range (m+1), f i * g (k-i) := by
  refine sum_congr rfl (fun i hi => if_pos ?_)
  rw [mem_range] at hi
  omega

def Under (m : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < m+1, 2^m*f i ≤ S*m.choose i

theorem Under.total {m : ℕ} {f : ℕ → ℕ} (hf : Under m f) :
    (∑ i ∈ range (m+1), f i) ≤ S := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  rw [mul_sum, Nat.mul_comm _ S]
  conv => rhs; rw [← Nat.sum_range_choose m, mul_sum]
  exact sum_le_sum (fun i hi => hf i (mem_range.mp hi))

lemma Under.small {m : ℕ} {f : ℕ → ℕ} (hf : Under m f) (i : ℕ) (hi : i < m+1) :
    f i ≤ S := (Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans hf.total

lemma Under.fits {m : ℕ} {f : ℕ → ℕ} (hf : Under m f) (i : ℕ) (hi : i < m+1) :
    f i < B := (hf.small i hi).trans_lt (by decide : S < B)

lemma Under.cv {m : ℕ} {f : ℕ → ℕ} (hf : Under m f) (k : ℕ) :
    Rapid.cv m m f f k ≤ S*S := cv_limit hf.total hf.small _

lemma Under.square {m : ℕ} {f : ℕ → ℕ} (hf : Under m f) (k : ℕ) :
    2^(m+m)*Rapid.cv m m f f k ≤ S*S*(m+m).choose k := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i*m.choose j),
    Rapid.cv,← sum_filter,mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=(range (m+1)).filter (fun i => i ≤ k ∧ k-i ≤ m))
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2.1))
    (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum (fun i hi => ?_)
  obtain ⟨hi,_,hb⟩ := mem_filter.mp hi
  have t := Nat.mul_le_mul (hf i (mem_range.mp hi)) (hf (k-i) (Nat.lt_succ_of_le hb))
  rw [pow_add, mul_mul_mul_comm (2^m), mul_mul_mul_comm S]
  exact t

lemma Under.round {m : ℕ} {f : ℕ → ℕ} (hf : Under m f) :
    Under (m+m) (fun k => Rapid.cv m m f f k / S) := by
  intro k _
  apply Nat.le_of_mul_le_mul_left _ Spos
  rw [mul_left_comm S,← mul_assoc]
  calc
    _ ≤ 2^(m+m)*Rapid.cv m m f f k := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ _ := by rw [← mul_assoc S];exact hf.square _

lemma twice_exact {m : ℕ} {f : ℕ → ℕ} (h : Under m f) :
    twice m (pack B (m+1) f) =
      pack B (m+m+1) (fun k => cv m m f f k / S % S) := by
  have h₀ (i : ℕ) (_ : i < m+m+1) : S-1 < B := by decide
  have h₁ (i : ℕ) (_ : i < m+m+1) : cv m m f f i < B :=
    (h.cv _).trans_lt (by decide : S*S < B)
  have z (i : ℕ) (_ : i < m+m+1) : cv m m f f i / S % S < B :=
    (Nat.mod_lt _ Spos).trans (by decide : S < B)
  rw [twice, product, bars]
  refine same (Nat.lt_of_le_of_lt Nat.and_le_right (pack_bound h₀)) (pack_bound z) ?_
  intro i hi
  rw [and_digit, digit_pack h₀ hi, shifted, digit_pack h₁ hi, digit_pack z hi]

def Shape (m v : ℕ) : Prop := ∃ f, Under m f ∧ v = pack B (m+1) f

lemma start_shape (a : ℕ) (ha : a ≤ 80) : Shape a (start a) := by
  refine ⟨fun i => 2^(80-a)*a.choose i,?_,?_⟩
  · intro i _
    rw [← mul_assoc, ← pow_add,Nat.add_sub_of_le ha,← S_eq]
  · rw [start,Nat.shiftLeft_eq,Nat.add_comm 1 B, add_pow, sum_mul]
    unfold pack
    refine sum_congr rfl (fun i _ => ?_)
    simp only [one_pow,mul_one,Nat.cast_id]
    ring

lemma Shape.grow {m v : ℕ} (h : Shape m v) : Shape (m+m) (twice m v) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨_,?_,twice_exact hf⟩
  intro i hi
  exact (Nat.mul_le_mul_left _ (Nat.mod_le _ S)).trans (hf.round i hi)

theorem weights {a : ℕ} (ha : a ≤ 80) (s : ℕ) : Shape (a*2^s) (weight a s) := by
  induction s with
  | zero =>
    rw [pow_zero,mul_one]
    exact start_shape a ha
  | succ s ih =>
    rw [pow_succ,← mul_assoc,Nat.mul_two]
    exact ih.grow

lemma Under.residue {m : ℕ} {f : ℕ → ℕ} (h : Under m f) :
    pack B (m+1) f % (B-1) = ∑ i ∈ range (m+1), f i := by
  have h₀ : pack B (m+1) f ≡ ∑ i ∈ range (m+1), f i [MOD B-1] := by
    have a : B ≡ 1 [MOD B-1] := Nat.modEq_sub Bpos
    refine Nat.ModEq.sum (fun i _ => ?_)
    simpa using (a.pow i).mul_left (f i)
  unfold Nat.ModEq at h₀
  exact h₀.trans (Nat.mod_eq_of_lt (h.total.trans_lt (by decide : S < B-1)))

lemma T_lt (b : ℕ) : T b < H :=
  (Nat.div_le_self _ _).trans_lt (by decide : 158*S < H)

lemma packed_sub {n t : ℕ} {f g : ℕ → ℕ} (hg : ∀ i < n, g i < H) :
    (H+t)*stripes n + pack B n f - pack B n g =
    pack B n (fun i => H+t+f i-g i) := by
  rw [bars]
  have z : pack B n (fun i => H+t+f i-g i) + pack B n g =
      pack B n (fun _ => H+t) + pack B n f := by
    unfold pack
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    rw [← add_mul,← add_mul,Nat.sub_add_cancel (by have := hg i (mem_range.mp hi);omega)]
  rw [←z,Nat.add_sub_cancel]

theorem test_ok {n t : ℕ} {f g : ℕ → ℕ}
    (ht : t < H) (hf : ∀ i < n, f i < H) (hg : ∀ i < n, g i < H)
    (check : test n (pack B n f) (pack B n g) t = true) (i : ℕ) (hi : i < n) :
    g i ≤ f i+t := by
  dsimp only [test] at check
  rw [decide_eq_true_eq, packed_sub hg,bars] at check
  have hH : H < B := by decide
  have size (j : ℕ) (hj : j < n) : H+t+f j-g j < B := by
    have : 3*H < B := by decide
    have := hf j hj
    omega
  have h := congrArg (fun q => digit q i) check
  rw [and_digit,digit_pack size hi,
    digit_pack (f:=fun _ => H) (fun _ _ => hH) hi] at h
  have a := (le_of_eq h.symm).trans Nat.and_le_left
  have := hg i hi
  omega

theorem two_sided {n t : ℕ} {f g : ℕ → ℕ}
    (ht : t < H) (hf : ∀ i < n, f i < H) (hg : ∀ i < n, g i < H)
    (c : test n (pack B n f) (pack B n g) t = true)
    (d : test n (pack B n g) (pack B n f) t = true)
    (i : ℕ) (hi : i < n) : |(f i:ℤ)-g i| ≤ (t:ℤ) := by
  have := test_ok ht hf hg c i hi
  have := test_ok ht hg hf d i hi
  rw [abs_le]
  omega

noncomputable def amp (j : ℕ) := gap j + 2*gap (j+1) + gap (j+2)
noncomputable def ridge (b : ℕ) := cv 2 (b+1) (Nat.choose 2) gap

lemma amp_cap {g b : ℕ} (hg : Input g) (hb : b ≤ 1311022)
    (j : ℕ) (hj : j < b) : amp j ≤ 4*cap := by
  have L := (hg (b+2) (by omega)).2
  have := L j (by omega)
  have := L (j+1) (by omega)
  have := L (j+2) (by omega)
  unfold amp
  omega

lemma merged {g b : ℕ} (hg : Input g) (hb : b ≤ 1311022) :
    (g &&& ((1 <<< (w*(b+2)))-1)) * (1+B)^2 =
      pack B (2+(b+1)+1) (ridge b) := by
  have e : (1+B)^2 = pack B (2+1) (Nat.choose 2) := by
    rw [add_comm,add_pow]
    simp [pack,mul_comm]
  rw [(hg (b+2) (by omega)).1,e,mul_comm]
  exact product B 2 (b+1) (Nat.choose 2) gap

lemma ridge_bound {g b : ℕ} (hg : Input g) (hb : b ≤ 1311022)
    (i : ℕ) : ridge b i ≤ 4*cap := by
  have y : (∑ j ∈ range (2+1), (2:ℕ).choose j) ≤ 4 := (Nat.sum_range_choose 2).le
  exact cv_limit y (hg (b+2) (by omega)).2 _

lemma ridge_eq {b i : ℕ} (hi : i < b) :
    ridge b (i+2) = amp i := by
  rw [ridge,cv_window _ _ (by omega) (by omega)]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  simp only [Nat.choose_zero_right,Nat.choose_one_right,Nat.choose_self,Nat.sub_zero,
    Nat.add_sub_cancel,zero_add,one_mul,show i+2-1=i+1 by omega]
  unfold amp
  ring

noncomputable def reading (m : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ range (m+1), f i * amp (j+(m-i))

lemma reading_eq {b m j : ℕ} (hj : j < b-m) (f : ℕ → ℕ) :
    cv m (2+(b+1)) f (ridge b) (m+2+j) = reading m f j := by
  rw [cv_window _ _ (by omega) (by omega)]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  rw [show m+2+j-i=j+(m-i)+2 by omega,ridge_eq (by omega)]

theorem slice_conv {g b m : ℕ} (hg : Input g) (hb : b ≤ 1311022) (hm : m < b)
    {f : ℕ → ℕ} (hf : Under m f) :
    portion (m+2) (b-m)
      (pack B (m+1) f * pack B (2+(b+1)+1) (ridge b)) =
      pack B (b-m) (reading m f) ∧
      ∀ i < b-m, reading m f i < H := by
  have e (j : ℕ) : cv m (2+(b+1)) f (ridge b) j < H :=
    (cv_limit hf.total (fun i _ => ridge_bound hg hb i) j).trans_lt
      (by decide : S*(4*cap) < H)
  constructor
  · rw [product,from_pack (fun i _ => (e i).trans (by decide : H < B)) _ _ (by omega)]
    exact agree (fun i hi => reading_eq hi f)
  · intro i hi
    rw [← reading_eq hi f]
    exact e _

def other (f : ℕ → ℕ) (i : ℕ) := f i - mode f i

lemma mode_le (f : ℕ → ℕ) (i : ℕ) : mode f i ≤ f i := by unfold mode;split <;> simp

lemma mode_rest (m : ℕ) (f : ℕ → ℕ) :
    pack B (m+1) f - pack B (m+1) (mode f) = pack B (m+1) (other f) := by
  have e : pack B (m+1) (other f) + pack B (m+1) (mode f) = pack B (m+1) f := by
    unfold pack
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [← add_mul,other,Nat.sub_add_cancel (mode_le _ _)])
  exact Nat.sub_eq_of_eq_add e.symm

theorem scan_ok {g b a s : ℕ} (hg : Input g) (hb : b ≤ 1311022)
    (ha : a ≤ 80) (hm : a*2^s < b) (c : scan g a s b = true) :
    ∃ f, Under (a*2^s) f ∧ S ≤ (∑ i ∈ range (a*2^s+1), f i) + 2^30 ∧
      ∀ j < b-a*2^s, |(reading (a*2^s) (mode f) j:ℤ)-reading (a*2^s) (other f) j| ≤ T b := by
  obtain ⟨f,hf,hh⟩ := weights ha s
  have p : Under (a*2^s) (mode f) :=
    fun i hi => (Nat.mul_le_mul_left _ (mode_le _ _)).trans (hf _ hi)
  have q : Under (a*2^s) (other f) :=
    fun i hi => (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hf _ hi)
  obtain ⟨eh,es⟩ := slice_conv hg hb hm p
  obtain ⟨oh,os⟩ := slice_conv hg hb hm q
  dsimp only [scan] at c
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,hh,hf.residue,split_even hf.fits,
    mode_rest,merged hg hb,eh,oh] at c
  exact ⟨f,hf,c.1.1,two_sided (T_lt _) es os c.1.2 c.2⟩

noncomputable def zig (m : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℤ :=
  ∑ i ∈ range (m+1), (f i:ℤ) * ((-1:ℤ)^i * amp (j+(m-i)))

lemma sign_split (i : ℕ) : (-1:ℤ)^i = if i%2=0 then 1 else -1 := by
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
    rw [pow_mul]
    norm_num
  · rename_i h
    have v : i = 2*(i/2)+1 := by omega
    conv => lhs;rw [v,pow_succ,pow_mul]
    norm_num

lemma zig_split (m j : ℕ) (f : ℕ → ℕ) :
    zig m f j = (reading m (mode f) j:ℤ)-reading m (other f) j := by
  unfold zig reading other mode
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sign_split];split <;> simp

lemma reserve (b : ℕ) (hb : b ≤ 1311022) :
    (b:ℤ)*((T b:ℤ)+2^30*(4*(cap:ℤ))) ≤ 16*S := by
  have e : (10*b)*T b ≤ 158*S := Nat.mul_div_le _ _
  have a : (10*(b:ℤ))*T b ≤ 158*S := by exact_mod_cast e
  have h : (b:ℤ) ≤ 1311022 := by exact_mod_cast hb
  have hs : (S:ℤ)=1208925819614629174706176 := by decide
  unfold cap
  push_cast
  linarith only [a,h,hs]

def Remain (m : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℤ :=
  (S:ℤ) * m.choose i - 2^m*f i

lemma Under.cost {m : ℕ} {f : ℕ → ℕ} (hf : Under m f) {i : ℕ} (hi : i < m+1) :
    0 ≤ Remain m f i := sub_nonneg.mpr (by exact_mod_cast hf i hi)

lemma total_cost {m : ℕ} {f : ℕ → ℕ} (h : S ≤ (∑ i ∈ range (m+1), f i)+2^30) :
    (∑ i ∈ range (m+1), Remain m f i) ≤ 2^m*2^30 := by
  unfold Remain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  have a : (S:ℤ) ≤ (∑ i ∈ range (m+1), (f i:ℤ))+2^30 := by exact_mod_cast h
  have b : (∑ i ∈ range (m+1), (m.choose i:ℤ)) = 2^m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [b]
  linarith only [mul_le_mul_of_nonneg_left a (show (0:ℤ) ≤ 2^m by positivity)]

theorem approx {m j b : ℕ} {f : ℕ → ℕ}
    (hf : Under m f) (h : S ≤ (∑ i ∈ range (m+1), f i)+2^30)
    (ha : ∀ i < b, amp i ≤ 4*cap) (hj : j < b-m) :
    |(S:ℤ) * zig m (Nat.choose m) j - 2^m * zig m f j| ≤ 2^m * 2^30 * (4*(cap:ℤ)) := by
  unfold zig
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (total_cost h)
    (show (0:ℤ) ≤ 4*cap by positivity))
  rw [sum_mul]
  refine sum_le_sum (fun i hi => ?_)
  rw [← mul_assoc,← mul_assoc ((2:ℤ)^m),← sub_mul,abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow,one_mul,Nat.abs_cast]
  have e := hf.cost (mem_range.mp hi)
  unfold Remain at e ⊢
  rw [abs_of_nonneg e]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha (j+(m-i)) (by omega)) e

lemma unscale {b m : ℕ} {x y : ℤ} (hb : b ≤ 1311022) (hy : |y| ≤ T b)
    (h : |(S:ℤ)*x-2^m*y| ≤ 2^m*2^30*(4*(cap:ℤ))) :
    (b:ℤ)*|x| ≤ 16*2^m := by
  have t : S*|x| ≤ 2^m*((T b:ℤ) + 2^30*(4*(cap:ℤ))) := by
    have q := abs_sub_abs_le_abs_sub ((S:ℤ)*x) ((2:ℤ)^m*y)
    rw [abs_mul,abs_mul, Nat.abs_cast,abs_pow,abs_of_pos (by decide : (0:ℤ)<2)] at q
    linarith only [q,h,mul_le_mul_of_nonneg_left hy (show (0:ℤ) ≤ 2^m by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < S by exact_mod_cast Spos)
  linarith only [mul_le_mul_of_nonneg_left t (Int.natCast_nonneg b),
    mul_le_mul_of_nonneg_left (reserve b hb) (show (0:ℤ) ≤ 2^m by positivity)]

theorem rectangle {g b a s : ℕ} (hg : Input g) (hb : b ≤ 1311022)
    (ha : a ≤ 80) (hm : a*2^s < b) (c : scan g a s b = true) :
    ∀ j < b-a*2^s, (b:ℤ) * |zig (a*2^s) (Nat.choose (a*2^s)) j| ≤ 16*2^(a*2^s) := by
  obtain ⟨f,hf,h,u⟩ := scan_ok hg hb ha hm c
  intro j hj
  exact unscale hb (by rw [zig_split];exact u j hj) (approx hf h (amp_cap hg hb) hj)

def dif (f : ℕ → ℤ) (m j : ℕ) :=
  ∑ i ∈ range (m+1), (-1:ℤ)^i * m.choose i * f (j+(m-i))

theorem dif_step (f : ℕ → ℤ) (m j : ℕ) :
    dif f (m+1) j = dif f m (j+1) - dif f m j := by
  let r (i : ℕ) := (-1:ℤ)^(i+1) * m.choose (i+1) * f (j+(m-i))
  have h : dif f m (j+1) = (∑ i ∈ range (m+1), r i) + f (j+(m+1)) := by
    unfold dif
    rw [sum_range_succ',sum_range_succ r]
    simp only [show r m=0 by simp [r], add_zero,Nat.sub_zero,Nat.choose_zero_right,
      pow_zero,Nat.cast_one,one_mul,show j+1+m=j+(m+1) by omega]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    rw [mem_range] at hi
    unfold r
    rw [show j+1+(m-(i+1))=j+(m-i) by omega]
  rw [h, add_sub_right_comm]
  unfold dif
  rw [sum_range_succ',← sum_sub_distrib]
  simp only [Nat.sub_zero,Nat.choose_zero_right,pow_zero,Nat.cast_one,one_mul]
  congr 1
  refine sum_congr rfl (fun i hi => ?_)
  unfold r
  rw [Nat.choose_succ_succ, Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ]
  ring

lemma zig_dif (m j : ℕ) : zig m (Nat.choose m) j = dif (fun k => (amp k:ℤ)) m j := by
  unfold zig dif
  refine sum_congr rfl (fun i _ => ?_)
  ring

lemma dif_inc (f : ℕ → ℤ) (m j : ℕ) :
    dif f (m+1) j = dif (fun i => f (i+1)-f i) m j := by
  rw [dif_step]
  unfold dif
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sub,show j+1+(m-i)=j+(m-i)+1 by omega]

open OMA.S_mo_207565
lemma dif_d (n : ℕ) : d n = dif (fun i => (p i:ℤ)) n 0 := by
  simp [d,dif,p]

lemma d_gap (k : ℕ) : d (k+1) = dif (fun i => (gap i:ℤ)) k 0 := by
  rw [dif_d, dif_inc]
  simp only [gap, Nat.cast_sub (p_le _)]

theorem actual (k : ℕ) :
    4*d (k+1)+4*d (k+2)+d (k+3) = zig k (Nat.choose k) 0 := by
  rw [zig_dif,d_gap k,d_gap (k+1),d_gap (k+2),dif_step _ (k+1),
    dif_step _ k 1, dif_step _ k 0]
  unfold dif
  simp only [mul_sub,mul_sum,← sum_add_distrib,← sum_sub_distrib,zero_add]
  refine sum_congr rfl (fun i _ => ?_)
  unfold amp
  rw [Nat.add_comm 1 (k-i), Nat.add_comm 2 (k-i)]
  push_cast
  ring

def Window (m b : ℕ) : Prop :=
  ∀ j < b-m, (b:ℤ) * |zig m (Nat.choose m) j| ≤ 16*2^m

theorem Window.next {m b : ℕ} (h : Window m b) : Window (m+1) b := by
  intro j hj
  have u := h (j+1) (by omega)
  have v := h j (by omega)
  rw [zig_dif] at u v
  rw [zig_dif,dif_step,pow_succ]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Int.natCast_nonneg b)).trans ?_
  linarith only [u,v]

def Paid (k : ℕ) : Prop :=
  ((k:ℤ)+1)*|4*d (k+1)+4*d (k+2)+d (k+3)| ≤ 4*2^(k+2)

theorem Window.covers {m k b : ℕ} (w : Window m b) (lo : m ≤ k) (hi : k < b) :
    Paid k := by
  have a : Window k b := by
    clear hi
    induction k,lo using Nat.le_induction with
    | base => exact w
    | succ k hk ih => exact ih.next
  unfold Paid
  rw [actual,pow_add]
  have t : (k:ℤ)+1 ≤ b := by omega
  apply (mul_le_mul_of_nonneg_right t (abs_nonneg _)).trans
  simpa only [show (4:ℤ)*(2^k*2^2) = 16*2^k by ring] using a 0 (by omega)

theorem interval {g b a s : ℕ} (hg : Input g) (hb : b ≤ 1311022)
    (ha : a ≤ 80) (hm : a*2^s < b) (c : scan g a s b = true) (k : ℕ)
    (hl : a*2^s ≤ k) (hu : k < b) : Paid k :=
  Window.covers (rectangle hg hb ha hm c) hl hu

theorem bridge (g : ℕ) (h : Input g)
    (r0 : scan g 50 1 188 = true)
    (r1 : scan g 47 2 352 = true)
    (r2 : scan g 44 3 592 = true)
    (r3 : scan g 74 3 1072 = true)
    (r4 : scan g 67 4 1568 = true)
    (r5 : scan g 49 5 2496 = true)
    (r6 : scan g 78 5 4288 = true)
    (r7 : scan g 67 6 8192 = true)
    (r8 : scan g 64 7 16384 = true)
    (r9 : scan g 64 8 32768 = true)
    (r10 : scan g 64 9 65536 = true)
    (r11 : scan g 64 10 131072 = true)
    (r12 : scan g 64 11 262144 = true)
    (r13 : scan g 64 12 524288 = true)
    (r14 : scan g 64 13 1311022 = true) (k : ℕ) (hk : 100 < k) (ht : k ≤ 1311021) : Paid k := by
  rcases lt_or_ge k 188 with u|h0
  · exact interval h (by decide) (by decide) (by decide) r0 k (by omega) u
  rcases lt_or_ge k 352 with u|h1
  · exact interval h (by decide) (by decide) (by decide) r1 k (by omega) u
  rcases lt_or_ge k 592 with u|h2
  · exact interval h (by decide) (by decide) (by decide) r2 k (by omega) u
  rcases lt_or_ge k 1072 with u|h3
  · exact interval h (by decide) (by decide) (by decide) r3 k (by omega) u
  rcases lt_or_ge k 1568 with u|h4
  · exact interval h (by decide) (by decide) (by decide) r4 k (by omega) u
  rcases lt_or_ge k 2496 with u|h5
  · exact interval h (by decide) (by decide) (by decide) r5 k (by omega) u
  rcases lt_or_ge k 4288 with u|h6
  · exact interval h (by decide) (by decide) (by decide) r6 k (by omega) u
  rcases lt_or_ge k 8192 with u|h7
  · exact interval h (by decide) (by decide) (by decide) r7 k (by omega) u
  rcases lt_or_ge k 16384 with u|h8
  · exact interval h (by decide) (by decide) (by decide) r8 k (by omega) u
  rcases lt_or_ge k 32768 with u|h9
  · exact interval h (by decide) (by decide) (by decide) r9 k (by omega) u
  rcases lt_or_ge k 65536 with u|h10
  · exact interval h (by decide) (by decide) (by decide) r10 k (by omega) u
  rcases lt_or_ge k 131072 with u|h11
  · exact interval h (by decide) (by decide) (by decide) r11 k (by omega) u
  rcases lt_or_ge k 262144 with u|h12
  · exact interval h (by decide) (by decide) (by decide) r12 k (by omega) u
  rcases lt_or_ge k 524288 with u|h13
  · exact interval h (by decide) (by decide) (by decide) r13 k (by omega) u
  exact interval h (by decide) (by decide) (by decide) r14 k (by omega) (by omega)

theorem layers : Lists 0 cap (fuse (fuse (fuse (fuse (sectionAt 0) (sectionAt 1)) (fuse (sectionAt 2) (fuse (sectionAt 3) (sectionAt 4)))) (fuse (fuse (sectionAt 5) (sectionAt 6)) (fuse (sectionAt 7) (fuse (sectionAt 8) (sectionAt 9))))) (fuse (fuse (fuse (sectionAt 10) (sectionAt 11)) (fuse (sectionAt 12) (fuse (sectionAt 13) (sectionAt 14)))) (fuse (fuse (sectionAt 15) (sectionAt 16)) (fuse (sectionAt 17) (fuse (sectionAt 18) (sectionAt 19)))))) := by
  have a0 := Lists.join (section_ok 0 (by decide)) (section_ok 1 (by decide))
  have a1 := Lists.join (section_ok 3 (by decide)) (section_ok 4 (by decide))
  have a2 := Lists.join (section_ok 2 (by decide)) a1
  have a3 := Lists.join a0 a2
  have a4 := Lists.join (section_ok 5 (by decide)) (section_ok 6 (by decide))
  have a5 := Lists.join (section_ok 8 (by decide)) (section_ok 9 (by decide))
  have a6 := Lists.join (section_ok 7 (by decide)) a5
  have a7 := Lists.join a4 a6
  have a8 := Lists.join a3 a7
  have a9 := Lists.join (section_ok 10 (by decide)) (section_ok 11 (by decide))
  have a10 := Lists.join (section_ok 13 (by decide)) (section_ok 14 (by decide))
  have a11 := Lists.join (section_ok 12 (by decide)) a10
  have a12 := Lists.join a9 a11
  have a13 := Lists.join (section_ok 15 (by decide)) (section_ok 16 (by decide))
  have a14 := Lists.join (section_ok 18 (by decide)) (section_ok 19 (by decide))
  have a15 := Lists.join (section_ok 17 (by decide)) a14
  have a16 := Lists.join a13 a15
  have a17 := Lists.join a12 a16
  have a18 := Lists.join a8 a17
  exact a18

theorem connect {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : ℕ × ℕ}
    (e0 : sectionAt 0 = v0)
    (e1 : sectionAt 1 = v1)
    (e2 : sectionAt 2 = v2)
    (e3 : sectionAt 3 = v3)
    (e4 : sectionAt 4 = v4)
    (e5 : sectionAt 5 = v5)
    (e6 : sectionAt 6 = v6)
    (e7 : sectionAt 7 = v7)
    (e8 : sectionAt 8 = v8)
    (e9 : sectionAt 9 = v9)
    (e10 : sectionAt 10 = v10)
    (e11 : sectionAt 11 = v11)
    (e12 : sectionAt 12 = v12)
    (e13 : sectionAt 13 = v13)
    (e14 : sectionAt 14 = v14)
    (e15 : sectionAt 15 = v15)
    (e16 : sectionAt 16 = v16)
    (e17 : sectionAt 17 = v17)
    (e18 : sectionAt 18 = v18)
    (e19 : sectionAt 19 = v19) :
    Lists 0 cap (fuse (fuse (fuse (fuse v0 v1) (fuse v2 (fuse v3 v4))) (fuse (fuse v5 v6) (fuse v7 (fuse v8 v9)))) (fuse (fuse (fuse v10 v11) (fuse v12 (fuse v13 v14))) (fuse (fuse v15 v16) (fuse v17 (fuse v18 v19))))) := by
  subst v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
  exact layers

def segment100 : Nat × Nat := eval% (sectionAt 0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok0 : sectionAt 0 = segment100 := by decide +kernel

def segment101 : Nat × Nat := eval% (sectionAt 1)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok1 : sectionAt 1 = segment101 := by decide +kernel

def segment102 : Nat × Nat := eval% (sectionAt 2)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok2 : sectionAt 2 = segment102 := by decide +kernel

def segment103 : Nat × Nat := eval% (sectionAt 3)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok3 : sectionAt 3 = segment103 := by decide +kernel

def segment104 : Nat × Nat := eval% (sectionAt 4)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok4 : sectionAt 4 = segment104 := by decide +kernel

def segment105 : Nat × Nat := eval% (sectionAt 5)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok5 : sectionAt 5 = segment105 := by decide +kernel

def segment106 : Nat × Nat := eval% (sectionAt 6)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok6 : sectionAt 6 = segment106 := by decide +kernel

def segment107 : Nat × Nat := eval% (sectionAt 7)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok7 : sectionAt 7 = segment107 := by decide +kernel

def segment108 : Nat × Nat := eval% (sectionAt 8)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok8 : sectionAt 8 = segment108 := by decide +kernel

def segment109 : Nat × Nat := eval% (sectionAt 9)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok9 : sectionAt 9 = segment109 := by decide +kernel

def segment110 : Nat × Nat := eval% (sectionAt 10)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok10 : sectionAt 10 = segment110 := by decide +kernel

def segment111 : Nat × Nat := eval% (sectionAt 11)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok11 : sectionAt 11 = segment111 := by decide +kernel

def segment112 : Nat × Nat := eval% (sectionAt 12)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok12 : sectionAt 12 = segment112 := by decide +kernel

def segment113 : Nat × Nat := eval% (sectionAt 13)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok13 : sectionAt 13 = segment113 := by decide +kernel

def segment114 : Nat × Nat := eval% (sectionAt 14)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok14 : sectionAt 14 = segment114 := by decide +kernel

def segment115 : Nat × Nat := eval% (sectionAt 15)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok15 : sectionAt 15 = segment115 := by decide +kernel

def segment116 : Nat × Nat := eval% (sectionAt 16)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok16 : sectionAt 16 = segment116 := by decide +kernel

def segment117 : Nat × Nat := eval% (sectionAt 17)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok17 : sectionAt 17 = segment117 := by decide +kernel

def segment118 : Nat × Nat := eval% (sectionAt 18)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok18 : sectionAt 18 = segment118 := by decide +kernel

def segment119 : Nat × Nat := eval% (sectionAt 19)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem ok19 : sectionAt 19 = segment119 := by decide +kernel

def mergedData : Nat × Nat := eval% (fuse (fuse (fuse (fuse segment100 segment101) (fuse segment102 (fuse segment103 segment104))) (fuse (fuse segment105 segment106) (fuse segment107 (fuse segment108 segment109)))) (fuse (fuse (fuse segment110 segment111) (fuse segment112 (fuse segment113 segment114))) (fuse (fuse segment115 segment116) (fuse segment117 (fuse segment118 segment119)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem merged_ok : (fuse (fuse (fuse (fuse segment100 segment101) (fuse segment102 (fuse segment103 segment104))) (fuse (fuse segment105 segment106) (fuse segment107 (fuse segment108 segment109)))) (fuse (fuse (fuse segment110 segment111) (fuse segment112 (fuse segment113 segment114))) (fuse (fuse segment115 segment116) (fuse segment117 (fuse segment118 segment119))))) = mergedData := by decide +kernel

def gapData := mergedData.2 >>> w
set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem carries : 1311025 ≤ mergedData.1 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power0 : scan gapData 50 1 188 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power1 : scan gapData 47 2 352 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power2 : scan gapData 44 3 592 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power3 : scan gapData 74 3 1072 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power4 : scan gapData 67 4 1568 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power5 : scan gapData 49 5 2496 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power6 : scan gapData 78 5 4288 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power7 : scan gapData 67 6 8192 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power8 : scan gapData 64 7 16384 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power9 : scan gapData 64 8 32768 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power10 : scan gapData 64 9 65536 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power11 : scan gapData 64 10 131072 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power12 : scan gapData 64 11 262144 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power13 : scan gapData 64 12 524288 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
theorem power14 : scan gapData 64 13 1311022 = true := by decide +kernel

theorem verified : Input gapData := by
  have a := connect ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9 ok10 ok11 ok12 ok13 ok14 ok15 ok16 ok17 ok18 ok19
  rw [merged_ok] at a
  exact by_count a carries

theorem full_prefix : ∀ k, 100 < k → k ≤ 1311021 → Paid k :=
  bridge gapData verified power0 power1 power2 power3 power4 power5 power6 power7 power8 power9 power10 power11 power12 power13 power14

end Rapid

open OMA.R_mo_207565_R2_H2_R1_H1_R2 (sharpen spend)

theorem OMA.solution : OMA.R_mo_207565_R2_H2_R1_H1_R2.H1 := by
  unfold OMA.R_mo_207565_R2_H2_R1_H1_R2.H1
  intro C k hk ht
  have h₁ := sharpen (k+1) (by omega)
  have h₂ := sharpen (k+2) (by omega)
  have h₃ := sharpen (k+3) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at h₁
  rw [Nat.cast_add,Nat.cast_ofNat] at h₂ h₃
  exact spend k _ _ _ h₁ h₂ h₃ (Rapid.full_prefix k hk ht)
