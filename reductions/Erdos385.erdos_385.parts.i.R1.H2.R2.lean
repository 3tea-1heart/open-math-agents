import OMAReductions.R_Erdos385_erdos_385_parts_i_R1

-- Reduction Erdos385.erdos_385.parts.i.R1.H2.R2
-- Credit: @kumagi
-- Source: https://www.erdosproblems.com/385

/-!
# Reflected prime pairs and the Erdős–Eggleton–Selfridge problem

Write L and R for the waits to the first prime to the left and right
(including the starting point), capped at 2K. The two hypotheses ask for
a second moment of L and R, and a fourth moment of the additional delay
to find two primes symmetric about a given center. They concern independent
ranges of centers and radii and do not refer to n or F.

The unconditional packing inequality charges each separated exception
to K² distinct starts in each moment. The two estimates together would
even give a positive multiple of √n as a uniform lower bound for F(n)-n.
-/

namespace OMA.R_Erdos385_erdos_385_parts_i_R1_H2_R2
open Filter Finset

/- Use centers just above √n and radii just above √(c²-n).
Their products lie below n, with enough room to move the radius
by 3K. The K different centers have widely separated radii. -/

lemma sizes {K : ℕ} (hk : 1 ≤ K) : K ≤ K^2 ∧ K^2 ≤ K^3 := by
  exact ⟨by nlinarith,by nlinarith [Nat.mul_le_mul_left (K^2) hk]⟩

lemma center {n K i : ℕ} (hk : 1 ≤ K) (lo : 10000*K^3 ≤ n.sqrt)
    (hi : n.sqrt ≤ 80000*K^3) (hi' : i < K) :
    let c := n.sqrt+i+1
    let b := (c^2-n).sqrt
    n < c^2 ∧ b ≤ 410*K^2 ∧ 10000*K^3 ≤ c ∧ c ≤ 80001*K^3 := by
  intro c b
  obtain ⟨h1,h2⟩ := sizes hk
  have hl : n < c^2 := by
    have h := Nat.lt_succ_sqrt n
    have : n.sqrt+1 ≤ c := by omega
    exact h.trans_le (by simpa [sq] using Nat.pow_le_pow_left this 2)
  have hu : c^2 ≤ n + 160001*K^4 := by
    apply (Nat.pow_le_pow_left (show c ≤ n.sqrt+K by omega) 2).trans
    nlinarith [Nat.sqrt_le n,Nat.mul_le_mul_right K hi,Nat.mul_le_mul_left K h2]
  have hb : b ≤ 410*K^2 := by
    have := Nat.sqrt_le (c^2-n)
    change b*b ≤ c^2-n at this
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh.le 2
    nlinarith [Nat.sub_add_cancel hl.le]
  exact ⟨hl,hb,by omega,by omega⟩

lemma jump {n K i j : ℕ} (hk : 1 ≤ K) (lo : 10000*K^3 ≤ n.sqrt)
    (hi : n.sqrt ≤ 80000*K^3) (hij : i < j) (hj : j < K) :
    ((n.sqrt+i+1)^2-n).sqrt + 10*K < ((n.sqrt+j+1)^2-n).sqrt := by
  let c := n.sqrt+i+1
  let e := n.sqrt+j+1
  let b := (c^2-n).sqrt
  let f := (e^2-n).sqrt
  obtain ⟨hc,hb,hl,_⟩ := center hk lo hi (hij.trans hj)
  obtain ⟨he,_,_,_⟩ := center hk lo hi hj
  change 10000*K^3 ≤ c at hl
  change b ≤ 410*K^2 at hb
  have hd : c^2+20000*K^3 ≤ e^2 := by
    have hz : c+1 ≤ e := by omega
    nlinarith [Nat.pow_le_pow_left hz 2]
  change b+10*K < f
  by_contra! hh
  obtain ⟨h1,h2⟩ := sizes hk
  have hu : (f+1)^2 ≤ b^2+9141*K^3 := by
    apply (Nat.pow_le_pow_left (show f+1 ≤ b+11*K by omega) 2).trans
    nlinarith [Nat.mul_le_mul_right K hb]
  have hx : b*b ≤ c^2-n := Nat.sqrt_le _
  have hy : e^2-n < (f+1)*(f+1) := Nat.lt_succ_sqrt _
  nlinarith [Nat.sub_add_cancel hc.le,Nat.sub_add_cancel he.le]

lemma interior {n K i j : ℕ} (hk : 1 ≤ K) (lo : 10000*K^3 ≤ n.sqrt)
    (hi : n.sqrt ≤ 80000*K^3) (hi' : i < K) (hj : j < 3*K) :
    let c := n.sqrt+i+1
    let d := (c^2-n).sqrt+1+j
    d < c ∧ (c-d)*(c+d) < n ∧ n + 5*K^3 < (c-d)*(c+d)+(c-d) := by
  intro c d
  let b := (c^2-n).sqrt
  obtain ⟨hc,hb,hl,_⟩ := center hk lo hi hi'
  obtain ⟨h1,h2⟩ := sizes hk
  change n < c^2 at hc
  change b ≤ 410*K^2 at hb
  change 10000*K^3 ≤ c at hl
  have hd : d < c := by omega
  have heq : (c-d)*(c+d)+d^2=c^2 := by
    nlinarith [Nat.sub_add_cancel hd.le,
      congrArg (fun x : ℕ => x*(c+d)) (Nat.sub_add_cancel hd.le)]
  have hp : c^2-n < d^2 := by
    apply lt_of_lt_of_le (Nat.lt_succ_sqrt _)
    rw [sq d]
    exact Nat.mul_self_le_mul_self (show b+1 ≤ d by omega)
  have hu : d^2 ≤ c^2-n+2469*K^3 := by
    have hx : b*b ≤ c^2-n := Nat.sqrt_le _
    apply (Nat.pow_le_pow_left (show d ≤ b+3*K by omega) 2).trans
    nlinarith [Nat.mul_le_mul_right K hb]
  have ht : d ≤ 413*K^2 := by omega
  exact ⟨hd,by omega,by omega⟩


lemma witness {p q n G : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q)
    (h1 : p*q < n) (h2 : n+G < p*q+p) :
    (p.Prime ∧ ¬ p ∣ n ∧ p*p < n ∧ p ≤ (n/p).minFac) ∧ n+G < Erdos385.F n := by
  have hd : n / p = q :=
    Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1.le) (by rw [add_mul,one_mul,mul_comm q]; omega)
  have hnd : ¬p ∣ n := fun h => by
    have := Nat.mul_div_cancel' h
    rw [hd] at this
    omega
  have hs := (Nat.mul_le_mul_left p hle).trans_lt h1
  have hm : (p*q).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
    have h := Nat.minFac_prime (show p*q ≠ 1 by nlinarith [hp.two_le,hq.two_le])
    rcases h.dvd_mul.mp (Nat.minFac_dvd (p*q)) with hd'|hd'
    · exact ((Nat.prime_dvd_prime_iff_eq h hp).mp hd').ge
    · exact hle.trans ((Nat.prime_dvd_prime_iff_eq h hq).mp hd').ge
  refine ⟨⟨hp,hnd,hs,by rwa [hd,hq.minFac_eq]⟩,?_⟩
  have hcomp : (p*q).Composite := ⟨by nlinarith [hp.two_le,hq.two_le],
    Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  have ht : n+G < p*q+(p*q).minFac := by rwa [hm]
  apply lt_of_lt_of_le ht
  apply le_csSup _ (show p*q + (p*q).minFac ∈
    {m+m.minFac | (m < n) (_ : m.Composite)} from ⟨p*q,h1,hcomp,rfl⟩)
  refine ⟨n+n,?_⟩
  rintro _ ⟨m,h,h',rfl⟩
  have := Nat.minFac_le (show 0 < m by have := h'.1; omega)
  omega

lemma separate {K n m i j r s : ℕ} (hk : 1 ≤ K)
    (hn : 10000*K^3 ≤ n.sqrt) (hn' : n.sqrt ≤ 80000*K^3)
    (hm : 10000*K^3 ≤ m.sqrt) (hm' : m.sqrt ≤ 80000*K^3)
    (hi : i < K) (hj : j < K) (hr : r < K) (hs : s < K)
    (hsep : n = m ∨ n.sqrt+1000*K^2 < m.sqrt ∨ m.sqrt+1000*K^2 < n.sqrt) :
    let c := n.sqrt+i+1
    let e := m.sqrt+j+1
    let d := (c^2-n).sqrt+1+r
    let f := (e^2-m).sqrt+1+s
    c-d=e-f ∨ c+d=e+f → n=m ∧ i=j ∧ r=s := by
  intro c e d f
  dsimp only [c,e,d,f]
  obtain ⟨_,hb,_,_⟩ := center hk hn hn' hi
  obtain ⟨_,hg,_,_⟩ := center hk hm hm' hj
  obtain ⟨h1,h2⟩ := sizes hk
  intro heq
  have hnm : n=m := by omega
  subst m
  have hij : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · have := jump hk hn hn' h hj
      omega
    · exact h
    · have := jump hk hn hn' h hi
      omega
  subst j
  exact ⟨rfl,rfl,by omega⟩

/-- Pack the missing windows from separated exceptions without reusing
even one starting position in either of the two marginal sums. -/
theorem grid {K : ℕ} (hk : 1 ≤ K) (S : Finset ℕ)
    (hsize : ∀ n ∈ S, 10000*K^3 ≤ n.sqrt ∧ n.sqrt ≤ 80000*K^3)
    (hsep : ∀ n ∈ S, ∀ m ∈ S, n < m → n.sqrt+1000*K^2 < m.sqrt)
    (hbad : ∀ n ∈ S, ¬ ∃ p : ℕ, p.Prime ∧ ¬p ∣ n ∧ p*p < n ∧ p ≤ (n/p).minFac ∧
        n+5*K^3 < Erdos385.F n) :
    ∃ G : Finset (ℕ × ℕ), G.card = S.card * (K*K) ∧
      G ⊆ range (81000*K^3) ×ˢ range (420*K^2) ∧
      Set.InjOn (fun v : ℕ × ℕ => v.1-v.2) G ∧
      Set.InjOn (fun v : ℕ × ℕ => v.1+v.2) G ∧
      ∀ v ∈ G, v.2 < v.1 ∧ v.1+v.2 < 81000*K^3 ∧
        ∀ t < 2*K, ¬ ((v.1-v.2-t).Prime ∧ (v.1+v.2+t).Prime) := by
  let A := S ×ˢ (range K ×ˢ range K)
  let w : ℕ × ℕ × ℕ → ℕ × ℕ := fun ⟨n,i,r⟩ =>
    let c := n.sqrt+i+1
    (c,(c^2-n).sqrt+1+r)
  have inj : ∀ x ∈ A, ∀ y ∈ A, (w x).1-(w x).2=(w y).1-(w y).2 ∨
      (w x).1+(w x).2=(w y).1+(w y).2 → x=y := by
    rintro ⟨n,i,r⟩ hx ⟨m,j,s⟩ hy he
    simp only [A,mem_product,mem_range] at hx hy
    obtain ⟨hn,hn'⟩ := hsize n hx.1
    obtain ⟨hm,hm'⟩ := hsize m hy.1
    have h := separate hk hn hn' hm hm' hx.2.1 hy.2.1 hx.2.2 hy.2.2 (by
      rcases lt_trichotomy n m with h|h|h
      · exact Or.inr (Or.inl (hsep n hx.1 m hy.1 h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (hsep m hy.1 n hx.1 h))) he
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  have info (v : ℕ × ℕ) (hv : v ∈ A.image w) :
      v.2 < v.1 ∧ v.2 < 420*K^2 ∧ v.1+v.2 < 81000*K^3 ∧
        ∀ t < 2*K, ¬ ((v.1-v.2-t).Prime ∧ (v.1+v.2+t).Prime) := by
    obtain ⟨⟨n,i,r⟩,hx,rfl⟩ := mem_image.mp hv
    simp only [A,mem_product,mem_range] at hx
    obtain ⟨hn,hn'⟩ := hsize n hx.1
    obtain ⟨_,hb,hl,hu⟩ := center hk hn hn' hx.2.1
    obtain ⟨h1,h2⟩ := sizes hk
    have hr := hx.2.2
    dsimp only [w]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro t ht hp
    obtain ⟨hd,hp1,hp2⟩ := interior hk hn hn' hx.2.1 (show r+t < 3*K by omega)
    rw [Nat.sub_sub, add_assoc _ (_+r) t,add_assoc _ r t] at hp
    obtain ⟨⟨h3,h4,h5,h6⟩,h7⟩ := witness hp.1 hp.2 (by omega) hp1 hp2
    exact hbad n hx.1 ⟨_,h3,h4,h5,h6,h7⟩
  refine ⟨A.image w,?_,?_,?_,?_,fun v hv =>
    ⟨(info v hv).1,(info v hv).2.2⟩⟩
  · rw [card_image_of_injOn (show Set.InjOn w A from fun x hx y hy h =>
      inj x hx y hy (Or.inl (by rw [h])))]
    simp [A]
  · intro v hv
    obtain ⟨_,hr,hu,_⟩ := info v hv
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hr⟩
  · intro v hv z hz h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact congrArg w (inj x hx y hy (Or.inl h))
  · intro v hv z hz h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact congrArg w (inj x hx y hy (Or.inr h))

lemma charge (K x y : ℕ) :
    K^4 ≤ K^2*x^2 + K^2*y^2 + (2*K - max x y)^4 := by
  by_cases hx : K ≤ x
  · have := Nat.mul_le_mul_left (K^2) (Nat.pow_le_pow_left hx 2)
    rw [← pow_add,show 2+2=(4:ℕ) by rfl] at this
    omega
  by_cases hy : K ≤ y
  · have := Nat.mul_le_mul_left (K^2) (Nat.pow_le_pow_left hy 2)
    rw [← pow_add,show 2+2=(4:ℕ) by rfl] at this
    omega
  have := Nat.pow_le_pow_left (show K ≤ 2*K-max x y by omega) 4
  omega

lemma project {G : Finset (ℕ × ℕ)} {A : Finset ℕ} {f : ℕ × ℕ → ℕ}
    (h : Set.InjOn f G) (hm : ∀ v ∈ G, f v ∈ A) (w : ℕ → ℕ) :
    ∑ v ∈ G, w (f v) ≤ ∑ a ∈ A, w a := by
  rw [← sum_image h]
  apply sum_le_sum_of_subset
  exact image_subset_iff.mpr hm

/-- A deterministic bound. The first sum measures ordinary prime waits
in the two directions. The second measures how much longer it takes to
see a reflected pair than to see the two primes separately. -/
theorem packing {K : ℕ} (hk : 1 ≤ K) (S : Finset ℕ)
    (hsize : ∀ n ∈ S, 10000*K^3 ≤ n.sqrt ∧ n.sqrt ≤ 80000*K^3)
    (hsep : ∀ n ∈ S, ∀ m ∈ S, n < m → n.sqrt+1000*K^2 < m.sqrt)
    (hbad : ∀ n ∈ S, ¬ ∃ p : ℕ, p.Prime ∧ ¬p ∣ n ∧ p*p < n ∧ p ≤ (n/p).minFac ∧
        n+5*K^3 < Erdos385.F n) :
    let L := fun x : ℕ => ((range (2*K)).filter fun i => ∀ t ≤ i, ¬ (x-t).Prime).card
    let R := fun x : ℕ => ((range (2*K)).filter fun i => ∀ t ≤ i, ¬ (x+t).Prime).card
    let P := fun v : ℕ × ℕ => ((range (2*K)).filter fun i =>
      ∀ t ≤ i, ¬ ((v.1-v.2-t).Prime ∧ (v.1+v.2+t).Prime)).card
    S.card * K^6 ≤
      K^2 * (∑ x ∈ range (81000*K^3), (L x ^ 2 + R x ^ 2)) +
      ∑ v ∈ range (81000*K^3) ×ˢ range (420*K^2),
        (P v - max (L (v.1-v.2)) (R (v.1+v.2)))^4 := by
  intro L R P
  obtain ⟨G,hcard,hsub,hL,hR,hP⟩ := grid hk S hsize hsep hbad
  have hp (v : ℕ × ℕ) (hv : v ∈ G) : P v = 2*K := by
    have h := (hP v hv).2.2
    dsimp only [P]
    rw [filter_true_of_mem,card_range]
    intro i hi
    exact fun t ht => h t (ht.trans_lt (mem_range.mp hi))
  have hl := project hL (A := range (81000*K^3))
    (fun v hv => mem_range.mpr (by have := (hP v hv).2.1; omega)) (fun x => L x ^ 2)
  have hr := project hR (A := range (81000*K^3))
    (fun v hv => mem_range.mpr (hP v hv).2.1) (fun x => R x ^ 2)
  let E : ℕ × ℕ → ℕ := fun v => (P v - max (L (v.1-v.2)) (R (v.1+v.2)))^4
  calc
    S.card * K^6 = ∑ _v ∈ G, K^4 := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,hcard]; ring
    _ ≤ ∑ v ∈ G, (K^2 * (L (v.1-v.2)^2 + R (v.1+v.2)^2) + E v) := by
      refine sum_le_sum fun v hv => ?_
      dsimp only [E]
      rw [hp v hv,mul_add]
      exact charge K _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hl hr))
        (sum_le_sum_of_subset hsub)

/-- A second moment for the left and right waiting times to a prime,
truncated at 2K. Each position is counted once in each direction. -/
def H1 : Prop := ∀ᶠ K : ℕ in atTop,
    let L := fun x : ℕ => ((range (2*K)).filter fun i => ∀ t ≤ i, ¬ (x-t).Prime).card
    let R := fun x : ℕ => ((range (2*K)).filter fun i => ∀ t ≤ i, ¬ (x+t).Prime).card
    2 * (∑ x ∈ range (81000*K^3), (L x ^ 2 + R x ^ 2)) < K^4

/-- Fourth moment of the extra delay to a simultaneous hit. If either
direction is prime-free over the full test interval, its contribution
here is zero. The centers and initial radii vary independently. -/
def H2 : Prop := ∀ᶠ K : ℕ in atTop,
    let L := fun x : ℕ => ((range (2*K)).filter fun i => ∀ t ≤ i, ¬ (x-t).Prime).card
    let R := fun x : ℕ => ((range (2*K)).filter fun i => ∀ t ≤ i, ¬ (x+t).Prime).card
    let P := fun v : ℕ × ℕ => ((range (2*K)).filter fun i =>
      ∀ t ≤ i, ¬ ((v.1-v.2-t).Prime ∧ (v.1+v.2+t).Prime)).card
    2 * (∑ v ∈ range (81000*K^3) ×ˢ range (420*K^2),
        (P v - max (L (v.1-v.2)) (R (v.1+v.2)))^4) < K^6

lemma scale (b n : ℕ) (hb : 1 ≤ b) (hn : 10000*b^3 ≤ n.sqrt) :
    ∃ K : ℕ, b ≤ K ∧ 10000*K^3 ≤ n.sqrt ∧ n.sqrt ≤ 80000*K^3 := by
  let P := fun k : ℕ => 10000*k^3 ≤ n.sqrt
  let K := Nat.findGreatest P n.sqrt
  have hb' : b ≤ n.sqrt := by have := Nat.le_self_pow (by decide : 3 ≠ 0) b; omega
  have hk : b ≤ K := Nat.le_findGreatest (P := P) hb' hn
  have hp : P K := Nat.findGreatest_spec hb' hn
  refine ⟨K,hk,hp,?_⟩
  have hnext : ¬P (K+1) := by
    intro h
    have hle : K+1 ≤ n.sqrt := by
      unfold P at h
      have := Nat.le_self_pow (by decide : 3 ≠ 0) (K+1)
      omega
    exact Nat.findGreatest_is_greatest (show K < K+1 by omega) hle h
  unfold P at hnext
  have h := Nat.pow_le_pow_left (show K+1 ≤ 2*K by omega) 3
  rw [mul_pow] at h
  omega

/-- The moment assumptions would give a uniform margin for all large n,
without any congruence or primality conditions on n. -/
theorem uniform (h1 : H1) (h2 : H2) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ ¬p ∣ n ∧ p*p < n ∧ p ≤ (n/p).minFac ∧
      16000*n+n.sqrt < 16000*Erdos385.F n := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h1.and h2)
  let a := max b 1
  filter_upwards [eventually_ge_atTop ((10000*a^3)*(10000*a^3))] with n hn
  obtain ⟨K,hk,hl,hu⟩ := scale a n (le_max_right _ _) (Nat.le_sqrt.mpr hn)
  have hk' : 1 ≤ K := (le_max_right _ _).trans hk
  obtain ⟨hx,hy⟩ := hb K ((le_max_left _ _).trans hk)
  have good : ∃ p : ℕ, p.Prime ∧ ¬p ∣ n ∧ p*p < n ∧ p ≤ (n/p).minFac ∧
      n+5*K^3 < Erdos385.F n := by
    by_contra h
    have z := packing hk' {n} (by simpa using And.intro hl hu)
      (by simp) (by simpa using h)
    rw [card_singleton,one_mul] at z
    have h' := Nat.mul_lt_mul_of_pos_left hx (by positivity : 0 < K^2)
    rw [← mul_assoc,show K^2*2 = 2*K^2 by ring,mul_assoc,← pow_add,show 2+4=(6:ℕ) by rfl] at h'
    omega
  obtain ⟨p,hp,hnd,hs,hm,hf⟩ := good
  exact ⟨p,hp,hnd,hs,hm,by omega⟩

/-- The same two estimates would imply the divergence in part (ii). -/
theorem divergence (h1 : H1) (h2 : H2) :
    Tendsto (fun n : ℕ => Erdos385.F n - n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [uniform h1 h2,eventually_ge_atTop ((16000*b)*(16000*b))] with n hx hn
  obtain ⟨_,_,_,_,_,hf⟩ := hx
  have := Nat.le_sqrt.mpr hn
  omega

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_parts_i_R1.H2 := by
  intro h1 h2
  filter_upwards [uniform h1 h2] with n hn
  obtain ⟨p,hp,hnd,hs,hm,_⟩ := hn
  exact fun _ _ _ => ⟨p,hp,hnd,hs,hm⟩

end OMA.R_Erdos385_erdos_385_parts_i_R1_H2_R2
