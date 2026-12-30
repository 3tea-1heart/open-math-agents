import OMAReductions.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1

-- Reduction oeis-a209312.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step oeis-a209312.R1.H2.R2.H2.R1.H2.R1.H2
-- Source: https://oeis.org/A209312 (Zhi-Wei Sun)
-- See also Conjecture 3.43(ii), arXiv:1211.1588v29.
-- Credit: @JeremyDevs, statement. @JJYYY-JJY, practical multiplication
-- in the ancestor oeis-a209312.R1.H2.R2. Earlier split by @walterreade.
-- @kumagi, parent #385137 and this reduction.

/-!
We construct sets of centers and shifts such that EVERY combination
works. Both sets have size at least a constant times the square root
of the scale. A congruence rules out the boundary shortcuts throughout.
-/

namespace OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a209312
open OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1 (least_bound practical_iff powers short_multiple
  sigma_lower sigma_scale prac_four prac_six interior)

/-- Any center in this progression avoids both endpoint solutions.
The odd part of n-2 is one modulo 30030, but would need a prime
factor at most sigma(8)+1 = 16. -/
lemma no_boundary {n : ℕ} (hn : 4000 < n) (hm : n%240240=10) :
    ¬ Practical (n-2) := by
  intro h
  let b := (n-2)/8
  have hb : 1 < b ∧ n-2=8*b ∧ b%30030=1 := by unfold b; omega
  have hx := least_bound h hb.2.1 hb.1
  rw [show (∑ d ∈ (8:ℕ).divisors,d)=15 by decide +kernel] at hx
  have hp := Nat.minFac_prime (by omega : b≠1)
  have hsmall : ∀ r : Fin 17, r.val.Prime → r.val ∣ 30030 := by decide +kernel
  have hd : b.minFac ∣ 30030 := hsmall ⟨b.minFac,by omega⟩ hp
  have he : b ≡ 1 [MOD 30030] := hb.2.2
  exact hp.not_dvd_one ((he.dvd_iff hd).mp (Nat.minFac_dvd b))

lemma square_multiple {m x : ℕ} (hm : Practical m) (hx : 0 < x)
    (hd : m ∣ x) (hu : x ≤ m^2) : Practical x := by
  apply short_multiple hm hd hx
  have := sigma_lower hm.1
  nlinarith

/-- A common odd divisor Q allows many choices for the shift.
The two neighbors are divisible by 4Q, the shift by 6Q. -/
theorem shared_scale {Q n t : ℕ} (hq : 0 < Q) (ho : Q%2=1)
    (ha : Practical (4*Q)) (hb : Practical (6*Q))
    (hn : n%4=2) (hd : Q ∣ n) (ht : t%2=1) (hl : 6*Q*t < n)
    (hu : n+6*Q*t ≤ 16*Q^2) :
    Practical (6*Q*t) ∧ Even (6*Q*t) ∧ 6*Q*t < n ∧
      Practical (n-6*Q*t) ∧ Practical (n+6*Q*t) := by
  have he : (Q*t)%2=1 := by rw [Nat.mul_mod,ho,ht]
  have he' : 6*Q*t=6*(Q*t) := by ring
  have hc : Nat.Coprime 4 Q := by
    have hh : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact hh.mul_left hh
  have hq' : Q ∣ 6*Q*t := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨square_multiple hb ?_ (dvd_mul_right _ _) ?_,⟨3*Q*t,by ring⟩,hl,
    square_multiple ha (by omega) (hc.mul_dvd_of_dvd_of_dvd (by omega) (Nat.dvd_sub hd hq')) ?_,
    square_multiple ha (by omega) (hc.mul_dvd_of_dvd_of_dvd (by omega) (dvd_add hd hq')) ?_⟩
  · have : 0 < t := by omega
    positivity
  · nlinarith
  · rw [show (4*Q)^2=16*Q^2 by ring]
    omega
  · rwa [show (4*Q)^2=16*Q^2 by ring]

/-- For each Q construct many centers with the desired congruence.
Use a CRT remainder to start just below the upper edge of the interval. -/
lemma centers {Q : ℕ} (hq : 0 < Q) (hc : Q.Coprime 24024) :
    ∃ S : Finset ℕ, S.card=Q/120120 ∧ ∀ n ∈ S,
      8*Q^2 < n ∧ n ≤ 10*Q^2 ∧ Q ∣ n ∧ n%240240=10 := by
  let r := Nat.chineseRemainder hc 0 (Q^2-1)
  have hr : r.val < Q*24024 :=
    Nat.chineseRemainder_lt_mul hc 0 (Q^2-1) hq.ne' (by decide)
  let f := fun i : ℕ => 10*(Q^2-(r.val+Q*24024*i))
  let I := range (Q/120120)
  have hle : ∀ i ∈ I, 5*(r.val+Q*24024*i) < Q^2 := by
    intro i hi
    have hm : 120120*(i+1) ≤ Q := by
      have := mem_range.mp hi
      omega
    linarith only [hr,Nat.mul_le_mul_left Q hm]
  have hi : Set.InjOn f ↑I := by
    intro a ha b hb h
    have h₁ := hle a ha
    have h₂ := hle b hb
    unfold f at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < Q*24024) (by omega)
  refine ⟨I.image f,by rw [card_image_iff.mpr hi]; exact card_range _,?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  have hw := hle i hi
  have hz : Q ∣ r.val := Nat.modEq_zero_iff_dvd.mp r.property.1
  have hz' : Q ∣ Q*24024*i := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have he : r.val+Q*24024*i ≡ Q^2-1 [MOD 24024] := by
    have hh : 24024 ∣ Q*24024*i := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    simpa only [add_zero] using r.property.2.add (Nat.modEq_zero_iff_dvd.mpr hh)
  have hm := Nat.ModEq.sub (by omega : r.val+Q*24024*i ≤ Q^2)
    (Nat.sub_le (Q^2) 1) (Nat.ModEq.refl (Q^2)) he
  rw [show Q^2-(Q^2-1)=1 by omega] at hm
  unfold f
  refine ⟨by omega,by omega,dvd_mul_of_dvd_right
    (Nat.dvd_sub (dvd_pow_self _ (by decide : 2≠0)) (dvd_add hz hz')) _,?_⟩
  have : (Q^2-(r.val+Q*24024*i))%24024=1 := hm
  omega

/-- A rectangle of successful pairs, in each large interval.
Every shift in T works at every center in S. The guard, the residue
condition and both lower bounds on cardinality hold simultaneously. -/
theorem rectangle (X : ℕ) (hx : 240240^2 ≤ X) :
    ∃ S T : Finset ℕ, X.sqrt ≤ 240240*S.card ∧ X.sqrt ≤ 2*T.card ∧
      (∀ n ∈ S, X < n ∧ n ≤ 250*X ∧ n%12=10 ∧ ¬ Practical (n-2) ∧
        n.sqrt ≤ 8*a n) ∧
      (∀ n ∈ S, ∀ p ∈ T, Practical p ∧ Even p ∧ p < n ∧
        Practical (n-p) ∧ Practical (n+p)) := by
  let j := (Nat.log 5 X.sqrt).succ
  let Q := 5^j
  have h0 : 240240 ≤ X.sqrt := Nat.le_sqrt.mpr (by rwa [pow_two] at hx)
  have hq : X.sqrt < Q := Nat.lt_pow_succ_log_self (by decide) _
  have hq' : Q ≤ 5*X.sqrt := by
    unfold Q j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 5 (by omega))
  have hlow : X < Q^2 := by rw [pow_two]; exact Nat.sqrt_lt.mp hq
  have hhigh : Q^2 ≤ 25*X := by
    calc
      _ ≤ (5*X.sqrt)^2 := Nat.pow_le_pow_left hq' 2
      _ = 25*(X.sqrt*X.sqrt) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  have hc : Q.Coprime 24024 := Nat.Coprime.pow_left _ (by decide)
  have ho : Q%2=1 := by
    have ht : Nat.Coprime 2 Q := Nat.Coprime.pow_right _ (by decide)
    have := Nat.prime_two.coprime_iff_not_dvd.mp ht
    omega
  have ha : Practical (4*Q) := powers prac_four (by decide) (by decide) j
  have hb : Practical (6*Q) := powers prac_six (by decide) (by decide) j
  obtain ⟨S,hs,hn⟩ := centers (by omega) hc
  let f := fun i : ℕ => 6*Q*(2*i+1)
  let T := (range ((Q+1)/2)).image f
  have hcard : T.card=(Q+1)/2 := by
    have hi : Set.InjOn f ↑(range ((Q+1)/2)) := by
      intro i _ k _ h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6*Q) h
      omega
    rw [show T=(range ((Q+1)/2)).image f from rfl,card_image_iff.mpr hi,card_range]
  have grid : ∀ n ∈ S, ∀ p ∈ T, Practical p ∧ Even p ∧ p < n ∧
      Practical (n-p) ∧ Practical (n+p) := by
    intro n hns p hpt
    obtain ⟨hl,hu,hd,hm⟩ := hn n hns
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hpt
    rw [mem_range] at hi
    have ht := Nat.mul_le_mul_left (6*Q) (by omega : 2*i+1 ≤ Q)
    exact shared_scale (by omega) ho ha hb (by omega) hd (by omega : (2*i+1)%2=1)
      (by linarith only [hl,ht]) (by linarith only [hu,ht])
  refine ⟨S,T,by omega,by omega,?_,grid⟩
  intro n hns
  obtain ⟨hl,hu,_,hm⟩ := hn n hns
  have hsub : (T : Set ℕ) ⊆ {p | P n p} := by
    intro p hp
    obtain ⟨ha,_,hb,ht⟩ := grid n hns p hp
    exact ⟨ha,hb,Or.inr ht⟩
  have hf : {p : ℕ | P n p}.Finite :=
    (Set.finite_Iio n).subset (fun p h => (show P n p from h).2.1)
  have hle := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset] at hle
  change T.card ≤ a n at hle
  have hnq : n.sqrt < 4*Q := Nat.sqrt_lt.mpr (by nlinarith only [hl,hu])
  exact ⟨by omega,by omega,by omega,no_boundary (by omega) hm,by omega⟩

/-- Multiplying a practical number M divisible by r by z is safe
whenever the smaller product r*z is practical. This does not require
coprimality or a size bound on z. -/
theorem lift_factor {M r z : ℕ} (hm : Practical M) (hd : r ∣ M)
    (hz : Practical (r*z)) : Practical (M*z) := by
  have hpos := Nat.pos_of_mul_pos_left hz.1
  apply (practical_iff _ (Nat.mul_pos hm.1 hpos) _ hz
    (Nat.mul_dvd_mul hd (dvd_refl z))).mpr
  intro a b ha he hs _
  obtain ⟨d,hd'⟩ := (dvd_mul_left z r).trans ha
  have hdpos : 0 < d := by
    by_contra! hc
    rw [show d=0 by omega,mul_zero] at hd'
    rw [hd',zero_pow (by decide : 2≠0)] at hs
    rw [hd',zero_mul] at he
    omega
  have he' : M=d*b := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [mul_comm z M,he,hd',mul_assoc]
  have hb : 1 < b := by
    by_contra! hc
    have := Nat.mul_le_mul_left a hc
    have := Nat.le_self_pow (by decide : 2≠0) a
    omega
  have hu := least_bound hm he' hb
  rw [hd',mul_comm z d]
  have := sigma_scale hdpos hpos
  have := Nat.mul_le_mul_left (∑ e ∈ d.divisors,e) (show 1 ≤ z by omega)
  omega

/-- Normalize the neighbors as 4x and 4y. Their sum determines n
and the required practical difference is exactly 2(y-x). -/
lemma normalized {n : ℕ} (hn : 4000 < n) (ho : n%12=10)
    (hb : ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2)))) :
    (∃ k : ℕ, 12*k+8 < n ∧
      (∀ a b : ℕ, 6 ∣ a → (12*k+6) = a*b → a^2 < (12*k+6) → (b.Prime ∨ a^3 < (12*k+6)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n-(12*k+6)) = a*b → a^2 < (n-(12*k+6)) → (b.Prime ∨ a^3 < (n-(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n+(12*k+6)) = a*b → a^2 < (n+(12*k+6)) → (b.Prime ∨ a^3 < (n+(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)) ↔
    (∃ x y : ℕ, n=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=1 ∧ y%3=1 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))) := by
  constructor
  · rintro ⟨k,hk,hp,hl,hr⟩
    have hp' := (practical_iff (12*k+6) (by omega) 6 prac_six (by omega)).mpr hp
    have hl' := (practical_iff (n-(12*k+6)) (by omega) 4 prac_four (by omega)).mpr hl
    have hr' := (practical_iff (n+(12*k+6)) (by omega) 4 prac_four (by omega)).mpr hr
    let x := (n-(12*k+6))/4
    let y := (n+(12*k+6))/4
    have hx : 4*x=n-(12*k+6) := by unfold x; omega
    have hy : 4*y=n+(12*k+6) := by unfold y; omega
    refine ⟨x,y,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
    · rwa [hx]
    · rwa [hy]
    · rwa [show 2*(y-x)=12*k+6 by omega]
  rintro ⟨x,y,he,hx,hl,_,_,ha,hc,hp⟩
  apply (interior n (by omega) (by omega) (by omega) hb).mp
  exact ⟨2*(y-x),hp,⟨y-x,by ring⟩,by omega,by rwa [show n-2*(y-x)=4*x by omega],
    by rwa [show n+2*(y-x)=4*y by omega]⟩

lemma lift_pair {m z : ℕ} (hz : z%6=1)
    (h₄ : Practical (4*z)) (h₆ : Practical (6*z))
    (hp : ∃ x y : ℕ, m=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=1 ∧ y%3=1 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))) :
    ∃ x y : ℕ, m*z=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=1 ∧ y%3=1 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x)) := by
  obtain ⟨x,y,he,hx,hl,hx',hy',ha,hb,hc⟩ := hp
  have ht : 0 < z := by omega
  refine ⟨x*z,y*z,by rw [he]; ring,Nat.mul_pos hx ht,Nat.mul_lt_mul_of_pos_right hl ht,
    ?_,?_,?_,?_,?_⟩
  · rw [Nat.mul_mod,hx',show z%3=1 by omega]
  · rw [Nat.mul_mod,hy',show z%3=1 by omega]
  · rw [← mul_assoc]
    exact lift_factor ha (dvd_mul_right _ _) h₄
  · rw [← mul_assoc]
    exact lift_factor hb (dvd_mul_right _ _) h₄
  · rw [← Nat.sub_mul,← mul_assoc]
    exact lift_factor hc (by omega) h₆

lemma odd_component {x : ℕ} (hx : 1 < x) (h₃ : x%3=1) (h₂ : x%2=1)
    (hp : Practical (4*x)) : 5 ∣ x ∨ 7 ∣ x := by
  have h := least_bound hp rfl hx
  rw [show (∑ d ∈ (4:ℕ).divisors,d)=7 by decide +kernel] at h
  have he := Nat.minFac_prime (by omega : x≠1)
  have hd := Nat.minFac_dvd x
  have ht : ∀ r : Fin 9, r.val.Prime → r.val=2 ∨ r.val=3 ∨ r.val=5 ∨ r.val=7 :=
    by decide +kernel
  have hh : x.minFac=2 ∨ x.minFac=3 ∨ x.minFac=5 ∨ x.minFac=7 :=
    ht ⟨x.minFac,by omega⟩ he
  rcases hh with e|e|e|e <;> rw [e] at hd <;> omega

lemma sharpen {n : ℕ} (ho : n%12=10)
    (he : ¬ ((Practical (n-6) ∧ Practical (n+6)) ∨
      (Practical (n-4) ∧ Practical (2*n-4))))
    (h : ∃ x y : ℕ, n=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=1 ∧ y%3=1 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))) :
    ∃ x y : ℕ, n=2*(x+y) ∧ 1 < x ∧ x+3 < y ∧ x%3=1 ∧ y%3=1 ∧
      ((x%2=1 ∧ (5 ∣ x ∨ 7 ∣ x)) ∨ (y%2=1 ∧ (5 ∣ y ∨ 7 ∣ y))) ∧
      ((y-x)/3).minFac ≤ 13 ∧ Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x)) := by
  obtain ⟨x,y,hn,hx,hl,hx',hy',ha,hb,hc⟩ := h
  have h1 : 1 < x := by
    by_contra! ht
    apply he
    right
    rw [show n-4=2*(y-x) by omega,show 2*n-4=4*y by omega]
    exact ⟨hc,hb⟩
  have h2 : x+3 < y := by
    by_contra! ht
    apply he
    left
    rw [show n-6=4*x by omega,show n+6=4*y by omega]
    exact ⟨ha,hb⟩
  have ht := least_bound hc (show 2*(y-x)=6*((y-x)/3) by omega) (by omega)
  rw [show (∑ d ∈ (6:ℕ).divisors,d)=12 by decide +kernel] at ht
  refine ⟨x,y,hn,h1,h2,hx',hy',?_,ht,ha,hb,hc⟩
  by_cases hodd : x%2=1
  · exact Or.inl ⟨hodd,odd_component h1 hx' hodd ha⟩
  exact Or.inr ⟨by omega,odd_component (by omega) hy' (by omega) hb⟩

lemma prime_split {n x y : ℕ} (hp : (n/2).Prime) (hn : n=2*(x+y))
    (hx : 0 < x) (hy : x < y) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro r hr hd he
  have h := dvd_add hd he
  rw [show n/2=x+y by omega] at hp
  have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
  have := Nat.le_of_dvd hx hd
  omega

/-- For a prime half-center the two summands must be coprime. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n%12=10 → (n/2).Prime →
    ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
    ¬ ((Practical (n-6) ∧ Practical (n+6)) ∨
      (Practical (n-4) ∧ Practical (2*n-4))) →
    ∃ x y : ℕ, n=2*(x+y) ∧ 1 < x ∧ x+3 < y ∧ x%3=1 ∧ y%3=1 ∧ x.Coprime y ∧
      ((x%2=1 ∧ (5 ∣ x ∨ 7 ∣ x)) ∨ (y%2=1 ∧ (5 ∣ y ∨ 7 ∣ y))) ∧
      ((y-x)/3).minFac ≤ 13 ∧ Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))

/-- Composite half-centers outside the explicit common-scale cover.
A smaller eligible center with a multiplier preserving both practical
bases suffices, so only centers with no such descent are needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → n%12=10 → ¬ (n/2).Prime →
    ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
    ¬ ((Practical (n-6) ∧ Practical (n+6)) ∨
      (Practical (n-4) ∧ Practical (2*n-4))) →
    ¬ (∃ Q : ℕ, Q%2=1 ∧ Q ∣ n ∧ 6*Q < n ∧ n+6*Q ≤ 16*Q^2 ∧
      Practical (4*Q) ∧ Practical (6*Q)) →
    ¬ (∃ m z : ℕ, 4000 < m ∧ m < n ∧ m%12=10 ∧ n=m*z ∧ z%6=1 ∧
      Practical (4*z) ∧ Practical (6*z) ∧
      ¬(Practical (m-2) ∧ (Practical (m+2) ∨ Practical (2*m-2)))) →
    ∃ x y : ℕ, n=2*(x+y) ∧ 1 < x ∧ x+3 < y ∧ x%3=1 ∧ y%3=1 ∧
      ((x%2=1 ∧ (5 ∣ x ∨ 7 ∣ x)) ∨ (y%2=1 ∧ (5 ∣ y ∨ 7 ∣ y))) ∧
      ((y-x)/3).minFac ≤ 13 ∧ Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h₁ h₂
  suffices aux : ∀ n : ℕ, 4000 < n → n%12=10 →
      ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
      ∃ x y : ℕ, n=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=1 ∧ y%3=1 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x)) by
    intro n hn ho hb
    exact (normalized hn ho hb).mpr (aux n hn ho hb)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho hb
    by_cases he : (Practical (n-6) ∧ Practical (n+6)) ∨
        (Practical (n-4) ∧ Practical (2*n-4))
    · apply (normalized hn ho hb).mp
      apply (interior n (by omega) (by omega) (by omega) hb).mp
      rcases he with h|h
      · exact ⟨6,prac_six,⟨3,rfl⟩,by omega,h⟩
      · exact ⟨n-4,h.1,⟨(n-4)/2,by omega⟩,by omega,
          by rw [show n-(n-4)=4 by omega]; exact prac_four,
          by rw [show n+(n-4)=2*n-4 by omega]; exact h.2⟩
    by_cases hp : (n/2).Prime
    · obtain ⟨x,y,h,hx,hy,hx',hy',_,_,_,ht⟩ := h₁ n hn ho hp hb he
      exact ⟨x,y,h,by omega,by omega,hx',hy',ht⟩
    by_cases hc : ∃ Q : ℕ, Q%2=1 ∧ Q ∣ n ∧ 6*Q < n ∧ n+6*Q ≤ 16*Q^2 ∧
      Practical (4*Q) ∧ Practical (6*Q)
    · obtain ⟨Q,hq,hd,hl,hu,ha,hb'⟩ := hc
      apply (normalized hn ho hb).mp
      apply (interior n (by omega) (by omega) (by omega) hb).mp
      exact ⟨6*Q*1,shared_scale (by omega) hq ha hb' (by omega) hd (by decide)
        (by simpa using hl) (by simpa using hu)⟩
    by_cases hd : ∃ m z : ℕ, 4000 < m ∧ m < n ∧ m%12=10 ∧ n=m*z ∧ z%6=1 ∧
      Practical (4*z) ∧ Practical (6*z) ∧
      ¬(Practical (m-2) ∧ (Practical (m+2) ∨ Practical (2*m-2)))
    · obtain ⟨m,z,hm,hlt,hmo,hnz,hz,ha,hc',hmb⟩ := hd
      rw [hnz]
      exact lift_pair hz ha hc' (ih m hlt hm hmo hmb)
    obtain ⟨x,y,h,hx,hy,hx',hy',_,_,ht⟩ := h₂ n hn ho hp hb he hc hd
    exact ⟨x,y,h,by omega,by omega,hx',hy',ht⟩

theorem exact_reduction : OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun ⟨h₁,h₂⟩ => OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1_H2_R1.main h₁ h₂⟩
  intro h
  constructor
  · intro n hn ho hp hb he
    obtain ⟨x,y,hn',hx,hy,hx',hy',ht⟩ :=
      sharpen ho he ((normalized hn ho hb).mp (h n hn ho hb))
    exact ⟨x,y,hn',hx,hy,hx',hy',prime_split hp hn' (by omega) (by omega),ht⟩
  · intro n hn ho _ hb he _ _
    exact sharpen ho he ((normalized hn ho hb).mp (h n hn ho hb))

end OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1_H2_R1
