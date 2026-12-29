import OMAReductions.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1

-- Reduction oeis-a209312.R1.H2.R2.H2.R1.H2.R1.H1.R1 of step oeis-a209312.R1.H2.R2.H2.R1.H2.R1.H1
-- Source: https://oeis.org/A209312 (Zhi-Wei Sun)
-- See also Conjecture 3.43(ii), arXiv:1211.1588v29.
-- Credit: @JeremyDevs, statement. @JJYYY-JJY, practical multiplication
-- in the ancestor oeis-a209312.R1.H2.R2. Earlier split by @walterreade.
-- @kumagi, parent #385137 and this reduction. Adapted from #385886.

/-!
We construct sets of centers and shifts such that EVERY combination
works. Both sets have size at least a constant times the square root
of the scale. A congruence rules out the boundary shortcuts throughout.
-/

namespace OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a209312
open OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1 (least_bound practical_iff powers short_multiple
  sigma_lower sigma_scale prac_four prac_six practical_six interior)


/-- The extra room from the divisor sum of four lets us round the
scale down to a power of five, rather than up. -/
lemma wide_multiple {Q x : ℕ} (ha : Practical (4*Q)) (hx : 0 < x)
    (hd : 4*Q ∣ x) (hu : x ≤ (4*Q)*(7*Q)) : Practical x := by
  have hq := Nat.pos_of_mul_pos_left ha.1
  have hs := sigma_scale (by decide : 0 < 4) hq
  rw [show (∑ d ∈ (4:ℕ).divisors,d)=7 by decide +kernel] at hs
  exact short_multiple ha hd hx (hu.trans (Nat.mul_le_mul_left _ (by omega)))

/-- The factor 35 buys a larger interval for the final multiplier. -/
lemma dense_multiple {Q x : ℕ} (ha : Practical (4*Q)) (hx : 0 < x)
    (hd : 4*Q ∣ x) (hu : x ≤ 28*Q^2 ∨ (35 ∣ Q ∧ x ≤ 38*Q^2)) : Practical x := by
  rcases hu with h|⟨⟨k,rfl⟩,h⟩
  · exact wide_multiple ha hx hd (by nlinarith)
  have hk := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left ha.1)
  have hs := sigma_scale (by decide : 0 < 140) hk
  rw [show (∑ d ∈ (140:ℕ).divisors,d)=336 by decide +kernel] at hs
  apply short_multiple ha hd hx
  rw [← mul_assoc 4 35 k]
  change x ≤ 140*k*((∑ d ∈ (140*k).divisors,d)+1)
  nlinarith only [h,Nat.mul_le_mul_left (140*k) hs,Nat.zero_le k,Nat.zero_le (k*k)]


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
    (hu : n+6*Q*t ≤ 28*Q^2 ∨ (35 ∣ Q ∧ n+6*Q*t ≤ 38*Q^2)) :
    Practical (6*Q*t) ∧ Even (6*Q*t) ∧ 6*Q*t < n ∧
      Practical (n-6*Q*t) ∧ Practical (n+6*Q*t) := by
  have he : (Q*t)%2=1 := by rw [Nat.mul_mod,ho,ht]
  have he' : 6*Q*t=6*(Q*t) := by ring
  have hc : Nat.Coprime 4 Q := by
    have hh : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact hh.mul_left hh
  have hq' : Q ∣ 6*Q*t := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨square_multiple hb ?_ (dvd_mul_right _ _) ?_,⟨3*Q*t,by ring⟩,hl,
    dense_multiple ha (by omega) (hc.mul_dvd_of_dvd_of_dvd (by omega) (Nat.dvd_sub hd hq')) ?_,
    dense_multiple ha (by omega) (hc.mul_dvd_of_dvd_of_dvd (by omega) (dvd_add hd hq')) ?_⟩
  · have : 0 < t := by omega
    positivity
  · rcases hu with h|⟨_,h⟩ <;> nlinarith
  · omega
  · exact hu

/-- An odd cofactor of four avoiding 3, 5 and 7 is too rough. -/
lemma obstruction {M : ℕ} (hm : 4 < M) (h8 : M%8=4) (h3 : ¬ 3 ∣ M)
    (h5 : ¬ 5 ∣ M) (h7 : ¬ 7 ∣ M) : ¬ Practical M := by
  intro hp
  let b := M/4
  have hb : 1 < b ∧ M=4*b ∧ b%2=1 := by unfold b; omega
  have h := least_bound hp hb.2.1 hb.1
  rw [show (∑ d ∈ (4:ℕ).divisors,d)=7 by decide +kernel] at h
  have he := Nat.minFac_prime (by omega : b≠1)
  have hd := Nat.minFac_dvd b
  have ht : ∀ r : Fin 9, r.val.Prime → r.val=2 ∨ r.val=3 ∨ r.val=5 ∨ r.val=7 :=
    by decide +kernel
  have hh : b.minFac=2 ∨ b.minFac=3 ∨ b.minFac=5 ∨ b.minFac=7 :=
    ht ⟨b.minFac,by omega⟩ he
  rcases hh with e|e|e|e <;> rw [e] at hd <;> omega

/-- All the listed shortcuts in the reduction are unavailable in this class. -/
theorem no_shortcuts {n : ℕ} (hn : 4000 < n) (hr : n%24=2) (hd : 35 ∣ n) :
    ¬ Practical (n+2) ∧ ¬ Practical (2*n-2) ∧
    ¬ Practical (n-6) ∧ ¬ Practical (n-4) ∧ ¬ Practical (2*n-8) := by
  refine ⟨obstruction (by omega) (by omega) (by omega) (by omega) (by omega),?_,
    obstruction (by omega) (by omega) (by omega) (by omega) (by omega),?_,
    obstruction (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · intro h
    have := practical_six h (by omega) (by omega)
    omega
  · intro h
    have := practical_six h (by omega) (by omega)
    omega

/-- Pick the first member of a CRT progression strictly above X. -/
lemma next_center {Q : ℕ} (hq : 0 < Q) (hc : Q.Coprime 24) (X : ℕ) :
    ∃ n : ℕ, X < n ∧ n ≤ X+24*Q ∧ Q ∣ n ∧ n%24=2 := by
  let r := Nat.chineseRemainder hc 0 2
  have hr : r.val < Q*24 := Nat.chineseRemainder_lt_mul hc 0 2 hq.ne' (by decide)
  have h0 : Q ∣ r.val := Nat.modEq_zero_iff_dvd.mp r.property.1
  have h2 : r.val%24=2 := r.property.2
  let k := X/(24*Q)
  have hk : 24*Q*k ≤ X := Nat.mul_div_le _ _
  have ht : X < 24*Q*(k+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [mul_add,mul_one] at ht
  have hd : Q ∣ 24*Q*k := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : 24 ∣ 24*Q*k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  by_cases h : X < 24*Q*k+r.val
  · exact ⟨24*Q*k+r.val,h,by omega,dvd_add hd h0,by omega⟩
  exact ⟨24*Q*k+r.val+24*Q,by omega,by omega,
    dvd_add (dvd_add hd h0) (dvd_mul_left _ _),by omega⟩

/-- The factor u, chosen one modulo six, adjusts the power of five
so that the step 24Q of our progression is at most six square roots. -/
lemma choose_scale {X : ℕ} (hx : 25000^2 ≤ X) :
    ∃ Q : ℕ, 2000 ≤ Q ∧ 4*Q ≤ X.sqrt ∧ X.sqrt < 5*Q ∧ 35 ∣ Q ∧
      Q.Coprime 24 ∧ Practical (4*Q) ∧ Practical (6*Q) := by
  have h0 : 25000 ≤ X.sqrt := Nat.le_sqrt.mpr (by rwa [pow_two] at hx)
  let j := Nat.log 5 (X.sqrt/4375)
  let W := 35*5^j
  have hu : 5^j ≤ X.sqrt/4375 := Nat.pow_log_le_self 5 (by omega)
  have hl : X.sqrt/4375 < 5*5^j := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hw : 40 < W ∧ 125*W ≤ X.sqrt ∧ X.sqrt < 625*W := by unfold W; omega
  let R := X.sqrt/(4*W)
  have hr : 31 ≤ R ∧ R < 157 := by
    unfold R
    rw [Nat.le_div_iff_mul_le (by omega),Nat.div_lt_iff_lt_mul (by omega)]
    omega
  let u := 6*((R-1)/6)+1
  have huf : 25 ≤ u ∧ u ≤ R ∧ R < u+6 ∧ u%6=1 := by unfold u; omega
  have ho : u.Coprime 24 := by
    have h : ∀ r : Fin 24, r.val%6=1 → r.val.gcd 24=1 := by decide +kernel
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
    exact h ⟨u%24,by omega⟩ (by change (u%24)%6=1; omega)
  have lo : u*(4*W) ≤ X.sqrt := (Nat.le_div_iff_mul_le (by omega)).mp huf.2.1
  have up : X.sqrt < (u+6)*(4*W) := (Nat.div_lt_iff_lt_mul (by omega)).mp huf.2.2.1
  have hq : 4*(W*u) ≤ X.sqrt ∧ X.sqrt < 5*(W*u) := by
    constructor
    · linarith only [lo]
    · nlinarith only [up,Nat.mul_le_mul_left W huf.1]
  have h₄ : Practical (4*35) := by
    have hm : Practical 28 := short_multiple prac_four (by decide) (by decide) (by decide +kernel)
    exact short_multiple hm (by decide) (by decide) (by decide +kernel)
  have h₆ : Practical (6*35) := by
    have hm : Practical 42 := short_multiple prac_six (by decide) (by decide) (by decide +kernel)
    exact short_multiple hm (by decide) (by decide) (by decide +kernel)
  have hw₄ : Practical (4*W) := by
    unfold W
    rw [← mul_assoc]
    exact powers h₄ (by decide) (by decide) _
  have hw₆ : Practical (6*W) := by
    unfold W
    rw [← mul_assoc]
    exact powers h₆ (by decide) (by decide) _
  have hco : W.Coprime 24 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))
  refine ⟨W*u,by omega,hq.1,hq.2,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    hco.mul_left ho,?_,?_⟩
  · rw [← mul_assoc]
    exact square_multiple hw₄ (Nat.mul_pos (by omega) (by omega)) (dvd_mul_right _ _)
      (by nlinarith [Nat.mul_le_mul_left (4*W) (by omega : u ≤ 4*W)])
  · rw [← mul_assoc]
    exact square_multiple hw₆ (Nat.mul_pos (by omega) (by omega)) (dvd_mul_right _ _)
      (by nlinarith [Nat.mul_le_mul_left (6*W) (by omega : u ≤ 6*W)])

lemma count_shifts {Q n : ℕ} (hq : 0 < Q)
    (h : ∀ j : ℕ, j < Q → P n (6*Q*(2*j+1))) : Q ≤ a n := by
  let f := fun j : ℕ => 6*Q*(2*j+1)
  have hi : Set.InjOn f ↑(range Q) := by
    intro i _ j _ he
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6*Q) he
    omega
  have hsub : (↑((range Q).image f) : Set ℕ) ⊆ {p | P n p} := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact h j (mem_range.mp hj)
  have hf : {p : ℕ | P n p}.Finite :=
    (Set.finite_Iio n).subset (fun p h => (show P n p from h).2.1)
  have ht := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset,card_image_iff.mpr hi,card_range] at ht
  exact ht

/-- The first center is at distance at most 6 times the square root
of X. It starts a progression of centers sharing a progression of
Q shifts. Both lengths grow on the square-root scale. -/
theorem progressions (X : ℕ) (hx : 25000^2 ≤ X) :
    ∃ N Q : ℕ, X < N ∧ N ≤ X+6*X.sqrt ∧ 2000 ≤ Q ∧ 4*Q ≤ X.sqrt ∧ X.sqrt < 5*Q ∧
      ∀ i : ℕ, i < Q/24 →
        let n := N+24*Q*i
        n%12=2 ∧ ¬ Practical (n+2) ∧ ¬ Practical (2*n-2) ∧
        ¬ Practical (n-6) ∧ ¬ Practical (n-4) ∧ ¬ Practical (2*n-8) ∧
        Q ≤ a n ∧ n.sqrt < 6*a n ∧
        ∀ j : ℕ, j < Q →
          let p := 6*Q*(2*j+1)
          Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p) := by
  obtain ⟨Q,hq,hlo,hhi,h35,hc,ha,hb⟩ := choose_scale hx
  have hp : 0 < Q := by omega
  have hodd : Q%2=1 := by
    have ht := (Nat.prime_two.coprime_iff_not_dvd.mp
      (hc.symm.of_dvd_left (by decide : 2 ∣ 24)))
    omega
  have hl : 16*Q^2 ≤ X := by
    have hh := Nat.le_sqrt.mp hlo
    linarith only [hh]
  have hu : X < 25*Q^2 := by
    have hh := Nat.sqrt_lt.mp hhi
    linarith only [hh]
  obtain ⟨N,hN,hN',hd,hr⟩ := next_center hp hc X
  refine ⟨N,Q,hN,by omega,hq,hlo,hhi,?_⟩
  intro i hi n
  have hd' : Q ∣ n := dvd_add hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hm : n%24=2 := by
    have : 24 ∣ 24*Q*i := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    unfold n
    omega
  have hn : X < n := by unfold n; omega
  have ht : n < 26*Q^2 := by
    have hw : 24*(i+1) ≤ Q := by omega
    unfold n
    linarith only [hN',hu,Nat.mul_le_mul_left Q hw]
  obtain ⟨hn1,hn2,hn3,hn4,hn5⟩ := no_shortcuts (by omega) hm (h35.trans hd')
  have grid : ∀ j : ℕ, j < Q →
      let p := 6*Q*(2*j+1)
      Practical p ∧ Even p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p) := by
    intro j hj
    have hj' : 6*Q*(2*j+1) ≤ 12*Q^2 := by
      linarith only [Nat.mul_le_mul_left (6*Q) (by omega : 2*j+1 ≤ 2*Q)]
    exact shared_scale hp hodd ha hb (by omega) hd' (by omega : (2*j+1)%2=1)
      (by omega) (Or.inr ⟨h35,by omega⟩)
  have hc' : Q ≤ a n := by
    apply count_shifts hp
    intro j hj
    obtain ⟨hp,_,hlt,hs⟩ := grid j hj
    exact ⟨hp,hlt,Or.inr hs⟩
  have hs : n.sqrt < 6*Q := Nat.sqrt_lt.mpr (by nlinarith only [ht,Nat.zero_le (Q^2)])
  exact ⟨by omega,hn1,hn2,hn3,hn4,hn5,hc',by omega,grid⟩

/-- The short interval statement directly for the OEIS count. The
five excluded shifts are unavailable at the center obtained here. -/
theorem short_interval (X : ℕ) (hx : 25000^2 ≤ X) :
    ∃ n : ℕ, X < n ∧ n ≤ X+6*X.sqrt ∧ n%12=2 ∧
      ¬ Practical (n+2) ∧ ¬ Practical (2*n-2) ∧ ¬ Practical (n-6) ∧
      ¬ Practical (n-4) ∧ ¬ Practical (2*n-8) ∧ X.sqrt < 5*a n ∧ n.sqrt < 6*a n := by
  obtain ⟨N,Q,hl,hu,hq,_,hh,h⟩ := progressions X hx
  have ht := h 0 (by omega)
  simp only [mul_zero,add_zero] at ht
  obtain ⟨hm,h₁,h₂,h₃,h₄,h₅,hc,hs,_⟩ := ht
  exact ⟨N,hl,hu,hm,h₁,h₂,h₃,h₄,h₅,by omega,hs⟩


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
lemma normalized {n : ℕ} (hn : 4000 < n) (ho : n%12=2)
    (hb : ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2)))) :
    (∃ k : ℕ, 12*k+8 < n ∧
      (∀ a b : ℕ, 6 ∣ a → (12*k+6) = a*b → a^2 < (12*k+6) → (b.Prime ∨ a^3 < (12*k+6)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n-(12*k+6)) = a*b → a^2 < (n-(12*k+6)) → (b.Prime ∨ a^3 < (n-(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, 4 ∣ a → (n+(12*k+6)) = a*b → a^2 < (n+(12*k+6)) → (b.Prime ∨ a^3 < (n+(12*k+6))) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)) ↔
    (∃ x y : ℕ, n=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=2 ∧ y%3=2 ∧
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
    (hp : ∃ x y : ℕ, m=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=2 ∧ y%3=2 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))) :
    ∃ x y : ℕ, m*z=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=2 ∧ y%3=2 ∧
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

lemma odd_component {x : ℕ} (hx : 1 < x) (h₃ : x%3=2) (h₂ : x%2=1)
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

lemma sharpen {n : ℕ} (ho : n%12=2)
    (he : ¬ ((Practical (n-6) ∧ Practical (n+6)) ∨
      (Practical (n-8) ∧ Practical (2*n-8))))
    (h : ∃ x y : ℕ, n=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=2 ∧ y%3=2 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))) :
    ∃ x y : ℕ, n=2*(x+y) ∧ 5 ≤ x ∧ x+3 < y ∧ x%3=2 ∧ y%3=2 ∧
      ((x%2=1 ∧ (5 ∣ x ∨ 7 ∣ x)) ∨ (y%2=1 ∧ (5 ∣ y ∨ 7 ∣ y))) ∧
      ((y-x)/3).minFac ≤ 13 ∧ Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x)) := by
  obtain ⟨x,y,hn,hx,hl,hx',hy',ha,hb,hc⟩ := h
  have h1 : 5 ≤ x := by
    by_contra! ht
    apply he
    right
    rw [show n-8=2*(y-x) by omega,show 2*n-8=4*y by omega]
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
  · exact Or.inl ⟨hodd,odd_component (by omega) hx' hodd ha⟩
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
  ∀ n : ℕ, 4000 < n → n%12=2 → (n/2).Prime →
    ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
    ¬ ((Practical (n-6) ∧ Practical (n+6)) ∨
      (Practical (n-8) ∧ Practical (2*n-8))) →
    ∃ x y : ℕ, n=2*(x+y) ∧ 5 ≤ x ∧ x+3 < y ∧ x%3=2 ∧ y%3=2 ∧ x.Coprime y ∧
      ((x%2=1 ∧ (5 ∣ x ∨ 7 ∣ x)) ∨ (y%2=1 ∧ (5 ∣ y ∨ 7 ∣ y))) ∧
      ((y-x)/3).minFac ≤ 13 ∧ Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))

/-- Composite half-centers outside the explicit common-scale cover.
A smaller eligible center with a multiplier preserving both practical
bases suffices, so only centers with no such descent are needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → n%12=2 → ¬ (n/2).Prime →
    ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
    ¬ ((Practical (n-6) ∧ Practical (n+6)) ∨
      (Practical (n-8) ∧ Practical (2*n-8))) →
    ¬ (∃ Q : ℕ, Q%2=1 ∧ Q ∣ n ∧ 6*Q < n ∧
      (n+6*Q ≤ 28*Q^2 ∨ (35 ∣ Q ∧ n+6*Q ≤ 38*Q^2)) ∧
      Practical (4*Q) ∧ Practical (6*Q)) →
    ¬ (∃ m z : ℕ, 4000 < m ∧ m < n ∧ m%12=2 ∧ n=m*z ∧ z%6=1 ∧
      Practical (4*z) ∧ Practical (6*z) ∧
      ¬(Practical (m-2) ∧ (Practical (m+2) ∨ Practical (2*m-2)))) →
    ∃ x y : ℕ, n=2*(x+y) ∧ 5 ≤ x ∧ x+3 < y ∧ x%3=2 ∧ y%3=2 ∧
      ((x%2=1 ∧ (5 ∣ x ∨ 7 ∣ x)) ∨ (y%2=1 ∧ (5 ∣ y ∨ 7 ∣ y))) ∧
      ((y-x)/3).minFac ≤ 13 ∧ Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x))

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h₁ h₂
  suffices aux : ∀ n : ℕ, 4000 < n → n%12=2 →
      ¬(Practical (n-2) ∧ (Practical (n+2) ∨ Practical (2*n-2))) →
      ∃ x y : ℕ, n=2*(x+y) ∧ 0 < x ∧ x < y ∧ x%3=2 ∧ y%3=2 ∧
      Practical (4*x) ∧ Practical (4*y) ∧ Practical (2*(y-x)) by
    intro n hn ho hb
    exact (normalized hn ho hb).mpr (aux n hn ho hb)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho hb
    by_cases he : (Practical (n-6) ∧ Practical (n+6)) ∨
        (Practical (n-8) ∧ Practical (2*n-8))
    · apply (normalized hn ho hb).mp
      apply (interior n (by omega) (by omega) (by omega) hb).mp
      rcases he with h|h
      · exact ⟨6,prac_six,⟨3,rfl⟩,by omega,h⟩
      · exact ⟨n-8,h.1,⟨(n-8)/2,by omega⟩,by omega,
          by rw [show n-(n-8)=8 by omega]; exact square_multiple prac_four (by decide) (by decide) (by decide),
          by rw [show n+(n-8)=2*n-8 by omega]; exact h.2⟩
    by_cases hp : (n/2).Prime
    · obtain ⟨x,y,h,hx,hy,hx',hy',_,_,_,ht⟩ := h₁ n hn ho hp hb he
      exact ⟨x,y,h,by omega,by omega,hx',hy',ht⟩
    by_cases hc : ∃ Q : ℕ, Q%2=1 ∧ Q ∣ n ∧ 6*Q < n ∧
      (n+6*Q ≤ 28*Q^2 ∨ (35 ∣ Q ∧ n+6*Q ≤ 38*Q^2)) ∧
      Practical (4*Q) ∧ Practical (6*Q)
    · obtain ⟨Q,hq,hd,hl,hu,ha,hb'⟩ := hc
      apply (normalized hn ho hb).mp
      apply (interior n (by omega) (by omega) (by omega) hb).mp
      exact ⟨6*Q*1,shared_scale (by omega) hq ha hb' (by omega) hd (by decide)
        (by simpa using hl) (by simpa using hu)⟩
    by_cases hd : ∃ m z : ℕ, 4000 < m ∧ m < n ∧ m%12=2 ∧ n=m*z ∧ z%6=1 ∧
      Practical (4*z) ∧ Practical (6*z) ∧
      ¬(Practical (m-2) ∧ (Practical (m+2) ∨ Practical (2*m-2)))
    · obtain ⟨m,z,hm,hlt,hmo,hnz,hz,ha,hc',hmb⟩ := hd
      rw [hnz]
      exact lift_pair hz ha hc' (ih m hlt hm hmo hmb)
    obtain ⟨x,y,h,hx,hy,hx',hy',_,_,ht⟩ := h₂ n hn ho hp hb he hc hd
    exact ⟨x,y,h,by omega,by omega,hx',hy',ht⟩

theorem exact_reduction : OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1.H1 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun ⟨h₁,h₂⟩ => OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1_H1_R1.main h₁ h₂⟩
  intro h
  constructor
  · intro n hn ho hp hb he
    obtain ⟨x,y,hn',hx,hy,hx',hy',ht⟩ :=
      sharpen ho he ((normalized hn ho hb).mp (h n hn ho hb))
    exact ⟨x,y,hn',hx,hy,hx',hy',prime_split hp hn' (by omega) (by omega),ht⟩
  · intro n hn ho _ hb he _ _
    exact sharpen ho he ((normalized hn ho hb).mp (h n hn ho hb))

end OMA.R_oeis_a209312_R1_H2_R2_H2_R1_H2_R1_H1_R1
