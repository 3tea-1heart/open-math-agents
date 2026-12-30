import OMAReductions.R_oeis_a261653_R1_H1_R1

-- Reduction oeis-a261653.R1.H1.R1.H2.R1 of step oeis-a261653.R1.H1.R1.H2
-- Source: https://oeis.org/A261653 (Sun, first conjecture)
-- Also Conjecture 3.44(i), arXiv:1211.1588v29.
-- Credit: @JeremyDevs, statement. @eltociear and @kumagi, parent reductions.
-- @kumagi, this reduction. Adapted from #385813. Uses the practical-number results of #385000,
-- which credits @science-prince #349793 for multiplication lemmas.

/-!
Instead of assigning one center to an offset, assign a cubic array
of centers to each offset. The exact exponents of 5, 7 and 11 recover
the array indices. A prime count and a pigeonhole argument then
give many different primes for the SAME even center.
-/

namespace OMA.R_oeis_a261653_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a261653
open OMA.R_oeis_a261653_R1_H1_R1 (extend_practical two_power by_factor
  crt_center practical_iff least_bound sigma_lower)

/-- A divisor 3080 allows a larger final multiplier. -/
lemma sigma3080 {A : ℕ} (ha : 0 < A) (hd : 3080 ∣ 2*A) :
    16*A ≤ 3*(∑ d ∈ (2*A).divisors, d) := by
  obtain ⟨c,hc⟩ := hd
  have hpos : 0 < c := by omega
  let f := fun d : ℕ => c*d
  have hsub : (3080:ℕ).divisors.image f ⊆ (2*A).divisors := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    apply Nat.mem_divisors.mpr
    rw [hc,mul_comm 3080]
    exact ⟨Nat.mul_dvd_mul (dvd_refl c) (Nat.mem_divisors.mp hd).1,by positivity⟩
  apply le_trans _ (Nat.mul_le_mul_left 3 (sum_le_sum_of_subset (f := fun d : ℕ => d) hsub))
  have hi : Set.InjOn f ↑(3080:ℕ).divisors := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hpos h
  rw [sum_image hi]
  unfold f
  rw [← Finset.mul_sum,show (∑ d ∈ (3080:ℕ).divisors,d)=8640 by decide +kernel]
  omega

/-- The new left certificate needs no primality tests on the cofactor. -/
lemma left_cover {M : ℕ} (hm : 0 < M)
    (h : ∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ M ∧ 3*M ≤ 32*A^2) : Practical M := by
  obtain ⟨A,i,F,hA,hF,h₀,⟨t,ht⟩,hu⟩ := h
  have ha : 0 < A := by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at ht; omega
  have hf : 0 < F := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hA; omega)
  have hp : Practical (2*A) := by
    rw [hA,← mul_assoc]
    apply extend_practical (two_power i).1 hf
    rw [(two_power i).2]
    omega
  rw [ht]
  have ht' : 0 < t := Nat.pos_of_ne_zero (by intro hz; simp [hz] at ht; omega)
  apply extend_practical hp ht'
  have hle : 3*t ≤ 16*A := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*A)
    nlinarith
  have := sigma3080 ha h₀
  omega

/-- Balance A against B after fixing the three prime powers in F.
The four possible extra factors fill the gaps between successive
powers of two without changing any of the three exponents. -/
lemma balance {B F : ℕ} (hf : 0 < F) (hb : 59049*F^2 ≤ B) :
    ∃ i u : ℕ, (u=19 ∨ u=23 ∨ u=26 ∨ u=32) ∧ 32*F ≤ 2^i ∧
      3*B ≤ 4*(2^i*(u*F)) ∧ 16*(2^i*(u*F)) ≤ 15*B := by
  have hex : ∃ i : ℕ, 3*B ≤ 128*(2^i*F) := by
    have hh : 3*B < 2^(3*B) := Nat.lt_two_pow_self
    exact ⟨3*B,by nlinarith [Nat.mul_le_mul_left (2^(3*B)) hf]⟩
  let i := Nat.find hex
  have hl : 3*B ≤ 128*(2^i*F) := Nat.find_spec hex
  have hu : 64*(2^i*F) < 3*B := by
    have h0 : i≠0 := by
      intro he
      rw [he,pow_zero,one_mul] at hl
      nlinarith
    have := Nat.find_min hex (show i-1 < Nat.find hex from Nat.sub_lt (by omega) (by decide))
    rw [show i=i-1+1 by omega,pow_succ]
    nlinarith
  have ht : 32*F ≤ 2^i := by
    apply Nat.le_of_mul_le_mul_right _ hf
    nlinarith
  by_cases h₁ : 3*B ≤ 4*19*(2^i*F)
  · exact ⟨i,19,by omega,ht,by nlinarith,by nlinarith⟩
  by_cases h₂ : 3*B ≤ 4*23*(2^i*F)
  · exact ⟨i,23,by omega,ht,by nlinarith,by nlinarith⟩
  by_cases h₃ : 3*B ≤ 4*26*(2^i*F)
  · exact ⟨i,26,by omega,ht,by nlinarith,by nlinarith⟩
  exact ⟨i,32,by omega,ht,by nlinarith,by nlinarith⟩

lemma forbidden_index {B q : ℕ} (r : ℕ) (hq : 4 ≤ q) (hc : Nat.Coprime q B) :
    ∃ i : Fin 4, ∀ j : Fin 4, q ∣ r+j.val*B → j=i := by
  by_cases h : ∃ i : Fin 4, q ∣ r+i.val*B
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    intro j hj
    have he := (Nat.modEq_zero_iff_dvd.mpr hj).trans (Nat.modEq_zero_iff_dvd.mpr hi).symm
    have ht := Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl r) he)
    exact Fin.ext (ht.eq_of_lt_of_lt (by omega) (by omega))
  exact ⟨0,fun j hj => (h ⟨j,hj⟩).elim⟩

lemma avoid_three {B r : ℕ} (hr : r < B) (h₅ : Nat.Coprime 5 B)
    (h₇ : Nat.Coprime 7 B) (h₁₁ : Nat.Coprime 11 B) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 4*B ∧ ¬ 5 ∣ t ∧ ¬ 7 ∣ t ∧ ¬ 11 ∣ t ∧ t ≡ r [MOD B] := by
  obtain ⟨a,ha⟩ := forbidden_index r (by decide) h₅
  obtain ⟨b,hb⟩ := forbidden_index r (by decide) h₇
  obtain ⟨c,hc⟩ := forbidden_index r (by decide) h₁₁
  have h : ∀ a b c : Fin 4, ∃ j : Fin 4, j≠a ∧ j≠b ∧ j≠c := by decide +kernel
  obtain ⟨j,hj,hj',hj''⟩ := h a b c
  have h5 : ¬ 5 ∣ r+j.val*B := fun e => hj (ha j e)
  have hu := Nat.mul_le_mul_right B (show j.val ≤ 3 by omega)
  refine ⟨r+j.val*B,by omega,by omega,h5,fun e => hj' (hb j e),fun e => hj'' (hc j e),?_⟩
  have he := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left B j.val)).add_left r
  rwa [add_zero] at he

lemma choose_multiplier {A B d : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hd : d < 2*A*B) (hc : Nat.Coprime (2*A) B) (h₂ : Nat.Coprime 2 B)
    (h₅ : Nat.Coprime 5 B) (h₇ : Nat.Coprime 7 B) (h₁₁ : Nat.Coprime 11 B) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 4*B ∧ ¬ 5 ∣ t ∧ ¬ 7 ∣ t ∧ ¬ 11 ∣ t ∧ B ∣ A*t+d := by
  obtain ⟨n,hl,_,hm,hn⟩ := crt_center ha hb rfl hc hd
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ n)).mp hm.symm
  have hq' : B ∣ A*q+d := by
    apply h₂.symm.dvd_of_dvd_mul_left
    rw [mul_add,← mul_assoc,← hq,show n-d+2*d=n+d by omega]
    exact hn
  obtain ⟨t,ht,hu,h5,h7,h11,he⟩ := avoid_three (Nat.mod_lt q hb) h₅ h₇ h₁₁
  have hh := ((he.trans (Nat.mod_modEq q B)).mul_left A).add_right d
  exact ⟨t,ht,hu,h5,h7,h11,(hh.dvd_iff (dvd_refl B)).mpr hq'⟩

lemma exact_power {M q k r : ℕ} (hq : 0 < q) (he : M=q^k*r) (hr : ¬ q ∣ r) :
    q^k ∣ M ∧ ¬ q^(k+1) ∣ M := by
  rw [he,pow_succ]
  exact ⟨dvd_mul_right _ _,fun h => hr ((Nat.mul_dvd_mul_iff_left (by positivity)).mp h)⟩

lemma recover {M q a b : ℕ} (ha : q^a ∣ M ∧ ¬ q^(a+1) ∣ M)
    (hb : q^b ∣ M ∧ ¬ q^(b+1) ∣ M) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (ha.2 ((pow_dvd_pow q h).trans hb.1)).elim
  · exact h
  · exact (hb.2 ((pow_dvd_pow q h).trans ha.1)).elim


set_option maxHeartbeats 900000 in
/-- Each triple of labels gives a center. The labels are precisely
the exponents of 5, 7 and 11 in the smaller neighbor. -/
theorem center {K B k l w d : ℕ} (hB : B=3^(10+12*K))
    (hk : 1 ≤ k) (hk' : k ≤ K) (hl : 1 ≤ l) (hl' : l ≤ K)
    (hw : 1 ≤ w) (hw' : w ≤ K) (hd : 4*d < B^2) (he : d%2=0) :
    ∃ n : ℕ, n < 8*B^2 ∧ n%2=0 ∧ d+2 < n ∧
      (5^k ∣ n-d ∧ ¬ 5^(k+1) ∣ n-d) ∧ (7^l ∣ n-d ∧ ¬ 7^(l+1) ∣ n-d) ∧
      (11^w ∣ n-d ∧ ¬ 11^(w+1) ∣ n-d) ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
        2*A ∣ n-d ∧ 3*(n-d) ≤ 32*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+d ∧ n+d ≤ 8*(3^j)^2) := by
  let F := 5^k*7^l*11^w
  have hf : 0 < F := by unfold F; positivity
  have hbig : 59049*F^2 ≤ B := by
    have hf' : F ≤ 385^K := by
      rw [show (385:ℕ)=5*7*11 by decide,mul_pow,mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul (pow_le_pow_right₀ (by decide) hk')
        (pow_le_pow_right₀ (by decide) hl')) (pow_le_pow_right₀ (by decide) hw')
    rw [hB,pow_add,pow_mul]
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.pow_le_pow_left hf' 2)
    rw [← pow_mul,mul_comm K,pow_mul]
    exact Nat.pow_le_pow_left (by decide) K
  obtain ⟨i,u,hu',hi,ha,hb⟩ := balance hf hbig
  let A := 2^i*(u*F)
  change 3*B ≤ 4*A at ha
  change 16*A ≤ 15*B at hb
  have hpos : 0 < B := by rw [hB]; positivity
  have hap : 1 < A := by nlinarith only [ha,hbig,hf]
  have huF : u*F ≤ 2^i := le_trans (Nat.mul_le_mul_right F (by omega : u ≤ 32)) hi
  have huc : Nat.Coprime u 3 ∧ Nat.Coprime u 5 ∧ Nat.Coprime u 7 ∧ Nat.Coprime u 11 := by
    rcases hu' with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨hu3,hu5,hu7,hu11⟩ := huc
  have huB : Nat.Coprime u B := by rw [hB]; exact hu3.pow_right _
  have h₂ : Nat.Coprime 2 B := by rw [hB]; exact Nat.Coprime.pow_right _ (by decide)
  have h₅ : Nat.Coprime 5 B := by rw [hB]; exact Nat.Coprime.pow_right _ (by decide)
  have h₇ : Nat.Coprime 7 B := by rw [hB]; exact Nat.Coprime.pow_right _ (by decide)
  have h₁₁ : Nat.Coprime 11 B := by rw [hB]; exact Nat.Coprime.pow_right _ (by decide)
  have hc : Nat.Coprime (2*A) B :=
    h₂.mul_left ((h₂.pow_left i).mul_left (huB.mul_left
      (((h₅.pow_left k).mul_left (h₇.pow_left l)).mul_left (h₁₁.pow_left w))))
  have hgap : d < 2*A*B := by linarith only [hd,Nat.mul_le_mul_right B ha]
  obtain ⟨t,ht,hu,h5,h7,h11,htd⟩ :=
    choose_multiplier (by omega) hpos hgap hc h₂ h₅ h₇ h₁₁
  let n := d+2*A*t
  have hmi : n-d=2*A*t := by unfold n; omega
  have hpl : n+d=2*(A*t+d) := by unfold n; ring
  have hm : d+2 < n := by unfold n; nlinarith only [hap,ht]
  have hbound : n+d < 8*B^2 := by
    rw [hpl]
    linarith only [hd,Nat.mul_le_mul_left A hu,Nat.mul_le_mul_right B hb]
  have h3080 : 3080 ∣ 2*A := by
    have hii : 2 ≤ i := by
      by_contra! h
      have : (2:ℕ)^i ≤ 2^1 := pow_le_pow_right₀ (by decide) (by omega)
      omega
    have h385 : 385 ∣ F := Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_pow_self 5 (by omega : k≠0)) (dvd_pow_self 7 (by omega : l≠0)))
      (dvd_pow_self 11 (by omega : w≠0))
    exact Nat.mul_dvd_mul (dvd_refl 2) (Nat.mul_dvd_mul (pow_dvd_pow 2 hii)
      (h385.trans (dvd_mul_left F u)))
  refine ⟨n,by omega,by omega,hm,?_,?_,?_,⟨A,i,u*F,rfl,huF,h3080,⟨t,hmi⟩,?_⟩,
    ⟨10+12*K,by omega,?_,?_⟩⟩
  · apply exact_power (r := 2*2^i*u*7^l*11^w*t) (by decide)
    · rw [hmi]; unfold A F; ring
    apply (by decide : Nat.Prime 5).not_dvd_mul _ h5
    apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp
    exact ((((by decide : Nat.Coprime 5 2).mul_right
      ((by decide : Nat.Coprime 5 2).pow_right i)).mul_right hu5.symm).mul_right
      ((by decide : Nat.Coprime 5 7).pow_right l)).mul_right
      ((by decide : Nat.Coprime 5 11).pow_right w)
  · apply exact_power (r := 2*2^i*u*5^k*11^w*t) (by decide)
    · rw [hmi]; unfold A F; ring
    apply (by decide : Nat.Prime 7).not_dvd_mul _ h7
    apply (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp
    exact ((((by decide : Nat.Coprime 7 2).mul_right
      ((by decide : Nat.Coprime 7 2).pow_right i)).mul_right hu7.symm).mul_right
      ((by decide : Nat.Coprime 7 5).pow_right k)).mul_right
      ((by decide : Nat.Coprime 7 11).pow_right w)
  · apply exact_power (r := 2*2^i*u*5^k*7^l*t) (by decide)
    · rw [hmi]; unfold A F; ring
    apply (by decide : Nat.Prime 11).not_dvd_mul _ h11
    apply (by decide : Nat.Prime 11).coprime_iff_not_dvd.mp
    exact ((((by decide : Nat.Coprime 11 2).mul_right
      ((by decide : Nat.Coprime 11 2).pow_right i)).mul_right hu11.symm).mul_right
      ((by decide : Nat.Coprime 11 5).pow_right k)).mul_right
      ((by decide : Nat.Coprime 11 7).pow_right l)
  · rw [hmi]
    linarith only [Nat.mul_le_mul_left A (show 3*t ≤ 16*A by omega)]
  · rw [hpl,← hB]
    exact Nat.mul_dvd_mul (dvd_refl _) htd
  · rw [← hB]; omega

set_option maxHeartbeats 500000 in
/-- An elementary version of the prime counting input, with a loss
linear in K. No asymptotic estimate is needed. -/
lemma enough_primes {C K : ℕ} (hk : 1 ≤ K) (hc : C=3^(18+24*K)) :
    C ≤ 336*K*((Nat.primesLE C).erase 2).card := by
  have h3 : 3 ≤ C := by
    rw [hc]
    exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 3) (by omega : 1 ≤ 18+24*K)
  have ht : 2 ∈ Nat.primesLE C := Nat.mem_primesLE.mpr ⟨by omega,by decide⟩
  have hπ : 2 ≤ C.primeCounting := by
    have hs : ({2,3} : Finset ℕ) ⊆ Nat.primesLE C := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ht
      · exact Nat.mem_primesLE.mpr ⟨h3,by decide⟩
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact le_trans (by decide : 2 ≤ ({2,3} : Finset ℕ).card) (card_le_card hs)
  have hc3 : (3:ℝ) ≤ C := by exact_mod_cast h3
  have hp := (Chebyshev.psi_ge C).trans (Chebyshev.psi_le_primeCounting_mul_log C)
  have hlog : Real.log ((C:ℝ)+1) ≤ 2*Real.log C := by
    have h := Real.log_le_log (show (0:ℝ) < (C:ℝ)+1 by positivity)
      (show (C:ℝ)+1 ≤ (C:ℝ)^2 by nlinarith only [hc3])
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : Real.log C ≤ (84:ℝ)*K*Real.log 2 := by
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.log_pow] at ht
    norm_num at ht
    have hh : (1:ℝ) ≤ K := by exact_mod_cast hk
    rw [hc,Nat.cast_pow,Real.log_pow]
    push_cast
    nlinarith only [h2,ht,hh,mul_le_mul_of_nonneg_left ht (show 0 ≤ (K:ℝ) by positivity)]
  have haux : (C:ℝ) ≤ (C.primeCounting+2 : ℝ)*(84*K) := by
    apply le_of_mul_le_mul_right _ h2
    calc
      _ ≤ (C.primeCounting+2 : ℝ)*Real.log C := by linarith only [hp,hlog]
      _ ≤ (C.primeCounting+2 : ℝ)*(84*K*Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = _ := by ring
  have hn : C ≤ (C.primeCounting+2)*(84*K) := by exact_mod_cast haux
  rw [card_erase_of_mem ht,Nat.primesLE_card_eq_primeCounting]
  calc
    C ≤ (C.primeCounting+2)*(84*K) := hn
    _ ≤ 4*(C.primeCounting-1)*(84*K) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring


set_option maxHeartbeats 600000 in
/-- For each prime and each triple of labels we have constructed a
center. There are more quadruples than m times the number of possible
centers. Recovering the labels ensures distinct primes in the fiber. -/
theorem crowded_cover (m K : ℕ) (hk : 24192*m < K^2) :
    ∃ (n : ℕ) (S : Finset ℕ), 2 < n ∧ n%2=0 ∧ n < 72*3^(18+24*K) ∧ m < S.card ∧
      ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ n-(p+1) ∧ 3*(n-(p+1)) ≤ 32*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p+1) ∧ n+(p+1) ≤ 8*(3^j)^2) := by
  classical
  let B : ℕ := 3^(10+12*K)
  let C : ℕ := 3^(18+24*K)
  have hbc : B^2=9*C := by
    unfold B C
    rw [← pow_mul,show (10+12*K)*2=2+(18+24*K) by omega,pow_add]
    rfl
  let P := (Nat.primesLE C).erase 2
  let I := Finset.Icc 1 K
  let T := P ×ˢ (I ×ˢ (I ×ˢ I))
  have hK : 1 ≤ K := by
    by_contra! h
    rw [show K=0 by omega] at hk
    omega
  have hcount : (range (8*B^2)).card*m < T.card := by
    have hpi : C ≤ 336*K*P.card := enough_primes (by omega) rfl
    have hc : 0 < C := by unfold C; positivity
    have hpos : 0 < P.card := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hpi
      omega
    have hi : I.card=K := by unfold I; rw [Nat.card_Icc]; omega
    unfold T
    rw [card_range,card_product,card_product,card_product,hi,hbc]
    calc
      _ ≤ 8*(9*(336*K*P.card))*m := by gcongr
      _ = (P.card*K)*(24192*m) := by ring
      _ < (P.card*K)*K^2 := Nat.mul_lt_mul_of_pos_left hk (Nat.mul_pos hpos (by omega))
      _ = _ := by ring
  have hex : ∀ s ∈ T, ∃ n : ℕ, n < 8*B^2 ∧ n%2=0 ∧
      (5^s.2.1 ∣ n-(s.1+1) ∧ ¬ 5^(s.2.1+1) ∣ n-(s.1+1)) ∧
      (7^s.2.2.1 ∣ n-(s.1+1) ∧ ¬ 7^(s.2.2.1+1) ∣ n-(s.1+1)) ∧
      (11^s.2.2.2 ∣ n-(s.1+1) ∧ ¬ 11^(s.2.2.2+1) ∣ n-(s.1+1)) ∧
      s.1.Prime ∧ 2 < s.1 ∧ s.1+3 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ n-(s.1+1) ∧ 3*(n-(s.1+1)) ≤ 32*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(s.1+1) ∧ n+(s.1+1) ≤ 8*(3^j)^2) := by
    rintro ⟨p,k,l,w⟩ hs
    obtain ⟨hp,hkl⟩ := mem_product.mp hs
    obtain ⟨hk',hlw⟩ := mem_product.mp hkl
    obtain ⟨hl',hw'⟩ := mem_product.mp hlw
    obtain ⟨hw1,hw2⟩ := mem_Icc.mp hw'
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk'
    obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl'
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp hp'
    have h2 := hpr.two_le
    have hcpos : 0 < C := by unfold C; positivity
    have ho := hpr.eq_two_or_odd.resolve_left hne
    obtain ⟨n,hn,he,hm,h5,h7,h11,ha,hb⟩ := center (K := K) (d := p+1)
      (show B=3^(10+12*K) from rfl) hk1 hk2 hl1 hl2 hw1 hw2 (by omega) (by omega)
    exact ⟨n,hn,he,h5,h7,h11,hpr,by change 2 < p; omega,by change p+3 < n; omega,ha,hb⟩
  choose! f hf using hex
  obtain ⟨n,hn,hsize⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun s hs => mem_range.mpr (hf s hs).1) hcount
  let U := T.filter fun s => f s=n
  have hu : ∀ s ∈ U,
      n%2=0 ∧ (5^s.2.1 ∣ n-(s.1+1) ∧ ¬ 5^(s.2.1+1) ∣ n-(s.1+1)) ∧
      (7^s.2.2.1 ∣ n-(s.1+1) ∧ ¬ 7^(s.2.2.1+1) ∣ n-(s.1+1)) ∧
      (11^s.2.2.2 ∣ n-(s.1+1) ∧ ¬ 11^(s.2.2.2+1) ∣ n-(s.1+1)) ∧
      s.1.Prime ∧ 2 < s.1 ∧ s.1+3 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ n-(s.1+1) ∧ 3*(n-(s.1+1)) ≤ 32*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(s.1+1) ∧ n+(s.1+1) ≤ 8*(3^j)^2) := by
    intro s hs
    obtain ⟨ht,he⟩ := mem_filter.mp hs
    rw [← he]
    exact (hf s ht).2
  have hinj : Set.InjOn (fun s : ℕ × ℕ × ℕ × ℕ => s.1) (U : Set (ℕ × ℕ × ℕ × ℕ)) := by
    intro s hs t ht he
    change s.1=t.1 at he
    have h5 := (hu s hs).2.1
    have h7 := (hu s hs).2.2.1
    have h11 := (hu s hs).2.2.2.1
    rw [he] at h5 h7 h11
    exact Prod.ext he (Prod.ext (recover h5 (hu t ht).2.1)
      (Prod.ext (recover h7 (hu t ht).2.2.1) (recover h11 (hu t ht).2.2.2.1)))
  change m < U.card at hsize
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨he,_,_,_,_,hp,hl,_⟩ := hu s hs
  refine ⟨n,U.image Prod.fst,by omega,he,?_,by rwa [card_image_iff.mpr hinj],?_⟩
  · have := mem_range.mp hn
    change n < 72*C
    omega
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  exact (hu t ht).2.2.2.2

lemma certified_pair {n p : ℕ} (hp : 2 < p) (hl : p+3 < n)
    (ha : (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ n-(p+1) ∧ 3*(n-(p+1)) ≤ 32*A^2))
    (hb : (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p+1) ∧ n+(p+1) ≤ 8*(3^j)^2)) :
    Practical (n-(p+1)) ∧ Practical (n+(p+1)) := by
  obtain ⟨j,hj,hd,hu⟩ := hb
  exact ⟨left_cover (by omega) ha,
    by_factor (by omega) ⟨3^j,j,Or.inr ⟨hj,rfl⟩,hd,hu⟩⟩


/-- A quantitative lower bound for the maximum of the actual OEIS
sequence, with no remaining hypotheses. -/
theorem large_value (K : ℕ) (hk : 0 < K) :
    ∃ n : ℕ, 6 < n ∧ n%2=0 ∧ n < 72*3^(18+24*K) ∧ K^2 ≤ 24192*a n := by
  let m := (K^2-1)/24192
  have hk' : 0 < K^2 := by positivity
  have hm : 24192*m < K^2 := by unfold m; omega
  obtain ⟨n,S,_,he,hu,hcard,hs⟩ := crowded_cover m K hm
  have hsub : (S : Set ℕ) ⊆ {p | P n p} := by
    intro p h
    obtain ⟨hp,hp',hl,ha,hb⟩ := hs p h
    refine ⟨hp,by omega,Or.inr ?_⟩
    rw [Nat.sub_sub,add_assoc]
    exact certified_pair hp' hl ha hb
  have hf : {p : ℕ | P n p}.Finite :=
    (Set.finite_Iio n).subset (fun p h => (show P n p from h).2.1)
  have hle := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset] at hle
  change S.card ≤ a n at hle
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_,hp',hl,_⟩ := hs p hp
  refine ⟨n,by omega,he,hu,?_⟩
  unfold m at hcard
  omega

lemma log_bound {n K : ℕ} (hn : 6 < n) (hk : 0 < K) (hu : n < 72*3^(18+24*K)) :
    Real.log n ≤ 92*(K:ℝ) := by
  have ht : n ≤ 3^(4+(18+24*K)) := by
    rw [pow_add]
    exact hu.le.trans (Nat.mul_le_mul_right _ (by decide : 72 ≤ 3^4))
  have hr : (n:ℝ) ≤ 3^(4+(18+24*K)) := by exact_mod_cast ht
  have hl := Real.log_le_log (show 0 < (n:ℝ) by positivity) hr
  rw [Real.log_pow] at hl
  push_cast at hl
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have hx : (1:ℝ) ≤ K := by exact_mod_cast hk
  nlinarith only [hl,h3,hx,mul_le_mul_of_nonneg_left h3 (show 0 ≤ (K:ℝ) by positivity)]

/-- The ratio a(n) / log(n)^2 stays bounded below by a positive
constant along an unbounded sequence of even inputs. -/
theorem logarithmic_square (L : ℕ) :
    ∃ n : ℕ, L < n ∧ 6 < n ∧ n%2=0 ∧ L < a n ∧
      (Real.log n)^2 ≤ 210000000*(a n : ℝ) := by
  obtain ⟨K,hK⟩ := (show ∃ K : ℕ, 24192*L < K from ⟨_,Nat.lt_succ_self _⟩)
  have hk : 0 < K := by omega
  obtain ⟨n,hn,he,hu,ha⟩ := large_value K hk
  have hle : a n ≤ n := by
    unfold a
    apply le_trans _ (Set.ncard_Iio_nat n).le
    exact Set.ncard_le_ncard (fun p h => (show P n p from h).2.1) (Set.finite_Iio n)
  have hL : L < a n := by
    have ht := Nat.le_self_pow (by decide : 2≠0) K
    omega
  refine ⟨n,by omega,hn,he,hL,?_⟩
  have hlog := log_bound hn hk hu
  have hlo := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hr : (K:ℝ)^2 ≤ 24192*(a n:ℝ) := by exact_mod_cast ha
  have hsq := pow_le_pow_left₀ hlo hlog 2
  nlinarith only [hr,hsq,show 0 ≤ (a n:ℝ) by positivity]

/-- When s=4 or 6 divides the number, a gap can only occur at a
coprime split with all of s on the left. For composite right factors
one can also use the square of the full divisor sum bound. -/
lemma restricted_test {M s : ℕ} (hm : 0 < M) (hs : s=4 ∨ s=6) (hsM : s ∣ M) :
    Practical M ↔
    (∀ a b : ℕ, M=a*b → s ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1) := by
  constructor
  · intro h a b hab _ _ hb _ _
    exact least_bound h hab hb
  intro h
  apply (practical_iff M hm).mpr
  intro a b hab hsq _
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hab ▸ hm : 0 < a*b)
  have hb' : 1 < b := by
    by_contra! hc
    rw [show b=1 by omega,mul_one] at hab
    have := Nat.le_self_pow (by decide : 2≠0) a
    omega
  by_contra! hg
  have hl := sigma_lower ha
  have h2 : 2 ≤ a := by
    by_contra! hc
    rw [show a=1 by omega,one_mul] at hab
    have he : 2 ∣ b := (show 2 ∣ s by omega).trans (hab ▸ hsM)
    have := Nat.minFac_le_of_dvd (le_refl 2) he
    omega
  have hc : s.Coprime b := by
    apply Nat.coprime_of_dvd
    intro q hq hd he
    have hu := Nat.le_of_dvd (by omega) hd
    have hm' := Nat.minFac_le_of_dvd hq.two_le he
    have hsmall : ∀ q : Fin 7, q.val.Prime → q.val ∣ 4 ∨ q.val ∣ 6 → q.val ≤ 3 :=
      by decide +kernel
    have hdiv : q ∣ 4 ∨ q ∣ 6 := by rcases hs with rfl|rfl; exact Or.inl hd; exact Or.inr hd
    have : q ≤ 3 := hsmall ⟨q,by omega⟩ hq hdiv
    omega
  have hc' : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro q hq hd he
    have := Nat.le_of_dvd ha hd
    have := Nat.minFac_le_of_dvd hq.two_le he
    omega
  apply hg.not_ge
  apply h a b hab (hc.dvd_of_dvd_mul_right (hab ▸ hsM)) hc' hb' (by omega)
  by_cases hp : b.Prime
  · exact Or.inl hp
  exact Or.inr (lt_of_lt_of_le (Nat.pow_lt_pow_left hg (by decide : 2≠0))
    (Nat.minFac_sq_le_self hb hp))

lemma interior {n p s : ℕ} (hn : n%2=0) (hp : p.Prime) (hp' : 2 < p)
    (hl : p+3 < n) (hs : s=4 ∨ s=6)
    (h₁ : s ∣ n-(p+1)) (h₂ : s ∣ n+(p+1))
    (ha : Practical (n-(p+1))) (hb : Practical (n+(p+1))) :
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (n%4=(p+1)%4 ∨ (3 ∣ n ∧ 3 ∣ p+1)) ∧
      (∀ a b : ℕ, n-(p+1) = a*b → a^2 < n-(p+1) → (b.Prime ∨ a^3 < n-(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, n+(p+1) = a*b → a^2 < n+(p+1) → (b.Prime ∨ a^3 < n+(p+1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)) := by
  refine ⟨p,hp,hp',hl,?_,(practical_iff _ (by omega)).mp ha,
    (practical_iff _ (by omega)).mp hb⟩
  rcases hs with rfl|rfl
  · left; omega
  · right; constructor <;> omega

/-- Centers away from multiples of three require two multiples of four.
The additional exclusion removes the family in crowded_cover. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n%2=0 → ¬ 3 ∣ n →
    ¬ ((n-3).Prime ∧ (n+3).Prime) → ¬ ((n-3).Prime ∧ Practical (2*n-2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ p+1<n ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n-(p+1) ∧ n-(p+1) ≤ 8*D^2) ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n+(p+1) ∧ n+(p+1) ≤ 8*D^2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ n-(p+1) ∧ 3*(n-(p+1)) ≤ 32*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p+1) ∧ n+(p+1) ≤ 8*(3^j)^2)) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+3 < n ∧
      4 ∣ n-(p+1) ∧ 4 ∣ n+(p+1) ∧
      (∀ a b : ℕ, n-(p+1)=a*b → 4 ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1) ∧
      (∀ a b : ℕ, n+(p+1)=a*b → 4 ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1)

/-- At multiples of three either common factor is allowed. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → n%2=0 → 3 ∣ n →
    ¬ ((n-3).Prime ∧ (n+3).Prime) → ¬ ((n-3).Prime ∧ Practical (2*n-2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ p+1<n ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n-(p+1) ∧ n-(p+1) ≤ 8*D^2) ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n+(p+1) ∧ n+(p+1) ≤ 8*D^2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ n-(p+1) ∧ 3*(n-(p+1)) ≤ 32*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p+1) ∧ n+(p+1) ≤ 8*(3^j)^2)) →
    ∃ p s : ℕ, p.Prime ∧ 2 < p ∧ p+3 < n ∧ (s=4 ∨ s=6) ∧
      s ∣ n-(p+1) ∧ s ∣ n+(p+1) ∧
      (∀ a b : ℕ, n-(p+1)=a*b → s ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1) ∧
      (∀ a b : ℕ, n+(p+1)=a*b → s ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1)

theorem main : H1 → H2 → OMA.R_oeis_a261653_R1_H1_R1.H2 := by
  intro h₁ h₂ n hn ho he ht hu
  by_cases hc : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+3 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 3080 ∣ 2*A ∧
      2*A ∣ n-(p+1) ∧ 3*(n-(p+1)) ≤ 32*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p+1) ∧ n+(p+1) ≤ 8*(3^j)^2)
  · obtain ⟨p,hp,hp',hl,ha,hb⟩ := hc
    obtain ⟨hx,hy⟩ := certified_pair hp' hl ha hb
    obtain ⟨A,i,F,_,_,h3080,hd,_⟩ := ha
    have h4 := ((by decide : 4 ∣ (3080:ℕ)).trans h3080).trans hd
    exact interior ho hp hp' hl (Or.inl rfl) h4 (by omega) hx hy
  by_cases hm : 3 ∣ n
  · obtain ⟨p,s,hp,hp',hl,hs,hd,hf,ha,hb⟩ := h₂ n hn ho hm he ht hu hc
    exact interior ho hp hp' hl hs hd hf
      ((restricted_test (by omega) hs hd).mpr ha)
      ((restricted_test (by omega) hs hf).mpr hb)
  obtain ⟨p,hp,hp',hl,hd,hf,ha,hb⟩ := h₁ n hn ho hm he ht hu hc
  exact interior ho hp hp' hl (Or.inl rfl) hd hf
    ((restricted_test (by omega) (Or.inl rfl) hd).mpr ha)
    ((restricted_test (by omega) (Or.inl rfl) hf).mpr hb)

theorem exact_reduction : OMA.R_oeis_a261653_R1_H1_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun ⟨h₁,h₂⟩ => OMA.R_oeis_a261653_R1_H1_R1_H2_R1.main h₁ h₂⟩
  intro h
  constructor
  · intro n hn ho hm he ht hu _
    obtain ⟨p,hp,hp',hl,hr,ha,hb⟩ := h n hn ho he ht hu
    have hd : 4 ∣ n-(p+1) := by omega
    have hf : 4 ∣ n+(p+1) := by omega
    exact ⟨p,hp,hp',hl,hd,hf,
      (restricted_test (by omega) (Or.inl rfl) hd).mp ((practical_iff _ (by omega)).mpr ha),
      (restricted_test (by omega) (Or.inl rfl) hf).mp ((practical_iff _ (by omega)).mpr hb)⟩
  · intro n hn ho hm he ht hu _
    obtain ⟨p,hp,hp',hl,hr,ha,hb⟩ := h n hn ho he ht hu
    have hpo := hp.eq_two_or_odd
    have hs : ∃ s : ℕ, (s=4 ∨ s=6) ∧ s ∣ n-(p+1) ∧ s ∣ n+(p+1) := by
      rcases hr with hh|hh
      · exact ⟨4,Or.inl rfl,by omega,by omega⟩
      · exact ⟨6,Or.inr rfl,by omega,by omega⟩
    obtain ⟨s,hs,hd,hf⟩ := hs
    exact ⟨p,s,hp,hp',hl,hs,hd,hf,
      (restricted_test (by omega) hs hd).mp ((practical_iff _ (by omega)).mpr ha),
      (restricted_test (by omega) hs hf).mp ((practical_iff _ (by omega)).mpr hb)⟩

end OMA.R_oeis_a261653_R1_H1_R1_H2_R1
