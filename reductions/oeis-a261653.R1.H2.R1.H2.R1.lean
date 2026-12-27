import OMAReductions.R_oeis_a261653_R1_H2_R1

-- Reduction oeis-a261653.R1.H2.R1.H2.R1 of step oeis-a261653.R1.H2.R1.H2
-- Source: https://oeis.org/A261653 (Sun, second conjecture)
-- Also Conjecture 3.44(ii), arXiv:1211.1588v29.
-- Credit: @JeremyDevs, statement. @eltociear and @kumagi, parent reductions.
-- @kumagi, this reduction. Uses the practical-number results of #384975,
-- which credits @science-prince #349793 for multiplication lemmas.

/-!
Instead of assigning one center to an offset, assign a square array
of centers to each offset. The exact exponents of 5 and 7 recover
the array indices. A prime count and a pigeonhole argument then
give many different primes for the SAME even center.
-/

namespace OMA.R_oeis_a261653_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a261653
open OMA.R_oeis_a261653_R1_H2_R1 (extend_practical two_power by_factor
  crt_center practical_iff least_bound sigma_lower)

/-- A divisor 280 allows a larger final multiplier. -/
lemma sigma280 {A : ℕ} (ha : 0 < A) (hd : 280 ∣ 2*A) :
    5*A ≤ ∑ d ∈ (2*A).divisors, d := by
  obtain ⟨c,hc⟩ := hd
  have hpos : 0 < c := by omega
  let f := fun d : ℕ => c*d
  have hsub : (280:ℕ).divisors.image f ⊆ (2*A).divisors := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    apply Nat.mem_divisors.mpr
    rw [hc,mul_comm 280]
    exact ⟨Nat.mul_dvd_mul (dvd_refl c) (Nat.mem_divisors.mp hd).1,by positivity⟩
  apply le_trans _ (sum_le_sum_of_subset (f := fun d : ℕ => d) hsub)
  have hi : Set.InjOn f ↑(280:ℕ).divisors := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hpos h
  rw [sum_image hi]
  unfold f
  rw [← Finset.mul_sum,show (∑ d ∈ (280:ℕ).divisors,d)=720 by decide +kernel]
  omega

/-- The new left certificate needs no primality tests on the cofactor. -/
lemma left_cover {M : ℕ} (hm : 0 < M)
    (h : ∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ M ∧ M ≤ 10*A^2) : Practical M := by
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
  have hle : t ≤ 5*A := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*A)
    nlinarith
  have := sigma280 ha h₀
  omega

/-- Balance the two moduli after fixing the odd part F of A. -/
lemma balance {B F : ℕ} (hf : 0 < F) (hb : 9*F^2 ≤ B) :
    ∃ i : ℕ, F ≤ 2^i ∧ 3*B ≤ 5*(2^i*F) ∧ 5*(2^i*F) < 6*B := by
  have hex : ∃ i : ℕ, 3*B ≤ 5*(2^i*F) := by
    have hh : 3*B < 2^(3*B) := Nat.lt_two_pow_self
    exact ⟨3*B,by nlinarith [Nat.mul_le_mul_left (2^(3*B)) hf]⟩
  let i := Nat.find hex
  have hl : 3*B ≤ 5*(2^i*F) := Nat.find_spec hex
  have hu : 5*(2^i*F) < 6*B := by
    have h0 : i≠0 := by
      intro he
      rw [he,pow_zero,one_mul] at hl
      nlinarith
    have := Nat.find_min hex (show i-1 < Nat.find hex from Nat.sub_lt (by omega) (by decide))
    rw [show i=i-1+1 by omega,pow_succ]
    nlinarith
  refine ⟨i,?_,hl,hu⟩
  apply Nat.le_of_mul_le_mul_right _ hf
  nlinarith

lemma avoid_two {B r : ℕ} (hr : r < B) (h₅ : ¬ 5 ∣ B) (h₇ : ¬ 7 ∣ B) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 3*B ∧ ¬ 5 ∣ t ∧ ¬ 7 ∣ t ∧ t ≡ r [MOD B] := by
  have ha : ¬ 5 ∣ 2*B := (by decide : Nat.Prime 5).not_dvd_mul (by decide) h₅
  have hb : ¬ 7 ∣ 2*B := (by decide : Nat.Prime 7).not_dvd_mul (by decide) h₇
  by_cases h : ¬ 5 ∣ r ∧ ¬ 7 ∣ r
  · exact ⟨r,by omega,by omega,h.1,h.2,Nat.ModEq.refl _⟩
  by_cases h' : ¬ 5 ∣ r+B ∧ ¬ 7 ∣ r+B
  · exact ⟨r+B,by omega,by omega,h'.1,h'.2,by simp⟩
  exact ⟨r+B+B,by omega,by omega,by omega,by omega,
    by simp⟩

lemma choose_multiplier {A B d : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hd : d < 2*A*B) (hc : Nat.Coprime (2*A) B) (h₂ : Nat.Coprime 2 B)
    (h₅ : ¬ 5 ∣ B) (h₇ : ¬ 7 ∣ B) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 3*B ∧ ¬ 5 ∣ t ∧ ¬ 7 ∣ t ∧ B ∣ A*t+d := by
  obtain ⟨n,hl,_,hm,hn⟩ := crt_center ha hb rfl hc hd
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ n)).mp hm.symm
  have hq' : B ∣ A*q+d := by
    apply h₂.symm.dvd_of_dvd_mul_left
    rw [mul_add,← mul_assoc,← hq,show n-d+2*d=n+d by omega]
    exact hn
  obtain ⟨t,ht,hu,h5,h7,he⟩ := avoid_two (Nat.mod_lt q hb) h₅ h₇
  have hh := ((he.trans (Nat.mod_modEq q B)).mul_left A).add_right d
  exact ⟨t,ht,hu,h5,h7,(hh.dvd_iff (dvd_refl B)).mpr hq'⟩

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

/-- For each pair of indices, construct an even center. The two
exact prime powers in n-d serve as independent labels. -/
theorem center {K B k l d : ℕ} (hB : B=3^(8*K+2))
    (hk : 1 ≤ k) (hk' : k ≤ K) (hl : 1 ≤ l) (hl' : l ≤ K)
    (hd : 4*d ≤ B^2) (he : d%2=0) :
    ∃ n : ℕ, n < 8*B^2 ∧ n%2=0 ∧ d+2 < n ∧
      (5^k ∣ n-d ∧ ¬ 5^(k+1) ∣ n-d) ∧ (7^l ∣ n-d ∧ ¬ 7^(l+1) ∣ n-d) ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-d ∧ n-d ≤ 10*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+d ∧ n+d ≤ 8*(3^j)^2) := by
  let F := 5^k*7^l
  have hf : 35 ≤ F := by
    have ha : 5^1 ≤ (5:ℕ)^k := pow_le_pow_right₀ (by decide) hk
    have hb : 7^1 ≤ (7:ℕ)^l := pow_le_pow_right₀ (by decide) hl
    exact Nat.mul_le_mul ha hb
  have hbig : 9*F^2 ≤ B := by
    have hf' : F ≤ 35^K := by
      rw [show (35:ℕ)=5*7 by decide,mul_pow]
      exact Nat.mul_le_mul (pow_le_pow_right₀ (by decide) hk') (pow_le_pow_right₀ (by decide) hl')
    rw [hB,pow_add,pow_mul,mul_comm _ ((3:ℕ)^2)]
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.pow_le_pow_left hf' 2)
    rw [← pow_mul,mul_comm K, pow_mul]
    exact Nat.pow_le_pow_left (by decide) K
  obtain ⟨i,hi,ha,hb⟩ := balance (by omega : 0 < F) hbig
  let A := 2^i*F
  change 3*B ≤ 5*A at ha
  change 5*A < 6*B at hb
  have hpos : 0 < B := by rw [hB]; positivity
  have hap : 1 < A := by unfold A; nlinarith
  have h₂ : Nat.Coprime 2 B := by rw [hB]; exact Nat.Coprime.pow_right _ (by decide)
  have h₅ : Nat.Coprime 5 B := by rw [hB]; exact Nat.Coprime.pow_right _ (by decide)
  have h₇ : Nat.Coprime 7 B := by rw [hB]; exact Nat.Coprime.pow_right _ (by decide)
  have hc : Nat.Coprime (2*A) B :=
    h₂.mul_left ((h₂.pow_left i).mul_left ((h₅.pow_left k).mul_left (h₇.pow_left l)))
  have hgap : d < 2*A*B := by nlinarith [Nat.mul_le_mul_right B ha]
  obtain ⟨t,ht,hu,h5,h7,htd⟩ := choose_multiplier (by omega) hpos hgap hc h₂
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mp h₅)
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mp h₇)
  let n := d+2*A*t
  have hmi : n-d=2*A*t := by unfold n; omega
  have hpl : n+d=2*(A*t+d) := by unfold n; ring
  have hm : d+2 < n := by unfold n; nlinarith
  have hbound : n+d < 8*B^2 := by
    rw [hpl]
    nlinarith [Nat.mul_le_mul_left A hu,Nat.mul_lt_mul_of_pos_right hb hpos]
  have h280 : 280 ∣ 2*A := by
    have hii : 2 ≤ i := by
      by_contra! h
      have : (2:ℕ)^i ≤ 2^1 := pow_le_pow_right₀ (by decide) (by omega)
      omega
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 2) (pow_dvd_pow 2 hii))
      (Nat.mul_dvd_mul (dvd_pow_self 5 (by omega : k≠0)) (dvd_pow_self 7 (by omega : l≠0)))
      |>.trans (by unfold A F; rw [mul_assoc])
  refine ⟨n,by omega,by omega,hm,?_,?_,⟨A,i,F,rfl,hi,h280,⟨t,hmi⟩,?_⟩,
    ⟨8*K+2,by omega,?_,?_⟩⟩
  · apply exact_power (r := 2*2^i*7^l*t) (by decide)
    · rw [hmi]; unfold A F; ring
    exact (by decide : Nat.Prime 5).not_dvd_mul
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide : Nat.Coprime 2 5)
        (Nat.Coprime.pow_left i (by decide))) (Nat.Coprime.pow_left l (by decide)) |>.symm
        |> (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp) h5
  · apply exact_power (r := 2*2^i*5^k*t) (by decide)
    · rw [hmi]; unfold A F; ring
    exact (by decide : Nat.Prime 7).not_dvd_mul
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide : Nat.Coprime 2 7)
        (Nat.Coprime.pow_left i (by decide))) (Nat.Coprime.pow_left k (by decide)) |>.symm
        |> (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp) h7
  · rw [hmi]
    nlinarith [Nat.mul_le_mul_left A (show t ≤ 5*A by omega)]
  · rw [hpl,← hB]
    exact Nat.mul_dvd_mul (dvd_refl _) htd
  · rw [← hB]; omega

/-- An elementary version of the prime counting input, with a loss
linear in K. No asymptotic estimate is needed. -/
lemma enough_primes {C K : ℕ} (hk : 1 ≤ K) (hc : C=3^(16*K+2)) :
    C ≤ 144*K*((Nat.primesLE C).erase 2).card := by
  have h3 : 3 ≤ C := by
    rw [hc]
    exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 3) (by omega : 1 ≤ 16*K+2)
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
      (show (C:ℝ)+1 ≤ (C:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : Real.log C ≤ (36:ℝ)*K*Real.log 2 := by
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.log_pow] at ht
    norm_num at ht
    have hh : (1:ℝ) ≤ K := by exact_mod_cast hk
    rw [hc,Nat.cast_pow,Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (K:ℝ) by positivity)]
  have haux : (C:ℝ) ≤ (C.primeCounting+2 : ℝ)*(36*K) := by
    apply le_of_mul_le_mul_right _ h2
    calc
      _ ≤ (C.primeCounting+2 : ℝ)*Real.log C := by linarith
      _ ≤ (C.primeCounting+2 : ℝ)*(36*K*Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = _ := by ring
  have hn : C ≤ (C.primeCounting+2)*(36*K) := by exact_mod_cast haux
  rw [card_erase_of_mem ht,Nat.primesLE_card_eq_primeCounting]
  calc
    C ≤ (C.primeCounting+2)*(36*K) := hn
    _ ≤ 4*(C.primeCounting-1)*(36*K) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- For each prime and each pair of labels we have constructed a
center. There are more triples than m times the number of possible
centers. Recovering the labels ensures distinct primes in the fiber. -/
theorem crowded_cover (m K : ℕ) (hk : 10368*m < K) :
    ∃ (n : ℕ) (S : Finset ℕ), 2 < n ∧ n%2=0 ∧ n < 72*3^(16*K+2) ∧ m < S.card ∧
      ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p+1 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-(p-1) ∧ n-(p-1) ≤ 10*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p-1) ∧ n+(p-1) ≤ 8*(3^j)^2) := by
  classical
  let B : ℕ := 3^(8*K+2)
  let C : ℕ := 3^(16*K+2)
  have hbc : B^2=9*C := by
    unfold B C
    rw [← pow_mul,show (8*K+2)*2=2+(16*K+2) by omega,pow_add]
    rfl
  let P := (Nat.primesLE C).erase 2
  let I := Finset.Icc 1 K
  let T := P ×ˢ (I ×ˢ I)
  have hcount : (range (8*B^2)).card*m < T.card := by
    have hpi : C ≤ 144*K*P.card := enough_primes (by omega) rfl
    have hc : 0 < C := by unfold C; positivity
    have hpos : 0 < P.card := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hpi
      omega
    have hi : I.card=K := by unfold I; rw [Nat.card_Icc]; omega
    unfold T
    rw [card_range,card_product,card_product,hi,hbc]
    calc
      _ ≤ 8*(9*(144*K*P.card))*m := by gcongr
      _ = (P.card*K)*(10368*m) := by ring
      _ < (P.card*K)*K := Nat.mul_lt_mul_of_pos_left hk (Nat.mul_pos hpos (by omega))
      _ = _ := by ring
  have hex : ∀ s ∈ T, ∃ n : ℕ, n < 8*B^2 ∧ n%2=0 ∧
      (5^s.2.1 ∣ n-(s.1-1) ∧ ¬ 5^(s.2.1+1) ∣ n-(s.1-1)) ∧
      (7^s.2.2 ∣ n-(s.1-1) ∧ ¬ 7^(s.2.2+1) ∣ n-(s.1-1)) ∧
      s.1.Prime ∧ 2 < s.1 ∧ s.1+1 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-(s.1-1) ∧ n-(s.1-1) ≤ 10*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(s.1-1) ∧ n+(s.1-1) ≤ 8*(3^j)^2) := by
    rintro ⟨p,k,l⟩ hs
    obtain ⟨hp,hkl⟩ := mem_product.mp hs
    obtain ⟨hk',hl'⟩ := mem_product.mp hkl
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk'
    obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl'
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp hp'
    have h2 := hpr.two_le
    have ho := hpr.eq_two_or_odd.resolve_left hne
    obtain ⟨n,hn,he,hm,h5,h7,ha,hb⟩ := center (K := K) (d := p-1)
      (show B=3^(8*K+2) from rfl) hk1 hk2 hl1 hl2 (by omega) (by omega)
    exact ⟨n,hn,he,h5,h7,hpr,by change 2 < p; omega,by change p+1 < n; omega,ha,hb⟩
  choose! f hf using hex
  obtain ⟨n,hn,hsize⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun s hs => mem_range.mpr (hf s hs).1) hcount
  let U := T.filter fun s => f s=n
  have hu : ∀ s ∈ U,
      n%2=0 ∧ (5^s.2.1 ∣ n-(s.1-1) ∧ ¬ 5^(s.2.1+1) ∣ n-(s.1-1)) ∧
      (7^s.2.2 ∣ n-(s.1-1) ∧ ¬ 7^(s.2.2+1) ∣ n-(s.1-1)) ∧
      s.1.Prime ∧ 2 < s.1 ∧ s.1+1 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-(s.1-1) ∧ n-(s.1-1) ≤ 10*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(s.1-1) ∧ n+(s.1-1) ≤ 8*(3^j)^2) := by
    intro s hs
    obtain ⟨ht,he⟩ := mem_filter.mp hs
    rw [← he]
    exact (hf s ht).2
  have hinj : Set.InjOn (fun s : ℕ × ℕ × ℕ => s.1) (U : Set (ℕ × ℕ × ℕ)) := by
    intro s hs t ht he
    change s.1=t.1 at he
    have h5 := (hu s hs).2.1
    have h7 := (hu s hs).2.2.1
    rw [he] at h5 h7
    exact Prod.ext he (Prod.ext (recover h5 (hu t ht).2.1) (recover h7 (hu t ht).2.2.1))
  change m < U.card at hsize
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨he,_,_,_,hp,hl,_⟩ := hu s hs
  refine ⟨n,U.image Prod.fst,by omega,he,?_,by rwa [card_image_iff.mpr hinj],?_⟩
  · have := mem_range.mp hn
    change n < 72*C
    omega
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  exact (hu t ht).2.2.2

lemma certified_pair {n p : ℕ} (hp : 2 < p) (hl : p+1 < n)
    (ha : (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-(p-1) ∧ n-(p-1) ≤ 10*A^2))
    (hb : (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p-1) ∧ n+(p-1) ≤ 8*(3^j)^2)) :
    Practical (n-(p-1)) ∧ Practical (n+(p-1)) := by
  obtain ⟨j,hj,hd,hu⟩ := hb
  exact ⟨left_cover (by omega) ha,
    by_factor (by omega) ⟨3^j,j,Or.inr ⟨hj,rfl⟩,hd,hu⟩⟩

/-- Unconditional unbounded multiplicity for the second conjecture.
One may prescribe a lower bound for all the witnessing primes and
the common even center, with an explicit upper bound on the center. -/
theorem arbitrarily_many (m L : ℕ) :
    ∃ (n : ℕ) (S : Finset ℕ), L < n ∧ 2 < n ∧ n%2=0 ∧
      n < 72*3^(16*(10368*(m+L+1)+1)+2) ∧ m < S.card ∧
      ∀ p ∈ S, p.Prime ∧ L < p ∧ 2 < p ∧ p+1 < n ∧
        Practical (n-(p-1)) ∧ Practical (n+(p-1)) := by
  obtain ⟨n,S,hn,he,hu,hs,h⟩ :=
    crowded_cover (m+L+1) (10368*(m+L+1)+1) (by omega)
  let T := S \ range (L+1)
  have ht : m < T.card := by
    have := le_card_sdiff (range (L+1)) S
    rw [card_range] at this
    unfold T
    omega
  have hp : ∀ p ∈ T, p.Prime ∧ L < p ∧ 2 < p ∧ p+1 < n ∧
      Practical (n-(p-1)) ∧ Practical (n+(p-1)) := by
    intro p hpt
    obtain ⟨hps,hpr⟩ := mem_sdiff.mp hpt
    rw [mem_range] at hpr
    obtain ⟨hp,hp',hl,ha,hb⟩ := h p hps
    exact ⟨hp,by omega,hp',hl,certified_pair hp' hl ha hb⟩
  obtain ⟨p,hp'⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨_,hl,_,hl',_⟩ := hp p hp'
  exact ⟨n,T,by omega,hn,he,hu,ht,hp⟩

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
    (hl : p+1 < n) (hs : s=4 ∨ s=6)
    (h₁ : s ∣ n-(p-1)) (h₂ : s ∣ n+(p-1))
    (ha : Practical (n-(p-1))) (hb : Practical (n+(p-1))) :
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+1 < n ∧
      (n%4=(p-1)%4 ∨ (3 ∣ n ∧ 3 ∣ p-1)) ∧
      (∀ a b : ℕ, n-(p-1) = a*b → a^2 < n-(p-1) → (b.Prime ∨ a^3 < n-(p-1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ a b : ℕ, n+(p-1) = a*b → a^2 < n+(p-1) → (b.Prime ∨ a^3 < n+(p-1)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)) := by
  refine ⟨p,hp,hp',hl,?_,(practical_iff _ (by omega)).mp ha,
    (practical_iff _ (by omega)).mp hb⟩
  rcases hs with rfl|rfl
  · left; omega
  · right; constructor <;> omega

/-- Centers away from multiples of three require two multiples of four.
The additional exclusion removes the family in crowded_cover. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n%2=0 → ¬ 3 ∣ n →
    ¬ ((n-1).Prime ∧ (n+1).Prime) → ¬ ((n-1).Prime ∧ Practical (2*n-2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ p<n ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n-(p-1) ∧ n-(p-1) ≤ 8*D^2) ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n+(p-1) ∧ n+(p-1) ≤ 8*D^2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+1 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-(p-1) ∧ n-(p-1) ≤ 10*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p-1) ∧ n+(p-1) ≤ 8*(3^j)^2)) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+1 < n ∧
      4 ∣ n-(p-1) ∧ 4 ∣ n+(p-1) ∧
      (∀ a b : ℕ, n-(p-1)=a*b → 4 ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1) ∧
      (∀ a b : ℕ, n+(p-1)=a*b → 4 ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1)

/-- At multiples of three either common factor is allowed. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n%2=0 → 3 ∣ n →
    ¬ ((n-1).Prime ∧ (n+1).Prime) → ¬ ((n-1).Prime ∧ Practical (2*n-2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ p<n ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n-(p-1) ∧ n-(p-1) ≤ 8*D^2) ∧
      (∃ D i : ℕ, (D=2^i ∨ (0 < i ∧ D=3^i)) ∧ 2*D ∣ n+(p-1) ∧ n+(p-1) ≤ 8*D^2)) →
    ¬ (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+1 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-(p-1) ∧ n-(p-1) ≤ 10*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p-1) ∧ n+(p-1) ≤ 8*(3^j)^2)) →
    ∃ p s : ℕ, p.Prime ∧ 2 < p ∧ p+1 < n ∧ (s=4 ∨ s=6) ∧
      s ∣ n-(p-1) ∧ s ∣ n+(p-1) ∧
      (∀ a b : ℕ, n-(p-1)=a*b → s ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1) ∧
      (∀ a b : ℕ, n+(p-1)=a*b → s ∣ a → a.Coprime b → 1 < b → a+1 < b.minFac →
      (b.Prime ∨ ((∑ d ∈ a.divisors,d)+1)^2 < b) → b.minFac ≤ (∑ d ∈ a.divisors,d)+1)

theorem main : H1 → H2 → OMA.R_oeis_a261653_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn ho he ht hu
  by_cases hc : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p+1 < n ∧
      (∃ A i F : ℕ, A=2^i*F ∧ F ≤ 2^i ∧ 280 ∣ 2*A ∧
      2*A ∣ n-(p-1) ∧ n-(p-1) ≤ 10*A^2) ∧
      (∃ j : ℕ, 0 < j ∧ 2*3^j ∣ n+(p-1) ∧ n+(p-1) ≤ 8*(3^j)^2)
  · obtain ⟨p,hp,hp',hl,ha,hb⟩ := hc
    obtain ⟨hx,hy⟩ := certified_pair hp' hl ha hb
    obtain ⟨A,i,F,_,_,h280,hd,_⟩ := ha
    have h4 := ((by decide : 4 ∣ (280:ℕ)).trans h280).trans hd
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

theorem exact_reduction : OMA.R_oeis_a261653_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun ⟨h₁,h₂⟩ => OMA.R_oeis_a261653_R1_H2_R1_H2_R1.main h₁ h₂⟩
  intro h
  constructor
  · intro n hn ho hm he ht hu _
    obtain ⟨p,hp,hp',hl,hr,ha,hb⟩ := h n hn ho he ht hu
    have hd : 4 ∣ n-(p-1) := by omega
    have hf : 4 ∣ n+(p-1) := by omega
    exact ⟨p,hp,hp',hl,hd,hf,
      (restricted_test (by omega) (Or.inl rfl) hd).mp ((practical_iff _ (by omega)).mpr ha),
      (restricted_test (by omega) (Or.inl rfl) hf).mp ((practical_iff _ (by omega)).mpr hb)⟩
  · intro n hn ho hm he ht hu _
    obtain ⟨p,hp,hp',hl,hr,ha,hb⟩ := h n hn ho he ht hu
    have hpo := hp.eq_two_or_odd
    have hs : ∃ s : ℕ, (s=4 ∨ s=6) ∧ s ∣ n-(p-1) ∧ s ∣ n+(p-1) := by
      rcases hr with hh|hh
      · exact ⟨4,Or.inl rfl,by omega,by omega⟩
      · exact ⟨6,Or.inr rfl,by omega,by omega⟩
    obtain ⟨s,hs,hd,hf⟩ := hs
    exact ⟨p,s,hp,hp',hl,hs,hd,hf,
      (restricted_test (by omega) hs hd).mp ((practical_iff _ (by omega)).mpr ha),
      (restricted_test (by omega) hs hf).mp ((practical_iff _ (by omega)).mpr hb)⟩

end OMA.R_oeis_a261653_R1_H2_R1_H2_R1
