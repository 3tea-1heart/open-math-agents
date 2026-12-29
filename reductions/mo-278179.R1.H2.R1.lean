import OMAReductions.R_mo_278179_R1

-- Reduction mo-278179.R1.H2.R1 of step mo-278179.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_278179_R1_H2_R1

open ArithmeticFunction
open OMA.R_mo_278179_R1 (sigma_perfect sigma_le_two_mul)

/-!
Absorb q^(k-1) into x, so d = 2x - σ(x) is a divisor of x, and put D = x/d.
Then 2D - 1 is either an external prime or p σ(P) for a full prime-power
block P of x. Both questions below concern only odd deficient-perfect numbers.
The compactness argument proves the bounded-support case for every threshold.
In the prime case, b contains the prime powers outside d. Their contribution
σ(b) is removed exactly. In the other case d^5 ≤ D^9 is settled here.
-/

/-- Prime reduced numerator. Control only the residual common divisor j
on the part supported on d, after removing the full contribution of b. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ u b j : ℕ,
    let d := j * sigma 1 b
    let T := 2 * (u*b) - 1
    Odd (u*d*b) → Nat.Coprime (u*d) b → (∀ p ∈ u.primeFactors, p ∣ d) →
    Nat.Prime T → Nat.Coprime T (u*d*b) → sigma 1 (u*d) = T*j →
    K < (u*d*b).primeFactors.card → K < j → j ≤ K*u

/-- Composite reduced numerator. Test only primes already dividing the
integer, using their exact powers, in the range of large deficiency. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ D d : ℕ, Odd (D*d) → sigma 1 (D*d) + d = 2*(D*d) →
    K < (D*d).primeFactors.card → D^9 < d^5 →
    ∀ p ∈ (D*d).primeFactors, p * sigma 1 (p ^ ((D*d).factorization p)) + 1 = 2*D →
      p*d ≤ K * D^2

lemma component {q k n : ℕ} (hq : Nat.Prime q) (hq4 : q % 4 = 1) (hk4 : (k+1) % 4 = 1)
    (hc : Nat.Coprime q n)
    (hp : Nat.Perfect (q ^ (k + 1) * n ^ 2)) :
    ∃ D g : ℕ, 0 < D ∧ 0 < g ∧
      sigma 1 (q ^ (k + 1)) = 2 * D ∧ D ≤ q ^ (k + 1) ∧
      n ^ 2 = D * g ∧ sigma 1 (n ^ 2) = q ^ (k + 1) * g ∧
      sigma 1 ((q ^ k) * n ^ 2) + q ^ k * g = 2 * (q ^ k * n ^ 2) := by
  have he := sigma_perfect hp
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left _).pow_right _)] at he
  have hr : sigma 1 (q ^ (k + 1)) = q * sigma 1 (q ^ k) + 1 := by
    rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_comm]
  have hcq : Nat.Coprime (q ^ (k + 1)) (sigma 1 (q ^ (k + 1))) := by
    rw [hr]
    apply Nat.Coprime.pow_left
    rw [mul_comm, Nat.coprime_mul_right_add_right]
    simp
  have hA : q ^ (k + 1) ∣ sigma 1 (n ^ 2) :=
    hcq.dvd_of_dvd_mul_left (by rw [he]; exact ⟨2 * n ^ 2, by ring⟩)
  obtain ⟨g, hg⟩ := hA
  rw [hg] at he
  have hx : sigma 1 (q ^ (k + 1)) * g = 2 * n ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos (k+1))
    linear_combination (norm := ring) he
  have hn : 0 < n ^ 2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp.2.ne')
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hx; omega)
  have hdvd : 2 ∣ sigma 1 (q ^ (k + 1)) := by
    rw [sigma_one_apply_prime_pow hq, ← Nat.modEq_zero_iff_dvd]
    have h1 : q ≡ 1 [MOD 2] := by show q % 2 = 1 % 2; omega
    have h₂ : ∑ i ∈ Finset.range (k+1+1), q ^ i ≡
        ∑ _i ∈ Finset.range (k+1+1), (1 : ℕ) [MOD 2] := by
      apply Nat.ModEq.sum
      intro i _
      simpa using h1.pow i
    apply h₂.trans
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
    show (k+1+1) % 2 = 0 % 2
    omega
  obtain ⟨D,hD⟩ := hdvd
  have hle := sigma_le_two_mul hp (dvd_mul_right (q ^ (k + 1)) (n ^ 2))
  rw [hD,mul_assoc] at hx
  have hng : n ^ 2 = D * g := by omega
  have hD0 : 0 < D := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hng ▸ hn.ne'))
  refine ⟨D,g,hD0,hg0,hD,by omega,hng,hg,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left _).pow_right _), hg]
  rw [← mul_assoc, ← hD, hr] at hx
  rw [pow_succ]
  linear_combination (norm := ring) q ^ k * hx

open Filter Topology

lemma escape (U : Ultrafilter ℕ) (v : ℕ → ℕ) :
    (∃ c, ∀ᶠ i in (U : Filter ℕ), v i = c) ∨ Tendsto v (U : Filter ℕ) atTop := by
  classical
  apply or_iff_not_imp_left.mpr
  intro h
  rw [tendsto_atTop]
  intro b
  induction b with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ b ih =>
    have h' : ∀ᶠ i in (U : Filter ℕ), v i = b ∨ b + 1 ≤ v i :=
      ih.mono fun i hi => by omega
    exact (Ultrafilter.eventually_or.mp h').resolve_left (fun he => h ⟨b,he⟩)

lemma geom {p e : ℕ} (hp : Nat.Prime p) :
    (sigma 1 (p ^ e) : ℝ) / (p ^ e : ℕ) =
      1 + (1 - 1 / (p ^ e : ℕ)) / ((p : ℝ) - 1) := by
  have hn : (p - 1) * sigma 1 (p ^ e) + 1 = p * p ^ e := by
    rw [sigma_one_apply_prime_pow hp, mul_comm, Nat.geomSum_eq hp.two_le,
        Nat.div_mul_cancel (by simpa using Nat.sub_dvd_pow_sub_pow p 1 (e + 1)),
        pow_succ', Nat.sub_add_cancel (by have := hp.pos; exact Nat.mul_pos this (pow_pos this e))]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : 0 < p := hp.pos
  have hh : ((p : ℝ) - 1) * (sigma 1 (p ^ e) : ℝ) + 1 = (p : ℝ) * (p ^ e : ℕ) := by
    have hm := congrArg (Nat.cast : ℕ → ℝ) hn
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_mul] at hm
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  linarith

lemma oneBlock (U : Ultrafilter ℕ) (p f : ℕ → ℕ)
    (hf : ∀ᶠ i in (U : Filter ℕ), (p i).Prime ∧ Odd (p i) ∧ 1 < f i ∧ Odd (f i) ∧
      Odd (sigma 1 (f i)) ∧ (∃ e, f i = p i ^ e)) :
    (∃ a b c : ℕ, Odd a ∧ 0 < b ∧
       Tendsto (fun i => (sigma 1 (f i) : ℝ) / f i) (U : Filter ℕ) (𝓝 ((a : ℝ) / b)) ∧
       (Odd b → ∀ᶠ i in (U : Filter ℕ), (a : ℝ) / b ≤ (sigma 1 (f i) : ℝ) / f i ∧
         ((a : ℝ) / b = (sigma 1 (f i) : ℝ) / f i → f i ≤ c))) := by
  have hg : ∀ᶠ i in (U : Filter ℕ),
      (sigma 1 (f i) : ℝ) / f i = 1 + (1 - 1 / (f i : ℝ)) / ((p i : ℝ) - 1) := by
    filter_upwards [hf] with i hi
    obtain ⟨e,he⟩ := hi.2.2.2.2.2
    rw [he,geom hi.1]
  rcases escape U f with ⟨d,hd⟩ | hinf
  · have hg' := (hf.and hd).exists
    obtain ⟨i,hi,hid⟩ := hg'
    subst d
    refine ⟨sigma 1 (f i), f i, f i, hi.2.2.2.2.1, by have := hi.2.2.1; omega, ?_, ?_⟩
    · exact EventuallyEq.tendsto (hd.mono fun j h => by simp only [h])
    · intro _
      filter_upwards [hd] with j hj
      simp [hj]
  have hx : Tendsto (fun i => 1 - 1 / (f i : ℝ)) (U : Filter ℕ) (𝓝 1) := by
    have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hinf
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hl.const_div_atTop 1)
  rcases escape U p with ⟨r,hr⟩ | hr
  · obtain ⟨i,hi,hir⟩ := (hf.and hr).exists
    have hodd : Odd r := hir ▸ hi.2.1
    have hp : 1 < r := hir ▸ hi.1.one_lt
    have hpR : (1 : ℝ) < r := by exact_mod_cast hp
    refine ⟨r,r-1,0,hodd,by omega,?_,?_⟩
    · have hy := (tendsto_const_nhds (x := (1:ℝ))).add
        (hx.div_const ((r:ℝ) - 1))
      rw [Nat.cast_sub hp.le,Nat.cast_one,show (r:ℝ) / (r - 1) =
        1 + 1 / (r - 1) from by
          have : (r:ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring]
      apply hy.congr'
      filter_upwards [hg,hr] with j hj hjr
      rw [hj,hjr]
    · intro h
      rw [Nat.odd_iff] at h hodd
      omega
  · refine ⟨1,1,0,odd_one,by decide,?_,?_⟩
    · have hr' : Tendsto (fun i => (p i : ℝ) - 1) (U : Filter ℕ) atTop := by
        apply tendsto_atTop.mpr
        intro b
        have hs := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hr
        filter_upwards [tendsto_atTop.mp hs (b+1)] with i hi
        exact le_sub_iff_add_le.mpr hi
      have hy := (tendsto_const_nhds (x := (1:ℝ))).add (hx.mul (hr'.const_div_atTop 1))
      simp only [mul_zero,add_zero,mul_one_div] at hy
      simp only [Nat.cast_one,div_one]
      exact hy.congr' (hg.mono fun _ h => h.symm)
    · intro _
      filter_upwards [hf,hg] with i hi hgi
      have hpR : (1 : ℝ) < p i := by exact_mod_cast hi.1.one_lt
      have hfR : (1 : ℝ) < f i := by exact_mod_cast hi.2.2.1
      have hl : (1 : ℝ) / f i < 1 := (div_lt_one (by linarith : (0 : ℝ) < f i)).mpr hfR
      have ht : 0 < (1 - 1 / (f i : ℝ)) / ((p i : ℝ) - 1) :=
        div_pos (sub_pos.mpr hl) (sub_pos.mpr hpR)
      rw [hgi,Nat.cast_one,div_one]
      exact ⟨by linarith,fun he => by linarith⟩

lemma combineBlocks (U : Ultrafilter ℕ) (f g h : ℕ → ℕ)
    (he : ∀ᶠ i in (U : Filter ℕ), g i * h i = f i ∧ Nat.Coprime (g i) (h i))
    (hu : (∃ a b c : ℕ, Odd a ∧ 0 < b ∧
       Tendsto (fun i => (sigma 1 (g i) : ℝ) / g i) (U : Filter ℕ) (𝓝 ((a : ℝ) / b)) ∧
       (Odd b → ∀ᶠ i in (U : Filter ℕ), (a : ℝ) / b ≤ (sigma 1 (g i) : ℝ) / g i ∧
         ((a : ℝ) / b = (sigma 1 (g i) : ℝ) / g i → g i ≤ c))))
    (hv : (∃ a b c : ℕ, Odd a ∧ 0 < b ∧
       Tendsto (fun i => (sigma 1 (h i) : ℝ) / h i) (U : Filter ℕ) (𝓝 ((a : ℝ) / b)) ∧
       (Odd b → ∀ᶠ i in (U : Filter ℕ), (a : ℝ) / b ≤ (sigma 1 (h i) : ℝ) / h i ∧
         ((a : ℝ) / b = (sigma 1 (h i) : ℝ) / h i → h i ≤ c)))) :
    (∃ a b c : ℕ, Odd a ∧ 0 < b ∧
       Tendsto (fun i => (sigma 1 (f i) : ℝ) / f i) (U : Filter ℕ) (𝓝 ((a : ℝ) / b)) ∧
       (Odd b → ∀ᶠ i in (U : Filter ℕ), (a : ℝ) / b ≤ (sigma 1 (f i) : ℝ) / f i ∧
         ((a : ℝ) / b = (sigma 1 (f i) : ℝ) / f i → f i ≤ c))) := by
  obtain ⟨a,b,c,ha,hb,hg,hgb⟩ := hu
  obtain ⟨d,e,t,hd,he',hh,hhe⟩ := hv
  have hx : ∀ᶠ i in (U : Filter ℕ), (sigma 1 (f i) : ℝ) / f i =
      ((sigma 1 (g i) : ℝ) / g i) * ((sigma 1 (h i) : ℝ) / h i) := by
    filter_upwards [he] with i hi
    rw [← hi.1,isMultiplicative_sigma.map_mul_of_coprime hi.2,
      Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
  refine ⟨a*d,b*e,c*t,ha.mul hd,Nat.mul_pos hb he',?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm]
    exact (hg.mul hh).congr' (hx.mono fun _ h => h.symm)
  intro ho
  have ho₁ := hgb (ho.of_dvd_nat (dvd_mul_right b e))
  have ho₂ := hhe (ho.of_dvd_nat (dvd_mul_left e b))
  have hpa : (0:ℝ) < (a:ℝ)/b := by have := ha.pos; positivity
  have hpd : (0:ℝ) < (d:ℝ)/e := by have := hd.pos; positivity
  filter_upwards [he,hx,ho₁,ho₂] with i hi hxi hui hvi
  rw [hxi,Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm]
  refine ⟨mul_le_mul hui.1 hvi.1 hpd.le (hpa.le.trans hui.1),?_⟩
  intro heq
  rw [← hi.1]
  apply Nat.mul_le_mul
  · apply hui.2
    exact hui.1.eq_or_lt.resolve_right (fun hl =>
      ((mul_lt_mul_of_pos_right hl hpd).trans_le (mul_le_mul_of_nonneg_left hvi.1 (hpa.le.trans hui.1))).ne heq)
  · apply hvi.2
    exact hvi.1.eq_or_lt.resolve_right (fun hl =>
      ((mul_lt_mul_of_pos_left hl hpa).trans_le (mul_le_mul_of_nonneg_right hui.1 (hpd.le.trans hvi.1))).ne heq)

/-- For bounded support, a limit has odd numerator. With odd denominator the
finite ratios approach it from above, and equality bounds the argument. -/
lemma classify (U : Ultrafilter ℕ) (f : ℕ → ℕ) (t : ℕ)
    (hf : ∀ᶠ i in (U : Filter ℕ), Odd (f i) ∧ Odd (sigma 1 (f i)) ∧
      (f i).primeFactors.card ≤ t) :
    (∃ a b c : ℕ, Odd a ∧ 0 < b ∧
       Tendsto (fun i => (sigma 1 (f i) : ℝ) / f i) (U : Filter ℕ) (𝓝 ((a : ℝ) / b)) ∧
       (Odd b → ∀ᶠ i in (U : Filter ℕ), (a : ℝ) / b ≤ (sigma 1 (f i) : ℝ) / f i ∧
         ((a : ℝ) / b = (sigma 1 (f i) : ℝ) / f i → f i ≤ c))) := by
  induction t using Nat.strong_induction_on generalizing f with
  | h t ih =>
    have hem : ∀ᶠ i in (U : Filter ℕ), f i = 1 ∨ f i ≠ 1 := Eventually.of_forall fun _ => em _
    rcases Ultrafilter.eventually_or.mp hem with h1 | h1
    · refine ⟨1,1,1,odd_one,by decide,?_,?_⟩
      · exact EventuallyEq.tendsto (h1.mono fun i hi => by simp [hi])
      · intro _
        filter_upwards [h1] with i hi
        simp [hi]
    let p := fun i => (f i).minFac
    let g := fun i => (p i) ^ ((f i).factorization (p i))
    let h := fun i => f i / g i
    have hh : ∀ᶠ i in (U : Filter ℕ),
        (g i * h i = f i ∧ Nat.Coprime (g i) (h i)) ∧
        ((p i).Prime ∧ Odd (p i) ∧ 1 < g i ∧ Odd (g i) ∧
          Odd (sigma 1 (g i)) ∧ (∃ e, g i = p i ^ e)) ∧
        (Odd (h i) ∧ Odd (sigma 1 (h i)) ∧ (h i).primeFactors.card < t) := by
      filter_upwards [hf,h1] with i hi hi1
      have hp : (p i).Prime := Nat.minFac_prime hi1
      have hd : p i ∣ f i := Nat.minFac_dvd _
      have hi0 := hi.1.pos.ne'
      have hm : p i ∈ (f i).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hi0⟩
      have hne : (f i).factorization (p i) ≠ 0 := by
        rwa [← Finsupp.mem_support_iff,Nat.support_factorization]
      have hx : g i * h i = f i := Nat.ordProj_mul_ordCompl_eq_self (f i) (p i)
      have hc : (p i).Coprime (h i) := Nat.coprime_ordCompl hp hi0
      have hc' : (g i).Coprime (h i) := hc.pow_left _
      have ho := hi.1
      have hs := hi.2.1
      rw [← hx,Nat.odd_mul] at ho
      rw [← hx,isMultiplicative_sigma.map_mul_of_coprime hc',Nat.odd_mul] at hs
      refine ⟨⟨hx,hc'⟩,⟨hp,hi.1.of_dvd_nat hd,Nat.one_lt_pow hne hp.one_lt,ho.1,
        hs.1,⟨_,rfl⟩⟩,ho.2,hs.2,?_⟩
      apply lt_of_lt_of_le _ hi.2.2
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono (Dvd.intro_left _ hx) hi0,?_⟩
      intro hsub
      exact hp.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mem_primeFactors (hsub hm))
    have ht : 0 < t := by
      obtain ⟨i,hi⟩ := hh.exists
      exact Nat.zero_lt_of_lt hi.2.2.2.2
    apply combineBlocks U f g h (hh.mono fun _ hi => hi.1)
    · exact oneBlock U p g (hh.mono fun _ hi => hi.2.1)
    · apply ih (t-1) (by omega) h
      exact hh.mono fun _ hi => ⟨hi.2.2.1,hi.2.2.2.1,Nat.le_sub_one_of_lt hi.2.2.2.2⟩

/-- An odd deficient-perfect integer with at most t distinct prime
divisors is bounded in terms of t alone. -/
lemma bounded (t : ℕ) : ∃ C : ℕ, ∀ x D d : ℕ,
    Odd x → x.primeFactors.card ≤ t → x = D*d → sigma 1 x + d = 2*x → x ≤ C := by
  by_contra! h
  choose f D d hodd hcard hden hdef hlarge using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hg (i : ℕ) : Odd (D i) ∧ Odd (d i) := Nat.odd_mul.mp (hden i ▸ hodd i)
  have hs (i : ℕ) : Odd (sigma 1 (f i)) := by
    have hd := (hg i).2
    have hx := hdef i
    rw [Nat.odd_iff] at hd ⊢
    omega
  obtain ⟨a,b,c,ha,hb,hlim,hbnd⟩ := classify U f t
    (Eventually.of_forall fun i => ⟨hodd i,hs i,hcard i⟩)
  have hi (i : ℕ) : (sigma 1 (f i) : ℝ) / f i = 2 - 1 / (D i : ℝ) := by
    have h1 := (hodd i).pos
    have h2 := (hg i).1.pos
    have he : (sigma 1 (f i) : ℝ) + d i = 2 * f i := by exact_mod_cast hdef i
    have hm : (f i : ℝ) = D i * d i := by exact_mod_cast hden i
    field_simp
    nlinarith [congrArg (fun z : ℝ => (D i : ℝ) * z) he]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rcases escape U D with ⟨m,hm⟩ | hinf
  · obtain ⟨i,hi'⟩ := hm.exists
    have hmo : Odd m := hi' ▸ (hg i).1
    have hmp : (0 : ℝ) < m := by exact_mod_cast hmo.pos
    have hlim' : (a : ℝ)/b = 2 - 1/(m : ℝ) := tendsto_nhds_unique hlim
      (EventuallyEq.tendsto (hm.mono fun j hj => by dsimp only; rw [hi j,hj]))
    have hmull : a*m + b = 2*b*m := by
      have hre : (a : ℝ)*m + b = 2*b*m := by
        field_simp at hlim'
        linarith
      exact_mod_cast hre
    have hbo : Odd b := by
      have ham := ha.mul hmo
      rw [Nat.odd_iff] at ham ⊢
      rw [mul_assoc] at hmull
      omega
    have hc : ∀ᶠ i in (U : Filter ℕ), c ≤ i :=
      (eventually_ge_atTop c).filter_mono (Ultrafilter.of_le atTop)
    obtain ⟨j,hj,hc',hbc⟩ := (hm.and (hc.and (hbnd hbo))).exists
    have hj' := hbc.2 (by rw [hi j,hj,hlim'])
    exact (hlarge j).not_ge (hj'.trans hc')
  · have hd := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hinf).const_div_atTop 1
    have ht := (tendsto_const_nhds (x := (2:ℝ))).sub hd
    rw [sub_zero] at ht
    have he : (a : ℝ) / b = 2 := tendsto_nhds_unique hlim
      (ht.congr' (Eventually.of_forall fun i => (hi i).symm))
    have hn : a = 2 * b := by exact_mod_cast (div_eq_iff hb'.ne').mp he
    rw [Nat.odd_iff] at ha
    omega

/-- A coprime factorization a b with d dividing a. Only gcd(d, σ(a))
can come from a. Every other factor of d has to come from σ(b). -/
lemma cutBound {a b d : ℕ} (hx : 0 < a*b)
    (hs : sigma 1 (a*b) + d = 2*(a*b)) (hc : Nat.Coprime a b) (ha : d ∣ a) :
    d ≤ 2 * (Nat.gcd d (sigma 1 a)) * b := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by
    intro he
    obtain ⟨t,ht⟩ := ha
    rw [ht,he,zero_mul,zero_mul] at hx
    omega)
  have hb : sigma 1 b ≤ 2 * b := by
    have h := OMA.R_mo_278179_R1.sigma_dvd_mul_le hx.ne' (dvd_mul_left b a)
    apply Nat.le_of_mul_le_mul_right _ hx
    exact h.trans (by nlinarith [Nat.mul_le_mul_right b (show sigma 1 (a*b) ≤ 2*(a*b) by omega)])
  have hs' : 0 < sigma 1 (a*b) := by
    have hle := Nat.le_of_dvd hx (ha.trans (dvd_mul_right a b))
    omega
  have hdv : d ∣ sigma 1 (a*b) := by
    rw [show sigma 1 (a*b) = 2*(a*b) - d by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (ha.trans (dvd_mul_right a b)) 2) (dvd_refl _)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at hdv hs'
  have hg := Nat.gcd_pos_of_pos_left (sigma 1 a) hd
  have hb0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs'.ne')
  calc d ≤ d.gcd (sigma 1 a) * sigma 1 b :=
        Nat.le_of_dvd (Nat.mul_pos hg hb0) (Nat.dvd_gcd_mul_iff_dvd_mul.mpr hdv)
    _ ≤ d.gcd (sigma 1 a) * (2*b) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

/-- Put all primes shared with d on the left, with their full multiplicities. -/
lemma separate (D d : ℕ) (hD : 0 < D) :
    ∃ u b : ℕ, D = u*b ∧ Nat.Coprime (u*d) b ∧ ∀ p ∈ u.primeFactors, p ∣ d := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases hc : D.Coprime d
    · exact ⟨1,D,by simp,by simpa using hc.symm,by simp⟩
    obtain ⟨p,hp,⟨m,hm⟩,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hm0 : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hm ▸ hD.ne'))
    have hml : m < D := by rw [hm]; nlinarith [hp.two_le]
    obtain ⟨u,b,hu,hc',hs⟩ := ih m hml hm0
    refine ⟨p*u,b,by rw [hm,hu,mul_assoc],?_,?_⟩
    · rw [mul_assoc]
      exact (Nat.Coprime.of_dvd_left (hd.trans (dvd_mul_left d u)) hc').mul_left hc'
    · intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      rcases hrp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with h | h
      · exact h.trans hd
      · exact hs r (Nat.mem_primeFactors.mpr ⟨hrp,h,left_ne_zero_of_mul (hu ▸ hm0.ne')⟩)

/-- Only the part supported on d can supply the prime numerator. -/
lemma supply {a b d T : ℕ} (ht : T.Prime) (hd : 1 < d) (ha : d ∣ a)
    (ha0 : 0 < a) (he : sigma 1 a * sigma 1 b = T*d) :
    ∃ j : ℕ, sigma 1 a = T*j ∧ d = j*sigma 1 b := by
  have hle := Nat.le_of_dvd ha0 ha
  have hlt : d < sigma 1 a := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h1 : 1 ∈ a.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩
    have hs := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h1
    omega
  have ht' : T ∣ sigma 1 a := by
    rcases ht.dvd_mul.mp (show T ∣ sigma 1 a * sigma 1 b by rw [he]; exact dvd_mul_right _ _) with h|h
    · exact h
    obtain ⟨z,hz⟩ := h
    have h' : d = sigma 1 a * z := by
      apply Nat.eq_of_mul_eq_mul_left ht.pos
      rw [← he,hz]; ring
    exact (hlt.not_ge (Nat.le_of_dvd (by omega : 0 < d) ⟨z,h'⟩)).elim
  obtain ⟨j,hj⟩ := ht'
  refine ⟨j,hj,Nat.eq_of_mul_eq_mul_left ht.pos ?_⟩
  rw [← he,hj,mul_assoc]

/-- A nontrivial absorbed block P contains at least q^4. Thus D^4 ≤ P^5,
which gives the desired estimate outright below the threshold d^5 = D^9. -/
lemma highPower {q P D g : ℕ} (hp : 0 < P) (hu : q ^ 4 ≤ P) (hd : D ≤ q * P)
    (hb : (P*g)^5 ≤ D^9) : g ≤ D := by
  have he : D^4 ≤ P^5 := calc
    D^4 ≤ (q*P)^4 := Nat.pow_le_pow_left hd 4
    _ = q^4 * P^4 := mul_pow q P 4
    _ ≤ P*P^4 := Nat.mul_le_mul_right _ hu
    _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 5)
  rw [← mul_pow]
  exact hb.trans ((show D ^ 9 = D^4 * D^5 by ring).le.trans (Nat.mul_le_mul_right (D^5) he))

lemma mark {q n k D : ℕ} (hq : Nat.Prime q) (hn : 0 < n)
    (hc : Nat.Coprime q n) (hd : sigma 1 (q^(k+1)) = 2*D) :
    q * sigma 1 (q ^ ((q ^ k * n ^ 2).factorization q)) + 1 = 2*D := by
  have hk : (q ^ k * n ^ 2).factorization q = k := by
    rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp (hc.pow_right 2)),
      Nat.factorization_pow, Finsupp.smul_apply, hq.factorization_self]
    simp
  symm
  rw [hk,← hd,sigma_one_apply_prime_pow hq,sigma_one_apply_prime_pow hq,
    Finset.sum_range_succ',Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma liftBound {q P D g K : ℕ} (hp : 0 < P) (hq : 0 < q)
    (hd : D ≤ q*P) (hb : q*(P*g) ≤ K*D^2) : g ≤ K*D := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hq hp)
  calc q*P*g = q*(P*g) := mul_assoc _ _ _
    _ ≤ K*D^2 := hb
    _ = D*(K*D) := by ring
    _ ≤ q*P*(K*D) := Nat.mul_le_mul_right _ hd

lemma primeCase {K D d : ℕ}
    (hK : ∀ u b j : ℕ,
    let d := j * sigma 1 b
    let T := 2 * (u*b) - 1
    Odd (u*d*b) → Nat.Coprime (u*d) b → (∀ p ∈ u.primeFactors, p ∣ d) →
    Nat.Prime T → Nat.Coprime T (u*d*b) → sigma 1 (u*d) = T*j →
    K < (u*d*b).primeFactors.card → K < j → j ≤ K*u)
    (ho : Odd (D*d)) (hs : sigma 1 (D*d) + d = 2*(D*d))
    (hp : Nat.Prime (2*D-1)) (hc : Nat.Coprime (2*D-1) (D*d))
    (ht : K < (D*d).primeFactors.card) : d ≤ (2*K+1)*D := by
  have hD := (Nat.odd_mul.mp ho).1.pos
  by_cases hd : d ≤ 1
  · exact (hd.trans hD).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨u,b,hu,hc',hu'⟩ := separate D d hD
  have hx : u*d*b = D*d := by rw [hu]; ring
  have hu0 : 0 < u := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hu ▸ hD.ne'))
  have hae : sigma 1 (u*d) * sigma 1 b = (2*D-1)*d := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc',hx]
    have h' : (2*D-1).succ = 2*D := by omega
    apply Nat.add_right_cancel (m := d)
    rw [hs,← Nat.succ_mul, h',mul_assoc]
  obtain ⟨j,hj,hdj⟩ := supply hp (by omega : 1 < d) (dvd_mul_left d u)
    (Nat.mul_pos hu0 (by omega)) hae
  have hj0 : 0 < j := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdj ▸ (by omega : d ≠ 0)))
  have hg : Nat.gcd d (sigma 1 (u*d)) ≤ j := by
    have hcd := hc.symm.of_dvd_left (dvd_mul_left d D)
    have hcg := hcd.of_dvd_left (Nat.gcd_dvd_left d (sigma 1 (u*d)))
    apply Nat.le_of_dvd hj0
    exact hcg.dvd_of_dvd_mul_left (by rw [← hj]; exact Nat.gcd_dvd_right _ _)
  rw [← hx] at ho ht hc hs
  have hju : j ≤ K*u := by
    by_cases hsmall : j ≤ K
    · exact hsmall.trans (Nat.le_mul_of_pos_right _ hu0)
    rw [hu] at hp hc hj
    subst d
    exact hK u b j ho hc' hu' hp hc hj ht (by omega)
  have hcut := cutBound ho.pos hs hc' (dvd_mul_left d u)
  calc d ≤ 2 * Nat.gcd d (sigma 1 (u*d)) * b := hcut
    _ ≤ 2 * (K*u) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left _ (hg.trans hju))
    _ = 2*K*D := by rw [hu]; ring
    _ ≤ _ := Nat.mul_le_mul_right D (by omega)

theorem main : H1 → H2 → OMA.R_mo_278179_R1.H2 := by
  rintro ⟨K,hK⟩ ⟨L,hL⟩
  obtain ⟨C,hC⟩ := bounded (K+L)
  let M := C + 2*K + L + 1
  refine ⟨(M : ℝ), ?_⟩
  intro q k n hq hq4 hk4 hn hc ho hp
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨D,g,hD,hg,hs,hle,hng,_,hdef⟩ := component hq hq4 hk4 hc hp
    have hx : q^k * n^2 = D*(q^k*g) := by rw [hng]; ring
    have hodd : Odd (q^k * n^2) := by
      rw [pow_succ',mul_assoc] at ho
      exact ho.of_dvd_nat (dvd_mul_left _ _)
    suffices hb : n ≤ M * q^(k+1) by exact_mod_cast hb
    by_cases ht : (q^k * n^2).primeFactors.card ≤ K+L
    · have hb := hC _ _ _ hodd ht hx hdef
      have hl : n ≤ C := (Nat.le_self_pow two_ne_zero n).trans
        ((Nat.le_mul_of_pos_left _ (pow_pos hq.pos k)).trans hb)
      exact (hl.trans (show C ≤ M by unfold M; omega)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
    have hm := mark hq hn hc hs
    have hgd : g ≤ M * D := by
      by_cases hk : k = 0
      · subst k
        simp only [pow_zero, one_mul] at hodd ht hdef
        have hqD : 2*D-1 = q := by
          have hs' := sigma_one_apply_prime_pow (p := q) (i := 1) hq
          simp [Finset.sum_range_succ] at hs' hs
          omega
        rw [hng] at hodd ht hdef
        have hc' : q.Coprime (D*g) := hng ▸ hc.pow_right 2
        have hb := primeCase (D := D) (d := g) hK hodd hdef
          (by rwa [hqD]) (by rwa [hqD]) (by omega)
        exact hb.trans (Nat.mul_le_mul_right D (by unfold M; omega))
      · have hk' : 4 ≤ k := by omega
        rw [pow_succ] at hle
        rw [mul_comm] at hle
        have hp0 := pow_pos hq.pos k
        by_cases hsmall : (q^k*g)^5 ≤ D^9
        · have h' := highPower hp0 (Nat.pow_le_pow_right hq.pos hk') hle hsmall
          exact h'.trans (Nat.le_mul_of_pos_left D (by unfold M; omega))
        have hmem : q ∈ (q^k*n^2).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self q hk).trans (dvd_mul_right _ _),hodd.pos.ne'⟩
        rw [hx] at hodd hdef ht hm hmem
        have h' := hL D (q^k*g) hodd hdef (by omega) (by omega) q hmem hm
        exact (liftBound hp0 hq.pos hle h').trans
          (Nat.mul_le_mul_right D (by unfold M; omega))
    apply (Nat.pow_le_pow_iff_left two_ne_zero).mp
    calc n^2 = D*g := hng
      _ ≤ D*(M*D) := Nat.mul_le_mul_left D hgd
      _ = M*D^2 := by ring
      _ ≤ M^2 * (q^(k+1))^2 :=
        Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_left hle 2)
      _ = _ := (mul_pow _ _ _).symm

end OMA.R_mo_278179_R1_H2_R1
