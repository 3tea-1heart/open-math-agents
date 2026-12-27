import OMAStatements.S_oeis_a208249

-- Reduction oeis-a208249.R2 of A208249
-- Source: https://oeis.org/A208249, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- Practical twin construction and sieve adapted from @kumagi #386394.
-- See also G. Melfi, JNT 56 (1996), 205-210 on practical twins.

/-!
In each sufficiently large interval (n,2n), we construct a centre with
practical neighbours which avoids all primes up to a logarithmic bound.
The construction places two coprime bases in a narrow window, so that
one CRT period fits while both cofactors are small enough to append.
-/

namespace OMA.R_oeis_a208249_R2
open OMA.S_oeis_a208249 Finset

private lemma practical_one : (0 < 1 ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (1:ℕ).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (1:ℕ).divisors ∧ ∑ j ∈ s,j=k) := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hk' : k ≤ 1 := by simpa using hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma sum_divisors_mul_prime_le (a p : ℕ) (ha : 0 < a) (hp : p.Prime) :
    ∑ d ∈ (a * p).divisors, d ≤ (p + 1) * ∑ d ∈ a.divisors, d := by
  have hsub : (a * p).divisors ⊆ a.divisors ∪ a.divisors.image (· * p) := by
    intro d hd
    have hdvd : d ∣ a * p := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      have hea : e ∣ a := (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hdvd)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Nat.mem_divisors.mpr ⟨hea, ha.ne'⟩, mul_comm e p⟩)
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hda : d ∣ a := hcop.dvd_of_dvd_mul_right hdvd
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hda, ha.ne'⟩)
  have hunion :
      ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d ≤
        (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := by
    have h := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.divisors.image (· * p)) (f := id)
    simp only [id_eq] at h
    omega
  calc
    ∑ d ∈ (a * p).divisors, d
        ≤ ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := hunion
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, (d * p) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (p + 1) * ∑ d ∈ a.divisors, d := by
          rw [← Finset.sum_mul]
          ring

private lemma practical_mul_prime {a p : ℕ} (ha : (0 < a ∧ ∀ k : ℕ, k ≤ ∑ j ∈ a.divisors,j →
      ∃ s : Finset ℕ, s ⊆ a.divisors ∧ ∑ j ∈ s,j=k)) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : (0 < (a * p) ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (a * p).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ j ∈ s,j=k) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  have hsmall : ∀ m : ℕ, m ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ d ∈ s, d = m := by
    intro m hm
    set q := m / p with hq_def
    set r := m % p with hr_def
    have hdm : p * q + r = m := Nat.div_add_mod m p
    have hr_lt : r < p := Nat.mod_lt m hp.pos
    have hr_le : r ≤ ∑ d ∈ a.divisors, d := by omega
    have hq_le : q ≤ ∑ d ∈ a.divisors, d := by
      have hmul : p * q < p * ((∑ d ∈ a.divisors, d) + 1) := by
        have : p * ((∑ d ∈ a.divisors, d) + 1) = p * (∑ d ∈ a.divisors, d) + p := by ring
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul
      omega
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ha_rep r hr_le
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := ha_rep q hq_le
    set sqp := sq.image (· * p)
    have hdisj : Disjoint sr sqp := by
      rw [Finset.disjoint_left]
      intro x hxr hxq
      rcases Finset.mem_image.mp hxq with ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hsq_sub hy)).1 ha_pos
      have hxp : p ≤ y * p := Nat.le_mul_of_pos_left p hy_pos
      have hxr_le : y * p ≤ r := by
        rw [← hsr_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxr
      omega
    refine ⟨sr ∪ sqp, Finset.union_subset ?_ ?_, ?_⟩
    · intro d hd
      have hda := Nat.mem_divisors.mp (hsr_sub hd)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hda.1 p, hap_pos.ne'⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hda := Nat.mem_divisors.mp (hsq_sub hd)
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hda.1 p, hap_pos.ne'⟩
    · rw [Finset.sum_union hdisj, hsr_sum]
      have hinj : Function.Injective (· * p) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_right hp.pos hxy
      rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_mul, hsq_sum]
      nlinarith
  by_cases hkle : k ≤ p * (∑ d ∈ a.divisors, d) + (p - 1)
  · exact hsmall k hkle
  · have hsig_le := sum_divisors_mul_prime_le a p ha_pos hp
    set k' := (∑ d ∈ (a * p).divisors, d) - k
    have hk'_le : k' ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hexp : (p + 1) * (∑ d ∈ a.divisors, d) =
          p * (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, d := by ring
      have h1 : k' ≤ ∑ d ∈ a.divisors, d := by omega
      have h2 : ∑ d ∈ a.divisors, d ≤ p * (∑ d ∈ a.divisors, d) :=
        Nat.le_mul_of_pos_left _ hp.pos
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hsmall k' hk'_le
    refine ⟨(a * p).divisors \ s, Finset.sdiff_subset, ?_⟩
    have hsum_add : (∑ d ∈ (a * p).divisors \ s, d) + ∑ d ∈ s, d = ∑ d ∈ (a * p).divisors, d :=
      Finset.sum_sdiff hs_sub
    omega

private lemma sum_divisors_mono_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    ∑ d ∈ a.divisors, d ≤ ∑ d ∈ b.divisors, d := by
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hab, hb.ne'⟩

theorem practical_mul {a t : ℕ} (ha : (0 < a ∧ ∀ k : ℕ, k ≤ ∑ j ∈ a.divisors,j →
      ∃ s : Finset ℕ, s ⊆ a.divisors ∧ ∑ j ∈ s,j=k)) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : (0 < (a*t) ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (a*t).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (a*t).divisors ∧ ∑ j ∈ s,j=k) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t=1
    · simpa [ht1] using ha
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨s,hs⟩ := hd
    have h₀ : 0 < s := by
      by_contra! hh
      rw [show s=0 by omega,mul_zero] at hs
      omega
    have hl : s < t := by nlinarith [hp.two_le]
    have hpr := ih s hl h₀ (by omega)
    have hsum := sum_divisors_mono_of_dvd hpr.1 (dvd_mul_right a s)
    have hp' := Nat.le_of_dvd ht (show p ∣ t from ⟨s,hs⟩)
    rw [hs,mul_comm p,← mul_assoc]
    exact practical_mul_prime hpr hp (by omega)

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

lemma binary_base (K : ℕ) : (0 < (2^K) ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (2^K).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (2^K).divisors ∧ ∑ j ∈ s,j=k) := by
  induction K with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have := ih.1
    omega

lemma sigma_scale {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    (∑ d ∈ m.divisors, d)*t ≤ ∑ d ∈ (m*t).divisors,d := by
  have hi : Set.InjOn (fun x : ℕ => x*t) ↑m.divisors :=
    fun _ _ _ _ h => Nat.mul_right_cancel ht h
  have hs : m.divisors.image (· * t) ⊆ (m*t).divisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 t,
      by positivity⟩
  have h := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
  rw [sum_image hi] at h
  rwa [sum_mul]

lemma ternary_base (j : ℕ) : (0 < (2*3^j) ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (2*3^j).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (2*3^j).divisors ∧ ∑ j ∈ s,j=k) := by
  induction j with
  | zero => simpa using binary_base 1
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have : 0 < (3:ℕ)^j := by positivity
    omega

lemma base_two {a i x : ℕ} (ha : 0 < a) (hi : a ≤ 2^i)
    (hx : 0 < x) (hu : 2*x ≤ 7*(4*2^i*a)) : IsPractical (2*(4*2^i*a)*x) := by
  have hp := binary_base (i+3)
  rw [pow_add,show (2:ℕ)^3=8 by decide,mul_comm] at hp
  have ht := practical_mul hp ha (by have := sigma_lower hp.1; omega)
  have hsum := sigma_scale (by decide : 0 < 8) (show 0 < 2^i*a by positivity)
  have h₀ : (∑ j ∈ Nat.divisors 8,j) = 15 := by decide
  rw [h₀,← mul_assoc 8] at hsum
  have hw := practical_mul ht hx (by
    rw [mul_assoc 4] at hu
    omega)
  rw [show 2*(4*2^i*a)*x=8*2^i*a*x by ring]
  exact ⟨hw.1,fun k hk => hw.2 k (hk.trans (sigma_lower hw.1))⟩

lemma base_three {a i x : ℕ} (ha : 0 < a) (hi : a ≤ 3^i)
    (hx : 0 < x) (hu : 2*x ≤ 7*(3*3^i*a)) : IsPractical (2*(3*3^i*a)*x) := by
  have hp := ternary_base (i+1)
  rw [pow_succ,mul_comm (3^i),← mul_assoc,show (2:ℕ)*3=6 by decide] at hp
  have ht := practical_mul hp ha (by have := sigma_lower hp.1; omega)
  have hsum := sigma_scale (by decide : 0 < 6) (show 0 < 3^i*a by positivity)
  have h₀ : (∑ j ∈ Nat.divisors 6,j) = 12 := by decide
  rw [h₀,← mul_assoc 6] at hsum
  have hw := practical_mul ht hx (by
    rw [mul_assoc 3] at hu
    omega)
  rw [show 2*(3*3^i*a)*x=6*3^i*a*x by ring]
  exact ⟨hw.1,fun k hk => hw.2 k (hk.trans (sigma_lower hw.1))⟩

lemma window {b r L n : ℕ} (hb : 0 < b) (hr : 1 < r) (hl : 0 < L)
    (hn : 2*(b*r*L)^2 ≤ n) :
    ∃ i : ℕ, L ≤ r^i ∧ 2*(b*r^i)^2 ≤ n ∧ n < 2*(b*r^i*r)^2 := by
  let F := fun i : ℕ => 2*(b*r^i)^2 ≤ n
  have h₀ : F 0 := by
    have h : b ≤ b*r*L := (Nat.le_mul_of_pos_right _ (by omega : 0 < r)).trans
      (Nat.le_mul_of_pos_right _ hl)
    simpa [F] using (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2)).trans hn
  let i := Nat.findGreatest F n
  have hv : 2*(b*r^i)^2 ≤ n := Nat.findGreatest_spec (Nat.zero_le _) h₀
  have hx : i < r^i := Nat.lt_pow_self hr
  have h₁ := Nat.le_mul_of_pos_left (r^i) hb
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) (b*r^i)
  have ht : ¬ F (i+1) := Nat.findGreatest_is_greatest (show i < i+1 by omega) (by omega)
  unfold F at ht
  rw [pow_succ r i,← mul_assoc] at ht
  refine ⟨i,?_,hv,by omega⟩
  by_contra! h
  apply ht
  rw [mul_right_comm b]
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.le) 2)).trans hn


lemma place (n r M : ℕ) (hm : 0 < M) :
    ∃ q, n ≤ q ∧ q < n+M ∧ q ≡ r [MOD M] := by
  let x := r+M-n%M
  refine ⟨n+x%M,Nat.le_add_right _ _,Nat.add_lt_add_left (Nat.mod_lt x hm) _,?_⟩
  have h := (Nat.mod_modEq n M).symm.add (Nat.mod_modEq x M)
  have he : n%M+x=r+M := by unfold x; have := Nat.mod_lt n hm; omega
  rw [he] at h
  exact h.trans (by simp)

/-- A full CRT period fits, and both multipliers fit the respective
divisor sums. -/
lemma centre {d e n : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    (_hn : 0 < n) (hd₁ : 2*n ≤ 7*d^2) (hd₂ : 2*d^2 ≤ n)
    (he₁ : 2*n ≤ 7*e^2) (he₂ : 2*e^2 ≤ n)
    (ha : ∀ x : ℕ, 0 < x → 2*x ≤ 7*d → IsPractical (2*d*x))
    (hb : ∀ y : ℕ, 0 < y → 2*y ≤ 7*e → IsPractical (2*e*y)) :
    ∃ p : ℕ, n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧
      2*d ∣ p-1 ∧ 2*e ∣ p+1 := by
  let z := Nat.chineseRemainder hc 0 (e-1)
  have hz : d ∣ z.val := Nat.modEq_zero_iff_dvd.mp z.property.1
  have hv : e ∣ z.val+1 := by
    have ht := z.property.2.add_right 1
    rw [Nat.sub_add_cancel he] at ht
    exact (ht.dvd_iff (dvd_refl e)).mpr (dvd_refl e)
  have hsize : 2*d*e ≤ n := by rcases le_total d e with h|h <;> nlinarith
  obtain ⟨q,hq,ht,hm⟩ := place n (2*z.val) (2*d*e) (by positivity)
  have hx : 2*d ∣ q := (hm.dvd_iff (dvd_mul_right _ _)).mpr (Nat.mul_dvd_mul_left 2 hz)
  have hy : 2*e ∣ q+2 := by
    apply ((hm.add_right 2).dvd_iff (show 2*e ∣ 2*d*e by rw [mul_right_comm]; exact dvd_mul_right _ _)).mpr
    simpa [mul_add] using Nat.mul_dvd_mul_left 2 hv
  have hpar : 2 ∣ q := (dvd_mul_right _ _).trans hx
  refine ⟨q+1,by omega,by omega,?_,?_,by simpa using hx,hy⟩
  · obtain ⟨x,rfl⟩ := hx
    rw [Nat.add_sub_cancel]
    apply ha x (Nat.pos_of_mul_pos_left (by omega : 0 < 2*d*x))
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith
  obtain ⟨y,hy⟩ := hy
  change IsPractical (q+2)
  rw [hy]
  apply hb y (Nat.pos_of_mul_pos_left (by omega : 0 < 2*e*y))
  apply Nat.le_of_mul_le_mul_left _ he
  nlinarith

lemma small_ratio {x a b n : ℕ} (hl : 4*b^2 ≤ 7*a^2)
    (hn : n < 2*(x*b)^2) : 2*n ≤ 7*(x*a)^2 := by
  nlinarith only [hn,Nat.mul_le_mul_left (x^2) hl]

/-- Intermediate 5-smooth multipliers fill the gaps between powers of two. -/
lemma choose_two (x n : ℕ) (hl : 2*(x*64)^2 ≤ n) (hu : n < 2*(x*128)^2) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 125 ∧ a ∣ 10^6 ∧ 2*n ≤ 7*(x*a)^2 ∧ 2*(x*a)^2 ≤ n := by
  by_cases h₁ : n < 2*(x*80)^2
  · exact ⟨64,by decide,by decide,by decide,small_ratio (by decide) h₁,hl⟩
  by_cases h₂ : n < 2*(x*100)^2
  · exact ⟨80,by decide,by decide,by decide,small_ratio (by decide) h₂,le_of_not_gt h₁⟩
  by_cases h₃ : n < 2*(x*125)^2
  · exact ⟨100,by decide,by decide,by decide,small_ratio (by decide) h₃,le_of_not_gt h₂⟩
  exact ⟨125,by decide,by decide,by decide,small_ratio (by decide) hu,le_of_not_gt h₃⟩

/-- Exchange a seven for two threes at each intermediate scale. -/
lemma choose_three (x n : ℕ) (hl : 2*(x*2401)^2 ≤ n) (hu : n < 2*(x*7203)^2) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 6561 ∧ b ∣ 21^8 ∧ 2*n ≤ 7*(x*b)^2 ∧ 2*(x*b)^2 ≤ n := by
  by_cases h₁ : n < 2*(x*3087)^2
  · exact ⟨2401,by decide,by decide,by decide,small_ratio (by decide) h₁,hl⟩
  by_cases h₂ : n < 2*(x*3969)^2
  · exact ⟨3087,by decide,by decide,by decide,small_ratio (by decide) h₂,le_of_not_gt h₁⟩
  by_cases h₃ : n < 2*(x*5103)^2
  · exact ⟨3969,by decide,by decide,by decide,small_ratio (by decide) h₃,le_of_not_gt h₂⟩
  by_cases h₄ : n < 2*(x*6561)^2
  · exact ⟨5103,by decide,by decide,by decide,small_ratio (by decide) h₄,le_of_not_gt h₃⟩
  exact ⟨6561,by decide,by decide,by decide,small_ratio (by decide) hu,le_of_not_gt h₄⟩


lemma left_base {n u : ℕ} (hu : 0 < u)
    (hn : 2*(10000000000*u^2)^2 ≤ n) :
    ∃ d : ℕ, 0 < d ∧ u ∣ d ∧ (∃ k : ℕ, d ∣ 10^k*u) ∧ 2*n ≤ 7*d^2 ∧ 2*d^2 ≤ n ∧
      ∀ x : ℕ, 0 < x → 2*x ≤ 7*d → IsPractical (2*d*x) := by
  have hv : 2*(4*u*64*2*(125*u))^2 ≤ n := by
    apply le_trans _ hn
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
  obtain ⟨i,hi,hl,ht⟩ := window (by positivity : 0 < 4*u*64) (by decide : 1 < 2)
    (by positivity : 0 < 125*u) hv
  let w := 4*2^i*u
  obtain ⟨a,ha,ha',hc',h₁,h₂⟩ := choose_two w n
    (by rw [show w*64=4*u*64*2^i by unfold w; ring]; exact hl)
    (by rw [show w*128=4*u*64*2^i*2 by unfold w; ring]; exact ht)
  rw [show w*a=4*2^i*(u*a) by unfold w; ring] at h₁ h₂
  refine ⟨4*2^i*(u*a),by positivity,(dvd_mul_right _ _).trans (dvd_mul_left _ _),
    ?_,h₁,h₂,fun x hx hu' => base_two (by positivity : 0 < u*a)
      ((Nat.mul_le_mul_left u ha').trans (by rwa [mul_comm])) hx hu'⟩
  refine ⟨2+i+6,?_⟩
  rw [pow_add,pow_add,show 4*2^i*(u*a)=4*2^i*a*u by ring]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (by decide : 4 ∣ 10^2) (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) i)) hc') u


lemma right_base {n v : ℕ} (hv : 0 < v) (hn : 2*(10000000000*v^2)^2 ≤ n) :
    ∃ e : ℕ, 0 < e ∧ v ∣ e ∧ (∃ k : ℕ, e ∣ 21^k*v) ∧ 2*n ≤ 7*e^2 ∧ 2*e^2 ≤ n ∧
      ∀ y : ℕ, 0 < y → 2*y ≤ 7*e → IsPractical (2*e*y) := by
  have hh : 2*(3*v*2401*3*(6561*v))^2 ≤ n :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by nlinarith : 3*v*2401*3*(6561*v) ≤
      10000000000*v^2) 2)).trans hn
  obtain ⟨j,hj,hl,ht⟩ := window (by positivity : 0 < 3*v*2401) (by decide : 1 < 3)
    (by positivity : 0 < 6561*v) hh
  let w := 3*3^j*v
  obtain ⟨b,hb,hb',hc,h₁,h₂⟩ := choose_three w n
    (by rw [show w*2401=3*v*2401*3^j by unfold w; ring]; exact hl)
    (by rw [show w*7203=3*v*2401*3^j*3 by unfold w; ring]; exact ht)
  rw [show w*b=3*3^j*(v*b) by unfold w; ring] at h₁ h₂
  refine ⟨3*3^j*(v*b),by positivity,(dvd_mul_right _ _).trans (dvd_mul_left _ _),
    ⟨1+j+8,?_⟩,h₁,h₂,fun y hy hv' => base_three (by positivity : 0 < v*b)
      ((Nat.mul_le_mul_left v hb').trans (by rwa [mul_comm])) hy hv'⟩
  rw [pow_add,pow_add,pow_one,show 3*3^j*(v*b)=3*3^j*b*v by ring]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by decide : 3 ∣ 21)
    (pow_dvd_pow_of_dvd (by decide : 3 ∣ 21) j)) hc) v

/-- Prescribe signs independently at disjoint moduli, reserving
2 and 5 on the left, 3 and 7 on the right. -/
theorem signed_interval {n u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    (hl : u.Coprime 21) (hr : v.Coprime 10)
    (h₁ : 2*(10000000000*u^2)^2 ≤ n) (h₂ : 2*(10000000000*v^2)^2 ≤ n) :
    ∃ p : ℕ, n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧
      u ∣ p-1 ∧ v ∣ p+1 := by
  obtain ⟨d,hd,hud,⟨i,hi⟩,ha,hb,hx⟩ := left_base hu h₁
  obtain ⟨e,he,hve,⟨j,hj⟩,hf,hg,hy⟩ := right_base hv h₂
  have hco : d.Coprime e := Nat.Coprime.of_dvd hi hj
    ((((by decide : Nat.Coprime 10 21).pow i j).mul_right (hr.symm.pow_left i)).mul_left
      ((hl.pow_right j).mul_right hc))
  obtain ⟨p,hp,hp',h₃,h₄,h₅,h₆⟩ := centre hd he hco (by nlinarith) ha hb hf hg hx hy
  exact ⟨p,hp,hp',h₃,h₄,hud.trans ((dvd_mul_left _ _).trans h₅),hve.trans ((dvd_mul_left _ _).trans h₆)⟩


lemma sign_pattern {n m : ℕ} (hm : 0 < m) (hn : 2*(10000000000*m^2)^2 ≤ n)
    (S : Finset ℕ) (hs : S ⊆ m.primeFactors.filter (7 < ·)) :
    ∃ p ∈ {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p.Coprime m},
      ∀ r ∈ m.primeFactors.filter (7 < ·), r ∈ S ↔ r ∣ p-1 := by
  let A := m.primeFactors.filter fun r => r ∣ 10 ∨ r ∈ S
  let B := m.primeFactors.filter fun r => r ∉ A
  let u := ∏ r ∈ A,r
  let v := ∏ r ∈ B,r
  have hu : u ∣ m := (prod_dvd_prod_of_subset A _ (fun r => r) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd m)
  have hv : v ∣ m := (prod_dvd_prod_of_subset B _ (fun r => r) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd m)
  have hu' := Nat.pos_of_dvd_of_pos hu hm
  have hv' := Nat.pos_of_dvd_of_pos hv hm
  have hA : u.primeFactors=A := Nat.primeFactors_prod fun r h =>
    (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1
  have hB : v.primeFactors=B := Nat.primeFactors_prod fun r h =>
    (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1
  have ha (r : ℕ) (hr : r.Prime) (hd : r ∣ u) : r ∈ A := by
    rw [← hA]; exact Nat.mem_primeFactors.mpr ⟨hr,hd,hu'.ne'⟩
  have hb (r : ℕ) (hr : r.Prime) (hd : r ∣ v) : r ∈ B := by
    rw [← hB]; exact Nat.mem_primeFactors.mpr ⟨hr,hd,hv'.ne'⟩
  have hc : u.Coprime v := Nat.coprime_of_dvd fun r hr h₁ h₂ =>
    (mem_filter.mp (hb r hr h₂)).2 (ha r hr h₁)
  have hl : u.Coprime 21 := by
    apply Nat.coprime_of_dvd
    intro r hr hd hh
    rcases (mem_filter.mp (ha r hr hd)).2 with h|h
    · exact hr.ne_one (((by decide : Nat.Coprime 10 21).of_dvd_left h).eq_one_of_dvd hh)
    have := (mem_filter.mp (hs h)).2
    rcases hr.dvd_mul.mp (show r ∣ 3*7 from hh) with e|e
    · have := Nat.le_of_dvd (by decide : 0 < 3) e; omega
    have := Nat.le_of_dvd (by decide : 0 < 7) e; omega
  have hright : v.Coprime 10 := by
    apply Nat.coprime_of_dvd
    intro r hr hd hh
    obtain ⟨h,h'⟩ := mem_filter.mp (hb r hr hd)
    exact h' (mem_filter.mpr ⟨h,Or.inl hh⟩)
  obtain ⟨p,hp,ht,h₁,h₂,h₃,h₄⟩ := signed_interval hu' hv' hc hl hright
    (by apply le_trans _ hn; have := Nat.le_of_dvd hm hu; gcongr)
    (by apply le_trans _ hn; have := Nat.le_of_dvd hm hv; gcongr)
  have hd (r : ℕ) (h : r ∈ A) : r ∣ p-1 :=
    (Nat.mem_primeFactors.mp (hA.symm ▸ h : r ∈ u.primeFactors)).2.1.trans h₃
  have he (r : ℕ) (h : r ∈ m.primeFactors) (hh : r ∉ A) : r ∣ p+1 := by
    have hx : r ∈ B := mem_filter.mpr ⟨h,hh⟩
    rw [← hB] at hx
    exact (Nat.mem_primeFactors.mp hx).2.1.trans h₄
  refine ⟨p,⟨hp,ht,h₁,h₂,?_⟩,?_⟩
  · apply Nat.coprime_of_dvd
    intro r hr hpd hmd
    by_cases h : r ∈ A
    · have hsum : r ∣ p-1+1 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact hr.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (hd r h)).mpr hsum))
    exact hr.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hpd).mpr
      (he r (Nat.mem_primeFactors.mpr ⟨hr,hmd,hm.ne'⟩) h)))
  intro r hr
  obtain ⟨h,h₅⟩ := mem_filter.mp hr
  have hr' := (Nat.mem_primeFactors.mp h).1
  constructor
  · exact fun h₆ => hd r (mem_filter.mpr ⟨h,Or.inr h₆⟩)
  intro h₆
  by_contra h₇
  have h₈ : r ∉ A := by
    intro h₉
    have hx := (mem_filter.mp h₉).2.resolve_right h₇
    rcases hr'.dvd_mul.mp (show r ∣ 2*5 from hx) with e|e
    · have := Nat.le_of_dvd (by decide : 0 < 2) e; omega
    have := Nat.le_of_dvd (by decide : 0 < 5) e; omega
  have h₉ : r ∣ p-1+2 := by rw [show p-1+2=p+1 by omega]; exact he r h h₈
  have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right h₆).mpr h₉)
  omega


/-- One distinct centre per assignment of the odd primes above seven.
No primality assumption is used. -/
theorem rough_count {n m : ℕ} (hm : 0 < m) (hn : 2*(10000000000*m^2)^2 ≤ n) :
    2^(m.primeFactors.filter (7 < ·)).card ≤ {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p.Coprime m}.ncard := by
  classical
  let P := m.primeFactors.filter (7 < ·)
  let G := {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p.Coprime m}
  have hf : G.Finite := (Set.finite_Iio (2*n)).subset fun _ h => h.2.1
  choose! f h₁ h₂ using fun (S : Finset ℕ) (h : S ⊆ P) => sign_pattern hm hn S h
  have hmap : Set.MapsTo f (↑P.powerset : Set (Finset ℕ)) G :=
    fun S h => h₁ S (mem_powerset.mp h)
  have hi : Set.InjOn f (↑P.powerset : Set (Finset ℕ)) := by
    intro A ha B hb he
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    ext r
    by_cases hr : r ∈ P
    · rw [h₂ A ha' r hr,h₂ B hb' r hr,he]
    exact iff_of_false (fun h => hr (ha' h)) (fun h => hr (hb' h))
  have h := Set.ncard_le_ncard_of_injOn f hmap hi hf
  rw [Set.ncard_coe_finset,card_powerset] at h
  exact h

theorem logarithmic_sieve {n s : ℕ} (hn : 200000000000000000000*256^s ≤ n) :
    2^((primorial s).primeFactors.filter (7 < ·)).card ≤ {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p.Coprime (primorial s)}.ncard := by
  apply rough_count (primorial_pos s)
  calc
    _ ≤ 2*(10000000000*(4^s)^2)^2 := by
      have := primorial_le_four_pow s
      gcongr
    _ = 200000000000000000000*256^s := by
      rw [show (256:ℕ)=4^4 by decide,← pow_mul 4 4 s,mul_comm 4 s,pow_mul 4 s 4]
      ring
    _ ≤ n := hn

lemma prime_pair {p : ℕ} (hp : 1 < p) (hc : ¬p.Prime) (hu : p < p.minFac^3) :
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p := by
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr' := hr.two_le
  obtain ⟨t,ht⟩ : r ∣ p := Nat.minFac_dvd p
  have hl : 1 < t := by
    by_contra! h
    have h₀ := Nat.pos_of_mul_pos_left (show 0 < r*t by omega)
    rw [show t=1 by omega,mul_one] at ht
    exact hc (ht.symm ▸ hr)
  have ht' : t < r^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    rw [← ht,← pow_succ']
    exact hu
  have hle : r ≤ t.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show t ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd t).trans (by rw [ht]; exact dvd_mul_left _ _))
  have hpr : t.Prime := by
    by_contra h
    exact ht'.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h))
  exact ⟨r,t,hr,hpr,hle.trans (Nat.minFac_le (by omega)),ht',ht.symm⟩

lemma pair_least {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hle : r ≤ t) :
    (r*t).minFac=r := by
  have hv : 1 < r*t := by nlinarith [hr.two_le,ht.two_le]
  have h := Nat.minFac_prime (show r*t ≠ 1 by omega)
  have hu := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r t)
  rcases h.dvd_mul.mp (Nat.minFac_dvd (r*t)) with hh|hh
  · exact (Nat.prime_dvd_prime_iff_eq h hr).mp hh
  have := (Nat.prime_dvd_prime_iff_eq h ht).mp hh
  omega

/-- Exact removal of the remaining composites. The ordered pairs
include squares and each bad centre occurs exactly once. -/
theorem semiprime_count {n : ℕ} (hn : 8 < n) :
    let T := {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p < p.minFac^3}
    {p ∈ T | p.Prime}.ncard + {z : ℕ × ℕ | z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      n < z.1*z.2 ∧ z.1*z.2 < 2*n ∧ IsPractical (z.1*z.2-1) ∧ IsPractical (z.1*z.2+1)}.ncard = T.ncard := by
  intro T
  let D := {z : ℕ × ℕ | z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      n < z.1*z.2 ∧ z.1*z.2 < 2*n ∧ IsPractical (z.1*z.2-1) ∧ IsPractical (z.1*z.2+1)}
  let f := fun z : ℕ × ℕ => z.1*z.2
  have hi : Set.InjOn f D := by
    rintro ⟨r,t⟩ ⟨hr,ht,h₁,_⟩ ⟨u,v⟩ ⟨hu,hv,h₂,_⟩ he
    change r*t=u*v at he
    have hx := pair_least hr ht h₁
    have hy := pair_least hu hv h₂
    change (r*t).minFac=r at hx
    change (u*v).minFac=u at hy
    rw [he,hy] at hx
    subst u
    rw [Nat.mul_left_cancel (show 0 < r from Nat.Prime.pos hr) he]
  have hf : T.Finite := (Set.finite_Iio (2*n)).subset fun _ h => h.2.1
  have him : f '' D = {p ∈ T | ¬p.Prime} := by
    ext p
    constructor
    · rintro ⟨⟨r,t⟩,⟨hr,ht,hl,hu,hn',hb,hp,hq⟩,rfl⟩
      change Nat.Prime r at hr
      change Nat.Prime t at ht
      change t < r^2 at hu
      have hv := pair_least hr ht hl
      have hlt : r < r*t := by nlinarith [hr.two_le,ht.two_le]
      refine ⟨⟨hn',hb,hp,hq,?_⟩,?_⟩
      · change r*t < (r*t).minFac^3
        rw [hv,pow_succ']
        exact Nat.mul_lt_mul_of_pos_left hu hr.pos
      intro h
      exact hlt.ne (hv.symm.trans (Nat.Prime.minFac_eq h))
    rintro ⟨⟨hl,ht,hp,hq,hu⟩,hc⟩
    obtain ⟨r,t,hr,hv,ha,hb,rfl⟩ := prime_pair ((by decide : 1 < 8).trans (hn.trans hl)) hc hu
    exact ⟨(r,t),⟨hr,hv,ha,hb,hl,ht,hp,hq⟩,rfl⟩
  have hsub : f '' D ⊆ T := by rw [him]; exact fun _ h => h.1
  have hd : T \ (f '' D) = {p ∈ T | p.Prime} := by
    rw [him]
    ext p
    simp only [Set.mem_sdiff,Set.mem_ofPred_eq]
    tauto
  rw [← hd,← hi.ncard_image]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub hf



lemma prime_survives {p : ℕ} (hp : p.Prime) : p < p.minFac^3 := by
  rw [hp.minFac_eq]
  have := hp.two_le
  nlinarith [Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)]

/-- Extend the initial sieve to the cube root. Below the explicit
construction threshold this starts with the full candidate set. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n →
    let s := Nat.log 256 (n/200000000000000000000)
    let G := {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p.Coprime (primorial s)}
    (200000000000000000000 ≤ n → 2^((primorial s).primeFactors.filter (7 < ·)).card ≤ G.ncard) →
    {p ∈ G | p.minFac^3 ≤ p}.ncard < G.ncard

/-- Bound only the residual semiprimes, counted without duplication. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n →
    let T := {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p < p.minFac^3}
    T.Nonempty → {z : ℕ × ℕ | z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      n < z.1*z.2 ∧ z.1*z.2 < 2*n ∧ IsPractical (z.1*z.2-1) ∧ IsPractical (z.1*z.2+1)}.ncard < T.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208249.main := by
  intro h₁ h₂ n hn
  let s := Nat.log 256 (n/200000000000000000000)
  let G := {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p.Coprime (primorial s)}
  have hs : 200000000000000000000 ≤ n →
      2^((primorial s).primeFactors.filter (7 < ·)).card ≤ G.ncard := by
    intro h
    apply logarithmic_sieve
    have hv : 256^s ≤ n/200000000000000000000 := Nat.pow_log_le_self _ (by omega)
    omega
  have hg : {p ∈ G | p.minFac^3 ≤ p}.ncard < G.ncard := h₁ n hn hs
  let T := {p : ℕ | n < p ∧ p < 2*n ∧ IsPractical (p-1) ∧ IsPractical (p+1) ∧ p < p.minFac^3}
  have hne : T.Nonempty := by
    by_contra h
    have he : {p ∈ G | p.minFac^3 ≤ p}=G := by
      ext p
      refine ⟨fun h => h.1,fun hp => ⟨hp,?_⟩⟩
      by_contra! hh
      exact h ⟨p,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hh⟩
    rw [he] at hg
    exact hg.false
  have hv := h₂ n hn hne
  have he := semiprime_count hn
  have hf : T.Finite := (Set.finite_Iio (2*n)).subset fun _ h => h.2.1
  have hpos : 0 < {p ∈ T | p.Prime}.ncard := by
    change {p ∈ T | p.Prime}.ncard + _ = T.ncard at he
    change _ < T.ncard at hv
    omega
  obtain ⟨p,⟨hl,hu,ha,hb,_⟩,hpr⟩ :=
    (Set.ncard_pos (hf.subset (by exact fun _ h => h.1))).mp hpos
  exact ⟨p,hl,hu,hpr,ha,hb⟩

theorem equivalence : (∀ n : ℕ, 8 < n → ∃ p : ℕ, n < p ∧ p < 2*n ∧ p.Prime ∧
    IsPractical (p-1) ∧ IsPractical (p+1)) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  constructor
  · intro n hn s G _
    obtain ⟨p,hl,ht,hp,ha,hb⟩ := h n hn
    have hgt : s < p := by
      have hx : s ≤ n/200000000000000000000 := Nat.log_le_self _ _
      omega
    have hc : p.Coprime (primorial s) :=
      hp.coprime_iff_not_dvd.mpr fun hd => hgt.not_ge (hp.dvd_primorial_iff.mp hd)
    have hf : G.Finite := (Set.finite_Iio (2*n)).subset fun _ h => h.2.1
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun h => (prime_survives hp).not_ge
      (h (show p ∈ G from ⟨hl,ht,ha,hb,hc⟩)).2⟩
  intro n hn T _
  obtain ⟨p,hl,ht,hp,ha,hb⟩ := h n hn
  have hf : T.Finite := (Set.finite_Iio (2*n)).subset fun _ h => h.2.1
  have hpos : 0 < {p ∈ T | p.Prime}.ncard := (Set.ncard_pos
    (hf.subset (fun _ h => h.1))).mpr ⟨p,⟨hl,ht,ha,hb,prime_survives hp⟩,hp⟩
  have he := semiprime_count hn
  change {p ∈ T | p.Prime}.ncard + _ = T.ncard at he
  omega

end OMA.R_oeis_a208249_R2
