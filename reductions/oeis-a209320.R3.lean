import OMAStatements.S_oeis_a209320

-- Reduction oeis-a209320.R3 of A209320
-- Source: https://oeis.org/A209320, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- Coefficient balancing, modulus decomposition and practical bases adapted
-- from @kumagi #386292, #386394 and #386552. See also G. Melfi,
-- On two conjectures about practical numbers, JNT 56 (1996), 205-210.

/-!
For every m > 0 and n > 100 m^4 we can enforce both practical shifts
and simultaneously avoid all prime factors of m in both summands.
The decisive choice is which primes to put on each side of the sum.
-/

namespace OMA.R_oeis_a209320_R3
open OMA.S_oeis_a209320 Finset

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
    (hn : (b*r*L)^2 < n) :
    ∃ i : ℕ, L ≤ r^i ∧ (b*r^i)^2 < n ∧ n ≤ (b*r^i*r)^2 := by
  let F := fun i : ℕ => (b*r^i)^2 < n
  have h₀ : F 0 := by
    have h : b ≤ b*r*L := (Nat.le_mul_of_pos_right _ (by omega : 0 < r)).trans
      (Nat.le_mul_of_pos_right _ hl)
    simpa [F] using (Nat.pow_le_pow_left h 2).trans_lt hn
  let i := Nat.findGreatest F n
  have hv : (b*r^i)^2 < n := Nat.findGreatest_spec (Nat.zero_le _) h₀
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
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.le) 2).trans_lt hn


lemma bounded_coefficients {n d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hc : d.Coprime e) (h₁ : d^2 < n) (h₂ : n ≤ (d*2)^2)
    (h₃ : e^2 < n) (h₄ : n ≤ (e*3)^2) :
    ∃ x y : ℕ, 0 < x ∧ 2*x ≤ 7*d ∧ 0 < y ∧ 2*y ≤ 7*e ∧ d*x+e*y=n := by
  have hde : d*e < n := by rcases le_total d e with h|h <;> nlinarith
  have hd' : d ≤ 3*e := by nlinarith
  have he' : e ≤ 2*d := by nlinarith
  let z := Nat.chineseRemainder hc 0 n
  have hz : z.val < d*e := Nat.chineseRemainder_lt_mul hc _ _ hd.ne' he.ne'
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 0 < a ∧ a ≤ d*e ∧ d ∣ a ∧ a ≡ n [MOD e] := by
    by_cases h : z.val=0
    · refine ⟨d*e,by positivity,le_rfl,dvd_mul_right _ _,?_⟩
      have hv := z.property.2
      rw [h] at hv
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans hv
    exact ⟨z.val,by omega,hz.le,Nat.modEq_zero_iff_dvd.mp z.property.1,z.property.2⟩
  obtain ⟨hpos,hu,⟨x,rfl⟩,hm⟩ := ha
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' (hu.trans hde.le)).mp hm
  have hxy : d*x+e*y=n := by omega
  have hx := Nat.le_of_mul_le_mul_left hu hd
  have hy' := Nat.pos_of_mul_pos_left (show 0 < e*y by omega)
  have hx' := Nat.pos_of_mul_pos_left hpos
  suffices h : ∀ b a : ℕ, 0 < a → 2*a ≤ 7*d → 0 < b → d*a+e*b=n →
      ∃ x y : ℕ, 0 < x ∧ 2*x ≤ 7*d ∧ 0 < y ∧ 2*y ≤ 7*e ∧ d*x+e*y=n from
    h y x hx' (by omega) hy' hxy
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a ha hu hb hab
    by_cases ht : 2*b ≤ 7*e
    · exact ⟨a,b,ha,hu,hb,ht,hab⟩
    have hstep : 2*(a+e) ≤ 7*d := by
      apply Nat.le_of_mul_le_mul_left _ hd
      have room : 2*n+2*d*e ≤ 7*d^2+7*e^2 := by
        zify at h₂ h₄ ⊢
        nlinarith [sq_nonneg ((d:ℤ)-e)]
      nlinarith [Nat.mul_le_mul_left e (le_of_not_ge ht)]
    refine ih (b-d) (by omega) (a+e) (by omega) hstep (by omega) ?_
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left e (show d ≤ b by omega)
    rw [mul_add,mul_comm d e]
    omega

lemma split_modulus {m : ℕ} (hm : 0 < m) (P : ℕ → Prop) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ m ∧ 0 < v ∧ v ≤ m ∧ u.Coprime v ∧
      u.Coprime 2 ∧ u.Coprime 3 ∧ v.Coprime 2 ∧ v.Coprime 3 ∧
      ∀ r : ℕ, r.Prime → 3 < r → r ∣ m → (¬ P r → r ∣ u) ∧ (P r → r ∣ v) := by
  classical
  let A := m.primeFactors.filter fun p => 3 < p ∧ ¬ P p
  let B := m.primeFactors.filter fun p => 3 < p ∧ P p
  let u := ∏ p ∈ A,p
  let v := ∏ p ∈ B,p
  have hu : u ∣ m := (prod_dvd_prod_of_subset A _ (fun p => p) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd m)
  have hv : v ∣ m := (prod_dvd_prod_of_subset B _ (fun p => p) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd m)
  have hu' := Nat.pos_of_dvd_of_pos hu hm
  have hv' := Nat.pos_of_dvd_of_pos hv hm
  have hA : u.primeFactors=A := Nat.primeFactors_prod fun p hp =>
    (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have hB : v.primeFactors=B := Nat.primeFactors_prod fun p hp =>
    (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have h₁ (r : ℕ) (hr : r.Prime) (hd : r ∣ u) : 3 < r ∧ ¬ P r := by
    have h := Nat.mem_primeFactors.mpr ⟨hr,hd,hu'.ne'⟩
    rw [hA] at h
    exact (mem_filter.mp h).2
  have h₂ (r : ℕ) (hr : r.Prime) (hd : r ∣ v) : 3 < r ∧ P r := by
    have h := Nat.mem_primeFactors.mpr ⟨hr,hd,hv'.ne'⟩
    rw [hB] at h
    exact (mem_filter.mp h).2
  refine ⟨u,v,hu',Nat.le_of_dvd hm hu,hv',Nat.le_of_dvd hm hv,
    Nat.coprime_of_dvd fun r hr ha hb => (h₁ r hr ha).2 (h₂ r hr hb).2,?_,?_,?_,?_,?_⟩
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by have := (h₁ 2 Nat.prime_two h).1; omega).symm
  · exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => (h₁ 3 Nat.prime_three h).1.false).symm
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by have := (h₂ 2 Nat.prime_two h).1; omega).symm
  · exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => (h₂ 3 Nat.prime_three h).1.false).symm
  intro r hr hl hd
  have h := Nat.mem_primeFactors.mpr ⟨hr,hd,hm.ne'⟩
  constructor
  · intro hn
    have hh : r ∈ A := mem_filter.mpr ⟨h,hl,hn⟩
    rw [← hA] at hh
    exact (Nat.mem_primeFactors.mp hh).2.1
  intro hn
  have hh : r ∈ B := mem_filter.mpr ⟨h,hl,hn⟩
  rw [← hB] at hh
  exact (Nat.mem_primeFactors.mp hh).2.1


lemma build {n m u v : ℕ} (hn : 100*m^4 < n) (hu : 0 < u) (hu' : u ≤ m)
    (hv : 0 < v) (hv' : v ≤ m) (hc : u.Coprime v) (hl : u.Coprime 3) (hr : v.Coprime 2) :
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a+b=2*n ∧ IsPractical a ∧ IsPractical b ∧
      u ∣ a ∧ v ∣ b ∧ 2 ∣ a ∧ 2 ∣ b ∧ 3 ∣ b := by
  obtain ⟨i,hi,hd,hd'⟩ := window (b:=4*u) (r:=2) (by positivity) (by decide) hu (n:=n)
    (by apply lt_of_le_of_lt _ hn; nlinarith [Nat.pow_le_pow_left hu' 4])
  obtain ⟨j,hj,he,he'⟩ := window (b:=3*v) (r:=3) (by positivity) (by decide) hv (n:=n)
    (by apply lt_of_le_of_lt _ hn; nlinarith [Nat.pow_le_pow_left hv' 4])
  rw [mul_right_comm 4 u] at hd hd'
  rw [mul_right_comm 3 v] at he he'
  let d := 4*2^i*u
  let e := 3*3^j*v
  have hco : d.Coprime e := by
    have h : Nat.Coprime 2 3 := by decide
    have h' : Nat.Coprime 2 e := (h.mul_right (h.pow_right j)).mul_right hr.symm
    exact ((show Nat.Coprime 4 e from h'.pow_left 2).mul_left (h'.pow_left i)).mul_left
      ((hl.mul_right (hl.pow_right j)).mul_right hc)
  obtain ⟨x,y,hx,hx',hy,hy',hxy⟩ := bounded_coefficients (by unfold d; positivity)
    (by unfold e; positivity) hco hd hd' he he'
  refine ⟨2*d*x,2*e*y,?_,?_,by rw [← hxy];ring,base_two hu hi hx hx',
    base_three hv hj hy hy',?_,?_,?_,?_,?_⟩
  · have h : 1 < d := by
      unfold d
      have : 0 < 2^i*u := by positivity
      rw [mul_assoc]; omega
    exact lt_of_lt_of_le (by omega : 2 < 2*d) (Nat.le_mul_of_pos_right _ hx)
  · have h : 1 < e := by
      unfold e
      have : 0 < 3^j*v := by positivity
      rw [mul_assoc]; omega
    exact lt_of_lt_of_le (by omega : 2 < 2*e) (Nat.le_mul_of_pos_right _ hy)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _


lemma place {n m : ℕ} (hm : 0 < m) (hn : 100*m^4 < n) (P : ℕ → Prop) :
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a+b=2*n ∧ IsPractical a ∧ IsPractical b ∧
      2 ∣ a ∧ 2 ∣ b ∧ ∀ r : ℕ, r.Prime → 2 < r → r ∣ m →
        (¬ P r → r ∣ a) ∧ (P r → r ∣ b) := by
  obtain ⟨u,v,hu,hu',hv,hv',hc,hu₂,hu₃,hv₂,hv₃,hd⟩ := split_modulus hm P
  by_cases h : P 3
  · obtain ⟨a,b,ha,hb,he,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := build hn hu hu' hv hv' hc hu₃ hv₂
    refine ⟨a,b,ha,hb,he,h₁,h₂,h₅,h₆,?_⟩
    intro r hr hl hm'
    by_cases heq : r=3
    · subst r; exact ⟨fun hh => (hh h).elim,fun _ => h₇⟩
    have ht := hd r hr (by omega) hm'
    exact ⟨fun hh => (ht.1 hh).trans h₃,fun hh => (ht.2 hh).trans h₄⟩
  obtain ⟨b,a,hb,ha,he,h₂,h₁,h₄,h₃,h₆,h₅,h₇⟩ := build hn hv hv' hu hu' hc.symm hv₃ hu₂
  refine ⟨a,b,ha,hb,by omega,h₁,h₂,h₅,h₆,?_⟩
  intro r hr hl hm'
  by_cases heq : r=3
  · subst r; exact ⟨fun _ => h₇,fun hh => (h hh).elim⟩
  have ht := hd r hr (by omega) hm'
  exact ⟨fun hh => (ht.1 hh).trans h₃,fun hh => (ht.2 hh).trans h₄⟩


lemma pattern {n m : ℕ} (hm : 0 < m) (hn : 100*m^4 < n)
    (S : Finset ℕ) (hs : S ⊆ (m.primeFactors.filter fun r => 3 < r ∧ ¬ r ∣ 2*n ∧ ¬ r ∣ 2*n+1 ∧ ¬ r ∣ 2*n-1)) :
    ∃ z ∈ {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧ z.1.Coprime m ∧ z.2.Coprime m},
      ∀ r ∈ (m.primeFactors.filter fun r => 3 < r ∧ ¬ r ∣ 2*n ∧ ¬ r ∣ 2*n+1 ∧ ¬ r ∣ 2*n-1), r ∈ S ↔ r ∣ z.2-1 := by
  let P := fun r : ℕ => r ∣ 2*n+1 ∨ r ∈ S
  obtain ⟨a,b,ha,hb,he,h₁,h₂,h₃,h₄,hd⟩ := place hm hn P
  let p := a-1
  let q := b+1
  have hp : p+1=a := by unfold p; omega
  have hq : q=b+1 := rfl
  have hc (r : ℕ) (hr : r.Prime) (h : r ∣ m) : ¬ r ∣ p ∧ ¬ r ∣ q := by
    have := hr.two_le
    by_cases h' : r=2
    · subst r; constructor <;> omega
    obtain ⟨ha',hb'⟩ := hd r hr (by omega) h
    by_cases hP : P r
    · have hbd := hb' hP
      constructor
      · intro hpd
        have hv : r ∣ 2*n-1 := by rw [show 2*n-1=p+b by omega]; exact dvd_add hpd hbd
        rcases hP with hN|hS
        · rw [show 2*n+1=2*n-1+2 by omega] at hN
          have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right hv).mpr hN)
          omega
        exact (mem_filter.mp (hs hS)).2.2.2.2 hv
      intro hqd
      exact hr.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hbd).mpr hqd))
    have had := ha' hP
    constructor
    · intro hpd
      rw [← hp] at had
      exact hr.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hpd).mpr had))
    intro hqd
    apply hP
    left
    rw [show 2*n+1=a+q by omega]
    exact dvd_add had hqd
  refine ⟨(p,q),⟨by change 1 < p; omega,by change 1 < q; omega,
    by change p+q=2*n; omega,by change IsPractical (p+1); rwa [hp],
    by change IsPractical (b+1-1); simpa using h₂,
    Nat.coprime_of_dvd fun r hr h h' => (hc r hr h').1 h,
    Nat.coprime_of_dvd fun r hr h h' => (hc r hr h').2 h⟩,?_⟩
  intro r hr
  obtain ⟨h,hl,ht,hu,_⟩ := mem_filter.mp hr
  have hv := Nat.mem_primeFactors.mp h
  obtain ⟨ha',hb'⟩ := hd r hv.1 (by omega) hv.2.1
  change r ∈ S ↔ r ∣ b+1-1
  rw [Nat.add_sub_cancel]
  refine ⟨fun hS => hb' (Or.inr hS),fun hdb => ?_⟩
  by_contra hS
  apply ht
  rw [← he]
  exact dvd_add (ha' (not_or.mpr ⟨hu,hS⟩)) hdb

/-- Primes not dividing 2n or either neighbour give independent choices
of which practical shift they divide, hence distinct representations. -/
theorem rough_count {n m : ℕ} (hm : 0 < m) (hn : 100*m^4 < n) :
    2^(m.primeFactors.filter fun r => 3 < r ∧ ¬ r ∣ 2*n ∧ ¬ r ∣ 2*n+1 ∧ ¬ r ∣ 2*n-1).card ≤ {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧ z.1.Coprime m ∧ z.2.Coprime m}.ncard := by
  classical
  let P := (m.primeFactors.filter fun r => 3 < r ∧ ¬ r ∣ 2*n ∧ ¬ r ∣ 2*n+1 ∧ ¬ r ∣ 2*n-1)
  let G := {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧ z.1.Coprime m ∧ z.2.Coprime m}
  have hf : G.Finite := (Set.finite_Iic (2*n,2*n)).subset fun ⟨p,q⟩ h => by
    have he : p+q=2*n := h.2.2.1
    exact Prod.mk_le_mk.mpr ⟨by omega,by omega⟩
  choose! f h₁ h₂ using fun (S : Finset ℕ) (h : S ⊆ P) => pattern hm hn S h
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


/-- Both summands survive trial division through s. As usual a small
prime is itself kept, even though it divides the primorial. -/
theorem logarithmic_sieve {n s : ℕ} (hn : 100*256^s < n) :
    let m := primorial s
    2^(m.primeFactors.filter fun r => 3 < r ∧ ¬ r ∣ 2*n ∧ ¬ r ∣ 2*n+1 ∧ ¬ r ∣ 2*n-1).card ≤
    {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧
      (z.1.Coprime m ∨ z.1.Prime) ∧ (z.2.Coprime m ∨ z.2.Prime)}.ncard := by
  intro m
  have hm : 100*m^4 < n := by
    calc
      _ ≤ 100*(4^s)^4 := by
        have : m ≤ 4^s := primorial_le_four_pow s
        gcongr
      _ = 100*256^s := by
        rw [show (256:ℕ)=4^4 by decide,← pow_mul 4 4 s,mul_comm 4 s,pow_mul 4 s 4]
      _ < n := hn
  refine (rough_count (primorial_pos s) hm).trans (Set.ncard_le_ncard ?_ ?_)
  · rintro z ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅,Or.inl h₆,Or.inl h₇⟩
  exact (Set.finite_Iic (2*n,2*n)).subset fun ⟨p,q⟩ h => by
    have he : p+q=2*n := h.2.2.1
    exact Prod.mk_le_mk.mpr ⟨by omega,by omega⟩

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

lemma prime_survives {p : ℕ} (hp : p.Prime) : p < p.minFac^3 := by
  rw [hp.minFac_eq]
  have := hp.two_le
  nlinarith [Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)]

lemma no_product {p : ℕ} (hp : p.Prime) :
    ¬ ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p := by
  rintro ⟨r,t,hr,ht,_,_,rfl⟩
  exact (Nat.not_prime_mul hr.ne_one ht.ne_one) hp

/-- Can one push the logarithmic sieve to the cube root in both coordinates? -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    let s := Nat.log 256 ((n-1)/100)
    let m := primorial s
    let G := {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧
      (z.1.Coprime m ∨ z.1.Prime) ∧ (z.2.Coprime m ∨ z.2.Prime)}
    (100 < n → 2^(m.primeFactors.filter fun r => 3 < r ∧ ¬ r ∣ 2*n ∧ ¬ r ∣ 2*n+1 ∧ ¬ r ∣ 2*n-1).card ≤ G.ncard) →
    {z ∈ G | z.1.minFac^3 ≤ z.1 ∨ z.2.minFac^3 ≤ z.2}.ncard < G.ncard

/-- The two semiprime events together do not exhaust the survivors.
The union counts pairs with two composite entries only once. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    let T := {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧ z.1 < z.1.minFac^3 ∧ z.2 < z.2.minFac^3}
    T.Nonempty → {z ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=z.1) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=z.2)}.ncard < T.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209320.main := by
  intro h₁ h₂ n hn
  let s := Nat.log 256 ((n-1)/100)
  let m := primorial s
  let G := {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧
      (z.1.Coprime m ∨ z.1.Prime) ∧ (z.2.Coprime m ∨ z.2.Prime)}
  have h₀ : 100 < n → 2^(m.primeFactors.filter fun r => 3 < r ∧ ¬ r ∣ 2*n ∧ ¬ r ∣ 2*n+1 ∧ ¬ r ∣ 2*n-1).card ≤ G.ncard := by
    intro h
    have hv : 256^s ≤ (n-1)/100 := Nat.pow_log_le_self _ (by omega)
    exact logarithmic_sieve (s:=s) (by omega)
  have hg : {z ∈ G | z.1.minFac^3 ≤ z.1 ∨ z.2.minFac^3 ≤ z.2}.ncard < G.ncard := h₁ n hn h₀
  let T := {z : ℕ × ℕ | 1 < z.1 ∧ 1 < z.2 ∧ z.1+z.2=2*n ∧
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ∧ z.1 < z.1.minFac^3 ∧ z.2 < z.2.minFac^3}
  have hne : T.Nonempty := by
    by_contra h
    have he : {z ∈ G | z.1.minFac^3 ≤ z.1 ∨ z.2.minFac^3 ≤ z.2} = G := by
      ext z
      refine ⟨fun h => h.1,fun hz => ⟨hz,?_⟩⟩
      by_contra! hh
      obtain ⟨a,b,c,d,e,_⟩ := hz
      exact h ⟨z,a,b,c,d,e,hh.1,hh.2⟩
    rw [he] at hg
    exact hg.false
  have ht : {z ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=z.1) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=z.2)}.ncard < T.ncard := h₂ n hn hne
  by_contra h
  have he : {z ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=z.1) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=z.2)} = T := by
    ext z
    refine ⟨fun h => h.1,fun hz => ⟨hz,?_⟩⟩
    obtain ⟨a,b,c,d,e,u,v⟩ := hz
    by_cases hp : z.1.Prime
    · exact Or.inr (prime_pair b (fun hq => h ⟨z.1,z.2,c,hp,hq,d,e⟩) v)
    exact Or.inl (prime_pair a hp u)
  rw [he] at ht
  exact ht.false

theorem equivalence : (∀ n : ℕ, 2 < n →
    ∃ p q : ℕ, p+q=2*n ∧ p.Prime ∧ q.Prime ∧ IsPractical (p+1) ∧ IsPractical (q-1)) ↔
    H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  constructor
  · intro n hn s m G _
    obtain ⟨p,q,he,hp,hq,a,b⟩ := h n hn
    have hf : G.Finite := (Set.finite_Iic (2*n,2*n)).subset fun ⟨p,q⟩ h => by
      have he : p+q=2*n := h.2.2.1
      exact Prod.mk_le_mk.mpr ⟨by omega,by omega⟩
    apply Set.ncard_lt_ncard _ hf
    refine ⟨fun _ h => h.1,fun hh => ?_⟩
    have hg : (p,q) ∈ G := ⟨hp.one_lt,hq.one_lt,he,a,b,Or.inr hp,Or.inr hq⟩
    exact (hh hg).2.elim (prime_survives hp).not_ge (prime_survives hq).not_ge
  intro n hn T _
  obtain ⟨p,q,he,hp,hq,a,b⟩ := h n hn
  have hf : T.Finite := (Set.finite_Iic (2*n,2*n)).subset fun ⟨p,q⟩ h => by
    have he : p+q=2*n := h.2.2.1
    exact Prod.mk_le_mk.mpr ⟨by omega,by omega⟩
  apply Set.ncard_lt_ncard _ hf
  refine ⟨fun _ h => h.1,fun hh => ?_⟩
  have ht : (p,q) ∈ T := ⟨hp.one_lt,hq.one_lt,he,a,b,prime_survives hp,prime_survives hq⟩
  exact (hh ht).2.elim (no_product hp) (no_product hq)

-- Attribution for the earlier files used above, in order of the PRs
-- #386292 (bounded_coefficients), #386394 (split_modulus) and
-- #386552 (practical bases, count and residual factorization).
-- Source: https://oeis.org/A210528, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Source: https://oeis.org/A208243, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @eltociear, statement. @kumagi, this reduction.
-- Source: https://oeis.org/A208249, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @kumagi, this reduction.

end OMA.R_oeis_a209320_R3
