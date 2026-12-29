import OMAStatements.S_oeis_a208243

-- Reduction oeis-a208243.R2 of A208243
-- Source: https://oeis.org/A208243, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @eltociear, statement. @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- Further practical-number lemmas adapted from @kumagi #386292.
-- See G. Melfi, JNT 56 (1996), 205-210, on practical twins.

/-!
Prescribe the small prime divisors of opposite sides of a practical
twin pair. The resulting uniform bound gives local representations in
short multiplicative intervals. Dirichlet's theorem then gives actual
representations in every odd residue class, with both summands large.
-/

namespace OMA.R_oeis_a208243_R2
open OMA.S_oeis_a208243 Finset

private lemma practical_one : IsPractical 1 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hk' : k ≤ 1 := by simpa [ArithmeticFunction.sigma_one_apply] using hk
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

private lemma practical_mul_prime {a p : ℕ} (ha : IsPractical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : IsPractical (a * p) := by
  simp only [IsPractical,ArithmeticFunction.sigma_one_apply] at ha ⊢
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

theorem practical_mul {a t : ℕ} (ha : IsPractical a) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : IsPractical (a*t) := by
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

lemma binary_base (K : ℕ) : IsPractical (2^K) := by
  induction K with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have := ih.1
    omega

lemma triple_sigma {e : ℕ} (he : 0 < e) :
    3*e ≤ ∑ t ∈ (2*e).divisors,t := by
  have hs : ({e,2*e} : Finset ℕ) ⊆ (2*e).divisors := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    apply Nat.mem_divisors.mpr
    exact ⟨by rcases ht with rfl|rfl <;> simp,by positivity⟩
  have h := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
  rw [sum_insert (by simp; omega),sum_singleton] at h
  omega

lemma ternary_base (j : ℕ) : IsPractical (2*3^j) := by
  induction j with
  | zero => simpa using binary_base 1
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have : 0 < (3:ℕ)^j := by positivity
    omega

lemma window {u r L : ℕ} (hu : 0 < u) (hr : 1 < r) (hl : u ≤ L) :
    ∃ i : ℕ, L < u*r^i ∧ u*r^i ≤ r*L ∧ 0 < i := by
  let F := fun i : ℕ => u*r^i ≤ L
  let k := Nat.findGreatest F L
  have hk : u*r^k ≤ L := Nat.findGreatest_spec (Nat.zero_le _) (show F 0 by simpa [F])
  have hx : k < r^k := Nat.lt_pow_self hr
  have := Nat.le_mul_of_pos_left (r^k) hu
  have hh : ¬ F (k+1) := Nat.findGreatest_is_greatest (show k < k+1 by omega) (by omega)
  unfold F at hh
  refine ⟨k+1,by omega,?_,by omega⟩
  rw [pow_succ,← mul_assoc,mul_comm (u*r^k)]
  exact Nat.mul_le_mul_left _ hk

/-- Move the CRT solution one full period. This gives a lower bound
as well as an upper bound, including when one residue is tiny. -/
lemma bridge {d e : ℕ} (hd : IsPractical (2*d)) (he : IsPractical (2*e))
    (hc : d.Coprime e) (h₁ : 2*e ≤ 3*d) (h₂ : 2*d ≤ 3*e) :
    ∃ q : ℕ, 2*(d*e) ≤ q ∧ q < 4*(d*e) ∧ IsPractical q ∧ IsPractical (q+2) ∧
      2*d ∣ q ∧ 2*e ∣ q+2 := by
  have hd' := Nat.pos_of_mul_pos_left hd.1
  have he' := Nat.pos_of_mul_pos_left he.1
  let z := Nat.chineseRemainder hc 0 (e-1)
  have hz : z.val < d*e := Nat.chineseRemainder_lt_mul hc _ _ hd'.ne' he'.ne'
  have hx := Nat.modEq_zero_iff_dvd.mp z.property.1
  have hy : e ∣ z.val+1 := by
    have hv := z.property.2.add_right 1
    rw [Nat.sub_add_cancel he'] at hv
    exact (hv.dvd_iff (dvd_refl e)).mpr (dvd_refl e)
  obtain ⟨x,hx⟩ := dvd_add hx (dvd_mul_right d e)
  obtain ⟨y,hy⟩ := dvd_add hy (dvd_mul_left e d)
  have hv : 0 < d*e := by positivity
  have hl : 0 < x := Nat.pos_of_mul_pos_left (show 0 < d*x by omega)
  have hu : 0 < y := Nat.pos_of_mul_pos_left (show 0 < e*y by omega)
  have hxl : x ≤ 2*e := Nat.le_of_mul_le_mul_left (by nlinarith) hd'
  have hyl : y ≤ 2*d := Nat.le_of_mul_le_mul_left (by nlinarith) he'
  have hq : 2*(z.val+d*e)=2*d*x := by rw [hx,mul_assoc]
  have ht : 2*(z.val+d*e)+2=2*e*y := by rw [mul_assoc,← hy]; ring
  refine ⟨2*(z.val+d*e),by omega,by omega,?_,?_,⟨x,hq⟩,⟨y,ht⟩⟩
  · rw [hq]
    apply practical_mul hd hl
    have := triple_sigma hd'
    omega
  rw [ht]
  apply practical_mul he hu
  have := triple_sigma he'
  omega

/-- Allocate the 2-adic and 3-adic parts independently of u and v. -/
lemma balanced {u v L : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hul : 3*u^2 ≤ L) (hvl : 3*v^2 ≤ L)
    (hc : u.Coprime v) (hu3 : u.Coprime 3) (hv2 : v.Coprime 2) :
    ∃ d e : ℕ, IsPractical (2*d) ∧ IsPractical (2*e) ∧ d.Coprime e ∧
      2*e ≤ 3*d ∧ 2*d ≤ 3*e ∧ L^2 < 2*(d*e) ∧ 4*(d*e) ≤ 48*L^2 ∧
      u ∣ d ∧ v ∣ e ∧ 2 ∣ d ∧ 3 ∣ e := by
  obtain ⟨j,he,he',hj⟩ := window hv (by decide : 1 < 3) (by nlinarith : v ≤ L)
  let e := v*3^j
  obtain ⟨i,hd,hd',hi⟩ := window (by omega : 0 < 3*u) (by decide : 1 < 2)
    (by unfold e; nlinarith : 3*u ≤ 2*e)
  let d := u*2^i
  rw [mul_assoc] at hd hd'
  change 2*e < 3*d at hd
  change 3*d ≤ 2*(2*e) at hd'
  change L < e at he
  change e ≤ 3*L at he'
  refine ⟨d,e,?_,?_,?_,by omega,by omega,?_,?_,dvd_mul_right _ _,dvd_mul_right _ _,
    (dvd_pow_self _ hi.ne').trans (dvd_mul_left _ _),(dvd_pow_self _ hj.ne').trans (dvd_mul_left _ _)⟩
  · have ha : u ≤ 2^i := Nat.le_of_mul_le_mul_left (by unfold d at hd; nlinarith) hu
    unfold d
    rw [mul_comm u,← mul_assoc]
    have hp : IsPractical (2*2^i) := by rw [mul_comm,← pow_succ]; exact binary_base _
    apply practical_mul hp hu
    have := sigma_lower hp.1
    omega
  · have ha : v ≤ 3^j := Nat.le_of_mul_le_mul_left (by unfold e at he; nlinarith) hv
    unfold e
    rw [mul_comm v,← mul_assoc]
    apply practical_mul (ternary_base j) hv
    have := sigma_lower (ternary_base j).1
    omega
  · exact (hc.mul_right (hu3.pow_right j)).mul_left
      ((hv2.symm.pow_left i).mul_right ((by decide : Nat.Coprime 2 3).pow i j))
  · nlinarith [Nat.mul_le_mul_right e hd.le]
  · have : d ≤ 4*L := by omega
    nlinarith [Nat.mul_le_mul this he']


lemma split_modulus {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ m ∧ 0 < v ∧ v ≤ m ∧ u.Coprime v ∧
      u.Coprime 2 ∧ u.Coprime 3 ∧ v.Coprime 2 ∧ v.Coprime 3 ∧
      ∀ r : ℕ, r.Prime → 3 < r → r ∣ m → (¬ r ∣ N → r ∣ u) ∧ (r ∣ N → r ∣ v) := by
  let A := m.primeFactors.filter fun p => 3 < p ∧ ¬p ∣ N
  let B := m.primeFactors.filter fun p => 3 < p ∧ p ∣ N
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
  have h₁ (r : ℕ) (hr : r.Prime) (hd : r ∣ u) : 3 < r ∧ ¬ r ∣ N := by
    have h := Nat.mem_primeFactors.mpr ⟨hr,hd,hu'.ne'⟩
    rw [hA] at h
    exact (mem_filter.mp h).2
  have h₂ (r : ℕ) (hr : r.Prime) (hd : r ∣ v) : 3 < r ∧ r ∣ N := by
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

/-- Twin practical numbers with arbitrary disjoint assignments of
prime factors above three, and either orientation at three. -/
theorem prescribed_twins {m L : ℕ} (hm : 0 < m) (hL : 3*m^2 ≤ L) (N : ℕ) :
    ∃ q : ℕ, L^2 < q ∧ q < 48*L^2 ∧ IsPractical q ∧ IsPractical (q+2) ∧ 2 ∣ q ∧
      ∀ r : ℕ, r.Prime → 2 < r → r ∣ m → (¬ r ∣ N → r ∣ q) ∧ (r ∣ N → r ∣ q+2) := by
  obtain ⟨u,v,hu,hu',hv,hv',hc,hu2,hu3,hv2,hv3,hpart⟩ := split_modulus hm N
  have hl : 3*u^2 ≤ L := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' 2)).trans hL
  have ht : 3*v^2 ≤ L := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv' 2)).trans hL
  by_cases hn : 3 ∣ N
  · obtain ⟨d,e,hd,he,hco,ha,hb,h₁,h₂,hud,hve,_,h₃⟩ := balanced hu hv hl ht hc hu3 hv2
    obtain ⟨q,hq,hq',hp,hp',h₄,h₅⟩ := bridge hd he hco ha hb
    have hdq := (dvd_mul_left d 2).trans h₄
    have heq := (dvd_mul_left e 2).trans h₅
    refine ⟨q,h₁.trans_le hq,hq'.trans_le h₂,hp,hp',(dvd_mul_right _ _).trans h₄,?_⟩
    intro r hr hr' hm'
    by_cases h : r=3
    · subst r
      exact ⟨fun hh => (hh hn).elim,fun _ => h₃.trans heq⟩
    obtain ⟨h₆,h₇⟩ := hpart r hr (by omega) hm'
    exact ⟨fun hh => (h₆ hh).trans (hud.trans hdq),fun hh => (h₇ hh).trans (hve.trans heq)⟩
  obtain ⟨d,e,hd,he,hco,ha,hb,h₁,h₂,hvd,hue,_,h₃⟩ := balanced hv hu ht hl hc.symm hv3 hu2
  obtain ⟨q,hq,hq',hp,hp',h₄,h₅⟩ := bridge he hd hco.symm hb ha
  rw [mul_comm e d] at hq hq'
  have heq := (dvd_mul_left e 2).trans h₄
  have hdq := (dvd_mul_left d 2).trans h₅
  refine ⟨q,h₁.trans_le hq,hq'.trans_le h₂,hp,hp',(dvd_mul_right _ _).trans h₄,?_⟩
  intro r hr hr' hm'
  by_cases h : r=3
  · subst r
    exact ⟨fun _ => h₃.trans heq,fun hh => (hn hh).elim⟩
  obtain ⟨h₆,h₇⟩ := hpart r hr (by omega) hm'
  exact ⟨fun hh => (h₆ hh).trans (hue.trans heq),fun hh => (h₇ hh).trans (hvd.trans hdq)⟩

theorem local_sieve {m L N : ℕ} (hm : 0 < m) (hL : 3*m^2 ≤ L) (ho : Odd N) :
    ∃ q : ℕ, L^2 < q ∧ q < 48*L^2 ∧ IsPractical q ∧ IsPractical (q+2) ∧ 2 ∣ q ∧
      ∀ T : ℕ, q ≤ T → T ≡ N [MOD m] → (T-q).Coprime m := by
  obtain ⟨q,hl,hu,hp,hp',he,hg⟩ := prescribed_twins hm hL N
  refine ⟨q,hl,hu,hp,hp',he,?_⟩
  intro T ht hT
  apply Nat.coprime_of_dvd
  intro r hr hd hdm
  have hv : r ∣ q ↔ r ∣ N := by
    rw [← hT.dvd_iff hdm,← Nat.sub_add_cancel ht]
    exact Nat.dvd_add_iff_right hd
  have hr' : 2 < r := by
    have := hr.two_le
    by_contra! hh
    rw [show r=2 by omega] at hv
    have := hv.mp he
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨ha,hb⟩ := hg r hr hr' hdm
  by_cases hn : r ∣ N
  · have := Nat.le_of_dvd (by decide : 0 < 2)
      ((Nat.dvd_add_iff_right (hv.mpr hn)).mpr (hb hn))
    omega
  exact hn (hv.mp (ha hn))


/-- For every odd target residue, a single arbitrarily large twin
offset works with unboundedly many primes in that progression. -/
theorem on_progressions (N m B : ℕ) (ho : Odd N) (hm : 0 < m) :
    ∃ q : ℕ, B < q ∧ IsPractical q ∧ IsPractical (q+2) ∧
      ∀ C : ℕ, ∃ p n : ℕ, C < p ∧ p.Prime ∧ 3 ≤ n ∧ 2*n-1=p+q ∧ 2*n-1 ≡ N [MOD m] := by
  let L := 3*m^2+B+1
  obtain ⟨q,hq,_,hp,ht,he,hc⟩ := local_sieve hm (show 3*m^2 ≤ L by unfold L; omega) ho
  have hl : B < L := by unfold L; omega
  have := Nat.le_self_pow (by decide : 2 ≠ 0) L
  refine ⟨q,by omega,hp,ht,?_⟩
  intro C
  let T := N+m*q
  have hT : T ≡ N [MOD m] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m q)).add_left N
    rwa [add_zero] at h
  have hle : q ≤ T := (Nat.le_mul_of_pos_left q hm).trans (Nat.le_add_left _ _)
  obtain ⟨p,hp',hpr,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (C+4) hm.ne' (hc T hle hT)
  have hodd := hpr.eq_two_or_odd
  have heq : 2*((p+q+1)/2)-1=p+q := by omega
  refine ⟨p,(p+q+1)/2,by omega,hpr,by omega,heq,?_⟩
  rw [heq]
  have h := hr.add_right q
  rw [Nat.sub_add_cancel hle] at h
  exact h.trans hT

/-- Offsets constructed at geometrically separated scales are distinct.
This lower bound holds for each individual target. -/
theorem survivors {N s : ℕ} (ho : Odd N) (hsize : 432*12544^s+2 ≤ N) :
    s+1 ≤ {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p.Coprime (primorial s)}.ncard := by
  let m := primorial s
  let L := fun i : ℕ => 3*m^2*7^i
  have hm : 0 < m := primorial_pos s
  have hL (i : ℕ) : 3*m^2 ≤ L i := Nat.le_mul_of_pos_right _ (by positivity)
  choose q hl hu hp ht _ hc using fun i : ℕ => local_sieve hm (hL i) ho
  have hbound (i : ℕ) (hi : i ≤ s) : q i+2 ≤ N := by
    have hv : 48*(L i)^2 ≤ 432*12544^s := by
      calc
        _ = 432*(m^4*(7^i)^2) := by unfold L; ring
        _ ≤ 432*((4^s)^4*(7^s)^2) := by
          have : m ≤ 4^s := primorial_le_four_pow _
          gcongr
          decide
        _ = _ := by
          rw [← pow_mul,← pow_mul,mul_comm s 4,mul_comm s 2,pow_mul,pow_mul 7,← mul_pow]
          rfl
    have := hu i
    omega
  have hlt (i j : ℕ) (h : i < j) : q i < q j := by
    have hv : 7*L i ≤ L j := by
      unfold L
      rw [show 7*(3*m^2*7^i)=3*m^2*7^(i+1) by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
    have hz := Nat.pow_le_pow_left hv 2
    nlinarith [hu i,hl j]
  let G := {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p.Coprime (primorial s)}
  have hf : G.Finite := (Set.finite_Iio N).subset fun _ h => h.2.1
  let f := fun i => N-q i
  have hmap : Set.MapsTo f (Set.Iio (s+1)) G := by
    intro i hi
    have hb := hbound i (Nat.le_of_lt_succ hi)
    have hh := (hp i).1
    change 1 < N-q i ∧ N-q i < N ∧ IsPractical (N-(N-q i)) ∧
      IsPractical (N-(N-q i)+2) ∧ (N-q i).Coprime m
    rw [Nat.sub_sub_self (by omega : q i ≤ N)]
    exact ⟨by omega,by omega,hp i,ht i,hc i N (by omega) (Nat.ModEq.refl _)⟩
  have hi : Set.InjOn f (Set.Iio (s+1)) := by
    intro i hi j hj he
    have := hbound i (Nat.le_of_lt_succ hi)
    have := hbound j (Nat.le_of_lt_succ hj)
    unfold f at he
    rcases lt_trichotomy i j with h|h|h
    · have := hlt i j h
      omega
    · exact h
    have := hlt j i h
    omega
  simpa only [Set.ncard_Iio_nat] using Set.ncard_le_ncard_of_injOn f hmap hi hf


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
include squares and each bad complement occurs exactly once. -/
theorem semiprime_count (N : ℕ) :
    let T := {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p < p.minFac^3}
    {p ∈ T | p.Prime}.ncard + {z : ℕ × ℕ | z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      z.1*z.2 < N ∧ IsPractical (N-z.1*z.2) ∧ IsPractical (N-z.1*z.2+2)}.ncard = T.ncard := by
  intro T
  let D := {z : ℕ × ℕ | z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      z.1*z.2 < N ∧ IsPractical (N-z.1*z.2) ∧ IsPractical (N-z.1*z.2+2)}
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
  have hf : T.Finite := (Set.finite_Iio N).subset fun _ h => h.2.1
  have him : f '' D = {p ∈ T | ¬p.Prime} := by
    ext p
    constructor
    · rintro ⟨⟨r,t⟩,⟨hr,ht,hl,hu,hb,hp,hq⟩,rfl⟩
      change Nat.Prime r at hr
      change Nat.Prime t at ht
      change t < r^2 at hu
      have hv := pair_least hr ht hl
      have hlt : r < r*t := by nlinarith [hr.two_le,ht.two_le]
      refine ⟨⟨hr.one_lt.trans hlt,hb,hp,hq,?_⟩,?_⟩
      · change r*t < (r*t).minFac^3
        rw [hv,pow_succ']
        exact Nat.mul_lt_mul_of_pos_left hu hr.pos
      intro h
      exact hlt.ne (hv.symm.trans (Nat.Prime.minFac_eq h))
    rintro ⟨⟨hl,ht,hp,hq,hu⟩,hc⟩
    obtain ⟨r,t,hr,hv,ha,hb,rfl⟩ := prime_pair hl hc hu
    exact ⟨(r,t),⟨hr,hv,ha,hb,ht,hp,hq⟩,rfl⟩
  have hsub : f '' D ⊆ T := by rw [him]; exact fun _ h => h.1
  have hd : T \ (f '' D) = {p ∈ T | p.Prime} := by
    rw [him]
    ext p
    simp only [Set.mem_sdiff,Set.mem_ofPred_eq]
    tauto
  rw [← hd,← hi.ncard_image]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub hf


/-- In the indexing convention of A208243, every arithmetic progression
of indices contains unbounded solutions with both summands large. -/
theorem indices (j m B : ℕ) (hm : 0 < m) :
    ∃ n p q : ℕ, B < n ∧ 3 ≤ n ∧ n ≡ j [MOD m] ∧ B < p ∧ B < q ∧
      p.Prime ∧ IsPractical q ∧ IsPractical (q+2) ∧ 2*n-1=p+q := by
  have ho : Odd (2*(j+m)-1) := by rw [Nat.odd_iff]; omega
  obtain ⟨q,hq,h₁,h₂,h⟩ := on_progressions _ (2*m) B ho (by omega)
  obtain ⟨p,n,hp,hpr,hn,he,hr⟩ := h B
  have hv := hr.add_right 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n),Nat.sub_add_cancel (by omega : 1 ≤ 2*(j+m))] at hv
  have hx : n ≡ j+m [MOD m] := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) hv
  have hy : j+m ≡ j [MOD m] := by
    simp
  exact ⟨n,p,q,by omega,hn,hx.trans hy,hp,hq,hpr,h₁,h₂,he⟩

lemma initial_count {N : ℕ} (hn : 5 ≤ N) (ho : Odd N) :
    let s := Nat.log 12544 ((N-2)/432)
    s+1 ≤ {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p.Coprime (primorial s)}.ncard := by
  intro s
  by_cases h : (N-2)/432=0
  · have hs : s=0 := by unfold s; rw [h]; simp
    rw [hs,zero_add]
    apply Set.ncard_pos ((Set.finite_Iio N).subset (fun _ h => h.2.1)) |>.mpr
    refine ⟨N-2,by omega,by omega,?_,?_,?_⟩
    · rw [show N-(N-2)=2 by omega]
      exact binary_base 1
    · rw [show N-(N-2)=2 by omega]
      exact binary_base 2
    simp
  apply survivors ho
  have hp : 12544^s ≤ (N-2)/432 := Nat.pow_log_le_self _ h
  omega

/-- Push the cutoff from s to the cube root of the complement.
There are already at least s+1 offsets after the initial sieve. -/
def H1 : Prop :=
  ∀ N : ℕ, 5 ≤ N → Odd N →
    let s := Nat.log 12544 ((N-2)/432)
    (∀ p : ℕ, p.Prime → p < N → IsPractical (N-p) → IsPractical (N-p+2) → s < p) →
    let G := {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p.Coprime (primorial s)}
    s+1 ≤ G.ncard →
    {p ∈ G | p.minFac^3 ≤ p}.ncard < G.ncard

/-- Bound the balanced semiprimes in the remaining population.
Both prime factors are counted with multiplicity, in nondecreasing order. -/
def H2 : Prop :=
  ∀ N : ℕ, 5 ≤ N → Odd N →
    let T := {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p < p.minFac^3}
    T.Nonempty → {z : ℕ × ℕ | z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧
      z.1*z.2 < N ∧ IsPractical (N-z.1*z.2) ∧ IsPractical (N-z.1*z.2+2)}.ncard < T.ncard

lemma prime_survives {p : ℕ} (hp : p.Prime) : p < p.minFac^3 := by
  rw [hp.minFac_eq]
  have := hp.two_le
  nlinarith [Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208243.main := by
  intro h₁ h₂ n hn
  let N := 2*n-1
  have hl : 5 ≤ N := by unfold N; omega
  have ho : Odd N := by rw [Nat.odd_iff]; unfold N; omega
  let s := Nat.log 12544 ((N-2)/432)
  by_cases hsmall : ∀ p : ℕ, p.Prime → p < N → IsPractical (N-p) → IsPractical (N-p+2) → s < p
  case neg =>
    push Not at hsmall
    obtain ⟨p,hp,ht,ha,hb,_⟩ := hsmall
    exact ⟨p,N-p,hp,ha,hb,by unfold N at *; omega⟩
  let G := {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p.Coprime (primorial s)}
  have hgap : {p ∈ G | p.minFac^3 ≤ p}.ncard < G.ncard :=
    h₁ N hl ho hsmall (initial_count hl ho)
  let T := {p : ℕ | 1 < p ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) ∧
      p < p.minFac^3}
  have hne : T.Nonempty := by
    by_contra h
    have he : {p ∈ G | p.minFac^3 ≤ p}=G := by
      ext p
      refine ⟨fun h => h.1,fun hp => ⟨hp,?_⟩⟩
      by_contra! hh
      exact h ⟨p,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hh⟩
    rw [he] at hgap
    exact hgap.false
  have hs := h₂ N hl ho hne
  have he := semiprime_count N
  have hf : T.Finite := (Set.finite_Iio N).subset fun _ h => h.2.1
  have hpos : 0 < {p ∈ T | p.Prime}.ncard := by
    change {p ∈ T | p.Prime}.ncard + _ = T.ncard at he
    change _ < T.ncard at hs
    omega
  obtain ⟨p,⟨_,hp,ha,hb,_⟩,hpr⟩ :=
    (Set.ncard_pos (hf.subset (by exact fun _ h => h.1))).mp hpos
  exact ⟨p,N-p,hpr,ha,hb,by unfold N at *; omega⟩

theorem equivalence : (∀ n : ℕ, 3 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ IsPractical q ∧ IsPractical (q+2) ∧ 2*n-1=p+q) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  have hw (N : ℕ) (hl : 5 ≤ N) (ho : Odd N) :
      ∃ p : ℕ, p.Prime ∧ p < N ∧ IsPractical (N-p) ∧ IsPractical (N-p+2) := by
    have := Nat.odd_iff.mp ho
    obtain ⟨p,q,hp,hq,ht,he⟩ := h ((N+1)/2) (by omega)
    have := hq.1
    exact ⟨p,hp,by omega,by rwa [show N-p=q by omega],by rwa [show N-p=q by omega]⟩
  constructor
  · intro N hl ho s hsmall G _
    obtain ⟨p,hp,ht,ha,hb⟩ := hw N hl ho
    have hgt := hsmall p hp ht ha hb
    have hc : p.Coprime (primorial s) :=
      hp.coprime_iff_not_dvd.mpr fun hd => hgt.not_ge (hp.dvd_primorial_iff.mp hd)
    have hf : G.Finite := (Set.finite_Iio N).subset fun _ h => h.2.1
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun h => (prime_survives hp).not_ge
      (h (show p ∈ G from ⟨hp.one_lt,ht,ha,hb,hc⟩)).2⟩
  intro N hl ho T _
  obtain ⟨p,hp,ht,ha,hb⟩ := hw N hl ho
  have hf : T.Finite := (Set.finite_Iio N).subset fun _ h => h.2.1
  have hpos : 0 < {p ∈ T | p.Prime}.ncard := (Set.ncard_pos
    (hf.subset (fun _ h => h.1))).mpr ⟨p,⟨hp.one_lt,ht,ha,hb,prime_survives hp⟩,hp⟩
  have he := semiprime_count N
  change {p ∈ T | p.Prime}.ncard + _ = T.ncard at he
  omega

end OMA.R_oeis_a208243_R2
