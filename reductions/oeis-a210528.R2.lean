import OMAStatements.S_oeis_a210528

-- Reduction oeis-a210528.R2 of A210528
-- Source: https://oeis.org/A210528, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- Disjoint counts adapted from @kumagi #386123, #386165 and #386230.
-- Binary additivity theorem due to G. Melfi (JNT 56, 1996, 205-210).
-- Thanks to @perturbedmuffin for pointing out this theorem in the notes.

/-!
We construct representations with two practical summands using powers
of two and three. The same construction solves the sixth-power problem
for an infinite family by separating quadratic and quartic factors.
-/

namespace OMA.R_oeis_a210528_R2
open OMA.S_oeis_a210528 Finset

private lemma practical_one : Practical 1 := by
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

private lemma practical_mul_prime {a p : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p) := by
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

theorem practical_mul {a t : ℕ} (ha : Practical a) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : Practical (a*t) := by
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

theorem least_bound {M a b : ℕ} (h : Practical M) (he : M=a*b) (_hb : 1 < b) :
    b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
  by_contra! hgap
  let k := (∑ d ∈ a.divisors,d)+1
  have hk : k < b.minFac := hgap
  have hd : b.minFac ∣ M := (Nat.minFac_dvd b).trans (by rw [he]; exact dvd_mul_left _ _)
  have hsum : b.minFac ≤ ∑ d ∈ M.divisors,d := single_le_sum
    (fun x _ => Nat.zero_le x) (Nat.mem_divisors.mpr ⟨hd,h.1.ne'⟩)
  obtain ⟨s,hs,eq⟩ := h.2 k (hk.le.trans hsum)
  have hsub : s ⊆ a.divisors := by
    intro d dd
    have h₀ := (Nat.mem_divisors.mp (hs dd)).1
    have hpos := h.1
    rw [he] at h₀ hpos
    have hdk : d ≤ k := by rw [← eq]; exact single_le_sum (fun x _ => Nat.zero_le x) dd
    have hco : d.Coprime b := by
      by_contra hh
      obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have := Nat.minFac_le_of_dvd hp.two_le hpb
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h₀ hpos) hpd
      omega
    exact Nat.mem_divisors.mpr ⟨hco.dvd_of_dvd_mul_right h₀,
      (Nat.pos_of_mul_pos_right hpos).ne'⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  unfold k at eq
  omega


lemma binary_sum (k : ℕ) :
    (∑ d ∈ (2^k : ℕ).divisors,d)+1 = 2^(k+1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ,pow_succ 2 (k+1)]
    omega


lemma positive_iff (n : ℕ) : 0 < a n ↔ ∃ p q, P n p q := by
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    intro z hz
    have h : z.1+z.2=2*n := hz.1
    exact ⟨show z.1 ≤ 2*n by omega,show z.2 ≤ 2*n by omega⟩
  rw [a,Set.ncard_pos hf]
  exact ⟨fun ⟨z,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨p,q,h⟩ => ⟨(p,q),h⟩⟩

lemma even_practical {q : ℕ} (h : Practical q) (hl : 1 < q) : 2 ∣ q := by
  have hv := least_bound h (one_mul q).symm hl
  have hq := (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
  simp at hv
  rw [← show q.minFac = 2 by omega]
  exact Nat.minFac_dvd _

lemma binary_base (K : ℕ) : Practical (2^K) := by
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

lemma gap_size {M L x b : ℕ} (hM : M=2^L) (hx : Practical (M*x))
    (hb : 1 < b) (hg : (∑ d ∈ (M*x).divisors,d)+1 < b.minFac) :
    (2*M-1)*x+1 < b := by
  have hm : 0 < M := hM.symm ▸ (by positivity : 0 < 2^L)
  have hs := sigma_scale hm (Nat.pos_of_mul_pos_left hx.1)
  have h : (∑ d ∈ M.divisors,d) = 2*M-1 := by
    rw [hM]
    have := binary_sum L
    rw [pow_succ] at this
    omega
  rw [h] at hs
  have := Nat.le_of_dvd (by omega) (Nat.minFac_dvd b)
  omega

/-- Stop at the first prime too large to append. -/
theorem obstruction {M : ℕ} (hpr : Practical M) (m : ℕ) (hm : 0 < m) (hn : ¬Practical (M*m)) :
    ∃ x b : ℕ, m=x*b ∧ Practical (M*x) ∧ 1 < b ∧
      (∑ d ∈ (M*x).divisors,d)+1 < b.minFac := by
  suffices aux : ∀ b x : ℕ, m=x*b → Practical (M*x) →
      ∃ y c : ℕ, m=y*c ∧ Practical (M*y) ∧ 1 < c ∧
        (∑ d ∈ (M*y).divisors,d)+1 < c.minFac by
    exact aux m 1 (one_mul m).symm (by simpa using hpr)
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro x he hx
    have hb := Nat.pos_of_mul_pos_left (he ▸ hm : 0 < x*b)
    have hb' : 1 < b := by
      by_contra! h
      rw [show b=1 by omega,mul_one] at he
      exact hn (he.symm ▸ hx)
    by_cases hg : (∑ d ∈ (M*x).divisors,d)+1 < b.minFac
    · exact ⟨x,b,he,hx,hb',hg⟩
    have hp := Nat.minFac_prime (by omega : b ≠ 1)
    obtain ⟨c,hc⟩ := Nat.minFac_dvd b
    have hpos := Nat.pos_of_mul_pos_left (hc ▸ hb : 0 < b.minFac*c)
    refine ih c (by nlinarith [hp.two_le]) (x*b.minFac) (by rw [mul_assoc,← hc,← he]) ?_
    rw [← mul_assoc]
    exact practical_mul hx hp.pos (by omega)

/-- Two factorizations at a gap agree, even when the input was
not presented with its factors in increasing order. -/
lemma gap_order {M x b y c : ℕ} (hx : Practical (M*x)) (hy : Practical (M*y))
    (hg : (∑ d ∈ (M*x).divisors,d)+1 < b.minFac)
    (hk : (∑ d ∈ (M*y).divisors,d)+1 < c.minFac) (he : x*b=y*c)
    (hle : x ≤ y) : x=y := by
  have hx' := hx.1
  have hy' := hy.1
  have hxp := Nat.pos_of_mul_pos_left hx'
  have hyp := Nat.pos_of_mul_pos_left hy'
  have hmy := Nat.le_mul_of_pos_left y (Nat.pos_of_mul_pos_right hy')
  have hco : x.Coprime c := by
    apply Nat.coprime_of_dvd
    intro q hq hd hf
    have := Nat.le_of_dvd (by omega : 0 < x) hd
    have := Nat.minFac_le_of_dvd hq.two_le hf
    have := sigma_lower hy'
    omega
  obtain ⟨z,hz⟩ := hco.dvd_of_dvd_mul_right (show x ∣ y*c by rw [← he]; exact dvd_mul_right _ _)
  by_contra hne
  have hz' : 1 < z := by
    by_contra! ht
    interval_cases z <;> simp_all only [mul_zero,mul_one]; omega
  have he' : b=z*c := Nat.mul_left_cancel (by omega : 0 < x) (by rw [← mul_assoc,← hz,he])
  have hd : z.minFac ∣ b := (Nat.minFac_dvd z).trans (by rw [he']; exact dvd_mul_right _ _)
  have := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : z≠1)).two_le hd
  have := least_bound hy (show M*y=M*x*z by rw [hz,mul_assoc]) hz'
  omega

/-- Exact count, with no overlap or inclusion-exclusion corrections.
The first coordinate in the obstruction sum is smaller than sqrt(m/(2M-1)).
G can be any finite set of positive integers. -/
theorem exact_count {M L : ℕ} (hM : M=2^L) (hpr : Practical M) (G : Set ℕ) (hf : G.Finite) (hp : ∀ m ∈ G, 0 < m) :
    {m ∈ G | Practical (M*m)}.ncard +
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}.ncard = G.ncard := by
  let B := {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}
  let f := fun z : ℕ × ℕ => z.1*z.2
  have hi : Set.InjOn f B := by
    rintro ⟨x,b⟩ ⟨_,_,hx,hg⟩ ⟨y,c⟩ ⟨_,_,hy,hk⟩ he
    change x*b=y*c at he
    have hxy : x=y := by
      rcases le_total x y with h|h
      · exact gap_order hx hy hg hk he h
      · exact (gap_order hy hx hk hg he.symm h).symm
    have h₀ : 0 < x := Nat.pos_of_mul_pos_left hx.1
    subst y
    rw [Nat.mul_left_cancel (by omega : 0 < x) he]
  have he : G \ (f '' B) = {m ∈ G | Practical (M*m)} := by
    ext m
    constructor
    · rintro ⟨hm,hnot⟩
      refine ⟨hm,?_⟩
      by_contra h
      obtain ⟨x,b,he,hx,hb,hg⟩ := obstruction hpr m (hp m hm) h
      apply hnot
      exact ⟨(x,b),⟨he ▸ hm,gap_size hM hx hb hg,hx,hg⟩,he.symm⟩
    · rintro ⟨hm,hw⟩
      refine ⟨hm,?_⟩
      rintro ⟨⟨x,b⟩,⟨_,hb,hx,hg⟩,he⟩
      change x*b=m at he
      change (2*M-1)*x+1 < b at hb
      exact hg.not_ge (least_bound hw (show M*m=M*x*b by rw [← he,mul_assoc]) (by omega))
  have hsub : f '' B ⊆ G := by rintro _ ⟨z,hz,rfl⟩; exact hz.1
  rw [← he,← hi.ncard_image]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub hf

lemma power_window {n r : ℕ} (hn : 1 < n) (hr : 1 < r) :
    ∃ k : ℕ, (r^k)^2 < n ∧ n ≤ (r^k*r)^2 := by
  let F := fun k : ℕ => (r^k)^2 < n
  let k := Nat.findGreatest F n
  have h : (r^k)^2 < n := Nat.findGreatest_spec (Nat.zero_le _) (show F 0 by simpa [F] using hn)
  have hx : k < r^k := Nat.lt_pow_self hr
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (r^k)
  have hu : ¬ F (k+1) := Nat.findGreatest_is_greatest (show k<k+1 by omega) (by omega)
  refine ⟨k,h,?_⟩
  unfold F at hu
  rw [pow_succ r k] at hu
  omega

lemma bounded_coefficients {n d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hc : d.Coprime e) (h₁ : d^2 < n) (h₂ : n ≤ (d*2)^2)
    (h₃ : e^2 < n) (h₄ : n ≤ (e*3)^2) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ 4*d ∧ 0 < y ∧ y ≤ 3*e ∧ d*x+e*y=n := by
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
  suffices h : ∀ b a : ℕ, 0 < a → a ≤ 4*d → 0 < b → d*a+e*b=n →
      ∃ x y : ℕ, 0 < x ∧ x ≤ 4*d ∧ 0 < y ∧ y ≤ 3*e ∧ d*x+e*y=n from
    h y x hx' (by omega) hy' hxy
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a ha hu hb hab
    by_cases ht : b ≤ 3*e
    · exact ⟨a,b,ha,hu,hb,ht,hab⟩
    have hstep : a+e ≤ 4*d := by
      apply Nat.le_of_mul_le_mul_left _ hd
      nlinarith [Nat.mul_le_mul_left e (show d ≤ b by omega)]
    refine ih (b-d) (by omega) (a+e) (by omega) hstep (by omega) ?_
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left e (show d ≤ b by omega)
    rw [mul_add,mul_comm d e]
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

lemma ternary_base (j : ℕ) : Practical (2*3^j) := by
  induction j with
  | zero => simpa using binary_base 1
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have : 0 < (3:ℕ)^j := by positivity
    omega

/-- A coefficient-bounded version of Melfi's theorem for n>1. -/
theorem melfi {n : ℕ} (hn : 1 < n) :
    ∃ x y : ℕ, x+y=n ∧ 0 < x ∧ x ≤ y ∧ Practical (2*x) ∧ Practical (2*y) := by
  obtain ⟨i,hi,hi'⟩ := power_window hn (by decide : 1 < 2)
  obtain ⟨j,hj,hj'⟩ := power_window hn (by decide : 1 < 3)
  obtain ⟨a,b,ha,ha',hb,hb',he⟩ := bounded_coefficients (by positivity) (by positivity)
    ((by decide : Nat.Coprime 2 3).pow i j) hi hi' hj hj'
  have hu : Practical (2*(2^i*a)) := by
    rw [← mul_assoc, mul_comm 2 (2^i), ← pow_succ]
    apply practical_mul (binary_base _) ha
    rw [binary_sum,pow_succ 2 (i+1),pow_succ 2 i]
    omega
  have hv : Practical (2*(3^j*b)) := by
    rw [← mul_assoc]
    apply practical_mul (ternary_base _) hb
    have := triple_sigma (show 0 < (3:ℕ)^j by positivity)
    omega
  rcases le_total (2^i*a) (3^j*b) with h|h
  · exact ⟨_,_,he,by positivity,h,hu,hv⟩
  exact ⟨_,_,by rw [add_comm]; exact he,by positivity,h,hv,hu⟩


lemma append_small {a t : ℕ} (ha : Practical a) (ht : 0 < t) (hu : t ≤ a) :
    Practical (a*t) :=
  practical_mul ha ht (hu.trans ((sigma_lower ha.1).trans (Nat.le_succ _)))

lemma practical_pow {a : ℕ} (ha : Practical a) (k : ℕ) : Practical (a^k) := by
  induction k with
  | zero => simpa using practical_one
  | succ k ih =>
    by_cases h : k=0
    · simpa [h] using ha
    rw [pow_succ]
    exact append_small ih ha.1 (Nat.le_self_pow h _)

/-- Two practical multiples of the same base can pool their cofactors. -/
theorem pool {a x y : ℕ} (hx : Practical (a*x)) (hy : Practical (a*y)) :
    Practical (a*x*y) := by
  by_contra hn
  obtain ⟨u,b,he,_,hb,hgap⟩ := obstruction hx y (Nat.pos_of_mul_pos_left hy.1) hn
  have hl := least_bound hy (show a*y=a*u*b by rw [he,mul_assoc]) hb
  have hle := sum_divisors_mono_of_dvd (show 0 < a*x*u by
    have := Nat.pos_of_mul_pos_left hy.1
    have := Nat.pos_of_mul_pos_right (show 0 < u*b by omega)
    exact Nat.mul_pos hx.1 ‹0 < u›)
    (show a*u ∣ a*x*u from ⟨x,by ring⟩)
  omega

lemma diagonal {n : ℕ} (hn : Practical n) : 0 < a n := by
  apply (positive_iff n).mpr
  refine ⟨n,n,by ring,le_rfl,hn,hn,?_⟩
  have h := practical_pow hn 6
  rw [← mul_two]
  apply practical_mul h (by decide)
  have := sigma_lower h.1
  have := h.1
  omega

lemma sixth_factor {B x y : ℕ} (hb : Practical B) (hx : 0 < x)
    (hu : x^2+y^2 ≤ B) : Practical (B*(x^6+y^6)) := by
  let A := x^2+y^2
  let T := x^4+y^4-x^2*y^2
  have he : A*T=x^6+y^6 := by
    have hv : x^2*y^2 ≤ x^4+y^4 := by
      rcases le_total (x^2) (y^2) with h|h <;> nlinarith
    unfold A T
    rw [Nat.mul_sub]
    apply Nat.sub_eq_of_eq_add
    ring
  have hpos : 0 < A := by unfold A; positivity
  have ht := Nat.pos_of_mul_pos_left (show 0 < A*T by rw [he]; positivity)
  have ht' : T ≤ B*A := by
    calc
      T ≤ x^4+y^4 := Nat.sub_le _ _
      _ ≤ A*A := by unfold A; nlinarith [Nat.zero_le (x^2*y^2)]
      _ ≤ B*A := Nat.mul_le_mul_right _ hu
  rw [← he,← mul_assoc]
  exact append_small (append_small hb hpos hu) ht ht'

/-- A divisor at fourth-root scale suffices. No hypothesis on the
factorization of m is needed, and every practical pair for 2m lifts. -/
theorem large_divisor {d m : ℕ} (hd : Practical (2*d)) (hm : 1 < m) (hu : m ≤ (2*d)^3) :
    0 < a (d*m) := by
  obtain ⟨x,y,he,hx,hxy,h₁,h₂⟩ := melfi hm
  apply (positive_iff _).mpr
  refine ⟨2*d*x,2*d*y,by rw [← he]; ring,Nat.mul_le_mul_left _ hxy,pool hd h₁,pool hd h₂,?_⟩
  rw [mul_pow,mul_pow (2*d) y,← mul_add]
  apply sixth_factor (practical_pow hd 6) hx
  calc
    _ ≤ m^2 := by rw [← he]; nlinarith
    _ ≤ ((2*d)^3)^2 := Nat.pow_le_pow_left hu _
    _ = _ := by rw [← pow_mul]

lemma even_pair {n p q : ℕ} (hn : 1 < n) (he : p+q=2*n) (hle : p ≤ q)
    (_hp : Practical p) (hq : Practical q) : 2 ∣ p ∧ 2 ∣ q := by
  have := even_practical hq (by omega)
  omega

/-- Scaling preserves each representation, including the sixth-power
test. The unit pair is excluded. -/
lemma scale_pair {d n p q : ℕ} (hd : Practical (2*d)) (hn : 1 < n) (h : P n p q) :
    P (d*n) (d*p) (d*q) := by
  obtain ⟨he,hl,hp,hq,hs⟩ := h
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := even_pair hn he hl hp hq
  refine ⟨by rw [← mul_add,he]; ring,Nat.mul_le_mul_left _ hl,?_,?_,?_⟩
  · rw [← mul_assoc,mul_comm d 2]
    exact pool hd hp
  · rw [← mul_assoc,mul_comm d 2]
    exact pool hd hq
  · rw [mul_pow,mul_pow,← mul_add] at hs
    have hh := practical_pow hd 6
    rw [mul_pow] at hh
    convert pool hh hs using 1
    ring

theorem scale_count {d n : ℕ} (hd : Practical (2*d)) (hn : 1 < n) :
    a n ≤ a (d*n) := by
  let G := {z : ℕ × ℕ | P n z.1 z.2}
  let H := {z : ℕ × ℕ | P (d*n) z.1 z.2}
  have hf : H.Finite := by
    apply ((Set.finite_Iic (2*(d*n))).prod (Set.finite_Iic (2*(d*n)))).subset
    intro z hz
    have h : z.1+z.2=2*(d*n) := hz.1
    exact ⟨show z.1 ≤ 2*(d*n) by omega,show z.2 ≤ 2*(d*n) by omega⟩
  let f := fun z : ℕ × ℕ => (d*z.1,d*z.2)
  have hm : Set.MapsTo f G H := fun _ h => scale_pair hd hn h
  have hi : Set.InjOn f G := by
    intro x _ y _ h
    have hp := Nat.pos_of_mul_pos_left hd.1
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd h))
  exact Set.ncard_le_ncard_of_injOn f hm hi hf


/-- A quantitative lower bound uniformly on short multiples. -/
theorem many_pairs {d m : ℕ} (hd : Practical (2*d)) (hm : m ≤ 2*d) :
    m/2 ≤ a (d*m) := by
  let G := Set.Icc 1 (m/2)
  let H := {z : ℕ × ℕ | P (d*m) z.1 z.2}
  have hf : H.Finite := by
    apply ((Set.finite_Iic (2*(d*m))).prod (Set.finite_Iic (2*(d*m)))).subset
    intro z hz
    have h : z.1+z.2=2*(d*m) := hz.1
    exact ⟨show z.1 ≤ 2*(d*m) by omega,show z.2 ≤ 2*(d*m) by omega⟩
  let f := fun x : ℕ => (2*d*x,2*d*(m-x))
  have hmap : Set.MapsTo f G H := by
    intro x hx
    obtain ⟨hl,hu⟩ := hx
    have he : x+(m-x)=m := by omega
    change P (d*m) (2*d*x) (2*d*(m-x))
    refine ⟨by rw [← mul_add,he]; ring,Nat.mul_le_mul_left _ (by omega),
      append_small hd hl (by omega),append_small hd (by omega) (by omega),?_⟩
    rw [mul_pow,mul_pow (2*d) (m-x),← mul_add]
    apply sixth_factor (practical_pow hd 6) hl
    calc
      _ ≤ (x+(m-x))^2 := by nlinarith
      _ ≤ (2*d)^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right hd.1 (by decide)
  have hi : Set.InjOn f G := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd.1 (congrArg Prod.fst h)
  have h := Set.ncard_le_ncard_of_injOn f hmap hi hf
  unfold G at h
  rw [Set.ncard_Icc_nat] at h
  simpa [H,a] using h

/-- In particular, a(2d²) ≥ d for every d with 2d practical. -/
theorem square_lower {d : ℕ} (hd : Practical (2*d)) : d ≤ a (2*d^2) := by
  have h := many_pairs (d:=d) (m:=2*d) hd le_rfl
  rw [show d*(2*d)=2*d^2 by ring] at h
  omega

lemma append_pow {a t : ℕ} (h : Practical a) (ht : 0 < t) (hl : t ≤ a+1) (j : ℕ) :
    Practical (t^j*a) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ,show t^j*t*a=t^j*a*t by ring]
    apply practical_mul ih ht
    have := sigma_lower ih.1
    have : a ≤ t^j*a := Nat.le_mul_of_pos_left _ (by positivity)
    omega

lemma large_pair_lift {m p q d : ℕ} (h : P m p q) (hd : 0 < d) (hl : d ≤ p+1) :
    P (d*m) (d*p) (d*q) := by
  obtain ⟨he,hpq,hp,hq,hs⟩ := h
  refine ⟨by rw [← mul_add,he]; ring,Nat.mul_le_mul_left _ hpq,?_,?_,?_⟩
  · simpa using append_pow hp hd hl 1
  · simpa using append_pow hq hd (by omega) 1
  rw [mul_pow,mul_pow d q,← mul_add]
  have := Nat.le_self_pow (by decide : 6 ≠ 0) p
  exact append_pow hs hd (by omega) 6

/-- A prime 3 modulo 4 in the sixth-power sum must divide both inputs. -/
lemma shared_prime {r x y : ℕ} (hr : r.Prime) (hmod : r%4=3)
    (hd : r ∣ x^6+y^6) : r ∣ x ∧ r ∣ y := by
  have : Fact r.Prime := ⟨hr⟩
  have hy : r ∣ y := by
    by_contra hh
    have hn : (y : ZMod r) ≠ 0 := fun h => hh ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at he
    apply (ZMod.exists_sq_eq_neg_one_iff (p:=r)).mp _ hmod
    refine ⟨(x : ZMod r)^3 / (y : ZMod r)^3,?_⟩
    field_simp
    linear_combination -he
  have hv : r ∣ y^6 := hy.trans (dvd_pow_self _ (by decide))
  exact ⟨hr.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hv).mpr hd),hy⟩

lemma gap_residue {n x y r : ℕ} (he : x+y=n) (hx : 0 < x) (hl : x ≤ y)
    (hr : r.Prime) (hd : r ∣ x^6+y^6) (hu : 2 < r) :
    r%4=1 ∨ (r ∣ n ∧ r < n) := by
  by_cases h : r%4=3
  · obtain ⟨h₁,h₂⟩ := shared_prime hr h hd
    have := Nat.le_of_dvd hx h₁
    exact Or.inr ⟨he ▸ dvd_add h₁ h₂,by omega⟩
  have := hr.eq_two_or_odd
  exact Or.inl (by omega)


lemma sixth_sum_lt {p q x y : ℕ} (he : p+q=x+y) (hl : p < x) (hu : x ≤ y) :
    x^6+y^6 < p^6+q^6 := by
  let d := x-p
  have hd : 0 < d := by unfold d; omega
  have h : p < y := by omega
  have h₁ : 6*p*d^5 < 6*y*d^5 := by gcongr
  have h₂ : 15*p^2*d^4+20*p^3*d^3+15*p^4*d^2+6*p^5*d ≤
      15*y^2*d^4+20*y^3*d^3+15*y^4*d^2+6*y^5*d := by gcongr
  rw [show x=p+d by unfold d; omega,show q=y+d by unfold d; omega]
  linarith only [h₁,h₂]

lemma sixth_sum_inj {p q x y : ℕ} (he : p+q=x+y) (hl : p ≤ q) (hu : x ≤ y)
    (hs : p^6+q^6=x^6+y^6) : p=x ∧ q=y := by
  rcases lt_trichotomy p x with h|h|h
  · have := sixth_sum_lt he h hu
    omega
  · omega
  · have := sixth_sum_lt he.symm h hl
    omega

lemma candidate_facts {n : ℕ} (hn : 1 < n) :
    let G := {s : ℕ | ∃ x y : ℕ, x+y=n ∧ 0 < x ∧ x ≤ y ∧
      Practical (2*x) ∧ Practical (2*y) ∧ x^6+y^6=s}
    G.Finite ∧ G.Nonempty ∧ (∀ s ∈ G, 0 < s) ∧ a n = {s ∈ G | Practical (64*s)}.ncard := by
  intro G
  obtain ⟨x,y,he,hx,hl,hp,hq⟩ := melfi hn
  refine ⟨?_,⟨_,x,y,he,hx,hl,hp,hq,rfl⟩,?_,?_⟩
  · apply (Set.finite_Iic (n^6+n^6)).subset
    rintro _ ⟨u,v,hu,_,_,_,_,rfl⟩
    exact Nat.add_le_add (Nat.pow_le_pow_left (by omega : u ≤ n) _)
      (Nat.pow_le_pow_left (by omega : v ≤ n) _)
  · rintro _ ⟨u,v,_,hu,_,_,_,rfl⟩
    positivity
  let S := {z : ℕ × ℕ | P n z.1 z.2}
  let f := fun z : ℕ × ℕ => (z.1/2)^6+(z.2/2)^6
  have hi : Set.InjOn f S := by
    rintro ⟨p,q⟩ ⟨he₁,h₁,hp₁,hq₁,_⟩ ⟨u,v⟩ ⟨he₂,h₂,hp₂,hq₂,_⟩ hf
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := even_pair hn he₁ h₁ hp₁ hq₁
    obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := even_pair hn he₂ h₂ hp₂ hq₂
    simp [f] at hf
    obtain ⟨rfl,rfl⟩ := sixth_sum_inj (show i+j=k+l by omega) (by omega) (by omega) hf
    rfl
  have him : f '' S = {s ∈ G | Practical (64*s)} := by
    ext s
    constructor
    · rintro ⟨⟨p,q⟩,⟨hh,ht,hu,hv,hw⟩,rfl⟩
      obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := even_pair hn hh ht hu hv
      have := Nat.pos_of_mul_pos_left hu.1
      rw [mul_pow,mul_pow 2 j,← mul_add] at hw
      simp only [f,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨⟨i,j,by omega,this,by omega,hu,hv,rfl⟩,hw⟩
    · rintro ⟨⟨i,j,hij,_,ht,hu,hv,rfl⟩,hw⟩
      refine ⟨(2*i,2*j),⟨by omega,by omega,hu,hv,?_⟩,by simp [f]⟩
      change Practical ((2*i)^6+(2*j)^6)
      rw [mul_pow,mul_pow 2 j,← mul_add]
      exact hw
  rw [← him,hi.ncard_image]
  rfl

/-- Exact formula for Sun's count. The subtracted exceptions have
distinct products and a restricted prime support. -/
theorem formula {n : ℕ} (hn : 1 < n) :
    let G := {s : ℕ | ∃ x y : ℕ, x+y=n ∧ 0 < x ∧ x ≤ y ∧
      Practical (2*x) ∧ Practical (2*y) ∧ x^6+y^6=s}
    G.Nonempty ∧ a n + {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 127*z.1+1 < z.2 ∧ Practical (64*z.1) ∧
      (∑ d ∈ (64*z.1).divisors,d)+1 < z.2.minFac ∧
      ∀ r : ℕ, r.Prime → r ∣ z.2 → 128 < r ∧ (r%4=1 ∨ (r ∣ n ∧ r < n))}.ncard = G.ncard := by
  intro G
  obtain ⟨hf,hne,hp,hc⟩ := candidate_facts hn
  have hw : Practical 64 := binary_base 6
  have eq := exact_count (show 64=2^6 by decide) hw G hf hp
  refine ⟨hne,?_⟩
  rw [hc]
  refine Eq.trans ?_ eq
  apply congrArg (fun s : Set (ℕ × ℕ) => {m ∈ G | Practical (64*m)}.ncard + s.ncard)
  ext ⟨u,b⟩
  constructor
  · rintro ⟨hm,hl,hu,hg,_⟩
    exact ⟨hm,hl,hu,hg⟩
  rintro ⟨hm,hl,hu,hg⟩
  refine ⟨hm,hl,hu,hg,?_⟩
  change Practical (64*u) at hu
  change (∑ d ∈ (64*u).divisors,d)+1 < b.minFac at hg
  intro r hr hd
  change r ∣ b at hd
  have hs := sum_divisors_mono_of_dvd hu.1 (dvd_mul_right 64 u)
  have hh : (∑ d ∈ Nat.divisors 64,d)+1=128 := binary_sum 6
  have := Nat.minFac_le_of_dvd hr.two_le hd
  obtain ⟨x,y,he,hx,hxy,_,_,hs'⟩ := hm
  exact ⟨by omega,gap_residue he hx hxy hr (by rw [hs']; exact hd.trans (dvd_mul_left _ _)) (by omega)⟩


lemma prime_formula {n : ℕ} (hn : n.Prime) :
    let G := {s : ℕ | ∃ x y : ℕ, x+y=n ∧ 0 < x ∧ x ≤ y ∧
      Practical (2*x) ∧ Practical (2*y) ∧ x^6+y^6=s}
    a n + {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 127*z.1+1 < z.2 ∧ Practical (64*z.1) ∧
      (∑ d ∈ (64*z.1).divisors,d)+1 < z.2.minFac ∧
      ∀ r : ℕ, r.Prime → r ∣ z.2 → 128 < r ∧ r%4=1}.ncard = G.ncard := by
  intro G
  refine Eq.trans ?_ (formula hn.one_lt).2
  apply congrArg (fun s : Set (ℕ × ℕ) => a n + s.ncard)
  ext z
  constructor
  · rintro ⟨hm,hl,hu,hg,hh⟩
    refine ⟨hm,hl,hu,hg,fun r hr hd => ?_⟩
    obtain ⟨h₁,h₂⟩ := hh r hr hd
    exact ⟨h₁,Or.inl h₂⟩
  rintro ⟨hm,hl,hu,hg,hh⟩
  refine ⟨hm,hl,hu,hg,fun r hr hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := hh r hr hd
  exact ⟨h₁,h₂.resolve_right fun ⟨h,hlt⟩ => hlt.ne ((Nat.prime_dvd_prime_iff_eq hr hn).mp h)⟩

/-- Prime inputs. Every prime of the excluded tail is 1 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n.Prime →
    let G := {s : ℕ | ∃ x y : ℕ, x+y=n ∧ 0 < x ∧ x ≤ y ∧
      Practical (2*x) ∧ Practical (2*y) ∧ x^6+y^6=s}
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 127*z.1+1 < z.2 ∧ Practical (64*z.1) ∧
      (∑ d ∈ (64*z.1).divisors,d)+1 < z.2.minFac ∧
      ∀ r : ℕ, r.Prime → r ∣ z.2 → 128 < r ∧ r%4=1}.ncard < G.ncard

/-- Composite inputs left after scaling. Only small representations of
proper factors can occur in this case. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → ¬n.Prime → ¬2 ∣ n → ¬3 ∣ n →
    (∀ d m p q : ℕ, 1 < d → 1 < m → d*m=n → P m p q → p+1 < d) →
    let G := {s : ℕ | ∃ x y : ℕ, x+y=n ∧ 0 < x ∧ x ≤ y ∧
      Practical (2*x) ∧ Practical (2*y) ∧ x^6+y^6=s}
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 127*z.1+1 < z.2 ∧ Practical (64*z.1) ∧
      (∑ d ∈ (64*z.1).divisors,d)+1 < z.2.minFac ∧
      ∀ r : ℕ, r.Prime → r ∣ z.2 → 128 < r ∧ (r%4=1 ∨ (r ∣ n ∧ r < n))}.ncard < G.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210528.main := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hone : n=1
    · rw [hone]
      exact diagonal practical_one
    by_cases hsmall : n ≤ 8
    · simpa using large_divisor (d:=1) (m:=n) (binary_base 1) (by omega) hsmall
    by_cases hp : n.Prime
    · have h := h₁ n (by omega) hp
      have eq := prime_formula hp
      dsimp only at h eq
      omega
    have lift (d : ℕ) (hd : 1 < d) (hlt : d < n) (hv : Practical (2*d)) (hm : d ∣ n) :
        0 < a n := by
      obtain ⟨m,he⟩ := hm
      have hm' : 1 < m := by nlinarith
      have hmn : m < n := by nlinarith
      rw [he]
      exact (ih m hmn (by omega)).trans_le (scale_count hv hm')
    by_cases htwo : 2 ∣ n
    · exact lift 2 (by decide) (by omega) (binary_base 2) htwo
    by_cases hthree : 3 ∣ n
    · exact lift 3 (by decide) (by omega) (ternary_base 1) hthree
    by_cases hrest : ∀ d m p q : ℕ, 1 < d → 1 < m → d*m=n → P m p q → p+1 < d
    · have h := h₂ n (by omega) hp htwo hthree hrest
      have eq := (formula (show 1 < n by omega)).2
      dsimp only at h eq
      omega
    push Not at hrest
    obtain ⟨d,m,p,q,hd,_,he,hpq,hl⟩ := hrest
    rw [← he]
    exact (positive_iff _).mpr ⟨_,_,large_pair_lift hpq (by omega) hl⟩

theorem equivalence : (∀ n : ℕ, 0 < n → 0 < a n) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => main h.1 h.2⟩
  · intro n hn hp G
    have eq := prime_formula hp
    have := h n (by omega)
    dsimp only at eq
    unfold G
    omega
  · intro n hn _ _ _ _ G
    have eq := (formula (show 1 < n by omega)).2
    have := h n (by omega)
    unfold G
    omega

end OMA.R_oeis_a210528_R2
