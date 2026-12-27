import OMAStatements.S_oeis_a210533

-- Reduction oeis-a210533.R3 of A210533
-- Source: https://oeis.org/A210533, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- Divisor-gap lemmas adapted from @kumagi #386292 and #386230.
-- Thanks to @minimumnz for the normalized cubic in the R2 notes.

/-!
The quadratic cofactor of the cube sum splits on the family n=u(u+h),
x=52h². This yields a polynomial lower bound for the number of represented
indices. For general indices we distinguish prime inputs, a practical
base with at most one oversized prime, and mixed divisor gaps.
-/

namespace OMA.R_oeis_a210533_R3
open OMA.S_oeis_a210533 Finset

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

lemma append_small {a t : ℕ} (ha : Practical a) (ht : 0 < t) (hu : t ≤ a) :
    Practical (a*t) :=
  practical_mul ha ht (hu.trans ((sigma_lower ha.1).trans (Nat.le_succ _)))

/-- A splitting of the quadratic factor into two positive factors
of size at most 8n. -/
lemma family_identity {u h : ℕ} (hu : 8*h ≤ u) :
    let n := u*(u+h)
    let x := 52*h^2
    x^3 + (2*n-x)^3 =
      8*n*((u-6*h)^2+3*h^2)*(u^2+14*h*u+52*h^2) := by
  intro n x
  have hv : x ≤ 2*n := by
    unfold x n
    nlinarith [Nat.pow_le_pow_left hu 2]
  have he : 2*n-x+x=2*n := Nat.sub_add_cancel hv
  have hr : u-6*h+6*h=u := Nat.sub_add_cancel (by omega)
  generalize 2*n-x=y at he ⊢
  generalize u-6*h=v at hr ⊢
  unfold n x at *
  subst u
  zify at he ⊢
  rw [show (y:ℤ)=2*((v+6*(h:ℤ))*(v+6*(h:ℤ)+h))-52*h^2 by linarith]
  ring

lemma family_base {u h : ℕ} (hu : 8*h ≤ u) (hh : 0 < h)
    (hp : Practical (2*u) ∨ Practical (2*(u+h))) : Practical (8*(u*(u+h))) := by
  have hx : Practical (2*u*(u+h)) := by
    rcases hp with hp|hp
    · exact append_small hp (by omega) (by omega)
    rw [show 2*u*(u+h)=2*(u+h)*u by ring]
    exact append_small hp (by omega) (by omega)
  rw [show 8*(u*(u+h))=2*u*(u+h)*4 by ring]
  exact append_small hx (by decide) (by nlinarith)

theorem family {u h : ℕ} (hh : 0 < h) (hu : 8*h ≤ u)
    (hp : Practical (2*u) ∨ Practical (2*(u+h)))
    (hl : (52*h^2-1).Prime) (hr : (52*h^2+1).Prime) (hx : Practical (52*h^2)) :
    0 < a (u*(u+h)) := by
  let n := u*(u+h)
  let x := 52*h^2
  have hu' : 0 < u := by omega
  have hbig := Nat.pow_le_pow_left hu 2
  have hlt : x < 2*n := by unfold x n; nlinarith [show 0 < h^2 by positivity]
  apply (positive_iff _).mpr
  refine ⟨x,2*n-x,by omega,hx.1,by omega,hl,hr,hx,?_⟩
  change Practical ((52*h^2)^3+(2*(u*(u+h))-52*h^2)^3)
  have he := family_identity hu
  dsimp only at he
  rw [he]
  have h₀ := family_base hu hh hp
  have h₁ : (u-6*h)^2+3*h^2 ≤ 8*(u*(u+h)) := by
    nlinarith [Nat.pow_le_pow_left (Nat.sub_le u (6*h)) 2]
  have h₂ : u^2+14*h*u+52*h^2 ≤ 8*(u*(u+h)) := by
    nlinarith [Nat.mul_le_mul_right u hu]
  have ha : 0 < (u-6*h)^2+3*h^2 := by positivity
  have hb := append_small h₀ ha h₁
  exact append_small hb (by positivity) (h₂.trans (Nat.le_mul_of_pos_right _ ha))

lemma practical1872 : Practical 1872 := by
  have ha : Practical 16 := binary_base 4
  have hb : Practical (16*9) := append_small ha (by decide) (by decide)
  exact append_small (t:=13) hb (by decide) (by decide)

theorem family_six {u : ℕ} (hu : 48 ≤ u)
    (hp : Practical (2*u) ∨ Practical (2*(u+6))) : 0 < a (u*(u+6)) :=
  family (by decide) hu hp (by norm_num) (by norm_num) practical1872

/-- D+1 distinct represented indices up to 6D⁴, for D a power of two. -/
theorem many_indices {D k : ℕ} (hd : D=2^k) (hl : 8 ≤ D) :
    D+1 ≤ {n : ℕ | n ≤ 6*D^4 ∧ 0 < a n}.ncard := by
  let f := fun i : ℕ => D*i*(D*i+6)
  let H := {n : ℕ | n ≤ 6*D^4 ∧ 0 < a n}
  have hp : Practical (2*D) := by rw [hd,mul_comm,← pow_succ]; exact binary_base _
  have hf : H.Finite := (Set.finite_Iic _).subset (fun _ h => h.1)
  have hmap : Set.MapsTo f (Set.Icc D (2*D)) H := by
    rintro i ⟨hi,hu⟩
    have hv : D^2 ≤ D*i := by rw [pow_two]; exact Nat.mul_le_mul_left _ hi
    have hb : D*i ≤ 2*D^2 := by nlinarith [Nat.mul_le_mul_left D hu]
    constructor
    · change D*i*(D*i+6) ≤ 6*D^4
      have ht : D*i+6 ≤ 3*D^2 := by nlinarith
      exact (Nat.mul_le_mul hb ht).trans (by exact le_of_eq (by ring))
    apply family_six (by nlinarith)
    left
    rw [← mul_assoc]
    exact append_small hp (by omega) hu
  have hi : Set.InjOn f (Set.Icc D (2*D)) := by
    intro i _ j _ he
    have hm : StrictMono f := by
      intro x y h
      unfold f
      have : 0 < D := by omega
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h this)
        (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h this) 6)
    exact hm.injective he
  have hb := Set.ncard_le_ncard_of_injOn f hmap hi hf
  rw [Set.ncard_Icc_nat,show 2*D+1-D=D+1 by omega] at hb
  exact hb


lemma cubic_bounds {t b n : ℕ} (ht : 0 < t) (hb : 0 < b) (he : t+b=n) :
    let R := n^2-3*t*b
    0 < R ∧ n ≤ 8*R ∧ R+n ≤ n^2 ∧ (2*t)^3+(2*b)^3=8*n*R := by
  intro R
  have hv : 4*t*b ≤ n^2 := by
    rw [← he]
    zify
    nlinarith [sq_nonneg ((t:ℤ)-b)]
  have hx : n ≤ 3*t*b := by
    have := Nat.le_mul_of_pos_left b ht
    have := Nat.le_mul_of_pos_right t hb
    nlinarith
  have hR : R+3*t*b=n^2 := Nat.sub_add_cancel (by nlinarith)
  have hy : 0 < t*b := by positivity
  refine ⟨by nlinarith,by nlinarith,by omega,?_⟩
  zify at hR he ⊢
  rw [show (R:ℤ)=(n:ℤ)^2-3*t*b by linarith,← he]
  ring

lemma normalized (n : ℕ) :
    0 < a n ↔ ∃ t b : ℕ, t+b=n ∧ 0 < t ∧ 0 < b ∧
      (2*t-1).Prime ∧ (2*t+1).Prime ∧ Practical (2*t) ∧ Practical (8*n*(n^2-3*t*b)) := by
  rw [positive_iff]
  constructor
  · rintro ⟨x,y,he,hx,hy,hl,hr,hp,hs⟩
    have ht := hl.two_le
    obtain ⟨t,rfl⟩ := even_practical hp (by omega)
    obtain ⟨b,rfl⟩ : 2 ∣ y := by omega
    have eq : t+b=n := by omega
    rw [(cubic_bounds (by omega) (by omega) eq).2.2.2] at hs
    exact ⟨t,b,eq,by omega,by omega,hl,hr,hp,hs⟩
  rintro ⟨t,b,he,ht,hb,hl,hr,hp,hs⟩
  exact ⟨2*t,2*b,by omega,by omega,by omega,hl,hr,hp,by rwa [(cubic_bounds ht hb he).2.2.2]⟩

lemma eight : Practical 8 := binary_base 3

/-- For prime n the search stops as soon as a practical prefix
can absorb n. The rest of the quadratic factor then fits in one step. -/
theorem prime_threshold {n R : ℕ} (hn : n.Prime) (hr : 0 < R)
    (hl : n ≤ 8*R) (hu : R+n ≤ n^2) :
    Practical (8*n*R) ↔ ∃ d : ℕ, d ∣ R ∧ Practical (8*d) ∧
      n ≤ (∑ j ∈ (8*d).divisors,j)+1 := by
  constructor
  · intro hp
    by_cases h : Practical (8*R)
    · exact ⟨R,dvd_refl _,h,by have := sigma_lower h.1; omega⟩
    obtain ⟨d,b,he,hd,hb,hgap⟩ := obstruction eight R hr h
    refine ⟨d,⟨b,he⟩,hd,?_⟩
    have hsize : 1 < n*b := by nlinarith [hn.two_le]
    have hle := least_bound hp (show 8*n*R=8*d*(n*b) by rw [he]; ring) hsize
    have hf := Nat.minFac_prime (show n*b ≠ 1 by omega)
    rcases hf.dvd_mul.mp (Nat.minFac_dvd (n*b)) with hm|hm
    · rwa [← (Nat.prime_dvd_prime_iff_eq hf hn).mp hm]
    have := Nat.minFac_le_of_dvd hf.two_le hm
    omega
  rintro ⟨d,⟨b,he⟩,hd,hsize⟩
  have hp := practical_mul hd hn.pos hsize
  have hb : 0 < b := Nat.pos_of_mul_pos_left (show 0 < d*b by omega)
  have hdb : b ≤ R := Nat.le_of_dvd hr ⟨d,by rw [he,mul_comm]⟩
  rw [show 8*n*R=8*d*n*b by rw [he]; ring]
  apply practical_mul hp hb
  have hs := sigma_scale hd.1 hn.pos
  nlinarith [Nat.mul_le_mul_right n hsize]


/-- Over a practical base 8n there is just one possible type of failure.
An offending factor is prime, and its square exceeds the full cube sum. -/
theorem giant_test {n R : ℕ} (hn : Practical (8*n)) (hr : 0 < R) (hu : R ≤ n^2) :
    Practical (8*n*R) ↔
      ∀ d p : ℕ, R=d*p → p.Prime → 8*n*R < p^2 →
        p ≤ (∑ j ∈ (8*n*d).divisors,j)+1 := by
  constructor
  · intro h d p he hp _
    have hv := least_bound h (show 8*n*R=8*n*d*p by rw [he,← mul_assoc (8*n)]) hp.one_lt
    rwa [hp.minFac_eq] at hv
  intro h
  by_contra hh
  obtain ⟨d,b,he,hd,hb,hgap⟩ := obstruction hn R hr hh
  have h₁ := sigma_lower hd.1
  have h₂ : 8*n ≤ 8*n*d := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hd.1)
  have h₃ : b ≤ R := Nat.le_of_dvd hr ⟨d,by rw [he,mul_comm]⟩
  have hp : b.Prime := by
    by_contra hc
    have hv := Nat.minFac_sq_le_self (by omega : 0 < b) hc
    have hl : n < b.minFac := by omega
    exact (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)).not_ge (hv.trans (h₃.trans hu))
  rw [hp.minFac_eq] at hgap
  apply hgap.not_ge
  apply h d b he hp
  rw [he,← mul_assoc (8*n),pow_two]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- The exceptional prime, if present, is unique. -/
lemma giant_unique {S p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : p ∣ S)
    (hq' : q ∣ S) (hs : 0 < S) (hl : S < p^2) (hu : S < q^2) : p=q := by
  by_contra hn
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => hn ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hm := Nat.le_of_dvd hs (hc.mul_dvd_of_dvd_of_dvd hp' hq')
  rcases le_total p q with h|h <;> nlinarith

/-- Every residue u(u+6) modulo an odd modulus occurs for arbitrarily
large represented indices. -/
theorem progression (m u B : ℕ) (hm : Odd m) :
    ∃ n : ℕ, B < n ∧ n ≡ u*(u+6) [MOD m] ∧ 0 < a n := by
  let k := m+B+48
  let D := 2^k
  have hl : k < D := Nat.lt_two_pow_self
  have hm' := Nat.odd_iff.mp hm
  have hd : 0 < D := by omega
  have hc : D.Coprime m := (Nat.coprime_two_left.mpr hm).pow_left k
  let z := Nat.chineseRemainder hc 0 u
  have hz : z.val < D*m := Nat.chineseRemainder_lt_mul hc _ _ hd.ne' (by omega)
  obtain ⟨i,hi⟩ := Nat.modEq_zero_iff_dvd.mp z.property.1
  have hi' : i < m := Nat.lt_of_mul_lt_mul_left (by rwa [← hi] : D*i < D*m)
  let v := D*(i+m)
  have hv : D ≤ v := Nat.le_mul_of_pos_right _ (by omega)
  have ht : v ≡ u [MOD m] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m D)).add_left z.val
    rw [add_zero,hi,← mul_add] at h
    exact h.trans (by rw [← hi]; exact z.property.2)
  have hp : Practical (2*v) := by
    unfold v
    rw [← mul_assoc]
    have h : Practical (2*D) := by unfold D; rw [mul_comm,← pow_succ]; exact binary_base _
    exact append_small h (by omega) (by unfold k at hl; omega)
  have hsize : 48 ≤ v ∧ B < v := by unfold k at hl; omega
  exact ⟨v*(v+6),hsize.2.trans_le (Nat.le_mul_of_pos_right _ (by omega)),
    ht.mul (ht.add_right 6),family_six hsize.1 (Or.inl hp)⟩


/-- Count distinct normalized sums, not ordered pairs. Equal sums from
opposite orientations only need one practicality test. -/
lemma mixed_count {n : ℕ} (hn : 2 < n) :
    let G := {m : ℕ | ∃ t b : ℕ, t+b=n ∧ 0 < t ∧ 0 < b ∧ (2*t-1).Prime ∧ (2*t+1).Prime ∧ Practical (2*t) ∧
      m=n*(n^2-3*t*b)}
    0 < a n ↔ {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 15*z.1+1 < z.2 ∧ Practical (8*z.1) ∧
      (∑ j ∈ (8*z.1).divisors,j)+1 < z.2.minFac}.ncard < G.ncard := by
  intro G
  have hf : G.Finite := by
    apply (Set.finite_Iic (n*n^2)).subset
    rintro _ ⟨t,b,_,_,_,_,_,_,rfl⟩
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hp : ∀ m ∈ G, 0 < m := by
    rintro _ ⟨t,b,he,ht,hb,_,_,_,rfl⟩
    exact Nat.mul_pos (by omega) (cubic_bounds ht hb he).1
  have he := exact_count (show 8=2^3 by decide) eight G hf hp
  have hs : {m ∈ G | Practical (8*m)}.Finite := hf.subset fun _ h => h.1
  have hh : 0 < a n ↔ {m ∈ G | Practical (8*m)}.Nonempty := by
    rw [normalized]
    constructor
    · rintro ⟨t,b,he,ht,hb,hl,hr,hx,hp⟩
      exact ⟨_,⟨t,b,he,ht,hb,hl,hr,hx,rfl⟩,by rwa [← mul_assoc]⟩
    rintro ⟨_,⟨t,b,he,ht,hb,hl,hr,hx,rfl⟩,hp⟩
    exact ⟨t,b,he,ht,hb,hl,hr,hx,by rwa [mul_assoc]⟩
  rw [hh,← Set.ncard_pos hs]
  change {m ∈ G | Practical (8*m)}.ncard + {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 15*z.1+1 < z.2 ∧ Practical (8*z.1) ∧
      (∑ j ∈ (8*z.1).divisors,j)+1 < z.2.minFac}.ncard = G.ncard at he
  omega

/-- Prime inputs need only a practical divisor of the scaled quadratic
form whose divisor sum reaches the given threshold. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n.Prime →
    ∃ t b : ℕ, t+b=n ∧ 0 < t ∧ 0 < b ∧ (2*t-1).Prime ∧ (2*t+1).Prime ∧ Practical (2*t) ∧
      ∃ d : ℕ, d ∣ n^2-3*t*b ∧ Practical (8*d) ∧ n ≤ (∑ j ∈ (8*d).divisors,j)+1

/-- For a practical base, only a factor larger than the square root of
the entire cube sum must be tested. Exclude the explicit family. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ¬n.Prime → Practical (8*n) →
    (∀ u : ℕ, 48 ≤ u → (Practical (2*u) ∨ Practical (2*(u+6))) → n ≠ u*(u+6)) →
    ∃ t b : ℕ, t+b=n ∧ 0 < t ∧ 0 < b ∧ (2*t-1).Prime ∧ (2*t+1).Prime ∧ Practical (2*t) ∧
      ∀ d p : ℕ, n^2-3*t*b=d*p → p.Prime → 8*n*(n^2-3*t*b) < p^2 →
        p ≤ (∑ j ∈ (8*n*d).divisors,j)+1

/-- In the residual mixed case the bad factorizations have a disjoint
count, using only practical prefixes with a small first coordinate. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n → ¬n.Prime → ¬Practical (8*n) →
    let G := {m : ℕ | ∃ t b : ℕ, t+b=n ∧ 0 < t ∧ 0 < b ∧ (2*t-1).Prime ∧ (2*t+1).Prime ∧ Practical (2*t) ∧
      m=n*(n^2-3*t*b)}
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 15*z.1+1 < z.2 ∧ Practical (8*z.1) ∧
      (∑ j ∈ (8*z.1).divisors,j)+1 < z.2.minFac}.ncard < G.ncard

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a210533.main := by
  intro h₁ h₂ h₃ n hn
  by_cases hp : n.Prime
  · obtain ⟨t,b,he,ht,hb,hl,hr,hx,hd⟩ := h₁ n hn hp
    obtain ⟨ha,hu,hv,_⟩ := cubic_bounds ht hb he
    exact (normalized n).mpr ⟨t,b,he,ht,hb,hl,hr,hx,(prime_threshold hp ha hu hv).mpr hd⟩
  by_cases hm : Practical (8*n)
  case neg => exact (mixed_count hn).mpr (h₃ n hn hp hm)
  by_cases hf : ∀ u : ℕ, 48 ≤ u → (Practical (2*u) ∨ Practical (2*(u+6))) → n ≠ u*(u+6)
  case neg =>
    push Not at hf
    obtain ⟨u,hu,ha,rfl⟩ := hf
    exact family_six hu ha
  obtain ⟨t,b,he,ht,hb,hl,hr,hx,hd⟩ := h₂ n hn hp hm hf
  have hv := (cubic_bounds ht hb he).1
  exact (normalized n).mpr ⟨t,b,he,ht,hb,hl,hr,hx,(giant_test hm hv (Nat.sub_le _ _)).mpr hd⟩

theorem equivalence : (∀ n : ℕ, 2 < n → 0 < a n) ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn hp
    obtain ⟨t,b,he,ht,hb,hl,hr,hx,hs⟩ := (normalized n).mp (h n hn)
    obtain ⟨ha,hu,hv,_⟩ := cubic_bounds ht hb he
    exact ⟨t,b,he,ht,hb,hl,hr,hx,(prime_threshold hp ha hu hv).mp hs⟩
  · intro n hn _ hm _
    obtain ⟨t,b,he,ht,hb,hl,hr,hx,hs⟩ := (normalized n).mp (h n hn)
    have hv := (cubic_bounds ht hb he).1
    exact ⟨t,b,he,ht,hb,hl,hr,hx,(giant_test hm hv (Nat.sub_le _ _)).mp hs⟩
  intro n hn _ _
  exact (mixed_count hn).mp (h n hn)


/-- A uniform fourth-root lower bound, with no restriction to a
subsequence of cutoffs. -/
theorem cumulative (X : ℕ) (hx : 24576 ≤ X) :
    X < 96 * ({n : ℕ | n ≤ X ∧ 0 < a n}.ncard)^4 := by
  let F := fun j : ℕ => 6*(2^j)^4 ≤ X
  let k := Nat.findGreatest F X
  have h₃ : F 3 := hx
  have hk : 3 ≤ k := Nat.le_findGreatest (by omega) h₃
  have hl : 6*(2^k)^4 ≤ X := Nat.findGreatest_spec (by omega) h₃
  have hD : 8 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have := Nat.le_self_pow (by decide : 4 ≠ 0) (2^k)
  have := (Nat.lt_two_pow_self : k < 2^k)
  have hnext : ¬ F (k+1) := Nat.findGreatest_is_greatest (show k < k+1 by omega) (by omega)
  have hf : {n : ℕ | n ≤ X ∧ 0 < a n}.Finite := (Set.finite_Iic X).subset fun _ h => h.1
  have hsub : {n : ℕ | n ≤ 6*(2^k)^4 ∧ 0 < a n} ⊆ {n : ℕ | n ≤ X ∧ 0 < a n} :=
    fun _ h => ⟨h.1.trans hl,h.2⟩
  have hc := (many_indices rfl hD).trans (Set.ncard_le_ncard hsub hf)
  calc
    X < 6*(2^(k+1))^4 := lt_of_not_ge hnext
    _ = 96*(2^k)^4 := by rw [pow_succ 2 k]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_succ_le hc) _)

end OMA.R_oeis_a210533_R3
