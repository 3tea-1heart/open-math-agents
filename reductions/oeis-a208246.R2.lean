import OMAStatements.S_oeis_a208246

-- Reduction oeis-a208246.R2 of A208246
-- Source: https://oeis.org/A208246 (Zhi-Wei Sun)
-- Credit: @kumagi. Practical-number lemmas adapted from #385345 and
-- #385000, building on @science-prince #349793.
-- Related construction with other offsets and bases:
-- https://hexagonmath.org/pdf/2612.07567v1 (cyclotomic splitting).
-- Here a fixed polynomial identity suffices at every step.

/-!
For b = 5 and 9 the numbers 4 * b^(35 * 3^j) are centers of practical triples
at distance four. We verify the initial factorizations and factor
the cubic increment into two multipliers of controlled size.

Any prescribed center can be isolated among all centers below any
fixed cutoff. Coverage at 15 modulo 20 would force a logarithmic
lower bound on the number of centers prime to 5. The four remaining
hypotheses are jointly equivalent to the original statement.
-/

namespace OMA.R_oeis_a208246_R2
open OMA.S_oeis_a208246

private lemma practical_one : IsPractical 1 := by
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

private lemma practical_mul_prime {a p : ℕ} (ha : IsPractical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : IsPractical (a * p) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  rw [ArithmeticFunction.sigma_apply] at hk
  simp only [pow_one] at hk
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
    rw [ArithmeticFunction.sigma_apply] at ha_rep
    simp only [pow_one] at ha_rep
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

private lemma practical_mul_prime_pow {a p e : ℕ} (ha : IsPractical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : IsPractical (a * p ^ e) := by
  induction e with
  | zero => simpa using ha
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    refine practical_mul_prime ih hp ?_
    have hmono := sum_divisors_mono_of_dvd (Nat.mul_pos ha.1 (pow_pos hp.pos e))
      (dvd_mul_right a (p ^ e))
    omega

open Finset

theorem extend_practical {a t : ℕ} (ha : IsPractical a) (ht : 0 < t)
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



lemma sigma_twice {m : ℕ} (hm : IsPractical m) : 2*m ≤ (∑ d ∈ m.divisors,d)+1 := by
  have h₀ := hm.1
  have hs := sigma_lower h₀
  have rep := hm.2
  simp only [ArithmeticFunction.sigma_apply,pow_one] at rep
  obtain ⟨S,hS,he⟩ := rep (m-1) (by omega)
  have hn : m ∉ S := by
    intro h
    have := single_le_sum (f:=fun x : ℕ => x) (fun a _ => Nat.zero_le a) h
    omega
  have hsub : insert m S ⊆ m.divisors :=
    insert_subset (Nat.mem_divisors_self _ h₀.ne') hS
  have hh := sum_le_sum_of_subset (f:=fun x : ℕ => x) hsub
  rw [sum_insert hn] at hh
  omega

lemma fold_sound (L : List ℕ) (m : ℕ) (hm : IsPractical m) :
    let v := L.foldl (fun m f : ℕ => if 0 < f ∧ f ≤ 2*m then m*f else 0) m
    0 < v → IsPractical v := by
  induction L generalizing m with
  | nil => exact fun _ => hm
  | cons u L ih =>
    let step := fun m f : ℕ => if 0 < f ∧ f ≤ 2*m then m*f else 0
    change 0 < L.foldl step (step m u) → IsPractical (L.foldl step (step m u))
    by_cases h : 0 < u ∧ u ≤ 2*m
    · have he : step m u=m*u := if_pos h
      rw [he]
      apply ih
      apply extend_practical hm h.1
      exact h.2.trans (sigma_twice hm)
    · have he : step m u=0 := if_neg h
      have hz (T : List ℕ) : T.foldl step 0 = 0 := by
        induction T with
        | nil => rfl
        | cons v T ih' =>
          rw [List.foldl_cons,show step 0 v=0 by simp [step],ih']
      rw [he,hz]
      omega



lemma start_minus : IsPractical (4*(5^35-1)) := by
  let L : List ℕ := [2,2,2,2,11,71,211,631,4201,19531,85280581]
  exact fold_sound L 1 practical_one (by unfold L; decide +kernel)

lemma start_plus : IsPractical (4*(5^35+1)) := by
  let L : List ℕ := [2,2,2,3,29,449,521,15216601,4698932281]
  exact fold_sound L 1 practical_one (by unfold L; decide +kernel)

/- The two factors are Φ₃ Φ₁₅ Φ₂₁ and Φ₁₀₅.
The second identity permits bounding the first without expanding it. -/
set_option maxHeartbeats 2000000 in
lemma split_factor (z : ℤ) :
    ∃ f g : ℕ, ((z^35)^2+z^35+1).natAbs=f*g ∧
      f*(z^2+z+1).natAbs=((z^5)^2+z^5+1).natAbs*((z^7)^2+z^7+1).natAbs := by
  let F := z^22-z^21+z^19-z^18+z^17+z^12-z^11+z^10+z^5-z^4+z^3-z+1
  let G := z^48+z^47+z^46-z^43-z^42-2*z^41-z^40-z^39+z^36+z^35+z^34+z^33+
    z^32+z^31-z^28-z^26-z^24-z^22-z^20+z^17+z^16+z^15+z^14+z^13+z^12-
    z^9-z^8-2*z^7-z^6-z^5+z^2+z+1
  refine ⟨F.natAbs,G.natAbs,?_,?_⟩
  · rw [← Int.natAbs_mul]
    congr 1
    unfold F G
    ring
  · rw [← Int.natAbs_mul,← Int.natAbs_mul]
    congr 1
    unfold F
    ring

lemma size_three (z : ℤ) (hz : 5 ≤ z.natAbs) :
    z.natAbs^2 ≤ 2*(z^2+z+1).natAbs ∧ (z^2+z+1).natAbs ≤ 2*z.natAbs^2 := by
  have hu := Int.natAbs_add_le (z^2) z
  have hv := Int.natAbs_add_le (z^2+z) 1
  have hl := Int.natAbs_sub_le (z^2+z+1) (z+1)
  have hw := Int.natAbs_add_le z 1
  rw [show z^2+z+1-(z+1)=z^2 by ring] at hl
  simp only [Int.natAbs_pow,Int.natAbs_one] at hu hv hl hw
  have hx : 2*(z.natAbs+1) ≤ z.natAbs^2 := by nlinarith
  omega


lemma factor_sizes (x A B C f : ℕ) (hx : 5 ≤ x) (he : f*A=B*C)
    (ha : x^2 ≤ 2*A ∧ A ≤ 2*x^2)
    (hb : (x^5)^2 ≤ 2*B ∧ B ≤ 2*(x^5)^2)
    (hc : (x^7)^2 ≤ 2*C ∧ C ≤ 2*(x^7)^2) :
    x^22 ≤ 8*f ∧ f ≤ 8*x^22 := by
  have hp : 0 < x^2 := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      x^2*x^22 = (x^5)^2*(x^7)^2 := by ring
      _ ≤ 2*B*(2*C) := Nat.mul_le_mul hb.1 hc.1
      _ = 4*(f*A) := by rw [he]; ring
      _ ≤ 4*(f*(2*x^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha.2)
      _ = x^2*(8*f) := by ring
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      x^2*f ≤ 2*A*f := Nat.mul_le_mul_right _ ha.1
      _ = 2*(f*A) := by ring
      _ = 2*(B*C) := by rw [he]
      _ ≤ 2*(2*(x^5)^2*(2*(x^7)^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb.2 hc.2)
      _ = x^2*(8*x^22) := by ring

lemma fit (x m f g : ℕ) (hx : 5 ≤ x) (hm : x^35 ≤ 2*m)
    (hf : x^22 ≤ 8*f ∧ f ≤ 8*x^22)
    (hg : (x^35)^2 ≤ 2*(f*g) ∧ f*g ≤ 2*(x^35)^2) :
    0 < f ∧ f ≤ 4*m ∧ 0 < g ∧ g ≤ 4*m*f := by
  have hpos : 0 < f*g := by
    have : 0 < (x^35)^2 := by positivity
    omega
  have hf' := Nat.pos_of_mul_pos_right hpos
  have h₁ : 8 ≤ x^13 := le_trans (by decide : 8 ≤ 5^13) (Nat.pow_le_pow_left hx _)
  have h₂ : 64 ≤ x^9 := le_trans (by decide : 64 ≤ 5^9) (Nat.pow_le_pow_left hx _)
  refine ⟨hf',?_,Nat.pos_of_mul_pos_left hpos,?_⟩
  · have h := Nat.mul_le_mul_right (x^22) h₁
    rw [← pow_add] at h
    change 8*x^22 ≤ x^35 at h
    omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*f by positivity)
    calc
      64*f*g = 64*(f*g) := by ring
      _ ≤ 64*(2*(x^35)^2) := Nat.mul_le_mul_left _ hg.2
      _ ≤ x^9*(2*(x^35)^2) := Nat.mul_le_mul_right _ h₂
      _ = 2*x^35*(x^22*x^22) := by ring
      _ ≤ 2*(2*m)*(8*f*(8*f)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul hf.1 hf.1)
      _ = 64*f*(4*m*f) := by ring

theorem cube_step (z : ℤ) (hz : 5 ≤ z.natAbs)
    (h : IsPractical (4*(z^35-1).natAbs)) :
    IsPractical (4*((z^3)^35-1).natAbs) := by
  obtain ⟨f,g,he,hfg⟩ := split_factor z
  have hb := size_three (z^5) (by
    rw [Int.natAbs_pow]; exact hz.trans (Nat.le_self_pow (by decide) _))
  have hc := size_three (z^7) (by
    rw [Int.natAbs_pow]; exact hz.trans (Nat.le_self_pow (by decide) _))
  have hd := size_three (z^35) (by
    rw [Int.natAbs_pow]; exact hz.trans (Nat.le_self_pow (by decide) _))
  rw [Int.natAbs_pow] at hb hc
  rw [Int.natAbs_pow,he] at hd
  have hm : z.natAbs^35 ≤ 2*(z^35-1).natAbs := by
    have hh := Int.natAbs_add_le (z^35-1) 1
    rw [sub_add_cancel,Int.natAbs_pow,Int.natAbs_one] at hh
    have := hz.trans (Nat.le_self_pow (by decide : 35≠0) z.natAbs)
    omega
  have hs := factor_sizes _ _ _ _ _ hz hfg (size_three z hz) hb hc
  obtain ⟨hf,h₁,hg,h₂⟩ := fit _ _ _ _ hz hm hs hd
  have hp := extend_practical h hf (by have := sigma_lower h.1; omega)
  rw [show (z^3)^35-1=(z^35-1)*((z^35)^2+z^35+1) by ring,
    Int.natAbs_mul,he,← mul_assoc,← mul_assoc]
  exact extend_practical hp hg (by have := sigma_lower hp.1; omega)


lemma nine_minus : IsPractical (4*(9^35-1)) := by
  let L : List ℕ := [2,2,2,2,2,11,11,61,71,547,1093,2664097031,374857981681]
  exact fold_sound L 1 practical_one (by unfold L; decide +kernel)

lemma nine_plus : IsPractical (4*(9^35+1)) := by
  let L : List ℕ := [2,2,2,5,5,29,1181,16493,28596961,32839661,94373861]
  exact fold_sound L 1 practical_one (by unfold L; decide +kernel)

lemma unsigned (x : ℕ) (hx : 0 < x) : ((x:ℤ)^35-1).natAbs=x^35-1 := by
  have hp : 1 ≤ x^35 := pow_pos hx _
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (R:=ℤ) hp,Int.natAbs_natCast]

lemma signed (x : ℕ) : ((-(x:ℤ))^35-1).natAbs=x^35+1 := by
  rw [show (-(x:ℤ))^35-1 = -((x:ℤ)^35+1) by ring,Int.natAbs_neg,
    ← Nat.cast_pow,← Nat.cast_add_one,Int.natAbs_natCast]

lemma neighbors (b : ℕ) (hb : b=5 ∨ b=9) (j : ℕ) :
    let x := b^(3^j)
    IsPractical (4*(x^35-1)) ∧ IsPractical (4*(x^35+1)) := by
  induction j with
  | zero =>
    simp only [pow_zero,pow_one]
    rcases hb with rfl|rfl
    · exact ⟨start_minus,start_plus⟩
    · exact ⟨nine_minus,nine_plus⟩
  | succ j ih =>
    let x := b^(3^j)
    have hx : 5 ≤ x := le_trans (by omega : 5 ≤ b)
      (Nat.le_self_pow (by positivity) _)
    dsimp only
    rw [pow_succ 3 j,pow_mul b]
    change IsPractical (4*((x^3)^35-1)) ∧ IsPractical (4*((x^3)^35+1))
    obtain ⟨ha,hc⟩ := ih
    constructor
    · rw [← unsigned (x^3) (by positivity),Nat.cast_pow]
      apply cube_step (z:=(x:ℤ)) (by simpa using hx)
      rwa [unsigned x (by omega)]
    · rw [← signed,Nat.cast_pow,show -((x:ℤ)^3)=(-(x:ℤ))^3 by ring]
      apply cube_step (z:=-(x:ℤ)) (by simpa using hx)
      rwa [signed]

/-- Two explicit families, one divisible by 5 and the other
congruent to 1 modulo 5. -/
theorem triples (b : ℕ) (hb : b=5 ∨ b=9) (j : ℕ) :
    let q := 4*(b^(3^j))^35
    IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) := by
  have h₄ : IsPractical 4 := by
    simpa using practical_mul_prime_pow (e:=2) practical_one Nat.prime_two (by decide +kernel)
  obtain ⟨ha,hc⟩ := neighbors b hb j
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.mul_sub,mul_one] using ha
  · rw [← pow_mul]
    rcases hb with rfl|rfl
    · exact practical_mul_prime_pow h₄ (by decide : Nat.Prime 5) (by decide +kernel)
    · rw [show (9:ℕ)=3^2 by decide,← pow_mul]
      exact practical_mul_prime_pow h₄ Nat.prime_three (by decide +kernel)
  · simpa only [mul_add,mul_one] using hc


lemma residual_one (j : ℕ) : (4*((9:ℕ)^(3^j))^35)%5=1 := by
  have h (i : ℕ) : (9^(3^i))%5=4 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ 3 i,pow_mul,Nat.pow_mod,ih]
  rw [Nat.mul_mod,Nat.pow_mod,h]

/-- A large least prime of the right factor forces a gap in divisor sums. -/
theorem least_bound {M a b : ℕ} (h : IsPractical M) (he : M=a*b) (_hb : 1 < b) :
    b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
  by_contra! hgap
  let k := (∑ d ∈ a.divisors,d)+1
  have hk : k < b.minFac := hgap
  have hd : b.minFac ∣ M := (Nat.minFac_dvd b).trans (by rw [he]; exact dvd_mul_left _ _)
  have hsum : b.minFac ≤ ∑ d ∈ M.divisors,d := single_le_sum
    (fun x _ => Nat.zero_le x) (Nat.mem_divisors.mpr ⟨hd,h.1.ne'⟩)
  have rep := h.2
  simp only [ArithmeticFunction.sigma_apply,pow_one] at rep
  obtain ⟨s,hs,eq⟩ := rep k (hk.le.trans hsum)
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

/-- Only the indicated small divisors need to be tested. Sufficiency
follows by transferring a least prime factor at each induction step. -/
theorem practical_iff (M : ℕ) (hm : 0 < M) (r : ℕ) (hr : IsPractical r) (hd : r ∣ M) :
    IsPractical M ↔ (∀ a b : ℕ, r ∣ a → M = a*b → a^2 < M → (b.Prime ∨ a^3 < M) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) := by
  constructor
  · intro h a b _ hab hs _
    apply least_bound h hab
    by_contra! hle
    have : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
    have : a*b ≤ a := by nlinarith
    have := Nat.le_self_pow (by decide : 2≠0) a
    omega
  · intro h
    obtain ⟨q,hq⟩ := hd
    suffices aux : ∀ b a : ℕ, M=a*b → IsPractical a → r ∣ a → IsPractical M by
      exact aux q r hq hr dvd_rfl
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a hab ha hda
      have hpos := ha.1
      have hb := Nat.pos_of_mul_pos_left (hab ▸ hm : 0 < a*b)
      by_cases he : b=1
      · simpa [hab,he] using ha
      have hp := Nat.minFac_prime he
      have hle : b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
        by_contra! hh
        have h₁ := sigma_lower ha.1
        have h₂ := Nat.le_of_dvd hb (Nat.minFac_dvd b)
        have hs : a^2 < M := by nlinarith
        apply hh.not_ge
        apply h a b hda hab hs
        by_cases hprime : b.Prime
        · exact Or.inl hprime
        · have h₃ := Nat.minFac_sq_le_self hb hprime
          have h₄ : a^2 < b := by nlinarith
          right
          nlinarith [Nat.mul_lt_mul_of_pos_left h₄ hpos]
      obtain ⟨c,hc⟩ := Nat.minFac_dvd b
      have hcpos : 0 < c := by
        by_contra! hh
        rw [show c=0 by omega,mul_zero] at hc
        omega
      have hlt : c < b := by nlinarith [hp.two_le]
      exact ih c hlt (a*b.minFac) (by rw [mul_assoc,← hc,← hab])
        (extend_practical ha hp.pos hle) (hda.trans (dvd_mul_right _ _))

lemma practical_even {M : ℕ} (h : IsPractical M) (hm : 1 < M) : 2 ∣ M := by
  have ht := least_bound h (show M=1*M by simp) hm
  simp at ht
  have := (Nat.minFac_prime (by omega : M≠1)).two_le
  have hd := Nat.minFac_dvd M
  rwa [show M.minFac=2 by omega] at hd

lemma practical_six {M : ℕ} (h : IsPractical M) (hm : 2 < M) (he : M%4=2) :
    3 ∣ M := by
  obtain ⟨b,hb⟩ := practical_even h (by omega)
  have ht := least_bound h hb (by omega)
  have hx : (∑ d ∈ (2:ℕ).divisors,d)=3 := by decide +kernel
  have := (Nat.minFac_prime (by omega : b≠1)).two_le
  have hd := Nat.minFac_dvd b
  have hu : b.minFac ≤ 4 := by omega
  have heq : b.minFac=3 := by interval_cases b.minFac <;> omega
  rw [heq] at hd
  omega



lemma four_dvd {q : ℕ} (ha : IsPractical (q-4)) (hb : IsPractical q)
    (hc : IsPractical (q+4)) : 4 ∣ q := by
  have := ha.1
  have := practical_even hb (by omega)
  by_contra hh
  have := practical_six hb (by omega) (by omega)
  have := practical_six hc (by omega) (by omega)
  omega


lemma forced (n : ℕ) (hn : n%20=15) (h : (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q)) :
    ∃ p q : ℕ, p.Prime ∧ ¬5 ∣ q ∧ n=p+q ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) := by
  obtain ⟨p,q,hp,ha,hb,hc,he⟩ := h
  have hd := four_dvd ha hb hc
  have hp' : p.Prime := by
    rcases hp with hp|hp
    · exact hp
    · have := practical_even hp (by omega)
      omega
  refine ⟨p,q,hp',?_,he,ha,hb,hc⟩
  intro hh
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp').mp (by omega)
  omega

/-- Counting only 15 mod 20 excludes all centers divisible by five,
including the entire family with base five. -/
theorem counting (h : ∀ n : ℕ, n%20=15 → (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q)) (X : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q ≤ X ∧ ¬5 ∣ q ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4)) ∧
      X/20 ≤ X.primeCounting*S.card := by
  classical
  let S := (Iic X).filter fun q => ¬5 ∣ q ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4)
  have choose_pair (k : ℕ) (hk : k ∈ range (X/20)) :
      ∃ v ∈ Nat.primesLE X ×ˢ S, 20*k+15=v.1+v.2 := by
    rw [mem_range] at hk
    have hm : (20*k+15)%20=15 := by omega
    obtain ⟨p,q,hp,hq,he,ht⟩ := forced _ hm (h _ hm)
    refine ⟨(p,q),mem_product.mpr ⟨?_,?_⟩,he⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩
    · exact mem_filter.mpr ⟨mem_Iic.mpr (by omega : q ≤ X),hq,ht⟩
  choose! F hF he using choose_pair
  have hi : Set.InjOn F ↑(range (X/20)) := by
    intro k hk l hl heq
    have h₁ := he k hk
    have h₂ := he l hl
    rw [heq] at h₁
    omega
  have hle := card_le_card_of_injOn F (show Set.MapsTo F ↑(range (X/20))
    ↑(Nat.primesLE X ×ˢ S) from fun k hk => hF k hk) hi
  rw [card_range,card_product,Nat.primesLE_card_eq_primeCounting] at hle
  refine ⟨S,?_,hle⟩
  intro q hq
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  exact ⟨mem_Iic.mp ha,hb⟩

open Filter

/-- Consequently an affirmative answer requires at least logarithmic
growth even in the subfamily of centers prime to 5. -/
theorem log_obstruction (h : ∀ n : ℕ, n%20=15 → (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q)) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ q ∈ S, q ≤ X ∧ ¬5 ∣ q ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4)) ∧ Real.log X ≤ 40*(Real.log 4+1)*S.card := by
  have hu := (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)).filter_mono
    (show Filter.map (fun n : ℕ => (n:ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  rw [eventually_map] at hu
  filter_upwards [hu,eventually_ge_atTop 40] with X hX h₀
  rw [Nat.floor_natCast] at hX
  obtain ⟨S,hs,hc⟩ := counting h X
  refine ⟨S,hs,?_⟩
  have hp : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h₁ : (X:ℝ) ≤ 40*(X.primeCounting:ℝ)*S.card := by
    exact_mod_cast (show X ≤ 40*X.primeCounting*S.card by rw [mul_assoc]; omega)
  apply le_of_mul_le_mul_left _ hp
  calc
    (X:ℝ)*Real.log X ≤ (40*(X.primeCounting:ℝ)*S.card)*Real.log X :=
      mul_le_mul_of_nonneg_right h₁ hl.le
    _ = 40*((X.primeCounting:ℝ)*Real.log X)*S.card := by ring
    _ ≤ 40*((Real.log 4+1)*X)*S.card := by
      have := (le_div_iff₀ hl).mp hX
      gcongr
    _ = (X:ℝ)*(40*(Real.log 4+1)*S.card) := by ring


lemma prac_two : IsPractical 2 := by
  simpa using extend_practical practical_one (t:=2) (by decide) (by decide +kernel)

lemma prac_four : IsPractical 4 :=
  extend_practical (t:=2) prac_two (by decide) (by decide +kernel)

lemma prac_six : IsPractical 6 :=
  extend_practical (t:=3) prac_two (by decide) (by decide +kernel)

lemma prac_eight : IsPractical 8 :=
  extend_practical (t:=2) prac_four (by decide) (by decide +kernel)

lemma early (n : ℕ) (hn : 8 < n) (he : (n-8).Prime ∨ IsPractical (n-8)) :
    (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q) := by
  have ht : IsPractical 12 :=
    extend_practical (t:=3) prac_four (by decide) (by decide +kernel)
  exact ⟨n-8,8,he,prac_four,prac_eight,ht,by omega⟩

lemma small_factor {y : ℕ} (h : IsPractical (4*y)) (hl : 1 < y) (ho : Odd y) :
    3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y := by
  have hu := least_bound h rfl hl
  rw [show (∑ d ∈ (4:ℕ).divisors,d)=7 by decide +kernel] at hu
  have hp := Nat.minFac_prime (by omega : y ≠ 1)
  have he := Nat.odd_iff.mp ho
  have hd := Nat.minFac_dvd y
  have := hp.two_le
  have : y.minFac ≤ 8 := by omega
  interval_cases y.minFac <;> omega

/-- A single divisor test on three consecutive integers, starting
the practical prefix at 4 in each case. -/
theorem center_test (x : ℕ) (hx : 2 ≤ x) :
    (IsPractical ((4*x)-4) ∧ IsPractical (4*x) ∧ IsPractical ((4*x)+4)) ↔
    (∀ y : ℕ, x-1 ≤ y → y ≤ x+1 →
        (1 < y → Odd y → 3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y) ∧
        (∀ a b : ℕ, 4 ∣ a → (4*y) = a*b → a^2 < (4*y) → (b.Prime ∨ a^3 < (4*y)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)) := by
  constructor
  · rintro ⟨ha,hb,hc⟩ y hl hu
    have hy : IsPractical (4*y) := by
      rcases (show y=x-1 ∨ y=x ∨ y=x+1 by omega) with h|h|h
      · rwa [show 4*y=4*x-4 by omega]
      · rwa [h]
      · rwa [show 4*y=4*x+4 by omega]
    exact ⟨small_factor hy,(practical_iff _ hy.1 4 prac_four (dvd_mul_right _ _)).mp hy⟩
  · intro h
    have hu (y : ℕ) (hl : x-1 ≤ y) (hr : y ≤ x+1) : IsPractical (4*y) :=
      (practical_iff (4*y) (by omega) 4 prac_four (dvd_mul_right _ _)).mpr (h y hl hr).2
    rw [show 4*x-4=4*(x-1) by omega,show 4*x+4=4*(x+1) by omega]
    exact ⟨hu _ le_rfl (by omega),hu _ (by omega) (by omega),hu _ (by omega) le_rfl⟩

lemma reduce_pair (n : ℕ) (h : (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q))
    (h₈ : ¬ ((n-8).Prime ∨ IsPractical (n-8))) :
    ∃ x p : ℕ, 3 ≤ x ∧ n=p+4*x ∧ (p.Prime ∨ IsPractical p) ∧
      (∀ y : ℕ, x-1 ≤ y → y ≤ x+1 →
        (1 < y → Odd y → 3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y) ∧
        (∀ a b : ℕ, 4 ∣ a → (4*y) = a*b → a^2 < (4*y) → (b.Prime ∨ a^3 < (4*y)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1)) := by
  obtain ⟨p,q,hp,ha,hb,hc,he⟩ := h
  obtain ⟨x,rfl⟩ := four_dvd ha hb hc
  have := ha.1
  have hl : 3 ≤ x := by
    by_contra! hh
    rw [show p=n-8 by omega] at hp
    exact h₈ hp
  exact ⟨x,p,hl,he,hp,(center_test x (by omega)).mp ⟨ha,hb,hc⟩⟩


lemma recover {n x p : ℕ} (hx : 3 ≤ x) (he : n=p+4*x)
    (hp : p.Prime ∨ IsPractical p) (ht : (∀ y : ℕ, x-1 ≤ y → y ≤ x+1 →
        (1 < y → Odd y → 3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y) ∧
        (∀ a b : ℕ, 4 ∣ a → (4*y) = a*b → a^2 < (4*y) → (b.Prime ∨ a^3 < (4*y)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))) :
    (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q) := by
  obtain ⟨ha,hb,hc⟩ := (center_test x (by omega)).mpr ht
  exact ⟨p,4*x,hp,ha,hb,hc,he⟩

lemma prime_progression (M N : ℕ) (hm : 0 < M) :
    ∃ p > N, p.Prime ∧ M ∣ p+1 := by
  let _ : NeZero M := ⟨hm.ne'⟩
  obtain ⟨p,hp,hprime,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (-1 : ZMod M) from isUnit_one.neg) N
  exact ⟨p,hp,hprime,by rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,
    Nat.cast_one,he,neg_add_cancel]⟩

set_option maxHeartbeats 1200000 in
/-- For any cutoff B and
any designated center q up to B, arbitrarily large prime translates
of q admit no other center up to B. Choose p = -1 modulo a factorial.
For t ≠ q the obstruction is the divisor |q-t-1| of p+q-t. -/
theorem isolate (q B N : ℕ) (ht : IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4)) (hb : q ≤ B) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ (p+1)%20=0 ∧
      ∀ u t : ℕ, (u.Prime ∨ IsPractical u) → IsPractical (t-4) →
        IsPractical t → IsPractical (t+4) → p+q=u+t → t ≤ B → t=q := by
  obtain ⟨p,hp,hprime,hdiv⟩ := prime_progression (B+20).factorial
    (N+3*B+20) (Nat.factorial_pos _)
  have hall (d : ℕ) (hl : 0 < d) (hu : d ≤ B+20) : d ∣ p+1 :=
    (Nat.dvd_factorial hl hu).trans hdiv
  have hw := hall 20 (by decide) (by omega)
  refine ⟨p,by omega,hprime,Nat.mod_eq_zero_of_dvd hw,?_⟩
  intro u t hu ha hc hd hn hle
  have h₁ := four_dvd ht.1 ht.2.1 ht.2.2
  have h₂ := four_dvd ha hc hd
  have hup : u.Prime := by
    rcases hu with h|h
    · exact h
    · have := practical_even h (by omega)
      omega
  rcases lt_trichotomy t q with h|h|h
  · have h₃ := hall (q-t-1) (by omega) (by omega)
    have hh : q-t-1 ∣ u := by
      rw [show u=p+1+(q-t-1) by omega]
      exact dvd_add h₃ dvd_rfl
    have := (Nat.dvd_prime hup).mp hh
    omega
  · exact h
  · have h₃ := hall (t+1-q) (by omega) (by omega)
    have hh : t+1-q ∣ u := by
      rw [show u=p+1-(t+1-q) by omega]
      exact Nat.dvd_sub h₃ dvd_rfl
    have := (Nat.dvd_prime hup).mp hh
    omega

/-- Arbitrarily large successful inputs in the forced class with
both summands large and all smaller centers excluded. -/
theorem fifteen_family (N : ℕ) :
    ∃ p q : ℕ, N < p ∧ N < q ∧ (p+q)%20=15 ∧ p.Prime ∧
      (IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4)) ∧
      ∀ u t : ℕ, (u.Prime ∨ IsPractical u) → IsPractical (t-4) →
        IsPractical t → IsPractical (t+4) → p+q=u+t → q ≤ t := by
  let q := 4*((9:ℕ)^(3^N))^35
  have hl : N < q := by
    have h₁ := Nat.lt_two_pow_self (n:=N)
    have h₂ := Nat.pow_le_pow_left (by decide : 2 ≤ 3) N
    have h₃ := Nat.lt_two_pow_self (n:=3^N)
    have h₄ := Nat.pow_le_pow_left (by decide : 2 ≤ 9) (3^N)
    have h₅ := Nat.le_self_pow (by decide : 35 ≠ 0) ((9:ℕ)^(3^N))
    unfold q
    omega
  have hr : q%5=1 := residual_one _
  have h₄ : 4 ∣ q := dvd_mul_right _ _
  have ht := triples 9 (Or.inr rfl) N
  obtain ⟨p,hp,hprime,he,hu⟩ := isolate q q N ht le_rfl
  have hq : q%20=16 := by
    have := Nat.mod_lt q (by decide : 0 < 20)
    interval_cases hh : q%20 <;> omega
  refine ⟨p,q,hp,hl,by omega,hprime,ht,?_⟩
  intro u t ha hb hc hd heq
  by_contra! hh
  exact hh.ne (hu u t ha hb hc hd heq hh.le)

def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n%20=15 → ¬ ((n-8).Prime ∨ IsPractical (n-8)) →
    ∃ x p : ℕ, 3 ≤ x ∧ n=p+4*x ∧ p.Prime ∧ ¬5 ∣ x ∧
      (∀ y : ℕ, x-1 ≤ y → y ≤ x+1 →
        (1 < y → Odd y → 3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y) ∧
        (∀ a b : ℕ, 4 ∣ a → (4*y) = a*b → a^2 < (4*y) → (b.Prime ∨ a^3 < (4*y)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))

def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → n%20≠15 → ¬ ((n-8).Prime ∨ IsPractical (n-8)) →
    ∃ x p : ℕ, 3 ≤ x ∧ n=p+4*x ∧ (p=1 ∨ p.Prime) ∧
      (∀ y : ℕ, x-1 ≤ y → y ≤ x+1 →
        (1 < y → Odd y → 3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y) ∧
        (∀ a b : ℕ, 4 ∣ a → (4*y) = a*b → a^2 < (4*y) → (b.Prime ∨ a^3 < (4*y)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))

def H3 : Prop :=
  ∀ n : ℕ, 8 < n → n%4=0 → ¬ ((n-8).Prime ∨ IsPractical (n-8)) →
    ∃ x p : ℕ, 3 ≤ x ∧ n=p+4*x ∧ 0 < p ∧ 4 ∣ p ∧
      (∀ a b : ℕ, 4 ∣ a → p = a*b → a^2 < p → (b.Prime ∨ a^3 < p) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ y : ℕ, x-1 ≤ y → y ≤ x+1 →
        (1 < y → Odd y → 3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y) ∧
        (∀ a b : ℕ, 4 ∣ a → (4*y) = a*b → a^2 < (4*y) → (b.Prime ∨ a^3 < (4*y)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))

def H4 : Prop :=
  ∀ n : ℕ, 8 < n → n%4=2 → ¬ ((n-8).Prime ∨ IsPractical (n-8)) →
    ∃ x p : ℕ, 3 ≤ x ∧ n=p+4*x ∧ (p=2 ∨ (0 < p ∧ 6 ∣ p ∧
      (∀ a b : ℕ, 6 ∣ a → p = a*b → a^2 < p → (b.Prime ∨ a^3 < p) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))) ∧
      (∀ y : ℕ, x-1 ≤ y → y ≤ x+1 →
        (1 < y → Odd y → 3 ∣ y ∨ 5 ∣ y ∨ 7 ∣ y) ∧
        (∀ a b : ℕ, 4 ∣ a → (4*y) = a*b → a^2 < (4*y) → (b.Prime ∨ a^3 < (4*y)) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1))

lemma fifteen_covers (h : H1) (n : ℕ) (hn : n%20=15) :
    (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q) := by
  by_cases hh : (n-8).Prime ∨ IsPractical (n-8)
  · exact early n (by omega) hh
  obtain ⟨x,p,hx,he,hp,_,ht⟩ := h n (by omega) hn hh
  exact recover hx he (Or.inl hp) ht

theorem required_growth (h : H1) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ q ∈ S, q ≤ X ∧ ¬5 ∣ q ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4)) ∧ Real.log X ≤ 40*(Real.log 4+1)*S.card :=
  log_obstruction (fifteen_covers h)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a208246.main := by
  intro h₁ h₂ h₃ h₄ n hn
  by_cases hh : (n-8).Prime ∨ IsPractical (n-8)
  · exact early n hn hh
  by_cases hf : n%20=15
  · exact fifteen_covers h₁ n hf
  by_cases ho : Odd n
  · obtain ⟨x,p,hx,he,hp,ht⟩ := h₂ n hn ho hf hh
    refine recover hx he ?_ ht
    rcases hp with rfl|hp
    · exact Or.inr practical_one
    · exact Or.inl hp
  rw [Nat.odd_iff] at ho
  by_cases hd : n%4=0
  · obtain ⟨x,p,hx,he,hp,hf,hg,ht⟩ := h₃ n hn hd hh
    exact recover hx he (Or.inr ((practical_iff p hp 4 prac_four hf).mpr hg)) ht
  · obtain ⟨x,p,hx,he,hp,ht⟩ := h₄ n hn (by omega) hh
    refine recover hx he ?_ ht
    right
    rcases hp with rfl|⟨hpos,hdiv,hg⟩
    · exact prac_two
    · exact (practical_iff p hpos 6 prac_six hdiv).mpr hg

lemma even_case {n p x : ℕ} (hn : n%2=0) (he : n=p+4*x)
    (hp : p.Prime ∨ IsPractical p) : IsPractical p := by
  rcases hp with hp|hp
  · have ht := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by omega)
    rw [← ht]; exact prac_two
  · exact hp

/-- Thus all four subproblems are necessary as well as sufficient. -/
theorem converse (h : ∀ n : ℕ, 8 < n → (∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q-4) ∧ IsPractical q ∧ IsPractical (q+4) ∧ n=p+q)) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn h₁ hh
    obtain ⟨p,q,hp,hq,he,ha,hb,hc⟩ := forced n h₁ (h n hn)
    obtain ⟨x,rfl⟩ := four_dvd ha hb hc
    have := ha.1
    have hx : 3 ≤ x := by
      by_contra! h'
      apply hh
      exact Or.inl (by rwa [show n-8=p by omega])
    exact ⟨x,p,hx,he,hp,fun hd => hq (hd.trans (dvd_mul_left _ _)),
      (center_test x (by omega)).mp ⟨ha,hb,hc⟩⟩
  · intro n hn ho _ hh
    obtain ⟨x,p,hx,he,hp,ht⟩ := reduce_pair n (h n hn) hh
    refine ⟨x,p,hx,he,?_,ht⟩
    rcases hp with hp|hp
    · exact Or.inr hp
    left
    by_contra h'
    have := hp.1
    rw [Nat.odd_iff] at ho
    have := practical_even hp (by omega)
    omega
  · intro n hn hd hh
    obtain ⟨x,p,hx,he,hp,ht⟩ := reduce_pair n (h n hn) hh
    have ha := even_case (by omega) he hp
    exact ⟨x,p,hx,he,ha.1,by omega,(practical_iff p ha.1 4 prac_four (by omega)).mp ha,ht⟩
  · intro n hn hd hh
    obtain ⟨x,p,hx,he,hp,ht⟩ := reduce_pair n (h n hn) hh
    have ha := even_case (by omega) he hp
    refine ⟨x,p,hx,he,?_,ht⟩
    by_cases h₂ : p=2
    · exact Or.inl h₂
    have := practical_six ha (by omega) (by omega)
    have h₆ : 6 ∣ p := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      (by omega) this
    exact Or.inr ⟨ha.1,h₆,(practical_iff p ha.1 6 prac_six h₆).mp ha⟩



end OMA.R_oeis_a208246_R2
