import OMAReductions.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1

-- Reduction oeis-a209312.R1.H2.R2.H1.R1.H2.R1.H2.R1 of step oeis-a209312.R1.H2.R2.H1.R1.H2.R1.H2
-- Source: https://oeis.org/A209312 (Zhi-Wei Sun)
-- Credit: @JeremyDevs, statement. @JJYYY-JJY, practical multiplication
-- in the ancestor oeis-a209312.R1.H2.R2. Parent split by @josephabickel.
-- Credit: @kumagi, #384975 for the one-sided CRT method and factor test.
-- Adapted also from @kumagi #385000 on https://oeis.org/A261653.
-- Credit: @science-prince #349793 for earlier practical-number lemmas.
-- Credit: @kumagi #385137 and #385246 for the practical and prime lemmas.

/-!
Many practical prime-pair shifts for one odd center.
Keep one large residue class, then retain all its off-diagonal pairs.
The sum of the two quotients has few possible values. Fixing it
forces a common midpoint, with only two orientations per shift.
-/

namespace OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a209312 Finset
open OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1
  (abundant_scale overhead automatic center_data practical_iff least_bound sigma_lower
   prac_six pair_test interior no_three)

open OMA.R_oeis_a209312_R1_H2_R2 (practical_mul)

lemma large_fiber {α : Type} (T : Finset α) (f : α → ℕ) (b : ℕ) (hb : 0 < b)
    (hf : ∀ q ∈ T, f q < b) :
    ∃ r : ℕ, T.card ≤ b * (T.filter fun q => f q = r).card := by
  obtain ⟨r,_,hr⟩ := exists_max_image (range b)
    (fun r => (T.filter fun q => f q = r).card) (nonempty_range_iff.mpr hb.ne')
  refine ⟨r,?_⟩
  calc
    T.card = ∑ i ∈ range b, (T.filter fun q => f q = i).card := by
      rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun q h => mem_range.mpr (hf q h))]
    _ ≤ ∑ _ ∈ range b, (T.filter fun q => f q = r).card := sum_le_sum hr
    _ = _ := by simp

lemma large_class (K C r : ℕ) (hr : r=1 ∨ r=59) :
    ∃ (k t : ℕ) (U : Finset ℕ), K < k ∧ 3300 < 16^k ∧
      (4*C+4)*4^k < (k+1)^3*U.card ∧ 2 ≤ U.card ∧
      ∀ q ∈ U, 16^k ≤ q ∧ q < 16^(k+1) ∧ q.Prime ∧ q%60=r ∧
        q%(2*(4*4^k))=t := by
  obtain ⟨k,T,hk,hl,hc,ht⟩ := abundant_scale K (16*C+8) r hr
  let b := 2*(4*4^k)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨t,hf⟩ := large_fiber T (fun q => q%b) b hb (fun q _ => Nat.mod_lt q hb)
  let U := T.filter (fun q => q%b=t)
  have hub : (4*C+4)*4^k < (k+1)^3*U.card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    calc
      b*((4*C+4)*4^k) = (2*(16*C+8)+16)*16^k := by
        unfold b
        rw [show (16:ℕ)=4*4 by decide,mul_pow]
        ring
      _ < _ := hc
      _ ≤ (k+1)^3*(b*U.card) := Nat.mul_le_mul_left _ hf
      _ = _ := by ring
  refine ⟨k,t,U,hk,hl,hub,?_,?_⟩
  · by_contra! hh
    have := Nat.mul_le_mul_left ((k+1)^3) (show U.card ≤ 1 by omega)
    nlinarith [overhead k,show 0 < 4^k by positivity]
  · intro q hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    obtain ⟨a,b,c,d⟩ := ht q h₁
    exact ⟨a,b,c,d,h₂⟩

lemma orient (S : Finset (ℕ × ℕ)) (n : ℕ)
    (hs : ∀ z ∈ S, z.1+z.2=2*n ∧ z.1≠z.2) :
    S.card ≤ 2 * (S.image fun z => (max z.1 z.2-min z.1 z.2)/2).card := by
  let f := fun z : ℕ × ℕ => (max z.1 z.2-min z.1 z.2)/2
  let g := fun z : ℕ × ℕ => (if z.1 < z.2 then 0 else 1, f z)
  have hi : Set.InjOn g ↑S := by
    intro z hz w hw he
    obtain ⟨hz₁,hz₂⟩ := hs z hz
    obtain ⟨hw₁,hw₂⟩ := hs w hw
    simp only [g,Prod.mk.injEq,f] at he
    obtain ⟨h₁,h₂⟩ := he
    apply Prod.ext <;> split at h₁ <;> split at h₁ <;> omega
  have hm : Set.MapsTo g ↑S ↑(range 2 ×ˢ S.image f) := by
    intro z hz
    exact mem_product.mpr ⟨mem_range.mpr (by simp only [g]; split <;> decide),
      mem_image_of_mem f hz⟩
  simpa only [card_product,card_range] using card_le_card_of_injOn g hm hi

lemma common_center {k r t : ℕ} (U : Finset ℕ) (hu : 2 ≤ U.card)
    (ht : ∀ q ∈ U, 16^k ≤ q ∧ q < 16^(k+1) ∧ q.Prime ∧ q%60=r ∧
        q%(2*(4*4^k))=t) :
    ∃ (n : ℕ) (W : Finset ℕ), 16^k ≤ n ∧ n < 16^(k+1) ∧ n%60=r ∧
      U.card^2 ≤ 16*4^k*W.card ∧
      ∀ p ∈ W, Practical p ∧ 60 ∣ p ∧ p < n ∧ (n-p).Prime ∧ (n+p).Prime := by
  let b := 2*(4*4^k)
  have hb : 0 < b := by unfold b; positivity
  have bd (q : ℕ) (hq : q ∈ U) : q/b < 2*4^k := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [show 2*4^k*b = 16^(k+1) by
      unfold b
      rw [pow_succ,show (16:ℕ)=4*4 by decide,mul_pow]
      ring]
    exact (ht q hq).2.1
  let f := fun z : ℕ × ℕ => z.1/b+z.2/b
  have hf (z : ℕ × ℕ) (hz : z ∈ U.offDiag) : f z < 4*4^k := by
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hz
    unfold f
    have := bd z.1 h₁
    have := bd z.2 h₂
    omega
  obtain ⟨j,hj⟩ := large_fiber U.offDiag f _ (by positivity) hf
  let S := U.offDiag.filter (fun z => f z=j)
  let n := t+4*4^k*j
  let W := S.image (fun z => (max z.1 z.2-min z.1 z.2)/2)
  have sums (z : ℕ × ℕ) (hz : z ∈ S) : z.1+z.2=2*n ∧ z.1≠z.2 := by
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    obtain ⟨hl,hq,hne⟩ := mem_offDiag.mp ha
    have hl' : z.1%b=t := (ht _ hl).2.2.2.2
    have hq' : z.2%b=t := (ht _ hq).2.2.2.2
    refine ⟨?_,hne⟩
    calc
      _ = (z.1%b+b*(z.1/b))+(z.2%b+b*(z.2/b)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = 2*t+b*f z := by rw [hl',hq']; unfold f; ring
      _ = 2*n := by rw [he]; unfold b n; ring
  have hcard : U.card^2 ≤ 16*4^k*W.card := by
    calc
      _ ≤ 2*U.offDiag.card := by
        rw [offDiag_card,pow_two]
        have := Nat.mul_le_mul_right U.card hu
        omega
      _ ≤ 2*(4*4^k*S.card) := Nat.mul_le_mul_left _ hj
      _ ≤ 2*(4*4^k*(2*W.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (orient S n sums))
      _ = _ := by ring
  have data (p : ℕ) (hp : p ∈ W) :
      16^k ≤ n ∧ n < 16^(k+1) ∧ n%60=r ∧
      Practical p ∧ 60 ∣ p ∧ p < n ∧ (n-p).Prime ∧ (n+p).Prime := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp (mem_filter.mp hz).1
    have hsum := (sums z hz).1
    have ho : min z.1 z.2 ∈ U ∧ max z.1 z.2 ∈ U := by
      rcases le_total z.1 z.2 with h|h
      · rw [min_eq_left h,max_eq_right h]; exact ⟨h₁,h₂⟩
      · rw [min_eq_right h,max_eq_left h]; exact ⟨h₂,h₁⟩
    obtain ⟨ha,_,hp,hr,he⟩ := ht _ ho.1
    obtain ⟨_,hd,hp',hr',he'⟩ := ht _ ho.2
    have h := center_data ha hd (by omega) (he.trans he'.symm) hr hr'
    dsimp only at h
    rw [show (max z.1 z.2+min z.1 z.2)/2=n by omega] at h
    obtain ⟨h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := h
    exact ⟨h₄,h₅,h₆,h₇,h₈,h₉,h₁₀.symm ▸ hp,h₁₁.symm ▸ hp'⟩
  have hw : 0 < W.card := by
    by_contra! h
    rw [show W.card=0 by omega,mul_zero] at hcard
    nlinarith
  obtain ⟨p,hp⟩ := card_pos.mp hw
  obtain ⟨h₁,h₂,h₃,_⟩ := data p hp
  exact ⟨n,W,h₁,h₂,h₃,hcard,fun p hp => (data p hp).2.2.2⟩

lemma loss (k : ℕ) : (k+1)^6 ≤ 4096*4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hh : k < 4
    · interval_cases k <;> decide
    have h := Nat.pow_le_pow_left (show 5*(k+1+1) ≤ 6*(k+1) by omega) 6
    rw [mul_pow,mul_pow] at h
    rw [pow_succ 4]
    omega

/-- Arbitrarily many distinct practical shifts even after both shortcuts
have failed. At good scales the lower bound grows as 4^k/(k+1)^6
with an arbitrarily large constant. -/
theorem many_shifts (K C r : ℕ) (hr : r=1 ∨ r=59) :
    ∃ (k n : ℕ) (W : Finset ℕ), K < k ∧ 16^k ≤ n ∧ n < 16^(k+1) ∧ n%60=r ∧
      3300 < n ∧ Odd n ∧ ¬ (Practical (n-1) ∧ Practical (n+1)) ∧
      ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) ∧
      ¬3 ∣ n ∧ C*4^k < (k+1)^6*W.card ∧ C < W.card ∧ W.card ≤ a n ∧
      ∀ p ∈ W, Practical p ∧ 60 ∣ p ∧ p < n ∧ (n-p).Prime ∧ (n+p).Prime := by
  obtain ⟨k,t,U,hk,hl,hub,hu,ht⟩ := large_class K (4096*C) r hr
  obtain ⟨n,W,ha,hb,he,hc,hw⟩ := common_center U hu ht
  have hn := hl.trans_le ha
  have hres : n%60=1 ∨ n%60=59 := by omega
  obtain ⟨ho,hnp,hedge⟩ := automatic hn hres
  have hbig : 4096*C*4^k < (k+1)^6*W.card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=16*4^k)
    calc
      _ ≤ ((4*(4096*C)+4)*4^k)^2 := by
        rw [mul_pow]
        have hx : 16*(4096*C) ≤ (4*(4096*C)+4)^2 := by nlinarith
        convert Nat.mul_le_mul_right ((4^k)^2) hx using 1; ring
      _ < ((k+1)^3*U.card)^2 := Nat.pow_lt_pow_left hub (by decide)
      _ = (k+1)^6*U.card^2 := by ring
      _ ≤ (k+1)^6*(16*4^k*W.card) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  have hs : C < W.card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4096*4^k)
    rw [mul_right_comm]
    exact hbig.trans_le (Nat.mul_le_mul_right _ (loss k))
  refine ⟨k,n,W,hk,ha,hb,he,hn,ho,hnp,hedge,by omega,?_,hs,?_,hw⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show C ≤ 4096*C by omega)) hbig
  · have hsub : (↑W : Set ℕ) ⊆ {p | P n p} := by
      intro p hp
      obtain ⟨h₁,_,h₂,h₃⟩ := hw p hp
      exact ⟨h₁,h₂,Or.inl h₃⟩
    have hf : {p : ℕ | P n p}.Finite :=
      (Set.finite_Iio n).subset (fun p h => (show P n p from h).2.1)
    exact (Set.ncard_coe_finset W) ▸ Set.ncard_le_ncard hsub hf

-- Scaling lemma from the even-center branch by @kumagi.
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

lemma gap_size {x b : ℕ} (hx : Practical (6*x))
    (hb : 1 < b) (hg : (∑ d ∈ (6*x).divisors,d)+1 < b.minFac) :
    12*x+1 < b := by
  have h := hx.1
  have hs := sigma_scale (show 0 < 6 by decide) (show 0 < x by omega)
  rw [show (∑ d ∈ (6:ℕ).divisors,d)=12 by decide +kernel] at hs
  have := Nat.le_of_dvd (by omega) (Nat.minFac_dvd b)
  omega

/-- Stop at the first prime too large to append. -/
theorem obstruction (m : ℕ) (hm : 0 < m) (hn : ¬Practical (6*m)) :
    ∃ x b : ℕ, m=x*b ∧ Practical (6*x) ∧ 1 < b ∧
      (∑ d ∈ (6*x).divisors,d)+1 < b.minFac := by
  suffices aux : ∀ b x : ℕ, m=x*b → Practical (6*x) →
      ∃ y c : ℕ, m=y*c ∧ Practical (6*y) ∧ 1 < c ∧
        (∑ d ∈ (6*y).divisors,d)+1 < c.minFac by
    exact aux m 1 (one_mul m).symm (by simpa using prac_six)
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro x he hx
    have hb := Nat.pos_of_mul_pos_left (he ▸ hm : 0 < x*b)
    have hb' : 1 < b := by
      by_contra! h
      rw [show b=1 by omega,mul_one] at he
      exact hn (he.symm ▸ hx)
    by_cases hg : (∑ d ∈ (6*x).divisors,d)+1 < b.minFac
    · exact ⟨x,b,he,hx,hb',hg⟩
    have hp := Nat.minFac_prime (by omega : b ≠ 1)
    obtain ⟨c,hc⟩ := Nat.minFac_dvd b
    have hpos := Nat.pos_of_mul_pos_left (hc ▸ hb : 0 < b.minFac*c)
    refine ih c (by nlinarith [hp.two_le]) (x*b.minFac) (by rw [mul_assoc,← hc,← he]) ?_
    rw [← mul_assoc]
    exact practical_mul hx hp.pos (by omega)

/-- Two factorizations at a gap agree, even when the input was
not presented with its factors in increasing order. -/
lemma gap_order {x b y c : ℕ} (hx : Practical (6*x)) (hy : Practical (6*y))
    (hg : (∑ d ∈ (6*x).divisors,d)+1 < b.minFac)
    (hk : (∑ d ∈ (6*y).divisors,d)+1 < c.minFac) (he : x*b=y*c)
    (hle : x ≤ y) : x=y := by
  have hx' := hx.1
  have hy' := hy.1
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
  have := least_bound hy (show 6*y=6*x*z by rw [hz,mul_assoc]) hz'
  omega

/-- Exact count, with no overlap or inclusion-exclusion corrections.
The first coordinate in the obstruction sum is smaller than sqrt(m/12).
G can be any finite set of positive normalized shifts. -/
theorem exact_count (G : Set ℕ) (hf : G.Finite) (hp : ∀ m ∈ G, 0 < m) :
    {m ∈ G | Practical (6*m)}.ncard +
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 12*z.1+1 < z.2 ∧ Practical (6*z.1) ∧
      (∑ d ∈ (6*z.1).divisors,d)+1 < z.2.minFac}.ncard = G.ncard := by
  let B := {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 12*z.1+1 < z.2 ∧ Practical (6*z.1) ∧
      (∑ d ∈ (6*z.1).divisors,d)+1 < z.2.minFac}
  let f := fun z : ℕ × ℕ => z.1*z.2
  have hi : Set.InjOn f B := by
    rintro ⟨x,b⟩ ⟨_,_,hx,hg⟩ ⟨y,c⟩ ⟨_,_,hy,hk⟩ he
    change x*b=y*c at he
    have hxy : x=y := by
      rcases le_total x y with h|h
      · exact gap_order hx hy hg hk he h
      · exact (gap_order hy hx hk hg he.symm h).symm
    have h₀ : 0 < 6*x := hx.1
    subst y
    rw [Nat.mul_left_cancel (by omega : 0 < x) he]
  have he : G \ (f '' B) = {m ∈ G | Practical (6*m)} := by
    ext m
    constructor
    · rintro ⟨hm,hnot⟩
      refine ⟨hm,?_⟩
      by_contra h
      obtain ⟨x,b,he,hx,hb,hg⟩ := obstruction m (hp m hm) h
      apply hnot
      exact ⟨(x,b),⟨he ▸ hm,gap_size hx hb hg,hx,hg⟩,he.symm⟩
    · rintro ⟨hm,hw⟩
      refine ⟨hm,?_⟩
      rintro ⟨⟨x,b⟩,⟨_,hb,hx,hg⟩,he⟩
      change x*b=m at he
      change 12*x+1 < b at hb
      exact hg.not_ge (least_bound hw (show 6*m=6*x*b by rw [← he,mul_assoc]) (by omega))
  have hsub : f '' B ⊆ G := by rintro _ ⟨z,hz,rfl⟩; exact hz.1
  rw [← he,← hi.ncard_image]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub hf

lemma finite_pairs (n : ℕ) :
    {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}.Finite := by
  apply (Set.finite_Iio n).subset
  intro m hm
  have h : 6*m+3 < n := hm.2.1
  exact show m < n by omega

/-- The strict inequality is a count of Goldbach pairs against a
disjoint sum of counts where the normalized difference has the
form x*b with a rough cofactor b. -/
lemma count_iff (G : Set ℕ) (hf : G.Finite) (hp : ∀ m ∈ G, 0 < m) :
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 12*z.1+1 < z.2 ∧ Practical (6*z.1) ∧
      (∑ d ∈ (6*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard ↔
    ∃ m ∈ G, Practical (6*m) := by
  have hc := exact_count G hf hp
  have hs : {m ∈ G | Practical (6*m)}.Finite := hf.subset (fun _ h => h.1)
  rw [show (∃ m ∈ G, Practical (6*m)) ↔ {m ∈ G | Practical (6*m)}.Nonempty from
    ⟨fun ⟨m,h₁,h₂⟩ => ⟨m,h₁,h₂⟩,fun ⟨m,h₁,h₂⟩ => ⟨m,h₁,h₂⟩⟩,← Set.ncard_pos hs]
  omega

lemma target_iff {n : ℕ} (hl : 3300 < n) (hn : Odd n)
    (hb : ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)))
    (ht : ¬3 ∣ n) :
    (∃ p : ℕ, 2 < p ∧ p+3 < n ∧ Nat.Coprime n p ∧ 6 ∣ p ∧
      (∀ a b : ℕ, 6 ∣ a → p = a*b → a^2 < p → (b.Prime ∨ a^3 < p) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ n → ¬ q ∣ p → q^2 ≤ n+p →
        ¬ q ∣ n+p ∧ (q^2 ≤ n-p → ¬ q ∣ n-p))) ↔
    (let G := {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}
     {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 12*z.1+1 < z.2 ∧ Practical (6*z.1) ∧
      (∑ d ∈ (6*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard) := by
  dsimp only
  rw [count_iff _ (finite_pairs n) (fun _ h => h.1)]
  constructor
  · rintro ⟨p,hp,hu,hc,hd,hg,hs⟩
    have he := Nat.even_iff.mpr (by omega : p%2=0)
    have hw := (practical_iff p (by omega) 6 prac_six hd).mpr hg
    obtain ⟨ha,hb'⟩ := (pair_test hn he hu hc (Or.inr ⟨ht,by omega⟩)).mpr hs
    obtain ⟨m,rfl⟩ := hd
    exact ⟨m,⟨by omega,hu,ha,hb'⟩,hw⟩
  · rintro ⟨m,⟨_,h₁,h₂,h₃⟩,hw⟩
    obtain ⟨p,hp,hu,hc,hg,he,htr,hs⟩ := interior hl hn hb
      ⟨6*m,hw,Nat.even_iff.mpr (by omega),by omega,h₂,h₃⟩
    have hd : 6 ∣ p := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp he)) (by tauto)
    exact ⟨p,hp,hu,hc,hd,(practical_iff p (by omega) 6 prac_six hd).mp hg,hs⟩

/-- The surplus in the counting problem is unbounded even for
centers to which neither edge argument applies. -/
theorem surplus (K C r : ℕ) (hr : r=1 ∨ r=59) :
    ∃ (k n : ℕ), K < k ∧ 16^k ≤ n ∧ n < 16^(k+1) ∧ n%60=r ∧
      3300 < n ∧ Odd n ∧ ¬ (Practical (n-1) ∧ Practical (n+1)) ∧
      ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) ∧
      ¬3 ∣ n ∧
      let G := {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}
      C + {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 12*z.1+1 < z.2 ∧ Practical (6*z.1) ∧
      (∑ d ∈ (6*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard := by
  obtain ⟨k,n,W,hk,ha,hb,he,hl,ho,hnp,hedge,ht,_,hc,_,hw⟩ := many_shifts K C r hr
  refine ⟨k,n,hk,ha,hb,he,hl,ho,hnp,hedge,ht,?_⟩
  let G := {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}
  have hf : G.Finite := finite_pairs n
  have hgood : {m ∈ G | Practical (6*m)}.Finite := hf.subset (fun _ h => h.1)
  have hi : Set.InjOn (fun p : ℕ => p/6) ↑W := by
    intro p hp q hq h
    have := (hw p hp).2.1
    have := (hw q hq).2.1
    change p/6=q/6 at h
    omega
  have hm : ∀ p ∈ (↑W : Set ℕ), p/6 ∈ {m ∈ G | Practical (6*m)} := by
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hw p hp
    have h₀ := h₁.1
    have h₆ := h₄.two_le
    have h₇ : 6*(p/6)=p := by omega
    refine ⟨⟨by omega,by omega,by rwa [h₇],by rwa [h₇]⟩,by rwa [h₇]⟩
  have hsize := Set.ncard_le_ncard_of_injOn _ hm hi hgood
  rw [Set.ncard_coe_finset] at hsize
  exact (Nat.add_lt_add_right (hc.trans_le hsize) _).trans_eq
    (exact_count G hf (fun _ h => h.1))

lemma normalize {n l : ℕ} (hn : Odd n) (ht : ¬3 ∣ n)
    (hl : 3 < l) (hu : l < n) (hp : l.Prime) (hq : (2*n-l).Prime) :
    ∃ m ∈ {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}, l=n-6*m := by
  have h₁ := Nat.odd_iff.mp hn
  have h₂ := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h₃ := no_three hp hl
  have h₄ := no_three hq (by omega)
  have hd : 6 ∣ n-l := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    have := Nat.mod_lt l (by decide : 0 < 3)
    interval_cases he : n%3 <;> interval_cases he' : l%3 <;> omega
  obtain ⟨m,hm⟩ := hd
  have he : n-6*m=l := by omega
  have he' : n+6*m=2*n-l := by omega
  exact ⟨m,⟨by omega,by omega,by rwa [he],by rwa [he']⟩,he.symm⟩

lemma small {m : ℕ} (hm : 0 < m) (hu : m < 17) : Practical (6*m) := by
  by_contra h
  obtain ⟨x,b,he,hx,hb,hg⟩ := obstruction m hm h
  have h₁ := hx.1
  have h₂ := gap_size hx hb hg
  have h₃ := Nat.le_of_dvd hm (show b ∣ m by rw [he]; exact dvd_mul_left _ _)
  have h₄ := Nat.le_of_dvd hb.le (Nat.minFac_dvd b)
  have h₅ := Nat.minFac_prime (by omega : b≠1)
  have : x=1 := by omega
  subst x
  rw [show (∑ d ∈ (6*1:ℕ).divisors,d)=12 by decide +kernel] at hg
  have h : ∀ p : Fin 17, 13 < p.val → ¬ p.val.Prime := by decide +kernel
  exact h ⟨b.minFac,by omega⟩ hg h₅

lemma wheel {n m : ℕ} (hl : 3300 < n) (hm : m ∈ {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}) :
    (n+m)%5 ≠ 0 ∧ (n-6*m=5 ∨ n%5 ≠ m%5) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := hm
  have h₄ : ¬5 ∣ n+6*m := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h₃).mp hd
    omega
  refine ⟨by omega,?_⟩
  by_cases he : n%5=m%5
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_five h₂).mp (by omega)).symm
  exact Or.inr he

/-- Existence of a distinct Goldbach pair, with no practicality
condition on its half-difference. -/
def H1 : Prop :=
  ∀ n : ℕ, 3300 < n → Odd n → ¬ (Practical (n-1) ∧ Practical (n+1)) →
    ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) → ¬3 ∣ n →
    ∃ l : ℕ, 3 < l ∧ l < n ∧ l.Prime ∧ (2*n-l).Prime

/-- Conditional counting estimate. Only needed when the set is
nonempty and the entire interval of small differences fails. -/
def H2 : Prop :=
  ∀ n : ℕ, 3300 < n → Odd n → ¬ (Practical (n-1) ∧ Practical (n+1)) →
    ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) → ¬3 ∣ n →
    let G := {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}
    G.Nonempty → (∀ m ∈ G, 17 ≤ m ∧ (n+m)%5 ≠ 0 ∧ (n-6*m=5 ∨ n%5 ≠ m%5)) →
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ 12*z.1+1 < z.2 ∧ Practical (6*z.1) ∧
      (∑ d ∈ (6*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ n hl hn hnp hb ht
  obtain ⟨l,hlo,hu,hp,hq⟩ := h₁ n hl hn hnp hb ht
  obtain ⟨m,hm,_⟩ := normalize hn ht hlo hu hp hq
  apply (target_iff hl hn hb ht).mpr
  let G := {m : ℕ | 0 < m ∧ 6*m+3 < n ∧ (n-6*m).Prime ∧ (n+6*m).Prime}
  by_cases h : ∀ j ∈ G, 17 ≤ j
  · exact h₂ n hl hn hnp hb ht ⟨m,hm⟩ (fun j hj => ⟨h j hj,wheel hl hj⟩)
  push Not at h
  obtain ⟨j,hj,hsmall⟩ := h
  exact (count_iff G (finite_pairs n) (fun _ h => h.1)).mpr
    ⟨j,hj,small hj.1 hsmall⟩

theorem exact_reduction : OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => main h.1 h.2⟩
  · intro n hl hn hnp hb ht
    have he := (target_iff hl hn hb ht).mp (h n hl hn hnp hb ht)
    obtain ⟨m,⟨h₁,h₂,h₃,h₄⟩,_⟩ := (count_iff _ (finite_pairs n) (fun _ h => h.1)).mp he
    exact ⟨n-6*m,by omega,by omega,h₃,by rwa [show 2*n-(n-6*m)=n+6*m by omega]⟩
  · intro n hl hn hnp hb ht G _ _
    exact (target_iff hl hn hb ht).mp (h n hl hn hnp hb ht)

end OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1_H2_R1
