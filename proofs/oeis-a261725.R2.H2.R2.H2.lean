import OMAReductions.R_oeis_a261725_R2_H2_R2
import Mathlib

-- Credit: @seionwon (first proof of H2, receipt 147189)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373603

/-!
A short proof of the common-threshold projection lemma for A261725.
Valdemar1703 with Codex (GPT-6.3 Astra), based on DecimalPatterns in
https://github.com/Valdemar1703/open-math-agents/tree/c93af449ae0bbf24b9df845d90ed786fe9d19edc/research/oeis-a261725/IndependentDigits/

The sequence is due to Eric Angelini, https://oeis.org/A261725 .
Sudharsan Rajendiran formalized it. The finite scans in the surrounding
problem come from the reduction by @a458312. This lemma concerns arbitrary
sets of decimal words. It uses Mathlib's Sauer-Shelah inequality on the
nine binary threshold tests per digit, then keeps one threshold.
-/

namespace DecimalPatterns
open Finset Filter
open scoped Classical Topology

variable {x y d a b t m : ℕ}

noncomputable def tests (d x : ℕ) : Finset (ℕ × ℕ) :=
  (range d ×ˢ Icc 1 9).filter (fun z => z.2 ≤ x / 10^z.1 % 10)

lemma decimal_ext (hx : x < 10^d) (hy : y < 10^d)
    (h : ∀ i < d, x / 10^i % 10 = y / 10^i % 10) : x = y := by
  have hh : ∀ i ≤ d, x / 10^i = y / 10^i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
    | of_succ j hj ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at ih
      have := h j hj
      omega
  simpa using hh 0 (Nat.zero_le _)

lemma tests_inj (hx : x < 10^d) (hy : y < 10^d) (he : tests d x = tests d y) : x = y := by
  apply decimal_ext hx hy
  intro i hi
  have h : ∀ q : ℕ, 1 ≤ q → q ≤ 9 → (q ≤ x / 10^i % 10 ↔ q ≤ y / 10^i % 10) := by
    intro q hq hq'
    have hh : (i,q) ∈ tests d x ↔ (i,q) ∈ tests d y := by rw [he]
    simpa [tests,hi,hq,hq'] using hh
  by_contra h'
  rcases lt_or_gt_of_ne h' with h'|h'
  · exact h'.not_ge ((h (y/10^i%10) (by omega) (by omega)).mpr le_rfl)
  exact h'.not_ge ((h (x/10^i%10) (by omega) (by omega)).mp le_rfl)

lemma tests_subset (d x : ℕ) : tests d x ⊆ range d ×ˢ Icc 1 9 := filter_subset ..

variable {α : Type} [DecidableEq α] {S : Finset α} {F : Finset (Finset α)}

lemma shattered_subset (hs : ∀ A ∈ F, A ⊆ S) : F.shatterer ⊆ S.powerset := by
  intro I hI
  have hh : I ∈ (F.image fun A => I ∩ A) := by
    rw [shatters_iff.mp (mem_shatterer.mp hI)]
    exact mem_powerset.mpr (Subset.rfl)
  obtain ⟨A,hA,e⟩ := mem_image.mp hh
  exact mem_powerset.mpr (show I ⊆ S from fun i hi => hs A hA
    (mem_inter.mp (show i ∈ I ∩ A from e.symm ▸ hi)).2)

lemma weighted_sauer (hs : ∀ A ∈ F, A ⊆ S)
    (ht : ∀ I ∈ F.shatterer, I.card ≤ t) {X : ℝ} (hx : 1 ≤ X) :
    (F.card : ℝ) ≤ X^t * (1 + X⁻¹)^S.card := by
  have hp : 0 < X := by linarith
  calc
    _ ≤ (F.shatterer.card : ℝ) := Nat.cast_le.mpr (card_le_card_shatterer F)
    _ = ∑ _I ∈ F.shatterer, (1:ℝ) := by simp
    _ ≤ ∑ I ∈ F.shatterer, X^t * ∏ _i ∈ I, X⁻¹ := by
      refine sum_le_sum fun I hI => ?_
      rw [prod_const,inv_pow, ← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hx (ht I hI))
    _ ≤ ∑ I ∈ S.powerset, X^t * ∏ _i ∈ I, X⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (shattered_subset hs) fun _ _ _ => by positivity
    _ = _ := by
      rw [← mul_sum, ← prod_one_add (f := fun _ => X⁻¹), prod_const]

lemma choose_base (k : ℕ) : ∃ j : ℕ, (1 + ((2:ℝ)^j)⁻¹)^k ≤ 2 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add h).pow k
  rw [add_zero,one_pow] at ht
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const (show (1:ℝ) < 2 by norm_num)).exists
  exact ⟨j,by rw [← inv_pow]; exact hj.le⟩

lemma discard_linear (k M : ℕ) : ∃ D : ℕ, ∀ d ≥ D, (2 * M * ((d:ℝ)+1))^k < (2:ℝ)^d := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).const_mul
    ((4 * (M:ℝ))^k)
  rw [mul_zero] at h
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h.eventually_lt_const (show (0:ℝ) < 1 by norm_num))
  refine ⟨D+1,fun d hd => ?_⟩
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hh := hD d (by omega)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul, ← mul_pow] at hh
  apply lt_of_le_of_lt _ hh
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sub_nonneg.mpr hd')]

lemma large_independent (A M : ℕ) :
    ∃ C D : ℕ, 0 < C ∧ ∀ d ≥ D, ∀ (S : Finset α) (F : Finset (Finset α)),
      S.card = 9*d → (∀ P ∈ F, P ⊆ S) →
      2^d ≤ (M * (d+1) * (F.card+1))^A →
      ∃ I ∈ F.shatterer, d ≤ C * I.card := by
  obtain ⟨j,hj⟩ := choose_base (9*(A*3))
  obtain ⟨D,hD⟩ := discard_linear (A*3) M
  let C := j * (A*3) + 1
  have hp : 0 < C := Nat.succ_pos _
  refine ⟨C,D,hp,?_⟩
  intro d hd S F hc hs hsize
  by_contra! h
  let r := d / C
  have hsmall : ∀ I ∈ F.shatterer, I.card ≤ r := by
    intro I hI
    exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm];exact (h I hI).le)
  let X := (2:ℝ)^j
  let Y := 1 + X⁻¹
  have hx : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hy : 1 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hb : (F.card:ℝ) + 1 ≤ 2 * (X^r * Y^(9*d)) := by
    have hu := weighted_sauer hs hsmall hx
    rw [hc] at hu
    have h1 : 1 ≤ X^r * Y^(9*d) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hx) (one_le_pow₀ hy)
    exact (add_le_add hu h1).trans_eq (two_mul _).symm
  have he : (2:ℝ)^d ≤ ((M:ℝ) * (d+1) * (F.card+1))^A := by exact_mod_cast hsize
  have hm : (2:ℝ)^d ≤ (2*M*(d+1) * (X^r * Y^(9*d)))^A := by
    refine he.trans (pow_le_pow_left₀ (by positivity) ?_ A)
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ (M:ℝ) * (d+1) by positivity)).trans_eq (by ring)
  have hr : j * r * (A*3) ≤ d := by
    rw [show j*r*(A*3)=r*(j*(A*3)) by ring]
    exact (Nat.mul_le_mul_left r (Nat.le_succ _)).trans (Nat.div_mul_le_self d C)
  have he1 : (X^r)^(A*3) ≤ (2:ℝ)^d := by
    unfold X
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by rwa [← mul_assoc])
  have he2 : (Y^(9*d))^(A*3) ≤ (2:ℝ)^d := by
    rw [← pow_mul,show 9*d*(A*3)=9*(A*3)*d by ring,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hj _
  have bad : ((2:ℝ)^d)^3 < ((2:ℝ)^d)^3 := by
    calc
      _ ≤ ((2*M*(d+1) * (X^r * Y^(9*d)))^A)^3 := pow_le_pow_left₀ (by positivity) hm _
      _ = (2*M*(d+1))^(A*3) * ((X^r)^(A*3) * (Y^(9*d))^(A*3)) := by
        rw [← pow_mul,mul_pow,mul_pow (X^r)]
      _ < 2^d * ((2:ℝ)^d * 2^d) := by
        have hxy := mul_le_mul he1 he2 (by positivity) (by positivity)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxy (by positivity))
          (mul_lt_mul_of_pos_right (hD d hd) (by positivity))
      _ = _ := by ring
  exact lt_irrefl _ bad

lemma common_threshold {P : Finset (ℕ × ℕ)} {V : Finset ℕ}
    (hp : (V.image (tests d)).Shatters P) :
    ∃ q ∈ Icc 1 9, ∃ I ⊆ range d, P.card ≤ 9 * I.card ∧
      ∀ J ⊆ I, ∃ x ∈ V, ∀ i ∈ I, (q ≤ x / 10^i % 10 ↔ i ∈ J) := by
  obtain ⟨A,hA,hpA⟩ := hp.exists_superset
  obtain ⟨x,_,rfl⟩ := mem_image.mp hA
  have hs := hpA.trans (tests_subset d x)
  let W := fun q => P.filter (fun z => z.2 = q)
  have hc : (Icc 1 9 : Finset ℕ).card = 9 := by decide
  have hm : Set.MapsTo Prod.snd P (↑(Icc 1 9) : Set ℕ) :=
    fun z hz => (mem_product.mp (hs hz)).2
  obtain ⟨q,hq,hmax⟩ := (Icc 1 9).exists_max_image (fun k => (W k).card)
    (show (Icc 1 9 : Finset ℕ).Nonempty from ⟨1,by decide⟩)
  let I := (W q).image Prod.fst
  have he : ∀ i, i ∈ I ↔ (i,q) ∈ P := by
    intro i
    constructor
    · intro hi
      obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp hi
      obtain ⟨hp',hb⟩ := mem_filter.mp hab
      change a = i at e
      change b = q at hb
      subst a b
      exact hp'
    exact fun h => mem_image.mpr ⟨(i,q),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hinj : Set.InjOn Prod.fst (↑(W q) : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    exact Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hi : I ⊆ range d := fun i h => (mem_product.mp (hs ((he i).mp h))).1
  refine ⟨q,hq,I,hi,?_,?_⟩
  · have hcard : I.card = (W q).card := card_image_of_injOn hinj
    rw [hcard, card_eq_sum_card_fiberwise hm]
    exact (sum_le_sum hmax).trans (by rw [sum_const_nat (fun _ _ => rfl),hc])
  intro J hJ
  let R := J.image (fun i => (i,q))
  have hr : R ⊆ P := by
    intro z hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    exact (he _).mp (hJ hi')
  have hf : R ∈ (V.image (tests d)).image (fun T => P ∩ T) := by
    rw [shatters_iff.mp hp]
    exact mem_powerset.mpr hr
  obtain ⟨T,hT,hTR⟩ := mem_image.mp hf
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hT
  refine ⟨y,hy,?_⟩
  intro i hi'
  have hie : (i,q) ∈ P := (he i).mp hi'
  have hh : (i,q) ∈ P ∩ tests d y ↔ (i,q) ∈ R := by rw [hTR]
  simpa [R,tests,hie,hi hi',hq] using hh

/-- Linearly many independent digit tests at a common threshold. -/
theorem projection :
  ∀ A M : ℕ, ∃ C D : ℕ, 0 < C ∧ ∀ d ≥ D, ∀ V : Finset ℕ,
    (∀ x ∈ V, x < 10^d) → 2^d ≤ (M * (d+1) * (V.card+1))^A →
    ∃ q ∈ Icc 1 9, ∃ I ⊆ range d, d ≤ C * I.card ∧
      ∀ J ⊆ I, ∃ x ∈ V, ∀ i ∈ I, (q ≤ x / 10^i % 10 ↔ i ∈ J) := by
  intro A M
  obtain ⟨C,D,hc,h⟩ := large_independent (α := ℕ × ℕ) A M
  refine ⟨C*9,D,by positivity,?_⟩
  intro d hd V hv hsize
  let F := V.image (tests d)
  let S := range d ×ˢ Icc 1 9
  have hh : S.card = 9*d := by
    have hc' : (Icc 1 9 : Finset ℕ).card = 9 := by decide
    unfold S
    rw [card_product,card_range,hc',mul_comm]
  have hs : ∀ T ∈ F, T ⊆ S := by
    intro T hT
    obtain ⟨x,_,rfl⟩ := mem_image.mp hT
    exact tests_subset ..
  have he : F.card = V.card := card_image_of_injOn
    (show Set.InjOn (tests d) V from fun x hx y hy => tests_inj (hv _ hx) (hv _ hy))
  obtain ⟨P,hP,hC⟩ := h d hd S F hh hs (by rw [he]; exact hsize)
  obtain ⟨q,hq,I,hI,hI',hp⟩ := common_threshold (mem_shatterer.mp hP)
  exact ⟨q,hq,I,hI,hC.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hI'),hp⟩

end DecimalPatterns

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R2.H2 :=
  DecimalPatterns.projection
