import OMAReductions.R_Green17_green_17_parts_ii_R3
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609
noncomputable section
section
namespace Green17
open Complex
def exchange {I S:Type*} [DecidableEq I] (mask:Finset I) (x y:I → S):I → S:=
  fun i => if i ∈ mask then y i else x i
def exchangePair {I S:Type*} [DecidableEq I] (mask:Finset I) (p:(I → S) × (I → S)):
    (I → S) × (I → S):=
  (exchange mask p.1 p.2,exchange mask p.2 p.1)
lemma exchangePair_involutive {I S:Type*} [DecidableEq I] (mask:Finset I):
    Function.Involutive (exchangePair (S:= S) mask):= by
  intro p
  apply Prod.ext <;> funext i <;> by_cases hi:i ∈ mask <;> simp [exchangePair,exchange,hi]
lemma exchangePair_comp {I S:Type*} [DecidableEq I] (s t:Finset I) (p:(I → S) × (I → S)):
    exchangePair s (exchangePair t p) = exchangePair (s \ t ∪ t \ s) p:= by
  apply Prod.ext <;> funext i <;> by_cases hs:i ∈ s <;> by_cases ht:i ∈ t <;>
    simp [exchangePair,exchange,hs,ht]
lemma norm_square_weighted_gram_le {I:Type*} (s:Finset I) (w:I → ℝ)
    (f g:I → ℂ) (hw:∀i ∈ s,0 ≤ w i):
    ‖∑ i ∈ s,(w i:ℂ) * (f i * star (g i))‖ ^ 2 ≤
      (∑ i ∈ s,w i * ‖f i‖ ^ 2) * (∑ i ∈ s,w i * ‖g i‖ ^ 2):= by
  let a:= fun i => √(w i) * ‖f i‖
  let b:= fun i => √(w i) * ‖g i‖
  have h0:0 ≤ ∑ i ∈ s,a i * b i:=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hx:‖∑ i ∈ s,(w i:ℂ) * (f i * star (g i))‖ ≤ ∑ i ∈ s,a i * b i:= by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i hi
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi),
      norm_star,a,b]
    nth_rw 1 [← Real.sq_sqrt (hw i hi)]
    ring
  have ha:(∑ i ∈ s,(a i)^2) = ∑ i ∈ s,w i * ‖f i‖^2:= by
    apply Finset.sum_congr rfl
    intro i hi
    simp [a,mul_pow,Real.sq_sqrt (hw i hi)]
  have hb:(∑ i ∈ s,(b i)^2) = ∑ i ∈ s,w i * ‖g i‖^2:= by
    apply Finset.sum_congr rfl
    intro i hi
    simp [b,mul_pow,Real.sq_sqrt (hw i hi)]
  have hcs:= Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [ha,hb] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans hcs
open scoped symmDiff
def swapAverage {I S:Type*} [Fintype I] [DecidableEq I]
    (f:((I → S) × (I → S)) → ℂ) (p:(I → S) × (I → S)):ℂ:=
  (∑ s:Finset I,f (exchangePair s p)) / (Fintype.card (Finset I):ℂ)
lemma swapAverage_exchangePair {I S:Type*} [Fintype I] [DecidableEq I]
    (f:((I → S) × (I → S)) → ℂ) (s:Finset I) (p:(I → S) × (I → S)):
    swapAverage f (exchangePair s p) = swapAverage f p:= by
  unfold swapAverage
  congr 1
  let e:Finset I ≃ Finset I:= (symmDiff_left_involutive s).toPerm _
  apply Fintype.sum_equiv e
  intro t
  change f (exchangePair t (exchangePair s p)) = f (exchangePair (t ∆ s) p)
  rw [exchangePair_comp,Finset.symmDiff_def]
lemma swap_inner_eq_gram {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:((I → S) × (I → S)) → ℝ)
    (f g:((I → S) × (I → S)) → ℂ)
    (hw:∀s p,w (exchangePair s p) = w p):
    (∑ p,(w p:ℂ) * (f p * star (swapAverage g p))) =
      ∑ p,(w p:ℂ) * (swapAverage f p * star (swapAverage g p)):= by
  classical
  let J:= (I → S) × (I → S)
  have hstep (s:Finset I):
      (∑ p:J,(w p:ℂ) * (f (exchangePair s p) * star (swapAverage g p))) =
      ∑ p:J,(w p:ℂ) * (f p * star (swapAverage g p)):= by
    let e:J ≃ J:= (exchangePair_involutive s).toPerm _
    apply Fintype.sum_equiv e
    intro p
    change (w p:ℂ) * (f (exchangePair s p) * star (swapAverage g p)) =
      (w (exchangePair s p):ℂ) * (f (exchangePair s p) * star (swapAverage g (exchangePair s p)))
    rw [hw,swapAverage_exchangePair]
  let N:ℂ:= Fintype.card (Finset I)
  have hN:N ≠ 0:= by
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero:Fintype.card (Finset I) ≠ 0)
  symm
  calc
    _ = (∑ p:J,∑ s:Finset I,
           (w p:ℂ) * (f (exchangePair s p) * star (swapAverage g p))) / N:= by
      rw [div_eq_mul_inv]
      change (∑ p:J,(w p:ℂ) *
          (((∑ s:Finset I,f (exchangePair s p)) * N⁻¹) * star (swapAverage g p))) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ((∑ s:Finset I,f (exchangePair s p)) *
            ((w p:ℂ) * star (swapAverage g p))) * N⁻¹:= by ring
        _ = (∑ s:Finset I,(w p:ℂ) *
            (f (exchangePair s p) * star (swapAverage g p))) * N⁻¹:= by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = _:= by
      rw [Finset.sum_comm]
      simp_rw [hstep]
      (simp [N,nsmul_eq_mul]; rfl)
lemma swap_inner_cauchy_schwarz {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:((I → S) × (I → S)) → ℝ)
    (f g:((I → S) × (I → S)) → ℂ)
    (hw:∀s p,w (exchangePair s p) = w p) (h0:∀p,0 ≤ w p):
    ‖∑ p,(w p:ℂ) * (f p * star (swapAverage g p))‖ ^ 2 ≤
      (∑ p,w p * ‖swapAverage f p‖ ^ 2) *
      (∑ p,w p * ‖swapAverage g p‖ ^ 2):= by
  rw [swap_inner_eq_gram w f g hw]
  exact norm_square_weighted_gram_le _ w _ _ (fun p _ => h0 p)
lemma prod_pair_weight_exchange_invariant {I S:Type*}
    [Fintype I] [DecidableEq I] (w:I → S → ℝ)
    (s:Finset I) (p:(I → S) × (I → S)):
    (∏ i,w i ((exchangePair s p).1 i) * w i ((exchangePair s p).2 i)) =
      ∏ i,w i (p.1 i) * w i (p.2 i):= by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi:i ∈ s <;> simp [exchangePair,exchange,hi,mul_comm]
end Green17
end
section
namespace Green17
def rectGram {X Y:Type*} [Fintype Y]
    (v:Y → ℝ) (f g:X → Y → ℂ) (x x':X):ℂ:=
  ∑ y,(v y:ℂ) * (f x y * star (g x' y))
def rectEnergy {X Y:Type*} [Fintype X] [Fintype Y]
    (u:X → ℝ) (v:Y → ℝ) (f g:X → Y → ℂ):ℝ:=
  ∑ x,∑ x',u x * u x' * ‖rectGram v f g x x'‖ ^ 2
lemma rectEnergy_cast_eq_column {X Y:Type*} [Fintype X] [Fintype Y]
    (u:X → ℝ) (v:Y → ℝ) (f g:X → Y → ℂ):
    (rectEnergy u v f g:ℂ) =
      ∑ y,∑ y',((v y * v y':ℝ):ℂ) *
        (rectGram u (Function.swap f) (Function.swap f) y y' *
          star (rectGram u (Function.swap g) (Function.swap g) y y')):= by
  classical
  let T (x x':X) (y y':Y):=
    ((u x:ℂ) * (u x':ℂ) * (v y:ℂ) * (v y':ℂ)) *
      (f x y * star (f x y') * star (g x' y) * g x' y')
  have hstar (r:ℝ):star (r:ℂ) = (r:ℂ):= Complex.conj_ofReal r
  have hsq (z:ℂ):((‖z‖ ^ 2:ℝ):ℂ) = z * star z:= by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    exact mul_comm _ _
  calc
    _ = ∑ x,∑ x',∑ y,∑ y',T x x' y y':= by
      simp only [rectEnergy,Complex.ofReal_sum,Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      simp only [hsq,rectGram,star_sum,star_mul,star_star,hstar,
        Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro y' _
      dsimp [T]
      ring
    _ = ∑ y,∑ y',∑ x,∑ x',T x x' y y':= by
      calc
        _ = ∑ x,∑ y,∑ x',∑ y',T x x' y y':= by
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y,∑ x,∑ x',∑ y',T x x' y y':= Finset.sum_comm
        _ = ∑ y,∑ x,∑ y',∑ x',T x x' y y':= by
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _:= Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _:= by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro y' _
      simp only [rectGram,Function.swap,star_sum,star_mul,hstar,star_star,
        Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      dsimp [T]
      ring
lemma rectEnergy_nonneg {X Y:Type*} [Fintype X] [Fintype Y]
    (u:X → ℝ) (v:Y → ℝ) (f g:X → Y → ℂ) (hu:∀x,0 ≤ u x):
    0 ≤ rectEnergy u v f g:=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
    mul_nonneg (mul_nonneg (hu x) (hu x')) (sq_nonneg _)
lemma rectEnergy_mixed_sq_le {X Y:Type*} [Fintype X] [Fintype Y]
    (u:X → ℝ) (v:Y → ℝ) (f g:X → Y → ℂ)
    (hu:∀x,0 ≤ u x) (hv:∀y,0 ≤ v y):
    rectEnergy u v f g ^ 2 ≤ rectEnergy u v f f * rectEnergy u v g g:= by
  let w (p:Y × Y):= v p.1 * v p.2
  let F (p:Y × Y):= rectGram u (Function.swap f) (Function.swap f) p.1 p.2
  let G (p:Y × Y):= rectGram u (Function.swap g) (Function.swap g) p.1 p.2
  have hg:= norm_square_weighted_gram_le (Finset.univ:Finset (Y × Y)) w F G
    (fun p _ => mul_nonneg (hv p.1) (hv p.2))
  have H (a b:X → Y → ℂ):
      (rectEnergy u v a b:ℂ) =
      ∑ p:Y × Y,(w p:ℂ) *
        (rectGram u (Function.swap a) (Function.swap a) p.1 p.2 *
          star (rectGram u (Function.swap b) (Function.swap b) p.1 p.2)):= by
    rw [Fintype.sum_prod_type]
    exact rectEnergy_cast_eq_column u v a b
  have Hdiag (a:X → Y → ℂ):
      rectEnergy u v a a =
        ∑ p:Y × Y,w p * ‖rectGram u (Function.swap a) (Function.swap a) p.1 p.2‖ ^ 2:= by
    apply Complex.ofReal_injective
    rw [H]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,starRingEnd_apply]; ring
  change ‖∑ p:Y × Y,(w p:ℂ) * (F p * star (G p))‖ ^ 2 ≤
      (∑ p:Y × Y,w p * ‖F p‖ ^ 2) * (∑ p:Y × Y,w p * ‖G p‖ ^ 2) at hg
  rw [← H f g] at hg
  simpa only [F,G,← Hdiag,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rectEnergy_nonneg u v f g hu)] using hg
def rectBox {X Y:Type*} [Fintype X] [Fintype Y]
    (u:X → ℝ) (v:Y → ℝ) (f₁ f₂ f₃ f₄:X → Y → ℂ):ℂ:=
  ∑ p:X × X,((u p.1 * u p.2:ℝ):ℂ) *
    (rectGram v f₁ f₃ p.1 p.2 * star (rectGram v f₄ f₂ p.1 p.2))
end Green17
end
section
namespace Green17
lemma sum_sq_le_sum_mul_sum_of_pointwise {J:Type*} (s:Finset J)
    (w a b c:J → ℝ) (hw:∀j ∈ s,0 ≤ w j) (ha:∀j ∈ s,0 ≤ a j)
    (hb:∀j ∈ s,0 ≤ b j) (hc:∀j ∈ s,0 ≤ c j)
    (h:∀j ∈ s,a j ^ 2 ≤ b j * c j):
    (∑ j ∈ s,w j * a j) ^ 2 ≤
      (∑ j ∈ s,w j * b j) * (∑ j ∈ s,w j * c j):= by
  let B:= fun j => √(w j * b j)
  let C:= fun j => √(w j * c j)
  have hB (j) (hj:j ∈ s):B j ^ 2 = w j * b j:= Real.sq_sqrt (mul_nonneg (hw j hj) (hb j hj))
  have hC (j) (hj:j ∈ s):C j ^ 2 = w j * c j:= Real.sq_sqrt (mul_nonneg (hw j hj) (hc j hj))
  have hloc:∀j ∈ s,w j * a j ≤ B j * C j:= by
    intro j hj
    have hp:(w j * a j) ^ 2 ≤ (B j * C j) ^ 2:= by
      rw [mul_pow,mul_pow,hB j hj,hC j hj]
      calc
        _ ≤ w j ^ 2 * (b j * c j):= mul_le_mul_of_nonneg_left (h j hj) (sq_nonneg _)
        _ = _:= by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hp
  have hn:0 ≤ ∑ j ∈ s,w j * a j:=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (ha j hj)
  calc
    _ ≤ (∑ j ∈ s,B j * C j) ^ 2:= pow_le_pow_left₀ hn (Finset.sum_le_sum hloc) 2
    _ ≤ (∑ j ∈ s,B j ^ 2) * (∑ j ∈ s,C j ^ 2):= Finset.sum_mul_sq_le_sq_mul_sq s B C
    _ = _:= by
      rw [Finset.sum_congr rfl hB,Finset.sum_congr rfl hC]
end Green17
end
section
namespace Green17
def maskWords {I S:Type*} [DecidableEq I] (m:Finset I):
    (I → S) ≃ (({i:I // i ∈ m} → S) × ({i:I // i ∉ m} → S)) where
  toFun x:= (fun i => x i.1,fun i => x i.1)
  invFun ab i:= if h:i ∈ m then ab.1 ⟨i,h⟩ else ab.2 ⟨i,h⟩
  left_inv x:= by funext i; by_cases h:i ∈ m <;> simp [h]
  right_inv ab:= by apply Prod.ext <;> funext i <;> simp [i.2]
lemma maskWords_exchange {I S:Type*} [DecidableEq I] (m:Finset I) (x y:I → S):
    maskWords m (exchange m x y) = ((maskWords m y).1,(maskWords m x).2):= by
  apply Prod.ext <;> funext i <;> simp [maskWords,exchange,i.2]
lemma maskWords_product_weight {I S:Type*} [Fintype I] [DecidableEq I]
    (m:Finset I) (w:I → S → ℝ) (x:I → S):
    (∏ i:{i:I // i ∈ m},w i.1 ((maskWords m x).1 i)) *
      (∏ i:{i:I // i ∉ m},w i.1 ((maskWords m x).2 i)) = ∏ i,w i (x i):= by
  simp only [maskWords,Equiv.coe_fn_mk]
  convert Fintype.prod_subtype_mul_prod_subtype (· ∈ m) (fun i => w i (x i)) using 2;
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)
def rectPairEquiv (X Y:Type*):((X × Y) × (X × Y)) ≃
    ((X × X) × (Y × Y)) where
  toFun p:= ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p:= ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _:= rfl
  right_inv _:= rfl
lemma rectBox_eq_pairs {X Y:Type*} [Fintype X] [Fintype Y]
    (u:X → ℝ) (v:Y → ℝ) (f₁ f₂ f₃ f₄:X → Y → ℂ):
    rectBox u v f₁ f₂ f₃ f₄ =
      ∑ p:(X × X) × (Y × Y),
        ((u p.1.1 * u p.1.2 * v p.2.1 * v p.2.2:ℝ):ℂ) *
          (f₁ p.1.1 p.2.1 * f₂ p.1.2 p.2.2 *
            star (f₃ p.1.2 p.2.1 * f₄ p.1.1 p.2.2)):= by
  classical
  have hs (r:ℝ):star (r:ℂ) = (r:ℂ):= Complex.conj_ofReal r
  rw [Fintype.sum_prod_type]
  unfold rectBox
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fintype.sum_prod_type,rectGram,star_sum,star_mul,star_star,hs,
    Finset.mul_sum,Finset.sum_mul,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro y' _
  ring
def maskWeight {I S:Type*} [Fintype I] [DecidableEq I]
    (m:Finset I) (w:I → S → ℝ) (x:{i:I // i ∈ m} → S):ℝ:=
  ∏ i,w i.1 (x i)
def outsideWeight {I S:Type*} [Fintype I] [DecidableEq I]
    (m:Finset I) (w:I → S → ℝ) (x:{i:I // i ∉ m} → S):ℝ:=
  ∏ i,w i.1 (x i)
def splitFn {I S:Type*} [DecidableEq I] (m:Finset I)
    (f:(I → S) → ℂ) (x:{i:I // i ∈ m} → S) (y:{i:I // i ∉ m} → S):ℂ:=
  f ((maskWords m).symm (x,y))
lemma fixedMask_eq_rectBox {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f₁ f₂ f₃ f₄:(I → S) → ℂ):
    (∑ p:(I → S) × (I → S),(((∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i)):ℝ):ℂ) *
      (f₁ p.1 * f₂ p.2 * star (f₃ (exchange m p.1 p.2) * f₄ (exchange m p.2 p.1)))) =
      rectBox (maskWeight m w) (outsideWeight m w)
        (splitFn m f₁) (splitFn m f₂) (splitFn m f₃) (splitFn m f₄):= by
  rw [rectBox_eq_pairs]
  let e:= ((maskWords (S:= S) m).prodCongr (maskWords (S:= S) m)).trans (rectPairEquiv _ _)
  apply Fintype.sum_equiv e
  intro p
  simp only [e,Equiv.trans_apply,Equiv.prodCongr_apply,rectPairEquiv,Equiv.coe_fn_mk,Prod.map_fst,Prod.map_snd]
  have h (x y:I → S):
      (maskWords m).symm ((maskWords m y).1,(maskWords m x).2) = exchange m x y:= by
    rw [← maskWords_exchange,Equiv.symm_apply_apply]
  have hs (x:I → S):exchange m x x = x:= by funext i; simp [exchange]
  simp only [splitFn,Prod.mk.eta,h,hs]
  congr 1
  congr 1
  calc
    _ = (maskWeight m w (maskWords m p.1).1 * outsideWeight m w (maskWords m p.1).2) *
        (maskWeight m w (maskWords m p.2).1 * outsideWeight m w (maskWords m p.2).2):= by
          rw [maskWeight,outsideWeight,maskWords_product_weight,
            maskWeight,outsideWeight,maskWords_product_weight]
    _ = _:= by ring
lemma rectBox_repeated_eq_energy {X Y:Type*} [Fintype X] [Fintype Y]
    (u:X → ℝ) (v:Y → ℝ) (f g:X → Y → ℂ):
    rectBox u v f g f g =
      (rectEnergy v u (Function.swap f) (Function.swap g):ℂ):= by
  rw [rectEnergy_cast_eq_column,rectBox,Fintype.sum_prod_type]
def maskEnergy {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ):ℝ:=
  rectEnergy (outsideWeight m w) (maskWeight m w)
    (Function.swap (splitFn m f)) (Function.swap (splitFn m g))
lemma maskEnergy_nonneg {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a):
    0 ≤ maskEnergy m w f g:=
  rectEnergy_nonneg _ _ _ _ fun _ => Finset.prod_nonneg fun i _ => hw i.1 _
lemma maskEnergy_mixed_sq_le {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a):
    maskEnergy m w f g ^ 2 ≤ maskEnergy m w f f * maskEnergy m w g g:=
  rectEnergy_mixed_sq_le _ _ _ _
    (fun _ => Finset.prod_nonneg fun i _ => hw i.1 _)
    (fun _ => Finset.prod_nonneg fun i _ => hw i.1 _)
lemma fixedMask_repeated_eq_energy {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ):
    (∑ p:(I → S) × (I → S),(((∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i)):ℝ):ℂ) *
      (f p.1 * g p.2 * star (f (exchange m p.1 p.2) * g (exchange m p.2 p.1)))) =
      (maskEnergy m w f g:ℂ):= by
  rw [fixedMask_eq_rectBox,rectBox_repeated_eq_energy,maskEnergy]
lemma maskEnergy_average_mixed_sq_le {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (M:Finset (Finset I)) (a:Finset I → ℝ)
    (w:I → S → ℝ) (f g:(I → S) → ℂ) (ha:∀m ∈ M,0 ≤ a m)
    (hw:∀i x,0 ≤ w i x):
    (∑ m ∈ M,a m * maskEnergy m w f g) ^ 2 ≤
      (∑ m ∈ M,a m * maskEnergy m w f f) *
      (∑ m ∈ M,a m * maskEnergy m w g g):=
  sum_sq_le_sum_mul_sum_of_pointwise M a _ _ _ ha
    (fun m _ => maskEnergy_nonneg m w f g hw)
    (fun m _ => maskEnergy_nonneg m w f f hw)
    (fun m _ => maskEnergy_nonneg m w g g hw)
    (fun m _ => maskEnergy_mixed_sq_le m w f g hw)
def swapE {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ):ℝ:=
  (∑ m:Finset I,maskEnergy m w f g) / (Fintype.card (Finset I):ℝ)
lemma swapRank_gram_eq_energy {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ):
    (∑ p:(I → S) × (I → S),
      (((∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i)):ℝ):ℂ) *
        (f p.1 * g p.2 * star (swapAverage (fun q => f q.1 * g q.2) p))) =
      (swapE w f g:ℂ):= by
  let W (p:(I → S) × (I → S)):ℂ:=
    ((∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i)):ℝ)
  let N:ℂ:= Fintype.card (Finset I)
  let K (p:(I → S) × (I → S)) (m:Finset I):=
    W p * (f p.1 * g p.2 * star (f (exchange m p.1 p.2) * g (exchange m p.2 p.1)))
  calc
    _ = (∑ p,∑ m,K p m) / N:= by
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [swapAverage,star_div₀,star_natCast,star_sum,exchangePair,W,N,K,
        ← Finset.mul_sum]
      ring
    _ = (∑ m:Finset I,(maskEnergy m w f g:ℂ)) / N:= by
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun m _ => fixedMask_repeated_eq_energy m w f g
    _ = _:= by
      simp only [swapE,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,N]
lemma swapE_mixed_sq_le {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ) (hw:∀i x,0 ≤ w i x):
    swapE w f g ^ 2 ≤ swapE w f f * swapE w g g:= by
  have h:= maskEnergy_average_mixed_sq_le Finset.univ (fun _ => 1) w f g
    (fun _ _ => zero_le_one) hw
  simp only [one_mul] at h
  unfold swapE
  rw [div_pow,div_mul_div_comm,← pow_two (Fintype.card (Finset I):ℝ)]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)
lemma swapE_eq_gram_sq {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ):
    swapE w f g =
      ∑ p:(I → S) × (I → S),
        ((∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i))) *
          ‖swapAverage (fun q => f q.1 * g q.2) p‖ ^ 2:= by
  let W (p:(I → S) × (I → S)):= (∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i))
  let F (p:(I → S) × (I → S)):= f p.1 * g p.2
  have hw (m:Finset I) (p:(I → S) × (I → S)):W (exchangePair m p) = W p:= by
    simp only [W,← Finset.prod_mul_distrib]
    exact prod_pair_weight_exchange_invariant w m p
  apply Complex.ofReal_injective
  rw [← swapRank_gram_eq_energy]
  change (∑ p,(W p:ℂ) * (F p * star (swapAverage F p))) =
    ((∑ p,W p * ‖swapAverage F p‖ ^ 2:ℝ):ℂ)
  rw [swap_inner_eq_gram W F F hw]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,starRingEnd_apply]
  ring
end Green17
end
section
namespace Green17
def wordSwapFour {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f₁ f₂ f₃ f₄:(I → S) → ℂ):ℂ:=
  ∑ p:(I → S) × (I → S),(((∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i)):ℝ):ℂ) *
    (f₁ p.1 * f₂ p.2 * star (swapAverage (fun q => f₃ q.1 * f₄ q.2) p))
lemma swapE_nonneg {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a):
    0 ≤ swapE w f g:= by
  unfold swapE
  exact div_nonneg (Finset.sum_nonneg fun m _ => maskEnergy_nonneg m w f g hw) (Nat.cast_nonneg _)
lemma wordSwapFour_repeated {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ):
    wordSwapFour w f g f g = (swapE w f g:ℂ):=
  swapRank_gram_eq_energy w f g
lemma wordSwapFour_sq_le {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f₁ f₂ f₃ f₄:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a):
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 2 ≤
      swapE w f₁ f₂ * swapE w f₃ f₄:= by
  let W (p:(I → S) × (I → S)):= (∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i))
  have hi (s:Finset I) (p:(I → S) × (I → S)):W (exchangePair s p) = W p:= by
    simp only [W,← Finset.prod_mul_distrib]
    exact prod_pair_weight_exchange_invariant w s p
  have hn (p:(I → S) × (I → S)):0 ≤ W p:=
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i (p.1 i))
      (Finset.prod_nonneg fun i _ => hw i (p.2 i))
  rw [swapE_eq_gram_sq,swapE_eq_gram_sq]
  exact swap_inner_cauchy_schwarz W (fun p => f₁ p.1 * f₂ p.2) (fun p => f₃ p.1 * f₄ p.2) hi hn
lemma wordSwapFour_fourth_le {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f₁ f₂ f₃ f₄:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a):
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 4 ≤
      swapE w f₁ f₁ * swapE w f₂ f₂ *
        (swapE w f₃ f₃ * swapE w f₄ f₄):= by
  calc
    _ = (‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 2) ^ 2:= by ring
    _ ≤ (swapE w f₁ f₂ * swapE w f₃ f₄) ^ 2:=
      pow_le_pow_left₀ (sq_nonneg _) (wordSwapFour_sq_le w f₁ f₂ f₃ f₄ hw) 2
    _ = swapE w f₁ f₂ ^ 2 * swapE w f₃ f₄ ^ 2:= by rw [mul_pow]
    _ ≤ _:= mul_le_mul (swapE_mixed_sq_le w f₁ f₂ hw)
      (swapE_mixed_sq_le w f₃ f₄ hw) (sq_nonneg _)
      (mul_nonneg (swapE_nonneg w f₁ f₁ hw) (swapE_nonneg w f₂ f₂ hw))
end Green17
end
section
namespace Green17
lemma wordSwapFour_restriction_sum_le {I S Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [Fintype Y] (w:I → S → ℝ) (μ:((Y × Y) × (Y × Y)) → ℝ)
    (v:Y → ℝ) (f:Y → (I → S) → ℂ) (hw:∀i x,0 ≤ w i x)
    (hμ:∀p,0 ≤ μ p)
    (h₁:∀H:Y × Y → ℝ,(∑ p,μ p * H p.1) =
      ∑ p:Y × Y,v p.1 * v p.2 * H p)
    (h₂:∀H:Y × Y → ℝ,(∑ p,μ p * H p.2) =
      ∑ p:Y × Y,v p.1 * v p.2 * H p):
    ‖∑ p,(μ p:ℂ) * wordSwapFour w (f p.1.1) (f p.1.2) (f p.2.1) (f p.2.2)‖ ≤
      (∑ y,v y * √(swapE w (f y) (f y))) ^ 2:= by
  let E (y:Y):= swapE w (f y) (f y)
  let R (p:Y × Y):= √(E p.1) * √(E p.2)
  let A (p:(Y × Y) × (Y × Y)):=
    ‖wordSwapFour w (f p.1.1) (f p.1.2) (f p.2.1) (f p.2.2)‖
  have hr (p:Y × Y):0 ≤ R p:= mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hra (p:(Y × Y) × (Y × Y)):A p ^ 2 ≤ R p.1 * R p.2:= by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hr p.1) (hr p.2))
    change (A p ^ 2) ^ 2 ≤ (R p.1 * R p.2) ^ 2
    calc
      _ = A p ^ 4:= by ring
      _ ≤ E p.1.1 * E p.1.2 * (E p.2.1 * E p.2.2):=
        wordSwapFour_fourth_le w _ _ _ _ hw
      _ = _:= by
        have hsq (y:Y):√(E y) ^ 2 = E y:= Real.sq_sqrt (swapE_nonneg w _ _ hw)
        simp only [R,mul_pow,hsq]
  have hcs:= sum_sq_le_sum_mul_sum_of_pointwise Finset.univ μ A
    (fun p => R p.1) (fun p => R p.2) (fun p _ => hμ p) (fun p _ => norm_nonneg _)
    (fun p _ => hr p.1) (fun p _ => hr p.2) (fun p _ => hra p)
  have hprod:(∑ p:Y × Y,v p.1 * v p.2 * R p) =
      (∑ y,v y * √(E y)) ^ 2:= by
    rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [R]
    ring
  rw [h₁ R,h₂ R,hprod] at hcs
  have hb:∑ p,μ p * A p ≤ (∑ y,v y * √(E y)) ^ 2:= by
    apply le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg _)
    simpa only [pow_two] using hcs
  refine (norm_sum_le _ _).trans ?_
  convert hb using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro p _
  simp [A,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hμ p)]
end Green17
end
section
namespace Green17
def pairWeight {I S:Type*} [Fintype I]
    (w:I → S → ℝ) (p:(I → S) × (I → S)):ℝ:=
  (∏ i,w i (p.1 i)) * (∏ i,w i (p.2 i))
def swapJointMean {I S A:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Field A] (w:((I → S) × (I → S)) → A)
    (h:((I → S) × (I → S)) → ((I → S) × (I → S)) → A):A:=
  (∑ m:Finset I,∑ p,w p * h p (exchangePair m p)) / (Fintype.card (Finset I):A)
lemma swapJointMean_first {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:((I → S) × (I → S)) → ℝ) (H:((I → S) × (I → S)) → ℝ):
    swapJointMean w (fun p _ => H p) = ∑ p,w p * H p:= by
  unfold swapJointMean
  have hN:(Fintype.card (Finset I):ℝ) ≠ 0:= by
    exact_mod_cast (Fintype.card_ne_zero:Fintype.card (Finset I) ≠ 0)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hN
lemma pairWeight_exchange {I S:Type*} [Fintype I] [DecidableEq I]
    (w:I → S → ℝ) (m:Finset I) (p:(I → S) × (I → S)):
    pairWeight w (exchangePair m p) = pairWeight w p:= by
  simp only [pairWeight,← Finset.prod_mul_distrib]
  exact prod_pair_weight_exchange_invariant w m p
lemma swapJointMean_second {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (H:((I → S) × (I → S)) → ℝ):
    swapJointMean (pairWeight w) (fun _ p => H p) =
      ∑ p,pairWeight w p * H p:= by
  have h (m:Finset I):
      (∑ p,pairWeight w p * H (exchangePair m p)) =
      ∑ p,pairWeight w p * H p:= by
    apply Fintype.sum_equiv ((exchangePair_involutive (S:= S) m).toPerm _)
    intro p
    change pairWeight w p * H (exchangePair m p) =
      pairWeight w (exchangePair m p) * H (exchangePair m p)
    rw [pairWeight_exchange]
  have hfirst:= swapJointMean_first (pairWeight w) H
  unfold swapJointMean at hfirst ⊢
  simp_rw [h]
  exact hfirst
def swapJointWeight {I S A:Type*} [Fintype I] [DecidableEq I]
    [Field A] (w:((I → S) × (I → S)) → A)
    (p:((I → S) × (I → S)) × ((I → S) × (I → S))):A:= by
  classical
  exact (∑ m:Finset I,if p.2 = exchangePair m p.1 then w p.1 else 0) /
    (Fintype.card (Finset I):A)
lemma swapJointWeight_nonneg {I S:Type*} [Fintype I] [DecidableEq I]
    (w:((I → S) × (I → S)) → ℝ) (hw:∀p,0 ≤ w p) (p):
    0 ≤ swapJointWeight w p:= by
  classical
  unfold swapJointWeight
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun m _ => by split <;> simp [hw]
lemma swapJointMean_eq_mass_sum {I S A:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [Field A] (w:((I → S) × (I → S)) → A)
    (H:((I → S) × (I → S)) → ((I → S) × (I → S)) → A):
    swapJointMean w H = ∑ p,swapJointWeight w p * H p.1 p.2:= by
  classical
  let N:A:= Fintype.card (Finset I)
  calc
    _ = (∑ m:Finset I,∑ p,∑ q,
        (if q = exchangePair m p then w p else 0) * H p q) / N:= by
      unfold swapJointMean
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      simp [ite_mul]
    _ = (∑ p,∑ q,∑ m:Finset I,
        (if q = exchangePair m p then w p else 0) * H p q) / N:= by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _:= by
      unfold swapJointWeight
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [← Finset.sum_mul,div_eq_mul_inv]
      ring
lemma swapJointWeight_complex {I S:Type*} [Fintype I] [DecidableEq I]
    (w:((I → S) × (I → S)) → ℝ) (p):
    swapJointWeight (fun x => (w x:ℂ)) p = ((swapJointWeight (A:= ℝ) w p:ℝ):ℂ):= by
  classical
  simp only [swapJointWeight,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by split <;> simp_all
end Green17
end
section
namespace Green17
lemma swapAverage_contracts_sq {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:((I → S) × (I → S)) → ℝ) (f:((I → S) × (I → S)) → ℂ)
    (hw:∀m p,w (exchangePair m p) = w p) (hw₀:∀p,0 ≤ w p):
    (∑ p,w p * ‖swapAverage f p‖ ^ 2) ≤ ∑ p,w p * ‖f p‖ ^ 2:= by
  let P:= ∑ p,w p * ‖swapAverage f p‖ ^ 2
  let Q:= ∑ p,w p * ‖f p‖ ^ 2
  have hp:0 ≤ P:=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw₀ p) (sq_nonneg _)
  have hq:0 ≤ Q:=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw₀ p) (sq_nonneg _)
  have h:= norm_square_weighted_gram_le Finset.univ w f (swapAverage f) (fun p _ => hw₀ p)
  rw [swap_inner_eq_gram w f f hw] at h
  have hr:(∑ p,(w p:ℂ) * (swapAverage f p * star (swapAverage f p))) = (P:ℂ):= by
    simp only [P,Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,starRingEnd_apply]
    ring
  rw [hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at h
  change P ^ 2 ≤ Q * P at h
  change P ≤ Q
  rcases hp.eq_or_lt with hzero | hpos
  · exact hzero.symm.trans_le hq
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hpos
lemma exchangePair_univ {I S:Type*} [Fintype I] [DecidableEq I]
    (p:(I → S) × (I → S)):exchangePair Finset.univ p = p.swap:= by
  apply Prod.ext <;> funext i <;> simp [exchangePair,exchange]
lemma swapAverage_precompose_exchangePair {I S:Type*} [Fintype I] [DecidableEq I]
    (f:((I → S) × (I → S)) → ℂ) (s:Finset I) (p:(I → S) × (I → S)):
    swapAverage (fun q => f (exchangePair s q)) p = swapAverage f p:= by
  rw [← swapAverage_exchangePair f s p]
  unfold swapAverage
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg f
  apply Prod.ext <;> funext i <;> by_cases hs:i ∈ s <;> by_cases ht:i ∈ t <;>
    simp [exchangePair,exchange,hs,ht]
lemma swapAverage_half_symmetrize {I S:Type*} [Fintype I] [DecidableEq I]
    (f:((I → S) × (I → S)) → ℂ) (p:(I → S) × (I → S)):
    swapAverage (fun q => (f q + f q.swap) / 2) p = swapAverage f p:= by
  have h:= swapAverage_precompose_exchangePair f Finset.univ p
  simp only [exchangePair_univ] at h
  have hs:(∑ t:Finset I,f ((exchangePair t p).swap)) =
      ∑ t:Finset I,f (exchangePair t p):= by
    unfold swapAverage at h
    have hn:(Fintype.card (Finset I):ℂ) ≠ 0:= by
      exact_mod_cast (Fintype.card_ne_zero:Fintype.card (Finset I) ≠ 0)
    exact (div_left_inj' hn).mp h
  unfold swapAverage
  simp_rw [div_eq_mul_inv _ (2:ℂ)]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,hs]
  ring
end Green17
end
section
namespace Green17
def wInner {A:Type*} [Fintype A]
    (w:A → ℝ) (f g:A → ℂ):ℂ:=
  ∑ a,(w a:ℂ) * (f a * star (g a))
lemma wInner_self {A:Type*} [Fintype A]
    (w:A → ℝ) (f:A → ℂ):
    wInner w f f = ((∑ a,w a * ‖f a‖ ^ 2:ℝ):ℂ):= by
  unfold wInner
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,starRingEnd_apply]
  ring
lemma wInner_prod {A:Type*} [Fintype A]
    (w:A → ℝ) (f₁ f₂ g₁ g₂:A → ℂ):
    wInner (fun p:A × A => w p.1 * w p.2)
      (fun p => f₁ p.1 * f₂ p.2) (fun p => g₁ p.1 * g₂ p.2) =
      wInner w f₁ g₁ * wInner w f₂ g₂:= by
  unfold wInner
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul,star_mul]
  ring
lemma pair_half_symmetrized_norm_sq {A:Type*} [Fintype A]
    (w:A → ℝ) (f g:A → ℂ)
    (hf:∑ a,w a * ‖f a‖ ^ 2 = 1)
    (hg:∑ a,w a * ‖g a‖ ^ 2 = 1)
    (hfg:wInner w f g = 0):
    (∑ p:A × A,(w p.1 * w p.2) * ‖(f p.1 * g p.2 + g p.1 * f p.2) / 2‖ ^ 2) = 1/2:= by
  let W (p:A × A):= w p.1 * w p.2
  let F (p:A × A):= f p.1 * g p.2
  let G (p:A × A):= g p.1 * f p.2
  have hFF:wInner W F F = 1:= by
    rw [wInner_prod,wInner_self,wInner_self,hf,hg]
    norm_num
  have hGG:wInner W G G = 1:= by
    rw [wInner_prod,wInner_self,wInner_self,hf,hg]
    norm_num
  have hFG:wInner W F G = 0:= by
    rw [wInner_prod,hfg,zero_mul]
  have hGF:wInner W G F = 0:= by
    rw [wInner_prod,hfg,mul_zero]
  apply Complex.ofReal_injective
  change ((∑ p,W p * ‖(F p + G p) / 2‖ ^ 2:ℝ):ℂ) = _
  rw [← wInner_self]
  calc
    _ = (wInner W F F + wInner W F G +
        (wInner W G F + wInner W G G)) / 4:= by
      unfold wInner
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [star_div₀,star_add,show star (2:ℂ) = 2 by norm_num]
      ring
    _ = _:= by norm_num [hFF,hFG,hGF,hGG]
lemma swapE_orthogonal_le_half {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a)
    (hf:∑ x:I → S,(∏ i,w i (x i)) * ‖f x‖ ^ 2 = 1)
    (hg:∑ x:I → S,(∏ i,w i (x i)) * ‖g x‖ ^ 2 = 1)
    (hfg:wInner (fun x:I → S => ∏ i,w i (x i)) f g = 0):
    swapE w f g ≤ 1/2:= by
  let F (p:(I → S) × (I → S)):= f p.1 * g p.2
  let H (p:(I → S) × (I → S)):= (F p + F p.swap) / 2
  have h₀ (p:(I → S) × (I → S)):0 ≤ pairWeight w p:=
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (Finset.prod_nonneg fun i _ => hw i _)
  have h:= swapAverage_contracts_sq (pairWeight w) H (pairWeight_exchange w) h₀
  have hswap (p):swapAverage H p = swapAverage F p:= swapAverage_half_symmetrize F p
  simp_rw [hswap] at h
  rw [swapE_eq_gram_sq]
  change (∑ p,pairWeight w p * ‖swapAverage F p‖ ^ 2) ≤ _
  have hs (p:(I → S) × (I → S)):
      H p = (f p.1 * g p.2 + g p.1 * f p.2) / 2:= by
    simp only [H,F,Prod.fst_swap,Prod.snd_swap]
    ring
  simp_rw [hs,pairWeight] at h
  exact h.trans_eq (pair_half_symmetrized_norm_sq (fun x:I → S => ∏ i,w i (x i)) f g hf hg hfg)
lemma swapE_le_norm_products {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a):
    swapE w f g ≤
      (∑ x:I → S,(∏ i,w i (x i)) * ‖f x‖ ^ 2) *
      (∑ y:I → S,(∏ i,w i (y i)) * ‖g y‖ ^ 2):= by
  rw [swapE_eq_gram_sq]
  let F (p:(I → S) × (I → S)):= f p.1 * g p.2
  have h:= swapAverage_contracts_sq (pairWeight w) F (pairWeight_exchange w)
    (fun p => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (Finset.prod_nonneg fun i _ => hw i _))
  change (∑ p,pairWeight w p * ‖swapAverage F p‖ ^ 2) ≤ _
  refine h.trans_eq ?_
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [pairWeight,F,norm_mul,mul_pow]
  ring
end Green17
end
section
namespace Green17
lemma wInner_sum_mul {A J K:Type*} [Fintype A] [Fintype J] [Fintype K]
    (w:A → ℝ) (f:J → A → ℂ) (g:K → A → ℂ) (c:J → ℂ) (d:K → ℂ):
    wInner w (fun a => ∑ j,c j * f j a) (fun a => ∑ k,d k * g k a) =
      ∑ j,∑ k,c j * star (d k) * wInner w (f j) (g k):= by
  let H (a:A) (j:J) (k:K):=
    (w a:ℂ) * ((c j * f j a) * star (d k * g k a))
  calc
    _ = ∑ a,∑ j,∑ k,H a j k:= by
      unfold wInner
      apply Finset.sum_congr rfl
      intro a _
      rw [star_sum,Finset.sum_mul_sum]
      simp only [Finset.mul_sum,H]
    _ = ∑ j,∑ a,∑ k,H a j k:= Finset.sum_comm
    _ = ∑ j,∑ k,∑ a,H a j k:=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _:= by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      unfold wInner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [H,star_mul]
      ring
lemma weighted_orthonormal_sum_norm_sq {A J:Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (w:A → ℝ) (f:J → A → ℂ) (c:J → ℂ)
    (hf:∀j k,wInner w (f j) (f k) = if j = k then 1 else 0):
    (∑ a,w a * ‖∑ j,c j * f j a‖ ^ 2) = ∑ j,‖c j‖ ^ 2:= by
  apply Complex.ofReal_injective
  rw [← wInner_self,wInner_sum_mul]
  simp_rw [hf]
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp only [ite_true,mul_one,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,starRingEnd_apply]
    ring
  · intro k _ h
    simp [Ne.symm h]
  · simp
lemma weighted_orthonormal_pair {A J:Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (w:A → ℝ) (f:J → A → ℂ)
    (hf:∀j k,wInner w (f j) (f k) = if j = k then 1 else 0)
    (j k:J × J):
    wInner (fun p:A × A => w p.1 * w p.2)
      (fun p => f j.1 p.1 * f j.2 p.2) (fun p => f k.1 p.1 * f k.2 p.2) =
        if j = k then 1 else 0:= by
  rw [wInner_prod,hf,hf]
  by_cases h₁:j.1 = k.1 <;> by_cases h₂:j.2 = k.2 <;>
    simp [h₁,h₂,Prod.ext_iff]
end Green17
end
section
namespace Green17
def sumWordPairs (I J S:Type*):
    (((I ⊕ J) → S) × ((I ⊕ J) → S)) ≃
      (((I → S) × (I → S)) × ((J → S) × (J → S))):=
  ((Equiv.sumArrowEquivProdArrow I J S).prodCongr
    (Equiv.sumArrowEquivProdArrow I J S)).trans (rectPairEquiv _ _)
lemma sumWordPairs_exchange {I J S:Type*} [DecidableEq I] [DecidableEq J]
    (m:Finset (I ⊕ J)) (p:((I ⊕ J) → S) × ((I ⊕ J) → S)):
    sumWordPairs I J S (exchangePair m p) =
      (exchangePair m.toLeft (sumWordPairs I J S p).1,
       exchangePair m.toRight (sumWordPairs I J S p).2):= by
  apply Prod.ext <;> apply Prod.ext <;> funext i <;>
    simp [sumWordPairs,rectPairEquiv,exchangePair,exchange]
lemma sumWordPairs_product_weight {I J S:Type*} [Fintype I] [Fintype J]
    (w:I ⊕ J → S → ℝ) (p:((I ⊕ J) → S) × ((I ⊕ J) → S)):
    pairWeight w p =
      pairWeight (fun i => w (Sum.inl i)) (sumWordPairs I J S p).1 *
      pairWeight (fun j => w (Sum.inr j)) (sumWordPairs I J S p).2:= by
  simp only [pairWeight,Fintype.prod_sum_type,sumWordPairs,
    Equiv.trans_apply,Equiv.prodCongr_apply,rectPairEquiv,Equiv.coe_fn_mk,
    Prod.map_fst,Prod.map_snd,Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd]
  ring
lemma card_sum_masks {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]:
    Fintype.card (Finset (I ⊕ J)) = Fintype.card (Finset I) * Fintype.card (Finset J):= by
  rw [Fintype.card_congr (Finset.sumEquiv (α:= I) (β:= J)).toEquiv,Fintype.card_prod]
lemma swapJointMean_sum_coordinates {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w:I ⊕ J → S → ℝ)
    (H:((I → S) × (I → S)) → ((I → S) × (I → S)) →
        ((J → S) × (J → S)) → ((J → S) × (J → S)) → ℂ):
    swapJointMean (fun p => (pairWeight w p:ℂ))
      (fun p q => H (sumWordPairs I J S p).1 (sumWordPairs I J S q).1
        (sumWordPairs I J S p).2 (sumWordPairs I J S q).2) =
      swapJointMean (fun p => (pairWeight (fun i => w (Sum.inl i)) p:ℂ))
        (fun p q => swapJointMean (fun r => (pairWeight (fun j => w (Sum.inr j)) r:ℂ))
          (fun r s => H p q r s)):= by
  classical
  let W (p:(I → S) × (I → S)):ℂ:= pairWeight (fun i => w (Sum.inl i)) p
  let V (r:(J → S) × (J → S)):ℂ:= pairWeight (fun j => w (Sum.inr j)) r
  let K (m:Finset I) (p:(I → S) × (I → S)) (n:Finset J) (r:(J → S) × (J → S)):=
    W p * V r * H p (exchangePair m p) r (exchangePair n r)
  let a:ℂ:= Fintype.card (Finset I)
  let b:ℂ:= Fintype.card (Finset J)
  calc
    _ = (∑ m,∑ n,∑ p,∑ r,K m p n r) / (a * b):= by
      unfold swapJointMean
      rw [card_sum_masks,Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type (fun mn:Finset I × Finset J => ∑ p,∑ r,K mn.1 p mn.2 r)]
      apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
      intro m
      change _ = ∑ p,∑ r,K m.toLeft p m.toRight r
      rw [← Fintype.sum_prod_type (fun pr:((I → S) × (I → S)) × ((J → S) × (J → S)) =>
        K m.toLeft pr.1 m.toRight pr.2)]
      apply Fintype.sum_equiv (sumWordPairs I J S)
      intro p
      dsimp only
      rw [sumWordPairs_exchange,sumWordPairs_product_weight,Complex.ofReal_mul]
    _ = (∑ m,∑ p,∑ n,∑ r,K m p n r) / (a * b):= by
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _:= by
      unfold swapJointMean
      change _ = (∑ m:Finset I,∑ p,W p *
        ((∑ n:Finset J,∑ r,V r * H p (exchangePair m p) r (exchangePair n r)) / b)) / a
      rw [mul_comm a b,← div_div]
      congr 1
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.mul_sum,K,mul_assoc]
lemma wordSwapFour_eq_swapJointMean {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f₁ f₂ f₃ f₄:(I → S) → ℂ):
    wordSwapFour w f₁ f₂ f₃ f₄ = swapJointMean
      (fun p => (pairWeight w p:ℂ))
      (fun p q => f₁ p.1 * f₂ p.2 * star (f₃ q.1 * f₄ q.2)):= by
  unfold wordSwapFour swapJointMean
  rw [Finset.sum_comm,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [swapAverage,star_div₀,star_natCast,star_sum,pairWeight,
    ← Finset.mul_sum]
  ring
def restrictSumLeft {I J S:Type*} (f:(I ⊕ J → S) → ℂ)
    (z:I → S) (x:J → S):ℂ:=
  f (Sum.elim z x)
lemma wordSwapFour_sum_restrictions {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ):
    wordSwapFour w f f f f =
      swapJointMean (fun p => (pairWeight (fun i => w (Sum.inl i)) p:ℂ)) (fun p q =>
        wordSwapFour (fun j => w (Sum.inr j)) (restrictSumLeft f p.1) (restrictSumLeft f p.2)
          (restrictSumLeft f q.1) (restrictSumLeft f q.2)):= by
  let H (p q:(I → S) × (I → S)) (r s:(J → S) × (J → S)):=
    restrictSumLeft f p.1 r.1 * restrictSumLeft f p.2 r.2 *
      star (restrictSumLeft f q.1 s.1 * restrictSumLeft f q.2 s.2)
  rw [wordSwapFour_eq_swapJointMean]
  simp_rw [wordSwapFour_eq_swapJointMean]
  convert swapJointMean_sum_coordinates w H using 1
  congr 1
  funext p q
  have ht (x:I ⊕ J → S):
      Sum.elim ((Equiv.sumArrowEquivProdArrow I J S x).1)
        ((Equiv.sumArrowEquivProdArrow I J S x).2) = x:= by
    funext i; cases i <;> rfl
  simp only [H,sumWordPairs,Equiv.trans_apply,Equiv.prodCongr_apply,rectPairEquiv,
    Equiv.coe_fn_mk,Prod.map_fst,Prod.map_snd,restrictSumLeft,ht]
lemma swapE_sum_restriction_mono {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (hw:∀i x,0 ≤ w i x):
    √(swapE w f f) ≤ ∑ y:I → S,(∏ i,w (Sum.inl i) (y i)) *
      √(swapE (fun j => w (Sum.inr j)) (restrictSumLeft f y) (restrictSumLeft f y)):= by
  let v (y:I → S):= ∏ i,w (Sum.inl i) (y i)
  let W:= pairWeight (fun (i:I) => w (Sum.inl i))
  let μ:= swapJointWeight W
  have hμ:∀p,0 ≤ μ p:= swapJointWeight_nonneg W
    (fun p => mul_nonneg (Finset.prod_nonneg fun i _ => hw _ _)
      (Finset.prod_nonneg fun i _ => hw _ _))
  have h₁ (H:(I → S) × (I → S) → ℝ):
      (∑ p,μ p * H p.1) = ∑ p:(I → S) × (I → S),v p.1 * v p.2 * H p:= by
    change (∑ p,swapJointWeight W p * (fun a _ => H a) p.1 p.2) = _
    rw [← swapJointMean_eq_mass_sum W (fun a _ => H a),swapJointMean_first]
    rfl
  have h₂ (H:(I → S) × (I → S) → ℝ):
      (∑ p,μ p * H p.2) = ∑ p:(I → S) × (I → S),v p.1 * v p.2 * H p:= by
    change (∑ p,swapJointWeight W p * (fun _ b => H b) p.1 p.2) = _
    rw [← swapJointMean_eq_mass_sum W (fun _ b => H b)]
    exact swapJointMean_second _ H
  have h:= wordSwapFour_restriction_sum_le (fun (j:J) => w (Sum.inr j)) μ v
    (restrictSumLeft f) (fun j x => hw _ _) hμ h₁ h₂
  let C (a b:(I → S) × (I → S)):=
    wordSwapFour (fun (j:J) => w (Sum.inr j)) (restrictSumLeft f a.1)
      (restrictSumLeft f a.2) (restrictSumLeft f b.1) (restrictSumLeft f b.2)
  change ‖∑ p,((swapJointWeight (A:= ℝ) W p:ℝ):ℂ) * C p.1 p.2‖ ≤ _ at h
  simp_rw [← swapJointWeight_complex] at h
  rw [← swapJointMean_eq_mass_sum (fun p => (W p:ℂ)) C] at h
  change ‖swapJointMean _ (fun p q => C p q)‖ ≤ _ at h
  rw [← wordSwapFour_sum_restrictions,wordSwapFour_repeated,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (swapE_nonneg w f f hw)] at h
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg (fun y _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw _ _) (Real.sqrt_nonneg _)),h⟩
end Green17
end
section
namespace Green17
lemma swapAverage_sum_coordinates {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (G:((I → S) × (I → S)) → ((J → S) × (J → S)) → ℂ)
    (p:((I ⊕ J) → S) × ((I ⊕ J) → S)):
    swapAverage (fun q => G (sumWordPairs I J S q).1 (sumWordPairs I J S q).2) p =
      swapAverage (fun q => swapAverage (G q) (sumWordPairs I J S p).2) (sumWordPairs I J S p).1:= by
  let a:ℂ:= Fintype.card (Finset I)
  let b:ℂ:= Fintype.card (Finset J)
  let H (m:Finset I) (n:Finset J):=
    G (exchangePair m (sumWordPairs I J S p).1) (exchangePair n (sumWordPairs I J S p).2)
  calc
    _ = (∑ m:Finset I,∑ n:Finset J,H m n) / (a*b):= by
      unfold swapAverage
      rw [card_sum_masks,Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type (fun mn:Finset I × Finset J => H mn.1 mn.2)]
      apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
      intro m
      dsimp only
      rw [sumWordPairs_exchange]
      rfl
    _ = _:= by
      unfold swapAverage
      change _ = (∑ m:Finset I,(∑ n:Finset J,H m n) / b) / a
      rw [mul_comm a b,← div_div]
      simp only [div_eq_mul_inv,Finset.sum_mul]
lemma swapAverage_singleton_of_symmetric {I S:Type*} [Fintype I] [DecidableEq I]
    [Subsingleton I]
    (G:((I → S) × (I → S)) → ℂ) (hG:∀p,G p.swap = G p)
    (p:(I → S) × (I → S)):
    swapAverage G p = G p:= by
  unfold swapAverage
  have hm (m:Finset I):G (exchangePair m p) = G p:= by
    rcases m.eq_empty_or_nonempty with he | hn
    · subst m
      apply congrArg G
      apply Prod.ext <;> funext i <;> simp [exchangePair,exchange]
    · obtain ⟨i,hi⟩:= hn
      have hu:m = Finset.univ:= by
        ext j
        have hj:j = i:= Subsingleton.elim _ _
        simp [hj,hi]
      rw [hu,exchangePair_univ,hG]
  simp only [hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hN:(Fintype.card (Finset I):ℂ) ≠ 0:= by
    exact_mod_cast (Fintype.card_ne_zero:Fintype.card (Finset I) ≠ 0)
  exact mul_div_cancel_left₀ _ hN
lemma swapAverage_sum_mul {I S K:Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (c:K → ℂ) (G:K → ((I → S) × (I → S)) → ℂ) (p:(I → S) × (I → S)):
    swapAverage (fun q => ∑ k,c k * G k q) p = ∑ k,c k * swapAverage (G k) p:= by
  unfold swapAverage
  rw [Finset.sum_comm,div_eq_mul_inv,Finset.sum_mul]
  simp only [← Finset.mul_sum,div_eq_mul_inv,mul_assoc]
lemma swapAverage_rank_flip {I S:Type*} [Fintype I] [DecidableEq I]
    (f g:(I → S) → ℂ) (p:(I → S) × (I → S)):
    swapAverage (fun q => g q.1 * f q.2) p = swapAverage (fun q => f q.1 * g q.2) p:= by
  have h:= swapAverage_precompose_exchangePair (fun q => f q.1 * g q.2) Finset.univ p
  simp only [exchangePair_univ,Prod.fst_swap,Prod.snd_swap,mul_comm] at h ⊢
  exact h
lemma singleton_spectral_average {I S K:Type*} [Fintype I] [DecidableEq I]
    [Subsingleton I] [Fintype K]
    (a:K → (I → S) → ℂ) (c:K × K → ℂ)
    (hc:∀k,c k.swap = c k) (p:(I → S) × (I → S)):
    swapAverage (fun q => ∑ k:K × K,c k * (a k.1 q.1 * a k.2 q.2)) p =
      ∑ k:K × K,c k * (a k.1 p.1 * a k.2 p.2):= by
  apply swapAverage_singleton_of_symmetric
  intro q
  apply Fintype.sum_equiv (Equiv.prodComm K K)
  intro k
  have h:= hc k
  simp only [Prod.fst_swap,Prod.snd_swap,Equiv.prodComm_apply] at h ⊢
  rw [h]
  ring
end Green17
end
section
namespace Green17
def schmidtPairCoeff {J S K:Type*} [Fintype J] [DecidableEq J]
    (b:K → (J → S) → ℂ) (lam:K → ℝ) (r:(J → S) × (J → S)) (k:K × K):ℂ:=
  ((lam k.1:ℂ) * (lam k.2:ℂ)) * swapAverage (fun t => b k.1 t.1 * b k.2 t.2) r
lemma schmidtPairCoeff_symm {J S K:Type*} [Fintype J] [DecidableEq J]
    (b:K → (J → S) → ℂ) (lam:K → ℝ) (r:(J → S) × (J → S)) (k:K × K):
    schmidtPairCoeff b lam r k.swap = schmidtPairCoeff b lam r k:= by
  simp only [schmidtPairCoeff,Prod.fst_swap,Prod.snd_swap]
  rw [swapAverage_rank_flip (b k.1) (b k.2),mul_comm (lam k.2:ℂ)]
lemma schmidt_pair_projector {I J S K:Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (f:(I ⊕ J → S) → ℂ) (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (lam:K → ℝ)
    (hf:∀z,f z =
      ∑ k,(lam k:ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (p:((I ⊕ J) → S) × ((I ⊕ J) → S)):
    swapAverage (fun q => f q.1 * f q.2) p =
      ∑ k:K × K,schmidtPairCoeff b lam (sumWordPairs I J S p).2 k *
        (a k.1 (sumWordPairs I J S p).1.1 * a k.2 (sumWordPairs I J S p).1.2):= by
  let G (q:(I → S) × (I → S)) (r:(J → S) × (J → S)):=
    (∑ k,(lam k:ℂ) * a k q.1 * b k r.1) * ∑ k,(lam k:ℂ) * a k q.2 * b k r.2
  have hfun:(fun q:((I ⊕ J) → S) × ((I ⊕ J) → S) => f q.1 * f q.2) =
      fun q => G (sumWordPairs I J S q).1 (sumWordPairs I J S q).2:= by
    funext q
    rw [hf q.1,hf q.2]
    rfl
  rw [hfun,swapAverage_sum_coordinates]
  have hright (q:(I → S) × (I → S)) (r:(J → S) × (J → S)):
      swapAverage (G q) r =
          ∑ k:K × K,schmidtPairCoeff b lam r k * (a k.1 q.1 * a k.2 q.2):= by
    have he:G q = fun r =>
        ∑ k:K × K,((lam k.1:ℂ) * (lam k.2:ℂ) * (a k.1 q.1 * a k.2 q.2)) *
          (b k.1 r.1 * b k.2 r.2):= by
      funext r
      dsimp only [G]
      rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,swapAverage_sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold schmidtPairCoeff
    ring
  simp_rw [hright]
  apply singleton_spectral_average
  exact schmidtPairCoeff_symm b lam _
lemma swapE_schmidt {I J S K:Type*} [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Subsingleton I]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (lam:K → ℝ)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hf:∀z,f z =
      ∑ k,(lam k:ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j))):
    swapE w f f =
      ∑ i:K,∑ j:K,lam i ^ 2 * lam j ^ 2 *
        swapE (fun k => w (Sum.inr k)) (b i) (b j):= by
  let W:= pairWeight (fun i:I => w (Sum.inl i))
  let V:= pairWeight (fun j:J => w (Sum.inr j))
  let C:= schmidtPairCoeff b lam
  let A (k:K × K) (q:(I → S) × (I → S)):= a k.1 q.1 * a k.2 q.2
  have hA:∀i j,wInner W (A i) (A j) = if i = j then 1 else 0:=
    weighted_orthonormal_pair (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) a ha
  rw [swapE_eq_gram_sq]
  simp_rw [schmidt_pair_projector f a b lam hf]
  calc
    _ = ∑ p:(((I → S) × (I → S)) × ((J → S) × (J → S))),
          W p.1 * V p.2 * ‖∑ k:K × K,C p.2 k * A k p.1‖ ^ 2:= by
      apply Fintype.sum_equiv (sumWordPairs I J S)
      intro p
      change pairWeight w p * ‖∑ k,C (sumWordPairs I J S p).2 k *
        A k (sumWordPairs I J S p).1‖ ^ 2 = _
      rw [sumWordPairs_product_weight]
    _ = ∑ r,V r * ∑ k:K × K,‖C r k‖ ^ 2:= by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← weighted_orthonormal_sum_norm_sq W A (C r) hA,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ k:K × K,(lam k.1 ^ 2 * lam k.2 ^ 2) *
          ∑ r,V r * ‖swapAverage (fun q => b k.1 q.1 * b k.2 q.2) r‖ ^ 2:= by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      simp only [C,schmidtPairCoeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      ring
    _ = _:= by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [swapE_eq_gram_sq]
      rfl
end Green17
end
section
namespace Green17
lemma normalized_swap_spectral_mixture_le {J:Type*} [Fintype J] [DecidableEq J]
    (w:J → ℝ) (E:J → J → ℝ) (c:ℝ)
    (hw:∀j,0 ≤ w j) (hn:∑ j,w j = 1) (hc:∀j,w j ≤ c)
    (hd:∀j,E j j ≤ 1) (ho:∀j k,j ≠ k → E j k ≤ 1/2):
    (∑ j,∑ k,w j * w k * E j k) ≤ (1+c)/2:= by
  have hl (j k:J):w j * w k * E j k ≤
      w j * w k / 2 + if j = k then w j ^ 2 / 2 else 0:= by
    by_cases h:j = k
    · subst k
      simp only [ite_true]
      have H:= mul_le_mul_of_nonneg_left (hd j) (mul_nonneg (hw j) (hw j))
      linarith
    · simp only [h,ite_false,add_zero]
      have H:= mul_le_mul_of_nonneg_left (ho j k h) (mul_nonneg (hw j) (hw k))
      linarith
  calc
    _ ≤ ∑ j,∑ k,(w j * w k / 2 + if j = k then w j ^ 2 / 2 else 0):=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hl j k
    _ = ∑ j,(w j / 2 + w j ^ 2 / 2):= by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_add_distrib]
      have H:(∑ k,w j * w k / 2) = w j / 2:= by
        simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,hn,mul_one]
      rw [H]
      simp
    _ ≤ ∑ j,(w j / 2 + c * w j / 2):= by
      apply Finset.sum_le_sum
      intro j _
      have H:w j ^ 2 ≤ c * w j:= by
        simpa only [pow_two] using (mul_le_mul_of_nonneg_right (hc j) (hw j))
      linarith
    _ = _:= by
      simp only [Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,hn,mul_one]
      ring
lemma normalized_swap_spectral_leading_weight {J:Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (w:J → ℝ) (E:J → J → ℝ) (ε:ℝ) (hw:∀j,0 ≤ w j)
    (hn:∑ j,w j = 1) (hd:∀j,E j j ≤ 1) (ho:∀j k,j ≠ k → E j k ≤ 1/2)
    (h:1-ε ≤ ∑ j,∑ k,w j * w k * E j k):
∃j,1-2*ε ≤ w j:= by
  classical
  obtain ⟨j,_,hj⟩:= Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have H:= normalized_swap_spectral_mixture_le w E (w j) hw hn
    (fun k => hj k (Finset.mem_univ k)) hd ho
  exact ⟨j,by linarith⟩
lemma spectral_mixture_single_le {J:Type*} [Fintype J] [DecidableEq J]
    (w:J → ℝ) (E:J → J → ℝ) (r:J)
    (hw:∀j,0 ≤ w j) (hn:∑ j,w j = 1) (he:∀j k,E j k ≤ 1)
    (ho:∀j k,j ≠ k → E j k ≤ 1/2):
    (∑ j,∑ k,w j * w k * E j k) ≤ w r ^ 2 * E r r + (1 - w r):= by
  let U (j:J):= if j = r then w j else 0
  let V (j:J):= if j = r then 0 else w j
  have hU:(∑ j,U j) = w r:= by simp [U]
  have hV:(∑ j,V j) = 1 - w r:= by
    have hv (j:J):U j + V j = w j:= by by_cases h:j = r <;> simp [U,V,h]
    have h:= Finset.sum_congr (rfl:(Finset.univ:Finset J) = Finset.univ) (fun j _ => hv j)
    rw [Finset.sum_add_distrib,hU,hn] at h
    linarith
  let B (j k:J):= U j * U k * E r r + (U j * V k + V j * U k)/2 + V j * V k
  have hpoint (j k:J):w j * w k * E j k ≤ B j k:= by
    by_cases hj:j = r <;> by_cases hk:k = r
    · simp [B,U,V,hj,hk]
    · have H:= mul_le_mul_of_nonneg_left (ho j k (by intro h; exact hk (h ▸ hj)))
        (mul_nonneg (hw j) (hw k))
      simp only [B,U,V,hj,hk,ite_true,ite_false,zero_mul,mul_zero,zero_add,add_zero] at *
      linarith
    · have H:= mul_le_mul_of_nonneg_left (ho j k (by intro h; exact hj (h.symm ▸ hk)))
        (mul_nonneg (hw j) (hw k))
      simp only [B,U,V,hj,hk,ite_true,ite_false,zero_mul,mul_zero,zero_add,add_zero] at *
      linarith
    · simpa [B,U,V,hj,hk] using mul_le_mul_of_nonneg_left (he j k) (mul_nonneg (hw j) (hw k))
  have hsum:(∑ j,∑ k,B j k) = w r ^ 2 * E r r + (1-w r):= by
    have H (j:J):(∑ k,B j k) =
        U j * w r * E r r + (U j * (1-w r) + V j * w r)/2 + V j * (1-w r):= by
      simp only [B,div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hU,hV]
    simp_rw [H]
    simp only [div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_mul,hU,hV]
    ring
  exact (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpoint j k).trans_eq hsum
lemma leading_swap_gain {q p q₁:ℝ}
    (hq:(19:ℝ)/20 ≤ q) (hp:9/10 ≤ p) (hp₁:p ≤ 1)
    (h:q ≤ p^2*q₁ + (1-p)):q + (1-p)/2 ≤ q₁:= by
  have hp0:0 ≤ p:= by linarith
  have hpSq:p^2 ≤ 1:= by nlinarith
  have hδ:0 ≤ 1-p:= sub_nonneg.mpr hp₁
  have hmul:(1/2:ℝ) ≤ (1+p)*q-1:= by
    have H:= mul_le_mul (show (19:ℝ)/10 ≤ 1+p by linarith) hq (by norm_num) (by linarith)
    nlinarith
  have hprod:= mul_le_mul_of_nonneg_left hmul hδ
  have ha:(1-p)/2 ≤ p^2*(q₁-q):= by nlinarith
  have hdiff:0 ≤ q₁-q:= by
    by_contra! hh
    have H:= mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hh.le
    have H':0 < p^2:= sq_pos_of_pos (by linarith)
    have H'':= mul_neg_of_pos_of_neg H' hh
    linarith
  have hb:= mul_le_mul_of_nonneg_right hpSq hdiff
  nlinarith
end Green17
end
section
namespace Green17
lemma schmidt_select_for_near_unit_swap {I J S K:Type*} [Fintype I] [Fintype J]
    [Fintype S] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] [Subsingleton I]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (lam:K → ℝ)
    (hw:∀i x,0 ≤ w i x)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb:∀i j,wInner (fun y:J → S => ∏ k,w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hf:∀z,f z =
      ∑ k,(lam k:ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (hn:∑ k,lam k ^ 2 = 1) (hnear:(19:ℝ)/20 ≤ swapE w f f):
∃j,1 - 2*(1 - swapE w f f) ≤ lam j ^ 2 ∧ lam j ^ 2 ≤ 1 ∧
      swapE w f f + (1-lam j^2)/2 ≤
        swapE (fun k => w (Sum.inr k)) (b j) (b j):= by
  let P (j:K):= lam j ^ 2
  let E (j k:K):= swapE (fun i => w (Sum.inr i)) (b j) (b k)
  let q:= swapE w f f
  have hdec:q = ∑ j,∑ k,P j * P k * E j k:= swapE_schmidt w f a b lam ha hf
  have hnorm (j:K):(∑ y:J → S,(∏ k,w (Sum.inr k) (y k)) * ‖b j y‖ ^ 2) = 1:= by
    have h:= hb j j
    simp only [ite_true,wInner_self] at h
    exact_mod_cast h
  have hE (j k:K):E j k ≤ 1:= by
    unfold E
    refine (swapE_le_norm_products _ _ _ (fun i x => hw (Sum.inr i) x)).trans_eq ?_
    rw [hnorm,hnorm,mul_one]
  have ho (j k:K) (hjk:j ≠ k):E j k ≤ 1/2:= by
    apply swapE_orthogonal_le_half _ _ _ (fun i x => hw (Sum.inr i) x) (hnorm j) (hnorm k)
    simpa [hjk] using hb j k
  have:Nonempty K:= by
    rcases isEmpty_or_nonempty K with h | h
    · let _:= h
      simp at hn
    · exact h
  obtain ⟨j,hj⟩:= normalized_swap_spectral_leading_weight P E (1-q)
    (fun k => sq_nonneg (lam k)) hn (fun j => hE j j) ho (by rw [← hdec]; ring_nf; rfl)
  have hP:P j ≤ 1:= by
    rw [← hn]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (lam k)) (Finset.mem_univ j)
  have hHi:(9:ℝ)/10 ≤ P j:= by
    change (19:ℝ)/20 ≤ q at hnear
    linarith
  have hGain:= spectral_mixture_single_le P E j (fun k => sq_nonneg (lam k)) hn hE ho
  rw [← hdec] at hGain
  exact ⟨j,hj,hP,leading_swap_gain hnear hHi hP hGain⟩
end Green17
end
section
open scoped BigOperators Matrix ComplexConjugate
namespace Green17
open Classical
private theorem weighted_schmidt_inner_unscale {A:Type*} [Fintype A]
    (w:A → ℝ) (hw:∀a,0 < w a) (f g:A → ℂ):
    wInner w (fun a => f a / (Real.sqrt (w a):ℂ))
      (fun a => g a / (Real.sqrt (w a):ℂ)) = ∑ a,f a * star (g a):= by
  unfold wInner
  apply Finset.sum_congr rfl
  intro a _
  have hn:(Real.sqrt (w a):ℂ) ≠ 0:= by
    exact_mod_cast (Real.sqrt_pos.2 (hw a)).ne'
  have hs:((Real.sqrt (w a):ℂ)) ^ 2 = (w a:ℂ):= by
    exact_mod_cast (Real.sq_sqrt (hw a).le)
  rw [star_div₀,Complex.star_def,Complex.conj_ofReal,← hs]
  field_simp
private theorem wInner_rect {A B:Type*} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (f₁ g₁:A → ℂ) (f₂ g₂:B → ℂ):
    wInner (fun p:A × B => u p.1 * v p.2)
      (fun p => f₁ p.1 * f₂ p.2) (fun p => g₁ p.1 * g₂ p.2) =
      wInner u f₁ g₁ * wInner v f₂ g₂:= by
  unfold wInner
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul,star_mul]
  ring
private theorem weighted_schmidt_energy {A B J:Type*}
    [Fintype A] [Fintype B] [Fintype J] [DecidableEq J]
    (u:A → ℝ) (v:B → ℝ)
    (L:J → A → ℂ) (R:J → B → ℂ) (c:J → ℝ)
    (hL:∀i j,wInner u (L i) (L j) = if i = j then 1 else 0)
    (hR:∀i j,wInner v (R i) (R j) = if i = j then 1 else 0):
    (∑ a,∑ b,u a * v b * ‖∑ j,(c j:ℂ) * (L j a * R j b)‖ ^ 2) =
      ∑ j,(c j)^2:= by
  rw [← Fintype.sum_prod_type (fun x:A × B =>
    u x.1 * v x.2 * ‖∑ j,(c j:ℂ) * (L j x.1 * R j x.2)‖ ^ 2)]
  rw [weighted_orthonormal_sum_norm_sq
    (fun x:A × B => u x.1 * v x.2) (fun j x => L j x.1 * R j x.2)]
  · simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · intro j k
    rw [wInner_rect,hL,hR]
    split <;> simp_all
lemma weightedSchmidt {A B:Type*} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (hu:∀a,0 < u a) (hv:∀b,0 < v b)
    (F:A → B → ℂ):
∃(eig:A → ℝ)
      (c:{j // 0 < eig j} → ℝ) (L:{j // 0 < eig j} → A → ℂ)
      (R:{j // 0 < eig j} → B → ℂ),
      (∀j,0 < c j) ∧
      (∀i j,wInner u (L i) (L j) = if i = j then 1 else 0) ∧
      (∀i j,wInner v (R i) (R j) = if i = j then 1 else 0) ∧
      (∀a b,F a b = ∑ j,(c j:ℂ) * (L j a * R j b)) ∧
      (∑ j,(c j)^2) = ∑ a,∑ b,u a * v b * ‖F a b‖ ^ 2:= by
  classical
  let M:Matrix A B ℂ:= fun a b => (Real.sqrt (u a):ℂ) * (Real.sqrt (v b):ℂ) * F a b
  let G:= M * Mᴴ
  let hG:G.IsHermitian:= Matrix.isHermitian_mul_conjTranspose_self M
  let P:Matrix A A ℂ:= hG.eigenvectorUnitary
  let T:Matrix A B ℂ:= Pᴴ * M
  let eig:A → ℝ:= hG.eigenvalues
  have hcol:Pᴴ * P = 1:= Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hrow:P * Pᴴ = 1:= Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hdiag:Pᴴ * G * P = Matrix.diagonal (fun i => (eig i:ℂ)):= by
    have he:= hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose] at he
    exact he
  have hT:T * Tᴴ = Matrix.diagonal (fun i => (eig i:ℂ)):= by
    simpa only [T,G,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      using hdiag
  have hTD (i j:A):(∑ b,T i b * star (T j b)) = if i = j then (eig i:ℂ) else 0:= by
    have he:= congrArg (fun N:Matrix A A ℂ => N i j) hT
    rw [Matrix.diagonal_apply] at he
    exact he
  have hnonpos (i:A) (hi:¬ 0 < eig i) (b:B):T i b = 0:= by
    have hs:= congrArg Complex.re (hTD i i)
    simp only [ite_true,Complex.re_sum,Complex.ofReal_re] at hs
    have re (b:B):(T i b * star (T i b)).re = ‖T i b‖ ^ 2:= by
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    simp_rw [re] at hs
    have hb:‖T i b‖ ^ 2 ≤ ∑ b,‖T i b‖ ^ 2:=
      Finset.single_le_sum (f:= fun b => ‖T i b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have hz:‖T i b‖ = 0:= by nlinarith [le_of_not_gt hi,norm_nonneg (T i b)]
    exact norm_eq_zero.mp hz
  have hPM:P * T = M:= by
    dsimp only [T]
    rw [← Matrix.mul_assoc,hrow,Matrix.one_mul]
  let J:= {j // 0 < eig j}
  let c (j:J):= Real.sqrt (eig j)
  let L (j:J) (a:A):= P a j / (Real.sqrt (u a):ℂ)
  let R (j:J) (b:B):= (T j b / (c j:ℂ)) / (Real.sqrt (v b):ℂ)
  have hc (i:J):0 < c i:= Real.sqrt_pos.2 i.property
  have hcne (i:J):(c i:ℂ) ≠ 0:= by exact_mod_cast (hc i).ne'
  have hL (i j:J):wInner u (L i) (L j) = if i = j then 1 else 0:= by
    dsimp only [L]
    rw [weighted_schmidt_inner_unscale u hu]
    have he:= congrArg (fun N:Matrix A A ℂ => N (j:A) (i:A)) hcol
    change (∑ a,star (P a j) * P a i) = _ at he
    simp_rw [mul_comm (star (P _ j)) (P _ i)] at he
    rw [Matrix.one_apply] at he
    by_cases hij:i = j
    · subst j
      simpa using he
    · have hji:(j:A) ≠ (i:A):= fun h => hij (Subtype.ext h.symm)
      simpa [hij,hji] using he
  have hR (i j:J):wInner v (R i) (R j) = if i = j then 1 else 0:= by
    dsimp only [R]
    rw [weighted_schmidt_inner_unscale v hv]
    calc
      _ = (∑ b,T i b * star (T j b)) / ((c i:ℂ) * (c j:ℂ)):= by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b _
        rw [star_div₀,Complex.star_def,Complex.conj_ofReal,div_mul_div_comm]
      _ = _:= by
        rw [hTD]
        by_cases hij:i = j
        · subst j
          have hs:(c i:ℂ) * (c i:ℂ) = (eig i:ℂ):= by
            exact_mod_cast (Real.mul_self_sqrt (le_of_lt i.property))
          simp only [ite_true,hs,div_self (show (eig i:ℂ) ≠ 0 by exact_mod_cast i.property.ne')]
        · have hn:(i:A) ≠ (j:A):= fun h => hij (Subtype.ext h)
          simp [hn,hij]
  have hExpansion (a:A) (b:B):F a b = ∑ j,(c j:ℂ) * (L j a * R j b):= by
    have hs:(∑ j:J,P a j * T j b) = ∑ j:A,P a j * T j b:= by
      let S:= Finset.univ.filter (fun j:A => 0 < eig j)
      calc
        _ = ∑ j ∈ S,P a j * T j b:=
          (Finset.sum_subtype S (by simp [S]) (fun j => P a j * T j b)).symm
        _ = _:= by
          apply Finset.sum_subset (Finset.subset_univ S)
          intro j _ hj
          have hn:¬ 0 < eig j:= by simpa [S] using hj
          simp [hnonpos j hn b]
    have hm:= congrArg (fun N:Matrix A B ℂ => N a b) hPM
    change (∑ j:A,P a j * T j b) = _ at hm
    have hua:(Real.sqrt (u a):ℂ) ≠ 0:= by exact_mod_cast (Real.sqrt_pos.2 (hu a)).ne'
    have hvb:(Real.sqrt (v b):ℂ) ≠ 0:= by exact_mod_cast (Real.sqrt_pos.2 (hv b)).ne'
    calc
      _ = M a b / ((Real.sqrt (u a):ℂ) * (Real.sqrt (v b):ℂ)):= by
        change _ = ((Real.sqrt (u a):ℂ) * (Real.sqrt (v b):ℂ) * F a b) / _
        field_simp
      _ = (∑ j:J,P a j * T j b) / ((Real.sqrt (u a):ℂ) * (Real.sqrt (v b):ℂ)):= by
        rw [hs,hm]
      _ = _:= by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [L,R]
        field_simp [hcne j]
  refine ⟨eig,c,L,R,hc,hL,hR,hExpansion,?_⟩
  simpa only [← hExpansion] using (weighted_schmidt_energy u v L R c hL hR).symm
end Green17
end
section
namespace Green17
def wordEnergy {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ):ℝ:=
  ∑ x:I → S,(∏ i,w i (x i)) * ‖f x‖ ^ 2
lemma wordEnergy_split {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ):
    wordEnergy w f =
      ∑ x:I → S,∑ y:J → S,
        (∏ i,w (Sum.inl i) (x i)) * (∏ j,w (Sum.inr j) (y j)) *
          ‖f (Sum.elim x y)‖ ^ 2:= by
  unfold wordEnergy
  rw [← Fintype.sum_prod_type (fun p:(I → S) × (J → S) =>
      (∏ i,w (Sum.inl i) (p.1 i)) * (∏ j,w (Sum.inr j) (p.2 j)) * ‖f (Sum.elim p.1 p.2)‖ ^ 2)]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J S)
  intro z
  have hs:Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) = z:= by
    funext i
    cases i <;> rfl
  rw [Fintype.prod_sum_type]
  have hs':Sum.elim ((Equiv.sumArrowEquivProdArrow I J S z).1)
      ((Equiv.sumArrowEquivProdArrow I J S z).2) = z:= hs
  rw [hs']
  rfl
lemma near_swap_overlap_induction_step {ε c m:ℝ}
    (hε:ε ≤ 1/20) (hc:0 ≤ c) (hc₁:c^2 ≤ 1)
    (hc₂:1-2*ε ≤ c^2) (hm:1-2*ε+(1-c^2) ≤ m):
    1-2*ε ≤ c*m:= by
  let δ:= 1-c^2
  have hδ:0 ≤ δ:= by dsimp [δ]; linarith
  have hδ':δ ≤ 2*ε:= by dsimp [δ]; linarith
  have ha:0 ≤ 1-2*ε+δ:= by linarith
  have hc':c^2 ≤ c:= by
    have h₁:c ≤ 1:= le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using hc₁)
    nlinarith [mul_nonneg hc (sub_nonneg.mpr h₁)]
  change 1-2*ε+δ ≤ m at hm
  calc
    _ ≤ c^2*(1-2*ε+δ):= by
      have h:0 ≤ δ*(2*ε-δ):= mul_nonneg hδ (sub_nonneg.mpr hδ')
      have E:c^2 = 1-δ:= by dsimp [δ]; ring
      rw [E]
      nlinarith
    _ ≤ c*(1-2*ε+δ):= mul_le_mul_of_nonneg_right hc' ha
    _ ≤ _:= mul_le_mul_of_nonneg_left hm hc
end Green17
end
section
namespace Green17
lemma wInner_sum_left {A K:Type*} [Fintype A] [Fintype K]
    (w:A → ℝ) (F:K → A → ℂ) (c:K → ℂ) (g:A → ℂ):
    wInner w (fun a => ∑ k,c k * F k a) g =
      ∑ k,c k * wInner w (F k) g:= by
  unfold wInner
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring
lemma wInner_rect_prod {A B:Type*} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (f g:A → ℂ) (h k:B → ℂ):
    wInner (fun p:A × B => u p.1 * v p.2)
      (fun p => f p.1 * h p.2) (fun p => g p.1 * k p.2) =
      wInner u f g * wInner v h k:= by
  unfold wInner
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul,star_mul]
  ring
lemma wordInner_sum_blocks {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J]
    (w:I ⊕ J → S → ℝ) (f g:(I ⊕ J → S) → ℂ):
    wInner (fun z:I ⊕ J → S => ∏ i,w i (z i)) f g =
      wInner
        (fun p:(I → S) × (J → S) => (∏ i,w (Sum.inl i) (p.1 i)) * (∏ j,w (Sum.inr j) (p.2 j)))
        (fun p => f (Sum.elim p.1 p.2)) (fun p => g (Sum.elim p.1 p.2)):= by
  unfold wInner
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J S)
  intro z
  have hs:Sum.elim ((Equiv.sumArrowEquivProdArrow I J S z).1)
      ((Equiv.sumArrowEquivProdArrow I J S z).2) = z:= by
    funext i
    cases i <;> rfl
  dsimp only
  rw [Fintype.prod_sum_type,hs]
  rfl
lemma weighted_schmidt_component_inner {A B K:Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (F:A → B → ℂ)
    (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hf:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y))
    (j:K) (P:B → ℂ):
    wInner (fun p:A × B => u p.1 * v p.2) (fun p => F p.1 p.2)
      (fun p => a j p.1 * P p.2) = (c j:ℂ) * wInner v (b j) P:= by
  simp_rw [hf]
  rw [wInner_sum_left]
  simp_rw [wInner_rect_prod,ha]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma high_swap_leading_overlap {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ) (hw:∀i x,0 < w i x)
    (hn:wordEnergy w f = 1) (hnear:(19:ℝ)/20 ≤ swapE w f f):
∃(c:ℝ) (a:(I → S) → ℂ) (b:(J → S) → ℂ),
      0 < c ∧ wordEnergy (fun i => w (Sum.inl i)) a = 1 ∧
      wordEnergy (fun j => w (Sum.inr j)) b = 1 ∧
      1 - 2*(1-swapE w f f) ≤ c^2 ∧ c^2 ≤ 1 ∧
      swapE w f f + (1-c^2)/2 ≤
        swapE (fun j => w (Sum.inr j)) b b ∧
∀P:(J → S) → ℂ,
        wInner (fun z:I ⊕ J → S => ∏ i,w i (z i)) f
          (fun z => a (fun i => z (Sum.inl i)) * P (fun j => z (Sum.inr j))) =
        (c:ℂ) * wInner (fun y:J → S => ∏ j,w (Sum.inr j) (y j)) b P:= by
  classical
  let u (x:I → S):= ∏ i,w (Sum.inl i) (x i)
  let v (y:J → S):= ∏ j,w (Sum.inr j) (y j)
  let F (x:I → S) (y:J → S):= f (Sum.elim x y)
  obtain ⟨eig,c,a,b,hc,ha,hb,hF,hcsq⟩:=
    weightedSchmidt u v (fun x => Finset.prod_pos fun i _ => hw _ _)
      (fun y => Finset.prod_pos fun j _ => hw _ _) F
  have hf (z:I ⊕ J → S):f z =
      ∑ k,(c k:ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)):= by
    have hz:Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) = z:= by
      funext i
      cases i <;> rfl
    have H:= hF (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j))
    simpa only [F,hz,mul_assoc] using H
  have hr:∑ k,c k ^ 2 = 1:= by
    rw [wordEnergy_split] at hn
    exact hcsq.trans hn
  have hA (i j:{k:(I → S) // 0 < eig k}):
      wInner u (a i) (a j) = if i = j then 1 else 0:= by
    by_cases he:i = j <;> simpa [he] using ha i j
  have hB (i j:{k:(I → S) // 0 < eig k}):
      wInner v (b i) (b j) = if i = j then 1 else 0:= by
    by_cases he:i = j <;> simpa [he] using hb i j
  obtain ⟨j,hj,hj',hg⟩:= schmidt_select_for_near_unit_swap w f a b c
    (fun i x => (hw i x).le) hA hB hf hr hnear
  have hu:wordEnergy (fun i => w (Sum.inl i)) (a j) = 1:= by
    have H:= hA j j
    simp only [ite_true,wInner_self] at H
    exact_mod_cast H
  have hv:wordEnergy (fun k => w (Sum.inr k)) (b j) = 1:= by
    have H:= hB j j
    simp only [ite_true,wInner_self] at H
    exact_mod_cast H
  refine ⟨c j,a j,b j,hc j,hu,hv,hj,hj',hg,?_⟩
  intro P
  rw [wordInner_sum_blocks]
  exact weighted_schmidt_component_inner u v F a b c hA hF j P
end Green17
end
section
namespace Green17
def wordReindex {I J S:Type*} (e:I ≃ J):(I → S) ≃ (J → S) where
  toFun x j:= x (e.symm j)
  invFun y i:= y (e i)
  left_inv x:= funext fun i => congrArg x (e.symm_apply_apply i)
  right_inv y:= funext fun j => congrArg y (e.apply_symm_apply j)
@[simp] theorem wordReindex_apply {I J S:Type*} (e:I ≃ J) (x:I → S) (j:J):
    wordReindex e x j = x (e.symm j):= rfl
@[simp] theorem wordReindex_symm_apply {I J S:Type*} (e:I ≃ J) (y:J → S) (i:I):
    (wordReindex e).symm y i = y (e i):= rfl
lemma wordReindex_prod {I J S M:Type*} [Fintype I] [Fintype J] [CommMonoid M]
    (e:I ≃ J) (w:I → S → M) (x:I → S):
    (∏ j,w (e.symm j) (wordReindex e x j)) = ∏ i,w i (x i):= by
  symm
  apply Fintype.prod_equiv e
  intro i
  simp
lemma exchange_wordReindex {I J S:Type*} [DecidableEq I] [DecidableEq J]
    (e:I ≃ J) (m:Finset I) (x y:I → S):
    exchange (e.finsetCongr m) (wordReindex e x) (wordReindex e y) =
      wordReindex e (exchange m x y):= by
  funext j
  have hm:j ∈ e.finsetCongr m ↔ e.symm j ∈ m:= by
    rw [Equiv.finsetCongr_apply,Finset.mem_map]
    constructor
    · rintro ⟨i,hi,he⟩
      simpa [← he] using hi
    · intro hj
      exact ⟨e.symm j,hj,e.apply_symm_apply j⟩
  simp only [exchange,wordReindex_apply,hm]
lemma wInner_wordReindex {I J S:Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (w:I → S → ℝ) (f g:(I → S) → ℂ):
    wInner (fun y:J → S => ∏ j,w (e.symm j) (y j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
    wInner (fun x:I → S => ∏ i,w i (x i)) f g:= by
  symm
  unfold wInner
  apply Fintype.sum_equiv (wordReindex e)
  intro x
  simp only [Equiv.symm_apply_apply,wordReindex_prod]
lemma wordEnergy_reindex {I J S:Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (w:I → S → ℝ) (f:(I → S) → ℂ):
    wordEnergy (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) =
      wordEnergy w f:= by
  symm
  unfold wordEnergy
  apply Fintype.sum_equiv (wordReindex e)
  intro x
  simp only [Equiv.symm_apply_apply,wordReindex_prod]
lemma maskEnergy_reindex {I J S:Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ):
    maskEnergy (e.finsetCongr m) (fun j => w (e.symm j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
        maskEnergy m w f g:= by
  apply Complex.ofReal_injective
  rw [← fixedMask_repeated_eq_energy,← fixedMask_repeated_eq_energy]
  symm
  apply Fintype.sum_equiv (Equiv.prodCongr (wordReindex e) (wordReindex e))
  intro p
  simp only [Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.symm_apply_apply,wordReindex_prod,exchange_wordReindex]
lemma swapE_reindex {I J S:Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (w:I → S → ℝ) (f g:(I → S) → ℂ):
    swapE (fun j => w (e.symm j))
      (fun y => f ((wordReindex e).symm y)) (fun y => g ((wordReindex e).symm y)) =
        swapE w f g:= by
  unfold swapE
  rw [← Fintype.card_congr e.finsetCongr]
  congr 1
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro m
  exact (maskEnergy_reindex e m w f g).symm
def finOneSumSucc (n:ℕ):Fin 1 ⊕ Fin n ≃ Fin (n + 1):=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
@[simp] theorem finOneSumSucc_inl (n:ℕ) (i:Fin 1):
    finOneSumSucc n (Sum.inl i) = 0:= by
  apply Fin.ext
  simp [finOneSumSucc,finSumFinEquiv_apply_left,finCongr_apply]
@[simp] theorem finOneSumSucc_inr (n:ℕ) (i:Fin n):
    finOneSumSucc n (Sum.inr i) = i.succ:= by
  apply Fin.ext
  simp [finOneSumSucc,finSumFinEquiv_apply_right,finCongr_apply]
end Green17
end
section
namespace Green17
def prodTest {I S:Type*} [Fintype I]
    (p:I → S → ℂ) (z:I → S):ℂ:=
  ∏ i,p i (z i)
def unitCoordinateFactors {I S:Type*} [Fintype S]
    (w:I → S → ℝ) (p:I → S → ℂ):Prop:=
∀i,∑ s,w i s * ‖p i s‖ ^ 2 = 1
def hasProductOverlap {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (r:ℝ):Prop:=
∃p:I → S → ℂ,unitCoordinateFactors w p ∧
    r ≤ ‖wInner (fun z:I → S => ∏ i,w i (z i)) f (prodTest p)‖
lemma hasProductOverlap_mono {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) {a b:ℝ} (hab:a ≤ b):
    hasProductOverlap w f b → hasProductOverlap w f a:= by
  rintro ⟨p,hp,hb⟩
  exact ⟨p,hp,hab.trans hb⟩
lemma prodTest_sum {I J S:Type*} [Fintype I] [Fintype J]
    (p:I → S → ℂ) (q:J → S → ℂ) (z:I ⊕ J → S):
    prodTest (Sum.elim p q) z =
      prodTest p (fun i => z (Sum.inl i)) * prodTest q (fun j => z (Sum.inr j)):= by
  unfold prodTest
  rw [Fintype.prod_sum_type]
  rfl
lemma singleton_word_factors {I S:Type*} [Fintype I] [DecidableEq I] [Unique I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hn:wordEnergy w f = 1):
∃p:I → S → ℂ,unitCoordinateFactors w p ∧ prodTest p = f:= by
  let p:I → S → ℂ:= fun _ s => f (fun _ => s)
  have he (z:I → S):(fun _:I => z default) = z:= by
    funext i
    rw [Unique.eq_default i]
  have hsum:wordEnergy w f = ∑ s,w default s * ‖f (fun _ => s)‖ ^ 2:= by
    unfold wordEnergy
    apply Fintype.sum_equiv (Equiv.funUnique I S)
    intro z
    rw [Fintype.prod_unique]
    change w default (z default) * ‖f z‖ ^ 2 = w default (z default) * ‖f (fun _ => z default)‖ ^ 2
    rw [he]
  refine ⟨p,?_,?_⟩
  · intro i
    rw [Unique.eq_default i]
    exact hsum.symm.trans hn
  · funext z
    unfold prodTest
    rw [Fintype.prod_unique]
    exact congrArg f (he z)
lemma high_swap_product_overlap_sum {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Unique I]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ) (hw:∀i x,0 < w i x)
    (hn:wordEnergy w f = 1) (hnear:(19:ℝ)/20 ≤ swapE w f f)
    (ih:∀b:(J → S) → ℂ,wordEnergy (fun j => w (Sum.inr j)) b = 1 →
      (19:ℝ)/20 ≤ swapE (fun j => w (Sum.inr j)) b b →
      hasProductOverlap (fun j => w (Sum.inr j)) b
        (1-2*(1-swapE (fun j => w (Sum.inr j)) b b))):
    hasProductOverlap w f (1-2*(1-swapE w f f)):= by
  obtain ⟨c,a,b,hc,ha,hb,hc₂,hc₁,hgain,hoverlap⟩:= high_swap_leading_overlap w f hw hn hnear
  have hbnear:(19:ℝ)/20 ≤ swapE (fun j => w (Sum.inr j)) b b:= by linarith
  obtain ⟨q,hq,hQ⟩:= ih b hb hbnear
  obtain ⟨p,hp,hP⟩:= singleton_word_factors (fun i => w (Sum.inl i)) a ha
  refine ⟨Sum.elim p q,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hp i
    | inr i => exact hq i
  · have H:prodTest (Sum.elim p q) = fun z =>
        a (fun i => z (Sum.inl i)) * prodTest q (fun j => z (Sum.inr j)):= by
      funext z
      rw [prodTest_sum,hP]
    rw [H,hoverlap,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.le]
    apply near_swap_overlap_induction_step (show 1-swapE w f f ≤ 1/20 by linarith)
      hc.le hc₁ hc₂
    linarith
lemma hasProductOverlap_reindex {I J S:Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (w:I → S → ℝ) (f:(I → S) → ℂ) (r:ℝ)
    (h:hasProductOverlap w f r):
    hasProductOverlap (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) r:= by
  obtain ⟨p,hp,hr⟩:= h
  refine ⟨fun j => p (e.symm j),fun j => hp (e.symm j),?_⟩
  have hP:prodTest (fun j => p (e.symm j)) =
      fun y => prodTest p ((wordReindex e).symm y):= by
    funext y
    have H:= wordReindex_prod e p ((wordReindex e).symm y)
    simpa only [prodTest,Equiv.apply_symm_apply] using H
  rw [hP,wInner_wordReindex]
  exact hr
lemma nearMaximalSwap_inverse_unit {S:Type*} [Fintype S] (n:ℕ)
    (w:Fin n → S → ℝ) (f:(Fin n → S) → ℂ) (hw:∀i x,0 < w i x)
    (hn:wordEnergy w f = 1) (hnear:(19:ℝ)/20 ≤ swapE w f f):
    hasProductOverlap w f (1-2*(1-swapE w f f)):= by
  induction n with
  | zero =>
      let _:Unique (Fin 0 → S):= ⟨⟨fun i => Fin.elim0 i⟩,fun x => funext fun i => Fin.elim0 i⟩
      let x₀:Fin 0 → S:= default
      have H:‖f x₀‖ ^ 2 = 1:= by
        simpa only [wordEnergy,Fintype.sum_unique,Fintype.prod_empty,one_mul] using hn
      have H':‖f x₀‖ = 1:= by
        nlinarith [norm_nonneg (f x₀)]
      have hE:swapE w f f ≤ 1:= by
        have hh:= swapE_le_norm_products w f f (fun i a => (hw i a).le)
        change swapE w f f ≤ wordEnergy w f * wordEnergy w f at hh
        simpa only [hn,mul_one] using hh
      refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
      simp only [wInner,Fintype.sum_unique,Fintype.prod_empty,
        prodTest,Complex.ofReal_one,star_one,mul_one,one_mul]
      change 1-2*(1-swapE w f f) ≤ ‖f x₀‖
      rw [H']
      linarith
  | succ n ih =>
      let e:= finOneSumSucc n
      let v (i:Fin 1 ⊕ Fin n):= w (e i)
      let F (x:Fin 1 ⊕ Fin n → S):= f (wordReindex e x)
      have hRI (x:(Fin 1 ⊕ Fin n) → S):(wordReindex e.symm).symm x = wordReindex e x:= by
        funext i
        rfl
      have hL:wordEnergy v F = wordEnergy w f:= by
        simpa only [v,F,hRI,Equiv.symm_symm] using (wordEnergy_reindex e.symm w f)
      have hE:swapE v F F = swapE w f f:= by
        simpa only [v,F,hRI,Equiv.symm_symm] using (swapE_reindex e.symm w f f)
      have H:= high_swap_product_overlap_sum v F (fun i x => hw (e i) x)
        (hL.trans hn) (hE.symm ▸ hnear)
        (fun b hb hnear' => ih (fun j => v (Sum.inr j)) b
          (fun j x => hw (e (Sum.inr j)) x) hb hnear')
      rw [hE] at H
      have HH:= hasProductOverlap_reindex e v F _ H
      have hback (x:Fin (n+1) → S):F ((wordReindex e).symm x) = f x:= by
        simp only [F,Equiv.apply_symm_apply]
      simpa only [v,hback,Equiv.apply_symm_apply] using HH
end Green17
end
section
namespace Green17
lemma wordEnergy_scale {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (c:ℝ):
    wordEnergy w (fun x => (c:ℂ) * f x) = c^2 * wordEnergy w f:= by
  unfold wordEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring
lemma swapE_scale {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (c:ℝ):
    swapE w (fun x => (c:ℂ) * f x) (fun x => (c:ℂ) * f x) =
      c^4 * swapE w f f:= by
  rw [swapE_eq_gram_sq,swapE_eq_gram_sq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hs:
      swapAverage (fun q => ((c:ℂ) * f q.1) * ((c:ℂ) * f q.2)) p =
        (c:ℂ)^2 * swapAverage (fun q => f q.1 * f q.2) p:= by
    have hp (q:(I → S) × (I → S)):((c:ℂ) * f q.1) * ((c:ℂ) * f q.2) =
        (c:ℂ)^2 * (f q.1 * f q.2):= by ring
    unfold swapAverage
    simp_rw [hp]
    rw [← Finset.mul_sum]
    ring
  rw [hs]
  simp only [norm_mul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,← pow_mul]
  rw [show |c| ^ (2*2) = c^4 by calc
    _ = (|c| ^ 2)^2:= by rw [pow_mul]
    _ = _:= by rw [sq_abs,← pow_mul]]
  ring
lemma wInner_scale_left {A:Type*} [Fintype A]
    (w:A → ℝ) (f g:A → ℂ) (c:ℂ):
    wInner w (fun x => c*f x) g = c*wInner w f g:= by
  unfold wInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring
lemma near_swap_scaleback {e q:ℝ} (he:0 < e) (he₁:e ≤ 1)
    (hq:(19:ℝ)/20 ≤ q):
    1-2*(1-q) ≤ √e * (1-2*(1-q/e^2)):= by
  have hsq:= Real.sq_sqrt he.le
  have hs:e ≤ √e:= by
    have hx:√e ≤ 1:= (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using he₁⟩)
    nlinarith [mul_nonneg (Real.sqrt_nonneg e) (sub_nonneg.mpr hx)]
  have hq0:0 ≤ q:= by linarith
  have hE:e^2 ≤ 1:= by nlinarith
  have hq':q ≤ q/e^2:= by
    have hp:0 < e^2:= sq_pos_of_pos he
    apply (le_div_iff₀ hp).2
    simpa using mul_le_mul_of_nonneg_left hE hq0
  have hcut:0 ≤ 1-2*(1-q/e^2):= by linarith
  have hmul:q ≤ q/e:= by
    apply (le_div_iff₀ he).2
    simpa using mul_le_mul_of_nonneg_left he₁ hq0
  calc
    _ ≤ 2*(q/e)-e:= by linarith
    _ = e*(1-2*(1-q/e^2)):= by field_simp [he.ne']; ring
    _ ≤ _:= mul_le_mul_of_nonneg_right hs hcut
set_option maxHeartbeats 600000 in
lemma nearMaximalSwap_inverse {S:Type*} [Fintype S] (n:ℕ)
    (w:Fin n → S → ℝ) (f:(Fin n → S) → ℂ) (hw:∀i x,0 < w i x)
    (hn:wordEnergy w f ≤ 1) (hnear:(19:ℝ)/20 ≤ swapE w f f):
    hasProductOverlap w f (1-2*(1-swapE w f f)):= by
  let e:= wordEnergy w f
  let q:= swapE w f f
  have hE:q ≤ e^2:= by
    simpa only [pow_two,e,q,wordEnergy] using
      swapE_le_norm_products w f f (fun i a => (hw i a).le)
  have he₀:0 ≤ e:= Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => (hw i _).le) (sq_nonneg _)
  have he:0 < e:= by
    rcases he₀.eq_or_lt with hzero | hpos
    · have h:= hE
      rw [← hzero] at h
      change (19:ℝ)/20 ≤ q at hnear
      linarith
    · exact hpos
  let c:= √e
  let F (x:Fin n → S):= ((c⁻¹:ℝ):ℂ) * f x
  have hc:0 < c:= Real.sqrt_pos.mpr he
  have hcq:c^2 = e:= Real.sq_sqrt he.le
  have hF:F = fun x => ((c⁻¹:ℝ):ℂ) * f x:= by funext x; simp [F]
  have hunit:wordEnergy w F = 1:= by
    rw [hF,wordEnergy_scale,inv_pow,hcq]
    change e⁻¹ * e = 1
    exact inv_mul_cancel₀ he.ne'
  have hswap:swapE w F F = q/e^2:= by
    rw [hF,swapE_scale,inv_pow]
    have h:c^4 = e^2:= by rw [show 4 = 2*2 by decide,pow_mul,hcq]
    rw [h]
    change (e^2)⁻¹*q = q/e^2
    ring
  have hnear':(19:ℝ)/20 ≤ swapE w F F:= by
    rw [hswap]
    apply (le_div_iff₀ (sq_pos_of_pos he)).2
    calc
      _ ≤ (19:ℝ)/20 * 1:= mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
      _ ≤ q:= by simpa [q] using hnear
  obtain ⟨p,hp,hp'⟩:= nearMaximalSwap_inverse_unit n w F hw hunit hnear'
  refine ⟨p,hp,?_⟩
  have hrec:f = fun x => (c:ℂ) * F x:= by
    funext x
    rw [hF]
    push_cast
    have hc':(c:ℂ) ≠ 0:= by exact_mod_cast hc.ne'
    field_simp
  have hinner:wInner (fun z:Fin n → S => ∏ i,w i (z i)) f (prodTest p) =
      (c:ℂ) * wInner (fun z:Fin n → S => ∏ i,w i (z i)) F (prodTest p):=
    (congrArg (fun G => wInner (fun z:Fin n → S => ∏ i,w i (z i)) G (prodTest p)) hrec).trans
      (wInner_scale_left _ F _ c)
  rw [hinner,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.le]
  rw [hswap] at hp'
  exact (near_swap_scaleback he hn hnear).trans (mul_le_mul_of_nonneg_left hp' hc.le)
end Green17
end
section
namespace Green17
lemma wordEnergy_nonneg {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a):
    0 ≤ wordEnergy w f:=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (sq_nonneg _)
lemma wordProductMass_total {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (h:∀i,∑ a,w i a = 1):
    (∑ x:I → S,∏ i,w i (x i)) = 1:= by
  rw [← Fintype.prod_sum (fun i a => w i a)]
  simp [h]
lemma wordEnergy_bound {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1)
    (B:ℝ) (hB:∀x,‖f x‖ ≤ B):
    wordEnergy w f ≤ B^2:= by
  unfold wordEnergy
  calc
    _ ≤ ∑ x:I → S,(∏ i,w i (x i)) * B^2:=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (Finset.prod_nonneg fun i _ => hw i _)
    _ = _:= by rw [← Finset.sum_mul,wordProductMass_total w h1,one_mul]
lemma sqrt_swapE_le_L2 {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a):
    √(swapE w f f) ≤ wordEnergy w f:= by
  apply Real.sqrt_le_iff.mpr
  refine ⟨wordEnergy_nonneg w f hw,?_⟩
  rw [pow_two]
  exact swapE_le_norm_products w f f hw
lemma wordEnergy_restriction_mean {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ):
    (∑ x:I → S,(∏ i,w (Sum.inl i) (x i)) *
      wordEnergy (fun j => w (Sum.inr j)) (restrictSumLeft f x)) = wordEnergy w f:= by
  rw [wordEnergy_split]
  simp only [wordEnergy,restrictSumLeft,Finset.mul_sum,mul_assoc]
lemma wordEnergy_productTest {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (p:I → S → ℂ) (hp:unitCoordinateFactors w p):
    wordEnergy w (prodTest p) = 1:= by
  unfold wordEnergy
  simp only [prodTest,norm_prod,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact wordProductMass_total (fun i a => w i a * ‖p i a‖^2) hp
end Green17
end
section
namespace Green17
lemma wInner_rect_right {A B:Type*} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (f:A → B → ℂ) (p:A → ℂ) (q:B → ℂ):
    wInner (fun x:A × B => u x.1 * v x.2)
      (fun x => f x.1 x.2) (fun x => p x.1 * q x.2) =
    wInner u (fun a => wInner v (f a) q) p:= by
  unfold wInner
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul,star_mul]
  ring
lemma wInner_norm_sq_le_weightedSq {A:Type*} [Fintype A]
    (u:A → ℝ) (f p:A → ℂ) (hu:∀a,0 ≤ u a):
    ‖wInner u f p‖^2 ≤
      (∑ a,u a * ‖f a‖^2) * (∑ a,u a * ‖p a‖^2):= by
  have htri:‖wInner u f p‖ ≤ ∑ a,u a * (‖f a‖ * ‖p a‖):= by
    unfold wInner
    refine (norm_sum_le _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu a)]
  have hcs:= sum_sq_le_sum_mul_sum_of_pointwise Finset.univ u
    (fun a => ‖f a‖ * ‖p a‖) (fun a => ‖f a‖^2) (fun a => ‖p a‖^2)
    (fun a _ => hu a) (fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun a _ => sq_nonneg _) (fun a _ => sq_nonneg _)
    (fun a _ => by rw [mul_pow])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
lemma wordProduct_overlap_sq_le_freeze_left {I J S:Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (p:I → S → ℂ) (q:J → S → ℂ)
    (hw:∀i a,0 ≤ w i a)
    (hp:unitCoordinateFactors (fun i => w (Sum.inl i)) p):
    ‖wInner (fun x:I ⊕ J → S => ∏ i,w i (x i))
      f (prodTest (Sum.elim p q))‖^2 ≤
    ∑ x:I → S,(∏ i,w (Sum.inl i) (x i)) *
      ‖wInner (fun y:J → S => ∏ j,w (Sum.inr j) (y j))
        (restrictSumLeft f x) (prodTest q)‖^2:= by
  rw [wordInner_sum_blocks]
  simp only [prodTest_sum,Sum.elim_inl,Sum.elim_inr]
  rw [wInner_rect_right
    (fun x:I → S => ∏ i,w (Sum.inl i) (x i))
    (fun y:J → S => ∏ j,w (Sum.inr j) (y j))
    (fun x y => f (Sum.elim x y)) (prodTest p) (prodTest q)]
  have hs:= wInner_norm_sq_le_weightedSq
    (fun x:I → S => ∏ i,w (Sum.inl i) (x i))
    (fun x => wInner (fun y:J → S => ∏ j,w (Sum.inr j) (y j))
      (restrictSumLeft f x) (prodTest q)) (prodTest p)
    (fun x => Finset.prod_nonneg fun i _ => hw _ _)
  have hE:= wordEnergy_productTest (fun i:I => w (Sum.inl i)) p hp
  unfold wordEnergy at hE
  rw [hE,mul_one] at hs
  exact hs
def productOverlapSq {I S:Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w:I → S → ℝ) (f:(I → S) → ℂ):ℝ:=
  sSup {r |∃p:I → S → ℂ,unitCoordinateFactors w p ∧
    r = ‖wInner (fun x:I → S => ∏ i,w i (x i))
      f (prodTest p)‖^2}
lemma productOverlapSq_test_bdd {I S:Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a):
    BddAbove {r |∃p:I → S → ℂ,unitCoordinateFactors w p ∧
      r = ‖wInner (fun x:I → S => ∏ i,w i (x i))
        f (prodTest p)‖^2}:= by
  refine ⟨wordEnergy w f,?_⟩
  rintro r ⟨p,hp,rfl⟩
  have h:= wInner_norm_sq_le_weightedSq (fun x:I → S => ∏ i,w i (x i))
    f (prodTest p) (fun x => Finset.prod_nonneg fun i _ => hw _ _)
  change _ ≤ wordEnergy w f * wordEnergy w (prodTest p) at h
  rw [wordEnergy_productTest w p hp,mul_one] at h
  exact h
lemma productOverlapSq_test_le {I S:Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (p:I → S → ℂ) (hp:unitCoordinateFactors w p):
    ‖wInner (fun x:I → S => ∏ i,w i (x i)) f (prodTest p)‖^2
      ≤ productOverlapSq w f:=
  le_csSup (productOverlapSq_test_bdd w f hw) ⟨p,hp,rfl⟩
lemma productOverlapSq_factor_one {I S:Type*} [Fintype S]
    (w:I → S → ℝ) (h1:∀i,∑ a,w i a = 1):
    unitCoordinateFactors w (fun _ _ => 1):= by
  intro i
  simpa using h1 i
lemma productOverlapSq_nonneg {I S:Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1):
    0 ≤ productOverlapSq w f:=
  (sq_nonneg _).trans (productOverlapSq_test_le w f hw _ (productOverlapSq_factor_one w h1))
lemma productOverlapSq_le_freeze_left {I J S:Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1):
    productOverlapSq w f ≤
      ∑ x:I → S,(∏ i,w (Sum.inl i) (x i)) *
        productOverlapSq (fun j => w (Sum.inr j)) (restrictSumLeft f x):= by
  unfold productOverlapSq at ⊢
  apply csSup_le
  · exact ⟨_,fun _ _ => 1,productOverlapSq_factor_one w h1,rfl⟩
  · rintro r ⟨p,hp,rfl⟩
    let pL (i:I):= p (Sum.inl i)
    let pR (j:J):= p (Sum.inr j)
    have he:Sum.elim pL pR = p:= by funext i; cases i <;> rfl
    rw [← he]
    refine (wordProduct_overlap_sq_le_freeze_left w f pL pR hw (fun i => hp (Sum.inl i))).trans ?_
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left
      (productOverlapSq_test_le _ _ (fun j a => hw (Sum.inr j) a) pR
        (fun j => hp (Sum.inr j)))
      (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)
end Green17
end
section
namespace Green17
abbrev Sym3:= Fin 3
abbrev Triple (A:Type*):= A × A × A
def ternaryAtomSupport (x y z:Sym3):Prop:=
  (y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)
instance (x y z:Sym3):Decidable (ternaryAtomSupport x y z):=
  inferInstanceAs (Decidable ((y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)))
def path3 {L X Y:Type*} (R:L → X → Y → Prop) (l:Triple L) (x:X) (y:Y):Prop:=
∃y':Y,∃x':X,R l.1 x y' ∧ R l.2.1 x' y' ∧ R l.2.2 x' y
instance {L X Y:Type*} [Fintype X] [Fintype Y] (R:L → X → Y → Prop)
    [∀l x y,Decidable (R l x y)] (l:Triple L) (x:X) (y:Y):
    Decidable (path3 R l x y):=
  inferInstanceAs (Decidable (∃y':Y,∃x':X,R l.1 x y' ∧ R l.2.1 x' y' ∧ R l.2.2 x' y))
lemma first_path_full_xz:
∀x z:Sym3,∃y:Triple Sym3,path3 (fun l x z => ternaryAtomSupport x l z) y x z:= by
  decide
lemma first_path_x_pair_common_y:
∀x x':Sym3,∃(y:Triple Sym3) (z z':Sym3),
      path3 (fun l x z => ternaryAtomSupport x l z) y x z ∧
      path3 (fun l x z => ternaryAtomSupport x l z) y x' z':= by
  decide
def firstPath (x:Sym3) (y:Triple Sym3) (z:Sym3):Prop:=
  path3 (fun l x z => ternaryAtomSupport x l z) y x z
def secondPath (x:Sym3) (y:Triple Sym3) (z:Triple Sym3):Prop:=
  path3 (fun l x y => firstPath x y l) z x y
lemma second_path_full_xy (x:Sym3) (y:Triple Sym3)
    (hy:∃a z:Sym3,firstPath a y z):∃z:Triple Sym3,secondPath x y z:= by
  obtain ⟨a,za,ha⟩:= hy
  obtain ⟨y',zx,zx',h1,h2⟩:= first_path_x_pair_common_y x a
  exact ⟨(zx,zx',za),y',a,h1,h2,ha⟩
lemma third_path_symmetric_support (a b:Sym3):
∃y:Triple Sym3,∃z:Triple Sym3,
      path3 (fun l y z => secondPath l y z) (a,a,b) y z ∧
      path3 (fun l y z => secondPath l y z) (b,a,a) y z:= by
  obtain ⟨ya,hya⟩:= first_path_full_xz a 0
  obtain ⟨yb,hyb⟩:= first_path_full_xz b 0
  obtain ⟨z',hz'⟩:= second_path_full_xy a yb ⟨b,0,hyb⟩
  have hA:secondPath a ya (0,0,0):= ⟨ya,a,hya,hya,hya⟩
  have hB:secondPath b yb (0,0,0):= ⟨yb,b,hyb,hyb,hyb⟩
  exact ⟨yb,(0,0,0),⟨z',yb,hz',hz',hB⟩,⟨(0,0,0),ya,hB,hA,hA⟩⟩
end Green17
end
section
namespace Green17
def forwardKernel {Y Z:Type*} [Fintype Z]
    (q:Z → ℝ) (K:Y → Z → ℂ) (h:Z → ℂ) (y:Y):ℂ:=
  ∑ z,(q z:ℂ) * (K y z * h z)
def adjointKernel {Y Z:Type*} [Fintype Y]
    (p:Y → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ) (z:Z):ℂ:=
  ∑ y,(p y:ℂ) * (star (K y z) * g y)
lemma kernel_weighted_adjoint {Y Z:Type*} [Fintype Y] [Fintype Z]
    (p:Y → ℝ) (q:Z → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ) (h:Z → ℂ):
    (∑ y,(p y:ℂ) * (forwardKernel q K h y * star (g y))) =
      ∑ z,(q z:ℂ) * (h z * star (adjointKernel p K g z)):= by
  classical
  unfold forwardKernel adjointKernel
  have hc (r:ℝ):star (r:ℂ) = (r:ℂ):= Complex.conj_ofReal r
  simp only [star_sum,star_mul,star_star,hc]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ring
lemma kernel_path_first_square {Y Z:Type*} [Fintype Y] [Fintype Z]
    (p:Y → ℝ) (q:Z → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ) (h:Z → ℂ)
    (hq0:∀z,0 ≤ q z) (hq1:∑ z,q z = 1) (hh:∀z,‖h z‖ ≤ 1):
    ‖∑ y,(p y:ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 2 ≤
      ∑ z,q z * ‖adjointKernel p K g z‖ ^ 2:= by
  rw [kernel_weighted_adjoint]
  have hx:= norm_square_weighted_gram_le Finset.univ q h (adjointKernel p K g)
    (fun z _ => hq0 z)
  have h₁:(∑ z,q z * ‖h z‖^2) ≤ 1:= by
    calc
      _ ≤ ∑ z,q z:= Finset.sum_le_sum fun z _ => by
        have hz:= pow_le_pow_left₀ (norm_nonneg _) (hh z) 2
        simpa using mul_le_mul_of_nonneg_left hz (hq0 z)
      _ = 1:= hq1
  have h₂:0 ≤ ∑ z,q z * ‖adjointKernel p K g z‖ ^ 2:=
    Finset.sum_nonneg (fun z _ => mul_nonneg (hq0 z) (sq_nonneg _))
  exact hx.trans ((mul_le_mul_of_nonneg_right h₁ h₂).trans_eq (one_mul _))
lemma kernel_path_second_square {Y Z:Type*} [Fintype Y] [Fintype Z]
    (p:Y → ℝ) (q:Z → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ)
    (hp0:∀y,0 ≤ p y) (hp1:∑ y,p y = 1) (hg:∀y,‖g y‖ ≤ 1):
    (∑ z,q z * ‖adjointKernel p K g z‖ ^ 2) ^ 2 ≤
      ∑ y,p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2:= by
  have he:(∑ y,(p y:ℂ) *
      (forwardKernel q K (adjointKernel p K g) y * star (g y))) =
      ((∑ z,q z * ‖adjointKernel p K g z‖ ^ 2:ℝ):ℂ):= by
    rw [kernel_weighted_adjoint]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (adjointKernel p K g z)
  have hx:= norm_square_weighted_gram_le Finset.univ p
    (forwardKernel q K (adjointKernel p K g)) g (fun y _ => hp0 y)
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hx
  have h₁:(∑ y,p y * ‖g y‖^2) ≤ 1:= by
    calc
      _ ≤ ∑ y,p y:= Finset.sum_le_sum fun y _ => by
        have hy:= pow_le_pow_left₀ (norm_nonneg _) (hg y) 2
        simpa using mul_le_mul_of_nonneg_left hy (hp0 y)
      _ = 1:= hp1
  have h₂:0 ≤ ∑ y,p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2:=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hp0 y) (sq_nonneg _))
  exact hx.trans ((mul_le_mul_of_nonneg_left h₁ h₂).trans_eq (mul_one _))
lemma kernel_three_edge_path {Y Z:Type*} [Fintype Y] [Fintype Z]
    (p:Y → ℝ) (q:Z → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ) (h:Z → ℂ)
    (hp0:∀y,0 ≤ p y) (hp1:∑ y,p y = 1)
    (hq0:∀z,0 ≤ q z) (hq1:∑ z,q z = 1)
    (hg:∀y,‖g y‖ ≤ 1) (hh:∀z,‖h z‖ ≤ 1):
    ‖∑ y,(p y:ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 4 ≤
      ∑ y,p y * ‖forwardKernel q K (adjointKernel p K g) y‖ ^ 2:= by
  have h1:= kernel_path_first_square p q K g h hq0 hq1 hh
  have h2:= kernel_path_second_square p q K g hp0 hp1 hg
  have h3:= pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul] at h3
  exact h3.trans h2
lemma adjointKernel_norm_le_one {Y Z:Type*} [Fintype Y]
    (p:Y → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ)
    (hp:∀y,0 ≤ p y) (hg:∀y,‖g y‖ ≤ 1)
    (hc:∀z,∑ y,p y * ‖K y z‖ ≤ 1)
    (z:Z):‖adjointKernel p K g z‖ ≤ 1:= by
  unfold adjointKernel
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans (hc z))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp y),
    norm_star,← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (hp y) (norm_nonneg _)) (hg y)
lemma kernel_path_terminal_identity {Y Z:Type*} [Fintype Y] [Fintype Z]
    (p:Y → ℝ) (q:Z → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ):
    (∑ y,(p y:ℂ) *
      (forwardKernel q K (adjointKernel p K
        (forwardKernel q K (adjointKernel p K g))) y * star (g y))) =
      ((∑ y,p y * ‖forwardKernel q K (adjointKernel p K g) y‖^2:ℝ):ℂ):= by
  let L:= adjointKernel p K g
  let A:= forwardKernel q K L
  rw [kernel_weighted_adjoint]
  change (∑ z,(q z:ℂ) * (adjointKernel p K A z * star (L z))) = _
  have hh:= kernel_weighted_adjoint p q K A L
  change (∑ y,(p y:ℂ) * (A y * star (A y))) =
    ∑ z,(q z:ℂ) * (L z * star (adjointKernel p K A z)) at hh
  have he:= congrArg star hh
  have hc (r:ℝ):star (r:ℂ) = (r:ℂ):= Complex.conj_ofReal r
  simp only [star_sum,star_mul,star_star,hc] at he
  rw [show (∑ z,(q z:ℂ) * (adjointKernel p K A z * star (L z))) =
      ∑ z,(adjointKernel p K A z * star (L z)) * (q z:ℂ) by
    apply Finset.sum_congr rfl
    intro z _
    ring,← he]
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm (A y * star (A y))]
  congr 1
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (A y)
lemma kernel_path_correlation_transfer {Y Z:Type*} [Fintype Y] [Fintype Z]
    (p:Y → ℝ) (q:Z → ℝ) (K:Y → Z → ℂ) (g:Y → ℂ) (h:Z → ℂ)
    (hp0:∀y,0 ≤ p y) (hp1:∑ y,p y = 1)
    (hq0:∀z,0 ≤ q z) (hq1:∑ z,q z = 1)
    (hc:∀z,∑ y,p y * ‖K y z‖ ≤ 1)
    (hg:∀y,‖g y‖ ≤ 1) (hh:∀z,‖h z‖ ≤ 1):
∃h':Z → ℂ,(∀z,‖h' z‖ ≤ 1) ∧
      ‖∑ y,(p y:ℂ) * (forwardKernel q K h y * star (g y))‖ ^ 4 ≤
        ‖∑ y,(p y:ℂ) * (forwardKernel q K
          (adjointKernel p K (forwardKernel q K h')) y * star (g y))‖:= by
  refine ⟨adjointKernel p K g,adjointKernel_norm_le_one p K g hp0 hg hc,?_⟩
  rw [kernel_path_terminal_identity,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (sq_nonneg _))]
  exact kernel_three_edge_path p q K g h hp0 hp1 hq0 hq1 hg hh
def path3Mass {L X Y:Type*} [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (q:Y → ℝ)
    (l:Triple L) (x:X) (y:Y):ℝ:=
  ∑ y',∑ x',w l.1 x y' * w l.2.1 x' y' * w l.2.2 x' y /
    (q y' * p x')
end Green17
end
section
namespace Green17
def labelledKernel {L X Y:Type*} [Fintype L]
    (w:L → X → Y → ℂ) (f:L → ℂ) (x:X) (y:Y):ℂ:=
  ∑ l,w l x y * f l
lemma labelled_path_three_edges {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y] (p:X → ℝ) (q:Y → ℝ)
    (w:L → X → Y → ℝ) (f:L → ℂ) (h:Y → ℂ) (x:X):
    forwardKernel q (labelledKernel (fun l x y => (w l x y:ℂ)) f)
      (adjointKernel p (labelledKernel (fun l x y => (w l x y:ℂ)) f)
        (forwardKernel q (labelledKernel (fun l x y => (w l x y:ℂ)) f) h)) x =
      ∑ y₁:Y,∑ x₂:X,∑ y₂:Y,
        ((q y₁ * p x₂ * q y₂:ℝ):ℂ) *
          ((∑ a:L,∑ b:L,∑ c:L,
            ((w a x y₁ * w b x₂ y₁ * w c x₂ y₂:ℝ):ℂ) *
              (f a * star (f b) * f c)) * h y₂):= by
  classical
  unfold forwardKernel adjointKernel labelledKernel
  have hc (r:ℝ):star (r:ℂ) = (r:ℂ):= Complex.conj_ofReal r
  simp only [star_sum,star_mul,hc,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro y₁ _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x₂ _
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y₂ _
  have hprod:
      (∑ a:L,(w a x y₁:ℂ) * f a) *
      (∑ b:L,star (f b) * (w b x₂ y₁:ℂ)) *
      (∑ c:L,(w c x₂ y₂:ℂ) * f c) =
      ∑ a:L,∑ b:L,∑ c:L,
        (w a x y₁:ℂ) * (w b x₂ y₁:ℂ) * (w c x₂ y₂:ℂ) *
          (f a * star (f b) * f c):= by
    rw [mul_assoc,Finset.sum_mul_sum,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [← hprod]
  ring
lemma sum_two_words_prod {I X Y R:Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    [CommSemiring R] (k:I → X → Y → R):
    (∑ x:I → X,∑ y:I → Y,∏ i,k i (x i) (y i)) =
      ∏ i,∑ x:X,∑ y:Y,k i x y:= by
  classical
  calc
    _ = ∑ x:I → X,∏ i,∑ y:Y,k i (x i) y:= by
      apply Finset.sum_congr rfl
      intro x _
      exact (Fintype.prod_sum (fun i y => k i (x i) y)).symm
    _ = _:= (Fintype.prod_sum (fun i x => ∑ y,k i x y)).symm
lemma path3Mass_tensor {I L X Y:Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (w:I → L → X → Y → ℝ) (p:I → X → ℝ) (q:I → Y → ℝ)
    (l:Triple (I → L)) (x:I → X) (y:I → Y):
    path3Mass (fun l' x' y' => ∏ i,w i (l' i) (x' i) (y' i))
      (fun x' => ∏ i,p i (x' i)) (fun y' => ∏ i,q i (y' i)) l x y =
        ∏ i,path3Mass (w i) (p i) (q i) (l.1 i,l.2.1 i,l.2.2 i) (x i) (y i):= by
  classical
  unfold path3Mass
  calc
    _ = ∑ b:I → Y,∑ a:I → X,∏ i,
        w i (l.1 i) (x i) (b i) * w i (l.2.1 i) (a i) (b i) *
          w i (l.2.2 i) (a i) (y i) / (q i (b i) * p i (a i)):= by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_mul_distrib]
    _ = _:= sum_two_words_prod (fun i (b:Y) (a:X) =>
      w i (l.1 i) (x i) b * w i (l.2.1 i) a b * w i (l.2.2 i) a (y i) / (q i b * p i a))
lemma path3_density_factor (p₀ p₁ q₀ q₁ e₀ e₁ e₂:ℝ)
    (hp₀:0 < p₀) (hp₁:0 < p₁) (hq₀:0 < q₀) (hq₁:0 < q₁):
    p₀ * q₀ * p₁ * q₁ *
        ((e₀ / (p₀*q₀)) * (e₁ / (p₁*q₀)) * (e₂ / (p₁*q₁))) =
      e₀ * e₁ * e₂ / (q₀*p₁):= by
  field_simp
lemma sum_conditioned_edge_mass {L X Y:Type*} [Fintype L] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (x:X)
    (hp:0 < p x) (hm:∑ l,∑ y,w l x y = p x):
    ∑ l,∑ y,w l x y / p x = 1:= by
  simp_rw [div_eq_mul_inv,← Finset.sum_mul]
  rw [hm,mul_inv_cancel₀ hp.ne']
end Green17
end
section
namespace Green17
def marginalDensity {L X Y:Type*}
    (w:L → X → Y → ℝ) (p:X → ℝ) (q:Y → ℝ) (a:L) (x:X) (y:Y):ℝ:=
  w a x y / (p x * q y)
private lemma commute_two {Y Z T:Type*} [Fintype Y] [Fintype Z] [Fintype T]
    (j:Y → Z → T → ℂ):
    (∑ y,∑ z,∑ t,j y z t) = ∑ t,∑ y,∑ z,j y z t:= by
  calc
    _ = ∑ y,∑ t,∑ z,j y z t:= by
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ = _:= Finset.sum_comm
set_option maxHeartbeats 800000 in
lemma commute_two_with_four {Y Z B C D E:Type*}
    [Fintype Y] [Fintype Z] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (k:Y → Z → B → C → D → E → ℂ):
    (∑ y,∑ z,∑ b,∑ c,∑ d,∑ e,k y z b c d e) =
      ∑ b,∑ c,∑ d,∑ e,∑ y,∑ z,k y z b c d e:= by
  classical
  calc
    _ = ∑ b,∑ y,∑ z,∑ c,∑ d,∑ e,k y z b c d e:=
      commute_two (fun y z b => ∑ c,∑ d,∑ e,k y z b c d e)
    _ = ∑ b,∑ c,∑ y,∑ z,∑ d,∑ e,k y z b c d e:= by
      apply Finset.sum_congr rfl
      intro b _
      exact commute_two (fun y z c => ∑ d,∑ e,k y z b c d e)
    _ = ∑ b,∑ c,∑ d,∑ y,∑ z,∑ e,k y z b c d e:= by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact commute_two (fun y z d => ∑ e,k y z b c d e)
    _ = _:= by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      exact commute_two (fun y z e => k y z b c d e)
end Green17
end
section
namespace Green17
lemma edge_le_left_marginal {L X Y:Type*} [Fintype L] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (hw:∀l x y,0 ≤ w l x y)
    (hm:∀x,∑ l,∑ y,w l x y = p x) (l:L) (x:X) (y:Y):
    w l x y ≤ p x:= by
  classical
  rw [← hm]
  have hy:w l x y ≤ ∑ y',w l x y':=
    Finset.single_le_sum (fun a _ => hw l x a) (Finset.mem_univ y)
  exact hy.trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hw a x b)
    (Finset.mem_univ l))
lemma incident_scale_sum {L X Y:Type*} [Fintype L] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (hw:∀l x y,0 ≤ w l x y)
    (hm:∀x,∑ l,∑ y,w l x y = p x)
    (l:L) (x:X) (y:Y) (c:ℝ):
    (w l x y / c) * (∑ k,∑ z,w k x z / p x) = w l x y / c:= by
  have hp:0 ≤ p x:= (hw l x y).trans (edge_le_left_marginal w p hw hm l x y)
  rcases hp.eq_or_lt with hz | hpos
  · have he:w l x y = 0:=
      le_antisymm ((edge_le_left_marginal w p hw hm l x y).trans_eq hz.symm) (hw l x y)
    simp [he]
  · rw [sum_conditioned_edge_mass w p x hpos (hm x),mul_one]
lemma consecutive_path_retains_first_edge_zero_ok {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (q:Y → ℝ)
    (hw:∀l x y,0 ≤ w l x y)
    (hpM:∀x,∑ l,∑ y,w l x y = p x)
    (hqM:∀y,∑ l,∑ x,w l x y = q y)
    (a:L) (x:X) (y:Y):
    (∑ b:L,∑ x':X,∑ c:L,∑ y':Y,
      w a x y * (w b x' y / q y) * (w c x' y' / p x')) = w a x y:= by
  have ht (b:L) (x':X):
      (∑ c:L,∑ y':Y,(w b x' y / q y) * (w c x' y' / p x')) =
        w b x' y / q y:= by
    simp only [← Finset.mul_sum]
    exact incident_scale_sum w p hw hpM b x' y (q y)
  simp only [mul_assoc,← Finset.mul_sum] at *
  have H:w a x y * (∑ b:L,∑ x':X,w b x' y / q y) = w a x y:= by
    simpa using incident_scale_sum (fun l y x => w l x y) q (fun l y x => hw l x y)
      hqM a y x 1
  simp_rw [ht]
  exact H
lemma path3Mass_first_pair_marginal {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (q:Y → ℝ)
    (hw:∀l x y,0 ≤ w l x y)
    (hpM:∀x,∑ l,∑ y,w l x y = p x)
    (hqM:∀y,∑ l,∑ x,w l x y = q y) (a:L) (x:X):
    (∑ b:L,∑ c:L,∑ z:Y,path3Mass w p q (a,b,c) x z) =
      ∑ y:Y,w a x y:= by
  let F (b c:L) (z y:Y) (x':X):=
    w a x y * (w b x' y / q y) * (w c x' z / p x')
  calc
    _ = ∑ b,∑ c,∑ z,∑ y,∑ x',F b c z y x':= by
      unfold path3Mass
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun x' _ => ?_
      simp only [F,div_eq_mul_inv,mul_inv]
      ring
    _ = ∑ b,∑ c,∑ y,∑ z,∑ x',F b c z y x':=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b,∑ y,∑ c,∑ z,∑ x',F b c z y x':=
      Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ y,∑ b,∑ c,∑ z,∑ x',F b c z y x':= Finset.sum_comm
    _ = ∑ y,∑ b,∑ c,∑ x',∑ z,F b c z y x':=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ y,∑ b,∑ x',∑ c,∑ z,F b c z y x':=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _:= Finset.sum_congr rfl fun y _ =>
      consecutive_path_retains_first_edge_zero_ok w p q hw hpM hqM a x y
lemma path3Mass_total_eq {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (q:Y → ℝ)
    (hw:∀l x y,0 ≤ w l x y)
    (hpM:∀x,∑ l,∑ y,w l x y = p x)
    (hqM:∀y,∑ l,∑ x,w l x y = q y):
    (∑ l:Triple L,∑ x:X,∑ y:Y,path3Mass w p q l x y) =
      ∑ l:L,∑ x:X,∑ y:Y,w l x y:= by
  calc
    _ = ∑ a:L,∑ b:L,∑ c:L,∑ x:X,∑ y:Y,
        path3Mass w p q (a,b,c) x y:= by simp only [Fintype.sum_prod_type,Triple]
    _ = ∑ a:L,∑ b:L,∑ x:X,∑ c:L,∑ y:Y,
        path3Mass w p q (a,b,c) x y:=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a:L,∑ x:X,∑ b:L,∑ c:L,∑ y:Y,
        path3Mass w p q (a,b,c) x y:=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _:= Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
      path3Mass_first_pair_marginal w p q hw hpM hqM a x
lemma path3Mass_reverse {L X Y:Type*} [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (q:Y → ℝ)
    (a b c:L) (x:X) (z:Y):
    path3Mass (fun l y x => w l x y) q p (c,b,a) z x =
      path3Mass w p q (a,b,c) x z:= by
  unfold path3Mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x' _
  simp only [div_eq_mul_inv,mul_inv]
  ring
lemma path3Mass_last_pair_marginal {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (p:X → ℝ) (q:Y → ℝ)
    (hw:∀l x y,0 ≤ w l x y)
    (hpM:∀x,∑ l,∑ y,w l x y = p x)
    (hqM:∀y,∑ l,∑ x,w l x y = q y) (c:L) (z:Y):
    (∑ b:L,∑ a:L,∑ x:X,path3Mass w p q (a,b,c) x z) =
      ∑ x:X,w c x z:= by
  have h:= path3Mass_first_pair_marginal (fun l y x => w l x y) q p
    (fun l y x => hw l x y) hqM hpM c z
  simp_rw [path3Mass_reverse] at h
  exact h
end Green17
end
section
namespace Green17
def leftMass {L X Y:Type*} [Fintype L] [Fintype Y]
    (w:L → X → Y → ℝ) (x:X):ℝ:=
  ∑ l,∑ y,w l x y
def rightMass {L X Y:Type*} [Fintype L] [Fintype X]
    (w:L → X → Y → ℝ) (y:Y):ℝ:=
  ∑ l,∑ x,w l x y
def canonicalPathMass {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w:L → X → Y → ℝ):=
  path3Mass w (leftMass w) (rightMass w)
lemma canonicalPathMass_nonneg {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y) (l:Triple L) (x:X) (y:Y):
    0 ≤ canonicalPathMass w l x y:= by
  unfold canonicalPathMass path3Mass
  exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ =>
    div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
      (mul_nonneg
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a b v)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a u b))
lemma canonicalPathMass_pos_iff {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y) (l:Triple L) (x:X) (y:Y):
    0 < canonicalPathMass w l x y ↔ path3 (fun a u v => 0 < w a u v) l x y:= by
  classical
  let G (v:Y) (u:X):=
    w l.1 x v * w l.2.1 u v * w l.2.2 u y / (rightMass w v * leftMass w u)
  have h0 (v u):0 ≤ G v u:= by
    apply div_nonneg (mul_nonneg (mul_nonneg (hw _ _ _) (hw _ _ _)) (hw _ _ _))
    exact mul_nonneg
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a b v)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hw a u b)
  change (0 < ∑ v,∑ u,G v u) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun v _ => Finset.sum_nonneg fun u _ => h0 v u)]
  simp only [Finset.sum_pos_iff_of_nonneg (fun u _ => h0 _ u),Finset.mem_univ,true_and]
  unfold path3
  refine exists_congr fun v => exists_congr fun u => ?_
  constructor
  · intro h
    have h1:w l.1 x v ≠ 0:= by
      intro hh; simp [G,hh] at h
    have h2:w l.2.1 u v ≠ 0:= by
      intro hh; simp [G,hh] at h
    have h3:w l.2.2 u y ≠ 0:= by
      intro hh; simp [G,hh] at h
    exact ⟨lt_of_le_of_ne (hw _ _ _) h1.symm,lt_of_le_of_ne (hw _ _ _) h2.symm,
      lt_of_le_of_ne (hw _ _ _) h3.symm⟩
  · rintro ⟨h1,h2,h3⟩
    have hL:= h2.trans_le (edge_le_left_marginal w (leftMass w) hw (fun _ => rfl) l.2.1 u v)
    have hR:= h2.trans_le (edge_le_left_marginal (fun a v u => w a u v) (rightMass w)
      (fun a v u => hw a u v) (fun _ => rfl) l.2.1 v u)
    exact div_pos (mul_pos (mul_pos h1 h2) h3) (mul_pos hR hL)
lemma canonicalPathMass_total {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y):
    (∑ a:Triple L,∑ x:X,∑ y:Y,canonicalPathMass w a x y) = ∑ l,∑ x,∑ y,w l x y:=
  path3Mass_total_eq w _ _ hw (fun _ => rfl) (fun _ => rfl)
lemma leftMass_canonicalPathMass {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y] (w:L → X → Y → ℝ)
    (hw:∀l x y,0 ≤ w l x y) (x:X):
    leftMass (canonicalPathMass w) x = leftMass w x:= by
  unfold leftMass
  simp only [Fintype.sum_prod_type,Triple]
  apply Finset.sum_congr rfl
  intro a _
  exact path3Mass_first_pair_marginal w _ _ hw (fun _ => rfl) (fun _ => rfl) a x
end Green17
end
section
namespace Green17
private theorem left_nonnegative {L X Y:Type*} [Fintype L] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y) (x:X):0 ≤ leftMass w x:=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _ _
private theorem right_nonnegative {L X Y:Type*} [Fintype L] [Fintype X]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y) (y:Y):0 ≤ rightMass w y:=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _ _
private theorem clamp_left {L X Y:Type*} [Fintype L] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y) (a:L) (x:X) (y:Y):
    leftMass w x = 0 → w a x y = 0:= by
  intro h
  exact le_antisymm ((edge_le_left_marginal w _ hw (fun _ => rfl) a x y).trans_eq h) (hw _ _ _)
private theorem clamp_right {L X Y:Type*} [Fintype L] [Fintype X]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y) (a:L) (x:X) (y:Y):
    rightMass w y = 0 → w a x y = 0:=
  clamp_left (fun a y x => w a x y) (fun a y x => hw a x y) a y x
private theorem canonical_density_factor {L X Y:Type*} [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀l x y,0 ≤ w l x y)
    (x₀ x₁:X) (y₀ y₁:Y) (a b c:L):
    leftMass w x₀ * rightMass w y₀ * leftMass w x₁ * rightMass w y₁ *
      (marginalDensity w (leftMass w) (rightMass w) a x₀ y₀ *
       marginalDensity w (leftMass w) (rightMass w) b x₁ y₀ *
       marginalDensity w (leftMass w) (rightMass w) c x₁ y₁) =
      w a x₀ y₀ * w b x₁ y₀ * w c x₁ y₁ /
        (rightMass w y₀ * leftMass w x₁):= by
  by_cases h₀:leftMass w x₀ = 0
  · simp [h₀,clamp_left w hw a x₀ y₀ h₀]
  by_cases h₁:rightMass w y₀ = 0
  · simp [h₁]
  by_cases h₂:leftMass w x₁ = 0
  · simp [h₂]
  by_cases h₃:rightMass w y₁ = 0
  · simp [h₃,clamp_right w hw c x₁ y₁ h₃]
  exact path3_density_factor _ _ _ _ _ _ _
    (lt_of_le_of_ne (left_nonnegative w hw x₀) (fun he => h₀ he.symm))
    (lt_of_le_of_ne (left_nonnegative w hw x₁) (fun he => h₂ he.symm))
    (lt_of_le_of_ne (right_nonnegative w hw y₀) (fun he => h₁ he.symm))
    (lt_of_le_of_ne (right_nonnegative w hw y₁) (fun he => h₃ he.symm))
lemma canonical_three_edge_kernel_eq_experiment {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀a x y,0 ≤ w a x y)
    (f:L → ℂ) (g:X → ℂ) (h:Y → ℂ):
    let K:= labelledKernel (fun a x y => (marginalDensity w (leftMass w) (rightMass w) a x y:ℂ)) f
    (∑ x,((leftMass w) x:ℂ) * (forwardKernel (rightMass w) K
        (adjointKernel (leftMass w) K (forwardKernel (rightMass w) K h)) x * star (g x))) =
      ∑ x,∑ y,∑ a:L,∑ b:L,∑ c:L,
        (path3Mass w (leftMass w) (rightMass w) (a,b,c) x y:ℂ) *
          (f a * star (f b) * f c * star (g x) * h y):= by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  rw [labelled_path_three_edges]
  simp only [path3Mass,Complex.ofReal_sum]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [commute_two_with_four (fun b a y u v z =>
    ((leftMass w) x:ℂ) *
      ((↑((rightMass w) b * (leftMass w) a * (rightMass w) y) *
        (↑(marginalDensity w (leftMass w) (rightMass w) u x b * marginalDensity w (leftMass w) (rightMass w) v a b *
          marginalDensity w (leftMass w) (rightMass w) z a y) * (f u * star (f v) * f z) * h y)) * star (g x)))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro y₁ _
  apply Finset.sum_congr rfl
  intro x₂ _
  have hr:= congrArg (fun r:ℝ => (r:ℂ))
    (canonical_density_factor w hw x x₂ y₁ y a b c)
  simp only [Complex.ofReal_mul] at hr
  unfold marginalDensity at hr ⊢
  push_cast at hr ⊢
  linear_combination (f a * star (f b) * f c * star (g x) * h y) * hr
lemma canonical_one_edge_kernel_eq_experiment {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀a x y,0 ≤ w a x y)
    (f:L → ℂ) (g:X → ℂ) (h:Y → ℂ):
    let K:= labelledKernel (fun a x y => (marginalDensity w (leftMass w) (rightMass w) a x y:ℂ)) f
    (∑ x,(leftMass w x:ℂ) * (forwardKernel (rightMass w) K h x * star (g x))) =
      ∑ x,∑ y,∑ a,(w a x y:ℂ) * (f a * star (g x) * h y):= by
  dsimp only
  unfold forwardKernel labelledKernel marginalDensity
  simp only [Finset.mul_sum,Finset.sum_mul,Complex.ofReal_div,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hx:leftMass w x = 0
  · simp [hx,clamp_left w hw a x y hx]
  by_cases hy:rightMass w y = 0
  · simp [hy,clamp_right w hw a x y hy]
  have hx':((leftMass w x:ℝ):ℂ) ≠ 0:= by exact_mod_cast hx
  have hy':((rightMass w y:ℝ):ℂ) ≠ 0:= by exact_mod_cast hy
  field_simp
lemma canonical_density_column_le {L X Y:Type*} [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀a x y,0 ≤ w a x y)
    (f:L → ℂ) (hf:∀a,‖f a‖ ≤ 1) (y:Y):
    ∑ x,leftMass w x *
      ‖labelledKernel (fun a x z => (marginalDensity w (leftMass w) (rightMass w) a x z:ℂ)) f x y‖ ≤ 1:= by
  have hl (x:X):0 ≤ leftMass w x:= left_nonnegative w hw x
  have hr:0 ≤ rightMass w y:= right_nonnegative w hw y
  have hlocal (x:X):
      ‖labelledKernel (fun a x z => (marginalDensity w (leftMass w) (rightMass w) a x z:ℂ)) f x y‖ ≤
        ∑ l,w l x y / (leftMass w x * rightMass w y):= by
    unfold labelledKernel
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have h0:= div_nonneg (hw l x y) (mul_nonneg (hl x) hr)
    simp only [marginalDensity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (hf l)
  calc
    _ ≤ ∑ x,leftMass w x * ∑ l,w l x y / (leftMass w x * rightMass w y):=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (hl x)
    _ = ∑ x,∑ l,w l x y / rightMass w y:= by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro l _
      by_cases hx:leftMass w x = 0
      · simp [hx,clamp_left w hw l x y hx]
      by_cases hy:rightMass w y = 0
      · simp [hy]
      field_simp
    _ = ∑ l,∑ x,w l x y / rightMass w y:= Finset.sum_comm
    _ ≤ 1:= by
      rcases hr.eq_or_lt with he | hpos
      · simp [he.symm]
      · rw [sum_conditioned_edge_mass (fun a y x => w a x y) (rightMass w) y hpos rfl]
lemma canonical_three_edge_path_correlation {L X Y:Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ)
    (hw:∀a x y,0 ≤ w a x y) (hw₁:(∑ a,∑ x,∑ y,w a x y) = 1)
    (f:L → ℂ) (g:X → ℂ) (h:Y → ℂ)
    (hf:∀l,‖f l‖ ≤ 1) (hg:∀x,‖g x‖ ≤ 1) (hh:∀y,‖h y‖ ≤ 1):
∃h':Y → ℂ,(∀y,‖h' y‖ ≤ 1) ∧
      ‖∑ x,∑ y,∑ a,(w a x y:ℂ) * (f a * star (g x) * h y)‖ ^ 4 ≤
        ‖∑ x,∑ y,∑ a:L,∑ b:L,∑ c:L,
          (canonicalPathMass w (a,b,c) x y:ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖:= by
  let p:= leftMass w
  let q:= rightMass w
  let K:= labelledKernel (fun a x y => (marginalDensity w p q a x y:ℂ)) f
  have hp₁:(∑ x,p x) = 1:= by
    dsimp only [p,leftMass]
    rwa [Finset.sum_comm]
  have hq₁:(∑ y,q y) = 1:= by
    dsimp only [q,rightMass]
    rw [Finset.sum_comm]
    simp_rw [show∀a:L,(∑ y,∑ x,w a x y) = ∑ x,∑ y,w a x y from fun _ => Finset.sum_comm]
    exact hw₁
  obtain ⟨h',hb,hcor⟩:= kernel_path_correlation_transfer p q K g h
    (left_nonnegative w hw) hp₁ (right_nonnegative w hw) hq₁
    (canonical_density_column_le w hw f hf) hg hh
  refine ⟨h',hb,?_⟩
  have ha:= canonical_one_edge_kernel_eq_experiment w hw f g h
  have hb':= canonical_three_edge_kernel_eq_experiment w hw f g h'
  change (∑ x,(p x:ℂ) * (forwardKernel q K h x * star (g x))) = _ at ha
  change (∑ x,(p x:ℂ) *
    (forwardKernel q K (adjointKernel p K (forwardKernel q K h')) x * star (g x))) = _ at hb'
  change ‖_‖ ^ 4 ≤ ‖∑ x,∑ y,∑ a:L,∑ b:L,∑ c:L,
          (path3Mass w p q (a,b,c) x y:ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖
  rwa [← ha,← hb']
end Green17
end
section
namespace Green17
def atomMass {I L X Y:Type*} [Fintype I]
    (w:I → L → X → Y → ℝ) (l:I → L) (x:I → X) (y:I → Y):ℝ:=
  ∏ i,w i (l i) (x i) (y i)
lemma atomMass_total {I L X Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y] (w:I → L → X → Y → ℝ)
    (hw:∀i,(∑ l,∑ x,∑ y,w i l x y) = 1):
    (∑ l,∑ x,∑ y,atomMass w l x y) = 1:= by
  unfold atomMass
  simp_rw [show∀l:I → L,(∑ x:I → X,∑ y:I → Y,∏ i,w i (l i) (x i) (y i)) =
    ∏ i,∑ x:X,∑ y:Y,w i (l i) x y from fun l => sum_two_words_prod (fun i => w i (l i))]
  rw [← Fintype.prod_sum (fun i l => ∑ x:X,∑ y:Y,w i l x y)]
  simp [hw]
lemma atomMass_left {I L X Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype Y] (w:I → L → X → Y → ℝ) (x:I → X):
    leftMass (atomMass w) x = ∏ i,leftMass (w i) (x i):=
  sum_two_words_prod (fun i l y => w i l (x i) y)
lemma atomMass_right {I L X Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] (w:I → L → X → Y → ℝ) (y:I → Y):
    rightMass (atomMass w) y = ∏ i,rightMass (w i) (y i):=
  sum_two_words_prod (fun i l x => w i l x (y i))
lemma canonicalPathMass_product {I L X Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w:I → L → X → Y → ℝ) (l:Triple (I → L)) (x:I → X) (y:I → Y):
    canonicalPathMass (atomMass w) l x y =
      ∏ i,canonicalPathMass (w i) (l.1 i,l.2.1 i,l.2.2 i) (x i) (y i):= by
  unfold canonicalPathMass
  have hL:leftMass (atomMass w) = (fun x => ∏ i,leftMass (w i) (x i)):=
    funext (atomMass_left w)
  have hR:rightMass (atomMass w) = (fun y => ∏ i,rightMass (w i) (y i)):=
    funext (atomMass_right w)
  rw [hL,hR]
  exact path3Mass_tensor w (fun i => leftMass (w i)) (fun i => rightMass (w i)) l x y
def packTripleWords (I L:Type*):Triple (I → L) ≃ (I → Triple L) where
  toFun x i:= (x.1 i,x.2.1 i,x.2.2 i)
  invFun x:= (fun i => (x i).1,fun i => (x i).2.1,fun i => (x i).2.2)
  left_inv _:= rfl
  right_inv _:= rfl
def pathWordTest {I L:Type*} (f:(I → L) → ℂ) (x:I → Triple L):ℂ:=
  f (fun i => (x i).1) * star (f (fun i => (x i).2.1)) * f (fun i => (x i).2.2)
lemma pathWordTest_bounded {I L:Type*} (f:(I → L) → ℂ)
    (hf:∀x,‖f x‖ ≤ 1) (x:I → Triple L):‖pathWordTest f x‖ ≤ 1:= by
  simp only [pathWordTest,norm_mul,norm_star]
  calc
    _ ≤ 1 * 1 * 1:= mul_le_mul (mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one)
      (hf _) (norm_nonneg _) (by norm_num)
    _ = 1:= by norm_num
lemma productPath_correlation {I L X Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w:I → L → X → Y → ℝ)
    (hw:∀i l x y,0 ≤ w i l x y) (hw₁:∀i,(∑ l,∑ x,∑ y,w i l x y) = 1)
    (f:(I → L) → ℂ) (g:(I → X) → ℂ) (h:(I → Y) → ℂ)
    (hf:∀x,‖f x‖ ≤ 1) (hg:∀x,‖g x‖ ≤ 1) (hh:∀x,‖h x‖ ≤ 1):
∃h':(I → Y) → ℂ,(∀y,‖h' y‖ ≤ 1) ∧
      ‖∑ x,∑ y,∑ l,(atomMass w l x y:ℂ) * (f l * g x * h y)‖ ^ 4 ≤
        ‖∑ x,∑ y,∑ l,(atomMass (fun i => canonicalPathMass (w i)) l x y:ℂ) *
          (pathWordTest f l * g x * h' y)‖:= by
  obtain ⟨h',h'₀,H⟩:= canonical_three_edge_path_correlation (atomMass w)
    (fun l x y => Finset.prod_nonneg fun i _ => hw i (l i) (x i) (y i))
    (atomMass_total w hw₁) f (fun x => star (g x)) h hf
    (fun x => by simpa only [norm_star] using hg x) hh
  simp only [star_star] at H
  refine ⟨h',h'₀,H.trans_eq ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  let F (l:Triple (I → L)):=
    (canonicalPathMass (atomMass w) l x y:ℂ) *
      (f l.1 * star (f l.2.1) * f l.2.2 * g x * h' y)
  calc
    _ = ∑ l:Triple (I → L),F l:= by simp only [Fintype.sum_prod_type,Triple,F]
    _ = _:= by
      apply Fintype.sum_equiv (packTripleWords I L)
      intro l
      dsimp only [F]
      rw [canonicalPathMass_product]
      rfl
end Green17
end
section
namespace Green17
lemma common_path_completion_exists (m other:Sym3):
∃yz:Triple Sym3 × Triple Sym3,
      path3 (fun l y z => secondPath l y z) (m,m,other) yz.1 yz.2 ∧
      path3 (fun l y z => secondPath l y z) (other,m,m) yz.1 yz.2:= by
  obtain ⟨y,z,h,h'⟩:= third_path_symmetric_support m other
  exact ⟨(y,z),h,h'⟩
def commonPathCompletion (a m b:Sym3):Triple Sym3 × Triple Sym3:=
  Classical.choose (common_path_completion_exists m (if a = m then b else a))
lemma commonPathCompletion_swap (a m b:Sym3) (hm:m = a ∨ m = b):
    commonPathCompletion a m b = commonPathCompletion b m a:= by
  rcases hm with rfl | rfl
  · by_cases h:b = m
    · subst b; rfl
    · simp [commonPathCompletion,h]
  · by_cases h:a = m
    · subst a; rfl
    · simp [commonPathCompletion,h]
lemma commonPathCompletion_spec (a m b:Sym3) (hm:m = a ∨ m = b):
    path3 (fun l y z => secondPath l y z) (a,m,b)
      (commonPathCompletion a m b).1 (commonPathCompletion a m b).2:= by
  by_cases h:a = m
  · subst m
    simpa [commonPathCompletion] using
      (Classical.choose_spec (common_path_completion_exists a b)).1
  · have hb:m = b:= hm.resolve_left (Ne.symm h)
    subst m
    simpa [commonPathCompletion,h] using
      (Classical.choose_spec (common_path_completion_exists b a)).2
lemma finite_sublaw_positive_domination {A:Type*} (s:Finset A)
    (w v:A → ℝ) (h0w:∀a ∈ s,0 ≤ w a)
    (h0v:∀a ∈ s,0 ≤ v a) (hs:∀a ∈ s,0 < v a → 0 < w a):
∃α:ℝ,0 < α ∧ α ≤ 1/2 ∧∀a ∈ s,α * v a ≤ w a:= by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1/2,by norm_num,le_rfl,by simp⟩
  | @insert j s hj ih =>
    have mem (a:A) (ha:a ∈ s):a ∈ insert j s:= Finset.mem_insert_of_mem ha
    obtain ⟨α,hα,hα1,hαw⟩:= ih (fun a ha => h0w a (mem a ha))
      (fun a ha => h0v a (mem a ha)) (fun a ha => hs a (mem a ha))
    have hj':j ∈ insert j s:= Finset.mem_insert_self _ _
    by_cases hp:0 < v j
    · let β:= min α (w j / v j)
      refine ⟨β,lt_min hα (div_pos (hs j hj' hp) hp),
        (min_le_left _ _).trans hα1,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        exact (le_div_iff₀ hp).mp (min_le_right _ _)
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (h0v _ (mem a h))).trans (hαw _ h)
    · refine ⟨α,hα,hα1,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        have hz:v j = 0:= le_antisymm (le_of_not_gt hp) (h0v j hj')
        rw [hz,mul_zero]
        exact h0w j hj'
      · exact hαw _ h
lemma finite_sublaw_mixture {A:Type*} (s:Finset A)
    (w v:A → ℝ) (h0w:∀a ∈ s,0 ≤ w a)
    (h0v:∀a ∈ s,0 ≤ v a) (hs:∀a ∈ s,0 < v a → 0 < w a)
    (hw:∑ a ∈ s,w a = 1) (hv:∑ a ∈ s,v a = 1):
∃(α:ℝ) (u:A → ℝ),0 < α ∧ α < 1 ∧ (∀a ∈ s,0 ≤ u a) ∧
      (∑ a ∈ s,u a) = 1 ∧∀a ∈ s,w a = α * v a + (1-α) * u a:= by
  obtain ⟨α,hα,hαhalf,hd⟩:= finite_sublaw_positive_domination s w v h0w h0v hs
  have hα1:α < 1:= hαhalf.trans_lt (by norm_num)
  have hpos:= sub_pos.mpr hα1
  let u:A → ℝ:= fun a => (w a - α * v a) / (1-α)
  refine ⟨α,u,hα,hα1,(fun a ha => div_nonneg (sub_nonneg.mpr (hd a ha)) hpos.le),?_,?_⟩
  · dsimp [u]
    simp_rw [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hw,hv,mul_one]
    exact mul_inv_cancel₀ hpos.ne'
  · intro a _
    dsimp [u]
    rw [mul_div_cancel₀ _ hpos.ne']
    ring
def symmetricPathMass (a m b:Sym3)
    (yz:Triple Sym3 × Triple Sym3):ℝ:=
  if yz = commonPathCompletion a m b then
    ((if m = a then (1:ℝ) else 0) + (if m = b then 1 else 0)) / 18 else 0
lemma symmetricPathMass_nonneg (a m b:Sym3) (yz:Triple Sym3 × Triple Sym3):
    0 ≤ symmetricPathMass a m b yz:= by
  unfold symmetricPathMass
  split
  · apply div_nonneg _ (by norm_num)
    apply add_nonneg <;> split <;> norm_num
  · exact le_rfl
lemma symmetricPathMass_support (a m b:Sym3) (yz:Triple Sym3 × Triple Sym3)
    (h:0 < symmetricPathMass a m b yz):
    path3 (fun l y z => secondPath l y z) (a,m,b) yz.1 yz.2:= by
  by_cases hy:yz = commonPathCompletion a m b
  · have hm:m = a ∨ m = b:= by
      by_contra! hn
      simp [symmetricPathMass,hy,hn.1,hn.2] at h
    subst yz
    exact commonPathCompletion_spec a m b hm
  · exfalso
    simp [symmetricPathMass,hy] at h
lemma symmetricPathMass_swap (a m b:Sym3) (yz:Triple Sym3 × Triple Sym3):
    symmetricPathMass a m b yz = symmetricPathMass b m a yz:= by
  by_cases hm:m = a ∨ m = b
  · simp only [symmetricPathMass,commonPathCompletion_swap a m b hm]
    rw [add_comm (if m = a then (1:ℝ) else 0)]
  · push Not at hm
    simp [symmetricPathMass,hm.1,hm.2]
lemma symmetricPathMass_sum_yz (a m b:Sym3):
    (∑ yz:Triple Sym3 × Triple Sym3,symmetricPathMass a m b yz) =
      ((if m = a then (1:ℝ) else 0) + (if m = b then 1 else 0)) / 18:= by
  classical
  rw [Finset.sum_eq_single (commonPathCompletion a m b)]
  · simp [symmetricPathMass]
  · intro yz _ h
    simp [symmetricPathMass,h]
  · simp
lemma symmetricPathMass_sum_middle (a b:Sym3):
    (∑ m:Sym3,∑ yz:Triple Sym3 × Triple Sym3,symmetricPathMass a m b yz) = (1:ℝ) / 9:= by
  classical
  have hunit (t:Sym3):(∑ m:Sym3,if m = t then (1:ℝ) else 0) = 1:= by
    rw [Finset.sum_eq_single t]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  simp_rw [symmetricPathMass_sum_yz,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_add_distrib,hunit,hunit]
  norm_num
abbrev SymAtom:=
  Sym3 × Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)
def symmetricAtomMass (s:SymAtom):ℝ:=
  symmetricPathMass s.1 s.2.1 s.2.2.1 s.2.2.2
lemma symmetricAtomMass_total:
    (∑ s:SymAtom,symmetricAtomMass s) = 1:= by
  classical
  calc
    _ = ∑ a:Sym3,∑ m:Sym3,∑ b:Sym3,∑ yz:Triple Sym3 × Triple Sym3,
          symmetricPathMass a m b yz:= by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro m _
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ a:Sym3,∑ b:Sym3,(1:ℝ) / 9:= by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact symmetricPathMass_sum_middle a b
    _ = _:= by norm_num [Finset.sum_const,Fintype.card_fin]
lemma actual_path_admits_symmetric_mixture
    (w:SymAtom → ℝ) (hw0:∀s,0 ≤ w s) (hw1:∑ s,w s = 1)
    (hpos:∀a m b (yz:Triple Sym3 × Triple Sym3),
      path3 (fun l y z => secondPath l y z) (a,m,b) yz.1 yz.2 →
        0 < w (a,m,b,yz)):
∃(α:ℝ) (u:SymAtom → ℝ),0 < α ∧ α < 1 ∧ (∀s,0 ≤ u s) ∧
      (∑ s,u s) = 1 ∧∀s,w s = α * symmetricAtomMass s + (1-α) * u s:= by
  have hwpos (s:SymAtom) (hs:0 < symmetricAtomMass s):0 < w s:= by
    rcases s with ⟨a,m,b,yz⟩
    exact hpos a m b yz (symmetricPathMass_support a m b yz hs)
  obtain ⟨α,u,hα,hα',hu,hu',hr⟩:=
    finite_sublaw_mixture Finset.univ w symmetricAtomMass
      (fun s _ => hw0 s) (fun s _ => symmetricPathMass_nonneg _ _ _ _)
      (fun s _ => hwpos s) hw1 symmetricAtomMass_total
  exact ⟨α,u,hα,hα',fun s => hu s (Finset.mem_univ s),hu',fun s => hr s (Finset.mem_univ s)⟩
end Green17
end
section
namespace Green17
lemma product_mixture_expansion {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w:A → ℝ) (α:ℝ) (hk:∀a,w a = α * v a + (1-α) * u a)
    (f:(I → A) → ℂ):
    (∑ x:I → A,(∏ i,(w (x i):ℂ)) * f x) =
      ∑ S ∈ (Finset.univ:Finset I).powerset,∑ x:I → A,
        ((∏ i ∈ S,(α * v (x i):ℝ)):ℂ) *
          ((∏ i ∈ (Finset.univ:Finset I) \ S,((1-α) * u (x i):ℝ)):ℂ) * f x:= by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hprod:
      (∏ i:I,(w (x i):ℂ)) =
        ∑ S ∈ (Finset.univ:Finset I).powerset,
          ((∏ i ∈ S,(α * v (x i):ℝ)):ℂ) *
            ((∏ i ∈ (Finset.univ:Finset I) \ S,((1-α) * u (x i):ℝ)):ℂ):= by
    push_cast
    simp only [hk,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    exact Finset.prod_add (fun i:I => (α:ℂ) * (v (x i):ℂ))
      (fun i:I => (1 - (α:ℂ)) * (u (x i):ℂ)) (Finset.univ:Finset I)
  rw [hprod,Finset.sum_mul]
lemma weighted_test_correlation_square_le {A:Type*} [Fintype A]
    (w:A → ℝ) (f g:A → ℂ)
    (hw0:∀a,0 ≤ w a) (hw1:∑ a,w a = 1)
    (hg:∀a,‖g a‖ ≤ 1):
    ‖∑ a,(w a:ℂ) * (f a * g a)‖^2 ≤ ∑ a,w a * ‖f a‖^2:= by
  have h:= norm_square_weighted_gram_le Finset.univ w f (fun a => star (g a)) (fun a _ => hw0 a)
  simp only [star_star,norm_star] at h
  have hg':(∑ a,w a * ‖g a‖^2) ≤ 1:= by
    calc
      _ ≤ ∑ a,w a:= Finset.sum_le_sum fun a _ => by
        have hh:= pow_le_pow_left₀ (norm_nonneg _) (hg a) 2
        simpa using mul_le_mul_of_nonneg_left hh (hw0 a)
      _ = 1:= hw1
  have hf0:0 ≤ ∑ a,w a * ‖f a‖^2:=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (sq_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_left hg' hf0).trans_eq (mul_one _))
def symAtomSwap (s:SymAtom):SymAtom:=
  (s.2.2.1,s.2.1,s.1,s.2.2.2)
lemma symAtomSwap_involutive:Function.Involutive symAtomSwap:= by
  rintro ⟨a,m,b,yz⟩
  rfl
lemma symmetricAtomMass_swap (s:SymAtom):
    symmetricAtomMass (symAtomSwap s) = symmetricAtomMass s:= by
  rcases s with ⟨a,m,b,yz⟩
  exact symmetricPathMass_swap b m a yz
def swapSymmetricWord {I:Type*} [DecidableEq I] (S:Finset I)
    (x:I → SymAtom) (i:I):=
  if i ∈ S then symAtomSwap (x i) else x i
lemma swapSymmetricWord_involutive {I:Type*} [DecidableEq I] (S:Finset I):
    Function.Involutive (swapSymmetricWord S):= by
  intro x
  funext i
  by_cases hi:i ∈ S
  · simpa [swapSymmetricWord,hi] using symAtomSwap_involutive (x i)
  · simp [swapSymmetricWord,hi]
lemma symmetric_product_swap_invariant {I:Type*}
    [Fintype I] [DecidableEq I] (S:Finset I)
    (f:(I → SymAtom) → ℂ):
    (∑ x:I → SymAtom,
      (∏ i,(symmetricAtomMass (x i):ℂ)) * f (swapSymmetricWord S x)) =
        ∑ x:I → SymAtom,(∏ i,(symmetricAtomMass (x i):ℂ)) * f x:= by
  let e:(I → SymAtom) ≃ (I → SymAtom):=
    (swapSymmetricWord_involutive S).toPerm _
  apply Fintype.sum_equiv e
  intro x
  change (∏ i,(symmetricAtomMass (x i):ℂ)) * f (swapSymmetricWord S x) =
    (∏ i,(symmetricAtomMass (swapSymmetricWord S x i):ℂ)) * f (swapSymmetricWord S x)
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi:i ∈ S <;> simp [swapSymmetricWord,hi,symmetricAtomMass_swap]
def swapSymmetricAverage {I:Type*} [Fintype I] [DecidableEq I]
    (f:(I → SymAtom) → ℂ) (x:I → SymAtom):ℂ:=
  (∑ S:Finset I,f (swapSymmetricWord S x)) / (Fintype.card (Finset I):ℂ)
lemma symmetric_product_swap_correlation_eq {I:Type*} [Fintype I] [DecidableEq I]
    (f g:(I → SymAtom) → ℂ)
    (hg:∀S x,g (swapSymmetricWord S x) = g x):
    (∑ x:I → SymAtom,(∏ i,(symmetricAtomMass (x i):ℂ)) * (f x * g x)) =
      ∑ x:I → SymAtom,
        (∏ i,(symmetricAtomMass (x i):ℂ)) * (swapSymmetricAverage f x * g x):= by
  classical
  let W:(I → SymAtom) → ℂ:= fun x => ∏ i,(symmetricAtomMass (x i):ℂ)
  let N:ℂ:= Fintype.card (Finset I)
  have hN:N ≠ 0:= by
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero:Fintype.card (Finset I) ≠ 0)
  have he (S:Finset I):
      (∑ x,W x * (f (swapSymmetricWord S x) * g x)) =
        ∑ x,W x * (f x * g x):= by
    simpa only [hg S] using
      symmetric_product_swap_invariant S (fun x => f x * g x)
  symm
  calc
    _ = (∑ x,∑ S:Finset I,W x * (f (swapSymmetricWord S x) * g x)) / N:= by
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      change W x * (((∑ S:Finset I,f (swapSymmetricWord S x)) / N) * g x) = _
      rw [div_eq_mul_inv]
      calc
        _ = ((∑ S:Finset I,f (swapSymmetricWord S x)) * (W x * g x)) * N⁻¹:= by ring
        _ = _:= by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro S _
          ring
    _ = _:= by
      rw [Finset.sum_comm]
      simp_rw [he]
      (simp [N,nsmul_eq_mul]; rfl)
lemma symmetric_product_swap_correlation_square_le {I:Type*} [Fintype I] [DecidableEq I]
    (f g:(I → SymAtom) → ℂ)
    (hg:∀S x,g (swapSymmetricWord S x) = g x) (hg1:∀x,‖g x‖ ≤ 1):
    ‖∑ x:I → SymAtom,(∏ i,(symmetricAtomMass (x i):ℂ)) * (f x * g x)‖^2 ≤
      ∑ x:I → SymAtom,
        (∏ i,symmetricAtomMass (x i)) * ‖swapSymmetricAverage f x‖^2:= by
  rw [symmetric_product_swap_correlation_eq f g hg]
  let W:(I → SymAtom) → ℝ:= fun x => ∏ i,symmetricAtomMass (x i)
  have h0 (x:I → SymAtom):0 ≤ W x:=
    Finset.prod_nonneg fun i _ => symmetricPathMass_nonneg _ _ _ _
  have h1:(∑ x,W x) = 1:= by
    dsimp [W]
    rw [← Fintype.prod_sum]
    simp [symmetricAtomMass_total]
  simpa only [W,Complex.ofReal_prod] using
    weighted_test_correlation_square_le W (swapSymmetricAverage f) g h0 h1 hg1
end Green17
end
section
namespace Green17
abbrev OuterPair:= Sym3 × Sym3
abbrev RetainedAtom:= Sym3 × (Triple Sym3 × Triple Sym3)
def outerAtomEquiv:SymAtom ≃ OuterPair × RetainedAtom where
  toFun:= fun s => ((s.1,s.2.2.1),(s.2.1,s.2.2.2))
  invFun:= fun s => (s.1.1,s.2.1,s.1.2,s.2.2)
def outerWordPair {I:Type*} (x:I → SymAtom):(I → Sym3) × (I → Sym3):=
  (fun i => (x i).1,fun i => (x i).2.2.1)
lemma outer_pair_marginal (a b:Sym3):
    (∑ r:RetainedAtom,symmetricAtomMass (outerAtomEquiv.symm ((a,b),r))) = (1:ℝ)/9:= by
  rw [Fintype.sum_prod_type]
  exact symmetricPathMass_sum_middle a b
lemma outer_pair_word_marginal {I:Type*} [Fintype I] [DecidableEq I]
    (f:((I → Sym3) × (I → Sym3)) → ℝ):
    (∑ x:I → SymAtom,(∏ i,symmetricAtomMass (x i)) * f (outerWordPair x)) =
      ∑ p:(I → Sym3) × (I → Sym3),((1:ℝ)/9)^(Fintype.card I) * f p:= by
  classical
  let e:(I → SymAtom) ≃ (I → OuterPair) × (I → RetainedAtom):=
    (Equiv.piCongrRight fun _:I => outerAtomEquiv).trans
      (Equiv.arrowProdEquivProdArrow I (fun _ => OuterPair) (fun _ => RetainedAtom))
  have first:
      (∑ x:I → SymAtom,(∏ i,symmetricAtomMass (x i)) * f (outerWordPair x)) =
        ∑ z:(I → OuterPair) × (I → RetainedAtom),
          (∏ i,symmetricAtomMass (outerAtomEquiv.symm (z.1 i,z.2 i))) *
            f (fun i => (z.1 i).1,fun i => (z.1 i).2):= by
    apply Fintype.sum_equiv e
    intro x
    rfl
  rw [first,Fintype.sum_prod_type]
  let e':= Equiv.arrowProdEquivProdArrow I (fun _ => Sym3) (fun _ => Sym3)
  apply Fintype.sum_equiv e'
  intro x
  change (∑ y:I → RetainedAtom,(∏ i,symmetricAtomMass (outerAtomEquiv.symm (x i,y i))) * f (e' x)) = _
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun i r => symmetricAtomMass (outerAtomEquiv.symm (x i,r)))]
  simp_rw [show∀z:OuterPair,
    (∑ r:RetainedAtom,symmetricAtomMass (outerAtomEquiv.symm (z,r))) = (1:ℝ)/9
    from fun z => outer_pair_marginal z.1 z.2]
  simp
lemma outerWordPair_swap {I:Type*} [DecidableEq I] (S:Finset I)
    (x:I → SymAtom):
    outerWordPair (swapSymmetricWord S x) = exchangePair S (outerWordPair x):= by
  apply Prod.ext <;> funext i <;> by_cases hi:i ∈ S <;>
    simp [outerWordPair,swapSymmetricWord,symAtomSwap,exchangePair,exchange,hi]
lemma swapSymmetricAverage_outer {I:Type*} [Fintype I] [DecidableEq I]
    (f:((I → Sym3) × (I → Sym3)) → ℂ) (x:I → SymAtom):
    swapSymmetricAverage (fun y => f (outerWordPair y)) x =
      swapAverage f (outerWordPair x):= by
  unfold swapSymmetricAverage swapAverage
  simp [outerWordPair_swap]
lemma symmetric_restricted_swap_square_le {I:Type*} [Fintype I] [DecidableEq I]
    (f:((I → Sym3) × (I → Sym3)) → ℂ) (g:(I → SymAtom) → ℂ)
    (hg:∀S x,g (swapSymmetricWord S x) = g x) (hg1:∀x,‖g x‖ ≤ 1):
    ‖∑ x:I → SymAtom,
      (∏ i,(symmetricAtomMass (x i):ℂ)) * (f (outerWordPair x) * g x)‖^2 ≤
      ∑ p:(I → Sym3) × (I → Sym3),
        ((1:ℝ)/9)^(Fintype.card I) * ‖swapAverage f p‖^2:= by
  have h:= symmetric_product_swap_correlation_square_le (fun x => f (outerWordPair x)) g hg hg1
  simp_rw [swapSymmetricAverage_outer] at h
  rw [outer_pair_word_marginal (fun p => ‖swapAverage f p‖^2)] at h
  exact h
end Green17
end
section
namespace Green17
lemma sum_fourth_le_sum_mul_sum_of_pointwise {J:Type*} (s:Finset J)
    (w a b c:J → ℝ) (hw:∀j ∈ s,0 ≤ w j)
    (hw1:∑ j ∈ s,w j = 1)
    (ha:∀j ∈ s,0 ≤ a j) (hb:∀j ∈ s,0 ≤ b j) (hc:∀j ∈ s,0 ≤ c j)
    (h:∀j ∈ s,a j ^ 4 ≤ b j * c j):
    (∑ j ∈ s,w j * a j) ^ 4 ≤
      (∑ j ∈ s,w j * b j) * (∑ j ∈ s,w j * c j):= by
  have hpoint (j) (hj:j ∈ s):a j ^ 2 ≤ √(b j) * √(c j):= by
    apply le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt (hb j hj),Real.sq_sqrt (hc j hj)]
    rw [← pow_mul]; exact h j hj
  have hm:= sum_sq_le_sum_mul_sum_of_pointwise s w a (fun j => √(b j))
    (fun j => √(c j)) hw ha (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) hpoint
  have hsqrt (x:J → ℝ) (hx:∀j ∈ s,0 ≤ x j):
      (∑ j ∈ s,w j * √(x j)) ^ 2 ≤ ∑ j ∈ s,w j * x j:= by
    have hx':= sum_sq_le_sum_mul_sum_of_pointwise s w (fun j => √(x j)) x (fun _ => 1)
      hw (fun _ _ => Real.sqrt_nonneg _) hx (fun _ _ => zero_le_one)
      (fun j hj => by rw [Real.sq_sqrt (hx j hj),mul_one])
    simpa only [mul_one,hw1] using hx'
  have hb':= hsqrt b hb
  have hc':= hsqrt c hc
  calc
    _ = ((∑ j ∈ s,w j * a j) ^ 2) ^ 2:= by ring
    _ ≤ ((∑ j ∈ s,w j * √(b j)) * (∑ j ∈ s,w j * √(c j))) ^ 2:=
      pow_le_pow_left₀ (sq_nonneg _) hm 2
    _ = _:= by rw [mul_pow]
    _ ≤ _:= mul_le_mul hb' hc' (sq_nonneg _)
      (Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (hb j hj)))
end Green17
end
section
namespace Green17
def symUniform {I:Type*}:I → Sym3 → ℝ:= fun _ _ => 1 / 3
lemma symUniform_nonneg {I:Type*} (i:I) (a:Sym3):
    0 ≤ symUniform i a:= by norm_num [symUniform]
lemma swapE_symUniform_eq {I:Type*} [Fintype I] [DecidableEq I]
    (f g:(I → Sym3) → ℂ):
    swapE symUniform f g =
      ∑ p:(I → Sym3) × (I → Sym3),
        ((1:ℝ)/9)^(Fintype.card I) *
          ‖swapAverage (fun q => f q.1 * g q.2) p‖^2:= by
  rw [swapE_eq_gram_sq]
  apply Finset.sum_congr rfl
  intro p _
  simp only [symUniform,Finset.prod_const,Finset.card_univ,← mul_pow]
  norm_num
lemma symmetric_restricted_fourth_le {I:Type*} [Fintype I] [DecidableEq I]
    (f₁ f₃:(I → Sym3) → ℂ) (g:(I → SymAtom) → ℂ)
    (hg:∀S x,g (swapSymmetricWord S x) = g x) (hg1:∀x,‖g x‖ ≤ 1):
    ‖∑ x:I → SymAtom,
      (∏ i,(symmetricAtomMass (x i):ℂ)) *
        ((f₁ (outerWordPair x).1 * f₃ (outerWordPair x).2) * g x)‖ ^ 4 ≤
      swapE symUniform f₁ f₁ * swapE symUniform f₃ f₃:= by
  have h:= symmetric_restricted_swap_square_le
    (fun p => f₁ p.1 * f₃ p.2) g hg hg1
  rw [← swapE_symUniform_eq f₁ f₃] at h
  calc
    _ = (_ ^ 2) ^ 2:= by ring
    _ ≤ swapE symUniform f₁ f₃ ^ 2:=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    _ ≤ _:= swapE_mixed_sq_le symUniform _ _ symUniform_nonneg
end Green17
end
section
namespace Green17
def mixtureMaskMass {I:Type*} [Fintype I] [DecidableEq I]
    (α:ℝ) (m:Finset I):ℝ:=
  α ^ m.card * (1-α) ^ ((Finset.univ:Finset I) \ m).card
lemma mixtureMaskMass_nonneg {I:Type*} [Fintype I] [DecidableEq I]
    (α:ℝ) (hα₀:0 ≤ α) (hα₁:α ≤ 1) (m:Finset I):
    0 ≤ mixtureMaskMass α m:=
  mul_nonneg (pow_nonneg hα₀ _) (pow_nonneg (sub_nonneg.mpr hα₁) _)
lemma all_masks_eq_powerset {I:Type*} [Fintype I] [DecidableEq I]:
    (Finset.univ:Finset (Finset I)) = (Finset.univ:Finset I).powerset:= by
  ext s
  simp
lemma mixtureMaskMass_total {I:Type*} [Fintype I] [DecidableEq I] (α:ℝ):
    (∑ m:Finset I,mixtureMaskMass α m) = 1:= by
  have h:= Finset.prod_add (fun _:I => α) (fun _:I => 1-α) (Finset.univ:Finset I)
  have hα:α + (1-α) = 1:= by ring
  simp only [hα,Finset.prod_const_one,Finset.prod_const] at h
  rw [all_masks_eq_powerset]
  exact h.symm
lemma mixture_outsideWeight_eq {I A:Type*} [Fintype I] [DecidableEq I]
    (m:Finset I) (u:A → ℝ) (x:I → A):
    (∏ i ∈ (Finset.univ:Finset I) \ m,u (x i)) =
      outsideWeight m (fun _ => u) (maskWords m x).2:= by
  exact Finset.prod_subtype _ (fun i => by simp) _
lemma product_mixture_restrict_exact {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w:A → ℝ) (α:ℝ) (hk:∀a,w a = α * v a + (1-α) * u a)
    (f:(I → A) → ℂ):
    (∑ x:I → A,(∏ i,(w (x i):ℂ)) * f x) =
      ∑ m:Finset I,(mixtureMaskMass α m:ℂ) *
        ∑ b:{i:I // i ∉ m} → A,(outsideWeight m (fun _ => u) b:ℂ) *
          ∑ a:↥m → A,(maskWeight m (fun _ => v) a:ℂ) *
            f ((maskWords m).symm (a,b)):= by
  rw [product_mixture_expansion v u w α hk f,all_masks_eq_powerset]
  apply Finset.sum_congr rfl
  intro m _
  let e:= (maskWords (S:= A) m).trans (Equiv.prodComm _ _)
  have hm (x:I → A):
      (∏ i ∈ m,v (x i)) = maskWeight m (fun _ => v) (maskWords m x).1:=
    (Finset.prod_coe_sort m fun i => v (x i)).symm
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun ba:({i:I // i ∉ m} → A) × (↥m → A) =>
    (mixtureMaskMass α m:ℂ) * ((outsideWeight m (fun _ => u) ba.1:ℂ) *
      ((maskWeight m (fun _ => v) ba.2:ℂ) * f ((maskWords m).symm (ba.2,ba.1)))))]
  apply Fintype.sum_equiv e
  intro x
  simp only [Finset.prod_mul_distrib,Finset.prod_const,← Complex.ofReal_prod,hm,mixture_outsideWeight_eq,
    mixtureMaskMass,Complex.ofReal_mul,Complex.ofReal_pow,e,Equiv.trans_apply,
    Equiv.prodComm_apply,Prod.swap,Prod.mk.eta,Equiv.symm_apply_apply]
  ring
abbrev MixtureIndex (I A:Type*) [DecidableEq I]:=
  Σ m:Finset I,{i:I // i ∉ m} → A
def mixtureIndexMass {I A:Type*} [Fintype I] [DecidableEq I]
    (α:ℝ) (u:A → ℝ) (b:MixtureIndex I A):ℝ:=
  mixtureMaskMass α b.1 * outsideWeight b.1 (fun _ => u) b.2
lemma mixtureIndexMass_nonneg {I A:Type*} [Fintype I] [DecidableEq I]
    (α:ℝ) (u:A → ℝ) (hα₀:0 ≤ α) (hα₁:α ≤ 1) (hu:∀a,0 ≤ u a)
    (b:MixtureIndex I A):0 ≤ mixtureIndexMass α u b:=
  mul_nonneg (mixtureMaskMass_nonneg α hα₀ hα₁ b.1)
    (Finset.prod_nonneg fun _ _ => hu _)
lemma mixtureIndexMass_total {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (α:ℝ) (u:A → ℝ) (hu:∑ a,u a = 1):
    (∑ b:MixtureIndex I A,mixtureIndexMass α u b) = 1:= by
  have hword (m:Finset I):
      (∑ b:{i:I // i ∉ m} → A,outsideWeight m (fun _ => u) b) = 1:= by
    unfold outsideWeight
    rw [← Fintype.prod_sum]
    simp [hu]
  rw [Fintype.sum_sigma]
  simp only [mixtureIndexMass,← Finset.mul_sum,hword,mul_one,mixtureMaskMass_total]
lemma product_mixture_restrict_sigma {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w:A → ℝ) (α:ℝ) (hk:∀a,w a = α * v a + (1-α) * u a)
    (f:(I → A) → ℂ):
    (∑ x:I → A,(∏ i,(w (x i):ℂ)) * f x) =
      ∑ b:MixtureIndex I A,(mixtureIndexMass α u b:ℂ) *
        ∑ a:↥b.1 → A,(maskWeight b.1 (fun _ => v) a:ℂ) *
          f ((maskWords b.1).symm (a,b.2)):= by
  rw [product_mixture_restrict_exact v u w α hk f,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mixtureIndexMass,Complex.ofReal_mul,mul_assoc]
lemma ternary_mixture_correlation_fourth_le {I:Type*} [Fintype I] [DecidableEq I]
    (u w:SymAtom → ℝ) (α:ℝ)
    (hk:∀a,w a = α * symmetricAtomMass a + (1-α) * u a)
    (hα₀:0 ≤ α) (hα₁:α ≤ 1) (hu:∀a,0 ≤ u a) (hu₁:∑ a,u a = 1)
    (f:(I → SymAtom) → ℂ)
    (f₁ f₃:(b:MixtureIndex I SymAtom) → (↥b.1 → Sym3) → ℂ)
    (g:(b:MixtureIndex I SymAtom) → (↥b.1 → SymAtom) → ℂ)
    (hg:∀b S x,g b (swapSymmetricWord S x) = g b x) (hg₁:∀b x,‖g b x‖ ≤ 1)
    (hf:∀b a,f ((maskWords b.1).symm (a,b.2)) =
      (f₁ b (outerWordPair a).1 * f₃ b (outerWordPair a).2) * g b a):
    ‖∑ x:I → SymAtom,(∏ i,(w (x i):ℂ)) * f x‖ ^ 4 ≤
      (∑ b,mixtureIndexMass α u b * swapE symUniform (f₁ b) (f₁ b)) *
      (∑ b,mixtureIndexMass α u b * swapE symUniform (f₃ b) (f₃ b)):= by
  rw [product_mixture_restrict_sigma _ _ _ α hk f]
  let Q:= mixtureIndexMass (I:= I) α u
  let B (b:MixtureIndex I SymAtom):= swapE symUniform (f₁ b) (f₁ b)
  let C (b:MixtureIndex I SymAtom):= swapE symUniform (f₃ b) (f₃ b)
  let z (b:MixtureIndex I SymAtom):=
    ∑ a:↥b.1 → SymAtom,(maskWeight b.1 (fun _ => symmetricAtomMass) a:ℂ) *
      f ((maskWords b.1).symm (a,b.2))
  have hQ:∀b,0 ≤ Q b:= mixtureIndexMass_nonneg α u hα₀ hα₁ hu
  have hz (b):‖z b‖ ^ 4 ≤ B b * C b:= by
    dsimp [z,B,C]
    simp_rw [hf,maskWeight,Complex.ofReal_prod]
    exact symmetric_restricted_fourth_le (f₁ b) (f₃ b) (g b) (hg b) (hg₁ b)
  have hn:‖∑ b,(Q b:ℂ) * z b‖ ≤ ∑ b,Q b * ‖z b‖:= by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun b _ => by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hQ b)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans
    (sum_fourth_le_sum_mul_sum_of_pointwise Finset.univ Q (fun b => ‖z b‖) B C
      (fun b _ => hQ b) (mixtureIndexMass_total α u hu₁) (fun b _ => norm_nonneg _)
      (fun b _ => swapE_nonneg _ _ _ symUniform_nonneg)
      (fun b _ => swapE_nonneg _ _ _ symUniform_nonneg) (fun b _ => hz b))
end Green17
end
section
namespace Green17
def restrictRole {I A:Type*} [DecidableEq I]
    (b:MixtureIndex I SymAtom) (role:SymAtom → A)
    (f:(I → A) → ℂ) (a:↥b.1 → A):ℂ:=
  f (fun i => if hi:i ∈ b.1 then a ⟨i,hi⟩ else role (b.2 ⟨i,hi⟩))
lemma restrictRole_map {I A:Type*} [DecidableEq I]
    (b:MixtureIndex I SymAtom) (role:SymAtom → A)
    (f:(I → A) → ℂ) (a:↥b.1 → SymAtom):
    restrictRole b role f (fun i => role (a i)) =
      f (fun i => role (((maskWords b.1).symm (a,b.2)) i)):= by
  unfold restrictRole
  congr 1
  funext i
  by_cases h:i ∈ b.1 <;> simp [maskWords,h]
def roleMiddle (a:SymAtom):= a.2.1
def roleEndY (a:SymAtom):= a.2.2.2.1
def roleEndZ (a:SymAtom):= a.2.2.2.2
lemma invariant_role_word {I A:Type*} [DecidableEq I]
    (role:SymAtom → A) (hrole:∀s,role (symAtomSwap s) = role s)
    (S:Finset I) (x:I → SymAtom):
    (fun i => role (swapSymmetricWord S x i)) = fun i => role (x i):= by
  funext i
  by_cases hi:i ∈ S <;> simp [swapSymmetricWord,hi,hrole]
lemma ternary_role_correlation_fourth_le {I:Type*} [Fintype I] [DecidableEq I]
    (u w:SymAtom → ℝ) (α:ℝ)
    (hk:∀a,w a = α * symmetricAtomMass a + (1-α) * u a)
    (hα₀:0 ≤ α) (hα₁:α ≤ 1) (hu:∀a,0 ≤ u a) (hu₁:∑ a,u a = 1)
    (f:(I → Sym3) → ℂ) (g h:(I → Triple Sym3) → ℂ)
    (hf:∀x,‖f x‖ ≤ 1) (hg:∀x,‖g x‖ ≤ 1) (hh:∀x,‖h x‖ ≤ 1):
    ‖∑ x:I → SymAtom,(∏ i,(w (x i):ℂ)) *
      ((f (outerWordPair x).1 * f (outerWordPair x).2) *
        (star (f (fun i => roleMiddle (x i))) *
          g (fun i => roleEndY (x i)) * h (fun i => roleEndZ (x i))))‖ ^ 4 ≤
      (∑ b,mixtureIndexMass α u b * swapE symUniform
        (restrictRole b Prod.fst f) (restrictRole b Prod.fst f)) *
      (∑ b,mixtureIndexMass α u b * swapE symUniform
        (restrictRole b (fun s => s.2.2.1) f) (restrictRole b (fun s => s.2.2.1) f)):= by
  let f₁ (b:MixtureIndex I SymAtom):= restrictRole b Prod.fst f
  let f₃ (b:MixtureIndex I SymAtom):= restrictRole b (fun s => s.2.2.1) f
  let k (b:MixtureIndex I SymAtom) (a:↥b.1 → SymAtom):=
    star (restrictRole b roleMiddle f (fun i => roleMiddle (a i))) *
      restrictRole b roleEndY g (fun i => roleEndY (a i)) *
      restrictRole b roleEndZ h (fun i => roleEndZ (a i))
  refine ternary_mixture_correlation_fourth_le u w α hk hα₀ hα₁ hu hu₁ _ f₁ f₃ k ?_ ?_ ?_
  · intro b S x
    unfold k
    rw [invariant_role_word roleMiddle (fun _ => rfl),invariant_role_word roleEndY (fun _ => rfl),
      invariant_role_word roleEndZ (fun _ => rfl)]
  · intro b x
    simp only [k,norm_mul,norm_star,restrictRole]
    calc
      _ ≤ 1 * 1 * 1:= mul_le_mul (mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one)
        (hh _) (norm_nonneg _) (by norm_num)
      _ = 1:= by norm_num
  · intro b a
    simp only [k,f₁,f₃,outerWordPair,restrictRole_map]
end Green17
end
section
namespace Green17
def ternaryBaseMass (y x z:Sym3):ℝ:=
  if ternaryAtomSupport x y z then 1/6 else 0
lemma ternaryBaseMass_nonneg (y x z:Sym3):
    0 ≤ ternaryBaseMass y x z:= by
  unfold ternaryBaseMass
  split <;> norm_num
lemma ternaryBaseMass_pos (y x z:Sym3):
    0 < ternaryBaseMass y x z ↔ ternaryAtomSupport x y z:= by
  unfold ternaryBaseMass
  split <;> simp_all
lemma ternaryBaseMass_total:(∑ y:Sym3,∑ x:Sym3,∑ z:Sym3,ternaryBaseMass y x z) = 1:= by
  norm_num +decide [Fin.sum_univ_succ,ternaryBaseMass,ternaryAtomSupport]
def ternaryPathMassOne (z x:Sym3) (y:Triple Sym3):ℝ:=
  canonicalPathMass ternaryBaseMass y x z
def ternaryPathMassTwo (x:Sym3) (y z:Triple Sym3):ℝ:=
  canonicalPathMass ternaryPathMassOne z x y
def ternaryPathMassThree (s:SymAtom):ℝ:=
  canonicalPathMass ternaryPathMassTwo (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2
lemma ternaryPathMassOne_nonneg (z x:Sym3) (y:Triple Sym3):
    0 ≤ ternaryPathMassOne z x y:=
  canonicalPathMass_nonneg _ ternaryBaseMass_nonneg _ _ _
lemma ternaryPathMassTwo_nonneg (x:Sym3) (y z:Triple Sym3):
    0 ≤ ternaryPathMassTwo x y z:=
  canonicalPathMass_nonneg _ ternaryPathMassOne_nonneg _ _ _
lemma ternaryPathMassThree_nonneg (s:SymAtom):
    0 ≤ ternaryPathMassThree s:=
  canonicalPathMass_nonneg _ ternaryPathMassTwo_nonneg _ _ _
lemma ternaryPathMassOne_pos (z x:Sym3) (y:Triple Sym3):
    0 < ternaryPathMassOne z x y ↔ firstPath x y z:= by
  unfold ternaryPathMassOne firstPath
  rw [canonicalPathMass_pos_iff _ ternaryBaseMass_nonneg]
  simp only [path3,ternaryBaseMass_pos]
lemma ternaryPathMassTwo_pos (x:Sym3) (y z:Triple Sym3):
    0 < ternaryPathMassTwo x y z ↔ secondPath x y z:= by
  unfold ternaryPathMassTwo secondPath
  rw [canonicalPathMass_pos_iff _ ternaryPathMassOne_nonneg]
  simp only [path3,ternaryPathMassOne_pos]
lemma ternaryPathMassThree_pos (a m b:Sym3) (yz:Triple Sym3 × Triple Sym3):
    0 < ternaryPathMassThree (a,m,b,yz) ↔
      path3 secondPath (a,m,b) yz.1 yz.2:= by
  unfold ternaryPathMassThree
  rw [canonicalPathMass_pos_iff _ ternaryPathMassTwo_nonneg]
  simp only [path3,ternaryPathMassTwo_pos]
lemma ternaryPathMassOne_total:
    (∑ z:Sym3,∑ x:Sym3,∑ y:Triple Sym3,ternaryPathMassOne z x y) = 1:= by
  unfold ternaryPathMassOne
  rw [Finset.sum_comm]
  simp_rw [show∀x:Sym3,(∑ z:Sym3,∑ y:Triple Sym3,canonicalPathMass ternaryBaseMass y x z) =
      ∑ y:Triple Sym3,∑ z:Sym3,canonicalPathMass ternaryBaseMass y x z from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm,canonicalPathMass_total _ ternaryBaseMass_nonneg,ternaryBaseMass_total]
lemma ternaryPathMassTwo_total:
    (∑ x:Sym3,∑ y:Triple Sym3,∑ z:Triple Sym3,ternaryPathMassTwo x y z) = 1:= by
  unfold ternaryPathMassTwo
  simp_rw [show∀x:Sym3,(∑ y:Triple Sym3,∑ z:Triple Sym3,canonicalPathMass ternaryPathMassOne z x y) =
      ∑ z:Triple Sym3,∑ y:Triple Sym3,canonicalPathMass ternaryPathMassOne z x y from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm,canonicalPathMass_total _ ternaryPathMassOne_nonneg,ternaryPathMassOne_total]
lemma ternaryPathMassThree_total:(∑ s:SymAtom,ternaryPathMassThree s) = 1:= by
  have hh:= canonicalPathMass_total ternaryPathMassTwo ternaryPathMassTwo_nonneg
  rw [ternaryPathMassTwo_total] at hh
  simp only [Fintype.sum_prod_type,Triple] at hh
  simpa only [ternaryPathMassThree,SymAtom,Fintype.sum_prod_type,Triple] using hh
lemma concrete_third_path_mixture:
∃(α:ℝ) (u:SymAtom → ℝ),0 < α ∧ α < 1 ∧ (∀s,0 ≤ u s) ∧
      (∑ s,u s) = 1 ∧∀s,
        ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s:=
  actual_path_admits_symmetric_mixture ternaryPathMassThree ternaryPathMassThree_nonneg
    ternaryPathMassThree_total (fun a m b yz => (ternaryPathMassThree_pos a m b yz).mpr)
lemma ternaryBaseMass_left_uniform (a:Sym3):leftMass ternaryBaseMass a = 1/3:= by
  fin_cases a <;> norm_num +decide [leftMass,Fin.sum_univ_succ,ternaryBaseMass,ternaryAtomSupport]
lemma ternaryPathMassOne_left_uniform (a:Sym3):leftMass ternaryPathMassOne a = 1/3:= by
  calc
    _ = leftMass (canonicalPathMass ternaryBaseMass) a:= by
      unfold leftMass ternaryPathMassOne
      exact Finset.sum_comm
    _ = _:= (leftMass_canonicalPathMass _ ternaryBaseMass_nonneg a).trans
      (ternaryBaseMass_left_uniform a)
lemma ternaryPathMassTwo_left_uniform (a:Sym3):
    (∑ z:Triple Sym3,∑ y:Triple Sym3,ternaryPathMassTwo a y z) = 1/3:=
  (leftMass_canonicalPathMass _ ternaryPathMassOne_nonneg a).trans
    (ternaryPathMassOne_left_uniform a)
lemma ternaryPathMassThree_first_uniform (a:Sym3):
    (∑ m:Sym3,∑ b:Sym3,∑ yz:Triple Sym3 × Triple Sym3,ternaryPathMassThree (a,m,b,yz)) = 1/3:= by
  let K:= canonicalPathMass ternaryPathMassTwo
  calc
    _ = ∑ m:Sym3,∑ b:Sym3,∑ y:Triple Sym3,∑ z:Triple Sym3,K (a,m,b) y z:= by
      simp only [ternaryPathMassThree,Fintype.sum_prod_type,K]
    _ = ∑ m:Sym3,∑ y:Triple Sym3,∑ b:Sym3,∑ z:Triple Sym3,K (a,m,b) y z:=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y:Triple Sym3,∑ m:Sym3,∑ b:Sym3,∑ z:Triple Sym3,K (a,m,b) y z:=
      Finset.sum_comm
    _ = ∑ y:Triple Sym3,∑ z:Triple Sym3,ternaryPathMassTwo a y z:=
      Finset.sum_congr rfl fun y _ =>
        path3Mass_first_pair_marginal _ _ _ ternaryPathMassTwo_nonneg (fun _ => rfl) (fun _ => rfl) a y
    _ = _:= Finset.sum_comm.trans (ternaryPathMassTwo_left_uniform a)
lemma ternaryPathMassThree_last_uniform (b:Sym3):
    (∑ m:Sym3,∑ a:Sym3,∑ yz:Triple Sym3 × Triple Sym3,ternaryPathMassThree (a,m,b,yz)) = 1/3:= by
  let K:= canonicalPathMass ternaryPathMassTwo
  calc
    _ = ∑ m:Sym3,∑ a:Sym3,∑ y:Triple Sym3,∑ z:Triple Sym3,K (a,m,b) y z:= by
      simp only [ternaryPathMassThree,Fintype.sum_prod_type,K]
    _ = ∑ m:Sym3,∑ a:Sym3,∑ z:Triple Sym3,∑ y:Triple Sym3,K (a,m,b) y z:=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m:Sym3,∑ z:Triple Sym3,∑ a:Sym3,∑ y:Triple Sym3,K (a,m,b) y z:=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z:Triple Sym3,∑ m:Sym3,∑ a:Sym3,∑ y:Triple Sym3,K (a,m,b) y z:=
      Finset.sum_comm
    _ = ∑ z:Triple Sym3,∑ y:Triple Sym3,ternaryPathMassTwo b y z:=
      Finset.sum_congr rfl fun z _ =>
        path3Mass_last_pair_marginal _ _ _ ternaryPathMassTwo_nonneg (fun _ => rfl) (fun _ => rfl) b z
    _ = _:= ternaryPathMassTwo_left_uniform b
lemma symmetricAtomMass_first_uniform (a:Sym3):
    (∑ m:Sym3,∑ b:Sym3,∑ yz:Triple Sym3 × Triple Sym3,symmetricAtomMass (a,m,b,yz)) = 1/3:= by
  rw [Finset.sum_comm]
  simp_rw [show∀b:Sym3,
    (∑ m:Sym3,∑ yz:Triple Sym3 × Triple Sym3,symmetricAtomMass (a,m,b,yz)) = (1:ℝ)/9
    from fun b => symmetricPathMass_sum_middle a b]
  norm_num [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
lemma symmetricAtomMass_last_uniform (b:Sym3):
    (∑ m:Sym3,∑ a:Sym3,∑ yz:Triple Sym3 × Triple Sym3,symmetricAtomMass (a,m,b,yz)) = 1/3:= by
  rw [Finset.sum_comm]
  simp_rw [show∀a:Sym3,
    (∑ m:Sym3,∑ yz:Triple Sym3 × Triple Sym3,symmetricAtomMass (a,m,b,yz)) = (1:ℝ)/9
    from fun a => symmetricPathMass_sum_middle a b]
  norm_num [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
lemma residual_first_uniform (α:ℝ) (u:SymAtom → ℝ) (hα:α < 1)
    (hk:∀s,ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (a:Sym3):
    (∑ m:Sym3,∑ b:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz)) = 1/3:= by
  have h:= ternaryPathMassThree_first_uniform a
  simp_rw [hk,Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [symmetricAtomMass_first_uniform] at h
  have eq0:(1-α) *
      ((∑ m:Sym3,∑ b:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz))-1/3) = 0:= by
    linarith [show (1-α) *
      ((∑ m:Sym3,∑ b:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz))-1/3) =
      α*(1/3) + (1-α)*(∑ m:Sym3,∑ b:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz)) - 1/3
      by ring]
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hα.ne') eq0)
lemma residual_last_uniform (α:ℝ) (u:SymAtom → ℝ) (hα:α < 1)
    (hk:∀s,ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (b:Sym3):
    (∑ m:Sym3,∑ a:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz)) = 1/3:= by
  have h:= ternaryPathMassThree_last_uniform b
  simp_rw [hk,Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [symmetricAtomMass_last_uniform] at h
  have eq0:(1-α) *
      ((∑ m:Sym3,∑ a:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz))-1/3) = 0:= by
    linarith [show (1-α) *
      ((∑ m:Sym3,∑ a:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz))-1/3) =
      α*(1/3) + (1-α)*(∑ m:Sym3,∑ a:Sym3,∑ yz:Triple Sym3 × Triple Sym3,u (a,m,b,yz)) - 1/3
      by ring]
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hα.ne') eq0)
end Green17
end
section
namespace Green17
lemma product_word_role_marginal {I A B:Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] [DecidableEq B]
    (w:I → A → ℝ) (role:A → B) (F:(I → B) → ℝ):
    (∑ x:I → A,(∏ i,w i (x i)) * F (fun i => role (x i))) =
      ∑ y:I → B,(∏ i,∑ a:A,if role a = y i then w i a else 0) * F y:= by
  classical
  let g (i:I) (a:A) (b:B):= if role a = b then w i a else 0
  calc
    _ = ∑ x:I → A,∑ y:I → B,(∏ i,g i (x i) (y i)) * F y:= by
      apply Finset.sum_congr rfl
      intro x _
      symm
      rw [Finset.sum_eq_single (fun i => role (x i))]
      · simp [g]
      · intro y _ hy
        obtain ⟨i,hi⟩:∃i,role (x i) ≠ y i:= by
          by_contra h
          push Not at h
          exact hy (funext fun i => (h i).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show g i (x i) (y i) = 0 by simp [g,hi]),zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    _ = ∑ y:I → B,∑ x:I → A,(∏ i,g i (x i) (y i)) * F y:= Finset.sum_comm
    _ = _:= by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul,← Fintype.prod_sum (fun i a => g i a (y i))]
lemma residual_first_role_indicator (α:ℝ) (u:SymAtom → ℝ) (hα:α < 1)
    (hk:∀s,ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (a:Sym3):
    (∑ s:SymAtom,if s.1 = a then u s else 0) = 1/3:= by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp only [ite_true,Fintype.sum_prod_type]
    simpa only [Fintype.sum_prod_type] using residual_first_uniform α u hα hk a
  · intro b _ hb
    simp [hb]
  · simp
def promoteLast:SymAtom ≃
    Sym3 × (Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)) where
  toFun s:= (s.2.2.1,s.2.1,s.1,s.2.2.2)
  invFun s:= (s.2.2.1,s.2.1,s.1,s.2.2.2)
lemma residual_last_role_indicator (α:ℝ) (u:SymAtom → ℝ) (hα:α < 1)
    (hk:∀s,ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (b:Sym3):
    (∑ s:SymAtom,if s.2.2.1 = b then u s else 0) = 1/3:= by
  calc
    _ = ∑ s:Sym3 × (Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)),
          if s.1 = b then u (promoteLast.symm s) else 0:= by
      apply Fintype.sum_equiv promoteLast
      intro s
      rw [Equiv.symm_apply_apply]
      rfl
    _ = _:= by
      rw [Fintype.sum_prod_type,Finset.sum_eq_single b]
      · simp only [ite_true,Fintype.sum_prod_type,promoteLast,Equiv.symm_mk,
          Equiv.coe_fn_mk]
        simpa only [Fintype.sum_prod_type] using residual_last_uniform α u hα hk b
      · intro a _ ha
        simp [ha]
      · simp
def freezeOutside {I S:Type*} [DecidableEq I] (m:Finset I) (f:(I → S) → ℂ)
    (y:{i:I // i ∉ m} → S) (x:↥m → S):ℂ:=
  f ((maskWords m).symm (x,y))
def uniformRestrictionSwapMean {I:Type*} [Fintype I] [DecidableEq I]
    (α:ℝ) (f:(I → Sym3) → ℂ):ℝ:=
  ∑ m:Finset I,mixtureMaskMass α m *
    ∑ y:{i:I // i ∉ m} → Sym3,outsideWeight m symUniform y *
      swapE symUniform (freezeOutside m f y) (freezeOutside m f y)
lemma mixture_role_swap_mean_eq {I:Type*} [Fintype I] [DecidableEq I]
    (α:ℝ) (u:SymAtom → ℝ) (role:SymAtom → Sym3)
    (hmarg:∀a,(∑ s:SymAtom,if role s = a then u s else 0) = 1/3)
    (f:(I → Sym3) → ℂ):
    (∑ b:MixtureIndex I SymAtom,
      mixtureIndexMass α u b * swapE symUniform (restrictRole b role f) (restrictRole b role f)) =
      uniformRestrictionSwapMean α f:= by
  unfold uniformRestrictionSwapMean
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  simp only [mixtureIndexMass,mul_assoc,← Finset.mul_sum]
  congr 1
  let F (p:{i:I // i ∉ m} → Sym3):=
    swapE symUniform (freezeOutside m f p) (freezeOutside m f p)
  have hrole (y:{i:I // i ∉ m} → SymAtom):
      restrictRole ⟨m,y⟩ role f = freezeOutside m f (fun i => role (y i)):= rfl
  simp_rw [hrole]
  change (∑ y:{i:I // i ∉ m} → SymAtom,
    (∏ i,u (y i)) * F (fun i => role (y i))) =
      ∑ y,(outsideWeight m symUniform y) * F y
  rw [product_word_role_marginal]
  simp only [hmarg,outsideWeight,symUniform]
lemma concrete_ternary_postpath_correlation_bound:
∃α:ℝ,0 < α ∧ α < 1 ∧
∀{I:Type} [Fintype I] [DecidableEq I]
        (f:(I → Sym3) → ℂ) (g h:(I → Triple Sym3) → ℂ),
      (∀x,‖f x‖ ≤ 1) → (∀x,‖g x‖ ≤ 1) → (∀x,‖h x‖ ≤ 1) →
      ‖∑ x:I → SymAtom,(∏ i,(ternaryPathMassThree (x i):ℂ)) *
        ((f (outerWordPair x).1 * f (outerWordPair x).2) *
          (star (f (fun i => roleMiddle (x i))) *
            g (fun i => roleEndY (x i)) * h (fun i => roleEndZ (x i))))‖ ^ 4 ≤
      uniformRestrictionSwapMean α f ^ 2:= by
  obtain ⟨α,u,hα,hα',hu,hu',hk⟩:= concrete_third_path_mixture
  refine ⟨α,hα,hα',?_⟩
  intro I _ _ f g h hf hg hh
  have H:= ternary_role_correlation_fourth_le u ternaryPathMassThree α hk hα.le hα'.le hu hu'
    f g h hf hg hh
  rw [mixture_role_swap_mean_eq α u Prod.fst (residual_first_role_indicator α u hα' hk) f,
    mixture_role_swap_mean_eq α u (fun s => s.2.2.1) (residual_last_role_indicator α u hα' hk) f] at H
  simpa only [pow_two] using H
end Green17
end
section
namespace Green17
def tensorCorr {I L X Y:Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (f:(I → L) → ℂ) (g:(I → X) → ℂ) (h:(I → Y) → ℂ):ℂ:=
  ∑ x,∑ y,∑ l,(atomMass (fun _:I => w) l x y:ℂ) * (f l * g x * h y)
lemma tensorCorr_swap_right {I L X Y:Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (f:(I → L) → ℂ) (g:(I → X) → ℂ) (h:(I → Y) → ℂ):
    tensorCorr w f g h = tensorCorr (fun y x l => w l x y) h g f:= by
  unfold tensorCorr
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro y _
  simp only [atomMass]
  ring
lemma tensorCorr_swap_left {I L X Y:Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (f:(I → L) → ℂ) (g:(I → X) → ℂ) (h:(I → Y) → ℂ):
    tensorCorr w f g h = tensorCorr (fun x l y => w l x y) g f h:= by
  unfold tensorCorr
  calc
    _ = ∑ x,∑ l,∑ y,(atomMass (fun _:I => w) l x y:ℂ) * (f l * g x * h y):=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l,∑ x,∑ y,(atomMass (fun _:I => w) l x y:ℂ) * (f l * g x * h y):=
      Finset.sum_comm
    _ = _:= by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      simp only [atomMass]
      ring
lemma tensorCorr_path_transfer {I L X Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (hw:∀a x y,0 ≤ w a x y)
    (ht:(∑ a,∑ x,∑ y,w a x y) = 1)
    (f:(I → L) → ℂ) (g:(I → X) → ℂ) (h:(I → Y) → ℂ)
    (hf:∀x,‖f x‖ ≤ 1) (hg:∀x,‖g x‖ ≤ 1) (hh:∀x,‖h x‖ ≤ 1):
∃h':(I → Y) → ℂ,(∀y,‖h' y‖ ≤ 1) ∧
      ‖tensorCorr w f g h‖ ^ 4 ≤
        ‖tensorCorr (canonicalPathMass w) (pathWordTest f) g h'‖:=
  productPath_correlation (fun _:I => w) (fun _ => hw) (fun _ => ht) f g h hf hg hh
private theorem first_ternary_rotate {I:Type*} [Fintype I] [DecidableEq I]
    (f h:(I → Sym3) → ℂ) (g:(I → Triple Sym3) → ℂ):
    tensorCorr (canonicalPathMass ternaryBaseMass) g f h =
      tensorCorr ternaryPathMassOne h f g:=
  tensorCorr_swap_right (canonicalPathMass ternaryBaseMass) g f h
lemma tensorCorr_swap_endpoints {I L X Y:Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w:L → X → Y → ℝ) (f:(I → L) → ℂ) (g:(I → X) → ℂ) (h:(I → Y) → ℂ):
    tensorCorr w f g h = tensorCorr (fun l y x => w l x y) f h g:= by
  unfold tensorCorr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro l _
  simp only [atomMass]
  ring
private theorem second_ternary_rotate {I:Type*} [Fintype I] [DecidableEq I]
    (f:(I → Sym3) → ℂ) (g h:(I → Triple Sym3) → ℂ):
    tensorCorr (canonicalPathMass ternaryPathMassOne) h f g =
      tensorCorr ternaryPathMassTwo f g h:= by
  calc
    _ = tensorCorr (fun x z y => canonicalPathMass ternaryPathMassOne z x y) f h g:=
      tensorCorr_swap_left (canonicalPathMass ternaryPathMassOne) h f g
    _ = _:= tensorCorr_swap_endpoints (fun x z y => canonicalPathMass ternaryPathMassOne z x y) f h g
set_option maxHeartbeats 400000 in
lemma ternary_three_path_transfer {I:Type*} [Fintype I] [DecidableEq I]
    (f g h:(I → Sym3) → ℂ) (hf:∀x,‖f x‖ ≤ 1)
    (hg:∀x,‖g x‖ ≤ 1) (hh:∀x,‖h x‖ ≤ 1):
∃g' h':(I → Triple Sym3) → ℂ,(∀x,‖g' x‖ ≤ 1) ∧ (∀x,‖h' x‖ ≤ 1) ∧
      ‖tensorCorr ternaryBaseMass g f h‖ ^ 64 ≤
        ‖tensorCorr (canonicalPathMass ternaryPathMassTwo) (pathWordTest f) g' h'‖:= by
  obtain ⟨h₁,hh₁,H₁⟩:= tensorCorr_path_transfer (I:= I) (L:= Sym3) (X:= Sym3) (Y:= Sym3)
    ternaryBaseMass ternaryBaseMass_nonneg ternaryBaseMass_total g f h hg hf hh
  rw [first_ternary_rotate f h₁ (pathWordTest g)] at H₁
  obtain ⟨g₂,hg₂,H₂⟩:= tensorCorr_path_transfer (I:= I) (L:= Sym3) (X:= Sym3) (Y:= Triple Sym3)
    ternaryPathMassOne ternaryPathMassOne_nonneg ternaryPathMassOne_total
    h₁ f (pathWordTest g) hh₁ hf (pathWordTest_bounded g hg)
  rw [second_ternary_rotate f g₂ (pathWordTest h₁)] at H₂
  obtain ⟨g₃,hg₃,H₃⟩:= tensorCorr_path_transfer (I:= I) (L:= Sym3) (X:= Triple Sym3) (Y:= Triple Sym3)
    ternaryPathMassTwo ternaryPathMassTwo_nonneg ternaryPathMassTwo_total
    f g₂ (pathWordTest h₁) hf hg₂ (pathWordTest_bounded h₁ hh₁)
  refine ⟨g₂,g₃,hg₂,hg₃,?_⟩
  have H₁₂:= (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 4) H₁ 4).trans H₂
  calc
    _ = ((‖tensorCorr ternaryBaseMass g f h‖ ^ 4) ^ 4) ^ 4:= by simp only [← pow_mul]
    _ ≤ ‖tensorCorr ternaryPathMassTwo f g₂ (pathWordTest h₁)‖ ^ 4:=
      pow_le_pow_left₀ (pow_nonneg (pow_nonneg (norm_nonneg _) 4) 4) H₁₂ 4
    _ ≤ _:= H₃
def packPathAtoms (I:Type*):
    ((I → Triple Sym3) × (I → Triple Sym3) × (I → Triple Sym3)) ≃ (I → SymAtom) where
  toFun p i:= ((p.2.2 i).1,(p.2.2 i).2.1,(p.2.2 i).2.2,(p.1 i,p.2.1 i))
  invFun a:= (fun i => roleEndY (a i),fun i => roleEndZ (a i),
    fun i => ((a i).1,roleMiddle (a i),(a i).2.2.1))
  left_inv _:= rfl
  right_inv _:= rfl
lemma concrete_ternary_postpath_tensorCorr {I:Type*} [Fintype I] [DecidableEq I]
    (f:(I → Sym3) → ℂ) (g h:(I → Triple Sym3) → ℂ):
    tensorCorr (canonicalPathMass ternaryPathMassTwo) (pathWordTest f) g h =
      ∑ x:I → SymAtom,(∏ i,(ternaryPathMassThree (x i):ℂ)) *
        ((f (outerWordPair x).1 * f (outerWordPair x).2) *
          (star (f (fun i => roleMiddle (x i))) *
            g (fun i => roleEndY (x i)) * h (fun i => roleEndZ (x i)))):= by
  let F (p:(I → Triple Sym3) × (I → Triple Sym3) × (I → Triple Sym3)):=
    (atomMass (fun _:I => canonicalPathMass ternaryPathMassTwo) p.2.2 p.1 p.2.1:ℂ) *
      (pathWordTest f p.2.2 * g p.1 * h p.2.1)
  calc
    _ = ∑ p,F p:= by simp only [Fintype.sum_prod_type,tensorCorr,F]
    _ = _:= by
      apply Fintype.sum_equiv (packPathAtoms I)
      intro p
      simp only [F,atomMass,pathWordTest,packPathAtoms,Equiv.coe_fn_mk,
        ternaryPathMassThree,outerWordPair,roleMiddle,roleEndY,roleEndZ,Complex.ofReal_prod]
      ring
lemma uniformRestrictionSwapMean_nonneg {I:Type*} [Fintype I] [DecidableEq I]
    (α:ℝ) (ha:0 ≤ α) (hb:α ≤ 1) (f:(I → Sym3) → ℂ):
    0 ≤ uniformRestrictionSwapMean α f:=
  Finset.sum_nonneg fun m _ => mul_nonneg (mixtureMaskMass_nonneg α ha hb m)
    (Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => symUniform_nonneg _ _)
      (swapE_nonneg _ _ _ symUniform_nonneg))
lemma ternary_correlation_to_restricted_swap:
∃α:ℝ,0 < α ∧ α < 1 ∧
∀{I:Type} [Fintype I] [DecidableEq I] (f g h:(I → Sym3) → ℂ),
      (∀x,‖f x‖ ≤ 1) → (∀x,‖g x‖ ≤ 1) → (∀x,‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g f h‖ ^ 128 ≤ uniformRestrictionSwapMean α f:= by
  obtain ⟨α,hα,hα',H⟩:= concrete_ternary_postpath_correlation_bound
  refine ⟨α,hα,hα',?_⟩
  intro I _ _ f g h hf hg hh
  obtain ⟨g',h',hg',hh',ht⟩:= ternary_three_path_transfer f g h hf hg hh
  have hp:= H f g' h' hf hg' hh'
  rw [← concrete_ternary_postpath_tensorCorr f g' h'] at hp
  apply le_of_pow_le_pow_left₀ two_ne_zero (uniformRestrictionSwapMean_nonneg α hα.le hα'.le f)
  calc
    _ = (‖tensorCorr ternaryBaseMass g f h‖ ^ 64) ^ 4:= by ring
    _ ≤ _:= (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 64) ht 4).trans hp
end Green17
end
section
namespace Green17
lemma productOverlapSq_reindex {I J S:Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype S] (e:I ≃ J)
    (w:I → S → ℝ) (f:(I → S) → ℂ):
    productOverlapSq (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) =
      productOverlapSq w f:= by
  unfold productOverlapSq
  congr 1
  ext r
  constructor
  · rintro ⟨q,hq,hr⟩
    let p (i:I):= q (e i)
    have hP:prodTest q = fun y => prodTest p ((wordReindex e).symm y):= by
      funext y
      unfold prodTest
      apply Fintype.prod_equiv e.symm
      intro j
      simp [p]
    rw [hP,wInner_wordReindex] at hr
    exact ⟨p,fun i => by simpa [p] using hq (e i),hr⟩
  · rintro ⟨p,hp,hr⟩
    let q (j:J):= p (e.symm j)
    have hP:prodTest q = fun y => prodTest p ((wordReindex e).symm y):= by
      funext y
      unfold prodTest
      apply Fintype.prod_equiv e.symm
      intro j
      simp [q]
    refine ⟨q,fun j => hp (e.symm j),?_⟩
    rw [hP,wInner_wordReindex]
    exact hr
def maskSlice {I S:Type*} (p:I → Prop) [DecidablePred p]
    (f:(I → S) → ℂ) (z:{i:I // ¬p i} → S) (x:{i:I // p i} → S):ℂ:=
  f fun i => if h:p i then x ⟨i,h⟩ else z ⟨i,h⟩
lemma productOverlapSq_le_maskSlice {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p:I → Prop) [DecidablePred p]
    (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1):
    productOverlapSq w f ≤
      ∑ z:{i:I // ¬p i} → S,(∏ i,w i.1 (z i)) *
        productOverlapSq (fun i:{i:I // p i} => w i.1) (maskSlice p f z):= by
  let e:= Equiv.sumCompl (fun i:I => ¬p i)
  let d:{i:I // ¬¬p i} ≃ {i:I // p i}:=
    Equiv.subtypeEquivRight (fun i => not_not)
  let E:{i:I // ¬p i} ⊕ {i:I // p i} ≃ I:=
    (Equiv.sumCongr (Equiv.refl _) d.symm).trans e
  let W (i:{i:I // ¬p i} ⊕ {i:I // p i}):= w (E i)
  let F (y:({i:I // ¬p i} ⊕ {i:I // p i}) → S):= f (wordReindex E y)
  have H:= productOverlapSq_le_freeze_left W F
    (fun i a => hw (E i) a) (fun i => h1 (E i))
  have hR:productOverlapSq W F = productOverlapSq w f:= by
    have hRI (y:({i:I // ¬p i} ⊕ {i:I // p i}) → S):
        (wordReindex E.symm).symm y = wordReindex E y:= by
      funext i
      rfl
    simpa only [W,F,hRI,Equiv.symm_symm] using productOverlapSq_reindex E.symm w f
  rw [hR] at H
  have hL (i:{i:I // ¬p i}):E (Sum.inl i) = i.1:= by simp [E,e]
  have hP (i:{i:I // p i}):E (Sum.inr i) = i.1:= by simp [E,e,d]
  have hslice (z:{i:I // ¬p i} → S):restrictSumLeft F z = maskSlice p f z:= by
    funext x
    unfold maskSlice restrictSumLeft F
    congr 1
    funext i
    by_cases hi:p i
    · have h:E.symm i = Sum.inr ⟨i,hi⟩:= by
        apply E.injective
        rw [Equiv.apply_symm_apply,hP]
      simp [h,hi]
    · have h:E.symm i = Sum.inl ⟨i,hi⟩:= by
        apply E.injective
        rw [Equiv.apply_symm_apply,hL]
      simp [h,hi]
  simpa only [W,hL,hP,hslice] using H
end Green17
end
section
namespace Green17
def maskKeepEquiv {I:Type*} (p q:I → Prop)
    (hpq:∀i,q i → p i):{i:{j // p j} // q i.val} ≃ {i // q i} where
  toFun i:= ⟨i.val.val,i.property⟩
  invFun i:= ⟨⟨i.val,hpq i.val i.property⟩,i.property⟩
  left_inv _:= rfl
  right_inv _:= rfl
def maskComposeOutside {I S:Type*} (p q:I → Prop) [DecidablePred p]
    (a:{i:I // ¬p i} → S) (b:{i:{j // p j} // ¬q i.val} → S):
    {i:I // ¬q i} → S:=
  fun i => if h:p i.val then b ⟨⟨i.val,h⟩,i.property⟩ else a ⟨i.val,h⟩
lemma maskSlice_nested {I S:Type*} (p q:I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq:∀i,q i → p i) (f:(I → S) → ℂ)
    (a:{i:I // ¬p i} → S) (b:{i:{j // p j} // ¬q i.val} → S)
    (x:{i:I // q i} → S):
    maskSlice (fun i:{j // p j} => q i.val) (maskSlice p f a) b
      ((wordReindex (maskKeepEquiv p q hpq)).symm x) =
    maskSlice q f (maskComposeOutside p q a b) x:= by
  unfold maskSlice
  congr 1
  funext i
  by_cases hp:p i
  · by_cases hq:q i
    · simp [hp,hq,maskKeepEquiv]
    · simp [hp,hq,maskComposeOutside]
  · have hq:¬q i:= fun h => hp (hpq i h)
    simp [hp,hq,maskComposeOutside]
lemma productOverlapSq_le_nestedMaskSlice {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (p q:I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq:∀i,q i → p i)
    (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1)
    (a:{i:I // ¬p i} → S):
    productOverlapSq (fun i:{i:I // p i} => w i.val) (maskSlice p f a) ≤
      ∑ b:{i:{j // p j} // ¬q i.val} → S,
        (∏ i,w i.val.val (b i)) *
          productOverlapSq (fun i:{i:I // q i} => w i.val)
            (maskSlice q f (maskComposeOutside p q a b)):= by
  let p':{i:I // p i} → Prop:= fun i => q i.val
  have H:= productOverlapSq_le_maskSlice p'
    (fun i => w i.val) (maskSlice p f a) (fun i => hw i.val) (fun i => h1 i.val)
  refine H.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  let E:= maskKeepEquiv p q hpq
  symm
  have he (i:{i:I // q i}):(E.symm i).val.val = i.val:= rfl
  have hs:= maskSlice_nested p q hpq f a b
  simpa only [p',E,he,hs] using
    (productOverlapSq_reindex E (fun i => w i.val.val)
      (maskSlice (fun i:{i:I // p i} => q i.val) (maskSlice p f a) b))
end Green17
end
section
namespace Green17
def maskOutsideIndexEquiv {I:Type*}
    (p q:I → Prop) [DecidablePred p] (hpq:∀i,q i → p i):
    {i:I // ¬p i} ⊕ {i:{j // p j} // ¬q i.val} ≃ {i:I // ¬q i} where
  toFun:= Sum.elim (fun i => ⟨i.val,fun h => i.property (hpq i.val h)⟩)
    (fun i => ⟨i.val.val,i.property⟩)
  invFun i:= if h:p i.val then Sum.inr ⟨⟨i.val,h⟩,i.property⟩
    else Sum.inl ⟨i.val,h⟩
  left_inv i:= by
    cases i with
    | inl i => simp [i.property]
    | inr i => simp [i.val.property]
  right_inv i:= by
    by_cases h:p i.val <;> simp [h]
def maskOutsideWordEquiv {I S:Type*}
    (p q:I → Prop) [DecidablePred p] (hpq:∀i,q i → p i):
    (({i:I // ¬p i} → S) × ({i:{j // p j} // ¬q i.val} → S)) ≃
      ({i:I // ¬q i} → S):=
  (Equiv.sumArrowEquivProdArrow _ _ S).symm.trans (wordReindex (maskOutsideIndexEquiv p q hpq))
lemma maskOutsideWordEquiv_apply {I S:Type*}
    (p q:I → Prop) [DecidablePred p] (hpq:∀i,q i → p i)
    (a:{i:I // ¬p i} → S) (b:{i:{j // p j} // ¬q i.val} → S):
    maskOutsideWordEquiv p q hpq (a,b) = maskComposeOutside p q a b:= by
  funext i
  by_cases h:p i.val <;>
    simp [maskOutsideWordEquiv,maskOutsideIndexEquiv,maskComposeOutside,h]
lemma maskOutside_sum_compose {I S R:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [CommSemiring R] (p q:I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq:∀i,q i → p i) (w:I → S → R) (F:({i:I // ¬q i} → S) → R):
    (∑ a:{i:I // ¬p i} → S,(∏ i,w i.val (a i)) *
      (∑ b:{i:{j // p j} // ¬q i.val} → S,(∏ i,w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) =
      ∑ z:{i:I // ¬q i} → S,(∏ i,w i.val (z i)) * F z:= by
  let E:= maskOutsideIndexEquiv p q hpq
  let T:(({i:I // ¬p i} → S) × ({i:{j // p j} // ¬q i.val} → S)) → R:= fun ab =>
    ((∏ i,w i.val (ab.1 i)) * (∏ i,w i.val.val (ab.2 i))) *
      F (maskComposeOutside p q ab.1 ab.2)
  have ht:(∑ a:{i:I // ¬p i} → S,(∏ i,w i.val (a i)) *
      (∑ b:{i:{j // p j} // ¬q i.val} → S,(∏ i,w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) = ∑ ab,T ab:= by
    rw [Fintype.sum_prod_type]
    simp only [T,Finset.mul_sum,mul_assoc]
  rw [ht]
  apply Fintype.sum_equiv (maskOutsideWordEquiv p q hpq)
  rintro ⟨a,b⟩
  rw [maskOutsideWordEquiv_apply]
  dsimp only [T]
  congr 1
  symm
  calc
    _ = ∏ j,w (E j).val (maskComposeOutside p q a b (E j)):= by
      apply Fintype.prod_equiv E.symm
      intro j
      simp
    _ = _:= by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.property]
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.val.property]
def maskExpectedOverlapSq {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (p:I → Prop) [DecidablePred p]
    (w:I → S → ℝ) (f:(I → S) → ℂ):ℝ:=
  ∑ a:{i:I // ¬p i} → S,(∏ i,w i.val (a i)) *
    productOverlapSq (fun i:{i:I // p i} => w i.val) (maskSlice p f a)
lemma maskExpectedOverlapSq_anti {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (p q:I → Prop) [DecidablePred p] [DecidablePred q] (hpq:∀i,q i → p i)
    (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1):
    maskExpectedOverlapSq p w f ≤ maskExpectedOverlapSq q w f:= by
  unfold maskExpectedOverlapSq
  rw [← maskOutside_sum_compose p q hpq w]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left
    (productOverlapSq_le_nestedMaskSlice p q hpq w f hw h1 a)
    (Finset.prod_nonneg fun i _ => hw i.val _)
lemma maskExpectedOverlapSq_anti_coupled {I S Z:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Fintype Z]
    (p q:Z → I → Prop) [∀z,DecidablePred (p z)] [∀z,DecidablePred (q z)]
    (m:Z → ℝ) (hm:∀z,0 ≤ m z)
    (hpq:∀z,0 < m z →∀i,q z i → p z i)
    (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1):
    (∑ z,m z * maskExpectedOverlapSq (p z) w f) ≤
      ∑ z,m z * maskExpectedOverlapSq (q z) w f:= by
  apply Finset.sum_le_sum
  intro z _
  rcases (hm z).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left
      (maskExpectedOverlapSq_anti (p z) (q z) (hpq z h) w f hw h1) (hm z)
end Green17
end
section
namespace Green17
open Classical
lemma productWord_sum_pushforward {I A B R:Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq B]
    [CommSemiring R] (g:I → A → B) (u:I → A → R) (F:(I → B) → R):
    (∑ a:I → A,(∏ i,u i (a i)) * F (fun i => g i (a i))) =
      ∑ b:I → B,(∏ i,∑ a:A,if g i a = b i then u i a else 0) * F b:= by
  classical
  let T (a:I → A) (b:I → B):R:=
    (if (fun i => g i (a i)) = b then ∏ i,u i (a i) else 0) * F b
  have h₁ (a:I → A):(∏ i,u i (a i)) * F (fun i => g i (a i)) = ∑ b,T a b:= by
    simp only [T,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [h₁]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [T,← Finset.sum_mul]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:(fun i => g i (a i)) = b
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    symm
    have H:∃i,g i (a i) ≠ b i:= by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩:= H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
def maskOverlapSq {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (k:ℝ) (w:I → S → ℝ) (f:(I → S) → ℂ):ℝ:=
  ∑ b:I → Bool,(∏ i,if b i then k else 1-k) *
    maskExpectedOverlapSq (fun i => b i = true) w f
def maskCouplingWeight (l h:ℝ):Fin 3 → ℝ:=
  fun a => if a = 0 then l else if a = 1 then h-l else 1-h
def maskCouplingSmall (a:Fin 3):Bool:= decide (a = 0)
def maskCouplingLarge (a:Fin 3):Bool:= decide (a ≠ 2)
lemma maskCouplingWeight_small (l h:ℝ) (b:Bool):
    (∑ a:Fin 3,if maskCouplingSmall a = b then maskCouplingWeight l h a else 0) =
    if b then l else 1-l:= by
  cases b <;> rw [Fin.sum_univ_three] <;>
    norm_num +decide [maskCouplingSmall,maskCouplingWeight]
lemma maskCouplingWeight_large (l h:ℝ) (b:Bool):
    (∑ a:Fin 3,if maskCouplingLarge a = b then maskCouplingWeight l h a else 0) =
    if b then h else 1-h:= by
  cases b <;> rw [Fin.sum_univ_three] <;>
    norm_num +decide [maskCouplingLarge,maskCouplingWeight]
lemma maskOverlapSq_anti {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (l h:ℝ) (hl:0 ≤ l) (hlh:l ≤ h) (hh:h ≤ 1)
    (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1):
    maskOverlapSq h w f ≤ maskOverlapSq l w f:= by
  let F (b:I → Bool):= maskExpectedOverlapSq (fun i => b i = true) w f
  have H:= maskExpectedOverlapSq_anti_coupled
    (Z:= I → Fin 3)
    (fun a i => maskCouplingLarge (a i) = true)
    (fun a i => maskCouplingSmall (a i) = true)
    (fun a => ∏ i,maskCouplingWeight l h (a i))
    (fun a => Finset.prod_nonneg fun i _ => by
      unfold maskCouplingWeight
      split
      · exact hl
      · split
        · exact sub_nonneg.mpr hlh
        · exact sub_nonneg.mpr hh)
    (fun a _ i hi => by
      have s:a i = 0:= of_decide_eq_true hi
      simp [maskCouplingLarge,s])
    w f hw h1
  have Hh:= productWord_sum_pushforward (fun _:I => maskCouplingLarge)
    (fun _ => maskCouplingWeight l h) F
  have Hl:= productWord_sum_pushforward (fun _:I => maskCouplingSmall)
    (fun _ => maskCouplingWeight l h) F
  simp only [maskCouplingWeight_large] at Hh
  simp only [maskCouplingWeight_small] at Hl
  unfold maskOverlapSq
  rw [← Hh,← Hl]
  exact H
end Green17
end
section
namespace Green17
open Classical
lemma productOverlapSq_le_energy {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1):
    productOverlapSq w f ≤ wordEnergy w f:= by
  unfold productOverlapSq
  apply csSup_le
  · exact ⟨_,fun _ _ => 1,productOverlapSq_factor_one w h1,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have h:= wInner_norm_sq_le_weightedSq (fun x:I → S => ∏ i,w i (x i))
        f (prodTest p) (fun x => Finset.prod_nonneg fun i _ => hw _ _)
    change _ ≤ wordEnergy w f * wordEnergy w (prodTest p) at h
    rw [wordEnergy_productTest w p hp,mul_one] at h
    exact h
lemma productOverlapSq_hasOverlap {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (h1:∀i,∑ a,w i a = 1) (d:ℝ)
    (h:d^2 < productOverlapSq w f):
    hasProductOverlap w f d:= by
  by_contra hn
  apply (not_le_of_gt h)
  unfold productOverlapSq
  apply csSup_le
  · exact ⟨_,fun _ _ => 1,productOverlapSq_factor_one w h1,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hb:‖wInner (fun x:I → S => ∏ i,w i (x i))
        f (prodTest p)‖ ≤ d:= by
      by_contra! hc
      exact hn ⟨p,hp,hc.le⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
lemma finite_mass_of_large_score {X:Type*} [Fintype X]
    (μ P:X → ℝ) (U L:ℝ) (hμ:∀x,0 ≤ μ x) (hμ₁:∑ x,μ x = 1)
    (hP:∀x,P x ≤ U) (hU:0 < U) (hL:0 ≤ L)
    (hm:L ≤ ∑ x,μ x * P x):
    L / (2*U) ≤ ∑ x,if L/2 ≤ P x then μ x else 0:= by
  have H:(∑ x,μ x * P x) ≤
      L/2 + U * (∑ x,if L/2 ≤ P x then μ x else 0):= by
    calc
      _ ≤ ∑ x,(μ x * (L/2) + U * (if L/2 ≤ P x then μ x else 0)):= by
        apply Finset.sum_le_sum
        intro x _
        by_cases h:L/2 ≤ P x
        · simp only [h,ite_true]
          have hh:= mul_le_mul_of_nonneg_left (hP x) (hμ x)
          linarith [mul_nonneg (hμ x) (show 0 ≤ L/2 by positivity)]
        · simp only [h,ite_false,mul_zero,add_zero]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hμ x)
      _ = _:= by rw [Finset.sum_add_distrib,← Finset.sum_mul,hμ₁,
        one_mul,Finset.mul_sum]
  apply (div_le_iff₀ (show 0 < 2*U by positivity)).2
  linarith only [H,hm,show
    (∑ x,if L/2 ≤ P x then μ x else 0) * (2*U) =
      2*(U * ∑ x,if L/2 ≤ P x then μ x else 0) by ring]
abbrev Restriction (I S:Type*):=
  Σ k:I → Bool,{i:I // ¬k i = true} → S
def restrictionMass {I S:Type*}
    [Fintype I] [DecidableEq I] (k:ℝ) (w:I → S → ℝ)
    (a:Restriction I S):ℝ:=
  (∏ i,if a.1 i then k else 1-k) * (∏ i,w i.val (a.2 i))
lemma restrictionMass_nonneg {I S:Type*}
    [Fintype I] [DecidableEq I] (k:ℝ) (hk:0 ≤ k) (hk':k ≤ 1)
    (w:I → S → ℝ) (hw:∀i a,0 ≤ w i a)
    (a:Restriction I S):0 ≤ restrictionMass k w a:= by
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => by split; exact hk; exact sub_nonneg.mpr hk')
    (Finset.prod_nonneg fun i _ => hw i.val _)
lemma restrictionMass_total {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k:ℝ) (w:I → S → ℝ)
    (h1:∀i,∑ a,w i a = 1):
    ∑ a:Restriction I S,restrictionMass k w a = 1:= by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ b:I → Bool,(∏ i,if b i then k else 1-k) *
        ∑ a:{i:I // ¬b i = true} → S,∏ i,w i.val (a i):= by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      rfl
    _ = ∑ b:I → Bool,∏ i,if b i then k else 1-k:= by
      apply Finset.sum_congr rfl
      intro b _
      rw [wordProductMass_total (fun i:{i:I // ¬b i = true} => w i.val)
        (fun i => h1 i.val),mul_one]
    _ = 1:= wordProductMass_total (fun (_:I) (b:Bool) => if b then k else 1-k)
      (fun _ => by simp)
lemma maskOverlapSq_eq_restrictionSum {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k:ℝ) (w:I → S → ℝ)
    (f:(I → S) → ℂ):
    maskOverlapSq k w f =
      ∑ a:Restriction I S,restrictionMass k w a *
        productOverlapSq (fun i:{i:I // a.1 i = true} => w i.val)
          (maskSlice (fun i => a.1 i = true) f a.2):= by
  rw [Fintype.sum_sigma]
  simp only [maskOverlapSq,maskExpectedOverlapSq,restrictionMass,
    Finset.mul_sum,mul_assoc]
lemma bernoulliOverlap_witness_mass_of_le_density {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (l h B L:ℝ) (hl:0 ≤ l) (hlh:l ≤ h) (hh:h ≤ 1)
    (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i a,0 ≤ w i a) (h1:∀i,∑ a,w i a = 1)
    (hB:0 < B) (hf:∀x,‖f x‖ ≤ B) (hL:0 < L)
    (hmean:L ≤ maskOverlapSq h w f):
    L / (2*B^2) ≤ ∑ a:Restriction I S,
      if hasProductOverlap (fun i:{i:I // a.1 i = true} => w i.val)
          (maskSlice (fun i => a.1 i = true) f a.2) (√(L/4))
      then restrictionMass l w a else 0:= by
  let μ:= restrictionMass l w
  let P (a:Restriction I S):= productOverlapSq
    (fun i:{i:I // a.1 i = true} => w i.val) (maskSlice (fun i => a.1 i = true) f a.2)
  have hμ:= restrictionMass_nonneg l hl (hlh.trans hh) w hw
  have hP (a:Restriction I S):P a ≤ B^2:= by
    let v (i:{i:I // a.1 i = true}):= w i.val
    let g:= maskSlice (fun i => a.1 i = true) f a.2
    exact (productOverlapSq_le_energy v g (fun i => hw i.val) (fun i => h1 i.val)).trans
      (wordEnergy_bound v g (fun i => hw i.val) (fun i => h1 i.val) B (fun _ => hf _))
  have H:= hmean.trans (maskOverlapSq_anti l h hl hlh hh w f hw h1)
  rw [maskOverlapSq_eq_restrictionSum] at H
  refine (finite_mass_of_large_score μ P (B^2) L hμ
    (restrictionMass_total l w h1) hP (by positivity) hL.le H).trans ?_
  apply Finset.sum_le_sum
  intro a _
  by_cases ha:L/2 ≤ P a
  · have he:(√(L/4))^2 < P a:= by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hg:= productOverlapSq_hasOverlap
      (fun i:{i:I // a.1 i = true} => w i.val)
      (maskSlice (fun i => a.1 i = true) f a.2) (fun i => h1 i.val)
      (√(L/4)) he
    simp only [ha,hg,ite_true,μ,le_refl]
  · simp only [ha,ite_false]
    split
    · exact hμ a
    · rfl
end Green17
end
section
namespace Green17
lemma wInner_star_both {A:Type*} [Fintype A]
    (w:A → ℝ) (f g:A → ℂ):
    wInner w (fun x => star (f x)) (fun x => star (g x)) =
      star (wInner w f g):= by
  unfold wInner
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro a _
  have H:star (w a:ℂ) = (w a:ℂ):= Complex.conj_ofReal _
  simp only [star_mul,star_star,H]
  ring
lemma rectGram_schmidt {A B K:Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (v:B → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) (x x':A):
    rectGram v F F x x' = ∑ i,(((c i)^2:ℝ):ℂ) * (a i x * star (a i x')):= by
  change wInner v (F x) (F x') = _
  have H (z:A):F z = fun y => ∑ i,((c i:ℂ) * a i z) * b i y:= by
    funext y
    simpa only [mul_assoc] using hF z y
  rw [H x,H x',wInner_sum_mul]
  simp_rw [hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have hc:star (c i:ℂ) = (c i:ℂ):= Complex.conj_ofReal _
    simp only [ite_true,mul_one,star_mul,hc,Complex.ofReal_pow]
    ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
lemma rectEnergy_schmidt {A B K:Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)):
    rectEnergy u v F F = ∑ i,c i ^ 4:= by
  let W (x:A × A):= u x.1 * u x.2
  let P (i:K) (x:A × A):= a i x.1 * star (a i x.2)
  have hP (i j:K):wInner W (P i) (P j) = if i = j then 1 else 0:= by
    dsimp only [W,P]
    rw [wInner_prod u (a i) (fun x => star (a i x)) (a j) (fun x => star (a j x)),
      wInner_star_both,ha]
    by_cases h:i = j <;> simp [h]
  unfold rectEnergy
  simp_rw [rectGram_schmidt v F a b c hb hF]
  calc
    _ = ∑ x:A × A,W x * ‖∑ i,((c i^2:ℝ):ℂ) * P i x‖ ^ 2:= by
      simp only [Fintype.sum_prod_type,W,P]
    _ = ∑ i,‖((c i^2:ℝ):ℂ)‖ ^ 2:= weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _:= by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (c i)),← pow_mul]
lemma rect_schmidt_peel_energy {A B K:Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) (j:K):
    (∑ x:A,∑ y:B,
      u x * v y * ‖F x y - (c j:ℂ) * (a j x * b j y)‖ ^ 2)
        = (∑ i,c i ^ 2) - c j ^ 2:= by
  let W (x:A × B):= u x.1 * v x.2
  let P (i:K) (x:A × B):= a i x.1 * b i x.2
  let d (i:K):ℂ:= if i = j then 0 else c i
  have hP (i k:K):wInner W (P i) (P k) = if i = k then 1 else 0:= by
    dsimp only [W,P]
    rw [wInner_rect_prod,ha,hb]
    by_cases h:i = k <;> simp [h]
  have he (x:A) (y:B):F x y - (c j:ℂ) * (a j x * b j y) =
      ∑ i,d i * (a i x * b i y):= by
    rw [hF,← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [d,ite_true,zero_mul,add_zero,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  simp_rw [he]
  calc
    _ = ∑ x:A × B,W x * ‖∑ i,d i * P i x‖^2:= by simp only [Fintype.sum_prod_type,W,P]
    _ = ∑ i,‖d i‖ ^ 2:= weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _:= by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [d,ite_true,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,
        add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1,Complex.norm_real,Real.norm_eq_abs,sq_abs]
def rectL2Energy {A B:Type*} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (F:A → B → ℂ):ℝ:=
  ∑ x:A,∑ y:B,u x * v y * ‖F x y‖ ^ 2
lemma rectEnergy_le_L2_sq_of_positive_weights {A B:Type*} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (hu:∀a,0 < u a) (hv:∀b,0 < v b) (F:A → B → ℂ):
    rectEnergy u v F F ≤ rectL2Energy u v F ^ 2:= by
  classical
  obtain ⟨eig,c,a,b,_,ha,hb,hF,hc⟩:= weightedSchmidt u v hu hv F
  have hA (i j:{k:A // 0 < eig k}):
      wInner u (a i) (a j) = if i = j then 1 else 0:= by
    by_cases h:i = j <;> simpa [h] using ha i j
  have hB (i j:{k:A // 0 < eig k}):
      wInner v (b i) (b j) = if i = j then 1 else 0:= by
    by_cases h:i = j <;> simpa [h] using hb i j
  rw [rectEnergy_schmidt u v F a b c hA hB hF]
  change (∑ i,c i^2) = rectL2Energy u v F at hc
  rw [← hc,pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = c i^2 * c i^2:= by ring
    _ ≤ _:= mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)) (sq_nonneg (c i))
lemma rectSchmidt_peel {A B:Type*} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (hu:∀a,0 < u a) (hv:∀b,0 < v b)
    (F:A → B → ℂ) (hF₀:0 < rectL2Energy u v F):
∃(c:ℝ) (a:A → ℂ) (b:B → ℂ),
      0 < c ∧ (∑ x,u x * ‖a x‖ ^ 2) = 1 ∧ (∑ y,v y * ‖b y‖ ^ 2) = 1 ∧
      rectEnergy u v F F / rectL2Energy u v F ≤ c^2 ∧
      rectL2Energy u v (fun x y => F x y - (c:ℂ) * (a x * b y)) =
        rectL2Energy u v F - c^2:= by
  classical
  obtain ⟨eig,c,a,b,hc₀,ha,hb,hF,hc⟩:= weightedSchmidt u v hu hv F
  let K:= {x:A // 0 < eig x}
  have hk:Nonempty K:= by
    rcases isEmpty_or_nonempty K with h | h
    · let _:= h
      have hz:(∑ j:K,c j^2) = 0:= Finset.sum_of_isEmpty _
      change (∑ j:K,c j^2) = rectL2Energy u v F at hc
      rw [hz] at hc
      exact False.elim ((ne_of_gt hF₀) hc.symm)
    · exact h
  have hA (i j:K):wInner u (a i) (a j) = if i = j then 1 else 0:= by
    by_cases h:i = j <;> simpa [h] using ha i j
  have hB (i j:K):wInner v (b i) (b j) = if i = j then 1 else 0:= by
    by_cases h:i = j <;> simpa [h] using hb i j
  obtain ⟨j,_,hj⟩:= Finset.exists_max_image (Finset.univ:Finset K) (fun j => c j^2) Finset.univ_nonempty
  refine ⟨c j,a j,b j,hc₀ j,?_,?_,?_,?_⟩
  · have h:= hA j j
    simp only [ite_true,wInner_self] at h
    exact_mod_cast h
  · have h:= hB j j
    simp only [ite_true,wInner_self] at h
    exact_mod_cast h
  · apply (div_le_iff₀ hF₀).2
    have hc':(∑ i,c i^2) = rectL2Energy u v F:= hc
    rw [rectEnergy_schmidt u v F a b c hA hB hF,← hc',Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = c i^2*c i^2:= by ring
      _ ≤ _:= mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) (sq_nonneg (c i))
  · unfold rectL2Energy
    rw [rect_schmidt_peel_energy u v F a b c hA hB hF j,hc]
end Green17
end
section
namespace Green17
open Classical
lemma finite_mass_ge_of_mean_ge {Z:Type*} [Fintype Z]
    (p X:Z → ℝ) {t M d:ℝ}
    (hp:∀z,0 ≤ p z) (hsum:∑ z,p z = 1)
    (ht:0 ≤ t) (hM:0 < M) (hbound:∀z,X z ≤ M)
    (hmean:t + d ≤ ∑ z,p z * X z):
    d / M ≤ ∑ z,if t ≤ X z then p z else 0:= by
  have hpt (z:Z):p z * X z ≤ p z * t + M * (if t ≤ X z then p z else 0):= by
    split
    · have h₁:= mul_le_mul_of_nonneg_left (hbound z) (hp z)
      have h₂:= mul_nonneg (hp z) ht
      linarith
    · rename_i hz
      have h₁:= mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hz)) (hp z)
      simpa using h₁
  have hh:= Finset.sum_le_sum (s:= Finset.univ) (fun z _ => hpt z)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hsum,one_mul] at hh
  exact (div_le_iff₀ hM).2 (by linarith)
lemma restrictionPotential_mass {Z:Type*} [Fintype Z]
    (p e g s:Z → ℝ) (C δ B E G s₀:ℝ)
    (hp:∀z,0 ≤ p z) (hsum:∑ z,p z = 1)
    (hC:0 < C) (hδ:0 < δ) (hB:0 < B) (hE:0 < E) (hG:0 ≤ G) (hs₀:0 ≤ s₀)
    (he:∀z,0 ≤ e z ∧ e z ≤ B^2) (hg:∀z,0 ≤ g z)
    (hs:∀z,0 ≤ s z ∧ s z ≤ e z)
    (hmeanE:∑ z,p z * e z = E) (hmeanG:∑ z,p z * g z = G)
    (hmeanS:s₀ ≤ ∑ z,p z * s z):
    let Φ:= (C * s₀ - G) / E
    let K:= C + 2*δ + G/E
    δ * E / (K * B^2) ≤
      ∑ z,if Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z then p z else 0:= by
  classical
  dsimp only
  let Φ:= (C * s₀ - G) / E
  let K:= C + 2*δ + G/E
  let X (z:Z):= C * s z - g z - (Φ - 2*δ) * e z
  have hΦ:Φ * E = C * s₀ - G:= div_mul_cancel₀ _ hE.ne'
  have hK:0 < K:= by
    have hge:0 ≤ G/E:= div_nonneg hG hE.le
    dsimp [K]
    linarith
  have hΦlower:-G/E ≤ Φ:= by
    dsimp [Φ]
    apply (div_le_div_iff_of_pos_right hE).2
    linarith [mul_nonneg hC.le hs₀]
  have hbound (z:Z):X z ≤ K * e z:= by
    have hsz:= mul_le_mul_of_nonneg_left (hs z).2 hC.le
    have hez:= mul_le_mul_of_nonneg_right hΦlower (he z).1
    simp only [neg_div] at hez
    dsimp [X,K]
    linarith [hg z]
  have hmax (z:Z):X z ≤ K * B^2:=
    (hbound z).trans (mul_le_mul_of_nonneg_left (he z).2 hK.le)
  have hmeanEq:(∑ z,p z * X z) =
      C * (∑ z,p z * s z) - G - (Φ - 2*δ) * E:= by
    rw [← hmeanG,← hmeanE]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [X]
    ring
  have hmean:δ*E + δ*E ≤ ∑ z,p z * X z:= by
    rw [hmeanEq]
    linarith [mul_le_mul_of_nonneg_left hmeanS hC.le]
  have hgood (z:Z) (hz:δ*E ≤ X z):
      Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z:= by
    have hze:δ * E / K ≤ e z:=
      (div_le_iff₀ hK).2 (by simpa [mul_comm] using hz.trans (hbound z))
    have hep:0 < e z:= (div_pos (mul_pos hδ hE) hK).trans_le hze
    refine ⟨(le_div_iff₀ hep).2 ?_,hze⟩
    dsimp [X] at hz
    linarith [mul_nonneg hδ.le hE.le]
  calc
    _ ≤ ∑ z,if δ*E ≤ X z then p z else 0:=
      finite_mass_ge_of_mean_ge p X hp hsum (mul_nonneg hδ.le hE.le)
        (mul_pos hK (sq_pos_of_pos hB)) hmax hmean
    _ ≤ _:= by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz:δ*E ≤ X z
      · simp [hz,hgood z hz,Φ,K]
      · simp only [if_neg hz]
        split
        · exact hp z
        · exact le_rfl
end Green17
end
section
namespace Green17
lemma word_restriction_potential_mass {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J]
    (w:I ⊕ J → S → ℝ) (f g:(I ⊕ J → S) → ℂ)
    (C δ B:ℝ) (hw:∀i a,0 ≤ w i a) (hw₁:∀i,∑ a,w i a = 1)
    (hC:0 < C) (hδ:0 < δ) (hB:0 < B) (hf:∀x,‖f x‖ ≤ B)
    (hfE:0 < wordEnergy w f):
    let v:J → S → ℝ:= fun j => w (Sum.inr j)
    let p (x:I → S):= ∏ i,w (Sum.inl i) (x i)
    let E:= wordEnergy w f
    let G:= wordEnergy w g
    let e (x:I → S):= wordEnergy v (restrictSumLeft f x)
    let d (x:I → S):= wordEnergy v (restrictSumLeft g x)
    let s (x:I → S):=
      √(swapE v (restrictSumLeft f x) (restrictSumLeft f x))
    let Φ:= (C*√(swapE w f f)-G)/E
    let K:= C+2*δ+G/E
    δ*E/(K*B^2) ≤ ∑ x,if Φ-2*δ ≤ (C*s x-d x)/e x ∧ δ*E/K ≤ e x then p x else 0:= by
  classical
  dsimp only
  let v:J → S → ℝ:= fun j => w (Sum.inr j)
  let h₁ (j:J) (a:S):0 ≤ v j a:= hw (Sum.inr j) a
  let h₂ (j:J):(∑ a,v j a) = 1:= hw₁ (Sum.inr j)
  exact restrictionPotential_mass
    (fun x:I → S => ∏ i,w (Sum.inl i) (x i))
    (fun x => wordEnergy v (restrictSumLeft f x))
    (fun x => wordEnergy v (restrictSumLeft g x))
    (fun x => √(swapE v (restrictSumLeft f x) (restrictSumLeft f x)))
    C δ B (wordEnergy w f) (wordEnergy w g) (√(swapE w f f))
    (fun _ => Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)
    (wordProductMass_total _ (fun i => hw₁ (Sum.inl i)))
    hC hδ hB hfE (wordEnergy_nonneg w g hw) (Real.sqrt_nonneg _)
    (fun x => ⟨wordEnergy_nonneg _ _ h₁,wordEnergy_bound _ _ h₁ h₂ B (fun _ => hf _)⟩)
    (fun _ => wordEnergy_nonneg _ _ h₁)
    (fun _ => ⟨Real.sqrt_nonneg _,sqrt_swapE_le_L2 _ _ h₁⟩)
    (wordEnergy_restriction_mean w f) (wordEnergy_restriction_mean w g)
    (swapE_sum_restriction_mono w f hw)
end Green17
end
section
namespace Green17
lemma wordEnergy_mask_rectangle {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ):
    wordEnergy w f =
      rectL2Energy (outsideWeight m w) (maskWeight m w) (Function.swap (splitFn m f)):= by
  unfold wordEnergy rectL2Energy
  let e:= (maskWords (S:= S) m).trans (Equiv.prodComm _ _)
  rw [← Fintype.sum_prod_type (fun p:({i:I // i ∉ m} → S) × (↥m → S) =>
    outsideWeight m w p.1 * maskWeight m w p.2 * ‖splitFn m f p.2 p.1‖ ^ 2)]
  apply Fintype.sum_equiv e
  intro x
  dsimp only [e,Equiv.trans_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
  simp only [splitFn,Prod.mk.eta,Equiv.symm_apply_apply]
  rw [mul_comm (outsideWeight m w _)]
  exact congrArg (fun r:ℝ => r * ‖f x‖^2) (maskWords_product_weight m w x).symm
lemma maskEnergy_le_wordL2_sq {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 < w i a):
    maskEnergy m w f f ≤ wordEnergy w f ^ 2:= by
  rw [wordEnergy_mask_rectangle m]
  exact rectEnergy_le_L2_sq_of_positive_weights _ _
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _) _
lemma high_mask_mass {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 < w i a)
    (he:0 < wordEnergy w f):
    let p:ℝ:= (Fintype.card (Finset I):ℝ)⁻¹
    swapE w f f / (2 * wordEnergy w f ^ 2) ≤
      ∑ m:Finset I,if swapE w f f / 2 ≤ maskEnergy m w f f then p else 0:= by
  classical
  dsimp only
  let p:ℝ:= (Fintype.card (Finset I):ℝ)⁻¹
  have hp₀:0 ≤ p:= inv_nonneg.mpr (Nat.cast_nonneg _)
  have hcard:(Fintype.card (Finset I):ℝ) ≠ 0:= by
    exact_mod_cast (Fintype.card_ne_zero:Fintype.card (Finset I) ≠ 0)
  have hsum:(∑ _:Finset I,p) = 1:= by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,p,mul_inv_cancel₀ hcard]
  let q:= swapE w f f
  have hmean:q / 2 + q / 2 ≤ ∑ m:Finset I,p * maskEnergy m w f f:= by
    have H:(∑ m:Finset I,p * maskEnergy m w f f) = q:= by
      rw [← Finset.mul_sum]
      unfold q swapE p
      ring
    rw [H]
    linarith
  have h:= finite_mass_ge_of_mean_ge (fun _:Finset I => p) (fun m => maskEnergy m w f f)
    (fun _ => hp₀) hsum
    (div_nonneg (swapE_nonneg w f f (fun i a => (hw i a).le)) (by norm_num))
    (sq_pos_of_pos he) (fun m => maskEnergy_le_wordL2_sq m w f hw) hmean
  have harith:q/2/(wordEnergy w f ^ 2) = q/(2*wordEnergy w f ^ 2):= by ring
  rw [← harith]
  exact h
lemma fixed_mask_schmidt_peel {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 < w i a)
    (he:0 < wordEnergy w f):
∃(c:ℝ) (a:({i:I // i ∉ m} → S) → ℂ) (b:(↥m → S) → ℂ),
      0 < c ∧ maskEnergy m w f f / wordEnergy w f ≤ c^2 ∧
      wordEnergy w (fun x => f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)) =
        wordEnergy w f - c^2:= by
  let u:= outsideWeight m w
  let v:= maskWeight m w
  let F:= Function.swap (splitFn m f)
  have hs:wordEnergy w f = rectL2Energy u v F:= wordEnergy_mask_rectangle m w f
  obtain ⟨c,a,b,hc,ha,hb,hc',he'⟩:= rectSchmidt_peel u v
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _) (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
    F (hs ▸ he)
  refine ⟨c,a,b,hc,?_,?_⟩
  · rw [hs]
    exact hc'
  · let G (x:I → S):= f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)
    change wordEnergy w G = _
    rw [wordEnergy_mask_rectangle m w G,hs]
    have H:Function.swap (splitFn m G) = fun x y => F x y - (c:ℂ) * (a x * b y):= by
      funext x y
      simp only [Function.swap,splitFn,G,F,Equiv.apply_symm_apply]
    rw [H]
    exact he'
lemma high_mask_quantitative_peel {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 < w i a)
    (he:0 < wordEnergy w f) (hm:swapE w f f / 2 ≤ maskEnergy m w f f):
∃(c:ℝ) (a:({i:I // i ∉ m} → S) → ℂ) (b:(↥m → S) → ℂ),
      0 < c ∧ swapE w f f / (2*wordEnergy w f) ≤ c^2 ∧
      wordEnergy w (fun x => f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)) =
        wordEnergy w f - c^2:= by
  obtain ⟨c,a,b,hc,hc',hr⟩:= fixed_mask_schmidt_peel m w f hw he
  refine ⟨c,a,b,hc,?_,hr⟩
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hm he.le).trans hc'
end Green17
end
section
namespace Green17
lemma exists_top_weight_subset {K:Type*} [DecidableEq K]
    (w:K → ℝ) (S:Finset K) (r:ℕ) (hr:r ≤ S.card):
∃T ⊆ S,T.card = r ∧
∀i ∈ T,∀j ∈ S,j ∉ T → w j ≤ w i:= by
  induction r generalizing S with
  | zero =>
      refine ⟨∅,Finset.empty_subset _,rfl,?_⟩
      simp
  | succ r ih =>
      have hS:S.Nonempty:= Finset.card_pos.mp (by omega)
      obtain ⟨k,hk,hmax⟩:= Finset.exists_max_image S w hS
      have hcard:r ≤ (S.erase k).card:= by
        rw [Finset.card_erase_of_mem hk]
        omega
      obtain ⟨T,hT,hTcard,hordered⟩:= ih (S.erase k) hcard
      have hkT:k ∉ T:= fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      refine ⟨insert k T,Finset.insert_subset hk (fun i hi => (Finset.mem_erase.mp (hT hi)).2),
        ?_,?_⟩
      · rw [Finset.card_insert_of_notMem hkT,hTcard]
      · intro i hi j hj hjT
        rcases Finset.mem_insert.mp hi with he | hi
        · subst i
          exact hmax j hj
        · have hjk:j ≠ k:= fun he => hjT (Finset.mem_insert.mpr (Or.inl he))
          exact hordered i hi j (Finset.mem_erase.mpr ⟨hjk,hj⟩)
            (fun h => hjT (Finset.mem_insert.mpr (Or.inr h)))
lemma fractional_weight_le_top_subset {K:Type*} [Fintype K] [DecidableEq K]
    (w p:K → ℝ) (T:Finset K)
    (hw:∀i,0 ≤ w i) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (hpSum:(∑ i,p i) ≤ T.card)
    (hT:∀i ∈ T,∀j ∉ T,w j ≤ w i):
    (∑ i,w i * p i) ≤ ∑ i ∈ T,w i:= by
  rcases T.eq_empty_or_nonempty with hT₀ | hT₀
  · subst T
    simp only [Finset.card_empty,Nat.cast_zero,Finset.sum_empty] at hpSum ⊢
    have hi (i:K):p i = 0:=
      le_antisymm ((Finset.single_le_sum (fun j _ => (hp j).1) (Finset.mem_univ i)).trans hpSum) (hp i).1
    simp [hi]
  · obtain ⟨a,ha,hmin⟩:= Finset.exists_min_image T w hT₀
    let m:= w a
    have hm:0 ≤ m:= hw a
    have hone (i:K):
        w i * p i ≤ m * p i + if i ∈ T then w i - m else 0:= by
      by_cases hi:i ∈ T
      · have hdiff:0 ≤ w i - m:= sub_nonneg.mpr (hmin i hi)
        have H:= mul_le_of_le_one_right hdiff (hp i).2
        simp only [hi,ite_true]
        linarith
      · have H:= mul_le_mul_of_nonneg_right (hT a ha i hi) (hp i).1
        simpa [hi,m] using H
    have hsum:(∑ i:K,if i ∈ T then w i - m else 0) = ∑ i ∈ T,(w i-m):= by
      rw [← Finset.sum_filter]
      simp
    calc
      _ ≤ ∑ i,(m*p i + if i ∈ T then w i-m else 0):=
        Finset.sum_le_sum fun i _ => hone i
      _ = m*(∑ i,p i) + ∑ i ∈ T,(w i-m):= by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hsum]
      _ ≤ m*T.card + ∑ i ∈ T,(w i-m):=
        add_le_add (mul_le_mul_of_nonneg_left hpSum hm) (le_refl _)
      _ = _:= by
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
        ring
end Green17
end
section
namespace Green17
lemma capturedSchmidt_energy {A B K Q:Type*}
    [Fintype A] [Fintype B] [Fintype K] [Fintype Q] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (F:A → B → ℂ)
    (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ) (q:Q → A → ℂ)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)):
    (∑ y:B,v y * ∑ k:Q,‖wInner u (fun x => F x y) (q k)‖ ^ 2) =
      ∑ i:K,c i^2 * ∑ k:Q,‖wInner u (a i) (q k)‖^2:= by
  have hproj (y:B) (k:Q):
      wInner u (fun x => F x y) (q k) =
        ∑ i,((c i:ℂ) * wInner u (a i) (q k)) * b i y:= by
    have he:(fun x => F x y) = fun x => ∑ i,((c i:ℂ) * b i y) * a i x:= by
      funext x
      rw [hF]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he,wInner_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = ∑ k:Q,∑ y:B,v y * ‖wInner u (fun x => F x y) (q k)‖^2:= by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ k:Q,∑ i:K,‖(c i:ℂ) * wInner u (a i) (q k)‖^2:= by
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [hproj]
      exact weighted_orthonormal_sum_norm_sq v b _ hb
    _ = _:= by
      simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.mul_sum]
      exact Finset.sum_comm
lemma schmidt_rect_orthonormal {A B K:Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (a:K → A → ℂ) (b:K → B → ℂ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (i j:K):
    wInner (fun p:A × B => u p.1 * v p.2)
      (fun p => a i p.1 * b i p.2) (fun p => a j p.1 * b j p.2) =
      if i = j then 1 else 0:= by
  rw [wInner_rect_prod,ha,hb]
  by_cases h:i = j <;> simp [h]
def schmidtTruncation {A B K:Type*}
    (T:Finset K) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ) (x:A) (y:B):ℂ:=
  ∑ i ∈ T,(c i:ℂ) * (a i x * b i y)
lemma truncated_schmidt_residual_energy {A B K:Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) (T:Finset K):
    rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) =
      (∑ i:K,c i^2) - ∑ i ∈ T,c i^2:= by
  let d (i:K):ℂ:= if i ∈ T then 0 else c i
  let W (p:A × B):= u p.1 * v p.2
  let P (i:K) (p:A × B):= a i p.1 * b i p.2
  have hP:∀i j,wInner W (P i) (P j) = if i = j then 1 else 0:=
    schmidt_rect_orthonormal u v a b ha hb
  have he (x:A) (y:B):
      F x y - schmidtTruncation T a b c x y = ∑ i,d i * (a i x * b i y):= by
    rw [hF,schmidtTruncation]
    have hs:(∑ i ∈ Finset.univ \ T,(c i:ℂ) * (a i x * b i y)) +
        (∑ i ∈ T,(c i:ℂ) * (a i x * b i y)) =
        ∑ i,(c i:ℂ) * (a i x * b i y):= Finset.sum_sdiff (Finset.subset_univ T)
    rw [← hs,add_sub_cancel_right]
    have ht:(Finset.univ.filter (fun i:K => i ∉ T)) = Finset.univ \ T:= by ext i; simp
    rw [← ht,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h:i ∈ T <;> simp [d,h]
  unfold rectL2Energy
  simp_rw [he]
  calc
    _ = ∑ p:A × B,W p * ‖∑ i,d i * P i p‖^2:= by simp only [Fintype.sum_prod_type,W,P]
    _ = ∑ i,‖d i‖^2:= weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _:= by
      have h:(∑ i:K,‖d i‖^2) = ∑ i ∈ Finset.univ \ T,c i^2:= by
        have h':(Finset.univ.filter (fun i:K => i ∉ T)) = Finset.univ \ T:= by ext i; simp
        rw [← h',Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi:i ∈ T <;> simp [d,hi,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [h]
      have hg:(∑ i ∈ Finset.univ \ T,c i^2) + (∑ i ∈ T,c i^2) =
          ∑ i,c i^2:= Finset.sum_sdiff (Finset.subset_univ T)
      linarith
end Green17
end
section
namespace Green17
private noncomputable def weightedEuclidean {A:Type*} (u:A → ℝ)
    (x:A → ℂ):EuclideanSpace ℂ A:=
  WithLp.toLp 2 (fun a => (Real.sqrt (u a):ℂ) * x a)
private noncomputable def unweightedEuclidean {A:Type*} (u:A → ℝ)
    (x:EuclideanSpace ℂ A) (a:A):ℂ:=
  x a / (Real.sqrt (u a):ℂ)
private theorem weightedEuclidean_unscale {A:Type*} (u:A → ℝ) (hu:∀a,0 < u a)
    (x:EuclideanSpace ℂ A):
    weightedEuclidean u (unweightedEuclidean u x) = x:= by
  apply PiLp.ext
  intro a
  change (Real.sqrt (u a):ℂ) * (x a / (Real.sqrt (u a):ℂ)) = x a
  field_simp [show (Real.sqrt (u a):ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.2 (hu a)).ne']
private theorem weightedEuclidean_inner {A:Type*} [Fintype A] (u:A → ℝ)
    (hu:∀a,0 ≤ u a) (f g:A → ℂ):
    inner ℂ (weightedEuclidean u g) (weightedEuclidean u f) = wInner u f g:= by
  unfold wInner
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro a _
  change ((Real.sqrt (u a):ℂ) * f a) * star ((Real.sqrt (u a):ℂ) * g a) = _
  have h:((Real.sqrt (u a):ℂ))^2 = (u a:ℂ):= by exact_mod_cast Real.sq_sqrt (hu a)
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,← h]
  ring
private theorem weightedEuclidean_norm_sq {A:Type*} [Fintype A] (u:A → ℝ)
    (hu:∀a,0 ≤ u a) (f:A → ℂ):
    ‖weightedEuclidean u f‖^2 = ∑ a,u a * ‖f a‖^2:= by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro a _
  change ‖(Real.sqrt (u a):ℂ) * f a‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hu a)]
lemma finiteWeightedBessel {A J:Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (u:A → ℝ) (hu:∀a,0 ≤ u a) (v:J → A → ℂ) (x:A → ℂ)
    (hv:∀i j,wInner u (v i) (v j) = if i = j then 1 else 0):
    (∑ i,‖wInner u x (v i)‖^2) ≤ ∑ a,u a * ‖x a‖^2:= by
  let V (i:J):= weightedEuclidean u (v i)
  have ho:Orthonormal ℂ V:= by
    apply orthonormal_iff_ite.2
    intro i j
    change inner ℂ (weightedEuclidean u (v i)) (weightedEuclidean u (v j)) = _
    rw [weightedEuclidean_inner u hu,hv]
    by_cases hij:i = j
    · subst j; simp
    · simp [hij,Ne.symm hij]
  simpa only [V,weightedEuclidean_inner u hu,weightedEuclidean_norm_sq u hu] using
    ho.sum_inner_products_le (s:= Finset.univ) (weightedEuclidean u x)
lemma finiteWeightedOverlap_le_card {A J K:Type*} [Fintype A] [Fintype J]
    [Fintype K] [DecidableEq J] [DecidableEq K]
    (u:A → ℝ) (hu:∀a,0 ≤ u a) (v:J → A → ℂ) (q:K → A → ℂ)
    (hv:∀i j,wInner u (v i) (v j) = if i = j then 1 else 0)
    (hq:∀i j,wInner u (q i) (q j) = if i = j then 1 else 0):
    (∑ i,∑ k,‖wInner u (v i) (q k)‖^2) ≤ (Fintype.card K:ℝ):= by
  rw [Finset.sum_comm]
  have hconj (f g:A → ℂ):star (wInner u f g) = wInner u g f:= by
    rw [← weightedEuclidean_inner u hu,← weightedEuclidean_inner u hu]
    exact inner_conj_symm _ _
  calc
    _ ≤ ∑ k:K,(1:ℝ):= by
      apply Finset.sum_le_sum
      intro k _
      have hb:= finiteWeightedBessel u hu v (q k) hv
      have hn:(∑ a,u a * ‖q k a‖ ^ 2) = 1:= by
        apply Complex.ofReal_injective
        rw [← wInner_self,hq]
        simp
      rw [hn] at hb
      have hh (i:J):‖wInner u (v i) (q k)‖ =
          ‖wInner u (q k) (v i)‖:= by
        rw [← hconj,norm_star]
      simpa only [hh] using hb
    _ = _:= by simp
lemma weightedProjectionRank {A J:Type*} [Fintype A] [Fintype J]
    (u:A → ℝ) (hu:∀a,0 < u a) (l:J → A → ℂ):
∃(d:ℕ) (q:Fin d → A → ℂ),d ≤ Fintype.card J ∧
      (∀i j,wInner u (q i) (q j) = if i = j then 1 else 0) ∧
      (∀x:A → ℂ,(∑ k,‖wInner u x (q k)‖^2) ≤ ∑ a,u a * ‖x a‖^2) ∧
      (∀(x:A → ℂ) (c:J → ℂ),
        (∑ a,u a * ‖x a‖^2) - (∑ k,‖wInner u x (q k)‖^2) ≤
          ∑ a,u a * ‖x a - ∑ j,c j * l j a‖^2):= by
  classical
  let W:= EuclideanSpace ℂ A
  let L (j:J):W:= weightedEuclidean u (l j)
  let K:Submodule ℂ W:= Submodule.span ℂ (Set.range L)
  let d:= Module.finrank ℂ K
  let b:OrthonormalBasis (Fin d) ℂ K:= stdOrthonormalBasis ℂ K
  let q (k:Fin d):= unweightedEuclidean u (b k:W)
  have hn (a:A):0 ≤ u a:= (hu a).le
  have hscale (k:Fin d):weightedEuclidean u (q k) = (b k:W):=
    weightedEuclidean_unscale u hu _
  have hd:d ≤ Fintype.card J:= by
    have hset:Set.range L = ↑(Finset.univ.image L):= by ext j; simp
    change Module.finrank ℂ (Submodule.span ℂ (Set.range L)) ≤ _
    rw [hset]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have hq (i j:Fin d):wInner u (q i) (q j) = if i = j then 1 else 0:= by
    rw [← weightedEuclidean_inner u hn,hscale,hscale]
    change inner ℂ (b j) (b i) = _
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases he:i = j
    · subst j; simp
    · simp [he,Ne.symm he]
  refine ⟨d,q,hd,hq,fun x => finiteWeightedBessel u hn q x hq,?_⟩
  intro x c
  let X:W:= weightedEuclidean u x
  let Y:W:= weightedEuclidean u (fun a => ∑ j,c j * l j a)
  have hYeq:Y = ∑ j,c j • L j:= by
    apply PiLp.ext
    intro a
    change (PiLp.projₗ (𝕜:= ℂ) 2 (fun _:A => ℂ) a) Y = (PiLp.projₗ (𝕜:= ℂ) 2 (fun _:A => ℂ) a) (∑ j,c j • L j)
    rw [map_sum]
    simp only [map_smul]
    change (Real.sqrt (u a):ℂ) * (∑ j,c j * l j a) =
      ∑ j,c j * ((Real.sqrt (u a):ℂ) * l j a)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hY:Y ∈ K:= by
    rw [hYeq]
    exact K.sum_mem fun j _ => K.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hdifference:X - Y = weightedEuclidean u (fun a => x a - ∑ j,c j * l j a):= by
    apply PiLp.ext
    intro a
    change (Real.sqrt (u a):ℂ) * x a - (Real.sqrt (u a):ℂ) * (∑ j,c j * l j a) =
      (Real.sqrt (u a):ℂ) * (x a - ∑ j,c j * l j a)
    ring
  have hcap:(∑ k,‖wInner u x (q k)‖^2) =
      ‖K.orthogonalProjectionOnto X‖^2:= by
    rw [← b.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro k _
    rw [← weightedEuclidean_inner u hn,hscale]
    change ‖inner ℂ (b k:W) X‖^2 = ‖inner ℂ (b k) (K.orthogonalProjectionOnto X)‖^2
    rw [K.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hmin:‖X - K.starProjection X‖ ≤ ‖X-Y‖:= by
    rw [K.starProjection_minimal]
    apply ciInf_le (c:= (⟨Y,hY⟩:K))
    exact ⟨0,by rintro a ⟨y,rfl⟩; exact norm_nonneg _⟩
  have hpy:= Submodule.norm_sq_eq_add_norm_sq_starProjection X K
  rw [Submodule.starProjection_orthogonal] at hpy
  rw [hcap,← weightedEuclidean_norm_sq u hn x,
    ← weightedEuclidean_norm_sq u hn,← hdifference]
  change ‖X‖^2 - ‖K.orthogonalProjectionOnto X‖^2 ≤ ‖X - Y‖^2
  change ‖X‖^2 = ‖K.orthogonalProjectionOnto X‖^2 + ‖X - K.starProjection X‖^2 at hpy
  nlinarith [norm_nonneg (X - K.starProjection X),norm_nonneg (X - Y)]
end Green17
end
section
namespace Green17
open Classical
lemma schmidt_top_residual_le_separated {A B K R:Type*}
    [Fintype A] [Fintype B] [Fintype K] [Fintype R] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (hu:∀x,0 < u x) (hv:∀y,0 ≤ v y)
    (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y))
    (hc:(∑ i,c i^2) = rectL2Energy u v F)
    (r:ℕ) (T:Finset K)
    (hT:∀p:K → ℝ,(∀i,0 ≤ p i ∧ p i ≤ 1) → (∑ i,p i) ≤ r →
      (∑ i,c i^2 * p i) ≤ ∑ i ∈ T,c i^2)
    (hr:Fintype.card R ≤ r) (l:R → A → ℂ) (k:R → B → ℂ):
    rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) ≤
      rectL2Energy u v (fun x y => F x y - ∑ j:R,l j x * k j y):= by
  obtain ⟨d,q,hd,hq,hcontract,hres⟩:= weightedProjectionRank u hu l
  let p (i:K):= ∑ t:Fin d,‖wInner u (a i) (q t)‖ ^ 2
  have hp (i:K):0 ≤ p i ∧ p i ≤ 1:= by
    have hnorm (i:K):(∑ x,u x * ‖a i x‖^2) = 1:= by
      have hh:= ha i i
      simp only [ite_true,wInner_self] at hh
      exact_mod_cast hh
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,(hcontract (a i)).trans_eq (hnorm i)⟩
  have hP:(∑ i,p i) ≤ r:= by
    have H:= finiteWeightedOverlap_le_card u (fun x => (hu x).le) a q ha hq
    rw [Fintype.card_fin] at H
    exact H.trans (by exact_mod_cast (hd.trans hr))
  have hcapture:(∑ y:B,v y * ∑ t:Fin d,
      ‖wInner u (fun x => F x y) (q t)‖^2) =
      ∑ i,c i^2 * p i:= capturedSchmidt_energy u v F a b c q hb hF
  have hcolumn (y:B):
      (∑ x:A,u x * ‖F x y‖^2) -
          (∑ t:Fin d,‖wInner u (fun x => F x y) (q t)‖^2) ≤
        ∑ x:A,u x * ‖F x y - ∑ j:R,l j x * k j y‖^2:= by
    have h:= hres (fun x => F x y) (fun j => k j y)
    have he (x:A):(∑ j:R,k j y * l j x) = ∑ j:R,l j x * k j y:= by
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simpa only [he] using h
  have hmatrix:
      rectL2Energy u v F - (∑ i,c i^2 * p i) ≤
        rectL2Energy u v (fun x y => F x y - ∑ j:R,l j x * k j y):= by
    have hE:(∑ y:B,v y * ∑ x:A,u x * ‖F x y‖^2) = rectL2Energy u v F:= by
      unfold rectL2Energy
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    calc
      _ = ∑ y:B,v y * ((∑ x:A,u x * ‖F x y‖^2) -
          ∑ t:Fin d,‖wInner u (fun x => F x y) (q t)‖^2):= by
        simp only [mul_sub,Finset.sum_sub_distrib,hE,hcapture]
      _ ≤ ∑ y:B,v y * ∑ x:A,u x * ‖F x y - ∑ j:R,l j x * k j y‖^2:=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcolumn y) (hv y)
      _ = _:= by
        unfold rectL2Energy
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← mul_assoc,mul_comm (v y)]
  rw [truncated_schmidt_residual_energy u v F a b c ha hb hF T,hc]
  exact (sub_le_sub_left (hT p hp hP) _).trans hmatrix
lemma weightedEckartYoung {A B:Type} [Fintype A] [Fintype B]
    (u:A → ℝ) (v:B → ℝ) (hu:∀x,0 < u x) (hv:∀y,0 < v y)
    (F:A → B → ℂ) (r:ℕ):
∃(eig:A → ℝ) (c:{i // 0 < eig i} → ℝ)
      (a:{i // 0 < eig i} → A → ℂ) (b:{i // 0 < eig i} → B → ℂ)
      (T:Finset {i // 0 < eig i}),
      T.card ≤ r ∧
      (∀i,0 < c i) ∧
      (∀i j,wInner u (a i) (a j) = if i = j then 1 else 0) ∧
      (∀i j,wInner v (b i) (b j) = if i = j then 1 else 0) ∧
      (∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) ∧
      (∀i ∈ T,∀j ∉ T,c j^2 ≤ c i^2) ∧
      (∀{R:Type} [Fintype R],Fintype.card R ≤ r →∀(l:R → A → ℂ) (k:R → B → ℂ),
        rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) ≤
          rectL2Energy u v (fun x y => F x y - ∑ j,l j x * k j y)):= by
  classical
  obtain ⟨eig,c,a,b,hc₀,ha,hb,hF,hc⟩:= weightedSchmidt u v hu hv F
  let K:= {i:A // 0 < eig i}
  let W (i:K):= c i^2
  obtain ⟨T,_,hcard,hord⟩:= exists_top_weight_subset W (Finset.univ:Finset K) (min r (Fintype.card K))
    (by rw [Finset.card_univ]; exact min_le_right _ _)
  have hT₁:T.card ≤ r:= hcard.le.trans (min_le_left _ _)
  have hord' (i:K) (hi:i ∈ T) (j:K) (hj:j ∉ T):W j ≤ W i:=
    hord i hi j (Finset.mem_univ j) hj
  refine ⟨eig,c,a,b,T,hT₁,hc₀,ha,hb,hF,hord',?_⟩
  intro R _ hr l k
  have hA (i j:K):wInner u (a i) (a j) = if i = j then 1 else 0:= by
    by_cases h:i = j <;> simpa [h] using ha i j
  have hB (i j:K):wInner v (b i) (b j) = if i = j then 1 else 0:= by
    by_cases h:i = j <;> simpa [h] using hb i j
  apply schmidt_top_residual_le_separated u v hu (fun y => (hv y).le) F a b c hA hB hF hc r T _ hr l k
  intro p hp hsum
  apply fractional_weight_le_top_subset W p T (fun i => sq_nonneg (c i)) hp _ hord'
  rw [hcard,Nat.cast_min]
  apply le_min hsum
  simpa using (Finset.sum_le_sum (s:= (Finset.univ:Finset K)) fun i _ => (hp i).2)
end Green17
end
section
namespace Green17
def agreementMask {I:Type*} [Fintype I] [DecidableEq I]
    (s t:Finset I):Finset I:=
  (s ∩ t) ∪ ((Finset.univ \ s) ∩ (Finset.univ \ t))
lemma mem_agreementMask {I:Type*} [Fintype I] [DecidableEq I]
    (s t:Finset I) (i:I):
    i ∈ agreementMask s t ↔ (i ∈ s ↔ i ∈ t):= by
  by_cases hs:i ∈ s <;> by_cases ht:i ∈ t <;> simp [agreementMask,hs,ht]
lemma agreementMask_involutive {I:Type*} [Fintype I] [DecidableEq I] (s:Finset I):
    Function.Involutive (agreementMask s):= by
  intro t
  ext i
  by_cases hs:i ∈ s <;> simp only [mem_agreementMask,hs,true_iff,false_iff,not_not]
lemma agreementMask_uniform {I A:Type*} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (s:Finset I) (f:Finset I → A):
    (∑ t,f (agreementMask s t)) = ∑ t,f t:=
  Fintype.sum_equiv ((agreementMask_involutive s).toPerm _) _ _ (fun _ => rfl)
end Green17
end
section
namespace Green17
def MaskRank {I S K:Type*} [DecidableEq I] [Fintype K]
    (m:Finset I) (f:(I → S) → ℂ):Prop:=
∃(a:K → (↥m → S) → ℂ) (b:K → ({i:I // i ∉ m} → S) → ℂ),
∀x,f x = ∑ k,a k (maskWords m x).1 * b k (maskWords m x).2
lemma maskRank_add {I S K L:Type*} [DecidableEq I] [Fintype K] [Fintype L]
    (m:Finset I) (f g:(I → S) → ℂ)
    (hf:MaskRank (K:= K) m f) (hg:MaskRank (K:= L) m g):
    MaskRank (K:= K ⊕ L) m (fun x => f x + g x):= by
  obtain ⟨a,b,ha⟩:= hf
  obtain ⟨c,d,hc⟩:= hg
  refine ⟨Sum.elim a c,Sum.elim b d,?_⟩
  intro x
  dsimp only
  rw [Fintype.sum_sum_type,ha,hc]
  rfl
def pullMask {I:Type*} [DecidableEq I] (keep m:Finset I):Finset ↥keep:=
  Finset.univ.filter fun i => i.1 ∈ m
@[simp] theorem mem_pullMask {I:Type*} [DecidableEq I]
    (keep m:Finset I) (i:↥keep):i ∈ pullMask keep m ↔ i.1 ∈ m:= by simp [pullMask]
def sliceMask {I S:Type*} [DecidableEq I] (keep:Finset I)
    (z:{i:I // i ∉ keep} → S) (f:(I → S) → ℂ) (x:↥keep → S):ℂ:=
  f ((maskWords keep).symm (x,z))
lemma maskRank_restrict {I S K:Type*} [DecidableEq I] [Fintype K]
    (m keep:Finset I) (z:{i:I // i ∉ keep} → S) (f:(I → S) → ℂ)
    (hf:MaskRank (K:= K) m f):
    MaskRank (K:= K) (pullMask keep m) (sliceMask keep z f):= by
  obtain ⟨a,b,h⟩:= hf
  let liftIn (x:↥(pullMask keep m) → S) (i:↥m):=
    if hi:i.1 ∈ keep then x ⟨⟨i.1,hi⟩,(mem_pullMask keep m _).2 i.2⟩ else z ⟨i.1,hi⟩
  let liftOut (x:{i:↥keep // i ∉ pullMask keep m} → S) (i:{i:I // i ∉ m}):=
    if hi:i.1 ∈ keep then x ⟨⟨i.1,hi⟩,fun hm => i.2 ((mem_pullMask keep m _).1 hm)⟩
      else z ⟨i.1,hi⟩
  refine ⟨fun k x => a k (liftIn x),fun k x => b k (liftOut x),?_⟩
  intro x
  unfold sliceMask
  rw [h]
  have hI:liftIn (maskWords (pullMask keep m) x).1 =
        (maskWords m ((maskWords keep).symm (x,z))).1:= by
    funext i
    by_cases hi:i.1 ∈ keep <;> simp [liftIn,maskWords,hi]
  have hO:liftOut (maskWords (pullMask keep m) x).2 =
        (maskWords m ((maskWords keep).symm (x,z))).2:= by
    funext i
    by_cases hi:i.1 ∈ keep <;> simp [liftOut,maskWords,hi]
  dsimp only
  rw [hI,hO]
lemma pullMask_agreement_eq {I:Type*} [Fintype I] [DecidableEq I] (s t:Finset I):
    pullMask (agreementMask s t) s = pullMask (agreementMask s t) t:= by
  ext i
  rw [mem_pullMask,mem_pullMask]
  exact (mem_agreementMask s t i.1).1 i.2
lemma maskRank_agreement_add {I S K L:Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [Fintype L] (s t:Finset I)
    (z:{i:I // i ∉ agreementMask s t} → S) (f g:(I → S) → ℂ)
    (hf:MaskRank (K:= K) s f) (hg:MaskRank (K:= L) t g):
    MaskRank (K:= K ⊕ L) (pullMask (agreementMask s t) s)
      (sliceMask (agreementMask s t) z (fun x => f x + g x)):= by
  have hf':= maskRank_restrict s (agreementMask s t) z f hf
  have hg':= maskRank_restrict t (agreementMask s t) z g hg
  rw [← pullMask_agreement_eq s t] at hg'
  exact maskRank_add _ _ _ hf' hg'
end Green17
end
section
namespace Green17
def MaskRankLE {I S:Type*} [DecidableEq I]
    (r:ℕ) (m:Finset I) (f:(I → S) → ℂ):Prop:=
∃d ≤ r,MaskRank (K:= Fin d) m f
lemma maskRank_index_equiv {I S K L:Type*} [DecidableEq I] [Fintype K] [Fintype L]
    (e:K ≃ L) (m:Finset I) (f:(I → S) → ℂ) (hf:MaskRank (K:= K) m f):
    MaskRank (K:= L) m f:= by
  obtain ⟨a,b,h⟩:= hf
  refine ⟨a ∘ e.symm,b ∘ e.symm,?_⟩
  intro x
  rw [h]
  apply Fintype.sum_equiv e
  intro k
  simp
lemma maskRankLE_zero {I S:Type*} [DecidableEq I] (r:ℕ) (m:Finset I):
    MaskRankLE r m (fun _:I → S => (0:ℂ)):= by
  refine ⟨0,Nat.zero_le _,fun _ => 0,fun _ => 0,?_⟩
  simp
lemma maskRankLE_one {I S:Type*} [DecidableEq I] (m:Finset I)
    (a:(↥m → S) → ℂ) (b:({i:I // i ∉ m} → S) → ℂ):
    MaskRankLE 1 m (fun x => a (maskWords m x).1 * b (maskWords m x).2):= by
  refine ⟨1,le_rfl,fun _ => a,fun _ => b,?_⟩
  simp
lemma maskRankLE_agreement_add {I S:Type*} [Fintype I] [DecidableEq I]
    (s t:Finset I) (r d:ℕ)
    (z:{i:I // i ∉ agreementMask s t} → S) (f g:(I → S) → ℂ)
    (hf:MaskRankLE r s f) (hg:MaskRankLE d t g):
    MaskRankLE (r+d) (pullMask (agreementMask s t) s)
      (sliceMask (agreementMask s t) z (fun x => f x + g x)):= by
  obtain ⟨k,hk,hF⟩:= hf
  obtain ⟨l,hl,hG⟩:= hg
  have H:= maskRank_agreement_add s t z f g hF hG
  exact ⟨k+l,Nat.add_le_add hk hl,maskRank_index_equiv finSumFinEquiv _ _ H⟩
end Green17
end
section
namespace Green17
open Classical
def IsTopMaskSchmidt {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f G:(I → S) → ℂ) (r:ℕ):Prop:=
∃(eig:({i:I // i ∉ m} → S) → ℝ)
    (c:{k // 0 < eig k} → ℝ)
    (a:{k // 0 < eig k} → ({i:I // i ∉ m} → S) → ℂ)
    (b:{k // 0 < eig k} → (↥m → S) → ℂ)
    (T:Finset {k // 0 < eig k}),
    T.card ≤ r ∧ (∀i,0 < c i) ∧
    (∀i j,wInner (outsideWeight m w) (a i) (a j) = if i = j then 1 else 0) ∧
    (∀i j,wInner (maskWeight m w) (b i) (b j) = if i = j then 1 else 0) ∧
    (∀x y,f ((maskWords m).symm (y,x)) = ∑ i,(c i:ℂ) * (a i x * b i y)) ∧
    (∀i ∈ T,∀j ∉ T,c j^2 ≤ c i^2) ∧
    (∀z,G z = schmidtTruncation T a b c (maskWords m z).2 (maskWords m z).1)
lemma optimalMaskRank_certified {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 < w i a) (r:ℕ):
∃G:(I → S) → ℂ,IsTopMaskSchmidt m w f G r ∧ MaskRankLE r m G ∧
      (∀H,MaskRankLE r m H →
        wordEnergy w (fun x => f x - G x) ≤ wordEnergy w (fun x => f x - H x)) ∧
      wordEnergy w (fun x => f x-G x) ≤ wordEnergy w f:= by
  classical
  let u:= outsideWeight m w
  let v:= maskWeight m w
  let F:= Function.swap (splitFn m f)
  obtain ⟨eig,c,a,b,T,hT,hc,ha,hb,hF,hord,hopt⟩:=
    weightedEckartYoung u v (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
      (fun _ => Finset.prod_pos fun i _ => hw i.1 _) F r
  let K:= {j:({i:I // i ∉ m} → S) // 0 < eig j}
  let G (x:I → S):= schmidtTruncation T a b c (maskWords m x).2 (maskWords m x).1
  have hg:MaskRankLE r m G:= by
    have hs:MaskRank (K:= ↥T) m G:= by
      refine ⟨fun j x => (c j.1:ℂ) * b j.1 x,fun j y => a j.1 y,?_⟩
      intro x
      unfold G schmidtTruncation
      dsimp only
      rw [Finset.sum_coe_sort T (fun j => (c j:ℂ) * b j (maskWords m x).1 * a j (maskWords m x).2)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hcard:Fintype.card (↥T) = T.card:= Fintype.card_coe _
    exact ⟨Fintype.card (↥T),hcard.le.trans hT,maskRank_index_equiv (Fintype.equivFin ↥T) _ _ hs⟩
  have hsplit (H:(I → S) → ℂ):
      Function.swap (splitFn m (fun x => f x-H x)) =
        fun x y => F x y-H ((maskWords m).symm (y,x)):= rfl
  have hgoal (H:(I → S) → ℂ) (hH:MaskRankLE r m H):
      wordEnergy w (fun x => f x-G x) ≤ wordEnergy w (fun x => f x-H x):= by
    obtain ⟨d,hd,hD⟩:= hH
    obtain ⟨a',b',hH'⟩:= hD
    rw [wordEnergy_mask_rectangle m w (fun x => f x-G x),
      wordEnergy_mask_rectangle m w (fun x => f x-H x),hsplit G,hsplit H]
    have he (x:{i:I // i ∉ m} → S) (y:↥m → S):
        H ((maskWords m).symm (y,x)) = ∑ j:Fin d,b' j x * a' j y:= by
      rw [hH',Equiv.apply_symm_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hG' (x:{i:I // i ∉ m} → S) (y:↥m → S):
        G ((maskWords m).symm (y,x)) = schmidtTruncation T a b c x y:= by
      unfold G
      rw [Equiv.apply_symm_apply]
    simp_rw [he,hG']
    exact hopt (R:= Fin d) (by simpa only [Fintype.card_fin] using hd) b' a'
  have hcert:IsTopMaskSchmidt m w f G r:=
    ⟨eig,c,a,b,T,hT,hc,
      (fun i j => by by_cases he:i = j <;> simpa [he] using ha i j),
      (fun i j => by by_cases he:i = j <;> simpa [he] using hb i j),
      hF,hord,fun _ => rfl⟩
  exact ⟨G,hcert,hg,hgoal,by simpa only [sub_zero] using hgoal (fun _ => 0) (maskRankLE_zero r m)⟩
lemma optimalMaskRank {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i a,0 < w i a) (r:ℕ):
∃G:(I → S) → ℂ,MaskRankLE r m G ∧
      (∀H,MaskRankLE r m H →
        wordEnergy w (fun x => f x - G x) ≤ wordEnergy w (fun x => f x - H x)) ∧
      wordEnergy w (fun x => f x-G x) ≤ wordEnergy w f:= by
  obtain ⟨G,_,hG⟩:= optimalMaskRank_certified m w f hw r
  exact ⟨G,hG⟩
end Green17
end
section
namespace Green17
def outsideInsideEquiv {I:Type*} [DecidableEq I] (m:Finset I):
    ({i:I // i ∉ m} ⊕ ↥m) ≃ I:=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i => i ∈ m))
@[simp] theorem outsideInsideEquiv_inl {I:Type*} [DecidableEq I] (m:Finset I)
    (i:{i:I // i ∉ m}):outsideInsideEquiv m (Sum.inl i) = i.1:= rfl
@[simp] theorem outsideInsideEquiv_inr {I:Type*} [DecidableEq I] (m:Finset I)
    (i:↥m):outsideInsideEquiv m (Sum.inr i) = i.1:= rfl
lemma wordReindex_outsideInside {I S:Type*} [DecidableEq I] (m:Finset I)
    (z:{i:I // i ∉ m} → S) (x:↥m → S):
    wordReindex (outsideInsideEquiv m) (Sum.elim z x) = (maskWords m).symm (x,z):= by
  let e:= outsideInsideEquiv m
  funext i
  by_cases h:i ∈ m
  · have he:(outsideInsideEquiv m).symm i = Sum.inr ⟨i,h⟩:= e.symm_apply_eq.mpr rfl
    simp only [wordReindex_apply,maskWords,Equiv.symm_mk,Equiv.coe_fn_mk,he,h,dite_true,Sum.elim_inr]
  · have he:(outsideInsideEquiv m).symm i = Sum.inl ⟨i,h⟩:= e.symm_apply_eq.mpr rfl
    simp only [wordReindex_apply,maskWords,Equiv.symm_mk,Equiv.coe_fn_mk,he,h,dite_false,Sum.elim_inl]
lemma mask_restriction_potential_mass {I S:Type} [Fintype I] [Fintype S] [DecidableEq I]
    (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ) (C δ B:ℝ)
    (hw:∀i a,0 ≤ w i a) (hw₁:∀i,∑ a,w i a = 1)
    (hC:0 < C) (hδ:0 < δ) (hB:0 < B) (hf:∀x,‖f x‖ ≤ B)
    (hfE:0 < wordEnergy w f):
    let v:↥m → S → ℝ:= fun i => w i.1
    let E:= wordEnergy w f
    let G:= wordEnergy w g
    let e (z:{i:I // i ∉ m} → S):= wordEnergy v (sliceMask m z f)
    let d (z:{i:I // i ∉ m} → S):= wordEnergy v (sliceMask m z g)
    let s (z:{i:I // i ∉ m} → S):=
      √(swapE v (sliceMask m z f) (sliceMask m z f))
    let Φ:= (C*√(swapE w f f)-G)/E
    let K:= C+2*δ+G/E
    δ*E/(K*B^2) ≤ ∑ z,if Φ-2*δ ≤ (C*s z-d z)/e z ∧ δ*E/K ≤ e z
      then outsideWeight m w z else 0:= by
  classical
  let e:= outsideInsideEquiv m
  let W (i:{i:I // i ∉ m} ⊕ ↥m):= w (e i)
  let F (h:(I → S) → ℂ) (x:({i:I // i ∉ m} ⊕ ↥m) → S):= h (wordReindex e x)
  have hRi (x:({i:I // i ∉ m} ⊕ ↥m) → S):
      (wordReindex e.symm).symm x = wordReindex e x:= by funext i; rfl
  have hL (h:(I → S) → ℂ):wordEnergy W (F h) = wordEnergy w h:= by
    simpa only [W,F,hRi,Equiv.symm_symm] using wordEnergy_reindex e.symm w h
  have hS:swapE W (F f) (F f) = swapE w f f:= by
    simpa only [W,F,hRi,Equiv.symm_symm] using swapE_reindex e.symm w f f
  have hRestr (h:(I → S) → ℂ) (z:{i:I // i ∉ m} → S):
      restrictSumLeft (F h) z = sliceMask m z h:= by
    funext x
    simp only [restrictSumLeft,F,e,wordReindex_outsideInside,sliceMask]
  have H:= word_restriction_potential_mass W (F f) (F g) C δ B
    (fun i a => hw (e i) a) (fun i => hw₁ (e i)) hC hδ hB
    (fun x => hf (wordReindex e x)) (by rwa [hL])
  dsimp only at H ⊢
  simp_rw [hL,hS,hRestr] at H
  simp only [W,e,outsideInsideEquiv_inl,outsideInsideEquiv_inr,outsideWeight] at H ⊢
  refine H.trans_eq ?_
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp_all
end Green17
end
section
namespace Green17
lemma peel_and_restrict_potential_gain {C γ s E G G' newPotential:ℝ}
    (hE:0 < E) (hpeel:G' ≤ G-γ^2*E/2)
    (hrestrict:(C*s-G')/E-γ^2/4 ≤ newPotential):
    (C*s-G)/E+γ^2/4 ≤ newPotential:= by
  have H:(C*s-G)/E+γ^2/2 ≤ (C*s-G')/E:= by
    apply (le_div_iff₀ hE).2
    have hcancel:(C*s-G)/E*E = C*s-G:= div_mul_cancel₀ _ hE.ne'
    rw [add_mul,hcancel]
    nlinarith
  linarith
end Green17
end
section
namespace Green17
def swapPotential {I S:Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (w:I → S → ℝ) (f G:(I → S) → ℂ) (C:ℝ):ℝ:=
  (C * √(swapE w f f) - wordEnergy w (fun x => f x-G x)) / wordEnergy w f
lemma iteration_high_mask_mass {I S:Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w:I → S → ℝ) (f D:(I → S) → ℂ) (γ:ℝ)
    (hw:∀i a,0 < w i a) (hγ:0 < γ) (hE:0 < wordEnergy w f)
    (hD:wordEnergy w D ≤ wordEnergy w f)
    (hbig:γ*wordEnergy w f ≤ √(swapE w D D)):
    γ^2/2 ≤ ∑ t:Finset I,if swapE w D D/2 ≤ maskEnergy t w D D
      then (Fintype.card (Finset I):ℝ)⁻¹ else 0:= by
  have hw₀ (i x):0 ≤ w i x:= (hw i x).le
  have hDpos:0 < wordEnergy w D:=
    (mul_pos hγ hE).trans_le (hbig.trans (sqrt_swapE_le_L2 w D hw₀))
  have hq:= pow_le_pow_left₀ (mul_nonneg hγ.le hE.le) hbig 2
  rw [mul_pow,Real.sq_sqrt (swapE_nonneg w D D hw₀)] at hq
  have H:γ^2/2 ≤ swapE w D D/(2*wordEnergy w D^2):= by
    apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hDpos))).2
    have hh:= mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDpos.le hD 2) (sq_nonneg γ)
    nlinarith
  exact H.trans (high_mask_mass w D hw hDpos)
end Green17
end
section
namespace Green17
def isGoodFrozenStep {I S:Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t:Finset I) (w:I → S → ℝ) (f G:(I → S) → ℂ) (r:ℕ) (C γ:ℝ)
    (z:{i:I // i ∉ agreementMask s t} → S):Prop:=
  let m:= agreementMask s t
  let w':↥m → S → ℝ:= fun i => w i.1
  let f':= sliceMask m z f
∃G':(↥m → S) → ℂ,
    MaskRankLE (r+1) (pullMask m s) G' ∧
    (γ^2/8)*wordEnergy w f/(C+γ^2/4+1) ≤ wordEnergy w' f' ∧
    swapPotential w f G C + γ^2/4 ≤ swapPotential w' f' G' C ∧
    wordEnergy w' (fun x => f' x-G' x) ≤ wordEnergy w' f'
open Classical
lemma frozen_step_success_mass {I S:Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t:Finset I) (w:I → S → ℝ) (f G:(I → S) → ℂ) (r:ℕ)
    (C γ B:ℝ) (hw:∀i a,0 < w i a) (hw₁:∀i,∑ a,w i a = 1)
    (hC:0 < C) (hγ:0 < γ) (hB:0 < B) (hf:∀x,‖f x‖ ≤ B)
    (hfE:0 < wordEnergy w f) (hr:MaskRankLE r s G)
    (hD:wordEnergy w (fun x => f x-G x) ≤ wordEnergy w f)
    (hbig:γ*wordEnergy w f ≤ √(swapE w (fun x => f x-G x) (fun x => f x-G x)))
    (ht:swapE w (fun x => f x-G x) (fun x => f x-G x) / 2 ≤
      maskEnergy t w (fun x => f x-G x) (fun x => f x-G x)):
    let m:= agreementMask s t
    (γ^2/8)*wordEnergy w f/((C+γ^2/4+1)*B^2) ≤
      ∑ z:{i:I // i ∉ m} → S,if isGoodFrozenStep s t w f G r C γ z
        then outsideWeight m w z else 0:= by
  classical
  let E:= wordEnergy w f
  let D (x:I → S):= f x-G x
  let R:= wordEnergy w D
  let q:= swapE w D D
  let δ:= γ^2/8
  have hw₀ (i x):0 ≤ w i x:= (hw i x).le
  have hR:0 < R:= (mul_pos hγ hfE).trans_le
    (hbig.trans (sqrt_swapE_le_L2 w D hw₀))
  have hq:γ^2*E^2 ≤ q:= by
    have H:= pow_le_pow_left₀ (mul_nonneg hγ.le hfE.le) hbig 2
    rw [mul_pow,Real.sq_sqrt (swapE_nonneg w D D hw₀)] at H
    exact H
  obtain ⟨c,a,b,hc,hc₂,hres⟩:= high_mask_quantitative_peel t w D hw hR ht
  let P (x:I → S):= (c:ℂ) * (a (maskWords t x).2 * b (maskWords t x).1)
  let D' (x:I → S):= D x - P x
  have hP:MaskRankLE 1 t P:= by
    have hfun:P = fun x => b (maskWords t x).1 * ((c:ℂ) * a (maskWords t x).2):= by
      funext x
      dsimp only [P]
      ring
    rw [hfun]
    exact maskRankLE_one t b (fun y => (c:ℂ) * a y)
  have hdrop:wordEnergy w D' ≤ R-γ^2*E/2:= by
    have H:γ^2*E/2 ≤ q/(2*R):= by
      apply (le_div_iff₀ (mul_pos (by norm_num) hR)).2
      have hh:= mul_le_mul_of_nonneg_left hD (mul_nonneg (sq_nonneg γ) hfE.le)
      dsimp only [E,R,D,q] at hh hq ⊢
      nlinarith
    change wordEnergy w D' = R-c^2 at hres
    rw [hres]
    linarith [H.trans hc₂]
  let m:= agreementMask s t
  let w':↥m → S → ℝ:= fun i => w i.1
  have hδ:0 < δ:= div_pos (sq_pos_of_pos hγ) (by norm_num)
  let A (z:{i:I // i ∉ m} → S):=
    (C*√(swapE w f f)-wordEnergy w D')/E-2*δ ≤
      (C*√(swapE w' (sliceMask m z f) (sliceMask m z f))-
        wordEnergy w' (sliceMask m z D'))/wordEnergy w' (sliceMask m z f) ∧
    δ*E/(C+2*δ+wordEnergy w D'/E) ≤ wordEnergy w' (sliceMask m z f)
  have hgood (z:{i:I // i ∉ m} → S) (hz:A z):isGoodFrozenStep s t w f G r C γ z:= by
    obtain ⟨hpot,he'⟩:= hz
    let f':= sliceMask m z f
    let Q:= sliceMask m z (fun x => G x+P x)
    have hQ:MaskRankLE (r+1) (pullMask m s) Q:= maskRankLE_agreement_add s t r 1 z G P hr hP
    obtain ⟨G',hG',hopt,henergy⟩:= optimalMaskRank (pullMask m s) w' f'
      (fun i a => hw i.1 a) (r+1)
    have he0:0 ≤ wordEnergy w D':= wordEnergy_nonneg w D' hw₀
    have hratio:wordEnergy w D'/E ≤ 1:= by
      apply (div_le_iff₀ hfE).2
      rw [one_mul]
      change R ≤ E at hD
      linarith [mul_nonneg (sq_nonneg γ) hfE.le]
    have hden:0 < C+2*δ+wordEnergy w D'/E:= by
      linarith [div_nonneg he0 hfE.le]
    have hden':C+2*δ+wordEnergy w D'/E ≤ C+γ^2/4+1:= by
      dsimp only [δ]
      linarith
    have hElower:δ*E/(C+γ^2/4+1) ≤ wordEnergy w' f':=
      (div_le_div_of_nonneg_left (mul_nonneg hδ.le hfE.le) hden hden').trans he'
    have hE':0 < wordEnergy w' f':=
      (div_pos (mul_pos hδ hfE) (hden.trans_le hden')).trans_le hElower
    have hD':(fun x => f' x-Q x) = sliceMask m z D':= by
      funext x
      dsimp only [f',Q,D',D,sliceMask]
      ring
    have hh:= hopt Q hQ
    rw [hD'] at hh
    have hprec:
        (C*√(swapE w' f' f')-wordEnergy w' (sliceMask m z D'))/wordEnergy w' f' ≤
          swapPotential w' f' G' C:= by
      unfold swapPotential
      exact div_le_div_of_nonneg_right (sub_le_sub_left hh _) hE'.le
    have hp':(C*√(swapE w f f)-wordEnergy w D')/E-γ^2/4 ≤
        swapPotential w' f' G' C:= by
      have hid:2*δ = γ^2/4:= by dsimp [δ]; ring
      rw [hid] at hpot
      exact hpot.trans hprec
    refine ⟨G',hG',hElower,?_,henergy⟩
    exact peel_and_restrict_potential_gain hfE hdrop hp'
  have hmass:= mask_restriction_potential_mass m w f D' C δ B hw₀ hw₁ hC hδ hB hf hfE
  have he₀:0 ≤ wordEnergy w D':= wordEnergy_nonneg w D' hw₀
  have hratio:wordEnergy w D'/E ≤ 1:= by
    apply (div_le_iff₀ hfE).2
    rw [one_mul]
    change R ≤ E at hD
    linarith [mul_nonneg (sq_nonneg γ) hfE.le]
  have hden:0 < C+2*δ+wordEnergy w D'/E:= by linarith [div_nonneg he₀ hfE.le]
  have hden':C+2*δ+wordEnergy w D'/E ≤ C+γ^2/4+1:= by dsimp only [δ]; linarith
  have hbound:δ*E/((C+γ^2/4+1)*B^2) ≤ δ*E/((C+2*δ+wordEnergy w D'/E)*B^2):=
    div_le_div_of_nonneg_left (mul_nonneg hδ.le hfE.le) (mul_pos hden (sq_pos_of_pos hB))
      (mul_le_mul_of_nonneg_right hden' (sq_nonneg _))
  apply hbound.trans
  refine hmass.trans ?_
  apply Finset.sum_le_sum
  intro z _
  change (if A z then outsideWeight m w z else 0) ≤
    (if isGoodFrozenStep s t w f G r C γ z then outsideWeight m w z else 0)
  have hm:0 ≤ outsideWeight m w z:= Finset.prod_nonneg fun i _ => hw₀ i.1 _
  by_cases hz:A z
  · simp [hz,hgood z hz]
  · by_cases hg:isGoodFrozenStep s t w f G r C γ z <;> simp [hz,hg,hm]
lemma swap_iteration_success_mass {I S:Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s:Finset I) (w:I → S → ℝ) (f G:(I → S) → ℂ) (r:ℕ)
    (C γ B:ℝ) (hw:∀i a,0 < w i a) (hw₁:∀i,∑ a,w i a = 1)
    (hC:0 < C) (hγ:0 < γ) (hB:0 < B) (hf:∀x,‖f x‖ ≤ B)
    (hfE:0 < wordEnergy w f) (hr:MaskRankLE r s G)
    (hD:wordEnergy w (fun x => f x-G x) ≤ wordEnergy w f)
    (hbig:γ*wordEnergy w f ≤ √(swapE w (fun x => f x-G x) (fun x => f x-G x))):
    (γ^2/2)*((γ^2/8)*wordEnergy w f/((C+γ^2/4+1)*B^2)) ≤
      ∑ t:Finset I,(Fintype.card (Finset I):ℝ)⁻¹ *
        ∑ z:{i:I // i ∉ agreementMask s t} → S,if isGoodFrozenStep s t w f G r C γ z
          then outsideWeight (agreementMask s t) w z else 0:= by
  classical
  let p:ℝ:= (Fintype.card (Finset I):ℝ)⁻¹
  let L:= (γ^2/8)*wordEnergy w f/((C+γ^2/4+1)*B^2)
  let D (x:I → S):= f x-G x
  let High (t:Finset I):= swapE w D D / 2 ≤ maskEnergy t w D D
  let Prob (t:Finset I):=
    ∑ z:{i:I // i ∉ agreementMask s t} → S,
      if isGoodFrozenStep s t w f G r C γ z then outsideWeight (agreementMask s t) w z else 0
  have hp:0 ≤ p:= inv_nonneg.mpr (Nat.cast_nonneg _)
  have hL:0 ≤ L:= by
    have hM:0 ≤ C+γ^2/4+1:= by linarith [sq_nonneg γ]
    exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg γ) (by norm_num)) hfE.le)
      (mul_nonneg hM (sq_nonneg B))
  have hzero (t):0 ≤ Prob t:= Finset.sum_nonneg fun z _ => by
    split
    · exact Finset.prod_nonneg fun i _ => (hw i.1 _).le
    · exact le_rfl
  have hhigh:γ^2/2 ≤ ∑ t,if High t then p else 0:=
    iteration_high_mask_mass w f D γ hw hγ hfE hD hbig
  change (γ^2/2)*L ≤ ∑ t,p*Prob t
  calc
    _ ≤ (∑ t,if High t then p else 0)*L:= mul_le_mul_of_nonneg_right hhigh hL
    _ = ∑ t,(if High t then p else 0)*L:= Finset.sum_mul _ _ _
    _ ≤ _:= by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht:High t
      · have hl:L ≤ Prob t:=
          frozen_step_success_mass s t w f G r C γ B hw hw₁ hC hγ hB hf hfE hr hD hbig ht
        simp only [ht,ite_true]
        exact mul_le_mul_of_nonneg_left hl hp
      · simp only [ht,ite_false,zero_mul]
        exact mul_nonneg hp (hzero t)
end Green17
end
section
namespace Green17
lemma swap_terminal_score {C score₀ score residual γ:ℝ} (t:ℕ)
    (hC:0 < C) (hr:0 ≤ residual)
    (h:C*score₀-1+(t:ℝ)*(γ^2/4) ≤ C*score-residual):
    score₀-1/C ≤ score ∧
      (2 ≤ (t:ℝ)*(γ^2/4) → score₀+1/C ≤ score):= by
  have ht:0 ≤ (t:ℝ)*(γ^2/4):=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have h1:1/C*C = 1:= div_mul_cancel₀ _ hC.ne'
  constructor
  · apply le_of_mul_le_mul_right _ hC
    rw [sub_mul,h1]
    nlinarith
  · intro h2
    apply le_of_mul_le_mul_right _ hC
    rw [add_mul,h1]
    nlinarith
end Green17
end
section
namespace Green17
open Classical
def adaptiveSuccessMass {State Z:Type*} [Fintype Z]
    (p:State → Z → ℝ) (step:State → Z → State)
    (stop:State → Prop) (good:State → Z → Prop):ℕ → State → ℝ
  | 0,_ => 1
  | n+1,s => if stop s then 1 else
      ∑ z,if good s z then p s z * adaptiveSuccessMass p step stop good n (step s z) else 0
lemma adaptiveSuccessMass_ge_pow {State Z:Type*} [Fintype Z]
    (p:State → Z → ℝ) (step:State → Z → State) (stop:State → Prop)
    (good:State → Z → Prop) (Inv:State → Prop) (b:ℝ)
    (hb:0 ≤ b) (hb₁:b ≤ 1) (hp:∀s z,0 ≤ p s z)
    (hstep:∀s,Inv s → ¬ stop s → b ≤ ∑ z,if good s z then p s z else 0)
    (hInv:∀s z,Inv s → ¬ stop s → good s z → Inv (step s z))
    (n:ℕ) (s:State) (hs:Inv s):
    b^n ≤ adaptiveSuccessMass p step stop good n s:= by
  induction n generalizing s with
  | zero => simp [adaptiveSuccessMass]
  | succ n ih =>
    rw [adaptiveSuccessMass]
    split
    · exact pow_le_one₀ hb hb₁
    · rename_i hstop
      calc
        _ = b*b^n:= by rw [pow_succ']
        _ ≤ (∑ z,if good s z then p s z else 0)*b^n:=
          mul_le_mul_of_nonneg_right (hstep s hs hstop) (pow_nonneg hb _)
        _ = ∑ z,(if good s z then p s z else 0)*b^n:= Finset.sum_mul _ _ _
        _ ≤ _:= by
          apply Finset.sum_le_sum
          intro z _
          by_cases h:good s z
          · simp only [h,ite_true]
            exact mul_le_mul_of_nonneg_left (ih _ (hInv s z hs hstop h)) (hp s z)
          · simp [h]
end Green17
end
section
namespace Green17
open Classical
def firstStopMass {State Z:Type*} [Fintype Z]
    (p:State → Z → ℝ) (step:State → Z → State)
    (stop:State → Prop) (good:State → Z → Prop):ℕ → State → ℝ
  | 0,s => if stop s then 1 else 0
  | n+1,s => if stop s then 0 else
      ∑ z,if good s z then p s z * firstStopMass p step stop good n (step s z) else 0
def stopsBy {State Z:Type*} (step:State → Z → State)
    (stop:State → Prop) (good:State → Z → Prop):ℕ → State → Prop
  | 0,s => stop s
  | n+1,s => ¬stop s →∀z,good s z → stopsBy step stop good n (step s z)
lemma adaptiveSuccessMass_eq_sum_firstStopMass {State Z:Type*} [Fintype Z]
    (p:State → Z → ℝ) (step:State → Z → State) (stop:State → Prop)
    (good:State → Z → Prop) (n:ℕ) (s:State)
    (h:stopsBy step stop good n s):
    adaptiveSuccessMass p step stop good n s =
      ∑ t ∈ Finset.range (n+1),firstStopMass p step stop good t s:= by
  induction n generalizing s with
  | zero => simpa [adaptiveSuccessMass,firstStopMass] using (show stop s from h)
  | succ n ih =>
    rw [adaptiveSuccessMass,Finset.sum_range_succ']
    by_cases hs:stop s
    · simp [hs,firstStopMass]
    · rw [if_neg hs]
      simp only [firstStopMass,hs,ite_false,add_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz:good s z
      · simp only [hz,ite_true,← Finset.mul_sum]
        rw [ih _ (h hs z hz)]
      · simp [hz]
end Green17
end
section
namespace Green17
open Classical
def actionWordConsEquiv (Z:Type*) (n:ℕ):
    (Fin (n+1) → Z) ≃ Z × (Fin n → Z) where
  toFun a:= (a 0,fun j => a j.succ)
  invFun a:= Fin.cons a.1 a.2
  left_inv a:= by
    funext j
    exact Fin.cases (by simp) (fun k => by simp) j
  right_inv a:= by ext <;> simp
def isFirstStopOnWord {State Z:Type*}
    (step:State → Z → State) (stop:State → Prop) (good:State → Z → Prop):
    (t:ℕ) → State → (Fin t → Z) → Prop
  | 0,s,_ => stop s
  | t+1,s,a => ¬stop s ∧ good s (a 0) ∧
      isFirstStopOnWord step stop good t (step s (a 0)) (fun j => a j.succ)
lemma firstStopMass_eq_actionWordSum {State Z:Type*} [Fintype Z]
    (q:Z → ℝ) (step:State → Z → State) (stop:State → Prop)
    (good:State → Z → Prop) (t:ℕ) (s:State):
    firstStopMass (fun _ => q) step stop good t s =
      ∑ a:Fin t → Z,if isFirstStopOnWord step stop good t s a
        then ∏ j,q (a j) else 0:= by
  induction t generalizing s with
  | zero =>
    simp only [firstStopMass,isFirstStopOnWord,Finset.univ_eq_empty,
      Finset.prod_empty,Fintype.sum_unique]
  | succ t ih =>
    rw [firstStopMass]
    rw [Fintype.sum_equiv (actionWordConsEquiv Z t) _
      (fun a => if ¬stop s ∧ good s a.1 ∧
        isFirstStopOnWord step stop good t (step s a.1) a.2
        then q a.1 * ∏ j,q (a.2 j) else 0) (fun a => by
          simp [actionWordConsEquiv,isFirstStopOnWord,Fin.prod_univ_succ] <;> split <;> simp [*])]
    rw [Fintype.sum_prod_type]
    by_cases hs:stop s
    · simp [hs]
    · rw [if_neg hs]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz:good s z
      · simp only [hs,not_false_eq_true,hz,true_and,ite_true,ih]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp [*]
      · simp [hz]
end Green17
end
section
namespace Green17
open Classical
abbrev HalfSymbol (S:Type*):= Bool × S
def halfActionRow {S:Type*}:(t:ℕ) → (Fin t → HalfSymbol S) → Option S
  | 0,_ => none
  | t+1,a => if (a 0).1 then halfActionRow t (fun j => a j.succ) else some (a 0).2
def halfSymbolMass {S:Type*} (w:S → ℝ) (a:HalfSymbol S):ℝ:=
  (1/2) * w a.2
def outMass {S:Type*} (w:S → ℝ) (k:ℝ):Option S → ℝ
  | none => k
  | some a => (1-k) * w a
lemma halfSymbolMass_total {S:Type*} [Fintype S]
    (w:S → ℝ) (h1:∑ a,w a = 1):∑ a:HalfSymbol S,halfSymbolMass w a = 1:= by
  rw [Fintype.sum_prod_type]
  simp only [halfSymbolMass,← Finset.mul_sum,h1,mul_one]
  norm_num
lemma halfRowWeight_total {S:Type*} [Fintype S] (w:S → ℝ) (h1:∑ a,w a = 1)
    (t:ℕ):∑ a:Fin t → HalfSymbol S,∏ j,halfSymbolMass w (a j) = 1:=
  wordProductMass_total (fun (_:Fin t) => halfSymbolMass w) (fun _ => halfSymbolMass_total w h1)
lemma halfActionRow_mass {S:Type*} [Fintype S] [DecidableEq S]
    (w:S → ℝ) (h1:∑ a,w a = 1) (t:ℕ) (o:Option S):
    (∑ a:Fin t → HalfSymbol S,
      if halfActionRow t a = o then ∏ j,halfSymbolMass w (a j) else 0) =
    outMass w ((1/2)^t) o:= by
  induction t with
  | zero => cases o <;> simp [halfActionRow,outMass]
  | succ t ih =>
    let G (a:HalfSymbol S × (Fin t → HalfSymbol S)):ℝ:=
      if (if a.1.1 then halfActionRow t a.2 else some a.1.2) = o then
        halfSymbolMass w a.1 * ∏ j,halfSymbolMass w (a.2 j) else 0
    rw [Fintype.sum_equiv (actionWordConsEquiv _ t) _ G (fun a => by
      rw [Fin.prod_univ_succ]
      change _ = if (if (a 0).1 then halfActionRow t (fun j => a j.succ)
        else some (a 0).2) = o then _ else 0
      rw [halfActionRow]
      by_cases he:(if (a 0).1 then halfActionRow t (fun j => a j.succ) else some (a 0).2) = o <;> simp only [he,ite_true,ite_false] <;> rfl)]
    rw [Fintype.sum_prod_type]
    have hk (b:HalfSymbol S):
        (∑ a:Fin t → HalfSymbol S,G (b,a)) =
        halfSymbolMass w b *
          (if b.1 then outMass w ((1/2)^t) o
           else if some b.2 = o then 1 else 0):= by
      cases h:b.1
      · by_cases he:some b.2 = o
        · simp only [G,h,Bool.false_eq_true,ite_false,he,ite_true,← Finset.mul_sum,
            halfRowWeight_total w h1,mul_one]
        · simp [G,h,he]
      · simp only [G,h,ite_true]
        rw [← ih,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx:halfActionRow t x = o <;> simp [hx]
    simp only [hk]
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [ite_true,Bool.false_eq_true,ite_false,halfSymbolMass]
    have hrec:
        (∑ a,(1/2:ℝ) * w a * outMass w ((1/2)^t) o) =
          (1/2) * outMass w ((1/2)^t) o:= by
      simp [← Finset.sum_mul,← Finset.mul_sum,h1]
    rw [hrec]
    cases o with
    | none => simp [outMass,pow_succ,mul_comm]
    | some a =>
      simp only [Option.some.injEq,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true,outMass,pow_succ]
      ring
end Green17
end
section
namespace Green17
open Classical
abbrev HalfAction (I S:Type*):= I → HalfSymbol S
def halfActionMass {I S:Type*} [Fintype I]
    (w:I → S → ℝ) (a:HalfAction I S):ℝ:=
  ∏ i,halfSymbolMass (w i) (a i)
def halfActionOutput {I S:Type*} {t:ℕ}
    (actions:Fin t → HalfAction I S):I → Option S:=
  fun i => halfActionRow t (fun j => actions j i)
lemma halfActionMass_nonneg {I S:Type*} [Fintype I]
    (w:I → S → ℝ) (hw:∀i a,0 ≤ w i a) (a:HalfAction I S):
    0 ≤ halfActionMass w a:=
  Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (hw i (a i).2)
def actionTranspose (I Z:Type*) (t:ℕ):
    (Fin t → I → Z) ≃ (I → Fin t → Z) where
  toFun a i j:= a j i
  invFun a j i:= a i j
  left_inv _:= rfl
  right_inv _:= rfl
lemma halfActionOutput_expectation {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (h1:∀i,∑ a,w i a = 1) (t:ℕ) (F:(I → Option S) → ℝ):
    (∑ a:Fin t → HalfAction I S,(∏ j,halfActionMass w (a j)) * F (halfActionOutput a)) =
      ∑ o:I → Option S,(∏ i,outMass (w i) ((1/2)^t) (o i)) * F o:= by
  let H (rows:I → Fin t → HalfSymbol S):=
    (∏ i,∏ j,halfSymbolMass (w i) (rows i j)) * F (fun i => halfActionRow t (rows i))
  rw [Fintype.sum_equiv (actionTranspose I (HalfSymbol S) t) _ H (fun a => by
      dsimp [H,actionTranspose,halfActionMass,halfActionOutput]
      rw [Finset.prod_comm]
      rfl)]
  unfold H
  rw [productWord_sum_pushforward (fun _:I => halfActionRow t)
    (fun (i:I) (row:Fin t → HalfSymbol S) => ∏ j,halfSymbolMass (w i) (row j)) F]
  simp only [halfActionRow_mass _ (h1 _) _ _]
end Green17
end
section
namespace Green17
open Classical
def optionOutsideLetter {S:Type*} (o:Option S) (h:¬o.isNone = true):S:=
  match o with
  | none => False.elim (h rfl)
  | some a => a
lemma optionOutsideLetter_of_some {S:Type*} {o:Option S} {a:S}
    (h:¬o.isNone = true) (e:o = some a):optionOutsideLetter o h = a:= by
  subst o
  rfl
def restrictionAsOption {I S:Type*} (a:Restriction I S):I → Option S:=
  fun i => if h:a.1 i = true then none else some (a.2 ⟨i,h⟩)
def optionAsRestriction {I S:Type*} (o:I → Option S):Restriction I S:=
  ⟨fun i => (o i).isNone,fun i => optionOutsideLetter (o i.val) i.property⟩
lemma restrictionAsOption_optionAsRestriction {I S:Type*} (o:I → Option S):
    restrictionAsOption (optionAsRestriction o) = o:= by
  funext i
  cases h:o i with
  | none => simp [restrictionAsOption,optionAsRestriction,h]
  | some z =>
    have hn:¬(o i).isNone = true:= by simp [h]
    change (if hq:(o i).isNone = true then none else some (optionOutsideLetter (o i) hq)) = some z
    rw [dif_neg hn]
    exact congrArg some (optionOutsideLetter_of_some hn h)
lemma restrictionAsOption_injective {I S:Type*}:
    Function.Injective (restrictionAsOption (I:= I) (S:= S)):= by
  rintro ⟨b,z⟩ ⟨c,y⟩ H
  have hbc:b = c:= by
    funext i
    have h:= congrArg Option.isNone (congrFun H i)
    cases hb:b i <;> cases hc:c i <;> simp_all [restrictionAsOption]
  subst c
  have hzy:z = y:= by
    funext i
    have h:= congrFun H i.val
    simpa [restrictionAsOption,i.property] using h
  subst y
  rfl
def optionRestrictionEquiv (I S:Type*):(I → Option S) ≃ Restriction I S where
  toFun:= optionAsRestriction
  invFun:= restrictionAsOption
  left_inv:= restrictionAsOption_optionAsRestriction
  right_inv _:= restrictionAsOption_injective (restrictionAsOption_optionAsRestriction _)
lemma outMass_restrictionAsOption {I S:Type*}
    [Fintype I] [DecidableEq I] (w:I → S → ℝ) (k:ℝ) (a:Restriction I S):
    (∏ i,outMass (w i) k (restrictionAsOption a i)) =
      restrictionMass k w a:= by
  let E:= Equiv.sumCompl (fun i:I => a.1 i = true)
  let v (i:I):= if h:a.1 i = true then 1 else w i (a.2 ⟨i,h⟩)
  have H:(∏ i,v i) = ∏ j:{i:I // ¬a.1 i = true},w j.val (a.2 j):= by
    rw [Fintype.prod_equiv E.symm _ (fun j => v (E j)) (fun i => by simp),Fintype.prod_sum_type]
    have h₁ (i:{i:I // a.1 i = true}):v (E (Sum.inl i)) = 1:= by
      simp [v,E,i.property]
    have h₂ (i:{i:I // ¬a.1 i = true}):v (E (Sum.inr i)) = w i.val (a.2 i):= by
      simp [v,E,i.property]
    simp only [h₁,h₂,Finset.prod_const_one,one_mul]
  rw [restrictionMass,← H,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h:a.1 i = true <;> simp [restrictionAsOption,outMass,v,h]
lemma halfAction_restriction_expectation {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (h1:∀i,∑ a,w i a = 1) (t:ℕ)
    (F:Restriction I S → ℝ):
    (∑ a:Fin t → HalfAction I S,(∏ j,halfActionMass w (a j)) *
      F (optionAsRestriction (halfActionOutput a))) =
      ∑ r:Restriction I S,restrictionMass ((1/2)^t) w r * F r:= by
  rw [halfActionOutput_expectation w h1 t (fun o => F (optionAsRestriction o))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i,outMass (w i) ((1/2)^t) (o i)) * F (optionAsRestriction o) =
    restrictionMass ((1/2)^t) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← outMass_restrictionAsOption,restrictionAsOption_optionAsRestriction]
end Green17
end
section
namespace Green17
def halfRemember {I S:Type*} (o:I → Option S) (a:HalfAction I S):
    I → Option S:=
  fun i => match o i with
    | some z => some z
    | none => if (a i).1 then none else some (a i).2
def halfRun {I S:Type*}:(t:ℕ) →
    (I → Option S) → (Fin t → HalfAction I S) → I → Option S
  | 0,o,_ => o
  | t+1,o,a => halfRun t (halfRemember o (a 0)) (fun j => a j.succ)
lemma halfRun_eq {I S:Type*} (t:ℕ) (o:I → Option S)
    (a:Fin t → HalfAction I S) (i:I):
    halfRun t o a i = (o i).or (halfActionOutput a i):= by
  induction t generalizing o with
  | zero => cases h:o i <;> simp [halfRun,halfActionOutput,halfActionRow,h]
  | succ t ih =>
    rw [halfRun,ih]
    cases h:o i <;> cases hb:(a 0 i).1 <;>
      simp [halfRemember,halfActionOutput,halfActionRow,h,hb]
lemma halfRun_initial {I S:Type*} (t:ℕ) (a:Fin t → HalfAction I S):
    halfRun t (fun _ => none) a = halfActionOutput a:= by
  funext i
  simp [halfRun_eq]
def actionWalk {State Z:Type*} (step:State → Z → State):
    (t:ℕ) → State → (Fin t → Z) → State
  | 0,s,_ => s
  | t+1,s,a => actionWalk step t (step s (a 0)) (fun j => a j.succ)
lemma actionWalk_tracking_of_firstStop {I S State:Type*}
    (step:State → HalfAction I S → State) (stop:State → Prop)
    (good:State → HalfAction I S → Prop) (track:State → I → Option S)
    (ht:∀s a,¬stop s → good s a → track (step s a) = halfRemember (track s) a)
    (t:ℕ) (s:State) (a:Fin t → HalfAction I S)
    (ha:isFirstStopOnWord step stop good t s a):
    track (actionWalk step t s a) = halfRun t (track s) a:= by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩:= ha
    rw [actionWalk,halfRun,ih _ _ h3,ht s (a 0) h1 h2]
lemma actionWalk_terminal_of_firstStop {State Z:Type*}
    (step:State → Z → State) (stop:State → Prop) (good:State → Z → Prop)
    (Inv:State → Prop) (hg:∀s z,Inv s → ¬stop s → good s z → Inv (step s z))
    (t:ℕ) (s:State) (hs:Inv s) (a:Fin t → Z)
    (ha:isFirstStopOnWord step stop good t s a):
    Inv (actionWalk step t s a) ∧ stop (actionWalk step t s a):= by
  induction t generalizing s with
  | zero => exact ⟨hs,ha⟩
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩:= ha
    exact ih _ (hg s (a 0) hs h1 h2) _ h3
end Green17
end
section
namespace Green17
lemma productWord_sum_marginal {I A:Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (p:I → Prop) [DecidablePred p]
    (u:I → A → ℝ) (h1:∀i,∑ a,u i a = 1) (F:({i // p i} → A) → ℝ):
    (∑ a:I → A,(∏ i,u i (a i)) * F (fun i => a i.val)) =
      ∑ b:{i // p i} → A,(∏ i,u i.val (b i)) * F b:= by
  let e:= Equiv.sumCompl p
  let T:= (wordReindex e).symm.trans (Equiv.sumArrowEquivProdArrow {i // p i} {i // ¬p i} A)
  let G (bc:({i // p i} → A) × ({i // ¬p i} → A)):=
    ((∏ i,u i.val (bc.1 i)) * (∏ i,u i.val (bc.2 i))) * F bc.1
  have hprod (a:I → A):
      (∏ i,u i (a i)) = ∏ j:{i // p i} ⊕ {i // ¬p i},u (e j) (a (e j)):= by
    exact Fintype.prod_equiv e.symm _ _ (fun i => by simp)
  rw [Fintype.sum_equiv T _ G (fun a => by
    rw [hprod,Fintype.prod_sum_type]
    rfl),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have hmass:= wordProductMass_total (fun i:{i // ¬p i} => u i.val) (fun i => h1 i.val)
  calc
    _ = ((∏ i:{i // p i},u i.val (b i)) * F b) *
        ∑ c:{i // ¬p i} → A,∏ i,u i.val (c i):= by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      unfold G
      ring
    _ = _:= by rw [hmass,mul_one]
lemma halfAction_sum_active_marginal {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p:I → Prop) [DecidablePred p]
    (w:I → S → ℝ) (h1:∀i,∑ a,w i a = 1) (F:HalfAction {i // p i} S → ℝ):
    (∑ a:HalfAction I S,halfActionMass w a * F (fun i => a i.val)) =
      ∑ b:HalfAction {i // p i} S,halfActionMass (fun i => w i.val) b * F b:=
  productWord_sum_marginal p (fun i => halfSymbolMass (w i))
    (fun i => halfSymbolMass_total (w i) (h1 i)) F
lemma halfAction_good_active_mass {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p:I → Prop) [DecidablePred p]
    (w:I → S → ℝ) (h1:∀i,∑ a,w i a = 1)
    (Good:HalfAction {i // p i} S → Prop) [DecidablePred Good]:
    (∑ a:HalfAction I S,if Good (fun i => a i.val) then halfActionMass w a else 0) =
      ∑ b:HalfAction {i // p i} S,if Good b then halfActionMass (fun i => w i.val) b else 0:= by
  convert halfAction_sum_active_marginal p w h1 (fun b => if Good b then 1 else 0) using 1
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp [*]
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp [*]
end Green17
end
section
namespace Green17
def boolKeptFinset {I:Type*} [Fintype I] (b:I → Bool):Finset I:=
  Finset.univ.filter fun i => b i = true
@[simp] theorem mem_boolKeptFinset {I:Type*} [Fintype I] (b:I → Bool) (i:I):
    i ∈ boolKeptFinset b ↔ b i = true:= by simp [boolKeptFinset]
def boolKeptEquiv (I:Type*) [Fintype I] [DecidableEq I]:(I → Bool) ≃ Finset I where
  toFun:= boolKeptFinset
  invFun m i:= decide (i ∈ m)
  left_inv b:= by funext i; cases h:b i <;> simp [h]
  right_inv m:= by ext i; simp
abbrev FinsetRestriction (I S:Type*):= Σ m:Finset I,{i:I // i ∉ m} → S
def asFinsetRestriction {I S:Type*} [Fintype I]
    (r:Restriction I S):FinsetRestriction I S:=
  ⟨boolKeptFinset r.1,
    fun i => r.2 ⟨i.val,fun hi => i.property ((mem_boolKeptFinset r.1 i.val).2 hi)⟩⟩
lemma bernoulliHalf_finset_expectation {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (F:FinsetRestriction I S → ℝ):
    (∑ r:Restriction I S,restrictionMass (1/2) w r *
      F (asFinsetRestriction r)) =
      ∑ m:Finset I,(Fintype.card (Finset I):ℝ)⁻¹ *
        ∑ z:{i:I // i ∉ m} → S,outsideWeight m w z * F ⟨m,z⟩:= by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_equiv (boolKeptEquiv I)
  intro b
  let E:{i:I // ¬b i = true} ≃ {i:I // i ∉ boolKeptFinset b}:=
    Equiv.subtypeEquivRight (fun i => not_congr (mem_boolKeptFinset b i).symm)
  let W (z:{i:I // i ∉ boolKeptFinset b} → S):=
    outsideWeight (boolKeptFinset b) w z * F ⟨boolKeptFinset b,z⟩
  change _ = (Fintype.card (Finset I):ℝ)⁻¹ * ∑ z,W z
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (wordReindex (S:= S) E)
  intro z
  have hconst:(∏ i:I,if b i then (1/2:ℝ) else 1-1/2) =
      (Fintype.card (Finset I):ℝ)⁻¹:= by
    simp_rw [show (1:ℝ)-1/2 = 1/2 by norm_num,ite_self]
    simp [Fintype.card_finset,Nat.cast_pow,one_div]
  have hprod:outsideWeight (boolKeptFinset b) w (wordReindex E z) =
      ∏ i:{i:I // ¬b i = true},w i.val (z i):=
    wordReindex_prod E (fun i => w i.val) z
  have he:asFinsetRestriction (⟨b,z⟩:Restriction I S) =
    ⟨boolKeptFinset b,wordReindex E z⟩:= rfl
  simp only [W,restrictionMass,hconst,hprod,he,mul_assoc]
lemma bernoulliHalf_agreement_expectation {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (s:Finset I) (w:I → S → ℝ) (F:FinsetRestriction I S → ℝ):
    (∑ r:Restriction I S,restrictionMass (1/2) w r *
      F (asFinsetRestriction r)) =
      ∑ t:Finset I,(Fintype.card (Finset I):ℝ)⁻¹ *
        ∑ z:{i:I // i ∉ agreementMask s t} → S,
          outsideWeight (agreementMask s t) w z * F ⟨agreementMask s t,z⟩:= by
  rw [bernoulliHalf_finset_expectation]
  exact (agreementMask_uniform s (fun m => (Fintype.card (Finset I):ℝ)⁻¹ *
    ∑ z:{i:I // i ∉ m} → S,outsideWeight m w z * F ⟨m,z⟩)).symm
end Green17
end
section
namespace Green17
open Classical
def oneHalfRestriction {I S:Type*} (a:HalfAction I S):Restriction I S:=
  optionAsRestriction (fun i => if (a i).1 then none else some (a i).2)
lemma oneHalfRestriction_expectation {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w:I → S → ℝ) (h1:∀i,∑ a,w i a = 1)
    (F:Restriction I S → ℝ):
    (∑ a:HalfAction I S,halfActionMass w a * F (oneHalfRestriction a)) =
      ∑ r:Restriction I S,restrictionMass (1/2) w r * F r:= by
  have H:= halfAction_restriction_expectation w h1 1 F
  have h (a:Fin 1 → HalfAction I S):
      optionAsRestriction (halfActionOutput a) = oneHalfRestriction (a default):= by
    congr 1
  simp only [Fintype.prod_unique,h,pow_one] at H
  rw [← H]
  symm
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (HalfAction I S)) _ _ (fun _ => rfl)
def isGoodKeptHalfStep {I S:Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s:Finset I) (w:I → S → ℝ) (f G:(I → S) → ℂ) (r:ℕ) (C γ:ℝ)
    (R:FinsetRestriction I S):Prop:=
  let m:= R.1
  let w':↥m → S → ℝ:= fun i => w i.1
  let f':= sliceMask m R.2 f
∃G':(↥m → S) → ℂ,
    MaskRankLE (r+1) (pullMask m s) G' ∧
    (γ^2/8)*wordEnergy w f/(C+γ^2/4+1) ≤ wordEnergy w' f' ∧
    swapPotential w f G C + γ^2/4 ≤ swapPotential w' f' G' C ∧
    wordEnergy w' (fun x => f' x-G' x) ≤ wordEnergy w' f'
lemma isGoodKeptHalfStep_agreement {I S:Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t:Finset I) (w:I → S → ℝ) (f G:(I → S) → ℂ) (r:ℕ) (C γ:ℝ)
    (z:{i:I // i ∉ agreementMask s t} → S):
    isGoodKeptHalfStep s w f G r C γ ⟨agreementMask s t,z⟩ ↔
      isGoodFrozenStep s t w f G r C γ z:=
  Iff.rfl
lemma swap_good_halfAction_mass {I S:Type} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S]
    (s:Finset I) (w:I → S → ℝ) (f G:(I → S) → ℂ) (r:ℕ)
    (C γ B:ℝ) (hw:∀i a,0 < w i a) (hw₁:∀i,∑ a,w i a = 1)
    (hC:0 < C) (hγ:0 < γ) (hB:0 < B) (hf:∀x,‖f x‖ ≤ B)
    (hfE:0 < wordEnergy w f) (hr:MaskRankLE r s G)
    (hD:wordEnergy w (fun x => f x-G x) ≤ wordEnergy w f)
    (hbig:γ*wordEnergy w f ≤ √(swapE w (fun x => f x-G x) (fun x => f x-G x))):
    (γ^2/2)*((γ^2/8)*wordEnergy w f/((C+γ^2/4+1)*B^2)) ≤
      ∑ a:HalfAction I S,
        if isGoodKeptHalfStep s w f G r C γ (asFinsetRestriction (oneHalfRestriction a))
        then halfActionMass w a else 0:= by
  let F (R:FinsetRestriction I S):= if isGoodKeptHalfStep s w f G r C γ R then (1:ℝ) else 0
  have h₁:= oneHalfRestriction_expectation w hw₁ (fun R => F (asFinsetRestriction R))
  rw [bernoulliHalf_agreement_expectation s w F] at h₁
  have hrw (v:ℝ) (R:FinsetRestriction I S):
      v * F R = if isGoodKeptHalfStep s w f G r C γ R then v else 0:= by
    unfold F
    split <;> simp
  simp only [hrw,isGoodKeptHalfStep_agreement] at h₁
  rw [h₁]
  exact swap_iteration_success_mass s w f G r C γ B hw hw₁ hC hγ hB hf hfE hr hD hbig
end Green17
end
section
namespace Green17
abbrev HalfActive {I S:Type*} (o:I → Option S):= {i:I // (o i).isNone = true}
def halfActiveAction {I S:Type*} (o:I → Option S) (a:HalfAction I S):
    HalfAction (HalfActive o) S:= fun i => a i.val
def halfActiveOutcome {I S:Type*} [Fintype I]
    (o:I → Option S) (a:HalfAction I S):FinsetRestriction (HalfActive o) S:=
  asFinsetRestriction (oneHalfRestriction (halfActiveAction o a))
lemma halfRemember_isNone {I S:Type*} (o:I → Option S) (a:HalfAction I S) (i:I):
    (halfRemember o a i).isNone = true ↔ (o i).isNone = true ∧ (a i).1 = true:= by
  cases h:o i <;> cases hb:(a i).1 <;> simp [halfRemember,h,hb]
lemma halfActiveOutcome_mem {I S:Type*} [Fintype I]
    (o:I → Option S) (a:HalfAction I S) (i:HalfActive o):
    i ∈ (halfActiveOutcome o a).1 ↔ (a i.val).1 = true:= by
  change i ∈ boolKeptFinset _ ↔ _
  rw [mem_boolKeptFinset]
  change (if (a i.val).1 then (none:Option S) else some (a i.val).2).isNone = true ↔ _
  cases h:(a i.val).1 <;> simp
def halfActiveStepEquiv {I S:Type*} [Fintype I]
    (o:I → Option S) (a:HalfAction I S):
    ↥(halfActiveOutcome o a).1 ≃ HalfActive (halfRemember o a) where
  toFun x:= ⟨x.val.val,(halfRemember_isNone o a x.val.val).2
    ⟨x.val.property,(halfActiveOutcome_mem o a x.val).1 x.property⟩⟩
  invFun x:= ⟨⟨x.val,((halfRemember_isNone o a x.val).1 x.property).1⟩,
    (halfActiveOutcome_mem o a _).2 ((halfRemember_isNone o a x.val).1 x.property).2⟩
  left_inv _:= rfl
  right_inv _:= rfl
lemma halfActiveOutcome_letter {I S:Type*} [Fintype I]
    (o:I → Option S) (a:HalfAction I S)
    (i:{i:HalfActive o // i ∉ (halfActiveOutcome o a).1}):
    (halfActiveOutcome o a).2 i = (a i.val.val).2:= by
  have h:(a i.val.val).1 ≠ true:= fun ht => i.property ((halfActiveOutcome_mem o a _).2 ht)
  apply optionOutsideLetter_of_some
  change (if (a i.val.val).1 then (none:Option S) else some (a i.val.val).2) = _
  rw [if_neg h]
def halfActiveSlice {I S:Type*} (o:I → Option S)
    (f:(I → S) → ℂ):(HalfActive o → S) → ℂ:=
  maskSlice (fun i => (o i).isNone = true) f (optionAsRestriction o).2
lemma halfActiveSlice_step {I S:Type*} [Fintype I] [DecidableEq I]
    (o:I → Option S) (a:HalfAction I S) (f:(I → S) → ℂ)
    (x:HalfActive (halfRemember o a) → S):
    sliceMask (halfActiveOutcome o a).1 (halfActiveOutcome o a).2 (halfActiveSlice o f)
      ((wordReindex (halfActiveStepEquiv o a)).symm x) =
      halfActiveSlice (halfRemember o a) f x:= by
  unfold halfActiveSlice maskSlice sliceMask
  apply congrArg f
  funext i
  cases ho:o i with
  | some z =>
    have hw:halfRemember o a i = some z:= by simp [halfRemember,ho]
    have hol:¬(o i).isNone = true:= by simp [ho]
    have hwr:¬(halfRemember o a i).isNone = true:= by simp [hw]
    rw [dif_neg hol,dif_neg hwr]
    exact (optionOutsideLetter_of_some hol ho).trans (optionOutsideLetter_of_some hwr hw).symm
  | none =>
    have hol:(o i).isNone = true:= by simp [ho]
    rw [dif_pos hol]
    let j:HalfActive o:= ⟨i,hol⟩
    change (if h:j ∈ (halfActiveOutcome o a).1 then _ else (halfActiveOutcome o a).2 ⟨j,h⟩) = _
    by_cases hb:(a i).1 = true
    · have hm:j ∈ (halfActiveOutcome o a).1:= (halfActiveOutcome_mem o a j).2 hb
      have hr:(halfRemember o a i).isNone = true:= (halfRemember_isNone o a i).2 ⟨hol,hb⟩
      rw [dif_pos hm,dif_pos hr]
      rfl
    · have hm:j ∉ (halfActiveOutcome o a).1:= fun h => hb ((halfActiveOutcome_mem o a j).1 h)
      have hr:¬(halfRemember o a i).isNone = true:= fun h => hb ((halfRemember_isNone o a i).1 h).2
      have hh:halfRemember o a i = some (a i).2:= by simp [halfRemember,ho,hb]
      rw [dif_neg hm,dif_neg hr]
      exact (halfActiveOutcome_letter o a ⟨j,hm⟩).trans (optionOutsideLetter_of_some hr hh).symm
end Green17
end
section
namespace Green17
lemma mem_equiv_finsetCongr_iff {I J:Type*} [DecidableEq I] [DecidableEq J]
    (e:I ≃ J) (m:Finset I) (j:J):
    j ∈ e.finsetCongr m ↔ e.symm j ∈ m:= by
  rw [Equiv.finsetCongr_apply,Finset.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa using hi
  · intro h
    exact ⟨e.symm j,h,e.apply_symm_apply j⟩
lemma maskRankLE_reindex {I J S:Type*} [DecidableEq I] [DecidableEq J]
    (e:I ≃ J) (m:Finset I) (r:ℕ) (f:(I → S) → ℂ)
    (hf:MaskRankLE r m f):
    MaskRankLE r (e.finsetCongr m) (fun x => f ((wordReindex e).symm x)):= by
  obtain ⟨d,hd,a,b,h⟩:= hf
  let eL (i:↥m):↥(e.finsetCongr m):=
    ⟨e i.val,(mem_equiv_finsetCongr_iff e m _).2 (by simpa using i.property)⟩
  let eR (i:{i:I // i ∉ m}):{j:J // j ∉ e.finsetCongr m}:=
    ⟨e i.val,fun hj => i.property (by simpa using (mem_equiv_finsetCongr_iff e m _).1 hj)⟩
  refine ⟨d,hd,fun k x => a k (fun i => x (eL i)),fun k x => b k (fun i => x (eR i)),?_⟩
  intro x
  exact h ((wordReindex e).symm x)
lemma swapPotential_reindex {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S] (e:I ≃ J) (w:I → S → ℝ)
    (f G:(I → S) → ℂ) (C:ℝ):
    swapPotential (fun j => w (e.symm j))
      (fun x => f ((wordReindex e).symm x)) (fun x => G ((wordReindex e).symm x)) C =
      swapPotential w f G C:= by
  unfold swapPotential
  rw [swapE_reindex,wordEnergy_reindex e w (fun x => f x-G x),
    wordEnergy_reindex]
end Green17
end
section
namespace Green17
open Classical
structure SwapState (I S:Type) where
  memory:I → Option S
  split:Finset (HalfActive memory)
  approx:(HalfActive memory → S) → ℂ
  rankBudget:ℕ
namespace SwapState
def weights {I S:Type} (w:I → S → ℝ) (s:SwapState I S):
    HalfActive s.memory → S → ℝ:= fun i => w i.val
def target {I S:Type} (f:(I → S) → ℂ) (s:SwapState I S):
    (HalfActive s.memory → S) → ℂ:= halfActiveSlice s.memory f
def IsGood {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ)
    (s:SwapState I S) (a:HalfAction I S):Prop:=
  isGoodKeptHalfStep s.split (s.weights w) (s.target f) s.approx s.rankBudget C γ
    (halfActiveOutcome s.memory a)
def next {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (hw:∀i x,0 < w i x)
    (s:SwapState I S) (a:HalfAction I S):SwapState I S:=
  if IsGood w f C γ s a then
    let o:= halfRemember s.memory a
    let R:= halfActiveOutcome s.memory a
    let e:= halfActiveStepEquiv s.memory a
    let m:= e.finsetCongr (pullMask R.1 s.split)
    let G:= Classical.choose (optimalMaskRank_certified m (fun i => w i.val)
      (halfActiveSlice o f) (fun i => hw i.val) (s.rankBudget+1))
    ⟨o,m,G,s.rankBudget+1⟩
  else s
lemma next_memory {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (hw:∀i x,0 < w i x)
    (s:SwapState I S) (a:HalfAction I S) (h:s.IsGood w f C γ a):
    (next w f C γ hw s a).memory = halfRemember s.memory a:= by
  rw [next,if_pos h]
lemma next_rankBudget {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (hw:∀i x,0 < w i x)
    (s:SwapState I S) (a:HalfAction I S) (h:s.IsGood w f C γ a):
    (next w f C γ hw s a).rankBudget = s.rankBudget+1:= by
  rw [next,if_pos h]
lemma next_inequalities {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (hw:∀i x,0 < w i x)
    (s:SwapState I S) (a:HalfAction I S) (h:s.IsGood w f C γ a):
    let s':= next w f C γ hw s a
    MaskRankLE (s.rankBudget+1) s'.split s'.approx ∧
    (γ^2/8)*wordEnergy (s.weights w) (s.target f)/(C+γ^2/4+1) ≤
      wordEnergy (s'.weights w) (s'.target f) ∧
    swapPotential (s.weights w) (s.target f) s.approx C + γ^2/4 ≤
      swapPotential (s'.weights w) (s'.target f) s'.approx C ∧
    wordEnergy (s'.weights w) (fun x => s'.target f x-s'.approx x) ≤
      wordEnergy (s'.weights w) (s'.target f):= by
  classical
  dsimp only
  rw [next,if_pos h]
  let o:= halfRemember s.memory a
  let R:= halfActiveOutcome s.memory a
  let e:= halfActiveStepEquiv s.memory a
  let H:= Classical.choose h
  let v (i:↥R.1):= w i.val.val
  let V (i:HalfActive o):= w i.val
  let F:= sliceMask R.1 R.2 (s.target f)
  let F':= halfActiveSlice o f
  let H' (x:HalfActive o → S):= H ((wordReindex e).symm x)
  let m:= e.finsetCongr (pullMask R.1 s.split)
  let opt:= optimalMaskRank_certified m V F' (fun i => hw i.val) (s.rankBudget+1)
  let G:= Classical.choose opt
  obtain ⟨hr,hE,hV,hD⟩:= Classical.choose_spec h
  obtain ⟨_,hGr,hGopt,hGe⟩:= Classical.choose_spec opt
  have hf:F' = fun x => F ((wordReindex e).symm x):=
    funext fun x => (halfActiveSlice_step s.memory a f x).symm
  have hW:V = fun j => v (e.symm j):= rfl
  have hEnergy:wordEnergy V F' = wordEnergy v F:= by
    rw [hW,hf,wordEnergy_reindex e v F]
  have hPotential:swapPotential V F' H' C = swapPotential v F H C:= by
    rw [hW,hf]
    exact swapPotential_reindex e v F H C
  have hHr:MaskRankLE (s.rankBudget+1) m H':= maskRankLE_reindex e _ _ H hr
  have hGp:swapPotential V F' H' C ≤ swapPotential V F' G C:= by
    unfold swapPotential
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hGopt H' hHr) _)
      (wordEnergy_nonneg V F' (fun i x => (hw i.val x).le))
  exact ⟨hGr,hE.trans_eq hEnergy.symm,hV.trans (hPotential.symm.le.trans hGp),hGe⟩
lemma next_certified {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (hw:∀i x,0 < w i x)
    (s:SwapState I S) (a:HalfAction I S) (h:s.IsGood w f C γ a):
    let s':= next w f C γ hw s a
    IsTopMaskSchmidt s'.split (s'.weights w) (s'.target f) s'.approx s'.rankBudget:= by
  dsimp only
  rw [next,if_pos h]
  let o:= halfRemember s.memory a
  let R:= halfActiveOutcome s.memory a
  let e:= halfActiveStepEquiv s.memory a
  let m:= e.finsetCongr (pullMask R.1 s.split)
  exact (Classical.choose_spec (optimalMaskRank_certified m (fun i:HalfActive o => w i.val)
    (halfActiveSlice o f) (fun i => hw i.val) (s.rankBudget+1))).1
lemma good_mass {I S:Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ B:ℝ) (s:SwapState I S)
    (hw:∀i a,0 < w i a) (h1:∀i,∑ a,w i a = 1)
    (hC:0 < C) (hγ:0 < γ) (hB:0 < B) (hf:∀x,‖f x‖ ≤ B)
    (hE:0 < wordEnergy (s.weights w) (s.target f))
    (hr:MaskRankLE s.rankBudget s.split s.approx)
    (hD:wordEnergy (s.weights w) (fun x => s.target f x-s.approx x) ≤
      wordEnergy (s.weights w) (s.target f))
    (hbig:γ*wordEnergy (s.weights w) (s.target f) ≤
      √(swapE (s.weights w) (fun x => s.target f x-s.approx x)
        (fun x => s.target f x-s.approx x))):
    (γ^2/2)*((γ^2/8)*wordEnergy (s.weights w) (s.target f)/((C+γ^2/4+1)*B^2)) ≤
    ∑ a:HalfAction I S,if s.IsGood w f C γ a then halfActionMass w a else 0:= by
  let Q (a:HalfAction (HalfActive s.memory) S):=
    isGoodKeptHalfStep s.split (s.weights w) (s.target f) s.approx s.rankBudget C γ
      (asFinsetRestriction (oneHalfRestriction a))
  change _ ≤ ∑ a:HalfAction I S,if Q (fun i => a i.val) then halfActionMass w a else 0
  rw [halfAction_good_active_mass (fun i => (s.memory i).isNone = true) w h1 Q]
  exact swap_good_halfAction_mass s.split (s.weights w) (s.target f) s.approx s.rankBudget
    C γ B (fun i => hw i.val) (fun i => h1 i.val) hC hγ hB (fun _ => hf _) hE hr hD hbig
end SwapState
end Green17
end
section
namespace Green17
namespace SwapState
lemma walk_bounds {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ)
    (hC:0 < C) (hw:∀i x,0 < w i x) (stop:SwapState I S → Prop)
    (t:ℕ) (s:SwapState I S) (a:Fin t → HalfAction I S)
    (ha:isFirstStopOnWord (next w f C γ hw) stop (IsGood w f C γ) t s a):
    let s':= actionWalk (next w f C γ hw) t s a
    let κ:= (γ^2/8)/(C+γ^2/4+1)
    s'.rankBudget = s.rankBudget+t ∧
    swapPotential (s.weights w) (s.target f) s.approx C + t*(γ^2/4) ≤
      swapPotential (s'.weights w) (s'.target f) s'.approx C ∧
    κ^t * wordEnergy (s.weights w) (s.target f) ≤ wordEnergy (s'.weights w) (s'.target f):= by
  dsimp only
  let κ:= (γ^2/8)/(C+γ^2/4+1)
  have hk:0 ≤ κ:= by
    have hd:0 < C+γ^2/4+1:= by nlinarith [sq_nonneg γ]
    exact div_nonneg (div_nonneg (sq_nonneg γ) (by norm_num)) hd.le
  induction t generalizing s with
  | zero => simp [actionWalk]; exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    obtain ⟨_,hgood,ht⟩:= ha
    let s₁:= next w f C γ hw s (a 0)
    have hR:s₁.rankBudget = s.rankBudget+1:= next_rankBudget w f C γ hw s (a 0) hgood
    obtain ⟨_,hE,hV,_⟩:= next_inequalities w f C γ hw s (a 0) hgood
    obtain ⟨hr,hv,he⟩:= ih s₁ (fun j => a j.succ) ht
    rw [actionWalk]
    refine ⟨?_,?_,?_⟩
    · rw [hr,hR]; omega
    · push_cast
      exact le_trans (by linarith) hv
    · have hE':κ * wordEnergy (s.weights w) (s.target f) ≤
          wordEnergy (s₁.weights w) (s₁.target f):= by
        simpa only [κ,div_mul_eq_mul_div] using hE
      change κ^(t+1) * _ ≤ _
      rw [pow_succ,mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hE' (pow_nonneg hk _)) he
end SwapState
end Green17
end
section
namespace Green17
namespace SwapState
def initial {I S:Type} [Fintype I] (color:I → Bool):SwapState I S where
  memory:= fun _ => none
  split:= boolKeptFinset (fun i => color i.val)
  approx:= fun _ => 0
  rankBudget:= 0
def TracksColors {I S:Type} [DecidableEq I] (color:I → Bool)
    (s:SwapState I S):Prop:=
∀i:HalfActive s.memory,i ∈ s.split ↔ color i.val = true
lemma initial_tracksColors {I S:Type} [Fintype I] [DecidableEq I] (color:I → Bool):
    TracksColors color (initial (S:= S) color):= by
  intro i
  exact mem_boolKeptFinset _ i
lemma next_tracksColors {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (hw:∀i x,0 < w i x)
    (s:SwapState I S) (a:HalfAction I S) (h:s.IsGood w f C γ a)
    (color:I → Bool) (hs:s.TracksColors color):
    (next w f C γ hw s a).TracksColors color:= by
  rw [next,if_pos h]
  intro j
  let e:= halfActiveStepEquiv s.memory a
  change j ∈ e.finsetCongr (pullMask (halfActiveOutcome s.memory a).1 s.split) ↔ _
  rw [mem_equiv_finsetCongr_iff,mem_pullMask]
  exact hs (e.symm j).val
def initialActiveEquiv {I:Type*} {S:Type*}:
    I ≃ HalfActive (fun _:I => (none:Option S)) where
  toFun i:= ⟨i,rfl⟩
  invFun i:= i.val
  left_inv _:= rfl
  right_inv _:= rfl
lemma initial_target {I S:Type} [Fintype I]
    (f:(I → S) → ℂ) (color:I → Bool)
    (x:HalfActive (initial (S:= S) color).memory → S):
    (initial color).target f x = f ((wordReindex initialActiveEquiv).symm x):= by
  unfold target halfActiveSlice maskSlice
  rfl
lemma initial_energy {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (color:I → Bool):
    wordEnergy ((initial color).weights w) ((initial color).target f) = wordEnergy w f:= by
  rw [funext (initial_target f color)]
  exact wordEnergy_reindex initialActiveEquiv w f
lemma initial_swap {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (color:I → Bool):
    swapE ((initial color).weights w) ((initial color).target f) ((initial color).target f) =
      swapE w f f:= by
  rw [funext (initial_target f color)]
  exact swapE_reindex initialActiveEquiv w f f
end SwapState
end Green17
end
section
namespace Green17
lemma exists_averaged_firstStopMass_ge {State Z C:Type*}
    [Fintype Z] [Fintype C]
    (p:State → Z → ℝ) (step:State → Z → State) (stop:State → Prop)
    (good:State → Z → Prop) (initial:C → State) (μ:C → ℝ)
    (hμ:∀c,0 ≤ μ c) (hμ₁:∑ c,μ c = 1)
    (N:ℕ) (hstop:∀c,stopsBy step stop good N (initial c)) (B:ℝ)
    (hb:∀c,B ≤ adaptiveSuccessMass p step stop good N (initial c)):
∃t ≤ N,B/(N+1:ℝ) ≤ ∑ c,μ c * firstStopMass p step stop good t (initial c):= by
  let F (c:C) (t:ℕ):= firstStopMass p step stop good t (initial c)
  have H (c:C):B ≤ ∑ t ∈ Finset.range (N+1),F c t:= by
    rw [← adaptiveSuccessMass_eq_sum_firstStopMass p step stop good N (initial c) (hstop c)]
    exact hb c
  have hg:B ≤ ∑ t ∈ Finset.range (N+1),∑ c,μ c * F c t:= by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have ha:B = ∑ c,μ c * B:= by rw [← Finset.sum_mul,hμ₁,one_mul]
    exact ha.le.trans (Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (H c) (hμ c))
  by_contra! bad
  have ht:(∑ t ∈ Finset.range (N+1),∑ c,μ c * F c t) <
      ∑ _t ∈ Finset.range (N+1),B/(N+1:ℝ):=
    Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one
      (fun t ht => bad t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
  have hN:(N+1:ℝ) ≠ 0:= by positivity
  simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_add,hN,mul_comm (N+1:ℝ)] at ht
  exact (not_lt_of_ge hg) ht
end Green17
end
section
namespace Green17
namespace SwapState
open Classical
def residualSwap {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (s:SwapState I S):ℝ:=
  √(swapE (s.weights w) (fun x => s.target f x-s.approx x)
    (fun x => s.target f x-s.approx x))
def Stop {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (γ:ℝ) (N:ℕ)
    (s:SwapState I S):Prop:=
  N ≤ s.rankBudget ∨ s.residualSwap w f < γ*wordEnergy (s.weights w) (s.target f)
def GoodInvariant {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ E₀:ℝ) (N:ℕ)
    (s:SwapState I S):Prop:=
  s.rankBudget ≤ N ∧
  ((γ^2/8)/(C+γ^2/4+1))^s.rankBudget * E₀ ≤ wordEnergy (s.weights w) (s.target f) ∧
  MaskRankLE s.rankBudget s.split s.approx ∧
  wordEnergy (s.weights w) (fun x => s.target f x-s.approx x) ≤
    wordEnergy (s.weights w) (s.target f)
lemma initial_goodInvariant {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (N:ℕ) (color:I → Bool):
    (initial color).GoodInvariant w f C γ (wordEnergy w f) N:= by
  refine ⟨Nat.zero_le _,?_,maskRankLE_zero _ _,?_⟩
  · simpa [initial] using (initial_energy w f color).ge
  · change wordEnergy _ (fun x => (initial color).target f x-0) ≤ _
    simp only [sub_zero,le_refl]
lemma next_goodInvariant {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ E₀:ℝ) (N:ℕ)
    (hw:∀i x,0 < w i x) (hC:0 < C)
    (s:SwapState I S) (a:HalfAction I S) (hs:s.GoodInvariant w f C γ E₀ N)
    (hst:¬s.Stop w f γ N) (ha:s.IsGood w f C γ a):
    (next w f C γ hw s a).GoodInvariant w f C γ E₀ N:= by
  let κ:= (γ^2/8)/(C+γ^2/4+1)
  have hκ:0 ≤ κ:= div_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    (by linarith [sq_nonneg γ])
  have hr:= next_rankBudget w f C γ hw s a ha
  have hNotRank:s.rankBudget < N:= lt_of_not_ge fun h => hst (Or.inl h)
  obtain ⟨hm,hE,_,hD⟩:= next_inequalities w f C γ hw s a ha
  refine ⟨by simpa [hr] using Nat.succ_le_of_lt hNotRank,?_,by simpa [hr] using hm,hD⟩
  have he:= mul_le_mul_of_nonneg_left hs.2.1 hκ
  have hE':κ * wordEnergy (s.weights w) (s.target f) ≤
      wordEnergy ((next w f C γ hw s a).weights w) ((next w f C γ hw s a).target f):= by
    simpa only [κ,div_mul_eq_mul_div] using hE
  change κ^((next w f C γ hw s a).rankBudget) * E₀ ≤ _
  rw [hr,pow_succ',mul_assoc]
  exact he.trans hE'
lemma stopsBy_rank {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (N:ℕ)
    (hw:∀i x,0 < w i x) (t:ℕ) (s:SwapState I S)
    (h:N ≤ s.rankBudget+t):
    stopsBy (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t s:= by
  induction t generalizing s with
  | zero =>
    change s.Stop w f γ N
    exact Or.inl (by simpa using h)
  | succ t ih =>
    intro _ a ha
    apply ih
    rw [next_rankBudget w f C γ hw s a ha]
    omega
lemma exists_averaged_good_stop {I S:Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ B:ℝ) (N:ℕ)
    (hw:∀i x,0 < w i x) (h1:∀i,∑ x,w i x = 1)
    (hC:0 < C) (hγ:0 < γ) (hB:0 < B) (hf:∀x,‖f x‖ ≤ B)
    (hE₀:0 < wordEnergy w f):
    let κ:= (γ^2/8)/(C+γ^2/4+1)
    let b:= min 1 ((γ^2/2)*((γ^2/8)*(κ^N*wordEnergy w f)/((C+γ^2/4+1)*B^2)))
∃t ≤ N,b^N/(N+1:ℝ) ≤ ∑ color:I → Bool,((1/2:ℝ)^Fintype.card I) *
      firstStopMass (fun _ => halfActionMass w) (next w f C γ hw)
        (Stop w f γ N) (IsGood w f C γ) t (initial color):= by
  classical
  let κ:= (γ^2/8)/(C+γ^2/4+1)
  let L:= κ^N*wordEnergy w f
  let b:= min 1 ((γ^2/2)*((γ^2/8)*L/((C+γ^2/4+1)*B^2)))
  let Inv:= GoodInvariant w f C γ (wordEnergy w f) N
  have hden:0 < C+γ^2/4+1:= by linarith [sq_nonneg γ]
  have hκ:0 < κ:= div_pos (by positivity) hden
  have hκ₁:κ ≤ 1:= (div_le_one hden).2 (by linarith [sq_nonneg γ])
  have hL:0 < L:= mul_pos (pow_pos hκ _) hE₀
  have hb:0 ≤ b:= by
    exact le_min zero_le_one (by positivity)
  have hb₁:b ≤ 1:= min_le_left _ _
  have hstep (s:SwapState I S) (hi:Inv s) (hs:¬s.Stop w f γ N):
      b ≤ ∑ a,if s.IsGood w f C γ a then halfActionMass w a else 0:= by
    have hle:L ≤ wordEnergy (s.weights w) (s.target f):=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hκ₁ hi.1) hE₀.le).trans hi.2.1
    have hbig:γ*wordEnergy (s.weights w) (s.target f) ≤ s.residualSwap w f:=
      le_of_not_gt (fun h => hs (Or.inr h))
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (mul_nonneg hden.le (sq_nonneg B))) (by positivity)).trans ?_)
    exact good_mass w f C γ B s hw h1 hC hγ hB hf (hL.trans_le hle) hi.2.2.1 hi.2.2.2 hbig
  have hμ:∑ _c:I → Bool,(1/2:ℝ)^Fintype.card I = 1:= by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  apply exists_averaged_firstStopMass_ge (fun _ => halfActionMass w) (next w f C γ hw)
    (Stop w f γ N) (IsGood w f C γ) initial (fun _:I → Bool => (1/2)^Fintype.card I)
    (fun _ => by positivity) hμ N
    (fun color => stopsBy_rank w f C γ N hw N (initial color) (by simp [initial])) (b^N)
  intro color
  exact adaptiveSuccessMass_ge_pow (fun _ => halfActionMass w) (next w f C γ hw)
    (Stop w f γ N) (IsGood w f C γ) Inv b hb hb₁ (fun _ => halfActionMass_nonneg w
      (fun i x => (hw i x).le)) hstep (next_goodInvariant w f C γ _ N hw hC) N
    (initial color) (initial_goodInvariant w f C γ N color)
end SwapState
end Green17
end
section
namespace Green17
namespace SwapState
def normSwap {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ):ℝ:=
  √(swapE w f f) / wordEnergy w f
lemma walk_certified_of_pos {I S:Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (hw:∀i x,0 < w i x)
    (stop:SwapState I S → Prop) (t:ℕ) (ht:0 < t)
    (s:SwapState I S) (a:Fin t → HalfAction I S)
    (ha:isFirstStopOnWord (next w f C γ hw) stop (IsGood w f C γ) t s a):
    let e:= actionWalk (next w f C γ hw) t s a
    IsTopMaskSchmidt e.split (e.weights w) (e.target f) e.approx e.rankBudget:= by
  induction t generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,hg,hrest⟩:= ha
    rw [actionWalk]
    cases n with
    | zero =>
      rw [actionWalk]
      exact next_certified w f C γ hw s (a 0) hg
    | succ n =>
      exact ih (Nat.succ_pos _) _ _ hrest
lemma initial_potential {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C:ℝ) (color:I → Bool)
    (hE:0 < wordEnergy w f):
    swapPotential ((initial color).weights w) ((initial color).target f)
      (initial color).approx C = C*normSwap w f-1:= by
  unfold swapPotential normSwap
  simp only [show (initial (S:= S) color).approx = (fun _ => 0) by rfl,sub_zero]
  rw [initial_energy,initial_swap]
  field_simp
lemma successful_terminal_scores {I S:Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ:ℝ) (N t:ℕ)
    (hw:∀i x,0 < w i x) (hC:0 < C) (hγ:0 < γ)
    (hE:0 < wordEnergy w f) (hNt:t ≤ N) (hN:2 ≤ (N:ℝ)*(γ^2/4))
    (hγscore:γ ≤ normSwap w f)
    (color:I → Bool) (a:Fin t → HalfAction I S)
    (ha:isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t
      (initial color) a):
    let e:= actionWalk (next w f C γ hw) t (initial color) a
    let κ:= (γ^2/8)/(C+γ^2/4+1)
    let v:= e.weights w
    let g:= e.target f
    e.rankBudget = t ∧ 0 < t ∧
    IsTopMaskSchmidt e.split v g e.approx t ∧
    κ^N * wordEnergy w f ≤ wordEnergy v g ∧
    0 < wordEnergy v g ∧
    normSwap w f - 1/C ≤ normSwap v g ∧
    ((t = N ∧ normSwap w f + 1/C ≤ normSwap v g) ∨
      (t < N ∧ √(swapE v (fun x => g x-e.approx x) (fun x => g x-e.approx x)) <
        γ*wordEnergy v g)):= by
  dsimp only
  let e:= actionWalk (next w f C γ hw) t (initial color) a
  let κ:= (γ^2/8)/(C+γ^2/4+1)
  let v:= e.weights w
  let g:= e.target f
  let E:= wordEnergy v g
  let D:= wordEnergy v (fun x => g x-e.approx x)
  obtain ⟨hr,hv,hen⟩:= walk_bounds w f C γ hC hw (Stop w f γ N) t (initial color) a ha
  have hr':e.rankBudget = t:= by simpa [initial,e] using hr
  rw [initial_potential w f C color hE] at hv
  rw [initial_energy] at hen
  have hden:0 < C+γ^2/4+1:= by linarith [sq_nonneg γ]
  have hκ:0 < κ:= div_pos (by positivity) hden
  have hκ₁:κ ≤ 1:= (div_le_one hden).2 (by linarith [sq_nonneg γ])
  have hFloor:κ^N*wordEnergy w f ≤ E:=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hκ₁ hNt) hE.le).trans hen
  have hEp:0 < E:= (mul_pos (pow_pos hκ _) hE).trans_le hFloor
  have hD:0 ≤ D:= wordEnergy_nonneg v _ (fun i x => (hw i.val x).le)
  have hv':C*normSwap w f-1+(t:ℝ)*(γ^2/4) ≤
      C*normSwap v g-D/E:= by
    have heq:swapPotential v g e.approx C = C*normSwap v g-D/E:= by
      unfold swapPotential normSwap
      change (C*√(swapE v g g)-D)/E = C*(√(swapE v g g)/E)-D/E
      rw [sub_div,mul_div_assoc]
    exact hv.trans_eq heq
  have hscore:= swap_terminal_score t hC (div_nonneg hD hEp.le) hv'
  have hInv:= actionWalk_terminal_of_firstStop (next w f C γ hw) (Stop w f γ N)
    (IsGood w f C γ) (GoodInvariant w f C γ (wordEnergy w f) N)
    (next_goodInvariant w f C γ _ N hw hC) t (initial color)
    (initial_goodInvariant w f C γ N color) a ha
  have hNo:∀(tt:ℕ),tt = 0 →∀aa:Fin tt → HalfAction I S,
      ¬isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) tt (initial color) aa:= by
    intro tt h0t aa hf
    subst tt
    have H:Stop w f γ N (initial color):= hf
    rcases H with h | h
    · have h0:N = 0:= by simpa [initial] using h
      norm_num [h0] at hN
    · unfold residualSwap at h
      simp only [show (initial (S:= S) color).approx = (fun _ => 0) by rfl,sub_zero] at h
      rw [initial_energy,initial_swap] at h
      exact (not_lt_of_ge ((le_div_iff₀ hE).mp hγscore)) h
  have ht:0 < t:= Nat.pos_of_ne_zero (fun h => hNo t h a ha)
  have hcert:= walk_certified_of_pos w f C γ hw (Stop w f γ N) t ht (initial color) a ha
  change IsTopMaskSchmidt e.split v g e.approx e.rankBudget at hcert
  rw [hr'] at hcert
  refine ⟨hr',ht,hcert,hFloor,hEp,hscore.1,?_⟩
  by_cases he:t=N
  · exact Or.inl ⟨he,hscore.2 (by simpa [he] using hN)⟩
  · have hlt:= lt_of_le_of_ne hNt he
    rcases hInv.2 with h | h
    · exact False.elim (Nat.not_le_of_lt hlt (h.trans hr'.le))
    · exact Or.inr ⟨hlt,h⟩
end SwapState
end Green17
end
section
namespace Green17
def fourthPhase (q:Fin 4):ℂ:=
  if q = 0 then 1 else if q = 1 then -1 else if q = 2 then Complex.I else -Complex.I
lemma fourthPhase_scalar (a b:ℕ) (ha:a ≤ 2) (hb:b ≤ 2):
    (∑ q:Fin 4,fourthPhase q ^ a * star (fourthPhase q) ^ b) =
      if a = b then 4 else 0:= by
  interval_cases a <;> interval_cases b <;>
    simp [Fin.sum_univ_four,fourthPhase,pow_succ,Complex.conj_I,
      Complex.I_mul_I] <;> ring
def phaseMultiplicity {ι:Type*} [DecidableEq ι] (i j x:ι):ℕ:=
  (if x = i then 1 else 0) + (if x = j then 1 else 0)
lemma phaseMultiplicity_le {ι:Type*} [DecidableEq ι] (i j x:ι):
    phaseMultiplicity i j x ≤ 2:= by
  unfold phaseMultiplicity
  split <;> split <;> decide
lemma phaseMultiplicity_count {ι:Type*} [DecidableEq ι] (i j x:ι):
    phaseMultiplicity i j x = Multiset.count x (i::ₘ j::ₘ (0:Multiset ι)):= by
  simp [phaseMultiplicity,Multiset.count_cons,Multiset.count_singleton,add_comm]
lemma product_phaseMultiplicity {ι:Type*} [DecidableEq ι] [Fintype ι]
    {R:Type*} [CommMonoid R] (g:ι → R) (i j:ι):
    (∏ x,g x ^ phaseMultiplicity i j x) = g i * g j:= by
  have h (x a:ι):g x ^ (if x = a then 1 else 0:ℕ) = if x = a then g x else 1:= by
    split <;> simp
  simp only [phaseMultiplicity,pow_add,h,Finset.prod_mul_distrib,Finset.prod_ite_eq',
    Finset.mem_univ,ite_true]
def fourthPhaseExpect {ι:Type*} [Fintype ι] [DecidableEq ι]
    (f:(ι → Fin 4) → ℂ):ℂ:=
  (∑ ω,f ω) / (4:ℂ) ^ Fintype.card ι
lemma fourthPhase_moment {ι:Type*} [Fintype ι] [DecidableEq ι]
    (i j k l:ι):
    fourthPhaseExpect (fun ω => fourthPhase (ω i) * fourthPhase (ω j) *
      star (fourthPhase (ω k) * fourthPhase (ω l))) =
      if (i::ₘ j::ₘ (0:Multiset ι)) = k::ₘ l::ₘ 0 then 1 else 0:= by
  let g (x:ι) (q:Fin 4):=
    fourthPhase q ^ phaseMultiplicity i j x * star (fourthPhase q) ^ phaseMultiplicity k l x
  have h (ω:ι → Fin 4):
      (∏ x,g x (ω x)) = fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)):= by
    unfold g
    rw [Finset.prod_mul_distrib,product_phaseMultiplicity,product_phaseMultiplicity]
    simp
  have factored:
      (∑ ω:ι → Fin 4,∏ x,g x (ω x)) = ∏ x,∑ q:Fin 4,g x q:= by
    simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset Finset.univ g
  have scalar (x:ι):
      (∑ q,g x q) = if phaseMultiplicity i j x = phaseMultiplicity k l x then 4 else 0:=
    fourthPhase_scalar _ _ (phaseMultiplicity_le _ _ _) (phaseMultiplicity_le _ _ _)
  have den:(4:ℂ) ^ Fintype.card ι ≠ 0:= pow_ne_zero _ (by norm_num)
  unfold fourthPhaseExpect
  simp only [← h,factored,scalar]
  by_cases he:(i::ₘ j::ₘ (0:Multiset ι)) = k::ₘ l::ₘ 0
  · have hh (x:ι):phaseMultiplicity i j x = phaseMultiplicity k l x:= by
      simp only [phaseMultiplicity_count,he]
    simp only [if_pos he,hh,ite_true,Finset.prod_const,Finset.card_univ,div_self den]
  · have hbad:∃x,phaseMultiplicity i j x ≠ phaseMultiplicity k l x:= by
      simpa only [Multiset.ext,← phaseMultiplicity_count,not_forall] using he
    obtain ⟨x,hx⟩:= hbad
    have hz:(∏ y:ι,(if phaseMultiplicity i j y = phaseMultiplicity k l y then (4:ℂ) else 0)) = 0:=
      Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
    rw [if_neg he,hz,zero_div]
lemma phasePair_eq_iff {ι:Type*} [DecidableEq ι] (i j k l:ι):
    (i::ₘ j::ₘ (0:Multiset ι)) = k::ₘ l::ₘ 0 ↔
      (i = k ∧ j = l) ∨ (i = l ∧ j = k):= by
  by_cases h:i = k
  · subst k
    simp only [Multiset.cons_inj_right,Multiset.cons_inj_left,true_and]
    exact ⟨Or.inl,fun h => h.elim id (fun q => q.2.trans q.1)⟩
  · constructor
    · intro he
      have ik:i ∈ k::ₘ l::ₘ (0:Multiset ι):= by rw [← he]; simp
      have il:i = l:= by simpa [h] using ik
      subst l
      have eq:i::ₘ j::ₘ (0:Multiset ι) = i::ₘ k::ₘ 0:= by
        rw [← Multiset.cons_swap k i]
        exact he
      exact Or.inr ⟨rfl,by simpa using eq⟩
    · rintro (⟨hn,_⟩ | ⟨rfl,rfl⟩)
      · exact (h hn).elim
      · exact Multiset.cons_swap _ _ _
lemma phasePair_contract {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ι → ι → ℂ) (i j:ι):
    (∑ k,∑ l,if (i::ₘ j::ₘ (0:Multiset ι)) = k::ₘ l::ₘ 0 then K i j k l else 0) =
      K i j i j + if i = j then 0 else K i j j i:= by
  simp only [phasePair_eq_iff]
  by_cases hij:i = j
  · subst j
    have disj (k l:ι):(i = k ∧ i = l) ∨ (i = l ∧ i = k) ↔ (i = k ∧ i = l):= by tauto
    simp_rw [disj,ite_and,← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,add_zero]
  · have point (k l:ι):
        (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then K i j k l else 0) =
        (if i = k ∧ j = l then K i j k l else 0) +
        (if j = k ∧ i = l then K i j k l else 0):= by
      by_cases a:i = k ∧ j = l <;> by_cases b:j = k ∧ i = l
      · exact (hij (a.1.trans b.1.symm)).elim
      · rw [if_pos a,if_neg b,add_zero]
        exact if_pos (Or.inl a)
      · rw [if_neg a,if_pos b,zero_add]
        exact if_pos (Or.inr ⟨b.2,b.1⟩)
      · have nb:¬(i=l ∧ j=k):= fun q => b ⟨q.2,q.1⟩
        simp [a,b,nb]
    simp_rw [point,Finset.sum_add_distrib,ite_and,← Finset.ite_sum_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,if_neg hij]
lemma fourthPhaseExpect_sum {ι T:Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
    (f:T → (ι → Fin 4) → ℂ):
    fourthPhaseExpect (fun ω => ∑ t,f t ω) = ∑ t,fourthPhaseExpect (f t):= by
  unfold fourthPhaseExpect
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]
lemma fourthPhaseExpect_mul_left {ι:Type*} [Fintype ι] [DecidableEq ι]
    (c:ℂ) (f:(ι → Fin 4) → ℂ):
    fourthPhaseExpect (fun ω => c * f ω) = c * fourthPhaseExpect f:= by
  simp only [fourthPhaseExpect,← Finset.mul_sum,mul_div_assoc]
lemma fourthPhase_weightedPairs {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ι → ι → ℂ):
    fourthPhaseExpect (fun ω => ∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,
      K i j k l * (fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)))) =
       ∑ i:ι,∑ j:ι,(K i j i j + (if i = j then 0 else K i j j i)):= by
  simp_rw [fourthPhaseExpect_sum,fourthPhaseExpect_mul_left,fourthPhase_moment,
    mul_ite,mul_one,mul_zero,phasePair_contract]
lemma fourthPhase_weightedPairs_symmetric {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ι → ι → ℂ) (symm:∀i j,K i j j i = K i j i j):
    fourthPhaseExpect (fun ω => ∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,
      K i j k l * (fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)))) =
      (∑ i,K i i i i) + 2 * (∑ i,∑ j,if i = j then 0 else K i j i j):= by
  rw [fourthPhase_weightedPairs]
  have h (i:ι):(∑ j,K i j i j) = K i i i i + (∑ j,if i = j then 0 else K i j i j):= by
    have hp (j:ι):K i j i j =
        (if i = j then K i j i j else 0) + (if i = j then 0 else K i j i j):= by
      split <;> simp
    calc
      _ = ∑ j,((if i = j then K i j i j else 0) + (if i = j then 0 else K i j i j)):=
        Finset.sum_congr rfl fun j _ => hp j
      _ = _:= by rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos (Finset.mem_univ i)]
  simp_rw [symm,Finset.sum_add_distrib,h]
  rw [Finset.sum_add_distrib]
  ring
end Green17
end
section
namespace Green17
def phaseMix {ι X:Type*} [Fintype ι]
    (h:ι → X → ℂ) (ω:ι → Fin 4) (x:X):ℂ:=
  ∑ i,fourthPhase (ω i) * h i x
lemma phaseMix_fourPoint_expand {ι X:Type*} [Fintype ι]
    (h:ι → X → ℂ) (ω:ι → Fin 4) (a b c d:X):
    phaseMix h ω a * phaseMix h ω b * star (phaseMix h ω c * phaseMix h ω d) =
      ∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,
        (h i a * h j b * star (h k c * h l d)) *
          (fourthPhase (ω i) * fourthPhase (ω j) * star (fourthPhase (ω k) * fourthPhase (ω l))):= by
  have expand (f g u v:ι → ℂ):
      (∑ i,f i) * (∑ j,g j) * ((∑ k,u k) * (∑ l,v l)) =
        ∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,(f i * (g j * (u k * v l))):= by
    simp only [mul_assoc]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  have hm:star (phaseMix h ω c * phaseMix h ω d) =
      (∑ k:ι,star (fourthPhase (ω k) * h k c)) *
        (∑ l:ι,star (fourthPhase (ω l) * h l d)):= by
    simp [phaseMix,mul_comm]
  rw [hm]
  unfold phaseMix
  rw [expand]
  apply Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => ?_
  apply Finset.sum_congr rfl fun k _ => ?_
  apply Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul']
  ring
lemma swapJointMean_sum_phase {I S T:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype T] (W:((I → S) × (I → S)) → ℂ)
    (F:T → ((I → S) × (I → S)) → ((I → S) × (I → S)) → ℂ):
    swapJointMean W (fun p q => ∑ t,F t p q) = ∑ t,swapJointMean W (F t):= by
  simp only [swapJointMean,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s:= (Finset.univ:Finset ((I → S) × (I → S))))
    (t:= (Finset.univ:Finset T))]
  rw [Finset.sum_comm]
lemma swapJointMean_mul_right_phase {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (W:((I → S) × (I → S)) → ℂ)
    (F:((I → S) × (I → S)) → ((I → S) × (I → S)) → ℂ) (c:ℂ):
    swapJointMean W (fun p q => F p q * c) = swapJointMean W F * c:= by
  simp only [swapJointMean,← mul_assoc,← Finset.sum_mul]
  ring
lemma wordSwapFour_phaseMix_expand {I S ι:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] (w:I → S → ℝ) (h:ι → (I → S) → ℂ) (ω:ι → Fin 4):
    wordSwapFour w (phaseMix h ω) (phaseMix h ω) (phaseMix h ω) (phaseMix h ω) =
      ∑ i:ι,∑ j:ι,∑ k:ι,∑ l:ι,
        wordSwapFour w (h i) (h j) (h k) (h l) *
          (fourthPhase (ω i) * fourthPhase (ω j) * star (fourthPhase (ω k) * fourthPhase (ω l))):= by
  simp_rw [wordSwapFour_eq_swapJointMean,phaseMix_fourPoint_expand,
    swapJointMean_sum_phase,swapJointMean_mul_right_phase]
lemma wordSwapFour_conjugate_exchange_phase {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (a b c d:(I → S) → ℂ):
    wordSwapFour w a b d c = wordSwapFour w a b c d:= by
  unfold wordSwapFour
  apply Finset.sum_congr rfl
  intro p _
  have e:= swapAverage_precompose_exchangePair (fun q => c q.1 * d q.2) Finset.univ p
  simp only [exchangePair_univ,Prod.fst_swap,Prod.snd_swap] at e
  have e':swapAverage (fun q => d q.1 * c q.2) p = swapAverage (fun q => c q.1 * d q.2) p:= by
    simpa only [mul_comm] using e
  rw [e']
lemma swapE_phaseMix_ordered {I S ι:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [DecidableEq ι] (w:I → S → ℝ) (h:ι → (I → S) → ℂ):
    fourthPhaseExpect (fun ω => (swapE w (phaseMix h ω) (phaseMix h ω):ℂ)) =
      (∑ i,wordSwapFour w (h i) (h i) (h i) (h i)) +
      2 * (∑ i,∑ j,if i = j then 0 else wordSwapFour w (h i) (h j) (h i) (h j)):= by
  simp_rw [← wordSwapFour_repeated,wordSwapFour_phaseMix_expand]
  exact fourthPhase_weightedPairs_symmetric _ fun i j =>
    wordSwapFour_conjugate_exchange_phase w (h i) (h j) (h i) (h j)
lemma wordSwapFour_scale_phase {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (a b c d:(I → S) → ℂ) (α β γ δ:ℂ):
    wordSwapFour w (fun x => α * a x) (fun x => β * b x)
        (fun x => γ * c x) (fun x => δ * d x) =
      wordSwapFour w a b c d * (α * β * star (γ * δ)):= by
  simp only [wordSwapFour_eq_swapJointMean]
  rw [← swapJointMean_mul_right_phase]
  congr 1
  funext p q
  simp only [star_mul']
  ring
end Green17
end
section
namespace Green17
def swapNorm {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ):ℝ:=
  √(√(swapE w f f))
variable {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable (w:I → S → ℝ) (f g f₁ f₂ f₃ f₄:(I → S) → ℂ)
lemma swapNorm_nonneg:0 ≤ swapNorm w f:= Real.sqrt_nonneg _
lemma swapNorm_pow_four (hw:∀i a,0 ≤ w i a):
    swapNorm w f ^ 4 = swapE w f f:= by
  calc
    _ = ((swapNorm w f)^2)^2:= by ring
    _ = (√(swapE w f f))^2:= by
      rw [swapNorm,Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = _:= Real.sq_sqrt (swapE_nonneg w f f hw)
lemma wordSwapFour_le_fourthNorm (hw:∀i a,0 ≤ w i a):
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ≤
      swapNorm w f₁ * swapNorm w f₂ *
      (swapNorm w f₃ * swapNorm w f₄):= by
  apply le_of_pow_le_pow_left₀ (by positivity:(4:ℕ) ≠ 0) (mul_nonneg (mul_nonneg (swapNorm_nonneg w f₁) (swapNorm_nonneg w f₂))
    (mul_nonneg (swapNorm_nonneg w f₃) (swapNorm_nonneg w f₄)))
  simp only [mul_pow,swapNorm_pow_four _ _ hw]
  exact wordSwapFour_fourth_le _ _ _ _ _ hw
lemma wordSwapFour_add_first:
    wordSwapFour w (f + g) f₂ f₃ f₄ =
      wordSwapFour w f f₂ f₃ f₄ + wordSwapFour w g f₂ f₃ f₄:= by
  simp only [wordSwapFour,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
lemma wordSwapFour_add_second:
    wordSwapFour w f₁ (f + g) f₃ f₄ =
      wordSwapFour w f₁ f f₃ f₄ + wordSwapFour w f₁ g f₃ f₄:= by
  simp only [wordSwapFour,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
lemma wordSwapFour_add_third:
    wordSwapFour w f₁ f₂ (f + g) f₄ =
      wordSwapFour w f₁ f₂ f f₄ + wordSwapFour w f₁ f₂ g f₄:= by
  simp only [wordSwapFour,swapAverage,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,
    add_div,star_add]
lemma wordSwapFour_add_fourth:
    wordSwapFour w f₁ f₂ f₃ (f + g) =
      wordSwapFour w f₁ f₂ f₃ f + wordSwapFour w f₁ f₂ f₃ g:= by
  simp only [wordSwapFour,swapAverage,Pi.add_apply,mul_add,Finset.sum_add_distrib,
    add_div,star_add]
lemma swapNorm_add (hw:∀i a,0 ≤ w i a):
    swapNorm w (f + g) ≤ swapNorm w f + swapNorm w g:= by
  let N:= swapNorm w f + swapNorm w g
  have h₁ (a b c:(I → S) → ℂ):
      ‖wordSwapFour w (f + g) a b c‖ ≤
        N * swapNorm w a * (swapNorm w b * swapNorm w c):= by
    rw [wordSwapFour_add_first]
    refine (norm_add_le _ _).trans ?_
    dsimp [N]
    rw [add_mul,add_mul]
    exact add_le_add (wordSwapFour_le_fourthNorm _ _ _ _ _ hw)
      (wordSwapFour_le_fourthNorm _ _ _ _ _ hw)
  have h₂ (b c:(I → S) → ℂ):
      ‖wordSwapFour w (f + g) (f + g) b c‖ ≤
        N * N * (swapNorm w b * swapNorm w c):= by
    rw [wordSwapFour_add_second]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₁ f b c) (h₁ g b c)).trans_eq (by dsimp [N]; ring)
  have h₃ (c:(I → S) → ℂ):
      ‖wordSwapFour w (f + g) (f + g) (f + g) c‖ ≤ N * N * (N * swapNorm w c):= by
    rw [wordSwapFour_add_third]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₂ f c) (h₂ g c)).trans_eq (by dsimp [N]; ring)
  have h₄:
      ‖wordSwapFour w (f + g) (f + g) (f + g) (f + g)‖ ≤ N * N * (N * N):= by
    rw [wordSwapFour_add_fourth]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₃ f) (h₃ g)).trans_eq (by dsimp [N]; ring)
  rw [wordSwapFour_repeated,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (swapE_nonneg _ _ _ hw)] at h₄
  apply le_of_pow_le_pow_left₀ (by positivity:(4:ℕ) ≠ 0) (add_nonneg (swapNorm_nonneg w f) (swapNorm_nonneg w g))
  rw [swapNorm_pow_four _ _ hw]
  exact h₄.trans_eq (by change N * N * (N * N) = N^4; ring)
lemma swapNorm_le_L2 (hw:∀i a,0 ≤ w i a):
    swapNorm w f ≤ √(wordEnergy w f):= by
  have he:0 ≤ wordEnergy w f:= by
    unfold wordEnergy
    exact Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i (x i)) (sq_nonneg _)
  have h:= swapE_le_norm_products w f f hw
  change swapE w f f ≤ wordEnergy w f * wordEnergy w f at h
  apply le_of_pow_le_pow_left₀ (by positivity:(4:ℕ) ≠ 0) (Real.sqrt_nonneg (wordEnergy w f))
  rw [swapNorm_pow_four _ _ hw]
  convert h using 1 <;> try rfl
  calc
    (√(wordEnergy w f))^4 = ((√(wordEnergy w f))^2)^2:= by ring
    _ = wordEnergy w f * wordEnergy w f:= by rw [Real.sq_sqrt he,pow_two]
lemma swapE_smul_same (c:ℂ):
    swapE w (c • f) (c • f) = ‖c‖^4 * swapE w f f:= by
  rw [swapE_eq_gram_sq,swapE_eq_gram_sq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h (q:(I → S) × (I → S)):
      (c • f) q.1 * (c • f) q.2 = c^2 * (f q.1 * f q.2):= by
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hs:
      swapAverage (fun q => (c • f) q.1 * (c • f) q.2) p =
        c^2 * swapAverage (fun q => f q.1 * f q.2) p:= by
    simp_rw [h]
    unfold swapAverage
    rw [← Finset.mul_sum,mul_div_assoc]
  rw [hs,norm_mul,Complex.norm_pow]
  ring
lemma swapNorm_smul (c:ℂ) (hw:∀i a,0 ≤ w i a):
    swapNorm w (c • f) = ‖c‖ * swapNorm w f:= by
  have h:swapNorm w (c • f)^4 = (‖c‖ * swapNorm w f)^4:= by
    rw [mul_pow,swapNorm_pow_four _ _ hw,swapNorm_pow_four _ _ hw,
      swapE_smul_same]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (by decide:(4:ℕ) ≠ 0)
      (mul_nonneg (norm_nonneg _) (swapNorm_nonneg _ _)) h.le
  · exact le_of_pow_le_pow_left₀ (by decide:(4:ℕ) ≠ 0)
      (swapNorm_nonneg _ _) h.ge
end Green17
end
section
namespace Green17
lemma schmidt_pair_projector_both {I J S K:Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J]
    (f:(I ⊕ J → S) → ℂ) (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (lam:K → ℝ)
    (hf:∀z,f z =
      ∑ k,(lam k:ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (p:((I ⊕ J) → S) × ((I ⊕ J) → S)):
    swapAverage (fun q => f q.1 * f q.2) p =
      swapAverage (fun q => ∑ k:K × K,schmidtPairCoeff b lam (sumWordPairs I J S p).2 k *
        (a k.1 q.1 * a k.2 q.2)) (sumWordPairs I J S p).1:= by
  let G (q:(I → S) × (I → S)) (r:(J → S) × (J → S)):=
    (∑ k,(lam k:ℂ) * a k q.1 * b k r.1) * ∑ k,(lam k:ℂ) * a k q.2 * b k r.2
  have hfun:(fun q:((I ⊕ J) → S) × ((I ⊕ J) → S) => f q.1 * f q.2) =
      fun q => G (sumWordPairs I J S q).1 (sumWordPairs I J S q).2:= by
    funext q
    rw [hf q.1,hf q.2]
    rfl
  rw [hfun,swapAverage_sum_coordinates]
  have hright (q:(I → S) × (I → S)) (r:(J → S) × (J → S)):
      swapAverage (G q) r =
          ∑ k:K × K,schmidtPairCoeff b lam r k * (a k.1 q.1 * a k.2 q.2):= by
    have he:G q = fun r =>
        ∑ k:K × K,((lam k.1:ℂ) * (lam k.2:ℂ) * (a k.1 q.1 * a k.2 q.2)) *
          (b k.1 r.1 * b k.2 r.2):= by
      funext r
      dsimp only [G]
      rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,swapAverage_sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold schmidtPairCoeff
    ring
  simp_rw [hright]
lemma swapE_le_one_sided_schmidt {I J S K:Type*} [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (lam:K → ℝ)
    (hw:∀i x,0 ≤ w i x)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hf:∀z,f z =
      ∑ k,(lam k:ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j))):
    swapE w f f ≤
      ∑ i:K,∑ j:K,lam i ^ 2 * lam j ^ 2 *
        swapE (fun k => w (Sum.inr k)) (b i) (b j):= by
  let W:= pairWeight (fun i:I => w (Sum.inl i))
  let V:= pairWeight (fun j:J => w (Sum.inr j))
  let C:= schmidtPairCoeff b lam
  let A (k:K × K) (q:(I → S) × (I → S)):= a k.1 q.1 * a k.2 q.2
  have hA:∀i j,wInner W (A i) (A j) = if i = j then 1 else 0:=
    weighted_orthonormal_pair (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) a ha
  rw [swapE_eq_gram_sq]
  simp_rw [schmidt_pair_projector_both f a b lam hf]
  calc
    _ = ∑ r,V r * ∑ q,W q * ‖swapAverage (fun t => ∑ k:K × K,C r k * A k t) q‖^2:= by
      let H (p:(((I → S) × (I → S)) × ((J → S) × (J → S)))):=
        W p.1 * V p.2 * ‖swapAverage (fun t => ∑ k:K × K,C p.2 k * A k t) p.1‖^2
      calc
        _ = ∑ p,H p:= by
          apply Fintype.sum_equiv (sumWordPairs I J S)
          intro p
          change pairWeight w p * _ = _
          rw [sumWordPairs_product_weight]
        _ = _:= by
          rw [Fintype.sum_prod_type,Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          dsimp only [H]
          ring
    _ ≤ ∑ r,V r * ∑ k:K × K,‖C r k‖ ^ 2:= by
      apply Finset.sum_le_sum
      intro r _
      have hv:0 ≤ V r:= mul_nonneg
        (Finset.prod_nonneg fun j _ => hw (Sum.inr j) _)
        (Finset.prod_nonneg fun j _ => hw (Sum.inr j) _)
      apply mul_le_mul_of_nonneg_left _ hv
      have H:= swapAverage_contracts_sq W (fun t => ∑ k:K × K,C r k * A k t)
        (pairWeight_exchange _)
        (fun q => mul_nonneg (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)
          (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _))
      exact H.trans_eq (weighted_orthonormal_sum_norm_sq W A (C r) hA)
    _ = ∑ k:K × K,(lam k.1 ^ 2 * lam k.2 ^ 2) *
          ∑ r,V r * ‖swapAverage (fun q => b k.1 q.1 * b k.2 q.2) r‖ ^ 2:= by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      simp only [C,schmidtPairCoeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      ring
    _ = _:= by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [swapE_eq_gram_sq]
      rfl
end Green17
end
section
namespace Green17
lemma swapAverage_const_mul {I S:Type*} [Fintype I] [DecidableEq I]
    (f:((I → S) × (I → S)) → ℂ) (c:ℂ) (p:(I → S) × (I → S)):
    swapAverage (fun q => c*f q) p = c*swapAverage f p:= by
  unfold swapAverage
  rw [← Finset.mul_sum]
  ring
lemma swapAverage_tensor_word {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f:(I → S) → ℂ) (g:(J → S) → ℂ)
    (p:((I ⊕ J) → S) × ((I ⊕ J) → S)):
    let H (x:I ⊕ J → S):= f (fun i => x (Sum.inl i)) * g (fun j => x (Sum.inr j))
    swapAverage (fun q => H q.1 * H q.2) p =
      swapAverage (fun q => f q.1*f q.2) (sumWordPairs I J S p).1 *
      swapAverage (fun q => g q.1*g q.2) (sumWordPairs I J S p).2:= by
  dsimp only
  let F (q:(I → S) × (I → S)):= f q.1*f q.2
  let G (q:(J → S) × (J → S)):= g q.1*g q.2
  have hfun:(fun q:((I ⊕ J) → S) × ((I ⊕ J) → S) =>
      (f (fun i => q.1 (Sum.inl i)) * g (fun j => q.1 (Sum.inr j))) *
      (f (fun i => q.2 (Sum.inl i)) * g (fun j => q.2 (Sum.inr j)))) =
      fun q => F (sumWordPairs I J S q).1 * G (sumWordPairs I J S q).2:= by
    funext q
    simp only [F,G,sumWordPairs,rectPairEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
      Prod.map_fst,Prod.map_snd,Equiv.coe_fn_mk]
    have h₁ (x:I ⊕ J → S):(Equiv.sumArrowEquivProdArrow I J S x).1 =
      (fun i => x (Sum.inl i)):= rfl
    have h₂ (x:I ⊕ J → S):(Equiv.sumArrowEquivProdArrow I J S x).2 =
      (fun j => x (Sum.inr j)):= rfl
    simp only [h₁,h₂]
    ring
  rw [hfun,swapAverage_sum_coordinates (fun q r => F q*G r) p]
  simp_rw [swapAverage_const_mul]
  have haux:
      (fun q => F q * swapAverage G (sumWordPairs I J S p).2) =
      fun q => swapAverage G (sumWordPairs I J S p).2 * F q:= by
    funext q
    ring
  rw [haux,swapAverage_const_mul]
  change _ = swapAverage F (sumWordPairs I J S p).1 * swapAverage G (sumWordPairs I J S p).2
  ring
lemma swapE_tensor_word {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w:I ⊕ J → S → ℝ)
    (f:(I → S) → ℂ) (g:(J → S) → ℂ):
    let H (x:I ⊕ J → S):= f (fun i => x (Sum.inl i)) * g (fun j => x (Sum.inr j))
    swapE w H H =
      swapE (fun i => w (Sum.inl i)) f f * swapE (fun j => w (Sum.inr j)) g g:= by
  dsimp only
  rw [swapE_eq_gram_sq,swapE_eq_gram_sq,swapE_eq_gram_sq,Finset.sum_mul_sum]
  let U:= pairWeight (fun i:I => w (Sum.inl i))
  let V:= pairWeight (fun j:J => w (Sum.inr j))
  let F (q:(I → S) × (I → S)):= f q.1*f q.2
  let G (q:(J → S) × (J → S)):= g q.1*g q.2
  change _ = ∑ p,∑ r,(U p * ‖swapAverage F p‖^2) * (V r * ‖swapAverage G r‖^2)
  rw [← Fintype.sum_prod_type
    (fun pr:(((I → S) × (I → S)) × ((J → S) × (J → S))) =>
      (U pr.1 * ‖swapAverage F pr.1‖ ^ 2) * (V pr.2 * ‖swapAverage G pr.2‖ ^ 2))]
  apply Fintype.sum_equiv (sumWordPairs I J S)
  intro p
  simp_rw [swapAverage_tensor_word]
  change pairWeight w p * ‖swapAverage F (sumWordPairs I J S p).1 *
    swapAverage G (sumWordPairs I J S p).2‖^2 = _
  rw [sumWordPairs_product_weight,norm_mul,mul_pow]
  dsimp only [U,V]
  ring
end Green17
end
section
namespace Green17
def splitProductTest {I J S:Type*}
    (a:(I → S) → ℂ) (b:(J → S) → ℂ) (x:(I ⊕ J) → S):ℂ:=
  a (fun i => x (Sum.inl i)) * b (fun j => x (Sum.inr j))
end Green17
end
section
namespace Green17
lemma wInner_take_component {A K:Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:K → A → ℂ) (c:K → ℂ)
    (h:∀i j,wInner u (v i) (v j) = if i = j then 1 else 0) (j:K):
    wInner u (fun x => ∑ i,c i * v i x) (v j) = c j:= by
  rw [wInner_sum_left]
  simp_rw [h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp
lemma norm_wInner_le_of_bounded_of_unit {A:Type*} [Fintype A]
    (w:A → ℝ) (f g:A → ℂ) (B:ℝ)
    (hw:∀a,0 ≤ w a) (h1:∑ a,w a = 1) (hB:0 ≤ B)
    (hf:∀a,‖f a‖ ≤ B) (hg:∑ a,w a * ‖g a‖^2 = 1):
    ‖wInner w f g‖ ≤ B:= by
  have hF:∑ a,w a * ‖f a‖^2 ≤ B^2:= by
    calc
      _ ≤ ∑ a,w a * B^2:= Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf a) 2) (hw a)
      _ = _:= by rw [← Finset.sum_mul,h1,one_mul]
  have H:= norm_square_weighted_gram_le Finset.univ w f g (fun a _ => hw a)
  rw [hg,mul_one] at H
  exact le_of_pow_le_pow_left₀ two_ne_zero hB (H.trans hF)
lemma schmidt_exact_row_component {A B K:Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (v:B → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) (j:K) (x:A):
    wInner v (F x) (b j) = (c j:ℂ) * a j x:= by
  have h:F x = fun y => ∑ i,((c i:ℂ)*a i x)*b i y:= by
    funext y
    simpa only [mul_assoc] using hF x y
  rw [h]
  exact wInner_take_component v b _ hb j
lemma schmidt_exact_column_component {A B K:Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) (j:K) (y:B):
    wInner u (fun x => F x y) (a j) = (c j:ℂ) * b j y:= by
  have h:(fun x => F x y) = fun x => ∑ i,((c i:ℂ)*b i y)*a i x:= by
    funext x
    rw [hF]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact wInner_take_component u a _ ha j
lemma schmidt_factor_sup_bound {A B K:Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:B → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ) (c:K → ℝ)
    (hu:∀x,0 ≤ u x) (hv:∀y,0 ≤ v y)
    (hu₁:∑ x,u x = 1) (hv₁:∑ y,v y = 1)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner v (b i) (b j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y))
    (j:K) (hc:0 < c j) (M:ℝ) (hM:0 ≤ M) (hBound:∀x y,‖F x y‖ ≤ M):
    (∀x,‖a j x‖ ≤ M/c j) ∧∀y,‖b j y‖ ≤ M/c j:= by
  have hnormA:(∑ x,u x * ‖a j x‖^2) = 1:= by
    have h:= ha j j
    simp only [ite_true,wInner_self] at h
    exact_mod_cast h
  have hnormB:(∑ y,v y * ‖b j y‖^2) = 1:= by
    have h:= hb j j
    simp only [ite_true,wInner_self] at h
    exact_mod_cast h
  constructor
  · intro x
    have H:= norm_wInner_le_of_bounded_of_unit v (F x) (b j) M hv hv₁ hM (fun y => hBound x y) hnormB
    rw [schmidt_exact_row_component v F a b c hb hF j x,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc.le] at H
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm (‖a j x‖)] using H
  · intro y
    have H:= norm_wInner_le_of_bounded_of_unit u (fun x => F x y) (a j)
      M hu hu₁ hM (fun x => hBound x y) hnormA
    rw [schmidt_exact_column_component u F a b c ha hF j y,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc.le] at H
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm (‖b j y‖)] using H
end Green17
end
section
namespace Green17
lemma small_off_diagonal_select {K:Type*} [Fintype K]
    (p A:K → ℝ) (q δ:ℝ) (hq:0 < q) (hδ:0 < δ) (hδ₁:δ ≤ 1)
    (hp:∀i,0 ≤ p i ∧ p i ≤ 1-δ) (hp₁:∑ i,p i ≤ 1)
    (hA:∀i,0 ≤ A i ∧ A i ≤ 1)
    (hdiag:(1-δ/3)*q ≤ ∑ i,p i^2 * A i):
∃i,δ*q/10 < p i ∧ (1+δ/2)*q ≤ A i:= by
  by_contra! hn
  let U:= δ*q/10 + (1-δ)*(1+δ/2)*q
  have hsmall:0 ≤ δ*q/10:= by positivity
  have hlarge:0 ≤ (1-δ)*(1+δ/2)*q:= by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁) (by linarith)) hq.le
  have hU:0 ≤ U:= add_nonneg hsmall hlarge
  have hloc (i:K):p i ^ 2 * A i ≤ U*p i:= by
    by_cases h:δ*q/10 < p i
    · have hA':A i ≤ (1+δ/2)*q:= (hn i h).le
      have hh:= mul_le_mul (hp i).2 hA' (hA i).1 (sub_nonneg.mpr hδ₁)
      have ht:p i*A i ≤ U:= by
        linarith [show U = δ*q/10 + (1-δ)*((1+δ/2)*q) by dsimp [U]; ring]
      calc
        _ = (p i*A i)*p i:= by ring
        _ ≤ _:= mul_le_mul_of_nonneg_right ht (hp i).1
    · have hp':p i ≤ δ*q/10:= le_of_not_gt h
      have hh:= mul_le_mul hp' (hA i).2 (hA i).1 hsmall
      have ht:p i*A i ≤ U:= by
        dsimp only [U]
        linarith
      calc
        _ = (p i*A i)*p i:= by ring
        _ ≤ _:= mul_le_mul_of_nonneg_right ht (hp i).1
  have hsum:(∑ i,p i^2*A i) ≤ U:= by
    calc
      _ ≤ ∑ i,U*p i:= Finset.sum_le_sum fun i _ => hloc i
      _ = U*(∑ i,p i):= by rw [Finset.mul_sum]
      _ ≤ _:= by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₁ hU
  have hex:(1-δ/3)*q - U = (δ/15+δ^2/2)*q:= by dsimp only [U]; ring
  have hpos:0 < (δ/15+δ^2/2)*q:= by positivity
  linarith
lemma low_residual_diagonal_bound {q δ d m:ℝ}
    (hm:m ≤ δ*q/4) (h:(1-δ/12)*q ≤ d+m):
    (1-δ/3)*q ≤ d:= by nlinarith
lemma low_residual_phase_bound {q δ d m:ℝ}
    (hm:δ*q/4 ≤ m) (h:(1-δ/12)*q ≤ d+m):
    (1+δ/6)*q ≤ d+2*m:= by nlinarith
lemma dominant_product_gain {q a b:ℝ}
    (hq:0 < q) (hq₁:q ≤ 981/1000) (_ha:0 ≤ a) (hb:0 ≤ b)
    (hprod:(99:ℝ)/100*q ≤ a*b):
    (1001:ℝ)/1000*q ≤ a ∨ (1001:ℝ)/1000*q ≤ b:= by
  by_contra! hn
  have H:= mul_le_mul hn.1.le hn.2.le hb (by positivity)
  have hqSq:= mul_le_mul_of_nonneg_left hq₁ hq.le
  have H':((1001:ℝ)/1000*q)*((1001:ℝ)/1000*q) < (99:ℝ)/100*q:= by
    nlinarith
  exact H'.not_ge (hprod.trans H)
end Green17
end
section
namespace Green17
lemma swapNorm_sub_lower {I S:Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w:I → S → ℝ) (f g:(I → S) → ℂ) (hw:∀i a,0 ≤ w i a):
    swapNorm w f - swapNorm w (f-g) ≤ swapNorm w g:= by
  have h:= swapNorm_add w g (f-g) hw
  have H:g+(f-g) = f:= by abel
  rw [H] at h
  linarith
lemma dominant_rank_component_swap_gain {I J S:Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (a:(I → S) → ℂ) (b:(J → S) → ℂ) (c:ℝ) (hw:∀i x,0 ≤ w i x)
    (hc:c^2 ≤ 1) (hq:0 < swapE w f f) (hq₁:swapE w f f ≤ 981/1000)
    (herr:wordEnergy w (f-(c:ℂ) • splitProductTest a b) ≤ (swapNorm w f/1000)^2):
    (1001:ℝ)/1000*swapE w f f ≤ swapE (fun i => w (Sum.inl i)) a a ∨
      (1001:ℝ)/1000*swapE w f f ≤ swapE (fun j => w (Sum.inr j)) b b:= by
  let F:= (c:ℂ) • splitProductTest a b
  let q:= swapE w f f
  let A:= swapE (fun i => w (Sum.inl i)) a a
  let B:= swapE (fun j => w (Sum.inr j)) b b
  let n:= swapNorm w f
  have hn:0 ≤ n:= swapNorm_nonneg _ _
  have hroot:swapNorm w (f-F) ≤ n/1000:= by
    refine (swapNorm_le_L2 w (f-F) hw).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨div_nonneg hn (by norm_num),herr⟩
  have hterm:(999:ℝ)/1000*n ≤ swapNorm w F:= by
    have h:= swapNorm_sub_lower w f F hw
    change n - swapNorm w (f-F) ≤ _ at h
    linarith
  have hterm4:= pow_le_pow_left₀ (mul_nonneg (by norm_num:0 ≤ (999:ℝ)/1000) hn) hterm 4
  rw [swapNorm_pow_four _ _ hw,mul_pow,swapNorm_pow_four _ _ hw] at hterm4
  have hF:swapE w F F = c^4*(A*B):= by
    have hfun:F = fun x => (c:ℂ) * splitProductTest a b x:= rfl
    rw [hfun,swapE_scale]
    congr 1
    exact swapE_tensor_word w a b
  rw [hF] at hterm4
  have hA:0 ≤ A:= swapE_nonneg _ _ _ (fun i x => hw (Sum.inl i) x)
  have hB:0 ≤ B:= swapE_nonneg _ _ _ (fun j x => hw (Sum.inr j) x)
  have hc₄:c^4 ≤ 1:= by
    have h:= pow_le_pow_left₀ (sq_nonneg c) hc 2
    simpa only [← pow_mul,one_pow] using h
  have hmain:(99:ℝ)/100*q ≤ A*B:= by
    calc
      _ ≤ ((999:ℝ)/1000)^4*q:= mul_le_mul_of_nonneg_right (by norm_num) hq.le
      _ ≤ c^4*(A*B):= hterm4
      _ ≤ _:= by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₄ (mul_nonneg hA hB)
  exact dominant_product_gain hq hq₁ hA hB hmain
end Green17
end
section
namespace Green17
lemma approx_swap_lower {I S:Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w:I → S → ℝ) (f F:(I → S) → ℂ) (δ:ℝ)
    (hw:∀i x,0 ≤ w i x) (_hδ:0 ≤ δ) (hδ₁:δ ≤ 1)
    (hsmall:swapNorm w (f-F) ≤ (δ/48)*swapNorm w f):
    (1-δ/12)*swapE w f f ≤ swapE w F F:= by
  let t:= δ/48
  let n:= swapNorm w f
  have ht:0 ≤ 1-t:= by dsimp [t]; linarith
  have h:= swapNorm_sub_lower w f F hw
  have hN:(1-t)*n ≤ swapNorm w F:= by
    change n - swapNorm w (f-F) ≤ _ at h
    change swapNorm w (f-F) ≤ t*n at hsmall
    nlinarith
  have hh:= pow_le_pow_left₀ (mul_nonneg ht (swapNorm_nonneg w f)) hN 4
  change ((1-t)*swapNorm w f)^4 ≤ _ at hh
  rw [mul_pow,swapNorm_pow_four _ _ hw,swapNorm_pow_four _ _ hw] at hh
  have h4:1-δ/12 ≤ (1-t)^4:= by
    have hpos:0 ≤ t^2*((t-2)^2+2):= mul_nonneg (sq_nonneg t) (by positivity)
    have hid:(1-t)^4-(1-4*t) = t^2*((t-2)^2+2):= by ring
    have ht':4*t = δ/12:= by dsimp [t]; ring
    nlinarith
  exact (mul_le_mul_of_nonneg_right h4 (swapE_nonneg w f f hw)).trans hh
def spectralDiagonal {K:Type*} [Fintype K]
    (p:K → ℝ) (A:K → K → ℝ):ℝ:=
  ∑ i,p i^2*A i i
def spectralOffDiagonal {K:Type*} [Fintype K] [DecidableEq K]
    (p:K → ℝ) (A:K → K → ℝ):ℝ:=
  ∑ i,∑ j,if i = j then 0 else p i*p j*A i j
lemma spectral_sum_split {K:Type*} [Fintype K] [DecidableEq K]
    (p:K → ℝ) (A:K → K → ℝ):
    (∑ i,∑ j,p i*p j*A i j) = spectralDiagonal p A+spectralOffDiagonal p A:= by
  unfold spectralDiagonal spectralOffDiagonal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j,((if i = j then p i^2*A i i else 0) +
          (if i = j then 0 else p i*p j*A i j)):= by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:i = j
      · subst j
        simp [pow_two]
      · simp [h]
    _ = _:= by
      rw [Finset.sum_add_distrib]
      simp
lemma low_residual_spectral_alternatives {K:Type*} [Fintype K] [DecidableEq K]
    (p:K → ℝ) (A:K → K → ℝ) (q δ:ℝ)
    (hq:0 < q) (hδ:0 < δ) (hδ₁:δ ≤ 1)
    (hp:∀i,0 ≤ p i ∧ p i ≤ 1-δ) (hp₁:∑ i,p i ≤ 1)
    (hA:∀i,0 ≤ A i i ∧ A i i ≤ 1)
    (ht:(1-δ/12)*q ≤ ∑ i,∑ j,p i*p j*A i j):
    (∃i,δ*q/10 < p i ∧ (1+δ/2)*q ≤ A i i) ∨
      (1+δ/6)*q ≤ spectralDiagonal p A+2*spectralOffDiagonal p A:= by
  rw [spectral_sum_split] at ht
  by_cases h:spectralOffDiagonal p A ≤ δ*q/4
  · left
    exact small_off_diagonal_select p (fun i => A i i) q δ hq hδ hδ₁ hp hp₁ hA
      (low_residual_diagonal_bound h ht)
  · right
    exact low_residual_phase_bound (le_of_lt (lt_of_not_ge h)) ht
lemma low_residual_word_spectrum {I J S K:Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w:I ⊕ J → S → ℝ) (f F:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ) (δ:ℝ)
    (hw:∀i x,0 ≤ w i x)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb:∀j,wordEnergy (fun i => w (Sum.inr i)) (b j) = 1)
    (hF:∀x,F x = ∑ k,(c k:ℂ) * a k (fun i => x (Sum.inl i)) * b k (fun j => x (Sum.inr j)))
    (hd:0 < δ) (hd₁:δ ≤ 1) (hq:0 < swapE w f f)
    (hc:∀j,c j^2 ≤ 1-δ) (hc₁:∑ j,c j^2 ≤ 1)
    (hsmall:swapNorm w (f-F) ≤ (δ/48)*swapNorm w f):
    let p (i:K):= c i^2
    let E (i j:K):= swapE (fun t => w (Sum.inr t)) (b i) (b j)
    let q:= swapE w f f
    (∃i,δ*q/10 < p i ∧ (1+δ/2)*q ≤ E i i) ∨
      (1+δ/6)*q ≤ spectralDiagonal p E+2*spectralOffDiagonal p E:= by
  dsimp only
  let w' (j:J):= w (Sum.inr j)
  have h0 (j x):0 ≤ w' j x:= hw (Sum.inr j) x
  have hl (j:K):0 ≤ swapE w' (b j) (b j) ∧ swapE w' (b j) (b j) ≤ 1:= by
    refine ⟨swapE_nonneg _ _ _ h0,?_⟩
    have H:= swapE_le_norm_products w' (b j) (b j) h0
    change swapE w' (b j) (b j) ≤ wordEnergy w' (b j)*wordEnergy w' (b j) at H
    have hnorm:wordEnergy w' (b j) = 1:= hb j
    simpa only [hnorm,mul_one] using H
  apply low_residual_spectral_alternatives (fun i => c i^2)
    (fun i j => swapE w' (b i) (b j)) (swapE w f f) δ hq hd hd₁
    (fun j => ⟨sq_nonneg _,hc j⟩) hc₁ hl
  exact (approx_swap_lower w f F δ hw hd.le hd₁ hsmall).trans
    (swapE_le_one_sided_schmidt w F a b c hw ha hF)
end Green17
end
section
namespace Green17
lemma wInner_sum_right {A K:Type*} [Fintype A] [Fintype K]
    (w:A → ℝ) (f:A → ℂ) (g:K → A → ℂ) (c:K → ℂ):
    wInner w f (fun x => ∑ k,c k * g k x) =
      ∑ k,star (c k) * wInner w f (g k):= by
  unfold wInner
  simp only [star_sum,star_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring
end Green17
end
section
namespace Green17
lemma weighted_linear_combination_bound {A K:Type*} [Fintype K]
    (a:K → A → ℂ) (c:K → ℂ) (M:ℝ) (hM:∀k x,‖c k‖*‖a k x‖ ≤ M)
    (x:A):
    ‖∑ i,c i*a i x‖ ≤ (Fintype.card K:ℝ)*M:= by
  calc
    _ ≤ ∑ i,‖c i*a i x‖:= norm_sum_le _ _
    _ ≤ ∑ _:K,M:= Finset.sum_le_sum fun i _ => by
      simpa only [norm_mul] using hM i x
    _ = _:= by simp [nsmul_eq_mul]
lemma retained_phase_right_bounds {A K:Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (w:A → ℝ) (b:K → A → ℂ) (c:K → ℝ) (β:K → ℂ) (M:ℝ)
    (hb:∀i j,wInner w (b i) (b j) = if i=j then 1 else 0)
    (hc:∀i,0 < c i) (hβ:∀i,‖β i‖ = 1) (hc₁:∑ i,c i^2 ≤ 1)
    (hM:∀i x,‖b i x‖ ≤ M/c i):
    let H (x:A):= ∑ i,((c i:ℂ)*β i)*b i x
    (∑ x,w x * ‖H x‖^2) ≤ 1 ∧∀x,‖H x‖ ≤ (Fintype.card K:ℝ)*M:= by
  dsimp only
  constructor
  · rw [weighted_orthonormal_sum_norm_sq _ _ _ hb]
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hβ,mul_one,sq_abs] using hc₁
  · intro x
    apply weighted_linear_combination_bound _ _ M _ x
    intro i y
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc i).le,hβ,mul_one]
    exact (mul_le_mul_of_nonneg_left (hM i y) (hc i).le).trans_eq
      (mul_div_cancel₀ M (hc i).ne')
lemma retained_phase_left_bounds {A K:Type*} [Fintype A] [Fintype K] [DecidableEq K]
    [Nonempty K] (w:A → ℝ) (a:K → A → ℂ) (β:K → ℂ) (L:ℝ)
    (ha:∀i j,wInner w (a i) (a j) = if i=j then 1 else 0)
    (hβ:∀i,‖β i‖ = 1) (_hL:0 ≤ L) (hBound:∀i x,‖a i x‖ ≤ L):
    let n:= (Fintype.card K:ℝ)
    let G (x:A):= ∑ i,(((√n)⁻¹:ℝ):ℂ)*star (β i)*a i x
    (∑ x,w x*‖G x‖^2) = 1 ∧∀x,‖G x‖ ≤ (Fintype.card K:ℝ)*L:= by
  dsimp only
  let n:= (Fintype.card K:ℝ)
  let d (i:K):= (((√n)⁻¹:ℝ):ℂ)*star (β i)
  have hn:0 < n:= by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos:0 < Fintype.card K)
  have hn₁:1 ≤ n:= by
    dsimp only [n]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos:0 < Fintype.card K))
  have hs:0 < √n:= Real.sqrt_pos.mpr hn
  have hd (i:K):‖d i‖ = (√n)⁻¹:= by
    simp only [d,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),norm_star,hβ,mul_one]
  constructor
  · change (∑ x,w x * ‖∑ i,d i*a i x‖^2) = _
    rw [weighted_orthonormal_sum_norm_sq _ _ _ ha]
    simp only [hd,inv_pow,Real.sq_sqrt hn.le,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,mul_inv_cancel₀ hn.ne']
  · intro x
    change ‖∑ i,d i*a i x‖ ≤ _
    apply weighted_linear_combination_bound _ _ L _ x
    intro i y
    rw [hd]
    have H:1 ≤ √n:= by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
    exact (mul_le_mul (inv_le_one_of_one_le₀ H) (hBound i y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
end Green17
end
section
namespace Green17
lemma wordSwapFour_scaled_pair_real {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f g:(I → S) → ℂ) (c d:ℝ):
    wordSwapFour w (fun x => (c:ℂ)*f x) (fun x => (d:ℂ)*g x)
      (fun x => (c:ℂ)*f x) (fun x => (d:ℂ)*g x) =
        ((c^2*d^2*swapE w f g:ℝ):ℂ):= by
  rw [wordSwapFour_scale_phase,wordSwapFour_repeated]
  have hc:star (c:ℂ) = (c:ℂ):= Complex.conj_ofReal _
  have hd:star (d:ℂ) = (d:ℂ):= Complex.conj_ofReal _
  simp only [star_mul,hc,hd,Complex.ofReal_mul,Complex.ofReal_pow]
  ring
lemma phase_mix_mean_real {I S K:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype K] [DecidableEq K] (w:I → S → ℝ) (b:K → (I → S) → ℂ) (c:K → ℝ):
    let h (i:K) (x:I → S):= (c i:ℂ)*b i x
    let p (i:K):= c i^2
    let A (i j:K):= swapE w (b i) (b j)
    (∑ ω:K → Fin 4,swapE w (phaseMix h ω) (phaseMix h ω)) /
      (4:ℝ)^Fintype.card K = spectralDiagonal p A+2*spectralOffDiagonal p A:= by
  dsimp only
  let h (i:K) (x:I → S):= (c i:ℂ)*b i x
  let p (i:K):= c i^2
  let A (i j:K):= swapE w (b i) (b j)
  have H:= swapE_phaseMix_ordered w h
  have hscale (i j:K):wordSwapFour w (h i) (h j) (h i) (h j) =
      ((p i*p j*A i j:ℝ):ℂ):= wordSwapFour_scaled_pair_real w _ _ _ _
  have hdiag (i:K):wordSwapFour w (h i) (h i) (h i) (h i) =
      ((p i^2*A i i:ℝ):ℂ):= by
    rw [hscale,pow_two]
  have hoff (i j:K):
      (if i = j then (0:ℂ) else wordSwapFour w (h i) (h j) (h i) (h j)) =
      ((if i = j then 0 else p i*p j*A i j:ℝ):ℂ):= by
    by_cases h':i = j <;> simp [h',hscale]
  apply Complex.ofReal_injective
  unfold fourthPhaseExpect at H
  simp_rw [hdiag,hoff] at H
  simpa only [h,p,A,spectralDiagonal,spectralOffDiagonal,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_add,Complex.ofReal_mul] using H
lemma phase_mix_exists_of_score {I S K:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype K] [DecidableEq K] (w:I → S → ℝ) (b:K → (I → S) → ℂ) (c:K → ℝ)
    (M:ℝ) (hM:M ≤ spectralDiagonal (fun i => c i^2) (fun i j => swapE w (b i) (b j)) +
      2*spectralOffDiagonal (fun i => c i^2) (fun i j => swapE w (b i) (b j))):
∃ω:K → Fin 4,M ≤ swapE w
      (phaseMix (fun i x => (c i:ℂ)*b i x) ω) (phaseMix (fun i x => (c i:ℂ)*b i x) ω):= by
  let D (ω:K → Fin 4):= swapE w
    (phaseMix (fun i x => (c i:ℂ)*b i x) ω) (phaseMix (fun i x => (c i:ℂ)*b i x) ω)
  obtain ⟨ω,_,hω⟩:= Finset.exists_max_image (Finset.univ:Finset (K → Fin 4)) D Finset.univ_nonempty
  refine ⟨ω,?_⟩
  have H:= phase_mix_mean_real w b c
  change (∑ ω,D ω)/(4:ℝ)^Fintype.card K = _ at H
  rw [← H] at hM
  refine hM.trans ?_
  apply (div_le_iff₀ (by positivity:0 < (4:ℝ)^Fintype.card K)).2
  calc
    _ ≤ ∑ _:K → Fin 4,D ω:= Finset.sum_le_sum fun a _ => hω a (Finset.mem_univ a)
    _ = _:= by
      change (∑ _:K → Fin 4,D ω) = D ω*(4:ℝ)^Fintype.card K
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat]
      ring
end Green17
end
section
namespace Green17
lemma phaseSchmidt_column {A B K:Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (F:A → B → ℂ) (a:K → A → ℂ) (b:K → B → ℂ)
    (c:K → ℝ) (T:Finset K) (β:↥T → ℂ)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) (z:B):
    wInner u (fun x => F x z)
      (fun x => ∑ i:↥T,(((√(Fintype.card (↥T):ℝ))⁻¹:ℝ):ℂ) * star (β i) * a i.val x) =
    (((√(Fintype.card (↥T):ℝ))⁻¹:ℝ):ℂ) *
      (∑ i:↥T,((c i.val:ℂ)*β i)*b i.val z):= by
  rw [wInner_sum_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [schmidt_exact_column_component u F a b c ha hF i.val z]
  have hstar (r:ℝ):star (r:ℂ) = (r:ℂ):= Complex.conj_ofReal r
  simp only [star_mul,star_star,hstar]
  ring
lemma normalize_phaseSchmidt_column {A J S K:Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:J → S → ℝ) (F:A → (J → S) → ℂ)
    (a:K → A → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ)
    (T:Finset K) [Nonempty (↥T)] (β:↥T → ℂ) (ρ M Q:ℝ)
    (hv:∀i x,0 ≤ v i x) (hρ:0 < ρ) (hM:0 ≤ M)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner (fun x:J → S => ∏ k,v k (x k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hc:∀i,0 < c i) (hβ:∀i,‖β i‖ = 1)
    (hc₁:∑ i:↥T,c i.val^2 ≤ 1)
    (hBound:∀(i:↥T) x,‖b i.val x‖ ≤ M/c i.val)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y))
    (hQ:ρ^4 ≤ Q)
    (hgain:let H (x:J → S):= ∑ i:↥T,((c i.val:ℂ)*β i)*b i.val x
      Q ≤ swapE v H H):
∃(G:A → ℂ) (H:(J → S) → ℂ) (d:ℝ),
      (∑ x,u x * ‖G x‖^2) = 1 ∧ wordEnergy v H = 1 ∧
      Q ≤ swapE v H H ∧
      (∀x,‖H x‖ ≤ (Fintype.card (↥T):ℝ)*M/ρ) ∧
      ρ/√(Fintype.card (↥T):ℝ) ≤ d ∧
∀y,wInner u (fun x => F x y) G = (d:ℂ)*H y:= by
  classical
  let n:ℝ:= Fintype.card (↥T)
  let G (x:A):= ∑ i:↥T,(((√n)⁻¹:ℝ):ℂ)*star (β i)*a i.val x
  let H (x:J → S):= ∑ i:↥T,((c i.val:ℂ)*β i)*b i.val x
  have ha' (i j:↥T):wInner u (a i.val) (a j.val) = if i=j then 1 else 0:= by
    by_cases he:i.val = j.val
    · have h:i = j:= Subtype.ext he
      simpa [he,h] using ha i.val j.val
    · have h:i ≠ j:= fun h => he (congrArg Subtype.val h)
      simpa [he,h] using ha i.val j.val
  have hb' (i j:↥T):wInner (fun x:J → S => ∏ k,v k (x k)) (b i.val) (b j.val) =
      if i=j then 1 else 0:= by
    by_cases he:i.val = j.val
    · have h:i = j:= Subtype.ext he
      simpa [he,h] using hb i.val j.val
    · have h:i ≠ j:= fun h => he (congrArg Subtype.val h)
      simpa [he,h] using hb i.val j.val
  let E:ℝ:= wordEnergy v H
  let s:= √E
  have hh:= retained_phase_right_bounds (fun x:J → S => ∏ k,v k (x k))
    (fun i:↥T => b i.val) (fun i => c i.val) β M hb' (fun i => hc i.val) hβ hc₁ hBound
  have hE₁:E ≤ 1:= hh.1
  have hn:0 < n:= by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos:0 < Fintype.card (↥T))
  have hE₀:0 ≤ E:= wordEnergy_nonneg v H hv
  have hs₂:s^2 = E:= Real.sq_sqrt hE₀
  have hs₀:0 ≤ s:= Real.sqrt_nonneg _
  have hES:swapE v H H ≤ E^2:= by
    simpa only [E,wordEnergy,pow_two] using swapE_le_norm_products v H H hv
  have hsρ:ρ ≤ s:= by
    apply le_of_pow_le_pow_left₀ (by decide:4 ≠ 0) hs₀
    calc
      ρ^4 ≤ swapE v H H:= hQ.trans hgain
      _ ≤ E^2:= hES
      _ = s^4:= by rw [← hs₂]; ring
  have hs:0 < s:= hρ.trans_le hsρ
  have hs₁:s ≤ 1:= by nlinarith
  let H' (x:J → S):= ((s⁻¹:ℝ):ℂ)*H x
  have hG:(∑ x,u x * ‖G x‖^2) = 1:= by
    let Amax:= ∑ x:A,∑ i:↥T,‖a i.val x‖
    have hmax:∀i:↥T,∀x,‖a i.val x‖ ≤ Amax:= by
      intro i x
      exact (Finset.single_le_sum (fun j _ => norm_nonneg (a j.val x)) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun j _ => norm_nonneg (a j.val y))
          (Finset.mem_univ x))
    exact (retained_phase_left_bounds u (fun i:↥T => a i.val) β Amax ha' hβ
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hmax).1
  refine ⟨G,H',s/√n,hG,?_,?_,?_,?_,?_⟩
  · change wordEnergy v (fun x => ((s⁻¹:ℝ):ℂ)*H x) = 1
    rw [wordEnergy_scale]
    change s⁻¹ ^ 2 * E = 1
    rw [← hs₂,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · change Q ≤ swapE v (fun x => ((s⁻¹:ℝ):ℂ)*H x) (fun x => ((s⁻¹:ℝ):ℂ)*H x)
    rw [swapE_scale]
    have hInv:1 ≤ s⁻¹ ^ 4:= by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 1) (one_le_inv₀ hs |>.2 hs₁) 4
    exact hgain.trans (le_mul_of_one_le_left (swapE_nonneg v _ _ hv) hInv)
  · intro x
    change ‖((s⁻¹:ℝ):ℂ)*H x‖ ≤ n*M/ρ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    calc
      _ ≤ s⁻¹*(n*M):= mul_le_mul_of_nonneg_left (hh.2 x) (inv_nonneg.mpr hs.le)
      _ = (n*M)/s:= by ring
      _ ≤ (n*M)/ρ:= div_le_div_of_nonneg_left (mul_nonneg hn.le hM) hρ hsρ
  · exact div_le_div_of_nonneg_right hsρ (Real.sqrt_nonneg _)
  · intro y
    rw [phaseSchmidt_column u F a b c T β ha hF y]
    change (((√n)⁻¹:ℝ):ℂ) * H y = _
    unfold H'
    push_cast
    field_simp [hs.ne',ne_of_gt (Real.sqrt_pos.mpr hn)]
end Green17
end
section
namespace Green17
lemma norm_fourthPhase (a:Fin 4):‖fourthPhase a‖ = 1:= by
  fin_cases a <;> simp [fourthPhase]
lemma normalized_schmidt_diagonal_probe {A J S K:Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S] [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:J → S → ℝ) (F:A → (J → S) → ℂ)
    (a:K → A → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner u (a i) (a j) = if i=j then 1 else 0)
    (hb:∀i j,wInner (fun x:J → S => ∏ k,v k (x k)) (b i) (b j) =
      if i=j then 1 else 0)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y)) (i:K):
    (∑ x,u x * ‖a i x‖^2) = 1 ∧ wordEnergy v (b i) = 1 ∧
∀y,wInner u (fun x => F x y) (a i) = (c i:ℂ)* b i y:= by
  have hA:= ha i i
  have hB:= hb i i
  simp only [ite_true,wInner_self] at hA hB
  refine ⟨?_,?_,schmidt_exact_column_component u F a b c ha hF i⟩
  · exact_mod_cast hA
  · unfold wordEnergy
    exact_mod_cast hB
lemma normalized_schmidt_spectral_mix_probe {A J S K:Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    [Fintype K] [DecidableEq K]
    (u:A → ℝ) (v:J → S → ℝ) (F:A → (J → S) → ℂ)
    (a:K → A → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ)
    (T:Finset K) (ρ M Q:ℝ)
    (hv:∀i x,0 ≤ v i x) (hρ:0 < ρ) (hM:0 ≤ M)
    (ha:∀i j,wInner u (a i) (a j) = if i = j then 1 else 0)
    (hb:∀i j,wInner (fun x:J → S => ∏ k,v k (x k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hc:∀i,0 < c i) (hc₁:∑ i:↥T,c i.val^2 ≤ 1)
    (hBound:∀(i:↥T) x,‖b i.val x‖ ≤ M/c i.val)
    (hF:∀x y,F x y = ∑ i,(c i:ℂ) * (a i x * b i y))
    (hQ:ρ^4 ≤ Q)
    (hmix:let p (i:↥T):= c i.val^2
      let E (i j:↥T):= swapE v (b i.val) (b j.val)
      Q ≤ spectralDiagonal p E+2*spectralOffDiagonal p E):
∃(G:A → ℂ) (H:(J → S) → ℂ) (d:ℝ),
      (∑ x,u x * ‖G x‖^2) = 1 ∧ wordEnergy v H = 1 ∧
      Q ≤ swapE v H H ∧
      (∀x,‖H x‖ ≤ (Fintype.card (↥T):ℝ)*M/ρ) ∧
      ρ/√(Fintype.card (↥T):ℝ) ≤ d ∧
∀y,wInner u (fun x => F x y) G = (d:ℂ)*H y:= by
  classical
  have hQpos:0 < Q:= (pow_pos hρ 4).trans_le hQ
  let:Nonempty (↥T):= by
    by_contra! h
    let:IsEmpty (↥T):= h
    unfold spectralDiagonal spectralOffDiagonal at hmix
    simp at hmix
    exact (not_le_of_gt hQpos) hmix
  obtain ⟨ω,hω⟩:= phase_mix_exists_of_score v (fun i:↥T => b i.val)
    (fun i => c i.val) Q hmix
  apply normalize_phaseSchmidt_column u v F a b c T (fourthPhase ∘ ω) ρ M Q
    hv hρ hM ha hb hc (fun i => norm_fourthPhase (ω i)) hc₁ hBound hF hQ
  have he:phaseMix (fun (i:↥T) x => (c i.val:ℂ)*b i.val x) ω =
      fun x => ∑ i:↥T,((c i.val:ℂ)*fourthPhase (ω i))*b i.val x:= by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hω
  exact hω
end Green17
end
section
namespace Green17
lemma low_residual_right_probe {I J S K:Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w:I ⊕ J → S → ℝ) (f F:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ)
    (T:Finset K) (δ ρ M:ℝ)
    (hw:∀i x,0 ≤ w i x) (hδ:0 < δ) (hδ₁:δ ≤ 1) (hρ:0 < ρ)
    (hM:0 ≤ M)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb:∀i j,wInner (fun y:J → S => ∏ k,w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hfull:∀x y,f (Sum.elim x y) = ∑ i,(c i:ℂ) * (a i x*b i y))
    (hF:∀x,F x = ∑ i:↥T,(c i.val:ℂ) *
      a i.val (fun j => x (Sum.inl j))*b i.val (fun j => x (Sum.inr j)))
    (hc:∀i,0 < c i) (hcs:∀i:↥T,c i.val^2 ≤ 1-δ)
    (hct:∑ i:↥T,c i.val^2 ≤ 1)
    (hBound:∀(i:↥T) x,‖b i.val x‖ ≤ M/c i.val)
    (hQ:ρ^4 ≤ swapE w f f)
    (hsmall:swapNorm w (f-F) ≤ (δ/48)*swapNorm w f):
    let v (j:J):= w (Sum.inr j)
    let u (x:I → S):= ∏ i,w (Sum.inl i) (x i)
    let l:= √(δ*ρ^4/10)
    let n:= (Fintype.card (↥T):ℝ)
∃(G:(I → S) → ℂ) (H:(J → S) → ℂ) (d:ℝ),
      (∑ x,u x*‖G x‖^2) = 1 ∧ wordEnergy v H = 1 ∧
      (1+δ/6)*swapE w f f ≤ swapE v H H ∧
      (∀x,‖H x‖ ≤ M/l + n*M/ρ) ∧
      min l (ρ/√n) ≤ d ∧ 0 < d ∧
∀y,wInner u (fun x => f (Sum.elim x y)) G = (d:ℂ)*H y:= by
  classical
  let v (j:J):= w (Sum.inr j)
  let u (x:I → S):= ∏ i,w (Sum.inl i) (x i)
  let Z (x:I → S) (y:J → S):= f (Sum.elim x y)
  let l:= √(δ*ρ^4/10)
  let n:= (Fintype.card (↥T):ℝ)
  let Q:= swapE w f f
  have hn:0 ≤ n:= Nat.cast_nonneg _
  have hl:0 < l:= Real.sqrt_pos.mpr (by positivity)
  have hv (j x):0 ≤ v j x:= hw (Sum.inr j) x
  have hq:0 < Q:= (pow_pos hρ _).trans_le hQ
  have haT (i j:↥T):wInner u (a i.val) (a j.val) =
      if i = j then 1 else 0:= by
    by_cases he:i = j
    · subst j; simpa using ha i.val i.val
    · have hv:i.val ≠ j.val:= fun h => he (Subtype.ext h)
      simpa [he,hv] using ha i.val j.val
  have hbT (i:↥T):wordEnergy v (b i.val) = 1:=
    (normalized_schmidt_diagonal_probe u v Z a b c ha hb hfull i.val).2.1
  have H:= low_residual_word_spectrum w f F (fun i:↥T => a i.val) (fun i => b i.val)
    (fun i => c i.val) δ hw haT hbT hF hδ hδ₁ hq hcs hct hsmall
  have hInc:ρ^4 ≤ (1+δ/6)*Q:=
    hQ.trans (le_mul_of_one_le_left hq.le (by linarith))
  rcases H with ⟨i,hi,hgain⟩ | hm
  · obtain ⟨hunitA,hunitB,hcol⟩:= normalized_schmidt_diagonal_probe u v Z a b c ha hb hfull i.val
    have hd:l ≤ c i.val:= by
      rw [Real.sqrt_le_iff]
      refine ⟨(hc i.val).le,?_⟩
      exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hδ.le) (by norm_num)).trans hi.le)
    refine ⟨a i.val,b i.val,c i.val,hunitA,hunitB,?_,?_,(min_le_left _ _).trans hd,hc _,hcol⟩
    · exact (mul_le_mul_of_nonneg_right (by linarith:1+δ/6 ≤ 1+δ/2) hq.le).trans hgain
    · intro x
      exact (hBound i x).trans ((div_le_div_of_nonneg_left hM hl hd).trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg hn hM) hρ.le)))
  · obtain ⟨g,h,d,hunitG,hunitH,hgain,hBound',hd,hcol⟩:=
      normalized_schmidt_spectral_mix_probe u v Z a b c T ρ M ((1+δ/6)*Q)
        hv hρ hM ha hb hc hct hBound hfull hInc hm
    have hT:0 < n:= by
      by_contra! h
      have h0:n = 0:= le_antisymm h hn
      change (Fintype.card (↥T):ℝ) = 0 at h0
      have he:Fintype.card (↥T) = 0:= by exact_mod_cast h0
      let:IsEmpty (↥T):= Fintype.card_eq_zero_iff.mp he
      unfold spectralDiagonal spectralOffDiagonal at hm
      simp at hm
      exact (not_le_of_gt (hInc.trans_lt' (pow_pos hρ 4))) hm
    exact ⟨g,h,d,hunitG,hunitH,hgain,fun x => (hBound' x).trans
      (le_add_of_nonneg_left (div_nonneg hM hl.le)),(min_le_right _ _).trans hd,
      (div_pos hρ (Real.sqrt_pos.mpr hT)).trans_le hd,hcol⟩
end Green17
end
section
namespace Green17
lemma dominant_schmidt_probe {I J S K:Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ)
    (hw:∀i x,0 ≤ w i x)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb:∀i j,wInner (fun y:J → S => ∏ k,w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hf:∀x y,f (Sum.elim x y) = ∑ i,(c i:ℂ) * (a i x*b i y))
    (hcs:∑ i,c i^2 ≤ 1) (j:K) (hc:0 < c j)
    (ρ:ℝ) (hρ:0 < ρ) (hq:ρ^4 ≤ swapE w f f)
    (hq₁:swapE w f f ≤ 981/1000) (hdom:1-(ρ/1000)^2 ≤ c j^2):
    let u (i:I):= w (Sum.inl i)
    let v (i:J):= w (Sum.inr i)
    wordEnergy u (a j) = 1 ∧ wordEnergy v (b j) = 1 ∧
    (((1001:ℝ)/1000*swapE w f f ≤ swapE u (a j) (a j) ∧
∀x,wInner (fun y:J → S => ∏ i,v i (y i))
           (fun y => f (Sum.elim x y)) (b j) = (c j:ℂ)*a j x) ∨
      ((1001:ℝ)/1000*swapE w f f ≤ swapE v (b j) (b j) ∧
∀y,wInner (fun x:I → S => ∏ i,u i (x i))
           (fun x => f (Sum.elim x y)) (a j) = (c j:ℂ)*b j y)):= by
  dsimp only
  let u (x:I → S):= ∏ i,w (Sum.inl i) (x i)
  let v (y:J → S):= ∏ i,w (Sum.inr i) (y i)
  let F (x:I → S) (y:J → S):= f (Sum.elim x y)
  have herr:= rect_schmidt_peel_energy u v F a b c ha hb hf j
  have hL:wordEnergy w (f-(c j:ℂ) • splitProductTest (a j) (b j)) =
      (∑ i,c i^2)-c j^2:= by
    rw [wordEnergy_split]
    simpa only [u,v,F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,splitProductTest,
      Sum.elim_inl,Sum.elim_inr] using herr
  have hρ':ρ ≤ swapNorm w f:= by
    apply le_of_pow_le_pow_left₀ (by decide:4 ≠ 0) (swapNorm_nonneg w f)
    rwa [swapNorm_pow_four _ _ hw]
  have hD:wordEnergy w (f-(c j:ℂ) • splitProductTest (a j) (b j)) ≤
      (swapNorm w f/1000)^2:= by
    rw [hL]
    refine (show (∑ i,c i^2)-c j^2 ≤ (ρ/1000)^2 by linarith).trans ?_
    exact pow_le_pow_left₀ (div_nonneg hρ.le (by norm_num))
      (div_le_div_of_nonneg_right hρ' (by norm_num)) 2
  have hcs':c j^2 ≤ 1:=
    (Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (Finset.mem_univ j)).trans hcs
  have hq':0 < swapE w f f:= (pow_pos hρ 4).trans_le hq
  have ⟨hA,hB,hcol⟩:= normalized_schmidt_diagonal_probe u (fun i => w (Sum.inr i)) F
    a b c ha hb hf j
  refine ⟨hA,hB,?_⟩
  rcases dominant_rank_component_swap_gain w f (a j) (b j) (c j) hw hcs' hq' hq₁ hD with h | h
  · exact Or.inl ⟨h,schmidt_exact_row_component v F a b c hb hf j⟩
  · exact Or.inr ⟨h,hcol⟩
end Green17
end
section
namespace Green17
def HasBoostedFactor {A J S:Type*} [Fintype A] [Fintype J]
    [DecidableEq J] [Fintype S] (u:A → ℝ) (v:J → S → ℝ)
    (F:A → (J → S) → ℂ) (Q M d₀:ℝ):Prop:=
∃(G:A → ℂ) (H:(J → S) → ℂ) (d:ℝ),
    (∑ x,u x*‖G x‖^2) = 1 ∧ wordEnergy v H = 1 ∧
    Q ≤ swapE v H H ∧ (∀x,‖H x‖ ≤ M) ∧
    d₀ ≤ d ∧ 0 < d ∧
∀y,wInner u (fun x => F x y) G = (d:ℂ)*H y
lemma low_residual_schmidt_boost {I J S K:Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w:I ⊕ J → S → ℝ) (f F:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ)
    (T:Finset K) (ρ M:ℝ)
    (hw:∀i x,0 ≤ w i x) (hw₁:∀i,∑ x,w i x = 1)
    (hρ:0 < ρ) (hρ₁:ρ ≤ 1) (hM:0 ≤ M) (hMf:∀x,‖f x‖ ≤ M)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb:∀i j,wInner (fun y:J → S => ∏ k,w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hfull:∀x y,f (Sum.elim x y) = ∑ i,(c i:ℂ) * (a i x*b i y))
    (hF:∀x,F x = ∑ i:↥T,(c i.val:ℂ) *
      a i.val (fun j => x (Sum.inl j))*b i.val (fun j => x (Sum.inr j)))
    (hc:∀i,0 < c i) (hct:∑ i,c i^2 ≤ 1)
    (hQ:ρ^4 ≤ swapE w f f) (hQ₁:swapE w f f ≤ 981/1000)
    (hsmall:swapNorm w (f-F) ≤ ((ρ/1000)^2/48)*swapNorm w f):
    let u (i:I):= w (Sum.inl i)
    let v (i:J):= w (Sum.inr i)
    let δ:= (ρ/1000)^2
    let l:= √(δ*ρ^4/10)
    let n:= (Fintype.card (↥T):ℝ)
    let m:= 2*M + (M/l + n*M/ρ)
    let d₀:= min (1/2) (min l (ρ/√n))
    let Q:= (1+δ/6)*swapE w f f
    HasBoostedFactor (fun y:J → S => ∏ j,v j (y j)) u
      (fun y x => f (Sum.elim x y)) Q m d₀ ∨
    HasBoostedFactor (fun x:I → S => ∏ i,u i (x i)) v
      (fun x y => f (Sum.elim x y)) Q m d₀:= by
  classical
  let u (i:I):= w (Sum.inl i)
  let v (i:J):= w (Sum.inr i)
  let δ:= (ρ/1000)^2
  let l:= √(δ*ρ^4/10)
  let n:= (Fintype.card (↥T):ℝ)
  let m:= 2*M+(M/l+n*M/ρ)
  let Q:= swapE w f f
  let aW (x:I → S):= ∏ i,u i (x i)
  let bW (y:J → S):= ∏ j,v j (y j)
  let G (x:I → S) (y:J → S):= f (Sum.elim x y)
  have hδ:0 < δ:= by positivity
  have hδ₁:δ ≤ (1:ℝ)/1000000:= by
    dsimp [δ]
    exact (pow_le_pow_left₀ (by positivity:0 ≤ ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num:(0:ℝ) ≤ 1000)) 2).trans (by norm_num)
  have hfacts (i:K):(∀x,‖a i x‖ ≤ M/c i) ∧∀y,‖b i y‖ ≤ M/c i:=
    schmidt_factor_sup_bound aW bW G a b c
      (fun x => Finset.prod_nonneg fun j _ => hw _ _)
      (fun x => Finset.prod_nonneg fun j _ => hw _ _)
      (wordProductMass_total u (fun i => hw₁ (Sum.inl i)))
      (wordProductMass_total v (fun i => hw₁ (Sum.inr i)))
      ha hb hfull i (hc i) M hM (fun _ _ => hMf _)
  by_cases hdom:∃j,1-δ ≤ c j^2
  · obtain ⟨j,hj⟩:= hdom
    have hD:(1:ℝ)/2 ≤ c j:= by
      nlinarith [show 0 ≤ c j from (hc j).le]
    have hM':M/c j ≤ m:= by
      have H:= div_le_div_of_nonneg_left hM (show 0 < (1:ℝ)/2 by norm_num) hD
      calc
        _ ≤ M/(1/2):= H
        _ = 2*M:= by ring
        _ ≤ _:= le_add_of_nonneg_right (by positivity)
    obtain ⟨hA,hB,hGain⟩:= dominant_schmidt_probe w f a b c hw ha hb hfull hct j
      (hc j) ρ hρ hQ hQ₁ hj
    have hgain:(1+δ/6)*Q ≤ ((1001:ℝ)/1000)*Q:=
      mul_le_mul_of_nonneg_right (by linarith) ((pow_nonneg hρ.le 4).trans hQ)
    rcases hGain with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨b j,a j,c j,hB,hA,hgain.trans h1,fun x => (hfacts j).1 x |>.trans hM',
        (min_le_left _ _).trans hD,hc j,h2⟩
    · exact Or.inr ⟨a j,b j,c j,hA,hB,hgain.trans h1,fun x => (hfacts j).2 x |>.trans hM',
        (min_le_left _ _).trans hD,hc j,h2⟩
  · have ht:∑ i:↥T,c i.val^2 ≤ 1:= by
      rw [Finset.sum_coe_sort T (fun i => c i^2)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => sq_nonneg _)).trans hct
    obtain ⟨g,h,d,hG,hH,hgain,hBound,hd,hpos,hcol⟩:=
      low_residual_right_probe w f F a b c T δ ρ M hw hδ (by linarith) hρ hM ha hb hfull hF hc
        (fun i => (lt_of_not_ge (fun hi => hdom ⟨i.val,hi⟩)).le) ht
        (fun i => (hfacts i.val).2) hQ hsmall
    exact Or.inr ⟨g,h,d,hG,hH,hgain,fun x => (hBound x).trans
      (le_add_of_nonneg_left (by positivity)),(min_le_right _ _).trans hd,hpos,hcol⟩
end Green17
end
section
namespace Green17
open Classical
def maskSumEquiv {I:Type*} [DecidableEq I] (m:Finset I):
    {i:I // i ∉ m} ⊕ ↥m ≃ I:=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ m))
@[simp] theorem maskSumEquiv_inl {I:Type*} [DecidableEq I] (m:Finset I)
    (i:{i:I // i ∉ m}):maskSumEquiv m (.inl i) = i.val:= rfl
@[simp] theorem maskSumEquiv_inr {I:Type*} [DecidableEq I] (m:Finset I)
    (i:↥m):maskSumEquiv m (.inr i) = i.val:= rfl
lemma wordReindex_maskSumEquiv {I S:Type*} [DecidableEq I] (m:Finset I)
    (z:({i:I // i ∉ m} ⊕ ↥m) → S):
    wordReindex (maskSumEquiv m) z =
      (maskWords m).symm ((fun i => z (.inr i)),fun i => z (.inl i)):= by
  funext i
  by_cases h:i ∈ m
  · have he:(maskSumEquiv m).symm i = .inr ⟨i,h⟩:= by
      apply (maskSumEquiv m).injective
      simp
    simp [he,maskWords,h]
  · have he:(maskSumEquiv m).symm i = .inl ⟨i,h⟩:= by
      apply (maskSumEquiv m).injective
      simp
    simp [he,maskWords,h]
lemma swapNorm_reindex {I J S:Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (w:I → S → ℝ) (f:(I → S) → ℂ):
    swapNorm (fun j => w (e.symm j)) (fun z => f ((wordReindex e).symm z)) =
      swapNorm w f:= by
  unfold swapNorm
  rw [swapE_reindex]
lemma maskSchmidt_split_scale {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ) (r:ℕ) (k:ℝ) (hk:0 < k)
    (h:IsTopMaskSchmidt m w f g r):
    let E:= maskSumEquiv m
    let W (i:{i:I // i ∉ m} ⊕ ↥m):= w (E i)
    let F (y:({i:I // i ∉ m} ⊕ ↥m) → S):= (k:ℂ)*f (wordReindex E y)
    let G (y:({i:I // i ∉ m} ⊕ ↥m) → S):= (k:ℂ)*g (wordReindex E y)
∃(eig:({i:I // i ∉ m} → S) → ℝ) (c:{i // 0 < eig i} → ℝ)
      (a:{i // 0 < eig i} → ({i:I // i ∉ m} → S) → ℂ)
      (b:{i // 0 < eig i} → (↥m → S) → ℂ)
      (T:Finset {i // 0 < eig i}),
      T.card ≤ r ∧ (∀i,0 < c i) ∧
      (∀i j,wInner (outsideWeight m w) (a i) (a j) = if i=j then 1 else 0) ∧
      (∀i j,wInner (maskWeight m w) (b i) (b j) = if i=j then 1 else 0) ∧
      (∀x y,F (Sum.elim x y) = ∑ i,(c i:ℂ)*(a i x*b i y)) ∧
      (∀z,G z = ∑ i:↥T,(c i.val:ℂ)*a i.val (fun i => z (.inl i))*b i.val (fun i => z (.inr i))) ∧
      wordEnergy W F = k^2 * wordEnergy w f:= by
  obtain ⟨eig,c,a,b,T,hT,hc,ha,hb,hF,_,hG⟩:= h
  refine ⟨eig,fun i => k*c i,a,b,T,hT,fun i => mul_pos hk (hc i),ha,hb,?_,?_,?_⟩
  · intro x y
    simp only [wordReindex_maskSumEquiv,Sum.elim_inr,Sum.elim_inl,hF,Finset.mul_sum,
      Complex.ofReal_mul,mul_assoc]
  · intro z
    dsimp only
    rw [wordReindex_maskSumEquiv,hG,Equiv.apply_symm_apply]
    unfold schmidtTruncation
    rw [Finset.sum_coe_sort T (fun i => ((k*c i:ℝ):ℂ)*a i (fun j => z (.inl j))*b i (fun j => z (.inr j)))]
    simp only [Finset.mul_sum,Complex.ofReal_mul,mul_assoc]
  · rw [wordEnergy_scale]
    congr 1
    let e:= maskSumEquiv m
    have hei (x:({i:I // i ∉ m} ⊕ ↥m) → S):
        (wordReindex (S:= S) e.symm).symm x = wordReindex e x:= by funext i; rfl
    simpa only [Equiv.symm_symm,hei] using (wordEnergy_reindex e.symm w f)
end Green17
end
section
namespace Green17
lemma wordSchmidt_square_sum {I J S K:Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    [Fintype K] [DecidableEq K] (w:I ⊕ J → S → ℝ) (f:(I ⊕ J → S) → ℂ)
    (a:K → (I → S) → ℂ) (b:K → (J → S) → ℂ) (c:K → ℝ)
    (ha:∀i j,wInner (fun x:I → S => ∏ k,w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb:∀i j,wInner (fun y:J → S => ∏ k,w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hF:∀x y,f (Sum.elim x y) = ∑ i,(c i:ℂ)*(a i x*b i y)):
    (∑ i,c i^2) = wordEnergy w f:= by
  rw [wordEnergy_split]
  have H:= truncated_schmidt_residual_energy
    (fun x:I → S => ∏ k,w (Sum.inl k) (x k))
    (fun y:J → S => ∏ k,w (Sum.inr k) (y k))
    (fun x y => f (Sum.elim x y)) a b c ha hb hF ∅
  simpa only [schmidtTruncation,Finset.sum_empty,sub_zero,rectL2Energy] using H.symm
lemma normSwap_scale_unit {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i x,0 ≤ w i x)
    (he:0 < wordEnergy w f):
    let k:= (√(wordEnergy w f))⁻¹
    let F:= fun x => (k:ℂ)*f x
    wordEnergy w F = 1 ∧
    swapE w F F = (SwapState.normSwap w f)^2:= by
  dsimp only
  let E:= wordEnergy w f
  let A:= swapE w f f
  let s:= √E
  have hs:0 < s:= Real.sqrt_pos.mpr he
  have hs₂:s^2 = E:= Real.sq_sqrt he.le
  have hA:0 ≤ A:= swapE_nonneg w f f hw
  constructor
  · rw [wordEnergy_scale]
    change s⁻¹^2 * E = 1
    rw [← hs₂,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · rw [swapE_scale]
    unfold SwapState.normSwap
    change s⁻¹^4*A = (√A / E)^2
    rw [div_pow,Real.sq_sqrt hA,← hs₂,inv_pow,← pow_mul]
    ring
lemma normSwap_nonneg {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i x,0 ≤ w i x):
    0 ≤ SwapState.normSwap w f:=
  div_nonneg (Real.sqrt_nonneg _) (wordEnergy_nonneg w f hw)
lemma scaled_terminal_fourthNorm {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w:I → S → ℝ) (f g:(I → S) → ℂ)
    (hw:∀i x,0 ≤ w i x) (he:0 < wordEnergy w f) (γ:ℝ) (hγ:0 ≤ γ)
    (h:√(swapE w (f-g) (f-g)) ≤ γ*wordEnergy w f):
    let k:= (√(wordEnergy w f))⁻¹
    swapNorm w (fun x => (k:ℂ)*f x-(k:ℂ)*g x) ≤ √γ:= by
  dsimp only
  let E:= wordEnergy w f
  let k:= (√E)⁻¹
  have hk:0 < k:= inv_pos.mpr (Real.sqrt_pos.mpr he)
  have hf:(fun x => (k:ℂ)*f x-(k:ℂ)*g x) = (k:ℂ) • (f-g):= by
    funext x
    change (k:ℂ)*f x-(k:ℂ)*g x = (k:ℂ)*(f x-g x)
    ring
  change swapNorm w (fun x => (k:ℂ)*f x-(k:ℂ)*g x) ≤ _
  rw [hf,swapNorm_smul _ _ _ hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  have hn:= Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hγ] at hn
  refine (mul_le_mul_of_nonneg_left hn hk.le).trans_eq ?_
  change (√E)⁻¹ * (√γ * √E) = √γ
  calc
    _ = √γ * ((√E)⁻¹ * √E):= by ring
    _ = _:= by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr he).ne',mul_one]
end Green17
end
section
namespace Green17
open Classical
lemma productOverlapSq_scale_le {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (c:ℝ)
    (hw:∀i x,0 ≤ w i x) (h1:∀i,∑ x,w i x = 1):
    productOverlapSq w (fun x => (c:ℂ)*f x) ≤ c^2*productOverlapSq w f:= by
  unfold productOverlapSq at ⊢
  apply csSup_le
  · exact ⟨_,fun _ _ => 1,productOverlapSq_factor_one w h1,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [wInner_scale_left,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left (productOverlapSq_test_le w f hw p hp) (sq_nonneg _)
lemma productOverlapSq_scale {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (c:ℝ) (hc:c ≠ 0)
    (hw:∀i x,0 ≤ w i x) (h1:∀i,∑ x,w i x = 1):
    productOverlapSq w (fun x => (c:ℂ)*f x) = c^2*productOverlapSq w f:= by
  apply le_antisymm (productOverlapSq_scale_le w f c hw h1)
  have he:(fun x => ((c⁻¹:ℝ):ℂ)*((c:ℂ)*f x)) = f:= by
    funext x
    rw [← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hc,Complex.ofReal_one,one_mul]
  have H:= productOverlapSq_scale_le w (fun x => (c:ℂ)*f x) c⁻¹ hw h1
  rw [he] at H
  have HH:= mul_le_mul_of_nonneg_left H (sq_nonneg c)
  rwa [← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hc),one_mul] at HH
lemma maskOverlapSq_scale {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (c k:ℝ) (hc:c ≠ 0)
    (hw:∀i x,0 ≤ w i x) (h1:∀i,∑ x,w i x = 1):
    maskOverlapSq k w (fun x => (c:ℂ)*f x) = c^2*maskOverlapSq k w f:= by
  simp only [maskOverlapSq_eq_restrictionSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h (x:{i:I // a.1 i = true} → S):
      maskSlice (fun i => a.1 i = true) (fun y => (c:ℂ)*f y) a.2 x =
        (c:ℂ)*maskSlice (fun i => a.1 i = true) f a.2 x:= rfl
  rw [funext h,productOverlapSq_scale (fun i:{i:I // a.1 i = true} => w i.val)
    (maskSlice (fun i => a.1 i = true) f a.2) c hc (fun i => hw i.val) (fun i => h1 i.val)]
  ring
lemma nearMaximalSwap_inverse_any {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i x,0 < w i x)
    (hn:wordEnergy w f ≤ 1) (hnear:(19:ℝ)/20 ≤ swapE w f f):
    hasProductOverlap w f (1-2*(1-swapE w f f)):= by
  let e:= Fintype.equivFin I
  let W (j:Fin (Fintype.card I)):= w (e.symm j)
  let F (x:Fin (Fintype.card I) → S):= f ((wordReindex e).symm x)
  have hu:= wordEnergy_reindex e w f
  have he:= swapE_reindex e w f f
  have H:= nearMaximalSwap_inverse (Fintype.card I) W F (fun i => hw (e.symm i))
    (hu.trans_le hn) (hnear.trans_eq he.symm)
  change hasProductOverlap W F _ at H
  rw [he] at H
  have HB:= hasProductOverlap_reindex e.symm W F _ H
  have hF (x:I → S):F ((wordReindex e.symm).symm x) = f x:= by
    apply congrArg f
    funext i
    simp
  simpa only [W,hF,Equiv.symm_symm,Equiv.symm_apply_apply] using HB
end Green17
end
section
namespace Green17
lemma sqrt_mul_boost_le {ξ:ℝ} (hξ:0 ≤ ξ) (hξ₁:ξ ≤ 1):
    1+ξ/4 ≤ √(1+ξ):= by
  apply le_of_pow_le_pow_left₀ (by decide:2 ≠ 0) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith)]
  have h:= mul_nonneg hξ (sub_nonneg.mpr hξ₁)
  nlinarith
lemma normalized_score_uniform_boost {a s t y ξ e:ℝ}
    (ha:0 < a) (has:a ≤ s) (hξ:0 < ξ) (hξ₁:ξ ≤ 1)
    (he:0 ≤ e) (heb:e ≤ a*ξ/16)
    (ht:s-e ≤ t) (hy:0 ≤ y) (hboost:(1+ξ)*t^2 ≤ y^2):
    s+e ≤ y:= by
  have he₂:e ≤ a/2:= by
    have H:= mul_le_mul_of_nonneg_left hξ₁ ha.le
    linarith
  have ht₂:a/2 ≤ t:= by linarith
  have ht₀:0 ≤ t:= by linarith
  have hroot:√(1+ξ)*t ≤ y:= by
    apply le_of_pow_le_pow_left₀ (by decide:2 ≠ 0) hy
    rwa [mul_pow,Real.sq_sqrt (by linarith)]
  have hmul:= mul_le_mul_of_nonneg_right (sqrt_mul_boost_le hξ.le hξ₁) ht₀
  have hgood:s+e ≤ (1+ξ/4)*t:= by
    have hh:= mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ ξ/4 by positivity)
    nlinarith only [hh,ht,heb]
  exact hgood.trans (hmul.trans hroot)
lemma positive_score_band_descent (P:ℝ → Prop)
    (a endScore d:ℝ) (hd:0 < d)
    (hbase:∀s,endScore ≤ s → P s)
    (hstep:∀s,a ≤ s → s < endScore → P (s+d) → P s):P a:= by
  obtain ⟨N,hN⟩:= exists_nat_gt ((endScore-a)/d)
  have h0:endScore ≤ a + (N:ℝ)*d:= by
    have h:= (div_lt_iff₀ hd).mp hN
    linarith
  have fall (k:ℕ):∀s,a ≤ s → endScore ≤ s+(k:ℝ)*d → P s:= by
    induction k with
    | zero =>
      intro s _ hs
      apply hbase
      simpa using hs
    | succ k ih =>
      intro s hs hS
      by_cases ht:endScore ≤ s
      · exact hbase s ht
      · apply hstep s hs (lt_of_not_ge ht)
        apply ih (s+d) (by linarith)
        push_cast at hS
        linarith
  exact fall N a le_rfl h0
end Green17
end
section
namespace Green17
lemma maskOverlapSq_one {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ):
    maskOverlapSq 1 w f = productOverlapSq w f:= by
  classical
  let b₀:I → Bool:= fun _ => true
  unfold maskOverlapSq
  rw [Finset.sum_eq_single b₀]
  · have hprod:(∏ i,if b₀ i then (1:ℝ) else 1-1) = 1:= by simp [b₀]
    rw [hprod,one_mul]
    unfold maskExpectedOverlapSq
    let u:Unique ({i:I // ¬b₀ i = true} → S):=
      ⟨⟨fun i => (i.property rfl).elim⟩,fun z => funext fun i => (i.property rfl).elim⟩
    letI:= u
    rw [Fintype.sum_unique]
    have hw:(∏ i:{i:I // ¬b₀ i = true},w i.val ((default:_ → S) i)) = 1:= by
      apply Finset.prod_eq_one
      intro i _
      exact False.elim (i.property rfl)
    rw [hw,one_mul]
    let e:I ≃ {i:I // b₀ i = true}:=
      ⟨fun i => ⟨i,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    exact productOverlapSq_reindex e w f
  · intro b _ hb
    have h:∃i,b i = false:= by
      by_contra! h'
      apply hb
      funext i
      cases hi:b i
      · exact (h' i hi).elim
      · rfl
    obtain ⟨i,hi⟩:= h
    have hprod:(∏ j,if b j then (1:ℝ) else 1-1) = 0:=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod,zero_mul]
  · simp
lemma productOverlapSq_of_overlap {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (d:ℝ) (hd:0 ≤ d)
    (hw:∀i x,0 ≤ w i x) (h:hasProductOverlap w f d):
    d^2 ≤ productOverlapSq w f:= by
  obtain ⟨p,hp,hp'⟩:= h
  exact (pow_le_pow_left₀ hd hp' 2).trans (productOverlapSq_test_le w f hw p hp)
def SwapBandInverse (q₀:ℝ):Prop:=
∀B:ℝ,0 < B →
∃p L:ℝ,0 < p ∧ p ≤ 1 ∧ 0 < L ∧
∀(I S:Type) [Fintype I] [DecidableEq I] [Fintype S]
      (w:I → S → ℝ) (f:(I → S) → ℂ),
      (∀i x,0 < w i x) → (∀i,∑ x,w i x = 1) →
      (∀x,‖f x‖ ≤ B) → wordEnergy w f = 1 →
      q₀ ≤ SwapState.normSwap w f →
      L ≤ maskOverlapSq p w f
lemma SwapBandInverse_near_base {q₀:ℝ} (hq₀:(98:ℝ)/100 ≤ q₀):
    SwapBandInverse q₀:= by
  intro B _
  refine ⟨1,(9/10)^2,by norm_num,le_rfl,by norm_num,?_⟩
  intro I S _ _ _ w f hw _ _ he hq
  have hsq:(19:ℝ)/20 ≤ swapE w f f:= by
    unfold SwapState.normSwap at hq
    rw [he,div_one] at hq
    have h:= hq₀.trans hq
    have h2:= pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 98/100) h 2
    rw [Real.sq_sqrt (swapE_nonneg w f f (fun i x => (hw i x).le))] at h2
    norm_num at h2
    exact (by norm_num:(19:ℝ)/20 ≤ 2401/2500).trans h2
  have hA:= nearMaximalSwap_inverse_any w f hw he.le hsq
  have hB:= hasProductOverlap_mono w f (show (9:ℝ)/10 ≤
    1-2*(1-swapE w f f) from by linarith) hA
  rw [maskOverlapSq_one]
  exact productOverlapSq_of_overlap w f _ (by norm_num) (fun i x => (hw i x).le) hB
end Green17
end
section
namespace Green17
open Classical
abbrev ColoredTail (S:Type*):= Bool × (Bool × S)
def coloredTailMass {S:Type*} (w:S → ℝ) (p:ℝ)
    (a:ColoredTail S):ℝ:=
  (1/2) * ((if a.2.1 then p else 1-p) * w a.2.2)
def coloredTailApply {S:Type*} (side:Bool) (o:Option S)
    (a:ColoredTail S):Option S:=
  match o with
  | some x => some x
  | none => if a.1 = side ∧ a.2.1 = true then none else some a.2.2
lemma coloredTailMass_total {S:Type*} [Fintype S] (w:S → ℝ) (p:ℝ)
    (h1:∑ a,w a = 1):∑ a:ColoredTail S,coloredTailMass w p a = 1:= by
  simp [coloredTailMass,Fintype.sum_prod_type,← Finset.mul_sum,h1]
lemma coloredTailApply_none_mass {S:Type*} [Fintype S] [DecidableEq S]
    (w:S → ℝ) (p:ℝ) (h1:∑ a,w a = 1) (side:Bool) (o:Option S):
    (∑ a:ColoredTail S,if coloredTailApply side none a = o then coloredTailMass w p a else 0) =
    outMass w (p/2) o:= by
  cases side <;> cases o <;>
    simp [Fintype.sum_prod_type,coloredTailApply,coloredTailMass,
      ← Finset.mul_sum,h1,outMass] <;> ring
lemma coloredTailApply_mass {S:Type*} [Fintype S] [DecidableEq S]
    (w:S → ℝ) (q p:ℝ) (h1:∑ a,w a = 1) (side:Bool) (z:Option S):
    (∑ a:Option S × ColoredTail S,if coloredTailApply side a.1 a.2 = z then
      outMass w q a.1 * coloredTailMass w p a.2 else 0) =
      outMass w (q*(p/2)) z:= by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have hnone:(∑ a:ColoredTail S,if coloredTailApply side none a = z then
      outMass w q none * coloredTailMass w p a else 0) =
      q * outMass w (p/2) z:= by
    rw [← coloredTailApply_none_mass w p h1 side,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [outMass, *]
  rw [hnone]
  have hsome (x:S):
      (∑ a:ColoredTail S,if coloredTailApply side (some x) a = z then
        outMass w q (some x) * coloredTailMass w p a else 0) =
      if some x = z then (1-q)*w x else 0:= by
    by_cases h:some x = z
    · simp [coloredTailApply,h,outMass,← Finset.mul_sum,coloredTailMass_total w p h1]
    · simp [coloredTailApply,h]
  simp_rw [hsome]
  cases z with
  | none => simp [outMass]
  | some z =>
    simp only [outMass,Option.some.injEq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
end Green17
end
section
namespace Green17
open Classical
def pairWordEquiv (I A B:Type*):((I → A) × (I → B)) ≃ (I → A × B) where
  toFun xy i:= (xy.1 i,xy.2 i)
  invFun z:= (fun i => (z i).1,fun i => (z i).2)
  left_inv _:= rfl
  right_inv z:= funext fun i => Prod.eta _
lemma coloredTailWord_outcome_expectation {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (h1:∀i,∑ x,w i x = 1) (q p:ℝ) (side:Bool)
    (F:(I → Option S) → ℝ):
    (∑ o:I → Option S,(∏ i,outMass (w i) q (o i)) *
      (∑ b:I → ColoredTail S,(∏ i,coloredTailMass (w i) p (b i)) *
        F (fun i => coloredTailApply side (o i) (b i)))) =
      ∑ r:I → Option S,(∏ i,outMass (w i) (q*(p/2)) (r i)) * F r:= by
  let G (a:I → Option S × ColoredTail S):=
    (∏ i,outMass (w i) q (a i).1 * coloredTailMass (w i) p (a i).2) *
      F (fun i => coloredTailApply side (a i).1 (a i).2)
  let H (a:(I → Option S) × (I → ColoredTail S)):=
    ((∏ i,outMass (w i) q (a.1 i)) * (∏ i,coloredTailMass (w i) p (a.2 i))) *
      F (fun i => coloredTailApply side (a.1 i) (a.2 i))
  calc
    _ = ∑ a,H a:= by
      rw [Fintype.sum_prod_type]
      simp only [H,Finset.mul_sum,mul_assoc]
    _ = ∑ a,G a:= by
      apply Fintype.sum_equiv (pairWordEquiv I _ _)
      intro a
      dsimp only [H,G,pairWordEquiv,Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib]
    _ = _:= by
      unfold G
      rw [productWord_sum_pushforward
        (fun (_:I) (a:Option S × ColoredTail S) => coloredTailApply side a.1 a.2)
        (fun (i:I) (a:Option S × ColoredTail S) =>
          outMass (w i) q a.1 * coloredTailMass (w i) p a.2) F]
      simp only [coloredTailApply_mass _ _ _ (h1 _) _ _]
lemma coloredTail_after_history_expectation {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (h1:∀i,∑ x,w i x = 1) (t:ℕ) (p:ℝ) (side:Bool)
    (F:Restriction I S → ℝ):
    (∑ a:Fin t → HalfAction I S,(∏ j,halfActionMass w (a j)) *
      (∑ b:I → ColoredTail S,(∏ i,coloredTailMass (w i) p (b i)) *
        F (optionAsRestriction (fun i => coloredTailApply side (halfActionOutput a i) (b i))))) =
      ∑ r:Restriction I S,restrictionMass ((1/2)^t*(p/2)) w r * F r:= by
  rw [halfActionOutput_expectation w h1 t
    (fun o => ∑ b:I → ColoredTail S,(∏ i,coloredTailMass (w i) p (b i)) *
      F (optionAsRestriction (fun i => coloredTailApply side (o i) (b i))))]
  rw [coloredTailWord_outcome_expectation w h1 _ p side (fun r => F (optionAsRestriction r))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i,outMass (w i) ((1/2)^t*(p/2)) (o i)) * F (optionAsRestriction o) =
    restrictionMass ((1/2)^t*(p/2)) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← outMass_restrictionAsOption,restrictionAsOption_optionAsRestriction]
end Green17
end
section
namespace Green17
open Classical
lemma outMass_total {S:Type*} [Fintype S]
    (w:S → ℝ) (p:ℝ) (h1:∑ s,w s = 1):
    ∑ a:Option S,outMass w p a = 1:= by
  rw [Fintype.sum_option]
  simp [outMass,← Finset.mul_sum,h1]
lemma outMass_or {S:Type*} [Fintype S] [DecidableEq S]
    (w:S → ℝ) (p q:ℝ) (h1:∑ s,w s = 1) (z:Option S):
    (∑ a:Option S × Option S,
      if a.1.or a.2 = z then outMass w p a.1 * outMass w q a.2 else 0) =
      outMass w (p*q) z:= by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have hnone:(∑ b:Option S,if (none:Option S).or b = z then
      outMass w p none * outMass w q b else 0) =
      p * outMass w q z:= by
    have h (b:Option S):(none:Option S).or b = b:= rfl
    simp only [h,outMass,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hnone]
  have hsome (x:S):
      (∑ b:Option S,if (some x).or b = z then outMass w p (some x)*outMass w q b else 0) =
      if some x = z then (1-p)*w x else 0:= by
    have hs (b:Option S):(some x).or b = some x:= rfl
    by_cases h:some x = z
    · simp only [hs,if_pos h,← Finset.mul_sum,outMass_total w q h1,mul_one]
      rfl
    · simp only [hs,h,ite_false,Finset.sum_const_zero]
  simp_rw [hsome]
  cases z <;> simp [outMass] <;> ring
lemma uncoloredTailWord_expectation {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (h1:∀i,∑ x,w i x = 1) (p q:ℝ)
    (F:(I → Option S) → ℝ):
    (∑ o:I → Option S,(∏ i,outMass (w i) p (o i)) *
      (∑ b:I → Option S,(∏ i,outMass (w i) q (b i)) *
        F (fun i => (o i).or (b i)))) =
      ∑ r:I → Option S,(∏ i,outMass (w i) (p*q) (r i)) * F r:= by
  let G (a:I → Option S × Option S):=
    (∏ i,outMass (w i) p (a i).1 * outMass (w i) q (a i).2) *
      F (fun i => (a i).1.or (a i).2)
  let H (a:(I → Option S) × (I → Option S)):=
    ((∏ i,outMass (w i) p (a.1 i)) * (∏ i,outMass (w i) q (a.2 i))) *
      F (fun i => (a.1 i).or (a.2 i))
  calc
    _ = ∑ a,H a:= by
      rw [Fintype.sum_prod_type]
      simp only [H,Finset.mul_sum,mul_assoc]
    _ = ∑ a,G a:= by
      apply Fintype.sum_equiv (pairWordEquiv I _ _)
      intro a
      dsimp only [H,G,pairWordEquiv,Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib]
    _ = _:= by
      unfold G
      rw [productWord_sum_pushforward
        (fun (_:I) (a:Option S × Option S) => a.1.or a.2)
        (fun (i:I) (a:Option S × Option S) =>
          outMass (w i) p a.1 * outMass (w i) q a.2) F]
      simp only [outMass_or _ _ _ (h1 _) _]
lemma uncoloredTail_after_history_expectation {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (h1:∀i,∑ x,w i x = 1) (t:ℕ) (p:ℝ)
    (F:Restriction I S → ℝ):
    (∑ a:Fin t → HalfAction I S,(∏ j,halfActionMass w (a j)) *
      (∑ b:I → Option S,(∏ i,outMass (w i) p (b i)) *
        F (optionAsRestriction (fun i => (halfActionOutput a i).or (b i))))) =
      ∑ r:Restriction I S,restrictionMass ((1/2)^t*p) w r * F r:= by
  rw [halfActionOutput_expectation w h1 t
    (fun o => ∑ b:I → Option S,(∏ i,outMass (w i) p (b i)) *
      F (optionAsRestriction (fun i => (o i).or (b i))))]
  rw [uncoloredTailWord_expectation w h1 _ p (fun r => F (optionAsRestriction r))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i,outMass (w i) ((1/2)^t*p) (o i)) * F (optionAsRestriction o) =
    restrictionMass ((1/2)^t*p) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← outMass_restrictionAsOption,restrictionAsOption_optionAsRestriction]
end Green17
end
section
namespace Green17
def optionMerge {I S:Type*} (o b:I → Option S):I → Option S:=
  fun i => (o i).or (b i)
def optionTailOnActive {I S:Type*} (o b:I → Option S):
    HalfActive o → Option S:= fun i => b i.val
lemma optionMerge_isNone {I S:Type*} (o b:I → Option S) (i:I):
    (optionMerge o b i).isNone = true ↔ (o i).isNone = true ∧ (b i).isNone = true:= by
  cases ho:o i <;> simp [optionMerge,ho]
def optionMergeEquiv {I S:Type*} (o b:I → Option S):
    HalfActive (optionTailOnActive o b) ≃ HalfActive (optionMerge o b) where
  toFun j:= ⟨j.val.val,(optionMerge_isNone o b j.val.val).2 ⟨j.val.property,j.property⟩⟩
  invFun j:= ⟨⟨j.val,((optionMerge_isNone o b j.val).1 j.property).1⟩,
    ((optionMerge_isNone o b j.val).1 j.property).2⟩
  left_inv _:= rfl
  right_inv _:= rfl
lemma halfActiveSlice_optionMerge {I S:Type*}
    (o b:I → Option S) (f:(I → S) → ℂ) (x:HalfActive (optionMerge o b) → S):
    halfActiveSlice (optionTailOnActive o b) (halfActiveSlice o f)
      ((wordReindex (optionMergeEquiv o b)).symm x) = halfActiveSlice (optionMerge o b) f x:= by
  unfold halfActiveSlice maskSlice
  apply congrArg f
  funext i
  cases ho:o i with
  | some z =>
    have hw:optionMerge o b i = some z:= by simp [optionMerge,ho]
    have hol:¬(o i).isNone = true:= by simp [ho]
    have hwr:¬(optionMerge o b i).isNone = true:= by simp [hw]
    rw [dif_neg hol,dif_neg hwr]
    exact (optionOutsideLetter_of_some hol ho).trans (optionOutsideLetter_of_some hwr hw).symm
  | none =>
    have hol:(o i).isNone = true:= by simp [ho]
    rw [dif_pos hol]
    have hb:optionMerge o b i = b i:= by simp [optionMerge,ho]
    by_cases hm:(b i).isNone = true
    · have hr:(optionMerge o b i).isNone = true:= by rwa [hb]
      change (if h:(b i).isNone = true then _ else _) = _
      rw [dif_pos hm,dif_pos hr]
      rfl
    · have hr:¬(optionMerge o b i).isNone = true:= by rwa [hb]
      change (if h:(b i).isNone = true then _ else _) = _
      rw [dif_neg hm,dif_neg hr]
      cases hs:b i with
      | none => exact (hm (by simp [hs])).elim
      | some z =>
        exact (optionOutsideLetter_of_some hm hs).trans
          (optionOutsideLetter_of_some hr (hb.trans hs)).symm
def optionWordOverlapSq {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (o:I → Option S):ℝ:=
  productOverlapSq (fun i:HalfActive o => w i.val) (halfActiveSlice o f)
lemma optionWordOverlapSq_merge {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (o b:I → Option S):
    optionWordOverlapSq w f (optionMerge o b) =
      optionWordOverlapSq (fun i:HalfActive o => w i.val) (halfActiveSlice o f) (optionTailOnActive o b):= by
  let e:= optionMergeEquiv o b
  have hr (x:HalfActive (optionMerge o b) → S):=
    halfActiveSlice_optionMerge o b f x
  unfold optionWordOverlapSq
  rw [← funext hr]
  exact productOverlapSq_reindex e (fun i => w i.val.val)
    (halfActiveSlice (optionTailOnActive o b) (halfActiveSlice o f))
lemma maskOverlapSq_eq_optionSum {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k:ℝ)
    (w:I → S → ℝ) (f:(I → S) → ℂ):
    maskOverlapSq k w f =
      ∑ o:I → Option S,(∏ i,outMass (w i) k (o i)) *
        optionWordOverlapSq w f o:= by
  classical
  rw [maskOverlapSq_eq_restrictionSum]
  symm
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  have H:= outMass_restrictionAsOption w k (optionAsRestriction o)
  rw [restrictionAsOption_optionAsRestriction] at H
  rw [H]
  rfl
lemma optionMerge_expectedOverlapSq {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k:ℝ)
    (w:I → S → ℝ) (f:(I → S) → ℂ) (o:I → Option S)
    (h1:∀i,∑ x,w i x = 1):
    (∑ b:I → Option S,(∏ i,outMass (w i) k (b i)) *
       optionWordOverlapSq w f (optionMerge o b)) =
      maskOverlapSq k (fun i:HalfActive o => w i.val) (halfActiveSlice o f):= by
  simp_rw [optionWordOverlapSq_merge]
  rw [maskOverlapSq_eq_optionSum]
  exact productWord_sum_marginal (fun i => (o i).isNone = true) (fun i => outMass (w i) k)
    (fun i => outMass_total (w i) k (h1 i)) _
end Green17
end
section
namespace Green17
open Classical
def optionExpectedSwap {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a:ℝ) (w:I → S → ℝ) (f:(I → S) → ℂ):ℝ:=
  ∑ o:I → Option S,(∏ i,outMass (w i) a (o i)) *
    swapE (fun i:HalfActive o => w i.val) (halfActiveSlice o f) (halfActiveSlice o f)
lemma optionExpectedSwap_productWitness (τ a:ℝ) (hτ:0 < τ) (ha:0 < a) (ha1:a ≤ 1)
    (hinv:SwapBandInverse (√(τ/2))):
∃l d μ:ℝ,0 < l ∧ l ≤ a ∧ 0 < d ∧ 0 < μ ∧
∀{I S:Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
        (w:I → S → ℝ) (f:(I → S) → ℂ),
        (∀i x,0 < w i x) → (∀i,∑ x,w i x = 1) → (∀x,‖f x‖ ≤ 1) →
        τ ≤ optionExpectedSwap a w f →
        μ ≤ ∑ b:Restriction I S,
          if hasProductOverlap (fun i:{i:I // b.1 i = true} => w i.val)
            (maskSlice (fun i => b.1 i = true) f b.2) d
          then restrictionMass l w b else 0:= by
  classical
  let q:= √(τ/2)
  have hq:0 < q:= by dsimp [q]; positivity
  let B:= (√q)⁻¹
  have hB:0 < B:= inv_pos.mpr (Real.sqrt_pos.mpr hq)
  obtain ⟨p,L,hp,hp1,hL,H⟩:= hinv B hB
  let K:= (τ/2)*(q*L)
  have hK:0 < K:= by dsimp [K]; positivity
  refine ⟨a*p,√(K/4),K/2,mul_pos ha hp,mul_le_of_le_one_right ha.le hp1,
    by positivity,by positivity,?_⟩
  intro I S _ _ _ _ w f hw hw1 hf hswap
  let W (o:I → Option S) (i:HalfActive o):= w i.val
  let F (o:I → Option S):= halfActiveSlice o f
  let E (o:I → Option S):= wordEnergy (W o) (F o)
  let X (o:I → Option S):= swapE (W o) (F o) (F o)
  let P (o:I → Option S):= maskOverlapSq p (W o) (F o)
  let μ (o:I → Option S):= ∏ i,outMass (w i) a (o i)
  have hw0 i x:0 ≤ w i x:= (hw i x).le
  have hμ (o:I → Option S):0 ≤ μ o:= by
    apply Finset.prod_nonneg
    intro i _
    cases o i with
    | none => exact ha.le
    | some x => exact mul_nonneg (sub_nonneg.mpr ha1) (hw0 i x)
  have hμ1:∑ o,μ o = 1:=
    wordProductMass_total (fun i => outMass (w i) a) (fun i => outMass_total _ _ (hw1 i))
  have hE1 (o:I → Option S):E o ≤ 1:= by
    have h:= wordEnergy_bound (W o) (F o) (fun i => hw0 i.val) (fun i => hw1 i.val) 1
      (fun _ => hf _)
    simpa only [one_pow] using h
  have hX (o:I → Option S):X o ≤ 1:= by
    have he:0 ≤ E o:= wordEnergy_nonneg (W o) (F o) (fun i => hw0 i.val)
    exact (swapE_le_norm_products (W o) (F o) (F o) (fun i => hw0 i.val)).trans
      (by calc E o * E o ≤ 1*1:= mul_le_mul (hE1 o) (hE1 o) he zero_le_one; norm_num)
  have hmass:τ/2 ≤ ∑ o,if τ/2 ≤ X o then μ o else 0:= by
    have h:= finite_mass_of_large_score μ X 1 τ hμ hμ1 hX (by norm_num) hτ.le hswap
    simpa using h
  have hnon (o:I → Option S):0 ≤ P o:= by
    rw [show P o = maskOverlapSq p (W o) (F o) from rfl,maskOverlapSq_eq_restrictionSum]
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (restrictionMass_nonneg p hp.le hp1 _ (fun i => hw0 i.val) r)
        (productOverlapSq_nonneg _ _ (fun i => hw0 i.val.val) (fun i => hw1 i.val.val))
  have hsection (o:I → Option S) (hx:τ/2 ≤ X o):q*L ≤ P o:= by
    have hXn:0 ≤ X o:= swapE_nonneg _ _ _ (fun i => hw0 i.val)
    have hqrt:q ≤ √(X o):= Real.sqrt_le_sqrt hx
    have hqe:q ≤ E o:= hqrt.trans (sqrt_swapE_le_L2 (W o) (F o) (fun i => hw0 i.val))
    have he:0 < E o:= hq.trans_le hqe
    let k:= (√(E o))⁻¹
    let G (x:HalfActive o → S):= (k:ℂ)*F o x
    have hk:0 < k:= inv_pos.mpr (Real.sqrt_pos.mpr he)
    have hkB:k ≤ B:= inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hqe)
    have hG (x:HalfActive o → S):‖G x‖ ≤ B:= by
      dsimp only [G]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
      exact (mul_le_of_le_one_right hk.le (hf _)).trans hkB
    have hu:= normSwap_scale_unit (W o) (F o) (fun i => hw0 i.val) he
    have hs:q ≤ SwapState.normSwap (W o) (F o):= by
      unfold SwapState.normSwap
      apply (le_div_iff₀ he).2
      exact (mul_le_of_le_one_right hq.le (hE1 o)).trans hqrt
    have hGs:q ≤ SwapState.normSwap (W o) G:= by
      unfold SwapState.normSwap at ⊢
      rw [show wordEnergy (W o) G = 1 from hu.1,div_one,
        show swapE (W o) G G = (SwapState.normSwap (W o) (F o))^2 from hu.2]
      rwa [Real.sqrt_sq (normSwap_nonneg (W o) (F o) (fun i => hw0 i.val))]
    have hh:= H (HalfActive o) S (W o) G (fun i => hw i.val) (fun i => hw1 i.val) hG hu.1 hGs
    change L ≤ maskOverlapSq p (W o) (fun x => (k:ℂ)*F o x) at hh
    rw [maskOverlapSq_scale (W o) (F o) k p hk.ne'
      (fun i => hw0 i.val) (fun i => hw1 i.val)] at hh
    have hke:k^2 = (E o)⁻¹:= by dsimp [k]; rw [inv_pow,Real.sq_sqrt he.le]
    rw [hke,inv_mul_eq_div] at hh
    exact (mul_le_mul_of_nonneg_right hqe hL.le).trans
      (by simpa only [mul_comm] using (le_div_iff₀ he).mp hh)
  have hav:K ≤ ∑ o,μ o * P o:= by
    calc
      _ ≤ (∑ o,if τ/2 ≤ X o then μ o else 0)*(q*L):=
        mul_le_mul_of_nonneg_right hmass (mul_nonneg hq.le hL.le)
      _ ≤ _:= by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro o _
        by_cases hx:τ/2 ≤ X o
        · rw [if_pos hx]
          exact mul_le_mul_of_nonneg_left (hsection o hx) (hμ o)
        · rw [if_neg hx,zero_mul]
          exact mul_nonneg (hμ o) (hnon o)
  have hmerge:
      (∑ o,μ o * P o) = maskOverlapSq (a*p) w f:= by
    simp_rw [show∀o,P o = ∑ b:I → Option S,(∏ i,outMass (w i) p (b i)) *
      optionWordOverlapSq w f (fun i => (o i).or (b i)) from
        fun o => (optionMerge_expectedOverlapSq p w f o hw1).symm]
    rw [maskOverlapSq_eq_optionSum]
    exact uncoloredTailWord_expectation w hw1 a p (optionWordOverlapSq w f)
  rw [hmerge] at hav
  have hap:a*p ≤ 1:= (mul_le_of_le_one_right ha.le hp1).trans ha1
  have HH:= bernoulliOverlap_witness_mass_of_le_density (a*p) (a*p) 1 K (by positivity)
    le_rfl hap w f hw0 hw1 (by norm_num) hf hK hav
  simpa using HH
lemma bernoulli_finset_expectation {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (a:ℝ) (w:I → S → ℝ) (F:FinsetRestriction I S → ℝ):
    (∑ r:Restriction I S,restrictionMass a w r *
      F (asFinsetRestriction r)) =
      ∑ m:Finset I,mixtureMaskMass a m *
        ∑ z:{i:I // i ∉ m} → S,outsideWeight m w z * F ⟨m,z⟩:= by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_equiv (boolKeptEquiv I)
  intro b
  let E:{i:I // ¬b i = true} ≃ {i:I // i ∉ boolKeptFinset b}:=
    Equiv.subtypeEquivRight (fun i => not_congr (mem_boolKeptFinset b i).symm)
  let W (z:{i:I // i ∉ boolKeptFinset b} → S):=
    outsideWeight (boolKeptFinset b) w z * F ⟨boolKeptFinset b,z⟩
  change _ = mixtureMaskMass a (boolKeptFinset b) * ∑ z,W z
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (wordReindex (S:= S) E)
  intro z
  have hconst:(∏ i:I,if b i then a else 1-a) = mixtureMaskMass a (boolKeptFinset b):= by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const,mixtureMaskMass,Finset.filter_not,boolKeptFinset]
  have hprod:outsideWeight (boolKeptFinset b) w (wordReindex E z) =
      ∏ i:{i:I // ¬b i = true},w i.val (z i):=
    wordReindex_prod E (fun i => w i.val) z
  have he:asFinsetRestriction (⟨b,z⟩:Restriction I S) =
    ⟨boolKeptFinset b,wordReindex E z⟩:= rfl
  simp only [W,restrictionMass,hconst,hprod,he,mul_assoc]
lemma ternary_restricted_swap_eq_optionExpectedSwap {I:Type*} [Fintype I] [DecidableEq I]
    (a:ℝ) (f:(I → Sym3) → ℂ):
    uniformRestrictionSwapMean a f = optionExpectedSwap a symUniform f:= by
  let G (m:FinsetRestriction I Sym3):=
    swapE symUniform (freezeOutside m.1 f m.2) (freezeOutside m.1 f m.2)
  have h:= bernoulli_finset_expectation a (symUniform:I → Sym3 → ℝ) G
  change _ = _ at h
  rw [show uniformRestrictionSwapMean a f = _ from h.symm]
  unfold optionExpectedSwap
  apply Fintype.sum_equiv (optionRestrictionEquiv I Sym3).symm
  intro r
  have H:= outMass_restrictionAsOption (symUniform:I → Sym3 → ℝ) a r
  change _ = (∏ i,outMass (symUniform i) a (restrictionAsOption r i)) * _
  rw [H]
  congr 1
  let m:= boolKeptFinset r.1
  let e:{i:I // r.1 i = true} ≃ ↥m:=
    Equiv.subtypeEquivRight (fun i => (mem_boolKeptFinset r.1 i).symm)
  let k (x:{i:I // r.1 i = true} → Sym3):= maskSlice (fun i => r.1 i = true) f r.2 x
  let y:= (asFinsetRestriction r).2
  have heq:freezeOutside m f y = fun x => k ((wordReindex e).symm x):= by
    funext x
    unfold freezeOutside k maskSlice
    congr 1
    funext i
    change (if hi:i ∈ m then x ⟨i,hi⟩ else y ⟨i,hi⟩) =
      (if hi:r.1 i = true then (wordReindex e).symm x ⟨i,hi⟩ else r.2 ⟨i,hi⟩)
    by_cases hi:i ∈ m
    · have hi':= (mem_boolKeptFinset r.1 i).mp hi
      rw [dif_pos hi,dif_pos hi']
      rfl
    · have hi':¬r.1 i = true:= fun hz => hi ((mem_boolKeptFinset r.1 i).mpr hz)
      rw [dif_neg hi,dif_neg hi']
      rfl
  have hs:= swapE_reindex e symUniform k k
  have hs':swapE symUniform (freezeOutside m f y) (freezeOutside m f y) =
      swapE symUniform k k:= by
    rw [heq]
    exact hs
  change swapE symUniform (freezeOutside m f y) (freezeOutside m f y) = _
  rw [hs']
  let o:= restrictionAsOption r
  have hpred (i:I):(o i).isNone = true ↔ r.1 i = true:= by
    unfold o restrictionAsOption
    by_cases hi:r.1 i = true <;> simp [hi]
  let e':HalfActive o ≃ {i:I // r.1 i = true}:=
    Equiv.subtypeEquivRight hpred
  have hslice:k = fun x => halfActiveSlice o f ((wordReindex e').symm x):= by
    funext x
    unfold k halfActiveSlice maskSlice
    congr 1
    funext i
    change (if hi:r.1 i = true then x ⟨i,hi⟩ else r.2 ⟨i,hi⟩) =
      (if hi:(o i).isNone = true then (wordReindex e').symm x ⟨i,hi⟩
        else optionOutsideLetter (o i) hi)
    by_cases hi:r.1 i = true
    · rw [dif_pos hi,dif_pos ((hpred i).2 hi)]
      rfl
    · have hn:¬(o i).isNone = true:= fun hz => hi ((hpred i).1 hz)
      rw [dif_neg hi,dif_neg hn]
      have ho:o i = some (r.2 ⟨i,hi⟩):= by simp [o,restrictionAsOption,hi]
      symm
      exact optionOutsideLetter_of_some hn ho
  rw [hslice]
  exact swapE_reindex e' symUniform _ _
lemma ternary_correlation_productWitness_of_swapInverse
    (hinv:∀q:ℝ,0 < q → SwapBandInverse q)
    (ε:ℝ) (hε:0 < ε):
∃l d μ:ℝ,0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
∀{I:Type} [Fintype I] [DecidableEq I] (f g h:(I → Sym3) → ℂ),
        (∀x,‖f x‖ ≤ 1) → (∀x,‖g x‖ ≤ 1) → (∀x,‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b:Restriction I Sym3,
          if hasProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then restrictionMass l symUniform b else 0:= by
  obtain ⟨a,ha,ha1,H⟩:= ternary_correlation_to_restricted_swap
  let τ:= ε^128
  have hτ:0 < τ:= pow_pos hε _
  obtain ⟨l,d,μ,hl,hla,hd,hμ,Hw⟩:=
    optionExpectedSwap_productWitness τ a hτ ha ha1.le (hinv _ (by positivity))
  refine ⟨l,d,μ,hl,hla.trans_lt ha1,hd,hμ,?_⟩
  intro I _ _ f g h hf hg hh hcor
  have hswap:τ ≤ optionExpectedSwap a symUniform f:= by
    rw [← ternary_restricted_swap_eq_optionExpectedSwap]
    exact (pow_le_pow_left₀ hε.le hcor 128).trans (H f g h hf hg hh)
  exact Hw (I:= I) (S:= Sym3) symUniform f (fun _ _ => by norm_num [symUniform])
    (by intro i; simp [symUniform,Sym3]) hf hswap
end Green17
end
section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory
namespace Green17
def smoothPhase (t θ:ℝ):ℂ:=
  Complex.exp ((t:ℂ) * (θ:ℂ) * Complex.I)
lemma smoothPhase_norm (t θ:ℝ):‖smoothPhase t θ‖ = 1:= by
  unfold smoothPhase
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _
lemma smoothPhase_add (s t θ:ℝ):
    smoothPhase (s+t) θ = smoothPhase s θ * smoothPhase t θ:= by
  unfold smoothPhase
  rw [Complex.ofReal_add,add_mul,add_mul,Complex.exp_add]
lemma smoothPhase_integrable (v:ℝ≥0) (t:ℝ):
    Integrable (smoothPhase t) (gaussianReal 0 v):= by
  refine (integrable_const (1:ℝ)).mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold smoothPhase
    fun_prop
  · exact Filter.Eventually.of_forall fun θ => by simp [smoothPhase_norm]
lemma integral_smoothPhase (η:ℝ≥0) (t:ℝ):
    (∫ θ,smoothPhase t θ ∂(gaussianReal 0 (2*η))) =
      (Real.exp (-(η:ℝ)*t^2):ℂ):= by
  change (∫ θ:ℝ,Complex.exp ((t:ℂ) * (θ:ℂ) * Complex.I) ∂_) = _
  rw [← charFun_apply_real,charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_zero,mul_zero]
  ring
lemma integral_sum_smoothPhase {Z:Type*} [Fintype Z]
    (η:ℝ≥0) (c:Z → ℂ) (t:Z → ℝ):
    (∫ θ,(∑ z,c z * smoothPhase (t z) θ) ∂(gaussianReal 0 (2*η))) =
      ∑ z,c z * (Real.exp (-(η:ℝ)*(t z)^2):ℂ):= by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [integral_const_mul,integral_smoothPhase]
  · intro z _
    exact (smoothPhase_integrable (2*η) (t z)).const_mul _
lemma exists_frequency_of_damped_gt {Z:Type*} [Fintype Z]
    (η:ℝ≥0) (c:Z → ℂ) (t:Z → ℝ) (δ:ℝ)
    (hδ:δ < ‖∑ z,c z * (Real.exp (-(η:ℝ)*(t z)^2):ℂ)‖):
∃θ:ℝ,δ < ‖∑ z,c z * smoothPhase (t z) θ‖:= by
  by_contra h
  push Not at h
  have hh:= norm_integral_le_of_norm_le_const
    (μ:= gaussianReal 0 (2*η)) (Filter.Eventually.of_forall h)
  rw [integral_sum_smoothPhase] at hh
  have hmass:(gaussianReal 0 (2*η)).real Set.univ = 1:= by simp
  rw [hmass,mul_one] at hh
  exact not_le_of_gt hδ hh
lemma gaussian_smoothedAmplitude (η:ℝ) (hη:0 < η) (t:ℝ):
    Real.exp t * Real.exp (-η*t^2) =
      Real.exp (1 / (4*η)) * Real.exp (-η*(t-1/(2*η))^2):= by
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  field_simp
  ring
lemma exists_frequency_of_logGaussian_gt {Z:Type*} [Fintype Z]
    (η:ℝ≥0) (hη:0 < (η:ℝ)) (c:Z → ℂ) (t:Z → ℝ) (δ:ℝ)
    (h:δ * Real.exp (1/(4*(η:ℝ))) <
      ‖∑ z,c z * ((Real.exp (t z) * Real.exp (-(η:ℝ)*(t z)^2):ℝ):ℂ)‖):
∃θ:ℝ,δ < ‖∑ z,c z * smoothPhase (t z) θ‖:= by
  let K:= Real.exp (1/(4*(η:ℝ)))
  let a:= 1/(2*(η:ℝ))
  have hK:0 < K:= Real.exp_pos _
  have hscaled:
      (∑ z,c z * ((Real.exp (t z) * Real.exp (-(η:ℝ)*(t z)^2):ℝ):ℂ)) =
        (K:ℂ) * ∑ z,c z * (Real.exp (-(η:ℝ)*(t z-a)^2):ℂ):= by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [gaussian_smoothedAmplitude _ hη]
    change c z * ((K * Real.exp (-(η:ℝ)*(t z-a)^2):ℝ):ℂ) = _
    simp only [Complex.ofReal_mul]
    ring
  rw [hscaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK] at h
  obtain ⟨θ,hθ⟩:= exists_frequency_of_damped_gt η c (fun z => t z-a) δ
    ((mul_lt_mul_iff_right₀ hK).mp (by simpa only [mul_comm K] using h))
  refine ⟨θ,?_⟩
  have hshift:
      (∑ z,c z * smoothPhase (t z-a) θ) =
        smoothPhase (-a) θ * ∑ z,c z * smoothPhase (t z) θ:= by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [sub_eq_add_neg,smoothPhase_add]
    ring
  rw [hshift,norm_mul,smoothPhase_norm,one_mul] at hθ
  exact hθ
lemma smoothPhase_sum {I:Type*} (m:Finset I) (t:I → ℝ) (θ:ℝ):
    smoothPhase (∑ i ∈ m,t i) θ = ∏ i ∈ m,smoothPhase (t i) θ:= by
  classical
  induction m using Finset.induction_on with
  | empty => simp [smoothPhase]
  | insert i m hi ih => simp only [Finset.sum_insert hi,Finset.prod_insert hi,smoothPhase_add,ih]
lemma prod_logGaussianPhase {I:Type*} [Fintype I] (r:I → ℝ) (u:I → ℂ)
    (hr:∀i,0 ≤ r i) (θ:ℝ):
    (∏ i,if 0 < r i then u i * smoothPhase (Real.log (r i)) θ else 0) =
      if 0 < ∏ i,r i then (∏ i,u i) * smoothPhase (Real.log (∏ i,r i)) θ else 0:= by
  classical
  by_cases h:∀i,0 < r i
  · rw [if_pos (Finset.prod_pos fun i _ => h i),Real.log_prod (fun i _ => (h i).ne'),
      smoothPhase_sum,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => if_pos (h i))
  · push Not at h
    obtain ⟨i,hi⟩:= h
    have hzero:r i = 0:= le_antisymm hi (hr i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero]),
      Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp
end Green17
end
section
namespace Green17
def phaseProductTest {I S:Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (c:(I → S) → ℂ) (g:I → S → ℂ):ℂ:=
  ∑ x,c x * ∏ i,g i (x i)
private noncomputable def fillOne {I S:Type*} [DecidableEq (I × S)]
    (g:I → S → ℂ) (z:I × S) (v:ℂ) (i:I) (a:S):ℂ:=
  if (i,a) = z then v else g i a
private theorem prod_fill_midpoint {I S:Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (g:I → S → ℂ) (z:I × S) (hg:g z.1 z.2 = 0) (x:I → S):
    ((∏ i,fillOne g z 1 i (x i)) + (∏ i,fillOne g z (-1) i (x i))) / 2 =
      ∏ i,g i (x i):= by
  by_cases h:x z.1 = z.2
  · have hrest (v:ℂ):(∏ i ∈ Finset.univ.erase z.1,fillOne g z v i (x i)) =
        ∏ i ∈ Finset.univ.erase z.1,g i (x i):= by
      apply Finset.prod_congr rfl
      intro i hi
      have he:(i,x i) ≠ z:= fun he =>
        (Finset.ne_of_mem_erase hi) (congrArg Prod.fst he)
      exact if_neg he
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1)]
    simp only [hrest]
    simp [fillOne,h,hg]
  · have hg' (v:ℂ):(∏ i,fillOne g z v i (x i)) = ∏ i,g i (x i):= by
      apply Finset.prod_congr rfl
      intro i _
      have he:(i,x i) ≠ z:= by
        intro he
        have h₁:i = z.1:= congrArg Prod.fst he
        have h₂:x i = z.2:= congrArg Prod.snd he
        exact h (h₁ ▸ h₂)
      exact if_neg he
    rw [hg',hg']
    ring
private theorem phaseProductTest_fill_midpoint {I S:Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (c:(I → S) → ℂ) (g:I → S → ℂ)
    (z:I × S) (hg:g z.1 z.2 = 0):
    phaseProductTest c g =
      (phaseProductTest c (fillOne g z 1) + phaseProductTest c (fillOne g z (-1)))/2:= by
  unfold phaseProductTest
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← prod_fill_midpoint g z hg x]
  ring
lemma phaseProductTest_fill_zeros {I S:Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (c:(I → S) → ℂ) (g:I → S → ℂ)
    (hg:∀i a,g i a = 0 ∨ ‖g i a‖ = 1):
∃q:I → S → ℂ,(∀i a,‖q i a‖ = 1) ∧
      (∀i a,g i a ≠ 0 → q i a = g i a) ∧ ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c q‖:= by
  classical
  have go (s:Finset (I × S)) (g:I → S → ℂ)
      (hg:∀i a,g i a = 0 ∨ ‖g i a‖ = 1)
      (hzero:∀i a,g i a = 0 → (i,a) ∈ s):
∃q:I → S → ℂ,(∀i a,‖q i a‖ = 1) ∧
        (∀i a,g i a ≠ 0 → q i a = g i a) ∧ ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c q‖:= by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      exact ⟨g,fun i a => (hg i a).resolve_left (fun h => Finset.notMem_empty _ (hzero i a h)),
        fun _ _ _ => rfl,le_rfl⟩
    | insert z s hz ih =>
      by_cases hgz:g z.1 z.2 = 0
      · have hchoose:∃v:ℂ,‖v‖ = 1 ∧
            ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c (fillOne g z v)‖:= by
          let P:= phaseProductTest c (fillOne g z 1)
          let N:= phaseProductTest c (fillOne g z (-1))
          have hm:‖phaseProductTest c g‖ ≤ (‖P‖+‖N‖)/2:= by
            rw [phaseProductTest_fill_midpoint c g z hgz]
            change ‖(P+N)/2‖ ≤ _
            rw [norm_div]
            simpa using (div_le_div_of_nonneg_right (norm_add_le P N) (by norm_num:0 ≤ (2:ℝ)))
          rcases le_total ‖P‖ ‖N‖ with h | h
          · refine ⟨-1,by simp,hm.trans ?_⟩
            change (‖P‖+‖N‖)/2 ≤ ‖N‖
            linarith
          · refine ⟨1,by simp,hm.trans ?_⟩
            change (‖P‖+‖N‖)/2 ≤ ‖P‖
            linarith
        obtain ⟨v,hv,hvle⟩:= hchoose
        have hv0:v ≠ 0:= by intro h; simp [h] at hv
        have hstay (i:I) (a:S) (h:g i a ≠ 0):fillOne g z v i a = g i a:= by
          have h':(i,a) ≠ z:= by
            intro h'
            have h₁:i = z.1:= congrArg Prod.fst h'
            have h₂:a = z.2:= congrArg Prod.snd h'
            subst i; subst a
            exact h hgz
          exact if_neg h'
        have hv_valid (i:I) (a:S):fillOne g z v i a = 0 ∨ ‖fillOne g z v i a‖ = 1:= by
          unfold fillOne
          split <;> first | exact Or.inr hv | exact hg i a
        have hv_zero (i:I) (a:S) (h:fillOne g z v i a = 0):(i,a) ∈ s:= by
          unfold fillOne at h
          split at h
          · exact (hv0 h).elim
          · rename_i h'
            exact (Finset.mem_insert.mp (hzero i a h)).resolve_left h'
        obtain ⟨q,hq,hqeq,hqle⟩:= ih (fillOne g z v) hv_valid hv_zero
        exact ⟨q,hq,fun i a h => (hqeq i a (by rwa [hstay i a h])).trans (hstay i a h),
          hvle.trans hqle⟩
      · apply ih g hg
        intro i a ha
        apply (Finset.mem_insert.mp (hzero i a ha)).resolve_left
        intro h
        have h₁:i = z.1:= congrArg Prod.fst h
        have h₂:a = z.2:= congrArg Prod.snd h
        subst i; subst a
        exact hgz ha
  exact go Finset.univ g hg (fun _ _ _ => Finset.mem_univ _)
end Green17
end
section
namespace Green17
open Classical
private theorem weightedCS {Z:Type*} [Fintype Z] (p x y:Z → ℝ)
    (hp:∀z,0 ≤ p z) (hx:∀z,0 ≤ x z) (hy:∀z,0 ≤ y z):
    (∑ z,p z * (x z*y z))^2 ≤ (∑ z,p z * (x z)^2) * ∑ z,p z * (y z)^2:=
  sum_sq_le_sum_mul_sum_of_pointwise Finset.univ p _ _ _
    (fun z _ => hp z) (fun z _ => mul_nonneg (hx z) (hy z))
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [mul_pow])
private theorem weightedCS_le_units {Z:Type*} [Fintype Z] (p x y:Z → ℝ)
    (hp:∀z,0 ≤ p z) (hx:∀z,0 ≤ x z) (hy:∀z,0 ≤ y z)
    (hxx:∑ z,p z * (x z)^2 ≤ 1) (hyy:∑ z,p z * (y z)^2 ≤ 1):
    ∑ z,p z * (x z*y z) ≤ 1:= by
  have h:= (weightedCS p x y hp hx hy).trans (mul_le_mul hxx hyy
    (Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)) (by norm_num))
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using h)
lemma finite_highAmplitude_tail {Z:Type*} [Fintype Z] (p R V:Z → ℝ)
    (hp:∀z,0 ≤ p z) (hR:∀z,0 ≤ R z) (hV:∀z,0 ≤ V z)
    (hRR:∑ z,p z * (R z)^2 ≤ 1) (hVV:∑ z,p z * (V z)^4 ≤ 1)
    (a:ℝ) (ha:0 < a):
    (∑ z,if 1/a^2 < R z then p z * (V z * R z) else 0) ≤ a:= by
  let q (z:Z):= if 1/a^2 < R z then p z else 0
  have hq (z:Z):0 ≤ q z:= by dsimp [q]; split <;> first | exact hp z | exact le_rfl
  have hql (z:Z):q z ≤ p z:= by dsimp [q]; split <;> first | exact le_rfl | exact hp z
  have hqR:∑ z,q z * (R z)^2 ≤ 1:=
    (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hql z) (sq_nonneg _)).trans hRR
  have hqV:∑ z,q z * (V z)^4 ≤ 1:=
    (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hql z) (by positivity)).trans hVV
  have hmark (z:Z):q z ≤ a^4 * (q z * (R z)^2):= by
    by_cases hz:1/a^2 < R z
    · have hh:1 ≤ a^2 * R z:= by
        have h:= (div_lt_iff₀ (sq_pos_of_pos ha)).mp hz
        linarith
      have hs:= pow_le_pow_left₀ zero_le_one hh 2
      have ht:1 ≤ a^4 * (R z)^2:= by nlinarith only [hs]
      nlinarith only [mul_le_mul_of_nonneg_left ht (hq z)]
    · dsimp [q]; rw [if_neg hz,zero_mul,mul_zero]
  have hmass:∑ z,q z ≤ a^4:= by
    calc
      _ ≤ ∑ z,a^4 * (q z * (R z)^2):= Finset.sum_le_sum fun z _ => hmark z
      _ ≤ _:= by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) hqR
  have hqV2:∑ z,q z * (V z)^2 ≤ a^2:= by
    apply le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg a)
    calc
      _ ≤ (∑ z,q z * ((V z)^2)^2) * ∑ z,q z * (1:ℝ)^2:= by
        simpa using weightedCS q (fun z => (V z)^2) (fun _ => 1) hq (fun _ => sq_nonneg _)
          (fun _ => zero_le_one)
      _ ≤ _:= by
        simp only [← pow_mul,one_pow,mul_one]
        exact (mul_le_mul hqV hmass (Finset.sum_nonneg fun z _ => hq z) zero_le_one).trans_eq
          (by ring)
  have hf:(∑ z,q z * (V z * R z)) ≤ a:= by
    apply le_of_pow_le_pow_left₀ two_ne_zero ha.le
    exact (weightedCS q V R hq hV hR).trans
      ((mul_le_mul hqV2 hqR
        (Finset.sum_nonneg fun z _ => mul_nonneg (hq z) (sq_nonneg _)) (sq_nonneg _)).trans_eq
          (by ring))
  convert hf using 1
  apply Finset.sum_congr rfl
  intro z _
  simp [q,ite_mul]
lemma finite_logGaussian_smoothing_error {Z:Type*} [Fintype Z]
    (p R:Z → ℝ) (F:Z → ℂ) (δ:ℝ) (hδ:0 < δ) (hδ1:δ ≤ 1)
    (hp:∀z,0 ≤ p z) (hp1:∑ z,p z = 1) (hr:∀z,0 ≤ R z)
    (hR2:∑ z,p z * (R z)^2 ≤ 1) (hF4:∑ z,p z * ‖F z‖^4 ≤ 1):
    let D:= 2 * Real.log (8/δ)
    let η:= δ / (4 * D^2)
    ‖(∑ z,(p z:ℂ) * F z * (R z:ℂ)) -
      ∑ z,(p z:ℂ) * F z * (R z:ℂ) *
        (Real.exp (-η * (Real.log (R z))^2):ℂ)‖ ≤ δ/2:= by
  classical
  dsimp only
  let a:= δ/8
  let D:= 2 * Real.log (8/δ)
  let η:= δ / (4 * D^2)
  let Δ (z:Z):= 1 - Real.exp (-η * (Real.log (R z))^2)
  have ha:0 < a:= by dsimp [a]; positivity
  have ha1:a ≤ 1:= by dsimp [a]; linarith
  have ha2:a^2 ≤ a:= by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hD:0 < D:= by
    have hlog:0 < Real.log (8/δ):= Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith))
    dsimp [D]
    linarith
  have hη:0 < η:= by dsimp [η]; positivity
  have hηD:η * D^2 = δ/4:= by
    dsimp [η]
    field_simp
  have hDhi:Real.exp D = 1/a^2:= by
    dsimp [D,a]
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity:0 < 8/δ)]
    field_simp
  have hDlo:Real.exp (-D) = a^2:= by
    rw [Real.exp_neg,hDhi]
    simp
  have hlow (z:Z):0 ≤ Δ z:= by
    have hh:Real.exp (-η * (Real.log (R z))^2) ≤ 1:=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sq_nonneg _))
    dsimp [Δ]
    linarith
  have hu (z:Z):Δ z ≤ 1:= by
    dsimp [Δ]
    linarith [Real.exp_pos (-η * (Real.log (R z))^2)]
  have hpoint (z:Z):R z * Δ z ≤ a^2 + (δ/4) * R z +
      (if 1/a^2 < R z then R z else 0):= by
    by_cases hhigh:1/a^2 < R z
    · rw [if_pos hhigh]
      have h:= mul_le_mul_of_nonneg_left (hu z) (hr z)
      linarith [sq_nonneg a,mul_nonneg (show 0 ≤ δ/4 by positivity) (hr z)]
    rw [if_neg hhigh,add_zero]
    by_cases hsmall:R z < a^2
    · have h:= mul_le_mul_of_nonneg_left (hu z) (hr z)
      linarith [mul_nonneg (show 0 ≤ δ/4 by positivity) (hr z)]
    have hrpos:0 < R z:= (sq_pos_of_pos ha).trans_le (le_of_not_gt hsmall)
    have hl:-D ≤ Real.log (R z):= by
      apply (Real.le_log_iff_exp_le hrpos).2
      rw [hDlo]; exact le_of_not_gt hsmall
    have hh:Real.log (R z) ≤ D:= by
      apply (Real.log_le_iff_le_exp hrpos).2
      rw [hDhi]; exact le_of_not_gt hhigh
    have hs:(Real.log (R z))^2 ≤ D^2:=
      by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hD.le).2 (abs_le.mpr ⟨hl,hh⟩)
    have hΔ:Δ z ≤ δ/4:= by
      have hlin:= Real.add_one_le_exp (-η*(Real.log (R z))^2)
      have hmul:= mul_le_mul_of_nonneg_left hs hη.le
      rw [hηD] at hmul
      dsimp [Δ]
      linarith
    have h:= mul_le_mul_of_nonneg_left hΔ (hr z)
    linarith [sq_nonneg a]
  have hV2:∑ z,p z * ‖F z‖^2 ≤ 1:= by
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
    have h:= weightedCS p (fun z => ‖F z‖^2) (fun _ => 1) hp (fun _ => sq_nonneg _)
      (fun _ => zero_le_one)
    simp only [mul_one,one_pow,← pow_mul,hp1] at h
    exact h.trans (by simpa only [one_pow] using hF4)
  have hV:∑ z,p z * ‖F z‖ ≤ 1:= by
    simpa using weightedCS_le_units p (fun z => ‖F z‖) (fun _ => 1) hp (fun _ => norm_nonneg _)
      (fun _ => zero_le_one) hV2 (by simpa using hp1.le)
  have hVR:∑ z,p z * (‖F z‖ * R z) ≤ 1:=
    weightedCS_le_units p _ R hp (fun _ => norm_nonneg _) hr hV2 hR2
  have hhigh:= finite_highAmplitude_tail p R (fun z => ‖F z‖) hp hr (fun _ => norm_nonneg _)
    hR2 hF4 a ha
  have hsum:(∑ z,p z * (‖F z‖ * (R z * Δ z))) ≤
      a^2 * (∑ z,p z * ‖F z‖) + (δ/4) * (∑ z,p z * (‖F z‖ * R z)) +
        ∑ z,if 1/a^2 < R z then p z * (‖F z‖ * R z) else 0:= by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have h:= mul_le_mul_of_nonneg_left (hpoint z) (mul_nonneg (hp z) (norm_nonneg (F z)))
    by_cases hh:1/a^2 < R z
    · rw [if_pos hh] at h ⊢
      nlinarith only [h]
    · rw [if_neg hh] at h ⊢
      nlinarith only [h]
  calc
    _ = ‖∑ z,(p z:ℂ) * F z * (((R z * Δ z):ℝ):ℂ)‖:= by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp [Δ]
      simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    _ ≤ ∑ z,p z * (‖F z‖ * (R z * Δ z)):= by
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro z _
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp z),
        abs_of_nonneg (hr z),abs_of_nonneg (hlow z)]
      ring
    _ ≤ a^2 + δ/4 + a:= by
      have h₁:= mul_le_of_le_one_right (sq_nonneg a) hV
      have h₂:= mul_le_of_le_one_right (show 0 ≤ δ/4 by positivity) hVR
      linarith
    _ ≤ δ/2:= by dsimp [a] at *; linarith
end Green17
end
section
open scoped BigOperators NNReal
namespace Green17
def gaussianProductUpgradeBound (δ:ℝ):ℝ:=
  δ / (4 * Real.exp (1 / (4 * (δ / (4 * (2 * Real.log (8/δ))^2)))))
lemma gaussianProductUpgradeBound_pos {δ:ℝ} (hδ:0 < δ):
    0 < gaussianProductUpgradeBound δ:= by
  unfold gaussianProductUpgradeBound
  positivity
private noncomputable def phasePol (z:ℂ):ℂ:= if z = 0 then 1 else z / (‖z‖:ℂ)
private theorem phasePol_norm (z:ℂ):‖phasePol z‖ = 1:= by
  classical
  unfold phasePol
  by_cases h:z = 0
  · simp [h]
  · rw [if_neg h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
private theorem phasePol_mul_norm (z:ℂ):phasePol z * (‖z‖:ℂ) = z:= by
  classical
  unfold phasePol
  by_cases h:z = 0
  · simp [h]
  · rw [if_neg h,div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h))]
lemma gaussianUnitProductUpgrade {I S:Type*}
    [Fintype I] [Fintype S] [DecidableEq I]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (P:I → S → ℂ)
    (δ:ℝ) (hδ:0 < δ) (hδ1:δ ≤ 1)
    (hw:∀i a,0 ≤ w i a) (hw1:∀i,∑ a,w i a = 1)
    (hf:∑ x:I → S,(∏ i,w i (x i)) * ‖f x‖^4 ≤ 1)
    (hP:∀i,∑ a,w i a * ‖P i a‖^2 ≤ 1)
    (h:δ ≤ ‖phaseProductTest (fun x => ((∏ i,w i (x i):ℝ):ℂ) * f x) P‖):
∃q:I → S → ℂ,(∀i a,‖q i a‖ = 1) ∧
      gaussianProductUpgradeBound δ ≤
        ‖phaseProductTest (fun x => ((∏ i,w i (x i):ℝ):ℂ) * f x) q‖:= by
  classical
  let p (x:I → S):= ∏ i,w i (x i)
  let r (i:I) (a:S):= ‖P i a‖
  let u (i:I) (a:S):= phasePol (P i a)
  let R (x:I → S):= ∏ i,r i (x i)
  let F (x:I → S):= f x * ∏ i,u i (x i)
  let D:= 2 * Real.log (8/δ)
  let eta:= δ / (4 * D^2)
  have hD:0 < D:= by
    dsimp [D]
    exact mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ hδ).2 (by linarith)))
  have heta:0 < eta:= by dsimp [eta]; positivity
  let η:ℝ≥0:= ⟨eta,heta.le⟩
  have hp (x:I → S):0 ≤ p x:= Finset.prod_nonneg fun i _ => hw i _
  have hp1:∑ x,p x = 1:= by
    dsimp [p]
    have he:= Finset.prod_univ_sum (fun _:I => (Finset.univ:Finset S)) w
    simpa [hw1] using he.symm
  have hr (x:I → S):0 ≤ R x:= Finset.prod_nonneg fun i _ => norm_nonneg _
  have hF (x:I → S):‖F x‖ = ‖f x‖:= by
    simp [F,u,norm_prod,phasePol_norm]
  have hF4:∑ x,p x * ‖F x‖^4 ≤ 1:= by simpa only [hF] using hf
  have hR2:∑ x,p x * (R x)^2 ≤ 1:= by
    have hpoint (x:I → S):p x * (R x)^2 = ∏ i,w i (x i) * ‖P i (x i)‖^2:= by
      simp only [p,R,r,Finset.prod_pow,Finset.prod_mul_distrib]
    simp only [hpoint]
    have he:= Finset.prod_univ_sum (fun _:I => (Finset.univ:Finset S))
      (fun i a => w i a * ‖P i a‖^2)
    simp only [Fintype.piFinset_univ] at he
    rw [← he]
    exact Finset.prod_le_one (fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw i a) (sq_nonneg _))
      (fun i _ => hP i)
  have hpolar (x:I → S):(p x:ℂ) * F x * (R x:ℂ) =
      ((p x:ℝ):ℂ) * f x * ∏ i,P i (x i):= by
    change (p x:ℂ) * (f x * ∏ i,u i (x i)) * ((∏ i,r i (x i):ℝ):ℂ) = _
    have hh:(∏ i,u i (x i)) * ((∏ i,r i (x i):ℝ):ℂ) = ∏ i,P i (x i):= by
      rw [Complex.ofReal_prod,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => phasePol_mul_norm _)
    simp only [mul_assoc,hh]
  have hbig:δ ≤ ‖∑ x,(p x:ℂ) * F x * (R x:ℂ)‖:= by
    simpa only [hpolar,phaseProductTest,p] using h
  have herr:= finite_logGaussian_smoothing_error p R F δ hδ hδ1 hp hp1 hr hR2 hF4
  let sm:= ∑ x,(p x:ℂ) * F x * (R x:ℂ) *
    (Real.exp (-eta*(Real.log (R x))^2):ℂ)
  have hsm:δ/2 ≤ ‖sm‖:= by
    have htri:= norm_add_le ((∑ x,(p x:ℂ) * F x * (R x:ℂ)) - sm) sm
    rw [sub_add_cancel] at htri
    change ‖(∑ x,(p x:ℂ) * F x * (R x:ℂ)) - sm‖ ≤ δ/2 at herr
    linarith
  let c (x:I → S):= if 0 < R x then (p x:ℂ) * F x else 0
  have hrewrite:(∑ x,c x *
    ((Real.exp (Real.log (R x)) * Real.exp (-(η:ℝ)*(Real.log (R x))^2):ℝ):ℂ)) = sm:= by
    unfold sm
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx:0 < R x
    · simp only [c,if_pos hx,Real.exp_log hx,Complex.ofReal_mul]
      change (p x:ℂ) * F x * ((R x:ℂ) * (Real.exp (-eta*(Real.log (R x))^2):ℂ)) =
        (p x:ℂ) * F x * (R x:ℂ) * _
      ring
    · have hz:R x = 0:= le_antisymm (le_of_not_gt hx) (hr x)
      simp [c,hz]
  have hK:0 < Real.exp (1/(4*(η:ℝ))):= Real.exp_pos _
  have hbound:gaussianProductUpgradeBound δ * Real.exp (1/(4*(η:ℝ))) = δ/4:= by
    change (δ / (4 * Real.exp (1/(4*eta)))) * Real.exp (1/(4*eta)) = δ/4
    field_simp [hK.ne']
  obtain ⟨θ,hθ⟩:= exists_frequency_of_logGaussian_gt η heta c (fun x => Real.log (R x))
    (gaussianProductUpgradeBound δ) (by rw [hbound,hrewrite]; linarith)
  let g (i:I) (a:S):= if 0 < r i a then u i a * smoothPhase (Real.log (r i a)) θ else 0
  have hg (i:I) (a:S):g i a = 0 ∨ ‖g i a‖ = 1:= by
    unfold g
    split
    · right; simp [u,phasePol_norm,smoothPhase_norm]
    · exact Or.inl rfl
  have htest:phaseProductTest (fun x => (p x:ℂ) * f x) g =
      ∑ x,c x * smoothPhase (Real.log (R x)) θ:= by
    unfold phaseProductTest
    apply Finset.sum_congr rfl
    intro x _
    change (p x:ℂ) * f x *
      (∏ i,if 0 < r i (x i) then u i (x i) * smoothPhase (Real.log (r i (x i))) θ else 0) = _
    rw [prod_logGaussianPhase (fun i => r i (x i)) (fun i => u i (x i)) (fun _ => norm_nonneg _) θ]
    change (p x:ℂ) * f x *
      (if 0 < R x then (∏ i,u i (x i)) * smoothPhase (Real.log (R x)) θ else 0) = _
    by_cases hx:0 < R x
    · simp only [c,if_pos hx,F]
      ring
    · simp [c,hx]
  obtain ⟨q,hq,_,hql⟩:= phaseProductTest_fill_zeros (fun x => (p x:ℂ) * f x) g hg
  rw [htest] at hql
  exact ⟨q,hq,hθ.le.trans hql⟩
end Green17
end
section
namespace Green17
open Classical
def hasWordUnitPhaseOverlap {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (δ:ℝ):Prop:=
∃q:I → S → ℂ,(∀i x,‖q i x‖ = 1) ∧
    δ ≤ ‖wInner (fun z:I → S => ∏ i,w i (z i)) f (prodTest q)‖
private theorem phaseProductTest_conj {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (P:I → S → ℂ):
    phaseProductTest (fun x => ((∏ i,w i (x i):ℝ):ℂ)*f x) (fun i a => star (P i a)) =
      wInner (fun z:I → S => ∏ i,w i (z i)) f (prodTest P):= by
  simp only [phaseProductTest,wInner,prodTest,star_prod,mul_assoc]
lemma hasWordUnitPhaseOverlap_of_productOverlap {I S:Type*} [Fintype I]
    [DecidableEq I] [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (hw:∀i x,0 ≤ w i x) (hw1:∀i,∑ x,w i x = 1)
    (hf:∀x,‖f x‖ ≤ 1) (d:ℝ) (hd:0 < d) (h:hasProductOverlap w f d):
    hasWordUnitPhaseOverlap w f (gaussianProductUpgradeBound (min d 1)):= by
  obtain ⟨P,hP,hPcor⟩:= h
  have hF4:∑ x:I → S,(∏ i,w i (x i)) * ‖f x‖^4 ≤ 1:= by
    calc
      _ ≤ ∑ x:I → S,∏ i,w i (x i):= by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hw i (x i))
          (pow_le_one₀ (norm_nonneg _) (hf x))
      _ = _:= wordProductMass_total w hw1
  obtain ⟨q,hq,hqcor⟩:= gaussianUnitProductUpgrade w f (fun i a => star (P i a))
    (min d 1) (lt_min hd zero_lt_one) (min_le_right _ _) hw hw1 hF4
    (fun i => by simpa only [norm_star] using (hP i).le)
    ((min_le_left _ _).trans (by simpa only [phaseProductTest_conj] using hPcor))
  refine ⟨fun i a => star (q i a),fun i a => by rw [norm_star,hq],?_⟩
  rw [← phaseProductTest_conj]
  simpa only [star_star] using hqcor
lemma ternary_correlation_unitPhaseWitness_of_swapInverse
    (hinv:∀q:ℝ,0 < q → SwapBandInverse q)
    (ε:ℝ) (hε:0 < ε):
∃l d μ:ℝ,0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
∀{I:Type} [Fintype I] [DecidableEq I] (f g h:(I → Sym3) → ℂ),
        (∀x,‖f x‖ ≤ 1) → (∀x,‖g x‖ ≤ 1) → (∀x,‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b:Restriction I Sym3,
          if hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then restrictionMass l symUniform b else 0:= by
  obtain ⟨l,d,μ,hl,hl1,hd,hμ,H⟩:= ternary_correlation_productWitness_of_swapInverse hinv ε hε
  refine ⟨l,gaussianProductUpgradeBound (min d 1),μ,hl,hl1,
    gaussianProductUpgradeBound_pos (lt_min hd zero_lt_one),hμ,?_⟩
  intro I _ _ f g h hf hg hh hcor
  apply (H f g h hf hg hh hcor).trans
  apply Finset.sum_le_sum
  intro b _
  by_cases hx:hasProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
  · have hu:hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2)
        (gaussianProductUpgradeBound (min d 1)):=
      hasWordUnitPhaseOverlap_of_productOverlap symUniform _
        symUniform_nonneg (fun _ => by simp [symUniform,Sym3]) (fun _ => hf _) d hd hx
    rw [if_pos hx,if_pos hu]
  · rw [if_neg hx]
    split
    · exact restrictionMass_nonneg l hl.le hl1.le symUniform symUniform_nonneg b
    · rfl
end Green17
end
section
namespace Green17
def blockTailOption {I S:Type*} [DecidableEq I] (m:Finset I)
    (a:{i:I // i ∉ m} → S) (b:↥m → Option S):I → Option S:=
  fun i => if h:i ∈ m then b ⟨i,h⟩ else some (a ⟨i,h⟩)
lemma blockTailOption_isNone {I S:Type*} [DecidableEq I] (m:Finset I)
    (a:{i:I // i ∉ m} → S) (b:↥m → Option S) (i:I):
    (blockTailOption m a b i).isNone = true ↔∃h:i ∈ m,(b ⟨i,h⟩).isNone = true:= by
  by_cases h:i ∈ m <;> simp [blockTailOption,h]
def blockTailEquiv {I S:Type*} [DecidableEq I] (m:Finset I)
    (a:{i:I // i ∉ m} → S) (b:↥m → Option S):
    HalfActive b ≃ HalfActive (blockTailOption m a b) where
  toFun i:= ⟨i.val.val,(blockTailOption_isNone m a b i.val.val).2 ⟨i.val.property,i.property⟩⟩
  invFun i:= ⟨⟨i.val,((blockTailOption_isNone m a b i.val).1 i.property).choose⟩,
    ((blockTailOption_isNone m a b i.val).1 i.property).choose_spec⟩
  left_inv _:= rfl
  right_inv _:= rfl
lemma halfActiveSlice_blockTail {I S:Type*} [DecidableEq I]
    (m:Finset I) (a:{i:I // i ∉ m} → S) (b:↥m → Option S)
    (f:(I → S) → ℂ) (x:HalfActive (blockTailOption m a b) → S):
    halfActiveSlice b (sliceMask m a f) ((wordReindex (blockTailEquiv m a b)).symm x) =
      halfActiveSlice (blockTailOption m a b) f x:= by
  unfold halfActiveSlice maskSlice sliceMask
  apply congrArg f
  funext i
  change (if h:i ∈ m then _ else a ⟨i,h⟩) =
    if h:(blockTailOption m a b i).isNone = true then x ⟨i,h⟩ else _
  by_cases hi:i ∈ m
  · rw [dif_pos hi]
    let j:↥m:= ⟨i,hi⟩
    have hV:blockTailOption m a b i = b j:= by simp [blockTailOption,hi,j]
    change (if h:(b j).isNone = true then _ else _) = _
    by_cases hj:(b j).isNone = true
    · have hP:(blockTailOption m a b i).isNone = true:= by rwa [hV]
      rw [dif_pos hj,dif_pos hP]
      rfl
    · have hP:¬(blockTailOption m a b i).isNone = true:= by rwa [hV]
      rw [dif_neg hj,dif_neg hP]
      cases hs:b j with
      | none => exact (hj (by simp [hs])).elim
      | some z =>
        exact (optionOutsideLetter_of_some hj hs).trans
          (optionOutsideLetter_of_some hP (hV.trans hs)).symm
  · have hv:blockTailOption m a b i = some (a ⟨i,hi⟩):= by simp [blockTailOption,hi]
    have hP:¬(blockTailOption m a b i).isNone = true:= by simp [hv]
    rw [dif_neg hi,dif_neg hP]
    exact (optionOutsideLetter_of_some hP hv).symm
lemma optionWordOverlapSq_blockTail {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (m:Finset I) (a:{i:I // i ∉ m} → S) (b:↥m → Option S):
    optionWordOverlapSq w f (blockTailOption m a b) =
      optionWordOverlapSq (fun i:↥m => w i.val) (sliceMask m a f) b:= by
  let e:= blockTailEquiv m a b
  have hr (x:HalfActive (blockTailOption m a b) → S):= halfActiveSlice_blockTail m a b f x
  unfold optionWordOverlapSq
  rw [← funext hr]
  exact productOverlapSq_reindex e (fun i => w i.val.val) (halfActiveSlice b (sliceMask m a f))
end Green17
end
section
namespace Green17
open Classical
lemma productWord_sum_split {I A:Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (m:Finset I) (w:I → A → ℝ) (F:(I → A) → ℝ):
    (∑ z:I → A,(∏ i,w i (z i)) * F z) =
      ∑ a:{i:I // i ∉ m} → A,(∏ i,w i.val (a i)) *
        ∑ b:↥m → A,(∏ i,w i.val (b i)) * F ((maskWords m).symm (b,a)):= by
  let H (p:({i:I // i ∉ m} → A) × (↥m → A)):=
    ((∏ i,w i.val (p.1 i)) * (∏ i,w i.val (p.2 i))) * F ((maskWords m).symm (p.2,p.1))
  calc
    _ = ∑ p,H p:= by
      apply Fintype.sum_equiv ((maskWords m).trans (Equiv.prodComm _ _))
      intro z
      change _ = ((∏ i:{i:I // i ∉ m},w i.val ((maskWords m z).2 i)) *
        (∏ i:↥m,w i.val ((maskWords m z).1 i))) *
          F ((maskWords m).symm ((maskWords m z).1,(maskWords m z).2))
      have hz:((maskWords m z).1,(maskWords m z).2) = maskWords m z:= rfl
      rw [hz,Equiv.symm_apply_apply,mul_comm (∏ i:{i:I // i ∉ m},_),
        maskWords_product_weight m w z]
    _ = _:= by
      rw [Fintype.sum_prod_type]
      simp only [H,Finset.mul_sum,mul_assoc]
def biasedSymbolMass {S:Type*} (w:S → ℝ) (p:ℝ)
    (a:Bool × S):ℝ:= (if a.1 then p else 1-p)*w a.2
def symbolOption {S:Type*} (a:Bool × S):Option S:=
  if a.1 then none else some a.2
lemma biasedSymbolMass_total {S:Type*} [Fintype S]
    (w:S → ℝ) (p:ℝ) (h1:∑ x,w x = 1):∑ b,biasedSymbolMass w p b = 1:= by
  simp [biasedSymbolMass,Fintype.sum_prod_type,← Finset.mul_sum,h1]
lemma biasedSymbolMass_letter {S:Type*} [Fintype S] [DecidableEq S]
    (w:S → ℝ) (p:ℝ) (x:S):
    (∑ b:Bool × S,if b.2 = x then biasedSymbolMass w p b else 0) = w x:= by
  simp [biasedSymbolMass,Fintype.sum_prod_type]
  ring
lemma biasedSymbolMass_option {S:Type*} [Fintype S] [DecidableEq S]
    (w:S → ℝ) (p:ℝ) (h1:∑ x,w x = 1) (a:Option S):
    (∑ b:Bool × S,if symbolOption b = a then biasedSymbolMass w p b else 0) =
      outMass w p a:= by
  cases a <;> simp [biasedSymbolMass,symbolOption,Fintype.sum_prod_type,outMass,
    ← Finset.mul_sum,h1]
def blockOptionOfSymbols {I S:Type*} [DecidableEq I] (m:Finset I)
    (z:I → Bool × S):I → Option S:=
  fun i => if i ∈ m then symbolOption (z i) else some (z i).2
lemma blockOptionOfSymbols_maskWords {I S:Type*} [DecidableEq I] (m:Finset I)
    (a:{i:I // i ∉ m} → Bool × S) (b:↥m → Bool × S):
    blockOptionOfSymbols m ((maskWords m).symm (b,a)) =
      blockTailOption m (fun i => (a i).2) (fun i => symbolOption (b i)):= by
  funext i
  by_cases hi:i ∈ m <;> simp [blockOptionOfSymbols,blockTailOption,maskWords,hi]
lemma blockTail_symbols_expectation {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (m:Finset I) (w:I → S → ℝ) (p:ℝ) (h1:∀i,∑ x,w i x = 1)
    (F:(I → Option S) → ℝ):
    (∑ z:I → Bool × S,(∏ i,biasedSymbolMass (w i) p (z i)) * F (blockOptionOfSymbols m z)) =
      ∑ a:{i:I // i ∉ m} → S,outsideWeight m w a *
        ∑ b:↥m → Option S,(∏ i,outMass (w i.val) p (b i)) *
          F (blockTailOption m a b):= by
  rw [productWord_sum_split m (fun i => biasedSymbolMass (w i) p) (fun z => F (blockOptionOfSymbols m z))]
  simp_rw [blockOptionOfSymbols_maskWords]
  have hInside (a:{i:I // i ∉ m} → S):
      (∑ b:↥m → Bool × S,(∏ i,biasedSymbolMass (w i.val) p (b i)) *
        F (blockTailOption m a (fun i => symbolOption (b i)))) =
        ∑ b:↥m → Option S,(∏ i,outMass (w i.val) p (b i)) * F (blockTailOption m a b):= by
    rw [productWord_sum_pushforward (fun _:↥m => symbolOption)
      (fun i => biasedSymbolMass (w i.val) p) (fun b => F (blockTailOption m a b))]
    simp only [biasedSymbolMass_option _ _ (h1 _)]
  simp_rw [hInside]
  rw [productWord_sum_pushforward (fun (_:{i:I // i ∉ m}) (a:Bool × S) => a.2)
    (fun i => biasedSymbolMass (w i.val) p) (fun a =>
      ∑ b:↥m → Option S,(∏ i,outMass (w i.val) p (b i)) * F (blockTailOption m a b))]
  simp only [biasedSymbolMass_letter,outsideWeight]
lemma blockTail_symbols_expectedOverlap {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ)
    (p:ℝ) (h1:∀i,∑ x,w i x = 1):
    (∑ z:I → Bool × S,(∏ i,biasedSymbolMass (w i) p (z i)) *
      optionWordOverlapSq w f (blockOptionOfSymbols m z)) =
      ∑ a:{i:I // i ∉ m} → S,outsideWeight m w a *
        maskOverlapSq p (fun i:↥m => w i.val) (sliceMask m a f):= by
  rw [blockTail_symbols_expectation m w p h1 (optionWordOverlapSq w f)]
  simp_rw [optionWordOverlapSq_blockTail,maskOverlapSq_eq_optionSum]
end Green17
end
section
namespace Green17
lemma coloredTail_active_outcome {I S:Type*} [DecidableEq I]
    (o:I → Option S) (m:Finset (HalfActive o)) (color:I → Bool) (side:Bool)
    (hcolor:∀i:HalfActive o,i ∈ m ↔ color i.val = side)
    (z:I → Bool × S):
    (fun i => coloredTailApply side (o i) (color i,z i)) =
      optionMerge o (fun i => if color i = side then symbolOption (z i) else some (z i).2):= by
  funext i
  cases ho:o i with
  | some r => simp [coloredTailApply,optionMerge,ho]
  | none =>
    by_cases hc:color i = side <;> cases hb:(z i).1 <;>
      simp [coloredTailApply,optionMerge,symbolOption,ho,hc,hb]
lemma coloredTail_expectedOverlapSq {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (o:I → Option S) (m:Finset (HalfActive o)) (color:I → Bool) (side:Bool)
    (hcolor:∀i:HalfActive o,i ∈ m ↔ color i.val = side)
    (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ) (h1:∀i,∑ x,w i x = 1):
    let v (i:HalfActive o):= w i.val
    let g:= halfActiveSlice o f
    (∑ z:I → Bool × S,(∏ i,biasedSymbolMass (w i) p (z i)) *
      optionWordOverlapSq w f (fun i => coloredTailApply side (o i) (color i,z i))) =
      ∑ a:{i:HalfActive o // i ∉ m} → S,outsideWeight m v a *
        maskOverlapSq p (fun i:↥m => v i.val) (sliceMask m a g):= by
  dsimp only
  let v (i:HalfActive o):= w i.val
  let g:= halfActiveSlice o f
  have hloc (z:I → Bool × S):
      optionTailOnActive o (fun i => if color i = side then symbolOption (z i) else some (z i).2) =
      blockOptionOfSymbols m (fun i => z i.val):= by
    funext i
    change (if color i.val = side then symbolOption (z i.val) else some (z i.val).2) =
      (if i ∈ m then symbolOption (z i.val) else some (z i.val).2)
    by_cases h:i ∈ m
    · simp [h,(hcolor i).1 h]
    · have hc:color i.val ≠ side:= fun e => h ((hcolor i).2 e)
      simp [h,hc]
  simp_rw [coloredTail_active_outcome o m color side hcolor,optionWordOverlapSq_merge,hloc]
  rw [productWord_sum_marginal (fun i => (o i).isNone = true) (fun i => biasedSymbolMass (w i) p)
    (fun i => biasedSymbolMass_total (w i) p (h1 i))
    (fun z => optionWordOverlapSq v g (blockOptionOfSymbols m z))]
  exact blockTail_symbols_expectedOverlap m v g p (fun i => h1 i.val)
end Green17
end
section
namespace Green17
lemma productOverlapSq_probe_freeze {A J S:Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    (u:A → ℝ) (v:J → S → ℝ)
    (F:A → (J → S) → ℂ) (H:(J → S) → ℂ)
    (g:A → ℂ) (c:ℂ)
    (hu:∀x,0 ≤ u x) (hv:∀j a,0 ≤ v j a) (hv₁:∀j,∑ a,v j a = 1)
    (hg:(∑ x,u x * ‖g x‖^2) = 1)
    (h:∀P:(J → S) → ℂ,
      wInner (fun z:A × (J → S) => u z.1 * ∏ j,v j (z.2 j))
        (fun z => F z.1 z.2) (fun z => g z.1 * P z.2) =
      c * wInner (fun y:J → S => ∏ j,v j (y j)) H P):
    productOverlapSq v H * ‖c‖^2 ≤ ∑ x,u x * productOverlapSq v (F x):= by
  by_cases hc:c = 0
  · simp only [hc,norm_zero,zero_pow (by decide:2 ≠ 0),mul_zero]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hu x) (productOverlapSq_nonneg _ _ hv hv₁)
  · have hc₂:0 < ‖c‖^2:= pow_pos (norm_pos_iff.mpr hc) _
    apply (le_div_iff₀ hc₂).mp
    unfold productOverlapSq at ⊢
    apply csSup_le
    · exact ⟨_,fun _ _ => 1,productOverlapSq_factor_one v hv₁,rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      apply (le_div_iff₀ hc₂).mpr
      let w (y:J → S):= ∏ j,v j (y j)
      let G (x:A):= wInner w (F x) (prodTest q)
      have hG:wInner u G g =
          c * wInner w H (prodTest q):= by
        rw [← wInner_rect_right u w F g (prodTest q)]
        exact h _
      have hb:= wInner_norm_sq_le_weightedSq u G g hu
      rw [hG,hg,mul_one,norm_mul,mul_pow,mul_comm] at hb
      refine hb.trans ?_
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (productOverlapSq_test_le v (F x) hv q hq) (hu x)
end Green17
end
section
namespace Green17
lemma columnProbe_rect_inner {A D:Type*} [Fintype A] [Fintype D]
    (u:A → ℝ) (v:D → ℝ) (F:A → D → ℂ) (G:A → ℂ) (P:D → ℂ):
    wInner (fun z:A × D => u z.1 * v z.2)
      (fun z => F z.1 z.2) (fun z => G z.1 * P z.2) =
      wInner v (fun y => wInner u (fun x => F x y) G) P:= by
  rw [wInner_rect_right]
  unfold wInner
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma boostedFactor_freeze_slice {A J S:Type*} [Fintype A] [Fintype J]
    [DecidableEq J] [Fintype S] (u:A → ℝ) (v:J → S → ℝ)
    (F:A → (J → S) → ℂ) (H:(J → S) → ℂ) (G:A → ℂ) (d:ℂ)
    (hu:∀x,0 ≤ u x) (hv:∀i a,0 ≤ v i a) (h1:∀i,∑ a,v i a = 1)
    (hG:∑ x,u x*‖G x‖^2 = 1)
    (hcol:∀y,wInner u (fun x => F x y) G = d*H y)
    (p:J → Prop) [DecidablePred p] (z:{i:J // ¬p i} → S):
    productOverlapSq (fun i:{i:J // p i} => v i.val) (maskSlice p H z) * ‖d‖^2 ≤
      ∑ x,u x * productOverlapSq (fun i:{i:J // p i} => v i.val) (maskSlice p (F x) z):= by
  apply productOverlapSq_probe_freeze u (fun i:{i:J // p i} => v i.val)
    (fun x => maskSlice p (F x) z) (maskSlice p H z) G d hu (fun i => hv i.val)
    (fun i => h1 i.val) hG
  intro P
  rw [columnProbe_rect_inner u (fun y:{i:J // p i} → S => ∏ j,v j.val (y j))
    (fun x => maskSlice p (F x) z) G P]
  have h (y:{i:J // p i} → S):
      wInner u (fun x => maskSlice p (F x) z y) G = d*maskSlice p H z y:=
    hcol (fun i => if hp:p i then y ⟨i,hp⟩ else z ⟨i,hp⟩)
  simp_rw [h]
  exact wInner_scale_left _ _ _ _
end Green17
end
section
namespace Green17
lemma blockProbe_bernoulli_overlap {A J S:Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    (u:A → ℝ) (v:J → S → ℝ) (F:A → (J → S) → ℂ) (H:(J → S) → ℂ)
    (G:A → ℂ) (d:ℂ) (p:ℝ) (hp:0 ≤ p) (hp₁:p ≤ 1)
    (hu:∀x,0 ≤ u x) (hv:∀i a,0 ≤ v i a) (h1:∀i,∑ a,v i a = 1)
    (hG:∑ x,u x*‖G x‖^2 = 1)
    (hcol:∀y,wInner u (fun x => F x y) G = d*H y):
    maskOverlapSq p v H * ‖d‖^2 ≤
      ∑ x,u x * maskOverlapSq p v (F x):= by
  simp_rw [maskOverlapSq_eq_restrictionSum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  let O (f:(J → S) → ℂ):= productOverlapSq
    (fun i:{i:J // r.1 i = true} => v i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  let m:= restrictionMass p v r
  have h:= mul_le_mul_of_nonneg_left
    (boostedFactor_freeze_slice u v F H G d hu hv h1 hG hcol (fun i => r.1 i = true) r.2)
    (restrictionMass_nonneg p hp hp₁ v hv r)
  change m*(O H*‖d‖^2) ≤ m*∑ x,u x*O (F x) at h
  change (m*O H)*‖d‖^2 ≤ ∑ x,u x*(m*O (F x))
  rw [Finset.mul_sum] at h
  rw [mul_assoc]
  refine h.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma blockProbe_bernoulli_overlap_right {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ)
    (H:(↥m → S) → ℂ) (G:({i:I // i ∉ m} → S) → ℂ)
    (d:ℂ) (p:ℝ) (hp:0 ≤ p) (hp₁:p ≤ 1)
    (hw:∀i x,0 ≤ w i x) (h1:∀i,∑ x,w i x = 1)
    (hG:∑ a,outsideWeight m w a * ‖G a‖^2 = 1)
    (hcol:∀b,wInner (outsideWeight m w)
      (fun a => f ((maskWords m).symm (b,a))) G = d*H b):
    maskOverlapSq p (fun i:↥m => w i.val) H * ‖d‖^2 ≤
      ∑ a,outsideWeight m w a *
        maskOverlapSq p (fun i:↥m => w i.val) (sliceMask m a f):=
  blockProbe_bernoulli_overlap (outsideWeight m w) (fun i:↥m => w i.val)
    (fun a => sliceMask m a f) H G d p hp hp₁
    (fun a => Finset.prod_nonneg fun i _ => hw i.val _) (fun i => hw i.val)
    (fun i => h1 i.val) hG hcol
end Green17
end
section
namespace Green17
def activeReindexEquiv {I J S:Type*} (e:I ≃ J) (o:I → Option S):
    HalfActive o ≃ HalfActive (wordReindex e o) where
  toFun x:= ⟨e x.val,by simpa only [wordReindex_apply,Equiv.symm_apply_apply] using x.property⟩
  invFun x:= ⟨e.symm x.val,x.property⟩
  left_inv x:= Subtype.ext (e.symm_apply_apply x.val)
  right_inv x:= Subtype.ext (e.apply_symm_apply x.val)
lemma halfActiveSlice_reindex {I J S:Type*} (e:I ≃ J) (o:I → Option S)
    (f:(I → S) → ℂ) (y:HalfActive (wordReindex e o) → S):
    halfActiveSlice (wordReindex e o) (fun x => f ((wordReindex e).symm x)) y =
      halfActiveSlice o f ((wordReindex (activeReindexEquiv e o)).symm y):= by
  unfold halfActiveSlice maskSlice
  apply congrArg f
  funext i
  let j:= e i
  have ho:wordReindex e o j = o i:= by simp [j]
  change (if hp:(wordReindex e o j).isNone = true then _ else _) =
    (if hq:(o i).isNone = true then _ else _)
  by_cases h0:(o i).isNone = true
  · have h1:(wordReindex e o j).isNone = true:= by rwa [ho]
    rw [dif_pos h0,dif_pos h1]
    rfl
  · have h1:¬(wordReindex e o j).isNone = true:= by rwa [ho]
    rw [dif_neg h0,dif_neg h1]
    have ha {a b:Option S} (h:a=b) (ha:¬a.isNone = true) (hb:¬b.isNone = true):
        optionOutsideLetter a ha = optionOutsideLetter b hb:= by subst b; rfl
    exact ha ho h1 h0
lemma optionWordOverlapSq_reindex {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (w:I → S → ℝ) (f:(I → S) → ℂ) (o:I → Option S):
    optionWordOverlapSq (fun j => w (e.symm j)) (fun x => f ((wordReindex e).symm x)) (wordReindex e o) =
      optionWordOverlapSq w f o:= by
  unfold optionWordOverlapSq
  rw [funext (halfActiveSlice_reindex e o f)]
  exact productOverlapSq_reindex (activeReindexEquiv e o) (fun i => w i.val) (halfActiveSlice o f)
lemma maskOverlapSq_reindex {I J S:Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (e:I ≃ J) (w:I → S → ℝ) (f:(I → S) → ℂ) (k:ℝ):
    maskOverlapSq k (fun j => w (e.symm j)) (fun x => f ((wordReindex e).symm x)) =
      maskOverlapSq k w f:= by
  rw [maskOverlapSq_eq_optionSum,maskOverlapSq_eq_optionSum]
  symm
  apply Fintype.sum_equiv (wordReindex e)
  intro o
  rw [optionWordOverlapSq_reindex e w f o]
  have h:= wordReindex_prod e (fun i => outMass (w i) k) o
  rw [h]
end Green17
end
section
namespace Green17
lemma complement_blockOverlap {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ):
    (∑ a:{i:I // i ∉ mᶜ} → S,outsideWeight mᶜ w a *
      maskOverlapSq p (fun i:↥(mᶜ) => w i.val) (sliceMask mᶜ a f)) =
    ∑ y:↥m → S,maskWeight m w y *
      maskOverlapSq p (fun i:{i:I // i ∉ m} => w i.val)
        (fun x => f ((maskWords m).symm (y,x))):= by
  classical
  let eL:{i:I // i ∉ m} ≃ ↥(mᶜ):=
    Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm)
  let eR:↥m ≃ {i:I // i ∉ mᶜ}:=
    Equiv.subtypeEquivRight (fun i => by simp)
  symm
  apply Fintype.sum_equiv (wordReindex eR)
  intro y
  have hm:outsideWeight mᶜ w (wordReindex eR y) = maskWeight m w y:=
    wordReindex_prod eR (fun i => w i.val) y
  rw [hm]
  congr 1
  have he (x:↥(mᶜ) → S):
      sliceMask mᶜ (wordReindex eR y) f x =
      f ((maskWords m).symm (y,(wordReindex eL).symm x)):= by
    unfold sliceMask
    apply congrArg f
    funext i
    by_cases hi:i ∈ m
    · have h':i ∉ mᶜ:= by simpa using hi
      change (if h:i ∈ mᶜ then x ⟨i,h⟩ else (wordReindex eR y) ⟨i,h⟩) =
        (if h:i ∈ m then y ⟨i,h⟩ else (wordReindex eL).symm x ⟨i,h⟩)
      rw [dif_neg h',dif_pos hi]
      rfl
    · have h':i ∈ mᶜ:= by simpa using hi
      change (if h:i ∈ mᶜ then x ⟨i,h⟩ else (wordReindex eR y) ⟨i,h⟩) =
        (if h:i ∈ m then y ⟨i,h⟩ else (wordReindex eL).symm x ⟨i,h⟩)
      rw [dif_pos h',dif_neg hi]
      rfl
  rw [funext he]
  exact (maskOverlapSq_reindex eL (fun i => w i.val)
    (fun x => f ((maskWords m).symm (y,x))) p).symm
lemma blockProbe_bernoulli_overlap_left {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ)
    (H:({i:I // i ∉ m} → S) → ℂ) (G:(↥m → S) → ℂ)
    (d:ℂ) (p:ℝ) (hp:0 ≤ p) (hp₁:p ≤ 1)
    (hw:∀i x,0 ≤ w i x) (h1:∀i,∑ x,w i x = 1)
    (hG:∑ y,maskWeight m w y * ‖G y‖^2 = 1)
    (hcol:∀x,wInner (maskWeight m w)
      (fun y => f ((maskWords m).symm (y,x))) G = d*H x):
    maskOverlapSq p (fun i:{i:I // i ∉ m} => w i.val) H * ‖d‖^2 ≤
      ∑ a,outsideWeight mᶜ w a *
        maskOverlapSq p (fun i:↥(mᶜ) => w i.val) (sliceMask mᶜ a f):= by
  rw [complement_blockOverlap]
  exact blockProbe_bernoulli_overlap (maskWeight m w) (fun i:{i:I // i ∉ m} => w i.val)
    (fun y x => f ((maskWords m).symm (y,x))) H G d p hp hp₁
    (fun a => Finset.prod_nonneg fun i _ => hw i.val _) (fun i => hw i.val)
    (fun i => h1 i.val) hG hcol
end Green17
end
section
namespace Green17
open Classical
def finiteEventMass {X:Type*} [Fintype X]
    (μ:X → ℝ) (A:X → Prop):ℝ:= ∑ x,if A x then μ x else 0
lemma finiteEventMass_le_three {X:Type*} [Fintype X]
    (μ:X → ℝ) (A B C D:X → Prop) (hμ:∀x,0 ≤ μ x)
    (h:∀x,A x → B x ∨ C x ∨ D x):
    finiteEventMass μ A ≤ finiteEventMass μ B+finiteEventMass μ C+finiteEventMass μ D:= by
  unfold finiteEventMass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hA:A x
  · rcases h x hA with hB | hC | hD
    · simp only [hA,hB,ite_true]
      have h₁:0 ≤ if C x then μ x else 0:= by split <;> simp [hμ]
      have h₂:0 ≤ if D x then μ x else 0:= by split <;> simp [hμ]
      linarith
    · simp only [hA,hC,ite_true]
      have h₁:0 ≤ if B x then μ x else 0:= by split <;> simp [hμ]
      have h₂:0 ≤ if D x then μ x else 0:= by split <;> simp [hμ]
      linarith
    · simp only [hA,hD,ite_true]
      have h₁:0 ≤ if B x then μ x else 0:= by split <;> simp [hμ]
      have h₂:0 ≤ if C x then μ x else 0:= by split <;> simp [hμ]
      linarith
  · simp only [hA,ite_false]
    exact add_nonneg (add_nonneg (by split <;> simp [hμ]) (by split <;> simp [hμ]))
      (by split <;> simp [hμ])
lemma finiteEventMass_three_pigeonhole {X:Type*} [Fintype X]
    (μ:X → ℝ) (A B C D:X → Prop) (hμ:∀x,0 ≤ μ x)
    (h:∀x,A x → B x ∨ C x ∨ D x) (m:ℝ) (hm:m ≤ finiteEventMass μ A):
    m/3 ≤ finiteEventMass μ B ∨ m/3 ≤ finiteEventMass μ C ∨ m/3 ≤ finiteEventMass μ D:= by
  have H:= hm.trans (finiteEventMass_le_three μ A B C D hμ h)
  by_contra! hh
  obtain ⟨hB,hC,hD⟩:= hh
  linarith
lemma finiteEventMass_mul_le_expectation {X:Type*} [Fintype X]
    (μ:X → ℝ) (A:X → Prop) (H:X → ℝ) (k:ℝ)
    (hμ:∀x,0 ≤ μ x) (hH:∀x,0 ≤ H x) (h:∀x,A x → k ≤ H x):
    finiteEventMass μ A*k ≤ ∑ x,μ x*H x:= by
  unfold finiteEventMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx:A x
  · exact (by simpa only [hx,ite_true] using mul_le_mul_of_nonneg_left (h x hx) (hμ x))
  · exact (by simpa only [hx,ite_false,zero_mul] using mul_nonneg (hμ x) (hH x))
end Green17
end
section
namespace Green17
abbrev ColoredHistory (I S:Type*) [Fintype I] [DecidableEq I] (t:ℕ):=
  (I → Bool) × (Fin t → HalfAction I S)
def coloredHistoryMass {I S:Type*} [Fintype I] [DecidableEq I]
    (w:I → S → ℝ) {t:ℕ} (h:ColoredHistory I S t):ℝ:=
  (1/2:ℝ)^Fintype.card I * ∏ j,halfActionMass w (h.2 j)
def rawContinuationScore {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ)
    {t:ℕ} (h:ColoredHistory I S t):ℝ:=
  ∑ b:I → Option S,(∏ i,outMass (w i) p (b i)) *
    optionWordOverlapSq w f (fun i => (halfActionOutput h.2 i).or (b i))
def sideScore {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ) (side:Bool)
    {t:ℕ} (h:ColoredHistory I S t):ℝ:=
  ∑ b:I → Bool × S,(∏ i,biasedSymbolMass (w i) p (b i)) *
    optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput h.2 i) (h.1 i,b i))
lemma coloredHistoryMass_nonneg {I S:Type*} [Fintype I] [DecidableEq I]
    (w:I → S → ℝ) (hw:∀i x,0 ≤ w i x) {t:ℕ} (h:ColoredHistory I S t):
    0 ≤ coloredHistoryMass w h:=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => halfActionMass_nonneg w hw (h.2 j))
lemma rawContinuationScore_nonneg {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ)
    (hp:0 ≤ p) (hp1:p ≤ 1) (hw:∀i x,0 ≤ w i x)
    (hw1:∀i,∑ x,w i x = 1) {t:ℕ} (h:ColoredHistory I S t):
    0 ≤ rawContinuationScore w f p h:= by
  unfold rawContinuationScore
  apply Finset.sum_nonneg
  intro b _
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_
  · cases b i with
    | none => exact hp
    | some x => exact mul_nonneg (sub_nonneg.mpr hp1) (hw i x)
  · exact productOverlapSq_nonneg _ _ (fun i => hw i.val) (fun i => hw1 i.val)
lemma sideScore_nonneg {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ) (side:Bool)
    (hp:0 ≤ p) (hp1:p ≤ 1) (hw:∀i x,0 ≤ w i x)
    (hw1:∀i,∑ x,w i x = 1) {t:ℕ} (h:ColoredHistory I S t):
    0 ≤ sideScore w f p side h:= by
  unfold sideScore
  apply Finset.sum_nonneg
  intro b _
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_
  · apply mul_nonneg _ (hw i (b i).2)
    split
    · exact hp
    · exact sub_nonneg.mpr hp1
  · exact productOverlapSq_nonneg _ _ (fun i => hw i.val) (fun i => hw1 i.val)
private theorem sum_color_mass (I:Type*) [Fintype I] [DecidableEq I]:
    ∑ _:I → Bool,(1/2:ℝ)^Fintype.card I = 1:= by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num
lemma rawContinuationScore_average {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (p:ℝ) (t:ℕ) (hw1:∀i,∑ x,w i x = 1):
    (∑ h:ColoredHistory I S t,coloredHistoryMass w h * rawContinuationScore w f p h) =
      maskOverlapSq ((1/2)^t*p) w f:= by
  rw [Fintype.sum_prod_type]
  let U (a:Fin t → HalfAction I S):=
    (∏ j,halfActionMass w (a j)) * rawContinuationScore w f p ((fun _ => false),a)
  have hsum:(∑ c:I → Bool,∑ a:Fin t → HalfAction I S,
      coloredHistoryMass w (c,a) * rawContinuationScore w f p (c,a)) = ∑ a,U a:= by
    calc
      _ = ∑ _:I → Bool,(1/2:ℝ)^Fintype.card I * ∑ a,U a:= by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [U,coloredHistoryMass,rawContinuationScore,mul_assoc]
      _ = _:= by rw [← Finset.sum_mul,sum_color_mass,one_mul]
  rw [hsum]
  let F (r:Restriction I S):= productOverlapSq
    (fun i:{i:I // r.1 i = true} => w i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  have H:= uncoloredTail_after_history_expectation w hw1 t p F
  have he (o:I → Option S):F (optionAsRestriction o) = optionWordOverlapSq w f o:= rfl
  simp_rw [he] at H
  rw [maskOverlapSq_eq_restrictionSum]
  exact H
lemma sideScore_average {I S:Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w:I → S → ℝ) (f:(I → S) → ℂ)
    (p:ℝ) (t:ℕ) (side:Bool) (hw1:∀i,∑ x,w i x = 1):
    (∑ h:ColoredHistory I S t,coloredHistoryMass w h * sideScore w f p side h) =
      maskOverlapSq ((1/2)^t*(p/2)) w f:= by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  let F (r:Restriction I S):= productOverlapSq
    (fun i:{i:I // r.1 i = true} => w i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  have H:= coloredTail_after_history_expectation w hw1 t p side F
  have he (o:I → Option S):F (optionAsRestriction o) = optionWordOverlapSq w f o:= rfl
  simp_rw [he] at H
  rw [maskOverlapSq_eq_restrictionSum,← H]
  apply Finset.sum_congr rfl
  intro a _
  simp only [coloredHistoryMass,sideScore]
  rw [show (∑ c:I → Bool,((1/2:ℝ)^Fintype.card I * ∏ j,halfActionMass w (a j)) *
        ∑ b:I → Bool × S,(∏ i,biasedSymbolMass (w i) p (b i)) *
          optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (c i,b i))) =
      (∏ j,halfActionMass w (a j)) *
        ∑ c:I → Bool,∑ b:I → Bool × S,((1/2:ℝ)^Fintype.card I * ∏ i,biasedSymbolMass (w i) p (b i)) *
          optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (c i,b i)) by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b _
        ring]
  congr 1
  rw [← Fintype.sum_prod_type (fun xy:(I → Bool) × (I → Bool × S) =>
    ((1/2:ℝ)^Fintype.card I * ∏ i,biasedSymbolMass (w i) p (xy.2 i)) *
      optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (xy.1 i,xy.2 i)))]
  apply Fintype.sum_equiv (pairWordEquiv I Bool (Bool × S))
  intro xy
  change (((1/2:ℝ)^Fintype.card I) * ∏ i,biasedSymbolMass (w i) p (xy.2 i)) * _ =
    (∏ i,coloredTailMass (w i) p (xy.1 i,xy.2 i)) * _
  congr 1
  simp only [coloredTailMass,biasedSymbolMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
lemma fixedTime_threeContinuation_bound {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (p k m:ℝ) (t N:ℕ)
    (hp:0 ≤ p) (hp1:p ≤ 1) (hk:0 ≤ k) (htN:t ≤ N)
    (hw:∀i x,0 ≤ w i x) (hw1:∀i,∑ x,w i x = 1)
    (Success Raw Left Right:ColoredHistory I S t → Prop)
    (hm:m ≤ finiteEventMass (coloredHistoryMass w) Success)
    (hcover:∀h,Success h → Raw h ∨ Left h ∨ Right h)
    (hR:∀h,Raw h → k ≤ rawContinuationScore w f p h)
    (hL:∀h,Left h → k ≤ sideScore w f p false h)
    (hT:∀h,Right h → k ≤ sideScore w f p true h):
    m*k/3 ≤ maskOverlapSq ((1/2)^(N+1)*p) w f:= by
  let μ:= coloredHistoryMass (t:= t) w
  let d:ℝ:= (1/2)^(N+1)*p
  let dt:ℝ:= (1/2)^t*(p/2)
  let dr:ℝ:= (1/2)^t*p
  have hμ (h:ColoredHistory I S t):0 ≤ μ h:= coloredHistoryMass_nonneg w hw h
  have hdn:0 ≤ d:= by dsimp [d]; positivity
  have hdt:d ≤ dt:= by
    have hpw:(1/2:ℝ)^N ≤ (1/2)^t:=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) htN
    dsimp [d,dt]
    rw [pow_succ]
    have he:((1/2:ℝ)^N * (1/2))*p = (1/2)^N*(p/2):= by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hpw (by positivity)
  have htr:dt ≤ dr:=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hdr1:dr ≤ 1:= by
    dsimp [dr]
    exact (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans
      (by simpa using pow_le_one₀ (a:= (1/2:ℝ)) (by norm_num) (by norm_num) (n:= t))
  have hside (side:Bool) (A:ColoredHistory I S t → Prop)
      (hA:m/3 ≤ finiteEventMass μ A)
      (hs:∀h,A h → k ≤ sideScore w f p side h):
      m*k/3 ≤ maskOverlapSq d w f:= by
    have hb:= finiteEventMass_mul_le_expectation μ A (sideScore w f p side) k
      hμ (sideScore_nonneg w f p side hp hp1 hw hw1) hs
    rw [sideScore_average w f p t side hw1] at hb
    rw [show m*k/3 = (m/3)*k by ring]
    exact ((mul_le_mul_of_nonneg_right hA hk).trans hb).trans
      (maskOverlapSq_anti d dt hdn hdt (htr.trans hdr1) w f hw hw1)
  rcases finiteEventMass_three_pigeonhole μ Success Raw Left Right hμ hcover m hm with h | h | h
  · have hb:= finiteEventMass_mul_le_expectation μ Raw (rawContinuationScore w f p) k hμ
      (rawContinuationScore_nonneg w f p hp hp1 hw hw1) hR
    rw [rawContinuationScore_average w f p t hw1] at hb
    rw [show m*k/3 = (m/3)*k by ring]
    exact ((mul_le_mul_of_nonneg_right h hk).trans hb).trans
      (maskOverlapSq_anti d dr hdn (hdt.trans htr) hdr1 w f hw hw1)
  · exact hside false Left h hL
  · exact hside true Right h hT
lemma firstStopMass_average_eq_coloredHistoryEvent {I S State:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (step:State → HalfAction I S → State)
    (stop:State → Prop) (good:State → HalfAction I S → Prop)
    (init:(I → Bool) → State) (t:ℕ):
    (∑ c:I → Bool,(1/2:ℝ)^Fintype.card I *
      firstStopMass (fun _ => halfActionMass w) step stop good t (init c)) =
      finiteEventMass (coloredHistoryMass w)
        (fun h:ColoredHistory I S t => isFirstStopOnWord step stop good t (init h.1) h.2):= by
  classical
  rw [finiteEventMass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [firstStopMass_eq_actionWordSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:isFirstStopOnWord step stop good t (init c) a <;>
    simp [ha,coloredHistoryMass]
end Green17
end
section
namespace Green17
lemma certified_terminal_boost {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f g:(I → S) → ℂ) (r:ℕ)
    (ρ M γ:ℝ) (hw:∀i x,0 ≤ w i x) (h1:∀i,∑ x,w i x = 1)
    (hρ:0 < ρ) (hρ₁:ρ ≤ 1) (hM:0 ≤ M) (hγ:0 ≤ γ)
    (he:0 < wordEnergy w f)
    (hcert:IsTopMaskSchmidt m w f g r)
    (hQ:ρ^4 ≤ (SwapState.normSwap w f)^2)
    (hQ₁:(SwapState.normSwap w f)^2 ≤ (981:ℝ)/1000)
    (hres:√(swapE w (f-g) (f-g)) ≤ γ*wordEnergy w f)
    (hcut:√γ ≤ ((ρ/1000)^2/48)*ρ)
    (hbound:∀x,‖f x‖ ≤ M*√(wordEnergy w f)):
    let E:= wordEnergy w f
    let k:= (√E)⁻¹
    let δ:= (ρ/1000)^2
    let l:= √(δ*ρ^4/10)
    let M':= 2*M + (M/l + r*M/ρ)
    let d₀:= min (1/2) (min l (ρ/√(r:ℝ)))
    let q:= (1+δ/6)*(SwapState.normSwap w f)^2
    HasBoostedFactor (maskWeight m w) (fun (i:{i:I // i ∉ m}) => w i.val)
      (fun y x => (k:ℂ)*f ((maskWords m).symm (y,x))) q M' d₀ ∨
    HasBoostedFactor (outsideWeight m w) (fun (i:↥m) => w i.val)
      (fun x y => (k:ℂ)*f ((maskWords m).symm (y,x))) q M' d₀:= by
  classical
  dsimp only
  let E:= wordEnergy w f
  let k:= (√E)⁻¹
  let δ:= (ρ/1000)^2
  let l:= √(δ*ρ^4/10)
  let e:= maskSumEquiv m
  let W (i:{i:I // i ∉ m} ⊕ ↥m):= w (e i)
  let F (x:({i:I // i ∉ m} ⊕ ↥m) → S):= (k:ℂ)*f (wordReindex e x)
  let G (x:({i:I // i ∉ m} ⊕ ↥m) → S):= (k:ℂ)*g (wordReindex e x)
  have hs:0 < √E:= Real.sqrt_pos.mpr he
  have hk:0 < k:= inv_pos.mpr hs
  have hW i x:0 ≤ W i x:= hw (e i) x
  have hRI (x:({i:I // i ∉ m} ⊕ ↥m) → S):
      (wordReindex (S:= S) e.symm).symm x = wordReindex e x:= by funext i; rfl
  have hu:= normSwap_scale_unit w f hw he
  obtain ⟨eig,c,a,b,T,hr,hc,ha,hb,hF,hG,hE⟩:=
    maskSchmidt_split_scale m w f g r k hk hcert
  have hUnit:wordEnergy W F = 1:= by
    have H:= wordEnergy_reindex e.symm w (fun y => (k:ℂ)*f y)
    simpa only [W,F,hRI,Equiv.symm_symm,hu.1] using H.trans hu.1
  have hQe:swapE W F F = (SwapState.normSwap w f)^2:= by
    have H:= swapE_reindex e.symm w (fun y => (k:ℂ)*f y) (fun y => (k:ℂ)*f y)
    simpa only [W,F,hRI,Equiv.symm_symm,hu.2] using H.trans hu.2
  have hnorm:ρ ≤ swapNorm W F:= by
    apply le_of_pow_le_pow_left₀ (by decide:4 ≠ 0) (swapNorm_nonneg W F)
    rw [swapNorm_pow_four _ _ hW,hQe]
    exact hQ
  have hsmall:swapNorm W (F-G) ≤ δ/48*swapNorm W F:= by
    have H:= swapNorm_reindex e.symm w (fun y => (k:ℂ)*f y-(k:ℂ)*g y)
    have hp:swapNorm W (F-G) ≤ √γ:= by
      change swapNorm W (fun x => (k:ℂ)*f (wordReindex e x) -
        (k:ℂ)*g (wordReindex e x)) ≤ _
      rw [show swapNorm W (fun x => (k:ℂ)*f (wordReindex e x) -
        (k:ℂ)*g (wordReindex e x)) = _ by simpa only [W,hRI,Equiv.symm_symm] using H]
      exact scaled_terminal_fourthNorm w f g hw he γ hγ hres
    exact hp.trans (hcut.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  have hB (x):‖F x‖ ≤ M:= by
    change ‖(k:ℂ)*f (wordReindex e x)‖ ≤ M
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    apply (mul_le_mul_of_nonneg_left (hbound _) hk.le).trans_eq
    change (√E)⁻¹*(M*√E) = M
    calc
      _ = M*((√E)⁻¹*√E):= by ring
      _ = _:= by rw [inv_mul_cancel₀ hs.ne',mul_one]
  have hcs:∑ i,c i^2 ≤ 1:= (wordSchmidt_square_sum W F a b c ha hb hF).le.trans_eq hUnit
  have hT:T.Nonempty:= by
    by_contra! hn
    have hZ:G = 0:= by
      have hT':T = ∅:= hn
      have:IsEmpty (↥T):= ⟨fun x => by have:= x.property; simp [hT'] at this⟩
      funext x
      change ((k:ℂ)*g (wordReindex (maskSumEquiv m) x)) = 0
      have Hz:= hG x
      dsimp only at Hz
      exact Hz.trans (by simp)
    rw [hZ,sub_zero] at hsmall
    have hδ:δ/48 < 1:= by
      dsimp [δ]
      have:= pow_le_pow_left₀ (by positivity:0 ≤ ρ/1000)
        (div_le_div_of_nonneg_right hρ₁ (by norm_num:(0:ℝ) ≤ 1000)) 2
      norm_num at *
      linarith
    exact (not_le_of_gt (mul_lt_of_lt_one_left (hρ.trans_le hnorm) hδ)) hsmall
  have hn:0 < (Fintype.card (↥T):ℝ):= by
    let:Nonempty (↥T):= ⟨⟨hT.choose,hT.choose_spec⟩⟩
    exact_mod_cast (Fintype.card_pos:0 < Fintype.card (↥T))
  have hnr:(Fintype.card (↥T):ℝ) ≤ r:= by exact_mod_cast (Fintype.card_coe T).le.trans hr
  have hQW:ρ^4 ≤ swapE W F F:= by rwa [hQe]
  have hQW₁:swapE W F F ≤ (981:ℝ)/1000:= by rwa [hQe]
  have H:= low_residual_schmidt_boost W F G a b c T ρ M hW (fun i => h1 (e i))
    hρ hρ₁ hM hB ha hb hF hG hc hcs hQW hQW₁ hsmall
  have hd:min (1/2) (min l (ρ/√(r:ℝ))) ≤
      min (1/2) (min l (ρ/√(Fintype.card (↥T):ℝ))):=
    min_le_min le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_left hρ.le
      (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hnr)))
  have hm:2*M+(M/l+(Fintype.card (↥T):ℝ)*M/ρ) ≤ 2*M+(M/l+r*M/ρ):=
    add_le_add le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnr hM) hρ.le))
  dsimp only at H
  rw [hQe] at H
  have hfxy (x:{i:I // i ∉ m} → S) (y:↥m → S):
      F (Sum.elim x y) = (k:ℂ)*f ((maskWords m).symm (y,x)):= by
    change (k:ℂ)*f (wordReindex (maskSumEquiv m) (Sum.elim x y)) = _
    rw [wordReindex_maskSumEquiv]
    rfl
  rcases H with ⟨b',a',d,hb',ha',hQ',hM',hd',hpos,hh⟩ | ⟨a',b',d,ha',hb',hQ',hM',hd',hpos,hh⟩
  · refine Or.inl ⟨b',a',d,hb',ha',hQ',fun x => (hM' x).trans hm,hd.trans hd',hpos,?_⟩
    intro x
    have hx:= hh x
    change wInner (maskWeight m w) (fun y => F (Sum.elim x y)) b' = _ at hx
    rw [show (fun y => F (Sum.elim x y)) = (fun y => (k:ℂ)*f ((maskWords m).symm (y,x)))
      from funext (hfxy x)] at hx
    exact hx
  · refine Or.inr ⟨a',b',d,ha',hb',hQ',fun x => (hM' x).trans hm,hd.trans hd',hpos,?_⟩
    intro y
    have hx:= hh y
    change wInner (outsideWeight m w) (fun x => F (Sum.elim x y)) a' = _ at hx
    rw [show (fun x => F (Sum.elim x y)) = (fun x => (k:ℂ)*f ((maskWords m).symm (y,x)))
      from funext (fun x => hfxy x y)] at hx
    exact hx
end Green17
end
section
namespace Green17
lemma exists_swap_induction_parameters (a:ℝ) (ha:0 < a) (ha₁:a ≤ 1):
∃ρ C γ:ℝ,∃N:ℕ,
      0 < ρ ∧ ρ ≤ 1 ∧ ρ^2 = a/2 ∧ 0 < C ∧ 0 < γ ∧ γ ≤ a ∧
      √γ ≤ ((ρ/1000)^2/48)*ρ ∧ 2 ≤ (N:ℝ)*(γ^2/4) ∧
      0 < 1/C ∧ 1/C ≤ a*((ρ/1000)^2/6)/16 ∧ 1/C ≤ 1/1000:= by
  let ρ:= √(a/2)
  let ξ:= (ρ/1000)^2/6
  let e:= a*ξ/32
  let v:= ((ρ/1000)^2/96)*ρ
  let γ:= v^2
  have hρ:0 < ρ:= Real.sqrt_pos.mpr (by linarith)
  have hρ₂:ρ^2 = a/2:= Real.sq_sqrt (by linarith)
  have hρ₁:ρ ≤ 1:= by nlinarith
  have hξ:0 < ξ:= by positivity
  have hξ₁:ξ ≤ 1/1000000:= by
    dsimp only [ξ]
    have hh:= pow_le_pow_left₀ (by positivity:0≤ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num:(0:ℝ)≤1000)) 2
    norm_num at hh ⊢
    linarith
  have he:0 < e:= by positivity
  have hv:0 < v:= by positivity
  have hγ:0 < γ:= by positivity
  have hvr:v ≤ ρ:= by
    have H:(ρ/1000)^2/96 ≤ 1:= by
      have hh:= pow_le_pow_left₀ (by positivity:0≤ρ/1000)
        (div_le_div_of_nonneg_right hρ₁ (by norm_num:(0:ℝ)≤1000)) 2
      norm_num at hh ⊢
      linarith
    exact mul_le_of_le_one_left hρ.le H
  have hγa:γ ≤ a:= by
    change v^2 ≤ a
    have hh:= pow_le_pow_left₀ hv.le hvr 2
    rw [hρ₂] at hh
    linarith
  have hcut:√γ ≤ ((ρ/1000)^2/48)*ρ:= by
    change √(v^2) ≤ _
    rw [Real.sqrt_sq hv.le]
    dsimp only [v]
    nlinarith [sq_nonneg (ρ/1000),mul_nonneg (sq_nonneg (ρ/1000)) hρ.le]
  obtain ⟨N,hN⟩:= exists_nat_ge ((8:ℝ)/(γ^2))
  have hN':= (div_le_iff₀ (sq_pos_of_pos hγ)).mp hN
  have he₁:e ≤ (1:ℝ)/1000:= by
    have h:= mul_le_mul_of_nonneg_right ha₁ hξ.le
    dsimp only [e]
    nlinarith
  refine ⟨ρ,e⁻¹,γ,N,hρ,hρ₁,hρ₂,inv_pos.mpr he,hγ,hγa,hcut,by linarith,?_,?_,?_⟩
  · simpa [one_div] using he
  · simpa [one_div,e,ξ] using (show a*ξ/32 ≤ a*ξ/16 by linarith [mul_pos ha hξ])
  · simpa [one_div] using he₁
end Green17
end
section
namespace Green17
namespace SwapState
lemma successful_terminal_improvement {I S:Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (C γ ρ a s B:ℝ) (N t:ℕ)
    (hw:∀i x,0 < w i x) (hw1:∀i,∑ x,w i x = 1)
    (hC:0 < C) (hγ:0 < γ) (hγa:γ ≤ a) (hρ:0 < ρ) (hρ₁:ρ ≤ 1)
    (hρ₂:ρ^2 = a/2) (hcut:√γ ≤ ((ρ/1000)^2/48)*ρ)
    (ha:0 < a) (has:a ≤ s) (hband:s < 98/100)
    (hsc:s ≤ normSwap w f)
    (heboost:1/C ≤ a*((ρ/1000)^2/6)/16) (hesmall:1/C ≤ 1/1000)
    (hE:wordEnergy w f = 1) (hB:0 ≤ B) (hbound:∀x,‖f x‖ ≤ B)
    (htN:t ≤ N) (hN:2 ≤ (N:ℝ)*(γ^2/4))
    (color:I → Bool) (steps:Fin t → HalfAction I S)
    (hsteps:isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t
      (initial color) steps):
    let z:= actionWalk (next w f C γ hw) t (initial color) steps
    let κ:= (γ^2/8)/(C+γ^2/4+1)
    let v:= z.weights w
    let g:= z.target f
    let E:= wordEnergy v g
    let k:= (√E)⁻¹
    let M:= B / √(κ^N)
    let l:= √((ρ/1000)^2*ρ^4/10)
    let M':= 2*M + (M/l + N*M/ρ)
    let d₀:= min (1/2) (min l (ρ/√(N:ℝ)))
    let Q:= (s+1/C)^2
    let F:= fun x => (k:ℂ)*g x
    κ^N ≤ E ∧ 0 < E ∧ 0 < d₀ ∧
    wordEnergy v F = 1 ∧ (∀x,‖F x‖ ≤ M') ∧
    (s+1/C ≤ normSwap v g ∨
      HasBoostedFactor (maskWeight z.split v) (fun (i:{i // i ∉ z.split}) => v i.val)
        (fun y x => F ((maskWords z.split).symm (y,x))) Q M' d₀ ∨
      HasBoostedFactor (outsideWeight z.split v) (fun (i:↥z.split) => v i.val)
        (fun x y => F ((maskWords z.split).symm (y,x))) Q M' d₀):= by
  classical
  dsimp only
  let z:= actionWalk (next w f C γ hw) t (initial color) steps
  let κ:= (γ^2/8)/(C+γ^2/4+1)
  let v:= z.weights w
  let g:= z.target f
  let E:= wordEnergy v g
  let k:= (√E)⁻¹
  let M:= B / √(κ^N)
  let l:= √((ρ/1000)^2*ρ^4/10)
  let M':= 2*M + (M/l + N*M/ρ)
  let d₀:= min (1/2) (min l (ρ/√(N:ℝ)))
  let F:= fun x => (k:ℂ)*g x
  let Q:= (s+1/C)^2
  let T:= normSwap v g
  let ξ:= (ρ/1000)^2/6
  have hv i x:0 ≤ v i x:= (hw i.val x).le
  have hv1 i:∑ x,v i x = 1:= hw1 i.val
  have hEp0:0 < wordEnergy w f:= by rw [hE]; norm_num
  have ⟨_,ht,hcert,hfloor,hEp,hscore,hstop⟩:=
    successful_terminal_scores w f C γ N t hw hC hγ hEp0 htN hN (hγa.trans (has.trans hsc))
      color steps hsteps
  rw [hE,mul_one] at hfloor
  have hκ:0 < κ:= by dsimp [κ]; positivity
  have hM:0 ≤ M:= div_nonneg hB (Real.sqrt_nonneg _)
  have hl:0 < l:= by dsimp [l]; positivity
  have hNpos:0 < (N:ℝ):= by exact_mod_cast ht.trans_le htN
  have hd₀:0 < d₀:= by dsimp [d₀]; exact lt_min (by norm_num) (lt_min hl (by positivity))
  have hleM:M ≤ M':= by
    dsimp [M']
    linarith [div_nonneg hM hl.le,div_nonneg (mul_nonneg hNpos.le hM) hρ.le]
  have hgB (x:HalfActive z.memory → S):‖g x‖ ≤ B:= hbound _
  have hmb (x:HalfActive z.memory → S):‖g x‖ ≤ M * √E:= by
    have hroot:√(κ^N) ≤ √E:= Real.sqrt_le_sqrt hfloor
    have hpos:0 < √(κ^N):= Real.sqrt_pos.mpr (pow_pos hκ _)
    have heq:M*√(κ^N) = B:= div_mul_cancel₀ _ hpos.ne'
    exact (hgB x).trans (heq ▸ mul_le_mul_of_nonneg_left hroot hM)
  have hFunit:wordEnergy v F = 1:= (normSwap_scale_unit v g hv hEp).1
  have hFB (x:HalfActive z.memory → S):‖F x‖ ≤ M':= by
    have hk:0 < k:= inv_pos.mpr (Real.sqrt_pos.mpr hEp)
    change ‖(k:ℂ)*g x‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    refine ((mul_le_mul_of_nonneg_left (hmb x) hk.le).trans_eq ?_).trans hleM
    change (√E)⁻¹*(M*√E) = M
    calc
      _ = M*((√E)⁻¹*√E):= by ring
      _ = _:= by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hEp).ne',mul_one]
  refine ⟨hfloor,hEp,hd₀,hFunit,hFB,?_⟩
  by_cases hraw:s+1/C ≤ T
  · exact Or.inl hraw
  right
  have hres:√(swapE v (g-z.approx) (g-z.approx)) ≤ γ*E:= by
    rcases hstop with h | h
    · exact (hraw ((add_le_add hsc (le_refl (1/C))).trans h.2)).elim
    · exact h.2.le
  have hlow:s-1/C ≤ T:= (sub_le_sub_right hsc _).trans hscore
  have hξ:0 < ξ:= by dsimp [ξ]; positivity
  have hξ₁:ξ ≤ 1:= by
    dsimp [ξ]
    have H:= pow_le_pow_left₀ (by positivity:0 ≤ ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num:(0:ℝ) ≤ 1000)) 2
    norm_num at H ⊢
    linarith
  have he:0 ≤ 1/C:= one_div_nonneg.mpr hC.le
  have hhalf:ρ^2 ≤ T:= by
    rw [hρ₂]
    have H:= mul_le_mul_of_nonneg_left hξ₁ ha.le
    change 1/C ≤ a*ξ/16 at heboost
    linarith
  have hQ:ρ^4 ≤ T^2:= by
    rw [show ρ^4 = (ρ^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hhalf 2
  have hQ₁:T^2 ≤ (981:ℝ)/1000:= by
    have ht0:0 ≤ T:= normSwap_nonneg v g hv
    have hlt:T ≤ (981:ℝ)/1000:= by linarith [lt_of_not_ge hraw]
    have H:= pow_le_pow_left₀ ht0 hlt 2
    exact H.trans (by norm_num)
  have hboost:= certified_terminal_boost z.split v g z.approx t ρ M γ hv hv1 hρ hρ₁
    hM hγ.le hEp hcert hQ hQ₁ hres hcut hmb
  have hMt:2*M + (M/l+t*M/ρ) ≤ M':= by
    dsimp [M']
    have htn:(t:ℝ) ≤ N:= by exact_mod_cast htN
    exact add_le_add le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htn hM) hρ.le))
  have hdt:d₀ ≤ min (1/2) (min l (ρ/√(t:ℝ))):= by
    have htpos:0 < (t:ℝ):= by exact_mod_cast ht
    have htn:(t:ℝ) ≤ N:= by exact_mod_cast htN
    exact min_le_min le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_left hρ.le (Real.sqrt_pos.mpr htpos) (Real.sqrt_le_sqrt htn)))
  have hm (y:ℝ) (hy:0 ≤ y) (hh:(1+ξ)*T^2 ≤ y^2):Q ≤ y^2:= by
    have hy':= normalized_score_uniform_boost ha has hξ hξ₁ he heboost hlow hy hh
    exact pow_le_pow_left₀ (by linarith) hy' 2
  rcases hboost with ⟨P,H,d,hP,hH,hS,hHm,hd,hp,hh⟩ | ⟨P,H,d,hP,hH,hS,hHm,hd,hp,hh⟩
  · left
    refine ⟨P,H,d,hP,hH,?_,fun x => (hHm x).trans hMt,hdt.trans hd,hp,hh⟩
    let W:= fun (i:{i // i ∉ z.split}) => v i.val
    have hnon:= swapE_nonneg W H H (fun i x => hv i.val x)
    rw [← Real.sq_sqrt hnon]
    exact hm _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hnon]; exact hS)
  · right
    refine ⟨P,H,d,hP,hH,?_,fun x => (hHm x).trans hMt,hdt.trans hd,hp,hh⟩
    let W:= fun (i:↥z.split) => v i.val
    have hnon:= swapE_nonneg W H H (fun i x => hv i.val x)
    rw [← Real.sq_sqrt hnon]
    exact hm _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hnon]; exact hS)
end SwapState
end Green17
end
section
namespace Green17
lemma positive_sqrt_inv_sq {E:ℝ} (he:0 < E):(√E)⁻¹^2 = E⁻¹:= by
  rw [inv_pow,Real.sq_sqrt he.le]
lemma sqrt_inv_sq_lower_unscale {E L R:ℝ} (he:0 < E)
    (h:L ≤ (√E)⁻¹^2 * R):L*E ≤ R:= by
  rw [positive_sqrt_inv_sq he,← div_eq_inv_mul] at h
  exact (le_div_iff₀ he).mp h
lemma normSwap_normalize {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (hw:∀i x,0 ≤ w i x)
    (he:0 < wordEnergy w f):
    SwapState.normSwap w (fun x => ((√(wordEnergy w f))⁻¹:ℝ) * (f x:ℂ)) =
      SwapState.normSwap w f:= by
  let F (x:I → S):= (((√(wordEnergy w f))⁻¹:ℝ):ℂ) * f x
  have h:= normSwap_scale_unit w f hw he
  change SwapState.normSwap w F = _
  unfold SwapState.normSwap at ⊢
  rw [h.1,div_one,h.2]
  exact Real.sqrt_sq (normSwap_nonneg w f hw)
lemma bernoulli_blockMean_scale {I S:Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m:Finset I) (w:I → S → ℝ) (f:(I → S) → ℂ) (c p:ℝ) (hc:c ≠ 0)
    (hw:∀i x,0 ≤ w i x) (h1:∀i,∑ x,w i x = 1):
    (∑ a:{i:I // i ∉ m} → S,outsideWeight m w a *
      maskOverlapSq p (fun i:↥m => w i.val) (sliceMask m a (fun y => (c:ℂ)*f y))) =
    c^2 * ∑ a:{i:I // i ∉ m} → S,outsideWeight m w a *
      maskOverlapSq p (fun i:↥m => w i.val) (sliceMask m a f):= by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hh:sliceMask m a (fun y => (c:ℂ)*f y) = fun x => (c:ℂ)*sliceMask m a f x:= rfl
  rw [hh,maskOverlapSq_scale (fun i:↥m => w i.val) (sliceMask m a f) c p hc (fun i => hw i.val) (fun i => h1 i.val)]
  ring
lemma rawContinuationScore_at_memory {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ) (t:ℕ)
    (h1:∀i,∑ x,w i x = 1) (h:ColoredHistory I S t)
    (o:I → Option S) (ho:o = halfActionOutput h.2):
    rawContinuationScore w f p h =
      maskOverlapSq p (fun i:HalfActive o => w i.val) (halfActiveSlice o f):= by
  subst o
  exact optionMerge_expectedOverlapSq p w f _ h1
lemma sideScore_at_memory {I S:Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w:I → S → ℝ) (f:(I → S) → ℂ) (p:ℝ) (side:Bool) (t:ℕ)
    (h1:∀i,∑ x,w i x = 1) (h:ColoredHistory I S t)
    (o:I → Option S) (ho:o = halfActionOutput h.2) (m:Finset (HalfActive o))
    (hcolor:∀i:HalfActive o,i ∈ m ↔ h.1 i.val = side):
    let v (i:HalfActive o):= w i.val
    let g:= halfActiveSlice o f
    sideScore w f p side h =
      ∑ a:{i:HalfActive o // i ∉ m} → S,outsideWeight m v a *
        maskOverlapSq p (fun i:↥m => v i.val) (sliceMask m a g):= by
  subst o
  exact coloredTail_expectedOverlapSq _ m h.1 side hcolor w f p h1
end Green17
end
section
namespace Green17
open SwapState
open Classical
set_option maxHeartbeats 2200000 in
lemma swapBandInverse_step (a s ρ C γ:ℝ) (N:ℕ)
    (ha:0 < a) (has:a ≤ s) (hs:s < 98/100)
    (hρ:0 < ρ) (hρ₁:ρ ≤ 1) (hρ₂:ρ^2 = a/2)
    (hC:0 < C) (hγ:0 < γ) (hγa:γ ≤ a)
    (hcut:√γ ≤ ((ρ/1000)^2/48)*ρ) (hN:2 ≤ (N:ℝ)*(γ^2/4))
    (heB:1/C ≤ a*((ρ/1000)^2/6)/16) (heS:1/C ≤ 1/1000)
    (IH:SwapBandInverse (s+1/C)):SwapBandInverse s:= by
  unfold SwapBandInverse at IH ⊢
  intro B hB
  let κ:= (γ^2/8)/(C+γ^2/4+1)
  let U:= κ^N
  let M:= B/√U
  let l:= √((ρ/1000)^2*ρ^4/10)
  let M':= 2*M+(M/l+N*M/ρ)
  let d₀:= min (1/2) (min l (ρ/√(N:ℝ)))
  have hNpos:0 < (N:ℝ):= by
    by_contra! h
    have h0:(N:ℝ) = 0:= le_antisymm h (by positivity)
    norm_num [h0] at hN
  have hκ:0 < κ:= by dsimp [κ]; positivity
  have hU:0 < U:= pow_pos hκ _
  have hM:0 < M:= div_pos hB (Real.sqrt_pos.mpr hU)
  have hl:0 < l:= by dsimp [l]; positivity
  have hM':0 < M':= by dsimp only [M']; positivity
  have hd₀:0 < d₀:= lt_min (by norm_num) (lt_min hl (by positivity))
  obtain ⟨p,L,hp,hp₁,hL,hIH⟩:= IH M' hM'
  let b:= min 1 ((γ^2/2)*((γ^2/8)*U/((C+γ^2/4+1)*B^2)))
  let mass:= b^N/(N+1:ℝ)
  let k:= L * U * min 1 (d₀^2)
  have hb:0 < b:= lt_min zero_lt_one (by positivity)
  have hm:0 < mass:= by dsimp only [mass]; positivity
  have hk:0 < k:= mul_pos (mul_pos hL hU) (lt_min zero_lt_one (sq_pos_of_pos hd₀))
  refine ⟨(1/2)^(N+1)*p,mass*k/3,by positivity,?_,by positivity,?_⟩
  · calc
      _ ≤ (1/2:ℝ)^(N+1)*1:= mul_le_mul_of_nonneg_left hp₁ (by positivity)
      _ ≤ 1:= by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
  intro I S _ _ _ w f hw hw1 hf hE hscore
  letI:DecidableEq S:= Classical.decEq S
  have hw0 (i:I) (x:S):= (hw i x).le
  have hEp:0 < wordEnergy w f:= by rw [hE]; norm_num
  obtain ⟨t,ht,hmass⟩:= exists_averaged_good_stop w f C γ B N hw hw1 hC hγ hB hf hEp
  let A (h:ColoredHistory I S t):=
    isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t (initial h.1) h.2
  have hmA:mass ≤ finiteEventMass (coloredHistoryMass w) A:= by
    rw [← firstStopMass_average_eq_coloredHistoryEvent]
    simpa only [hE,mul_one,U,κ,b,mass] using hmass
  let Raw (h:ColoredHistory I S t):= k ≤ rawContinuationScore w f p h
  let Left (h:ColoredHistory I S t):= k ≤ sideScore w f p false h
  let Right (h:ColoredHistory I S t):= k ≤ sideScore w f p true h
  apply fixedTime_threeContinuation_bound w f p k mass t N hp.le hp₁ hk.le ht hw0 hw1
    A Raw Left Right hmA _ (fun _ h => h) (fun _ h => h) (fun _ h => h)
  intro h hgood
  let z:= actionWalk (next w f C γ hw) t (initial h.1) h.2
  let v:= z.weights w
  let g:= z.target f
  let E:= wordEnergy v g
  let c:= (√E)⁻¹
  let F (x:HalfActive z.memory → S):= (c:ℂ)*g x
  have hmemo:z.memory = halfActionOutput h.2:= by
    have H:= actionWalk_tracking_of_firstStop (next w f C γ hw) (Stop w f γ N)
      (IsGood w f C γ) (fun z:SwapState I S => z.memory)
      (fun z a _ ha => next_memory w f C γ hw z a ha) t (initial h.1) h.2 hgood
    change z.memory = halfRun t (fun _ => none) h.2 at H
    exact H.trans (halfRun_initial _ _)
  have hcolor:z.TracksColors h.1:=
    (actionWalk_terminal_of_firstStop (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ)
      (TracksColors h.1) (fun z a hz _ ha => next_tracksColors w f C γ hw z a ha h.1 hz)
      t (initial h.1) (initial_tracksColors (S:= S) h.1) h.2 hgood).1
  have hcolor' (i:HalfActive z.memory):i ∈ z.splitᶜ ↔ h.1 i.val = false:= by
    rw [Finset.mem_compl]
    exact (not_congr (hcolor i)).trans (by cases h.1 i.val <;> simp)
  obtain ⟨hUe,hEe,_,hFE,hFB,hbranch⟩:=
    successful_terminal_improvement w f C γ ρ a s B N t hw hw1 hC hγ hγa hρ hρ₁ hρ₂ hcut
      ha has hs hscore heB heS hE hB.le hf ht hN h.1 h.2 hgood
  have hc:c ≠ 0:= (inv_pos.mpr (Real.sqrt_pos.mpr hEe)).ne'
  have hv i x:0 ≤ v i x:= hw0 i.val x
  have hv' i x:0 < v i x:= hw i.val x
  have hv1 i:∑ x,v i x = 1:= hw1 i.val
  have hbraw:k ≤ L*E:= by
    have H:L*U*min 1 (d₀^2) ≤ L*U:=
      mul_le_of_le_one_right (mul_nonneg hL.le hU.le) (min_le_left _ _)
    exact H.trans (mul_le_mul_of_nonneg_left hUe hL.le)
  have hbs (d:ℝ) (hd:d₀ ≤ d):k ≤ (L*‖(d:ℂ)‖^2)*E:= by
    have hd':d₀^2 ≤ ‖(d:ℂ)‖^2:= by
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact pow_le_pow_left₀ hd₀.le hd 2
    calc
      _ ≤ (L*U)*‖(d:ℂ)‖^2:= mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hd') (mul_nonneg hL.le hU.le)
      _ = (L*‖(d:ℂ)‖^2)*U:= by ring
      _ ≤ _:= mul_le_mul_of_nonneg_left hUe (by positivity)
  have applyIH {J:Type} [Fintype J] [DecidableEq J]
      (w':J → S → ℝ) (f':(J → S) → ℂ)
      (hwp:∀i x,0 < w' i x) (hw1':∀i,∑ x,w' i x = 1)
      (hB':∀x,‖f' x‖ ≤ M') (hE':wordEnergy w' f' = 1)
      (hq:(s+1/C)^2 ≤ swapE w' f' f'):
      L ≤ maskOverlapSq p w' f':= by
    apply hIH J S w' f' hwp hw1' hB' hE'
    unfold normSwap
    rw [hE',div_one]
    exact (Real.le_sqrt (add_nonneg (ha.trans_le has).le (by positivity):0 ≤ s+1/C) (swapE_nonneg w' f' f' (fun i x => (hwp i x).le))).2 hq
  rcases hbranch with hRaw | hLeft | hRight
  · left
    have hq:s+1/C ≤ normSwap v F:= by
      exact hRaw.trans_eq (normSwap_normalize v g hv hEe).symm
    have H:= hIH (HalfActive z.memory) S v F hv' hv1 hFB hFE hq
    change L ≤ maskOverlapSq p v (fun x => (c:ℂ)*g x) at H
    rw [maskOverlapSq_scale v g c p hc hv hv1] at H
    have HR:= sqrt_inv_sq_lower_unscale hEe H
    change k ≤ rawContinuationScore w f p h
    rw [rawContinuationScore_at_memory w f p t hw1 h z.memory hmemo]
    exact hbraw.trans HR
  · right; left
    obtain ⟨probe,H,d,hprobe,hunit,hq,hB',hd,_,hcol⟩:= hLeft
    have HI:= applyIH (fun i:{i:HalfActive z.memory // i ∉ z.split} => v i.val) H
      (fun i => hv' i.val) (fun i => hv1 i.val) hB' hunit hq
    have HB:= blockProbe_bernoulli_overlap_left z.split v F H probe (d:ℂ) p hp.le hp₁ hv hv1 hprobe hcol
    have HX:= (mul_le_mul_of_nonneg_right HI (sq_nonneg ‖(d:ℂ)‖)).trans HB
    rw [bernoulli_blockMean_scale z.splitᶜ v g c p hc hv hv1] at HX
    change k ≤ sideScore w f p false h
    rw [sideScore_at_memory w f p false t hw1 h z.memory hmemo z.splitᶜ hcolor']
    exact (hbs d hd).trans (sqrt_inv_sq_lower_unscale hEe HX)
  · right; right
    obtain ⟨probe,H,d,hprobe,hunit,hq,hB',hd,_,hcol⟩:= hRight
    have HI:= applyIH (fun i:↥z.split => v i.val) H
      (fun i => hv' i.val) (fun i => hv1 i.val) hB' hunit hq
    have HB:= blockProbe_bernoulli_overlap_right z.split v F H probe (d:ℂ) p hp.le hp₁ hv hv1 hprobe hcol
    have HX:= (mul_le_mul_of_nonneg_right HI (sq_nonneg ‖(d:ℂ)‖)).trans HB
    rw [bernoulli_blockMean_scale z.split v g c p hc hv hv1] at HX
    change k ≤ sideScore w f p true h
    rw [sideScore_at_memory w f p true t hw1 h z.memory hmemo z.split hcolor]
    exact (hbs d hd).trans (sqrt_inv_sq_lower_unscale hEe HX)
lemma qualitativeSwapInverse (a:ℝ) (ha:0 < a):SwapBandInverse a:= by
  by_cases h:98/100 ≤ a
  · exact SwapBandInverse_near_base h
  · obtain ⟨ρ,C,γ,N,hρ,hρ₁,hρ₂,hC,hγ,hγa,hcut,hN,he,heB,heS⟩:=
      exists_swap_induction_parameters a ha (by linarith)
    apply positive_score_band_descent SwapBandInverse a (98/100) (1/C) he
      (fun _ hs => SwapBandInverse_near_base hs)
    intro s has hs hIH
    exact swapBandInverse_step a s ρ C γ N ha has hs hρ hρ₁ hρ₂ hC hγ hγa hcut hN heB heS hIH
end Green17
end
section
namespace Green17
open Classical
lemma ternary_correlation_unitPhaseWitness (ε:ℝ) (hε:0 < ε):
∃l d μ:ℝ,0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
∀{I:Type} [Fintype I] [DecidableEq I] (f g h:(I → Sym3) → ℂ),
        (∀x,‖f x‖ ≤ 1) → (∀x,‖g x‖ ≤ 1) → (∀x,‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b:Restriction I Sym3,
          if hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then restrictionMass l symUniform b else 0:=
  ternary_correlation_unitPhaseWitness_of_swapInverse qualitativeSwapInverse ε hε
end Green17
end
end
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R3.H1 := Green17.ternary_correlation_unitPhaseWitness
