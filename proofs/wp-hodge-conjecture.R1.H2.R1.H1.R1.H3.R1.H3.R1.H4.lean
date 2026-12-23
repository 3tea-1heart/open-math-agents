import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1

section

/-!
# A direct tangential product rule with a degree-two factor

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

The product of a two-form and a q-form is half of the double
alternation of their tensor product. I construct this operation
on continuous alternating maps and recover the ordered sum by
the signed two-deletion formula in Mathlib. Finite dimensionality
turns this bilinear operation into a continuous bilinear map.
Its derivative has two terms, each with the same product.

After restriction to any list of directions the first term is a
triple alternation. The sum over cyclic permutations of its first
three slots vanishes by the closedness of the two-form. Cyclic
permutation preserves the triple alternation, so that term is zero.
For the second term move the differentiating slot past the two
multiplication slots and use closedness of the other factor.
All calculations are pointwise. The map selecting directions
need not be injective. Induction now gives the required sequence.

I reuse the signed deletion calculation from my frame expansion,
the bilinear form construction and finite dimensionality argument
from my earlier period comparison, and the cyclic formula for
the exterior derivative.

https://github.com/William7743/open-math-agents/commit/0fb484b6fe23fc06f700a778f14012c780901606
https://github.com/William7743/open-math-agents/commit/0ba9386084a221dce6673204761f98c1bd797553
https://github.com/William7743/open-math-agents/commit/07b473666e56ce684424b1e701e43165ad1e8201
https://github.com/William7743/open-math-agents/commit/32c01ff6fcd1e05d1fc2d82ae214041af5069628
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

def alt (a : E → (Fin q → E) → ℂ) (v : Fin (q+1) → E) : ℂ :=
  ∑ i, (-1:ℤ)^i.val • a (v i) (i.removeNth v)

/-
The following two-deletion argument adapts
Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
to arbitrary functions on tuples.
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license. Authors: Yury Kudryashov
-/
open Fin in
lemma two_alt (a : E → E → (Fin q → E) → ℂ) (v : Fin (q+2) → E) :
    alt (fun x => alt (a x)) v =
      ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
        (a (v i.castSucc) (v j.succ) (j.removeNth (i.castSucc.removeNth v)) -
         a (v j.succ) (v i.castSucc) (j.removeNth (i.castSucc.removeNth v))) := by
  simp only [alt,Int.reduceNeg,Finset.smul_sum,sum_sum_eq_sum_triangle_add,val_castSucc,val_succ]
  refine Fintype.sum_congr _ _ fun i => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ici] at hj
  have h₁ : i.castSucc.removeNth v j = v j.succ := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc, hj]
  have h₂ : j.succ.removeNth v i = v i.castSucc := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt, hj]
  simp only [pow_add,mul_smul,pow_one,neg_one_smul,smul_neg,smul_sub,← sub_eq_add_neg,
    smul_comm ((-1:ℤ)^j.val),h₁,h₂]
  congr 4
  rw [removeNth_removeNth_eq_swap]
  simp [Fin.predAbove,hj,Fin.succAbove]

lemma flip (a : E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (a x)) = -alt (fun y => alt (fun x => a x y)) := by
  funext v
  rw [Pi.neg_apply,two_alt,two_alt]
  simp only [← Finset.sum_neg_distrib,← smul_neg,neg_sub]

lemma alt_neg (a : E → (Fin q → E) → ℂ) :
    alt (fun x => -a x) = -alt a := by
  funext v
  simp [alt,Finset.sum_neg_distrib]

lemma alt_mul (z : ℂ) (a : E → (Fin q → E) → ℂ) (v : Fin (q+1) → E) :
    alt (fun x y => z * a x y) v = z * alt a v := by
  simp only [alt,Finset.mul_sum,mul_smul_comm]

def times (a : E → E → ℂ) (b : (Fin q → E) → ℂ) (v : Fin (q+2) → E) :=
  ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
    (a (v i.castSucc) (v j.succ) * b (j.removeNth (i.castSucc.removeNth v)))

lemma doubled (a : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (b : (Fin q → E) → ℂ) (v : Fin (q+2) → E) :
    alt (fun x => alt (fun y t => a x y * b t)) v = 2 * times a b v := by
  rw [two_alt,times,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha (v i.castSucc) (v j.succ),mul_smul_comm,neg_mul,sub_neg_eq_add,two_mul]

end
end PairedWedge

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

lemma slide (f : E → E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (fun y => alt (f x y))) =
    alt (fun z => alt (fun x => alt (fun y => f x y z))) := by
  simp_rw [fun x => flip (f x)]
  rw [alt_neg,flip (fun x z => alt (fun y => f x y z)),neg_neg]

lemma interchange (f : E → E → E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (fun y => alt (fun z => alt (f x y z)))) =
    alt (fun z => alt (fun w => alt (fun x => alt (fun y => f x y z w)))) := by
  rw [slide (fun x y z => alt (f x y z))]
  exact congrArg alt (funext fun z => slide (fun x y w => f x y z w))

lemma four (a b : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (hb : ∀ x y, b y x = -b x y) (p : (Fin q → E) → ℂ) (v : Fin (q+4) → E) :
    alt (fun x => alt (fun y => alt (fun z => alt
      (fun w t => a x y * (b z w * p t))))) v = 2 * (2 * times a (times b p) v) := by
  have first (x y : E) :
      alt (fun z => alt (fun w t => a x y * (b z w * p t))) =
      fun r => 2 * (a x y * times b p r) := by
    funext r
    have l (z : E) :
        alt (fun w t => a x y * (b z w * p t)) =
        fun s => a x y * alt (fun w t => b z w * p t) s :=
      funext (alt_mul _ _)
    simp_rw [l]
    rw [alt_mul,doubled b hb,mul_left_comm]
  simp_rw [first]
  have i (x : E) :
      alt (fun y t => 2 * (a x y * times b p t)) =
      fun s => 2 * alt (fun y t => a x y * times b p t) s :=
    funext (alt_mul _ _)
  simp_rw [i]
  rw [alt_mul,doubled a ha]

lemma commute (a b : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (hb : ∀ x y, b y x = -b x y) (p : (Fin q → E) → ℂ) :
    times a (times b p) = times b (times a p) := by
  funext v
  have hz : (2:ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hz
  apply mul_left_cancel₀ hz
  rw [← four a b ha hb,← four b a hb ha,
    interchange (fun x y z w t => a x y * (b z w * p t))]
  simp_rw [fun (x y z w : E) t => mul_left_comm (a x y) (b z w) (p t)]

end
end PairedWedge

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℝ] ℂ

def linear : Alt E 1 →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ E (Alt E 0) ℂ
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    ∘L (ContinuousAlternatingMap.curryLeftLI (n:=0) (𝕜:=ℝ) (E:=E) (F:=ℂ)).toContinuousLinearMap

lemma linear_apply (a : Alt E 1) (v : E) : linear a v = a ![v] := by
  change a (Fin.cons v (0 : Fin 0 → E)) = _
  congr 1
  ext i
  fin_cases i
  rfl

def times : Alt E q →L[ℝ] ℂ →L[ℝ] Alt E q :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip


def doubleInsertion (a : Alt E 2) (b : Alt E q) : E →L[ℝ] E →L[ℝ] Alt E q :=
  (ContinuousLinearMap.compL ℝ E ℂ (Alt E q) (times b)) ∘L
    (linear ∘L a.curryLeft)

lemma doubleInsertion_apply (a : Alt E 2) (b : Alt E q) (u v : E) :
    doubleInsertion a b u v = a ![u,v] • b := by
  change times b (linear (a.curryLeft u) v) = _
  rw [linear_apply]
  have ev : a.curryLeft u ![v] = a ![u,v] := by
    change a (Fin.cons u ![v]) = _
    congr 1
  rw [ev]
  rfl

lemma exchange (a : Alt E 2) (u v : E) : a ![v,u] = -a ![u,v] := by
  have e : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [e]
  exact a.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)



def mul₂ (a : Alt E 2) (b : Alt E q) :=
  (2:ℂ)⁻¹ • alternatizeUncurryFin
    (alternatizeUncurryFinCLM ℝ E ℂ ∘L doubleInsertion a b)

lemma mul₂_apply (a : Alt E 2) (b : Alt E q) (v : Fin (q+2) → E) :
    mul₂ a b v = PairedWedge.times (fun u w => a ![u,w]) b v := by
  rw [mul₂,ContinuousAlternatingMap.smul_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,PairedWedge.times,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [doubleInsertion_apply,doubleInsertion_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply,exchange _ (v i.castSucc) (v j.succ),
    smul_comm (2:ℂ)⁻¹]
  congr 1
  simp only [smul_eq_mul]
  ring

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

open PairedWedge

lemma alt_add (A B : E → (Fin q → E) → ℂ) :
    alt (fun x y => A x y + B x y) = alt A + alt B := by
  funext v
  simp only [alt,smul_add,Finset.sum_add_distrib,Pi.add_apply]

def tri (f : E → E → E → (Fin q → E) → ℂ) :=
  alt fun x => alt fun y => alt (f x y)

lemma tri_add (a b : E → E → E → (Fin q → E) → ℂ) :
    tri (fun x y z t => a x y z t + b x y z t) = tri a + tri b := by
  funext v
  simp only [tri,Pi.add_apply,alt,smul_add,Finset.sum_add_distrib]

lemma tri_cyclic (f : E → E → E → (Fin q → E) → ℂ)
    (z : ∀ x y w t, f x y w t + f y w x t + f w x y t = 0) :
    tri f = 0 := by
  have k : (fun x y w t => f x y w t + f y w x t + f w x y t) =
      (0 : E → E → E → (Fin q → E) → ℂ) := by
    funext x y w t
    exact z x y w t
  have u := congrArg tri k
  rw [tri_add (fun x y w t => f x y w t + f y w x t) (fun x y w => f w x y),
    tri_add f (fun x y w => f y w x), show tri (fun x y w => f y w x) = tri f from
      (slide f).symm, show tri (fun x y w => f w x y) = tri f from
      slide (fun x y w => f w x y)] at u
  have h0 : tri (0 : E → E → E → (Fin q → E) → ℂ) = 0 := by
    funext v
    simp [tri,alt]
  rw [h0] at u
  funext v
  have ev := congrFun u v
  simp only [Pi.add_apply,Pi.zero_apply] at ev ⊢
  linear_combination ev / 3

lemma tri_flat (a : E → E → ℂ) (b : E → (Fin q → E) → ℂ) (h : alt b = 0) :
    tri (fun x y z t => a y z * b x t) = 0 := by
  have k : tri (fun x y z t => a y z * b x t) =
      tri (fun y z x t => a y z * b x t) :=
    (slide (fun y z x t => a y z * b x t)).symm
  rw [k]
  funext v
  have g (y z : E) : alt (fun x t => a y z * b x t) = 0 := by
    funext t
    rw [alt_mul,h,Pi.zero_apply,mul_zero]
  simp only [tri,g]
  simp [alt]

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

lemma finite_forms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) [FiniteDimensional ℝ E] : FiniteDimensional ℝ ((E [⋀^Fin j]→L[ℝ] ℂ)) := by
  let N := Fin (Module.finrank ℝ E)
  let b : Module.Basis N ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin j → N) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  exact FiniteDimensional.of_injective L inj


variable [FiniteDimensional ℝ E] {A : AmbientForm E 2} {B : AmbientForm E q}

def productL : Alt E 2 →L[ℝ] Alt E q →L[ℝ] Alt E (q+2) :=
  let := finite_forms (E:=E) 2
  let := finite_forms (E:=E) q
  LinearMap.toContinuousLinearMap {
    toFun a := LinearMap.toContinuousLinearMap {
      toFun := mul₂ a
      map_add' b c := by
        apply ContinuousAlternatingMap.ext
        intro v
        simp only [mul₂_apply,ContinuousAlternatingMap.add_apply,PairedWedge.times,
          mul_add,smul_add,Finset.sum_add_distrib]
      map_smul' r b := by
        apply ContinuousAlternatingMap.ext
        intro v
        simp only [RingHom.id_apply,mul₂_apply,ContinuousAlternatingMap.smul_apply,
          PairedWedge.times,Finset.smul_sum,mul_smul_comm,smul_comm r] }
    map_add' a c := by
      apply ContinuousLinearMap.ext
      intro b
      apply ContinuousAlternatingMap.ext
      intro v
      change mul₂ (a+c) b v = mul₂ a b v + mul₂ c b v
      simp only [mul₂_apply,ContinuousAlternatingMap.add_apply,PairedWedge.times,
        add_mul,smul_add,Finset.sum_add_distrib]
    map_smul' r a := by
      apply ContinuousLinearMap.ext
      intro b
      apply ContinuousAlternatingMap.ext
      intro v
      change mul₂ (r • a) b v = r • mul₂ a b v
      simp only [mul₂_apply,ContinuousAlternatingMap.smul_apply,PairedWedge.times,
        Finset.smul_sum,smul_mul_assoc,smul_comm r] }

def lift₂ (A : AmbientForm E 2) (B : AmbientForm E q) : AmbientForm E (q+2) :=
  fun x => mul₂ (A x) (B x)

lemma clm_smooth {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : U →L[ℝ] V →L[ℝ] W) {f : F → U} {g : F → V}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => T (f x) (g x)) :=
  (T.contDiff.comp df).clm_apply dg

lemma clm_derivative {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : U →L[ℝ] V →L[ℝ] W) {f : F → U} {g : F → V}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) (x u : F) :
    fderiv ℝ (fun y => T (f y) (g y)) x u =
    T (fderiv ℝ f x u) (g x) + T (f x) (fderiv ℝ g x u) := by
  have h := ((T.hasFDerivAt.comp x (df.differentiable (by simp) x).hasFDerivAt).clm_apply
    (dg.differentiable (by simp) x).hasFDerivAt)
  have e := DFunLike.congr_fun h.fderiv u
  rw [add_comm]
  exact e

lemma lift_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (lift₂ A B) :=
  clm_smooth productL sa sb

lemma lift_deriv (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x u : E) :
    fderiv ℝ (lift₂ A B) x u =
      mul₂ (fderiv ℝ A x u) (B x) + mul₂ (A x) (fderiv ℝ B x u) :=
  clm_derivative productL sa sb x u

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

open PairedWedge
lemma three (B : AmbientForm E 2) (x u v w : E) :
    extDeriv B x ![u,v,w] = fderiv ℝ B x u ![v,w] + fderiv ℝ B x v ![w,u] +
      fderiv ℝ B x w ![u,v] := by
  have a : (0:Fin 3).removeNth ![u,v,w] = ![v,w] := by funext i; fin_cases i <;> rfl
  have b : (1:Fin 3).removeNth ![u,v,w] = ![u,w] := by funext i; fin_cases i <;> rfl
  have c : (2:Fin 3).removeNth ![u,v,w] = ![u,v] := by funext i; fin_cases i <;> rfl
  have e : fderiv ℝ B x v ![w,u] = -fderiv ℝ B x v ![u,w] := by
    have h : ![w,u] = ![u,w] ∘ Equiv.swap (0:Fin 2) 1 := by
      funext i
      fin_cases i <;> simp
    rw [h]
    exact (fderiv ℝ B x v).toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_three,a,b,c,e]
  simp

def pull (D : F → E) (A : Alt E q) (v : Fin q → F) := A (fun i => D (v i))

lemma pull_deriv (D : F → E) (A : AmbientForm E q) (x : E) :
    pull D (extDeriv A x) = alt (fun u => pull D (fderiv ℝ A x (D u))) := by
  funext v
  rw [pull,extDeriv,alternatizeUncurryFin_apply,alt]
  exact Finset.sum_congr rfl fun i _ => rfl

lemma pull_mul (D : F → E) (A : Alt E 2) (B : Alt E q) (v : Fin (q+2) → F) :
    2 * pull D (mul₂ A B) v =
    alt (fun u => alt (fun w t => A ![D u,D w] * pull D B t)) v := by
  rw [doubled _ (fun u v => exchange A (D u) (D v)),pull,mul₂_apply]
  rfl

lemma left_flat (D : F → E) {A : AmbientForm E 2}
    (h : ∀ v : Fin 3 → F, extDeriv A x (fun i => D (v i)) = 0) (B : Alt E q) :
    alt (fun u => pull D (mul₂ (fderiv ℝ A x (D u)) B)) = 0 := by
  let g (u v w : F) (t : Fin q → F) := fderiv ℝ A x (D u) ![D v,D w] * pull D B t
  have z : tri g = 0 := by
    apply tri_cyclic
    intro u v w t
    have m := h ![u,v,w]
    rw [show (fun i => D (![u,v,w] i)) = ![D u,D v,D w] from by
      funext i; fin_cases i <;> rfl,three] at m
    simp only [g,← add_mul,m,zero_mul]
  funext v
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [Pi.zero_apply,mul_zero,←alt_mul]
  simp_rw [pull_mul]
  exact congrFun z v

lemma right_flat (D : F → E) (A : Alt E 2) {B : AmbientForm E q}
    (h : ∀ v : Fin (q+1) → F, extDeriv B x (fun i => D (v i)) = 0) :
    alt (fun u => pull D (mul₂ A (fderiv ℝ B x (D u)))) = 0 := by
  funext v
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [Pi.zero_apply,mul_zero,←alt_mul]
  simp_rw [pull_mul]
  exact congrFun (tri_flat (fun y z => A ![D y,D z])
    (fun u => pull D (fderiv ℝ B x (D u))) (by rw [←pull_deriv]; exact funext h)) v

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

open PairedWedge

lemma closed_mul [FiniteDimensional ℝ E] (D : F → E) {A : AmbientForm E 2}
    {B : AmbientForm E q} (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B)
    (ha : ∀ v : Fin 3 → F, extDeriv A x (fun i => D (v i)) = 0)
    (hb : ∀ v : Fin (q+1) → F, extDeriv B x (fun i => D (v i)) = 0)
    (v : Fin (q+2+1) → F) : extDeriv (lift₂ A B) x (fun i => D (v i)) = 0 := by
  change pull D (extDeriv (lift₂ A B) x) v = 0
  rw [pull_deriv]
  simp_rw [lift_deriv sa sb]
  have eq := alt_add (fun u => pull D (mul₂ (fderiv ℝ A x (D u)) (B x)))
    (fun u => pull D (mul₂ (A x) (fderiv ℝ B x (D u))))
  rw [left_flat D ha,right_flat D _ hb,add_zero] at eq
  exact congrFun eq v

def power (W H : AmbientForm E 2) : ∀ m : ℕ, AmbientForm E (2*(m+1)) :=
  Nat.rec (motive:=fun m => AmbientForm E (2*(m+1))) H (fun _ A => lift₂ W A)

lemma power_succ (W H : AmbientForm E 2) (m : ℕ) :
    power W H (m+1) = lift₂ W (power W H m) := rfl

theorem powers : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro n r X hx hr d E Z W hw zw G H zh
  refine ⟨power W H,rfl,?_,?_⟩
  · intro m hm q x v
    exact mul₂_apply _ _ _
  intro m hm
  clear hm
  induction m with
  | zero => exact zh
  | succ m ih =>
    rw [power_succ]
    refine ⟨lift_sm zw.1 ih.1,fun U g hg t ht => ?_⟩
    exact closed_mul _ zw.1 ih.1 (zw.2 U g hg t ht) (ih.2 U g hg t ht)

end
end Raising

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  exact Raising.powers
