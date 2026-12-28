import OMAStatements.S_arxiv_2006_05362
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.Tactic.FinCases
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Finsupp.Basic

/-!
# An integral cobar zigzag through a nonflat coalgebra

Two reduced Kan complexes have equivalent cobar complexes but different
mod-17 cohomology operations. We construct the intermediary over a rational
model with a divisible torsion kernel. Its reduced tensor powers of length
at least two agree with those of the rational model.

The examples use arithmetic gluing of sign quotients of Eilenberg–Mac Lane
spaces. The last part constructs a cyclic cohomology operation directly on
simplicial cochains and detects its coefficient on the two-sphere.

This refutes the stated equivalence. It does not contradict the result
with projective intermediaries in Rivera, Wierstra and Zeinalian, §7.
-/
open scoped TensorProduct
open TensorProduct
open CategoryTheory
universe u v
noncomputable section
namespace IntCobar
open OMA.S_arxiv_2006_05362 Opposite
open scoped Simplicial

/-- Additive divisibility in a form that descends to arbitrary quotients. -/
def DivAll (M:Type*) [AddCommGroup M]:Prop:=
  ∀ n:ℤ, n≠0 → ∀ x:M, ∃ y:M, n•y=x

section
variable {M N U V:Type*} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup U] [AddCommGroup V]

def TorKer (f:M →ₗ[ℤ] U):Prop:=
  ∀ x:M, f x=0 → ∃ n:ℤ, n≠0∧n•x=0

lemma div_image (f:M →ₗ[ℤ] N) (hs:Function.Surjective f) (h:DivAll M):
    DivAll N:=by
  intro n hn z
  obtain ⟨x, rfl⟩:=hs z
  obtain ⟨y, hy⟩:=h n hn x
  exact ⟨f y, by rw [← map_zsmul, hy]⟩

lemma torsion_tmul (hN:DivAll N) (x:M) (y:N)
    (hx:∃ n:ℤ, n≠0∧n•x=0):x ⊗ₜ[ℤ] y=0:=by
  obtain ⟨n, hn, h⟩:=hx
  obtain ⟨z, rfl⟩:=hN n hn y
  rw [← TensorProduct.smul_tmul, h, zero_tmul]

lemma tmul_torsion (hM:DivAll M) (x:M) (y:N)
    (hy:∃ n:ℤ, n≠0∧n•y=0):x ⊗ₜ[ℤ] y=0:=by
  obtain ⟨n, hn, h⟩:=hy
  obtain ⟨z, rfl⟩:=hM n hn x
  rw [TensorProduct.smul_tmul, h, tmul_zero]

lemma tensor_bij (f:M →ₗ[ℤ] U) (g:N →ₗ[ℤ] V)
    (hf:Function.Surjective f) (hg:Function.Surjective g)
    (tf:TorKer f) (tg:TorKer g) (dm:DivAll M) (dn:DivAll N):
    Function.Bijective (TensorProduct.map f g):=by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, TensorProduct.map_surjective hf hg⟩
  rw [TensorProduct.map_ker f.exact_subtype_ker_map hf g.exact_subtype_ker_map hg]
  have h₁:LinearMap.lTensor M (LinearMap.ker g).subtype=0:=by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.lTensor_tmul]
    exact tmul_torsion dm x y.val (tg y.val y.property)
  have h₂:LinearMap.rTensor N (LinearMap.ker f).subtype=0:=by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.rTensor_tmul]
    exact torsion_tmul dn x.val y (tf x.val x.property)
  rw [h₁, h₂, LinearMap.range_zero, LinearMap.range_zero, sup_idem]

lemma div_tensor (hM:DivAll M):DivAll (M ⊗[ℤ] N):=by
  intro n hn t
  induction t using TensorProduct.induction_on with
  | zero=>exact ⟨0, smul_zero _⟩
  | tmul x y =>
    obtain ⟨z, rfl⟩:=hM n hn x
    exact ⟨z ⊗ₜ[ℤ] y, TensorProduct.smul_tmul' n z y⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩:=ha
    obtain ⟨y, rfl⟩:=hb
    exact ⟨x+y, smul_add ..⟩

lemma div_extension (f:M →ₗ[ℤ] U) (hf:Function.Surjective f)
    (dU:DivAll U) (dk:DivAll (LinearMap.ker f)):DivAll M:=by
  intro n hn x
  obtain ⟨u, hu⟩:=dU n hn (f x)
  obtain ⟨y, rfl⟩:=hf u
  have hy:x - n•y∈LinearMap.ker f:=by
    rw [LinearMap.mem_ker, map_sub, map_zsmul, hu, sub_self]
  obtain ⟨z, hz⟩:=dk n hn ⟨_, hy⟩
  have he:n•z.val=x - n•y:=congrArg Subtype.val hz
  exact ⟨z.val + y, by rw [smul_add, he, sub_add_cancel]⟩

end

local instance (priority:=2000) tensorModule (M N:Type*) [AddCommGroup M] [AddCommGroup N]:
    Module ℤ (M ⊗[ℤ] N):=TensorProduct.instModule

structure Red (M:Type*) [AddCommGroup M] where
  delta:M →ₗ[ℤ] M ⊗[ℤ] M
  cocomm:∀ x, TensorProduct.comm ℤ M M (delta x)=delta x
  coassoc:∀ x, TensorProduct.assoc ℤ M M M (delta.rTensor M (delta x)) =
      delta.lTensor M (delta x)

section
variable {M N:Type*} [AddCommGroup M] [AddCommGroup N]

structure Cover (M N:Type*) [AddCommGroup M] [AddCommGroup N] where
  f:M →ₗ[ℤ] N
  surj:Function.Surjective f
  tor:TorKer f
  divisible:DivAll M
namespace Cover
variable (p:Cover M N)

lemma bij2:Function.Bijective (TensorProduct.map p.f p.f):=
  tensor_bij p.f p.f p.surj p.surj p.tor p.tor p.divisible p.divisible

lemma bij3:
    Function.Bijective (TensorProduct.map p.f (TensorProduct.map p.f p.f)):=by
  apply tensor_bij _ _ p.surj p.bij2.2 p.tor _ p.divisible (div_tensor p.divisible)
  intro x hx
  have hz:=p.bij2.1 (hx.trans (map_zero _).symm)
  exact ⟨1, one_ne_zero, by rw [hz, smul_zero]⟩

def lift (d:Red N):M →ₗ[ℤ] M ⊗[ℤ] M:=
  (LinearEquiv.ofBijective (TensorProduct.map p.f p.f) p.bij2).symm.toLinearMap ∘ₗ
    d.delta∘ₗp.f

lemma proj (d:Red N) (x:M):
    TensorProduct.map p.f p.f (p.lift d x)=d.delta (p.f x):=
  (LinearEquiv.ofBijective _ p.bij2).apply_symm_apply _

lemma lift_cocomm (d:Red N) (x:M):
    TensorProduct.comm ℤ M M (p.lift d x)=p.lift d x:=by
  have h (t:M ⊗[ℤ] M):TensorProduct.map p.f p.f (TensorProduct.comm ℤ M M t) =
      TensorProduct.comm ℤ N N (TensorProduct.map p.f p.f t):=by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul=>simp
    | add a b ha hb=>simp only [map_add, ha, hb]
  apply p.bij2.1
  rw [h, p.proj, d.cocomm]

lemma lift_coassoc (d:Red N) (x:M):
    TensorProduct.assoc ℤ M M M ((p.lift d).rTensor M (p.lift d x)) =
      (p.lift d).lTensor M (p.lift d x):=by
  let f₂:=TensorProduct.map p.f p.f
  let f₃:=TensorProduct.map p.f f₂
  have a (t:M ⊗[ℤ] M):f₃ (TensorProduct.assoc ℤ M M M ((p.lift d).rTensor M t)) =
      TensorProduct.assoc ℤ N N N (d.delta.rTensor N (f₂ t)):=by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | add a b ha hb=>simp only [map_add, ha, hb]
    | tmul u v =>
      have a' (z:M ⊗[ℤ] M):
          f₃ (TensorProduct.assoc ℤ M M M (z ⊗ₜ[ℤ] v)) =
          TensorProduct.assoc ℤ N N N (f₂ z ⊗ₜ[ℤ] p.f v):=by
        induction z using TensorProduct.induction_on with
        | zero=>simp
        | tmul=>simp [f₃, f₂]
        | add a b ha hb=>simp only [map_add, add_tmul, ha, hb]
      rw [LinearMap.rTensor_tmul, a']
      simp [f₂, p.proj]
  have b (t:M ⊗[ℤ] M):
      f₃ ((p.lift d).lTensor M t)=d.delta.lTensor N (f₂ t):=by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul=>simp [f₃, f₂, p.proj]
    | add a b ha hb=>simp only [map_add, ha, hb]
  apply p.bij3.1
  rw [a, b]
  change TensorProduct.assoc ℤ N N N
    (d.delta.rTensor N (TensorProduct.map p.f p.f (p.lift d x))) =
    d.delta.lTensor N (TensorProduct.map p.f p.f (p.lift d x))
  rw [p.proj, d.coassoc]

def liftRed (d:Red N):Red M:=
  ⟨p.lift d, p.lift_cocomm d, p.lift_coassoc d⟩
end Cover
end
namespace Red
section
variable {M:Type u} [AddCommGroup M] (d:Red M)

def base (M:Type*) [AddCommGroup M]:ℤ × M:=(1,0)
abbrev inc (M:Type*) [AddCommGroup M]:=LinearMap.inr ℤ ℤ M
abbrev pair (M:Type*) [AddCommGroup M]:=TensorProduct.map (inc M) (inc M)

def full:(ℤ × M) →ₗ[ℤ] (ℤ × M) ⊗[ℤ] (ℤ × M):=
  TensorProduct.mk ℤ _ _ (base M) +
  ((TensorProduct.mk ℤ _ _).flip (base M)∘ₗinc M +
    pair M∘ₗd.delta)∘ₗLinearMap.snd ℤ ℤ M

lemma full_eq (x:ℤ × M):
    d.full x=base M ⊗ₜ[ℤ] x + (inc M x.2 ⊗ₜ[ℤ] base M + pair M (d.delta x.2)):=rfl

lemma full_base:d.full (base M)=base M ⊗ₜ[ℤ] base M:=by
  rw [full_eq]
  simp only [show (base M).2=0 from rfl, map_zero, zero_tmul, add_zero]

lemma full_inc (x:M):d.full (inc M x) =
    base M ⊗ₜ[ℤ] inc M x + (inc M x ⊗ₜ[ℤ] base M + pair M (d.delta x)):=rfl

lemma full_comm (x:ℤ × M):
    TensorProduct.comm ℤ _ _ (d.full x)=d.full x:=by
  have h (z:M ⊗[ℤ] M):
      TensorProduct.comm ℤ _ _ (pair M z)=pair M (TensorProduct.comm ℤ _ _ z):=by
    induction z using TensorProduct.induction_on with
    | zero=>simp
    | tmul=>simp [pair]
    | add a b ha hb=>simp only [map_add, ha, hb]
  have hx:x=x.1•base M + inc M x.2:=by ext <;> simp [base, inc]
  conv_lhs=>rw [hx]
  conv_rhs=>rw [hx]
  simp only [map_add, map_zsmul, full_base, full_inc, comm_tmul, h, d.cocomm]
  abel

lemma delta_pair (t:M ⊗[ℤ] M):
    TensorProduct.assoc ℤ _ _ _ (d.full.rTensor _ (pair M t)) +
        TensorProduct.assoc ℤ _ _ _ (pair M t ⊗ₜ[ℤ] base M) +
        TensorProduct.map (inc M) (pair M) (d.delta.lTensor M t) =
    base M ⊗ₜ[ℤ] pair M t + d.full.lTensor _ (pair M t) +
        TensorProduct.map (inc M) (pair M)
          (TensorProduct.assoc ℤ _ _ _ (d.delta.rTensor M t)):=by
  have h (v:M) (z:M ⊗[ℤ] M):
      TensorProduct.assoc ℤ _ _ _ (pair M z ⊗ₜ[ℤ] inc M v) =
      TensorProduct.map (inc M) (pair M) (TensorProduct.assoc ℤ _ _ _ (z ⊗ₜ[ℤ] v)):=by
    induction z using TensorProduct.induction_on with
    | zero=>simp
    | tmul=>simp [pair]
    | add a b ha hb=>simp only [map_add, add_tmul, ha, hb]
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | add a b ha hb =>
    simp only [map_add, add_tmul, tmul_add]
    exact (by
      rw [show ∀ a b c d e f:(ℤ × M) ⊗[ℤ] ((ℤ × M) ⊗[ℤ] (ℤ × M)),
        (a+b)+(c+d)+(e+f)=(a+c+e)+(b+d+f) from by intros; abel, ha, hb]
      abel)
  | tmul a b =>
    have hp:pair M (a ⊗ₜ[ℤ] b)=inc M a ⊗ₜ[ℤ] inc M b:=rfl
    rw [hp]
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, full_inc, add_tmul, tmul_add,
      map_add, TensorProduct.assoc_tmul, TensorProduct.map_tmul]
    rw [h]
    abel

lemma full_coassoc (x:ℤ × M):
    TensorProduct.assoc ℤ _ _ _ (d.full.rTensor _ (d.full x)) =
      d.full.lTensor _ (d.full x):=by
  have h:=d.delta_pair (d.delta x.2)
  rw [d.coassoc] at h
  replace h:=add_right_cancel h
  rw [full_eq]
  simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, full_base, full_inc,
    add_tmul, TensorProduct.assoc_tmul]
  rw [d.full_eq x, tmul_add, tmul_add]
  conv_lhs=>simp only [add_assoc]
  rw [
      add_comm (TensorProduct.assoc ℤ _ _ _ (pair M (d.delta x.2) ⊗ₜ[ℤ] base M)), h]
  abel

def eps (M:Type*) [AddCommGroup M]:=LinearMap.fst ℤ ℤ M

lemma eps_left (t:M ⊗[ℤ] M):(eps M).rTensor _ (pair M t)=0:=by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | add a b ha hb=>simp only [map_add, ha, hb, add_zero]
  | tmul=>simp [eps, pair, inc]

lemma eps_right (t:M ⊗[ℤ] M):(eps M).lTensor _ (pair M t)=0:=by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | add a b ha hb=>simp only [map_add, ha, hb, add_zero]
  | tmul=>simp [eps, pair, inc]

abbrev coal:Coalgebra ℤ (ℤ × M) where
  comul:=d.full
  counit:=eps M
  coassoc:=LinearMap.ext d.full_coassoc
  rTensor_counit_comp_comul:=by
    apply LinearMap.ext
    intro x
    change (eps M).rTensor _ (d.full x)=1 ⊗ₜ[ℤ] x
    rw [d.full_eq, map_add, map_add, eps_left]
    simp [eps, inc, base]
  lTensor_counit_comp_comul:=by
    apply LinearMap.ext
    intro x
    change (eps M).lTensor _ (d.full x)=x ⊗ₜ[ℤ] (1:ℤ)
    rw [d.full_eq, map_add, map_add, eps_right]
    have hx:x=x.1•base M + inc M x.2:=by ext <;> simp [base, inc]
    conv_rhs=>rw [hx]
    rw [add_tmul, TensorProduct.smul_tmul]
    simp [eps, inc, base]

def obj:CoalgCat ℤ:=by
  letI:=d.coal
  exact CoalgCat.of ℤ (ℤ × M)

lemma obj_cocomm:Coalgebra.IsCocomm ℤ d.obj:=
  ⟨LinearMap.ext d.full_comm⟩
variable {N:Type u} [AddCommGroup N] (e:Red N)

def arrow (f:M →ₗ[ℤ] N)
    (hf:∀ x, TensorProduct.map f f (d.delta x)=e.delta (f x)):
    d.obj ⟶ e.obj:=by
  letI:=d.coal
  letI:=e.coal
  let g:=(LinearMap.id:ℤ →ₗ[ℤ] ℤ).prodMap f
  have h (t:M ⊗[ℤ] M):
      TensorProduct.map g g (pair M t)=pair N (TensorProduct.map f f t):=by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul=>rfl
    | add a b ha hb=>simp only [map_add, ha, hb]
  refine CoalgCat.ofHom (CoalgHom.mk g rfl ?_)
  apply LinearMap.ext
  intro x
  change TensorProduct.map g g (d.full x)=e.full (g x)
  rw [d.full_eq, e.full_eq, map_add, map_add, h, hf, map_tmul, map_tmul]
  rw [show g (base M)=base N by simp [g, base]]
  rfl
end
end Red
namespace Free
open Finsupp

section
variable (I:Type*) (A:Type*) [AddCommGroup A] [One A]

def diag:(I →₀ A) →ₗ[ℤ] (I →₀ A) ⊗[ℤ] (I →₀ A):=
  Finsupp.lsum ℤ fun i =>
    (TensorProduct.mk ℤ _ _).flip (single i 1)∘ₗFinsupp.lsingle i

lemma diag_single (i:I) (a:A):diag I A (single i a) =
    single i a ⊗ₜ[ℤ] single i (1:A):=by
  rw [diag, lsum_single]
  rfl

lemma diag_coassoc (x:I →₀ A):
    TensorProduct.assoc ℤ _ _ _ ((diag I A).rTensor _ (diag I A x)) =
      (diag I A).lTensor _ (diag I A x):=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add a b ha hb=>simp only [map_add, ha, hb]
  | single i a=>simp only [diag_single, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]

def red (h:∀ a:A, a ⊗ₜ[ℤ] (1:A)=(1:A) ⊗ₜ[ℤ] a):Red (I →₀ A) where
  delta:=diag I A
  coassoc:=diag_coassoc I A
  cocomm x:=by
    induction x using Finsupp.induction_linear with
    | zero=>simp
    | add a b ha hb=>simp only [map_add, ha, hb]
    | single i a =>
      rw [diag_single, TensorProduct.comm_tmul]
      let f:A →ₗ[ℤ] I →₀ A:=Finsupp.lsingle i
      exact congrArg (TensorProduct.map f f) (h a).symm

def integral:Red (I →₀ ℤ):=red I ℤ (fun a=>by
  simpa using TensorProduct.smul_tmul (R:=ℤ) a (1:ℤ) (1:ℤ))

def rational:Red (I →₀ ℚ):=red I ℚ (fun a=>by
  simpa using TensorProduct.smul_tmul (R:=ℤ) a (1:ℚ) (1:ℚ))

lemma div_rat:DivAll (I →₀ ℚ):=by
  intro n hn x
  refine ⟨(n:ℚ)⁻¹•x, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast hn
end
end Free
namespace Patch

structure Allowed where
  ok:ℕ → Prop
  one:ok 1
  mul:∀ {m n}, ok m → ok n → ok (m*n)
  nz:∀ {m}, ok m → m≠0
variable (S:Allowed)

def loc:Subring ℚ where
  carrier:={x:ℚ | ∃ n:ℕ, S.ok n∧∃ a:ℤ, (n:ℚ)*x=a}
  zero_mem':=⟨1,S.one,0,by simp⟩
  one_mem':=⟨1,S.one,1,by simp⟩
  add_mem':=by
    rintro x y ⟨m,hm,a,ha⟩ ⟨n,hn,b,hb⟩
    refine ⟨m*n,S.mul hm hn,(n:ℤ)*a + (m:ℤ)*b,?_⟩
    push_cast
    rw [← ha,← hb];ring
  mul_mem':=by
    rintro x y ⟨m,hm,a,ha⟩ ⟨n,hn,b,hb⟩
    refine ⟨m*n,S.mul hm hn,a*b,?_⟩
    push_cast
    rw [← ha,← hb];ring
  neg_mem':=by
    rintro x ⟨m,hm,a,ha⟩
    exact ⟨m,hm,-a,by rw [mul_neg,ha,Int.cast_neg]⟩

def dyad:Allowed where
  ok n:=∃ k:ℕ, n=2^k
  one:=⟨0,rfl⟩
  mul:=by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i+j,(pow_add _ _ _).symm⟩
  nz:=by rintro _ ⟨i,rfl⟩;exact pow_ne_zero _ (by decide)

def away:Allowed where
  ok n:=∃ a b:ℕ, n=2^a*17^b
  one:=⟨0,0,rfl⟩
  mul:=by
    rintro _ _ ⟨i,k,rfl⟩ ⟨j,l,rfl⟩
    exact ⟨i+j,k+l,by rw [pow_add,pow_add];ring⟩
  nz:=by
    rintro _ ⟨i,k,rfl⟩
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))

lemma prime17:Nat.Prime 17:=by decide

def focus:Allowed where
  ok n:=¬ 17 ∣ n
  one:=by decide
  mul:=fun ha hb he=>(prime17.dvd_mul.mp he).elim ha hb
  nz:=fun h e=>h (by rw [e];exact dvd_zero _)

abbrev L:=↥(loc dyad)
abbrev A:=↥(loc away)
abbrev B:=↥(loc focus)

lemma unit {n:ℕ} (h:S.ok n):IsUnit (n:loc S):=by
  have hn:(n:ℚ)≠0:=by exact_mod_cast S.nz h
  let a:loc S:=⟨(n:ℚ)⁻¹,n,h,1,by rw [mul_inv_cancel₀ hn,Int.cast_one]⟩
  have e:(n:loc S)*a=1:=by
    apply Subtype.ext
    change ((n:loc S):ℚ) * (n:ℚ)⁻¹=1
    rw [Subring.coe_natCast,mul_inv_cancel₀ hn]
  exact ⟨⟨n,a,e,(mul_comm _ _).trans e⟩,rfl⟩

lemma clear (x:loc S):∃ n:ℕ, S.ok n∧∃ a:ℤ, (n:loc S)*x=a:=by
  obtain ⟨n,hn,a,h⟩:=x.property
  exact ⟨n,hn,a,Subtype.ext (by push_cast;exact h)⟩

lemma dyad_away (x:ℚ) (h:x∈loc dyad):x∈loc away:=by
  obtain ⟨n,⟨a,rfl⟩,he⟩:=h
  exact ⟨_,⟨a,0,by simp⟩,he⟩

lemma dyad_focus (x:ℚ) (h:x∈loc dyad):x∈loc focus:=by
  obtain ⟨n,⟨a,rfl⟩,he⟩:=h
  exact ⟨_,fun hd=>(show ¬17 ∣ 2 by decide) (prime17.dvd_of_dvd_pow hd),he⟩

def intoA:L →+* A:=Subring.inclusion (fun {x}=>dyad_away x)
def intoB:L →+* B:=Subring.inclusion (fun {x}=>dyad_focus x)
end Patch
namespace Twist

def lattice:Submodule ℤ ℚ where
  carrier:=(Patch.loc Patch.dyad).carrier
  zero_mem':=(Patch.loc Patch.dyad).zero_mem
  add_mem':=(Patch.loc Patch.dyad).add_mem
  smul_mem':=fun z _ h=>(Patch.loc Patch.dyad).zsmul_mem h z
abbrev Lat:=Patch.L
abbrev A:=ℚ ⧸ lattice
def modZ:ℚ →ₗ[ℤ] A:=lattice.mkQ

lemma modZ_eq_zero (x:ℚ):modZ x=0↔∃ a:Lat, (a:ℚ)=x:=by
  rw [modZ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h=>⟨⟨x,h⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.property⟩

lemma int_mem (z:ℤ):(z:ℚ)∈lattice:=by
  have h:(1:ℚ)∈lattice:=(Patch.loc Patch.dyad).one_mem
  simpa using lattice.smul_mem z h

lemma tor (x:A):∃ n:ℤ, n≠0∧n•x=0:=by
  obtain ⟨q, rfl⟩:=lattice.mkQ_surjective x
  refine ⟨q.den, by exact_mod_cast q.den_ne_zero, ?_⟩
  change (q.den:ℤ)•modZ q=0
  rw [← map_zsmul, modZ_eq_zero]
  refine ⟨⟨q.num,int_mem q.num⟩, ?_⟩
  simp

lemma divA:DivAll A:=by
  apply div_image modZ lattice.mkQ_surjective
  intro n hn x
  refine ⟨(n:ℚ)⁻¹•x, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast hn

lemma tor_finite {I:Type*} [Fintype I] (x:I → A):∃ n:ℤ, n≠0∧n•x=0:=by
  classical
  choose b hb he using fun i=>tor (x i)
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _=>hb i), ?_⟩
  funext i
  obtain ⟨c, hc⟩:=Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  rw [hc, mul_comm, Pi.smul_apply, mul_smul, he, smul_zero]
  rfl

abbrev Vert (n:ℕ):=Fin (n+1)
abbrev Tri (n:ℕ):=
  {t:Vert n × Vert n × Vert n // 0 < t.1∧t.1 < t.2.1∧t.2.1 < t.2.2}
abbrev M (I:Type u) (n:ℕ):=(I →₀ ℚ) × (Tri n → A)

def proj (I:Type u) (n:ℕ):Cover (M I n) (I →₀ ℚ) where
  f:=LinearMap.fst ℤ _ _
  surj x:=⟨(x,0), rfl⟩
  tor x hx:=by
    obtain ⟨a,b⟩:=x
    change a=0 at hx
    subst a
    obtain ⟨c,hc,he⟩:=tor_finite b
    exact ⟨c, hc, Prod.ext (smul_zero c) he⟩
  divisible m hm x:=by
    obtain ⟨a,ha⟩:=Free.div_rat I m hm x.1
    choose b hb using fun i=>divA m hm (x.2 i)
    exact ⟨(a,b), Prod.ext ha (funext hb)⟩
end Twist
namespace Twist

abbrev C4 (n:ℕ):=Vert n → Vert n → Vert n → Vert n → Vert n → ℚ

def Norm4 {n:ℕ} (z:C4 n):Prop:=
  ∀ i j k l m, ¬ (i < j∧j < k∧k < l∧l < m) → z i j k l m=0

def Closed4 {n:ℕ} (z:C4 n):Prop:=
  ∀ a b c d e f, a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f →
    z b c d e f=z a c d e f - z a b d e f + z a b c e f - z a b c d f + z a b c d e

def K (n:ℕ):Submodule ℚ (C4 n) where
  carrier:={z | Norm4 z∧Closed4 z}
  zero_mem':=by
    constructor
    · intro i j k l m _; rfl
    · intro a b c d e f _ _ _ _ _; simp
  add_mem':=by
    intro z w hz hw
    constructor
    · intro i j k l m h
      simp [hz.1 i j k l m h, hw.1 i j k l m h]
    · intro a b c d e f h₁ h₂ h₃ h₄ h₅
      simp only [Pi.add_apply, hz.2 a b c d e f h₁ h₂ h₃ h₄ h₅, hw.2 a b c d e f h₁ h₂ h₃ h₄ h₅]
      abel
  smul_mem':=by
    intro r z hz
    constructor
    · intro i j k l m h
      simp [hz.1 i j k l m h]
    · intro a b c d e f h₁ h₂ h₃ h₄ h₅
      simp only [Pi.smul_apply, hz.2 a b c d e f h₁ h₂ h₃ h₄ h₅, smul_sub, smul_add]
variable {m n p:ℕ}

lemma van (z:K n):Norm4 z.val:=z.property.1
lemma coc (z:K n):Closed4 z.val:=z.property.2

def pullK (f:Vert m →o Vert n):K n →ₗ[ℚ] K m where
  toFun z:=⟨fun a b c d e=>z.val (f a) (f b) (f c) (f d) (f e), by
    constructor
    · intro a b c d e h
      apply van
      exact fun h'=>h ⟨f.monotone.reflect_lt h'.1, f.monotone.reflect_lt h'.2.1,
        f.monotone.reflect_lt h'.2.2.1, f.monotone.reflect_lt h'.2.2.2⟩
    · intro a b c d e t h₁ h₂ h₃ h₄ h₅
      exact coc z _ _ _ _ _ _ (f.monotone h₁) (f.monotone h₂) (f.monotone h₃)
        (f.monotone h₄) (f.monotone h₅)⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

abbrev Idx (n:ℕ):=ULift.{u} {z:K n // z≠0}
abbrev V (n:ℕ):=Idx.{u} n →₀ ℚ
abbrev D (n:ℕ):=M (Idx.{u} n) n

def eval (n:ℕ):V.{u} n →ₗ[ℚ] K n:=
  Finsupp.linearCombination ℚ (fun z:Idx.{u} n=>z.down.val)
open scoped Classical in
def atom (z:K n) (r:ℚ):V.{u} n:=
  if h:z≠0 then Finsupp.single ⟨⟨z,h⟩⟩ r else 0

lemma atom_ne (z:Idx.{u} n) (r:ℚ):atom z.down.val r=Finsupp.single z r:=by
  simp [atom, z.down.property]

lemma atom_zero (r:ℚ):atom (0:K n) r=0:=by simp [atom]

lemma eval_atom (z:K n) (r:ℚ):eval n (atom z r)=r•z:=by
  by_cases h:z=0
  · subst z; simp [atom_zero]
  simp [atom, h, eval]

def pullV (f:Vert m →o Vert n):V.{u} n →ₗ[ℚ] V.{u} m:=
  Finsupp.linearCombination ℚ (fun z:Idx.{u} n=>atom (pullK f z.down.val) 1)

lemma pullV_atom (f:Vert m →o Vert n) (z:K n) (r:ℚ):
    pullV f (atom z r)=atom (pullK f z) r:=by
  by_cases h:z=0
  · subst z; simp [atom_zero]
  by_cases g:pullK f z=0
  · simp [pullV, atom, h, g]
  simp [pullV, atom, h, g, Finsupp.smul_single]

lemma eval_pull (f:Vert m →o Vert n) (r:V.{u} n):
    eval m (pullV f r)=pullK f (eval n r):=by
  induction r using Finsupp.induction_linear with
  | zero=>simp
  | add x y hx hy=>simp only [map_add, hx, hy]
  | single z a=>rw [← atom_ne, pullV_atom, eval_atom, eval_atom, map_smul]

lemma pull_delta (f:Vert m →o Vert n) (r:V.{u} n):
    TensorProduct.map ((pullV f).restrictScalars ℤ) ((pullV f).restrictScalars ℤ)
      ((Free.rational (Idx.{u} n)).delta r) =
    (Free.rational (Idx.{u} m)).delta (pullV f r):=by
  induction r using Finsupp.induction_linear with
  | zero=>simp
  | add x y hx hy=>simp only [map_add, hx, hy]
  | single z a =>
    change TensorProduct.map _ _ (Free.diag _ _ _)=Free.diag _ _ _
    rw [Free.diag_single, TensorProduct.map_tmul]
    simp only [LinearMap.restrictScalars_apply, ← atom_ne, pullV_atom]
    by_cases h:pullK f z.down.val=0
    · simp [h, atom_zero]
    simp [atom, h, Free.diag_single]
end Twist
namespace Twist
variable {m n p:ℕ}

def val3 (a:Tri n → A) (i j k:Vert n):A:=
  if h:0 < i∧i < j∧j < k then a ⟨(i,j,k),h⟩ else 0

lemma val3_add (a b:Tri n → A) (i j k:Vert n):
    val3 (a+b) i j k=val3 a i j k + val3 b i j k:=by
  unfold val3
  split <;> simp

def B (d:D.{u} n) (i j k l:Vert n):A:=
  modZ ((eval n d.1).val 0 i j k l) +
    (val3 d.2 j k l - val3 d.2 i k l + val3 d.2 i j l - val3 d.2 i j k)

lemma B_add (a b:D.{u} n) (i j k l:Vert n):
    B (a+b) i j k l=B a i j k l + B b i j k l:=by
  simp only [B, Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, Pi.add_apply, val3_add]
  abel

lemma B_zero₀ (a:D.{u} n) (i j k:Vert n):B a 0 i j k=val3 a.2 i j k:=by
  rw [B, van _ _ _ _ _ _ (by simp)]
  simp [val3]

lemma B_rep (d:D.{u} n) (i j k l:Vert n) (h:i=j ∨ j=k ∨ k=l):
    B d i j k l=0:=by
  rcases h with rfl|rfl|rfl <;> rw [B, van _ _ _ _ _ _ (by simp)] <;> simp [val3]

lemma B_coc (x:D.{u} n) (a b c d e:Vert n) (h₁:a ≤ b) (h₂:b ≤ c)
    (h₃:c ≤ d) (h₄:d ≤ e):
    B x b c d e=modZ ((eval n x.1).val a b c d e) +
      (B x a c d e - B x a b d e + B x a b c e - B x a b c d):=by
  simp only [B, coc _ 0 a b c d e (Fin.zero_le _) h₁ h₂ h₃ h₄, map_add, map_sub]
  abel

def pullP (f:Vert m →o Vert n) (x:D.{u} n) (t:Tri m):A:=
  B x (f 0) (f t.val.1) (f t.val.2.1) (f t.val.2.2)

lemma val3_pull (f:Vert m →o Vert n) (x:D.{u} n) (i j k:Vert m)
    (h:i ≤ j) (h':j ≤ k):
    val3 (pullP f x) i j k=B x (f 0) (f i) (f j) (f k):=by
  unfold val3
  split
  · rfl
  · rename_i bad
    symm
    apply B_rep
    have hd:(0:Vert m)=i ∨ i=j ∨ j=k:=by
      by_contra! hne
      exact bad ⟨lt_of_le_of_ne (Fin.zero_le i) hne.1, lt_of_le_of_ne h hne.2.1, lt_of_le_of_ne h' hne.2.2⟩
    exact hd.imp (congrArg f) (fun t=>t.imp (congrArg f) (congrArg f))

def pullD (f:Vert m →o Vert n):D.{u} n →ₗ[ℤ] D.{u} m:=
  AddMonoidHom.toIntLinearMap
    { toFun:=fun x=>(pullV f x.1, pullP f x)
      map_zero':=by
        apply Prod.ext
        · exact map_zero (pullV f)
        · funext t
          simp [pullP, B, val3]
      map_add':=by
        intro x y
        exact Prod.ext (map_add (pullV f) x.1 y.1) (funext fun t=>B_add x y _ _ _ _) }

lemma B_pull (f:Vert m →o Vert n) (x:D.{u} n) (i j k l:Vert m)
    (h₁:i ≤ j) (h₂:j ≤ k) (h₃:k ≤ l):
    B (pullD f x) i j k l=B x (f i) (f j) (f k) (f l):=by
  change B (pullV f x.1, pullP f x) i j k l=_
  rw [B]
  dsimp only
  rw [eval_pull, val3_pull f x j k l h₂ h₃, val3_pull f x i k l (h₁.trans h₂) h₃,
    val3_pull f x i j l h₁ (h₂.trans h₃), val3_pull f x i j k h₁ h₂]
  exact (B_coc x (f 0) _ _ _ _ (f.monotone (Fin.zero_le i))
    (f.monotone h₁) (f.monotone h₂) (f.monotone h₃)).symm

lemma pullV_id (r:V.{u} n):pullV (OrderHom.id:Vert n →o Vert n) r=r:=by
  induction r using Finsupp.induction_linear with
  | zero=>simp
  | add x y hx hy=>simp only [map_add, hx, hy]
  | single z a =>
    rw [← atom_ne, pullV_atom]
    rfl

lemma pullD_id (x:D.{u} n):pullD (OrderHom.id:Vert n →o Vert n) x=x:=by
  apply Prod.ext (pullV_id x.1)
  funext t
  revert t
  rintro ⟨⟨i,j,k⟩,h⟩
  change B x 0 i j k=_
  rw [B_zero₀, val3, dif_pos h]

lemma pullV_comp (f:Vert m →o Vert n) (g:Vert p →o Vert m) (r:V.{u} n):
    pullV g (pullV f r)=pullV (f.comp g) r:=by
  induction r using Finsupp.induction_linear with
  | zero=>simp
  | add x y hx hy=>simp only [map_add, hx, hy]
  | single z a =>
    rw [← atom_ne, pullV_atom, pullV_atom, pullV_atom]
    rfl

lemma pullD_comp (f:Vert m →o Vert n) (g:Vert p →o Vert m) (x:D.{u} n):
    pullD g (pullD f x)=pullD (f.comp g) x:=by
  apply Prod.ext (pullV_comp f g x.1)
  funext t
  exact B_pull f x _ _ _ _ (g.monotone t.property.1.le)
    (g.monotone t.property.2.1.le) (g.monotone t.property.2.2.le)
end Twist
namespace Twist

def redD (n:ℕ):Red (D.{u} n):=(proj (Idx.{u} n) n).liftRed (Free.rational _)

lemma pullD_red {m n:ℕ} (f:Vert m →o Vert n) (x:D.{u} n):
    TensorProduct.map (pullD f) (pullD f) ((redD n).delta x) =
      (redD m).delta (pullD f x):=by
  let π:=fun k=>proj (Idx.{u} k) k
  apply (π m).bij2.1
  have h (z:D.{u} n ⊗[ℤ] D.{u} n):
      TensorProduct.map (π m).f (π m).f (TensorProduct.map (pullD f) (pullD f) z) =
      TensorProduct.map ((pullV f).restrictScalars ℤ) ((pullV f).restrictScalars ℤ)
        (TensorProduct.map (π n).f (π n).f z):=by
    induction z using TensorProduct.induction_on with
    | zero=>simp
    | tmul=>rfl
    | add a b ha hb=>simp only [map_add, ha, hb]
  rw [h]
  have he (k:ℕ) (y:D.{u} k):
      TensorProduct.map (π k).f (π k).f ((redD k).delta y) =
        (Free.rational (Idx.{u} k)).delta y.1:=(π k).proj _ y
  rw [he, he]
  exact pull_delta f x.1

def simpD:SimplicialCoalgebra.{u} where
  obj n:=(redD n.unop.len).obj
  map f:=Red.arrow _ _ (pullD f.unop.toOrderHom) (pullD_red _)
  map_id n:=by
    apply CoalgCat.hom_ext
    apply CoalgHom.ext
    intro x
    exact Prod.ext (by rfl) (pullD_id (n:=n.unop.len) x.2)
  map_comp {a b c} f g:=by
    apply CoalgCat.hom_ext
    apply CoalgHom.ext
    intro x
    exact Prod.ext (by rfl) (pullD_comp f.unop.toOrderHom g.unop.toOrderHom x.2).symm

lemma K_triv {n:ℕ} (hn:n < 4) (z:K n):z=0:=by
  apply Subtype.ext
  funext i j k l m
  apply van
  intro h
  have ha:i.val < j.val:=h.1
  have hb:j.val < k.val:=h.2.1
  have hc:k.val < l.val:=h.2.2.1
  have hd:l.val < m.val:=h.2.2.2
  have he:=m.isLt
  omega

lemma D_triv {n:ℕ} (hn:n < 3) (x:D.{u} n):x=0:=by
  apply Prod.ext
  · apply Finsupp.ext
    intro i
    exact (i.down.property (K_triv (by omega) _)).elim
  · funext t
    obtain ⟨⟨i,j,k⟩,h⟩:=t
    change (0:Fin (n+1)) < i∧i < j∧j < k at h
    have ha:0 < i.val:=h.1
    have hb:i.val < j.val:=h.2.1
    have hc:j.val < k.val:=h.2.2
    have hd:=k.isLt
    omega

def DD:ConnectedCoalgebra.{u} where
  obj:=simpD
  cocomm n:=(redD n).obj_cocomm
  connected:=by
    change Function.Bijective (Prod.fst:ℤ × D.{u} 0 → ℤ)
    constructor
    · intro x y h
      exact Prod.ext h ((D_triv (by decide) x.2).trans (D_triv (by decide) y.2).symm)
    · exact fun z=>⟨(z,0),rfl⟩
end Twist
namespace Integral
open Finsupp

lemma ext_one {I N:Type*} [AddCommMonoid N] [Module ℤ N] {f g:(I →₀ ℤ) →ₗ[ℤ] N}
    (h:∀ i, f (single i 1)=g (single i 1)):f=g:=by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add a b ha hb=>simp only [map_add, ha, hb]
  | single i a =>
    have he:single i a=a•single i 1:=by simp [Finsupp.smul_single]
    rw [he, map_smul, map_smul, h]

section
variable (I:Type u)

abbrev diagonal:=Coalgebra.comul (R:=ℤ) (A:=I →₀ ℤ)
abbrev eps:=Coalgebra.counit (R:=ℤ) (A:=I →₀ ℤ)
abbrev obj:=CoalgCat.of ℤ (I →₀ ℤ)
lemma cocomm:Coalgebra.IsCocomm ℤ (obj I):=
  inferInstanceAs (Coalgebra.IsCocomm ℤ (I →₀ ℤ))

lemma diagonal_single (i:I):diagonal I (single i 1) =
    single i 1 ⊗ₜ[ℤ] single i 1:=by
  rw [diagonal, Finsupp.comul_single]
  rfl

lemma eps_single (i:I):eps I (single i 1)=1:=
  Finsupp.counit_single ℤ I ℤ i 1

lemma groupLike (i:I):IsGroupLikeElem ℤ (A:=obj I) (single i 1):=
  ⟨eps_single I i, diagonal_single I i⟩

lemma connected [Unique I]:Function.Bijective (eps I):=by
  have h:(Finsupp.lsingle default:ℤ →ₗ[ℤ] I →₀ ℤ)∘ₗeps I=LinearMap.id:=by
    apply ext_one
    intro i
    rw [LinearMap.comp_apply, eps_single, Subsingleton.elim i default]
    rfl
  constructor
  · intro x y e
    have hx:=LinearMap.congr_fun h x
    have hy:=LinearMap.congr_fun h y
    rw [LinearMap.comp_apply, e] at hx
    exact hx.symm.trans hy
  · intro z
    exact ⟨single default z, Finsupp.counit_single ℤ I ℤ default z⟩

end
variable {I J:Type u}

def lift {W:Type u} [AddCommGroup W] [Coalgebra ℤ W] (v:I → W) (h:∀ i, IsGroupLikeElem ℤ (v i)):
    obj I ⟶ CoalgCat.of ℤ W:=by
  let g:(I →₀ ℤ) →ₗ[ℤ] W:=linearCombination ℤ v
  have he (i:I):g (single i 1)=v i:=by rw [show g=linearCombination ℤ v from rfl, Finsupp.linearCombination_single, one_smul]
  refine CoalgCat.ofHom (CoalgHom.mk g ?_ ?_)
  · apply ext_one
    intro i
    rw [LinearMap.comp_apply, he]
    exact (h i).counit_eq_one.trans (eps_single I i).symm
  · apply ext_one
    intro i
    change TensorProduct.map g g (diagonal I (single i 1))=Coalgebra.comul (R:=ℤ) (g _)
    rw [diagonal_single, map_tmul, he]
    exact (h i).comul_eq_tmul_self.symm

lemma lift_single {W:Type u} [AddCommGroup W] [Coalgebra ℤ W] (v:I → W) (h:∀ i, IsGroupLikeElem ℤ (v i))
    (i:I):(lift v h).toCoalgHom (single i 1)=v i:=by
  change (linearCombination ℤ v) (single i 1)=_
  rw [linearCombination_single, one_smul]

lemma hom_ext {W:Type u} [AddCommGroup W] [Coalgebra ℤ W] {f g:obj I ⟶ CoalgCat.of ℤ W}
    (h:∀ i:I, f.toCoalgHom (single i 1)=g.toCoalgHom (single i 1)):f=g:=by
  apply CoalgCat.hom_ext
  apply CoalgHom.ext
  exact LinearMap.congr_fun (ext_one (f:=f.toCoalgHom.toLinearMap)
    (g:=g.toCoalgHom.toLinearMap) h)

def push (f:I → J):obj I ⟶ obj J:=
  lift (W:=J →₀ ℤ) (fun i=>single (f i) 1) fun i=>groupLike J (f i)

lemma push_single (f:I → J) (i:I):
    (push f).toCoalgHom (single i 1)=single (f i) 1:=
  lift_single (W:=J →₀ ℤ) (fun i=>single (f i) 1) (fun i=>groupLike J (f i)) i

def simpC (X:SSet.{u}):SimplicialCoalgebra.{u} where
  obj n:=obj (X.obj n)
  map f:=push (X.map f)
  map_id n:=by
    apply hom_ext
    intro x
    rw [push_single, X.map_id]
    rfl
  map_comp f g:=by
    apply hom_ext
    intro x
    rw [CoalgCat.toCoalgHom_comp, CoalgHom.comp_apply, push_single, push_single,
      push_single, X.map_comp]
    rfl

def C (X:SSet.{u}) [Unique (X _⦋0⦌)]:ConnectedCoalgebra.{u} where
  obj:=simpC X
  cocomm _:=cocomm _
  connected:=connected (X _⦋0⦌)

lemma integral (X:SSet.{u}) [Unique (X _⦋0⦌)]:IsIntegralChains X (C X):=by
  refine ⟨fun n=>Finsupp.basisSingleOne, ?_, ?_, ?_⟩
  · intro n x
    exact groupLike _ x
  · intro n i x
    exact push_single (X.δ i) x
  · intro n i x
    exact push_single (X.σ i) x
end Integral
namespace Twist
variable {m n:ℕ}

def vec (z:K n):D.{u} n:=(atom z 1,0)
def point (z:K n):ℤ × D.{u} n:=(1, vec.{u} z)

lemma red_vec (z:K n):
    (redD.{u} n).delta (vec.{u} z)=vec.{u} z ⊗ₜ[ℤ] vec.{u} z:=by
  apply (proj (Idx.{u} n) n).bij2.1
  rw [TensorProduct.map_tmul]
  refine ((proj (Idx.{u} n) n).proj (Free.rational (Idx.{u} n)) (vec.{u} z)).trans ?_
  change Free.diag _ _ (atom z 1)=atom z 1 ⊗ₜ[ℤ] atom z 1
  by_cases h:z=0
  · simp [h, atom_zero]
  simp [atom, h, Free.diag_single]

lemma gl (z:K n):IsGroupLikeElem ℤ (A:=(redD.{u} n).obj) (point.{u} z):=by
  refine ⟨rfl, ?_⟩
  change (redD.{u} n).full (point.{u} z)=point.{u} z ⊗ₜ[ℤ] point.{u} z
  have he:point.{u} z=Red.base (D.{u} n) + Red.inc (D.{u} n) (vec.{u} z):=by
    ext <;> simp [point, Red.base, Red.inc]
  rw [Red.full_eq]
  change Red.base _ ⊗ₜ[ℤ] point.{u} z + (Red.inc _ (vec.{u} z) ⊗ₜ[ℤ] Red.base _ +
    Red.pair _ ((redD.{u} n).delta (vec.{u} z)))=_
  rw [red_vec, Red.pair, TensorProduct.map_tmul, he, add_tmul, tmul_add, tmul_add]

def IntVal (z:K n):Prop:=∀ a b c d e, modZ (z.val a b c d e)=0

lemma pull_point (z:K n) (hz:IntVal z) (f:Vert m →o Vert n):
    pullD f (vec.{u} z)=vec.{u} (pullK f z):=by
  apply Prod.ext (pullV_atom f z 1)
  funext t
  change B (vec.{u} z) _ _ _ _=0
  simp [B, vec, eval_atom, val3]
  exact hz _ _ _ _ _

structure Class4 (X:SSet.{u}) where
  val:∀ (n:SimplexCategoryᵒᵖ), X.obj n → K n.unop.len
  integral:∀ n x, IntVal (val n x)
  natural:∀ {a b:SimplexCategoryᵒᵖ} (f:a ⟶ b) (x:X.obj a),
    val b (X.map f x)=pullK f.unop.toOrderHom (val a x)
variable {X:SSet.{u}}

def part (u:Class4 X) (a:SimplexCategoryᵒᵖ):
    Integral.obj (X.obj a) ⟶ (redD.{u} a.unop.len).obj:=by
  letI:=(redD.{u} a.unop.len).coal
  exact Integral.lift (W:=ℤ × D.{u} a.unop.len) (fun x=>point.{u} (u.val a x))
    (fun x=>gl _)

lemma part_single (u:Class4 X) (a:SimplexCategoryᵒᵖ) (x:X.obj a):
    (part u a).toCoalgHom (Finsupp.single x 1)=point.{u} (u.val a x):=by
  let _:=(redD.{u} a.unop.len).coal
  exact Integral.lift_single (W:=ℤ × D.{u} a.unop.len) (fun t=>point.{u} (u.val a t))
    (fun t=>gl _) x

def arrow [Unique (X _⦋0⦌)] (u:Class4 X):(Integral.C X).obj ⟶ DD.{u}.obj where
  app:=part u
  naturality {a b} f:=by
    let _:=(redD.{u} b.unop.len).coal
    apply Integral.hom_ext (I:=X.obj a) (W:=ℤ × D.{u} b.unop.len)
    intro x
    change (part u b).toCoalgHom ((Integral.push (X.map f)).toCoalgHom (Finsupp.single x 1)) =
      ((redD.{u} a.unop.len).arrow (redD.{u} b.unop.len) (pullD f.unop.toOrderHom) (pullD_red _)).toCoalgHom ((part u a).toCoalgHom (Finsupp.single x 1))
    rw [Integral.push_single, part_single, part_single, u.natural]
    exact Prod.ext rfl (pull_point _ (u.integral a x) f.unop.toOrderHom).symm
end Twist
local instance (priority:=2000) tensorMod (M N:Type*) [AddCommMonoid M] [AddCommMonoid N]
    [Module ℤ M] [Module ℤ N]:Module ℤ (M ⊗[ℤ] N):=TensorProduct.instModule
namespace Bar
variable {C D:ConnectedCoalgebra.{u}}

abbrev Words (C:ConnectedCoalgebra.{u}):=List (Σ n:ℕ, Chains C n)
abbrev Letters (C:ConnectedCoalgebra.{u}):=Π₀ n:ℕ, ReducedChains C n

lemma gen_eq (C:ConnectedCoalgebra.{u}) (n:ℕ) (x:Chains C n):
    generator C n x=TensorAlgebra.ι ℤ
      (DFinsupp.single n ((discardedChains C n).mkQ x):Letters C):=rfl

lemma gen_kill {n:ℕ} (x:Chains C n) (h:x∈discardedChains C n):
    generator C n x=0:=by
  rw [gen_eq, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr h,
    DFinsupp.single_zero, map_zero]

lemma gen0 (x:Chains C 0):generator C 0 x=0:=gen_kill x (Submodule.mem_top)

lemma deg_mem {n:ℕ} (i:Fin (n+1)) (x:Chains C n):
    degeneracy C i x∈discardedChains C (n+1):=by
  exact (le_iSup (fun j=>LinearMap.range (degeneracy C j)) i)
    (show degeneracy C i x∈LinearMap.range (degeneracy C i) from ⟨x,rfl⟩)

lemma gen_deg {n:ℕ} (i:Fin (n+1)) (x:Chains C n):
    generator C (n+1) (degeneracy C i x)=0:=gen_kill _ (deg_mem i x)

lemma word_deg (w:Words C):wordValue w∈cobarDegree C (wordDegree w):=
  Submodule.subset_span ⟨w,rfl,rfl⟩

lemma gen_mem (n:ℕ) (x:Chains C n):generator C n x∈cobarDegree C (n-1):=by
  simpa [wordDegree, wordValue] using word_deg (C:=C) [⟨n,x⟩]

lemma unit_mem (C:ConnectedCoalgebra.{u}):(1:Cobar C)∈cobarDegree C 0:=
  word_deg (C:=C) []

lemma w_cons (n:ℕ) (x:Chains C n) (w:Words C):
    wordValue (C:=C) (⟨n,x⟩ :: w)=generator C n x * wordValue w:=rfl

lemma deg_cons (n:ℕ) (x:Chains C n) (w:Words C):
    wordDegree (C:=C) (⟨n,x⟩ :: w)=n - 1 + wordDegree w:=by simp [wordDegree]

lemma prod_mem {i j:ℕ} {x y:Cobar C} (hx:x∈cobarDegree C i)
    (hy:y∈cobarDegree C j):x * y∈cobarDegree C (i+j):=by
  induction hx using Submodule.span_induction with
  | zero=>rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy=>rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx=>rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x h =>
    rcases h with ⟨w,rfl,rfl⟩
    induction hy using Submodule.span_induction with
    | zero=>rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy=>rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx=>rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem y h =>
      rcases h with ⟨t,rfl,rfl⟩
      simpa [wordValue, wordDegree] using word_deg (w ++ t)

lemma induction (P:Cobar C → Prop)
    (unit:P 1) (zero:P 0)
    (gen:∀ (n:ℕ) (x:Chains C n), P (generator C n x))
    (add:∀ x y, P x → P y → P (x+y))
    (smul:∀ (r:ℤ) x, P x → P (r•x))
    (mul:∀ x y, P x → P y → P (x*y))
    (x:Cobar C):P x:=by
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
    simpa [Algebra.smul_def] using smul r 1 unit
  | add=>exact add _ _ ‹_› ‹_›
  | mul=>exact mul _ _ ‹_› ‹_›
  | ι t =>
    induction t using DFinsupp.induction with
    | h0=>rw [map_zero]; exact zero
    | ha i b f _ _ hf =>
      obtain ⟨c,rfl⟩:=(discardedChains C i).mkQ_surjective b
      rw [map_add]
      exact add _ _ (gen i c) hf

section
variable {W:Type*} [Ring W]
def extend (f:∀ n, Chains C n →ₗ[ℤ] W)
    (h:∀ n, discardedChains C n ≤ LinearMap.ker (f n)):Cobar C →ₐ[ℤ] W:=
  TensorAlgebra.lift ℤ (DFinsupp.lsum ℤ fun n =>
    ((discardedChains C n).liftQ (f n) (h n)).toAddMonoidHom.toIntLinearMap)

lemma extend_gen (f:∀ n, Chains C n →ₗ[ℤ] W)
    (h:∀ n, discardedChains C n ≤ LinearMap.ker (f n)) (n:ℕ) (x:Chains C n):
    extend f h (generator C n x)=f n x:=by
  rw [gen_eq, extend, TensorAlgebra.lift_ι_apply, DFinsupp.lsum_single]
  rfl
end
end Bar
namespace Bar
variable {C D:ConnectedCoalgebra.{u}} (f:C.obj ⟶ D.obj)

def chain (n:ℕ):Chains C n →ₗ[ℤ] Chains D n:=
  (f.app (op ⦋n⦌)).toCoalgHom.toLinearMap

def restr {n m:ℕ} (C:ConnectedCoalgebra.{u}) (t:⦋m⦌ ⟶ ⦋n⦌):
    Chains C n →ₗ[ℤ] Chains C m:=
  (C.obj.map t.op).toCoalgHom.toLinearMap

lemma nat_restr {n m:ℕ} (t:⦋m⦌ ⟶ ⦋n⦌) (x:Chains C n):
    chain f m (restr C t x)=restr D t (chain f n x):=by
  exact congrArg (fun g:C.obj.obj (op ⦋n⦌) ⟶ D.obj.obj (op ⦋m⦌) =>
    g.toCoalgHom x) (f.naturality t.op)

lemma nat_face {n:ℕ} (i:Fin (n+2)) (x:Chains C (n+1)):
    chain f n (face C i x)=face D i (chain f (n+1) x):=
  nat_restr f (SimplexCategory.δ i) x

lemma nat_deg {n:ℕ} (i:Fin (n+1)) (x:Chains C n):
    chain f (n+1) (degeneracy C i x)=degeneracy D i (chain f n x):=
  nat_restr f (SimplexCategory.σ i) x

lemma nat_comul {n:ℕ} (x:Chains C n):
    TensorProduct.map (chain f n) (chain f n) (Coalgebra.comul (R:=ℤ) x) =
      Coalgebra.comul (R:=ℤ) (chain f n x):=
  LinearMap.congr_fun (f.app (op ⦋n⦌)).toCoalgHom.map_comp_comul x

lemma gen_nat_kill (n:ℕ):
    discardedChains C n ≤ LinearMap.ker (generator D n∘ₗchain f n):=by
  cases n with
  | zero =>
    intro x _
    exact gen0 _
  | succ n =>
    rw [discardedChains]
    refine iSup_le fun i=>?_
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, nat_deg, gen_deg]

def liftMap:Cobar C →ₐ[ℤ] Cobar D:=
  (extend (fun n=>generator D n∘ₗchain f n) (gen_nat_kill f)).toRingHom.toIntAlgHom

lemma liftMap_gen (n:ℕ) (x:Chains C n):
    liftMap f (generator C n x)=generator D n (chain f n x):=
  extend_gen _ (gen_nat_kill f) n x

lemma liftMap_mem {n:ℕ} {x:Cobar C} (hx:x∈cobarDegree C n):
    liftMap f x∈cobarDegree D n:=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb=>rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r x _ h=>rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x h =>
    rcases h with ⟨w,rfl,rfl⟩
    induction w with
    | nil=>simpa [wordValue, wordDegree] using unit_mem D
    | cons a t ht =>
      rcases a with ⟨n,x⟩
      rw [w_cons, deg_cons, map_mul, liftMap_gen]
      exact prod_mem (gen_mem _ _) ht

def cut (C:ConnectedCoalgebra.{u}) (n p:ℕ) (hp:p ≤ n):
    Chains C n ⊗[ℤ] Chains C n →ₗ[ℤ] Cobar C:=
  LinearMap.mul' ℤ (Cobar C)∘ₗTensorProduct.map
    (generator C p∘ₗrestr C (frontSimplex p n hp))
    (generator C (n-p)∘ₗrestr C (backSimplex p n hp))

lemma cut_pair (C:ConnectedCoalgebra.{u}) (n p:ℕ) (hp:p ≤ n)
    (x y:Chains C n):
    cut C n p hp (x ⊗ₜ[ℤ] y) =
      generator C p (restr C (frontSimplex p n hp) x) *
      generator C (n-p) (restr C (backSimplex p n hp) y):=by
  rw [cut, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

lemma liftMap_split (n p:ℕ) (hp:p ≤ n) (x:Chains C n):
    liftMap f (splitTerm C n p hp x)=splitTerm D n p hp (chain f n x):=by
  change liftMap f (cut C n p hp (Coalgebra.comul (R:=ℤ) x)) =
    cut D n p hp (Coalgebra.comul (R:=ℤ) (chain f n x))
  rw [← nat_comul]
  generalize Coalgebra.comul (R:=ℤ) x=z
  induction z using TensorProduct.induction_on with
  | zero=>simp
  | add a b ha hb=>simp only [map_add, ha, hb]
  | tmul a b=>rw [cut_pair, map_tmul, cut_pair, map_mul, liftMap_gen, liftMap_gen,
      nat_restr, nat_restr]

lemma liftMap_diff (n:ℕ) (x:Chains C (n+1)):
    liftMap f (generatorDifferential C n x) =
      generatorDifferential D n (chain f (n+1) x):=by
  simp only [generatorDifferential, map_add, map_neg, map_sum, map_zsmul,
    liftMap_gen, liftMap_split, nat_face]
end Bar
namespace Bar
variable {C D:ConnectedCoalgebra.{u}}

lemma all_degrees (x:Cobar C):x∈⨆ n, cobarDegree C n:=by
  induction x using Bar.induction with
  | unit=>exact le_iSup (cobarDegree C) 0 (unit_mem C)
  | zero=>exact Submodule.zero_mem _
  | gen n x=>exact le_iSup (cobarDegree C) _ (gen_mem _ x)
  | add _ _ ha hb=>exact Submodule.add_mem _ ha hb
  | smul r _ h=>exact Submodule.smul_mem _ r h
  | mul a b ha hb =>
    refine Submodule.iSup_induction (cobarDegree C)
      (motive:=fun a=>a*b∈⨆ n, cobarDegree C n) ha ?_ ?_ ?_
    · intro i x hx
      refine Submodule.iSup_induction (cobarDegree C)
        (motive:=fun b=>x*b∈⨆ n, cobarDegree C n) hb ?_ ?_ ?_
      · exact fun j y hy=>le_iSup (cobarDegree C) (i+j) (prod_mem hx hy)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro _ _ h k; rw [mul_add]; exact Submodule.add_mem _ h k
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro _ _ h k; rw [add_mul]; exact Submodule.add_mem _ h k

lemma homogeneous_induction (P:ℕ → Cobar C → Prop)
    (unit:P 0 1) (zero:∀ n, P n 0)
    (gen:∀ (n:ℕ) (x:Chains C (n+1)), P n (generator C (n+1) x))
    (add:∀ i x y, P i x → P i y → P i (x+y))
    (smul:∀ i (r:ℤ) x, P i x → P i (r•x))
    (mul:∀ i j x y, x∈cobarDegree C i → y∈cobarDegree C j →
      P i x → P j y → P (i+j) (x*y))
    (n:ℕ) (x:Cobar C) (hx:x∈cobarDegree C n):P n x:=by
  induction hx using Submodule.span_induction with
  | zero=>exact zero _
  | add a b _ _ ha hb=>exact add _ _ _ ha hb
  | smul c x _ h=>exact smul _ _ _ h
  | mem x h =>
    rcases h with ⟨w,rfl,rfl⟩
    induction w with
    | nil=>exact unit
    | cons a t ht =>
      rcases a with ⟨n,x⟩
      rw [w_cons, deg_cons]
      cases n with
      | zero=>rw [gen0, zero_mul]; exact zero _
      | succ n=>exact mul _ _ _ _ (gen_mem _ _) (word_deg _) (gen _ _) ht

lemma liftMap_comm (f:C.obj ⟶ D.obj)
    {d:Cobar C →ₗ[ℤ] Cobar C} {e:Cobar D →ₗ[ℤ] Cobar D}
    (hd:IsCobarDifferential C d) (he:IsCobarDifferential D e) (x:Cobar C):
    liftMap f (d x)=e (liftMap f x):=by
  refine Submodule.iSup_induction _ (motive:=fun y=>liftMap f (d y)=e (liftMap f y))
    (all_degrees x) ?_ (by simp) (by intro a b ha hb; simp only [map_add, ha, hb])
  apply homogeneous_induction (fun _ y=>liftMap f (d y)=e (liftMap f y))
  · rw [hd.1, map_zero, map_one, he.1]
  · intro; simp
  · intro n a
    rw [hd.2.2.2.2.1, liftMap_diff, liftMap_gen, he.2.2.2.2.1]
  · intro i a b ha hb; simp only [map_add, ha, hb]
  · intro i r a ha; simp only [map_zsmul, ha]
  · intro i j a b ha hb h k
    rw [hd.2.2.2.2.2 i j a b ha hb, map_add, map_zsmul, map_mul, map_mul,
      h, k, map_mul, he.2.2.2.2.2 i j _ _ (liftMap_mem f ha) (liftMap_mem f hb)]
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

structure Rule (C:ConnectedCoalgebra.{u}) where
  op:∀ n:ℕ, Chains C n →ₗ[ℤ] Cobar C
  kill:∀ n, discardedChains C n ≤ LinearMap.ker (op n)
  formula:∀ n x, op (n+1) x=generatorDifferential C n x
namespace Rule
variable (r:Rule C)

abbrev Mat (C:ConnectedCoalgebra.{u}):=Matrix (Fin 2) (Fin 2) (Cobar C)

def triangular (n:ℕ):Chains C n →ₗ[ℤ] Mat C where
  toFun x:=Matrix.of ![![(-1:ℤ)^(n-1)•generator C n x, r.op n x],
    ![0, generator C n x]]
  map_add' x y:=by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, smul_add]
  map_smul' a x:=by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, map_smul]
    rw [← mul_assoc, ← mul_assoc, (Int.cast_commute a _).eq]

lemma kill_tri (n:ℕ):
    discardedChains C n ≤ LinearMap.ker (r.triangular n):=by
  intro x hx
  have he:r.op n x=0:=r.kill n hx
  rw [LinearMap.mem_ker]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triangular, Matrix.of_apply, gen_kill _ hx, he]

def rep:Cobar C →ₐ[ℤ] Mat C:=extend r.triangular r.kill_tri

lemma rep_gen (n:ℕ) (x:Chains C n):
    r.rep (generator C n x) =
      Matrix.of ![![(-1:ℤ)^(n-1)•generator C n x, r.op n x], ![0,generator C n x]]:=
  extend_gen _ r.kill_tri n x

lemma entries (n:ℕ) (x:Cobar C) (hx:x∈cobarDegree C n):
    r.rep x 0 0=(-1:ℤ)^n•x∧r.rep x 1 0=0∧r.rep x 1 1=x:=by
  refine homogeneous_induction (C:=C) (fun i a =>
    r.rep a 0 0=(-1:ℤ)^i•a∧r.rep a 1 0=0∧r.rep a 1 1=a)
    ?_ ?_ ?_ ?_ ?_ ?_ n x hx
  · simp
  · intro i; simp
  · intro n a; rw [rep_gen]; exact ⟨rfl,rfl,rfl⟩
  · intro i a b ha hb
    simp [map_add, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, smul_add]
  · intro i s a ha
    rw [map_zsmul]
    simp only [Matrix.smul_apply, ha.1, ha.2.1, ha.2.2, smul_zero, smul_comm s]
    simp
  · intro i j a b _ _ ha hb
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, zero_mul, mul_zero,
      zero_add, add_zero, pow_add, smul_mul_assoc, mul_smul_comm, mul_smul]
    exact ⟨smul_comm .., smul_zero _, trivial⟩

def deriv:Cobar C →ₗ[ℤ] Cobar C:=
  AddMonoidHom.toIntLinearMap {
    toFun:=fun a=>r.rep a 0 1
    map_zero':=by simp
    map_add':=by intro a b; simp }

lemma deriv_one:r.deriv 1=0:=by
  change r.rep 1 0 1=0
  rw [map_one, Matrix.one_apply_ne (by decide:(0:Fin 2)≠1)]

lemma deriv_gen (n:ℕ) (x:Chains C n):
    r.deriv (generator C n x)=r.op n x:=by
  change r.rep (generator C n x) 0 1=_
  rw [rep_gen]
  rfl

lemma deriv_prod (i j:ℕ) (x y:Cobar C)
    (hx:x∈cobarDegree C i) (hy:y∈cobarDegree C j):
    r.deriv (x*y)=r.deriv x * y + (-1:ℤ)^i•(x * r.deriv y):=by
  change r.rep (x*y) 0 1=r.rep x 0 1 * y + (-1:ℤ)^i•(x * r.rep y 0 1)
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (r.entries i x hx).1,
    (r.entries j y hy).2.2, smul_mul_assoc, add_comm]
end Rule
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

lemma split_mem (n p:ℕ) (hp:p∈Finset.Ioo 0 (n+1)) (x:Chains C (n+1)):
    splitTerm C (n+1) p (Finset.mem_Ioo.mp hp).2.le x∈cobarDegree C (n-1):=by
  have h:=Finset.mem_Ioo.mp hp
  change cut C (n+1) p h.2.le (Coalgebra.comul (R:=ℤ) x)∈_
  generalize Coalgebra.comul (R:=ℤ) x=z
  induction z using TensorProduct.induction_on with
  | zero=>rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb=>rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul a b =>
    rw [cut_pair, show n-1=p-1+(n+1-p-1) by omega]
    exact prod_mem (gen_mem _ _) (gen_mem _ _)

lemma diff_mem (n:ℕ) (x:Chains C (n+1)):
    generatorDifferential C n x∈cobarDegree C (n-1):=by
  unfold generatorDifferential
  refine Submodule.add_mem _ (Submodule.neg_mem _ (gen_mem _ _)) ?_
  apply Submodule.sum_mem
  intro p _
  exact Submodule.smul_mem _ _ (split_mem n p.val p.property x)

lemma diff_zero (x:Chains C 1):generatorDifferential C 0 x=0:=by
  unfold generatorDifferential
  rw [gen0, neg_zero, zero_add]
  apply Finset.sum_eq_zero
  intro p _
  have h:=Finset.mem_Ioo.mp p.property
  omega
namespace Rule
variable (r:Rule C)

lemma lower (n:ℕ) (x:Cobar C) (hx:x∈cobarDegree C n):
    r.deriv x∈cobarDegree C (n-1)∧(n=0 → r.deriv x=0):=by
  refine homogeneous_induction (C:=C) (fun i a =>
    r.deriv a∈cobarDegree C (i-1)∧(i=0 → r.deriv a=0))
    ?_ ?_ ?_ ?_ ?_ ?_ n x hx
  · rw [deriv_one]; exact ⟨Submodule.zero_mem _, fun _=>rfl⟩
  · intro; rw [map_zero]; exact ⟨Submodule.zero_mem _, fun _=>rfl⟩
  · intro i a
    rw [deriv_gen, formula]
    exact ⟨diff_mem _ _, by rintro rfl; exact diff_zero _⟩
  · intro i a b ha hb
    rw [map_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, fun h=>by rw [ha.2 h, hb.2 h, add_zero]⟩
  · intro i s a ha
    rw [map_zsmul]
    exact ⟨Submodule.smul_mem _ _ ha.1, fun h=>by rw [ha.2 h, smul_zero]⟩
  · intro i j a b ha hb h k
    rw [deriv_prod _ _ _ _ _ ha hb]
    constructor
    · apply Submodule.add_mem
      · by_cases hi:i=0
        · rw [h.2 hi, zero_mul]; exact Submodule.zero_mem _
        rw [show i+j-1=i-1+j by omega]
        exact prod_mem h.1 hb
      · apply Submodule.smul_mem
        by_cases hj:j=0
        · rw [k.2 hj, mul_zero]; exact Submodule.zero_mem _
        rw [show i+j-1=i+(j-1) by omega]
        exact prod_mem ha k.1
    · intro hij
      rw [h.2 (by omega), k.2 (by omega), mul_zero, zero_mul, smul_zero, add_zero]
end Rule
end Bar
namespace Bar.Rule
variable {C:ConnectedCoalgebra.{u}} (r:Rule C)

lemma square_mul (i j:ℕ) (x y:Cobar C) (hx:x∈cobarDegree C i)
    (hy:y∈cobarDegree C j) (h:r.deriv (r.deriv x)=0)
    (k:r.deriv (r.deriv y)=0):
    r.deriv (r.deriv (x*y))=0:=by
  rw [r.deriv_prod i j _ _ hx hy, map_add, map_zsmul,
    r.deriv_prod _ _ _ _ (r.lower i x hx).1 hy,
    r.deriv_prod _ _ _ _ hx (r.lower j y hy).1,
    h, k, zero_mul, mul_zero, smul_zero, zero_add, add_zero]
  cases i with
  | zero=>rw [(r.lower 0 x hx).2 rfl, zero_mul, smul_zero, add_zero]
  | succ i =>
    rw [Nat.add_sub_cancel, pow_succ, mul_smul, neg_one_smul, smul_neg, add_neg_cancel]

lemma isDiff (hs:∀ n (x:Chains C (n+1)),
    r.deriv (generatorDifferential C n x)=0):
    IsCobarDifferential C r.deriv:=by
  refine ⟨r.deriv_one, fun x h=>(r.lower 0 x h).2 rfl, fun n x h=>(r.lower (n+1) x h).1,
    ?_, fun n x=>(r.deriv_gen _ x).trans (r.formula n x), r.deriv_prod⟩
  intro x
  refine Submodule.iSup_induction _ (motive:=fun y=>r.deriv (r.deriv y)=0)
    (all_degrees x) ?_ (by simp) (by intro a b ha hb; rw [map_add, map_add, ha, hb, add_zero])
  apply homogeneous_induction (fun _ y=>r.deriv (r.deriv y)=0)
  · rw [deriv_one, map_zero]
  · intro; simp
  · intro n a; rw [deriv_gen, formula, hs]
  · intro i a b ha hb; rw [map_add, map_add, ha, hb, add_zero]
  · intro i s a ha; rw [map_zsmul, map_zsmul, ha, smul_zero]
  · exact r.square_mul
end Bar.Rule
namespace Omega
open WithConv
variable {C D:ConnectedCoalgebra.{v}}
open Bar
variable {B:Type*} [Ring B]
abbrev Fam (C:ConnectedCoalgebra.{v}) (B:Type*) [Ring B]:=
  ∀ n, WithConv (Chains C n →ₗ[ℤ] B)
def Normal (f:Fam C B):Prop:=
  ∀ n, discardedChains C n ≤ (f n).ofConv.ker

lemma normal (f:Fam C B) (h:f 0=0)
    (s:∀ n (i:Fin (n+1)) (x:Chains C n), f (n+1) (degeneracy C i x)=0):
    Normal f:=by
  intro n
  cases n with
  | zero=>rw [h];exact fun _ _=>rfl
  | succ n =>
    apply iSup_le
    rintro i _ ⟨x,rfl⟩
    exact s n i x

def G (C:ConnectedCoalgebra.{v}):Fam C (Cobar C):=fun n=>toConv (generator C n)
lemma G0 (C:ConnectedCoalgebra.{v}):G C 0=0:=by
  apply WithConv.ofConv_injective
  exact LinearMap.ext gen0


/- The Alexander–Whitney product on arbitrary families of cochains. -/
open Finset
variable {n m l:ℕ}
abbrev Co (C:ConnectedCoalgebra.{v}) (B:Type*) [Ring B] (n:ℕ):=
  WithConv (Chains C n →ₗ[ℤ] B)

def pull (t:⦋m⦌ ⟶ ⦋n⦌):Co C B m →ₗ[ℤ] Co C B n where
  toFun x:=toConv (x.ofConv.comp (C.obj.map t.op).toCoalgHom.toLinearMap)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

lemma pull_def (t:⦋m⦌ ⟶ ⦋n⦌) (x:Co C B m):
    pull t x=toConv (x.ofConv.comp (C.obj.map t.op).toCoalgHom.toLinearMap):=rfl

lemma pull_mul (t:⦋m⦌ ⟶ ⦋n⦌) (x y:Co C B m):
    pull t (x*y)=pull t x * pull t y:=
  ofConv_injective (LinearMap.convMul_comp_coalgHom_distrib x y (C.obj.map t.op).toCoalgHom)

lemma pull_pull (t:⦋m⦌ ⟶ ⦋n⦌) (s:⦋l⦌ ⟶ ⦋m⦌) (x:Co C B l):
    pull t (pull s x)=pull (s≫t) x:=by
  simp only [pull_def]
  rw [op_comp,C.obj.map_comp]
  rfl

lemma pull_id (x:Co C B m):pull (𝟙 _) x=x:=by
  simp only [pull_def]
  rw [op_id,C.obj.map_id]
  rfl

def seg (n a m:ℕ):⦋m⦌ ⟶ ⦋n⦌:=
  SimplexCategory.Hom.mk {
    toFun i:=⟨min (a+i.val) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    monotone':=fun _ _ h=>min_le_min (Nat.add_le_add_left h _) le_rfl }

lemma seg_val (i:Fin (m+1)) (a:ℕ):
    ((seg n a m).toOrderHom i).val=min (a+i.val) n:=rfl

lemma seg_seg (a b:ℕ) (h:b+l ≤ m) (x:Co C B l):
    pull (seg n a m) (pull (seg m b l) x)=pull (seg n (a+b) l) x:=by
  rw [pull_pull]
  suffices he:seg m b l≫seg n a m=seg n (a+b) l by rw [he]
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  change min (a + min (b+i.val) m) n=min (a+b+i.val) n
  have hi:i.val < l+1:=i.isLt
  rw [min_eq_left (show b+i.val ≤ m by omega),Nat.add_assoc]

def skip (n i:ℕ):⦋n⦌ ⟶ ⦋n+1⦌:=
  if hi:i < n+2 then SimplexCategory.δ ⟨i,hi⟩ else seg (n+1) 0 n

lemma skip_val (i:ℕ) (j:Fin (n+1)) (h:i < n+2):
    ((skip n i).toOrderHom j).val=if j.val < i then j.val else j.val+1:=by
  rw [skip,dif_pos h]
  change ((⟨i,h⟩:Fin (n+2)).succAbove j).val=_
  split
  · next ht=>rw [Fin.succAbove_of_castSucc_lt _ _ ht];rfl
  · next ht=>rw [Fin.succAbove_of_le_castSucc (⟨i,h⟩:Fin (n+2)) j (Nat.le_of_not_lt ht)];rfl

def eps (n:ℕ):=(-1:ℤ)^n
lemma eps_succ (n:ℕ):eps (n+1)=-eps n:=by simp [eps,pow_succ]
lemma eps_mul (i j:ℕ):eps (i+j)=eps i * eps j:=pow_add .. 
lemma eps_sq (i:ℕ):eps i * eps i=1:=by
  unfold eps
  rw [←mul_pow]; simp

def sign (f:Fam C B):Fam C B:=fun n=>eps n•f n
def bd (f:Fam C B):Fam C B
  | 0=>0
  | n+1=>∑ i∈range (n+2), eps i•pull (skip n i) (f n)

def piece (f g:Fam C B) (n p:ℕ):=
  pull (seg n 0 p) (f p) * pull (seg n p (n-p)) (g (n-p))

def cup (f g:Fam C B):Fam C B:=fun n=>∑ p∈range (n+1), piece f g n p

lemma cup_assoc (f g h:Fam C B):cup (cup f g) h=cup f (cup g h):=by
  funext n
  simp only [cup,piece,map_sum,pull_mul,sum_mul,mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun i _=>⟨i.2,i.1-i.2⟩) (fun j _=>⟨j.1+j.2,j.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_sigma,mem_range] at *;omega
  · intro j hj; simp only [mem_sigma,mem_range] at *;omega
  · rintro ⟨p,q⟩ hp; simp only [mem_sigma,mem_range] at hp
    simp [Nat.add_sub_of_le (show q ≤ p by omega)]
  · rintro ⟨p,q⟩ hp; simp
  · rintro ⟨p,q⟩ hp
    simp only [mem_sigma,mem_range] at hp
    dsimp only
    rw [seg_seg _ _ (by omega),seg_seg _ _ (by omega),seg_seg _ _ (by omega),
      seg_seg _ _ (by omega),Nat.zero_add,Nat.zero_add,Nat.add_zero,
      Nat.add_sub_of_le (show q ≤ p by omega),show n-q-(p-q)=n-p by omega,mul_assoc]

lemma simplex_ext {s t:⦋m⦌ ⟶ ⦋n⦌}
    (h:∀ i:Fin (m+1), (s.toOrderHom i).val=(t.toOrderHom i).val):s=t:=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i=>Fin.ext (h i)))

lemma seg_id (n:ℕ):seg n 0 n=𝟙 _:=by
  apply simplex_ext
  intro i
  rw [seg_val,zero_add,min_eq_left (Nat.le_of_lt_succ i.isLt)]
  rfl

lemma seg_left {p i:ℕ} (hp:p ≤ n) (hi:i ≤ p+1):
    skip p i≫seg (n+1) 0 (p+1)=seg n 0 p≫skip n i:=by
  apply simplex_ext
  intro j
  change ((seg _ _ _).toOrderHom ((skip _ _).toOrderHom j)).val =
    ((skip _ _).toOrderHom ((seg _ _ _).toOrderHom j)).val
  rw [seg_val,skip_val _ _ (by omega),skip_val _ _ (by omega),seg_val]
  have hj:=j.isLt
  split_ifs <;> omega

lemma seg_right {p i:ℕ} (hp:p ≤ n) (hi:i ≤ n-p+1):
    skip (n-p) i≫seg (n+1) p (n-p+1)=seg n p (n-p)≫skip n (p+i):=by
  apply simplex_ext
  intro j
  change ((seg _ _ _).toOrderHom ((skip _ _).toOrderHom j)).val =
    ((skip _ _).toOrderHom ((seg _ _ _).toOrderHom j)).val
  rw [seg_val,skip_val _ _ (by omega),skip_val _ _ (by omega),seg_val]
  have hj:=j.isLt
  split_ifs <;> omega

lemma front_skip {p i:ℕ} (hp:p ≤ n) (hi:p < i) (hi':i ≤ n+1):
    seg n 0 p≫skip n i=seg (n+1) 0 p:=by
  apply simplex_ext
  intro j
  change ((skip n i).toOrderHom ((seg n 0 p).toOrderHom j)).val=_
  rw [skip_val _ _ (by omega),seg_val,seg_val]
  have hj:=j.isLt
  split <;> omega

lemma back_skip {p i:ℕ} (hp:p ≤ n) (hi:i ≤ p):
    seg n p (n-p)≫skip n i=seg (n+1) (p+1) (n-p):=by
  apply simplex_ext
  intro j
  change ((skip n i).toOrderHom ((seg n p (n-p)).toOrderHom j)).val=_
  rw [skip_val _ _ (by omega),seg_val,seg_val]
  have hj:=j.isLt
  split <;> omega

lemma piece_bd (f g:Fam C B) (n p:ℕ) (hp:p ≤ n):
    (∑ i∈range (n+2), eps i•pull (skip n i) (piece f g n p)) =
      piece (bd f) g (n+1) (p+1) + piece (sign f) (bd g) (n+1) p:=by
  let A (i:ℕ):=eps i•pull (skip n i) (piece f g n p)
  let L (i:ℕ):=eps i•(pull (seg (n+1) 0 (p+1)) (pull (skip p i) (f p)) *
    pull (seg (n+1) (p+1) (n-p)) (g (n-p)))
  let R (i:ℕ):=eps (p+i)•(pull (seg (n+1) 0 p) (f p) *
    pull (seg (n+1) p (n-p+1)) (pull (skip (n-p) i) (g (n-p))))
  have l:piece (bd f) g (n+1) (p+1)=∑ i∈range (p+2), L i:=by
    rw [piece, Nat.add_sub_add_right]
    simp only [bd,map_sum,map_smul,sum_mul,smul_mul_assoc,L]
  have r:piece (sign f) (bd g) (n+1) p=∑ i∈range (n-p+2), R i:=by
    rw [piece,show n+1-p=n-p+1 by omega]
    simp only [bd,sign,map_sum,map_smul,mul_sum,
      smul_mul_assoc,mul_smul_comm,smul_smul,R,eps_mul,mul_comm (eps p)]
  have l':∑ i∈range (p+1), A i=∑ i∈range (p+1), L i:=by
    apply sum_congr rfl
    intro i hi
    have hi:=Nat.le_of_lt_succ (mem_range.mp hi)
    unfold A L piece
    rw [pull_mul,pull_pull,pull_pull,pull_pull,seg_left hp (by omega),back_skip hp hi]
  have r':∑ i∈range (n-p+1), A (p+1+i)=∑ i∈range (n-p+1), R (i+1):=by
    apply sum_congr rfl
    intro i hi
    have hi:=mem_range.mp hi
    unfold A R piece
    rw [show p+1+i=p+(i+1) by omega,pull_mul,pull_pull,pull_pull,pull_pull,
      seg_right hp (by omega),front_skip hp (by omega) (by omega)]
  have cancel:L (p+1) + R 0=0:=by
    unfold L R
    rw [pull_pull,pull_pull,seg_left hp le_rfl,seg_right hp (by omega),Nat.add_zero p,
      front_skip hp (by omega) (by omega),back_skip hp le_rfl,eps_succ,neg_smul,neg_add_cancel]
  change ∑ i∈range (n+2), A i=_
  rw [l,r,show n+2=p+1+(n-p+1) by omega,sum_range_add,l',r',sum_range_succ L (p+1),
    sum_range_succ' R,←add_add_add_comm, cancel,add_zero]

lemma bd_cup (f g:Fam C B):bd (cup f g)=cup (bd f) g + cup (sign f) (bd g):=by
  funext n
  rw [Pi.add_apply]
  cases n with
  | zero=>simp [bd,cup,piece]
  | succ n =>
    simp only [bd,cup,map_sum,Finset.smul_sum]
    rw [sum_comm, sum_range_succ' (piece (bd f) g _),sum_range_succ (piece (sign f) (bd g) _)]
    have l:piece (bd f) g (n+1) 0=0:=by simp [piece,bd]
    have r:piece (sign f) (bd g) (n+1) (n+1)=0:=by rw [piece,Nat.sub_self];simp [bd]
    rw [l,r,add_zero,add_zero,←sum_add_distrib]
    exact sum_congr rfl fun p hp=>piece_bd f g n p (Nat.le_of_lt_succ (mem_range.mp hp))

lemma bd_bd (f:Fam C B):bd (bd f)=0:=by
  funext n
  match n with
  | 0=>rfl
  | 1=>simp [bd]
  | n+2 =>
    let A (i j:ℕ):=eps i•eps j•pull (skip (n+1) i) (pull (skip n j) (f n))
    have opp {i j} (hi:i ≤ j) (hj:j < n+2):A i j=-A (j+1) i:=by
      have hi':i < n+2:=by omega
      have eq:skip n j≫skip (n+1) i=skip n i≫skip (n+1) (j+1):=by
        have h:=SimplexCategory.δ_comp_δ (i:=⟨i,hi'⟩) (j:=⟨j,hj⟩) hi
        simp only [skip,dif_pos hj,dif_pos hi',dif_pos (show i < n+1+2 by omega),
          dif_pos (show j+1 < n+1+2 by omega)]
        exact h.symm
      unfold A
      rw [pull_pull,pull_pull,eq,eps_succ,neg_smul,neg_neg,smul_comm]
    simp only [bd,map_sum,map_smul,Finset.smul_sum,Pi.zero_apply]
    change ∑ i∈range (n+1+2), ∑ j∈range (n+2), A i j=0
    rw [←sum_product' ]
    apply sum_involution (fun ij _=>if ij.1 ≤ ij.2 then (ij.2+1,ij.1) else (ij.2,ij.1-1))
    · rintro ⟨i,j⟩ h
      simp only [mem_product,mem_range] at h
      dsimp
      split
      · next he=>exact eq_neg_iff_add_eq_zero.mp (opp he h.2)
      · next he =>
        rw [opp (i:=j) (j:=i-1) (by omega) (by omega),show i-1+1=i by omega,add_neg_cancel]
    · rintro ⟨i,j⟩ _ _
      dsimp
      split <;> simp <;> omega
    · rintro ⟨i,j⟩ h
      dsimp
      by_cases he:i ≤ j
      · simp [he,show ¬j+1 ≤ i by omega]
      · simp [he,show j ≤ i-1 by omega,Nat.sub_add_cancel (show 1 ≤ i by omega)]
    · rintro ⟨i,j⟩ h
      simp only [mem_product,mem_range] at *
      split <;> dsimp <;> omega
open SimplexCategory in
lemma pull_deg (C:ConnectedCoalgebra.{v}) (j:Fin (n+1)):
    pull (σ j) (G C (n+1))=0:=
  ofConv_injective (LinearMap.ext fun x=>Bar.gen_deg j x)
open SimplexCategory in
lemma crush (C:ConnectedCoalgebra.{v}) (j:Fin (n+1)) (i:ℕ)
    (hi:i < n+2) (a:i≠j.val) (b:i≠j.val+1):
    pull (σ j) (pull (skip n i) (G C n))=0:=by
  rw [pull_pull,skip,dif_pos hi]
  cases n with
  | zero=>have:=j.isLt;omega
  | succ n =>
    by_cases h:j.val < i
    · rw [δ_comp_σ_of_gt' (show j.succ < (⟨i,hi⟩:Fin (n+3)) from
        (show j.val+1 < i by omega)),←pull_pull,pull_deg,map_zero]
    · have hj:=j.isLt
      let k:Fin (n+1):=⟨j.val-1,by omega⟩
      have e:j=k.succ:=Fin.ext (show j.val=j.val-1+1 by omega)
      let r:Fin (n+2):=⟨i,by omega⟩
      have er:r ≤ k.castSucc:=show i ≤ j.val-1 by omega
      rw [e,show (⟨i,hi⟩:Fin (n+3))=r.castSucc from rfl,δ_comp_σ_of_le er,←pull_pull,pull_deg,map_zero]
open SimplexCategory in
lemma bd_deg (C:ConnectedCoalgebra.{v}) (j:Fin (n+1)):
    pull (σ j) (bd (G C) (n+1))=0:=by
  have hj:=j.isLt
  rw [bd,map_sum,←sum_subset (s₁:={j.val,j.val+1})]
  · rw [sum_pair (show j.val≠j.val+1 by omega),map_smul,map_smul,pull_pull,pull_pull,
      skip,skip,dif_pos (show j.val < n+2 by omega),dif_pos (show j.val+1 < n+2 by omega),
      δ_comp_σ_self' (i:=j) (j:=⟨j.val,by omega⟩) rfl,δ_comp_σ_succ' (i:=j) (j:=⟨j.val+1,by omega⟩) rfl,eps_succ,neg_smul,add_neg_cancel]
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range];omega
  · intro i hi he
    simp only [mem_insert,mem_singleton,not_or] at he
    rw [map_smul,crush _ _ _ (mem_range.mp hi) he.1 he.2,smul_zero]
open SimplexCategory in
lemma sigma_val (i:Fin (n+1)) (j:Fin (n+2)):
    ((σ i).toOrderHom j).val=if j.val ≤ i.val then j.val else j.val-1:=by
  change (i.predAbove j).val=_
  split
  · next ht=>rw [Fin.predAbove_of_le_castSucc i j ht];rfl
  · next ht=>rw [Fin.predAbove_of_castSucc_lt i j (show i.val < j.val by omega)];rfl
open SimplexCategory in
lemma seg_deg (C:ConnectedCoalgebra.{v}) (j:Fin (n+1)) (p a:ℕ)
    (ha:a ≤ j.val) (hj:j.val < a+p) (hp:a+p ≤ n+1):
    pull (σ j) (pull (seg (n+1) a p) (G C p))=0:=by
  cases p with
  | zero=>omega
  | succ p =>
    let i:Fin (p+1):=⟨j.val-a,by omega⟩
    have h:seg (n+1) a (p+1)≫σ j=σ i≫seg n a p:=by
      apply simplex_ext
      intro k
      change ((σ j).toOrderHom ((seg _ _ _).toOrderHom k)).val =
        ((seg _ _ _).toOrderHom ((σ i).toOrderHom k)).val
      rw [sigma_val,seg_val,seg_val,sigma_val]
      have hk:=k.isLt
      have hi:i.val=j.val-a:=rfl
      split_ifs <;> omega
    rw [pull_pull,h,←pull_pull,pull_deg,map_zero]

def rule (C:ConnectedCoalgebra.{v}):Fam C (Cobar C):=
  -bd (G C) + cup (sign (G C)) (G C)

lemma rule_normal (C:ConnectedCoalgebra.{v}):Normal (rule C):=by
  apply normal
  · simp [rule,cup,piece,bd,G0]
  intro n j x
  suffices hz:pull (SimplexCategory.σ j) (rule C (n+1))=0 from
    DFunLike.congr_fun (congrArg ofConv hz) x
  simp only [rule,Pi.add_apply,Pi.neg_apply,map_add,map_neg,bd_deg,neg_zero,zero_add,cup,map_sum]
  apply sum_eq_zero
  intro p hp
  have hp:=mem_range.mp hp
  have hj:=j.isLt
  rw [piece,pull_mul,sign,map_smul,map_smul]
  by_cases h:j.val < p
  · rw [seg_deg C j p 0 (by omega) (by omega) (by omega),smul_zero,zero_mul]
  · rw [seg_deg C j (n+1-p) p (by omega) (by omega) (by omega),mul_zero]


lemma seg_front (hp:m ≤ n):seg n 0 m=frontSimplex m n hp:=by
  apply simplex_ext
  intro i
  rw [seg_val,zero_add,min_eq_left ((Nat.le_of_lt_succ i.isLt).trans hp)]
  rfl

lemma seg_back (hp:m ≤ n):seg n m (n-m)=backSimplex m n hp:=by
  apply simplex_ext
  intro i
  have hi:=i.isLt
  rw [seg_val,min_eq_left (by omega)]
  rfl

lemma del_eval (x:Chains C (n+1)):bd (G C) (n+1) x =
    generator C n (∑ i:Fin (n+2), (-1:ℤ)^i.val•face C i x):=by
  rw [bd,ofConv_sum,LinearMap.sum_apply,map_sum]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,skip,dif_pos i.isLt]
  rfl

lemma cup_eval (x:Chains C n):
    cup (sign (G C)) (G C) n x =
      ∑ p∈(Finset.Ioo 0 n).attach, (-1:ℤ) ^ p.val •
        splitTerm C n p.val (Finset.mem_Ioo.mp p.property).2.le x:=by
  let a:=piece (sign (G C)) (G C) n
  have e:cup (sign (G C)) (G C) n=∑ p∈(Finset.Ioo 0 n).attach, a p.val:=by
    rw [sum_attach]
    symm
    apply sum_subset
    · intro i hi; exact mem_range.mpr ((mem_Ioo.mp hi).2.trans (Nat.lt_succ_self _))
    intro p hp h
    simp only [mem_range,mem_Ioo] at hp h
    rcases (show p=0 ∨ p=n by omega) with rfl|rfl
    · simp [a,piece,sign,G0]
    · unfold a piece
      rw [Nat.sub_self,G0,map_zero,mul_zero]
  rw [e,ofConv_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro p _
  have hp:=(mem_Ioo.mp p.property).2.le
  unfold a piece sign
  rw [map_smul,smul_mul_assoc,seg_front hp,seg_back hp]
  rfl

lemma rule_eval (x:Chains C (n+1)):rule C (n+1) x=generatorDifferential C n x:=by
  change -(bd (G C) (n+1) x) + cup (sign (G C)) (G C) (n+1) x=_
  rw [del_eval,cup_eval]
  rfl

def explicit (C:ConnectedCoalgebra.{v}):Bar.Rule C where
  op n:=(rule C n).ofConv
  kill:=rule_normal C
  formula _ x:=rule_eval x

def diff (C:ConnectedCoalgebra.{v}):=(explicit C).deriv

lemma diff_G (x:Chains C n):diff C (generator C n x)=rule C n x:=
  (explicit C).deriv_gen _ _

lemma diff_mul {i j} {x y:Cobar C} (hx:x∈cobarDegree C i) (hy:y∈cobarDegree C j):
    diff C (x*y)=diff C x * y + eps i•(x * diff C y):=
  (explicit C).deriv_prod _ _ _ _ hx hy

lemma sign_sign (f:Fam C B):sign (sign f)=f:=by
  funext n; simp only [sign,smul_smul,eps_sq,one_smul]

lemma sign_bd (f:Fam C B):sign (bd f)=-bd (sign f):=by
  funext n
  cases n with
  | zero=>simp [sign,bd]
  | succ n =>
    simp only [sign,bd,Pi.neg_apply,eps_succ,map_smul,Finset.smul_sum,neg_smul,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [smul_comm]

lemma sign_cup (f g:Fam C B):sign (cup f g)=cup (sign f) (sign g):=by
  funext n
  simp only [sign,cup,piece,map_smul,Finset.smul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  apply sum_congr rfl
  intro p hp
  have eq:=Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hp))
  rw [←eps_mul,show n-p+p=n by omega]

lemma cup_add_left (f g h:Fam C B):cup (f+g) h=cup f h + cup g h:=by
  funext n
  simp only [cup,piece,Pi.add_apply,map_add,add_mul,sum_add_distrib]

lemma cup_add_right (f g h:Fam C B):cup f (g+h)=cup f g + cup f h:=by
  funext n
  simp only [cup,piece,Pi.add_apply,map_add,mul_add,sum_add_distrib]

lemma cup_neg_left (f g:Fam C B):cup (-f) g=-cup f g:=by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [←cup_add_left,neg_add_cancel]
  funext n
  simp [cup,piece]

lemma cup_neg_right (f g:Fam C B):cup f (-g)=-cup f g:=by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [←cup_add_right,neg_add_cancel]
  funext n
  simp [cup,piece]

lemma bd_add (f g:Fam C B):bd (f+g)=bd f + bd g:=by
  funext n;cases n <;> simp only [bd,Pi.add_apply,map_add,smul_add,sum_add_distrib,add_zero]

lemma bd_neg (f:Fam C B):bd (-f)=-bd f:=by
  funext n;cases n <;> simp only [bd,Pi.neg_apply,map_neg,smul_neg,sum_neg_distrib,neg_zero]

lemma sign_add (f g:Fam C B):sign (f+g)=sign f + sign g:=by
  funext n;simp only [sign,Pi.add_apply,smul_add]

lemma sign_neg (f:Fam C B):sign (-f)=-sign f:=by
  funext n;simp only [sign,Pi.neg_apply,smul_neg]

lemma mc (C:ConnectedCoalgebra.{v}):
    -bd (rule C) + (cup (sign (rule C)) (G C) - cup (G C) (rule C))=0:=by
  unfold rule
  have h:bd (sign (G C))=-sign (bd (G C)):=by rw [sign_bd,neg_neg]
  rw [bd_add,bd_neg,bd_bd,bd_cup,h,sign_add,sign_neg,sign_cup,sign_sign,cup_add_left,
    cup_add_right,cup_neg_right,cup_assoc]
  abel

def post (n:ℕ):Co C (Cobar C) n →ₗ[ℤ] Co C (Cobar C) n where
  toFun x:=toConv ((diff C).comp x.ofConv)
  map_add' x y:=ofConv_injective (LinearMap.ext fun z =>
    (diff C).map_add (x z) (y z))
  map_smul' r x:=ofConv_injective (LinearMap.ext fun z =>
    (diff C).map_smul r (x z))

lemma post_app (x:Co C (Cobar C) n) (z:Chains C n):
    post n x z=diff C (x z):=rfl

lemma post_G:post n (G C n)=rule C n:=
  ofConv_injective (LinearMap.ext fun x=>diff_G x)

lemma post_pull (t:⦋m⦌ ⟶ ⦋n⦌) (x:Co C (Cobar C) m):
    post n (pull t x)=pull t (post m x):=rfl

lemma post_bd:post n (bd (G C) n)=bd (rule C) n:=by
  cases n with
  | zero=>rw [bd,bd,map_zero]
  | succ n=>simp only [bd,map_sum,map_smul,post_pull,post_G]

lemma post_pair (t:⦋m⦌ ⟶ ⦋n⦌) (s:⦋l⦌ ⟶ ⦋n⦌):
    post n (pull t (G C m) * pull s (G C l)) =
      pull t (rule C m) * pull s (G C l) -
        eps m•(pull t (G C m) * pull s (rule C l)):=by
  cases m with
  | zero =>
    have hz:rule C 0=0:=by rw [← post_G,G0,map_zero]
    simp [G0,hz]
  | succ m =>
    apply ofConv_injective
    apply LinearMap.ext
    intro z
    let r:=Coalgebra.Repr.arbitrary ℤ z
    change diff C ((pull t (G C (m+1)) * pull s (G C l)).ofConv z) =
      (pull t (rule C (m+1)) * pull s (G C l)).ofConv z -
      eps (m+1)•((pull t (G C (m+1)) * pull s (rule C l)).ofConv z)
    rw [r.convMul_apply,r.convMul_apply,r.convMul_apply,map_sum,Finset.smul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    let x:=(C.obj.map t.op).toCoalgHom (r.left i)
    let y:=(C.obj.map s.op).toCoalgHom (r.right i)
    change diff C (generator C (m+1) x * generator C l y) =
      rule C (m+1) x * generator C l y -
        eps (m+1)•(generator C (m+1) x * rule C l y)
    rw [diff_mul (Bar.gen_mem _ _) (Bar.gen_mem _ _),diff_G,diff_G,eps_succ,neg_smul,sub_neg_eq_add]
    rfl

lemma post_cup:post n (cup (sign (G C)) (G C) n) =
    cup (sign (rule C)) (G C) n - cup (G C) (rule C) n:=by
  simp only [cup,piece,sign,map_sum,map_smul,smul_mul_assoc,post_pair,smul_sub,smul_smul,
    eps_sq,one_smul,sum_sub_distrib]

lemma diff_sq_gen (x:Chains C n):
    diff C (diff C (generator C n x))=0:=by
  rw [diff_G,← post_app]
  suffices e:post n (rule C n)=0 by rw [e];rfl
  change post n (-bd (G C) n + cup (sign (G C)) (G C) n)=0
  rw [map_add,map_neg,post_bd,post_cup]
  exact congrFun (mc C) n

/-- The full differential for an arbitrary connected simplicial coalgebra.
No assumption about projectivity of its underlying abelian groups is needed. -/
lemma diff_spec (C:ConnectedCoalgebra.{v}):IsCobarDifferential C (diff C):=by
  apply (explicit C).isDiff
  intro n x
  have h:=diff_sq_gen x
  rw [diff_G,rule_eval] at h
  exact h

lemma map_diff (f:C.obj ⟶ D.obj) (x:Cobar C):
    Bar.liftMap f (diff C x)=diff D (Bar.liftMap f x):=
  Bar.liftMap_comm f (diff_spec C) (diff_spec D) x

lemma quasi (f:C.obj ⟶ D.obj)
    (h:∀ n:ℕ,
      (∀ x∈cycles C (diff C) n, Bar.liftMap f x∈boundaries D (diff D) n →
        x∈boundaries C (diff C) n) ∧
      (∀ y∈cycles D (diff D) n, ∃ x∈cycles C (diff C) n,
        y - Bar.liftMap f x∈boundaries D (diff D) n)):
    IsOmegaQuasiIso f:=
  ⟨diff C, diff D, Bar.liftMap f, diff_spec C, diff_spec D,
    fun n x=>Bar.liftMap_gen f (n+1) x, map_diff f,
    fun _ _=>Bar.liftMap_mem f, h⟩
end Omega
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

section Universal
variable {W:Type*} [AddCommGroup W]
  (f:Letters C →ₗ[ℤ] Cobar C →ₗ[ℤ] W)

def prefixAction:Letters C →ₗ[ℤ] Module.End ℤ (Cobar C × W) where
  toFun l:=((LinearMap.mulLeft ℤ (TensorAlgebra.ι ℤ l)).prod (f l)) ∘ₗ
    LinearMap.fst ℤ _ _
  map_add' l k:=by
    apply LinearMap.ext
    intro z
    change (TensorAlgebra.ι ℤ (l+k) * z.1, f (l+k) z.1) =
      (TensorAlgebra.ι ℤ l * z.1, f l z.1) + (TensorAlgebra.ι ℤ k * z.1, f k z.1)
    rw [map_add, map_add, add_mul]
    rfl
  map_smul' s l:=by
    apply LinearMap.ext
    intro z
    change (TensorAlgebra.ι ℤ (s•l) * z.1, f (s•l) z.1) =
      s•(TensorAlgebra.ι ℤ l * z.1, f l z.1)
    rw [map_smul, map_smul, smul_mul_assoc]
    rfl

def prefixRep:Cobar C →ₐ[ℤ] Module.End ℤ (Cobar C × W):=
  TensorAlgebra.lift ℤ (prefixAction f)

lemma prefix_letter (l:Letters C) (z:Cobar C × W):
    prefixRep f (TensorAlgebra.ι ℤ l) z=(TensorAlgebra.ι ℤ l * z.1, f l z.1):=by
  rw [prefixRep, TensorAlgebra.lift_ι_apply]
  rfl

lemma prefix_fst (x:Cobar C) (z:Cobar C × W):(prefixRep f x z).1=x * z.1:=by
  induction x using TensorAlgebra.induction generalizing z with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    rfl
  | ι l=>rw [prefix_letter]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, Prod.fst_add, ha, hb, add_mul]
  | mul a b ha hb=>rw [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]

def extract:Cobar C →ₗ[ℤ] W:=
  AddMonoidHom.toIntLinearMap {
    toFun x:=(prefixRep f x (1,0)).2
    map_zero':=by simp
    map_add':=by intro a b; rw [map_add]; rfl }

lemma extract_one:extract f 1=0:=by
  change (prefixRep f 1 (1,0)).2=_
  rw [map_one]
  rfl

lemma extract_mul (l:Letters C) (x:Cobar C):
    extract f (TensorAlgebra.ι ℤ l * x)=f l x:=by
  change (prefixRep f _ (1,0)).2=_
  rw [map_mul, Module.End.mul_apply, prefix_letter]
  change f l (prefixRep f x (1,0)).1=_
  rw [prefix_fst, mul_one]
end Universal
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

abbrev L (C:ConnectedCoalgebra.{u}) (i:ℕ):=ReducedChains C i

def inc (C:ConnectedCoalgebra.{u}) (i:ℕ):L C i →ₗ[ℤ] Cobar C:=
  TensorAlgebra.ι ℤ∘ₗDFinsupp.lsingle i

lemma inc_mk (i:ℕ) (x:Chains C i):
    inc C i ((discardedChains C i).mkQ x)=generator C i x:=rfl

lemma inc_mem (i:ℕ) (x:L C i):
    inc C i x∈cobarDegree C (i-1):=by
  obtain ⟨a,rfl⟩:=(discardedChains C i).mkQ_surjective x
  exact gen_mem _ _

def peel (C:ConnectedCoalgebra.{u}) (i:ℕ):
    Cobar C →ₗ[ℤ] L C i ⊗[ℤ] Cobar C:=
  extract (TensorProduct.mk ℤ (L C i) (Cobar C)∘ₗDFinsupp.lapply i)

lemma peel_one (i:ℕ):peel C i 1=0:=extract_one _

lemma peel_inc (i:ℕ) (x:L C i) (y:Cobar C):
    peel C i (inc C i x * y)=x ⊗ₜ[ℤ] y:=by
  refine (extract_mul (C:=C) (TensorProduct.mk ℤ (L C i) (Cobar C)∘ₗDFinsupp.lapply i)
    (DFinsupp.single i x) y).trans ?_
  change (DFinsupp.single i x:Letters C) i ⊗ₜ[ℤ] y=_
  rw [DFinsupp.single_eq_same]

lemma peel_ne {i j:ℕ} (h:i≠j) (x:L C j) (y:Cobar C):
    peel C i (inc C j x * y)=0:=by
  refine (extract_mul (C:=C) (TensorProduct.mk ℤ (L C i) (Cobar C)∘ₗDFinsupp.lapply i)
    (DFinsupp.single j x) y).trans ?_
  change (DFinsupp.single j x:Letters C) i ⊗ₜ[ℤ] y=_
  rw [DFinsupp.single_eq_of_ne h, zero_tmul]

def joinHead (C:ConnectedCoalgebra.{u}) (i:ℕ):
    L C i ⊗[ℤ] Cobar C →ₗ[ℤ] Cobar C:=
  LinearMap.mul' ℤ _∘ₗ(inc C i).rTensor _

lemma join_pair (i:ℕ) (x:L C i) (y:Cobar C):
    joinHead C i (x ⊗ₜ[ℤ] y)=inc C i x * y:=by
  rw [joinHead, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

def Sparse (C:ConnectedCoalgebra.{u}):Prop:=
  ∀ i, i < 2 → ∀ x:Chains C i, generator C i x=0

def filt (C:ConnectedCoalgebra.{u}) (k n:ℕ):Submodule ℤ (Cobar C):=
  Submodule.span ℤ {z | ∃ (i j:ℕ) (x:Chains C i) (y:Cobar C),
    2 ≤ i∧i ≤ k∧i-1+j=n∧y∈cobarDegree C j∧generator C i x * y=z}

lemma filt_prod {i j k n:ℕ} (hi:2 ≤ i) (hk:i ≤ k) (hn:i-1+j=n)
    (x:Chains C i) {y:Cobar C} (hy:y∈cobarDegree C j):
    generator C i x * y∈filt C k n:=
  Submodule.subset_span ⟨i,j,x,y,hi,hk,hn,hy,rfl⟩

lemma filt_le (k n:ℕ):filt C k n ≤ cobarDegree C n:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,x,y,_,_,rfl,h,rfl⟩
  exact prod_mem (gen_mem i x) h

lemma filt_mono {k l n:ℕ} (h:k ≤ l):filt C k n ≤ filt C l n:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,x,y,hi,hk,hn,hy,rfl⟩
  exact filt_prod hi (hk.trans h) hn x hy

lemma filt_full (h:Sparse C) {n k:ℕ} (hn:0 < n) (hk:n+1 ≤ k):
    cobarDegree C n ≤ filt C k n:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl,rfl⟩
  cases w with
  | nil=>exact False.elim ((lt_irrefl 0) hn)
  | cons a w =>
    rcases a with ⟨i,x⟩
    rw [w_cons, deg_cons]
    rw [deg_cons] at hk
    by_cases hi:i < 2
    · rw [h i hi, zero_mul]; exact Submodule.zero_mem _
    exact filt_prod (le_of_not_gt hi) (by omega) rfl x (word_deg w)

lemma filt_short {k n:ℕ} (h:k < 2 ∨ n < 1) (x:Cobar C)
    (hx:x∈filt C k n):x=0:=by
  induction hx using Submodule.span_induction with
  | zero=>rfl
  | add a b _ _ ha hb=>rw [ha,hb,add_zero]
  | smul c x _ hx=>rw [hx, smul_zero]
  | mem x hx =>
    rcases hx with ⟨i,j,x,y,hi,hk,hn,_,_⟩
    omega
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

lemma filt_peel_zero {i k n:ℕ} (h:k < i) {x:Cobar C}
    (hx:x∈filt C k n):peel C i x=0:=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]
  | add a b _ _ ha hb=>rw [map_add, ha, hb, add_zero]
  | smul c x _ hx=>rw [map_zsmul, hx, smul_zero]
  | mem z hz =>
    rcases hz with ⟨j,_,a,b,_,hj,_,_,rfl⟩
    exact peel_ne (by omega:i≠j) ((discardedChains C j).mkQ a) b

lemma filt_sub {i n:ℕ} {x:Cobar C} (hx:x∈filt C i n):
    x - joinHead C i (peel C i x)∈filt C (i-1) n:=by
  induction hx using Submodule.span_induction with
  | zero=>simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c x _ hx =>
    rw [map_zsmul, map_zsmul, ← smul_sub]
    exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    rcases hz with ⟨j,l,a,b,hj,hk,hn,hb,rfl⟩
    by_cases e:i=j
    · subst j
      rw [← inc_mk, peel_inc, join_pair, sub_self]
      exact Submodule.zero_mem _
    have ht:generator C j a * b∈filt C (i-1) n:=filt_prod hj (by omega) hn a hb
    rw [filt_peel_zero (by omega:i-1 < i) ht, map_zero, sub_zero]
    exact ht

lemma filt_lower {i n:ℕ} {x:Cobar C} (hx:x∈filt C i n)
    (hp:peel C i x=0):x∈filt C (i-1) n:=by
  have h:=filt_sub hx
  rw [hp, map_zero, sub_zero] at h
  exact h

lemma filt_mul {k n m:ℕ} {x y:Cobar C} (hx:x∈filt C k n)
    (hy:y∈cobarDegree C m):x * y∈filt C k (n+m):=by
  induction hx using Submodule.span_induction with
  | zero=>rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb=>rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c x _ hx=>rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    rcases hz with ⟨i,j,a,b,hi,hk,hn,hb,rfl⟩
    rw [mul_assoc]
    exact filt_prod hi hk (by omega) a (prod_mem hb hy)

lemma peel_tail {k n q:ℕ} {x:Cobar C} (hx:x∈filt C k n)
    (hq:k-1+q=n):
    ∃ z:L C k ⊗[ℤ] ↥(cobarDegree C q),
      (cobarDegree C q).subtype.lTensor (L C k) z=peel C k x:=by
  induction hx using Submodule.span_induction with
  | zero=>exact ⟨0, by rw [map_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩:=ha
    obtain ⟨v,hv⟩:=hb
    exact ⟨u+v, by rw [map_add, hu, hv, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨u,hu⟩:=hx
    exact ⟨c•u, by rw [map_zsmul, hu, map_zsmul]⟩
  | mem z hz =>
    rcases hz with ⟨i,j,a,b,hi,hk,hn,hb,rfl⟩
    by_cases e:k=i
    · subst i
      have hj:j=q:=by omega
      subst j
      refine ⟨(discardedChains C k).mkQ a ⊗ₜ[ℤ] (⟨b,hb⟩:↥(cobarDegree C q)), ?_⟩
      rw [LinearMap.lTensor_tmul, ← inc_mk, peel_inc]
      rfl
    exact ⟨0, by rw [map_zero, ← inc_mk, peel_ne e]⟩
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {d:Cobar C →ₗ[ℤ] Cobar C}

lemma d_degree (hd:IsCobarDifferential C d) {n:ℕ} {x:Cobar C}
    (hx:x∈cobarDegree C n):d x∈cobarDegree C (n-1):=by
  cases n with
  | zero=>rw [hd.2.1 x hx]; exact Submodule.zero_mem _
  | succ n=>exact hd.2.2.1 n x hx

lemma edge_split (h:Sparse C) (n p:ℕ) (hp:p ≤ n) (hn:n < 4)
    (a:Chains C n):splitTerm C n p hp a=0:=by
  change cut C n p hp (Coalgebra.comul (R:=ℤ) a)=0
  generalize Coalgebra.comul (R:=ℤ) a=t
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | add a b ha hb=>rw [map_add,ha,hb,add_zero]
  | tmul a b =>
    rw [cut_pair]
    by_cases e:p < 2
    · rw [h p e,zero_mul]
    rw [h (n-p) (by omega),mul_zero]

lemma edge_d {d:Cobar C →ₗ[ℤ] Cobar C} (h:Sparse C) (hd:IsCobarDifferential C d)
    (n:ℕ) (hn:n+1 < 4) (a:Chains C (n+1)):
    d (generator C (n+1) a) =
      -generator C n (∑ i:Fin (n+2), (-1:ℤ)^i.val•face C i a):=by
  rw [hd.2.2.2.2.1,generatorDifferential]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _=>?_)
  rw [edge_split h _ _ _ hn,smul_zero]


lemma d_gen2 (h:Sparse C) (hd:IsCobarDifferential C d) (a:Chains C 2):
    d (generator C 2 a)=0:=by
  rw [edge_d h hd 1 (by decide),h 1 (by decide),neg_zero]

lemma d_gen_filt (h:Sparse C) (hd:IsCobarDifferential C d)
    {i:ℕ} (hi:2 ≤ i) (a:Chains C i):
    d (generator C i a)∈filt C (i-1) (i-1-1):=by
  by_cases e:i=2
  · subst i; rw [d_gen2 h hd]; exact Submodule.zero_mem _
  exact filt_full h (by omega) (by omega) (d_degree hd (gen_mem i a))

lemma d_filt (h:Sparse C) (hd:IsCobarDifferential C d)
    {k n:ℕ} {x:Cobar C} (hx:x∈filt C k n):d x∈filt C k (n-1):=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb=>rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha=>rw [map_zsmul]; exact Submodule.smul_mem _ _ ha
  | mem z hz =>
    rcases hz with ⟨i,j,a,b,hi,hk,hn,hb,rfl⟩
    rw [hd.2.2.2.2.2 _ _ _ _ (gen_mem i a) hb]
    apply Submodule.add_mem
    · rw [show n-1=i-1-1+j by omega]
      exact filt_mono (by omega:i-1 ≤ k) (filt_mul (d_gen_filt h hd hi a) hb)
    apply Submodule.smul_mem
    cases j with
    | zero=>rw [hd.2.1 b hb, mul_zero]; exact Submodule.zero_mem _
    | succ j=>exact filt_prod hi hk (by omega) a (hd.2.2.1 j b hb)

lemma d_peel (h:Sparse C) (hd:IsCobarDifferential C d)
    {k n:ℕ} {x:Cobar C} (hx:x∈filt C k n):
    peel C k (d x)=(-1:ℤ)^(k-1)•d.lTensor (L C k) (peel C k x):=by
  induction hx using Submodule.span_induction with
  | zero=>simp
  | add a b _ _ ha hb=>rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]
  | smul c a _ ha =>
    rw [map_zsmul, map_zsmul, ha, map_zsmul, map_zsmul, smul_comm]
  | mem z hz =>
    rcases hz with ⟨i,j,a,b,hi,hk,hn,hb,rfl⟩
    rw [hd.2.2.2.2.2 _ _ _ _ (gen_mem i a) hb, map_add,
      filt_peel_zero (by omega:i-1 < k) (filt_mul (d_gen_filt h hd hi a) hb),
      zero_add, map_zsmul, ← inc_mk]
    by_cases e:k=i
    · subst k
      rw [peel_inc, peel_inc, LinearMap.lTensor_tmul]
    rw [peel_ne e, peel_ne e, map_zero, smul_zero, smul_zero]
end Bar
namespace Bar

section TensorKernels
local instance (priority:=2000) prodMod (W U:Type*) [AddCommGroup W] [AddCommGroup U]
    [Module ℤ W] [Module ℤ U]:Module ℤ (W × U):=Prod.instModule
local instance (priority:=2000) subMod {V:Type*} [AddCommGroup V] [Module ℤ V]
    (S:Submodule ℤ V):Module ℤ S:=S.module
variable {M V W U:Type*} [AddCommGroup M] [AddCommGroup V]
  [AddCommGroup W] [AddCommGroup U] [Module ℤ M] [Module ℤ V]
  [Module ℤ W] [Module ℤ U]

lemma tensor_prod_zero (f:V →ₗ[ℤ] W) (g:V →ₗ[ℤ] U)
    (t:M ⊗[ℤ] V) (h₁:f.lTensor M t=0) (h₂:g.lTensor M t=0):
    (f.prod g).lTensor M t=0:=by
  have h:(f.prod g).lTensor M t =
      (LinearMap.inl ℤ W U).lTensor M (f.lTensor M t) +
      (LinearMap.inr ℤ W U).lTensor M (g.lTensor M t):=by
    clear h₁ h₂
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul m x =>
      simp only [LinearMap.lTensor_tmul, LinearMap.prod_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← tmul_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    | add a b ha hb=>simp only [map_add, ha, hb]; abel
  rw [h, h₁, h₂, map_zero, map_zero, add_zero]

lemma tensor_kernel_induction [Module.Flat ℤ M] (S:Submodule ℤ V)
    (f:V →ₗ[ℤ] W) (g:V →ₗ[ℤ] U) (P:M ⊗[ℤ] V → Prop)
    (t:M ⊗[ℤ] V) (ht:∃ u:M ⊗[ℤ] ↥S, S.subtype.lTensor M u=t)
    (hf:f.lTensor M t=0) (hg:g.lTensor M t=0)
    (z:P 0) (a:∀ t u, P t → P u → P (t+u))
    (p:∀ m x, x∈S → f x=0 → g x=0 → P (m ⊗ₜ[ℤ] x)):P t:=by
  obtain ⟨u,rfl⟩:=ht
  let F:=(f.prod g).comp S.subtype
  have ht':F.lTensor M u=0:=by
    rw [LinearMap.lTensor_comp_apply]
    exact tensor_prod_zero _ _ _ hf hg
  obtain ⟨v,hv⟩:=(Module.Flat.lTensor_exact M (LinearMap.exact_subtype_ker_map F) u).mp ht'
  rw [← hv]
  clear hv
  induction v using TensorProduct.induction_on with
  | zero=>rw [map_zero, map_zero]; exact z
  | add b c hb hc=>rw [map_add, map_add]; exact a _ _ hb hc
  | tmul m x =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    have h:(f x.val.val, g x.val.val)=(0,0):=x.property
    exact p m _ x.val.property (congrArg Prod.fst h) (congrArg Prod.snd h)
end TensorKernels
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {d:Cobar C →ₗ[ℤ] Cobar C}
  {H:Type*} [AddCommGroup H] [Module ℤ H] {θ:Cobar C →ₗ[ℤ] H}

def Blind (θ:Cobar C →ₗ[ℤ] H) (x:Cobar C):Prop:=
  ∀ i, θ.lTensor (L C i) (peel C i x)=0

lemma Blind.sub {x y:Cobar C} (hx:Blind θ x) (hy:Blind θ y):Blind θ (x-y):=by
  intro i
  rw [map_sub, map_sub, hx, hy, sub_zero]

lemma Blind.add {x y:Cobar C} (hx:Blind θ x) (hy:Blind θ y):Blind θ (x+y):=by
  intro i
  rw [map_add, map_add, hx, hy, add_zero]

lemma Blind.smul {x:Cobar C} (hx:Blind θ x) (s:ℤ):Blind θ (s•x):=by
  intro i
  rw [map_zsmul, map_zsmul, hx, smul_zero]

lemma blind_zero (θ:Cobar C →ₗ[ℤ] H):Blind θ 0:=by
  intro i
  rw [map_zero, map_zero]

lemma blind_prod {x y:Cobar C} {k n:ℕ} (hx:x∈filt C k n)
    (h:∀ a, θ (a*y)=0):Blind θ (x*y):=by
  induction hx using Submodule.span_induction with
  | zero=>rw [zero_mul]; exact blind_zero _
  | add a b _ _ ha hb=>rw [add_mul]; exact ha.add hb
  | smul c a _ ha=>rw [smul_mul_assoc]; exact ha.smul _
  | mem z hz =>
    rcases hz with ⟨i,j,a,b,_,_,_,_,rfl⟩
    intro l
    rw [mul_assoc, ← inc_mk]
    by_cases e:l=i
    · subst l
      rw [peel_inc, LinearMap.lTensor_tmul, h, tmul_zero]
    rw [peel_ne e, map_zero]

lemma blind_gen {y:Cobar C} (i:ℕ) (a:Chains C i) (h:θ y=0):
    Blind θ (generator C i a * y):=by
  intro l
  rw [← inc_mk]
  by_cases e:l=i
  · subst l
    rw [peel_inc, LinearMap.lTensor_tmul, h, tmul_zero]
  rw [peel_ne e, map_zero]

lemma sign_sq (i:ℕ):(-1:ℤ)^i * (-1:ℤ)^i=1:=by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma peel_cycle (h:Sparse C) (hd:IsCobarDifferential C d)
    {k n:ℕ} {x:Cobar C} (hx:x∈filt C k n) (hc:d x=0):
    d.lTensor (L C k) (peel C k x)=0:=by
  have e:=congrArg (fun t=>(-1:ℤ)^(k-1)•t) (d_peel h hd hx)
  rw [hc, map_zero, smul_zero, smul_smul, sign_sq, one_smul] at e
  exact e.symm
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {d:Cobar C →ₗ[ℤ] Cobar C}
  {H:Type*} [AddCommGroup H] [Module ℤ H] {θ:Cobar C →ₗ[ℤ] H}

structure Test (d:Cobar C →ₗ[ℤ] Cobar C) (θ:Cobar C →ₗ[ℤ] H):Prop where
  sparse:Sparse C
  diff:IsCobarDifferential C d
  flat:∀ i, Module.Flat ℤ (L C i)
  ideal:∀ y, θ y=0 → ∀ a, θ (a*y)=0
  supported:∀ n, 0 < n → n≠3 → ∀ y∈cobarDegree C n, θ y=0
  supply:∀ y∈cobarDegree C 3, ∃ z∈cobarDegree C 3, d z=0∧θ z=θ y
  adjust:∀ n, ∀ x∈cobarDegree C n, d x=0 → θ x=0 →
    ∃ y∈cobarDegree C (n+1), Blind θ (x - d y)

def Detects (d:Cobar C →ₗ[ℤ] Cobar C) (θ:Cobar C →ₗ[ℤ] H) (n:ℕ):Prop:=
  ∀ x∈cobarDegree C n, d x=0 → θ x=0 → x∈boundaries C d n

lemma Test.solve_tail (T:Test d θ) {q:ℕ} (ih:Detects d θ q)
    {x:Cobar C} (hx:x∈cobarDegree C q) (hc:d x=0) (ht:θ x=0):
    ∃ y∈cobarDegree C (q+1), d y=x∧θ y=0:=by
  obtain ⟨y,hy,he⟩:=ih x hx hc ht
  by_cases h:q+1=3
  · obtain rfl:q=2:=by omega
    obtain ⟨z,hz,ez,tz⟩:=T.supply _ hy
    exact ⟨y-z, Submodule.sub_mem _ hy hz,by rw [map_sub,ez,sub_zero,he],
      by rw [map_sub,tz,sub_self]⟩
  exact ⟨y,hy,he,T.supported _ (by omega) h y hy⟩

lemma Test.top_term (T:Test d θ) {k n q:ℕ} (hk:2 ≤ k) (hq:k-1+q=n)
    (ih:Detects d θ q) (m:L C k) {x:Cobar C}
    (hx:x∈cobarDegree C q) (hc:d x=0) (ht:θ x=0):
    ∃ y∈cobarDegree C (n+1), d y∈filt C k n∧Blind θ (d y) ∧
      peel C k (d y)=m ⊗ₜ[ℤ] x:=by
  obtain ⟨a,rfl⟩:=(discardedChains C k).mkQ_surjective m
  obtain ⟨b,hb,he,hθ⟩:=T.solve_tail ih hx hc ht
  let y:=generator C k a * b
  have hy:y∈filt C k (n+1):=filt_prod hk le_rfl (by omega) a hb
  let s:=(-1:ℤ)^(k-1)
  refine ⟨s•y, Submodule.smul_mem _ _ (filt_le _ _ hy), ?_, ?_, ?_⟩
  · rw [map_zsmul]
    have e:=d_filt T.sparse T.diff hy
    rw [Nat.add_sub_cancel] at e
    exact Submodule.smul_mem _ _ e
  · rw [map_zsmul]
    apply Blind.smul
    unfold y
    rw [T.diff.2.2.2.2.2 _ _ _ _ (gen_mem k a) hb, he]
    exact (blind_prod (d_gen_filt T.sparse T.diff hk a) (T.ideal _ hθ)).add
      ((blind_gen _ _ ht).smul _)
  · unfold s
    rw [map_zsmul, map_zsmul, d_peel T.sparse T.diff hy, smul_smul,
      sign_sq, one_smul]
    unfold y
    rw [← inc_mk, peel_inc, LinearMap.lTensor_tmul, he]
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {d:Cobar C →ₗ[ℤ] Cobar C}
  {H:Type*} [AddCommGroup H] [Module ℤ H] {θ:Cobar C →ₗ[ℤ] H}

lemma Test.kill_top (T:Test d θ) {k n q:ℕ} (hk:2 ≤ k) (hq:k-1+q=n)
    (ih:Detects d θ q) {x:Cobar C} (hx:x∈filt C k n) (hc:d x=0)
    (ht:Blind θ x):
    ∃ y∈cobarDegree C (n+1), d y∈filt C k n∧Blind θ (d y) ∧
      peel C k (d y)=peel C k x:=by
  let _:=T.flat k
  refine tensor_kernel_induction (cobarDegree C q) d θ
    (fun t=>∃ y∈cobarDegree C (n+1), d y∈filt C k n∧Blind θ (d y) ∧
      peel C k (d y)=t) (peel C k x) (peel_tail hx hq)
      (peel_cycle T.sparse T.diff hx hc) (ht k) ?_ ?_ ?_
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    exact ⟨Submodule.zero_mem _,blind_zero _,map_zero _⟩
  · rintro t u ⟨a,ha,fa,ba,ea⟩ ⟨b,hb,fb,bb,eb⟩
    refine ⟨a+b,Submodule.add_mem _ ha hb,?_⟩
    rw [map_add]
    exact ⟨Submodule.add_mem _ fa fb,ba.add bb,by rw [map_add,ea,eb]⟩
  · intro m y hy cy ty
    exact T.top_term hk hq ih m hy cy ty

lemma Test.lower (T:Test d θ) {n k:ℕ}
    (ih:∀ q, q < n → Detects d θ q) (hkn:k ≤ n+1)
    {x:Cobar C} (hx:x∈filt C k n) (hc:d x=0) (ht:Blind θ x):
    x∈boundaries C d n:=by
  induction k generalizing x with
  | zero =>
    rw [filt_short (Or.inl (by decide)) x hx]
    exact Submodule.zero_mem _
  | succ k ind =>
    by_cases hk:k+1 < 2
    · rw [filt_short (Or.inl hk) x hx]
      exact Submodule.zero_mem _
    obtain ⟨y,hy,fy,by',ey⟩:=T.kill_top (by omega) (q:=n-k) (by omega)
      (ih _ (by omega)) hx hc ht
    have hf:=
      filt_lower (Submodule.sub_mem _ hx fy) (by rw [map_sub,ey,sub_self])
    rw [Nat.add_sub_cancel] at hf
    have hb:=ind (by omega) hf (by rw [map_sub,hc,T.diff.2.2.2.1,sub_zero]) (ht.sub by')
    exact (Submodule.sub_mem_iff_left _ (show d y∈boundaries C d n from ⟨y,hy,rfl⟩)).mp hb

lemma Test.detects (T:Test d θ) (hz:Detects d θ 0) (n:ℕ):Detects d θ n:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h:n=0
    · subst n; exact hz
    intro x hx hc ht
    obtain ⟨y,hy,hb⟩:=T.adjust n x hx hc ht
    have hm:=Submodule.sub_mem _ hx (T.diff.2.2.1 n y hy)
    have hd:d (x - d y)=0:=by rw [map_sub,hc,T.diff.2.2.2.1,sub_zero]
    have h':=T.lower ih le_rfl (filt_full T.sparse (by omega) le_rfl hm) hd hb
    exact (Submodule.sub_mem_iff_left _ (show d y∈boundaries C d n from ⟨y,hy,rfl⟩)).mp h'
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

def aug (C:ConnectedCoalgebra.{u}):Cobar C →ₐ[ℤ] ℤ:=
  TensorAlgebra.lift ℤ 0

lemma aug_inc (n:ℕ) (x:L C n):aug C (inc C n x)=0:=by
  rw [aug, inc, LinearMap.comp_apply, TensorAlgebra.lift_ι_apply]
  rfl

lemma aug_gen (n:ℕ) (x:Chains C n):aug C (generator C n x)=0:=by
  rw [← inc_mk, aug_inc]

lemma aug_pos {n:ℕ} (hn:0 < n) {x:Cobar C}
    (hx:x∈cobarDegree C n):aug C x=0:=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]
  | add a b _ _ ha hb=>rw [map_add,ha,hb,add_zero]
  | smul r a _ ha=>rw [map_zsmul,ha,smul_zero]
  | mem z hz =>
    rcases hz with ⟨w,rfl,rfl⟩
    cases w with
    | nil=>exact False.elim ((lt_irrefl 0) hn)
    | cons a w =>
      rcases a with ⟨i,a⟩
      rw [w_cons, map_mul, aug_gen, zero_mul]

lemma aug_scalar (h:Sparse C) {x:Cobar C} (hx:x∈cobarDegree C 0):
    x=aug C x•(1:Cobar C):=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero,zero_smul]
  | add a b _ _ ha hb=>rw [map_add,add_smul,← ha,← hb]
  | smul r a _ ha=>rw [map_zsmul,smul_assoc,← ha]
  | mem z hz =>
    rcases hz with ⟨w,hw,rfl⟩
    cases w with
    | nil=>change (1:Cobar C)=aug C 1•(1:Cobar C); rw [map_one,one_smul]
    | cons a w =>
      rcases a with ⟨i,a⟩
      rw [deg_cons] at hw
      rw [w_cons, h i (by omega),zero_mul,map_zero,zero_smul]

def linearPart (C:ConnectedCoalgebra.{u}) (i:ℕ):Cobar C →ₗ[ℤ] L C i:=
  (TensorProduct.rid ℤ (L C i)).toLinearMap ∘ₗ
    (aug C).toLinearMap.lTensor (L C i)∘ₗpeel C i

lemma linear_one (i:ℕ):linearPart C i 1=0:=by
  rw [linearPart, LinearMap.comp_apply, LinearMap.comp_apply, peel_one, map_zero, map_zero]

lemma linear_mul (i:ℕ) (a:L C i) (y:Cobar C):
    linearPart C i (inc C i a * y)=aug C y•a:=by
  rw [linearPart, LinearMap.comp_apply, LinearMap.comp_apply, peel_inc,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  rfl

lemma linear_ne {i j:ℕ} (h:i≠j) (a:L C j) (y:Cobar C):
    linearPart C i (inc C j a * y)=0:=by
  rw [linearPart, LinearMap.comp_apply, LinearMap.comp_apply, peel_ne h, map_zero, map_zero]
end Bar
namespace Bar
section
variable {V:Type*} [AddCommGroup V]

lemma izero (s:ℤ):s•(0:V)=0:=smul_zero _
lemma iadd (s:ℤ) (a b:V):s•(a+b)=s•a + s•b:=smul_add _ _ _
lemma iadd' (s t:ℤ) (a:V):(s+t)•a=s•a + t•a:=add_smul _ _ _
lemma icomm (s t:ℤ) (a:V):s•t•a=t•s•a:=smul_comm _ _ _
lemma imul (s t:ℤ) (a:V):(s*t)•a=s•t•a:=mul_smul _ _ _
lemma imul' (s t:ℤ) (a:V):(s•t)•a=s•t•a:=smul_assoc _ _ _

end
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

lemma linear_inc (i:ℕ) (a:L C i):linearPart C i (inc C i a)=a:=by
  simpa only [mul_one, map_one, one_smul] using linear_mul (C:=C) i a 1

lemma linear_off {i j:ℕ} (h:i≠j) (a:L C j):linearPart C i (inc C j a)=0:=by
  simpa only [mul_one] using linear_ne (C:=C) h a 1

lemma linear_deg {i n:ℕ} (h:i≠n+1) {x:Cobar C} (hx:x∈cobarDegree C n):
    linearPart C i x=0:=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]
  | add a b _ _ ha hb=>rw [map_add,ha,hb,add_zero]
  | smul c a _ ha=>rw [map_zsmul,ha,izero]
  | mem z hz =>
    rcases hz with ⟨w,rfl,rfl⟩
    cases w with
    | nil=>exact linear_one _
    | cons a w =>
      rcases a with ⟨j,a⟩
      rw [w_cons]
      by_cases e:j=0
      · subst j; rw [gen0, zero_mul, map_zero]
      rw [← inc_mk]
      by_cases e':i=j
      · subst j
        rw [deg_cons] at h
        rw [linear_mul, aug_pos (by omega) (word_deg w), zero_smul]
      exact linear_ne e' _ _

lemma lin_prod (i:ℕ) (x y:Cobar C):
    linearPart C i (x*y)=aug C y•linearPart C i x + aug C x•linearPart C i y:=by
  induction x using Bar.induction generalizing y with
  | unit=>rw [one_mul,linear_one,izero,zero_add,map_one,one_smul]
  | zero=>simp [izero]
  | gen n a =>
    rw [aug_gen,zero_smul,add_zero,← inc_mk]
    by_cases e:i=n
    · subst n; rw [linear_mul,linear_inc]
    rw [linear_ne e,linear_off e,izero]
  | add x z hx hz =>
    rw [add_mul,map_add,hx,hz,map_add,map_add,iadd,iadd']
    abel
  | smul s x hx =>
    rw [smul_mul_assoc,map_zsmul,hx,map_zsmul,map_zsmul,iadd,icomm s,imul']
  | mul x z hx hz =>
    rw [mul_assoc,hx,hx,hz,map_mul,map_mul,iadd,iadd,
      imul,imul,icomm (aug C z) (aug C y),icomm (aug C x) (aug C y),add_assoc]
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type*} [AddCommGroup H] [Module ℤ H]

def value (φ:L C 4 →ₗ[ℤ] H):Cobar C →ₗ[ℤ] H:=
  φ∘ₗlinearPart C 4

lemma val_deg (φ:L C 4 →ₗ[ℤ] H) {n:ℕ} (h:n≠3)
    {x:Cobar C} (hx:x∈cobarDegree C n):value φ x=0:=by
  rw [value,LinearMap.comp_apply,linear_deg (by omega) hx,map_zero]

lemma val_prod (φ:L C 4 →ₗ[ℤ] H) (x y:Cobar C):
    value φ (x*y)=aug C y•value φ x + aug C x•value φ y:=by
  simp only [value,LinearMap.comp_apply,lin_prod,map_add,map_zsmul]

lemma val_inc (φ:L C 4 →ₗ[ℤ] H) (a:L C 4):value φ (inc C 4 a)=φ a:=by
  rw [value,LinearMap.comp_apply,linear_inc]

def row (φ:L C 4 →ₗ[ℤ] H) (i:ℕ):Cobar C →ₗ[ℤ] L C i ⊗[ℤ] H:=
  (value φ).lTensor (L C i)∘ₗpeel C i

lemma row_one (φ:L C 4 →ₗ[ℤ] H) (i:ℕ):row φ i 1=0:=by
  rw [row,LinearMap.comp_apply,peel_one,map_zero]

lemma row_mul (φ:L C 4 →ₗ[ℤ] H) (i:ℕ) (a:L C i) (y:Cobar C):
    row φ i (inc C i a * y)=a ⊗ₜ[ℤ] value φ y:=by
  rw [row,LinearMap.comp_apply,peel_inc,LinearMap.lTensor_tmul]

lemma row_off (φ:L C 4 →ₗ[ℤ] H) {i j:ℕ} (h:i≠j) (a:L C j) (y:Cobar C):
    row φ i (inc C j a * y)=0:=by
  rw [row,LinearMap.comp_apply,peel_ne h,map_zero]

lemma row_inc (φ:L C 4 →ₗ[ℤ] H) (i j:ℕ) (a:L C j):
    row φ i (inc C j a)=0:=by
  have hv:value φ 1=0:=val_deg _ (by decide) (unit_mem C)
  by_cases h:i=j
  · subst j
    simpa only [mul_one,hv,tmul_zero] using row_mul φ i a 1
  simpa only [mul_one] using row_off φ h a 1

lemma row_deg (φ:L C 4 →ₗ[ℤ] H) {i n:ℕ} (h:i+2≠n)
    {x:Cobar C} (hx:x∈cobarDegree C n):row φ i x=0:=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]
  | add a b _ _ ha hb=>rw [map_add,ha,hb,add_zero]
  | smul c a _ ha=>rw [map_zsmul,ha,smul_zero]
  | mem z hz =>
    rcases hz with ⟨w,rfl,rfl⟩
    cases w with
    | nil=>exact row_one _ _
    | cons a w =>
      rcases a with ⟨j,a⟩
      rw [w_cons]
      by_cases e:j=0
      · subst j; rw [gen0, zero_mul, map_zero]
      rw [← inc_mk]
      by_cases e':i=j
      · subst j
        rw [deg_cons] at h
        rw [row_mul, val_deg _ (by omega) (word_deg w), tmul_zero]
      exact row_off _ e' _ _
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type*} [AddCommGroup H] [Module ℤ H]

lemma zt (i:ℕ) (m:L C i) (y:H) (r:ℤ):
    (r•m) ⊗ₜ[ℤ] y=r•(m ⊗ₜ[ℤ] y):=
  map_zsmul ((TensorProduct.mk ℤ (L C i) H).flip y) r m

lemma tz (i:ℕ) (m:L C i) (y:H) (r:ℤ):
    m ⊗ₜ[ℤ] (r•y)=r•(m ⊗ₜ[ℤ] y):=
  map_zsmul (TensorProduct.mk ℤ (L C i) H m) r y

lemma row_gen (φ:L C 4 →ₗ[ℤ] H) (i j:ℕ) (a:L C j) (y:Cobar C):
    row φ i (inc C j a * y)=linearPart C i (inc C j a) ⊗ₜ[ℤ] value φ y:=by
  by_cases e:i=j
  · subst j; rw [row_mul,linear_inc]
  rw [row_off φ e,linear_off e,zero_tmul]

lemma row_prod (φ:L C 4 →ₗ[ℤ] H) (i:ℕ) {x:Cobar C} {k n:ℕ}
    (hx:x∈filt C k n) (y:Cobar C):
    row φ i (x*y)=aug C y•row φ i x + linearPart C i x ⊗ₜ[ℤ] value φ y:=by
  induction hx using Submodule.span_induction with
  | zero=>simp
  | add a b _ _ ha hb =>
    rw [add_mul,map_add,ha,hb,map_add,map_add,add_tmul,smul_add]
    abel
  | smul c a _ ha =>
    rw [smul_mul_assoc,map_zsmul,ha,map_zsmul,map_zsmul,smul_add,
      zt,smul_comm c]
  | mem z hz =>
    rcases hz with ⟨j,l,a,b,_,_,_,_,rfl⟩
    rw [mul_assoc,← inc_mk,row_gen,row_gen,val_prod,lin_prod,aug_inc,
      zero_smul,add_zero,tmul_add,tz,tz,zt]

lemma linear_blind (φ:L C 4 →ₗ[ℤ] H) (x:Cobar C)
    (ha:∀ i, linearPart C i x=0) (hb:∀ i, row φ i x=0) (i:ℕ):
    (aug C).toLinearMap.lTensor (L C i) (peel C i x)=0 ∧
    (value φ).lTensor (L C i) (peel C i x)=0:=by
  refine ⟨?_,hb i⟩
  apply (TensorProduct.rid ℤ (L C i)).injective
  rw [map_zero]
  exact ha i
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type*} [AddCommGroup H] [Module ℤ H]
  {d:Cobar C →ₗ[ℤ] Cobar C}

def delta (d:Cobar C →ₗ[ℤ] Cobar C) (i:ℕ):L C (i+1) →ₗ[ℤ] L C i:=
  linearPart C i∘ₗd∘ₗinc C (i+1)

def capMap (d:Cobar C →ₗ[ℤ] Cobar C) (φ:L C 4 →ₗ[ℤ] H) (i:ℕ):
    L C (i+4) →ₗ[ℤ] L C i ⊗[ℤ] H:=
  row φ i∘ₗd∘ₗinc C (i+4)

lemma d_one (h:Sparse C) (hd:IsCobarDifferential C d) {x:Cobar C}
    (hx:x∈cobarDegree C 1):d x=0:=by
  have h':=filt_full h (by decide) le_rfl hx
  clear hx
  induction h' using Submodule.span_induction with
  | zero=>rw [map_zero]
  | add a b _ _ ha hb=>rw [map_add,ha,hb,add_zero]
  | smul r a _ ha=>rw [map_zsmul,ha,smul_zero]
  | mem z hz =>
    rcases hz with ⟨i,j,a,b,hi,_,he,hb,rfl⟩
    obtain rfl:i=2:=by omega
    obtain rfl:j=0:=by omega
    rw [hd.2.2.2.2.2 _ _ _ _ (gen_mem 2 a) hb,d_gen2 h hd,hd.2.1 _ hb,
      zero_mul,mul_zero,smul_zero,add_zero]

lemma aug_d (h:Sparse C) (hd:IsCobarDifferential C d) {n:ℕ}
    {x:Cobar C} (hx:x∈cobarDegree C n):aug C (d x)=0:=by
  by_cases e:1 < n
  · exact aug_pos (by omega) (d_degree hd hx)
  by_cases e':n=0
  · subst n; rw [hd.2.1 x hx,map_zero]
  obtain rfl:n=1:=by omega
  rw [d_one h hd hx,map_zero]

lemma linear_d_inc (hd:IsCobarDifferential C d) (i:ℕ) {j:ℕ}
    (hj:2 ≤ j) (a:L C j):
    linearPart C i (d (inc C j a))=delta d i (linearPart C (i+1) (inc C j a)):=by
  by_cases e:i+1=j
  · subst j; rw [linear_inc]; rfl
  rw [linear_off e,map_zero]
  exact linear_deg (by omega) (d_degree hd (inc_mem j a))

lemma linear_d (h:Sparse C) (hd:IsCobarDifferential C d) (i:ℕ)
    {n:ℕ} {x:Cobar C} (hx:x∈cobarDegree C n):
    linearPart C i (d x)=delta d i (linearPart C (i+1) x):=by
  by_cases e:n=0
  · subst n
    rw [hd.2.1 x hx,map_zero,aug_scalar h hx,map_zsmul,linear_one,izero,map_zero]
  have hf:=filt_full h (Nat.pos_of_ne_zero e) le_rfl hx
  clear hx
  induction hf using Submodule.span_induction with
  | zero=>simp
  | add a b _ _ ha hb=>rw [map_add,map_add,ha,hb,map_add,map_add]
  | smul r a _ ha=>rw [map_zsmul,map_zsmul,ha,map_zsmul,map_zsmul]
  | mem z hz =>
    rcases hz with ⟨j,l,a,b,hj,_,_,hb,rfl⟩
    rw [hd.2.2.2.2.2 _ _ _ _ (gen_mem j a) hb,map_add,map_zsmul,
      lin_prod,lin_prod,lin_prod,aug_d h hd (gen_mem j a),aug_d h hd hb,aug_gen,
      zero_smul,zero_smul,zero_smul,zero_smul,add_zero,add_zero,add_zero,izero,add_zero,
      map_zsmul,← inc_mk,linear_d_inc hd i hj]

lemma val_d (h:Sparse C) (hd:IsCobarDifferential C d)
    {φ:L C 4 →ₗ[ℤ] H} (hc:∀ a, φ (delta d 4 a)=0)
    {n:ℕ} {x:Cobar C} (hx:x∈cobarDegree C n):value φ (d x)=0:=by
  rw [value,LinearMap.comp_apply,linear_d h hd _ hx,hc]

lemma row_d_inc (hd:IsCobarDifferential C d) (φ:L C 4 →ₗ[ℤ] H) (i:ℕ)
    {j:ℕ} (hj:2 ≤ j) (a:L C j):
    row φ i (d (inc C j a))=capMap d φ i (linearPart C (i+4) (inc C j a)):=by
  by_cases e:i+4=j
  · subst j; rw [linear_inc]; rfl
  rw [linear_off e,map_zero]
  exact row_deg _ (by omega) (d_degree hd (inc_mem j a))
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type*} [AddCommGroup H] [Module ℤ H]
  {d:Cobar C →ₗ[ℤ] Cobar C} {φ:L C 4 →ₗ[ℤ] H}

lemma row_d (h:Sparse C) (hd:IsCobarDifferential C d)
    (hc:∀ a, φ (delta d 4 a)=0) (i:ℕ)
    {n:ℕ} {x:Cobar C} (hx:x∈cobarDegree C n):
    row φ i (d x)=capMap d φ i (linearPart C (i+4) x) +
      (delta d i).rTensor H (row φ (i+1) x):=by
  by_cases e:n=0
  · subst n
    rw [hd.2.1 x hx,map_zero,linear_deg (by omega) hx,row_deg _ (by omega) hx,
      map_zero,map_zero,add_zero]
  have hf:=filt_full h (Nat.pos_of_ne_zero e) le_rfl hx
  clear hx
  induction hf using Submodule.span_induction with
  | zero=>simp
  | add a b _ _ ha hb =>
    simp only [map_add,ha,hb]
    abel
  | smul r a _ ha=>rw [map_zsmul,map_zsmul,ha,map_zsmul,map_zsmul,map_zsmul,map_zsmul,smul_add]
  | mem z hz =>
    rcases hz with ⟨j,l,a,b,hj,_,_,hb,rfl⟩
    rw [hd.2.2.2.2.2 _ _ _ _ (gen_mem j a) hb,map_add,map_zsmul,
      row_prod _ _ (d_gen_filt h hd hj a),lin_prod,aug_gen,zero_smul,add_zero,
      ← inc_mk,row_gen,val_d h hd hc hb,tmul_zero,smul_zero,add_zero,
      row_d_inc hd _ i hj,linear_d_inc hd i hj,row_gen,LinearMap.rTensor_tmul,map_zsmul]

section
local instance (priority:=2000) valProdMod (M:Type*) [AddCommGroup M] [Module ℤ M]:
    Module ℤ (ℤ × M):=Prod.instModule

def testMap (φ:L C 4 →ₗ[ℤ] H):Cobar C →ₗ[ℤ] ℤ × H:=
  (aug C).toLinearMap.prod (value φ)

lemma test_eq_zero (φ:L C 4 →ₗ[ℤ] H) (x:Cobar C):
    testMap φ x=0↔aug C x=0∧value φ x=0:=by
  change (aug C x, value φ x)=((0:ℤ),(0:H))↔_
  rw [Prod.mk.injEq]

lemma test_ideal (φ:L C 4 →ₗ[ℤ] H) (y:Cobar C) (hy:testMap φ y=0) (a:Cobar C):
    testMap φ (a*y)=0:=by
  obtain ⟨h,e⟩:=(test_eq_zero _ _).mp hy
  rw [test_eq_zero,map_mul,val_prod,h,e,mul_zero,zero_smul,izero,zero_add]
  exact ⟨rfl,rfl⟩

lemma test_blind {x:Cobar C}
    (ha:∀ i, linearPart C i x=0) (hb:∀ i, row φ i x=0):Blind (testMap φ) x:=by
  intro i
  obtain ⟨h,k⟩:=linear_blind φ x ha hb i
  exact tensor_prod_zero _ _ _ h k

end
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type*} [AddCommGroup H] [Module ℤ H]
  {d:Cobar C →ₗ[ℤ] Cobar C} {φ:L C 4 →ₗ[ℤ] H}

/-- Chain-level hypotheses for detecting the homology of the cobar complex.
The two long conditions say that cap product induces an isomorphism in positive degrees. -/
structure Polynomial (d:Cobar C →ₗ[ℤ] Cobar C) (φ:L C 4 →ₗ[ℤ] H):Prop where
  sparse:Sparse C
  diff:IsCobarDifferential C d
  flat:∀ i, Module.Flat ℤ (L C i)
  cocycle:∀ a, φ (delta d 4 a)=0
  low:∀ i:ℕ, 0 < i → i < 3 → ∀ a, delta d i a=0 → ∃ b, delta d (i+1) b=a
  onto:∀ b, ∃ a, delta d 3 a=0∧φ a=b
  level:∀ a, delta d 3 a=0 → φ a=0 → ∃ b, delta d 4 b=a
  inj:∀ (i:ℕ), 0 < i → ∀ a:L C (i+4), delta d (i+3) a=0 →
    (∃ b, (delta d i).rTensor H b=capMap d φ i a) →
    ∃ c, delta d (i+4) c=a
  surj:∀ (i:ℕ), ∀ b:L C (i+1) ⊗[ℤ] H,
    (delta d i).rTensor H b=0 →
    ∃ a:L C (i+5), delta d (i+4) a=0 ∧
      ∃ c, capMap d φ (i+1) a + (delta d (i+1)).rTensor H c=b

lemma L_small (h:Sparse C) {n:ℕ} (hn:n < 2) (a:L C n):a=0:=by
  obtain ⟨x,rfl⟩:=(discardedChains C n).mkQ_surjective a
  rw [← linear_inc (C:=C) n ((discardedChains C n).mkQ x),inc_mk,h n hn,map_zero]

lemma Polynomial.d_three (P:Polynomial d φ) (a:L C 3):
    d (inc C 3 a)=inc C 2 (delta d 2 a):=by
  obtain ⟨x,rfl⟩:=(discardedChains C 3).mkQ_surjective a
  change _=inc C 2 (linearPart C 2 (d (inc _ _ _)))
  rw [inc_mk,edge_d P.sparse P.diff 2 (by decide),← inc_mk,map_neg,linear_inc,map_neg]

lemma Polynomial.d_two (P:Polynomial d φ) (a:L C 2):
    ∃ y∈cobarDegree C 2, d y=inc C 2 a:=by
  obtain ⟨b,hb⟩:=P.low 1 (by decide) (by decide) a (L_small P.sparse (by decide) _)
  exact ⟨_,inc_mem 3 b,by rw [P.d_three,hb]⟩

set_option maxHeartbeats 650000 in
lemma Polynomial.correct (P:Polynomial d φ) {x:Cobar C} (hx:x∈cobarDegree C 2):
    ∃ y∈cobarDegree C 3, d y=x - inc C 3 (linearPart C 3 x)∧value φ y=0:=by
  have h:=filt_full P.sparse (by decide) le_rfl hx
  clear hx
  induction h using Submodule.span_induction with
  | zero=>exact ⟨0,Submodule.zero_mem _,by simp,map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨y,hy,ey,vy⟩:=ha
    obtain ⟨z,hz,ez,vz⟩:=hb
    exact ⟨y+z,Submodule.add_mem _ hy hz,by rw [map_add,ey,ez,map_add,map_add,sub_add_sub_comm],
      by rw [map_add,vy,vz,zero_add]⟩
  | smul r a _ ha =>
    obtain ⟨y,hy,ey,vy⟩:=ha
    exact ⟨r•y,Submodule.smul_mem _ r hy,by rw [map_zsmul,ey,map_zsmul,map_zsmul,smul_sub],
      by rw [map_zsmul,vy,izero]⟩
  | mem z hz =>
    rcases hz with ⟨i,j,a,b,hi,_,he,hb,rfl⟩
    rw [← inc_mk]
    rcases show i=2 ∨ i=3 by omega with rfl|rfl
    · obtain rfl:j=1:=by omega
      obtain ⟨y,hy,ey⟩:=P.d_two ((discardedChains C 2).mkQ a)
      refine ⟨y*b,prod_mem (i:=2) (j:=1) hy hb,?_,?_⟩
      · rw [P.diff.2.2.2.2.2 _ _ _ _ hy hb,ey,d_one P.sparse P.diff hb,
          mul_zero,smul_zero,add_zero,linear_ne (by decide:3≠2),map_zero,sub_zero]
      rw [val_prod,aug_pos (by decide) hy,aug_pos (by decide) hb,zero_smul,zero_smul,zero_add]
    obtain rfl:j=0:=by omega
    refine ⟨0,Submodule.zero_mem _,?_,map_zero _⟩
    rw [map_zero,linear_mul,map_zsmul,aug_scalar P.sparse hb,mul_smul_comm,mul_one,
      map_zsmul,map_one,smul_eq_mul,mul_one,sub_self]

lemma Polynomial.realize (P:Polynomial d φ) (b:H):
    ∃ x∈cycles C d 3, value φ x=b:=by
  obtain ⟨a,ha,rfl⟩:=P.onto b
  have h:inc C 4 a∈cobarDegree C 3:=inc_mem 4 a
  obtain ⟨y,hy,ey,vy⟩:=P.correct (P.diff.2.2.1 2 _ h)
  change linearPart C 3 (d (inc C 4 a))=0 at ha
  rw [ha,map_zero,sub_zero] at ey
  exact ⟨_,⟨Submodule.sub_mem _ h hy,LinearMap.mem_ker.mpr (by rw [map_sub,ey,sub_self])⟩,
    by rw [map_sub,vy,sub_zero,val_inc]⟩

lemma Polynomial.lift_linear (P:Polynomial d φ) {n:ℕ} {x:Cobar C}
    (hx:x∈cobarDegree C n) (hc:d x=0) (hv:value φ x=0):
    ∃ a, delta d (n+1) a=linearPart C (n+1) x:=by
  by_cases e:n < 3
  · by_cases f:n=0
    · subst n
      refine ⟨0,?_⟩
      rw [map_zero,aug_scalar P.sparse hx,map_zsmul,linear_one,izero]
    apply P.low n (by omega) e
    rw [← linear_d P.sparse P.diff _ hx,hc,map_zero]
  by_cases f:n=3
  · subst n; exact P.level _ (by rw [← linear_d P.sparse P.diff _ hx,hc,map_zero]) hv
  obtain ⟨i,rfl⟩:∃ i, n=i+3:=⟨n-3,by omega⟩
  apply P.inj i (by omega)
  · rw [← linear_d P.sparse P.diff _ hx,hc,map_zero]
  · refine ⟨-row φ (i+1) x, ?_⟩
    have h:=row_d P.sparse P.diff P.cocycle i hx
    rw [hc,map_zero] at h
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h.symm).symm
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type*} [AddCommGroup H] [Module ℤ H]
  {d:Cobar C →ₗ[ℤ] Cobar C} {φ:L C 4 →ₗ[ℤ] H}

lemma Polynomial.lift_row (P:Polynomial d φ) (i:ℕ) (b:L C (i+1) ⊗[ℤ] H):
    ∃ y∈cobarDegree C (i+3), linearPart C (i+4) y=0∧row φ (i+1) y=b:=by
  induction b using TensorProduct.induction_on with
  | zero=>exact ⟨0,Submodule.zero_mem _,map_zero _,map_zero _⟩
  | add b c hb hc =>
    obtain ⟨y,hy,ly,ry⟩:=hb
    obtain ⟨z,hz,lz,rz⟩:=hc
    exact ⟨y+z,Submodule.add_mem _ hy hz,by rw [map_add,ly,lz,add_zero],by rw [map_add,ry,rz]⟩
  | tmul a h =>
    obtain ⟨u,_,rfl⟩:=P.onto h
    refine ⟨inc C (i+1) a * inc C 4 u,?_,?_,?_⟩
    · have m:=prod_mem (inc_mem (C:=C) (i+1) a) (inc_mem (C:=C) 4 u)
      rw [Nat.add_sub_cancel] at m
      exact m
    · rw [lin_prod,aug_inc,aug_inc,zero_smul,zero_smul,zero_add]
    · rw [row_mul,val_inc]

lemma Polynomial.kill_row (P:Polynomial d φ) {n:ℕ} {x:Cobar C}
    (hx:x∈cobarDegree C n) (hc:d x=0) (hl:linearPart C (n+1) x=0):
    ∃ y∈cobarDegree C (n+1), (∀ j, linearPart C j (x - d y)=0) ∧
      ∀ j, row φ j (x - d y)=0:=by
  suffices h:∃ y∈cobarDegree C (n+1), linearPart C (n+1) (d y)=0 ∧
      ∀ j, j+2=n → row φ j (d y)=row φ j x by
    obtain ⟨y,hy,ly,ry⟩:=h
    have hm:=Submodule.sub_mem _ hx (P.diff.2.2.1 n y hy)
    refine ⟨y,hy,?_,?_⟩
    · intro j
      by_cases e:j=n+1
      · subst j; rw [map_sub,hl,ly,sub_zero]
      exact linear_deg e hm
    · intro j
      by_cases e:j+2=n
      · rw [map_sub,ry j e,sub_self]
      exact row_deg φ e hm
  by_cases e:n < 3
  · refine ⟨0,Submodule.zero_mem _,by rw [map_zero,map_zero],?_⟩
    intro j hj
    rw [map_zero,map_zero]
    symm
    generalize row φ j x=z
    induction z using TensorProduct.induction_on with
    | zero=>rfl
    | add a b ha hb=>rw [ha,hb,add_zero]
    | tmul a b=>rw [L_small P.sparse (by omega) a,zero_tmul]
  obtain ⟨i,rfl⟩:∃ i, n=i+3:=⟨n-3,by omega⟩
  have h:=row_d P.sparse P.diff P.cocycle i hx
  rw [hc,map_zero,hl,map_zero,zero_add] at h
  obtain ⟨a,ha,b,hb⟩:=P.surj i _ h.symm
  obtain ⟨z,hz,lz,rz⟩:=P.lift_row (i+1) b
  let y:=inc C (i+5) a + z
  have hy:y∈cobarDegree C (i+4):=by
    have m:=inc_mem (C:=C) (i+5) a
    rw [show i+5-1=i+4 by omega] at m
    exact Submodule.add_mem _ m hz
  refine ⟨y,hy,?_,?_⟩
  · rw [linear_d P.sparse P.diff _ hy]
    unfold y
    rw [map_add,linear_inc,lz,add_zero,ha]
  · intro j hj
    have hj':j=i+1:=by omega
    subst j
    rw [row_d P.sparse P.diff P.cocycle _ hy]
    unfold y
    rw [map_add,linear_inc,lz,add_zero,map_add,row_inc,zero_add,rz,hb]
end Bar
namespace Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type*} [AddCommGroup H] [Module ℤ H]
  {d:Cobar C →ₗ[ℤ] Cobar C} {φ:L C 4 →ₗ[ℤ] H}

section
local instance (priority:=2000) valProdMod' (M:Type*) [AddCommGroup M] [Module ℤ M]:
    Module ℤ (ℤ × M):=Prod.instModule

lemma Polynomial.test (P:Polynomial d φ):Test d (testMap φ) where
  sparse:=P.sparse
  diff:=P.diff
  flat:=P.flat
  ideal:=test_ideal φ
  supported n hn h x hx:=(test_eq_zero φ x).mpr ⟨aug_pos hn hx,val_deg φ h hx⟩
  supply y hy:=by
    obtain ⟨z,hz,ez⟩:=P.realize (value φ y)
    refine ⟨z,hz.1,hz.2,?_⟩
    change (aug C z,value φ z)=(aug C y,value φ y)
    rw [aug_pos (by decide) hz.1,aug_pos (by decide) hy,ez]
  adjust n x hx hc ht:=by
    obtain ⟨a,ha⟩:=P.lift_linear hx hc ((test_eq_zero φ x).mp ht).2
    let z:=inc C (n+2) a
    have hz:z∈cobarDegree C (n+1):=by
      have h:=inc_mem (C:=C) (n+2) a
      rw [show n+2-1=n+1 by omega] at h
      exact h
    have hm:=Submodule.sub_mem _ hx (P.diff.2.2.1 n z hz)
    have hd:d (x-d z)=0:=by rw [map_sub,hc,P.diff.2.2.2.1,sub_zero]
    have hl:linearPart C (n+1) (x-d z)=0:=by
      rw [map_sub,linear_d P.sparse P.diff _ hz]
      unfold z
      rw [linear_inc,ha,sub_self]
    obtain ⟨y,hy,h₁,h₂⟩:=P.kill_row hm hd hl
    refine ⟨z+y,Submodule.add_mem _ hz hy,?_⟩
    rw [map_add,← sub_sub]
    exact test_blind h₁ h₂

lemma Polynomial.boundary (P:Polynomial d φ) {n:ℕ} {x:Cobar C}
    (hx:x∈cobarDegree C n) (hc:d x=0) (ha:aug C x=0) (hv:value φ x=0):
    x∈boundaries C d n:=by
  refine P.test.detects ?_ n x hx hc ((test_eq_zero φ x).mpr ⟨ha,hv⟩)
  intro y hy _ ht
  rw [aug_scalar P.sparse hy,((test_eq_zero φ y).mp ht).1,zero_smul]
  exact Submodule.zero_mem _

end

lemma Polynomial.criterion (P:Polynomial d φ) {n:ℕ} {x:Cobar C}
    (hx:x∈cobarDegree C n) (hc:d x=0):
    x∈boundaries C d n↔aug C x=0∧value φ x=0:=by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨aug_d P.sparse P.diff hy,val_d P.sparse P.diff P.cocycle hy⟩
  exact fun h=>P.boundary hx hc h.1 h.2
end Bar
namespace Twist

def redR (n:ℕ):Red (V.{u} n):=Free.rational _

def simpR:SimplicialCoalgebra.{u} where
  obj n:=(redR n.unop.len).obj
  map f:=Red.arrow _ _ ((pullV f.unop.toOrderHom).restrictScalars ℤ) (pull_delta _)
  map_id n:=by
    apply CoalgCat.hom_ext
    apply CoalgHom.ext
    intro x
    exact Prod.ext (by rfl) (pullV_id (n:=n.unop.len) x.2)
  map_comp {a b c} f g:=by
    apply CoalgCat.hom_ext
    apply CoalgHom.ext
    intro x
    exact Prod.ext (by rfl) (pullV_comp f.unop.toOrderHom g.unop.toOrderHom x.2).symm

lemma V_triv {n:ℕ} (hn:n < 4) (x:V.{u} n):x=0:=by
  apply Finsupp.ext
  intro i
  exact (i.down.property (K_triv hn _)).elim

def RR:ConnectedCoalgebra.{u} where
  obj:=simpR
  cocomm n:=(redR n).obj_cocomm
  connected:=by
    change Function.Bijective (Prod.fst:ℤ × V.{u} 0 → ℤ)
    constructor
    · intro x y h
      exact Prod.ext h ((V_triv (by decide) x.2).trans (V_triv (by decide) y.2).symm)
    · exact fun z=>⟨(z,0),rfl⟩

def π:DD.{u}.obj ⟶ RR.{u}.obj where
  app n:=Red.arrow _ _ (proj (Idx.{u} n.unop.len) n.unop.len).f
    ((proj (Idx.{u} n.unop.len) n.unop.len).proj (Free.rational _))
  naturality _ _ _:=by
    apply CoalgCat.hom_ext
    apply CoalgHom.ext
    intro x
    rfl
end Twist
namespace Twist
open Bar

def secR (n:ℕ):Chains RR.{u} n →ₗ[ℤ] Chains DD.{u} n:=
  AddMonoidHom.toIntLinearMap {
    toFun x:=(x.1,x.2,0)
    map_zero':=rfl
    map_add':=by
      intro x y
      exact Prod.ext rfl (Prod.ext rfl (zero_add _).symm) }

lemma σ_zero {n:ℕ} (i:Fin (n+1)):
    (SimplexCategory.σ i).toOrderHom 0=0:=by
  change i.predAbove 0=0
  simp

lemma sec_deg {n:ℕ} (i:Fin (n+1)) (a:Chains RR.{u} n):
    secR (n+1) (degeneracy RR.{u} i a)=degeneracy DD.{u} i (secR n a):=by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext t
  change 0=pullP (SimplexCategory.σ i).toOrderHom (a.2,0) t
  rw [pullP,σ_zero,B_zero₀]
  simp [val3]

lemma sec_kill (n:ℕ):
    discardedChains RR.{u} n ≤ LinearMap.ker (generator DD.{u} n∘ₗsecR n):=by
  cases n with
  | zero =>
    intro x _
    exact gen0 _
  | succ n =>
    rw [discardedChains]
    refine iSup_le fun i=>?_
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, sec_deg, gen_deg]

def secA:Cobar RR.{u} →ₐ[ℤ] Cobar DD.{u}:=
  (extend (fun n=>generator DD.{u} n∘ₗsecR n) sec_kill).toRingHom.toIntAlgHom

lemma sec_gen (n:ℕ) (x:Chains RR.{u} n):
    secA (generator RR.{u} n x)=generator DD.{u} n (secR n x):=
  extend_gen _ sec_kill n x

lemma sec_mem {n:ℕ} {x:Cobar RR.{u}} (hx:x∈cobarDegree RR.{u} n):
    secA x∈cobarDegree DD.{u} n:=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb=>rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r x _ h=>rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x h =>
    rcases h with ⟨w,rfl,rfl⟩
    induction w with
    | nil=>simpa [wordValue, wordDegree] using unit_mem DD.{u}
    | cons a t ht =>
      rcases a with ⟨n,x⟩
      rw [w_cons, deg_cons, map_mul, sec_gen]
      exact prod_mem (gen_mem _ _) ht

abbrev project:Cobar DD.{u} →ₐ[ℤ] Cobar RR.{u}:=liftMap π

lemma proj_sec (x:Cobar RR.{u}):project (secA x)=x:=by
  induction x using Bar.induction with
  | unit=>rw [map_one,map_one]
  | zero=>rw [map_zero,map_zero]
  | gen n a=>rw [sec_gen,project,liftMap_gen]; rfl
  | add x y hx hy=>rw [map_add,map_add,hx,hy]
  | smul s x hx=>rw [map_zsmul,map_zsmul,hx]
  | mul x y hx hy=>rw [map_mul,map_mul,hx,hy]
end Twist
namespace Twist
open Bar
variable {n:ℕ}

def collapse (i:Fin (n+1)):Vert (n+1) →o Vert (n+1):=
  (SimplexCategory.δ i.succ).toOrderHom.comp (SimplexCategory.σ i).toOrderHom

lemma collapse_at (i:Fin (n+1)) (j:Vert (n+1)):
    collapse i j=if j=i.succ then i.castSucc else j:=by
  change i.succ.succAbove (i.predAbove j)=_
  split
  · rename_i e
    subst j
    rw [Fin.predAbove_succ_self,Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.lt_succ_self _)]
  · rename_i h
    rcases lt_or_gt_of_ne h with h|h
    · rw [Fin.predAbove_of_lt_succ _ _ h,Fin.succAbove_of_castSucc_lt _ _ (by simpa using h)]
      simp
    · rw [Fin.predAbove_of_succ_le _ _ h.le,Fin.succAbove_of_lt_succ _ _ (by simpa using h)]
      simp

def pureP (n:ℕ) (t:Tri n → A):Chains DD.{u} n:=(0,0,t)

def adjustP (i:Fin (n+1)) (t:Tri (n+1) → A):Tri (n+1) → A:=
  fun s=>val3 t (collapse i s.val.1) (collapse i s.val.2.1) (collapse i s.val.2.2)

lemma adjustP_eval (i:Fin (n+1)) (t:Tri (n+1) → A) (s:Tri (n+1)):
    adjustP i t s=val3 t (collapse i s.val.1) (collapse i s.val.2.1) (collapse i s.val.2.2):=by
  rfl

lemma gen_adjust (i:Fin (n+1)) (t:Tri (n+1) → A):
    generator DD.{u} (n+1) (pureP _ (adjustP i t))=0:=by
  have h:pureP _ (adjustP i t)=degeneracy DD.{u} i (face DD.{u} i.succ (pureP _ t)):=by
    refine Prod.ext rfl ?_
    change (0, adjustP i t) =
        pullD (SimplexCategory.σ i).toOrderHom (pullD (SimplexCategory.δ i.succ).toOrderHom (0,t))
    rw [pullD_comp]
    apply Prod.ext
    · exact (map_zero (pullV (collapse i))).symm
    funext s
    change adjustP i t s=B (0,t) (collapse i 0) _ _ _
    rw [show collapse i 0=0 by rw [collapse_at,if_neg (Ne.symm (Fin.succ_ne_zero _))],B_zero₀]
    rfl
  rw [h,gen_deg]
end Twist
namespace Twist
open Bar
variable {n:ℕ}

def Terminal (r:ℕ) (t:Tri (n+1) → A):Prop:=
  ∀ s, t s≠0 → ∀ j:Vert (n+1), r < j.val →
    j=s.val.1 ∨ j=s.val.2.1 ∨ j=s.val.2.2

lemma adjustP_support (i:Fin (n+1)) {t:Tri (n+1) → A}
    (ht:Terminal (i.val+1) t):Terminal i.val (t - adjustP i t):=by
  intro s hs j hj
  by_cases h:j=i.succ
  · subst j
    by_contra! e
    apply hs
    rw [Pi.sub_apply, adjustP_eval, collapse_at, collapse_at, collapse_at,
      if_neg (Ne.symm e.1),if_neg (Ne.symm e.2.1),if_neg (Ne.symm e.2.2),
      val3,dif_pos s.property,sub_self]
  have hj':i.val+1 < j.val:=by
    have ne:j.val≠i.val+1:=fun e=>h (Fin.ext e)
    omega
  by_cases e:t s=0
  · have he:adjustP i t s≠0:=by
      intro he
      exact hs (by rw [Pi.sub_apply,e,he,sub_zero])
    rw [adjustP_eval,val3] at he
    split at he
    · have hm:=ht _ he j hj'
      dsimp only at hm
      have r (a:Vert (n+1)) (heq:j=collapse i a):j=a:=by
        rw [collapse_at] at heq
        split at heq
        · have hh:j.val=i.val:=congrArg Fin.val heq
          omega
        exact heq
      exact hm.imp (r _) (fun m=>m.imp (r _) (r _))
    exact False.elim (he rfl)
  exact ht s e j hj'

lemma terminal_zero (hn:4 ≤ n+1) {t:Tri (n+1) → A}
    (ht:Terminal 0 t):t=0:=by
  funext s
  by_contra h
  have e (k:ℕ) (hk:0 < k) (hkn:k ≤ 4):
      k=s.val.1.val ∨ k=s.val.2.1.val ∨ k=s.val.2.2.val:=by
    have he:=ht s h ⟨k,by omega⟩ hk
    exact he.imp (congrArg Fin.val) (fun q=>q.imp (congrArg Fin.val) (congrArg Fin.val))
  have h₁:=e 1 (by decide) (by decide)
  have h₂:=e 2 (by decide) (by decide)
  have h₃:=e 3 (by decide) (by decide)
  have h₄:=e 4 (by decide) (by decide)
  omega

lemma gen_pure_big (hn:4 ≤ n+1) (t:Tri (n+1) → A):
    generator DD.{u} (n+1) (pureP _ t)=0:=by
  suffices h:∀ r, r ≤ n+1 → ∀ t:Tri (n+1) → A, Terminal r t →
      generator DD.{u} (n+1) (pureP _ t)=0 from
    h (n+1) le_rfl t (by intro s _ j hj; have:=j.isLt; omega)
  intro r
  induction r with
  | zero =>
    intro _ t ht
    rw [terminal_zero hn ht]
    exact map_zero _
  | succ r ih =>
    intro hr t ht
    let i:Fin (n+1):=⟨r,hr⟩
    have h:=ih (by omega) _ (adjustP_support i ht)
    have eq:pureP _ (t - adjustP i t)=pureP _ t - pureP _ (adjustP i t):=by
      exact Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm rfl)
    rw [eq,map_sub,gen_adjust,sub_zero] at h
    exact h
end Twist
namespace Twist
open Bar

def baseD (n:ℕ) (a:ℤ):Chains DD.{u} n:=(a,0)
def baseR (n:ℕ) (a:ℤ):Chains RR.{u} n:=(a,0)
def inclD (n:ℕ) (v:D.{u} n):Chains DD.{u} n:=(0,v)

lemma gen_D_base (n:ℕ) (a:ℤ):
    generator DD.{u} n (baseD n a)=0:=by
  cases n with
  | zero=>exact gen0 _
  | succ n =>
    have h:baseD (n+1) a =
        degeneracy DD.{u} (0:Fin (n+1)) (baseD n a):=
      Prod.ext rfl (map_zero (pullD (SimplexCategory.σ (0:Fin (n+1))).toOrderHom)).symm
    rw [h,gen_deg]

lemma gen_R_base (n:ℕ) (a:ℤ):
    generator RR.{u} n (baseR n a)=0:=by
  have h:=congrArg project (gen_D_base n a)
  rw [project,liftMap_gen,map_zero] at h
  exact h

lemma RR_sparse:Sparse RR.{u}:=by
  intro n hn x
  have h:x=baseR n x.1:=Prod.ext rfl (V_triv (n:=n) (by omega) x.2)
  rw [h,gen_R_base]

lemma DD_sparse {n:ℕ} (hn:n < 3) (x:Chains DD.{u} n):
    generator DD.{u} n x=0:=by
  have h:x=baseD n x.1:=Prod.ext rfl (D_triv hn x.2)
  rw [h,gen_D_base]

lemma gen_D_div (n:ℕ) (x:Chains DD.{u} n) (m:ℤ) (hm:m≠0):
    ∃ y:Cobar DD.{u}, m•y=generator DD.{u} n x:=by
  obtain ⟨b,hb⟩:=(proj (Idx.{u} n) n).divisible m hm x.2
  have h:x=baseD n x.1 + m•inclD n b:=by
    exact Prod.ext (by change x.1=x.1 + m•(0:ℤ); simp) (by change x.2=0 + m•b; rw [zero_add,hb])
  refine ⟨generator DD.{u} n (inclD n b), ?_⟩
  conv_rhs=>rw [h,map_add,gen_D_base,zero_add,map_zsmul]

lemma word_div (j:ℕ) (a:Chains DD.{u} j) (w:Words DD.{u}) (m:ℤ) (hm:m≠0):
    ∃ y:Cobar DD.{u}, m•y=wordValue (C:=DD.{u}) (⟨j,a⟩ :: w):=by
  obtain ⟨z,hz⟩:=gen_D_div j a m hm
  exact ⟨z * wordValue w,by rw [w_cons,← smul_mul_assoc,hz]⟩

lemma gen_pure_tor (n:ℕ) (t:Tri n → A):
    ∃ m:ℤ, m≠0∧m•generator DD.{u} n (pureP _ t)=0:=by
  obtain ⟨m,hm,he⟩:=tor_finite t
  have h:m•pureP n t=0:=
    Prod.ext (show m•(0:ℤ)=0 from smul_zero _) (Prod.ext (show m•(0:V.{u} n)=0 from izero _) he)
  exact ⟨m,hm,by rw [← map_zsmul,h,map_zero]⟩

lemma gen_split (j:ℕ) (a:Chains DD.{u} j):
    generator DD.{u} j a=secA (project (generator DD.{u} j a)) + generator DD.{u} j (pureP _ a.2.2):=by
  rw [project,liftMap_gen,sec_gen,← map_add]
  exact congrArg (generator DD.{u} j) (Prod.ext (add_zero _).symm
    (Prod.ext (add_zero _).symm (zero_add _).symm))
end Twist
namespace Twist
open Bar

def retract:Cobar DD.{u} →ₐ[ℤ] Cobar DD.{u}:=secA.comp project

lemma ret_letter (j:ℕ) (a:Chains DD.{u} j):
    ∃ m:ℤ, m≠0∧m•(generator DD.{u} j a - retract (generator DD.{u} j a))=0:=by
  have e:generator DD.{u} j a - retract (generator DD.{u} j a) =
      generator DD.{u} j (pureP _ a.2.2):=sub_eq_iff_eq_add'.mpr (gen_split j a)
  rw [e]
  exact gen_pure_tor _ _

lemma ret_left (j:ℕ) (a:Chains DD.{u} j) (y:Cobar DD.{u})
    (h:∀ m:ℤ, m≠0 → ∃ z:Cobar DD.{u}, m•z=y):
    retract (generator DD.{u} j a) * y=generator DD.{u} j a * y:=by
  obtain ⟨m,hm,he⟩:=ret_letter j a
  obtain ⟨z,rfl⟩:=h m hm
  symm
  apply sub_eq_zero.mp
  rw [← sub_mul,mul_smul_comm,← smul_mul_assoc,he,zero_mul]

lemma ret_right (j:ℕ) (a:Chains DD.{u} j) (y:Cobar DD.{u})
    (h:∀ m:ℤ, m≠0 → ∃ z:Cobar DD.{u}, m•z=y):
    y * retract (generator DD.{u} j a)=y * generator DD.{u} j a:=by
  obtain ⟨m,hm,he⟩:=ret_letter j a
  obtain ⟨z,rfl⟩:=h m hm
  symm
  apply sub_eq_zero.mp
  rw [← mul_sub,smul_mul_assoc,← mul_smul_comm,he,mul_zero]

lemma ret_long (j k:ℕ) (a:Chains DD.{u} j) (b:Chains DD.{u} k) (w:Words DD.{u}):
    retract (generator DD.{u} j a * (generator DD.{u} k b * wordValue w)) =
      generator DD.{u} j a * (generator DD.{u} k b * wordValue w):=by
  induction w generalizing j k with
  | nil =>
    change retract (_ * (_ * 1))=_ * (_ * 1)
    rw [mul_one,map_mul]
    have h:∀ m:ℤ, m≠0 → ∃ z, m•z=retract (generator DD.{u} k b):=by
      intro m hm
      obtain ⟨z,hz⟩:=gen_D_div k b m hm
      exact ⟨retract z,by rw [← map_zsmul,hz]⟩
    rw [ret_left j a _ h,ret_right k b _ (gen_D_div j a)]
  | cons t w ih =>
    rcases t with ⟨l,c⟩
    rw [map_mul,w_cons,ih k l b c]
    exact ret_left _ _ _ (word_div k b (⟨l,c⟩ :: w))

lemma ret_deg {n:ℕ} (hn:n≠2) {x:Cobar DD.{u}} (hx:x∈cobarDegree DD.{u} n):
    retract x=x:=by
  induction hx using Submodule.span_induction with
  | zero=>rw [map_zero]
  | add a b _ _ ha hb=>rw [map_add,ha,hb]
  | smul r a _ ha=>rw [map_zsmul,ha]
  | mem z hz =>
    rcases hz with ⟨w,rfl,rfl⟩
    cases w with
    | nil=>exact map_one _
    | cons a w =>
      rcases a with ⟨j,a⟩
      rw [w_cons]
      cases w with
      | cons b w =>
        rcases b with ⟨k,b⟩
        rw [w_cons]
        exact ret_long _ _ _ _ _
      | nil =>
        change retract (_ * 1)=_ * 1
        rw [mul_one]
        change j-1+0≠2 at hn
        by_cases h:j < 3
        · rw [DD_sparse h a,map_zero]
        cases j with
        | zero=>omega
        | succ j =>
          have e:=gen_split (j+1) a
          rw [gen_pure_big (by omega),add_zero] at e
          exact e.symm

lemma proj_inj {n:ℕ} (hn:n≠2) {x:Cobar DD.{u}} (hx:x∈cobarDegree DD.{u} n)
    (hp:project x=0):x=0:=by
  rw [← ret_deg hn hx,retract,AlgHom.comp_apply,hp,map_zero]
end Twist
namespace Bar
variable {C:ConnectedCoalgebra.{u}}

def Thin (C:ConnectedCoalgebra.{u}):Prop:=∀ i, i < 3 → ∀ a, generator C i a=0

lemma thin_word (h:Thin C) (w:Words C) (hw:wordDegree w < 2):
    w=[] ∨ wordValue w=0:=by
  cases w with
  | nil=>exact Or.inl rfl
  | cons a w =>
    rcases a with ⟨i,a⟩
    rw [deg_cons] at hw
    right
    rw [w_cons,h i (by omega),zero_mul]

lemma as_gen (h:Thin C) {n:ℕ} (hn:0 < n) (hn':n < 4)
    {x:Cobar C} (hx:x∈cobarDegree C n):
    ∃ a:Chains C (n+1), generator C (n+1) a=x:=by
  induction hx using Submodule.span_induction with
  | zero=>exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩:=hx
    obtain ⟨b,rfl⟩:=hy
    exact ⟨a+b,map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a,rfl⟩:=hx
    exact ⟨r•a,map_zsmul _ _ _⟩
  | mem z hz =>
    rcases hz with ⟨w,hw,rfl⟩
    cases w with
    | nil=>change 0=n at hw; omega
    | cons a w =>
      rcases a with ⟨i,a⟩
      rw [w_cons]
      rw [deg_cons] at hw
      by_cases hi:i < 3
      · rw [h i hi,zero_mul]; exact ⟨0,map_zero _⟩
      rcases thin_word h w (by omega) with rfl|he
      · change i-1+0=n at hw
        have e:i=n+1:=by omega
        subst i
        exact ⟨a,(mul_one _).symm⟩
      rw [he,mul_zero]
      exact ⟨0,map_zero _⟩

lemma short_split (h:Thin C) (n p:ℕ) (hp:p ≤ n) (hn:n < 6)
    (a:Chains C n):splitTerm C n p hp a=0:=by
  change cut C n p hp (Coalgebra.comul (R:=ℤ) a)=0
  generalize Coalgebra.comul (R:=ℤ) a=t
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | add a b ha hb=>rw [map_add,ha,hb,add_zero]
  | tmul a b =>
    rw [cut_pair]
    by_cases e:p < 3
    · rw [h p e,zero_mul]
    rw [h (n-p) (by omega),mul_zero]

lemma short_d {d:Cobar C →ₗ[ℤ] Cobar C} (h:Thin C) (hd:IsCobarDifferential C d)
    (n:ℕ) (hn:n+1 < 6) (a:Chains C (n+1)):
    d (generator C (n+1) a) =
      -generator C n (∑ i:Fin (n+2), (-1:ℤ)^i.val•face C i a):=by
  rw [hd.2.2.2.2.1,generatorDifferential]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _=>?_)
  rw [short_split h _ _ _ hn,smul_zero]
end Bar
namespace Twist
open Bar

def top3:Tri 3:=⟨(1,2,3),by decide⟩

lemma top3_unique (t:Tri 3):t=top3:=by
  obtain ⟨⟨i,j,k⟩,h⟩:=t
  have h₁:0 < i.val:=h.1
  have h₂:i.val < j.val:=h.2.1
  have h₃:j.val < k.val:=h.2.2
  have h₄:k.val < 4:=k.isLt
  have hi:i=1:=Fin.ext (show i.val=1 by omega)
  have hj:j=2:=Fin.ext (show j.val=2 by omega)
  have hk:k=3:=Fin.ext (show k.val=3 by omega)
  subst i j k
  rfl

def readP:Chains DD.{u} 3 →ₗ[ℤ] A:=
  AddMonoidHom.toIntLinearMap {
    toFun x:=x.2.2 top3
    map_zero':=rfl
    map_add' _ _:=rfl }

lemma readP_kill:discardedChains DD.{u} 3 ≤ LinearMap.ker readP:=by
  change discardedChains DD.{u} (2+1) ≤ _
  rw [discardedChains]
  refine iSup_le fun i=>?_
  rintro _ ⟨x,rfl⟩
  have h:x=(x.1,0):=Prod.ext rfl (D_triv (by decide) x.2)
  rw [LinearMap.mem_ker,h]
  change (pullD.{u} (SimplexCategory.σ i).toOrderHom 0).2 top3=0
  rw [map_zero]
  rfl

def residue:Cobar DD.{u} →ₗ[ℤ] A:=
  ((discardedChains DD.{u} 3).liftQ readP readP_kill).toAddMonoidHom.toIntLinearMap ∘ₗ
    linearPart DD.{u} 3

lemma residue_gen (x:Chains DD.{u} 3):residue (generator DD.{u} 3 x)=readP x:=by
  rw [residue,LinearMap.comp_apply,← inc_mk,linear_inc]
  rfl

lemma DD_thin:Thin DD.{u}:=fun _ hn=>DD_sparse hn

lemma res_inj {x:Cobar DD.{u}} (hx:x∈cobarDegree DD.{u} 2) (he:residue x=0):
    x=0:=by
  obtain ⟨a,rfl⟩:=as_gen DD_thin (by decide) (by decide) hx
  change residue (generator DD.{u} 3 a)=0 at he
  rw [residue_gen] at he
  have ht:a.2.2=0:=by
    funext t
    rw [top3_unique t]
    exact he
  have h:a=baseD 3 a.1:=Prod.ext rfl (Prod.ext (V_triv (by decide) a.2.1) ht)
  rw [h,gen_D_base]

def readR:Chains RR.{u} 4 →ₗ[ℤ] ℚ:=
  AddMonoidHom.toIntLinearMap {
    toFun x:=(eval 4 x.2).val 0 1 2 3 4
    map_zero':=by change (eval 4 0).val _ _ _ _ _=_; rw [map_zero]; rfl
    map_add':=by
      intro x y
      change (eval 4 (x.2 + y.2)).val _ _ _ _ _=_
      rw [map_add]
      rfl }

lemma readR_kill:discardedChains RR.{u} 4 ≤ LinearMap.ker readR:=by
  change discardedChains RR.{u} (3+1) ≤ _
  rw [discardedChains]
  refine iSup_le fun i=>?_
  rintro _ ⟨x,rfl⟩
  have h:x=(x.1,0):=Prod.ext rfl (V_triv (by decide) x.2)
  rw [LinearMap.mem_ker,h]
  change (eval.{u} 4 (pullV.{u} (SimplexCategory.σ i).toOrderHom 0)).val 0 1 2 3 4=0
  rw [map_zero,map_zero]
  rfl

def φR:L RR.{u} 4 →ₗ[ℤ] ℚ:=
  ((discardedChains RR.{u} 4).liftQ readR readR_kill).toAddMonoidHom.toIntLinearMap

lemma φR_gen (x:Chains RR.{u} 4):value φR (generator RR.{u} 4 x)=readR x:=by
  rw [← inc_mk,val_inc]
  rfl
end Twist
namespace Twist
open Bar

lemma readP_face (x:Chains DD.{u} 4) (i:Fin 5):
    readP (face DD.{u} i x) =
      B x.2 (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3):=rfl

lemma readP_sum (x:Chains DD.{u} 4):
    readP (∑ i:Fin 5, (-1:ℤ)^i.val•face DD.{u} i x)=modZ (readR (chain π 4 x)):=by
  rw [map_sum]
  simp only [map_zsmul,readP_face,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    Fin.val_zero,Fin.val_succ]
  change (1:ℤ)•B x.2 1 2 3 4 + ((-1:ℤ)•B x.2 0 2 3 4 +
      ((1:ℤ)•B x.2 0 1 3 4 + ((-1:ℤ)•B x.2 0 1 2 4 +
      (1:ℤ)•B x.2 0 1 2 3)))=modZ ((eval 4 x.2.1).val 0 1 2 3 4)
  rw [B_coc x.2 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)]
  simp only [one_smul,neg_smul]
  abel

lemma connecting {d:Cobar DD.{u} →ₗ[ℤ] Cobar DD.{u}} (hd:IsCobarDifferential DD.{u} d)
    {x:Cobar DD.{u}} (hx:x∈cobarDegree DD.{u} 3):
    residue (d x)=-modZ (value φR (project x)):=by
  obtain ⟨a,rfl⟩:=as_gen DD_thin (by decide) (by decide) hx
  rw [short_d DD_thin hd 3 (by decide),map_neg,residue_gen,
    readP_sum,project,liftMap_gen,φR_gen]

lemma lattice_cycle {d:Cobar DD.{u} →ₗ[ℤ] Cobar DD.{u}} (hd:IsCobarDifferential DD.{u} d)
    {x:Cobar DD.{u}} (hx:x∈cobarDegree DD.{u} 3):
    d x=0↔∃ z:Lat, (z:ℚ)=value φR (project x):=by
  rw [← modZ_eq_zero]
  conv_rhs=>rw [← neg_eq_zero,← connecting hd hx]
  exact ⟨fun h=>by rw [h,map_zero],res_inj (hd.2.2.1 2 x hx)⟩

lemma all_two (P:Polynomial (Omega.diff RR.{u}) φR) {x:Cobar DD.{u}}
    (hx:x∈cobarDegree DD.{u} 2):x∈boundaries DD.{u} (Omega.diff DD.{u}) 2:=by
  obtain ⟨q,hq⟩:=lattice.mkQ_surjective (-residue x)
  change modZ q=-residue x at hq
  obtain ⟨z,hz,he⟩:=P.realize q
  have h:secA z∈cobarDegree DD.{u} 3:=sec_mem hz.1
  refine ⟨secA z,h,sub_eq_zero.mp (res_inj (Submodule.sub_mem _
    ((Omega.diff_spec DD.{u}).2.2.1 2 _ h) hx) ?_)⟩
  rw [map_sub,connecting (Omega.diff_spec DD.{u}) h,proj_sec,he,hq,neg_neg,sub_self]
end Twist
namespace Bar
open Omega
variable {C D:ConnectedCoalgebra.{u}}

lemma aug_lift (f:C.obj ⟶ D.obj) (x:Cobar C):
    aug D (liftMap f x)=aug C x:=by
  induction x using Bar.induction with
  | unit=>simp
  | zero=>simp
  | gen n a=>rw [liftMap_gen,aug_gen,aug_gen]
  | add _ _ ha hb=>rw [map_add,map_add,ha,hb,map_add]
  | smul _ _ ha=>rw [map_zsmul,map_zsmul,ha,map_zsmul]
  | mul _ _ ha hb=>rw [map_mul,map_mul,ha,hb,map_mul]

lemma map_cycle (f:C.obj ⟶ D.obj) {n:ℕ} {x:Cobar C}
    (hx:x∈cycles C (diff C) n):liftMap f x∈cycles D (diff D) n:=by
  refine ⟨liftMap_mem f hx.1,LinearMap.mem_ker.mpr ?_⟩
  rw [← map_diff,LinearMap.mem_ker.mp hx.2,map_zero]

lemma map_boundary (f:C.obj ⟶ D.obj) {n:ℕ} {x:Cobar C}
    (hx:x∈boundaries C (diff C) n):liftMap f x∈boundaries D (diff D) n:=by
  obtain ⟨y,hy,rfl⟩:=hx
  exact ⟨_,liftMap_mem f hy,(map_diff f y).symm⟩
end Bar
namespace Twist
open Bar Omega

lemma project_detect (P:Polynomial (diff RR.{u}) φR) {n:ℕ} {x:Cobar DD.{u}}
    (hx:x∈cobarDegree DD.{u} n) (hp:project x∈boundaries RR.{u} (diff RR.{u}) n):
    x∈boundaries DD.{u} (diff DD.{u}) n:=by
  by_cases hn:n=2
  · subst n; exact all_two P hx
  obtain ⟨z,hz,he⟩:=hp
  refine ⟨secA z,sec_mem hz,sub_eq_zero.mp (proj_inj hn (Submodule.sub_mem _
    ((diff_spec DD.{u}).2.2.1 n _ (sec_mem hz)) hx) ?_)⟩
  rw [map_sub,show project (diff DD.{u} (secA z))=diff RR.{u} (project (secA z)) from map_diff π _,
    proj_sec,he,sub_self]
variable {C:ConnectedCoalgebra.{u}} {φ:L C 4 →ₗ[ℤ] Lat} {f:C.obj ⟶ DD.{u}.obj}

def Compatible (f:C.obj ⟶ DD.{u}.obj) (φ:L C 4 →ₗ[ℤ] Lat):Prop:=
  ∀ a:Chains C 4, readR (chain π 4 (chain f 4 a))=(value φ (generator C 4 a):ℚ)

lemma Compatible.val (h:Compatible f φ) (hc:Sparse C) {n:ℕ} {x:Cobar C}
    (hx:x∈cobarDegree C n):
    value φR (project (liftMap f x))=(value φ x:ℚ):=by
  by_cases hn:n=3
  · subst n
    have hm:=filt_full hc (by decide) le_rfl hx
    clear hx
    induction hm using Submodule.span_induction with
    | zero=>simp
    | add a b _ _ ha hb=>rw [map_add,map_add,map_add,ha,hb,map_add,Subring.coe_add]
    | smul r a _ ha =>
      rw [map_zsmul,map_zsmul,map_zsmul,ha,map_zsmul]
      exact (map_zsmul (Patch.loc Patch.dyad).subtype r (value φ a)).symm
    | mem z hz =>
      rcases hz with ⟨i,j,a,b,hi,_,he,hb,rfl⟩
      rw [project,map_mul,map_mul,val_prod,val_prod,aug_lift,aug_lift,aug_lift,aug_lift,
        aug_gen,zero_smul,zero_smul]
      by_cases e:j=0
      · subst j; obtain rfl:i=4:=by omega
        rw [liftMap_gen,liftMap_gen,φR_gen,h a]
        rw [add_zero,add_zero]
        exact (map_zsmul (Patch.loc Patch.dyad).subtype (aug C b) _).symm
      rw [aug_pos (by omega) hb,zero_smul,zero_smul,zero_add,zero_add,Subring.coe_zero]
  rw [val_deg _ hn (liftMap_mem π (liftMap_mem f hx)),val_deg _ hn hx,Subring.coe_zero]

lemma Compatible.inject (h:Compatible f φ) (P:Polynomial (diff RR.{u}) φR)
    (Q:Polynomial (diff C) φ) (n:ℕ) (x:Cobar C) (hx:x∈cycles C (diff C) n)
    (hb:liftMap f x∈boundaries DD.{u} (diff DD.{u}) n):
    x∈boundaries C (diff C) n:=by
  have hm:=map_cycle π (map_cycle f hx)
  obtain ⟨ha,he⟩:=(P.criterion hm.1 (LinearMap.mem_ker.mp hm.2)).mp (map_boundary π hb)
  rw [aug_lift,aug_lift] at ha
  refine Q.boundary hx.1 (LinearMap.mem_ker.mp hx.2) ha ?_
  have e:=(h.val Q.sparse hx.1).symm.trans he
  exact Subtype.ext e
end Twist
namespace Twist
open Bar Omega
variable {C:ConnectedCoalgebra.{u}} {φ:L C 4 →ₗ[ℤ] Lat} {f:C.obj ⟶ DD.{u}.obj}

lemma match_coords (Q:Polynomial (diff C) φ)
    {n:ℕ} {y:Cobar DD.{u}} (hy:y∈cycles DD.{u} (diff DD.{u}) n):
    ∃ x∈cycles C (diff C) n, aug C x=aug DD.{u} y ∧
      (value φ x:ℚ)=value φR (project y):=by
  by_cases hn:n=3
  · subst n
    obtain ⟨z,hz⟩:=(lattice_cycle (diff_spec DD.{u}) hy.1).mp (LinearMap.mem_ker.mp hy.2)
    obtain ⟨x,hx,he⟩:=Q.realize z
    exact ⟨x,hx,by rw [aug_pos (by decide) hx.1,aug_pos (by decide) hy.1],by rw [he,hz]⟩
  suffices h:∃ x∈cycles C (diff C) n, aug C x=aug DD.{u} y by
    obtain ⟨x,hx,he⟩:=h
    exact ⟨x,hx,he,by rw [val_deg _ hn hx.1,val_deg _ hn (liftMap_mem π hy.1),Subring.coe_zero]⟩
  by_cases h:n=0
  · subst n
    have hm:=(cobarDegree C 0).smul_mem (aug DD.{u} y) (unit_mem C)
    exact ⟨_,⟨hm,Q.diff.2.1 _ hm⟩,by rw [map_zsmul,map_one,smul_eq_mul,mul_one]⟩
  exact ⟨0,Submodule.zero_mem _,by rw [map_zero,aug_pos (by omega) hy.1]⟩

lemma Compatible.surject (h:Compatible f φ) (P:Polynomial (diff RR.{u}) φR)
    (Q:Polynomial (diff C) φ) (n:ℕ) (y:Cobar DD.{u}) (hy:y∈cycles DD.{u} (diff DD.{u}) n):
    ∃ x∈cycles C (diff C) n, y - liftMap f x∈boundaries DD.{u} (diff DD.{u}) n:=by
  obtain ⟨x,hx,ha,hv⟩:=match_coords Q hy
  have hm:=Submodule.sub_mem _ hy (map_cycle f hx)
  have hr:=map_cycle π hm
  refine ⟨x,hx,project_detect P hm.1 (P.boundary hr.1 (LinearMap.mem_ker.mp hr.2) ?_ ?_)⟩
  · rw [aug_lift,map_sub,aug_lift,ha,sub_self]
  · change value φR (project (y-liftMap f x))=0
    rw [map_sub,map_sub,h.val Q.sparse hx.1,hv,sub_self]

lemma Compatible.quasi (h:Compatible f φ) (P:Polynomial (diff RR.{u}) φR)
    (Q:Polynomial (diff C) φ):IsOmegaQuasiIso f:=
  Omega.quasi f fun n=>⟨h.inject P Q n,h.surject P Q n⟩
end Twist
namespace Twist
open Bar Omega
variable {X Y:SSet.{u}} [Unique (X _⦋0⦌)] [Unique (Y _⦋0⦌)]

lemma compatible_on_basis (u:Class4 X) (φ:L (Integral.C X) 4 →ₗ[ℤ] Lat)
    (h:∀ x:X _⦋4⦌, (u.val (op ⦋4⦌) x).val 0 1 2 3 4 =
      (value φ (generator (Integral.C X) 4 (Finsupp.single x 1)):ℚ)):
    Compatible (arrow u) φ:=by
  let f:=readR∘ₗchain π 4∘ₗchain (arrow u) 4
  let g:Chains (Integral.C X) 4 →ₗ[ℤ] ℚ:=
    lattice.subtype.toAddMonoidHom.toIntLinearMap ∘ₗ
      value φ∘ₗgenerator (Integral.C X) 4
  have e:f=g:=by
    apply Integral.ext_one (I:=X _⦋4⦌)
    intro x
    change readR (chain π 4 ((part u (op ⦋4⦌)).toCoalgHom (Finsupp.single x 1))) =
      (value φ (generator (Integral.C X) 4 (Finsupp.single x 1)):ℚ)
    rw [part_single]
    change (eval 4 (atom (u.val (op ⦋4⦌) x) 1)).val 0 1 2 3 4=_
    rw [eval_atom,one_smul,h]
  exact fun x=>LinearMap.congr_fun e x

structure Input (X:SSet.{u}) [Unique (X _⦋0⦌)] where
  kan:X.KanComplex
  coc:Class4 X
  φ:L (Integral.C X) 4 →ₗ[ℤ] Lat
  poly:Polynomial (diff (Integral.C X)) φ
  compat:Compatible (arrow coc) φ

lemma zigzag (P:Polynomial (diff RR.{u}) φR) (A:Input X) (B:Input Y):
    ∃ C D:ConnectedCoalgebra.{u},
      IsIntegralChains X C∧IsIntegralChains Y D∧Relation.EqvGen omegaStep C D:=by
  have hx:omegaStep (Integral.C X) DD:=⟨_,A.compat.quasi P A.poly⟩
  have hy:omegaStep (Integral.C Y) DD:=⟨_,B.compat.quasi P B.poly⟩
  exact ⟨_,_,Integral.integral X,Integral.integral Y,
    .trans _ _ _ (.rel _ _ hx) (.symm _ _ (.rel _ _ hy))⟩
end Twist
namespace Raw
open Finset
open Omega (seg seg_val skip skip_val eps eps_succ eps_mul eps_sq simplex_ext seg_id seg_left seg_right front_skip back_skip sigma_val)

abbrev Co (C:SSet.{u}) (B:Type*) (n:ℕ):=C _⦋n⦌ → B
abbrev Fam (C:SSet.{u}) (B:Type*):=∀ n, Co C B n
variable {C D:SSet.{u}} {B:Type*} {n m l:ℕ}

section
variable [AddCommGroup B]

def pull (t:⦋m⦌ ⟶ ⦋n⦌):Co C B m →ₗ[ℤ] Co C B n where
  toFun x a:=x (C.map t.op a)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

lemma pull_pull (t:⦋m⦌ ⟶ ⦋n⦌) (s:⦋l⦌ ⟶ ⦋m⦌) (x:Co C B l):
    pull (C:=C) (B:=B) t (pull (C:=C) (B:=B) s x)=pull (C:=C) (B:=B) (s≫t) x:=by
  funext a
  change x (C.map s.op (C.map t.op a))=x (C.map (s≫t).op a)
  rw [op_comp,C.map_comp]
  rfl

lemma pull_id (x:Co C B m):pull (C:=C) (B:=B) (𝟙 _) x=x:=by
  funext a
  change x (C.map (𝟙 _).op a)=x a
  rw [op_id,C.map_id]
  rfl

lemma seg_seg (a b:ℕ) (h:b+l ≤ m) (x:Co C B l):
    pull (C:=C) (B:=B) (seg n a m) (pull (C:=C) (B:=B) (seg m b l) x)=pull (C:=C) (B:=B) (seg n (a+b) l) x:=by
  rw [pull_pull]
  suffices he:seg m b l≫seg n a m=seg n (a+b) l by rw [he]
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  change min (a + min (b+i.val) m) n=min (a+b+i.val) n
  have hi:i.val < l+1:=i.isLt
  rw [min_eq_left (show b+i.val ≤ m by omega),Nat.add_assoc]

def sign (f:Fam C B):Fam C B:=fun n=>eps n•f n
def bd (f:Fam C B):Fam C B
  | 0=>0
  | n+1=>∑ i∈range (n+2), eps i•pull (C:=C) (B:=B) (skip n i) (f n)

lemma bd_bd (f:Fam C B):bd (bd f)=0:=by
  funext n
  match n with
  | 0=>rfl
  | 1=>simp [bd]
  | n+2 =>
    let A (i j:ℕ):=eps i•eps j•pull (C:=C) (B:=B) (skip (n+1) i) (pull (C:=C) (B:=B) (skip n j) (f n))
    have opp {i j} (hi:i ≤ j) (hj:j < n+2):A i j=-A (j+1) i:=by
      have hi':i < n+2:=by omega
      have eq:skip n j≫skip (n+1) i=skip n i≫skip (n+1) (j+1):=by
        have h:=SimplexCategory.δ_comp_δ (i:=⟨i,hi'⟩) (j:=⟨j,hj⟩) hi
        simp only [skip,dif_pos hj,dif_pos hi',dif_pos (show i < n+1+2 by omega),
          dif_pos (show j+1 < n+1+2 by omega)]
        exact h.symm
      unfold A
      rw [pull_pull,pull_pull,eq,eps_succ,neg_smul,neg_neg,smul_comm]
    simp only [bd,map_sum,map_smul,Finset.smul_sum,Pi.zero_apply]
    change ∑ i∈range (n+1+2), ∑ j∈range (n+2), A i j=0
    rw [←sum_product' ]
    apply sum_involution (fun ij _=>if ij.1 ≤ ij.2 then (ij.2+1,ij.1) else (ij.2,ij.1-1))
    · rintro ⟨i,j⟩ h
      simp only [mem_product,mem_range] at h
      dsimp
      split
      · next he=>exact eq_neg_iff_add_eq_zero.mp (opp he h.2)
      · next he =>
        rw [opp (i:=j) (j:=i-1) (by omega) (by omega),show i-1+1=i by omega,add_neg_cancel]
    · rintro ⟨i,j⟩ _ _
      dsimp
      split <;> simp <;> omega
    · rintro ⟨i,j⟩ h
      dsimp
      by_cases he:i ≤ j
      · simp [he,show ¬j+1 ≤ i by omega]
      · simp [he,show j ≤ i-1 by omega,Nat.sub_add_cancel (show 1 ≤ i by omega)]
    · rintro ⟨i,j⟩ h
      simp only [mem_product,mem_range] at *
      split <;> dsimp <;> omega


end
section
variable [Ring B]

lemma pull_mul (t:⦋m⦌ ⟶ ⦋n⦌) (x y:Co C B m):
    pull (C:=C) (B:=B) t (x*y)=pull (C:=C) (B:=B) t x * pull (C:=C) (B:=B) t y:=rfl

def piece (f g:Fam C B) (n p:ℕ):=
  pull (C:=C) (B:=B) (seg n 0 p) (f p) * pull (C:=C) (B:=B) (seg n p (n-p)) (g (n-p))

def cup (f g:Fam C B):Fam C B:=fun n=>∑ p∈range (n+1), piece f g n p

lemma cup_assoc (f g h:Fam C B):cup (cup f g) h=cup f (cup g h):=by
  funext n
  simp only [cup,piece,map_sum,pull_mul,sum_mul,mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun i _=>⟨i.2,i.1-i.2⟩) (fun j _=>⟨j.1+j.2,j.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_sigma,mem_range] at *;omega
  · intro j hj; simp only [mem_sigma,mem_range] at *;omega
  · rintro ⟨p,q⟩ hp; simp only [mem_sigma,mem_range] at hp
    simp [Nat.add_sub_of_le (show q ≤ p by omega)]
  · rintro ⟨p,q⟩ hp; simp
  · rintro ⟨p,q⟩ hp
    simp only [mem_sigma,mem_range] at hp
    dsimp only
    rw [seg_seg _ _ (by omega),seg_seg _ _ (by omega),seg_seg _ _ (by omega),
      seg_seg _ _ (by omega),Nat.zero_add,Nat.zero_add,Nat.add_zero,
      Nat.add_sub_of_le (show q ≤ p by omega),show n-q-(p-q)=n-p by omega,mul_assoc]

lemma piece_bd (f g:Fam C B) (n p:ℕ) (hp:p ≤ n):
    (∑ i∈range (n+2), eps i•pull (C:=C) (B:=B) (skip n i) (piece f g n p)) =
      piece (bd f) g (n+1) (p+1) + piece (sign f) (bd g) (n+1) p:=by
  let A (i:ℕ):=eps i•pull (C:=C) (B:=B) (skip n i) (piece f g n p)
  let L (i:ℕ):=eps i•(pull (C:=C) (B:=B) (seg (n+1) 0 (p+1)) (pull (C:=C) (B:=B) (skip p i) (f p)) *
    pull (C:=C) (B:=B) (seg (n+1) (p+1) (n-p)) (g (n-p)))
  let R (i:ℕ):=eps (p+i)•(pull (C:=C) (B:=B) (seg (n+1) 0 p) (f p) *
    pull (C:=C) (B:=B) (seg (n+1) p (n-p+1)) (pull (C:=C) (B:=B) (skip (n-p) i) (g (n-p))))
  have l:piece (bd f) g (n+1) (p+1)=∑ i∈range (p+2), L i:=by
    rw [piece, Nat.add_sub_add_right]
    simp only [bd,map_sum,map_smul,sum_mul,smul_mul_assoc,L]
  have r:piece (sign f) (bd g) (n+1) p=∑ i∈range (n-p+2), R i:=by
    rw [piece,show n+1-p=n-p+1 by omega]
    simp only [bd,sign,map_sum,map_smul,mul_sum,
      smul_mul_assoc,mul_smul_comm,smul_smul,R,eps_mul,mul_comm (eps p)]
  have l':∑ i∈range (p+1), A i=∑ i∈range (p+1), L i:=by
    apply sum_congr rfl
    intro i hi
    have hi:=Nat.le_of_lt_succ (mem_range.mp hi)
    unfold A L piece
    rw [pull_mul,pull_pull,pull_pull,pull_pull,seg_left hp (by omega),back_skip hp hi]
  have r':∑ i∈range (n-p+1), A (p+1+i)=∑ i∈range (n-p+1), R (i+1):=by
    apply sum_congr rfl
    intro i hi
    have hi:=mem_range.mp hi
    unfold A R piece
    rw [show p+1+i=p+(i+1) by omega,pull_mul,pull_pull,pull_pull,pull_pull,
      seg_right hp (by omega),front_skip hp (by omega) (by omega)]
  have cancel:L (p+1) + R 0=0:=by
    unfold L R
    rw [pull_pull,pull_pull,seg_left hp le_rfl,seg_right hp (by omega),Nat.add_zero p,
      front_skip hp (by omega) (by omega),back_skip hp le_rfl,eps_succ,neg_smul,neg_add_cancel]
  change ∑ i∈range (n+2), A i=_
  rw [l,r,show n+2=p+1+(n-p+1) by omega,sum_range_add,l',r',sum_range_succ L (p+1),
    sum_range_succ' R,←add_add_add_comm, cancel,add_zero]

lemma bd_cup (f g:Fam C B):bd (cup f g)=cup (bd f) g + cup (sign f) (bd g):=by
  funext n
  rw [Pi.add_apply]
  cases n with
  | zero=>simp [bd,cup,piece]
  | succ n =>
    simp only [bd,cup,map_sum,Finset.smul_sum]
    rw [sum_comm, sum_range_succ' (piece (bd f) g _),sum_range_succ (piece (sign f) (bd g) _)]
    have l:piece (bd f) g (n+1) 0=0:=by simp [piece,bd]
    have r:piece (sign f) (bd g) (n+1) (n+1)=0:=by rw [piece,Nat.sub_self];simp [bd]
    rw [l,r,add_zero,add_zero,←sum_add_distrib]
    exact sum_congr rfl fun p hp=>piece_bd f g n p (Nat.le_of_lt_succ (mem_range.mp hp))


end
end Raw
namespace Raw
open Finset
open Omega (seg seg_val skip skip_val eps eps_succ eps_mul eps_sq simplex_ext seg_id seg_left seg_right front_skip back_skip sigma_val)
variable {C D E:SSet.{u}} {B:Type*} {n m:ℕ}

section
variable [AddCommGroup B]

def cob (C:SSet.{u}) (B:Type*) [AddCommGroup B] (n:ℕ):
    Co C B n →ₗ[ℤ] Co C B (n+1):=
  ∑ i∈range (n+2), eps i•pull (C:=C) (B:=B) (skip n i)

lemma cob_apply (x:Co C B n):
    cob C B n x=∑ i∈range (n+2), eps i•pull (C:=C) (B:=B) (skip n i) x:=by
  simp only [cob,LinearMap.sum_apply,LinearMap.smul_apply]

lemma bd_at (x:Fam C B) (n:ℕ):bd x (n+1)=cob C B n (x n):=
  (cob_apply _).symm

def pureCo {C:SSet.{u}} {B:Type*} [Zero B] (n:ℕ) (x:Co C B n):Fam C B:=
  fun i=>if h:n=i then h ▸ x else 0

lemma pure_eq (x:Co C B n):pureCo n x n=x:=by simp [pureCo]

lemma pure_ne (h:n≠m) (x:Co C B n):pureCo n x m=0:=by
  rw [pureCo,dif_neg h]

lemma cob_cob (x:Co C B n):cob C B (n+1) (cob C B n x)=0:=by
  have h:=congrFun (bd_bd (pureCo n x)) (n+2)
  rw [bd_at,bd_at,pure_eq] at h
  exact h

def back (f:C ⟶ D) (B:Type*) [AddCommGroup B] (n:ℕ):
    Co D B n →ₗ[ℤ] Co C B n where
  toFun x a:=x (f.app (op ⦋n⦌) a)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

lemma back_id (x:Co C B n):back (𝟙 C) B n x=x:=rfl

lemma back_comp (f:C ⟶ D) (g:D ⟶ E) (x:Co E B n):
    back (f≫g) B n x=back f B n (back g B n x):=rfl

lemma back_pull (f:C ⟶ D) (t:⦋m⦌ ⟶ ⦋n⦌) (x:Co D B m):
    back f B n (pull (C:=D) (B:=B) t x) =
      pull (C:=C) (B:=B) t (back f B m x):=by
  funext a
  exact congrArg x (ConcreteCategory.congr_hom (f.naturality t.op).symm a)

lemma back_cob (f:C ⟶ D) (x:Co D B n):
    back f B (n+1) (cob D B n x)=cob C B n (back f B n x):=by
  simp only [cob_apply,map_sum,map_zsmul,back_pull]

lemma cob_point (x:Co C B n) (a:C _⦋n+1⦌):
    cob C B n x a=∑ i:Fin (n+2), eps i.val•x (C.δ i a):=by
  rw [cob_apply,Finset.sum_apply,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [skip,dif_pos i.isLt]
  rfl

end
end Raw
namespace Raw
open Finset
open Omega (seg seg_val skip skip_val eps eps_succ eps_mul eps_sq simplex_ext seg_id seg_left seg_right front_skip back_skip sigma_val)
variable {C:SSet.{u}} {B:Type*} [AddCommGroup B] {n:ℕ}

def NCo (C:SSet.{u}) (B:Type*) [AddCommGroup B]:(n:ℕ) → Submodule ℤ (Co C B n)
  | 0=>⊤
  | n+1=>⨅ j:Fin (n+1), LinearMap.ker (pull (C:=C) (B:=B) (SimplexCategory.σ j))

lemma norm_succ {x:Co C B (n+1)}:
    x∈NCo C B (n+1)↔∀ j, pull (C:=C) (B:=B) (SimplexCategory.σ j) x=0:=by
  rw [NCo,Submodule.mem_iInf]
  rfl
open SimplexCategory in
lemma crush (x:Co C B n) (hx:x∈NCo C B n) (j:Fin (n+1)) (i:ℕ)
    (hi:i < n+2) (a:i≠j.val) (b:i≠j.val+1):
    pull (C:=C) (B:=B) (σ j) (pull (C:=C) (B:=B) (skip n i) x)=0:=by
  rw [pull_pull,skip,dif_pos hi]
  cases n with
  | zero=>have:=j.isLt;omega
  | succ n =>
    by_cases h:j.val < i
    · rw [δ_comp_σ_of_gt' (show j.succ < (⟨i,hi⟩:Fin (n+3)) from
        (show j.val+1 < i by omega)),←pull_pull,norm_succ.mp hx,map_zero]
    · have hj:=j.isLt
      let k:Fin (n+1):=⟨j.val-1,by omega⟩
      have e:j=k.succ:=Fin.ext (show j.val=j.val-1+1 by omega)
      let r:Fin (n+2):=⟨i,by omega⟩
      have er:r ≤ k.castSucc:=show i ≤ j.val-1 by omega
      rw [e,show (⟨i,hi⟩:Fin (n+3))=r.castSucc from rfl,δ_comp_σ_of_le er,←pull_pull,norm_succ.mp hx,map_zero]
open SimplexCategory in
lemma bd_deg (x:Co C B n) (hx:x∈NCo C B n) (j:Fin (n+1)):
    pull (C:=C) (B:=B) (σ j) (cob C B n x)=0:=by
  have hj:=j.isLt
  rw [cob_apply,map_sum,←sum_subset (s₁:={j.val,j.val+1})]
  · rw [sum_pair (show j.val≠j.val+1 by omega),map_smul,map_smul,pull_pull,pull_pull,
      skip,skip,dif_pos (show j.val < n+2 by omega),dif_pos (show j.val+1 < n+2 by omega),
      δ_comp_σ_self' (i:=j) (j:=⟨j.val,by omega⟩) rfl,δ_comp_σ_succ' (i:=j) (j:=⟨j.val+1,by omega⟩) rfl,eps_succ,neg_smul,add_neg_cancel]
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range];omega
  · intro i hi he
    simp only [mem_insert,mem_singleton,not_or] at he
    rw [map_smul,crush x hx j _ (mem_range.mp hi) he.1 he.2,smul_zero]
open SimplexCategory in
lemma seg_deg (j:Fin (n+1)) (p a:ℕ) (x:Co C B p) (hx:x∈NCo C B p)
    (ha:a ≤ j.val) (hj:j.val < a+p) (hp:a+p ≤ n+1):
    pull (C:=C) (B:=B) (σ j) (pull (C:=C) (B:=B) (seg (n+1) a p) x)=0:=by
  cases p with
  | zero=>omega
  | succ p =>
    let i:Fin (p+1):=⟨j.val-a,by omega⟩
    have h:seg (n+1) a (p+1)≫σ j=σ i≫seg n a p:=by
      apply simplex_ext
      intro k
      change ((σ j).toOrderHom ((seg _ _ _).toOrderHom k)).val =
        ((seg _ _ _).toOrderHom ((σ i).toOrderHom k)).val
      rw [sigma_val,seg_val,seg_val,sigma_val]
      have hk:=k.isLt
      have hi:i.val=j.val-a:=rfl
      split_ifs <;> omega
    rw [pull_pull,h,←pull_pull,norm_succ.mp hx,map_zero]


lemma norm_cob (x:Co C B n) (hx:x∈NCo C B n):cob C B n x∈NCo C B (n+1):=
  norm_succ.mpr (bd_deg x hx)
end Raw
namespace Raw
open Finset SimplexCategory
open Omega (skip eps eps_succ eps_sq)
variable {C:SSet.{u}} {B:Type*} [AddCommGroup B] {n:ℕ}

def Early (r:ℕ):{n:ℕ} → Co C B n → Prop
  | 0, _=>True
  | n+1, x=>∀ j:Fin (n+1), j.val < r → pull (C:=C) (B:=B) (σ j) x=0

lemma early_all (x:Co C B n):Early n x↔x∈NCo C B n:=by
  cases n with
  | zero=>simp [Early,NCo]
  | succ n =>
    rw [norm_succ,Early]
    exact ⟨fun h j=>h j j.isLt,fun h j _=>h j⟩

lemma early_fst (x:Co C B n):Early 0 x:=by
  cases n with
  | zero=>trivial
  | succ n=>intro j hj; omega

lemma early_omit (x:Co C B n) (j:Fin (n+1)) (he:Early j.val x)
    {i:ℕ} (hi:i < j.val):
    pull (C:=C) (B:=B) (σ j) (pull (C:=C) (B:=B) (skip n i) x)=0:=by
  have hn:=j.isLt
  have hn':i < n+2:=by omega
  rw [pull_pull,skip,dif_pos hn']
  cases n with
  | zero=>omega
  | succ n =>
    let k:Fin (n+1):=⟨j.val-1,by omega⟩
    have e:j=k.succ:=Fin.ext (show j.val=j.val-1+1 by omega)
    let r:Fin (n+2):=⟨i,by omega⟩
    have er:r ≤ k.castSucc:=show i ≤ j.val-1 by omega
    rw [e,show (⟨i,hn'⟩:Fin (n+3))=r.castSucc from rfl,δ_comp_σ_of_le er,←pull_pull,
      he k (show j.val-1 < j.val by omega),map_zero]

lemma early_degen (x:Co C B (n+1)) (i:Fin (n+1)) (he:Early i.val x):
    Early i.val (pull (C:=C) (B:=B) (σ i) x):=by
  cases n with
  | zero=>trivial
  | succ n =>
    intro j hj
    let k:Fin (n+1):=⟨i.val-1,by have:=i.isLt;omega⟩
    have e:i=k.succ:=Fin.ext (show i.val=i.val-1+1 by omega)
    rw [pull_pull,e,← σ_comp_σ (show j ≤ k from show j.val ≤ i.val-1 by omega),
      ←pull_pull,he j.castSucc hj,map_zero]
end Raw
namespace Raw
open Finset SimplexCategory
open Omega (skip eps eps_succ eps_sq)
variable {C:SSet.{u}} {B:Type*} [AddCommGroup B] {n:ℕ}

lemma cob_trunc (x:Co C B (n+1)) (i:Fin (n+1)) (he:Early i.val x)
    (hd:cob C B (n+1) x∈NCo C B (n+2)):
    cob C B n (pull (C:=C) (B:=B) (σ i) x) =
      ∑ j∈range (i.val+1), eps j•pull (C:=C) (B:=B) (skip n j)
        (pull (C:=C) (B:=B) (σ i) x):=by
  let A (j:ℕ):=eps j•pull (C:=C) (B:=B) (σ i.castSucc)
    (pull (C:=C) (B:=B) (skip (n+1) j) x)
  let F (j:ℕ):=eps j•pull (C:=C) (B:=B) (skip n j)
    (pull (C:=C) (B:=B) (σ i) x)
  have hi:=i.isLt
  have hA:∑ j∈range (n+3), A j=0:=by
    have h:=norm_succ.mp hd i.castSucc
    rw [cob_apply,map_sum] at h
    simpa only [A,map_zsmul] using h
  have h0:∑ j∈range i.val, A j=0:=by
    apply sum_eq_zero
    intro j hj
    unfold A
    rw [early_omit x i.castSucc he (mem_range.mp hj),smul_zero]
  have h1:A i.val + A (i.val+1)=0:=by
    unfold A
    rw [pull_pull,pull_pull,skip,skip,dif_pos (by omega),dif_pos (by omega),
      δ_comp_σ_self' (i:=i.castSucc) (j:=⟨i.val,by omega⟩) rfl,
      δ_comp_σ_succ' (i:=i.castSucc) (j:=⟨i.val+1,by omega⟩) rfl,
      eps_succ,neg_smul,add_neg_cancel]
  have h2:∑ j∈range (i.val+2), A j=0:=by
    rw [sum_range_succ,sum_range_succ,h0,zero_add,h1]
  have h3:∀ j, j < n+1-i.val → A (i.val+2+j)=-F (i.val+1+j):=by
    intro j hj
    unfold A F
    rw [show i.val+2+j=i.val+1+j+1 by omega,eps_succ,neg_smul,
      pull_pull,pull_pull,skip,skip,dif_pos (by omega),dif_pos (by omega),
      ← δ_comp_σ_of_gt (i:=⟨i.val+1+j,by omega⟩) (j:=i)
        (show i.val < i.val+1+j by omega)]
    rfl
  rw [show n+3=i.val+2+(n+1-i.val) by omega,sum_range_add,h2,zero_add] at hA
  rw [cob_apply]
  change ∑ j∈range (n+2), F j=∑ j∈range (i.val+1), F j
  rw [show n+2=i.val+1+(n+1-i.val) by omega,sum_range_add]
  have hr:∑ j∈range (n+1-i.val), F (i.val+1+j)=0:=by
    rw [← neg_eq_zero,← sum_neg_distrib]
    exact (sum_congr rfl (fun j hj=>(h3 j (mem_range.mp hj)).symm)).trans hA
  rw [hr,add_zero]
end Raw
namespace Raw
open Finset SimplexCategory
open Omega (skip eps eps_succ eps_sq)
variable {C:SSet.{u}} {B:Type*} [AddCommGroup B] {n:ℕ}

lemma early_next (x:Co C B (n+1)) (i:Fin (n+1)) (he:Early i.val x)
    (hd:cob C B (n+1) x∈NCo C B (n+2)):
    Early (i.val+1) (x - cob C B n (eps i.val•pull (C:=C) (B:=B) (σ i) x)):=by
  let y:=pull (C:=C) (B:=B) (σ i) x
  intro j hj
  rw [map_sub,map_zsmul,cob_trunc x i he hd,map_zsmul,map_sum]
  have hi:=i.isLt
  by_cases e:j=i
  · subst j
    rw [sum_range_succ]
    have h:∑ k∈range i.val, pull (C:=C) (B:=B) (σ i)
        (eps k•pull (C:=C) (B:=B) (skip n k) y)=0:=by
      apply sum_eq_zero
      intro k hk
      rw [map_zsmul,early_omit y i (early_degen x i he) (mem_range.mp hk),smul_zero]
    rw [h,zero_add,map_zsmul,pull_pull,skip,dif_pos (by omega),
      δ_comp_σ_self' (i:=i) (j:=⟨i.val,by omega⟩) rfl,pull_id,smul_smul,eps_sq,one_smul,sub_self]
  have hji:j.val < i.val:=by
    have h:j.val≠i.val:=fun a=>e (Fin.ext a)
    omega
  rw [he j hji]
  have hy:=early_degen x i he
  have hs:∑ k∈range (i.val+1), pull (C:=C) (B:=B) (σ j)
      (eps k•pull (C:=C) (B:=B) (skip n k) y)=0:=by
    rw [← sum_subset (s₁:={j.val,j.val+1})]
    · rw [sum_pair (by omega:j.val≠j.val+1),map_zsmul,map_zsmul,pull_pull (σ j),pull_pull (σ j),
        skip,skip,dif_pos (by omega),dif_pos (by omega),
        δ_comp_σ_self' (i:=j) (j:=⟨j.val,by omega⟩) rfl,
        δ_comp_σ_succ' (i:=j) (j:=⟨j.val+1,by omega⟩) rfl,
        eps_succ,neg_smul,add_neg_cancel]
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rw [mem_range]; omega
    intro k hk hk'
    simp only [mem_insert,mem_singleton,not_or] at hk'
    have hk:=mem_range.mp hk
    rw [map_zsmul]
    cases n with
    | zero=>omega
    | succ n =>
      by_cases h:k < j.val
      · have hh:Early j.val y:=fun l hl=>hy l (hl.trans hji)
        rw [early_omit y j hh h,smul_zero]
      let r:Fin (n+1):=⟨j.val,by omega⟩
      let s:Fin (n+2):=⟨k-1,by omega⟩
      have ek:(⟨k,by omega⟩:Fin (n+3))=s.succ:=Fin.ext (show k=k-1+1 by omega)
      rw [pull_pull,skip,dif_pos (by omega),ek,show j=r.castSucc from rfl,
        δ_comp_σ_of_gt (show r.castSucc < s from show j.val < k-1 by omega),← pull_pull,
        hy r hji,map_zero,smul_zero]
  rw [hs,smul_zero,sub_zero]
end Raw
namespace Raw
open Finset
open Omega (eps)
variable {C:SSet.{u}} {B:Type*} [AddCommGroup B] {n:ℕ}

lemma normalize (x:Co C B (n+1)) (hd:cob C B (n+1) x∈NCo C B (n+2)):
    ∃ y:Co C B n, x - cob C B n y∈NCo C B (n+1):=by
  suffices h:∀ i, i ≤ n+1 → ∃ y:Co C B n, Early i (x - cob C B n y) by
    obtain ⟨y,hy⟩:=h (n+1) le_rfl
    exact ⟨y,(early_all _).mp hy⟩
  intro i
  induction i with
  | zero=>exact fun _=>⟨0,early_fst _⟩
  | succ i ih =>
    intro hi
    obtain ⟨y,hy⟩:=ih (by omega)
    let j:Fin (n+1):=⟨i,hi⟩
    let z:=x - cob C B n y
    have hz:cob C B (n+1) z∈NCo C B (n+2):=by
      unfold z
      rw [map_sub,cob_cob,sub_zero]
      exact hd
    refine ⟨y + eps i•pull (C:=C) (B:=B) (SimplexCategory.σ j) z,?_⟩
    rw [map_add,← sub_sub]
    exact early_next z j hy hz

lemma normalize_witness {x:Co C B (n+1)} (hx:x∈NCo C B (n+1))
    (z:Co C B n) (hz:cob C B n z=x):
    ∃ y∈NCo C B n, cob C B n y=x:=by
  cases n with
  | zero=>exact ⟨z,by rw [NCo]; exact Submodule.mem_top,hz⟩
  | succ n =>
    obtain ⟨a,ha⟩:=normalize z (hz.symm ▸ hx)
    exact ⟨_,ha,by rw [map_sub,cob_cob,sub_zero,hz]⟩

lemma normalized_cycle (x:Co C B (n+1)) (hx:cob C B (n+1) x=0):
    ∃ y∈NCo C B (n+1), cob C B (n+1) y=0∧∃ z:Co C B n, x-y=cob C B n z:=by
  obtain ⟨z,hz⟩:=normalize x (by rw [hx]; exact Submodule.zero_mem _)
  exact ⟨_,hz,by rw [map_sub,cob_cob,sub_zero,hx],z,sub_sub_cancel _ _⟩
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {d:ℕ} {b:Bool}

lemma norm_back (f:X ⟶ Y) {x:Co Y B d} (h:x∈NCo Y B d):
    back f B d x∈NCo X B d:=by
  cases d with
  | zero=>rw [NCo]; exact Submodule.mem_top
  | succ d =>
    rw [norm_succ]
    intro j
    rw [← back_pull,norm_succ.mp h,map_zero]

def forms (X:SSet.{u}) (B:Type) [AddCommGroup B] (d:ℕ) (b:Bool):
    Submodule ℤ (Co X B d):=
  if b then NCo X B d ⊓ LinearMap.ker (cob X B d) else NCo X B d

lemma form_normal (x:forms X B d b):x.val∈NCo X B d:=by
  have h:=x.property
  cases b with
  | false=>exact h
  | true=>exact h.1

lemma form_closed (x:forms X B d true):cob X B d x.val=0:=x.property.2

def res (f:X ⟶ Y) (x:forms Y B d b):forms X B d b:=by
  refine ⟨back f B d x.val, ?_⟩
  have h:=norm_back f (form_normal x)
  cases b with
  | false=>exact h
  | true =>
    exact ⟨h,LinearMap.mem_ker.mpr (by rw [← back_cob,form_closed,map_zero])⟩

lemma res_id (x:forms X B d b):res (𝟙 X) x=x:=by
  exact Subtype.ext rfl

lemma res_comp {Z:SSet.{u}} (f:X ⟶ Y) (g:Y ⟶ Z) (x:forms Z B d b):
    res (f≫g) x=res f (res g x):=Subtype.ext rfl

def Rep (B:Type) [AddCommGroup B] (d:ℕ) (b:Bool):SSet.{u} where
  obj n:=↥(forms (stdSimplex.{u}.obj n.unop) B d b)
  map f:=↾(fun x=>res (stdSimplex.map f.unop) x)
  map_id n:=by
    apply ConcreteCategory.hom_ext
    intro x
    change res (stdSimplex.map (𝟙 n.unop)) x=x
    have h:stdSimplex.{u}.map (𝟙 n.unop)=𝟙 _:=
      CategoryTheory.Functor.map_id stdSimplex _
    rw [h,res_id]
  map_comp {a b c} f g:=by
    apply ConcreteCategory.hom_ext
    intro x
    change res (stdSimplex.map (g.unop≫f.unop)) x=_
    rw [stdSimplex.map_comp,res_comp]
    rfl

def classify (x:forms X B d b):X ⟶ Rep B d b where
  app n:=↾(fun a=>res (yonedaEquiv.symm a) x)
  naturality {m n} f:=by
    apply ConcreteCategory.hom_ext
    intro a
    change res (yonedaEquiv.symm (X.map f a)) x =
      res (stdSimplex.map f.unop) (res (yonedaEquiv.symm a) x)
    rw [← res_comp,yonedaEquiv_symm_naturality_left]
    rfl
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {d:ℕ} {b:Bool}

def atSimplex (f:X ⟶ Rep B d b) {n:SimplexCategory} (x:X.obj (op n)):
    forms (stdSimplex.obj n) B d b:=f.app (op n) x

def read (f:X ⟶ Rep B d b):Co X B d:=
  fun x=>(atSimplex f x).val (yonedaEquiv (𝟙 _))

lemma read_restrict (f:X ⟶ Rep B d b) {n:SimplexCategory} (x:X.obj (op n)):
    back (yonedaEquiv.symm x) B d (read f)=(atSimplex f x).val:=by
  funext a
  obtain ⟨i,rfl⟩:=stdSimplex.objEquiv.symm.surjective a
  have h:atSimplex f (X.map i.op x)=res (stdSimplex.map i) (atSimplex f x):=
    ConcreteCategory.congr_hom (f.naturality i.op) x
  change (atSimplex f (X.map i.op x)).val (yonedaEquiv (𝟙 _))=_
  rw [h]
  change (atSimplex f x).val (yonedaEquiv (stdSimplex.map i))=_
  rw [yonedaEquiv_map]

lemma check_zero (x:Co X B d)
    (h:∀ a:X _⦋d⦌, back (yonedaEquiv.symm a) B d x=0):x=0:=by
  funext a
  have he:=congrFun (h a) (yonedaEquiv (𝟙 _))
  change x ((yonedaEquiv.symm a).app _ (yonedaEquiv (𝟙 _)))=0 at he
  rw [yonedaEquiv_symm_app_id] at he
  exact he

lemma read_mem (f:X ⟶ Rep B d b):read f∈forms X B d b:=by
  have hn:read f∈NCo X B d:=by
    cases d with
    | zero=>rw [NCo]; exact Submodule.mem_top
    | succ d =>
      rw [norm_succ]
      intro j
      apply check_zero
      intro a
      rw [back_pull, read_restrict, norm_succ.mp (form_normal _)]
  cases b with
  | false=>exact hn
  | true =>
    refine ⟨hn,LinearMap.mem_ker.mpr ?_⟩
    apply check_zero
    intro a
    rw [back_cob,read_restrict,form_closed]

def recover (f:X ⟶ Rep B d b):forms X B d b:=⟨read f, read_mem f⟩

lemma recover_classify (x:forms X B d b):recover (classify x)=x:=by
  apply Subtype.ext
  funext a
  change x.val ((yonedaEquiv.symm a).app _ (yonedaEquiv (𝟙 _)))=_
  rw [yonedaEquiv_symm_app_id]

lemma classify_recover (f:X ⟶ Rep B d b):classify (recover f)=f:=by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  exact Subtype.ext (read_restrict f a)

def represent:(X ⟶ Rep B d b) ≃ ↥(forms X B d b) where
  toFun:=recover
  invFun:=classify
  left_inv:=classify_recover
  right_inv:=recover_classify

lemma classify_natural (f:X ⟶ Y) (y:forms Y B d b):
    classify (res f y)=f≫classify y:=by
  apply represent.injective
  change recover (classify _)=_
  rw [recover_classify]
  apply Subtype.ext
  exact congrArg (fun t:↥(forms Y B d b)=>back f B d t.val) (recover_classify y).symm
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {d:ℕ}

lemma norm_point {x:Co X B (d+1)}:
    x∈NCo X B (d+1)↔∀ j a, x (X.σ j a)=0:=by
  rw [norm_succ]
  exact ⟨fun h j=>congrFun (h j),fun h j=>funext (h j)⟩

lemma mono_reflect_deg (f:X ⟶ Y) [Mono f] (x:X _⦋d+1⦌)
    (j:Fin (d+1)) (a:Y _⦋d⦌) (e:f.app _ x=Y.σ j a):
    x=X.σ j (X.δ j.castSucc x):=by
  apply injective_of_mono (f.app (op ⦋d+1⦌))
  rw [show f.app _ (X.σ j (X.δ j.castSucc x))=Y.σ j (f.app _ (X.δ j.castSucc x)) from
        ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ j).op) _,
      show f.app _ (X.δ j.castSucc x)=Y.δ j.castSucc (f.app _ x) from
        ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ j.castSucc).op) x,
      e,Y.δ_comp_σ_self_apply]
open scoped Classical in
def extendCo (f:X ⟶ Y) (x:Co X B d):Co Y B d:=
  fun a=>if h:∃ t, f.app _ t=a then x h.choose else 0

lemma back_extend (f:X ⟶ Y) [Mono f] (x:Co X B d):
    back f B d (extendCo f x)=x:=by
  funext a
  change extendCo f x (f.app _ a)=x a
  have h:∃ t, f.app _ t=f.app _ a:=⟨a,rfl⟩
  rw [extendCo,dif_pos h]
  exact congrArg x (injective_of_mono (f.app _) h.choose_spec)

lemma norm_extend (f:X ⟶ Y) [Mono f] {x:Co X B d} (h:x∈NCo X B d):
    extendCo f x∈NCo Y B d:=by
  cases d with
  | zero=>rw [NCo]; exact Submodule.mem_top
  | succ d =>
    rw [norm_point]
    intro j a
    rw [extendCo]
    split
    · rename_i he
      rw [mono_reflect_deg f _ j a he.choose_spec,norm_point.mp h]
    rfl

lemma extend_map (f:X ⟶ Y) [Mono f] (g:X ⟶ Rep B d false):
    ∃ h:Y ⟶ Rep B d false, f≫h=g:=by
  let x:=recover g
  let y:forms Y B d false:=⟨extendCo f x.val,norm_extend f (form_normal x)⟩
  have h:res f y=x:=Subtype.ext (back_extend f x.val)
  exact ⟨classify y,by rw [← classify_natural,h];exact classify_recover _⟩
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {n:ℕ}

def mkPath (f g:X ⟶ Y) (h:X⊗Δ[1] ⟶ Y) (h₀:ι₀≫h=f) (h₁:ι₁≫h=g):
    SSet.Homotopy f g where
  h:=h
  h₀:=h₀
  h₁:=h₁
  rel:=by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro a
    exact False.elim a.1.property

def interpolate (x y:Co X B n):Co (X⊗Δ[1]) B n:=
  fun a=>if a.2 (0:Fin (n+1))=0 then x a.1 else y a.1

lemma int_zero (x y:Co X B n):
    back ι₀ B n (interpolate x y)=x:=by
  funext a
  change (if (ι₀.app _ a).2 (0:Fin (n+1))=0 then x (ι₀.app _ a).1 else y (ι₀.app _ a).1)=_
  rfl

lemma int_one (x y:Co X B n):
    back ι₁ B n (interpolate x y)=y:=by
  funext a
  change (if (ι₁.app _ a).2 (0:Fin (n+1))=0 then x (ι₁.app _ a).1 else y (ι₁.app _ a).1)=_
  rfl

lemma norm_int {x y:Co X B n} (hx:x∈NCo X B n) (hy:y∈NCo X B n):
    interpolate x y∈NCo (X⊗Δ[1]) B n:=by
  cases n with
  | zero=>rw [NCo]; exact Submodule.mem_top
  | succ n =>
    rw [norm_point]
    intro j a
    rw [interpolate]
    split
    · exact norm_point.mp hx j a.1
    · exact norm_point.mp hy j a.1

lemma path_forms (x y:forms X B n false):
    Nonempty (SSet.Homotopy (classify x) (classify y)):=by
  let w:forms (X⊗Δ[1]) B n false:=
    ⟨interpolate x.val y.val,norm_int (form_normal x) (form_normal y)⟩
  refine ⟨mkPath _ _ (classify w) ?_ ?_⟩
  · rw [← classify_natural,show res ι₀ w=x from Subtype.ext (int_zero x.val y.val)]
  · rw [← classify_natural,show res ι₁ w=y from Subtype.ext (int_one x.val y.val)]

lemma path_cocycles (x y:forms X B (n+1) true)
    (a:Co X B n) (ha:cob X B n a=y.val - x.val):
    Nonempty (SSet.Homotopy (classify x) (classify y)):=by
  obtain ⟨v,hv,ev⟩:=normalize_witness
    (Submodule.sub_mem _ (form_normal y) (form_normal x)) a ha
  let t:=interpolate 0 v
  have ht:=norm_int (Submodule.zero_mem _) hv
  let p:X⊗Δ[1] ⟶ X:=fst _ _
  let w:forms (X⊗Δ[1]) B (n+1) true:=
    res p x + ⟨cob (X⊗Δ[1]) B n t,norm_cob _ ht,LinearMap.mem_ker.mpr (cob_cob _)⟩
  refine ⟨mkPath _ _ (classify w) ?_ ?_⟩
  · rw [← classify_natural]
    apply congrArg classify
    apply Subtype.ext
    change back ι₀ B _ (back p B _ x.val + cob (X⊗Δ[1]) B n (interpolate 0 v))=x.val
    rw [map_add,back_cob,int_zero,map_zero,add_zero]
    rfl
  · rw [← classify_natural]
    apply congrArg classify
    apply Subtype.ext
    change back ι₁ B _ (back p B _ x.val + cob (X⊗Δ[1]) B n (interpolate 0 v))=y.val
    rw [map_add,back_cob,int_one,ev]
    change x.val + (y.val - x.val)=y.val
    abel
end Raw
namespace Raw
open Finset
open Omega (eps eps_succ eps_mul eps_sq)
variable {X Y:SSet.{u}} {B:Type*} [AddCommGroup B] {n:ℕ} {f g:X ⟶ Y}

def prism (H:SimplicialObject.Homotopy f g) (z:Co Y B (n+1)):Co X B n:=
  fun x=>∑ i:Fin (n+1), eps i.val•z (H.h i x)

section
variable (H:SimplicialObject.Homotopy f g) (z:Co Y B (n+1)) (x:X _⦋n+1⦌)

def stripe (i:Fin (n+2)) (j:Fin (n+3)):B:=
  eps i.val•eps j.val•z (Y.δ j (H.h i x))

lemma stripe_cross (j:Fin (n+2)) (k:Fin (n+1)):
    stripe H z x (j.succAbove k) ((j.succAbove k).castSucc.succAbove j) =
      -(eps j.val•eps k.val•z (H.h k (X.δ j x))):=by
  by_cases h:k.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h.le)]
    have e:Y.δ j.succ (H.h k.castSucc x)=H.h k (X.δ j x):=
      ConcreteCategory.congr_hom (H.h_castSucc_comp_δ_succ_of_lt j k h) x
    rw [stripe,e,Fin.val_castSucc,Fin.val_succ,eps_succ,neg_smul,smul_neg,smul_comm]
  have h':=le_of_not_gt h
  rw [Fin.succAbove_of_le_castSucc _ _ h',
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr
      (h'.trans_lt Fin.castSucc_lt_succ))]
  have e:Y.δ j.castSucc (H.h k.succ x)=H.h k (X.δ j x):=
    ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_of_lt j k h') x
  rw [stripe,e,Fin.val_castSucc,Fin.val_succ,eps_succ,neg_smul,smul_comm]

lemma stripe_diag (i:Fin (n+2)):
    stripe H z x i i.castSucc=z (Y.δ i.castSucc (H.h i x)) ∧
    stripe H z x i i.succ=-z (Y.δ i.succ (H.h i x)):=by
  simp only [stripe,Fin.val_castSucc,Fin.val_succ,eps_succ,neg_smul,smul_neg,smul_smul,
    eps_sq,one_smul,and_self]

lemma stripe_tel:
    (∑ i:Fin (n+2), stripe H z x i i.castSucc) +
      (∑ i:Fin (n+2), stripe H z x i i.succ)=z (g.app _ x) - z (f.app _ x):=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i=>stripe H z x i i.succ),
    add_assoc,← add_assoc (∑ i:Fin (n+1), stripe H z x i.succ i.succ.castSucc),
    ← sum_add_distrib]
  have ht (i:Fin (n+1)):
      stripe H z x i.succ i.succ.castSucc + stripe H z x i.castSucc i.castSucc.succ=0:=by
    rw [(stripe_diag H z x _).1,(stripe_diag H z x _).2]
    have e:Y.δ i.castSucc.succ (H.h i.succ x)=Y.δ i.castSucc.succ (H.h i.castSucc x):=
      ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_succ i) x
    rw [show i.succ.castSucc=i.castSucc.succ from rfl,e,add_neg_cancel]
  rw [sum_eq_zero (fun i _=>ht i),zero_add,(stripe_diag H z x _).1,(stripe_diag H z x _).2]
  have h0:Y.δ (0:Fin (n+3)) (H.h 0 x)=g.app _ x:=
    ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero (n+1)) x
  have h1:Y.δ (Fin.last (n+2)) (H.h (Fin.last (n+1)) x)=f.app _ x:=
    ConcreteCategory.congr_hom (H.h_last_comp_δ_last (n+1)) x
  rw [← h0,← h1,sub_eq_add_neg]
  rfl

end
end Raw
namespace Raw
open Finset
open Omega (eps)
variable {X Y:SSet.{u}} {B:Type*} [AddCommGroup B] {n:ℕ} {f g:X ⟶ Y}

lemma prism_succ (H:SimplicialObject.Homotopy f g) (z:Co Y B (n+1)):
    prism H (cob Y B (n+1) z) =
    back g B (n+1) z - back f B (n+1) z - cob X B n (prism H z):=by
  funext x
  simp only [prism,cob_point,Pi.sub_apply,Finset.smul_sum]
  change (∑ i:Fin (n+2), ∑ j:Fin (n+3), stripe H z x i j) =
    z (g.app _ x) - z (f.app _ x) - ∑ j:Fin (n+2), ∑ k:Fin (n+1),
      eps j.val•eps k.val•z (H.h k (X.δ j x))
  have he (j:Fin (n+2)):
      (∑ i:Fin (n+2), stripe H z x i (i.castSucc.succAbove j)) =
        stripe H z x j j.succ - ∑ k:Fin (n+1), eps j.val•eps k.val•z (H.h k (X.δ j x)):=by
    rw [Fin.sum_univ_succAbove _ j,Fin.succAbove_castSucc_self]
    simp only [stripe_cross,sum_neg_distrib,sub_eq_add_neg]
  simp_rw [fun i=>Fin.sum_univ_succAbove (stripe H z x i) i.castSucc]
  rw [sum_add_distrib,sum_comm]
  simp_rw [he]
  rw [sum_sub_distrib,← add_sub_assoc,stripe_tel]

lemma prism_cohomologous (H:SSet.Homotopy f g) {z:Co Y B (n+1)}
    (hz:cob Y B (n+1) z=0):
    ∃ a:Co X B n, back g B (n+1) z - back f B (n+1) z=cob X B n a:=by
  let K:=H.toSimplicialObjectHomotopy
  refine ⟨prism K z, sub_eq_zero.mp ?_⟩
  rw [← prism_succ, hz]
  funext x
  simp [prism]
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory
variable {n:ℕ}
abbrev EndV (n:ℕ):=Fin (n+1) →o Fin (n+1)

def move (a b:EndV n) (_h:a ≤ b) (x:Fin (n+1)) (t:Fin 2):=
  if t=0 then a x else b x

lemma move_mono (a b:EndV n) (h:a ≤ b) {x y:Fin (n+1)} {t s:Fin 2}
    (hxy:x ≤ y) (hts:t ≤ s):move a b h x t ≤ move a b h y s:=by
  unfold move
  split_ifs with e e'
  · exact a.monotone hxy
  · exact (a.monotone hxy).trans (h y)
  · have:t=0:=by omega
    contradiction
  exact b.monotone hxy

def warp (a b:EndV n) (h:a ≤ b):(Δ[n]:SSet.{u})⊗Δ[1] ⟶ Δ[n] where
  app m:=↾(fun p=>stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk {
    toFun:=fun j=>move a b h ((stdSimplex.objEquiv p.1).toOrderHom j)
      ((stdSimplex.objEquiv p.2).toOrderHom j)
    monotone':=fun _ _ hij=>move_mono a b h
      ((stdSimplex.objEquiv p.1).toOrderHom.monotone hij)
      ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij) }))
  naturality _ _ _:=by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

def vmax (i:Fin (n+1)):EndV n where
  toFun t:=max t i
  monotone':=fun _ _ h=>max_le_max h le_rfl

def idV (n:ℕ):EndV n:=OrderHom.id
def ctrV (i:Fin (n+1)):EndV n:=OrderHom.const _ i

lemma idV_le (i:Fin (n+1)):idV n ≤ vmax i:=fun t=>le_max_left t i
lemma ctrV_le (i:Fin (n+1)):ctrV i ≤ vmax i:=fun t=>le_max_right t i

def hornWarp (i:Fin (n+1)) (a:EndV n) (h:a ≤ vmax i)
    (ha:∀ t, a t=t ∨ a t=i):
    (Λ[n,i]:SSet.{u})⊗Δ[1] ⟶ Λ[n,i]:=by
  refine Subcomplex.lift (((horn n i).ι ▷ Δ[1])≫warp a (vmax i) h) ?_
  intro m s hs
  obtain ⟨p,rfl⟩:=hs
  refine (mem_horn_iff _ _).mpr ?_
  intro he
  apply (mem_horn_iff i _).mp p.1.property
  apply Set.eq_univ_iff_forall.mpr
  intro t
  rcases Set.eq_univ_iff_forall.mp he t with ⟨j,hj⟩|ht
  · change move a (vmax i) h ((stdSimplex.objEquiv p.1.val).toOrderHom j)
      ((stdSimplex.objEquiv p.2).toOrderHom j)=t at hj
    subst t
    unfold move
    split
    · rcases ha ((stdSimplex.objEquiv p.1.val).toOrderHom j) with hl|hr
      · exact Or.inl ⟨j,hl.symm⟩
      exact Or.inr hr
    change max ((stdSimplex.objEquiv p.1.val).toOrderHom j) i∈_
    rcases max_choice ((stdSimplex.objEquiv p.1.val).toOrderHom j) i with hl|hr
    · exact Or.inl ⟨j,hl.symm⟩
    exact Or.inr hr
  exact Or.inr ht
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory

def Cones (X:SSet.{u}):Prop:=
  ∃ f g:X ⟶ X, Nonempty (SSet.Homotopy (𝟙 X) f)∧Nonempty (SSet.Homotopy g f) ∧
    ∀ (n:ℕ) (a b:X _⦋n⦌), g.app _ a=g.app _ b

lemma cone_exact {X:SSet.{u}} (H:Cones X)
    {B:Type} [AddCommGroup B] {n:ℕ} (z:forms X B (n+1) true):
    ∃ a∈NCo X B n, cob X B n a=z.val:=by
  obtain ⟨f,g,⟨h⟩,⟨k⟩,hc⟩:=H
  obtain ⟨a,ha⟩:=prism_cohomologous h (form_closed z)
  obtain ⟨b,hb⟩:=prism_cohomologous k (form_closed z)
  have e:back g B (n+1) z.val=0:=by
    funext t
    let j:Fin (n+1):=0
    let s:=X.δ j.castSucc t
    change z.val (g.app _ t)=0
    rw [hc _ t (X.σ j s),
      show g.app _ (X.σ j s)=X.σ j (g.app _ s) from
        ConcreteCategory.congr_hom (g.naturality (SimplexCategory.σ j).op) _,
      norm_point.mp (form_normal z)]
  rw [e,sub_zero] at hb
  rw [back_id] at ha
  apply normalize_witness (form_normal z) (b-a)
  rw [map_sub,← hb,← ha,sub_sub_cancel]

lemma standard_cones (n:ℕ):Cones (Δ[n]:SSet.{u}):=by
  let t:Fin (n+1):=0
  let h:=warp.{u} _ _ (ctrV_le t)
  refine ⟨𝟙 _, ι₀≫h, ⟨mkPath _ _ (fst _ _) (ι₀_fst _) (ι₁_fst _)⟩,
    ⟨mkPath _ _ h rfl ?_⟩, ?_⟩
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    change max ((stdSimplex.objEquiv a).toOrderHom k) 0=_
    exact max_eq_left (Fin.zero_le _)
  · intro m a b
    rfl

lemma horn_cones (n:ℕ) (i:Fin (n+2)):Cones (Λ[n+1,i]:SSet.{u}):=by
  let h:=hornWarp.{u} i _ (idV_le i) (fun t=>Or.inl rfl)
  let k:=hornWarp.{u} i _ (ctrV_le i) (fun t=>Or.inr rfl)
  refine ⟨ι₁≫h,ι₀≫k,⟨mkPath _ _ h ?_ rfl⟩,⟨mkPath _ _ k rfl ?_⟩,?_⟩
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    rfl
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext rfl
  · intro m a b
    exact Subtype.ext rfl
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {d:ℕ}

lemma kan_of_horns (h:∀ (n:ℕ) (i:Fin (n+2)) (g:(Λ[n+1,i]:SSet) ⟶ X),
    ∃ f:Δ[n+1] ⟶ X, (horn (n+1) i).ι≫f=g):X.KanComplex:=by
  apply KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨a,ha⟩:=h n i hf.desc
  exact ⟨a,fun j hj=>by rw [← horn.ι_ι i j hj,Category.assoc,ha,hf.ι_desc]⟩

lemma kan_cochains (B:Type) [AddCommGroup B] (d:ℕ):
    (Rep.{u} B d false).KanComplex:=
  kan_of_horns fun n i f=>extend_map (horn (n+1) i).ι f

def diffForms (a:forms X B d false):forms X B (d+1) true:=
  ⟨cob X B d a.val,norm_cob _ (form_normal a),LinearMap.mem_ker.mpr (cob_cob _)⟩

lemma res_diff (f:X ⟶ Y) (a:forms Y B d false):
    res f (diffForms a)=diffForms (res f a):=Subtype.ext (back_cob f a.val)

lemma extend_closed (f:X ⟶ Y) [Mono f] (h:Cones X)
    (z:forms X B (d+1) true):∃ w:forms Y B (d+1) true, res f w=z:=by
  obtain ⟨a,ha,he⟩:=cone_exact h z
  let y:forms Y B d false:=⟨extendCo f a,norm_extend f ha⟩
  refine ⟨diffForms y,?_⟩
  rw [res_diff,show res f y=(⟨a,ha⟩:↥(forms X B d false)) from Subtype.ext (back_extend f a)]
  exact Subtype.ext he

lemma kan_cocycles (B:Type) [AddCommGroup B] (d:ℕ):
    (Rep.{u} B (d+1) true).KanComplex:=by
  apply kan_of_horns
  intro n i g
  obtain ⟨w,hw⟩:=extend_closed (horn (n+1) i).ι (horn_cones n i) (recover g)
  exact ⟨classify w,by rw [← classify_natural,hw,classify_recover]⟩

def boundaryMap (B:Type) [AddCommGroup B] (d:ℕ):
    Rep.{u} B d false ⟶ Rep B (d+1) true where
  app n:=↾(fun x=>diffForms x)
  naturality {a b} f:=by
    apply ConcreteCategory.hom_ext
    intro x
    exact (res_diff (stdSimplex.map f.unop) x).symm

lemma boundaryMap_surj (B:Type) [AddCommGroup B] (d:ℕ) (n:ℕ):
    Function.Surjective ((boundaryMap.{u} B d).app (op ⦋n⦌)):=by
  intro z
  obtain ⟨a,ha,he⟩:=cone_exact (standard_cones n) (B:=B) (n:=d) z
  exact ⟨⟨a,ha⟩,Subtype.ext he⟩
end Raw
namespace Raw
open Finset
open Omega (seg eps)
variable {X Y:SSet.{u}} {B:Type} [Ring B] {p q:ℕ}

def product (a:Co X B p) (b:Co X B q):Co X B (p+q):=
  pull (C:=X) (B:=B) (seg (p+q) 0 p) a *
  pull (C:=X) (B:=B) (seg (p+q) p q) b

lemma product_at (a:Co X B p) (b:Co X B q) (s:X _⦋p+q⦌):
    product a b s=a (X.map (seg (p+q) 0 p).op s) * b (X.map (seg (p+q) p q).op s):=rfl

lemma product_back (f:X ⟶ Y) (a:Co Y B p) (b:Co Y B q):
    back f B (p+q) (product a b)=product (back f B p a) (back f B q b):=by
  unfold product
  have h (x y:Co Y B (p+q)):
      back f B (p+q) (x*y)=back f B (p+q) x * back f B (p+q) y:=rfl
  rw [h,back_pull,back_pull]

lemma norm_prod (a:Co X B p) (b:Co X B q)
    (ha:a∈NCo X B p) (hb:b∈NCo X B q):product a b∈NCo X B (p+q):=by
  have h (n:ℕ) (e:p+q=n+1):
      pull (C:=X) (B:=B) (seg (n+1) 0 p) a *
        pull (C:=X) (B:=B) (seg (n+1) p q) b∈NCo X B (n+1):=by
    rw [norm_succ]
    intro i
    rw [pull_mul]
    have hi:=i.isLt
    by_cases he:i.val < p
    · rw [seg_deg _ _ _ a ha (by omega) (by omega) (by omega),zero_mul]
    rw [seg_deg _ _ _ b hb (by omega) (by omega) (by omega),mul_zero]
  unfold product
  generalize e:p+q=n
  cases n with
  | zero=>rw [NCo]; exact Submodule.mem_top
  | succ n=>exact h n e

lemma closed_pure {a:Co X B p} (ha:cob X B p a=0):
    bd (pureCo p a)=0:=by
  funext n
  cases n with
  | zero=>rfl
  | succ n =>
    rw [bd_at]
    by_cases e:p=n
    · subst n; rw [pure_eq,ha]; rfl
    rw [pure_ne e,map_zero]; rfl

lemma product_cup (a:Co X B p) (b:Co X B q):
    cup (pureCo p a) (pureCo q b) (p+q)=product a b:=by
  rw [cup,sum_eq_single_of_mem p (mem_range.mpr (by omega))]
  · rw [piece,show p+q-p=q by omega,pure_eq,pure_eq]
    rfl
  · intro i _ hi
    rw [piece,pure_ne hi.symm,map_zero,zero_mul]

lemma closed_prod {a:Co X B p} {b:Co X B q}
    (ha:cob X B p a=0) (hb:cob X B q b=0):
    cob X B (p+q) (product a b)=0:=by
  rw [← product_cup,← bd_at,bd_cup,closed_pure ha,closed_pure hb]
  simp [cup,piece]

def multiply (a:forms X B p true) (b:forms X B q true):forms X B (p+q) true:=
  ⟨product a.val b.val,norm_prod _ _ (form_normal a) (form_normal b),
    LinearMap.mem_ker.mpr (closed_prod (form_closed a) (form_closed b))⟩
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {d n:ℕ} {b:Bool}

lemma nco_vanish (n:ℕ) [X.HasDimensionLT n] (hd:n ≤ d+1)
    {x:Co X B (d+1)} (hx:x∈NCo X B (d+1)):x=0:=by
  funext a
  have h:a∈X.degenerate (d+1):=by rw [X.degenerate_eq_univ_of_hasDimensionLT n _ hd]; trivial
  rw [X.degenerate_eq_iUnion_range_σ,Set.mem_iUnion] at h
  obtain ⟨j,t,rfl⟩:=h
  exact norm_point.mp hx j t

lemma small_rep {d n:ℕ} (h:n < d) (a:forms (stdSimplex.{u}.obj ⦋n⦌) B d b):a=0:=by
  cases d with
  | zero=>omega
  | succ d =>
    exact Subtype.ext (nco_vanish (n+1) h (form_normal a))

lemma cone_cochains (B:Type) [AddCommGroup B] (d:ℕ):Cones (Rep.{u} B d false):=by
  let E:=Rep.{u} B d false
  let z:E ⟶ E:=classify (0:forms E B d false)
  have e:Nonempty (SSet.Homotopy (𝟙 E) z):=by
    simpa only [classify_recover] using path_forms (recover (𝟙 E)) (0:forms E B d false)
  refine ⟨z,z,e,path_forms _ _,?_⟩
  intro m x y
  apply Subtype.ext
  change back (yonedaEquiv.symm x) B d 0=back (yonedaEquiv.symm y) B d 0
  rw [map_zero,map_zero]
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {B D:Type} [AddCommGroup B] [AddCommGroup D]
    {n:ℕ} {b:Bool}

def changeCoeff (φ:B →+ D) (X:SSet.{u}) (n:ℕ):Co X B n →+ Co X D n where
  toFun x s:=φ (x s)
  map_zero':=by funext; exact map_zero _
  map_add' x y:=by funext; exact map_add _ _ _

lemma coeff_cob (φ:B →+ D) (x:Co X B n):
    cob X D n (changeCoeff φ X n x)=changeCoeff φ X (n+1) (cob X B n x):=by
  funext s
  change _=φ (cob X B n x s)
  rw [cob_point,cob_point,map_sum]
  exact Finset.sum_congr rfl fun i _=>(map_zsmul φ _ _).symm

lemma coeff_norm (φ:B →+ D) {x:Co X B n} (hx:x∈NCo X B n):
    changeCoeff φ X n x∈NCo X D n:=by
  cases n with
  | zero=>rw [NCo]; exact Submodule.mem_top
  | succ n =>
    rw [norm_point]
    intro j a
    change φ (x (X.σ j a))=0
    rw [norm_point.mp hx,map_zero]

def convertForm (φ:B →+ D) (x:forms X B n b):forms X D n b:=by
  refine ⟨changeCoeff φ X n x.val,?_⟩
  have h:=coeff_norm φ (form_normal x)
  cases b with
  | false=>exact h
  | true =>
    exact ⟨h,LinearMap.mem_ker.mpr (by rw [coeff_cob,form_closed,map_zero])⟩

lemma res_convert (φ:B →+ D) (f:X ⟶ Y) (x:forms Y B n b):
    res f (convertForm φ x)=convertForm φ (res f x):=Subtype.ext rfl

def changeRep (φ:B →+ D) (n:ℕ) (b:Bool):Rep.{u} B n b ⟶ Rep D n b where
  app m:=↾(fun a=>convertForm φ a)
  naturality _ _ _:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext rfl

lemma res_neg (f:X ⟶ Y) (x:forms Y B n b):res f (-x)=-res f x:=
  Subtype.ext rfl

lemma res_add (f:X ⟶ Y) (x y:forms Y B n b):res f (x+y)=res f x + res f y:=
  Subtype.ext rfl

lemma res_zero (f:X ⟶ Y):res f (0:forms Y B n b)=0:=Subtype.ext rfl
end Raw
namespace Raw
open SSet
variable {M N P:Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

def antipodes (M:Type*) [AddCommGroup M]:Setoid M where
  r a b:=a=b ∨ a=-b
  iseqv:=by
    constructor
    · exact fun a=>Or.inl rfl
    · rintro a b (h|h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h,neg_neg])
    · rintro a b c (h|h) (k|k)
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (by rw [h,k])
      · exact Or.inl (by rw [h,k,neg_neg])

abbrev Orb (M:Type*) [AddCommGroup M]:=Quotient (antipodes M)
def orbit (x:M):Orb M:=Quotient.mk _ x
lemma orbit_surj:Function.Surjective (orbit (M:=M)):=Quotient.mk_surjective
lemma orbit_eq (x y:M):orbit x=orbit y↔x=y ∨ x=-y:=
  ⟨Quotient.exact,fun h=>@Quotient.sound M (antipodes M) x y h⟩

def orbitMap (f:M → N) (h:∀ a, f (-a)=-f a):Orb M → Orb N:=
  Quotient.lift (fun x=>orbit (f x)) <| by
    rintro x y (e|e)
    · rw [e]
    · rw [e,h]; exact (orbit_eq _ _).mpr (Or.inr rfl)

def QuotK (B:Type) [AddCommGroup B]:SSet.{u} where
  obj n:=Orb ↥(forms (stdSimplex.{u}.obj n.unop) B 2 true)
  map f:=↾(orbitMap (res (stdSimplex.map f.unop)) (res_neg _))
  map_id n:=by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a,rfl⟩:=orbit_surj x
    change orbit (res (stdSimplex.map (𝟙 n.unop)) a)=orbit a
    have h:stdSimplex.{u}.map (𝟙 n.unop)=𝟙 _:=
      CategoryTheory.Functor.map_id stdSimplex _
    rw [h,res_id]
  map_comp {a b c} f g:=by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨t,rfl⟩:=orbit_surj x
    change orbit (res (stdSimplex.map (g.unop≫f.unop)) t)=_
    rw [stdSimplex.map_comp,res_comp]
    rfl

def quotientMap (B:Type) [AddCommGroup B]:Rep.{u} B 2 true ⟶ QuotK B where
  app n:=↾(orbit (M:=↥(forms (stdSimplex.obj n.unop) B 2 true)))
  naturality _ _ _:=by
    apply ConcreteCategory.hom_ext
    intro a
    rfl
variable {R:Type} [CommRing R] {X Y:SSet.{u}}

def squareForm (a:forms X R 2 true):forms X R 4 true:=multiply a a

lemma square_neg (a:forms X R 2 true):squareForm (-a)=squareForm a:=by
  apply Subtype.ext
  change product (-a.val) (-a.val)=product a.val a.val
  rw [product,map_neg,map_neg,neg_mul_neg]
  rfl

lemma square_res (f:X ⟶ Y) (a:forms Y R 2 true):
    squareForm (res f a)=res f (squareForm a):=
  Subtype.ext (product_back f a.val a.val).symm

def orbitSquare (X:SSet.{u}) (R:Type) [CommRing R]:
    Orb ↥(forms X R 2 true) → ↥(forms X R 4 true):=
  Quotient.lift squareForm fun _ _ h=>by
    rcases h with e|e
    · rw [e]
    rw [e,square_neg]

def squareMap (R:Type) [CommRing R]:QuotK.{u} R ⟶ Rep R 4 true where
  app n:=↾(orbitSquare (stdSimplex.obj n.unop) R)
  naturality {m n} f:=by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a,rfl⟩:=orbit_surj x
    exact square_res (stdSimplex.map f.unop) a
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {d:ℕ}

def fiber (f:X ⟶ Rep B (d+1) true):SSet.{u} where
  obj n:={p:X.obj n × (Rep.{u} B d false).obj n //
    f.app n p.1=(boundaryMap B d).app n p.2}
  map {m n} i:=↾(fun p=>⟨(X.map i p.val.1,(Rep B d false).map i p.val.2),by
    change f.app n (X.map i p.val.1)=(boundaryMap B d).app n ((Rep B d false).map i p.val.2)
    exact (ConcreteCategory.congr_hom (f.naturality i) p.val.1).trans
      ((congrArg (fun a=>(Rep B (d+1) true).map i a) p.property).trans
        (ConcreteCategory.congr_hom ((boundaryMap B d).naturality i) p.val.2).symm)⟩)
  map_id n:=by
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (X.map_id n) p.val.1)
      (ConcreteCategory.congr_hom ((Rep B d false).map_id n) p.val.2))
  map_comp {a b c} i j:=by
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (X.map_comp i j) p.val.1)
      (ConcreteCategory.congr_hom ((Rep B d false).map_comp i j) p.val.2))

def drop (f:X ⟶ Rep B (d+1) true):fiber f ⟶ X where
  app _:=↾(fun p=>p.val.1)
  naturality _ _ _:=rfl

def auxiliary (f:X ⟶ Rep B (d+1) true):fiber f ⟶ Rep B d false where
  app _:=↾(fun p=>p.val.2)
  naturality _ _ _:=rfl

lemma fiber_commutes (f:X ⟶ Rep B (d+1) true):
    drop f≫f=auxiliary f≫boundaryMap B d:=by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  exact fun x=>x.property

lemma drop_surj (f:X ⟶ Rep B (d+1) true) (n:ℕ):
    Function.Surjective ((drop f).app (op ⦋n⦌)):=by
  intro x
  obtain ⟨t,ht⟩:=boundaryMap_surj B d n (f.app _ x)
  exact ⟨⟨(x,t),ht.symm⟩,rfl⟩

lemma recover_comp {b:Bool} (g:X ⟶ Y) (f:Y ⟶ Rep B d b):
    recover (g≫f)=res g (recover f):=Subtype.ext rfl

lemma classify_diff (x:forms X B d false):
    classify (diffForms x)=classify x≫boundaryMap B d:=by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  exact res_diff (yonedaEquiv.symm a) x

lemma recover_diff (f:X ⟶ Rep B d false):
    recover (f≫boundaryMap B d)=diffForms (recover f):=by
  rw [← recover_classify (diffForms _),classify_diff,classify_recover]

lemma fiber_equation (f:X ⟶ Rep B (d+1) true):
    cob (fiber f) B d (read (auxiliary f))=back (drop f) B (d+1) (read f):=by
  have h:=congrArg recover (fiber_commutes f)
  rw [recover_comp (drop f),recover_diff] at h
  exact congrArg Subtype.val h.symm
end Raw
universe w z
namespace Model
variable {K:Type} [Field K]

lemma extend_linear {A B D:Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module K A] [Module K B] [Module K D] (f:A →ₗ[K] B) (g:A →ₗ[K] D)
    (hg:∀ a, f a=0 → g a=0):∃ h:B →ₗ[K] D, ∀ a, h (f a)=g a:=by
  obtain ⟨s,hs⟩:=f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨h,hh⟩:=(g.comp s).exists_extend
  refine ⟨h,fun a=>?_⟩
  have e:f (s (f.rangeRestrict a))=f a:=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict a))
  have he:=hg (s (f.rangeRestrict a)-a) (by rw [map_sub,e,sub_self])
  rw [map_sub,sub_eq_zero] at he
  exact (LinearMap.congr_fun hh (f.rangeRestrict a)).trans he

abbrev Layer (J:Type w) [Category.{z} J] (K:Type) [Field K]:=Jᵒᵖ ⥤ ModuleCat.{u} K
variable {J:Type w} [Category.{z} J]

abbrev At (F:Layer J K) (X:J):=F.obj (op X)

def Extend (S:J → Prop) (F:Layer.{u} J K):Prop:=
  ∀ {A B:Layer.{u} J K} (d:A ⟶ B) (p:A ⟶ F),
    (∀ X, S X → ∀ a:At A X, d.app _ a=0 → p.app _ a=0) →
      ∃ h:B ⟶ F, d≫h=p

def ExactAt (F:ℕ → Layer J K) (d:∀ n, F n ⟶ F (n+1)) (X:J):Prop:=
  (∀ a:At (F 0) X, (d 0).app _ a=0 → a=0) ∧
  ∀ n, ∀ a:At (F (n+1)) X, (d (n+1)).app _ a=0 →
    ∃ b:At (F n) X, (d n).app _ b=a
end Model
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]

lemma exact_global (S:J → Prop) (F:ℕ → Layer.{u} J K)
    (d:∀ n, F n ⟶ F (n+1)) (dd:∀ n, d n≫d (n+1)=0)
    (ext:∀ n, Extend S (F n)) (localExact:∀ X, S X → ExactAt F d X):
    ∀ X, ExactAt F d X:=by
  obtain ⟨s₀,h₀⟩:=ext 0 (d 0) (𝟙 _) (by
    intro X hX a ha
    exact (localExact X hX).1 a ha)
  have step (n:ℕ) (s:F (n+1) ⟶ F n)
      (hs:∀ X, ∀ a:At (F n) X, (d n).app _ (s.app _ ((d n).app _ a))=(d n).app _ a):
      ∃ t:F (n+2) ⟶ F (n+1), d (n+1)≫t=𝟙 _ - s≫d n:=by
    apply ext (n+1)
    intro X hX a ha
    obtain ⟨b,rfl⟩:=(localExact X hX).2 n a ha
    exact sub_eq_zero.mpr (hs X b).symm
  have h (n:ℕ):∃ s:F (n+1) ⟶ F n,
      ∀ X, ∀ a:At (F n) X, (d n).app _ (s.app _ ((d n).app _ a))=(d n).app _ a:=by
    induction n with
    | zero =>
      refine ⟨s₀,fun X a=>?_⟩
      exact congrArg (fun b=>(d 0).app (op X) b)
        (ConcreteCategory.congr_hom (congrArg (fun t=>t.app (op X)) h₀) a)
    | succ n ih =>
      obtain ⟨s,hs⟩:=ih
      obtain ⟨t,ht⟩:=step n s hs
      refine ⟨t,fun X a=>?_⟩
      have e:t.app _ ((d (n+1)).app _ a)=a - (d n).app _ (s.app _ a):=
        ConcreteCategory.congr_hom (congrArg (fun q=>q.app (op X)) ht) a
      have eq:(d (n+1)).app _ ((d n).app _ (s.app _ a))=0:=
        ConcreteCategory.congr_hom (congrArg (fun q=>q.app (op X)) (dd n)) (s.app _ a)
      rw [e,map_sub,eq,sub_zero]
  intro X
  constructor
  · intro a ha
    have e:s₀.app _ ((d 0).app _ a)=a:=
      ConcreteCategory.congr_hom (congrArg (fun t=>t.app (op X)) h₀) a
    rw [ha,map_zero] at e
    exact e.symm
  · intro n a ha
    obtain ⟨s,hs⟩:=h n
    obtain ⟨t,ht⟩:=step n s hs
    have e:t.app _ ((d (n+1)).app _ a)=a - (d n).app _ (s.app _ a):=
      ConcreteCategory.congr_hom (congrArg (fun q=>q.app (op X)) ht) a
    rw [ha,map_zero] at e
    exact ⟨s.app _ a,(sub_eq_zero.mp e.symm).symm⟩
end Model
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]
  {F G H:Layer.{u} J K} {S:J → Prop}

lemma Extend.retract (hF:Extend S F) (i:G ⟶ F) (r:F ⟶ G) (e:i≫r=𝟙 G):
    Extend S G:=by
  intro A B d p hp
  obtain ⟨t,ht⟩:=hF d (p≫i) (by
    intro X hX a ha
    change i.app (op X) (p.app (op X) a)=0
    rw [hp X hX a ha,map_zero])
  exact ⟨t≫r,by rw [← Category.assoc,ht,Category.assoc,e,Category.comp_id]⟩

lemma Extend.sum (hF:Extend S F) (hG:Extend S G)
    (f:H ⟶ F) (g:H ⟶ G) (i:F ⟶ H) (j:G ⟶ H)
    (e:f≫i + g≫j=𝟙 H):Extend S H:=by
  intro A B d p hp
  obtain ⟨t,ht⟩:=hF d (p≫f) (by
    intro X hX a ha
    change f.app (op X) (p.app (op X) a)=0
    rw [hp X hX a ha,map_zero])
  obtain ⟨s,hs⟩:=hG d (p≫g) (by
    intro X hX a ha
    change g.app (op X) (p.app (op X) a)=0
    rw [hp X hX a ha,map_zero])
  refine ⟨t≫i + s≫j,?_⟩
  rw [Preadditive.comp_add,← Category.assoc,← Category.assoc,ht,hs,
    Category.assoc,Category.assoc,← Preadditive.comp_add,e,Category.comp_id]

lemma represented {I:Type*} (P:I → J) (hP:∀ i, S (P i))
    (φ:∀ X, At F X ≃ₗ[K] (∀ i, (P i ⟶ X) → K))
    (nat:∀ {X Y} (f:X ⟶ Y) (a:At F Y) i (g:P i ⟶ X),
      φ X (F.map f.op a) i g=φ Y a i (g≫f)):
    Extend S F:=by
  intro A B d p hp
  let ev (i:I):At A (P i) →ₗ[K] K:=
    { toFun a:=φ (P i) (p.app _ a) i (𝟙 _)
      map_add' a b:=by rw [map_add,map_add];rfl
      map_smul' c a:=by rw [map_smul,map_smul];rfl }
  have hev (i:I) (a:At A (P i)) (ha:d.app _ a=0):ev i a=0:=by
    change φ (P i) (p.app _ a) i (𝟙 _)=0
    rw [hp _ (hP i) a ha,map_zero];rfl
  choose h hh using fun i=>extend_linear (d.app (op (P i))).hom (ev i) (hev i)
  let T (X:J):At B X →ₗ[K] (∀ i, (P i ⟶ X) → K):=
    { toFun a i f:=h i (B.map f.op a)
      map_add' a b:=by funext i f; simp only [map_add,Pi.add_apply]
      map_smul' c a:=by funext i f; simp only [map_smul,Pi.smul_apply,RingHom.id_apply] }
  let t:B ⟶ F:=
    { app X:=ModuleCat.ofHom ((φ X.unop).symm.toLinearMap.comp (T X.unop))
      naturality:=by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro a
        apply (φ Y.unop).injective
        funext i g
        change φ Y.unop ((φ Y.unop).symm (T Y.unop (B.map f a))) i g =
          φ Y.unop (F.map f.unop.op ((φ X.unop).symm (T X.unop a))) i g
        rw [LinearEquiv.apply_symm_apply,nat f.unop,LinearEquiv.apply_symm_apply]
        change h i (B.map g.op (B.map f a))=h i (B.map (g≫f.unop).op a)
        rw [op_comp,B.map_comp]
        rfl }
  refine ⟨t,?_⟩
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro a
  apply (φ X.unop).injective
  funext i f
  change φ X.unop ((φ X.unop).symm (T X.unop (d.app X a))) i f=φ X.unop (p.app X a) i f
  rw [LinearEquiv.apply_symm_apply]
  change h i (B.map f.op (d.app X a))=_
  have hd:=ConcreteCategory.congr_hom (d.naturality f.op) a
  have he:=ConcreteCategory.congr_hom (p.naturality f.op) a
  rw [ModuleCat.comp_apply,ModuleCat.comp_apply] at hd he
  rw [← hd]
  refine (hh i (A.map f.op a)).trans ?_
  change φ (P i) (p.app _ (A.map f.op a)) i (𝟙 _)=_
  rw [he,nat,Category.id_comp]
end Model
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]
  (F G:Layer.{u} J K)

abbrev pair:Layer.{u} J K where
  obj X:=ModuleCat.of K (F.obj X × G.obj X)
  map f:=ModuleCat.ofHom ((F.map f).hom.prodMap (G.map f).hom)
  map_id X:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (ConcreteCategory.congr_hom (F.map_id X) a.1)
      (ConcreteCategory.congr_hom (G.map_id X) a.2)
  map_comp f g:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (ConcreteCategory.congr_hom (F.map_comp f g) a.1)
      (ConcreteCategory.congr_hom (G.map_comp f g) a.2)

def left:pair F G ⟶ F where
  app _:=ModuleCat.ofHom (LinearMap.fst K _ _)
  naturality _ _ _:=by apply ConcreteCategory.hom_ext; intro a; rfl

def right:pair F G ⟶ G where
  app _:=ModuleCat.ofHom (LinearMap.snd K _ _)
  naturality _ _ _:=by apply ConcreteCategory.hom_ext; intro a; rfl

def putL:F ⟶ pair F G where
  app _:=ModuleCat.ofHom (LinearMap.inl K _ _)
  naturality X Y f:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext rfl (map_zero (G.map f).hom).symm

def putR:G ⟶ pair F G where
  app _:=ModuleCat.ofHom (LinearMap.inr K _ _)
  naturality X Y f:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (map_zero (F.map f).hom).symm rfl

lemma extend_pair {S:J → Prop} (hf:Extend S F) (hg:Extend S G):
    Extend S (pair F G):=by
  apply hf.sum hg (left F G) (right F G) (putL F G) (putR F G)
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro a
  exact Prod.ext (add_zero a.1) (zero_add a.2)
end Model
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]

structure Complex (J:Type w) [Category.{z} J] (K:Type) [Field K] where
  V:ℕ → Layer.{u} J K
  d:∀ n, V n ⟶ V (n+1)
  sq:∀ n, d n≫d (n+1)=0

structure Arrow (C D:Complex.{u} J K) where
  f:∀ n, C.V n ⟶ D.V n
  comm:∀ n, C.d n≫f (n+1)=f n≫D.d n
variable {C D:Complex.{u} J K}
namespace Arrow
variable (a:Arrow C D)

def terms (_a:Arrow C D):ℕ → Layer.{u} J K
  | 0=>C.V 0
  | n+1=>pair (C.V (n+1)) (D.V n)

def diff:∀ n, a.terms n ⟶ a.terms (n+1)
  | 0=>C.d 0≫putL _ _ + a.f 0≫putR _ _
  | n+1 =>
    left _ _≫C.d (n+1)≫putL _ _ +
      (left _ _≫a.f (n+1) - right _ _≫D.d n)≫putR _ _

lemma diff₀ (X:J) (x:At (C.V 0) X):
    (a.diff 0).app (op X) x=((C.d 0).app (op X) x,(a.f 0).app (op X) x):=
  Prod.ext (add_zero _) (zero_add _)

lemma diff₁ (n:ℕ) (X:J) (x:At (C.V (n+1)) X) (y:At (D.V n) X):
    (a.diff (n+1)).app (op X) (x,y)=((C.d (n+1)).app (op X) x,
      (a.f (n+1)).app (op X) x - (D.d n).app (op X) y):=
  Prod.ext (add_zero _) (zero_add _)

lemma diff_sq (n:ℕ):a.diff n≫a.diff (n+1)=0:=by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro p
  have e (i:ℕ) (x:At (C.V i) X.unop):
      (C.d (i+1)).app X ((C.d i).app X x)=0:=
    ConcreteCategory.congr_hom (congrArg (fun t=>t.app X) (C.sq i)) x
  have h (i:ℕ) (x:At (C.V i) X.unop):
      (a.f (i+1)).app X ((C.d i).app X x)=(D.d i).app X ((a.f i).app X x):=
    ConcreteCategory.congr_hom (congrArg (fun t=>t.app X) (a.comm i)) x
  change (a.diff (n+1)).app (op X.unop) ((a.diff n).app (op X.unop) p)=0
  cases n with
  | zero =>
    erw [a.diff₀ X.unop p,diff₁,e,h,sub_self]
    rfl
  | succ n =>
    change At (C.V (n+1)) X.unop × At (D.V n) X.unop at p
    obtain ⟨x,y⟩:=p
    have v:(D.d (n+1)).app X ((D.d n).app X y)=0:=
      ConcreteCategory.congr_hom (congrArg (fun t=>t.app X) (D.sq n)) y
    rw [diff₁,diff₁,e,h,map_sub,v,sub_zero,sub_self]
    rfl

def Quasi (X:J):Prop:=ExactAt a.terms a.diff X

lemma globalise (S:J → Prop) (hc:∀ n, Extend S (C.V n))
    (hd:∀ n, Extend S (D.V n)) (h:∀ X, S X → a.Quasi X):∀ X, a.Quasi X:=by
  apply exact_global S _ a.diff a.diff_sq _ h
  rintro (_|n)
  · exact hc 0
  · exact extend_pair _ _ (hc (n+1)) (hd n)
end Arrow
end Model
namespace Model
open SSet
variable {J:Type w} [Category.{z} J] (K:Type) [Field K]

abbrev co (Y:J ⥤ SSet.{u}) (n:ℕ):Layer.{u} J K where
  obj X:=ModuleCat.of K (Raw.Co (Y.obj X.unop) K n)
  map {X Z} f:=ModuleCat.ofHom {
    toFun a:=Raw.back (Y.map f.unop) K n a
    map_add' _ _:=rfl
    map_smul' _ _:=rfl }
  map_id X:=by
    apply ConcreteCategory.hom_ext
    intro a
    change Raw.back (Y.map (𝟙 X.unop)) K n a=a
    rw [Y.map_id,Raw.back_id]
  map_comp f g:=by
    apply ConcreteCategory.hom_ext
    intro a
    change Raw.back (Y.map (g.unop≫f.unop)) K n a=_
    rw [Y.map_comp]
    rfl

def cobLinear (T:SSet.{u}) (n:ℕ):Raw.Co T K n →ₗ[K] Raw.Co T K (n+1) where
  toFun:=Raw.cob T K n
  map_add':=map_add _
  map_smul' r x:=by
    funext a
    change Raw.cob T K n (r•x) a=r•Raw.cob T K n x a
    rw [Raw.cob_point,Raw.cob_point,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _=>smul_comm (Omega.eps i.val) r (x (T.δ i a))

def bdCo (Y:J ⥤ SSet.{u}) (n:ℕ):co K Y n ⟶ co K Y (n+1) where
  app X:=ModuleCat.ofHom (cobLinear K (Y.obj X.unop) n)
  naturality {X Z} f:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact (Raw.back_cob (Y.map f.unop) a).symm

abbrev coComplex (Y:J ⥤ SSet.{u}):Complex.{u} J K where
  V:=co K Y
  d:=bdCo K Y
  sq n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    exact Raw.cob_cob a
variable {S:J → Prop}

lemma co_extend {I:Type u} (Y:J ⥤ SSet.{u}) (n:ℕ)
    (P:I → J) (hP:∀ i, S (P i))
    (e:∀ X, (Σ i, P i ⟶ X) ≃ (Y.obj X) _⦋n⦌)
    (he:∀ {X Z} (f:X ⟶ Z) i (g:P i ⟶ X),
      (Y.map f).app _ (e X ⟨i,g⟩)=e Z ⟨i,g≫f⟩):
    Extend S (co K Y n):=by
  let φ (X:J):At (co K Y n) X ≃ₗ[K] (∀ i, (P i ⟶ X) → K):=
    { toFun x i f:=x (e X ⟨i,f⟩)
      invFun y a:=y ((e X).symm a).1 ((e X).symm a).2
      left_inv x:=by
        funext a
        change x (e X ((e X).symm a))=_
        rw [Equiv.apply_symm_apply]
      right_inv y:=by
        funext i f
        change y ((e X).symm (e X ⟨i,f⟩)).1 ((e X).symm (e X ⟨i,f⟩)).2=_
        rw [Equiv.symm_apply_apply]
      map_add' _ _:=rfl
      map_smul' _ _:=rfl }
  apply represented P hP φ
  intro X Z f a i g
  exact congrArg a (he f i g)
end Model
namespace Model
open SSet
variable {S:SSet.{u}} (K:Type) [Field K]

def standard (X:Over S):Prop:=
  ∃ n:ℕ, ∃ f:stdSimplex.obj ⦋n⦌ ⟶ S, X=Over.mk f

def model {n:ℕ} (x:S _⦋n⦌):=Over.mk (yonedaEquiv.symm x)

def coord {n:ℕ} {x:S _⦋n⦌} {X:Over S} (f:model x ⟶ X):X.left _⦋n⦌:=
  yonedaEquiv f.left

lemma coord_eq {n:ℕ} {x:S _⦋n⦌} {X:Over S} (f:model x ⟶ X):
    X.hom.app _ (coord f)=x:=by
  change yonedaEquiv (f.left≫X.hom)=x
  erw [Over.w f]
  exact yonedaEquiv.apply_symm_apply x

lemma coord_surj {n:ℕ} {x:S _⦋n⦌} {X:Over S} (a:X.left _⦋n⦌)
    (h:X.hom.app _ a=x):∃ f:model x ⟶ X, coord f=a:=by
  refine ⟨Over.homMk (yonedaEquiv.symm a) ?_,yonedaEquiv.apply_symm_apply a⟩
  apply yonedaEquiv.injective
  erw [yonedaEquiv_comp,Equiv.apply_symm_apply,h]
  exact (yonedaEquiv.apply_symm_apply x).symm

lemma over_extend {I:Type u} (Y:Over S ⥤ SSet.{u}) (n:ℕ) (p:I → S _⦋n⦌)
    (ι:∀ X, (Y.obj X) _⦋n⦌ → I)
    (π:∀ X, (Y.obj X) _⦋n⦌ → X.left _⦋n⦌)
    (eqn:∀ X a, X.hom.app _ (π X a)=p (ι X a))
    (inj:∀ X a b, ι X a=ι X b → π X a=π X b → a=b)
    (sur:∀ X i a, X.hom.app _ a=p i → ∃ b, ι X b=i∧π X b=a)
    (nat₁:∀ {X Z} (f:X ⟶ Z) a, ι Z ((Y.map f).app _ a)=ι X a)
    (nat₂:∀ {X Z} (f:X ⟶ Z) a, π Z ((Y.map f).app _ a)=f.left.app _ (π X a)):
    Extend standard (co K Y n):=by
  let P (i:I):=model (p i)
  choose lift hl using fun (X:Over S) (i:I) (f:P i ⟶ X)=>sur X i (coord f) (coord_eq f)
  let L (X:Over S) (s:Σ i, P i ⟶ X):=lift X s.1 s.2
  have hL (X:Over S):Function.Bijective (L X):=by
    constructor
    · rintro ⟨i,f⟩ ⟨j,g⟩ h
      change lift X i f=lift X j g at h
      have he:=congrArg (ι X) h
      rw [(hl X i f).1,(hl X j g).1] at he
      subst j
      have e:=congrArg (π X) h
      rw [(hl X i f).2,(hl X i g).2] at e
      have hfg:f=g:=Over.OverMorphism.ext (yonedaEquiv.injective e)
      rw [hfg]
    · intro a
      obtain ⟨f,hf⟩:=coord_surj (π X a) (eqn X a)
      exact ⟨⟨ι X a,f⟩, inj _ _ _ (hl X _ f).1 ((hl X _ f).2.trans hf)⟩
  apply co_extend K Y n P (fun i=>⟨n,_,rfl⟩) (fun X=>Equiv.ofBijective (L X) (hL X))
  intro X Z f i g
  change (Y.map f).app _ (lift X i g)=lift Z i (g≫f)
  apply inj
  · rw [nat₁,(hl X i g).1,(hl Z i _).1]
  · rw [nat₂,(hl X i g).2,(hl Z i _).2]
    rfl

abbrev underlying (S:SSet.{u}):Over S ⥤ SSet.{u} where
  obj X:=X.left
  map f:=f.left
  map_id _:=rfl
  map_comp _ _:=rfl

lemma base_extend (S:SSet.{u}) (n:ℕ):
    Extend standard (co K (underlying S) n):=by
  apply over_extend K (underlying S) n (id:S _⦋n⦌ → S _⦋n⦌)
    (fun X a=>X.hom.app _ a) (fun _ a=>a)
  · exact fun _ _=>rfl
  · exact fun _ _ _ _ h=>h
  · exact fun _ _ a h=>⟨a,h,rfl⟩
  · exact fun {X Z} f a=>ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) _) a
  · exact fun _ _=>rfl
end Model
namespace Model
open SSet MonoidalCategory CartesianMonoidalCategory
variable (K:Type) [Field K] (S Z:SSet.{u})

def times:Over S ⥤ SSet.{u} where
  obj X:=X.left⊗Z
  map f:=f.left ▷ Z
  map_id X:=by apply NatTrans.ext; funext n;apply ConcreteCategory.hom_ext;intro a;rfl
  map_comp f g:=by apply NatTrans.ext; funext n;apply ConcreteCategory.hom_ext;intro a;rfl

lemma times_extend (n:ℕ):Extend standard (co K (times S Z) n):=by
  apply over_extend K (times S Z) n (Prod.fst:S _⦋n⦌ × Z _⦋n⦌ → S _⦋n⦌)
    (fun X a=>(X.hom.app _ a.1,a.2)) (fun _ a=>a.1)
  · exact fun _ _=>rfl
  · exact fun X a b h₁ h₂=>Prod.ext h₂ (congrArg (fun p:S _⦋n⦌ × Z _⦋n⦌=>p.2) h₁)
  · exact fun X i a h=>⟨(a,i.2),Prod.ext h rfl,rfl⟩
  · exact fun {X T} f a=>Prod.ext (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Over.w f) _) a.1) rfl
  · exact fun _ _=>rfl
end Model
namespace Model
open SSet
variable {S:SSet.{u}} {B:Type} [AddCommGroup B] {d:ℕ}
  (K:Type) [Field K] (f:S ⟶ Raw.Rep B (d+1) true)

lemma over_w {X Z:Over S} (g:X ⟶ Z) {n} (a:X.left.obj n):
    Z.hom.app n (g.left.app n a)=X.hom.app n a:=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) _) a

def liftOver {X Z:Over S} (g:X ⟶ Z):
    Raw.fiber (X.hom≫f) ⟶ Raw.fiber (Z.hom≫f) where
  app n:=↾(fun a=>⟨(g.left.app n a.val.1,a.val.2),
    (congrArg (fun x=>f.app _ x) (over_w g a.val.1)).trans a.property⟩)
  naturality X' Z' i:=by
    apply ConcreteCategory.hom_ext
    intro a
    change (Raw.fiber (X.hom≫f)).obj X' at a
    have he:g.left.app Z' (X.left.map i a.val.1)=Z.left.map i (g.left.app X' a.val.1):=
      ConcreteCategory.congr_hom (g.left.naturality i) a.val.1
    exact Subtype.ext (Prod.ext he rfl)

def total:Over S ⥤ SSet.{u} where
  obj X:=Raw.fiber (X.hom≫f)
  map:=liftOver f
  map_id X:=by apply NatTrans.ext; funext n;apply ConcreteCategory.hom_ext;intro a;rfl
  map_comp g h:=by apply NatTrans.ext; funext n;apply ConcreteCategory.hom_ext;intro a;rfl

lemma total_extend (n:ℕ):Extend standard (co K (total f) n):=by
  apply over_extend K (total f) n (fun i:(Raw.fiber f) _⦋n⦌=>i.val.1)
    (fun X a=>⟨(X.hom.app _ a.val.1,a.val.2),a.property⟩) (fun _ a=>a.val.1)
  · exact fun _ _=>rfl
  · exact fun X a b h₁ h₂=>Subtype.ext (Prod.ext h₂
      (congrArg (fun a:(Raw.fiber f) _⦋n⦌=>a.val.2) h₁))
  · exact fun X i a h=>⟨⟨(a,i.val.2),
      (congrArg (fun x=>f.app _ x) h).trans i.property⟩,Subtype.ext (Prod.ext h rfl),rfl⟩
  · exact fun {X T} g a=>Subtype.ext (Prod.ext (over_w g a.val.1) rfl)
  · exact fun _ _=>rfl
end Model
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]
namespace Complex
variable (C:Complex.{u} J K) (X:J)
abbrev VAt (n:ℕ):=At (C.V n) X
abbrev δ (n:ℕ):VAt C X n →ₗ[K] VAt C X (n+1):=((C.d n).app (op X)).hom

def B:∀ n, C.VAt X n → Prop
  | 0, x=>x=0
  | n+1, x=>∃ y, δ C X n y=x

lemma zeroB (n:ℕ):C.B X n 0:=by
  cases n with
  | zero=>exact rfl
  | succ n=>exact ⟨0,map_zero _⟩

lemma sq_apply (n:ℕ) (x:C.VAt X n):C.δ X (n+1) (C.δ X n x)=0:=
  ConcreteCategory.congr_hom (NatTrans.congr_app (C.sq n) (op X)) x
end Complex
namespace Arrow
variable {C D:Complex.{u} J K} (a:Arrow C D) (X:J)

abbrev send (n:ℕ):C.VAt X n →ₗ[K] D.VAt X n:=((a.f n).app (op X)).hom

lemma comm_apply (n:ℕ) (x:C.VAt X n):
    a.send X (n+1) (C.δ X n x)=D.δ X n (a.send X n x):=
  ConcreteCategory.congr_hom (NatTrans.congr_app (a.comm n) (op X)) x

def Reflect:Prop:=∀ n (x:C.VAt X n), C.δ X n x=0 →
  D.B X n (a.send X n x) → C.B X n x

def Cover:Prop:=∀ n (y:D.VAt X n), D.δ X n y=0 →
  ∃ x, C.δ X n x=0∧D.B X n (a.send X n x - y)

lemma switch_sub {V:Type*} [AddCommGroup V] {a b c:V} (h:a - b=c):a - c=b:=by rw [← h]; abel

lemma reflect (h:a.Quasi X):a.Reflect X:=by
  rintro (_|n) x hx he
  · apply h.1
    rw [diff₀]
    exact Prod.ext hx he
  · obtain ⟨y,hy⟩:=he
    have hz:(a.diff (n+1)).app (op X) (x,y)=0:=by
      rw [diff₁]
      exact Prod.ext hx (sub_eq_zero.mpr hy.symm)
    obtain ⟨b,hb⟩:=h.2 n (x,y) hz
    change ∃ t, C.δ X n t=x
    cases n with
    | zero =>
      erw [a.diff₀ X b] at hb
      exact ⟨b,congrArg Prod.fst hb⟩
    | succ n =>
      change C.VAt X (n+1) × D.VAt X n at b
      obtain ⟨t,r⟩:=b
      rw [diff₁] at hb
      exact ⟨t,congrArg Prod.fst hb⟩

lemma cover (h:a.Quasi X):a.Cover X:=by
  intro n y hy
  have hz:(a.diff (n+1)).app (op X) (0,y)=0:=by
    rw [diff₁]
    exact Prod.ext (map_zero (C.δ X _)) (show a.send X _ 0 - D.δ X _ y=0 by
      rw [map_zero,hy,sub_self])
  obtain ⟨b,hb⟩:=h.2 n (0,y) hz
  cases n with
  | zero =>
    erw [a.diff₀ X b] at hb
    exact ⟨b,congrArg Prod.fst hb,sub_eq_zero.mpr (congrArg Prod.snd hb)⟩
  | succ n =>
    change C.VAt X (n+1) × D.VAt X n at b
    obtain ⟨t,r⟩:=b
    rw [diff₁] at hb
    exact ⟨t,congrArg Prod.fst hb,r,(switch_sub (congrArg Prod.snd hb)).symm⟩

lemma of_both (hi:a.Reflect X) (hs:a.Cover X):a.Quasi X:=by
  constructor
  · intro x hx
    erw [a.diff₀ X x] at hx
    exact hi 0 x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  · intro n v hv
    change C.VAt X (n+1) × D.VAt X n at v
    obtain ⟨x,y⟩:=v
    rw [diff₁] at hv
    have hx:C.δ X _ x=0:=congrArg Prod.fst hv
    have he:a.send X _ x=D.δ X _ y:=sub_eq_zero.mp (congrArg Prod.snd hv)
    obtain ⟨t,ht⟩:=hi (n+1) x hx ⟨y,he.symm⟩
    obtain ⟨r,hr,hr'⟩:=hs n (y - a.send X n t) (by
      rw [map_sub,← comm_apply,ht,he,sub_self])
    have e:C.δ X n (r+t)=x:=by rw [map_add,hr,ht,zero_add]
    rw [show a.send X n r - (y - a.send X n t)=a.send X n (r+t) - y by rw [map_add]; abel] at hr'
    cases n with
    | zero =>
      refine ⟨r+t,?_⟩
      rw [diff₀]
      exact Prod.ext e (sub_eq_zero.mp hr')
    | succ n =>
      obtain ⟨s,hs⟩:=hr'
      refine ⟨(r+t,s),?_⟩
      rw [diff₁]
      exact Prod.ext e (switch_sub hs.symm)
end Arrow
end Model
namespace Raw
open Finset
open Omega (seg eps)
variable {X Y:SSet.{u}} {K:Type} [Field K] {p q n:ℕ}

def mul (n:ℕ) (x:Co X K p) (y:Co X K q):Co X K n:=
  pull (C:=X) (B:=K) (seg n 0 p) x * pull (C:=X) (B:=K) (seg n p q) y

lemma mul_eq (x:Co X K p) (y:Co X K q):mul (p+q) x y=product x y:=rfl

lemma mul_bd (e:p+q=n) (x:Co X K p) (y:Co X K q):
    cob X K n (mul n x y) =
      mul (n+1) (cob X K p x) y + eps p•mul (n+1) x (cob X K q y):=by
  have h:=piece_bd (pureCo p x) (pureCo q y) n p (by omega)
  rw [← cob_apply] at h
  unfold piece at h
  rw [show n-p=q by omega, show n+1-(p+1)=q by omega,show n+1-p=q+1 by omega,
    bd_at,bd_at,sign,pure_eq,pure_eq,map_zsmul,smul_mul_assoc] at h
  exact h

lemma mul_back (f:X ⟶ Y) (x:Co Y K p) (y:Co Y K q):
    back f K n (mul n x y)=mul n (back f K p x) (back f K q y):=by
  unfold mul
  rw [show ∀ a b:Co Y K n, back f K n (a*b)=back f K n a * back f K n b from
    fun _ _=>rfl,back_pull,back_pull]

lemma mul_addL (n:ℕ) (x x':Co X K p) (y:Co X K q):
    mul n (x+x') y=mul n x y + mul n x' y:=by rw [mul,mul,mul,map_add,add_mul]

lemma mul_addR (n:ℕ) (x:Co X K p) (y y':Co X K q):
    mul n x (y+y')=mul n x y + mul n x y':=by rw [mul,mul,mul,map_add,mul_add]

lemma mul_zL (n:ℕ) (y:Co X K q):mul n (0:Co X K p) y=0:=by
  rw [mul,map_zero,zero_mul]

lemma mul_zR (n:ℕ) (x:Co X K p):mul n x (0:Co X K q)=0:=by
  rw [mul,map_zero,mul_zero]

lemma mul_sL (n:ℕ) (a:K) (x:Co X K p) (y:Co X K q):
    mul n (a•x) y=a•mul n x y:=by
  funext t
  exact mul_assoc a _ _

lemma mul_sR (n:ℕ) (a:K) (x:Co X K p) (y:Co X K q):
    mul n x (a•y)=a•mul n x y:=by
  funext t
  exact mul_left_comm _ a _

lemma mul_scale (n:ℕ) (a:ℤ) (x:Co X K p) (y:Co X K q):
    mul n (a•x) y=a•mul n x y:=by
  rw [mul,mul,map_zsmul,smul_mul_assoc]

lemma mul_oneL (y:Co X K q):mul q (1:Co X K 0) y=y:=by
  unfold mul
  rw [show pull (C:=X) (B:=K) (seg q 0 0) (1:Co X K 0)=1 from rfl,
    one_mul,Omega.seg_id,pull_id]

lemma mul_oneR (y:Co X K q):mul q y (1:Co X K 0)=y:=by
  unfold mul
  rw [show pull (C:=X) (B:=K) (seg q q 0) (1:Co X K 0)=1 from rfl,
    mul_one,Omega.seg_id,pull_id]

lemma mul_assoc' {r l m:ℕ} (ha:p+q=l) (hb:q+r=m) (_hc:l+r=n)
    (x:Co X K p) (y:Co X K q) (z:Co X K r):
    mul n (mul l x y) z=mul n x (mul m y z):=by
  unfold mul
  rw [pull_mul,pull_mul,seg_seg _ _ (by omega),seg_seg _ _ (by omega),
    seg_seg _ _ (by omega),seg_seg _ _ (by omega),Nat.zero_add,Nat.zero_add,Nat.add_zero,
    ← ha,mul_assoc]
end Raw
namespace Raw
variable {X:SSet.{u}} {K:Type} [Field K] {p q:ℕ}
lemma mul_subL (n:ℕ) (x x':Co X K p) (y:Co X K q):
    mul n (x-x') y=mul n x y - mul n x' y:=by rw [mul,mul,mul,map_sub,sub_mul]

lemma mul_subR (n:ℕ) (x:Co X K p) (y y':Co X K q):
    mul n x (y-y')=mul n x y - mul n x y':=by rw [mul,mul,mul,map_sub,mul_sub]
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {K:Type} [Field K] {n p q:ℕ}

def bounds (X:SSet.{u}) (K:Type) [Field K]:∀ n, Submodule K (Co X K n)
  | 0=>⊥
  | n+1=>LinearMap.range (Model.cobLinear K X n)

lemma bound0 (x:Co X K 0):x∈bounds X K 0↔x=0:=by
  rw [bounds,Submodule.mem_bot]

lemma boundS (x:Co X K (n+1)):
    x∈bounds X K (n+1)↔∃ y, cob X K n y=x:=Iff.rfl

lemma bound_model {J:Type w} [Category.{z} J] (Y:J ⥤ SSet.{u})
    (A:J) (x:Co (Y.obj A) K n):
    (Model.coComplex K Y).B A n x↔x∈bounds (Y.obj A) K n:=by
  cases n with
  | zero=>exact (bound0 _).symm
  | succ n=>exact Iff.rfl

lemma bound_closed {x:Co X K n} (hx:x∈bounds X K n):cob X K n x=0:=by
  cases n with
  | zero=>rw [(bound0 _).mp hx,map_zero]
  | succ n =>
    obtain ⟨y,rfl⟩:=(boundS _).mp hx
    exact cob_cob y

lemma bound_cob (x:Co X K n):cob X K n x∈bounds X K (n+1):=
  (boundS _).mpr ⟨x,rfl⟩

lemma bound_back (f:X ⟶ Y) {x:Co Y K n} (hx:x∈bounds Y K n):
    back f K n x∈bounds X K n:=by
  cases n with
  | zero=>rw [(bound0 _).mp hx,map_zero]; exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,rfl⟩:=(boundS _).mp hx
    rw [back_cob]
    exact bound_cob _

lemma bound_mulL {x:Co X K p} {y:Co X K q} (e:p+q=n)
    (hx:x∈bounds X K p) (hy:cob X K q y=0):
    mul n x y∈bounds X K n:=by
  cases p with
  | zero=>rw [(bound0 _).mp hx,mul_zL];exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨t,rfl⟩:=(boundS _).mp hx
    obtain ⟨m,rfl⟩:∃ m, n=m+1:=⟨n-1,by omega⟩
    refine (boundS _).mpr ⟨mul m t y,?_⟩
    rw [mul_bd (show p+q=m by omega),hy,mul_zR,smul_zero,add_zero]

lemma bound_mulR {x:Co X K p} {y:Co X K q} (e:p+q=n)
    (hx:cob X K p x=0) (hy:y∈bounds X K q):
    mul n x y∈bounds X K n:=by
  cases q with
  | zero=>rw [(bound0 _).mp hy,mul_zR];exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨t,rfl⟩:=(boundS _).mp hy
    obtain ⟨m,rfl⟩:∃ m, n=m+1:=⟨n-1,by omega⟩
    refine (boundS _).mpr ⟨Omega.eps p•mul m x t,?_⟩
    rw [map_zsmul,mul_bd (show p+q=m by omega),hx,mul_zL,zero_add,
      smul_smul,Omega.eps_sq,one_smul]

lemma field_scalar (r:K) (x:Co X K n):
    cob X K n (r•x)=r•cob X K n x:=map_smul (Model.cobLinear K X n) r x

lemma const_closed (r:K):cob X K 0 (fun _=>r)=0:=by
  funext t
  rw [cob_point,Fin.sum_univ_two]
  change (1:ℤ)•r + (-1:ℤ)•r=0
  simp

def Acyclic (X:SSet.{u}) (K:Type) [Field K]:Prop:=
  (∀ a:Co X K 0, cob X K 0 a=0 → ∃ c:K, a=fun _=>c) ∧
  ∀ n (x:Co X K (n+1)), cob X K (n+1) x=0 → x∈bounds X K (n+1)
end Raw
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]
    (C:Complex.{u} J K)

abbrev Block (X:J) (r n:ℕ):=∀ p:ℕ, PLift (p+r=n) → C.VAt X p

abbrev delay (r n:ℕ):Layer.{u} J K where
  obj X:=ModuleCat.of K (Block C X.unop r n)
  map f:=ModuleCat.ofHom {
    toFun a p e:=(C.V p).map f (a p e)
    map_add' a b:=by funext p e; exact map_add ((C.V p).map f).hom _ _
    map_smul' c a:=by funext p e; exact map_smul ((C.V p).map f).hom _ _ }
  map_id X:=by
    apply ConcreteCategory.hom_ext
    intro a
    funext p e
    exact ConcreteCategory.congr_hom ((C.V p).map_id X) (a p e)
  map_comp f g:=by
    apply ConcreteCategory.hom_ext
    intro a
    funext p e
    exact ConcreteCategory.congr_hom ((C.V p).map_comp f g) (a p e)
variable {C} {X:J} {p r n:ℕ}

def pack (e:p+r=n) (x:C.VAt X p):Block C X r n:=fun i h =>
  (show p=i by have:=h.down; omega) ▸ x

lemma pack_at (e:p+r=n) (x:C.VAt X p):pack e x p ⟨e⟩=x:=rfl

lemma block_ext (e:p+r=n) {a b:Block C X r n} (h:a p ⟨e⟩=b p ⟨e⟩):a=b:=by
  funext i t
  have:i=p:=by have:=t.down; omega
  subst i
  exact h

lemma block_void (e:n < r) (a:Block C X r n):a=0:=by
  funext i t
  have:=t.down; omega

lemma pack_id (e:p+r=n) (a:Block C X r n):pack e (a p ⟨e⟩)=a:=
  block_ext e (pack_at _ _)

def putBlock (C:Complex.{u} J K) (e:p+r=n):C.V p ⟶ delay C r n where
  app X:=ModuleCat.ofHom {
    toFun:=pack (C:=C) (X:=X.unop) e
    map_add' _ _:=block_ext e rfl
    map_smul' _ _:=block_ext e rfl }
  naturality X Y f:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact block_ext e rfl

def getBlock (C:Complex.{u} J K) (e:p+r=n):delay C r n ⟶ C.V p where
  app X:=ModuleCat.ofHom {
    toFun a:=a p ⟨e⟩
    map_add' _ _:=rfl
    map_smul' _ _:=rfl }
  naturality X Y f:=by apply ConcreteCategory.hom_ext; intro a; rfl

lemma extend_delay {S:J → Prop} (h:∀ n, Extend S (C.V n)) (r n:ℕ):
    Extend S (delay C r n):=by
  intro A B
  by_cases he:n < r
  · intro d f _
    refine ⟨0,?_⟩
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    exact (block_void (C:=C) (X:=X.unop) he (f.app X a)).symm
  let e:n-r+r=n:=by omega
  apply Extend.retract (h (n-r)) (getBlock C e) (putBlock C e)
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro a
  exact pack_id (C:=C) (X:=X.unop) e a

def blockD (a:Block C X r n):Block C X r (n+1)
  | 0, _=>0
  | p+1, h=>C.δ X p (a p ⟨by have:=h.down; omega⟩)

def delayD (C:Complex.{u} J K) (r n:ℕ):delay C r n ⟶ delay C r (n+1) where
  app X:=ModuleCat.ofHom {
    toFun:=blockD (C:=C) (X:=X.unop)
    map_add' a b:=by
      funext p e
      cases p with
      | zero=>exact (add_zero _).symm
      | succ p=>exact map_add (C.δ X.unop p) _ _
    map_smul' c a:=by
      funext p e
      cases p with
      | zero=>exact (smul_zero c).symm
      | succ p=>exact map_smul (C.δ X.unop p) _ _ }
  naturality X Y f:=by
    apply ConcreteCategory.hom_ext
    intro a
    funext p e
    cases p with
    | zero=>exact (map_zero ((C.V 0).map f).hom).symm
    | succ p=>exact ConcreteCategory.congr_hom ((C.d p).naturality f) _

abbrev delayed (C:Complex.{u} J K) (r:ℕ):Complex.{u} J K where
  V:=delay C r
  d:=delayD C r
  sq n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    funext p e
    match p with
    | 0=>rfl
    | 1=>exact map_zero (C.δ X.unop 0)
    | p+2=>exact C.sq_apply X.unop p (a p ⟨by have:=e.down; omega⟩)
end Model
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]

structure Couple (C E:Complex.{u} J K) where
  t:∀ n, E.V n ⟶ C.V (n+1)
  cycle:∀ n, t n≫C.d (n+1) + E.d n≫t (n+1)=0
namespace Couple
variable {C E D:Complex.{u} J K} (w:Couple C E)

def diff (n:ℕ):pair (C.V n) (E.V n) ⟶ pair (C.V (n+1)) (E.V (n+1)):=
  (left _ _≫C.d n + right _ _≫w.t n)≫putL _ _ + right _ _≫E.d n≫putR _ _

abbrev tau (X:J) (n:ℕ):=((w.t n).app (op X)).hom

lemma diff_at (X:J) (n:ℕ) (x:C.VAt X n) (y:E.VAt X n):
    (w.diff n).app (op X) (x,y)=(C.δ X n x + w.tau X n y,E.δ X n y):=
  Prod.ext (add_zero _) (zero_add _)

def source:Complex.{u} J K where
  V n:=pair (C.V n) (E.V n)
  d:=w.diff
  sq n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    change C.VAt X.unop n × E.VAt X.unop n at a
    obtain ⟨x,y⟩:=a
    have he:C.δ X.unop (n+1) (w.tau X.unop n y) + w.tau X.unop (n+1) (E.δ X.unop n y)=0:=
      ConcreteCategory.congr_hom (NatTrans.congr_app (w.cycle n) X) y
    change (w.diff (n+1)).app (op X.unop) ((w.diff n).app (op X.unop) (x,y))=0
    rw [diff_at,diff_at,map_add,C.sq_apply,zero_add,he,E.sq_apply]
    rfl

lemma source_extend {S:J → Prop} (hc:∀ n, Extend S (C.V n))
    (he:∀ n, Extend S (E.V n)) (n:ℕ):Extend S (w.source.V n):=
  extend_pair _ _ (hc n) (he n)

def combine (f:Arrow C D) (g:∀ n, E.V n ⟶ D.V n)
    (h:∀ n, w.t n≫f.f (n+1) + E.d n≫g (n+1)=g n≫D.d n):
    Arrow w.source D where
  f n:=left _ _≫f.f n + right _ _≫g n
  comm n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    change C.VAt X.unop n × E.VAt X.unop n at a
    obtain ⟨x,y⟩:=a
    let G (n:ℕ):=((g n).app X).hom
    have he:f.send X.unop (n+1) (w.tau X.unop n y) + G (n+1) (E.δ X.unop n y) =
        D.δ X.unop n (G n y):=
      ConcreteCategory.congr_hom (NatTrans.congr_app (h n) X) y
    change f.send X.unop (n+1) ((w.diff n).app (op X.unop) (x,y)).1 +
      G (n+1) ((w.diff n).app (op X.unop) (x,y)).2 =
      D.δ X.unop n (f.send X.unop n x + G n y)
    rw [diff_at]
    dsimp only
    rw [map_add,add_assoc,he,f.comm_apply,map_add]
end Couple
end Model
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]
    {C:Complex.{u} J K} {F:Layer.{u} J K} {X:J} {p r n:ℕ}

def onBlock (f:∀ p, p+r=n → (C.V p ⟶ F)):delay C r n ⟶ F:=
  if h:r ≤ n then
    getBlock C (show n-r+r=n by omega)≫f (n-r) (by omega)
  else 0

lemma onBlock_at (f:∀ p, p+r=n → (C.V p ⟶ F))
    (e:p+r=n) (x:Block C X r n):
    (onBlock f).app (op X) x=(f p e).app (op X) (x p ⟨e⟩):=by
  rw [onBlock,dif_pos (show r ≤ n by omega)]
  have h:n-r=p:=by omega
  subst p
  rfl

lemma blockD_val (e:p+r=n) (x:Block C X r n):
    blockD x (p+1) ⟨by omega⟩=C.δ X p (x p ⟨e⟩):=rfl

lemma delayB (a:Block C X r n) (e:p+r=n):
    (delayed C r).B X n a↔C.B X p (a p ⟨e⟩):=by
  cases p with
  | zero =>
    cases n with
    | zero =>
      exact ⟨fun h=>congrArg (fun b:Block C X r 0=>b 0 ⟨e⟩) h,fun h=>block_ext e h⟩
    | succ n =>
      constructor
      · rintro ⟨b,hb⟩
        exact (congrArg (fun c:Block C X r (n+1)=>c 0 ⟨e⟩) hb).symm
      · intro h
        exact ⟨0,block_ext e (Eq.symm h)⟩
  | succ p =>
    obtain ⟨n,rfl⟩:∃ k, n=k+1:=⟨n-1,by omega⟩
    have he:p+r=n:=by omega
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b p ⟨he⟩,congrArg (fun c:Block C X r (n+1)=>c (p+1) ⟨e⟩) hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨pack he b,block_ext e hb⟩
end Model
namespace Model
open SSet Raw
variable {S:SSet.{u}} {K:Type} [Field K]

abbrev base (K:Type) [Field K] (S:SSet.{u}):=coComplex K (underlying S)

structure Data (K:Type) [Field K] (S:SSet.{u}) (r:ℕ) where
  Y:Over S ⥤ SSet.{u}
  π:Y ⟶ underlying S
  u:Co S K (r+1)
  t:∀ X, Co (Y.obj X) K r
  du:cob S K (r+1) u=0
  dt:∀ X, cob (Y.obj X) K r (t X)=back (π.app X) K (r+1) (back X.hom K (r+1) u)
  nat:∀ {X Z} (f:X ⟶ Z), back (Y.map f) K r (t Z)=t X
namespace Data
variable {r:ℕ} (W:Data K S r)

abbrev D:=coComplex K W.Y
abbrev U (X:Over S):=back X.hom K (r+1) W.u
abbrev P (X:Over S) (n:ℕ):=back (W.π.app X) K n

lemma dU (X:Over S):cob X.left K (r+1) (W.U X)=0:=by
  rw [U,← back_cob,W.du,map_zero]

lemma P_nat {X Z:Over S} (f:X ⟶ Z) (n:ℕ) (x:Co Z.left K n):
    W.P X n (back f.left K n x)=back (W.Y.map f) K n (W.P Z n x):=by
  change back (W.π.app X≫(underlying S).map f) K n x =
    back (W.Y.map f≫W.π.app Z) K n x
  rw [W.π.naturality]

def proj:Arrow (base K S) W.D where
  f n:={
    app X:=ModuleCat.ofHom {
      toFun:=W.P X.unop n
      map_add' _ _:=rfl
      map_smul' _ _:=rfl }
    naturality X Z f:=by
      apply ConcreteCategory.hom_ext
      intro a
      exact W.P_nat f.unop n a }
  comm n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    exact back_cob (W.π.app X.unop) a

def trans (n p:ℕ):(base K S).V p ⟶ (base K S).V (n+1) where
  app X:=ModuleCat.ofHom {
    toFun:=fun (x:Co X.unop.left K p)=>Omega.eps p•Raw.mul (n+1) x (W.U X.unop)
    map_add' _ _:=by erw [mul_addL,smul_add]
    map_smul' c a:=by erw [mul_sL,smul_comm];rfl }
  naturality X Z f:=by
    apply ConcreteCategory.hom_ext
    intro a
    change Omega.eps p•Raw.mul (n+1) (back f.unop.left K p a) (W.U Z.unop) =
      back f.unop.left K (n+1) (Omega.eps p•Raw.mul (n+1) a (W.U X.unop))
    erw [map_zsmul,mul_back,U,U,← back_comp,Over.w]

def aux (n p:ℕ):(base K S).V p ⟶ W.D.V n where
  app X:=ModuleCat.ofHom {
    toFun:=fun (x:Co X.unop.left K p)=>Raw.mul n (W.P X.unop p x) (W.t X.unop)
    map_add' _ _:=by rw [map_add,mul_addL]
    map_smul' c x:=by
      change Raw.mul n (c•W.P X.unop p x) (W.t X.unop)=c•_
      rw [mul_sL] }
  naturality X Z f:=by
    apply ConcreteCategory.hom_ext
    intro a
    change Raw.mul n (W.P Z.unop p (back f.unop.left K p a)) (W.t Z.unop) =
      back (W.Y.map f.unop) K n (Raw.mul n (W.P X.unop p a) (W.t X.unop))
    erw [mul_back,W.nat,W.P_nat]
end Data
end Model
namespace Model.Data
open SSet Raw Omega
variable {S:SSet.{u}} {K:Type} [Field K] {r:ℕ} (W:Data K S r)

lemma agree0 {M N:ModuleCat.{u} K} (f g:M ⟶ N) (a:M) (h:a=0):f a=g a:=by
  subst a; exact (map_zero f.hom).trans (map_zero g.hom).symm

def T (n:ℕ):delay (base K S) r n ⟶ (base K S).V (n+1):=
  onBlock (C:=base K S) (fun p _=>W.trans n p)

def G (n:ℕ):delay (base K S) r n ⟶ W.D.V n:=
  onBlock (C:=base K S) (fun p _=>W.aux n p)

lemma Tval {n p:ℕ} {X:Over S} (e:p+r=n) (a:Block (base K S) X r n):
    (W.T n).app (op X) a=eps p•Raw.mul (n+1) (a p ⟨e⟩) (W.U X):=
  onBlock_at (C:=base K S) (fun i _=>W.trans n i) e a

lemma Gval {n p:ℕ} {X:Over S} (e:p+r=n) (a:Block (base K S) X r n):
    (W.G n).app (op X) a=Raw.mul n (W.P X p (a p ⟨e⟩)) (W.t X):=
  onBlock_at (C:=base K S) (fun i _=>W.aux n i) e a

def twist:Couple (base K S) (delayed (base K S) r) where
  t:=W.T
  cycle n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    change Block (base K S) X.unop r n at a
    by_cases h:n < r
    · apply agree0; exact block_void h a
    obtain ⟨p,e⟩:∃ p, p+r=n:=⟨n-r,by omega⟩
    change cob X.unop.left K (n+1) ((W.T n).app (op X.unop) a) +
      (W.T (n+1)).app (op X.unop) (blockD a)=0
    erw [W.Tval e, W.Tval (show p+1+r=n+1 by omega),blockD_val e]
    change cob X.unop.left K (n+1) (eps p•Raw.mul (n+1) (a p ⟨e⟩) (W.U X.unop)) +
      eps (p+1)•Raw.mul (n+2) (cob X.unop.left K p (a p ⟨e⟩)) (W.U X.unop)=0
    rw [map_zsmul,mul_bd (show p+(r+1)=n+1 by omega),W.dU,mul_zR,smul_zero,
      add_zero,eps_succ,neg_smul,add_neg_cancel]

def compare:Arrow W.twist.source W.D:=
  W.twist.combine W.proj W.G (by
    intro n
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    change Block (base K S) X.unop r n at a
    by_cases h:n < r
    · apply agree0; exact block_void h a
    obtain ⟨p,e⟩:∃ p, p+r=n:=⟨n-r,by omega⟩
    change W.P X.unop (n+1) ((W.T n).app (op X.unop) a) +
      (W.G (n+1)).app (op X.unop) (blockD a) =
        cob _ K n ((W.G n).app (op X.unop) a)
    erw [W.Tval e, W.Gval (show p+1+r=n+1 by omega),blockD_val e,W.Gval e]
    change W.P X.unop (n+1) (eps p•Raw.mul (n+1) (a p ⟨e⟩) (W.U X.unop)) +
      Raw.mul (n+1) (W.P X.unop (p+1) (cob X.unop.left K p (a p ⟨e⟩))) (W.t X.unop) =
        cob _ K n (Raw.mul n (W.P X.unop p (a p ⟨e⟩)) (W.t X.unop))
    unfold P U
    rw [map_zsmul,mul_back,back_cob,mul_bd e,W.dt]
    exact add_comm _ _)

lemma compare_global (ext:∀ n, Extend standard (W.D.V n))
    (h:∀ X, standard X → W.compare.Quasi X):∀ X, W.compare.Quasi X:=
  W.compare.globalise standard
    (W.twist.source_extend (base_extend K S) (extend_delay (C:=base K S) (base_extend K S) r))
    ext h
end Model.Data
namespace Raw
open SSet
variable {X Y Z:SSet.{u}} {K:Type} [Field K] {n:ℕ}

lemma hom0 {K:Type} [AddCommGroup K] {f g:X ⟶ Y} (H:SimplicialObject.Homotopy f g)
    {z:Co Y K 0} (hz:cob Y K 0 z=0):back g K 0 z=back f K 0 z:=by
  funext x
  let h:=H
  have h0:Y.δ (0:Fin 2) (h.h 0 x)=g.app _ x:=
    ConcreteCategory.congr_hom (h.h_zero_comp_δ_zero 0) x
  have h1:Y.δ (Fin.last 1) (h.h (Fin.last 0) x)=f.app _ x:=
    ConcreteCategory.congr_hom (h.h_last_comp_δ_last 0) x
  have e:=congrFun hz (h.h 0 x)
  rw [cob_point,Fin.sum_univ_two] at e
  change (1:ℤ)•z (Y.δ (0:Fin 2) (h.h 0 x)) +
    (-1:ℤ)•z (Y.δ (Fin.last 1) (h.h (Fin.last 0) x))=0 at e
  rw [h0,h1,one_smul,neg_one_smul,← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

lemma hom_bounds {f g:X ⟶ Y} (H:SSet.Homotopy f g)
    {z:Co Y K n} (hz:cob Y K n z=0):
    back g K n z - back f K n z∈bounds X K n:=by
  cases n with
  | zero=>rw [hom0 H.toSimplicialObjectHomotopy hz,sub_self]; exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨a,ha⟩:=prism_cohomologous H hz
    exact (boundS _).mpr ⟨a,ha.symm⟩

lemma cone_constants {K:Type} [AddCommGroup K] (h:Cones X)
    (a:Co X K 0) (ha:cob X K 0 a=0):∃ c:K, a=fun _=>c:=by
  obtain ⟨f,g,⟨h⟩,⟨k⟩,hc⟩:=h
  have e:a=back g K 0 a:=(hom0 h.toSimplicialObjectHomotopy ha).symm.trans
    (hom0 k.toSimplicialObjectHomotopy ha)
  by_cases ht:Nonempty (X _⦋0⦌)
  · obtain ⟨t⟩:=ht
    refine ⟨a (g.app _ t),?_⟩
    exact e.trans (funext fun v=>congrArg a (hc 0 v t))
  · exact ⟨0,funext fun t=>(ht ⟨t⟩).elim⟩

lemma acyclic_cones (h:Cones X) (K:Type) [Field K]:Acyclic X K:=by
  constructor
  · exact cone_constants h
  · intro n x hx
    obtain ⟨y,hy,cy,t,ht⟩:=normalized_cycle x hx
    obtain ⟨z,_,hz⟩:=cone_exact h (⟨y,hy,LinearMap.mem_ker.mpr cy⟩:forms X K (n+1) true)
    change cob X K n z=y at hz
    refine (boundS _).mpr ⟨t+z,?_⟩
    rw [map_add,hz,← ht,sub_add_cancel]

def IsoCoh (K:Type) [Field K] (f:X ⟶ Y):Prop:=
  (∀ n (z:Co Y K n), cob Y K n z=0 → back f K n z∈bounds X K n →
    z∈bounds Y K n) ∧
  ∀ n (x:Co X K n), cob X K n x=0 → ∃ z:Co Y K n,
    cob Y K n z=0∧back f K n z - x∈bounds X K n

lemma back_closed (f:X ⟶ Y) {z:Co Y K n} (hz:cob Y K n z=0):
    cob X K n (back f K n z)=0:=by rw [← back_cob,hz,map_zero]

lemma iso_retract (K:Type) [Field K] (f:X ⟶ Y) (g:Y ⟶ X) (e:f≫g=𝟙 _)
    (h:∀ n (z:Co Y K n), cob Y K n z=0 → z - back (g≫f) K n z∈bounds Y K n):
    IsoCoh K f:=by
  constructor
  · intro n z hz hb
    have t:=(bounds Y K n).add_mem (h n z hz) (bound_back g hb)
    rw [back_comp,sub_add_cancel] at t
    exact t
  · intro n x hx
    refine ⟨_,back_closed g hx,?_⟩
    rw [← back_comp,e,back_id,sub_self]
    exact Submodule.zero_mem _

lemma IsoCoh.comp {f:X ⟶ Y} {g:Y ⟶ Z} (hf:IsoCoh K f) (hg:IsoCoh K g):
    IsoCoh K (f≫g):=by
  constructor
  · exact fun n a ha h=>hg.1 n a ha (hf.1 n _ (back_closed g ha) h)
  · intro n a ha
    obtain ⟨b,hb,h₁⟩:=hf.2 n a ha
    obtain ⟨c,hc,h₂⟩:=hg.2 n b hb
    refine ⟨c,hc,?_⟩
    have ht:=(bounds X K n).add_mem (bound_back f h₂) h₁
    rw [map_sub,sub_add_sub_cancel] at ht
    exact ht
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory

def atVertex (n:ℕ) (Z:SSet.{u}):Z ⟶ Δ[n]⊗Z where
  app m:=↾(fun z=>(stdSimplex.const n 0 m,z))
  naturality m l i:=by apply ConcreteCategory.hom_ext;intro z;rfl

def slide (n:ℕ) (Z:SSet.{u}):(Δ[n]⊗Z)⊗Δ[1] ⟶ Δ[n]⊗Z where
  app m:=↾(fun s=>((warp _ _ (ctrV_le (0:Fin (n+1)))).app m (s.1.1,s.2),s.1.2))
  naturality m l i:=by apply ConcreteCategory.hom_ext; intro z; rfl

lemma atVertex_iso (K:Type) [Field K] (n:ℕ) (Z:SSet.{u}):
    IsoCoh K (atVertex n Z):=by
  apply iso_retract K _ (snd _ _) (by
    apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro z;rfl)
  have h:SSet.Homotopy (snd _ _≫atVertex n Z) (𝟙 _):=by
    apply mkPath _ _ (slide n Z)
    · apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro z;rfl
    · apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro a
      refine Prod.ext ?_ rfl
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      change max ((stdSimplex.objEquiv a.1).toOrderHom k) 0=_
      exact max_eq_left (Fin.zero_le _)
  exact fun _ _ hz=>hom_bounds h hz

lemma iso_of_inverse {X Y:SSet.{u}} (K:Type) [Field K]
    (f:X ⟶ Y) (g:Y ⟶ X) (l:f≫g=𝟙 _) (r:g≫f=𝟙 _):IsoCoh K f:=by
  apply iso_retract K f g l
  intro n z _
  rw [r,back_id,sub_self]
  exact Submodule.zero_mem _
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory
variable {X Y:SSet.{u}} {B:Type} [AddCommGroup B] {r:ℕ}

def add_closed (z:forms X B r true) (a:forms X B r false):forms X B r false:=
  ⟨z.val+a.val,Submodule.add_mem _ (form_normal z) (form_normal a)⟩

lemma diff_add_closed (z:forms X B r true) (a:forms X B r false):
    diffForms (add_closed z a)=diffForms a:=by
  apply Subtype.ext
  change cob X B r (z.val+a.val)=cob X B r a.val
  rw [map_add,form_closed,zero_add]

def difference (a b:forms X B r false) (e:diffForms a=diffForms b):forms X B r true:=
  ⟨a.val-b.val,Submodule.sub_mem _ (form_normal a) (form_normal b),
    LinearMap.mem_ker.mpr (by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val e))⟩

section
variable (f:X ⟶ Rep B (r+1) true) (a:X ⟶ Rep B r false)
  (ha:a≫boundaryMap B r=f)

include ha in
lemma lift_eq {n} (x:X.obj n):diffForms (a.app _ x)=f.app _ x:=
  ConcreteCategory.congr_hom (NatTrans.congr_app ha n) x

def translation (ha:a≫boundaryMap B r=f):X⊗Rep B r true ⟶ fiber f where
  app n:=↾(fun s=>⟨(s.1,add_closed s.2 (a.app n s.1)),
    ((diff_add_closed _ _).trans (lift_eq f a ha s.1)).symm⟩)
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro s
    have e:a.app n (X.map i s.1)=res (stdSimplex.map i.unop) (a.app m s.1):=
      ConcreteCategory.congr_hom (a.naturality i) s.1
    refine Subtype.ext (Prod.ext rfl ?_)
    change add_closed (res (stdSimplex.map i.unop) s.2) (a.app n (X.map i s.1)) =
      res (stdSimplex.map i.unop) (add_closed s.2 (a.app m s.1))
    rw [e]
    exact Subtype.ext rfl

def untranslation (ha:a≫boundaryMap B r=f):fiber f ⟶ X⊗Rep B r true where
  app n:=↾(fun s=>(s.val.1,difference s.val.2 (a.app n s.val.1)
    (s.property.symm.trans (lift_eq f a ha s.val.1).symm)))
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro s
    have e:a.app n (X.map i s.val.1)=res (stdSimplex.map i.unop) (a.app m s.val.1):=
      ConcreteCategory.congr_hom (a.naturality i) s.val.1
    refine Prod.ext rfl (Subtype.ext ?_)
    change (res (stdSimplex.map i.unop) s.val.2).val - (a.app n (X.map i s.val.1)).val =
      back (stdSimplex.map i.unop) B r (s.val.2.val - (a.app m s.val.1).val)
    rw [e,map_sub]
    rfl

include ha in
lemma translation_iso (K:Type) [Field K]:IsoCoh K (translation f a ha):=by
  apply iso_of_inverse K _ (untranslation f a ha)
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    exact Prod.ext rfl (Subtype.ext (add_sub_cancel_right s.2.val (a.app n s.1).val))
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (Prod.ext rfl (Subtype.ext
      (sub_add_cancel s.val.2.val (a.app n s.val.1).val)))

include ha in
lemma translation_read:
    back (translation f a ha) B r
      (read (auxiliary f) - back (drop f) B r (read a)) =
    back (snd _ _) B r (read (𝟙 (Rep B r true))):=by
  funext s
  exact add_sub_cancel_right (s.2.val (yonedaEquiv (𝟙 _))) (read a s.1)

end
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {K:Type} [Field K] {n r:ℕ}

def HZero (K:Type) [Field K] (X:SSet.{u}):Prop:=
  Nonempty (X _⦋0⦌)∧∀ a:Co X K 0, cob X K 0 a=0 → ∃ c:K, a=fun _=>c

structure Generator (t:Co X K n):Prop where
  closed:cob X K n t=0
  nonzero:∀ c:K, c•t∈bounds X K n → c=0
  span:∀ x:Co X K n, cob X K n x=0 → ∃ c:K, c•t - x∈bounds X K n

structure Exterior (t:Co X K r):Prop extends Generator t where
  pos:0 < r
  conn:HZero K X
  rest:∀ n, 0 < n → n≠r → ∀ x:Co X K n, cob X K n x=0 → x∈bounds X K n

lemma back_scale (f:X ⟶ Y) (c:K) (x:Co Y K n):
    back f K n (c•x)=c•back f K n x:=rfl

lemma HZero.up {f:X ⟶ Y} (i:IsoCoh K f) (h:HZero K X):HZero K Y:=by
  constructor
  · exact h.1.map (f.app _)
  · intro a ha
    obtain ⟨c,hc⟩:=h.2 _ (back_closed f ha)
    refine ⟨c,sub_eq_zero.mp ((bound0 _).mp (i.1 0 (a - fun _=>c) ?_ ?_))⟩
    · rw [map_sub,ha,const_closed,sub_self]
    · rw [map_sub,hc,bound0];exact sub_self _

lemma Generator.up {f:X ⟶ Y} (i:IsoCoh K f) {t:Co Y K r}
    (ht:cob Y K r t=0) (h:Generator (back f K r t)):Generator t where
  closed:=ht
  nonzero c hc:=h.nonzero c (bound_back f hc)
  span x hx:=by
    obtain ⟨c,hc⟩:=h.span _ (back_closed f hx)
    refine ⟨c,i.1 _ _ ?_ ?_⟩
    · rw [map_sub,field_scalar,ht,hx,smul_zero,sub_self]
    · rw [map_sub,back_scale]; exact hc

lemma Exterior.up {f:X ⟶ Y} (i:IsoCoh K f) {t:Co Y K r}
    (ht:cob Y K r t=0) (h:Exterior (back f K r t)):Exterior t where
  toGenerator:=Generator.up i ht h.toGenerator
  pos:=h.pos
  conn:=HZero.up i h.conn
  rest n hn he x hx:=i.1 n x hx (h.rest n hn he _ (back_closed f hx))

lemma Acyclic.up {f:X ⟶ Y} (i:IsoCoh K f) (h:Acyclic X K):Acyclic Y K:=by
  constructor
  · intro a ha
    obtain ⟨c,hc⟩:=h.1 _ (back_closed f ha)
    refine ⟨c,sub_eq_zero.mp ((bound0 _).mp (i.1 0 (a - fun _=>c) ?_ ?_))⟩
    · rw [map_sub,ha,const_closed,sub_self]
    · rw [map_sub,hc,bound0];exact sub_self _
  · exact fun n a ha=>i.1 _ _ ha (h.2 n _ (back_closed f ha))
end Raw
namespace Model.Data
open SSet Raw
variable {S:SSet.{u}} {K:Type} [Field K] {r:ℕ} (W:Data K S r)
  (X:Over S)

abbrev R (K:Type) [Field K] (X:Over S) (r n:ℕ):=Block (base K S) X r n

abbrev T' (n:ℕ):=((W.T n).app (op X)).hom
abbrev G' (n:ℕ):=((W.G n).app (op X)).hom

lemma closed_iff {n} (a:Co X.left K n) (b:R K X r n):
    W.twist.source.δ X n (a,b)=0 ↔
      cob X.left K n a + W.T' X n b=0∧blockD b=0:=by
  change (W.twist.diff n).app (op X) (a,b)=0↔_
  erw [W.twist.diff_at X n a b]
  exact ⟨fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h=>Prod.ext h.1 h.2⟩

lemma send_eq {n} (a:Co X.left K n) (b:R K X r n):
    W.compare.send X n (a,b)=W.P X n a + W.G' X n b:=rfl

lemma zeroR {n} (hn:n < r) (b:R K X r n):b=0:=
  block_void hn b

lemma cycleT {n} (b:R K X r n):
    cob X.left K (n+1) (W.T' X n b) + W.T' X (n+1) (blockD b)=0:=
  ConcreteCategory.congr_hom (NatTrans.congr_app (W.twist.cycle n) (op X)) b

lemma tzero (b:R K X r r) (c:K) (e:b 0 ⟨by omega⟩=fun _=>c):
    W.T' X r b=c•W.U X:=by
  change (W.T r).app (op X) b=_
  erw [W.Tval (show 0+r=r by omega)]
  rw [e,show (fun _=>c:Co X.left K 0)=c•(1:Co X.left K 0) from
    funext (fun _=>(mul_one c).symm),mul_sL,mul_oneL,
    show Omega.eps 0=1 from rfl,one_smul]

lemma gzero (b:R K X r r) (c:K) (e:b 0 ⟨by omega⟩=fun _=>c):
    W.G' X r b=c•W.t X:=by
  change (W.G r).app (op X) b=_
  erw [W.Gval (show 0+r=r by omega)]
  rw [e,show W.P X 0 (fun _=>c)=c•(1:Co (W.Y.obj X) K 0) from
    funext (fun _=>(mul_one c).symm),mul_sL,mul_oneL]

lemma firstB {n} (h:Acyclic X.left K) (a:Co X.left K (n+1)) (b:R K X r (n+1))
    (hc:cob X.left K (n+1) a + W.T' X (n+1) b=0)
    (hb:(delayed (base K S) r).B X (n+1) b):
    W.twist.source.B X (n+1) (a,b):=by
  obtain ⟨s,hs⟩:=hb
  change R K X r n at s
  change blockD s=b at hs
  have hz:cob X.left K (n+1) (a - W.T' X n s)=0:=by
    have he:=W.cycleT X s
    rw [hs] at he
    rw [map_sub,sub_eq_zero]
    exact add_right_cancel (hc.trans he.symm)
  obtain ⟨t,ht⟩:=(boundS _).mp (h.2 n _ hz)
  refine ⟨(t,s),?_⟩
  change (W.twist.diff n).app (op X) (t,s)=_
  erw [W.twist.diff_at X n t s]
  exact Prod.ext (eq_sub_iff_add_eq.mp ht) hs
end Model.Data
namespace Model.Data
open SSet Raw
variable {S:SSet.{u}} {K:Type} [Field K] {r:ℕ} (W:Data K S r)
  (X:Over S)

lemma block_closed {n p} {b:R K X r n} (h:blockD b=0) (e:p+r=n):
    cob X.left K p (b p ⟨e⟩)=0:=
  congrArg (fun x:R K X r (n+1)=>x (p+1) ⟨by omega⟩) h

lemma scalar_bound (h:Acyclic X.left K)
    (z:Co X.left K r) (hz:cob X.left K r z=W.U X)
    (he:Exterior (W.t X - W.P X r z))
    (a:Co X.left K r) (b:R K X r r) (hc:cob X.left K r a + W.T' X r b=0)
    (hb:blockD b=0) (hd:W.P X r a + W.G' X r b∈bounds (W.Y.obj X) K r):
    b=0:=by
  obtain ⟨c,ec⟩:=h.1 _ (block_closed X hb (show 0+r=r by omega))
  rw [W.tzero X b c ec] at hc
  rw [W.gzero X b c ec] at hd
  have hac:cob X.left K r (a + c•z)=0:=by rw [map_add,field_scalar,hz,hc]
  have hab:a + c•z∈bounds X.left K r:=by
    cases r with
    | zero=>exact (Nat.not_lt_zero _ he.pos).elim
    | succ r=>exact h.2 r _ hac
  have hc0:c=0:=by
    apply he.nonzero
    have hh:=(bounds (W.Y.obj X) K r).sub_mem hd (bound_back (W.π.app X) hab)
    unfold P at *
    rw [map_add,back_scale,add_sub_add_left_eq_sub,← smul_sub] at hh
    exact hh
  apply block_ext (show 0+r=r by omega)
  rw [ec,hc0]
  rfl

lemma reflect_local (h:Acyclic X.left K)
    (z:Co X.left K r) (hz:cob X.left K r z=W.U X)
    (he:Exterior (W.t X - W.P X r z)):
    W.compare.Reflect X:=by
  intro n v hv hd
  change Co X.left K n × R K X r n at v
  obtain ⟨a,b⟩:=v
  obtain ⟨hc,hb⟩:=(W.closed_iff X a b).mp hv
  have e:W.P X n a + W.G' X n b∈bounds (W.Y.obj X) K n:=
    (bound_model W.Y X _).mp hd
  cases n with
  | zero =>
    have eb:b=0:=block_void he.pos b
    rw [eb,map_zero,add_zero] at hc e
    obtain ⟨c,rfl⟩:=h.1 _ hc
    have c0:=congrFun ((bound0 _).mp e) he.conn.1.some
    change c=0 at c0
    subst c
    exact Prod.ext rfl eb
  | succ n =>
    apply W.firstB X h a b hc
    rcases lt_trichotomy (n+1) r with lt|eq|gt
    · rw [block_void lt b]
      exact Complex.zeroB _ _ _
    · subst r
      rw [W.scalar_bound X h z hz he a b hc hb e]
      exact Complex.zeroB _ _ _
    · obtain ⟨p,ep⟩:∃ p, p+1+r=n+1:=⟨n-r,by omega⟩
      exact (delayB b ep).mpr ((bound_model (underlying S) X _).mpr
        (h.2 p _ (block_closed X hb ep)))
end Model.Data
namespace Model.Data
open SSet Raw
variable {S:SSet.{u}} {K:Type} [Field K] {r:ℕ} (W:Data K S r)
  (X:Over S)

lemma cover_local
    (z:Co X.left K r) (hz:cob X.left K r z=W.U X)
    (he:Exterior (W.t X - W.P X r z)):
    W.compare.Cover X:=by
  intro n y hy
  change Co (W.Y.obj X) K n at y
  change cob _ K n y=0 at hy
  by_cases hn:n=0
  · subst n
    obtain ⟨c,rfl⟩:=he.conn.2 _ hy
    let a:Co X.left K 0:=fun _=>c
    refine ⟨(a,0),(W.closed_iff X a 0).mpr ⟨?_,?_⟩,?_⟩
    · rw [map_zero,add_zero]; exact const_closed _
    · exact map_zero ((delayed (base K S) r).δ X 0)
    · change W.P X 0 a + W.G' X 0 0 - (fun _=>c)=0
      rw [map_zero,add_zero];exact sub_self _
  by_cases hr:n=r
  · subst n
    obtain ⟨c,hc⟩:=he.span _ hy
    let b:R K X r r:=pack (C:=base K S) (X:=X) (show 0+r=r by omega)
      (fun _=>c:Co X.left K 0)
    have eb:b 0 ⟨by omega⟩=fun _=>c:=rfl
    refine ⟨(-(c•z),b),(W.closed_iff X _ b).mpr ⟨?_,?_⟩,?_⟩
    · rw [W.tzero X b c eb,map_neg,field_scalar,hz,neg_add_cancel]
    · apply block_ext (show 1+r=r+1 by omega)
      exact const_closed c
    · apply (bound_model W.Y X _).mpr
      change W.P X r (-(c•z)) + W.G' X r b - y∈_
      rw [W.gzero X b c eb,P,map_neg,back_scale,add_comm,← sub_eq_add_neg,← smul_sub]
      exact hc
  refine ⟨0,map_zero _,?_⟩
  rw [map_zero,zero_sub]
  exact (bound_model W.Y X _).mpr ((bounds (W.Y.obj X) K n).neg_mem (he.rest n (by omega) hr y hy))

lemma local_quasi (h:Acyclic X.left K)
    (z:Co X.left K r) (hz:cob X.left K r z=W.U X)
    (he:Exterior (W.t X - W.P X r z)):
    W.compare.Quasi X:=
  W.compare.of_both X (W.reflect_local X h z hz he) (W.cover_local X z hz he)
end Model.Data
namespace Model
open Raw
variable {B:Type} [AddCommGroup B] {K:Type} [Field K]
def topClass (r:ℕ) (φ:B →+ K):Co (Rep.{u} B r true) K r:=
  changeCoeff φ _ _ (read (𝟙 _))
end Model
namespace Model
open SSet Raw
variable {S:SSet.{u}} {B:Type} [AddCommGroup B] {K:Type} [Field K] {r:ℕ}
  (f:S ⟶ Rep B (r+1) true) (φ:B →+ K)

def principal:Data K S r where
  Y:=total f
  π:={
    app X:=drop (X.hom≫f)
    naturality _ _ _:=by apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x; rfl }
  u:=changeCoeff φ _ _ (read f)
  t X:=changeCoeff φ _ _ (read (auxiliary (X.hom≫f)))
  du:=by
    rw [coeff_cob,show cob S B (r+1) (read f)=0 from form_closed (recover f),map_zero]
  dt X:=by erw [coeff_cob,fiber_equation]; rfl
  nat _:=rfl


lemma trivial_over {X:SSet.{u}} (g:X ⟶ Rep B (r+1) true) (h:Cones X):
    ∃ a:X ⟶ Rep B r false, a≫boundaryMap B r=g:=by
  obtain ⟨t,ht,he⟩:=cone_exact h (recover g)
  let z:forms X B r false:=⟨t,ht⟩
  refine ⟨classify z,?_⟩
  rw [← classify_diff,show diffForms z=recover g from Subtype.ext he,classify_recover]

lemma fix_closed (W:Data K S r) (X:Over S) (z:Co X.left K r)
    (hz:cob X.left K r z=W.U X):
    cob (W.Y.obj X) K r (W.t X - W.P X r z)=0:=by
  rw [map_sub,W.dt,Data.P,← back_cob,hz,Data.U,sub_self]

lemma principal_quasi (he:Exterior (topClass.{u} r φ)):
    ∀ X, (principal f φ).compare.Quasi X:=by
  apply Data.compare_global _ (total_extend K f)
  rintro _ ⟨n,v,rfl⟩
  let X:=Over.mk v
  let W:=principal f φ
  let g:=v≫f
  obtain ⟨a,ha⟩:=trivial_over g (standard_cones n)
  let z:=changeCoeff φ _ _ (read a)
  have hz:cob X.left K r z=W.U X:=by
    have e:=recover_diff a
    rw [ha] at e
    have hd:cob _ B r (read a)=read g:=congrArg Subtype.val e.symm
    unfold z
    erw [coeff_cob,hd]
    rfl
  apply W.local_quasi X (acyclic_cones (standard_cones n) K) z hz
  let i:=atVertex n (Rep B r true)≫translation g a ha
  have hi:IsoCoh K i:=(atVertex_iso K n _).comp (translation_iso g a ha K)
  apply Exterior.up hi
  · exact fix_closed W X z hz
  · have e:back i K r (W.t X - W.P X r z)=topClass r φ:=by
      have h:=congrArg (fun t=>changeCoeff φ _ r (back (atVertex n (Rep B r true)) B r t))
        (translation_read g a ha)
      rw [map_sub,map_sub,map_sub] at h
      erw [map_sub]
      exact h
    rw [e]
    exact he
end Model
namespace Raw
open SSet
variable {X Y:SSet.{u}} {K:Type} [Field K] {p r:ℕ}

def InjectCup (u:Co X K r):Prop:=
  ∀ p n, p+r=n → ∀ x:Co X K p, cob X K p x=0 → mul n x u∈bounds X K n →
    x∈bounds X K p

def SpanCup (u:Co X K r):Prop:=
  ∀ p n, p+r=n → ∀ y:Co X K n, cob X K n y=0 → ∃ x:Co X K p, cob X K p x=0 ∧
    mul n x u - y∈bounds X K n

structure Periodic (u:Co X K r):Prop where
  pos:0 < r
  conn:HZero K X
  closed:cob X K r u=0
  inj:InjectCup u
  onto:SpanCup u
  low:∀ n, 0 < n → n < r → ∀ x:Co X K n, cob X K n x=0 → x∈bounds X K n

lemma Acyclic.pos (h:Acyclic X K) (hp:0 < p) (x:Co X K p) (hx:cob X K p x=0):
    x∈bounds X K p:=by
  cases p with
  | zero=>omega
  | succ n=>exact h.2 n x hx

lemma single_HZero (K:Type) [Field K] (h:Nonempty (X _⦋0⦌)) (e:Subsingleton (X _⦋0⦌)):
    HZero K X:=
  ⟨h,fun x _=>⟨x h.some,funext fun a=>congrArg x (e.elim a h.some)⟩⟩

lemma rep_zero (B:Type) [AddCommGroup B] (K:Type) [Field K] (p:ℕ) (b:Bool):
    HZero K (Rep.{u} B (p+1) b):=
  single_HZero K ⟨(0:forms (Δ[0]:SSet.{u}) B (p+1) b)⟩
    ⟨fun x y=>(small_rep (show 0 < p+1 by omega) x).trans
      (small_rep (show 0 < p+1 by omega) y).symm⟩

lemma Periodic.generator {u:Co X K r} (h:Periodic u):Generator u where
  closed:=h.closed
  nonzero c hc:=by
    have h0:=h.inj 0 r (by omega) (fun _=>c) (const_closed _) (by
      rw [show (fun _=>c:Co X K 0)=c•(1:Co X K 0) from
        funext (fun _=>(mul_one c).symm),mul_sL,mul_oneL]
      exact hc)
    exact congrFun ((bound0 _).mp h0) h.conn.1.some
  span y hy:=by
    obtain ⟨x,hx,he⟩:=h.onto 0 r (by omega) y hy
    obtain ⟨c,rfl⟩:=h.conn.2 x hx
    rw [show (fun _=>c:Co X K 0)=c•(1:Co X K 0) from
      funext (fun _=>(mul_one c).symm),mul_sL,mul_oneL] at he
    exact ⟨c,he⟩
end Raw
namespace Model.Data
open SSet Raw Omega
variable {S:SSet.{u}} {K:Type} [Field K] {r:ℕ} (W:Data K S r)
  (X:Over S)

lemma fiber_kernel (h:W.compare.Quasi X) {n:ℕ}
    (a:Co X.left K (n+1)) (ha:cob X.left K (n+1) a=0)
    (hb:W.P X (n+1) a∈bounds (W.Y.obj X) K (n+1)):
    ∃ (t:Co X.left K n) (b:R K X r n), blockD b=0 ∧
      cob X.left K n t + W.T' X n b=a:=by
  have e:=W.compare.reflect X h (n+1) (a,0) ((W.closed_iff X a 0).mpr
    ⟨by rw [map_zero,ha,add_zero],map_zero ((delayed (base K S) r).δ X _)⟩)
    ((bound_model W.Y X _).mpr (by
      change W.P X (n+1) a + W.G' X (n+1) 0∈_
      rw [map_zero,add_zero]; exact hb))
  obtain ⟨v,he⟩:=e
  change Co X.left K n × R K X r n at v
  obtain ⟨t,b⟩:=v
  change (W.twist.diff n).app (op X) (t,b)=(a,0) at he
  erw [W.twist.diff_at X n t b] at he
  exact ⟨t,b,congrArg Prod.snd he,congrArg Prod.fst he⟩

lemma fiber_low (h:W.compare.Quasi X) {n:ℕ} (hn:n < r)
    (a:Co X.left K (n+1)) (ha:cob X.left K (n+1) a=0)
    (hb:W.P X (n+1) a∈bounds (W.Y.obj X) K (n+1)):
    a∈bounds X.left K (n+1):=by
  obtain ⟨t,b,_,e⟩:=W.fiber_kernel X h a ha hb
  rw [block_void hn b,map_zero,add_zero] at e
  exact (boundS _).mpr ⟨t,e⟩

lemma fiber_high (h:W.compare.Quasi X) {n p:ℕ} (hn:p+r=n)
    (a:Co X.left K (n+1)) (ha:cob X.left K (n+1) a=0)
    (hb:W.P X (n+1) a∈bounds (W.Y.obj X) K (n+1)):
    ∃ x:Co X.left K p, cob X.left K p x=0 ∧
      Raw.mul (n+1) x (W.U X) - a∈bounds X.left K (n+1):=by
  obtain ⟨t,b,hb,e⟩:=W.fiber_kernel X h a ha hb
  refine ⟨eps p•b p ⟨hn⟩,?_,(boundS _).mpr ⟨-t,?_⟩⟩
  · rw [map_zsmul,block_closed X hb hn,smul_zero]
  · have hu:W.T' X n b=eps p•Raw.mul (n+1) (b p ⟨hn⟩) (W.U X):=W.Tval hn b
    rw [← e,map_neg,mul_scale,hu]
    abel

lemma delay_bound {n} (a:Co X.left K n) (b:R K X r n)
    (h:W.twist.source.B X n (a,b)):(delayed (base K S) r).B X n b:=by
  cases n with
  | zero=>exact congrArg Prod.snd h
  | succ n =>
    obtain ⟨v,hv⟩:=h
    change Co X.left K n × R K X r n at v
    obtain ⟨t,s⟩:=v
    change (W.twist.diff n).app (op X) (t,s)=(a,b) at hv
    erw [W.twist.diff_at X n t s] at hv
    exact ⟨s,congrArg Prod.snd hv⟩
end Model.Data
namespace Model.Data
open SSet Raw Omega
variable {S:SSet.{u}} {K:Type} [Field K] {r:ℕ} (W:Data K S r)
  (X:Over S)

lemma injective_cup (h:W.compare.Quasi X) (hr:0 < r) (hy:Acyclic (W.Y.obj X) K):
    InjectCup (W.U X):=by
  intro p m hm x hx he
  let n:=p+r
  have hn:p+r=n:=rfl
  have hp:0 < n:=by omega
  obtain rfl:m=n+1:=by omega
  obtain ⟨z,hz⟩:=(boundS _).mp he
  let a:=-(eps p•z)
  let b:R K X r n:=pack (C:=base K S) (X:=X) hn x
  have hb:b p ⟨hn⟩=x:=rfl
  have hc:W.twist.source.δ X n (a,b)=0:=by
    apply (W.closed_iff X a b).mpr
    constructor
    · have hu:W.T' X n b=eps p•Raw.mul (n+1) (b p ⟨hn⟩) (W.U X):=W.Tval hn b
      rw [hu,hb,show a=-(eps p•z) from rfl,map_neg,map_zsmul,hz,neg_add_cancel]
    · apply block_ext (show p+1+r=n+1 by omega)
      exact hx
  have hd:W.D.δ X n (W.compare.send X n (a,b))=0:=by
    erw [← W.compare.comm_apply,hc,map_zero]
  have hv:=W.compare.reflect X h n _ hc ((bound_model W.Y X _).mpr (hy.pos hp _ hd))
  have ht:=(delayB b hn).mp (W.delay_bound X a b hv)
  exact (bound_model (underlying S) X x).mp ht

lemma periodic (h:W.compare.Quasi X) (hr:0 < r)
    (hx:HZero K X.left) (hy:Acyclic (W.Y.obj X) K):Periodic (W.U X) where
  pos:=Nat.succ_pos _
  conn:=hx
  closed:=W.dU X
  inj:=W.injective_cup X h hr hy
  onto p m hm a ha:=by
    obtain rfl:m=p+r+1:=by omega
    exact W.fiber_high X h rfl a ha (hy.2 _ _ (back_closed _ ha))
  low n hn he a ha:=by
    cases n with
    | zero=>omega
    | succ n=>exact W.fiber_low X h (by omega) a ha (hy.2 _ _ (back_closed _ ha))
end Model.Data
namespace Raw
open SSet
variable (B:Type) [AddCommGroup B] (r:ℕ)

def graph:Rep.{u} B r false ⟶ fiber (d:=r) (𝟙 (Rep B (r+1) true)) where
  app n:=↾(fun a=>⟨((boundaryMap B r).app n a,a),rfl⟩)
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro a
    have e:(boundaryMap B r).app n ((Rep B r false).map i a) =
        (Rep B (r+1) true).map i ((boundaryMap B r).app m a):=
      ConcreteCategory.congr_hom ((boundaryMap B r).naturality i) a
    exact Subtype.ext (Prod.ext e rfl)

lemma graph_iso (K:Type) [Field K]:IsoCoh K (graph.{u} B r):=by
  apply iso_of_inverse K _ (auxiliary _)
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (Prod.ext a.property.symm rfl)
end Raw
namespace Model
open SSet Raw
variable {B:Type} [AddCommGroup B] {K:Type} [Field K] {r:ℕ} (φ:B →+ K)

lemma periodic_K (h:Exterior (topClass.{u} r φ)):
    Periodic (topClass.{u} (r+1) φ):=by
  let S:=Rep.{u} B (r+1) true
  let X:=Over.mk (𝟙 S)
  let W:=principal (r:=r) (𝟙 S) φ
  have hy:Acyclic (W.Y.obj X) K:=
    Acyclic.up (graph_iso B r K) (acyclic_cones (cone_cochains B r) K)
  exact W.periodic X (principal_quasi _ φ h X) h.pos (rep_zero B K r true) hy
end Model
namespace Model
open SSet Raw
variable {J:Type w} [Category.{z} J]  
    {Y Z:J ⥤ SSet.{u}} (K:Type) [Field K]

def pullCo (f:Y ⟶ Z):Arrow (coComplex K Z) (coComplex K Y) where
  f n:={
    app X:=ModuleCat.ofHom {
      toFun:=back (f.app X.unop) K n
      map_add' _ _:=rfl
      map_smul' _ _:=rfl }
    naturality X T i:=by
      apply ConcreteCategory.hom_ext
      intro a
      change back (f.app T.unop≫Z.map i.unop) K n a =
        back (Y.map i.unop≫f.app X.unop) K n a
      rw [f.naturality] }
  comm n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    exact back_cob (f.app X.unop) a

lemma pull_quasi (f:Y ⟶ Z) (X:J):
    (pullCo K f).Quasi X↔IsoCoh K (f.app X):=by
  constructor
  · intro h
    constructor
    · exact fun n z hz hb=>(bound_model Z X z).mp ((pullCo K f).reflect X h n z hz
        ((bound_model Y X _).mpr hb))
    · intro n a ha
      obtain ⟨z,hz,he⟩:=(pullCo K f).cover X h n a ha
      exact ⟨z,hz,(bound_model Y X _).mp he⟩
  · intro h
    apply Arrow.of_both
    · exact fun n z hz hb=>(bound_model Z X z).mpr
        (h.1 n z hz ((bound_model Y X _).mp hb))
    · intro n a ha
      obtain ⟨z,hz,he⟩:=h.2 n a ha
      exact ⟨z,hz,(bound_model Y X _).mpr he⟩

lemma pull_global (S:J → Prop) (f:Y ⟶ Z)
    (hy:∀ n, Extend S (co K Y n)) (hz:∀ n, Extend S (co K Z n))
    (h:∀ X, S X → IsoCoh K (f.app X)) (X:J):IsoCoh K (f.app X):=
  (pull_quasi K f X).mp ((pullCo K f).globalise S hz hy
    (fun T ht=>(pull_quasi K f T).mpr (h T ht)) X)
end Model
namespace Raw
open SSet
variable {X Y:SSet.{u}} {K:Type} [Field K]

lemma iso_null (f:X ⟶ Y) (hx:Acyclic X K) (hy:Acyclic Y K)
    (e:Nonempty (X _⦋0⦌)):IsoCoh K f:=by
  constructor
  · intro n a ha hb
    cases n with
    | zero =>
      obtain ⟨c,rfl⟩:=hy.1 a ha
      rw [bound0]
      exact funext fun _=>congrFun ((bound0 _).mp hb) e.some
    | succ n=>exact hy.2 n _ ha
  · intro n a ha
    cases n with
    | zero =>
      obtain ⟨c,rfl⟩:=hx.1 a ha
      exact ⟨fun _=>c,const_closed c,(bound0 _).mpr (sub_self _)⟩
    | succ n =>
      refine ⟨0,map_zero _,?_⟩
      rw [map_zero,zero_sub]
      exact Submodule.neg_mem _ (hx.2 n _ ha)

lemma Acyclic.down {f:X ⟶ Y} (i:IsoCoh K f) (h:Acyclic Y K):Acyclic X K:=by
  constructor
  · intro a ha
    obtain ⟨b,hb,e⟩:=i.2 0 a ha
    obtain ⟨c,rfl⟩:=h.1 b hb
    exact ⟨c,(sub_eq_zero.mp ((bound0 _).mp e)).symm⟩
  · intro n a ha
    obtain ⟨b,hb,e⟩:=i.2 _ a ha
    have he:=(bounds X K (n+1)).sub_mem (bound_back f (h.2 _ _ hb)) e
    rw [sub_sub_cancel] at he
    exact he
end Raw
namespace Model
open SSet Raw MonoidalCategory CartesianMonoidalCategory
variable {B:Type} [AddCommGroup B] {K:Type} [Field K] {r:ℕ}

def family_drop {S:SSet.{u}} (f:S ⟶ Rep B (r+1) true):total f ⟶ underlying S where
  app X:=drop (X.hom≫f)
  naturality _ _ _:=by apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext;intro x;rfl

lemma drop_iso {S:SSet.{u}} (f:S ⟶ Rep B (r+1) true)
    (h:Acyclic (Rep.{u} B r true) K):IsoCoh K (drop f):=by
  suffices ∀ X, IsoCoh K ((family_drop f).app X) from this (Over.mk (𝟙 S))
  apply pull_global K standard _ (total_extend K f) (base_extend K S)
  rintro _ ⟨n,v,rfl⟩
  obtain ⟨a,ha⟩:=trivial_over (v≫f) (standard_cones n)
  let i:=atVertex n (Rep B r true)≫translation (v≫f) a ha
  have h':Acyclic (fiber (v≫f)) K:=
    Acyclic.up ((atVertex_iso K n _).comp (translation_iso _ _ ha K)) h
  exact iso_null _ h' (acyclic_cones (standard_cones n) K)
      ⟨i.app _ (0:forms (Δ[0]:SSet.{u}) B r true)⟩

lemma acyclic_K (h:Acyclic (Rep.{u} B r true) K):
    Acyclic (Rep.{u} B (r+1) true) K:=
  Acyclic.up (drop_iso (𝟙 _) h) (Acyclic.up (graph_iso B r K)
    (acyclic_cones (cone_cochains B r) K))

def proj_times (S Z:SSet.{u}):times S Z ⟶ underlying S where
  app X:=fst _ _
  naturality _ _ _:=by apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x;rfl

lemma fst_iso (X:SSet.{u}) {Z:SSet.{u}}
    (h:Acyclic Z K) (e:Nonempty (Z _⦋0⦌)):IsoCoh K (fst X Z):=by
  suffices ∀ U, IsoCoh K ((proj_times X Z).app U) from this (Over.mk (𝟙 X))
  apply pull_global K standard _ (times_extend K X Z) (base_extend K X)
  rintro _ ⟨n,v,rfl⟩
  exact iso_null _ (Acyclic.up (atVertex_iso K n Z) h) (acyclic_cones (standard_cones n) K)
    (e.map ((atVertex n Z).app _))
end Model
namespace Raw
open SSet
variable {B:Type} [AddCommGroup B] {X:SSet.{u}} {n:ℕ}

def constForm (X:SSet.{u}) (b:B):forms X B 0 false:=
  ⟨fun _=>b,by change _∈NCo X B 0;rw [NCo];exact Submodule.mem_top⟩

def shift (b:B):Rep.{u} B 0 false ⟶ Rep B 0 false where
  app m:=↾(fun (x:forms (stdSimplex.obj m.unop) B 0 false)=>x + constForm (stdSimplex.obj m.unop) b)
  naturality _ _ _:=by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext rfl

lemma shift_add (a b:B):shift.{u} (a+b)=shift a≫shift b:=by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext t
  exact (add_assoc (x.val t) a b).symm

lemma shift_zero (B:Type) [AddCommGroup B]:shift.{u} (0:B)=𝟙 _:=by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext t
  exact add_zero (x.val t)

lemma d_const (b:B):cob X B 0 (fun _=>b)=0:=by
  funext t
  rw [cob_point,Fin.sum_univ_two]
  change (1:ℤ)•b + (-1:ℤ)•b=0
  simp

lemma shift_projects (a:B):
    shift.{u} a≫boundaryMap B 0=boundaryMap B 0:=by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change cob _ B 0 (x.val + fun _=>a)=cob _ B 0 x.val
  rw [map_add,d_const,add_zero]

lemma shift_torsor {x y:(Rep.{u} B 0 false) _⦋n⦌}
    (h:(boundaryMap B 0).app _ x=(boundaryMap B 0).app _ y):
    ∃ b:B, (shift b).app _ x=y:=by
  have e:cob (Δ[n]:SSet.{u}) B 0 (y.val-x.val)=0:=by
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val h.symm
  obtain ⟨b,hb⟩:=cone_constants (standard_cones n) _ e
  refine ⟨b,?_⟩
  apply Subtype.ext
  change x.val + (fun _=>b)=y.val
  rw [← hb]; abel
variable {K:Type} [Field K]

lemma descend (x:Co (Rep.{u} B 0 false) K n)
    (h:∀ b:B, back (shift b) K n x=x):
    ∃ y, back (boundaryMap B 0) K n y=x:=by
  choose s hs using boundaryMap_surj.{u} B 0 n
  refine ⟨fun a=>x (s a),?_⟩
  funext a
  obtain ⟨b,hb⟩:=shift_torsor (hs ((boundaryMap B 0).app _ a))
  exact (congrFun (h b) (s ((boundaryMap B 0).app _ a))).symm.trans (congrArg x hb)

lemma project_inj (B:Type) [AddCommGroup B] (K:Type) [Field K] (n:ℕ):
    Function.Injective (back (boundaryMap.{u} B 0) K n):=by
  intro x y he
  funext s
  obtain ⟨t,rfl⟩:=boundaryMap_surj B 0 n s
  exact congrFun he t
end Raw
namespace Raw
open SSet
variable {K:Type} [Field K] {n:ℕ}

def integral (f:ℤ → K) (i:ℤ):K:=
  Int.inductionOn' (motive:=fun _=>K) i 0 0
    (fun k _ t=>t + f k) (fun k _ t=>t - f (k-1))

lemma integral_delta (f:ℤ → K) (i:ℤ):
    integral f (i+1) - integral f i=f i:=by
  by_cases h:0 ≤ i
  · unfold integral
    rw [Int.inductionOn'_add_one h,add_sub_cancel_left]
  have he:integral f (i+1-1)=integral f (i+1) - f (i+1-1):=by
    unfold integral
    rw [Int.inductionOn'_sub_one (show i+1 ≤ 0 by omega)]
  rw [add_sub_cancel_right] at he
  rw [he,sub_sub_cancel]

abbrev Line:=Rep.{u} ℤ 0 false

def height (a:Line.{u} _⦋n⦌):=a.val (stdSimplex.const n 0 _)

lemma shift_sum (a:Line.{u} _⦋n⦌) (i j:ℤ):
    (shift i).app _ ((shift j).app _ a)=(shift (j+i)).app _ a:=
  ConcreteCategory.congr_hom (NatTrans.congr_app (shift_add j i).symm _) a

lemma shift_solve (z:Co Line.{u} K n):
    ∃ y, back (shift (1:ℤ)) K n y - y=z:=by
  let start (a:Line.{u} _⦋n⦌):=(shift (-height a)).app _ a
  let f (a:Line.{u} _⦋n⦌) (i:ℤ):=z ((shift i).app _ (start a))
  refine ⟨fun a=>integral (f a) (height a),?_⟩
  funext a
  have hs:start ((shift (1:ℤ)).app _ a)=start a:=by
    change (shift (-(height a + 1))).app _ ((shift (1:ℤ)).app _ a)=_
    rw [shift_sum,show (1:ℤ) + -(height a + 1)=-height a by omega]
  have he:(shift (height a)).app _ (start a)=a:=by
    unfold start; rw [shift_sum,neg_add_cancel,shift_zero]
    rfl
  have hf:f ((shift (1:ℤ)).app _ a)=f a:=by funext i; unfold f; rw [hs]
  change integral (f ((shift (1:ℤ)).app _ a)) (height a + 1) - integral (f a) (height a)=z a
  rw [hf,integral_delta]
  exact congrArg z he

lemma shift_all (z:Co Line.{u} K n) (h:back (shift (1:ℤ)) K n z=z)
    (i:ℤ):back (shift i) K n z=z:=by
  induction i using Int.induction_on with
  | zero=>rw [shift_zero,back_id]
  | succ k hk=>rw [shift_add,back_comp,h,hk]
  | pred k hk =>
    calc
      _=back (shift (-(k:ℤ)-1)) K n (back (shift (1:ℤ)) K n z):=by rw [h]
      _=z:=by rw [← back_comp,← shift_add,sub_add_cancel,hk]

lemma line_bounds (x:Co (Rep.{u} ℤ 1 true) K (n+2)) (hx:cob (Rep ℤ 1 true) K (n+2) x=0):
    x∈bounds (Rep ℤ 1 true) K (n+2):=by
  let d:=boundaryMap.{u} ℤ 0
  let s:=shift.{u} (1:ℤ)
  have ac:=acyclic_cones (cone_cochains.{u} ℤ 0) K
  obtain ⟨a,ha⟩:=(boundS _).mp (ac.2 (n+1) _ (back_closed d hx))
  have hc:cob Line K (n+1) (back s K (n+1) a - a)=0:=by
    rw [map_sub,← back_cob,ha,← back_comp,show s≫d=d from shift_projects _,sub_self]
  obtain ⟨b,hb⟩:=(boundS _).mp (ac.2 n _ hc)
  obtain ⟨z,hz⟩:=shift_solve b
  have h:back s K (n+1) (a - cob Line K n z)=a - cob Line K n z:=by
    rw [map_sub,back_cob,sub_eq_sub_iff_sub_eq_sub,← map_sub]
    rw [← hb,show back s K n z - z=b from hz]
  obtain ⟨y,hy⟩:=descend _ (shift_all _ h)
  refine (boundS _).mpr ⟨y,project_inj ℤ K _ ?_⟩
  rw [back_cob,hy,map_sub,cob_cob,sub_zero]
  exact ha
end Raw
namespace Raw
open SSet Model
variable {K:Type} [Field K] {B:Type} [AddCommGroup B]
abbrev E₀ (B:Type) [AddCommGroup B]:=Rep.{u} B 0 false
abbrev K₁ (B:Type) [AddCommGroup B]:=Rep.{u} B 1 true

def origin (B:Type) [AddCommGroup B]:(E₀.{u} B) _⦋0⦌:=
  (0:forms (Δ[0]:SSet.{u}) B 0 false)

omit [Field K] in
lemma degree_zero_const (a:Co (K₁.{u} B) K 0):
    ∃ c:K, a=fun _=>c:=by
  let t:(K₁.{u} B) _⦋0⦌:=(0:forms (Δ[0]:SSet.{u}) B 1 true)
  exact ⟨a t,funext fun x=>congrArg a (show x=t from small_rep (by decide:0<1) x)⟩

lemma shifted_const {x:Co (K₁.{u} B) K 1} (a:Co (E₀.{u} B) K 0)
    (ha:cob (E₀ B) K 0 a=back (boundaryMap B 0) K 1 x) (b:B):
    ∃ c:K, back (shift b) K 0 a - a=fun _=>c:=by
  apply cone_constants (cone_cochains B 0)
  rw [map_sub,← back_cob,ha,← back_comp,shift_projects,sub_self]

lemma defect_additive {x:Co (K₁.{u} B) K 1} (a:Co (E₀.{u} B) K 0)
    (ha:cob (E₀ B) K 0 a=back (boundaryMap B 0) K 1 x):
    ∃ φ:B →+ K, ∀ b:B, back (shift b) K 0 a - a=fun _=>φ b:=by
  choose c hc using shifted_const a ha
  have h0:=hc 0
  rw [shift_zero,back_id,sub_self] at h0
  have h₀:c 0=0:=congrFun h0.symm (origin B)
  have h (b d:B):c (b+d)=c b + c d:=by
    have e:=(hc (b+d)).symm
    rw [shift_add,back_comp,
      show back (shift d) K 0 a=(fun _=>c d) + a from sub_eq_iff_eq_add.mp (hc d),
      map_add,add_sub_assoc,hc b] at e
    exact (congrFun e (origin B)).trans (add_comm _ _)
  exact ⟨⟨⟨c,h₀⟩,h⟩,hc⟩

def linearHeight (φ:B →+ K):Co (E₀.{u} B) K 0:=
  changeCoeff φ _ _ (read (𝟙 _))

lemma height_shift (φ:B →+ K) (b:B):
    back (shift b) K 0 (linearHeight.{u} φ) - linearHeight φ=fun _=>φ b:=by
  funext a
  change φ (read (𝟙 (E₀ B)) a + b) - φ (read (𝟙 (E₀ B)) a)=φ b
  rw [map_add,add_sub_cancel_left]

lemma height_d (φ:B →+ K):
    cob (E₀.{u} B) K 0 (linearHeight φ)=back (boundaryMap B 0) K 1 (topClass 1 φ):=by
  have he:=recover_diff (𝟙 (E₀.{u} B))
  rw [Category.id_comp] at he
  have h:cob (E₀.{u} B) B 0 (read (𝟙 _))=read (boundaryMap B 0):=
    congrArg Subtype.val he.symm
  rw [linearHeight,coeff_cob,h]
  rfl

lemma K₁_cycle (x:Co (K₁.{u} B) K 1) (hx:cob (K₁ B) K 1 x=0):
    ∃ φ:B →+ K, x=topClass 1 φ:=by
  obtain ⟨a,ha⟩:=(boundS _).mp ((acyclic_cones (cone_cochains B 0) K).2 0 _
    (back_closed (boundaryMap B 0) hx))
  obtain ⟨φ,hφ⟩:=defect_additive a ha
  have h (b:B):back (shift b) K 0 (a - linearHeight φ)=a - linearHeight φ:=by
    rw [map_sub,sub_eq_sub_iff_sub_eq_sub,hφ b,height_shift]
  obtain ⟨z,hz⟩:=descend _ h
  obtain ⟨c,rfl⟩:=degree_zero_const z
  refine ⟨φ,project_inj B K 1 ?_⟩
  rw [← ha,← height_d,← sub_eq_zero,← map_sub,← hz,← back_cob,const_closed,map_zero]

lemma K₁_faithful (φ:B →+ K) (h:topClass.{u} 1 φ∈bounds (K₁ B) K 1):
    ∀ b, φ b=0:=by
  obtain ⟨x,hx⟩:=(boundS _).mp h
  obtain ⟨c,rfl⟩:=degree_zero_const x
  rw [const_closed] at hx
  have e:=height_d.{u} φ
  rw [← hx,map_zero] at e
  obtain ⟨v,hv⟩:=cone_constants (cone_cochains B 0) _ e
  intro b
  have ht:=(height_shift.{u} φ b).symm
  rw [hv,show back (shift b) K 0 (fun _=>v)=(fun _=>v) from rfl,sub_self] at ht
  exact congrFun ht (origin B)
end Raw
namespace Raw
open SSet Finset Finsupp
variable {K:Type} [Field K] {X:SSet.{u}} {n:ℕ}

def faceVec (K:Type) [Field K] {X:SSet.{u}} {n:ℕ} (x:X _⦋n+1⦌):
    X _⦋n⦌ →₀ K:=
  ∑ i:Fin (n+2), Omega.eps i.val•single (X.δ i x) 1

lemma faceVec_eval (z:Co X K n) (x:X _⦋n+1⦌):
    linearCombination K z (faceVec K x)=cob X K n z x:=by
  rw [faceVec,map_sum,cob_point]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,linearCombination_single,one_smul]

lemma locally_bounds (x:Co X K (n+1))
    (h:∀ s:Finset (X _⦋n+1⦌), ∃ z:Co X K n, ∀ a∈s, cob X K n z a=x a):
    x∈bounds X K (n+1):=by
  let d:=linearCombination K (faceVec K (X:=X) (n:=n))
  have hk (p:X _⦋n+1⦌ →₀ K) (e:d p=0):linearCombination K x p=0:=by
    obtain ⟨z,hz⟩:=h p.support
    have he:linearCombination K z (d p)=linearCombination K x p:=by
      unfold d
      rw [linearCombination_apply K p,linearCombination_apply K p]
      unfold Finsupp.sum
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [map_smul,faceVec_eval,hz a ha]
    rw [← he,e,map_zero]
  obtain ⟨g,hg⟩:=Model.extend_linear d (linearCombination K x) hk
  let z (a:X _⦋n⦌):=g (single a 1)
  refine (boundS _).mpr ⟨z,?_⟩
  funext a
  have e:=hg (single a 1)
  unfold d at e
  rw [linearCombination_single,linearCombination_single,one_smul,one_smul,
    faceVec,map_sum] at e
  rw [cob_point,← e]
  exact Finset.sum_congr rfl fun i _=>(map_zsmul g _ _).symm

lemma along_injection {Y:SSet.{u}} (f:Y ⟶ X)
    (hi:Function.Injective (f.app (op ⦋n⦌))) (x:Co X K (n+1))
    (hx:back f K (n+1) x∈bounds Y K (n+1)):
    ∃ z:Co X K n, ∀ a∈Set.range (f.app (op ⦋n+1⦌)), cob X K n z a=x a:=by
  obtain ⟨b,hb⟩:=(boundS _).mp hx
  let z:=Function.extend (f.app (op ⦋n⦌)) b (0:Co X K n)
  have hz:back f K n z=b:=funext (fun a=>hi.extend_apply _ _ a)
  refine ⟨z,?_⟩
  rintro _ ⟨a,rfl⟩
  exact congrFun (show back f K (n+1) (cob X K n z)=back f K (n+1) x by
    rw [back_cob,hz,hb]) a
end Raw
namespace Raw
open SSet Finset Model
variable {B D:Type} [AddCommGroup B] [AddCommGroup D]
  {K:Type} [Field K] {n:ℕ}

def CyclicLocal (B:Type) [AddCommGroup B]:Prop:=
  ∀ s:Finset B, ∃ φ:ℤ →+ B, Function.Injective φ∧∀ a∈s, a∈Set.range φ

lemma change_inj (φ:D →+ B) (h:Function.Injective φ) (n:ℕ):
    Function.Injective ((changeRep.{u} φ 1 true).app (op ⦋n⦌)):=by
  intro a b he
  apply Subtype.ext
  funext x
  apply h
  have e:(convertForm φ a).val=(convertForm φ b).val:=
    congrArg Subtype.val he
  exact congrFun e x

lemma finite_lift (h:CyclicLocal B) (s:Finset ((K₁.{u} B) _⦋n⦌)):
    ∃ φ:ℤ →+ B, Function.Injective φ ∧
      ∀ a∈s, a∈Set.range ((changeRep.{u} φ 1 true).app (op ⦋n⦌)):=by
  classical
  choose t ht using boundaryMap_surj.{u} B 0 n
  let vals (a:(K₁.{u} B) _⦋n⦌):=
    Finset.univ.image (fun i:Fin (n+1)=>(t a).val (stdSimplex.obj₀Equiv.symm i))
  obtain ⟨φ,hφ,e⟩:=h (s.biUnion vals)
  refine ⟨φ,hφ,?_⟩
  intro a ha
  let z:forms (Δ[n]:SSet.{u}) ℤ 0 false:=
    ⟨fun v=>Function.invFun φ ((t a).val v),by
      change _∈NCo _ _ 0;rw [NCo]; exact Submodule.mem_top⟩
  have he:changeCoeff φ _ 0 z.val=(t a).val:=by
    funext v
    apply Function.invFun_eq
    apply e
    refine mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨stdSimplex.obj₀Equiv v,mem_univ _,?_⟩⟩
    rw [Equiv.symm_apply_apply]
  refine ⟨diffForms z,Eq.trans ?_ (ht a)⟩
  apply Subtype.ext
  change changeCoeff φ _ 1 (cob _ ℤ 0 z.val)=cob _ B 0 (t a).val
  rw [← coeff_cob,he]

lemma cyclic_bounds (h:CyclicLocal B) (x:Co (K₁.{u} B) K (n+2))
    (hx:cob (K₁ B) K (n+2) x=0):x∈bounds (K₁ B) K (n+2):=by
  apply locally_bounds
  intro s
  obtain ⟨φ,hi,hs⟩:=finite_lift h s
  let f:=changeRep.{u} φ 1 true
  obtain ⟨z,hz⟩:=along_injection f (change_inj φ hi _) x
    (line_bounds _ (back_closed f hx))
  exact ⟨z,fun a ha=>hz a (hs a ha)⟩
end Raw
namespace Raw
open SSet Model
variable {B:Type} [AddCommGroup B] {K:Type} [Field K]

lemma closed_top (n:ℕ) (φ:B →+ K):cob (Rep.{u} B n true) K n (topClass n φ)=0:=by
  rw [topClass,coeff_cob,show cob (Rep B n true) B n (read (𝟙 _))=0 from
    form_closed (recover (𝟙 _)),map_zero]

lemma K₁_exterior (h:CyclicLocal B) (φ:B →+ K) (hv:∃ a, φ a≠0)
    (hd:∀ ψ:B →+ K, ∃ c:K, ψ=c•φ):
    Exterior (topClass.{u} 1 φ) where
  pos:=by decide
  conn:=rep_zero B K 0 true
  closed:=closed_top 1 φ
  nonzero c hc:=by
    obtain ⟨a,ha⟩:=hv
    have e:c * φ a=0:=K₁_faithful (c•φ) hc a
    exact (mul_eq_zero.mp e).resolve_right ha
  span x hx:=by
    obtain ⟨ψ,rfl⟩:=K₁_cycle x hx
    obtain ⟨c,rfl⟩:=hd ψ
    exact ⟨c,show c•topClass 1 φ - c•topClass 1 φ∈bounds _ K 1 by
      rw [sub_self]; exact Submodule.zero_mem _⟩
  rest n hn ne x hx:=by
    obtain ⟨k,rfl⟩:∃ k, n=k+2:=⟨n-2,by omega⟩
    exact cyclic_bounds h x hx

lemma K₁_acyclic (h:CyclicLocal B) (hd:∀ ψ:B →+ K, ψ=0):
    Acyclic (K₁.{u} B) K:=by
  refine ⟨(rep_zero B K 0 true).2,?_⟩
  rintro (_|n) x hx
  · obtain ⟨ψ,rfl⟩:=K₁_cycle x hx
    rw [hd ψ]
    exact Submodule.zero_mem _
  exact cyclic_bounds h x hx
end Raw
namespace Raw
open SSet Finset Model

def Denom (A:Type) [CommRing A]:Prop:=
  ∀ a:A, ∃ n:ℕ, IsUnit (n:A)∧∃ k:ℤ, (n:A)*a=(k:A)
variable {A:Type} [CommRing A] {K:Type} [Field K]

lemma Denom.common (h:Denom A) (s:Finset A):
    ∃ n:ℕ, IsUnit (n:A)∧∀ a∈s, ∃ k:ℤ, (n:A)*a=(k:A):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,by rw [Nat.cast_one]; exact isUnit_one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n,hn,e⟩:=ih
    obtain ⟨m,hm,k,hk⟩:=h a
    refine ⟨n*m,by rw [Nat.cast_mul]; exact hn.mul hm,?_⟩
    intro y hy
    rcases mem_insert.mp hy with he|hy
    · subst y
      exact ⟨(n:ℤ)*k,by rw [Nat.cast_mul,mul_assoc,hk,Int.cast_mul,Int.cast_natCast]⟩
    obtain ⟨l,hl⟩:=e y hy
    exact ⟨(m:ℤ)*l,by rw [Nat.cast_mul,mul_comm (n:A),mul_assoc,hl,Int.cast_mul,
      Int.cast_natCast]⟩

lemma Denom.cyclic [CharZero A] (h:Denom A):CyclicLocal A:=by
  intro s
  obtain ⟨n,⟨u,hu⟩,e⟩:=h.common s
  let φ:ℤ →+ A:=
    { toFun k:=(k:A)*(↑u⁻¹:A)
      map_zero':=by rw [Int.cast_zero,zero_mul]
      map_add' k l:=by rw [Int.cast_add,add_mul] }
  have hφ (k:ℤ):φ k * (n:A)=(k:A):=by
    change (k:A)*(↑u⁻¹:A)*(n:A)=_
    rw [← hu,mul_assoc,Units.inv_mul,mul_one]
  refine ⟨φ,?_,?_⟩
  · intro k l he
    have h':(k:A)=(l:A):=by rw [← hφ k,← hφ l,he]
    exact_mod_cast h'
  · intro a ha
    obtain ⟨k,hk⟩:=e a ha
    refine ⟨k,?_⟩
    apply (show IsUnit (n:A) from ⟨u,hu⟩).mul_left_inj.mp
    rw [hφ,mul_comm a,hk]

lemma Denom.dual (h:Denom A) (f:A →+* K) (ψ:A →+ K):
    ψ=ψ 1•f.toAddMonoidHom:=by
  ext a
  obtain ⟨n,hn,k,e⟩:=h a
  have he:(n:K) * ψ a=(k:K) * ψ 1:=by
    have t:=congrArg ψ e
    rw [← nsmul_eq_mul,show (k:A)=k•(1:A) by rw [zsmul_eq_mul,mul_one],
      map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul] at t
    exact t
  have hu:IsUnit (n:K):=by simpa only [map_natCast] using hn.map f
  have hf:=congrArg f e
  rw [map_mul,map_natCast,map_intCast] at hf
  change ψ a=ψ 1 * f a
  apply mul_left_cancel₀ hu.ne_zero
  rw [he,mul_comm (ψ 1),← mul_assoc,hf]

lemma no_dual (n:ℕ) (ha:IsUnit (n:A)) (hk:(n:K)=0) (ψ:A →+ K):
    ψ=0:=by
  ext x
  obtain ⟨u,hu⟩:=ha
  let y:=(↑u⁻¹:A)*x
  have e:(n:A)*y=x:=by unfold y; rw [← hu,← mul_assoc,Units.mul_inv,one_mul]
  change ψ x=0
  rw [← e,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,hk,zero_mul]

lemma denom_rat:Denom ℚ:=by
  intro q
  refine ⟨q.den,isUnit_iff_ne_zero.mpr (by exact_mod_cast q.den_ne_zero),q.num,?_⟩
  simp

lemma Denom.exterior [CharZero A] (h:Denom A) (f:A →+* K):
    Exterior (topClass.{u} 1 f.toAddMonoidHom):=
  K₁_exterior h.cyclic _ ⟨1,show f 1≠0 by rw [map_one];exact one_ne_zero⟩
    (fun ψ=>⟨ψ 1,h.dual f ψ⟩)

lemma Denom.acyclic [CharZero A] (h:Denom A) (n:ℕ) (ha:IsUnit (n:A)) (hk:(n:K)=0):
    Acyclic (K₁.{u} A) K:=
  K₁_acyclic h.cyclic (no_dual n ha hk)
end Raw
namespace Raw
open Model

lemma Denom.periodic {A:Type} [CommRing A] [CharZero A] {K:Type} [Field K]
    (h:Denom A) (f:A →+* K):Periodic (topClass.{u} 2 f.toAddMonoidHom):=
  periodic_K _ (h.exterior f)

lemma Denom.acyclic_all {A:Type} [CommRing A] [CharZero A] {K:Type} [Field K]
    (h:Denom A) (n:ℕ) (ha:IsUnit (n:A)) (hk:(n:K)=0) (m:ℕ):
    Acyclic (Rep.{u} A (m+1) true) K:=by
  induction m with
  | zero=>exact h.acyclic n ha hk
  | succ m ih=>exact acyclic_K ih
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory Finset
open Omega (seg seg_val simplex_ext sigma_val eps)
variable {X Y:SSet.{u}} {K:Type} [Field K] {n p q:ℕ}

abbrev cyl (X:SSet.{u}):=X⊗Δ[1]

def slice (i:Fin (n+1)) (a:X _⦋n⦌):(cyl X) _⦋n+1⦌:=
  (X.σ i a,stdSimplex.objMk₁.{u} i.succ.castSucc)

def strip (i:ℕ) (a:X _⦋n⦌):(cyl X) _⦋n+1⦌:=
  slice ⟨min i n,by omega⟩ a

lemma strip_hi (i:ℕ) (a:X _⦋n⦌) (hi:i ≤ n):
    strip i a=slice ⟨i,by omega⟩ a:=by
  unfold strip
  congr 1
  exact Fin.ext (min_eq_left hi)

def slant (X:SSet.{u}) (K:Type) [Field K] (n:ℕ):
    Co (cyl X) K (n+1) →ₗ[K] Co X K n where
  toFun x a:=∑ i:Fin (n+1), eps i.val•x (slice i a)
  map_add' x y:=by
    funext a
    simp only [Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c x:=by
    funext a
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun i _=>smul_comm (eps i.val) c _

lemma slant_range (x:Co (cyl X) K (n+1)) (a:X _⦋n⦌):
    slant X K n x a=∑ i∈range (n+1), eps i•x (strip i a):=by
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ i:Fin (n+1), eps i.val•x (slice i a))=_
  apply sum_congr rfl
  intro i _
  rw [strip_hi _ _ (by omega)]

def cyl_path (X:SSet.{u}):SSet.Homotopy (ι₀:X ⟶ cyl X) ι₁:=
  mkPath _ _ (𝟙 _) (Category.comp_id _) (Category.comp_id _)

lemma slant_prism (x:Co (cyl X) K (n+1)):
    slant X K n x=prism (cyl_path X).toSimplicialObjectHomotopy x:=by
  funext a
  rfl

lemma slant_bd (x:Co (cyl X) K (n+1)):
    slant X K (n+1) (cob _ K (n+1) x) =
      back ι₁ K (n+1) x - back ι₀ K (n+1) x - cob X K n (slant X K n x):=by
  rw [slant_prism,slant_prism,prism_succ]

lemma prism_zero {f g:X ⟶ Y} (H:SimplicialObject.Homotopy f g)
    (x:Co Y K 0):
    prism H (cob Y K 0 x)=back g K 0 x - back f K 0 x:=by
  funext a
  have h0:Y.δ (0:Fin 2) (H.h 0 a)=g.app _ a:=
    ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero 0) a
  have h1:Y.δ (Fin.last 1) (H.h (Fin.last 0) a)=f.app _ a:=
    ConcreteCategory.congr_hom (H.h_last_comp_δ_last 0) a
  rw [prism,Fin.sum_univ_one,cob_point,Fin.sum_univ_two]
  change (1:ℤ)•((1:ℤ)•x (Y.δ (0:Fin 2) (H.h 0 a)) +
    (-1:ℤ)•x (Y.δ (Fin.last 1) (H.h (Fin.last 0) a)))=_
  rw [h0,h1,one_smul,one_smul,neg_one_smul,← sub_eq_add_neg]
  rfl

lemma slant_zero (x:Co (cyl X) K 0):
    slant X K 0 (cob _ K 0 x)=back ι₁ K 0 x - back ι₀ K 0 x:=by
  rw [slant_prism,prism_zero]

lemma slant_back (f:X ⟶ Y) (x:Co (cyl Y) K (n+1)):
    back f K n (slant Y K n x)=slant X K n (back (f ▷ Δ[1]) K (n+1) x):=by
  funext a
  change (∑ i:Fin (n+1), eps i.val•x (slice i (f.app _ a))) =
    ∑ i:Fin (n+1), eps i.val•x ((f ▷ Δ[1]).app _ (slice i a))
  apply sum_congr rfl
  intro i _
  change eps i.val•x (Y.σ i (f.app _ a),stdSimplex.objMk₁.{u} i.succ.castSucc)=eps i.val•x (f.app _ (X.σ i a),stdSimplex.objMk₁.{u} i.succ.castSucc)
  rw [show f.app _ (X.σ i a)=Y.σ i (f.app _ a) from
    ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ i).op) a]
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory Finset
open Omega (seg seg_val simplex_ext sigma_val eps)
variable {X:SSet.{u}} {n p q:ℕ}

lemma interval_ext {x y:(Δ[1]:SSet.{u}) _⦋n⦌}
    (h:∀ i, x i=0↔y i=0):x=y:=by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change x i=y i
  specialize h i
  omega

lemma tstep (i:Fin (n+1)) (k:Fin (n+2)):
    stdSimplex.objMk₁.{u} i.succ.castSucc k=0↔k.val ≤ i.val:=by
  rw [stdSimplex.objMk₁_apply_eq_zero_iff]
  change k.val < i.val+1↔_
  omega

lemma cut_early₁ (h:p ≤ n) (i:ℕ) (hi:i ≤ p) (a:X _⦋n⦌):
    (cyl X).map (seg (n+1) 0 (p+1)).op (strip i a) =
      strip i (X.map (seg n 0 p).op a):=by
  rw [strip_hi _ _ (by omega),strip_hi _ _ hi]
  let j:Fin (n+1):=⟨i,by omega⟩
  let k:Fin (p+1):=⟨i,by omega⟩
  apply Prod.ext
  · change X.map (seg (n+1) 0 (p+1)).op (X.map (SimplexCategory.σ j).op a) =
      X.map (SimplexCategory.σ k).op (X.map (seg n 0 p).op a)
    have e:seg (n+1) 0 (p+1)≫SimplexCategory.σ j =
        SimplexCategory.σ k≫seg n 0 p:=by
      apply simplex_ext
      intro t
      change ((SimplexCategory.σ j).toOrderHom ((seg (n+1) 0 (p+1)).toOrderHom t)).val =
        ((seg n 0 p).toOrderHom ((SimplexCategory.σ k).toOrderHom t)).val
      rw [sigma_val,seg_val,seg_val,sigma_val]
      simp only [j,k]
      split_ifs <;> omega
    have he:=congrArg (fun f=>X.map f.op a) e
    simp only [op_comp,X.map_comp] at he
    exact he
  · apply interval_ext
    intro t
    change stdSimplex.objMk₁.{u} j.succ.castSucc ((seg (n+1) 0 (p+1)).toOrderHom t)=0 ↔
      stdSimplex.objMk₁.{u} k.succ.castSucc t=0
    rw [tstep,tstep,seg_val]
    dsimp [j,k];omega

lemma cut_early₂ (h:p+1+q=n) (i:ℕ) (hi:i ≤ p) (a:X _⦋n⦌):
    (cyl X).map (seg (n+1) (p+1) (q+1)).op (strip i a) =
      ι₁.app _ (X.map (seg n p (q+1)).op a):=by
  rw [strip_hi _ _ (by omega)]
  let j:Fin (n+1):=⟨i,by omega⟩
  apply Prod.ext
  · change X.map (seg (n+1) (p+1) (q+1)).op (X.map (SimplexCategory.σ j).op a) =
      X.map (seg n p (q+1)).op a
    have e:seg (n+1) (p+1) (q+1)≫SimplexCategory.σ j=seg n p (q+1):=by
      apply simplex_ext
      intro t
      change ((SimplexCategory.σ j).toOrderHom ((seg (n+1) (p+1) (q+1)).toOrderHom t)).val =
        ((seg n p (q+1)).toOrderHom t).val
      rw [sigma_val,seg_val,seg_val]
      dsimp [j];split <;> omega
    rw [← e,op_comp,X.map_comp];rfl
  · apply interval_ext
    intro t
    change stdSimplex.objMk₁.{u} j.succ.castSucc ((seg (n+1) (p+1) (q+1)).toOrderHom t)=0↔(1:Fin 2)=0
    rw [tstep,seg_val]
    dsimp [j];omega
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory Finset
open Omega (seg seg_val simplex_ext sigma_val eps)
variable {X:SSet.{u}} {n p q:ℕ}

lemma cut_late₁ (h:p+1+q=n) (i:ℕ) (hi:i ≤ q) (a:X _⦋n⦌):
    (cyl X).map (seg (n+1) 0 (p+1)).op (strip (p+1+i) a) =
      ι₀.app _ (X.map (seg n 0 (p+1)).op a):=by
  rw [strip_hi _ _ (by omega)]
  let j:Fin (n+1):=⟨p+1+i,by omega⟩
  apply Prod.ext
  · change X.map (seg (n+1) 0 (p+1)).op (X.map (SimplexCategory.σ j).op a) =
      X.map (seg n 0 (p+1)).op a
    have e:seg (n+1) 0 (p+1)≫SimplexCategory.σ j=seg n 0 (p+1):=by
      apply simplex_ext
      intro t
      change ((SimplexCategory.σ j).toOrderHom ((seg (n+1) 0 (p+1)).toOrderHom t)).val =
        ((seg n 0 (p+1)).toOrderHom t).val
      rw [sigma_val,seg_val,seg_val]
      dsimp [j];split <;> omega
    rw [← e,op_comp,X.map_comp];rfl
  · apply interval_ext
    intro t
    change stdSimplex.objMk₁.{u} j.succ.castSucc ((seg (n+1) 0 (p+1)).toOrderHom t)=0 ↔
      (0:Fin 2)=0
    rw [tstep,seg_val]
    dsimp [j];omega

lemma cut_late₂ (h:p+1+q=n) (i:ℕ) (hi:i ≤ q) (a:X _⦋n⦌):
    (cyl X).map (seg (n+1) (p+1) (q+1)).op (strip (p+1+i) a) =
      strip i (X.map (seg n (p+1) q).op a):=by
  rw [strip_hi _ _ (by omega),strip_hi _ _ hi]
  let j:Fin (n+1):=⟨p+1+i,by omega⟩
  let k:Fin (q+1):=⟨i,by omega⟩
  apply Prod.ext
  · change X.map (seg (n+1) (p+1) (q+1)).op (X.map (SimplexCategory.σ j).op a) =
      X.map (SimplexCategory.σ k).op (X.map (seg n (p+1) q).op a)
    have e:seg (n+1) (p+1) (q+1)≫SimplexCategory.σ j =
        SimplexCategory.σ k≫seg n (p+1) q:=by
      apply simplex_ext
      intro t
      change ((SimplexCategory.σ j).toOrderHom ((seg (n+1) (p+1) (q+1)).toOrderHom t)).val =
        ((seg n (p+1) q).toOrderHom ((SimplexCategory.σ k).toOrderHom t)).val
      rw [sigma_val,seg_val,seg_val,sigma_val]
      dsimp [j,k];split_ifs <;> omega
    have he:=congrArg (fun f=>X.map f.op a) e
    simp only [op_comp,X.map_comp] at he
    exact he
  · apply interval_ext
    intro t
    change stdSimplex.objMk₁.{u} j.succ.castSucc ((seg (n+1) (p+1) (q+1)).toOrderHom t)=0 ↔
      stdSimplex.objMk₁.{u} k.succ.castSucc t=0
    rw [tstep,tstep,seg_val]
    dsimp [j,k];omega
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory Finset
open Omega (seg eps eps_mul eps_succ eps_sq)
variable {X:SSet.{u}} {K:Type} [Field K] {n p q:ℕ}

lemma mul_at (x:Co X K p) (y:Co X K q) (a:X _⦋n⦌):
    mul n x y a=x (X.map (seg n 0 p).op a) * y (X.map (seg n p q).op a):=rfl

lemma slant_mul (h:p+1+q=n) (x:Co (cyl X) K (p+1)) (y:Co (cyl X) K (q+1)):
    slant X K n (mul (n+1) x y) =
      mul n (slant X K p x) (back ι₁ K (q+1) y) +
      eps (p+1)•mul n (back ι₀ K (p+1) x) (slant X K q y):=by
  funext a
  rw [slant_range,Pi.add_apply,Pi.smul_apply,mul_at,mul_at,slant_range,slant_range,
    sum_mul,mul_sum,Finset.smul_sum,show range (n+1)=range (p+1+(q+1)) by rw [← Nat.add_assoc,h]]
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have e:i ≤ p:=by simpa using mem_range.mp hi
    rw [mul_at,cut_early₁ (by omega) i e,cut_early₂ h i e,smul_mul_assoc]
    rfl
  · apply sum_congr rfl
    intro i hi
    have e:i ≤ q:=by simpa using mem_range.mp hi
    rw [mul_at,cut_late₁ h i e,cut_late₂ h i e,eps_mul,mul_smul,mul_smul_comm]
    rfl
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory Finset
open Omega (seg eps eps_mul eps_succ eps_sq)
variable {X Y:SSet.{u}} {K:Type} [Field K] {n p q:ℕ}

def baseπ (X:SSet.{u}):cyl X ⟶ X:=fst _ _
def squareπ (X:SSet.{u}):cyl (cyl X) ⟶ X:=baseπ _≫baseπ _

structure Square (X:SSet.{u}) where
  H:cyl (cyl X) ⟶ X
  h0:ι₀≫H=baseπ X
  h1:ι₁≫H=baseπ X
  v0:(ι₀ ▷ Δ[1])≫H=baseπ X
  v1:(ι₁ ▷ Δ[1])≫H=baseπ X
namespace Square
variable (S:Square X)

def P (x:Co X K (n+1)):=
  slant (cyl X) K n (back S.H K (n+1) x - back (squareπ X) K (n+1) x)

def D (x:Co X K (n+2)):=slant X K n (S.P x)

lemma horizontal (j:cyl X ⟶ cyl (cyl X)) (hj:j≫S.H=baseπ X)
    (e:j≫squareπ X=baseπ X) (x:Co X K n):
    back j K n (back S.H K n x - back (squareπ X) K n x)=0:=by
  rw [map_sub,← back_comp,← back_comp,e,hj,sub_self]

lemma vertical (j:X ⟶ cyl X) (hj:(j ▷ Δ[1])≫S.H=baseπ X)
    (e:(j ▷ Δ[1])≫squareπ X=baseπ X) (x:Co X K (n+1)):
    back j K n (S.P x)=0:=by
  rw [P,slant_back,map_sub,← back_comp,← back_comp,e,hj,sub_self,map_zero]

lemma vleft (x:Co X K (n+1)):back ι₀ K n (S.P x)=0:=
  S.vertical _ S.v0 rfl x

lemma vright (x:Co X K (n+1)):back ι₁ K n (S.P x)=0:=
  S.vertical _ S.v1 rfl x

lemma P_cob (x:Co X K (n+1)):
    S.P (cob X K (n+1) x)=-cob (cyl X) K n (S.P x):=by
  rw [P,back_cob,back_cob,← map_sub,slant_bd,S.horizontal _ S.h1 rfl,
    S.horizontal _ S.h0 rfl,sub_self,zero_sub]
  rfl

lemma D_cob (x:Co X K (n+2)):
    S.D (cob X K (n+2) x)=cob X K n (S.D x):=by
  rw [D,P_cob,map_neg,slant_bd,vright,vleft,sub_self,zero_sub,neg_neg]
  rfl

lemma D_cob_one (x:Co X K 1):S.D (cob X K 1 x)=0:=by
  rw [D,P_cob,map_neg,slant_zero,vright,vleft,sub_self,neg_zero]

lemma D_nat (T:Square Y) (f:X ⟶ Y)
    (hf:S.H≫f=((f ▷ Δ[1]) ▷ Δ[1])≫T.H) (x:Co Y K (n+2)):
    S.D (back f K (n+2) x)=back f K n (T.D x):=by
  rw [D,D,P,P,slant_back,slant_back,map_sub (back ((f ▷ Δ[1]) ▷ Δ[1]) K _),← back_comp,← back_comp,hf,back_comp]
  rfl

lemma D_sub (x y:Co X K (n+2)):S.D (x-y)=S.D x - S.D y:=by
  unfold D P
  rw [map_sub (back S.H K _),map_sub (back (squareπ X) K _),sub_sub_sub_comm,map_sub,map_sub]

lemma D_scale (c:K) (x:Co X K (n+2)):S.D (c•x)=c•S.D x:=by
  unfold D P
  have back_scale {Y:SSet.{u}} (f:Y ⟶ X) (c:K) (x:Co X K (n+2)):
      back f K (n+2) (c•x)=c•back f K (n+2) x:=rfl
  rw [back_scale,back_scale,← smul_sub,map_smul,map_smul]

lemma D_fixed (f:X ⟶ Y) (h:S.H≫f=squareπ X≫f) (x:Co Y K (n+2)):
    S.D (back f K (n+2) x)=0:=by
  rw [D,P,← back_comp,← back_comp,h,sub_self,map_zero,map_zero]
end Square
end Raw
namespace Raw.Square
open SSet MonoidalCategory CartesianMonoidalCategory Finset
open Omega (seg eps eps_mul eps_succ eps_sq)
variable {X:SSet.{u}} {K:Type} [Field K] {n p q:ℕ}
variable (S:Square X)

lemma P_mul (e:p+1+q=n) (x:Co X K (p+1)) (y:Co X K (q+1)):
    S.P (mul (n+1) x y) =
      mul n (S.P x) (back (baseπ X) K (q+1) y) +
      eps (p+1)•mul n (back (baseπ X) K (p+1) x) (S.P y):=by
  unfold P
  rw [map_sub,mul_back,mul_back,slant_mul e,slant_mul e,
    ← back_comp,← back_comp,← back_comp,← back_comp,S.h0,S.h1,
    show (ι₀:cyl X ⟶ _)≫squareπ X=baseπ X from rfl,
    show (ι₁:cyl X ⟶ _)≫squareπ X=baseπ X from rfl,
    map_sub,map_sub,mul_subL,mul_subR,smul_sub]
  abel

lemma D_mul (e:p+2+q=n) (x:Co X K (p+2)) (y:Co X K (q+2)):
    S.D (mul (n+2) x y) =
      mul n (S.D x) y + mul n x (S.D y):=by
  unfold D
  rw [S.P_mul (p:=p+1) (q:=q+1) (show p+1+1+(q+1)=n+1 by omega),map_add,map_zsmul,
    slant_mul (p:=p) (q:=q+1) (show p+1+(q+1)=n by omega),slant_mul (p:=p+1) (q:=q) (show p+1+1+q=n by omega),
    vleft,vright,mul_zL,mul_zR,smul_zero,add_zero,zero_add,smul_smul,eps_sq,one_smul,
    ← back_comp,← back_comp,show (ι₀:X ⟶ _)≫baseπ X=𝟙 _ from rfl,
    show (ι₁:X ⟶ _)≫baseπ X=𝟙 _ from rfl,back_id,back_id]
end Raw.Square
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory

def coordI (X:SSet.{u}):Co (cyl X) ℚ 0:=
  fun s=>if s.2 0=0 then 0 else 1

def timeI (X:SSet.{u}):=cob (cyl X) ℚ 0 (coordI X)

lemma timeI_normal (X:SSet.{u}):timeI X∈NCo (cyl X) ℚ 1:=
  norm_cob _ (by rw [NCo];exact Submodule.mem_top)

lemma coordI_0 (X:SSet.{u}):back ι₀ ℚ 0 (coordI X)=0:=rfl
lemma coordI_1 (X:SSet.{u}):back ι₁ ℚ 0 (coordI X)=1:=rfl

lemma timeI_0 (X:SSet.{u}):back ι₀ ℚ 1 (timeI X)=0:=by
  rw [timeI,back_cob,coordI_0,map_zero]

lemma timeI_1 (X:SSet.{u}):back ι₁ ℚ 1 (timeI X)=0:=by
  rw [timeI,back_cob,coordI_1]
  funext a
  rw [cob_point,Fin.sum_univ_two]
  change (1:ℤ)•(1:ℚ) + (-1:ℤ)•(1:ℚ)=0
  simp

lemma timeI_slant (X:SSet.{u}):slant X ℚ 0 (timeI X)=1:=by
  rw [timeI,slant_zero,coordI_0,coordI_1,sub_zero]

lemma timeI_nat {X Y:SSet.{u}} (f:X ⟶ Y):
    back (f ▷ Δ[1]) ℚ 1 (timeI Y)=timeI X:=by
  rw [timeI,back_cob]
  rfl

def area (X:SSet.{u}):Co (cyl (cyl X)) ℚ 2:=
  mul 2 (timeI (cyl X)) (back (baseπ _) ℚ 1 (timeI X))

lemma area_closed (X:SSet.{u}):cob _ ℚ 2 (area X)=0:=
  closed_prod (a:=timeI (cyl X)) (b:=back (baseπ _) ℚ 1 (timeI X)) (cob_cob _) (by rw [← back_cob,timeI,cob_cob,map_zero])

lemma area_normal (X:SSet.{u}):area X∈NCo _ ℚ 2:=
  norm_prod _ _ (timeI_normal _) (norm_back _ (timeI_normal _))

lemma area_nat {X Y:SSet.{u}} (f:X ⟶ Y):
    back ((f ▷ Δ[1]) ▷ Δ[1]) ℚ 2 (area Y)=area X:=by
  rw [area,mul_back,timeI_nat,← back_comp,
    show ((f ▷ Δ[1]) ▷ Δ[1])≫baseπ (cyl Y)=baseπ (cyl X)≫(f ▷ Δ[1]) from rfl,
    back_comp,timeI_nat]
  rfl

lemma area_h0 (X:SSet.{u}):back ι₀ ℚ 2 (area X)=0:=by
  rw [area,mul_back,timeI_0,mul_zL]

lemma area_h1 (X:SSet.{u}):back ι₁ ℚ 2 (area X)=0:=by
  rw [area,mul_back,timeI_1,mul_zL]

lemma area_v0 (X:SSet.{u}):back (ι₀ ▷ Δ[1]) ℚ 2 (area X)=0:=by
  rw [area,mul_back,← back_comp,
    show (ι₀ ▷ Δ[1])≫baseπ (cyl X)=baseπ X≫ι₀ from rfl,
    back_comp,timeI_0,map_zero,mul_zR]

lemma area_v1 (X:SSet.{u}):back (ι₁ ▷ Δ[1]) ℚ 2 (area X)=0:=by
  rw [area,mul_back,← back_comp,
    show (ι₁ ▷ Δ[1])≫baseπ (cyl X)=baseπ X≫ι₁ from rfl,
    back_comp,timeI_1,map_zero,mul_zR]

lemma area_slant (X:SSet.{u}):slant X ℚ 0 (slant (cyl X) ℚ 1 (area X))=1:=by
  rw [area,slant_mul (p:=0) (q:=0) rfl,timeI_0,mul_zL,smul_zero,add_zero,
    timeI_slant,mul_oneL,← back_comp,
    show ι₁≫baseπ (cyl X)=𝟙 _ from rfl,back_id,timeI_slant]
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory
variable {X Y Z:SSet.{u}} {B:Type} [AddCommGroup B] {r:ℕ} {b:Bool}

lemma read_comp (f:X ⟶ Y) (g:Y ⟶ Rep B r b):
    read (f≫g)=back f B r (read g):=rfl

lemma hom_eq {f g:X ⟶ Rep B r b} (e:read f=read g):f=g:=
  represent.injective (Subtype.ext e)
variable {f:X ⟶ Rep B (r+1) true}

lemma fiber_ext {g h:Y ⟶ fiber f} (e:g≫drop f=h≫drop f)
    (a:back g B r (read (auxiliary f))=back h B r (read (auxiliary f))):g=h:=by
  have ha:g≫auxiliary f=h≫auxiliary f:=hom_eq a
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  have h₁:=ConcreteCategory.congr_hom (NatTrans.congr_app e n) x
  have h₂:=ConcreteCategory.congr_hom (NatTrans.congr_app ha n) x
  exact Subtype.ext (Prod.ext h₁ h₂)

def bundlePair (g:Y ⟶ X) (a:Y ⟶ Rep B r false)
    (h:g≫f=a≫boundaryMap B r):Y ⟶ fiber f where
  app n:=↾(fun y=>⟨(g.app n y,a.app n y),
    ConcreteCategory.congr_hom (NatTrans.congr_app h n) y⟩)
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro x
    have h₁:=ConcreteCategory.congr_hom (g.naturality i) x
    have h₂:=ConcreteCategory.congr_hom (a.naturality i) x
    exact Subtype.ext (Prod.ext h₁ h₂)

lemma lift_cob (g:Y ⟶ X) (t:Co Y B r) (ht:t∈NCo Y B r)
    (e:cob Y B r t=back g B (r+1) (read f)):
    ∃ h:Y ⟶ fiber f, h≫drop f=g∧back h B r (read (auxiliary f))=t:=by
  let a:forms Y B r false:=⟨t,ht⟩
  have h:g≫f=classify a≫boundaryMap B r:=by
    rw [← classify_diff]
    apply hom_eq
    exact e.symm.trans (congrArg Subtype.val (recover_classify (diffForms a))).symm
  refine ⟨bundlePair g (classify a) h,?_,?_⟩
  · apply NatTrans.ext;funext n;apply ConcreteCategory.hom_ext;intro x;rfl
  · exact congrArg Subtype.val (recover_classify a)
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory
variable {X Y:SSet.{u}}

abbrev K₃:=Rep.{u} ℚ 3 true
abbrev track (f:X ⟶ K₃):=read (auxiliary (d:=2) f)

lemma sweep_exists (f:X ⟶ K₃):
    ∃ H:cyl (cyl (fiber (d:=2) f)) ⟶ fiber f, H≫drop f=squareπ _≫drop f ∧
      back H ℚ 2 (track f)=area _ + back (squareπ _) ℚ 2 (track f):=by
  apply lift_cob
  · exact Submodule.add_mem _ (area_normal _) (norm_back _ (form_normal (recover _)))
  · rw [map_add,area_closed,zero_add,← back_cob,track,fiber_equation,back_comp]

def sweep (f:X ⟶ K₃):=(sweep_exists f).choose

lemma sweep_drop (f:X ⟶ K₃):sweep f≫drop f=squareπ _≫drop f:=
  (sweep_exists f).choose_spec.1

lemma sweep_track (f:X ⟶ K₃):
    back (sweep f) ℚ 2 (track f)=area _ + back (squareπ _) ℚ 2 (track f):=
  (sweep_exists f).choose_spec.2

lemma sweep_side (f:X ⟶ K₃) (j:cyl (fiber (d:=2) f) ⟶ cyl (cyl (fiber f)))
    (e:j≫squareπ _=baseπ _) (hj:back j ℚ 2 (area _)=0):
    j≫sweep f=baseπ _:=by
  apply fiber_ext
  · rw [Category.assoc,sweep_drop,← Category.assoc,e]
  · change back (j≫sweep f) ℚ 2 (track f)=_
    rw [back_comp,sweep_track,map_add,hj,zero_add,← back_comp,e]

def sweepSquare (f:X ⟶ K₃):Square (fiber (d:=2) f) where
  H:=sweep f
  h0:=sweep_side f _ rfl (area_h0 _)
  h1:=sweep_side f _ rfl (area_h1 _)
  v0:=sweep_side f _ rfl (area_v0 _)
  v1:=sweep_side f _ rfl (area_v1 _)

lemma sweep_class (f:X ⟶ K₃):
    (sweepSquare f).D (track f)=1:=by
  change slant _ ℚ 0 (slant _ ℚ 1 (back (sweep f) ℚ 2 (track f) -
    back (squareπ _) ℚ 2 (track f)))=1
  rw [sweep_track,add_sub_cancel_right,area_slant]

lemma sweep_nat (f:X ⟶ K₃) (g:Y ⟶ K₃) (a:X ⟶ Y)
    (i:fiber (d:=2) f ⟶ fiber (d:=2) g)
    (hd:i≫drop g=drop f≫a) (ht:back i ℚ 2 (track g)=track f):
    sweep f≫i=((i ▷ Δ[1]) ▷ Δ[1])≫sweep g:=by
  have e:((i ▷ Δ[1]) ▷ Δ[1])≫squareπ _=squareπ _≫i:=rfl
  apply fiber_ext
  · rw [Category.assoc,hd,← Category.assoc,sweep_drop,Category.assoc,
      Category.assoc _ (sweep g),sweep_drop,← Category.assoc _ (squareπ _),e,Category.assoc,hd]
  · change back (sweep f≫i) ℚ 2 (track g) =
      back (((i ▷ Δ[1]) ▷ Δ[1])≫sweep g) ℚ 2 (track g)
    rw [back_comp,ht,sweep_track,back_comp _ (sweep g),sweep_track,map_add,area_nat,
      ← back_comp _ (squareπ _),e,back_comp,ht]
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {K:Type} [Field K] {r:ℕ}

lemma Periodic.up {f:X ⟶ Y} (i:IsoCoh K f) {u:Co Y K r}
    (hu:cob Y K r u=0) (h:Periodic (back f K r u)):Periodic u where
  pos:=h.pos
  conn:=HZero.up i h.conn
  closed:=hu
  low n hn he a ha:=i.1 n a ha (h.low n hn he _ (back_closed f ha))
  inj p n he x hx hb:=by
    have e:=bound_back f hb
    rw [mul_back] at e
    exact i.1 p x hx (h.inj p n he _ (back_closed f hx) e)
  onto p n he y hy:=by
    obtain ⟨x,hx,hb⟩:=h.onto p n he _ (back_closed f hy)
    obtain ⟨z,hz,hc⟩:=i.2 p x hx
    refine ⟨z,hz,i.1 n _ ?_ ?_⟩
    · rw [map_sub,mul_bd he,hz,hu,mul_zL,mul_zR,smul_zero,add_zero,hy,sub_self]
    · have e:=(bounds X K n).add_mem (bound_mulL he hc (back_closed f hu)) hb
      rw [mul_subL,sub_add_sub_cancel] at e
      rw [map_sub,mul_back]
      exact e
end Raw
namespace Raw.Square
open SSet
variable {X:SSet.{u}} {n:ℕ} (S:Square X)

lemma D_bound {x:Co X ℚ (n+2)} (h:x∈bounds X ℚ (n+2)):
    S.D x∈bounds X ℚ n:=by
  obtain ⟨y,rfl⟩:=(boundS _).mp h
  cases n with
  | zero=>rw [S.D_cob_one]; exact Submodule.zero_mem _
  | succ n=>rw [S.D_cob]; exact bound_cob _

lemma D_closed {x:Co X ℚ (n+2)} (h:cob X ℚ (n+2) x=0):
    cob X ℚ n (S.D x)=0:=by
  rw [← D_cob,h,D,P,map_zero,map_zero,sub_self,map_zero,map_zero]

def coeff:ℕ → ℚ
  | 0=>1
  | 1=>1
  | n+2=>coeff n + 1

lemma coeff_pos:∀ n, 0 < coeff n
  | 0=>one_pos
  | 1=>one_pos
  | n+2=>add_pos (coeff_pos n) one_pos

lemma eigen {t:Co X ℚ 2} (ht:Periodic t) (e:S.D t=1):
    ∀ n (x:Co X ℚ n), cob X ℚ n x=0 →
    S.D (mul (n+2) x t) - coeff n•x∈bounds X ℚ n
  | 0, x, hx=>by
    obtain ⟨c,rfl⟩:=ht.conn.2 x hx
    rw [show (fun _=>c:Co X ℚ 0)=c•(1:Co X ℚ 0) from
      funext (fun _=>(mul_one c).symm),mul_sL,mul_oneL,D_scale,e,coeff,one_smul,sub_self]
    exact Submodule.zero_mem _
  | 1, x, hx=>by
    have b:=ht.low 1 (by decide) (by decide) x hx
    exact (bounds X ℚ 1).sub_mem (S.D_bound (bound_mulL rfl b ht.closed))
      ((bounds X ℚ 1).smul_mem _ b)
  | n+2, x, hx=>by
    obtain ⟨y,hy,hb⟩:=ht.onto n (n+2) rfl x hx
    have hu:=(bounds X ℚ n).sub_mem (eigen ht e n y hy) (S.D_bound hb)
    rw [D_sub,sub_sub_sub_cancel_left] at hu
    have hv:=(bounds X ℚ (n+2)).add_mem (bound_mulL rfl hu ht.closed)
      ((bounds X ℚ (n+2)).smul_mem (coeff n) hb)
    rw [mul_subL,mul_sL,smul_sub,sub_add_sub_cancel] at hv
    rw [S.D_mul (p:=n) (q:=0) rfl,e,mul_oneR,coeff,add_smul,one_smul,add_sub_add_right_eq_sub]
    exact hv

lemma D_inject {t:Co X ℚ 2} (ht:Periodic t) (e:S.D t=1)
    (x:Co X ℚ (n+2)) (hx:cob X ℚ (n+2) x=0)
    (hb:S.D x∈bounds X ℚ n):x∈bounds X ℚ (n+2):=by
  obtain ⟨y,hy,hc⟩:=ht.onto n (n+2) rfl x hx
  have hu:=(bounds X ℚ n).sub_mem (S.D_bound hc) (S.eigen ht e n y hy)
  rw [D_sub,sub_sub_sub_cancel_left] at hu
  have hv:=(bounds X ℚ n).smul_mem (coeff n)⁻¹ ((bounds X ℚ n).add_mem hu hb)
  rw [sub_add_cancel,inv_smul_smul₀ (coeff_pos n).ne'] at hv
  have hw:=(bounds X ℚ (n+2)).sub_mem (bound_mulL rfl hv ht.closed) hc
  rw [sub_sub_cancel] at hw
  exact hw

lemma D_onto {t:Co X ℚ 2} (ht:Periodic t) (e:S.D t=1)
    (x:Co X ℚ n) (hx:cob X ℚ n x=0):
    ∃ z:Co X ℚ (n+2), cob X ℚ (n+2) z=0∧S.D z - x∈bounds X ℚ n:=by
  refine ⟨(coeff n)⁻¹•mul (n+2) x t,?_,?_⟩
  · rw [field_scalar,mul_bd rfl,hx,ht.closed,mul_zL,mul_zR,smul_zero,add_zero,smul_zero]
  have hu:=(bounds X ℚ n).smul_mem (coeff n)⁻¹ (S.eigen ht e n x hx)
  rw [smul_sub,inv_smul_smul₀ (coeff_pos n).ne'] at hu
  rw [D_scale]
  exact hu
end Raw.Square
namespace Model.Arrow
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]
  {F C E:Complex.{u} J K}

abbrev cone (a:Arrow C E):Complex.{u} J K:=⟨a.terms,a.diff,a.diff_sq⟩
variable (b:Arrow F C) (a:Arrow C E)

def Null:Prop:=∀ X n (x:F.VAt X n), a.send X n (b.send X n x)=0

def lane:∀ n, F.V n ⟶ a.cone.V n
  | 0=>b.f 0
  | n+1=>b.f (n+1)≫putL _ _

def wall (h:Null b a):Arrow F a.cone where
  f:=lane b a
  comm n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    change (b.send X.unop (n+1) (F.δ X.unop n x), (0:E.VAt X.unop n)) =
      (a.diff n).app (op X.unop) ((lane b a n).app X x)
    rw [b.comm_apply]
    cases n with
    | zero =>
      change _=(a.diff 0).app (op X.unop) (b.send X.unop 0 x)
      rw [a.diff₀]
      exact Prod.ext rfl (h X.unop 0 x).symm
    | succ n =>
      change _=(a.diff (n+1)).app (op X.unop) (b.send X.unop (n+1) x,0)
      rw [a.diff₁]
      refine Prod.ext rfl ?_
      change 0=a.send X.unop (n+1) (b.send X.unop (n+1) x) - E.δ X.unop n 0
      rw [h,map_zero,sub_self]

lemma cone_extend {S:J → Prop} (hc:∀ n, Extend S (C.V n))
    (he:∀ n, Extend S (E.V n)):∀ n, Extend S (a.cone.V n)
  | 0=>hc 0
  | n+1=>extend_pair _ _ (hc (n+1)) (he n)

lemma cone_bounds (X:J) {n:ℕ} (x:C.VAt X n) (h:E.B X n (a.send X n x)):
    a.cone.B X (n+1) (C.δ X n x,0):=by
  cases n with
  | zero =>
    refine ⟨x,?_⟩
    change (a.diff 0).app (op X) x=_
    rw [a.diff₀]
    exact Prod.ext rfl h
  | succ n =>
    obtain ⟨y,hy⟩:=h
    refine ⟨(x,y),?_⟩
    change (a.diff (n+1)).app (op X) (x,y)=_
    rw [a.diff₁]
    exact Prod.ext rfl (sub_eq_zero.mpr hy.symm)

lemma cone_acyclic (X:J) (hi:∀ n (x:C.VAt X (n+1)),
    C.δ X (n+1) x=0 → E.B X (n+1) (a.send X (n+1) x) → C.B X (n+1) x)
    (hs:a.Cover X) (n:ℕ) (v:a.cone.VAt X (n+1))
    (hv:a.cone.δ X (n+1) v=0):a.cone.B X (n+1) v:=by
  change C.VAt X (n+1) × E.VAt X n at v
  obtain ⟨x,y⟩:=v
  change (a.diff (n+1)).app (op X) (x,y)=0 at hv
  rw [diff₁] at hv
  have hx:C.δ X _ x=0:=congrArg Prod.fst hv
  have he:a.send X _ x=E.δ X _ y:=sub_eq_zero.mp (congrArg Prod.snd hv)
  obtain ⟨t,ht⟩:=hi n x hx ⟨y,he.symm⟩
  obtain ⟨r,hr,hr'⟩:=hs n (y - a.send X n t) (by
    rw [map_sub,← comm_apply,ht,he,sub_self])
  have e:C.δ X n (r+t)=x:=by rw [map_add,hr,ht,zero_add]
  rw [show a.send X n r - (y - a.send X n t)=a.send X n (r+t) - y by rw [map_add]; abel] at hr'
  cases n with
  | zero =>
    refine ⟨r+t,?_⟩
    change (a.diff 0).app (op X) (r+t)=_
    rw [diff₀]
    exact Prod.ext e (sub_eq_zero.mp hr')
  | succ n =>
    obtain ⟨s,hs⟩:=hr'
    refine ⟨(r+t,s),?_⟩
    change (a.diff (n+1)).app (op X) (r+t,s)=_
    rw [diff₁]
    exact Prod.ext e (switch_sub hs.symm)
end Model.Arrow
namespace Model
open SSet Raw
variable {S:SSet.{u}} (f:S ⟶ K₃)

abbrev TC:=coComplex ℚ (total f)
abbrev DL:=delayed (TC f) 2
abbrev proj3:=pullCo ℚ (family_drop f)
abbrev sqX (X:Over S):=sweepSquare (X.hom≫f)

def diffOp (n:ℕ):(TC f).V (n+2) ⟶ (TC f).V n where
  app X:=ModuleCat.ofHom {
    toFun:=(sqX f X.unop).D
    map_add' x y:=by
      have h:=(sqX f X.unop).D_sub (x+y) y
      erw [add_sub_cancel_right] at h
      exact (sub_eq_iff_eq_add.mp h.symm)
    map_smul' a x:=(sqX f X.unop).D_scale a x }
  naturality X Z i:=by
    apply ConcreteCategory.hom_ext
    intro x
    exact (sqX f Z.unop).D_nat (sqX f X.unop) (liftOver f i.unop)
      (sweep_nat _ _ i.unop.left _ rfl rfl) x

def down:∀ n, (TC f).V n ⟶ (DL f).V n
  | 0=>0
  | 1=>0
  | n+2=>diffOp f n≫putBlock (TC f) (rfl:n+2=n+2)

def act:Arrow (TC f) (DL f) where
  f:=down f
  comm n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    match n with
    | 0 =>
      exact (block_void (C:=TC f) (X:=X.unop) (n:=1) (r:=2) (by decide) _).trans
        (block_void (C:=TC f) (X:=X.unop) (n:=1) (r:=2) (by decide) _).symm
    | 1 =>
      apply block_ext (C:=TC f) (X:=X.unop) (show 0+2=2 from rfl)
      exact (sqX f X.unop).D_cob_one x
    | n+2 =>
      apply block_ext (C:=TC f) (X:=X.unop) (show (n+1)+2=n+2+1 by omega)
      exact (sqX f X.unop).D_cob x

lemma act_at {n:ℕ} (X:Over S) (x:(TC f).VAt X (n+2)):
    (act f).send X (n+2) x n ⟨rfl⟩=(sqX f X).D x:=rfl

lemma act_zero:Arrow.Null (proj3 f) (act f):=by
  intro X n x
  match n with
  | 0=>rfl
  | 1=>rfl
  | n+2 =>
    apply block_ext (C:=TC f) (X:=X) (show n+2=n+2 from rfl)
    exact (sqX f X).D_fixed (drop (X.hom≫f)) (sweep_drop _) x

abbrev test3:=Arrow.wall (proj3 f) (act f) (act_zero f)
end Model
namespace Model
open SSet Raw
variable {S:SSet.{u}} (f:S ⟶ K₃)

lemma local_track (X:Over S) (h:standard X):
    ∃ t:Co ((total f).obj X) ℚ 2, Periodic t∧(sqX f X).D t=1:=by
  obtain ⟨n,v,rfl⟩:=h
  let g:=v≫f
  obtain ⟨a,ha⟩:=trivial_over g (standard_cones n)
  let z:=read a
  let t:=track g - back (drop g) ℚ 2 z
  have hz:cob (Δ[n]:SSet.{u}) ℚ 2 z=read g:=by
    have h:=recover_diff a
    rw [ha] at h
    exact congrArg Subtype.val h.symm
  have ht:cob (fiber g) ℚ 2 t=0:=by
    unfold t; rw [map_sub,track,fiber_equation,← back_cob,hz,sub_self]
  let i:=atVertex n (Rep ℚ 2 true)≫translation g a ha
  have hi:IsoCoh ℚ i:=(atVertex_iso ℚ n _).comp (translation_iso g a ha ℚ)
  refine ⟨t,Periodic.up hi ht ?_,?_⟩
  · have e:back i ℚ 2 t=topClass 2 (RingHom.id ℚ).toAddMonoidHom:=by
      unfold i t track z
      rw [back_comp,translation_read]
      rfl
    rw [e]
    exact denom_rat.periodic (RingHom.id ℚ)
  · change (sweepSquare g).D (track g - back (drop g) ℚ 2 z)=1
    rw [Square.D_sub,sweep_class,Square.D_fixed _ _ (sweep_drop g),sub_zero]

lemma act_covers (X:Over S) (h:standard X):(act f).Cover X:=by
  obtain ⟨t,ht,e⟩:=local_track f X h
  intro n a ha
  change Block (TC f) X 2 n at a
  by_cases hn:n < 2
  · refine ⟨0,map_zero _,?_⟩
    rw [map_zero,block_void hn a,sub_self]
    exact Complex.zeroB _ _ _
  obtain ⟨k,rfl⟩:∃ k, n=k+2:=⟨n-2,by omega⟩
  have hc:cob ((total f).obj X) ℚ k (a k ⟨rfl⟩)=0:=
    congrArg (fun b:Block (TC f) X 2 (k+3)=>b (k+1) ⟨by omega⟩) ha
  obtain ⟨x,hx,hb⟩:=(sqX f X).D_onto ht e _ hc
  refine ⟨x,hx,?_⟩
  exact (delayB (C:=TC f) (X:=X) (r:=2) (n:=k+2) _ (show k+2=k+2 from rfl)).mpr
    ((bound_model (total f) X _).mpr hb)

lemma act_reflects (X:Over S) (h:standard X) (n:ℕ) (x:(TC f).VAt X (n+1))
    (hx:(TC f).δ X (n+1) x=0) (hb:(DL f).B X (n+1) ((act f).send X (n+1) x)):
    (TC f).B X (n+1) x:=by
  obtain ⟨t,ht,e⟩:=local_track f X h
  apply (bound_model (total f) X _).mpr
  cases n with
  | zero=>exact ht.low 1 (by decide) (by decide) x hx
  | succ n =>
    have he:=(delayB (C:=TC f) (X:=X) (r:=2) (n:=n+2) _ (show n+2=n+2 from rfl)).mp hb
    exact (sqX f X).D_inject ht e x hx ((bound_model (total f) X _).mp he)
end Model
namespace Model
open SSet Raw
variable {S:SSet.{u}} (f:S ⟶ K₃)

lemma track_quasi:∀ X, (test3 f).Quasi X:=by
  apply Arrow.globalise _ standard (base_extend ℚ S)
    ((act f).cone_extend (total_extend ℚ f) (extend_delay (C:=TC f) (total_extend ℚ f) 2))
  intro X h
  obtain ⟨t,ht,_⟩:=local_track f X h
  have hx:Acyclic X.left ℚ:=by
    obtain ⟨n,v,rfl⟩:=h
    exact acyclic_cones (standard_cones n) ℚ
  apply Arrow.of_both
  · rintro (_|n) a ha hb
    · obtain ⟨c,rfl⟩:=hx.1 _ ha
      have hc:c=0:=congrFun
        (show back (drop (X.hom≫f)) ℚ 0 (fun _=>c)=0 from hb) ht.conn.1.some
      subst c
      rfl
    · exact (bound_model (underlying S) X _).mpr (hx.2 n _ ha)
  · rintro (_|n) v hv
    · change Co ((total f).obj X) ℚ 0 at v
      have hc:cob ((total f).obj X) ℚ 0 v=0:=
        congrArg Prod.fst (((act f).diff₀ X v).symm.trans hv)
      obtain ⟨c,rfl⟩:=ht.conn.2 v hc
      refine ⟨fun _=>c,const_closed c,?_⟩
      exact sub_self _
    · refine ⟨0,map_zero _,?_⟩
      rw [map_zero,zero_sub]
      exact (act f).cone_acyclic X (act_reflects f X h) (act_covers f X h) n (-v)
        (by rw [map_neg,hv,neg_zero])

lemma track_exact (X:Over S) (n:ℕ) (z:(base ℚ S).VAt X (n+1))
    (hz:(base ℚ S).δ X (n+1) z=0)
    (x:(TC f).VAt X n) (hx:(TC f).δ X n x=(proj3 f).send X (n+1) z)
    (h:(DL f).B X n ((act f).send X n x)):
    (base ℚ S).B X (n+1) z:=by
  apply (test3 f).reflect X (track_quasi f X) _ _ hz
  have e:=(act f).cone_bounds X x h
  rw [hx] at e
  exact e
end Model
namespace Model
open SSet Raw

abbrev total3:=fiber.{u} (𝟙 K₃)
abbrev pi3:total3.{u} ⟶ K₃:=drop _
abbrev class3:Co K₃.{u} ℚ 3:=read (𝟙 _)
abbrev taut3:Co total3.{u} ℚ 2:=track (𝟙 _)
abbrev op3:=sweepSquare.{u} (𝟙 K₃)

lemma total3_null:Acyclic total3.{u} ℚ:=
  Acyclic.up (graph_iso ℚ 2 ℚ) (acyclic_cones (cone_cochains ℚ 2) ℚ)

lemma class3_closed:cob K₃.{u} ℚ 3 class3=0:=
  form_closed (recover (𝟙 K₃.{u}))

lemma taut3_d:cob total3.{u} ℚ 2 taut3=back pi3 ℚ 3 class3:=
  fiber_equation (𝟙 _)

lemma Dtaut:op3.{u}.D taut3=1:=sweep_class (𝟙 _)

lemma Dpi (x:Co K₃.{u} ℚ 2):op3.D (back pi3 ℚ 2 x)=0:=
  op3.D_fixed _ (sweep_drop _) x

lemma top3_elim {n:ℕ} (z:Co K₃.{u} ℚ (n+1)) (hz:cob _ ℚ _ z=0)
    (x:Co total3.{u} ℚ n) (hx:cob _ ℚ n x=back pi3 ℚ (n+1) z)
    (h:∀ (m:ℕ) (e:n=m+2), op3.D (show Co total3.{u} ℚ (m+2) from e ▸ x) ∈
      bounds total3 ℚ m):z∈bounds K₃ ℚ (n+1):=by
  let X:=Over.mk (𝟙 K₃.{u})
  apply (bound_model (underlying K₃) X z).mp
  apply track_exact (𝟙 K₃) X n z hz x hx
  match n with
  | 0=>exact Complex.zeroB _ _ _
  | 1=>exact Complex.zeroB _ _ _
  | m+2 =>
    exact (delayB (C:=TC (𝟙 K₃)) (X:=X) (r:=2) (n:=m+2) _ (show m+2=m+2 from rfl)).mpr
      ((bound_model (total (𝟙 K₃)) X _).mpr (h m rfl))

lemma top3_rest (n:ℕ) (hn:0 < n) (ne:n≠3) (z:Co K₃.{u} ℚ n)
    (hz:cob _ ℚ n z=0):z∈bounds K₃ ℚ n:=by
  obtain ⟨k,rfl⟩:∃ k, n=k+1:=⟨n-1,by omega⟩
  obtain ⟨x,hx⟩:=(boundS _).mp (total3_null.2 k _ (back_closed pi3 hz))
  apply top3_elim z hz x hx
  rintro m rfl
  apply total3_null.pos (by omega)
  rw [← Square.D_cob,hx]
  exact op3.D_fixed _ (sweep_drop _) z

lemma top3_span (z:Co K₃.{u} ℚ 3) (hz:cob _ ℚ 3 z=0):
    ∃ c:ℚ, c•class3 - z∈bounds K₃ ℚ 3:=by
  obtain ⟨x,hx⟩:=(boundS _).mp (total3_null.2 2 _ (back_closed pi3 hz))
  have he:cob total3 ℚ 0 (op3.D x)=0:=by
    rw [← Square.D_cob,hx]
    exact op3.D_fixed _ (sweep_drop _) z
  obtain ⟨c,hc⟩:=total3_null.1 _ he
  refine ⟨c,top3_elim _ ?_ (c•taut3 - x) ?_ ?_⟩
  · rw [map_sub,field_scalar,class3_closed,hz,smul_zero,sub_self]
  · rw [map_sub,field_scalar,taut3_d,hx,map_sub,back_scale]
  · intro m em
    obtain rfl:m=0:=by omega
    change op3.D (c•taut3 - x)∈bounds total3 ℚ 0
    rw [bound0,Square.D_sub,Square.D_scale,Dtaut,hc,sub_eq_zero]
    exact funext fun _=>mul_one c

lemma top3_nonzero (c:ℚ) (h:c•class3.{u}∈bounds K₃ ℚ 3):c=0:=by
  obtain ⟨a,ha⟩:=(boundS _).mp h
  have he:cob total3 ℚ 2 (c•taut3 - back pi3 ℚ 2 a)=0:=by
    rw [map_sub,field_scalar,taut3_d,← back_cob,ha,back_scale,sub_self]
  have hv:=op3.D_bound (total3_null.2 1 _ he)
  rw [bound0,Square.D_sub,Square.D_scale,Dtaut,Dpi,sub_zero] at hv
  let o:=(graph.{u} ℚ 2).app (op ⦋0⦌) (0:forms (Δ[0]:SSet.{u}) ℚ 2 false)
  exact (mul_one c).symm.trans (congrFun hv o)

lemma exterior_3:Exterior (topClass.{u} 3 (RingHom.id ℚ).toAddMonoidHom) where
  pos:=by decide
  conn:=rep_zero ℚ ℚ 2 true
  closed:=class3_closed
  nonzero:=top3_nonzero
  span:=top3_span
  rest:=top3_rest

lemma periodic_4:Periodic (topClass.{u} 4 (RingHom.id ℚ).toAddMonoidHom):=
  periodic_K _ exterior_3
end Model
namespace Raw
open SSet
variable {A:Type} [AddCommGroup A] {K:Type} [Field K] {n:ℕ}

abbrev K₂ (A:Type) [AddCommGroup A]:=Rep.{u} A 2 true
abbrev flipForm (A:Type) [AddCommGroup A] (n:ℕ):=
  ↥(forms (Δ[n]:SSet.{u}) A 2 true)

def flipK (A:Type) [AddCommGroup A]:K₂.{u} A ⟶ K₂ A where
  app m:=↾(fun a:forms (stdSimplex.obj m.unop) A 2 true=>-a)
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact (res_neg (stdSimplex.map i.unop) a).symm

def fixK (A:Type) [AddCommGroup A]:K₂.{u} A ⟶ K₂ A where
  app m:=↾(fun _=>(0:forms (stdSimplex.obj m.unop) A 2 true))
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact (res_zero (stdSimplex.map i.unop)).symm

lemma flip_flip (A:Type) [AddCommGroup A]:flipK.{u} A≫flipK A=𝟙 _:=by
  apply NatTrans.ext; funext m;apply ConcreteCategory.hom_ext;intro a
  exact neg_neg (show forms (stdSimplex.obj m.unop) A 2 true from a)

lemma zero_flip (A:Type) [AddCommGroup A]:fixK.{u} A≫flipK A=fixK A:=by
  apply NatTrans.ext; funext m;apply ConcreteCategory.hom_ext;intro a
  exact (neg_zero:-(0:forms (stdSimplex.obj m.unop) A 2 true)=0)

lemma flip_zero (A:Type) [AddCommGroup A]:flipK.{u} A≫fixK A=fixK A:=by
  apply NatTrans.ext; funext m;apply ConcreteCategory.hom_ext;intro a;rfl

lemma quot_flip (A:Type) [AddCommGroup A]:
    flipK.{u} A≫quotientMap A=quotientMap A:=by
  apply NatTrans.ext; funext m;apply ConcreteCategory.hom_ext;intro a
  exact (orbit_eq _ _).mpr (Or.inr rfl)

lemma qinj (A:Type) [AddCommGroup A] (K:Type) [Field K] (n:ℕ):
    Function.Injective (back (quotientMap.{u} A) K n):=by
  intro x y e
  funext t
  obtain ⟨a,rfl⟩:=orbit_surj t
  exact congrFun e a

lemma qlift (x:Co (K₂.{u} A) K n) (h:back (flipK A) K n x=x):
    ∃ y, back (quotientMap A) K n y=x:=by
  let y:Co (QuotK.{u} A) K n:=Quotient.lift (fun a:flipForm.{u} A n=>x a) (by
    rintro a b (e|e)
    · rw [e]
    rw [e]; exact congrFun h b)
  exact ⟨y,rfl⟩

lemma quot_HZero (A:Type) [AddCommGroup A] (K:Type) [Field K]:
    HZero K (QuotK.{u} A):=by
  constructor
  · exact ⟨orbit (0:flipForm.{u} A 0)⟩
  · intro z hz
    obtain ⟨c,hc⟩:=(rep_zero A K 1 true).2 _ (back_closed (quotientMap A) hz)
    exact ⟨c,qinj A K 0 hc⟩

lemma even_bound (h:(2:K)≠0) (x:Co (QuotK.{u} A) K n)
    (hx:back (quotientMap A) K n x∈bounds (K₂ A) K n):
    x∈bounds (QuotK A) K n:=by
  cases n with
  | zero =>
    rw [bound0] at hx ⊢
    exact qinj A K 0 (hx.trans (map_zero _).symm)
  | succ n =>
    obtain ⟨z,hz⟩:=(boundS _).mp hx
    let t:=(2:K)⁻¹•(z + back (flipK A) K n z)
    have ht:back (flipK A) K n t=t:=by
      unfold t
      rw [back_scale,map_add,← back_comp,flip_flip,back_id,add_comm]
    obtain ⟨a,ha⟩:=qlift t ht
    refine (boundS _).mpr ⟨a,qinj A K _ ?_⟩
    rw [back_cob,ha]
    unfold t
    rw [field_scalar,map_add,← back_cob,hz,← back_comp,quot_flip,← two_smul K,
      inv_smul_smul₀ h]
end Raw
namespace Raw
open SSet
variable {A:Type} [CommRing A] [CharZero A] [IsDomain A] {K:Type} [Field K] {n:ℕ}

lemma sign_fixed (a:flipForm.{u} A n) (ha:-a=a):a=0:=by
  apply Subtype.ext
  funext t
  have h:-a.val t=a.val t:=congrFun (congrArg Subtype.val ha) t
  change a.val t=0
  apply mul_left_cancel₀ (show (2:A)≠0 by exact_mod_cast (by decide:(2:ℕ)≠0))
  rw [mul_zero,two_mul]
  change a.val t + a.val t=0
  exact neg_eq_iff_add_eq_zero.mp h

omit [CharZero A] [IsDomain A] in
lemma flip_sq (x:Co (K₂.{u} A) K n):
    back (flipK A) K n (back (flipK A) K n x)=x:=by
  rw [← back_comp,flip_flip,back_id]

lemma flip_solve (h2:(2:K)=0) (x:Co (K₂.{u} A) K n)
    (hx:back (flipK A) K n x=x) (hz:x (0:flipForm.{u} A n)=0):
    ∃ y:Co (K₂.{u} A) K n, back (flipK A) K n y - y=x:=by
  classical
  choose rep hrep using (orbit_surj (M:=flipForm.{u} A n))
  let y (a:flipForm.{u} A n):=if rep (orbit a)=a then x a else 0
  refine ⟨y,?_⟩
  funext a
  change flipForm.{u} A n at a
  change y (-a) - y a=x a
  have he:orbit (-a)=orbit a:=(orbit_eq _ _).mpr (Or.inr rfl)
  have hf:x (-a)=x a:=congrFun hx a
  by_cases ha:-a=a
  · rw [ha,sub_self,sign_fixed a ha,hz]
  unfold y
  rw [he,hf]
  rcases (orbit_eq _ _).mp (hrep (orbit a)) with e|e
  · rw [e,if_neg (Ne.symm ha),if_pos rfl,zero_sub]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,h2,zero_mul])
  · rw [e,if_pos rfl,if_neg ha,sub_zero]

lemma flip_primitive (h2:(2:K)=0) (h:Acyclic (K₂.{u} A) K)
    (n:ℕ) (x:Co (K₂.{u} A) K (n+1)) (hx:cob (K₂.{u} A) K (n+1) x=0)
    (he:back (flipK A) K (n+1) x=x):
    ∃ y, cob (K₂.{u} A) K n y=x∧back (flipK A) K n y=y:=by
  induction n with
  | zero =>
    obtain ⟨y,hy⟩:=(boundS _).mp (h.2 0 x hx)
    refine ⟨y,hy,?_⟩
    funext t
    exact congrArg y (show (flipK A).app _ t=t from
      (small_rep (by decide:0<2) _).trans (small_rep (by decide:0<2) t).symm)
  | succ n ih =>
    obtain ⟨y,hy⟩:=(boundS _).mp (h.2 _ x hx)
    let w:=back (flipK A) K (n+1) y - y
    have hw:cob (K₂.{u} A) K (n+1) w=0:=by
      unfold w;rw [map_sub,← back_cob,hy,he,sub_self]
    have ew:back (flipK A) K (n+1) w=w:=by
      have ht:-w=w:=neg_eq_iff_add_eq_zero.mpr (by rw [← two_smul K,h2,zero_smul])
      conv=>rhs;rw [← ht]
      unfold w; rw [map_sub,flip_sq,neg_sub]
    obtain ⟨b,hb,eb⟩:=ih w hw ew
    let b':=b - back (fixK A) K n b
    have hb':cob (K₂.{u} A) K n b'=w:=by
      unfold b' w at *
      rw [map_sub,← back_cob,hb,map_sub,← back_comp,zero_flip,sub_self,sub_zero]
    have eb':back (flipK A) K n b'=b':=by
      unfold b';rw [map_sub,eb,← back_comp,flip_zero]
    obtain ⟨a,ha⟩:=flip_solve h2 b' eb' (sub_self _)
    refine ⟨y-cob (K₂.{u} A) K n a,by rw [map_sub,hy,cob_cob,sub_zero],?_⟩
    rw [map_sub,back_cob,sub_eq_sub_iff_sub_eq_sub,← map_sub,ha,hb']

lemma flip_acyclic (h2:(2:K)=0) (h:Acyclic (K₂.{u} A) K):
    Acyclic (QuotK.{u} A) K:=by
  refine ⟨(quot_HZero A K).2,?_⟩
  intro n x hx
  obtain ⟨y,hy,ey⟩:=flip_primitive h2 h n _ (back_closed (quotientMap A) hx)
    (by rw [← back_comp,quot_flip])
  obtain ⟨z,hz⟩:=qlift y ey
  exact (boundS _).mpr ⟨z,qinj A K _ (by rw [back_cob,hz,hy])⟩
end Raw
namespace Raw
open SSet Model
variable {X:SSet.{u}} {K:Type} [Field K] {r:ℕ}

lemma Periodic.square_inj {u:Co X K 2} (h:Periodic u):InjectCup (mul 4 u u):=by
  intro p n e a ha hb
  have hm:cob X K (p+2) (mul (p+2) a u)=0:=closed_prod ha h.closed
  rw [← mul_assoc' (show p+2=p+2 from rfl) rfl (show p+2+2=n by omega)] at hb
  exact h.inj _ _ rfl a ha (h.inj _ n (by omega) _ hm hb)

lemma Periodic.square_span {u:Co X K 2} (h:Periodic u):SpanCup (mul 4 u u):=by
  intro p n e z hz
  obtain ⟨y,hy,he⟩:=h.onto (p+2) n (by omega) z hz
  obtain ⟨x,hx,hb⟩:=h.onto p (p+2) rfl y hy
  refine ⟨x,hx,?_⟩
  have ht:=(bounds X K n).add_mem (bound_mulL (show p+2+2=n by omega) hb h.closed) he
  rw [mul_subL,sub_add_sub_cancel,mul_assoc' rfl rfl (show p+2+2=n by omega)] at ht
  exact ht

lemma Periodic.third {u:Co X K 2} (h:Periodic u) (x:Co X K 3)
    (hx:cob X K 3 x=0):x∈bounds X K 3:=by
  obtain ⟨z,hz,hb⟩:=h.onto 1 3 rfl x hx
  have e:=(bounds X K 3).sub_mem (bound_mulL rfl
    (h.low 1 (by decide) (by decide) z hz) h.closed) hb
  rw [sub_sub_cancel] at e
  exact e
variable {A:Type} [CommRing A]

def qClass (f:A →+* K):Co (QuotK.{u} A) K 4:=
  changeCoeff f.toAddMonoidHom _ _ (read (squareMap A))

lemma qClass_pull (f:A →+* K):
    back (quotientMap.{u} A) K 4 (qClass f) =
      mul 4 (topClass 2 f.toAddMonoidHom) (topClass 2 f.toAddMonoidHom):=by
  funext a
  let h:forms (Δ[4]:SSet.{u}) A 2 true:=a
  let i:=Omega.seg 4 0 2
  let j:=Omega.seg 4 2 2
  let c:=yonedaEquiv (𝟙 (Δ[4]:SSet.{u}))
  change f (h.val ((Δ[4]:SSet.{u}).map i.op c) * h.val ((Δ[4]:SSet.{u}).map j.op c))=_
  rw [map_mul]
  rfl

lemma qClass_closed (f:A →+* K):cob (QuotK.{u} A) K 4 (qClass f)=0:=by
  rw [qClass,coeff_cob,show cob (QuotK A) A 4 (read (squareMap A))=0 from
    form_closed (recover (squareMap A)),map_zero]

lemma flip_top (f:A →+* K):
    back (flipK.{u} A) K 2 (topClass 2 f.toAddMonoidHom)=-topClass 2 f.toAddMonoidHom:=by
  funext a
  exact map_neg f (read (𝟙 (K₂ A)) a)
end Raw
namespace Raw
open SSet Model
variable {A:Type} [CommRing A] {K:Type} [Field K]
  (f:A →+* K) (h2:(2:K)≠0)
  (h:Periodic (topClass.{u} 2 f.toAddMonoidHom))
include h2 h

lemma quotient_low (x:Co (QuotK.{u} A) K 2)
    (hx:cob (QuotK A) K 2 x=0):x∈bounds (QuotK A) K 2:=by
  apply even_bound h2
  obtain ⟨c,hc⟩:=h.generator.span _ (back_closed (quotientMap A) hx)
  have hd:=bound_back (flipK A) hc
  rw [map_sub,back_scale,flip_top,smul_neg,← back_comp,quot_flip] at hd
  have he:=(bounds (K₂ A) K 2).smul_mem (-(2:K)⁻¹) ((bounds (K₂ A) K 2).add_mem hc hd)
  rw [show ∀ a b:Co (K₂ A) K 2, a - b + (-a - b)=-((2:K)•b) from
    fun a b=>by rw [two_smul];abel,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ h2] at he
  exact he

lemma quotient_onto:SpanCup (qClass.{u} f):=by
  intro p n e y hy
  obtain ⟨x,hx,he⟩:=h.square_span p n e _ (back_closed (quotientMap A) hy)
  rw [← qClass_pull] at he
  let z:=(2:K)⁻¹•(x + back (flipK A) K p x)
  have hz:cob (K₂ A) K p z=0:=by
    unfold z
    rw [field_scalar,map_add,← back_cob,hx,map_zero,add_zero,smul_zero]
  have ez:back (flipK A) K p z=z:=by
    unfold z;rw [back_scale,map_add,← back_comp,flip_flip,back_id,add_comm]
  obtain ⟨a,ha⟩:=qlift z ez
  refine ⟨a,qinj A K _ (by rw [back_cob,ha,hz,map_zero]),even_bound h2 _ ?_⟩
  rw [map_sub,mul_back,ha]
  have hd:=bound_back (flipK A) he
  rw [map_sub,mul_back,← back_comp (flipK A) (quotientMap A),quot_flip,← back_comp (flipK A) (quotientMap A),quot_flip] at hd
  have ht:=(bounds (K₂ A) K n).smul_mem (2:K)⁻¹ ((bounds (K₂ A) K n).add_mem he hd)
  rw [sub_add_sub_comm,← mul_addL,← two_smul K,smul_sub,inv_smul_smul₀ h2,← mul_sL] at ht
  exact ht

lemma quotient_periodic:Periodic (qClass.{u} f) where
  pos:=by decide
  conn:=quot_HZero A K
  closed:=qClass_closed f
  inj p n e x hx hb:=by
    have he:=bound_back (quotientMap A) hb
    rw [mul_back,qClass_pull] at he
    exact even_bound h2 _ (h.square_inj p n e _ (back_closed _ hx) he)
  onto:=quotient_onto f h2 h
  low n hn hl x hx:=by
    rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl
    · exact even_bound h2 _ (h.low 1 (by decide) (by decide) _ (back_closed _ hx))
    · exact quotient_low f h2 h x hx
    · exact even_bound h2 _ (h.third _ (back_closed _ hx))
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {K:Type} [Field K] {r:ℕ}

lemma Periodic.scale {u:Co X K r} (h:Periodic u) {c:K} (hc:c≠0):
    Periodic (c•u) where
  pos:=h.pos
  conn:=h.conn
  low:=h.low
  closed:=by rw [field_scalar,h.closed,smul_zero]
  inj p n e x hx hb:=by
    apply h.inj p n e x hx
    have he:=(bounds X K n).smul_mem c⁻¹ hb
    rw [mul_sR,inv_smul_smul₀ hc] at he
    exact he
  onto p n e y hy:=by
    obtain ⟨x,hx,he⟩:=h.onto p n e y hy
    refine ⟨c⁻¹•x,by rw [field_scalar,hx,smul_zero],?_⟩
    rw [mul_sL,mul_sR,inv_smul_smul₀ hc]
    exact he

lemma Periodic.adjust {u v:Co X K r} (h:Periodic u)
    (he:v - u∈bounds X K r):Periodic v where
  pos:=h.pos
  conn:=h.conn
  low:=h.low
  closed:=by
    have e:=bound_closed he
    rw [map_sub,h.closed,sub_zero] at e
    exact e
  inj p n e x hx hb:=by
    apply h.inj p n e x hx
    have hh:=(bounds X K n).sub_mem hb (bound_mulR e hx he)
    rw [mul_subR,sub_sub_cancel] at hh
    exact hh
  onto p n e y hy:=by
    obtain ⟨x,hx,hb⟩:=h.onto p n e y hy
    have hh:=(bounds X K n).add_mem (bound_mulR e hx he) hb
    rw [mul_subR,sub_add_sub_cancel] at hh
    exact ⟨x,hx,hh⟩

lemma Periodic.down {f:X ⟶ Y} (i:IsoCoh K f) (hp:Nonempty (X _⦋0⦌))
    {u:Co Y K r} (h:Periodic u):Periodic (back f K r u) where
  pos:=h.pos
  conn:=by
    refine ⟨hp,?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩:=i.2 0 a ha
    obtain ⟨c,rfl⟩:=h.conn.2 b hb
    exact ⟨c,(sub_eq_zero.mp ((bound0 _).mp e)).symm⟩
  closed:=back_closed f h.closed
  low n hn he a ha:=by
    obtain ⟨b,hb,e⟩:=i.2 n a ha
    have hv:=(bounds X K n).sub_mem (bound_back f (h.low n hn he b hb)) e
    rw [sub_sub_cancel] at hv
    exact hv
  inj p n e x hx hb:=by
    obtain ⟨y,hy,hc⟩:=i.2 p x hx
    have hm:=(bounds X K n).add_mem (bound_mulL e hc (back_closed f h.closed)) hb
    rw [mul_subL,sub_add_cancel,← mul_back] at hm
    have hv:=(bounds X K p).sub_mem (bound_back f (h.inj p n e y hy
      (i.1 _ _ (by rw [mul_bd e,hy,h.closed,mul_zL,mul_zR,smul_zero,add_zero]) hm))) hc
    rw [sub_sub_cancel] at hv
    exact hv
  onto p n e y hy:=by
    obtain ⟨z,hz,hc⟩:=i.2 n y hy
    obtain ⟨w,hw,he⟩:=h.onto p n e z hz
    have hh:=(bounds X K n).add_mem (bound_back f he) hc
    rw [map_sub,mul_back,sub_add_sub_cancel] at hh
    exact ⟨_,back_closed f hw,hh⟩
end Raw
namespace Model.Data
open SSet Raw Omega
variable {S:SSet.{u}} {K:Type} [Field K] {r n:ℕ} (W:Data K S r)
  (X:Over S)

lemma block_vanish (hi:InjectCup (W.U X)) (a:Co X.left K n) (b:R K X r n)
    (hc:cob X.left K n a + W.T' X n b=0) (hb:blockD b=0):
    (delayed (base K S) r).B X n b:=by
  by_cases hn:n < r
  · rw [block_void hn b]
    exact Complex.zeroB _ _ _
  obtain ⟨p,ep⟩:∃ p, p+r=n:=⟨n-r,by omega⟩
  apply (delayB b ep).mpr
  apply (bound_model (underlying S) X _).mpr
  apply hi p (n+1) (by omega) _ (block_closed X hb ep)
  have hu:W.T' X n b=eps p•Raw.mul (n+1) (b p ⟨ep⟩) (W.U X):=W.Tval ep b
  rw [hu] at hc
  refine (boundS _).mpr ⟨-(eps p•a),?_⟩
  rw [map_neg,map_zsmul,eq_neg_of_add_eq_zero_left hc,smul_neg,neg_neg,
    smul_smul,eps_sq,one_smul]

lemma cancel_first (hp:Periodic (W.U X)) (a:Co X.left K (n+1))
    (ha:cob X.left K (n+1) a=0):
    ∃ (s:R K X r n), blockD s=0∧a - W.T' X n s∈bounds X.left K (n+1):=by
  by_cases hn:n < r
  · refine ⟨0,map_zero ((delayed (base K S) r).δ X n),?_⟩
    rw [map_zero,sub_zero]
    exact hp.low _ (by omega) (by omega) a ha
  obtain ⟨p,e⟩:∃ p, p+r=n:=⟨n-r,by omega⟩
  obtain ⟨x,hx,he⟩:=hp.onto p (n+1) (by omega) a ha
  let s:R K X r n:=pack (C:=base K S) (X:=X) e (eps p•x)
  have es:s p ⟨e⟩=eps p•x:=rfl
  refine ⟨s,?_,?_⟩
  · apply block_ext (show p+1+r=n+1 by omega)
    exact (show cob X.left K p (eps p•x)=0 by rw [map_zsmul,hx,smul_zero])
  have hu:W.T' X n s=eps p•Raw.mul (n+1) (s p ⟨e⟩) (W.U X):=W.Tval e s
  rw [hu,es,mul_scale,smul_smul,eps_sq,one_smul,← neg_sub]
  exact Submodule.neg_mem _ he

lemma pair_vanish (hp:Periodic (W.U X)) (a:Co X.left K (n+1)) (b:R K X r (n+1))
    (h:W.twist.source.δ X (n+1) (a,b)=0):
    W.twist.source.B X (n+1) (a,b):=by
  obtain ⟨ha,hb⟩:=(W.closed_iff X a b).mp h
  obtain ⟨s,hs⟩:=W.block_vanish X hp.inj a b ha hb
  change R K X r n at s
  change blockD s=b at hs
  have hz:cob X.left K (n+1) (a - W.T' X n s)=0:=by
    have he:=W.cycleT X s
    rw [hs] at he
    rw [map_sub,sub_eq_zero]
    exact add_right_cancel (ha.trans he.symm)
  obtain ⟨t,ht,hc⟩:=W.cancel_first X hp _ hz
  obtain ⟨z,hz'⟩:=(boundS _).mp hc
  refine ⟨(z,s+t),?_⟩
  change (W.twist.diff n).app (op X) (z,s+t)=_
  erw [W.twist.diff_at X n z (s+t)]
  apply Prod.ext
  · change cob X.left K n z + W.T' X n (s+t)=a
    rw [map_add,hz'];abel
  · change (delayed (base K S) r).δ X n (s+t)=b
    rw [map_add]
    exact (congrArg₂ (· + ·) hs ht).trans (add_zero _)
end Model.Data
namespace Model.Data
open SSet Raw
variable {S:SSet.{u}} {K:Type} [Field K] {r:ℕ} (W:Data K S r)
  (X:Over S)

lemma acyclic_of_periodic (h:W.compare.Quasi X) (hr:0 < r)
    (hp:Periodic (W.U X)):Acyclic (W.Y.obj X) K:=by
  constructor
  · intro y hy
    obtain ⟨v,hv,he⟩:=W.compare.cover X h 0 y hy
    change Co X.left K 0 × R K X r 0 at v
    obtain ⟨a,b⟩:=v
    obtain ⟨ha,_⟩:=(W.closed_iff X a b).mp hv
    have e:W.P X 0 a + W.G' X 0 b - y=0:=he
    rw [block_void hr b,map_zero,add_zero] at e ha
    obtain ⟨c,rfl⟩:=hp.conn.2 _ ha
    exact ⟨c,(sub_eq_zero.mp e).symm⟩
  · intro n y hy
    obtain ⟨v,hv,he⟩:=W.compare.cover X h (n+1) y hy
    obtain ⟨z,hz⟩:=W.pair_vanish X hp v.1 v.2 hv
    have e:W.compare.send X (n+1) v - y∈bounds (W.Y.obj X) K (n+1):=
      (bound_model W.Y X _).mp he
    have hh:W.compare.send X (n+1) v=W.D.δ X n (W.compare.send X n z):=
      (congrArg (W.compare.send X (n+1)) hz).symm.trans (W.compare.comm_apply X n z)
    rw [hh] at e
    have t:=(bounds (W.Y.obj X) K (n+1)).sub_mem (bound_cob (W.compare.send X n z)) e
    erw [sub_sub_cancel] at t
    exact t
end Model.Data
namespace Model
open SSet Raw

lemma fiber_null {X:SSet.{u}} (f:X ⟶ Rep ℚ 4 true)
    (h:Periodic (read f)):Acyclic (fiber (d:=3) f) ℚ:=by
  let W:=principal (r:=3) f (RingHom.id ℚ).toAddMonoidHom
  let U:=Over.mk (𝟙 X)
  exact W.acyclic_of_periodic U (principal_quasi f _ exterior_3 U) (by decide) h
end Model
namespace Raw
open SSet
variable {X Y Z:SSet.{u}}

abbrev K₄:=Rep.{u} ℚ 4 true
abbrev Fm (n:SimplexCategoryᵒᵖ) (r:ℕ) (b:Bool):=
  ↥(forms (stdSimplex.{u}.obj n.unop) ℚ r b)

def atQ (f:X ⟶ K₄) {n} (x:X.obj n):Fm.{u} n 4 true:=f.app n x

lemma atQ_nat (f:X ⟶ K₄) {m n} (i:m ⟶ n) (x:X.obj m):
    atQ f (X.map i x)=res (stdSimplex.map i.unop) (atQ f x):=
  ConcreteCategory.congr_hom (f.naturality i) x
variable (f:X ⟶ K₄) (g:Y ⟶ K₄)

structure Triple (n:SimplexCategoryᵒᵖ) where
  a:X.obj n
  b:Y.obj n
  t:Fm.{u} n 3 false
  eqn:diffForms t=atQ f a + atQ g b

lemma triple_ext {n} {s t:Triple f g n}
    (ha:s.a=t.a) (hb:s.b=t.b) (ht:s.t=t.t):s=t:=by
  cases s; cases t; congr

def glueMap {m n} (i:m ⟶ n) (s:Triple f g m):Triple f g n where
  a:=X.map i s.a
  b:=Y.map i s.b
  t:=res (stdSimplex.map i.unop) s.t
  eqn:=by rw [← res_diff,s.eqn,res_add,atQ_nat,atQ_nat]

def Glue:SSet.{u} where
  obj:=Triple f g
  map i:=↾(glueMap f g i)
  map_id n:=by
    apply ConcreteCategory.hom_ext
    intro s
    have h:=ConcreteCategory.congr_hom ((Rep.{u} ℚ 3 false).map_id n) s.t
    have ha:=ConcreteCategory.congr_hom (X.map_id n) s.a
    have hb:=ConcreteCategory.congr_hom (Y.map_id n) s.b
    exact triple_ext _ _ ha hb h
  map_comp i j:=by
    apply ConcreteCategory.hom_ext
    intro s
    have h:=ConcreteCategory.congr_hom ((Rep.{u} ℚ 3 false).map_comp i j) s.t
    have ha:=ConcreteCategory.congr_hom (X.map_comp i j) s.a
    have hb:=ConcreteCategory.congr_hom (Y.map_comp i j) s.b
    exact triple_ext _ _ ha hb h

def leg₁:Glue f g ⟶ X where
  app _:=↾(fun s=>s.a)
  naturality _ _ _:=rfl

def leg₂:Glue f g ⟶ Y where
  app _:=↾(fun s=>s.b)
  naturality _ _ _:=rfl

def center:Glue f g ⟶ Rep ℚ 3 false where
  app _:=↾(fun s=>s.t)
  naturality _ _ _:=rfl

lemma center_eq:cob (Glue f g) ℚ 3 (read (center f g)) =
    back (leg₁ f g) ℚ 4 (read f) + back (leg₂ f g) ℚ 4 (read g):=by
  have he:=congrArg Subtype.val (recover_diff (center f g)).symm
  change cob (Glue f g) ℚ 3 (read (center f g))=read (center f g≫boundaryMap ℚ 3) at he
  rw [he]
  funext s
  exact congrFun (congrArg Subtype.val s.eqn) (yonedaEquiv (𝟙 _))

def interchange:Glue f g ⟶ Glue g f where
  app _:=↾(fun s=>⟨s.b,s.a,s.t,s.eqn.trans (add_comm _ _)⟩)
  naturality _ _ _:=rfl

lemma switch_iso (K:Type) [Field K]:IsoCoh K (interchange f g):=
  iso_of_inverse K _ (interchange g f)
    (by apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x;rfl)
    (by apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x;rfl)
end Raw
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory
variable {X Y:SSet.{u}} (f:X ⟶ K₄) (g:Y ⟶ K₄)
    (a:X ⟶ Rep ℚ 3 false) (ha:a≫boundaryMap ℚ 3=f)

lemma dsum {Z:SSet.{u}} (t z:forms Z ℚ 3 false):
    diffForms (t+z)=diffForms t + diffForms z:=Subtype.ext (map_add (cob Z ℚ 3) _ _)

lemma dsub {Z:SSet.{u}} (t z:forms Z ℚ 3 false):
    diffForms (t-z)=diffForms t - diffForms z:=Subtype.ext (map_sub (cob Z ℚ 3) _ _)

abbrev atA {n} (x:X.obj n):Fm.{u} n 3 false:=a.app n x

lemma atA_nat {m n} (i:m ⟶ n) (x:X.obj m):
    atA a (X.map i x)=res (stdSimplex.map i.unop) (atA a x):=
  ConcreteCategory.congr_hom (a.naturality i) x

abbrev yT {n} (x:(fiber (d:=3) g).obj n):Fm.{u} n 3 false:=x.val.2

def glueFrom (ha:a≫boundaryMap ℚ 3=f):X⊗fiber (d:=3) g ⟶ Glue f g where
  app n:=↾(fun s=>⟨s.1,s.2.val.1,atA a s.1 + yT g s.2,by
    rw [dsum]
    exact congrArg₂ (· + ·) (lift_eq f a ha s.1) s.2.property.symm⟩)
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro s
    refine triple_ext _ _ rfl rfl ?_
    change atA a (X.map i s.1) + res (stdSimplex.map i.unop) (yT g s.2) =
      res (stdSimplex.map i.unop) (atA a s.1 + yT g s.2)
    rw [atA_nat,res_add]

def glueTo (ha:a≫boundaryMap ℚ 3=f):Glue f g ⟶ X⊗fiber (d:=3) g where
  app n:=↾(fun s=>(s.a,⟨(s.b,s.t - atA a s.a),by
    change atQ g s.b=diffForms (s.t - atA a s.a)
    have he:diffForms (atA a s.a)=atQ f s.a:=lift_eq f a ha s.a
    rw [dsub,s.eqn,he,add_sub_cancel_left]⟩))
  naturality m n i:=by
    apply ConcreteCategory.hom_ext
    intro s
    refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
    change res (stdSimplex.map i.unop) s.t - atA a (X.map i s.a) =
      res (stdSimplex.map i.unop) (s.t - atA a s.a)
    rw [atA_nat,sub_eq_add_neg,sub_eq_add_neg,res_add,res_neg]

lemma glue_trivial (K:Type) [Field K]:IsoCoh K (glueFrom f g a ha):=by
  apply iso_of_inverse K _ (glueTo f g a ha)
  · apply NatTrans.ext;funext n;apply ConcreteCategory.hom_ext;intro s
    exact Prod.ext rfl (Subtype.ext (Prod.ext rfl (add_sub_cancel_left (atA a s.1) (yT g s.2))))
  · apply NatTrans.ext;funext n;apply ConcreteCategory.hom_ext;intro s
    refine triple_ext _ _ rfl rfl ?_
    change atA a s.a + (s.t - atA a s.a)=s.t
    abel
end Raw
namespace Model
open SSet Raw
variable {X Y:SSet.{u}} {K:Type} [Field K]
    (f:X ⟶ K₄) (g:Y ⟶ K₄)

lemma glabel {U V:Over X} (i:U ⟶ V) {n} (x:U.left.obj n):
    atQ (U.hom≫f) x=atQ (V.hom≫f) (i.left.app n x):=
  congrArg (fun y=>atQ f y) (over_w i x).symm

def glueLift {U V:Over X} (i:U ⟶ V):Glue (U.hom≫f) g ⟶ Glue (V.hom≫f) g where
  app n:=↾(fun s=>⟨i.left.app n s.a,s.b,s.t,s.eqn.trans
    (congrArg (· + atQ g s.b) (glabel f i s.a))⟩)
  naturality m n j:=by
    apply ConcreteCategory.hom_ext
    intro s
    have he:=ConcreteCategory.congr_hom (i.left.naturality j) s.a
    exact triple_ext _ _ he rfl rfl

def glueFamily:Over X ⥤ SSet.{u} where
  obj U:=Glue (U.hom≫f) g
  map:=glueLift f g
  map_id U:=by apply NatTrans.ext;funext n;apply ConcreteCategory.hom_ext;intro s;rfl
  map_comp i j:=by apply NatTrans.ext;funext n;apply ConcreteCategory.hom_ext;intro s;rfl

def family_leg:glueFamily f g ⟶ underlying X where
  app U:=leg₁ (U.hom≫f) g
  naturality _ _ _:=by apply NatTrans.ext;funext n;apply ConcreteCategory.hom_ext;intro s;rfl

def label {U:Over X} {n} (s:(Glue (U.hom≫f) g).obj n):(Glue f g).obj n:=
  ⟨U.hom.app n s.a,s.b,s.t,s.eqn⟩

lemma glue_extend (K:Type) [Field K] (n:ℕ):
    Extend standard (co K (glueFamily f g) n):=by
  apply over_extend K (glueFamily f g) n (fun i:(Glue f g) _⦋n⦌=>i.a)
    (fun U a=>label f g (U:=U) a) (fun _ a=>a.a)
  · exact fun _ _=>rfl
  · intro U a b he h
    exact triple_ext _ _ h (congrArg (fun s:(Glue f g) _⦋n⦌=>s.b) he)
      (congrArg (fun s:(Glue f g) _⦋n⦌=>s.t) he)
  · intro U i a h
    have he:atQ (U.hom≫f) a=atQ f i.a:=congrArg (fun t=>atQ f t) h
    exact ⟨⟨a,i.b,i.t,i.eqn.trans (congrArg (· + atQ g i.b) he.symm)⟩,
      triple_ext _ _ h rfl rfl,rfl⟩
  · exact fun {U V} i s=>triple_ext _ _ (over_w i s.a) rfl rfl
  · exact fun _ _=>rfl

lemma glue_iso (h:Acyclic (fiber (d:=3) g) K) (e:Nonempty (Y _⦋0⦌)):
    IsoCoh K (leg₁ f g):=by
  suffices ∀ U, IsoCoh K ((family_leg f g).app U) from this (Over.mk (𝟙 X))
  apply pull_global K standard _ (glue_extend f g K) (base_extend K X)
  rintro _ ⟨n,v,rfl⟩
  obtain ⟨a,ha⟩:=trivial_over (v≫f) (standard_cones n)
  let i:=atVertex n (fiber (d:=3) g)≫glueFrom (v≫f) g a ha
  have h':Acyclic (Glue (v≫f) g) K:=
    Acyclic.up ((atVertex_iso K n _).comp (glue_trivial _ _ _ ha K)) h
  obtain ⟨s,_⟩:=drop_surj (d:=3) g 0 e.some
  exact iso_null _ h' (acyclic_cones (standard_cones n) K) ⟨i.app _ s⟩

lemma glue_iso' (h:Acyclic (fiber (d:=3) f) K) (e:Nonempty (X _⦋0⦌)):
    IsoCoh K (leg₂ f g):=
  (switch_iso f g K).comp (glue_iso g f h e)
end Model
namespace Patch
variable {K:Type} [Field K]

def Alive (S:Allowed) (K:Type) [Field K]:=∀ n, S.ok n → (n:K)≠0
variable {S:Allowed} (h:Alive S K)

def red (_h:Alive S K) (x:loc S):K:=
  let n:=(clear S x).choose
  let a:=(clear S x).choose_spec.2.choose
  (a:K) / (n:K)

lemma red_spec (x:loc S) (n:ℕ) (_hn:S.ok n) (a:ℤ)
    (e:(n:loc S)*x=a):(n:K)*red h x=(a:K):=by
  let m:=(clear S x).choose
  let b:=(clear S x).choose_spec.2.choose
  have hm:S.ok m:=(clear S x).choose_spec.1
  have hb:(m:loc S)*x=b:=(clear S x).choose_spec.2.choose_spec
  have he:(m:loc S)*(a:loc S)=(n:loc S)*(b:loc S):=by
    rw [← e,← hb,mul_left_comm]
  have he':(m:ℤ)*a=(n:ℤ)*b:=by exact_mod_cast he
  have ht:(m:K)*(a:K)=(n:K)*(b:K):=by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun t:ℤ=>(t:K)) he'
  change (n:K)*((b:K)/(m:K))=_
  rw [← mul_div_assoc,← ht,mul_comm, mul_div_cancel_right₀ _ (h m hm)]

def reduce (h:Alive S K):loc S →+* K where
  toFun:=red h
  map_zero':=by simpa using red_spec h 0 1 S.one 0 (by simp)
  map_one':=by simpa using red_spec h 1 1 S.one 1 (by simp)
  map_add' x y:=by
    obtain ⟨m,hm,a,ha⟩:=clear S x
    obtain ⟨n,hn,b,hb⟩:=clear S y
    apply mul_left_cancel₀ (h _ (S.mul hm hn))
    rw [red_spec h _ _ (S.mul hm hn) ((n:ℤ)*a+(m:ℤ)*b) (by
      push_cast; rw [← ha,← hb];ring)]
    push_cast
    rw [← red_spec h x m hm _ ha,← red_spec h y n hn _ hb];ring
  map_mul' x y:=by
    obtain ⟨m,hm,a,ha⟩:=clear S x
    obtain ⟨n,hn,b,hb⟩:=clear S y
    apply mul_left_cancel₀ (h _ (S.mul hm hn))
    rw [red_spec h _ _ (S.mul hm hn) (a*b) (by
      push_cast; rw [← ha,← hb];ring)]
    push_cast
    rw [← red_spec h x m hm _ ha,← red_spec h y n hn _ hb];ring

lemma unique (h:Alive S K) (f g:loc S →+* K):f=g:=by
  ext x
  obtain ⟨n,hn,a,he⟩:=clear S x
  apply mul_left_cancel₀ (h n hn)
  have h₁:=congrArg f he
  have h₂:=congrArg g he
  rw [map_mul,map_natCast,map_intCast] at h₁ h₂
  exact h₁.trans h₂.symm
end Patch
namespace Patch

lemma bezout {m n:ℕ} (h:m.Coprime n):
    ∃ s t:ℤ, (m:ℚ)*s + (n:ℚ)*t=1:=by
  have e:=(Nat.gcd_eq_gcd_ab m n).symm
  rw [h.gcd_eq_one] at e
  refine ⟨Nat.gcdA m n,Nat.gcdB m n,?_⟩
  exact_mod_cast e

lemma coprime_pow (a b:ℕ) (h:¬17 ∣ b):(17^a).Coprime b:=
  (prime17.coprime_iff_not_dvd.mpr h).pow_left a

lemma intersect (x:ℚ) (hx:x∈loc away) (hy:x∈loc focus):x∈loc dyad:=by
  obtain ⟨m,⟨i,j,rfl⟩,a,ha⟩:=hx
  obtain ⟨n,hn,b,hb⟩:=hy
  obtain ⟨s,t,hst⟩:=bezout (coprime_pow j n hn)
  refine ⟨2^i,⟨i,rfl⟩,s*a+t*(2:ℤ)^i*b,?_⟩
  push_cast at hst ha ⊢
  rw [← ha,← hb]
  calc
    _=((17:ℚ)^j*s + (n:ℚ)*t)*(2:ℚ)^i*x:=by rw [hst,one_mul]
    _=_:=by ring

lemma decompose (x:ℚ):∃ a:A, ∃ b:B, x=(a:ℚ) - (b:ℚ):=by
  obtain ⟨j,n,hn,e⟩:=Nat.exists_eq_pow_mul_and_not_dvd x.den_ne_zero 17 (by decide)
  obtain ⟨s,t,hst⟩:=bezout (coprime_pow j n hn)
  have hx:(17:ℚ)^j*(n:ℚ)*x=x.num:=by
    have h:(x.den:ℚ)*x=x.num:=by simp
    rw [e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  push_cast at hst
  let a:=(n:ℚ)*t*x
  let b:=-((17:ℚ)^j*s*x)
  have ha:a∈loc away:=by
    refine ⟨17^j,⟨0,j,by simp⟩,t*x.num,?_⟩
    push_cast;rw [← hx];unfold a;ring
  have hb:b∈loc focus:=by
    refine ⟨n,hn,-s*x.num,?_⟩
    push_cast;rw [← hx];unfold b;ring
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_⟩
  change x=(n:ℚ)*t*x - -((17:ℚ)^j*s*x)
  rw [sub_neg_eq_add,← add_mul,add_comm,hst,one_mul]
end Patch
namespace Patch

lemma live_dyad {K:Type} [Field K] (h:(2:K)≠0):Alive dyad K:=by
  rintro _ ⟨a,rfl⟩
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact pow_ne_zero _ h

lemma live_away {K:Type} [Field K] (h:(2:K)≠0) (h':(17:K)≠0):Alive away K:=by
  rintro _ ⟨a,b,rfl⟩
  push_cast
  exact mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h')

lemma live_focus {K:Type} [Field K] [CharP K 17]:Alive focus K:=
  fun n h hn=>h ((CharP.cast_eq_zero_iff K 17 n).mp hn)

lemma unitL:IsUnit (2:L):=unit dyad (n:=2) ⟨1,rfl⟩
lemma unitA2:IsUnit (2:A):=unit away (n:=2) ⟨1,0,rfl⟩
lemma unitA17:IsUnit (17:A):=unit away (n:=17) ⟨0,1,rfl⟩
lemma unitB2:IsUnit (2:B):=unit focus (n:=2) (show ¬ 17 ∣ 2 by decide)

lemma prime_unitB {p:ℕ} (hp:Nat.Prime p) (he:p≠17):IsUnit (p:B):=
  unit focus (n:=p) (fun h=>he ((Nat.prime_dvd_prime_iff_eq prime17 hp).mp h).symm)

lemma char17 {K:Type} [Field K] (h:(17:K)=0):CharP K 17:=by
  constructor
  intro n
  constructor
  · intro hn
    by_contra he
    obtain ⟨s,t,e⟩:=bezout (prime17.coprime_iff_not_dvd.mpr he)
    have h':(17:ℤ)*s + (n:ℤ)*t=1:=by exact_mod_cast e
    have ht:=congrArg (fun a:ℤ=>(a:K)) h'
    push_cast at ht
    simp [h,hn] at ht
  · rintro ⟨a,rfl⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,h,zero_mul]
end Patch
namespace Patch
open SSet Raw Model

abbrev X:=QuotK.{u} L
abbrev U:=QuotK.{u} A
abbrev V:=QuotK.{u} B

abbrev embedA:=(loc away).subtype
abbrev embedB:=(loc focus).subtype
abbrev embedL:=(loc dyad).subtype

def leftMap:U.{u} ⟶ K₄:=squareMap A≫changeRep embedA.toAddMonoidHom 4 true

def negTriple:B →+ ℚ:=(-3:ℤ)•embedB.toAddMonoidHom

def rightMap:V.{u} ⟶ K₄:=squareMap B≫changeRep negTriple 4 true

abbrev Y:=Glue.{u} leftMap rightMap
abbrev l:Y.{u} ⟶ U:=leg₁ _ _
abbrev r:Y.{u} ⟶ V:=leg₂ _ _
abbrev t:Co Y.{u} ℚ 3:=read (center leftMap rightMap)

abbrev x:Co X.{u} L 4:=read (squareMap L)
abbrev uA:Co Y.{u} A 4:=back l A 4 (read (squareMap A))
abbrev uB:Co Y.{u} B 4:=back r B 4 (read (squareMap B))

lemma dt:cob Y.{u} ℚ 3 t =
    changeCoeff embedA.toAddMonoidHom Y 4 uA -
      changeCoeff embedB.toAddMonoidHom Y 4 ((3:ℤ)•uB):=by
  rw [t,center_eq,map_zsmul]
  change changeCoeff embedA.toAddMonoidHom Y 4 uA +
    (-3:ℤ)•changeCoeff embedB.toAddMonoidHom Y 4 uB=_
  rw [neg_smul,sub_eq_add_neg]

lemma zero_decompose (z:ℚ):∃ a:A, ∃ b:B, z=(a:ℚ) - (b:ℚ) ∧
    (z=0 → a=0∧b=0):=by
  by_cases h:z=0
  · exact ⟨0,0,by simp [h]⟩
  obtain ⟨a,b,e⟩:=decompose z
  exact ⟨a,b,e,fun h'=>(h h').elim⟩

def aPart (z:ℚ):=(zero_decompose z).choose
def bPart (z:ℚ):=(zero_decompose z).choose_spec.choose
def tA:Co Y.{u} A 3:=fun s=>aPart (t s)
def tB:Co Y.{u} B 3:=fun s=>bPart (t s)

lemma t_parts:t.{u}=changeCoeff embedA.toAddMonoidHom Y 3 tA -
    changeCoeff embedB.toAddMonoidHom Y 3 tB:=
  funext fun s=>(zero_decompose (t s)).choose_spec.choose_spec.1

def aClass:Co Y.{u} A 4:=uA - cob Y A 3 tA
def bClass:Co Y.{u} B 4:=(3:ℤ)•uB - cob Y B 3 tB

lemma agrees:changeCoeff embedA.toAddMonoidHom Y.{u} 4 aClass =
    changeCoeff embedB.toAddMonoidHom Y 4 bClass:=by
  have h:=dt.{u}
  rw [t_parts,map_sub,coeff_cob,coeff_cob] at h
  rw [aClass,bClass,map_sub,map_sub,sub_eq_sub_iff_sub_eq_sub]
  exact h.symm

def y:Co Y.{u} L 4:=fun s=>⟨(aClass s:ℚ),
  intersect _ (aClass s).property (by
    have h:(aClass s:ℚ)=(bClass s:ℚ):=congrFun agrees s
    rw [h];exact (bClass s).property)⟩

lemma y_left:changeCoeff intoA.toAddMonoidHom Y.{u} 4 y=aClass:=rfl

lemma y_right:changeCoeff intoB.toAddMonoidHom Y.{u} 4 y=bClass:=
  funext fun s=>Subtype.ext (congrFun agrees s)
end Patch
namespace Patch
open SSet Raw Model

lemma tA_norm:tA.{u}∈NCo Y A 3:=by
  rw [norm_point]
  intro j s
  change aPart (t (Y.σ j s))=0
  have ht:t∈NCo Y.{u} ℚ 3:=form_normal (recover (center _ _))
  rw [norm_point.mp ht]
  exact ((zero_decompose 0).choose_spec.choose_spec.2 rfl).1

lemma aClass_norm:aClass.{u}∈NCo Y A 4:=
  Submodule.sub_mem _ (norm_back l (form_normal (recover (squareMap A))))
    (norm_cob _ tA_norm)

lemma aClass_closed:cob Y.{u} A 4 aClass=0:=by
  have hc:cob U.{u} A 4 (read (squareMap A))=0:=form_closed (recover (squareMap A))
  rw [aClass,map_sub,uA,← back_cob,hc,map_zero,cob_cob,sub_zero]

lemma y_norm:y.{u}∈NCo Y L 4:=by
  rw [norm_point]
  intro j s
  exact Subtype.ext (congrArg (fun a:A=>(a:ℚ)) (norm_point.mp aClass_norm j s))

lemma y_closed:cob Y.{u} L 4 y=0:=by
  have h:=aClass_closed.{u}
  rw [← y_left,coeff_cob] at h
  funext s
  exact Subtype.ext (congrArg (fun a:A=>(a:ℚ)) (congrFun h s))

lemma x_norm:x.{u}∈NCo X L 4:=form_normal (recover (squareMap L))
lemma x_closed:cob X.{u} L 4 x=0:=form_closed (recover (squareMap L))

lemma quot_low (C:Type) [AddCommGroup C] (n:ℕ) (hn:n < 2):
    ∃ a:(QuotK.{u} C) _⦋n⦌, ∀ b, b=a:=by
  refine ⟨orbit (0:flipForm.{u} C n),?_⟩
  intro b
  obtain ⟨t,rfl⟩:=orbit_surj b
  exact congrArg orbit (small_rep hn t)

lemma glue_low (n:ℕ) (hn:n < 2):∃ a:Y.{u} _⦋n⦌, ∀ b, b=a:=by
  obtain ⟨i,hi⟩:=quot_low.{u} A n hn
  obtain ⟨j,hj⟩:=quot_low.{u} B n hn
  let t:Fm.{u} (op ⦋n⦌) 3 false:=0
  refine ⟨⟨i,j,t,?_⟩,?_⟩
  · exact (small_rep (by omega:n<4) _).trans (small_rep (by omega:n<4) _).symm
  · intro b
    exact triple_ext _ _ (hi b.a) (hj b.b) (small_rep (by omega:n<3) _)
end Patch
namespace Patch
open SSet Raw Model
variable {K:Type} [Field K]

lemma denominator (S:Allowed):Denom ↥(loc S):=by
  intro a
  obtain ⟨n,hn,h⟩:=clear S a
  exact ⟨n,unit S hn,h⟩

lemma left_poly:Periodic (read leftMap.{u}):=
  quotient_periodic embedA (by norm_num) ((denominator away).periodic embedA)

lemma right_poly:Periodic (read rightMap.{u}):=by
  have h:=quotient_periodic.{u} embedB (by norm_num) ((denominator focus).periodic embedB)
  have he:read rightMap.{u}=(-3:ℚ)•qClass.{u} embedB:=by
    change (-3:ℤ)•qClass embedB=_
    rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_neg,Int.cast_ofNat]
  rw [he]
  exact h.scale (by norm_num)

lemma left_rat:IsoCoh ℚ l.{u}:=
  glue_iso _ _ (fiber_null rightMap right_poly) (quot_HZero B ℚ).1

lemma right_rat:IsoCoh ℚ r.{u}:=
  glue_iso' _ _ (fiber_null leftMap left_poly) (quot_HZero A ℚ).1

lemma quotient_null {S:Allowed} {n:ℕ} (hn:IsUnit (n:loc S)) (he:(n:K)=0):
    Acyclic (QuotK.{u} ↥(loc S)) K:=by
  have h:=Denom.acyclic_all.{u} (denominator S) n hn he 1
  by_cases h2:(2:K)=0
  · exact flip_acyclic h2 h
  exact ⟨(quot_HZero _ K).2,fun k z hz=>even_bound h2 z (h.2 k _
    (back_closed (quotientMap _) hz))⟩

lemma rat_null {n:ℕ} (hn:n≠0) (he:(n:K)=0):
    Acyclic (Rep.{u} ℚ 3 true) K:=
  denom_rat.acyclic_all n (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)) he 2

lemma left_iso {p:ℕ} (hp:Nat.Prime p) (ne:p≠17) (he:(p:K)=0):
    IsoCoh K l.{u}:=
  glue_iso _ _ (Acyclic.down (drop_iso _ (rat_null hp.ne_zero he))
    (quotient_null (prime_unitB hp ne) he)) (quot_HZero _ K).1

lemma right_iso (he:(17:K)=0):IsoCoh K r.{u}:=
  glue_iso' _ _ (Acyclic.down (drop_iso _ (rat_null (n:=17) (by decide) he))
    (quotient_null (n:=17) unitA17 he)) (quot_HZero _ K).1

lemma left_residue (f:A →+* K):
    changeCoeff (f.comp intoA).toAddMonoidHom Y.{u} 4 y - back l K 4 (qClass f)
     ∈bounds Y K 4:=by
  change changeCoeff f.toAddMonoidHom Y 4 (changeCoeff intoA.toAddMonoidHom Y 4 y) -
    changeCoeff f.toAddMonoidHom Y 4 uA∈_
  rw [y_left,aClass,map_sub,sub_right_comm,sub_self,zero_sub,← coeff_cob]
  exact Submodule.neg_mem _ (bound_cob _)

lemma right_residue (f:B →+* K):
    changeCoeff (f.comp intoB).toAddMonoidHom Y.{u} 4 y - (3:K)•back r K 4 (qClass f)
     ∈bounds Y K 4:=by
  change changeCoeff f.toAddMonoidHom Y 4 (changeCoeff intoB.toAddMonoidHom Y 4 y) -
    (3:K)•changeCoeff f.toAddMonoidHom Y 4 uB∈_
  rw [y_right,bClass,map_sub,map_zsmul,← Int.cast_smul_eq_zsmul K,Int.cast_ofNat,
    sub_right_comm,sub_self,zero_sub,← coeff_cob]
  exact Submodule.neg_mem _ (bound_cob _)
end Patch
namespace Patch
open SSet Raw Model
variable {Z W:SSet.{u}} {z:Co Z L 4} {K:Type} [Field K]

lemma two_ne (p:ℕ) (hp:Nat.Prime p) (h:p≠2) [CharP K p]:(2:K)≠0:=by
  intro he
  have hd:p ∣ 2:=(CharP.cast_eq_zero_iff K p 2).mp (by simpa using he)
  exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

lemma odd_Y {p:ℕ} (hp:Nat.Prime p) (ne:p≠2) [CharP K p] (f:L →+* K):
    Periodic (changeCoeff f.toAddMonoidHom Y.{u} 4 y):=by
  have h2:(2:K)≠0:=two_ne p hp ne
  have h0:Nonempty (Y.{u} _⦋0⦌):=⟨(glue_low 0 (by decide)).choose⟩
  by_cases he:p=17
  · subst p
    let g:B →+* K:=reduce live_focus
    rw [unique (live_dyad h2) f (g.comp intoB)]
    have h:=quotient_periodic.{u} g h2 ((denominator focus).periodic g)
    have h17:(17:K)=0:=by simpa using CharP.cast_eq_zero K 17
    have h3:(3:K)≠0:=by
      intro hc
      exact (show ¬17 ∣ 3 by decide)
        ((CharP.cast_eq_zero_iff K 17 3).mp (by simpa using hc))
    exact ((h.down (right_iso h17) h0).scale h3).adjust (right_residue g)
  have h17:(17:K)≠0:=by
    intro hc
    have hd:=(CharP.cast_eq_zero_iff K p 17).mp (by simpa using hc)
    exact he ((Nat.prime_dvd_prime_iff_eq hp prime17).mp hd)
  let g:A →+* K:=reduce (live_away h2 h17)
  rw [unique (live_dyad h2) f (g.comp intoA)]
  have h:=quotient_periodic.{u} g h2 ((denominator away).periodic g)
  exact (h.down (left_iso hp he (CharP.cast_eq_zero K p)) h0).adjust (left_residue g)

structure Standard (z:Co Z L 4):Prop where
  norm:z∈NCo Z L 4
  closed:cob Z L 4 z=0
  rat:Periodic (changeCoeff embedL.toAddMonoidHom Z 4 z)
  two:Acyclic Z (ZMod 2)
  odd:∀ p:ℕ, [Fact (Nat.Prime p)] → p≠2 → ∀ f:L →+* ZMod p,
    Periodic (changeCoeff f.toAddMonoidHom Z 4 z)

lemma std_X:Standard x.{u} where
  norm:=x_norm
  closed:=x_closed
  rat:=quotient_periodic embedL (by norm_num) ((denominator dyad).periodic embedL)
  two:=quotient_null (n:=2) unitL (by decide)
  odd p inst he f:=
    quotient_periodic f (two_ne p inst.out he) ((denominator dyad).periodic f)

lemma std_Y:Standard y.{u} where
  norm:=y_norm
  closed:=y_closed
  rat:=(left_poly.down left_rat ⟨(glue_low 0 (by decide)).choose⟩).adjust
    (left_residue embedA)
  two:=Acyclic.down (left_iso Nat.prime_two (by decide) (by decide))
    (quotient_null (n:=2) unitA2 (by decide))
  odd _ inst he f:=odd_Y inst.out he f
end Patch
namespace Raw
open SSet MorphismProperty Limits

/-- Attach only horns of dimension at least three. The presentability argument
is adapted from Joël Riou, Mathlib SimplicialSet.AnodyneExtensions.Basic. -/
def high:MorphismProperty SSet.{u}:=
  ⨆ n:ℕ, .ofHoms (fun i:Fin (n+4)=>(horn (n+3) i).ι)

local instance:Fact (Cardinal.IsRegular Cardinal.aleph0.{u}):=Cardinal.fact_isRegular_aleph0
local instance:OrderBot Cardinal.aleph0.{u}.ord.ToType:=Cardinal.orderBotAleph0OrdToType

instance:MorphismProperty.IsSmall.{u} high.{u}:=
  isSmall_iSup ..

instance:IsCardinalForSmallObjectArgument high.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf:=by
    have:IsFinitelyPresentable.{u} A:=by
      simp only [high,iSup_iff] at hi
      obtain ⟨n,⟨i⟩⟩:=hi
      infer_instance
    infer_instance

instance:HasSmallObjectArgument.{u} high.{u}:=
  ⟨.aleph0,inferInstance,inferInstance,inferInstance⟩
variable {X Y:SSet.{u}} {f:X ⟶ Y}

lemma low_iso (hf:high.rlp.llp f) (d:ℕ) (hd:d < 2):
    IsIso (f.app (op ⦋d⦌)):=by
  let e:=(evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋d⦌)
  have hl:HasLiftingProperty (e.map f) (e.map f):=by
    rw [(evaluationAdjunctionLeft (Type u) (op ⦋d⦌)).hasLiftingProperty_iff f (e.map f)]
    apply hf
    intro A B g hg
    rw [← (evaluationAdjunctionLeft (Type u) (op ⦋d⦌)).hasLiftingProperty_iff]
    have h:IsIso (g.app (op ⦋d⦌)):=by
      simp only [high,iSup_iff] at hg
      obtain ⟨n,⟨i⟩⟩:=hg
      apply (isIso_iff_bijective _).mpr
      refine ⟨injective_of_mono _,fun x=>⟨⟨x,?_⟩,rfl⟩⟩
      rw [horn_obj_eq_univ i d (by omega)]
      trivial
    change HasLiftingProperty (g.app (op ⦋d⦌)) _
    infer_instance
  have sq:CommSq (𝟙 _) (e.map f) (e.map f) (𝟙 _):=⟨by simp⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

def Reduced (X:SSet.{u}):Prop:=
  ∀ i:ℕ, i < 2 → ∃ a:X _⦋i⦌, ∀ b, a=b

lemma Reduced.transfer (h:Reduced X) (hf:high.rlp.llp f):Reduced Y:=by
  intro i hi
  obtain ⟨a,ha⟩:=h i hi
  refine ⟨f.app _ a,fun b=>?_⟩
  obtain ⟨c,rfl⟩:=((isIso_iff_bijective _).mp (low_iso hf i hi)).2 b
  rw [ha c]

lemma Reduced.kan (h:Reduced X) {p:X ⟶ ⊤_ SSet} (hp:high.rlp p):
    X.KanComplex:=by
  apply KanComplex.iff.mpr
  intro n i f hf
  by_cases he:n < 2
  · obtain ⟨a,ha⟩:=h n he
    refine ⟨yonedaEquiv.symm (X.σ 0 a),fun j hj=>yonedaEquiv.injective ?_⟩
    exact (ha _).symm.trans (ha _)
  obtain ⟨m,rfl⟩:∃ m:ℕ, n=m+2:=⟨n-2,by omega⟩
  have hi:high (horn.{u} (m+3) i).ι:=by
    simp only [high,iSup_iff]
    exact ⟨m,⟨i⟩⟩
  have:=hp _ hi
  have sq:CommSq hf.desc (horn (m+3) i).ι p (terminal.from _):=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift,fun j hj=>by rw [← horn.ι_ι i j hj,Category.assoc,sq.fac_left,hf.ι_desc]⟩

lemma replacement (h:Reduced X):
    ∃ (Y:SSet.{u}) (f:X ⟶ Y), high.rlp.llp f∧Reduced Y∧Y.KanComplex:=by
  let t:=factorizationData high.rlp.llp high.rlp (terminal.from X)
  have hr:=h.transfer t.hi
  exact ⟨t.Z,t.i,t.hi,hr,hr.kan t.hp⟩
end Raw
namespace Raw
open SSet Limits
variable {X Y:SSet.{u}} {f:X ⟶ Y} {B:Type} [AddCommGroup B] {d:ℕ}

lemma ext_closed_all (f:X ⟶ Y) [Mono f] (h:Cones X)
    (z:forms X B d true):∃ w:forms Y B d true, res f w=z:=by
  cases d with
  | succ d=>exact extend_closed f h z
  | zero =>
    obtain ⟨c,he⟩:=cone_constants h _ (form_closed z)
    refine ⟨⟨fun _=>c,by rw [NCo];exact Submodule.mem_top,LinearMap.mem_ker.mpr ?_⟩,
      Subtype.ext he.symm⟩
    funext s
    rw [cob_point,Fin.sum_univ_two]
    change (1:ℤ)•c + (-1:ℤ)•c=0
    simp

lemma extend_high (hf:high.rlp.llp f) (z:forms X B d true):
    ∃ w:forms Y B d true, res f w=z:=by
  have ht:high.rlp (terminal.from (Rep.{u} B d true)):=by
    intro U V g hg
    simp only [high,MorphismProperty.iSup_iff] at hg
    obtain ⟨n,⟨i⟩⟩:=hg
    constructor
    intro t b sq
    obtain ⟨w,hw⟩:=ext_closed_all (horn (n+3) i).ι (horn_cones (n+2) i) (recover t)
    exact ⟨⟨classify w,by rw [← classify_natural,hw,classify_recover],terminal.hom_ext _ _⟩⟩
  have:=hf _ ht
  have sq:CommSq (classify z) f (terminal.from _) (terminal.from _):=⟨terminal.hom_ext _ _⟩
  exact ⟨recover sq.lift,by rw [← recover_comp,sq.fac_left,recover_classify]⟩

lemma extend_difference (f:X ⟶ Y) [Mono f] (h:Cones X) (k:Cones Y)
    (a:forms X B d false) (z:forms Y B (d+1) true) (he:diffForms a=res f z):
    ∃ b:forms Y B d false, res f b=a∧diffForms b=z:=by
  obtain ⟨t,ht,et⟩:=cone_exact k z
  let b:forms Y B d false:=⟨t,ht⟩
  have eb:diffForms b=z:=Subtype.ext et
  let u:=a - res f b
  have hu:cob X B d u.val=0:=by
    change cob X B d (a.val - (res f b).val)=0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (show diffForms a=diffForms (res f b) by
      rw [he,← res_diff,eb]))
  obtain ⟨w,hw⟩:=ext_closed_all f h (⟨u.val,form_normal u,LinearMap.mem_ker.mpr hu⟩:
    forms X B d true)
  refine ⟨⟨b.val+w.val,Submodule.add_mem _ ht (form_normal w)⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · change back f B d (b.val + w.val)=a.val
    have ew:back f B d w.val=a.val - back f B d b.val:=congrArg Subtype.val hw
    rw [map_add,ew,add_sub_cancel]
  change cob Y B d (t + w.val)=z.val
  rw [map_add,form_closed,add_zero,et]

lemma high_d (B:Type) [AddCommGroup B] (d:ℕ):
    high.rlp (boundaryMap.{u} B d):=by
  intro U V g hg
  simp only [high,MorphismProperty.iSup_iff] at hg
  obtain ⟨n,⟨i⟩⟩:=hg
  constructor
  intro a z sq
  have e:=congrArg recover sq.w
  rw [recover_diff,recover_comp] at e
  obtain ⟨b,r,s⟩:=extend_difference _ (horn_cones (n+2) i) (standard_cones (n+3)) _ _ e
  exact ⟨⟨classify b,by rw [← classify_natural,r,classify_recover],
    by rw [← classify_diff,s,classify_recover]⟩⟩

lemma high_prim (hf:high.rlp.llp f) (z:forms Y B (d+1) true) (x:Co X B d)
    (he:cob X B d x=back f B (d+1) z.val):∃ y, cob Y B d y=z.val:=by
  obtain ⟨a,ha,ea⟩:=normalize_witness (norm_back f (form_normal z)) x he
  let t:forms X B d false:=⟨a,ha⟩
  have:=hf _ (high_d B d)
  have sq:CommSq (classify t) f (boundaryMap B d) (classify z):=
    ⟨by rw [← classify_diff,← classify_natural,show diffForms t=res f z from Subtype.ext ea]⟩
  have e:=congrArg recover sq.fac_right
  rw [recover_diff,recover_classify] at e
  exact ⟨_,congrArg Subtype.val e⟩
end Raw
namespace Raw
open SSet
variable {X Y:SSet.{u}} {f:X ⟶ Y}

lemma iso_high (hf:high.rlp.llp f) (K:Type) [Field K]:IsoCoh K f:=by
  constructor
  · intro n z hz hb
    cases n with
    | zero =>
      rw [bound0] at hb ⊢
      funext a
      obtain ⟨x,rfl⟩:=((isIso_iff_bijective _).mp (low_iso hf 0 (by decide))).2 a
      exact congrFun hb x
    | succ n =>
      obtain ⟨y,hy,cy,t,ht⟩:=normalized_cycle z hz
      have h:=Submodule.sub_mem _ hb (bound_back f (bound_cob t))
      rw [← ht,map_sub,sub_sub_cancel] at h
      obtain ⟨x,hx⟩:=(boundS _).mp h
      obtain ⟨s,hs⟩:=high_prim hf
        (⟨y,hy,LinearMap.mem_ker.mpr cy⟩:forms Y K (n+1) true) x hx
      change cob Y K n s=y at hs
      exact (boundS _).mpr ⟨t+s,by rw [map_add,hs,← ht,sub_add_cancel]⟩
  · intro n x hx
    cases n with
    | zero =>
      obtain ⟨y,hy⟩:=extend_high hf
        (⟨x,by rw [NCo];exact Submodule.mem_top,LinearMap.mem_ker.mpr hx⟩:forms X K 0 true)
      exact ⟨_,form_closed y,(bound0 _).mpr (sub_eq_zero.mpr (congrArg Subtype.val hy))⟩
    | succ n =>
      obtain ⟨z,hz,cz,t,ht⟩:=normalized_cycle x hx
      obtain ⟨y,hy⟩:=extend_high hf
        (⟨z,hz,LinearMap.mem_ker.mpr cz⟩:forms X K (n+1) true)
      have e:back f K (n+1) y.val=z:=congrArg Subtype.val hy
      exact ⟨_,form_closed y,(boundS _).mpr ⟨-t,by rw [map_neg,← ht,neg_sub,e]⟩⟩
end Raw
namespace Patch
open Raw SSet
variable {Z W:SSet.{u}} {z:Co Z L 4}

lemma reduced_X:Reduced X.{u}:=by
  intro n hn
  obtain ⟨a,ha⟩:=quot_low.{u} L n hn
  exact ⟨a,fun b=>(ha b).symm⟩

lemma reduced_Y:Reduced Y.{u}:=by
  intro n hn
  obtain ⟨a,ha⟩:=glue_low.{u} n hn
  exact ⟨a,fun b=>(ha b).symm⟩

lemma Standard.lift (h:Standard z) {f:Z ⟶ W} (hf:high.rlp.llp f):
    ∃ w:Co W L 4, Standard w∧back f L 4 w=z:=by
  obtain ⟨a,ha⟩:=extend_high hf
    (⟨z,h.norm,LinearMap.mem_ker.mpr h.closed⟩:forms Z L 4 true)
  have e:back f L 4 a.val=z:=congrArg Subtype.val ha
  have r (K:Type) [Field K] (g:L →+* K)
      (hp:Periodic (changeCoeff g.toAddMonoidHom Z 4 z)):
      Periodic (changeCoeff g.toAddMonoidHom W 4 a.val):=by
    refine Periodic.up (iso_high hf K) (by rw [coeff_cob,form_closed,map_zero]) ?_
    change Periodic (changeCoeff g.toAddMonoidHom Z 4 (back f L 4 a.val))
    rw [e]
    exact hp
  exact ⟨a.val,⟨form_normal a,form_closed a,r ℚ _ h.rat,
    Acyclic.up (iso_high hf _) h.two, fun p _ he g=>r (ZMod p) g (h.odd p he g)⟩,e⟩

structure Lifted (z:Co Z L 4) where
  obj:SSet.{u}
  arrow:Z ⟶ obj
  high_arrow:high.rlp.llp arrow
  reduced:Reduced obj
  kan:obj.KanComplex
  rep:Co obj L 4
  std:Standard rep
  restrict:back arrow L 4 rep=z

def liftModel (hr:Reduced Z) (h:Standard z):Lifted z:=by
  apply Classical.choice
  obtain ⟨W,f,hf,hw,hk⟩:=replacement hr
  obtain ⟨w,h',e⟩:=h.lift hf
  exact ⟨W,f,hf,hw,hk,w,h',e⟩

def source:Lifted x.{u}:=liftModel reduced_X std_X
def target:Lifted y.{u}:=liftModel reduced_Y std_Y
end Patch
namespace Detect
variable {M N P U:Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup U]

lemma tor_rat (x:M) (h:∀ f:M →ₗ[ℤ] ℚ, f x=0):
    ∃ n:ℕ, n≠0∧n•x=0:=by
  by_contra! hn
  let i:=LinearMap.toSpanSingleton ℤ M x
  have hi:Function.Injective i:=by
    intro a b e
    by_contra ne
    have he:(a-b)•x=0:=(map_sub i a b).trans (sub_eq_zero.mpr e)
    cases k:a-b with
    | ofNat n =>
      rw [k,Int.ofNat_eq_natCast, natCast_zsmul] at he
      rw [Int.ofNat_eq_natCast] at k
      exact hn n (by omega) he
    | negSucc n =>
      rw [k,Int.negSucc_eq,neg_smul,neg_eq_zero,← Nat.cast_succ,natCast_zsmul] at he
      exact hn _ (by omega) he
  let g:=(Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap
  obtain ⟨f,hf⟩:=(Module.Baer.of_divisible ℚ).extension_property i hi g
  have he:f (i 1)=(1:ℚ):=(LinearMap.congr_fun hf 1).trans Int.cast_one
  rw [show i 1=x from LinearMap.toSpanSingleton_apply_one _ _ _,h] at he
  exact zero_ne_one he

lemma sep (K:Type) [Field K] [Module K M] (x:M)
    (h:∀ f:M →ₗ[ℤ] K, f x=0):x=0:=by
  exact (Module.forall_dual_apply_eq_zero_iff K x).mp fun f=>h f.toAddMonoidHom.toIntLinearMap

lemma divisible_mod (x:M) {p:ℕ} [Fact (Nat.Prime p)]
    (h:∀ f:M →ₗ[ℤ] ZMod p, f x=0):∃ y:M, p•y=x:=by
  let d:M →ₗ[ℤ] M:=p•LinearMap.id
  let S:=LinearMap.range d
  have hS:∀ y:M ⧸ S, p•y=0:=by
    intro y
    obtain ⟨a,rfl⟩:=S.mkQ_surjective y
    rw [← map_nsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨a,rfl⟩
  let _:Module (ZMod p) (M ⧸ S):=AddCommGroup.zmodModule hS
  have hz:S.mkQ x=0:=by
    apply sep (ZMod p) (M:=M ⧸ S)
    intro f
    exact h (f∘ₗS.mkQ)
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
  exact hz

def DualExact (K:Type) [AddCommGroup K] (a:M →ₗ[ℤ] N) (b:N →ₗ[ℤ] P):Prop:=
  ∀ f:N →ₗ[ℤ] K, (∀ x, f (a x)=0) → ∃ g:P →ₗ[ℤ] K, ∀ y, g (b y)=f y

lemma torsion (a:M →ₗ[ℤ] N) (b:N →ₗ[ℤ] P) (h:DualExact ℚ a b)
    (y:N) (hy:b y=0):∃ n:ℕ, n≠0∧∃ x, a x=n•y:=by
  let S:=LinearMap.range a
  have r (f:(N ⧸ S) →ₗ[ℤ] ℚ):f (S.mkQ y)=0:=by
    obtain ⟨g,hg⟩:=h (f∘ₗS.mkQ) (fun x=>by
      rw [LinearMap.comp_apply,show S.mkQ (a x)=0 from
        (Submodule.Quotient.mk_eq_zero S).mpr ⟨x,rfl⟩,map_zero])
    exact (hg y).symm.trans (by rw [hy,map_zero])
  obtain ⟨n,hn,he⟩:=tor_rat _ r
  rw [← map_nsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  exact ⟨n,hn,he⟩

lemma exact (c:U →ₗ[ℤ] M) (a:M →ₗ[ℤ] N) (b:N →ₗ[ℤ] P)
    (ha:∀ z, a (c z)=0) (hn:∀ n:ℕ, n≠0 → Function.Injective (fun x:N=>n•x))
    (r:DualExact ℚ a b)
    (m:∀ p:ℕ, [Fact (Nat.Prime p)] → DualExact (ZMod p) c a)
    (y:N) (hy:b y=0):∃ x, a x=y:=by
  obtain ⟨n,en,x,hx⟩:=torsion a b r y hy
  induction n using induction_on_primes generalizing x with
  | zero=>contradiction
  | one=>exact ⟨x,by simpa using hx⟩
  | prime_mul p n hp ih =>
    let _:Fact (Nat.Prime p):=⟨hp⟩
    let S:=LinearMap.range c
    have h (f:(M ⧸ S) →ₗ[ℤ] ZMod p):f (S.mkQ x)=0:=by
      obtain ⟨g,hg⟩:=m p (f∘ₗS.mkQ) (fun z=>by
        rw [LinearMap.comp_apply,show S.mkQ (c z)=0 from
          (Submodule.Quotient.mk_eq_zero S).mpr ⟨z,rfl⟩,map_zero])
      refine (hg x).symm.trans ?_
      rw [hx,mul_smul,map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),CharP.cast_eq_zero,zero_smul]
    obtain ⟨q,hq⟩:=divisible_mod _ h
    obtain ⟨z,rfl⟩:=S.mkQ_surjective q
    have h':S.mkQ (p•z - x)=0:=by rw [map_sub,map_nsmul,hq,sub_self]
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h'
    obtain ⟨w,hw⟩:=h'
    have e:=ha w
    rw [hw,map_sub,map_nsmul,hx,mul_smul,sub_eq_zero] at e
    exact ih (right_ne_zero_of_mul en) z (hn _ hp.ne_zero e)
end Detect
namespace Detect
variable {A B C X Y Z:Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def matrix (a:B →ₗ[ℤ] A) (u:B →ₗ[ℤ] X) (e:Y →ₗ[ℤ] X):
    B × Y →ₗ[ℤ] A × X:=
  (a∘ₗLinearMap.fst ℤ _ _).prod (u.coprod e)

lemma mat (a:B →ₗ[ℤ] A) (u:B →ₗ[ℤ] X) (e:Y →ₗ[ℤ] X) (x:B) (y:Y):
    matrix a u e (x,y)=(a x, u x + e y):=rfl
variable (K:Type) [AddCommGroup K]
    (b:C →ₗ[ℤ] B) (a:B →ₗ[ℤ] A) (v:C →ₗ[ℤ] Y) (u:B →ₗ[ℤ] X)
    (d:Z →ₗ[ℤ] Y) (e:Y →ₗ[ℤ] X)

def Hits:Prop:=
  ∀ f:B →ₗ[ℤ] K, (∀ z, f (b z)=0) →
    ∃ (g:X →ₗ[ℤ] K) (r:A →ₗ[ℤ] K), (∀ y, g (e y)=0)∧∀ x, f x=r (a x) + g (u x)

def Sees:Prop:=
  ∀ g:Y →ₗ[ℤ] K, (∀ y, g (d y)=0) →
    (∃ f:B →ₗ[ℤ] K, ∀ x, g (v x)=f (b x)) → ∃ r:X →ₗ[ℤ] K, ∀ y, g y=r (e y)

lemma zero_mat (hb:∀ x, a (b x)=0) (hd:∀ y, e (d y)=0)
    (hv:∀ x, u (b x) + e (v x)=0) (w:C × Z):
    matrix a u e (matrix b v d w)=0:=by
  obtain ⟨x,y⟩:=w
  rw [mat,mat,hb,map_add,hd,add_zero,hv]
  rfl

lemma dual_mat (hv:∀ x, u (b x) + e (v x)=0)
    (hs:Hits K b a u e) (hi:Sees K b v d e):
    DualExact K (matrix b v d) (matrix a u e):=by
  intro f hf
  let p:=f∘ₗLinearMap.inl ℤ B Y
  let q:=f∘ₗLinearMap.inr ℤ B Y
  have split (x:B) (y:Y):f (x,y)=p x + q y:=by
    change f (x,y)=f (x,0) + f (0,y)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  have he (x:C):p (b x) + q (v x)=0:=by
    simpa only [mat,map_zero,add_zero,split] using hf (x,0)
  obtain ⟨r,hr⟩:=hi q (fun y=>by
    simpa only [mat,map_zero,zero_add,split] using hf (0,y))
    ⟨-p,fun x=>eq_neg_of_add_eq_zero_right (he x)⟩
  have hy (x:C):(p - r∘ₗu) (b x)=0:=by
    have h:=he x
    rw [hr] at h
    rw [LinearMap.sub_apply,LinearMap.comp_apply r u,eq_neg_of_add_eq_zero_left (hv x),
      map_neg,sub_neg_eq_add,h]
  obtain ⟨g,t,hg,ht⟩:=hs _ hy
  refine ⟨t.coprod (g+r),?_⟩
  rintro ⟨x,y⟩
  have hh:=ht x
  rw [LinearMap.sub_apply,LinearMap.comp_apply r u,sub_eq_iff_eq_add] at hh
  rw [mat,split,hr,hh]
  change t (a x) + (g+r) (u x + e y)=_
  rw [LinearMap.add_apply,map_add,map_add,hg]
  abel
end Detect
namespace Detect
open Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type} [AddCommGroup H]
  {d:Cobar C →ₗ[ℤ] Cobar C} {φ:L C 4 →ₗ[ℤ] H}

structure Basic (d:Cobar C →ₗ[ℤ] Cobar C) (φ:L C 4 →ₗ[ℤ] H):Prop where
  sparse:Sparse C
  diff:IsCobarDifferential C d
  flat:∀ i, Module.Flat ℤ (L C i)
  lat:Module.Flat ℤ H
  cocycle:∀ a, φ (delta d 4 a)=0

abbrev T (C:ConnectedCoalgebra.{u}) (H:Type) [AddCommGroup H] (i:ℕ):=L C i ⊗[ℤ] H

def prev (d:Cobar C →ₗ[ℤ] Cobar C) (H:Type) [AddCommGroup H]:
    L C 3 × H →ₗ[ℤ] L C 2:=delta d 2∘ₗLinearMap.fst ℤ _ _

def start (d:Cobar C →ₗ[ℤ] Cobar C) (φ:L C 4 →ₗ[ℤ] H):
    L C 4 × T C H 1 →ₗ[ℤ] L C 3 × H:=
  matrix (delta d 3) φ 0

def regular (d:Cobar C →ₗ[ℤ] Cobar C) (φ:L C 4 →ₗ[ℤ] H) (i:ℕ):
    L C (i+4) × T C H (i+1) →ₗ[ℤ] L C (i+3) × T C H i:=
  matrix (delta d (i+3)) (capMap d φ i) ((delta d i).rTensor H)

structure Tests (K:Type) [AddCommGroup K] (d:Cobar C →ₗ[ℤ] Cobar C)
    (φ:L C 4 →ₗ[ℤ] H):Prop where
  low:∀ n, 0 < n → n < 3 → DualExact K (delta d (n+1)) (delta d n)
  initial:∀ g:H →ₗ[ℤ] K, (∃ f:L C 3 →ₗ[ℤ] K, ∀ x, g (φ x)=f (delta d 3 x)) →
    ∀ y, g y=0
  fst:Hits K (delta d 4) (delta d 3) φ (0:T C H 1 →ₗ[ℤ] H)
  span:∀ i, 0 < i → Hits K (delta d (i+4)) (delta d (i+3)) (capMap d φ i) ((delta d i).rTensor H)
  inj:∀ i, 0 < i → Sees K (delta d (i+4)) (capMap d φ (i+1))
    ((delta d (i+1)).rTensor H) ((delta d i).rTensor H)

lemma Basic.sq (P:Basic d φ) (i:ℕ) (a:L C (i+2)):
    delta d i (delta d (i+1) a)=0:=by
  change delta d i (linearPart C (i+1) (d (inc C (i+2) a)))=0
  rw [← linear_d P.sparse P.diff i (d_degree P.diff (inc_mem _ a)),P.diff.2.2.2.1,map_zero]

lemma Basic.sqT (P:Basic d φ) (i:ℕ) (a:T C H (i+2)):
    (delta d i).rTensor H ((delta d (i+1)).rTensor H a)=0:=by
  induction a using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero]
  | add a b ha hb=>rw [map_add,map_add,ha,hb,zero_add]
  | tmul a b=>rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,P.sq,zero_tmul]

lemma Basic.ac (P:Basic d φ) (i:ℕ) (x:L C (i+5)):
    capMap d φ i (delta d (i+4) x) + (delta d i).rTensor H (capMap d φ (i+1) x)=0:=by
  have h:=row_d P.sparse P.diff P.cocycle i (d_degree P.diff (inc_mem (i+5) x))
  rw [P.diff.2.2.2.1,map_zero] at h
  exact h.symm

lemma Basic.sq_reg (P:Basic d φ) (i:ℕ) (z:L C (i+5) × T C H (i+2)):
    regular d φ i (regular d φ (i+1) z)=0:=
  zero_mat _ _ _ _ _ _ (P.sq _) (P.sqT _) (P.ac i) z

lemma Basic.sq_start (P:Basic d φ) (z:L C 5 × T C H 2):
    start d φ (regular d φ 1 z)=0:=by
  change (delta d 3 (delta d 4 z.1),φ (delta d 4 z.1) + 0)=_
  rw [P.sq,P.cocycle,zero_add]
  rfl

lemma Basic.sq_prev (P:Basic d φ) (z:L C 4 × T C H 1):
    prev d H (start d φ z)=0:=P.sq 2 z.1
end Detect
namespace Detect
open Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type} [AddCommGroup H]
  {d:Cobar C →ₗ[ℤ] Cobar C} {φ:L C 4 →ₗ[ℤ] H} {K:Type} [AddCommGroup K]

lemma Tests.pre (D:Tests K d φ):DualExact K (prev d H) (delta d 1):=by
  intro f hf
  exact D.low 1 (by decide) (by decide) _ (fun a=>hf (a,0))

lemma Tests.zero (D:Tests K d φ):DualExact K (start d φ) (prev d H):=by
  intro f hf
  let p:=f∘ₗLinearMap.inl ℤ (L C 3) H
  let q:=f∘ₗLinearMap.inr ℤ (L C 3) H
  have split (x:L C 3) (y:H):f (x,y)=p x + q y:=by
    change f (x,y)=f (x,0) + f (0,y)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  have h (x:L C 4):p (delta d 3 x) + q (φ x)=0:=by
    rw [← split]
    have e:=hf (x,0)
    rw [start,mat,map_zero,add_zero] at e
    exact e
  have hq:=D.initial q ⟨-p,fun x=>eq_neg_of_add_eq_zero_right (h x)⟩
  obtain ⟨r,hr⟩:=D.low 2 (by decide) (by decide) p (fun x=>by
    have e:=h x
    rw [hq,add_zero] at e
    exact e)
  refine ⟨r,?_⟩
  rintro ⟨a,b⟩
  rw [split,hq,add_zero]
  exact hr a

lemma Tests.first (P:Basic d φ) (D:Tests K d φ):
    DualExact K (regular d φ 1) (start d φ):=by
  refine dual_mat _ _ _ _ _ _ _ (fun x=>?_) D.fst ?_
  · rw [P.cocycle,zero_add];rfl
  intro g _ _
  refine ⟨0,fun a=>?_⟩
  have e:a=0:=by
    induction a using TensorProduct.induction_on with
    | zero=>rfl
    | add a b ha hb=>rw [ha,hb,zero_add]
    | tmul a b=>rw [L_small P.sparse (by decide) a,zero_tmul]
  rw [e,map_zero,map_zero,map_zero]

lemma Tests.step (P:Basic d φ) (D:Tests K d φ) (i:ℕ) (hi:0 < i):
    DualExact K (regular d φ (i+1)) (regular d φ i):=
  dual_mat _ _ _ _ _ _ _ (P.ac i) (D.span i hi) (D.inj i hi)

lemma cancel {M:Type*} [AddCommGroup M] [Module.Flat ℤ M] (n:ℕ) (hn:n≠0):
    Function.Injective (fun x:M=>n•x):=by
  have:IsAddTorsionFree M:=Module.isTorsionFree_int_iff_isAddTorsionFree.mp inferInstance
  exact IsAddTorsionFree.nsmul_right_injective hn

lemma cancel_prod {M N:Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Flat ℤ M] [Module.Flat ℤ N] (n:ℕ) (hn:n≠0):
    Function.Injective (fun x:M × N=>n•x):=
  fun _ _ h=>Prod.ext (cancel n hn (congrArg Prod.fst h)) (cancel n hn (congrArg Prod.snd h))
end Detect
namespace Detect
open Bar
variable {C:ConnectedCoalgebra.{u}} {H:Type} [AddCommGroup H]
  {d:Cobar C →ₗ[ℤ] Cobar C} {φ:L C 4 →ₗ[ℤ] H}

lemma criterion (P:Basic d φ) (r:Tests ℚ d φ)
    (m:∀ p:ℕ, [Fact (Nat.Prime p)] → Tests (ZMod p) d φ):Polynomial d φ:=by
  let _:=P.lat
  let _:=P.flat
  let FT:∀ i, Module.Flat ℤ (T C H i):=fun i=>by
    unfold T
    exact inferInstanceAs (Module.Flat ℤ (L C i ⊗[ℤ] H))
  have zero:=Detect.exact (regular d φ 1) (start d φ) (prev d H)
    P.sq_start cancel_prod r.zero (fun p _=>(m p).first P)
  have one:=Detect.exact (regular d φ 2) (regular d φ 1) (start d φ)
    (P.sq_reg 1) (@cancel_prod _ _ _ _ (P.flat 4) (FT 1)) (r.first P) (fun p _=>(m p).step P 1 (by decide))
  have step (i:ℕ) (hi:0 < i):=Detect.exact (regular d φ (i+2))
    (regular d φ (i+1)) (regular d φ i) (P.sq_reg (i+1)) (@cancel_prod _ _ _ _ (P.flat (i+4)) (FT (i+1)))
    (r.step P i hi) (fun p _=>(m p).step P (i+1) (by omega))
  refine ⟨P.sparse,P.diff,P.flat,P.cocycle,?_,?_,?_,?_,?_⟩
  · intro i hi hi' a ha
    rcases show i=1 ∨ i=2 by omega with rfl|rfl
    · obtain ⟨⟨b,_⟩,hb⟩:=Detect.exact (start d φ) (prev d H) (delta d 1)
        P.sq_prev cancel r.pre (fun p _=>(m p).zero) a ha
      exact ⟨b,hb⟩
    obtain ⟨⟨b,c⟩,hb⟩:=zero (a,0) ha
    exact ⟨b,congrArg Prod.fst hb⟩
  · intro h
    obtain ⟨⟨a,b⟩,he⟩:=zero (0,h) (map_zero (delta d 2))
    rw [start,mat,LinearMap.zero_apply,add_zero,Prod.mk.injEq] at he
    exact ⟨a,he⟩
  · intro a ha h
    obtain ⟨⟨b,c⟩,he⟩:=one (a,0) (by rw [start,mat,ha,h,map_zero,zero_add];rfl)
    exact ⟨b,congrArg Prod.fst he⟩
  · rintro i hi a ha ⟨b,hb⟩
    obtain ⟨⟨c,w⟩,he⟩:=step i hi (a,-b)
      (by
        change (delta d (i+3) a,capMap d φ i a + (delta d i).rTensor H (-b))=_
        rw [ha,map_neg,hb,add_neg_cancel];rfl)
    exact ⟨c,congrArg Prod.fst he⟩
  · intro i b hb
    have h:∃ x, regular d φ (i+1) x=(0,b):=by
      cases i with
      | zero=>exact one (0,b) (by rw [start,mat,map_zero,map_zero,LinearMap.zero_apply,zero_add];rfl)
      | succ i =>
        exact step (i+1) (by omega) (0,b) (by
          change (delta d (i+1+3) 0,capMap d φ (i+1) 0 + (delta d (i+1)).rTensor H b)=_
          rw [map_zero,map_zero,hb,zero_add];rfl)
    obtain ⟨⟨a,c⟩,he⟩:=h
    exact ⟨a,congrArg Prod.fst he,c,congrArg Prod.snd he⟩
end Detect
namespace Detect
open Bar SimplexCategory
variable {C:ConnectedCoalgebra.{u}} {n:ℕ}

lemma resres {p q:ℕ} (t:⦋p⦌ ⟶ ⦋n⦌) (s:⦋q⦌ ⟶ ⦋p⦌) (x:Chains C n):
    restr C s (restr C t x)=restr C (s≫t) x:=by
  unfold restr
  rw [op_comp,C.obj.map_comp]
  rfl

lemma face_self (i:Fin (n+1)) (x:Chains C n):
    face C i.succ (degeneracy C i x)=x:=by
  change restr C (δ i.succ) (restr C (σ i) x)=x
  rw [resres,δ_comp_σ_succ,restr,op_id,C.obj.map_id]
  rfl

lemma face_prev {i j:Fin (n+1)} (h:j < i) (x:Chains C n):
    ∃ y, degeneracy C i (face C i.succ (degeneracy C j x))=degeneracy C j y:=by
  cases n with
  | zero=>omega
  | succ n =>
    obtain ⟨i,rfl⟩:∃ k:Fin (n+1), i=k.succ:=⟨⟨i.val-1,by omega⟩,Fin.ext (by simp;omega)⟩
    obtain ⟨j,rfl⟩:∃ k:Fin (n+1), j=k.castSucc:=⟨⟨j.val,by omega⟩,Fin.ext rfl⟩
    have e:j ≤ i:=Nat.le_of_lt_succ h
    have g:j.castSucc.succ < i.succ.succ:=Fin.succ_lt_succ_iff.mpr h
    obtain ⟨t,ht⟩:∃ t:⦋n⦌ ⟶ ⦋n+1⦌, δ i.succ.succ≫σ j.castSucc=σ j≫t:=
      ⟨_,δ_comp_σ_of_gt' g⟩
    refine ⟨restr C (σ i≫t) x,?_⟩
    change restr C (σ i.succ) (restr C (δ i.succ.succ) (restr C (σ j.castSucc) x)) =
      restr C (σ j.castSucc) _
    rw [resres (σ j.castSucc) (δ i.succ.succ),ht,resres,resres,← Category.assoc,← σ_comp_σ e,Category.assoc]

lemma retract_step (C:ConnectedCoalgebra.{u}) (n k:ℕ) (hk:k ≤ n+1):
    ∃ f:Chains C (n+1) →ₗ[ℤ] Chains C (n+1),
      (∀ j:Fin (n+1), j.val < k → ∀ x, f (degeneracy C j x)=0) ∧
      ∀ x, (discardedChains C (n+1)).mkQ (f x)=(discardedChains C (n+1)).mkQ x:=by
  induction k with
  | zero=>exact ⟨LinearMap.id,fun j h=>by omega,fun _=>rfl⟩
  | succ k ih =>
    obtain ⟨f,hf,he⟩:=ih (by omega)
    let i:Fin (n+1):=⟨k,hk⟩
    refine ⟨f - f∘ₗdegeneracy C i∘ₗface C i.succ,?_,?_⟩
    · intro j hj x
      change f (degeneracy C j x) - f (degeneracy C i (face C i.succ (degeneracy C j x)))=0
      by_cases e:j=i
      · subst j;rw [face_self,sub_self]
      have h:j < i:=lt_of_le_of_ne (show j ≤ i from Nat.le_of_lt_succ hj) e
      obtain ⟨y,hy⟩:=face_prev h x
      rw [hy,hf _ h,hf _ h,sub_zero]
    intro x
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub,he,he,
      show (discardedChains C (n+1)).mkQ (degeneracy C i (face C i.succ x))=0 from
        (Submodule.Quotient.mk_eq_zero _).mpr (deg_mem _ _),sub_zero]

lemma flat_int (M:Type*) [AddCommGroup M] [IsAddTorsionFree M]:Module.Flat ℤ M:=by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

lemma flat_normal (C:ConnectedCoalgebra.{u}) (n:ℕ) [IsAddTorsionFree (Chains C n)]:
    Module.Flat ℤ (ReducedChains C n):=by
  have h:∃ f:ReducedChains C n →+ Chains C n, ∀ x, (discardedChains C n).mkQ (f x)=x:=by
    cases n with
    | zero =>
      refine ⟨0,fun x=>?_⟩
      obtain ⟨a,rfl⟩:=(discardedChains C 0).mkQ_surjective x
      rw [AddMonoidHom.zero_apply,map_zero]
      exact ((Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top).symm
    | succ n =>
      obtain ⟨f,hf,he⟩:=retract_step C n (n+1) le_rfl
      have hk:discardedChains C (n+1) ≤ LinearMap.ker f:=by
        apply iSup_le
        rintro i _ ⟨x,rfl⟩
        exact hf i i.isLt x
      refine ⟨((discardedChains C (n+1)).liftQ f hk).toAddMonoidHom,fun x=>?_⟩
      obtain ⟨a,rfl⟩:=(discardedChains C (n+1)).mkQ_surjective x
      exact he a
  obtain ⟨f,hf⟩:=h
  have:IsAddTorsionFree (ReducedChains C n):=by
    constructor
    intro k hk a b e
    have g:=congrArg f e
    change f (k•a)=f (k•b) at g
    rw [map_nsmul,map_nsmul] at g
    exact Function.LeftInverse.injective hf (IsAddTorsionFree.nsmul_right_injective hk g)
  exact flat_int _
end Detect
namespace Detect
open Bar Raw
open Omega (diff diff_spec eps seg seg_front seg_back)
variable {C:ConnectedCoalgebra.{u}} {Z:SSet.{u}} {i n:ℕ}
  {H:Type} [AddCommGroup H] {K:Type} [AddCommGroup K]

structure Cells (C:ConnectedCoalgebra.{u}) (Z:SSet.{u}) where
  cell:∀ n, Z _⦋n⦌ → Chains C n
  natural:∀ {m n:ℕ} (t:⦋m⦌ ⟶ ⦋n⦌) (x:Z _⦋n⦌), restr C t (cell n x)=cell m (Z.map t.op x)
  diag:∀ n x, Coalgebra.comul (R:=ℤ) (cell n x)=cell n x ⊗ₜ[ℤ] cell n x
namespace Cells
variable (E:Cells C Z)

def key (n:ℕ) (x:Z _⦋n⦌):=(discardedChains C n).mkQ (E.cell n x)

def ev (f:L C n →ₗ[ℤ] K):Raw.Co Z K n:=fun x=>f (E.key n x)

lemma key_deg (j:Fin (n+1)) (x:Z _⦋n⦌):E.key (n+1) (Z.σ j x)=0:=by
  change (discardedChains C (n+1)).mkQ (E.cell _ (Z.map (SimplexCategory.σ j).op x))=_
  rw [← E.natural,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact deg_mem _ _

lemma ev_norm (f:L C n →ₗ[ℤ] K):E.ev f∈NCo Z K n:=by
  cases n with
  | zero=>rw [NCo];exact Submodule.mem_top
  | succ n =>
    rw [norm_point]
    intro j x
    rw [ev,key_deg,map_zero]

lemma split (p:ℕ) (hp:p ≤ n) (x:Z _⦋n⦌):
    splitTerm C n p hp (E.cell n x) =
      inc C p (E.key p (Z.map (seg n 0 p).op x)) *
      inc C (n-p) (E.key (n-p) (Z.map (seg n p (n-p)).op x)):=by
  change cut C n p hp (Coalgebra.comul (R:=ℤ) (E.cell n x))=_
  rw [E.diag,cut_pair,← seg_front hp,← seg_back hp,E.natural,E.natural,key,key,inc_mk,inc_mk]

lemma key_delta (x:Z _⦋n+1⦌):
    delta (diff C) n (E.key (n+1) x) =
      -(∑ i:Fin (n+2), eps i.val•E.key n (Z.δ i x)):=by
  change linearPart C n (diff C (inc C (n+1) ((discardedChains C (n+1)).mkQ _)))=_
  rw [inc_mk,(diff_spec _).2.2.2.2.1,generatorDifferential,map_add,map_neg,map_sum (linearPart C n)]
  have zero (p:↥(Finset.Ioo 0 (n+1))):
      linearPart C n ((-1:ℤ)^p.val•splitTerm C (n+1) p.val
        (Finset.mem_Ioo.mp p.property).2.le (E.cell _ x))=0:=by
    rw [map_zsmul,E.split,lin_prod,aug_inc,aug_inc,zero_smul,zero_smul,zero_add,izero]
  rw [Finset.sum_eq_zero (fun p _=>zero p),add_zero,← inc_mk,linear_inc,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  change eps i.val•(discardedChains C n).mkQ
    (restr C (SimplexCategory.δ i) (E.cell _ x))=_
  rw [E.natural]
  rfl

lemma ev_delta (f:L C n →ₗ[ℤ] K):
    E.ev (f∘ₗdelta (diff C) n)=-cob Z K n (E.ev f):=by
  funext x
  change f (delta _ n (E.key _ x))=-(cob Z K n (E.ev f) x)
  rw [E.key_delta,map_neg,map_sum,cob_point]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _=>map_zsmul _ _ _)

lemma key_cap (φ:L C 4 →ₗ[ℤ] H) (hi:0 < i) (x:Z _⦋i+4⦌):
    capMap (diff C) φ i (E.key (i+4) x) =
      eps i•(E.key i (Z.map (seg (i+4) 0 i).op x) ⊗ₜ[ℤ]
        E.ev φ (Z.map (seg (i+4) i 4).op x)):=by
  change row φ i (diff C (inc C (i+4) ((discardedChains C (i+4)).mkQ _)))=_
  rw [inc_mk,(diff_spec _).2.2.2.2.1,generatorDifferential,map_add,map_neg,← inc_mk,
    row_inc,neg_zero,zero_add,map_sum]
  let j:↥(Finset.Ioo 0 (i+4)):=⟨i,Finset.mem_Ioo.mpr ⟨hi,by omega⟩⟩
  rw [Finset.sum_eq_single j]
  · rw [map_zsmul,E.split,row_mul]
    change eps i•(_ ⊗ₜ[ℤ] value φ (inc C (i+4-i)
      (E.key _ (Z.map (seg (i+4) i (i+4-i)).op x))))=_
    rw [Nat.add_sub_cancel_left,val_inc]
    rfl
  · intro p _ hp
    have h:i≠p.val:=fun e=>hp (Subtype.ext e.symm)
    rw [map_zsmul,E.split,row_off φ h,smul_zero]
  · intro h;exact (h (Finset.mem_attach _ _)).elim
end Cells
end Detect
namespace Detect
open Bar Raw
open Omega (diff eps eps_sq)
variable {C:ConnectedCoalgebra.{u}} {Z:SSet.{u}} {n:ℕ}
  {K:Type} [Field K] {E:Cells C Z}

structure Matched (E:Cells C Z) (K:Type) [Field K]:Prop where
  inj:∀ n, Function.Injective (E.ev (n:=n) (K:=K))
  reaches:∀ n, 0 < n → ∀ z∈NCo Z K n, ∃ f, E.ev f=z
namespace Matched

lemma closed (P:Matched E K) (f:L C n →ₗ[ℤ] K):
    cob Z K n (E.ev f)=0↔∀ x, f (delta (diff C) n x)=0:=by
  rw [← neg_eq_zero,← E.ev_delta]
  constructor
  · intro h
    have e:f∘ₗdelta (diff C) n=0:=P.inj (n+1) h
    exact fun x=>LinearMap.congr_fun e x
  exact fun h=>funext fun x=>h _

lemma cycle (P:Matched E K) (hn:0 < n) (z:Co Z K n) (hz:cob Z K n z=0):
    ∃ f:L C n →ₗ[ℤ] K, (∀ x, f (delta (diff C) n x)=0)∧E.ev f - z∈bounds Z K n:=by
  cases n with
  | zero=>omega
  | succ n =>
    obtain ⟨y,hy,cy,t,ht⟩:=normalized_cycle z hz
    obtain ⟨f,rfl⟩:=P.reaches _ hn _ hy
    exact ⟨f,(P.closed f).mp cy,(boundS _).mpr ⟨-t,by rw [map_neg,← ht,neg_sub]⟩⟩

lemma bounded (P:Matched E K) (hn:0 < n) (f:L C (n+1) →ₗ[ℤ] K):
    E.ev f∈bounds Z K (n+1)↔∃ g:L C n →ₗ[ℤ] K, ∀ x, g (delta (diff C) n x)=f x:=by
  constructor
  · intro h
    obtain ⟨t,ht⟩:=(boundS _).mp h
    obtain ⟨y,hy,he⟩:=normalize_witness (E.ev_norm f) _ ht
    obtain ⟨g,rfl⟩:=P.reaches n hn _ hy
    have e:-(g∘ₗdelta (diff C) n)=f:=by
      apply P.inj
      change -E.ev (g∘ₗdelta (diff C) n)=_
      rw [E.ev_delta,neg_neg,he]
    exact ⟨-g,fun x=>LinearMap.congr_fun e x⟩
  rintro ⟨g,hg⟩
  have e:f=g∘ₗdelta (diff C) n:=LinearMap.ext (fun x=>(hg x).symm)
  rw [e,E.ev_delta]
  exact Submodule.neg_mem _ (bound_cob _)

lemma below (P:Matched E K) (hn:0 < n)
    (h:∀ z:Co Z K (n+1), cob Z K (n+1) z=0 → z∈bounds Z K (n+1)):
    DualExact K (delta (diff C) (n+1)) (delta (diff C) n):=
  fun f hf=>(P.bounded hn f).mp (h _ ((P.closed f).mpr hf))
end Matched
end Detect
namespace Detect
open Bar Raw
open Omega (diff eps eps_sq)
variable {C:ConnectedCoalgebra.{u}} {Z:SSet.{u}} {i:ℕ}
  {H:Type} [CommRing H] {K:Type} [Field K]

def Universal (ρ:H →+* K):Prop:=
  ∀ f:H →ₗ[ℤ] K, ∀ a, f a=f 1 * ρ a

def mkScalar (ρ:H →+* K) (c:K):H →ₗ[ℤ] K:=
  (AddMonoidHom.mulLeft c).toIntLinearMap∘ₗρ.toAddMonoidHom.toIntLinearMap

def expand (ρ:H →+* K) (f:L C i →ₗ[ℤ] K):T C H i →ₗ[ℤ] K:=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun x a=>f x * ρ a)
    (by intros;rw [map_add,add_mul])
    (by intros;rw [map_zsmul,smul_mul_assoc])
    (by intros;rw [map_add,mul_add])
    (by intros;rw [map_zsmul,mul_smul_comm]))

def contract (g:T C H i →ₗ[ℤ] K):L C i →ₗ[ℤ] K:=
  g∘ₗ(TensorProduct.mk ℤ (L C i) H).flip 1
variable {ρ:H →+* K}

lemma expand_pair (ρ:H →+* K) (f:L C i →ₗ[ℤ] K) (x:L C i) (a:H):
    expand ρ f (x ⊗ₜ[ℤ] a)=f x * ρ a:=rfl

lemma Universal.on_pair (h:Universal ρ) (g:T C H i →ₗ[ℤ] K) (x:L C i) (a:H):
    g (x ⊗ₜ[ℤ] a)=contract g x * ρ a:=
  h (g∘ₗ(TensorProduct.mk ℤ (L C i) H x)) a

lemma exp_delta (ρ:H →+* K) (f:L C i →ₗ[ℤ] K)
    (x:T C H (i+1)):
    expand ρ f ((delta (diff C) i).rTensor H x)=expand ρ (f∘ₗdelta (diff C) i) x:=by
  induction x using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero,map_zero]
  | add a b ha hb=>rw [map_add,map_add,ha,hb,map_add]
  | tmul a b=>rw [LinearMap.rTensor_tmul,expand_pair,expand_pair];rfl

lemma exp_closed (ρ:H →+* K) {f:L C i →ₗ[ℤ] K}
    (hf:∀ x, f (delta (diff C) i x)=0) (x:T C H (i+1)):
    expand ρ f ((delta (diff C) i).rTensor H x)=0:=by
  induction x using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero]
  | add a b ha hb=>rw [map_add,map_add,ha,hb,zero_add]
  | tmul a b=>rw [LinearMap.rTensor_tmul,expand_pair,hf,zero_mul]

def modClass (E:Cells C Z) (ρ:H →+* K) (φ:L C 4 →ₗ[ℤ] H):=
  changeCoeff ρ.toAddMonoidHom Z 4 (E.ev φ)

lemma cap_ev (E:Cells C Z) (h:Universal ρ) (φ:L C 4 →ₗ[ℤ] H)
    (hi:0 < i) (g:T C H i →ₗ[ℤ] K):
    E.ev (g∘ₗcapMap (diff C) φ i) =
      eps i•mul (i+4) (E.ev (contract g)) (modClass E ρ φ):=by
  funext x
  rw [Cells.ev,LinearMap.comp_apply,E.key_cap φ hi,map_zsmul,h.on_pair]
  rfl

lemma adj_ev (E:Cells C Z) (ρ:H →+* K) (φ:L C 4 →ₗ[ℤ] H)
    (hi:0 < i) (f:L C i →ₗ[ℤ] K):
    E.ev ((eps i•expand ρ f)∘ₗcapMap (diff C) φ i) =
      mul (i+4) (E.ev f) (modClass E ρ φ):=by
  funext x
  rw [Cells.ev,LinearMap.comp_apply,E.key_cap φ hi,LinearMap.smul_apply,map_zsmul,
    expand_pair,smul_smul,eps_sq,one_smul]
  rfl
end Detect
namespace Detect
open Bar Raw
open Omega (diff eps eps_sq)
variable {C:ConnectedCoalgebra.{u}} {Z:SSet.{u}} {i:ℕ}
  {H:Type} [CommRing H] {K:Type} [Field K] {E:Cells C Z}
  {ρ:H →+* K} {φ:L C 4 →ₗ[ℤ] H}

lemma expand_primitive (h:Universal ρ) (g:T C H (i+1) →ₗ[ℤ] K)
    (r:L C i →ₗ[ℤ] K) (hr:∀ x, r (delta (diff C) i x)=contract g x)
    (y:T C H (i+1)):g y=expand ρ r ((delta (diff C) i).rTensor H y):=by
  rw [exp_delta]
  induction y using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero]
  | add a b ha hb=>rw [map_add,map_add,ha,hb]
  | tmul x a=>rw [h.on_pair,expand_pair,LinearMap.comp_apply,hr]

lemma Matched.sees (P:Matched E K) (h:Universal ρ)
    (hc:Periodic (modClass E ρ φ)) (hi:0 < i):
    Sees K (delta (diff C) (i+4)) (capMap (diff C) φ (i+1))
      ((delta (diff C) (i+1)).rTensor H) ((delta (diff C) i).rTensor H):=by
  rintro g hg ⟨f,hf⟩
  have he:E.ev (g∘ₗcapMap (diff C) φ (i+1))∈bounds Z K (i+5):=by
    apply (P.bounded (by omega) _).mpr
    exact ⟨f,fun x=>(hf x).symm⟩
  erw [cap_ev E h φ (i:=i+1) (by omega) g] at he
  have h':=(bounds Z K (i+5)).smul_mem (eps (i+1)) he
  rw [Int.cast_smul_eq_zsmul,smul_smul,eps_sq,one_smul] at h'
  have hy:cob Z K (i+1) (E.ev (contract g))=0:=by
    apply (P.closed _).mpr
    intro x
    have e:=hg (x ⊗ₜ[ℤ] (1:H))
    erw [LinearMap.rTensor_tmul] at e
    exact e
  obtain ⟨r,hr⟩:=(P.bounded hi _).mp (hc.inj _ _ rfl _ hy h')
  exact ⟨expand ρ r,expand_primitive h g r hr⟩

lemma Matched.hits (P:Matched E K) (ρ:H →+* K)
    (hc:Periodic (modClass E ρ φ)) (hi:0 < i):
    Hits K (delta (diff C) (i+4)) (delta (diff C) (i+3)) (capMap (diff C) φ i)
      ((delta (diff C) i).rTensor H):=by
  intro f hf
  obtain ⟨x,hx,he⟩:=hc.onto i (i+4) rfl _ ((P.closed f).mpr hf)
  obtain ⟨g,hg,eg⟩:=P.cycle hi x hx
  let t:=eps i•expand ρ g
  have h:E.ev (f - t∘ₗcapMap (diff C) φ i)∈bounds Z K (i+4):=by
    change E.ev f - E.ev ((eps i•expand ρ g)∘ₗcapMap (diff C) φ i)∈_
    rw [adj_ev E ρ φ hi]
    have e:=bound_mulL (n:=i+4) rfl eg hc.closed
    rw [mul_subL] at e
    have w:=Submodule.add_mem _ e he
    rw [sub_add_sub_cancel] at w
    exact (Submodule.neg_mem_iff _).mp (by rw [neg_sub];exact w)
  obtain ⟨r,hr⟩:=(P.bounded (n:=i+3) (by omega) _).mp h
  refine ⟨t,r,?_,fun a=>?_⟩
  · intro y
    unfold t
    change eps i•expand ρ g ((delta (diff C) i).rTensor H y)=0
    rw [exp_closed ρ hg,izero]
  exact (sub_eq_iff_eq_add.mp (hr a).symm)

lemma Matched.live (P:Matched E K) (h:Universal ρ)
    (hc:Periodic (modClass E ρ φ)):Tests K (diff C) φ where
  low n hn hn':=P.below hn (hc.low _ (by omega) (by omega))
  initial g e:=by
    obtain ⟨f,hf⟩:=e
    have he:E.ev (g∘ₗφ)∈bounds Z K 4:=
      (P.bounded (n:=3) (by decide) _).mpr ⟨f,fun x=>(hf x).symm⟩
    have eq:E.ev (g∘ₗφ)=g 1•modClass E ρ φ:=funext fun a=>h g _
    rw [eq] at he
    have hg:=hc.generator.nonzero _ he
    intro y
    rw [h g y,hg,zero_mul]
  fst f hf:=by
    obtain ⟨c,hc⟩:=hc.generator.span _ ((P.closed f).mpr hf)
    have he:E.ev (f - mkScalar ρ c∘ₗφ)∈bounds Z K 4:=by
      change E.ev f - c•modClass E ρ φ∈_
      exact (Submodule.neg_mem_iff _).mp (by rw [neg_sub];exact hc)
    obtain ⟨r,hr⟩:=(P.bounded (n:=3) (by decide) _).mp he
    exact ⟨mkScalar ρ c,r,fun _=>map_zero _,
      fun x=>sub_eq_iff_eq_add.mp (hr x).symm⟩
  span _ hi:=P.hits ρ hc hi
  inj _ hi:=P.sees h hc hi
end Detect
namespace Detect
open Bar Raw
open Omega (diff)
variable {C:ConnectedCoalgebra.{u}} {Z:SSet.{u}} {i:ℕ}
  {H:Type} [AddCommGroup H] {K:Type} [Field K] {E:Cells C Z}
  {φ:L C 4 →ₗ[ℤ] H}

lemma extinct (h:∀ f:H →ₗ[ℤ] K, ∀ a, f a=0)
    (hl:∀ i, 0 < i → DualExact K (delta (diff C) (i+1)) (delta (diff C) i)):
    Tests K (diff C) φ where
  low n hn _:=hl n hn
  initial g _:=h g
  fst f hf:=by
    obtain ⟨r,hr⟩:=hl 3 (by decide) f hf
    exact ⟨0,r,fun _=>rfl,fun x=>by rw [hr,LinearMap.zero_apply,add_zero]⟩
  span i hi f hf:=by
    obtain ⟨r,hr⟩:=hl (i+3) (by omega) f hf
    exact ⟨0,r,fun _=>rfl,fun x=>by rw [hr,LinearMap.zero_apply,add_zero]⟩
  inj i _ g _ _:=by
    refine ⟨0,fun a=>?_⟩
    rw [LinearMap.zero_apply]
    induction a using TensorProduct.induction_on with
    | zero=>rw [map_zero]
    | add a b ha hb=>rw [map_add,ha,hb,zero_add]
    | tmul x a=>exact h (g∘ₗTensorProduct.mk ℤ (L C (i+1)) H x) a

lemma extinct_zero (K:Type) [Field K] {p:ℕ} [CharP K p]
    {M:Type*} [AddCommGroup M] (h:∀ a:M, ∃ b, p•b=a)
    (f:M →ₗ[ℤ] K) (a:M):f a=0:=by
  obtain ⟨b,rfl⟩:=h a
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero,zero_smul]

lemma universal_of_den {H:Type} [CommRing H] (ρ:H →+* K)
    (d:∀ x:H, ∃ n:ℕ, (n:K)≠0∧∃ a:ℤ, (n:H)*x=a):
    Universal ρ:=by
  intro f x
  obtain ⟨n,hn,a,ha⟩:=d x
  apply mul_left_cancel₀ hn
  have g:=congrArg ρ ha
  rw [map_mul,map_natCast,map_intCast] at g
  have t:n•x=a•(1:H):=by
    rw [← Nat.cast_smul_eq_nsmul H,← Int.cast_smul_eq_zsmul H,smul_eq_mul,smul_eq_mul,mul_one,ha]
  have e:=congrArg f t
  rw [map_nsmul,map_zsmul,← Nat.cast_smul_eq_nsmul K,← Int.cast_smul_eq_zsmul K,
    smul_eq_mul,smul_eq_mul] at e
  rw [mul_left_comm (n:K),g,e,mul_comm]
end Detect
namespace Detect
open Bar Raw
open Omega (diff diff_spec)
variable (Z:SSet.{u}) [Unique (Z _⦋0⦌)]

def integral:Cells (Integral.C Z) Z where
  cell _ x:=Finsupp.single x 1
  natural _ _:=Integral.push_single _ _
  diag _ _:=Integral.diagonal_single _ _
variable {Z}

lemma integral_ev {K:Type} [AddCommGroup K] {n:ℕ}:
    Function.Injective ((integral Z).ev (K:=K) (n:=n)):=by
  intro f g h
  let q:(Z _⦋n⦌ →₀ ℤ) →ₗ[ℤ] L (Integral.C Z) n:=
    (discardedChains (Integral.C Z) n).mkQ.toAddMonoidHom.toIntLinearMap
  have e:f∘ₗq=g∘ₗq:=Integral.ext_one fun x=>congrFun h x
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩:=(discardedChains (Integral.C Z) n).mkQ_surjective a
  exact LinearMap.congr_fun e b

lemma integral_reach {K:Type} [AddCommGroup K] {n:ℕ} (hn:0 < n) (z:Co Z K n)
    (hz:z∈NCo Z K n):∃ f, (integral Z).ev f=z:=by
  cases n with
  | zero=>omega
  | succ n =>
    let C:=Integral.C Z
    let a:Chains C (n+1) →ₗ[ℤ] K:=Finsupp.linearCombination ℤ z
    have h (x:Z _⦋n+1⦌):a ((integral Z).cell _ x)=z x:=by
      change Finsupp.linearCombination ℤ z (Finsupp.single x 1)=_
      rw [Finsupp.linearCombination_single,one_smul]
    have ha:discardedChains C (n+1) ≤ LinearMap.ker a:=by
      apply iSup_le
      intro j
      have e:(a∘ₗdegeneracy C j)=0:=by
        apply Integral.ext_one
        intro x
        change a (restr C (SimplexCategory.σ j) ((integral Z).cell n x))=0
        rw [(integral Z).natural,h]
        exact norm_point.mp hz j x
      rintro _ ⟨x,rfl⟩
      exact LinearMap.congr_fun e x
    exact ⟨((discardedChains C (n+1)).liftQ a ha).toAddMonoidHom.toIntLinearMap,funext h⟩

lemma matchIntegral (Z:SSet.{u}) [Unique (Z _⦋0⦌)] (K:Type) [Field K]:
    Matched (integral Z) K:=⟨fun _=>integral_ev,fun _ hi=>integral_reach hi⟩

lemma integral_sparse (hr:Reduced Z):Sparse (Integral.C Z):=by
  intro i hi x
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact gen0 _
  have e:generator (Integral.C Z) 1=0:=by
    apply Integral.ext_one
    intro a
    obtain ⟨b,hb⟩:=hr 1 (by decide)
    have e:=(hb a).symm.trans (hb (Z.σ 0 default))
    rw [e,← Integral.push_single (Z.σ 0)]
    exact gen_deg (C:=Integral.C Z) 0 (Finsupp.single default 1)
  rw [e,LinearMap.zero_apply]

lemma integral_flat (i:ℕ):Module.Flat ℤ (L (Integral.C Z) i):=by
  let _:IsAddTorsionFree (Chains (Integral.C Z) i):=
    inferInstanceAs (IsAddTorsionFree (Z _⦋i⦌ →₀ ℤ))
  exact flat_normal _ _
end Detect
namespace Detect
open Bar Raw
open Omega (diff diff_spec)
variable {Z:SSet.{u}} [Unique (Z _⦋0⦌)] {z:Co Z Patch.L 4}

lemma universal_L {K:Type} [Field K] (ρ:Patch.L →+* K) (h:(2:K)≠0):
    Universal ρ:=by
  apply universal_of_den
  intro a
  obtain ⟨n,hn,e⟩:=Patch.clear Patch.dyad a
  exact ⟨n,Patch.live_dyad h _ hn,e⟩

lemma universal_Q:Universal (RingHom.id ℚ):=by
  apply universal_of_den
  intro a
  exact ⟨a.den,by exact_mod_cast a.den_ne_zero,a.num,by simp⟩

lemma basic_integral (hz:Patch.Standard z) (hr:Reduced Z)
    {φ:L (Integral.C Z) 4 →ₗ[ℤ] Patch.L} (e:(integral Z).ev φ=z):
    Basic (diff (Integral.C Z)) φ:=by
  refine ⟨integral_sparse hr,diff_spec _,fun i=>integral_flat i,flat_int _,?_⟩
  have eq:φ∘ₗdelta (diff (Integral.C Z)) 4=0:=by
    apply integral_ev
    rw [Cells.ev_delta,e,hz.closed,neg_zero]
    rfl
  exact fun a=>LinearMap.congr_fun eq a

lemma poly_integral (hz:Patch.Standard z) (hr:Reduced Z)
    {φ:L (Integral.C Z) 4 →ₗ[ℤ] Patch.L} (e:(integral Z).ev φ=z):
    Polynomial (diff (Integral.C Z)) φ:=by
  apply criterion (basic_integral hz hr e)
  · apply (matchIntegral _ ℚ).live (universal_L Patch.embedL (by norm_num))
    rw [modClass,e];exact hz.rat
  intro p hp
  by_cases h:p=2
  · subst p
    apply extinct
    · apply extinct_zero (ZMod 2) (p:=2)
      intro a
      obtain ⟨w,hw⟩:=Patch.unitL
      refine ⟨↑w⁻¹ * a,?_⟩
      rw [← Nat.cast_smul_eq_nsmul Patch.L,smul_eq_mul,Nat.cast_ofNat,← hw,← mul_assoc,Units.mul_inv,one_mul]
    intro i hi
    exact (matchIntegral Z _).below hi (hz.two.2 i)
  have h2:(2:ZMod p)≠0:=Patch.two_ne p hp.out h
  let g:Patch.L →+* ZMod p:=Patch.reduce (Patch.live_dyad h2)
  apply (matchIntegral _ _).live (universal_L g h2)
  rw [modClass,e]
  exact hz.odd p h g
end Detect
namespace Twist
open Raw SSet Opposite
variable {n m:ℕ}

abbrev QForm (n:ℕ):=↥(forms (Δ[n]:SSet.{u}) ℚ 4 true)

def unpack (f:C4 n):Co (Δ[n]:SSet.{u}) ℚ 4:=
  fun x=>f (x 0) (x 1) (x 2) (x 3) (x 4)

lemma equation (f:C4 n) (s:(Δ[n]:SSet.{u}) _⦋5⦌):
    cob _ ℚ 4 (unpack f) s=0 ↔
      f (s 1) (s 2) (s 3) (s 4) (s 5) =
        f (s 0) (s 2) (s 3) (s 4) (s 5) - f (s 0) (s 1) (s 3) (s 4) (s 5) +
        f (s 0) (s 1) (s 2) (s 4) (s 5) - f (s 0) (s 1) (s 2) (s 3) (s 5) +
        f (s 0) (s 1) (s 2) (s 3) (s 4):=by
  rw [cob_point]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (1:ℤ)•f (s 1) (s 2) (s 3) (s 4) (s 5) +
    ((-1:ℤ)•f (s 0) (s 2) (s 3) (s 4) (s 5) +
    ((1:ℤ)•f (s 0) (s 1) (s 3) (s 4) (s 5) +
    ((-1:ℤ)•f (s 0) (s 1) (s 2) (s 4) (s 5) +
    ((1:ℤ)•f (s 0) (s 1) (s 2) (s 3) (s 5) +
    (-1:ℤ)•f (s 0) (s 1) (s 2) (s 3) (s 4)))))=0↔_
  simp only [one_smul,neg_one_smul]
  rw [add_eq_zero_iff_eq_neg]
  abel_nf

lemma close_iff (f:C4 n):
    cob (Δ[n]:SSet.{u}) ℚ 4 (unpack f)=0↔Closed4 f:=by
  constructor
  · intro h a b c d e g hab hbc hcd hde heg
    let t:Fin 6 → Vert n:=![a,b,c,d,e,g]
    have hm:Monotone t:=by
      rw [Fin.monotone_iff_le_succ]
      intro j
      fin_cases j
      · exact hab
      · exact hbc
      · exact hcd
      · exact hde
      · exact heg
    let s:(Δ[n]:SSet.{u}) _⦋5⦌:=
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨t,hm⟩)
    exact (equation f s).mp (congrFun h s)
  intro h
  funext s
  have hm:=stdSimplex.monotone_apply s
  exact (equation f s).mpr (h _ _ _ _ _ _ (hm (by decide)) (hm (by decide)) (hm (by decide))
    (hm (by decide)) (hm (by decide)))

lemma strict4 (s:(Δ[n]:SSet.{u}) _⦋4⦌):
    StrictMono s↔s 0 < s 1∧s 1 < s 2∧s 2 < s 3∧s 3 < s 4:=by
  constructor
  · intro h
    exact ⟨h (by decide),h (by decide),h (by decide),h (by decide)⟩
  rintro ⟨h₀,h₁,h₂,h₃⟩
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

def decode (f:K n):QForm.{u} n:=by
  refine ⟨unpack f.val,?_,LinearMap.mem_ker.mpr ((close_iff _).mpr (coc f))⟩
  apply (norm_point (d:=3)).mpr
  intro j x
  apply van
  intro h
  have e:=(stdSimplex.mem_nonDegenerate_iff_strictMono _).mpr ((strict4 _).mpr h)
  apply e
  rw [SSet.degenerate_eq_iUnion_range_σ,Set.mem_iUnion]
  exact ⟨j,x,rfl⟩

def lab (z:QForm.{u} n):C4 n:=fun a b c d e =>
  if h:a < b∧b < c∧c < d∧d < e then
    z.val (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      (⟨![a,b,c,d,e],by
        rw [Fin.monotone_iff_le_succ]
        intro j
        fin_cases j
        · exact h.1.le
        · exact h.2.1.le
        · exact h.2.2.1.le
        · exact h.2.2.2.le⟩:Fin 5 →o Vert n)))
  else 0

lemma unpack_lab (z:QForm.{u} n):unpack (lab z)=z.val:=by
  funext s
  rw [unpack,lab]
  split
  · apply congrArg z.val
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rename_i h
  have hs:s∈(Δ[n]:SSet.{u}).degenerate 4:=by
    by_contra hn
    exact h ((strict4 s).mp ((stdSimplex.mem_nonDegenerate_iff_strictMono _).mp hn))
  rw [SSet.degenerate_eq_iUnion_range_σ,Set.mem_iUnion] at hs
  obtain ⟨j,x,rfl⟩:=hs
  exact (norm_point.mp (form_normal z) j x).symm

def encode (z:QForm.{u} n):K n:=
  ⟨lab z,fun a b c d e h=>dif_neg h,(close_iff.{u} _).mp (by rw [unpack_lab,form_closed])⟩

lemma dec_enc (z:QForm.{u} n):decode (encode z)=z:=Subtype.ext (unpack_lab z)

lemma enc_dec (z:K n):encode (decode.{u} z)=z:=by
  apply Subtype.ext
  funext a b c d e
  change lab _ _ _ _ _ _=_
  rw [lab]
  split
  · rfl
  exact (van z _ _ _ _ _ (by assumption)).symm

lemma encode_nat (z:QForm.{u} n) (t:⦋m⦌ ⟶ ⦋n⦌):
    encode (res (stdSimplex.map t) z)=pullK t.toOrderHom (encode z):=by
  have hd:decode.{u} (pullK t.toOrderHom (encode z)) =
      res (stdSimplex.map t) (decode.{u} (encode z)):=rfl
  rw [dec_enc] at hd
  rw [← hd,enc_dec]
end Twist
namespace Twist
open Raw SSet Opposite
variable {n m:ℕ}

lemma encode_zero:encode (0:QForm.{u} n)=0:=by
  apply Subtype.ext
  funext a b c d e
  change lab _ _ _ _ _ _=0
  rw [lab]
  split <;> rfl

lemma decode_zero:decode.{u} (0:K n)=0:=by
  rw [← encode_zero.{u},dec_enc]

lemma decode_nat (z:K n) (t:⦋m⦌ ⟶ ⦋n⦌):
    decode.{u} (pullK t.toOrderHom z)=res (stdSimplex.map t) (decode z):=rfl

lemma encode_full (z:QForm.{u} 4):
    (encode z).val 0 1 2 3 4=z.val (yonedaEquiv (𝟙 _)):=
  congrFun (unpack_lab z) (yonedaEquiv (𝟙 _))
end Twist
namespace Twist
open Raw Detect Bar SSet Opposite
variable {Z:SSet.{u}} {z:Co Z Patch.L 4}

def liftZ (h:Patch.Standard z):forms Z Patch.L 4 true:=
  ⟨z,h.norm,LinearMap.mem_ker.mpr h.closed⟩

def toClass (h:Patch.Standard z):Class4 Z where
  val n x:=encode (convertForm Patch.embedL.toAddMonoidHom
    (atSimplex (classify (liftZ h)) x))
  integral n x a b c d e:=by
    rw [modZ_eq_zero]
    change ∃ t:Lat, (t:ℚ)=lab _ a b c d e
    rw [lab]
    split
    · exact ⟨_,rfl⟩
    exact ⟨0,rfl⟩
  natural {a b} f x:=by
    let y:=convertForm Patch.embedL.toAddMonoidHom (liftZ h)
    have h:atSimplex (classify y) (Z.map f x) =
        res (stdSimplex.map f.unop) (atSimplex (classify y) x):=
      ConcreteCategory.congr_hom ((classify y).naturality f) x
    exact (congrArg encode h).trans (encode_nat _ _)

lemma toClass_value (h:Patch.Standard z) (x:Z _⦋4⦌):
    ((toClass h).val (op ⦋4⦌) x).val 0 1 2 3 4=(z x:ℚ):=by
  unfold toClass
  rw [encode_full]
  change (z ((yonedaEquiv.symm x).app _ (yonedaEquiv (𝟙 _))):ℚ)=_
  rw [yonedaEquiv_symm_app_id]

def toInput [Unique (Z _⦋0⦌)] (hr:Reduced Z) (hk:Z.KanComplex) (h:Patch.Standard z):
    Input Z:=by
  let φ:=(integral_reach (by decide) z h.norm).choose
  have he:(integral Z).ev φ=z:=(integral_reach (by decide) z h.norm).choose_spec
  refine ⟨hk,toClass h,φ,poly_integral h hr he,compatible_on_basis _ _ ?_⟩
  intro x
  erw [toClass_value,← inc_mk,val_inc]
  exact congrArg (fun t:Patch.L=>(t:ℚ)) (congrFun he x).symm
end Twist
namespace Twist
open Raw Detect Bar SSet Omega
variable {m n:ℕ}

def qcell (n:ℕ) (x:K₄.{u} _⦋n⦌):Chains RR.{u} n:=(1,atom (encode x) 1)

def rational:Cells RR.{u} K₄.{u} where
  cell:=qcell
  natural {m n} t x:=by
    refine Prod.ext rfl ?_
    change pullV t.toOrderHom (atom (encode x) 1) =
      atom (encode (res (stdSimplex.map t) x)) 1
    rw [pullV_atom]
    exact congrArg (fun z=>atom z 1) (encode_nat (n:=n) (m:=m) x t).symm
  diag n x:=by
    let a:Chains DD.{u} n:=point (encode x)
    have h:Coalgebra.comul (R:=ℤ) a=a ⊗ₜ[ℤ] a:=(gl (encode x)).comul_eq_tmul_self
    change Coalgebra.comul (R:=ℤ) (chain π n a)=chain π n a ⊗ₜ[ℤ] chain π n a
    rw [← nat_comul,h,map_tmul]

def qincl (n:ℕ) (x:V.{u} n):Chains RR.{u} n:=(0,x)

lemma span_R (f:Chains RR.{u} n →ₗ[ℤ] ℚ)
    (h:∀ a, f (baseR n a)=0) (he:∀ x, f (qcell n x)=0)
    (x:Chains RR.{u} n):f x=0:=by
  let g:V.{u} n →ₗ[ℤ] ℚ:=f∘ₗLinearMap.inr ℤ ℤ (V.{u} n)
  have aux (y:V.{u} n):g y=0:=by
    induction y using Finsupp.induction_linear with
    | zero=>rw [map_zero]
    | add a b ha hb=>rw [map_add,ha,hb,zero_add]
    | single i c =>
      let a:=decode.{u} i.down.val
      let l:=g∘ₗ(Finsupp.lsingle i:ℚ →ₗ[ℤ] V.{u} n)
      have eq:qcell n a=baseR n 1 + qincl n (Finsupp.single i 1):=by
        refine Prod.ext (by change (1:ℤ)=1+0;rw [add_zero]) ?_
        change atom (encode (decode.{u} i.down.val)) 1=(0:V.{u} n) + Finsupp.single i 1
        rw [enc_dec,zero_add,atom_ne]
      have e:=he a
      rw [eq,map_add,h,zero_add] at e
      have el:l 1=0:=e
      change l c=0
      rw [universal_Q l c,el,zero_mul]
  have eq:x=baseR n x.1 + qincl n x.2:=
    Prod.ext (add_zero x.1).symm (zero_add x.2).symm
  rw [eq,map_add,h,zero_add]
  exact aux _

lemma base_zero (n:ℕ) (a:ℤ):(discardedChains RR.{u} n).mkQ (baseR n a)=0:=by
  rw [← linear_inc (C:=RR.{u}) n ((discardedChains RR.{u} n).mkQ (baseR n a)),
    inc_mk,gen_R_base,map_zero]

lemma inj_R:Function.Injective (rational.{u}.ev (K:=ℚ) (n:=n)):=by
  intro f g h
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩:=(discardedChains RR.{u} n).mkQ_surjective x
  apply sub_eq_zero.mp
  let l:=(f-g)∘ₗ(discardedChains RR.{u} n).mkQ.toAddMonoidHom.toIntLinearMap
  have h₁ (a:ℤ):l (baseR n a)=0:=by
    change (f-g) ((discardedChains RR.{u} n).mkQ _)=0
    rw [base_zero,map_zero]
  exact span_R l h₁ (fun a=>sub_eq_zero.mpr (congrFun h a)) x
end Twist
namespace Twist
open Raw Detect Bar SSet Opposite
variable {n:ℕ}

def qlin (z:Raw.Co K₄.{u} ℚ n):Chains RR.{u} n →ₗ[ℤ] ℚ:=
  ((Finsupp.linearCombination ℚ (fun i:Idx.{u} n =>
    z (decode i.down.val))).restrictScalars ℤ)∘ₗLinearMap.snd ℤ ℤ (V.{u} n)

lemma rzero (hn:0 < n) {z:Raw.Co K₄.{u} ℚ n} (hz:z∈NCo K₄.{u} ℚ n):
    z (0:QForm.{u} n)=0:=by
  cases n with
  | zero=>omega
  | succ n =>
    have e:K₄.{u}.σ 0 (0:QForm.{u} n)=(0:QForm.{u} (n+1)):=
      Subtype.ext (map_zero (back _ ℚ 4))
    exact e ▸ norm_point.mp hz 0 (0:QForm.{u} n)

lemma qlin_eval (hn:0 < n) {z:Raw.Co K₄.{u} ℚ n} (hz:z∈NCo K₄.{u} ℚ n)
    (x:K₄.{u} _⦋n⦌):qlin z (qcell n x)=z x:=by
  change Finsupp.linearCombination ℚ (fun i:Idx.{u} n=>z (decode i.down.val))
    (atom (encode x) 1)=_
  by_cases h:encode x=0
  · have he:=dec_enc x
    rw [h,decode_zero] at he
    rw [h,atom_zero,map_zero,← he,rzero hn hz]
  rw [atom,dif_pos h,Finsupp.linearCombination_single,one_smul]
  exact congrArg z (dec_enc x)

lemma reach_R (hn:0 < n) (z:Raw.Co K₄.{u} ℚ n) (hz:z∈NCo K₄.{u} ℚ n):
    ∃ f, rational.{u}.ev f=z:=by
  have h:discardedChains RR.{u} n ≤ LinearMap.ker (qlin z):=by
    cases n with
    | zero=>omega
    | succ n =>
      apply iSup_le
      rintro i _ ⟨x,rfl⟩
      refine span_R (qlin z∘ₗdegeneracy RR.{u} i) ?_ ?_ x
      · intro a
        have e:degeneracy RR.{u} i (baseR _ a)=baseR _ a:=
          Prod.ext rfl (map_zero (pullV (SimplexCategory.σ i).toOrderHom))
        rw [LinearMap.comp_apply,e]
        change Finsupp.linearCombination ℚ (fun i:Idx.{u} (n+1)=>z (decode i.down.val)) (0:V.{u} (n+1))=0
        rw [map_zero]
      intro t
      have et:degeneracy RR.{u} i (qcell n t)=qcell _ (K₄.{u}.σ i t):=
        rational.natural (SimplexCategory.σ i) t
      rw [LinearMap.comp_apply,et,qlin_eval hn hz,norm_point.mp hz]
  exact ⟨((discardedChains RR.{u} n).liftQ (qlin z) h).toAddMonoidHom.toIntLinearMap,
    funext (qlin_eval hn hz)⟩

lemma matched_R:Matched rational.{u} ℚ:=
  ⟨fun _=>inj_R,fun _ hn=>reach_R hn⟩
end Twist
namespace Twist
open Raw Detect Bar Opposite
open Omega (diff diff_spec)

lemma qvalue:
    rational.{u}.ev φR=read (𝟙 K₄.{u}):=by
  funext x
  change (eval 4 (atom (encode x) 1)).val 0 1 2 3 4=_
  rw [eval_atom,one_smul]
  exact encode_full x

lemma rat_flat (n:ℕ):Module.Flat ℤ (L RR.{u} n):=by
  let _:IsAddTorsionFree (Chains RR.{u} n):=
    inferInstanceAs (IsAddTorsionFree (ℤ × V.{u} n))
  exact flat_normal _ _

lemma rat_basic:Basic (diff RR.{u}) φR:=by
  refine ⟨RR_sparse,diff_spec _,rat_flat,flat_int _,?_⟩
  have e:cob K₄.{u} ℚ 4 (rational.ev φR)=0:=by
    rw [qvalue]
    exact form_closed (recover (𝟙 _))
  exact (matched_R.closed φR).mp e

lemma div_q {p:ℕ} (hp:p≠0) (a:ℚ):∃ b:ℚ, p•b=a:=
  ⟨a / p, by rw [← Nat.cast_smul_eq_nsmul ℚ,smul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hp)]⟩

lemma div_R (n:ℕ) {p:ℕ} (hp:p≠0) (x:L RR.{u} n):
    ∃ y:L RR.{u} n, p•y=x:=by
  obtain ⟨x,rfl⟩:=(discardedChains RR.{u} n).mkQ_surjective x
  let v:V.{u} n:=(p:ℚ)⁻¹•x.2
  have hv:p•v=x.2:=by
    unfold v
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hp),one_smul]
  let a:Chains RR.{u} n:=qincl n v
  have e:baseR n x.1 + p•a=x:=
    Prod.ext (show x.1 + p•(0:ℤ)=_ from by simp) (show (0:V.{u} n) + p•v=_ from by rw [hv,zero_add])
  refine ⟨(discardedChains RR.{u} n).mkQ a,?_⟩
  have h:=congrArg (discardedChains RR.{u} n).mkQ e
  rw [map_add,base_zero,zero_add,map_nsmul] at h
  exact h

lemma rat_poly:Polynomial (diff RR.{u}) φR:=by
  apply criterion rat_basic
  · apply matched_R.live universal_Q
    rw [modClass,qvalue]
    exact Model.periodic_4
  intro p hp
  apply extinct (extinct_zero (ZMod p) (div_q hp.out.ne_zero))
  intro i _ f _
  exact ⟨0,fun x=>(extinct_zero (ZMod p) (div_R _ hp.out.ne_zero) f x).symm⟩

lemma endpoints {X Y:SSet.{u}} [Unique (X _⦋0⦌)] [Unique (Y _⦋0⦌)]
    {x:Co X Patch.L 4} {y:Co Y Patch.L 4} (hx:Reduced X) (hy:Reduced Y)
    (kx:X.KanComplex) (ky:Y.KanComplex) (sx:Patch.Standard x) (sy:Patch.Standard y):
    ∃ C D:ConnectedCoalgebra.{u},
      IsIntegralChains X C∧IsIntegralChains Y D∧Relation.EqvGen omegaStep C D:=
  zigzag rat_poly (toInput hx kx sx) (toInput hy ky sy)
end Twist
namespace Patch

abbrev F:=ZMod 17
instance primeFact:Fact (Nat.Prime 17):=⟨prime17⟩
lemma two_17:(2:F)≠0:=by decide
def rho:L →+* F:=reduce (K:=F) (live_dyad two_17)

lemma rho_power (n:ℕ):(((2:F)^n)^8)=1:=by
  rw [← pow_mul,mul_comm,pow_mul,show (2:F)^8=1 by decide,one_pow]

lemma rho_num {a b:ℤ} {k:ℕ} (e:a*b=(2:ℤ)^k):
    (a:F)^8=1:=by
  have h:=congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_pow] at h
  have ha:a.natAbs ∣ (2:ℕ)^k:=⟨b.natAbs,h.symm⟩
  obtain ⟨i,_,hi⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp ha
  have g:a=((2:ℤ)^i) ∨ a=-((2:ℤ)^i):=by
    rw [← Nat.cast_ofNat (R:=ℤ) (n:=2),← Nat.cast_pow,← hi]
    omega
  rcases g with rfl|rfl
  · push_cast; exact rho_power _
  push_cast
  rw [Even.neg_pow (show Even 8 from ⟨4,rfl⟩)]
  exact rho_power _

lemma unit_17 {x y:L} (h:x*y=1):(rho x)^8=1:=by
  obtain ⟨_,⟨i,rfl⟩,a,ha⟩:=clear dyad x
  obtain ⟨_,⟨j,rfl⟩,b,hb⟩:=clear dyad y
  push_cast at ha hb
  have e:a*b=(2:ℤ)^(i+j):=by
    have e':(a:L)*(b:L)=(2:L)^(i+j):=by
      rw [← ha,← hb,mul_mul_mul_comm,h,mul_one,pow_add]
    exact_mod_cast e'
  have g:=congrArg rho ha
  rw [map_mul,map_pow,map_ofNat,map_intCast] at g
  have ht:=rho_num e
  rw [← g,mul_pow,rho_power,one_mul] at ht
  exact ht
end Patch
namespace Patch
open Raw Detect SSet
variable {Z W:SSet.{u}} {z:Co Z L 4} {w:Co W L 4}

def image (z:Co Z L 4) {K:Type} [Field K] (f:L →+* K):=
  changeCoeff f.toAddMonoidHom Z 4 z

lemma image_closed (hz:Standard z) {K:Type} [Field K] (ρ:L →+* K):
    cob Z K 4 (image z ρ)=0:=by rw [image,coeff_cob,hz.closed,map_zero]

def Degree (f:Z ⟶ W) (z:Co Z L 4) (w:Co W L 4) (a:L):Prop:=
  ∀ {K:Type} [Field K] (ρ:L →+* K), Periodic (image z ρ) →
    ρ a•image z ρ - back f K 4 (image w ρ)∈bounds Z K 4

lemma degree [Unique (Z _⦋0⦌)] (hr:Reduced Z) (hz:Standard z) (hw:Standard w)
    (f:Z ⟶ W):∃ a, Degree f z w a:=by
  obtain ⟨φ,hφ⟩:=integral_reach (by decide) z hz.norm
  obtain ⟨ψ,hψ⟩:=integral_reach (by decide) (back f L 4 w) (norm_back f hw.norm)
  obtain ⟨x,hx,hv⟩:=(poly_integral hz hr hφ).onto 1
  refine ⟨ψ x,?_⟩
  intro K _ ρ hp
  obtain ⟨c,hc⟩:=hp.generator.span _ (back_closed f (image_closed hw ρ))
  let t:=mkScalar ρ c∘ₗφ - mkScalar ρ 1∘ₗψ
  have eq:(integral Z).ev t=c•image z ρ - back f K 4 (image w ρ):=by
    funext s
    change c * ρ ((integral Z).ev φ s) - 1 * ρ ((integral Z).ev ψ s)=_
    rw [hφ,hψ,one_mul]
    rfl
  rw [← eq] at hc
  obtain ⟨r,hr⟩:=((matchIntegral _ K).bounded (n:=3) (by decide) t).mp hc
  have e:=hr x
  rw [hx,map_zero] at e
  change 0=c * ρ (φ x) - 1 * ρ (ψ x) at e
  rw [hv,map_one,mul_one,one_mul,eq_comm,sub_eq_zero] at e
  rw [← e,← eq]
  exact hc

lemma degree_units {f:Z ⟶ W} {g:W ⟶ Z} {a b:L}
    (hz:Standard z) (hw:Standard w) (hf:Degree f z w a) (hg:Degree g w z b)
    (H:SSet.Homotopy (f≫g) (𝟙 Z)):a*b=1:=by
  have h:=(bounds Z ℚ 4).add_mem
    ((bounds Z ℚ 4).smul_mem (embedL b) (hf embedL hz.rat))
    (bound_back f (hg embedL hw.rat))
  have e:=hom_bounds H (image_closed hz embedL)
  rw [back_id,back_comp] at e
  rw [smul_sub,smul_smul,map_sub,show back f ℚ 4 (embedL b•image w embedL) =
    embedL b•back f ℚ 4 (image w embedL) from rfl,sub_add_sub_cancel] at h
  have he:=Submodule.sub_mem _ h e
  rw [sub_sub_sub_cancel_right] at he
  have t:embedL b * embedL a - 1=0:=hz.rat.generator.nonzero _
    (by rw [sub_smul,one_smul];exact he)
  apply Subtype.ext
  change embedL (a*b)=embedL 1
  rw [map_mul,map_one,mul_comm,← sub_eq_zero,t]

lemma h_neces [Unique (Z _⦋0⦌)] [Unique (W _⦋0⦌)]
    (rz:Reduced Z) (rw':Reduced W) (hz:Standard z) (hw:Standard w)
    (h:HomotopyEquivalent Z W):
    ∃ (f:Z ⟶ W) (k:F), k^8=1 ∧
      k•image z rho - back f F 4 (image w rho)∈bounds Z F 4:=by
  obtain ⟨f,g,⟨H⟩,_⟩:=h
  obtain ⟨a,ha⟩:=degree rz hz hw f
  obtain ⟨b,hb⟩:=degree rw' hw hz g
  exact ⟨f,rho a,unit_17 (degree_units hz hw ha hb H),ha rho (hz.odd 17 (by decide) _)⟩
end Patch
namespace Raw
open SSet
variable {K:Type} [Field K] {Y:SSet.{u}} {n:ℕ}

/-- A finite list of representatives for a cohomology basis. -/
structure Frame (Y:SSet.{u}) (K:Type) [Field K] (n:ℕ) where
  rank:ℕ
  z:Fin rank → Co Y K n
  closed:∀ i, cob Y K n (z i)=0
  ends:∀ a, cob Y K n a=0 → ∃ c:Fin rank → K,
    (∑ i, c i•z i) - a∈bounds Y K n
  unique:∀ c:Fin rank → K, (∑ i, c i•z i)∈bounds Y K n → ∀ i, c i=0

lemma has_frame (K:Type) [Field K] (Y:SSet.{u}) (n:ℕ) [Finite (Y _⦋n⦌)]:
    Nonempty (Frame Y K n):=by
  classical
  let _:=Fintype.ofFinite (Y _⦋n⦌)
  let B:=bounds Y K n
  let d:=Model.cobLinear K Y n
  let S:=(LinearMap.ker d).map B.mkQ
  let b:=Module.finBasis K S
  choose z hz he using fun i=>show ∃ x∈LinearMap.ker d, B.mkQ x=(b i).val from
    (b i).property
  have eq (c:Fin (Module.finrank K S) → K):
      B.mkQ (∑ i, c i•z i)=S.subtype (∑ i, c i•b i):=by
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,he]
    rfl
  refine ⟨_,z,fun i=>hz i,?_,?_⟩
  · intro a ha
    let x:S:=⟨B.mkQ a,a,ha,rfl⟩
    refine ⟨fun i=>b.repr x i,?_⟩
    apply (Submodule.Quotient.mk_eq_zero B).mp
    change B.mkQ _=0
    rw [map_sub,eq,b.sum_repr]
    exact sub_self _
  intro c hc
  have h:∑ i, c i•b i=0:=by
    apply S.injective_subtype
    rw [← eq,map_zero]
    exact (Submodule.Quotient.mk_eq_zero B).mpr hc
  exact Fintype.linearIndependent_iff.mp b.linearIndependent c h

def frame (K:Type) [Field K] (Y:SSet.{u}) (hy:∀ n, Finite (Y _⦋n⦌)) (n:ℕ):Frame Y K n:=
  let _:=hy n
  Classical.choice (has_frame K Y n)

lemma Frame.nonzero (b:Frame Y K n) (i:Fin b.rank):b.z i ∉ bounds Y K n:=by
  classical
  intro h
  have e:=b.unique (fun j=>if j=i then 1 else 0) (by simpa using h) i
  simp at e
end Raw
namespace Model
variable {J:Type w} [Category.{z} J] {K:Type} [Field K]
    {I:Type} (F:I → Layer.{u} J K)

abbrev family:Layer.{u} J K where
  obj X:=ModuleCat.of K (∀ i, (F i).obj X)
  map f:=ModuleCat.ofHom {
    toFun x i:=(F i).map f (x i)
    map_add' x y:=by funext i;exact map_add ((F i).map f).hom (x i) (y i)
    map_smul' a x:=by funext i;exact map_smul ((F i).map f).hom a (x i) }
  map_id X:=by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((F i).map_id X) (x i)
  map_comp f g:=by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((F i).map_comp f g) (x i)

def member (i:I):family F ⟶ F i where
  app X:=ModuleCat.ofHom (LinearMap.proj i)
  naturality _ _ _:=by apply ConcreteCategory.hom_ext;intro a;rfl

def collect {G:Layer.{u} J K} (p:∀ i, G ⟶ F i):G ⟶ family F where
  app X:=ModuleCat.ofHom (LinearMap.pi (fun i=>((p i).app X).hom))
  naturality X Y f:=by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((p i).naturality f) x

lemma extend_family {S:J → Prop} (h:∀ i, Extend S (F i)):
    Extend S (family F):=by
  intro A B d p he
  choose q hq using fun i=>h i d (p≫member F i)
    (fun X hX a ha=>by
      change (member F i).app _ (p.app _ a)=0
      rw [he X hX a ha,map_zero])
  refine ⟨collect F q,?_⟩
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hq i) X) x
variable (C:I → Complex.{u} J K)

abbrev productC:Complex.{u} J K where
  V n:=family fun i=>(C i).V n
  d n:=collect _ fun i=>member (fun j=>(C j).V n) i≫(C i).d n
  sq n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact (C i).sq_apply X.unop n (x i)

lemma productB (X:J) (n:ℕ) (x:(productC C).VAt X n):
    (productC C).B X n x↔∀ i, (C i).B X n (x i):=by
  cases n with
  | zero =>
    change x=0↔∀ i, x i=0
    exact ⟨fun h i=>congrFun h i,fun h=>funext h⟩
  | succ n =>
    constructor
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩
    intro h
    choose y hy using fun i=>show ∃ y, (C i).δ X n y=x i from h i
    exact ⟨y,funext hy⟩
end Model
namespace Raw
open SSet MonoidalCategory CartesianMonoidalCategory
variable {X Y T:SSet.{u}} {K:Type} [Field K] {p r n:ℕ}

def box (n:ℕ) (a:Co X K p) (b:Co Y K r):Co (X⊗Y) K n:=
  mul n (back (fst X Y) K p a) (back (snd X Y) K r b)

lemma box_natural (a:Co X K p) (b:Co Y K r) (f:T ⟶ X):
    back (f ▷ Y) K n (box n a b)=box n (back f K p a) b:=by
  rw [box,mul_back];rfl

lemma box_d (he:p+r=n) (a:Co X K p) {b:Co Y K r} (hb:cob Y K r b=0):
    cob (X⊗Y) K n (box n a b)=box (n+1) (cob X K p a) b:=by
  rw [box,mul_bd he,← back_cob,← back_cob,hb,map_zero,mul_zR,smul_zero,add_zero]
  rfl

lemma box_closed (he:p+r=n) {a:Co X K p} (ha:cob X K p a=0)
    {b:Co Y K r} (hb:cob Y K r b=0):
    cob (X⊗Y) K n (box n a b)=0:=by
  rw [box_d he a hb,ha,box,map_zero,mul_zL]

lemma box_bound (he:p+r=n) {a:Co X K p} (ha:a∈bounds X K p)
    {b:Co Y K r} (hb:cob Y K r b=0):box n a b∈bounds (X⊗Y) K n:=
  bound_mulL he (bound_back (fst X Y) ha) (back_closed (snd X Y) hb)

lemma box_bound' (he:p+r=n) {a:Co X K p} (ha:cob X K p a=0)
    {b:Co Y K r} (hb:b∈bounds Y K r):box n a b∈bounds (X⊗Y) K n:=
  bound_mulR he (back_closed (fst X Y) ha) (bound_back (snd X Y) hb)

lemma box_unit (c:K) (b:Co Y K r):
    box r (fun _=>c:Co X K 0) b=back (snd _ _) K r (c•b):=by
  rw [box,show back (fst X Y) K 0 (fun _=>c)=c•(1:Co (X⊗Y) K 0)
    from funext (fun a=>(mul_one c).symm),mul_sL,mul_oneL]
  rfl
end Raw
namespace Model
open SSet MonoidalCategory Raw
variable {S Y:SSet.{u}} {K:Type} [Field K] {p r n:ℕ}

def boxMap (b:Co Y K r) (n p:ℕ):(base K S).V p ⟶ co K (times S Y) n where
  app X:=ModuleCat.ofHom {
    toFun a:=box n a b
    map_add' a b:=by rw [box,map_add,mul_addL];rfl
    map_smul' c a:=by
      change box n (c•a) b=c•box n a b
      rw [box,show back (CartesianMonoidalCategory.fst _ Y) K p (c•a) =
        c•back (CartesianMonoidalCategory.fst _ Y) K p a from rfl,mul_sL]
      rfl }
  naturality X T f:=by
    apply ConcreteCategory.hom_ext
    intro a
    exact (box_natural a b f.unop.left).symm

def factor (b:Co Y K r) (n:ℕ):delay (base K S) r n ⟶ co K (times S Y) n:=
  onBlock (C:=base K S) fun p _=>boxMap b n p

lemma factor_val {X:Over S} (b:Co Y K r) (e:p+r=n)
    (a:Block (base K S) X r n):
    (factor b n).app (op X) a=box n (a p ⟨e⟩) b:=
  onBlock_at (C:=base K S) (fun i _=>boxMap b n i) e a
end Model
namespace Model
open SSet MonoidalCategory Raw Finset
variable {S Y:SSet.{u}} {K:Type} [Field K] {p r n:ℕ} {X:Over S}

lemma factor_empty (b:Co Y K r) (e:n < r) (a:Block (base K S) X r n):
    (factor b n).app (op X) a=0:=by
  rw [block_void (C:=base K S) (X:=X) e a,map_zero]

lemma factor_d {b:Co Y K r} (hb:cob Y K r b=0)
    (a:Block (base K S) X r n):
    cob (X.left⊗Y) K n ((factor b n).app (op X) a) =
      (factor b (n+1)).app (op X) (blockD (C:=base K S) (X:=X) a):=by
  by_cases e:n < r
  · erw [block_void (C:=base K S) (X:=X) e a,map_zero,map_zero]
    have h:blockD (C:=base K S) (X:=X) (r:=r) (n:=n) 0=0:=
      map_zero ((delayed (base K S) r).δ X n)
    rw [h,map_zero]
    rfl
  have h:n-r+r=n:=by omega
  rw [factor_val b h,factor_val b (show n-r+1+r=n+1 by omega),box_d h _ hb]
  rfl

abbrev Series (Y:SSet.{u}) (K:Type) [Field K]:=∀ n:ℕ, Frame Y K n
namespace Series
variable (W:Series Y K)

abbrev Idx:=Σ r:ℕ, Fin (W r).rank
abbrev F (S:SSet.{u}) (i:W.Idx):=delayed (base K S) i.1
abbrev total (S:SSet.{u}):=productC (W.F S)
abbrev Seq (X:Over S) (n:ℕ):=(W.total S).VAt X n

lemma total_extend (S:SSet.{u}) (n:ℕ):Extend standard ((W.total S).V n):=
  extend_family _ (fun i=>extend_delay (C:=base K S) (base_extend K S) i.1 n)

def term (X:Over S) (n r:ℕ) (i:Fin (W r).rank) (a:W.Seq X n):
    Co (X.left⊗Y) K n:=
  (factor ((W r).z i) n).app (op X) (a ⟨r,i⟩)

def ev (X:Over S) (n:ℕ) (a:W.Seq X n):Co (X.left⊗Y) K n:=
  ∑ r∈range (n+1), ∑ i, W.term X n r i a

def send (S:SSet.{u}) (n:ℕ):(W.total S).V n ⟶ co K (times S Y) n where
  app X:=ModuleCat.ofHom {
    toFun:=W.ev X.unop n
    map_add' a b:=by
      have h (r:ℕ) (i:Fin (W r).rank):W.term X.unop n r i (a+b) =
          W.term X.unop n r i a + W.term X.unop n r i b:=
        map_add ((factor (S:=S) ((W r).z i) n).app X).hom (a ⟨r,i⟩) (b ⟨r,i⟩)
      change W.ev X.unop n (a+b)=W.ev X.unop n a + W.ev X.unop n b
      simp only [ev,h,sum_add_distrib]
    map_smul' c a:=by
      change W.ev X.unop n (c•a)=c•W.ev X.unop n a
      simp only [ev,Finset.smul_sum]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro i _
      exact map_smul ((factor (S:=S) ((W r).z i) n).app X).hom c (a ⟨r,i⟩) }
  naturality X Z f:=by
    apply ConcreteCategory.hom_ext
    intro a
    change W.ev Z.unop n (((W.total S).V n).map f a)=back (f.unop.left ▷ Y) K n (W.ev X.unop n a)
    rw [ev,ev,map_sum]
    apply sum_congr rfl
    intro r _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    exact ConcreteCategory.congr_hom ((factor (S:=S) ((W r).z i) n).naturality f) (a ⟨r,i⟩)
end Series
end Model
namespace Model.Series
open SSet MonoidalCategory Raw Finset
variable {S Y:SSet.{u}} {K:Type} [Field K] {p r n:ℕ} {X:Over S}
variable (W:Series Y K)

lemma val (a:W.Seq X n) (i:Fin (W r).rank) (h:p+r=n):
    W.term X n r i a=box n (a ⟨r,i⟩ p ⟨h⟩) ((W r).z i):=
  factor_val _ h (a ⟨r,i⟩)

lemma commute (a:W.Seq X n):
    W.ev X (n+1) ((W.total S).δ X n a)=cob _ K n (W.ev X n a):=by
  rw [ev,ev,Finset.sum_range_succ,map_sum]
  have e (r:ℕ) (i:Fin (W r).rank):
      W.term X (n+1) r i ((W.total S).δ X n a)=cob _ K n (W.term X n r i a):=
    (factor_d (X:=X) ((W r).closed i) (a ⟨r,i⟩)).symm
  rw [sum_eq_zero (s:=univ) (fun (i:Fin (W (n+1)).rank) _=>by
    erw [e,term,factor_empty _ (by omega),map_zero]),add_zero]
  apply sum_congr rfl
  intro r _
  rw [map_sum]
  exact sum_congr rfl fun i _=>e _ _

def arrow (S:SSet.{u}):Arrow (W.total S) (coComplex K (times S Y)) where
  f:=W.send S
  comm n:=by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro a
    exact W.commute (X:=X.unop) a

lemma closed {a:W.Seq X n} (ha:(W.total S).δ X n a=0)
    (i:Fin (W r).rank) (h:p+r=n):
    cob X.left K p (a ⟨r,i⟩ p ⟨h⟩)=0:=by
  exact congrArg (fun z:W.Seq X (n+1)=>z ⟨r,i⟩ (p+1) ⟨by change p+1+r=n+1;omega⟩) ha

lemma cycle {a:W.Seq X n}
    (ha:∀ r (i:Fin (W r).rank) p (h:p+r=n), cob X.left K p (a ⟨r,i⟩ p ⟨h⟩)=0):
    (W.total S).δ X n a=0:=by
  funext j p h
  obtain ⟨r,i⟩:=j
  cases p with
  | zero=>rfl
  | succ p=>exact ha r i p (by have ht:p+1+r=n+1:=h.down;omega)

lemma trivial {a:W.Seq X n}
    (ha:∀ r (i:Fin (W r).rank) p (h:p+r=n), a ⟨r,i⟩ p ⟨h⟩∈bounds X.left K p):
    (W.total S).B X n a:=by
  apply (productB (W.F S) X n a).mpr
  rintro ⟨r,i⟩
  by_cases he:n < r
  · rw [block_void (C:=base K S) (X:=X) he (a ⟨r,i⟩)]
    exact Complex.zeroB _ X n
  have h:n-r+r=n:=by omega
  exact (delayB (C:=base K S) (X:=X) _ h).mpr
    ((bound_model (underlying S) X _).mpr (ha _ i _ h))
end Model.Series
namespace Model.Series
open SSet Raw Finset MonoidalCategory CartesianMonoidalCategory
variable {S Y:SSet.{u}} {K:Type} [Field K] {n:ℕ} {X:Over S}
variable (W:Series Y K)

lemma reduce {a:W.Seq X n} (ha:(W.total S).δ X n a=0)
    (h:Acyclic X.left K) (c:Fin (W n).rank → K)
    (hc:∀ i, a ⟨n,i⟩ 0 ⟨Nat.zero_add n⟩=(fun _=>c i:Co X.left K 0)):
    W.ev X n a - back (snd _ _) K n (∑ i, c i•(W n).z i)∈bounds (X.left⊗Y) K n:=by
  rw [ev,sum_range_succ,map_sum,show (∑ i, W.term X n n i a) =
      ∑ i, back (snd X.left Y) K n (c i•(W n).z i) from by
        apply sum_congr rfl
        intro i _
        rw [W.val a i (Nat.zero_add n),hc,box_unit],add_sub_cancel_right]
  apply Submodule.sum_mem
  intro r hr
  apply Submodule.sum_mem
  intro i _
  have e:n-r+r=n:=by rw [mem_range] at hr; omega
  rw [W.val a i e]
  exact box_bound e (h.pos (by rw [mem_range] at hr; omega) _ (W.closed ha i e)) ((W r).closed i)

lemma base_reflect (a:W.Seq X n) (ha:(W.total S).δ X n a=0)
    (h:Acyclic X.left K) (v:Y ⟶ X.left⊗Y) (hv:v≫snd _ _=𝟙 _)
    (he:W.ev X n a∈bounds (X.left⊗Y) K n):(W.total S).B X n a:=by
  choose c hc using fun i=>h.1 _ (W.closed ha i (Nat.zero_add n))
  have t:=bound_back v (Submodule.sub_mem _ he (W.reduce ha h c hc))
  rw [sub_sub_cancel,← back_comp,hv,back_id] at t
  have hu:=(W n).unique c t
  apply W.trivial
  intro r i p e
  cases p with
  | zero =>
    rw [Nat.zero_add] at e
    subst r
    rw [hc,hu,bound0]
    rfl
  | succ p=>exact h.2 p _ (W.closed ha i e)

def top (X:Over S) (c:Fin (W n).rank → K):W.Seq X n:=
  fun j _ _ _=>if e:j.1=n then c (e ▸ j.2) else 0

lemma top_zero (c:Fin (W n).rank → K):
    (W.total S).δ X n (W.top X c)=0:=by
  apply W.cycle
  intro r i p e
  cases p with
  | zero =>
    rw [Nat.zero_add] at e
    subst r
    exact const_closed _
  | succ p =>
    have h:W.top X c ⟨r,i⟩ (p+1) ⟨e⟩=0:=by
      funext a
      exact dif_neg (by simp;omega)
    rw [h,map_zero]
end Model.Series
namespace Model.Series
open SSet Raw Finset MonoidalCategory CartesianMonoidalCategory
variable {S Y:SSet.{u}} {K:Type} [Field K] {n:ℕ} {X:Over S}
variable (W:Series Y K)

lemma base_cover (h:Acyclic X.left K) (v:Y ⟶ X.left⊗Y)
    (hv:v≫snd _ _=𝟙 _) (hi:IsoCoh K v)
    (y:Co (X.left⊗Y) K n) (hy:cob (X.left⊗Y) K n y=0):
    ∃ a:W.Seq X n, (W.total S).δ X n a=0 ∧
      W.ev X n a - y∈bounds (X.left⊗Y) K n:=by
  obtain ⟨c,hc⟩:=(W n).ends _ (back_closed v hy)
  have h₀:=W.top_zero (X:=X) c
  refine ⟨W.top X c,h₀,?_⟩
  have eh:∀ i, W.top X c ⟨n,i⟩ 0 ⟨Nat.zero_add n⟩=(fun _=>c i:Co X.left K 0):=
    fun i=>funext (fun _=>dif_pos rfl)
  have he:=W.reduce h₀ h c eh
  have e:=bound_back v he
  rw [map_sub,← back_comp,hv,back_id] at e
  apply hi.1
  · rw [map_sub,← W.commute,h₀,hy,sub_zero]
    exact map_zero ((W.send S n.succ).app (op X)).hom
  rw [map_sub]
  simpa only [sub_add_sub_cancel] using Submodule.add_mem _ e hc

lemma quasi (X:Over S):(W.arrow S).Quasi X:=by
  apply Arrow.globalise _ standard (W.total_extend S) (times_extend K S Y)
  rintro _ ⟨n,f,rfl⟩
  have h:=acyclic_cones (standard_cones.{u} n) K
  have e:atVertex.{u} n Y≫snd _ _=𝟙 _:=by
    apply NatTrans.ext;funext X;apply ConcreteCategory.hom_ext;intro x;rfl
  apply Arrow.of_both
  · intro m a ha he
    exact W.base_reflect (X:=Over.mk f) a ha h _ e
      ((bound_model (times S Y) _ _).mp he)
  intro m y hy
  obtain ⟨a,ha,he⟩:=W.base_cover (X:=Over.mk f) h _ e (atVertex_iso K n Y) y hy
  exact ⟨a,ha,(bound_model (times S Y) _ _).mpr he⟩
end Model.Series
namespace Model.Series
open SSet Raw Finset MonoidalCategory CartesianMonoidalCategory
variable {S Y:SSet.{u}} {K:Type} [Field K] {n r p:ℕ} {X:Over S}
variable (W:Series Y K)
open scoped Classical in
def single (i:Fin (W r).rank) (e:p+r=n) (x:Co X.left K p):W.Seq X n:=
  fun j=>if h:j=(⟨r,i⟩:W.Idx) then
    h.symm ▸ (pack (C:=base K S) (X:=X) e x:(W.F S ⟨r,i⟩).VAt X n)
  else 0

lemma single_eq (i:Fin (W r).rank) (e:p+r=n) (x:Co X.left K p):
    W.single (X:=X) i e x ⟨r,i⟩=pack (C:=base K S) (X:=X) e x:=dif_pos rfl

lemma single_ne (i:Fin (W r).rank) (e:p+r=n) (x:Co X.left K p)
    {j:W.Idx} (h:j≠⟨r,i⟩):W.single (X:=X) i e x j=0:=dif_neg h

lemma single_ev (i:Fin (W r).rank) (e:p+r=n) (x:Co X.left K p):
    W.ev X n (W.single (X:=X) i e x)=box n x ((W r).z i):=by
  rw [ev,sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [W.val _ i e,W.single_eq,pack_at]
    intro j _ h
    rw [term,W.single_ne i e x (show (⟨r,j⟩:W.Idx)≠⟨r,i⟩ by simpa using h),map_zero]
    rfl
  intro s _ h
  refine sum_eq_zero fun j _=>?_
  have he:(⟨s,j⟩:W.Idx)≠⟨r,i⟩:=fun e=>h (congrArg Sigma.fst e)
  rw [term,W.single_ne i e x he,map_zero]
  rfl

lemma single_closed (i:Fin (W r).rank) (e:p+r=n) {x:Co X.left K p}
    (hx:cob X.left K p x=0):(W.total S).δ X n (W.single (X:=X) i e x)=0:=by
  apply W.cycle
  intro s j q h
  by_cases he:(⟨s,j⟩:W.Idx)=⟨r,i⟩
  · cases he
    obtain rfl:p=q:=by omega
    rw [W.single_eq,pack_at]
    exact hx
  rw [W.single_ne i e x he]
  exact map_zero _
end Model.Series
namespace Model.Series
open SSet Raw Finset MonoidalCategory CartesianMonoidalCategory
variable {S Y:SSet.{u}} {K:Type} [Field K] {n r p:ℕ}
variable (W:Series Y K)

lemma independent (e:p+r=n) (i:Fin (W r).rank)
    {x:Co S K p} (hx:cob S K p x=0)
    (h:box n x ((W r).z i)∈bounds (S⊗Y) K n):x∈bounds S K p:=by
  let X:Over S:=Over.mk (𝟙 S)
  let a:=W.single (X:=X) i e x
  have h':W.ev X n a∈bounds (X.left⊗Y) K n:=by
    rw [show W.ev X n a=_ from W.single_ev (X:=X) i e x]
    exact h
  have hb:=Arrow.reflect _ X (W.quasi X) n a (W.single_closed (X:=X) i e hx)
    ((bound_model (times S Y) X _).mpr h')
  have he:=(productB (W.F S) X n a).mp hb ⟨r,i⟩
  have hf:=(delayB (C:=base K S) (X:=X) (a ⟨r,i⟩) e).mp he
  unfold a at hf
  rw [W.single_eq,pack_at] at hf
  exact (bound_model (underlying S) X x).mp hf

lemma span {P:Submodule K (Co (S⊗Y) K n)} (hb:bounds (S⊗Y) K n ≤ P)
    (hp:∀ p r, p+r=n → ∀ (x:Co S K p), cob S K p x=0 →
      ∀ (i:Fin (W r).rank), box n x ((W r).z i)∈P)
    (z:Co (S⊗Y) K n) (hz:cob (S⊗Y) K n z=0):z∈P:=by
  let X:Over S:=Over.mk (𝟙 S)
  obtain ⟨a,ha,he⟩:=Arrow.cover _ X (W.quasi X) n z hz
  have e:(show Co (S⊗Y) K n from W.ev X n a) - z∈P:=
    hb ((bound_model (times S Y) X _).mp he)
  have h:W.ev X n a∈P:=by
    apply Submodule.sum_mem
    intro r hr
    apply Submodule.sum_mem
    intro i _
    have e:n-r+r=n:=by rw [mem_range] at hr;omega
    rw [W.val a i e]
    exact hp _ _ e _ (W.closed ha i e) i
  exact (Submodule.sub_mem_iff_right _ h).mp e
end Model.Series
namespace Smash
open Raw SSet MonoidalCategory
variable {K:Type} [Field K] {X Y:SSet.{u}} {p q n:ℕ}

abbrev Cuts (X:SSet.{u}):=List (X ⟶ X)

def Rel (s:Cuts X) (x:Co X K n):Prop:=∀ f∈s, back f K n x=0

def proj (K:Type) [Field K] (n:ℕ):Cuts X → Module.End K (Co X K n)
  | []=>LinearMap.id
  | f :: l=>(LinearMap.id - (show Module.End K (Co X K n) from {
      toFun:=back f K n
      map_add':=map_add _
      map_smul':=fun _ _=>rfl }))∘ₗproj K n l

lemma nil (x:Co X K n):proj K n [] x=x:=rfl

lemma cons (f:X ⟶ X) (s:Cuts X) (x:Co X K n):
    proj K n (f::s) x=proj K n s x - back f K n (proj K n s x):=rfl

lemma rel_proj {s:Cuts X} {x:Co X K n} (h:Rel s x):proj K n s x=x:=by
  induction s with
  | nil=>rfl
  | cons f s ih =>
    rw [cons,ih (fun g hg=>h g (List.mem_cons_of_mem f hg)),h f (by simp),sub_zero]

lemma proj_cob (s:Cuts X) (x:Co X K n):
    cob X K n (proj K n s x)=proj K (n+1) s (cob X K n x):=by
  induction s with
  | nil=>rfl
  | cons f s ih=>rw [cons,cons,map_sub,← back_cob,ih]

lemma proj_bound (s:Cuts X) {x:Co X K n} (h:x∈bounds X K n):
    proj K n s x∈bounds X K n:=by
  induction s with
  | nil=>exact h
  | cons f s ih=>rw [cons];exact Submodule.sub_mem _ ih (bound_back _ ih)

lemma proj_norm (s:Cuts X) {x:Co X K n} (h:x∈NCo X K n):
    proj K n s x∈NCo X K n:=by
  induction s with
  | nil=>exact h
  | cons f s ih=>rw [cons];exact Submodule.sub_mem _ ih (norm_back _ ih)

def Good (s:Cuts X):Prop:=
  (∀ f∈s, f≫f=f)∧∀ f∈s, ∀ g∈s, f≫g=g≫f

lemma proj_rel {s:Cuts X} (h:Good s) (x:Co X K n):Rel s (proj K n s x):=by
  induction s with
  | nil=>intro f hf;contradiction
  | cons f s ih =>
    have hh:Good s:=⟨fun g hg=>h.1 g (by simp [hg]),
      fun a ha b hb=>h.2 _ (by simp [ha]) _ (by simp [hb])⟩
    intro g hg
    rw [cons,map_sub,← back_comp]
    rcases List.mem_cons.mp hg with rfl|he
    · rw [h.1 _ (by simp),sub_self]
    rw [h.2 g hg f (by simp),back_comp,ih hh g he,map_zero,sub_zero]

lemma proj_list (s t:Cuts X) (x:Co X K n):
    proj K n (s++t) x=proj K n s (proj K n t x):=by
  induction s with
  | nil=>rfl
  | cons f s ih=>rw [List.cons_append,cons,cons,ih]

def join (s:Cuts X) (t:Cuts Y):Cuts (X⊗Y):=
  s.map (fun f=>f ▷ Y) ++ t.map (fun g=>X ◁ g)

lemma proj_box (s:Cuts X) (t:Cuts Y) (a:Co X K p) (b:Co Y K q):
    proj K n (join s t) (box n a b)=box n (proj K p s a) (proj K q t b):=by
  have e:proj K n (t.map (fun g=>X ◁ g)) (box n a b)=box n a (proj K q t b):=by
    induction t with
    | nil=>rfl
    | cons f t ih =>
      rw [List.map_cons,cons,ih,cons,box,box,mul_back,map_sub,mul_subR];rfl
  rw [join,proj_list,e]
  induction s with
  | nil=>rfl
  | cons f s ih =>
    rw [List.map_cons,cons,ih,cons,box_natural,box,box,box,map_sub,mul_subL]
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory
variable {K:Type} [Field K] {X Y:SSet.{u}} {p q n d e:ℕ}
    {a:Co X K d} {b:Co Y K e} {s:Cuts X} {t:Cuts Y}

structure Bottom (s:Cuts X) (a:Co X K d):Prop where
  closed:cob X K d a=0
  low:∀ p, p < d → ∀ x:Co X K p, cob X K p x=0 → proj K p s x∈bounds X K p
  at_top:∀ x:Co X K d, cob X K d x=0 →
    ∃ c:K, proj K d s x - c•a∈bounds X K d

lemma Bottom.lower (A:Bottom s a) (B:Bottom t b)
    (fin:∀ n, Finite (Y _⦋n⦌)) (hn:n < d+e)
    (z:Co (X⊗Y) K n) (hz:cob (X⊗Y) K n z=0):
    proj K n (join s t) z∈bounds (X⊗Y) K n:=by
  refine (Model.Series.span (frame K Y fin)
    (P:=(bounds (X⊗Y) K n).comap (proj K n (join s t))) (fun _=>proj_bound _) ?_ z hz)
  intro p q h x hx i
  have hy:=(frame K Y fin q).closed i
  rw [Submodule.mem_comap,proj_box]
  by_cases he:p < d
  · exact box_bound h (A.low p he x hx) (by rw [proj_cob,hy,map_zero])
  exact box_bound' h (by rw [proj_cob,hx,map_zero]) (B.low q (by omega) _ hy)

def linear (z:Co X K n):Submodule K (Co X K n) where
  carrier:={x | ∃ c:K, x - c•z∈bounds X K n}
  zero_mem':=⟨0,by rw [zero_smul,sub_zero];exact Submodule.zero_mem _⟩
  add_mem':=by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [add_smul,add_sub_add_comm];exact Submodule.add_mem _ ha hb⟩
  smul_mem':=by
    rintro a x ⟨b,hb⟩
    exact ⟨a*b,by rw [← smul_smul,← smul_sub];exact Submodule.smul_mem _ a hb⟩

lemma linear_bound (z:Co X K n):bounds X K n ≤ linear z:=by
  intro x hx
  exact ⟨0,by rw [zero_smul,sub_zero];exact hx⟩

lemma linear_box {x:Co X K d} {y:Co Y K e} (hx:x∈linear a)
    (hy:y∈linear b) (ca:cob X K d a=0) (cy:cob Y K e y=0):
    box (d+e) x y∈linear (box (d+e) a b):=by
  obtain ⟨r,hr⟩:=hx
  obtain ⟨l,hl⟩:=hy
  have h:=Submodule.add_mem _ (box_bound rfl hr cy)
    (Submodule.smul_mem _ r (box_bound' rfl ca hl))
  refine ⟨r*l,?_⟩
  have e₁:back (fst X Y) K d (r•a)=r•back (fst X Y) K d a:=rfl
  have e₂:back (snd X Y) K e (l•b)=l•back (snd X Y) K e b:=rfl
  rw [box,box,map_sub,map_sub,e₁,e₂,mul_subL,mul_subR,mul_sL,mul_sR,smul_sub,smul_smul,
    sub_add_sub_cancel] at h
  exact h

lemma Bottom.prod (A:Bottom s a) (B:Bottom t b)
    (fin:∀ n, Finite (Y _⦋n⦌)):Bottom (join s t) (box (d+e) a b) where
  closed:=box_closed rfl A.closed B.closed
  low _:=A.lower B fin
  at_top z hz:=by
    let P:=(linear (box (d+e) a b)).comap (proj K _ (join s t))
    suffices z∈P from this
    refine Model.Series.span (frame K Y fin) (P:=P)
      (fun _ h=>linear_bound _ (proj_bound (join s t) h)) ?_ z hz
    intro p q h x hx i
    have hy:=(frame K Y fin q).closed i
    rw [Submodule.mem_comap,proj_box]
    by_cases hp:p < d
    · exact linear_bound _ (box_bound h (A.low _ hp _ hx) (by rw [proj_cob,hy,map_zero]))
    by_cases hq:q < e
    · exact linear_bound _ (box_bound' h (by rw [proj_cob,hx,map_zero]) (B.low _ hq _ hy))
    obtain rfl:p=d:=by omega
    obtain rfl:q=e:=by omega
    exact linear_box (A.at_top _ hx) (B.at_top _ hy) A.closed (by rw [proj_cob,hy,map_zero])
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory
variable {K:Type} [Field K] {X Y:SSet.{u}} {d e:ℕ} {a:Co X K d} {b:Co Y K e}

lemma box_nonzero (ha:cob X K d a=0) (he:a ∉ bounds X K d) (hb:Generator b)
    (fin:∀ n, Finite (Y _⦋n⦌)):box (d+e) a b ∉ bounds (X⊗Y) K (d+e):=by
  intro h
  let W:=frame K Y fin
  obtain ⟨c,hc⟩:=(W e).ends b hb.closed
  have h':Nonempty (Fin (W e).rank):=by
    by_contra! hh
    rw [Finset.sum_of_isEmpty,zero_sub] at hc
    have z:=hb.nonzero 1 (by rw [one_smul];exact (Submodule.neg_mem_iff _).mp hc)
    exact one_ne_zero z
  obtain ⟨i⟩:=h'
  obtain ⟨r,hr⟩:=hb.span _ ((W e).closed i)
  have z:=box_bound' rfl ha hr
  have g:box (d+e) a (r•b - (W e).z i) =
      r•box (d+e) a b - box (d+e) a ((W e).z i):=by
    rw [box,box,box,map_sub,mul_subR,show back (snd X Y) K e (r•b) =
      r•back (snd X Y) K e b from rfl,mul_sR]
  rw [g] at z
  exact he (Model.Series.independent W rfl i ha
    ((Submodule.sub_mem_iff_right _ (Submodule.smul_mem _ r h)).mp z))
end Smash
namespace Smash
open Raw SSet MonoidalCategory
variable {X Y:SSet.{u}} {K:Type} [Field K] {n d:ℕ}

def transport (e:X ≅ Y) (s:Cuts Y):Cuts X:=
  s.map (fun f=>e.hom≫f≫e.inv)

lemma proj_transport (e:X ≅ Y) (s:Cuts Y) (z:Co Y K n):
    proj K n (transport e s) (back e.hom K n z)=back e.hom K n (proj K n s z):=by
  induction s with
  | nil=>rfl
  | cons f s ih =>
    change proj K n ((e.hom≫f≫e.inv) :: transport e s) _=_
    rw [cons,ih,cons,map_sub,← back_comp,← back_comp,Category.assoc,Category.assoc,
      e.inv_hom_id,Category.comp_id]

lemma proj_transport' (e:X ≅ Y) (s:Cuts Y) (z:Co X K n):
    proj K n (transport e s) z=back e.hom K n (proj K n s (back e.inv K n z)):=by
  rw [← proj_transport,← back_comp,e.hom_inv_id,back_id]

lemma Bottom.iso {s:Cuts Y} {z:Co Y K d} (A:Bottom s z) (e:X ≅ Y):
    Bottom (transport e s) (back e.hom K d z) where
  closed:=back_closed _ A.closed
  low p hp x hx:=by
    rw [proj_transport']
    exact bound_back _ (A.low p hp _ (back_closed _ hx))
  at_top x hx:=by
    obtain ⟨c,h⟩:=A.at_top _ (back_closed e.inv hx)
    refine ⟨c,?_⟩
    rw [proj_transport']
    have h':=bound_back e.hom h
    rw [map_sub] at h'
    exact h'

lemma Bottom.hold {s:Cuts X} {z x:Co X K d} (A:Bottom s z)
    (h:Rel s x) (hc:cob X K d x=0):
    ∃ c:K, x - c•z∈bounds X K d:=by
  simpa only [rel_proj h] using A.at_top x hc

lemma Bottom.less {s:Cuts X} {z:Co X K d} {x:Co X K n} (A:Bottom s z)
    (hn:n < d) (h:Rel s x) (hc:cob X K n x=0):x∈bounds X K n:=by
  simpa only [rel_proj h] using A.low n hn x hc
end Smash
namespace Smash
open Raw SSet MonoidalCategory
variable {X Y:SSet.{u}} {k:ℕ}

def PowS (X:SSet.{u}) (k:ℕ):SSet.{u} where
  obj m:=Fin k → X.obj m
  map f:=↾(fun x i=>X.map f (x i))
  map_id m:=by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (X.map_id m) (x i)
  map_comp f g:=by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (X.map_comp f g) (x i)

def diagonal (X:SSet.{u}) (k:ℕ):X ⟶ PowS X k where
  app _:=↾(fun x _=>x)
  naturality _ _ _:=by apply ConcreteCategory.hom_ext;intro x;rfl

def powMap (k:ℕ) (f:X ⟶ Y):PowS X k ⟶ PowS Y k where
  app m:=↾(fun x i=>f.app m (x i))
  naturality m n g:=by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (f.naturality g) (x i)

def split (X:SSet.{u}) (k:ℕ):PowS X (k+1) ≅ PowS X k⊗X where
  hom:={
    app _:=↾(fun x=>((fun i=>x i.succ),x 0))
    naturality _ _ _:=by apply ConcreteCategory.hom_ext;intro x;rfl }
  inv:={
    app _:=↾(fun x=>Fin.cons x.2 x.1)
    naturality _ _ _:=by
      apply ConcreteCategory.hom_ext
      intro x
      funext i
      cases i using Fin.cases <;> rfl }
  hom_inv_id:=by
    apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
    funext i;cases i using Fin.cases <;> rfl
  inv_hom_id:=by apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x;rfl

def erase (o:X _⦋0⦌) (i:Fin k):PowS X k ⟶ PowS X k where
  app m:=↾(fun x j=>if i=j then (SSet.const (X:=X) o).app m (x j) else x j)
  naturality m n f:=by
    apply ConcreteCategory.hom_ext
    intro x
    funext j
    change (if i=j then (SSet.const (X:=X) o).app n (X.map f (x j)) else X.map f (x j)) =
      X.map f (if i=j then (SSet.const (X:=X) o).app m (x j) else x j)
    split
    · exact ConcreteCategory.congr_hom ((SSet.const (X:=X) o).naturality f) (x j)
    rfl

def vanish (o:X _⦋0⦌):∀ k, Cuts (PowS X k)
  | 0=>[]
  | k+1=>transport (split X k) (join (vanish o k) [SSet.const o])
end Smash
namespace Smash
open Raw SSet MonoidalCategory
variable {X Y:SSet.{u}} {k:ℕ} (o:X _⦋0⦌)

lemma erase_val (i j:Fin k) {m:SimplexCategoryᵒᵖ} (x:(PowS X k).obj m):
    ((erase o i).app m x) j=if i=j then (SSet.const (X:=X) o).app m (x j) else x j:=rfl

lemma erase_zero (k:ℕ):(split X k).hom≫(PowS X k ◁ SSet.const o) ≫
    (split X k).inv=erase o (0:Fin (k+1)):=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
  funext j
  rw [erase_val]
  cases j using Fin.cases with
  | zero=>rw [if_pos rfl];rfl
  | succ j=>rw [if_neg (Fin.succ_ne_zero j).symm];rfl

lemma erase_succ (i:Fin k):(split X k).hom≫(erase o i ▷ X) ≫
    (split X k).inv=erase o i.succ:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
  funext j
  rw [erase_val]
  cases j using Fin.cases with
  | zero=>rw [if_neg (Fin.succ_ne_zero _)];rfl
  | succ j =>
    simp only [Fin.succ_inj]
    rfl

lemma mem_vanish (f:PowS X k ⟶ PowS X k):
    f∈vanish o k↔∃ i:Fin k, f=erase o i:=by
  induction k with
  | zero=>simp [vanish]
  | succ k ih =>
    rw [vanish,transport,join,List.map_append,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨t,ht,rfl⟩|h)
      · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
        obtain ⟨i,rfl⟩:=(ih _).mp ha
        exact ⟨_,erase_succ o i⟩
      rw [List.map_singleton,List.map_singleton,List.mem_singleton] at h
      exact ⟨_,h.trans (erase_zero o k)⟩
    rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      right
      rw [List.map_singleton,List.map_singleton,List.mem_singleton,erase_zero]
    | succ i =>
      exact Or.inl ⟨_,List.mem_map.mpr ⟨erase o i,(ih _).mpr ⟨i,rfl⟩,rfl⟩,erase_succ o i⟩

lemma good_vanish (k:ℕ):Good (vanish o k):=by
  constructor
  · intro f hf
    obtain ⟨i,rfl⟩:=(mem_vanish o f).mp hf
    apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
    funext j
    change ((erase o i).app m ((erase o i).app m x)) j=((erase o i).app m x) j
    rw [erase_val,erase_val];split <;> rfl
  intro f hf g hg
  obtain ⟨i,rfl⟩:=(mem_vanish o f).mp hf
  obtain ⟨j,rfl⟩:=(mem_vanish o g).mp hg
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
  funext l
  change ((erase o j).app m ((erase o i).app m x)) l =
    ((erase o i).app m ((erase o j).app m x)) l
  simp only [erase_val]
  split_ifs <;> rfl
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory
variable {X Y:SSet.{u}} {K:Type} [Field K] {d:ℕ} {o:X _⦋0⦌} {a:Co X K d}

def outer (a:Co X K d):∀ k, Co (PowS X k) K (d*k)
  | 0=>1
  | k+1=>back (split X k).hom K _ (box (d*k+d) (outer a k) a)

structure Seed (o:X _⦋0⦌) (a:Co X K d):Prop where
  bot:Bottom [SSet.const o] a
  fin:∀ n, Finite (X _⦋n⦌)
  gen:Generator a
  rel:Rel [SSet.const o] a
  norm:a∈NCo X K d

lemma Seed.pow (A:Seed o a) (k:ℕ):Bottom (vanish o k) (outer a k):=by
  induction k with
  | zero =>
    refine ⟨const_closed 1,fun _ h=>False.elim (Nat.not_lt_zero _ h),?_⟩
    intro x _
    refine ⟨x Fin.elim0,(bound0 _).mpr (sub_eq_zero.mpr ?_)⟩
    funext y
    change x y=x Fin.elim0 * 1
    rw [mul_one]
    exact congrArg x (funext fun i=>Fin.elim0 i)
  | succ k ih=>exact (ih.prod A.bot A.fin).iso (split X k)

lemma Seed.nontrivial (A:Seed o a) (k:ℕ):
    outer a k ∉ bounds (PowS X k) K (d*k):=by
  induction k with
  | zero =>
    intro h
    exact one_ne_zero (congrFun ((bound0 _).mp h) Fin.elim0:(1:K)=0)
  | succ k ih =>
    intro h
    have g:=bound_back (split X k).inv h
    rw [outer,← back_comp,Iso.inv_hom_id,back_id] at g
    exact box_nonzero (A.pow k).closed ih A.gen A.fin g

lemma Seed.relative (A:Seed o a) (k:ℕ):Rel (vanish o k) (outer a k):=by
  suffices h:proj K _ (vanish o k) (outer a k)=outer a k by
    rw [← h];exact proj_rel (good_vanish o k) _
  induction k with
  | zero=>rfl
  | succ k ih=>erw [vanish,outer,proj_transport,proj_box,ih,rel_proj A.rel];rfl

lemma outer_norm (ha:a∈NCo X K d) (k:ℕ):
    outer a k∈NCo (PowS X k) K (d*k):=by
  induction k with
  | zero=>exact Submodule.mem_top
  | succ k ih =>
    exact norm_back (split X k).hom (norm_prod _ _
      (norm_back (fst _ _) ih) (norm_back (snd _ _) ha))

def pwr (a:Co X K d):∀ k, Co X K (d*k)
  | 0=>1
  | k+1=>mul (d*k+d) (pwr a k) a

lemma outer_diag (a:Co X K d) (k:ℕ):
    back (diagonal X k) K _ (outer a k)=pwr a k:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
    erw [outer,pwr,box,mul_back,mul_back,← ih]
    rfl

lemma outer_map (f:X ⟶ Y) (a:Co Y K d) (k:ℕ):
    back (powMap k f) K _ (outer a k)=outer (back f K d a) k:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
    erw [outer,outer,box,box,mul_back,mul_back,mul_back,← ih]
    rfl

lemma outer_scale (c:K) (a:Co X K d) (k:ℕ):
    outer (c•a) k=c^k•outer a k:=by
  induction k with
  | zero=>rw [pow_zero,one_smul];rfl
  | succ k ih =>
    rw [outer,outer,ih,box,box,back_scale,back_scale,mul_sL,mul_sR,back_scale,back_scale,
      smul_smul,pow_succ]
end Smash
namespace Smash
open Raw SSet MonoidalCategory Patch Finset

structure Rot (X:SSet.{u}) where
  e:ℕ → (X ⟶ X)
  id:e 0=𝟙 X
  mul:∀ i j, e i≫e j=e (i+j)
  period:e 17=𝟙 X
variable {X Y:SSet.{u}} {n:ℕ}
open Fin.CommRing
def spin (X:SSet.{u}):Rot (PowS X 17) where
  e i:={
    app _:=↾(fun x (j:Fin 17)=>x (j+(i:Fin 17)))
    naturality _ _ _:=by apply ConcreteCategory.hom_ext; intro x; rfl }
  id:=by
    apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
    funext j
    change x (j+((0:ℕ):Fin 17))=x j
    rw [Nat.cast_zero, add_zero]
  mul i l:=by
    apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
    funext j
    change x (j+(l:Fin 17)+(i:Fin 17))=x (j+↑(i+l))
    rw [Nat.cast_add,add_assoc,add_comm (l:Fin 17)]
  period:=by
    apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
    funext j
    change x (j+((17:ℕ):Fin 17))=x j
    rw [show ((17:ℕ):Fin 17)=0 by decide,add_zero]

lemma spin_erase (o:X _⦋0⦌) (i:ℕ) (j:Fin 17):
    erase o j≫(spin X).e i=(spin X).e i≫erase o (j-(i:Fin 17)):=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
  funext l
  change ((erase o j).app m x) (l+(i:Fin 17)) =
    ((erase o (j-(i:Fin 17))).app m ((spin X).e i |>.app m <| x)) l
  simp only [erase_val,sub_eq_iff_eq_add]
  rfl
namespace Rot
variable (r:Rot X)
def t (i:ℕ):Module.End ℤ (Co X F n):=back (r.e i) F n

lemma t_zero (a:Co X F n):r.t 0 a=a:=by rw [t,r.id,back_id]
lemma t_period (a:Co X F n):r.t 17 a=a:=by rw [t,r.period,back_id]

lemma t_add (i j:ℕ) (a:Co X F n):r.t i (r.t j a)=r.t (i+j) a:=by
  rw [t,t,t,← back_comp,r.mul]

def D:Module.End ℤ (Co X F n):=r.t 1 - LinearMap.id
def N:Module.End ℤ (Co X F n):=∑ i∈range 17, r.t i
def op (j:ℕ):Module.End ℤ (Co X F n):=if j % 2=0 then r.D else r.N

lemma dv (a:Co X F n):r.D a=r.t 1 a - a:=rfl
lemma nv (a:Co X F n):r.N a=∑ i∈range 17, r.t i a:=by rw [N,LinearMap.sum_apply]

lemma n_d (a:Co X F n):r.N (r.D a)=0:=by
  rw [nv,dv]
  simp only [map_sub,t_add]
  rw [sum_range_sub (fun i=>r.t i a),t_period,t_zero,sub_self]

lemma d_n (a:Co X F n):r.D (r.N a)=0:=by
  rw [dv,nv,map_sum,← sum_sub_distrib]
  simp only [t_add,add_comm 1]
  rw [sum_range_sub (fun i=>r.t i a),t_period,t_zero,sub_self]

lemma op_op (j:ℕ) (a:Co X F n):r.op j (r.op (j+1) a)=0:=by
  unfold op
  by_cases hj:j % 2=0
  · rw [if_pos hj,if_neg (show ¬(j+1)%2=0 by omega),d_n]
  rw [if_neg hj,if_pos (show (j+1)%2=0 by omega),n_d]

lemma cob_op (j:ℕ) (a:Co X F n):
    cob X F n (r.op j a)=r.op j (cob X F n a):=by
  unfold op
  split
  · rw [dv,dv,map_sub,t,t,back_cob]
  rw [nv,nv,map_sum]
  simp only [t,back_cob]
end Rot
end Smash
namespace Smash
open Raw SSet MonoidalCategory Patch Finset
variable {X Y:SSet.{u}} {n:ℕ} {a b:Co X F n} {s:Cuts X}

lemma Rel.sub (ha:Rel s a) (hb:Rel s b):Rel s (a-b):=by
  intro f hf
  rw [map_sub,ha f hf,hb f hf,sub_zero]

lemma Rel.cob (ha:Rel s a):Rel s (Raw.cob X F n a):=by
  intro f hf
  rw [back_cob,ha f hf,map_zero]

lemma Rel.smul (c:F) (ha:Rel s a):Rel s (c•a):=by
  intro f hf
  rw [back_scale,ha f hf,smul_zero]

lemma Rel.spin_t {o:X _⦋0⦌} {z:Co (PowS X 17) F n} (hz:Rel (vanish o 17) z)
    (i:ℕ):Rel (vanish o 17) ((spin X).t i z):=by
  intro f hf
  obtain ⟨j,rfl⟩:=(mem_vanish o f).mp hf
  rw [Rot.t,← back_comp,spin_erase,back_comp,hz _ ((mem_vanish o _).mpr ⟨_,rfl⟩),map_zero]

def Stable (s:Cuts X) (r:Rot X):Prop:=
  ∀ {n} {x:Co X F n}, Rel s x → ∀ i, Rel s (r.t i x)

lemma spin_stable (o:X _⦋0⦌):Stable (vanish o 17) (spin X):=
  fun {_} {_} h i=>h.spin_t i
variable {r:Rot X}

lemma Stable.op (h:Stable s r) (ha:Rel s a) (j:ℕ):Rel s (r.op j a):=by
  rw [Rot.op]
  split
  · exact (h ha 1).sub ha
  intro f hf
  rw [Rot.nv,map_sum]
  exact sum_eq_zero fun i _=>h ha i f hf

lemma norm_op (r:Rot X) (j:ℕ) (ha:a∈NCo X F n):r.op j a∈NCo X F n:=by
  rw [Rot.op]
  split
  · exact Submodule.sub_mem _ (norm_back _ ha) ha
  rw [Rot.nv]
  exact Submodule.sum_mem _ fun i _=>norm_back _ ha

lemma op_scale (r:Rot X) (j:ℕ) (c:F) (a:Co X F n):
    r.op j (c•a)=c•r.op j a:=by
  rw [Rot.op]
  split
  · rw [Rot.dv,Rot.dv,Rot.t,back_scale,smul_sub]
  simp only [Rot.nv,Rot.t,back_scale,smul_sum]

lemma fixed_op (f:Y ⟶ X) (h:∀ i, f≫r.e i=f) (j:ℕ) (a:Co X F n):
    back f F n (r.op j a)=0:=by
  rw [Rot.op]
  split
  · rw [Rot.dv,Rot.t,map_sub,← back_comp,h,sub_self]
  simp only [Rot.nv,map_sum,Rot.t,← back_comp,h,sum_const,card_range]
  rw [← Nat.cast_smul_eq_nsmul F,show ((17:ℕ):F)=0 by decide,zero_smul]

lemma op_map {r':Rot Y} (f:Y ⟶ X) (h:∀ i, f≫r.e i=r'.e i≫f)
    (j:ℕ) (a:Co X F n):back f F n (r.op j a)=r'.op j (back f F n a):=by
  unfold Rot.op
  split
  · rw [Rot.dv,Rot.dv,Rot.t,Rot.t,map_sub,← back_comp,← back_comp,h]
  simp only [Rot.nv,map_sum,Rot.t,← back_comp,h]
end Smash
namespace Smash
open Raw SSet MonoidalCategory Patch Finset
variable {X:SSet.{u}} {n:ℕ} {a:Co X F n} {s:Cuts X} {r:Rot X}

lemma fermat:∀ c:F, c^17=c:=by decide

lemma scalar_vanish (ha:a ∉ bounds X F n) {c:F} (hc:c•a∈bounds X F n):
    c=0:=by
  by_contra h
  have m:=Submodule.smul_mem _ c⁻¹ hc
  rw [inv_smul_smul₀ h] at m
  exact ha m

lemma Rot.trivial (b:Bottom s a) (hr:Rel s a) (st:Stable s r)
    (ha:a ∉ bounds X F n) (i:ℕ):r.t i a - a∈bounds X F n:=by
  obtain ⟨c,hc⟩:=b.hold (st hr 1) (back_closed _ b.closed)
  have h (j:ℕ):r.t j a - c^j•a∈bounds X F n:=by
    induction j with
    | zero=>rw [pow_zero,one_smul,Rot.t_zero,sub_self];exact Submodule.zero_mem _
    | succ j ih =>
      have e:r.t 1 (r.t j a - c^j•a) + c^j•(r.t 1 a - c•a) =
          r.t (j+1) a - c^(j+1)•a:=by
        rw [map_sub,Rot.t_add,add_comm 1,show r.t 1 (c^j•a)=c^j•r.t 1 a from rfl,
          smul_sub,smul_smul,pow_succ,sub_add_sub_cancel]
      rw [← e]
      exact Submodule.add_mem _ (bound_back _ ih) (Submodule.smul_mem _ _ hc)
  have g:=h 17
  rw [Rot.t_period,fermat] at g
  have h1:1-c=0:=scalar_vanish ha (by rw [sub_smul,one_smul];exact g)
  simpa only [← sub_eq_zero.mp h1,one_pow,one_smul] using h i

lemma Rot.trace_bound (b:Bottom s a) (hr:Rel s a) (st:Stable s r)
    (ha:a ∉ bounds X F n) {x:Co X F n} (hx:Rel s x) (hc:cob X F n x=0):
    r.N x∈bounds X F n:=by
  obtain ⟨c,h⟩:=b.hold hx hc
  have h' (i:ℕ):r.t i x - c•a∈bounds X F n:=by
    have w:=Submodule.add_mem _ (bound_back (r.e i) h)
      (Submodule.smul_mem _ c (Rot.trivial b hr st ha i))
    rw [map_sub,back_scale,smul_sub,Rot.t,sub_add_sub_cancel] at w
    exact w
  have z:=Submodule.sum_mem (bounds X F n) (t:=range 17) (fun i _=>h' i)
  rw [sum_sub_distrib,sum_const,card_range,← Nat.cast_smul_eq_nsmul F,
    show ((17:ℕ):F)=0 by decide,zero_smul,sub_zero] at z
  rw [Rot.nv]; exact z
end Smash
namespace Smash
open Raw SSet MonoidalCategory Patch Finset
variable {X Y:SSet.{u}} {m n d:ℕ} {a:Co X F d} {s:Cuts X} {r:Rot X}

structure Tower (s:Cuts X) (r:Rot X) (w:Fam X F):Prop where
  rel:∀ i, Rel s (w i)
  diff:∀ i, cob X F i (w i)=r.op (i+1) (w (i+1))

structure Starts (w:Fam X F) (a:Co X F d):Prop where
  head:w d=a
  high:∀ i, d < i → w i=0

lemma extend_down (P:∀ i, Co X F i → Prop)
    (R:∀ i, Co X F i → Co X F (i+1) → Prop)
    (step:∀ i, i < d → ∀ x, P (i+1) x → ∃ y, P i y∧R i y x)
    (le:n ≤ d) (x:Co X F n) (hx:P n x):
    ∃ w:Fam X F, Starts w x∧(∀ i, i ≤ n → P i (w i)) ∧
      ∀ i, i < n → R i (w i) (w (i+1)):=by
  induction n with
  | zero =>
    let w:Fam X F:=Function.update 0 0 x
    have h:w 0=x:=Function.update_self _ _ _
    refine ⟨w,⟨h,fun i hi=>Function.update_of_ne (ne_of_gt hi) _ _⟩,?_,by omega⟩
    intro i hi
    obtain rfl:i=0:=by omega
    rwa [h]
  | succ n ih =>
    obtain ⟨y,hy,e⟩:=step n le x hx
    obtain ⟨w,g,u,v⟩:=ih (by omega) y hy
    let t:Fam X F:=Function.update w (n+1) x
    have ht:t (n+1)=x:=Function.update_self _ _ _
    have h (i) (hi:i ≤ n):t i=w i:=Function.update_of_ne (by omega) _ _
    refine ⟨t,⟨ht,fun i hi=>(Function.update_of_ne (ne_of_gt hi) _ _).trans
      (g.high i (by omega))⟩,?_,?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|l
      · rwa [ht]
      rw [h i (by omega)]
      exact u _ (by omega)
    intro i hi
    rw [h i (by omega)]
    by_cases eq:i=n
    · subst i; rwa [ht,g.head]
    rw [h (i+1) (by omega)]
    exact v i (by omega)

lemma make_tower (b:Bottom s a) (st:Stable s r) (g:Good s)
    (hr:Rel s a) (hn:a∈NCo X F d) (ha:a ∉ bounds X F d) (ev:d%2=0):
    ∃ w:Fam X F, Starts w a∧Tower s r w∧∀ i, w i∈NCo X F i:=by
  let P (i:ℕ) (x:Co X F i):=Rel s x∧x∈NCo X F i∧r.op i x∈bounds X F i
  let R (i:ℕ) (y:Co X F i) (x:Co X F (i+1)):=cob X F i y=r.op (i+1) x
  have init:P d a:=by
    refine ⟨hr,hn,?_⟩
    rw [Rot.op,if_pos ev]
    exact Rot.trivial b hr st ha 1
  have step:∀ i, i < d → ∀ x, P (i+1) x → ∃ y, P i y∧R i y x:=by
    rintro i hi x ⟨hx,hc,hh⟩
    obtain ⟨z,hz⟩:=(boundS _).mp hh
    obtain ⟨y,hy,ey⟩:=normalize_witness (norm_op r _ hc) z hz
    have e:cob X F i (proj F i s y)=r.op (i+1) x:=by
      rw [proj_cob,ey,rel_proj (st.op hx _)]
    exact ⟨_,⟨proj_rel g y,proj_norm s hy,b.less hi (st.op (proj_rel g y) _)
      (by rw [Rot.cob_op,e,Rot.op_op])⟩,e⟩
  obtain ⟨w,hw,h,k⟩:=extend_down P R step le_rfl a init
  refine ⟨w,hw,⟨?_,?_⟩,?_⟩
  · intro i
    rcases le_or_gt i d with l|l
    · exact (h i l).1
    intro f _
    rw [hw.high i l,map_zero]
  · intro i
    rcases lt_trichotomy i d with l|rfl|l
    · exact k i l
    · rw [hw.head,b.closed,hw.high _ (by omega),map_zero]
    rw [hw.high i l,hw.high _ (by omega),map_zero,map_zero]
  intro i
  rcases le_or_gt i d with l|l
  · exact (h i l).2.1
  rw [hw.high i l]
  exact Submodule.zero_mem _
end Smash
namespace Smash
open Raw SSet MonoidalCategory Patch Finset
variable {X Y:SSet.{u}} {n d:ℕ} {a:Co X F d} {s:Cuts X}
    {r:Rot X} {w v:Fam X F}

lemma Tower.restrict (h:Tower s r w) (f:Y ⟶ X) (hf:∀ i, f≫r.e i=f)
    (i:ℕ):cob Y F i (back f F i (w i))=0:=by
  rw [← back_cob,h.diff,fixed_op f hf]

lemma Tower.scale (h:Tower s r w) (c:F):Tower s r (fun i=>c•w i) where
  rel i:=(h.rel i).smul c
  diff i:=by rw [field_scalar,h.diff,op_scale]

lemma Tower.pull {t:Cuts Y} {p:Rot Y} (h:Tower s r w) (f:Y ⟶ X)
    (hf:∀ i, f≫r.e i=p.e i≫f)
    (hs:∀ i, Rel t (back f F i (w i))):
    Tower t p (fun i=>back f F i (w i)) where
  rel:=hs
  diff i:=by rw [← back_cob,h.diff,op_map f hf]

lemma Tower.compare (b:Bottom s a) (st:Stable s r) (g:Good s)
    (h:Tower s r w) (l:Tower s r v) (ht:w d - v d∈bounds X F d)
    (f:Y ⟶ X) (hf:∀ i, f≫r.e i=f) (le:n ≤ d):
    back f F n (w n) - back f F n (v n)∈bounds Y F n:=by
  suffices t:∃ z:Co X F n, Rel s z∧w n - v n - r.op (n+1) z∈bounds X F n by
    obtain ⟨z,_,hz⟩:=t
    have e:=bound_back f hz
    rw [map_sub,map_sub,fixed_op f hf,sub_zero] at e
    exact e
  induction le using Nat.decreasingInduction with
  | self =>
    refine ⟨0,fun _ _=>map_zero _,?_⟩
    rwa [map_zero,sub_zero]
  | of_succ i hi ih =>
    obtain ⟨z,hz,hh⟩:=ih
    obtain ⟨y,hy⟩:=(boundS _).mp hh
    have e:cob X F i (proj F i s y)=w (i+1) - v (i+1) - r.op (i+2) z:=by
      rw [proj_cob,hy,rel_proj (((h.rel _).sub (l.rel _)).sub (st.op hz _))]
    refine ⟨_,proj_rel g y,b.less hi (((h.rel _).sub (l.rel _)).sub (st.op (proj_rel g y) _)) ?_⟩
    rw [map_sub,map_sub,h.diff,l.diff,Rot.cob_op,e,map_sub,map_sub,Rot.op_op,sub_zero,sub_self]
end Smash
namespace Smash
open Raw SSet Patch Finset

abbrev EM (d:ℕ):=Rep.{u} F d true
abbrev Sx (d n:ℕ):=↥(forms (Δ[n]:SSet.{u}) F d true)
def root (d:ℕ):Co (EM.{u} d) F d:=read (𝟙 _)
def unitPt (d:ℕ):(EM.{u} d) _⦋0⦌:=(0:Sx d 0)
variable {d n:ℕ}

lemma norm_deg {X:SSet.{u}} {x:Co X F n} (h:x∈NCo X F n)
    {a:X _⦋n⦌} (ha:a∈X.degenerate n):x a=0:=by
  cases n with
  | zero=>simp at ha
  | succ n =>
    rw [X.degenerate_eq_iUnion_range_σ,Set.mem_iUnion] at ha
    obtain ⟨j,y,rfl⟩:=ha
    exact (norm_point (d:=n)).mp h j y

lemma finite_em (d n:ℕ):Finite ((EM.{u} d) _⦋n⦌):=by
  change Finite (Sx d n)
  have:Finite ((Δ[n]:SSet.{u}) _⦋d⦌):=by
    refine Finite.of_injective (fun s=>(stdSimplex.objEquiv s).toOrderHom.toFun) ?_
    intro x y e
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext;exact e
  exact Subtype.finite

def basic (d:ℕ):Sx.{u} (d+1) (d+1):=by
  classical
  let a:Co Δ[d+1] F (d+1):=fun x =>
    if x=stdSimplex.objEquiv.symm (𝟙 _) then 1 else 0
  have ha:a∈NCo Δ[d+1] F (d+1):=by
    apply (norm_point (d:=d)).mpr
    intro i x
    apply if_neg
    intro e
    have h:=stdSimplex.objEquiv_symm_id_mem_nonDegenerate.{u} (d+1)
    apply h
    rw [← e,SSet.degenerate_eq_iUnion_range_σ,Set.mem_iUnion]
    exact ⟨i,x,rfl⟩
  exact ⟨a,ha,LinearMap.mem_ker.mpr (nco_vanish (d+2) le_rfl (norm_cob _ ha))⟩

lemma root_basic (d:ℕ):root.{u} (d+1) (basic d)=1:=by
  change (if (stdSimplex.objEquiv.symm (𝟙 ⦋d+1⦌):(Δ[d+1]:SSet.{u}) _⦋d+1⦌) =
      _ then (1:F) else 0)=1
  rw [if_pos rfl]

lemma sx_eq (a b:Sx.{u} d d) (h:root d a=root d b):a=b:=by
  apply Subtype.ext
  funext x
  by_cases hx:x∈(Δ[d]:SSet.{u}).degenerate d
  · rw [norm_deg (form_normal a) hx,norm_deg (form_normal b) hx]
  have g:x∈(Δ[d]:SSet.{u}).nonDegenerate d:=hx
  rw [stdSimplex.nonDegenerate_top_dim, Set.mem_singleton_iff] at g
  subst x
  exact h

def sxp (a:Sx.{u} d n):Sx d n:=a

lemma sx_add (x y:Sx.{u} d (n+1)) (i:Fin (n+2)):
    (EM d).δ i (x+y:Sx d (n+1)) =
    (sxp (d:=d) (n:=n) ((EM d).δ i x) + sxp (d:=d) (n:=n) ((EM d).δ i y)):=rfl

lemma sx_zero (j:Fin (d+1)) (x:Sx.{u} (d+1) d):
    (EM (d+1)).σ j x=(0:Sx (d+1) (d+1)):=by
  rw [small_rep (Nat.lt_succ_self d) x]
  rfl
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {d:ℕ}

lemma sx_linear (x:Co (EM.{u} (d+1)) F (d+1))
    (hx:x∈NCo _ F _) (hc:cob _ F _ x=0)
    (a b:Sx.{u} (d+1) (d+1)):x (a+b:Sx (d+1) (d+1))=x a + x b:=by
  let X:=EM.{u} (d+1)
  let z:Fin (d+1):=0
  let i:=z.castSucc
  let j:=z.succ
  let A:Sx.{u} (d+1) (d+2):=X.σ i a
  let B:Sx.{u} (d+1) (d+2):=X.σ j b
  have zx:x (0:Sx (d+1) (d+1))=0:=by
    rw [← sx_zero z 0]
    exact (norm_point (d:=d)).mp hx _ _
  have h (t:Sx.{u} (d+1) (d+2)):
      ∑ k:Fin (d+3), Omega.eps k.val•x (X.δ k t)=0:=by
    exact (cob_point x t).symm.trans (congrFun hc t)
  have e:=congrArg₂ (· - ·) (congrArg₂ (· - ·) (h (A+B)) (h A)) (h B)
  rw [← sum_sub_distrib,← sum_sub_distrib,sum_eq_single i.succ] at e
  · have eA:X.δ i.succ A=a:=X.δ_comp_σ_succ_apply _ _
    have eB:X.δ i.succ B=b:=X.δ_comp_σ_self_apply j b
    change Omega.eps 1•x ((EM _).δ _ (A+B:Sx (d+1) (d+2))) - _ - _=_ at e
    erw [sx_add] at e
    change (-(1:ℤ))•x (sxp (d:=d+1) (n:=d+1) (X.δ i.succ A) + sxp (d:=d+1) (n:=d+1) (X.δ i.succ B)) -
      (-(1:ℤ))•x (X.δ i.succ A) - (-(1:ℤ))•x (X.δ i.succ B)=0-0-0 at e
    rw [eA,eB,sxp,sxp,neg_smul,neg_smul,neg_smul,one_smul,one_smul,one_smul] at e
    exact sub_eq_zero.mp (by rw [show x (a+b:Sx (d+1) (d+1)) - (x a + x b) =
      -(-x (a+b:Sx (d+1) (d+1)) - -x a - -x b) by abel,e];simp)
  · intro k _ hk
    have w:X.δ k (A+B:Sx (d+1) (d+2)) =
        (sxp (d:=d+1) (n:=d+1) (X.δ k A) + sxp (d:=d+1) (n:=d+1) (X.δ k B)):=sx_add A B k
    rw [w]
    rcases lt_or_gt_of_ne hk with hl|hl
    · have g:X.δ k B=(0:Sx (d+1) (d+1)):=by
        have ez:k=z.castSucc.castSucc:=Fin.ext (by change k.val < z.val+1 at hl; change k.val < 0+1 at hl;change k.val=0;omega)
        rw [ez]
        exact (X.δ_comp_σ_of_le_apply le_rfl b).trans (sx_zero _ _)
      erw [g,show sxp (0:Sx (d+1) (d+1))=0 from rfl,add_zero,sxp,zx,smul_zero,sub_self,sub_zero]
    have g:X.δ k A=(0:Sx (d+1) (d+1)):=
      (X.δ_comp_σ_of_gt'_apply hl a).trans (sx_zero _ _)
    erw [g,show sxp (0:Sx (d+1) (d+1))=0 from rfl,zero_add,sxp,zx,smul_zero,sub_zero,sub_self]
  · simp
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {d:ℕ}

lemma sx_span (x:Co (EM.{u} (d+1)) F (d+1))
    (hx:x∈NCo _ F _) (hc:cob _ F _ x=0):
    ∃ c:F, x=c•root (d+1):=by
  have na (k:ℕ):x (k•basic d)=k•x (basic d):=by
    induction k with
    | zero =>
      have e:=sx_linear x hx hc 0 0
      rw [zero_add] at e
      rw [zero_smul,zero_smul]
      exact (add_left_cancel (e.symm.trans (add_zero _).symm))
    | succ k ih=>rw [succ_nsmul,sx_linear x hx hc,ih,succ_nsmul]
  have u (k:ℕ):root.{u} (d+1) (k•basic d)=k:=by
    change k•root (d+1) (basic d)=_
    rw [root_basic,nsmul_eq_mul,mul_one]
  refine ⟨x (basic d),?_⟩
  funext a
  let k:=(root (d+1) a).val
  have g:root (d+1) a=(k:F):=(ZMod.natCast_zmod_val _).symm
  have h:=sx_eq (sxp (d:=d+1) (n:=d+1) a) (k•basic d) (g.trans (u k).symm)
  change x (sxp (d:=d+1) (n:=d+1) a)=x (basic d) * root (d+1) a
  rw [h,g,na,nsmul_eq_mul,mul_comm]
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {X:SSet.{u}} {n d:ℕ} {a:Co X F n}

def Small (X:SSet.{u}) (d:ℕ):Prop:=
  ∀ i, i < d → Subsingleton (X _⦋i⦌)

lemma norm_scale (ha:a∈NCo X F n) (c:F):c•a∈NCo X F n:=by
  cases n with
  | zero=>exact Submodule.mem_top
  | succ n =>
    apply (norm_point (d:=n)).mpr
    intro i x
    change c * a _=0
    rw [(norm_point (d:=n)).mp ha,mul_zero]

lemma Small.vanish (h:Small X d) (hn:n+1 < d) {x:Co X F (n+1)}
    (hx:x∈NCo X F (n+1)):x=0:=by
  funext y
  have:=h _ hn
  have he:y=X.σ 0 (X.δ 0 y):=Subsingleton.elim _ _
  exact (congrArg x he).trans ((norm_point (d:=n)).mp hx _ _)

lemma Small.bound_eq_zero (h:Small X d) (hd:2 ≤ d) {x:Co X F d}
    (hx:x∈NCo X F d) (hb:x∈bounds X F d):x=0:=by
  obtain ⟨k,rfl⟩:∃ k, d=k+2:=⟨d-2,by omega⟩
  obtain ⟨y,hy⟩:=(boundS _).mp hb
  obtain ⟨t,ht,rfl⟩:=normalize_witness hx y hy
  rw [h.vanish (by omega) ht,map_zero]

lemma small_seed (o:X _⦋0⦌) (h:Small X n) (hn:2 ≤ n)
    (fin:∀ i, Finite (X _⦋i⦌)) (ha:a∈NCo X F n) (hc:cob X F n a=0)
    (one:∃ t, a t=1)
    (span:∀ x:Co X F n, x∈NCo X F n → cob X F n x=0 → ∃ c:F, x=c•a):
    Seed o a:=by
  obtain ⟨d,rfl⟩:∃ d, n=d+1:=⟨n-1,by omega⟩
  have gen:Generator a:=by
    refine ⟨hc,?_,?_⟩
    · intro c h'
      obtain ⟨t,ht⟩:=one
      have e:=congrFun (h.bound_eq_zero hn (norm_scale ha c) h') t
      change c * a t=0 at e
      rwa [ht,mul_one] at e
    intro x hx
    obtain ⟨y,hy,cy,t,ht⟩:=normalized_cycle x hx
    obtain ⟨c,rfl⟩:=span y hy cy
    refine ⟨c,?_⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ ((boundS _).mpr ⟨t,ht.symm⟩)
  refine ⟨⟨hc,?_,?_⟩,fin,gen,?_,ha⟩
  · intro p hp x hx
    cases p with
    | zero =>
      have:=h 0 hp
      rw [cons,nil,bound0,sub_eq_zero]
      funext t
      exact congrArg x (Subsingleton.elim _ _)
    | succ p =>
      obtain ⟨y,hy,_,t,ht⟩:=normalized_cycle x hx
      rw [h.vanish hp hy,sub_zero] at ht
      exact proj_bound _ ((boundS _).mpr ⟨t,ht.symm⟩)
  · intro x hx
    obtain ⟨c,hc'⟩:=gen.span (proj F _ [SSet.const o] x) (by rw [proj_cob,hx,map_zero])
    exact ⟨c,by rw [← neg_sub];exact Submodule.neg_mem _ hc'⟩
  intro f hf
  obtain rfl:=List.mem_singleton.mp hf
  let t:X ⟶ X:=SSet.const o
  funext x
  have g:t.app _ x=X.σ 0 (t.app _ (X.δ 0 x)):=
    ConcreteCategory.congr_hom (t.naturality (SimplexCategory.σ (0:Fin (d+1))).op)
      (X.δ 0 x)
  exact (congrArg a g).trans ((norm_point (d:=d)).mp ha _ _)

lemma em_small (d:ℕ):Small (EM.{u} d) d:=by
  intro i hi
  change Subsingleton (Sx d i)
  exact ⟨fun a b=>(small_rep hi a).trans (small_rep hi b).symm⟩

lemma root_seed (d:ℕ):Seed (unitPt.{u} (d+2)) (root (d+2)):=
  small_seed _ (em_small _) (by omega) (finite_em _)
    (form_normal (recover (𝟙 _))) (form_closed (recover (𝟙 _)))
    ⟨_,root_basic _⟩ sx_span
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {X Y:SSet.{u}} {n d:ℕ}

lemma spin_fix (X:SSet.{u}) (i:ℕ):diagonal X 17≫(spin X).e i=diagonal X 17:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x;rfl

lemma spin_map (f:X ⟶ Y) (i:ℕ):
    powMap 17 f≫(spin Y).e i=(spin X).e i≫powMap 17 f:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x;rfl

lemma erase_map (f:X ⟶ Y) {o:X _⦋0⦌} {p:Y _⦋0⦌} (h:f.app _ o=p)
    (i:Fin 17):erase o i≫powMap 17 f=powMap 17 f≫erase p i:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro x
  funext j
  change f.app m (((erase o i).app m x) j) =
      ((erase p i).app m ((powMap 17 f).app m x)) j
  rw [erase_val,erase_val]
  split
  · have e:(SSet.const (X:=X) o)≫f=SSet.const p:=by rw [const_comp,h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) (x j)
  rfl

lemma Tower.onMap {o:X _⦋0⦌} {p:Y _⦋0⦌} {w:Fam (PowS Y 17) F}
    (t:Tower (vanish p 17) (spin Y) w) (f:X ⟶ Y) (h:f.app _ o=p):
    Tower (vanish o 17) (spin X) (fun i=>back (powMap 17 f) F i (w i)):=by
  apply t.pull _ (spin_map f)
  intro i g hg
  obtain ⟨j,rfl⟩:=(mem_vanish o g).mp hg
  rw [← back_comp,erase_map f h,back_comp,t.rel i _ ((mem_vanish p _).mpr ⟨_,rfl⟩),map_zero]

structure Act (d:ℕ) where
  w:Fam (PowS (EM.{u} d) 17) F
  start:Starts w (outer (root d) 17)
  lift:Tower (vanish (unitPt d) 17) (spin (EM d)) w
  norm:∀ i, w i∈NCo _ F i

lemma has_act (d:ℕ) (h:d%2=0) (h':2 ≤ d):Nonempty (Act.{u} d):=by
  obtain ⟨k,rfl⟩:∃ k, d=k+2:=⟨d-2,by omega⟩
  have A:=root_seed.{u} k
  obtain ⟨w,hw,t,g⟩:=make_tower (A.pow 17) (spin_stable _) (good_vanish _ _)
    (A.relative 17) (outer_norm A.norm _) (A.nontrivial 17) (by omega)
  exact ⟨w,hw,t,g⟩

def universalForm (d:ℕ):forms (EM.{u} d) F d true:=recover (𝟙 _)

lemma root_pull (a:forms X F d true):back (classify a) F d (root d)=a.val:=
  congrArg Subtype.val (recover_classify a)

def scaleForm (c:F) (a:forms X F d true):forms X F d true:=
  ⟨c•a.val,norm_scale (form_normal a) c,LinearMap.mem_ker.mpr
    (by rw [field_scalar,form_closed,smul_zero])⟩
namespace Act
variable (A:Act.{u} d)

def diag (i:ℕ):=back (diagonal (EM d) 17) F i (A.w i)
def ev (a:forms X F d true) (i:ℕ):=back (classify a) F i (A.diag i)

lemma closed (a:forms X F d true) (i:ℕ):
    cob X F i (A.ev a i)=0:=
  back_closed _ (A.lift.restrict _ (spin_fix _) _)

lemma natural (f:X ⟶ Y) (a:forms Y F d true) (i:ℕ):
    A.ev (res f a) i=back f F i (A.ev a i):=by
  rw [ev,ev,classify_natural,back_comp]

lemma exact_ev {a b:forms X F d true} (h:a.val - b.val∈bounds X F d) (i:ℕ):
    A.ev a i - A.ev b i∈bounds X F i:=by
  cases d with
  | zero =>
    have e:a=b:=Subtype.ext (sub_eq_zero.mp ((bound0 _).mp h))
    rw [e,sub_self];exact Submodule.zero_mem _
  | succ d =>
    obtain ⟨z,hz⟩:=(boundS _).mp h
    obtain ⟨H⟩:=path_cocycles b a z hz
    exact hom_bounds H (A.lift.restrict _ (spin_fix _) i)

lemma top (a:forms X F d true):A.ev a (d*17)=pwr a.val 17:=by
  rw [ev,diag,A.start.head,← back_comp,show classify a≫diagonal (EM d) 17 =
      diagonal X 17≫powMap 17 (classify a) from rfl,back_comp,outer_map,root_pull,outer_diag]
end Act
end Smash
namespace Smash.Act
open Raw SSet Patch Finset
variable {X:SSet.{u}} {n d:ℕ} (A:Act.{u} d)

lemma homogeneous (hd:2 ≤ d) (a:forms X F d true) (c:F) (hn:n ≤ d*17):
    A.ev (scaleForm c a) n - c•A.ev a n∈bounds X F n:=by
  obtain ⟨k,rfl⟩:∃ k, d=k+2:=⟨d-2,by omega⟩
  let f:=classify (scaleForm c (universalForm.{u} (k+2)))
  have h:f.app _ (unitPt (k+2))=unitPt (k+2):=(em_small _ _ (by omega)).elim _ _
  have e:classify a≫f=classify (scaleForm c a):=by
    unfold f
    rw [← classify_natural]
    apply congrArg classify
    apply Subtype.ext
    exact (back_scale (classify a) c (root _)).trans (congrArg (c•·) (root_pull a))
  have start:back (powMap 17 f) F ((k+2)*17) (A.w ((k+2)*17)) -
      c•A.w ((k+2)*17)∈bounds _ F ((k+2)*17):=by
    rw [A.start.head,outer_map]
    have g:back f F _ (root (k+2))=c•root (k+2):=root_pull _
    rw [g,outer_scale,fermat,sub_self]
    exact Submodule.zero_mem _
  have z:=Tower.compare ((root_seed k).pow 17) (spin_stable _) (good_vanish _ _)
    (A.lift.onMap f h) (A.lift.scale c) start (diagonal _ 17) (spin_fix _) hn
  have t:=bound_back (classify a) z
  rw [map_sub,back_scale,back_scale,← back_comp,← back_comp,← back_comp,
    show (classify a≫diagonal (EM (k+2)) 17)≫powMap 17 f=(classify a≫f)≫diagonal _ 17 from rfl,
    e] at t
  exact t
end Smash.Act
namespace Smash
open Raw SSet Patch Finset
variable {X:SSet.{u}}

def disk:(EM.{u} 2) _⦋2⦌:=basic 1
def Sph:SSet.{u}:=(Subcomplex.ofSimplex disk.{u}:SSet.{u})
def incl:Sph.{u} ⟶ EM 2:=(Subcomplex.ofSimplex disk).ι
def cell:(Sph.{u}) _⦋2⦌:=⟨disk,Subcomplex.mem_ofSimplex_obj _⟩
def pt:(Sph.{u}) _⦋0⦌:=Sph.δ 0 (Sph.δ 0 cell)

lemma dim_Sph:Sph.{u}.HasDimensionLT 3:=
  hasDimensionLT_of_epi (Subcomplex.toOfSimplex disk) 3

lemma small_Sph:Small Sph.{u} 2:=by
  intro i hi
  exact ⟨fun x y=>Subtype.ext ((em_small 2 i hi).elim _ _)⟩

lemma seed_Sph:Seed pt.{u} (back incl F 2 (root 2)):=by
  apply small_seed pt small_Sph (by decide) _ (norm_back incl (root_seed 0).norm)
    (back_closed incl (root_seed 0).gen.closed) ⟨cell,root_basic.{u} 1⟩
  · intro x hx hc
    refine ⟨x cell,?_⟩
    let f:=Subcomplex.toOfSimplex disk.{u}
    have e:f.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))=cell:=
      Subcomplex.yonedaEquiv_toOfSimplex _
    funext z
    obtain ⟨y,rfl⟩:=surjective_of_epi (f.app (op ⦋2⦌)) z
    by_cases hy:y∈(Δ[2]:SSet.{u}).degenerate 2
    · exact (norm_deg (norm_back f hx) hy).trans
        (norm_deg (norm_back f (norm_scale (norm_back incl (root_seed 0).norm) _)) hy).symm
    have h:y∈(Δ[2]:SSet.{u}).nonDegenerate 2:=hy
    rw [stdSimplex.nonDegenerate_top_dim,Set.mem_singleton_iff] at h
    rw [h,e]
    change x cell=x cell * root.{u} 2 (basic 1)
    rw [root_basic,mul_one]
  intro i
  have:=finite_em.{u} 2 i
  exact Subtype.finite

lemma dim_power (X:SSet.{u}) [X.HasDimensionLT 3] (k:ℕ):
    (PowS X k).HasDimensionLT (2*k+1):=by
  induction k with
  | zero =>
    constructor
    intro i hi
    obtain ⟨n,rfl⟩:∃ n, i=n+1:=⟨i-1,by omega⟩
    apply Set.eq_univ_of_forall
    intro x
    rw [SSet.degenerate_eq_iUnion_range_σ,Set.mem_iUnion]
    exact ⟨0,Fin.elim0,funext fun i=>Fin.elim0 i⟩
  | succ k ih =>
    rw [hasDimensionLT_iff_of_iso (split X k)]
    exact hasDimensionLT_prod _ _ (2*k+1) 3 _
end Smash
namespace Smash
open Patch Finset Fin.CommRing
variable {V:Type u}

def chooseVal (x:Fin 17 → V):V:=Classical.choose
  (show ∃ y, y∈Set.range x from ⟨x 0,0,rfl⟩)

def shift (x:Fin 17 → V) (i:Fin 17):Fin 17 → V:=fun j=>x (j+i)

lemma choose_shift (x:Fin 17 → V) (i:Fin 17):chooseVal (shift x i)=chooseVal x:=by
  have e:Set.range (shift x i)=Set.range x:=by
    ext y
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j+i,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨j-i,by rw [shift,sub_add_cancel]⟩
  unfold chooseVal
  congr 1
open Classical in
def sites (x:Fin 17 → V):=univ.filter (fun j=>x j=chooseVal x)

lemma card_sites (x:Fin 17 → V) (i:Fin 17):(sites (shift x i)).card=(sites x).card:=by
  apply card_equiv (Equiv.addRight i)
  intro j
  simp only [sites,mem_filter,mem_univ,true_and,choose_shift]
  rfl
open Classical in
def weight (x:Fin 17 → V):F:=
  if x 0=chooseVal x then ((sites x).card:F)⁻¹ else 0

lemma weight_sum (x:Fin 17 → V) (hx:¬ ∃ v, x=fun _=>v):
    ∑ i:Fin 17, weight (shift x i)=1:=by
  classical
  have h:(sites x).Nonempty:=by
    obtain ⟨i,hi⟩:=show chooseVal x∈Set.range x from Classical.choose_spec _
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have l:(sites x).card < 17:=by
    suffices g:(sites x).card < Fintype.card (Fin 17) by simpa using g
    rw [card_lt_iff_ne_univ]
    intro e
    exact hx ⟨chooseVal x,funext fun i=>(mem_filter.mp (show i∈sites x by rw [e];simp)).2⟩
  have u:((sites x).card:F)≠0:=by
    intro e
    exact (not_le.mpr l) (Nat.le_of_dvd (card_pos.mpr h) ((ZMod.natCast_eq_zero_iff _ _).mp e))
  simp only [weight,choose_shift,card_sites,show ∀ i, shift x i 0=x i from
    fun i=>congrArg x (zero_add _)]
  rw [← sum_filter]
  change ∑ _∈sites x, ((sites x).card:F)⁻¹=1
  rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ u]
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {X:SSet.{u}} {n:ℕ}

def mask (X:SSet.{u}) (n:ℕ):Co (PowS X 17) F n:=fun x=>weight x

lemma mask_sum (a:Co (PowS X 17) F n) (h:back (diagonal X 17) F n a=0):
    ((spin X).N (mask X n)) * a=a:=by
  funext x
  change ((spin X).N (mask X n)) x * a x=a x
  by_cases e:∃ v, x=fun _=>v
  · obtain ⟨v,rfl⟩:=e
    have he:a (fun _=>v)=0:=congrFun h v
    rw [he,mul_zero]
  rw [Rot.nv,Finset.sum_apply,← Fin.sum_univ_eq_sum_range]
  suffices g:∑ i:Fin 17, ((spin X).t i.val (mask X n)) x=1 by rw [g,one_mul]
  refine Eq.trans (sum_congr rfl ?_) (weight_sum x e)
  intro i _
  open Fin.CommRing in
    change weight (shift x (i.val:Fin 17))=weight (shift x i)
    rw [show (i.val:Fin 17)=i from (by exact (by decide:∀ j:Fin 17, (j.val:Fin 17)=j) i)]
namespace Rot
variable (r:Rot X)

def part (i:ℕ) (x:Co X F n):=∑ j∈range i, r.t j x

lemma part_shift (x:Co X F n) (i:ℕ):
    r.t 1 (r.part i x)=r.part (i+1) x - x:=by
  rw [part,map_sum,part,sum_range_succ',t_zero,add_sub_cancel_right]
  simp only [t_add,add_comm 1]

def solve (w x:Co X F n):=-(∑ i∈range 17, r.t i w * r.part i x)

lemma solve_eq {w x:Co X F n} (h:r.N w * x=x) (e:r.N x=0):
    r.D (r.solve w x)=x:=by
  let f (i:ℕ):=r.t i w * r.part i x
  have g:f 17=0:=by rw [show f 17=r.t 17 w * r.N x by rw [nv];rfl,e,mul_zero]
  have u:f 0=0:=by simp [f,part]
  have k (i:ℕ):r.t 1 (f i)=f (i+1) - r.t (i+1) w * x:=by
    change r.t 1 (r.t i w) * r.t 1 (r.part i x)=_
    rw [part_shift,t_add,add_comm 1,mul_sub]
  have q:(∑ i∈range 17, r.t (i+1) w * x)=x:=by
    rw [← sum_mul,show (∑ i∈range 17, r.t (i+1) w)=r.N w by
      rw [nv,← sub_eq_zero,← sum_sub_distrib,sum_range_sub (fun i=>r.t i w),t_period,t_zero,sub_self],h]
  change r.D (-(∑ i∈range 17, f i))=x
  rw [map_neg,dv,map_sum]
  simp_rw [k]
  rw [sum_sub_distrib,q,sub_right_comm,← sum_sub_distrib,sum_range_sub f,g,u]
  abel

lemma solve_inv {w x:Co X F n} (h:r.N w * x=x) (e:r.D x=0):
    r.N (w*x)=x:=by
  have v (i:ℕ):r.t i x=x:=by
    induction i with
    | zero=>exact r.t_zero _
    | succ i ih =>
      rw [← t_add,show r.t 1 x=x from sub_eq_zero.mp e,ih]
  rw [nv]
  exact by
    conv_rhs=>rw [← h,nv,sum_mul]
    apply sum_congr rfl
    intro i _
    change r.t i w * r.t i x=_
    rw [v]
end Rot
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {X:SSet.{u}} {n:ℕ} {o:X _⦋0⦌} {a b:Co (PowS X 17) F n}

structure Away (o:X _⦋0⦌) (a:Co (PowS X 17) F n):Prop where
  rel:Rel (vanish o 17) a
  norm:a∈NCo _ F _
  zero:back (diagonal X 17) F n a=0
namespace Away
lemma sum {f:ℕ → Co (PowS X 17) F n} (k:ℕ) (h:∀ i, Away o (f i)):
    Away o (∑ i∈range k, f i) where
  rel g hg:=by rw [map_sum];exact sum_eq_zero fun i _=>(h i).rel g hg
  norm:=Submodule.sum_mem _ fun i _=>(h i).norm
  zero:=by rw [map_sum];exact sum_eq_zero fun i _=>(h i).zero

lemma sub (ha:Away o a) (hb:Away o b):Away o (a-b):=
  ⟨ha.rel.sub hb.rel,Submodule.sub_mem _ ha.norm hb.norm,by rw [map_sub,ha.zero,hb.zero,sub_zero]⟩

lemma cob (ha:Away o a):Away o (Raw.cob _ F _ a):=
  ⟨ha.rel.cob,norm_cob _ ha.norm,by rw [back_cob,ha.zero,map_zero]⟩

lemma spin_t (ha:Away o a) (i:ℕ):Away o ((spin X).t i a):=
  ⟨ha.rel.spin_t i,norm_back _ ha.norm,by rw [Rot.t,← back_comp,spin_fix,ha.zero]⟩

lemma mult (ha:Away o a) (b:Co (PowS X 17) F n):Away o (b*a):=by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    change back g F n b * back g F n a=0
    rw [ha.rel g hg,mul_zero]
  · cases n with
    | zero=>exact Submodule.mem_top
    | succ n =>
      apply (norm_point (d:=n)).mpr
      intro j y
      rw [Pi.mul_apply,(norm_point (d:=n)).mp ha.norm,mul_zero]
  change back (diagonal X 17) F n b * back (diagonal X 17) F n a=0
  rw [ha.zero,mul_zero]

lemma lift (ha:Away o a) (j:ℕ) (e:(spin X).op j a=0):
    ∃ b, Away o b∧(spin X).op (j+1) b=a:=by
  have h:=mask_sum _ ha.zero
  unfold Rot.op at *
  by_cases hj:j % 2=0
  · rw [if_pos hj] at e
    rw [if_neg (show ¬ (j+1)%2=0 by omega)]
    exact ⟨_,ha.mult _,(spin X).solve_inv h e⟩
  rw [if_neg hj] at e
  rw [if_pos (show (j+1)%2=0 by omega)]
  refine ⟨_,?_,(spin X).solve_eq h e⟩
  rw [Rot.solve,← neg_one_mul]
  apply mult
  apply sum
  intro i
  apply mult
  exact sum i ha.spin_t
end Away
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {X:SSet.{u}} {n:ℕ} {o:X _⦋0⦌} {w:Fam (PowS X 17) F}

lemma local_step (h0:Subsingleton (X _⦋0⦌))
    (L:Tower (vanish o 17) (spin X) w) (h:∀ i, Away o (w i)) (i:ℕ):
    ∃ b:Co (PowS X 17) F i, Away o b ∧
      w i - (spin X).op (i+1) b∈bounds (PowS X 17) F i:=by
  induction i with
  | zero =>
    have z:w 0=0:=by
      funext a
      have e:a=(diagonal X 17).app _ o:=funext fun _=>h0.elim _ _
      rw [e]
      exact congrFun (h 0).zero o
    exact ⟨_,h 0,by rw [z,map_zero,sub_zero];exact Submodule.zero_mem _⟩
  | succ i ih =>
    obtain ⟨b,hb,g⟩:=ih
    have e:=bound_closed g
    rw [map_sub,L.diff,Rot.cob_op,← map_sub] at e
    obtain ⟨y,hy,ey⟩:=((h _).sub hb.cob).lift _ e
    exact ⟨y,hy,by rw [ey,sub_sub_cancel];exact bound_cob _⟩

set_option maxRecDepth 4000 in
lemma sphere_not_away {w:Fam (PowS Sph.{u} 17) F}
    (L:Tower (vanish pt 17) (spin Sph) w)
    (start:w 34=outer (back incl F 2 (root 2)) 17)
    (h:∀ i, Away pt (w i)):False:=by
  obtain ⟨b,hb,g⟩:=local_step (small_Sph _ (by decide)) L h 34
  have:=dim_Sph.{u}
  have:=dim_power Sph.{u} 17
  have bc:cob _ F 34 b=0:=nco_vanish 35 le_rfl (norm_cob _ hb.norm)
  have nb:=Rot.trace_bound (n:=34) (x:=b) (r:=spin Sph) (seed_Sph.pow 17) (seed_Sph.relative 17) (spin_stable _)
    (seed_Sph.nontrivial 17) hb.rel bc
  rw [start] at g
  exact seed_Sph.nontrivial 17 ((Submodule.sub_mem_iff_left _ nb).mp g)

lemma detects (A:Act.{u} 2):A.diag 2 ∉ bounds (EM 2) F 2:=by
  intro h
  let f:=powMap 17 incl.{u}
  let w:Fam (PowS Sph.{u} 17) F:=fun i=>back f F i (A.w i)
  have L:Tower (vanish pt 17) (spin Sph) w:=
    A.lift.onMap incl ((em_small _ _ (by decide)).elim _ _)
  have s:w 34=outer (back incl F 2 (root 2)) 17:=by
    change back (powMap 17 incl) F (2*17) (A.w (2*17))=_
    rw [A.start.head,outer_map]
  apply sphere_not_away L s
  intro i
  have hn:w i∈NCo _ F i:=norm_back f (A.norm i)
  refine ⟨L.rel _,hn,?_⟩
  cases i with
  | zero =>
    funext y
    have e:=L.rel 0 (erase pt 0) ((mem_vanish pt _).mpr ⟨_,rfl⟩)
    have he:(diagonal Sph 17).app _ y =
        (erase pt 0).app _ ((diagonal Sph 17).app _ y):=
      funext fun _=>(small_Sph _ (by decide)).elim _ _
    exact (congrArg (w 0) he).trans (congrFun e _)
  | succ i =>
    have g:=norm_back (diagonal Sph 17) hn
    rcases lt_trichotomy (i+1) 2 with hl|he|hl
    · exact small_Sph.vanish hl g
    · obtain rfl:i=1:=by omega
      exact small_Sph.bound_eq_zero (by decide) g (bound_back incl h)
    have:=dim_Sph.{u}
    exact nco_vanish 3 hl g

lemma detected_scalar (A:Act.{u} 2):
    ∃ c:F, c≠0∧A.diag 2=c•root 2:=by
  obtain ⟨c,hc⟩:=sx_span (d:=1) (A.diag 2)
    (norm_back _ (A.norm _)) (A.lift.restrict _ (spin_fix _) _)
  refine ⟨c,?_,hc⟩
  intro h
  rw [h,zero_smul] at hc
  exact detects A (by rw [hc];exact Submodule.zero_mem _)
end Smash
namespace Smash.Grid
open Finset Omega
variable {V:Type u} [AddCommGroup V]

def tri (f:ℕ → ℕ → V):=∑ j∈range 17, ∑ i∈range j, f i j

def mix (p q:ℕ) (f:ℕ → ℕ → V):=
  if p%2=0 then f 0 0 else if q%2=0 then f 0 1 else tri f

def oper (p:ℕ) (f:ℕ → V):=if p%2=0 then f 1 - f 0 else ∑ i∈range 17, f i

lemma tri_L (f:ℕ → ℕ → V):
    tri (fun i j=>f (i+1) j - f i j) =
      (∑ j∈range 17, f j j) - ∑ j∈range 17, f 0 j:=by
  rw [tri,← sum_sub_distrib]
  exact sum_congr rfl fun j _=>sum_range_sub (fun i=>f i j) j

lemma bump (f:ℕ → V):
    ∑ j∈range 17, f (j+1)=(∑ j∈range 17, f j) + (f 17 - f 0):=by
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_range_sub]

lemma row (f:ℕ → ℕ → V) (h:∀ i, f i 17=f i 0):
    ∑ j∈range 17, ∑ i∈range (j+1), f i (j+1) =
      tri f + ∑ i∈range 17, f i 0:=by
  rw [bump (fun j=>∑ i∈range j, f i j)]
  simp only [range_zero,sum_empty,sub_zero,h,tri]

lemma tri_R (f:ℕ → ℕ → V) (h:∀ i, f i 17=f i 0):
    tri (fun i j=>f i (j+1) - f i j) =
      (∑ i∈range 17, f i 0) - ∑ i∈range 17, f i (i+1):=by
  have e (j:ℕ):(∑ i∈range j, f i (j+1)) =
      (∑ i∈range (j+1), f i (j+1)) - f j (j+1):=by rw [sum_range_succ,add_sub_cancel_right]
  unfold tri
  simp_rw [sum_sub_distrib,e]
  rw [sum_sub_distrib,row f h,tri]
  abel

lemma tri_both (f:ℕ → ℕ → V) (h:∀ i, f i 17=f i 0):
    tri (fun i j=>f (i+1) (j+1)) - tri f =
      (∑ i∈range 17, f i 0) - ∑ i∈range 17, f 0 i:=by
  have e (j:ℕ):(∑ i∈range j, f (i+1) (j+1)) =
      (∑ i∈range (j+1), f i (j+1)) - f 0 (j+1):=by
    rw [sum_range_succ',add_sub_cancel_right]
  rw [tri]
  simp_rw [e]
  rw [sum_sub_distrib,row f h,bump (f 0),h]
  abel

lemma eps_even (p:ℕ) (h:p%2=0):Omega.eps p=1:=by
  rw [Omega.eps,show p=2*(p/2) by omega,pow_mul]
  simp

lemma eps_odd (p:ℕ) (h:¬ p%2=0):Omega.eps p=-1:=by
  rw [Omega.eps,show p=2*(p/2)+1 by omega,pow_succ,pow_mul]
  simp

lemma rule (p q:ℕ) (f:ℕ → ℕ → V) (h:∀ i, f i 17=f i 0):
    mix (p+1) q (fun i j=>oper p (fun k=>f (i+k) j)) +
      Omega.eps p•mix p (q+1) (fun i j=>oper q (fun k=>f i (j+k))) =
        oper (p+q) (fun k=>mix p q (fun i j=>f (k+i) (k+j))):=by
  by_cases a:p%2=0 <;> by_cases b:q%2=0
  · simp only [mix,oper,if_pos a,if_pos b,if_neg (show ¬ (p+1)%2=0 by omega),
      if_pos (show (p+q)%2=0 by omega),eps_even p a,one_smul,zero_add,add_zero]
    abel
  · simp only [mix,oper,if_pos a,if_neg b,if_neg (show ¬ (p+1)%2=0 by omega),
      if_neg (show ¬ (p+q)%2=0 by omega),eps_even p a,one_smul,zero_add,add_zero,tri_L]
    abel
  · simp only [mix,oper,if_neg a,if_pos b,if_pos (show (p+1)%2=0 by omega),
      if_neg (show ¬ (q+1)%2=0 by omega),if_neg (show ¬ (p+q)%2=0 by omega),
      eps_odd p a,neg_smul,one_smul,zero_add,add_zero,tri_R f h]
    abel
  simp only [mix,oper,if_neg a,if_neg b,if_pos (show (p+1)%2=0 by omega),
    if_pos (show (q+1)%2=0 by omega),if_pos (show (p+q)%2=0 by omega),
    eps_odd p a,neg_smul,one_smul,zero_add,add_zero,add_comm 1,tri_both f h]
  rw [bump (f 0),h]
  abel
end Smash.Grid
namespace Smash.Grid
open Finset
variable {V:Type u} [AddCommGroup V] {W:Type v} [AddCommGroup W]

lemma mix_map (p q:ℕ) (f:ℕ → ℕ → V) (l:V →ₗ[ℤ] W):
    l (mix p q f)=mix p q (fun i j=>l (f i j)):=by
  unfold mix
  split_ifs <;> simp only [tri,map_sum]

lemma oper_map (p:ℕ) (f:ℕ → V) (l:V →ₗ[ℤ] W):
    l (oper p f)=oper p (fun i=>l (f i)):=by
  unfold oper
  split_ifs <;> simp only [map_sub,map_sum]

lemma mix_add (p q:ℕ) (f g:ℕ → ℕ → V):
    mix p q (fun i j=>f i j + g i j)=mix p q f + mix p q g:=by
  unfold mix
  split_ifs <;> simp only [tri,sum_add_distrib]

lemma mix_scale (p q:ℕ) (c:ℤ) (f:ℕ → ℕ → V):
    mix p q (fun i j=>c•f i j)=c•mix p q f:=by
  unfold mix
  split_ifs <;> simp only [tri,smul_sum]

lemma mix_zero (p q:ℕ):mix p q (fun _ _=>(0:V))=0:=by
  unfold mix
  split_ifs <;> simp [tri]

lemma mix_const (p q:ℕ) (a:V) (h:(17:ℕ)•a=0):
    mix p q (fun _ _=>a)=if p%2=0 ∨ q%2=0 then a else 0:=by
  unfold mix
  split_ifs <;> try tauto
  unfold tri
  simp only [sum_const,card_range,← sum_smul]
  rw [show ∑ i∈range 17, i=8*17 by decide,mul_smul,h,smul_zero]
end Smash.Grid
namespace Smash.Grid
open Finset
variable {V:Type u} [AddCommGroup V] {W:Type v} [AddCommGroup W]

def conv (n:ℕ) (f:ℕ → ℕ → V):=∑ i∈range (n+1), f i (n-i)

lemma conv_map (n:ℕ) (f:ℕ → ℕ → V) (l:V →ₗ[ℤ] W):
    l (conv n f)=conv n (fun i j=>l (f i j)):=by rw [conv,map_sum];rfl

lemma conv_eq {n:ℕ} {f g:ℕ → ℕ → V} (h:∀ p q, p+q=n → f p q=g p q):
    conv n f=conv n g:=by
  apply sum_congr rfl
  intro i hi
  exact h _ _ (by rw [mem_range] at hi;omega)

lemma expand (n:ℕ) (l r:ℕ → ℕ → V) (hl:∀ q, l 0 q=0) (hr:∀ p, r p 0=0):
    conv n (fun i j=>l (i+1) j + r i (j+1)) =
      conv (n+1) (fun i j=>l i j + r i j):=by
  rw [conv,conv,sum_add_distrib,sum_add_distrib]
  congr 1
  · rw [sum_range_succ' (fun i=>l i (n+1-i)),hl,add_zero]
    simp
  rw [sum_range_succ (fun i=>r i (n+1-i)),Nat.sub_self,hr,add_zero]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show n+1-i=n-i+1 by omega]

lemma mix_left (p q:ℕ) (f:ℕ → ℕ → V):mix (p+2) q f=mix p q f:=by
  rw [mix,mix,show (p+2)%2=p%2 by omega]

lemma mix_right (p q:ℕ) (f:ℕ → ℕ → V):mix p (q+2) f=mix p q f:=by
  rw [mix,mix,show (q+2)%2=q%2 by omega]
end Smash.Grid
namespace Smash
open Raw SSet Patch Finset Grid
variable {X:SSet.{u}} {p q n:ℕ}
namespace Rot
variable (r:Rot X)

lemma t_op (i j:ℕ) (a:Co X F p):
    r.t i (r.op j a)=oper j (fun k=>r.t (i+k) a):=by
  rw [op,oper]
  split
  · rw [dv,map_sub,t_add,add_zero]
  rw [nv,map_sum];simp only [t_add]

lemma op_val (j:ℕ) (a:Co X F p):
    r.op j a=oper j (fun k=>r.t k a):=by
  rw [op,oper]
  split
  · rw [dv,t_zero]
  rw [nv]

def rect (n:ℕ) (x:Co X F p) (y:Co X F q) (i j:ℕ):=
  Raw.mul n (r.t i x) (r.t j y)

def piece (n:ℕ) (x:Co X F p) (y:Co X F q):=
  mix p q (r.rect n x y)

def left (n:ℕ) (x:Co X F p) (y:Co X F q):=
  mix (p+1) q (r.rect n (r.op p x) y)

def right (n:ℕ) (x:Co X F p) (y:Co X F q):=
  Omega.eps p•mix p (q+1) (r.rect n x (r.op q y))

lemma cob_piece (e:p+q=n) (x:Co X F p) (y:Co X F q):
    cob _ F n (r.piece n x y) =
      mix p q (r.rect (n+1) (cob _ F p x) y) +
      Omega.eps p•mix p q (r.rect (n+1) x (cob _ F q y)):=by
  rw [piece,mix_map,← mix_scale,← mix_add]
  congr 1
  funext i j
  rw [rect,rect,rect,mul_bd e,t,t,t,t,back_cob,back_cob]

lemma rect_opL (x:Co X F p) (y:Co X F q) (i j:ℕ):
    r.rect n (r.op p x) y i j=oper p (fun k=>r.rect n x y (i+k) j):=by
  rw [rect,t_op,oper,oper]
  split
  · rw [mul_subL];rfl
  simp only [rect,Raw.mul,map_sum,sum_mul]

lemma rect_opR (x:Co X F p) (y:Co X F q) (i j:ℕ):
    r.rect n x (r.op q y) i j=oper q (fun k=>r.rect n x y i (j+k)):=by
  rw [rect,t_op,oper,oper]
  split
  · rw [mul_subR];rfl
  simp only [rect,Raw.mul,map_sum,mul_sum]

lemma rect_t (x:Co X F p) (y:Co X F q) (k i j:ℕ):
    r.t k (r.rect n x y i j)=r.rect n x y (k+i) (k+j):=by
  change back _ F _ (Raw.mul _ _ _)=_
  rw [mul_back,rect,← t_add,← t_add];rfl

lemma piece_rule (n:ℕ) (x:Co X F p) (y:Co X F q):
    r.left n x y + r.right n x y=r.op (p+q) (r.piece n x y):=by
  rw [left,right,piece,op_val r (p+q)]
  have e (i:ℕ):r.rect n x y i 17=r.rect n x y i 0:=by
    rw [rect,rect,t_period,t_zero]
  rw [show r.rect n (r.op p x) y=_ from funext fun i=>funext (r.rect_opL x y i),
    show r.rect n x (r.op q y)=_ from funext fun i=>funext (r.rect_opR x y i),
    rule p q _ e]
  simp only [mix_map,rect_t]
end Rot
end Smash
namespace Smash
open Raw SSet Patch Finset Grid
variable {X Y:SSet.{u}} {p q n:ℕ}
namespace Rot
variable (r:Rot X) (x y:Fam X F)

def combine (n:ℕ):=conv n (fun i j=>r.piece n (x i) (y j))

lemma combine_diff (dx:∀ i, cob _ F i (x i)=r.op (i+1) (x (i+1)))
    (dy:∀ i, cob _ F i (y i)=r.op (i+1) (y (i+1))) (x0:x 0=0) (y0:y 0=0)
    (n:ℕ):cob _ F n (r.combine x y n)=r.op (n+1) (r.combine x y (n+1)):=by
  let l (i j:ℕ):=r.left (n+1) (x i) (y j)
  let b (i j:ℕ):=r.right (n+1) (x i) (y j)
  have hl (j:ℕ):l 0 j=0:=by
    simp only [l,left,x0,map_zero,show r.rect (n+1) (0:Co X F 0) (y j) =
      (fun _ _=>0) by funext i k;rw [rect,map_zero,mul_zL],mix_zero]
  have hb (i:ℕ):b i 0=0:=by
    simp only [b,right,y0,map_zero,show r.rect (n+1) (x i) (0:Co X F 0) =
      (fun _ _=>0) by funext j k;rw [rect,map_zero,mul_zR],mix_zero,smul_zero]
  rw [combine,combine,conv_map,conv_map]
  refine Eq.trans ?_ ((expand n l b hl hb).trans ?_)
  · apply conv_eq
    intro i j e
    rw [cob_piece r e,dx,dy]
    unfold l b left right
    rw [mix_left,mix_right]
  apply conv_eq
  intro i j e
  have g:=r.piece_rule (n+1) (x i) (y j)
  rw [e] at g
  exact g

lemma piece_fixed (f:Y ⟶ X) (e:∀ i, f≫r.e i=f)
    (x:Co X F p) (y:Co X F q):
    back f F n (r.piece n x y) =
      if p%2=0 ∨ q%2=0 then Raw.mul n (back f F p x) (back f F q y) else 0:=by
  rw [piece,mix_map]
  simp only [rect,mul_back,t,← back_comp,e]
  apply mix_const
  rw [← Nat.cast_smul_eq_nsmul F,show ((17:ℕ):F)=0 by decide,zero_smul]

lemma piece_left_zero (f:Y ⟶ X) (x:Co X F p) (y:Co X F q)
    (h:∀ i, back f F p (r.t i x)=0):back f F n (r.piece n x y)=0:=by
  rw [piece,mix_map]
  simp only [rect,mul_back,h,mul_zL,mix_zero]

lemma piece_right_zero (f:Y ⟶ X) (x:Co X F p) (y:Co X F q)
    (h:∀ i, back f F q (r.t i y)=0):back f F n (r.piece n x y)=0:=by
  rw [piece,mix_map]
  simp only [rect,mul_back,h,mul_zR,mix_zero]
end Rot
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch Finset
variable {X Y:SSet.{u}} {s:Cuts X} {t:Cuts Y} {r:Rot X} {u':Rot Y}

def Rot.pair (r:Rot X) (u':Rot Y):Rot (X⊗Y) where
  e i:=r.e i ⊗ₘ u'.e i
  id:=by rw [r.id,u'.id];simp
  mul i j:=by rw [tensorHom_comp_tensorHom,r.mul,u'.mul]
  period:=by rw [r.period,u'.period];simp

lemma join_mem (f:X⊗Y ⟶ X⊗Y):
    f∈join s t↔(∃ g∈s, g ▷ Y=f) ∨ (∃ g∈t, X ◁ g=f):=by
  rw [join,List.mem_append,List.mem_map,List.mem_map]

lemma join_good (a:Good s) (b:Good t):Good (join s t):=by
  constructor
  · intro f hf
    rcases (join_mem _).mp hf with ⟨g,h,rfl⟩|⟨g,h,rfl⟩
    · rw [← comp_whiskerRight,a.1 g h]
    rw [← whiskerLeft_comp,b.1 g h]
  intro f hf k hk
  rcases (join_mem _).mp hf with ⟨g,h,rfl⟩|⟨g,h,rfl⟩ <;>
    rcases (join_mem _).mp hk with ⟨l,m,rfl⟩|⟨l,m,rfl⟩
  · rw [← comp_whiskerRight,← comp_whiskerRight,a.2 _ h _ m]
  · rfl
  · rfl
  · rw [← whiskerLeft_comp,← whiskerLeft_comp,b.2 _ h _ m]

def Permutes (s:Cuts X) (r:Rot X):Prop:=
  ∀ i, ∀ f∈s, ∃ g∈s, f≫r.e i=r.e i≫g

lemma Permutes.stable (h:Permutes s r):Stable s r:=by
  intro n x hx i f hf
  obtain ⟨g,hg,e⟩:=h i f hf
  rw [Rot.t,← back_comp,e,back_comp,hx _ hg,map_zero]

lemma Permutes.pair (a:Permutes s r) (b:Permutes t u'):
    Permutes (join s t) (r.pair u'):=by
  intro i f hf
  rcases (join_mem _).mp hf with ⟨g,h,rfl⟩|⟨g,h,rfl⟩
  · obtain ⟨l,m,e⟩:=a i g h
    refine ⟨l ▷ Y,(join_mem _).mpr (.inl ⟨_,m,rfl⟩),?_⟩
    change _≫(r.e i ⊗ₘ u'.e i)=(r.e i ⊗ₘ u'.e i)≫_
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,e]
  obtain ⟨l,m,e⟩:=b i g h
  refine ⟨X ◁ l,(join_mem _).mpr (.inr ⟨_,m,rfl⟩),?_⟩
  change _≫(r.e i ⊗ₘ u'.e i)=(r.e i ⊗ₘ u'.e i)≫_
  rw [← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    Category.id_comp,Category.comp_id,e]
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch Finset
variable {X Y:SSet.{u}} {s:Cuts X} {t:Cuts Y} {r:Rot X} {u':Rot Y}
    {w:Fam X F} {v:Fam Y F}

def Rot.extPow (r:Rot X) (u':Rot Y) (w:Fam X F) (v:Fam Y F):Fam (X⊗Y) F:=
  (r.pair u').combine (fun i=>back (fst X Y) F i (w i)) (fun i=>back (snd X Y) F i (v i))

lemma Tower.cross (A:Tower s r w) (B:Tower t u' v) (hs:Stable s r) (ht:Stable t u')
    (w0:w 0=0) (v0:v 0=0):
    Tower (join s t) (r.pair u') (r.extPow u' w v):=by
  have hf (i:ℕ):fst X Y≫r.e i=(r.pair u').e i≫fst X Y:=rfl
  have hg (i:ℕ):snd X Y≫u'.e i=(r.pair u').e i≫snd X Y:=rfl
  constructor
  · intro n f h
    rw [Rot.extPow,Rot.combine,Grid.conv,map_sum]
    apply sum_eq_zero
    intro i _
    rcases (join_mem _).mp h with ⟨g,a,rfl⟩|⟨g,a,rfl⟩
    · apply Rot.piece_left_zero
      intro j
      have z:=hs (A.rel i) j g a
      exact (show _=back (fst X Y) F _ (back g F _ (r.t j (w i))) from rfl).trans
        (by rw [z,map_zero])
    apply Rot.piece_right_zero
    intro j
    have z:=ht (B.rel (n-i)) j g a
    exact (show _=back (snd X Y) F _ (back g F _ (u'.t j (v (n-i)))) from rfl).trans
      (by rw [z,map_zero])
  intro n
  unfold Rot.extPow
  apply Rot.combine_diff
  · intro i; rw [← back_cob,A.diff,op_map _ hf]
  · intro i; rw [← back_cob,B.diff,op_map _ hg]
  · rw [w0,map_zero]
  · rw [v0,map_zero]

lemma Rot.ext_top {d:ℕ} {a:Co X F d} {b:Co Y F d} (r:Rot X) (u':Rot Y)
    (A:Starts w a) (B:Starts v b) (hd:d%2=0):
    r.extPow u' w v (d+d)=box (d+d) a b:=by
  rw [extPow,combine,Grid.conv,sum_eq_single d]
  · rw [Nat.add_sub_cancel_left,A.head,B.head,piece,Grid.mix,if_pos hd,rect,t_zero,t_zero];rfl
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with l|l
    · rw [B.high _ (by omega),map_zero,piece]
      unfold rect; simp only [map_zero,mul_zR,Grid.mix_zero]
    rw [A.high _ l,map_zero,piece]
    unfold rect; simp only [map_zero,mul_zL,Grid.mix_zero]
  · simp
end Smash
namespace Smash
open Raw SSet Patch Finset
variable {X Y:SSet.{u}} {p q n d:ℕ} {a:Co X F d}

lemma mul_cyc {x:Co X F p} {y:Co X F q} (h:p+q=n)
    (hx:cob X F p x=0) (hy:cob X F q y=0):cob X F n (mul n x y)=0:=by
  rw [mul_bd h,hx,hy,mul_zL,mul_zR,smul_zero,add_zero]

lemma pwr_cyc (h:cob _ F _ a=0) (n:ℕ):cob _ F _ (pwr a n)=0:=by
  induction n with
  | zero=>exact const_closed 1
  | succ n ih=>exact mul_cyc rfl ih h

lemma pwr_live (h:Periodic a) (n:ℕ):pwr a n ∉ bounds _ F _:=by
  induction n with
  | zero =>
    intro g
    exact one_ne_zero (congrFun ((bound0 _).mp g) h.conn.1.some:(1:F)=0)
  | succ n ih =>
    intro g
    exact ih (h.inj _ _ rfl _ (pwr_cyc h.closed n) g)

lemma pwr_map (f:Y ⟶ X) (a:Co X F d) (n:ℕ):
    back f F _ (pwr a n)=pwr (back f F d a) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>erw [pwr,pwr,mul_back,ih];rfl

lemma pwr_scale (c:F) (a:Co X F d) (n:ℕ):
    pwr (c•a) n=c^n•pwr a n:=by
  induction n with
  | zero=>rw [pow_zero,one_smul];rfl
  | succ n ih=>rw [pwr,pwr,ih,mul_sL,mul_sR,smul_smul,pow_succ]

lemma pwr_add (a:Co X F d) (i j:ℕ):
    mul (d*(i+j)) (pwr a i) (pwr a j)=pwr a (i+j):=by
  induction j with
  | zero=>exact mul_oneR _
  | succ j ih =>
    erw [pwr,pwr,← mul_assoc' (show d*i+d*j=d*(i+j) by rw [Nat.mul_add]) rfl rfl,ih];rfl

lemma pwr_pair (a:Co X F 2) (n i j:ℕ) (e:i+j=2*n):
    mul (4*n) (pwr a i) (pwr a j)=pwr (mul 4 a a) n:=by
  induction n generalizing i j with
  | zero =>
    obtain rfl:i=0:=by omega
    obtain rfl:j=0:=by omega
    exact mul_oneL _
  | succ n ih =>
    have g:mul (4*(n+1)) (pwr a i) (pwr a j) =
        mul (4*(n+1)) (pwr a (2*n)) (pwr a 2):=by
      suffices t:∀ k, k=2*n+2 → ∀ i j, i+j=k →
          mul (2*k) (pwr a i) (pwr a j)=mul (2*k) (pwr a (2*n)) (pwr a 2) by
        have w:∀ m, m=2*(2*n+2) →
            mul m (pwr a i) (pwr a j)=mul m (pwr a (2*n)) (pwr a 2):=by
          rintro m rfl
          exact t _ rfl i j (by omega)
        exact w _ (by omega)
      rintro k rfl i j h
      rw [pwr_add a (2*n) 2]
      rw [← h,pwr_add]
    have u:pwr a 2=mul 4 a a:=by
      have v:pwr a 1=a:=mul_oneL _
      rw [pwr,v]
    have v:mul (4*n) (pwr a (2*n)) (pwr a 0)=pwr (mul 4 a a) n:=ih _ _ rfl
    have q:mul (4*(n+1)) (pwr a (2*n)) (mul 4 a a) =
        mul (4*(n+1)) (mul (4*n) (pwr a (2*n)) (pwr a 0)) (mul 4 a a):=by
      erw [mul_assoc' (show 2*(2*n)+2*0=4*n by omega) (show 2*0+4=4 by omega) rfl]
      rw [show mul 4 (pwr a 0) (mul 4 a a)=mul 4 a a from mul_oneL _];rfl
    rw [g,u,q,v,pwr];rfl

lemma pwr_sq (a:Co X F 2) (n:ℕ):
    pwr (mul 4 a a) n=mul (4*n) (pwr a n) (pwr a n):=
  (pwr_pair a n n n (by omega)).symm
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch
variable {X Y Z:SSet.{u}} {o:X _⦋0⦌} {p:Y _⦋0⦌} {q:Z _⦋0⦌}

lemma spin_perm (o:X _⦋0⦌):Permutes (vanish o 17) (spin X):=by
  intro i f hf
  obtain ⟨j,rfl⟩:=(mem_vanish o _).mp hf
  exact ⟨_,(mem_vanish o _).mpr ⟨_,rfl⟩,spin_erase o i j⟩

lemma finite_pow (fin:∀ n, Finite (X _⦋n⦌)) (k n:ℕ):
    Finite ((PowS X k) _⦋n⦌):=by
  have:=fin n
  change Finite (Fin k → X _⦋n⦌)
  infer_instance

def zipMap (f:X⊗Y ⟶ Z):PowS X 17⊗PowS Y 17 ⟶ PowS Z 17 where
  app m:=↾(fun a i=>f.app m (a.1 i,a.2 i))
  naturality m n g:=by
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    let z:(X⊗Y).obj m:=(a.1 i,a.2 i)
    exact ConcreteCategory.congr_hom (f.naturality g) z

lemma zip_spin (f:X⊗Y ⟶ Z) (i:ℕ):
    zipMap f≫(spin Z).e i=((spin X).pair (spin Y)).e i≫zipMap f:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro a;rfl

lemma zip_left (f:X⊗Y ⟶ Z) (e:SSet.const (X:=X) o ▷ Y≫f=SSet.const q)
    (i:Fin 17):
    erase o i ▷ PowS Y 17≫zipMap f=zipMap f≫erase q i:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro a
  funext j
  change f.app m (((erase o i).app m a.1) j,a.2 j) =
    ((erase q i).app m ((zipMap f).app m a)) j
  rw [erase_val,erase_val]
  split
  · let z:(X⊗Y).obj m:=(a.1 j,a.2 j)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) z
  rfl

lemma zip_right (f:X⊗Y ⟶ Z) (e:X ◁ SSet.const (X:=Y) p≫f=SSet.const q)
    (i:Fin 17):
    PowS X 17 ◁ erase p i≫zipMap f=zipMap f≫erase q i:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro a
  funext j
  change f.app m (a.1 j,((erase p i).app m a.2) j) =
    ((erase q i).app m ((zipMap f).app m a)) j
  rw [erase_val,erase_val]
  split
  · let z:(X⊗Y).obj m:=(a.1 j,a.2 j)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) z
  rfl

lemma Tower.zip {w:Fam (PowS Z 17) F} (h:Tower (vanish q 17) (spin Z) w)
    (f:X⊗Y ⟶ Z) (l:SSet.const (X:=X) o ▷ Y≫f=SSet.const q)
    (r:X ◁ SSet.const (X:=Y) p≫f=SSet.const q):
    Tower (join (vanish o 17) (vanish p 17)) ((spin X).pair (spin Y))
      (fun i=>back (zipMap f) F i (w i)):=by
  apply h.pull _ (zip_spin f)
  intro i g hg
  rcases (join_mem _).mp hg with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
  · obtain ⟨j,rfl⟩:=(mem_vanish o a).mp ha
    rw [← back_comp,zip_left f l,back_comp,h.rel i _ ((mem_vanish q _).mpr ⟨_,rfl⟩),map_zero]
  obtain ⟨j,rfl⟩:=(mem_vanish p a).mp ha
  rw [← back_comp,zip_right f r,back_comp,h.rel i _ ((mem_vanish q _).mpr ⟨_,rfl⟩),map_zero]
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch
variable {X Y:SSet.{u}}

def squareForm (x:forms X F 2 true):forms X F 4 true:=
  ⟨mul 4 x.val x.val,norm_prod _ _ (form_normal x) (form_normal x),
    LinearMap.mem_ker.mpr (mul_cyc rfl (form_closed x) (form_closed x))⟩

def pairing:forms (EM.{u} 2⊗EM 2) F 4 true:=
  ⟨box 4 (root 2) (root 2),
    norm_prod _ _ (norm_back (fst _ _) (root_seed 0).norm)
      (norm_back (snd _ _) (root_seed 0).norm),
    LinearMap.mem_ker.mpr (box_closed rfl (root_seed 0).gen.closed (root_seed 0).gen.closed)⟩

def pairMap:=classify pairing.{u}

lemma toEM_ext (f g:X ⟶ EM 4) (h:back f F 4 (root 4)=back g F 4 (root 4)):
    f=g:=represent.injective (Subtype.ext h)

lemma const_root (X:SSet.{u}):
    back (SSet.const (X:=X) (unitPt 4)) F 4 (root 4)=0:=by
  let g:X ⟶ EM 4:=SSet.const (unitPt 4)
  have e:g≫SSet.const (unitPt 4)=g:=rfl
  change back g F 4 (root 4)=0
  rw [← e,back_comp,(root_seed 2).rel _ (List.mem_singleton_self _),map_zero]

lemma pair_left:(SSet.const (X:=EM.{u} 2) (unitPt 2)) ▷ EM 2≫pairMap =
    SSet.const (unitPt 4):=by
  apply toEM_ext
  rw [const_root,back_comp,pairMap,root_pull]
  change back _ F 4 (box 4 (root 2) (root 2))=0
  rw [box_natural,(root_seed 0).rel _ (List.mem_singleton_self _),box,map_zero,mul_zL]

lemma pair_right:EM.{u} 2 ◁ (SSet.const (X:=EM 2) (unitPt 2))≫pairMap =
    SSet.const (unitPt 4):=by
  apply toEM_ext
  rw [const_root,back_comp,pairMap,root_pull]
  change back _ F 4 (box 4 (root 2) (root 2))=0
  have e:back (EM.{u} 2 ◁ SSet.const (X:=EM 2) (unitPt 2)) F 4 (box 4 (root 2) (root 2)) =
      box 4 (root 2) (back (SSet.const (X:=EM 2) (unitPt 2)) F 2 (root 2)):=by
    rw [box,mul_back];rfl
  rw [e,(root_seed 0).rel _ (List.mem_singleton_self _),box,map_zero,mul_zR]

def both (x:forms X F 2 true):X ⟶ EM 2⊗EM 2:=
  CartesianMonoidalCategory.lift (classify x) (classify x)

def twice (x:forms X F 2 true):X ⟶ PowS (EM 2) 17⊗PowS (EM 2) 17:=
  both x≫(diagonal _ 17 ⊗ₘ diagonal _ 17)

lemma pairing_sq (x:forms X F 2 true):both x≫pairMap=classify (squareForm x):=by
  rw [pairMap,← classify_natural]
  apply congrArg classify
  apply Subtype.ext
  change back (both x) F 4 (box 4 (root 2) (root 2))=mul 4 x.val x.val
  rw [box,mul_back,← root_pull x]
  rfl

lemma twice_zip (x:forms X F 2 true):
    twice x≫zipMap pairMap=classify (squareForm x)≫diagonal _ 17:=by
  rw [← pairing_sq]
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro a;rfl

lemma twice_fix (x:forms X F 2 true) (i:ℕ):
    twice x≫((spin _).pair (spin _)).e i=twice x:=by
  apply NatTrans.ext;funext m;apply ConcreteCategory.hom_ext;intro a;rfl
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch
variable {X Y:SSet.{u}} {d:ℕ} {s:Cuts X} {a b:Co X F d}

lemma by_rank (h:Bottom s a) (hr:Rel s b) (hb:cob X F d b=0)
    (f:Y ⟶ X) (e:back f F d b=back f F d a) (hl:back f F d a ∉ bounds _ F _):
    b - a∈bounds X F d:=by
  obtain ⟨c,hc⟩:=h.hold hr hb
  have g:=bound_back f hc
  rw [map_sub,e,back_scale] at g
  have u:1-c=0:=scalar_vanish hl (by rw [sub_smul,one_smul];exact g)
  rwa [← sub_eq_zero.mp u,one_smul] at hc

lemma zero_of_rel {o:X _⦋0⦌} (ho:Subsingleton (X _⦋0⦌))
    {x:Co (PowS X 17) F 0} (h:Rel (vanish o 17) x):x=0:=by
  funext a
  have he:a=(erase o (0:Fin 17)).app _ a:=funext fun _=>ho.elim _ _
  exact (congrArg x he).trans (congrFun (h _ ((mem_vanish o _).mpr ⟨0,rfl⟩)) a)
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch Finset
variable {X:SSet.{u}}

def heads:=outer (root.{u} 2) 17
def doubleHead:=box 68 heads.{u} heads.{u}

lemma top_pull (x:forms X F 2 true):
    back (twice x) F 68 doubleHead=pwr (mul 4 x.val x.val) 17:=by
  rw [doubleHead,box,mul_back,pwr_sq]
  have e:back (classify x) F 34 (back (diagonal (EM 2) 17) F 34 heads)=pwr x.val 17:=by
    unfold heads
    erw [outer_diag (root 2) 17,pwr_map _ (root 2) 17,root_pull]
  rw [← e]
  rfl

lemma pulled_live (x:forms X F 2 true) (hp:Periodic x.val):
    back (twice x) F 68 doubleHead ∉ bounds X F 68:=by
  rw [top_pull,pwr_sq]
  have e:mul 68 (pwr x.val 17) (pwr x.val 17)=pwr x.val 34:=pwr_add _ 17 17
  rw [e]
  exact pwr_live hp 34

lemma twice_eval (B:Act.{u} 4) (x:forms X F 2 true) (i:ℕ):
    back (twice x) F i (back (zipMap pairMap) F i (B.w i))=B.ev (squareForm x) i:=by
  rw [← back_comp,twice_zip];rfl

def sqTerms (A:Act.{u} 2) (x:forms X F 2 true) (n i j:ℕ):=
  if i%2=0 ∨ j%2=0 then mul n (A.ev x i) (A.ev x j) else 0

lemma twice_cross (A:Act.{u} 2) (x:forms X F 2 true) (n:ℕ):
    back (twice x) F n ((spin (EM 2)).extPow (spin _) A.w A.w n) =
      Grid.conv n (sqTerms A x n):=by
  rw [Rot.extPow,Rot.combine,Grid.conv_map]
  apply Grid.conv_eq
  intro i j _
  rw [Rot.piece_fixed _ _ (twice_fix x)]
  rfl

set_option maxRecDepth 4000 in
lemma cartan (A:Act.{u} 2) (B:Act.{u} 4) (x:forms X F 2 true) (hp:Periodic x.val)
    (n:ℕ) (hn:n ≤ 68):
    B.ev (squareForm x) n - Grid.conv n (sqTerms A x n)∈bounds X F n:=by
  have J:=B.lift.zip pairMap pair_left pair_right
  have v:=(spin_perm (unitPt.{u} 2)).pair (spin_perm (unitPt 2))
  have G:=join_good (good_vanish (unitPt.{u} 2) 17) (good_vanish (unitPt 2) 17)
  have S:=root_seed.{u} 0
  have H:Bottom (join (vanish (unitPt 2) 17) (vanish (unitPt 2) 17)) doubleHead.{u}:=
    (S.pow 17).prod (S.pow 17) (finite_pow S.fin 17)
  have h0:=zero_of_rel (em_small _ _ (by decide)) (A.lift.rel 0)
  have C:=A.lift.cross A.lift (spin_stable _) (spin_stable _) h0 h0
  have e:(spin (EM 2)).extPow (spin _) A.w A.w 68=doubleHead:=
    Rot.ext_top _ _ A.start A.start (by decide)
  have t:back (zipMap pairMap) F 68 (B.w 68) - doubleHead∈bounds _ F 68:=by
    refine by_rank H (J.rel _) (back_closed _ ?_) (twice x) ?_ (pulled_live x hp)
    · rw [B.lift.diff,B.start.high _ (by decide),map_zero]
    rw [twice_eval,top_pull]
    exact B.top (squareForm x)
  rw [← twice_eval,← twice_cross]
  exact Tower.compare H v.stable G J C (by rw [e];exact t) _ (twice_fix x) hn
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch Finset
variable {X:SSet.{u}} {x:forms X F 2 true} {n d:ℕ}

lemma cyc_power_span {a:Co X F d} (hp:Periodic a) (k:ℕ) (z:Co X F (d*k))
    (h:cob _ F _ z=0):∃ c:F, c•pwr a k - z∈bounds _ F _:=by
  induction k with
  | zero =>
    obtain ⟨c,e⟩:=hp.conn.2 z h
    refine ⟨c,(bound0 _).mpr (sub_eq_zero.mpr ?_)⟩
    rw [e]
    funext s
    exact mul_one c
  | succ k ih =>
    obtain ⟨t,ht,g⟩:=hp.onto (d*k) (d*(k+1)) rfl z h
    obtain ⟨c,hc⟩:=ih t ht
    have q:=bound_mulL (show d*k+d=d*(k+1) from rfl) hc hp.closed
    rw [mul_subL,mul_sL] at q
    have u:=Submodule.add_mem _ q g
    rw [sub_add_sub_cancel] at u
    exact ⟨c,u⟩

lemma eigen_bound (hp:Periodic x.val) (f:X ⟶ X) (he:res f x=scaleForm 3 x)
    (k:ℕ) (hk:(3:F)^k≠3) (z:Co X F (2*k)) (h:cob _ F _ z=0)
    (e:back f F _ z - (3:F)•z∈bounds _ F _):z∈bounds _ F _:=by
  obtain ⟨c,hc⟩:=cyc_power_span hp k z h
  have g:=bound_back f hc
  have hf:back f F 2 x.val=(3:F)•x.val:=congrArg Subtype.val he
  rw [map_sub,back_scale,pwr_map,hf,pwr_scale,smul_comm] at g
  have q:=Submodule.sub_mem _ (Submodule.add_mem _ g e)
    (Submodule.smul_mem _ ((3:F)^k) hc)
  rw [sub_add_sub_cancel,smul_sub,sub_sub_sub_cancel_left,← sub_smul] at q
  by_contra hn
  exact hk (sub_eq_zero.mp (scalar_vanish hn q))

lemma ev_kill (A:Act.{u} 2) (hp:Periodic x.val) (f:X ⟶ X)
    (he:res f x=scaleForm 3 x) (hn:n ≤ 34) (ev:n%2=0) (h₁:n≠2) (h₂:n≠34):
    A.ev x n∈bounds _ F n:=by
  obtain ⟨k,rfl⟩:∃ k, n=2*k:=⟨n/2,by omega⟩
  have hk:(3:F)^k≠3:=by
    have g:∀ i:Fin 18, i.val≠1 → i.val≠17 → (3:F)^i.val≠3:=by decide
    exact g ⟨k,by omega⟩ (by simp;omega) (by simp;omega)
  apply eigen_bound hp f he k hk _ (A.closed _ _)
  rw [← A.natural,he]
  exact A.homogeneous (by decide) x 3 hn
end Smash
namespace Smash
open Raw SSet MonoidalCategory CartesianMonoidalCategory Patch Finset
variable {X:SSet.{u}} {x:forms X F 2 true} {A:Act.{u} 2} {c:F}

lemma sq_value (h:A.diag 2=c•root 2) (x:forms X F 2 true):
    sqTerms A x 36 2 34=c•pwr x.val 18∧sqTerms A x 36 34 2=c•pwr x.val 18:=by
  have t:A.ev x 2=c•x.val:=by rw [Act.ev,h,back_scale,root_pull]
  have u:A.ev x 34=pwr x.val 17:=A.top x
  have g:pwr x.val 1=x.val:=mul_oneL _
  constructor
  · rw [sqTerms,if_pos (by decide),t,u,mul_sL]
    have e:=pwr_add x.val 1 17
    rw [g] at e
    exact congrArg (c•·) e
  rw [sqTerms,if_pos (by decide),u,t,mul_sR]
  have e:=pwr_add x.val 17 1
  rw [g] at e
  exact congrArg (c•·) e

lemma sq_zero (A:Act.{u} 2) (hp:Periodic x.val) (f:X ⟶ X)
    (he:res f x=scaleForm 3 x) (i j:ℕ) (e:i+j=36) (h:i≠2) (l:i≠34):
    sqTerms A x 36 i j∈bounds X F 36:=by
  unfold sqTerms
  split
  · rename_i w
    by_cases hi:i ≤ 34
    · exact bound_mulL e (ev_kill A hp f he hi (by omega) h l) (A.closed x j)
    have hz:A.ev x i=0:=by
      rw [Act.ev,Act.diag,A.start.high i (by omega),map_zero,map_zero]
    rw [hz,mul_zL];exact Submodule.zero_mem _
  exact Submodule.zero_mem _

lemma square_formula (B:Act.{u} 4) (h:A.diag 2=c•root 2)
    (hp:Periodic x.val) (f:X ⟶ X) (he:res f x=scaleForm 3 x):
    B.ev (squareForm x) 36 - (2*c)•pwr (squareForm x).val 9∈bounds X F 36:=by
  have u:=sq_value h x
  let z:=c•pwr x.val 18
  have g (i:ℕ) (hi:i∈range 37):sqTerms A x 36 i (36-i) -
      ((if i=2 then z else 0) + (if i=34 then z else 0))∈bounds X F 36:=by
    by_cases a:i=2
    · subst i
      rw [if_pos rfl,if_neg (by decide),add_zero,show 36-2=34 by decide,u.1]
      change z - z∈_
      rw [sub_self];exact Submodule.zero_mem _
    by_cases b:i=34
    · subst i
      rw [if_pos rfl,if_neg (by decide),zero_add,show 36-34=2 by decide,u.2]
      change z - z∈_
      rw [sub_self];exact Submodule.zero_mem _
    rw [if_neg a,if_neg b,add_zero,sub_zero]
    rw [mem_range] at hi
    exact sq_zero A hp f he _ _ (by omega) a b
  have e:=Submodule.sum_mem (bounds X F 36) g
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    if_pos (by decide),if_pos (by decide)] at e
  have s:=Submodule.add_mem _ (cartan A B x hp 36 (by decide)) e
  change B.ev (squareForm x) 36 - Grid.conv 36 (sqTerms A x 36) +
    (Grid.conv 36 (sqTerms A x 36) - (z+z))∈bounds X F 36 at s
  rw [sub_add_sub_cancel] at s
  have eq:pwr (squareForm x).val 9=pwr x.val 18:=by
    change pwr (mul 4 x.val x.val) 9=_
    rw [pwr_sq]
    exact pwr_add _ 9 9
  rw [eq,two_mul,add_smul]
  exact s
end Smash
namespace Smash
open Raw SSet Patch
variable {X Y:SSet.{u}} {A:Act.{u} 4} {c m:F}
    {x y:forms X F 4 true} {z:forms Y F 4 true} {d:ℕ}

lemma pwr_bound {a b:Co X F d} (ha:cob _ F _ a=0) (hb:cob _ F _ b=0)
    (e:a - b∈bounds X F d) (n:ℕ):
    pwr a n - pwr b n∈bounds X F (d*n):=by
  induction n with
  | zero=>rw [pwr,pwr,sub_self];exact Submodule.zero_mem _
  | succ n ih =>
    have h:=Submodule.add_mem _ (bound_mulL rfl ih ha) (bound_mulR rfl (pwr_cyc hb n) e)
    rw [mul_subL,mul_subR,sub_add_sub_cancel] at h
    exact h

def Valid (A:Act.{u} 4) (x:forms X F 4 true) (c:F):=
  A.ev x 36 - c•pwr x.val 9∈bounds X F 36

lemma Valid.pull (h:Valid A z c) (f:X ⟶ Y):Valid A (res f z) c:=by
  have e:=bound_back f h
  rw [map_sub,back_scale,pwr_map f z.val 9,← A.natural] at e
  exact e

lemma Valid.up {f:X ⟶ Y} (h:Valid A (res f z) c)
    (hf:∀ a:Co Y F 36, cob _ F _ a=0 → back f F 36 a∈bounds X F 36 →
      a∈bounds Y F 36):Valid A z c:=by
  apply hf
  · rw [map_sub,A.closed,field_scalar,pwr_cyc (form_closed z) 9,smul_zero,sub_zero]
  rw [map_sub,back_scale,pwr_map f z.val 9,← A.natural]
  exact h

lemma Valid.adjust (h:Valid A x c) (e:y.val - x.val∈bounds X F 4):
    Valid A y c:=by
  have g:=Submodule.sub_mem _ (Submodule.add_mem _ (A.exact_ev e 36) h)
    (Submodule.smul_mem _ c (pwr_bound (form_closed y) (form_closed x) e 9))
  rw [sub_add_sub_cancel,smul_sub,sub_sub_sub_cancel_right] at g
  exact g

lemma Valid.scale (h:Valid A x c) (m b:F) (hm:m*c=b*m^9):
    Valid A (scaleForm m x) b:=by
  have g:=Submodule.add_mem _ (A.homogeneous (by decide) x m (n:=36) (by decide))
    (Submodule.smul_mem _ m h)
  rw [smul_sub,sub_add_sub_cancel,smul_smul,hm,← smul_smul,← pwr_scale] at g
  exact g

lemma Valid.unique (h:Valid A x c) (g:Valid A x m) (hp:Periodic x.val):c=m:=by
  have u:=Submodule.sub_mem _ g h
  rw [sub_sub_sub_cancel_left,← sub_smul] at u
  exact sub_eq_zero.mp (scalar_vanish (pwr_live hp 9) u)
end Smash
namespace Patch
open Raw Model Smash SSet
variable {Z W:SSet.{u}} {z:Co Z L 4} {w:Co W L 4} {a:Act.{u} 2} {c:F}

def classF (hz:Standard z):forms Z F 4 true:=
  convertForm rho.toAddMonoidHom (⟨z,hz.norm,LinearMap.mem_ker.mpr hz.closed⟩:forms Z L 4 true)

def qForm {R:Type} [CommRing R] (f:R →+* F):forms (QuotK.{u} R) F 4 true:=
  convertForm f.toAddMonoidHom (recover (squareMap R))

def start2 {R:Type} [CommRing R] (f:R →+* F):forms (K₂.{u} R) F 2 true:=
  convertForm f.toAddMonoidHom (recover (𝟙 _))

set_option maxRecDepth 4000 in
lemma eval_q (b:Act.{u} 4) (h:a.diag 2=c•root 2) (S:Allowed)
    (f:loc S →+* F):Valid b (qForm f) (2*c):=by
  refine Valid.up (z:=qForm f) (f:=quotientMap (loc S)) ?_ (fun y _=>even_bound (A:=loc S) (n:=36) two_17 y)
  rw [show res (quotientMap.{u} (loc S)) (qForm f)=Smash.squareForm (start2 f) from
    Subtype.ext (qClass_pull f)]
  let g:loc S →+ loc S:=(3:ℤ)•AddMonoidHom.id _
  apply square_formula b h ((denominator S).periodic f) (changeRep g 2 true)
  apply Subtype.ext
  funext t
  change f ((3:ℤ)•read (𝟙 (K₂ (loc S))) t)=(3:F) * f (read (𝟙 (K₂ (loc S))) t)
  rw [map_zsmul,zsmul_eq_mul,Int.cast_ofNat]

lemma eval_x (b:Act.{u} 4) (h:a.diag 2=c•root 2):
    Valid b (classF std_X) (2*c):=eval_q b h dyad rho

lemma eval_y (b:Act.{u} 4) (h:a.diag 2=c•root 2):
    Valid b (classF std_Y) (-(2*c)):=by
  let g:B →+* F:=reduce live_focus
  have e:=((eval_q b h focus g).pull r).scale 3 (-(2*c))
    (by rw [show (3:F)^9=-3 by decide,neg_mul_neg,mul_comm])
  apply e.adjust
  change image y rho - (3:F)•back r F 4 (qClass g)∈_
  rw [unique (live_dyad two_17) rho (g.comp intoB)]
  exact right_residue g

lemma lift_eval {b:Act.{u} 4} (hz:Standard z) (E:Lifted z)
    (h:Valid b (classF hz) c):Valid b (classF E.std) c:=by
  apply Valid.up (f:=E.arrow) _ ((iso_high E.high_arrow F).1 _)
  have v:res E.arrow (classF E.std)=classF hz:=Subtype.ext
    (congrArg (changeCoeff rho.toAddMonoidHom Z 4) E.restrict)
  rw [v]
  exact h

lemma mismatch [Unique (Z _⦋0⦌)] [Unique (W _⦋0⦌)]
    (rz:Reduced Z) (rw':Reduced W) (hz:Standard z) (hw:Standard w)
    {b:Act.{u} 4} (hx:Valid b (classF hz) c) (hy:Valid b (classF hw) (-c))
    (hc:c≠0) (H:HomotopyEquivalent Z W):False:=by
  obtain ⟨f,k,hk,e⟩:=h_neces rz rw' hz hw H
  have t:=(hy.pull f).adjust (y:=scaleForm k (classF hz)) e
  have g:=hx.scale k c (by rw [show k^9=k from by rw [pow_succ,hk,one_mul],mul_comm])
  have kn:k≠0:=by
    intro hh
    rw [hh,zero_pow (by decide)] at hk
    exact zero_ne_one hk
  have p:Periodic (classF hz).val:=hz.odd 17 (by decide) rho
  have u:=g.unique t (p.scale kn)
  apply mul_ne_zero two_17 hc
  rw [two_mul,← eq_neg_iff_add_eq_zero];exact u
end Patch
namespace Patch
open Raw Smash

abbrev uniquePt {Z:SSet.{u}} (h:Reduced Z):Unique (Z _⦋0⦌):=by
  let a:=h 0 (by decide)
  exact ⟨⟨a.choose⟩,fun b=>(a.choose_spec b).symm⟩

lemma counter:¬ (∀ (X Y:SSet.{u}), [Unique (X _⦋0⦌)] → [Unique (Y _⦋0⦌)] →
      X.KanComplex → Y.KanComplex →
        (HomotopyEquivalent X Y ↔
          ∃ C D:ConnectedCoalgebra.{u},
            IsIntegralChains X C∧IsIntegralChains Y D∧Relation.EqvGen omegaStep C D)):=by
  intro H
  let P:=source.{u}
  let Q:=target.{u}
  let:=uniquePt P.reduced
  let:=uniquePt Q.reduced
  have h:=(H P.obj Q.obj P.kan Q.kan).mpr
    (Twist.endpoints P.reduced Q.reduced P.kan Q.kan P.std Q.std)
  obtain ⟨a⟩:=has_act.{u} 2 (by decide) (by decide)
  obtain ⟨b⟩:=has_act.{u} 4 (by decide) (by decide)
  obtain ⟨c,hc,e⟩:=detected_scalar a
  exact mismatch P.reduced Q.reduced P.std Q.std (lift_eval std_X P (eval_x b e))
    (lift_eval std_Y Q (eval_y b e)) (mul_ne_zero two_17 hc) h
end Patch
end IntCobar
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_05362.main) :=
  IntCobar.Patch.counter
