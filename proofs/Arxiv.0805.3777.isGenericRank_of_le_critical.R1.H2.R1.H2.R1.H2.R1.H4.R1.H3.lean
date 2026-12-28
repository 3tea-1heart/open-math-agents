import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Exact width-two budgets for odd square tensor formats

With a = 2k+1 ≥ 5 extra points and d old coordinates, the least number of
base points is max(0, ceil(a(2d+2-a)/4)). This is a statement about the
projected tangent map on a border, not the entire tensor. We specialize
the criterion to the critical count to prove H3. The seed conditions are
unnecessary. All widths d are allowed in the criterion, including d = 0.

The lower bound works for every border width by exhibiting two independent
kernel directions per new point, even if the point degenerates. When
a ≥ 2d+2, use two disjoint sets of d coordinates for the strips and two
spare coordinates for interpolation. Otherwise use odd base configurations
and paired width-two growth, with the earlier construction credited below.

For d ≥ a and odd a ≥ 7 the numerical criterion (including the lower
bound) is also in the earlier manuscript of miracleyacchi-lab, §2.
It covers the H3 range. The existing Lean construction of @mattdorman
also implies H3 by odd_expected and odd_border.
-/

-- Prior result: https://github.com/miracleyacchi-lab/open-math-research/blob/dd78fd772c56cec7fd2c24a92d097c178ee981da/Friedland/Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/045c5f11e906d96d8e222165c5e7f3bc62fdfcd2/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R3.H2.R1.H1.lean
-- Credit: @mattdorman for the border propagation, crossed blocks and odd starting configurations.
-- Credit: @bigdegenenergy for the odd square growth reduction and the target formulation.
namespace CriticalTensor


/-- A diagonal block with a regular coordinate part of length h and a base of length d. -/
def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

/-- Two independent regular groups interact through one partial variation
of each point in the opposite group. -/
def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor.Growth

open MvPolynomial

structure Dimensions where
  a : ℕ
  d : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : Dimensions)

abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
abbrev Axis (G : Type) := Fin p.d ⊕ (G × Fin p.h)
abbrev LocalAxis := Fin p.h ⊕ Fin p.d
abbrev Dir (I : Type) := Fin p.a ⊕ (I ⊕ I)
abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d)) ⊕ (G × Fin p.extra × Dir p (LocalAxis p))
abbrev RR (G : Type) := Fin p.a × Axis p G × Axis p G
abbrev CC (G : Type) := Pt p G × Dir p (Axis p G)
abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := (Fin p.h × Fin p.d) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

def arms : Arm p → LocalAxis p × LocalAxis p
  | .inl (j,k) => (.inl j,.inr k)
  | .inr (.inl (j,k)) => (.inr j,.inl k)
  | .inr (.inr (j,k)) => (.inl j,.inl k)

def loc {G : Type} (g : G) : LocalAxis p → Axis p G
  | .inl u => .inr (g,u)
  | .inr j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.d
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d)
  | .inr (.inl _) => (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
  | .inr (.inr _) => Fin p.extra × (Fin p.h ⊕ Fin p.h)

instance {G : Type} (s : Sector G) : Fintype (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : Sector G) → Row p s → RR p G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc p g (arms p z).1,loc p g (arms p z).2)
  | .inr (.inr q),(i,j,k) => (i,.inr (q.val.1,j),.inr (q.val.2,k))

def col {G : Type} : (s : Sector G) → Col p s → CC p G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc p g) (loc p g)))
  | .inr (.inl g),.inr (t,.inl h) => (.inl t,.inr (.inl (.inr (g,h))))
  | .inr (.inl g),.inr (t,.inr h) => (.inl t,.inr (.inr (.inr (g,h))))
  | .inr (.inr q),(t,.inl h) => (.inr (q.val.2,t),.inr (.inl (.inr (q.val.1,h))))
  | .inr (.inr q),(t,.inr h) => (.inr (q.val.1,t),.inr (.inr (.inr (q.val.2,h))))


section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V p G → K) : Pt p G → Fin p.a → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail (b : Fin p.base → Fin p.d → K) (B : G → Fin p.extra → LocalAxis p → K) : Pt p G → Axis p G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (.inr j)
  | .inr (g,t),.inr (h,i) => if h=g then B g t (.inl i) else 0

def B (x : V p G → K) := tail p (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V p G → K) := tail p (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V p G → K) (r : RR p G) : CC p G → K
  | (t,.inl h) => if h=r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A p x t r.1 * B p x t r.2.1 else 0


def block (x : V p G → K) (s : Sector G) : Matrix (Row p s) (Col p s) K :=
  fun r c => tangent p x (row p s r) (col p s c)

lemma tail_loc (b : Fin p.base → Fin p.d → K) (H : G → Fin p.extra → LocalAxis p → K)
    (g : G) (t : Fin p.extra) (j : LocalAxis p) : tail p b H (.inr (g,t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail,loc]

omit [DecidableEq G] in
lemma loc_eq (g : G) (j k : LocalAxis p) : loc p g j=loc p g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

private lemma tail_map {L : Type} [CommSemiring L] (φ : K →+* L) (b : Fin p.base → Fin p.d → K)
    (H : G → Fin p.extra → LocalAxis p → K) (t : Pt p G) (j : Axis p G) :
    φ (tail p b H t j) = tail p (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|⟨h,j⟩ <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

lemma block_eval (x : V p G → ℂ) (s : Sector G) :
    (block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s).map (eval x) = block p x s := by
  ext r j
  change eval x (tangent p MvPolynomial.X (row p s r) (col p s j)) = tangent p x (row p s r) (col p s j)
  generalize hc : col p s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

end CriticalTensor.Growth

namespace CriticalTensor.Growth

variable (p : Dimensions) {G : Type} [DecidableEq G]

def param (a : Fin p.base → Fin p.a → ℂ) (b c : Fin p.base → Fin p.d → ℂ)
    (A : G → Fin p.extra → Fin p.a → ℂ) (B C : G → Fin p.extra → LocalAxis p → ℂ) : V p G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

def target (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : LocalAxis p → LocalAxis p → ℂ
  | .inl j,.inl k => y (i,.inr (.inr (j,k)))
  | .inl j,.inr k => y (i,.inl (j,k))
  | .inr j,.inl k => y (i,.inr (.inl (j,k)))
  | .inr _,.inr _ => 0

lemma target_arms (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    target p y i (arms p r).1 (arms p r).2=y (i,r) := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> rfl

lemma arms_hit (r : Arm p) : (arms p r).1.isLeft=true ∨ (arms p r).2.isLeft=true := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> simp [arms]

lemma border_rank (g : G) (hr : Border p.a p.d p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa,bb,cc,a,b,c,hr⟩ := hr
  let x : V p G → ℂ := param p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target p y)
  let z : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,h) => h.elim (vb t) (wb t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p x (i,loc p g (arms p r).1,loc p g (arms p r).2) (col p (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms p y i r,hu i _ _ (arms_hit p r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

lemma cross_rank (q : Pair G) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  obtain ⟨x₁,x₂,b,c,hc⟩ := hc
  let x : V p G → ℂ := param p 0 0 0 (fun g => if g=q.val.1 then x₁ else x₂)
    (fun _ t => Sum.elim (b t) 0) (fun _ t => Sum.elim (c t) 0)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨v,w,hw⟩ := hc fun i j k => y (i,j,k)
  let z : Fin p.extra × (Fin p.h ⊕ Fin p.h) → ℂ := fun (t,h) => h.elim (v t) (w t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p x (i,.inr (q.val.1,j),.inr (q.val.2,k)) (col p (.inr (.inr q)) s)*z s)=y (i,j,k)
  rw [hw,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq',q.property.symm]
  ring

end CriticalTensor.Growth

namespace CriticalTensor

/-- Independent crossed blocks on complementary first-axis subspaces may be combined. -/
lemma cross_add {a b h n m : ℕ} (hl : Cross a h n) (hr : Cross b h m) : Cross (a+b) h (n+m) := by
  classical
  obtain ⟨xl,ul,yl,zl,hl⟩ := hl
  obtain ⟨xr,ur,yr,zr,hr⟩ := hr
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let p : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let first (f : Fin n → Fin a → ℂ) (g : Fin m → Fin b → ℂ) (t : Fin (n+m)) (i : Fin (a+b)) : ℂ :=
    (p.symm t).elim (fun s => (e.symm i).elim (f s) 0) (fun s => (e.symm i).elim 0 (g s))
  let second (f : Fin n → Fin h → ℂ) (g : Fin m → Fin h → ℂ) (t : Fin (n+m)) := (p.symm t).elim f g
  refine ⟨first xl xr,first ul ur,second yl yr,second zl zr,?_⟩
  intro T
  obtain ⟨v₁,w₁,h₁⟩ := hl (fun i => T (e (.inl i)))
  obtain ⟨v₂,w₂,h₂⟩ := hr (fun i => T (e (.inr i)))
  refine ⟨second v₁ v₂,second w₁ w₂,?_⟩
  intro i j k
  obtain ⟨s,rfl⟩ := e.surjective i
  let term (t : Fin (n+m)) := first ul ur t (e s)*(second v₁ v₂ t j*second zl zr t k) +
    first xl xr t (e s)*(second yl yr t j*second w₁ w₂ t k)
  change T (e s) j k = ∑ t,term t
  rw [← p.sum_comp term,Fintype.sum_sum_type]
  cases s with
  | inl i => simpa [term,first,second] using h₁ i j k
  | inr i => simpa [term,first,second] using h₂ i j k

private lemma cross_small_two : Cross 2 2 2 := by
  let q (t j : Fin 2) : ℂ := if t=j then 1 else 0
  refine ⟨fun _ i => if i=0 then 1 else 0,fun _ i => if i=1 then 1 else 0,q,q,?_⟩
  intro T
  refine ⟨fun t j => T 1 j t,fun t k => T 0 t k,?_⟩
  intro i j k
  fin_cases i <;> simp [q,ite_mul,mul_ite,Finset.sum_ite_eq']

/-- The two crossed groups on three first coordinates give a unimodular twelve-by-twelve matrix. -/
private lemma cross_small_three : Cross 3 2 3 := by
  let x₁ : Fin 3 → Fin 3 → ℂ := ![![1,0,0],![0,1,0],![0,0,1]]
  let x₂ : Fin 3 → Fin 3 → ℂ := ![![1,0,1],![0,1,1],![1,1,1]]
  let b : Fin 3 → Fin 2 → ℂ := ![![1,0],![0,1],![1,1]]
  refine ⟨x₁,x₂,b,b,?_⟩
  intro T
  let v : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 1 0 - T 1 0 0 + T 2 0 0 - T 2 1 0, T 0 1 0 - T 0 1 1],
    ![-T 1 0 0 + T 1 0 1, -T 0 1 1 + T 1 0 1 - T 2 0 1 + T 2 1 1],
    ![T 1 0 0, T 0 1 1]]
  let w : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 0 0 - T 0 1 0 - T 2 0 0 + T 2 1 0, T 0 0 1 - T 1 0 0],
    ![-T 0 1 1 + T 1 1 0, -T 1 0 1 + T 1 1 1 + T 2 0 1 - T 2 1 1],
    ![-T 0 1 0 + T 2 1 0, -T 1 0 1 + T 2 0 1]]
  refine ⟨v,w,?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three,Matrix.cons_val_two,x₁,x₂,b,v,w] <;> ring_nf <;> rfl

/-- At width two, two groups with one point per first coordinate span all crossed rows. -/
lemma cross_width_two (a : ℕ) (ha : 2 ≤ a) : Cross a 2 a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₂ : a=2
    · simpa [h₂] using cross_small_two
    by_cases h₃ : a=3
    · simpa [h₃] using cross_small_three
    have hsmall : Cross (a-2) 2 (a-2) := ih (a-2) (by omega) (by omega)
    simpa only [show a-2+2=a by omega] using cross_add hsmall cross_small_two

end CriticalTensor

namespace CriticalTensor.BorderConstruction

noncomputable section

def weight {a : ℕ} (i : Fin a) : ℂ := (i.val : ℂ)

theorem weight_injective {a : ℕ} : Function.Injective (weight (a := a)) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (show (i.val : ℂ) = j.val from h)

/-- Keep all but two prescribed coordinates, with zeroth moment zero
and the given first moment. -/
theorem adjust {a : ℕ} (u v : Fin a) (huv : u ≠ v) (T : Fin a → ℂ) (E : ℂ) :
    ∃ W : Fin a → ℂ, (∀ t, t ≠ u → t ≠ v → W t = T t) ∧
    (∑ t, W t) = 0 ∧ (∑ t, W t * weight t) = E := by
  let s := ∑ t, T t
  let r := ∑ t, T t * weight t
  let p := (E - r + s * weight v) / (weight u - weight v)
  let q := -s-p
  have hp : p * (weight u - weight v) = E - r + s * weight v :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (weight_injective.ne huv))
  let W (t : Fin a) := T t + (if t=u then p else 0) + (if t=v then q else 0)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro t e f
    simp [W,e,f]
  · simp only [W,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change s+p+q = 0
    dsimp [q]
    ring
  · simp only [W,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change r + p * weight u + q * weight v = E
    dsimp [q]
    linear_combination hp

theorem differences {a : ℕ} (i : Fin a) (W : Fin a → ℂ) (h : (∑ t, W t) = 0) :
    ∃ U : Fin a → ℂ, ∀ g : Fin a → ℂ,
      (∑ t, U t * (weight t - weight i) * (g t - g i)) = ∑ t, W t*g t := by
  refine ⟨fun t => W t / (weight t - weight i), ?_⟩
  intro g
  calc
    _ = ∑ t, W t * (g t - g i) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases e : t=i
      · simp [e]
      · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (weight_injective.ne e))]
    _ = _ := by rw [Finset.sum_congr rfl (fun t _ => mul_sub (W t) (g t) (g i)),
                    Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]

abbrev Side (d : ℕ) := Fin 2 ⊕ Fin d

/-- Remove the row and column determined by the first exterior coordinate. -/
def residual {d : ℕ} (Y Z : Side d → ℂ) (A : Side d → Side d → ℂ) (u v : Side d) : ℂ :=
  A u v - (A u (.inl 0)*Z v + Y u*(A (.inl 0) v - A (.inl 0) (.inl 0)*Z v))

theorem residual_sub {d : ℕ} (Y Z : Side d → ℂ) (A B : Side d → Side d → ℂ) (u v : Side d) :
    residual Y Z (A-B) u v = residual Y Z A u v - residual Y Z B u v := by
  simp only [residual,Pi.sub_apply]
  ring

theorem recover {d : ℕ} {Y Z : Side d → ℂ} (A : Side d → Side d → ℂ)
    (hy : Y (.inl 0) = 1) (hz : Z (.inl 0) = 1)
    (h : residual Y Z A (.inl 1) (.inl 1) = 0)
    (l : ∀ j, residual Y Z A (.inl 1) (.inr j) = 0)
    (r : ∀ j, residual Y Z A (.inr j) (.inl 1) = 0) :
    ∃ V W : Side d → ℂ, ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A u v = V u * Z v + Y u * W v := by
  refine ⟨fun u => A u (.inl 0), fun v => A (.inl 0) v - A (.inl 0) (.inl 0)*Z v, ?_⟩
  intro u v border
  apply sub_eq_zero.mp
  change residual Y Z A u v = 0
  rcases u with i|i <;> rcases v with j|j
  · fin_cases i <;> fin_cases j
    · simp [residual,hy,hz]
    · simp [residual,hy]
    · simp [residual,hz]
    · exact h
  · fin_cases i
    · simp [residual,hy]
    · exact l _
  · fin_cases j
    · simp [residual,hz]
    · exact r _
  · simp at border

end
end CriticalTensor.BorderConstruction

/- # Propagation of square border configurations

An old border and the two ordered interactions with a new group can be
specialized simultaneously. Extending the old factors by zero makes the
three resulting sets of equations independent. The new group becomes
part of the larger base, so the next border has the same width.
-/

namespace CriticalTensor

namespace Growth

variable (p : Dimensions)

private theorem border_common (hb : Border p.a p.d p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) :
    ∃ x : V p Bool → ℂ,
      Function.Surjective (block p x (.inr (.inl false))).mulVec ∧
      ∀ q : Pair Bool, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  let s : Option (Pair Bool) → Sector Bool
    | none => .inr (.inl false)
    | some q => .inr (.inr q)
  let M (k) := block p (MvPolynomial.X : V p Bool → MvPolynomial (V p Bool) ℂ) (s k)
  have each (k) : ∃ x : V p Bool → ℂ,
      Function.Surjective ((M k).map (MvPolynomial.eval x)).mulVec := by
    simp only [M,block_eval]
    cases k with
    | none => exact border_rank p false hb
    | some q => exact cross_rank p q hc
  obtain ⟨x,_,hx⟩ := OddSquareGrowth.Growth.simultaneous_surjectivity M each 1 one_ne_zero
  have hit (k) : Function.Surjective (block p x (s k)).mulVec := by
    simpa only [M,block_eval] using hx k
  exact ⟨x,hit none,fun q => hit (some q)⟩

private theorem recover_parameters (u : V p Bool → ℂ) :
    ∃ x : Fin p.base → Fin p.a → ℂ, ∃ y z : Fin p.base → Fin p.d → ℂ,
    ∃ X : Bool → Fin p.extra → Fin p.a → ℂ,
    ∃ Y Z : Bool → Fin p.extra → LocalAxis p → ℂ, u = param p x y z X Y Z := by
  refine ⟨fun t i => u (.inl (t,.inl i)),fun t j => u (.inl (t,.inr (.inl j))),
    fun t k => u (.inl (t,.inr (.inr k))),fun g t i => u (.inr (g,t,.inl i)),
    fun g t j => u (.inr (g,t,.inr (.inl j))),fun g t k => u (.inr (g,t,.inr (.inr k))),?_⟩
  funext s
  rcases s with ⟨t,i|j|k⟩ | ⟨g,t,i|j|k⟩ <;> rfl

variable (x : Fin p.base → Fin p.a → ℂ) (y z : Fin p.base → Fin p.d → ℂ)
  (X : Bool → Fin p.extra → Fin p.a → ℂ) (Y Z : Bool → Fin p.extra → LocalAxis p → ℂ)

private theorem solve_cross (q : Pair Bool)
    (h : Function.Surjective (block p (param p x y z X Y Z) (.inr (.inr q))).mulVec)
    (T : Fin p.a → Fin p.h → Fin p.h → ℂ) :
    ∃ v w : Fin p.extra → Fin p.h → ℂ, ∀ i j k,
      T i j k = ∑ t, (X q.val.2 t i*(v t j*Z q.val.2 t (.inl k)) +
        X q.val.1 t i*(Y q.val.1 t (.inl j)*w t k)) := by
  classical
  obtain ⟨u,hu⟩ := h (fun ijk => T ijk.1 ijk.2.1 ijk.2.2)
  refine ⟨fun t j => u (t,.inl j),fun t k => u (t,.inr k),?_⟩
  intro i j k
  have hit := congrFun hu (i,j,k)
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p (param p x y z X Y Z) (i,.inr (q.val.1,j),.inr (q.val.2,k))
      (col p (.inr (.inr q)) s)*u s) = T i j k at hit
  rw [← hit,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent,col,param,A,B,Cc,tail,ite_mul,Finset.sum_ite_eq']
  ring

private theorem solve_border
    (h : Function.Surjective (block p (param p x y z X Y Z) (.inr (.inl false))).mulVec)
    (T : Fin p.a → LocalAxis p → LocalAxis p → ℂ) :
    ∃ U : Fin p.extra → Fin p.a → ℂ, ∃ V W : Fin p.extra → LocalAxis p → ℂ,
    ∃ v w : Fin p.base → Fin p.h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y false t j*Z false t k) + X false t i*(V t j*Z false t k) +
          X false t i*(Y false t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0))) := by
  classical
  obtain ⟨u,hu⟩ := h (fun ir => T ir.1 (arms p ir.2).1 (arms p ir.2).2)
  refine ⟨fun t i => u (.inl (t,.inl i)),fun t j => u (.inl (t,.inr (.inl j))),
    fun t k => u (.inl (t,.inr (.inr k))),fun t j => u (.inr (t,.inl j)),
    fun t k => u (.inr (t,.inr k)),?_⟩
  intro i j k side
  obtain ⟨r,rfl,rfl⟩ : ∃ r : Arm p, j=(arms p r).1 ∧ k=(arms p r).2 := by
    rcases j with j|j <;> rcases k with k|k
    · exact ⟨.inr (.inr (j,k)),rfl,rfl⟩
    · exact ⟨.inl (j,k),rfl,rfl⟩
    · exact ⟨.inr (.inl (j,k)),rfl,rfl⟩
    · simp at side
  have hit := congrFun hu (i,r)
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p (param p x y z X Y Z) (i,loc p false (arms p r).1,loc p false (arms p r).2)
      (col p (.inr (.inl false)) s)*u s) = T i (arms p r).1 (arms p r).2 at hit
  rw [← hit,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,param,A,B,Cc,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [tangent,col,param,A,B,Cc,tail,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

/-- Absorb one new group into the base. The old border uses the old
variations. The two new strips use the two opposite cross solutions. -/
theorem extend_border (hb : Border p.a p.d p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) :
    Border p.a (p.d+p.h) p.h (p.base+p.extra) p.extra := by
  obtain ⟨u,old,cross⟩ := border_common p hb hc
  obtain ⟨x,y,z,X,Y,Z,rfl⟩ := recover_parameters p u
  let extend (f : LocalAxis p → ℂ) (g : Fin p.h → ℂ) :
      (Fin p.h ⊕ Fin (p.d+p.h)) → ℂ :=
    Sum.elim (fun j => f (.inl j)) (Fin.append (fun j => f (.inr j)) g)
  let base (f : Fin p.base → Fin p.d → ℂ) (g : Fin p.extra → LocalAxis p → ℂ) :
      Fin (p.base+p.extra) → Fin (p.d+p.h) → ℂ :=
    Fin.append (fun t => Fin.append (f t) (0 : Fin p.h → ℂ))
      (fun t => Fin.append (0 : Fin p.d → ℂ) (fun j => g t (.inl j)))
  refine ⟨X false,fun t => extend (Y false t) 0,fun t => extend (Z false t) 0,
    Fin.append x (X true),base y (Y true),base z (Z true),?_⟩
  intro T
  let e : LocalAxis p → Fin p.h ⊕ Fin (p.d+p.h) := Sum.map id (Fin.castAdd p.h)
  obtain ⟨U,V,W,v,w,h₀⟩ := solve_border p x y z X Y Z old (fun i j k => T i (e j) (e k))
  let f : Pair Bool := ⟨(false,true),by decide⟩
  let g : Pair Bool := ⟨(true,false),by decide⟩
  obtain ⟨v₁,W₁,h₁⟩ := solve_cross p x y z X Y Z f (cross f)
    (fun i j k => T i (.inl j) (.inr (Fin.natAdd p.d k)))
  obtain ⟨V₂,w₂,h₂⟩ := solve_cross p x y z X Y Z g (cross g)
    (fun i j k => T i (.inr (Fin.natAdd p.d j)) (.inl k))
  refine ⟨U,fun t => extend (V t) (V₂ t),fun t => extend (W t) (W₁ t),
    Fin.append v v₁,Fin.append w w₂,?_⟩
  rintro i (j|j) (k|k) hit
  · simpa [e,extend,base,Fin.sum_univ_add] using h₀ i (.inl j) (.inl k) (by simp)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simpa [e,extend,base,Fin.sum_univ_add] using h₀ i (.inl j) (.inr l) (by simp)
    · simpa [f,extend,base,Fin.sum_univ_add,Finset.sum_add_distrib,add_comm] using h₁ i j l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa [e,extend,base,Fin.sum_univ_add] using h₀ i (.inr l) (.inl k) (by simp)
    · simpa [g,extend,base,Fin.sum_univ_add,Finset.sum_add_distrib] using h₂ i l k
  · simp at hit

end Growth

/-- Each pair of additional base coordinates costs a further a samples. -/
theorem border_step {a d b : ℕ} (ha : 2 ≤ a) (hb : Border a d 2 b a) :
    Border a (d+2) 2 (b+a) a :=
  Growth.extend_border ⟨a,d,2,b,a⟩ hb (cross_width_two a ha)

end CriticalTensor

namespace CriticalTensor

private theorem border_steps {a d b : ℕ} (ha : 2 ≤ a) (hb : Border a d 2 b a)
    (t : ℕ) : Border a (d+2*t) 2 (b+a*t) a := by
  induction t with
  | zero => simpa using hb
  | succ t ih =>
    simpa only [Nat.mul_succ,← Nat.add_assoc] using border_step ha ih

end CriticalTensor

/- Scalar controls for the width-two odd border. -/

namespace CriticalTensor.Odd

noncomputable def slope {a : ℕ} (i : Fin a) : ℂ := (i.val : ℂ) + 1

noncomputable def denom (u : ℂ) : ℂ := (u+1)*(u+2)

def Controls (a m b : ℕ) : Prop :=
  ∃ x : Fin b → Fin a → ℂ, ∃ q : Fin b → ℂ, ∃ p : Fin b → Fin m → ℂ,
  ∀ E : Fin a → ℂ, ∀ B C : Fin a → Fin m → ℂ,
  ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, x t i * q t * (denom (slope i) * (f t 1 - slope i * f t 0) +
      (g t 1 - slope i ^ 2 * g t 0))) = E i) ∧
    (∀ i j, (∑ t, x t i * ((f t 1 - slope i * f t 0) * p t j)) = B i j) ∧
    (∀ i j, (∑ t, x t i * ((g t 1 - slope i ^ 2 * g t 0) * p t j)) = C i j)

end CriticalTensor.Odd

/- # Scalar interpolation for odd borders

A slot for the corner contributes a cubic in the slope and can therefore
serve four vertices. With an extra coordinate, ordinary pairs handle
the strip values away from the last vertex. One shared slot handles the
last vertex on both strips and the corner at the first two vertices.
-/

namespace CriticalTensor.Odd

noncomputable section

private def side (f : Fin 2 → ℂ) (x : ℂ) : ℂ := f 1 - x * f 0

private def corner (f g : Fin 2 → ℂ) (x : ℂ) : ℂ :=
  denom x * side f x + side g (x^2)

/-- The four scalar parameters give every polynomial of degree at most three. -/
private theorem cubic (z : Fin 4 → ℂ) (hz : Function.Injective z) (E : Fin 4 → ℂ) :
    ∃ f g : Fin 2 → ℂ, ∀ i, corner f g (z i) = E i := by
  have onto : Function.Surjective (Matrix.vandermonde z).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)))
  obtain ⟨c,hc⟩ := onto E
  let r := (c 1 - 2 * c 3)/3
  refine ⟨![-c 3,r],![r+3*c 3-c 2,c 0-2*r],?_⟩
  intro i
  rw [←congrFun hc i,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  simp only [Matrix.vandermonde_apply,corner,side,denom,Matrix.cons_val_zero,
    Matrix.cons_val_one,r]
  norm_num
  ring

private def group {a b : ℕ} (o : ℕ) (t : Fin b) (i : Fin a) : ℂ :=
  if o ≤ i.val ∧ (i.val-o)/4 = t.val then 1 else 0

/-- Arbitrary corner values starting at vertex o, zero before it. -/
private theorem groups {a b : ℕ} (o : ℕ) (capacity : a ≤ o+4*b) (E : Fin a → ℂ) :
    ∃ f g : Fin b → Fin 2 → ℂ, ∀ i : Fin a,
      (∑ t, group o t i * corner (f t) (g t) (slope i)) = if i.val < o then 0 else E i := by
  let pos (t : Fin b) (j : Fin 4) := o + 4*t.val + j.val
  let z (t : Fin b) (j : Fin 4) : ℂ := (pos t j : ℂ)+1
  let val (t : Fin b) (j : Fin 4) : ℂ := if h : pos t j < a then E ⟨pos t j,h⟩ else 0
  have hz (t : Fin b) : Function.Injective (z t) := by
    intro i j he
    have h : pos t i = pos t j := by
      exact_mod_cast add_right_cancel (show (pos t i : ℂ)+1 = (pos t j : ℂ)+1 from he)
    exact Fin.ext (Nat.add_left_cancel h)
  choose f g hit using fun t => cubic (z t) (hz t) (val t)
  refine ⟨f,g,?_⟩
  intro i
  by_cases small : i.val < o
  · simp [group,small,Nat.not_le.mpr small]
  let t : Fin b := ⟨(i.val-o)/4,by omega⟩
  let j : Fin 4 := ⟨(i.val-o)%4,by omega⟩
  have good : pos t j = i.val := by dsimp [pos,t,j]; omega
  have weight : z t j = slope i := by simp [z,good,slope]
  have found : val t j = E i := by simp [val,good]
  rw [if_neg small,Finset.sum_eq_single t]
  · rw [←weight,hit,found]
    simp [group,t,le_of_not_gt small]
  · intro u _ ne
    have diff : (i.val-o)/4 ≠ u.val := fun h => ne (Fin.ext h.symm)
    simp [group,diff]
  · simp

private theorem affine {x y : ℂ} (ne : x ≠ y) (u v : ℂ) :
    ∃ f : Fin 2 → ℂ, side f x = u ∧ side f y = v := by
  let t := (v-u)/(x-y)
  refine ⟨![t,u+x*t],?_,?_⟩
  · change u+x*t-x*t=u
    ring
  · change u+x*t-y*t=v
    have ht : (x-y)*t = v-u := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
    linear_combination ht

private def pair {k : ℕ} (t : Fin k) (i : Fin (2*k+1)) : ℂ :=
  if i.val/2 = t.val then 1 else 0

private theorem pairs {k : ℕ} (z : Fin (2*k+1) → ℂ) (hz : Function.Injective z)
    (B : Fin (2*k+1) → ℂ) : ∃ f : Fin k → Fin 2 → ℂ, ∀ i,
      (∑ t, pair t i * side (f t) (z i)) = if i.val < 2*k then B i else 0 := by
  let lo (t : Fin k) : Fin (2*k+1) := ⟨2*t.val,by omega⟩
  let hi (t : Fin k) : Fin (2*k+1) := ⟨2*t.val+1,by omega⟩
  have diff (t : Fin k) : z (lo t) ≠ z (hi t) := hz.ne (by simp [lo,hi,Fin.ext_iff])
  choose f fst snd using fun t => affine (diff t) (B (lo t)) (B (hi t))
  refine ⟨f,?_⟩
  intro i
  by_cases small : i.val < 2*k
  · let t : Fin k := ⟨i.val/2,by omega⟩
    rw [if_pos small,Finset.sum_eq_single t]
    · have one : pair t i = 1 := if_pos rfl
      rw [one,one_mul]
      have e : i = lo t ∨ i = hi t := by simp only [Fin.ext_iff,lo,hi,t]; omega
      rcases e with e|e
      · exact e.symm ▸ fst t
      · exact e.symm ▸ snd t
    · intro u _ ne
      have h : i.val/2 ≠ u.val := fun h => ne (Fin.ext h.symm)
      simp [pair,h]
    · simp
  rw [if_neg small]
  apply Finset.sum_eq_zero
  intro t _
  have h : i.val/2 ≠ t.val := by omega
  simp [pair,h]

/-- Prescribe the two strip values at L, and the corner at slopes 1 and 2.
After eliminating the intercepts the determinant is -6L. -/
private theorem shared (L : ℂ) (nz : L ≠ 0) (ne1 : L ≠ 1) (ne2 : L ≠ 2)
    (R S B C : ℂ) :
    ∃ f g : Fin 2 → ℂ, corner f g 1 = R ∧ corner f g 2 = S ∧
      side f L = B ∧ side g (L^2) = C := by
  let u := (R-6*B-C)/(L-1)
  let v := (S-12*B-C)/(L-2)
  let t := (2*u-v)/L
  let s := (u-(L+1)*t)/6
  have hu : (L-1)*u = R-6*B-C := mul_div_cancel₀ _ (sub_ne_zero.mpr ne1)
  have hv : (L-2)*v = S-12*B-C := mul_div_cancel₀ _ (sub_ne_zero.mpr ne2)
  have ht : L*t = 2*u-v := mul_div_cancel₀ _ nz
  have hs : 6*s+(L+1)*t = u := by dsimp only [s]; ring
  have hs' : 12*s+(L+2)*t = v := by linear_combination 2 * hs - ht
  refine ⟨![s,B+L*s],![t,C+L^2*t],?_,?_,?_,?_⟩
  · change (1+1)*(1+2)*(B+L*s-1*s) + (C+L^2*t-1^2*t) = R
    linear_combination (L-1)*hs + hu
  · change (2+1)*(2+2)*(B+L*s-2*s) + (C+L^2*t-2^2*t) = S
    linear_combination (L-2)*hs' + hv
  · change B+L*s-L*s=B
    ring
  · change C+L^2*t-L^2*t=C
    ring

private theorem corner_only {a b : ℕ} (hb : a ≤ 4*b) : Controls a 0 b := by
  refine ⟨group 0,fun _ => 1,fun _ _ => 0,?_⟩
  intro E B C
  obtain ⟨f,g,hit⟩ := groups (b:=b) 0 (by omega) E
  refine ⟨f,g,?_,fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
  intro i
  simpa only [mul_one,corner,side,Nat.not_lt_zero,if_false] using hit i

/-- Index the base slots by any finite disjoint union of cardinality b. -/
private theorem one_reindex {a b : ℕ} {I : Type} [Fintype I]
    (count : Fintype.card I = b) (x : I → Fin a → ℂ) (q p : I → ℂ)
    (work : ∀ E B C : Fin a → ℂ, ∃ f g : I → Fin 2 → ℂ,
      (∀ i, ∑ t, x t i * q t * corner (f t) (g t) (slope i) = E i) ∧
      (∀ i, ∑ t, x t i * (side (f t) (slope i) * p t) = B i) ∧
      (∀ i, ∑ t, x t i * (side (g t) (slope i ^ 2) * p t) = C i)) :
    Controls a 1 b := by
  let e : Fin b ≃ I := Fintype.equivOfCardEq ((Fintype.card_fin _).trans count.symm)
  refine ⟨fun t => x (e t),fun t => q (e t),fun t _ => p (e t),?_⟩
  intro E B C
  obtain ⟨f,g,hE,hB,hC⟩ := work E (fun i => B i 0) (fun i => C i 0)
  refine ⟨fun t => f (e t),fun t => g (e t),?_,?_,?_⟩
  · intro i
    exact (e.sum_comp (fun t => x t i * q t * corner (f t) (g t) (slope i))).trans (hE i)
  · intro i j
    rw [Subsingleton.elim j 0]
    exact (e.sum_comp (fun t => x t i * (side (f t) (slope i) * p t))).trans (hB i)
  · intro i j
    rw [Subsingleton.elim j 0]
    exact (e.sum_comp (fun t => x t i * (side (g t) (slope i ^ 2) * p t))).trans (hC i)

private theorem corner_and_strips {k b : ℕ} (hk : 2 ≤ k)
    (hb : (2*k+1)*3 ≤ 4*b) : Controls (2*k+1) 1 b := by
  let n := b-k-1
  have capacity : 2*k+1 ≤ 2+4*n := by dsimp [n]; omega
  let I := Fin k ⊕ Unit ⊕ Fin n
  let w (i : Fin (2*k+1)) : ℂ := if i.val < 2 ∨ i.val = 2*k then 1 else 0
  let x : I → Fin (2*k+1) → ℂ := Sum.elim pair (Sum.elim (fun _ => w) (group 2))
  let q : I → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  let p : I → ℂ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))
  have count : Fintype.card I = b := by
    simp only [I,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,n]
    omega
  apply one_reindex count x q p
  intro E B C
  let i₀ : Fin (2*k+1) := ⟨0,by omega⟩
  let i₁ : Fin (2*k+1) := ⟨1,by omega⟩
  let last : Fin (2*k+1) := ⟨2*k,by omega⟩
  have sep : Function.Injective (slope (a:=2*k+1)) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℂ)+1 = j.val+1 from h)
  have sep2 : Function.Injective (fun i : Fin (2*k+1) => slope i ^ 2) := by
    intro i j h
    simp only [slope] at h
    have hnat : (i.val+1)^2 = (j.val+1)^2 := by exact_mod_cast h
    exact Fin.ext (Nat.add_right_cancel ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hnat))
  have h₀ : slope i₀ = 1 := by simp [slope,i₀]
  have h₁ : slope i₁ = 2 := by norm_num [slope,i₁]
  have nz : slope last ≠ 0 := by
    unfold slope
    exact_mod_cast (by omega : last.val + 1 ≠ 0)
  have ne1 : slope last ≠ 1 := h₀ ▸ sep.ne (show last ≠ i₀ by simp [last,i₀,Fin.ext_iff]; omega)
  have ne2 : slope last ≠ 2 := h₁ ▸ sep.ne (show last ≠ i₁ by simp [last,i₁,Fin.ext_iff])
  obtain ⟨f,g,at₀,at₁,atB,atC⟩ :=
    shared (slope last) nz ne1 ne2 (E i₀) (E i₁) (B last) (C last)
  obtain ⟨F,G,hit⟩ := groups 2 capacity (fun i => E i - w i * corner f g (slope i))
  obtain ⟨u,hu⟩ := pairs slope sep (fun i => B i - w i * side f (slope i))
  obtain ⟨v,hv⟩ := pairs _ sep2 (fun i => C i - w i * side g (slope i ^ 2))
  refine ⟨Sum.elim u (Sum.elim (fun _ => f) F),
    Sum.elim v (Sum.elim (fun _ => g) G),?_,?_,?_⟩
  · intro i
    simp only [I,x,q,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
      mul_zero,zero_mul,mul_one,Finset.sum_const_zero,zero_add,hit]
    split
    next hi =>
      have e : i=i₀ ∨ i=i₁ := by simp only [i₀,i₁,Fin.ext_iff]; omega
      have wi : w i = 1 := if_pos (Or.inl hi)
      rw [wi,one_mul,add_zero]
      rcases e with rfl|rfl
      · rw [h₀,at₀]
      · rw [h₁,at₁]
    ring
  · intro i
    simp only [I,x,p,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
      mul_zero,mul_one,Finset.sum_const_zero,add_zero,hu]
    split
    · ring
    next hi =>
      have e : i=last := Fin.ext (by dsimp [last]; omega)
      rw [e,atB]
      simp [w,last]
  · intro i
    simp only [I,x,p,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,
      mul_zero,mul_one,Finset.sum_const_zero,add_zero,hv]
    split
    · ring
    next hi =>
      have e : i=last := Fin.ext (by dsimp [last]; omega)
      rw [e,atC]
      simp [w,last]

/-- Scalar controls at the sharp parameter count. -/
theorem controls {k m b : ℕ} (hk : 2 ≤ k) (hm : m ≤ 1)
    (hb : (2*k+1)*(2*m+1) ≤ 4*b) : Controls (2*k+1) m b := by
  obtain rfl|rfl : m=0 ∨ m=1 := by omega
  · exact corner_only (by simpa using hb)
  exact corner_and_strips hk hb

end
end CriticalTensor.Odd

/- Width-two borders for odd first dimension.

For a = 2k+1 take standard basis first factors. The first two entries of
the other factors are (1,x) and (1,x²) at the distinct positive parameters
x = 1,...,a. In each normal slice the row and column elimination leaves
one scalar and two strips. Prescribe k entries in each strip using weights
with two specified moments. A shift supported at three indices changes
the remaining scalar by F + G/((x+1)(x+2)). After clearing the denominator,
the two independent base variations therefore interpolate a cubic. The
control theorem supplies these corrections simultaneously. -/

namespace CriticalTensor.Odd

open BorderConstruction

noncomputable section

variable {k : ℕ}

def low (j : Fin k) : Fin (2*k+1) := ⟨j.val,by omega⟩
def high (j : Fin k) : Fin (2*k+1) := ⟨k-1+j.val,by omega⟩
def top (k : ℕ) : Fin (2*k+1) := ⟨2*k,by omega⟩
def pen (k : ℕ) : Fin (2*k+1) := ⟨2*k-1,by omega⟩
def oneIdx (k : ℕ) : Fin (2*k+1) := ⟨min 1 (2*k),by omega⟩
def mid (k : ℕ) : Fin (2*k+1) := ⟨k,by omega⟩

theorem slope_inj {a : ℕ} : Function.Injective (slope (a:=a)) := by
  intro i j h
  apply Fin.ext
  simp [slope] at h
  exact h

theorem slope_add_ne {a : ℕ} (u v : Fin a) : slope u + slope v ≠ 0 := by
  have hp : (u.val+1)+(v.val+1) ≠ 0 := by omega
  unfold slope
  exact_mod_cast hp

theorem denom_ne {a : ℕ} (i : Fin a) : denom (slope i) ≠ 0 := by
  have hn : ((i.val+1)+1)*((i.val+1)+2) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  unfold denom slope
  exact_mod_cast hn

/-- The quadratic vanishing at the last two point parameters. -/
def coeff (t : Fin (2*k+1)) : ℂ :=
  (slope t - slope (pen k)) * (slope t - slope (top k))

theorem coeff_ne (t : Fin (2*k+1)) (ht : t.val < 2*k-1) : coeff t ≠ 0 := by
  apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> apply slope_inj.ne
  · intro h
    rw [h] at ht
    exact (lt_irrefl _ ht)
  · intro h
    rw [h] at ht
    dsimp [top] at ht
    omega

/-- Two spare indices prescribe both moments without changing the
sum against the quadratic. -/
theorem moments (hk : 2 ≤ k) (T : Fin (2*k+1) → ℂ) (M : ℂ) :
    ∃ W : Fin (2*k+1) → ℂ,
      (∀ t, t.val < 2*k-1 → W t=T t) ∧
      (∑ t, W t)=0 ∧ (∑ t, W t * slope t)=M ∧
      (∑ t, W t * slope t ^ 2) =
        (∑ t, T t * coeff t) + (slope (pen k)+slope (top k))*M := by
  have ne : pen k ≠ top k := by simp [Fin.ext_iff,pen,top];omega
  obtain ⟨W,h,zero,first⟩ := adjust (pen k) (top k) ne T M
  have early (t : Fin (2*k+1)) (ht : t.val < 2*k-1) : W t = T t := by
    apply h t
    · intro e
      rw [e] at ht
      exact (lt_irrefl _ ht)
    · intro e
      rw [e] at ht
      dsimp [top] at ht
      omega
  have moment : (∑ t, W t * slope t)=M := by
    change (∑ t, W t * (weight t + 1))=M
    simp only [mul_add,mul_one,Finset.sum_add_distrib,zero,first,add_zero]
  refine ⟨W,early,zero,moment,?_⟩
  have replace : (∑ t, T t * coeff t) = ∑ t, W t * coeff t := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases h₁ : t=pen k
    · simp [h₁,coeff]
    by_cases h₂ : t=top k
    · simp [h₂,coeff]
    rw [h t h₁ h₂]
  rw [replace,← moment]
  calc
    _ = ∑ t, (W t * coeff t + (slope (pen k)+slope (top k)) * (W t * slope t)
      - slope (pen k)*slope (top k)*W t) := by
      apply Finset.sum_congr rfl
      intro t _
      unfold coeff
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        zero,mul_zero,sub_zero]

def zCtrl (j : Fin k) : ℂ := if j.val=1 then 1 / coeff (mid k) else 0

def yCtrl (j : Fin k) : ℂ :=
  (if j.val=0 then 1 / coeff (k:=k) 0 else 0) -
  (if j.val=1 then 1 / coeff (oneIdx k) else 0)

def delta (i : Fin (2*k+1)) (F G : ℂ) (t : Fin (2*k+1)) : ℂ :=
  (if t=mid k then F / coeff (mid k) else 0) +
  (if t=0 then G / (slope (0 : Fin (2*k+1)) + slope i) / coeff (k:=k) 0 else 0) -
  (if t=oneIdx k then G / (slope (oneIdx k) + slope i) / coeff (oneIdx k) else 0)

theorem delta_sum (hk : 2 ≤ k) (i : Fin (2*k+1)) (F G : ℂ) :
    (∑ t, delta i F G t * coeff t) = F + G / denom (slope i) := by
  have c₀ := coeff_ne (k:=k) 0 (by simp; omega)
  have c₁ := coeff_ne (oneIdx k) (by dsimp [oneIdx];omega)
  have cm := coeff_ne (mid k) (by dsimp [mid];omega)
  have z : slope (0 : Fin (2*k+1)) = 1 := by simp [slope]
  have o : slope (oneIdx k) = 2 := by
    simp [slope,oneIdx,min_eq_left (show 1 ≤ 2*k by omega)]
    norm_num
  simp only [delta,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [div_mul_cancel₀ _ cm,div_mul_cancel₀ _ c₀,div_mul_cancel₀ _ c₁,z,o]
  have h := slope_add_ne (0 : Fin (2*k+1)) i
  have g := slope_add_ne (oneIdx k) i
  rw [z,add_comm] at h
  rw [o,add_comm] at g
  unfold denom
  rw [add_comm 1 (slope i),add_comm 2 (slope i)]
  field_simp
  ring

theorem delta_low (hk : 2 ≤ k) (i : Fin (2*k+1)) (F G : ℂ) (j : Fin k) :
    delta i F G (low j) * (slope (low j) + slope i) = G * yCtrl j := by
  have he : low j ≠ mid k := by simp [Fin.ext_iff,low,mid];omega
  have hz : low j=0 ↔ j.val=0 := by simp [Fin.ext_iff,low]
  have ho : low j=oneIdx k ↔ j.val=1 := by
    simp [Fin.ext_iff,low,oneIdx,min_eq_left (show 1 ≤ 2*k by omega)]
  unfold delta yCtrl
  simp only [if_neg he,zero_add,hz,ho]
  by_cases z : j.val=0
  · have h := hz.mpr z
    simp only [if_pos z,if_neg (show j.val≠1 by omega),h,sub_zero]
    have n := slope_add_ne (0 : Fin (2*k+1)) i
    rw [div_right_comm,div_mul_cancel₀ _ n]
    ring
  by_cases o : j.val=1
  · have h := ho.mpr o
    simp only [if_neg z,if_pos o,h]
    have n := slope_add_ne (oneIdx k) i
    rw [sub_mul,zero_mul,div_right_comm,div_mul_cancel₀ _ n]
    ring
  simp [z,o]

theorem delta_high (hk : 2 ≤ k) (i : Fin (2*k+1)) (F G : ℂ) (j : Fin k) (hj : j.val ≠ 0) :
    delta i F G (high j) = F * zCtrl j := by
  have he : high j=mid k ↔ j.val=1 := by simp [Fin.ext_iff,high,mid];omega
  have hz : high j≠0 := by simp [Fin.ext_iff,high];omega
  have ho : high j≠oneIdx k := by simp [Fin.ext_iff,high,oneIdx];omega
  simp only [delta,zCtrl,he,if_neg hz,if_neg ho,add_zero,sub_zero]
  split <;> ring

end
end CriticalTensor.Odd

namespace CriticalTensor.Odd

open BorderConstruction

noncomputable section

variable {k : ℕ}

def z (t : Fin (2*k+1)) (j : Fin k) : ℂ :=
  if j.val=0 then slope t else if t=high j then 1 else 0

def y (t : Fin (2*k+1)) (j : Fin k) : ℂ :=
  if t=low j then 1 else 0

/-- Translate weights of zeroth moment zero to first-factor variations.
The two exterior slopes are x and x squared. -/
theorem variations (i : Fin (2*k+1)) (W : Fin (2*k+1) → ℂ)
    (h : (∑ t, W t) = 0) :
    ∃ U : Fin (2*k+1) → ℂ,
    (∀ g : Fin (2*k+1) → ℂ, (∑ t, U t * (slope t - slope i) * (g t - g i)) = ∑ t, W t*g t) ∧
    (∀ g : Fin (2*k+1) → ℂ,
      (∑ t, U t * (g t - g i) * (slope t ^ 2 - slope i ^ 2)) =
      (∑ t, W t * ((slope t + slope i) * g t)) - (∑ t, W t*slope t) * g i) := by
  obtain ⟨U,good⟩ := differences i W h
  have eq (g : Fin (2*k+1) → ℂ) :
      (∑ t, U t * (slope t - slope i) * (g t - g i)) = ∑ t, W t*g t := by
    simpa only [slope,weight,add_sub_add_right_eq_sub] using good g
  refine ⟨U,eq,?_⟩
  intro g
  rw [← eq (fun t => (slope t+slope i)*g t), ← eq slope, Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Assign the low and high point indices independently. They leave the
last two slots untouched, so both moments can be fixed afterwards. -/
theorem assign (i : Fin (2*k+1)) (B C : Fin k → ℂ) (M : ℂ) :
    ∃ T : Fin (2*k+1) → ℂ,
    (∀ j, T (low j)*(slope (low j) + slope i) = C j + M*y i j) ∧
    ∀ j, j.val ≠ 0 → T (high j)=B j := by
  let T (t : Fin (2*k+1)) : ℂ :=
    if h : t.val<k then
      (C ⟨t.val,h⟩ + M*y i ⟨t.val,h⟩)/(slope t + slope i)
    else if g : t.val<2*k-1 then B ⟨t.val-(k-1),by omega⟩ else 0
  refine ⟨T,?_,?_⟩
  · intro j
    have h : (low j).val < k := j.isLt
    dsimp only [T]
    rw [dif_pos h, div_mul_cancel₀ _ (slope_add_ne _ _)]
    rfl
  · intro j hj
    have h : ¬ (high j).val < k := by dsimp [high];omega
    have g : (high j).val < 2*k-1 := by dsimp [high];omega
    dsimp only [T]
    rw [dif_neg h,dif_pos g]
    congr 1
    apply Fin.ext
    dsimp [high]
    omega

/-- One scalar compatibility equation per vertex is all that remains
after the two short interior strips have been prescribed. -/
theorem local_weights (hk : 2 ≤ k) (i : Fin (2*k+1)) (B C : Fin k → ℂ) :
    ∃ K : ℂ, ∀ F G : ℂ, ∃ U : Fin (2*k+1) → ℂ,
    (∑ t, U t * (slope t-slope i) * (slope t^2-slope i^2)) =
       K - (F + G/denom (slope i)) ∧
    (∀ j, (∑ t, U t * (slope t-slope i) * (z t j-z i j)) = B j - F*zCtrl j) ∧
    ∀ j, (∑ t, U t * (y t j-y i j) * (slope t^2-slope i^2)) = C j - G*yCtrl j := by
  let j₀ : Fin k := ⟨0,by omega⟩
  let M := B j₀
  obtain ⟨T,lo,hi⟩ := assign i B C M
  refine ⟨(∑ t, T t * coeff t) + (slope (pen k)+slope (top k))*M, ?_⟩
  intro F G
  obtain ⟨W,early,zero,first,second⟩ := moments hk (fun t => T t - delta i F G t) M
  obtain ⟨U,w₁,w₂⟩ := variations i W zero
  refine ⟨U,?_,?_,?_⟩
  · rw [w₁ (fun t => slope t ^ 2),second]
    simp only [sub_mul,Finset.sum_sub_distrib,delta_sum hk]
    ring
  · intro j
    rw [w₁ (fun t => z t j)]
    by_cases hj : j.val=0
    · have eq : j=j₀ := Fin.ext hj
      rw [eq]
      simpa [z,zCtrl,j₀,M] using first
    · have sum : (∑ t, W t * z t j)=W (high j) := by simp [z,hj,mul_ite]
      rw [sum,early (high j) (by dsimp [high];omega),hi j hj,delta_high hk i F G j hj]
  · intro j
    rw [w₂ (fun t => y t j),first]
    have sum : (∑ t, W t * ((slope t + slope i) * y t j)) =
        W (low j) * (slope (low j)+slope i) := by
      simp [y,mul_ite]
    rw [sum,early (low j) (by dsimp [low];omega),sub_mul,lo,delta_low hk]
    ring

end
end CriticalTensor.Odd

namespace CriticalTensor.Odd

noncomputable section

variable {k m b : ℕ}

def rows (t : Fin (2*k+1)) : Fin (k+m) → ℂ :=
  Fin.append (y t) (fun _ => 0)

def cols (t : Fin (2*k+1)) : Fin (k+m) → ℂ :=
  Fin.append (z t) (fun _ => 0)

def extra (c : Fin k → ℂ) (q : ℂ) (p : Fin m → ℂ) : Fin (k+m) → ℂ :=
  Fin.append (fun j => q * c j) p

private theorem extra_sum {a : ℕ} (c : Fin k → ℂ) (q : Fin b → ℂ)
    (p : Fin b → Fin m → ℂ) (x : Fin b → Fin a → ℂ) (i : Fin a) (f : Fin b → ℂ) (j : Fin k) :
    (∑ t, x t i * (f t * extra c (q t) (p t) (Fin.castAdd m j))) =
      (∑ t, x t i * q t * f t) * c j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [extra,Fin.append_left]
  ring

/-- Solve the residual in every slice at once. The scalar controls handle
the final compatibility equation and any additional interior coordinates. -/
theorem solve (hk : 2 ≤ k) (ctrl : Controls (2*k+1) m b) :
    ∃ x : Fin b → Fin (2*k+1) → ℂ, ∃ l r : Fin b → Fin (k+m) → ℂ,
    ∀ E : Fin (2*k+1) → ℂ, ∀ B C : Fin (2*k+1) → Fin (k+m) → ℂ,
    ∃ U : Fin (2*k+1) → Fin (2*k+1) → ℂ, ∃ f g : Fin b → Fin 2 → ℂ,
    (∀ i, (∑ t, U i t*(slope t-slope i)*(slope t ^ 2-slope i ^ 2)) = E i) ∧
    (∀ i j, (∑ t, U i t*(slope t-slope i)*(cols t j-cols i j)) +
      (∑ t, x t i*((f t 1-slope i*f t 0)*r t j)) = B i j) ∧
    ∀ i j, (∑ t, U i t*(rows t j-rows i j)*(slope t ^ 2-slope i ^ 2)) +
      (∑ t, x t i*((g t 1-slope i ^ 2*g t 0)*l t j)) = C i j := by
  obtain ⟨x,q,p,controls⟩ := ctrl
  refine ⟨x,fun t => extra yCtrl (q t) (p t),fun t => extra zCtrl (q t) (p t),?_⟩
  intro E B C
  choose K obtainU using fun i => local_weights hk i
    (fun j => B i (Fin.castAdd m j)) (fun j => C i (Fin.castAdd m j))
  obtain ⟨f,g,h₀,h₁,h₂⟩ := controls (fun i => denom (slope i) * (K i - E i))
    (fun i j => B i (Fin.natAdd k j)) (fun i j => C i (Fin.natAdd k j))
  let F (i : Fin (2*k+1)) := ∑ t, x t i * q t * (f t 1 - slope i * f t 0)
  let G (i : Fin (2*k+1)) := ∑ t, x t i * q t * (g t 1 - slope i ^ 2 * g t 0)
  choose U corner left right using fun i => obtainU i (F i) (G i)
  refine ⟨U,f,g,?_,?_,?_⟩
  · intro i
    have equation : denom (slope i) * F i + G i = denom (slope i) * (K i - E i) := by
      rw [← h₀ i]
      dsimp only [F,G]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [corner]
    apply mul_left_cancel₀ (denom_ne i)
    rw [mul_sub,mul_add,mul_div_cancel₀ _ (denom_ne i),equation]
    ring
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [extra_sum zCtrl q p x i (fun t => f t 1 - slope i * f t 0)]
      simp only [cols,Fin.append_left]
      rw [left]
      exact sub_add_cancel _ _
    · simpa only [cols,extra,Fin.append_right,sub_self,mul_zero,Finset.sum_const_zero,zero_add] using h₁ i t
  · intro i j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · rw [extra_sum yCtrl q p x i (fun t => g t 1 - slope i ^ 2 * g t 0)]
      simp only [rows,Fin.append_left]
      rw [right]
      exact sub_add_cancel _ _
    · simpa only [rows,extra,Fin.append_right,sub_self,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
        using h₂ i t

end
end CriticalTensor.Odd

namespace CriticalTensor.Odd

open BorderConstruction

noncomputable section

variable {k m b : ℕ}

def first (i : Fin (2*k+1)) (u : Side (k+m)) : ℂ :=
  u.elim ![1,slope i] (rows i)

def last (i : Fin (2*k+1)) (u : Side (k+m)) : ℂ :=
  u.elim ![1,slope i ^ 2] (cols i)

def patch (U : Fin (2*k+1) → ℂ) (u v : Side (k+m)) : ℂ :=
  ∑ t, U t * (first t u * last t v)

theorem patch_formula (i : Fin (2*k+1)) (U : Fin (2*k+1) → ℂ) (u v : Side (k+m)) :
    BorderConstruction.residual (first i) (last i) (patch U) u v =
      ∑ t, U t * (first t u - first i u) * (last t v - last i v) := by
  simp only [BorderConstruction.residual,patch,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hy : first (m:=m) t (.inl 0) = 1 := rfl
  have hz : last (m:=m) t (.inl 0) = 1 := rfl
  rw [hy,hz]
  ring

variable (x : Fin b → Fin (2*k+1) → ℂ) (l r : Fin b → Fin (k+m) → ℂ)
    (f g : Fin b → Fin 2 → ℂ) (i : Fin (2*k+1))

def strip (u v : Side (k+m)) : ℂ :=
  ∑ t, x t i * (u.elim (f t) (fun _ => 0) * v.elim (fun _ => 0) (r t) +
    u.elim (fun _ => 0) (l t) * v.elim (g t) (fun _ => 0))

theorem strip_corner :
    BorderConstruction.residual (first i) (last i) (strip x l r f g i) (.inl 1) (.inl 1) = 0 := by
  simp [BorderConstruction.residual,strip]

theorem strip_left (j : Fin (k+m)) :
    BorderConstruction.residual (first i) (last i) (strip x l r f g i) (.inl 1) (.inr j) =
      ∑ t, x t i * ((f t 1 - slope i * f t 0)*r t j) := by
  simp [BorderConstruction.residual,strip,first,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem strip_right (j : Fin (k+m)) :
    BorderConstruction.residual (first i) (last i) (strip x l r f g i) (.inr j) (.inl 1) =
      ∑ t, x t i * ((g t 1 - slope i ^ 2 * g t 0)*l t j) := by
  simp [BorderConstruction.residual,strip,last,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

end
end CriticalTensor.Odd

namespace CriticalTensor

open BorderConstruction _root_.CriticalTensor.Odd

/-- A width-two border for odd first dimensions. The two initial dimensions
k and k+1 cover the two residue classes modulo two. -/
theorem odd_border {k m base : ℕ} (hk : 2 ≤ k) (hm : m ≤ 1)
    (hb : (2*k+1)*(2*m+1) ≤ 4*base) : Border (2*k+1) (k+m) 2 base (2*k+1) := by
  obtain ⟨x,l,r,prepare⟩ := Odd.solve hk (Odd.controls hk hm hb)
  refine ⟨fun t i => if t=i then 1 else 0, first, last, x,l,r,?_⟩
  intro T
  let D (i : Fin (2*k+1)) := BorderConstruction.residual (first i) (last i) (T i)
  let E (i : Fin (2*k+1)) := D i (.inl 1) (.inl 1)
  let B (i : Fin (2*k+1)) (j : Fin (k+m)) := D i (.inl 1) (.inr j)
  let C (i : Fin (2*k+1)) (j : Fin (k+m)) := D i (.inr j) (.inl 1)
  obtain ⟨U,f,g,he,hl,hr⟩ := prepare E B C
  let A (i : Fin (2*k+1)) := T i - patch (U i) - strip x l r f g i
  have fill (i : Fin (2*k+1)) : ∃ V W : Side (k+m) → ℂ,
      ∀ u v, u.isLeft = true ∨ v.isLeft = true →
      A i u v = V u * last i v + first i u * W v := by
    refine recover (A i) rfl rfl ?_ ?_ ?_
    · dsimp only [A]
      rw [residual_sub,residual_sub,strip_corner,patch_formula]
      change E i - (∑ t, U i t * (slope t-slope i) * (slope t ^ 2-slope i ^ 2)) - 0 = 0
      rw [he,sub_self,sub_zero]
    · intro j
      dsimp only [A]
      rw [residual_sub,residual_sub,strip_left,patch_formula,sub_sub]
      exact sub_eq_zero.mpr (hl i j).symm
    · intro j
      dsimp only [A]
      rw [residual_sub,residual_sub,strip_right,patch_formula,sub_sub]
      exact sub_eq_zero.mpr (hr i j).symm
  choose V W good using fill
  refine ⟨fun t i => U i t,V,W,f,g,?_⟩
  intro i j p h
  have eq := good i j p h
  change T i j p - patch (U i) j p - strip x l r f g i j p =
    V i j * last i p + first i j * W i p at eq
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [← mul_add]
  change T i j p = patch (U i) j p + V i j * last i p + first i j * W i p +
    strip x l r f g i j p
  linear_combination eq

end CriticalTensor

namespace CriticalTensor

/-- Spending the exact budget, independently of any rank increment. -/
theorem border_of_budget {k d b : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (budget : (2*k+1) * (2*(d-k)+1) ≤ 4*b) :
    Border (2*k+1) d 2 b (2*k+1) := by
  let m := (d-k) % 2
  let t := (d-k) / 2
  have split : d = k + m + 2*t := by omega
  have cost : (2*k+1)*(2*m+1) + 4*((2*k+1)*t) ≤ 4*b := by
    rw [show 2*(d-k)+1 = (2*m+1)+4*t by omega, Nat.mul_add] at budget
    rw [show 4*((2*k+1)*t) = (2*k+1)*(4*t) by ring]
    exact budget
  have initial := odd_border (k:=k) (m:=m) (base:=b-(2*k+1)*t) hk (by omega) (by omega)
  have extend := border_steps (by omega) initial t
  rw [← split, Nat.sub_add_cancel (by omega : (2*k+1)*t ≤ b)] at extend
  exact extend

/-- The ceiling at d dominates the border budget even before rounding. -/
theorem budget_at_critical {k d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) :
    (2*k+1)*(2*(d-k)+1) ≤ 4*((2*k+1)*d*d ⌈/⌉ ((2*k+1)+d+d-2)) := by
  let D := (2*k+1)+d+d-2
  have hD : 0 < D := by omega
  have h : (2*k+1)*d*d ≤ D*((2*k+1)*d*d ⌈/⌉ D) :=
    (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have difference : (2*(d-k)+1)*D + (2*k-1)^2 = 4*d*d := by
    rw [show D = 2*d+(2*k-1) by omega, show 4*d*d = (2*d)^2 by ring]
    exact (by
      have additive : 2*d = (2*(d-k)+1)+(2*k-1) := by omega
      rw [additive]
      ring)
  apply Nat.le_of_mul_le_mul_left _ hD
  calc
    _ = (2*k+1) * ((2*(d-k)+1)*D) := by ring
    _ ≤ (2*k+1) * (4*d*d) := Nat.mul_le_mul_left _ (by omega)
    _ = 4*((2*k+1)*d*d) := by ring
    _ ≤ 4*(D*((2*k+1)*d*d ⌈/⌉ D)) := Nat.mul_le_mul_left 4 h
    _ = _ := by dsimp [D]; ring

end CriticalTensor

namespace BorderNecessity

open Module
noncomputable section

abbrev Axis (h d : ℕ) := Fin h ⊕ Fin d
abbrev Cell (h d : ℕ) := (Fin h × Axis h d) ⊕ (Fin d × Fin h)
abbrev Data (a h d : ℕ) := Fin a → Cell h d → ℂ
abbrev Vars (a h d e b : ℕ) :=
  ((Fin e → Fin a → ℂ) × (Fin e → Axis h d → ℂ) × (Fin e → Axis h d → ℂ)) ×
  (Fin b → Fin h → ℂ) × (Fin b → Fin h → ℂ)

variable {a h d e b : ℕ}

def cell : Cell h d → Axis h d × Axis h d
  | .inl (j,k) => (.inl j,k)
  | .inr (j,k) => (.inr j,.inl k)

theorem is_border (s : Cell h d) :
    (cell s).1.isLeft = true ∨ (cell s).2.isLeft = true := by
  rcases s with ⟨j,k⟩ | ⟨j,k⟩ <;> simp [cell]

def extend (T : Data a h d) (i : Fin a) : Axis h d → Axis h d → ℂ
  | .inl j, k => T i (.inl (j,k))
  | .inr j, .inl k => T i (.inr (j,k))
  | .inr _, .inr _ => 0

theorem extend_cell (T : Data a h d) (i : Fin a) (s : Cell h d) :
    extend T i (cell s).1 (cell s).2 = T i s := by
  rcases s with ⟨j,k⟩ | ⟨j,k⟩ <;> rfl

variable (X : Fin e → Fin a → ℂ) (Y Z : Fin e → Axis h d → ℂ)
  (x : Fin b → Fin a → ℂ) (y z : Fin b → Fin d → ℂ)

def tangent (P : Vars a h d e b) (i : Fin a) (j k : Axis h d) : ℂ :=
  (∑ t, (P.1.1 t i * (Y t j * Z t k) + X t i * (P.1.2.1 t j * Z t k) +
    X t i * (Y t j * P.1.2.2 t k))) +
  ∑ t, (x t i * (j.elim (P.2.1 t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
    x t i * (j.elim (fun _ => 0) (y t) * k.elim (P.2.2 t) (fun _ => 0)))

def linear : Vars a h d e b →ₗ[ℂ] Data a h d where
  toFun P i s := tangent X Y Z x y z P i (cell s).1 (cell s).2
  map_add' P Q := by
    funext i s
    change tangent X Y Z x y z (P+Q) i (cell s).1 (cell s).2 = tangent X Y Z x y z P i (cell s).1 (cell s).2 + tangent X Y Z x y z Q i (cell s).1 (cell s).2
    generalize (cell s).1 = j
    generalize (cell s).2 = k
    simp only [tangent, Prod.fst_add, Prod.snd_add]
    apply congrArg₂ (· + ·) _ _ |>.trans (add_add_add_comm _ _ _ _)
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Pi.add_apply]
      ring
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      cases j <;> cases k <;> simp [Sum.elim] <;> ring
  map_smul' c P := by
    funext i s
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, tangent,
      Prod.smul_fst, Prod.smul_snd, mul_add, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro t _
      ring
    · apply Finset.sum_congr rfl
      intro t _
      cases (cell s).1 <;> cases (cell s).2 <;> simp [Sum.elim] <;> ring

/-- Two independent directions for each of the e extra points. -/
def gauge (b : ℕ) : ((Fin e → ℂ) × (Fin e → ℂ)) →ₗ[ℂ] Vars a h d e b := by
  classical
  refine {
    toFun := fun p =>
      ((fun t i => if Y t = 0 ∨ Z t = 0 then
            (if i.val = 0 then p.1 t else p.2 t)
          else -(p.1 t + p.2 t) * X t i,
        fun t j => p.1 t * Y t j,
        fun t k => p.2 t * Z t k), 0, 0)
    map_add' := ?_
    map_smul' := ?_
  }
  · intro p q
    ext t i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply,
      add_zero] <;> (try split_ifs) <;> ring
  · intro c p
    ext t i <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, mul_zero] <;> (try split_ifs) <;> ring

theorem gauge_injective (b : ℕ) (ha : 2 ≤ a) : Function.Injective (gauge X Y Z b) := by
  classical
  intro p q hpq
  have both (t : Fin e) : p.1 t = q.1 t ∧ p.2 t = q.2 t := by
    by_cases h0 : Y t = 0 ∨ Z t = 0
    · have h₀ := congrArg (fun u : Vars a h d e b => u.1.1 t ⟨0, by omega⟩) hpq
      have h₁ := congrArg (fun u : Vars a h d e b => u.1.1 t ⟨1, by omega⟩) hpq
      exact ⟨by simpa [gauge,h0] using h₀, by simpa [gauge,h0] using h₁⟩
    · push Not at h0
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h0.1
      obtain ⟨k,hk⟩ := Function.ne_iff.mp h0.2
      have hv := congrArg (fun u : Vars a h d e b => u.1.2.1 t j) hpq
      have hw := congrArg (fun u : Vars a h d e b => u.1.2.2 t k) hpq
      exact ⟨mul_right_cancel₀ hj hv, mul_right_cancel₀ hk hw⟩
  exact Prod.ext (funext fun t => (both t).1) (funext fun t => (both t).2)

theorem gauge_mem (p : (Fin e → ℂ) × (Fin e → ℂ)) :
    gauge X Y Z b p ∈ LinearMap.ker (linear X Y Z x y z) := by
  classical
  rw [LinearMap.mem_ker]
  funext i s
  change tangent X Y Z x y z (gauge X Y Z b p) i (cell s).1 (cell s).2 = 0
  unfold tangent
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℂ))
  · apply Finset.sum_eq_zero
    intro t _
    by_cases h0 : Y t = 0 ∨ Z t = 0
    · rcases h0 with eY | eZ
      · simp [gauge,eY]
      · simp [gauge,eZ]
    · simp [gauge,h0]
      ring
  · apply Finset.sum_eq_zero
    intro t _
    cases (cell s).1 <;> cases (cell s).2 <;> simp [gauge]

theorem bound (ha : 2 ≤ a) (hs : Function.Surjective (linear X Y Z x y z)) :
    a * (h*(h+d) + d*h) + 2*e ≤ e*(a + 2*(h+d)) + 2*b*h := by
  let f := linear X Y Z x y z
  let g := (gauge X Y Z b).codRestrict (LinearMap.ker f) (gauge_mem X Y Z x y z)
  have hg : Function.Injective g := fun _ _ he =>
    gauge_injective X Y Z b ha (congrArg Subtype.val he)
  have hk := LinearMap.finrank_le_finrank_of_injective hg
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
  have ans := (Nat.add_le_add_left hk _).trans_eq hr
  simp [Vars, Data, Cell, Axis, Module.finrank_prod, Module.finrank_pi_fintype] at ans
  linear_combination ans

open CriticalTensor

/-- A necessary dimension bound, for every width and number of added points. -/
theorem necessary (ha : 2 ≤ a) (hb : Border a d h b e) :
    a * (h*(h+d) + d*h) + 2*e ≤ e*(a + 2*(h+d)) + 2*b*h := by
  obtain ⟨X,Y,Z,x,y,z,hit⟩ := hb
  apply bound X Y Z x y z ha
  intro T
  obtain ⟨U,V,W,v,w,solution⟩ := hit (extend T)
  refine ⟨((U,V,W),v,w),?_⟩
  funext i s
  exact (solution i (cell s).1 (cell s).2 (is_border s)).symm.trans (extend_cell T i s)

/-- When a = 2k+1 and h = 2 the border budget is necessary. -/
theorem lower {k : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (hb : Border (2*k+1) d 2 b (2*k+1)) :
    (2*k+1)*(2*(d-k)+1) ≤ 4*b := by
  have H := necessary (by omega) hb
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left]
  linear_combination H

end
end BorderNecessity

/-
## A border with no old points

For a ≥ 2d+2, assign two disjoint groups of d coordinates to the two
strips. Two further coordinates let us adjust the zeroth and first moments.
No parity condition or division into residue classes is needed.
-/

namespace CriticalTensor.Narrow
open BorderConstruction
noncomputable section
variable {a d : ℕ}

def idxZ (h : 2*d+2 ≤ a) (j : Fin d) : Fin a := ⟨j.val, by omega⟩
def idxY (h : 2*d+2 ≤ a) (j : Fin d) : Fin a := ⟨d+j.val, by omega⟩

def row (h : 2*d+2 ≤ a) (t : Fin a) (u : Side d) : ℂ :=
  u.elim (fun j => if j.val = 0 then 1 else weight t)
    (fun j => if t = idxY h j then 1 else 0)

def col (h : 2*d+2 ≤ a) (t : Fin a) (v : Side d) : ℂ :=
  v.elim (fun j => if j.val = 0 then 1 else weight t)
    (fun j => if t = idxZ h j then 1 else 0)

def block (h : 2*d+2 ≤ a) (U : Fin a → ℂ) (u v : Side d) : ℂ :=
  ∑ t, U t * (row h t u * col h t v)

theorem block_residual (h : 2*d+2 ≤ a) (i : Fin a) (U : Fin a → ℂ)
    (u v : Side d) :
    BorderConstruction.residual (row h i) (col h i) (block h U) u v =
      ∑ t, U t * (row h t u - row h i u) * (col h t v - col h i v) := by
  simp only [BorderConstruction.residual,block,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have h₁ : row h t (.inl 0) = 1 := rfl
  have h₂ : col h t (.inl 0) = 1 := rfl
  rw [h₁,h₂]
  ring

theorem two_strips (h : 2*d+2 ≤ a) (E : ℂ) (B C : Fin d → ℂ) :
    ∃ W : Fin a → ℂ, (∑ t, W t) = 0 ∧ (∑ t, W t * weight t) = E ∧
      (∀ j, W (idxZ h j) = B j) ∧ (∀ j, W (idxY h j) = C j) := by
  let u : Fin a := ⟨2*d, by omega⟩
  let v : Fin a := ⟨2*d+1, by omega⟩
  let T (t : Fin a) : ℂ :=
    if ht : t.val < d then B ⟨t.val,ht⟩
    else if gt : t.val < 2*d then C ⟨t.val-d, by omega⟩ else 0
  obtain ⟨W, keep, zero, one⟩ := adjust u v (by simp [u,v]) T E
  refine ⟨W,zero,one,?_,?_⟩
  · intro j
    rw [keep _ (by simp only [ne_eq,Fin.ext_iff,u,idxZ]; omega)
                 (by simp only [ne_eq,Fin.ext_iff,v,idxZ]; omega)]
    simp [T,idxZ]
  · intro j
    rw [keep _ (by simp only [ne_eq,Fin.ext_iff,u,idxY]; omega)
                 (by simp only [ne_eq,Fin.ext_iff,v,idxY]; omega)]
    have lt : d+j.val < 2*d := by omega
    simp [T,idxY,lt]

theorem slice (h : 2*d+2 ≤ a) (i : Fin a) (T : Side d → Side d → ℂ) :
    ∃ U : Fin a → ℂ, ∃ V W : Side d → ℂ, ∀ u v,
      u.isLeft = true ∨ v.isLeft = true →
      (T - block h U) u v = V u * col h i v + row h i u * W v := by
  let D := BorderConstruction.residual (row h i) (col h i) T
  let E := D (.inl 1) (.inl 1)
  let B (j : Fin d) := D (.inl 1) (.inr j)
  let C (j : Fin d) := D (.inr j) (.inl 1)
  obtain ⟨P,hp,he,hb,hc⟩ := two_strips h E B C
  obtain ⟨U,hu⟩ := differences i P hp
  refine ⟨U, recover (T - block h U) rfl rfl ?_ ?_ ?_⟩
  · rw [residual_sub,block_residual]
    change E - (∑ t, U t * (weight t-weight i) * (weight t-weight i)) = 0
    rw [hu weight, he, sub_self]
  · intro j
    rw [residual_sub,block_residual]
    change B j - (∑ t, U t * (weight t-weight i) * (col h t (.inr j)-col h i (.inr j))) = 0
    rw [hu (fun t => col h t (.inr j))]
    simp [col,mul_ite,hb]
  · intro j
    rw [residual_sub,block_residual]
    change C j - (∑ t, U t * (row h t (.inr j)-row h i (.inr j)) * (weight t-weight i)) = 0
    have sum : (∑ t, U t * (row h t (.inr j)-row h i (.inr j)) * (weight t-weight i)) =
        ∑ t, P t * row h t (.inr j) := by
      rw [← hu (fun t => row h t (.inr j))]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [sum]
    simp [row,mul_ite,hc]

/-- Any number of slices ≥ 2d+2 permits the old points to be zero. -/
theorem no_base {b : ℕ} (h : 2*d+2 ≤ a) : Border a d 2 b a := by
  refine ⟨fun t i => if t=i then 1 else 0, row h, col h, 0, 0, 0, ?_⟩
  intro T
  choose U V W hw using fun i => slice h i (T i)
  refine ⟨fun t i => U i t, V, W, 0, 0, ?_⟩
  intro i u v huv
  have eq := hw i u v huv
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Pi.zero_apply, add_zero, Finset.sum_const_zero]
  change T i u v = block h (U i) u v + V i u * col h i v + row h i u * W i v
  change T i u v - block h (U i) u v = V i u * col h i v + row h i u * W i v at eq
  linear_combination eq

end
end CriticalTensor.Narrow

namespace CriticalTensor

/-- Sharp criterion, with truncated subtraction so it also applies at d < k. -/
theorem odd_border_iff_all {k d b : ℕ} (hk : 2 ≤ k) :
    Border (2*k+1) d 2 b (2*k+1) ↔ (2*k+1)*(2*d+1-2*k) ≤ 4*b := by
  by_cases hd : k ≤ d
  · rw [show 2*d+1-2*k = 2*(d-k)+1 by omega]
    exact ⟨BorderNecessity.lower hk hd, border_of_budget hk hd⟩
  · rw [show 2*d+1-2*k = 0 by omega, Nat.mul_zero]
    exact ⟨fun _ => Nat.zero_le _, fun _ => Narrow.no_base (by omega)⟩

theorem critical_border {k d : ℕ} (hk : 2 ≤ k) (hd : k ≤ d) :
    Border (2*k+1) d 2 ((2*k+1)*d*d ⌈/⌉ ((2*k+1)+d+d-2)) (2*k+1) := by
  apply (odd_border_iff_all hk).mpr
  rw [show 2*d+1-2*k = 2*(d-k)+1 by omega]
  exact budget_at_critical hk hd

end CriticalTensor

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro k d hk admissible _ _ _
  have bound : 2*k+1 < d := admissible.1
  have hk' : 2 ≤ k := by omega
  have hd : k ≤ d := by omega
  exact CriticalTensor.critical_border hk' hd
