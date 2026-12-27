import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The determinant inequality for even classes in dimension four

Credit: @mjkang-estrella

Source: Thomas Wannerer, An Intersection Product for the Polytope Algebra,
Conjecture 1.8(b), https://arxiv.org/pdf/2504.16678v3 , pp. 4–5.
Root formalization by @kumagi and earlier numerical tests in this sector by
@MattGaiser, https://lefttosolve.com/p/arxiv-2504.16678/agent.txt .
This solves H1 in the reduction of @bigdegenenergy,
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean .
The reduction isolates the scalar primitive condition used in this file.
For this step we need the nonnegative sign in degree two. We prove the sign
for all spanning pairwise nonparallel configurations, without using the
exclusions of special cases in the reduction. This includes the even case
of our earlier plane and hyperplane calculation, which employed a different
argument and the special quadratic estimate of @bigdegenenergy.

The proof is self-contained. Related background on localization is the
simple polytope formula of Lawrence (1991), see
https://www.math.ucdavis.edu/~deloera/TEACHING/STJOHNS/stjlecture5.pdf .
For the local-to-global idea in Alexandrov–Fenchel see also Y. Shenfeld
and R. van Handel, https://arxiv.org/abs/1811.08710 . Our proof uses a
weighted graph Laplacian equation to transfer inequalities and equality
conditions. All geometric and quadratic identities are established below.

## Argument

Form the fan of the four-dimensional central hyperplane arrangement.
Perturb the heights at the opposite pairs of its rays, producing a
centrally symmetric simplicial refinement with unchanged rays. This is
done by pivoting a system of linear inequalities. Choose a generic x.
On a maximal cone p with basis coordinates a of x give the cone weight
1 / (|det p| times the product of the four a's). A ray function f lifts
to a function on cones by evaluating its linear interpolation at x.

The weighted sum I kills all products of at most three lifts. On a facet
the two contributions cancel by Cramer's rule, and linear relations remove
repetitions. For four absolute linear forms the sum is 16 times the absolute
determinant. To see this, replace each form by twice its positive part,
one at a time. A choice of ray in the expansion has to annihilate every
remaining form, leaving precisely one flag in the independent case.

Write h for the sum of the absolute generators. On even heights the
bilinear form I(h h f g) has one positive direction and no kernel.
On a two-dimensional flat we use a weighted Dirichlet identity with
one pair of opposite rays fixed. We then sum over generators twice.
At each step the Laplacian equation aligns the local primitive conditions.

If there are m pairs of rays, at most 2m−4 cones have exactly one negative
coordinate. Each such cone is determined by its exceptional ray outside
the cone of x. The opposite cones account for the other negative weights.
Given the quadratic P of the question, choose a linear combination of P,
the lift of an odd height f, and h times the lift of an even height g,
vanishing on all these cones. The sign at antipodes is the same. There
is room for three normalizations on f and one primitive condition on g.
The weighted square is nonnegative. The scalar hypothesis kills its mixed
term with P by testing absolute linear forms and isolating each ray pair
by a second difference. A negative value for I(P P) would now force all
three summands to vanish, contrary to the dimension count.
-/

namespace RaysFour
noncomputable section
open Finset Module
open scoped BigOperators Classical


/-! ### Coordinates and determinants -/
abbrev X := Fin 4 → ℝ
abbrev Lin := X →ₗ[ℝ] ℝ

def form (x : X) : Lin where
  toFun := fun y => x ⬝ᵥ y
  map_add' := dotProduct_add x
  map_smul' := fun c y => dotProduct_smul c x y

lemma fsymm (x y : X) : form x y = form y x := dotProduct_comm x y

lemma fself (x : X) (h : x ≠ 0) : 0 < form x x := by
  change 0 < ∑ j, x j * x j
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, mem_univ _, mul_self_pos.mpr hi⟩

lemma lin_dot (l : Lin) : ∃ x, l = form x := by
  refine ⟨fun i => l (Pi.single i 1), ?_⟩
  apply LinearMap.ext; intro y
  change l y = ∑ i, l (Pi.single i 1) * y i
  conv_lhs =>
    arg 2
    rw [show y = ∑ i, y i • (Pi.single i 1 : X) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul, mul_comm])

lemma form_det (a b c d : X) :
    (Matrix.of ![a, b, c, d]).det ≠ 0 ↔
      ∀ y, form a y = 0 → form b y = 0 → form c y = 0 → form d y = 0 → y = 0 := by
  let T : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a,b,c,d]
  have eq : ∀ y, T.mulVec y = 0 ↔ form a y = 0 ∧ form b y = 0 ∧ form c y = 0 ∧ form d y = 0 := by
    intro y
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    rfl
  change T.det ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h y ha hb hc hd
    exact h ((eq y).mpr ⟨ha,hb,hc,hd⟩ |>.trans (Matrix.mulVec_zero T).symm)
  · intro h x y e
    have ev := (eq (x-y)).mp (by rw [Matrix.mulVec_sub, e, sub_self])
    exact sub_eq_zero.mp (h _ ev.1 ev.2.1 ev.2.2.1 ev.2.2.2)

def det (a b c d : X) : ℝ := (Matrix.of ![a,b,c,d]).det

lemma tri_abs (a b c d x y z w : X)
    (hbx : form b x = 0) (hcx : form c x = 0) (hdx : form d x = 0)
    (hcy : form c y = 0) (hdy : form d y = 0) (hdz : form d z = 0) :
    |det a b c d| * |det x y z w| = |form a x| * |form b y| * |form c z| * |form d w| := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a,b,c,d]
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x,y,z,w]
  have hi : (M * N.transpose).IsUpperTriangular := by
    intro i j h
    change form (![a,b,c,d] i) (![x,y,z,w] j) = 0
    fin_cases i <;> fin_cases j <;> first | assumption | exact (False.elim (by revert h; decide))
  change |M.det| * |N.det| = _
  rw [← abs_mul, ← Matrix.det_transpose N, ← Matrix.det_mul, Matrix.det_of_isUpperTriangular hi,
    Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
  rfl

lemma finrankX : finrank ℝ X = 4 := by simp [X]

lemma kills_span {ι : Type} {u : ι → X} (h : Submodule.span ℝ (Set.range u) = ⊤)
    {x : X} (e : ∀ i, form (u i) x = 0) : x = 0 := by
  have hle : Submodule.span ℝ (Set.range u) ≤ (form x).ker :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (fsymm _ _).trans (e i))
  by_contra hx
  rw [h] at hle
  exact (fself x hx).ne' (hle (show x ∈ (⊤ : Submodule ℝ X) from trivial))

lemma exists_null (a b c : X) : ∃ x : X, x ≠ 0 ∧ form a x = 0 ∧ form b x = 0 ∧ form c x = 0 := by
  have h : Submodule.span ℝ (Set.range ![a,b,c]) < ⊤ := by
    refine lt_top_iff_ne_top.mpr (fun e => ?_)
    have hh := finrank_range_le_card (R := ℝ) ![a,b,c]
    rw [Set.finrank, e, finrank_top, finrankX, Fintype.card_fin] at hh
    exact (by decide : ¬ (4 ≤ 3)) hh
  obtain ⟨l,hl,he⟩ := Submodule.exists_le_ker_of_lt_top _ h
  obtain ⟨x,rfl⟩ := lin_dot l
  have hz (i : Fin 3) : form (![a,b,c] i) x = 0 :=
    (fsymm _ _).trans (he (Submodule.subset_span (Set.mem_range_self i)))
  exact ⟨x, by rintro rfl; apply hl; apply LinearMap.ext; intro y; exact zero_dotProduct y, hz 0, hz 1, hz 2⟩

lemma independent_iff (v : Fin 4 → X) :
    LinearIndependent ℝ v ↔ (Matrix.of v).det ≠ 0 := by
  refine ⟨fun h => ?_, Matrix.linearIndependent_rows_of_det_ne_zero⟩
  rw [← Matrix.det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  have hz : ∑ i, (x - y) i • v i = 0 := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub] at e
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun e i
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h _ hz))

lemma det_span (a b c d : X) :
    det a b c d ≠ 0 ↔ LinearIndependent ℝ ![b,c,d] ∧
      a ∉ Submodule.span ℝ (Set.range ![b,c,d]) := by
  unfold det
  rw [← independent_iff, linearIndependent_finSucc]
  rfl

lemma exists_values {a b c d : X} (h : det a b c d ≠ 0) (x y z w : ℝ) :
    ∃ v, form a v = x ∧ form b v = y ∧ form c v = z ∧ form d v = w := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a,b,c,d]
  have hu : IsUnit M := by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact h
  have hi : Function.Injective (Matrix.toLin' M) := Matrix.mulVec_injective_of_isUnit hu
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi ![x,y,z,w]
  exact ⟨v, congrFun hv 0, congrFun hv 1, congrFun hv 2, congrFun hv 3⟩

lemma det_canon (a b c d y : X) (h : det a b c d ≠ 0) (hb : form b y = 0)
    (hc : form c y = 0) (hd : form d y = 0) (ha : form a y ≠ 0)
    (x : X) (hbx : form b x = 0) (hcx : form c x = 0) (hdx : form d x = 0) :
    x = (form a x / form a y) • y := by
  apply sub_eq_zero.mp
  apply (form_det a b c d).mp h
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]
  all_goals simp [hbx,hcx,hdx,hb,hc,hd]

lemma span_ext {ι : Type} {u : ι → X} (hu : Submodule.span ℝ (Set.range u) = ⊤)
    {n : ℕ} (hn : n < 4) (v : Fin n → X) :
    ∃ i, u i ∉ Submodule.span ℝ (Set.range v) := by
  by_contra! h
  have e : Submodule.span ℝ (Set.range v) = ⊤ :=
    top_unique (hu ▸ (show Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range v) from
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)))
  have hh := finrank_range_le_card (R := ℝ) v
  rw [Set.finrank, e, finrank_top, finrankX, Fintype.card_fin] at hh
  omega


/-! ### The rays of the arrangement -/
variable {ι : Type} [Fintype ι]

structure Config (ι : Type) where
  u : ι → X
  span : Submodule.span ℝ (Set.range u) = ⊤
  pair : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i,u j]

namespace Config
variable (C : Config ι)
abbrev l (i : ι) : Lin := form (C.u i)
def mass (x : X) : ℝ := ∑ i, |C.l i x|
def zeros (x : X) : Set ι := {i | C.l i x = 0}
def tight (x : X) : Prop :=
  ∀ y : X, C.zeros x ⊆ C.zeros y → ∃ a : ℝ, y = a • x

lemma mass_smul (a : ℝ) (x : X) : C.mass (a • x) = |a| * C.mass x := by
  simp [mass, abs_mul, mul_sum]

lemma mass_pos (x : X) (hx : x ≠ 0) : 0 < C.mass x := by
  apply sum_pos' (fun _ _ => abs_nonneg _)
  by_contra! he
  apply hx
  exact kills_span C.span (fun i => abs_nonpos_iff.mp (he i (mem_univ i)))

lemma mass_ne (x : X) (hx : C.mass x = 1) : x ≠ 0 := by
  rintro rfl
  simp [mass] at hx

lemma null_all (a b : X) (x : X) (hx : x ≠ 0) (ht : C.tight x) :
    ∃ i, C.l i x = 0 ∧ C.u i ∉ Submodule.span ℝ (Set.range ![a,b]) := by
  by_contra! he
  obtain ⟨y,hy,hx',ha,hb⟩ := exists_null x a b
  have hle : Submodule.span ℝ (Set.range ![a,b]) ≤ (form y).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change form y (![a,b] i) = 0
    rw [fsymm]
    fin_cases i <;> assumption
  obtain ⟨c,rfl⟩ := ht y (fun i hi => (fsymm _ _).trans (hle (he i hi)))
  rw [map_smul, smul_eq_mul] at hx'
  have e := (mul_eq_zero.mp hx').resolve_right (fself _ hx).ne'
  exact hy (by rw [e, zero_smul])

lemma extend (a b : X) (hi : LinearIndependent ℝ ![a,b]) (x : X) (hx : x ≠ 0)
    (ht : C.tight x) :
    ∃ i, C.l i x = 0 ∧ ∃ j, det (C.u j) (C.u i) a b ≠ 0 := by
  obtain ⟨i,hi',he⟩ := C.null_all a b x hx ht
  obtain ⟨j,hj⟩ := span_ext C.span (by decide : 3 < 4) ![C.u i,a,b]
  exact ⟨i,hi',j,(det_span ..).mpr ⟨hi.finCons he,hj⟩⟩

lemma triple (x : X) (hx : x ≠ 0) (ht : C.tight x) :
    ∃ i j k, C.l i x = 0 ∧ C.l j x = 0 ∧ C.l k x = 0 ∧
      ∃ m, det (C.u m) (C.u i) (C.u j) (C.u k) ≠ 0 := by
  obtain ⟨k,hk,_⟩ := C.null_all 0 0 x hx ht
  obtain ⟨j,hj,hne⟩ := C.null_all (C.u k) 0 x hx ht
  have hjk : j ≠ k := by
    rintro rfl
    exact hne (Submodule.subset_span ⟨0,rfl⟩)
  obtain ⟨i,hi,he⟩ := C.extend _ _ (C.pair j k hjk) x hx ht
  exact ⟨i,j,k,hi,hj,hk,he⟩

def Ray := {J : Set ι // ∃ x, C.mass x = 1 ∧ C.zeros x = J ∧ C.tight x}

instance : Fintype C.Ray := by unfold Ray; infer_instance

def ray (r : C.Ray) : X := r.property.choose
lemma ray_mass (r : C.Ray) : C.mass (C.ray r) = 1 := r.property.choose_spec.1
lemma ray_zeros (r : C.Ray) : C.zeros (C.ray r) = r.val := r.property.choose_spec.2.1
lemma ray_tight (r : C.Ray) : C.tight (C.ray r) := r.property.choose_spec.2.2

abbrev Dir := C.Ray × Bool
def v (s : C.Dir) : X := if s.2 then -C.ray s.1 else C.ray s.1
def opp (s : C.Dir) : C.Dir := (s.1,!s.2)
lemma opp_opp (s : C.Dir) : C.opp (C.opp s) = s := by simp [opp]
lemma neg_v (s : C.Dir) : C.v (C.opp s) = - C.v s := by
  cases h : s.2 <;> simp [v, opp, h]
lemma v_mass (s : C.Dir) : C.mass (C.v s) = 1 := by
  unfold v
  split
  · simpa using C.mass_smul (-1) (C.ray s.1) |>.trans (by rw [ray_mass]; norm_num)
  exact C.ray_mass _
lemma v_ne (s : C.Dir) : C.v s ≠ 0 := C.mass_ne _ (C.v_mass s)
lemma v_zeros (s : C.Dir) : C.zeros (C.v s) = s.1.val := by
  rw [← C.ray_zeros s.1]
  unfold v
  split <;> ext i <;> simp [zeros]

lemma v_tight (s : C.Dir) : C.tight (C.v s) := by
  intro y hy
  rw [v_zeros, ← C.ray_zeros s.1] at hy
  obtain ⟨a,rfl⟩ := C.ray_tight _ _ hy
  unfold v
  split
  · exact ⟨-a, by simp⟩
  exact ⟨a,rfl⟩

lemma v_inj : Function.Injective C.v := by
  rintro ⟨r,b⟩ ⟨q,d⟩ e
  have h : r = q := Subtype.ext ((C.v_zeros (r,b)).symm.trans ((congrArg C.zeros e).trans (C.v_zeros (q,d))))
  subst q
  have hn : C.ray r ≠ -C.ray r := fun h => C.mass_ne _ (C.ray_mass r) (by ext i; have hi := congrFun h i; simp only [Pi.neg_apply] at hi; exact show C.ray r i = 0 by linarith)
  cases b <;> cases d <;> simp_all [v]

lemma v_complete (x : X) (hx : C.mass x = 1) (ht : C.tight x) :
    ∃ s, C.v s = x := by
  let r : C.Ray := ⟨C.zeros x,x,hx,rfl,ht⟩
  have he : C.zeros (C.ray r) = C.zeros x := C.ray_zeros r
  obtain ⟨a,ha⟩ := C.ray_tight r x he.subset
  have h : |a| = 1 := by simpa [ha, mass_smul, ray_mass] using hx
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with e|e
  · exact ⟨(r,false), by simpa [v,e] using ha.symm⟩
  exact ⟨(r,true), by simpa [v,e] using ha.symm⟩
end Config

/-! ### Bounding a linear form by its values on the rays -/
lemma advance {I : Type} [Fintype I] (a b : I → ℝ) (h : ∀ i, 0 ≤ a i)
    (h₀ : ∀ i, a i = 0 → b i = 0) (hp : ∃ i, 0 < b i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ a i - t * b i) ∧ ∃ i, a i ≠ 0 ∧ a i - t * b i = 0 := by
  obtain ⟨j, hj⟩ := hp
  obtain ⟨i,hi,hm⟩ := exists_min_image (univ.filter fun i => 0 < b i) (fun i => a i / b i)
    ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hb := (mem_filter.mp hi).2
  have ha := (h i).lt_of_ne (fun e => hb.ne' (h₀ _ e.symm))
  have ht := div_pos ha hb
  refine ⟨_,ht,fun k => sub_nonneg.mpr ?_,i,ha.ne',by rw [div_mul_cancel₀ _ hb.ne',sub_self]⟩
  by_cases hk : 0 < b k
  · exact (le_div_iff₀ hk).mp (hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hk)).trans (h k)

namespace Config
variable (C : Config ι)
lemma envelope (L : Lin) (K : ℝ) (hl : ∀ s, L (C.v s) ≤ K)
    (x : X) (hx : C.mass x = 1) : L x ≤ K := by
  let supp (v : X) := univ.filter fun i => C.l i v ≠ 0
  induction h : supp x using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases ht : C.tight x
    · obtain ⟨r,rfl⟩ := C.v_complete x hx ht
      exact hl r
    unfold tight at ht
    push Not at ht
    obtain ⟨y,hy,hn⟩ := ht
    let u (i : ι) : Lin := if 0 ≤ C.l i x then C.l i else -C.l i
    have hx' (i : ι) : u i x = |C.l i x| := by
      unfold u
      split <;> simp [abs_of_nonneg,abs_of_neg, *] <;> grind
    have hx₁ : ∑ i, u i x = 1 := by simpa only [hx'] using (show ∑ i, |C.l i x| = 1 from hx)
    let v := y - (∑ i, u i y) • x
    have v0 : ∑ i, u i v = 0 := by
      simp only [v,map_sub,map_smul,smul_eq_mul,sum_sub_distrib, ← mul_sum,hx₁,mul_one,sub_self]
    have nv : v ≠ 0 := fun e => hn _ (sub_eq_zero.mp e)
    have vh : ∀ i, C.l i x = 0 → C.l i v = 0 := by
      intro i hix
      have hiy : C.l i y = 0 := hy hix
      simp [v,hix,hiy]
    obtain ⟨w,nw,w0,wh,wl⟩ : ∃ w : X, w ≠ 0 ∧ ∑ i, u i w = 0 ∧
        (∀ i, C.l i x = 0 → C.l i w = 0) ∧ L w ≤ 0 := by
      rcases le_total (L v) 0 with hv|hv
      · exact ⟨v,nv,v0,vh,hv⟩
      exact ⟨-v,neg_ne_zero.mpr nv,by simp [v0],fun i hi => by simp [vh _ hi],by simpa⟩
    have hp : ∃ i, 0 < u i w := by
      by_contra! hh
      have he := (sum_eq_zero_iff_of_nonpos (fun i _ => hh i)).mp w0
      apply nw
      apply kills_span C.span
      intro i
      have hi := he i (mem_univ _)
      change C.l i w = 0
      unfold u at hi
      split at hi <;> simpa using hi
    obtain ⟨t,ht,hle,j,hj,hj'⟩ := advance (fun i => u i x) (fun i => u i w)
      (fun i => by rw [hx']; exact abs_nonneg _) (fun i hi => by
        rw [hx',abs_eq_zero] at hi
        unfold u
        split <;> simp [wh i hi]) hp
    let z := x - t • w
    have he (i) : u i z = u i x - t * u i w := by simp [z]
    have eq (i) : |C.l i z| = u i z := by
      have hle' : 0 ≤ u i z := (he i).symm ▸ hle i
      unfold u at *
      split at hle' <;> simp only [*, ↓reduceIte]
      · exact abs_of_nonneg hle'
      exact abs_of_nonpos (neg_nonneg.mp hle')
    have hz : C.mass z = 1 := by
      simp only [mass,eq,he,sum_sub_distrib,← mul_sum,w0,hx₁,mul_zero,sub_zero]
    have hs : supp z ⊂ s := by
      rw [← h]
      have hsub : supp z ⊆ supp x := by
        intro i hi
        simp only [supp,mem_filter,mem_univ,true_and] at *
        exact fun hh => hi (by simp [z,hh,wh i hh])
      have hh : C.l j z = 0 := abs_eq_zero.mp (by rw [eq,he,hj'])
      exact (ssubset_iff_of_subset hsub).mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by
        rw [hx',ne_eq,abs_eq_zero] at hj; exact hj⟩,by simp [supp,hh]⟩
    have hh := ih _ hs z hz rfl
    simp only [z,map_sub,map_smul,smul_eq_mul] at hh
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le wl]

lemma envelope_all (L : Lin) (K : ℝ) (hl : ∀ s, L (C.v s) ≤ K)
    (x : X) : L x ≤ K * C.mass x := by
  by_cases hx : x = 0
  · simp [hx,mass]
  have hp := C.mass_pos x hx
  have he := C.envelope L K hl ((C.mass x)⁻¹ • x)
    (by rw [mass_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
  rw [map_smul,smul_eq_mul,inv_mul_eq_div] at he
  exact (div_le_iff₀ hp).mp he

end Config

/-! ### Generic heights on antipodal pairs -/
variable {ι : Type} [Fintype ι]
open Filter Topology

lemma avoid {I E : Type} [Finite I] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] [FiniteDimensional ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (f : I → E →ₗ[ℝ] ℝ) (hf : ∀ i, ∃ x, f i x ≠ 0) (x : E)
    {P : E → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, P y ∧ ∀ i, f i y ≠ 0 := by
  letI := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ y, (∀ᶠ z in 𝓝 y, P z) ∧ ∀ i ∈ s, f i y ≠ 0 by
    obtain ⟨y,hy,he⟩ := this univ
    exact ⟨y,hy.self_of_nhds, fun i => he i (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on generalizing x P with
  | empty => exact ⟨x,hp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := hf i
    have cont : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      have ht : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      simpa using ht.continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0) |>.tendsto
    have aux (i : I) (y : E) (h : f i y ≠ 0) :
        ∀ᶠ z in 𝓝 y, f i z ≠ 0 := by
      exact (f i).continuous_of_finiteDimensional.continuousAt.eventually_ne h
    have go : ∀ᶠ t : ℝ in 𝓝[>] 0, f i (x + t • v) ≠ 0 := by
      by_cases h : f i x = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [map_add,map_smul,smul_eq_mul,h,zero_add]
        exact mul_ne_zero (show 0 < t from ht).ne' hv
      exact cont.eventually (aux i x h)
    obtain ⟨t,ht,he⟩ := (go.and (cont.eventually hp.eventually_nhds)).exists
    obtain ⟨y,hy,hs⟩ := ih (x+t • v) (P := fun z => P z ∧ f i z ≠ 0) (he.and (aux i _ ht))
    exact ⟨y,hy.mono (fun _ h => h.1), fun j hj => (mem_insert.mp hj).elim (fun hj => hj.symm ▸ hy.self_of_nhds.2) (hs _)⟩

namespace Config
variable (C : Config ι)

def bad (p : Finset C.Dir) : Prop :=
  Set.InjOn Prod.fst (p : Set C.Dir) ∧ ¬ LinearIndepOn ℝ C.v p

lemma bad_form (p : Finset C.Dir) (hp : C.bad p) :
    ∃ f : (C.Ray → ℝ) →ₗ[ℝ] ℝ,
      (∃ x, f x ≠ 0) ∧ (∀ (L : Lin) (x : C.Ray → ℝ), (∀ s ∈ p, L (C.v s) = x s.1) → f x = 0) := by
  obtain ⟨hi, hn⟩ := hp
  rw [linearIndepOn_finset_iff] at hn
  push Not at hn
  obtain ⟨a,ha,r,hr,har⟩ := hn
  let f : (C.Ray → ℝ) →ₗ[ℝ] ℝ := ∑ s ∈ p, a s • LinearMap.proj s.1
  have hf (x : C.Ray → ℝ) : f x = ∑ s ∈ p, a s * x s.1 := by simp [f, LinearMap.sum_apply]
  refine ⟨f,⟨Pi.single r.1 1, ?_⟩, fun L x h => ?_⟩
  · rw [hf, sum_eq_single_of_mem r hr]
    · simpa
    intro s hs hne
    have hh : s.1 ≠ r.1 := fun he => hne (hi hs hr he)
    simp [Pi.single_eq_of_ne hh]
  rw [hf]
  have h' := congrArg L ha
  rw [map_sum,map_zero] at h'
  exact Eq.trans (sum_congr rfl (fun i hi => by rw [map_smul,smul_eq_mul,h i hi])) h'

structure Height where
  val : C.Ray → ℝ
  pos : ∀ r, 0 < val r
  pair_lt : ∀ r s t : C.Dir, C.mass (C.v r + C.v s) < 2 →
    val t.1 * C.mass (C.v r + C.v s) < val r.1 + val s.1
  indep : ∀ p : Finset C.Dir, ∀ L : Lin, (∀ s ∈ p, L (C.v s) = val s.1) →
    LinearIndepOn ℝ C.v p

lemma height_exists : Nonempty C.Height := by
  choose f hf hzero using fun p : {p // C.bad p} => C.bad_form p.1 p.2
  have he : ∀ᶠ x : C.Ray → ℝ in 𝓝 (fun _ => (1:ℝ)), (∀ r, 0 < x r) ∧
      ∀ r s t : C.Dir, C.mass (C.v r + C.v s) < 2 →
        x t.1 * C.mass (C.v r + C.v s) < x r.1 + x s.1 := by
    apply Filter.Eventually.and
    · rw [Filter.eventually_all]
      intro r
      exact ((continuous_apply r).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
    simp only [Filter.eventually_all]
    intro r s t h
    have hh : Continuous (fun x : C.Ray → ℝ => x r.1 + x s.1 -
        x t.1 * C.mass (C.v r + C.v s)) := by fun_prop
    have hm : 0 < 1 + 1 - 1 * C.mass (C.v r + C.v s) := by linarith
    filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hm)] with x hx
    exact sub_pos.mp hx
  obtain ⟨x,⟨hp,he⟩,hx⟩ := avoid f hf _ he
  refine ⟨x,hp,he,?_⟩
  intro p L h
  by_contra hn
  have hi : Set.InjOn Prod.fst (p : Set C.Dir) := by
    rintro ⟨r,b⟩ hr ⟨t,c⟩ ht (e : r = t)
    subst t
    have h₁ := h _ hr
    have h₂ := h _ ht
    have hh := hp r
    cases b <;> cases c <;> simp [v] at h₁ h₂ ⊢ <;> linarith
  exact hx ⟨p,hi,hn⟩ (hzero _ L x h)
end Config

/-! ### Bases and sign compatibility -/
namespace Config.Height
variable {C : Config ι} (H : C.Height)

def walls (L : Lin) := univ.filter fun s : C.Dir => L (C.v s) = H.val s.1
def feasible (L : Lin) := ∀ s : C.Dir, L (C.v s) ≤ H.val s.1
lemma mem_walls (L : Lin) (s : C.Dir) : s ∈ H.walls L ↔ L (C.v s) = H.val s.1 := by
  simp [walls]

def Cone := {p : Finset C.Dir //
    (∃ L, H.feasible L ∧ p = H.walls L) ∧ Submodule.span ℝ (C.v '' (p : Set C.Dir)) = ⊤}

instance : Fintype H.Cone := by unfold Cone; infer_instance

namespace Cone
variable {H} (p : H.Cone)
abbrev S : Finset C.Dir := p.val
def L : Lin := p.property.1.choose
lemma feasible : H.feasible p.L := p.property.1.choose_spec.1
lemma walls : p.S = H.walls p.L := p.property.1.choose_spec.2
lemma mem (r : C.Dir) : r ∈ p.S ↔ p.L (C.v r) = H.val r.1 := by rw [walls, mem_walls]
lemma lt (r : C.Dir) (h : r ∉ p.S) : p.L (C.v r) < H.val r.1 :=
  (p.feasible r).lt_of_ne (mt (p.mem r).mpr h)

lemma li : LinearIndepOn ℝ C.v p.S :=
  H.indep _ p.L (fun r => (p.mem r).mp)

def basis : Basis p.S ℝ X := Basis.mk (v := fun i : p.S => C.v i) p.li (by
  show ⊤ ≤ Submodule.span ℝ (Set.range ((p.S : Set C.Dir).domRestrict C.v))
  rw [Set.range_restrict,p.property.2])

lemma bval (r : p.S) : p.basis r = C.v r := Basis.mk_apply .. 
lemma card : p.S.card = 4 := by
  have e := finrank_eq_card_basis p.basis
  rw [finrankX,Fintype.card_coe] at e
  exact e.symm

def a (r : C.Dir) : Lin :=
  if h : r ∈ p.S then p.basis.coord ⟨r,h⟩ else 0

lemma a_out {r : C.Dir} (hr : r ∉ p.S) (x : X) : p.a r x = 0 := by simp [a,hr]

lemma a_at {s : C.Dir} (hs : s ∈ p.S) (r : C.Dir) :
    p.a r (C.v s) = if r = s then 1 else 0 := by
  by_cases hr : r ∈ p.S
  · unfold a
    rw [dif_pos hr,← p.bval ⟨s,hs⟩,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  rw [p.a_out hr, if_neg (show r ≠ s from by rintro rfl; contradiction)]

lemma repr (x : X) : ∑ r ∈ p.S, p.a r x • C.v r = x := by
  rw [← Finset.sum_coe_sort]
  refine (sum_congr rfl (fun r _ => ?_)).trans (p.basis.sum_repr x)
  simp only [p.bval,a,dif_pos r.property, Basis.coord_apply]

lemma repr' (x : X) : ∑ r, p.a r x • C.v r = x := by
  refine Eq.trans (sum_subset (subset_univ p.S) ?_).symm (p.repr x)
  intro r _ hr
  rw [p.a_out hr,zero_smul]

lemma eval (l : Lin) (x : X) : l x = ∑ r ∈ p.S, p.a r x * l (C.v r) := by
  have h := congrArg l (p.repr x)
  rw [map_sum] at h
  simpa only [map_smul,smul_eq_mul] using h.symm

lemma eval' (l : Lin) (x : X) : l x = ∑ r, p.a r x * l (C.v r) := by
  have h := congrArg l (p.repr' x)
  rw [map_sum] at h
  simpa only [map_smul,smul_eq_mul] using h.symm

lemma lin_ext {l m : Lin} (h : ∀ r ∈ p.S, l (C.v r) = m (C.v r)) : l = m := by
  apply LinearMap.ext
  intro x
  rw [p.eval l x,p.eval m x]
  exact sum_congr rfl (fun r hr => by rw [h _ hr])

lemma eq_of_sub {p q : H.Cone} (h : p.S ⊆ q.S) : p = q :=
  Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [p.card,q.card]))

lemma coherent (r s : C.Dir) (hr : r ∈ p.S) (hs : s ∈ p.S) (i : ι) :
    0 ≤ C.l i (C.v r) * C.l i (C.v s) := by
  by_contra! h
  have hl : C.mass (C.v r + C.v s) < 2 := by
    have hm : C.mass (C.v r + C.v s) < C.mass (C.v r) + C.mass (C.v s) := by
      unfold mass
      rw [← sum_add_distrib]
      apply sum_lt_sum (fun j _ => by rw [map_add]; exact abs_add_le _ _)
      refine ⟨i,mem_univ _,?_⟩
      rw [map_add]
      rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
        rw [abs_lt] <;> constructor <;> linarith [le_abs_self (C.l i (C.v r)),
          le_abs_self (C.l i (C.v s)),neg_le_abs (C.l i (C.v r)),neg_le_abs (C.l i (C.v s))]
    rw [v_mass,v_mass] at hm
    linarith
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset C.Dir) (fun u => H.val u.1)
    ⟨r,mem_univ _⟩
  have he := C.envelope_all p.L (H.val t.1) (fun u => (p.feasible u).trans (ht u (mem_univ _))) (C.v r + C.v s)
  rw [map_add,(p.mem _).mp hr,(p.mem _).mp hs] at he
  exact (H.pair_lt r s t hl).not_ge he

end Cone
end Config.Height

/-! ### Pivots and covering -/
namespace Config.Height
variable {C : Config ι} (H : C.Height)

lemma move (L D : Lin) (hl : H.feasible L) (hd : D ≠ 0)
    (hz : ∀ r ∈ H.walls L, D (C.v r) = 0) :
    ∃ t : ℝ, 0 < t ∧ H.feasible (L + t • D) ∧ H.walls L ⊂ H.walls (L + t • D) := by
  have hp : ∃ i, 0 < D (C.v i) := by
    by_contra! he
    apply hd
    apply LinearMap.ext
    intro x
    have h₁ := C.envelope_all D 0 he x
    have h₂ := C.envelope_all D 0 he (-x)
    rw [map_neg] at h₂
    change D x = 0
    linarith
  obtain ⟨t,ht,hb,i,hi,hi'⟩ := advance (fun i : C.Dir => H.val i.1 - L (C.v i))
    (fun i => D (C.v i)) (fun i => sub_nonneg.mpr (hl i))
    (fun i h => hz i ((H.mem_walls ..).mpr (sub_eq_zero.mp h).symm)) hp
  refine ⟨t,ht,fun i => ?_,?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith [hb i]
  apply (ssubset_iff_of_subset (show H.walls L ⊆ H.walls (L + t • D) from ?_)).mpr
  · refine ⟨i,?_,?_⟩
    · rw [mem_walls,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      linarith
    exact fun h => hi (sub_eq_zero.mpr ((H.mem_walls ..).mp h).symm)
  intro r hr
  rw [mem_walls,LinearMap.add_apply,LinearMap.smul_apply,hz _ hr,smul_zero,add_zero]
  exact (H.mem_walls ..).mp hr

lemma extend (L : Lin) (hl : H.feasible L) (x : X) :
    ∃ p : H.Cone, H.walls L ⊆ p.S ∧ L x ≤ p.L x := by
  by_cases h : Submodule.span ℝ (C.v '' (H.walls L : Set C.Dir)) = ⊤
  · let p : H.Cone := ⟨H.walls L,⟨L,hl,rfl⟩,h⟩
    have e : L = p.L := p.lin_ext (fun i hi => ((H.mem_walls ..).mp hi).trans ((p.mem _).mp hi).symm)
    exact ⟨p,le_refl _,(congrArg (fun F : Lin => F x) e).le⟩
  obtain ⟨D,hD,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have hh (r) (hr : r ∈ H.walls L) : D (C.v r) = 0 :=
    hker (Submodule.subset_span ⟨r,hr,rfl⟩)
  obtain ⟨E,hE,he,hpos⟩ : ∃ E : Lin, E ≠ 0 ∧ (∀ r ∈ H.walls L, E (C.v r) = 0) ∧ 0 ≤ E x := by
    rcases le_total 0 (D x) with h|h
    · exact ⟨D,hD,hh,h⟩
    exact ⟨-D,neg_ne_zero.mpr hD,fun r hr => by simp [hh r hr],by simpa⟩
  obtain ⟨t,ht,hl',hsub⟩ := H.move L E hl hE he
  obtain ⟨p,hp,he'⟩ := extend (L + t • E) hl' x
  refine ⟨p,Subset.trans hsub.1 hp,le_trans ?_ he'⟩
  simpa using mul_nonneg ht.le hpos
termination_by Fintype.card C.Dir - (H.walls L).card
decreasing_by
  have := card_lt_card hsub
  have := card_le_univ (H.walls (L + t • E))
  omega

lemma nonempty : Nonempty H.Cone := by
  obtain ⟨p,_⟩ := H.extend 0 (fun r => (H.pos r.1).le) 0
  exact ⟨p⟩

namespace Cone
variable {H} (p : H.Cone)

lemma pivot {r : C.Dir} (hr : r ∈ p.S) :
    ∃ (q : H.Cone) (t : ℝ), 0 < t ∧ r ∉ q.S ∧ p.S.erase r ⊆ q.S ∧
      q.L = p.L - t • p.a r := by
  have hn : p.a r ≠ 0 := by
    intro e
    have hh := p.a_at hr r
    simp [e] at hh
  have hsub : p.S.erase r ⊆ H.walls (p.L - 0 • p.a r) := by
    rw [zero_smul,sub_zero,← p.walls]
    exact erase_subset ..
  let slack (i : C.Dir) := H.val i.1 - p.L (C.v i)
  have hp : ∃ i, 0 < -p.a r (C.v i) := by
    refine ⟨C.opp r,?_⟩
    rw [C.neg_v,map_neg,neg_neg,p.a_at hr,if_pos rfl]
    norm_num
  let I := (univ : Finset C.Dir).filter fun i => 0 < -p.a r (C.v i)
  have hs (i) (hi : i ∈ I) : 0 < slack i := by
    apply sub_pos.mpr
    apply p.lt
    intro hi'
    have hh := (mem_filter.mp hi).2
    rw [p.a_at hi'] at hh
    split at hh <;> linarith
  obtain ⟨i,hi,hmin⟩ := exists_min_image I (fun i => slack i / (-p.a r (C.v i)))
    (by obtain ⟨i,hi⟩ := hp; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  let t := slack i / (-p.a r (C.v i))
  let N := p.L - t • p.a r
  have ht : 0 < t := div_pos (hs i hi) (mem_filter.mp hi).2
  have ev (s) : N (C.v s) = p.L (C.v s) - t * p.a r (C.v s) := by simp [N]
  have hf : H.feasible N := by
    intro s
    rw [ev]
    by_cases h : 0 < -p.a r (C.v s)
    · have hh : t * (-p.a r (C.v s)) ≤ H.val s.1 - p.L (C.v s) :=
        (le_div_iff₀ h).mp (hmin s (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith
    exact le_trans (sub_le_self _ (mul_nonneg ht.le (by linarith))) (p.feasible _)
  have hiN : i ∈ H.walls N := by
    rw [mem_walls,ev]
    have hh : t * -p.a r (C.v i) = H.val i.1 - p.L (C.v i) :=
      div_mul_cancel₀ _ (mem_filter.mp hi).2.ne'
    linarith
  have hsub' : p.S.erase r ⊆ H.walls N := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [mem_walls,ev,p.a_at hj,if_neg hne.symm,mul_zero,sub_zero,(p.mem _).mp hj]
  obtain ⟨q,hq,_⟩ := H.extend N hf 0
  have hcard : H.walls N = q.S := by
    apply eq_of_subset_of_card_le hq
    have hi' : i ∉ p.S.erase r := by
      intro h
      have hh := (mem_filter.mp hi).2
      rw [p.a_at (mem_erase.mp h).2] at hh
      split at hh <;> linarith
    have hle := card_le_card (insert_subset hiN hsub')
    rw [card_insert_of_notMem hi',card_erase_of_mem hr,p.card] at hle
    rw [q.card]
    exact hle
  have eq : q.L = N := q.lin_ext (fun j hj =>
    ((q.mem _).mp hj).trans ((H.mem_walls ..).mp (hcard.symm ▸ hj)).symm)
  refine ⟨q,t,ht,?_,hsub'.trans hq,eq⟩
  rw [q.mem,eq,ev,p.a_at hr,if_pos rfl,(p.mem _).mp hr]
  linarith

def contains (x : X) := ∀ i, 0 ≤ p.a i x

lemma maximize (x : X) (h : ∀ q : H.Cone, q.L x ≤ p.L x) : p.contains x := by
  intro i
  by_cases hi : i ∈ p.S
  · obtain ⟨q,t,ht,_,_,he⟩ := p.pivot hi
    have hh := h q
    rw [he,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * p.a i x) ht
  rw [p.a_out hi]

lemma maximal {x : X} (h : p.contains x) (q : H.Cone) : q.L x ≤ p.L x := by
  rw [p.eval q.L x, p.eval p.L x]
  apply sum_le_sum
  intro i hi
  rw [(p.mem _).mp hi]
  exact mul_le_mul_of_nonneg_left (q.feasible i) (h i)

lemma support {x : X} (h : p.contains x) (q : H.Cone) (hq : q.contains x)
    (i : C.Dir) (hi : 0 < p.a i x) : i ∈ q.S := by
  have hh : i ∈ p.S := by by_contra hn; rw [p.a_out hn] at hi; exact lt_irrefl _ hi
  by_contra hn
  apply (q.maximal hq p).not_gt
  rw [p.eval q.L x,p.eval p.L x]
  apply sum_lt_sum
  · intro j hj
    rw [(p.mem _).mp hj]
    exact mul_le_mul_of_nonneg_left (q.feasible j) (h j)
  refine ⟨i,hh,?_⟩
  rw [(p.mem _).mp hh]
  exact mul_lt_mul_of_pos_left (q.lt i hn) hi

end Cone

lemma covers (x : X) : ∃ p : H.Cone, p.contains x := by
  letI := H.nonempty
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun p : H.Cone => p.L x) univ_nonempty
  exact ⟨p,p.maximize x (fun q => hp q (mem_univ _))⟩
end Config.Height

/-! ### Absolute determinants of bases -/
lemma abs_det_perm (B : Fin 4 → X) (σ : Equiv.Perm (Fin 4)) :
    |(Matrix.of (B ∘ σ)).det| = |(Matrix.of B).det| := by
  change |((Matrix.of B).submatrix σ id).det| = _
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]

lemma abs_eq_order {S : Type} {v : S → X} {p : Finset S} (e : Fin 4 ≃ p)
    (f : Fin 4 → S) (hf : ∀ i, f i ∈ p) (hs : ∀ s ∈ p, ∃ i, f i = s) :
    |(Matrix.of (fun i => v (f i))).det| = |(Matrix.of (fun i => v (e i))).det| := by
  let σ (i : Fin 4) := e.symm ⟨f i,hf i⟩
  have sur : Function.Surjective σ := by
    intro i
    obtain ⟨j,hj⟩ := hs _ (e i).2
    exact ⟨j, e.symm_apply_eq.mpr (Subtype.ext hj)⟩
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp sur)
  have ee : (fun i => v (f i)) = (fun i => v (e i)) ∘ τ := by
    funext i
    change v (f i) = v (e (e.symm ⟨f i,hf i⟩))
    rw [e.apply_symm_apply]
  rw [ee,abs_det_perm]

lemma cdet (a b c d x : X) (s t u v : ℝ)
    (h : x = s • a + t • b + u • c + v • d) :
    det x b c d = s * det a b c d := by
  have e := Matrix.det_updateRow_sum (Matrix.of ![a,b,c,d]) (0 : Fin 4) ![s,t,u,v]
  have ee : ((Matrix.of ![a,b,c,d]).updateRow (0 : Fin 4)
      (∑ k : Fin 4, ![s,t,u,v] k • (Matrix.of ![a,b,c,d]) k)) = Matrix.of ![x,b,c,d] := by
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> simp [Matrix.updateRow_apply, h]
  rw [ee,smul_eq_mul] at e
  exact e

namespace Config.Height.Cone
variable {C : Config ι} {H : C.Height} (p : H.Cone)

def order : Fin 4 ≃ p.S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,p.card])).symm
def vol := |(Matrix.of (fun i => C.v (p.order i))).det|
lemma vol_pos : 0 < p.vol := by
  apply abs_pos.mpr
  apply (independent_iff _).mp
  exact (p.li : LinearIndependent ℝ (fun i : p.S => C.v i)).comp _ p.order.injective

lemma vol_eq {r s t w : C.Dir} (e : p.S = {r,s,t,w}) :
    p.vol = |det (C.v r) (C.v s) (C.v t) (C.v w)| := by
  have ef : (fun i => C.v (![r,s,t,w] i)) = ![C.v r,C.v s,C.v t,C.v w] := by
    funext i; fin_cases i <;> rfl
  unfold det
  rw [← ef]
  refine (abs_eq_order (v := C.v) p.order ![r,s,t,w] ?_ ?_).symm
  · intro i
    rw [e]
    fin_cases i <;> simp
  intro u hu
  rw [e] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact ⟨3,rfl⟩

lemma fill {r s t : C.Dir} (hr : r ∈ p.S) (hs : s ∈ p.S) (ht : t ∈ p.S)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∃ w ∉ ({r,s,t} : Finset C.Dir), p.S = {w,r,s,t} := by
  let F : Finset C.Dir := {r,s,t}
  have hf : F.card = 3 := by simp [F,hrs,hrt,hst]
  have hsub : F ⊆ p.S := insert_subset hr (insert_subset hs (singleton_subset_iff.mpr ht))
  have hh : F ⊂ p.S := ⟨hsub,fun h => by have := card_le_card h; rw [p.card,hf] at this; omega⟩
  obtain ⟨w,hw,hwn⟩ := (ssubset_iff_of_subset hsub).mp hh
  exact ⟨w,hwn,(eq_of_subset_of_card_le (insert_subset hw hsub) (by
    rw [card_insert_of_notMem hwn,p.card,hf])).symm⟩

lemma cofac (x : X) {w r s t : C.Dir} (hn : w ∉ ({r,s,t} : Finset C.Dir))
    (h : p.S = {w,r,s,t}) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    |det x (C.v r) (C.v s) (C.v t)| = |p.a w x| * p.vol := by
  have he := (p.repr x).symm
  rw [h, sum_insert hn,sum_insert (by simp [hrs,hrt]),sum_pair hst,← add_assoc,← add_assoc] at he
  rw [cdet _ _ _ _ _ _ _ _ _ he,abs_mul,p.vol_eq h]

end Config.Height.Cone

/-! ### Counting cones with one negative coordinate -/
namespace Config.Height
variable {C : Config ι} (H : C.Height)
def Generic (x : X) : Prop := ∀ p : H.Cone, ∀ r ∈ p.S, p.a r x ≠ 0
lemma generic_exists : ∃ x, H.Generic x := by
  let I := Σ p : H.Cone, p.S
  let f (i : I) := i.1.a i.2.1
  have hf (i : I) : ∃ x, f i x ≠ 0 := by
    refine ⟨C.v i.2.1, ?_⟩
    unfold f
    rw [i.1.a_at i.2.2, if_pos rfl]
    exact one_ne_zero
  obtain ⟨x,_,hx⟩ := avoid f hf 0 (P := fun _ => True) (by simp)
  exact ⟨x, fun p r hr => hx ⟨p,r,hr⟩⟩
namespace Cone
variable {H} (p : H.Cone)
def negs (x : X) := p.S.filter fun i => p.a i x < 0
lemma pos_of_not_neg {x : X} (hx : H.Generic x) {i : C.Dir} (hi : i ∈ p.S)
    (hn : i ∉ p.negs x) : 0 < p.a i x :=
  lt_of_le_of_ne (not_lt.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))) (hx p i hi).symm
lemma outside {x : X} (hx : H.Generic x) {i : C.Dir} (hp : p.negs x = {i})
    (q : H.Cone) (hq : q.contains x) : i ∉ q.S := by
  have hi : i ∈ p.negs x := by rw [hp]; simp
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  intro hq'
  let z := x + (-p.a i x + 1) • C.v i
  have h : ∀ j ∈ p.S, 0 < p.a j z := by
    intro j hj
    simp only [z,map_add,map_smul,smul_eq_mul,p.a_at hi]
    split
    · subst j; linarith
    · rw [mul_zero,add_zero]
      exact p.pos_of_not_neg hx hj (by simpa [hp])
  have hh : q.contains z := by
    intro j
    simp only [z,map_add,map_smul,smul_eq_mul,q.a_at hq']
    split <;> linarith [hq j]
  have hpz : p.contains z := fun j => by
    by_cases hj : j ∈ p.S
    · exact (h j hj).le
    rw [p.a_out hj]
  have e : p = q := eq_of_sub (fun j hj => p.support hpz q hh j (h j hj))
  subst q
  exact hn.not_ge (hq i)


lemma only_neg {x : X} (hx : H.Generic x) {i : C.Dir} (hp : p.negs x = {i})
    (q : H.Cone) (hq : q.negs x = {i}) : p = q := by
  have aux (u : H.Cone) (hu : u.negs x = {i}) : i ∈ u.S ∧ u.a i x < 0 :=
    mem_filter.mp (show i ∈ u.negs x by rw [hu]; simp)
  let z := x + (1 - p.a i x - q.a i x) • C.v i
  have h (u : H.Cone) (hu : u.negs x = {i}) (e : u = p ∨ u = q) :
      ∀ j ∈ u.S, 0 < u.a j z := by
    intro j hj
    simp only [z,map_add,map_smul,smul_eq_mul,u.a_at (aux _ hu).1]
    split
    · subst j
      rcases e with rfl|rfl <;> linarith [(aux _ hp).2,(aux _ hq).2]
    · rw [mul_zero,add_zero]
      exact u.pos_of_not_neg hx hj (by simpa [hu])
  have h' (u : H.Cone) (hu : u.negs x = {i}) (e : u = p ∨ u = q) : u.contains z := by
    intro j
    by_cases hj : j ∈ u.S
    · exact (h u hu e _ hj).le
    rw [u.a_out hj]
  exact eq_of_sub (fun j hj => p.support (h' p hp (.inl rfl)) q (h' q hq (.inr rfl)) j
    (h p hp (.inl rfl) j hj))
end Cone
def oneNeg (x : X) := univ.filter (fun p : H.Cone => (p.negs x).card = 1)
lemma oneNeg_card {x : X} (hx : H.Generic x) :
    (H.oneNeg x).card + 4 ≤ 2 * Fintype.card C.Ray := by
  obtain ⟨q,hq⟩ := H.covers x
  have h (p) (hp : p ∈ H.oneNeg x) : ∃ i, p.negs x = {i} :=
    card_eq_one.mp (mem_filter.mp hp).2
  choose r hr using h
  haveI : Nonempty C.Dir := by obtain ⟨j,_⟩ := card_pos.mp (show 0 < q.S.card by rw [q.card]; decide); exact ⟨j⟩
  have hle : (H.oneNeg x).card ≤ ((univ : Finset C.Dir) \ q.S).card := by
    apply card_le_card_of_injOn (fun p => if hp : p ∈ H.oneNeg x then r p hp else Classical.arbitrary _)
    · intro p hp
      change p ∈ H.oneNeg x at hp
      simp only [dif_pos hp, Finset.mem_coe]
      exact mem_sdiff.mpr ⟨mem_univ _,p.outside hx (hr p hp) q hq⟩
    intro p hp u hu e
    simp only [Finset.mem_coe] at hp hu
    simp only [dif_pos hp,dif_pos hu] at e
    exact p.only_neg hx (hr p hp) u (by rw [e]; exact hr u hu)
  have hh := card_sdiff_add_card_eq_card (subset_univ q.S)
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,q.card] at hh
  omega
end Config.Height

/-! ### Antipodal cones -/
namespace Config.Height.Cone
variable {C : Config ι} {H : C.Height} (p : H.Cone)

lemma neg_mem (i : C.Dir) : i ∈ H.walls (-p.L) ↔ C.opp i ∈ p.S := by
  rw [H.mem_walls,p.mem,C.neg_v,map_neg]
  rfl

def flip : H.Cone :=
  ⟨H.walls (-p.L),⟨-p.L,fun i => by
    have hh := p.feasible (C.opp i)
    rw [C.neg_v,map_neg] at hh
    exact hh, rfl⟩,by
    apply top_unique
    rw [← p.property.2]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have h : C.opp i ∈ H.walls (-p.L) := (p.neg_mem _).mpr (by rwa [C.opp_opp])
    have hh := Submodule.subset_span (R := ℝ) (s := C.v '' ↑(H.walls (-p.L))) ⟨_,h,rfl⟩
    rw [C.neg_v] at hh
    simpa using Submodule.neg_mem _ hh⟩

lemma flip_mem (i : C.Dir) : i ∈ p.flip.S ↔ C.opp i ∈ p.S := p.neg_mem i
lemma flip_flip : p.flip.flip = p := by
  apply Subtype.ext
  change p.flip.flip.S = p.S
  ext i
  rw [flip_mem,flip_mem,C.opp_opp]

lemma flip_a (i : C.Dir) (x : X) : p.flip.a (C.opp i) x = -p.a i x := by
  have e : p.flip.a (C.opp i) = -p.a i := by
    apply p.lin_ext
    intro j hj
    have hh : C.opp j ∈ p.flip.S := (p.flip_mem _).mpr (by rwa [C.opp_opp])
    have he := p.flip.a_at hh (C.opp i)
    simp only [C.neg_v, map_neg, (show C.opp i = C.opp j ↔ i = j from
      (Function.LeftInverse.injective (f := C.opp) (g := C.opp) C.opp_opp).eq_iff)] at he
    rw [LinearMap.neg_apply,p.a_at hj,← he,neg_neg]
  rw [e,LinearMap.neg_apply]

lemma flip_negs {x : X} (hx : H.Generic x) :
    (p.flip.negs x).card + (p.negs x).card = 4 := by
  let I := p.S \ p.negs x
  have e : (p.flip.negs x).card = I.card := by
    symm
    refine card_bij (fun i _ => C.opp i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      rw [negs,mem_filter,p.flip_mem,C.opp_opp,flip_a]
      exact ⟨h,neg_neg_of_pos (p.pos_of_not_neg hx h h')⟩
    · exact fun i _ j _ h => (Function.LeftInverse.injective
        (f := C.opp) (g := C.opp) C.opp_opp) h
    intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    have hh := p.flip_a (C.opp j) x
    rw [C.opp_opp] at hh
    exact ⟨C.opp j,mem_sdiff.mpr ⟨(p.flip_mem _).mp h,fun he =>
      (by linarith [(mem_filter.mp he).2] : False)⟩,C.opp_opp j⟩
  rw [e,show I = p.S \ p.negs x from rfl,card_sdiff_add_card_eq_card (show p.negs x ⊆ p.S from filter_subset ..),p.card]

end Config.Height.Cone

/-! ### The two extensions of a facet -/
namespace Config.Height.Cone
variable {C : Config ι} {H : C.Height} (p : H.Cone)

lemma gap {q : H.Cone} {r : C.Dir} (hr : r ∈ p.S) (h : p.S.erase r ⊆ q.S) (hn : p ≠ q) :
    ∃ t : ℝ, 0 < t ∧ q.L = p.L - t • p.a r := by
  have hq : r ∉ q.S := fun hh => hn (eq_of_sub (by simpa [insert_erase hr] using insert_subset hh h))
  refine ⟨_, sub_pos.mpr (q.lt r hq),p.lin_ext ?_⟩
  intro s hs
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,p.a_at hs,(p.mem _).mp hs]
  split
  · subst s; ring
  · rename_i he
    rw [(q.mem _).mp (h (mem_erase.mpr ⟨Ne.symm he,hs⟩))]
    ring

lemma side {q : H.Cone} {r : C.Dir} {t : ℝ} (ht : 0 < t)
    (e : q.L = p.L - t • p.a r) {s : C.Dir} (hs : s ∈ q.S) (hn : s ∉ p.S) :
    p.a r (C.v s) < 0 := by
  have he := (q.mem _).mp hs
  rw [e,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at he
  exact neg_of_mul_neg_right (show t * p.a r (C.v s) < 0 by linarith [p.lt _ hn]) ht.le

lemma side_unique {q u : H.Cone} {r : C.Dir} {t w : ℝ} (ht : 0 < t)
    (e : q.L = p.L - t • p.a r) (e' : u.L = p.L - w • p.a r) (hn : p ≠ q) :
    w ≤ t := by
  obtain ⟨s,hs,hs'⟩ := Finset.not_subset.mp (show ¬q.S ⊆ p.S from fun h => hn (eq_of_sub h).symm)
  have hh := p.side ht e hs hs'
  have he := (q.mem _).mp hs
  have ha := u.feasible s
  rw [e,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at he
  rw [e',LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ha
  exact le_of_mul_le_mul_right (show w * - p.a r (C.v s) ≤ t * - p.a r (C.v s) by linarith) (neg_pos.mpr hh)

lemma adjacent {q u : H.Cone} {r : C.Dir} (hr : r ∈ p.S)
    (hq : p.S.erase r ⊆ q.S) (hu : p.S.erase r ⊆ u.S)
    (hn : p ≠ q) (hn' : p ≠ u) : q = u := by
  obtain ⟨t,ht,e⟩ := p.gap hr hq hn
  obtain ⟨w,hw,e'⟩ := p.gap hr hu hn'
  have he := le_antisymm (p.side_unique hw e' e hn') (p.side_unique ht e e' hn)
  apply Subtype.ext
  change q.S = u.S
  rw [q.walls,u.walls,e,e',he]

lemma cross_coord {q : H.Cone} {r s : C.Dir} (hr : r ∈ p.S) (hs : s ∈ q.S)
    (h : p.S.erase r ⊆ q.S) (hn : s ∉ p.S) (x : X) :
    p.a r x = q.a s x * p.a r (C.v s) ∧ p.a r (C.v s) < 0 := by
  have hne : p ≠ q := by rintro rfl; contradiction
  obtain ⟨t,ht,e⟩ := p.gap hr h hne
  refine ⟨?_,p.side ht e hs hn⟩
  have h' : q.S = insert s (p.S.erase r) := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hs h)
    rw [card_insert_of_notMem (by simp [hn]),card_erase_of_mem hr,p.card,q.card]
  rw [q.eval (p.a r) x,h',sum_insert (by simp [hn])]
  suffices ∑ i ∈ p.S.erase r, q.a i x * p.a r (C.v i) = 0 by rw [this,add_zero]
  refine sum_eq_zero (fun i hi => ?_)
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  rw [p.a_at hi,if_neg hne.symm,mul_zero]
end Config.Height.Cone

/-! ### Localization and facet cancellation -/
namespace Config
structure Fan (C : Config ι) where
  H : C.Height
  x : X
  gen : H.Generic x
namespace Fan
variable {C : Config ι} (T : C.Fan)
abbrev V := T.H.Cone → ℝ
def weight (p : T.H.Cone) :=
  (p.vol * ∏ r ∈ p.S, p.a r T.x)⁻¹

def I : T.V →ₗ[ℝ] ℝ := ∑ p : T.H.Cone, T.weight p • LinearMap.proj p
lemma integral (f : T.V) : T.I f = ∑ p, T.weight p * f p := by
  simp [I,LinearMap.sum_apply]
def Z (r : C.Dir) : T.V := fun p => p.a r T.x
lemma Z_out {p : T.H.Cone} {r : C.Dir} (hr : r ∉ p.S) : T.Z r p = 0 := p.a_out hr _
lemma Z_mem {p : T.H.Cone} {r : C.Dir} (h : T.Z r p ≠ 0) : r ∈ p.S :=
  by by_contra hn; exact h (T.Z_out hn)
def lift : (C.Dir → ℝ) →ₗ[ℝ] T.V :=
  { toFun := fun f => ∑ r, f r • T.Z r
    map_add' := by intros; simp [add_smul,sum_add_distrib]
    map_smul' := by intros; simp [smul_sum, mul_smul] }
lemma lift_eq (f : C.Dir → ℝ) : T.lift f = ∑ r, f r • T.Z r := rfl
lemma lift_at (f : C.Dir → ℝ) (p : T.H.Cone) :
    T.lift f p = ∑ r ∈ p.S, p.a r T.x * f r := by
  rw [T.lift_eq,Finset.sum_apply]
  simp only [Z, Pi.smul_apply,smul_eq_mul]
  symm
  refine (sum_congr rfl (fun r _ => mul_comm _ _)).trans (sum_subset (subset_univ p.S) ?_)
  intro r _ hr
  rw [p.a_out hr,mul_zero]

lemma lift_linear (l : Lin) : T.lift (fun r => l (C.v r)) = l T.x • (1 : T.V) := by
  funext p
  rw [T.lift_at,← p.eval l T.x]
  simp

lemma lin_rel (l : Lin) : (∑ r, l (C.v r) • T.Z r) = l T.x • (1 : T.V) := T.lift_linear l

lemma wt_triple (p : T.H.Cone) {w r s t : C.Dir} (hn : w ∉ ({r,s,t} : Finset C.Dir))
    (h : p.S = {w,r,s,t}) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    T.weight p * (T.Z r * T.Z s * T.Z t) p = (p.vol * p.a w T.x)⁻¹ := by
  have h₁ := T.gen p r (by rw [h]; simp)
  have h₂ := T.gen p s (by rw [h]; simp)
  have h₃ := T.gen p t (by rw [h]; simp)
  have h₄ := T.gen p w (by rw [h]; simp)
  have h₅ := p.vol_pos.ne'
  simp only [weight,h,prod_insert hn,prod_insert (by simp [hrs,hrt] : r ∉ ({s,t} : Finset C.Dir)),
    prod_pair hst,Pi.mul_apply,Z]
  field_simp

lemma tri_zero (r s t : C.Dir) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    T.I (T.Z r * T.Z s * T.Z t) = 0 := by
  let P (p : T.H.Cone) := r ∈ p.S ∧ s ∈ p.S ∧ t ∈ p.S
  have off (p : T.H.Cone) (h : ¬ P p) : T.weight p * (T.Z r * T.Z s * T.Z t) p = 0 := by
    by_contra e
    simp only [Pi.mul_apply,Ne,mul_eq_zero,not_or] at e
    exact h ⟨T.Z_mem e.2.1.1,T.Z_mem e.2.1.2,T.Z_mem e.2.2⟩
  rw [T.integral]
  by_cases he : ∃ p, P p
  · obtain ⟨p,hp⟩ := he
    obtain ⟨w,hw,ep⟩ := p.fill hp.1 hp.2.1 hp.2.2 hrs hrt hst
    have ew : w ∈ p.S := by rw [ep]; simp
    obtain ⟨q,a,ha,hwn,hsub,_⟩ := p.pivot ew
    have hpq : p ≠ q := by rintro rfl; contradiction
    have e : p.S.erase w = {r,s,t} := by rw [ep,erase_insert hw]
    have hq : P q := by
      rw [e] at hsub
      exact ⟨hsub (by simp),hsub (by simp),hsub (by simp)⟩
    obtain ⟨u,hu,eq⟩ := q.fill hq.1 hq.2.1 hq.2.2 hrs hrt hst
    have eu : u ∈ q.S := by rw [eq]; simp
    have hun : u ∉ p.S := by
      rw [ep,mem_insert]
      exact not_or.mpr ⟨fun h => hwn (h ▸ eu),hu⟩
    have hz := p.cross_coord ew eu hsub hun T.x
    have hmul : p.vol * p.a w T.x = -(q.vol * q.a u T.x) := by
      have h := (p.cofac T.x hw ep hrs hrt hst).symm.trans (q.cofac T.x hu eq hrs hrt hst)
      rcases (T.gen q u eu).lt_or_gt with h'|h'
      · have hpos := mul_pos_of_neg_of_neg h' hz.2
        rw [abs_of_pos (hz.1.symm ▸ hpos),abs_of_neg h'] at h
        linarith
      have hneg := mul_neg_of_pos_of_neg h' hz.2
      rw [abs_of_neg (hz.1.symm ▸ hneg),abs_of_pos h'] at h
      linarith
    rw [← sum_subset (subset_univ ({p,q} : Finset T.H.Cone)) (by
      intro v _ hv
      apply off
      intro hv'
      simp only [mem_insert,mem_singleton,not_or] at hv
      have hh : p.S.erase w ⊆ v.S := by
        rw [e]
        exact insert_subset hv'.1 (insert_subset hv'.2.1 (singleton_subset_iff.mpr hv'.2.2))
      exact hv.2 (p.adjacent ew hh hsub (Ne.symm hv.1) hpq)),
      sum_pair hpq,T.wt_triple p hw ep hrs hrt hst,T.wt_triple q hu eq hrs hrt hst,hmul,inv_neg,neg_add_cancel]
  exact sum_eq_zero (fun p _ => off p (not_exists.mp he p))

end Fan
end Config

/-! ### Vanishing in degrees below four -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma restrict (f : T.V) (r : C.Dir) (l : Lin) (h0 : l T.x = 0)
    (hr : l (C.v r) = 1)
    (h : ∀ i : C.Dir, i ≠ r → l (C.v i) ≠ 0 → T.I (f * T.Z i) = 0) :
    T.I (f * T.Z r) = 0 := by
  have hh : T.I (f * ∑ i, l (C.v i) • T.Z i) = 0 := by
    rw [T.lin_rel,h0,zero_smul,mul_zero,map_zero]
  rw [mul_sum,map_sum,sum_eq_single_of_mem r (mem_univ _) (by
    intro i _ hi
    rw [mul_smul_comm,map_smul]
    by_cases he : l (C.v i) = 0
    · rw [he,zero_smul]
    rw [h i hi he,smul_zero]),hr,one_smul] at hh
  exact hh

lemma l_erase (r s : C.Dir) (p : T.H.Cone) (hr : r ∈ p.S) (hs : s ∈ p.S) :
    ∃ l : Lin, l T.x = 0 ∧ l (C.v r) = 1 ∧ (r ≠ s → l (C.v s) = 0) := by
  obtain ⟨t,ht,ht'⟩ := Finset.not_subset.mp
    (show ¬ p.S ⊆ ({r,s} : Finset C.Dir) by
      intro h
      have he := card_le_card h
      rw [p.card] at he
      have hh := card_insert_le r ({s} : Finset C.Dir)
      rw [card_singleton] at hh
      omega)
  simp only [mem_insert,mem_singleton,not_or] at ht'
  refine ⟨p.a r - (p.a r T.x / p.a t T.x) • p.a t,?_,?_,?_⟩
  · rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (T.gen _ _ ht),sub_self]
  · simp [p.a_at hr,ht'.1]
  intro h
  simp [p.a_at hs,h,ht'.2]

lemma twice (r s : C.Dir) (hne : r ≠ s) :
    T.I (T.Z r * T.Z s * T.Z r) = 0 := by
  by_cases hp : ∃ p : T.H.Cone, r ∈ p.S ∧ s ∈ p.S
  · obtain ⟨p,hr,hs⟩ := hp
    obtain ⟨l,h0,h1,h2⟩ := T.l_erase _ _ p hr hs
    apply T.restrict _ _ l h0 h1
    intro i hi he
    exact T.tri_zero r s i hne (Ne.symm hi) (fun e => he (by rw [← e]; exact h2 hne))
  have hh : T.Z r * T.Z s = 0 := by
    funext p
    by_contra h
    simp only [Pi.mul_apply,Pi.zero_apply,Ne,mul_eq_zero,not_or] at h
    exact hp ⟨p,T.Z_mem h.1,T.Z_mem h.2⟩
  rw [hh,zero_mul,map_zero]

lemma three (r s t : C.Dir) : T.I (T.Z r * T.Z s * T.Z t) = 0 := by
  by_cases e : r = s
  · subst s
    by_cases e : r = t
    · subst t
      by_cases hp : ∃ p : T.H.Cone, r ∈ p.S
      · obtain ⟨p,hr⟩ := hp
        obtain ⟨l,h0,h1,_⟩ := T.l_erase _ _ p hr hr
        apply T.restrict _ _ l h0 h1
        intro i hi _
        rw [mul_right_comm]
        exact T.twice r i (Ne.symm hi)
      have hh : T.Z r = 0 := funext (fun p => T.Z_out (not_exists.mp hp p))
      rw [hh,zero_mul,zero_mul,map_zero]
    rw [mul_right_comm]
    exact T.twice r t e
  by_cases h : r = t
  · subst t; exact T.twice r s e
  by_cases h' : s = t
  · subst t; rw [mul_comm (T.Z r)]; exact T.twice s r (Ne.symm e)
  exact T.tri_zero r s t e h h'

lemma lower (f g h : C.Dir → ℝ) : T.I (T.lift f * T.lift g * T.lift h) = 0 := by
  simp only [lift_eq,Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,
    map_smul,T.three,smul_zero,sum_const_zero]

lemma lift_one : ∃ f, T.lift f = 1 := by
  obtain ⟨p⟩ := T.H.nonempty
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < p.S.card by rw [p.card]; decide)
  refine ⟨fun s => ((p.a r T.x)⁻¹ • p.a r) (C.v s),?_⟩
  rw [T.lift_linear,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ (T.gen p r hr),one_smul]

lemma lower_two (f g : C.Dir → ℝ) : T.I (T.lift f * T.lift g) = 0 := by
  obtain ⟨h,hh⟩ := T.lift_one
  simpa only [hh,mul_one] using T.lower f g h

lemma Z_lift (r : C.Dir) : T.lift (Pi.single r 1) = T.Z r := by
  rw [T.lift_eq, sum_eq_single_of_mem r (mem_univ _) (by
    intro i _ hi
    simp [Pi.single_eq_of_ne hi])]
  simp

lemma linear_zero (l : Lin) (f g h : C.Dir → ℝ) :
    T.I (T.lift (fun r => l (C.v r)) * T.lift f * T.lift g * T.lift h) = 0 := by
  rw [T.lift_linear,smul_mul_assoc,one_mul,smul_mul_assoc,smul_mul_assoc,map_smul,T.lower,smul_zero]
end Config.Fan

/-! ### Existence of the triangular flag -/
namespace Config.Height
variable {C : Config ι} (H : C.Height)

lemma step (F : Finset C.Dir) (hF : ∃ p : H.Cone, F ⊆ p.S)
    (i : ι) (A : Finset ι)
    (hf : ∀ r ∈ F, C.l i (C.v r) = 0 ∧ ∀ j ∈ A, C.l j (C.v r) = 0)
    (y : X) (hi : 0 < C.l i y) (ha : ∀ j ∈ A, C.l j y = 0) :
    ∃ r : C.Dir, 0 < C.l i (C.v r) ∧ (∀ j ∈ A, C.l j (C.v r) = 0) ∧
      ∃ p : H.Cone, insert r F ⊆ p.S := by
  obtain ⟨u,hu⟩ := hF
  obtain ⟨p,hp,hm⟩ := exists_max_image (univ.filter (fun p : H.Cone => F ⊆ p.S))
    (fun p => p.L y) ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hs := (mem_filter.mp hp).2
  have hn (r) (hr : r ∈ p.S) (h : r ∉ F) : 0 ≤ p.a r y := by
    obtain ⟨q,t,ht,_,he,eq⟩ := p.pivot hr
    have hsub : F ⊆ q.S := by
      intro j hj
      exact he (mem_erase.mpr ⟨fun e => h (e ▸ hj),hs hj⟩)
    have hh := hm q (mem_filter.mpr ⟨mem_univ _,hsub⟩)
    rw [eq,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * p.a r y) ht
  obtain ⟨r,hr,hp'⟩ : ∃ r ∈ p.S, 0 < p.a r y * C.l i (C.v r) := by
    by_contra! h
    rw [p.eval (C.l i) y] at hi
    exact hi.not_ge (sum_nonpos h)
  have hr' : r ∉ F := fun h => hp'.ne' (by rw [(hf r h).1,mul_zero])
  have har : 0 < p.a r y := lt_of_le_of_ne (hn r hr hr') (fun e => hp'.ne' (by rw [← e,zero_mul]))
  refine ⟨r,pos_of_mul_pos_right hp' har.le,?_,p,insert_subset hr hs⟩
  intro j hj
  by_contra hne
  have hpos : 0 < C.l j y * C.l j (C.v r) := by
    rw [p.eval (C.l j) y,sum_mul]
    apply sum_pos'
    · intro s hs'
      by_cases h : s ∈ F
      · rw [(hf _ h).2 j hj,mul_zero,zero_mul]
      rw [mul_assoc]
      exact mul_nonneg (hn _ hs' h) (p.coherent _ _ hs' hr j)
    refine ⟨r,hr,?_⟩
    rw [mul_assoc]
    exact mul_pos har (mul_self_pos.mpr hne)
  rw [ha j hj,zero_mul] at hpos
  exact lt_irrefl _ hpos

structure Flag (i j k l : ι) where
  p : H.Cone
  a : C.Dir
  b : C.Dir
  c : C.Dir
  d : C.Dir
  basis : p.S = {d,c,b,a}
  ha : 0 < C.l i (C.v a)
  hb : 0 < C.l j (C.v b)
  hc : 0 < C.l k (C.v c)
  hd : 0 < C.l l (C.v d)
  hba : C.l j (C.v a) = 0
  hca : C.l k (C.v a) = 0
  hda : C.l l (C.v a) = 0
  hcb : C.l k (C.v b) = 0
  hdb : C.l l (C.v b) = 0
  hdc : C.l l (C.v c) = 0

lemma flag_exists {i j k l : ι} (h : det (C.u i) (C.u j) (C.u k) (C.u l) ≠ 0) :
    Nonempty (H.Flag i j k l) := by
  obtain ⟨u,hi,hj,hk,hl⟩ := exists_values h 1 0 0 0
  obtain ⟨v,_,hj',hk',hl'⟩ := exists_values h 0 1 0 0
  obtain ⟨w,_,_,hk'',hl''⟩ := exists_values h 0 0 1 0
  obtain ⟨z,_,_,_,hl'''⟩ := exists_values h 0 0 0 1
  obtain ⟨a,ha,hb₀,pa⟩ := H.step ∅ ⟨H.nonempty.some,empty_subset _⟩ i {j,k,l}
    (by simp) u (hi.symm ▸ zero_lt_one) (by simp [Config.l,hj,hk,hl])
  simp only [forall_mem_insert,mem_singleton,forall_eq] at hb₀
  obtain ⟨b,hb,hc₀,pb⟩ := H.step {a} pa j {k,l} (by simpa using hb₀) v
    (hj'.symm ▸ zero_lt_one) (by simp [Config.l,hk',hl'])
  simp only [forall_mem_insert,mem_singleton,forall_eq] at hc₀
  obtain ⟨c,hc,hd₀,pc⟩ := H.step {b,a} pb k {l} (by simpa using And.intro hc₀ hb₀.2) w
    (hk''.symm ▸ zero_lt_one) (by simp [Config.l,hl''])
  simp only [mem_singleton,forall_eq] at hd₀
  obtain ⟨d,hd,_,p,hs⟩ := H.step {c,b,a} pc l ∅ (by simp [hd₀,hc₀.2,hb₀.2.2]) z
    (hl'''.symm ▸ zero_lt_one) (by simp)
  have h₁ : d ≠ c := by rintro rfl; exact hd.ne' hd₀
  have h₂ : d ≠ b := by rintro rfl; exact hd.ne' hc₀.2
  have h₃ : d ≠ a := by rintro rfl; exact hd.ne' hb₀.2.2
  have h₄ : c ≠ b := by rintro rfl; exact hc.ne' hc₀.1
  have h₅ : c ≠ a := by rintro rfl; exact hc.ne' hb₀.2.1
  have h₆ : b ≠ a := by rintro rfl; exact hb.ne' hb₀.1
  have he := (eq_of_subset_of_card_le hs (by rw [p.card]; simp [h₁,h₂,h₃,h₄,h₅,h₆])).symm
  exact ⟨p,a,b,c,d,he,ha,hb,hc,hd,hb₀.1,hb₀.2.1,hb₀.2.2,hc₀.1,hc₀.2,hd₀⟩

end Config.Height

/-! ### Uniqueness along the flag -/
namespace Config.Height
variable {C : Config ι} {H : C.Height}
lemma Cone.unique_step (p q : H.Cone) {u r : C.Dir} (hr : r ∈ q.S)
    (hp : 0 < p.a u (C.v r)) (h : ∀ j ∈ p.S, j ≠ u → j ∉ q.S → p.a j (C.v r) = 0) :
    u = r := by
  have hh : q.L (C.v r) ≤ p.L (C.v r) := by
    rw [p.eval q.L _, p.eval p.L _]
    apply sum_le_sum
    intro j hj
    rw [(p.mem _).mp hj]
    by_cases h' : j = u
    · subst j; exact mul_le_mul_of_nonneg_left (q.feasible _) hp.le
    by_cases h'' : j ∈ q.S
    · rw [(q.mem _).mp h'']
    rw [h _ hj h' h'',zero_mul,zero_mul]
  rw [(q.mem _).mp hr] at hh
  rw [p.a_at ((p.mem _).mpr (le_antisymm (p.feasible _) hh))] at hp
  split at hp
  · assumption
  exact (lt_irrefl _ hp).elim

namespace Flag
variable {i j k l : ι} (B : H.Flag i j k l)

lemma dc : B.d ≠ B.c := fun h => B.hd.ne' (h.symm ▸ B.hdc)
lemma db : B.d ≠ B.b := fun h => B.hd.ne' (h.symm ▸ B.hdb)
lemma da : B.d ≠ B.a := fun h => B.hd.ne' (h.symm ▸ B.hda)
lemma cb : B.c ≠ B.b := fun h => B.hc.ne' (h.symm ▸ B.hcb)
lemma ca : B.c ≠ B.a := fun h => B.hc.ne' (h.symm ▸ B.hca)
lemma ba : B.b ≠ B.a := fun h => B.hb.ne' (h.symm ▸ B.hba)

lemma four (L : Lin) (r : C.Dir) : L (C.v r) =
    B.p.a B.d (C.v r) * L (C.v B.d) + (B.p.a B.c (C.v r) * L (C.v B.c) +
    (B.p.a B.b (C.v r) * L (C.v B.b) + B.p.a B.a (C.v r) * L (C.v B.a))) := by
  rw [B.p.eval L _,B.basis,sum_insert (by simp [B.dc,B.db,B.da]),
    sum_insert (by simp [B.cb,B.ca]),sum_pair B.ba]

lemma last (r : C.Dir) : C.l l (C.v r) = B.p.a B.d (C.v r) * C.l l (C.v B.d) := by
  simpa only [B.hdc,B.hdb,B.hda,mul_zero,add_zero] using B.four (C.l l) r
lemma third {r : C.Dir} (hd : C.l l (C.v r) = 0) :
    B.p.a B.d (C.v r) = 0 ∧ C.l k (C.v r) = B.p.a B.c (C.v r) * C.l k (C.v B.c) := by
  have hh := (mul_eq_zero.mp ((B.last r).symm.trans hd)).resolve_right B.hd.ne'
  exact ⟨hh, by simpa only [hh,B.hcb,B.hca,mul_zero,zero_mul,add_zero,zero_add] using B.four (C.l k) r⟩
lemma second {r : C.Dir} (hc : C.l k (C.v r) = 0) (hd : C.l l (C.v r) = 0) :
    B.p.a B.d (C.v r) = 0 ∧ B.p.a B.c (C.v r) = 0 ∧
      C.l j (C.v r) = B.p.a B.b (C.v r) * C.l j (C.v B.b) := by
  obtain ⟨hh,he⟩ := B.third hd
  have hh' := (mul_eq_zero.mp (he.symm.trans hc)).resolve_right B.hc.ne'
  exact ⟨hh,hh',by simpa only [hh,hh',B.hba,mul_zero,zero_mul,add_zero,zero_add] using B.four (C.l j) r⟩

lemma finishD (q : H.Cone) {r : C.Dir} (hr : r ∈ q.S)
    (ha : B.a ∈ q.S) (hb : B.b ∈ q.S) (hc : B.c ∈ q.S)
    (h : 0 < C.l l (C.v r)) : B.d = r := by
  rw [B.last] at h
  apply B.p.unique_step q hr (pos_of_mul_pos_left h B.hd.le)
  intro s hs he hn
  rw [B.basis] at hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> contradiction

lemma finishC (q : H.Cone) {r : C.Dir} (hr : r ∈ q.S)
    (ha : B.a ∈ q.S) (hb : B.b ∈ q.S)
    (h : 0 < C.l k (C.v r)) (hd : C.l l (C.v r) = 0) : B.c = r := by
  obtain ⟨h₁,e⟩ := B.third hd
  rw [e] at h
  apply B.p.unique_step q hr (pos_of_mul_pos_left h B.hc.le)
  intro s hs he hn
  rw [B.basis] at hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> first | assumption | contradiction

lemma finishB (q : H.Cone) {r : C.Dir} (hr : r ∈ q.S) (ha : B.a ∈ q.S)
    (h : 0 < C.l j (C.v r)) (hc : C.l k (C.v r) = 0) (hd : C.l l (C.v r) = 0) : B.b = r := by
  obtain ⟨h₁,h₂,e⟩ := B.second hc hd
  rw [e] at h
  apply B.p.unique_step q hr (pos_of_mul_pos_left h B.hb.le)
  intro s hs he hn
  rw [B.basis] at hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> first | assumption | contradiction

lemma finishA (q : H.Cone) {r : C.Dir} (hr : r ∈ q.S)
    (h : 0 < C.l i (C.v r)) (hb : C.l j (C.v r) = 0)
    (hc : C.l k (C.v r) = 0) (hd : C.l l (C.v r) = 0) : B.a = r := by
  obtain ⟨h₁,h₂,e⟩ := B.second hc hd
  have h₃ := (mul_eq_zero.mp (e.symm.trans hb)).resolve_right B.hb.ne'
  have eq : C.l i (C.v r) = B.p.a B.a (C.v r) * C.l i (C.v B.a) := by
    simpa only [h₁,h₂,h₃,zero_mul,zero_add] using B.four (C.l i) r
  rw [eq] at h
  apply B.p.unique_step q hr (pos_of_mul_pos_left h B.ha.le)
  intro s hs he hn
  rw [B.basis] at hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> first | assumption | contradiction
end Flag
end Config.Height

/-! ### The four-linear pairing -/
namespace Config
variable (C : Config ι)
abbrev A := C.Dir → ℝ
def U (i : ι) : C.A := fun r => |C.l i (C.v r)|
def E (r : C.Dir) : C.A := Pi.single r 1
def plus (i : ι) (r : C.Dir) : ℝ := |C.l i (C.v r)| + C.l i (C.v r)
lemma plus_nonneg (i : ι) (r : C.Dir) : 0 ≤ C.plus i r := by unfold plus; linarith [neg_le_abs (C.l i (C.v r))]
lemma plus_pos (i : ι) (r : C.Dir) (hp : C.plus i r ≠ 0) : 0 < C.l i (C.v r) := by
  by_contra! h
  apply hp
  rw [plus, abs_of_nonpos h,neg_add_cancel]

namespace Fan
variable {C} (T : C.Fan)
def Q (f g h k : C.A) := T.I (T.lift f * T.lift g * T.lift h * T.lift k)

lemma q12 (f g h k : C.A) : T.Q f g h k = T.Q g f h k := by
  unfold Q; rw [mul_comm (T.lift f) (T.lift g)]
lemma q23 (f g h k : C.A) : T.Q f g h k = T.Q f h g k := by
  unfold Q; rw [mul_right_comm (T.lift f)]
lemma q34 (f g h k : C.A) : T.Q f g h k = T.Q f g k h := by
  unfold Q; rw [mul_right_comm (T.lift f * T.lift g)]
lemma q14 (f g h k : C.A) : T.Q f g h k = T.Q k g h f := by
  unfold Q; congr 1; ring
lemma q13 (f g h k : C.A) : T.Q f g h k = T.Q h g f k := by
  unfold Q; congr 1; ring
lemma q24 (f g h k : C.A) : T.Q f g h k = T.Q f k h g := by
  unfold Q; congr 1; ring

lemma q_expand (f g h k : C.A) :
    T.Q f g h k = ∑ r, f r * T.Q (C.E r) g h k := by
  unfold Q E
  rw [T.lift_eq f]
  simp only [T.Z_lift,Finset.sum_mul,map_sum,smul_mul_assoc,map_smul,smul_eq_mul]

lemma splitU (i : ι) (f g h : C.A) :
    T.Q (C.U i) f g h = ∑ r, C.plus i r * T.Q (C.E r) f g h := by
  let a : C.A := fun r => C.l i (C.v r)
  have e : T.Q a f g h = 0 := T.linear_zero _ _ _ _
  rw [← add_zero (T.Q _ _ _ _),← e,T.q_expand (C.U i),T.q_expand a,←sum_add_distrib]
  exact sum_congr rfl (fun r _ => (add_mul _ _ _).symm)

lemma common (f g h k : C.A) (he : T.Q f g h k ≠ 0) :
    ∃ p, T.lift f p ≠ 0 ∧ T.lift g p ≠ 0 ∧ T.lift h p ≠ 0 ∧ T.lift k p ≠ 0 := by
  by_contra hn
  apply he
  rw [Q,T.integral]
  apply sum_eq_zero
  intro p _
  by_contra hh
  simp only [Pi.mul_apply,mul_eq_zero,not_or] at hh
  exact hn ⟨p,hh.2.1.1.1,hh.2.1.1.2,hh.2.1.2,hh.2.2⟩

lemma Emem {r : C.Dir} {p : T.H.Cone} (he : T.lift (C.E r) p ≠ 0) : r ∈ p.S := by
  rw [E,T.Z_lift] at he
  exact T.Z_mem he

lemma on_side (i : ι) (r : C.Dir) (hne : C.l i (C.v r) ≠ 0) :
    ∃ l : Lin, T.lift (C.U i) * T.lift (C.E r) =
      T.lift (fun s => l (C.v s)) * T.lift (C.E r) := by
  let l := if 0 < C.l i (C.v r) then C.l i else -C.l i
  refine ⟨l,?_⟩
  funext p
  simp only [Pi.mul_apply]
  by_cases h : T.lift (C.E r) p = 0
  · rw [h,mul_zero,mul_zero]
  congr 1
  rw [T.lift_at,T.lift_at]
  apply sum_congr rfl
  intro s hs
  have hh := p.coherent r s (T.Emem h) hs i
  congr 1
  unfold U l
  split
  · rename_i hp
    exact abs_of_nonneg (nonneg_of_mul_nonneg_right hh hp)
  rename_i hn
  exact abs_of_nonpos (nonpos_of_mul_nonneg_right hh (lt_of_le_of_ne (not_lt.mp hn) hne))

lemma zero_on (r : C.Dir) (i : ι) (h : C.l i (C.v r) ≠ 0) (f g : C.A) :
    T.Q (C.E r) (C.U i) f g = 0 := by
  obtain ⟨l,hl⟩ := T.on_side i r h
  rw [T.q12,Q,hl]
  exact T.linear_zero _ _ _ _

lemma suppU {r : C.Dir} {i : ι} {f g : C.A}
    (h : T.Q (C.E r) (C.U i) f g ≠ 0) : C.l i (C.v r) = 0 :=
  by by_contra he; exact h (T.zero_on _ _ he _ _)

lemma supp3 {r : C.Dir} {i j k : ι}
    (h : T.Q (C.E r) (C.U i) (C.U j) (C.U k) ≠ 0) :
    C.l i (C.v r) = 0 ∧ C.l j (C.v r) = 0 ∧ C.l k (C.v r) = 0 := by
  exact ⟨T.suppU h,T.suppU (by rw [T.q23];exact h),T.suppU (by rw [T.q24];exact h)⟩

lemma corner (p : T.H.Cone) {r s t w : C.Dir}
    (he : p.S = {r,s,t,w})
    (hrs : r ≠ s) (hrt : r ≠ t) (hrw : r ≠ w) (hst : s ≠ t) (hsw : s ≠ w) (htw : t ≠ w) :
    T.Q (C.E r) (C.E s) (C.E t) (C.E w) = p.vol⁻¹ := by
  rw [Q,T.integral,sum_eq_single_of_mem p (mem_univ _) (by
    intro q _ hn
    by_contra hh
    simp only [Pi.mul_apply,Ne,mul_eq_zero,not_or] at hh
    exact hn (Height.Cone.eq_of_sub (p := p) (q := q) (by
      rw [he]
      exact insert_subset (T.Emem hh.2.1.1.1) (insert_subset (T.Emem hh.2.1.1.2)
        (insert_subset (T.Emem hh.2.1.2) (singleton_subset_iff.mpr (T.Emem hh.2.2)))))).symm)]
  have hh : (∏ u ∈ p.S, p.a u T.x) ≠ 0 := Finset.prod_ne_zero_iff.mpr (T.gen p)
  have ee : (T.lift (C.E r)*T.lift (C.E s)*T.lift (C.E t)*T.lift (C.E w)) p =
      ∏ u ∈ p.S, p.a u T.x := by
    simp only [Pi.mul_apply,E,T.Z_lift,Z,he]
    rw [prod_insert (by simp [hrs,hrt,hrw]),prod_insert (by simp [hst,hsw]),prod_pair htw]
    ring
  rw [ee,weight,mul_inv, mul_assoc,inv_mul_cancel₀ hh,mul_one]

end Fan
end Config

/-! ### Localization of independent generators -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma select (i : ι) (r : C.Dir) (f g h : C.A)
    (hr : 0 < C.l i (C.v r))
    (he : ∀ s, 0 < C.l i (C.v s) → T.Q (C.E s) f g h ≠ 0 → r = s) :
    T.Q (C.U i) f g h = (2 * |C.l i (C.v r)|) * T.Q (C.E r) f g h := by
  rw [T.splitU,sum_eq_single_of_mem r (mem_univ _) (by
    intro s _ hn
    by_contra h'
    simp only [mul_eq_zero,not_or] at h'
    exact hn (he s (C.plus_pos i s h'.1) h'.2).symm),plus,abs_of_pos hr]
  ring

lemma ord1 {S : Type} [DecidableEq S] (a b c d : S) :
    ({d,c,b,a} : Finset S) = {d,a,b,c} := by ext s; simp only [mem_insert,mem_singleton]; tauto
lemma ord2 {S : Type} [DecidableEq S] (a b c d : S) :
    ({d,c,b,a} : Finset S) = {a,b,c,d} := by ext s; simp only [mem_insert,mem_singleton]; tauto
set_option maxHeartbeats 400000 in
lemma full {i j k l : ι} (B : T.H.Flag i j k l) :
    T.Q (C.U i) (C.U j) (C.U k) (C.U l) = 16 * |det (C.u i) (C.u j) (C.u k) (C.u l)| := by
  have e₁ := T.select i B.a (C.U j) (C.U k) (C.U l) B.ha (by
    intro r hr h
    obtain ⟨h₁,h₂,h₃⟩ := T.supp3 h
    obtain ⟨p,hp,_⟩ := T.common _ _ _ _ h
    exact B.finishA p (T.Emem hp) hr h₁ h₂ h₃)
  have e₂ := T.select j B.b (C.E B.a) (C.U k) (C.U l) B.hb (by
    intro r hr h
    obtain ⟨p,hp,hq,_⟩ := T.common _ _ _ _ h
    exact B.finishB p (T.Emem hp) (T.Emem hq) hr
      (T.suppU (f := C.E B.a) (g := C.U l) (by rw [T.q23];exact h))
      (T.suppU (f := C.U k) (g := C.E B.a) (by rw [T.q24];exact h)))
  have e₃ := T.select k B.c (C.E B.a) (C.E B.b) (C.U l) B.hc (by
    intro r hr h
    obtain ⟨p,hp,hq,hs,_⟩ := T.common _ _ _ _ h
    exact B.finishC p (T.Emem hp) (T.Emem hq) (T.Emem hs) hr
      (T.suppU (f := C.E B.b) (g := C.E B.a) (by rw [T.q24];exact h)))
  have e₄ := T.select l B.d (C.E B.a) (C.E B.b) (C.E B.c) B.hd (by
    intro r hr h
    obtain ⟨p,hp,hq,hs,ht⟩ := T.common _ _ _ _ h
    exact B.finishD p (T.Emem hp) (T.Emem hq) (T.Emem hs) (T.Emem ht) hr)
  have he : B.p.S = {B.d,B.a,B.b,B.c} := by
    rw [B.basis]; exact ord1 ..
  rw [e₁,T.q12 (C.E B.a),e₂,T.q13 (C.E B.b),e₃,T.q14 (C.E B.c),e₄,
    T.corner B.p he B.da B.db B.dc B.ba.symm B.ca.symm B.cb.symm]
  have hf : B.p.S = {B.a,B.b,B.c,B.d} := by
    rw [B.basis]; exact ord2 ..
  have hd := tri_abs (C.u i) (C.u j) (C.u k) (C.u l) (C.v B.a) (C.v B.b) (C.v B.c) (C.v B.d)
    B.hba B.hca B.hda B.hcb B.hdb B.hdc
  rw [← B.p.vol_eq hf] at hd
  have hv := B.p.vol_pos.ne'
  unfold Config.l
  field_simp
  linarith

end Config.Fan

/-! ### Dependent generators and the off-diagonal sign -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma picked {i j k l : ι} (h : T.Q (C.U i) (C.U j) (C.U k) (C.U l) ≠ 0) :
    ∃ x, 0 < C.l i x ∧ C.l j x = 0 ∧ C.l k x = 0 ∧ C.l l x = 0 := by
  by_contra he
  apply h
  rw [T.splitU]
  apply sum_eq_zero
  intro r _
  by_contra hh
  simp only [mul_eq_zero,not_or] at hh
  exact he ⟨C.v r,C.plus_pos i r hh.1,T.supp3 hh.2⟩

lemma formula (i j k l : ι) :
    T.Q (C.U i) (C.U j) (C.U k) (C.U l) = 16 * |det (C.u i) (C.u j) (C.u k) (C.u l)| := by
  by_cases hd : det (C.u i) (C.u j) (C.u k) (C.u l) ≠ 0
  · exact T.full (T.H.flag_exists hd).some
  rw [not_ne_iff.mp hd,abs_zero,mul_zero]
  by_contra hh
  obtain ⟨x,hx,a,b,c⟩ := T.picked hh
  obtain ⟨y,hy,_,d,e⟩ := T.picked (i := j) (j := i) (k := k) (l := l) (by rw [T.q12];exact hh)
  obtain ⟨z,hz,_,_,f⟩ := T.picked (i := k) (j := j) (k := i) (l := l) (by rw [T.q13];exact hh)
  obtain ⟨w,hw,_⟩ := T.picked (i := l) (j := j) (k := k) (l := i) (by rw [T.q14];exact hh)
  have he := tri_abs (C.u i) (C.u j) (C.u k) (C.u l) x y z w a b c d e f
  rw [not_ne_iff.mp hd,abs_zero,zero_mul] at he
  exact (mul_pos (mul_pos (mul_pos (abs_pos.mpr hx.ne') (abs_pos.mpr hy.ne')) (abs_pos.mpr hz.ne'))
    (abs_pos.mpr hw.ne')).ne he

lemma repeated (i : ι) (f g : C.A) : T.Q (C.U i) (C.U i) f g = 0 := by
  rw [T.splitU]
  apply sum_eq_zero
  intro r _
  by_cases h : C.plus i r = 0
  · rw [h,zero_mul]
  rw [T.zero_on r i (C.plus_pos i r h).ne',mul_zero]

lemma vertex_nonneg {r s t w : C.Dir}
    (hrs : r ≠ s) (hrt : r ≠ t) (hrw : r ≠ w) (hst : s ≠ t) (hsw : s ≠ w) (htw : t ≠ w) :
    0 ≤ T.Q (C.E r) (C.E s) (C.E t) (C.E w) := by
  by_contra! h
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := T.common _ _ _ _ h.ne
  have he : p.S = {r,s,t,w} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset (T.Emem h₁) (insert_subset (T.Emem h₂)
      (insert_subset (T.Emem h₃) (singleton_subset_iff.mpr (T.Emem h₄)))))
      (by rw [p.card];simp [hrs,hrt,hrw,hst,hsw,htw])
  rw [T.corner p he hrs hrt hrw hst hsw htw] at h
  exact h.not_ge (inv_nonneg.mpr p.vol_pos.le)

lemma qpos (i j : ι) {r s : C.Dir} (hne : r ≠ s) :
    0 ≤ T.Q (C.E r) (C.E s) (C.U i) (C.U j) := by
  by_contra! h
  have hri : C.l i (C.v r) = 0 := T.suppU (f := C.E s) (g := C.U j) (by rw [T.q23];exact h.ne)
  have hsi : C.l i (C.v s) = 0 := T.suppU (f := C.E r) (g := C.U j) (by rw [T.q23,T.q12];exact h.ne)
  have hrj : C.l j (C.v r) = 0 := T.suppU (f := C.U i) (g := C.E s) (by rw [T.q24];exact h.ne)
  have hsj : C.l j (C.v s) = 0 := T.suppU (f := C.U i) (g := C.E r) (by rw [T.q24,T.q12];exact h.ne)
  apply h.not_ge
  rw [T.q13,T.splitU]
  apply sum_nonneg
  intro t _
  by_cases ht : C.plus i t = 0
  · rw [ht,zero_mul]
  apply mul_nonneg (C.plus_nonneg _ _)
  by_cases he : T.Q (C.E t) (C.E s) (C.E r) (C.U j) = 0
  · exact he.ge
  have htj : C.l j (C.v t) = 0 := T.suppU (f := C.E r) (g := C.E s) (by rw [T.q24];exact he)
  rw [T.q14,T.splitU]
  apply sum_nonneg
  intro w _
  by_cases hw : C.plus j w = 0
  · rw [hw,zero_mul]
  apply mul_nonneg (C.plus_nonneg _ _)
  have hw' := (C.plus_pos j w hw).ne'
  have ht' := (C.plus_pos i t ht).ne'
  exact T.vertex_nonneg (fun e => hw' (e.symm ▸ hsj)) (fun e => hw' (e.symm ▸ hrj))
    (fun e => hw' (e.symm ▸ htj)) hne.symm (fun e => ht' (e ▸ hsi)) (fun e => ht' (e ▸ hri))
end Config.Fan

/-! ### Solving the weighted Laplacian equation -/
section Laplacian
variable {J : Type} [Fintype J]

def lap (W : J → J → ℝ) : (J → ℝ) →ₗ[ℝ] J → ℝ where
  toFun := fun x i => ∑ j, W i j * (x i - x j)
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  map_smul' := by
    intro t x
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

lemma lap_eval (W : J → J → ℝ) (x : J → ℝ) (i : J) :
    lap W x i = ∑ j, W i j * (x i - x j) := rfl

lemma lap_cross {W : J → J → ℝ} (hs : ∀ i j, W i j = W j i) (x y : J → ℝ) :
    2 * ∑ i, y i * (lap W x i) = ∑ i, ∑ j, W i j * (x i - x j) * (y i - y j) := by
  have h : ∑ i, y i * (lap W x i) = ∑ i, ∑ j, y j * (W i j * (x j - x i)) := by
    rw [sum_comm (f := fun i j => y j * (W i j * (x j - x i)))]
    refine sum_congr rfl (fun i _ => ?_)
    rw [lap_eval,mul_sum]
    exact sum_congr rfl (fun j _ => by rw [hs i j])
  rw [two_mul]
  conv_lhs => rhs; rw [h]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [lap_eval,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

lemma lap_energy {W : J → J → ℝ} (hs : ∀ i j, W i j = W j i) (hn : ∀ i j, 0 ≤ W i j)
    (x : J → ℝ) :
    0 ≤ ∑ i, x i * lap W x i ∧
      (∑ i, x i * lap W x i = 0 → ∀ i j, 0 < W i j → x i = x j) := by
  have e := lap_cross hs x x
  have hh (i j) : 0 ≤ W i j * (x i - x j) * (x i - x j) :=
    by rw [mul_assoc]; exact mul_nonneg (hn i j) (mul_self_nonneg _)
  constructor
  · exact nonneg_of_mul_nonneg_right (e.symm ▸ sum_nonneg (fun i _ =>
      sum_nonneg (fun j _ => hh i j))) (by norm_num : (0:ℝ) < 2)
  intro he i j hp
  rw [he,mul_zero] at e
  have hsum := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg (fun j _ => hh i j))).mp e.symm i (mem_univ _)
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => hh i j)).mp hsum j (mem_univ _)
  by_contra hn
  exact mul_ne_zero (mul_ne_zero hp.ne' (sub_ne_zero.mpr hn)) (sub_ne_zero.mpr hn) h

lemma lap_solve {W : J → J → ℝ} (hs : ∀ i j, W i j = W j i) (hn : ∀ i j, 0 ≤ W i j)
    (b : J → ℝ) (hb : ∀ x : J → ℝ, (∀ i j, 0 < W i j → x i = x j) → ∑ i, x i * b i = 0) :
    ∃ x, lap W x = b := by
  by_contra hn'
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem
    (show b ∉ LinearMap.range (lap W) from hn')
  let x (i : J) := f (Pi.single i 1)
  have ev (y : J → ℝ) : ∑ i, x i * y i = f y := by
    calc
      _ = ∑ i, f (y i • Pi.single i 1) :=
        sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])
      _ = f y := by rw [← map_sum]; congr 1; ext; simp [Finset.sum_apply,Pi.single_apply]
  have he : ∑ i, x i * lap W x i = 0 := (ev _).trans (hker ⟨x,rfl⟩)
  exact hf ((ev _).symm.trans (hb x ((lap_energy hs hn x).2 he)))

end Laplacian

/-! ### Transfer of primitive inequalities -/
abbrev Bil (E : Type) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

section Local
variable {J E : Type} [Fintype J] [AddCommGroup E] [Module ℝ E]

lemma translate (M : Bil E) (hs : ∀ x y, M x y = M y x) (x y : E) (a : ℝ) :
    M (x - a • y) (x - a • y) = M x x - 2 * a * M y x + a ^ 2 * M y y := by
  simp only [map_sub, map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hs x y]
  ring

lemma transfer (M : Bil E) (N : J → Bil E) (U : J → E) (h : E)
    (hs : ∀ x y, M x y = M y x) (hn : ∀ i x y, N i x y = N i y x)
    (hsum : ∀ x y, ∑ i, N i x y = M x y)
    (hU : ∀ i y, N i h y = M (U i) y)
    (hpos : ∀ i j, 0 ≤ M (U i) (U j))
    (hconn : ∀ i j, M (U i) h ≠ 0 → M (U j) h ≠ 0 →
      i = j ∨ 0 < M (U i) (U j) ∨ ∃ k, 0 < M (U i) (U k) ∧ 0 < M (U j) (U k))
    (hzero : ∀ i, M (U i) h = 0 → ∀ y, M (U i) y = 0)
    (hact : ∃ i, M (U i) h ≠ 0)
    (hnon : ∀ i z, N i h z = 0 → N i z z ≤ 0)
    (he : ∑ i, U i = h) (f : E) (hf : M h f = 0) :
    M f f ≤ 0 ∧ (M f f = 0 → ∀ i, N i h f = 0 ∧ N i f f = 0) := by
  let W (i j : J) := M (U i) (U j)
  have hsym (i j : J) : W i j = W j i := hs _ _
  let b (i : J) := M (U i) f
  have hb : ∑ i, b i = 0 := by
    simp only [b,← LinearMap.sum_apply,← map_sum,he,hf]
  obtain ⟨i₀,h₀⟩ := hact
  have const (x : J → ℝ) (hx : ∀ i j, 0 < W i j → x i = x j) (i : J)
      (hi : M (U i) h ≠ 0) : x i = x i₀ := by
    rcases hconn i i₀ hi h₀ with e|e|⟨j,hj,hj'⟩
    · rw [e]
    · exact hx i i₀ e
    exact (hx i j hj).trans (hx i₀ j hj').symm
  obtain ⟨x,hx⟩ := lap_solve hsym hpos b (by
    intro y hy
    have e (i : J) : y i * b i = y i₀ * b i := by
      by_cases hi : M (U i) h = 0
      · simp [b,hzero i hi]
      rw [const y hy i hi]
    simp only [e,← mul_sum,hb,mul_zero])
  let g := ∑ i, x i • U i
  have ex (i) : M (U i) f + M (U i) g = x i * M (U i) h := by
    have e : ∑ j, M (U i) (U j) * (x i - x j) = M (U i) f := congrFun hx i
    have eg : M (U i) g = ∑ j, x j * M (U i) (U j) := by simp [g,map_sum]
    have eh : M (U i) h = ∑ j, M (U i) (U j) := by rw [← map_sum,he]
    rw [← e,eg,eh,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have enon (i) : N i (f+g - x i • h) (f+g - x i • h) ≤ 0 := by
    apply hnon
    rw [map_sub,map_smul,map_add,hU,hU,hU,smul_eq_mul,ex,sub_self]
  have en (i) : N i (f+g) (f+g) ≤ x i * M (U i) (f+g) := by
    have e := enon i
    rw [translate _ (hn i),hU,hU,map_add (M (U i)),ex] at e
    rw [map_add (M (U i)),ex]
    linarith
  have hh := sum_le_sum (fun i (_ : i ∈ univ) => en i)
  have e (z : E) : ∑ i, x i * M (U i) z = M g z := by
    simp [g,map_sum,LinearMap.sum_apply]
  rw [hsum,e,map_add M,LinearMap.add_apply,map_add,hs f g] at hh
  have hg := lap_energy hsym hpos x
  rw [hx] at hg
  have hn' : 0 ≤ M g f := by rw [← e]; exact hg.1
  refine ⟨by linarith,fun hmf => ?_⟩
  have hz : ∑ i, x i * b i = 0 := by change ∑ i, x i * M (U i) f = 0; rw [e]; linarith
  have eq := hg.2 hz
  have bzero (i) : N i h f = 0 := by
    rw [hU]
    change b i = 0
    rw [← hx,lap_eval]
    apply sum_eq_zero
    intro j _
    rcases (hpos i j).eq_or_lt with h|h
    · exact mul_eq_zero_of_left h.symm _
    rw [eq _ _ h,sub_self,mul_zero]
  exact fun i => ⟨bzero i, (sum_eq_zero_iff_of_nonpos (fun j _ => hnon j f (bzero j))).mp
    ((hsum f f).trans hmf) i (mem_univ i)⟩
end Local

/-! ### The two-dimensional estimate -/
section Circle
variable {R : Type} [Fintype R]

def atom (r : R) : R → ℝ := Pi.single r 1
lemma dual_sum (l : (R → ℝ) →ₗ[ℝ] ℝ) (f : R → ℝ) :
    l f = ∑ r, f r * l (atom r) := by
  have h : ∑ r, f r • atom r = f := by
    funext i
    simp [Finset.sum_apply,atom,Pi.single_apply]
  exact (congrArg l h).symm.trans (by simp [map_sum])

lemma energy (M : Bil (R → ℝ)) (hs : ∀ x y, M x y = M y x)
    (hm : ∀ r s, r ≠ s → 0 ≤ M (atom r) (atom s))
    (f v : R → ℝ) (hv : ∀ r, 0 ≤ v r)
    (hz : ∀ r, v r ≠ 0 → M v (atom r) = 0)
    (hf : ∀ r, v r = 0 → f r ≠ 0 → ∀ g, M (atom r) g = 0) :
    M f f ≤ 0 := by
  let a (r : R) := f r / v r
  have he (r : R) (g : R → ℝ) :
      f r * M (atom r) g = a r * v r * M (atom r) g := by
    by_cases h : v r = 0
    · rcases eq_or_ne (f r) 0 with h'|h'
      · simp [h,h']
      simp [hf r h h' g]
    rw [show a r * v r = f r from div_mul_cancel₀ _ h]
  let W (r s : R) := M (atom r) (atom s) * v r * v s
  have hsym (r s) : W r s = W s r := by unfold W; rw [hs (atom r)];ring
  have hle : 0 ≤ ∑ r, a r * lap W a r := by
    have ee := lap_cross hsym a a
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
    rw [ee]
    apply sum_nonneg
    intro r _
    apply sum_nonneg
    intro s _
    by_cases h : r = s
    · simp [h]
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hm r s h) (hv r)) (hv s)) (mul_self_nonneg _)
  have hl (r : R) : lap W a r = -(v r * M (atom r) f) := by
    have hh : v r * a r * M (atom r) v = 0 := by
      rw [hs (atom r)]
      by_cases h : v r = 0
      · simp [h]
      rw [hz r h,mul_zero]
    calc
      _ = v r * a r * M (atom r) v - v r * M (atom r) f := by
        rw [lap_eval,dual_sum (M (atom r)) v,dual_sum (M (atom r)) f,
          mul_sum,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl (fun s _ => ?_)
        unfold W
        rw [hs (atom r) (atom s),he]
        ring
      _ = _ := by rw [hh,zero_sub]
  have hh : M f f = -∑ r, a r * lap W a r := by
    rw [dual_sum (M f) f,← sum_neg_distrib]
    refine sum_congr rfl (fun r _ => ?_)
    rw [hl,hs f (atom r),he]
    ring
  rw [hh]
  exact neg_nonpos.mpr hle

lemma primitive_test {E : Type} [AddCommGroup E] [Module ℝ E] (M : Bil E)
    (hs : ∀ x y, M x y = M y x) (v h f : E)
    (hv : M v h ≠ 0) (hh : 0 < M h h) (hf : M h f = 0)
    (hneg : ∀ x, M v x = 0 → M x x ≤ 0) :
    M f f ≤ 0 ∧ (M f f = 0 → M v f = 0) := by
  let a := M v f / M v h
  have h' := hneg (f - a • h) (by
    rw [map_sub,map_smul,smul_eq_mul,show a * M v h = M v f from div_mul_cancel₀ _ hv,sub_self])
  rw [translate _ hs, hf, mul_zero,sub_zero] at h'
  refine ⟨by linarith [mul_nonneg (sq_nonneg a) hh.le],fun e => ?_⟩
  by_contra hn
  have hne : a ≠ 0 := div_ne_zero hn hv
  linarith [mul_pos (sq_pos_of_ne_zero hne) hh]

end Circle

/-! ### Rank and connectivity -/
namespace Config
variable (C : Config ι)

def good (i j k : ι) : Prop := ∃ l, det (C.u i) (C.u j) (C.u k) (C.u l) ≠ 0

lemma swap_last (l k i j : ι) (h : det (C.u l) (C.u k) (C.u i) (C.u j) ≠ 0) :
    det (C.u i) (C.u j) (C.u k) (C.u l) ≠ 0 := by
  exact (form_det ..).mpr (fun y hi hj hk hl => (form_det ..).mp h y hl hk hi hj)

lemma extend_pair (i j : ι) (h : i ≠ j) : ∃ k, C.good i j k := by
  obtain ⟨k,hk⟩ := span_ext C.span (by decide : 2 < 4) ![C.u i,C.u j]
  obtain ⟨l,hl⟩ := span_ext C.span (by decide : 3 < 4) ![C.u k,C.u i,C.u j]
  exact ⟨k,l,C.swap_last _ _ _ _ ((det_span ..).mpr ⟨(C.pair i j h).finCons hk,hl⟩)⟩

include C in
lemma two (i : ι) : ∃ j, i ≠ j := by
  obtain ⟨j,hj⟩ := span_ext C.span (by decide : 1 < 4) ![C.u i]
  exact ⟨j,by rintro rfl; exact hj (Submodule.subset_span ⟨0,rfl⟩)⟩

include C in
lemma inhabited : Nonempty ι := by
  obtain ⟨i,_⟩ := span_ext C.span (by decide : 0 < 4) ![]
  exact ⟨i⟩

lemma good_of (i j k : ι) (h : i ≠ j) (x : X) (hi : C.l i x = 0)
    (hj : C.l j x = 0) (hk : C.l k x ≠ 0) : C.good i j k := by
  have he : C.u k ∉ Submodule.span ℝ (Set.range ![C.u i,C.u j]) := by
    have hm : Submodule.span ℝ (Set.range ![C.u i,C.u j]) ≤ (form x).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,rfl⟩
      change form x _ = 0
      rw [fsymm]
      fin_cases y <;> assumption
    exact fun e => hk ((fsymm _ _).trans (hm e))
  obtain ⟨l,hl⟩ := span_ext C.span (by decide : 3 < 4) ![C.u k,C.u i,C.u j]
  exact ⟨l,C.swap_last _ _ _ _ ((det_span ..).mpr ⟨(C.pair i j h).finCons he,hl⟩)⟩

lemma connects (i j k : ι) (h : i ≠ j) (h' : i ≠ k) :
    C.good i j k ∨ ∃ t, C.good i j t ∧ C.good i k t := by
  obtain ⟨t,ht⟩ := C.extend_pair i j h
  obtain ⟨l,hl⟩ := ht
  obtain ⟨x,hx,hy,hz,_⟩ := exists_values hl 0 0 1 0
  by_cases e : C.l k x = 0
  · exact Or.inr ⟨t,⟨l,hl⟩,C.good_of i k t h' x hx e (hz.symm ▸ one_ne_zero)⟩
  exact Or.inl (C.good_of i j k h x hx hy e)

lemma rank_at (i j : ι) (h : i ≠ j) (r : C.Ray) :
    ∃ k, C.l k (C.ray r) = 0 ∧ C.good i j k := by
  obtain ⟨k,hk,l,hl⟩ := C.extend _ _ (C.pair _ _ h) _ (C.mass_ne _ (C.ray_mass r)) (C.ray_tight r)
  exact ⟨k,hk,l,C.swap_last _ _ _ _ hl⟩

lemma rank_one (i : ι) (r : C.Ray) : ∃ j, C.l j (C.ray r) = 0 ∧ i ≠ j := by
  obtain ⟨j,hj,hne⟩ := C.null_all (C.u i) 0 _ (C.mass_ne _ (C.ray_mass r)) (C.ray_tight r)
  exact ⟨j,hj,by rintro rfl; exact hne (Submodule.subset_span ⟨0,rfl⟩)⟩

lemma ray_eq {i j k : ι} (h : C.good i j k) {r s : C.Ray}
    (ri : C.l i (C.ray r) = 0) (rj : C.l j (C.ray r) = 0) (rk : C.l k (C.ray r) = 0)
    (si : C.l i (C.ray s) = 0) (sj : C.l j (C.ray s) = 0) (sk : C.l k (C.ray s) = 0) :
    r = s := by
  obtain ⟨l,hl⟩ := h
  have hd : det (C.u l) (C.u i) (C.u j) (C.u k) ≠ 0 :=
    (form_det ..).mpr (fun y hl' hi hj hk => (form_det ..).mp hl y hi hj hk hl')
  have hn : C.l l (C.ray s) ≠ 0 := fun he => C.mass_ne _ (C.ray_mass s)
    ((form_det ..).mp hl _ si sj sk he)
  have hr : C.l l (C.ray r) ≠ 0 := fun he => C.mass_ne _ (C.ray_mass r)
    ((form_det ..).mp hl _ ri rj rk he)
  have hh := det_canon _ _ _ _ _ hd si sj sk hn _ ri rj rk
  apply Subtype.ext
  rw [← C.ray_zeros r,← C.ray_zeros s,hh]
  ext a
  simp only [zeros,Set.mem_setOf_eq,map_smul,smul_eq_mul,mul_eq_zero]
  exact or_iff_right (div_ne_zero hr hn)

end Config

/-! ### The bilinear forms on even heights -/
namespace Config
variable (C : Config ι)
abbrev Heights := C.Ray → ℝ
def even : C.Heights →ₗ[ℝ] C.A where
  toFun := fun f s => f s.1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
def odd : C.Heights →ₗ[ℝ] C.A where
  toFun := fun f s => if s.2 then -f s.1 else f s.1
  map_add' := by intros; ext s; cases h : s.2 <;> simp [h,add_comm]
  map_smul' := by intros; ext s; cases h : s.2 <;> simp [h]
def gen (i : ι) : C.Heights := fun r => |C.l i (C.ray r)|
def h : C.Heights := ∑ i, C.gen i
lemma eu (i : ι) : C.even (C.gen i) = C.U i := by
  funext s
  change |C.l i (C.ray s.1)| = |C.l i (C.v s)|
  unfold v
  split <;> simp
lemma atom_even (r : C.Ray) : C.even (atom r) = C.E (r,false) + C.E (r,true) := by
  funext s
  change atom r s.1 = _
  rcases s with ⟨t,b⟩
  cases b <;> simp [atom,E,Pi.single_apply]
lemma gen_zero (i : ι) (r : C.Ray) : C.gen i r = 0 ↔ C.l i (C.ray r) = 0 := abs_eq_zero
lemma ngen (i : ι) (r : C.Ray) : 0 ≤ C.gen i r := abs_nonneg _

namespace Fan
variable {C} (T : C.Fan)
def eval : C.Heights →ₗ[ℝ] T.V := T.lift.comp C.even
def B (i j : ι) : Bil C.Heights where
  toFun f :=
    { toFun := fun g => T.Q (C.U i) (C.U j) (C.even f) (C.even g)
      map_add' := by intros; simp only [Q,map_add,mul_add]
      map_smul' := by intros; simp only [Q,map_smul,mul_smul_comm,RingHom.id_apply] }
  map_add' := by
    intro a b
    apply LinearMap.ext; intro g
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Q,map_add,add_mul,mul_add]
  map_smul' := by
    intro a b
    apply LinearMap.ext; intro g
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Q,map_smul,
      smul_mul_assoc,mul_smul_comm,RingHom.id_apply]
def N (i : ι) : Bil C.Heights := ∑ j, T.B i j
def M : Bil C.Heights := ∑ i, T.N i

lemma Bval (i j : ι) (f g : C.Heights) :
    T.B i j f g = T.Q (C.U i) (C.U j) (C.even f) (C.even g) := rfl
lemma Nval (i : ι) (f g : C.Heights) : T.N i f g = ∑ j, T.B i j f g := by
  simp only [N,LinearMap.sum_apply]
lemma Mval (f g : C.Heights) : T.M f g = ∑ i, T.N i f g := by
  simp only [M,LinearMap.sum_apply]
lemma Bs (i j : ι) (f g : C.Heights) : T.B i j f g = T.B i j g f := T.q34 ..
lemma Ns (i : ι) (f g : C.Heights) : T.N i f g = T.N i g f := by
  rw [T.Nval,T.Nval]
  exact sum_congr rfl (fun _ _ => T.Bs ..)
lemma Ms (f g : C.Heights) : T.M f g = T.M g f := by
  rw [T.Mval,T.Mval]
  exact sum_congr rfl (fun _ _ => T.Ns ..)
lemma Bdg (i : ι) (f g : C.Heights) : T.B i i f g = 0 := T.repeated ..
lemma Bswap (i j k : ι) (f : C.Heights) :
    T.B i j (C.gen k) f = T.B i k (C.gen j) f := by
  rw [T.Bval,T.Bval,C.eu,C.eu,T.q23]
lemma Bdet (i j k l : ι) :
    T.B i j (C.gen k) (C.gen l) = 16 * |det (C.u i) (C.u j) (C.u k) (C.u l)| := by
  rw [T.Bval,C.eu,C.eu,T.formula]
lemma BN (i j : ι) (f : C.Heights) : T.B i j C.h f = T.N i (C.gen j) f := by
  rw [T.Nval,h,map_sum,LinearMap.sum_apply]
  exact sum_congr rfl (fun _ _ => T.Bswap ..)
lemma NM (i : ι) (f : C.Heights) : T.N i C.h f = T.M (C.gen i) f := by
  rw [T.Mval,T.Nval]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← T.BN,T.Bval,T.Bval,T.q12]

lemma Mformula (f g : C.Heights) :
    T.M f g = T.I (T.eval C.h * T.eval C.h * T.eval f * T.eval g) := by
  rw [T.Mval]
  simp only [T.Nval,T.Bval,Q,h,eval,LinearMap.comp_apply,map_sum,C.eu,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

end Fan
end Config

/-! ### Signs on generators -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma Bnn (i j k l : ι) : 0 ≤ T.B i j (C.gen k) (C.gen l) := by
  rw [T.Bdet]
  positivity
lemma Bpos {i j k : ι} (h : C.good i j k) : 0 < T.B i j (C.gen k) C.h := by
  obtain ⟨l,hl⟩ := h
  rw [Config.h,map_sum]
  exact sum_pos' (fun _ _ => T.Bnn ..) ⟨l,mem_univ _, by rw [T.Bdet]; positivity⟩
lemma Bhh {i j : ι} (h : i ≠ j) : 0 < T.B i j C.h C.h := by
  obtain ⟨k,hk⟩ := C.extend_pair i j h
  have he : T.B i j C.h C.h = ∑ t, T.B i j (C.gen t) C.h := by
    simp only [Config.h,map_sum,LinearMap.sum_apply]
    exact sum_comm
  rw [he]
  exact sum_pos' (fun t _ => by rw [Config.h,map_sum];exact sum_nonneg (fun _ _ => T.Bnn ..))
    ⟨k,mem_univ _,T.Bpos hk⟩
lemma Npos {i j k : ι} (h : C.good i j k) : 0 < T.N i (C.gen j) (C.gen k) := by
  rw [← T.BN,T.Bs];exact T.Bpos h
lemma Nnn (i j k : ι) : 0 ≤ T.N i (C.gen j) (C.gen k) := by
  rw [← T.BN,T.Bs,Config.h,map_sum]; exact sum_nonneg (fun _ _ => T.Bnn ..)
lemma Npos' {i j : ι} (h : i ≠ j) : 0 < T.N i (C.gen j) C.h := by
  rw [← T.BN];exact T.Bhh h
lemma Mpos {i j : ι} (h : i ≠ j) : 0 < T.M (C.gen i) (C.gen j) := by
  rw [← T.NM,T.Ns]; exact T.Npos' h
lemma Mnn (i j : ι) : 0 ≤ T.M (C.gen i) (C.gen j) := by
  rw [T.Mval]; exact sum_nonneg (fun _ _ => T.Nnn ..)
lemma Mpos' (i : ι) : 0 < T.M (C.gen i) C.h := by
  obtain ⟨j,hj⟩ := C.two i
  rw [Config.h,map_sum]
  exact sum_pos' (fun _ _ => T.Mnn ..) ⟨j,mem_univ _,T.Mpos hj⟩
end Config.Fan

/-! ### The primitive inequality on each plane -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma clear (i j : ι) (r : C.Ray) (hi : C.l i (C.ray r) ≠ 0) (f : C.Heights) :
    T.B i j (atom r) f = 0 := by
  have e (b : Bool) : T.Q (C.E (r,b)) (C.U i) (C.U j) (C.even f) = 0 := by
    apply T.zero_on
    cases b <;> simp [Config.v,hi]
  rw [T.Bval,T.q13,T.q23,C.atom_even]
  unfold Q
  simp only [map_add, add_mul]
  unfold Q at e
  rw [e false,e true,add_zero]

lemma Boff (i j : ι) (r s : C.Ray) (hne : r ≠ s) :
    0 ≤ T.B i j (atom r) (atom s) := by
  have h (a b : Bool) : 0 ≤ T.Q (C.E (r,a)) (C.E (s,b)) (C.U i) (C.U j) :=
    T.qpos _ _ (fun e => hne (congrArg Prod.fst e))
  rw [T.Bval,T.q13,T.q24,C.atom_even,C.atom_even]
  unfold Q
  simp only [map_add,add_mul,mul_add]
  unfold Q at h
  exact add_nonneg (add_nonneg (h false false) (h true false)) (add_nonneg (h false true) (h true true))

lemma single_row {i j k : ι} (h : C.good i j k) {r : C.Ray}
    (hi : C.l i (C.ray r) = 0) (hj : C.l j (C.ray r) = 0) (hk : C.l k (C.ray r) = 0)
    (f : C.Heights) :
    T.B i j (C.gen k) f = f r * T.B i j (C.gen k) (atom r) := by
  rw [dual_sum, sum_eq_single_of_mem r (mem_univ _) (by
    intro s _ hsr
    suffices T.B i j (C.gen k) (atom s) = 0 by rw [this,mul_zero]
    rw [T.Bs]
    by_cases hsi : C.l i (C.ray s) = 0
    · by_cases hsj : C.l j (C.ray s) = 0
      · have hn : C.l k (C.ray s) ≠ 0 := fun h' => hsr (C.ray_eq h hsi hsj h' hi hj hk)
        rw [T.Bs,T.Bval,C.eu,T.q13,← C.eu i,← T.Bval,T.Bs,T.clear k j s hn]
      rw [T.Bval,T.q12,← T.Bval,T.clear j i s hsj]
    exact T.clear i j s hsi _)]

lemma row_zero {i j k : ι} (h : C.good i j k) {r : C.Ray}
    (hi : C.l i (C.ray r) = 0) (hj : C.l j (C.ray r) = 0) (hk : C.l k (C.ray r) = 0)
    (f : C.Heights) (hf : T.B i j (C.gen k) f = 0) : f r = 0 := by
  have hh := T.Bpos h
  rw [T.single_row h hi hj hk] at hh hf
  exact (mul_eq_zero.mp hf).resolve_right (fun he => by rw [he,mul_zero] at hh;exact lt_irrefl _ hh)

lemma circle_neg {i j k : ι} (h : C.good i j k) (f : C.Heights)
    (hf : T.B i j (C.gen k) f = 0) : T.B i j f f ≤ 0 := by
  apply energy _ (T.Bs i j) (T.Boff i j) f (C.gen k) (C.ngen k)
  · intro r hr
    rw [T.Bswap,T.Bs,T.Bval,T.q12,← T.Bval,T.clear k i r (mt (C.gen_zero k r).mpr hr)]
  intro r hkr hfr g
  by_cases hi : C.l i (C.ray r) = 0
  · by_cases hj : C.l j (C.ray r) = 0
    · exact (hfr (T.row_zero h hi hj ((C.gen_zero k r).mp hkr) f hf)).elim
    rw [T.Bval,T.q12,← T.Bval,T.clear j i r hj]
  exact T.clear i j r hi _

lemma baseAF (i j : ι) (f : C.Heights) (hf : T.B i j C.h f = 0) : T.B i j f f ≤ 0 := by
  by_cases he : i = j
  · subst j; rw [T.Bdg]
  obtain ⟨k,hk⟩ := C.extend_pair i j he
  exact (primitive_test _ (T.Bs i j) (C.gen k) _ f (T.Bpos hk).ne' (T.Bhh he) hf (T.circle_neg hk)).1

lemma base_eq (i j : ι) (hne : i ≠ j) (f : C.Heights) (hf : T.B i j C.h f = 0)
    (hh : T.B i j f f = 0) (r : C.Ray)
    (hi : C.l i (C.ray r) = 0) (hj : C.l j (C.ray r) = 0) : f r = 0 := by
  obtain ⟨k,hkr,hk⟩ := C.rank_at i j hne r
  have he := (primitive_test _ (T.Bs i j) (C.gen k) _ f (T.Bpos hk).ne'
    (T.Bhh hne) hf (T.circle_neg hk)).2 hh
  exact T.row_zero hk hi hj hkr f he

end Config.Fan

/-! ### Strict negativity for primitive even heights -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma midAF (i : ι) (f : C.Heights) (hf : T.N i C.h f = 0) :
    T.N i f f ≤ 0 ∧ (T.N i f f = 0 → ∀ r, C.l i (C.ray r) = 0 → f r = 0) := by
  have hz (y : C.Heights) : T.N i (C.gen i) y = 0 := by rw [← T.BN,T.Bdg]
  obtain ⟨j,hj⟩ := C.two i
  obtain ⟨hn,he⟩ := transfer (T.N i) (T.B i) C.gen C.h (T.Ns i) (T.Bs i)
    (fun x y => (T.Nval i x y).symm) (T.BN i) (T.Nnn i) (by
      intro a b ha hb
      have hai : i ≠ a := fun e => ha (by rw [← e,hz])
      have hbi : i ≠ b := fun e => hb (by rw [← e,hz])
      rcases C.connects i a b hai hbi with h|⟨k,hk,hk'⟩
      · exact Or.inr (Or.inl (T.Npos h))
      exact Or.inr (Or.inr ⟨k,T.Npos hk,T.Npos hk'⟩))
    (by
      intro a ha y
      by_cases h : i = a
      · subst a; exact hz y
      exact ((T.Npos' h).ne' ha).elim)
    ⟨j,(T.Npos' hj).ne'⟩ (T.baseAF i) rfl f hf
  refine ⟨hn,fun h r hr => ?_⟩
  obtain ⟨k,hk,hik⟩ := C.rank_one i r
  exact T.base_eq i k hik f (he h k).1 (he h k).2 r hr hk

lemma alex (f : C.Heights) (hf : T.M C.h f = 0) :
    T.M f f ≤ 0 ∧ (T.M f f = 0 → f = 0) := by
  obtain ⟨i⟩ := C.inhabited
  obtain ⟨hn,he⟩ := transfer T.M T.N C.gen C.h T.Ms T.Ns
    (fun x y => (T.Mval x y).symm) T.NM T.Mnn
    (fun a b _ _ => (eq_or_ne a b).imp_right (fun h => Or.inl (T.Mpos h)))
    (fun i hi => ((T.Mpos' i).ne' hi).elim) ⟨i,(T.Mpos' i).ne'⟩
    (fun i g h => (T.midAF i g h).1) rfl f hf
  refine ⟨hn,fun h => ?_⟩
  funext r
  obtain ⟨j,hj,_⟩ := C.rank_one i r
  exact (T.midAF j f (he h j).1).2 (he h j).2 r hj
end Config.Fan

/-! ### One arbitrary absolute linear form -/
lemma last_det (a b c x y : X) (t : ℝ) :
    det a b c (x + t • y) = det a b c x + t * det a b c y := by
  let B := Matrix.of ![a,b,c,(0:X)]
  have h (u : X) : det a b c u = (B.updateRow (3 : Fin 4) u).det := by
    unfold det
    congr 1
    ext i j
    fin_cases i <;> rfl
  rw [h,h x,h y,Matrix.det_updateRow_add,Matrix.det_updateRow_smul]

namespace Config
variable (C : Config ι)
def hat (z : X) : C.Heights := fun r => |form z (C.ray r)|

namespace Fan
variable {C} (T : C.Fan)

lemma B_active {i j k : ι} {f : C.Heights} (h : T.B i j (C.gen k) f ≠ 0) :
    C.good i j k := by
  have hne : i ≠ j := fun e => h (by subst j; rw [T.Bdg])
  by_contra hn
  apply h
  rw [T.Bval,C.eu,T.q13,T.splitU]
  refine sum_eq_zero (fun r _ => ?_)
  by_contra he
  simp only [mul_eq_zero,not_or] at he
  have hi : C.l i (C.v r) = 0 :=
    T.suppU (f := C.U j) (g := C.even f) (by rw [T.q23];exact he.2)
  exact hn (C.good_of _ _ _ hne _ hi (T.suppU he.2) (C.plus_pos k r he.1).ne')

include T in
lemma locate {i j k : ι} (h : C.good i j k) :
    ∃ r, C.l i (C.ray r) = 0 ∧ C.l j (C.ray r) = 0 ∧ C.l k (C.ray r) = 0 := by
  by_contra hn
  apply (T.Bpos h).ne'
  rw [dual_sum (T.B i j (C.gen k)) C.h]
  refine sum_eq_zero (fun r _ => ?_)
  by_contra he
  simp only [mul_eq_zero,not_or] at he
  have aux (a b c : ι) (hh : T.B a b (C.gen c) (atom r) ≠ 0) : C.l a (C.ray r) = 0 := by
    by_contra h'
    exact hh (by rw [T.Bs,T.clear a b r h'])
  exact hn ⟨r,aux i j k he.2,aux j i k (by rw [T.Bval,T.q12];exact he.2),
    aux k j i (by rw [T.Bval,C.eu,T.q13,← C.eu k];exact he.2)⟩

lemma test (i j k : ι) (z : X) :
    T.B i j (C.gen k) (C.hat z) = 16 * |det (C.u i) (C.u j) (C.u k) z| := by
  by_cases h : C.good i j k
  · obtain ⟨r,hi,hj,hk⟩ := T.locate h
    obtain ⟨l,hl⟩ := (show C.good i j k from h)
    have hn : C.l l (C.ray r) ≠ 0 := fun he => C.mass_ne _ (C.ray_mass r)
      ((form_det ..).mp hl _ hi hj hk he)
    let t := form (C.ray r) z / C.l l (C.ray r)
    have e : form (C.ray r) z = t * C.l l (C.ray r) := (div_mul_cancel₀ _ hn).symm
    have hd : det (C.u i) (C.u j) (C.u k) (z + (-t) • C.u l) = 0 := by
      by_contra he
      apply C.mass_ne _ (C.ray_mass r)
      apply (form_det ..).mp he _ hi hj hk
      rw [fsymm,map_add,map_smul,smul_eq_mul,e,fsymm (C.ray r) (C.u l)]
      unfold Config.l
      ring
    rw [last_det] at hd
    have hd' : det (C.u i) (C.u j) (C.u k) z = t * det (C.u i) (C.u j) (C.u k) (C.u l) := by
      linarith
    have he : C.hat z r = |t| * C.gen l r := by rw [hat,Config.gen,fsymm,e,abs_mul]
    rw [T.single_row h hi hj hk,he,mul_assoc,← T.single_row h hi hj hk,T.Bdet,hd',abs_mul]
    ring
  have he : det (C.u i) (C.u j) (C.u k) z = 0 := by
    by_contra hd
    obtain ⟨x,hx,hy,hz,_⟩ := exists_values hd 0 0 1 0
    have hne : i ≠ j := by
      obtain ⟨y,e,e',_⟩ := exists_values hd 1 0 0 0
      intro he; subst j; exact one_ne_zero (e.symm.trans e')
    exact h (C.good_of _ _ _ hne x hx hy (hz.symm ▸ one_ne_zero))
  rw [he,abs_zero,mul_zero]
  exact by_contra (fun hn => h (T.B_active hn))

end Fan
end Config

/-! ### Isolating each antipodal pair -/
namespace Config
variable (C : Config ι)

lemma distinguish {r s : C.Ray} (h : s ≠ r) :
    ∃ i, C.l i (C.ray r) = 0 ∧ C.l i (C.ray s) ≠ 0 := by
  by_contra! hn
  obtain ⟨t,ht⟩ := C.ray_tight r (C.ray s) (fun i hi => hn i hi)
  have hne : t ≠ 0 := fun e => C.mass_ne _ (C.ray_mass s) (by rw [ht,e,zero_smul])
  apply h
  apply Subtype.ext
  rw [← C.ray_zeros s,← C.ray_zeros r,ht]
  ext i
  simp [zeros,hne]

lemma wall (r : C.Ray) :
    ∃ z, form z (C.ray r) = 0 ∧ ∀ s, s ≠ r → form z (C.ray s) ≠ 0 := by
  let E := (form (C.ray r)).ker
  let f (s : {s : C.Ray // s ≠ r}) : E →ₗ[ℝ] ℝ := (form (C.ray s)).comp E.subtype
  have he (s) : ∃ z, f s z ≠ 0 := by
    obtain ⟨i,hi,hj⟩ := C.distinguish s.property
    exact ⟨⟨C.u i,(fsymm _ _).trans hi⟩, fun e => hj ((fsymm _ _).trans e)⟩
  obtain ⟨z,_,hz⟩ := avoid f he 0 (P := fun _ => True) (by simp)
  exact ⟨z.val,(fsymm _ _).trans z.property,fun s hs e => hz ⟨s,hs⟩ ((fsymm _ _).trans e)⟩

lemma disjoint_slope (a b : ℝ) (h : |b| < |a|) : |a+b| + |a-b| - 2 * |a| = 0 := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha] at *
    have hs := abs_lt.mp h
    rw [abs_of_nonneg (by linarith : 0 ≤ a+b),abs_of_nonneg (by linarith : 0 ≤ a-b)]
    linarith
  rw [abs_of_nonpos ha] at *
  have hs := abs_lt.mp h
  rw [abs_of_nonpos (by linarith : a+b ≤ 0),abs_of_nonpos (by linarith : a-b ≤ 0)]
  linarith

lemma hats (L : C.Heights →ₗ[ℝ] ℝ) (hl : ∀ z, L (C.hat z) = 0) (f : C.Heights) : L f = 0 := by
  rw [dual_sum]
  apply sum_eq_zero
  intro r _
  obtain ⟨z,hz,he⟩ := C.wall r
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s, s ≠ r →
      |t * form (C.ray r) (C.ray s)| < |form z (C.ray s)| := by
    simp only [Filter.eventually_all]
    intro s h
    have cont : Continuous (fun t : ℝ => |t * form (C.ray r) (C.ray s)|) := by fun_prop
    have hpos : |(0:ℝ) * form (C.ray r) (C.ray s)| < |form z (C.ray s)| := by
      rw [zero_mul,abs_zero]; exact abs_pos.mpr (he _ h)
    exact (cont.continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0)).eventually (gt_mem_nhds hpos)
  obtain ⟨t,ht,hh⟩ := (hb.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi (0:ℝ) from self_mem_nhdsWithin)).exists
  have hp : 0 < t := hh
  let a := t * form (C.ray r) (C.ray r)
  have ha : 0 < a := mul_pos hp (fself _ (C.mass_ne _ (C.ray_mass r)))
  have hid : C.hat (z + t • C.ray r) + C.hat (z - t • C.ray r) - (2:ℝ) • C.hat z =
      (2 * a) • atom r := by
    funext s
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hat,
      fsymm (z + t • C.ray r),fsymm (z - t • C.ray r),map_add,map_sub,map_smul,
      fsymm (C.ray s) z,fsymm (C.ray s) (C.ray r)]
    by_cases hs : s = r
    · subst s
      change |form z (C.ray r) + a| + |form z (C.ray r) - a| - 2 * |form z (C.ray r)| = _
      simp [hz,atom,abs_of_pos ha,two_mul]
    rw [show atom r s = 0 by simp [atom,hs],mul_zero]
    exact disjoint_slope _ _ (ht s hs)
  have e := congrArg L hid
  simp only [map_add,map_sub,map_smul,hl,smul_eq_mul,mul_zero,zero_add,sub_zero] at e
  rw [(mul_eq_zero.mp e.symm).resolve_left (mul_pos (by norm_num) ha).ne',mul_zero]

end Config

/-! ### The kernel of the lift -/
namespace Config.Height
variable {C : Config ι} (H : C.Height)

lemma all_rays (r : C.Dir) : ∃ p : H.Cone, r ∈ p.S := by
  obtain ⟨p,hp⟩ := H.covers (C.v r)
  have hs (s : C.Dir) (hs : s ∈ p.S) (hpos : 0 < p.a s (C.v r)) :
      C.zeros (C.v r) ⊆ C.zeros (C.v s) := by
    intro i hi
    change C.l i (C.v r) = 0 at hi
    change C.l i (C.v s) = 0
    have h : ∑ j ∈ p.S, p.a j (C.v r) * (C.l i (C.v j) * C.l i (C.v s)) = 0 := by
      simp only [← mul_assoc]
      rw [← sum_mul,← p.eval,hi,zero_mul]
    have he := (sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (hp j) (p.coherent _ _ hj hs i))).mp h s hs
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hpos.ne')
  by_cases he : ∃ s ∈ p.S, 0 < p.a s (C.v r)
  · obtain ⟨s,hsp,hpos⟩ := he
    obtain ⟨a,ha⟩ := C.v_tight _ _ (hs s hsp hpos)
    have he : 1 = a * p.a s (C.v r) := by
      have h : p.a s (C.v s) = 1 := by rw [p.a_at hsp,if_pos rfl]
      rw [ha,map_smul,smul_eq_mul] at h
      exact h.symm
    have hapos : 0 < a := pos_of_mul_pos_left (by rw [← he]; norm_num) hpos.le
    have hma := C.v_mass s
    rw [ha,mass_smul,v_mass,mul_one,abs_of_pos hapos] at hma
    rw [hma,one_smul] at ha
    exact ⟨p,(C.v_inj ha) ▸ hsp⟩
  push Not at he
  exact (C.v_ne r ((p.repr _).symm.trans (sum_eq_zero fun s hs =>
    by rw [le_antisymm (he s hs) (hp _),zero_smul]))).elim

end Config.Height

namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma vanish (f : C.A) (p : T.H.Cone) (hp : p.contains T.x)
    (e : T.lift f = 0) (hz : ∀ i ∈ p.S, f i = 0) : f = 0 := by
  let bad (q : T.H.Cone) := ∃ r ∈ q.S, f r ≠ 0
  by_contra hn
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
  obtain ⟨q,hq⟩ := T.H.all_rays r
  obtain ⟨u,hu,hmax⟩ := exists_max_image (univ.filter bad) (fun u => u.L T.x)
    ⟨q,mem_filter.mpr ⟨mem_univ _,r,hq,hr⟩⟩
  obtain ⟨s,hs,hn'⟩ := (mem_filter.mp hu).2
  by_cases h : u.contains T.x
  · have he : s ∈ p.S := u.support h p hp s (lt_of_le_of_ne (h s) (T.gen u s hs).symm)
    exact hn' (hz s he)
  unfold Height.Cone.contains at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hm : i ∈ u.S := T.Z_mem hi.ne
  obtain ⟨w,t,ht,_,hsub,hL⟩ := u.pivot hm
  have hzero (j) (hj : j ∈ u.S) (hne : j ≠ i) : f j = 0 := by
    by_contra h
    have hmw := hmax w (mem_filter.mpr ⟨mem_univ _,j,hsub (mem_erase.mpr ⟨hne,hj⟩),h⟩)
    rw [hL,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hmw
    linarith [mul_neg_of_pos_of_neg ht hi]
  by_cases hsi : s = i
  · subst s
    have hh := congrFun e u
    rw [T.lift_at,sum_eq_single_of_mem i hm (by
      intro j hj hne;rw [hzero _ hj hne,mul_zero])] at hh
    exact mul_ne_zero hi.ne hn' hh
  exact hn' (hzero s hs hsi)

lemma anchor (p : T.H.Cone) (hp : p.contains T.x) :
    ∃ v : Fin 3 → C.Dir, ∀ f : C.Heights, T.lift (C.odd f) = 0 →
      (∀ i, C.odd f (v i) = 0) → f = 0 := by
  let w (i : Fin 4) : C.Dir := p.order i
  refine ⟨fun i => w i.succ, fun f hf hz => ?_⟩
  have h (r : C.Dir) (hr : r ∈ p.S) (hne : r ≠ w 0) : C.odd f r = 0 := by
    obtain ⟨i,hi⟩ := p.order.surjective ⟨r,hr⟩
    have e : w i = r := congrArg Subtype.val hi
    cases i using Fin.cases with
    | zero => exact (hne e.symm).elim
    | succ i => rw [← e];exact hz i
  have hm : w 0 ∈ p.S := (p.order 0).2
  have e := congrFun hf p
  rw [T.lift_at,sum_eq_single_of_mem _ hm (by intro r hr hn; rw [h r hr hn,mul_zero])] at e
  have h₀ := (mul_eq_zero.mp e).resolve_left (T.gen p _ hm)
  have he : C.odd f = 0 := T.vanish _ p hp hf (by
    intro r hr
    rcases eq_or_ne r (w 0) with rfl|hne
    · exact h₀
    exact h _ hr hne)
  exact funext fun i => congrFun he (i,false)

end Config.Fan

/-! ### Parity and signs of the cone weights -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

lemma lift_flip (f : C.A) (p : T.H.Cone) :
    T.lift f p.flip = - T.lift (f ∘ C.opp) p := by
  rw [T.lift_at,T.lift_at,← sum_neg_distrib]
  symm
  apply sum_bij (fun i _ => C.opp i)
  · intro i hi; rw [p.flip_mem,C.opp_opp];exact hi
  · exact fun i _ j _ e => (Function.LeftInverse.injective (f := C.opp) (g := C.opp) C.opp_opp) e
  · intro j hj; exact ⟨C.opp j,(p.flip_mem _).mp hj,C.opp_opp j⟩
  intro i hi
  rw [p.flip_a,neg_mul]
  rfl

lemma eval_flip (f : C.Heights) (p : T.H.Cone) :
    T.eval f p.flip = -T.eval f p := T.lift_flip _ p
lemma odd_flip (f : C.Heights) (p : T.H.Cone) :
    T.lift (C.odd f) p.flip = T.lift (C.odd f) p := by
  have e : C.odd f ∘ C.opp = - C.odd f := by
    funext s
    rcases s with ⟨i,b⟩
    cases b <;> simp [Config.odd,Config.opp]
  rw [T.lift_flip,e,map_neg,Pi.neg_apply,neg_neg]

lemma neg_count (p : T.H.Cone) (h : T.weight p < 0) :
    (p.negs T.x).card = 1 ∨ (p.flip.negs T.x).card = 1 := by
  have hp : (∏ r ∈ p.S, p.a r T.x) < 0 := by
    by_contra! he
    exact h.not_ge (inv_nonneg.mpr (mul_nonneg p.vol_pos.le he))
  have he : (∏ r ∈ p.S, p.a r T.x) =
      (-1) ^ (p.negs T.x).card * ∏ r ∈ p.S, |p.a r T.x| := by
    let a (r : C.Dir) : ℝ := if p.a r T.x < 0 then -1 else 1
    have hh : (∏ r ∈ p.S, a r) = (-1) ^ (p.negs T.x).card := by
      simp [a,Finset.prod_ite,Height.Cone.negs]
    rw [← hh,← prod_mul_distrib]
    apply prod_congr rfl
    intro r _
    unfold a
    split
    · rename_i h
      rw [abs_of_neg h];ring
    rename_i h
    rw [abs_of_nonneg (not_lt.mp h),one_mul]
  have hpos := prod_nonneg (s := p.S) (f := fun r => |p.a r T.x|) (fun _ _ => abs_nonneg _)
  have hn := p.flip_negs T.gen
  by_contra! hbad
  have hn' : (p.negs T.x).card = 0 ∨ (p.negs T.x).card = 2 ∨ (p.negs T.x).card = 4 := by omega
  rw [he] at hp
  rcases hn' with a|a|a <;> rw [a] at hp <;> norm_num at hp <;> exact hp.not_ge hpos

lemma weights_nonzero (p : T.H.Cone) : T.weight p ≠ 0 :=
  inv_ne_zero (mul_ne_zero p.vol_pos.ne' (prod_ne_zero_iff.mpr (T.gen p)))

lemma squares (f : T.V) (hs : ∀ p : T.H.Cone, f p.flip = f p)
    (hz : ∀ p ∈ T.H.oneNeg T.x, f p = 0) :
    0 ≤ T.I (f * f) ∧ (T.I (f * f) = 0 → f = 0) := by
  have he (p : T.H.Cone) (h : T.weight p < 0) : f p = 0 := by
    rcases T.neg_count p h with h|h
    · exact hz p (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [← hs p]
    exact hz p.flip (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hpos (p : T.H.Cone) : 0 ≤ T.weight p * (f * f) p := by
    rw [Pi.mul_apply]
    rcases le_or_gt 0 (T.weight p) with h|h
    · exact mul_nonneg h (mul_self_nonneg _)
    rw [he _ h,mul_zero,mul_zero]
  rw [T.integral]
  refine ⟨sum_nonneg (fun _ _ => hpos _),fun h => ?_⟩
  funext p
  have e := (sum_eq_zero_iff_of_nonneg (fun p _ => hpos p)).mp h p (mem_univ _)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (T.weights_nonzero p))
end Config.Fan

/-! ### The dimension count -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

def combined (P : T.V) (a : ℝ) (f g : C.Heights) : T.V :=
  a • P + T.lift (C.odd f) + T.eval C.h * T.eval g

lemma kernel_vec (P : T.V) (v : Fin 3 → C.Dir) :
    ∃ (a : ℝ) (f g : C.Heights), (a,f,g) ≠ 0 ∧ (∀ i, C.odd f (v i) = 0) ∧
      T.M C.h g = 0 ∧ ∀ p ∈ T.H.oneNeg T.x, T.combined P a f g p = 0 := by
  let S := T.H.oneNeg T.x
  let F : (ℝ × C.Heights × C.Heights) →ₗ[ℝ] ((Fin 3 → ℝ) × ℝ × (S → ℝ)) :=
    { toFun := fun y => (fun i => C.odd y.2.1 (v i), T.M C.h y.2.2,
        fun p => T.combined P y.1 y.2.1 y.2.2 p)
      map_add' := by
        intro x y
        ext i <;> simp [combined,add_smul,mul_add] <;> ring
      map_smul' := by
        intro c y
        ext i <;> simp [combined,smul_smul,mul_add] <;> ring }
  have hn : ¬ Function.Injective F := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Config.Heights,finrank_prod,finrank_self,finrank_pi,Fintype.card_coe,
      Fintype.card_fin,S] at hle
    have hc := T.H.oneNeg_card T.gen
    omega
  rw [← LinearMap.ker_eq_bot] at hn
  obtain ⟨⟨a,f,g⟩,h,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  change (fun i => C.odd f (v i), T.M C.h g, fun p : S => T.combined P a f g p) = (0,0,0) at h
  simp only [Prod.mk.injEq,funext_iff,Pi.zero_apply] at h
  exact ⟨a,f,g,hne,h.1,h.2.1,fun p hp => h.2.2 ⟨p,hp⟩⟩

lemma expand_square (P : T.V) (a : ℝ) (f g : C.Heights)
    (hl : ∀ y, T.I (P * T.lift y) = 0)
    (hc : ∀ y, T.I (P * T.eval C.h * T.eval y) = 0) :
    T.I (T.combined P a f g * T.combined P a f g) =
      a^2 * T.I (P*P) + T.M g g := by
  have he : T.combined P a f g * T.combined P a f g =
      (a^2) • (P*P) + (T.eval C.h * T.eval C.h * T.eval g * T.eval g) +
      (T.lift (C.odd f) * T.lift (C.odd f)) +
      (2*a) • (P * T.lift (C.odd f)) + (2*a) • (P * T.eval C.h * T.eval g) +
      (2:ℝ) • (T.lift (C.odd f) * T.eval C.h * T.eval g) := by
    funext p
    simp only [combined,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hh : T.I (T.lift (C.odd f) * T.eval C.h * T.eval g) = 0 :=
    T.lower _ (C.even C.h) (C.even g)
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul,← T.Mformula,T.lower_two,hl,hc,hh,mul_zero,add_zero]

lemma sign (P : T.V) (hp : ∀ p : T.H.Cone, P p.flip = P p)
    (hl : ∀ y, T.I (P * T.lift y) = 0)
    (hc : ∀ y, T.I (P * T.eval C.h * T.eval y) = 0) :
    0 ≤ T.I (P * P) := by
  by_contra! hn
  obtain ⟨p,hp'⟩ := T.H.covers T.x
  obtain ⟨v,hv⟩ := T.anchor p hp'
  obtain ⟨a,f,g,hne,hv',hg,hz⟩ := T.kernel_vec P v
  have hflip (q : T.H.Cone) :
      T.combined P a f g q.flip = T.combined P a f g q := by
    simp only [combined,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,T.odd_flip,T.eval_flip,hp,neg_mul_neg]
  obtain ⟨h,hzero⟩ := T.squares _ hflip hz
  rw [T.expand_square _ a f g hl hc] at h
  obtain ⟨hle,he⟩ := T.alex g hg
  have ha : a = 0 := by
    by_contra ha
    linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) hn]
  have h₀ : T.M g g = 0 := by rw [ha] at h;norm_num at h; exact le_antisymm hle h
  have he' := hzero (by rw [T.expand_square _ a f g hl hc,ha,h₀];norm_num)
  have hg' := he h₀
  have hf : f = 0 := hv f (by simpa [combined,ha,hg'] using he') hv'
  exact hne (by simp [ha,hf,hg'])
end Config.Fan

/-! ### From the scalar primitive condition to the inequality -/
namespace Config.Fan
variable {C : Config ι} (T : C.Fan)

def poly (A : ι → ι → ℝ) : T.V :=
  ∑ i, ∑ j, A i j • (T.eval (C.gen i) * T.eval (C.gen j))

lemma poly_flip (A : ι → ι → ℝ) (p : T.H.Cone) :
    T.poly A p.flip = T.poly A p := by
  simp only [poly,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,T.eval_flip,neg_mul_neg]

lemma poly_low (A : ι → ι → ℝ) (y : C.A) : T.I (T.poly A * T.lift y) = 0 := by
  simp only [poly,eval,LinearMap.comp_apply,sum_mul,smul_mul_assoc,map_sum,map_smul,
    T.lower,smul_zero,sum_const_zero]

lemma poly_apply (A : ι → ι → ℝ) (f g : C.Heights) :
    T.I (T.poly A * T.eval f * T.eval g) = ∑ i, ∑ j, A i j * T.B i j f g := by
  simp only [poly,eval,LinearMap.comp_apply,sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
    Bval,Q,C.eu]

lemma poly_test (A : ι → ι → ℝ) (z : X) :
    T.I (T.poly A * T.eval C.h * T.eval (C.hat z)) =
      16 * ∑ i, ∑ j, ∑ k, |det (C.u i) (C.u j) (C.u k) z| * A i j := by
  rw [T.poly_apply]
  simp only [Config.h,map_sum,LinearMap.sum_apply,mul_sum,T.test]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring)))

lemma poly_full (A : ι → ι → ℝ) :
    T.I (T.poly A * T.poly A) =
      16 * ∑ i, ∑ j, ∑ k, ∑ l, |det (C.u i) (C.u j) (C.u k) (C.u l)| * (A i j * A k l) := by
  have h (i j k l : ι) :
      T.B k l (C.gen i) (C.gen j) = 16 * |det (C.u i) (C.u j) (C.u k) (C.u l)| := by
    rw [T.Bval,C.eu,C.eu,T.q13,T.q24,T.formula]
  conv_lhs => arg 2; rhs; unfold poly
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [← mul_assoc,T.poly_apply]
  simp only [mul_sum,h]
  exact sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => by ring))

include T in
lemma nonnegative (A : ι → ι → ℝ)
    (h : ∀ z : X, ∑ i, ∑ j, ∑ k, |det (C.u i) (C.u j) (C.u k) z| * A i j = 0) :
    0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, |det (C.u i) (C.u j) (C.u k) (C.u l)| * (A i j * A k l) := by
  let L : C.Heights →ₗ[ℝ] ℝ :=
    { toFun := fun f => T.I (T.poly A * T.eval C.h * T.eval f)
      map_add' := by intros; simp only [map_add,mul_add]
      map_smul' := by intros; simp only [map_smul,mul_smul_comm,RingHom.id_apply] }
  have hl (z) : L (C.hat z) = 0 := (T.poly_test A z).trans (by rw [h,mul_zero])
  have e := T.sign _ (T.poly_flip A) (T.poly_low A) (C.hats L hl)
  rw [T.poly_full] at e
  linarith

end Config.Fan

lemma sum_three {J : Type} [Fintype J] (f : (Fin 3 → J) → ℝ) :
    ∑ x, f x = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  let e : (Fin 3 → J) ≃ J × J × J :=
    { toFun := fun v => (v 0,v 1,v 2)
      invFun := fun w => ![w.1,w.2.1,w.2.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  rfl

lemma sum_four {J : Type} [Fintype J] (f : (Fin 4 → J) → ℝ) :
    ∑ x, f x = ∑ i, ∑ j, ∑ k, ∑ l, f ![i,j,k,l] := by
  let e : (Fin 4 → J) ≃ J × J × J × J :=
    { toFun := fun v => (v 0,v 1,v 2,v 3)
      invFun := fun w => ![w.1,w.2.1,w.2.2.1,w.2.2.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  rfl

theorem even_four (u : ι → X) (hp : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i,u j])
    (hs : Submodule.span ℝ (Set.range u) = ⊤) (A : ι → ι → ℝ)
    (h : ∀ z : X, ∑ g : Fin 3 → ι, |(Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det| * A (g 0) (g 1) = 0) :
    0 ≤ ∑ f : Fin 4 → ι, |(Matrix.of fun i => u (f i)).det| * (A (f 0) (f 1) * A (f 2) (f 3)) := by
  let C : Config ι := ⟨u,hs,hp⟩
  obtain ⟨H⟩ := C.height_exists
  obtain ⟨x,hx⟩ := H.generic_exists
  let T : C.Fan := ⟨H,x,hx⟩
  rw [sum_four]
  have he (i j k l : ι) : (fun r => u (![i,j,k,l] r)) = ![u i,u j,u k,u l] := by
    funext r;fin_cases r <;> rfl
  simp only [he]
  refine T.nonnegative A (fun z => ?_)
  specialize h z
  rw [sum_three] at h
  exact h

end
end RaysFour

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ι inst _ u hp hs _ _ _ _ A _ _ _ h
  exact RaysFour.even_four u hp hs A h
