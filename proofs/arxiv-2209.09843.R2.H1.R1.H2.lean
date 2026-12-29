import OMAReductions.R_arxiv_2209_09843_R2_H1_R1
import Mathlib

-- Credit: @yi908478-oss

/-
The case of one exceptional coefficient t with all right weights >= 1-t.
We use Fibre.endpoints from the reduction by @PythonProgrammer77.
The rows at i+b and i+x, with weights 1-t and t, force an integral
quadratic relation. The Z-span of the right weights is preserved by t.
Consequently t is a quadratic integer and every weight has a unique
integer slope in the basis 1,t. A row of maximal absolute slope
bounds the conjugate t' and forces the norm of 1-t to be 1.
The same row then gives incompatible integer bounds on its size.
-/

namespace Unfair

open Finset
open OMA.R_arxiv_2209_09843_R2_H1_R1

def Aff (t r : ℝ) : Prop := ∃ p q : ℤ, r = (p : ℝ)*t + (q : ℝ)

variable {A B : Finset ℕ} {i : ℕ} {t : ℝ} {w : ℕ → ℝ} {C : ℕ → Finset ℕ}
  (hp : ∀ b ∈ B, 0 < w b)
  (hu : ∀ b ∈ B, w b ≤ 1)
  (ht : 0 < t) (ht1 : t < 1)
  (hc : ∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ a ∈ A, a+b=n)
  (he : ∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b)
  (ho : ∀ n, (C n).Nonempty → (∀ b ∈ B, i+b ≠ n) → ∑ v ∈ C n, w v = 1)
  (hmin : ∀ b ∈ B, 1-t ≤ w b)

theorem aff_sum {D : Finset ℕ} (h : ∀ v ∈ D, Aff t (w v)) :
    Aff t (∑ v ∈ D, w v) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert a D ha ih =>
    obtain ⟨p,q,hpq⟩ := h a (mem_insert_self a D)
    obtain ⟨r,s,hrs⟩ := ih (fun v hv => h v (mem_insert.mpr (Or.inr hv)))
    refine ⟨p+r,q+s,?_⟩
    rw [sum_insert ha,hpq,hrs]
    push_cast
    ring

theorem aff_sub {r s : ℝ} (hr : Aff t r) (hs : Aff t s) : Aff t (r-s) := by
  obtain ⟨p,q,hpq⟩ := hr
  obtain ⟨v,z,hvz⟩ := hs
  refine ⟨p-v,q-z,?_⟩
  rw [hpq,hvz]
  push_cast
  ring

/- Before the charged row for the first subunit weight, any exceptional
input is a unit. Removing the leading ordinary term gives a triangular recursion. -/
include hu hc he ho in
theorem early_aff {a b : ℕ} (ha : a ∈ A)
    (hfirst : ∀ d ∈ A, a ≤ d) (hleast : ∀ v ∈ B, w v < 1 → b ≤ v) :
    ∀ v ∈ B, a+v < i+b → Aff t (w v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv hlow
    have hmem : v ∈ C (a+v) := (hc _ _).mpr ⟨hv,a,ha,rfl⟩
    have row : Aff t (∑ z ∈ C (a+v), w z) := by
      by_cases hit : ∃ j ∈ B, i+j = a+v
      · obtain ⟨j,hj,hjv⟩ := hit
        have unit : w j = 1 := by
          refine le_antisymm (hu j hj) ?_
          by_contra! hh
          have := hleast j hj hh
          omega
        rw [← hjv,he j hj,unit]
        exact ⟨-1,1,by push_cast <;> ring⟩
      · have miss : ∀ j ∈ B, i+j ≠ a+v := fun j hj eq => hit ⟨j,hj,eq⟩
        rw [ho _ ⟨v,hmem⟩ miss]
        exact ⟨0,1,by simp⟩
    have rest : Aff t (∑ z ∈ (C (a+v)).erase v, w z) := by
      apply aff_sum
      intro z hz
      obtain ⟨hne,hm⟩ := mem_erase.mp hz
      obtain ⟨hzB,d,hd,hdz⟩ := (hc _ _).mp hm
      have := hfirst d hd
      exact ih z (by omega) hzB (by omega)
    have ans := aff_sub row rest
    rw [← add_sum_erase _ w hmem,add_sub_cancel_right] at ans
    exact ans

/- The charged row for a weight t forces the coefficient 1-t². -/
include hp hu ht ht1 hc he hmin in
theorem row_t {x : ℕ} (hx : x ∈ B) (hxt : w x = t) :
    ∃ y ∈ B, C (i+x) = {y} ∧ w y = 1-t^2 := by
  have small : ¬2 ≤ (C (i+x)).card := by
    intro h
    have hsum := Fibre.gap hp hc hmin h
    rw [he x hx,hxt] at hsum
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]
  have pos := card_pos.mpr (Fibre.active hu ht ht1 he hx)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (C (i+x)).card = 1 by omega)
  have hyB := ((hc (i+x) y).mp (by rw [hy]; simp)).1
  have hsum := he x hx
  rw [hy,sum_singleton,hxt] at hsum
  exact ⟨y,hyB,hy,by nlinarith⟩

/- The only possibly new coefficient at i+b is mirrored by an ordinary
contribution at i+x, and is therefore exactly 1-t² when it occurs. -/
include hp hu ht ht1 hc he ho hmin in
theorem quadratic (hi : i ∉ A) (hB : B.Nonempty) :
    ∃ p q : ℤ, 2*t^2 + (p : ℝ)*t + (q : ℝ) = 0 := by
  obtain ⟨a,ha,c,hcA,u,_,b,hb,x,hx,_,hax,_,_,hwb,hxt,hfirst,hleast⟩ :=
    Fibre.endpoints hp hu ht ht1 hc he ho hi hB
  have early := early_aff hu hc he ho ha hfirst hleast
  have le (v : ℕ) (hv : v ∈ C (i+b)) : a+v ≤ i+b := by
    obtain ⟨_,d,hd,hdv⟩ := (hc _ _).mp hv
    have := hfirst d hd
    omega
  have total := he b hb
  rw [hwb] at total
  by_cases hit : ∃ y ∈ C (i+b), a+y = i+b
  · obtain ⟨y,hy,hay⟩ := hit
    have mem : y ∈ C (i+x) := (hc _ _).mpr ⟨((hc _ _).mp hy).1,c,hcA,by omega⟩
    obtain ⟨z,_,hz,hwz⟩ := row_t hp hu ht ht1 hc he hmin hx hxt
    rw [hz,mem_singleton] at mem
    have hwy : w y = 1-t^2 := by rw [mem,hwz]
    have rest : Aff t (∑ v ∈ (C (i+b)).erase y, w v) := by
      apply aff_sum
      intro v hv
      obtain ⟨hne,hm⟩ := mem_erase.mp hv
      have := le v hm
      exact early v ((hc _ _).mp hm).1 (by omega)
    obtain ⟨p,q,hpq⟩ := rest
    rw [← add_sum_erase _ w hy,hwy,hpq] at total
    refine ⟨-p-1,-q,?_⟩
    push_cast
    nlinarith only [total]
  · have all : Aff t (∑ v ∈ C (i+b), w v) := by
      apply aff_sum
      intro v hv
      exact early v ((hc _ _).mp hv).1
        (lt_of_le_of_ne (le v hv) (fun eq => hit ⟨v,hv,eq⟩))
    obtain ⟨p,q,hpq⟩ := all
    rw [hpq] at total
    refine ⟨-2*p-2,2-2*q,?_⟩
    push_cast
    nlinarith only [total]

end Unfair

namespace Unfair
open Finset

/-- The right weights span a nonzero finitely generated additive group.
Each charged row rewrites their products with t as members of this group. -/
theorem integral {B : Finset ℕ} {i : ℕ} {t : ℝ} {w : ℕ → ℝ} {C : ℕ → Finset ℕ}
    (sub : ∀ n v, v ∈ C n → v ∈ B)
    (he : ∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b)
    {u : ℕ} (hu : u ∈ B) (one : w u = 1) : IsIntegral ℤ t := by
  let U : Set ℝ := w '' (B : Set ℕ)
  let N := Submodule.span ℤ U
  have mem (v : ℕ) (hv : v ∈ B) : w v ∈ N :=
    Submodule.subset_span (show w v ∈ U from ⟨v,hv,rfl⟩)
  have e : (1:ℝ) ∈ N := one ▸ mem u hu
  have nz : N ≠ ⊥ := by
    intro eq
    rw [eq,Submodule.mem_bot] at e
    exact one_ne_zero e
  have fg : N.FG := Submodule.fg_span (B.finite_toSet.image w)
  refine isIntegral_of_smul_mem_submodule N nz fg t ?_
  intro r hr
  change t * r ∈ N
  change r ∈ Submodule.span ℤ U at hr
  induction hr using Submodule.span_induction with
  | mem r h =>
    obtain ⟨v,hv,rfl⟩ := h
    have a : (∑ j ∈ C (i+v), w j) ∈ N :=
      N.sum_mem (fun j hj => mem j (sub _ _ hj))
    rw [he _ hv] at a
    simpa only [sub_sub_cancel] using N.sub_mem e a
  | zero => simp [N]
  | add x y _ _ hx hy => rw [mul_add]; exact N.add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact N.smul_mem c hx

open Polynomial

/-- Minimal polynomial over the integers and uniqueness of the coefficients
when an expression is written in the basis 1,t. -/
theorem basis {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (hi : IsIntegral ℤ t)
    (h : ∃ p q : ℤ, 2*t^2 + (p:ℝ)*t + (q:ℝ) = 0) :
    (∃ S P : ℤ, t^2 = (S:ℝ)*t - (P:ℝ)) ∧
    (∀ p q : ℤ, (p:ℝ)*t+(q:ℝ) = 0 → p=0 ∧ q=0) := by
  have lo : 2 ≤ (minpoly ℤ t).natDegree := by
    apply (minpoly.two_le_natDegree_iff hi).mpr
    rintro ⟨z,hz⟩
    change (z:ℝ) = t at hz
    rw [← hz] at ht ht1
    have h1 : 0 < z := by exact_mod_cast ht
    have h2 : z < 1 := by exact_mod_cast ht1
    omega
  constructor
  · obtain ⟨p,q,hpq⟩ := h
    let Q : ℤ[X] := C 2 * X^2 + C p * X + C q
    have deg : Q.natDegree = 2 := natDegree_quadratic (by decide)
    have nz : Q ≠ 0 := by
      intro e
      rw [e,natDegree_zero] at deg
      contradiction
    have hv : aeval t Q = 0 := by
      simp only [Q,map_add,map_mul,map_pow,aeval_X,aeval_C]
      simpa using hpq
    have hdeg := le_antisymm ((natDegree_le_of_dvd
      (minpoly.isIntegrallyClosed_dvd hi hv) nz).trans deg.le) lo
    have hm := (minpoly.monic hi).coeff_natDegree
    rw [hdeg] at hm
    have exp := (minpoly ℤ t).as_sum_range_C_mul_X_pow
    rw [hdeg,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,hm] at exp
    have hx := minpoly.aeval ℤ t
    rw [exp] at hx
    simp at hx
    refine ⟨-(minpoly ℤ t).coeff 1,(minpoly ℤ t).coeff 0,?_⟩
    push_cast
    linarith only [hx]
  · intro p q e
    have hp : p = 0 := by
      by_contra hp
      let R : ℤ[X] := C p * X + C q
      have deg : R.natDegree = 1 := natDegree_linear hp
      have nz : R ≠ 0 := by
        intro he
        rw [he,natDegree_zero] at deg
        contradiction
      have hv : aeval t R = 0 := by simpa [R] using e
      have le := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi hv) nz
      omega
    exact ⟨hp,by simpa [hp] using e⟩

end Unfair

namespace Unfair

open Finset

private theorem no_adjacent_int (q z : ℤ) (lo : (z : ℝ) < (q : ℝ))
    (hi : (q : ℝ) < (z : ℝ)+1) : False := by
  have h₁ : z < q := by exact_mod_cast lo
  have h₂ : q < z+1 := by exact_mod_cast hi
  omega

/- Among weights strictly between 1-t and t, the coefficient of t has
absolute value at least two. -/
private theorem big_slope {r t : ℝ} {p q : ℤ}
    (ht1 : t < 1) (lo : 1-t < r) (hi : r < t)
    (rep : r = (p : ℝ)*t+(q : ℝ)) : 2 ≤ |(p : ℝ)| := by
  by_contra! h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have lp : -2 < p := by exact_mod_cast hl
  have rp : p < 2 := by exact_mod_cast hr
  interval_cases p
  · norm_num at rep
    exact no_adjacent_int q 1 (by simp only [Int.cast_one,Int.cast_neg,Int.cast_zero]; linarith) (by simp only [Int.cast_one,Int.cast_neg,Int.cast_zero]; linarith)
  · norm_num at rep
    exact no_adjacent_int q 0 (by simp only [Int.cast_one,Int.cast_neg,Int.cast_zero]; linarith) (by simp only [Int.cast_one,Int.cast_neg,Int.cast_zero]; linarith)
  · norm_num at rep
    exact no_adjacent_int q (-1) (by simp only [Int.cast_one,Int.cast_neg,Int.cast_zero]; linarith) (by simp only [Int.cast_one,Int.cast_neg,Int.cast_zero]; linarith)

/- Take the coefficient of t in a charged row. Its two contributions
from the exceptional term come from 1 and t in the representation of w j. -/
private theorem slope_row {t : ℝ} {S P : ℤ} {w : ℕ → ℝ}
    {D : Finset ℕ} {j : ℕ} (b a : ℕ → ℤ)
    (hquad : t^2 = (S : ℝ)*t-(P : ℝ))
    (uni : ∀ p q : ℤ, (p : ℝ)*t+(q : ℝ) = 0 → p=0 ∧ q=0)
    (rep : w j = (b j : ℝ)*t+(a j : ℝ))
    (other : ∀ v ∈ D, w v = (b v : ℝ)*t+(a v : ℝ))
    (row : ∑ v ∈ D, w v = 1-t*w j) :
    (∑ v ∈ D, (b v : ℝ)) = -w j - ((S : ℝ)-t)*(b j : ℝ) := by
  have sm : (∑ v ∈ D, w v) = (∑ v ∈ D, (b v : ℝ))*t + ∑ v ∈ D, (a v : ℝ) := by
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl other
  rw [sm,rep] at row
  have rel := uni ((∑ v ∈ D, b v)+S*b j+a j) ((∑ v ∈ D, a v)-1-P*b j) (by
    push_cast
    linear_combination row - (b j : ℝ) * hquad)
  have sl := congrArg (fun z : ℤ => (z : ℝ)) rel.1
  push_cast at sl
  rw [rep]
  linear_combination sl

/- The norm of 1-t is a nonzero integer strictly between -1 and 2.
It forces an integral improvement in the upper bound on the row size. -/
private theorem slope_finish {t : ℝ} {S P : ℤ} {k : ℕ}
    (ht : 0 < t) (ht1 : t < 1) (hbig : 2 < 3*t)
    (hquad : t^2 = (S : ℝ)*t-(P : ℝ))
    (uni : ∀ p q : ℤ, (p : ℝ)*t+(q : ℝ) = 0 → p=0 ∧ q=0)
    (cap : (k : ℝ)*(1-t) < 1-t*(1-t))
    (est : |(S : ℝ)-t| ≤ (k : ℝ)+1/2) : False := by
  have hm : 0 < 1-t := by linarith
  have small : |((S : ℝ)-t)*(1-t)| < 1 := by
    rw [abs_mul,abs_of_pos hm]
    have half := mul_pos (show 0 < t-1/2 by linarith) hm
    have up := mul_le_mul_of_nonneg_right est hm.le
    nlinarith only [half,up,cap]
  let d : ℤ := 1-S+P
  have hd : (d : ℝ) = (1-t)*(1-((S : ℝ)-t)) := by
    unfold d
    push_cast
    linear_combination hquad
  have nz : d ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at hd
    have hz := (mul_eq_zero.mp hd.symm).resolve_left hm.ne'
    have u := uni 1 (1-S) (by push_cast; linarith only [hz])
    exact one_ne_zero u.1
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  have dlo : (-1 : ℝ) < (d : ℝ) := by nlinarith only [hd,hi,ht1]
  have dhi : (d : ℝ) < 2 := by nlinarith only [hd,lo,ht]
  have low : -1 < d := by exact_mod_cast dlo
  have high : d < 2 := by exact_mod_cast dhi
  have done : d = 1 := by omega
  rw [done,Int.cast_one] at hd
  have klim : (k : ℝ) < 1-(S : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hm.le
    nlinarith only [cap,hd]
  have ik : (k : ℤ) < 1-S := by exact_mod_cast klim
  have ik' : (k : ℤ) ≤ -S := by omega
  have rk : (k : ℝ) ≤ -(S : ℝ) := by exact_mod_cast ik'
  linarith only [neg_le_abs ((S : ℝ)-t),est,rk,hbig]

theorem slope {A B : Finset ℕ} {i : ℕ} {t : ℝ} {w : ℕ → ℝ}
    {C : ℕ → Finset ℕ} {S P : ℤ}
    (hp : ∀ b ∈ B, 0 < w b)
    (hu : ∀ b ∈ B, w b ≤ 1)
    (ht : 0 < t) (ht1 : t < 1)
    (hc : ∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ a ∈ A, a+b=n)
    (he : ∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b)
    (hmin : ∀ b ∈ B, 1-t ≤ w b)
    (hbig : 2 < 3*t)
    (hquad : t^2 = (S : ℝ)*t-(P : ℝ))
    (uni : ∀ p q : ℤ, (p : ℝ)*t+(q : ℝ) = 0 → p=0 ∧ q=0)
    (hall : ∀ b ∈ B, Aff t (w b))
    (htrow : ∃ y ∈ B, w y = 1-t^2) : False := by
  classical
  have reps : ∀ v : ℕ, ∃ p q : ℤ, v ∈ B → w v = (p : ℝ)*t+(q : ℝ) := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨p,q,h⟩ := hall v hv
      exact ⟨p,q,fun _ => h⟩
    · exact ⟨0,0,fun h => (hv h).elim⟩
  choose b a rep using reps
  obtain ⟨y,hy,hwy⟩ := htrow
  obtain ⟨j,hj,best⟩ := exists_max_image B (fun v => |(b v : ℝ)|) ⟨y,hy⟩
  have big : 2 ≤ |(b j : ℝ)| := by
    apply le_trans _ (best y hy)
    apply big_slope ht1 _ _ (rep y hy)
    · nlinarith [mul_pos ht (sub_pos.mpr ht1)]
    · nlinarith [sq_nonneg (t-2/3)]
  have strict : 1-t < w j := by
    refine lt_of_le_of_ne (hmin j hj) ?_
    intro e
    have u := uni (b j+1) (a j-1) (by
      push_cast
      nlinarith only [e,rep j hj])
    have neg : b j = -1 := by omega
    rw [neg] at big
    norm_num at big
  let D := C (i+j)
  have sub (v : ℕ) (hv : v ∈ D) : v ∈ B := ((hc _ _).mp hv).1
  have row : ∑ v ∈ D, w v = 1-t*w j := he j hj
  have cap : (D.card : ℝ)*(1-t) < 1-t*(1-t) := by
    calc
      _ = ∑ _v ∈ D, (1-t) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ D, w v := sum_le_sum fun v hv => hmin v (sub v hv)
      _ = 1-t*w j := row
      _ < 1-t*(1-t) := by nlinarith [mul_lt_mul_of_pos_left strict ht]
  have sl := slope_row b a hquad uni (rep j hj) (fun v hv => rep v (sub v hv)) row
  have est : |(S : ℝ)-t| ≤ (D.card : ℝ)+1/2 := by
    apply le_of_mul_le_mul_right _ (show 0 < |(b j : ℝ)| by linarith)
    calc
      _ = |-((∑ v ∈ D, (b v : ℝ)) + w j)| := by
        rw [← abs_mul]
        apply congrArg abs
        linarith only [sl]
      _ = |(∑ v ∈ D, (b v : ℝ)) + w j| := abs_neg _
      _ ≤ |∑ v ∈ D, (b v : ℝ)| + |w j| := abs_add_le _ _
      _ ≤ (∑ v ∈ D, |(b v : ℝ)|) + 1 := by
        exact add_le_add (abs_sum_le_sum_abs _ _) (by rw [abs_of_pos (hp j hj)]; exact hu j hj)
      _ ≤ (∑ _v ∈ D, |(b j : ℝ)|) + 1 :=
        add_le_add (sum_le_sum fun v hv => best v (sub v hv)) le_rfl
      _ = (D.card : ℝ) * |(b j : ℝ)| + 1 := by simp [nsmul_eq_mul]
      _ ≤ ((D.card : ℝ)+1/2)*|(b j : ℝ)| := by nlinarith only [big]
  exact slope_finish ht ht1 hbig hquad uni cap est

end Unfair

namespace Unfair

open Finset
open OMA.R_arxiv_2209_09843_R2_H1_R1

private theorem aff_times {S P : ℤ} {t r : ℝ}
    (hquad : t^2 = (S : ℝ)*t-(P : ℝ)) (hr : Aff t r) : Aff t (t*r) := by
  obtain ⟨p,q,hpq⟩ := hr
  refine ⟨S*p+q,-(P*p),?_⟩
  rw [hpq]
  push_cast
  linear_combination (p : ℝ) * hquad

/- The quadratic equation closes the integral span of 1,t under
multiplication by t. All the rows can now be processed in increasing order. -/
theorem all_aff {A B : Finset ℕ} {i : ℕ} {t : ℝ} {w : ℕ → ℝ}
    {C : ℕ → Finset ℕ} {S P : ℤ} {a : ℕ}
    (hc : ∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ d ∈ A, d+b=n)
    (he : ∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b)
    (ho : ∀ n, (C n).Nonempty → (∀ b ∈ B, i+b ≠ n) → ∑ v ∈ C n, w v = 1)
    (ha : a ∈ A) (hfirst : ∀ d ∈ A, a ≤ d) (hai : a < i)
    (hquad : t^2 = (S : ℝ)*t-(P : ℝ)) :
    ∀ v ∈ B, Aff t (w v) := by
  have one : Aff t 1 := ⟨0,1,by simp⟩
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have hmem : v ∈ C (a+v) := (hc _ _).mpr ⟨hv,a,ha,rfl⟩
    have row : Aff t (∑ z ∈ C (a+v), w z) := by
      by_cases hit : ∃ j ∈ B, i+j = a+v
      · obtain ⟨j,hj,hjv⟩ := hit
        rw [← hjv,he j hj]
        exact aff_sub one (aff_times hquad (ih j (by omega) hj))
      · have miss : ∀ j ∈ B, i+j ≠ a+v := fun j hj eq => hit ⟨j,hj,eq⟩
        rw [ho _ ⟨v,hmem⟩ miss]
        exact one
    have rest : Aff t (∑ z ∈ (C (a+v)).erase v, w z) := by
      apply aff_sum
      intro z hz
      obtain ⟨hne,hm⟩ := mem_erase.mp hz
      obtain ⟨hzB,d,hd,hdz⟩ := (hc _ _).mp hm
      have := hfirst d hd
      exact ih z (by omega) hzB
    have ans := aff_sub row rest
    rw [← add_sum_erase _ w hmem,add_sub_cancel_right] at ans
    exact ans

theorem certified : OMA.R_arxiv_2209_09843_R2_H1_R1.H2 := by
  intro A B i t w C hi hB ht ht1 hp hu hc he ho hmin hbig _ _
  obtain ⟨a,ha,c,_,u,huB,b,_,x,hx,_,_,_,hu1,_,hxt,hfirst,_⟩ :=
    Fibre.endpoints hp hu ht ht1 hc he ho hi hB
  have hai : a < i := by
    obtain ⟨z,hz,least⟩ := exists_min_image B id hB
    obtain ⟨v,hv⟩ := Fibre.active hu ht ht1 he hz
    obtain ⟨hvB,d,hd,hdv⟩ := (hc _ _).mp hv
    have hzv : z ≤ v := least v hvB
    have hdi : d ≠ i := fun eq => hi (eq ▸ hd)
    have had := hfirst d hd
    omega
  have int := integral (fun n v h => ((hc n v).mp h).1) he huB hu1
  have rel := quadratic hp hu ht ht1 hc he ho hmin hi hB
  obtain ⟨⟨S,P,hquad⟩,uni⟩ := basis ht ht1 int rel
  have hall := all_aff hc he ho ha hfirst hai hquad
  obtain ⟨y,hy,_,hwy⟩ := row_t hp hu ht ht1 hc he hmin hx hxt
  exact slope hp hu ht ht1 hc he hmin hbig hquad uni hall ⟨y,hy,hwy⟩

end Unfair

theorem OMA.solution : OMA.R_arxiv_2209_09843_R2_H1_R1.H2 :=
  Unfair.certified
