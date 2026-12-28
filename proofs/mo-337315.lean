import OMAStatements.S_mo_337315
import Mathlib

namespace RectCertificate
set_option maxRecDepth 12000 in
section
set_option maxHeartbeats 0 in
section


structure Bounds (α : Type) where
  x₀ : α
  x₁ : α
  y₀ : α
  y₁ : α
deriving Repr

abbrev IB := Bounds ℤ
abbrev RB := Bounds ℝ

def good (r : RB) : Prop := r.x₀ ≤ r.x₁ ∧ r.y₀ ≤ r.y₁
def vol (r : RB) : ℝ := (r.x₁-r.x₀)*(r.y₁-r.y₀)
def fits (r : RB) (s : IB) : Prop :=
  r.x₀ ≤ s.x₁ ∧ (s.x₀ : ℝ) ≤ r.x₁ ∧ r.y₀ ≤ s.y₁ ∧ (s.y₀ : ℝ) ≤ r.y₁

def meet (s a : IB) : IB :=
  ⟨max s.x₀ a.x₀, min s.x₁ a.x₁, max s.y₀ a.y₀, min s.y₁ a.y₁⟩

def fitsOpt (r : RB) (s : Option IB) : Prop := s.elim True (fits r)
def add (s : Option IB) (a : IB) : Option IB := some (s.elim a (meet a))
def cost (s : Option IB) : ℤ :=
  s.elim 0 (fun a => max 0 (a.x₀-a.x₁) * max 0 (a.y₀-a.y₁))

lemma fits_add {r : RB} {s : Option IB} {a : IB}
    (hs : fitsOpt r s) (ha : fits r a) : fitsOpt r (add s a) := by
  cases s with
  | none => exact ha
  | some b =>
    rcases ha with ⟨h₁,h₂,h₃,h₄⟩
    change fits r b at hs
    rcases hs with ⟨h₅,h₆,h₇,h₈⟩
    simpa [add, fitsOpt, fits, meet] using
      And.intro (le_min h₁ h₅) (And.intro (max_le h₂ h₆)
        (And.intro (le_min h₃ h₇) (max_le h₄ h₈)))

lemma cost_le {r : RB} (hr : good r) {s : Option IB} (hs : fitsOpt r s) :
    (cost s : ℝ) ≤ vol r := by
  rcases hr with ⟨hx,hy⟩
  cases s with
  | none =>
    simpa [cost,vol] using mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  | some a =>
    change fits r a at hs
    rcases hs with ⟨h₁,h₂,h₃,h₄⟩
    simp [cost, vol]
    apply mul_le_mul
    · exact max_le (sub_nonneg.mpr hx) (by linarith)
    · exact max_le (sub_nonneg.mpr hy) (by linarith)
    · exact le_max_left _ _
    · exact sub_nonneg.mpr hx

def has (s : Option IB) (a : IB) : Bool :=
  s.elim false (fun b => decide (a.x₀ ≤ b.x₀ ∧ b.x₁ ≤ a.x₁ ∧ a.y₀ ≤ b.y₀ ∧ b.y₁ ≤ a.y₁))

def check (q goal : ℤ) (s t : Option IB) : List IB → Bool
  | [] => decide (goal < q*(cost s+cost t))
  | a::as => decide (goal < q*(cost s+cost t)) ||
      (if has s a || has t a then check q goal s t as
       else check q goal (add s a) t as && check q goal s (add t a) as)

lemma early {q goal : ℤ} (hq : 0 ≤ q) {A B : RB} (hA : good A) (hB : good B)
    {s t : Option IB} (hs : fitsOpt A s) (ht : fitsOpt B t) (h : goal < q*(cost s + cost t)) :
    (goal : ℝ) < q * (vol A + vol B) := by
  have hb := add_le_add (cost_le hA hs) (cost_le hB ht)
  have hh : (goal:ℝ) < (q:ℝ) * ((cost s:ℝ) + (cost t:ℝ)) := by exact_mod_cast h
  exact hh.trans_le (mul_le_mul_of_nonneg_left hb (by exact_mod_cast hq))

lemma check_sound {q goal : ℤ} (hq : 0 ≤ q) {A B : RB}
    (hA : good A) (hB : good B) (xs : List IB) (s t : Option IB)
    (hs : fitsOpt A s) (ht : fitsOpt B t)
    (hcov : ∀ p ∈ xs, fits A p ∨ fits B p) (hc : check q goal s t xs = true) :
    (goal : ℝ) < q * (vol A + vol B) := by
  induction xs generalizing s t with
  | nil => exact early hq hA hB hs ht (by simpa [check] using hc)
  | cons p ps ih =>
    simp only [check, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with hh|hh
    · exact early hq hA hB hs ht hh
    · have htail := fun a (ha : a ∈ ps) => hcov a (List.mem_cons_of_mem _ ha)
      split at hh
      · exact ih s t hs ht htail hh
      · simp only [Bool.and_eq_true] at hh
        rcases hh with ⟨h₁,h₂⟩
        rcases hcov p (List.mem_cons_self) with hp|hp
        · exact ih (add s p) t (fits_add hs hp) ht htail h₁
        · exact ih s (add t p) hs (fits_add ht hp) htail h₂

abbrev Pt := ℤ × ℤ

def projected (d k : ℤ) (p : Pt) : IB :=
  let x := d*p.1+k*p.2
  let y := d*p.2-k*p.1
  ⟨min x (x+p.2), max x (x+p.2), min y (y-p.1), max y (y-p.1)⟩

lemma between {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (a b : ℤ) :
    (min a (a+b) : ℤ) ≤ (a:ℝ)+u*b ∧ (a:ℝ)+u*b ≤ (max a (a+b) : ℤ) := by
  rcases le_total 0 b with hb|hb
  · have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
    simp only [min_eq_left (show a ≤ a+b by omega), max_eq_right (show a ≤ a+b by omega), Int.cast_add]
    constructor <;> nlinarith [mul_nonneg hu hb', mul_nonneg (sub_nonneg.mpr hv) hb']
  · have hb' : (b:ℝ) ≤ 0 := by exact_mod_cast hb
    simp only [min_eq_right (show a+b ≤ a by omega), max_eq_left (show a+b ≤ a by omega), Int.cast_add]
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hu hb',
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hb']

def scale (d : ℝ) (r : RB) : RB := ⟨d*r.x₀,d*r.x₁,d*r.y₀,d*r.y₁⟩

def inside (r : RB) (t x y : ℝ) : Prop :=
  r.x₀ ≤ x+t*y ∧ x+t*y ≤ r.x₁ ∧ r.y₀ ≤ y-t*x ∧ y-t*x ≤ r.y₁

lemma proj_fits {r : RB} {d k : ℤ} (hd : (0:ℝ) ≤ d) {t : ℝ}
    (hk : (k:ℝ) ≤ d*t) (hl : d*t ≤ (k:ℝ)+1) (p : Pt)
    (hi : inside r t p.1 p.2) : fits (scale d r) (projected d k p) := by
  rcases hi with ⟨h₁,h₂,h₃,h₄⟩
  have hu : 0 ≤ (d:ℝ)*t-k := by linarith
  have hv : (d:ℝ)*t-k ≤ 1 := by linarith
  have hx := between hu hv (d*p.1+k*p.2) p.2
  have hy := between hu hv (d*p.2-k*p.1) (-p.1)
  dsimp [fits,scale,projected]
  push_cast at hx hy ⊢
  simp only [sub_eq_add_neg] at hx hy ⊢
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [hx.2, mul_le_mul_of_nonneg_left h₁ hd]
  · nlinarith only [hx.1, mul_le_mul_of_nonneg_left h₂ hd]
  · nlinarith only [hy.2, mul_le_mul_of_nonneg_left h₃ hd]
  · nlinarith only [hy.1, mul_le_mul_of_nonneg_left h₄ hd]

def slopeCheck (ps : List Pt) (D q num k : ℤ) : Bool :=
  check q (num*(D^2+max (k^2) ((k+1)^2))) none none (ps.map (projected D k))

lemma slope_sound {ps : List Pt} {D q num k : ℤ} (hd : 0 < D) (hq : 0 ≤ q)
    (hn : 0 ≤ num) {A B : RB} (ha : good A) (hb : good B) {t : ℝ}
    (hk : (k:ℝ) ≤ D*t) (hl : D*t ≤ (k:ℝ)+1)
    (hc : ∀ p ∈ ps, inside A t p.1 p.2 ∨ inside B t p.1 p.2)
    (hs : slopeCheck ps D q num k = true) :
    (num:ℝ)*(1+t^2) < q*(vol A + vol B) := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have sc (r : RB) (h : good r) : good (scale D r) := by
    exact ⟨mul_le_mul_of_nonneg_left h.1 hd'.le, mul_le_mul_of_nonneg_left h.2 hd'.le⟩
  have scaled := check_sound hq (sc A ha) (sc B hb) _ none none trivial trivial (by
    intro z hz
    rcases List.mem_map.mp hz with ⟨p,hp,rfl⟩
    exact (hc p hp).imp (proj_fits hd'.le hk hl p) (proj_fits hd'.le hk hl p)) hs
  have sqbd : ((D:ℝ)*t)^2 ≤ max ((k:ℝ)^2) (((k:ℝ)+1)^2) := by
    rcases le_total 0 ((D:ℝ)*t) with h|h
    · apply le_trans _ (le_max_right _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ (k:ℝ)+1+D*t)]
    · apply le_trans _ (le_max_left _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (by linarith : 0 ≤ -(k:ℝ)-D*t)]
  push_cast at scaled
  have bound := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((D:ℝ)^2)) sqbd)
    (show (0:ℝ) ≤ num by exact_mod_cast hn)
  have hlarge : (D:ℝ)^2*((num:ℝ)*(1+t^2)) < (D:ℝ)^2*((q:ℝ)*(vol A+vol B)) := by
    calc
      _ = (num:ℝ) * ((D:ℝ)^2 + (D*t)^2) := by ring
      _ < (q:ℝ)*(vol (scale D A) + vol (scale D B)) := bound.trans_lt scaled
      _ = _ := by unfold vol scale; dsimp; ring
  exact lt_of_mul_lt_mul_left hlarge (sq_nonneg _)

def valid (ps : List Pt) (q n d k : ℤ) : Prop :=
  ∀ (A B : RB), good A → good B → ∀ (t : ℝ), (k:ℝ) ≤ d*t → d*t ≤ (k:ℝ)+1 →
    (∀ p ∈ ps, inside A t p.1 p.2 ∨ inside B t p.1 p.2) →
    (n:ℝ)*(1+t^2) < q*(vol A+vol B)

lemma leaf {ps : List Pt} {q n d k : ℤ} (hd : 0 < d) (hq : 0 ≤ q) (hn : 0 ≤ n)
    (hs : slopeCheck ps d q n k = true) : valid ps q n d k := by
  intro A B hA hB t hl hr hc
  exact slope_sound hd hq hn hA hB hl hr hc hs

lemma node {ps : List Pt} {q n d k : ℤ}
    (h₁ : valid ps q n (2*d) (2*k)) (h₂ : valid ps q n (2*d) (2*k+1)) :
    valid ps q n d k := by
  intro A B hA hB t hl hr hc
  by_cases h : (2:ℝ)*d*t ≤ 2*k+1
  · apply h₁ A B hA hB t _ _ hc <;> push_cast <;> linarith
  · apply h₂ A B hA hB t _ _ hc <;> push_cast <;> linarith

end

end

end RectCertificate

namespace RectCertificate
set_option maxRecDepth 12000 in
section
set_option maxHeartbeats 0 in
section

def wt : List Pt := [(0,512), (1792,1536), (3072,3584), (768,3328), (1794,3442), (2432,2560), (384,1920), (896,1024), (243,1403), (1386,1304), (448,768), (534,2470), (2361,3505), (2787,3128), (2147,2104), (1162,1176), (171,1139), (1589,1420), (1452,3404), (2118,3478), (312,1656), (714,920), (2292,2336), (287,676), (1029,1100), (2597,2824), (1274,1240), (459,2195), (123,963), (2028,3468), (1992,1856), (623,868), (1687,1476), (1686,3430), (1491,1364), (182,616), (1920,3456), (1119,3367), (2253,3493), (1099,1140), (1605,3421), (1218,1208), (805,972), (1330,1272), (560,832), (1272,3384), (2073,3473), (225,1337), (1435,1332), (966,1064), (348,1788)]
end

end

end RectCertificate

namespace RectCertificate
section
section

def T : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => false
  | f + 1, d, k => slopeCheck wt d 100 (9501*256^2) k || (T f (2 * d) (2 * k) && T f (2 * d) (2 * k + 1))

lemma T_sound : ∀ f d k, 0 < d → T f d k = true → valid wt 100 (9501*256^2) d k
  | 0, _, _, _, h => nomatch h
  | f + 1, d, k, p, h => by
    simp only [T, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact leaf p (by norm_num) (by norm_num) h
    · exact node (T_sound f _ _ (by omega) h₁) (T_sound f _ _ (by omega) h₂)

set_option maxHeartbeats 0 in
lemma V (k : ℤ) (h : -32 ≤ k) (g : k ≤ 32) : valid wt 100 (9501*256^2) 32 k := T_sound 4 _ _ (by decide) (by interval_cases k <;> decide +kernel)

lemma common_lower {A B : RB} (ha : good A) (hb : good B) {t : ℝ}
    (ht₀ : -1 ≤ t) (ht₁ : t ≤ 1)
    (hc : ∀ p ∈ wt, inside A t ((p.1:ℝ)/256) ((p.2:ℝ)/256) ∨
      inside B t ((p.1:ℝ)/256) ((p.2:ℝ)/256)) :
    (95.01:ℝ)*(1+t^2) < vol A + vol B := by
  let S : RB → RB := scale 256
  have sg (r : RB) (h : good r) : good (S r) :=
    ⟨mul_le_mul_of_nonneg_left h.1 (by norm_num), mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩
  have si (r : RB) (p : Pt) (h : inside r t ((p.1:ℝ)/256) ((p.2:ℝ)/256)) :
      inside (S r) t p.1 p.2 := by
    rcases h with ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨?_,?_,?_,?_⟩ <;> dsimp [S,scale] <;> linarith
  have hc' : ∀ p ∈ wt, inside (S A) t p.1 p.2 ∨ inside (S B) t p.1 p.2 :=
    fun p hp => (hc p hp).imp (si A p) (si B p)
  have hlarge : ((9501*256^2:ℤ):ℝ) * (1+t^2) < 100*(vol (S A)+vol (S B)) := by
    have l := Int.floor_le (32*t)
    have r := Int.lt_floor_add_one (32*t)
    refine V ⌊32*t⌋ (Int.le_floor.2 ?_) (Int.cast_le (R := ℝ).1 ?_) (S A) (S B) (sg A ha) (sg B hb) t ?_ ?_ hc' <;> push_cast <;> linarith
  norm_num [S,scale,vol] at hlarge ⊢
  linarith
end

end

end RectCertificate

namespace Mixed337315
open OMA.S_mo_337315

def half (a b c : ℝ) : Set (ℝ × ℝ) := {p | a*p.1+b*p.2 ≤ c}

def box : Set (ℝ × ℝ) := Set.Icc (0,2) (12,14)
def body : Set (ℝ × ℝ) := (((box ∩ half 4 (-7) (-14)) ∩ half 8 (-5) 26)
    ∩ half (-1) 9 114) ∩ half (-11) 3 6

lemma half_closed (a b c : ℝ) : IsClosed (half a b c) := by
  apply isClosed_le _ continuous_const
  fun_prop

lemma half_convex (a b c : ℝ) : Convex ℝ (half a b c) :=
  convex_halfSpace_le (𝕜:=ℝ) (f:=fun p : ℝ × ℝ => a*p.1+b*p.2)
    (by constructor <;> intros <;> simp <;> ring) c

lemma body_compact : IsCompact body := by
  apply (isCompact_Icc : IsCompact box).of_isClosed_subset
  · exact (((isClosed_Icc.inter (half_closed _ _ _)).inter (half_closed _ _ _)).inter
      (half_closed _ _ _)).inter (half_closed _ _ _)
  · intro p hp
    exact hp.1.1.1.1

lemma box_convex : Convex ℝ box := convex_Icc (𝕜:=ℝ) _ _

lemma body_convex : Convex ℝ body :=
  (((box_convex.inter (half_convex _ _ _)).inter (half_convex _ _ _)).inter
    (half_convex _ _ _)).inter (half_convex _ _ _)

lemma body_open_part : (interior body).Nonempty := by
  let U := Set.Ioo (3:ℝ) 4 ×ˢ Set.Ioo (6:ℝ) 7
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ body := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
    refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;>
      simp only [half, Set.mem_ofPred_eq] <;> linarith
  exact ⟨(7/2,13/2), interior_maximal hsub ho (by norm_num [U])⟩

noncomputable def angled : Fin 2 → Rectangle := ![
  ⟨-5/8,-307/256,13/4,811/104,43/2⟩,
  ⟨-3/11,-6/11,39/11,2,247/16⟩]

lemma angled_covers : Covers body angled := by
  constructor
  · intro i
    fin_cases i <;> norm_num [angled, Rectangle.valid, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rintro ⟨x,y⟩ ⟨⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩, h₄⟩
    change 4*x+-7*y ≤ -14 at h₁
    change 8*x+-5*y ≤ 26 at h₂
    change -1*x+9*y ≤ 114 at h₃
    change -11*x+3*y ≤ 6 at h₄
    by_cases cut : -11*x+3*y+39 ≤ 0
    · refine ⟨0, ?_⟩
      norm_num [Rectangle.contains,angled] <;>
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · refine ⟨1, ?_⟩
      norm_num [Rectangle.contains,angled] <;>
        refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma angled_area : (∑ i, (angled i).area) = (109920:ℝ)/1157 := by
  norm_num [Fin.sum_univ_two, angled, Rectangle.area]

end Mixed337315

namespace Mixed337315
open RectCertificate

private def inScaledBody (p : Pt) : Bool :=
  decide (0 ≤ p.1 ∧ 512 ≤ p.2 ∧ p.1 ≤ 3072 ∧ p.2 ≤ 3584 ∧
    4*p.1-7*p.2 ≤ -3584 ∧ 8*p.1-5*p.2 ≤ 6656 ∧
    -p.1+9*p.2 ≤ 29184 ∧ -11*p.1+3*p.2 ≤ 1536)

set_option maxRecDepth 3000 in
private lemma all_scaled : wt.all inScaledBody = true := by decide +kernel

lemma witness_mem {p : Pt} (hp : p ∈ wt) :
    ((p.1 : ℝ)/256, (p.2 : ℝ)/256) ∈ body := by
  have h := List.all_eq_true.mp all_scaled p hp
  simp only [inScaledBody, decide_eq_true_eq] at h
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  have q0 : (0:ℝ) ≤ p.1 := by exact_mod_cast h0
  have q1 : (512:ℝ) ≤ p.2 := by exact_mod_cast h1
  have q2 : (p.1:ℝ) ≤ 3072 := by exact_mod_cast h2
  have q3 : (p.2:ℝ) ≤ 3584 := by exact_mod_cast h3
  have q4 : 4*(p.1:ℝ)-7*(p.2:ℝ) ≤ -3584 := by exact_mod_cast h4
  have q5 : 8*(p.1:ℝ)-5*(p.2:ℝ) ≤ 6656 := by exact_mod_cast h5
  have q6 : -(p.1:ℝ)+9*(p.2:ℝ) ≤ 29184 := by exact_mod_cast h6
  have q7 : -11*(p.1:ℝ)+3*(p.2:ℝ) ≤ 1536 := by exact_mod_cast h7
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;>
    simp only [half, Set.mem_ofPred_eq] <;> linarith
end Mixed337315

open OMA.S_mo_337315
open Mixed337315

private def measuredBounds (r : Rectangle) : RectCertificate.RB :=
  ⟨r.left,r.right,r.bottom,r.top⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337315.main) := by
  intro claim
  obtain ⟨r,hr,hparallel,_hlong,hbest⟩ := claim body body_compact body_convex body_open_part 2 (by decide)
  let t := (r 0).slope
  have heq : (r 1).slope = (r 0).slope := hparallel 1 0
  have gr (i : Fin 2) : RectCertificate.good (measuredBounds (r i)) :=
    ⟨(hr.1 i).2.2.1.le, (hr.1 i).2.2.2.le⟩
  have hc : ∀ p ∈ RectCertificate.wt,
      RectCertificate.inside (measuredBounds (r 0)) t ((p.1:ℝ)/256) ((p.2:ℝ)/256) ∨
      RectCertificate.inside (measuredBounds (r 1)) t ((p.1:ℝ)/256) ((p.2:ℝ)/256) := by
    intro p hp
    obtain ⟨i, hi⟩ := hr.2 _ (Mixed337315.witness_mem hp)
    fin_cases i
    · exact Or.inl hi
    · right
      change (r 1).contains ((p.1:ℝ)/256, (p.2:ℝ)/256) at hi
      simpa only [Rectangle.contains, heq, t, measuredBounds, RectCertificate.inside] using hi
  have hlow := RectCertificate.common_lower (gr 0) (gr 1) (hr.1 0).1 (hr.1 0).2.1 hc
  have htop := hbest angled angled_covers
  rw [angled_area, Fin.sum_univ_two] at htop
  unfold Rectangle.area at htop
  rw [heq, ← add_div] at htop
  have hpos : 0 < 1+(r 0).slope^2 := by positivity
  have hbound := (div_le_iff₀ hpos).mp htop
  dsimp [t,measuredBounds,RectCertificate.vol] at hlow
  nlinarith [sq_nonneg (r 0).slope]
