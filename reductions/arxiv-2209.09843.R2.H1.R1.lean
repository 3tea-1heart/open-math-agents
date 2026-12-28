import OMAReductions.R_arxiv_2209_09843_R2
import Mathlib

-- Reduction arxiv-2209.09843.R2.H1.R1 of step arxiv-2209.09843.R2.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_arxiv_2209_09843_R2_H1_R1

/-
In the single fractional coefficient case of the unfair 0-1 polynomial
conjecture, let A be the ordinary exponents of the first factor, i its
exceptional exponent, t its weight there, and w the right weights on B.
The set C(n) contains exactly the right exponents in ordinary pairs
with sum n. Call b a branching position if C(i+b) has at least two
members, so i+b has at least three representations including (i,b).

Any counterexample must have two branching positions of distinct
weights. If some weight is below 1-t we get two disjoint forward
orbits for x ↦ 1-t*x. Otherwise we prove t^3+t ≥ 1 and identify
a branch of weight 1-t and another on the forward orbit of t.
The quadratic exception is eliminated by a directed graph argument.

This refines the formulation of @ordinarybob. The first ordinary gap
calculation was also observed in LeftToSolve note 2402730.
-/

open Finset
namespace Fibre

variable {B A : Finset ℕ} {i : ℕ} {C : ℕ → Finset ℕ} {w : ℕ → ℝ} {t : ℝ}
  (hp : ∀ b ∈ B, 0 < w b)
  (hu : ∀ b ∈ B, w b ≤ 1)
  (ht : 0 < t) (ht1 : t < 1)
  (hc : ∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ a ∈ A, a+b=n)
  (he : ∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b)
  (ho : ∀ n, (C n).Nonempty → (∀ b ∈ B, i+b ≠ n) → ∑ v ∈ C n, w v = 1)
  (hmin : ∀ b ∈ B, 1-t ≤ w b)

/- From a nonfixed weight, repeated singleton moves arrive at a row
with at least two ordinary contributions. The exceptional contribution
is a third representation of this sum. -/
include hu ht ht1 hc he in
lemma terminal {b : ℕ} (hb : b ∈ B) (hne : 1-t*w b ≠ w b) :
    ∃ v ∈ B, 2 ≤ (C (i+v)).card ∧ ∃ n : ℕ, (fun x : ℝ => 1-t*x)^[n] (w b) = w v := by
  classical
  let f := fun x : ℝ => 1-t*x
  let F := B.filter fun v => (∃ n : ℕ, f^[n] (w b) = w v) ∧ f (w v) ≠ w v
  have hb' : b ∈ F := mem_filter.mpr ⟨hb,⟨0,rfl⟩,hne⟩
  obtain ⟨v,hv,hbest⟩ := exists_min_image F (fun j => |f (w j) - w j|) ⟨b,hb'⟩
  obtain ⟨hvB,hr,hn⟩ := mem_filter.mp hv
  refine ⟨v,hvB,?_,hr⟩
  by_contra! hsmall
  have hsum := he v hvB
  have hneC : (C (i+v)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    nlinarith [hu v hvB]
  obtain ⟨u,hs⟩ := card_eq_one.mp (show (C (i+v)).card = 1 by
    have := card_pos.mpr hneC
    omega)
  have huB := ((hc _ u).mp (by rw [hs]; simp)).1
  rw [hs, sum_singleton] at hsum
  have hu' : w u = f (w v) := hsum
  have key : f (w u) - w u = -t * (f (w v) - w v) := by
    rw [hu']
    dsimp [f]
    ring
  have huF : u ∈ F := by
    refine mem_filter.mpr ⟨huB,?_,sub_ne_zero.mp ?_⟩
    · obtain ⟨n,hn'⟩ := hr
      exact ⟨n+1,by rw [Function.iterate_succ_apply',hn',hu']⟩
    · rw [key]
      exact mul_ne_zero (neg_ne_zero.mpr ht.ne') (sub_ne_zero.mpr hn)
  have hbad := hbest u huF
  rw [key, abs_mul, abs_neg, abs_of_pos ht] at hbad
  exact (mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hn)) ht1).not_ge hbad

include ht ht1 in
lemma keep_bounds (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) (n : ℕ) :
    0 < (fun y : ℝ => 1-t*y)^[n] x ∧ (fun y : ℝ => 1-t*y)^[n] x ≤ 1 := by
  induction n with
  | zero => exact ⟨hx,hx'⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor <;> nlinarith [ih.1, ih.2]

include ht ht1 in
lemma separate {x : ℝ} (hx : 0 < x) (hsmall : x < 1-t) (n m : ℕ) :
    (fun y : ℝ => 1-t*y)^[n] x ≠ (fun y : ℝ => 1-t*y)^[m] 1 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => change x ≠ 1; linarith
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply]
      have hh := (keep_bounds ht ht1 1 (by norm_num) le_rfl m).2
      nlinarith
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases m with
    | zero =>
      rw [Function.iterate_zero_apply]
      have hh := (keep_bounds ht ht1 x hx (by linarith) n).1
      nlinarith
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact fun e => ih m (mul_left_cancel₀ ht.ne' (sub_right_injective e))

include hp hu ht ht1 hc he in
lemma small {b u : ℕ} (hb : b ∈ B) (hsmall : w b < 1-t) (huB : u ∈ B) (hu1 : w u = 1) :
    ∃ x ∈ B, ∃ y ∈ B, 2 ≤ (C (i+x)).card ∧ 2 ≤ (C (i+y)).card ∧
      ∀ j k : ℕ, (fun v : ℝ => 1-t*v)^[j] (w x) ≠ (fun v : ℝ => 1-t*v)^[k] (w y) := by
  obtain ⟨x,hx,hbx,n,hn⟩ := terminal hu ht ht1 hc he hb
    (by nlinarith [hu b hb])
  obtain ⟨y,hy,hby,m,hm⟩ := terminal hu ht ht1 hc he huB (by rw [hu1]; linarith)
  rw [hu1] at hm
  refine ⟨x,hx,y,hy,hbx,hby,?_⟩
  intro j k
  rw [←hn,←hm,←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact separate ht ht1 (hp b hb) hsmall (j+n) (k+m)

include ht ht1 hu he in
lemma active {b : ℕ} (hb : b ∈ B) : (C (i+b)).Nonempty := by
  by_contra h
  have e := he b hb
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at e
  nlinarith [hu b hb]

include hp hc in
lemma two_cost {n x y : ℕ} (hx : x ∈ C n) (hy : y ∈ C n) (hxy : x ≠ y) :
    w x + w y ≤ ∑ v ∈ C n, w v := by
  have h : ({x,y} : Finset ℕ) ⊆ C n := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  simpa [hxy] using sum_le_sum_of_subset_of_nonneg (f := w) h
    (fun z hz _ => (hp z ((hc _ _).mp hz).1).le)

include hp hc in
lemma alone {n x : ℕ} (hx : x ∈ C n) (h : ∑ v ∈ C n, w v ≤ w x) :
    C n = {x} := by
  ext y
  simp only [mem_singleton]
  constructor
  · intro hy
    by_contra hne
    linarith [two_cost hp hc hy hx hne, hp y ((hc _ _).mp hy).1]
  · rintro rfl
    exact hx

include ht he hp ho in
lemma total {n : ℕ} (hn : (C n).Nonempty) :
    ∑ v ∈ C n, w v ≤ 1 := by
  by_cases h : ∃ b ∈ B, i+b = n
  · obtain ⟨b,hb,rfl⟩ := h
    rw [he b hb]
    exact sub_le_self _ (mul_pos ht (hp b hb)).le
  · push Not at h
    exact (ho n hn h).le

include hp ht hc he ho in
lemma unit_row {n b : ℕ} (hb : b ∈ C n) (h1 : w b = 1) :
    (∀ v ∈ B, i+v ≠ n) ∧ C n = {b} := by
  have hn : ∀ v ∈ B, i+v ≠ n := by
    rintro v hv rfl
    have hle := single_le_sum (f := w) (s := C (i+v))
      (fun y hy => (hp y ((hc _ _).mp hy).1).le) hb
    rw [he v hv,h1] at hle
    linarith [mul_pos ht (hp v hv)]
  exact ⟨hn,alone hp hc hb (by rw [ho n ⟨b,hb⟩ hn,h1])⟩

include hp ht hc he ho in
lemma blocked {b u a : ℕ} (_hb : b ∈ B) (huB : u ∈ B) (hu1 : w u = 1)
    (ha : a ∈ A) (hab : a+b = i+u) {c v : ℕ} (hcA : c ∈ A)
    (hv : v ∈ B) (heq : c+b = i+v) : v = u := by
  have hx : u ∈ C (c+u) := (hc _ _).mpr ⟨huB,c,hcA,rfl⟩
  have hy : v ∈ C (c+u) := (hc _ _).mpr ⟨hv,a,ha,by omega⟩
  rw [(unit_row hp ht hc he ho hx hu1).2] at hy
  exact mem_singleton.mp hy

include hc he hp hu ht ht1 ho in
lemma endpoints (hi : i ∉ A) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ u ∈ B, ∃ b ∈ B, ∃ x ∈ B,
      a+b = i+u ∧ a+x = c+b ∧ a<c ∧ w u=1 ∧ w b=1-t ∧ w x=t ∧
      (∀ d ∈ A, a ≤ d) ∧ (∀ v ∈ B, w v < 1 → b ≤ v) := by
  obtain ⟨u,huB,hlo⟩ := exists_min_image B id hB
  obtain ⟨z,hzB,hhi⟩ := exists_max_image B id hB
  simp only [id_eq] at hlo hhi
  obtain ⟨r,hr⟩ := active hu ht ht1 he huB
  obtain ⟨hrB,d,hd,heq⟩ := (hc _ _).mp hr
  have hdi : d ≠ i := by rintro rfl; contradiction
  have hd' : d < i := by have := hlo r hrB; omega
  obtain ⟨a,ha,hfirst⟩ := exists_min_image A id ⟨d,hd⟩
  simp only [id_eq] at hfirst
  have hai : a < i := lt_of_le_of_lt (hfirst d hd) hd'
  have hu1 : w u=1 := by
    have hC : C (a+u) = {u} := by
      ext v
      rw [hc,mem_singleton]
      constructor
      · rintro ⟨hv,f,hf,h⟩
        have := hlo v hv
        have := hfirst f hf
        omega
      · rintro rfl
        exact ⟨huB,a,ha,rfl⟩
    have h := ho (a+u) (by rw [hC]; simp) (by
      intro v hv
      have := hlo v hv
      omega)
    simpa [hC] using h
  obtain ⟨v,hv⟩ := active hu ht ht1 he hzB
  obtain ⟨hvB,f,hf,heq'⟩ := (hc _ _).mp hv
  have haf : a < f := by have := hhi v hvB; omega
  obtain ⟨c,hc',hnext⟩ := exists_min_image (A.filter (a < ·)) id
    ⟨f,mem_filter.mpr ⟨hf,haf⟩⟩
  obtain ⟨hcA,hac⟩ := mem_filter.mp hc'
  simp only [id_eq] at hnext
  have hw : w r < 1 := by
    have hl := single_le_sum (f := w) (s := C (i+u))
      (fun y hy => (hp y ((hc _ _).mp hy).1).le) hr
    rw [he u huB,hu1] at hl
    linarith
  obtain ⟨b,hb,hleast⟩ := exists_min_image (B.filter (fun j => w j < 1)) id
    ⟨r,mem_filter.mpr ⟨hrB,hw⟩⟩
  obtain ⟨hbB,hb1⟩ := mem_filter.mp hb
  simp only [id_eq,mem_filter,and_imp] at hleast
  have hab : a+b=i+u := by
    have le : a+b ≤ i+u := by have := hleast r hrB hw; have := hfirst d hd; omega
    by_contra hn
    have hm : C (a+b) = {b} := by
      ext y
      rw [mem_singleton]
      constructor
      · intro hy
        obtain ⟨hyB,g,hg,hgy⟩ := (hc _ _).mp hy
        have hwy : w y < 1 := by
          apply lt_of_le_of_ne (hu y hyB)
          intro hy1
          have hh : b ∈ C (a+b) := (hc _ _).mpr ⟨hbB,a,ha,rfl⟩
          rw [(unit_row hp ht hc he ho hy hy1).2,mem_singleton] at hh
          exact hb1.ne (hh.symm ▸ hy1)
        have := hleast y hyB hwy
        have := hfirst g hg
        omega
      · rintro rfl
        exact (hc _ _).mpr ⟨hbB,a,ha,rfl⟩
    have h := ho (a+b) (by rw [hm]; simp) (by intro y hy; have := hlo y hy; omega)
    rw [hm,sum_singleton] at h
    exact hb1.ne h
  have hbC : b ∈ C (i+u) := (hc _ _).mpr ⟨hbB,a,ha,hab⟩
  have hs : C (i+u) = {b} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨hyB,g,hg,hgy⟩ := (hc _ _).mp hy
      have hwy := single_le_sum (f := w) (s := C (i+u))
        (fun z hz => (hp z ((hc _ _).mp hz).1).le) hy
      rw [he u huB,hu1] at hwy
      have := hleast y hyB (by linarith)
      have := hfirst g hg
      omega
    · rintro rfl; exact hbC
  have hwB := he u huB
  rw [hs,sum_singleton,hu1,mul_one] at hwB
  have hb' : b ∈ C (c+b) := (hc _ _).mpr ⟨hbB,c,hcA,rfl⟩
  have sum := ho (c+b) ⟨b,hb'⟩ (by
    intro y hy e
    have := blocked hp ht hc he ho hbB huB hu1 ha hab hcA hy e.symm
    omega)
  have hother : ∀ y ∈ C (c+b), y ≠ b → a+y=c+b := by
    intro y hy hyb
    obtain ⟨hyB,g,hg,hgy⟩ := (hc _ _).mp hy
    have hw' : w y < 1 := by
      apply lt_of_le_of_ne (hu y hyB)
      intro hy1
      have := hb'
      rw [(unit_row hp ht hc he ho hy hy1).2,mem_singleton] at this
      exact hyb this.symm
    have := hleast y hyB hw'
    have := hfirst g hg
    by_cases h : a < g
    · have := hnext g (mem_filter.mpr ⟨hg,h⟩)
      omega
    · omega
  have hn : ((C (c+b)).erase b).Nonempty := by
    by_contra hn
    rw [← add_sum_erase _ w hb', not_nonempty_iff_eq_empty.mp hn,sum_empty] at sum
    linarith
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hxb,hxC⟩ := mem_erase.mp hx
  have hax := hother x hxC hxb
  have hsingle : (C (c+b)).erase b = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      have hh := mem_erase.mp hy
      have := hother y hh.2 hh.1
      omega
    · rintro rfl; exact hx
  rw [← add_sum_erase _ w hb',hsingle,sum_singleton] at sum
  exact ⟨a,ha,c,hcA,u,huB,b,hbB,x,((hc _ _).mp hxC).1,hab,hax,hac,hu1,hwB,
    by linarith,hfirst,hleast⟩

include hp hc hmin in
lemma gap {n : ℕ} (h : 2 ≤ (C n).card) : 2*(1-t) ≤ ∑ v ∈ C n, w v := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
  linarith [two_cost hp hc hx hy hxy, hmin x ((hc _ _).mp hx).1, hmin y ((hc _ _).mp hy).1]

include ht ht1 hu he in
lemma solo {b : ℕ} (hb : b ∈ B) (h : ¬2 ≤ (C (i+b)).card) :
    ∃ y ∈ C (i+b), w y = 1-t*w b := by
  have cp := card_pos.mpr (active hu ht ht1 he hb)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (C (i+b)).card=1 by omega)
  have e := he b hb
  rw [hy,sum_singleton] at e
  exact ⟨y,by rw [hy]; simp,e⟩

include ht hp hc he ho hmin in
lemma must_charge {n y : ℕ} (hy : y ∈ C n) (hlo : t < w y) (hhi : w y < 1) :
    ∃ v ∈ B, i+v=n ∧ w y = 1-t*w v := by
  have hs : C n = {y} := by
    ext z
    rw [mem_singleton]
    constructor
    · intro hz
      by_contra hne
      have := total hp ht he ho (show (C n).Nonempty from ⟨y,hy⟩)
      linarith [two_cost hp hc hy hz (Ne.symm hne), hmin z ((hc _ _).mp hz).1]
    · rintro rfl; exact hy
  by_cases h : ∃ v ∈ B, i+v=n
  · obtain ⟨v,hv,rfl⟩ := h
    exact ⟨v,hv,rfl,by simpa [hs] using he v hv⟩
  · push Not at h
    have := ho n ⟨y,hy⟩ h
    simp only [hs,sum_singleton] at this
    exact (hhi.ne this).elim

include hp hu ht ht1 hc he ho hmin in
lemma first_branch {a c b x : ℕ} (ha : a ∈ A) (hca : c ∈ A)
    (hb : b ∈ B) (hx : x ∈ B) (hax : a+x=c+b) (hw : w b=1-t) (hxt : w x=t)
    (hfirst : ∀ d ∈ A, a ≤ d) (hleast : ∀ v ∈ B, w v < 1 → b ≤ v)
    (hhalf : 1 < 2*t) : 2 ≤ (C (i+b)).card := by
  by_contra h
  obtain ⟨y,hy,hwy⟩ := solo hu ht ht1 he hb h
  obtain ⟨hyB,d,hd,hd'⟩ := (hc _ _).mp hy
  have hy' : y ∈ C (a+y) := (hc _ _).mpr ⟨hyB,a,ha,rfl⟩
  rw [hw] at hwy
  obtain ⟨v,hv,hv',hv''⟩ := must_charge hp ht hc he ho hmin hy'
    (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]) (by nlinarith)
  have hwv : w v = 1-t := by
    apply mul_left_cancel₀ ht.ne'
    linarith
  have hbv := hleast v hv (by linarith)
  have had := hfirst d hd
  have hyc : y ∈ C (i+x) := (hc _ _).mpr ⟨hyB,c,hca,by omega⟩
  have hl := single_le_sum (f := w) (s := C (i+x))
    (fun z hz => (hp z ((hc _ _).mp hz).1).le) hyc
  rw [he x hx,hxt] at hl
  nlinarith

include hp hu ht ht1 hc he hmin in
lemma small_half {u : ℕ} (huB : u ∈ B) (hu1 : w u=1) : 1 < 2*t := by
  obtain ⟨v,hv,hd,_⟩ := terminal hu ht ht1 hc he huB (by rw [hu1]; linarith)
  have h := gap hp hc hmin hd
  rw [he v hv] at h
  linarith [mul_pos ht (hp v hv)]

include ht ht1 in
lemma closed_interval (htwo : 3*t ≤ 2) (x : ℝ) (hx : 1-2*t*(1-t) ≤ x)
    (hx' : x ≤ 2*(1-t)) (n : ℕ) :
    let y := (fun z : ℝ => 1-t*z)^[n] x
    1-2*t*(1-t) ≤ y ∧ y ≤ 2*(1-t) ∧ 1-t*y < 2*(1-t) := by
  have rule (z : ℝ) (hz : 1-2*t*(1-t) ≤ z) : 1-t*z < 2*(1-t) := by
    have hq : 0 < 1-2*t^2 := by nlinarith
    nlinarith only [mul_pos (sub_pos.mpr ht1) hq, mul_le_mul_of_nonneg_left hz ht.le]
  induction n with
  | zero => exact ⟨hx,hx',rule x hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only at ih ⊢
    have hl := mul_le_mul_of_nonneg_left ih.2.1 ht.le
    refine ⟨by linarith, ih.2.2.le, rule _ (by linarith)⟩

include hp hu ht ht1 hc he hmin in
lemma interval_fixed (htwo : 3*t ≤ 2) {b : ℕ} (hb : b ∈ B)
    (hlo : 1-2*t*(1-t) ≤ w b) (hhi : w b ≤ 2*(1-t)) :
    1-t*w b = w b := by
  by_contra hn
  obtain ⟨v,hv,hd,n,e⟩ := terminal hu ht ht1 hc he hb hn
  have h := gap hp hc hmin hd
  rw [he v hv, ←e] at h
  exact (closed_interval ht ht1 htwo _ hlo hhi n).2.2.not_ge h

/- A finite directed graph in which every vertex has two predecessors
and any two distinct successors complete a parallelogram cannot have
a sink. A vertex with at most one successor must have a predecessor
with at most one successor. Such predecessors cannot be shared. -/
lemma no_sink (D : Finset ℕ) (E : ℕ → ℕ → Prop)
    (two : ∀ x ∈ D, ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ E p x ∧ E q x)
    (uniq : ∀ r ∈ D, ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ D,
      E x r → E z r → E y r → z ≠ x → y ≠ x → z=y)
    (close : ∀ p ∈ D, ∀ x ∈ D, ∀ z ∈ D, E p x → E p z → z ≠ x →
      ∃ r ∈ D, E x r ∧ E z r ∧ p+r=x+z)
    {b : ℕ} (hb : b ∈ D) (sink : ∀ x ∈ D, ¬ E b x) : False := by
  classical
  let low := fun p => ∀ x ∈ D, ∀ y ∈ D, E p x → E p y → x=y
  let L := D.filter low
  have hbL : b ∈ L := mem_filter.mpr ⟨hb, fun x hx _ _ e _ => (sink x hx e).elim⟩
  have other {p x} (hx : x ∈ D) (e : E p x) (h : ¬low p) :
      ∃ z ∈ D, E p z ∧ z ≠ x := by
    by_contra! hn
    exact h (fun z hz y hy ez ey => (hn z hz ez).trans (hn y hy ey).symm)
  have prev : ∀ x ∈ L, ∃ p ∈ L.erase b, E p x := by
    intro x hx
    obtain ⟨hxD,hlow⟩ := mem_filter.mp hx
    obtain ⟨p,hp,q,hq,hpq,ep,eq⟩ := two x hxD
    have good {u} (huD : u ∈ D) (eu : E u x) (hl : low u) :
        ∃ p ∈ L.erase b, E p x := by
      have hn : u ≠ b := by rintro rfl; exact sink x hxD eu
      exact ⟨u,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨huD,hl⟩⟩,eu⟩
    by_cases lp : low p
    · exact good hp ep lp
    by_cases lq : low q
    · exact good hq eq lq
    obtain ⟨z,hz,ez,hzx⟩ := other hxD ep lp
    obtain ⟨y,hy,ey,hyx⟩ := other hxD eq lq
    obtain ⟨r,hr,ex,ez',s⟩ := close p hp x hxD z hz ep ez hzx
    obtain ⟨r',hr',ex',ey',s'⟩ := close q hq x hxD y hy eq ey hyx
    have hrr := hlow r hr r' hr' ex ex'
    subst r'
    have := uniq r hr x hxD z hz y hy ex ez' ey' hzx hyx
    omega
  choose! f hf he using prev
  have le : L.card ≤ (L.erase b).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => hf x hx
    · intro x hx y hy hxy
      have h := (mem_filter.mp (mem_erase.mp (hf x hx)).2).2
      exact h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (he x hx) (hxy.symm ▸ he y hy)
  exact (card_erase_lt_of_mem hbL).not_ge le

include hp hu ht ht1 hc he ho hmin in
lemma golden (htwo : 3*t ≤ 2) (hg : 1-t*t=t)
    {a b u : ℕ} (hb : b ∈ B) (hw : w b=1-t) (huB : u ∈ B) (hu1 : w u=1)
    (ha : a ∈ A) (hab : a+b=i+u) : False := by
  classical
  let D := B.filter fun x => w x=1-t
  let E := fun p x => p ∈ C (i+x)
  have gt : 1 < 2*t := small_half hp hu ht ht1 hc he hmin huB hu1
  have sm : 3*t < 2 := by nlinarith
  have sumD {x} (hx : x ∈ D) : ∑ v ∈ C (i+x), w v = 2*(1-t) := by
    obtain ⟨hxB,hwx⟩ := mem_filter.mp hx
    rw [he x hxB,hwx]
    linarith
  have two : ∀ x ∈ D, ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ E p x ∧ E q x := by
    intro x hx
    obtain ⟨hxB,hwx⟩ := mem_filter.mp hx
    have h2 : 2 ≤ (C (i+x)).card := by
      by_contra hn
      obtain ⟨y,hy,hwy⟩ := solo hu ht ht1 he hxB hn
      have hw' : w y = 2*(1-t) := by rw [hwy,hwx]; linarith
      have h := interval_fixed hp hu ht ht1 hc he hmin htwo ((hc _ _).mp hy).1
        (by rw [hw']; nlinarith) hw'.le
      rw [hw'] at h
      nlinarith
    obtain ⟨p,hpC,q,hqC,hpq⟩ := one_lt_card.mp h2
    have hpB := ((hc _ _).mp hpC).1
    have hqB := ((hc _ _).mp hqC).1
    have hcost := two_cost hp hc hpC hqC hpq
    rw [sumD hx] at hcost
    have hl := hmin p hpB
    have hr := hmin q hqB
    exact ⟨p,mem_filter.mpr ⟨hpB,by linarith⟩,q,mem_filter.mpr ⟨hqB,by linarith⟩,
      hpq,hpC,hqC⟩
  refine no_sink D E two ?_ ?_ (mem_filter.mpr ⟨hb,hw⟩) ?_
  · intro r hr x hx z hz y hy ex ez ey hzx hyx
    change x ∈ C (i+r) at ex
    have hsum := sumD hr
    rw [← add_sum_erase _ w ex,(mem_filter.mp hx).2] at hsum
    by_contra hne
    have hsub : ({z,y} : Finset ℕ) ⊆ (C (i+r)).erase x := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_erase.mpr ⟨hzx,ez⟩
      · exact mem_erase.mpr ⟨hyx,ey⟩
    have hl := sum_le_sum_of_subset_of_nonneg (f := w) hsub
      (fun j hj _ => (hp j ((hc _ _).mp (mem_erase.mp hj).2).1).le)
    rw [sum_pair hne,(mem_filter.mp hz).2,(mem_filter.mp hy).2] at hl
    linarith
  · intro p _ x hx z hz ex ez hne
    obtain ⟨_,d,hd,hd'⟩ := (hc _ _).mp ex
    obtain ⟨_,f,hf,hf'⟩ := (hc _ _).mp ez
    obtain ⟨hxB,hxw⟩ := mem_filter.mp hx
    obtain ⟨hzB,hzw⟩ := mem_filter.mp hz
    have ex' : x ∈ C (f+x) := (hc _ _).mpr ⟨hxB,f,hf,rfl⟩
    have ez' : z ∈ C (f+x) := (hc _ _).mpr ⟨hzB,d,hd,by omega⟩
    have hs : ∑ v ∈ C (f+x), w v = 2*(1-t) := by
      rw [← add_sum_erase _ w ex']
      have hz' := mem_erase.mpr (show z ≠ x ∧ z ∈ C (f+x) from ⟨hne,ez'⟩)
      have hs : (C (f+x)).erase x = {z} := by
        ext j
        rw [mem_singleton]
        constructor
        · intro hj
          by_contra hn
          have sub : ({j,z} : Finset ℕ) ⊆ (C (f+x)).erase x := by
            intro v hv
            simp only [mem_insert,mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption
          have hle := sum_le_sum_of_subset_of_nonneg (f := w) sub
            (fun k hk _ => (hp k ((hc _ _).mp (mem_erase.mp hk).2).1).le)
          have htot := total hp ht he ho (show (C (f+x)).Nonempty from ⟨x,ex'⟩)
          rw [← add_sum_erase _ w ex'] at htot
          rw [sum_pair hn] at hle
          linarith [hmin j ((hc _ _).mp (mem_erase.mp hj).2).1]
        · rintro rfl; exact hz'
      rw [hs,sum_singleton,hxw,hzw]
      ring
    have hrow : ∃ r ∈ B, i+r=f+x := by
      by_contra! hn
      linarith [ho (f+x) ⟨x,ex'⟩ hn]
    obtain ⟨r,hr,hr'⟩ := hrow
    rw [←hr'] at ex' ez' hs
    rw [he r hr] at hs
    have hw' : w r = 1-t := by
      apply mul_left_cancel₀ ht.ne'
      linarith
    exact ⟨r,mem_filter.mpr ⟨hr,hw'⟩,ex',ez',by omega⟩
  · intro x hx hbx
    obtain ⟨hxB,hxw⟩ := mem_filter.mp hx
    obtain ⟨_,c,hcA,hc'⟩ := (hc _ _).mp hbx
    have h := blocked hp ht hc he ho hb huB hu1 ha hab hcA hxB hc'
    rw [h,hu1] at hxw
    linarith

include ht ht1 in
lemma inside {x : ℝ} (lo : 1-t < x) (hi : x < 1) (n : ℕ) :
    1-t < (fun z => 1-t*z)^[n] x ∧ (fun z => 1-t*z)^[n] x < 1 := by
  induction n with
  | zero => exact ⟨lo,hi⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor <;> nlinarith [ih.1,ih.2]

include ht ht1 in
lemma period_bound (hbig : 2 < 3*t) (n : ℕ) :
    let x := (fun z : ℝ => 1-t*z)^[n] t
    1-t^2 ≤ x ∧ x ≤ t := by
  induction n with
  | zero => exact ⟨by change 1-t^2 ≤ t; nlinarith,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only at ih ⊢
    have h : 0 < t^2+t-1 := by nlinarith
    constructor
    · nlinarith [ih.2]
    · nlinarith only [mul_pos (sub_pos.mpr ht1) h,mul_le_mul_of_nonneg_left ih.1 ht.le]

include hp hu ht ht1 hc he ho hmin in
lemma large (hi : i ∉ A) (hB : B.Nonempty) :
    2 < 3*t ∧ 1 ≤ t^3+t ∧
    ∃ b ∈ B, ∃ y ∈ B, 2 ≤ (C (i+b)).card ∧ 2 ≤ (C (i+y)).card ∧
      w b = 1-t ∧ 1-t < w y ∧ 1-t^2 ≤ w y ∧ w y ≤ t ∧
      ∃ n : ℕ, (fun z => 1-t*z)^[n] t = w y := by
  obtain ⟨a,ha,c,hcA,u,huB,b,hb,x,hx,hab,hax,_,hu1,hw,hxt,hfirst,hleast⟩ :=
    endpoints hp hu ht ht1 hc he ho hi hB
  have hhalf := small_half hp hu ht ht1 hc he hmin huB hu1
  have hbig : 2 < 3*t := by
    by_contra! htwo
    have hg := interval_fixed hp hu ht ht1 hc he hmin htwo hx
      (by rw [hxt]; nlinarith) (by rw [hxt]; linarith)
    rw [hxt] at hg
    exact golden hp hu ht ht1 hc he ho hmin htwo hg hb hw huB hu1 ha hab
  have hbranch := first_branch hp hu ht ht1 hc he ho hmin ha hcA hb hx hax hw hxt
    hfirst hleast hhalf
  obtain ⟨y,hy,hy2,n,hn⟩ := terminal hu ht ht1 hc he hx (by rw [hxt]; nlinarith)
  rw [hxt] at hn
  have hw' := (inside ht ht1 (show 1-t < t by linarith) ht1 n).1
  have bounds := period_bound ht ht1 hbig n
  dsimp only at bounds
  rw [hn] at bounds hw'
  have hcub : 1 ≤ t^3+t := by
    have h := gap hp hc hmin hy2
    rw [he y hy] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left bounds.1 ht.le]
  exact ⟨hbig,hcub,b,hb,y,hy,hbranch,hy2,hw,hw',bounds.1,bounds.2,n,hn⟩

/- Separate out the exceptional contribution in the original convolution. -/
lemma convert_rows {L : Finset ℕ} (hi : i ∈ L)
    (hc' : ∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ a ∈ L.erase i, a+b=n)
    (hs : ∀ a ∈ L, ∀ b ∈ B,
      ∑ pair ∈ (antidiagonal (a+b)).filter (fun z => z.1 ∈ L ∧ z.2 ∈ B),
        (if pair.1 = i then t else 1) * w pair.2 = 1) :
    (∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b) ∧
    (∀ n, (C n).Nonempty → (∀ b ∈ B, i+b ≠ n) → ∑ v ∈ C n, w v = 1) := by
  let P := fun n : ℕ => (antidiagonal n).filter
      (fun z : ℕ × ℕ => z.1 ∈ L ∧ z.2 ∈ B)
  let cost := fun pair : ℕ × ℕ => (if pair.1 = i then t else 1) * w pair.2
  have pm (n a b : ℕ) : (a,b) ∈ P n ↔ a+b=n ∧ a ∈ L ∧ b ∈ B := by
    simp [P]
  have rest (n : ℕ) : ∑ z ∈ (P n).filter (fun z => z.1 ≠ i), cost z =
      ∑ v ∈ C n, w v := by
    refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      obtain ⟨h,hne⟩ := mem_filter.mp h
      obtain ⟨heq,ha,hb⟩ := (pm _ _ _).mp h
      exact (hc' _ _).mpr ⟨hb,a,mem_erase.mpr ⟨hne,ha⟩,heq⟩
    · rintro ⟨a,b⟩ h ⟨c,d⟩ k e
      have := ((pm _ _ _).mp (mem_filter.mp h).1).1
      have := ((pm _ _ _).mp (mem_filter.mp k).1).1
      simp only [Prod.mk.injEq] at *
      constructor <;> omega
    · intro b hb
      obtain ⟨hb,a,ha,heq⟩ := (hc' _ _).mp hb
      exact ⟨(a,b), mem_filter.mpr ⟨(pm _ _ _).mpr
        ⟨heq,(mem_erase.mp ha).2,hb⟩,(mem_erase.mp ha).1⟩,rfl⟩
    · intro z hz
      simp [cost,(mem_filter.mp hz).2]
  have split (n : ℕ) (h : ∑ z ∈ P n, cost z = 1) :
      (∑ z ∈ (P n).filter (fun z => z.1=i), cost z) + ∑ v ∈ C n, w v = 1 := by
    rw [← rest n]
    exact (sum_filter_add_sum_filter_not (P n) (fun z => z.1=i) cost).trans h
  constructor
  · intro b hb
    have h := split (i+b) (hs i hi b hb)
    have key : (P (i+b)).filter (fun z => z.1=i) = {(i,b)} := by
      ext ⟨a,v⟩
      simp only [mem_filter,pm,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨e,_,_⟩,e'⟩
        exact ⟨e',by omega⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨rfl,hi,hb⟩,rfl⟩
    rw [key,sum_singleton,show cost (i,b) = t*w b by simp [cost]] at h
    linarith
  · rintro n ⟨b,hb⟩ hnone
    obtain ⟨hb',a,ha,e⟩ := (hc' _ _).mp hb
    subst n
    have h := split (a+b) (hs a (mem_erase.mp ha).2 b hb')
    have key : (P (a+b)).filter (fun z => z.1=i) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨c,d⟩ hz
      obtain ⟨hcd,hc⟩ := mem_filter.mp hz
      obtain ⟨eq,_,hd⟩ := (pm _ _ _).mp hcd
      exact hnone d hd (by change c=i at hc; omega)
    simpa [key] using h
end Fibre

/-- The small-weight case reduced to two rows with at least three
representations, whose labels have disjoint forward orbits. -/
def H1 : Prop :=
  ∀ (A B : Finset ℕ) (i : ℕ) (t : ℝ) (w : ℕ → ℝ) (C : ℕ → Finset ℕ),
    i ∉ A → B.Nonempty → 0 < t → t < 1 →
    (∀ b ∈ B, 0 < w b) → (∀ b ∈ B, w b ≤ 1) →
    (∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ a ∈ A, a+b=n) →
    (∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b) →
    (∀ n, (C n).Nonempty → (∀ b ∈ B, i+b ≠ n) → ∑ v ∈ C n, w v = 1) →
    (∃ b ∈ B, w b < 1-t) →
    (∃ x ∈ B, ∃ y ∈ B, 2 ≤ (C (i+x)).card ∧ 2 ≤ (C (i+y)).card ∧
      ∀ j k : ℕ, (fun v : ℝ => 1-t*v)^[j] (w x) ≠ (fun v : ℝ => 1-t*v)^[k] (w y)) →
    False

/-- Without small weights the exceptional coefficient is large, the
first fractional label branches, and a second branch lies in the orbit of t. -/
def H2 : Prop :=
  ∀ (A B : Finset ℕ) (i : ℕ) (t : ℝ) (w : ℕ → ℝ) (C : ℕ → Finset ℕ),
    i ∉ A → B.Nonempty → 0 < t → t < 1 →
    (∀ b ∈ B, 0 < w b) → (∀ b ∈ B, w b ≤ 1) →
    (∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ a ∈ A, a+b=n) →
    (∀ b ∈ B, ∑ v ∈ C (i+b), w v = 1-t*w b) →
    (∀ n, (C n).Nonempty → (∀ b ∈ B, i+b ≠ n) → ∑ v ∈ C n, w v = 1) →
    (∀ b ∈ B, 1-t ≤ w b) → 2 < 3*t → 1 ≤ t^3+t →
    (∃ b ∈ B, ∃ y ∈ B, 2 ≤ (C (i+b)).card ∧ 2 ≤ (C (i+y)).card ∧
      w b = 1-t ∧ 1-t < w y ∧ 1-t^2 ≤ w y ∧ w y ≤ t ∧
      ∃ n : ℕ, (fun z => 1-t*z)^[n] t = w y) →
    False

theorem main : H1 → H2 → OMA.R_arxiv_2209_09843_R2.H1 := by
  intro hsmall hlarge L B holes i hi hh hhcard _ t ht ht1 w hw hs
  let A := L.erase i
  let C : ℕ → Finset ℕ := fun n => B.filter fun b => ∃ a ∈ A, a+b=n
  have hC : ∀ n b, b ∈ C n ↔ b ∈ B ∧ ∃ a ∈ A, a+b=n := fun _ _ => mem_filter
  have hB : B.Nonempty := (card_pos.mp (show 0 < holes.card by omega)).mono hh
  have hp : ∀ b ∈ B, 0 < w b := by
    intro b hb
    by_cases h : b ∈ holes
    · exact ((hw b hb).1 h).1
    · rw [(hw b hb).2 h]; norm_num
  have hu : ∀ b ∈ B, w b ≤ 1 := by
    intro b hb
    by_cases h : b ∈ holes
    · exact ((hw b hb).1 h).2.le
    · exact ((hw b hb).2 h).le
  obtain ⟨he,ho⟩ := Fibre.convert_rows hi hC hs
  have hi' : i ∉ A := notMem_erase _ _
  by_cases h : ∃ b ∈ B, w b < 1-t
  · refine hsmall A B i t w C hi' hB ht ht1 hp hu hC he ho h ?_
    obtain ⟨b,hb,hwb⟩ := h
    obtain ⟨_,_,_,_,u,huB,_,_,_,_,_,_,_,hu1,_⟩ :=
      Fibre.endpoints hp hu ht ht1 hC he ho hi' hB
    exact Fibre.small hp hu ht ht1 hC he hb hwb huB hu1
  · push Not at h
    obtain ⟨hbig,hcub,hbranches⟩ := Fibre.large hp hu ht ht1 hC he ho h hi' hB
    exact hlarge A B i t w C hi' hB ht ht1 hp hu hC he ho h hbig hcub hbranches

end OMA.R_arxiv_2209_09843_R2_H1_R1
