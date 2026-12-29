import OMAStatements.S_mo_496035
open OMA.S_mo_496035
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace Node

variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {C : Coordinates X} {n : ℕ}

-- Skeleton. A finite proposed list misses a cocycle constructed at increasing
-- precision. The tests of that cocycle come from two oriented triangles on
-- the affine chart of the singular point. The two boundary terms in the
-- test are killed by the diagonal coefficient. Successive weights then
-- give a single class outside the rational span of the proposed list.

-- The sums are locally finite on every thickening. No single power of p
-- annihilating all thickenings is used.
def weighted (z : ℕ → Cochain p C n) (k : ℕ) : Cochain p C n :=
  fun T v => ∑ i ∈ Finset.range k, (p : T.B) ^ i * z i T v

theorem weighted_stable (z : ℕ → Cochain p C n) (T : Thickening p X)
    (v : Fin (n+1) → Vertex C T) {a b : ℕ} (ha : (p : T.B)^a = 0)
    (hb : (p : T.B)^b = 0) : weighted z a T v = weighted z b T v := by
  have h : ∀ i j : ℕ, i ≤ j → (p : T.B)^i = 0 → weighted z i T v = weighted z j T v := by
    intro i j hij hi
    apply Finset.sum_subset (Finset.range_mono hij)
    intro x _ hx
    have hix : i ≤ x := Nat.le_of_not_gt (mt Finset.mem_range.mpr hx)
    rw [pow_eq_zero_of_le hix hi, zero_mul]
  rcases le_total a b with hab | hba
  · exact h a b hab ha
  · exact (h b a hba hb).symm

def series (z : ℕ → Cochain p C n) : Cochain p C n :=
  fun T v => weighted z (Classical.choose T.nil) T v

theorem series_at (z : ℕ → Cochain p C n) (T : Thickening p X)
    (v : Fin (n+1) → Vertex C T) {k : ℕ} (hk : (p : T.B)^k = 0) :
    series z T v = weighted z k T v :=
  weighted_stable z T v (Classical.choose_spec T.nil) hk

theorem series_cocycle (z : ℕ → Cochain p C n) (hz : ∀ i, Cocycle (z i)) :
    Cocycle (series z) := by
  constructor
  · intro T S f g hf hr hb hd v w hw
    obtain ⟨k,hk⟩ := T.nil
    have hk' : (p : S.B)^k = 0 := by
      simpa using congrArg g hk
    rw [series_at _ _ _ hk, series_at _ _ _ hk']
    unfold weighted
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, map_pow, map_natCast, (hz i).1 T S f g hf hr hb hd v w hw]
  · intro T v
    obtain ⟨k,hk⟩ := T.nil
    unfold delta
    simp_rw [series_at _ _ _ hk, weighted, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [mul_left_comm _ ((p : T.B)^i)]
    rw [← Finset.mul_sum]
    change (p : T.B)^i * delta (z i) T v = 0
    rw [(hz i).2 T v, mul_zero]

def Escape (p : ℕ) [Fact p.Prime] (C : Coordinates X) (n : ℕ) : Prop :=
  ∀ (k r : ℕ) (b : Fin r → Cochain p C (n+1)) (y : Cochain p C (n+1)),
    ∃ z : Cochain p C (n+1), Cocycle z ∧
    ∃ T : Thickening p X, (p : T.B)^(2*k+1) = 0 ∧
      ∀ (a : Fin r → ℤ_[p]) (c : Cochain p C n), Compatible c →
      ¬ ∀ v, (p : T.B)^k * (y T v + (p : T.B)^k * z T v) =
        (∑ j, T.baseMap (a j) * b j T v) + delta c T v

theorem series_prefix (z : ℕ → Cochain p C n) (T : Thickening p X)
    (v : Fin (n+1) → Vertex C T) {k : ℕ} (hk : (p : T.B)^(2*k+1) = 0) :
    (p : T.B)^k * series z T v =
      (p : T.B)^k * (weighted z k T v + (p : T.B)^k * z k T v) := by
  rw [series_at _ _ _ hk]
  have he : weighted z k T v + (p : T.B)^k * z k T v = weighted z (k+1) T v :=
    (Finset.sum_range_succ _ _).symm
  rw [he]
  unfold weighted
  rw [Finset.mul_sum, Finset.mul_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  simp only [Finset.mem_range] at hi
  rw [← mul_assoc, ← pow_add, pow_eq_zero_of_le (show 2*k+1 ≤ k+i by omega) hk, zero_mul]

-- The step at k defeats the putative denominator p^k. The terms after
-- that step are invisible at precision 2k+1 after scaling by p^k.
theorem escape_infinite (h : Escape p C n) : ¬ FiniteAfterInverting p C (n+1) := by
  classical
  rintro ⟨r,b,_,hb⟩
  choose step hstep hT using fun (k : ℕ) (y : Cochain p C (n+1)) => h k r b y
  let y : ℕ → Cochain p C (n+1) := Nat.rec (motive := fun _ => Cochain p C (n+1))
    (fun _ _ => 0) (fun i s T v => s T v + (p : T.B)^i * step i s T v)
  let z : ℕ → Cochain p C (n+1) := fun i => step i (y i)
  have hy : ∀ i, weighted z i = y i := by
    intro i
    induction i with
    | zero => funext T v; simp [weighted, y]
    | succ i ih =>
      funext T v
      change (∑ j ∈ Finset.range (i+1), (p : T.B)^j * z j T v) =
        y i T v + (p : T.B)^i * z i T v
      rw [Finset.sum_range_succ]
      exact congrArg (· + (p : T.B)^i * z i T v) (congrFun (congrFun ih T) v)
  obtain ⟨k,a,ha⟩ := hb (series z) (series_cocycle _ (fun i => hstep i (y i)))
  rw [Boundary] at ha
  obtain ⟨c,hc,he⟩ := ha
  obtain ⟨T,hk,ht⟩ := hT k (y k)
  apply ht a c hc
  intro v
  change (p : T.B)^k * (y k T v + (p : T.B)^k * z k T v) = _
  rw [← hy k, ← series_prefix _ _ _ hk]
  exact (sub_eq_iff_eq_add'.mp (congrFun (congrFun he T) v))

structure Shift (T : Thickening p X) where
  g : T.B →+* T.B
  red : T.red.comp g = T.red
  base : g.comp T.baseMap = T.baseMap
  dp : T.divs.IsDPMorphism T.divs g

def Carries {T : Thickening p X} (s : Shift T) (v w : Vertex C T) : Prop :=
  w.val = (v.val.1, s.g ∘ v.val.2)

structure Square (C : Coordinates X) (T : Thickening p X) where
  o : Vertex C T
  x : Vertex C T
  y : Vertex C T
  t : Vertex C T
  f : Shift T
  g : Shift T
  fox : Carries f o x
  fyt : Carries f y t
  goy : Carries g o y
  gxt : Carries g x t

variable {T : Thickening p X}

theorem moves_edge (s : Shift T) {a b u v : Vertex C T} (hu : Carries s a u)
    (hv : Carries s b v) {c : Cochain p C 1} (hc : Compatible c) :
    s.g (c T ![a,b]) = c T ![u,v] := by
  apply hc T T (RingHom.id _) s.g _ _ s.base s.dp
  · intro i
    fin_cases i
    · exact hu
    · exact hv
  · change Spec.map (𝟙 T.A) ≫ T.inclusion = _
    simp
  · exact s.red

-- Orient the two triangles so that their common diagonal cancels.
def area (q : Square C T) (z : Cochain p C 2) : T.B :=
  z T ![q.o,q.x,q.t] - z T ![q.o,q.y,q.t]

theorem triangle (c : Cochain p C 1) (a b d : Vertex C T) :
    delta c T ![a,b,d] = c T ![b,d] - c T ![a,d] + c T ![a,b] := by
  have h0 : ![a,b,d] ∘ (0 : Fin 3).succAbove = ![b,d] := by funext i; fin_cases i <;> rfl
  have h1 : ![a,b,d] ∘ (1 : Fin 3).succAbove = ![a,d] := by funext i; fin_cases i <;> rfl
  have h2 : ![a,b,d] ∘ (2 : Fin 3).succAbove = ![a,b] := by funext i; fin_cases i <;> rfl
  unfold delta
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp [sub_eq_add_neg]

theorem area_boundary (q : Square C T) (c : Cochain p C 1) (hc : Compatible c) :
    area q (delta c) =
      (q.f.g (c T ![q.o,q.y]) - c T ![q.o,q.y]) -
      (q.g.g (c T ![q.o,q.x]) - c T ![q.o,q.x]) := by
  unfold area
  rw [triangle, triangle, moves_edge _ q.fox q.fyt hc, moves_edge _ q.goy q.gxt hc]
  abel

structure Test (q : Square C T) where
  pred : AddSubgroup T.B
  scalar : ∀ (a : ℤ_[p]) {x : T.B}, x ∈ pred → T.baseMap a * x ∈ pred
  fst : ∀ x, q.f.g x - x ∈ pred
  snd : ∀ x, q.g.g x - x ∈ pred

theorem Test.kill {q : Square C T} (d : Test q) (c : Cochain p C 1) (hc : Compatible c) :
    area q (delta c) ∈ d.pred := by
  rw [area_boundary q c hc]
  exact d.pred.sub_mem (d.fst _) (d.snd _)

theorem Test.mul_p {q : Square C T} (d : Test q) (k : ℕ) {x : T.B} (hx : x ∈ d.pred) :
    (p : T.B)^k * x ∈ d.pred := by
  simpa using d.scalar ((p : ℤ_[p])^k) hx

theorem escape_of_squares
    (squares : ∀ k : ℕ, ∃ (T : Thickening p X) (q : Square C T) (d : ℕ → Test q),
      (p : T.B)^(2*k+1) = 0 ∧
      (∀ x : T.B, ∀ᶠ m in Filter.atTop, x ∈ (d m).pred) ∧
      (∀ m, ∃ z : Cochain p C 2, Cocycle z ∧ (p : T.B)^(2*k) * area q z ∉ (d m).pred)) :
    Escape p C 1 := by
  intro k r b y
  obtain ⟨T,q,d,hp,hfin,hw⟩ := squares k
  have hall : ∀ᶠ m in Filter.atTop, ∀ j, area q (b j) ∈ (d m).pred :=
    Filter.eventually_all.mpr fun j => hfin _
  obtain ⟨m,hm,hy⟩ := (hall.and (hfin (area q y))).exists
  obtain ⟨z,hz,hn⟩ := hw m
  refine ⟨z,hz,T,hp,?_⟩
  intro a c hc he
  have hsum : (∑ j, T.baseMap (a j) * area q (b j)) ∈ (d m).pred :=
    (d m).pred.sum_mem fun j _ => (d m).scalar _ (hm j)
  have eq : (p : T.B)^(2*k) * area q z =
      (∑ j, T.baseMap (a j) * area q (b j)) + area q (delta c) -
        (p : T.B)^k * area q y := by
    unfold area
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [two_mul, pow_add]
    linear_combination he ![q.o,q.x,q.t] - he ![q.o,q.y,q.t]
  apply hn
  rw [eq]
  exact (d m).pred.sub_mem ((d m).pred.add_mem hsum ((d m).kill _ hc)) ((d m).mul_p _ hy)

end Node

namespace Node
namespace Rect

variable {R : Type} [CommRing R]

def Jets (x : R) (D : ℕ → R) : Prop := ∀ j, (j.factorial : R) * D j = x ^ j

theorem jets_dpow {I : Ideal R} (h : DividedPowers I) {x : R} (hx : x ∈ I) :
    Jets x (fun j => h.dpow j x) :=
  fun _ => h.factorial_mul_dpow_eq_pow hx

def plus (U V : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n+1), U i * V (n-i)

theorem jets_plus {x y : R} {U V : ℕ → R} (hu : Jets x U) (hv : Jets y V) :
    Jets (x+y) (plus U V) := by
  intro n
  rw [plus, Finset.mul_sum, add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [← h, Nat.cast_mul, Nat.cast_mul, ← hu i, ← hv (n-i)]
  ring

theorem jets_scale (a : R) {x : R} {U : ℕ → R} (hu : Jets x U) :
    Jets (a*x) (fun j => a^j * U j) := by
  intro j
  rw [mul_left_comm, hu, mul_pow]

theorem jets_map {S : Type} [CommRing S] (g : R →+* S) {x : R} {U : ℕ → R} (h : Jets x U) :
    Jets (g x) (g ∘ U) := by
  intro j
  simp only [Function.comp_apply, ← map_natCast g, ← map_mul, h j, map_pow]

-- These integral coefficients expand a product of two power differences
-- normalized by (m+1) times (m+1) factorial. The formula makes sense
-- even when this integer vanishes in the target ring.
def cell (m i j : ℕ) (u v : R) (F D E : ℕ → R) : R :=
  (m.descFactorial (min i j) : R) * u^(j-i) * v^(i-j) *
    F (m - max i j) * D (i+1) * E (j+1)

def box (m : ℕ) (u v : R) (F D E : ℕ → R) : R :=
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), cell m i j u v F D E

theorem multiplier (m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    ((m+1) * (m+1).factorial) * m.descFactorial (min i j) =
    (m+1).choose (i+1) * (m+1).choose (j+1) *
      ((m-max i j).factorial * (i+1).factorial * (j+1).factorial) := by
  apply Nat.mul_right_cancel (Nat.factorial_pos (m-min i j))
  have hi' := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hi)
  have hj' := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hj)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.succ_eq_add_one] at hi' hj'
  calc
    _ = (m+1).factorial * ((m+1) * ((m-min i j).factorial * m.descFactorial (min i j))) := by ac_rfl
    _ = (m+1).factorial * (m+1).factorial := by
      rw [Nat.factorial_mul_descFactorial ((min_le_left i j).trans hi), Nat.factorial_succ]
    _ = _ := by
      conv_lhs =>
        lhs; rw [← hi']
      conv_lhs =>
        rhs; rw [← hj']
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, max_eq_right hij]
        ac_rfl
      · rw [min_eq_right hji, max_eq_left hji]
        ac_rfl

def term (m i : ℕ) (u d : R) : R :=
  d^(i+1) * u^(m-i) * ((m+1).choose (i+1) : R)

theorem term_sum (m : ℕ) (u d : R) :
    ∑ i ∈ Finset.range (m+1), term m i u d = (u+d)^(m+1) - u^(m+1) := by
  rw [add_comm u d, add_pow]
  conv_rhs => lhs; rw [Finset.sum_range_succ']
  simp [term, Nat.add_sub_add_right]

theorem cell_clear {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    {u v d e : R} {F D E : ℕ → R} (hf : Jets (u*v) F) (hd : Jets d D) (he : Jets e E) :
    (↑((m+1) * (m+1).factorial) : R) * cell m i j u v F D E =
      term m i u d * term m j v e := by
  have hm := congrArg (Nat.cast : ℕ → R) (multiplier m i j hi hj)
  rw [Nat.cast_mul] at hm
  simp only [Nat.cast_mul] at hm
  have hu : u^(m-i) = u^(j-i) * u^(m-max i j) := by
    rw [← pow_add, show j-i+(m-max i j)=m-i by omega]
  have hv : v^(m-j) = v^(i-j) * v^(m-max i j) := by
    rw [← pow_add, show i-j+(m-max i j)=m-j by omega]
  unfold cell term
  rw [Nat.cast_mul, hu, hv, ← hd (i+1), ← he (j+1)]
  calc
    _ = (((↑(m+1) : R) * ↑((m+1).factorial)) * ↑(m.descFactorial (min i j))) *
        (u^(j-i) * v^(i-j) * F (m-max i j) * D (i+1) * E (j+1)) := by ring
    _ = _ := by
      rw [hm]
      have h := hf (m-max i j)
      rw [mul_pow] at h
      linear_combination ((↑((m+1).choose (i+1)) : R) * ↑((m+1).choose (j+1)) *
        ↑((i+1).factorial) * ↑((j+1).factorial) * u^(j-i) * v^(i-j) *
        D (i+1) * E (j+1)) * h

theorem box_clear (m : ℕ) {u v d e : R} {F D E : ℕ → R}
    (hf : Jets (u*v) F) (hd : Jets d D) (he : Jets e E) :
    (↑((m+1) * (m+1).factorial) : R) * box m u v F D E =
      ((u+d)^(m+1) - u^(m+1)) * ((v+e)^(m+1) - v^(m+1)) := by
  rw [← term_sum, ← term_sum, box, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj =>
    cell_clear (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hf hd he

theorem box_map {S : Type} [CommRing S] (g : R →+* S) (m : ℕ) (u v : R) (F D E : ℕ → R) :
    g (box m u v F D E) = box m (g u) (g v) (g ∘ F) (g ∘ D) (g ∘ E) := by
  simp [box, cell, map_sum]

theorem box_tangent (m : ℕ) (u v : R) (F D E : ℕ → R)
    (hd : ∀ i : ℕ, i ≥ 2 → D i = 0) (he : ∀ i : ℕ, i ≥ 2 → E i = 0) :
    box m u v F D E = F m * D 1 * E 1 := by
  unfold box
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp [cell]
    · intro j _ h
      simp [cell, he (j+1) (by omega)]
  · intro i _ h
    apply Finset.sum_eq_zero
    intro j _
    simp [cell, hd (i+1) (by omega)]

theorem clear_cancel [IsAddTorsionFree R] (m : ℕ) {a b : R}
    (h : (↑((m+1)*(m+1).factorial) : R) * a = ↑((m+1)*(m+1).factorial) * b) : a = b := by
  apply nsmul_right_injective (show (m+1)*(m+1).factorial ≠ 0 by positivity)
  simpa only [nsmul_eq_mul] using h

theorem rect_identity (a b c x y z : R) :
    (b-c)*(z-y) - (a-c)*(z-y) + (a-b)*(z-x) - (a-b)*(y-x) = 0 := by ring

end Rect
namespace Lift
open Polynomial

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B] {I : Ideal B}

-- Encode a divided power polynomial by its list of coefficients. The
-- ordinary polynomial multiplication on the encoding is never assumed
-- to be the multiplication on divided power polynomials.
def seriesMap (g : A →+* B) (h : DividedPowers I) (x : B) : A[X] →+ B where
  toFun P := P.sum (fun n a => g a * h.dpow n x)
  map_zero' := by simp
  map_add' P Q := by
    apply Polynomial.sum_add_index
    · intros; simp
    · intros; simp [add_mul]

theorem eval_mono (g : A →+* B) (h : DividedPowers I) (x : B) (n : ℕ) (a : A) :
    seriesMap g h x (monomial n a) = g a * h.dpow n x :=
  Polynomial.sum_monomial_index (n := n) a (fun k b => g b * h.dpow k x) (by simp)

theorem eval_C (g : A →+* B) (h : DividedPowers I) {x : B} (hx : x ∈ I) (a : A) :
    seriesMap g h x (Polynomial.C a) = g a := by
  rw [← monomial_zero_left, eval_mono, h.dpow_zero hx, mul_one]

theorem pair_mul (g : A →+* B) (h : DividedPowers I) {x : B} (hx : x ∈ I)
    {J : Ideal R} (f : A →+* R) (j : DividedPowers J) {y : R} (hy : y ∈ J)
    (P Q : A[X]) : ∃ U : A[X],
      seriesMap g h x U = seriesMap g h x P * seriesMap g h x Q ∧
      seriesMap f j y U = seriesMap f j y P * seriesMap f j y Q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨U,hu,hu'⟩ := h₁
    obtain ⟨V,hv,hv'⟩ := h₂
    exact ⟨U+V, by rw [map_add, map_add, hu, hv, add_mul],
      by rw [map_add, map_add, hu', hv', add_mul]⟩
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      obtain ⟨U,hu,hu'⟩ := h₁
      obtain ⟨V,hv,hv'⟩ := h₂
      exact ⟨U+V, by rw [map_add, map_add, hu, hv, mul_add],
        by rw [map_add, map_add, hu', hv', mul_add]⟩
    | monomial m b =>
      refine ⟨monomial (n+m) (a*b*((n+m).choose n : A)), ?_, ?_⟩
      · simp only [eval_mono, map_mul, map_natCast]
        rw [mul_mul_mul_comm (g a) _ (g b), h.mul_dpow hx]
        ring
      · simp only [eval_mono, map_mul, map_natCast]
        rw [mul_mul_mul_comm (f a) _ (f b), j.mul_dpow hy]
        ring

def genericDP (R : Type) [CommRing R] [Algebra ℚ R] : DividedPowers (⊤ : Ideal R[X]) :=
  by
    classical
    exact DividedPowers.RatAlgebra.dividedPowers _

variable [Algebra ℚ R]

theorem recover (i : A →+* R) (P : A[X]) (n : ℕ) :
    (n.factorial : R) * (seriesMap (Polynomial.C.comp i) (genericDP R) X P).coeff n =
      i (P.coeff n) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add, coeff_add, mul_add, hp, hq, coeff_add, map_add]
  | monomial m a =>
    rw [eval_mono, RingHom.comp_apply, coeff_C_mul, coeff_monomial]
    have he : (m.factorial : R) * ((genericDP R).dpow m X).coeff n =
        ((X : R[X])^m).coeff n := by
      rw [← coeff_C_mul, map_natCast, (genericDP R).factorial_mul_dpow_eq_pow
        (show (X : R[X]) ∈ (⊤ : Ideal R[X]) from Submodule.mem_top)]
    by_cases hm : m = n
    · subst m
      rw [if_pos rfl, mul_left_comm, he, coeff_X_pow]
      simp
    · have hh : ((genericDP R).dpow m X).coeff n = 0 := by
        apply (IsUnit.natCast_factorial_of_algebra ℚ m).mul_right_inj.mp
        rw [he, mul_zero, coeff_X_pow]
        simp [Ne.symm hm]
      simp [hh, hm]

structure Model (B : Type) [CommRing B] where
  A : Type
  S : Type
  [ca : CommRing A]
  [cs : CommRing S]
  [qs : Algebra ℚ S]
  i : A →+* S
  inj : Function.Injective i
  g : A →+* B

theorem extend (M : Model B) (h : DividedPowers I) {x : B} (hx : x ∈ I) :
    ∃ (N : Model B), letI := M.ca; letI := N.ca; ∃ j : M.A →+* N.A,
      (∀ a, N.g (j a) = M.g a) ∧
      ∃ (u : N.A) (U : ℕ → N.A), N.g u = x ∧
        (∀ n, N.g (U n) = h.dpow n x) ∧
        Rect.Jets u U := by
  let _ := M.ca
  let _ := M.cs
  let _ := M.qs
  let f := seriesMap (Polynomial.C.comp M.i) (genericDP M.S) X
  let g := seriesMap M.g h x
  have htop : (X : M.S[X]) ∈ (⊤ : Ideal M.S[X]) := Submodule.mem_top
  let L : Subring (M.S[X] × B) := {
    carrier := {w | ∃ P : M.A[X], f P = w.1 ∧ g P = w.2}
    zero_mem' := ⟨0, map_zero _, map_zero _⟩
    one_mem' := ⟨Polynomial.C 1, by
      change seriesMap _ _ _ _ = 1
      rw [eval_C _ _ htop, map_one], by
      change seriesMap _ _ _ _ = 1
      rw [eval_C _ _ hx, map_one]⟩
    add_mem' := by
      rintro a b ⟨P,hp,hp'⟩ ⟨Q,hq,hq'⟩
      exact ⟨P+Q, by rw [map_add, hp, hq]; rfl, by rw [map_add, hp', hq']; rfl⟩
    neg_mem' := by
      rintro a ⟨P,hp,hp'⟩
      exact ⟨-P, by rw [map_neg, hp]; rfl, by rw [map_neg, hp']; rfl⟩
    mul_mem' := by
      rintro a b ⟨P,hp,hp'⟩ ⟨Q,hq,hq'⟩
      obtain ⟨U,hu,hu'⟩ := pair_mul M.g h hx (Polynomial.C.comp M.i) (genericDP M.S) htop P Q
      exact ⟨U, by rw [← show f P * f Q = (a*b).1 by rw [hp,hq]; rfl]; exact hu',
        by rw [← show g P * g Q = (a*b).2 by rw [hp',hq']; rfl]; exact hu⟩ }
  let i : L →+* M.S[X] := (RingHom.fst _ _).comp L.subtype
  have hi : Function.Injective i := by
    intro a b he
    obtain ⟨P,hp,hp'⟩ := a.property
    obtain ⟨Q,hq,hq'⟩ := b.property
    have hh : f P = f Q := hp.trans (he.trans hq.symm)
    have heq : P = Q := by
      ext n
      apply M.inj
      rw [← recover M.i P n, ← recover M.i Q n]
      exact congrArg (fun t : M.S[X] => (n.factorial : M.S) * t.coeff n) hh
    exact Subtype.ext (Prod.ext he (hp'.symm.trans (heq ▸ hq')))
  let N : Model B := { A := L, S := M.S[X], i := i, inj := hi, g := (RingHom.snd _ _).comp L.subtype }
  let j : M.A →+* L := ((Polynomial.C.comp M.i).prod M.g).codRestrict L (by
    intro a
    exact ⟨Polynomial.C a, eval_C _ _ htop _, eval_C _ _ hx _⟩)
  let U : ℕ → L := fun n => ⟨(f (monomial n 1), g (monomial n 1)), monomial n 1, rfl, rfl⟩
  have hU (n : ℕ) : (U n).val.2 = h.dpow n x := by
    change seriesMap M.g h x (monomial n 1) = _
    rw [eval_mono, map_one, one_mul]
  have hiU (n : ℕ) : i (U n) = (genericDP M.S).dpow n X := by
    change seriesMap (Polynomial.C.comp M.i) (genericDP M.S) X (monomial n 1) = _
    rw [eval_mono, map_one, one_mul]
  refine ⟨N, j, fun _ => rfl, U 1, U, (hU 1).trans (h.dpow_one hx), hU, ?_⟩
  change Rect.Jets (U 1) U
  intro n
  apply hi
  rw [map_mul, map_natCast, map_pow, hiU, hiU, (genericDP M.S).dpow_one htop,
    (genericDP M.S).factorial_mul_dpow_eq_pow htop]

end Lift

namespace Lift

open Polynomial
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B] {I : Ideal B}

def Ready (g : A →+* B) (h : DividedPowers I) (u : A) : Prop :=
  g u ∈ I ∧ ∃ U : ℕ → A, Rect.Jets u U ∧ ∀ n, g (U n) = h.dpow n (g u)

variable {g : A →+* B} {h : DividedPowers I} {u v : A}

theorem Ready.add (hu : Ready g h u) (hv : Ready g h v) : Ready g h (u+v) := by
  obtain ⟨h₁,U,hU,hgU⟩ := hu
  obtain ⟨h₂,V,hV,hgV⟩ := hv
  refine ⟨by rw [map_add]; exact I.add_mem h₁ h₂, Rect.plus U V, Rect.jets_plus hU hV, ?_⟩
  intro n
  simp only [Rect.plus, map_sum, map_mul, hgU, hgV, map_add, h.dpow_add' h₁ h₂]

theorem Ready.mul (hu : Ready g h u) (a : A) : Ready g h (a*u) := by
  obtain ⟨h₁,U,hU,hgU⟩ := hu
  refine ⟨by rw [map_mul]; exact I.mul_mem_left _ h₁, _, Rect.jets_scale a hU, ?_⟩
  intro n
  rw [map_mul, map_pow, hgU, map_mul, h.dpow_mul h₁]

theorem Ready.sub (hu : Ready g h u) (hv : Ready g h v) : Ready g h (u-v) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hu.add (hv.mul (-1))

theorem Ready.map (hu : Ready g h u) {g' : R →+* B} (j : A →+* R)
    (hg : ∀ a, g' (j a) = g a) : Ready g' h (j u) := by
  obtain ⟨h₁,U,hU,hgU⟩ := hu
  refine ⟨by rw [hg]; exact h₁, j ∘ U, Rect.jets_map j hU, ?_⟩
  intro n
  rw [Function.comp_apply, hg, hg, hgU]

theorem model_many (M : Model B) (h : DividedPowers I) (s : Finset B)
    (hs : ∀ b ∈ s, b ∈ I) :
    ∃ N : Model B, letI := M.ca; letI := N.ca; ∃ j : M.A →+* N.A,
      (∀ a, N.g (j a) = M.g a) ∧ ∀ b ∈ s, ∃ u, N.g u = b ∧ Ready N.g h u := by
  classical
  let _ := M.ca
  induction s using Finset.induction_on with
  | empty => exact ⟨M, RingHom.id _, fun _ => rfl, by simp⟩
  | @insert b s hb ih =>
    have hbi := hs b (Finset.mem_insert_self b s)
    obtain ⟨N,j,hj,hh⟩ := ih (fun a ha => hs a (Finset.mem_insert_of_mem ha))
    let _ := N.ca
    obtain ⟨L,k,hk,u,U,hu,hU,hJ⟩ := extend N h hbi
    let _ := L.ca
    refine ⟨L,k.comp j,fun a => (hk _).trans (hj _),?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨u,hu,by rw [Ready, hu]; exact ⟨hbi,U,hJ,hU⟩⟩
    · obtain ⟨v,hv,hv'⟩ := hh a ha
      exact ⟨k v,(hk _).trans hv,hv'.map k hk⟩

theorem torsion (M : Model B) : letI := M.ca; IsAddTorsionFree M.A := by
  let _ := M.ca
  let _ := M.cs
  let _ := M.qs
  constructor
  intro n hn a b hab
  apply M.inj
  have hunit : IsUnit (n : M.S) := by
    simpa using (isUnit_iff_ne_zero.mpr (show (n : ℚ) ≠ 0 by exact_mod_cast hn)).map
      (algebraMap ℚ M.S)
  apply hunit.mul_right_inj.mp
  simpa only [nsmul_eq_mul, map_mul, map_natCast] using congrArg M.i hab

def base (x : B) : Model B where
  A := ℤ[X]
  S := ℚ[X]
  i := Polynomial.mapRingHom (Int.castRingHom ℚ)
  inj := Polynomial.map_injective _ (Int.cast_injective)
  g := Polynomial.eval₂RingHom (Int.castRingHom B) x

def quadMap (g : A →+* B) (a : A) (b : B) (h : b^2 = g a) :
    QuadraticAlgebra A a 0 →+* B where
  toFun z := g z.re + g z.im * b
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_zero]
    linear_combination -(g x.im * g y.im) * h

theorem quadMap_on (g : A →+* B) (a : A) (b : B) (h : b^2 = g a) (t : A) :
    quadMap g a b h (algebraMap A _ t) = g t := by simp [quadMap]

theorem quadMap_root (g : A →+* B) (a : A) (b : B) (h : b^2 = g a) :
    quadMap g a b h QuadraticAlgebra.omega = b := by simp [quadMap]

theorem quadratic_torsion (a b : A) [IsAddTorsionFree A] :
    IsAddTorsionFree (QuadraticAlgebra A a b) := by
  constructor
  intro n hn u v hu
  ext
  · apply nsmul_right_injective hn
    simpa only [QuadraticAlgebra.re_smul] using congrArg QuadraticAlgebra.re hu
  · apply nsmul_right_injective hn
    simpa only [QuadraticAlgebra.im_smul] using congrArg QuadraticAlgebra.im hu

-- Lift the equation value and coordinate differences independently.
-- The remaining coordinate satisfies a monic quadratic, so adjoining
-- it keeps the lifting ring torsion-free.
theorem lift_points {ι : Type} [Fintype ι] (s : ι) (h : DividedPowers I)
    (x y : ι → B) (hf : x s ^ 2 + y s ^ 2 ∈ I)
    (hx : ∀ i, x i - x s ∈ I) (hy : ∀ i, y i - y s ∈ I) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsAddTorsionFree A) (g : A →+* B) (a b : ι → A),
      (∀ i, g (a i) = x i) ∧ (∀ i, g (b i) = y i) ∧
      (∀ i j, Ready g h (a i - a j)) ∧ (∀ i j, Ready g h (b i - b j)) ∧
      ∀ i, Ready g h (a i ^ 2 + b i ^ 2) := by
  classical
  let F := x s ^ 2 + y s ^ 2
  let U := Finset.univ.image (fun i => x i - x s)
  let V := Finset.univ.image (fun i => y i - y s)
  let S := insert F (U ∪ V)
  have hs : ∀ t ∈ S, t ∈ I := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hf
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact hx i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact hy i
  obtain ⟨M,j,hj,hs'⟩ := model_many (base (x s)) h S hs
  let _ := M.ca
  let _ := torsion M
  obtain ⟨f,hf',hfr⟩ := hs' _ (Finset.mem_insert_self _ _)
  choose dx hdx rdx using fun i => hs' (x i - x s) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  choose dy hdy rdy using fun i => hs' (y i - y s) (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let r : M.A := j (X : ℤ[X])
  have hr : M.g r = x s := by
    exact (hj _).trans (Polynomial.eval₂_X _ _)
  let t := f - r ^ 2
  have ht : y s ^ 2 = M.g t := by
    dsimp [t]
    rw [map_sub, map_pow, hr, hf']
    unfold F
    ring
  let Q := QuadraticAlgebra M.A t 0
  let q : M.A →+* Q := algebraMap M.A Q
  let g : Q →+* B := quadMap M.g t (y s) ht
  let w : Q := QuadraticAlgebra.omega
  have hq : ∀ z, g (q z) = M.g z := quadMap_on _ _ _ _
  have hw : g w = y s := quadMap_root _ _ _ _
  have hw2 : w^2 = q t := by
    change (QuadraticAlgebra.omega : QuadraticAlgebra M.A t 0)^2 = algebraMap M.A _ t
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  refine ⟨Q, inferInstance, quadratic_torsion _ _, g, fun i => q r + q (dx i),
    fun i => w + q (dy i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [map_add, hq, hq, hr, hdx, add_sub_cancel]
  · intro i
    rw [map_add, hw, hq, hdy, add_sub_cancel]
  · intro i j
    rw [add_sub_add_left_eq_sub]
    exact ((rdx i).map q hq).sub ((rdx j).map q hq)
  · intro i j
    rw [add_sub_add_left_eq_sub]
    exact ((rdy i).map q hq).sub ((rdy j).map q hq)
  · intro i
    have hh : (q r + q (dx i))^2 + (w + q (dy i))^2 =
        q f + (2*q r + q (dx i))*q (dx i) + (2*w + q (dy i))*q (dy i) := by
      have hw' : w^2 = q f - (q r)^2 := hw2.trans (by change q (f-r^2) = _; rw [map_sub, map_pow])
      linear_combination hw'
    rw [hh]
    exact ((hfr.map q hq).add (((rdx i).map q hq).mul _)).add (((rdy i).map q hq).mul _)

end Lift

namespace RealBox
open Rect Lift

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {I : Ideal B}

abbrev G (R : Type) [CommRing R] := QuadraticAlgebra R (-1) 0
abbrev emb (R : Type) [CommRing R] : R →+* G R := algebraMap R (G R)
abbrev ii (R : Type) [CommRing R] : G R := QuadraticAlgebra.omega

def liftG (g : A →+* B) : G A →+* G B where
  toFun z := ⟨g z.re,g z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

theorem map_emb (g : A →+* B) (a : A) : liftG g (emb A a) = emb B (g a) := by
  ext <;> simp [liftG,emb]

theorem map_i (g : A →+* B) : liftG g (ii A) = ii B := by
  ext <;> simp [liftG,ii]

def P (x y : R) : G R := emb R x + ii R * emb R y

theorem P_map (g : A →+* B) (x y : A) : liftG g (P x y) = P (g x) (g y) := by
  simp only [P, map_add, map_mul, map_i, map_emb]

theorem P_sub (x y a b : R) : P (x-a) (y-b) = P x y - P a b := by
  simp only [P, map_sub]
  ring

theorem P_norm (x y : R) : P x y * P x (-y) = emb R (x^2 + y^2) := by
  ext <;> simp [P, emb, ii, pow_two]
  ring

def direct (h : DividedPowers I) (x : B) (n : ℕ) : G B := emb B (h.dpow n x)

def complexD (h : DividedPowers I) (x y : B) : ℕ → G B :=
  plus (direct h x) (fun n => (ii B)^n * direct h y n)

-- Use the conjugate functions x+iy and x-iy on opposite edges. Taking
-- the imaginary component returns an element of the given ring.
def rot (m : ℕ) (h : DividedPowers I) (a b c : B × B) : G B :=
  box m (P b.1 b.2) (P b.1 (-b.2)) (direct h (b.1^2+b.2^2))
    (complexD h (a.1-b.1) (a.2-b.2)) (complexD h (c.1-b.1) (b.2-c.2))

theorem map_complexD {J : Ideal R} {h : DividedPowers I} {h' : DividedPowers J}
    {g : B →+* R} (hg : h.IsDPMorphism h' g) {x y : B} (hx : x ∈ I) (hy : y ∈ I) :
    liftG g ∘ complexD h x y = complexD h' (g x) (g y) := by
  funext n
  simp only [Function.comp_apply, complexD, plus, direct, map_sum, map_mul, map_pow,
    map_i, map_emb, hg.map_dpow hx, hg.map_dpow hy]

theorem rot_map (m : ℕ) {J : Ideal R} {h : DividedPowers I} {h' : DividedPowers J}
    {g : B →+* R} (hg : h.IsDPMorphism h' g) (a b c : B × B)
    (hf : b.1^2+b.2^2 ∈ I)
    (ha : a.1-b.1 ∈ I) (ha' : a.2-b.2 ∈ I) (hc : c.1-b.1 ∈ I) (hc' : b.2-c.2 ∈ I) :
    liftG g (rot m h a b c) =
      rot m h' (g a.1, g a.2) (g b.1, g b.2) (g c.1, g c.2) := by
  have hd : liftG g ∘ direct h (b.1^2+b.2^2) = direct h' (g (b.1^2+b.2^2)) := by
    funext n
    simp only [Function.comp_apply, direct, map_emb, hg.map_dpow hf]
  unfold rot
  rw [box_map, hd, map_complexD hg ha ha', map_complexD hg hc hc']
  simp only [P_map, map_neg, map_add, map_pow, map_sub]

theorem lift_complex {g : A →+* B} {h : DividedPowers I} {x y : A}
    (hx : Ready g h x) (hy : Ready g h y) :
    ∃ D, Jets (P x y) D ∧ liftG g ∘ D = complexD h (g x) (g y) := by
  obtain ⟨_,U,hU,eU⟩ := hx
  obtain ⟨_,V,hV,eV⟩ := hy
  refine ⟨_, jets_plus (jets_map (emb A) hU) (jets_scale (ii A) (jets_map (emb A) hV)), ?_⟩
  funext n
  simp only [complexD, plus, direct, Function.comp_apply, map_sum, map_mul, map_pow,
    map_emb, map_i, eU, eV]

theorem lift_rot (m : ℕ) {g : A →+* B} {h : DividedPowers I}
    (a b c d e f : A) (hb : Ready g h (c^2+d^2))
    (ha : Ready g h (a-c)) (ha' : Ready g h (b-d))
    (he : Ready g h (e-c)) (hf : Ready g h (d-f)) :
    ∃ z : G A, liftG g z = rot m h (g a, g b) (g c, g d) (g e, g f) ∧
      (↑((m+1)*(m+1).factorial) : G A) * z =
        ((P a b)^(m+1) - (P c d)^(m+1)) * ((P e (-f))^(m+1) - (P c (-d))^(m+1)) := by
  obtain ⟨_,F,hF,eF⟩ := hb
  obtain ⟨D,hD,eD⟩ := lift_complex ha ha'
  obtain ⟨E,hE,eE⟩ := lift_complex he hf
  refine ⟨box m (P c d) (P c (-d)) (emb A ∘ F) D E, ?_, ?_⟩
  · have hm : liftG g ∘ (emb A ∘ F) = direct h (g (c^2+d^2)) := by
      funext n
      simp only [Function.comp_apply, map_emb, direct, eF]
    rw [box_map, hm, eD, eE]
    simp only [rot, P_map, map_neg, map_add, map_pow, map_sub]
  · have h₁ := jets_map (emb A) hF
    rw [← P_norm] at h₁
    rw [box_clear m h₁ hD hE, P_sub, add_sub_cancel, show d-f = -f- -d by ring,
      P_sub, add_sub_cancel]

set_option maxHeartbeats 1600000 in
theorem rot_cycle (m : ℕ) (h : DividedPowers I) (r : Fin 4 → B × B)
    (hf : (r 0).1^2 + (r 0).2^2 ∈ I)
    (hx : ∀ i, (r i).1 - (r 0).1 ∈ I) (hy : ∀ i, (r i).2 - (r 0).2 ∈ I) :
    rot m h (r 1) (r 2) (r 3) - rot m h (r 0) (r 2) (r 3) +
    rot m h (r 0) (r 1) (r 3) - rot m h (r 0) (r 1) (r 2) = 0 := by
  obtain ⟨A,hA,ht,g,a,b,ea,eb,ha,hb,hf'⟩ := lift_points 0 h
    (fun i => (r i).1) (fun i => (r i).2) hf hx hy
  let _ := hA
  let _ := ht
  let _ : IsAddTorsionFree (G A) := quadratic_torsion _ _
  have L (i j k : Fin 4) := lift_rot m (a i) (b i) (a j) (b j) (a k) (b k)
    (hf' j) (ha i j) (hb i j) (ha k j) (hb j k)
  simp only [ea,eb,Prod.mk.eta] at L
  obtain ⟨z₁,e₁,h₁⟩ := L 1 2 3
  obtain ⟨z₂,e₂,h₂⟩ := L 0 2 3
  obtain ⟨z₃,e₃,h₃⟩ := L 0 1 3
  obtain ⟨z₄,e₄,h₄⟩ := L 0 1 2
  have hz : z₁-z₂+z₃-z₄ = 0 := by
    apply clear_cancel m
    rw [mul_sub, mul_add, mul_sub, h₁, h₂, h₃, h₄, mul_zero]
    exact rect_identity _ _ _ _ _ _
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← map_sub, ← map_add, ← map_sub, hz, map_zero]

end RealBox

namespace RealBox

open Rect
variable {B : Type} [CommRing B] {I : Ideal B}

theorem complexD_mul (h : DividedPowers I) {x : B} (hx : x ∈ I) (a : B) (n : ℕ) :
    complexD h x (a*x) n = (P 1 a)^n * direct h x n := by
  unfold complexD plus P
  rw [add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hmul : direct h x k * direct h x (n-k) = (n.choose k : G B) * direct h x n := by
    unfold direct
    rw [← map_mul, h.mul_dpow hx, Nat.add_sub_of_le hk', map_mul, map_natCast]
  have hdx : direct h (a*x) (n-k) = emb B a ^ (n-k) * direct h x (n-k) := by
    unfold direct
    rw [h.dpow_mul hx, map_mul, map_pow]
  dsimp only
  rw [hdx, map_one, one_pow, one_mul, mul_pow, mul_assoc _ _ (direct h x n), ← hmul]
  ring

theorem rot_line (m : ℕ) (h : DividedPowers I) (a b c : B × B)
    (ha : a.1-b.1 ∈ I) (hc : c.1-b.1 ∈ I) {t : B} (ht : t^2 = -1)
    (ea : a.2 = t*a.1) (eb : b.2 = t*b.1) (ec : c.2 = t*c.1) :
    rot m h a b c = 0 := by
  have hn : P 1 t * P 1 (-t) = 0 := by rw [P_norm, ht, one_pow, add_neg_cancel, map_zero]
  unfold rot box
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  unfold cell
  rw [show a.2-b.2 = t*(a.1-b.1) by rw [ea, eb, mul_sub],
    show b.2-c.2 = -t*(c.1-b.1) by rw [eb, ec]; ring,
    complexD_mul _ ha, complexD_mul _ hc, pow_succ (P 1 t), pow_succ (P 1 (-t))]
  have hz (r u v : G B) : r * (P 1 t ^ i * P 1 t * u) *
      (P 1 (-t)^j * P 1 (-t) * v) = 0 := by
    linear_combination (r * P 1 t^i * P 1 (-t)^j * u * v) * hn
  exact hz _ _ _

theorem complexD_zero (h : DividedPowers I) {x : B} (hx : x ∈ I) (n : ℕ) :
    complexD h x 0 n = direct h x n := by
  simpa [P] using complexD_mul h hx 0 n

theorem complexD_pure (h : DividedPowers I) (y : B) (n : ℕ) :
    complexD h 0 y n = ii B ^ n * direct h y n := by
  unfold complexD plus
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [direct, h.dpow_zero I.zero_mem]
  · intro i _ hi
    simp [direct, h.dpow_eval_zero hi]

theorem direct_small (h : DividedPowers I) {x : B} (hx : x ∈ I)
    (hd : ∀ n : ℕ, 2 ≤ n → h.dpow n x = 0) (s : B) (n : ℕ) (hn : 2 ≤ n) :
    direct h (s*x) n = 0 := by
  rw [direct, h.dpow_mul hx, hd _ hn, mul_zero, map_zero]

theorem tangent (m : ℕ) (h : DividedPowers I) (x y d e : B)
    (hd : d ∈ I) (he : e ∈ I)
    (hdd : ∀ n : ℕ, 2 ≤ n → h.dpow n d = 0)
    (hee : ∀ n : ℕ, 2 ≤ n → h.dpow n e = 0)
    (hfix : h.dpow m ((x+d)^2 + y^2) * d * e = h.dpow m (x^2+y^2) * d * e)
    (hfix' : h.dpow m (x^2 + (y+e)^2) * d * e = h.dpow m (x^2+y^2) * d * e) :
    (rot m h (x,y) (x+d,y) (x+d,y+e)).im -
    (rot m h (x,y) (x,y+e) (x+d,y+e)).im =
      2 * h.dpow m (x^2+y^2) * d * e := by
  have nd : -d ∈ I := I.neg_mem hd
  have ne : -e ∈ I := I.neg_mem he
  have dne : ∀ n, 2 ≤ n → direct h (-e) n = 0 := by
    simpa using direct_small h he hee (-1)
  have dnd : ∀ n, 2 ≤ n → direct h (-d) n = 0 := by
    simpa using direct_small h hd hdd (-1)
  simp only [rot, sub_self, add_sub_cancel_left, show x - (x+d) = -d by ring,
    show y - (y+e) = -e by ring]
  rw [show complexD h (-d) 0 = direct h (-d) from funext (complexD_zero h nd),
      show complexD h d 0 = direct h d from funext (complexD_zero h hd)]
  rw [box_tangent _ _ _ _ _ _ dnd (by intro i hi; rw [complexD_pure, dne _ hi, mul_zero]),
    box_tangent _ _ _ _ _ _ (by intro i hi; rw [complexD_pure, dne _ hi, mul_zero])
      (by intro i hi; rw [direct, hdd _ hi, map_zero])]
  simp only [complexD_pure, pow_one, direct, h.dpow_one nd, h.dpow_one ne, h.dpow_one hd]
  simp [emb,ii]
  linear_combination hfix + hfix'

end RealBox

open RealBox
variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {C : Coordinates X} {n : ℕ}

structure Frame (p : ℕ) [Fact p.Prime] (C : Coordinates X) where
  home : Fin C.size
  pos : ∀ T : Thickening p X, Vertex C T → T.B × T.B
  curve : ∀ (T : Thickening p X) (w : Vertex C T), w.val.1 = home →
    ∀ v, T.red ((pos T v).1 ^ 2 + (pos T v).2 ^ 2) = 0
  same : ∀ (T : Thickening p X) (w : Vertex C T), w.val.1 = home →
    ∀ v v', T.red (pos T v).1 = T.red (pos T v').1 ∧ T.red (pos T v).2 = T.red (pos T v').2
  line : ∀ (T : Thickening p X) (w : Vertex C T), w.val.1 = home →
    ∀ a : Vertex C T, a.val.1 ≠ home → ∃ t : T.B, t^2 = -1 ∧ ∀ v : Vertex C T, v.val.1 ≠ home → (pos T v).2 = t*(pos T v).1
  natural : ∀ (T S : Thickening p X) (f : T.A →+* S.A) (g : T.B →+* S.B),
    S.red.comp g = f.comp T.red → ∀ (w : Vertex C T), w.val.1 = home →
    ∀ (u : Vertex C T) (v : Vertex C S), v.val = (u.val.1, g ∘ u.val.2) →
      pos S v = (g (pos T u).1, g (pos T u).2)

namespace Frame
variable (F : Frame p C) (m : ℕ)

-- The rectangle vanishes on triples on the constant-slope line at
-- infinity. This is the compatibility needed for extension by zero.
def form : Cochain p C 2 :=
  fun T v => if ∃ i, (v i).val.1 = F.home then
    (rot m T.divs (F.pos T (v 0)) (F.pos T (v 1)) (F.pos T (v 2))).im else 0

theorem dx (T : Thickening p X) (w : Vertex C T) (hw : w.val.1 = F.home)
    (a b : Vertex C T) : (F.pos T a).1 - (F.pos T b).1 ∈ RingHom.ker T.red := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (F.same T w hw a b).1

theorem dy (T : Thickening p X) (w : Vertex C T) (hw : w.val.1 = F.home)
    (a b : Vertex C T) : (F.pos T a).2 - (F.pos T b).2 ∈ RingHom.ker T.red := by
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (F.same T w hw a b).2

theorem form_eq (T : Thickening p X) (w : Vertex C T) (hw : w.val.1 = F.home)
    (v : Fin 3 → Vertex C T) :
    F.form m T v = (rot m T.divs (F.pos T (v 0)) (F.pos T (v 1)) (F.pos T (v 2))).im := by
  unfold form
  split
  · rfl
  · next hn =>
    push Not at hn
    obtain ⟨t,ht,h⟩ := F.line T w hw (v 0) (hn 0)
    rw [rot_line _ _ _ _ _ (F.dx T w hw _ _) (F.dx T w hw _ _) ht (h _ (hn 0))
      (h _ (hn 1)) (h _ (hn 2)), QuadraticAlgebra.im_zero]

theorem compatible : Compatible (F.form m) := by
  intro T S f g hf hr hb hd v u hu
  have hg : ∀ j, (u j).val.1 = (v j).val.1 := fun j => congrArg Prod.fst (hu j)
  by_cases hw : ∃ i, (v i).val.1 = F.home
  · obtain ⟨i,hi⟩ := hw
    rw [F.form_eq m T (v i) hi, F.form_eq m S (u i) ((hg i).trans hi)]
    have hp := F.natural T S f g hr (v i) hi
    rw [hp _ _ (hu 0), hp _ _ (hu 1), hp _ _ (hu 2)]
    exact congrArg QuadraticAlgebra.im (rot_map m hd (F.pos T (v 0)) (F.pos T (v 1))
      (F.pos T (v 2)) (F.curve T _ hi _) (F.dx T _ hi _ _) (F.dy T _ hi _ _)
      (F.dx T _ hi _ _) (F.dy T _ hi _ _))
  · have hw' : ¬ ∃ i, (u i).val.1 = F.home := by simpa only [hg] using hw
    simp only [form, if_neg hw, if_neg hw', map_zero]

theorem closed : Cocycle (F.form m) := by
  refine ⟨F.compatible m,?_⟩
  intro T v
  by_cases hw : ∃ i, (v i).val.1 = F.home
  · obtain ⟨i,hi⟩ := hw
    let r : Fin 4 → T.B × T.B := fun k => F.pos T (v k)
    have H := rot_cycle m T.divs r (F.curve T _ hi (v 0)) (fun k => F.dx T _ hi (v k) (v 0))
      (fun k => F.dy T _ hi (v k) (v 0))
    have H' := congrArg QuadraticAlgebra.im H
    simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_zero] at H'
    unfold delta
    rw [Fin.sum_univ_four]
    simp only [F.form_eq m T (v i) hi]
    change (-1 : T.B)^0 * (rot m T.divs (r 1) (r 2) (r 3)).im +
        (-1)^1 * (rot m T.divs (r 0) (r 2) (r 3)).im +
        (-1)^2 * (rot m T.divs (r 0) (r 1) (r 3)).im +
        (-1)^3 * (rot m T.divs (r 0) (r 1) (r 2)).im = 0
    linear_combination H'
  · apply Finset.sum_eq_zero
    intro j _
    have h : ¬ ∃ k, ((v ∘ j.succAbove) k).val.1 = F.home := by
      rintro ⟨k,hk⟩
      exact hw ⟨j.succAbove k,hk⟩
    simp only [form, if_neg h, mul_zero]

end Frame

namespace Frame

theorem dp_shift {B : Type} [CommRing B] {I : Ideal B} (h : DividedPowers I)
    {x d : B} (hx : x ∈ I) (hd : d ∈ I)
    (hdd : ∀ n : ℕ, 2 ≤ n → h.dpow n d = 0) (a : B) (m : ℕ) :
    h.dpow m (a*d + x) * d = h.dpow m x * d := by
  rw [h.dpow_add' (I.mul_mem_left a hd) hx, Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [h.dpow_zero (I.mul_mem_left a hd), one_mul, Nat.sub_zero]
  · intro i _ hi
    rw [h.dpow_mul hd]
    have hh : h.dpow i d * d = 0 := by
      calc
        _ = h.dpow i d * h.dpow 1 d := by rw [h.dpow_one hd]
        _ = 0 := by rw [h.mul_dpow hd, hdd _ (by omega), mul_zero]
    rw [mul_right_comm _ _ d, mul_assoc _ (h.dpow i d) d, hh, mul_zero, zero_mul]

structure Probe (F : Frame p C) (k : ℕ) where
  T : Thickening p X
  hp : (p : T.B)^(2*k+1) = 0
  q : Square C T
  inside : q.o.val.1 = F.home
  d : T.B
  e : T.B
  hd : d ∈ RingHom.ker T.red
  he : e ∈ RingHom.ker T.red
  hdd : ∀ n : ℕ, 2 ≤ n → T.divs.dpow n d = 0
  hee : ∀ n : ℕ, 2 ≤ n → T.divs.dpow n e = 0
  posx : F.pos T q.x = ((F.pos T q.o).1 + d, (F.pos T q.o).2)
  posy : F.pos T q.y = ((F.pos T q.o).1, (F.pos T q.o).2 + e)
  post : F.pos T q.t = ((F.pos T q.o).1 + d, (F.pos T q.o).2 + e)
  test : ℕ → Test q
  index : ℕ → ℕ
  finite : ∀ x, ∀ᶠ m in Filter.atTop, x ∈ (test m).pred
  detects : ∀ m, (p : T.B)^(2*k) *
    (2 * T.divs.dpow (index m) ((F.pos T q.o).1 ^ 2 + (F.pos T q.o).2 ^ 2) * d * e)
    ∉ (test m).pred

variable {F : Frame p C} {k : ℕ}

theorem Probe.area_eq (D : Probe F k) (m : ℕ) :
    area D.q (F.form m) =
      2 * D.T.divs.dpow m ((F.pos D.T D.q.o).1 ^ 2 + (F.pos D.T D.q.o).2 ^ 2) * D.d * D.e := by
  unfold area
  rw [F.form_eq m D.T D.q.o D.inside, F.form_eq m D.T D.q.o D.inside]
  change (rot m D.T.divs (F.pos D.T D.q.o) (F.pos D.T D.q.x) (F.pos D.T D.q.t)).im -
    (rot m D.T.divs (F.pos D.T D.q.o) (F.pos D.T D.q.y) (F.pos D.T D.q.t)).im = _
  rw [D.posx, D.posy, D.post]
  let x := (F.pos D.T D.q.o).1
  let y := (F.pos D.T D.q.o).2
  have hf : x^2+y^2 ∈ RingHom.ker D.T.red := F.curve D.T D.q.o D.inside D.q.o
  apply tangent m D.T.divs x y D.d D.e D.hd D.he D.hdd D.hee
  · rw [show (x+D.d)^2+y^2 = (2*x+D.d)*D.d+(x^2+y^2) by ring, dp_shift _ hf D.hd D.hdd]
  · rw [show x^2+(y+D.e)^2 = (2*y+D.e)*D.e+(x^2+y^2) by ring,
      mul_right_comm _ D.d D.e, dp_shift _ hf D.he D.hee, mul_right_comm]

theorem infinite (F : Frame p C) (H : ∀ k : ℕ, Nonempty (Probe F k)) :
    ¬ FiniteAfterInverting p C 2 := by
  apply escape_infinite (n := 1)
  apply escape_of_squares
  intro k
  obtain ⟨D⟩ := H k
  refine ⟨D.T,D.q,D.test,D.hp,D.finite,fun m => ⟨F.form (D.index m),F.closed _,?_⟩⟩
  rw [D.area_eq]
  exact D.detects m

end Frame

theorem refute (s : X ⟶ Spec (CommRingCat.of (ZMod p))) (hi : IsIntegral X)
    (hj : ProjectiveOver (ZMod p) s) (hs : ¬ Smooth s) (F : Frame p C)
    (H : ∀ k : ℕ, Nonempty (Frame.Probe F k)) :
    ¬ (type_of% @OMA.S_mo_496035.main) :=
  fun h => F.infinite H (h p X s hi hj hs C 2)

namespace Slope

variable {R S : Type} [CommRing R] [CommRing S]

theorem nil {X : Scheme.{0}} (T : Thickening 3 X) (x : T.B) (hx : T.red x = 0) :
    IsNilpotent x := by
  obtain ⟨n,hn⟩ := T.nil
  refine ⟨3^n,T.divs.nilpotent_of_mem_dpIdeal (by positivity) ?_ hx⟩
  intro y _
  rw [nsmul_eq_mul, Nat.cast_pow, hn, zero_mul]

theorem two {X : Scheme.{0}} (T : Thickening 3 X) : IsUnit (2 : T.B) := by
  have hn : IsNilpotent (3 : T.B) := by simpa using T.nil
  convert hn.isUnit_sub_one using 1
  ring

theorem root_exists {x : R} (h2 : IsUnit (2 : R)) (n : ℕ) (hn : (x^2+1)^n = 0) :
    ∃ y : R, y^2 = -1 ∧ ∃ a, y-x = a*(x^2+1) := by
  induction n generalizing x with
  | zero =>
    have h : (1 : R) = 0 := by simpa using hn
    have _ : Subsingleton R := subsingleton_of_zero_eq_one h.symm
    exact ⟨0,Subsingleton.elim _ _,0,Subsingleton.elim _ _⟩
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rw [pow_one] at hn
      exact ⟨x,eq_neg_of_add_eq_zero_left hn,0,by ring⟩
    let r := Ring.inverse (2 : R)
    have hr : 2 * r = 1 := Ring.mul_inverse_cancel _ h2
    let u := x + r*x*(x^2+1)
    have hu : u^2 + 1 = (1+r^2*x^2)*(x^2+1)^2 := by
      unfold u
      linear_combination (x^2*(x^2+1)) * hr
    have hn' : (u^2 + 1)^n = 0 := by
      rw [hu, mul_pow, ← pow_mul, pow_eq_zero_of_le (show n+1 ≤ 2*n by omega) hn, mul_zero]
    obtain ⟨y,hy,a,ha⟩ := ih hn'
    refine ⟨y,hy,a*(1+r^2*x^2)*(x^2+1) + r*x,?_⟩
    rw [hu] at ha
    unfold u at ha
    linear_combination ha

variable {X : Scheme.{0}}

def root (T : Thickening 3 X) (x : T.B) : T.B := by
  classical
  exact if h : T.red x ^ 2 = -1 then
    Classical.choose (root_exists (x := x) (two T) _ (nil T (x^2+1)
      (by rw [map_add,map_pow,map_one,h,neg_add_cancel])).choose_spec) else 0

theorem root_spec (T : Thickening 3 X) (x : T.B) (hx : T.red x ^ 2 = -1) :
    (root T x)^2 = -1 ∧ T.red (root T x) = T.red x := by
  unfold root
  rw [dif_pos hx]
  obtain ⟨h₁,a,h₂⟩ := Classical.choose_spec (root_exists (x := x) (two T) _ (nil T (x^2+1)
    (by rw [map_add,map_pow,map_one,hx,neg_add_cancel])).choose_spec)
  refine ⟨h₁,?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub, h₂, map_mul, map_add, map_pow, hx, map_one, neg_add_cancel, mul_zero]

theorem root_unique (T : Thickening 3 X) {x y : T.B} (hx : x^2 = -1) (hy : y^2 = -1)
    (he : T.red x = T.red y) : x = y := by
  have hu : IsUnit x := isUnit_of_mul_isUnit_left (y := -x) (by
    rw [mul_neg, ← pow_two, hx, neg_neg]
    exact isUnit_one)
  have hxy := nil T (y-x) (by rw [map_sub, he, sub_self])
  have hs : IsUnit (x+y) := by
    rw [show x+y = 2*x + (y-x) by ring]
    exact hxy.isUnit_add_left_of_commute ((two T).mul hu) (Commute.all _ _)
  apply sub_eq_zero.mp
  apply hs.mul_right_inj.mp
  rw [mul_zero, ← sq_sub_sq, hx, hy, sub_self]

theorem root_map (T U : Thickening 3 X) (f : T.A →+* U.A) (g : T.B →+* U.B)
    (hr : U.red.comp g = f.comp T.red) (x : T.B) (hx : T.red x ^ 2 = -1) :
    root U (g x) = g (root T x) := by
  have he (u : T.B) : U.red (g u) = f (T.red u) := DFunLike.congr_fun hr u
  have h := root_spec U (g x) (by rw [he, ← map_pow, hx, map_neg, map_one])
  have h' := root_spec T x hx
  apply root_unique U h.1
  · rw [← map_pow, h'.1, map_neg, map_one]
  · rw [h.2, he, he, h'.2]

theorem unit (T : Thickening 3 X) (x : T.B) (hx : IsUnit (T.red x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := T.onto (Ring.inverse (T.red x))
  have hh := nil T (x*y-1) (by rw [map_sub,map_mul,hy,Ring.mul_inverse_cancel _ hx,map_one,sub_self])
  have hu := hh.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem inverse_map (g : R →+* S) (x : R) (h : IsUnit x) :
    Ring.inverse (g x) = g (Ring.inverse x) := by
  apply (h.map g).mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ (h.map g), ← map_mul, Ring.mul_inverse_cancel _ h, map_one]

end Slope

namespace Conic

variable {X : Scheme.{0}} {C : Coordinates X}

structure Charts (C : Coordinates X) where
  home : Fin C.size
  a : Fin C.dim
  b : Fin C.dim
  eqn : (C.coord home a)^2 + (C.coord home b)^2 = 0
  overlap : ∀ (i : Fin C.size), i ≠ home → ∀ (R : CommRingCat.{0})
    (f : C.R home →+* R) (g : C.R i →+* R),
    Spec.map (CommRingCat.ofHom f) ≫ C.chart home =
    Spec.map (CommRingCat.ofHom g) ≫ C.chart i →
    f (C.coord home a) * g (C.coord i a) = 1 ∧
      g (C.coord i b) * f (C.coord home a) = f (C.coord home b)

namespace Charts

variable (J : Charts C) {T : Thickening 3 X}

theorem home_lift (w : Vertex C T) (hw : w.val.1 = J.home) :
    ∃ f : C.R J.home →+* T.A,
      Spec.map (CommRingCat.ofHom f) ≫ C.chart J.home = T.inclusion ∧
      ∀ j, T.red (w.val.2 j) = f (C.coord J.home j) := by
  rcases w with ⟨⟨i,u⟩,h⟩
  change i = J.home at hw
  subst i
  exact h

theorem outside (w : Vertex C T) (hw : w.val.1 = J.home)
    (v : Vertex C T) (hv : v.val.1 ≠ J.home) :
    T.red (w.val.2 J.a) * T.red (v.val.2 J.a) = 1 ∧
      T.red (v.val.2 J.b) * T.red (w.val.2 J.a) = T.red (w.val.2 J.b) := by
  obtain ⟨f,hf,ef⟩ := J.home_lift w hw
  obtain ⟨g,hg,eg⟩ := v.property
  rw [ef, ef, eg, eg]
  exact J.overlap _ hv T.A f g (hf.trans hg.symm)

theorem equation (w : Vertex C T) (hw : w.val.1 = J.home) :
    T.red (w.val.2 J.a)^2 + T.red (w.val.2 J.b)^2 = 0 := by
  obtain ⟨f,hf,ef⟩ := J.home_lift w hw
  rw [ef, ef, ← map_pow, ← map_pow, ← map_add, J.eqn, map_zero]

theorem slope_eq (w : Vertex C T) (hw : w.val.1 = J.home)
    (v : Vertex C T) (hv : v.val.1 ≠ J.home) : T.red (v.val.2 J.b)^2 = -1 := by
  obtain ⟨h,h'⟩ := J.outside w hw v hv
  have hu : IsUnit (T.red (w.val.2 J.a)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (T.red (w.val.2 J.a) * T.red (v.val.2 J.a)) by rw [h]; exact isUnit_one)
  apply (hu.pow 2).mul_left_inj.mp
  rw [← mul_pow, h']
  linear_combination J.equation w hw

def pos (T : Thickening 3 X) (v : Vertex C T) : T.B × T.B :=
  if v.val.1 = J.home then (v.val.2 J.a, v.val.2 J.b) else
    (Ring.inverse (v.val.2 J.a), Slope.root T (v.val.2 J.b) * Ring.inverse (v.val.2 J.a))

theorem reduction (w : Vertex C T) (hw : w.val.1 = J.home) (v : Vertex C T) :
    T.red (J.pos T v).1 = T.red (w.val.2 J.a) ∧ T.red (J.pos T v).2 = T.red (w.val.2 J.b) := by
  by_cases hv : v.val.1 = J.home
  · obtain ⟨f,hf,ef⟩ := J.home_lift w hw
    obtain ⟨g,hg,eg⟩ := J.home_lift v hv
    let _ := C.affine J.home
    have he : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g) :=
      (cancel_mono (C.chart J.home)).mp (hf.trans hg.symm)
    have hh : f = g := by
      have H : CommRingCat.ofHom f = CommRingCat.ofHom g := Spec.map_injective he
      exact congrArg CommRingCat.Hom.hom H
    simp only [pos,if_pos hv,eg,ef,hh,and_self]
  · obtain ⟨h,h'⟩ := J.outside w hw v hv
    have hu : IsUnit (T.red (v.val.2 J.a)) :=
      isUnit_of_mul_isUnit_right (show IsUnit (T.red (w.val.2 J.a) * T.red (v.val.2 J.a)) by rw [h]; exact isUnit_one)
    have hh : T.red (Ring.inverse (v.val.2 J.a)) = T.red (w.val.2 J.a) := by
      apply hu.mul_left_inj.mp
      rw [← map_mul,Ring.inverse_mul_cancel _ (Slope.unit T _ hu),map_one,h]
    simp only [pos,if_neg hv,map_mul,hh,(Slope.root_spec T _ (J.slope_eq w hw v hv)).2,h',and_self]

def frame : Frame 3 C where
  home := J.home
  pos := J.pos
  curve := by
    intro T w hw v
    obtain ⟨hx,hy⟩ := J.reduction w hw v
    rw [map_add,map_pow,map_pow,hx,hy,J.equation w hw]
  same := by
    intro T w hw v u
    obtain ⟨hx,hy⟩ := J.reduction w hw v
    obtain ⟨hx',hy'⟩ := J.reduction w hw u
    exact ⟨hx.trans hx'.symm,hy.trans hy'.symm⟩
  line := by
    intro T w hw v hv
    have ht := Slope.root_spec T _ (J.slope_eq w hw v hv)
    refine ⟨Slope.root T (v.val.2 J.b),ht.1,?_⟩
    intro u hu
    have hs := Slope.root_spec T _ (J.slope_eq w hw u hu)
    have he : Slope.root T (u.val.2 J.b) = Slope.root T (v.val.2 J.b) := by
      apply Slope.root_unique T hs.1 ht.1
      rw [ht.2,hs.2]
      obtain ⟨h,h'⟩ := J.outside w hw v hv
      have hm : IsUnit (T.red (w.val.2 J.a)) := isUnit_of_mul_isUnit_left
        (show IsUnit (T.red (w.val.2 J.a)*T.red (v.val.2 J.a)) by rw [h]; exact isUnit_one)
      exact hm.mul_left_inj.mp ((J.outside w hw u hu).2.trans h'.symm)
    simp only [pos,if_neg hu,he]
  natural := by
    intro T S f g hr w hw u v he
    have h₁ : v.val.1 = u.val.1 := congrArg Prod.fst he
    have h₂ (j) : v.val.2 j = g (u.val.2 j) := congrFun (congrArg Prod.snd he) j
    by_cases hu : u.val.1 = J.home
    · simp only [pos,h₁,h₂,if_pos hu]
    · obtain ⟨h,_⟩ := J.outside w hw u hu
      have hm : IsUnit (T.red (u.val.2 J.a)) := isUnit_of_mul_isUnit_right
        (show IsUnit (T.red (w.val.2 J.a)*T.red (u.val.2 J.a)) by rw [h]; exact isUnit_one)
      simp only [pos,h₁,h₂,if_neg hu,map_mul,Slope.inverse_map g _ (Slope.unit T _ hm),
        Slope.root_map T S f g hr _ (J.slope_eq w hw u hu)]

end Charts
end Conic

namespace Conic

structure LocalData (A : Type) [CommRing A] (u v : A) (k : ℕ) where
  B : CommRingCat.{0}
  red : B →+* A
  onto : Function.Surjective red
  hp : (3 : B)^(2*k+1) = 0
  dp : DividedPowers (RingHom.ker red)
  base : ℤ_[3] →+* B
  comp : (PadicInt.dividedPowers 3).IsDPMorphism dp base
  s : B →+* B
  t : B →+* B
  sr : red.comp s = red
  tr : red.comp t = red
  sd : dp.IsDPMorphism dp s
  td : dp.IsDPMorphism dp t
  st : ∀ a, s (t a) = t (s a)
  x : B
  y : B
  d : B
  e : B
  rx : red x = u
  ry : red y = v
  sx : s x = x+d
  sy : s y = y
  tx : t x = x
  ty : t y = y+e
  hd : d ∈ RingHom.ker red
  he : e ∈ RingHom.ker red
  hdd : ∀ n : ℕ, 2 ≤ n → dp.dpow n d = 0
  hee : ∀ n : ℕ, 2 ≤ n → dp.dpow n e = 0
  ker : ℕ → AddSubgroup B
  idx : ℕ → ℕ
  ds : ∀ m z, s z - z ∈ ker m
  dt : ∀ m z, t z - z ∈ ker m
  fin : ∀ z, ∀ᶠ m in Filter.atTop, z ∈ ker m
  detects : ∀ m, (3 : B)^(2*k) * (2 * dp.dpow (idx m) (x^2+y^2) * d * e) ∉ ker m

theorem scalar_nat {B : Type} [CommRing B] (f : ℤ_[3] →+* B)
    (k : ℕ) (hk : (3 : B)^k = 0) (a : ℤ_[3]) : ∃ n : ℕ, f a = n := by
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k a)
  refine ⟨a.appr k,?_⟩
  apply sub_eq_zero.mp
  rw [← map_natCast f, ← map_sub, hb, map_mul, map_pow, map_natCast]
  simpa using congrArg (· * f b) hk

theorem fixed_base {B : Type} [CommRing B] (f : ℤ_[3] →+* B)
    (k : ℕ) (hk : (3 : B)^k = 0) (s : B →+* B) : s.comp f = f := by
  apply RingHom.ext; intro a
  obtain ⟨n,h⟩ := scalar_nat f k hk a
  rw [RingHom.comp_apply,h,map_natCast]

variable {X : Scheme.{0}} {C : Coordinates X} {k : ℕ}

theorem exists_probe (J : Charts C) (hab : J.a ≠ J.b)
    (D : LocalData (C.R J.home) (C.coord J.home J.a) (C.coord J.home J.b) k) :
    Nonempty (Frame.Probe J.frame k) := by
  let T : Thickening 3 X := {
    A := C.R J.home, B := D.B, inclusion := C.chart J.home, openPart := C.affine J.home
    red := D.red, onto := D.onto, nil := ⟨2*k+1,by simpa using D.hp⟩
    divs := D.dp, baseMap := D.base, compatible := D.comp }
  let s : Shift T := ⟨D.s,D.sr,fixed_base _ _ D.hp _,D.sd⟩
  let t : Shift T := ⟨D.t,D.tr,fixed_base _ _ D.hp _,D.td⟩
  choose l hl using fun i => D.onto (C.coord J.home i)
  let L : Fin C.dim → D.B := fun i => if i = J.a then D.x else if i = J.b then D.y else l i
  have La : L J.a = D.x := by simp [L]
  have Lb : L J.b = D.y := by simp [L,Ne.symm hab]
  have hL (i) : D.red (L i) = C.coord J.home i := by
    by_cases ha : i = J.a
    · rw [ha,La,D.rx]
    by_cases hb : i = J.b
    · rw [hb,Lb,D.ry]
    simp only [L,if_neg ha,if_neg hb,hl]
  have vert (r : D.B →+* D.B) (hr : D.red.comp r = D.red) :
      ∃ w : Vertex C T, w.val = (J.home, r ∘ L) := by
    refine ⟨⟨(J.home,r ∘ L),RingHom.id _,?_,?_⟩,rfl⟩
    · change Spec.map (𝟙 (C.R J.home)) ≫ C.chart J.home = C.chart J.home
      simp
    · intro i
      exact (DFunLike.congr_fun hr (L i)).trans (hL i)
  obtain ⟨o,ho⟩ := vert (RingHom.id _) rfl
  obtain ⟨a,ha⟩ := vert D.s D.sr
  obtain ⟨b,hb⟩ := vert D.t D.tr
  obtain ⟨w,hw⟩ := vert (D.s.comp D.t) (by rw [← RingHom.comp_assoc,D.sr,D.tr])
  let q : Square C T := {
    o := o, x := a, y := b, t := w, f := s, g := t
    fox := by unfold Carries; rw [ha,ho]; rfl
    goy := by unfold Carries; rw [hb,ho]; rfl
    fyt := by unfold Carries; rw [hw,hb]; rfl
    gxt := by
      unfold Carries
      rw [hw,ha]
      exact Prod.ext rfl (funext fun i => D.st (L i)) }
  have eqo : J.frame.pos T o = (D.x,D.y) := by
    change J.pos T o = _
    simp [Charts.pos,ho,La,Lb]
  have eqa : J.frame.pos T a = (D.x+D.d,D.y) := by
    change J.pos T a = _
    simp [Charts.pos,ha,La,Lb,D.sx,D.sy]
  have eqb : J.frame.pos T b = (D.x,D.y+D.e) := by
    change J.pos T b = _
    simp [Charts.pos,hb,La,Lb,D.tx,D.ty]
  have eqw : J.frame.pos T w = (D.x+D.d,D.y+D.e) := by
    change J.pos T w = _
    simp only [Charts.pos,hw,ite_true,Function.comp_apply,La,Lb,RingHom.comp_apply]
    rw [D.tx,D.sx,D.st,D.sy,D.ty]
  let test : ℕ → Test q := fun m => {
    pred := D.ker m
    scalar := by
      intro c r hr
      obtain ⟨n,hn⟩ := scalar_nat D.base _ D.hp c
      change D.base c * r ∈ D.ker m
      rw [hn,← nsmul_eq_mul]
      exact (D.ker m).nsmul_mem hr _
    fst := D.ds m
    snd := D.dt m }
  refine ⟨⟨T,?_,q,congrArg Prod.fst ho,D.d,D.e,D.hd,D.he,D.hdd,D.hee,?_,?_,?_,test,D.idx,
    D.fin,?_⟩⟩
  · change ((↑(3 : ℕ)) : D.B)^(2*k+1) = 0
    simpa using D.hp
  · change J.frame.pos T a = ((J.frame.pos T o).1 + D.d, (J.frame.pos T o).2)
    rw [eqa,eqo]
  · change J.frame.pos T b = ((J.frame.pos T o).1, (J.frame.pos T o).2 + D.e)
    rw [eqb,eqo]
  · change J.frame.pos T w = ((J.frame.pos T o).1+D.d,(J.frame.pos T o).2+D.e)
    rw [eqw,eqo]
  · intro m
    change ((↑(3 : ℕ)) : D.B)^(2*k) * (2 * D.dp.dpow (D.idx m)
      ((J.frame.pos T o).1 ^ 2 + (J.frame.pos T o).2 ^ 2) * D.d * D.e) ∉ D.ker m
    rw [eqo]
    simpa using D.detects m

end Conic

namespace Lattice
open Polynomial RealBox

abbrev K := G ℚ_[3]
abbrev W := G ℤ_[3]
abbrev P := Polynomial (Polynomial K)
def inc : W →+* K := liftG PadicInt.Coe.ringHom
abbrev O := inc.range

theorem inj : Function.Injective inc := by
  intro a b h
  ext
  · exact Subtype.ext (congrArg QuadraticAlgebra.re h)
  · exact Subtype.ext (congrArg QuadraticAlgebra.im h)

def coeff (p : P) (a b : ℕ) := (p.coeff a).coeff b
-- The split lattice has basis u^a v^b divided by min(a,b) factorial.
-- Its diagonal coefficients detect the obstruction to integration.
def normed (p : P) (a b : ℕ) := ((min a b).factorial : K) * coeff p a b
def Good (p : P) := ∀ a b, normed p a b ∈ O

theorem good_mul {p q : P} (hp : Good p) (hq : Good q) : Good (p*q) := by
  intro a b
  unfold normed coeff
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
  apply Subring.sum_mem
  intro i hi
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  apply Subring.sum_mem
  intro j hj
  have hi' : i.1+i.2 = a := by simpa using hi
  have hj' : j.1+j.2 = b := by simpa using hj
  have hd : (min i.1 j.1).factorial * (min i.2 j.2).factorial ∣ (min a b).factorial :=
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
  obtain ⟨c,hc⟩ := hd
  rw [hc, Nat.cast_mul, Nat.cast_mul]
  have hh := O.mul_mem (O.mul_mem (hp i.1 j.1) (hq i.2 j.2)) (show (c : K) ∈ O from ⟨c,map_natCast _ _⟩)
  unfold normed coeff at hh
  convert hh using 1
  ring

def L : Subring P where
  carrier := {p | Good p}
  zero_mem' := by intro a b; simp [normed,coeff]
  one_mem' := by
    intro a b
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b; simp [normed,coeff]
      · simp [normed,coeff,Polynomial.coeff_one,hb]
    · simp [normed,coeff,Polynomial.coeff_one,ha]
  add_mem' := by
    intro p q hp hq a b
    simpa only [normed,coeff,coeff_add,mul_add] using O.add_mem (hp a b) (hq a b)
  neg_mem' := by
    intro p hp a b
    simpa only [normed,coeff,coeff_neg,mul_neg] using O.neg_mem (hp a b)
  mul_mem' := fun hp hq => good_mul hp hq

theorem coeff_swap (p : P) (a b : ℕ) : coeff (Bivariate.swap p) a b = coeff p b a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,coeff,coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add,coeff,coeff_add] at hp hq ⊢
      rw [hp,hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff,coeff_monomial]
      by_cases h : m = a <;> by_cases g : n = b <;> simp [h,g,coeff_monomial]

theorem good_swap {p : P} (hp : Good p) : Good (Bivariate.swap p) := by
  intro a b
  rw [normed, coeff_swap, min_comm]
  exact hp b a

theorem coeff_d (p : P) (a b : ℕ) :
    coeff (derivative p) a b = coeff p (a+1) b * ↑(a+1) := by
  unfold coeff
  rw [coeff_derivative, ← Nat.cast_add_one, coeff_mul_natCast]

theorem good_d {p : P} (hp : Good p) : Good (derivative p) := by
  intro a b
  have h := hp (a+1) b
  unfold normed at h ⊢
  rw [coeff_d]
  by_cases ht : b ≤ a
  · rw [min_eq_right ht, ← mul_assoc]
    rw [min_eq_right (by omega : b ≤ a+1)] at h
    exact O.mul_mem h (show (↑(a+1) : K) ∈ O from ⟨↑(a+1),map_natCast _ _⟩)
  · rw [min_eq_left (by omega : a ≤ b)]
    rw [min_eq_left (by omega : a+1 ≤ b),Nat.factorial_succ,Nat.cast_mul] at h
    convert h using 1
    ring

def D (p : L) : L := ⟨derivative p.val, good_d p.property⟩
def S (p : L) : L := ⟨Bivariate.swap p.val,good_swap p.property⟩
def E (p : L) : L := S (D (S p))

theorem coeff_e (p : L) (a b : ℕ) :
    coeff (E p).val a b = coeff p.val a (b+1) * ↑(b+1) := by
  change coeff (Bivariate.swap (derivative (Bivariate.swap p.val))) a b = _
  rw [coeff_swap,coeff_d,coeff_swap]

theorem DE (p : L) : D (E p) = E (D p) := by
  apply Subtype.ext
  apply Polynomial.ext; intro a; apply Polynomial.ext; intro b
  change coeff (derivative (E p).val) a b = coeff (E (D p)).val a b
  rw [coeff_d, coeff_e, coeff_e]
  change _ = coeff (derivative p.val) a (b+1) * _
  rw [coeff_d]
  ring

def diagonal (m : ℕ) : L →+ K where
  toFun p := normed p.val m m
  map_zero' := by simp [normed,coeff]
  map_add' := by intro p q; simp [normed,coeff,mul_add]

theorem diag (m : ℕ) (p : L) :
    diagonal m p = (m.factorial : K) * coeff p.val m m := by
  simp [diagonal,normed]

theorem derivative_zero (m : ℕ) (p : L) :
    (∃ a ∈ O, diagonal m (D p) = ↑(m+1) * a) ∧
    (∃ b ∈ O, diagonal m (E p) = ↑(m+1) * b) := by
  constructor
  · refine ⟨_,p.property (m+1) m,?_⟩
    rw [diag, normed, min_eq_right (by omega : m ≤ m+1)]
    change (m.factorial : K) * coeff (derivative p.val) m m = _
    rw [coeff_d]; ring
  · refine ⟨_,p.property m (m+1),?_⟩
    rw [diag, normed, min_eq_left (by omega : m ≤ m+1),coeff_e]
    ring

theorem diag_vanish (p : L) (m : ℕ) (hm : p.val.natDegree < m) : diagonal m p = 0 := by
  rw [diag, coeff, coeff_eq_zero_of_natDegree_lt hm, coeff_zero, mul_zero]

def U : P := Polynomial.X
def V : P := Polynomial.C Polynomial.X

theorem goodU : Good U := by
  intro a b
  by_cases ha : a = 1
  · subst a
    by_cases hb : b = 0
    · subst b; simp [normed,coeff,U]
    · simp [normed,coeff,U,coeff_X,coeff_one,hb]
  · simp [normed,coeff,U,coeff_X,Ne.symm ha]

def u : L := ⟨U,goodU⟩
def v : L := S u

theorem v_val : v.val = V := Bivariate.swap_Y

theorem powers (n : ℕ) : (U*V)^n = monomial n (monomial n (1 : K)) := by
  rw [mul_pow, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp [U,V,mul_comm]

def H : DividedPowers (⊤ : Ideal P) := by
  classical
  exact DividedPowers.RatAlgebra.dividedPowers _

theorem coeff_H (n a b : ℕ) :
    (n.factorial : K) * coeff (H.dpow n (U*V)) a b =
      if n = a ∧ n = b then 1 else 0 := by
  have he := H.factorial_mul_dpow_eq_pow (n := n) (show U*V ∈ (⊤ : Ideal P) from Submodule.mem_top)
  rw [powers] at he
  have hc := congrArg (fun z => coeff z a b) he
  simp only [coeff,coeff_natCast_mul,coeff_monomial] at hc
  unfold coeff
  rw [hc]
  by_cases ha : n = a
  · subst a; simp [coeff_monomial]
  · simp [ha]

theorem good_H (n : ℕ) : Good (H.dpow n (U*V)) := by
  intro a b
  have he := coeff_H n a b
  by_cases hh : n = a ∧ n = b
  · rcases hh with ⟨rfl,rfl⟩
    rw [normed,min_self,he,if_pos ⟨rfl,rfl⟩]
    exact O.one_mem
  · rw [if_neg hh] at he
    have hz : coeff (H.dpow n (U*V)) a b = 0 := by
      apply (IsUnit.natCast_factorial_of_algebra ℚ n).mul_right_inj.mp
      rw [he,mul_zero]
    rw [normed,hz,mul_zero]
    exact O.zero_mem

def gamma (n : ℕ) : L := ⟨H.dpow n (U*V),good_H n⟩

theorem diag_gamma (n : ℕ) : diagonal n (gamma n) = 1 := by
  rw [diag]
  exact (coeff_H n n n).trans (if_pos ⟨rfl,rfl⟩)

end Lattice

namespace IntegralDP
open Rect
variable {R S : Type} [CommRing R] [CommRing S]

def Stable (I : Ideal R) (x : R) : Prop :=
  ∃ D, Jets x D ∧ ∀ n : ℕ, n ≠ 0 → D n ∈ I

theorem stable_map {I : Ideal R} {J : Ideal S} (g : R →+* S)
    (h : ∀ x ∈ I, g x ∈ J) {x} (hx : Stable I x) : Stable J (g x) := by
  obtain ⟨D,hd,hD⟩ := hx
  exact ⟨_,jets_map g hd,fun n hn => h _ (hD n hn)⟩

theorem stable_add {I : Ideal R} {x y : R} (hx : Stable I x) (hy : Stable I y) :
    Stable I (x+y) := by
  obtain ⟨D,hd,hD⟩ := hx
  obtain ⟨E,he,hE⟩ := hy
  refine ⟨_,jets_plus hd he,?_⟩
  intro n hn
  apply I.sum_mem
  intro i hi
  by_cases hz : i = 0
  · subst i
    exact I.mul_mem_left _ (hE _ (by omega))
  · exact I.mul_mem_right _ (hD i hz)

theorem stable_mul {I : Ideal R} {x : R} (hx : Stable I x) (a : R) : Stable I (a*x) := by
  obtain ⟨D,hd,hD⟩ := hx
  exact ⟨_,jets_scale a hd,fun n hn => I.mul_mem_left _ (hD _ hn)⟩

theorem stable_sq {I : Ideal R} {x : R} (hx : x ∈ I) (h : x^2 = 0) : Stable I x := by
  refine ⟨fun n => if n < 2 then x^n else 0, ?_, ?_⟩
  · intro n
    by_cases hn : n < 2
    · interval_cases n <;> simp
    · simp only [if_neg hn, mul_zero, pow_eq_zero_of_le (Nat.le_of_not_gt hn) h]
  · intro n hn
    dsimp only
    split
    · exact I.pow_mem_of_mem hx _ (Nat.pos_of_ne_zero hn)
    · exact I.zero_mem

theorem stable_span {s : Set R} (h : ∀ x ∈ s, Stable (Ideal.span s) x) :
    ∀ x ∈ Ideal.span s, Stable (Ideal.span s) x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact stable_sq (Ideal.zero_mem _) (by simp)
  | add _ _ _ _ h₁ h₂ => exact stable_add h₁ h₂
  | smul a b _ hb => exact stable_mul hb a

variable [IsAddTorsionFree R]

theorem cancel {n : ℕ} (hn : n ≠ 0) {x y : R} (he : (n : R)*x = (n : R)*y) : x = y := by
  apply nsmul_right_injective hn
  simpa only [nsmul_eq_mul] using he

theorem unique {x : R} {D E : ℕ → R} (hd : Jets x D) (he : Jets x E) (n : ℕ) :
    D n = E n := cancel (Nat.factorial_ne_zero _) ((hd n).trans (he n).symm)

theorem from_stable (I : Ideal R) (hs : ∀ x ∈ I, Stable I x) : Nonempty (DividedPowers I) := by
  classical
  let d : ℕ → R → R := fun n x => if hx : x ∈ I then (hs x hx).choose n else 0
  have jet {x : R} (hx : x ∈ I) : Jets x (fun n => d n x) := by
    intro n
    unfold d
    simp only [dif_pos hx]
    exact (hs x hx).choose_spec.1 n
  have mem {x : R} {n : ℕ} (hn : n ≠ 0) (hx : x ∈ I) : d n x ∈ I := by
    unfold d
    rw [dif_pos hx]
    exact (hs x hx).choose_spec.2 n hn
  refine ⟨{
    dpow := d
    dpow_null := fun hx => dif_neg hx
    dpow_zero := fun hx => by simpa using jet hx 0
    dpow_one := fun hx => by simpa using jet hx 1
    dpow_mem := mem
    dpow_add := ?_
    dpow_mul := ?_
    mul_dpow := ?_
    dpow_comp := ?_ }⟩
  · intro n x y hx hy
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact unique (jet (I.add_mem hx hy)) (jets_plus (jet hx) (jet hy)) _
  · intro n a x hx
    exact unique (jet (I.mul_mem_left a hx)) (jets_scale a (jet hx)) _
  · intro m n x hx
    apply cancel (Nat.mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n))
    have he := congrArg (Nat.cast : ℕ → R) (Nat.add_choose_mul_factorial_mul_factorial m n)
    simp only [Nat.cast_mul] at he
    rw [Nat.cast_mul]
    calc
      _ = ((m.factorial : R)*d m x)*((n.factorial : R)*d n x) := by ring
      _ = (↑((m+n).factorial) : R) * d (m+n) x := by rw [jet hx,jet hx,jet hx,pow_add]
      _ = _ := by rw [← he,Nat.choose_symm_add (a := m) (b := n)]; ring
  · intro m n x hn hx
    apply cancel (Nat.mul_ne_zero (pow_ne_zero m (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero m))
    have he := congrArg (Nat.cast : ℕ → R) (Nat.uniformBell_mul_eq m hn)
    simp only [Nat.cast_mul, Nat.cast_pow] at he
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ = ((n.factorial : R)*d n x)^m := by rw [mul_assoc,jet (mem hn hx),mul_pow]
      _ = ↑((m*n).factorial) * d (m*n) x := by rw [jet hx, jet hx, ← pow_mul, Nat.mul_comm n m]
      _ = _ := by rw [← he]; ring

theorem dp_map {I : Ideal S} {J : Ideal R} (h : DividedPowers I) (j : DividedPowers J)
    (g : S →+* R) (hg : ∀ x ∈ I, g x ∈ J) : h.IsDPMorphism j g := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => hg x hx),?_⟩
  intro n x hx
  exact unique (jets_dpow j (hg x hx)) (jets_map g (jets_dpow h hx)) n

theorem dp_square {I : Ideal R} (h : DividedPowers I) {x : R} (hx : x ∈ I) (hh : x^2 = 0)
    (n : ℕ) (hn : 2 ≤ n) : h.dpow n x = 0 := by
  apply cancel (Nat.factorial_ne_zero n)
  rw [h.factorial_mul_dpow_eq_pow hx, pow_eq_zero_of_le hn hh,mul_zero]

end IntegralDP

namespace Lattice
open Polynomial RealBox IntegralDP Rect

def c : W →+* L :=
  ((Polynomial.C.comp Polynomial.C).comp inc).codRestrict L (by
    intro z a b
    change normed (Polynomial.C (Polynomial.C (inc z))) a b ∈ O
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        simp [normed,coeff]
      · simp [normed,coeff,coeff_C,hb]
    · simp [normed,coeff,coeff_C,ha])

def base : ℤ_[3] →+* L := c.comp (emb _)
def i : L := c (ii _)
def x := u+v
def y := i*(u-v)

theorem i_sq : i^2 = -1 := by
  have hi : ii ℤ_[3] ^ 2 = -1 := by
    ext <;> simp [ii,pow_two,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [i, ← map_pow,hi,map_neg,map_one]

theorem xy : x^2 + y^2 = 4 * (u*v) := by
  unfold x y
  rw [mul_pow, i_sq]; ring

theorem no_torsion : IsAddTorsionFree L := by
  constructor
  intro n hn a b hab
  apply Subtype.ext
  have hunit : IsUnit (n : P) := by
    simpa using (isUnit_iff_ne_zero.mpr (show (n : ℚ) ≠ 0 by exact_mod_cast hn)).map
      (algebraMap ℚ P)
  apply hunit.mul_right_inj.mp
  simpa only [nsmul_eq_mul, map_mul, map_natCast,Subring.subtype_apply] using congrArg L.subtype hab

def J : Ideal L := Ideal.span (insert 3 (Set.range fun m : ℕ => gamma (m+1)))
theorem three : (3 : L) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
theorem mem_gamma {n : ℕ} (hn : n ≠ 0) : gamma n ∈ J := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨m,rfl⟩)

theorem uv : u*v ∈ J := by
  have h : gamma 1 = u*v := by
    apply Subtype.ext
    change H.dpow 1 (U*V) = U*v.val
    rw [v_val,H.dpow_one Submodule.mem_top]
  rw [← h]
  exact mem_gamma one_ne_zero

theorem gamma_jet : Jets (u*v) gamma := by
  intro n
  apply Subtype.ext
  change (↑n.factorial : P) * H.dpow n (U*V) = (U*v.val)^n
  rw [v_val,H.factorial_mul_dpow_eq_pow Submodule.mem_top]

theorem span_three {R : Type} [CommRing R] (g : ℤ_[3] →+* R) (I : Ideal R)
    (h : (3 : R) ∈ I) (a) (ha : a ∈ Ideal.span {((3 : ℕ) : ℤ_[3])}) : g a ∈ I := by
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [map_mul, map_natCast]
  exact I.mul_mem_right _ (by simpa using h)

theorem stable_J : ∀ z ∈ J, Stable J z := by
  apply stable_span
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨m,rfl⟩
  · have hh : ((3 : ℕ) : ℤ_[3]) ∈ Ideal.span {((3 : ℕ) : ℤ_[3])} :=
      Ideal.subset_span (Set.mem_singleton _)
    have hs := stable_map base (span_three base J three)
      (show Stable _ _ from ⟨_,jets_dpow (PadicInt.dividedPowers 3) hh,
        fun _ hn => (PadicInt.dividedPowers 3).dpow_mem hn hh⟩)
    rw [map_natCast] at hs
    change Stable J (3 : L)
    norm_num at hs
    exact hs
  · refine ⟨fun r => (Nat.uniformBell r (m+1) : L) * gamma (r*(m+1)), ?_, ?_⟩
    · intro r
      apply Subtype.ext
      change (↑r.factorial : P) * ((Nat.uniformBell r (m+1) : P) *
        H.dpow (r*(m+1)) (U*V)) = (H.dpow (m+1) (U*V))^r
      rw [← H.dpow_comp (Nat.succ_ne_zero _) Submodule.mem_top,
        H.factorial_mul_dpow_eq_pow Submodule.mem_top]
    · intro r hr
      exact J.mul_mem_left _ (mem_gamma (Nat.mul_ne_zero hr (Nat.succ_ne_zero _)))

theorem D_add (a b : L) : D (a+b) = D a + D b := Subtype.ext (map_add derivative _ _)
theorem D_sub (a b : L) : D (a-b) = D a - D b := by
  apply Subtype.ext
  simp [D]
theorem D_mul (a b : L) : D (a*b) = D a*b + a*D b := by
  apply Subtype.ext
  change derivative (a.val*b.val) = derivative a.val*b.val + a.val * derivative b.val
  rw [derivative_mul]

theorem E_add (a b : L) : E (a+b) = E a + E b := by
  apply Subtype.ext
  simp [E,D,S]
theorem E_sub (a b : L) : E (a-b) = E a - E b := by
  rw [eq_sub_iff_add_eq, ← E_add, sub_add_cancel]
theorem E_mul (a b : L) : E (a*b) = E a*b + a*E b := by
  apply Subtype.ext
  simp [E,D,S,derivative_mul,Bivariate.swap_swap_apply]

theorem D_c (z : W) : D (c z) = 0 := Subtype.ext derivative_C
theorem E_c (z : W) : E (c z) = 0 := by
  apply Subtype.ext
  change Bivariate.swap (derivative (Bivariate.swap (Polynomial.C (Polynomial.C (inc z))))) = 0
  rw [Bivariate.swap_C_C,derivative_C,map_zero]

theorem D_u : D u = 1 := Subtype.ext derivative_X
theorem D_v : D v = 0 := by
  apply Subtype.ext
  change derivative v.val = 0
  rw [v_val]; exact derivative_C
theorem E_u : E u = 0 := by
  change S (D v) = 0
  rw [D_v]
  exact Subtype.ext (map_zero Bivariate.swap)
theorem E_v : E v = 1 := by
  have h : S v = u := Subtype.ext (Bivariate.swap_swap_apply _)
  rw [E,h,D_u]
  exact Subtype.ext (map_one Bivariate.swap)

def dx (a : L) := D a + E a
def dy (a : L) := i * (E a - D a)

theorem commute (a : L) : dx (dy a) = dy (dx a) := by
  simp only [dx,dy,D_mul,E_mul,D_add,E_add,D_sub,E_sub,i,D_c,E_c,DE]
  ring

theorem dx_x : dx x = 2 := by
  simp only [dx,x,D_add,E_add,D_u,E_u,D_v,E_v]; ring
theorem dx_y : dx y = 0 := by
  simp only [dx,y,D_mul,E_mul,D_sub,E_sub,D_u,E_u,D_v,E_v,i,D_c,E_c]; ring
theorem dy_x : dy x = 0 := by
  simp only [dy,x,D_add,E_add,D_u,E_u,D_v,E_v]; ring
theorem dy_y : dy y = 2 := by
  have h : D i = 0 := D_c _
  have g : E i = 0 := E_c _
  simp only [dy,y,D_mul,E_mul,D_sub,E_sub,D_u,E_u,D_v,E_v,h,g]
  linear_combination -2 * i_sq

theorem diag_c (m : ℕ) (r : W) (a : L) :
    diagonal m (c r * a) = inc r * diagonal m a := by
  rw [diag,diag]
  change _ * coeff (Polynomial.C (Polynomial.C (inc r)) * a.val) m m = _
  unfold coeff
  rw [coeff_C_mul, coeff_C_mul]
  ring

end Lattice
namespace Dual
open IntegralDP
abbrev T (R : Type) [CommRing R] := QuadraticAlgebra R 0 0
abbrev B (R : Type) [CommRing R] := T (T R)
variable {R : Type} [CommRing R]
def proj (R : Type) [CommRing R] : T R →+* R where
  toFun z := z.re
  map_one' := QuadraticAlgebra.re_one
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by simp
abbrev inc (R : Type) [CommRing R] := algebraMap R (T R)
def constant (R : Type) [CommRing R] := (inc (T R)).comp (inc R)
def coeff : B R →+ R where
  toFun z := z.im.im
  map_zero' := rfl
  map_add' _ _ := rfl

theorem extension {I : Ideal R} (hs : ∀ z ∈ I, Stable I z) :
    ∀ z ∈ I.comap (proj R), Stable (I.comap (proj R)) z := by
  intro z hz
  have he : z = inc R z.re + (⟨0,z.im⟩ : T R) := by ext <;> simp [inc]
  rw [he]
  refine stable_add (stable_map (inc R) ?_ (hs z.re hz)) (stable_sq ?_ ?_)
  · intro a ha
    exact ha
  · exact I.zero_mem
  · ext <;> simp [pow_two]

structure Diff (R : Type) [CommRing R] where
  f : R → R
  zero : f 0 = 0
  one : f 1 = 0
  add : ∀ a b, f (a+b) = f a + f b
  mul : ∀ a b, f (a*b) = f a*b + a*f b

-- Translations act on two independent dual number variables. The
-- coefficient of their product records the mixed increment.
def hor (D : Diff R) : B R →+* B R where
  toFun z := ⟨⟨z.re.re,z.re.im+D.f z.re.re⟩,⟨z.im.re,z.im.im+D.f z.im.re⟩⟩
  map_zero' := by ext <;> simp [D.zero]
  map_one' := by ext <;> simp [D.zero,D.one,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' a b := by ext <;> simp [D.add] <;> ring
  map_mul' a b := by ext <;> simp [D.add,D.mul] <;> ring

def ver (D : Diff R) : B R →+* B R where
  toFun z := ⟨z.re,⟨z.im.re+D.f z.re.re,z.im.im+D.f z.re.im⟩⟩
  map_zero' := by ext <;> simp [D.zero]
  map_one' := by ext <;> simp [D.zero,D.one,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' a b := by ext <;> simp [D.add] <;> ring
  map_mul' a b := by ext <;> simp [D.add,D.mul] <;> ring

theorem hv (D E : Diff R) (he : ∀ a, D.f (E.f a) = E.f (D.f a)) (z : B R) :
    hor D (ver E z) = ver E (hor D z) := by
  ext <;> simp [hor,ver,D.add,E.add,he]
  ring

def h (R : Type) [CommRing R] : B R := ⟨⟨0,2⟩,0⟩
def v (R : Type) [CommRing R] : B R := ⟨0,⟨2,0⟩⟩
theorem h_sq : h R ^ 2 = 0 := by ext <;> simp [h,pow_two]
theorem v_sq : v R ^ 2 = 0 := by ext <;> simp [v,pow_two]
theorem vol (a : R) : coeff (2 * constant R a * h R * v R) = 8*a := by
  change (2 * constant R a * h R * v R).im.im = _
  simp [constant,inc,h,v,two_mul]
  ring

theorem hor_eq (D : Diff R) (a : R) (ha : D.f a = 2) :
    hor D (constant R a) = constant R a + h R := by
  ext <;> simp [hor,h,constant,inc,ha,D.zero]
theorem hor_fixed (D : Diff R) (a : R) (ha : D.f a = 0) :
    hor D (constant R a) = constant R a := by
  ext <;> simp [hor,constant,inc,ha,D.zero]
theorem ver_eq (D : Diff R) (a : R) (ha : D.f a = 2) :
    ver D (constant R a) = constant R a + v R := by
  ext <;> simp [ver,v,constant,inc,ha,D.zero]
theorem ver_fixed (D : Diff R) (a : R) (ha : D.f a = 0) :
    ver D (constant R a) = constant R a := by
  ext <;> simp [ver,constant,inc,ha,D.zero]

theorem coeff_hor (D : Diff R) (z : B R) : coeff (hor D z-z) = D.f z.im.re := by
  rw [map_sub]
  exact add_sub_cancel_left _ _
theorem coeff_ver (D : Diff R) (z : B R) : coeff (ver D z-z) = D.f z.re.im := by
  rw [map_sub]
  exact add_sub_cancel_left _ _

end Dual

namespace Conic

variable {R : Type} [CommRing R] {I : Ideal R}

theorem power_sub (h : DividedPowers I) (base : ℤ_[3] →+* R)
    (hb : (PadicInt.dividedPowers 3).IsDPMorphism h base) (j : ℕ) :
    h.IsSubDPIdeal (Ideal.span {(3:R)^(j+1)}) := by
  have hm : ((3 : ℕ) : ℤ_[3]) ∈ Ideal.span {((3 : ℕ) : ℤ_[3])} :=
    Ideal.subset_span (Set.mem_singleton _)
  have h3 : (3 : R) ∈ I := by
    have he := hb.ideal_comp (Ideal.mem_map_of_mem base hm)
    rw [map_natCast] at he
    norm_num at he
    exact he
  apply (DividedPowers.span_isSubDPIdeal_iff (Set.singleton_subset_iff.mpr
    (I.pow_mem_of_mem h3 (j+1) (Nat.succ_pos _)))).mpr
  intro n hn a ha
  rw [Set.mem_singleton_iff] at ha
  subst a
  rw [pow_succ,h.dpow_mul h3,Ideal.mem_span_singleton]
  apply mul_dvd_mul (dvd_pow_self _ hn)
  have hdiv := map_dvd base (Ideal.mem_span_singleton.mp ((PadicInt.dividedPowers 3).dpow_mem hn hm))
  rw [hb.map_dpow hm,map_natCast] at hdiv
  norm_num at hdiv
  exact hdiv

theorem lift_action (f : R →+* R) (N : ℕ) :
    ∃ g : (R ⧸ Ideal.span {(3:R)^N}) →+* (R ⧸ Ideal.span {(3:R)^N}),
      ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by
  let Q := Ideal.span {(3:R)^N}
  have h : Q ≤ Q.comap f := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change f ((3:R)^N) ∈ Q
    rw [map_pow,map_ofNat]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact ⟨Ideal.quotientMap Q f h,fun a => Ideal.quotientMap_mk⟩

theorem action_dp {B : Type} [CommRing B] {J : Ideal B}
    {h : DividedPowers I} {j : DividedPowers J}
    {q : R →+* B} (hq : Function.Surjective q) (he : J = I.map q)
    (hd : h.IsDPMorphism j q) {s : R →+* R} (hs : h.IsDPMorphism h s)
    {t : B →+* B} (ht : ∀ a, t (q a) = q (s a)) : j.IsDPMorphism j t := by
  have aux : ∀ x ∈ J, ∃ y ∈ I, q y = x := fun _ hx =>
    (Ideal.mem_map_iff_of_surjective q hq).mp (he ▸ hx)
  constructor
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := aux x hx
    change t (q y) ∈ J
    rw [ht]
    exact hd.ideal_comp (Ideal.mem_map_of_mem _ (hs.ideal_comp (Ideal.mem_map_of_mem _ hy)))
  · intro n x hx
    obtain ⟨y,hy,rfl⟩ := aux x hx
    rw [ht,← hd.map_dpow hy,ht,hs.map_dpow hy,
      hd.map_dpow (hs.ideal_comp (Ideal.mem_map_of_mem _ hy))]

theorem mask_mem {B : Type} [CommRing B] (q : R →+* B) (K : AddSubgroup R)
    (h : ∀ a, q a = 0 → a ∈ K) (z : R) :
    q z ∈ K.map q.toAddMonoidHom ↔ z ∈ K := by
  constructor
  · rintro ⟨w,hw,he⟩
    change q w = q z at he
    have hm := h (z-w) (by rw [map_sub,he,sub_self])
    simpa only [sub_add_cancel] using K.add_mem hm hw
  · intro hz; exact ⟨z,hz,rfl⟩

-- Pass to the quotient killed by the prescribed power of three, with
-- the induced divided powers, actions and coefficient subgroups.
set_option maxHeartbeats 1400000 in
theorem truncate (k : ℕ) (h : DividedPowers I) (base : ℤ_[3] →+* R)
    (hb : (PadicInt.dividedPowers 3).IsDPMorphism h base)
    (s t : R →+* R) (hs : h.IsDPMorphism h s) (ht : h.IsDPMorphism h t)
    (sr : ∀ z, s z - z ∈ I) (tr : ∀ z, t z - z ∈ I)
    (st : ∀ z, s (t z) = t (s z))
    (x y d e : R) (hf : x^2+y^2 ∈ I)
    (sx : s x = x+d) (sy : s y = y) (tx : t x = x) (ty : t y = y+e)
    (hd : d ∈ I) (he : e ∈ I)
    (hdd : ∀ n : ℕ, 2 ≤ n → h.dpow n d = 0)
    (hee : ∀ n : ℕ, 2 ≤ n → h.dpow n e = 0)
    (K : ℕ → AddSubgroup R) (idx : ℕ → ℕ)
    (ds : ∀ m z, s z - z ∈ K m) (dt : ∀ m z, t z - z ∈ K m)
    (kill : ∀ m z, (3:R)^(2*k+1)*z ∈ K m)
    (fin : ∀ z, ∀ᶠ m in Filter.atTop, z ∈ K m)
    (detects : ∀ m, (3:R)^(2*k) * (2*h.dpow (idx m) (x^2+y^2)*d*e) ∉ K m) :
    Nonempty (LocalData (R ⧸ I) (Ideal.Quotient.mk I x) (Ideal.Quotient.mk I y) k) := by
  let Q := Ideal.span {(3:R)^(2*k+1)}
  let q := Ideal.Quotient.mk Q
  let r := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hp : h.IsSubDPIdeal Q := power_sub h base hb (2*k)
  let red : (R ⧸ Q) →+* R ⧸ I := Ideal.Quotient.lift Q r
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hp.isSubideal ha))
  have rq (a) : red (q a) = r a := rfl
  have eq : RingHom.ker red = I.map q := by
    ext a
    obtain ⟨b,rfl⟩ := hq a
    constructor
    · intro h'
      exact Ideal.mem_map_of_mem q (Ideal.Quotient.eq_zero_iff_mem.mp
        (show Ideal.Quotient.mk I b = 0 from h'))
    · intro h'
      obtain ⟨c,hc,hc'⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp h'
      rw [← hc', RingHom.mem_ker,rq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
  have hp' : h.IsSubDPIdeal (RingHom.ker q ⊓ I) := by
    rw [show RingHom.ker q = Q from Ideal.mk_ker, inf_eq_left.mpr hp.isSubideal]
    exact hp
  let j := DividedPowers.Quotient.OfSurjective.dividedPowers h hq eq hp'
  have hj : h.IsDPMorphism j q :=
    DividedPowers.Quotient.OfSurjective.isDPMorphism h hq eq hp'
  obtain ⟨s',hs'⟩ := lift_action s (2*k+1)
  obtain ⟨t',ht'⟩ := lift_action t (2*k+1)
  change ∀ a, s' (q a) = q (s a) at hs'
  change ∀ a, t' (q a) = q (t a) at ht'
  have mk (m : ℕ) (z : R) : q z ∈ (K m).map q.toAddMonoidHom ↔ z ∈ K m := by
    apply mask_mem
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    exact kill m b
  refine ⟨⟨CommRingCat.of (R ⧸ Q),red,?_,?_,j,q.comp base,hj.comp j hb,
    s',t',?_,?_,action_dp hq eq hj hs hs',action_dp hq eq hj ht ht',?_,
    q x,q y,q d,q e,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,
    fun m => (K m).map q.toAddMonoidHom,idx,?_,?_,?_,?_⟩⟩
  · intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨q b,rfl⟩
  · have hz : q ((3:R)^(2*k+1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_pow,map_ofNat] at hz
    exact hz
  · apply RingHom.ext; intro z
    obtain ⟨b,rfl⟩ := hq z
    rw [RingHom.comp_apply,hs',rq,rq,← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (sr _)
  · apply RingHom.ext; intro z
    obtain ⟨b,rfl⟩ := hq z
    rw [RingHom.comp_apply,ht',rq,rq,← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (tr _)
  · intro z
    obtain ⟨b,rfl⟩ := hq z
    rw [hs',ht',hs',ht',st]
  · rw [hs',sx,map_add]
  · rw [hs',sy]
  · rw [ht',tx]
  · rw [ht',ty,map_add]
  · exact hj.ideal_comp (Ideal.mem_map_of_mem _ hd)
  · exact hj.ideal_comp (Ideal.mem_map_of_mem _ he)
  · intro n hn; rw [← hj.map_dpow hd,hdd n hn,map_zero]
  · intro n hn; rw [← hj.map_dpow he,hee n hn,map_zero]
  · intro m z
    obtain ⟨b,rfl⟩ := hq z
    rw [hs',← map_sub,mk]; exact ds _ _
  · intro m z
    obtain ⟨b,rfl⟩ := hq z
    rw [ht',← map_sub,mk]; exact dt _ _
  · intro z
    obtain ⟨b,rfl⟩ := hq z
    exact (fin b).mono fun m hm => (mk _ _).mpr hm
  · intro m
    have hn := mt (mk m _).mp (detects m)
    simp only [map_mul,map_pow,map_ofNat,hj.map_dpow hf,map_add] at hn
    exact hn

end Conic

namespace Fiber
variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

theorem induce (r : S →+* A) (q : S →+* R) {I : Ideal R} (h : DividedPowers I)
    (ext : ∀ {a b}, r a = r b → q a = q b → a = b)
    (mem : ∀ a ∈ RingHom.ker r, q a ∈ I)
    (sur : ∀ b ∈ I, ∃ a ∈ RingHom.ker r, q a = b) :
    ∃ j : DividedPowers (RingHom.ker r), j.IsDPMorphism h q := by
  classical
  let J := RingHom.ker r
  let g := dividedPowersBot A
  have rm {a} (ha : a ∈ J) : r a ∈ (⊥ : Ideal A) := Ideal.mem_bot.mpr ha
  have qm {a} (ha : a ∈ J) : q a ∈ I := mem a ha
  have ex (n : ℕ) (a : S) (ha : a ∈ J) :
      ∃ b, r b = g.dpow n (r a) ∧ q b = h.dpow n (q a) := by
    by_cases hn : n = 0
    · exact ⟨1,by rw [hn,g.dpow_zero (rm ha),map_one],by rw [hn,h.dpow_zero (qm ha),map_one]⟩
    obtain ⟨b,hb,hb'⟩ := sur _ (h.dpow_mem hn (qm ha))
    exact ⟨b, (show r b = 0 from hb).trans (Ideal.mem_bot.mp (g.dpow_mem hn (rm ha))).symm,hb'⟩
  let d (n : ℕ) (a : S) := if ha : a ∈ J then (ex n a ha).choose else 0
  have hd {n : ℕ} {a} (ha : a ∈ J) : r (d n a) = g.dpow n (r a) := by
    unfold d; rw [dif_pos ha]; exact (ex _ _ ha).choose_spec.1
  have he {n : ℕ} {a} (ha : a ∈ J) : q (d n a) = h.dpow n (q a) := by
    unfold d; rw [dif_pos ha]; exact (ex _ _ ha).choose_spec.2
  have hm {n : ℕ} {a} (hn : n ≠ 0) (ha : a ∈ J) : d n a ∈ J := by
    change r (d n a) = 0
    rw [hd ha]; exact Ideal.mem_bot.mp (g.dpow_mem hn (rm ha))
  refine ⟨{
    dpow := d
    dpow_null := fun ha => dif_neg ha
    dpow_zero := fun ha => ext (by rw [hd ha,g.dpow_zero (rm ha),map_one])
      (by rw [he ha,h.dpow_zero (qm ha),map_one])
    dpow_one := fun ha => ext (by rw [hd ha,g.dpow_one (rm ha)])
      (by rw [he ha,h.dpow_one (qm ha)])
    dpow_mem := hm
    dpow_add := ?_
    dpow_mul := ?_
    mul_dpow := ?_
    dpow_comp := ?_ },
    Ideal.map_le_iff_le_comap.mpr (fun a ha => mem _ ha),fun a ha => (he ha).symm⟩
  · intro n a b ha hb
    apply ext
    · simp only [hd (J.add_mem ha hb),map_add,g.dpow_add (rm ha) (rm hb),map_sum,map_mul,
        hd ha,hd hb]
    · simp only [he (J.add_mem ha hb),map_add,h.dpow_add (qm ha) (qm hb),map_sum,map_mul,
        he ha,he hb]
  · intro n a b hb
    apply ext
    · rw [hd (J.mul_mem_left _ hb),map_mul,g.dpow_mul (rm hb),map_mul,map_pow,hd hb]
    · rw [he (J.mul_mem_left _ hb),map_mul,h.dpow_mul (qm hb),map_mul,map_pow,he hb]
  · intro m n a ha
    apply ext
    · simp only [map_mul,hd ha,g.mul_dpow (rm ha),map_natCast]
    · simp only [map_mul,he ha,h.mul_dpow (qm ha),map_natCast]
  · intro m n a hn ha
    apply ext
    · rw [hd (hm hn ha),hd ha,g.dpow_comp hn (rm ha),map_mul,map_natCast,hd ha]
    · rw [he (hm hn ha),he ha,h.dpow_comp hn (qm ha),map_mul,map_natCast,he ha]

theorem into {V : Type} [CommRing V] (r : S →+* A) (q : S →+* R)
    {I : Ideal R} {h : DividedPowers I} {j : DividedPowers (RingHom.ker r)}
    (hq : j.IsDPMorphism h q) (ext : ∀ {a b}, r a = r b → q a = q b → a = b)
    {K : Ideal V} (k : DividedPowers K) (f : V →+* S)
    (hf : ∀ a ∈ K, r (f a) = 0)
    (hg : ∀ (n : ℕ) a, a ∈ K → q (f (k.dpow n a)) = h.dpow n (q (f a))) :
    k.IsDPMorphism j f := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun a ha => hf a ha),?_⟩
  intro n hn a ha
  apply ext
  · rw [hf _ (k.dpow_mem hn ha)]
    exact j.dpow_mem hn (show f a ∈ RingHom.ker r from hf _ ha)
  · rw [hq.map_dpow (show f a ∈ RingHom.ker r from hf _ ha),hg n a ha]

variable {C : Type} [CommRing C]
def ring (f : A →+* C) (g : R →+* C) : Subring (A × R) where
  carrier := {z | f z.1 = g z.2}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  one_mem' := (map_one _).trans (map_one _).symm
  neg_mem' := by
    intro a ha
    change f (-a.1) = g (-a.2)
    rw [map_neg,map_neg,show f a.1 = g a.2 from ha]
  add_mem' := by
    intro a b ha hb
    change f (a.1+b.1) = g (a.2+b.2)
    rw [map_add,map_add,show f a.1 = g a.2 from ha,show f b.1 = g b.2 from hb]
  mul_mem' := by
    intro a b ha hb
    change f (a.1*b.1) = g (a.2*b.2)
    rw [map_mul,map_mul,show f a.1 = g a.2 from ha,show f b.1 = g b.2 from hb]

variable (f : A →+* C) (g : R →+* C)
def left : ring f g →+* A := (RingHom.fst _ _).comp (ring f g).subtype
def right : ring f g →+* R := (RingHom.snd _ _).comp (ring f g).subtype

theorem ext {a b : ring f g} (h : left f g a = left f g b) (h' : right f g a = right f g b) :
    a = b := Subtype.ext (Prod.ext h h')

theorem mem {a : ring f g} (ha : a ∈ RingHom.ker (left f g)) :
    right f g a ∈ RingHom.ker g := by
  change g (right f g a) = 0
  rw [← show f (left f g a) = g (right f g a) from a.property,
    show left f g a = 0 from ha,map_zero]

theorem exists_dp (h : DividedPowers (RingHom.ker g)) :
    ∃ j : DividedPowers (RingHom.ker (left f g)), j.IsDPMorphism h (right f g) := by
  apply induce _ _ h (ext f g) (fun _ => mem _ _)
  intro b hb
  exact ⟨⟨(0,b),(map_zero f).trans (show g b = 0 from hb).symm⟩,rfl,rfl⟩

def shift (s : R →+* R) (hs : g.comp s = g) : ring f g →+* ring f g :=
  ((left f g).prod (s.comp (right f g))).codRestrict (ring f g) (by
    intro z
    change f (left f g z) = g (s (right f g z))
    rw [← RingHom.comp_apply g s,hs]
    exact z.property)

theorem shift_dp {h : DividedPowers (RingHom.ker g)}
    {j : DividedPowers (RingHom.ker (left f g))} (hj : j.IsDPMorphism h (right f g))
    {s : R →+* R} (hs : g.comp s = g) (hd : h.IsDPMorphism h s) :
    j.IsDPMorphism j (shift f g s hs) := by
  refine into _ _ hj (ext f g) j _ (fun _ ha => ha) ?_
  intro n a ha
  change s (right f g (j.dpow n a)) = h.dpow n (s (right f g a))
  rw [hj.map_dpow ha,hd.map_dpow (mem _ _ ha)]

end Fiber

namespace Conic
open Node.Fiber
variable {A C : Type} [CommRing A] [CommRing C]

def fieldMap (hp : (3:A)=0) : ZMod 3 →+* A :=
  ZMod.castHom (ringChar.dvd (show ((3:ℕ):A) = 0 by norm_num; exact hp)) A

theorem same_base (α β : ℤ_[3] →+* C) (h : (3:C) = 0) (a : ℤ_[3]) : α a = β a := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 a)
  have h' : a = ↑(a.appr 1) + ↑(3:ℕ)*z := by
    rw [pow_one] at hz
    exact sub_eq_iff_eq_add'.mp hz
  rw [h',map_add,map_add,map_mul,map_mul,map_natCast,map_natCast,map_natCast,map_natCast]
  norm_num; rw [h,zero_mul,zero_mul]

-- Pull the test ring back to the actual affine chart. This avoids any
-- assumption that the split base is an open subscheme of the curve.
set_option maxHeartbeats 1400000 in
theorem pull {u v : C} {k : ℕ} (D : LocalData C u v k) (hp : (3:A) = 0)
    (f : A →+* C) (x y : A) (hf : x^2+y^2 = 0) (hx : f x = u) (hy : f y = v) :
    Nonempty (LocalData A x y k) := by
  let g := D.red
  let B := Fiber.ring f g
  let r := left f g
  let q := right f g
  have ext : ∀ {a b : B}, r a = r b → q a = q b → a = b := Fiber.ext f g
  obtain ⟨j,hj⟩ := exists_dp f g D.dp
  let α := (fieldMap hp).comp PadicInt.toZMod
  have hc : (3:C) = 0 := by rw [← map_ofNat f 3,hp,map_zero]
  let base : ℤ_[3] →+* B := (α.prod D.base).codRestrict B
    (fun a => same_base (f.comp α) (g.comp D.base) hc a)
  have hb : (PadicInt.dividedPowers 3).IsDPMorphism j base := by
    refine Fiber.into _ _ hj ext _ _ ?_ ?_
    · intro a ha
      change α a = 0
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul,map_natCast]; norm_num; rw [hp,zero_mul]
    · intro n a ha; exact D.comp.map_dpow ha
  let X : B := ⟨(x,D.x),hx.trans D.rx.symm⟩
  let Y : B := ⟨(y,D.y),hy.trans D.ry.symm⟩
  let d : B := ⟨(0,D.d),(map_zero f).trans (show D.red D.d = 0 from D.hd).symm⟩
  let e : B := ⟨(0,D.e),(map_zero f).trans (show D.red D.e = 0 from D.he).symm⟩
  have hd : d ∈ RingHom.ker r := rfl
  have he : e ∈ RingHom.ker r := rfl
  have hz : X^2+Y^2 ∈ RingHom.ker r := by
    rw [RingHom.mem_ker,map_add,map_pow,map_pow]; exact hf
  let s := shift f g D.s D.sr
  let t := shift f g D.t D.tr
  have hs (a) : q (s a) = D.s (q a) := rfl
  have ht (a) : q (t a) = D.t (q a) := rfl
  refine ⟨⟨CommRingCat.of B,r,?_,?_,j,base,hb,s,t,rfl,rfl,
    shift_dp f g hj D.sr D.sd,shift_dp f g hj D.tr D.td,?_,
    X,Y,d,e,rfl,rfl,?_,?_,?_,?_,hd,he,?_,?_,
    fun m => (D.ker m).comap q.toAddMonoidHom,D.idx,?_,?_,?_,?_⟩⟩
  · intro a
    obtain ⟨b,h⟩ := D.onto (f a)
    exact ⟨⟨(a,b),h.symm⟩,rfl⟩
  · change (3:B)^(2*k+1) = 0
    apply ext
    · rw [map_pow,map_ofNat,hp,zero_pow (by omega),map_zero]
    · rw [map_pow,map_ofNat,D.hp,map_zero]
  · intro a; exact ext rfl (D.st (q a))
  · apply ext
    · rw [map_add,show r d = 0 from hd,add_zero]; rfl
    · rw [map_add]; exact D.sx
  · exact ext rfl D.sy
  · exact ext rfl D.tx
  · apply ext
    · rw [map_add,show r e = 0 from he,add_zero]; rfl
    · rw [map_add]; exact D.ty
  · intro n hn
    apply ext
    · rw [map_zero]; exact j.dpow_mem (by omega) hd
    · rw [hj.map_dpow hd,map_zero]; exact D.hdd n hn
  · intro n hn
    apply ext
    · rw [map_zero]; exact j.dpow_mem (by omega) he
    · rw [hj.map_dpow he,map_zero]; exact D.hee n hn
  · intro m a
    change q (s a-a) ∈ D.ker m
    rw [map_sub,hs]; exact D.ds _ _
  · intro m a
    change q (t a-a) ∈ D.ker m
    rw [map_sub,ht]; exact D.dt _ _
  · intro a; exact D.fin (q a)
  · intro m
    change q ((3:B)^(2*k) * (2 * j.dpow (D.idx m) (X^2+Y^2) * d * e)) ∉ D.ker m
    simp only [map_mul,map_pow,map_ofNat]
    rw [hj.map_dpow hz,map_add,map_pow,map_pow]
    exact D.detects m

end Conic

namespace Lattice
open RealBox Node.Dual IntegralDP Rect

def scale (n : ℕ) : AddSubgroup K where
  carrier := {b | ∃ a ∈ O, b = (3 : K)^n * a}
  zero_mem' := ⟨0,O.zero_mem,(mul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,O.add_mem ha hb,(mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨-a,O.neg_mem ha,(mul_neg _ _).symm⟩

theorem scalar_mem {n : ℕ} {z b : K} (hb : b ∈ O) (hz : z ∈ scale n) :
    b*z ∈ scale n := by
  obtain ⟨a,ha,rfl⟩ := hz
  exact ⟨b*a,O.mul_mem hb ha,by ring⟩

theorem not_mem (m a : ℕ) :
    (3:K)^a * (8*4^m) ∉ scale (a+1) := by
  rintro ⟨z,⟨w,rfl⟩,he⟩
  have hu : IsUnit (3:K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (3:ℚ) ≠ 0 by norm_num)).map (algebraMap ℚ K)
  rw [pow_succ,mul_assoc] at he
  have hw : 8*4^m = (3:W)*w := by
    apply inj
    simpa only [map_mul,map_pow,map_ofNat] using (hu.pow a).mul_right_inj.mp he
  have h8 : (8:W) = emb ℤ_[3] 8 := (map_ofNat _ _).symm
  have h4 : (4:W) = emb ℤ_[3] 4 := (map_ofNat _ _).symm
  have h3 : (3:W) = emb ℤ_[3] 3 := (map_ofNat _ _).symm
  rw [h8,h4,h3,← map_pow,← map_mul] at hw
  have hh : 8 * 4^m = (3:ℤ_[3]) * w.re := by
    have hhw := congrArg QuadraticAlgebra.re hw
    change 8 * 4^m = (emb ℤ_[3] 3 * w).re at hhw
    simpa [emb] using hhw
  have hmod := congrArg (PadicInt.toZMod (p := 3)) hh
  rw [map_mul,map_pow,map_mul,map_ofNat,map_ofNat,map_ofNat] at hmod
  rw [show (4:ZMod 3) = 1 by decide,one_pow,mul_one,show (3:ZMod 3) = 0 by decide,zero_mul] at hmod
  exact (by decide : (8:ZMod 3) ≠ 0) hmod

def idx (k m : ℕ) := 3^(2*k+1)*(m+1)-1
theorem idx_succ (k m : ℕ) : idx k m+1 = 3^(2*k+1)*(m+1) :=
  Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))
theorem idx_ge (k m : ℕ) : m ≤ idx k m := by
  have he : m+1 ≤ 3^(2*k+1)*(m+1) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [← idx_succ] at he
  omega

theorem deriv_mem (k m : ℕ) (a : L) :
    diagonal (idx k m) (D a) ∈ scale (2*k+1) ∧ diagonal (idx k m) (E a) ∈ scale (2*k+1) := by
  have hh : ∀ z, (∃ b ∈ O, z = (↑(idx k m+1):K) * b) → z ∈ scale (2*k+1) := by
    rintro z ⟨b,hb,rfl⟩
    rw [idx_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
    exact ⟨_,O.mul_mem (show (↑(m+1) : K) ∈ O from ⟨_,map_natCast inc (m+1)⟩) hb,rfl⟩
  exact And.imp (hh _) (hh _) (derivative_zero _ _)

def Xdiff : Diff L where
  f := dx
  zero := by
    have h := D_add 0 0
    have e := E_add 0 0
    simp at h e
    simp [dx,h,e]
  one := by simpa [dx] using congrArg₂ (· + ·) (D_c 1) (E_c 1)
  add := by intro a b; simp only [dx,D_add,E_add]; ring
  mul := by intro a b; simp only [dx,D_mul,E_mul]; ring

def Ydiff : Diff L where
  f := dy
  zero := by
    have h := D_add 0 0
    have e := E_add 0 0
    simp at h e
    simp [dy,h,e]
  one := by
    have h := D_c 1
    have e := E_c 1
    rw [map_one] at h e
    simp [dy,h,e]
  add := by intro a b; simp only [dy,D_add,E_add]; ring
  mul := by intro a b; simp only [dy,D_mul,E_mul]; ring

abbrev R := Dual.B L
def I : Ideal R := (J.comap (proj L)).comap (proj (Dual.T L))
def F (k m : ℕ) : R →+ K := (diagonal (idx k m)).comp Dual.coeff
def mask (k m : ℕ) := (scale (2*k+1)).comap (F k m)

theorem hor_mask (k m : ℕ) (a : R) : hor Xdiff a - a ∈ mask k m := by
  change diagonal (idx k m) (Dual.coeff (hor Xdiff a - a)) ∈ scale (2*k+1)
  rw [coeff_hor]
  change diagonal (idx k m) (D a.im.re + E a.im.re) ∈ _
  rw [map_add]
  exact AddSubgroup.add_mem _ (deriv_mem _ _ _).1 (deriv_mem _ _ _).2

theorem ver_mask (k m : ℕ) (a : R) : ver Ydiff a - a ∈ mask k m := by
  change diagonal (idx k m) (Dual.coeff (ver Ydiff a - a)) ∈ scale (2*k+1)
  rw [coeff_ver]
  change diagonal (idx k m) (c (ii _) * (E a.re.im - D a.re.im)) ∈ _
  rw [diag_c,map_sub]
  exact scalar_mem ⟨_,rfl⟩ (AddSubgroup.sub_mem _ (deriv_mem _ _ _).2 (deriv_mem _ _ _).1)

theorem mul_nat {A B : Type} [CommRing A] [CommRing B] (g : A →+ B) (n : ℕ) (z : A) :
    g (↑n * z) = ↑n * g z := by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem mul_num {A B : Type} [CommRing A] [CommRing B] (g : A →+ B) (a m : ℕ) (z : A) :
    g ((↑a)^m * z) = (↑a)^m * g z := by rw [← Nat.cast_pow, mul_nat, Nat.cast_pow]

theorem kill (k m : ℕ) (z : R) : (3:R)^(2*k+1)*z ∈ mask k m := by
  change F k m ((3:R)^(2*k+1)*z) ∈ scale (2*k+1)
  rw [show (3:R) = ↑(3:ℕ) by norm_num,mul_num,Nat.cast_ofNat]
  exact ⟨_,(Dual.coeff z).property (idx k m) (idx k m),rfl⟩

theorem fin (k : ℕ) (z : R) : ∀ᶠ m in Filter.atTop, z ∈ mask k m := by
  filter_upwards [Filter.eventually_gt_atTop (Dual.coeff z).val.natDegree] with m hm
  change diagonal (idx k m) (Dual.coeff z) ∈ scale (2*k+1)
  rw [diag_vanish _ _ (lt_of_lt_of_le hm (idx_ge _ _))]
  exact AddSubgroup.zero_mem _

theorem torsion : IsAddTorsionFree R := by
  let _ := no_torsion
  let _ := Lift.quadratic_torsion (0:L) 0
  exact Lift.quadratic_torsion _ _

def a : R := constant L x
def b : R := constant L y
theorem eq_ab : a^2+b^2 = constant L (4*(u*v)) := by
  rw [a,b,← map_pow,← map_pow,← map_add,xy]

theorem mem_ab : a^2+b^2 ∈ I := by
  rw [eq_ab]; exact J.mul_mem_left _ uv

theorem hmem : h L ∈ I := J.zero_mem
theorem vmem : Dual.v L ∈ I := J.zero_mem
theorem fact3 : (3:R) ∈ I := by
  change proj L (proj (Dual.T L) 3) ∈ J
  rw [map_ofNat,map_ofNat]; exact three

-- The two translations give 8 times 4^m on the diagonal. At level
-- 2k+1 this is still detected after multiplication by 3^(2k).
theorem recognises (dp : DividedPowers I) (k m : ℕ) :
    (3:R)^(2*k) * (2 * dp.dpow (idx k m) (a^2+b^2) * h L * Dual.v L) ∉ mask k m := by
  let _ := torsion
  have hg : Jets (a^2+b^2) (fun n => constant L (4^n * gamma n)) := by
    rw [eq_ab]
    exact jets_map _ (jets_scale 4 gamma_jet)
  have he := IntegralDP.unique (jets_dpow dp mem_ab) hg (idx k m)
  change F k m ((3:R)^(2*k) * (2 * dp.dpow (idx k m) (a^2+b^2) * h L * Dual.v L)) ∉ scale (2*k+1)
  rw [he,show (3:R) = ↑(3:ℕ) by norm_num, mul_num, Nat.cast_ofNat]
  unfold F
  rw [AddMonoidHom.comp_apply,vol,show (8:L) = ↑(8:ℕ) by norm_num,
    mul_nat, show (4:L) = ↑(4:ℕ) by norm_num,mul_num,diag_gamma,mul_one]
  norm_num only [Nat.cast_ofNat]
  exact not_mem _ _

end Lattice

namespace Lattice
open Node.Dual IntegralDP Conic

abbrev target := R ⧸ I
def res : R →+* target := Ideal.Quotient.mk I

theorem target_three : (3:target) = 0 := by
  rw [← map_ofNat res 3]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr fact3

theorem target_eqn : (res a)^2+(res b)^2 = 0 := by
  rw [← map_pow,← map_pow,← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr mem_ab

set_option maxHeartbeats 4800000 in
theorem local_test (k : ℕ) : Nonempty (LocalData target (res a) (res b) k) := by
  let _ := torsion
  obtain ⟨dp⟩ := from_stable I (extension (extension stable_J))
  let α := (constant L).comp base
  have hb := dp_map (PadicInt.dividedPowers 3) dp α (span_three α I fact3)
  have hs (z : R) : hor Xdiff z - z ∈ I := by
    change proj L (proj (Dual.T L) (hor Xdiff z - z)) ∈ J
    rw [map_sub,map_sub]
    change z.re.re - z.re.re ∈ J
    rw [sub_self]; exact J.zero_mem
  have ht (z : R) : ver Ydiff z - z ∈ I := by
    change proj L (proj (Dual.T L) (ver Ydiff z - z)) ∈ J
    rw [map_sub,map_sub]
    change z.re.re - z.re.re ∈ J
    rw [sub_self]; exact J.zero_mem
  have sd := dp_map dp dp (hor Xdiff) (fun z hz => by
    simpa only [sub_add_cancel] using I.add_mem (hs z) hz)
  have td := dp_map dp dp (ver Ydiff) (fun z hz => by
    simpa only [sub_add_cancel] using I.add_mem (ht z) hz)
  exact truncate k dp α hb (hor Xdiff) (ver Ydiff) sd td hs ht
    (hv Xdiff Ydiff commute) a b (h L) (Dual.v L) mem_ab
    (hor_eq Xdiff _ dx_x) (hor_fixed Xdiff _ dx_y) (ver_fixed Ydiff _ dy_x) (ver_eq Ydiff _ dy_y)
    hmem vmem (dp_square dp hmem h_sq) (dp_square dp vmem v_sq)
    (mask k) (idx k) (hor_mask k) (ver_mask k) (kill k) (fin k) (recognises dp k)

end Lattice

namespace Affine
open Polynomial

abbrev F := ZMod 3
abbrev A := QuadraticAlgebra (Polynomial F) (-(Polynomial.X^2)) 0
abbrev j := algebraMap (Polynomial F) A
def x : A := j Polynomial.X
def y : A := QuadraticAlgebra.omega

theorem eqn : x^2+y^2 = 0 := by
  ext <;> simp [x,y,j,pow_two]

theorem three : (3:A) = 0 := by
  let g : F →+* A := j.comp Polynomial.C
  rw [← map_ofNat g 3,show (3:F) = 0 by decide,map_zero]

def ev {R : Type} [CommRing R] (f : F →+* R) (a b : R) (h : a^2+b^2 = 0) :
    A →+* R :=
  Lift.quadMap (Polynomial.eval₂RingHom f a) (-(Polynomial.X^2)) b (by
    rw [map_neg,map_pow,coe_eval₂RingHom,eval₂_X]; linear_combination h)

theorem ev_x {R : Type} [CommRing R] (f : F →+* R) (a b : R) (h : a^2+b^2 = 0) :
    ev f a b h x = a := by
  unfold ev x j; rw [Lift.quadMap_on,coe_eval₂RingHom,eval₂_X]

theorem ev_y {R : Type} [CommRing R] (f : F →+* R) (a b : R) (h : a^2+b^2 = 0) :
    ev f a b h y = b := Lift.quadMap_root _ _ _ _

theorem local_test (k : ℕ) : Nonempty (Conic.LocalData A x y k) := by
  obtain ⟨D⟩ := Lattice.local_test k
  exact Conic.pull D three (ev (Conic.fieldMap Lattice.target_three) _ _ Lattice.target_eqn)
    x y eqn (ev_x _ _ _ _) (ev_y _ _ _ _)

end Affine

namespace Affine
open Polynomial

theorem anisotropic (a b : Polynomial F) (h : a^2 + b^2 = 0) : a = 0 ∧ b = 0 := by
  have hv : ∀ a b : F, a^2 = -b^2 → a = 0 ∧ b = 0 := by decide
  have he := congrArg Polynomial.leadingCoeff (eq_neg_of_add_eq_zero_left h)
  rw [leadingCoeff_pow,leadingCoeff_neg,leadingCoeff_pow] at he
  exact ⟨leadingCoeff_eq_zero.mp (hv _ _ he).1,leadingCoeff_eq_zero.mp (hv _ _ he).2⟩

theorem norm_zero (a : A) (h : QuadraticAlgebra.norm a = 0) : a = 0 := by
  have he : a.re^2 + (Polynomial.X*a.im)^2 = 0 := by
    rw [QuadraticAlgebra.norm_def] at h
    linear_combination h
  obtain ⟨hu,hv⟩ := anisotropic _ _ he
  apply QuadraticAlgebra.ext
  · exact hu
  · exact (mul_eq_zero.mp hv).resolve_left X_ne_zero

theorem domain : IsDomain A := by
  let _ : NoZeroDivisors A := ⟨by
    intro a b hab
    have hh := congrArg QuadraticAlgebra.norm hab
    rw [map_mul,QuadraticAlgebra.norm_zero] at hh
    exact (mul_eq_zero.mp hh).imp (norm_zero _) (norm_zero _)⟩
  exact NoZeroDivisors.to_isDomain _

theorem no_lift {R : Type} [CommRing R] (z : R) (h3 : z^3 = 0) (h2 : z^2 ≠ 0)
    (a b : R) (ha : a-z ∈ Ideal.span {z^2}) (hb : b ∈ Ideal.span {z^2}) :
    a^2 + b^2 ≠ 0 := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [sub_eq_iff_eq_add.mp hc]
  intro hh
  apply h2
  linear_combination hh - (z*c^2 + 2*c + z*d^2)*h3

-- A square-zero lifting problem witnesses the singularity at the origin.
theorem nonsmooth_algebra (f : F →+* A) : ¬ f.Smooth := by
  intro hs
  let _ := f.toAlgebra
  have hs' : Algebra.Smooth F A := (RingHom.smooth_algebraMap).mp hs
  let R := Dual.B F
  let _ := ((Dual.constant F) : F →+* R).toAlgebra
  let z : R := ⟨⟨0,1⟩,⟨1,0⟩⟩
  have h3 : z^3 = 0 := by
    ext <;> rfl
  have h2 : z^2 ≠ 0 := by
    intro h
    have ht := congrArg Dual.coeff h
    change (z^2).im.im = (0:F) at ht
    simp [z,pow_two] at ht
    revert ht; decide
  let I : Ideal R := Ideal.span {z^2}
  have hn : IsNilpotent I := by
    refine ⟨2,?_⟩
    rw [show I = Ideal.span {z^2} from rfl,Ideal.span_singleton_pow,← pow_mul,
      pow_eq_zero_of_le (by decide : 3 ≤ 2*2) h3,Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  let q := Ideal.Quotient.mk I
  have he : (q z)^2+(0 : R ⧸ I)^2 = 0 := by
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let β := algebraMap F (R ⧸ I)
  let g := ev β (q z) 0 he
  let G : A →ₐ[F] R ⧸ I := {
    toRingHom := g
    commutes' := fun a => DFunLike.congr_fun
      (Subsingleton.elim (g.comp (algebraMap F A)) β) a }
  obtain ⟨l,hl⟩ := Algebra.FormallySmooth.exists_lift I hn G
  have hx : q (l x) = q z := (DFunLike.congr_fun hl x).trans (ev_x β _ _ he)
  have hy : q (l y) = 0 := (DFunLike.congr_fun hl y).trans (ev_y β _ _ he)
  apply no_lift z h3 h2 (l x) (l y)
    (Ideal.Quotient.eq_zero_iff_mem.mp (show q (l x-z) = 0 by rw [map_sub,hx,sub_self]))
    (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  rw [← map_pow,← map_pow,← map_add,eqn,map_zero]

abbrev U := Spec (CommRingCat.of A)
abbrev base := Spec (CommRingCat.of F)

theorem nonsmooth (s : U ⟶ base) : ¬ Smooth s := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective s
  exact fun hs => nonsmooth_algebra f.hom (HasRingHomProperty.Spec_iff (P := @Smooth) |>.mp hs)

theorem obstruction {X : Scheme.{0}} (m : U ⟶ X) [IsOpenImmersion m] (s : X ⟶ base) :
    ¬ Smooth s := by
  intro h
  exact nonsmooth (m ≫ s) inferInstance

end Affine
namespace Affine

theorem generates {R : Type} [CommRing R] (f : R →+* A)
    (hx : x ∈ f.range) (hy : y ∈ f.range) : Function.Surjective f := by
  have h (p : Polynomial F) : j p ∈ f.range := by
    induction p using Polynomial.induction_on with
    | C a =>
      have e : (j.comp Polynomial.C) a = ↑a.val := by
        rw [← map_natCast (j.comp Polynomial.C), ZMod.natCast_zmod_val]
      exact ⟨a.val, (map_natCast f _).trans e.symm⟩
    | add a b ha hb =>
      rw [map_add]; exact f.range.add_mem ha hb
    | monomial n a ha =>
      rw [pow_succ Polynomial.X n,← mul_assoc,map_mul]
      exact f.range.mul_mem ha hx
  intro a
  have h' : a = j a.re + j a.im * y := by
    apply QuadraticAlgebra.ext <;> simp [j,y]
  rw [h']
  exact f.range.add_mem (h _) (f.range.mul_mem (h _) hy)

theorem coord_surj (a : Fin 2 → A) (h : a 0 = x) (h' : a 1 = y) :
    Function.Surjective (MvPolynomial.eval₂Hom (Int.castRingHom A) a) := by
  apply generates
  · exact ⟨MvPolynomial.X 0,by simp [h]⟩
  · exact ⟨MvPolynomial.X 1,by simp [h']⟩

end Affine

namespace Closure
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f]

theorem reduced [AlgebraicGeometry.IsReduced X] : AlgebraicGeometry.IsReduced f.image := by
  have hb := Y.isBasis_affineOpens.of_isInducing f.imageι.isEmbedding.isInducing
  refine ⟨fun U => ⟨fun a ha => ?_⟩⟩
  refine f.image.IsSheaf.section_ext fun z hz => ?_
  obtain ⟨_,⟨_,⟨V,hV,rfl⟩,rfl⟩,hzV,hVU⟩ := hb.exists_subset_of_mem_open hz U.isOpen
  let W := f.imageι ⁻¹ᵁ V
  have hl : W ≤ U := hVU
  have hr : _root_.IsReduced Γ(f.image,W) :=
    isReduced_of_injective (f.toImage.app W).hom (f.toImage_app_injective ⟨V,hV⟩)
  refine ⟨W,hl,hzV,?_⟩
  rw [map_zero]
  exact (ha.map (f.image.presheaf.map (homOfLE hl).op).hom).eq_zero

theorem integral [IsIntegral X] : IsIntegral f.image := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  refine ⟨(irreducibleSpace_def _).mpr ?_,reduced f⟩
  have h := (IrreducibleSpace.isIrreducible_univ X).image f.toImage f.toImage.continuous.continuousOn
  rw [Set.image_univ] at h
  rw [Set.top_eq_univ,← f.toImage.denseRange.closure_eq]
  exact h.closure

theorem dense (z : f.image) : f.imageι z ∈ closure (Set.range f) := by
  rw [← f.support_ker]
  exact z.property

theorem home {V : Scheme.{0}} (g : X ⟶ V) [IsClosedImmersion g]
    (e : V ⟶ Y) [IsOpenImmersion e] (eq : g ≫ e = f)
    (z : f.image) (hz : f.imageι z ∈ Set.range e) : z ∈ Set.range f.toImage := by
  obtain ⟨t,ht⟩ := hz
  have he : e ⁻¹' (Set.range f) = Set.range g := by
    ext a
    simp only [Set.mem_preimage,Set.mem_range,← eq,Scheme.Hom.comp_apply]
    exact exists_congr fun b => e.isOpenEmbedding.injective.eq_iff
  have hc : e t ∈ closure (Set.range f) := ht.symm ▸ dense f z
  have h := e.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hc
  rw [he,g.isClosedEmbedding.isClosed_range.closure_eq] at h
  obtain ⟨u,hu⟩ := h
  refine ⟨u,f.imageι.isEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply,f.toImage_imageι]
  exact (congrArg (fun a : X ⟶ Y => a u) eq.symm).trans ((congrArg e hu).trans ht)

end Closure

namespace Plane
open Node.Affine HomogeneousLocalization

abbrev Poly := MvPolynomial (Fin 3) F
abbrev Gr := MvPolynomial.homogeneousSubmodule (Fin 3) F
local instance grading : GradedAlgebra Gr := MvPolynomial.gradedAlgebra
abbrev P := Proj Gr
abbrev Z (i : Fin 3) : Poly := MvPolynomial.X i
theorem deg (i : Fin 3) : Z i ∈ Gr 1 := MvPolynomial.isHomogeneous_X F i
abbrev T (i : Fin 3) := Away Gr (Z i)
abbrev D (i : Fin 3) := Spec (CommRingCat.of (T i))
abbrev e (i : Fin 3) : D i ⟶ P := Proj.awayι Gr (Z i) (deg i) zero_lt_one
def frac (i j : Fin 3) : T i := Away.mk Gr (deg i) 1 (Z j) (by simpa using deg j)

def vec : Fin 3 → A := ![x,y,1]
def φ : Poly →+* A := MvPolynomial.eval₂Hom (j.comp Polynomial.C) vec
theorem φX (i : Fin 3) : φ (Z i) = vec i := by simp [φ,Z]
theorem φ2 : φ (Z 2) = 1 := φX 2
theorem φunit : IsUnit (φ (Z 2)) := φ2.symm ▸ isUnit_one

abbrev L := Localization.Away (Z 2)
def ψ : L →+* A := IsLocalization.Away.lift (Z 2) φunit
def ev : T 2 →+* A := ψ.comp (algebraMap (T 2) L)

theorem ev_mk (n : ℕ) (a : Poly) (ha : a ∈ Gr (n • (1:ℕ))) :
    ev (Away.mk Gr (deg 2) n a ha) = φ a := by
  change ψ (Away.mk Gr (deg 2) n a ha).val = _
  rw [Away.val_mk, Localization.mk_eq_mk']
  have h := congrArg ψ (IsLocalization.mk'_spec L a
    (⟨Z 2 ^ n,by use n⟩ : Submonoid.powers (Z 2)))
  rw [map_mul] at h
  have hh (a : Poly) : ψ (algebraMap Poly L a) = φ a := IsLocalization.Away.lift_eq _ _ _
  rw [hh,hh] at h
  have hh1 : φ ((⟨Z 2 ^ n,by use n⟩ : Submonoid.powers (Z 2)) : Poly) = 1 := by
    change φ (Z 2 ^ n) = 1
    rw [map_pow,φ2,one_pow]
  rw [hh1,mul_one] at h
  exact h

theorem ev_frac (i : Fin 3) : ev (frac 2 i) = vec i := (ev_mk _ _ _).trans (φX i)

theorem onto : Function.Surjective ev :=
  generates ev ⟨frac 2 0,ev_frac 0⟩ ⟨frac 2 1,ev_frac 1⟩

abbrev incl : Affine.U ⟶ D 2 := Spec.map (CommRingCat.ofHom ev)
theorem closed : IsClosedImmersion incl := IsClosedImmersion.spec_of_surjective _ onto

-- Take the projective closure as the scheme-theoretic image of the
-- affine chart in the projective plane.
abbrev imageMap : Affine.U ⟶ P := incl ≫ e 2

theorem qc : QuasiCompact imageMap := by
  apply quasiCompact_of_compactSpace

theorem immersion : IsImmersion imageMap := by
  let _ := closed
  exact IsImmersion.comp incl (e 2)

abbrev Curve := imageMap.image
abbrev embed : Curve ⟶ P := imageMap.imageι
abbrev mainOpen : Affine.U ⟶ Curve := imageMap.toImage

theorem mainOpen_isOpen : IsOpenImmersion mainOpen := by
  let _ := qc
  let _ := immersion
  exact inferInstanceAs (IsOpenImmersion imageMap.toImage)

theorem integral : IsIntegral Curve := by
  let _ := qc
  let _ := Affine.domain
  exact Closure.integral imageMap

theorem cover_main (z : Curve) (h : embed z ∈ Set.range (e 2)) : z ∈ Set.range mainOpen := by
  let _ := qc
  let _ := closed
  exact Closure.home imageMap incl (e 2) rfl z h

abbrev degZero := ↥(Gr 0)
theorem scalar (z : degZero) : ∃ n : ℕ, z = n := by
  have eq0 : Gr 0 = (1 : Submodule F Poly) := MvPolynomial.homogeneousSubmodule_zero (Fin 3)
  have hz : z.val ∈ (1 : Submodule F Poly) := eq0.le z.property
  obtain ⟨a,ha⟩ := Submodule.mem_one.mp hz

  refine ⟨a.val,?_⟩
  apply Subtype.ext
  rw [← ha]
  have eq : (algebraMap F Poly) a = ↑a.val := by
    rw [← map_natCast (algebraMap F Poly),ZMod.natCast_zmod_val]
  exact eq.trans (map_natCast (algebraMap degZero Poly) a.val).symm

theorem adjoin : Algebra.adjoin degZero (Set.range Z) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.C a : Poly) = (↑a.val : Poly) := by
      rw [← map_natCast (MvPolynomial.C : F →+* Poly),ZMod.natCast_zmod_val]
    rw [h]
    exact Subalgebra.natCast_mem _ _
  | add a b ha hb => exact add_mem ha hb
  | mul_X a i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i,rfl⟩)

theorem finite_chart (i : Fin 3) : Algebra.FiniteType degZero (T i) := by
  let _ : Algebra.FiniteType degZero Poly := ⟨⟨Finset.univ.image Z,by simpa using adjoin⟩⟩
  exact Away.finiteType _ _ (deg i)

theorem opens_eq (i : Fin 3) : (e i).opensRange = Proj.basicOpen Gr (Z i) :=
  Proj.opensRange_awayι Gr (Z i) (deg i) zero_lt_one

theorem in_some (p : P) : ∃ i, p ∈ Set.range (e i) := by
  have h : (⨆ i : Fin 3, Proj.basicOpen Gr (Z i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' Gr Z (fun i => ⟨_,deg i⟩) adjoin
  have hm : p ∈ (⨆ i : Fin 3, Proj.basicOpen Gr (Z i)) := h.symm ▸ (show p ∈ (⊤ : P.Opens) from trivial)
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
  refine ⟨i,?_⟩
  change p ∈ (e i).opensRange
  rw [opens_eq]
  exact hi

def quad : Poly := (Z 0)^2+(Z 1)^2
theorem deg_quad : quad ∈ Gr 2 := by
  exact (Gr 2).add_mem (MvPolynomial.isHomogeneous_X_pow _ _) (MvPolynomial.isHomogeneous_X_pow _ _)

theorem ev_quad : ev (Away.isLocalizationElem (deg 2) deg_quad) = 0 := by
  rw [Away.isLocalizationElem,ev_mk,pow_one,quad,map_add,map_pow,map_pow,φX,φX]
  exact Affine.eqn

theorem avoids (z : Affine.U) : imageMap z ∉ Proj.basicOpen Gr quad := by
  intro hz
  change incl z ∈ (e 2 ⁻¹ᵁ Proj.basicOpen Gr quad) at hz
  rw [e,Proj.awayι_preimage_basicOpen Gr (deg 2) zero_lt_one deg_quad (by decide)] at hz
  change ev (Away.isLocalizationElem (deg 2) deg_quad) ∉ z.asIdeal at hz
  exact hz (ev_quad.symm ▸ z.asIdeal.zero_mem)

theorem on_curve (z : Curve) : quad ∈ (embed z).asHomogeneousIdeal := by
  let _ := qc
  have h : Set.range imageMap ⊆ (↑(Proj.basicOpen Gr quad) : Set P)ᶜ := by
    rintro _ ⟨a,rfl⟩
    exact avoids a
  have hm := closure_minimal h (Proj.basicOpen Gr quad).isOpen.isClosed_compl
    (Closure.dense imageMap z)
  exact not_not.mp hm

theorem cover (z : Curve) : z ∈ Set.range mainOpen ∨ embed z ∈ Set.range (e 0) := by
  by_cases h : embed z ∈ Set.range (e 0)
  · exact Or.inr h
  left
  apply cover_main
  have h0 : Z 0 ∈ (embed z).asHomogeneousIdeal := by
    change embed z ∉ (e 0).opensRange at h
    rw [opens_eq,Proj.mem_basicOpen] at h
    exact not_not.mp h
  obtain ⟨i,hi⟩ := in_some (embed z)
  fin_cases i
  · exact (h hi).elim
  · change embed z ∈ (e 1).opensRange at hi
    rw [opens_eq,← Proj.basicOpen_pow Gr (Z 1) 2 (by decide),
      Proj.mem_basicOpen] at hi
    exfalso
    apply hi
    have he : (Z 1)^2 = quad - (Z 0)^2 := by unfold quad; ring
    rw [he]
    exact (embed z).asHomogeneousIdeal.toIdeal.sub_mem (on_curve z)
      ((embed z).asHomogeneousIdeal.toIdeal.pow_mem_of_mem h0 2 (by decide))
  · exact hi

end Plane

namespace Cover
open Node.Affine

def coords {B : Type} {n : ℕ} (a b : B) (z : Fin n → B) : Fin (n+2) → B :=
  Fin.cons a (Fin.cons b z)

theorem fst {B : Type} {n : ℕ} (a b : B) (z : Fin n → B) : coords a b z 0 = a := rfl
theorem snd {B : Type} {n : ℕ} (a b : B) (z : Fin n → B) :
    coords a b z (Fin.succ 0) = b := by simp [coords]

theorem present {S B : Type} [CommRing S] [CommRing B]
    (hs : ∀ a : S, ∃ n : ℕ, a = n) {n : ℕ}
    (f : MvPolynomial (Fin n) S →+* B) (hf : Function.Surjective f) (a b : B) :
    Function.Surjective (MvPolynomial.eval₂Hom (Int.castRingHom B)
      (coords a b (fun i => f (MvPolynomial.X i)))) := by
  let h := MvPolynomial.eval₂Hom (Int.castRingHom B)
    (coords a b (fun i => f (MvPolynomial.X i)))
  intro v
  obtain ⟨p,rfl⟩ := hf v
  change f p ∈ h.range
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨m,rfl⟩ := hs c
    rw [map_natCast,map_natCast]
    exact ⟨m,map_natCast _ _⟩
  | add p r hp hr => rw [map_add]; exact h.range.add_mem hp hr
  | mul_X p i hp =>
    rw [map_mul]
    exact h.range.mul_mem hp ⟨MvPolynomial.X i.succ.succ,by simp [h,coords]⟩

set_option maxHeartbeats 1200000 in
theorem disprove {X : Scheme.{0}} (s : X ⟶ Affine.base)
    (hi : IsIntegral X) (hp : ProjectiveOver F s)
    (m : Affine.U ⟶ X) (hm : IsOpenImmersion m)
    (B : CommRingCat.{0}) (l : Spec B ⟶ X) (hl : IsOpenImmersion l)
    (hc : ∀ z : X, z ∈ Set.range m ∨ z ∈ Set.range l)
    (a b : B) {n : ℕ} (z : Fin n → B)
    (hz : Function.Surjective (MvPolynomial.eval₂Hom (Int.castRingHom B) (coords a b z)))
    (ho : ∀ (R : CommRingCat.{0}) (f : A →+* R) (g : B →+* R),
      Spec.map (CommRingCat.ofHom f) ≫ m = Spec.map (CommRingCat.ofHom g) ≫ l →
      f x * g a = 1 ∧ g b * f x = f y) :
    ¬ (type_of% @OMA.S_mo_496035.main) := by
  let rings : Fin 2 → CommRingCat.{0} := ![CommRingCat.of A,B]
  let maps : ∀ i, Spec (rings i) ⟶ X := Fin.cases m (Fin.cases l (fun i => Fin.elim0 i))
  let cs : ∀ i, Fin (n+2) → rings i :=
    Fin.cases (coords x y (fun _ => 0)) (Fin.cases (coords a b z) (fun i => Fin.elim0 i))
  have op : ∀ i, IsOpenImmersion (maps i) := by
    intro i
    fin_cases i
    · exact hm
    · exact hl
  have all : ∀ t : X, ∃ i, t ∈ Set.range (maps i) := by
    intro t
    exact (hc t).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  have gen : ∀ i, Function.Surjective (MvPolynomial.eval₂Hom (Int.castRingHom (rings i)) (cs i)) := by
    intro i
    fin_cases i
    · change Function.Surjective (MvPolynomial.eval₂Hom (Int.castRingHom A)
        (coords x y (fun _ : Fin n => 0)))
      apply Affine.generates
      · exact ⟨MvPolynomial.X 0,by simp [coords]⟩
      · exact ⟨MvPolynomial.X (Fin.succ 0),by simp [coords]⟩
    · exact hz
  let C : Coordinates X := ⟨2,n+2,rings,maps,op,all,cs,gen⟩
  have hb : cs 0 (Fin.succ 0) = y := snd x y (fun _ : Fin n => 0)
  have h₀ : cs 0 0 = x := rfl
  have eq : (cs 0 0)^2+(cs 0 (Fin.succ 0))^2 = 0 := by
    rw [h₀,hb]; exact Affine.eqn
  let J : Conic.Charts C := {
    home := 0
    a := 0
    b := Fin.succ 0
    eqn := eq
    overlap := by
      intro i hi R f g h
      change Fin 2 at i
      have he : i = 1 := by
        change i ≠ 0 at hi
        omega
      subst i
      change f (cs 0 0) * g (cs 1 0) = 1 ∧ g (cs 1 (Fin.succ 0)) * f (cs 0 0) = f (cs 0 (Fin.succ 0))
      have h₁ : cs 1 0 = a := rfl
      have h₂ : cs 1 (Fin.succ 0) = b := snd a b z
      rw [h₀,h₁,h₂,hb]
      exact ho R f g h }
  apply Node.refute s hi hp (Affine.obstruction m s) J.frame
  intro k
  have ht : Nonempty (Conic.LocalData (rings 0) (cs 0 0) (cs 0 (Fin.succ 0)) k) := by
    rw [h₀,hb]
    exact Affine.local_test k
  exact Conic.exists_probe J (Fin.succ_ne_zero (0 : Fin (n+1))).symm ht.some

end Cover

namespace Plane
open CategoryTheory.Limits HomogeneousLocalization
open Node.Affine
local instance grading2 : GradedAlgebra Gr := MvPolynomial.gradedAlgebra

abbrev Inter := Away Gr (Z 2 * Z 0)
def first : T 2 →+* Inter := awayMap Gr (deg 0) rfl
def second : T 0 →+* Inter := awayMap Gr (deg 2) (mul_comm _ _)

set_option maxHeartbeats 800000 in
theorem reciprocal : first (frac 2 0) * second (frac 0 2) = 1 := by
  apply HomogeneousLocalization.val_injective _
  simp only [val_mul,val_one,first,second,frac,awayMap_mk,Away.val_mk,Localization.mk_mul]
  rw [← Localization.mk_one,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,mul_one]
  ring

set_option maxHeartbeats 800000 in
theorem slope : second (frac 0 1) * first (frac 2 0) = first (frac 2 1) := by
  apply HomogeneousLocalization.val_injective _
  simp only [val_mul,first,second,frac,awayMap_mk,Away.val_mk,Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul]
  ring

-- The pullback of the two standard projective opens is the basic open
-- of the product. Check the transition functions on its coordinate ring.
set_option maxHeartbeats 1600000 in
theorem common (R : CommRingCat.{0}) (f : T 2 →+* R) (g : T 0 →+* R)
    (h : Spec.map (CommRingCat.ofHom f) ≫ e 2 = Spec.map (CommRingCat.ofHom g) ≫ e 0) :
    f (frac 2 0) * g (frac 0 2) = 1 ∧ g (frac 0 1) * f (frac 2 0) = f (frac 2 1) := by
  let l := pullback.lift (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g)) h
  let t := Proj.pullbackAwayιIso Gr (deg 2) zero_lt_one (deg 0) zero_lt_one rfl
  let w : CommRingCat.of Inter ⟶ R := Spec.preimage (l ≫ t.hom)
  have h₁ : t.hom ≫ Spec.map (CommRingCat.ofHom first) = pullback.fst (e 2) (e 0) :=
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left Gr (deg 2) zero_lt_one (deg 0) zero_lt_one rfl
  have h₂ : t.hom ≫ Spec.map (CommRingCat.ofHom second) = pullback.snd (e 2) (e 0) :=
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right Gr (deg 2) zero_lt_one (deg 0) zero_lt_one rfl
  have h₃ : CommRingCat.ofHom first ≫ w = CommRingCat.ofHom f := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map w = l ≫ t.hom from Spec.map_preimage _,Category.assoc,h₁]
    exact pullback.lift_fst _ _ _
  have h₄ : CommRingCat.ofHom second ≫ w = CommRingCat.ofHom g := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map w = l ≫ t.hom from Spec.map_preimage _,Category.assoc,h₂]
    exact pullback.lift_snd _ _ _
  have hf (a) : w.hom (first a) = f a := congrArg (fun u => u.hom a) h₃
  have hg (a) : w.hom (second a) = g a := congrArg (fun u => u.hom a) h₄
  constructor
  · rw [← hf,← hg,← map_mul,reciprocal,map_one]
  · rw [← hg,← hf,← hf,← map_mul,slope]

set_option maxHeartbeats 1400000 in
theorem overlap (B : CommRingCat.{0}) (π : T 0 →+* B) (l : Spec B ⟶ Curve)
    (hl : l ≫ embed = Spec.map (CommRingCat.ofHom π) ≫ e 0)
    (R : CommRingCat.{0}) (f : A →+* R) (g : B →+* R)
    (h : Spec.map (CommRingCat.ofHom f) ≫ mainOpen = Spec.map (CommRingCat.ofHom g) ≫ l) :
    f x * g (π (frac 0 2)) = 1 ∧ g (π (frac 0 1)) * f x = f y := by
  have hc := congrArg (fun m => m ≫ embed) h
  have he : mainOpen ≫ embed = Spec.map (CommRingCat.ofHom ev) ≫ e 2 := imageMap.toImage_imageι
  rw [Category.assoc,Category.assoc,hl,he,← Category.assoc,← Category.assoc,
    ← Spec.map_comp,← Spec.map_comp] at hc

  have hh := common R (f.comp ev) (g.comp π) hc
  simp only [RingHom.comp_apply,ev_frac] at hh
  exact hh

theorem infinity : ∃ (I : Ideal (T 0)) (l : Spec (CommRingCat.of (T 0 ⧸ I)) ⟶ Curve),
    IsOpenImmersion l ∧
    l ≫ embed = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ e 0 ∧
    ∀ z : Curve, z ∈ Set.range mainOpen ∨ z ∈ Set.range l := by
  let u := pullback.fst embed (e 0)
  let v := pullback.snd embed (e 0)
  obtain ⟨I,w,hw⟩ := (IsClosedImmersion.Spec_iff (f := v)).mp (by infer_instance)
  refine ⟨I,w.inv ≫ u,by infer_instance,?_,?_⟩
  · have he : u ≫ embed = v ≫ e 0 := pullback.condition
    rw [Category.assoc,he,hw,← Category.assoc, Iso.inv_hom_id_assoc]
  · intro z
    rcases cover z with h|h
    · exact Or.inl h
    right
    have hz : z ∈ Set.range u := by
      rw [show Set.range u = embed ⁻¹' Set.range (e 0) from Scheme.Pullback.range_fst _ _]
      exact h
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,rfl⟩ := w.inv.homeomorph.surjective a
    exact ⟨b,ha⟩

set_option maxHeartbeats 1800000 in
theorem counterexample : ¬ (type_of% @OMA.S_mo_496035.main) := by
  obtain ⟨I,l,hl,hπ,hc⟩ := infinity
  let B := CommRingCat.of (T 0 ⧸ I)
  let π := Ideal.Quotient.mk I
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (finite_chart 0)
  let g := π.comp f.toRingHom
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  let s := embed ≫ projection F 2
  have hp : ProjectiveOver F s := ⟨2,embed,by infer_instance,rfl⟩
  exact Cover.disprove s integral hp mainOpen mainOpen_isOpen B l hl hc
    (π (frac 0 2)) (π (frac 0 1)) (fun i => g (MvPolynomial.X i))
    (Cover.present scalar g hg _ _) (overlap B π l hπ)

end Plane
end Node

open OMA.S_mo_496035 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496035.main) := by
  exact Node.Plane.counterexample
