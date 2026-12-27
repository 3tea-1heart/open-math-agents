import OMAReductions.R_Green16_zhao_question_R2
import Mathlib

/-!
# Avoiding five-point collisions on the cubic moment curve

Credit: @mjkang-estrella.

Yufei Zhao's question in Ben Green's Problem 16, p. 11
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/16.lean

Finite-field reduction and separation into five and six points by Junyu Qian
(@Wineondili) https://github.com/lefttosolve2/open-math-agents/pull/191082
https://lefttosolve.com/p/Green16.zhao_question.R2.H1
The construction adapts Behrend's sphere method
https://doi.org/10.1073/pnas.32.12.331

Translate the repeated point to zero. The four remaining displacements
x_i have weights a_i in {±1,±2,±3}. The first three weighted moments vanish.
Their total weight W is nonzero by cubic interpolation. Fix t = x_1.
Eliminating two variables gives a sextic constraint for each r_i = t/x_i,
with a uniformly bounded set of possible roots. More importantly,

    ∑ (W - a_i) r_i = 0.

To see this, multiply the three moment equations by the coefficients of
X³ - e₁X² + e₂X, using the elementary symmetric functions of the x_i.

For every candidate r, pigeonhole simultaneously on coarse digits of r*x,
then subtract the digits at a common anchor. This yields short signed digit
vectors F_r(x). Pigeonhole again so each r has a fixed squared norm.
In a collision the four vector differences F_{r_i}(o + x_i) - F_{r_i}(o)
all agree, since they encode the same t without carries. Call them D.
The above linear relation also lifts without carries to the four vectors
F_{r_i}(o). Taking its inner product with D gives 3 W ‖D‖² = 0 by the
equal norms, contradicting t ≠ 0. Increasing the dimension sufficiently
slowly gives cardinality p^(1-o(1)).

The six-point case is separate.
-/
open Polynomial Finset Filter Topology
namespace FivePoint

private def weight (i : Fin 6) : ℤ := ![1,2,3,-1,-2,-3] i

private lemma wt_small : ∀ i, -3 ≤ weight i ∧ weight i ≤ 3 ∧ weight i ≠ 0 := by
  decide

private def resultant {R : Type} [CommRing R] (c d u v w : R) : R :=
  u^6 - 3*(c+d)*v*u^4 + 4*c*d*w*u^3 +
    3*(c^2+c*d+d^2)*v^2*u^2 - 6*c*d*(c+d)*w*v*u -
    (c-d)^2*(c+d)*v^3 + c*d*(c+d)^2*w^2

private def eqn {R : Type} [CommRing R] (a b c d t : R) : R :=
  resultant c d (-(a+b*t)) (-(a+b*t^2)) (-(a+b*t^3))

set_option maxHeartbeats 1500000 in
private lemma elim {R : Type} [CommRing R] (c d x y : R) :
    resultant c d (c*x+d*y) (c*x^2+d*y^2) (c*x^3+d*y^3) = 0 := by
  unfold resultant
  ring

set_option maxHeartbeats 2000000 in
private lemma test : ∀ i j k l, let a := weight i; let b := weight j
    let c := weight k; let d := weight l
    a + b + c + d ≠ 0 → eqn a b c d 5 ≠ 0 ∧ (eqn a b c d 5).natAbs < 10^9 := by
  decide +kernel

private noncomputable def equation (p : ℕ) (i j k l : Fin 6) : (ZMod p)[X] :=
  eqn (C (weight i : ZMod p)) (C (weight j : ZMod p)) (C (weight k : ZMod p))
    (C (weight l : ZMod p)) X

private lemma deg (p : ℕ) (i j k l : Fin 6) :
    (equation p i j k l).natDegree ≤ 6 := by
  unfold equation eqn resultant
  compute_degree!

private lemma evaluate (p : ℕ) (i j k l : Fin 6) (t : ZMod p) :
    (equation p i j k l).eval t = eqn (weight i : ZMod p) (weight j) (weight k) (weight l) t := by
  simp [equation, eqn, resultant]

private lemma nonzero {p : ℕ} [Fact p.Prime] (hp : 10^9 ≤ p) (i j k l : Fin 6)
    (h : weight i + weight j + weight k + weight l ≠ 0) :
    equation p i j k l ≠ 0 := by
  intro he
  have hv := evaluate p i j k l 5
  rw [he, eval_zero] at hv
  have hzero : (↑(eqn (weight i) (weight j) (weight k) (weight l) 5) : ZMod p) = 0 := by
    simp only [eqn, resultant] at hv ⊢
    push_cast
    convert hv.symm using 1
    ring
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hzero
  have hab := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hab
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (test i j k l h).1) hab
  exact (not_le.mpr ((test i j k l h).2.trans_le hp)) hl


private noncomputable def candidates (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  insert 1 (univ.biUnion fun i => univ.biUnion fun j => univ.biUnion fun k =>
    univ.biUnion fun l => (equation p i j k l).roots.toFinset)

private lemma six {p : ℕ} (f : Fin 6 → Finset (ZMod p)) (n : ℕ)
    (h : ∀ i, (f i).card ≤ n) : (univ.biUnion f).card ≤ 6*n := by
  exact card_biUnion_le.trans ((sum_le_sum fun i _ => h i).trans (by simp))

private def cap : ℕ := 7777

private lemma cardC {p : ℕ} [Fact p.Prime] : (candidates p).card ≤ cap := by
  change _ ≤ 7777
  apply (card_insert_le ..).trans
  refine Nat.add_le_add_right (six _ 1296 fun i => six _ 216 fun j =>
    six _ 36 fun k => six _ 6 fun l => ?_) _
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg ..))

private lemma ratio {p : ℕ} [Fact p.Prime] (hp : 10^9 ≤ p)
    (i j k l : Fin 6) (hs : weight i + weight j + weight k + weight l ≠ 0)
    (x y z w : ZMod p) (hx : x ≠ 0)
    (hm : ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      (weight i : ZMod p)*x^n + weight j*y^n + weight k*z^n + weight l*w^n = 0) :
    y/x ∈ candidates p := by
  refine mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
    ⟨j,mem_univ _,mem_biUnion.mpr ⟨k,mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,?_⟩⟩⟩⟩)
  rw [Multiset.mem_toFinset, mem_roots (nonzero hp i j k l hs), IsRoot, evaluate]
  have h (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 3) :
      -((weight i : ZMod p) + weight j*(y/x)^n) = weight k*(z/x)^n + weight l*(w/x)^n := by
    simp only [div_pow]
    field_simp
    linear_combination -(hm n h₁ h₂)
  have h1 := h 1 le_rfl (by decide)
  simp only [pow_one] at h1
  unfold eqn
  rw [h1, h 2 (by decide) (by decide), h 3 (by decide) le_rfl]
  exact elim ..

private def Avoid {p : ℕ} (A : Finset (ZMod p)) : Prop :=
  ∀ v : Fin 6 → ZMod p, (∀ i, v i ∈ A) → (univ.image v).card = 5 →
    ¬ (∀ P : (ZMod p)[X], P.natDegree ≤ 3 →
      P.eval (v 0) + 2 * P.eval (v 1) + 3 * P.eval (v 2) =
      P.eval (v 3) + 2 * P.eval (v 4) + 3 * P.eval (v 5))

private def Protected {p : ℕ} [Fact p.Prime] (A R : Finset (ZMod p)) : Prop :=
  ∀ o ∈ A, ∀ t : ZMod p, t ≠ 0 →
    ∀ a b c d : ℤ, -9 ≤ a → a ≤ 9 → -9 ≤ b → b ≤ 9 →
      -9 ≤ c → c ≤ 9 → -9 ≤ d → d ≤ 9 → a+b+c+d ≠ 0 →
    ∀ r s u v : ZMod p, (a : ZMod p)*r + b*s + c*u + d*v = 0 →
      (r ∈ R ∧ ∃ x ∈ A, r * (x - o) = t) →
      (s ∈ R ∧ ∃ x ∈ A, s * (x - o) = t) →
      (u ∈ R ∧ ∃ x ∈ A, u * (x - o) = t) →
      (v ∈ R ∧ ∃ x ∈ A, v * (x - o) = t) → False

private lemma scale_relation {F : Type} [Field F] (a b c d x y z w : F)
    (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → a*x^n+b*y^n+c*z^n+d*w^n = 0) :
    (b+c+d) * 1 + (a+c+d) * (x/y) + (a+b+d) * (x/z) + (a+b+c) * (x/w) = 0 := by
  field_simp
  linear_combination h 3 (by decide) (by decide) -
    (x+y+z+w) * h 2 (by decide) (by decide) +
    (x*y+x*z+x*w+y*z+y*w+z*w) * h 1 (by decide) (by decide)

private lemma many {p : ℕ} [Fact p.Prime] (hp : 10^9 ≤ p) (i : Fin 6) :
    (weight i : ZMod p) ≠ 0 := by
  intro hz
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz)
  rw [Int.natAbs_natCast] at hd
  obtain ⟨h₁,h₂,h₃⟩ := wt_small i
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h₃) hd
  omega

set_option maxHeartbeats 900000 in
private lemma use_four {p : ℕ} [Fact p.Prime] (hp : 10^9 ≤ p)
    {A : Finset (ZMod p)} (ha : Protected A (candidates p)) (o x y z w : ZMod p)
    (ho : o ∈ A) (h₁ : x ∈ A) (h₂ : y ∈ A) (h₃ : z ∈ A) (h₄ : w ∈ A)
    (hd : [o,x,y,z,w].Nodup)
    (i j k l : Fin 6)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → (weight i : ZMod p)*(x-o)^n+
      weight j*(y-o)^n+weight k*(z-o)^n+weight l*(w-o)^n = 0) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  have hx := sub_ne_zero.mpr (Ne.symm hd.1.1)
  have hy := sub_ne_zero.mpr (Ne.symm hd.1.2.1)
  have hz := sub_ne_zero.mpr (Ne.symm hd.1.2.2.1)
  have hw := sub_ne_zero.mpr (Ne.symm hd.1.2.2.2)
  have hs : weight i + weight j + weight k + weight l ≠ 0 := by
    intro h0
    have hzero : (weight i : ZMod p) + weight j + weight k + weight l = 0 := by
      simpa only [Int.cast_add, Int.cast_zero] using congrArg (fun a : ℤ => (a : ZMod p)) h0
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (many hp i)
      (sub_ne_zero.mpr hd.2.1.1)) (sub_ne_zero.mpr hd.2.1.2.1)) (sub_ne_zero.mpr hd.2.1.2.2)
    linear_combination h 3 (by decide) (by decide) -
      (y+z+w-3*o)*h 2 (by decide) (by decide) +
      ((y-o)*(z-o)+(y-o)*(w-o)+(z-o)*(w-o))*h 1 (by decide) (by decide) -
      (y-o)*(z-o)*(w-o)*hzero
  have ra := wt_small i
  have rb := wt_small j
  have rc := wt_small k
  have rd := wt_small l
  refine ha o ho (x-o) hx (weight j+weight k+weight l) (weight i+weight k+weight l)
    (weight i+weight j+weight l) (weight i+weight j+weight k)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) 1 ((x-o)/(y-o)) ((x-o)/(z-o)) ((x-o)/(w-o)) ?_
    ⟨mem_insert_self .., x, h₁, one_mul _⟩ ⟨?_,y,h₂,div_mul_cancel₀ _ hy⟩
    ⟨?_,z,h₃,div_mul_cancel₀ _ hz⟩ ⟨?_,w,h₄,div_mul_cancel₀ _ hw⟩
  · push_cast
    exact scale_relation _ _ _ _ _ _ _ _ hy hz hw h
  · apply ratio hp j i k l (by omega) _ _ (z-o) (w-o) hy
    intro n a b
    rw [add_comm ((weight j : ZMod p) * _)]
    exact h n a b
  · apply ratio hp k i j l (by omega) _ _ (y-o) (w-o) hz
    intro n a b
    linear_combination h n a b
  · apply ratio hp l i j k (by omega) _ _ (y-o) (z-o) hw
    intro n a b
    linear_combination h n a b

private lemma arrange {p : ℕ} (v : Fin 6 → ZMod p) (hc : (univ.image v).card = 5) :
    ∃ σ : Equiv.Perm (Fin 6), v (σ 0) = v (σ 1) ∧
      [v (σ 0),v (σ 2),v (σ 3),v (σ 4),v (σ 5)].Nodup := by
  obtain ⟨a,_,b,_,hab,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := univ) (t := univ.image v) (f := v) (by simp [hc]) (fun i hi => mem_image_of_mem v hi)
  let τ := Equiv.swap (0 : Fin 6) a
  let c := τ.symm b
  have hc0 : c ≠ 0 := by
    intro h
    have ht : τ c = b := τ.apply_symm_apply b
    rw [h] at ht
    exact hab ((Equiv.swap_apply_left _ _).symm.trans ht)
  let σ := (Equiv.swap (1 : Fin 6) c).trans τ
  have hs : v (σ 0) = v (σ 1) := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 6) ≠ 1 by decide) hc0.symm]
    exact (congrArg v (Equiv.swap_apply_left (0 : Fin 6) a)).trans
      (he.trans (congrArg v (τ.apply_symm_apply b)).symm)
  refine ⟨σ,hs,?_⟩
  let L := [v (σ 0),v (σ 2),v (σ 3),v (σ 4),v (σ 5)]
  have hL : univ.image v ⊆ L.toFinset := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j <;> simp [L, ← hs]
  apply List.dedup_eq_self.mp
  apply (List.dedup_sublist L).eq_of_length
  apply le_antisymm (List.dedup_sublist L).length_le
  have := Finset.card_le_card hL
  rw [hc] at this
  exact this

private lemma of_protected {p : ℕ} [Fact p.Prime] (hp : 10^9 ≤ p)
    {A : Finset (ZMod p)} (ha : Protected A (candidates p)) : Avoid A := by
  intro v hv hc hm
  obtain ⟨σ, hs, hd⟩ := arrange v hc
  refine use_four hp ha _ _ _ _ _ (hv _) (hv _) (hv _) (hv _) (hv _) hd
    (σ 2) (σ 3) (σ 4) (σ 5) ?_
  intro n hn hn'
  let P := (X - C (v (σ 0))) ^ n
  have he : ∑ i, (weight i : ZMod p) * P.eval (v i) = 0 := by
    have hu := hm P (by simp [P, natDegree_pow, hn'])
    simp [Fin.sum_univ_succ, weight]
    linear_combination hu
  rw [← Equiv.sum_comp σ] at he
  simp [Fin.sum_univ_succ, P, ← hs, zero_pow (by omega : n ≠ 0)] at he
  simpa only [add_assoc] using he

private abbrev Vec (d : ℕ) := Fin d → ℤ

private def pack {d : ℕ} (B : ℕ) (f : Vec d) : ℤ :=
  ∑ i, f i * (B : ℤ) ^ i.val

private lemma pack_succ {d : ℕ} (B : ℕ) (f : Vec (d+1)) :
    pack B f = f 0 + B * pack B (fun i : Fin d => f i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  ring

private def digit {d : ℕ} (B n : ℕ) (i : Fin d) := n / B^i.val % B

private lemma expansion {d : ℕ} (B n : ℕ) :
    pack B (fun i : Fin d => (digit B n i : ℤ)) + (B : ℤ)^d * (n / B^d : ℕ) = (n : ℤ) := by
  induction d generalizing n with
  | zero => simp [pack]
  | succ d ih =>
    rw [pack_succ]
    have h : ∀ i : Fin d, digit B n i.succ = digit B (n/B) i := by
      intro i
      simp only [digit, Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ']
    simp only [h, show digit B n (0 : Fin (d+1)) = n%B by simp [digit]]
    rw [pow_succ' B, ← Nat.div_div_eq_div_mul]
    have he : (↑(n%B) : ℤ) + B * (n/B : ℕ) = n := by exact_mod_cast Nat.mod_add_div n B
    rw [pow_succ' (B : ℤ)]
    linear_combination he + (B : ℤ) * ih (n/B)

private lemma small {d B : ℕ} (f : Vec d) (hf : ∀ i, |f i| < (B : ℤ)) :
    |pack B f| < (B : ℤ)^d := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    have h := ih (fun i : Fin d => f i.succ) (fun i => hf i.succ)
    rw [pack_succ, pow_succ']
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, Int.abs_natCast]
    have hl := hf 0
    nlinarith [mul_le_mul_of_nonneg_left (show |pack B (fun i : Fin d => f i.succ)| + 1 ≤
      (B : ℤ)^d by omega) (Int.natCast_nonneg B)]

private lemma vanish {d B : ℕ} (hB : 0 < B) (f : Vec d) (hf : ∀ i, |f i| < (B : ℤ))
    (he : pack B f = 0) : ∀ i, f i = 0 := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    rw [pack_succ] at he
    have hd : (B : ℤ) ∣ f 0 := ⟨-pack B (fun i : Fin d => f i.succ), by linarith⟩
    have h0 : f 0 = 0 := by
      by_contra hn
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)
      have h := abs_lt.mp (hf 0)
      omega
    rw [h0, zero_add] at he
    exact Fin.cases h0 (ih _ (fun i => hf i.succ)
      ((mul_eq_zero.mp he).resolve_left (by positivity)))

private lemma strict {d B p : ℕ} (hB : 0 < B) (hp : B^d ≤ p) (f : Vec d)
    (hf : ∀ i, |f i| < (B : ℤ)) (he : (pack B f : ZMod p) = 0) :
    ∀ i, f i = 0 := by
  apply vanish hB f hf
  by_contra hn
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have h := small f hf
  rw [← Nat.cast_pow] at h
  rw [abs_lt] at h
  omega

private lemma sub_pack {d B : ℕ} (f g : Vec d) : pack B (fun i => f i - g i) =
    pack B f - pack B g := by
  simp [pack, sub_mul, sum_sub_distrib]

private lemma lin_pack {d B : ℕ} (a b c e : ℤ) (f g h l : Vec d) :
    pack B (fun i => a*f i+b*g i+c*h i+e*l i) =
    a*pack B f+b*pack B g+c*pack B h+e*pack B l := by
  simp [pack, add_mul, sum_add_distrib, mul_sum, mul_assoc]


private def sq {d : ℕ} (f : Vec d) := ∑ i, f i ^ 2

private lemma positive_sq {d : ℕ} (f : Vec d) : 0 ≤ sq f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma ident {d : ℕ} (f g : Vec d) (h : sq f = sq g) :
    (∑ i, (2 * g i) * (f i - g i)) + sq (fun i => f i - g i) = 0 := by
  unfold sq at *
  rw [← sum_add_distrib, ← sub_eq_zero.mpr h, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma weighted {d : ℕ} (f g h l D : Vec d) (a b c e : ℤ)
    (hab : a+b+c+e ≠ 0) (hz : ∀ i, a*f i + b*g i + c*h i + e*l i = 0)
    (hf : (∑ i, 2*f i*D i) + sq D = 0)
    (hg : (∑ i, 2*g i*D i) + sq D = 0)
    (hh : (∑ i, 2*h i*D i) + sq D = 0)
    (hl : (∑ i, 2*l i*D i) + sq D = 0) : ∀ i, D i = 0 := by
  have hs : a*(∑ i, 2*f i*D i) + b*(∑ i, 2*g i*D i) + c*(∑ i, 2*h i*D i) +
      e*(∑ i, 2*l i*D i) = 0 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by linear_combination 2 * D i * hz i
  have he : (a+b+c+e) * sq D = 0 := by
    linear_combination a*hf+b*hg+c*hh+e*hl-hs
  have hsq := (mul_eq_zero.mp he).resolve_left hab
  intro i
  have heq := (sum_eq_zero_iff_of_nonneg (fun i _ => _root_.sq_nonneg (D i))).mp hsq i (mem_univ i)
  exact sq_eq_zero_iff.mp heq

private lemma safe {d m p : ℕ} [Fact p.Prime] (hm : 0 < m) (hp : (40*m)^d ≤ p)
    {A R : Finset (ZMod p)} (z : ZMod p) (F : ZMod p → ZMod p → Vec d)
    (hb : ∀ r ∈ R, ∀ x ∈ A, ∀ i, |F r x i| < (m : ℤ))
    (hc : ∀ r ∈ R, ∀ x ∈ A, (pack (40*m) (F r x) : ZMod p) = r*(x-z))
    (hq : ∀ r ∈ R, ∀ x ∈ A, ∀ y ∈ A, sq (F r x) = sq (F r y)) :
    Protected A R := by
  intro o ho t ht a b c e ha ha' hb₁ hb' hc₁ hc' he he' hab r s u v hv
  rintro ⟨hr,x,hx,hex⟩ ⟨hs,y,hy,hey⟩ ⟨hu,q,hq',heq⟩ ⟨hw,w,hw',hew⟩
  let D : Vec d := fun i => F r x i - F r o i
  have hB : 0 < 40*m := by omega
  have hpD : (pack (40*m) D : ZMod p) = t := by
    unfold D
    rw [sub_pack, Int.cast_sub, hc r hr x hx, hc r hr o ho]
    linear_combination hex
  have same (j : ZMod p) (hj : j ∈ R) (y : ZMod p) (hy : y ∈ A) (hty : j*(y-o) = t) :
      (∑ i, 2*F j o i*D i) + sq D = 0 := by
    have hde : (fun i => F j y i - F j o i) = D := by
      have heq := strict hB hp (fun i => (F j y i - F j o i) - D i)
      have hz : ∀ i, F j y i - F j o i - D i = 0 := by
        apply heq
        · intro i
          have h1 := abs_lt.mp (hb j hj y hy i)
          have h2 := abs_lt.mp (hb j hj o ho i)
          have h3 := abs_lt.mp (hb r hr x hx i)
          have h4 := abs_lt.mp (hb r hr o ho i)
          unfold D
          rw [abs_lt]
          omega
        · rw [sub_pack, Int.cast_sub, hpD, sub_pack, Int.cast_sub, hc j hj y hy, hc j hj o ho]
          linear_combination hty
      exact funext fun i => sub_eq_zero.mp (hz i)
    have h := ident (F j y) (F j o) (hq j hj y hy o ho)
    rw [← hde]
    exact h
  have lin : ∀ i, a*F r o i + b*F s o i + c*F u o i + e*F v o i = 0 := by
    apply strict hB hp (fun i => a*F r o i + b*F s o i + c*F u o i + e*F v o i)
    · intro i
      have bound (k : ℤ) (l : -9 ≤ k) (h : k ≤ 9) (j : ZMod p) (hj : j ∈ R) :
          |k*F j o i| ≤ 9*m := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨l,h⟩) (hb j hj o ho i).le (abs_nonneg _) (by decide)
      have h₁ := abs_le.mp (bound a ha ha' r hr)
      have h₂ := abs_le.mp (bound b hb₁ hb' s hs)
      have h₃ := abs_le.mp (bound c hc₁ hc' u hu)
      have h₄ := abs_le.mp (bound e he he' v hw)
      rw [abs_lt]
      omega
    · rw [lin_pack]
      push_cast
      rw [hc r hr o ho, hc s hs o ho, hc u hu o ho, hc v hw o ho]
      linear_combination (o-z)*hv
  have hz := weighted _ _ _ _ D a b c e hab lin (same r hr x hx hex)
    (same s hs y hy hey) (same u hu q hq' heq) (same v hw w hw' hew)
  apply ht
  rw [← hpD]
  simp [pack, hz]

private lemma pigeon {α β : Type} [Fintype β] [Nonempty β] (S : Finset α) (f : α → β) :
    ∃ A ⊆ S, S.card ≤ Fintype.card β * A.card ∧ ∀ x ∈ A, ∀ y ∈ A, f x = f y := by
  classical
  have hb : 0 < (Fintype.card β : ℚ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨b,_,h⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (f := f) (b := (S.card : ℚ) / Fintype.card β) (t := univ)
    (fun x _ => mem_univ _) univ_nonempty (by
      rw [card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hb.ne'])
  refine ⟨S.filter (fun x => f x = b), filter_subset _ _, ?_, fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  have hh := (div_le_iff₀ hb).mp h
  rw [mul_comm] at hh
  exact_mod_cast hh

private def buckets (d m : ℕ) (hm : 0 < m) (n : ℕ) :
    Fin (2^d) × (Fin d → Fin 40) :=
  (⟨(n/(40*m)^d) % (2^d), Nat.mod_lt _ (by positivity)⟩,
    fun i => ⟨digit (40*m) n i / m, (Nat.div_lt_iff_lt_mul hm).mpr
      (Nat.mod_lt _ (by positivity))⟩)

private def shift (d m : ℕ) (x y : ℕ) : Vec d :=
  fun i => (digit (40*m) x i : ℤ) - digit (40*m) y i

private lemma control {d m : ℕ} (hm : 0 < m) {x y : ℕ}
    (hx : x < 2^d*(40*m)^d) (hy : y < 2^d*(40*m)^d)
    (hc : buckets d m hm x = buckets d m hm y) :
    (∀ i, |shift d m x y i| < (m : ℤ)) ∧ pack (40*m) (shift d m x y) = (x : ℤ) - y := by
  constructor
  · intro i
    have he : digit (40*m) x i / m = digit (40*m) y i / m :=
      congrArg (fun v => (v.2 i).val) hc
    have hu := Nat.mod_add_div (digit (40*m) x i) m
    have hv := Nat.mod_add_div (digit (40*m) y i) m
    have hm₁ := Nat.mod_lt (digit (40*m) x i) hm
    have hm₂ := Nat.mod_lt (digit (40*m) y i) hm
    rw [he] at hu
    rw [abs_lt]
    unfold shift
    omega
  · have he : x / (40*m)^d % 2^d = y / (40*m)^d % 2^d := congrArg (fun v => v.1.val) hc
    rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hx),
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hy)] at he
    unfold shift
    rw [sub_pack]
    have hex := expansion (d := d) (40*m) x
    rw [he] at hex
    linear_combination hex - expansion (d := d) (40*m) y

private lemma sq_le {d m : ℕ} (f : Vec d) (hf : ∀ i, |f i| < (m : ℤ)) :
    (sq f).toNat ≤ d * m^2 := by
  have hs : sq f ≤ (d : ℤ) * (m : ℤ)^2 := calc
    sq f ≤ ∑ _i : Fin d, (m : ℤ)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf i).le 2
    _ = _ := by simp
  rw [← Nat.cast_pow] at hs
  omega

private def tint {d : ℕ} (m : ℕ) (f : Vec d) : Fin (d*m^2+1) :=
  ⟨(sq f).toNat % (d*m^2+1), Nat.mod_lt _ (by omega)⟩

private lemma tint_eq {d m : ℕ} (f g : Vec d) (hf : ∀ i, |f i| < (m : ℤ))
    (hg : ∀ i, |g i| < (m : ℤ)) (he : tint m f = tint m g) : sq f = sq g := by
  have h : (sq f).toNat % (d*m^2+1) = (sq g).toNat % (d*m^2+1) := congrArg Fin.val he
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (sq_le f hf)),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (sq_le g hg))] at h
  have h₁ := positive_sq f
  have h₂ := positive_sq g
  omega

private lemma large {p d m : ℕ} [Fact p.Prime] (hp : 10^9 ≤ p)
    (hm : 0 < m) (hl : (40*m)^d ≤ p) (hu : p < 2^d*(40*m)^d) :
    ∃ A : Finset (ZMod p), Avoid A ∧
      p ≤ ((2^d * 40^d)*(d*m^2+1))^cap * A.card := by
  classical
  let R := candidates p
  let col := fun x : ZMod p => fun r : R => buckets d m hm (r.val*x).val
  obtain ⟨C,_,hC,he⟩ := pigeon univ col
  rw [card_univ, ZMod.card, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hC
  have hne : C.Nonempty := by
    apply card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hC
    omega
  obtain ⟨z,hz⟩ := hne
  let F := fun r x : ZMod p => shift d m (r*x).val (r*z).val
  have hf (r : ZMod p) (hr : r ∈ R) (x : ZMod p) (hx : x ∈ C) :
      (∀ i, |F r x i| < (m : ℤ)) ∧
      pack (40*m) (F r x) = ((r*x).val : ℤ) - (r*z).val :=
    control hm ((ZMod.val_lt _).trans hu) ((ZMod.val_lt _).trans hu)
      (congrFun (he x hx z hz) ⟨r,hr⟩)
  let size := fun x => fun r : R => tint m (F r.val x)
  obtain ⟨A,ha,hc,hq⟩ := pigeon C size
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hc
  refine ⟨A, of_protected hp (safe hm hl z F
    (fun r hr x hx => (hf r hr x (ha hx)).1) ?_ ?_), ?_⟩
  · intro r hr x hx
    rw [(hf r hr x (ha hx)).2]
    simp [mul_sub]
  · intro r hr x hx y hy
    exact tint_eq _ _ (hf r hr x (ha hx)).1 (hf r hr y (ha hy)).1
      (congrFun (hq x hx y hy) ⟨r,hr⟩)
  · refine (hC.trans (Nat.mul_le_mul_left _ hc)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) cardC)


private lemma choose_base {d p M : ℕ} (hd : 0 < d) (h : 1 ≤ M)
    (hp : (40*M)^d ≤ p) :
    ∃ m : ℕ, M ≤ m ∧ (40*m)^d ≤ p ∧ p < 2^d*(40*m)^d := by
  let P := fun m : ℕ => (40*m)^d ≤ p
  let m := Nat.findGreatest P p
  have hdom (k : ℕ) (hk : P k) : 40*k ≤ p := (Nat.le_self_pow hd.ne' _).trans hk
  have hm : M ≤ p := by have := hdom M hp; omega
  have hs : P m := Nat.findGreatest_spec hm hp
  have hl : M ≤ m := Nat.le_findGreatest hm hp
  have hh : ¬P (m+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (by have := hdom m hs; omega)
  refine ⟨m,hl,hs,(not_le.mp hh).trans_le ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

private lemma growth {n m d A p K : ℕ} (hd : d = 2*K*n+1) (hm : 0 < m)
    (hl : (40*m)^d ≤ p)
    (hM' : (((2^d*40^d)*(d+1))^K)^n ≤ m)
    (h : p ≤ ((2^d*40^d)*(d*m^2+1))^K*A) :
    ∃ c : ℕ, c^n ≤ p ∧ p ≤ c*A := by
  refine ⟨((2^d*40^d)*(d*m^2+1))^K, ?_, h⟩
  have h1 : (2^d*40^d)*(d*m^2+1) ≤ (2^d*40^d)*(d+1)*m^2 := by
    rw [mul_assoc _ (d+1), add_mul, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.one_le_pow _ _ hm) _)
  calc
    _ ≤ (((2^d*40^d)*(d+1)*m^2)^K)^n := Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _
    _ = (((2^d*40^d)*(d+1))^K)^n * m^(2*K*n) := by rw [mul_pow, mul_pow, pow_mul, pow_mul]
    _ ≤ m * m^(2*K*n) := Nat.mul_le_mul_right _ hM'
    _ = m^d := by rw [hd, pow_succ']
    _ ≤ (40*m)^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ p := hl

private lemma rbound {p c n a : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hc : c^n ≤ p) (ha : p ≤ c*a) :
    (p : ℝ) ^ (1 - 1/(n : ℝ)) ≤ a := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc' : (c : ℝ) ≤ (p : ℝ)^(1/(n : ℝ)) := by
    have h := Real.rpow_le_rpow (x := (c : ℝ)^n) (y := p) (z := 1/(n : ℝ))
      (by positivity) (by exact_mod_cast hc) (by positivity)
    rwa [← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel hn', Real.rpow_one] at h
  rw [Real.rpow_sub hp', Real.rpow_one, div_le_iff₀ (by positivity), mul_comm]
  exact le_trans (show (p : ℝ) ≤ (c : ℝ)*a by exact_mod_cast ha)
    (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg a))

private def Goal (p n : ℕ) : Prop :=
  p.Prime → ∃ A : Finset (ZMod p), (p : ℝ)^(1 - 1/((n : ℝ)+1)) ≤ A.card ∧ Avoid A

private lemma limit (n : ℕ) : ∀ᶠ p : ℕ in atTop, Goal p n := by
  let K := cap
  let d := 2*K*(n+1)+1
  let M := (((2^d*40^d)*(d+1))^K)^(n+1)
  filter_upwards [eventually_ge_atTop (10^9), eventually_ge_atTop ((40*M)^d)] with p hp hpp
  intro hprime
  have : Fact p.Prime := ⟨hprime⟩
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨m,hm,hl,hu⟩ := choose_base (by unfold d; omega) hM hpp
  have hm' := hM.trans_le hm
  obtain ⟨A,ha,h⟩ := large hp hm' hl hu
  obtain ⟨c,hc,hh⟩ := growth (n := n+1) (K := K) rfl hm' hl hm h
  refine ⟨A,?_,ha⟩
  exact_mod_cast rbound (by omega : 0 < p) (by omega : 0 < n+1) hc hh

private lemma diagonal (P : ℕ → ℕ → Prop) (hs : ∀ n, ∀ᶠ p in atTop, P p n) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ p in atTop, P p (f p) := by
  classical
  refine ⟨fun p => Nat.findGreatest (P p) p, tendsto_atTop.2 ?_, ?_⟩
  · intro n
    filter_upwards [hs n, eventually_ge_atTop n] with p hp h
    exact Nat.le_findGreatest h hp
  · filter_upwards [hs 0] with p hp
    exact Nat.findGreatest_spec (Nat.zero_le p) hp

end FivePoint

theorem OMA.solution : OMA.R_Green16_zhao_question_R2.H1 := by
  obtain ⟨f,hf,h⟩ := FivePoint.diagonal FivePoint.Goal FivePoint.limit
  exact ⟨fun p => 1 / ((f p : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hf, h⟩
