import OMAStatements.S_arxiv_2007_08565

/-!
# Curvature and reduction for the melonic graph conjecture
Credit: @PythonProgrammer77
Uses the normalization of @brennanmceachran (Left to Solve note 2539685)
and rerooting from the flag method (notes 2539848 and 2948686).
The adjacent comparison method is inspired by @MattGaiser, note 3231588.
Here two estimates replace the nine pairwise comparisons. Only the
middle indices after 32 parallel joins require either estimate. The index
range follows from a new coefficientwise inequality H(D f) ≥ 0 proved
using three simultaneous differential invariants. The theorem graph_cases
does not require any open assumptions. The final induction removes one
bottom parallel node and expands the mixed comparison by bilinearity.
See https://gist.github.com/PythonProgrammer77/b9096ab88f0a9d460b8f8ea4a558b568
for the differential argument.
-/

namespace OMA.R_arxiv_2007_08565_R3
open OMA.S_arxiv_2007_08565 Polynomial

/- P stands for coefficientwise nonnegativity, H for the operator
(X+2) derivative minus the grade. G records the three input coordinates,
the H bounds on their projections and the three new invariants for z.
Abstract parameters keep each positivity proof independent of the
particular representation of the cone of nonnegative polynomials. -/
set_option maxHeartbeats 5000000 in
theorem good_series
    (P : ℤ[X] → Prop) (H : ℕ → ℤ[X] → ℤ[X])
    (plus : ∀ {a b}, P a → P b → P (a+b))
    (times : ∀ {a b}, P a → P b → P (a*b))
    (px : P X) (po : P 1)
    (hH : H = fun (n : ℕ) (f : ℤ[X]) => (X+2) * derivative f - (n : ℤ[X]) * f)
    (G : ℕ → ℤ[X] → ℤ[X] → ℤ[X] → Prop)
    (hG : G = fun i x y z =>
      P x ∧ P y ∧ P z ∧
      P (H i (x+z)) ∧ P (H i (y+z)) ∧ P (H i (x+y+z)) ∧ P (H i z) ∧
      P (y + (X+1)*H i y + X*H i z) ∧ P (y + (X+1)*H i y + X*H i (x+z)))
    {i j : ℕ} {x y z u v w : ℤ[X]} (ha : G i x y z) (hb : G j u v w) :
    G (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w) := by
  rw [hG] at ha hb ⊢
  obtain ⟨hx,hy,hz,hA,hB,hT,hZ,hJ,hQ⟩ := ha
  obtain ⟨hu,hv,hw,hC,hE,hF,hW,hR,hU⟩ := hb
  have ha' := plus hx hz
  have hb' := plus hy hz
  have hc' := plus hu hw
  have he' := plus hv hw
  have ht := plus px po
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · repeat' first | assumption | apply plus | apply times
  · repeat' first | assumption | apply plus | apply times
  · repeat' first | assumption | apply plus | apply times
  · suffices he : P (H i (x+z)*(u+w)+(x+z)*H j (u+w)) by
      convert he using 1
      simp only [hH, Nat.cast_add, map_add, derivative_mul]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P ((H i (x+z)*v + H i (y+z)*u + H i (x+y+z)*w + x*H j (v+w) + y*H j (u+w) + z*H j (u+v+w))) by
      convert he using 1
      simp only [hH, Nat.cast_add, map_add, derivative_mul]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P (H i (x+y+z)*(u+w) + (x+z)*H j (u+v+w) + y*H j (u+w) + H i (x+z)*v) by
      convert he using 1
      simp only [hH, Nat.cast_add, map_add, derivative_mul]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P (H i (x+z)*w+H i z*u+z*H j (u+w)+x*H j w) by
      convert he using 1
      simp only [hH, Nat.cast_add, map_add, derivative_mul]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P ((y+(X+1)*H i y+X*H i z)*u+x*(v+(X+1)*H j v+X*H j w)+(y+(X+1)*H i y+X*H i (x+z))*w+z*(v+(X+1)*H j v+X*H j (u+w))+(X+1)*(y*H j (u+w)+H i (x+z)*v)) by
      convert he using 1
      simp only [hH, Nat.cast_add, map_add, derivative_mul]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P ((y+(X+1)*H i y+X*H i (x+z))*(u+w)+(x+z)*(v+(X+1)*H j v+X*H j (u+w))+(X+1)*(y*H j (u+w)+H i (x+z)*v)) by
      convert he using 1
      simp only [hH, Nat.cast_add, map_add, derivative_mul]
      ring
    repeat' first | assumption | apply plus | apply times

set_option maxHeartbeats 5000000 in
theorem good_parallel
    (P : ℤ[X] → Prop) (H : ℕ → ℤ[X] → ℤ[X])
    (plus : ∀ {a b}, P a → P b → P (a+b))
    (times : ∀ {a b}, P a → P b → P (a*b))
    (px : P X) (po : P 1) (pt : P 2)
    (hH : H = fun (n : ℕ) (f : ℤ[X]) => (X+2) * derivative f - (n : ℤ[X]) * f)
    (G : ℕ → ℤ[X] → ℤ[X] → ℤ[X] → Prop)
    (hG : G = fun i x y z =>
      P x ∧ P y ∧ P z ∧
      P (H i (x+z)) ∧ P (H i (y+z)) ∧ P (H i (x+y+z)) ∧ P (H i z) ∧
      P (y + (X+1)*H i y + X*H i z) ∧ P (y + (X+1)*H i y + X*H i (x+z)))
    {i j : ℕ} {x y z u v w : ℤ[X]} (ha : G i x y z) (hb : G j u v w) :
    G (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w) ((X+1)*(y*w+z*v)+X*z*w) := by
  rw [hG] at ha hb ⊢
  obtain ⟨hx,hy,hz,hA,hB,hT,hZ,hJ,hQ⟩ := ha
  obtain ⟨hu,hv,hw,hC,hE,hF,hW,hR,hU⟩ := hb
  have ha' := plus hx hz
  have hb' := plus hy hz
  have hc' := plus hu hw
  have he' := plus hv hw
  have ht := plus px po
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · repeat' first | assumption | apply plus | apply times
  · repeat' first | assumption | apply plus | apply times
  · repeat' first | assumption | apply plus | apply times
  · suffices he : P (x*(v+w)+y*(u+w)+z*(u+v+w)+(X+1)*(H i (x+z)*v + H i (y+z)*u + H i (x+y+z)*w + x*H j (v+w) + y*H j (u+w) + z*H j (u+v+w))) by
      convert he using 1
      simp only [hH, Nat.cast_add, Nat.cast_one, map_add, derivative_mul, derivative_X, derivative_one]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P ((y+z)*(v+w)+(X+1)*(H i (y+z)*(v+w)+(y+z)*H j (v+w))) by
      convert he using 1
      simp only [hH, Nat.cast_add, Nat.cast_one, map_add, derivative_mul, derivative_X, derivative_one]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P (x*(v+w)+(y+z)*u+y*(v+w)+z*v + (X+1)*(H i (x+y+z)*(v+w) + x*H j (v+w) + H i (y+z)*u + (y+z)*H j (u+v+w)) + H i z*w+z*H j w) by
      convert he using 1
      simp only [hH, Nat.cast_add, Nat.cast_one, map_add, derivative_mul, derivative_X, derivative_one]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P ((y+(X+1)*H i y+X*H i z)*w+z*(v+(X+1)*H j v+X*H j w)+(X+1)*(y*H j w+H i z*v)+2*z*w) by
      convert he using 1
      simp only [hH, Nat.cast_add, Nat.cast_one, map_add, derivative_mul, derivative_X, derivative_one]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P ((X+1)*((y+(X+1)*H i y+X*H i z)*v+y*(v+(X+1)*H j v+X*H j w))+(X+1)*(H i z*w+z*H j w)+X*((y+(X+1)*H i y+X*H i z)*w+z*(v+(X+1)*H j v+X*H j w))+X*z*w) by
      convert he using 1
      simp only [hH, Nat.cast_add, Nat.cast_one, map_add, derivative_mul, derivative_X, derivative_one]
      ring
    repeat' first | assumption | apply plus | apply times
  · suffices he : P ((X+1)*((y+(X+1)*H i y+X*H i (x+z))*v+y*(v+(X+1)*H j v+X*H j (u+w)))+(X+1)*(H i z*w+z*H j w)+ X*((y+(X+1)*H i (x+y+z))*w+z*(v+(X+1)*H j (u+v+w)))+X*(X+1)*(x*H j (v+w)+H i (y+z)*u)+X*(x*(v+w)+(y+z)*u)) by
      convert he using 1
      simp only [hH, Nat.cast_add, Nat.cast_one, map_add, derivative_mul, derivative_X, derivative_one]
      ring
    repeat' first | assumption | apply plus | apply times

/- The assertion K n u certifies u and H at grade n-1 applied to u.
In R the contribution of the marked branch is paired with every
admissible outside branch. This moves the root past a series or parallel
node. A parallel node contributes one extra product of three z entries. -/
theorem mark_add
    (P : ℤ[X] → Prop) (H : ℕ → ℤ[X] → ℤ[X])
    (plus : ∀ {a b}, P a → P b → P (a+b))
    (hH : H = fun (n : ℕ) (f : ℤ[X]) => (X+2) * derivative f - (n : ℤ[X]) * f)
    (K : ℕ → ℤ[X] → Prop)
    (hK : K = fun i f => P f ∧ P (H i f + f)) {i : ℕ} {f g : ℤ[X]} (hf : K i f) (hg : K i g) :
    K i (f+g) := by
  rw [hK] at hf hg ⊢
  refine ⟨plus hf.1 hg.1,?_⟩
  convert plus hf.2 hg.2 using 1
  simp only [hH,map_add]
  ring

theorem mark_triple
    (P : ℤ[X] → Prop) (H : ℕ → ℤ[X] → ℤ[X])
    (plus : ∀ {a b}, P a → P b → P (a+b))
    (times : ∀ {a b}, P a → P b → P (a*b))
    (hH : H = fun (n : ℕ) (f : ℤ[X]) => (X+2) * derivative f - (n : ℤ[X]) * f)
    (G : ℕ → ℤ[X] → ℤ[X] → ℤ[X] → Prop)
    (hG : G = fun i x y z =>
      P x ∧ P y ∧ P z ∧
      P (H i (x+z)) ∧ P (H i (y+z)) ∧ P (H i (x+y+z)) ∧ P (H i z) ∧
      P (y + (X+1)*H i y + X*H i z) ∧ P (y + (X+1)*H i y + X*H i (x+z)))
    (K : ℕ → ℤ[X] → Prop)
    (hK : K = fun i f => P f ∧ P (H i f + f))
    {i j k : ℕ} {x y z u v w a b c : ℤ[X]}
    (ha : G i x y z) (hb : G j u v w) (hc : G k a b c) :
    K (i+j+1+k) (z*w*c) := by
  rw [hG] at ha hb hc
  obtain ⟨_,_,hz,_,_,_,hZ,_⟩ := ha
  obtain ⟨_,_,hw,_,_,_,hW,_⟩ := hb
  obtain ⟨_,_,hc',_,_,_,hC,_⟩ := hc
  rw [hK]
  refine ⟨times (times hz hw) hc',?_⟩
  convert plus (plus (times (times hZ hw) hc') (times (times hz hW) hc'))
    (times (times hz hw) hC) using 1
  simp only [hH,Nat.cast_add,Nat.cast_one,derivative_mul]
  ring

set_option maxHeartbeats 2400000 in
theorem mark_series
    (P : ℤ[X] → Prop) (H : ℕ → ℤ[X] → ℤ[X])
    (plus : ∀ {a b}, P a → P b → P (a+b))
    (times : ∀ {a b}, P a → P b → P (a*b))
    (px : P X) (po : P 1)
    (hH : H = fun (n : ℕ) (f : ℤ[X]) => (X+2) * derivative f - (n : ℤ[X]) * f)
    (G : ℕ → ℤ[X] → ℤ[X] → ℤ[X] → Prop)
    (hG : G = fun i x y z =>
      P x ∧ P y ∧ P z ∧
      P (H i (x+z)) ∧ P (H i (y+z)) ∧ P (H i (x+y+z)) ∧ P (H i z) ∧
      P (y + (X+1)*H i y + X*H i z) ∧ P (y + (X+1)*H i y + X*H i (x+z)))
    (D : ℕ → ℤ[X] → ℤ[X])
    (hD : D = fun (n : ℕ) (f : ℤ[X]) => (n : ℤ[X])*f - (X+1)*derivative f)
    (K : ℕ → ℤ[X] → Prop)
    (hK : K = fun i f => P f ∧ P (H i f + f))
    (R : ℕ → ℤ[X] → ℤ[X] → ℤ[X] → Prop)
    (hR : R = fun i x y z =>
      G i x y z ∧ ∀ j a b c, G j a b c →
        K (i+j) (D i x * (b+c) + D i y * (a+c) + D i z * (a+b+c))) {i j : ℕ} {x y z u v w : ℤ[X]}
    (ha : R i x y z) (hb : R j u v w) :
    R (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w) := by
  rw [hR] at ha hb ⊢
  have S := @good_series P H plus times px po hH G hG
  refine ⟨S ha.1 hb.1,?_⟩
  intro k a b c hc
  have l := ha.2 _ _ _ _ (S hb.1 hc)
  have r := hb.2 _ _ _ _ (S ha.1 hc)
  rw [show i+(j+k)=i+j+k by omega] at l
  rw [show j+(i+k)=i+j+k by omega] at r
  convert mark_add P H plus hH K hK l r using 1
  simp only [hD,Nat.cast_add,map_add,derivative_mul]
  ring

set_option maxHeartbeats 4000000 in
theorem mark_parallel
    (P : ℤ[X] → Prop) (H : ℕ → ℤ[X] → ℤ[X])
    (plus : ∀ {a b}, P a → P b → P (a+b))
    (times : ∀ {a b}, P a → P b → P (a*b))
    (px : P X) (po : P 1) (pt : P 2)
    (hH : H = fun (n : ℕ) (f : ℤ[X]) => (X+2) * derivative f - (n : ℤ[X]) * f)
    (G : ℕ → ℤ[X] → ℤ[X] → ℤ[X] → Prop)
    (hG : G = fun i x y z =>
      P x ∧ P y ∧ P z ∧
      P (H i (x+z)) ∧ P (H i (y+z)) ∧ P (H i (x+y+z)) ∧ P (H i z) ∧
      P (y + (X+1)*H i y + X*H i z) ∧ P (y + (X+1)*H i y + X*H i (x+z)))
    (D : ℕ → ℤ[X] → ℤ[X])
    (hD : D = fun (n : ℕ) (f : ℤ[X]) => (n : ℤ[X])*f - (X+1)*derivative f)
    (K : ℕ → ℤ[X] → Prop)
    (hK : K = fun i f => P f ∧ P (H i f + f))
    (R : ℕ → ℤ[X] → ℤ[X] → ℤ[X] → Prop)
    (hR : R = fun i x y z =>
      G i x y z ∧ ∀ j a b c, G j a b c →
        K (i+j) (D i x * (b+c) + D i y * (a+c) + D i z * (a+b+c))) {i j : ℕ} {x y z u v w : ℤ[X]}
    (ha : R i x y z) (hb : R j u v w) :
    R (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
      ((X+1)*(y*w+z*v)+X*z*w) := by
  rw [hR] at ha hb ⊢
  have S := @good_parallel P H plus times px po pt hH G hG
  refine ⟨S ha.1 hb.1,?_⟩
  intro k a b c hc
  have l := ha.2 _ _ _ _ (S hb.1 hc)
  have r := hb.2 _ _ _ _ (S ha.1 hc)
  rw [show i+(j+k+1)=i+j+1+k by omega] at l
  rw [show j+(i+k+1)=i+j+1+k by omega] at r
  have q := mark_triple P H plus times hH G hG K hK ha.1 hb.1 hc
  convert mark_add P H plus hH K hK (mark_add P H plus hH K hK l r) q using 1
  simp only [hD,Nat.cast_add,Nat.cast_one,map_add,derivative_mul,derivative_X,derivative_one]
  ring

set_option maxHeartbeats 4200000 in
theorem scalar_bounds
    (U : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop)
    (hU : U = fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z)
    {n : ℕ} {x y z : ℕ[X]} (h : U n x y z) (a b c : ℕ) :
    let f := (x * (C b+C c) + y * (C a+C c) + z * (C a+C b+C c)).map (Nat.castRingHom ℤ)
    let d := (n : ℤ[X])*f - (X+1)*derivative f
    ∀ i, 0 ≤ d.coeff i ∧ 0 ≤ ((X+2)*derivative f - (n : ℤ[X])*f).coeff i ∧
      0 ≤ ((X+2)*derivative d - (n : ℤ[X])*d+d).coeff i := by
  let P : ℤ[X] → Prop := fun f => ∀ i, 0 ≤ f.coeff i
  have plus : ∀ {a b}, P a → P b → P (a+b) := by
    intro a b ha hb i
    rw [coeff_add]
    exact add_nonneg (ha i) (hb i)
  have times : ∀ {a b}, P a → P b → P (a*b) := by
    intro a b ha hb i
    rw [coeff_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha _) (hb _)
  have pz : P 0 := by intro i; simp
  have px : P X := by intro i; simp [coeff_X]; split <;> simp
  have po : P 1 := by intro i; simp [coeff_one]; split <;> simp
  have pt : P 2 := by simpa [one_add_one_eq_two] using plus po po
  have pc (a : ℕ) : P (C (a:ℤ)) := by
    intro i
    rw [coeff_C]
    split <;> simp
  let H := fun (n : ℕ) (f : ℤ[X]) => (X+2)*derivative f - (n : ℤ[X])*f
  let D := fun (n : ℕ) (f : ℤ[X]) => (n : ℤ[X])*f - (X+1)*derivative f
  let G := fun i x y z =>
    P x ∧ P y ∧ P z ∧
    P (H i (x+z)) ∧ P (H i (y+z)) ∧ P (H i (x+y+z)) ∧ P (H i z) ∧
    P (y + (X+1)*H i y + X*H i z) ∧ P (y + (X+1)*H i y + X*H i (x+z))
  let K := fun i f => P f ∧ P (H i f + f)
  let R := fun i x y z =>
    G i x y z ∧ ∀ j a b c, G j a b c →
      K (i+j) (D i x * (b+c) + D i y * (a+c) + D i z * (a+b+c))
  have hr (a b c : ℕ) : R 0 (C (a:ℤ)) (C (b:ℤ)) (C (c:ℤ)) := by
    constructor
    · have pcast (i : ℕ) : P (i : ℤ[X]) := by simpa using pc i
      simp [G,H,pcast,pz]
    · intro j u v w _
      simp [K,D,H,pz]
  let φ := Nat.castRingHom ℤ
  have r : R n (x.map φ) (y.map φ) (z.map φ) := by
    rw [hU] at h
    apply h (fun m x y z => R m (x.map φ) (y.map φ) (z.map φ))
    · intro a b c
      simpa [φ] using hr a b c
    · intro i j x y z u v w h1 h2
      simp only [Polynomial.map_mul,Polynomial.map_add]
      exact mark_series P H plus times px po rfl G rfl D rfl K rfl R rfl h1 h2
    · intro i j x y z u v w h1 h2
      simp only [Polynomial.map_mul,Polynomial.map_add,map_X,Polynomial.map_one]
      exact mark_parallel P H plus times px po pt rfl G rfl D rfl K rfl R rfl h1 h2
  let f := x.map φ * (C (b:ℤ)+C (c:ℤ)) + y.map φ * (C (a:ℤ)+C (c:ℤ)) +
    z.map φ * (C (a:ℤ)+C (b:ℤ)+C (c:ℤ))
  have hd : K n (D n f) := by
    have t := r.2 _ _ _ _ (hr a b c).1
    rw [add_zero] at t
    convert t using 1
    simp only [f,D,map_add,derivative_mul,derivative_C]
    ring
  have hb : P (H n f) := by
    obtain ⟨_,_,_,hA,hB,hT,_⟩ := r.1
    convert plus (plus (times hA (pc b)) (times hB (pc a))) (times hT (pc c)) using 1
    simp only [f,H,map_add,derivative_mul,derivative_C]
    ring
  intro f' d i
  have hf : f' = f := by simp [f',f,φ]
  dsimp only [d]
  rw [hf]
  exact ⟨hd.1 i,hb i,hd.2 i⟩

theorem x_times_derivative (f : ℤ[X]) (i : ℕ) :
    (X * derivative f).coeff i = (i : ℤ)*f.coeff i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast
    ring

theorem extract_bounds (n : ℕ) (f : ℕ[X])
    (h : let g := f.map (Nat.castRingHom ℤ)
         let d := (n : ℤ[X])*g - (X+1)*derivative g
         ∀ i, 0 ≤ d.coeff i ∧ 0 ≤ ((X+2)*derivative g - (n : ℤ[X])*g).coeff i ∧
          0 ≤ ((X+2)*derivative d - (n : ℤ[X])*d+d).coeff i) (k : ℕ) :
    let a : ℤ := f.coeff k
    let b : ℤ := f.coeff (k+1)
    let c : ℤ := f.coeff (k+2)
    let m : ℤ := (n:ℤ)-k
    let r : ℤ := (k:ℤ)+1
    0 ≤ m*a-r*b ∧ 0 ≤ 2*r*b-m*a ∧
    m*(m-1)*a + 2*r*(r+1)*c ≤ 3*r*(m-1)*b := by
  let g := f.map (Nat.castRingHom ℤ)
  let d := (n : ℤ[X])*g - (X+1)*derivative g
  have ap (r : ℕ) : Nat.castRingHom ℤ r = (r : ℤ) := rfl
  have dc (i : ℕ) : d.coeff i = ((n:ℤ)-i)*f.coeff i-((i:ℤ)+1)*f.coeff (i+1) := by
    dsimp only [d]
    rw [coeff_sub,coeff_natCast_mul,add_mul,one_mul,coeff_add,x_times_derivative,coeff_derivative]
    simp only [g,coeff_map,ap]
    ring
  have hc (p : ℤ[X]) (i : ℕ) :
      ((X+2)*derivative p - (n : ℤ[X])*p).coeff i =
      2*((i:ℤ)+1)*p.coeff (i+1)-((n:ℤ)-i)*p.coeff i := by
    rw [coeff_sub,coeff_natCast_mul,add_mul,two_mul,coeff_add,x_times_derivative,
      coeff_add,coeff_derivative]
    ring
  change ∀ i, 0 ≤ d.coeff i ∧ 0 ≤ ((X+2)*derivative g - (n : ℤ[X])*g).coeff i ∧
      0 ≤ ((X+2)*derivative d - (n : ℤ[X])*d+d).coeff i at h
  obtain ⟨h1,h2,h3⟩ := h k
  rw [dc] at h1
  rw [hc] at h2
  simp only [g,coeff_map,ap] at h2
  rw [coeff_add,hc,dc,dc] at h3
  push_cast at h3
  exact ⟨h1,h2,by linarith only [h3]⟩

theorem quadratic_bound {a b c m r : ℤ}
    (hm : 1 < m) (hr : 0 < r)
    (h : m*(m-1)*a + 2*r*(r+1)*c ≤ 3*r*(m-1)*b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    8*m*(r+1)*a*c ≤ 9*r*(m-1)*b^2 := by
  have hm' : 0 < m-1 := by omega
  apply le_of_mul_le_mul_left _ (show 0 < r*(m-1) by positivity)
  have t : 0 ≤ 3*r*(m-1)*b := by positivity
  have hm0 : 0 < m := by omega
  have ht := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 3*r*(m-1)*b+(m*(m-1)*a + 2*r*(r+1)*c) by
      positivity)
  linarith only [ht,sq_nonneg (m*(m-1)*a-2*r*(r+1)*c)]

/-- A universal scalar estimate. The only inputs are nonnegative constant triples
and the two unrestricted joins. In particular it does not assume H1 or H2. -/
theorem scalar_curvature
    (U : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop)
    (hU : U = fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z)
    {n : ℕ} {x y z : ℕ[X]} (h : U n x y z) (a b c : ℕ) :
    let f := x*(C b+C c) + y*(C a+C c) + z*(C a+C b+C c)
    (∀ j, f.coeff j = 0 → f.coeff (j+1) = 0) ∧
    (∀ j, n < j → f.coeff j = 0) ∧
    ∀ i, 0 < i → i < n →
      8*(i+1)*(n-i+1)*f.coeff (i-1)*f.coeff (i+1) ≤
        9*i*(n-i)*f.coeff i^2 := by
  intro f
  have L := extract_bounds n f (scalar_bounds U hU h a b c)
  have upper (k : ℕ) : ((k:ℤ)+1)*f.coeff (k+1) ≤ ((n:ℤ)-k)*f.coeff k :=
    sub_nonneg.mp (L k).1
  have next (k : ℕ) (hk : f.coeff k = 0) : f.coeff (k+1) = 0 := by
    have t := upper k
    rw [hk,Nat.cast_zero,mul_zero] at t
    by_contra e
    have p : 0 < (f.coeff (k+1):ℤ) := by exact_mod_cast Nat.pos_of_ne_zero e
    exact (not_le_of_gt (show 0 < ((k:ℤ)+1)*f.coeff (k+1) by positivity)) t
  refine ⟨next,?_,?_⟩
  · intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have t := (upper k).trans (mul_nonpos_of_nonpos_of_nonneg
      (show (n:ℤ)-k ≤ 0 by omega) (Int.natCast_nonneg _))
    by_contra e
    have p : 0 < (f.coeff (k+1):ℤ) := by exact_mod_cast Nat.pos_of_ne_zero e
    exact (not_le_of_gt (show 0 < ((k:ℤ)+1)*f.coeff (k+1) by positivity)) t
  · intro i hi hin
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have qb := quadratic_bound (show 1 < (n:ℤ)-k by omega)
      (show 0 < (k:ℤ)+1 by omega) (L k).2.2
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    rw [Nat.succ_sub_one]
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_add,Nat.cast_add,Nat.cast_sub hin.le]
    push_cast [hin.le]
    linarith only [qb]

theorem ordinary_range {n i : ℕ} {f : ℕ[X]} (hi : 0 < i) (hin : i < n)
    (bound : 8*(i+1)*(n-i+1)*f.coeff (i-1)*f.coeff (i+1) ≤ 9*i*(n-i)*f.coeff i^2)
    (hr : i*(n-i) ≤ 8*(n+1)) :
    f.coeff (i-1)*f.coeff (i+1) ≤ f.coeff i^2 := by
  have m : i+(n-i) = n := by omega
  have e : 9*i*(n-i) ≤ 8*(i+1)*(n-i+1) := by linarith only [m,hr]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*(i+1)*(n-i+1) by positivity)
  linarith only [bound,Nat.mul_le_mul_right (f.coeff i^2) e]

theorem outside_range {n i : ℕ} (hin : i < n)
    (hr : 8*(n+1) < i*(n-i)) :
    33 ≤ n ∧ 9 ≤ i ∧ i+9 ≤ n := by
  have m : i+(n-i) = n := by omega
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have h1 : 4*i*(n-i) ≤ n^2 := by
      calc
        _ ≤ (i+(n-i))^2 := by
          rcases le_total i (n-i) with h|h <;> nlinarith [Nat.mul_self_le_mul_self h]
        _ = _ := by rw [m]
    nlinarith [Nat.mul_le_mul_left n (show n ≤ 32 by omega)]
  · by_contra! h
    linarith only [m,hr,Nat.mul_le_mul_right (n-i) (show i ≤ 8 by omega)]
  · by_contra! h
    linarith only [m,hr,Nat.mul_le_mul_left i (show n-i ≤ 8 by omega)]

set_option maxHeartbeats 5200000 in
/-- A branch is constant, or it has a bottom parallel node with two
constant children. Seen from that node the rest is a single branch.
The two scalar contractions obtained by freezing this node differ
only by a multiple of the third coordinate of that branch. -/
theorem find_bottom
    (U : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop)
    (hU : U = fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z)
    {n : ℕ} {x y z : ℕ[X]} (ha : U n x y z) :
    (n=0 ∧ ∃ a b c : ℕ, x = C a ∧ y = C b ∧ z = C c) ∨
    ∀ j u v w, U j u v w →
      ∃ (m : ℕ) (p q d : ℕ[X]) (l r s t : ℕ),
        n+j = m+1 ∧ U m p q d ∧
        let W := C r * (p+d) + C s * (q+d) + C t * (p+q+d)
        x*(v+w)+y*(u+w)+z*(u+v+w) =
          C l*(p+d+(q+d)) + W + X*(C l*(p+q+d)+W) := by
  have leaf (a b c : ℕ) : U 0 (C a) (C b) (C c) := by
    rw [hU]
    exact fun _ e _ _ => e a b c
  have ser {i j x y z u v w} (A : U i x y z) (B : U j u v w) :
      U (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w) := by
    rw [hU] at A B ⊢
    exact fun V e S L => S (A V e S L) (B V e S L)
  have par {i j x y z u v w} (A : U i x y z) (B : U j u v w) :
      U (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
        ((X+1)*(y*w+z*v)+X*z*w) := by
    rw [hU] at A B ⊢
    exact fun V e S L => L (A V e S L) (B V e S L)
  let V := fun n x y z => U n x y z ∧ (
    (n=0 ∧ ∃ a b c : ℕ, x = C a ∧ y = C b ∧ z = C c) ∨
    ∀ j u v w, U j u v w →
      ∃ (m : ℕ) (p q d : ℕ[X]) (l r s t : ℕ),
        n+j = m+1 ∧ U m p q d ∧
        let W := C r * (p+d) + C s * (q+d) + C t * (p+q+d)
        x*(v+w)+y*(u+w)+z*(u+v+w) =
          C l*(p+d+(q+d)) + W + X*(C l*(p+q+d)+W))
  rw [hU] at ha
  suffices V n x y z from this.2
  apply ha V
  · exact fun a b c => ⟨leaf a b c,Or.inl ⟨rfl,a,b,c,rfl,rfl,rfl⟩⟩
  · intro i j x y z p q d A B
    refine ⟨ser A.1 B.1,?_⟩
    rcases A.2 with a|a
    · rcases B.2 with b|b
      · obtain ⟨rfl,h,k,l,rfl,rfl,rfl⟩ := a
        obtain ⟨rfl,r,s,t,rfl,rfl,rfl⟩ := b
        exact Or.inl ⟨rfl,h*r,k*(r+t)+(h+l)*s,h*t+l*r+l*t,
          by simp,by simp,by simp⟩
      · right
        intro k u v w h
        obtain ⟨m,g,f,e,l,r,s,t,eq,he,ht⟩ := b _ _ _ _ (ser A.1 h)
        refine ⟨m,g,f,e,l,r,s,t,by omega,he,?_⟩
        exact Eq.trans (by ring) ht
    · right
      intro k u v w h
      obtain ⟨m,g,f,e,l,r,s,t,eq,he,ht⟩ := a _ _ _ _ (ser B.1 h)
      refine ⟨m,g,f,e,l,r,s,t,by omega,he,?_⟩
      exact Eq.trans (by ring) ht
  · intro i j x y z p q d A B
    refine ⟨par A.1 B.1,Or.inr ?_⟩
    intro k u v w h
    rcases A.2 with a|a
    · rcases B.2 with b|b
      · obtain ⟨rfl,f,g,e,rfl,rfl,rfl⟩ := a
        obtain ⟨rfl,r,s,t,rfl,rfl,rfl⟩ := b
        refine ⟨k,u,v,w,e*t,g*s,f*(s+t)+(g+e)*r,g*t+e*s,by omega,h,?_⟩
        simp only [map_mul,map_add]
        ring
      · obtain ⟨m,g,f,e,l,r,s,t,eq,he,ht⟩ := b _ _ _ _ (par A.1 h)
        refine ⟨m,g,f,e,l,r,s,t,by omega,he,?_⟩
        exact Eq.trans (by ring) ht
    · obtain ⟨m,g,f,e,l,r,s,t,eq,he,ht⟩ := a _ _ _ _ (par B.1 h)
      refine ⟨m,g,f,e,l,r,s,t,by omega,he,?_⟩
      exact Eq.trans (by ring) ht

set_option maxHeartbeats 1400000 in
theorem mixed_form
    (i : ℕ) (M : ℕ[X] → ℕ[X] → ℤ)
    (hm : M = fun f g =>
      2*(f.coeff (i+1):ℤ)*g.coeff (i+2) -
      (f.coeff i:ℤ)*g.coeff (i+3) - (g.coeff (i+1):ℤ)*f.coeff (i+2))
    (T A B : ℕ[X]) (l r s t : ℕ)
    (h1 : 0 ≤ M T (A+B))
    (h2 : ∀ V, V=A ∨ V=B ∨ V=T → 0 ≤ M T V + M V (A+B)) :
    let W := C r * A + C s * B + C t * T
    0 ≤ M W W → 0 ≤ M (C l*T+W) (C l*(A+B)+W) := by
  have addL (a b c : ℕ[X]) : M (a+b) c = M a c + M b c := by
    simp only [hm,coeff_add,Nat.cast_add]
    ring
  have addR (a b c : ℕ[X]) : M a (b+c) = M a b + M a c := by
    simp only [hm,coeff_add,Nat.cast_add]
    ring
  have mulL (k : ℕ) (a b : ℕ[X]) : M (C k*a) b = (k:ℤ)*M a b := by
    simp only [hm,coeff_C_mul,Nat.cast_mul]
    ring
  have mulR (k : ℕ) (a b : ℕ[X]) : M a (C k*b) = (k:ℤ)*M a b := by
    simp only [hm,coeff_C_mul,Nat.cast_mul]
    ring
  intro W hw
  have hx : 0 ≤ M T W + M W (A+B) := by
    have e : M T W + M W (A+B) =
        (r:ℤ)*(M T A + M A (A+B)) + (s:ℤ)*(M T B + M B (A+B)) +
        (t:ℤ)*(M T T + M T (A+B)) := by
      dsimp only [W]
      rw [addR,addR,addL,addL,mulR,mulR,mulR,mulL,mulL,mulL]
      ring
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (h2 A (.inl rfl)))
      (mul_nonneg (Int.natCast_nonneg _) (h2 B (.inr (.inl rfl)))))
      (mul_nonneg (Int.natCast_nonneg _) (h2 T (.inr (.inr rfl))))
  rw [addL,addR (C l*T),addR W (C l*(A+B)) W,mulL,mulL,mulR,mulR]
  linarith only [hw,mul_nonneg (Int.natCast_nonneg l) hx,
    mul_nonneg (sq_nonneg (l:ℤ)) h1]

theorem mixed_diagonal (i : ℕ) (W : ℕ[X])
    (h0 : ∀ j, W.coeff j = 0 → W.coeff (j+1) = 0)
    (h1 : W.coeff i*W.coeff (i+2) ≤ W.coeff (i+1)^2)
    (h2 : W.coeff (i+1)*W.coeff (i+3) ≤ W.coeff (i+2)^2) :
    0 ≤ 2*(W.coeff (i+1):ℤ)*W.coeff (i+2) -
      (W.coeff i:ℤ)*W.coeff (i+3) - (W.coeff (i+1):ℤ)*W.coeff (i+2) := by
  suffices hh : W.coeff i*W.coeff (i+3) ≤ W.coeff (i+1)*W.coeff (i+2) by
    have hh' := Int.ofNat_le.mpr hh
    push_cast at hh'
    linarith only [hh']
  by_cases h : W.coeff (i+2) = 0
  · rw [h0 _ h]
    simp
  have p : 0 < W.coeff (i+2) := Nat.pos_of_ne_zero h
  have q : 0 < W.coeff (i+1) := Nat.pos_of_ne_zero (fun e => h (h0 _ e))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W.coeff (i+1)*W.coeff (i+2) by positivity)
  linarith only [Nat.mul_le_mul h1 h2]

theorem combine_lc (i : ℕ) (f u v : ℕ[X]) (hf : f = u+X*v)
    (hu : u.coeff (i+1)*u.coeff (i+3) ≤ u.coeff (i+2)^2)
    (hv : v.coeff i*v.coeff (i+2) ≤ v.coeff (i+1)^2)
    (hm : 0 ≤ 2*(v.coeff (i+1):ℤ)*u.coeff (i+2) -
      (v.coeff i:ℤ)*u.coeff (i+3) - (u.coeff (i+1):ℤ)*v.coeff (i+2)) :
    f.coeff (i+1)*f.coeff (i+3) ≤ f.coeff (i+2)^2 := by
  rw [hf]
  simp only [coeff_add,coeff_X_mul]
  apply Int.ofNat_le.mp
  have h1 := Int.ofNat_le.mpr hu
  have h2 := Int.ofNat_le.mpr hv
  push_cast at h1 h2 ⊢
  linarith only [hm,h1,h2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2007.08565.R2.lean (via LTS Wiki)
-- The following extraction adapts extract_series by @Cameron-Lyons to the
-- class generated by arbitrary constant terminals and only S and P.
set_option maxHeartbeats 2000000 in
theorem graph_to_scalar
    (U : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop)
    (hU : U = fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z)
    (G : Network) :
    let count := Network.rec (motive := fun _ => ℕ × ℕ) (1,0)
      (fun _ _ r s => (r.1+s.1,r.2+s.2))
      (fun _ _ r s => (r.1+s.1,r.2+s.2+1))
    ∃ (s : ℕ) (x y z : ℕ[X]), U (count G).2 x y z ∧
       (count G).1 = (count G).2 + s ∧
       complementPolynomial G = (X+2)^s * (x+z) := by
  intro count
  have leaf : U 0 0 0 1 := by
    rw [hU]
    intro V e _ _
    simpa using e 0 0 1
  let enc := fun (s : ℕ) (x y z : ℕ[X]) =>
    RatioCounts.mk ((X+2)^s*((X+2)*x+z)) ((X+2)^s*((X+1)*y)) ((X+2)^s*z)
  have rep (A : Network) : ∃ s x y z, U (count A).2 x y z ∧
      (count A).1 = (count A).2+(s+1) ∧ ratioCounts A = enc s x y z := by
    induction A with
    | edge => exact ⟨0,0,0,1,leaf,rfl,by simp [ratioCounts,enc]⟩
    | series A B ha hb =>
      obtain ⟨i,x,y,z,hx,hi,he⟩ := ha
      obtain ⟨j,u,v,w,hu,hj,hf⟩ := hb
      refine ⟨i+j+1,x*u,y*(u+w)+(x+z)*v,x*w+z*u+z*w,?_,?_,?_⟩
      · rw [hU] at hx hu ⊢
        exact fun V e S L => S (hx V e S L) (hu V e S L)
      · change (count A).1+(count B).1 = (count A).2+(count B).2+(i+j+1+1)
        omega
      · rw [ratioCounts,he,hf]
        simp only [enc,seriesCounts,finiteRatioCount,pow_add,pow_one,RatioCounts.mk.injEq]
        exact ⟨by ring,by ring,by ring⟩
    | parallel A B ha hb =>
      obtain ⟨i,x,y,z,hx,hi,he⟩ := ha
      obtain ⟨j,u,v,w,hu,hj,hf⟩ := hb
      refine ⟨i+j,(X+1)*(x*(v+w)+(y+z)*u)+z*w,(X+1)*y*v+z*w,
        (X+1)*(y*w+z*v)+X*z*w,?_,?_,?_⟩
      · rw [hU] at hx hu ⊢
        exact fun V e S L => L (hx V e S L) (hu V e S L)
      · change (count A).1+(count B).1 = (count A).2+(count B).2+1+(i+j+1)
        omega
      · rw [ratioCounts,he,hf]
        simp only [enc,reverseRatio,seriesCounts,finiteRatioCount,pow_add,RatioCounts.mk.injEq]
        exact ⟨by ring,by ring,by ring⟩
  obtain ⟨s,x,y,z,hx,hs,he⟩ := rep G
  refine ⟨s+1,x,y,z,hx,hs,?_⟩
  rw [complementPolynomial,he]
  simp only [finiteRatioCount,enc,pow_succ]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2007.08565.R2.lean (via LTS Wiki)
-- Credit: @Cameron-Lyons
theorem lc_shift (f : ℕ[X])
    (hn : ∀ i, f.coeff i = 0 → f.coeff (i+1) = 0)
    (hl : ∀ i, 0 < i → f.coeff (i-1)*f.coeff (i+1) ≤ f.coeff i^2) :
    ∀ i, 0 < i → ((X+2)*f).coeff (i-1)*((X+2)*f).coeff (i+1) ≤
      ((X+2)*f).coeff i^2 := by
  have ht (i : ℕ) : ((X+2)*f).coeff (i+1) = f.coeff i + 2*f.coeff (i+1) := by
    simp only [add_mul,coeff_add,coeff_X_mul,two_mul]
  have h0 : ((X+2)*f).coeff 0 = 2*f.coeff 0 := by simp [add_mul,two_mul]
  intro i hi
  cases i with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one,ht (k+1),ht k]
    have he : f.coeff k * f.coeff (k+2) ≤ f.coeff (k+1)^2 := hl (k+1) (by omega)
    cases k with
    | zero => rw [h0]; nlinarith
    | succ k =>
      rw [ht]
      have ha : f.coeff k * f.coeff (k+2) ≤ f.coeff (k+1)^2 := hl (k+1) (by omega)
      have hb : f.coeff k * f.coeff (k+3) ≤ f.coeff (k+1)*f.coeff (k+2) := by
        by_cases hz : f.coeff (k+2) = 0
        · rw [hn _ hz]; simp
        have hp : 0 < f.coeff (k+1) := Nat.pos_of_ne_zero fun h => hz (hn _ h)
        have hq : 0 < f.coeff (k+2) := Nat.pos_of_ne_zero hz
        apply Nat.le_of_mul_le_mul_left _ (show 0 < f.coeff (k+1)*f.coeff (k+2) by positivity)
        nlinarith only [Nat.mul_le_mul ha he]
      nlinarith only [ha,he,hb]

theorem lc_pow (f : ℕ[X]) (s : ℕ)
    (hn : ∀ i, f.coeff i = 0 → f.coeff (i+1) = 0)
    (hl : ∀ i, 0 < i → f.coeff (i-1)*f.coeff (i+1) ≤ f.coeff i^2) :
    ∀ i, 0 < i → ((X+2)^s*f).coeff (i-1)*((X+2)^s*f).coeff (i+1) ≤
      ((X+2)^s*f).coeff i^2 := by
  induction s generalizing f with
  | zero => simpa
  | succ s ih =>
    rw [pow_succ,mul_assoc]
    apply ih _ _ (lc_shift f hn hl)
    intro i hi
    have e (j : ℕ) : ((X+2)*f).coeff (j+1) = f.coeff j + 2*f.coeff (j+1) := by
      simp only [add_mul,coeff_add,coeff_X_mul,two_mul]
    have hf : f.coeff i = 0 := by
      cases i with
      | zero =>
        simp [add_mul,two_mul] at hi
        omega
      | succ j =>
        rw [e] at hi
        omega
    rw [e,hf,hn _ hf]

theorem lift_certificate (n : ℕ) (f : ℕ[X]) (s : ℕ)
    (h : let g := f.map (Nat.castRingHom ℤ)
         let d := (n : ℤ[X])*g - (X+1)*derivative g
         ∀ i, 0 ≤ d.coeff i ∧ 0 ≤ ((X+2)*derivative g - (n : ℤ[X])*g).coeff i ∧
          0 ≤ ((X+2)*derivative d - (n : ℤ[X])*d+d).coeff i) :
    let g := ((X+2)^s*f).map (Nat.castRingHom ℤ)
    let d := ((n+s : ℕ) : ℤ[X])*g - (X+1)*derivative g
    ∀ i, 0 ≤ d.coeff i ∧ 0 ≤ ((X+2)*derivative g - ((n+s : ℕ) : ℤ[X])*g).coeff i ∧
      0 ≤ ((X+2)*derivative d - ((n+s : ℕ) : ℤ[X])*d+d).coeff i := by
  let P : ℤ[X] → Prop := fun u => ∀ i, 0 ≤ u.coeff i
  have plus : ∀ {a b}, P a → P b → P (a+b) := by
    intro a b ha hb i
    rw [coeff_add]
    exact add_nonneg (ha i) (hb i)
  have prod : ∀ {a}, P a → P ((X+2)*a) := by
    intro a ha i
    rw [add_mul,two_mul,coeff_add,coeff_add]
    apply add_nonneg _ (add_nonneg (ha _) (ha _))
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul]; exact ha i
  induction s with
  | zero => rw [pow_zero,one_mul,Nat.add_zero]; exact h
  | succ s ih =>
    let g := ((X+2)^s*f).map (Nat.castRingHom ℤ)
    let m := ((n+s : ℕ) : ℤ[X])
    let d := m*g-(X+1)*derivative g
    let a := (X+2)*derivative g-m*g
    let b := (X+2)*derivative d-m*d+d
    have pg : P g := by intro i; dsimp only [g]; rw [coeff_map]; exact Int.natCast_nonneg _
    have pd : P d := fun i => (ih i).1
    have pa : P a := fun i => (ih i).2.1
    have pb : P b := fun i => (ih i).2.2
    rw [pow_succ',mul_assoc,Polynomial.map_mul,Polynomial.map_add,map_X,Polynomial.map_ofNat]
    intro u v i
    have em : ((n+s.succ:ℕ):ℤ[X]) = m+1 := by simp [m,add_assoc]
    have eu : u = (X+2)*g := rfl
    have ev : v = (X+2)*d+g := by
      dsimp only [v,d]
      rw [em,eu,derivative_mul,map_add,derivative_X,derivative_ofNat]
      ring
    have ea : (X+2)*derivative u-((n+s.succ:ℕ):ℤ[X])*u = (X+2)*a := by
      dsimp only [a]
      rw [em,eu,derivative_mul,map_add,derivative_X,derivative_ofNat]
      ring
    have eb : (X+2)*derivative v-((n+s.succ:ℕ):ℤ[X])*v+v = (X+2)*b+a := by
      dsimp only [b,a]
      rw [em,ev,map_add,derivative_mul,map_add,derivative_X,derivative_ofNat]
      ring
    rw [ea,eb,ev]
    exact ⟨plus (prod pd) pg i,prod pa i,plus (prod pb) pa i⟩

theorem full_curvature {n : ℕ} (f : ℕ[X]) (h :
    let g := f.map (Nat.castRingHom ℤ)
    let d := (n : ℤ[X])*g - (X+1)*derivative g
    ∀ i, 0 ≤ d.coeff i ∧ 0 ≤ ((X+2)*derivative g - (n : ℤ[X])*g).coeff i ∧
      0 ≤ ((X+2)*derivative d - (n : ℤ[X])*d+d).coeff i) :
    ∀ i, 0 < i → i < n →
      8*(i+1)*(n-i+1)*f.coeff (i-1)*f.coeff (i+1) ≤
        9*i*(n-i)*f.coeff i^2 := by
  have L := extract_bounds n f h
  intro i hi hin
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have qb := quadratic_bound (show 1 < (n:ℤ)-k by omega)
    (show 0 < (k:ℤ)+1 by omega) (L k).2.2
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [Nat.succ_sub_one]
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_add,Nat.cast_sub hin.le]
  push_cast [hin.le]
  linarith only [qb]

/-- Unconditional result for actual graphs. The count records the number
of edges and parallel joins. In particular this proves log-concavity for
at most 32 parallel joins and within eight of either end in every size. -/
theorem graph_cases (G : Network) :
    let count := Network.rec (motive := fun _ => ℕ × ℕ) (1,0)
      (fun _ _ r s => (r.1+s.1,r.2+s.2))
      (fun _ _ r s => (r.1+s.1,r.2+s.2+1))
    let n := (count G).1
    let d := (count G).2
    let f := complementPolynomial G
    ∀ j : ℕ, 0 < j → j < n →
      8*(j+1)*(n-j+1)*f.coeff (j-1)*f.coeff (j+1) ≤ 9*j*(n-j)*f.coeff j^2 ∧
      (d ≤ 32 ∨ j*(n-j) ≤ 8*(n+1) →
        f.coeff (j-1)*f.coeff (j+1) ≤ f.coeff j^2) := by
  intro count n d f j hj hjn
  let U := fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z
  obtain ⟨s,x,y,z,h,hs,he⟩ := graph_to_scalar U rfl G
  change U d x y z at h
  change n = d+s at hs
  change f = (X+2)^s*(x+z) at he
  have hb := scalar_bounds U rfl h 0 1 0
  simp only [map_zero,map_one,add_zero,zero_add,mul_one,mul_zero] at hb
  have hu := lift_certificate d (x+z) s hb
  rw [← hs,← he] at hu
  have hq := full_curvature f hu j hj hjn
  refine ⟨hq,?_⟩
  rintro (hd|hr)
  · have hg := scalar_curvature U rfl h 0 1 0
    simp only [map_zero,map_one,add_zero,zero_add,mul_one,mul_zero] at hg
    rw [he]
    apply lc_pow (x+z) s hg.1 _ j hj
    intro k hk
    by_cases kd : k < d
    · apply ordinary_range hk kd (hg.2.2 k hk kd)
      by_contra! ht
      have := (outside_range kd ht).1
      omega
    · rw [hg.2.1 _ (show d < k+1 by omega)]
      simp
  · exact ordinary_range hj hjn hq hr

/-- Only unmodified series and parallel joins are used to generate the
branch. It has n parallel nodes, with one further parallel join to attach.
The first estimate concerns the projections T and A+B of this branch. -/
def H1 : Prop :=
  let U := fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z
  ∀ n x y z, U n x y z →
    let A := x+z
    let B := y+z
    let T := x+y+z
    (∀ r s t : ℕ,
      let f := C r*A + C s*B + C t*T
      ∀ j : ℕ, 0 < j → f.coeff (j-1)*f.coeff (j+1) ≤ f.coeff j^2) →
    ∀ i : ℕ, 32 ≤ n → 7 ≤ i → i+10 ≤ n →
      8*(n+2) < (i+2)*(n+1-(i+2)) →
      let M := fun f g : ℕ[X] =>
        2*(f.coeff (i+1):ℤ)*g.coeff (i+2) -
        (f.coeff i:ℤ)*g.coeff (i+3) - (g.coeff (i+1):ℤ)*f.coeff (i+2)
      0 ≤ M T (A+B)

/-- A mixed estimate for each of three projections of a single branch.
The log-concavity premise in both steps is available by induction on the
number of parallel joins. The index restrictions are unconditional. -/
def H2 : Prop :=
  let U := fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z
  ∀ n x y z, U n x y z →
    let A := x+z
    let B := y+z
    let T := x+y+z
    (∀ r s t : ℕ,
      let f := C r*A + C s*B + C t*T
      ∀ j : ℕ, 0 < j → f.coeff (j-1)*f.coeff (j+1) ≤ f.coeff j^2) →
    ∀ i : ℕ, 32 ≤ n → 7 ≤ i → i+10 ≤ n →
      8*(n+2) < (i+2)*(n+1-(i+2)) →
      let M := fun f g : ℕ[X] =>
        2*(f.coeff (i+1):ℤ)*g.coeff (i+2) -
        (f.coeff i:ℤ)*g.coeff (i+3) - (g.coeff (i+1):ℤ)*f.coeff (i+2)
      ∀ V, V=A ∨ V=B ∨ V=T → 0 ≤ M T V + M V (A+B)

set_option maxHeartbeats 6200000 in
theorem scalar_lc (h1 : H1) (h2 : H2)
    (U : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop)
    (hU : U = fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z)
    {n : ℕ} {x y z : ℕ[X]} (h : U n x y z) (a b c : ℕ) :
    let f := x*(C b+C c) + y*(C a+C c) + z*(C a+C b+C c)
    ∀ j : ℕ, 0 < j → f.coeff (j-1)*f.coeff (j+1) ≤ f.coeff j^2 := by
  induction n using Nat.strong_induction_on generalizing x y z a b c with
  | h n ih =>
    intro f j hj
    obtain ⟨_,hz,hc⟩ := scalar_curvature U hU h a b c
    by_cases hjn : j < n
    · by_cases hr : j*(n-j) ≤ 8*(n+1)
      · exact ordinary_range hj hjn (hc j hj hjn) hr
      have hcut := lt_of_not_ge hr
      obtain ⟨hn,hl,hh⟩ := outside_range hjn hcut
      rcases find_bottom U hU h with constant|bottom
      · exact False.elim (by have := constant.1; omega)
      have h0 : U 0 (C a) (C b) (C c) := by
        rw [hU]
        exact fun _ e _ _ => e a b c
      obtain ⟨m,p,q,d,l,r,s,t,hm,hb,he⟩ := bottom _ _ _ _ h0
      rw [add_zero] at hm
      obtain ⟨i,hi⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
      subst j
      let A := p+d
      let B := q+d
      let T := p+q+d
      let W := C r*A + C s*B + C t*T
      let u := C l*(A+B)+W
      let v := C l*T+W
      have heq (r s t : ℕ) :
          C r*A+C s*B+C t*T =
            p*(C r+C t)+q*(C s+C t)+d*(C s+C r+C t) := by
        dsimp only [A,B,T]
        ring
      have lc (r s t : ℕ) :
          let w := C r*A + C s*B + C t*T
          ∀ j : ℕ, 0 < j → w.coeff (j-1)*w.coeff (j+1) ≤ w.coeff j^2 := by
        rw [heq]
        exact ih m (by omega) hb s r t
      have ul : u.coeff (i+1)*u.coeff (i+3) ≤ u.coeff (i+2)^2 := by
        have eq : u = C (r+l)*A + C (s+l)*B + C t*T := by
          simp only [u,W,map_add]
          ring
        rw [eq]
        exact lc (r+l) (s+l) t (i+2) (by omega)
      have vl : v.coeff i*v.coeff (i+2) ≤ v.coeff (i+1)^2 := by
        have eq : v = C r*A+C s*B+C (t+l)*T := by
          simp only [v,W,map_add]
          ring
        rw [eq]
        exact lc r s (t+l) (i+1) (by omega)
      have wn : ∀ j, W.coeff j = 0 → W.coeff (j+1) = 0 := by
        dsimp only [W]
        rw [heq]
        exact (scalar_curvature U hU hb s r t).1
      let M := fun f g : ℕ[X] =>
        2*(f.coeff (i+1):ℤ)*g.coeff (i+2) -
        (f.coeff i:ℤ)*g.coeff (i+3) - (g.coeff (i+1):ℤ)*f.coeff (i+2)
      have cm : 8*(m+2) < (i+2)*(m+1-(i+2)) := by rw [hm] at hcut; exact hcut
      have h1' : 0 ≤ M T (A+B) := by
        rw [hU] at hb
        exact h1 m p q d hb lc i (by omega) (by omega) (by omega) cm
      have h2' : ∀ V, V=A ∨ V=B ∨ V=T → 0 ≤ M T V + M V (A+B) := by
        rw [hU] at hb
        exact h2 m p q d hb lc i (by omega) (by omega) (by omega) cm
      have ww : 0 ≤ M W W := mixed_diagonal i W wn
        (lc r s t (i+1) (by omega)) (lc r s t (i+2) (by omega))
      exact combine_lc i f u v he ul vl (mixed_form i M rfl T A B l r s t h1' h2' ww)
    · have hzero : f.coeff (j+1) = 0 := hz _ (by omega)
      rw [hzero]
      simp

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_08565.main := by
  intro h1 h2 G f j hj _
  let count := Network.rec (motive := fun _ => ℕ × ℕ) (1,0)
    (fun _ _ r s => (r.1+s.1,r.2+s.2))
    (fun _ _ r s => (r.1+s.1,r.2+s.2+1))
  by_cases he : j < (count G).1 ∧
      ((count G).2 ≤ 32 ∨ j*((count G).1-j) ≤ 8*((count G).1+1))
  · exact (graph_cases G j hj he.1).2 he.2
  let U := fun n x y z =>
      ∀ V : ℕ → ℕ[X] → ℕ[X] → ℕ[X] → Prop,
        (∀ a b c : ℕ, V 0 (C a) (C b) (C c)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j) (x*u) (y*(u+w)+(x+z)*v) (x*w+z*u+z*w)) →
        (∀ {i j x y z u v w}, V i x y z → V j u v w →
          V (i+j+1) ((X+1)*(x*(v+w)+(y+z)*u)+z*w) ((X+1)*y*v+z*w)
            ((X+1)*(y*w+z*v)+X*z*w)) → V n x y z
  obtain ⟨s,x,y,z,h,_,hf⟩ := graph_to_scalar U rfl G
  have nh := (scalar_curvature U rfl h 0 1 0).1
  have hl := scalar_lc h1 h2 U rfl h 0 1 0
  simp only [map_zero,map_one,add_zero,zero_add,mul_one,mul_zero] at nh hl
  dsimp only [f]
  rw [hf]
  exact lc_pow (x+z) s nh hl j hj

end OMA.R_arxiv_2007_08565_R3
