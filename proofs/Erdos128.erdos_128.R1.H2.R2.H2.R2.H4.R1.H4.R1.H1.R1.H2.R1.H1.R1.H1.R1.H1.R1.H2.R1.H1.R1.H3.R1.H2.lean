import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Credit: @yi908478-oss
/-
A parity-free proof for the weighted seven-cycle with arbitrary center.
For the larger first root I reuse the rational argument of #395249 below.
For a first root at most one quarter, the new part treats all second roots
at once. The small-order and sparse-edge splits of #393150 are unnecessary.

The first trial uses a maximal independent triple and its complement.
The next two move one of the remaining adjacent vertices into the triple.
Deleting a minimum-mass vertex and testing the two alternating triples
gives a fourth inequality. The support G depends on both the excess D of
the root sum over 1/2 and the mass d outside the maximal triple.

For t at most 1/4, the first trial suffices. Otherwise, use weights
(1-t)/2, σu, σv and the remaining weight, with σ = 3/5 or 5/7.
After an energy estimate, the parameter triangle splits into two smaller
triangles. Homogenizing gives quartics whose quadratic coefficients in
the residual masses are nonnegative by explicit squares of differences.
The four block lemmas check these identities over the rationals.

The affine support argument builds on my #400791 and #400920.
The normalization adapts @bigdegenenergy's #393591 (Apache-2.0).
This proof concerns only the stated seven-cycle configuration.
-/

/-
Adapted from the mass normalization and quadratic-form computation of
@bigdegenenergy's Erdős 128 reduction #393591 (Apache-2.0).
Here only half-mass cuts are used. The integer cut threshold is bounded
above by the rational half, so no parity or degree assumption is needed.
-/

open scoped BigOperators

namespace WideNormalize

def RationalBound : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  93/500 < a → a ≤ b → a ≤ 1/4 → b < 69/200 → 1/2 < a+b → a+b+(∑ j,s j) = 1 →
  (∀ j,0 < s j) → b < s 0+s 2+s 4 → (∀ j,s j+s (j+2)+s (j+4) ≤ s 0+s 2+s 4) →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ 1/9 →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) → 1/2 ≤ a*u+b*v+∑ j,s j*w j →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)) →
  False

end WideNormalize

namespace WideTrial

def Costly (a b z : ℚ) (s L R : Fin 7 → ℚ) : Prop :=
  ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
    (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
    1/2 ≤ a*u+b*v+∑ j, s j*w j →
    1/50 < z*u*v+(∑ j, L j*w j)*u+(∑ j, R j*w j)*v+∑ j, s j*s (j+1)*w j*w (j+1)

-- Scalar trials from the joint cut argument.
/-- The cost test with the weights on the cycle already fixed. -/
def Test (a b z h A B c : ℚ) : Prop :=
  ∀ u v : ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    1/2 ≤ a*u + b*v + h → 1/50 < z*u*v + A*u + B*v + c

lemma swap {a b z h A B c : ℚ} (T : Test a b z h A B c) :
    Test b a z h B A c := by
  intro u v hu hv hm
  linarith only [T v u hv hu (by linarith only [hm])]

/-- Prescribe the weight on the second part and top up with the first. -/
lemma topUp {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (v : ℚ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hd : 0 ≤ 1/2-h-b*v ∧ 1/2-h-b*v ≤ a) :
    (1/50 - (B*v+c))*a < (z*v+A)*(1/2-h-b*v) := by
  let d := 1/2-h-b*v
  have hu : 0 ≤ d/a ∧ d/a ≤ 1 :=
    ⟨div_nonneg hd.1 ha.le, (div_le_iff₀ ha).mpr (by rw [one_mul]; exact hd.2)⟩
  have hm : 1/2 ≤ a*(d/a) + b*v + h := by
    rw [mul_div_cancel₀ _ ha.ne']
    dsimp [d]
    linarith
  apply (lt_div_iff₀ ha).mp
  rw [mul_div_assoc]
  linarith only [T (d/a) v hu hv hm]

/-- The two trials that use only one external part each. -/
lemma single {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ 1/2-h ∧ 1/2-h ≤ a) :
    (a+b)*(1/50-c) < (1/2-h)*(A+B) := by
  have p := topUp T ha 0 (by norm_num) (by simpa using hd)
  have q := topUp (swap T) (ha.trans_le hab) 0 (by norm_num)
    (by simpa using And.intro hd.1 (hd.2.trans hab))
  linarith only [p, q]

/-- The two trials which include one external part in full. -/
lemma both {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (hab : a ≤ b) (hd : b ≤ 1/2-h ∧ 1/2-h ≤ a+b) :
    (a+b)*(1/50-c) < (1/2-h)*(A+B) + (2*(1/2-h)-(a+b))*z := by
  have p := topUp T ha 1 (by norm_num) (by constructor <;> linarith [hd.1, hd.2])
  have q := topUp (swap T) (ha.trans_le hab) 1 (by norm_num)
    (by constructor <;> linarith [hd.1, hd.2])
  linarith only [p, q]

def mark (I : Finset (Fin 7)) (j : Fin 7) : ℚ := if j ∈ I then 1 else 0

def edges (s : Fin 7 → ℚ) (I : Finset (Fin 7)) : ℚ :=
  ∑ j, s j*s (j+1)*mark I j*mark I (j+1)

def basis (t Z : ℚ) : ℚ := 1/50/(t*(1-t))+t*Z/(1-t)

private lemma mass (I : Finset (Fin 7)) (f : Fin 7 → ℚ) :
    (∑ j, f j*mark I j) = ∑ j ∈ I, f j := by
  simp only [mark, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem_eq]

private lemma trial {a b z : ℚ} {s L R : Fin 7 → ℚ} (I : Finset (Fin 7))
    (hc : Costly a b z s L R) :
    Test a b z (∑ j ∈ I, s j) (∑ j ∈ I, L j) (∑ j ∈ I, R j) (edges s I) := by
  have hw (j : Fin 7) : 0 ≤ mark I j ∧ mark I j ≤ 1 := by
    unfold mark
    split <;> norm_num
  intro u v hu hv
  simpa only [mass, edges] using hc u v (mark I) hu hv hw

private lemma combine {t Z z x y p q : ℚ} (ht : 0 < t) (ht' : 0 < 1-t)
    (hz : Z ≤ z) (h : 1/50-p < t*x) (h' : 1/50-q < (1-t)*y + (1-2*t)*z) :
    basis t Z - p/t - q/(1-t) < z+x+y := by
  have h₁ : (1/50-p)/t < x := (div_lt_iff₀ ht).mpr (by linarith only [h])
  have h₂ : (1/50-q+t*Z)/(1-t) < z+y :=
    (div_lt_iff₀ ht').mpr (by linarith only [h', mul_le_mul_of_nonneg_left hz ht.le])
  have he : basis t Z - p/t - q/(1-t) = (1/50-p)/t + (1/50-q+t*Z)/(1-t) := by
    unfold basis
    field_simp
    ring
  rw [he]
  linarith only [h₁, h₂]

/-- Combine two one-part trials on I and two full-part trials on its complement. -/
theorem bound {a b z Z t : ℚ} {s L R : Fin 7 → ℚ} (I : Finset (Fin 7))
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (hte : (a+b)*t = 1/2-(∑ j ∈ I, s j)) (htb : (a+b)*t ≤ a)
    (hs : a+b+(∑ j, s j) = 1) (hz : Z ≤ z) (hc : Costly a b z s L R) :
    (∑ j, s j*s (j+1)) + basis t Z - edges s I/t - edges s Iᶜ/(1-t) <
      z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) := by
  have hb := ha.trans_le hab
  have hA := add_pos ha hb
  have hp := mul_pos hA ht
  have ht' : 0 < 1-t := by
    apply (mul_lt_mul_iff_right₀ hA).mp
    linarith only [htb, hb]
  have hce : (a+b)*(1-t) = 1/2-(∑ j ∈ Iᶜ, s j) := by
    linarith only [hs, hte, Finset.sum_add_sum_compl I s]
  have first : 1/50-edges s I < t*((∑ j ∈ I, L j)+(∑ j ∈ I, R j)) := by
    have h := single (trial I hc) ha hab (by constructor <;> linarith only [hte, hp, htb])
    rw [← hte] at h
    apply (mul_lt_mul_iff_right₀ hA).mp
    linarith only [h]
  have second : 1/50-edges s Iᶜ <
      (1-t)*((∑ j ∈ Iᶜ, L j)+(∑ j ∈ Iᶜ, R j)) + (1-2*t)*z := by
    have h := both (trial Iᶜ hc) ha hab (by constructor <;> linarith only [hce, hp, htb])
    rw [← hce] at h
    apply (mul_lt_mul_iff_right₀ hA).mp
    linarith only [h]
  linarith only [combine ht ht' hz first second, Finset.sum_add_sum_compl I L,
    Finset.sum_add_sum_compl I R]

private lemma edges_seven (s : Fin 7 → ℚ) (I : Finset (Fin 7)) :
    edges s I =
      s 0*s 1*mark I 0*mark I 1 + s 1*s 2*mark I 1*mark I 2 +
      s 2*s 3*mark I 2*mark I 3 + s 3*s 4*mark I 3*mark I 4 +
      s 4*s 5*mark I 4*mark I 5 + s 5*s 6*mark I 5*mark I 6 +
      s 6*s 0*mark I 6*mark I 0 :=
  Fin.sum_univ_seven (fun j => s j*s (j+1)*mark I j*mark I (j+1))

/-- Start with {0,2,4}, then add either endpoint of the sole complementary edge. -/
theorem triple {a b z Z t u v : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hte : (a+b)*t = 1/2-(s 0+s 2+s 4))
    (hue : (a+b)*u = (a+b)*t-s 5) (hve : (a+b)*v = (a+b)*t-s 6)
    (htb : (a+b)*t ≤ a) (hub : (a+b)*u ≤ a) (hvb : (a+b)*v ≤ a)
    (hs : a+b+(∑ j, s j) = 1) (hz : Z ≤ z) (hc : Costly a b z s L R) :
    (∑ j, s j*s (j+1)) + basis t Z - s 5*s 6/(1-t) <
      z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) ∧
    (∑ j, s j*s (j+1)) + basis u Z - s 4*s 5/u <
      z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) ∧
    (∑ j, s j*s (j+1)) + basis v Z - s 6*s 0/v <
      z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) := by
  let I : Finset (Fin 7) := {0,2,4}
  have m : (a+b)*t = 1/2-(∑ j ∈ I, s j) := by
    unfold I
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith only [hte]
  have m₅ : (a+b)*u = 1/2-(∑ j ∈ insert 5 I, s j) := by
    rw [Finset.sum_insert (by unfold I; decide)]
    linarith only [m, hue]
  have m₆ : (a+b)*v = 1/2-(∑ j ∈ insert 6 I, s j) := by
    rw [Finset.sum_insert (by unfold I; decide)]
    linarith only [m, hve]
  have e : edges s I = 0 := by simp [edges_seven, mark, I]
  have ec : edges s Iᶜ = s 5*s 6 := by simp [edges_seven, mark, I]
  have f : edges s (insert 5 I) = s 4*s 5 := by simp [edges_seven, mark, I]
  have fc : edges s (insert 5 I)ᶜ = 0 := by simp [edges_seven, mark, I]
  have g : edges s (insert 6 I) = s 6*s 0 := by simp [edges_seven, mark, I]
  have gc : edges s (insert 6 I)ᶜ = 0 := by simp [edges_seven, mark, I]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [e, ec, zero_div, sub_zero] using bound I ha hab ht m htb hs hz hc
  · simpa only [f, fc, zero_div, sub_zero] using bound (insert 5 I) ha hab hu m₅ hub hs hz hc
  · simpa only [g, gc, zero_div, sub_zero] using bound (insert 6 I) ha hab hv m₆ hvb hs hz hc

end WideTrial

namespace WideSupport

private lemma quadratic (b t c x : ℚ) (hb : 0 < b) (hd : t^2 ≤ 4*b*c) :
    0 ≤ b*x^2-t*x+c := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*b by linarith only [hb])
  linarith only [sq_nonneg (2*b*x-t), hd]

-- The two outer trials have the same discriminant at z = Z.
private lemma outer {x z M G Z : ℚ} (i γ : ℚ)
    (hx : 0 < x) (hz : Z ≤ z) (hB : 0 < G+Z)
    (ht : 1/50 + γ*z < x*(M+i*z))
    (hd : (G+i*Z)^2 ≤ 4*(G+Z)*(1/50+γ*Z))
    (hs : 0 ≤ 7/5*x^2-(i+1/3)*x+γ) :
    G-(G+Z)*x+(1/3-7*x/5)*(z-Z) < M := by
  have hq := quadratic (G+Z) (G+i*Z) (1/50+γ*Z) x hB hd
  apply (mul_lt_mul_iff_right₀ hx).mp
  linarith only [ht, hq, mul_nonneg hs (sub_nonneg.mpr hz)]

-- Keep the factor (a+b)*x-a in the mixed trial until after subtraction.
private lemma middle {a b z x G Z M : ℚ}
    (pb : 0 < b) (hr : b/2 ≤ a) (hx : 0 < x) (hx' : x ≤ 1)
    (hz : Z ≤ z) (hm : b*(G-4*(1/50)) ≤ a*Z)
    (ht : (1/50)*b < b*x*M+x*((a+b)*x-a)*z) :
    G-(G+Z)*x+(1/3-7*x/5)*(z-Z) < M := by
  have hq : 0 ≤ b/50-(b*G-a*Z)*x*(1-x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hx.le (sub_nonneg.mpr hx')),
      mul_nonneg pb.le (sq_nonneg (1-2*x))]
  have hs : 0 ≤ a-(a+b)*x-b*(1/3-7*x/5) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx'),
      mul_nonneg pb.le (show 0 ≤ 1/6-x/10 by linarith only [hx'])]
  apply (mul_lt_mul_iff_right₀ (mul_pos pb hx)).mp
  linarith only [ht, hq, mul_nonneg (mul_nonneg hx.le hs) (sub_nonneg.mpr hz)]

theorem lower {a b z h U V x G Z : ℚ} (T : WideTrial.Test a b z h U V 0)
    (ha : 0 < a) (hab : a ≤ b) (hr : b/2 ≤ a) (hx : 1/4 ≤ x) (hx' : x ≤ 1)
    (he : (a+b)*x = 1/2-h) (hz : Z ≤ z) (hB : 0 < G+Z)
    (hd : G^2 ≤ 4*(G+Z)*(1/50)) (hm : b*(G-4*(1/50)) ≤ a*Z) :
    G-(G+Z)*x+(1/3-7*x/5)*(z-Z) < U+V := by
  have pb := ha.trans_le hab
  have pA := add_pos ha pb
  have px : 0 < x := by linarith only [hx]
  have L : 0 ≤ 1/2-h := he ▸ (mul_pos pA px).le
  have H : 1/2-h ≤ a+b := by
    rw [← he]
    exact mul_le_of_le_one_right pA.le hx'
  by_cases lo : 1/2-h ≤ a
  · have s := WideTrial.single T ha hab ⟨L,lo⟩
    rw [← he] at s
    apply outer 0 0 px hz hB
    · apply (mul_lt_mul_iff_right₀ pA).mp
      linarith only [s]
    · linarith only [hd]
    · linarith only [mul_nonneg px.le (show 0 ≤ 7/5*x-1/3 by linarith only [hx])]
  by_cases hi : b ≤ 1/2-h
  · have s := WideTrial.both T ha hab ⟨hi,H⟩
    rw [← he] at s
    apply outer 2 1 px hz hB
    · apply (mul_lt_mul_iff_right₀ pA).mp
      linarith only [s]
    · linarith only [hd]
    · exact quadratic (7/5) (2+1/3) 1 x (by norm_num) (by norm_num)
  have s := WideTrial.topUp (WideTrial.swap T) pb 0 (by norm_num)
    (by constructor <;> linarith only [L,hi])
  have t := WideTrial.topUp (WideTrial.swap T) pb 1 (by norm_num)
    (by constructor <;> linarith only [lo,H])
  rw [← he] at s t
  apply middle pb hr px hx' hz hm
  linarith only [mul_lt_mul_of_pos_left t px, mul_le_mul_of_nonneg_left s.le (sub_nonneg.mpr hx')]

end WideSupport

namespace WideCycle

open WideTrial

private def block (i : Fin 7) : Finset (Fin 7) := {i, i+2, i+4}

def K (s : Fin 7 → ℚ) (i : Fin 7) : ℚ := s i + s (i+2) + s (i+4)

private lemma block_mass (s : Fin 7 → ℚ) (i : Fin 7) :
    (∑ j ∈ block i, s j) = K s i := by
  have d₀ : ∀ k : Fin 7, k ∉ ({k+2,k+4} : Finset (Fin 7)) := by decide
  have d₂ : ∀ k : Fin 7, k+2 ∉ ({k+4} : Finset (Fin 7)) := by decide
  unfold block K
  rw [Finset.sum_insert (d₀ i), Finset.sum_insert (d₂ i), Finset.sum_singleton, add_assoc]

/-- The two blocks starting just after i partition the other six vertices. -/
lemma paired (s : Fin 7 → ℚ) (i : Fin 7) :
    K s (i+1) + K s (i+2) + s i = ∑ j, s j := by
  have hall : ∀ k : Fin 7, insert k (block (k+1) ∪ block (k+2)) = Finset.univ := by decide
  have hout : ∀ k : Fin 7, k ∉ block (k+1) ∪ block (k+2) := by decide
  have hdis : ∀ k : Fin 7, Disjoint (block (k+1)) (block (k+2)) := by decide
  rw [← hall i, Finset.sum_insert (hout i), Finset.sum_union (hdis i),
    block_mass, block_mass, add_comm (s i)]

/-- The characteristic function of a block has no two consecutive ones. -/
lemma test_k {a b z : ℚ} {s L R : Fin 7 → ℚ}
    (T : Costly a b z s L R) (i : Fin 7) :
    Test a b z (K s i) (K L i) (K R i) 0 := by
  have hw (j : Fin 7) : 0 ≤ mark (block i) j ∧ mark (block i) j ≤ 1 := by
    unfold mark
    split <;> norm_num
  have mass (f : Fin 7 → ℚ) : (∑ j, f j*mark (block i) j) = K f i := by
    simp only [mark, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem_eq, block_mass]
  have he : (∑ j, s j*s (j+1)*mark (block i) j*mark (block i) (j+1)) = 0 := by
    have hi : ∀ k j : Fin 7, j ∉ block k ∨ j+1 ∉ block k := by decide
    apply Finset.sum_eq_zero
    intro j _
    rcases hi i j with h|h <;> simp [mark, h]
  intro u v hu hv
  simpa only [mass, he] using T u v (mark (block i)) hu hv hw

/-- The affine terms leave a nonnegative multiple of z-Z and a slack term
proportional to the omitted mass. -/
private lemma add_bounds {A x y z m U V G Z : ℚ}
    (hA : 1/2 ≤ A) (hm : 0 ≤ m) (hS : 7*m ≤ 1-A) (hxy : A*(x+y-1) = m)
    (hz : Z ≤ z) (hcap : G+Z ≤ 6/25*A)
    (hx : G-(G+Z)*x+(1/3-7*x/5)*(z-Z) < U)
    (hy : G-(G+Z)*y+(1/3-7*y/5)*(z-Z) < V) :
    G-6/25*m < z+U+V := by
  have hp : 0 < A := by linarith only [hA]
  have h₁ : 1 ≤ x+y := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hxy, hm]
  have h₂ : x+y ≤ 8/7 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hA, hxy, hS]
  have hc : 1/15 ≤ 1+(1/3-7*x/5)+(1/3-7*y/5) := by linarith only [h₂]
  have hc' : 0 ≤ 1+(1/3-7*x/5)+(1/3-7*y/5) := by linarith only [hc]
  linarith only [hx, hy, hxy, mul_nonneg hc' (sub_nonneg.mpr hz),
    mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr h₁)]

theorem low_cost {a b z G Z : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 0 < a) (hab : a ≤ b) (hr : b/2 ≤ a) (hA : 1/2 ≤ a+b)
    (hmass : a+b+(∑ j, s j) = 1) (hs : ∀ j, 0 ≤ s j)
    (hk : ∀ j, (a+b)/4 ≤ 1/2-(s j+s (j+2)+s (j+4)))
    (hz : Z ≤ z) (hB : 0 < G+Z) (hcap : G+Z ≤ 6/25*(a+b))
    (hd : G^2 ≤ 4*(G+Z)*(1/50)) (hmix : b*(G-4*(1/50)) ≤ a*Z)
    (T : Costly a b z s L R) (hLR : ∀ j, 0 ≤ L j ∧ 0 ≤ R j)
    (i : Fin 7) (hm : ∀ j, s i ≤ s j) :
    G-6/25*s i < z+(∑ j, L j)+(∑ j, R j) := by
  let x (j : Fin 7) := (1/2-K s j)/(a+b)
  have hp := add_pos ha (ha.trans_le hab)
  have he (j : Fin 7) : (a+b)*x j = 1/2-K s j := mul_div_cancel₀ _ hp.ne'
  have hc (j : Fin 7) :
      G-(G+Z)*x j+(1/3-7*x j/5)*(z-Z) < K L j+K R j := by
    have hx : 1/4 ≤ x j := by
      apply (mul_le_mul_iff_right₀ hp).mp
      have hh : (a+b)/4 ≤ 1/2-K s j := hk j
      linarith only [he j, hh]
    have hu : x j ≤ 1 := by
      apply (mul_le_mul_iff_right₀ hp).mp
      have hh : 0 ≤ K s j := add_nonneg (add_nonneg (hs j) (hs (j+2))) (hs (j+4))
      linarith only [he j, hh, hA]
    exact WideSupport.lower (test_k T j) ha hab hr hx hu (he j) hz hB hd hmix
  have hmin : 7*s i ≤ ∑ j, s j := by
    rw [Fin.sum_univ_seven]
    linarith only [hm 0, hm 1, hm 2, hm 3, hm 4, hm 5, hm 6]
  have h := add_bounds hA (hs i) (by linarith only [hmass, hmin])
    (by linarith only [he (i+1), he (i+2), paired s i, hmass]) hz hcap (hc (i+1)) (hc (i+2))
  linarith only [h, paired L i, paired R i, (hLR i).1, (hLR i).2]

end WideCycle

namespace WideBlend

open WideTrial

/-- Weight the original trial by 1-t, cancelling its complementary-edge denominator. -/
private lemma first {E T p t Z : ℚ} (ht : 0 < t) (ht' : t < 1)
    (h : E + basis t Z - p/(1-t) < T) :
    (1-t)*E + ((1/50)/t+t*Z) - p < (1-t)*T := by
  have h₁ : 0 < 1-t := sub_pos.mpr ht'
  have hb : (1-t)*basis t Z = (1/50)/t+t*Z := by
    unfold basis
    field_simp
  have h₂ := mul_lt_mul_of_pos_left h h₁
  rw [mul_sub, mul_add, hb, mul_div_cancel₀ _ h₁.ne'] at h₂
  exact h₂

/-- The normalized excess over the affine bound is a square. -/
lemma tangent (s Z η : ℚ) (hs : 0 < s) (hs' : s < 1) (hz : 0 ≤ Z) :
    (1/50-(1/50+Z)*η^2) + ((1/50+Z)*(1+η)^2-Z)*s ≤ s*basis s Z := by
  have h₁ : 0 < 1-s := sub_pos.mpr hs'
  have he : s*basis s Z - ((1/50-(1/50+Z)*η^2) + ((1/50+Z)*(1+η)^2-Z)*s) =
      (1/50+Z)*((1+η)*s-η)^2/(1-s) := by
    unfold basis
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg (by linarith only [hz]) (sq_nonneg _)) h₁.le

private lemma second {E T p s Z : ℚ} (η : ℚ)
    (hs : 0 < s) (hs' : s < 1) (hz : 0 ≤ Z) (h : E + basis s Z - p/s < T) :
    s*E + ((1/50-(1/50+Z)*η^2) + ((1/50+Z)*(1+η)^2-Z)*s) - p < s*T := by
  have h₁ := mul_lt_mul_of_pos_left h hs
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hs.ne'] at h₁
  exact lt_of_le_of_lt (sub_le_sub (add_le_add (le_refl _) (tangent s Z η hs hs' hz)) (le_refl _)) h₁

/-- The four weights are nonnegative and sum to one. The last two are positive. -/
theorem mix (E T r h x w t u v Z G m ρ σ η : ℚ)
    (ht : 0 < t) (ht' : t < 1) (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hz : 0 ≤ Z) (hρ : 0 ≤ ρ) (hσ : 0 < σ) (hn : 0 ≤ 1-ρ*(1-t)-σ*(u+v))
    (hbase : E+G-6/25*m < T)
    (h₁ : E + basis t Z - r*h/(1-t) < T)
    (h₂ : E + basis u Z - r*w/u < T)
    (h₃ : E + basis v Z - h*x/v < T) :
    let J := 1/50-(1/50+Z)*η^2
    let L := (1/50+Z)*(1+η)^2-Z
    E-ρ*(r*h)-σ*(r*w+h*x)+ρ*((1/50)/t+t*Z)+σ*(2*J+L*(u+v))+
      (1-ρ*(1-t)-σ*(u+v))*(G-6/25*m) < T := by
  have h₀ := mul_le_mul_of_nonneg_left hbase.le hn
  have f := mul_le_mul_of_nonneg_left (first ht ht' h₁).le hρ
  have g := mul_lt_mul_of_pos_left (second η hu hu' hz h₂) hσ
  have k := mul_lt_mul_of_pos_left (second η hv hv' hz h₃) hσ
  dsimp only
  linarith only [h₀, f, g, k]

/-- At t=1/4 the sharp threshold for Z from this trial alone is 1/75. -/
theorem verysmall_of_threshold (E T r h t Z : ℚ)
    (ht : 0 < t) (ht' : t ≤ 1/4) (hz : 1/75 ≤ Z)
    (he : 3*r*h ≤ E) (hr : 0 ≤ r*h)
    (h₁ : E + basis t Z - r*h/(1-t) < T) : 1/9 < T := by
  have hp : 0 < 1-t := by linarith only [ht']
  have hE : 0 ≤ E := by linarith only [he,hr]
  have hh : r*h/(1-t) ≤ E := by
    apply (div_le_iff₀ hp).mpr
    linarith only [he, hE, mul_le_mul_of_nonneg_left ht' hE]
  have hb : 1/9 ≤ basis t Z := by
    have hf : 0 ≤ (1-4*t)*(9-14*t) :=
      mul_nonneg (by linarith only [ht']) (by linarith only [ht'])
    unfold basis
    field_simp
    linarith only [hf, mul_le_mul_of_nonneg_right hz (sq_nonneg t)]
  linarith only [h₁, hh, hb]

theorem verysmall (E T r h t Z : ℚ)
    (ht : 0 < t) (ht' : t ≤ 1/4) (hz : 1/50 ≤ Z)
    (he : 3*r*h ≤ E) (hr : 0 ≤ r*h)
    (h₁ : E + basis t Z - r*h/(1-t) < T) : 1/9 < T :=
  verysmall_of_threshold E T r h t Z ht ht' (by linarith only [hz]) he hr h₁

end WideBlend

namespace WideParams

theorem constants (a b D d : ℚ) (ha : 93/500 < a) (hu : a ≤ 1/4)
    (hab : a ≤ b) (hA : a+b = 1/2+D) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (ha' : 2*D+d ≤ a) (hb : b < 69/200) :
    let Z := 1/50+2/25*D
    let G := 3/40+17/200*(2*D+d)+3/100*D
    let B := G+Z
    0 < Z ∧ 0 < G ∧ 0 < B ∧ B ≤ 6/25*(a+b) ∧ G^2 ≤ 4*B*(1/50) ∧
      b*(G-4*(1/50)) ≤ a*Z := by
  intro Z G B
  have hz : 1/50 ≤ Z := by dsimp only [Z]; linarith only [hD]
  have hp : 0 < G := by dsimp only [G]; linarith only [hD, hd]
  have hg : G-4*(1/50) ≤ 17/200*a-1/200+3/100*D := by
    dsimp only [G]
    linarith only [ha']
  have hg' : G ≤ 77/800+3/100*D := by linarith only [hg, hu]
  have hmax : D ≤ a-31/200 := by linarith only [hA, hb]
  have hz' : 0 < Z := by linarith only [hz]
  refine ⟨hz', hp, add_pos hp hz', ?_, ?_, ?_⟩
  · dsimp only [B, Z]
    linarith only [hg', hD, hA]
  · have hs := mul_nonneg (sub_nonneg.mpr hg')
      (show 0 ≤ G+13/800+3/100*D by linarith only [hp, hD])
    have hsmall : 0 ≤ 19/200-D := by linarith only [hmax, hu]
    dsimp only [B, Z]
    linarith only [hs, hD, mul_nonneg hD hsmall]
  · -- The slack decreases with D. At D = a-31/200 its quadratic in a
    -- attains its minimum at 1283/6400.
    refine le_trans (mul_le_mul_of_nonneg_left hg
      (show 0 ≤ b by linarith only [ha, hab])) ?_
    have hfactor : 0 ≤ 1/100-a/40+3/100*(a-31/200+D) := by
      linarith only [ha, hD]
    rw [show b = 1/2-a+D by linarith only [hA]]
    dsimp only [Z]
    linarith only [mul_nonneg (sub_nonneg.mpr hmax) hfactor,
      sq_nonneg (a-1283/6400)]

theorem z_bound {a b D z : ℚ} (ha : a ≤ 1/4) (hb : b < 69/200)
    (hA : a+b = 1/2+D) (hD : 0 ≤ D) (ht : a*(1/50) < (1/2-b)*z) :
    1/50+2/25*D ≤ z := by
  have h : 1/2-b ≤ 1/4 := by linarith only [ha, hA, hD]
  apply le_of_mul_le_mul_left _ (show 0 < 1/2-b by linarith only [hb])
  linarith only [mul_le_mul_of_nonneg_right h hD, hA, ht]

end WideParams

namespace WideEnergy

-- Transfer only the deficits of the two outside positions to the middle
-- position. The three remaining surpluses have a common lower price ν.
lemma bound (x p y q w r h σ ρ ν : ℚ)
    (hp : 0 ≤ p) (hy : 0 ≤ y) (hq : 0 ≤ q) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hx : h ≤ x) (hw : r ≤ w) (hxy : p+h ≤ x+y) (hyw : q+r ≤ y+w)
    (hg : p+q+r+h ≤ x+y+w) (hs : σ ≤ 1)
    (hv0 : ν ≤ p+(1-σ)*h) (hv2 : ν ≤ p+q) (hv4 : ν ≤ q+(1-σ)*r) :
    p*(p+h) + q*(q+r) + (1-σ)*(r^2+h^2) + (1-ρ)*r*h + (x+y+w-(p+q+r+h))*ν ≤
      p*(x+y) + q*(y+w) + (1-σ)*(r*w+h*x) + (1-ρ)*r*h := by
  let α := max 0 (p+h-x)
  let β := max 0 (q+r-w)
  have ha : 0 ≤ α := le_max_left _ _
  have hb : 0 ≤ β := le_max_left _ _
  have hap : α ≤ p := max_le hp (by linarith only [hx])
  have hbq : β ≤ q := max_le hq (by linarith only [hw])
  have hay : α ≤ y := max_le hy (by linarith only [hxy])
  have haw : α ≤ y-(q+r-w) :=
    max_le (by linarith only [hyw]) (by linarith only [hg])
  have hby : β ≤ y-α :=
    max_le (by linarith only [hay]) (by linarith only [haw])
  have e0 : 0 ≤ x-p-h+α := by
    have : p+h-x ≤ α := le_max_right _ _
    linarith only [this]
  have e2 : 0 ≤ y-α-β := sub_nonneg.mpr hby
  have e4 : 0 ≤ w-q-r+β := by
    have : q+r-w ≤ β := le_max_right _ _
    linarith only [this]
  linarith only [mul_nonneg e0 (sub_nonneg.mpr hv0), mul_nonneg e2 (sub_nonneg.mpr hv2),
    mul_nonneg e4 (sub_nonneg.mpr hv4), mul_nonneg hq ha, mul_nonneg hp hb,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hh) (sub_nonneg.mpr hap),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hr) (sub_nonneg.mpr hbq)]

end WideEnergy

namespace WideRegion

-- Both triangles share the vertex (0,75)/600. Its barycentric coordinate
-- is eight times the slack in the upper bound on d.
lemma split (D d : ℚ) (hD : 0 ≤ D) (hl : 1/8-3/4*D ≤ d) (hu : d ≤ 1/4-2*D) :
    (∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z = 1 ∧
      D = 32*z/600 ∧ d = (75*x+150*y+86*z)/600) ∨
    (∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z = 1 ∧
      D = (32*y+60*z)/600 ∧ d = (75*x+86*y+30*z)/600) := by
  have hx : 0 ≤ 8*(1/4-2*D-d) := by linarith only [hu]
  rcases le_total (11*D) (32*(d-1/8)) with hs | hs
  · left
    refine ⟨8*(1/4-2*D-d), (32*(d-1/8)-11*D)/4, 75*D/4, hx, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [hs]
    · linarith only [hD]
    all_goals ring
  · right
    refine ⟨8*(1/4-2*D-d), 120*(d-1/8+3/4*D)/7, 2*(11*D-32*(d-1/8))/7,
      hx, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [hl]
    · linarith only [hs]
    all_goals ring

lemma weights₁ (D d p q : ℚ) (hD : 0 ≤ D) (hu : d ≤ 1/4-2*D)
    (hpq : p+q ≤ d) (_hd : 0 ≤ d) :
    0 ≤ (1-1/2)*(1/2+D) + (1/2)*(D+d) - (3/5)*(2*D+d+p+q) := by
  linarith only [hD, hu, hpq]

lemma weights₂ (D d p q : ℚ) (_hD : 0 ≤ D) (hu : d ≤ 1/4-2*D)
    (hpq : p+q ≤ d) (_hd : 0 ≤ d) (hs : 32*(d-1/8) ≤ 11*D) :
    0 ≤ (1-3/5)*(1/2+D) + (3/5)*(D+d) - (3/4)*(2*D+d+p+q) := by
  linarith only [hu, hpq, hs]

end WideRegion

namespace WideQuad

def quad (c b0 b1 b2 b3 b4 f e k z p q r h m : ℚ) : ℚ :=
  let s := p+q+r+h
  c*s^2+(b1*p+b2*q+b3*r+b4*h+b0*m)*s+f*m*(p+q)+
    e*(p*(p+h)+q*(q+r))+k*(r^2+h^2)+z*r*h

-- Use coordinates (4m,p-m,q-m,r-m,h-m) on the nonnegative orthant.
-- Negative mixed coefficients are absorbed by squares of differences.
set_option maxHeartbeats 1400000 in
lemma quad_pos {c b0 b1 b2 b3 b4 f e k z p q r h m : ℚ}
    (l02 l12 l13 l23 l24 l34 : ℚ)
    (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hh : m ≤ h)
    (h00 : 0 ≤ 16*c+4*(b0+b1+b2+b3+b4)+2*f+4*e+2*k+z-16*l02)
    (h01 : 0 ≤ 8*c+(b0+b1+b2+b3+b4)+4*b1+f+3*e)
    (h11 : 0 ≤ c+b1+e-l12-l13)
    (h12 : 0 ≤ 2*c+b1+b2+2*l12)
    (h13 : 0 ≤ 2*c+b1+b3+2*l13)
    (h14 : 0 ≤ 2*c+b1+b4+e)
    (h02 : 0 ≤ 8*c+(b0+b1+b2+b3+b4)+4*b2+f+3*e+8*l02)
    (h22 : 0 ≤ c+b2+e-l02-l12-l23-l24)
    (h23 : 0 ≤ 2*c+b2+b3+e+2*l23)
    (h24 : 0 ≤ 2*c+b2+b4+2*l24)
    (h03 : 0 ≤ 8*c+(b0+b1+b2+b3+b4)+4*b3+e+2*k+z)
    (h33 : 0 ≤ c+b3+k-l13-l23-l34)
    (h34 : 0 ≤ 2*c+b3+b4+z+2*l34)
    (h04 : 0 ≤ 8*c+(b0+b1+b2+b3+b4)+4*b4+e+2*k+z)
    (h44 : 0 ≤ c+b4+k-l24-l34)
    (hs02 : 0 ≤ l02)
    (hs12 : 0 ≤ l12)
    (hs13 : 0 ≤ l13)
    (hs23 : 0 ≤ l23)
    (hs24 : 0 ≤ l24)
    (hs34 : 0 ≤ l34) :
    0 ≤ quad c b0 b1 b2 b3 b4 f e k z p q r h m := by
  have dp := sub_nonneg.mpr hp
  have dq := sub_nonneg.mpr hq
  have dr := sub_nonneg.mpr hr
  have dh := sub_nonneg.mpr hh
  calc
    0 ≤ (16*c+4*(b0+b1+b2+b3+b4)+2*f+4*e+2*k+z-16*l02)*m^2 +
        (8*c+(b0+b1+b2+b3+b4)+4*b1+f+3*e)*(m*(p-m)) +
        (c+b1+e-l12-l13)*(p-m)^2 +
        (2*c+b1+b2+2*l12)*((p-m)*(q-m)) +
        (2*c+b1+b3+2*l13)*((p-m)*(r-m)) +
        (2*c+b1+b4+e)*((p-m)*(h-m)) +
        (8*c+(b0+b1+b2+b3+b4)+4*b2+f+3*e+8*l02)*(m*(q-m)) +
        (c+b2+e-l02-l12-l23-l24)*(q-m)^2 +
        (2*c+b2+b3+e+2*l23)*((q-m)*(r-m)) +
        (2*c+b2+b4+2*l24)*((q-m)*(h-m)) +
        (8*c+(b0+b1+b2+b3+b4)+4*b3+e+2*k+z)*(m*(r-m)) +
        (c+b3+k-l13-l23-l34)*(r-m)^2 +
        (2*c+b3+b4+z+2*l34)*((r-m)*(h-m)) +
        (8*c+(b0+b1+b2+b3+b4)+4*b4+e+2*k+z)*(m*(h-m)) +
        (c+b4+k-l24-l34)*(h-m)^2 +
        (l02)*(4*m-(q-m))^2 +
        (l12)*((p-m)-(q-m))^2 +
        (l13)*((p-m)-(r-m))^2 +
        (l23)*((q-m)-(r-m))^2 +
        (l24)*((q-m)-(h-m))^2 +
        (l34)*((r-m)-(h-m))^2 := by positivity
    _ = _ := by unfold quad; ring

-- Quartic in the three barycentric coordinates, quadratic in the five
-- residual variables. N is the sum of the barycentric coordinates.
def model (N D d ρ σ η α β γ δ p q r h m : ℚ) : ℚ :=
  let A := N/2+D
  let H := D+d
  let g := N/2-D-2*d
  let G := 3/40*N+17/200*(2*D+d)+3/100*D
  let Z := N/50+2/25*D
  let J := N/50-(N/50+Z)*η^2
  let L := (N/50+Z)*(1+η)^2-Z
  let w := (1-ρ)*A+ρ*H-σ*(2*D+d)
  let c := ρ*(A^2*N+H^2*Z*50)*N/50 + σ*(2*J*A+L*(2*D+d))*H*N +
    w*H*G*N - A*H*N^2/9
  let b := d*H*N*σ*(L-G)
  let b0 := -(6/25)*w*H*N*d
  let f := 6/25*σ*d^2*H*N
  let e := d^2*A*H
  let eg := d*g*A*H
  quad c b0 (b+α*eg) (b+β*eg) (γ*eg) (δ*eg) f e ((1-σ)*e) ((1-ρ)*e) p q r h m

end WideQuad

namespace WideQuad

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 4096 in
lemma block11 (x y z p q r h m : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hh : m ≤ h) :
    0 ≤ model (x+y+z) (32*z/600) ((75*x+150*y+86*z)/600)
      (1/2) (3/5) (1/3) 1 0 0 (2/5) p q r h m := by
  unfold model
  dsimp only
  refine quad_pos
    ((427/3072000)*x^2*y^2 +
      (76459/345600000)*x^2*y*z +
      (19577/345600000)*x*y^2*z +
      (13727459/25920000000)*x*y*z^2 +
      (23997961/648000000000)*x*z^3 +
      (13450817/81000000000)*y*z^3 +
      (582283/12000000000)*z^4)
    ((3139/1536000)*x^2*y^2 +
      (37211/172800000)*x^2*y*z +
      (11383/2304000)*x*y^3 +
      (1370551/172800000)*x*y^2*z +
      (37913341/12960000000)*x*y*z^2 +
      (3217/1152000)*y^4 +
      (157903/21600000)*y^3*z +
      (20993987/3240000000)*y^2*z^2 +
      (28727687/13500000000)*y*z^3 +
      (22982609/162000000000)*z^4)
    ((749/288000)*x*y^3 +
      (9517/4320000)*x*y^2*z +
      (1121/576000)*y^4 +
      (48587/10800000)*y^3*z +
      (4901323/1620000000)*y^2*z^2 +
      (1100957/4050000000)*y*z^3)
    0
    ((577/460800)*x^3*y +
      (803/3840000)*x^3*z +
      (1121/256000)*x^2*y^2 +
      (491899/86400000)*x^2*y*z +
      (17091569/12960000000)*x^2*z^2 +
      (89/18000)*x*y^3 +
      (11863/1080000)*x*y^2*z +
      (1544227/202500000)*x*y*z^2 +
      (3044221/2025000000)*x*z^3 +
      (1121/576000)*y^4 +
      (64787/10800000)*y^3*z +
      (10895323/1620000000)*y^2*z^2 +
      (12984197/4050000000)*y*z^3 +
      (42393233/81000000000)*z^4)
    0
    hm hp hq hr hh
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (ring_nf; positivity)

end WideQuad

namespace WideQuad

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 4096 in
lemma block12 (x y z p q r h m : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hh : m ≤ h) :
    0 ≤ model (x+y+z) (32*z/600) ((75*x+150*y+86*z)/600)
      (1/2) (3/5) (1/3) 1 1 0 0 p q r h m := by
  unfold model
  dsimp only
  refine quad_pos
    0
    ((2383/2304000)*x*y^3 +
      (3217/1152000)*y^4 +
      (103903/21600000)*y^3*z +
      (1013987/3240000000)*y^2*z^2)
    ((749/288000)*x*y^3 +
      (9517/4320000)*x*y^2*z +
      (1121/576000)*y^4 +
      (48587/10800000)*y^3*z +
      (4901323/1620000000)*y^2*z^2 +
      (1100957/4050000000)*y*z^3)
    0
    ((749/288000)*x*y^3 +
      (9517/4320000)*x*y^2*z +
      (1121/576000)*y^4 +
      (48587/10800000)*y^3*z +
      (4901323/1620000000)*y^2*z^2 +
      (1100957/4050000000)*y*z^3)
    ((877/1843200)*x^3*y +
      (1163/1536000)*x^2*y^2 +
      (60367/34560000)*x^2*y*z +
      (2179013/5184000000)*x^2*z^2 +
      (54559/172800000)*x*y^2*z +
      (3732833/2592000000)*x*y*z^2 +
      (142213007/324000000000)*x*z^3 +
      (5696329/40500000000)*y*z^3 +
      (15615161/162000000000)*z^4)
    hm hp hq hr hh
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (ring_nf; positivity)

end WideQuad

namespace WideQuad

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 4096 in
lemma block21 (x y z p q r h m : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hh : m ≤ h) :
    0 ≤ model (x+y+z) ((32*y+60*z)/600) ((75*x+86*y+30*z)/600)
      (1/2) (5/7) (1/3) 1 0 0 (2/7) p q r h m := by
  unfold model
  dsimp only
  refine quad_pos
    ((27110669/1360800000000)*y^4 +
      (9194233/170100000000)*y^3*z)
    ((20493661/136080000000)*y^4)
    0
    ((919459/5670000000)*y^2*z^2)
    ((629/3360000)*x^3*y +
      (25519409/18144000000)*x^2*y^2 +
      (190117747/113400000000)*x*y^3 +
      (24167473/11340000000)*x*y^2*z +
      (13716253/22680000000)*y^4 +
      (39479353/28350000000)*y^3*z +
      (7605893/11340000000)*y^2*z^2)
    0
    hm hp hq hr hh
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (ring_nf; positivity)

end WideQuad

namespace WideQuad

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 4096 in
lemma block22 (x y z p q r h m : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hh : m ≤ h) :
    0 ≤ model (x+y+z) ((32*y+60*z)/600) ((75*x+86*y+30*z)/600)
      (1/2) (5/7) (1/3) 1 1 0 0 p q r h m := by
  unfold model
  dsimp only
  refine quad_pos
    0
    0
    0
    0
    0
    ((13030543/170100000000)*y^3*z)
    hm hp hq hr hh
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (ring_nf; positivity)

end WideQuad

namespace WideQuad

def gain (D d p q r h m t F σ ν : ℚ) : ℚ :=
  let Z := 1/50+2/25*D
  let G := 3/40+17/200*(2*D+d)+3/100*D
  let J := 1/50-(1/50+Z)*(1/3)^2
  let L := (1/50+Z)*(1+1/3)^2-Z
  p*(p+h)+q*(q+r)+(1-σ)*(r^2+h^2)+(1-1/2)*r*h+(1/2-D-2*d)*ν+
    1/2*((1/50)/t+t*Z)+σ*(2*J+L*F)+(1-1/2*(1-t)-σ*F)*(G-6/25*m)

-- Clear only the positive factor d² A (D+d).
set_option maxHeartbeats 1600000 in
theorem specialize {D d p q r h m t F σ ν α β γ δ : ℚ}
    (hD : 0 < D) (hd : 0 < d) (hs : d = p+q+r+h)
    (ht : (1/2+D)*t = D+d) (hF : (1/2+D)*F = 2*D+d+p+q)
    (he : ν = α*p+β*q+γ*r+δ*h)
    (hc : 0 ≤ model 1 D d (1/2) σ (1/3) α β γ δ p q r h m) :
    1/9 ≤ gain D d p q r h m t F σ ν := by
  have ha : 0 < 1/2+D := by linarith only [hD]
  have hh : 0 < D+d := add_pos hD hd
  have id : model 1 D d (1/2) σ (1/3) α β γ δ p q r h m =
      d^2*(1/2+D)*(D+d)*(gain D d p q r h m t F σ ν-1/9) := by
    have ht' : t = (D+d)/(1/2+D) := by field_simp; linarith only [ht]
    have hF' : F = (2*D+d+p+q)/(1/2+D) := by field_simp; linarith only [hF]
    rw [he, ht', hF']
    unfold model quad gain
    dsimp only
    rw [← hs]
    field_simp
    ring
  rw [id] at hc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (by positivity))

end WideQuad

namespace WideClose

def Hard : Prop :=
  ∀ (D d x p y q w r h m t u v E T : ℚ),
  let Z := 1/50+2/25*D
  let G := 3/40+17/200*(2*D+d)+3/100*D
  0 < D → 0 < d → 1/8-3/4*D ≤ d → d ≤ 1/4-2*D →
  d = p+q+r+h → x+y+w = 1/2-D-d →
  0 ≤ m → m ≤ p → m ≤ q → m ≤ r → m ≤ h → 0 ≤ y →
  h ≤ x → r ≤ w → p+h ≤ x+y → q+r ≤ y+w →
  E = p*(x+y)+q*(y+w)+r*w+h*x+r*h →
  0 < t → t < 1 → 0 < u → u < 1 → 0 < v → v < 1 →
  (1/2+D)*t = D+d → (1/2+D)*(u+v) = 2*D+d+p+q →
  E+G-6/25*m < T →
  E+WideTrial.basis t Z-r*h/(1-t) < T →
  E+WideTrial.basis u Z-r*w/u < T →
  E+WideTrial.basis v Z-h*x/v < T → 1/9 < T

/-- Use the whole second part, only enough of the first part, and no cycle vertices. -/
private lemma empty_test {a b z : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 0 < a) (hb : b < 69/200) (hsum : 1/2 < a+b)
    (hc : WideTrial.Costly a b z s L R) :
    a*(1/50) < (1/2-b)*z := by
  have T : WideTrial.Test a b z 0 0 0 0 := by
    intro u v hu hv
    simpa using hc u v (fun _ => 0) hu hv (by intro j; norm_num)
  have h := WideTrial.topUp T ha 1 (by norm_num)
    (by constructor <;> linarith only [hb, hsum])
  linarith only [h]

private lemma maximal {s : Fin 7 → ℚ}
    (h : ∀ j, s j+s (j+2)+s (j+4) ≤ s 0+s 2+s 4) :
    s 6 ≤ s 0 ∧ s 5 ≤ s 4 ∧ s 1+s 6 ≤ s 0+s 2 ∧ s 3+s 5 ≤ s 2+s 4 := by
  have h₂ : s 2+s 4+s 6 ≤ s 0+s 2+s 4 := h 2
  have h₃ : s 3+s 5+s 0 ≤ s 0+s 2+s 4 := h 3
  have h₄ : s 4+s 6+s 1 ≤ s 0+s 2+s 4 := h 4
  have h₅ : s 5+s 0+s 2 ≤ s 0+s 2+s 4 := h 5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₂,h₃,h₄,h₅]

private lemma energy (s : Fin 7 → ℚ) :
    (∑ j, s j*s (j+1)) =
      s 1*(s 0+s 2)+s 3*(s 2+s 4)+s 5*s 4+s 6*s 0+s 5*s 6 := by
  have he : (∑ j, s j*s (j+1)) =
      s 0*s 1+s 1*s 2+s 2*s 3+s 3*s 4+s 4*s 5+s 5*s 6+s 6*s 0 :=
    Fin.sum_univ_seven (fun j => s j*s (j+1))
  rw [he]
  ring

private lemma energy_lower {s : Fin 7 → ℚ} (hs : ∀ j, 0 < s j)
    (hx : s 6 ≤ s 0) (hw : s 5 ≤ s 4) :
    3*s 5*s 6 ≤ ∑ j, s j*s (j+1) := by
  rw [energy]
  linarith only [sq_nonneg (s 5-s 6), mul_le_mul_of_nonneg_left hx (hs 6).le,
    mul_le_mul_of_nonneg_left hw (hs 5).le,
    mul_nonneg (hs 1).le (add_nonneg (hs 0).le (hs 2).le),
    mul_nonneg (hs 3).le (add_nonneg (hs 2).le (hs 4).le)]

theorem finish (H : Hard) : WideNormalize.RationalBound := by
  intro a b z s L R ha hab ha' hb hroot hmass hs hk hmax hLR htotal hc
  let D := a+b-1/2
  let d := s 1+s 3+s 5+s 6
  let A := 1/2+D
  let Z := 1/50+2/25*D
  let G := 3/40+17/200*(2*D+d)+3/100*D
  let E := ∑ j, s j*s (j+1)
  let T := z+(∑ j, L j)+(∑ j, R j)+E
  have pa : 0 < a := by linarith only [ha]
  have hD : 0 < D := sub_pos.mpr hroot
  have hd : 0 < d := add_pos (add_pos (add_pos (hs 1) (hs 3)) (hs 5)) (hs 6)
  have hA : a+b = 1/2+D := by dsimp only [D]; ring
  have hp : 0 < A := by dsimp only [A]; linarith only [hD]
  have hK : s 0+s 2+s 4 = 1/2-D-d := by
    have h₀ := hmass
    rw [Fin.sum_univ_seven] at h₀
    dsimp only [d]
    linarith only [hA, h₀]
  have hcap : 2*D+d ≤ a := by linarith only [hk,hK,hA]
  have hd' : d ≤ 1/4-2*D := by linarith only [ha',hcap]
  have hgap : 0 ≤ 1/2-D-2*d := by linarith only [hd',hD]
  have hz : Z ≤ z := WideParams.z_bound ha' hb hA hD.le (empty_test pa hb hroot hc)
  have hz' : 1/50 ≤ Z := by dsimp only [Z]; linarith only [hD]
  let t := (D+d)/A
  let u := (D+d-s 5)/A
  let v := (D+d-s 6)/A
  have ht : 0 < t := div_pos (add_pos hD hd) hp
  have hu : 0 < u := div_pos (by
    dsimp only [d]
    linarith only [hD, hs 1, hs 3, hs 6]) hp
  have hv : 0 < v := div_pos (by
    dsimp only [d]
    linarith only [hD, hs 1, hs 3, hs 5]) hp
  have hupper : D+d < A := by dsimp only [A]; linarith only [hgap, hD, hd]
  have ht' : t < 1 := (div_lt_iff₀ hp).mpr (by linarith only [hupper])
  have hu' : u < 1 := (div_lt_iff₀ hp).mpr (by linarith only [hupper, hs 5])
  have hv' : v < 1 := (div_lt_iff₀ hp).mpr (by linarith only [hupper, hs 6])
  have ht₀ : (1/2+D)*t = D+d := mul_div_cancel₀ _ hp.ne'
  have hu₀ : (1/2+D)*u = D+d-s 5 := mul_div_cancel₀ _ hp.ne'
  have hv₀ : (1/2+D)*v = D+d-s 6 := mul_div_cancel₀ _ hp.ne'
  have ht₁ : (a+b)*t = 1/2-(s 0+s 2+s 4) := by
    rw [hA]; linarith only [ht₀,hK]
  have hu₁ : (a+b)*u = (a+b)*t-s 5 := by rw [hA, hu₀, ht₀]
  have hv₁ : (a+b)*v = (a+b)*t-s 6 := by rw [hA, hv₀, ht₀]
  have ht₂ : (a+b)*t ≤ a := by rw [hA, ht₀]; linarith only [hD,hcap]
  have hu₂ : (a+b)*u ≤ a := by linarith only [hu₁,ht₂,hs 5]
  have hv₂ : (a+b)*v ≤ a := by linarith only [hv₁,ht₂,hs 6]
  obtain ⟨h₁,h₂,h₃⟩ :=
    WideTrial.triple pa hab ht hu hv ht₁ hu₁ hv₁ ht₂ hu₂ hv₂ hmass hz hc
  rw [mul_comm (s 4) (s 5)] at h₂
  obtain ⟨hx,hw,hxy,hyw⟩ := maximal hmax
  apply (not_lt_of_ge htotal)
  by_cases hsmall : t ≤ 1/4
  · exact WideBlend.verysmall E T (s 5) (s 6) t Z ht hsmall hz'
      (energy_lower hs hx hw) (mul_nonneg (hs 5).le (hs 6).le) h₁
  have hlarge := mul_lt_mul_of_pos_left (lt_of_not_ge hsmall) hp
  change (1/2+D)*(1/4) < (1/2+D)*t at hlarge
  have hdl : 1/8-3/4*D ≤ d := by linarith only [hlarge,ht₀]
  have hk' (j : Fin 7) : (a+b)/4 ≤ 1/2-(s j+s (j+2)+s (j+4)) := by
    linarith only [hlarge, ht₀, hmax j, hK, hA]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 7)) s Finset.univ_nonempty
  have hm (j : Fin 7) : s i ≤ s j := hi j (Finset.mem_univ j)
  obtain ⟨_,_,hB,hB',hdisc,hmix⟩ := WideParams.constants a b D d ha ha' hab hA hD.le hd.le hcap hb
  have hlow := WideCycle.low_cost pa hab (by linarith only [ha,hb]) hroot.le hmass
    (fun j => (hs j).le) hk' hz hB hB' hdisc hmix hc hLR i hm
  have hbase : E+G-6/25*s i < T := by
    dsimp only [T, G]
    linarith only [hlow]
  have huv : (1/2+D)*(u+v) = 2*D+d+s 1+s 3 := by
    rw [mul_add, hu₀, hv₀]
    dsimp only [d]
    ring
  exact H D d (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s i) t u v E T
    hD hd hdl hd' rfl hK (hs i).le (hm 1) (hm 3) (hm 5) (hm 6) (hs 2).le
    hx hw hxy hyw (energy s) ht ht' hu hu' hv hv' ht₀ huv hbase h₁ h₂ h₃

end WideClose

namespace WideFinal

open WideQuad

def Certified (D d σ : ℚ) : Prop :=
  ∀ (p q r h m : ℚ), 0 ≤ m → m ≤ p → m ≤ q → m ≤ r → m ≤ h →
    0 ≤ model 1 D d (1/2) σ (1/3) 1 0 0 (1-σ) p q r h m ∧
    0 ≤ model 1 D d (1/2) σ (1/3) 1 1 0 0 p q r h m

lemma choose (D d : ℚ) (hD : 0 ≤ D) (hl : 1/8-3/4*D ≤ d) (hu : d ≤ 1/4-2*D) :
    ∃ σ : ℚ, 0 < σ ∧ σ ≤ 3/4 ∧ Certified D d σ := by
  rcases WideRegion.split D d hD hl hu with ⟨x,y,z,hx,hy,hz,hs,rfl,rfl⟩ |
    ⟨x,y,z,hx,hy,hz,hs,rfl,rfl⟩
  · refine ⟨3/5, by norm_num, by norm_num, ?_⟩
    intro p q r h m hm hp hq hr hh
    have a := block11 x y z p q r h m hx hy hz hm hp hq hr hh
    have b := block12 x y z p q r h m hx hy hz hm hp hq hr hh
    rw [hs] at a b
    rw [show (1:ℚ)-3/5 = 2/5 by norm_num]
    exact ⟨a,b⟩
  · refine ⟨5/7, by norm_num, by norm_num, ?_⟩
    intro p q r h m hm hp hq hr hh
    have a := block21 x y z p q r h m hx hy hz hm hp hq hr hh
    have b := block22 x y z p q r h m hx hy hz hm hp hq hr hh
    rw [hs] at a b
    rw [show (1:ℚ)-5/7 = 2/7 by norm_num]
    exact ⟨a,b⟩

lemma lower (D d p q r h m t F σ : ℚ)
    (hD : 0 < D) (hd : 0 < d) (hs : d = p+q+r+h)
    (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hh : m ≤ h)
    (ht : (1/2+D)*t = D+d) (hF : (1/2+D)*F = 2*D+d+p+q)
    (hc : Certified D d σ) :
    1/9 ≤ gain D d p q r h m t F σ (min (p+(1-σ)*h) (min (p+q) (q+(1-σ)*r))) := by
  obtain ⟨ha,hb⟩ := hc p q r h m hm hp hq hr hh
  rcases le_total (p+(1-σ)*h) (min (p+q) (q+(1-σ)*r)) with h₁|h₁
  · rw [min_eq_left h₁]
    exact WideQuad.specialize hD hd hs ht hF (by ring) ha
  rw [min_eq_right h₁]
  rcases le_total (p+q) (q+(1-σ)*r) with h₂|h₂
  · rw [min_eq_left h₂]
    exact WideQuad.specialize hD hd hs ht hF (by ring) hb
  rw [min_eq_right h₂]
  have hc' := (hc q p h r m hm hq hp hh hr).1
  have hs' : d = q+p+h+r := by linarith only [hs]
  have hF' : (1/2+D)*F = 2*D+d+q+p := by linarith only [hF]
  have he : gain D d p q r h m t F σ (q+(1-σ)*r) =
      gain D d q p h r m t F σ (q+(1-σ)*r) := by unfold gain; ring
  rw [he]
  exact WideQuad.specialize hD hd hs' ht hF' (by ring) hc'

lemma weights {D d p q t F σ : ℚ}
    (hD : 0 < D) (hu : d ≤ 1/4-2*D)
    (ht : (1/2+D)*t = D+d) (hF : (1/2+D)*F = 2*D+d+p+q)
    (hpq : p+q ≤ d) (hpos : 0 ≤ F) (hσ : σ ≤ 3/4) :
    0 ≤ 1-1/2*(1-t)-σ*F := by
  have hA : 0 < 1/2+D := by linarith only [hD]
  apply nonneg_of_mul_nonneg_right _ hA
  have h := mul_le_mul_of_nonneg_left hσ (mul_nonneg hA.le hpos)
  linarith only [hD,hu,ht,hF,hpq,h]

theorem hard : WideClose.Hard := by
  intro D d x p y q w r h m t u v E T Z G hD hd hl hu hs he hm hp hq hr hh hy hx hw hxy hyw
    hE ht ht' hu₀ hu' hv hv' hAt hF hbase h₁ h₂ h₃
  obtain ⟨σ,hσ,hσ',hc⟩ := choose D d hD.le hl hu
  let ν := min (p+(1-σ)*h) (min (p+q) (q+(1-σ)*r))
  have hv₀ : ν ≤ p+(1-σ)*h := min_le_left _ _
  have hv₂ : ν ≤ p+q := le_trans (min_le_right _ _) (min_le_left _ _)
  have hv₄ : ν ≤ q+(1-σ)*r := le_trans (min_le_right _ _) (min_le_right _ _)
  have hb := WideEnergy.bound x p y q w r h σ (1/2) ν (hm.trans hp) hy (hm.trans hq)
    (hm.trans hr) (hm.trans hh) hx hw hxy hyw (by linarith only [he,hs,hD,hu])
    (by linarith only [hσ']) hv₀ hv₂ hv₄
  have hg : x+y+w-(p+q+r+h)=1/2-D-2*d := by linarith only [he,hs]
  rw [hg] at hb
  have hn := weights hD hu hAt hF (by linarith only [hs,hm,hr,hh]) (add_pos hu₀ hv).le hσ'
  have hz : 0 ≤ Z := by unfold Z; linarith only [hD]
  have mix := WideBlend.mix E T r h x w t u v Z G m (1/2) σ (1/3)
    ht ht' hu₀ hu' hv hv' hz (by norm_num) hσ hn hbase h₁ h₂ h₃
  have hlow : 1/9 ≤ gain D d p q r h m t (u+v) σ ν :=
    lower D d p q r h m t (u+v) σ hD hd hs hm hp hq hr hh hAt hF hc
  unfold gain at hlow
  rw [hE] at mix
  dsimp only [Z,G] at mix hlow
  linarith only [mix,hb,hlow]

theorem bound : WideNormalize.RationalBound := WideClose.finish hard

end WideFinal

namespace WideNormalize

def Large : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
    1/4 < a → a ≤ b → a+b < 5/8 → a+b+(∑ j,s j)=1 → (∀ j,0 < s j) →
    b < s 0+s 2+s 4 → (∀ j,s j+s (j+2)+s (j+4) ≤ s 0+s 2+s 4) →
    z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ 1/9 →
    WideTrial.Costly a b z s L R → False

lemma shift (i : Fin 7) (f : Fin 7 → ℚ) : (∑ j, f (i+j)) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.addLeft i) f

lemma rotate_test {a b z : ℚ} {s L R : Fin 7 → ℚ} (i : Fin 7)
    (hc : WideTrial.Costly a b z s L R) :
    WideTrial.Costly a b z (fun j => s (i+j)) (fun j => L (i+j)) (fun j => R (i+j)) := by
  intro u v w hu hv hw ht
  let w' (j : Fin 7) := w (j-i)
  have h (f : Fin 7 → ℚ) : (∑ j, f j*w' j) = ∑ j, f (i+j)*w j := by
    rw [← shift i (fun j => f j*w' j)]
    simp only [w', add_sub_cancel_left]
  have h' : (∑ j,s j*s (j+1)*w' j*w' (j+1)) = ∑ j, s (i+j)*s (i+(j+1))*w j*w (j+1) := by
    rw [← shift i (fun j => s j*s (j+1)*w' j*w' (j+1))]
    simp only [w', add_assoc, add_sub_cancel_left]
  have hw' (j : Fin 7) := hw (j-i)
  have ht' := hc u v w' hu hv hw' (by rw [h]; exact ht)
  rw [h,h,h'] at ht'
  exact ht'

theorem rotated (hsml : RationalBound) (hlge : Large) (i : Fin 7)
    (a b z : ℚ) (s L R : Fin 7 → ℚ)
    (ha : 93/500 < a) (hab : a ≤ b) (hab' : a+b < 5/8) (hb : b < 69/200)
    (hA : 1/2 < a+b) (hm : a+b+(∑ j,s j)=1) (hs : ∀ j,0 < s j)
    (hk : b < s i+s (i+2)+s (i+4))
    (hmax : ∀ j,s j+s (j+2)+s (j+4) ≤ s i+s (i+2)+s (i+4))
    (hp : ∀ j,0 ≤ L j ∧ 0 ≤ R j)
    (he : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ 1/9)
    (hc : WideTrial.Costly a b z s L R) : False := by
  let S (j : Fin 7) := s (i+j)
  let P (j : Fin 7) := L (i+j)
  let Q (j : Fin 7) := R (i+j)
  have hm' : a+b+(∑ j,S j)=1 := by rw [show (∑ j,S j) = ∑ j,s j from shift i s]; exact hm
  have hk' : b < S 0+S 2+S 4 := by simpa only [S,add_zero] using hk
  have hmax' (j : Fin 7) : S j+S (j+2)+S (j+4) ≤ S 0+S 2+S 4 := by
    simpa only [S,add_assoc,add_zero] using hmax (i+j)
  have e : (∑ j,S j*S (j+1)) = ∑ j,s j*s (j+1) := by
    simpa only [S,add_assoc] using shift i (fun j => s j*s (j+1))
  have he' : z+(∑ j,P j)+(∑ j,Q j)+(∑ j,S j*S (j+1)) ≤ 1/9 := by
    rw [e, show (∑ j,P j) = ∑ j,L j from shift i L, show (∑ j,Q j) = ∑ j,R j from shift i R]
    exact he
  rcases le_or_gt a (1/4) with h|h
  · exact hsml a b z S P Q ha hab h hb hA hm' (fun j => hs (i+j)) hk' hmax'
      (fun j => hp (i+j)) he' (rotate_test i hc)
  · exact hlge a b z S P Q h hab hab' hm' (fun j => hs (i+j)) hk' hmax' he' (rotate_test i hc)

end WideNormalize

namespace WideNormalize

theorem arbitrary (hrat : RationalBound) (hlarge : Large) (i : Fin 7) (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) :
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f i
  0 < n → 9*e ≤ n^2 → (∑ j,m j)=n → (∀ j,0 < s j) →
  93*n < 500*a → a ≤ b → 8*(a+b) < 5*n → n < 2*(a+b) → 200*b < 69*n →
  b < k → (∀ j,f j ≤ k) →
  (∀ x y,B x y=B y x) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,B (.inr j) (.inr l)=if j+1=l∨l+1=j then s j*s l else 0) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False := by
  dsimp only
  intro hn hehi hmass hpos ha hab ha4 hroot hb hk hmax sym hdiag hcycle hedge hcut
  let N : ℚ := n
  let a₀ : ℕ := m (.inl 0)
  let b₀ : ℕ := m (.inl 1)
  let s₀ (j : Fin 7) : ℕ := m (.inr j)
  let Z : ℕ := B (.inl 0) (.inl 1)
  let U (j : Fin 7) : ℕ := B (.inl 0) (.inr j)
  let V (j : Fin 7) : ℕ := B (.inl 1) (.inr j)
  let a : ℚ := a₀/N
  let b : ℚ := b₀/N
  let s (j : Fin 7) : ℚ := s₀ j/N
  let z : ℚ := Z/N^2
  let L (j : Fin 7) : ℚ := U j/N^2
  let R (j : Fin 7) : ℚ := V j/N^2
  have Np : 0<N := by dsimp [N]; exact_mod_cast hn
  have N₂ : 0<N^2 := pow_pos Np 2
  have alo : (93/500 : ℚ) < a := by
    have h : (93 : ℚ)*N < 500*(a₀ : ℚ) := by dsimp only [N]; exact_mod_cast ha
    exact (lt_div_iff₀ Np).2 (by linarith only [h])
  have ab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hab) Np.le
  have ahi : a+b < 5/8 := by
    have h : 8*((a₀ : ℚ)+(b₀ : ℚ)) < 5*N := by dsimp only [N]; exact_mod_cast ha4
    simp only [a,b,←add_div,div_lt_iff₀ Np]
    linarith only [h]
  have bhi : b < 69/200 := by
    have h : (200 : ℚ)*(b₀ : ℚ) < 69*N := by dsimp only [N]; exact_mod_cast hb
    exact (div_lt_iff₀ Np).2 (by linarith only [h])
  have ablo : (1/2 : ℚ)<a+b := by
    have h : N < 2*((a₀ : ℚ)+(b₀ : ℚ)) := by dsimp only [N]; exact_mod_cast hroot
    simp only [a,b,←add_div,lt_div_iff₀ Np]
    linarith only [h]
  have mass : a+b+(∑ j,s j)=1 := by
    have h : a₀+b₀+(∑ j,s₀ j)=n := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two] using hmass
    have h' : (a₀ : ℚ)+(b₀ : ℚ)+(∑ j,(s₀ j : ℚ))=N := by dsimp only [N]; exact_mod_cast h
    simp only [a,b,s,←Finset.sum_div,←add_div,h',div_self Np.ne']
  have spos (j : Fin 7) : 0<s j := div_pos (by exact_mod_cast hpos j) Np
  have Pos (j : Fin 7) : 0 ≤ L j ∧ 0 ≤ R j :=
    ⟨div_nonneg (Nat.cast_nonneg (U j)) N₂.le, div_nonneg (Nat.cast_nonneg (V j)) N₂.le⟩
  have tr (j : Fin 7) : s j+s (j+2)+s (j+4)=((s₀ j+s₀ (j+2)+s₀ (j+4) : ℕ) : ℚ)/N := by
    simp only [s,Nat.cast_add,add_div]
  have kmin : b<s i+s (i+2)+s (i+4) := by
    simp only [b,tr,div_lt_div_iff_of_pos_right Np]
    exact_mod_cast hk
  have ktop (j : Fin 7) : s j+s (j+2)+s (j+4) ≤ s i+s (i+2)+s (i+4) := by
    rw [tr,tr,div_le_div_iff_of_pos_right Np]
    exact_mod_cast hmax j
  have symZ : B (.inl 1) (.inl 0)=Z := sym _ _
  have symU (j : Fin 7) : B (.inr j) (.inl 0)=U j := sym _ _
  have symV (j : Fin 7) : B (.inr j) (.inl 1)=V j := sym _ _
  have adj (j k : Fin 7) : k+1=j ↔ k=j-1 := by
    rw [eq_sub_iff_add_eq]
  have distinct : ∀ j : Fin 7, j+1 ≠ j-1 := by decide
  have cycleSplit (j k : Fin 7) :
      B (.inr j) (.inr k) =
        (if k=j+1 then s₀ j*s₀ k else 0)+(if k=j-1 then s₀ j*s₀ k else 0) := by
    simp only [hcycle, adj j k]
    by_cases h : k=j+1
    · simp [h,distinct j,s₀]
    · simp [h,Ne.symm h,s₀]
  have cycleQuad (w : Fin 7 → ℚ) :
      (∑ j,∑ k,(B (.inr j) (.inr k) : ℚ)*w j*w k) =
        2*(∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    let f (j k : Fin 7) := (s₀ j : ℚ)*(s₀ k : ℚ)*w j*w k
    have entry (j k : Fin 7) : (B (.inr j) (.inr k) : ℚ)*w j*w k =
        (if k=j+1 then f j k else 0)+(if k=j-1 then f j k else 0) := by
      rw [cycleSplit]
      split_ifs <;> simp [f,add_mul]
    simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have shift : (∑ j,f j (j-1))=∑ j,f j (j+1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => f j (j-1))]
      apply Finset.sum_congr rfl
      intro j _
      change f (j+1) ((j+1)-1) = f j (j+1)
      simp only [add_sub_cancel_right,f]
      ring
    rw [shift, two_mul]
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
      (∑ x,∑ y,(B x y : ℚ)*W x*W y) =
        2*((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    simp only [Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one,hdiag,symZ,symU,symV,
      Nat.cast_zero,zero_mul,zero_add,add_zero]
    simp only [Finset.sum_add_distrib,cycleQuad]
    have fA (j : Fin 7) : (B (.inl 0) (.inr j) : ℚ)*u*w j = (U j : ℚ)*w j*u := by
      dsimp only [U]
      ring
    have fB (j : Fin 7) : (B (.inl 1) (.inr j) : ℚ)*v*w j = (V j : ℚ)*w j*v := by
      dsimp only [V]
      ring
    simp only [fA,fB,←Finset.sum_mul]
    dsimp only [Z]
    ring
  have lifted (u v : ℚ) (w : Fin 7 → ℚ) :
      z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) =
        ((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
    have cyc (j : Fin 7) :
        s j*s (j+1)*w j*w (j+1) =
          ((s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
      dsimp only [s]
      rw [div_mul_div_comm, pow_two, div_mul_eq_mul_div, div_mul_eq_mul_div]
    simp only [cyc,z,L,R,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
  have total : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1))=(e : ℚ)/N^2 := by
    have W : (Sum.elim ![(1:ℚ),1] (fun _ : Fin 7 => 1) : Fin 2 ⊕ Fin 7 → ℚ) = fun _ => 1 := by
      funext x
      cases x with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    have hh := qform 1 1 (fun _ => 1)
    dsimp only at hh
    simp only [W,mul_one] at hh
    have h : (∑ x,∑ y,(B x y : ℚ))=2*(e : ℚ) := by exact_mod_cast hedge
    rw [h] at hh
    simpa only [mul_one] using (lifted 1 1 (fun _ => 1)).trans
      (congrArg (fun t : ℚ => t/N^2) (show _=(e : ℚ) by simp only [mul_one]; linarith only [hh]))
  have denhi : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ (1/9 : ℚ) := by
    have h : (9:ℚ)*(e : ℚ) ≤ N^2 := by dsimp only [N]; exact_mod_cast hehi
    rw [total,div_le_iff₀ N₂]
    linarith only [h]
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) (hm : 1/2 ≤ a*u+b*v+∑ j,s j*w j) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) := by
    let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
    have wh (i) : 0 ≤ W i ∧ W i ≤ 1 := by
      cases i with
      | inl i => fin_cases i <;> assumption
      | inr j => exact hw j
    have hh : (2:ℚ)*((n/2 : ℕ) : ℚ) ≤ N := by
      dsimp only [N]
      exact_mod_cast Nat.mul_div_le n 2
    have hmw : ((n/2 : ℕ) : ℚ) ≤ ∑ j,(m j : ℚ)*W j := by
      simp only [a,b,s,div_mul_eq_mul_div,←Finset.sum_div,←add_div,le_div_iff₀ Np] at hm
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two,W,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      change _ ≤ (a₀ : ℚ)*u+(b₀ : ℚ)*v+∑ j,(s₀ j : ℚ)*w j
      linarith only [hh,hm]
    have h := hcut W wh hmw
    rw [qform u v w] at h
    rw [lifted,lt_div_iff₀ N₂]
    linarith only [h]
  exact rotated hrat hlarge i a b z s L R alo ab ahi bhi ablo mass spos kmin ktop Pos denhi bad

end WideNormalize

-- The analytic lemma for a > 1/4 is reused from my #395249 (Apache-2.0).
-- Credit: @yi908478-oss
-- The new step only needs its rational form, so there is no parity assumption.
namespace ShadeBounds

def Z (D : ℚ) : ℚ := (1/50)*D/(1-D)

def e (D : ℚ) : ℚ := 2*(D*(1/50)-(D-1/2)*(1/9-Z D))

def U (D k : ℚ) : ℚ := 1/2-(1-D-k)

def lam (D k : ℚ) : ℚ := D/U D k

def W (D k : ℚ) : ℚ := 1/9-D*(1/50)/(1/2-k)-((1/2-k)*Z D+D*(1/50))/U D k

def chi (D k : ℚ) : ℚ := (e D-W D k)/lam D k

def beta (D k : ℚ) : ℚ := k-(2-lam D k/2)*(1-D-k)

def M (D k : ℚ) : ℚ := W D k-(3-lam D k)*(1-D-k)^2/4

def rho : ℚ := 37/46

/- Each polynomial below is homogeneous in s, D, k. We use exact
   Bernstein expansions on triangles, with s normalising the sum
   of the barycentric coordinates. The unit power (x+y+z)^n
   extracted from each expansion handles the entire boundary. -/

private def F1 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  225*h*r*(3*u-2*D)*t^2 - 2*w*s^2 + 150*h*r*((k-2*t)*u+D*t)*t

private theorem a1_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F1 (80*(x+y+z)) (50*x+46*y+40*z) (25*x+23*y+25*z) := by
  have he : F1 (80*(x+y+z)) (50*x+46*y+40*z) (25*x+23*y+25*z) =
      (x+y+z)^5 + ((((435899999*z^5 + 1462554995*y*z^4) + (1696633990*y^2*z^3 + (770738390*y^3*z^2 + 124886795*y^4*z)))) +
      (((23436199*y^5 + 1414724995*x*z^4) + (3029259980*x*y*z^3 + (1650139970*x*y^2*z^2 + 79652780*x*y^3*z)))) +
      (((40303795*x*y^4 + 2115449990*x^2*z^3) + (3458659970*x^2*y*z^2 + (2050747970*x^2*y^2*z + 797024390*x^2*y^3)))) +
      (((2723699990*x^3*z^2 + 4579159980*x^3*y*z) + (2457541990*x^3*y^2 + (2445449995*x^4*z + 2534204995*x^4*y)))) +
      (858374999*x^5)) := by
    dsimp only [F1]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b1_0 (D k : ℚ)
    (hx : 0 ≤ (-23+16*D+48*k)/160) (hy : 0 ≤ (5-16*k)/32) (hz : 0 ≤ (-D+2*k)/10) :
    0 < F1 1 D k := by
  let x : ℚ := (-23+16*D+48*k)/160
  let y : ℚ := (5-16*k)/32
  let z : ℚ := (-D+2*k)/10
  have hs : 80*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (50*x+46*y+40*z) = D := by dsimp only [x, y, z]; ring
  have hk : (25*x+23*y+25*z) = k := by dsimp only [x, y, z]; ring
  have h := a1_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a1_1 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F1 (80*(x+y+z)) (46*x+40*y+40*z) (23*x+20*y+25*z) := by
  have he : F1 (80*(x+y+z)) (46*x+40*y+40*z) (23*x+20*y+25*z) =
      (x+y+z)^5 + ((((435899999*z^5 + 1534299995*y*z^4) + (4003999990*y^2*z^3 + (6835199990*y^3*z^2 + 5593599995*y^4*z)))) +
      (((1663999999*y^5 + 1462554995*x*z^4) + (3939279980*x*y*z^3 + (9857279970*x*y^2*z^2 + 13181439980*x*y^3*z)))) +
      (((5781759995*x*y^4 + 1696633990*x^2*z^3) + (3305327970*x^2*y*z^2 + (8401343970*x^2*y^2*z + 6550399990*x^2*y^3)))) +
      (((770738390*x^3*z^2 + 1129388780*x^3*y*z) + (2653510390*x^3*y^2 + (124886795*x^4*z + 232496795*x^4*y)))) +
      (23436199*x^5)) := by
    dsimp only [F1]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b1_1 (D k : ℚ)
    (hx : 0 ≤ (-1+2*D)/12) (hy : 0 ≤ (23-16*D-48*k)/240) (hz : 0 ≤ (-D+2*k)/10) :
    0 < F1 1 D k := by
  let x : ℚ := (-1+2*D)/12
  let y : ℚ := (23-16*D-48*k)/240
  let z : ℚ := (-D+2*k)/10
  have hs : 80*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (46*x+40*y+40*z) = D := by dsimp only [x, y, z]; ring
  have hk : (23*x+20*y+25*z) = k := by dsimp only [x, y, z]; ring
  have h := a1_1 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a1_2 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F1 (16*(x+y+z)) (8*x+8*y+10*z) (5*x+8*y+5*z) := by
  have he : F1 (16*(x+y+z)) (8*x+8*y+10*z) (5*x+8*y+5*z) =
      (x+y+z)^5 + ((((274679*z^5 + 3228379*y*z^4) + (16709366*y^2*z^3 + (34197494*y^3*z^2 + 29884411*y^4*z)))) +
      (((9437183*y^5 + 782539*x*z^4) + (10068460*x*y*z^3 + (43845858*x*y^2*z^2 + 61980652*x*y^3*z)))) +
      (((27525115*x*y^4 + 871574*x^2*z^3) + (11588898*x^2*y*z^2 + (37271778*x^2*y^2*z + 27193334*x^2*y^3)))) +
      (((676934*x^3*z^2 + 6065644*x^3*y*z) + (10282742*x^3*y^2 + (452707*x^4*z + 1316827*x^4*y)))) +
      (139487*x^5)) := by
    dsimp only [F1]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b1_2 (D k : ℚ)
    (hx : 0 ≤ (5-6*D-4*k)/12) (hy : 0 ≤ (-5+16*k)/48) (hz : 0 ≤ (-1+2*D)/4) :
    0 < F1 1 D k := by
  let x : ℚ := (5-6*D-4*k)/12
  let y : ℚ := (-5+16*k)/48
  let z : ℚ := (-1+2*D)/4
  have hs : 16*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (8*x+8*y+10*z) = D := by dsimp only [x, y, z]; ring
  have hk : (5*x+8*y+5*z) = k := by dsimp only [x, y, z]; ring
  have h := a1_2 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a1_3 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F1 (16*(x+y+z)) (8*x+10*y+10*z) (8*x+5*y+6*z) := by
  have he : F1 (16*(x+y+z)) (8*x+10*y+10*z) (8*x+5*y+6*z) =
      (x+y+z)^5 + ((((1966079*z^5 + 7226875*y*z^4) + (10189430*y^2*z^3 + (6842630*y^3*z^2 + 2188675*y^4*z)))) +
      (((274679*y^5 + 14024699*x*z^4) + (42227180*x*y*z^3 + (45663842*x*y^2*z^2 + 20696940*x*y^3*z)))) +
      (((3228379*x*y^4 + 39714806*x^2*z^3) + (92696546*x^2*y*z^2 + (69710306*x^2*y^2*z + 16709366*x^2*y^3)))) +
      (((54657014*x^3*z^2 + 87580652*x^3*y*z) + (34197494*x^3*y^2 + (36438011*x^4*z + 29884411*x^4*y)))) +
      (9437183*x^5)) := by
    dsimp only [F1]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b1_3 (D k : ℚ)
    (hx : 0 ≤ (5-8*D)/16) (hy : 0 ≤ (1-D-k)) (hz : 0 ≤ (-5+6*D+4*k)/4) :
    0 < F1 1 D k := by
  let x : ℚ := (5-8*D)/16
  let y : ℚ := (1-D-k)
  let z : ℚ := (-5+6*D+4*k)/4
  have hs : 16*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (8*x+10*y+10*z) = D := by dsimp only [x, y, z]; ring
  have hk : (8*x+5*y+6*z) = k := by dsimp only [x, y, z]; ring
  have h := a1_3 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive1 {D k : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) :
    0 < F1 1 D k := by
  by_cases hs1 : 0 ≤ (5-6*D-4*k)
  · by_cases hs3 : 0 ≤ (5-16*k)
    · by_cases hs4 : 0 ≤ (-23+16*D+48*k)
      · apply b1_0 <;> linarith
      · apply b1_1 <;> linarith
    · apply b1_2 <;> linarith
  · apply b1_3 <;> linarith

theorem P1 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) (ht : t = 1-D-k) :
    M D k < beta D k*t/6 := by
  subst t
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive1 d0 d1 k0 k1
  have he : F1 1 D k =
      (3600*(1/2-(1-D-k))*(1/2-k)*(1-D))*((beta D k*(1-D-k)/6)-(M D k)) := by
    dsimp only [F1, M, beta, lam, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private def F2 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  h*r*(33075*u-16650*D)*t^2 - 74*w*s^2

private theorem a2_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F2 (96*(x+y+z)) (60*x+58*y+48*z) (30*x+29*y+32*z) := by
  have he : F2 (96*(x+y+z)) (60*x+58*y+48*z) (30*x+29*y+32*z) =
      (x+y+z)^5 + ((((182892625919*z^5 + 645154209787*y*z^4) + (798149246966*y^2*z^3 + (394283022326*y^3*z^2 + 59918910907*y^4*z)))) +
      (((651694679*y^5 + 584746795003*x*z^4) + (1387707236332*x*y*z^3 + (947696431074*x*y^2*z^2 + 151124488684*x*y^3*z)))) +
      (((559512139*x*y^4 + 617142288374*x^2*z^3) + (803705757666*x^2*y*z^2 + (189987383778*x^2*y^2*z + 27917009846*x^2*y^3)))) +
      (((251912208374*x^3*z^2 + 167859800044*x^3*y*z) + (86943749750*x^3*y^2 + (68824194043*x^4*z + 88912556923*x^4*y)))) +
      (29983944959*x^5)) := by
    dsimp only [F2]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b2_0 (D k : ℚ)
    (hx : 0 ≤ (-29+18*D+60*k)/96) (hy : 0 ≤ (5-2*D-12*k)/16) (hz : 0 ≤ (-D+2*k)/16) :
    0 < F2 1 D k := by
  let x : ℚ := (-29+18*D+60*k)/96
  let y : ℚ := (5-2*D-12*k)/16
  let z : ℚ := (-D+2*k)/16
  have hs : 96*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (60*x+58*y+48*z) = D := by dsimp only [x, y, z]; ring
  have hk : (30*x+29*y+32*z) = k := by dsimp only [x, y, z]; ring
  have h := a2_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a2_1 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F2 (96*(x+y+z)) (58*x+48*y+48*z) (29*x+24*y+32*z) := by
  have he : F2 (96*(x+y+z)) (58*x+48*y+48*z) (29*x+24*y+32*z) =
      (x+y+z)^5 + ((((182892625919*z^5 + 947191283707*y*z^4) + (2530713010166*y^2*z^3 + (3646612832246*y^3*z^2 + 2549377400827*y^4*z)))) +
      (((669178920959*y^5 + 645154209787*x*z^4) + (2639254781932*x*y*z^3 + (5813424488418*x*y^2*z^2 + 6176455262188*x*y^3*z)))) +
      (((2336539115515*x*y^4 + 798149246966*x^2*z^3) + (2358612246498*x^2*y*z^2 + (4090965368802*x^2*y^2*z + 2498073108470*x^2*y^3)))) +
      (((394283022326*x^3*z^2 + 682431418348*x^3*y*z) + (865393873910*x^3*y^2 + (59918910907*x^4*z + 16753279675*x^4*y)))) +
      (651694679*x^5)) := by
    dsimp only [F2]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b2_1 (D k : ℚ)
    (hx : 0 ≤ (-1+2*D)/20) (hy : 0 ≤ (29-18*D-60*k)/480) (hz : 0 ≤ (-D+2*k)/16) :
    0 < F2 1 D k := by
  let x : ℚ := (-1+2*D)/20
  let y : ℚ := (29-18*D-60*k)/480
  let z : ℚ := (-D+2*k)/16
  have hs : 96*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (58*x+48*y+48*z) = D := by dsimp only [x, y, z]; ring
  have hk : (29*x+24*y+32*z) = k := by dsimp only [x, y, z]; ring
  have h := a2_1 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a2_2 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F2 (48*(x+y+z)) (24*x+24*y+30*z) (16*x+24*y+15*z) := by
  have he : F2 (48*(x+y+z)) (24*x+24*y+30*z) (16*x+24*y+15*z) =
      (x+y+z)^5 + ((((936998279*z^5 + 19959973339*y*z^4) + (134655561206*y^2*z^3 + (299183652854*y^3*z^2 + 268690784251*y^4*z)))) +
      (((84849721343*y^5 + 2150756059*x*z^4) + (70316356588*x*y*z^3 + (386356137954*x*y^2*z^2 + 585305948140*x*y^3*z)))) +
      (((267119493115*x*y^4 + 7872256502*x^2*z^3) + (108349304802*x^2*y*z^2 + (373191376866*x^2*y^2*z + 281784877046*x^2*y^3)))) +
      (((19285696502*x^3*z^2 + 84603764716*x^3*y*z) + (120331173878*x^3*y^2 + (18273337339*x^4*z + 26531463163*x^4*y)))) +
      (5715394559*x^5)) := by
    dsimp only [F2]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b2_2 (D k : ℚ)
    (hx : 0 ≤ (5-6*D-4*k)/32) (hy : 0 ≤ (-5+2*D+12*k)/96) (hz : 0 ≤ (-1+2*D)/12) :
    0 < F2 1 D k := by
  let x : ℚ := (5-6*D-4*k)/32
  let y : ℚ := (-5+2*D+12*k)/96
  let z : ℚ := (-1+2*D)/12
  have hs : 48*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (24*x+24*y+30*z) = D := by dsimp only [x, y, z]; ring
  have hk : (16*x+24*y+15*z) = k := by dsimp only [x, y, z]; ring
  have h := a2_2 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a2_3 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F2 (16*(x+y+z)) (8*x+10*y+10*z) (8*x+5*y+6*z) := by
  have he : F2 (16*(x+y+z)) (8*x+10*y+10*z) (8*x+5*y+6*z) =
      (x+y+z)^5 + ((((72744959*z^5 + 254607355*y*z^4) + (329237270*y^2*z^3 + (190282070*y^3*z^2 + 46763155*y^4*z)))) +
      (((3855959*y^5 + 518914043*x*z^4) + (1515519980*x*y*z^3 + (1549057634*x*y^2*z^2 + 635649900*x*y^3*z)))) +
      (((82139803*x*y^4 + 1469448182*x^2*z^3) + (3372941282*x^2*y*z^2 + (2451295202*x^2*y^2*z + 554138102*x^2*y^3)))) +
      (((2022309878*x^3*z^2 + 3217752044*x^3*y*z) + (1231208438*x^3*y^2 + (1348206587*x^4*z + 1105723387*x^4*y)))) +
      (349175807*x^5)) := by
    dsimp only [F2]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b2_3 (D k : ℚ)
    (hx : 0 ≤ (5-8*D)/16) (hy : 0 ≤ (1-D-k)) (hz : 0 ≤ (-5+6*D+4*k)/4) :
    0 < F2 1 D k := by
  let x : ℚ := (5-8*D)/16
  let y : ℚ := (1-D-k)
  let z : ℚ := (-5+6*D+4*k)/4
  have hs : 16*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (8*x+10*y+10*z) = D := by dsimp only [x, y, z]; ring
  have hk : (8*x+5*y+6*z) = k := by dsimp only [x, y, z]; ring
  have h := a2_3 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive2 {D k : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) :
    0 < F2 1 D k := by
  by_cases hs1 : 0 ≤ (5-6*D-4*k)
  · by_cases hs3 : 0 ≤ (5-2*D-12*k)
    · by_cases hs4 : 0 ≤ (-29+18*D+60*k)
      · apply b2_0 <;> linarith
      · apply b2_1 <;> linarith
    · apply b2_2 <;> linarith
  · apply b2_3 <;> linarith

theorem P2 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) (ht : t = 1-D-k) :
    M D k < 9*t^2/37 := by
  subst t
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive2 d0 d1 k0 k1
  have he : F2 1 D k =
      (133200*(1/2-(1-D-k))*(1/2-k)*(1-D))*((9*(1-D-k)^2/37)-(M D k)) := by
    dsimp only [F2, M, lam, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private def F3 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  225*h*r*((3*u-2*D)*t^2 + u*(4*k-s)*t) - 2*w*s^2

private theorem a3_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F3 (16*(x+y+z)) (8*x+8*y+10*z) (4*x+8*y+5*z) := by
  have he : F3 (16*(x+y+z)) (8*x+8*y+10*z) (4*x+8*y+5*z) =
      (x+y+z)^5 + ((((447479*z^5 + 4884379*y*z^4) + (19992566*y^2*z^3 + (36040694*y^3*z^2 + 29884411*y^4*z)))) +
      (((9437183*y^5 + 1292059*x*z^4) + (14112236*x*y*z^3 + (44769250*x*y^2*z^2 + 52625388*x*y^3*z)))) +
      (((20971515*x*y^4 + 2233590*x^2*z^3) + (18985954*x^2*y*z^2 + (37027810*x^2*y^2*z + 19726326*x^2*y^3)))) +
      (((3345398*x^3*z^2 + 15441900*x^3*y*z) + (12976118*x^3*y^2 + (2537467*x^4*z + 5316603*x^4*y)))) +
      (532479*x^5)) := by
    dsimp only [F3]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b3_0 (D k : ℚ)
    (hx : 0 ≤ (5-6*D-4*k)/16) (hy : 0 ≤ (-D+2*k)/8) (hz : 0 ≤ (-1+2*D)/4) :
    0 < F3 1 D k := by
  let x : ℚ := (5-6*D-4*k)/16
  let y : ℚ := (-D+2*k)/8
  let z : ℚ := (-1+2*D)/4
  have hs : 16*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (8*x+8*y+10*z) = D := by dsimp only [x, y, z]; ring
  have hk : (4*x+8*y+5*z) = k := by dsimp only [x, y, z]; ring
  have h := a3_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a3_1 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F3 (16*(x+y+z)) (8*x+10*y+10*z) (8*x+5*y+6*z) := by
  have he : F3 (16*(x+y+z)) (8*x+10*y+10*z) (8*x+5*y+6*z) =
      (x+y+z)^5 + ((((1966079*z^5 + 7572475*y*z^4) + (11492630*y^2*z^3 + (8574230*y^3*z^2 + 3135475*y^4*z)))) +
      (((447479*y^5 + 14024699*x*z^4) + (43955180*x*y*z^3 + (51059042*x*y^2*z^2 + 26005740*x*y^3*z)))) +
      (((4884379*x*y^4 + 39714806*x^2*z^3) + (95307746*x^2*y*z^2 + (75815906*x^2*y^2*z + 19992566*x^2*y^3)))) +
      (((54657014*x^3*z^2 + 88809452*x^3*y*z) + (36040694*x^3*y^2 + (36438011*x^4*z + 29884411*x^4*y)))) +
      (9437183*x^5)) := by
    dsimp only [F3]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b3_1 (D k : ℚ)
    (hx : 0 ≤ (5-8*D)/16) (hy : 0 ≤ (1-D-k)) (hz : 0 ≤ (-5+6*D+4*k)/4) :
    0 < F3 1 D k := by
  let x : ℚ := (5-8*D)/16
  let y : ℚ := (1-D-k)
  let z : ℚ := (-5+6*D+4*k)/4
  have hs : 16*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (8*x+10*y+10*z) = D := by dsimp only [x, y, z]; ring
  have hk : (8*x+5*y+6*z) = k := by dsimp only [x, y, z]; ring
  have h := a3_1 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive3 {D k : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) :
    0 < F3 1 D k := by
  by_cases hs1 : 0 ≤ (5-6*D-4*k)
  · apply b3_0 <;> linarith
  · apply b3_1 <;> linarith

theorem P3 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) (ht : t = 1-D-k) :
    M D k < (k-1/4)*t := by
  subst t
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive3 d0 d1 k0 k1
  have he : F3 1 D k =
      (3600*(1/2-(1-D-k))*(1/2-k)*(1-D))*(((k-1/4)*(1-D-k))-(M D k)) := by
    dsimp only [F3, M, lam, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private def F4 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  225*u*h*r*(2*t^2-(2*t-k)^2) - 2*w*s^2

private theorem a4_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F4 (84*(x+y+z)) (42*x+42*y+48*z) (21*x+28*y+24*z) := by
  have he : F4 (84*(x+y+z)) (42*x+42*y+48*z) (21*x+28*y+24*z) =
      (x+y+z)^5 + ((((210511871*z^5 + 811689979*y*z^4) + (2469035510*y^2*z^3 + (4506921206*y^3*z^2 + 3800418043*y^4*z)))) +
      (((1161699839*y^5 + 5084384251*x*z^4) + (17833955308*x*y*z^3 + (26320799202*x*y^2*z^2 + 19201238764*x*y^3*z)))) +
      (((5634244219*x*y^4 + 15994625462*x^2*z^3) + (42652461570*x^2*y*z^2 + (40213484610*x^2*y^2*z + 13417633142*x^2*y^3)))) +
      (((19371641174*x^3*z^2 + 34602059500*x^3*y*z) + (16067760902*x^3*y^2 + (10333942411*x^4*z + 9246404659*x^4*y)))) +
      (2123732519*x^5)) := by
    dsimp only [F4]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b4_0 (D k : ℚ)
    (hx : 0 ≤ (2-2*D-3*k)/21) (hy : 0 ≤ (-D+2*k)/14) (hz : 0 ≤ (-1+2*D)/12) :
    0 < F4 1 D k := by
  let x : ℚ := (2-2*D-3*k)/21
  let y : ℚ := (-D+2*k)/14
  let z : ℚ := (-1+2*D)/12
  have hs : 84*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (42*x+42*y+48*z) = D := by dsimp only [x, y, z]; ring
  have hk : (21*x+28*y+24*z) = k := by dsimp only [x, y, z]; ring
  have h := a4_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive4 {D k : ℚ} (d0 : 1/2 < D) (_d1 : D < 5/8)
    (k0 : D/2 < k) (_k1 : k < 1-D) (h : k ≤ 2*(1-D-k)) :
    0 < F4 1 D k := by
  apply b4_0 <;> linarith

theorem P4 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) (ht : t = 1-D-k) (h : k ≤ 2*t) :
    W D k < t^2/2-(2*t-k)^2/4 := by
  subst t
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive4 d0 d1 k0 k1 h
  have he : F4 1 D k =
      (3600*(1/2-(1-D-k))*(1/2-k)*(1-D))*(((1-D-k)^2/2-(2*(1-D-k)-k)^2/4)-(W D k)) := by
    dsimp only [F4, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private def F5 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  let v := 18*D*r-(2*D-s)*(50*r-9*D)
  225*D*h*r*t^3 - t*v*D*h*s + (k-t)*(v*u*h-w*s)*s

private theorem a5_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F5 (168*(x+y+z)) (84*x+84*y+96*z) (56*x+63*y+48*z) := by
  have he : F5 (168*(x+y+z)) (84*x+84*y+96*z) (56*x+63*y+48*z) =
      (x+y+z)^6 + ((((103195607039*z^6 + 276908212218*y*z^5) + (3202503671793*y^2*z^4 + (13474276687852*y^3*z^3 + 22243348963569*y^4*z^2)))) +
      (((16104034989498*y^5*z + 4306145403167*y^6) + (724375830522*x*z^5 + (4571410120674*x*y*z^4 + 26277195184068*x*y^2*z^3)))) +
      (((62221722151620*x*y^3*z^2 + 59898666832674*x*y^4*z) + (20102663923770*x*y^5 + (2655487328241*x^2*z^4 + 18478708899780*x^2*y*z^3)))) +
      (((64516958908326*x^2*y^2*z^2 + 87267066235716*x^2*y^3*z) + (38382054469905*x^2*y^4 + (5472374390764*x^3*z^3 + 30697818697668*x^3*y*z^2)))) +
      (((62774309574084*x^3*y^2*z + 38390694612460*x^3*y^3) + (6166701047793*x^4*z^2 + (22837160134626*x^4*y*z + 21321838863345*x^4*y^2)))) +
      ((3535284953082*x^5*z + (6323364569082*x^5*y + 806684368895*x^6)))) := by
    dsimp only [F5]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b5_0 (D k : ℚ)
    (hx : 0 ≤ (4-5*D-4*k)/28) (hy : 0 ≤ (-2+2*D+3*k)/21) (hz : 0 ≤ (-1+2*D)/24) :
    0 < F5 1 D k := by
  let x : ℚ := (4-5*D-4*k)/28
  let y : ℚ := (-2+2*D+3*k)/21
  let z : ℚ := (-1+2*D)/24
  have hs : 168*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (84*x+84*y+96*z) = D := by dsimp only [x, y, z]; ring
  have hk : (56*x+63*y+48*z) = k := by dsimp only [x, y, z]; ring
  have h := a5_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a5_1 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F5 (56*(x+y+z)) (28*x+32*y+32*z) (21*x+16*y+18*z) := by
  have he : F5 (56*(x+y+z)) (28*x+32*y+32*z) (21*x+16*y+18*z) =
      (x+y+z)^6 + ((((1093312511*z^6 + 3943464954*y*z^5) + (5174599665*y^2*z^4 + (2932162540*y^3*z^3 + 789381105*y^4*z^2)))) +
      (((323223546*y^5*z + 141557759*y^6) + (9500359674*x*z^5 + (30837502946*x*y*z^4 + 36480661444*x*y^2*z^3)))) +
      (((18818809796*x*y^3*z^2 + 4055138274*x*y^4*z) + (379846650*x*y^5 + (33014327793*x^2*z^4 + 90852228036*x^2*y*z^3)))) +
      (((87654712230*x^2*y^2*z^2 + 34204176324*x^2*y^3*z) + (4393009137*x^2*y^4 + (58920046060*x^3*z^3 + 127138608068*x^3*y*z^2)))) +
      (((86903753156*x^3*y^2*z + 18483232748*x^3*y^3) + (57238610673*x^4*z^2 + (85270612194*x^4*y*z + 30512138481*x^4*y^2)))) +
      ((28832744634*x^5*z + (22090582970*x^5*y + 5906920991*x^6)))) := by
    dsimp only [F5]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b5_1 (D k : ℚ)
    (hx : 0 ≤ (4-7*D)/28) (hy : 0 ≤ (3-3*D-4*k)/8) (hz : 0 ≤ (-4+5*D+4*k)/8) :
    0 < F5 1 D k := by
  let x : ℚ := (4-7*D)/28
  let y : ℚ := (3-3*D-4*k)/8
  let z : ℚ := (-4+5*D+4*k)/8
  have hs : 56*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (28*x+32*y+32*z) = D := by dsimp only [x, y, z]; ring
  have hk : (21*x+16*y+18*z) = k := by dsimp only [x, y, z]; ring
  have h := a5_1 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a5_2 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F5 (140*(x+y+z)) (84*x+82*y+80*z) (42*x+41*y+45*z) := by
  have he : F5 (140*(x+y+z)) (84*x+82*y+80*z) (42*x+41*y+45*z) =
      (x+y+z)^6 + ((((266921999999*z^6 + 1138567649994*y*z^5) + (1908479394985*y^2*z^4 + (1568543845980*y^3*z^3 + 636365009585*y^4*z^2)))) +
      (((109716539194*y^5*z + 5061572999*y^6) + (1314375299994*x*z^5 + (4506665029970*x*y*z^4 + 5729638445940*x*y^2*z^3)))) +
      (((3236483994740*x*y^3*z^2 + 738394554770*x*y^4*z) + (39265816794*x*y^5 + (2642742479985*x^2*z^4 + 6925859331940*x^2*y*z^3)))) +
      (((6141352358310*x^2*y^2*z^2 + 2018159746340*x^2*y^3*z) + (159719145585*x^2*y^4 + (2765655647980*x^3*z^3 + 5121423003140*x^3*y*z^2)))) +
      (((2724028619140*x^3*y^2*z + 348381532780*x^3*y^3) + (1580188377585*x^4*z^2 + (1798583337570*x^4*y*z + 403575446385*x^4*y^2)))) +
      ((464034547194*x^5*z + (234921523194*x^5*y + 54212659199*x^6)))) := by
    dsimp only [F5]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b5_2 (D k : ℚ)
    (hx : 0 ≤ (-41+56*D+28*k)/140) (hy : 0 ≤ (3-3*D-4*k)/10) (hz : 0 ≤ (-D+2*k)/10) :
    0 < F5 1 D k := by
  let x : ℚ := (-41+56*D+28*k)/140
  let y : ℚ := (3-3*D-4*k)/10
  let z : ℚ := (-D+2*k)/10
  have hs : 140*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (84*x+82*y+80*z) = D := by dsimp only [x, y, z]; ring
  have hk : (42*x+41*y+45*z) = k := by dsimp only [x, y, z]; ring
  have h := a5_2 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a5_3 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F5 (140*(x+y+z)) (82*x+80*y+80*z) (41*x+40*y+45*z) := by
  have he : F5 (140*(x+y+z)) (82*x+80*y+80*z) (41*x+40*y+45*z) =
      (x+y+z)^6 + ((((266921999999*z^6 + 962759999994*y*z^5) + (1263329999985*y^2*z^4 + (715859999980*y^3*z^3 + 192719999985*y^4*z^2)))) +
      (((78911999994*y^5*z + 34559999999*y^6) + (1138567649994*x*z^5 + (3127252549970*x*y*z^4 + 2829831699940*x*y^2*z^3)))) +
      (((969858799940*x*y^3*z^2 + 269083199970*x*y^4*z) + (140371199994*x*y^5 + (1908479394985*x^2*z^4 + 3681624629940*x^2*y*z^3)))) +
      (((1995208619910*x^2*y^2*z^2 + 440783679940*x^2*y^3*z) + (220057919985*x^2*y^4 + (1568543845980*x^3*z^3 + 1854436081940*x^3*y*z^2)))) +
      (((499664875940*x^3*y^2*z + 168590639980*x^3*y^3) + (636365009585*x^4*z^2 + (358770837170*x^4*y*z + 70755357585*x^4*y^2)))) +
      ((109716539194*x^5*z + (21473059194*x^5*y + 5061572999*x^6)))) := by
    dsimp only [F5]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b5_3 (D k : ℚ)
    (hx : 0 ≤ (-4+7*D)/14) (hy : 0 ≤ (41-56*D-28*k)/140) (hz : 0 ≤ (-D+2*k)/10) :
    0 < F5 1 D k := by
  let x : ℚ := (-4+7*D)/14
  let y : ℚ := (41-56*D-28*k)/140
  let z : ℚ := (-D+2*k)/10
  have hs : 140*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (82*x+80*y+80*z) = D := by dsimp only [x, y, z]; ring
  have hk : (41*x+40*y+45*z) = k := by dsimp only [x, y, z]; ring
  have h := a5_3 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive5 {D k : ℚ} (d0 : 1/2 < D) (_d1 : D < 5/8)
    (k0 : D/2 < k) (_k1 : k < 1-D) (h : 2*(1-D-k) ≤ k) (i : k ≤ 3*(1-D-k)) :
    0 < F5 1 D k := by
  by_cases hs0 : D ≤ 4/7
  · by_cases hs1 : 0 ≤ (4-5*D-4*k)
    · apply b5_0 <;> linarith
    · apply b5_1 <;> linarith
  · by_cases hs3 : 0 ≤ (-41+56*D+28*k)
    · apply b5_2 <;> linarith
    · apply b5_3 <;> linarith

theorem P5 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) (ht : t = 1-D-k) (h : 2*t ≤ k) (i : k ≤ 3*t) :
    e D < t^2/2+(2*k/t-2)*chi D k := by
  subst t
  have hD : 0 < D := by linarith
  have htpos : 0 < 1-D-k := by linarith
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive5 d0 d1 k0 k1 h i
  have he : F5 1 D k =
      (900*D*(1/2-k)*(1-D)*(1-D-k))*(((1-D-k)^2/2+(2*k/(1-D-k)-2)*chi D k)-(e D)) := by
    dsimp only [F5, chi, e, lam, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private def F6 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  let v := 18*D*r-(2*D-s)*(50*r-9*D)
  225*D*h*r*t^2 - v*D*h*s + 2*(v*u*h-w*s)*s

private theorem a6_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F6 (40*(x+y+z)) (20*x+20*y+24*z) (15*x+20*y+12*z) := by
  have he : F6 (40*(x+y+z)) (20*x+20*y+24*z) (15*x+20*y+12*z) =
      (x+y+z)^5 + ((((7372799*z^5 + 213196795*y*z^4) + (1558630390*y^2*z^3 + (3452927990*y^3*z^2 + 3020799995*y^4*z)))) +
      (((921599999*y^5 + 101068795*x*z^4) + (1618764780*x*y*z^3 + (6549055970*x*y^2*z^2 + 8555519980*x*y^3*z)))) +
      (((3500799995*x*y^4 + 436454390*x^2*z^3) + (3830527970*x^2*y*z^2 + (8573759970*x^2*y^2*z + 5107199990*x^2*y^3)))) +
      (((755999990*x^3*z^2 + 3609159980*x^3*y*z) + (3555299990*x^3*y^2 + (570119995*x^4*z + 1184199995*x^4*y)))) +
      (156899999*x^5)) := by
    dsimp only [F6]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b6_0 (D k : ℚ)
    (hx : 0 ≤ (3-4*D-2*k)/10) (hy : 0 ≤ (-3+3*D+4*k)/20) (hz : 0 ≤ (-1+2*D)/8) :
    0 < F6 1 D k := by
  let x : ℚ := (3-4*D-2*k)/10
  let y : ℚ := (-3+3*D+4*k)/20
  let z : ℚ := (-1+2*D)/8
  have hs : 40*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (20*x+20*y+24*z) = D := by dsimp only [x, y, z]; ring
  have hk : (15*x+20*y+12*z) = k := by dsimp only [x, y, z]; ring
  have h := a6_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a6_1 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F6 (10*(x+y+z)) (5*x+6*y+6*z) (5*x+3*y+4*z) := by
  have he : F6 (10*(x+y+z)) (5*x+6*y+6*z) (5*x+3*y+4*z) =
      (x+y+z)^5 + ((((319199*z^5 + 1070395*y*z^4) + (1292390*y^2*z^3 + (657590*y^3*z^2 + 123595*y^4*z)))) +
      (((7199*y^5 + 2038395*x*z^4) + (5686380*x*y*z^3 + (5443270*x*y^2*z^2 + 2003480*x*y^3*z)))) +
      (((208195*x*y^4 + 5132190*x^2*z^3) + (11163970*x^2*y*z^2 + (7542620*x^2*y^2*z + 1522090*x^2*y^3)))) +
      (((6327990*x^3*z^2 + 9499980*x^3*y*z) + (3371990*x^3*y^2 + (3814995*x^4*z + 2949995*x^4*y)))) +
      (899999*x^5)) := by
    dsimp only [F6]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b6_1 (D k : ℚ)
    (hx : 0 ≤ (3-5*D)/5) (hy : 0 ≤ (1-D-k)) (hz : 0 ≤ (-3+4*D+2*k)/2) :
    0 < F6 1 D k := by
  let x : ℚ := (3-5*D)/5
  let y : ℚ := (1-D-k)
  let z : ℚ := (-3+4*D+2*k)/2
  have hs : 10*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (5*x+6*y+6*z) = D := by dsimp only [x, y, z]; ring
  have hk : (5*x+3*y+4*z) = k := by dsimp only [x, y, z]; ring
  have h := a6_1 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a6_2 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F6 (80*(x+y+z)) (48*x+48*y+50*z) (24*x+32*y+25*z) := by
  have he : F6 (80*(x+y+z)) (48*x+48*y+50*z) (24*x+32*y+25*z) =
      (x+y+z)^5 + ((((973124999*z^5 + 9374399995*y*z^4) + (32805951990*y^2*z^3 + (51854745590*y^3*z^2 + 37909299195*y^4*z)))) +
      (((10459545599*y^5 + 3791399995*x*z^4) + (31335743980*x*y*z^3 + (86496255970*x*y^2*z^2 + 94040883180*x*y^3*z)))) +
      (((35074867195*x*y^4 + 5753791990*x^2*z^3) + (38558515170*x^2*y*z^2 + (75216486370*x^2*y^2*z + 42349363190*x^2*y^3)))) +
      (((4262604790*x^3*z^2 + 20647935980*x^3*y*z) + (21548236790*x^3*y^2 + (1563033595*x^4*z + 4050124795*x^4*y)))) +
      (235929599*x^5)) := by
    dsimp only [F6]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b6_2 (D k : ℚ)
    (hx : 0 ≤ (5-7*D-2*k)/16) (hy : 0 ≤ (-D+2*k)/16) (hz : 0 ≤ (-3+5*D)/10) :
    0 < F6 1 D k := by
  let x : ℚ := (5-7*D-2*k)/16
  let y : ℚ := (-D+2*k)/16
  let z : ℚ := (-3+5*D)/10
  have hs : 80*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (48*x+48*y+50*z) = D := by dsimp only [x, y, z]; ring
  have hk : (24*x+32*y+25*z) = k := by dsimp only [x, y, z]; ring
  have h := a6_2 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a6_3 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F6 (80*(x+y+z)) (48*x+50*y+50*z) (32*x+25*y+30*z) := by
  have he : F6 (80*(x+y+z)) (48*x+50*y+50*z) (32*x+25*y+30*z) =
      (x+y+z)^5 + ((((7199999999*z^5 + 27119999995*y*z^4) + (39048749990*y^2*z^3 + (26510624990*y^3*z^2 + 8354999995*y^4*z)))) +
      (((973124999*y^5 + 38879999995*x*z^4) + (118102399980*x*y*z^3 + (128768199970*x*y^2*z^2 + 58920199980*x*y^3*z)))) +
      (((9374399995*x*y^4 + 83914239990*x^2*z^3) + (192780031970*x^2*y*z^2 + (141585343970*x^2*y^2*z + 32805951990*x^2*y^3)))) +
      (((90448281590*x^3*z^2 + 139707187180*x^3*y*z) + (51854745590*x^3*y^2 + (48673587195*x^4*z + 37909299195*x^4*y)))) +
      (10459545599*x^5)) := by
    dsimp only [F6]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b6_3 (D k : ℚ)
    (hx : 0 ≤ (5-8*D)/16) (hy : 0 ≤ (1-D-k)/5) (hz : 0 ≤ (-5+7*D+2*k)/10) :
    0 < F6 1 D k := by
  let x : ℚ := (5-8*D)/16
  let y : ℚ := (1-D-k)/5
  let z : ℚ := (-5+7*D+2*k)/10
  have hs : 80*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (48*x+50*y+50*z) = D := by dsimp only [x, y, z]; ring
  have hk : (32*x+25*y+30*z) = k := by dsimp only [x, y, z]; ring
  have h := a6_3 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive6 {D k : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) (h : 3*(1-D-k) ≤ k) :
    0 < F6 1 D k := by
  by_cases hs0 : D ≤ 3/5
  · by_cases hs1 : 0 ≤ (3-4*D-2*k)
    · apply b6_0 <;> linarith
    · apply b6_1 <;> linarith
  · by_cases hs1 : 0 ≤ (5-7*D-2*k)
    · apply b6_2 <;> linarith
    · apply b6_3 <;> linarith

theorem P6 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : D/2 < k) (k1 : k < 1-D) (ht : t = 1-D-k) (h : 3*t ≤ k) :
    e D < t^2/2+4*chi D k := by
  subst t
  have hD : 0 < D := by linarith
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive6 d0 d1 k0 k1 h
  have he : F6 1 D k =
      (900*D*(1/2-k)*(1-D))*(((1-D-k)^2/2+4*chi D k)-(e D)) := by
    dsimp only [F6, chi, e, lam, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private def F7 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  1223775*u*h*r*t^2 - 4232*w*s^2

private theorem a7_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F7 (8*(x+y+z)) (4*x+4*y+5*z) (2*x+3*y+2*z) := by
  have he : F7 (8*(x+y+z)) (4*x+4*y+5*z) (2*x+3*y+2*z) =
      (x+y+z)^5 + ((((39359159*z^5 + 61853983*y*z^4) + (21148898*y^2*z^3 + (85914386*y^3*z^2 + 159002215*y^4*z)))) +
      (((71741903*y^5 + 285264643*x*z^4) + (572964444*x*y*z^3 + (450135098*x*y^2*z^2 + 322435436*x*y^3*z)))) +
      (((160000139*x*y^4 + 865874086*x^2*z^3) + (1648702130*x^2*y*z^2 + (1078572482*x^2*y^2*z + 295744438*x^2*y^3)))) +
      (((1269796118*x^3*z^2 + 1806267116*x^3*y*z) + (644651510*x^3*y^2 + (876442555*x^4*z + 663780347*x^4*y)))) +
      (226615039*x^5)) := by
    dsimp only [F7]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b7_0 (D k : ℚ)
    (hx : 0 ≤ (7-8*D-8*k)/8) (hy : 0 ≤ (-1+4*k)/4) (hz : 0 ≤ (-1+2*D)/2) :
    0 < F7 1 D k := by
  let x : ℚ := (7-8*D-8*k)/8
  let y : ℚ := (-1+4*k)/4
  let z : ℚ := (-1+2*D)/2
  have hs : 8*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (4*x+4*y+5*z) = D := by dsimp only [x, y, z]; ring
  have hk : (2*x+3*y+2*z) = k := by dsimp only [x, y, z]; ring
  have h := a7_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a7_1 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F7 (40*(x+y+z)) (20*x+24*y+20*z) (20*x+12*y+15*z) := by
  have he : F7 (40*(x+y+z)) (20*x+24*y+20*z) (20*x+12*y+15*z) =
      (x+y+z)^5 + ((((224193449999*z^5 + 745892359995*y*z^4) + (882297375990*y^2*z^3 + (431709158390*y^3*z^2 + 79030476795*y^4*z)))) +
      (((7861043199*y^5 + 1741934049995*x*z^4) + (4730730079980*x*y*z^3 + (4226652063970*x*y^2*z^2 + 1265323468780*x*y^3*z)))) +
      (((26586316795*x*y^4 + 5891935799990*x^2*z^3) + (13079715199970*x^2*y*z^2 + (9038663039970*x^2*y^2*z + 1866183270390*x^2*y^3)))) +
      (((9466137599990*x^3*z^2 + 14950809599980*x^3*y*z) + (5694308351990*x^3*y^2 + (7042047999995*x^4*z + 5806981119995*x^4*y)))) +
      (1950105599999*x^5)) := by
    dsimp only [F7]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b7_1 (D k : ℚ)
    (hx : 0 ≤ (-3+3*D+4*k)/20) (hy : 0 ≤ (-1+2*D)/8) (hz : 0 ≤ (3-4*D-2*k)/10) :
    0 < F7 1 D k := by
  let x : ℚ := (-3+3*D+4*k)/20
  let y : ℚ := (-1+2*D)/8
  let z : ℚ := (3-4*D-2*k)/10
  have hs : 40*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (20*x+24*y+20*z) = D := by dsimp only [x, y, z]; ring
  have hk : (20*x+12*y+15*z) = k := by dsimp only [x, y, z]; ring
  have h := a7_1 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a7_2 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F7 (40*(x+y+z)) (24*x+25*y+20*z) (12*x+10*y+15*z) := by
  have he : F7 (40*(x+y+z)) (24*x+25*y+20*z) (12*x+10*y+15*z) =
      (x+y+z)^5 + ((((224193449999*z^5 + 496881937495*y*z^4) + (268482487490*y^2*z^3 + (66090337490*y^3*z^2 + 193293712495*y^4*z)))) +
      (((122997374999*y^5 + 745892359995*x*z^4) + (1023060919980*x*y*z^3 + (199461339970*x*y^2*z^2 + 313309359980*x*y^3*z)))) +
      (((391016579995*x*y^4 + 882297375990*x^2*z^3) + (562246327970*x^2*y*z^2 + (119586407970*x^2*y^2*z + 439637455990*x^2*y^3)))) +
      (((431709158390*x^3*z^2 + 78821516780*x^3*y*z) + (206232358390*x^3*y^2 + (79030476795*x^4*z + 42484940795*x^4*y)))) +
      (7861043199*x^5)) := by
    dsimp only [F7]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b7_2 (D k : ℚ)
    (hx : 0 ≤ (-7+8*D+8*k)/8) (hy : 0 ≤ (3-3*D-4*k)/5) (hz : 0 ≤ (3-4*D-2*k)/10) :
    0 < F7 1 D k := by
  let x : ℚ := (-7+8*D+8*k)/8
  let y : ℚ := (3-3*D-4*k)/5
  let z : ℚ := (3-4*D-2*k)/10
  have hs : 40*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (24*x+25*y+20*z) = D := by dsimp only [x, y, z]; ring
  have hk : (12*x+10*y+15*z) = k := by dsimp only [x, y, z]; ring
  have h := a7_2 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a7_3 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F7 (112*(x+y+z)) (56*x+67*y+70*z) (56*x+34*y+42*z) := by
  have he : F7 (112*(x+y+z)) (56*x+67*y+70*z) (56*x+34*y+42*z) =
      (x+y+z)^5 + ((((69920906280959*z^5 + 216754809470971*y*z^4) + (222782469931382*y^2*z^3 + (78222149854790*y^3*z^2 + 3844844215123*y^4*z)))) +
      (((1414892027303*y^5 + 498769131470843*x*z^4) + (1326832435855340*x*y*z^3 + (1148266663822178*x*y^2*z^2 + 338377486162668*x*y^3*z)))) +
      (((16051298078587*x*y^4 + 1412402306875382*x^2*z^3) + (3014922887495650*x^2*y*z^2 + (1941989097226722*x^2*y^2*z + 356815936838134*x^2*y^3)))) +
      (((1943801194610678*x^3*z^2 + 2916367705309164*x^3*y*z) + (1016504903335926*x^3*y^2 + (1295867463073787*x^4*z + 1011522444197883*x^4*y)))) +
      (335620350148607*x^5)) := by
    dsimp only [F7]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b7_3 (D k : ℚ)
    (hx : 0 ≤ (31-64*D+24*k)/1232) (hy : 0 ≤ (1-D-k)/11) (hz : 0 ≤ (-3+4*D+2*k)/28) :
    0 < F7 1 D k := by
  let x : ℚ := (31-64*D+24*k)/1232
  let y : ℚ := (1-D-k)/11
  let z : ℚ := (-3+4*D+2*k)/28
  have hs : 112*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (56*x+67*y+70*z) = D := by dsimp only [x, y, z]; ring
  have hk : (56*x+34*y+42*z) = k := by dsimp only [x, y, z]; ring
  have h := a7_3 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a7_4 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F7 (3584*(x+y+z)) (2240*x+2240*y+2144*z) (896*x+1043*y+1088*z) := by
  have he : F7 (3584*(x+y+z)) (2240*x+2240*y+2144*z) (896*x+1043*y+1088*z) =
      (x+y+z)^5 + ((((47475898317514211327*z^5 + 146627461179160657915*y*z^4) + (156307477395453640694*y^2*z^3 + (66552898447559946230*y^3*z^2 + 13271427933737275003*y^4*z)))) +
      (((3871638871572890879*y^5 + 155230573868768821243*x*z^4) + (424638128663625203692*x*y*z^3 + (484326309845813428194*x*y^2*z^2 + 321018079958406512620*x*y^3*z)))) +
      (((106058102059810817275*x*y^4 + 911769236390081986550*x^2*z^3) + (2676534430741039153122*x^2*y*z^2 + (2767383325706238296034*x^2*y^2*z + 1005381073709385891830*x^2*y^3)))) +
      (((2259477535590520455158*x^3*z^2 + 4628601630353931632620*x^3*y*z) + (2421436772163272048630*x^3*y^2 + (2165673460159330910203*x^4*z + 2228532473667602350075*x^4*y)))) +
      (710290312025478266879*x^5)) := by
    dsimp only [F7]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b7_4 (D k : ℚ)
    (hx : 0 ≤ (299-240*D-512*k)/75264) (hy : 0 ≤ (-3+4*D+2*k)/294) (hz : 0 ≤ (5-8*D)/768) :
    0 < F7 1 D k := by
  let x : ℚ := (299-240*D-512*k)/75264
  let y : ℚ := (-3+4*D+2*k)/294
  let z : ℚ := (5-8*D)/768
  have hs : 3584*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (2240*x+2240*y+2144*z) = D := by dsimp only [x, y, z]; ring
  have hk : (896*x+1043*y+1088*z) = k := by dsimp only [x, y, z]; ring
  have h := a7_4 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a7_5 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F7 (3584*(x+y+z)) (2240*x+2240*y+2144*z) (1043*x+1064*y+1088*z) := by
  have he : F7 (3584*(x+y+z)) (2240*x+2240*y+2144*z) (1043*x+1064*y+1088*z) =
      (x+y+z)^5 + ((((47475898317514211327*z^5 + 145398445080645206011*y*z^4) + (153435566538573742070*y^2*z^3 + (64813405496665964534*y^3*z^2 + 13431030878971625467*y^4*z)))) +
      (((4126435550948229119*y^5 + 146627461179160657915*x*z^4) + (296611644237661863916*x*y*z^3 + (157254489288561917922*x*y^2*z^2 + 15142695735352098796*x*y^3*z)))) +
      (((7747972237641646075*x*y^4 + 156307477395453640694*x^2*z^3) + (158991893270803611618*x^2*y*z^2 + (3248525168563175394*x^2*y^2*z + 2344573843579699190*x^2*y^3)))) +
      (((66552898447559946230*x^3*z^2 + 14809659131598041068*x^3*y*z) + (1823891542899793910*x^3*y^2 + (13271427933737275003*x^4*z + 6972493257586402555*x^4*y)))) +
      (3871638871572890879*x^5)) := by
    dsimp only [F7]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b7_5 (D k : ℚ)
    (hx : 0 ≤ (29-16*D-64*k)/1344) (hy : 0 ≤ (-299+240*D+512*k)/10752) (hz : 0 ≤ (5-8*D)/768) :
    0 < F7 1 D k := by
  let x : ℚ := (29-16*D-64*k)/1344
  let y : ℚ := (-299+240*D+512*k)/10752
  let z : ℚ := (5-8*D)/768
  have hs : 3584*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (2240*x+2240*y+2144*z) = D := by dsimp only [x, y, z]; ring
  have hk : (1043*x+1064*y+1088*z) = k := by dsimp only [x, y, z]; ring
  have h := a7_5 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a7_6 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F7 (448*(x+y+z)) (280*x+280*y+268*z) (133*x+168*y+136*z) := by
  have he : F7 (448*(x+y+z)) (280*x+280*y+268*z) (133*x+168*y+136*z) =
      (x+y+z)^5 + ((((1448849435959295*z^5 + 3937120476291067*y*z^4) + (80099481451315190*y^2*z^3 + (228129249209745398*y^3*z^2 + 221956924898279419*y^4*z)))) +
      (((71599008031703039*y^5 + 4437208407002107*x*z^4) + (13539560473743340*x*y*z^3 + (247367168411725794*x*y^2*z^2 + 464275713195442156*x*y^3*z)))) +
      (((223746900099071995*x*y^4 + 4682481888994550*x^2*z^3) + (21064755630772194*x^2*y*z^2 + (257925031353744354*x^2*y^2*z + 237083080021401590*x^2*y^3)))) +
      (((1977948165791798*x^3*z^2 + 17338353289479916*x^3*y*z) + (90681499877203190*x^3*y^2 + (409882534148299*x^4*z + 5872240742474395*x^4*y)))) +
      (125928819303839*x^5)) := by
    dsimp only [F7]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b7_6 (D k : ℚ)
    (hx : 0 ≤ (-31+64*D-24*k)/840) (hy : 0 ≤ (-29+16*D+64*k)/2240) (hz : 0 ≤ (5-8*D)/96) :
    0 < F7 1 D k := by
  let x : ℚ := (-31+64*D-24*k)/840
  let y : ℚ := (-29+16*D+64*k)/2240
  let z : ℚ := (5-8*D)/96
  have hs : 448*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (280*x+280*y+268*z) = D := by dsimp only [x, y, z]; ring
  have hk : (133*x+168*y+136*z) = k := by dsimp only [x, y, z]; ring
  have h := a7_6 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive7 {D k : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : 1/4 < k) (k1 : k < 1-D) :
    0 < F7 1 D k := by
  by_cases hs1 : 0 ≤ (3-4*D-2*k)
  · by_cases hs3 : 0 ≤ (7-8*D-8*k)
    · apply b7_0 <;> linarith
    · by_cases hs4 : 0 ≤ (-3+3*D+4*k)
      · apply b7_1 <;> linarith
      · apply b7_2 <;> linarith
  · by_cases hs3 : 0 ≤ (31-64*D+24*k)
    · apply b7_3 <;> linarith
    · by_cases hs4 : 0 ≤ (29-16*D-64*k)
      · by_cases hs5 : 0 ≤ (299-240*D-512*k)
        · apply b7_4 <;> linarith
        · apply b7_5 <;> linarith
      · apply b7_6 <;> linarith

theorem P7 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : 1/4 < k) (k1 : k < 1-D) (ht : t = 1-D-k) :
    W D k < (rho-rho^2/4)*t^2 := by
  subst t
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive7 d0 d1 k0 k1
  have he : F7 1 D k =
      (7617600*(1/2-(1-D-k))*(1/2-k)*(1-D))*(((rho-rho^2/4)*(1-D-k)^2)-(W D k)) := by
    dsimp only [F7, rho, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private def F8 (s D k : ℚ) : ℚ :=
  let r := s-D
  let t := r-k
  let h := s-2*k
  let u := s-2*t
  let w := (50*r+9*D)*u*h-18*D*(r*u+h*s)
  u*h*r*t*(255300*r+202575*t) - 4232*w*s^2

private theorem a8_0 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F8 (72*(x+y+z)) (36*x+36*y+45*z) (18*x+22*y+18*z) := by
  have he : F8 (72*(x+y+z)) (36*x+36*y+45*z) (18*x+22*y+18*z) =
      (x+y+z)^5 + ((((1238703940439*z^5 + 3705101623507*y*z^4) + (5638664102822*y^2*z^3 + (6372247156694*y^3*z^2 + 4425985229755*y^4*z)))) +
      (((1237922562815*y^5 + 7075856314147*x*z^4) + (22748595862156*x*y*z^3 + (33531215546562*x*y^2*z^2 + 25550278343404*x*y^3*z)))) +
      (((7732057049851*x*y^4 + 19772563318694*x^2*z^3) + (56370769356930*x^2*y*z^2 + (58879089018978*x^2*y^2*z + 21561028664822*x^2*y^3)))) +
      (((29151554074262*x^3*z^2 + 58639423958764*x^3*y*z) + (30547928286710*x^3*y^2 + (20879027259835*x^4*z + 21143918239483*x^4*y)))) +
      (5662884130559*x^5)) := by
    dsimp only [F8]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b8_0 (D k : ℚ)
    (hx : 0 ≤ (19-16*D-36*k)/144) (hy : 0 ≤ (-1+4*k)/16) (hz : 0 ≤ (-1+2*D)/18) :
    0 < F8 1 D k := by
  let x : ℚ := (19-16*D-36*k)/144
  let y : ℚ := (-1+4*k)/16
  let z : ℚ := (-1+2*D)/18
  have hs : 72*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (36*x+36*y+45*z) = D := by dsimp only [x, y, z]; ring
  have hk : (18*x+22*y+18*z) = k := by dsimp only [x, y, z]; ring
  have h := a8_0 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a8_1 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F8 (144*(x+y+z)) (72*x+87*y+72*z) (72*x+42*y+44*z) := by
  have he : F8 (144*(x+y+z)) (72*x+87*y+72*z) (72*x+42*y+44*z) =
      (x+y+z)^5 + ((((39613522010111*z^5 + 122245248734203*y*z^4) + (122842048497398*y^2*z^3 + (40929541310006*y^3*z^2 + 3366979170475*y^4*z)))) +
      (((2516690500775*y^5 + 25313855643643*x*z^4) + (35058408615916*x*y*z^3 + (19682748430818*x*y^2*z^2 + 36905937361900*x*y^3*z)))) +
      (((27243731237755*x*y^4 + 885834431152118*x^2*z^3) + (2915275019010018*x^2*y*z^2 + (3139400801018850*x^2*y^2*z + 1110092137044470*x^2*y^3)))) +
      (((3069195682185206*x^3*z^2 + 6442755795025900*x^3*y*z) + (3318435874160630*x^3*y^2 + (3348215868948475*x^4*z + 3411904757759995*x^4*y)))) +
      (1179154284281855*x^5)) := by
    dsimp only [F8]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b8_1 (D k : ℚ)
    (hx : 0 ≤ (-67+24*D+180*k)/5040) (hy : 0 ≤ (-1+2*D)/30) (hz : 0 ≤ (3-4*D-2*k)/56) :
    0 < F8 1 D k := by
  let x : ℚ := (-67+24*D+180*k)/5040
  let y : ℚ := (-1+2*D)/30
  let z : ℚ := (3-4*D-2*k)/56
  have hs : 144*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (72*x+87*y+72*z) = D := by dsimp only [x, y, z]; ring
  have hk : (72*x+42*y+44*z) = k := by dsimp only [x, y, z]; ring
  have h := a8_1 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a8_2 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F8 (144*(x+y+z)) (87*x+90*y+72*z) (42*x+36*y+44*z) := by
  have he : F8 (144*(x+y+z)) (87*x+90*y+72*z) (42*x+36*y+44*z) =
      (x+y+z)^5 + ((((39613522010111*z^5 + 141631527352315*y*z^4) + (203911909014518*y^2*z^3 + (180437251290614*y^3*z^2 + 118563251952379*y^4*z)))) +
      (((39638526094079*y^5 + 122245248734203*x*z^4) + (287809234670572*x*y*z^3 + (283978899972834*x*y^2*z^2 + 241226260683244*x*y^3*z)))) +
      (((122000313158779*x*y^4 + 122842048497398*x^2*z^3) + (143409799029858*x^2*y*z^2 + (128094457173090*x^2*y^2*z + 129717025015670*x^2*y^3)))) +
      (((40929541310006*x^3*z^2 + 8780312545900*x^3*y*z) + (54490046704694*x^3*y^2 + (3366979170475*x^4*z + 9651396757099*x^4*y)))) +
      (2516690500775*x^5)) := by
    dsimp only [F8]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b8_2 (D k : ℚ)
    (hx : 0 ≤ (-19+16*D+36*k)/168) (hy : 0 ≤ (67-24*D-180*k)/1008) (hz : 0 ≤ (3-4*D-2*k)/56) :
    0 < F8 1 D k := by
  let x : ℚ := (-19+16*D+36*k)/168
  let y : ℚ := (67-24*D-180*k)/1008
  let z : ℚ := (3-4*D-2*k)/56
  have hs : 144*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (87*x+90*y+72*z) = D := by dsimp only [x, y, z]; ring
  have hk : (42*x+36*y+44*z) = k := by dsimp only [x, y, z]; ring
  have h := a8_2 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a8_3 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F8 (40*(x+y+z)) (20*x+24*y+25*z) (20*x+12*y+15*z) := by
  have he : F8 (40*(x+y+z)) (20*x+24*y+25*z) (20*x+12*y+15*z) =
      (x+y+z)^5 + ((((406271999999*z^5 + 1321557919995*y*z^4) + (1520572191990*y^2*z^3 + (712746470390*y^3*z^2 + 115525836795*y^4*z)))) +
      (((7861043199*y^5 + 2898073599995*x*z^4) + (7888238239980*x*y*z^3 + (7243380255970*x*y^2*z^2 + 2451164620780*x*y^3*z)))) +
      (((193899724795*x*y^4 + 8206694399990*x^2*z^3) + (17628995839970*x^2*y*z^2 + (11686713215970*x^2*y^2*z + 2284466790390*x^2*y^3)))) +
      (((11294361599990*x^3*z^2 + 16869296639980*x^3*y*z) + (5955735551990*x^3*y^2 + (7529574399995*x^4*z + 5806981119995*x^4*y)))) +
      (1950105599999*x^5)) := by
    dsimp only [F8]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b8_3 (D k : ℚ)
    (hx : 0 ≤ (3-6*D+2*k)/40) (hy : 0 ≤ (1-D-k)/4) (hz : 0 ≤ (-3+4*D+2*k)/10) :
    0 < F8 1 D k := by
  let x : ℚ := (3-6*D+2*k)/40
  let y : ℚ := (1-D-k)/4
  let z : ℚ := (-3+4*D+2*k)/10
  have hs : 40*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (20*x+24*y+25*z) = D := by dsimp only [x, y, z]; ring
  have hk : (20*x+12*y+15*z) = k := by dsimp only [x, y, z]; ring
  have h := a8_3 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a8_4 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F8 (120*(x+y+z)) (75*x+75*y+72*z) (30*x+35*y+36*z) := by
  have he : F8 (120*(x+y+z)) (75*x+75*y+72*z) (30*x+35*y+36*z) =
      (x+y+z)^5 + ((((1910233497599*z^5 + 9463960166395*y*z^4) + (19854606643190*y^2*z^3 + (21942782063990*y^3*z^2 + 12625660799995*y^4*z)))) +
      (((2983702499999*y^5 + 159551078395*x*z^4) + (4679475494380*x*y*z^3 + (16776415655970*x*y^2*z^2 + 20275838999980*x*y^3*z)))) +
      (((8018358749995*x*y^4 + 5645696371190*x^2*z^3) + (29499373799970*x^2*y*z^2 + (46131336539970*x^2*y^2*z + 22341187124990*x^2*y^3)))) +
      (((34371634607990*x^3*z^2 + 81410660279980*x^3*y*z) + (48514732312490*x^3*y^2 + (42905192939995*x^4*z + 47138036062495*x^4*y)))) +
      (15929834624999*x^5)) := by
    dsimp only [F8]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b8_4 (D k : ℚ)
    (hx : 0 ≤ (3-2*D-6*k)/30) (hy : 0 ≤ (-3+4*D+2*k)/10) (hz : 0 ≤ (5-8*D)/24) :
    0 < F8 1 D k := by
  let x : ℚ := (3-2*D-6*k)/30
  let y : ℚ := (-3+4*D+2*k)/10
  let z : ℚ := (5-8*D)/24
  have hs : 120*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (75*x+75*y+72*z) = D := by dsimp only [x, y, z]; ring
  have hk : (30*x+35*y+36*z) = k := by dsimp only [x, y, z]; ring
  have h := a8_4 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem a8_5 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < x+y+z) : 0 < F8 (120*(x+y+z)) (75*x+75*y+72*z) (35*x+45*y+36*z) := by
  have he : F8 (120*(x+y+z)) (75*x+75*y+72*z) (35*x+45*y+36*z) =
      (x+y+z)^5 + ((((1910233497599*z^5 + 28072778342395*y*z^4) + (173197392307190*y^2*z^3 + (369499042655990*y^3*z^2 + 321138574559995*y^4*z)))) +
      (((98724095999999*y^5 + 9463960166395*x*z^4) + (109768688870380*x*y*z^3 + (509135623055970*x*y^2*z^2 + 724542855119980*x*y^3*z)))) +
      (((314783657999995*x*y^4 + 19854606643190*x^2*z^3) + (163932207263970*x^2*y*z^2 + (501345927359970*x^2*y^2*z + 355781807999990*x^2*y^3)))) +
      (((21942782063990*x^3*z^2 + 110956251599980*x^3*y*z) + (165457363499990*x^3*y^2 + (12625660799995*x^4*z + 28718819999995*x^4*y)))) +
      (2983702499999*x^5)) := by
    dsimp only [F8]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (pow_pos hs _) (by positivity)

private theorem b8_5 (D k : ℚ)
    (hx : 0 ≤ (-3+6*D-2*k)/20) (hy : 0 ≤ (-3+2*D+6*k)/60) (hz : 0 ≤ (5-8*D)/24) :
    0 < F8 1 D k := by
  let x : ℚ := (-3+6*D-2*k)/20
  let y : ℚ := (-3+2*D+6*k)/60
  let z : ℚ := (5-8*D)/24
  have hs : 120*(x+y+z) = 1 := by dsimp only [x, y, z]; ring
  have hd : (75*x+75*y+72*z) = D := by dsimp only [x, y, z]; ring
  have hk : (35*x+45*y+36*z) = k := by dsimp only [x, y, z]; ring
  have h := a8_5 x y z hx hy hz (by linarith only [hs])
  rw [hs, hd, hk] at h
  exact h

private theorem positive8 {D k : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : 1/4 < k) (k1 : k < 1-D) :
    0 < F8 1 D k := by
  by_cases hs1 : 0 ≤ (3-4*D-2*k)
  · by_cases hs3 : 0 ≤ (19-16*D-36*k)
    · apply b8_0 <;> linarith
    · by_cases hs4 : 0 ≤ (-67+24*D+180*k)
      · apply b8_1 <;> linarith
      · apply b8_2 <;> linarith
  · by_cases hs3 : 0 ≤ (3-6*D+2*k)
    · apply b8_3 <;> linarith
    · by_cases hs4 : 0 ≤ (3-2*D-6*k)
      · apply b8_4 <;> linarith
      · apply b8_5 <;> linarith

theorem P8 {D k t : ℚ} (d0 : 1/2 < D) (d1 : D < 5/8)
    (k0 : 1/4 < k) (k1 : k < 1-D) (ht : t = 1-D-k) :
    W D k < rho*t*((1-D)/6+(1/3-rho/4)*t) := by
  subst t
  have hr : 0 < 1-D := by linarith
  have hu : 0 < 1/2-(1-D-k) := by linarith
  have hH : 0 < 1/2-k := by linarith
  have hp := positive8 d0 d1 k0 k1
  have he : F8 1 D k =
      (7617600*(1/2-(1-D-k))*(1/2-k)*(1-D))*((rho*(1-D-k)*((1-D)/6+(1/3-rho/4)*(1-D-k)))-(W D k)) := by
    dsimp only [F8, rho, W, Z, U]
    field_simp (disch := first | positivity | linarith)
    ring
  rw [he] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

end ShadeBounds

/-
We only need the upper bound on the total cost and three particular
independent triples of the seven-cycle. All the trials have mass exactly 1/2.
-/

namespace SevenTrials

/-- The cost test with the weights on the cycle already fixed. -/
private def Test (a b z h A B c : ℚ) : Prop :=
  ∀ u v : ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    1/2 ≤ a*u + b*v + h → 1/50 < z*u*v + A*u + B*v + c

private lemma swap {a b z h A B c : ℚ} (T : Test a b z h A B c) :
    Test b a z h B A c := by
  intro u v hu hv hm
  linarith only [T v u hv hu (by linarith only [hm])]

/-- Prescribe the weight on the second part and top up with the first. -/
private lemma topUp {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (v : ℚ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hd : 0 ≤ 1/2-h-b*v ∧ 1/2-h-b*v ≤ a) :
    (1/50 - (B*v+c))*a < (z*v+A)*(1/2-h-b*v) := by
  let d := 1/2-h-b*v
  have hu : 0 ≤ d/a ∧ d/a ≤ 1 :=
    ⟨div_nonneg hd.1 ha.le, (div_le_iff₀ ha).mpr (by rw [one_mul]; exact hd.2)⟩
  have hm : 1/2 ≤ a*(d/a) + b*v + h := by
    rw [mul_div_cancel₀ _ ha.ne']
    dsimp [d]
    linarith
  apply (lt_div_iff₀ ha).mp
  rw [mul_div_assoc]
  linarith only [T (d/a) v hu hv hm]

/-- The two trials that use only one external part each. -/
private lemma single {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ 1/2-h ∧ 1/2-h ≤ a) :
    (a+b)*(1/50-c) < (1/2-h)*(A+B) := by
  have p := topUp T ha 0 (by norm_num) (by simpa using hd)
  have q := topUp (swap T) (ha.trans_le hab) 0 (by norm_num)
    (by simpa using And.intro hd.1 (hd.2.trans hab))
  linarith only [p, q]

/-- The two trials which include one external part in full. -/
private lemma both {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (hab : a ≤ b) (hd : b ≤ 1/2-h ∧ 1/2-h ≤ a+b) :
    (a+b)*(1/50-c) < (1/2-h)*(A+B) + (2*(1/2-h)-(a+b))*z := by
  have p := topUp T ha 1 (by norm_num) (by constructor <;> linarith [hd.1, hd.2])
  have q := topUp (swap T) (ha.trans_le hab) 1 (by norm_num)
    (by constructor <;> linarith [hd.1, hd.2])
  linarith only [p, q]

private lemma cost_z {a b z : ℚ} (T : Test a b z 0 0 0 0)
    (ha : 1/4 < a) (hab : a ≤ b) (hD : a+b < 5/8) :
    (1/50)*(a+b)/(1-(a+b)) < z := by
  have p := topUp T (by linarith) 1 (by norm_num) (by constructor <;> linarith)
  have q : (1/50)*a < z*(1/2-b) := by linarith only [p]
  have hr : 0 < 1-(a+b) := by linarith
  apply (div_lt_iff₀ hr).mpr
  have g := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+b-1/2 by linarith)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1/2-b by linarith)
  linarith only [mul_lt_mul_of_pos_right q hr, g]

private lemma cost_ring {a b z X Y E : ℚ} (T : Test a b z (1-(a+b)) X Y E)
    (ha : 1/4 < a) (hab : a ≤ b) (hD : a+b < 5/8)
    (hz : (1/50)*(a+b)/(1-(a+b)) < z) (hC : z+X+Y+E ≤ 1/9) :
    2*((a+b)*(1/50)-(a+b-1/2)*(1/9-(1/50)*(a+b)/(1-(a+b)))) < E := by
  have p := single T (by linarith) hab (by constructor <;> linarith)
  have hd : 0 < a+b-1/2 := by linarith
  linarith only [p, mul_le_mul_of_nonneg_left hC hd.le, mul_lt_mul_of_pos_left hz hd]

private lemma cost_gap {a b z h X Y P Q E w : ℚ}
    (ha : 1/4 < a) (hab : a ≤ b) (hh : 1/4 < h) (hr : h < 1-(a+b))
    (hz : (1/50)*(a+b)/(1-(a+b)) < z) (hC : z+X+Y+E ≤ 1/9)
    (Ti : Test a b z h P Q 0) (Tc : Test a b z (1-(a+b)-h) (X-P) (Y-Q) w) :
    E - (a+b)/(a+b-(1/2-h))*w <
      1/9 - (a+b)*(1/50)/(1/2-h) -
      ((1/2-h)*((1/50)*(a+b)/(1-(a+b))) + (a+b)*(1/50))/(a+b-(1/2-h)) := by
  have ha0 : 0 < a := by linarith
  have hH : 0 < 1/2-h := by linarith
  have hU : 0 < a+b-(1/2-h) := by linarith
  have p := single Ti ha0 hab (by constructor <;> linarith)
  have q := both Tc ha0 hab (by constructor <;> linarith)
  have pi : (a+b)*(1/50)/(1/2-h) < P+Q :=
    (div_lt_iff₀ hH).mpr (by linarith only [p])
  have r : ((1/2-h)*((1/50)*(a+b)/(1-(a+b))) + (a+b)*(1/50) - (a+b)*w) /
      (a+b-(1/2-h)) < 1/9 - (a+b)*(1/50)/(1/2-h) - E := by
    apply (div_lt_iff₀ hU).mpr
    linarith only [q, mul_le_mul_of_nonneg_left hC hU.le,
      mul_lt_mul_of_pos_left pi hU, mul_lt_mul_of_pos_left hz hH]
  rw [sub_div, ← div_mul_eq_mul_div₀ (a+b) w (a+b-(1/2-h))] at r
  linarith only [r]

private def Costly (a b z : ℚ) (s L R : Fin 7 → ℚ) : Prop :=
  ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
    (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
    1/2 ≤ a*u+b*v+∑ j, s j*w j →
    1/50 < z*u*v+(∑ j, L j*w j)*u+(∑ j, R j*w j)*v+∑ j, s j*s (j+1)*w j*w (j+1)

private def mass (s w : Fin 7 → ℚ) : ℚ := ∑ j, s j*w j

private def inside (s w : Fin 7 → ℚ) : ℚ := ∑ j, s j*s (j+1)*w j*w (j+1)

private lemma evaluate {a b z : ℚ} {s L R : Fin 7 → ℚ}
    (ht : Costly a b z s L R) (w : Fin 7 → ℚ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    Test a b z (mass s w) (mass L w) (mass R w) (inside s w) :=
  fun u v hu hv => ht u v w hu hv hw

private lemma mass_compl (s w : Fin 7 → ℚ) :
    mass s (fun j => 1-w j) = (∑ j, s j) - mass s w := by
  simp only [mass, mul_sub, mul_one, Finset.sum_sub_distrib]

private lemma inside_seven (s w : Fin 7 → ℚ) :
    inside s w =
      s 0*s 1*w 0*w 1 + s 1*s 2*w 1*w 2 + s 2*s 3*w 2*w 3 +
      s 3*s 4*w 3*w 4 + s 4*s 5*w 4*w 5 + s 5*s 6*w 5*w 6 + s 6*s 0*w 6*w 0 :=
  Fin.sum_univ_seven (fun j => s j*s (j+1)*w j*w (j+1))

private def pick (i j k p : Fin 7) : ℚ := if p = i ∨ p = j ∨ p = k then 1 else 0

private lemma pick_range (i j k p : Fin 7) : 0 ≤ pick i j k p ∧ pick i j k p ≤ 1 := by
  unfold pick
  split <;> norm_num

private def Triple (s : Fin 7 → ℚ) (i j k : Fin 7) (w : ℚ) : Prop :=
  mass s (pick i j k) = s i+s j+s k ∧ inside s (pick i j k) = 0 ∧
    inside s (fun p => 1-pick i j k p) = w

private lemma triple024 (s : Fin 7 → ℚ) : Triple s 0 2 4 (s 5*s 6) := by
  have v0 : pick 0 2 4 0 = 1 := rfl
  have v1 : pick 0 2 4 1 = 0 := rfl
  have v2 : pick 0 2 4 2 = 1 := rfl
  have v3 : pick 0 2 4 3 = 0 := rfl
  have v4 : pick 0 2 4 4 = 1 := rfl
  have v5 : pick 0 2 4 5 = 0 := rfl
  have v6 : pick 0 2 4 6 = 0 := rfl
  simp [Triple, mass, Fin.sum_univ_seven, inside_seven, v0, v1, v2, v3, v4, v5, v6]

private lemma triple246 (s : Fin 7 → ℚ) : Triple s 2 4 6 (s 0*s 1) := by
  have v0 : pick 2 4 6 0 = 0 := rfl
  have v1 : pick 2 4 6 1 = 0 := rfl
  have v2 : pick 2 4 6 2 = 1 := rfl
  have v3 : pick 2 4 6 3 = 0 := rfl
  have v4 : pick 2 4 6 4 = 1 := rfl
  have v5 : pick 2 4 6 5 = 0 := rfl
  have v6 : pick 2 4 6 6 = 1 := rfl
  simp [Triple, mass, Fin.sum_univ_seven, inside_seven, v0, v1, v2, v3, v4, v5, v6]

private lemma triple502 (s : Fin 7 → ℚ) : Triple s 5 0 2 (s 3*s 4) := by
  have v0 : pick 5 0 2 0 = 1 := rfl
  have v1 : pick 5 0 2 1 = 0 := rfl
  have v2 : pick 5 0 2 2 = 1 := rfl
  have v3 : pick 5 0 2 3 = 0 := rfl
  have v4 : pick 5 0 2 4 = 0 := rfl
  have v5 : pick 5 0 2 5 = 1 := rfl
  have v6 : pick 5 0 2 6 = 0 := rfl
  simp [Triple, mass, Fin.sum_univ_seven, inside_seven, v0, v1, v2, v3, v4, v5, v6]
  ring

private lemma gap_of_triple {a b z : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 1/4 < a) (hab : a ≤ b) (hm : a+b+(∑ j, s j) = 1)
    (hz : (1/50)*(a+b)/(1-(a+b)) < z)
    (hC : z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) ≤ 1/9)
    (ht : Costly a b z s L R)
    {i j k : Fin 7} {w : ℚ} (spec : Triple s i j k w)
    (hh : 1/4 < s i+s j+s k) (hr : s i+s j+s k < ∑ p, s p) :
    let D := a+b
    let H := 1/2-(s i+s j+s k)
    let U := D-H
    let Z := (1/50)*D/(1-D)
    (∑ p, s p*s (p+1)) - D/U*w < 1/9-D*(1/50)/H-(H*Z+D*(1/50))/U := by
  obtain ⟨hmass, hind, hc⟩ := spec
  have hS : (∑ p, s p) = 1-(a+b) := by linarith only [hm]
  have hi := evaluate ht (pick i j k) (pick_range i j k)
  rw [hmass, hind] at hi
  have hcompl := evaluate ht (fun p => 1-pick i j k p) (by
    intro p
    have h := pick_range i j k p
    constructor <;> linarith only [h.1, h.2])
  rw [mass_compl, hmass, hS, mass_compl, mass_compl, hc] at hcompl
  exact cost_gap ha hab hh (hr.trans_eq hS) hz hC hi hcompl

/-- Lower bound on the seven cycle and upper bounds with three choices of
the single edge surviving outside an independent triple. -/
theorem trials (a b z : ℚ) (s L R : Fin 7 → ℚ)
    (ha : 1/4 < a) (hab : a ≤ b) (hD : a+b < 5/8) (hm : a+b+(∑ j, s j) = 1)
    (hs : ∀ j, 0 < s j) (hk : b < s 0+s 2+s 4)
    (hC : z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) ≤ 1/9)
    (ht : ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
      (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
      1/2 ≤ a*u+b*v+∑ j, s j*w j →
      1/50 < z*u*v+(∑ j, L j*w j)*u+(∑ j, R j*w j)*v+∑ j, s j*s (j+1)*w j*w (j+1)) :
    let D := a+b
    let E := ∑ j, s j*s (j+1)
    let Z := (1/50)*D/(1-D)
    let e := 2*(D*(1/50)-(D-1/2)*(1/9-Z))
    let H (h : ℚ) := 1/2-h
    let U (h : ℚ) := D-H h
    let W (h : ℚ) := 1/9-D*(1/50)/H h-(H h*Z+D*(1/50))/U h
    let gap (h w : ℚ) := E-D/U h*w < W h
    e < E ∧ gap (s 0+s 2+s 4) (s 5*s 6) ∧
      (1/4 < s 2+s 4+s 6 → gap (s 2+s 4+s 6) (s 0*s 1)) ∧
      (1/4 < s 5+s 0+s 2 → gap (s 5+s 0+s 2) (s 3*s 4)) := by
  have bad : Costly a b z s L R := ht
  have T0 : Test a b z 0 0 0 0 := by
    simpa only [mass, inside, mul_zero, Finset.sum_const_zero]
      using evaluate bad (fun _ => 0) (by intro j; norm_num)
  have hz := cost_z T0 ha hab hD
  have T1 : Test a b z (1-(a+b)) (∑ j, L j) (∑ j, R j) (∑ j, s j*s (j+1)) := by
    rw [show 1-(a+b) = ∑ j, s j by linarith only [hm]]
    simpa only [mass, inside, mul_one]
      using evaluate bad (fun _ => 1) (by intro j; norm_num)
  refine ⟨cost_ring T1 ha hab hD hz hC, ?_, ?_, ?_⟩
  · apply gap_of_triple ha hab hm hz hC bad (triple024 s) ((ha.trans_le hab).trans hk)
    rw [Fin.sum_univ_seven]
    linarith only [hs 1, hs 3, hs 5, hs 6]
  · intro h
    apply gap_of_triple ha hab hm hz hC bad (triple246 s) h
    rw [Fin.sum_univ_seven]
    linarith only [hs 0, hs 1, hs 3, hs 5]
  · intro h
    apply gap_of_triple ha hab hm hz hC bad (triple502 s) h
    rw [Fin.sum_univ_seven]
    linarith only [hs 1, hs 3, hs 4, hs 6]

end SevenTrials

-- If at most one edge coefficient is negative, a choice a in {0, v, y} gives
-- E ≥ d²+n²+ck+a²+(k−t+c−n)a. After subtracting 2cd and the P4 threshold,
-- this bound becomes 2(n+c−t/2−a/4)² + (c−t+k/2+a)² + a(4t−a)/8.
namespace SevenSmall

/- If both coefficients in the second edge expansion are negative, the first
   expansion gives a lower bound by using the smaller of P and Q. -/
private theorem pivotBound {P Q k t x l u n : ℚ}
    (hk : k = x + u + l) (ht : t = P + Q) (hu : 0 ≤ u)
    (hPQ : P ≤ Q) (hQn : Q ≤ n) (hx : x ≤ P + (k - t)) :
    P^2 + (t - P)^2 + (k - t) * P ≤ P*x + Q*l + n*u := by
  subst k
  subst t
  linear_combination mul_nonneg (sub_nonneg.mpr hQn) hu +
    mul_nonneg (sub_nonneg.mpr hPQ) (sub_nonneg.mpr hx)

private theorem impossiblePivot {J k t E W c d lam : ℚ}
    (hJ0 : 0 ≤ J) (hJ : J^2 + (t - J)^2 + (k - t)*J ≤ E - c*d)
    (hcd0 : 0 ≤ c*d) (hcd4 : c*d ≤ t^2/4)
    (hW : E - lam*(c*d) < W) (hlam : 1 < lam) (hlam' : lam ≤ 2)
    (p2 : W - (3-lam)*t^2/4 < 9*t^2/37)
    (p4 : k ≤ 2*t → W < t^2/2 - (2*t-k)^2/4) : False := by
  rcases le_total k (2*t) with h | h
  · have he : t^2/2 - (2*t-k)^2/4 + t^2/4 ≤ E - c*d := by
      linear_combination hJ + sq_nonneg (k - t) / 8 +
        2 * sq_nonneg (J - t/2 + (k-t)/4)
    have hb : t^2/2 - (2*t-k)^2/4 ≤ E - lam*(c*d) := by
      linear_combination he + hcd4 + mul_le_mul_of_nonneg_right hlam' hcd0
    exact (not_lt.mpr hb) (hW.trans (p4 h))
  · have he : 7*t^2/8 ≤ E - c*d := by
      linear_combination hJ + mul_nonneg (sub_nonneg.mpr h) hJ0 +
        2 * sq_nonneg (J - t/4)
    have hb : 3*t^2/8 ≤ W - (3-lam)*t^2/4 := by
      linear_combination he + mul_le_mul_of_nonneg_left hcd4 (sub_nonneg.mpr hlam.le) +
        hW.le
    linarith only [hb, p2, sq_nonneg t]


private theorem oneCoefficient {x y u v l c d n k t E : ℚ}
    (hy : 0 < y) (hv : 0 < v) (hc : 0 < c) (hcd : c ≤ d)
    (hn : n = y + v) (ht : t = n + c + d) (hk : k = x + u + l)
    (hkt : t < k) (hf : 0 ≤ x - d) (hg : 0 ≤ l - c)
    (hx : x ≤ (d + y) + (k - t)) (hl : l ≤ (c + v) + (k - t))
    (hE : E = c*d + (d+y)*x + (c+v)*l + n*u)
    (hnc : c < n) (hbad : ¬ (d < v ∧ c < y)) :
    ∃ a : ℚ, 0 ≤ a ∧ a ≤ t ∧ d^2 + n^2 + c*k + a^2 + (k-t+c-n)*a ≤ E := by
  have hrow : E = d^2 + n^2 + c*k + (k-t)*(n-c) + y*(d-c) +
      (d-v)*(x-d) + (c-y)*(l-c) := by
    rw [hE, hk, ht, hn]
    ring
  have h0 := mul_nonneg hy.le (sub_nonneg.mpr hcd)
  subst n
  rw [hrow]
  by_cases hdv : v ≤ d
  · have h1 := mul_nonneg (sub_nonneg.mpr hdv) hf
    by_cases hcy : y ≤ c
    · refine ⟨0, le_rfl, by linarith only [ht,hy,hv,hc,hcd], ?_⟩
      linear_combination h0 + h1 + mul_nonneg (sub_nonneg.mpr hcy) hg +
        mul_nonneg (sub_nonneg.mpr hkt.le) (sub_nonneg.mpr hnc.le)
    · have h2 : (c-y)*(k-t+v) ≤ (c-y)*(l-c) :=
        mul_le_mul_of_nonpos_left (by linarith only [hl]) (sub_nonpos.mpr (lt_of_not_ge hcy).le)
      refine ⟨v, hv.le, by linarith only [ht,hy,hc,hcd], ?_⟩
      linear_combination h0 + h1 + h2
  · have hcy : y ≤ c := le_of_not_gt (fun h => hbad ⟨lt_of_not_ge hdv, h⟩)
    have h1 : (c-v)*(k-t+y) ≤ (d-v)*(x-d) := by
      calc
        _ ≤ (d-v)*(k-t+y) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hcd v) (by linarith only [hkt,hy])
        _ ≤ _ :=
          mul_le_mul_of_nonpos_left (by linarith only [hx]) (sub_nonpos.mpr (lt_of_not_ge hdv).le)
    refine ⟨y, hy.le, by linarith only [ht,hv,hc,hcd], ?_⟩
    linear_combination h0 + h1 + mul_nonneg (sub_nonneg.mpr hcy) hg

private theorem firstSquares {c d k n t a : ℚ}
    (ht : t = n + c + d) (ha : 0 ≤ a) (hat : a ≤ t) :
    t^2/2 - (2*t-k)^2/4 + 2*(c*d) ≤ d^2 + n^2 + c*k + a^2 + (k-t+c-n)*a := by
  have hs := mul_nonneg ha (show 0 ≤ 4*t - a by linarith only [ha,hat])
  have h₁ := sq_nonneg (n + c - t/2 - a/4)
  have h₂ := sq_nonneg (c - t + k/2 + a)
  subst t
  linear_combination 2 * h₁ + h₂ + hs / 8

private theorem secondSquares {c d k n t B : ℚ}
    (ht : t = n + c + d) (hc : 0 ≤ c)
    (h2 : 2 ≤ B) (h4 : B ≤ 4) (hBt : B*t ≤ 2*k - 2*t) :
    t^2/2 + B*(c*d) ≤ d^2 + n^2 + c*k := by
  have hp : 0 ≤ 1 + B - B^2/4 := by
    have h := mul_nonneg (show 0 ≤ B by linarith only [h2]) (sub_nonneg.mpr h4)
    nlinarith only [h]
  have h₁ := mul_le_mul_of_nonneg_right hBt hc
  have h₂ := mul_nonneg hp (sq_nonneg c)
  have h₃ := sq_nonneg (n - (t-c)/2 + B*c/4)
  subst t
  linear_combination h₁ / 2 + h₂ / 2 + 2 * h₃

private theorem coefficientChoice {k t e chi : ℚ} (ht : 0 < t) (hk : 2*t ≤ k)
    (p5 : 2*t ≤ k → k ≤ 3*t → e < t^2/2 + (2*k/t - 2)*chi)
    (p6 : 3*t ≤ k → e < t^2/2 + 4*chi) :
    ∃ B : ℚ, 2 ≤ B ∧ B ≤ 4 ∧ B*t ≤ 2*k - 2*t ∧ e < t^2/2 + B*chi := by
  rcases le_total k (3*t) with h | h
  · have hm : (2*k/t - 2)*t = 2*k - 2*t := by
      rw [sub_mul, div_mul_cancel₀ _ ht.ne']
    refine ⟨2*k/t - 2, ?_, ?_, hm.le, p5 hk h⟩
    · apply le_of_mul_le_mul_right _ ht
      linarith only [hm,hk]
    · apply le_of_mul_le_mul_right _ ht
      linarith only [hm,h]
  · exact ⟨4, by norm_num, le_rfl, by linarith only [h], p6 h⟩


/-- Under the two edge inequalities and the four scalar bounds, the two
    unpaired masses have sum at most the smaller endpoint of the paired edge. -/
theorem n_le_c {x y u v l c d n k t E W e lam chi : ℚ}
    (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hcd : c ≤ d)
    (hn : n = y + v) (ht : t = n + c + d) (hk : k = x + u + l)
    (hkt : t < k) (hf : 0 ≤ x - d) (hg : 0 ≤ l - c)
    (hx : x ≤ (d + y) + (k - t)) (hl : l ≤ (c + v) + (k - t))
    (hE : E = c*d + (d+y)*x + (c+v)*l + n*u)
    (hchi : chi < c*d) (hW : E - lam*(c*d) < W) (hWe : W = e - lam*chi)
    (hlam : 1 < lam) (hlam' : lam ≤ 2)
    (p2 : W - (3-lam)*t^2/4 < 9*t^2/37)
    (p4 : k ≤ 2*t → W < t^2/2 - (2*t-k)^2/4)
    (p5 : 2*t ≤ k → k ≤ 3*t → e < t^2/2 + (2*k/t - 2)*chi)
    (p6 : 3*t ≤ k → e < t^2/2 + 4*chi) :
    n ≤ c := by
  apply le_of_not_gt
  intro hnc
  have hd := hc.trans_le hcd
  have hcd0 := mul_nonneg hc.le hd.le
  have ht0 : 0 < t := by linarith only [ht,hnc,hc,hd]
  by_cases hbad : d < v ∧ c < y
  · have hcd4 : c*d ≤ t^2/4 := by
      have hs : (c+d)*(c+d) ≤ t*t := mul_self_le_mul_self
        (add_nonneg hc.le hd.le) (by linarith only [ht,hnc,hc])
      linear_combination hs / 4 + sq_nonneg (c - d) / 4
    rcases le_total (d+y) (c+v) with h | h
    · have hb := pivotBound (n := n) hk (show t = (d+y)+(c+v) by linarith only [ht,hn])
        hu.le h (by linarith only [hbad.2,hn]) hx
      refine impossiblePivot (add_nonneg hd.le hy.le) ?_ hcd0 hcd4 hW hlam hlam' p2 p4
      rw [hE]
      linear_combination hb
    · have hb := pivotBound (n := n) (show k = l+u+x by linarith only [hk])
        (show t = (c+v)+(d+y) by linarith only [ht,hn])
        hu.le h (by linarith only [hbad.1,hn]) hl
      refine impossiblePivot (add_nonneg hc.le hv.le) ?_ hcd0 hcd4 hW hlam hlam' p2 p4
      rw [hE]
      linear_combination hb
  obtain ⟨a,ha,hat,haE⟩ := oneCoefficient hy hv hc hcd hn ht hk hkt hf hg hx hl hE hnc hbad
  rcases le_total k (2*t) with h | h
  · have hb : t^2/2 - (2*t-k)^2/4 ≤ E - lam*(c*d) := by
      linear_combination firstSquares (k := k) ht ha hat + haE +
        mul_le_mul_of_nonneg_right hlam' hcd0
    exact (not_lt.mpr hb) (hW.trans (p4 h))
  · obtain ⟨B,h2,h4,hBt,hB⟩ := coefficientChoice ht0 h p5 p6
    have hs := secondSquares ht hc.le h2 h4 hBt
    have hp := mul_nonneg (show 0 ≤ k-t+c-n by linarith only [ht,h,hc,hd]) ha
    have hb := mul_le_mul_of_nonneg_left hchi.le (sub_nonneg.mpr (hlam'.trans h2))
    apply (not_le.mpr hB)
    linear_combination hs + haE + sq_nonneg a + hp + hb + hW.le + hWe

end SevenSmall

namespace SevenEnd

-- Strip the two nonnegative contributions one at a time. The strict
-- bound on M forces both the light pair and a small endpoint exchange.
private theorem estimates {β t n m M k : ℚ}
    (hb : 0 < β) (ht : 0 < t) (hn : 0 < n) (hs : 3*n ≤ t) (hm : 0 ≤ m)
    (gap : β*n + (t-2*n)*m < M) (p1 : M < β*t/6)
    (p2 : M < 9*t^2/37) (p3 : M < (k-1/4)*t) :
    n < t/6 ∧ m < 9*t/37 ∧ 1/4 < k-m := by
  have htn : 0 ≤ t-2*n := by linarith only [hs,hn]
  have b1 : n < t/6 := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    linarith only [gap, p1, mul_nonneg htn hm]
  have b2 : t*m < M := by
    by_contra! h
    have A : 0 < β*t-2*M := by linarith only [p1,mul_pos hb ht]
    linarith only [mul_nonneg htn (sub_nonneg.mpr h), mul_pos hn A,
      mul_lt_mul_of_pos_left gap ht]
  refine ⟨b1, (mul_lt_mul_iff_right₀ ht).mp ?_, ?_⟩
  · linarith only [b2,p2]
  · have mx : m < k-1/4 := (mul_lt_mul_iff_right₀ ht).mp (by linarith only [b2,p3])
    linarith only [mx]

-- The exchanged triple gives a second gap. The lower bound is affine in
-- n. Its values at 0 and t/6 are bounded using the same new triangle.
private theorem endpoints {r t m n w k ρ : ℚ}
    (hn : 0 ≤ n) (hn' : n ≤ t/6)
    (ht : 0 < t) (hT : t ≤ t+m) (hr : t+m ≤ r)
    (hρ : ρ*(t+m) ≤ t) (hk : r = t+k)
    (left : w < (ρ-ρ^2/4)*(t+m)^2)
    (right : w < ρ*(t+m)*(r/6+(1/3-ρ/4)*(t+m))) :
    w < 3*t^2/4+t*m+(k-3*t-4*m)*n := by
  have h1 : 0 ≤ t-ρ*(t+m) := sub_nonneg.mpr hρ
  rcases le_total 0 (k-3*t-4*m) with sign|sign
  · have h2 : 0 ≤ t+m-(t+ρ*(t+m))/4 := by linarith only [hρ,hT,ht]
    linarith only [mul_nonneg h1 h2, mul_nonneg sign hn, left]
  · have h2 : 0 ≤ r/6+(t+m)/3-(t+ρ*(t+m))/4 := by linarith only [hρ,hT,hr]
    linarith only [mul_nonneg h1 h2, mul_nonpos_of_nonpos_of_nonneg sign (sub_nonneg.mpr hn'),
      right, congrArg (fun x : ℚ => x*t) hk]

private theorem beta_pos {D k t L : ℚ}
    (ht : t = 1-D-k) (big : t < k) (small : t < 1/4)
    (hL : L*(1/2-t) = D) : 0 < k-(2-L/2)*t := by
  have f : 0 < 1-3*t := by linarith only [small]
  have g : 0 < 1-2*t := by linarith only [small]
  have eq : (k-(2-L/2)*t)*(1-2*t) = (k-t)*(1-3*t) := by
    linear_combination t * hL + t * ht
  exact pos_of_mul_pos_left (eq.symm ▸ mul_pos (sub_pos.mpr big) f) g.le

private theorem lower {x y u v l c d n k t m E : ℚ}
    (hy : 0 < y) (hv : 0 < v) (hcd : c ≤ d) (hnc : n ≤ c)
    (hn : n = y+v) (ht : t = n+c+d) (hk : k = x+u+l)
    (hE : E = c*d+(d+y)*x+(c+v)*l+n*u)
    (mf : m ≤ x-d) (mg : m ≤ l-c) :
    c^2+d^2+c*d+n*(k-d)+(t-2*n)*m ≤ E := by
  have dv : 0 ≤ d-v := by linarith only [hcd,hnc,hn,hy]
  have cy : 0 ≤ c-y := by linarith only [hnc,hn,hv]
  have p := mul_nonneg hy.le (sub_nonneg.mpr hcd)
  have q := mul_nonneg dv (sub_nonneg.mpr mf)
  have r := mul_nonneg cy (sub_nonneg.mpr mg)
  subst E k t n
  linarith only [p,q,r]

private theorem first_gap {c d n k t m E L W : ℚ}
    (ht : t = n+c+d) (lp : 1 < L) (lq : L ≤ 2)
    (first : E-L*(c*d) < W)
    (lo : c^2+d^2+c*d+n*(k-d)+(t-2*n)*m ≤ E) :
    (k-(2-L/2)*t)*n+(t-2*n)*m < W-(3-L)*t^2/4 := by
  have a := mul_nonneg (show 0 ≤ 4-L by linarith only [lq]) (sq_nonneg n)
  have b := mul_nonneg (show 0 ≤ L by linarith only [lp]) (sq_nonneg (d-c))
  subst t
  linarith only [a,b,sq_nonneg (d-c-n),first,lo]

private theorem last_gap {c d n k t m E : ℚ}
    (ht : t = n+c+d)
    (lo : c^2+d^2+c*d+n*(k-d)+(t-2*n)*m ≤ E) :
    3*t^2/4+t*m+(k-3*t-4*m)*n ≤ E-2*((d+m)*n) := by
  subst t
  linarith only [sq_nonneg (d-c-3*n),lo]

open ShadeBounds

private theorem lam_props {D k t : ℚ}
    (d0 : 1/2 < D) (k0 : 1/4 < k) (k1 : k < 1-D) (ht : t = 1-D-k) :
    1 < lam D k ∧ lam D k ≤ 2 ∧ lam D k*(1/2-t) = D := by
  have p : 0 < 1/2-t := by linarith only [d0,k0,ht]
  unfold lam U
  rw [← ht]
  exact ⟨(lt_div_iff₀ p).mpr (by linarith only [d0,k1,ht]),
    (div_le_iff₀ p).mpr (by linarith only [d0,k0,ht]), div_mul_cancel₀ D p.ne'⟩

private theorem after_swap {D E k m n d x y : ℚ}
    (d0 : 1/2 < D) (k0 : 1/4 < k-m) (k1 : k-m < 1-D)
    (x0 : 0 ≤ x) (x1 : x ≤ d+m) (y0 : 0 ≤ y) (y1 : y ≤ n)
    (test : E-lam D (k-m)*(x*y) < W D (k-m)) :
    E-2*((d+m)*n) < W D (k-m) := by
  have hL := (lam_props d0 k0 k1 rfl).2.1
  have hxy := mul_le_mul x1 y1 y0 (x0.trans x1)
  linarith only [test, mul_le_mul_of_nonneg_right hL (mul_nonneg x0 y0), hxy]


-- Reflect the seven classes if necessary before calling this lemma.
private theorem ordered {D E x y u v l c d n k t : ℚ}
    (d0 : 1/2 < D) (d1 : D < 5/8)
    (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hcd : c ≤ d)
    (hn : n = y+v) (ht : t = n+c+d) (hk : k = x+u+l)
    (ht' : t = 1-D-k) (k0 : D/2 < k)
    (hf : 0 ≤ x-d) (hg : 0 ≤ l-c)
    (hx : x ≤ (d+y)+(k-t)) (hl : l ≤ (c+v)+(k-t))
    (hE : E = c*d+(d+y)*x+(c+v)*l+n*u)
    (he : e D < E) (first : E-lam D k*(c*d) < W D k)
    (ex : ∀ h, h = k-(x-d) → 1/4 < h → E-lam D h*(x*y) < W D h)
    (el : ∀ h, h = k-(l-c) → 1/4 < h → E-lam D h*(l*v) < W D h) :
    False := by
  have hn0 : 0 < n := hn.symm ▸ add_pos hy hv
  have ht0 : 0 < t := by linarith only [ht,hn0,hc,hcd]
  have k1 : k < 1-D := by linarith only [ht',ht0]
  have big : t < k := by linarith only [ht',k0,d0]
  have small : t < 1/4 := by linarith only [ht',k0,d0]
  obtain ⟨lp,lq,lmul⟩ := lam_props d0 (show 1/4 < k by linarith only [k0,d0]) k1 ht'
  have wchi : W D k = e D-lam D k*chi D k := by
    unfold chi
    rw [mul_div_cancel₀ _ (show lam D k ≠ 0 by linarith only [lp]), sub_sub_cancel]
  have hchi : chi D k < c*d := by
    apply (mul_lt_mul_iff_right₀ (show 0 < lam D k by linarith only [lp])).mp
    linarith only [he,first,wchi]
  have p2 := P2 d0 d1 k0 k1 ht'
  have p2' := p2
  unfold M at p2'
  rw [← ht'] at p2'
  have hnc := SevenSmall.n_le_c hy hu hv hc hcd hn ht hk big hf hg hx hl hE hchi first
    wchi lp lq p2' (P4 d0 d1 k0 k1 ht') (P5 d0 d1 k0 k1 ht') (P6 d0 d1 k0 k1 ht')
  let m := min (x-d) (l-c)
  have hm : 0 ≤ m := le_min hf hg
  have lo := lower hy hv hcd hnc hn ht hk hE (min_le_left (x-d) (l-c)) (min_le_right _ _)
  have gap : beta D k*n+(t-2*n)*m < M D k := by
    unfold M beta
    rw [← ht']
    exact first_gap ht lp lq first lo
  have hb : 0 < beta D k := by
    unfold beta
    rw [← ht']
    exact beta_pos ht' big small lmul
  have hs : 3*n ≤ t := by linarith only [hnc,hcd,ht]
  obtain ⟨h1,h2,h3⟩ := estimates hb ht0 hn0 hs hm gap (P1 d0 d1 k0 k1 ht')
    p2 (P3 d0 d1 k0 k1 ht')
  have low : k-m < 1-D := by linarith only [hm,k1]
  have test : E-2*((d+m)*n) < W D (k-m) := by
    rcases le_total (x-d) (l-c) with f|g
    · have eq : m = x-d := min_eq_left f
      exact after_swap d0 h3 low (show 0 ≤ x by linarith only [hc,hcd,hf])
        (by linarith only [eq]) hy.le (by linarith only [hn,hv]) (ex _ (by rw [eq]) h3)
    · have eq : m = l-c := min_eq_right g
      exact after_swap d0 h3 low (show 0 ≤ l by linarith only [hc,hg])
        (by linarith only [hcd,eq]) hv.le (by linarith only [hn,hy]) (el _ (by rw [eq]) h3)
  have ht2 : t+m = 1-D-(k-m) := by linarith only [ht']
  have r1 : t ≤ t+m := by linarith only [hm]
  have r2 : t+m ≤ 1-D := by linarith only [ht2,h3]
  have r3 : rho*(t+m) ≤ t := by unfold rho; linarith only [h2]
  have last := endpoints hn0.le h1.le ht0 r1 r2 r3 (show 1-D = t+k by linarith only [ht'])
    (P7 d0 d1 h3 low ht2) (P8 d0 d1 h3 low ht2)
  exact lt_irrefl _ (last.trans_le (last_gap ht lo) |>.trans test)

private theorem cycle {D E x y u v l c d k : ℚ}
    (d0 : 1/2 < D) (d1 : D < 5/8) (k0 : D/2 < k)
    (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (hk : k = x+u+l) (hm : D+(x+y+u+v+l+c+d) = 1)
    (k2 : u+l+d ≤ k) (k5 : c+x+u ≤ k) (k3 : v+c+x ≤ k) (k4 : l+d+y ≤ k)
    (hed : E = x*y+y*u+u*v+v*l+l*c+c*d+d*x)
    (he : e D < E) (first : E-lam D k*(c*d) < W D k)
    (gx : 1/4 < u+l+d → E-lam D (u+l+d)*(x*y) < W D (u+l+d))
    (gl : 1/4 < c+x+u → E-lam D (c+x+u)*(v*l) < W D (c+x+u)) :
    False := by
  let t := 1-D-k
  let n := y+v
  have ht : t = n+c+d := by dsimp [t,n]; linarith only [hm,hk]
  have hf : 0 ≤ x-d := by linarith only [hk,k2]
  have hg : 0 ≤ l-c := by linarith only [hk,k5]
  have hx : x ≤ (d+y)+(k-t) := by dsimp [t]; linarith only [k3,hm,hk]
  have hl : l ≤ (c+v)+(k-t) := by dsimp [t]; linarith only [k4,hm,hk]
  have ex : ∀ h, h = k-(x-d) → 1/4 < h → E-lam D h*(x*y) < W D h := by
    intro h hh hp
    have eq : h = u+l+d := by linarith only [hk,hh]
    rw [eq] at hp ⊢
    exact gx hp
  have el : ∀ h, h = k-(l-c) → 1/4 < h → E-lam D h*(l*v) < W D h := by
    intro h hh hp
    have eq : h = c+x+u := by linarith only [hk,hh]
    rw [eq] at hp ⊢
    rw [mul_comm l v]
    exact gl hp
  rcases le_total c d with h|h
  · exact ordered d0 d1 hy hu hv hc h (show n = y+v from rfl) ht hk rfl k0 hf hg hx hl
      (by dsimp [n]; linarith only [hed]) he first ex el
  · rw [mul_comm c d] at first
    exact ordered d0 d1 hv hu hy hd h (show n = v+y from add_comm _ _)
      (show t = n+d+c by linarith only [ht]) (show k = l+u+x by linarith only [hk])
      rfl k0 hg hf hl hx (by dsimp [n]; linarith only [hed]) he first el ex

private theorem as_gap {D E h w : ℚ}
    (s : E-D/(D-(1/2-h))*w <
      1/9-D*(1/50)/(1/2-h)-((1/2-h)*Z D+D*(1/50))/(D-(1/2-h))) :
    E-lam D h*w < W D h := by
  unfold lam W U
  rw [show 1/2-(1-D-h) = D-(1/2-h) by ring]
  exact s

theorem impossible (a b z : ℚ) (s L R : Fin 7 → ℚ)
    (ha : 1/4 < a) (hab : a ≤ b) (hD : a+b < 5/8) (hm : a+b+(∑ j, s j) = 1)
    (hs : ∀ j, 0 < s j) (hk : b < s 0+s 2+s 4)
    (hK : ∀ j, s j+s (j+2)+s (j+4) ≤ s 0+s 2+s 4)
    (hC : z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) ≤ 1/9)
    (ht : ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
      (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
      1/2 ≤ a*u+b*v+∑ j, s j*w j →
      1/50 < z*u*v+(∑ j, L j*w j)*u+(∑ j, R j*w j)*v+∑ j, s j*s (j+1)*w j*w (j+1)) :
    False := by
  obtain ⟨he,g,gx,gl⟩ := SevenTrials.trials a b z s L R ha hab hD hm hs hk hC ht
  have h0 : 1/2 < a+b := by linarith only [ha,hab]
  have k0 : (a+b)/2 < s 0+s 2+s 4 := by linarith only [hab,hk]
  have agg : a+b+(s 0+s 1+s 2+s 3+s 4+s 5+s 6) = 1 := by
    rw [Fin.sum_univ_seven] at hm
    exact hm
  have ed : (∑ j, s j*s (j+1)) =
      s 0*s 1+s 1*s 2+s 2*s 3+s 3*s 4+s 4*s 5+s 5*s 6+s 6*s 0 :=
    Fin.sum_univ_seven (fun j => s j*s (j+1))
  exact cycle h0 hD k0 (hs 1) (hs 2) (hs 3) (hs 5) (hs 6)
    (show s 0+s 2+s 4 = s 0+s 2+s 4 from rfl) agg (hK 2) (hK 5) (hK 3) (hK 4)
    ed he (as_gap g) (fun h => as_gap (gx h)) (fun h => as_gap (gl h))

end SevenEnd

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro n e m B i
  dsimp only
  intro hn _ _ hehi hmass hpos ha hab hroot hup hb _ _ _ hk _ hmax hsym hdiag hcycle
    hedge _ _ _ _ _ hcut
  exact WideNormalize.arbitrary WideFinal.bound SevenEnd.impossible i n e m B
    (by omega) hehi hmass hpos ha hab hup hroot hb hk hmax (fun x y => (hsym x y).1)
    hdiag hcycle hedge hcut
