import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @yi908478-oss
/-
A short proof for the small second root. We use both alternating triples
left by deleting a vertex of minimum mass m. The affine support from my
#401333, here with G = 191/2000 + 11D/200, bounds the cost outside the cycle.
The normalization builds on @bigdegenenergy's #393591 (Apache-2.0).

Subtract m at every vertex. The residual cycle is a path on six vertices.
A fractional pairing on the path has total mass F at least S - K - 4m
and forces residual edge cost at least F^2/2. Here S is the original
cycle mass and K is any upper bound on all independent triples.
Taking K = 7/25 gives a contradiction in both ranges of m.
This proves the step directly without the auxiliary scalar splits of #393145.
-/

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

namespace SmallPath

/-- Pair an endpoint with its neighbor, then pair that neighbor with the next vertex. -/
private lemma pair {a b c : ℚ} (hc : 0 ≤ c) :
    min a b ≤ min b (a+c) ∧ min b (a+c) ≤ min a b + c := by
  constructor
  · exact le_min (min_le_right _ _) ((min_le_left _ _).trans (le_add_of_nonneg_right hc))
  · rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact min_le_right _ _
    · rw [min_eq_right h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hc)

/-- The four possible outer choices leave an independent set of mass at most C. -/
private lemma mass {a b c d e f C : ℚ} (hc : 0 ≤ c)
    (h1 : a+c+e ≤ C) (h2 : b+d+f ≤ C) (h4 : d+f+a ≤ C) (h5 : e+b ≤ C) :
    a+b+c+d+e+f-C ≤ min a b + c + min e (f+d) := by
  rw [min_def, min_def]
  split <;> split <;> linarith only [hc, h1, h2, h4, h5]

/-- The total mass paired along the path is controlled by its edge products. -/
theorem bound {a b c d e f C : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h1 : a+c+e ≤ C) (h2 : b+d+f ≤ C) (h4 : d+f+a ≤ C)
    (h5 : e+b ≤ C) (h6 : f+a+c ≤ C) :
    ∃ F : ℚ, 0 ≤ F ∧ a+b+c+d+e+f-C ≤ F ∧ F^2 ≤ 2*(a*b+b*c+c*d+d*e+e*f) := by
  let p := min a b
  let q := min f e
  let u := min b (a+c)
  let v := min e (f+d)
  let z := min (p+c-u) (q+d-v)
  have hp : 0 ≤ p := le_min ha hb
  have hq : 0 ≤ q := le_min hf he
  have hL : p ≤ u ∧ u ≤ p+c := pair hc
  have hR : q ≤ v ∧ v ≤ q+d := pair hd
  have hu := hp.trans hL.1
  have hv := hq.trans hR.1
  have hz : 0 ≤ z := le_min (sub_nonneg.mpr hL.2) (sub_nonneg.mpr hR.2)
  refine ⟨u+v+z, add_nonneg (add_nonneg hu hv) hz, ?_, ?_⟩
  · have left : a+b+c+d+e+f-C ≤ p+c+v := mass hc h1 h2 h4 h5
    have right : f+e+d+c+b+a-C ≤ q+d+u :=
      mass hd (by linarith only [h2]) (by linarith only [h1])
        (by linarith only [h6]) (by linarith only [h5])
    unfold z
    rw [min_def]
    split <;> linarith only [left, right]
  · have hpa : p ≤ a := min_le_left _ _
    have hqf : q ≤ f := min_le_left _ _
    have hub : u ≤ b := min_le_left _ _
    have hve : v ≤ e := min_le_left _ _
    have hl : z ≤ u-p+z := le_add_of_nonneg_left (sub_nonneg.mpr hL.1)
    have hr : z ≤ v-q+z := le_add_of_nonneg_left (sub_nonneg.mpr hR.1)
    have hcl : u-p+z ≤ c := by linarith only [show z ≤ p+c-u from min_le_left _ _]
    have hdr : v-q+z ≤ d := by linarith only [show z ≤ q+d-v from min_le_right _ _]
    have e1 := mul_le_mul hpa hub hu ha
    have e2 := mul_le_mul hub hcl (hz.trans hl) hb
    have e3 := mul_le_mul hcl hdr (hz.trans hr) hc
    have e4 := mul_le_mul hdr hve hv hd
    have e5 := mul_le_mul hve hqf hq he
    have mid := mul_le_mul hl hr hz (hz.trans hl)
    linarith only [e1, e2, e3, e4, e5, mid, sq_nonneg (u-v), sq_nonneg z]

end SmallPath

namespace SmallBridge

/-- Subtract the common minimum. The two edges through zero then disappear. -/
lemma unroll {s : Fin 7 → ℚ} {S K : ℚ}
    (hm : ∀ j, s 0 ≤ s j) (ht : (∑ j, s j) = S)
    (hk : ∀ j, s j+s (j+2)+s (j+4) ≤ K) :
    ∃ F : ℚ, 0 ≤ F ∧ S-K-4*s 0 ≤ F ∧
    2*s 0*S-7*(s 0)^2+F^2/2 ≤ ∑ j, s j*s (j+1) := by
  have ht' : s 0+s 1+s 2+s 3+s 4+s 5+s 6 = S := (Fin.sum_univ_seven s).symm.trans ht
  have h1 : s 1+s 3+s 5 ≤ K := hk 1
  have h2 : s 2+s 4+s 6 ≤ K := hk 2
  have h4 : s 4+s 6+s 1 ≤ K := hk 4
  have h5 : s 5+s 0+s 2 ≤ K := hk 5
  have h6 : s 6+s 1+s 3 ≤ K := hk 6
  have h (j : Fin 7) := sub_nonneg.mpr (hm j)
  obtain ⟨F,hF,hL,hE⟩ := SmallPath.bound (C:=K-3*s 0)
    (h 1) (h 2) (h 3) (h 4) (h 5) (h 6)
    (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h4])
    (by linarith only [h5]) (by linarith only [h6])
  refine ⟨F,hF,by linarith only [ht',hL],?_⟩
  have he : (∑ j, s j*s (j+1)) =
      s 0*s 1+s 1*s 2+s 2*s 3+s 3*s 4+s 4*s 5+s 5*s 6+s 6*s 0 :=
    Fin.sum_univ_seven (fun j => s j*s (j+1))
  rw [he, ← ht']
  linarith only [hE]

private lemma shift (i : Fin 7) (f : Fin 7 → ℚ) : (∑ j, f (i+j)) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.addLeft i) f

theorem cycle {s : Fin 7 → ℚ} {S K : ℚ} (i : Fin 7)
    (hm : ∀ j, s i ≤ s j) (ht : (∑ j, s j) = S)
    (hk : ∀ j, s j+s (j+2)+s (j+4) ≤ K) :
    ∃ F : ℚ, 0 ≤ F ∧ S-K-4*s i ≤ F ∧
    2*s i*S-7*(s i)^2+F^2/2 ≤ ∑ j, s j*s (j+1) := by
  have hc := unroll (s:=fun j => s (i+j)) (K:=K)
    (by intro j; rw [add_zero]; exact hm _) ((shift i s).trans ht)
    (by intro j; simpa only [add_assoc] using hk (i+j))
  rw [← shift i (fun j => s j*s (j+1))]
  simpa only [add_zero,add_assoc] using hc

end SmallBridge

namespace SmallScalar

def G (D : ℚ) := 191/2000+11/200*D
def Z (D : ℚ) := 1/50+2/25*D

lemma params {a b z D : ℚ} {s L R : Fin 7 → ℚ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 7/25) (hd : 0 ≤ D) (he : a+b = 1/2+D)
    (T : WideTrial.Costly a b z s L R) :
    Z D ≤ z ∧ 0 < G D+Z D ∧ G D+Z D ≤ 6/25*(a+b) ∧
    (G D)^2 ≤ 4*(G D+Z D)*(1/50) ∧ b*(G D-4*(1/50)) ≤ a*Z D := by
  have hu : D ≤ 3/50 := by linarith only [hab, hb, he]
  have hbare : WideTrial.Test a b z 0 0 0 0 := by
    intro u v hu' hv
    simpa using T u v (fun _ => 0) hu' hv (by intro j; norm_num)
  have ht := WideTrial.topUp hbare ha 1 (by norm_num)
    (by constructor <;> linarith only [hb, he, hd])
  unfold Z G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 1/2-b by linarith only [hb])
    have hs : 1/2-b ≤ 1/4 := by linarith only [hab, he, hd]
    linarith only [ht, he, mul_le_mul_of_nonneg_right hs hd]
  · linarith only [hd]
  · linarith only [hd, he]
  · linarith only [hd, mul_nonneg hd (sub_nonneg.mpr hu)]
  · linarith only [hb, he, hd, mul_le_mul_of_nonneg_right hb hd, mul_nonneg ha.le hd]

lemma energy {D m F : ℚ} (hd : 0 ≤ D) (hu : D ≤ 3/50) (hm : 0 ≤ m)
    (hh : 7*m ≤ 1/2-D) (hf : 0 ≤ F) (hl : 11/50-D-4*m ≤ F) :
    1/9 ≤ 2*m*(1/2-D)-7*m^2+F^2/2+G D-6/25*m := by
  unfold G
  by_cases h : 0 ≤ 11/50-D-4*m
  · have hs := mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hf h)
    linarith only [hs, sq_nonneg (m-3/50+D), hu, mul_nonneg hd (sub_nonneg.mpr hu)]
  · have hleft : 0 ≤ (1/2-D)/7-m := by linarith only [hh]
    have hbase : 0 ≤ 6/25-(1/2-D)+5*m := by linarith only [h, hu]
    have hright : 0 ≤ 6/25-(1/2-D)+7*m := by linarith only [hbase, hm]
    linarith only [mul_nonneg hleft hright, sq_nonneg F, sq_nonneg (D-3/50), hu]

end SmallScalar

namespace SmallFinal

/-- It suffices to cap every independent triple and each root at 7/25. -/
theorem bound :
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  0 < a → a ≤ b → b ≤ 7/25 → 1/2 < a+b → a+b+(∑ j, s j) = 1 →
  (∀ j, 0 ≤ s j) → (∀ j, s j+s (j+2)+s (j+4) ≤ 7/25) →
  (∀ j, 0 ≤ L j ∧ 0 ≤ R j) →
  z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) ≤ 1/9 →
  WideTrial.Costly a b z s L R → False := by
  intro a b z s L R ha hab hb hA hmass hs hk hLR ht hc
  let D := a+b-1/2
  have hd : 0 ≤ D := sub_nonneg.mpr hA.le
  have he : a+b = 1/2+D := by unfold D; ring
  have hu : D ≤ 3/50 := by linarith only [he,hab,hb]
  have hsum : (∑ j, s j) = 1/2-D := by linarith only [he,hmass]
  have hk' (j : Fin 7) : (a+b)/4 ≤ 1/2-(s j+s (j+2)+s (j+4)) := by
    linarith only [hk j,hab,hb]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 7)) s Finset.univ_nonempty
  have hm (j : Fin 7) : s i ≤ s j := hi j (Finset.mem_univ j)
  have hh : 7*s i ≤ 1/2-D := by
    rw [← hsum, Fin.sum_univ_seven]
    linarith only [hm 0, hm 1, hm 2, hm 3, hm 4, hm 5, hm 6]
  obtain ⟨hz,hB,hcap,hdisc,hmix⟩ := SmallScalar.params ha hab hb hd he hc
  have hlow := WideCycle.low_cost ha hab (by linarith only [hA,hb]) hA.le hmass hs
    hk' hz hB hcap hdisc hmix hc hLR i hm
  obtain ⟨F,hF,hL,hE⟩ := SmallBridge.cycle i hm hsum hk
  have hreq := SmallScalar.energy hd hu (hs i) hh hF (by linarith only [hL])
  linarith only [ht,hlow,hE,hreq]

end SmallFinal

/-
Adapted from the mass normalization and quadratic-form computation of
@bigdegenenergy's Erdős 128 reduction #393591 (Apache-2.0).
Here only half-mass cuts are used. The integer cut threshold is bounded
above by the rational half, so no parity or degree assumption is needed.
-/

open scoped BigOperators

namespace SmallNormalize

def RationalBound : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  0 < a → a ≤ b → b ≤ 7/25 → 1/2 < a+b → a+b+(∑ j, s j) = 1 →
  (∀ j, 0 ≤ s j) → (∀ j, s j+s (j+2)+s (j+4) ≤ a) →
  (∀ j, 0 ≤ L j ∧ 0 ≤ R j) →
  z+(∑ j, L j)+(∑ j, R j)+(∑ j, s j*s (j+1)) ≤ 1/9 →
  WideTrial.Costly a b z s L R → False

private lemma sum_bool {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    (∑ i, f i) = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

private def pick (u v : ℚ) : Bool → ℚ
  | false => u
  | true => v

theorem finish (H : RationalBound) :
  ∀ (n e : ℕ) (a : Bool ⊕ Fin 7 → ℕ) (b : (Bool ⊕ Fin 7) → (Bool ⊕ Fin 7) → ℕ),
    let l := Sum.inl false
    let r := Sum.inl true
    let p : Fin 7 → Bool ⊕ Fin 7 := Sum.inr
    let s i := a (p i)
    let d i := ∑ j,b i j
    let E := ∑ i,s i*s (i+1)
    12 ≤ n → (∑ i,a i)=n → (∀ i,0 < s i) →
    197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ i,d i)=2*e →
    93*n < 500*a l → a l ≤ a r → 200*a r < 69*n →
    n < 2*(a l+a r) → 8*(a l+a r) < 5*n →
    3*n^2 < 500*E → 250*E < 11*n^2 →
    (∀ i j,b i j=b j i∧b i j ≤ a i*a j) → b l l=0 → b r r=0 →
    (∀ i j,b (p i) (p j)=if i+1=j∨j+1=i then s i*s j else 0) →
    (∀ i,200*d i ≤ 69*n*a i) →
    (∀ i,2*(b l (p i)+a (p i)*(a r+s (i+1)+s (i-1))) < n*a (p i)) →
    (∀ i,2*(b r (p i)+a (p i)*(a l+s (i+1)+s (i-1))) < n*a (p i)) →
    (∀ i j,j=i+1 → ∀ q : Bool,
      s j*b (p i) (Sum.inl q)+s i*b (p j) (Sum.inl q) ≤ s i*s j*a (Sum.inl q)) →
    25*a r ≤ 7*n →
    ∀ i, let k := s i+s (i+2)+s (i+4)
    (∀ j,s j+s (j+2)+s (j+4) ≤ k) → n/2 ≤ a l+k → k ≤ a l →
    ∃ w : Bool ⊕ Fin 7 → ℚ,(∀ i,0 ≤ w i∧w i ≤ 1) ∧
      (↑(n/2) : ℚ)≤∑ i,(a i : ℚ)*w i ∧
      25*(∑ i,∑ j,(b i j : ℚ)*w i*w j) ≤ (n : ℚ)^2 := by
  intro n e m B
  dsimp only
  intro hn₀ hmass hpos _ hehi hedge ha hab _ hroot _ _ _ hsym hl hr hcycle
    _ _ _ _ hb i hmax _ hk
  by_contra hcut
  have hn : 0 < n := by omega
  let N : ℚ := n
  let a₀ : ℕ := m (.inl false)
  let b₀ : ℕ := m (.inl true)
  let s₀ (j : Fin 7) : ℕ := m (.inr j)
  let Z : ℕ := B (.inl false) (.inl true)
  let U (j : Fin 7) : ℕ := B (.inl false) (.inr j)
  let V (j : Fin 7) : ℕ := B (.inl true) (.inr j)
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
  have bhi : b ≤ 7/25 := by
    have h : (25 : ℚ)*(b₀ : ℚ) ≤ 7*N := by dsimp only [N]; exact_mod_cast hb
    exact (div_le_iff₀ Np).2 (by linarith only [h])
  have ablo : (1/2 : ℚ)<a+b := by
    have h : N < 2*((a₀ : ℚ)+(b₀ : ℚ)) := by dsimp only [N]; exact_mod_cast hroot
    simp only [a,b,←add_div,lt_div_iff₀ Np]
    linarith only [h]
  have mass : a+b+(∑ j,s j)=1 := by
    have h : a₀+b₀+(∑ j,s₀ j)=n := by
      simpa only [Fintype.sum_sum_type,sum_bool] using hmass
    have h' : (a₀ : ℚ)+(b₀ : ℚ)+(∑ j,(s₀ j : ℚ))=N := by dsimp only [N]; exact_mod_cast h
    simp only [a,b,s,←Finset.sum_div,←add_div,h',div_self Np.ne']
  have spos (j : Fin 7) : 0<s j := div_pos (by exact_mod_cast hpos j) Np
  have Pos (j : Fin 7) : 0 ≤ L j ∧ 0 ≤ R j :=
    ⟨div_nonneg (Nat.cast_nonneg (U j)) N₂.le, div_nonneg (Nat.cast_nonneg (V j)) N₂.le⟩
  have tr (j : Fin 7) : s j+s (j+2)+s (j+4)=((s₀ j+s₀ (j+2)+s₀ (j+4) : ℕ) : ℚ)/N := by
    simp only [s,Nat.cast_add,add_div]
  have ktop (j : Fin 7) : s j+s (j+2)+s (j+4) ≤ a := by
    rw [tr]
    apply div_le_div_of_nonneg_right _ Np.le
    exact_mod_cast (hmax j).trans hk
  have symZ : B (.inl true) (.inl false)=Z := (hsym _ _).1
  have symU (j : Fin 7) : B (.inr j) (.inl false)=U j := (hsym _ _).1
  have symV (j : Fin 7) : B (.inr j) (.inl true)=V j := (hsym _ _).1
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
      let W : Bool ⊕ Fin 7 → ℚ := Sum.elim (pick u v) w
      (∑ x,∑ y,(B x y : ℚ)*W x*W y) =
        2*((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    simp only [Fintype.sum_sum_type,sum_bool,Sum.elim_inl,Sum.elim_inr,
      pick,hl,hr,symZ,symU,symV,
      Nat.cast_zero,zero_mul,zero_add,add_zero]
    simp only [Finset.sum_add_distrib,cycleQuad]
    have fA (j : Fin 7) : (B (.inl false) (.inr j) : ℚ)*u*w j = (U j : ℚ)*w j*u := by
      dsimp only [U]
      ring
    have fB (j : Fin 7) : (B (.inl true) (.inr j) : ℚ)*v*w j = (V j : ℚ)*w j*v := by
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
    have W : (Sum.elim (pick 1 1) (fun _ : Fin 7 => 1) : Bool ⊕ Fin 7 → ℚ) = fun _ => 1 := by
      funext x
      cases x with
      | inl i => cases i <;> rfl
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
    let W : Bool ⊕ Fin 7 → ℚ := Sum.elim (pick u v) w
    have wh (i) : 0 ≤ W i ∧ W i ≤ 1 := by
      cases i with
      | inl i => cases i <;> assumption
      | inr j => exact hw j
    have hh : (2:ℚ)*((n/2 : ℕ) : ℚ) ≤ N := by
      dsimp only [N]
      exact_mod_cast Nat.mul_div_le n 2
    have hmw : ((n/2 : ℕ) : ℚ) ≤ ∑ j,(m j : ℚ)*W j := by
      simp only [a,b,s,div_mul_eq_mul_div,←Finset.sum_div,←add_div,le_div_iff₀ Np] at hm
      simp only [Fintype.sum_sum_type,sum_bool,W,Sum.elim_inl,Sum.elim_inr,
        pick]
      change _ ≤ (a₀ : ℚ)*u+(b₀ : ℚ)*v+∑ j,(s₀ j : ℚ)*w j
      linarith only [hh,hm]
    have h : (n : ℚ)^2 < 25*(∑ i,∑ j,(B i j : ℚ)*W i*W j) :=
      lt_of_not_ge (fun h => hcut ⟨W, wh, hmw, h⟩)
    rw [qform u v w] at h
    rw [lifted,lt_div_iff₀ N₂]
    linarith only [h]
  exact H a b z s L R (by linarith only [alo]) ab bhi ablo mass
    (fun j => (spos j).le) ktop Pos denhi bad

end SmallNormalize

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  apply SmallNormalize.finish
  intro a b z s L R ha hab hb hA hmass hs hk
  exact SmallFinal.bound a b z s L R ha hab hb hA hmass hs
    (fun j => (hk j).trans (hab.trans hb))
