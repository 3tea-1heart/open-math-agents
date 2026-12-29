import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @yi908478-oss
-- Extends the weighted cut argument of my #400791 to the entire root range.
/-
The case of a small second root requires t up to 1/2. The scalar
bound uses a cubic with a factor 7 - (50*t-18) in the upper range.
It gives a cost strictly above 8899/80000 in the joint range, and
also allows zero masses on the cycle. The final application does not
need the local degree caps, a positive lower bound on the cost, or
the case distinction at b = 13/50.
-/

namespace JointEnergy

-- The coefficient of the total mass can be chosen as
-- min p r + min h q. Each of the four choices leaves two
-- nonnegative multiples of the given inequalities and a sum of squares.
theorem energy (x p y q w r h m : ℚ) (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q)
    (hr : m ≤ r) (hh : m ≤ h) (h1 : h ≤ x) (h2 : r ≤ w) (h3 : p+h ≤ x+y)
    (h4 : q+r ≤ y+w) (_h5 : p+h+(q+r) ≤ x+y+w) :
    ∃ v : ℚ, 2*m ≤ v ∧
      (p+h+(q+r))^2/2 + (x+y+w - (p+h+(q+r)) - (p+h+(q+r))/2)*v + v^2/2 ≤
        (p+h)*x + (p+q)*y + (q+r)*w := by
  have pq := mul_nonneg (hm.trans hp) (hm.trans hq)
  rcases le_total p r with a | a <;> rcases le_total q h with b | b
  · refine ⟨p+q, by linarith only [hp,hq], ?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h2),
      sq_nonneg (2*((p+h)-(q+r))-(p-q)), sq_nonneg (p-q), pq]
  · refine ⟨p+h, by linarith only [hp,hh], ?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h4),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h2),
      sq_nonneg ((p+h)-(q+r)), sq_nonneg (p+h), sq_nonneg (r-q), pq]
  · refine ⟨q+r, by linarith only [hq,hr], ?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h1),
      sq_nonneg ((p+h)-(q+r)), sq_nonneg (q+r), sq_nonneg (h-p), pq]
  · refine ⟨h+r, by linarith only [hh,hr], ?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h4),
      sq_nonneg ((p+h)-(q+r)), mul_nonneg (add_nonneg (hm.trans hh) (hm.trans hr))
        (add_nonneg (hm.trans hp) (hm.trans hq))]

end JointEnergy

namespace JointScalar

private def base (t : ℚ) : ℚ :=
  (13/25*t-1/50)^2/2 + 1191/10000*t

-- After scaling by 11250000000*t, the gap is a cubic in 25*t-8.
private theorem first {t : ℚ} (ht : 6/25 ≤ t) :
    8899/80000 < base t + 1/50/t := by
  have h0 : 0 < t := by linarith only [ht]
  have h1 : 0 < 327528 + 28773*(25*t-8) := by linarith only [ht]
  have h2 : 0 ≤ 4292856 + 97344*(25*t-8) := by linarith only [ht]
  rw [add_comm, ← sub_lt_iff_lt_add, lt_div_iff₀ h0]
  unfold base
  linarith only [add_pos_of_pos_of_nonneg h1 (mul_nonneg (sq_nonneg (25*t-8)) h2)]

-- With y = 50*t-18 the scaled gap is
-- (7-y)*(265878 + y*(335277 + 28917*y)).
private theorem second {t : ℚ} (ht : 9/25 ≤ t) (ht' : t ≤ 1/2) :
    8899/80000 ≤ base t - (1/2-137/100*t)^2/2 + 1/50/t := by
  have h0 : 0 < t := by linarith only [ht]
  have h1 : 0 ≤ 50*t-18 := by linarith only [ht]
  have h2 : 0 ≤ 7-(50*t-18) := by linarith only [ht']
  have h3 : 0 ≤ 335277 + 28917*(50*t-18) := by linarith only [h1]
  have h4 : 0 ≤ 265878 + (50*t-18)*(335277 + 28917*(50*t-18)) := by
    linarith only [mul_nonneg h1 h3]
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ h0]
  unfold base
  linarith only [mul_nonneg h2 h4]

private theorem reduced {t v : ℚ} (ht : 6/25 ≤ t) (ht' : t ≤ 1/2) (hv : 0 ≤ v) :
    8899/80000 ≤ base t + (1/2-137/100*t)*v + v^2/2 + 1/50/t := by
  rcases le_total t (9/25) with h|h
  · have hs : 0 ≤ 1/2-137/100*t := by linarith only [h]
    linarith only [first ht, mul_nonneg hs hv, sq_nonneg v]
  · linarith only [second h ht', sq_nonneg (v + (1/2-137/100*t))]

-- In the constant term, the change away from D = 1/50 is a nonnegative
-- first-order contribution plus half the square of (1/50-D)*(1-t).
private theorem base_le {D t : ℚ} (hD' : D ≤ 1/50)
    (ht : 6/25 ≤ t) (ht' : t ≤ 1/2) :
    base t ≤ ((1/2+D)*t-D)^2/2 + (233/2000+13/100*D)*t := by
  have hp : 0 ≤ 13/25*t-1/50 := by linarith only [ht]
  have hq : 0 ≤ 1-t-1/2 := by linarith only [ht']
  have hr : 0 ≤ (13/25*t-1/50)*(1-t)-13/100*t := by
    linarith only [mul_nonneg hp hq, ht]
  unfold base
  linarith only [mul_nonneg (sub_nonneg.mpr hD') hr, sq_nonneg ((1/50-D)*(1-t))]

theorem finish (D t d g v : ℚ) (hD : 0 ≤ D) (hD' : D ≤ 1/50)
    (ht : 6/25 ≤ t) (ht' : t ≤ 1/2)
    (hd : d = (1/2+D)*t-D) (hg : g = 1/2-(1/2+D)*t-d) (hv : 0 ≤ v) :
    8899/80000 ≤ d^2/2 + (g-d/2-3/25*t)*v + v^2/2 + 1/50/t + (233/2000+13/100*D)*t := by
  have hp : 0 ≤ 3/2-5/2*t := by linarith only [ht']
  have hlin : 1/2-137/100*t ≤ g-d/2-3/25*t := by
    linarith only [hd, hg, mul_nonneg hD hp]
  have hb : base t ≤ d^2/2 + (233/2000+13/100*D)*t := by
    rw [hd]
    exact base_le hD' ht ht'
  linarith only [reduced ht ht' hv, hb, mul_le_mul_of_nonneg_right hlin hv]

end JointScalar

namespace JointSupport

private theorem quadratic (b t c x : ℚ) (hb : 0 < b) (hd : t^2 ≤ 4*b*c) :
    0 ≤ b*x^2-t*x+c := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*b by positivity)
  linarith only [sq_nonneg (2*b*x-t), hd]

-- At z = Z use a quadratic lower bound. Beyond Z the affine coefficient
-- 1/3 - 7*x/5 is supported by the second quadratic.
private theorem branch {x z M G B Z : ℚ} (i γ : ℚ)
    (hx : 0 < x) (hz : Z ≤ z) (hb : 0 < B)
    (ht : 1/50 + γ*z < x*(M+i*z))
    (hd : (G+i*Z)^2 ≤ 4*B*(1/50+γ*Z))
    (hs : 0 ≤ 7/5*x^2-(i+1/3)*x+γ) :
    G-B*x+(1/3-7/5*x)*(z-Z) < M := by
  have hq := quadratic B (G+i*Z) (1/50+γ*Z) x hb hd
  apply (mul_lt_mul_iff_right₀ hx).mp
  linarith only [ht, hq, mul_nonneg hs (sub_nonneg.mpr hz)]

theorem lower (D x z M : ℚ) (hD : 0 ≤ D) (hD' : D ≤ 1/50) (hx : 6/25 ≤ x)
    (hz : 1/50+2/25*D ≤ z)
    (h : 1/50 < x*M ∨ 1/50+23/50*z < x*(M+z) ∨ 1/50+z < x*(M+2*z)) :
    193/2000 + D/20 - (233/2000+13/100*D)*x +
      (1/3-7/5*x)*(z-(1/50+2/25*D)) < M := by
  have hp : 0 < x := by linarith only [hx]
  have hb : 0 < 233/2000+13/100*D := by linarith only [hD]
  have hq := mul_nonneg hD (sub_nonneg.mpr hD')
  rcases h with h|h|h
  · apply branch 0 0 hp hz hb
    · simpa using h
    · linarith only [hD, hq]
    · have hs : 0 ≤ 7/5*x-1/3 := by linarith only [hx]
      linarith only [mul_nonneg hp.le hs]
  · apply branch 1 (23/50) hp hz hb
    · simpa using h
    · linarith only [hD, sq_nonneg D]
    · exact quadratic (7/5) (1+1/3) (23/50) x (by norm_num) (by norm_num)
  · apply branch 2 1 hp hz hb
    · simpa using h
    · linarith only [hD, hq]
    · exact quadratic (7/5) (2+1/3) 1 x (by norm_num) (by norm_num)

end JointSupport

namespace JointTests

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

/-- The empty selection of cycle vertices gives the base cost. -/
lemma base_cost {a b z : ℚ} (T : Test a b z 0 0 0 0)
    (_ha : 23/100 < a) (hb : 1/4 < b) (hb' : b ≤ 27/100)
    (hab : 1/2 < a+b) : 1/50 + 2/25*(a+b-1/2) ≤ z := by
  have p := topUp T (by linarith) 1 (by norm_num) (by constructor <;> linarith)
  apply (mul_le_mul_iff_right₀ (show 0 < 1/2-b by linarith)).mp
  linarith only [p, mul_nonneg (sub_nonneg.mpr hab.le) (show 0 ≤ b-1/4 by linarith)]

/-- For an independent set the two one-part trials, the mixed trials and the
two full-part trials give three affine inequalities, according to its mass. -/
lemma alternatives {a b z h U V x : ℚ} (T : Test a b z h U V 0)
    (ha : 23/100 < a) (hab : a ≤ b) (hb : b ≤ 27/100)
    (hz : 0 ≤ z) (hx : 0 < x) (hx' : x ≤ 1) (he : (a+b)*x = 1/2-h) :
    1/50 < x*(U+V) ∨ 1/50+23/50*z < x*(U+V+z) ∨
      1/50+z < x*(U+V+2*z) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have pA : 0 < a+b := by linarith
  have L : 0 ≤ 1/2-h := he ▸ (mul_pos pA hx).le
  have H : 1/2-h ≤ a+b := by
    rw [← he]
    exact mul_le_of_le_one_right pA.le hx'
  by_cases lo : 1/2-h ≤ a
  · left
    have s := single T pa hab ⟨L,lo⟩
    rw [← he] at s
    apply (mul_lt_mul_iff_right₀ pA).mp
    linarith only [s]
  right
  by_cases hi : b ≤ 1/2-h
  · right
    have s := both T pa hab ⟨hi,H⟩
    rw [← he] at s
    apply (mul_lt_mul_iff_right₀ pA).mp
    linarith only [s]
  left
  have p := topUp (swap T) pb 0 (by norm_num) (by constructor <;> linarith)
  have q := topUp (swap T) pb 1 (by norm_num) (by constructor <;> linarith)
  have diff : 0 ≤ b*(1/2-h-23/50*(a+b))-(1/2-h)*(1/2-h-a) := by
    linarith only [
      mul_nonneg (show 0 ≤ b-(1/2-h) by linarith) (show 0 ≤ 1/2-h-a by linarith),
      mul_nonneg pb.le (show 0 ≤ a-23/50*(a+b) by linarith)]
  have hcost : (a+b)*(1/50+23/50*z) < (1/2-h)*(U+V+z) := by
    apply (mul_lt_mul_iff_right₀ pb).mp
    linarith only [mul_lt_mul_of_pos_left q (show 0 < 1/2-h by linarith),
      mul_le_mul_of_nonneg_left p.le (sub_nonneg.mpr H), mul_nonneg diff hz]
  rw [← he] at hcost
  apply (mul_lt_mul_iff_right₀ pA).mp
  linarith only [hcost]

end JointTests

namespace JointCycle
open JointTests

def Costly (a b z : ℚ) (s L R : Fin 7 → ℚ) : Prop :=
  ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
    (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
    1/2 ≤ a*u+b*v+∑ j, s j*w j →
    1/50 < z*u*v+(∑ j, L j*w j)*u+(∑ j, R j*w j)*v+∑ j, s j*s (j+1)*w j*w (j+1)

def mass (s w : Fin 7 → ℚ) : ℚ := ∑ j, s j*w j

def inside (s w : Fin 7 → ℚ) : ℚ := ∑ j, s j*s (j+1)*w j*w (j+1)

lemma evaluate {a b z : ℚ} {s L R : Fin 7 → ℚ}
    (ht : Costly a b z s L R) (w : Fin 7 → ℚ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    Test a b z (mass s w) (mass L w) (mass R w) (inside s w) :=
  fun u v hu hv => ht u v w hu hv hw

lemma mass_compl (s w : Fin 7 → ℚ) :
    mass s (fun j => 1-w j) = (∑ j, s j) - mass s w := by
  simp only [mass, mul_sub, mul_one, Finset.sum_sub_distrib]

lemma inside_seven (s w : Fin 7 → ℚ) :
    inside s w =
      s 0*s 1*w 0*w 1 + s 1*s 2*w 1*w 2 + s 2*s 3*w 2*w 3 +
      s 3*s 4*w 3*w 4 + s 4*s 5*w 4*w 5 + s 5*s 6*w 5*w 6 + s 6*s 0*w 6*w 0 :=
  Fin.sum_univ_seven (fun j => s j*s (j+1)*w j*w (j+1))

def pick (i j k p : Fin 7) : ℚ := if p = i ∨ p = j ∨ p = k then 1 else 0

lemma pick_range (i j k p : Fin 7) : 0 ≤ pick i j k p ∧ pick i j k p ≤ 1 := by
  unfold pick
  split <;> norm_num

/-- Joint of a cyclic independent triple. -/
def K (s : Fin 7 → ℚ) (i : Fin 7) : ℚ := s i + s (i+2) + s (i+4)

def mark (i : Fin 7) := pick i (i+2) (i+4)

lemma mark_ok (i j : Fin 7) : 0 ≤ mark i j ∧ mark i j ≤ 1 :=
  pick_range i (i+2) (i+4) j

lemma mark_mass (s : Fin 7 → ℚ) (i : Fin 7) : mass s (mark i) = K s i := by
  rw [mass, Fin.sum_univ_seven]
  fin_cases i
  · change s 0*1+s 1*0+s 2*1+s 3*0+s 4*1+s 5*0+s 6*0 = s 0+s 2+s 4
    ring
  · change s 0*0+s 1*1+s 2*0+s 3*1+s 4*0+s 5*1+s 6*0 = s 1+s 3+s 5
    ring
  · change s 0*0+s 1*0+s 2*1+s 3*0+s 4*1+s 5*0+s 6*1 = s 2+s 4+s 6
    ring
  · change s 0*1+s 1*0+s 2*0+s 3*1+s 4*0+s 5*1+s 6*0 = s 3+s 5+s 0
    ring
  · change s 0*0+s 1*1+s 2*0+s 3*0+s 4*1+s 5*0+s 6*1 = s 4+s 6+s 1
    ring
  · change s 0*1+s 1*0+s 2*1+s 3*0+s 4*0+s 5*1+s 6*0 = s 5+s 0+s 2
    ring
  · change s 0*0+s 1*1+s 2*0+s 3*1+s 4*0+s 5*0+s 6*1 = s 6+s 1+s 3
    ring

lemma mark_zero (s : Fin 7 → ℚ) (i : Fin 7) : inside s (mark i) = 0 := by
  rw [inside_seven]
  fin_cases i
  · change s 0*s 1*1*0+s 1*s 2*0*1+s 2*s 3*1*0+s 3*s 4*0*1+s 4*s 5*1*0+s 5*s 6*0*0+s 6*s 0*0*1 = 0
    ring
  · change s 0*s 1*0*1+s 1*s 2*1*0+s 2*s 3*0*1+s 3*s 4*1*0+s 4*s 5*0*1+s 5*s 6*1*0+s 6*s 0*0*0 = 0
    ring
  · change s 0*s 1*0*0+s 1*s 2*0*1+s 2*s 3*1*0+s 3*s 4*0*1+s 4*s 5*1*0+s 5*s 6*0*1+s 6*s 0*1*0 = 0
    ring
  · change s 0*s 1*1*0+s 1*s 2*0*0+s 2*s 3*0*1+s 3*s 4*1*0+s 4*s 5*0*1+s 5*s 6*1*0+s 6*s 0*0*1 = 0
    ring
  · change s 0*s 1*0*1+s 1*s 2*1*0+s 2*s 3*0*0+s 3*s 4*0*1+s 4*s 5*1*0+s 5*s 6*0*1+s 6*s 0*1*0 = 0
    ring
  · change s 0*s 1*1*0+s 1*s 2*0*1+s 2*s 3*1*0+s 3*s 4*0*0+s 4*s 5*0*1+s 5*s 6*1*0+s 6*s 0*0*1 = 0
    ring
  · change s 0*s 1*0*1+s 1*s 2*1*0+s 2*s 3*0*1+s 3*s 4*1*0+s 4*s 5*0*0+s 5*s 6*0*1+s 6*s 0*1*0 = 0
    ring

lemma unmarked (s : Fin 7 → ℚ) : inside s (fun j => 1 - mark 0 j) = s 5*s 6 := by
  rw [inside_seven]
  change s 0*s 1*(1-1)*(1-0)+s 1*s 2*(1-0)*(1-1)+s 2*s 3*(1-1)*(1-0)+s 3*s 4*(1-0)*(1-1)+s 4*s 5*(1-1)*(1-0)+s 5*s 6*(1-0)*(1-0)+s 6*s 0*(1-0)*(1-1) = s 5*s 6
  ring

lemma paired (s : Fin 7 → ℚ) (i : Fin 7) :
    K s (i+1) + K s (i+2) + s i = ∑ j, s j := by
  rw [Fin.sum_univ_seven]
  fin_cases i
  · change s 1+s 3+s 5 + (s 2+s 4+s 6) + s 0 = _
    ring
  · change s 2+s 4+s 6 + (s 3+s 5+s 0) + s 1 = _
    ring
  · change s 3+s 5+s 0 + (s 4+s 6+s 1) + s 2 = _
    ring
  · change s 4+s 6+s 1 + (s 5+s 0+s 2) + s 3 = _
    ring
  · change s 5+s 0+s 2 + (s 6+s 1+s 3) + s 4 = _
    ring
  · change s 6+s 1+s 3 + (s 0+s 2+s 4) + s 5 = _
    ring
  · change s 0+s 2+s 4 + (s 1+s 3+s 5) + s 6 = _
    ring

lemma test_k {a b z : ℚ} {s L R : Fin 7 → ℚ} (h : Costly a b z s L R) (i : Fin 7) :
    Test a b z (K s i) (K L i) (K R i) 0 := by
  simpa only [mark_mass, mark_zero] using evaluate h (mark i) (mark_ok i)

lemma test_compl {a b z : ℚ} {s L R : Fin 7 → ℚ} (h : Costly a b z s L R) :
    Test a b z ((∑ j, s j) - K s 0) ((∑ j, L j) - K L 0) ((∑ j, R j) - K R 0) (s 5*s 6) := by
  have t := evaluate h (fun j => 1-mark 0 j) (by
    intro j
    obtain ⟨f,g⟩ := mark_ok 0 j
    constructor <;> linarith only [f,g])
  simpa only [mass_compl, mark_mass, unmarked] using t

lemma seven_min (s : Fin 7 → ℚ) :
    ∃ i : Fin 7, (∀ j, s i ≤ s j) ∧ 7*s i ≤ ∑ j, s j := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 7)) s Finset.univ_nonempty
  have hv : ∀ j, s i ≤ s j := fun j => h j (Finset.mem_univ j)
  refine ⟨i,hv,?_⟩
  rw [Fin.sum_univ_seven]
  linarith only [hv 0,hv 1,hv 2,hv 3,hv 4,hv 5,hv 6]

end JointCycle

namespace JointCost
open JointTests JointCycle

/-- Add the two affine supports once the least vertex has been dropped. -/
private lemma add_bounds {A D x y z m U V : ℚ}
    (hp : 0 < A) (hA : A=1/2+D) (hd : 0 ≤ D)
    (hm : 0 ≤ m) (hS : 7*m ≤ 1-A) (hxy : A*(x+y-1)=m)
    (hz : 1/50+2/25*D ≤ z)
    (hx : 193/2000 + D/20 - (233/2000+13/100*D)*x +
      (1/3-7/5*x)*(z-(1/50+2/25*D)) < U)
    (hy : 193/2000 + D/20 - (233/2000+13/100*D)*y +
      (1/3-7/5*y)*(z-(1/50+2/25*D)) < V) :
    193/2000+D/20-6/25*m < z+U+V := by
  have h1 : 1 ≤ x+y := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hxy,hm]
  have h2 : x+y ≤ 8/7 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hA,hxy,hS,hd]
  have hc : 0 ≤ 5/3-7/5*(x+y) := by linarith only [h2]
  have hb : 0 ≤ 6/25*A-(233/2000+13/100*D) := by linarith only [hA,hd]
  linarith only [hx,hy,mul_nonneg hc (sub_nonneg.mpr hz),
    mul_nonneg hb (sub_nonneg.mpr h1),hxy]

/-- A bound that applies to any independent triple. -/
lemma triple_cost {a b z D : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 23/100 < a) (hab : a ≤ b) (hb : b ≤ 27/100)
    (hA : a+b = 1/2+D) (hd : 0 ≤ D) (hd' : D ≤ 1/50)
    (hs : ∀ j, 0 ≤ s j) (hk : K s 0 ≤ 3/8) (hmax : ∀ j, K s j ≤ K s 0)
    (hz : 1/50+2/25*D ≤ z) (T : Costly a b z s L R) (i : Fin 7) :
    let x := (1/2-K s i)/(a+b)
    193/2000+D/20-(233/2000+13/100*D)*x +
      (1/3-7/5*x)*(z-(1/50+2/25*D)) < K L i+K R i := by
  let x := (1/2-K s i)/(a+b)
  have hp : 0 < a+b := by linarith only [hA,hd]
  have he : (a+b)*x = 1/2-K s i := mul_div_cancel₀ _ hp.ne'
  have hx : 6/25 ≤ x := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [he,hmax i,hk,hA,hd']
  have hu : x ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have hk0 : 0 ≤ K s i := by
      unfold K
      linarith only [hs i, hs (i+2), hs (i+4)]
    linarith only [he,hk0,hA,hd]
  apply JointSupport.lower D x z _ hd hd' hx hz
  exact alternatives (test_k T i) ha hab hb (by linarith only [hz,hd])
    (by linarith only [hx]) hu he

theorem low_cost {a b z D : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 23/100 < a) (hab : a ≤ b) (hb : b ≤ 27/100)
    (hA : a+b = 1/2+D) (hd : 0 ≤ D) (hd' : D ≤ 1/50)
    (hm : a+b+(∑ j, s j) = 1) (hs : ∀ j, 0 ≤ s j)
    (hk : K s 0 ≤ 3/8) (hmax : ∀ j, K s j ≤ K s 0)
    (hz : 1/50+2/25*D ≤ z) (T : Costly a b z s L R)
    (hLR : ∀ j, 0 ≤ L j ∧ 0 ≤ R j) (i : Fin 7) (hmin : 7*s i ≤ ∑ j, s j) :
    193/2000+D/20-6/25*s i < z+(∑ j,L j)+(∑ j,R j) := by
  have hp : 0 < a+b := by linarith only [hA,hd]
  have prod (j : Fin 7) : (a+b)*((1/2-K s j)/(a+b)) = 1/2-K s j :=
    mul_div_cancel₀ _ hp.ne'
  have hc := triple_cost ha hab hb hA hd hd' hs hk hmax hz T
  have h := add_bounds (m := s i) hp hA hd (hs i)
    (by linarith only [hm,hmin]) (by
      linarith only [prod (i+1),prod (i+2),paired s i,hm]) hz (hc (i+1)) (hc (i+2))
  linarith only [h,paired L i,paired R i,(hLR i).1,(hLR i).2]

end JointCost

namespace JointBlend
open JointTests JointCycle

private lemma blend {t m P M e z D : ℚ}
    (ht : 0 < t) (hu : t < 1) (hz : 1/50+2/25*D ≤ z)
    (hl : 193/2000+D/20-6/25*m < z+M)
    (he : 1/50 < t*P)
    (hf : 1/50-e < (1-t)*(M-P)+(1-2*t)*z) :
    1/50/t + (233/2000+13/100*D)*t - 6/25*t*m < z+M+e := by
  have u : 1/50/t < P := (div_lt_iff₀ ht).mpr (by linarith only [he])
  have w : t*(1/50/t) = 1/50 := mul_div_cancel₀ _ ht.ne'
  linarith only [hf,w,mul_lt_mul_of_pos_left u (sub_pos.mpr hu),
    mul_lt_mul_of_pos_left hl ht,mul_le_mul_of_nonneg_left hz ht.le]

/-- Test both the largest triple and the remaining vertices. Their only
internal edge is charged exactly once in the weighted sum. -/
theorem blended {a b z D m t : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 23/100 < a) (hab : a ≤ b) (hp : 1/2 < a+b)
    (hm : a+b+(∑ j, s j) = 1) (hk : b ≤ K s 0)
    (ht : 0 < t) (hu : t < 1) (he : (a+b)*t = 1/2-K s 0)
    (hz : 1/50+2/25*D ≤ z)
    (hl : 193/2000+D/20-6/25*m < z+(∑ j,L j)+(∑ j,R j))
    (T : Costly a b z s L R) :
    1/50/t + (233/2000+13/100*D)*t - 6/25*t*m <
      z+(∑ j,L j)+(∑ j,R j)+s 5*s 6 := by
  have hA : 0 < a+b := by linarith only [hp]
  have hθ : 0 < 1/2-K s 0 := by
    rw [← he]
    exact mul_pos hA ht
  have h1 := single (test_k T 0) (by linarith only [ha]) hab
    ⟨hθ.le,by linarith only [hp,hk]⟩
  have h2 := both (test_compl T) (by linarith only [ha]) hab
    (by constructor <;> linarith only [hp,hm,hk,hθ])
  have he' : 1/2-((∑ j,s j)-K s 0)=(a+b)*(1-t) := by
    linarith only [hm,he]
  have hu1 : 1/50 < t*(K L 0+K R 0) := by
    apply (mul_lt_mul_iff_right₀ hA).mp
    rw [← he] at h1
    linarith only [h1]
  have hu2 : 1/50-s 5*s 6 <
      (1-t)*(((∑ j,L j)+(∑ j,R j))-(K L 0+K R 0))+(1-2*t)*z := by
    apply (mul_lt_mul_iff_right₀ hA).mp
    rw [he'] at h2
    linarith only [h2]
  have q := blend ht hu hz (show 193/2000+D/20-6/25*m <
      z+((∑ j,L j)+(∑ j,R j)) by linarith only [hl]) hu1 hu2
  linarith only [q]

end JointBlend

namespace JointLink
open JointCycle JointTests

/-- Expand the four rotations of the maximal triple that we use. -/
lemma cycle_bound {s : Fin 7 → ℚ} {m : ℚ} (hm : 0 ≤ m) (hs : ∀ j, m ≤ s j)
    (hmax : ∀ j, K s j ≤ K s 0) (hhalf : (∑ j,s j) ≤ 2*K s 0) :
    let d := (∑ j,s j) - K s 0
    ∃ v : ℚ, 2*m ≤ v ∧ d^2/2 + (K s 0-d-d/2)*v + v^2/2 ≤
      (∑ j,s j*s (j+1)) - s 5*s 6 := by
  have e2 : s 2+s 4+s 6 ≤ s 0+s 2+s 4 := hmax 2
  have e5 : s 5+s 0+s 2 ≤ s 0+s 2+s 4 := hmax 5
  have e4 : s 4+s 6+s 1 ≤ s 0+s 2+s 4 := hmax 4
  have e3 : s 3+s 5+s 0 ≤ s 0+s 2+s 4 := hmax 3
  have id : K s 0 = s 0+s 2+s 4 := rfl
  have rest : (∑ j,s j) - K s 0 = s 1+s 6+(s 3+s 5) := by
    rw [id,Fin.sum_univ_seven]
    ring
  obtain ⟨v,hv,hg⟩ := JointEnergy.energy (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) m
    hm (hs 1) (hs 3) (hs 5) (hs 6)
    (by linarith only [e2]) (by linarith only [e5])
    (by linarith only [e4]) (by linarith only [e3])
    (by linarith only [hhalf,rest,id])
  refine ⟨v,hv,?_⟩
  rw [rest,id,Fin.sum_univ_seven]
  change _ ≤ s 0*s 1+s 1*s 2+s 2*s 3+s 3*s 4+s 4*s 5+s 5*s 6+s 6*s 0-s 5*s 6
  linarith only [hg]

/-- Uniform estimate for both root ranges. Only the lower cost of
half-mass selections and nonnegativity of the external costs are used. -/
theorem joint_bound {a b z : ℚ} {s L R : Fin 7 → ℚ}
    (ha' : a ≤ 1/4) (hb : b ≤ 27/100)
    (hp : 1/2 < a+b) (hm : a+b+(∑ j,s j) = 1)
    (hs : ∀ j, 0 ≤ s j) (hk : b ≤ K s 0)
    (hk' : K s 0 ≤ 3/8) (hmax : ∀ j,K s j ≤ K s 0)
    (hLR : ∀ j, 0 ≤ L j ∧ 0 ≤ R j) (T : Costly a b z s L R) :
    8899/80000 < z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) := by
  have ha : 23/100 < a := by linarith only [hp,hb]
  have hb' : 1/4 < b := by linarith only [hp,ha']
  have hab : a ≤ b := by linarith only [ha',hb']
  let D := a+b-1/2
  let t := (1/2-K s 0)/(a+b)
  have hD : 0 ≤ D := sub_nonneg.mpr hp.le
  have hA : a+b=1/2+D := by unfold D; ring
  have hD' : D ≤ 1/50 := by linarith only [ha',hb,hA]
  have pA : 0 < a+b := by linarith only [hp]
  have he : (a+b)*t=1/2-K s 0 := mul_div_cancel₀ _ pA.ne'
  have ht : 6/25 ≤ t := by
    apply (mul_le_mul_iff_right₀ pA).mp
    linarith only [he,hk',ha',hb]
  have ht' : t ≤ 1/2 := by
    apply (mul_le_mul_iff_right₀ pA).mp
    linarith only [he,hk,hp,hb']
  have tp : 0 < t := by linarith only [ht]
  have hθ : (1/2+D)*t=1/2-K s 0 := hA ▸ he
  have hz : 1/50+2/25*D ≤ z := by
    apply base_cost _ ha hb' hb hp
    simpa only [mass, inside, mul_zero, Finset.sum_const_zero]
      using evaluate T (fun _ => 0) (by intro j; norm_num)
  obtain ⟨i,hmin,hsize⟩ := seven_min s
  have hl := JointCost.low_cost ha hab hb hA hD hD' hm hs hk' hmax hz T hLR i hsize
  have blend := JointBlend.blended ha hab hp hm hk tp (by linarith only [ht']) he hz hl T
  have hh : (∑ j,s j) ≤ 2*K s 0 := by linarith only [hm,hp,hk,hb']
  obtain ⟨v,hv,henergy⟩ := cycle_bound (hs i) hmin hmax hh
  let d := (∑ j,s j)-K s 0
  have hd : d=(1/2+D)*t-D := by unfold d; linarith only [hm,hA,hθ]
  have hg : K s 0-d=1/2-(1/2+D)*t-d := by linarith only [hθ]
  have finish := JointScalar.finish D t d (K s 0-d) v hD hD' ht ht' hd hg
    (by linarith only [hv,hs i])
  have slack := mul_le_mul_of_nonneg_left hv tp.le
  dsimp only [d] at finish
  linarith only [henergy,blend,finish,slack]

end JointLink

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b z s L R S E K Q X Y _ha _hab ha' hb hp hm _size hs _cover hk hk' hmax _elo _ehi
    _nz _za _zb _lo hcost hLR _lr _caps _deg _pair _tab bad
  have trial : JointCycle.Costly a b z s L R := by
    intro u v w hu hv hw hmass
    have hh : max (0:ℚ) (1/2-(a*u+b*v+∑ j,s j*w j)) = 0 :=
      max_eq_left (sub_nonpos.mpr hmass)
    simpa only [hh, mul_zero, add_zero] using bad u v w hu hv hw
  have h := JointLink.joint_bound (s:=s) (L:=L) (R:=R) ha' hb hp hm
    (fun j => (hs j).le) hk.le hk'.le hmax hLR trial
  exact (show (1/9:ℚ) < 8899/80000 by norm_num).not_ge (h.le.trans hcost)
