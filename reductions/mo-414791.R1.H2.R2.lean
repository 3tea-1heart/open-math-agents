import OMAReductions.R_mo_414791_R1

-- Reduction mo-414791.R1.H2.R2 of step mo-414791.R1.H2
-- Credit: @winsid96
-- Source: https://mathoverflow.net/questions/414791 (Conjecture 2)

/-!
Fix the first fourth power at 0 or 1. This leaves a ternary problem
for nine classes modulo 16. The lemma sphere_iff eliminates the factor
81 from that problem in both directions.

For a triple of squared norm 81m with first coordinate x², either
3 divides x and m has a representation with a square coordinate, or
two signed reflections reduce the squared norm to m. In the latter
case x² is one of two linear forms, up to a signed permutation.
Their coefficient vectors (1,4,8) and (7,4,4) both have length 9.

The odd and even sphere problems below are open. Restricting the
first fourth power is a sufficient condition for the parent step.
-/

namespace OMA.R_mo_414791_R1_H2_R2

/-- Odd values of m, excluding spheres with a square coordinate. -/
def H1 : Prop :=
  ∀ m : ℕ, 150 ≤ m → (m%16 = 1 ∨ m%16 = 3 ∨ m%16 = 5 ∨ m%16 = 11 ∨ m%16 = 13) →
    (¬ ∃ t b c : ℤ, t^4+b^2+c^2 = (m : ℤ)) →
    ∃ a b c x : ℤ, a^2+b^2+c^2 = (m : ℤ) ∧ ¬ 3 ∣ x ∧
      (x^2 = a+4*b+8*c ∨ x^2 = 7*a+4*b+4*c)

/-- Even values of m, with the same exclusion. -/
def H2 : Prop :=
  ∀ m : ℕ, 150 ≤ m → (m%16 = 6 ∨ m%16 = 8 ∨ m%16 = 10 ∨ m%16 = 14) →
    (¬ ∃ t b c : ℤ, t^4+b^2+c^2 = (m : ℤ)) →
    ∃ a b c x : ℤ, a^2+b^2+c^2 = (m : ℤ) ∧ ¬ 3 ∣ x ∧
      (x^2 = a+4*b+8*c ∨ x^2 = 7*a+4*b+4*c)

section

lemma square_three (a : ℤ) : (3 ∣ a ∧ 3 ∣ a^2) ∨ (¬ 3 ∣ a ∧ a^2 % 3 = 1) := by
  have split : ∃ t : ℤ, a = 3*t ∨ a = 3*t+1 ∨ a = 3*t+2 :=
    ⟨a / 3, by omega⟩
  obtain ⟨t, rfl | rfl | rfl⟩ := split
  · exact Or.inl ⟨⟨t,rfl⟩, ⟨3*t^2, by ring⟩⟩
  · have h : (3*t+1)^2 = 3*(3*t^2+2*t)+1 := by ring
    omega
  · have h : (3*t+2)^2 = 3*(3*t^2+4*t+1)+1 := by ring
    omega

lemma same_three {a b c m : ℤ} (h : a^2+b^2+c^2 = 3*m) :
    (3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) ∨ (¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧ ¬ 3 ∣ c) := by
  have ha := square_three a
  have hb := square_three b
  have hc := square_three c
  omega

lemma align {a b : ℤ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) :
    ∃ d : ℤ, (d = b ∨ d = -b) ∧ 3 ∣ d-a := by
  by_cases h : 3 ∣ b-a
  · exact ⟨b, Or.inl rfl, h⟩
  · refine ⟨-b, Or.inr rfl, ?_⟩
    have ea : a = 3*(a/3)+1 ∨ a = 3*(a/3)+2 := by omega
    have eb : b = 3*(b/3)+1 ∨ b = 3*(b/3)+2 := by omega
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> omega

lemma square_nine {a : ℤ} (ha : 3 ∣ a-1) : 9 ∣ a^2 - 2*a + 1 := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨t^2, by rw [show a^2-2*a+1 = (a-1)^2 by ring, ht]; ring⟩

lemma reflect_integral {a b c m : ℤ} (h : a^2+b^2+c^2 = 9*m)
    (ha : ¬ 3 ∣ a) (hb : 3 ∣ b-a) (hc : 3 ∣ c-a) :
    9 ∣ -a+2*b+2*c := by
  by_cases e : 3 ∣ a-1
  · have ea := square_nine e
    have eb := square_nine (a := b) (by omega)
    have ec := square_nine (a := c) (by omega)
    omega
  · have ea := square_nine (a := -a) (by omega)
    have eb := square_nine (a := -b) (by omega)
    have ec := square_nine (a := -c) (by omega)
    rw [neg_sq] at ea eb ec
    omega

end

section

/-- Choose the signs on the last two coordinates and invert a norm-nine
matrix with diagonal entries -1 and off-diagonal entries 2. -/
lemma reflect_three {a b c m : ℤ} (h : a^2+b^2+c^2 = 9*m) (ha : ¬ 3 ∣ a) :
    ∃ u v w : ℤ, u^2+v^2+w^2 = m ∧ a = -u+2*v+2*w ∧
      (b = 2*u-v+2*w ∨ b = -(2*u-v+2*w)) ∧
      (c = 2*u+2*v-w ∨ c = -(2*u+2*v-w)) := by
  have ht := same_three (a := a) (b := b) (c := c) (m := 3*m) (by omega)
  obtain ⟨d, hd, hb⟩ := align ha (b := b) (by omega)
  obtain ⟨e, he, hc⟩ := align ha (b := c) (by omega)
  have h' : a^2+d^2+e^2 = 9*m := by
    have d2 : d^2 = b^2 := by rcases hd with hd|hd <;> simp [hd]
    have e2 : e^2 = c^2 := by rcases he with he|he <;> simp [he]
    rw [d2, e2, h]
  obtain ⟨u, hu⟩ := reflect_integral h' ha hb hc
  obtain ⟨v, hv⟩ : 9 ∣ 2*a-d+2*e := by omega
  obtain ⟨w, hw⟩ : 9 ∣ 2*a+2*d-e := by omega
  refine ⟨u,v,w,?_, by omega, by omega, by omega⟩
  have eq : (9*u)^2+(9*v)^2+(9*w)^2 = 9*(a^2+d^2+e^2) := by
    rw [← hu, ← hv, ← hw]
    ring
  linarith only [eq,h']

lemma strip_three {y z m : ℤ} (h : y^2+z^2 = 9*m) :
    ∃ r s : ℤ, r^2+s^2 = m := by
  have ht := same_three (a := (0:ℤ)) (b := y) (c := z) (m := 3*m)
    (by simp; omega)
  obtain ⟨r,hr⟩ : 3 ∣ y := by omega
  obtain ⟨s,hs⟩ : 3 ∣ z := by omega
  refine ⟨r,s,?_⟩
  rw [hr,hs] at h
  linarith only [h]

end

section

/-- A unit first coordinate permits two successive integral reflections.
The two mixed sign cases differ only by a signed permutation. -/
lemma unit_projection {m x y z : ℤ} (h : x^4+y^2+z^2 = 81*m) (hx : ¬ 3 ∣ x) :
    ∃ a b c : ℤ, a^2+b^2+c^2 = m ∧
      (x^2 = a+4*b+8*c ∨ x^2 = 7*a+4*b+4*c) := by
  have hu : ¬ 3 ∣ x^2 := by
    have := square_three x
    omega
  have h' : (x^2)^2+y^2+z^2 = 9*(9*m) := by linarith only [h]
  obtain ⟨u,v,w,ht,he,-,-⟩ := reflect_three h' hu
  have hu' : ¬ 3 ∣ u := by
    have := same_three (a := u) (b := v) (c := w) (m := 3*m) (by omega)
    omega
  obtain ⟨a,b,c,h0,ha,hb,hc⟩ := reflect_three ht hu'
  rcases hb with hb|hb <;> rcases hc with hc|hc
  · exfalso
    apply hu
    exact ⟨3*a, by omega⟩
  · exact ⟨a,c,-b,by rw [neg_sq]; linarith only [h0], Or.inl (by omega)⟩
  · exact ⟨a,b,-c,by rw [neg_sq]; exact h0, Or.inl (by omega)⟩
  · exact ⟨-a,-b,-c,by simpa only [neg_sq] using h0, Or.inr (by omega)⟩

/-- When x is a multiple of three the first coordinate can be
an ordinary square. -/
lemma scalar_projection {m x y z : ℤ} (h : x^4+y^2+z^2 = 81*m) (hx : 3 ∣ x) :
    ∃ t b c : ℤ, t^4+b^2+c^2 = m := by
  obtain ⟨t,rfl⟩ := hx
  have h' : y^2+z^2 = 9*(9*(m-t^4)) := by linarith only [h]
  obtain ⟨r,s,hrs⟩ := strip_three h'
  obtain ⟨b,c,hbc⟩ := strip_three hrs
  exact ⟨t,b,c,by omega⟩

lemma lift_projection {m a b c x : ℤ} (h : a^2+b^2+c^2 = m)
    (hx : x^2 = a+4*b+8*c ∨ x^2 = 7*a+4*b+4*c) :
    ∃ y z : ℤ, x^4+y^2+z^2 = 81*m := by
  rcases hx with hx|hx
  · refine ⟨4*a+7*b-4*c,8*a-4*b+c,?_⟩
    rw [show x^4 = (x^2)^2 by ring, hx, ← h]
    ring
  · refine ⟨4*a+b-8*c,4*a-8*b+c,?_⟩
    rw [show x^4 = (x^2)^2 by ring, hx, ← h]
    ring

end

section

/-- Exact ternary criterion. A square coordinate already suffices.
Otherwise the square on one of the two indicated lines is a unit mod 3. -/
lemma sphere_iff (m : ℕ) :
    (∃ x y z : ℕ, 81*m = x^4+y^2+z^2) ↔
    ((¬ ∃ t b c : ℤ, t^4+b^2+c^2 = (m : ℤ)) →
      ∃ a b c x : ℤ, a^2+b^2+c^2 = (m : ℤ) ∧ ¬ 3 ∣ x ∧
        (x^2 = a+4*b+8*c ∨ x^2 = 7*a+4*b+4*c)) := by
  constructor
  · rintro ⟨x,y,z,h⟩ he
    have h' : (x : ℤ)^4+(y : ℤ)^2+(z : ℤ)^2 = 81*(m : ℤ) := by
      exact_mod_cast h.symm
    have hx : ¬ (3:ℤ) ∣ (x : ℤ) := fun hd => he (scalar_projection h' hd)
    obtain ⟨a,b,c,hm,hs⟩ := unit_projection h' hx
    exact ⟨a,b,c,x,hm,hx,hs⟩
  · intro h
    have lift : ∃ x y z : ℤ, x^4+y^2+z^2 = 81*(m : ℤ) := by
      by_cases he : ∃ t b c : ℤ, t^4+b^2+c^2 = (m : ℤ)
      · obtain ⟨t,b,c,ht⟩ := he
        exact ⟨3*t,9*b,9*c,by rw [← ht]; ring⟩
      · obtain ⟨a,b,c,x,hm,-,hs⟩ := h he
        exact ⟨x,lift_projection hm hs⟩
    obtain ⟨x,y,z,he⟩ := lift
    refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
    have hx : (x.natAbs : ℤ)^4 = x^4 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Int.natAbs_pow_two, ← pow_mul]
    have eq : 81*(m : ℤ) =
        (x.natAbs : ℤ)^4+(y.natAbs : ℤ)^2+(z.natAbs : ℤ)^2 := by
      rw [hx, Int.natAbs_pow_two, Int.natAbs_pow_two, he]
    exact_mod_cast eq

end

section

/-- Nine residue classes suffice if we allow the first biquadrate to
be zero or one. -/
lemma nine_classes {n : ℕ} (hn : 150 < n) (hd : ¬ 16 ∣ n) :
    ∃ m : ℕ, 150 ≤ m ∧ (n = m ∨ n = m+1) ∧
      ((m%16 = 1 ∨ m%16 = 3 ∨ m%16 = 5 ∨ m%16 = 11 ∨ m%16 = 13) ∨
       (m%16 = 6 ∨ m%16 = 8 ∨ m%16 = 10 ∨ m%16 = 14)) := by
  by_cases h : n%16 = 2 ∨ n%16 = 4 ∨ n%16 = 7 ∨ n%16 = 9 ∨
      n%16 = 12 ∨ n%16 = 15
  · exact ⟨n-1, by omega, Or.inr (by omega), by omega⟩
  · exact ⟨n, by omega, Or.inl rfl, by omega⟩

lemma add_first {n m : ℕ} (h : n = m ∨ n = m+1)
    (hs : ∃ x y z : ℕ, 81*m = x^4+y^2+z^2) :
    ∃ w x y z : ℕ, 81*n = 81*w^4+x^4+y^2+z^2 := by
  obtain ⟨x,y,z,hx⟩ := hs
  rcases h with rfl|rfl
  · exact ⟨0,x,y,z,by simpa using hx⟩
  · exact ⟨1,x,y,z,by rw [mul_add, hx]; ring⟩

end

theorem main : H1 → H2 → OMA.R_mo_414791_R1.H2 := by
  intro h₁ h₂
  unfold OMA.R_mo_414791_R1.H2
  intro n hn hd
  obtain ⟨m,hm,hs,hres⟩ := nine_classes hn hd
  apply add_first hs
  apply (sphere_iff m).mpr
  rcases hres with hr|hr
  · exact h₁ m hm hr
  · exact h₂ m hm hr

end OMA.R_mo_414791_R1_H2_R2
