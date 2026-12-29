import OMAReductions.R_oeis_a060464_R3

-- Reduction oeis-a060464.R3.H1.R1 of step oeis-a060464.R3.H1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A060464
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/386008

/-!
# Three cubes with prescribed total of the bases

Normalize the target to 3h congruent to 3 modulo 9. Each base is then
1 modulo 3. Lifting its cube modulo 54 forces the total s into one
class modulo 18. The three pair sums have sum 2s and product
P = s^3/3 - h. Pick a pair sum a of least absolute value. It satisfies
|a|^3 ≤ |P|, and only one sign of a positive divisor can be 2 modulo 3.
The other two pair sums are the roots of a quadratic. A square
discriminant suffices because its root automatically has the right parity.

The theorem search_iff allows arbitrary restrictions on s, including a
finite interval. The index j in each of the two open steps is unbounded.
The seven desired triples remain to be found.
-/

namespace OMA.R_oeis_a060464_R3_H1_R1

/-- For each integer in the class 1 modulo 3 the cubic has a linear
representative modulo 54. The extra factor 2 uses consecutive integers. -/
lemma lift54 (x : ℤ) (hx : x % 3 = 1) : (x^3 - 3*x + 2) % 54 = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, x = 3*t+1 := ⟨x/3, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t*(t+1) = 2*k := by
    by_cases h : t % 2 = 0
    · refine ⟨(t/2)*(t+1), ?_⟩
      rw [← mul_assoc, show 2*(t/2) = t by omega]
    · refine ⟨t*((t+1)/2), ?_⟩
      rw [mul_left_comm 2 t, show 2*((t+1)/2) = t+1 by omega]
  have e : (3*t+1)^3 - 3*(3*t+1) + 2 = 27*t*(t*(t+1)) := by ring
  rw [e, hk, show 27*t*(2*k) = 54*(t*k) by ring]
  omega

private lemma cube_classes (x : ℤ) :
    (x^3 % 9 = 1 ∧ x % 3 = 1) ∨ x^3 % 9 = 0 ∨ x^3 % 9 = 8 := by
  rcases (show x = 3*(x/3) ∨ x = 3*(x/3)+1 ∨ x = 3*(x/3)+2 by omega)
    with e | e | e
  · right
    left
    have : x^3 = 27*(x/3)^3 := by calc
      _ = (3*(x/3))^3 := congrArg (fun u : ℤ => u^3) e
      _ = _ := by ring
    omega
  · left
    have := lift54 x (by omega)
    omega
  · right
    right
    have := lift54 (-x) (by omega)
    rw [show (-x)^3 = -(x^3) by ring] at this
    omega

lemma residues (x y z h : ℤ) (h1 : h % 3 = 1) (eq : x^3+y^3+z^3 = 3*h) :
    x % 3 = 1 ∧ y % 3 = 1 ∧ z % 3 = 1 := by
  have hx := cube_classes x
  have hy := cube_classes y
  have hz := cube_classes z
  omega

lemma sum_class (x y z h : ℤ) (h1 : h % 3 = 1) (eq : x^3+y^3+z^3 = 3*h) :
    (x+y+z-h-2) % 18 = 0 := by
  obtain ⟨hx,hy,hz⟩ := residues x y z h h1 eq
  have ex := lift54 x hx
  have ey := lift54 y hy
  have ez := lift54 z hz
  omega

lemma product_identity (x y z : ℤ) :
    (x+y+z)^3 - (x^3+y^3+z^3) = 3*(x+y)*(x+z)*(y+z) := by ring

private lemma smallest_bound (a b c : ℤ) (ab : |a| ≤ |b|) (ac : |a| ≤ |c|) :
    |a|^3 ≤ |a*b*c| := by
  rw [abs_mul, abs_mul, pow_succ, sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ab (abs_nonneg a)) ac
    (abs_nonneg a) (mul_nonneg (abs_nonneg a) (abs_nonneg b))

/-- Relabel the three bases so that the first pair has the smallest
absolute sum. This leaves the sum of cubes and the total unchanged. -/
lemma order_triple (x y z : ℤ) :
    ∃ a b c : ℤ, a+b+c = x+y+z ∧ a^3+b^3+c^3 = x^3+y^3+z^3 ∧
      |a+b| ≤ |a+c| ∧ |a+b| ≤ |b+c| := by
  rcases le_total |x+y| |x+z| with h | h
  · rcases le_total |x+y| |y+z| with u | u
    · exact ⟨x,y,z,rfl,rfl,h,u⟩
    · exact ⟨y,z,x,by ring,by ring,by rwa [add_comm y x],by rw [add_comm z x]; exact u.trans h⟩
  · rcases le_total |x+z| |y+z| with u | u
    · exact ⟨x,z,y,by ring,by ring,h,by rwa [add_comm z y]⟩
    · exact ⟨y,z,x,by ring,by ring,by rw [add_comm y x]; exact u.trans h,by rwa [add_comm z x]⟩

/-- A witness for a fixed sum yields one bounded signed divisor.
The restriction a ≡ 2 fixes its sign once the absolute value is known. -/
lemma extract (h s x y z : ℤ) (hh : h % 3 = 1)
    (sum : x+y+z = s) (eq : x^3+y^3+z^3 = 3*h) :
    (s-h-2) % 18 = 0 ∧
    let P := s^3 / 3 - h
    ∃ a : ℤ, a % 3 = 2 ∧ a ∣ P ∧ |a|^3 ≤ |P| ∧
      IsSquare ((2*s-a)^2 - 4*(P/a)) := by
  subst s
  refine ⟨sum_class x y z h hh eq, ?_⟩
  obtain ⟨u,v,w,hs,he,hu,hv⟩ := order_triple x y z
  rw [← hs]
  obtain ⟨ru,rv,_⟩ := residues u v w h hh (he.trans eq)
  have ha : (u+v) % 3 = 2 := by omega
  have nz : u+v ≠ 0 := by omega
  have prod : (u+v+w)^3 / 3 - h = (u+v)*(u+w)*(v+w) := by
    have e := product_identity u v w
    rw [he,eq, mul_assoc 3 (u+v), mul_assoc 3 ((u+v)*(u+w))] at e
    omega
  dsimp only
  refine ⟨u+v, ha, ⟨(u+w)*(v+w), prod.trans (mul_assoc _ _ _)⟩, ?_, ?_⟩
  · rw [prod]
    exact smallest_bound _ _ _ hu hv
  · rw [prod, mul_assoc (u+v), Int.mul_ediv_cancel_left _ nz]
    exact ⟨u-v, by ring⟩

private lemma square_parity (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one a with e | e <;> rw [e] <;> decide

/-- In the reverse direction the discriminant provides the difference
of the first two bases. Its parity needs no independent check. -/
lemma recover (h s a : ℤ) (hh : h % 3 = 1) (hs : (s-h-2) % 18 = 0)
    (div : a ∣ s^3 / 3 - h)
    (square : IsSquare ((2*s-a)^2 - 4*((s^3 / 3 - h)/a))) :
    ∃ x y z : ℤ, x+y+z = s ∧ x^3+y^3+z^3 = 3*h := by
  obtain ⟨w,hw⟩ := square
  rw [← sq] at hw
  have pa := square_parity (2*s-a)
  have pw := square_parity w
  obtain ⟨x,hx⟩ : ∃ x : ℤ, 2*x = a+w := ⟨(a+w)/2, by omega⟩
  let y := a-x
  let z := s-a
  have hxy : x+y = a := by unfold y; omega
  have hsub : x-y = w := by unfold y; omega
  have hsum : x+y+z = s := by unfold z; omega
  have hp : (x+z)*(y+z) = (s^3 / 3 - h)/a := by
    have e : 4*((x+z)*(y+z)) = (2*s-a)^2 - w^2 := by
      rw [← hsum, ← hxy, ← hsub]
      ring
    omega
  obtain ⟨v,hv⟩ : ∃ v : ℤ, s = 3*v := ⟨s/3, by omega⟩
  have mod3 : s^3 = 3*(9*v^3) := by rw [hv]; ring
  have e := product_identity x y z
  rw [hsum,hxy,mul_assoc 3 a, mul_assoc 3 (a*(x+z)), mul_assoc a,
      hp, Int.mul_ediv_cancel' div] at e
  exact ⟨x,y,z,hsum,by omega⟩

/-- An exact search criterion with an arbitrary restriction on the sum.
For example, taking W s to be |s| ≤ B gives a finite test for each B.
Only one sign of a nonzero absolute divisor can meet the residue condition. -/
theorem search_iff (h : ℤ) (hh : h % 3 = 1) (W : ℤ → Prop) :
    (∃ x y z : ℤ, W (x+y+z) ∧ x^3+y^3+z^3 = 3*h) ↔
    (∃ j a : ℤ, let s := h+2+18*j
                let P := s^3 / 3 - h
                W s ∧ a % 3 = 2 ∧ a ∣ P ∧ |a|^3 ≤ |P| ∧
                  IsSquare ((2*s-a)^2 - 4*(P/a))) := by
  constructor
  · rintro ⟨x,y,z,hw,eq⟩
    obtain ⟨hs,a,ha⟩ := extract h (x+y+z) x y z hh rfl eq
    let j := (x+y+z-h-2)/18
    have e : h+2+18*j = x+y+z := by unfold j; omega
    refine ⟨j,a,?_⟩
    dsimp only
    rw [e]
    exact ⟨hw, ha⟩
  · rintro ⟨j,a,hw,_,hd,_,hq⟩
    obtain ⟨x,y,z,es,eq⟩ := recover h (h+2+18*j) a hh (by omega) hd hq
    exact ⟨x,y,z,by rw [es]; exact hw,eq⟩

/-- Normalize targets congruent to 6 modulo 9 by negating all three bases. -/
lemma normalize_target (n : ℕ) (h : ℤ) (hh : h % 3 = 1)
    (hn : (n : ℤ) = 3*h ∨ (n : ℤ) = -(3*h)) :
    (∃ x y z : ℤ, (n : ℤ) = x^3+y^3+z^3) ↔
    (∃ j a : ℤ, let s := h+2+18*j
                let P := s^3 / 3 - h
                a % 3 = 2 ∧ a ∣ P ∧ |a|^3 ≤ |P| ∧
                  IsSquare ((2*s-a)^2 - 4*(P/a))) := by
  have e := search_iff h hh (fun _ => True)
  simp only [true_and] at e
  rw [← e]
  constructor
  · rintro ⟨x,y,z,eq⟩
    rcases hn with he | he
    · exact ⟨x,y,z,eq.symm.trans he⟩
    · exact ⟨-x,-y,-z,by linarith⟩
  · rintro ⟨x,y,z,eq⟩
    rcases hn with he | he
    · exact ⟨x,y,z,he.trans eq.symm⟩
    · exact ⟨-x,-y,-z,by linarith⟩

/-- 114 and 627, after negation. -/
def H1 : Prop :=
  ∀ h ∈ ([-38,-209] : List ℤ), ∃ j a : ℤ,
    let s := h+2+18*j
    let P := s^3 / 3 - h
    a % 3 = 2 ∧ a ∣ P ∧ |a|^3 ≤ |P| ∧ IsSquare ((2*s-a)^2 - 4*(P/a))

/-- 390, 633, 732, 921 and 975. -/
def H2 : Prop :=
  ∀ h ∈ ([130,211,244,307,325] : List ℤ), ∃ j a : ℤ,
    let s := h+2+18*j
    let P := s^3 / 3 - h
    a % 3 = 2 ∧ a ∣ P ∧ |a|^3 ≤ |P| ∧ IsSquare ((2*s-a)^2 - 4*(P/a))

theorem seven_iff : OMA.R_oeis_a060464_R3.H1 ↔ H1 ∧ H2 := by
  unfold H1 H2 OMA.R_oeis_a060464_R3.H1
  have empty {α : Type} (P : α → Prop) : (∀ x ∈ ([] : List α), P x) ↔ True := by simp
  simp only [List.forall_mem_cons, empty, and_true]
  rw [normalize_target 114 (-38) (by decide) (by decide),
      normalize_target 390 130 (by decide) (by decide),
      normalize_target 627 (-209) (by decide) (by decide),
      normalize_target 633 211 (by decide) (by decide),
      normalize_target 732 244 (by decide) (by decide),
      normalize_target 921 307 (by decide) (by decide),
      normalize_target 975 325 (by decide) (by decide)]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨⟨a,c⟩, b,d,e,f,g⟩,
         fun ⟨⟨a,c⟩, b,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a060464_R3.H1 := by
  intro h₁ h₂
  exact seven_iff.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a060464_R3_H1_R1
