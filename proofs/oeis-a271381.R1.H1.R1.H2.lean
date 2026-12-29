import OMAReductions.R_oeis_a271381_R1_H1_R1

-- Credit: @yi908478-oss
-- Source: https://oeis.org/A271381
-- This proves the exceptional scaling step in @para1lel's reduction.
-- Use a quaternion of norm p to rotate a vector of squared norm 65,
-- then split 3*p^2 into two nonnegative summands for the cubes.
namespace CubeRay

/-- A nonzero sum of three squares admits a representation with the
first entry prime to three. The integral matrix used to lift has norm 9. -/
private lemma clean (m : ℕ) (x y z : ℤ)
    (hp : 0 < x^2 + y^2 + z^2) (hm : x^2 + y^2 + z^2 ≤ (m : ℤ)) :
    ∃ u v w : ℤ, ¬ 3 ∣ u ∧ u^2 + v^2 + w^2 = x^2 + y^2 + z^2 := by
  induction m using Nat.strong_induction_on generalizing x y z with
  | h m ih =>
    by_cases hx : 3 ∣ x
    · by_cases hy : 3 ∣ y
      · by_cases hz : 3 ∣ z
        · obtain ⟨a,rfl⟩ := hx
          obtain ⟨b,rfl⟩ := hy
          obtain ⟨c,rfl⟩ := hz
          have e : (3*a)^2 + (3*b)^2 + (3*c)^2 = 9*(a^2+b^2+c^2) := by ring
          rw [e] at hp hm ⊢
          obtain ⟨u,v,w,hu,he⟩ := ih (m-1) (by omega) a b c (by omega) (by omega)
          have choose : ∃ t : ℤ, t^2 = u^2 ∧ ¬ 3 ∣ t+2*v+2*w := by
            by_cases h : 3 ∣ u+2*v+2*w
            · exact ⟨-u,by ring,by omega⟩
            exact ⟨u,rfl,h⟩
          obtain ⟨t,ht,hn⟩ := choose
          refine ⟨t+2*v+2*w,2*t+v-2*w,2*t-2*v+w,hn,?_⟩
          linear_combination 9 * ht + 9 * he
        exact ⟨z,x,y,hz,by ring⟩
      exact ⟨y,x,z,hy,by ring⟩
    exact ⟨x,y,z,hx,rfl⟩

private lemma sqmod (a : ℤ) :
    (3 ∣ a ∧ a^2 % 3 = 0) ∨ (¬ 3 ∣ a ∧ a^2 % 3 = 1) := by
  rw [sq, Int.mul_emod]
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h|h|h <;>
    rw [h] <;> norm_num <;> omega

private lemma select (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧ 3 ∣ a^2+b^2-c^2-d^2 := by
  have hn : ¬3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
  have choose : ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = p ∧ ¬3 ∣ a := by
    obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares p
    by_cases ha : 3 ∣ a
    · by_cases hb : 3 ∣ b
      · by_cases hc : 3 ∣ c
        · have hd : ¬ 3 ∣ d := by
            intro h
            apply hn
            rw [← e]
            exact dvd_add (dvd_add (dvd_add (dvd_pow ha (by decide))
              (dvd_pow hb (by decide))) (dvd_pow hc (by decide))) (dvd_pow h (by decide))
          exact ⟨d,a,b,c,by rw [← e]; ring,hd⟩
        exact ⟨c,a,b,d,by rw [← e]; ring,hc⟩
      exact ⟨b,a,c,d,by rw [← e]; ring,hb⟩
    exact ⟨a,b,c,d,e,ha⟩
  obtain ⟨a,b,c,d,e,ha⟩ := choose
  have pos : 0 < b^2+c^2+d^2 := by
    by_contra! h
    have hsq : a*a = p := by rw [← sq]; omega
    have ha1 : a ≠ 1 := by
      intro r
      rw [r,one_mul] at hsq
      exact hp.ne_one hsq.symm
    exact Nat.not_prime_of_mul_eq hsq ha1 ha1 hp
  obtain ⟨u,v,w,hu,h⟩ := clean p b c d (by exact_mod_cast pos)
    (by exact_mod_cast (show b^2+c^2+d^2 ≤ p by omega))
  have h₁ : (a:ℤ)^2+v^2+u^2+w^2 = p := by
    have eq : (a:ℤ)^2+b^2+c^2+d^2 = (p:ℤ) := by exact_mod_cast e
    linarith
  have ha' : ¬3 ∣ (a:ℤ) := by exact_mod_cast ha
  have hn' : ¬3 ∣ (p:ℤ) := by exact_mod_cast hn
  have sa := sqmod a
  have su := sqmod u
  have sv := sqmod v
  have sw := sqmod w
  exact ⟨a,v,u,w,h₁,by omega⟩

/-- An integral rotation, scaled by the quaternion norm. -/
private lemma rotate (a b c d x y z : ℤ) :
    ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z)^2 +
    (2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z)^2 +
    (2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)^2 =
      (a^2+b^2+c^2+d^2)^2 * (x^2+y^2+z^2) := by
  ring

/-- Select a vector of squared length 65 so the three coordinates after
rotation are divisible by 3, 4 and 2 respectively. -/
private lemma chooseVector (A B C D E F G H I : ℤ)
    (ha : 3 ∣ A) (hbc : 3 ∣ B ∨ 3 ∣ C)
    (hd : 2 ∣ D) (he : ¬ 2 ∣ E) (hf : 2 ∣ F) (hg : 2 ∣ G) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = 65 ∧ 3 ∣ A*x+B*y+C*z ∧
      4 ∣ D*x+E*y+F*z ∧ 2 ∣ G*x+H*y+I*z := by
  by_cases t : 4 ∣ D
  · rcases hbc with h|h
    · exact ⟨1,8,0,by norm_num,by omega,by omega,by omega⟩
    exact ⟨1,0,8,by norm_num,by omega,by omega,by omega⟩
  rcases hbc with h|h
  · exact ⟨5,2,6,by norm_num,by omega,by omega,by omega⟩
  exact ⟨5,6,2,by norm_num,by omega,by omega,by omega⟩

private lemma ternary (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ∃ k u v : ℕ, 9*k^2+16*u^2+4*v^2 = 65*p^2 := by
  obtain ⟨a,b,c,d,h,ha⟩ := select p hp h3
  have hodd := hp.eq_two_or_odd.resolve_left h2
  have hn : ¬3 ∣ p := fun g => h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp g).symm
  have other : 3 ∣ 2*(b*c-a*d) ∨ 3 ∣ 2*(b*d+a*c) := by
    let A := a^2+b^2-c^2-d^2
    let B := 2*(b*c-a*d)
    let C := 2*(b*d+a*c)
    have eq : A^2+B^2+C^2 = (p:ℤ)^2 := by
      rw [← h]
      unfold A B C
      ring
    have hn' : ¬3 ∣ (p:ℤ) := by exact_mod_cast hn
    have sa := sqmod A
    have sb := sqmod B
    have sc := sqmod C
    have sp := sqmod p
    change 3 ∣ A at ha
    change 3 ∣ B ∨ 3 ∣ C
    omega
  obtain ⟨x,y,z,he,hu,hv,hw⟩ := chooseVector _ _ _ (2*(b*c+a*d))
    (a^2-b^2+c^2-d^2) (2*(c*d-a*b)) (2*(b*d-a*c)) (2*(c*d+a*b))
    (a^2-b^2-c^2+d^2) ha other (by omega) (by omega) (by omega) (by omega)
  obtain ⟨k,hk⟩ := hu
  obtain ⟨u,hu⟩ := hv
  obtain ⟨v,hv⟩ := hw
  have e := rotate a b c d x y z
  rw [hk,hu,hv,h,he] at e
  refine ⟨k.natAbs,u.natAbs,v.natAbs,?_⟩
  zify
  simp only [sq_abs]
  linarith

/-- The cube bases sum to 3*p^2 and differ by p*k. -/
private lemma build (p k u v : ℕ) (hp : p%2 = 1)
    (e : 9*k^2+16*u^2+4*v^2 = 65*p^2) :
    ∃ u v x y : ℕ, x ≤ y ∧ (2*u)^2 + v^2 + x^3 + y^3 = p^6 * 23 := by
  have hle : k ≤ 3*p := by
    by_contra! bad
    have hh := Nat.pow_le_pow_left (show 3*p+1 ≤ k by omega) 2
    nlinarith
  have bound : p*k ≤ 3*p^2 :=
    (Nat.mul_le_mul_left p hle).trans_eq (by ring)
  have parity : p^2 % 2 = 1 := by rw [Nat.pow_mod,hp]
  have hk : k%2 = 1 := by
    have h : k^2 % 2 = 1 := by omega
    rw [Nat.pow_mod] at h
    by_contra! bad
    rw [show k%2 = 0 by omega] at h
    contradiction
  have pk : (p*k)%2 = 1 := by rw [Nat.mul_mod,hp,hk]
  let x := (3*p^2 - p*k)/2
  have sx : 2*x+p*k = 3*p^2 := by unfold x; omega
  refine ⟨p^2*u,p^2*v,x,x+p*k,by omega,?_⟩
  have cubes : 4*(x^3 + (x+p*k)^3) =
      (3*p^2)^3 + 3*(3*p^2)*(p*k)^2 := by rw [← sx]; ring
  have h := congrArg (fun t : ℕ => p^4*t) e
  nlinarith only [cubes,h]

theorem represent : OMA.R_oeis_a271381_R1_H1_R1.H2 := by
  intro p hp
  by_cases h2 : p = 2
  · subst p
    exact ⟨11,31,0,3,by decide,by decide⟩
  by_cases h3 : p = 3
  · subst p
    exact ⟨25,118,0,7,by decide,by decide⟩
  obtain ⟨k,u,v,e⟩ := ternary p hp h2 h3
  exact build p k u v (hp.eq_two_or_odd.resolve_left h2) e

/-- All positive integral sixth-power multiples of 23 above 23. -/
theorem all_multiples (m : ℕ) (hm : 1 < m) :
    ∃ u v x y : ℕ, x ≤ y ∧ (2*u)^2 + v^2 + x^3 + y^3 = m^6 * 23 := by
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨u,v,x,y,hxy,e⟩ := represent p hp
  refine ⟨r^3*u,r^3*v,r^2*x,r^2*y,Nat.mul_le_mul_left _ hxy,?_⟩
  rw [hr]
  calc
    _ = r^6 * ((2*u)^2 + v^2 + x^3 + y^3) := by ring
    _ = _ := by rw [e]; ring

end CubeRay

theorem OMA.solution : OMA.R_oeis_a271381_R1_H1_R1.H2 :=
  CubeRay.represent
