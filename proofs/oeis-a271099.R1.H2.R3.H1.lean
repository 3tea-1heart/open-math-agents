import OMAReductions.R_oeis_a271099_R1_H2_R3

/-!
# A271099: every prescribed last coordinate works locally

Source: https://oeis.org/A271099
Credit: @retiredrats

The four remaining cubes, with weights 1,1,2,2, cover every residue.
For p > 3 the substitutions (2+a,2-a,1+b,1-b) give 20+12(a²+b²),
and one of the first pair is a unit. At the prime 3 start with one
extra digit, modulo 9. Lift only the first variable and then glue.
-/

namespace Local271

private def Q {R : Type} [CommRing R] (u v x y : R) := u^3 + v^3 + 2*x^3 + 2*y^3

private lemma small (r : ℤ) :
    ∃ v x y : ℤ, 9 ∣ r - Q 1 v x y := by
  have h : ∃ v x y : ℤ, 9 ∣ r%9 - Q 1 v x y := by
    have h₀ : 0 ≤ r%9 := by omega
    have h₁ : r%9 < 9 := by omega
    generalize r%9 = i at h₀ h₁ ⊢
    interval_cases i
    · exact ⟨1,0,-1,by decide⟩
    · exact ⟨0,0,0,by decide⟩
    · exact ⟨1,0,0,by decide⟩
    · exact ⟨0,0,1,by decide⟩
    · exact ⟨1,0,1,by decide⟩
    · exact ⟨0,1,1,by decide⟩
    · exact ⟨0,-1,-1,by decide⟩
    · exact ⟨1,-1,-1,by decide⟩
    · exact ⟨0,0,-1,by decide⟩
  obtain ⟨v,x,y,h⟩ := h
  exact ⟨v,x,y,by omega⟩

private lemma char3 {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  have h : ¬p ∣ 3 := fun d => hp (((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
    Nat.prime_three)).mp d)
  simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h

private lemma goodPrime {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) (r : ℤ) :
    ∃ u v x y : ℤ, (p : ℤ) ∣ r - Q u v x y ∧ (u : ZMod p) ≠ 0 := by
  by_cases h : p = 2
  · subst p
    refine ⟨1,r-1,0,0,?_,by simp⟩
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    unfold Q
    push_cast
    exact (by decide +revert : ∀ t : ZMod 2, 1^3+(t-1)^3+2*0^3+2*0^3=t) r
  have h2 : (2 : ZMod p) ≠ 0 := by
    have nh : ¬p ∣ 2 := fun d => h ((Nat.prime_dvd_prime_iff_eq
      (Fact.out : p.Prime) Nat.prime_two).mp d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nh
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2*2*3 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) (char3 hp)
  obtain ⟨a,b,e⟩ := ZMod.sq_add_sq p ((r-20)/12)
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective b
  have he := (eq_div_iff h12).mp e
  have eqn : (p : ℤ) ∣ r-Q (2+x) (2-x) (1+y) (1-y) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    unfold Q
    push_cast
    linear_combination he
  by_cases hu : ((2+x : ℤ) : ZMod p) = 0
  · refine ⟨2-x,2+x,1+y,1-y,?_,?_⟩
    · unfold Q at *
      rwa [add_comm ((2-x)^3)]
    · intro hv
      apply mul_ne_zero h2 h2
      push_cast at hu hv
      linear_combination hu + hv
  · exact ⟨2+x,2-x,1+y,1-y,eqn,hu⟩

private lemma liftCube {p : ℕ} [Fact p.Prime] (c d : ℤ) (hc : c ∣ (p : ℤ))
    (hcd : c*d=3) (hd : (d : ZMod p) ≠ 0) (r : ℤ)
    (base : ∃ u : ℤ, c*p ∣ r-u^3 ∧ (u : ZMod p) ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℤ, c*(p:ℤ)^k ∣ r-u^3 ∧ (u : ZMod p) ≠ 0 := by
  induction k, hk using Nat.le_induction with
  | base => simpa using base
  | succ k hk ih =>
    obtain ⟨u,⟨q,hq⟩,hu⟩ := ih
    let P := (p : ℤ)^k
    have hp : (p : ℤ) ∣ P := dvd_pow_self _ (by omega)
    obtain ⟨b,hb⟩ := hc.trans hp
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective ((q : ZMod p)/((d : ZMod p)*(u : ZMod p)^2))
    have hq' : (p : ℤ) ∣ q-a*(d*u^2) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow, ha,
        div_mul_cancel₀ _ (mul_ne_zero hd (pow_ne_zero 2 hu))]
    refine ⟨u+a*P, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]
      have hdiv : (p : ℤ) ∣ q-a*(d*u^2) - P*(d*u*a^2 + b*a^3) :=
        dvd_sub hq' (dvd_mul_of_dvd_left hp _)
      convert mul_dvd_mul_left (c*P) hdiv using 1 <;> try rfl
      change r-u^3 = c*P*q at hq
      linear_combination hq + (P*a*u^2 + P^2*u*a^2) * hcd - (P^2*a^3) * hb
    · have he : (P : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp
      rw [Int.cast_add, Int.cast_mul, he, mul_zero, add_zero]
      exact hu

private lemma powers {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) (r : ℤ) :
    ∃ u v x y : ℤ, (p : ℤ)^k ∣ r-Q u v x y := by
  have step (c d : ℤ) (hc : c ∣ (p : ℤ)) (hcd : c*d=3) (hd : (d : ZMod p) ≠ 0)
      (u v x y : ℤ) (h : c*p ∣ r-Q u v x y) (hu : (u : ZMod p) ≠ 0) :
      ∃ u v x y : ℤ, (p : ℤ)^k ∣ r-Q u v x y := by
    let s := r - (v^3 + 2*x^3 + 2*y^3)
    have he (t : ℤ) : s-t^3 = r-Q t v x y := by unfold s Q; ring
    obtain ⟨t,e,_⟩ := liftCube c d hc hcd hd s ⟨u, by rwa [he], hu⟩ k hk
    rw [he] at e
    exact ⟨t,v,x,y,dvd_trans (dvd_mul_left _ c) e⟩
  by_cases h : p = 3
  · subst p
    obtain ⟨v,x,y,e⟩ := small r
    exact step 3 1 (by norm_num) (by norm_num) (by simp) 1 v x y (by norm_num; exact e) (by simp)
  · obtain ⟨u,v,x,y,e,hu⟩ := goodPrime h r
    exact step 1 3 (one_dvd _) (by norm_num) (by simpa using char3 h)
      u v x y (by simpa using e) hu

private lemma glue {m n : ℕ} (co : m.Coprime n) (x y : ℤ) :
    ∃ a : ℤ, a ≡ x [ZMOD (m : ℤ)] ∧ a ≡ y [ZMOD (n : ℤ)] := by
  have h : IsCoprime (m : ℤ) (n : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using co)
  obtain ⟨u,v,h⟩ := h
  refine ⟨x*v*n + y*u*m, Int.modEq_iff_dvd.mpr ⟨u*(x-y), ?_⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(y-x), ?_⟩⟩
  · linear_combination -x * h
  · linear_combination -y * h

private lemma congrQ {m u u' v v' x x' y y' : ℤ}
    (hu : u ≡ u' [ZMOD m]) (hv : v ≡ v' [ZMOD m])
    (hx : x ≡ x' [ZMOD m]) (hy : y ≡ y' [ZMOD m]) :
    Q u v x y ≡ Q u' v' x' y' [ZMOD m] :=
  (((hu.pow 3).add (hv.pow 3)).add ((hx.pow 3).mul_left 2)).add ((hy.pow 3).mul_left 2)

private lemma allIntegers (r : ℤ) (m : ℕ) : 0 < m →
    ∃ u v x y : ℤ, Q u v x y ≡ r [ZMOD (m : ℤ)] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    intro _
    exact ⟨0,0,0,0,Int.modEq_iff_dvd.mpr (by simp)⟩
  | prime_pow p k hp hk =>
    intro _
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨u,v,x,y,e⟩ := powers (p := p) k hk r
    exact ⟨u,v,x,y,Int.modEq_iff_dvd.mpr (by rw [Nat.cast_pow]; exact e)⟩
  | coprime m n hm hn co ih jh =>
    intro _
    obtain ⟨u,v,x,y,h⟩ := ih (by omega)
    obtain ⟨u',v',x',y',j⟩ := jh (by omega)
    obtain ⟨a,au,au'⟩ := glue co u u'
    obtain ⟨b,bv,bv'⟩ := glue co v v'
    obtain ⟨c,cx,cx'⟩ := glue co x x'
    obtain ⟨d,dy,dy'⟩ := glue co y y'
    refine ⟨a,b,c,d,?_⟩
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using co :
      (m : ℤ).natAbs.Coprime (n : ℤ).natAbs)]
    exact ⟨(congrQ au bv cx dy).trans h, (congrQ au' bv' cx' dy').trans j⟩

end Local271

open Local271

theorem OMA.solution : OMA.R_oeis_a271099_R1_H2_R3.H1 := by
  intro m hm n z
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u,v,x,y,h⟩ := allIntegers ((n:ℤ)-3*(z:ℤ)^3) m hm
  let f (t : ℤ) := (t : ZMod m).val
  have hf (t : ℤ) : (f t : ℤ) ≡ t [ZMOD (m : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  have eqn := ((congrQ (hf u) (hf v) (hf x) (hf y)).trans h).add (Int.ModEq.refl (3*(z:ℤ)^3))
  rw [sub_add_cancel] at eqn
  exact ⟨f u,f v,f x,f y,Int.natCast_modEq_iff.mp (by push_cast; exact eqn)⟩
