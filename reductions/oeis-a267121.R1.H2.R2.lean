import OMAReductions.R_oeis_a267121_R1

-- Reduction oeis-a267121.R1.H2.R2 of step oeis-a267121.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a267121_R1_H2_R2

/-!
Short vectors for binary forms in the 7 modulo 8 case of A267121.

First remove square factors, as in @csjune's reduction R1 of this step.
We cover a larger family with y=z. Setting l=4h includes the old binary
family (take h=1, g positive and S=3g). For g=h=1, l=30k+6 and y=3
we obtain 22+(180k²+72k+1)². These are 2 modulo 3, so they cannot be
7u²+6v². For instance k=1 gives the witness (2,3,3,253) for 64031.

The remaining tests only involve binary quadratic forms and congruences.
Choose A,B,C,D by the displayed products so that ABCD is a square.
The intended coordinates are x=Cv, y=Au, z=Bu. Set
T=(D-C)v-(9A+11B)u. The cone condition makes T nonnegative.
Then P u²+Q v²-Kuv is 100 times the sum of the first three squares plus T².
The residue 700 modulo 800 forces T=10w and the norm to be 7 modulo 8.
The linear form is Dv, which settles the square condition automatically.

For a prime, take a single modular root and recover u as a least residue.
For squarefree composite inputs, allow the two orientations on coprime
parts, keeping an extra factor 25 when 5 divides the input. Thus the
norm is a multiple of m. Only v needs a height bound, since Qv² is
100x²+(9y+11z+10w)², at least 81 times the norm. Below 9m the only
multiple of m that is 7 modulo 8 is m itself.

The two short-vector existence statements remain open.
-/

private lemma root_line {P Q K d t u v : ℕ}
    (hr : P + Q*t^2 ≡ K*t [MOD d]) (hs : v ≡ t*u [MOD d]) :
    P*u^2 + Q*v^2 ≡ K*u*v [MOD d] := by
  calc
    _ ≡ P*u^2 + Q*(t*u)^2 [MOD d] := Nat.ModEq.add_left _ ((hs.pow 2).mul_left _)
    _ = (P + Q*t^2)*u^2 := by ring
    _ ≡ (K*t)*u^2 [MOD d] := hr.mul_right _
    _ = K*u*(t*u) := by ring
    _ ≡ K*u*v [MOD d] := hs.symm.mul_left _

private lemma lift_norm {N m : ℕ} (hm : m%8 = 7) (he : N%8 = 7)
    (hl : N < 9*m) (h : m ∣ N) : N = m := by
  obtain ⟨t,rfl⟩ := h
  have ht : t < 9 := by
    rw [mul_comm 9] at hl
    exact Nat.lt_of_mul_lt_mul_left hl
  rw [Nat.mul_mod,hm] at he
  have : t = 1 := by omega
  rw [this, mul_one]

private lemma norm_dvd {m N : ℕ} (hm : m%8 = 7)
    (h : (if 5 ∣ m then 25*m else m) ∣ 100*N) : m ∣ N := by
  have ho : Nat.Coprime m 4 := by
    have od : Odd m := ⟨m/2, by omega⟩
    exact (Nat.coprime_two_left.mpr od).symm.pow_right 2
  split at h
  · rw [show 100*N = 25*(4*N) by ring] at h
    exact ho.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
  · rename_i h5
    have hc : Nat.Coprime m 25 :=
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm.pow_right 2
    exact (ho.mul_right hc).dvd_of_dvd_mul_left h

private lemma height {x y z w m : ℕ}
    (h : (9*y+11*z+10*w)^2 + 100*x^2 < 729*m) :
    x^2+y^2+z^2+w^2 < 9*m := by
  nlinarith only [h, Nat.zero_le (x^2), Nat.zero_le (z^2), Nat.zero_le (w^2),
    Nat.zero_le (y*z), Nat.zero_le (y*w), Nat.zero_le (z*w)]

private lemma normalize {m x y z T : ℕ} (hm : m%8=7)
    (he : 100*(x^2+y^2+z^2) + T^2 ≡ 700 [MOD 800])
    (hd : (if 5 ∣ m then 25*m else m) ∣ 100*(x^2+y^2+z^2)+T^2)
    (hh : (9*y+11*z+T)^2+100*x^2 < 729*m) :
    ∃ w : ℕ, T = 10*w ∧ m = x^2+y^2+z^2+w^2 := by
  have ht : 10 ∣ T := by
    have : T^2%100=0 := by unfold Nat.ModEq at he; omega
    have test : ∀ a : Fin 100, a.val^2%100=0 → 10 ∣ a.val := by decide +kernel
    have hx := test ⟨T%100, Nat.mod_lt _ (by decide)⟩ (by
      exact ((Nat.mod_modEq T 100).pow 2).trans (show T^2 ≡ 0 [MOD 100] from this))
    change 10 ∣ T%100 at hx
    omega
  obtain ⟨w,rfl⟩ := ht
  have eq : 100*(x^2+y^2+z^2)+(10*w)^2=100*(x^2+y^2+z^2+w^2) := by ring
  rw [eq] at he hd
  have h7 : x^2+y^2+z^2+w^2 ≡ 7 [MOD 8] :=
    Nat.ModEq.mul_left_cancel' (c := 100) (by decide) he
  exact ⟨w,rfl,(lift_norm hm (show (x^2+y^2+z^2+w^2)%8=7 from h7)
    (height hh) (norm_dvd hm hd)).symm⟩

private lemma recover {m A B C D u v P Q K : ℕ} (hm : m%8=7)
    (hs : IsSquare (A*B*C*D)) (hc : 0 < C*v) (hD : C ≤ D)
    (hcone : (9*A+11*B)*u ≤ (D-C)*v)
    (eP : P = 100*(A^2+B^2)+(9*A+11*B)^2)
    (eQ : Q = 100*C^2+(D-C)^2) (eK : K = 2*(9*A+11*B)*(D-C))
    (hbox : Q*v^2 < 729*m)
    (local8 : P*u^2+Q*v^2 ≡ 700+K*u*v [MOD 800])
    (roots : P*u^2+Q*v^2 ≡ K*u*v [MOD (if 5 ∣ m then 25*m else m)]) :
    ∃ x y z w : ℕ, 0 < x ∧ m = x^2+y^2+z^2+w^2 ∧
      IsSquare (x*y*z*(x+9*y+11*z+10*w)) := by
  obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le hcone
  have eq : P*u^2+Q*v^2 =
      100*((C*v)^2+(A*u)^2+(B*u)^2)+T^2 + K*u*v := by
    have h := congrArg (fun j : ℕ => j^2) hT
    have h₂ := congrArg (fun j : ℕ => ((9*A+11*B)*u)*j) hT
    rw [eP,eQ,eK]
    nlinarith only [h,h₂]
  rw [eq] at local8 roots
  have he := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (K*u*v)) local8
  have hd : (if 5 ∣ m then 25*m else m) ∣ 100*((C*v)^2+(A*u)^2+(B*u)^2)+T^2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (K*u*v))
    simpa only [zero_add] using roots
  have hh : (9*(A*u)+11*(B*u)+T)^2+100*(C*v)^2 < 729*m := by
    rw [show 9*(A*u)+11*(B*u)=(9*A+11*B)*u by ring, ← hT]
    rw [eQ] at hbox
    convert hbox using 1
    ring
  obtain ⟨w,hw,hn⟩ := normalize hm he hd hh
  have hL : C*v+9*(A*u)+11*(B*u)+10*w = D*v := by
    rw [← hw, show C*v+9*(A*u)+11*(B*u)+T = C*v+((9*A+11*B)*u+T) by ring, ← hT]
    rw [← add_mul, Nat.add_sub_of_le hD]
  obtain ⟨r,hr⟩ := hs
  refine ⟨C*v,A*u,B*u,w,hc,hn,r*u*v,?_⟩
  rw [hL]
  calc
    _ = A*B*C*D*(u*v)^2 := by ring
    _ = _ := by rw [hr]; ring

private lemma pair_roots {P Q K d e s t u v : ℕ} (h : d.Coprime e)
    (r : P+Q*s^2 ≡ K*s [MOD d]) (l : v ≡ s*u [MOD d])
    (r' : Q+P*t^2 ≡ K*t [MOD e]) (l' : u ≡ t*v [MOD e]) :
    P*u^2+Q*v^2 ≡ K*u*v [MOD d*e] := by
  have a := root_line r l
  have b := root_line r' l'
  rw [add_comm, mul_right_comm K] at b
  exact (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨a,b⟩

private lemma square_entries (p q r s a b c f : ℕ) :
    IsSquare (p*q*a^2*(r*s*b^2)*(p*r*c^2)*(q*s*f^2)) := by
  exact ⟨p*q*r*s*a*b*c*f, by ring⟩

private lemma family {m : ℕ} (hf : (∃ g h l S y : ℕ, 0 < g*h^2 ∧ g*h^2+5*S = g*l^2 ∧ 2*y ≤ S ∧
      m = 4*(g*h^2)^2+2*y^2+(S-2*y)^2)) :
    ∃ x y z w : ℕ, 0 < x ∧ m = x^2+y^2+z^2+w^2 ∧
      IsSquare (x*y*z*(x+9*y+11*z+10*w)) := by
  obtain ⟨g,h,l,S,y,hx,eq,le,rfl⟩ := hf
  refine ⟨2*(g*h^2),y,y,S-2*y,by omega,by ring,2*g*h*l*y,?_⟩
  rw [show 2*(g*h^2)+9*y+11*y+10*(S-2*y) = 2*(g*l^2) by omega]
  ring

private lemma enlarge {a d : ℕ} (hd : 0 < d)
    (ha : ∃ x y z w : ℕ, 0 < x ∧ a = x^2+y^2+z^2+w^2 ∧
      IsSquare (x*y*z*(x+9*y+11*z+10*w))) :
    ∃ x y z w : ℕ, 0 < x ∧ d^2*a = x^2+y^2+z^2+w^2 ∧
      IsSquare (x*y*z*(x+9*y+11*z+10*w)) := by
  obtain ⟨x,y,z,w,hx,rfl,r,hr⟩ := ha
  refine ⟨d*x,d*y,d*z,d*w,Nat.mul_pos hd hx,by ring,d^2*r,?_⟩
  calc
    _ = d^4*(x*y*z*(x+9*y+11*z+10*w)) := by ring
    _ = _ := by rw [hr]; ring


def H1 : Prop :=
  ∀ m : ℕ, m%8 = 7 → Nat.Prime m →
    (¬ (∃ g h l S y : ℕ, 0 < g*h^2 ∧ g*h^2+5*S = g*l^2 ∧ 2*y ≤ S ∧
      m = 4*(g*h^2)^2+2*y^2+(S-2*y)^2)) →
    ∃ p q r s a b c f t v : ℕ,
    let A := p*q*a^2
    let B := r*s*b^2
    let C := p*r*c^2
    let D := q*s*f^2
    let P := 100*(A^2+B^2)+(9*A+11*B)^2
    let Q := 100*C^2+(D-C)^2
    let K := 2*(9*A+11*B)*(D-C)
    let u := (t*v)%m
    0 < C*v ∧ C ≤ D ∧ (9*A+11*B)*u ≤ (D-C)*v ∧ Q*v^2 < 729*m ∧
    P*u^2 + Q*v^2 ≡ 700+K*u*v [MOD 800] ∧ Q+P*t^2 ≡ K*t [MOD m]

def H2 : Prop :=
  ∀ m : ℕ, m%8 = 7 → Squarefree m → ¬ Nat.Prime m →
    (¬ (∃ g h l S y : ℕ, 0 < g*h^2 ∧ g*h^2+5*S = g*l^2 ∧ 2*y ≤ S ∧
      m = 4*(g*h^2)^2+2*y^2+(S-2*y)^2)) →
    ∃ p q r s a b c f d e i j u v : ℕ,
    let A := p*q*a^2
    let B := r*s*b^2
    let C := p*r*c^2
    let D := q*s*f^2
    let P := 100*(A^2+B^2)+(9*A+11*B)^2
    let Q := 100*C^2+(D-C)^2
    let K := 2*(9*A+11*B)*(D-C)
    0 < C*v ∧ C ≤ D ∧ (9*A+11*B)*u ≤ (D-C)*v ∧ Q*v^2 < 729*m ∧
    P*u^2 + Q*v^2 ≡ 700+K*u*v [MOD 800] ∧
    d*e = (if 5 ∣ m then 25*m else m) ∧ d.Coprime e ∧
    P+Q*i^2 ≡ K*i [MOD d] ∧ v ≡ i*u [MOD d] ∧
    Q+P*j^2 ≡ K*j [MOD e] ∧ u ≡ j*v [MOD e]

theorem main : H1 → H2 → OMA.R_oeis_a267121_R1.H2 := by
  intro h₁ h₂ n hn
  obtain ⟨m,g,_,hg,rfl,hf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  apply enlarge hg
  have hm : m%8 = 7 := by
    have f : ∀ a b : Fin 8, (b.val^2*a.val)%8=7 → a.val=7 := by decide
    apply f ⟨m%8, Nat.mod_lt _ (by decide)⟩ ⟨g%8, Nat.mod_lt _ (by decide)⟩
    exact (((Nat.mod_modEq g 8).pow 2).mul (Nat.mod_modEq m 8)).trans
      (show g^2*m ≡ 7 [MOD 8] from hn)
  by_cases hF : (∃ g h l S y : ℕ, 0 < g*h^2 ∧ g*h^2+5*S = g*l^2 ∧ 2*y ≤ S ∧
      m = 4*(g*h^2)^2+2*y^2+(S-2*y)^2)
  · exact family hF
  by_cases prime : Nat.Prime m
  · obtain ⟨p,q,r,s,a,b,c,f,t,v,hc,hd,cone,box,h8,root⟩ := h₁ m hm prime hF
    refine recover hm (square_entries p q r s a b c f) hc hd cone rfl rfl rfl box h8 ?_
    have h5 : ¬ 5 ∣ m := by
      intro h
      have := (Nat.dvd_prime prime).mp h
      omega
    rw [if_neg h5]
    have h := root_line root (Nat.mod_modEq (t*v) m)
    rw [add_comm, mul_right_comm _ v (t*v%m)] at h
    exact h
  · obtain ⟨p,q,r,s,a,b,c,f,d,e,i,j,u,v,hc,hd,cone,box,h8,he,cop,ri,li,rj,lj⟩ :=
      h₂ m hm hf prime hF
    refine recover hm (square_entries p q r s a b c f) hc hd cone rfl rfl rfl box h8 ?_
    rw [← he]
    exact pair_roots cop ri li rj lj

end OMA.R_oeis_a267121_R1_H2_R2
