import OMAReductions.R_mo_338173_c2_R1

open OMA.S_mo_338173_c2

namespace FermatSym

def Tri (x y z a b c : ℂ) : Prop :=
  x+y+z = a ∧ x*y+x*z+y*z = b ∧ x*y*z = c

variable {x y z a b c : ℂ}

lemma Tri.dual (h : Tri x y z a b c) :
    Tri (x*y) (x*z) (y*z) b (a*c) (c^2) := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl, by ring, by ring⟩

lemma Tri.rot (h : Tri x y z a b c) : Tri y z x a b c := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨by ring, by ring, by ring⟩

lemma Tri.root (h : Tri x y z a b c) : x^3 = a*x^2 - b*x + c := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  ring

lemma rootsQ (A B C : ℚ) : ∃ x y z : ℂ, Tri x y z A B C := by
  let f : Cubic ℚ := ⟨1,-A,B,-C⟩
  have h : f.a ≠ 0 := one_ne_zero
  obtain ⟨x,y,z,he⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := Rat.castHom ℂ) h).mp (IsAlgClosed.splits _)
  refine ⟨x,y,z,?_,?_,?_⟩
  · apply neg_injective
    simpa [f] using (Cubic.b_eq_three_roots h he).symm
  · simpa [f] using (Cubic.c_eq_three_roots h he).symm
  · simpa [f] using (Cubic.d_eq_three_roots h he).symm

lemma Tri.recursion (h : Tri x y z a b c) (n : ℕ) :
    x^(n+3)+y^(n+3)+z^(n+3) =
      a*(x^(n+2)+y^(n+2)+z^(n+2)) - b*(x^(n+1)+y^(n+1)+z^(n+1)) +
      c*(x^n+y^n+z^n) := by
  simp only [pow_add, h.root, h.rot.root, h.rot.rot.root]
  ring

lemma ind3 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : ∀ n, P n → P (n+1) → P (n+2) → P (n+3)) (n : ℕ) : P n := by
  suffices P n ∧ P (n+1) ∧ P (n+2) from this.1
  induction n with
  | zero => exact ⟨h0,h1,h2⟩
  | succ n ih => exact ⟨ih.2.1, ih.2.2, h3 n ih.1 ih.2.1 ih.2.2⟩

lemma Tri.sum {A B C : ℚ} (h : Tri x y z A B C) (n : ℕ) :
    x^n+y^n+z^n = (p A B C n : ℂ) := by
  induction n using ind3 with
  | h0 => norm_num [p]
  | h1 => simpa [p] using h.1
  | h2 =>
    rw [p]; push_cast
    rw [← h.1, ← h.2.1]
    ring
  | h3 n h0 h1 h2 =>
    rw [h.recursion, h0, h1, h2]
    conv_rhs => rw [p]
    push_cast
    rfl

lemma Tri.power {A B C : ℚ} (h : Tri x y z A B C) (n : ℕ) :
    Tri (x^n) (y^n) (z^n) (p A B C n) (p B (A*C) (C^2) n) ((C:ℂ)^n) := by
  have hd : Tri (x*y) (x*z) (y*z) B (↑(A*C : ℚ)) (↑(C^2 : ℚ)) := by
    push_cast
    exact h.dual
  exact ⟨h.sum n, by simpa only [mul_pow] using hd.sum n,
    by rw [← mul_pow, ← mul_pow, h.2.2]⟩

/-- 归一化后，三次幂的乘积为 D³，二次对称函数多出因子 D。 -/
lemma Tri.scale (h : Tri x y z a b c) (hc : c ≠ 0) (d : ℂ) :
    Tri (d/c*x^3) (d/c*y^3) (d/c*z^3)
      (d*(a^3/c)-3*(d*(a*b/c))+3*d)
      (d*(d*(b^3/c^2)-3*(d*(a*b/c))+3*d)) (d^3) := by
  refine ⟨?_,?_,?_⟩
  · field_simp
    obtain ⟨rfl,rfl,rfl⟩ := h
    ring
  · field_simp
    obtain ⟨rfl,rfl,rfl⟩ := h
    ring
  · rw [show d/c*x^3*(d/c*y^3)*(d/c*z^3) = (d/c*(x*y*z))^3 by ring,
      h.2.2, div_mul_cancel₀ _ hc]

/-- 整数递推给出幂和及其模 D 的剩余类。 -/
lemma Tri.integral {A B D : ℤ} (h : Tri x y z A ((D:ℂ)*B) ((D:ℂ)^3)) (n : ℕ) :
    ∃ u : ℤ, x^n+y^n+z^n = u ∧ (0 < n → D ∣ u - A^n) := by
  induction n using ind3 with
  | h0 => exact ⟨3, by norm_num, by omega⟩
  | h1 => exact ⟨A, by simpa using h.1, by simp⟩
  | h2 =>
    refine ⟨A^2-2*D*B, ?_, fun _ => ⟨-2*B, by ring⟩⟩
    push_cast
    rw [← h.1, mul_assoc (2 : ℂ), ← h.2.1]
    ring
  | h3 n h0 h1 h2 =>
    obtain ⟨u,hu,_⟩ := h0
    obtain ⟨v,hv,_⟩ := h1
    obtain ⟨w,hw,hw'⟩ := h2
    refine ⟨A*w-D*B*v+D^3*u, ?_, ?_⟩
    · rw [h.recursion, hu, hv, hw]
      push_cast
      rfl
    · intro _
      obtain ⟨j,hj⟩ := hw' (by omega)
      exact ⟨A*j-B*v+D^2*u, by rw [pow_succ A (n+2)]; linear_combination A*hj⟩

lemma int_of_pow {q : ℚ} {n : ℕ} (hn : 0 < n) {u : ℤ} (h : q^n = u) :
    ∃ k : ℤ, (k : ℚ) = q := by
  have h' : IsIntegral ℤ (q^n) := by
    rw [h]
    exact isIntegral_algebraMap
  simpa using IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn h'

lemma primitive (s t w : ℚ) (he : w^3 = s*t) :
    ∃ (D : ℕ) (S T W : ℤ), 0 < D ∧ (S:ℚ) = D*s ∧ (T:ℚ) = D*t ∧ (W:ℚ) = D*w ∧
      W^3 = D*S*T ∧
      ∀ q : ℕ, q.Prime → q ∣ D → (q:ℤ) ∣ S → ¬ (q:ℤ) ∣ T := by
  classical
  let P := fun d : ℕ => 0 < d ∧ ∃ i j k : ℤ,
    (i:ℚ) = d*s ∧ (j:ℚ) = d*t ∧ (k:ℚ) = d*w
  have hex : ∃ d, P d := by
    refine ⟨s.den*t.den*w.den, Nat.mul_pos (Nat.mul_pos s.den_pos t.den_pos) w.den_pos,
      s.num*t.den*w.den, (s.den:ℤ)*t.num*w.den, (s.den:ℤ)*t.den*w.num, ?_, ?_, ?_⟩
    all_goals push_cast; simp only [← Rat.mul_den_eq_num]; ring
  let D := Nat.find hex
  obtain ⟨hd,S,T,W,hs,ht,hw⟩ := (Nat.find_spec hex : P D)
  have hw3 : W^3 = (D:ℤ)*S*T := by
    have eq : (W:ℚ)^3 = (D:ℚ)*S*T := by rw [hw,hs,ht,mul_pow,he]; ring
    exact_mod_cast eq
  refine ⟨D,S,T,W,hd,hs,ht,hw,hw3,?_⟩
  intro q hq qd qs qt
  have qp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have qw : (q:ℤ) ∣ W :=
    qp.dvd_of_dvd_pow (show (q:ℤ) ∣ W^3 by
      rw [hw3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast qd) _) _)
  obtain ⟨d,hD⟩ := qd
  obtain ⟨i,hi⟩ := qs
  obtain ⟨j,hj⟩ := qt
  obtain ⟨k,hk⟩ := qw
  have hp : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hD; omega)
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hP : P d := by
    change Nat.find hex = q * d at hD
    rw [hD,hi] at hs
    rw [hD,hj] at ht
    rw [hD,hk] at hw
    push_cast at hs ht hw
    exact ⟨hp,i,j,k, mul_left_cancel₀ hq' (hs.trans (mul_assoc _ _ _)),
      mul_left_cancel₀ hq' (ht.trans (mul_assoc _ _ _)), mul_left_cancel₀ hq' (hw.trans (mul_assoc _ _ _))⟩
  have hmin : D ≤ d := Nat.find_min' hex hP
  exact (not_lt_of_ge hmin) (hD.symm ▸ (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hp : d < q*d))

lemma Tri.scaled_power {A B C : ℚ} (h : Tri x y z A B C)
    (hc : C ≠ 0) {n : ℕ} (hp : p A B C n = 0) (d : ℂ) :
    let f := fun r : ℂ => d/(C:ℂ)*r^3
    let u := d^n*((p B (A*C) (C^2) n : ℂ)^3 / ((C:ℂ)^n)^2)
    Tri (f x ^ n) (f y ^ n) (f z ^ n) (3*d^n) (d^n*(u+3*d^n)) ((d^n)^3) ∧
    Tri ((d/(C:ℂ)^2*(x*y)^3)^n)
      ((d/(C:ℂ)^2*(x*z)^3)^n) ((d/(C:ℂ)^2*(y*z)^3)^n)
      (u+3*d^n) (d^n*(3*d^n)) ((d^n)^3) := by
  have H := h.power n
  rw [hp, Rat.cast_zero] at H
  have hn : (C:ℂ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc)
  constructor
  · have h1 := H.scale hn (d^n)
    simp only [zero_pow (by decide : 3 ≠ 0), zero_div, zero_mul, mul_zero, sub_zero, zero_add] at h1
    simpa only [mul_pow, div_pow, ← pow_mul, Nat.mul_comm 3 n] using h1
  · have h1 := H.dual.scale (pow_ne_zero 2 hn) (d^n)
    simp only [zero_mul, zero_pow (by decide : 3 ≠ 0), zero_div, mul_zero, sub_zero, zero_add] at h1
    simpa only [mul_pow, div_pow, ← pow_mul, Nat.mul_comm 3 n, Nat.mul_comm 2 n] using h1

lemma Tri.scaled_int {X Y Z : ℂ} {A B D : ℤ}
    (hi : Tri x y z A ((D:ℂ)*B) ((D:ℂ)^3))
    (hi' : Tri X Y Z B ((D:ℂ)*A) ((D:ℂ)^3))
    {n : ℕ} (hn : 0 < n) {u b c e f : ℂ}
    (hp : Tri (x^n) (y^n) (z^n) (3*(D:ℂ)^n) b c)
    (hp' : Tri (X^n) (Y^n) (Z^n) (u+3*(D:ℂ)^n) e f)
    (hprim : ∀ q : ℕ, q.Prime → (q:ℤ) ∣ D → (q:ℤ) ∣ A → ¬ (q:ℤ) ∣ B) :
    ∃ U : ℤ, (U:ℂ) = u ∧ Nat.Coprime U.natAbs D.natAbs := by
  obtain ⟨v,hv,hv'⟩ := hi.integral n
  obtain ⟨w,hw,hw'⟩ := hi'.integral n
  have ev : v = 3*D^n := by exact_mod_cast hv.symm.trans hp.1
  refine ⟨w-3*D^n, ?_, Nat.coprime_of_dvd ?_⟩
  · push_cast
    rw [← hw,hp'.1]
    ring
  intro q hq hU hD
  have qd := Int.natCast_dvd.mpr hD
  have qp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have qv : (q:ℤ) ∣ 3*D^n := dvd_mul_of_dvd_right (dvd_pow qd hn.ne') _
  have qw := (dvd_sub_left qv).mp (Int.natCast_dvd.mpr hU)
  exact hprim q hq qd (qp.dvd_of_dvd_pow ((dvd_sub_right (ev.symm ▸ qv)).mp (qd.trans (hv' hn))))
    (qp.dvd_of_dvd_pow ((dvd_sub_right qw).mp (qd.trans (hw' hn))))

lemma primitive_shift {D : ℕ} {S T W : ℤ} (hw : W^3 = (D:ℤ)*S*T)
    (h : ∀ q : ℕ, q.Prime → q ∣ D → (q:ℤ) ∣ S → ¬ (q:ℤ) ∣ T) :
    ∀ q : ℕ, q.Prime → (q:ℤ) ∣ D → (q:ℤ) ∣ S-3*W+3*D → ¬ (q:ℤ) ∣ T-3*W+3*D := by
  intro q hq hD hS hT
  have qw : (q:ℤ) ∣ W :=
    (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (show (q:ℤ) ∣ W^3 by
      rw [hw]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD _) _)
  have aux : ∀ k : ℤ, (q:ℤ) ∣ k-3*W+3*D → (q:ℤ) ∣ k := by
    intro k hk
    exact (dvd_sub_left (dvd_mul_of_dvd_right qw _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_right hD _)).mp hk)
  exact h q hq (by exact_mod_cast hD) (aux S hS) (aux T hT)

def disc {R : Type} [CommRing R] (a b c : R) :=
  a^2*b^2 - 4*b^3 - 4*a^3*c + 18*a*b*c - 27*c^2

lemma Tri.disc_eq (h : Tri x y z a b c) :
    disc a b c = ((x-y)*(x-z)*(y-z))^2 := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  unfold disc
  ring

lemma remainderQ (A B C : ℚ) (n : ℕ) :
    ∃ r s t : ℚ, ∀ x : ℂ, x^3 = A*x^2 - B*x + C →
      x^n = (r:ℂ)*x^2 + s*x + t := by
  induction n with
  | zero => exact ⟨0,0,1, by simp⟩
  | succ n ih =>
    obtain ⟨r,s,t,h⟩ := ih
    refine ⟨r*A+s,t-r*B,r*C,?_⟩
    intro x hx
    rw [pow_succ, h x hx]
    push_cast
    linear_combination (r:ℂ)*hx

lemma Tri.delta (h : Tri x y z a b c) {r s t X Y Z : ℂ}
    (hx : X = r*x^2+s*x+t) (hy : Y = r*y^2+s*y+t) (hz : Z = r*z^2+s*z+t) :
    (X-Y)*(X-Z)*(Y-Z) = ((x-y)*(x-z)*(y-z)) *
      ((r*a+s)^3 - r*a*(r*a+s)^2 + r^2*b*(r*a+s) - r^3*c) := by
  have h1 : X-Y = (x-y)*(r*(x+y)+s) := by rw [hx,hy]; ring
  have h2 : X-Z = (x-z)*(r*(x+z)+s) := by rw [hx,hz]; ring
  have h3 : Y-Z = (y-z)*(r*(y+z)+s) := by rw [hy,hz]; ring
  have h4 : (r*(x+y)+s)*(r*(x+z)+s)*(r*(y+z)+s) =
      (r*a+s)^3 - r*a*(r*a+s)^2 + r^2*b*(r*a+s) - r^3*c := by
    obtain ⟨rfl,rfl,rfl⟩ := h
    ring
  rw [h1,h2,h3,←h4]
  ring

lemma Tri.disc_power {A B C : ℚ} (h : Tri x y z A B C) (n : ℕ) :
    ∃ q : ℚ, disc (p A B C n) (p B (A*C) (C^2) n) (C^n) = disc A B C * q^2 := by
  obtain ⟨r,s,t,hr⟩ := remainderQ A B C n
  refine ⟨(r*A+s)^3 - r*A*(r*A+s)^2 + r^2*B*(r*A+s) - r^3*C, ?_⟩
  apply (Rat.cast_injective (α := ℂ))
  simp only [disc, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  have he := (h.power n).disc_eq
  have hd := h.disc_eq
  unfold disc at he hd
  rw [he, hd, h.delta (hr _ h.root) (hr _ h.rot.root) (hr _ h.rot.rot.root), mul_pow]

def deltaInt (D : ℕ) (S T W : ℤ) : ℤ :=
  W^2 - 4*D*T - 4*D*S + 18*D*W - 27*(D:ℤ)^2

lemma square_abs {V K : ℤ} {d : ℕ} {q : ℚ}
    (h : (V:ℚ) = K * d * q^2) :
    ∃ k : ℕ, V.natAbs * max K.natAbs 1 * d = k^2 := by
  by_cases hz : K = 0
  · simp [hz] at h
    exact ⟨0, by simp [h]⟩
  rw [max_eq_left (Int.natAbs_pos.mpr hz)]
  have h' : ((K:ℚ)*d*q)^2 = (↑(V*K*d : ℤ) : ℚ) := by
    push_cast; rw [h]; ring
  obtain ⟨k,hk⟩ := int_of_pow (by decide) h'
  rw [← hk] at h'
  have he : k^2 = V*K*d := by exact_mod_cast h'
  exact ⟨k.natAbs, by simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs he.symm⟩

lemma cube_abs {U L : ℤ} {n : ℕ} {q : ℚ}
    (h : (U:ℚ)*L^n = q^3) :
    ∃ m : ℕ, U.natAbs * L.natAbs^n = m^3 := by
  have h' : q^3 = (↑(U*L^n : ℤ) : ℚ) := by push_cast; exact h.symm
  obtain ⟨m,hm⟩ := int_of_pow (by decide) h'
  rw [← hm] at h'
  have he : m^3 = U*L^n := by exact_mod_cast h'
  exact ⟨m.natAbs, by simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs he.symm⟩

lemma twists {A B C : ℚ} (hc : C ≠ 0) (hab : A ≠ 0 ∨ B ≠ 0)
    {n D : ℕ} (hd : 0 < D) {S T W U V : ℤ}
    (hs : (S:ℚ) = D*(A^3/C)) (ht : (T:ℚ) = D*(B^3/C^2)) (hw : (W:ℚ) = D*(A*B/C))
    {P : ℚ} (hu : (U:ℚ) = (D:ℚ)^n*(P^3/(C^n)^2))
    (hv : V = -4*U-27*(D:ℤ)^n)
    (hq : ∃ q : ℚ, disc 0 P (C^n) = disc A B C * q^2) :
    (∃ J : ℕ, 0 < J ∧ J ≤ (max D (max S.natAbs T.natAbs))^2 ∧
      ∃ m : ℕ, U.natAbs * J^n = m^3) ∧
    (∃ k : ℕ, V.natAbs * max (deltaInt D S T W).natAbs 1 * D^n = k^2) := by
  have hd' : (D:ℚ) ≠ 0 := by positivity
  constructor
  · rcases hab with ha|hb
    · have hs' : S ≠ 0 := by intro h; simp [h,hd',ha,hc] at hs
      refine ⟨((D:ℤ)*S).natAbs, Int.natAbs_pos.mpr (mul_ne_zero (by omega) hs'), ?_,
        cube_abs (q := ((D:ℚ)*A/C)^n*P) ?_⟩
      · rw [Int.natAbs_mul, Int.natAbs_natCast, sq]
        exact Nat.mul_le_mul (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · push_cast
        rw [hu,hs]
        simp only [div_pow, mul_pow, ← pow_mul, Nat.mul_comm 3 n]
        field_simp
        ring
    · have ht' : T ≠ 0 := by intro h; simp [h,hd',hb,hc] at ht
      refine ⟨(T^2).natAbs, Int.natAbs_pos.mpr (pow_ne_zero _ ht'), ?_,
        cube_abs (q := ((D:ℚ)*B^2/C^2)^n*P) ?_⟩
      · rw [Int.natAbs_pow]
        exact Nat.pow_le_pow_left (le_trans (le_max_right _ _) (le_max_right _ _)) 2
      · push_cast
        rw [hu,ht]
        simp only [div_pow, mul_pow, ← pow_mul, Nat.mul_comm 2 n]
        field_simp
        ring
  · obtain ⟨q,hq⟩ := hq
    have hk : (deltaInt D S T W : ℚ) = (D:ℚ)^2 * disc A B C / C^2 := by
      unfold deltaInt disc
      push_cast
      rw [hs,ht,hw]
      field_simp
    apply square_abs (q := C*q/((D:ℚ)*C^n))
    rw [hv,hk]
    push_cast
    rw [hu]
    have he : -4*P^3-27*(C^n)^2 = disc A B C*q^2 := by
      simpa [disc] using hq
    calc
      _ = (D:ℚ)^n * (-4*P^3-27*(C^n)^2) / (C^n)^2 := by field_simp
      _ = _ := by rw [he]; field_simp

lemma Tri.norm_bound (h : Tri x y z a b c) :
    ‖x‖ ≤ 1 + ‖a‖ + ‖b‖ + ‖c‖ := by
  by_cases hx : ‖x‖ ≤ 1
  · exact hx.trans (by have := norm_nonneg a; have := norm_nonneg b; have := norm_nonneg c; linarith)
  have h1 : 1 ≤ ‖x‖ := le_of_not_ge hx
  have h2 : ‖x‖ ≤ ‖x‖^2 := by nlinarith
  have h3 : ‖x‖^3 ≤ ‖a‖*‖x‖^2 + ‖b‖*‖x‖ + ‖c‖ := by
    rw [← norm_pow, h.root, ← norm_pow, ← norm_mul, ← norm_mul]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ‖x‖^2)
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg b),
    mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg c)]

lemma Tri.all_bounds (h : Tri x y z a b c) {r : ℝ}
    (hr : 1 + ‖a‖ + ‖b‖ + ‖c‖ ≤ r) : ‖x‖ ≤ r ∧ ‖y‖ ≤ r ∧ ‖z‖ ≤ r :=
  ⟨h.norm_bound.trans hr,h.rot.norm_bound.trans hr,h.rot.rot.norm_bound.trans hr⟩

lemma norm_triple {n : ℕ} {s : ℤ} {r : ℝ} {e : ℂ}
    (hs : (s:ℂ) = e*(x+y+z)^3)
    (h : ‖(e*x^3)^n‖ ≤ r ∧ ‖(e*y^3)^n‖ ≤ r ∧ ‖(e*z^3)^n‖ ≤ r) :
    (s.natAbs:ℝ)^n ≤ 27^n*r := by
  let m := max ‖x‖ (max ‖y‖ ‖z‖)
  have hm : ‖x+y+z‖ ≤ 3*m := by
    have h1 : ‖x‖ ≤ m := le_max_left _ _
    have h2 : ‖y‖ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : ‖z‖ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith [norm_add_le x y, norm_add_le (x+y) z]
  simp only [norm_pow,norm_mul] at h
  have h' : (‖e‖*m^3)^n ≤ r := by
    unfold m
    rcases max_choice ‖x‖ (max ‖y‖ ‖z‖) with h1|h1 <;> rw [h1]
    · exact h.1
    rcases max_choice ‖y‖ ‖z‖ with h2|h2 <;> rw [h2]
    · exact h.2.1
    · exact h.2.2
  rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, hs, norm_mul, norm_pow]
  calc
    _ ≤ (‖e‖*(3*m)^3)^n := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm _) (norm_nonneg _)) _
    _ = 27^n * (‖e‖*m^3)^n := by rw [← mul_pow]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)

lemma heights {A B C : ℚ} (h : Tri x y z A B C) (hc : C ≠ 0)
    {n D : ℕ} (hp : p A B C n = 0) (hd : 0 < D)
    {S T U : ℤ} (hs : (S:ℚ) = D*(A^3/C)) (ht : (T:ℚ) = D*(B^3/C^2))
    (hu : (U:ℚ) = (D:ℚ)^n*((p B (A*C) (C^2) n)^3/(C^n)^2)) :
    (max D (max S.natAbs T.natAbs))^n ≤ 27^n*(10*(max (D^n) U.natAbs)^3) := by
  let H := max (D^n) U.natAbs
  have hu' : (U:ℂ) = (D:ℂ)^n*((p B (A*C) (C^2) n:ℂ)^3/((C:ℂ)^n)^2) := by
    exact_mod_cast hu
  have HH := h.scaled_power hc hp D
  dsimp only at HH
  rw [← hu'] at HH
  have hx : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from le_trans (by positivity : 0 < D^n) (le_max_left _ _))
  have hd1 : (D:ℝ)^n ≤ H := by exact_mod_cast (le_max_left (D^n) U.natAbs)
  have hu1 : ‖(U:ℂ)‖ ≤ H := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right (D^n) U.natAbs
  have hd2 : ‖3*(D:ℂ)^n‖ ≤ 3*(H:ℝ) := by
    rw [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
    gcongr
  have hu2 : ‖(U:ℂ)+3*(D:ℂ)^n‖ ≤ 4*(H:ℝ) := by
    linarith [norm_add_le (U:ℂ) (3*(D:ℂ)^n)]
  have hb : ∀ a b : ℂ, ‖a‖ ≤ 4*(H:ℝ) → ‖b‖ ≤ 4*(H:ℝ) →
      1 + ‖a‖ + ‖(D:ℂ)^n*b‖ + ‖((D:ℂ)^n)^3‖ ≤ 10*(H:ℝ)^3 := by
    intro a b ha hb
    simp only [norm_mul,norm_pow,Complex.norm_natCast]
    have hh := mul_le_mul hd1 hb (norm_nonneg _) (by positivity)
    have h2 : (H:ℝ) ≤ (H:ℝ)^2 := by nlinarith
    have h3 : (H:ℝ)^2 ≤ (H:ℝ)^3 := by nlinarith
    linarith [pow_le_pow_left₀ (by positivity) hd1 3]
  have h3 : ‖3*(D:ℂ)^n‖ ≤ 4*(H:ℝ) := by linarith
  have hl := HH.1.all_bounds (hb _ _ h3 hu2)
  have hr := HH.2.all_bounds (hb _ _ hu2 h3)
  have hs' : (S:ℂ) = (D:ℂ)/C*(x+y+z)^3 := by
    rw [h.1, div_mul_eq_mul_div, mul_div_assoc]
    exact_mod_cast hs
  have ht' : (T:ℂ) = (D:ℂ)/(C:ℂ)^2*(x*y+x*z+y*z)^3 := by
    rw [h.2.1, div_mul_eq_mul_div, mul_div_assoc]
    exact_mod_cast ht
  have hs1 : S.natAbs^n ≤ 27^n*(10*H^3) := by exact_mod_cast norm_triple hs' hl
  have ht1 : T.natAbs^n ≤ 27^n*(10*H^3) := by exact_mod_cast norm_triple ht' hr
  have hd3 : D^n ≤ 27^n*(10*H^3) := by
    have hp' : 0 < H := (show 0 < D^n by positivity).trans_le (le_max_left _ _)
    exact (le_max_left _ _).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) H).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans (Nat.le_mul_of_pos_left _ (by positivity))))
  rcases max_choice D (max S.natAbs T.natAbs) with he|he <;> rw [he]
  · exact hd3
  rcases max_choice S.natAbs T.natAbs with he|he <;> rw [he]
  · exact hs1
  · exact ht1

lemma disc_bound {D B : ℕ} {S T W : ℤ} (hd : 0 < D) (hD : D ≤ B)
    (hS : S.natAbs ≤ B) (hT : T.natAbs ≤ B) (hW : W.natAbs ≤ B) :
    max (deltaInt D S T W).natAbs 1 ≤ 54*B^2 := by
  have hb := hd.trans_le hD
  apply max_le _ (show 0 < 54 * B^2 by positivity)
  unfold deltaInt
  refine (Int.natAbs_sub_le _ _).trans ?_
  refine Nat.add_le_add_right (Int.natAbs_add_le _ _) _ |>.trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) _) _).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  change W.natAbs^2 + 4*D*T.natAbs + 4*D*S.natAbs + 18*D*W.natAbs + 27*D^2 ≤ _
  calc
    _ ≤ B^2 + 4*B*B + 4*B*B + 18*B*B + 27*B^2 := by gcongr
    _ = _ := by ring

def cutoff (C : ℕ) := (27 * (10 * (C*54^42)^3 + 1))^2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma growth {n D B J G C H : ℕ} (hn : 1260 ≤ n)
    (hb : 0 < B) (hd : D ≤ B) (hj : J ≤ B^2) (hg : G ≤ 54 * B^2)
    (h : B^n ≤ 27^n * (10*H^3)) (h' : H ≤ C * (D*J*G)^42) :
    B ≤ cutoff C := by
  let F := 10 * (C*54^42)^3 + 1
  have h1 : H ≤ C * (54*B^5)^42 := by
    apply h'.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    calc
      _ ≤ B*B^2*(54*B^2) := by gcongr
      _ = _ := by ring
  have h2 : B^n ≤ (27*F)^n * B^630 := by
    calc
      _ ≤ _ := h
      _ ≤ 27^n * (10*(C*(54*B^5)^42)^3) := by gcongr
      _ = 27^n * (10*(C*54^42)^3 * B^630) := by ring
      _ ≤ 27^n * (F^n * B^630) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        exact (Nat.le_succ _).trans (Nat.le_self_pow (by omega : n ≠ 0) F)
      _ = _ := by rw [mul_pow, mul_assoc]
  apply (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb n)
  calc
    _ = (B^n)^2 := by ring
    _ ≤ ((27*F)^n * B^630)^2 := Nat.pow_le_pow_left h2 _
    _ = (cutoff C)^n * B^1260 := by
      change _ = ((27*F)^2)^n * B^1260
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hn)

def Estimate (C : ℕ) : Prop :=
  ∀ (n D J G : ℕ) (U V : ℤ),
    0 < D → 0 < J → 0 < G → Nat.Coprime U.natAbs D →
    4 * U + 27 * (D : ℤ) ^ n + V = 0 →
    (∃ m : ℕ, U.natAbs * J ^ n = m ^ 3) →
    (∃ k : ℕ, V.natAbs * G * D ^ n = k ^ 2) →
    max (D ^ n) U.natAbs ≤ C * (D * J * G) ^ 42

set_option maxHeartbeats 1600000 in
lemma bounded {K : ℕ} (estimate : Estimate K) {A B C : ℚ} (hc : C ≠ 0) (hab : A ≠ 0 ∨ B ≠ 0)
    {n : ℕ} (hn : 1260 ≤ n) (hp : p A B C n = 0) :
    ∃ (D : ℕ) (S T W : ℤ), 0 < D ∧ D ≤ cutoff K ∧
      S.natAbs ≤ cutoff K ∧ T.natAbs ≤ cutoff K ∧ W.natAbs ≤ cutoff K ∧
      (S:ℚ) = D*(A^3/C) ∧ (T:ℚ) = D*(B^3/C^2) ∧ (W:ℚ) = D*(A*B/C) := by
  obtain ⟨D,S,T,W,hd,hs,ht,hw,hw3,prim⟩ := primitive (A^3/C) (B^3/C^2) (A*B/C)
    (by field_simp)
  obtain ⟨x,y,z,h⟩ := rootsQ A B C
  have hc' : (C:ℂ) ≠ 0 := by exact_mod_cast hc
  have hs' : (S:ℂ) = (D:ℂ)*((A:ℂ)^3/C) := by exact_mod_cast hs
  have ht' : (T:ℂ) = (D:ℂ)*((B:ℂ)^3/(C:ℂ)^2) := by exact_mod_cast ht
  have hw' : (W:ℂ) = (D:ℂ)*((A:ℂ)*B/C) := by exact_mod_cast hw
  let a := S - 3*W + 3*(D:ℤ)
  let b := T - 3*W + 3*(D:ℤ)
  let f := fun r : ℂ => (D:ℂ)/C*r^3
  let g := fun r : ℂ => (D:ℂ)/(C:ℂ)^2*r^3
  have hi : Tri (f x) (f y) (f z) a (↑(D:ℤ)*(b:ℂ)) ((↑(D:ℤ):ℂ)^3) := by
    dsimp [a,b]
    push_cast
    rw [hs',ht',hw']
    exact h.scale hc' D
  have hj : Tri (g (x*y)) (g (x*z)) (g (y*z)) b (↑(D:ℤ)*(a:ℂ)) ((↑(D:ℤ):ℂ)^3) := by
    have h1 := h.dual.scale (pow_ne_zero 2 hc') D
    rw [show (B:ℂ)*((A:ℂ)*C)/(C:ℂ)^2 = (A:ℂ)*B/C by field_simp,
        show ((A:ℂ)*C)^3/((C:ℂ)^2)^2 = (A:ℂ)^3/C by field_simp] at h1
    dsimp [a,b]
    push_cast
    rw [hs',ht',hw']
    exact h1
  obtain ⟨hpn,hpn'⟩ := h.scaled_power hc hp (↑(D:ℤ))
  obtain ⟨U,hu,hco⟩ := hi.scaled_int hj (by omega : 0 < n)
    (by simpa only [f,Int.cast_natCast] using hpn)
    (by simpa only [g,Int.cast_natCast] using hpn') (primitive_shift hw3 prim)
  let P := p B (A*C) (C^2) n
  have hU : (U:ℚ) = (D:ℚ)^n*(P^3/(C^n)^2) := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    simpa only [Int.cast_natCast] using hu
  let V := -4*U-27*(D:ℤ)^n
  have hq := h.disc_power n
  rw [hp] at hq
  obtain ⟨⟨J,hJ,hJ',hm⟩,hk⟩ := twists hc hab hd hs ht hw hU (show V = _ from rfl) hq
  let M := max D (max S.natAbs T.natAbs)
  have hD : D ≤ M := le_max_left _ _
  have hS : S.natAbs ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT : T.natAbs ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hW : W.natAbs ≤ M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← Int.natAbs_pow, hw3, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hD hS) hT).trans (by ring_nf; exact le_rfl)
  rw [Int.natAbs_natCast] at hco
  have hh := estimate n D J (max (deltaInt D S T W).natAbs 1) U V hd hJ (by omega)
    hco (by unfold V; ring) hm hk
  have hm' : M ≤ cutoff K := growth hn (hd.trans_le hD) hD hJ' (disc_bound hd hD hS hT hW)
    (heights h hc hp hd hs ht hU) hh
  exact ⟨D,S,T,W,hd,hD.trans hm', hS.trans hm', hT.trans hm', hW.trans hm',hs,ht,hw⟩

lemma ratio {n : ℕ} (hn : 0 < n) (h : x^n+y^n = 0) (hy : y ≠ 0) :
    IsIntegral ℤ (x/y) ∧ ‖x/y‖ = 1 := by
  have hp : (x/y)^n = -1 := by
    rw [div_pow, eq_neg_of_add_eq_zero_left h, neg_div, div_self (pow_ne_zero n hy)]
  constructor
  · apply IsIntegral.of_pow hn
    rw [hp]
    exact isIntegral_one.neg
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, hp, norm_neg, norm_one]

lemma two_roots {A B : ℚ} (hb : B ≠ 0) {n : ℕ} (hn : 0 < n)
    (h : x+y = A) (g : x*y = B) (hp : x^n+y^n = 0) :
    ∃ k : ℤ, k.natAbs ≤ 4 ∧ (k:ℚ) = A^2/B := by
  have hx : x ≠ 0 := left_ne_zero_of_mul (show x*y ≠ 0 by rw [g]; exact_mod_cast hb)
  have hy : y ≠ 0 := right_ne_zero_of_mul (show x*y ≠ 0 by rw [g]; exact_mod_cast hb)
  obtain ⟨hi,hn1⟩ := ratio hn hp hy
  obtain ⟨hj,hn2⟩ := ratio hn ((add_comm _ _).trans hp) hx
  have he : (↑(A^2/B : ℚ) : ℂ) = x/y + y/x + (2:ℕ) := by
    push_cast
    rw [← h, ← g]
    field_simp
    ring
  have hi' : IsIntegral ℤ (A^2/B) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    change IsIntegral ℤ (↑(A^2/B : ℚ) : ℂ)
    rw [he]
    exact (hi.add hj).add (isIntegral_natCast 2)
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  change (k:ℚ) = _ at hk
  refine ⟨k,?_,hk⟩
  rw [← hk,Rat.cast_intCast] at he
  have hle : ‖(k:ℂ)‖ ≤ 4 := by
    rw [he]
    have h2 := norm_add_le (x/y + y/x) ((2:ℕ):ℂ)
    rw [Complex.norm_natCast] at h2
    norm_num at h2
    linarith [norm_add_le (x/y) (y/x)]
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at hle
  exact_mod_cast hle

lemma edge {A B : ℚ} (hb : B ≠ 0) {n : ℕ} (hn : 0 < n) (hp : p A B 0 n = 0) :
    ∃ k : ℤ, k.natAbs ≤ 4 ∧ (k:ℚ) = A^2/B := by
  obtain ⟨x,y,z,h⟩ := rootsQ A B 0
  have hs := h.sum n
  rw [hp, Rat.cast_zero] at hs
  obtain ⟨ha,hb',hc⟩ := h
  rw [Rat.cast_zero,mul_eq_zero,mul_eq_zero] at hc
  rcases hc with (rfl|rfl)|rfl
  · simp only [zero_pow hn.ne',zero_mul,zero_add] at ha hb' hs
    exact two_roots hb hn ha hb' hs
  · simp only [zero_pow hn.ne',mul_zero,zero_mul,zero_add,add_zero] at ha hb' hs
    exact two_roots hb hn ha hb' hs
  · simp only [zero_pow hn.ne',mul_zero,add_zero] at ha hb' hs
    exact two_roots hb hn ha hb' hs

lemma weighted {A B C u v w t : ℚ} (ht : t ≠ 0) (ha : A = t*u)
    (hb : B = t^2*v) (hc : C = t^3*w) : SamePoint (u,v,w) (A,B,C) := by
  refine ⟨t,by exact_mod_cast ht,?_,?_,?_⟩
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hc

lemma axis (r : ℚ) (hr : r ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ t : ℂ, t ≠ 0 ∧ t^n = r := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (r:ℂ) hn
  refine ⟨t,fun he => ?_,ht⟩
  rw [he,zero_pow hn.ne'] at ht
  exact hr (by exact_mod_cast ht.symm)

end FermatSym

open FermatSym

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_mo_338173_c2_R1.H3 := by
  intro K hK
  let M := max 4 (cutoff K)
  let I := Set.Icc (-(M:ℤ)) (M:ℤ)
  let R : Set ℚ := (fun p : ℤ × ℤ => (p.1:ℚ)/p.2) '' (I ×ˢ I)
  have fi : I.Finite := Set.finite_Icc _ _
  have fr : R.Finite := (fi.prod fi).image _
  have mem : ∀ i j : ℤ, i.natAbs ≤ M → j.natAbs ≤ M → (i:ℚ)/j ∈ R := by
    intro i j hi hj
    refine ⟨(i,j),?_,rfl⟩
    change (-(M:ℤ) ≤ i ∧ i ≤ M) ∧ (-(M:ℤ) ≤ j ∧ j ≤ M)
    omega
  have hm : 4 ≤ M := le_max_left _ _
  have hm' : cutoff K ≤ M := le_max_right _ _
  have r0 : (0:ℚ) ∈ R := by simpa using mem 0 1 (by simp) (by simp; omega)
  have r1 : (1:ℚ) ∈ R := by simpa using mem 1 1 (by simp; omega) (by simp; omega)
  refine ⟨1260,R ×ˢ R ×ˢ R,fr.prod (fr.prod fr),?_⟩
  rintro n hn ⟨A,B,C⟩ he hp
  change p A B C n = 0 at hp
  by_cases hc : C = 0
  · subst C
    by_cases hb : B = 0
    · subst B
      have ha : A ≠ 0 := fun h => he (by rw [h]; rfl)
      exact ⟨(1,0,0),⟨r1,r0,r0⟩,weighted ha (by simp) (by simp) (by simp)⟩
    by_cases ha : A = 0
    · subst A
      obtain ⟨t,ht,ht'⟩ := axis B hb 2 (by decide)
      exact ⟨(0,1,0),⟨r0,r1,r0⟩,t,ht,by simp,by simpa using ht'.symm,by simp⟩
    obtain ⟨k,hk,hk'⟩ := edge hb (by omega : 0 < n) hp
    have hr : 1/(k:ℚ) ∈ R := by simpa using mem 1 k (by simp; omega) (hk.trans hm)
    refine ⟨(1,1/(k:ℚ),0),⟨r1,hr,r0⟩,weighted ha (by simp) ?_ (by simp)⟩
    rw [hk']
    field_simp
  by_cases hab : A = 0 ∧ B = 0
  · obtain ⟨rfl,rfl⟩ := hab
    obtain ⟨t,ht,ht'⟩ := axis C hc 3 (by decide)
    exact ⟨(0,0,1),⟨r0,r0,r1⟩,t,ht,by simp,by simp,by simpa using ht'.symm⟩
  obtain ⟨D,S,T,W,hd,hd',hs,ht,hw,hs',ht',hw'⟩ := bounded hK hc (by tauto) hn hp
  have hmD : (D:ℤ).natAbs ≤ M := by rw [Int.natAbs_natCast]; omega
  have hdq : (D:ℚ) ≠ 0 := by positivity
  by_cases ha : A = 0
  · have hb : B ≠ 0 := fun h => hab ⟨ha,h⟩
    subst A
    have hr : (T:ℚ)/D ∈ R := by simpa using mem T D (ht.trans hm') hmD
    refine ⟨(0,(T:ℚ)/D,(T:ℚ)/D),⟨r0,hr,hr⟩,
      weighted (div_ne_zero hc hb) (by simp) ?_ ?_⟩
    · rw [ht']; field_simp
    · rw [ht']; field_simp
  have hr : (W:ℚ)/S ∈ R := mem W S (hw.trans hm') (hs.trans hm')
  have hr' : (D:ℚ)/S ∈ R := by simpa using mem D S hmD (hs.trans hm')
  refine ⟨(1,(W:ℚ)/S,(D:ℚ)/S),⟨r1,hr,hr'⟩,weighted ha (by simp) ?_ ?_⟩
  · rw [hw',hs']; field_simp
  · rw [hs']; field_simp
