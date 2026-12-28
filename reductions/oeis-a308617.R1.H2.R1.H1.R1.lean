import OMAReductions.R_oeis_a308617_R1_H2_R1

-- Credit: @kumagi
namespace OMA.R_oeis_a308617_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a308617

/-- A divided difference of the three reciprocal divisors, with the
common factor of the two spacings retained. -/
theorem curvature {a u v B : ℕ} (ha : a ∣ B) (hb : a+u ∣ B) (hc : a+u+v ∣ B) :
    a*(a+u)*(a+u+v)*u.gcd v ∣ B*u*v*(u+v) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨E,hE⟩ := hb
  obtain ⟨C,hC⟩ := hc
  let P := a*(a+u)*(a+u+v)
  let g := u.gcd v
  have gu : g ∣ u := Nat.gcd_dvd_left u v
  have gv : g ∣ v := Nat.gcd_dvd_right u v
  have he : P*((u+v)*E) + B*u*v*(u+v) = P*(v*A+u*C) := by
    have h1 : P*(v*A) = (a+u)*(a+u+v)*v*B := by rw [hA]; unfold P; ring
    have h2 : P*((u+v)*E) = a*(a+u+v)*(u+v)*B := by rw [hE]; unfold P; ring
    have h3 : P*(u*C) = a*(a+u)*u*B := by rw [hC]; unfold P; ring
    rw [mul_add P, h1, h2, h3]
    ring
  have hleft : P*g ∣ P*((u+v)*E) :=
    mul_dvd_mul_left _ (dvd_mul_of_dvd_left (Nat.dvd_add gu gv) _)
  apply (Nat.dvd_add_iff_right hleft).mpr
  rw [he]
  exact mul_dvd_mul_left _ (Nat.dvd_add (dvd_mul_of_dvd_left gv _) (dvd_mul_of_dvd_left gu _))

/-- Bounding the total spacing cuts the search for the left cofactor
from B down to less than D times the cube root of B/4. -/
theorem cutoff {a u v B D : ℕ} (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hspan : u+v < D) (h : a*(a+u)*(a+u+v)*u.gcd v ∣ B*u*v*(u+v)) :
    4*a^3 < B*D^3 := by
  have hg : 1 ≤ u.gcd v := Nat.gcd_pos_of_pos_left v hu
  have hprod := Nat.le_of_dvd (by positivity) h
  have h1 : a^3 ≤ a*(a+u)*(a+u+v)*u.gcd v := by
    calc
      a^3 = a*a*a*1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have h2 : 4*u*v ≤ (u+v)^2 := by nlinarith [sq_nonneg ((u : ℤ)-v)]
  calc
    _ ≤ 4*(B*u*v*(u+v)) := Nat.mul_le_mul_left _ (h1.trans hprod)
    _ = B*((4*u*v)*(u+v)) := by ring
    _ ≤ B*((u+v)^2*(u+v)) := by gcongr
    _ = B*(u+v)^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hspan (by decide)) hB

theorem ordered {s : Finset ℕ} (h : 2 < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x < y ∧ y < z := by
  obtain ⟨x,hx,hm⟩ := exists_min_image s id (card_pos.mp (by omega))
  have hn : 1 < (s.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,hy,hym⟩ := exists_min_image (s.erase x) id (card_pos.mp (by omega))
  obtain ⟨z,hz,hzy⟩ := exists_mem_ne hn y
  exact ⟨x,hx,y,(mem_erase.mp hy).2,z,(mem_erase.mp hz).2,
    lt_of_le_of_ne (hm y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm,
    lt_of_le_of_ne (hym z hz) hzy.symm⟩

theorem unscale {D L x : ℕ} (hd : 0 < D) (hx : 1 < x) (h : D ∣ x) (hl : x ∣ L) :
    ∃ a : ℕ, 0 < a ∧ x = D*a ∧ a ∣ L / D := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨s,rfl⟩ := hl
  refine ⟨a,Nat.pos_of_ne_zero (by intro e; simp [e] at hx), rfl, s, ?_⟩
  rw [mul_assoc, Nat.mul_div_cancel_left _ hd]

/-- A one-point forward prime bound on the grid. This involves no
repetitions, no prime-factor labels and no other divisors near a. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 2 ≤ e → 8 < p^e →
    let D := p^e
    let B := (Icc 1 D).lcm id / D
    ∀ a ∈ B.divisors, D < a → ∃ t : ℕ, t.Prime ∧ D*a < t ∧ t ≤ D*a + D^2

/-- Short patterns surviving the normalized divided-difference test.
Neither shifted cofactor is required to be a divisor. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → 2 ≤ e → 8 < p^e →
    let D := p^e
    let B := (Icc 1 D).lcm id / D
    ∀ a ∈ B.divisors, 4*a^3 < B*D^3 →
      ∀ u v : ℕ, 0 < u → 0 < v → u+v < min D a →
        ¬ p ∣ a*(a+u)*(a+u+v) →
        a*(a+u)*(a+u+v)*u.gcd v ∣ B*u*v*(u+v) →
        ∃ t : ℕ, t.Prime ∧ D*a < t ∧ t < D*(a+u+v)

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1_H2_R1.H1 := by
  intro forward short p e hp he hd i hi _ _ hcard
  let D := p^e
  let L := (Icc 1 D).lcm id
  let B := L / D
  let S := (Icc (i/2) (2*i)).filter (fun x => D ∣ x ∧ a088387 x = p ∧
    ∀ t ∈ Icc (min i x) (max i x), ¬t.Prime)
  have hD : 0 < D := pow_pos hp.pos _
  have hL : L ≠ 0 := (Nat.mem_divisors.mp hi).2
  have hB : 0 < B := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL)
    (show D ∣ L from Finset.dvd_lcm (f := id) (b := D) (mem_Icc.mpr ⟨hD,le_rfl⟩))) hD
  change 2 < S.card at hcard
  change ∃ x ∈ S, e < x.factorization p
  by_contra! hbad
  have cofactor (x : ℕ) (hx : x ∈ S) : ∃ a : ℕ, 0 < a ∧ x = D*a ∧ a ∣ B := by
    obtain ⟨-,hdx,hlab,-⟩ := mem_filter.mp hx
    have hbig : 1 < x := by
      by_contra! h
      rw [a088387, if_pos h] at hlab
      exact hp.ne_one hlab.symm
    exact unscale hD hbig hdx (OMA.GapSmooth.smooth_divisor hbig hlab
      (Nat.pow_le_pow_right hp.pos (hbad x hx)))
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := ordered hcard
  have absent (t : ℕ) (hxt : x < t) (htz : t ≤ z) : ¬t.Prime := by
    by_cases h : t ≤ i
    · exact (mem_filter.mp hx).2.2.2 t (mem_Icc.mpr ⟨by omega,by omega⟩)
    · exact (mem_filter.mp hz).2.2.2 t (mem_Icc.mpr ⟨by omega,by omega⟩)
  obtain ⟨a,ha,rfl,da⟩ := cofactor x hx
  obtain ⟨b,hb,rfl,db⟩ := cofactor y hy
  obtain ⟨c,hc,rfl,dc⟩ := cofactor z hz
  have ab := Nat.lt_of_mul_lt_mul_left hxy
  have bc := Nat.lt_of_mul_lt_mul_left hyz
  let u := b-a
  let v := c-b
  have hu : 0 < u := Nat.sub_pos_of_lt ab
  have hv : 0 < v := Nat.sub_pos_of_lt bc
  have eb : a+u = b := Nat.add_sub_of_le ab.le
  have ec : a+u+v = c := by rw [eb]; exact Nat.add_sub_of_le bc.le
  have hmem : a ∈ B.divisors := Nat.mem_divisors.mpr ⟨da,hB.ne'⟩
  have hsmall : u+v < a := by
    obtain ⟨t,ht,hl,hr⟩ := Nat.exists_prime_lt_and_le_two_mul (D*a) (by positivity)
    by_contra! h
    apply absent t hl _ ht
    calc
      t ≤ 2*(D*a) := hr
      _ = D*(a+a) := by ring
      _ ≤ D*c := Nat.mul_le_mul_left D (by omega)
  have hspan : u+v < D := by
    by_cases had : a ≤ D
    · exact hsmall.trans_le had
    obtain ⟨t,ht,hl,hr⟩ := forward p e hp he hd a hmem (lt_of_not_ge had)
    by_contra! h
    apply absent t hl _ ht
    calc
      t ≤ D*a+D^2 := hr
      _ = D*(a+D) := by ring
      _ ≤ D*c := Nat.mul_le_mul_left D (by omega)
  have avoid (r : ℕ) (hr : 0 < r) (hs : D*r ∈ S) : ¬ p ∣ r := by
    intro h
    have hpow : p^(e+1) ∣ D*r := by rw [pow_succ]; exact Nat.mul_dvd_mul_left D h
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hD hr).ne').mp hpow
    exact Nat.not_succ_le_self e (hle.trans (hbad _ hs))
  have hfree : ¬ p ∣ a*(a+u)*(a+u+v) := by
    rw [ec,eb,hp.dvd_mul,hp.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨avoid _ ha hx,avoid _ hb hy⟩,avoid _ hc hz⟩
  have hdiv := curvature (u := u) (v := v) da (eb.symm ▸ db) (ec.symm ▸ dc)
  obtain ⟨t,ht,hl,hr⟩ := short p e hp he hd a hmem (cutoff hB hu hv hspan hdiv)
    u v hu hv (lt_min hspan hsmall) hfree hdiv
  rw [ec] at hr
  exact absent t hl hr.le ht

end OMA.R_oeis_a308617_R1_H2_R1_H1_R1
