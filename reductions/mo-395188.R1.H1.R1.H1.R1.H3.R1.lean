import OMAReductions.R_mo_395188_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-395188.R1.H1.R1.H1.R1.H3.R1 of step mo-395188.R1.H1.R1.H1.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_395188_R1_H1_R1_H1_R1_H3_R1

/-!
The rational sufficiency argument in Bhargava and Burungale,
A Diophantine definition of Z in Q, arXiv 2611.16130v2, Lemma 2.2
and Theorem 2.3, motivates this reduction. We use the two-star
construction for the finite system and the matrix in Smith,
The congruent numbers have positive natural density, arXiv 1603.08479,
Table 2, row 5(b), for the separate existence input.

The input arithmetic gives c = j r² and 1-c = k d². For a pair of twists
D = n, nk with the prescribed one-dimensional solution spaces, we prove
that the bordered matrices have trivial kernel. A single point with
nonzero ordinate on each curve then suffices. The descent below uses
a least integer parameter instead of a group quotient. All squareclass
and parity conditions on the points are derived in the proof.

We also prove the simultaneous choice of the auxiliary primes, so that
the first input can focus on the two finite systems.
-/

-- The substitution in the proof of Lemma 2.2 of Bhargava and Burungale.
private lemma quartic_of_point {c D x r y : ℚ} (hx : x = c*r^2)
    (he : y^2 = x^3 - D^2*x) (hy : y ≠ 0) :
    ∃ s a : ℚ, s^4-c^2 = c*D*a^2 := by
  have h : y^2 = x*(x-D)*(x+D) := by rw [he]; ring
  have hn : x*(x-D)*(x+D) ≠ 0 := h ▸ pow_ne_zero 2 hy
  have hx0 : x ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
  have hd : x-D ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have hr : r ≠ 0 := by rintro rfl; simp [hx] at hx0
  refine ⟨y/(r*(x-D)), 2*c*r/(x-D), ?_⟩
  have hs : (y/(r*(x-D)))^2 = c*(x+D)/(x-D) := by
    field_simp
    rw [h, hx]
    ring
  rw [show 4 = 2*2 from rfl, pow_mul, hs]
  field_simp
  rw [hx]
  ring

private lemma quartic_pair {c j k r d D x y a X Y b : ℚ}
    (hc : c = j*r^2) (hc0 : c ≠ 0) (hd : 1-c = k*d^2)
    (hx : x = j*a^2) (he : y^2 = x^3-D^2*x) (hy : y ≠ 0)
    (hX : X = j*b^2) (hE : Y^2 = X^3-(D*k)^2*X) (hY : Y ≠ 0) :
    ∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2) = z^2 := by
  have hr : r ≠ 0 := by rintro rfl; simp [hc] at hc0
  have scale (v : ℚ) : j*v^2 = c*(v/r)^2 := by rw [hc]; field_simp
  obtain ⟨s,p,hp⟩ := quartic_of_point (hx.trans (scale a)) he hy
  obtain ⟨t,q,hq⟩ := quartic_of_point (hX.trans (scale b)) hE hY
  refine ⟨s,t,k*d*c*D*p*q,?_⟩
  rw [hp,hq,hd]
  ring

private lemma sq_extract (n : ℕ) (hn : 0 < n) :
    ∃ j w : ℕ, Squarefree j ∧ n = j*w^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨n,1,h,by simp⟩
    unfold Squarefree at h
    push Not at h
    obtain ⟨d,⟨q,hq⟩,hnu⟩ := h
    have h0 : 0 < d ∧ 0 < q := by
      rw [hq] at hn
      exact ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn),
        Nat.pos_of_ne_zero (by rintro rfl; simp at hn)⟩
    have hd : 1 < d := by rw [Nat.isUnit_iff] at hnu; omega
    have hq' : q < n := by
      rw [hq]
      exact lt_mul_of_one_lt_left h0.2 (one_lt_mul_of_lt_of_le hd (by omega))
    obtain ⟨j,w,hj,hw⟩ := ih q hq' h0.2
    exact ⟨j,d*w,hj,by rw [hq,hw]; ring⟩

private lemma sq8 (v : ℕ) : v^2%8 = 0 ∨ v^2%8 = 1 ∨ v^2%8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt v (by decide : 0 < 8)
  interval_cases v % 8 <;> decide

private lemma keep8 {n j w : ℕ} (hn : n%8 = 7 ∨ n%8 = 1) (e : n = j*w^2) :
    j%8 = n%8 := by
  have h : n%8 = (j%8*(w^2%8))%8 := by rw [e,Nat.mul_mod]
  rcases sq8 w with h0 | h0 | h0 <;> rw [h0] at h <;> omega

private lemma square_residue {p j k a b y : ℕ} (hp : p.Prime) (hpj : p ∣ j)
    (hb : b.Coprime j) (hs : b^2 = j*a^2+k*y^2) : IsSquare (k : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime b p).mpr (Nat.Coprime.of_dvd_right hpj hb)).ne_zero
  have he : (b : ZMod p)^2 = (j : ZMod p)*(a : ZMod p)^2+(k : ZMod p)*(y : ZMod p)^2 :=
    by simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul] using congrArg (fun z : ℕ => (z : ZMod p)) hs
  rw [(ZMod.natCast_eq_zero_iff j p).mpr hpj,zero_mul,zero_add] at he
  refine ⟨k*y/(b : ZMod p), ?_⟩
  rw [← pow_two]
  field_simp
  rw [he]
  ring

private lemma bb_residues {j k a b y : ℕ} (hs : b^2 = j*a^2+k*y^2)
    (hb : b.Coprime (j*a)) :
    j.Coprime k ∧ (∀ p : ℕ, p.Prime → p ∣ j → IsSquare (k : ZMod p)) ∧
      (∀ p : ℕ, p.Prime → p ∣ k → IsSquare (j : ZMod p)) := by
  have hba : b.Coprime (j*a^2) := Nat.Coprime.of_dvd_right
    (show j*a^2 ∣ (j*a)^2 from ⟨j,by ring⟩) (hb.pow_right 2)
  have hbk : b.Coprime k := by
    have h := hba.pow_left 2
    rw [hs, add_comm, Nat.coprime_add_self_left] at h
    have h' : (b^2).Coprime (k*y^2) := by
      rw [hs, Nat.coprime_add_self_left]
      exact h.symm
    exact Nat.Coprime.of_dvd (dvd_pow_self b (by decide : 2 ≠ 0)) (dvd_mul_right k _) h'
  have h := hba.pow_left 2
  rw [hs,add_comm,Nat.coprime_add_self_left] at h
  refine ⟨Nat.Coprime.of_dvd (dvd_mul_right j _) (dvd_mul_right k _) h.symm,
    fun p hp hpj => square_residue hp hpj (Nat.Coprime.of_dvd_right (dvd_mul_right j _) hb) hs,
    fun p hp hpk => square_residue hp hpk hbk (hs.trans (add_comm _ _))⟩

private lemma bb_mod8 {b j a d : ℕ} (h2 : b.Coprime 2) (ha : 4 ∣ a)
    (he : b^2 = j*a^2+d) : d%8 = 1 := by
  have hb : b%2 = 1 := by
    by_contra! h
    have h0 : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.Coprime.of_dvd_left h0 h2
    norm_num at this
  have hb' : b^2%8 = 1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt b (by decide : 0 < 8)
    interval_cases h8 : b%8 <;> first | decide | omega
  obtain ⟨w,rfl⟩ := ha
  rw [he,show j*(4*w)^2 = 8*(2*j*w^2) by ring, Nat.mul_add_mod] at hb'
  exact hb'

-- The primitive norm identity yields both local square conditions, even when g has repeated prime factors.
private lemma bb_normal {g : ℕ} {u : ℚ} (hg : 0 < g) (hg7 : g%8 = 7) (hu : 0 < u)
    (hul : u < 1) (hdiv : 4*g ∣ u.num.natAbs) :
    ∃ (j k : ℕ) (r d : ℚ),
    Squarefree j ∧ Squarefree k ∧ j%8 = 7 ∧ k%8 = 1 ∧ j.Coprime k ∧
    (∀ p : ℕ, p.Prime → p ∣ j → IsSquare (k : ZMod p)) ∧
    (∀ p : ℕ, p.Prime → p ∣ k → IsSquare (j : ZMod p)) ∧
    u^2/(g : ℚ) = j*r^2 ∧ 1-u^2/(g : ℚ) = k*d^2 := by
  obtain ⟨j,w,hj,hjw⟩ := sq_extract g hg
  obtain ⟨m,hm⟩ := hdiv
  let a := 4*w*m
  let b := u.den
  have hb : (0:ℚ) < b := by exact_mod_cast u.den_pos
  have hb' : b.Coprime u.num.natAbs := u.reduced.symm
  have ha : b.Coprime (j*a) := Nat.Coprime.of_dvd_right
    (show j*a ∣ u.num.natAbs from ⟨w,by rw [hm,hjw]; unfold a; ring⟩) hb'
  have h2 : b.Coprime 2 := Nat.Coprime.of_dvd_right
    (show 2 ∣ u.num.natAbs by rw [hm]; exact ⟨2*g*m,by ring⟩) hb'
  have hgq : (1:ℚ) ≤ g := by exact_mod_cast hg
  have huu : u^2/(g : ℚ) < 1 := by
    apply (div_lt_iff₀ (by linarith : (0:ℚ) < g)).mpr
    nlinarith [mul_pos hu (sub_pos.mpr hul)]
  have eu : u = (4*(g : ℚ)*m)/b := by
    have hn : (u.num.natAbs : ℤ) = u.num := by
      rw [Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr hu)]
    rw [hm] at hn
    have hq : (4:ℚ)*g*m = u.num := by exact_mod_cast hn
    rw [hq, Rat.num_div_den]
  have ec : u^2/(g : ℚ) = j*((a:ℚ)/b)^2 := by
    have hgj : (g:ℚ) = j*(w:ℚ)^2 := by exact_mod_cast hjw
    rw [eu]
    unfold a
    push_cast
    field_simp
    rw [hgj]
    ring
  have hsmall : j*a^2 < b^2 := by
    rw [ec, div_pow, ← mul_div_assoc, div_lt_one (by positivity : (0:ℚ) < (b:ℚ)^2)] at huu
    exact_mod_cast huu
  obtain ⟨k,y,hk,hky⟩ := sq_extract _ (Nat.sub_pos_of_lt hsmall)
  have he : b^2 = j*a^2+k*y^2 := by omega
  obtain ⟨hjk,hkj,hjk'⟩ := bb_residues he ha
  have h8 := bb_mod8 h2 (show 4 ∣ a from ⟨w*m,by unfold a; ring⟩) he
  refine ⟨j,k,(a:ℚ)/b,(y:ℚ)/b,hj,hk,(keep8 (.inl hg7) hjw).trans hg7,
    (keep8 (.inr h8) rfl).trans h8,hjk,hkj,hjk',ec,?_⟩
  rw [ec]
  have he' : (b:ℚ)^2 = j*(a:ℚ)^2+k*(y:ℚ)^2 := by exact_mod_cast he
  field_simp
  linarith

-- Move off the negative component before taking the reduced numerator and denominator of x/D.
private lemma on_right {d : ℚ} (hd : 0 < d)
    (h : ∃ x y : ℚ, y^2 = x^3 - d^2*x ∧ y ≠ 0) :
    ∃ x y : ℚ, d < x ∧ y^2 = x^3 - d^2*x := by
  have right {x y : ℚ} (hx : 0 < x) (he : y^2 = x^3 - d^2*x)
      (hy : y ≠ 0) : d < x := by
    by_contra! hl
    have h₁ : x^2 ≤ d^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₁ hx.le,sq_pos_of_ne_zero hy]
  obtain ⟨x,y,he,hy⟩ := h
  have hx : x ≠ 0 := by rintro rfl; simp [hy] at he
  rcases hx.lt_or_gt with hn|hp
  · have hp : 0 < -d^2/x := div_pos_of_neg_of_neg (by nlinarith) hn
    have hq : d^2*y/x^2 ≠ 0 := by positivity
    have hf : (d^2*y/x^2)^2 = (-d^2/x)^3-d^2*(-d^2/x) := by
      field_simp
      rw [he]
      ring
    exact ⟨_,_,right hp hf hq,hf⟩
  · exact ⟨x,y,right hp he hy,he⟩

private lemma triangle_of_any {D : ℕ} (hD : 0 < D)
    (h : ∃ x y : ℚ, y^2 = x^3 - (D:ℚ)^2*x ∧ y ≠ 0) :
    ∃ r s v w : ℕ, 0 < s ∧ s < r ∧ v ≠ 0 ∧ r*s*(r-s)*(r+s)*v^2 = D*w^2 := by
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  obtain ⟨x,y,hx,he⟩ := on_right hd h
  let q := x / D
  let r := q.num.natAbs
  let s := q.den
  have hs : 0 < s := q.den_pos
  have hl : 1 < q := (one_lt_div hd).mpr hx
  have hn : (r:ℤ) = q.num := by
    unfold r
    rw [Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr (by linarith : 0 < q))]
  have hq : (r:ℚ)/s = q := by
    have hr' : (r:ℚ) = q.num := by exact_mod_cast hn
    rw [hr', Rat.num_div_den]
  have hr : s < r := by
    rw [←hq, one_lt_div (by positivity : 0 < (s:ℚ))] at hl
    exact_mod_cast hl
  have ex : x = (D:ℚ)*r/s := by
    unfold q at hq
    field_simp at hq ⊢
    linarith
  let z := y*s^2/(D:ℚ)^2
  have hz : (r:ℚ)*s*(r-s:ℕ)*(r+s:ℕ) = (D:ℚ)*z^2 := by
    rw [Nat.cast_sub hr.le,Nat.cast_add]
    unfold z
    field_simp
    rw [ex] at he
    field_simp at he
    linear_combination -he
  refine ⟨r,s,z.den,z.num.natAbs,hs,hr,z.den_pos.ne',?_⟩
  have hh : ((z.num.natAbs:ℕ):ℚ)^2 = (z.num:ℚ)^2 := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]
  have hp : (0:ℚ) < z.den := by exact_mod_cast z.den_pos
  have h' : (r:ℚ)*s*(r-s:ℕ)*(r+s:ℕ)*(z.den:ℚ)^2 = (D:ℚ)*(z.num.natAbs:ℚ)^2 := by
    rw [hh,hz]
    have ht : z*z.den = (z.num:ℚ) := (eq_div_iff hp.ne').mp (Rat.num_div_den z).symm
    rw [← ht]
    ring
  exact_mod_cast h'

-- Minimize r among rational squares multiplying D. Common divisors and equal parity each permit a smaller r.
private lemma primitive_min {D : ℕ}
    (h : ∃ r s v w : ℕ, 0 < s ∧ s < r ∧ v ≠ 0 ∧ r*s*(r-s)*(r+s)*v^2 = D*w^2) :
    ∃ r s v w : ℕ, 0 < s ∧ s < r ∧ v ≠ 0 ∧ r*s*(r-s)*(r+s)*v^2 = D*w^2 ∧
      r.Coprime s ∧ Odd (r+s) ∧
      ∀ x y z : ℕ, 0 < y → y < x → x*y*(x-y)*(x+y) = D*z^2 → r ≤ x := by
  classical
  let P := fun r : ℕ => ∃ s v w : ℕ, 0 < s ∧ s < r ∧ v ≠ 0 ∧ r*s*(r-s)*(r+s)*v^2 = D*w^2
  have hex : ∃ r, P r := h
  let r := Nat.find hex
  have hmin (x : ℕ) (hx : P x) : r ≤ x := Nat.find_min' hex hx
  obtain ⟨s,v,w,hs,hr,hv,he⟩ := (show P r from Nat.find_spec hex)
  refine ⟨r,s,v,w,hs,hr,hv,he,?_,?_,fun x y z hy hx hz =>
    hmin _ ⟨y,1,z,hy,hx,by decide,by simpa using hz⟩⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    let d := Nat.gcd r s
    have hd : 0 < d := Nat.gcd_pos_of_pos_right r hs
    by_contra hd1
    have hd2 : 1 < d := by change d ≠ 1 at hd1; omega
    obtain ⟨a,ha⟩ := (show d ∣ r from Nat.gcd_dvd_left _ _)
    obtain ⟨b,hb⟩ := (show d ∣ s from Nat.gcd_dvd_right _ _)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp [hb] at hs)
    have hba : b < a := by
      rw [ha,hb] at hr
      exact lt_of_mul_lt_mul_left' hr
    have har : a < r := by rw [ha]; exact lt_mul_of_one_lt_left (by omega) hd2
    apply (not_le.mpr har)
    refine hmin a ⟨b,d^2*v,w,hb0,hba,by positivity, ?_⟩
    rw [← he,ha,hb, ←Nat.mul_sub_left_distrib]
    ring
  · by_contra ho
    rw [Nat.odd_iff] at ho
    let a := (r+s)/2
    let b := (r-s)/2
    have ha : r = a+b := by unfold a b; omega
    have hb : s = a-b := by unfold a b; omega
    have hb0 : 0 < b := by unfold b; omega
    have hba : b < a := by omega
    have har : a < r := by omega
    apply (not_le.mpr har)
    refine hmin a ⟨b,2*v,w,hb0,hba,by positivity,?_⟩
    have hh : r-s = 2*b := by omega
    have hh' : r+s = 2*a := by omega
    rw [← he,hh,hh',ha,hb]
    ring

-- If r-s, r and r+s are squares a², t², b², the pair t+b, t+a gives a smaller representation.
private lemma ap_smaller {a b t r s : ℕ} (hs : 0 < s) (hr : s < r)
    (ha : r-s = a^2) (hb : r+s = b^2) (ht : r = t^2) :
    0 < t+a ∧ t+a < t+b ∧ t+b < r ∧
      (t+b)*(t+a)*(t+b-(t+a))*(t+b+(t+a)) = s*(2*t+a+b)^2 := by
  have ha' : a^2+s = r := by omega
  have hab : a < b := by nlinarith
  have ht3 : 3 ≤ t := by
    by_contra! h
    have hsmall : t^2 ≤ 4 := by nlinarith
    have hb' : b ≤ 2 := by nlinarith
    have ha0 : 0 < a := by nlinarith
    interval_cases b
    all_goals interval_cases a
    all_goals norm_num at *
    all_goals omega
  have htb : t+b < r := by
    have hb' : b < 2*t := by nlinarith
    nlinarith
  refine ⟨by omega,by omega,htb,?_⟩
  have hsum : 2*((t+b)*(t+a)) = (a+b)*(2*t+a+b) := by nlinarith
  have hgap : (a+b)*(t+b-(t+a)) = 2*s := by
    have h1 : t+b-(t+a)+(t+a) = t+b := by omega
    nlinarith [congrArg (fun z : ℕ => (a+b)*z) h1]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    _ = (2*((t+b)*(t+a)))*(t+b-(t+a))*(2*t+a+b) := by ring
    _ = ((a+b)*(t+b-(t+a)))*(2*t+a+b)^2 := by rw [hsum]; ring
    _ = _ := by rw [hgap]; ring
private lemma sf_unique {D E r s : ℕ} (hD : Squarefree D) (hE : Squarefree E)
    (hr : 0 < r) (hs : 0 < s) (h : D*r^2 = E*s^2) : D = E := by
  apply Nat.eq_of_factorization_eq hD.ne_zero hE.ne_zero
  intro p
  have h1 := (Nat.squarefree_iff_factorization_le_one hD.ne_zero).mp hD p
  have h2 := (Nat.squarefree_iff_factorization_le_one hE.ne_zero).mp hE p
  have hh := congrArg (fun n : ℕ => n.factorization p) h
  rw [Nat.factorization_mul hD.ne_zero (pow_ne_zero 2 hr.ne'),
    Nat.factorization_mul hE.ne_zero (pow_ne_zero 2 hs.ne'),
    Nat.factorization_pow, Nat.factorization_pow] at hh
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh
  omega

private lemma coprime_triangle {r s : ℕ} (hr : s < r) (hc : r.Coprime s) (ho : Odd (r+s)) :
    (r*s).Coprime ((r-s)*(r+s)) ∧ (r-s).Coprime (r+s) := by
  have h1 : r.Coprime (r-s) := (Nat.coprime_self_sub_right hr.le).mpr hc
  have h2 : s.Coprime (r-s) := (Nat.coprime_sub_self_right hr.le).mpr hc.symm
  have h3 : r.Coprime (r+s) := by rw [add_comm,Nat.coprime_add_self_right]; exact hc
  have h4 : s.Coprime (r+s) := Nat.coprime_add_self_right.mpr hc.symm
  refine ⟨(h1.mul_right h3).mul_left (h2.mul_right h4), ?_⟩
  have hc2 := (Nat.coprime_two_left.mpr ho).mul_left h4
  have he : r+s = (r-s)+2*s := by omega
  rw [he, Nat.coprime_add_self_right] at hc2
  rw [he, add_comm, Nat.coprime_add_self_right]
  exact hc2.symm

-- Write r, s, r-s and r+s as R, S, M and P times squares. Coprimality forces D = RSMP.
private lemma extract_triangle {r s D v w : ℕ} (hs : 0 < s) (hr : s < r)
    (hc : r.Coprime s) (ho : Odd (r+s)) (hd : Squarefree D)
    (hv : v ≠ 0) (he : r*s*(r-s)*(r+s)*v^2 = D*w^2) :
    ∃ R S M P i l m t : ℕ, r = R*i^2 ∧ s = S*l^2 ∧
      r-s = M*m^2 ∧ r+s = P*t^2 ∧ D = R*S*(M*P) := by
  have hsub := Nat.sub_pos_of_lt hr
  have hr' := hs.trans hr
  obtain ⟨R,i,hR,hi⟩ := sq_extract r hr'
  obtain ⟨S,l,hS,hl⟩ := sq_extract s hs
  obtain ⟨M,m,hM,hm⟩ := sq_extract (r-s) hsub
  obtain ⟨P,t,hP,ht⟩ := sq_extract (r+s) (by omega)
  have hrd : R ∣ r := ⟨_,hi⟩
  have hsd : S ∣ s := ⟨_,hl⟩
  have hmd : M ∣ r-s := ⟨_,hm⟩
  have hpd : P ∣ r+s := ⟨_,ht⟩
  obtain ⟨h0,h1⟩ := coprime_triangle hr hc ho
  have hd' : Squarefree (R*S*(M*P)) :=
    (Nat.squarefree_mul (Nat.Coprime.of_dvd (mul_dvd_mul hrd hsd) (mul_dvd_mul hmd hpd) h0)).mpr
      ⟨(Nat.squarefree_mul (Nat.Coprime.of_dvd hrd hsd hc)).mpr ⟨hR,hS⟩,
        (Nat.squarefree_mul (Nat.Coprime.of_dvd hmd hpd h1)).mpr ⟨hM,hP⟩⟩
  have hp : 0 < D*w^2 := by rw [←he]; positivity
  have eq : D*w^2 = R*S*(M*P)*(i*l*m*t*v)^2 := by
    rw [←he,hm,ht,hi,hl]
    ring
  have hp' := hp
  rw [eq] at hp'
  have pos (a b : ℕ) (h : 0 < a*b^2) : 0 < b :=
    Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact ⟨R,S,M,P,i,l,m,t,hi,hl,hm,ht,sf_unique hd hd' (pos _ _ hp) (pos _ _ hp') eq⟩

private lemma unique_nonzero {p r s R S M P : ℕ} (hp : p.Prime)
    (h1 : r.Coprime s) (h2 : R ∣ r) (h3 : S ∣ s)
    (h4 : M ∣ r-s) (h5 : P ∣ r+s) (h6 : s < r) (h7 : Odd (r+s)) :
    (p ∣ R → ¬ p ∣ M*P ∧ p ∣ R*P ∧ ¬ p ∣ s) ∧
    (p ∣ S → ¬ p ∣ M*P ∧ ¬ p ∣ R*P ∧ ¬ p ∣ r) ∧
    (p ∣ M → p ∣ M*P ∧ ¬ p ∣ R*P ∧ ¬ p ∣ r) ∧
    (p ∣ P → p ∣ M*P ∧ p ∣ R*P ∧ ¬ p ∣ s) := by
  obtain ⟨hrs,hmp⟩ := coprime_triangle h6 h1 h7
  have cancel {x y : ℕ} (h : x.Coprime y) (hx : p ∣ x) (hy : p ∣ y) : False :=
    hp.ne_one (Nat.eq_one_of_dvd_coprimes h hx hy)
  have hR : R.Coprime (M*P) :=
    Nat.Coprime.of_dvd (dvd_mul_of_dvd_left h2 s) (mul_dvd_mul h4 h5) hrs
  have hS : S.Coprime (M*P) :=
    Nat.Coprime.of_dvd (dvd_mul_of_dvd_right h3 r) (mul_dvd_mul h4 h5) hrs
  have hsr : s.Coprime (r+s) := Nat.coprime_add_self_right.mpr h1.symm
  have hMr : M.Coprime r :=
    Nat.Coprime.of_dvd_left h4 ((Nat.coprime_self_sub_right h6.le).mpr h1).symm
  refine ⟨fun h => ⟨cancel hR h, dvd_mul_of_dvd_left h _, cancel h1 (h.trans h2)⟩,
    fun h => ⟨cancel hS h, ?_,cancel h1.symm (h.trans h3)⟩,
    fun h => ⟨dvd_mul_of_dvd_left h _, ?_,cancel hMr h⟩,
    fun h => ⟨dvd_mul_of_dvd_right h _,dvd_mul_of_dvd_right h _,cancel hsr.symm (h.trans h5)⟩⟩
  · exact cancel (Nat.Coprime.of_dvd h3 (mul_dvd_mul h2 h5) (h1.symm.mul_right hsr)) h
  · exact cancel ((Nat.Coprime.of_dvd_right h2 hMr).mul_right (Nat.Coprime.of_dvd h4 h5 hmp)) h
private lemma scaleResidue {p : ℕ} [Fact p.Prime] {a b m n e h l : ZMod p}
    (ha : m = a*h^2) (hb : n = b*l^2) (c : ZMod p) (hc : c ≠ 0) (he : e ≠ 0)
    (hs : m*n = e*c^2) : ∃ z : ZMod p, a*b = e*z^2 := by
  rw [ha,hb] at hs
  have hh : h ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp [he,hc] at hs
  have hl : l ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp [he,hc] at hs
  refine ⟨c/(h*l), ?_⟩
  field_simp
  linear_combination hs

-- The two divisor labels are MP and RP. At each prime exactly one of R, S, M or P is divisible by it.
private lemma triangle_residue {D r s R S M P i l m t : ℕ} (hD : D % 8 = 5)
    (hr : s < r) (hc : r.Coprime s) (ho : Odd (r+s))
    (hi : r = R*i^2) (hl : s = S*l^2) (hm : r-s = M*m^2) (ht : r+s = P*t^2)
    (hd : D = R*S*(M*P)) :
    let A := M*P
    let B := R*P
    (∀ p : ℕ, p.Prime → p ∣ D → ∃ z w : ZMod p,
        ((if p ∣ A then D/A else A : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * z^2 ∧
        ((if p ∣ B then D/B else B : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * (if p ∣ A then 2 else 1) * w^2) := by
  intro A B p hp hpD
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hq : ¬p ∣ 2 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      rw [he] at hpD
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hq
  have hne {z : ℕ} (hz : ¬p ∣ z) : (z : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff z p).mp hz
  have hz {z : ℕ} (h : p ∣ z) : (z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z p).mpr h
  have hr' : (r : ZMod p) = R*(i : ZMod p)^2 := by rw [hi]; push_cast; rfl
  have hs' : (s : ZMod p) = S*(l : ZMod p)^2 := by rw [hl]; push_cast; rfl
  have hm' : (r : ZMod p)-s = M*(m : ZMod p)^2 := by
    rw [← Nat.cast_sub hr.le, hm]; push_cast; rfl
  have ht' : (r : ZMod p)+s = P*(t : ZMod p)^2 := by
    rw [← Nat.cast_add, ht]; push_cast; rfl
  have hdpos : 0 < R*S*(M*P) := by omega
  have ha0 : 0 < M*P := Nat.pos_of_mul_pos_left hdpos
  have hR0 : 0 < R := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hdpos)
  have hP0 : 0 < P := Nat.pos_of_mul_pos_left ha0
  have hdivA : D / (M*P) = R*S := by rw [hd,mul_comm,Nat.mul_div_cancel_left _ ha0]
  have hdivB : D / (R*P) = S*M := by
    rw [hd,show R*S*(M*P) = R*P*(S*M) by ring,Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨hR,hS,hM,hP⟩ := unique_nonzero hp hc ⟨_,hi⟩ ⟨_,hl⟩ ⟨_,hm⟩ ⟨_,ht⟩ hr ho
  dsimp only [A,B]
  rw [hd] at hpD
  rcases hp.dvd_mul.mp hpD with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · obtain ⟨hx,hy,hn⟩ := hR h
      have he := hz (h.trans (show R ∣ r from ⟨_,hi⟩))
      simp only [if_neg hx,if_pos hy,hdivB,Nat.cast_mul,mul_one]
      obtain ⟨z,hz'⟩ := scaleResidue hm' ht' _ (hne hn) (neg_ne_zero.mpr one_ne_zero)
        (by rw [he]; ring)
      obtain ⟨w,hw'⟩ := scaleResidue hs' hm' _ (hne hn) (neg_ne_zero.mpr one_ne_zero)
        (by rw [he]; ring)
      exact ⟨z,w,hz',hw'⟩
    · obtain ⟨hx,hy,hn⟩ := hS h
      have he := hz (h.trans (show S ∣ s from ⟨_,hl⟩))
      simp only [if_neg hx,if_neg hy,Nat.cast_mul]
      obtain ⟨z,hz'⟩ := scaleResidue hm' ht' _ (hne hn) one_ne_zero (by rw [he]; ring)
      obtain ⟨w,hw'⟩ := scaleResidue hr' ht' _ (hne hn) (mul_ne_zero one_ne_zero one_ne_zero)
        (by rw [he]; ring)
      exact ⟨z,w,hz',hw'⟩
  · rcases hp.dvd_mul.mp h with h | h
    · obtain ⟨hx,hy,hn⟩ := hM h
      have hs0 := hz (h.trans (show M ∣ r-s from ⟨_,hm⟩))
      rw [Nat.cast_sub hr.le] at hs0
      have he := sub_eq_zero.mp hs0
      simp only [if_pos hx,if_neg hy,hdivA,Nat.cast_mul]
      obtain ⟨z,hz'⟩ := scaleResidue hr' hs' _ (hne hn) one_ne_zero (by rw [he]; ring)
      obtain ⟨w,hw'⟩ := scaleResidue hr' ht' _ (hne hn) (mul_ne_zero one_ne_zero h2)
        (by rw [he]; ring)
      exact ⟨z,w,hz',hw'⟩
    · obtain ⟨hx,hy,hn⟩ := hP h
      have hs0 := hz (h.trans (show P ∣ r+s from ⟨_,ht⟩))
      rw [Nat.cast_add] at hs0
      have he := eq_neg_of_add_eq_zero_left hs0
      simp only [if_pos hx,if_pos hy,hdivA,hdivB,Nat.cast_mul]
      obtain ⟨z,hz'⟩ := scaleResidue hr' hs' _ (hne hn) (neg_ne_zero.mpr one_ne_zero)
        (by rw [he]; ring)
      obtain ⟨w,hw'⟩ := scaleResidue hs' hm' _ (hne hn) (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) h2)
        (by rw [he]; ring)
      exact ⟨z,w,hz',hw'⟩

private lemma xy_point {D r s R S M P i l v w : ℕ} (hD : D % 8 = 5)
    (hs : 0 < s) (hr : s < r) (hv : v ≠ 0)
    (he : r*s*(r-s)*(r+s)*v^2 = D*w^2)
    (hi : r = R*i^2) (hl : s = S*l^2) (hd : D = R*S*(M*P)) :
    ∃ x y a : ℚ, x = ((M*P:ℕ):ℚ)*a^2 ∧ y^2 = x^3 - (D:ℚ)^2*x ∧ y ≠ 0 := by
  have hD' : 0 < D := by omega
  have hsub := Nat.sub_pos_of_lt hr
  have hr' := hs.trans hr
  have hw : 0 < w := by
    by_contra! h
    have hp : 0 < D*w^2 := by rw [← he]; positivity
    rw [show w = 0 by omega] at hp
    simp at hp
  have hS : 0 < S := Nat.pos_of_mul_pos_right (hl ▸ hs : 0 < S*l^2)
  have hh : l ≠ 0 := by rintro rfl; simp [hl] at hs
  refine ⟨(D:ℚ)*r/s,(D:ℚ)^2*w/((s:ℚ)^2*v),(R:ℚ)*i/l,?_,?_,by positivity⟩
  · rw [hi,hl,hd]
    push_cast
    field_simp
  · have he' : (r:ℚ)*s*(r-s:ℕ)*(r+s:ℕ)*(v:ℚ)^2 = (D:ℚ)*w^2 := by exact_mod_cast he
    rw [Nat.cast_sub hr.le,Nat.cast_add] at he'
    field_simp
    linear_combination -he'

-- The trivial labels would give the smaller three-square progression. Every other pair forces MP = j.
private lemma point_from_unique {D j : ℕ} (hD : Squarefree D) (h8 : D%8 = 5)
    (huniq : (∀ A B : ℕ, (A ∣ D ∧ B ∣ D ∧ (∀ p : ℕ, p.Prime → p ∣ D → ∃ z w : ZMod p,
        ((if p ∣ A then D/A else A : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * z^2 ∧
        ((if p ∣ B then D/B else B : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * (if p ∣ A then 2 else 1) * w^2)) →
        (A = 1 ∧ B = 1) ∨ A = j))
    (h : ∃ r s v w : ℕ, 0 < s ∧ s < r ∧ v ≠ 0 ∧ r*s*(r-s)*(r+s)*v^2 = D*w^2) :
    ∃ x y a : ℚ, x = j*a^2 ∧ y^2 = x^3 - (D:ℚ)^2*x ∧ y ≠ 0 := by
  obtain ⟨r,s,v,w,hs,hr,hv,he,hc,ho,hmin⟩ := primitive_min h
  obtain ⟨R,S,M,P,i,l,m,t,hi,hl,hm,ht,hd⟩ := extract_triangle hs hr hc ho hD hv he
  have h₁ : M*P ∣ D := by rw [hd]; exact dvd_mul_left _ _
  have h₂ : R*P ∣ D := ⟨S*M,by rw [hd]; ring⟩
  have h₃ := triangle_residue h8 hr hc ho hi hl hm ht hd
  rcases huniq (M*P) (R*P) ⟨h₁,h₂,h₃⟩ with ⟨hm1,hr1⟩ | hj
  · have eM : M = 1 := Nat.eq_one_of_dvd_one (hm1 ▸ dvd_mul_right M P : M ∣ 1)
    have eP : P = 1 := Nat.eq_one_of_dvd_one (hm1 ▸ dvd_mul_left P M : P ∣ 1)
    have eR : R = 1 := Nat.eq_one_of_dvd_one (hr1 ▸ dvd_mul_right R P : R ∣ 1)
    rw [eM,one_mul] at hm
    rw [eP,one_mul] at ht
    rw [eR,one_mul] at hi
    rw [eM,eP,eR,one_mul,one_mul,mul_one] at hd
    obtain ⟨hy,hx,hlow,hnew⟩ := ap_smaller hs hr hm ht hi
    have hz := hmin _ _ (l*(2*i+m+t)) hy hx (by rw [hnew,hl,hd]; ring)
    exact (not_le.mpr hlow hz).elim
  · rw [← hj]
    exact xy_point h8 hs hr hv he hi hl hd

private lemma sym_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : ι → ι → ZMod 2) (y : ι → ZMod 2)
    (h : ∀ p q, G p q + G q p = y p*y q + if p=q then y p else 0) (x : ι → ZMod 2) (p : ι) :
    (∑ q, G p q*(x q+x p)) + (∑ q, (G q p*x q + G p q*x p)) =
      y p*(x p+∑ q, y q*x q) := by
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ q, (G p q + G q p)*x q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_add,add_mul,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    _ = _ := by
      simp_rw [h,add_mul]
      rw [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
      simp [ite_mul,mul_assoc,add_comm]

private lemma transpose_dot {ι : Type} [Fintype ι] (G : ι → ι → ZMod 2) (x a : ι → ZMod 2) :
    (∑ p, x p*(∑ q, G p q*(a q+a p))) =
      ∑ p, a p*(∑ q, (G q p*x q + G p q*x p)) := by
  simp_rw [Finset.mul_sum, mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring

private lemma sum_transpose {ι : Type} [Fintype ι] (G : ι → ι → ZMod 2) (x : ι → ZMod 2) :
    ∑ p, (∑ q, (G q p*x q + G p q*x p)) = 0 := by
  simpa [CharTwo.add_self_eq_zero] using (transpose_dot G x (fun _ => 1)).symm

-- Pair against a vector in the kernel of the unbordered symmetric matrix to kill the last coordinate.
private lemma dot_border {ι : Type} [Fintype ι]
    (G : ι → ι → ZMod 2) (y z x a u b : ι → ZMod 2) (t : ZMod 2) :
    let L := fun (f : ι → ZMod 2) (p : ι) => ∑ q, G p q * (f q + f p)
    let T := fun (f : ι → ZMod 2) (p : ι) => ∑ q, (G q p * f q + G p q * f p)
    let Y := fun f : ι → ZMod 2 => ∑ p, y p * f p
    (∀ p, L x p + T x p + T a p = 0 ∧ L x p + z p*a p + y p*t = 0) →
    (∀ p, L u p + T u p + T b p = 0 ∧ L u p + z p*b p = 0) →
    Y b = 1 → t = 0 := by
  intro L T Y h g hy
  have pairing (v w : ι → ZMod 2) : (∑ p, v p*L w p) = ∑ p, w p*T v p :=
    transpose_dot G v w
  have e : (∑ p, (u p*(L x p + T x p + T a p)+ b p*(L x p + z p*a p + y p*t))) =
      (∑ p, (x p*(L u p + T u p + T b p)+ a p*(L u p + z p*b p))) + Y b * t := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    unfold Y
    rw [pairing u x, pairing b x, pairing x u, pairing a u, Finset.sum_mul]
    have hp : (∑ p, b p*(z p*a p)) = ∑ p, a p*(z p*b p) :=
      Finset.sum_congr rfl (fun p _ => by ring)
    have hq : (∑ p, b p*(y p*t)) = ∑ p, y p*b p*t :=
      Finset.sum_congr rfl (fun p _ => by ring)
    rw [hp,hq]
    abel
  simp only [(fun p => (h p).1),(fun p => (h p).2),(fun p => (g p).1),
    (fun p => (g p).2),hy,mul_zero,add_zero,Finset.sum_const_zero,one_mul,zero_add] at e
  exact e.symm

-- A solution (a,b) maps to (a+b+Y(a),a). The nonzero solution pairs to one with the border.
private lemma bordered_injective {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : ι → ι → ZMod 2) (y z a₀ b₀ : ι → ZMod 2)
    (h : ∀ p q, G p q + G q p = y p*y q + if p=q then y p else 0)
    (hy : ∑ p, y p = 0) (hj : ∑ p, y p * a₀ p = 1) :
    let L := fun (f : ι → ZMod 2) (p : ι) => ∑ q, G p q * (f q + f p)
    let T := fun (f : ι → ZMod 2) (p : ι) => ∑ q, (G q p * f q + G p q * f p)
    let Y := fun f : ι → ZMod 2 => ∑ p, y p * f p
    (∀ a b : ι → ZMod 2, (∀ p, L a p = y p*b p ∧ L b p = y p*b p + z p*a p) ↔
      (a = 0 ∧ b = 0) ∨ (a = a₀ ∧ b = b₀)) →
    ∀ (x a : ι → ZMod 2) (t : ZMod 2),
      (∀ p, L x p + T x p + T a p = 0 ∧ L x p + z p*a p + y p*t = 0) →
      Y a = 0 → x = 0 ∧ a = 0 ∧ t = 0 := by
  intro L T Y line x a t hx ha
  have sym (f : ι → ZMod 2) (p) : L f p + T f p = y p*(f p+Y f) := sym_sum G y h f p
  have top (f : ι → ZMod 2) : ∑ p, L f p = Y f := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => sym f p)
    rw [Finset.sum_add_distrib,show ∑ p, T f p = 0 from sum_transpose G f,add_zero] at hh
    simp_rw [mul_add] at hh
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hy,zero_mul,add_zero] at hh
    exact hh
  have paired (f g : ι → ZMod 2) (k : ZMod 2) (p) :
      L (fun q => f q + g q + k) p = L f p + L g p := by
    unfold L
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [add_add_add_comm (f q + g q) k (f p + g p) k,CharTwo.add_self_eq_zero,add_zero,
      add_add_add_comm,mul_add]
  have hh := (line a₀ b₀).mpr (Or.inr ⟨rfl,rfl⟩)
  have hb : Y b₀ = 1 := by
    calc
      Y b₀ = ∑ p, L a₀ p := Finset.sum_congr rfl (fun p _ => (hh p).1.symm)
      _ = 1 := (top a₀).trans hj
  let u := fun p => a₀ p + b₀ p + 1
  have hu : Y u = 0 := by
    unfold Y u
    simp_rw [mul_add,mul_one,Finset.sum_add_distrib]
    rw [hj,show ∑ p, y p*b₀ p = 1 from hb,hy,CharTwo.add_self_eq_zero,add_zero]
  have hg (p) : L u p + T u p + T a₀ p = 0 ∧ L u p + z p*a₀ p = 0 := by
    have h1 : T a₀ p = y p*(a₀ p+1)+y p*b₀ p := by
      have e := sym a₀ p
      rw [(hh p).1,show Y a₀ = 1 from hj] at e
      rw [← e, add_comm (y p*b₀ p),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    constructor
    · rw [sym u p,hu,add_zero,h1,CharTwo.add_eq_zero]
      unfold u
      rw [← mul_add,add_right_comm]
    · unfold u
      rw [paired,(hh p).1,(hh p).2,←add_assoc,CharTwo.add_self_eq_zero,
        zero_add,CharTwo.add_self_eq_zero]
  have ht := dot_border G y z x a u a₀ t hx hg hj
  have hxy : Y x = 0 := by
    have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => (hx p).1)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,top,show ∑ p,T x p = 0 from sum_transpose G x,
      show ∑ p,T a p = 0 from sum_transpose G a,add_zero,add_zero,Finset.sum_const_zero] at e
    exact e
  let b := fun p => x p + a p + 0
  have hs (p) : L a p = y p*b p ∧ L b p = y p*b p + z p*a p := by
    have h1 := (hx p).1
    rw [sym x p,hxy,add_zero,CharTwo.add_eq_zero] at h1
    have h2 := (hx p).2
    rw [ht,mul_zero, add_zero,CharTwo.add_eq_zero] at h2
    have e := sym a p
    rw [ha,add_zero,←h1] at e
    have he : L a p = y p*b p := by
      unfold b
      rw [add_zero,mul_add,←e,add_comm (y p*x p),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact ⟨he,by unfold b; rw [paired,h2,he,add_comm]⟩
  rcases (line a b).mp hs with ⟨ha0,hb0⟩ | ⟨ha0,_⟩
  · refine ⟨?_,ha0,ht⟩
    funext p
    have e := congrFun hb0 p
    simpa [b,ha0] using e
  · rw [ha0,show Y a₀ = 1 from hj] at ha
    exact (one_ne_zero ha).elim

private lemma parity4 (S : Finset ℕ) (ho : ∀ p ∈ S, p%2 = 1) :
    (∑ p ∈ S, if p%4 = 3 then 1 else 0 : ZMod 2) =
      if (∏ p ∈ S, p)%4 = 3 then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert p s hp ih =>
    have ho' : ∀ q ∈ s, q%2=1 := fun q hq => ho q (by simp [hq])
    have hpo := ho p (by simp)
    have hs : Odd (∏ q ∈ s, q) := by
      exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one (fun q hq => Nat.odd_iff.mpr (ho' q hq))
    rw [Nat.odd_iff] at hs
    rw [Finset.sum_insert hp,Finset.prod_insert hp,ih ho',Nat.mul_mod]
    rcases (by omega : p%4=1 ∨ p%4=3) with h|h <;>
      rcases (by omega : (∏ q ∈ s, q)%4=1 ∨ (∏ q ∈ s, q)%4=3) with hh|hh <;>
      rw [h,hh] <;> decide

private lemma parity_D {D : ℕ} (hd : Squarefree D) (h8 : D%8 = 5 ∨ D%8=7) :
    (∑ p ∈ D.primeFactors, if p%4 = 3 then 1 else 0 : ZMod 2) =
      if D%4 = 3 then 1 else 0 := by
  have ho (p : ℕ) (hp : p ∈ D.primeFactors) : p%2 = 1 := by
    rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with h|h
    · have hdiv := Nat.dvd_of_mem_primeFactors hp
      rw [h] at hdiv
      omega
    exact h
  rw [parity4 _ ho, Nat.prod_primeFactors_of_squarefree hd]

private lemma support_sum {D j : ℕ} (hd : Squarefree D) (hj : j ∣ D) (h7 : j%8 = 7) :
    (∑ p : ↥D.primeFactors,
      (if p.val%4=3 then 1 else 0 : ZMod 2)*(if p.val ∣ j then 1 else 0)) = 1 := by
  have hf : D.primeFactors.filter (fun q => q ∣ j) = j.primeFactors := by
    ext q
    simp only [Finset.mem_filter,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.1,h.2,(Squarefree.squarefree_of_dvd hj hd).ne_zero⟩,
      fun h => ⟨⟨h.1,h.2.1.trans hj,hd.ne_zero⟩,h.2.1⟩⟩
  have h := parity_D (Squarefree.squarefree_of_dvd hj hd) (.inr h7)
  rw [if_pos (by omega : j%4=3),←hf,Finset.sum_filter] at h
  rw [← Finset.sum_subtype D.primeFactors (fun _ => Iff.rfl)
    (fun q : ℕ => (if q%4=3 then 1 else 0 : ZMod 2)*(if q ∣ j then 1 else 0))]
  simpa only [mul_ite,mul_one,mul_zero] using h

private lemma support_injective {D j k : ℕ} (hD : Squarefree D) (hj : j ∣ D) (hk : k ∣ D)
    (h : ∀ p ∈ D.primeFactors, (if p ∣ j then 1 else 0 : ZMod 2) = if p ∣ k then 1 else 0) :
    j = k := by
  have hj' := Squarefree.squarefree_of_dvd hj hD
  have hk' := Squarefree.squarefree_of_dvd hk hD
  have sub {m n : ℕ} (hm : m ∣ D) (hn : Squarefree n)
      (hnm : ∀ p ∈ D.primeFactors,
        (if p ∣ m then 1 else 0 : ZMod 2) = if p ∣ n then 1 else 0) :
      m.primeFactors ⊆ n.primeFactors := by
    intro p hp
    have e := hnm p (Nat.primeFactors_mono hm hD.ne_zero hp)
    rw [if_pos (Nat.dvd_of_mem_primeFactors hp)] at e
    have hpn : p ∣ n := by
      by_contra g
      rw [if_neg g] at e
      exact one_ne_zero e
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpn,hn.ne_zero⟩
  have eq := Finset.Subset.antisymm (sub hj hk' h) (sub hk hj' (fun p hp => (h p hp).symm))
  calc
    _ = ∏ p ∈ j.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hj').symm
    _ = _ := by rw [eq,Nat.prod_primeFactors_of_squarefree hk']

private lemma legBit_mul {p : ℕ} [Fact p.Prime] (a b : ℤ)
    (ha : (a:ZMod p) ≠ 0) (hb : (b:ZMod p) ≠ 0) :
    (if legendreSym p (a*b) = -1 then 1 else 0 : ZMod 2) =
      (if legendreSym p a = -1 then 1 else 0) +
        (if legendreSym p b = -1 then 1 else 0) := by
  rw [legendreSym.mul]
  rcases legendreSym.eq_one_or_neg_one p ha with h|h <;>
    rcases legendreSym.eq_one_or_neg_one p hb with g|g <;> rw [h,g] <;> decide

private lemma legBit_product {p : ℕ} [Fact p.Prime] (T : Finset ℕ)
    (ht : ∀ q ∈ T, ¬ p ∣ q) :
    (∑ q ∈ T, if legendreSym p q = -1 then 1 else 0 : ZMod 2) =
      if legendreSym p (↑(∏ q ∈ T, q):ℤ) = -1 then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp [legendreSym.at_one]
  | @insert a t hat ih =>
    have ha : (a:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp (ht a (by simp))
    have ht' : ∀ q ∈ t, ¬p ∣ q := fun q hq => ht q (by simp [hq])
    have hv : ((∏ q ∈ t, q : ℕ):ZMod p) ≠ 0 := by
      push_cast
      exact Finset.prod_ne_zero_iff.mpr fun q hq =>
        mt (ZMod.natCast_eq_zero_iff q p).mp (ht' q hq)
    rw [Finset.sum_insert hat,Finset.prod_insert hat,ih ht',Nat.cast_mul,
      legBit_mul _ _ (by simpa using ha) (by simpa using hv)]

private lemma legBit_signed {p : ℕ} [Fact p.Prime] (a e : ℤ) (ha : (a:ZMod p) ≠ 0)
    (he : (e:ZMod p) ≠ 0) (h : ∃ t : ZMod p, (a:ZMod p) = (e:ZMod p)*t^2) :
    (if legendreSym p a = -1 then 1 else 0 : ZMod 2) =
      (if legendreSym p e = -1 then 1 else 0) := by
  obtain ⟨t,ht⟩ := h
  have h1 : legendreSym p (a*e) = 1 := by
    apply (legendreSym.eq_one_iff p (by rw [Int.cast_mul]; exact mul_ne_zero ha he)).mpr
    refine ⟨(e:ZMod p)*t, ?_⟩
    rw [Int.cast_mul,ht]
    ring
  have h2 := legBit_mul (p:=p) a e ha he
  rw [h1,if_neg (by decide : (1:ℤ) ≠ -1)] at h2
  exact add_right_cancel (h2.symm.trans (CharTwo.add_self_eq_zero _).symm)

private lemma switch_part {D A p : ℕ} (hD : Squarefree D) (hA : A ∣ D) :
    let E := if p ∣ A then D/A else A
    E ∣ D ∧
      ∀ q : ℕ, q.Prime → q ∣ D → (q ∣ E ↔ ¬(q ∣ A ↔ p ∣ A)) := by
  intro E
  by_cases ha : p ∣ A
  · simp only [E, if_pos ha, ha, iff_true]
    have hcop := Nat.coprime_of_squarefree_mul
      (show Squarefree (A*(D/A)) by rw [Nat.mul_div_cancel' hA]; exact hD)
    refine ⟨Nat.div_dvd_of_dvd hA,fun q hq hqD => ⟨fun he hqa =>
      hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop hqa he),fun hqa => ?_⟩⟩
    rw [← Nat.mul_div_cancel' hA] at hqD
    exact (hq.dvd_mul.mp hqD).resolve_left hqa
  · simp [E,ha,hA]

-- In row p the selected divisor is replaced by its complement precisely when p divides it.
private lemma switch_product {D A p : ℕ} [hp : Fact p.Prime] (hD : Squarefree D)
    (hA : A ∣ D) (hpd : p ∣ D) :
    let E := if p ∣ A then D/A else A
    (E : ZMod p) ≠ 0 ∧
      (∑ q ∈ D.primeFactors, (if legendreSym p q = -1 then 1 else 0 : ZMod 2) *
        ((if q ∣ A then 1 else 0) + (if p ∣ A then 1 else 0))) =
      (if legendreSym p E = -1 then 1 else 0) := by
  intro E
  obtain ⟨he,hs⟩ := (switch_part (p:=p) hD hA)
  have hne : ¬p ∣ E := by simp [E, hs p hp.out hpd]
  have hf : D.primeFactors.filter (fun q => q ∣ E) = E.primeFactors := by
    ext q
    simp only [Finset.mem_filter,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.1,h.2,(Squarefree.squarefree_of_dvd he hD).ne_zero⟩,
      fun h => ⟨⟨h.1,h.2.1.trans he,hD.ne_zero⟩,h.2.1⟩⟩
  refine ⟨mt (ZMod.natCast_eq_zero_iff E p).mp hne, ?_⟩
  have hp' := legBit_product (p:=p) E.primeFactors
    (fun q hq h => hne (h.trans (Nat.dvd_of_mem_primeFactors hq)))
  rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd he hD), ←hf,
    Finset.sum_filter] at hp'
  refine Eq.trans ?_ hp'
  apply Finset.sum_congr rfl
  intro q hq
  have hiff : q ∣ E ↔ ¬(q ∣ A ↔ p ∣ A) :=
    hs q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  rw [if_congr hiff rfl rfl]
  by_cases u : p ∣ A <;> by_cases v : q ∣ A <;>
    simp [u,v,CharTwo.add_self_eq_zero]

private lemma symbol_sign {p : ℕ} [hp : Fact p.Prime] (h : p ≠ 2) :
    (if legendreSym p (-1) = -1 then 1 else 0 : ZMod 2) =
      if p%4 = 3 then 1 else 0 := by
  have hodd := (Nat.Prime.eq_two_or_odd hp.out).resolve_left h
  rw [legendreSym.at_neg_one h,ZMod.χ₄_nat_eq_if_mod_four]
  rcases (by omega : p%4=1 ∨ p%4=3) with h4|h4 <;> norm_num [hodd,h4]

private lemma symbol_recip {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (if legendreSym p q = -1 then 1 else 0 : ZMod 2) +
      (if legendreSym q p = -1 then 1 else 0) =
      (if p%4 = 3 then 1 else 0) * (if q%4 = 3 then 1 else 0) := by
  have hp' := ((Nat.Prime.eq_two_or_odd hp.out).resolve_left hp2)
  have hq' := ((Nat.Prime.eq_two_or_odd hq.out).resolve_left hq2)
  by_cases h : p%4=1
  · rw [legendreSym.quadratic_reciprocity_one_mod_four h hq2,CharTwo.add_self_eq_zero]
    norm_num [h]
  by_cases h' : q%4=1
  · rw [legendreSym.quadratic_reciprocity_one_mod_four h' hp2, CharTwo.add_self_eq_zero]
    norm_num [h']
  have ha : p%4=3 := by omega
  have hb : q%4=3 := by omega
  have hn : (q:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q p).mp
    (mt (Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp hpq)
  rw [legendreSym.quadratic_reciprocity_three_mod_four ha hb]
  rcases legendreSym.eq_one_or_neg_one p (a:=(q:ℤ)) (by simpa using hn) with g|g <;>
    norm_num [ha,hb,g]

private lemma divisor_rows {D A B p : ℕ} [hp : Fact p.Prime] (hD : Squarefree D) (h8 : D%8 = 5)
    (hA : A ∣ D) (hB : B ∣ D) (hpd : p ∣ D)
    (h : ∃ z w : ZMod p,
        ((if p ∣ A then D/A else A : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * z^2 ∧
        ((if p ∣ B then D/B else B : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * (if p ∣ A then 2 else 1) * w^2) :
    let L := fun C : ℕ => ∑ q ∈ D.primeFactors,
      (if legendreSym p q = -1 then 1 else 0 : ZMod 2) *
        ((if q ∣ C then 1 else 0) + (if p ∣ C then 1 else 0))
    let y : ZMod 2 := if p%4 = 3 then 1 else 0
    let z : ZMod 2 := if legendreSym p 2 = -1 then 1 else 0
    L A = y * (if p ∣ B then 1 else 0) ∧
      L B = y * (if p ∣ B then 1 else 0) + z * (if p ∣ A then 1 else 0) := by
  intro L y z
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hne : (2 : ZMod p) ≠ 0 := by
    have h' : ¬ p ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hp2
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h'
  obtain ⟨hna,hla⟩ := switch_product hD hA hpd
  obtain ⟨hnb,hlb⟩ := switch_product hD hB hpd
  obtain ⟨u,v,hu,hv⟩ := h
  let e : ℤ := if p ∣ B then -1 else 1
  let f : ℤ := if p ∣ A then 2 else 1
  have he : (e:ZMod p) ≠ 0 := by unfold e; split <;> simp
  have hf : (f:ZMod p) ≠ 0 := by unfold f; split <;> simp [hne]
  have he' : (if legendreSym p e = -1 then 1 else 0 : ZMod 2) =
      y * (if p ∣ B then 1 else 0) := by
    unfold e y
    split <;> simp [symbol_sign hp2,legendreSym.at_one]
  have hf' : (if legendreSym p f = -1 then 1 else 0 : ZMod 2) =
      z * (if p ∣ A then 1 else 0) := by
    unfold f z
    split <;> simp [legendreSym.at_one]
  have ee : (e:ZMod p) = if p ∣ B then -1 else 1 := by unfold e; split <;> simp
  have ff : (f:ZMod p) = if p ∣ A then 2 else 1 := by unfold f; split <;> simp
  unfold L
  rw [hla,hlb,←he',←hf',←legBit_mul _ _ he hf]
  constructor
  · apply legBit_signed _ _ (by rw [Int.cast_natCast]; exact hna) he
    exact ⟨u,by rw [Int.cast_natCast,ee]; exact hu⟩
  · apply legBit_signed _ _ (by rw [Int.cast_natCast]; exact hnb) (by rw [Int.cast_mul]; exact mul_ne_zero he hf)
    exact ⟨v,by rw [Int.cast_natCast,Int.cast_mul,ee,ff]; exact hv⟩

-- Quadratic reciprocity gives G plus its transpose off the diagonal. The residues of D and j control the two parity sums.
private lemma line_to_border {j D : ℕ} (hd : Squarefree D) (h5 : D%8=5)
    (hj : j ∣ D) (h7 : j%8=7) :
    (
    let ι := ↥D.primeFactors
    let χ : ι → ℤ → ZMod 2 := fun p m =>
      if @legendreSym p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ m = -1 then 1 else 0
    let G : ι → ι → ZMod 2 := fun p q => χ p q.val
    let y : ι → ZMod 2 := fun p => if p.val % 4 = 3 then 1 else 0
    let z : ι → ZMod 2 := fun p => χ p 2
    let L := fun (f : ι → ZMod 2) (p : ι) => ∑ q, G p q * (f q + f p)
    let a₀ : ι → ZMod 2 := fun p => if p.val ∣ j then 1 else 0
    ∃ b₀ : ι → ZMod 2, (∀ a b : ι → ZMod 2, (∀ p, L a p = y p*b p ∧ L b p = y p*b p + z p*a p) ↔
      (a = 0 ∧ b = 0) ∨ (a = a₀ ∧ b = b₀))) →
    (
    let ι := ↥D.primeFactors
    let χ : ι → ℤ → ZMod 2 := fun p m =>
      if @legendreSym p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ m = -1 then 1 else 0
    let G : ι → ι → ZMod 2 := fun p q => χ p q.val
    let y : ι → ZMod 2 := fun p => if p.val % 4 = 3 then 1 else 0
    let z : ι → ZMod 2 := fun p => χ p 2
    let L := fun (f : ι → ZMod 2) (p : ι) => ∑ q, G p q * (f q + f p)
    let T := fun (f : ι → ZMod 2) (p : ι) => ∑ q, (G q p * f q + G p q * f p)
    let Y := fun f : ι → ZMod 2 => ∑ p, y p * f p
    ∀ (x a : ι → ZMod 2) (t : ZMod 2),
      (∀ p, L x p + T x p + T a p = 0 ∧ L x p + z p*a p + y p*t = 0) →
      Y a = 0 → x = 0 ∧ a = 0 ∧ t = 0) ∧
    (∀ A B : ℕ, (A ∣ D ∧ B ∣ D ∧ (∀ p : ℕ, p.Prime → p ∣ D → ∃ z w : ZMod p,
        ((if p ∣ A then D/A else A : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * z^2 ∧
        ((if p ∣ B then D/B else B : ℕ) : ZMod p) =
          (if p ∣ B then -1 else 1) * (if p ∣ A then 2 else 1) * w^2)) →
        (A = 1 ∧ B = 1) ∨ A = j) := by
  intro h
  let ι := ↥D.primeFactors
  let χ : ι → ℤ → ZMod 2 := fun p m =>
    if @legendreSym p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ m = -1 then 1 else 0
  let G : ι → ι → ZMod 2 := fun p q => χ p q.val
  let y : ι → ZMod 2 := fun p => if p.val % 4 = 3 then 1 else 0
  let z : ι → ZMod 2 := fun p => χ p 2
  let L := fun (f : ι → ZMod 2) (p : ι) => ∑ q, G p q * (f q + f p)
  let ind (m : ℕ) : ι → ZMod 2 := fun p => if p.val ∣ m then 1 else 0
  let a₀ : ι → ZMod 2 := ind j
  obtain ⟨b₀,hb⟩ : ∃ b₀ : ι → ZMod 2, (∀ a b : ι → ZMod 2, (∀ p, L a p = y p*b p ∧ L b p = y p*b p + z p*a p) ↔
      (a = 0 ∧ b = 0) ∨ (a = a₀ ∧ b = b₀)) := h
  have nodd (p : ι) : p.val ≠ 2 := by
    have hpd := Nat.dvd_of_mem_primeFactors p.property
    intro e
    rw [e] at hpd
    omega
  have hG (p q : ι) : G p q + G q p = y p*y q + if p=q then y p else 0 := by
    by_cases e : p = q
    · subst q
      rw [if_pos rfl,CharTwo.add_self_eq_zero]
      unfold y
      split <;> decide
    rw [if_neg e,add_zero]
    let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let _ : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩
    exact symbol_recip (nodd p) (nodd q) (fun he => e (Subtype.ext he))
  have hy : ∑ p, y p = 0 := by
    have hsum := parity_D hd (.inl h5)
    rw [if_neg (by omega : ¬D%4=3),Finset.sum_subtype D.primeFactors (fun _ => Iff.rfl)] at hsum
    exact hsum
  have ha : ∑ p, y p*a₀ p = 1 := support_sum hd hj h7
  refine ⟨bordered_injective G y z a₀ b₀ hG hy ha hb,?_⟩
  intro A B hab
  obtain ⟨hA,hB,hp⟩ := hab
  have ht (p : ι) (C : ℕ) :
      L (ind C) p =
      ∑ q ∈ D.primeFactors, χ p q *
        ((if q ∣ C then 1 else 0) + (if p.val ∣ C then 1 else 0)) := by
    rw [Finset.sum_subtype D.primeFactors (fun _ => Iff.rfl)]
  have hsol (p : ι) : L (ind A) p = y p*ind B p ∧
      L (ind B) p = y p*ind B p + z p*ind A p := by
    have hp' := Nat.prime_of_mem_primeFactors p.property
    have hd' := Nat.dvd_of_mem_primeFactors p.property
    let _ : Fact p.val.Prime := ⟨hp'⟩
    rw [ht p A,ht p B]
    exact divisor_rows hd h5 hA hB hd' (hp _ hp' hd')
  have triv {C : ℕ} (hC : C ∣ D) (he : ind C = 0) : C = 1 := by
    apply support_injective hd hC (one_dvd D)
    intro p hp'
    have hpo := (Nat.prime_of_mem_primeFactors hp').not_dvd_one
    rw [if_neg hpo]
    exact congrFun he ⟨p,hp'⟩
  rcases (hb (ind A) (ind B)).mp hsol with ⟨e,f⟩|⟨e,_⟩
  · exact Or.inl ⟨triv hA e,triv hB f⟩
  · exact Or.inr (support_injective hd hA hj (fun p h => congrFun e ⟨p,h⟩))

-- Selection of the two kinds of auxiliary primes in Theorem 2.3 of Bhargava and Burungale.
private lemma local_sign {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (u : ZMod 2) :
    ∃ a : ℕ, ¬q ∣ a ∧ ∀ p : ℕ, p ≡ a [MOD q] →
    (if @legendreSym q ⟨hq⟩ p = -1 then 1 else 0 : ZMod 2) = u := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h01 : u = 0 ∨ u = 1 := by revert u; decide
  rcases h01 with rfl|rfl
  · refine ⟨1,hq.not_dvd_one,?_⟩
    intro p hp
    have eq := (ZMod.natCast_eq_natCast_iff p 1 q).mpr hp
    have he : IsSquare (((p:ℕ):ℤ):ZMod q) := by rw [Int.cast_natCast,eq]; simp
    rw [if_neg (fun h => (legendreSym.eq_neg_one_iff q).mp h he)]
  · obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F:=ZMod q) (by rw [ringChar.eq (ZMod q) q]; exact hq2)
    have hn : ¬q ∣ x.val := by
      intro hd
      have e := (ZMod.natCast_eq_zero_iff x.val q).mpr hd
      rw [ZMod.natCast_zmod_val] at e
      apply hx
      rw [e]
      exact ⟨0,by simp⟩
    refine ⟨x.val,hn,?_⟩
    intro p hp
    have eq := (ZMod.natCast_eq_natCast_iff p x.val q).mpr hp
    have he : ¬ IsSquare (((p:ℕ):ℤ):ZMod q) := by rw [Int.cast_natCast,eq,ZMod.natCast_zmod_val]; exact hx
    rw [if_pos ((legendreSym.eq_neg_one_iff q).mpr he)]

private lemma choose_prime :
    ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
      ∀ (u : ℕ → ZMod 2) (B d : ℕ), d = 1 ∨ d = 3 →
      ∃ p : ℕ, B < p ∧ p.Prime ∧ p%8 = d ∧ p ∉ S ∧
        ∀ q ∈ S, ∀ h : q.Prime, (if @legendreSym q ⟨h⟩ p = -1 then 1 else 0 : ZMod 2) = u q := by
  classical
  intro S hs u B d hd
  have hl (q : ℕ) (hq : q ∈ S) := local_sign (hs q hq).1 (hs q hq).2 (u q)
  choose! a ha hf using hl
  let Q := ∏ i ∈ S, i
  have hQ : 0 < Q := Finset.prod_pos fun q hq => (hs q hq).1.pos
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun i => i)) :=
    fun p hp q hq hpq => (Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hpq
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset a (fun i => i) S
    (fun q hq => (hs q hq).1.ne_zero) hpair
  have h8 : Nat.Coprime 8 Q := by
    have hc : Nat.Coprime 2 Q := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes Nat.prime_two (hs q hq).1).mpr (hs q hq).2.symm
    exact hc.pow_left 3
  obtain ⟨c, hc8, hcQ⟩ := Nat.chineseRemainder h8 d b
  have hm (q : ℕ) (hq : q ∈ S) : q ∣ Q := Finset.dvd_prod_of_mem _ hq
  have hc (q : ℕ) (hq : q ∈ S) : c ≡ a q [MOD q] :=
    (hcQ.of_dvd (hm q hq)).trans (hb q hq)
  have hc1 : c.Coprime 8 := by
    have h2 : ¬ 2 ∣ c := by
      rw [hc8.dvd_iff (by decide : 2 ∣ 8)]
      omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right 3
  have hc2 : c.Coprime Q := Nat.Coprime.prod_right fun q hq =>
    ((hs q hq).1.coprime_iff_not_dvd.mpr
      (mt ((hc q hq).dvd_iff (dvd_refl q)).mp (ha q hq))).symm
  obtain ⟨p,hB,hp,hpc⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (show 8*Q ≠ 0 by positivity) (hc1.mul_right hc2)
  have hp8 := (hpc.of_dvd (dvd_mul_right 8 Q)).trans hc8
  have hpa (q : ℕ) (hq : q ∈ S) : p ≡ a q [MOD q] :=
    (hpc.of_dvd (dvd_mul_of_dvd_right (hm q hq) 8)).trans (hc q hq)
  refine ⟨p,hB,hp,?_,?_,fun q hq _ => hf q hq p (hpa q hq)⟩
  · unfold Nat.ModEq at hp8
    omega
  · intro h
    exact ha p h (((hpa p h).dvd_iff (dvd_refl p)).mp (dvd_refl p))

private lemma extra_primes (S I : Finset ℕ) (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (f : ℕ → ℕ) (hf : ∀ i ∈ I, (f i).Prime ∧ f i%8 = 1) :
    ∀ q ∈ S ∪ I.image f, q.Prime ∧ q ≠ 2 := by
  intro q hq
  rcases Finset.mem_union.mp hq with h | h
  · exact hs _ h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hp,h8⟩ := hf i hi
  exact ⟨hp,by omega⟩

-- Insert one prime per edge with the prescribed signs on the old vertices and zero bits on other inserted vertices.
private lemma block_selection :
    ∀ (S I : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    ∀ u : ℕ → ℕ → ZMod 2, ∃ f : ℕ → ℕ,
      Set.InjOn f (↑I : Set ℕ) ∧
      (∀ i ∈ I, (f i).Prime ∧ f i%8=1 ∧ f i ∉ S ∧
        ∀ q ∈ S, ∀ h : q.Prime, (if @legendreSym q ⟨h⟩ (f i) = -1 then 1 else 0 : ZMod 2) = u i q) ∧
      (∀ i ∈ I, ∀ t ∈ I, i ≠ t → ∀ h : (f t).Prime, @legendreSym (f t) ⟨h⟩ (f i) ≠ -1) := by
  classical
  intro S I hs u
  induction I using Finset.induction_on with
  | empty => exact ⟨id,by simp⟩
  | @insert j I hj ih =>
    obtain ⟨f,hf,hg,hp⟩ := ih
    have ht := extra_primes S I hs f (fun i hi => ⟨(hg i hi).1,(hg i hi).2.1⟩)
    obtain ⟨p,_,hpr,h8,hnew,hres⟩ := choose_prime _ ht
      (fun q => if q ∈ S then u j q else 0) 0 1 (Or.inl rfl)
    have hps : p ∉ S := fun h => hnew (Finset.mem_union_left _ h)
    have hdiff (i : ℕ) (hi : i ∈ I) : p ≠ f i := by
      intro h
      exact hnew (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,h.symm⟩))
    have hsq (i : ℕ) (hi : i ∈ I) (h : (f i).Prime) : @legendreSym (f i) ⟨h⟩ p ≠ -1 := by
      have e := hres (f i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)) h
      rw [if_neg (hg i hi).2.2.1] at e
      intro hh
      rw [if_pos hh] at e
      exact one_ne_zero e
    let g := Function.update f j p
    have hj0 : g j = p := Function.update_self j p f
    have hgi (i : ℕ) (hi : i ∈ I) : g i = f i :=
      Function.update_of_ne (by rintro rfl; exact hj hi) _ _
    refine ⟨g,?_,?_,?_⟩
    · intro i him t htm eq
      rcases Finset.mem_insert.mp him with rfl | hi <;>
        rcases Finset.mem_insert.mp htm with rfl | ht
      · rfl
      · rw [hj0,hgi _ ht] at eq
        exact (hdiff _ ht eq).elim
      · rw [hgi _ hi,hj0] at eq
        exact (hdiff _ hi eq.symm).elim
      · rw [hgi _ hi,hgi _ ht] at eq
        exact hf hi ht eq
    · intro i him
      rcases Finset.mem_insert.mp him with rfl | hi
      · rw [hj0]
        refine ⟨hpr,h8,hps,fun q hq h => ?_⟩
        simpa only [if_pos hq] using hres q (Finset.mem_union_left _ hq) h
      · rw [hgi _ hi]
        exact hg _ hi
    · intro i him t htm hne
      rcases Finset.mem_insert.mp him with rfl | hi <;>
        rcases Finset.mem_insert.mp htm with rfl | ht
      · exact (hne rfl).elim
      · rw [hj0,hgi _ ht]
        exact hsq _ ht
      · rw [hgi _ hi,hj0]
        intro h
        let _ : Fact p.Prime := ⟨h⟩
        let _ : Fact (f i).Prime := ⟨(hg i hi).1⟩
        have hm := (hg i hi).2.1
        rw [legendreSym.quadratic_reciprocity_one_mod_four
          (by omega : f i % 4 = 1) (by omega : p ≠ 2)]
        exact hsq _ hi (hg i hi).1
      · rw [hgi _ hi,hgi _ ht]
        exact hp _ hi _ ht hne

-- After inserting the edges the final centre can have arbitrary signs on the whole enlarged vertex set.
private lemma network_selection :
    ∀ (S I : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    ∀ u : ℕ → ℕ → ZMod 2, ∃ f : ℕ → ℕ,
      Set.InjOn f (↑I : Set ℕ) ∧
      (∀ i ∈ I, (f i).Prime ∧ f i%8=1 ∧ f i ∉ S ∧
        ∀ q ∈ S, ∀ h : q.Prime, (if @legendreSym q ⟨h⟩ (f i) = -1 then 1 else 0 : ZMod 2) = u i q) ∧
      (∀ i ∈ I, ∀ t ∈ I, i ≠ t → ∀ h : (f t).Prime, @legendreSym (f t) ⟨h⟩ (f i) ≠ -1) ∧
      (∀ v : ℕ → ZMod 2, ∃ p : ℕ, p.Prime ∧ p%8=3 ∧ p ∉ S ∪ I.image f ∧
        ∀ q ∈ S ∪ I.image f, ∀ h : q.Prime,
          (if @legendreSym q ⟨h⟩ p = -1 then 1 else 0 : ZMod 2) = v q) := by
  intro S I hs u
  obtain ⟨f,hf,hg,hp⟩ := block_selection S I hs u
  refine ⟨f,hf,hg,hp,?_⟩
  intro v
  have ht := extra_primes S I hs f (fun i hi => ⟨(hg i hi).1,(hg i hi).2.1⟩)
  obtain ⟨p,_,hpr,h8,hnew,hres⟩ := choose_prime _ ht v 0 3 (Or.inr rfl)
  exact ⟨p,hpr,h8,hnew,hres⟩

-- The subdivided stars of Theorem 2.3 give this line on both sets of primes.
def H1 : Prop :=
  (∀ (S I : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    ∀ u : ℕ → ℕ → ZMod 2, ∃ f : ℕ → ℕ,
      Set.InjOn f (↑I : Set ℕ) ∧
      (∀ i ∈ I, (f i).Prime ∧ f i%8=1 ∧ f i ∉ S ∧
        ∀ q ∈ S, ∀ h : q.Prime, (if @legendreSym q ⟨h⟩ (f i) = -1 then 1 else 0 : ZMod 2) = u i q) ∧
      (∀ i ∈ I, ∀ t ∈ I, i ≠ t → ∀ h : (f t).Prime, @legendreSym (f t) ⟨h⟩ (f i) ≠ -1) ∧
      (∀ v : ℕ → ZMod 2, ∃ p : ℕ, p.Prime ∧ p%8=3 ∧ p ∉ S ∪ I.image f ∧
        ∀ q ∈ S ∪ I.image f, ∀ h : q.Prime,
          (if @legendreSym q ⟨h⟩ p = -1 then 1 else 0 : ZMod 2) = v q)) →
  ∀ j k : ℕ, Squarefree j → Squarefree k → j%8 = 7 → k%8 = 1 → 1 < k → j.Coprime k →
    (∀ p : ℕ, p.Prime → p ∣ j → IsSquare (k : ZMod p)) →
    (∀ p : ℕ, p.Prime → p ∣ k → IsSquare (j : ZMod p)) →
    ∃ n : ℕ, ∀ D : ℕ, D = n ∨ D = n*k → Squarefree D ∧ D%8 = 5 ∧ j ∣ D ∧
    let ι := ↥D.primeFactors
    let χ : ι → ℤ → ZMod 2 := fun p m =>
      if @legendreSym p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ m = -1 then 1 else 0
    let G : ι → ι → ZMod 2 := fun p q => χ p q.val
    let y : ι → ZMod 2 := fun p => if p.val % 4 = 3 then 1 else 0
    let z : ι → ZMod 2 := fun p => χ p 2
    let L := fun (f : ι → ZMod 2) (p : ι) => ∑ q, G p q * (f q + f p)
    let a₀ : ι → ZMod 2 := fun p => if p.val ∣ j then 1 else 0
    ∃ b₀ : ι → ZMod 2, (∀ a b : ι → ZMod 2, (∀ p, L a p = y p*b p ∧ L b p = y p*b p + z p*a p) ↔
      (a = 0 ∧ b = 0) ∨ (a = a₀ ∧ b = b₀))

-- The single-curve genus-point input of Tian, Yuan and Zhang in the form
-- of Smith, Theorems 2.1 and 2.2, Table 2, row 5(b). L and T are transposes.
def H2 : Prop :=
  ∀ D : ℕ, Squarefree D → D%8 = 5 →
    (
    let ι := ↥D.primeFactors
    let χ : ι → ℤ → ZMod 2 := fun p m =>
      if @legendreSym p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩ m = -1 then 1 else 0
    let G : ι → ι → ZMod 2 := fun p q => χ p q.val
    let y : ι → ZMod 2 := fun p => if p.val % 4 = 3 then 1 else 0
    let z : ι → ZMod 2 := fun p => χ p 2
    let L := fun (f : ι → ZMod 2) (p : ι) => ∑ q, G p q * (f q + f p)
    let T := fun (f : ι → ZMod 2) (p : ι) => ∑ q, (G q p * f q + G p q * f p)
    let Y := fun f : ι → ZMod 2 => ∑ p, y p * f p
    ∀ (x a : ι → ZMod 2) (t : ZMod 2),
      (∀ p, L x p + T x p + T a p = 0 ∧ L x p + z p*a p + y p*t = 0) →
      Y a = 0 → x = 0 ∧ a = 0 ∧ t = 0) →
    ∃ x y : ℚ, y^2 = x^3 - (D:ℚ)^2*x ∧ y ≠ 0

theorem main : H1 → H2 → OMA.R_mo_395188_R1_H1_R1_H1_R1.H3 := by
  intro h₁ h₂
  refine ⟨0,?_⟩
  intro n g u _ _ hg hg7 hu hul hdiv c guard
  obtain ⟨j,k,r,d,hj,hk,h7,h1,hjk,hkj,hjk',hc,hd⟩ := bb_normal hg hg7 hu hul hdiv
  have hk1 : 1 < k := by
    by_contra! hle
    have he : k = 1 := by omega
    rw [he,Nat.cast_one,one_mul] at hd
    have hguard : ∀ v : ℚ, IsSquare (c*v) → IsSquare (1+v) → ¬IsSquare ((1-c)*(1-v)) := guard
    apply hguard 0
    · simp
    · simp
    · exact ⟨d,by rw [sub_zero,mul_one,← pow_two]; exact hd⟩
  obtain ⟨m,hm⟩ := h₁ network_selection j k hj hk h7 h1 hk1 hjk hkj hjk'
  have point (D : ℕ) (e : D = m ∨ D = m*k) :
      ∃ x y a : ℚ, x = j*a^2 ∧ y^2 = x^3 - (D:ℚ)^2*x ∧ y ≠ 0 := by
    obtain ⟨hD,h5,hjD,hline⟩ := hm D e
    obtain ⟨hborder,hforce⟩ := line_to_border hD h5 hjD h7 hline
    exact point_from_unique hD h5 hforce (triangle_of_any (by omega) (h₂ D hD h5 hborder))
  obtain ⟨x,y,a,hx,he,hy⟩ := point m (.inl rfl)
  obtain ⟨X,Y,b,hX,hE,hY⟩ := point (m*k) (.inr rfl)
  rw [Nat.cast_mul] at hE
  have hc0 : u^2/(g:ℚ) ≠ 0 := by positivity
  exact quartic_pair hc hc0 hd hx he hy hX hE hY

end OMA.R_mo_395188_R1_H1_R1_H1_R1_H3_R1
