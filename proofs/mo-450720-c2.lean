import OMAStatements.S_mo_450720_c2
import Mathlib

namespace OMA.P_mo_450720_c2
section poly
open Polynomial

/-- two real polynomials with a common complex root, the first irreducible -/
theorem dvd_of_root {p q : ℝ[X]} (hp : Irreducible p) {w : ℂ} (hw : aeval w p = 0)
    (hq : aeval w q = 0) : p ∣ q := by
  by_contra h
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd).2 h
  have := congrArg (aeval w) hab
  simp [hw, hq] at this

theorem lift_sqrt {p T s : ℝ[X]} (hc : IsCoprime p (2 * s)) (h0 : p ∣ s ^ 2 - T) (k : ℕ) :
    ∃ r, p ∣ r - s ∧ p ^ (k + 1) ∣ r ^ 2 - T := by
  induction k with
  | zero => exact ⟨s, by simp, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨r, ⟨d, hd⟩, ⟨m, hm⟩⟩ := ih
    obtain ⟨b, a, hab⟩ := hc
    refine ⟨r - a * m * p ^ (k + 1), ⟨d - a * m * p ^ k, ?_⟩,
      ⟨m * b - 2 * a * m * d + a ^ 2 * m ^ 2 * p ^ k, ?_⟩⟩
    · linear_combination hd
    · linear_combination hm - m * p ^ (k + 1) * hab - 2 * a * m * p ^ (k + 1) * hd

theorem sqrt_poly {p T s : ℝ[X]} (hp : Irreducible p) {w : ℂ} (hw : aeval w p = 0)
    (hs : aeval w s ^ 2 = aeval w T) (hT : aeval w T ≠ 0) (k : ℕ) :
    ∃ r, p ^ k ∣ r ^ 2 - T := by
  have h0 : p ∣ s ^ 2 - T := dvd_of_root hp hw (by simp [hs])
  have hc : IsCoprime p (2 * s) := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨d, hd⟩
    have := congrArg (aeval w) hd
    have h2 : (2 : ℂ) * aeval w s = 0 := by simpa [hw, map_ofNat] using this
    have h3 : aeval w s = 0 := by simpa using h2
    rw [h3] at hs
    exact hT (by rw [← hs]; simp)
  obtain ⟨r, -, h⟩ := lift_sqrt hc h0 k
  exact ⟨r, (pow_dvd_pow _ (Nat.le_succ k)).trans h⟩

theorem sqrt_poly_im {p T : ℝ[X]} (hp : Irreducible p) {w : ℂ} (hw : aeval w p = 0)
    (him : w.im ≠ 0) (hT : aeval w T ≠ 0) (k : ℕ) :
    ∃ r, p ^ k ∣ r ^ 2 - T := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (aeval w T) (n := 2) (by norm_num)
  refine sqrt_poly (s := C (t.re - t.im / w.im * w.re) + C (t.im / w.im) * X) hp hw ?_ hT k
  rw [← ht]
  congr 1
  apply Complex.ext
  · simp
  · simp [him]

section abs
variable {A : Type} [Ring A] [Algebra ℝ A] (s : A →ₗ[ℝ] A)

theorem s_pow (hs : ∀ x y, s (x * y) = s y * s x) (h1 : s 1 = 1) {z : A} (hz : s z = z) (k : ℕ) :
    s (z ^ k) = z ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ, hs, ih, hz, ← pow_succ', pow_succ]

theorem s_aeval (hs : ∀ x y, s (x * y) = s y * s x) (h1 : s 1 = 1) {z : A} (hz : s z = z)
    (p : ℝ[X]) : s (aeval z p) = aeval z p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, s_pow s hs h1 hz]

theorem comm_aeval {x z : A} (h : Commute x z) (p : ℝ[X]) : Commute x (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add_right hq
  | monomial k a =>
    rw [aeval_monomial]
    exact (show Commute x (algebraMap ℝ A a) from (Algebra.commutes a x).symm).mul_right (h.pow_right k)

theorem root_of_dvd {e z : A} (he : e * e = e) (hez : Commute e z) {p r T : ℝ[X]} {k : ℕ}
    (h : e * aeval z p ^ k = 0) (hr : p ^ k ∣ r ^ 2 - T) :
    (e * aeval z r) * (e * aeval z r) = e * aeval z T := by
  obtain ⟨d, hd⟩ := hr
  have h2 : aeval z r * aeval z r = aeval z T + aeval z p ^ k * aeval z d := by
    have := congrArg (aeval z) (sub_eq_iff_eq_add.1 hd)
    simp only [map_pow, map_add, map_mul, pow_two] at this
    rw [this, add_comm]
  have hc := comm_aeval hez r
  calc _ = (e * e) * (aeval z r * aeval z r) := by
        rw [mul_assoc, ← mul_assoc (aeval z r) e, ← hc.eq, mul_assoc, mul_assoc]
    _ = _ := by rw [he, h2, mul_add, ← mul_assoc, h, zero_mul, add_zero]

variable [FiniteDimensional ℝ A]

theorem primary (hs : ∀ x y, s (x * y) = s y * s x) (h1 : s 1 = 1) {e h z : A}
    (he : e * e = e) (hse : s e = e) (he0 : e ≠ 0) (hz : s z = z)
    (hez : Commute e z) (hhz : Commute h z) (heh : Commute e h)
    (H : ∀ f : A, f * f = f → s f = f → e * f = f → f * e = f → Commute f h → f = 0 ∨ f = e) :
    ∃ (p : ℝ[X]) (k : ℕ), Irreducible p ∧ e * aeval z p ^ k = 0 := by
  -- minimal degree argument through the annihilator ideal
  let I : Ideal ℝ[X] :=
    { carrier := {p | e * aeval z p = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [← mul_assoc, (comm_aeval hez c).eq, mul_assoc, hx, mul_zero] }
  have hI : ∀ p, p ∈ I ↔ e * aeval z p = 0 := fun p => Iff.rfl
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  have hg' : ∀ p, g ∣ p ↔ e * aeval z p = 0 := by
    intro p
    rw [← hI, hg]
    exact Ideal.mem_span_singleton.symm
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hint : IsIntegral ℝ z := IsIntegral.of_finite ℝ z
    have := (hg' (minpoly ℝ z)).2 (by simp)
    exact minpoly.ne_zero hint (zero_dvd_iff.1 this)
  have hgu : ¬ IsUnit g := by
    intro hu
    have := (hg' 1).1 (hu.dvd)
    simp at this
    exact he0 this
  obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  obtain ⟨m, hm, hpm⟩ :=
    (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hg0).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity p g = k at hm
  refine ⟨p, k, hp, ?_⟩
  obtain ⟨u, v, huv⟩ := ((hp.coprime_iff_not_dvd).2 hpm).pow_left (m := k)
  have hab : aeval z (u * p ^ k) + aeval z (v * m) = 1 := by
    rw [← map_add, huv, map_one]
  have hab0 : e * (aeval z (u * p ^ k) * aeval z (v * m)) = 0 := by
    rw [← map_mul, ← hg', hm]
    exact ⟨u * v, by ring⟩
  have hsa := s_aeval s hs h1 hz (u * p ^ k)
  have hea := comm_aeval hez (u * p ^ k)
  have hha := comm_aeval hhz (u * p ^ k)
  have hau : aeval z (u * p ^ k) = aeval z p ^ k * aeval z u := by
    rw [mul_comm, map_mul, map_pow]
  have hbm : aeval z (v * m) = aeval z m * aeval z v := by
    rw [mul_comm, map_mul]
  have hmp : aeval z (v * m) * aeval z p ^ k = aeval z g * aeval z v := by
    rw [← map_pow, ← map_mul, ← map_mul, hm]
    congr 1
    ring
  have hma : aeval z (u * p ^ k) * aeval z m = aeval z g * aeval z u := by
    rw [← map_mul, ← map_mul, hm]
    congr 1
    ring
  have heg : e * aeval z g = 0 := (hg' g).1 dvd_rfl
  generalize aeval z (u * p ^ k) = a at *
  generalize aeval z (v * m) = b at *
  have haa : e * (a * a) = e * a := by
    have : a * a = a - a * b := by
      rw [eq_sub_iff_add_eq, ← mul_add, hab, mul_one]
    rw [this, mul_sub, hab0, sub_zero]
  rcases H (e * a) (by rw [mul_assoc, ← mul_assoc a, ← hea.eq, ← mul_assoc, ← mul_assoc, he,
      mul_assoc, haa]) (by rw [hs, hsa, hse, hea.eq]) (by rw [← mul_assoc, he])
      (by rw [mul_assoc, ← hea.eq, ← mul_assoc, he]) (heh.mul_left hha.symm) with h0 | h0
  · have : e = e * b := by
      calc e = e * (a + b) := by rw [hab, mul_one]
        _ = _ := by rw [mul_add, h0, zero_add]
    rw [this, mul_assoc, hmp, ← mul_assoc, heg, zero_mul]
  · exfalso
    have h2 : e * aeval z m = 0 := by
      rw [← h0, mul_assoc, hma, ← mul_assoc, heg, zero_mul]
    rw [← hg', hm] at h2
    exact hpm (hpg.trans (hm ▸ h2))

theorem finrank_lt {e g : A} (h0 : g * g = g) (h1 : e * g = g) (h2 : g * e = g) (hne : g ≠ e) :
    Module.finrank ℝ (LinearMap.range (LinearMap.mulLeft ℝ g)) <
      Module.finrank ℝ (LinearMap.range (LinearMap.mulLeft ℝ e)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨g * x, by simp [← mul_assoc, h1]⟩
  · intro h
    have : e ∈ LinearMap.range (LinearMap.mulLeft ℝ g) := by
      rw [h]; exact ⟨1, by simp⟩
    obtain ⟨x, hx⟩ := this
    simp only [LinearMap.mulLeft_apply] at hx
    apply hne
    rw [← h2, ← hx, ← mul_assoc, h0]

/-- the final block: no splitting idempotent -/
theorem block (hs : ∀ x y, s (x * y) = s y * s x) (h1 : s 1 = 1) {e h : A}
    (hsh : s h = h) (hu : IsUnit h)
    (he : e * e = e) (hse : s e = e) (he0 : e ≠ 0) (heh : Commute e h)
    (E : ∀ (l : ℝ) (k : ℕ), e * (h - algebraMap ℝ A l) ^ k = 0 → ∃ z, s z = z ∧ Commute e z ∧
      Commute h z ∧ ∀ (l : ℝ) (k : ℕ), e * (z - algebraMap ℝ A l) ^ k ≠ 0)
    (H : ∀ f : A, f * f = f → s f = f → e * f = f → f * e = f → Commute f h → f = 0 ∨ f = e) :
    ∃ p, s p = p ∧ e * p = p ∧ p * e = p ∧ p * p = e * h := by
  have real : ∀ (z : A) (p : ℝ[X]) (k : ℕ), Irreducible p → e * aeval z p ^ k = 0 →
      ∀ w : ℂ, aeval w p = 0 → w.im = 0 → e * (z - algebraMap ℝ A w.re) ^ k = 0 := by
    intro z p k hp hk w hw him
    have hd : p ∣ X - C w.re := by
      refine dvd_of_root hp hw ?_
      apply Complex.ext <;> simp [him]
    obtain ⟨d, hd⟩ := pow_dvd_pow_of_dvd hd k
    have := congrArg (aeval z) hd
    simp only [map_pow, map_sub, map_mul, aeval_X, aeval_C] at this
    rw [this, ← mul_assoc, hk, zero_mul]
  have exroot : ∀ p : ℝ[X], Irreducible p → ∃ w : ℂ, aeval w p = 0 := fun p hp =>
    IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hp).ne'
  have mk : ∀ (z : A), s z = z → Commute e z → ∀ r : ℝ[X],
      s (e * aeval z r) = e * aeval z r := by
    intro z hz hez r
    rw [hs, s_aeval s hs h1 hz, hse, (comm_aeval hez r).eq]
  have el : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, he]
  have er : ∀ (z : A), Commute e z → ∀ r : ℝ[X], (e * aeval z r) * e = e * aeval z r := by
    intro z hez r
    rw [mul_assoc, ← (comm_aeval hez r).eq, el]
  obtain ⟨p, k, hp, hk⟩ := primary s hs h1 he hse he0 hsh heh (Commute.refl h) heh H
  obtain ⟨w, hw⟩ := exroot p hp
  by_cases him : w.im = 0
  · have hk' := real h p k hp hk w hw him
    have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hl : w.re ≠ 0 := by
      intro h0
      rw [h0, map_zero, sub_zero] at hk'
      exact he0 ((hu.pow k).mul_left_eq_zero.1 hk')
    rcases lt_or_gt_of_ne hl with hneg | hpos
    · obtain ⟨r, hr⟩ := sqrt_poly (p := p) (T := -X) (s := C (Real.sqrt (-w.re))) hp hw (by
        rw [hw']
        simp only [aeval_C, map_neg, aeval_X, Complex.coe_algebraMap, Complex.ofReal_re]
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_neg]) (by
        rw [hw']; simpa using hl) k
      have hq := root_of_dvd he heh hk hr
      obtain ⟨z, hz, hez, hhz, hzl⟩ := E w.re k hk'
      obtain ⟨p', k', hp', hk2⟩ := primary s hs h1 he hse he0 hz hez hhz heh H
      obtain ⟨w', hw2⟩ := exroot p' hp'
      have him' : w'.im ≠ 0 := fun h0 => hzl _ _ (real z p' k' hp' hk2 w' hw2 h0)
      obtain ⟨r', hr'⟩ := sqrt_poly_im (T := -1) hp' hw2 him' (by simp) k'
      have hJ := root_of_dvd he hez hk2 hr'
      have c1 : Commute (aeval h r) (aeval z r') := comm_aeval (comm_aeval hhz.symm r).symm r'
      have hc : Commute (e * aeval h r) (e * aeval z r') :=
        ((Commute.refl e).mul_right (comm_aeval hez r')).mul_left
          ((comm_aeval heh r).symm.mul_right c1)
      have m1 := mk h hsh heh r
      have m2 := mk z hz hez r'
      have m3 := er h heh r
      have m4 := el (aeval z r')
      generalize e * aeval h r = q at *
      generalize e * aeval z r' = J at *
      refine ⟨J * q, by rw [hs, m1, m2, hc.eq], by rw [← mul_assoc, m4], by rw [mul_assoc, m3], ?_⟩
      calc J * q * (J * q) = (J * J) * (q * q) := by
            rw [mul_assoc, ← mul_assoc q, hc.eq, mul_assoc, mul_assoc]
        _ = _ := by rw [hJ, hq]; simp [el]
    · obtain ⟨r, hr⟩ := sqrt_poly (p := p) (T := X) (s := C (Real.sqrt w.re)) hp hw (by
        rw [hw']
        simp only [aeval_C, aeval_X, Complex.coe_algebraMap, Complex.ofReal_re]
        rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]) (by
        rw [hw']; simpa using hl) k
      exact ⟨_, mk h hsh heh r, el _, er h heh r, by simpa using root_of_dvd he heh hk hr⟩
  · obtain ⟨r, hr⟩ := sqrt_poly_im (T := X) hp hw him (by
      rw [aeval_X]; rintro rfl; simp at him) k
    exact ⟨_, mk h hsh heh r, el _, er h heh r, by simpa using root_of_dvd he heh hk hr⟩

theorem all_blocks (hs : ∀ x y, s (x * y) = s y * s x) (h1 : s 1 = 1) {h : A}
    (hsh : s h = h) (hu : IsUnit h)
    (E : ∀ e : A, e * e = e → s e = e → e ≠ 0 → Commute e h →
      ∀ (l : ℝ) (k : ℕ), e * (h - algebraMap ℝ A l) ^ k = 0 → ∃ z, s z = z ∧ Commute e z ∧
      Commute h z ∧ ∀ (l : ℝ) (k : ℕ), e * (z - algebraMap ℝ A l) ^ k ≠ 0)
    (N : ℕ) : ∀ e : A, Module.finrank ℝ (LinearMap.range (LinearMap.mulLeft ℝ e)) = N →
      e * e = e → s e = e → Commute e h →
      ∃ p, s p = p ∧ e * p = p ∧ p * e = p ∧ p * p = e * h := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e hN he hse heh
    by_cases he0 : e = 0
    · exact ⟨0, by simp [he0]⟩
    by_cases H : ∀ f : A, f * f = f → s f = f → e * f = f → f * e = f → Commute f h →
      f = 0 ∨ f = e
    · exact block s hs h1 hsh hu he hse he0 heh (E e he hse he0 heh) H
    · push Not at H
      obtain ⟨f, hf, hsf, hef, hfe, hfh, hf0, hfn⟩ := H
      have g1 : e * (e - f) = e - f := by rw [mul_sub, he, hef]
      have g2 : (e - f) * e = e - f := by rw [sub_mul, he, hfe]
      have g3 : f * (e - f) = 0 := by rw [mul_sub, hfe, hf, sub_self]
      have g4 : (e - f) * f = 0 := by rw [sub_mul, hef, hf, sub_self]
      have g5 : (e - f) * (e - f) = e - f := by rw [mul_sub, g2, g4, sub_zero]
      obtain ⟨p, p1, p2, p3, p4⟩ := ih _ (hN ▸ finrank_lt hf hef hfe hfn) f rfl hf hsf hfh
      obtain ⟨q, q1, q2, q3, q4⟩ := ih _ (hN ▸ finrank_lt g5 g1 g2 (by simpa using hf0)) (e - f) rfl
        g5 (by rw [map_sub, hse, hsf]) (heh.sub_left hfh)
      have pq : p * q = 0 := by rw [← p3, ← q2, mul_assoc, ← mul_assoc f, g3, zero_mul, mul_zero]
      have qp : q * p = 0 := by rw [← q3, ← p2, mul_assoc, ← mul_assoc (e - f), g4, zero_mul,
        mul_zero]
      refine ⟨p + q, by rw [map_add, p1, q1], ?_, ?_, ?_⟩
      · rw [mul_add, ← p2, ← q2, ← mul_assoc, ← mul_assoc, hef, g1]
      · rw [add_mul, ← p3, ← q3, mul_assoc, mul_assoc, hfe, g2]
      · rw [add_mul, mul_add, mul_add, pq, qp, p4, q4, sub_mul]
        abel
end abs
end poly
end OMA.P_mo_450720_c2

namespace OMA.P_mo_450720_c2
section mat
open Quaternion OMA.S_mo_450720_c2 Matrix

@[simp] theorem phi_re (q : ℍ[ℝ]) : (phi q).re = q.re := rfl
@[simp] theorem phi_imI (q : ℍ[ℝ]) : (phi q).imI = -q.imI := rfl
@[simp] theorem phi_imJ (q : ℍ[ℝ]) : (phi q).imJ = q.imJ := rfl
@[simp] theorem phi_imK (q : ℍ[ℝ]) : (phi q).imK = q.imK := rfl

theorem phi_mul (p q : ℍ[ℝ]) : phi (p * q) = phi q * phi p := by
  ext <;> simp <;> ring

theorem phi_add (p q : ℍ[ℝ]) : phi (p + q) = phi p + phi q := by
  ext
  all_goals simp
  ring

theorem phi_smul (r : ℝ) (q : ℍ[ℝ]) : phi (r • q) = r • phi q := by
  ext <;> simp

theorem phi_phi (q : ℍ[ℝ]) : phi (phi q) = q := by
  ext <;> simp

theorem phi_zero : phi 0 = 0 := by
  ext <;> simp

theorem phi_one : phi 1 = 1 := by
  ext <;> simp

theorem phi_sum {ι : Type} (t : Finset ι) (f : ι → ℍ[ℝ]) :
    phi (∑ i ∈ t, f i) = ∑ i ∈ t, phi (f i) :=
  map_sum (AddMonoidHom.mk' phi phi_add) f t

variable {l m n : Type}

theorem adj_mul [Fintype m] (M : Matrix l m ℍ[ℝ]) (K : Matrix m n ℍ[ℝ]) : adj (M * K) = adj K * adj M := by
  ext1 i j
  simp only [adj, Matrix.of_apply, Matrix.mul_apply, phi_sum, phi_mul]

theorem adj_adj (M : Matrix m n ℍ[ℝ]) : adj (adj M) = M := by
  ext1 i j
  simp only [adj, Matrix.of_apply, phi_phi]

theorem adj_add (M K : Matrix m n ℍ[ℝ]) : adj (M + K) = adj M + adj K := by
  ext1 i j
  simp only [adj, Matrix.of_apply, Matrix.add_apply, phi_add]

/-- the conjugate transpose as a linear map -/
def adjL (n : Type) : Matrix n n ℍ[ℝ] →ₗ[ℝ] Matrix n n ℍ[ℝ] where
  toFun := adj
  map_add' := adj_add
  map_smul' := by
    intro r M
    ext1 i j
    simp only [adj, Matrix.of_apply, Matrix.smul_apply, phi_smul, RingHom.id_apply]

theorem adj_one [DecidableEq n] : adj (1 : Matrix n n ℍ[ℝ]) = 1 := by
  ext1 i j
  by_cases h : i = j
  · subst h; simp [adj, phi_one]
  · simp [adj, h, Ne.symm h, phi_zero]

/-- a nonzero symmetric matrix has a column on which its form does not vanish -/
theorem exists_col [Fintype n] [DecidableEq n] {S : Matrix n n ℍ[ℝ]} (hS : adj S = S) (h0 : S ≠ 0) :
    ∃ x : Matrix n Unit ℍ[ℝ], adj x * S * x ≠ 0 := by
  by_contra! H
  obtain ⟨a, b, hab⟩ : ∃ a b, S a b ≠ 0 := by
    by_contra! h
    exact h0 (by ext1 i j; simpa using h i j)
  have pol : ∀ x y : Matrix n Unit ℍ[ℝ], adj x * S * y + adj (adj x * S * y) = 0 := by
    intro x y
    have h3 := H (x + y)
    rw [adj_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, H x, H y] at h3
    rw [adj_mul, adj_mul, adj_adj, hS, ← Matrix.mul_assoc]
    simpa using h3
  have h4 := congrFun (congrFun (pol (Matrix.single a () 1) (Matrix.single b () (S a b)⁻¹)) ()) ()
  have h5 : (adj (Matrix.single a () (1 : ℍ[ℝ])) * S * Matrix.single b () (S a b)⁻¹) () () = 1 := by
    simp only [Matrix.mul_apply, adj, Matrix.of_apply, Matrix.single_apply]
    simp [apply_ite phi, phi_one, phi_zero, hab]
  rw [Matrix.add_apply, h5] at h4
  simp only [adj, Matrix.of_apply] at h4 h5
  rw [h5, phi_one] at h4
  have : (1 : ℝ) + 1 = 0 := congrArg QuaternionAlgebra.re h4
  norm_num at this

theorem exists_c {G : ℍ[ℝ]} (hG : phi G = G) (h0 : G ≠ 0) :
    ∃ c, phi c = c ∧ ∀ a : ℝ, c * G ≠ (a : ℍ[ℝ]) := by
  by_cases h : ∃ b : ℝ, G = (b : ℍ[ℝ])
  · obtain ⟨b, rfl⟩ := h
    obtain ⟨j, j1, j2, j3, j4⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
      ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨j, by ext <;> simp [j2], fun a ha => h0 ?_⟩
    have := congrArg QuaternionAlgebra.imJ ha
    simp [j3] at this
    simp [this]
  · push Not at h
    exact ⟨1, phi_one, by simpa using h⟩

theorem exists_z [Fintype n] [DecidableEq n] {e h : Matrix n n ℍ[ℝ]} (hsh : adj h = h)
    (he : e * e = e) (hse : adj e = e) (he0 : e ≠ 0) (heh : Commute e h) (l : ℝ) (k : ℕ)
    (hk : e * (h - algebraMap ℝ _ l) ^ k = 0) :
    ∃ z, adj z = z ∧ Commute e z ∧ Commute h z ∧
      ∀ (l : ℝ) (k : ℕ), e * (z - algebraMap ℝ _ l) ^ k ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, v = h - algebraMap ℝ (Matrix n n ℍ[ℝ]) l := ⟨_, rfl⟩
  have hsv : adj v = v := by
    have h1 : adj (h - algebraMap ℝ (Matrix n n ℍ[ℝ]) l) = _ := map_sub (adjL n) _ _
    rw [hv, h1, Algebra.algebraMap_eq_smul_one, map_smul]
    change adj h - l • adj 1 = _
    rw [hsh, adj_one]
  have hev : Commute e v := by
    rw [hv]; exact heh.sub_right (Algebra.commutes l e).symm
  have hsvp : ∀ i, adj (v ^ i) = v ^ i := s_pow (adjL n) adj_mul adj_one hsv
  rw [← hv] at hk
  -- the last nonzero power
  obtain ⟨r, hr0, hr1⟩ : ∃ r, e * v ^ r ≠ 0 ∧ e * v ^ (r + 1) = 0 := by
    have hex : ∃ k, e * v ^ k = 0 := ⟨k, hk⟩
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≠ 0 := by
      intro h3; rw [h3] at h1; simp at h1; exact he0 h1
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h2
    exact ⟨r, Nat.find_min hex (by omega), by rw [← Nat.succ_eq_add_one, ← hr]; exact h1⟩
  have hep := fun i => (hev.pow_right i).eq
  obtain ⟨x0, hx0⟩ := exists_col (S := e * v ^ r) (by rw [adj_mul, hsvp, hse, hep]) hr0
  obtain ⟨x, hx⟩ : ∃ x, x = e * x0 := ⟨_, rfl⟩
  have hex : e * x = x := by rw [hx, ← Matrix.mul_assoc, he]
  have hxe : adj x * e = adj x := by
    have := congrArg adj hex
    rwa [adj_mul, hse] at this
  have hG0 : adj x * v ^ r * x ≠ 0 := by
    convert hx0 using 1
    rw [hx, adj_mul, hse]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (v ^ r), ← hep, Matrix.mul_assoc, ← Matrix.mul_assoc e e, he]
  have hvx : ∀ i, r + 1 ≤ i → v ^ i * x = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← hex, pow_add, Matrix.mul_assoc, ← Matrix.mul_assoc _ e, ← hep, hr1, Matrix.zero_mul,
      Matrix.mul_zero]
  have hxv : ∀ i, r + 1 ≤ i → adj x * v ^ i = 0 := by
    intro i hi
    have := congrArg adj (hvx i hi)
    rw [adj_mul, hsvp] at this
    rw [this]; ext1 i j; simp [adj, phi_zero]
  obtain ⟨G, hG⟩ : ∃ G, G = adj x * v ^ r * x := ⟨_, rfl⟩
  have hsG : adj G = G := by rw [hG, adj_mul, adj_mul, adj_adj, hsvp, Matrix.mul_assoc]
  rw [← hG] at hG0
  have hg0 : G () () ≠ 0 := fun h0 => hG0 (by ext1 i j; simpa using h0)
  obtain ⟨c, hc, hcG⟩ := exists_c (congrFun (congrFun hsG ()) ()) hg0
  obtain ⟨B, hB⟩ : ∃ B, B = x * (Matrix.of fun _ _ => c : Matrix Unit Unit ℍ[ℝ]) * adj x :=
    ⟨_, rfl⟩
  have hsC : adj (Matrix.of fun _ _ => c : Matrix Unit Unit ℍ[ℝ]) = Matrix.of fun _ _ => c := by
    ext1 i j; simp [adj, hc]
  have hsB : adj B = B := by
    rw [hB, adj_mul, adj_mul, adj_adj, hsC, Matrix.mul_assoc]
  have heB : e * B = B := by rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hex]
  have hBe : B * e = B := by rw [hB, Matrix.mul_assoc, hxe]
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ i ∈ Finset.range (r + 1), v ^ i * B * v ^ (r - i) := ⟨_, rfl⟩
  have hez : e * z = z := by
    rw [hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, hep, mul_assoc (v ^ i), heB]
  have hze : z * e = z := by
    rw [hz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← hep, mul_assoc, ← mul_assoc B, hBe, mul_assoc]
  have hvz : v * z = z * v := by
    rw [← sub_eq_zero, hz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun i => v ^ i * B * v ^ (r + 1 - i)) (r + 1)
    have h6 : v ^ (r + 1) * B = 0 := by
      rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hvx _ le_rfl]; simp
    have h7 : B * v ^ (r + 1) = 0 := by
      rw [hB, Matrix.mul_assoc, hxv _ le_rfl]; simp
    simp only [Nat.sub_self, pow_zero, mul_one, h6, Nat.sub_zero, one_mul, h7, sub_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < r + 1 := Finset.mem_range.1 hi
    rw [show r + 1 - (i + 1) = r - i by omega, show r + 1 - i = (r - i) + 1 by omega, pow_succ v (r - i),
      pow_succ' v i]
    simp only [mul_assoc]
  refine ⟨z, ?_, hez.trans hze.symm, ?_, ?_⟩
  · have : adj z = ∑ i ∈ Finset.range (r + 1), adjL n (v ^ i * B * v ^ (r - i)) := by
      rw [hz]; exact map_sum (adjL n) _ _
    rw [this, hz, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < r + 1 := Finset.mem_range.1 hi
    change adj _ = _
    rw [adj_mul, adj_mul, hsvp, hsvp, hsB, show r + 1 - 1 - i = r - i by omega,
      show r - (r - i) = i by omega, mul_assoc]
  · have : h = v + algebraMap ℝ _ l := by rw [hv]; abel
    rw [this]
    exact Commute.add_left hvz (Algebra.commutes l z)
  · intro a k hak
    obtain ⟨y, hy⟩ : ∃ y, y = v ^ r * x := ⟨_, rfl⟩
    have hey : e * y = y := by rw [hy, ← Matrix.mul_assoc, hep, Matrix.mul_assoc, hex]
    obtain ⟨Q, hQ⟩ : ∃ Q : Matrix Unit Unit ℍ[ℝ], Q = Matrix.of fun _ _ => c * G () () := ⟨_, rfl⟩
    have hzy : z * y = y * Q := by
      have hQ' : Q = (Matrix.of fun _ _ => c : Matrix Unit Unit ℍ[ℝ]) * G := by
        rw [hQ]; ext1 i j; simp [Matrix.mul_apply]
      rw [hz, Matrix.sum_mul, Finset.sum_eq_single_of_mem r (by simp)]
      · rw [hQ', hG, hy, hB]
        simp only [Nat.sub_self, pow_zero, Matrix.mul_one, Matrix.mul_assoc]
      · intro i hi hir
        have hi' : i < r + 1 := Finset.mem_range.1 hi
        rw [hy, Matrix.mul_assoc, ← Matrix.mul_assoc _ (v ^ r), ← pow_add, hvx _ (by omega),
          Matrix.mul_zero]
    have hpw : ∀ k, (z - algebraMap ℝ _ a) ^ k * y = y * (Q - algebraMap ℝ _ a) ^ k := by
      have h1 : (z - algebraMap ℝ _ a) * y = y * (Q - algebraMap ℝ _ a) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, hzy, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one]
        simp
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
          ← pow_succ]
    have hy0 : y ≠ 0 := by
      intro h0; apply hG0; rw [hG, Matrix.mul_assoc, ← hy, h0, Matrix.mul_zero]
    have hun : IsUnit (Q - algebraMap ℝ _ a) := by
      have hne : c * G () () - (a : ℍ[ℝ]) ≠ 0 := sub_ne_zero.2 (hcG a)
      have hQa : Q - algebraMap ℝ _ a = Matrix.of fun _ _ => c * G () () - (a : ℍ[ℝ]) := by
        rw [hQ]; ext1 i j
        simp [Matrix.algebraMap_matrix_apply]
      rw [hQa]
      refine ⟨⟨_, Matrix.of fun _ _ => (c * G () () - (a : ℍ[ℝ]))⁻¹, ?_, ?_⟩, rfl⟩
      · ext1 i j; simp [Matrix.mul_apply, hne]
      · ext1 i j; simp [Matrix.mul_apply, hne]
    obtain ⟨u, hu⟩ := hun.pow k
    have h8 : y * (Q - algebraMap ℝ _ a) ^ k = 0 := by
      rw [← hpw, ← hey, ← Matrix.mul_assoc]
      have : (z - algebraMap ℝ _ a) ^ k * e = 0 := by
        rw [← hak]
        exact (((show Commute e z from hez.trans hze.symm).sub_right
          (Algebra.commutes a e).symm).pow_right k).eq.symm
      rw [this, Matrix.zero_mul]
    apply hy0
    calc y = y * (Q - algebraMap ℝ _ a) ^ k * (u⁻¹ : (Matrix Unit Unit ℍ[ℝ])ˣ).val := by
          rw [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = 0 := by rw [h8, Matrix.zero_mul]
end mat
end OMA.P_mo_450720_c2

open OMA.S_mo_450720_c2 OMA.P_mo_450720_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_450720_c2.main := by
  intro n M hM
  have hMa : IsUnit (adj M) := by
    obtain ⟨u, rfl⟩ := hM
    exact ⟨⟨adj u.val, adj (u⁻¹).val, by rw [← adj_mul, Units.inv_mul, adj_one],
      by rw [← adj_mul, Units.mul_inv, adj_one]⟩, rfl⟩
  have hsh : adj (adj M * M) = adj M * M := by rw [adj_mul, adj_adj]
  have hu : IsUnit (adj M * M) := hMa.mul hM
  obtain ⟨P, p1, -, -, p4⟩ := all_blocks (adjL (Fin n)) adj_mul adj_one hsh hu
    (fun e he hse he0 heh l k hk => exists_z hsh he hse he0 heh l k hk) _ 1 rfl (one_mul 1) adj_one
    (Commute.one_left _)
  rw [one_mul] at p4
  replace p1 : adj P = P := p1
  have hP : IsUnit P := by
    rw [← p4] at hu
    exact ((Commute.refl P).isUnit_mul_iff.1 hu).1
  obtain ⟨p, rfl⟩ := hP
  have hinv : adj (p⁻¹).val = (p⁻¹).val := by
    have h1 : adj (p⁻¹).val * p.val = 1 := by
      calc _ = adj (p⁻¹).val * adj p.val := by rw [p1]
        _ = 1 := by rw [← adj_mul, Units.mul_inv, adj_one]
    exact (Units.inv_eq_of_mul_eq_one_left h1).symm
  have hU : adj (M * (p⁻¹).val) * (M * (p⁻¹).val) = 1 := by
    rw [adj_mul, hinv, mul_assoc, ← mul_assoc (adj M), ← p4, mul_assoc, Units.mul_inv, mul_one,
      Units.inv_mul]
  have hUu : IsUnit (M * (p⁻¹).val) := hM.mul (p⁻¹).isUnit
  refine ⟨M * (p⁻¹).val, p.val, hU, ?_, p1, p4, p.isUnit, by simp [mul_assoc]⟩
  obtain ⟨w, hw⟩ := hUu
  rw [← hw] at hU ⊢
  have h2 : adj w.val = (w⁻¹).val := by
    calc _ = adj w.val * w.val * (w⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hU, one_mul]
  rw [h2, Units.mul_inv]
