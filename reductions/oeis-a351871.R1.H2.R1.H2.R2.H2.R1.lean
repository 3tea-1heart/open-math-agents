import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R2

-- Reduction oeis-a351871.R1.H2.R1.H2.R2.H2.R1 of step oeis-a351871.R1.H2.R1.H2.R2.H2
-- Credit: @LiamQuatrevaux

/-!
# Primitive drift certificate and the short periods

Under the drifting-ray hypotheses of `oeis-a351871.R1.H2.R1.H2.R2.H2`, write the
increments as a common multiple of a primitive cyclic slope word `u`, and let
`g i` be the phase gcds.  The determinant `z i = b (i+1) * u i - b i * u (i+1)`
is integral, nonzero and satisfies
`z i + g i * z (i+1) = g i^2 * u (i+1)`.

Removing the common factor of the increments gives adjacent coprime slopes.
The parity condition reads `2 | g i ↔ u i` and `u (i+1)` are both odd.
Period three is eliminated here by classifying the cyclic word equation and
checking the determinant recurrence.  For period at least four the remaining
obstruction is split into the cases where every odd letter is one, or some odd
letter exceeds one.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1

private lemma mod2_zero_of_dvd {n : ℕ} (h : 2 ∣ n) : n % 2 = 0 := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  omega

private lemma mod2_one_of_not_dvd {n : ℕ} (h : ¬ 2 ∣ n) : n % 2 = 1 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  have hne : n % 2 ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
  omega

private lemma on_loop (P : ℕ) (f : ℕ → ℤ) (wrap : f P = f 0)
    (step : ∀ i < P, f (i+1) ≤ f i) (i : ℕ) (hi : i ≤ P) : f i = f 0 := by
  have aux (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P) : f b ≤ f a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b h ih => exact le_trans (step _ (by omega)) (ih (by omega))
  exact le_antisymm (aux 0 i (by omega) hi) (wrap ▸ aux i P hi le_rfl)

private lemma contract (P : ℕ) (hp : 0 < P) (f : ℕ → ℤ) (wrap : f P = f 0)
    (step : ∀ i < P, f i = -2 * f (i+1)) : f 0 = 0 := by
  have h := on_loop P (fun i => |f i|) (congrArg (fun x : ℤ => |x|) wrap)
    (by
      intro i hi
      rw [step i hi, abs_mul, show |(-2:ℤ)| = 2 by decide]
      linarith [abs_nonneg (f (i+1))]) 1 hp
  have hh : f 0 = -2 * f 1 := step 0 hp
  rw [hh,abs_mul,show |(-2:ℤ)| = 2 by decide] at h
  have h1 : |f 1| = 0 := by linarith
  rw [hh, abs_eq_zero.mp h1,mul_zero]

private lemma spread (P : ℕ) (hp : 0 < P) (v b g : ℕ → ℕ)
    (v0 : v P = v 0) (v1 : v (P+1) = v 1)
    (b0 : b P = b 0 + v 0) (b1 : b (P+1) = b 1 + v 1)
    (pos : ∀ i ≤ P+1, 0 < v i)
    (recb : ∀ i < P, g i*b (i+2) = g i^2 + b i + b (i+1))
    (recv : ∀ i < P, g i*v (i+2) = v i + v (i+1))
    (pg : ∀ i < P, 0 < g i) :
    (∃ i < P, g i = 1) ∧ (∃ i < P, 3 ≤ g i) := by
  have idx (i : ℕ) : i + 1 + 1 = i + 2 := rfl
  let f : ℕ → ℤ := fun i => v i + 2*(v (i+1) : ℤ)
  have wf : f P = f 0 := by simp [f,v0,v1]
  have no : ¬ (∀ i < P, f (i+1) = f i) := by
    intro he
    have hg (i : ℕ) (hi : i < P) : g i = 2 := by
      have hh := he i hi
      simp only [f, idx] at hh
      have hv := recv i hi
      exact Nat.eq_of_mul_eq_mul_right (pos (i+2) (by omega)) (by omega)
    have h01 : v 0 = v 1 := by
      have h := contract P hp (fun i => (v i : ℤ)-v (i+1)) (by simp [v0,v1]) (by
        intro i hi
        have := he i hi
        simp only [f, idx] at this
        rw [idx]
        omega)
      exact_mod_cast sub_eq_zero.mp h
    let d (i : ℕ) : ℤ := 3*((b (i+1) : ℤ)-b i)-4
    have h := contract P hp d (by simp only [d,b0,b1,Nat.zero_add]; omega) (by
      intro i hi
      have := recb i hi
      rw [hg i hi] at this
      simp only [d,idx]
      omega)
    dsimp [d] at h
    omega
  constructor
  · by_contra! h
    have hn (i : ℕ) (hi : i < P) : f (i+1) ≤ f i := by
      have h2 : 2 ≤ g i := by have := pg i hi; have := h i hi; omega
      have := Nat.mul_le_mul_right (v (i+2)) h2
      have := recv i hi
      simp only [f,idx]
      omega
    exact no fun i hi => (on_loop P f wf hn _ hi).trans (on_loop P f wf hn i hi.le).symm
  · by_contra! h
    have hn (i : ℕ) (hi : i < P) : -f (i+1) ≤ -f i := by
      have hh := Nat.mul_le_mul_right (v (i+2)) (show g i ≤ 2 by have := h i hi; omega)
      have := recv i hi
      simp only [f,idx]
      omega
    have he := on_loop P (fun i => -f i) (congrArg Neg.neg wf) hn
    exact no fun i hi => neg_injective ((he _ hi).trans (he i hi.le).symm)

private lemma nonzero_det {a b x y : ℕ} (ha : 0 < a) (hx : 0 < x)
    (hg : (a+x).gcd (b+y) = a.gcd b) :
    (b : ℤ)*x - (a : ℤ)*y ≠ 0 := by
  intro h
  have eq : b*x = a*y := by exact_mod_cast sub_eq_zero.mp h
  have h1 : a*(b+y) = (a+x)*b := by nlinarith
  have h2 : a*(a.gcd b) = (a+x)*(a.gcd b) := by
    calc
      _ = (a*(a+x)).gcd (a*(b+y)) := by rw [Nat.gcd_mul_left,hg]
      _ = ((a+x)*a).gcd ((a+x)*b) := by rw [h1,mul_comm a (a+x)]
      _ = _ := Nat.gcd_mul_left _ _ _
  have := Nat.gcd_pos_of_pos_left b ha
  nlinarith

private lemma positive_slopes (P : ℕ) (hp : 0 < P) (v g : ℕ → ℕ)
    (h0 : 0 < v 0) (h1 : v (P+1) = v 1)
    (recv : ∀ i < P, g i*v (i+2) = v i + v (i+1)) :
    ∀ i ≤ P+1, 0 < v i := by
  have aux (j : ℕ) (hj : j ≤ P) : 0 < v j + v (j+1) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := recv j (by omega)
      have h' := ih (by omega)
      by_contra! hle
      change v (j+1) + v (j+2) ≤ 0 at hle
      rw [show v (j+2) = 0 by omega,mul_zero] at h
      omega
  have aux' (j : ℕ) (hj : j < P) : 0 < v (j+2) := by
    have h := recv j hj
    have := aux j hj.le
    by_contra! hle
    rw [show v (j+2) = 0 by omega,mul_zero] at h
    omega
  rintro (_|_|j) hj
  · exact h0
  · rw [← h1,show P+1 = P-1+2 by omega]
    exact aux' _ (by omega)
  · exact aux' _ (by omega)

private lemma constant_gcd {P : ℕ} (v g : ℕ → ℕ)
    (v0 : v P = v 0) (v1 : v (P+1) = v 1)
    (pos : ∀ i ≤ P+1, 0 < v i)
    (recv : ∀ i < P, g i*v (i+2) = v i + v (i+1)) :
    ∀ i ≤ P, (v i).gcd (v (i+1)) = (v 0).gcd (v 1) := by
  let d (i : ℕ) := (v i).gcd (v (i+1))
  have hd (i : ℕ) (hi : i < P) : d (i+1) ∣ d i := by
    have h : d (i+1) ∣ v (i+1) := Nat.gcd_dvd_left _ _
    have h' : d (i+1) ∣ v (i+2) := Nat.gcd_dvd_right _ _
    have hs := dvd_mul_of_dvd_right h' (g i)
    rw [recv i hi] at hs
    exact Nat.dvd_gcd ((Nat.dvd_add_left h).mp hs) h
  have h := on_loop P (fun i => (d i : ℤ)) (by simp [d,v0,v1]) (by
    intro i hi
    exact_mod_cast Nat.le_of_dvd (show 0 < d i from
      Nat.gcd_pos_of_pos_left _ (pos i (by omega))) (hd i hi))
  intro i hi
  exact_mod_cast h i hi

private lemma det_update (b v g : ℕ → ℕ) (i : ℕ)
    (hb : g i*b (i+2) = g i^2 + b i + b (i+1))
    (hv : g i*v (i+2) = v i + v (i+1)) :
    (b (i+1) : ℤ)*v i - (b i : ℤ)*v (i+1) +
      (g i : ℤ)*((b (i+2) : ℤ)*v (i+1) - (b (i+1) : ℤ)*v (i+2)) =
      (g i : ℤ)^2 * v (i+1) := by
  have hb' : (g i : ℤ)*b (i+2) = (g i : ℤ)^2 + b i + b (i+1) := by exact_mod_cast hb
  have hv' : (g i : ℤ)*v (i+2) = (v i : ℤ) + v (i+1) := by exact_mod_cast hv
  linear_combination (v (i+1) : ℤ) * hb' - (b (i+1) : ℤ) * hv'

/-- The obstructions only need the first two gcd samples, k=0 and k=1. -/
private theorem primitive_certificate (P : ℕ) (b v : ℕ → ℕ) (hp : 0 < P)
    (pb : ∀ i ≤ P+1, 0 < b i)
    (b0 : b P = b 0 + v 0) (b1 : b (P+1) = b 1 + v 1)
    (v0 : v P = v 0) (v1 : v (P+1) = v 1)
    (h : ∀ i < P, let g := (b i).gcd (b (i+1))
      g * b (i+2) = g^2 + b i + b (i+1) ∧ g * v (i+2) = v i + v (i+1) ∧
        (b i + v i).gcd (b (i+1) + v (i+1)) = g)
    (h0 : 0 < v 0) :
    ∃ (D : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ),
      0 < D ∧ (∀ i ≤ P+1, v i = D*u i) ∧ (∀ i ≤ P+1, 0 < u i) ∧
      (∀ i < P, g i = (b i).gcd (b (i+1)) ∧ g i ∣ D) ∧
      u P = u 0 ∧ u (P+1) = u 1 ∧ z P = z 0 ∧
      (∃ i < P, g i = 1) ∧ (∃ i < P, 3 ≤ g i) ∧
      ∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
        g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
        z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1) := by
  let g (i : ℕ) := (b i).gcd (b (i+1))
  have pg (i : ℕ) (hi : i < P) : 0 < g i := Nat.gcd_pos_of_pos_left _ (pb i (by omega))
  have hv (i : ℕ) (hi : i < P) : g i*v (i+2) = v i + v (i+1) := (h i hi).2.1
  have pos := positive_slopes P hp v g h0 v1 hv
  obtain ⟨hl,hh⟩ := spread P hp v b g v0 v1 b0 b1 pos (fun i hi => (h i hi).1) hv pg
  let D := (v 0).gcd (v 1)
  have pd : 0 < D := Nat.gcd_pos_of_pos_left _ h0
  have eq := constant_gcd v g v0 v1 pos hv
  have dv (i : ℕ) (hi : i ≤ P+1) : D ∣ v i := by
    by_cases hle : i ≤ P
    · change (v 0).gcd (v 1) ∣ v i
      rw [← eq i hle]
      exact Nat.gcd_dvd_left _ _
    · rw [show i = P+1 by omega,v1]
      exact Nat.gcd_dvd_right _ _
  let u (i : ℕ) := v i / D
  have factor (i : ℕ) (hi : i ≤ P+1) : v i = D*u i := (Nat.mul_div_cancel' (dv i hi)).symm
  have pu (i : ℕ) (hi : i ≤ P+1) : 0 < u i := Nat.div_pos (Nat.le_of_dvd (pos i hi) (dv i hi)) pd
  have hg (i : ℕ) (hi : i < P) : g i ∣ D := by
    have hh := (h i hi).2.2
    have ha := Nat.gcd_dvd_left (b i + v i) (b (i+1) + v (i+1))
    have hb := Nat.gcd_dvd_right (b i + v i) (b (i+1) + v (i+1))
    rw [hh] at ha hb
    change g i ∣ (v 0).gcd (v 1)
    rw [← eq i hi.le]
    exact Nat.dvd_gcd ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp ha)
      ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp hb)
  have hu0 : u P = u 0 := by unfold u; rw [v0]
  have hu1 : u (P+1) = u 1 := by unfold u; rw [v1]
  let z (i : ℕ) : ℤ := (b (i+1) : ℤ)*u i - (b i : ℤ)*u (i+1)
  have hz : z P = z 0 := by
    simp only [z,b0,b1,hu0,hu1,Nat.zero_add]
    rw [factor 0 (by omega),factor 1 (by omega)]
    push_cast
    ring
  refine ⟨D,u,g,z,pd,factor,pu,fun i hi => ⟨rfl,hg i hi⟩,hu0,hu1,hz,hl,hh,?_⟩
  intro i hi
  have hu : g i * u (i+2) = u i + u (i+1) := by
    apply Nat.eq_of_mul_eq_mul_left pd
    rw [mul_left_comm D,mul_add D,← factor _ (by omega),← factor _ (by omega),← factor _ (by omega)]
    exact hv i hi
  refine ⟨pg i hi,?_,hu,?_,det_update b u g i (h i hi).1 hu⟩
  · have hh := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left
      (v (i+1)) (pos i (by omega)))
    rw [eq i hi.le] at hh
    exact hh
  · intro hn
    have hz' := nonzero_det (pb i (by omega)) (pos i (by omega)) (h i hi).2.2
    apply hz'
    rw [factor i (by omega),factor (i+1) (by omega)]
    push_cast
    unfold z at hn
    linear_combination (D : ℤ)*hn

private lemma par_gcd (a b : ℕ) : 2 ∣ a.gcd b ↔ 2 ∣ a ∧ 2 ∣ b :=
  ⟨fun h => ⟨h.trans (Nat.gcd_dvd_left _ _),h.trans (Nat.gcd_dvd_right _ _)⟩,
    fun h => Nat.dvd_gcd h.1 h.2⟩

private lemma even_letters (a b c g : ℕ) (hc : a.Coprime b)
    (hu : g*c = a+b) (he : 2 ∣ g) : a%2 = 1 ∧ b%2 = 1 := by
  have hv : 2 ∣ a+b := hu ▸ dvd_mul_of_dvd_left he c
  have ne : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    intro h
    have := (par_gcd a b).mpr h
    rw [hc.gcd_eq_one] at this
    omega
  omega

/-- Each odd entry of the base forces an even entry of the primitive
slope word at the same place. In particular the parity of every gcd
letter can be read off from the slopes alone. -/
private theorem parity (P : ℕ) (u b g : ℕ → ℕ) (D : ℕ)
    (hp : 2 ≤ P)
    (b0 : b P = b 0 + D*u 0)
    (u0 : u P = u 0) (u1 : u (P+1) = u 1)
    (g0 : g P = g 0) (hm : ¬ (Odd (b 0) ∧ Odd (b 1)))
    (hg : ∀ i ≤ P, g i = (b i).gcd (b (i+1)))
    (hd : ∀ i < P, g i ∣ D)
    (hb : ∀ i < P, g i*b (i+2) = g i^2 + b i + b (i+1))
    (hu : ∀ i < P, g i*u (i+2) = u i + u (i+1))
    (cop : ∀ i < P, (u i).Coprime (u (i+1))) :
    ∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1) := by
  simp only [Nat.odd_iff] at hm
  have odd_step (i : ℕ) (hi : i < P) (h : b i % 2 ≠ b (i+1) % 2) :
      2 ∣ b (i+2) := by
    have hg' := par_gcd (b i) (b (i+1))
    rw [← hg i hi.le] at hg'
    have h1 : g i % 2 = 1 := by omega
    have he := congrArg (· % 2) (hb i hi)
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod (g i^2), pow_two, Nat.mul_mod (g i) (g i),
      h1] at he
    omega
  have mix (i : ℕ) (hi : i ≤ P) : ¬ (b i % 2 = 1 ∧ b (i+1) % 2 = 1) := by
    induction i with
    | zero => exact hm
    | succ i ih =>
      have h := ih (by omega)
      rintro ⟨h1,h2⟩
      change b (i+2) % 2 = 1 at h2
      have := odd_step i (by omega) (by omega)
      omega
  have hn (i : ℕ) (hi : i < P) (h : b i % 2 = 1) : 2 ∣ g (i+1) := by
    have := mix i hi.le
    rw [hg _ hi,par_gcd]
    exact ⟨by change 2 ∣ b (i+1); omega,odd_step i hi (by omega)⟩
  have gd (j : ℕ) (hj : j ≤ P) : g j ∣ D := by
    by_cases h : j < P
    · exact hd j h
    rw [show j = P by omega,g0]
    exact hd 0 (by omega)
  have he : 2 ∣ D := by
    by_cases h0 : b 0 % 2 = 1
    · exact (hn 0 (by omega) h0).trans (gd 1 (by omega))
    by_cases h1 : b 1 % 2 = 1
    · exact (hn 1 (by omega) h1).trans (gd 2 hp)
    apply dvd_trans _ (gd 0 (by omega))
    rw [hg 0 (by omega),par_gcd]
    exact ⟨by omega,by change 2 ∣ b 1; omega⟩
  have odds (i : ℕ) (hi : i ≤ P) (h : 2 ∣ g i) :
      u i % 2 = 1 ∧ u (i+1) % 2 = 1 := by
    by_cases ht : i < P
    · exact even_letters _ _ _ _ (cop i ht) (hu i ht) h
    obtain rfl : i = P := by omega
    rw [u0,u1]
    rw [g0] at h
    exact even_letters _ _ _ _ (cop 0 (by omega)) (hu 0 (by omega)) h
  have hb_even (i : ℕ) (hi : i < P) (h : b i % 2 = 1) : u i % 2 = 0 := by
    have h' := odds (i+1) hi (hn i hi h)
    change u (i+1)%2 = 1 ∧ u (i+2)%2 = 1 at h'
    have hg' := par_gcd (b i) (b (i+1))
    rw [← hg i hi.le] at hg'
    have h1 : g i % 2 = 1 := by omega
    have hu' := congrArg (· % 2) (hu i hi)
    rw [Nat.mul_mod,Nat.add_mod,h1,h'.2,h'.1] at hu'
    omega
  have allEven (i : ℕ) (hi : i ≤ P) (h : b i%2 = 1) : u i%2 = 0 := by
    by_cases hh : i < P
    · exact hb_even i hh h
    obtain rfl : i = P := by omega
    rw [u0]
    rw [b0] at h
    have := dvd_mul_of_dvd_left he (u 0)
    exact hb_even 0 (by omega) (by omega)
  intro i hi
  refine ⟨odds i hi.le,?_⟩
  intro h
  rw [hg i hi.le,par_gcd]
  constructor
  · by_contra hn
    have := allEven i hi.le (by omega)
    omega
  · by_contra hn
    have := allEven (i+1) hi (by omega)
    omega

/-- The period three cyclic equations and determinant recurrence are inconsistent. -/
private lemma p3_core (a b c A B C : ℕ) (z0 z1 z2 : ℤ)
    (hbpos : 0 < b)
    (hAodd : A % 2 = 1) (hBodd : B % 2 = 1) (hCeven : C % 2 = 0)
    (hCpos : 0 < C)
    (hAc : A * c = a + b) (hBa : B * a = b + c) (hCb : C * b = c + a)
    (hcopab : Nat.Coprime a b) (hcopbc : Nat.Coprime b c)
    (hz0 : z0 + (A : ℤ) * z1 = (A : ℤ)^2 * (b : ℤ))
    (hz1 : z1 + (B : ℤ) * z2 = (B : ℤ)^2 * (c : ℤ))
    (hz2 : z2 + (C : ℤ) * z0 = (C : ℤ)^2 * (a : ℤ)) : False := by
  have hAcI : (A:ℤ)*(c:ℤ) = (a:ℤ)+(b:ℤ) := by exact_mod_cast hAc
  have hBaI : (B:ℤ)*(a:ℤ) = (b:ℤ)+(c:ℤ) := by exact_mod_cast hBa
  have hCbI : (C:ℤ)*(b:ℤ) = (c:ℤ)+(a:ℤ) := by exact_mod_cast hCb
  have hbZ : (b:ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hbpos)
  have hABCZ : (A:ℤ)*(B:ℤ)*(C:ℤ) = (A:ℤ)+(B:ℤ)+(C:ℤ)+2 := by
    have hAB : (A:ℤ)*(B:ℤ)*((c:ℤ)+(a:ℤ)) =
        ((c:ℤ)+(a:ℤ)) + ((A:ℤ)+(B:ℤ)+2)*(b:ℤ) := by
      calc
        (A:ℤ)*(B:ℤ)*((c:ℤ)+(a:ℤ))
            = (B:ℤ)*((A:ℤ)*(c:ℤ)) + (A:ℤ)*((B:ℤ)*(a:ℤ)) := by ring
        _ = (B:ℤ)*((a:ℤ)+(b:ℤ)) + (A:ℤ)*((b:ℤ)+(c:ℤ)) := by rw [hAcI,hBaI]
        _ = (B:ℤ)*(a:ℤ) + (B:ℤ)*(b:ℤ) + ((A:ℤ)*(b:ℤ) + (A:ℤ)*(c:ℤ)) := by rw [mul_add, mul_add]
        _ = ((b:ℤ)+(c:ℤ)) + (B:ℤ)*(b:ℤ) + (A:ℤ)*(b:ℤ) + ((a:ℤ)+(b:ℤ)) := by rw [hBaI,hAcI]; ring
        _ = ((c:ℤ)+(a:ℤ)) + ((A:ℤ)+(B:ℤ)+2)*(b:ℤ) := by ring
    have hpoly : ((A:ℤ)*(B:ℤ)*(C:ℤ) - (A:ℤ) - (B:ℤ) - (C:ℤ) - 2) * (b:ℤ) = 0 := by
      rw [← hCbI] at hAB
      linear_combination hAB
    have hzero := (mul_eq_zero.mp hpoly).resolve_right hbZ
    linarith
  have hABC : A * B * C = A + B + C + 2 := by exact_mod_cast hABCZ
  have hBpos : 0 < B := by omega
  have hApos : 0 < A := by omega
  have hCge2 : 2 ≤ C := by omega
  have hCeq : C * (A*B - 1) = A + B + 2 := by
    have hAB1 : 1 ≤ A*B := Nat.mul_pos hApos hBpos
    have h' : C * (A*B - 1) + C = A + B + C + 2 := by
      calc
        C * (A*B - 1) + C = C * ((A*B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = C * (A*B) := by congr 1; omega
        _ = A*B*C := by ring
        _ = A + B + C + 2 := hABC
    omega
  have hcases : (A = 1 ∧ B = 5 ∧ C = 2) ∨ (A = 5 ∧ B = 1 ∧ C = 2) := by
    by_cases hA1 : A = 1
    · subst A
      have hCeq1 : C * (B - 1) = B + 3 := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCeq
      have hBle : B ≤ 5 := by
        have hle : 2 * (B - 1) ≤ B + 3 := by
          have h1 : 2 * (B - 1) ≤ C * (B - 1) := Nat.mul_le_mul_right _ hCge2
          omega
        omega
      have hBodd' : B % 2 = 1 := hBodd
      have hCeven' : C % 2 = 0 := hCeven
      interval_cases B <;> omega
    · have hAge3 : 3 ≤ A := by omega
      by_cases hB1 : B = 1
      · subst B
        have hCeq2 : C * (A - 1) = A + 3 := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCeq
        have hA5 : A ≤ 5 := by
          have hle : 2 * (A - 1) ≤ A + 3 := by
            have h1 : 2 * (A - 1) ≤ C * (A - 1) := Nat.mul_le_mul_right _ hCge2
            omega
          omega
        have hAodd' : A % 2 = 1 := hAodd
        have hCeven' : C % 2 = 0 := hCeven
        interval_cases A <;> omega
      · have hBge3 : 3 ≤ B := by omega
        have hle : 2 * (A*B - 1) ≤ A + B + 2 := by
          have h1 : 2 * (A*B - 1) ≤ C * (A*B - 1) := Nat.mul_le_mul_right _ hCge2
          omega
        have hA2 : 2 ≤ A - 1 := by omega
        have hB2 : 2 ≤ B - 1 := by omega
        have hmul : 4 ≤ (A - 1) * (B - 1) := by
          have := Nat.mul_le_mul hA2 hB2
          simpa using this
        have hprod : (A - 1) * (B - 1) = A*B - A - B + 1 := by
          nlinarith
        omega
  rcases hcases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · norm_num at hAc hBa hCb
    have hb2a : b = 2*a := by omega
    have hdvd : a ∣ a.gcd b := Nat.dvd_gcd (dvd_refl a) ⟨2, by omega⟩
    rw [hcopab.gcd_eq_one] at hdvd
    have ha1 : a = 1 := Nat.dvd_one.mp hdvd
    subst a
    omega
  · norm_num at hAc hBa hCb
    have hb2c : b = 2*c := by omega
    have hdvd : c ∣ b.gcd c := Nat.dvd_gcd ⟨2, by omega⟩ (dvd_refl c)
    rw [hcopbc.gcd_eq_one] at hdvd
    have hc1 : c = 1 := Nat.dvd_one.mp hdvd
    subst c
    omega

/-- Period three has no primitive drift certificate. -/
private lemma no_cert_P3 (u g : ℕ → ℕ) (z : ℕ → ℤ)
    (hu0 : 0 < u 0) (hu1 : 0 < u 1) (hu2 : 0 < u 2)
    (hunit : ∃ i < 3, g i = 1) (hbig : ∃ i < 3, 3 ≤ g i)
    (hpos : ∀ i < 3, 0 < g i)
    (hcop0 : Nat.Coprime (u 0) (u 1)) (hcop1 : Nat.Coprime (u 1) (u 2))
    (hcop20 : Nat.Coprime (u 2) (u 0))
    (hrec0 : g 0 * u 2 = u 0 + u 1)
    (hrec1 : g 1 * u 0 = u 1 + u 2)
    (hrec2 : g 2 * u 1 = u 2 + u 0)
    (hz0 : z 0 + (g 0 : ℤ) * z 1 = (g 0 : ℤ)^2 * (u 1 : ℤ))
    (hz1 : z 1 + (g 1 : ℤ) * z 2 = (g 1 : ℤ)^2 * (u 2 : ℤ))
    (hz2 : z 2 + (g 2 : ℤ) * z 0 = (g 2 : ℤ)^2 * (u 0 : ℤ))
    (u3 : u 3 = u 0)
    (hpar : ∀ i < 3, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1)) : False := by
  have hpar0 : 2 ∣ g 0 ↔ (u 0 % 2 = 1 ∧ u 1 % 2 = 1) := by
    simpa using hpar 0 (by decide)
  have hpar1 : 2 ∣ g 1 ↔ (u 1 % 2 = 1 ∧ u 2 % 2 = 1) := by
    simpa using hpar 1 (by decide)
  have hpar2 : 2 ∣ g 2 ↔ (u 2 % 2 = 1 ∧ u 0 % 2 = 1) := by
    have h := hpar 2 (by decide)
    simpa [u3] using h
  obtain ⟨ie, hie, hgie⟩ := hunit
  have hoddg : ¬ 2 ∣ g ie := by rw [hgie]; omega
  have hnotall : ¬ (u 0 % 2 = 1 ∧ u 1 % 2 = 1 ∧ u 2 % 2 = 1) := by
    rintro ⟨h0,h1,h2⟩
    have hcase : ie = 0 ∨ ie = 1 ∨ ie = 2 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact hoddg (hpar0.mpr ⟨h0,h1⟩)
    · exact hoddg (hpar1.mpr ⟨h1,h2⟩)
    · exact hoddg (hpar2.mpr ⟨h2,h0⟩)
  have evenu : ∃ j < 3, u j % 2 = 0 := by
    by_contra! h
    have h0 : u 0 % 2 = 1 := by have := h 0 (by decide); omega
    have h1 : u 1 % 2 = 1 := by have := h 1 (by decide); omega
    have h2 : u 2 % 2 = 1 := by have := h 2 (by decide); omega
    exact hnotall ⟨h0,h1,h2⟩
  obtain ⟨j, hj, hje⟩ := evenu
  have hjcase : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjcase with rfl | rfl | rfl
  · have hu1odd : u 1 % 2 = 1 := by
      have : ¬ 2 ∣ u 1 := fun hd => by
        have h2 : 2 ∣ u 0 ∧ 2 ∣ u 1 := ⟨Nat.dvd_of_mod_eq_zero hje, hd⟩
        have := (par_gcd (u 0) (u 1)).mpr h2
        rw [hcop0.gcd_eq_one] at this; omega
      omega
    have hu2odd : u 2 % 2 = 1 := by
      have : ¬ 2 ∣ u 2 := fun hd => by
        have h2 : 2 ∣ u 2 ∧ 2 ∣ u 0 := ⟨hd, Nat.dvd_of_mod_eq_zero hje⟩
        have := (par_gcd (u 2) (u 0)).mpr h2
        rw [hcop20.gcd_eq_one] at this; omega
      omega
    have hAodd : g 2 % 2 = 1 := by
      apply mod2_one_of_not_dvd
      rw [hpar2]; omega
    have hBodd : g 0 % 2 = 1 := by
      apply mod2_one_of_not_dvd
      rw [hpar0]; omega
    have hCeven : g 1 % 2 = 0 := by
      apply mod2_zero_of_dvd
      exact hpar1.mpr ⟨hu1odd,hu2odd⟩
    exact p3_core (u 2) (u 0) (u 1) (g 2) (g 0) (g 1) (z 2) (z 0) (z 1)
      hu0 hAodd hBodd hCeven (hpos 1 (by decide))
      hrec2 hrec0 hrec1 hcop20 hcop0 hz2 hz0 hz1
  · have hu0odd : u 0 % 2 = 1 := by
      have : ¬ 2 ∣ u 0 := fun hd => by
        have h2 : 2 ∣ u 0 ∧ 2 ∣ u 1 := ⟨hd, Nat.dvd_of_mod_eq_zero hje⟩
        have := (par_gcd (u 0) (u 1)).mpr h2
        rw [hcop0.gcd_eq_one] at this; omega
      omega
    have hu2odd : u 2 % 2 = 1 := by
      have : ¬ 2 ∣ u 2 := fun hd => by
        have h2 : 2 ∣ u 1 ∧ 2 ∣ u 2 := ⟨Nat.dvd_of_mod_eq_zero hje, hd⟩
        have := (par_gcd (u 1) (u 2)).mpr h2
        rw [hcop1.gcd_eq_one] at this; omega
      omega
    have hAodd : g 0 % 2 = 1 := by
      apply mod2_one_of_not_dvd
      rw [hpar0]; omega
    have hBodd : g 1 % 2 = 1 := by
      apply mod2_one_of_not_dvd
      rw [hpar1]; omega
    have hCeven : g 2 % 2 = 0 := by
      apply mod2_zero_of_dvd
      exact hpar2.mpr ⟨hu2odd,hu0odd⟩
    exact p3_core (u 0) (u 1) (u 2) (g 0) (g 1) (g 2) (z 0) (z 1) (z 2)
      hu1 hAodd hBodd hCeven (hpos 2 (by decide))
      hrec0 hrec1 hrec2 hcop0 hcop1 hz0 hz1 hz2
  · have hu0odd : u 0 % 2 = 1 := by
      have : ¬ 2 ∣ u 0 := fun hd => by
        have h2 : 2 ∣ u 0 ∧ 2 ∣ u 2 := ⟨hd, Nat.dvd_of_mod_eq_zero hje⟩
        have := (par_gcd (u 2) (u 0)).mpr ⟨h2.2,h2.1⟩
        rw [hcop20.gcd_eq_one] at this; omega
      omega
    have hu1odd : u 1 % 2 = 1 := by
      have : ¬ 2 ∣ u 1 := fun hd => by
        have h2 : 2 ∣ u 1 ∧ 2 ∣ u 2 := ⟨hd, Nat.dvd_of_mod_eq_zero hje⟩
        have := (par_gcd (u 1) (u 2)).mpr h2
        rw [hcop1.gcd_eq_one] at this; omega
      omega
    have hAodd : g 1 % 2 = 1 := by
      apply mod2_one_of_not_dvd
      rw [hpar1]; omega
    have hBodd : g 2 % 2 = 1 := by
      apply mod2_one_of_not_dvd
      rw [hpar2]; omega
    have hCeven : g 0 % 2 = 0 := by
      apply mod2_zero_of_dvd
      exact hpar0.mpr ⟨hu0odd,hu1odd⟩
    exact p3_core (u 1) (u 2) (u 0) (g 1) (g 2) (g 0) (z 1) (z 2) (z 0)
      hu2 hAodd hBodd hCeven (hpos 0 (by decide))
      hrec1 hrec2 hrec0 hcop1 hcop20 hz1 hz2 hz0

def H1 : Prop := ∀ (P : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ),
    4 ≤ P → (∀ i ≤ P+1, 0 < u i) →
    u P = u 0 → u (P+1) = u 1 → z P = z 0 →
    (∃ i < P, g i = 1) → (∃ i < P, 3 ≤ g i) →
    (∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1)) →
    (∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1)) →
    (∀ i < P, 2 ∣ g i ∨ g i = 1) → False

def H2 : Prop := ∀ (P : ℕ) (u g : ℕ → ℕ) (z : ℕ → ℤ),
    4 ≤ P → (∀ i ≤ P+1, 0 < u i) →
    u P = u 0 → u (P+1) = u 1 → z P = z 0 →
    (∃ i < P, g i = 1) → (∃ i < P, 3 ≤ g i) →
    (∀ i < P, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * u (i+1)) →
    (∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1)) →
    (∃ i < P, ¬ 2 ∣ g i ∧ g i ≠ 1) → False

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 heven hodd hrec
  by_contra hv0ne
  have hv0 : 0 < v 0 := Nat.pos_of_ne_zero hv0ne
  obtain ⟨D,u,g,z,hD,fac,pu,gd,huP,huP1,hzP,hunit,hbig,step⟩ :=
    primitive_certificate P b v hP hpos hbP hbP1 hvP hvP1
      (fun i hi => by
        obtain ⟨hb,hv,hp⟩ := hrec i hi
        refine ⟨hb,hv,?_⟩
        have hk := hp 1 (by omega)
        simpa [one_mul] using hk)
      hv0
  let G : ℕ → ℕ := fun i => (b i).gcd (b (i+1))
  have hGP : G P = G 0 := by
    have hk := (hrec 0 (by omega)).2.2 1 (by omega)
    simp only [G]
    rw [hbP,hbP1]
    simpa [one_mul] using hk
  have hp2 : 2 ≤ P := by
    obtain ⟨i,hi,hi1⟩ := hunit
    obtain ⟨j,hj,hj3⟩ := hbig
    by_contra hlt
    have hP1 : P = 1 := by omega
    subst P
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst i
    subst j
    omega
  have hparG : ∀ i < P, 2 ∣ G i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1) := by
    refine parity P u b G D hp2 ?_ huP huP1 hGP hmix ?_ ?_ ?_ ?_ ?_
    · rw [hbP, fac 0 (by omega)]
    · intro i hi; rfl
    · intro i hi
      dsimp only [G]
      rw [← (gd i hi).1]
      exact (gd i hi).2
    · intro i hi
      dsimp only [G]
      have hgi := (gd i hi).1
      rw [← hgi]
      have hr := (hrec i hi).1
      rw [← hgi] at hr
      exact hr
    · intro i hi
      dsimp only [G]
      rw [← (gd i hi).1]
      exact (step i hi).2.2.1
    · intro i hi
      exact (step i hi).2.1
  have hpar : ∀ i < P, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1) := by
    intro i hi
    rw [(gd i hi).1]
    exact hparG i hi
  by_cases hP3 : P = 3
  · subst P
    have hrec0 : g 0 * u 2 = u 0 + u 1 := by
      simpa using (step 0 (by decide)).2.2.1
    have hrec1a : g 1 * u 3 = u 1 + u 2 := by
      simpa using (step 1 (by decide)).2.2.1
    have hrec1 : g 1 * u 0 = u 1 + u 2 := by
      rw [huP] at hrec1a
      exact hrec1a
    have hrec2a : g 2 * u 4 = u 2 + u 3 := by
      simpa using (step 2 (by decide)).2.2.1
    have hrec2 : g 2 * u 1 = u 2 + u 0 := by
      rw [huP1,huP] at hrec2a
      exact hrec2a
    have hz0 : z 0 + (g 0 : ℤ) * z 1 = (g 0 : ℤ)^2 * (u 1 : ℤ) := by
      simpa using (step 0 (by decide)).2.2.2.2
    have hz1 : z 1 + (g 1 : ℤ) * z 2 = (g 1 : ℤ)^2 * (u 2 : ℤ) := by
      simpa using (step 1 (by decide)).2.2.2.2
    have hz2a : z 2 + (g 2 : ℤ) * z 3 = (g 2 : ℤ)^2 * (u 3 : ℤ) := by
      simpa using (step 2 (by decide)).2.2.2.2
    have hz2 : z 2 + (g 2 : ℤ) * z 0 = (g 2 : ℤ)^2 * (u 0 : ℤ) := by
      rw [hzP, huP] at hz2a
      exact hz2a
    have hcop0 : Nat.Coprime (u 0) (u 1) := by
      simpa using (step 0 (by decide)).2.1
    have hcop1 : Nat.Coprime (u 1) (u 2) := by
      simpa using (step 1 (by decide)).2.1
    have hcop20 : Nat.Coprime (u 2) (u 0) := by
      have h := (step 2 (by decide)).2.1
      rw [huP] at h
      exact h
    exact no_cert_P3 u g z (pu 0 (by omega)) (pu 1 (by omega)) (pu 2 (by omega))
      hunit hbig (fun i hi => (step i hi).1) hcop0 hcop1 hcop20
      hrec0 hrec1 hrec2 hz0 hz1 hz2 huP hpar
  · have hP4 : 4 ≤ P := by omega
    by_cases hoddnon : ∃ i < P, ¬ 2 ∣ g i ∧ g i ≠ 1
    · exact h2 P u g z hP4 pu huP huP1 hzP hunit hbig step hpar hoddnon
    · push Not at hoddnon
      apply h1 P u g z hP4 pu huP huP1 hzP hunit hbig step hpar
      intro i hi
      by_cases h2g : 2 ∣ g i
      · exact Or.inl h2g
      · exact Or.inr (hoddnon i hi h2g)

end OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1
