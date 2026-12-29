import OMAReductions.R_oeis_a401168_R1_H2_R2

-- Reduction oeis-a401168.R1.H2.R2.H2.R1 of step oeis-a401168.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a401168_R1_H2_R2_H2_R1

open Real

/-
Source https://oeis.org/A401168. This continues the lower convergent test of the parent
reduction by @rautej1. For reduced denominator d = s*u² with s squarefree and next digit A,
the obstruction proved below is 9*s² < 2*(A+2), with d odd and greater than 10^29. The two
hypotheses are sufficient bounds on separate data of the continued fraction. Neither is
assumed to follow from a finite prefix.
-/

/-- A quadratic bound in the index for the next digit.
This only concerns even convergents with large odd denominator. -/
def H1 : Prop :=
  let z := log (2+√3)/2
  ∀ j : ℕ, Even j → Odd (z.convergent j).den → 10^29 < (z.convergent j).den →
    2*(⌊(fun v : ℝ => (Int.fract v)⁻¹)^[j+1] z⌋₊ + 2) ≤ 9*(j+1)^2

/-- The squarefree part of the denominator exceeds the convergent index.
The test only uses the prefix through j, without the next digit. -/
def H2 : Prop :=
  let z := log (2+√3)/2
  ∀ j : ℕ, Even j → Odd (z.convergent j).den → 10^29 < (z.convergent j).den →
    ∀ s u : ℕ, Squarefree s → (z.convergent j).den = s*u^2 → j < s

/-
The scaled logarithm at q has a positive series. Its first omitted coefficient after the
constant term is at most 1/3.
-/
lemma scaled_series (q : ℝ) (hq : 1 < q) :
    HasSum (fun i : ℕ => (1 / (2*(i:ℝ)+1)) * (q⁻¹^2)^i)
      (q/2 * log ((q+1)/(q-1))) := by
  have qp : 0 < q := by linarith
  have ip : 0 < q⁻¹ := inv_pos.mpr qp
  have sm := inv_lt_one_of_one_lt₀ hq
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one
    (show |q⁻¹| < 1 by rwa [abs_of_pos ip])).mul_left (q/2)
  rw [← Real.log_div (by positivity) (by linarith),
    show (1+q⁻¹)/(1-q⁻¹) = (q+1)/(q-1) by
      have : q-1 ≠ 0 := by linarith
      have : 1-q⁻¹ ≠ 0 := by linarith
      field_simp] at h
  refine h.congr_fun ?_
  intro i
  rw [pow_add,pow_mul,pow_one]
  field_simp

lemma scaled_est {q : ℝ} (hq : 1 < q) :
    q/2 * log ((q+1)/(q-1)) ≤ 1 + 1/(3*(q^2-1)) := by
  have h0 : 0 < q := by linarith
  have h1 : q⁻¹^2 < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (by decide)
  have hs := (hasSum_nat_add_iff' 1).mpr (scaled_series q hq)
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg q⁻¹) h1).mul_left (q⁻¹^2/3)
  have t := hasSum_le (f := fun i : ℕ => 1 / (2*((i+1:ℕ):ℝ)+1) * (q⁻¹^2)^(i+1))
    (by
      intro i
      rw [pow_succ',← mul_assoc,div_eq_mul_one_div (q⁻¹^2),mul_comm (q⁻¹^2) (1/3)]
      push_cast
      gcongr
      linarith) hs hg
  norm_num at t
  have den : 0 < q^2-1 := by nlinarith
  have eq : q⁻¹^2/3 * (1-q⁻¹^2)⁻¹ = 1/(3*(q^2-1)) := by
    have h : 1-q⁻¹^2 ≠ 0 := by linarith
    field_simp
  rw [← eq,add_comm (1:ℝ),inv_pow]
  exact t

lemma z_ceiling : log (2+√3)/2 < 33/50 := by
  suffices log (2+√3) < 33/25 by linarith
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have upper : √(3:ℝ) < 17321 / 10000 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 33/25) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith

lemma from_error {q : ℝ} (m : ℕ) (hq : 9 ≤ q)
    (h : 2 ≤ 9*q^2*(log (2+√3)/2 - m/q)) :
    ((q+1)/(q-1))^m ≤ 2 + √3 := by
  have pos : 0 < q := by linarith
  have hm : 0 ≤ (m:ℝ)/q := by positivity
  have hs : 81 ≤ q^2 := by nlinarith
  have den : 0 < q^2-1 := by linarith
  let z := log (2+√3)/2
  have lim : (m:ℝ)/q * (1 + 1/(3*(q^2-1))) ≤ z := by
    have half : (m:ℝ)/q ≤ z-2/(9*q^2) := by
      have e := (div_le_iff₀ (by positivity : 0 < 9*q^2)).mpr
        (show 2 ≤ (z-m/q)*(9*q^2) by rw [mul_comm]; exact h)
      linarith
    apply (mul_le_mul_of_nonneg_right half (by positivity : 0 ≤ 1 + 1/(3*(q^2-1)))).trans
    have ub : z < 33/50 := z_ceiling
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ub.le (sq_nonneg q)]
  have hh := (mul_le_mul_of_nonneg_left (scaled_est (show 1 < q by linarith)) hm).trans lim
  have hp : 0 < q-1 := by linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
  rw [← mul_assoc,show (m:ℝ)/q*(q/2) = m/2 by field_simp] at hh
  unfold z at hh
  linarith

lemma odd_den {b m : ℕ} {r : ℚ} (e : (m:ℚ)/b^2 = r) :
    r.den ∣ b^2 := by
  rw [← e]
  have h := Rat.den_dvd (m:ℤ) ((b^2:ℕ):ℤ)
  rw [Rat.divInt_eq_div] at h
  simpa using (Int.natCast_dvd_natCast.mp h)

lemma square_form {d b : ℕ} (hd : 0 < d) (db : d ∣ b^2) :
    ∃ s u k : ℕ, 0 < s ∧ 0 < u ∧ d = s*u^2 ∧ b = s*u*k := by
  let g := d.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hd
  let u := d/g
  let k := b/g
  have de : g*u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have be : g*k = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : u.Coprime k := Nat.coprime_div_gcd_div_gcd hg
  have dvd : u ∣ k^2*g := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [de,show g*(k^2*g) = (g*k)^2 by ring,be]
    exact db
  obtain ⟨s,hs⟩ := (cop.pow_right 2).dvd_of_dvd_mul_left dvd
  have up : 0 < u := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at de; omega
  have sp : 0 < s := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at hs; omega
  refine ⟨s,u,k,sp,up,?_,?_⟩
  · rw [← de,hs]
    ring
  rw [← be,hs]
  ring

/-
At q = √3 the series represents √3 times the desired logarithmic constant. Round each term
down after scaling by 3^N, and charge one unit for each rounding and two for the tail.
-/
lemma z_series : HasSum (fun i : ℕ => 1 / (2*(i:ℝ)+1) * ((1:ℝ)/3)^i)
    (√3 * (log (2+√3)/2)) := by
  have hp : 1 < √(3:ℝ) := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have eq : (√(3:ℝ)+1)/(√3-1) = 2+√3 := by
    apply (div_eq_iff (by linarith)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h := scaled_series _ hp
  rw [eq,inv_pow,Real.sq_sqrt (by norm_num),← one_div,div_mul_eq_mul_div,mul_div_assoc] at h
  exact h

lemma rounded_term (i B : ℕ) :
    let a := B / ((2*i+1)*3^i)
    let t := (B:ℝ) * (1 / (2*(i:ℝ)+1) * ((1:ℝ)/3)^i)
    (a:ℝ) ≤ t ∧ t ≤ a + 1 := by
  let d := (2*i+1)*3^i
  have dp : 0 < d := by unfold d; positivity
  have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
  dsimp only
  rw [show (B:ℝ) * (1 / (2*(i:ℝ)+1) * ((1:ℝ)/3)^i) = B/(d:ℝ) by
    unfold d
    push_cast
    rw [div_pow,one_pow]
    field_simp]
  rw [le_div_iff₀ dp',div_le_iff₀ dp',mul_comm _ (d:ℝ)]
  constructor
  · have hv := Nat.div_mul_le_self B d
    rw [mul_comm] at hv
    exact_mod_cast hv
  · have hv := (Nat.lt_mul_div_succ B dp).le
    rw [mul_comm] at hv
    exact_mod_cast hv

lemma rounded_sum (N B F : ℕ) (hB : B = 3^N)
    (hF : ∑ i ∈ Finset.range N, B / ((2*i+1)*3^i) = F) :
    (F:ℝ) ≤ (B:ℝ) * (√3 * (log (2+√3)/2)) ∧
      (B:ℝ) * (√3 * (log (2+√3)/2)) ≤ F + (N:ℝ) + 2 := by
  have ht := (hasSum_nat_add_iff' N).mpr (z_series.mul_left (B:ℝ))
  have lo := ht.nonneg (by intro i; positivity)
  have hi := hasSum_le (by
    intro i
    show (B:ℝ) * (1 / (2*((i+N:ℕ):ℝ)+1) * (1/3:ℝ)^(i+N)) ≤ (1/3:ℝ)^i
    rw [mul_left_comm,pow_add,mul_left_comm (B:ℝ),
      show (B:ℝ) * (1/3:ℝ)^N = 1 by rw [hB]; push_cast; rw [div_pow,one_pow]; field_simp,
      mul_one]
    exact mul_le_of_le_one_left (by positivity) (by
      rw [div_le_iff₀ (by positivity)]
      simpa using (show (0:ℝ) ≤ 2*((i+N:ℕ):ℝ) by positivity))) ht (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num))
  have flo := Finset.sum_le_sum (s := Finset.range N) (fun i _ => (rounded_term i B).1)
  have fhi := Finset.sum_le_sum (s := Finset.range N) (fun i _ => (rounded_term i B).2)
  rw [← Nat.cast_sum,hF] at flo
  rw [Finset.sum_add_distrib,← Nat.cast_sum,hF,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one] at fhi
  rw [show (1-(1:ℝ)/3)⁻¹ = 3/2 by norm_num] at hi
  constructor <;> linarith

lemma enclosure (N B F L U M : ℕ) (hB : B = 3^N)
    (hF : ∑ i ∈ Finset.range N, B / ((2*i+1)*3^i) = F)
    (hl : 3*(L*B)^2 ≤ (F*M)^2) (hu : ((F+N+2)*M)^2 ≤ 3*(U*B)^2) :
    (L:ℝ) ≤ (M:ℝ)*(log (2+√3)/2) ∧ (M:ℝ)*(log (2+√3)/2) ≤ U := by
  obtain ⟨h₀,h₁⟩ := rounded_sum N B F hB hF
  have bp : 0 < B := by rw [hB]; positivity
  have mp : 0 ≤ (M:ℝ) := by positivity
  have sp : 0 < √(3:ℝ)*(B:ℝ) := by positivity
  constructor
  · have ha : √(3:ℝ)*(L*B:ℝ) ≤ F*M := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
      exact_mod_cast hl
    apply le_of_mul_le_mul_left _ sp
    linarith only [ha,mul_le_mul_of_nonneg_right h₀ mp]
  · have ha : (F+(N:ℝ)+2)*M ≤ √(3:ℝ)*(U*B:ℝ) := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow (√(3:ℝ)),Real.sq_sqrt (by norm_num)]
      exact_mod_cast hu
    apply le_of_mul_le_mul_left _ sp
    linarith only [ha,mul_le_mul_of_nonneg_right h₁ mp]

lemma log_bounds :
    (6584789484624083543125231736539842220134909857337582398842361284 : ℝ) ≤ 10000000000000000000000000000000000000000000000000000000000000000*(log (2+√3)/2) ∧
    (10000000000000000000000000000000000000000000000000000000000000000 : ℝ)*(log (2+√3)/2) ≤ 6584789484624083543125231736539842220134909857337582398842361285 := by
  have hh := enclosure 150
    369988485035126972924700782451696644186473100389722973815184405301748249
    421978894910867094622171556088198230930829058123684147168339696165250542
    6584789484624083543125231736539842220134909857337582398842361284
    6584789484624083543125231736539842220134909857337582398842361285 10000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at hh
  exact hh

/-
Write the candidate as a/e, with e dividing the presented odd square q. On an interval d ≤
2e < D the two errors force the integer determinant a*d - p*e to vanish.
-/
lemma near_error {e a q : ℕ} {z : ℝ} (ep : 0 < e) (eq : e ≤ q)
    (hl : (a:ℝ)/e ≤ z) (hu : 9*(q:ℝ)^2*(z-a/e) < 2) :
    0 ≤ (e:ℝ)*z-a ∧ 4*e*((e:ℝ)*z-a) < 1 := by
  have ep' : 0 < (e:ℝ) := by exact_mod_cast ep
  have sub : 0 ≤ z-a/(e:ℝ) := sub_nonneg.mpr hl
  have cmp : 9*(e:ℝ)^2*(z-a/e) ≤ 9*(q:ℝ)^2*(z-a/e) := by gcongr
  have h : (e:ℝ)*z-a = (e:ℝ)*(z-a/e) := by field_simp
  rw [h]
  exact ⟨mul_nonneg ep'.le sub,by linarith only [cmp,hu]⟩

lemma determinant {e a p d D : ℕ} {z : ℝ}
    (lo : d ≤ 2*e) (hi : 2*e < D)
    (h₁ : 0 ≤ (e:ℝ)*z-a) (h₂ : 4*e*((e:ℝ)*z-a) < 1)
    (h₃ : (D:ℝ)*(d*z-p) ≤ 1) (h₄ : (D:ℝ)*(p-d*z) ≤ 1) :
    a*d = p*e := by
  have mid : 2*d*((e:ℝ)*z-a) < 1 := by
    have t : (d:ℝ) ≤ 2*e := by exact_mod_cast lo
    linarith only [h₂,mul_le_mul_of_nonneg_right t h₁]
  have up : (2:ℝ)*e ≤ D := by exact_mod_cast hi.le
  have r (x : ℝ) (hx : (D:ℝ)*x ≤ 1) : 2*e*x ≤ 1 := by
    rcases le_total 0 x with h | h
    · exact (mul_le_mul_of_nonneg_right up h).trans hx
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by norm_num)
  have l : p*e < a*d+1 := by
    have h : (p:ℝ)*e < (a:ℝ)*d+1 := by linarith only [mid,r _ h₄]
    exact_mod_cast h
  have u : a*d < p*e+1 := by
    have h : (a:ℝ)*d < (p:ℝ)*e+1 := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) h₁,r _ h₃]
    exact_mod_cast h
  omega

lemma multiplier {b d k : ℕ} (bp : 0 < b) (dvd : d ∣ b^2)
    (hk : k = 1 ∨ k = 2 ∧ (Nat.sqrt d)^2 ≠ d) : k*d ≤ b^2 := by
  have bpos : 0 < b^2 := by positivity
  rcases hk with rfl | ⟨rfl,hn⟩
  · rw [one_mul]
    exact Nat.le_of_dvd bpos dvd
  have neq : b^2 ≠ d := fun h => hn (by rw [← h,Nat.sqrt_eq'])
  obtain ⟨l,hl⟩ := dvd
  have lp : 0 < l := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hl; omega)
  have ln : l ≠ 1 := fun h => neq (by rwa [h,mul_one] at hl)
  rw [hl,mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

lemma row_error {L U M p d D : ℕ} {z : ℝ}
    (mp : 0 < M) (zl : (L:ℝ) ≤ M*z) (zu : (M:ℝ)*z ≤ U)
    (l : D*d*U ≤ D*p*M+M) (u : D*p*M ≤ D*d*L+M) :
    (D:ℝ)*(d*z-p) ≤ 1 ∧ (D:ℝ)*(p-d*z) ≤ 1 := by
  have mp' : 0 < (M:ℝ) := by exact_mod_cast mp
  have nn : 0 ≤ (D:ℝ)*d := by positivity
  constructor
  · have lt : (D:ℝ)*d*U ≤ (D:ℝ)*p*M+M := by exact_mod_cast l
    apply le_of_mul_le_mul_left _ mp'
    linarith only [lt,mul_le_mul_of_nonneg_left zu nn]
  · have ut : (D:ℝ)*p*M ≤ (D:ℝ)*d*L+M := by exact_mod_cast u
    apply le_of_mul_le_mul_left _ mp'
    linarith only [ut,mul_le_mul_of_nonneg_left zl nn]

lemma row_lower {L M p d k q : ℕ} {z : ℝ}
    (mp : 0 < M) (dp : 0 < d) (zl : (L:ℝ) ≤ M*z)
    (zk : 2*M + 9*k^2*d*p*M ≤ 9*k^2*d^2*L)
    (hs : k*d ≤ q) (hp : (p:ℝ)/d ≤ z) :
    2 ≤ 9*(q:ℝ)^2*(z-p/d) := by
  have mp' : 0 < (M:ℝ) := by exact_mod_cast mp
  have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
  have zkr : 2*(M:ℝ) + 9*(k:ℝ)^2*d*p*M ≤ 9*(k:ℝ)^2*(d:ℝ)^2*L := by
    exact_mod_cast zk
  have hh : 9*((k:ℝ)*d)^2*(z-p/d) = 9*(k:ℝ)^2*d*(d*z-p) := by field_simp
  calc
    2 ≤ 9*((k:ℝ)*d)^2*(z-p/d) := by
      rw [hh]
      apply le_of_mul_le_mul_left _ mp'
      linarith only [zkr,mul_le_mul_of_nonneg_left zl (show 0 ≤ 9*(k:ℝ)^2*(d:ℝ)^2 by positivity)]
    _ ≤ _ := by
      have sq : (k:ℝ)*d ≤ (q:ℝ) := by exact_mod_cast hs
      have : 0 ≤ z - (p:ℝ)/d := sub_nonneg.mpr hp
      gcongr

/-
For an equal fraction, an upper approximant is impossible. Otherwise d divides q by
coprimality. An even d is impossible, and a nonsquare d forces q ≥ 2d.
-/
lemma advance {L U M a e b : ℕ} {z : ℝ}
    (mp : 0 < M) (zl : (L:ℝ) ≤ M*z) (zu : (M:ℝ)*z ≤ U)
    (bp : 0 < b) (odd : Odd b) (ep : 0 < e) (dv : e ∣ b^2)
    (hl : (a:ℝ)/e ≤ z) (hu : 9*((b^2:ℕ):ℝ)^2*(z-a/e) < 2)
    (p d D k : ℕ)
    (row : 0 < d ∧ D*d*U ≤ D*p*M+M ∧ D*p*M ≤ D*d*L+M ∧
      (d*U < p*M ∨ d.Coprime p ∧ (d%2 = 0 ∨
        (k = 1 ∨ k = 2 ∧ (Nat.sqrt d)^2 ≠ d) ∧
          2*M + 9*k^2*d*p*M ≤ 9*k^2*d^2*L)))
    (lo : d ≤ 2*e) : D ≤ 2*e := by
  by_contra! hi
  obtain ⟨dp,l,u,h⟩ := row
  obtain ⟨h₁,h₂⟩ := near_error ep (Nat.le_of_dvd (by positivity) dv) hl hu
  obtain ⟨h₃,h₄⟩ := row_error mp zl zu l u
  have det := determinant lo hi h₁ h₂ h₃ h₄
  have ep' : 0 < (e:ℝ) := by exact_mod_cast ep
  have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
  have same : (a:ℝ)/e = (p:ℝ)/d := by
    rw [div_eq_div_iff ep'.ne' dp'.ne']
    exact_mod_cast det
  rw [same] at hl hu
  rcases h with ub | ⟨cop,h⟩
  · have ub' : (d:ℝ)*U < (p:ℝ)*M := by exact_mod_cast ub
    rw [div_le_iff₀ dp'] at hl
    linarith only [ub',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) M),
      mul_le_mul_of_nonneg_left zu dp'.le]
  have de : d ∣ e := cop.dvd_of_dvd_mul_left (by rw [← det]; exact dvd_mul_left d a)
  have db := de.trans dv
  rcases h with even | ⟨hk,zk⟩
  · have od := (odd.pow (n:=2)).of_dvd_nat db
    rw [Nat.odd_iff] at od
    omega
  exact (not_lt.mpr (row_lower mp dp zl zk (multiplier bp db hk) hl)) hu

/-
Successive rows give p, d, D and the required multiplier k. The kernel checks the integer
inequalities with the same enclosure throughout.
-/
lemma certified_range {a e b : ℕ} (bp : 0 < b) (odd : Odd b) (ep : 0 < e)
    (dv : e ∣ b^2) (hl : (a:ℝ)/e ≤ log (2+√3)/2) (small : e ≤ 10^29) :
    2 ≤ 9*((b^2:ℕ):ℝ)^2*(log (2+√3)/2 - a/e) := by
  by_contra! hu
  have h := advance (L := 6584789484624083543125231736539842220134909857337582398842361284)
    (U := 6584789484624083543125231736539842220134909857337582398842361285)
    (M := 10000000000000000000000000000000000000000000000000000000000000000) (z := log (2+√3)/2)
    (by decide) (by push_cast; exact log_bounds.1) (by push_cast; exact log_bounds.2)
    bp odd ep dv hl hu
  have w : 2 ≤ 2*e := by omega
  have w := h 1 2 3 1 (by decide +kernel) w
  have w := h 2 3 38 1 (by decide +kernel) w
  have w := h 25 38 41 1 (by decide +kernel) w
  have w := h 27 41 407 1 (by decide +kernel) w
  have w := h 268 407 855 1 (by decide +kernel) w
  have w := h 563 855 1262 1 (by decide +kernel) w
  have w := h 831 1262 2117 1 (by decide +kernel) w
  have w := h 1394 2117 13964 1 (by decide +kernel) w
  have w := h 9195 13964 16081 1 (by decide +kernel) w
  have w := h 10589 16081 30045 1 (by decide +kernel) w
  have w := h 19784 30045 136261 2 (by decide +kernel) w
  have w := h 89725 136261 166306 1 (by decide +kernel) w
  have w := h 109509 166306 302567 1 (by decide +kernel) w
  have w := h 199234 302567 1679141 1 (by decide +kernel) w
  have w := h 1105679 1679141 7019131 2 (by decide +kernel) w
  have w := h 4621950 7019131 8698272 1 (by decide +kernel) w
  have w := h 5727629 8698272 102700123 1 (by decide +kernel) w
  have w := h 67625869 102700123 830299256 1 (by decide +kernel) w
  have w := h 546734581 830299256 1763298635 1 (by decide +kernel) w
  have w := h 1161095031 1763298635 34332973321 1 (by decide +kernel) w
  have w := h 22607540170 34332973321 36096271956 1 (by decide +kernel) w
  have w := h 23768635201 36096271956 106525517233 1 (by decide +kernel) w
  have w := h 70144810572 106525517233 462198340888 2 (by decide +kernel) w
  have w := h 304347877489 462198340888 568723858121 1 (by decide +kernel) w
  have w := h 374492688061 568723858121 1599646057130 1 (by decide +kernel) w
  have w := h 1053333253611 1599646057130 2168369915251 1 (by decide +kernel) w
  have w := h 1427825941672 2168369915251 3768015972381 1 (by decide +kernel) w
  have w := h 2481159195283 3768015972381 51152577556204 1 (by decide +kernel) w
  have w := h 33682895480351 51152577556204 106073171084789 1 (by decide +kernel) w
  have w := h 69846950155985 106073171084789 157225748640993 1 (by decide +kernel) w
  have w := h 103529845636336 157225748640993 1049427662930747 2 (by decide +kernel) w
  have w := h 691026023974001 1049427662930747 5404364063294728 1 (by decide +kernel) w
  have w := h 3558659965506341 5404364063294728 6453791726225475 1 (by decide +kernel) w
  have w := h 4249685989480342 6453791726225475 24765739241971153 1 (by decide +kernel) w
  have w := h 16307717933947367 24765739241971153 229345444903965852 2 (by decide +kernel) w
  have w := h 151019147395006645 229345444903965852 712802073953868709 1 (by decide +kernel) w
  have w := h 469365160118967302 712802073953868709 2367751666765571979 1 (by decide +kernel) w
  have w := h 1559114627751908551 2367751666765571979 3080553740719440688 1 (by decide +kernel) w
  have w := h 2028479787870875853 3080553740719440688 8528859148204453355 1 (by decide +kernel) w
  have w := h 5616074203493660257 8528859148204453355 11609412888923894043 1 (by decide +kernel) w
  have w := h 7644553991364536110 11609412888923894043 31747684926052241441 1 (by decide +kernel) w
  have w := h 20905182186222732477 31747684926052241441 329086262149446308453 1 (by decide +kernel) w
  have w := h 216696375853591860880 329086262149446308453 360833947075498549894 1 (by decide +kernel) w
  have w := h 237601558039814593357 360833947075498549894 689920209224944858347 1 (by decide +kernel) w
  have w := h 454297933893406454237 689920209224944858347 1740674365525388266588 1 (by decide +kernel) w
  have w := h 1146197425826627501831 1740674365525388266588 2430594574750333124935 1 (by decide +kernel) w
  have w := h 1600495359720033956068 2430594574750333124935 4171268940275721391523 1 (by decide +kernel) w
  have w := h 2746692785546661457899 4171268940275721391523 10773132455301775907981 1 (by decide +kernel) w
  have w := h 7093880930813356871866 10773132455301775907981 79583196127388152747390 2 (by decide +kernel) w
  have w := h 52403859301240159560961 79583196127388152747390 647438701474406997887101 1 (by decide +kernel) w
  have w := h 426324755340734633359554 647438701474406997887101 727021897601795150634491 1 (by decide +kernel) w
  have w := h 478728614641974792920515 727021897601795150634491 2828504394279792449790574 1 (by decide +kernel) w
  have w := h 1862510599266659012121099 2828504394279792449790574 3555526291881587600425065 1 (by decide +kernel) w
  have w := h 2341239213908633805041614 3555526291881587600425065 6384030686161380050215639 1 (by decide +kernel) w
  have w := h 4203749813175292817162713 6384030686161380050215639 48243741095011247951934538 2 (by decide +kernel) w
  have w := h 31767487906135683525180605 48243741095011247951934538 1067746334776408834992775475 1 (by decide +kernel) w
  have w := h 703088483748160330371136023 1067746334776408834992775475 1115990075871420082944710013 1 (by decide +kernel) w
  have w := h 734855971654296013896316628 1115990075871420082944710013 14459627245233449830329295631 1 (by decide +kernel) w
  have w := h 9521360143599712497126935559 14459627245233449830329295631 15575617321104869913274005644 1 (by decide +kernel) w
  have w := h 10256216115254008511023252187 15575617321104869913274005644 61186479208548059570151312563 1 (by decide +kernel) w
  have w := h 40290008489361738030196692120 61186479208548059570151312563 76762096529652929483425318207 1 (by decide +kernel) w
  have w := h 50546224604615746541219944307 76762096529652929483425318207 214710672267853918537001948977 1 (by decide +kernel) w
  omega

lemma cert_rat {r : ℚ} {b : ℕ} (bp : 0 < b) (odd : Odd b)
    (dv : r.den ∣ b^2) (pos : 0 ≤ (r:ℝ)) (hl : (r:ℝ) ≤ log (2+√3)/2)
    (small : r.den ≤ 10^29) : 2 ≤ 9*((b^2:ℕ):ℝ)^2*(log (2+√3)/2 - (r:ℝ)) := by
  have hnum := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp pos)
  have e : (r.num.toNat:ℝ)/r.den = (r:ℝ) := by
    rw [Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg hnum]
  rw [← e] at hl ⊢
  exact certified_range bp odd r.den_pos dv hl small

lemma small_den {b m : ℕ} (hb : 3 ≤ b) (odd : Odd b)
    (hl : (m:ℝ) ≤ log (2+√3)/2 * ((b^2:ℕ):ℝ))
    (small : ((m:ℚ)/(b^2:ℕ)).den ≤ 10^29) :
    ((((b^2:ℕ):ℝ)+1)/(((b^2:ℕ):ℝ)-1))^m ≤ 2 + √3 := by
  have bp : 0 < b := by omega
  have hq : 9 ≤ ((b^2:ℕ):ℝ) := by exact_mod_cast (show 9 ≤ b^2 by nlinarith)
  have e : (((m:ℚ)/(b^2:ℕ):ℚ):ℝ) = (m:ℝ)/((b^2:ℕ):ℝ) := by push_cast; rfl
  have dv : ((m:ℚ)/(b^2:ℕ)).den ∣ b^2 :=
    odd_den (by push_cast; rfl)
  apply from_error m hq
  have hr := cert_rat bp odd dv (by rw [e]; positivity)
    (by rw [e]; exact (div_le_iff₀ (by linarith)).mpr hl) small
  rwa [e] at hr

/-
If d = s*u² with s squarefree, the smallest square multiple is d*s and divides every square
multiple of d.
-/
lemma minimal_multiple (d : ℕ) (hp : 0 < d) :
    ∃ s u : ℕ, Squarefree s ∧ 0 < s ∧ d = s*u^2 ∧
      ∀ b : ℕ, d ∣ b^2 ↔ s*u ∣ b := by
  obtain ⟨s,u,e,sf⟩ := Nat.sq_mul_squarefree d
  have de : d = s*u^2 := by rw [mul_comm]; exact e.symm
  have sp : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at de; omega
  have up : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at de; omega
  refine ⟨s,u,sf,sp,de,?_⟩
  intro b
  constructor
  · intro dv
    have uu : u^2 ∣ b^2 := dvd_trans (by rw [de]; exact dvd_mul_left _ _) dv
    obtain ⟨k,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp uu
    rw [de,mul_comm s,mul_pow] at dv
    have sk := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < u^2) dv
    obtain ⟨a,v,w,_,_,se,ke⟩ := square_form sp sk
    have vv : v = 1 := Nat.isUnit_iff.mp (sf v (by rw [se,pow_two]; exact dvd_mul_left _ _))
    rw [vv,mul_one] at ke
    rw [vv,one_pow,mul_one] at se
    exact ⟨w,by rw [se,ke]; ring⟩
  · rintro ⟨k,rfl⟩
    exact ⟨s*k^2,by rw [de]; ring⟩

/-
Nontermination. Here is a Hermite argument specialized to exp(x) + exp(-x) = 4. For x = a/b
and n+1 a large prime, use P = X^n*(X²-a²)^(n+1) and Q = ∑ b^i P^(i). Taylor coefficients
at the three integer roots control Q modulo (n+1)!.
-/
open Polynomial Filter

lemma weighted_derivative (P : ℤ[X]) (b x : ℤ) (i : ℕ) :
    eval x (C (b^i) * (⇑derivative)^[i] P) =
      b^i * (i.factorial * (taylor x P).coeff i) := by
  rw [eval_mul,eval_C,taylor_coeff,← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

lemma weighted_poly (P Q : ℤ[X]) (b : ℤ) (N : ℕ) (hn : P.natDegree < N+1)
    (hQ : Q = ∑ i ∈ Finset.range (N+1), C (b^i) * (⇑derivative)^[i] P) :
    C b * derivative Q = Q - P := by
  let f := fun i : ℕ => C (b^i) * (⇑derivative)^[i] P
  have z : f (N+1) = 0 := by simp [f,iterate_derivative_eq_zero hn]
  have succ (i : ℕ) : C b * derivative (f i) = f (i+1) := by
    unfold f
    rw [derivative_C_mul,← mul_assoc,← map_mul,← pow_succ',Function.iterate_succ_apply']
  change Q = ∑ i ∈ Finset.range (N+1), f i at hQ
  rw [hQ,derivative_sum,Finset.mul_sum]
  simp_rw [succ]
  rw [Finset.sum_range_succ,z,add_zero,Finset.sum_range_succ' f N]
  have f0 : f 0 = P := by simp [f]
  rw [f0,add_sub_cancel_right]

lemma weighted_mod (P Q : ℤ[X]) (b x : ℤ) (N n : ℕ) (hn : n ≤ N)
    (hQ : Q = ∑ i ∈ Finset.range (N+1), C (b^i) * (⇑derivative)^[i] P)
    (h : ∀ i < n, (taylor x P).coeff i = 0) :
    eval x Q ≡ b^n * (n.factorial * (taylor x P).coeff n) [ZMOD (n+1).factorial] := by
  let g (i : ℕ) := if i = n then b^n * (n.factorial * (taylor x P).coeff n) else (0:ℤ)
  have e : ∑ i ∈ Finset.range (N+1), g i = b^n * (n.factorial * (taylor x P).coeff n) := by
    simp [g,Finset.mem_range,hn]
  rw [← e,hQ,eval_finsetSum]
  apply Int.ModEq.sum
  intro i _
  rw [weighted_derivative]
  rcases lt_trichotomy i n with l|rfl|l
  · simp [g,l.ne,h i l]
  · simp [g]
  · simp only [g,if_neg l.ne',Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial l)) _) _

lemma weighted_root (P Q R : ℤ[X]) (b x : ℤ) (N n : ℕ) (hn : n ≤ N)
    (hQ : Q = ∑ i ∈ Finset.range (N+1), C (b^i) * (⇑derivative)^[i] P)
    (hP : P = (X-C x)^(n+1)*R) : eval x Q ≡ 0 [ZMOD (n+1).factorial] := by
  have h (i : ℕ) (hi : i < n+1) : (taylor x P).coeff i = 0 := by
    rw [hP,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right,
      coeff_X_pow_mul',if_neg (not_le.mpr hi)]
  have t := weighted_mod P Q b x N n hn hQ (fun i e => h i (by omega))
  rwa [h n (by omega),mul_zero,mul_zero] at t

lemma mod_lower {Z W : ℤ} {n : ℕ}
    (h : Z ≡ n.factorial * W [ZMOD (n+1).factorial])
    (hw : ¬ (n+1) ∣ W.natAbs) : (n.factorial:ℝ) ≤ |(Z:ℝ)| := by
  have zn : Z ≠ 0 := by
    intro e
    rw [e,Int.modEq_iff_dvd,sub_zero] at h
    have hh := Int.natAbs_dvd_natAbs.mpr h
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.factorial_succ] at hh
    rw [Nat.mul_comm (n+1)] at hh
    exact hw (Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos _) hh)
  have dz : (n.factorial:ℤ) ∣ Z := by
    have e := h.of_dvd (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (Nat.le_succ n)))
    exact Int.modEq_zero_iff_dvd.mp (e.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  have da : (n.factorial:ℤ) ∣ |Z| := by
    rcases le_total 0 Z with l | r
    · rwa [abs_of_nonneg l]
    rwa [abs_of_nonpos r,dvd_neg]
  have la := Int.le_of_dvd (abs_pos.mpr zn) da
  exact_mod_cast la

lemma hermite_lower (P Q : ℤ[X]) (a b N n : ℕ) (hn : n ≤ N)
    (ha : 0 < a) (hb : 0 < b) (hp : (n+1).Prime) (lt : 4*a*b < n+1)
    (hP : P = X^n * ((X - C (a:ℤ))*(X - C (-(a:ℤ))))^(n+1))
    (hQ : Q = ∑ i ∈ Finset.range (N+1), C ((b:ℤ)^i) * (⇑derivative)^[i] P) :
    (n.factorial:ℝ) ≤ |((eval (a:ℤ) Q + eval (-(a:ℤ)) Q - 4*eval 0 Q : ℤ) : ℝ)| := by
  have plus := weighted_root P Q (X^n * (X - C (-(a:ℤ)))^(n+1)) b a N n hn hQ
    (by rw [hP,mul_pow]; ring)
  have minus := weighted_root P Q (X^n * (X - C (a:ℤ))^(n+1)) b (-(a:ℤ)) N n hn hQ
    (by rw [hP,mul_pow]; ring)
  have zero := weighted_mod P Q b 0 N n hn hQ (by
    intro i hi
    rw [taylor_zero,hP,coeff_X_pow_mul',if_neg (not_le.mpr hi)])
  rw [taylor_zero,hP,coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero] at zero
  simp only [eval_pow,eval_mul,eval_sub,eval_X,eval_C,zero_sub,neg_neg] at zero
  have comb := (plus.add minus).sub (zero.mul_left 4)
  rw [zero_add,show 0 - 4 * ((b:ℤ)^n * (n.factorial * (-(a:ℤ)*a)^(n+1))) =
    n.factorial * (-(4:ℤ)*(b:ℤ)^n * (-(a:ℤ)*a)^(n+1)) by ring] at comb
  apply mod_lower comb
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_natCast]
  change ¬ n+1 ∣ 4*b^n*(a*a)^(n+1)
  intro hd
  have bad : n+1 ∣ 4*a*b := by
    rcases hp.dvd_mul.mp hd with l | r
    · rcases hp.dvd_mul.mp l with j|k
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left j _) _
      exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow k) _
    have j := hp.dvd_of_dvd_pow r
    have k : n+1 ∣ a := (hp.dvd_mul.mp j).elim id id
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right k _) _
  exact (Nat.not_dvd_of_pos_of_lt (by positivity) lt) bad

/-
Since b Q′ = Q - P, the derivative of exp((t-x)/b)*Q(x) only involves P. The mean value
theorem then bounds both endpoint errors. Their sum has absolute value less than n! for
large n.
-/
lemma hermite_deriv (P Q : ℤ[X]) (b : ℕ) (hb : 0 < b)
    (h : C (b:ℤ)*derivative Q = Q-P) (t x : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((t-s)/b) * aeval s Q)
      (-(exp ((t-x)/b)*aeval x P)/(b:ℝ)) x := by
  have hq := congrArg (aeval x) h
  simp at hq
  have e := ((((hasDerivAt_id' x).const_sub t).div_const (b:ℝ)).exp).mul (Q.hasDerivAt_aeval x)
  convert e using 1 <;> try rfl
  have : 0 < (b:ℝ) := by exact_mod_cast hb
  field_simp
  linarith only [hq]

lemma hermite_size (P : ℤ[X]) (a n : ℕ)
    (hP : P = X^n * ((X - C (a:ℤ))*(X - C (-(a:ℤ))))^(n+1)) (x : ℝ)
    (hx : x ∈ Set.Icc (-(a:ℝ)) (a:ℝ)) :
    |aeval x P| ≤ (a:ℝ)^n * ((2*(a:ℝ))*(2*(a:ℝ)))^(n+1) := by
  obtain ⟨l,u⟩ := hx
  have f : |x| ≤ (a:ℝ) := abs_le.mpr ⟨l,u⟩
  have g : |x-(a:ℝ)| ≤ 2*(a:ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  have k : |x- -(a:ℝ)| ≤ 2*(a:ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hP]
  simp only [map_mul,map_sub,map_pow,aeval_X,aeval_C,abs_mul,abs_pow]
  simp only [map_neg,map_natCast]
  gcongr

lemma hermite_endpoint (P Q : ℤ[X]) (a b n : ℕ) (hb : 0 < b)
    (hP : P = X^n * ((X - C (a:ℤ))*(X - C (-(a:ℤ))))^(n+1))
    (h : C (b:ℤ)*derivative Q = Q-P)
    (t : ℤ) (ht : |(t:ℝ)| ≤ (a:ℝ)) :
    |((eval t Q:ℤ):ℝ) - exp ((t:ℝ)/b)*((eval (0:ℤ) Q:ℤ):ℝ)| ≤
      exp (2*(a:ℝ)/b)*((a:ℝ)^n*((2*(a:ℝ))*(2*(a:ℝ)))^(n+1))/b*a := by
  let s := Set.Icc (-(a:ℝ)) (a:ℝ)
  let F := fun x : ℝ => exp (((t:ℝ)-x)/b)*aeval x Q
  let G := fun x : ℝ => -(exp (((t:ℝ)-x)/b)*aeval x P)/(b:ℝ)
  let D := exp (2*(a:ℝ)/b)*((a:ℝ)^n*((2*(a:ℝ))*(2*(a:ℝ)))^(n+1))/b
  have f' : ∀ x ∈ s, HasDerivWithinAt F (G x) s x :=
    fun x _ => (hermite_deriv P Q b hb h t x).hasDerivWithinAt
  have v : ∀ x ∈ s, ‖G x‖ ≤ D := by
    intro x hx
    have e : (t:ℝ)-x ≤ 2*(a:ℝ) := by linarith [(abs_le.mp ht).2,hx.1]
    have u := hermite_size P a n hP x hx
    unfold G D
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_pos (exp_pos _),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)]
    gcongr
  have z : (0:ℝ) ∈ s := ⟨by simp,by simp⟩
  have i : (t:ℝ) ∈ s := abs_le.mp ht
  have e := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le f' v z i
  have ev (m : ℤ) : aeval (m:ℝ) Q = ((eval m Q:ℤ):ℝ) := by
    rw [aeval_def]
    exact eval₂_at_apply (Int.castRingHom ℝ) m
  have ev0 := ev 0
  rw [Int.cast_zero] at ev0
  unfold F at e
  rw [Real.norm_eq_abs,Real.norm_eq_abs,ev,ev0,sub_self,zero_div,exp_zero,
    one_mul,sub_zero] at e
  exact e.trans (mul_le_mul_of_nonneg_left ht (by unfold D; positivity))

lemma hermite_small (a b : ℕ) :
    ∃ n : ℕ, (n+1).Prime ∧ 4*a*b < n+1 ∧
      2*(exp (2*(a:ℝ)/b)*((a:ℝ)^n*((2*(a:ℝ))*(2*(a:ℝ)))^(n+1))/b*a) <
        (n.factorial:ℝ) := by
  let U := (2*(a:ℝ))*(2*(a:ℝ))
  let V := 2 * exp (2*(a:ℝ)/b) * U / b * a
  have h := ((Real.summable_pow_div_factorial ((a:ℝ)*U)).tendsto_atTop_zero).const_mul V
  rw [mul_zero] at h
  obtain ⟨N,t⟩ := eventually_atTop.mp (h.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (4*a*b+N+1)
  obtain _|n := p
  · omega
  refine ⟨n,pr,by omega,?_⟩
  have o := t n (by omega)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,mul_pow] at o
  unfold V U at o
  rw [pow_succ _ n]
  convert o using 1 <;> first | rfl | ring

lemma exp_trace_ne_four (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    exp ((a:ℝ)/b) + exp (-((a:ℝ)/b)) ≠ 4 := by
  intro hx
  obtain ⟨n,pr,hp,hs⟩ := hermite_small a b
  let P : ℤ[X] := X^n * ((X - C (a:ℤ))*(X - C (-(a:ℤ))))^(n+1)
  let N := P.natDegree + n
  let Q := ∑ i ∈ Finset.range (N+1), C ((b:ℤ)^i) * (⇑derivative)^[i] P
  have idy := weighted_poly P Q b N (by unfold N; omega) rfl
  have low := hermite_lower P Q a b N n (by unfold N; omega) ha hb pr hp rfl rfl
  have pa := hermite_endpoint P Q a b n hb rfl idy a (by simp)
  have ma := hermite_endpoint P Q a b n hb rfl idy (-(a:ℤ)) (by simp)
  push_cast at low pa ma
  rw [neg_div] at ma
  have h := (abs_add_le
    (((eval (a:ℤ) Q:ℤ):ℝ) - exp ((a:ℝ)/b)*((eval 0 Q:ℤ):ℝ))
    (((eval (-(a:ℤ)) Q:ℤ):ℝ) - exp (-((a:ℝ)/b))*((eval 0 Q:ℤ):ℝ))).trans (add_le_add pa ma)
  rw [sub_add_sub_comm,← add_mul,hx] at h
  linarith only [low,h,hs]

lemma z_irrational : Irrational (log (2+√3)/2) := by
  rintro ⟨r,hr⟩
  have v : 1 < 2+√(3:ℝ) := by linarith [sqrt_nonneg (3:ℝ)]
  have p : 0 < (r:ℝ) := by rw [hr]; exact half_pos (log_pos v)
  have np := Rat.num_pos.mpr (Rat.cast_pos.mp p)
  have rp : 0 < 2*r.num.toNat := by omega
  have eq : ((2*r.num.toNat:ℕ):ℝ)/r.den = log (2+√3) := by
    rw [Rat.cast_def] at hr
    rw [Nat.cast_mul,Nat.cast_ofNat,← Int.cast_natCast,Int.toNat_of_nonneg np.le,
      mul_div_assoc,hr]
    ring
  apply exp_trace_ne_four _ _ rp r.den_pos
  rw [eq,exp_neg,exp_log (by positivity)]
  have f : 0 < 2+√(3:ℝ) := by positivity
  rw [← one_div,← eq_sub_iff_add_eq']
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma next_pos (j : ℕ) (x : ℝ) (hx : Irrational x) :
    0 < (fun v : ℝ => (Int.fract v)⁻¹)^[j+1] x := by
  induction j generalizing x with
  | zero => exact inv_pos.mpr (Int.fract_pos.mpr (hx.ne_int _))
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (hx.sub_intCast ⌊x⌋).inv

/-
Continued fractions. Track an affine weight A+B*x under reciprocal steps. This keeps the
denominator factors in the error bound without needing a recurrence for the numerator.
-/
lemma shift_denom (n : ℤ) (s : ℚ) (hs : 0 < s) :
    (s:ℝ)*s.den ≤ (((n:ℚ) + s⁻¹).den : ℝ) := by
  let r := (n:ℚ)+s⁻¹
  have dvd : s⁻¹.den ∣ r.den := by
    have h := Rat.den_dvd (r.num - n*r.den) (r.den:ℤ)
    rw [Rat.divInt_eq_div] at h
    push_cast at h
    have hp : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    rw [sub_div,mul_div_cancel_right₀ _ hp,Rat.num_div_den,
      show r - (n:ℚ) = s⁻¹ by unfold r; ring] at h
    exact Int.natCast_dvd_natCast.mp h
  have h := Nat.le_of_dvd r.den_pos dvd
  rw [Rat.den_inv_of_ne_zero hs.ne'] at h
  have hp : (s.den:ℝ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
  rw [Rat.cast_def,div_mul_cancel₀ _ hp]
  have hv : s.num ≤ (r.den:ℤ) := by
    omega
  exact_mod_cast hv

lemma conv_pos {x : ℝ} (hx : 1 ≤ x) (j : ℕ) : 0 < x.convergent j := by
  have pos (u : ℝ) (hu : 1 ≤ u) : 0 < (⌊u⌋:ℚ) := by
    have hf : 1 ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa using hu)
    exact_mod_cast (by omega : 0 < ⌊u⌋)
  induction j generalizing x with
  | zero => rw [Real.convergent_zero]; exact pos x hx
  | succ j ih =>
    rw [Real.convergent_succ]
    have hi : 0 ≤ ((Int.fract x)⁻¹.convergent j) := by
      rcases (Int.fract_nonneg x).eq_or_lt with e | p
      · rw [← e,inv_zero]
        clear ih
        induction j with
        | zero => simp
        | succ j _ => simp [Real.convergent_succ]
      exact (ih ((one_lt_inv₀ p).mpr (Int.fract_lt_one _)).le).le
    exact add_pos_of_pos_of_nonneg (pos x hx) (inv_nonneg.mpr hi)

lemma lift_error {n y s A B t e d : ℝ} (yp : 0 < y) (sp : 0 < s)
    (tp : 0 < t) (ep : 0 < e) (bp : 0 ≤ B) (np : 0 ≤ A+B*n)
    (de : s*e ≤ d)
    (h : B+(A+B*n)*y ≤ (B+(A+B*n)*s)*(t+1)*e^2*|y-s|) :
    A+B*(n+y⁻¹) ≤ (A+B*(n+s⁻¹))*(t+1)*d^2*|(n+y⁻¹)-(n+s⁻¹)| := by
  have hs : 0 ≤ A+B*(n+s⁻¹) := by
    linarith only [np,mul_nonneg bp (inv_pos.mpr sp).le]
  calc
    _ ≤ (A+B*(n+s⁻¹))*(t+1)*(s*e)^2*|(n+y⁻¹)-(n+s⁻¹)| := by
      rw [show (n+y⁻¹)-(n+s⁻¹) = -(y-s)/(y*s) by field_simp; ring,
        abs_div,abs_neg,abs_of_pos (mul_pos yp sp)]
      field_simp
      linarith only [h]
    _ ≤ _ := by gcongr

lemma cf_lower (j : ℕ) (x A B : ℝ)
    (bp : 0 ≤ B) (np : B ≤ A+B*⌊x⌋)
    (tp : 0 < (fun v : ℝ => (Int.fract v)⁻¹)^[j+1] x) :
    let r := x.convergent j
    let t := (fun v : ℝ => (Int.fract v)⁻¹)^[j+1] x
    A+B*x ≤ (A+B*(r:ℝ))*(t+1)*(r.den:ℝ)^2*|x-r| := by
  induction j generalizing x A B with
  | zero =>
    simp only [Real.convergent_zero,Rat.den_intCast,Rat.cast_intCast,Nat.cast_one,
      one_pow,mul_one,Nat.zero_add,Function.iterate_one] at tp ⊢
    have fp := inv_pos.mp tp
    rw [show x - (⌊x⌋:ℝ) = Int.fract x by rfl,abs_of_pos fp, mul_assoc,
      add_mul (Int.fract x)⁻¹,inv_mul_cancel₀ fp.ne',one_mul]
    linarith only [mul_le_mul_of_nonneg_right np fp.le,
      congrArg (fun z : ℝ => B*z) (Int.floor_add_fract x)]
  | succ j ih =>
    let y := (Int.fract x)⁻¹
    let T := fun v : ℝ => (Int.fract v)⁻¹
    change 0 < T^[j+1+1] x at tp
    rw [Function.iterate_succ_apply] at tp
    have fp : 0 < Int.fract x := by
      by_contra! h
      have hy : T x = 0 := by simp [T,le_antisymm h (Int.fract_nonneg _)]
      rw [hy,Function.iterate_fixed (show T 0 = 0 by simp [T])] at tp
      exact (lt_irrefl _) tp
    have yp : 1 < y := (one_lt_inv₀ fp).mpr (Int.fract_lt_one _)
    have nl : (1:ℝ) ≤ ⌊y⌋ := by
      exact_mod_cast (show (1:ℤ) ≤ ⌊y⌋ from Int.le_floor.mpr (by simpa using yp.le))
    have ap := bp.trans np
    have aux : A+B*⌊x⌋ ≤ B + (A+B*⌊x⌋)*⌊y⌋ := by
      linarith only [bp,mul_le_mul_of_nonneg_left nl ap]
    have hi := ih y B (A+B*⌊x⌋) ap aux tp
    have sp := conv_pos yp.le j
    have ep : 0 < ((y.convergent j).den:ℝ) := by exact_mod_cast (y.convergent j).den_pos
    have g := lift_error (n := ⌊x⌋) (A := A) (B := B) (by linarith : 0 < y)
      (Rat.cast_pos.mpr sp) tp ep bp ap (shift_denom ⌊x⌋ _ sp) hi
    have hy : ↑⌊x⌋ + y⁻¹ = x := by
      unfold y
      rw [inv_inv,Int.floor_add_fract]
    rw [hy] at g
    dsimp only
    rw [Real.convergent_succ,Rat.cast_add,Rat.cast_intCast,Rat.cast_inv,
      Function.iterate_succ_apply _ (j+1)]
    exact g

lemma next_quotient {j q : ℕ} {x : ℝ}
    (hl : (x.convergent j : ℝ) ≤ x)
    (tp : 0 < (fun v : ℝ => (Int.fract v)⁻¹)^[j+1] x)
    (hu : 9*(q:ℝ)^2*(x-x.convergent j) < 2) :
    9*(q:ℝ)^2 < 2*((fun v : ℝ => (Int.fract v)⁻¹)^[j+1] x + 1) *
      ((x.convergent j).den:ℝ)^2 := by
  have hh := cf_lower j x 1 0 (by norm_num) (by simp) tp
  simp only [zero_mul,add_zero,one_mul,abs_of_nonneg (sub_nonneg.mpr hl)] at hh
  have dpos := (x.convergent j).den_pos
  have dp : 0 < ((x.convergent j).den:ℝ) := by exact_mod_cast dpos
  have vp : 0 < ((fun v : ℝ => (Int.fract v)⁻¹)^[j+1] x + 1) *
      ((x.convergent j).den:ℝ)^2 := by positivity
  linarith only [mul_lt_mul_of_pos_right hu vp,
    mul_le_mul_of_nonneg_left hh (sq_nonneg (q:ℝ))]

lemma cf_side (j : ℕ) (x : ℝ) (irr : Irrational x) :
    (x.convergent j : ℝ) ≤ x ↔ Even j := by
  induction j generalizing x with
  | zero =>
    simp only [Real.convergent_zero,Rat.cast_intCast]
    exact iff_of_true (Int.floor_le _) ⟨0,rfl⟩
  | succ j ih =>
    let y := (Int.fract x)⁻¹
    have yp : 1 < y := (one_lt_inv₀ (Int.fract_pos.mpr (irr.ne_int _))).mpr (Int.fract_lt_one _)
    have iy : Irrational y := (irr.sub_intCast ⌊x⌋).inv
    have se : 0 < (y.convergent j:ℝ) := Rat.cast_pos.mpr (conv_pos yp.le j)
    have ord : (y.convergent j:ℝ)⁻¹ ≤ Int.fract x ↔ ¬Even j := by
      rw [← ih y iy,not_le]
      have eq : Int.fract x = y⁻¹ := by unfold y; rw [inv_inv]
      rw [eq,inv_le_inv₀ se (by linarith : 0 < y)]
      exact ⟨fun h => h.lt_of_ne (iy.ne_rat _), fun h => h.le⟩
    rw [Real.convergent_succ,Rat.cast_add,Rat.cast_intCast,Rat.cast_inv,
      add_comm,← le_sub_iff_add_le, Nat.even_add_one]
    exact ord

lemma large_digit {b d s : ℕ} {t : ℝ} (hd : 0 < d)
    (hs : d*s ≤ b^2) (ht : 9*((b^2:ℕ):ℝ)^2 < 2*(t+1)*(d:ℝ)^2) :
    9*s^2 < 2*(⌊t⌋₊ + 2) := by
  have kd : (d:ℝ)*s ≤ ((b^2:ℕ):ℝ) := by exact_mod_cast hs
  have dn : 0 < (d:ℝ)^2 := by positivity
  have sq : ((d:ℝ)*s)^2 ≤ ((b^2:ℕ):ℝ)^2 := by gcongr
  have lim : 9*(s:ℝ)^2 < 2*(t+1) := by
    apply lt_of_mul_lt_mul_right _ dn.le
    linarith only [ht,sq]
  have e : 9*(s:ℝ)^2 < 2*((⌊t⌋₊:ℝ)+2) := by linarith [Nat.lt_floor_add_one t]
  exact_mod_cast e

/-
Any failure requires a large digit right after an even convergent with an unusually small
squarefree part. This implication needs only the upper side of the narrow band.
-/
lemma obstruction (b m : ℕ) (hb : 3 ≤ b) (odd : Odd b)
    (hm : (m:ℝ) ≤ log (2+√3)/2 * ((b^2:ℕ):ℝ))
    (hc : ∃ j : ℕ, (m:ℚ)/(b^2:ℕ) = (log (2+√3)/2).convergent j)
    (bad : ¬ ((((b^2:ℕ):ℝ)+1)/(((b^2:ℕ):ℝ)-1))^m ≤ 2 + √3) :
    let z := log (2+√3)/2
    ∃ j s u : ℕ, Even j ∧ Odd (z.convergent j).den ∧ 10^29 < (z.convergent j).den ∧
      Squarefree s ∧ (z.convergent j).den = s*u^2 ∧
      9*s^2 < 2*(⌊(fun v : ℝ => (Int.fract v)⁻¹)^[j+1] z⌋₊ + 2) := by
  let z := log (2+√3)/2
  obtain ⟨j,hj⟩ := hc
  have hj' : (m:ℝ)/((b^2:ℕ):ℝ) = (z.convergent j:ℝ) := by
    have eq := congrArg (fun r : ℚ => (r:ℝ)) hj
    simpa [z] using eq
  have hq : 9 ≤ ((b^2:ℕ):ℝ) := by exact_mod_cast (show 9 ≤ b^2 by nlinarith)
  have hle : (z.convergent j:ℝ) ≤ z := by
    rw [← hj']
    exact (div_le_iff₀ (by linarith)).mpr hm
  have he : Even j := (cf_side j z z_irrational).mp hle
  have dvd : (z.convergent j).den ∣ b^2 := odd_den (by simpa [z] using hj)
  have od := (odd.pow (n:=2)).of_dvd_nat dvd
  have hi : 10^29 < (z.convergent j).den := by
    by_contra! h
    apply bad
    apply small_den hb odd hm
    rwa [hj]
  have hu : 9*((b^2:ℕ):ℝ)^2*(z-z.convergent j) < 2 := by
    by_contra! h
    rw [← hj'] at h
    exact bad (from_error m hq h)
  have dig := next_quotient hle (next_pos j z z_irrational) hu
  obtain ⟨s,u,sf,_,de,minimal⟩ := minimal_multiple _ (z.convergent j).den_pos
  have bound : (z.convergent j).den*s ≤ b^2 := by
    have le : s*u ≤ b := Nat.le_of_dvd (by omega) ((minimal b).mp dvd)
    rw [de,show s*u^2*s=(s*u)^2 by ring]
    gcongr
  exact ⟨j,s,u,he,od,hi,sf,de,large_digit (z.convergent j).den_pos bound dig⟩

theorem main : H1 → H2 → OMA.R_oeis_a401168_R1_H2_R2.H2 := by
  intro h₁ h₂ b m hb ho _ _ hm _ hc
  by_contra bad
  obtain ⟨j,s,u,e,o,hi,sf,de,lt⟩ := obstruction b m hb ho hm hc bad
  have upper := h₁ j e o hi
  have lower := h₂ j e o hi s u sf de
  have le : 9*(j+1)^2 ≤ 9*s^2 := by gcongr; omega
  exact lt.not_ge (upper.trans le)

end OMA.R_oeis_a401168_R1_H2_R2_H2_R1
