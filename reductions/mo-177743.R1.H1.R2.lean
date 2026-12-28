import OMAReductions.R_mo_177743_R1

-- Reduction mo-177743.R1.H1.R2 of step mo-177743.R1.H1
-- Credit: @MonMothma1ABY

/-!
The two unconditional cases are proved here in interpolation_bound and
curve_bound. The remaining statement H3 asks for a curve containing the
pairs of integers in a fixed system of simultaneous divisibility conditions.

The polynomial construction starts from zeb's multiplicity argument at
https://mathoverflow.net/questions/177743 . We use common_shift,
bounded_lcm_loss and polynomial_height from the parent by i-qedaudit.
Felipe Voloch pointed to Silverman's Theorem 2 at
https://arxiv.org/abs/math/0407415 . This motivates using positive
coordinates and two products of consecutive integers. The argument below
does not assume a height theorem.

Translate a polynomial to each center. Setting its coefficients of degrees
below m to zero gives m(m+1)/2 linear conditions over the integers. Different
orders can be used simultaneously. Marking each point in turn gives the
three exponents 12/5, 21/8 and 48/17. Another construction covers the
centers by curves. For example, four lines through the six vertices of a
complete quadrilateral count each vertex twice, giving exponent two.

If the bound fails, use one of four orientations and an integral shear to
order both projections in the same way. After a translation all offsets
are positive. Choose an integer L large compared with the number of
centers divided by ε. A finite partition by local sizes gives fixed
positive weights w with sum greater than 2L. At the retained centers the
L-th power of the local gcd lies between powers w+1 and w+2 of the height.
Interpolation gives a bound on the sum of squares of w+1. Removing shared
factors at a cost bounded solely in terms of the centers leaves pairwise
coprime divisors. Their product exceeds the square of the height and
divides the two interval products in H3.
-/

open Finset MvPolynomial
open OMA.MultipointGCD

namespace OMA.R_mo_177743_R1_H1_R2

/-- The square root threshold for all configurations, with the sharper
endpoints from the asymmetric construction for six through eight centers. -/
def H1 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (e : ℝ), 0 < e →
    ((S.card:ℝ) < e^2 ∨ (S.card = 6 ∧ 12/5 ≤ e) ∨
      (S.card = 7 ∧ 21/8 ≤ e) ∨ (S.card = 8 ∧ 48/17 ≤ e)) →
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, eval ![x,y] h ≠ 0 →
      ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℝ) ≤
        c*((max |x| |y| : ℤ) : ℝ)^e

/-- A family of curves meeting every center at least r times. -/
def H2 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (e : ℝ) (k r : ℕ) (F : Fin k → MvPolynomial (Fin 2) ℤ),
    (∀ i, F i ≠ 0) → 0 < r →
    (∀ s ∈ S, r ≤ ∑ i, if eval ![s.1,s.2] (F i) = 0 then 1 else (0:ℕ)) →
    ((∑ i, (F i).totalDegree : ℕ) : ℝ) ≤ e*r →
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, eval ![x,y] h ≠ 0 →
      ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℝ) ≤
        c*((max |x| |y| : ℤ) : ℝ)^e


/-- The remaining case consists of ordered offsets with fixed integer
exponents. The same coprime divisors have to occur in both intervals. -/
def H3 : Prop :=
  ∀ (T : Finset (ℤ × ℤ)) (L : ℕ) (w : ℤ × ℤ → ℕ), 6 ≤ T.card → 0 < L →
    (∀ s ∈ T, 0 < s.1 ∧ 0 < s.2) →
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      (s.1 < t.1 ∧ s.2 < t.2) ∨ (t.1 < s.1 ∧ t.2 < s.2)) →
    (∀ s ∈ T, 0 < w s ∧ 2*(w s+1) < L) →
    2*L < ∑ s ∈ T, w s →
    (∑ s ∈ T, (w s+1)^2) ≤ L^2 →
    (∀ a b j : ℕ, a*(a+1) + (T.card-1)*(b*(b+1)) < (j+1)*(j+2) →
      (∑ s ∈ T, (w s+1)) * (a+(T.card-1)*b) ≤ L * (T.card*j)) →
    (∀ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 →
      (∑ s ∈ T with eval ![s.1,s.2] P = 0, (w s+1)) ≤ L * P.totalDegree) →
    ∃ n : ℤ, 1 ≤ n ∧ (∀ s ∈ T, s.1 ≤ n ∧ s.2 ≤ n) ∧
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧
    ∀ u v : ℤ, n < u → u < v → v < 2*u → ∀ d : ℤ × ℤ → ℕ,
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Nat.Coprime (d s) (d t)) →
    v.natAbs^2 < ∏ s ∈ T, d s →
    (∏ s ∈ T, d s) ∣ Nat.gcd (∏ i ∈ Finset.Icc 1 n, (u-i).natAbs)
      (∏ i ∈ Finset.Icc 1 n, (v-i).natAbs) →
    (∀ s ∈ T, let g := Int.gcd (u-s.1) (v-s.2)
      d s ∣ g ∧ v.natAbs ^ w s < d s ^ L ∧
      v.natAbs ^ (w s+1) ≤ g ^ L ∧ g ^ L < v.natAbs ^ (w s+2) ∧
      g^2 < (u-s.1).natAbs ∧ g^2 < (v-s.2).natAbs) →
    eval ![u,v] h = 0

/- A degree and multiplicity certificate and the two unconditional bounds. -/
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4000 in
lemma certificates : H1 ∧ H2 ∧
    ∀ (S : Finset (ℤ × ℤ)) (m : ℤ × ℤ → ℕ) (d : ℕ),
      ((∑ s ∈ S, m s * (m s+1)) < (d+1)*(d+2) ∨
        ((∀ s ∈ S, m s = 1) ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ s ∈ S, eval ![s.1,s.2] P = 0)) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ ∃ B : ℕ, 0 < B ∧
        ∀ z : ℤ × ℤ, 1 ≤ max z.1.natAbs z.2.natAbs → eval ![z.1,z.2] P ≠ 0 →
          (∏ s ∈ S, Int.gcd (z.1-s.1) (z.2-s.2) ^ m s) ≤ B * (max z.1.natAbs z.2.natAbs)^d := by
  classical
  let Tri (n : ℕ) := Σ i : Fin n, Fin (i.val+1)

  have size_tri (n : ℕ) : 2*Fintype.card (Tri n) = n*(n+1) := by
    simp only [Tri, Fintype.card_sigma, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i+1) n, sum_add_distrib]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    have h := sum_range_id_mul_two n
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at h
      nlinarith

  let idx {n : ℕ} (i : Tri n) : (Fin 2 →₀ ℕ) :=
    Finsupp.equivFunOnFinite.symm ![i.2.val, i.1.val - i.2.val]

  have idx_fst {n : ℕ} (i : Tri n) : idx i 0 = i.2.val := by simp [idx]

  have idx_sum {n : ℕ} (i : Tri n) : idx i 0 + idx i 1 = i.1.val := by
    simp [idx]
    omega

  have idx_inj {n : ℕ} : Function.Injective (@idx n) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    have hh := idx_sum (n:=n) ⟨i, a⟩
    rw [e, idx_sum] at hh
    have ij : i = j := Fin.ext hh.symm
    subst j
    have ab := congrArg (fun t : (Fin 2 →₀ ℕ) => t 0) e
    simp only [idx_fst] at ab
    have : a = b := Fin.ext ab
    subst b
    rfl

  have idx_covers {n : ℕ} {t : (Fin 2 →₀ ℕ)} (h : t 0 + t 1 < n) : ∃ i : Tri n, idx i = t := by
    refine ⟨⟨⟨_, h⟩, ⟨t 0, by simp⟩⟩, ?_⟩
    ext i
    fin_cases i <;> simp [idx]

  let form (n : ℕ) : (Tri n → ℤ) →ₗ[ℤ] (MvPolynomial (Fin 2) ℤ) :=
    ∑ i : Tri n, (monomial (R:=ℤ) (idx i)).comp (LinearMap.proj i)

  have form_app {n : ℕ} (q : Tri n → ℤ) :
      form n q = ∑ i : Tri n, monomial (idx i) (q i) := by
    simp [form, LinearMap.sum_apply]

  have form_ne {n : ℕ} (q : Tri n → ℤ) (hq : q ≠ 0) : form n q ≠ 0 := by
    intro h
    apply hq
    funext i
    have hi := congrArg (coeff (idx i)) h
    rw [form_app, coeff_sum, Finset.sum_eq_single i] at hi
    · simpa [coeff_monomial] using hi
    · intro j _ e
      simp [coeff_monomial, idx_inj.ne e]
    · simp

  have form_deg {d : ℕ} (q : Tri (d+1) → ℤ) : (form (d+1) q).totalDegree ≤ d := by
    rw [form_app]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    exact (idx_sum i).le.trans (Nat.le_of_lt_succ i.1.isLt)

  let shift (s : (ℤ × ℤ)) : (MvPolynomial (Fin 2) ℤ) →ₐ[ℤ] (MvPolynomial (Fin 2) ℤ) :=
    aeval ![X 0 + C s.1, X 1 + C s.2]

  have eval_shift (s : (ℤ × ℤ)) (x y : ℤ) (P : (MvPolynomial (Fin 2) ℤ)) :
      eval ![x,y] (shift s P) = eval ![x+s.1,y+s.2] P := by
    have eq : (eval ![x,y]).comp (shift s).toRingHom = eval ![x+s.1,y+s.2] := by
      apply MvPolynomial.ringHom_ext
      · intro z
        simp [shift]
      · intro i
        fin_cases i <;> simp [shift]
    exact DFunLike.congr_fun eq P

  let Vanishes (P : (MvPolynomial (Fin 2) ℤ)) (s : (ℤ × ℤ)) (m : ℕ) : Prop :=
    ∀ i : Tri m, coeff (idx i) (shift s P) = 0

  let Tests (S : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) → ℕ) := Σ s : S, Tri (m s.val)

  have size_tests (S : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) → ℕ) :
      2 * Fintype.card (Tests S m) = ∑ s ∈ S, m s * (m s+1) := by
    unfold Tests
    rw [Fintype.card_sigma, Finset.mul_sum]
    simp only [size_tri]
    exact Finset.sum_attach S (fun s => m s * (m s+1))

  have interpolate (S : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) → ℕ) (d : ℕ)
      (h : ∑ s ∈ S, m s * (m s + 1) < (d+1)*(d+2)) :
      ∃ P : (MvPolynomial (Fin 2) ℤ), P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ s ∈ S, Vanishes P s (m s) := by
    classical
    let L : (Tri (d+1) → ℤ) →ₗ[ℤ] (Tests S m → ℤ) :=
      LinearMap.pi fun i => ((lcoeff ℤ (idx i.2)).comp (shift i.1.val).toLinearMap).comp (form (d+1))
    have nk : ¬ ∀ q, L q = 0 → q = 0 := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective
        (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hinj))
      rw [Module.finrank_pi, Module.finrank_pi] at hle
      rw [← size_tests, show (d+1)*(d+2) = 2 * Fintype.card (Tri (d+1)) from (size_tri _).symm] at h
      omega
    push Not at nk
    obtain ⟨q, hq, hne⟩ := nk
    refine ⟨_, form_ne q hne, form_deg q, ?_⟩
    intro s hs i
    exact congrFun hq ⟨⟨s, hs⟩, i⟩

  let localG (z s : (ℤ × ℤ)) := Int.gcd (z.1-s.1) (z.2-s.2)
  let ht (z : (ℤ × ℤ)) := max z.1.natAbs z.2.natAbs

  have jet_dvd {P : (MvPolynomial (Fin 2) ℤ)} {s : (ℤ × ℤ)} {m : ℕ} (v : Vanishes P s m) (z : (ℤ × ℤ)) :
      localG z s ^ m ∣ (eval ![z.1,z.2] P).natAbs := by
    have e : eval ![z.1-s.1,z.2-s.2] (shift s P) = eval ![z.1,z.2] P := by
      simp only [eval_shift, sub_add_cancel]
    rw [← e]
    apply Int.natCast_dvd.mp
    rw [Nat.cast_pow, eval_eq']
    apply Finset.dvd_sum
    intro t ht'
    have hm : m ≤ t 0 + t 1 := by
      by_contra! h
      obtain ⟨i, rfl⟩ := idx_covers h
      exact (mem_support_iff.mp ht') (v i)
    apply dvd_mul_of_dvd_right
    rw [Fin.prod_univ_two]
    apply (pow_dvd_pow (localG z s : ℤ) hm).trans
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (Int.gcd_dvd_left ..) _)
      (pow_dvd_pow_of_dvd (Int.gcd_dvd_right ..) _)

  let weightProd (S : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) → ℕ) (z : (ℤ × ℤ)) :=
    ∏ s ∈ S, localG z s ^ m s

  let valAt (P : (MvPolynomial (Fin 2) ℤ)) (z : (ℤ × ℤ)) := eval ![z.1,z.2] P

  have height_eq (z : (ℤ × ℤ)) : (ht z : ℤ) = max |z.1| |z.2| := by
    simp [ht]

  have height_bound (P : (MvPolynomial (Fin 2) ℤ)) (d : ℕ) (hd : P.totalDegree ≤ d) :
      ∃ B : ℕ, 0 < B ∧ ∀ z : (ℤ × ℤ), 1 ≤ ht z → (valAt P z).natAbs ≤ B * ht z ^ d := by
    let T := ∑ m ∈ P.support, |P.coeff m|
    refine ⟨T.natAbs + 1, Nat.succ_pos _, ?_⟩
    intro z hz
    have hz' : 1 ≤ max |z.1| |z.2| := by rw [← height_eq]; exact_mod_cast hz
    have h := polynomial_height P z.1 z.2 hz'
    have hsum : T ≤ ((T.natAbs + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Int.natCast_natAbs]
      exact (le_abs_self _).trans (by omega)
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul, Nat.cast_pow, height_eq, Int.natCast_natAbs]
    exact h.trans (mul_le_mul hsum (pow_le_pow_right₀ hz' hd)
      (pow_nonneg (by omega) _) (Nat.cast_nonneg _))

  have simultaneous (S : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) → ℕ) (P : (MvPolynomial (Fin 2) ℤ))
      (hv : ∀ s ∈ S, Vanishes P s (m s)) :
      ∃ B : ℕ, 0 < B ∧ ∀ z : (ℤ × ℤ), weightProd S m z ∣ B * (valAt P z).natAbs := by
    let D (s t : (ℤ × ℤ)) := (localG s t ^ m t) ^ m s
    have hD (s t : (ℤ × ℤ)) (hne : s ≠ t) : 0 < D s t := by
      have h : 0 < localG s t := by
        by_contra! hh
        obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hh)
        exact hne (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
      exact pow_pos (pow_pos h _) _
    obtain ⟨B, hB, h⟩ := bounded_lcm_loss S D hD
    refine ⟨B,hB,fun z => h (fun s => localG z s ^ m s) _ (fun s hs => jet_dvd (hv s hs) z) ?_⟩
    intro s _ t _ _
    apply gcd_pow_left_dvd_pow_gcd.trans
    apply pow_dvd_pow_of_dvd
    apply gcd_pow_right_dvd_pow_gcd.trans
    exact pow_dvd_pow_of_dvd (common_shift s t) _

  have weighted_bound (S : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) → ℕ) (P : (MvPolynomial (Fin 2) ℤ)) (d : ℕ)
      (hd : P.totalDegree ≤ d) (hv : ∀ s ∈ S, Vanishes P s (m s)) :
      ∃ B : ℕ, 0 < B ∧ ∀ z : (ℤ × ℤ), 1 ≤ ht z → valAt P z ≠ 0 →
        weightProd S m z ≤ B * ht z ^ d := by
    obtain ⟨B,b,h⟩ := simultaneous S m P hv
    obtain ⟨K,k,hk⟩ := height_bound P d hd
    refine ⟨B*K, Nat.mul_pos b k, ?_⟩
    intro z hz he
    rw [mul_assoc]
    exact (Nat.le_of_dvd (Nat.mul_pos b (Int.natAbs_pos.mpr he)) (h z)).trans
      (Nat.mul_le_mul_left _ (hk z hz))

  have unit_jet (P : (MvPolynomial (Fin 2) ℤ)) (s : (ℤ × ℤ)) (hs : valAt P s = 0) : Vanishes P s 1 := by
    intro i
    have e : idx i = 0 := by
      have hi := idx_sum i
      have hv := i.1.isLt
      ext j
      fin_cases j <;> simp only [Finsupp.zero_apply, Fin.zero_eta, Fin.mk_one] <;> omega
    have he : eval (0 : Fin 2 → ℤ) (shift s P) = 0 := by
      have hz : (0 : Fin 2 → ℤ) = ![0,0] := by funext i; fin_cases i <;> rfl
      rw [hz, eval_shift, zero_add, zero_add]
      exact hs
    rw [e]
    change constantCoeff (shift s P) = 0
    simpa using he

  let totalG (S : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) := ∏ s ∈ S, localG z s

  let GlobalBound (S : Finset (ℤ × ℤ)) (e : ℝ) : Prop :=
    ∃ P : (MvPolynomial (Fin 2) ℤ), P ≠ 0 ∧ ∃ c : ℝ, ∀ z : (ℤ × ℤ), valAt P z ≠ 0 →
      (totalG S z : ℝ) ≤ c * (ht z : ℝ) ^ e

  have power_transfer {S : Finset (ℤ × ℤ)} {P : (MvPolynomial (Fin 2) ℤ)} {e : ℝ} {m d B : ℕ}
      (hp : P ≠ 0) (hm : 0 < m) (hd : (d:ℝ) ≤ e*m) (hb : 0 < B)
      (h : ∀ z : (ℤ × ℤ), 1 ≤ ht z → valAt P z ≠ 0 → totalG S z ^ m ≤ B * ht z ^ d) :
      GlobalBound S e := by
    refine ⟨P*X 0,mul_ne_zero hp (X_ne_zero _),B,?_⟩
    intro z he
    unfold valAt at he
    rw [map_mul,mul_ne_zero_iff,eval_X] at he
    have hx : z.1 ≠ 0 := he.2
    have hn : 1 ≤ ht z := (Int.natAbs_pos.mpr hx).trans_le (le_max_left ..)
    have h1 : 1 ≤ (ht z : ℝ) := by exact_mod_cast hn
    have h2 : 1 ≤ (B:ℝ) := by exact_mod_cast hb
    by_contra! hbad
    have up : (totalG S z : ℝ)^m ≤ (B:ℝ) * (ht z : ℝ)^d := by exact_mod_cast h z hn he.1
    apply up.not_gt
    calc
      _ ≤ (B:ℝ)^m * ((ht z : ℝ)^e)^m := by
        apply mul_le_mul (le_self_pow₀ h2 hm.ne') _ (by positivity) (by positivity)
        rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1 hd
      _ = ((B : ℝ) * (ht z : ℝ)^e)^m := (mul_pow ..).symm
      _ < _ := pow_lt_pow_left₀ hbad (by positivity) hm.ne'

  have dim_real (n : ℕ) (e : ℝ) (he : 0 < e) (hn : (n:ℝ) < e^2) :
      ∃ m d : ℕ, 0 < m ∧ (d:ℝ) ≤ e*m ∧ n*(m*(m+1)) < (d+1)*(d+2) := by
    obtain ⟨m,hm⟩ := exists_nat_gt ((n:ℝ)/(e^2-n))
    have hp : (0:ℝ) < m := lt_of_le_of_lt (div_nonneg (by positivity) (by linarith)) hm
    rw [div_lt_iff₀ (by linarith : 0 < e^2 - n)] at hm
    let d := ⌊e * m⌋₊
    have hd : e*m < (d:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨m,d,by exact_mod_cast hp,Nat.floor_le (by positivity),?_⟩
    have h1 : (n:ℝ)*(m*(m+1:ℝ)) < (e*m)^2 := by
      nlinarith [mul_lt_mul_of_pos_right hm hp]
    have h2 : (e*m)^2 < ((d:ℝ)+1)*((d:ℝ)+2) := by
      have hx := pow_lt_pow_left₀ hd (by positivity) (show (2:ℕ) ≠ 0 by decide)
      nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    exact_mod_cast h1.trans h2

  have sqrt_bound (S : Finset (ℤ × ℤ)) (e : ℝ) (he : 0 < e) (hn : (S.card:ℝ) < e^2) :
      GlobalBound S e := by
    obtain ⟨m,d,hm,hd,h1⟩ := dim_real _ _ he hn
    have h2 : ∑ _s ∈ S, m*(m+1) < (d+1)*(d+2) := by simpa using h1
    obtain ⟨P,hp,hdeg,hv⟩ := interpolate S (fun _ => m) d h2
    obtain ⟨B,hb,hbig⟩ := weighted_bound S (fun _ => m) P d hdeg hv
    apply power_transfer hp hm hd hb
    intro z hz he
    unfold totalG
    rw [← prod_pow]
    exact hbig z hz he

  let onCurve (S : Finset (ℤ × ℤ)) (P : (MvPolynomial (Fin 2) ℤ)) := S.filter fun s => valAt P s = 0

  have simple_curve (S : Finset (ℤ × ℤ)) (P : (MvPolynomial (Fin 2) ℤ)) :
      ∃ B : ℕ, 0 < B ∧ ∀ z : (ℤ × ℤ), 1 ≤ ht z → valAt P z ≠ 0 →
        totalG (onCurve S P) z ≤ B * ht z ^ P.totalDegree := by
    obtain ⟨B,hb,h⟩ := weighted_bound (onCurve S P) (fun _ => 1) P _ le_rfl
      (fun s hs => unit_jet _ _ (mem_filter.mp hs).2)
    exact ⟨B,hb,fun z hz he => by simpa [totalG,weightProd] using h z hz he⟩

  have cover_count {ι : Type} [Fintype ι] (S : Finset (ℤ × ℤ)) (F : ι → (MvPolynomial (Fin 2) ℤ))
      (r : ℕ) (hr : 0 < r)
      (hc : ∀ s ∈ S, r ≤ ∑ i, if valAt (F i) s = 0 then 1 else (0:ℕ)) (z : (ℤ × ℤ)) :
      totalG S z ^ r ≤ ∏ i, totalG (onCurve S (F i)) z := by
    classical
    by_cases hp : totalG S z = 0
    · simp [hp,zero_pow hr.ne']
    have hp' := Finset.prod_ne_zero_iff.mp hp
    unfold totalG onCurve
    simp only [prod_filter]
    rw [← prod_pow,prod_comm]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro s hs
    apply (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (hp' s hs)) (hc s hs)).trans
    rw [← prod_pow_eq_pow_sum]
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    split <;> simp

  have cover_bound {ι : Type} [Fintype ι] (S : Finset (ℤ × ℤ)) (F : ι → (MvPolynomial (Fin 2) ℤ))
      (hf : ∀ i, F i ≠ 0) (r : ℕ) (hr : 0 < r)
      (hc : ∀ s ∈ S, r ≤ ∑ i, if valAt (F i) s = 0 then 1 else (0:ℕ))
      (e : ℝ) (hd : ((∑ i, (F i).totalDegree : ℕ) : ℝ) ≤ e*r) :
      GlobalBound S e := by
    classical
    choose B hb he using fun i => simple_curve S (F i)
    apply power_transfer (prod_ne_zero_iff.mpr (fun i _ => hf i) :
      (∏ i, F i) ≠ 0) hr hd (prod_pos (fun i _ => hb i) : 0 < ∏ i, B i)
    intro z hz hv
    unfold valAt at hv
    rw [map_prod,prod_ne_zero_iff] at hv
    apply (cover_count S F r hr hc z).trans
    rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => he i z hz (hv i hi)

  have sum_mark (S : Finset (ℤ × ℤ)) {s : (ℤ × ℤ)} (hs : s ∈ S) (a b : ℕ) :
      (∑ t ∈ S, if t = s then a else b) = a + (S.card-1)*b := by
    rw [← add_sum_erase S _ hs,if_pos rfl, sum_congr rfl
      (show ∀ t ∈ S.erase s, (if t = s then a else b) = b from
        fun _ h => if_neg (mem_erase.mp h).1)]
    rw [sum_const,card_erase_of_mem hs,smul_eq_mul]

  have stack {ι : Type} [Fintype ι] (S : Finset (ℤ × ℤ)) (m : ι → (ℤ × ℤ) → ℕ)
      (r d : ℕ) (hr : 0 < r) (hm : ∀ s ∈ S, ∑ i, m i s = r)
      (hd : ∀ i, ∑ s ∈ S, m i s * (m i s+1) < (d+1)*(d+2))
      (e : ℝ) (he : ((Fintype.card ι * d : ℕ) : ℝ) ≤ e*r) :
      GlobalBound S e := by
    classical
    choose P hp hdeg hv using fun i => interpolate S (m i) d (hd i)
    choose B hb hbound using fun i => weighted_bound S (m i) (P i) d (hdeg i) (hv i)
    apply power_transfer (prod_ne_zero_iff.mpr (fun i _ => hp i) :
      (∏ i, P i) ≠ 0) hr he (prod_pos (fun i _ => hb i) : 0 < ∏ i, B i)
    intro z hz h
    unfold valAt at h
    rw [map_prod,prod_ne_zero_iff] at h
    have low : totalG S z ^ r = ∏ i, weightProd S (m i) z := by
      unfold totalG weightProd
      rw [← prod_pow,prod_comm]
      exact prod_congr rfl fun s hs => by rw [prod_pow_eq_pow_sum, hm s hs]
    rw [low]
    have up := prod_le_prod (s:=univ) (f:=fun i => weightProd S (m i) z)
      (g:=fun i => B i * ht z ^ d) (fun _ _ => Nat.zero_le _)
      (fun i hi => hbound i z hz (h i hi))
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,sum_const,card_univ,smul_eq_mul] at up
    exact up

  have special (S : Finset (ℤ × ℤ)) (a b d : ℕ)
      (hd : a*(a+1) + (S.card-1)*(b*(b+1)) < (d+1)*(d+2))
      (hr : 0 < a + (S.card-1)*b) (e : ℝ)
      (he : (S.card:ℝ)*d ≤ e*((a + (S.card-1)*b : ℕ) : ℝ)) :
      GlobalBound S e := by
    let m (i : S) (s : (ℤ × ℤ)) := if i.val = s then a else b
    apply stack S m _ d hr
    · intro s hs
      exact (sum_attach S (fun t => if t = s then a else b)).trans (sum_mark S hs a b)
    · intro i
      apply lt_of_eq_of_lt _ hd
      rw [← sum_mark S i.property (a*(a+1)) (b*(b+1))]
      apply sum_congr rfl
      intro s _
      simp only [m,eq_comm (a:=i.val)]
      split <;> rfl
    · simpa only [Fintype.card_coe,Nat.cast_mul] using he

  have six_bound (S : Finset (ℤ × ℤ)) (n : S.card = 6) (e : ℝ) (h : 12/5 ≤ e) : GlobalBound S e := by
    apply special S 0 1 2
    · rw [n]; decide
    · rw [n]; decide
    · rw [n]; norm_num; linarith

  have seven_bound (S : Finset (ℤ × ℤ)) (n : S.card = 7) (e : ℝ) (h : 21/8 ≤ e) : GlobalBound S e := by
    apply special S 2 1 3
    · rw [n]; decide
    · rw [n]; decide
    · rw [n]; norm_num; linarith

  have eight_bound (S : Finset (ℤ × ℤ)) (n : S.card = 8) (e : ℝ) (h : 48/17 ≤ e) : GlobalBound S e := by
    apply special S 3 2 6
    · rw [n]; decide
    · rw [n]; decide
    · rw [n]; norm_num; linarith

  have global_out {S : Finset (ℤ × ℤ)} {e : ℝ} (h : GlobalBound S e) :
      ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, eval ![x,y] h ≠ 0 →
        ((∏ s ∈ S, Int.gcd (x-s.1) (y-s.2) : ℕ) : ℝ) ≤
          c*((max |x| |y| : ℤ) : ℝ)^e := by
    obtain ⟨P,hp,c,h⟩ := h
    refine ⟨P,hp,c,fun x y he => ?_⟩
    have E : ((ht (x,y) : ℕ) : ℝ) = ((max |x| |y| : ℤ) : ℝ) := by
      exact_mod_cast height_eq (x,y)
    rw [← E]
    exact h (x,y) he

  have marked_cases (S : Finset (ℤ × ℤ)) (e : ℝ) (he : 0 < e)
      (h : (S.card:ℝ) < e^2 ∨ (S.card = 6 ∧ 12/5 ≤ e) ∨
          (S.card = 7 ∧ 21/8 ≤ e) ∨ (S.card = 8 ∧ 48/17 ≤ e)) : GlobalBound S e := by
    rcases h with h | ⟨hs,h⟩ | ⟨hs,h⟩ | ⟨hs,h⟩
    · exact sqrt_bound S e he h
    · exact six_bound S hs e h
    · exact seven_bound S hs e h
    · exact eight_bound S hs e h

  refine ⟨?_,?_,?_⟩
  · intro S e he h
    exact global_out (marked_cases S e he h)
  · intro S e k r F hf hr hc hd
    exact global_out (cover_bound S F hf r hr hc e hd)
  · intro S m d h
    have cert : ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        ∀ s ∈ S, Vanishes P s (m s) := by
      rcases h with h|⟨hm,P,hp,hd,hv⟩
      · exact interpolate S m d h
      · refine ⟨P,hp,hd,fun s hs => ?_⟩
        rw [hm s hs]
        exact unit_jet P s (hv s hs)
    obtain ⟨P,hp,hd,hv⟩ := cert
    exact ⟨P,hp,weighted_bound S m P d hd hv⟩

lemma interpolation_bound : H1 := certificates.1

lemma curve_bound : H2 := certificates.2.1

/- Pass to a single dense set in one orientation, then one size interval per center. -/
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4000 in
lemma dense_profile :
  let localG (z s : (ℤ × ℤ)) := Int.gcd (z.1-s.1) (z.2-s.2)
  let ht (z : (ℤ × ℤ)) := max z.1.natAbs z.2.natAbs

  let valAt (P : (MvPolynomial (Fin 2) ℤ)) (z : (ℤ × ℤ)) := eval ![z.1,z.2] P

  /- Zariski dense, even after any bounded part of the lattice is removed. -/
  let Often (A : (ℤ × ℤ) → Prop) : Prop :=
    ∀ P : (MvPolynomial (Fin 2) ℤ), P ≠ 0 → ∀ B : ℕ, ∃ z : (ℤ × ℤ), B < ht z ∧ valAt P z ≠ 0 ∧ A z

  let totalG (S : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) := ∏ s ∈ S, localG z s

  let Near (s z : (ℤ × ℤ)) : Prop :=
    localG z s ^ 2 < (z.1-s.1).natAbs ∧ localG z s ^ 2 < (z.2-s.2).natAbs

  let Box (z : (ℤ × ℤ)) : Prop := 1 < z.1 ∧ z.1 < z.2 ∧ z.2 < 2*z.1

  let Rich (T : Finset (ℤ × ℤ)) (L : ℕ) (w : (ℤ × ℤ) → ℕ) : Prop :=
    Often fun z => Box z ∧ ∀ s ∈ T, Near s z ∧
      ht z ^ (w s+1) ≤ localG z s ^ L ∧ localG z s ^ L < ht z ^ (w s+2)

  let Chain (S : Finset (ℤ × ℤ)) : Prop :=
    (∀ s ∈ S, 0 < s.1 ∧ 0 < s.2) ∧ ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      (s.1 < t.1 ∧ s.2 < t.2) ∨ (t.1 < s.1 ∧ t.2 < s.2)

  let Small (S : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) := ∀ s ∈ S, localG z s ^ 2 < ht (z-s)

  let Claim (S : Finset (ℤ × ℤ)) (ε : ℝ) : Prop :=
    ∃ P : (MvPolynomial (Fin 2) ℤ), P ≠ 0 ∧ ∃ c : ℝ, ∀ z : (ℤ × ℤ), valAt P z ≠ 0 → Small S z →
      (totalG S z : ℝ) ≤ c * (ht z : ℝ) ^ (2+ε)
  ∀ {S : Finset (ℤ × ℤ)} {ε : ℝ}, 0 < ε → ¬ Claim S ε →
    ∃ (T : Finset (ℤ × ℤ)) (L : ℕ) (w : ℤ × ℤ → ℕ), T.card ≤ S.card ∧ Chain T ∧ 0 < L ∧
      (∀ s ∈ T, 0 < w s ∧ 2*w s < L) ∧ 2*L < ∑ s ∈ T, w s ∧ Rich T L w := by
  classical
  intro localG ht valAt Often totalG Near Box Rich Chain Small Claim
  have height_eq (z : (ℤ × ℤ)) : (ht z : ℤ) = max |z.1| |z.2| := by
    simp [ht]

  have often_mono {A B : (ℤ × ℤ) → Prop} (h : Often A) (f : ∀ z, A z → B z) : Often B := by
    intro P hp n
    obtain ⟨z,hn,he,ha⟩ := h P hp n
    exact ⟨z,hn,he,f z ha⟩

  have often_finite {ι : Type} [Fintype ι] {A : ι → (ℤ × ℤ) → Prop}
      (h : Often fun z => ∃ i, A i z) : ∃ i, Often (A i) := by
    classical
    by_contra! hn
    unfold Often at hn
    push Not at hn
    choose P hp B bad using hn
    obtain ⟨z,hz,he,i,hi⟩ := h (∏ i, P i) (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
      (∑ i, B i)
    unfold valAt at he
    rw [map_prod,Finset.prod_ne_zero_iff] at he
    exact bad i z (lt_of_le_of_lt (Finset.single_le_sum (f:=B) (fun _ _ => Nat.zero_le _) (mem_univ i)) hz)
      (he i (mem_univ i)) hi

  have choose_weight (H g L : ℕ) (hh : 1 < H) (hl : 0 < L) (hg : g^2 < H) :
      ∃ w : Fin (L+1), 2*w.val < L ∧ g^L < H^(w.val+2) ∧
        (0 < w.val → H^(w.val+1) ≤ g^L) := by
    let p (i : ℕ) := i = 0 ∨ H^(i+1) ≤ g^L
    classical
    let w := Nat.findGreatest p L
    have hw : p w := Nat.findGreatest_spec (Nat.zero_le L) (show p 0 from Or.inl rfl)
    have hw1 (h : 0 < w) : H^(w+1) ≤ g^L := hw.resolve_left h.ne'
    have hw2 : 2*w < L := by
      by_cases h : w = 0
      · omega
      have e : H^((w+1)*2) < H^L := by
        rw [pow_mul]
        apply (Nat.pow_le_pow_left (hw1 (by omega)) 2).trans_lt
        rw [← pow_mul, Nat.mul_comm L, pow_mul]
        exact (Nat.pow_lt_pow_iff_left hl.ne').mpr hg
      have := (Nat.pow_lt_pow_iff_right hh).mp e
      omega
    have hw3 : ¬p (w+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self w) (by omega)
    exact ⟨⟨w, by omega⟩,hw2,lt_of_not_ge fun e => hw3 (Or.inr e),hw1⟩
  have too_many (S : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) (L : ℕ) (w : (ℤ × ℤ) → ℕ)
      (hh : 1 < ht z)
      (hb : ht z ^ (2*L+2*S.card) < totalG S z ^ L)
      (hw : ∀ s ∈ S, localG z s ^ L < ht z ^ (w s + 2)) :
      2*L < ∑ s ∈ S, w s := by
    have h : totalG S z ^ L ≤ ht z ^ (∑ s ∈ S, (w s + 2)) := by
      unfold totalG
      rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun s hs => (hw s hs).le)
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    have := (Nat.pow_lt_pow_iff_right hh).mp (hb.trans_le h)
    omega

  let Abundant (S : Finset (ℤ × ℤ)) (L D : ℕ) : Prop :=
    Often fun z => 1 < ht z ∧ Box z ∧ (∀ s ∈ S, Near s z ∧ localG z s ^ 2 < ht z) ∧
      ht z ^ D < totalG S z ^ L

  have extract (S : Finset (ℤ × ℤ)) (L : ℕ) (hL : 0 < L)
      (ha : Abundant S L (2*L+2*S.card)) :
      ∃ T ⊆ S, ∃ w : (ℤ × ℤ) → ℕ, (∀ s ∈ T, 0 < w s ∧ 2*w s < L) ∧
        2*L < ∑ s ∈ T, w s ∧ Rich T L w := by
    classical
    let J := S → Fin (L+1)
    let W (i : J) (s : (ℤ × ℤ)) : ℕ := if h : s ∈ S then (i ⟨s,h⟩).val else 0
    let A (i : J) (z : (ℤ × ℤ)) := Box z ∧ 2*L < ∑ s ∈ S, W i s ∧
      ∀ s ∈ S, Near s z ∧ 2*W i s < L ∧ (0 < W i s → ht z ^ (W i s + 1) ≤ localG z s ^ L ∧ localG z s ^ L < ht z ^ (W i s+2))
    have hh : Often (fun z => ∃ i, A i z) := by
      apply often_mono ha
      rintro z ⟨hz,hb,hl,hp⟩
      choose i hi using fun s : S => choose_weight (ht z) (localG z s) L hz hL (hl s s.property).2
      refine ⟨i,hb,too_many S z L _ hz hp ?_,?_⟩
      · intro s hs
        simpa [W,hs] using (hi ⟨s,hs⟩).2.1
      · intro s hs
        simp only [W,dif_pos hs]
        exact ⟨(hl s hs).1,(hi ⟨s,hs⟩).1,fun e => ⟨(hi ⟨s,hs⟩).2.2 e,(hi ⟨s,hs⟩).2.1⟩⟩
    obtain ⟨i,h⟩ := often_finite (A:=A) hh
    obtain ⟨_,_,_,_,hsum,hi⟩ := h 1 one_ne_zero 0
    refine ⟨S.filter (fun s => 0 < W i s),filter_subset ..,W i,?_,?_,?_⟩
    · intro s hs
      obtain ⟨hs,hp⟩ := mem_filter.mp hs
      exact ⟨hp,(hi s hs).2.1⟩
    · rw [sum_filter]
      apply hsum.trans_le
      apply sum_le_sum
      intro s _
      split <;> omega
    · apply often_mono h
      rintro z ⟨hb,_,hw⟩
      refine ⟨hb,?_⟩
      intro s hs
      obtain ⟨hs,hp⟩ := mem_filter.mp hs
      exact ⟨(hw s hs).1,(hw s hs).2.2 hp⟩

  let rot (i : Fin 4) (z : (ℤ × ℤ)) : (ℤ × ℤ) :=
    ![z,(-z.1,-z.2),(z.2,z.1),(-z.2,-z.1)] i

  have rot_rot (i : Fin 4) (z : (ℤ × ℤ)) : rot i (rot i z) = z := by
    fin_cases i <;> simp [rot]

  have rot_ht (i : Fin 4) (z : (ℤ × ℤ)) : ht (rot i z) = ht z := by
    fin_cases i <;> simp [rot, ht, max_comm]

  have rot_sub (i : Fin 4) (z s : (ℤ × ℤ)) : rot i z - rot i s = rot i (z-s) := by
    fin_cases i <;> ext <;> simp [rot] <;> ring

  have rot_local (i : Fin 4) (z s : (ℤ × ℤ)) : localG (rot i z) (rot i s) = localG z s := by
    have h (t : (ℤ × ℤ)) : Int.gcd (rot i t).1 (rot i t).2 = Int.gcd t.1 t.2 := by
      fin_cases i <;> simp [rot, Int.gcd_comm]
    change Int.gcd (rot i z-rot i s).1 (rot i z-rot i s).2 = _
    rw [rot_sub,h]
    rfl

  have orient (z : (ℤ × ℤ)) : ∃ i, (rot i z).1 = (ht z : ℤ) := by
    rw [height_eq]
    rcases le_total |z.1| |z.2| with h | h
    · rw [max_eq_right h]
      rcases le_total 0 z.2 with h | h
      · exact ⟨2,(abs_of_nonneg h).symm⟩
      · exact ⟨3,(abs_of_nonpos h).symm⟩
    · rw [max_eq_left h]
      rcases le_total 0 z.1 with h | h
      · exact ⟨0,(abs_of_nonneg h).symm⟩
      · exact ⟨1,(abs_of_nonpos h).symm⟩

  let shear (M A : ℤ) (z : (ℤ × ℤ)) : (ℤ × ℤ) :=
    (A + M*z.1 + z.2, A + (M+1)*z.1 + z.2)

  have shear_surj (M A : ℤ) : Function.Surjective (shear M A) := by
    rintro ⟨u,v⟩
    refine ⟨(v-u,u-A-M*(v-u)),?_⟩
    ext <;> simp [shear]
    ring

  have shear_inj (M A : ℤ) : Function.Injective (shear M A) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp [shear] at h
    have e : x = u := by nlinarith
    subst u
    simp_all

  have shear_local (M A : ℤ) (z s : (ℤ × ℤ)) :
      localG (shear M A z) (shear M A s) = localG z s := by
    let x := z.1-s.1
    let y := z.2-s.2
    let u := (shear M A z).1 - (shear M A s).1
    let v := (shear M A z).2 - (shear M A s).2
    have hx : x = v-u := by unfold x v u shear; dsimp; ring
    have hy : y = u-M*x := by unfold x y u shear; dsimp; ring
    have hu : u = M*x+y := by rw [hy]; ring
    have hv : v = (M+1)*x+y := by unfold x y v shear; dsimp; ring
    change Int.gcd u v = Int.gcd x y
    apply Nat.dvd_antisymm
    · have e : (Int.gcd u v : ℤ) ∣ x := by
        rw [hx]
        exact dvd_sub (Int.gcd_dvd_right ..) (Int.gcd_dvd_left ..)
      apply Int.dvd_gcd e
      rw [hy]
      exact dvd_sub (Int.gcd_dvd_left ..) (dvd_mul_of_dvd_right e M)
    · have e (m : ℤ) : (Int.gcd x y : ℤ) ∣ m*x+y :=
        dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _) (Int.gcd_dvd_right ..)
      rw [hu,hv]
      exact Int.dvd_gcd (e _) (e _)

  let chart (i : Fin 4) (M A : ℤ) (z : (ℤ × ℤ)) := shear M A (rot i z)

  have chart_inj (i : Fin 4) (M A : ℤ) : Function.Injective (chart i M A) :=
    (shear_inj M A).comp (show Function.Injective (rot i) from
      Function.LeftInverse.injective (g := rot i) (rot_rot i))

  have chart_surj (i : Fin 4) (M A : ℤ) : Function.Surjective (chart i M A) :=
    (shear_surj M A).comp (show Function.Surjective (rot i) from
      fun z => ⟨_,rot_rot i z⟩)

  have chart_local (i : Fin 4) (M A : ℤ) (z s : (ℤ × ℤ)) :
      localG (chart i M A z) (chart i M A s) = localG z s := by
    unfold chart
    rw [shear_local,rot_local]

  have chart_prod (i : Fin 4) (M A : ℤ) (S : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) :
      totalG (S.image (chart i M A)) (chart i M A z) = totalG S z := by
    unfold totalG
    rw [prod_image (chart_inj i M A).injOn]
    simp only [chart_local]

  let rotPQ (i : Fin 4) : (MvPolynomial (Fin 2) ℤ) × (MvPolynomial (Fin 2) ℤ) :=
    ![(X 0,X 1),(-X 0,-X 1),(X 1,X 0),(-X 1,-X 0)] i

  have rot_eval (i : Fin 4) (z : (ℤ × ℤ)) :
      (valAt (rotPQ i).1 z, valAt (rotPQ i).2 z) = rot i z := by
    fin_cases i <;> simp [rotPQ, rot, valAt]

  have chart_pull (i : Fin 4) (M A : ℤ) (P : (MvPolynomial (Fin 2) ℤ)) (hp : P ≠ 0) :
      ∃ Q : (MvPolynomial (Fin 2) ℤ), Q ≠ 0 ∧ ∀ z, valAt Q z = valAt P (chart i M A z) := by
    let R := rotPQ i
    let f : Fin 2 → (MvPolynomial (Fin 2) ℤ) := ![C A+C M*R.1+R.2,C A+C (M+1)*R.1+R.2]
    have he (z : (ℤ × ℤ)) : valAt (aeval f P) z = valAt P (chart i M A z) := by
      have E : (eval ![z.1,z.2]).comp (aeval f).toRingHom =
          eval ![(chart i M A z).1,(chart i M A z).2] := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp
        · intro j
          have er := rot_eval i z
          unfold chart
          rw [← er]
          fin_cases j <;> simp [f, R, shear, valAt]
      exact DFunLike.congr_fun E P
    refine ⟨_,?_,he⟩
    intro h
    apply hp
    apply MvPolynomial.funext
    intro v
    obtain ⟨z,hz⟩ := chart_surj i M A (v 0,v 1)
    have ee : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
    have ez := he z
    rw [h,hz] at ez
    rw [ee,map_zero]
    simpa [valAt] using ez.symm
  have chain_subset {S T : Finset (ℤ × ℤ)} (h : Chain S) (hs : T ⊆ S) : Chain T :=
    ⟨fun s ha => h.1 s (hs ha), fun s ha t hb => h.2 s (hs ha) t (hs hb)⟩

  have bounds {s : (ℤ × ℤ)} {B : ℤ} (h : (ht s : ℤ) ≤ B) :
      -B ≤ s.1 ∧ s.1 ≤ B ∧ -B ≤ s.2 ∧ s.2 ≤ B := by
    rw [height_eq, max_le_iff, abs_le, abs_le] at h
    exact ⟨h.1.1,h.1.2,h.2⟩

  have shear_lt {s t : (ℤ × ℤ)} {B M : ℤ} (A : ℤ) (hm : 2*B < M)
      (hs : (ht s : ℤ) ≤ B) (ht' : (ht t : ℤ) ≤ B)
      (h : s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 < t.2)) :
      (shear M A s).1 < (shear M A t).1 ∧ (shear M A s).2 < (shear M A t).2 := by
    have a := bounds hs
    have b := bounds ht'
    simp only [shear]
    rcases h with h|⟨h,h'⟩
    · have e := mul_le_mul_of_nonneg_left (show s.1+1 ≤ t.1 by omega) (show 0 ≤ M by omega)
      constructor <;> nlinarith
    · rw [h]; omega

  have chart_chain (i : Fin 4) {S : Finset (ℤ × ℤ)} {B M A : ℤ}
      (hb : ∀ s ∈ S, (ht s : ℤ) ≤ B) (hm : 2*B < M) (ha : (M+2)*B < A) :
      Chain (S.image (chart i M A)) := by
    have hs (s : (ℤ × ℤ)) (h : s ∈ S) : (ht (rot i s) : ℤ) ≤ B := by rw [rot_ht]; exact hb s h
    constructor
    · intro s h
      obtain ⟨s,hs0,rfl⟩ := mem_image.mp h
      have z := bounds (hs s hs0)
      have e := mul_le_mul_of_nonneg_left z.1 (show 0 ≤ M by omega)
      simp only [chart,shear]
      constructor <;> nlinarith
    · intro s h t h' hne
      obtain ⟨s,hs0,rfl⟩ := mem_image.mp h
      obtain ⟨t,ht0,rfl⟩ := mem_image.mp h'
      have e : rot i s ≠ rot i t := fun hh => hne (congrArg (shear M A) hh)
      have ne : (rot i s).1 ≠ (rot i t).1 ∨ (rot i s).2 ≠ (rot i t).2 := by
        by_contra! E
        exact e (Prod.ext E.1 E.2)
      by_cases q : (rot i s).1 < (rot i t).1 ∨
          ((rot i s).1 = (rot i t).1 ∧ (rot i s).2 < (rot i t).2)
      · exact Or.inl (shear_lt A hm (hs s hs0) (hs t ht0) q)
      · exact Or.inr (shear_lt A hm (hs t ht0) (hs s hs0) (by omega))

  have chart_box {z : (ℤ × ℤ)} {i : Fin 4} {M A : ℤ}
      (hz : (rot i z).1 = (ht z : ℤ)) (hm : 8 ≤ M) (ha : 0 < A) (hl : A < (ht z : ℤ)) :
      Box (chart i M A z) ∧ 7*(ht z : ℤ) < (chart i M A z).1 ∧
      (ht (chart i M A z) : ℤ) = (chart i M A z).2 ∧
      (chart i M A z).2 ≤ (M+3) * (ht z : ℤ) := by
    have e : (ht (rot i z) : ℤ) ≤ (ht z : ℤ) := by rw [rot_ht]
    have b := bounds e
    have large := mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg (ht z))
    have u : 7*(ht z : ℤ) < (chart i M A z).1 := by
      simp only [chart,shear,hz]
      linarith
    have v : (chart i M A z).2 = (chart i M A z).1 + (ht z : ℤ) := by
      simp only [chart,shear,hz]
      ring
    refine ⟨⟨by omega, by omega, by omega⟩,u,?_,?_⟩
    · rw [height_eq, abs_of_pos (by omega), abs_of_pos (by omega), max_eq_right (by omega)]
    · simp only [chart,shear,hz]
      linarith

  have chart_near {z s : (ℤ × ℤ)} {i : Fin 4} {M A B : ℤ}
      (hz : (rot i z).1 = (ht z : ℤ)) (hm : 8 ≤ M)
      (ha : (M+2)*B < A) (hl : A < (ht z : ℤ))
      (hs : (ht s : ℤ) ≤ B) (hg : localG z s ^ 2 < ht (z-s)) :
      Near (chart i M A s) (chart i M A z) ∧
      localG (chart i M A z) (chart i M A s) ^ 2 < ht (chart i M A z) := by
    have bs := bounds hs
    have bz := bounds (le_refl (ht z : ℤ))
    have br := bounds (show (ht (rot i s) : ℤ) ≤ B by rw [rot_ht]; exact hs)
    have b1 := mul_le_mul_of_nonneg_left br.2.1 (show 0 ≤ M by omega)
    have b2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ B by omega)
    have ha' : 0 < A := by linarith
    have hb : B < (ht z : ℤ) := by linarith
    have h1 : (chart i M A s).1 < 2*A ∧ (chart i M A s).2 < 2*A := by
      simp only [chart, shear]
      constructor <;> linarith
    have h2 : (ht (z-s) : ℤ) ≤ 2 * (ht z : ℤ) := by
      rw [height_eq,max_le_iff,abs_le,abs_le]
      simp only [Prod.fst_sub,Prod.snd_sub]
      omega
    obtain ⟨hbox, h3, h4,_⟩ := chart_box hz hm ha' hl
    have h5 := hbox.2.1
    unfold Near
    rw [chart_local]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have bounded_box (S : Finset (ℤ × ℤ)) (B : ℕ) :
      ∃ K : ℕ, ∀ z, ht z ≤ B → Small S z → totalG S z ≤ K := by
    refine ⟨∏ s ∈ S, (B+ht s),?_⟩
    intro z hz hs
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro s h
    have d : ht (z-s) ≤ B + ht s := by
      have a := bounds (Int.ofNat_le.mpr hz)
      have b := bounds (le_refl (ht s : ℤ))
      apply Int.ofNat_le.mp
      rw [Nat.cast_add,height_eq,max_le_iff,abs_le,abs_le]
      simp only [Prod.fst_sub,Prod.snd_sub]
      omega
    have := (hs s h).trans_le d
    nlinarith

  have failure_large (S : Finset (ℤ × ℤ)) (ε : ℝ) (he : 0 < ε) (h : ¬ Claim S ε) (C : ℝ) :
      Often fun z => Small S z ∧ C * (ht z : ℝ) ^ (2+ε) < (totalG S z : ℝ) := by
    by_contra! hn
    unfold Often at hn
    push Not at hn
    obtain ⟨P,hp,B,hbad⟩ := hn
    obtain ⟨K,hk⟩ := bounded_box S B
    apply h
    refine ⟨P * X 0, mul_ne_zero hp (X_ne_zero _), max (K:ℝ) C,?_⟩
    intro z hnz hs
    unfold valAt at hnz
    rw [map_mul,mul_ne_zero_iff,eval_X] at hnz
    have hx : z.1 ≠ 0 := hnz.2
    have hz : 1 ≤ (ht z : ℝ) := by
      have h1 : 1 ≤ ht z := (Int.natAbs_pos.mpr hx).trans_le (le_max_left ..)
      exact_mod_cast h1
    rcases le_or_gt (ht z) B with hb|hb
    · calc
        _ ≤ (K : ℝ) := by exact_mod_cast hk z hb hs
        _ ≤ max (K:ℝ) C := le_max_left ..
        _ ≤ _ := le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (le_max_left ..))
          (Real.one_le_rpow hz (by linarith))
    · exact (hbad z hb hnz.1 hs).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

  have natural_excess {S : Finset (ℤ × ℤ)} {ε : ℝ} (he : 0 < ε) (h : ¬Claim S ε)
      (L D : ℕ) (hl : 0 < L) (hd : (D : ℝ) ≤ (2+ε)*L) (K : ℕ) :
      Often fun z => Small S z ∧ K * ht z ^ D < totalG S z ^ L := by
    intro P hp B
    obtain ⟨z,hz,hn,hs,hx⟩ := failure_large S ε he h (K+1) P hp B
    have h1 : 1 ≤ (ht z : ℝ) := by exact_mod_cast (show 1 ≤ ht z by omega)
    refine ⟨z,hz,hn,hs,?_⟩
    have hr : (K : ℝ) * (ht z : ℝ)^D < (totalG S z : ℝ)^L := by
      calc
        _ ≤ ((K : ℝ)+1)^L * ((ht z : ℝ)^(2+ε))^L := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · exact (le_add_of_nonneg_right zero_le_one).trans
              (le_self_pow₀ (by simp) hl.ne')
          · rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le h1 hd
        _ = (((K : ℝ)+1) * (ht z : ℝ)^(2+ε))^L := (mul_pow ..).symm
        _ < _ := pow_lt_pow_left₀ hx (by positivity) hl.ne'
    exact_mod_cast hr

  have normalize {S : Finset (ℤ × ℤ)} {ε : ℝ} (he : 0 < ε) (h : ¬ Claim S ε)
      (L D : ℕ) (hl : 0 < L) (hd : (D : ℝ) ≤ (2+ε)*L) :
      ∃ U : Finset (ℤ × ℤ), U.card = S.card ∧ Chain U ∧ Abundant U L D := by
    let B : ℤ := ↑(∑ s ∈ S, ht s)
    let M := 2*B+8
    let A := (M+2)*B+1
    have hb (s : (ℤ × ℤ)) (hs : s ∈ S) : (ht s : ℤ) ≤ B :=
      Int.ofNat_le.mpr (single_le_sum (f:=ht) (fun _ _ => Nat.zero_le _) hs)
    have hb0 : 0 ≤ B := Int.natCast_nonneg _
    have hm : 8 ≤ M := by unfold M; omega
    have ha : (M+2)*B < A := by unfold A; omega
    have ha0 : 0 < A := lt_of_le_of_lt (mul_nonneg (by omega) hb0) ha
    let K := (M+3).natAbs
    let R (i : Fin 4) (z : (ℤ × ℤ)) := (rot i z).1 = (ht z : ℤ) ∧ Small S z ∧
      K ^ D * ht z ^ D < totalG S z ^ L
    have hex : Often (fun z => ∃ i, R i z) := by
      apply often_mono (natural_excess he h L D hl hd (K^D))
      intro z hz
      obtain ⟨i,hi⟩ := orient z
      exact ⟨i,hi,hz⟩
    obtain ⟨i,hi⟩ := often_finite (A:=R) hex
    refine ⟨S.image (chart i M A),card_image_of_injective _ (chart_inj i M A),
      chart_chain i hb (by unfold M; omega) ha,?_⟩
    intro P hp n
    obtain ⟨Q,hq,hval⟩ := chart_pull i M A P hp
    obtain ⟨z,hz,hn,hr,hs,hlarge⟩ := hi Q hq (n+A.natAbs)
    have hz' : A < (ht z : ℤ) := by omega
    let t := chart i M A z
    obtain ⟨hbox,hu,hv,hk⟩ := chart_box hr hm ha0 hz'
    have hgt : ht z < ht t := by
      have h1 := hbox.2.1
      unfold t
      omega
    have hlt : ht t ≤ K * ht z := by
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul,show (K:ℤ) = M+3 by unfold K; omega]
      exact hv.le.trans hk
    refine ⟨t,by omega,(hval z) ▸ hn,by omega,hbox,?_,?_⟩
    · intro u hmem
      obtain ⟨s,hs',rfl⟩ := mem_image.mp hmem
      exact chart_near hr hm ha hz' (hb s hs') (hs s hs')
    · unfold t
      rw [chart_prod]
      exact (Nat.pow_le_pow_left hlt D).trans_lt (by rw [mul_pow]; exact hlarge)
  have scale {n : ℕ} {e : ℝ} (he : 0 < e) :
      ∃ L : ℕ, 0 < L ∧ ((2*L + 2*n : ℕ) : ℝ) ≤ (2+e)*L := by
    obtain ⟨L,h⟩ := exists_nat_gt ((2*n : ℝ)/e)
    have hp : (0:ℝ) < L := lt_of_le_of_lt (by positivity) h
    rw [div_lt_iff₀ he] at h
    refine ⟨L,by exact_mod_cast hp,?_⟩
    push_cast
    linarith

  have obstruction {S : Finset (ℤ × ℤ)} {ε : ℝ} (he : 0 < ε) (h : ¬ Claim S ε) :
      ∃ (T : Finset (ℤ × ℤ)) (L : ℕ) (w : (ℤ × ℤ) → ℕ), T.card ≤ S.card ∧ Chain T ∧ 0 < L ∧
        (∀ s ∈ T, 0 < w s ∧ 2*w s < L) ∧ 2*L < ∑ s ∈ T, w s ∧ Rich T L w := by
    obtain ⟨L,hl,hd⟩ := scale (n:=S.card) he
    obtain ⟨U,hu,hc,ha⟩ := normalize he h L _ hl hd
    rw [← hu] at ha
    obtain ⟨T,ht',w,hp,hw,hf⟩ := extract U L hl ha
    exact ⟨T,L,w,hu ▸ card_le_card ht',chain_subset hc ht',hl,hp,hw,hf⟩
  intro S ε he h
  exact obstruction he h


set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_177743_R1.H1 := by
  classical
  let localG (z s : (ℤ × ℤ)) := Int.gcd (z.1-s.1) (z.2-s.2)
  let ht (z : (ℤ × ℤ)) := max z.1.natAbs z.2.natAbs

  let valAt (P : (MvPolynomial (Fin 2) ℤ)) (z : (ℤ × ℤ)) := eval ![z.1,z.2] P

  /- Zariski dense, even after any bounded part of the lattice is removed. -/
  let Often (A : (ℤ × ℤ) → Prop) : Prop :=
    ∀ P : (MvPolynomial (Fin 2) ℤ), P ≠ 0 → ∀ B : ℕ, ∃ z : (ℤ × ℤ), B < ht z ∧ valAt P z ≠ 0 ∧ A z

  let totalG (S : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) := ∏ s ∈ S, localG z s

  let Near (s z : (ℤ × ℤ)) : Prop :=
    localG z s ^ 2 < (z.1-s.1).natAbs ∧ localG z s ^ 2 < (z.2-s.2).natAbs

  let Box (z : (ℤ × ℤ)) : Prop := 1 < z.1 ∧ z.1 < z.2 ∧ z.2 < 2*z.1

  let Rich (T : Finset (ℤ × ℤ)) (L : ℕ) (w : (ℤ × ℤ) → ℕ) : Prop :=
    Often fun z => Box z ∧ ∀ s ∈ T, Near s z ∧
      ht z ^ (w s+1) ≤ localG z s ^ L ∧ localG z s ^ L < ht z ^ (w s+2)

  let Chain (S : Finset (ℤ × ℤ)) : Prop :=
    (∀ s ∈ S, 0 < s.1 ∧ 0 < s.2) ∧ ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      (s.1 < t.1 ∧ s.2 < t.2) ∨ (t.1 < s.1 ∧ t.2 < s.2)

  let Small (S : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) := ∀ s ∈ S, localG z s ^ 2 < ht (z-s)

  let Claim (S : Finset (ℤ × ℤ)) (ε : ℝ) : Prop :=
    ∃ P : (MvPolynomial (Fin 2) ℤ), P ≠ 0 ∧ ∃ c : ℝ, ∀ z : (ℤ × ℤ), valAt P z ≠ 0 → Small S z →
      (totalG S z : ℝ) ≤ c * (ht z : ℝ) ^ (2+ε)

  let weightProd (S : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) → ℕ) (z : (ℤ × ℤ)) :=
    ∏ s ∈ S, localG z s ^ m s

  have height_eq (z : (ℤ × ℤ)) : (ht z : ℤ) = max |z.1| |z.2| := by
    simp [ht]

  have cost {T : Finset (ℤ × ℤ)} {w : (ℤ × ℤ) → ℕ} {L : ℕ} (h : Rich T L w) (m : (ℤ × ℤ) → ℕ) (d : ℕ)
      (cert : (∑ s ∈ T, m s * (m s+1)) < (d+1)*(d+2) ∨
          ((∀ s ∈ T, m s = 1) ∧ ∃ P : (MvPolynomial (Fin 2) ℤ), P ≠ 0 ∧ P.totalDegree ≤ d ∧
            ∀ s ∈ T, eval ![s.1,s.2] P = 0)) :
      ∑ s ∈ T, (w s+1) * m s ≤ L * d := by
    obtain ⟨P,hp,B,hb,hbd⟩ := certificates.2.2 T m d cert
    obtain ⟨z,hz,he,_,hk⟩ := h P hp (B^L+1)
    have h1 : 1 < ht z := by omega
    have low : ht z ^ (∑ s ∈ T, (w s+1)*m s) ≤ weightProd T m z ^ L := by
      unfold weightProd
      rw [← prod_pow_eq_pow_sum, ← prod_pow]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro s hs
      rw [pow_mul, ← pow_mul (localG z s), Nat.mul_comm (m s) L, pow_mul]
      exact Nat.pow_le_pow_left (hk s hs).2.1 _
    have up : weightProd T m z ^ L < ht z ^ (L*d+1) := by
      apply (Nat.pow_le_pow_left (hbd z (by omega) he) L).trans_lt
      rw [mul_pow, ← pow_mul, Nat.mul_comm d L, pow_succ, Nat.mul_comm (B^L)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
    have := (Nat.pow_lt_pow_iff_right h1).mp (low.trans_lt up)
    omega

  have norm_choose {U V L : ℕ} (hl : 0 < L) (h : L^2 < U) (hv : V ≤ U) :
      ∃ M d : ℕ, M^2*U + M*V < (d+1)*(d+2) ∧ L*d < M*U := by
    let K := L + 1
    have hK : L < K := Nat.lt_succ_self _
    have hu : 0 < U := by omega
    have hp : 0 < K*U := Nat.mul_pos (by omega) hu
    let d := K*U-1
    have hd : d+1 = K*U := by unfold d; omega
    refine ⟨K*L,d,?_,?_⟩
    · calc
        (K*L)^2 * U + K*L*V ≤ (K*L)^2 * U + K*L*U := by gcongr
        _ ≤ (K*L)^2 * U + K*K*U := by gcongr
        _ = K^2 * (L^2+1) * U := by ring
        _ ≤ K^2 * U * U := by gcongr; exact h
        _ = (d+1)*(d+1) := by rw [hd]; ring
        _ < (d+1)*(d+2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · rw [show K*L*U = L*(d+1) by rw [hd]; ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hl

  have norm_bound {T : Finset (ℤ × ℤ)} {w : (ℤ × ℤ) → ℕ} {L : ℕ} (h : Rich T L w) (hl : 0 < L) :
      ∑ s ∈ T, (w s+1)^2 ≤ L^2 := by
    by_contra! hbad
    obtain ⟨M,d,hd,hd'⟩ := norm_choose hl hbad
      (show ∑ s ∈ T, (w s+1) ≤ ∑ s ∈ T, (w s+1)^2 from sum_le_sum fun s _ => by nlinarith)
    let m := fun s => M*(w s+1)
    have test : ∑ s ∈ T, m s * (m s+1) < (d+1)*(d+2) := by
      apply lt_of_eq_of_lt _ hd
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by unfold m; ring
    apply hd'.not_ge
    rw [Finset.mul_sum]
    apply le_trans _ (cost h m d (Or.inl test))
    exact sum_le_sum fun s _ => by unfold m; exact le_of_eq (by ring)

  let loss (T : Finset (ℤ × ℤ)) (s : (ℤ × ℤ)) := ∏ t ∈ T.erase s, localG s t
  let clean (T : Finset (ℤ × ℤ)) (z s : (ℤ × ℤ)) :=
    localG z s / Nat.gcd (localG z s) (loss T s)

  have loss_pos (T : Finset (ℤ × ℤ)) (s : (ℤ × ℤ)) : 0 < loss T s := by
    apply prod_pos
    intro t ht'
    by_contra! h
    obtain ⟨a,b⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact (mem_erase.mp ht').1 (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b)).symm

  have clean_dvd (T : Finset (ℤ × ℤ)) (z s : (ℤ × ℤ)) : clean T z s ∣ localG z s :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

  have clean_est (T : Finset (ℤ × ℤ)) (z s : (ℤ × ℤ)) : localG z s ≤ clean T z s * loss T s := by
    calc
      _ = clean T z s * Nat.gcd (localG z s) (loss T s) := (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (loss_pos T s) (Nat.gcd_dvd_right ..))

  have divides_quotient {T : Finset (ℤ × ℤ)} (z s : (ℤ × ℤ)) {t : (ℤ × ℤ)} (ht' : t ∈ T) (hne : t ≠ s) :
      clean T z s ∣ localG z s / Nat.gcd (localG z s) (localG z t) := by
    apply Nat.div_dvd_div_left (Nat.gcd_dvd_left ..)
    apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    exact (common_shift s t).trans (dvd_prod_of_mem (localG s) (mem_erase.mpr ⟨hne,ht'⟩))

  have clean_pairwise {T : Finset (ℤ × ℤ)} (z : (ℤ × ℤ)) (hp : ∀ s ∈ T, 0 < localG z s) :
      ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Nat.Coprime (clean T z s) (clean T z t) := by
    intro s hs t ht' hne
    have h := divides_quotient z t hs hne
    rw [Nat.gcd_comm (localG z t)] at h
    exact Nat.Coprime.of_dvd (divides_quotient z s ht' hne.symm) h
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (hp s hs)))

  have clean_large {T : Finset (ℤ × ℤ)} {L : ℕ} {z s : (ℤ × ℤ)} {w : ℕ}
      (hl : loss T s ^ L < ht z) (hw : ht z ^ (w+1) ≤ localG z s ^ L) :
      ht z ^ w < clean T z s ^ L := by
    by_contra! hn
    have h : localG z s ^ L ≤ ht z ^ w * loss T s ^ L := by
      apply (Nat.pow_le_pow_left (clean_est T z s) L).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ hn
    rw [pow_succ] at hw
    exact hl.not_ge (Nat.le_of_mul_le_mul_left (hw.trans h) (pow_pos (by omega) _))

  let intervalProd (n x : ℤ) := ∏ a ∈ Finset.Icc (1 : ℤ) n, (x-a).natAbs

  have projection_dvd (T : Finset (ℤ × ℤ)) (z : (ℤ × ℤ)) (f : (ℤ × ℤ) → ℤ) (n : ℤ)
      (hf : Set.InjOn f ↑T) (hb : ∀ s ∈ T, 0 < f s ∧ f s ≤ n)
      (hd : ∀ s ∈ T, localG z s ∣ (f z - f s).natAbs) :
      totalG T z ∣ intervalProd n (f z) := by
    have sub : T.image f ⊆ Finset.Icc (1:ℤ) n := by
      intro a ha
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      have := hb s hs
      rw [mem_Icc]
      omega
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun a => (f z-a).natAbs) sub)
    rw [prod_image hf]
    exact prod_dvd_prod_of_dvd _ _ hd

  have chain_interval {T : Finset (ℤ × ℤ)} (hc : Chain T) (z : (ℤ × ℤ)) (n : ℤ)
      (hb : ∀ s ∈ T, s.1 ≤ n ∧ s.2 ≤ n) :
      totalG T z ∣ Nat.gcd (intervalProd n z.1) (intervalProd n z.2) := by
    have hi : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → s.1 ≠ t.1 ∧ s.2 ≠ t.2 := by
      intro s hs t ht' e
      have := hc.2 s hs t ht' e
      omega
    apply Nat.dvd_gcd
    · apply projection_dvd T z Prod.fst n
      · intro s hs t ht' he
        exact of_not_not fun h => (hi s hs t ht' h).1 he
      · exact fun s hs => ⟨(hc.1 s hs).1,(hb s hs).1⟩
      · exact fun s _ => Int.natCast_dvd.mp (Int.gcd_dvd_left ..)
    · apply projection_dvd T z Prod.snd n
      · intro s hs t ht' he
        exact of_not_not fun h => (hi s hs t ht' h).2 he
      · exact fun s hs => ⟨(hc.1 s hs).2,(hb s hs).2⟩
      · exact fun s _ => Int.natCast_dvd.mp (Int.gcd_dvd_right ..)

  have box_ht {z : (ℤ × ℤ)} (h : Box z) : ht z = z.2.natAbs := by
    unfold Box at h
    unfold ht
    omega

  have weight_total {T : Finset (ℤ × ℤ)} {L v : ℕ} {w d : (ℤ × ℤ) → ℕ}
      (hl : 0 < L) (hv : 1 < v) (hw : 2*L < ∑ s ∈ T, w s)
      (hd : ∀ s ∈ T, v ^ w s < d s ^ L) :
      v^2 < ∏ s ∈ T, d s := by
    apply (Nat.pow_lt_pow_iff_left hl.ne').mp
    rw [← pow_mul, ← prod_pow]
    apply (Nat.pow_lt_pow_right hv hw).trans_le
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun s hs => (hd s hs).le)

  have six {T : Finset (ℤ × ℤ)} {w : (ℤ × ℤ) → ℕ} {L : ℕ}
      (h : Rich T L w) (hw : 2*L < ∑ s ∈ T, w s) : 6 ≤ T.card := by
    by_contra! hc
    have test : ∑ _s ∈ T, 1 * (1 + 1 : ℕ) < (2+1)*(2+2) := by
      simp
      omega
    have he := cost h (fun _ => 1) 2 (Or.inl test)
    simp only [mul_one, sum_add_distrib] at he
    omega

  have sum_mark (S : Finset (ℤ × ℤ)) {s : (ℤ × ℤ)} (hs : s ∈ S) (a b : ℕ) :
      (∑ t ∈ S, if t = s then a else b) = a + (S.card-1)*b := by
    rw [← add_sum_erase S _ hs,if_pos rfl, sum_congr rfl
      (show ∀ t ∈ S.erase s, (if t = s then a else b) = b from
        fun _ h => if_neg (mem_erase.mp h).1)]
    rw [sum_const,card_erase_of_mem hs,smul_eq_mul]

  have weight_limit {T : Finset (ℤ × ℤ)} {L : ℕ} {w : (ℤ × ℤ) → ℕ} (ch : Chain T)
      (hf : Rich T L w) (hl : 0 < L) {s : (ℤ × ℤ)} (hs : s ∈ T) : 2*(w s+1) < L := by
    obtain ⟨z,hz,_,hb,h⟩ := hf 1 one_ne_zero (ht s + 1)
    obtain ⟨hsmall,hlo,_⟩ := h s hs
    have h2 := hsmall.2
    have h3 := (ch.1 s hs).2
    have hv := box_ht hb
    have h4 : s.2.natAbs ≤ ht s := le_max_right ..
    unfold Box at hb
    have h5 : localG z s ^ 2 < ht z := by omega
    have e : ht z ^ ((w s+1)*2) < ht z ^ L := by
      rw [pow_mul]
      apply (Nat.pow_le_pow_left hlo 2).trans_lt
      rw [← pow_mul, Nat.mul_comm L, pow_mul]
      exact (Nat.pow_lt_pow_iff_left hl.ne').mpr h5
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < ht z)).mp e
    omega

  have marked_limit {T : Finset (ℤ × ℤ)} {L : ℕ} {w : (ℤ × ℤ) → ℕ} (hf : Rich T L w)
      (a b d : ℕ) (hd : a*(a+1) + (T.card-1)*(b*(b+1)) < (d+1)*(d+2)) :
      (∑ s ∈ T, (w s+1)) * (a+(T.card-1)*b) ≤ L * (T.card*d) := by
    have hn (i : (ℤ × ℤ)) (hi : i ∈ T) :
        (∑ s ∈ T, (w s+1)*(if i = s then a else b)) ≤ L * d := by
      let m : (ℤ × ℤ) → ℕ := fun s => if i = s then a else b
      have hdim : ∑ s ∈ T, m s * (m s+1) < (d+1)*(d+2) := by
        apply lt_of_eq_of_lt _ hd
        rw [← sum_mark T hi (a*(a+1)) (b*(b+1))]
        apply sum_congr rfl
        intro s _
        simp only [m,eq_comm (a:=i)]
        split <;> rfl
      exact cost hf m d (Or.inl hdim)
    have h := sum_le_sum hn
    rw [sum_comm,sum_const,smul_eq_mul,mul_left_comm T.card L d] at h
    apply le_trans _ h
    rw [sum_mul]
    exact sum_le_sum fun s hs => by rw [← Finset.mul_sum, sum_mark T hs]

  have exclude_matching (H : H3) {T : Finset (ℤ × ℤ)} {L : ℕ} {w : (ℤ × ℤ) → ℕ}
      (htc : Chain T) (hl : 0 < L) (hp : ∀ s ∈ T, 0 < w s ∧ 2*w s < L)
      (hw : 2*L < ∑ s ∈ T, w s) (hf : Rich T L w) : False := by
    have curve (P : (MvPolynomial (Fin 2) ℤ)) (hP : P ≠ 0) :
        (∑ s ∈ T with eval ![s.1,s.2] P = 0, (w s+1)) ≤ L * P.totalDegree :=
      by
        let U := T.filter (fun s => eval ![s.1,s.2] P = 0)
        have hh : Rich U L w := by
          intro Q hq n
          obtain ⟨z,hz,he,hb,hg⟩ := hf Q hq n
          exact ⟨z,hz,he,hb,fun s hs => hg s (mem_filter.mp hs).1⟩
        simpa only [mul_one] using cost hh (fun _ => 1) P.totalDegree
          (Or.inr ⟨fun _ _ => rfl,P,hP,le_rfl,fun _ hs => (mem_filter.mp hs).2⟩)
    obtain ⟨n,hn,hb,P,hP,h⟩ := H T L w (six hf hw) hl htc.1 htc.2
      (fun s hs => ⟨(hp s hs).1,weight_limit htc hf hl hs⟩) hw
      (norm_bound hf hl) (marked_limit hf) curve
    let K := ∑ s ∈ T, loss T s ^ L
    obtain ⟨z,hz,he,hbox,hg⟩ := hf P hP (K+2*n.natAbs)
    have hv := box_ht hbox
    have hn' : n < z.1 := by unfold Box at hbox; omega
    have h1 : 1 < z.2.natAbs := by omega
    have hd (s : (ℤ × ℤ)) (hs : s ∈ T) : z.2.natAbs ^ w s < clean T z s ^ L := by
      have hle : loss T s ^ L ≤ K :=
        single_le_sum (f:=fun t => loss T t ^ L) (fun _ _ => Nat.zero_le _) hs
      rw [← hv]
      exact clean_large (by omega) (hg s hs).2.1
    have hlc (s : (ℤ × ℤ)) (hs : s ∈ T) : 0 < localG z s := by
      have hpos : 0 < clean T z s := by
        by_contra! hzero
        have hh := hd s hs
        rw [Nat.eq_zero_of_le_zero hzero,zero_pow hl.ne'] at hh
        omega
      by_contra! hb'
      simp [clean,Nat.eq_zero_of_le_zero hb'] at hpos
    have hdiv : (∏ s ∈ T, clean T z s) ∣ totalG T z :=
      prod_dvd_prod_of_dvd _ _ fun s _ => clean_dvd T z s
    apply he
    refine h z.1 z.2 hn' hbox.2.1 hbox.2.2 (clean T z) (clean_pairwise z hlc)
      (weight_total hl h1 hw hd) (hdiv.trans (chain_interval htc z n hb)) ?_
    intro s hs
    obtain ⟨hne,lo,hi⟩ := hg s hs
    rw [hv] at lo hi
    exact ⟨clean_dvd ..,hd s hs,lo,hi,hne⟩

  intro h₁ h₂ h₃ S ε he _
  let e := 2+ε
  by_cases hsmall : (S.card:ℝ) < e^2 ∨ (S.card = 6 ∧ 12/5 ≤ e) ∨
      (S.card = 7 ∧ 21/8 ≤ e) ∨ (S.card = 8 ∧ 48/17 ≤ e)
  · obtain ⟨P,hp,c,hc⟩ := h₁ S e (by unfold e; linarith) hsmall
    exact ⟨P,hp,c,fun x y hz _ => hc x y hz⟩
  by_cases hcover : ∃ (k r : ℕ) (F : Fin k → MvPolynomial (Fin 2) ℤ),
      (∀ i, F i ≠ 0) ∧ 0 < r ∧
      (∀ s ∈ S, r ≤ ∑ i, if eval ![s.1,s.2] (F i) = 0 then 1 else (0:ℕ)) ∧
      ((∑ i, (F i).totalDegree : ℕ) : ℝ) ≤ e*r
  · obtain ⟨k,r,F,hf,hr,ho,hd⟩ := hcover
    obtain ⟨P,hp,c,hc⟩ := h₂ S e k r F hf hr ho hd
    exact ⟨P,hp,c,fun x y hz _ => hc x y hz⟩
  have yes : Claim S ε := by
    by_contra hno
    obtain ⟨T,L,w,_,hc,hl,hp,hw,hf⟩ := dense_profile (S:=S) (ε:=ε) he hno
    exact exclude_matching h₃ hc hl hp hw hf
  obtain ⟨P,hp,c,hc⟩ := yes
  refine ⟨P,hp,c,?_⟩
  intro x y hz hs
  have E : ((ht (x,y) : ℕ) : ℝ) = ((max |x| |y| : ℤ) : ℝ) := by
    exact_mod_cast height_eq (x,y)
  rw [← E]
  exact hc (x,y) hz hs


end OMA.R_mo_177743_R1_H1_R2
