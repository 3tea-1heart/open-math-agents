import OMAStatements.S_mo_492477

open OMA.S_mo_492477

private def wproj {p : ℕ} [Fact p.Prime] (S : WeightedSS p) (r : ℕ) (s t : ℤ) :
    S.E r s t →ₗ[ZMod p] S.E r s t :=
  -∑ c : (ZMod p)ˣ, ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • S.act c r s t

private lemma wproj_apply {p : ℕ} [Fact p.Prime] (S : WeightedSS p) (r : ℕ) (s t : ℤ) (x : S.E r s t) :
    wproj S r s t x = -∑ c : (ZMod p)ˣ, ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • S.act c r s t x := by
  simp only [wproj, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply]

private lemma card_units_zmod_prime {p : ℕ} [Fact p.Prime] :
    ((Fintype.card (ZMod p)ˣ : ℕ) : ZMod p) = -1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

private lemma hasWeight_wproj {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : WeightedSS p)
    (r : ℕ) (s t : ℤ) (x : S.E r s t) :
    HasWeight S 1 (wproj S r s t x) := by
  intro d
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hval : ((1 : ZMod (p - 1)).val) = 1 := by
    have : Fact (1 < p - 1) := ⟨by omega⟩
    exact ZMod.val_one (p - 1)
  rw [hval, pow_one, wproj_apply, map_neg, map_sum, smul_neg, Finset.smul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft d⁻¹)]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Equiv.coe_mulLeft, map_smul, ← S.act_mul, mul_inv_rev, inv_inv, Units.val_mul]
  have hc : d * (d⁻¹ * c) = c := by group
  rw [hc, mul_comm, mul_smul]

private lemma wproj_eq_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : WeightedSS p)
    {r : ℕ} {s t : ℤ} {x : S.E r s t} (hx : HasWeight S 1 x) :
    wproj S r s t x = x := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hval : ((1 : ZMod (p - 1)).val) = 1 := by
    have : Fact (1 < p - 1) := ⟨by omega⟩
    exact ZMod.val_one (p - 1)
  rw [wproj_apply]
  have hsum : (∑ c : (ZMod p)ˣ, ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • S.act c r s t x) =
      ∑ _c : (ZMod p)ˣ, x := by
    apply Finset.sum_congr rfl
    intro c _
    rw [hx c, hval, pow_one, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p),
    card_units_zmod_prime, neg_one_smul, neg_neg]

private lemma wproj_d {p : ℕ} [Fact p.Prime] (S : WeightedSS p) (r : ℕ) (s t s' t' : ℤ)
    (hs : s' = s + (r : ℤ)) (ht : t' = t - (r : ℤ) + 1) (x : S.E r s t) :
    wproj S r s' t' (S.d r s t s' t' hs ht x) = S.d r s t s' t' hs ht (wproj S r s t x) := by
  rw [wproj_apply, wproj_apply, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul, S.act_d c r s t s' t' hs ht x]

private lemma wproj_proj {p : ℕ} [Fact p.Prime] (S : WeightedSS p) (r : ℕ) (s t : ℤ) (hr : 2 ≤ r)
    (x : LinearMap.ker (S.d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl)) :
    wproj S (r + 1) s t (S.proj r s t hr x) =
      S.proj r s t hr ⟨wproj S r s t x.1, by
        rw [LinearMap.mem_ker, ← wproj_d S r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl x.1,
          LinearMap.mem_ker.mp x.2, map_zero]⟩ := by
  rw [wproj_apply]
  have h1 : (∑ c : (ZMod p)ˣ, ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • S.act c (r + 1) s t (S.proj r s t hr x)) =
      S.proj r s t hr (∑ c : (ZMod p)ˣ, ((c⁻¹ : (ZMod p)ˣ) : ZMod p) •
        (⟨S.act c r s t x.1, by
          rw [LinearMap.mem_ker, ← S.act_d c r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl x.1,
            LinearMap.mem_ker.mp x.2, map_zero]⟩ :
          LinearMap.ker (S.d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul, S.act_proj c r s t hr x]
  rw [h1, ← map_neg]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_neg, AddSubmonoidClass.coe_finsetSum]
  dsimp only
  rw [wproj_apply]
  congr 1

private lemma hasWeight_d {p : ℕ} (S : WeightedSS p) {w : ZMod (p - 1)}
    {r : ℕ} {s t s' t' : ℤ} (hs : s' = s + (r : ℤ)) (ht : t' = t - (r : ℤ) + 1)
    {x : S.E r s t} (hx : HasWeight S w x) :
    HasWeight S w (S.d r s t s' t' hs ht x) := by
  intro c
  rw [S.act_d, hx c, map_smul]

private lemma hasWeight_proj {p : ℕ} (S : WeightedSS p) {w : ZMod (p - 1)}
    {r : ℕ} {s t : ℤ} (hr : 2 ≤ r)
    {x : LinearMap.ker (S.d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl)} (hx : HasWeight S w x.1) :
    HasWeight S w (S.proj r s t hr x) := by
  intro c
  rw [S.act_proj c r s t hr x, ← map_smul]
  congr 1
  exact Subtype.ext (hx c)

private lemma hasWeight_toPage {p : ℕ} (S : WeightedSS p) (s : ℤ)
    (r : ℕ) (hr : 2 ≤ r) {y : S.E 2 s 0} (hy : HasWeight S 1 y) :
    HasWeight S 1 (toPage S.toFirstQuadrantSS s r hr y) := by
  match r, hr with
  | 2, _ => exact hy
  | r + 3, _ =>
    exact hasWeight_proj S (by omega) (hasWeight_toPage S s (r + 2) (by omega) hy)

private lemma hasWeight_survives {p : ℕ} (S : WeightedSS p) (s t : ℤ)
    {r : ℕ} {x : S.E 2 s t} {xr : S.E r s t}
    (hsurv : SurvivesTo S.toFirstQuadrantSS s t r x xr) (hx : HasWeight S 1 x) :
    HasWeight S 1 xr := by
  induction hsurv with
  | base _ => exact hx
  | step hr _ hker ih => exact hasWeight_proj S hr (ih hx)

private lemma weight1_vanish_page {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : WeightedSS p)
    (s t : ℤ) (h2 : ∀ x : S.E 2 s t, HasWeight S 1 x → x = 0) :
    ∀ r : ℕ, 2 ≤ r → ∀ x : S.E r s t, HasWeight S 1 x → x = 0 := by
  intro r hr
  match r, hr with
  | 2, _ => exact h2
  | r + 3, _ =>
    intro x hx
    obtain ⟨z, hz⟩ := S.proj_surj (r + 2) s t (by omega) x
    have hzw : wproj S (r + 2) s t z.1 ∈
        LinearMap.ker (S.d (r + 2) s t (s + ((r + 2 : ℕ) : ℤ)) (t - ((r + 2 : ℕ) : ℤ) + 1) rfl rfl) := by
      rw [LinearMap.mem_ker, ← wproj_d S (r + 2) s t _ _ rfl rfl z.1,
        LinearMap.mem_ker.mp z.2, map_zero]
    have hproj : S.proj (r + 2) s t (by omega) ⟨wproj S (r + 2) s t z.1, hzw⟩ = x := by
      rw [← wproj_proj S (r + 2) s t (by omega) z, hz, wproj_eq_self hp2 S hx]
    have hzero : wproj S (r + 2) s t z.1 = 0 :=
      weight1_vanish_page hp2 S s t h2 (r + 2) (by omega) _ (hasWeight_wproj hp2 S (r + 2) s t z.1)
    rw [← hproj]
    have : (⟨wproj S (r + 2) s t z.1, hzw⟩ :
        LinearMap.ker (S.d (r + 2) s t (s + ((r + 2 : ℕ) : ℤ)) (t - ((r + 2 : ℕ) : ℤ) + 1) rfl rfl)) = 0 :=
      Subtype.ext hzero
    rw [this, map_zero]

private lemma weight1_span_page {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : WeightedSS p)
    (s t : ℤ) (gen : S.E 2 s t)
    (h2 : ∀ x : S.E 2 s t, HasWeight S 1 x → ∃ c : ZMod p, x = c • gen)
    {r : ℕ} {gen_r : S.E r s t} (hsurv : SurvivesTo S.toFirstQuadrantSS s t r gen gen_r) :
    ∀ x : S.E r s t, HasWeight S 1 x → ∃ c : ZMod p, x = c • gen_r := by
  induction hsurv with
  | base _ => exact h2
  | @step r hr _ gen_r _ hker ih =>
    intro x hx
    obtain ⟨z, hz⟩ := S.proj_surj r s t hr x
    have hzw : wproj S r s t z.1 ∈
        LinearMap.ker (S.d r s t (s + (r : ℤ)) (t - (r : ℤ) + 1) rfl rfl) := by
      rw [LinearMap.mem_ker, ← wproj_d S r s t _ _ rfl rfl z.1,
        LinearMap.mem_ker.mp z.2, map_zero]
    have hproj : S.proj r s t hr ⟨wproj S r s t z.1, hzw⟩ = x := by
      rw [← wproj_proj S r s t hr z, hz, wproj_eq_self hp2 S hx]
    obtain ⟨c, hc⟩ := ih h2 (wproj S r s t z.1) (hasWeight_wproj hp2 S r s t z.1)
    refine ⟨c, ?_⟩
    rw [← hproj, ← map_smul]
    congr 1
    exact Subtype.ext hc

private lemma weight1_arith_kill {p k : ℕ} (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    {r : ℕ} (_hr_lo : 2 ≤ r) (_hr_hi : r ≤ 2 * k * p + 1) (hr_ne : r ≠ 2 * k * (p - 1) + 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hmod : ((a + b : ℕ) : ZMod (p - 1)) = 1)
    (hs : (a : ℤ) * (2 * k + 1) ≤ (2 * k * p + 2 : ℤ) - r)
    (ht : (b : ℤ) * (2 * k) ≤ (r : ℤ) - 1) : False := by
  have hp1 : 2 ≤ p - 1 := by omega
  have hab_ge : p ≤ a + b := by
    have hsub : ((a + b : ℕ) - 1) % (p - 1) = 0 := by
      have h1 : (((a + b - 1 : ℕ) : ZMod (p - 1))) = 0 := by
        have hab1 : 1 ≤ a + b := by omega
        rw [Nat.cast_sub hab1, hmod, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff (a + b - 1) (p - 1)).mp h1 |> Nat.mod_eq_zero_of_dvd
    have hpos : 0 < a + b - 1 := by omega
    have hdvd : p - 1 ∣ a + b - 1 := Nat.dvd_of_mod_eq_zero hsub
    have hge : p - 1 ≤ a + b - 1 := Nat.le_of_dvd hpos hdvd
    omega
  have hsum : (a : ℤ) * (2 * k + 1) + (b : ℤ) * (2 * k) ≤ (2 * k * p + 1 : ℤ) := by linarith
  have hmul : (p : ℤ) * (2 * k) ≤ ((a + b : ℕ) : ℤ) * (2 * k) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab_ge) (by positivity)
  have hsum_nat : 2 * k * (a + b) + a ≤ 2 * k * p + 1 := by
    have : (a : ℤ) * (2 * k + 1) + (b : ℤ) * (2 * k) = 2 * k * (a + b : ℕ) + a := by push_cast; ring
    linarith
  have hab_eq : a + b = p := by nlinarith
  have ha_eq : a = 1 := by nlinarith
  have hb_eq : b = p - 1 := by omega
  subst ha_eq hb_eq
  have hr_eq : (r : ℤ) = ((2 * k * (p - 1) + 1 : ℕ) : ℤ) := by
    have hp_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
    push_cast at hs ht ⊢
    rw [hp_cast] at ht ⊢
    linarith
  exact hr_ne (Int.ofNat.inj hr_eq)

private lemma weight1_arith_out {p k : ℕ} (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    {r : ℕ} (hr_lo : 2 ≤ r) (_hr_hi : r ≤ 2 * k * (p - 1))
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hmod : ((a + b : ℕ) : ZMod (p - 1)) = 1)
    (hs : (a : ℤ) * (2 * k + 1) ≤ (2 * k + 1 : ℤ) + r)
    (ht : (b : ℤ) * (2 * k) ≤ (2 * k * (p - 1) : ℤ) - r + 1)
    (hnot2 : ¬ (a = 2 ∧ (2 * k + 1 : ℤ) + r = 2 * (2 * k + 1))) : False := by
  have hp1 : 2 ≤ p - 1 := by omega
  have hab_ge : p ≤ a + b := by
    have h1 : (((a + b - 1 : ℕ) : ZMod (p - 1))) = 0 := by
      have hab1 : 1 ≤ a + b := by omega
      rw [Nat.cast_sub hab1, hmod, Nat.cast_one, sub_self]
    have hdvd : p - 1 ∣ a + b - 1 := (ZMod.natCast_eq_zero_iff (a + b - 1) (p - 1)).mp h1
    have hge : p - 1 ≤ a + b - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hp_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
  have hsum : (a : ℤ) * (2 * k + 1) + (b : ℤ) * (2 * k) ≤ (2 * k * p + 2 : ℤ) := by
    linarith
  have hsum_nat : 2 * k * (a + b) + a ≤ 2 * k * p + 2 := by
    have : (a : ℤ) * (2 * k + 1) + (b : ℤ) * (2 * k) = 2 * k * (a + b : ℕ) + a := by push_cast; ring
    linarith
  have hab_eq : a + b = p := by nlinarith
  have ha_le : a ≤ 2 := by nlinarith
  have hb_lt : b < p - 1 := by
    by_contra hge
    push Not at hge
    have : (p - 1 : ℤ) * (2 * k) ≤ (b : ℤ) * (2 * k) := by
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith
  have ha_eq : a = 2 := by omega
  have hb_eq : b = p - 2 := by omega
  subst ha_eq hb_eq
  have hcast2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := Nat.cast_sub (by omega)
  have hs_eq : (2 * k + 1 : ℤ) + r = 2 * (2 * k + 1) := by
    push_cast at hs ht
    rw [hcast2] at ht
    linarith
  exact hnot2 ⟨rfl, hs_eq⟩

private lemma toPage_step {p : ℕ} (S : FirstQuadrantSS p) (s : ℤ)
    (r : ℕ) (hr : 2 ≤ r) (y : S.E 2 s 0) :
    toPage S s (r + 1) (by omega) y =
      S.proj r s 0 hr ⟨toPage S s r hr y, by
        have := S.first_quad r (s + (r : ℤ)) (0 - (r : ℤ) + 1) (Or.inr (by omega))
        exact Subsingleton.elim _ _⟩ := by
  match r, hr with
  | 2, _ => rfl
  | r + 3, _ => rfl

private lemma toPage_map {p : ℕ} {S T : FirstQuadrantSS p} (φ : SSMorph S T) (s : ℤ)
    (r : ℕ) (hr : 2 ≤ r) (y : S.E 2 s 0) :
    φ.map r s 0 (toPage S s r hr y) = toPage T s r hr (φ.map 2 s 0 y) := by
  match r, hr with
  | 2, _ => rfl
  | r + 3, _ =>
    rw [toPage_step S s (r + 2) (by omega) y, toPage_step T s (r + 2) (by omega) (φ.map 2 s 0 y),
      φ.map_proj]
    congr 1
    exact Subtype.ext (toPage_map φ s (r + 2) (by omega) y)

private lemma survives_map {p : ℕ} {S T : FirstQuadrantSS p} (φ : SSMorph S T) (s t : ℤ)
    {r : ℕ} {x : S.E 2 s t} {xr : S.E r s t}
    (hsurv : SurvivesTo S s t r x xr) :
    SurvivesTo T s t r (φ.map 2 s t x) (φ.map r s t xr) := by
  induction hsurv with
  | base _ => exact SurvivesTo.base _
  | @step r hr _ xr _ hker ih =>
    rw [φ.map_proj]
    exact SurvivesTo.step hr ih (by
      rw [LinearMap.mem_ker, ← φ.map_d, LinearMap.mem_ker.mp hker, map_zero])

private lemma toPage_ne_zero_of_no_kill {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : WeightedSS p)
    (s : ℤ) (y : S.E 2 s 0) (hyw : HasWeight S 1 y) (hyne : y ≠ 0)
    (r : ℕ) (hr : 2 ≤ r)
    (hno : ∀ q : ℕ, 2 ≤ q → q < r →
      ∀ (s' t' : ℤ), s = s' + q → (0 : ℤ) = t' - q + 1 →
        ∀ x : S.E 2 s' t', HasWeight S 1 x → x = 0) :
    toPage S.toFirstQuadrantSS s r hr y ≠ 0 := by
  match r, hr with
  | 2, _ => exact hyne
  | r + 3, _ =>
    rw [toPage_step S.toFirstQuadrantSS s (r + 2) (by omega) y]
    intro h0
    obtain ⟨s', t', hs, ht, w, hw⟩ := (S.proj_ker (r + 2) s 0 (by omega) _).mp h0
    have hww : S.d (r + 2) s' t' s 0 hs ht (wproj S (r + 2) s' t' w) =
        toPage S.toFirstQuadrantSS s (r + 2) (by omega) y := by
      rw [← wproj_d S (r + 2) s' t' s 0 hs ht w, hw,
        wproj_eq_self hp2 S (hasWeight_toPage S s (r + 2) (by omega) hyw)]
    have hw0 : wproj S (r + 2) s' t' w = 0 :=
      weight1_vanish_page hp2 S s' t' (hno (r + 2) (by omega) (by omega) s' t' hs ht)
        (r + 2) (by omega) _ (hasWeight_wproj hp2 S (r + 2) s' t' w)
    rw [hw0, map_zero] at hww
    exact toPage_ne_zero_of_no_kill hp2 S s y hyw hyne (r + 2) (by omega)
      (fun q hq1 hq2 => hno q hq1 (by omega)) hww.symm

private lemma toPage_eq_zero_back {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : WeightedSS p)
    (s : ℤ) (y : S.E 2 s 0) (hyw : HasWeight S 1 y)
    {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hle : r₁ ≤ r₂)
    (hzero : toPage S.toFirstQuadrantSS s r₂ (by omega) y = 0)
    (hno : ∀ q : ℕ, r₁ ≤ q → q < r₂ →
      ∀ (s' t' : ℤ), s = s' + q → (0 : ℤ) = t' - q + 1 →
        ∀ x : S.E 2 s' t', HasWeight S 1 x → x = 0) :
    toPage S.toFirstQuadrantSS s r₁ hr₁ y = 0 := by
  by_cases heq : r₁ = r₂
  · subst heq; exact hzero
  · have hlt : r₁ < r₂ := Nat.lt_of_le_of_ne hle heq
    obtain ⟨m, rfl⟩ : ∃ m, r₂ = m + 1 := ⟨r₂ - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    have hstep : S.proj m s 0 hm ⟨toPage S.toFirstQuadrantSS s m hm y, by
        have := S.first_quad m (s + m) (0 - m + 1) (Or.inr (by omega))
        exact Subsingleton.elim _ _⟩ = 0 := by
      rw [← toPage_step S.toFirstQuadrantSS s m hm y]
      exact hzero
    obtain ⟨s', t', hs, ht, w, hw⟩ := (S.proj_ker m s 0 hm _).mp hstep
    have hww : S.d m s' t' s 0 hs ht (wproj S m s' t' w) =
        toPage S.toFirstQuadrantSS s m hm y := by
      rw [← wproj_d S m s' t' s 0 hs ht w, hw,
        wproj_eq_self hp2 S (hasWeight_toPage S s m hm hyw)]
    have hw0 : wproj S m s' t' w = 0 :=
      weight1_vanish_page hp2 S s' t' (hno m (by omega) (by omega) s' t' hs ht)
        m hm _ (hasWeight_wproj hp2 S m s' t' w)
    rw [hw0, map_zero] at hww
    exact toPage_eq_zero_back hp2 S s y hyw hr₁ (by omega) hww.symm
      (fun q hq1 hq2 => hno q hq1 (by omega))

private lemma survives_of_no_out {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (S : WeightedSS p)
    (s t : ℤ) (gen : S.E 2 s t) (hgenw : HasWeight S 1 gen)
    (r : ℕ) (hr : 2 ≤ r)
    (hno : ∀ q : ℕ, 2 ≤ q → q < r →
      ∀ (s' t' : ℤ), s' = s + q → t' = t - q + 1 →
        ∀ x : S.E 2 s' t', HasWeight S 1 x → x = 0) :
    ∃ gen_r : S.E r s t, SurvivesTo S.toFirstQuadrantSS s t r gen gen_r := by
  match r, hr with
  | 2, _ => exact ⟨gen, SurvivesTo.base gen⟩
  | r + 3, _ =>
    obtain ⟨gen_r, hsurv⟩ := survives_of_no_out hp2 S s t gen hgenw (r + 2) (by omega)
      (fun q hq1 hq2 => hno q hq1 (by omega))
    have hker : gen_r ∈ LinearMap.ker (S.d (r + 2) s t (s + (r + 2 : ℕ)) (t - (r + 2 : ℕ) + 1) rfl rfl) := by
      rw [LinearMap.mem_ker]
      exact weight1_vanish_page hp2 S _ _ (hno (r + 2) (by omega) (by omega) _ _ rfl rfl)
        (r + 2) (by omega) _ (hasWeight_d S rfl rfl (hasWeight_survives S s t hsurv hgenw))
    exact ⟨S.proj (r + 2) s t (by omega) ⟨gen_r, hker⟩, SurvivesTo.step (by omega) hsurv hker⟩

theorem OMA.solution : type_of% @OMA.S_mo_492477.main := by
  intro p k hp hp2 hk S gen y hgenw hyw hyne hσ hsparse hspan
  have : Fact p.Prime := hp
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  have hp_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
  let r₀ : ℕ := 2 * k * (p - 1) + 1
  let s₀ : ℤ := 2 * (k : ℤ) + 1
  let t₀ : ℤ := 2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ)
  let degY : ℤ := 2 * (k : ℤ) * (p : ℤ) + 2
  have hr₀_ge : 2 ≤ r₀ := by
    have h1 : 1 ≤ 2 * k * (p - 1) := by
      have : 1 ≤ p - 1 := by omega
      nlinarith
    dsimp [r₀]; omega
  have hr₀_lt : r₀ < 2 * k * p + 2 := by
    have : 2 * k * (p - 1) < 2 * k * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    dsimp [r₀]; omega
  have hno_kill : ∀ q : ℕ, 2 ≤ q → q ≤ 2 * k * p + 1 → q ≠ r₀ →
      ∀ (s' t' : ℤ), degY = s' + q → (0 : ℤ) = t' - q + 1 →
        ∀ x : S.E 2 s' t', HasWeight S 1 x → x = 0 := by
    intro q hq1 hq2 hqne s' t' hs' ht' x hxw
    by_contra hxne
    have hq_le_z : (q : ℤ) ≤ 2 * (k : ℤ) * (p : ℤ) + 1 := by exact_mod_cast hq2
    have hs_pos : 0 < s' := by dsimp [degY] at hs'; linarith
    have ht_pos : 0 < t' := by omega
    obtain ⟨a, b, ha, hb, hmod, hle1, hle2, _⟩ := hsparse s' t' hs_pos ht_pos x hxw hxne
    dsimp [degY] at hs'
    exact weight1_arith_kill hp3 hk hq1 hq2 hqne ha hb hmod (by linarith) (by linarith)
  have hno_out : ∀ q : ℕ, 2 ≤ q → q < r₀ →
      ∀ (s' t' : ℤ), s' = s₀ + q → t' = t₀ - q + 1 →
        ∀ x : S.E 2 s' t', HasWeight S 1 x → x = 0 := by
    intro q hq1 hq2 s' t' hs' ht' x hxw
    by_contra hxne
    have hq_le : q ≤ 2 * k * (p - 1) := by dsimp [r₀] at hq2; omega
    have hq_le_z : (q : ℤ) ≤ 2 * (k : ℤ) * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hq_le
    have hs_pos : 0 < s' := by dsimp [s₀] at hs'; linarith
    have ht_pos : 0 < t' := by dsimp [t₀] at ht'; linarith
    obtain ⟨a, b, ha, hb, hmod, hle1, hle2, hnot2⟩ := hsparse s' t' hs_pos ht_pos x hxw hxne
    dsimp [s₀] at hs'
    dsimp [t₀] at ht'
    exact weight1_arith_out hp3 hk hq1 hq_le ha hb hmod (by linarith) (by rw [hp_cast] at ht'; linarith)
      (by rintro ⟨ha2, hs2⟩; exact hnot2 ⟨ha2, by linarith⟩)
  have hynz : toPage S.toFirstQuadrantSS degY r₀ hr₀_ge y ≠ 0 :=
    toPage_ne_zero_of_no_kill hp2 S degY y hyw hyne r₀ hr₀_ge
      (fun q hq1 hq2 => hno_kill q hq1 (by omega) (by omega))
  have hykill : toPage S.toFirstQuadrantSS degY (r₀ + 1) (by omega) y = 0 :=
    toPage_eq_zero_back hp2 S degY y hyw (r₂ := 2 * k * p + 2) (by omega) (by omega) hσ
      (fun q hq1 hq2 => hno_kill q (by omega) (by omega) (by omega))
  have hstep0 : S.proj r₀ degY 0 hr₀_ge ⟨toPage S.toFirstQuadrantSS degY r₀ hr₀_ge y, by
      have := S.first_quad r₀ (degY + r₀) (0 - r₀ + 1) (Or.inr (by omega))
      exact Subsingleton.elim _ _⟩ = 0 := by
    rw [← toPage_step S.toFirstQuadrantSS degY r₀ hr₀_ge y]
    exact hykill
  obtain ⟨s', t', hs', ht', w, hw⟩ := (S.proj_ker r₀ degY 0 hr₀_ge _).mp hstep0
  have hs'_eq : s' = s₀ := by
    dsimp [degY, s₀, r₀] at hs' ⊢
    rw [hp_cast] at hs'
    linarith
  have ht'_eq : t' = t₀ := by
    dsimp [t₀, r₀] at ht' ⊢
    rw [hp_cast] at ht' ⊢
    linarith
  subst s' t'
  have hw_d : S.d r₀ s₀ t₀ degY 0 hs' ht' (wproj S r₀ s₀ t₀ w) =
      toPage S.toFirstQuadrantSS degY r₀ hr₀_ge y := by
    rw [← wproj_d S r₀ s₀ t₀ degY 0 hs' ht' w, hw,
      wproj_eq_self hp2 S (hasWeight_toPage S degY r₀ hr₀_ge hyw)]
  obtain ⟨gen_r, hsurv⟩ := survives_of_no_out hp2 S s₀ t₀ gen hgenw r₀ hr₀_ge hno_out
  obtain ⟨lam, hlam⟩ := weight1_span_page hp2 S s₀ t₀ gen hspan hsurv
    (wproj S r₀ s₀ t₀ w) (hasWeight_wproj hp2 S r₀ s₀ t₀ w)
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hlam
    rw [hlam, map_zero] at hw_d
    exact hynz hw_d.symm
  refine ⟨Units.mk0 lam⁻¹ (inv_ne_zero hlam_ne), gen_r, hsurv, ?_, ?_⟩
  · change S.d r₀ s₀ t₀ degY 0 hs' ht' gen_r = lam⁻¹ • toPage S.toFirstQuadrantSS degY r₀ hr₀_ge y
    rw [← hw_d, hlam, map_smul, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
  · intro T φ
    refine ⟨φ.map r₀ s₀ t₀ gen_r, survives_map φ s₀ t₀ hsurv, ?_⟩
    rw [← φ.map_d r₀ s₀ t₀ degY 0 hs' ht' gen_r]
    have hd_eq : S.d r₀ s₀ t₀ degY 0 hs' ht' gen_r =
        lam⁻¹ • toPage S.toFirstQuadrantSS degY r₀ hr₀_ge y := by
      rw [← hw_d, hlam, map_smul, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    change φ.map r₀ degY 0 (S.d r₀ s₀ t₀ degY 0 hs' ht' gen_r) =
      lam⁻¹ • toPage T degY r₀ hr₀_ge (φ.map 2 degY 0 y)
    rw [hd_eq, map_smul, toPage_map φ degY r₀ hr₀_ge y]
