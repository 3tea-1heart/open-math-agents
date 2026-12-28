import OMAStatements.S_mo_330850

/-!
Proof of `mo-330850`: Serre's profinite-equivalence phenomenon for `G_2, G_8` and the
non-profinite homotopy gap / abelian rigidity for `ℤ` and `ℤ̂`.
-/

namespace OMA.P_mo_330850

open OMA.S_mo_330850

/-- Divisibility test via prime-power factors. -/
private lemma dvd_of_forall_prime_pow_dvd {d k : ℕ} (hd : d ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ^ d.factorization q ∣ k) : d ∣ k := by
  by_cases hk : k = 0
  · subst hk; exact dvd_zero d
  · rw [← Nat.factorization_le_iff_dvd hd hk]
    intro q
    by_cases hq : q.Prime
    · exact (hq.pow_dvd_iff_le_factorization hk).mp (h q hq)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- `Nat.ModEq` from congruence modulo every prime-power divisor. -/
private lemma modEq_of_forall_prime_pow {d x y : ℕ} (hd : d ≠ 0)
    (h : ∀ q : ℕ, q.Prime → x ≡ y [MOD q ^ d.factorization q]) : x ≡ y [MOD d] := by
  rcases le_total x y with hxy | hyx
  · rw [Nat.modEq_iff_dvd' hxy]
    exact dvd_of_forall_prime_pow_dvd hd fun q hq =>
      (Nat.modEq_iff_dvd' hxy).mp (h q hq)
  · symm
    rw [Nat.modEq_iff_dvd' hyx]
    exact dvd_of_forall_prime_pow_dvd hd fun q hq =>
      (Nat.modEq_iff_dvd' hyx).mp (h q hq).symm

/-- Build a natural number congruent to `c q` modulo `q ^ n.factorization q` for every prime `q`. -/
private def crtAux (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h2 : n < 2 then 0
  else
    let p := n.minFac
    let e := n.factorization p
    let a := p ^ e
    let b := n / a
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
    have hcop : a.Coprime b := by
      have hnotdvd : ¬ p ∣ b := Nat.not_dvd_ordCompl hp (by omega)
      exact (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left e
    have _ : b < n := by
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
      have ha_ge : 2 ≤ a := le_trans hp.two_le (Nat.le_self_pow he_pos.ne' p)
      exact Nat.div_lt_self (by omega) ha_ge
    (Nat.chineseRemainder hcop (c p) (crtAux c b)).1
termination_by n
decreasing_by exact ‹b < n›

private lemma crtAux_modEq (c : ℕ → ℕ) :
    ∀ n : ℕ, 0 < n → ∀ q : ℕ, q.Prime → crtAux c n ≡ c q [MOD q ^ n.factorization q] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn q hq
    by_cases h2 : n < 2
    · have h1 : n = 1 := by omega
      subst h1
      rw [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero]
      exact Nat.modEq_one
    · have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      set p := n.minFac
      set e := n.factorization p
      set a := p ^ e
      set b := n / a
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
      have ha_ge : 2 ≤ a := le_trans hp.two_le (Nat.le_self_pow he_pos.ne' p)
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
      have hnotdvd : ¬ p ∣ b := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : a.Coprime b := (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left e
      have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) (by omega)
      have hb_lt : b < n := Nat.div_lt_self (by omega) ha_ge
      have hdef : crtAux c n = (Nat.chineseRemainder hcop (c p) (crtAux c b)).1 := by
        rw [crtAux.eq_1]; simp [h2, p, e, a, b]
      have hspec := (Nat.chineseRemainder hcop (c p) (crtAux c b)).2
      rw [hdef]
      by_cases hqp : q = p
      · subst hqp; exact hspec.1
      · have hfac_eq : n.factorization q = b.factorization q := by
          have hmul : a * b = n := Nat.mul_div_cancel' ha_dvd
          have hb_ne : b ≠ 0 := hb_pos.ne'
          have ha_ne : a ≠ 0 := by omega
          have h1 : n.factorization q = a.factorization q + b.factorization q := by
            rw [← hmul, Nat.factorization_mul ha_ne hb_ne]; simp
          have h2' : a.factorization q = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd]
            · simp
            · intro hq_dvd
              exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd)
          omega
        rw [hfac_eq]
        have hdvd_b : q ^ b.factorization q ∣ b := Nat.ordProj_dvd b q
        exact (hspec.2.of_dvd hdvd_b).trans (ih b hb_lt hb_pos q hq)

/-- Build a `ZHat` element matching `c q` modulo `q ^ v_q(n)` for every prime `q`. -/
private def mkZHat (c : ℕ → ℕ) : ZHat where
  val n := (crtAux c n.val : ZMod n.val)
  compat d n hd := by
    rw [map_natCast]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    apply modEq_of_forall_prime_pow d.pos.ne'
    intro q hq
    have hle : d.val.factorization q ≤ n.val.factorization q :=
      (Nat.factorization_le_iff_dvd d.pos.ne' n.pos.ne').mpr hd q
    have hpow_dvd : q ^ d.val.factorization q ∣ q ^ n.val.factorization q :=
      Nat.pow_dvd_pow q hle
    exact ((crtAux_modEq c n.val n.pos q hq).of_dvd hpow_dvd).trans
      (crtAux_modEq c d.val d.pos q hq).symm

/-- ZHat extensionality. -/
private lemma zhat_ext {a b : ZHat} (h : ∀ n : ℕ+, a.val n = b.val n) : a = b := by
  cases a; cases b; congr 1; funext n; exact h n

/-- `SemiZ11` extensionality. -/
private lemma semi_ext {a : (ZMod 11)ˣ} {g h : SemiZ11 a} (hx : g.x = h.x) (hk : g.k = h.k) :
    g = h := by
  cases g; cases h; simp_all

/-- `SemiZ11Hat` extensionality. -/
private lemma semiHat_ext {a : (ZMod 11)ˣ} {g h : SemiZ11Hat a} (hx : g.x = h.x) (hz : g.z = h.z) :
    g = h := by
  cases g; cases h; simp_all

/-- `SemiZ11` multiplication simp helper. -/
private lemma semi_mul_x {a : (ZMod 11)ˣ} (g h : SemiZ11 a) :
    (g * h).x = g.x + ((a ^ g.k : (ZMod 11)ˣ) : ZMod 11) * h.x := rfl

private lemma semi_mul_k {a : (ZMod 11)ˣ} (g h : SemiZ11 a) :
    (g * h).k = g.k + h.k := rfl

private lemma semi_one_x {a : (ZMod 11)ˣ} : (1 : SemiZ11 a).x = 0 := rfl
private lemma semi_one_k {a : (ZMod 11)ˣ} : (1 : SemiZ11 a).k = 0 := rfl

private lemma semi_inv_x {a : (ZMod 11)ˣ} (g : SemiZ11 a) :
    g⁻¹.x = -(((a ^ (-g.k) : (ZMod 11)ˣ) : ZMod 11) * g.x) := rfl

private lemma semi_inv_k {a : (ZMod 11)ˣ} (g : SemiZ11 a) :
    g⁻¹.k = -g.k := rfl

private lemma semi_pow_k {a : (ZMod 11)ˣ} (g : SemiZ11 a) (n : ℕ) :
    (g ^ n).k = (n : ℤ) * g.k := by
  induction n with
  | zero => simp [semi_one_k]
  | succ n ih => rw [pow_succ, semi_mul_k, ih]; push_cast; ring

private lemma semi_zpow_k {a : (ZMod 11)ˣ} (g : SemiZ11 a) (n : ℤ) :
    (g ^ n).k = n * g.k := by
  cases n with
  | ofNat m => simpa using semi_pow_k g m
  | negSucc m =>
    rw [zpow_negSucc, semi_inv_k, semi_pow_k, Int.negSucc_eq]
    push_cast; ring

private lemma semi_pow_zero_k {a : (ZMod 11)ˣ} (x : ZMod 11) (n : ℕ) :
    ((⟨x, 0⟩ : SemiZ11 a) ^ n) = ⟨(n : ZMod 11) * x, 0⟩ := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply semi_ext
    · simp [semi_mul_x]; ring
    · simp [semi_mul_k]

private lemma semi_zpow_one_k {a : (ZMod 11)ˣ} (k : ℤ) :
    ((⟨0, 1⟩ : SemiZ11 a) ^ k) = ⟨0, k⟩ := by
  have hnat : ∀ n : ℕ, ((⟨0, 1⟩ : SemiZ11 a) ^ n) = ⟨0, n⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      apply semi_ext
      · simp [semi_mul_x]
      · simp [semi_mul_k]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    apply semi_ext
    · simp [semi_inv_x]
    · simp [semi_inv_k]; omega

private lemma semi_decomp {a : (ZMod 11)ˣ} (g : SemiZ11 a) :
    g = (⟨1, 0⟩ : SemiZ11 a) ^ g.x.val * (⟨0, 1⟩ : SemiZ11 a) ^ g.k := by
  rw [semi_pow_zero_k, semi_zpow_one_k]
  apply semi_ext
  · simp [semi_mul_x, ZMod.natCast_zmod_val]
  · simp [semi_mul_k]

private lemma semi_conj {a : (ZMod 11)ˣ} (g : SemiZ11 a) (y : ZMod 11) :
    g * ⟨y, 0⟩ * g⁻¹ = ⟨((a ^ g.k : (ZMod 11)ˣ) : ZMod 11) * y, 0⟩ := by
  apply semi_ext
  · simp [semi_mul_x, semi_mul_k, semi_inv_x]
  · simp [semi_mul_k, semi_inv_k]

/-- Pillar 1: `G_2 ≇ G_8`. -/
private lemma pillar1 : IsEmpty (SemiZ11 unit2 ≃* SemiZ11 unit8) := by
  refine ⟨fun φ => ?_⟩
  have h11 : (⟨1, 0⟩ : SemiZ11 unit2) ^ 11 = 1 := by
    rw [semi_pow_zero_k]
    apply semi_ext
    · change ((11 : ℕ) : ZMod 11) * 1 = 0; decide
    · rfl
  have hy_k : (φ ⟨1, 0⟩).k = 0 := by
    have hp : (φ ⟨1, 0⟩) ^ 11 = 1 := by rw [← map_pow, h11, map_one]
    have hk := congrArg SemiZ11.k hp
    rw [semi_pow_k, semi_one_k] at hk
    omega
  set y := (φ ⟨1, 0⟩).x with hy_def
  have hφ10 : φ ⟨1, 0⟩ = ⟨y, 0⟩ := semi_ext rfl hy_k
  have hy_ne : y ≠ 0 := by
    intro h0
    have heq : φ ⟨1, 0⟩ = φ 1 := by rw [hφ10, h0, map_one]; rfl
    have hx := congrArg SemiZ11.x (φ.injective heq)
    change (1 : ZMod 11) = 0 at hx
    exact absurd hx (by decide)
  set l := (φ ⟨0, 1⟩).k with hl_def
  have hφ_k : ∀ g : SemiZ11 unit2, (φ g).k = g.k * l := by
    intro g
    conv_lhs => rw [semi_decomp g]
    rw [map_mul, map_pow, map_zpow, semi_mul_k, semi_pow_k, semi_zpow_k, hy_k, ← hl_def]
    ring
  obtain ⟨g0, hg0⟩ := φ.surjective ⟨0, 1⟩
  have hl_unit : l = 1 ∨ l = -1 := by
    have hmul : g0.k * l = 1 := by rw [← hφ_k g0, hg0]
    exact Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm g0.k l ▸ hmul)
  have hrel : (⟨0, 1⟩ : SemiZ11 unit2) * ⟨1, 0⟩ * (⟨0, 1⟩ : SemiZ11 unit2)⁻¹ = (⟨1, 0⟩ : SemiZ11 unit2) ^ 2 := by
    rw [semi_conj, semi_pow_zero_k]
    apply semi_ext
    · change ((unit2 ^ (1 : ℤ) : (ZMod 11)ˣ) : ZMod 11) * 1 = ((2 : ℕ) : ZMod 11) * 1; decide
    · rfl
  have hrel' := congrArg φ hrel
  rw [map_mul, map_mul, map_inv, map_pow, hφ10, semi_conj, semi_pow_zero_k] at hrel'
  have hx_eq := congrArg SemiZ11.x hrel'
  change ((unit8 ^ (φ ⟨0, 1⟩).k : (ZMod 11)ˣ) : ZMod 11) * y = ((2 : ℕ) : ZMod 11) * y at hx_eq
  rw [← hl_def] at hx_eq
  have h8 : ((unit8 ^ l : (ZMod 11)ˣ) : ZMod 11) = 2 := by
    have hsub : (((unit8 ^ l : (ZMod 11)ˣ) : ZMod 11) - 2) * y = 0 := by
      have : ((unit8 ^ l : (ZMod 11)ˣ) : ZMod 11) * y = 2 * y := by
        simpa [Nat.cast_ofNat] using hx_eq
      rw [sub_mul, this, sub_self]
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have hz := (mul_eq_zero.mp hsub).resolve_right hy_ne
    exact sub_eq_zero.mp hz
  rcases hl_unit with hl1 | hlm1
  · rw [hl1] at h8
    have : ((unit8 : (ZMod 11)ˣ) : ZMod 11) = 2 := by simpa using h8
    exact absurd this (by decide)
  · rw [hlm1] at h8
    have : ((unit8⁻¹ : (ZMod 11)ˣ) : ZMod 11) = 2 := by simpa using h8
    exact absurd this (by decide)

/-- The unit `û ∈ ZHat` with `û ≡ 3 (mod 5^k)` and `û ≡ 1 (mod p^k)` for all primes `p ≠ 5`. -/
private def uHat : ZHat :=
  mkZHat fun p => if p = 5 then 3 else 1

private lemma uHat_coprime (n : ℕ+) : (crtAux (fun p => if p = 5 then 3 else 1) n.val).Coprime n.val := by
  by_contra hnc
  obtain ⟨q, hq, hqd1, hqd2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hfac_pos : 0 < n.val.factorization q := Nat.Prime.factorization_pos_of_dvd hq n.pos.ne' hqd2
  have hq_dvd_pow : q ∣ q ^ n.val.factorization q := dvd_pow_self q hfac_pos.ne'
  have hmod := (crtAux_modEq (fun p => if p = 5 then 3 else 1) n.val n.pos q hq).of_dvd hq_dvd_pow
  have hq_dvd_c : q ∣ (if q = 5 then 3 else 1) := (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqd1)))
  by_cases hq5 : q = 5
  · subst hq5; norm_num at hq_dvd_c
  · rw [if_neg hq5] at hq_dvd_c
    exact hq.not_dvd_one hq_dvd_c

private lemma uHat_val_10 : uHat.val 10 = 3 := by
  change (crtAux (fun p => if p = 5 then 3 else 1) 10 : ZMod 10) = (3 : ℕ)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  apply modEq_of_forall_prime_pow (by norm_num)
  intro q hq
  have hm := crtAux_modEq (fun p => if p = 5 then 3 else 1) 10 (by norm_num) q hq
  by_cases hq5 : q = 5
  · subst hq5; simpa using hm
  · by_cases hq2 : q = 2
    · subst hq2
      have hfac2 : (10 : ℕ).factorization 2 = 1 := by
        have h : (10 : ℕ) = 2 * 5 := by norm_num
        rw [h, Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.Prime.factorization_self (by norm_num : Nat.Prime 2),
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5)]
      rw [hfac2] at hm ⊢
      norm_num at hm ⊢
      exact hm.trans (by decide)
    · have hfac0 : (10 : ℕ).factorization q = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hqd
        have h10 : (10 : ℕ) = 2 * 5 := by norm_num
        rw [h10] at hqd
        rcases hq.dvd_mul.mp hqd with h2 | h5
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2)
        · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5)
      rw [hfac0, pow_zero]; exact Nat.modEq_one

/-- The inverse `vHat = uHat⁻¹ ∈ ZHat`. -/
private def vHat : ZHat where
  val n := ((ZMod.unitOfCoprime (crtAux (fun p => if p = 5 then 3 else 1) n.val) (uHat_coprime n))⁻¹ : (ZMod n.val)ˣ)
  compat d n hd := by
    set cfn : ℕ → ℕ := fun p => if p = 5 then 3 else 1
    set v_n : (ZMod n.val)ˣ := ZMod.unitOfCoprime (crtAux cfn n.val) (uHat_coprime n)
    set v_d : (ZMod d.val)ˣ := ZMod.unitOfCoprime (crtAux cfn d.val) (uHat_coprime d)
    have hun : uHat.val n * ((v_n⁻¹ : (ZMod n.val)ˣ) : ZMod n.val) = 1 := Units.mul_inv v_n
    have hmap := congrArg (ZMod.castHom hd (ZMod d.val)) hun
    rw [map_mul, map_one, uHat.compat d n hd] at hmap
    have hvd_l : ((v_d⁻¹ : (ZMod d.val)ˣ) : ZMod d.val) * uHat.val d = 1 := Units.inv_mul v_d
    calc ZMod.castHom hd (ZMod d.val) ((v_n⁻¹ : (ZMod n.val)ˣ) : ZMod n.val)
        = 1 * ZMod.castHom hd (ZMod d.val) ((v_n⁻¹ : (ZMod n.val)ˣ) : ZMod n.val) := (one_mul _).symm
      _ = ((v_d⁻¹ : (ZMod d.val)ˣ) : ZMod d.val) * uHat.val d *
            ZMod.castHom hd (ZMod d.val) ((v_n⁻¹ : (ZMod n.val)ˣ) : ZMod n.val) := by rw [hvd_l]
      _ = ((v_d⁻¹ : (ZMod d.val)ˣ) : ZMod d.val) *
            (uHat.val d * ZMod.castHom hd (ZMod d.val) ((v_n⁻¹ : (ZMod n.val)ˣ) : ZMod n.val)) := by ring
      _ = ((v_d⁻¹ : (ZMod d.val)ˣ) : ZMod d.val) * 1 := by rw [hmap]
      _ = ((v_d⁻¹ : (ZMod d.val)ˣ) : ZMod d.val) := mul_one _

private lemma uHat_mul_vHat : uHat * vHat = 1 := by
  apply zhat_ext; intro n
  exact Units.mul_inv (ZMod.unitOfCoprime _ (uHat_coprime n))

private lemma vHat_mul_uHat : vHat * uHat = 1 := by
  rw [mul_comm]; exact uHat_mul_vHat

private lemma vHat_val_10 : vHat.val 10 = 7 := by
  have h : uHat.val 10 * vHat.val 10 = 1 := congrArg (fun z : ZHat => z.val 10) uHat_mul_vHat
  rw [uHat_val_10] at h
  have hval : ∀ x : ZMod ((10 : ℕ+) : ℕ), 3 * x = 1 → x = 7 := by decide
  exact hval _ h

private lemma powZMod10_mul_eq (a b : (ZMod 11)ˣ) (c : ℕ) (hpow : b ^ c = a) (r : ZMod 10) :
    powZMod10 b ((c : ZMod 10) * r) = powZMod10 a r := by
  unfold powZMod10
  have hb10 : b ^ 10 = 1 := (by decide : ∀ u : (ZMod 11)ˣ, u ^ 10 = 1) b
  rw [ZMod.val_mul, ZMod.val_natCast, ← hpow, ← pow_mul]
  have hmod : (c % 10 * r.val) % 10 = (c * r.val) % 10 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod]
  have hdiv := Nat.div_add_mod (c * r.val) 10
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hb10, one_pow, one_mul]

/-- Pillar 2: profinite-continuous isomorphism `G_2^ ≃* G_8^`. -/
private lemma pillar2 :
    ∃ Φ : SemiZ11Hat unit2 ≃* SemiZ11Hat unit8,
      PreservesProfiniteLevels Φ.toMonoidHom ∧
      PreservesProfiniteLevels Φ.symm.toMonoidHom := by
  have h8_7 : unit8 ^ 7 = unit2 := by decide
  let Φ : SemiZ11Hat unit2 ≃* SemiZ11Hat unit8 := {
    toFun := fun g => ⟨g.x, vHat * g.z⟩
    invFun := fun g => ⟨g.x, uHat * g.z⟩
    left_inv := fun g => semiHat_ext rfl (by dsimp only; rw [← mul_assoc, uHat_mul_vHat, one_mul])
    right_inv := fun g => semiHat_ext rfl (by dsimp only; rw [← mul_assoc, vHat_mul_uHat, one_mul])
    map_mul' := fun g h => by
      apply semiHat_ext
      · change g.x + (powZMod10 unit2 (g.z.val 10) : ZMod 11) * h.x =
            g.x + (powZMod10 unit8 (vHat.val 10 * g.z.val 10) : ZMod 11) * h.x
        have hp : powZMod10 unit8 (vHat.val 10 * g.z.val 10) = powZMod10 unit2 (g.z.val 10) := by
          rw [vHat_val_10]
          have hmul := powZMod10_mul_eq unit2 unit8 7 h8_7 (g.z.val 10)
          rw [← hmul]
          congr 1
        rw [hp]
      · exact mul_add vHat g.z h.z
  }
  refine ⟨Φ, ?_, ?_⟩
  · intro N g₁ g₂ hx hz
    exact ⟨hx, show vHat.val N * g₁.z.val N = vHat.val N * g₂.z.val N by rw [hz]⟩
  · intro N g₁ g₂ hx hz
    exact ⟨hx, show uHat.val N * g₁.z.val N = uHat.val N * g₂.z.val N by rw [hz]⟩

/-- Injectivity of `intToZHat : ℤ →+* ZHat`. -/
private lemma intToZHat_injective : Function.Injective intToZHat := by
  intro k l h
  let n : ℕ+ := ⟨(k - l).natAbs + 1, Nat.succ_pos _⟩
  have hn := congrArg (fun z : ZHat => z.val n) h
  change (k : ZMod n.val) = (l : ZMod n.val) at hn
  have hsub : ((k - l : ℤ) : ZMod n.val) = 0 := by rw [Int.cast_sub, hn, sub_self]
  have hdvd : (n.val : ℤ) ∣ k - l := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - l) n.val).mp hsub
  have habs_dvd : n.val ∣ (k - l).natAbs := by
    exact_mod_cast (Int.dvd_natAbs.mpr hdvd)
  have hzero : (k - l).natAbs = 0 := by
    by_contra hne
    have hle : n.val ≤ (k - l).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) habs_dvd
    change (k - l).natAbs + 1 ≤ (k - l).natAbs at hle
    omega
  omega

/-- Injectivity of `semiToHat a`. -/
private lemma semiToHat_injective (a : (ZMod 11)ˣ) : Function.Injective (semiToHat a) := by
  intro g h heq
  apply semi_ext
  · exact congrArg SemiZ11Hat.x heq
  · exact intToZHat_injective (congrArg SemiZ11Hat.z heq)

/-- Helper: conjugation in `SemiZ11Hat` with finite group homomorphism. -/
private lemma semi_nat_pow_conj {a : (ZMod 11)ˣ} (r : ℕ) (y : ZMod 11) :
    (⟨0, 1⟩ : SemiZ11 a) ^ r * ⟨y, 0⟩ = ⟨((a ^ r : (ZMod 11)ˣ) : ZMod 11) * y, 0⟩ * (⟨0, 1⟩ : SemiZ11 a) ^ r := by
  have hr : ((⟨0, 1⟩ : SemiZ11 a) ^ r) = ⟨0, r⟩ := by simpa using semi_zpow_one_k (a := a) r
  rw [hr]
  apply semi_ext
  · simp [semi_mul_x]
  · simp [semi_mul_k]

/-- Universal property of `semiToHat a` for finite groups `F`. -/
private lemma semiToHat_univ (a : (ZMod 11)ˣ) (F : Type) [Group F] [Finite F] (f : SemiZ11 a →* F) :
    ∃! fHat : SemiZ11Hat a →* F,
      SemiHatContinuous fHat ∧ fHat.comp (semiToHat a) = f := by
  haveI : Fintype F := Fintype.ofFinite F
  have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
  let N : ℕ+ := ⟨10 * Fintype.card F, by positivity⟩
  have h10_dvd : 10 ∣ N.val := ⟨Fintype.card F, rfl⟩
  let t : F := f ⟨0, 1⟩
  have ht_pow_card : t ^ Fintype.card F = 1 := pow_card_eq_one
  have ht_pow_N : t ^ N.val = 1 := by
    change t ^ (10 * Fintype.card F) = 1
    rw [mul_comm, pow_mul, ht_pow_card, one_pow]
  have ht_mod : ∀ m : ℕ, t ^ (m % N.val) = t ^ m := by
    intro m
    have hdiv := Nat.div_add_mod m N.val
    conv_rhs => rw [← hdiv, pow_add, pow_mul, ht_pow_N, one_pow, one_mul]
  have ht_zpow : ∀ k : ℤ, t ^ ((k : ZMod N.val).val) = t ^ k := by
    intro k
    have h1 : t ^ (N.val : ℤ) = 1 := by exact_mod_cast ht_pow_N
    have hmod : ((k : ZMod N.val).val : ℤ) = k % (N.val : ℤ) := by
      simpa using ZMod.val_intCast (n := N.val) k
    have hdiv : (N.val : ℤ) * (k / (N.val : ℤ)) + k % (N.val : ℤ) = k := Int.mul_ediv_add_emod k N.val
    conv_rhs => rw [← hdiv, zpow_add, zpow_mul, h1, one_zpow, one_mul, ← hmod, zpow_natCast]
  have hpow_compat : ∀ z : ZHat, a ^ (z.val N).val = powZMod10 a (z.val 10) := by
    intro z
    unfold powZMod10
    have h10 : a ^ 10 = 1 := (by decide : ∀ u : (ZMod 11)ˣ, u ^ 10 = 1) a
    have hcast : ZMod.castHom h10_dvd (ZMod 10) (z.val N) = z.val 10 := z.compat 10 N h10_dvd
    have hmod : (z.val N).val % 10 = (z.val 10).val := by
      rw [← hcast, ZMod.castHom_apply, ZMod.cast_eq_val]
      exact (@ZMod.val_natCast 10 (z.val N).val).symm
    have hdiv := Nat.div_add_mod (z.val N).val 10
    conv_lhs => rw [← hdiv, pow_add, pow_mul, h10, one_pow, one_mul, hmod]
    rfl
  let fHat : SemiZ11Hat a →* F := {
    toFun := fun g => f ⟨g.x, 0⟩ * t ^ (g.z.val N).val
    map_one' := by
      change f ⟨0, 0⟩ * t ^ ((0 : ZMod N.val).val) = 1
      rw [show (⟨0, 0⟩ : SemiZ11 a) = 1 from rfl, map_one, ZMod.val_zero, pow_zero, mul_one]
    map_mul' := fun g h => by
      change f ⟨g.x + (powZMod10 a (g.z.val 10) : ZMod 11) * h.x, 0⟩ * t ^ ((g.z.val N + h.z.val N).val) =
          (f ⟨g.x, 0⟩ * t ^ (g.z.val N).val) * (f ⟨h.x, 0⟩ * t ^ (h.z.val N).val)
      have hcomm : t ^ (g.z.val N).val * f ⟨h.x, 0⟩ =
          f ⟨((a ^ (g.z.val N).val : (ZMod 11)ˣ) : ZMod 11) * h.x, 0⟩ * t ^ (g.z.val N).val := by
        change f ⟨0, 1⟩ ^ (g.z.val N).val * f ⟨h.x, 0⟩ =
          f ⟨((a ^ (g.z.val N).val : (ZMod 11)ˣ) : ZMod 11) * h.x, 0⟩ * f ⟨0, 1⟩ ^ (g.z.val N).val
        rw [← map_pow, ← map_mul, semi_nat_pow_conj, map_mul, map_pow]
      have hsum : f ⟨g.x, 0⟩ * f ⟨(powZMod10 a (g.z.val 10) : ZMod 11) * h.x, 0⟩ =
          f ⟨g.x + (powZMod10 a (g.z.val 10) : ZMod 11) * h.x, 0⟩ := by
        rw [← map_mul]; congr 1; apply semi_ext <;> simp [semi_mul_x, semi_mul_k]
      rw [mul_assoc (f ⟨g.x, 0⟩), ← mul_assoc (t ^ (g.z.val N).val), hcomm, ← hpow_compat g.z]
      rw [mul_assoc (f ⟨((a ^ (g.z.val N).val : (ZMod 11)ˣ) : ZMod 11) * h.x, 0⟩), ← pow_add]
      rw [← mul_assoc (f ⟨g.x, 0⟩), hpow_compat g.z, hsum, ZMod.val_add, ht_mod]
  }
  have hcont : SemiHatContinuous fHat := ⟨N, fun g₁ g₂ hx hz => by
    change f ⟨g₁.x, 0⟩ * t ^ (g₁.z.val N).val = f ⟨g₂.x, 0⟩ * t ^ (g₂.z.val N).val
    rw [hx, hz]⟩
  have hcomp : fHat.comp (semiToHat a) = f := by
    ext g
    change f ⟨g.x, 0⟩ * t ^ ((g.k : ZMod N.val).val) = f g
    rw [ht_zpow]
    change f ⟨g.x, 0⟩ * f ⟨0, 1⟩ ^ g.k = f g
    rw [← map_zpow, ← map_mul, semi_zpow_one_k]
    congr 1; apply semi_ext <;> simp [semi_mul_x, semi_mul_k]
  refine ⟨fHat, ⟨hcont, hcomp⟩, ?_⟩
  rintro h ⟨⟨M, hM⟩, hhcomp⟩
  ext g
  let L : ℕ+ := ⟨N.val * M.val, Nat.mul_pos N.pos M.pos⟩
  let k : ℤ := (g.z.val L).val
  let g' : SemiZ11Hat a := semiToHat a ⟨g.x, k⟩
  have hmodN : g'.z.val N = g.z.val N := by
    have hd : N.val ∣ L.val := ⟨M.val, rfl⟩
    have hc := g.z.compat N L hd
    rw [← hc]
    change (k : ZMod N.val) = ZMod.castHom hd (ZMod N.val) (g.z.val L)
    simp [k, ZMod.castHom_apply]
  have hmodM : g'.z.val M = g.z.val M := by
    have hd : M.val ∣ L.val := ⟨N.val, mul_comm _ _⟩
    have hc := g.z.compat M L hd
    rw [← hc]
    change (k : ZMod M.val) = ZMod.castHom hd (ZMod M.val) (g.z.val L)
    simp [k, ZMod.castHom_apply]
  calc h g = h g' := hM g g' rfl hmodM.symm
    _ = f ⟨g.x, k⟩ := congrFun (congrArg DFunLike.coe hhcomp) ⟨g.x, k⟩
    _ = fHat g' := (congrFun (congrArg DFunLike.coe hcomp) ⟨g.x, k⟩).symm
    _ = fHat g := by
        change f ⟨g.x, 0⟩ * t ^ (g'.z.val N).val = f ⟨g.x, 0⟩ * t ^ (g.z.val N).val
        rw [hmodN]

/-- Surjectivity is preserved under universal extension to `SemiZ11Hat`. -/
private lemma semiToHat_surj_iff {a : (ZMod 11)ˣ} {F : Type} [Group F] [Finite F]
    (f : SemiZ11 a →* F) (fHat : SemiZ11Hat a →* F)
    (hcont : SemiHatContinuous fHat) (hcomp : fHat.comp (semiToHat a) = f) :
    Function.Surjective fHat ↔ Function.Surjective f := by
  constructor
  · intro hsurj y
    obtain ⟨g, rfl⟩ := hsurj y
    obtain ⟨N, hN⟩ := hcont
    refine ⟨⟨g.x, (g.z.val N).val⟩, ?_⟩
    have := congrFun (congrArg DFunLike.coe hcomp) ⟨g.x, (g.z.val N).val⟩
    rw [← this]
    apply hN
    · rfl
    · change ((((g.z.val N).val : ℤ) : ZMod N.val)) = g.z.val N
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro hsurj y
    obtain ⟨g, rfl⟩ := hsurj y
    refine ⟨semiToHat a g, ?_⟩
    exact congrFun (congrArg DFunLike.coe hcomp) g

/-- Universal property of `intToZHat : ℤ →+* ZHat` for finite groups `F`. -/
private lemma intToZHat_univ (F : Type) [Group F] [Finite F] (f : Multiplicative ℤ →* F) :
    ∃! fHat : Multiplicative ZHat →* F,
      ZHatContinuous (fun z => fHat (Multiplicative.ofAdd z)) ∧
      ∀ k : ℤ, fHat (Multiplicative.ofAdd (intToZHat k)) = f (Multiplicative.ofAdd k) := by
  haveI : Fintype F := Fintype.ofFinite F
  let N : ℕ+ := ⟨Fintype.card F, Fintype.card_pos⟩
  let t : F := f (Multiplicative.ofAdd 1)
  have htN : t ^ N.val = 1 := pow_card_eq_one
  have ht_mod : ∀ m : ℕ, t ^ (m % N.val) = t ^ m := by
    intro m
    have hdiv := Nat.div_add_mod m N.val
    conv_rhs => rw [← hdiv, pow_add, pow_mul, htN, one_pow, one_mul]
  have ht_zpow : ∀ k : ℤ, t ^ ((k : ZMod N.val).val) = t ^ k := by
    intro k
    have h1 : t ^ (N.val : ℤ) = 1 := by exact_mod_cast htN
    have hmod : ((k : ZMod N.val).val : ℤ) = k % (N.val : ℤ) := by
      simpa using ZMod.val_intCast (n := N.val) k
    have hdiv : (N.val : ℤ) * (k / (N.val : ℤ)) + k % (N.val : ℤ) = k := Int.mul_ediv_add_emod k N.val
    conv_rhs => rw [← hdiv, zpow_add, zpow_mul, h1, one_zpow, one_mul, ← hmod, zpow_natCast]
  let fHat : Multiplicative ZHat →* F := {
    toFun := fun x => t ^ ((Multiplicative.toAdd x).val N).val
    map_one' := by
      change t ^ ((0 : ZMod N.val).val) = 1
      rw [ZMod.val_zero, pow_zero]
    map_mul' := fun x y => by
      change t ^ (((Multiplicative.toAdd x).val N + (Multiplicative.toAdd y).val N).val) =
          t ^ ((Multiplicative.toAdd x).val N).val * t ^ ((Multiplicative.toAdd y).val N).val
      rw [ZMod.val_add, ht_mod, pow_add]
  }
  have hcont : ZHatContinuous (fun z => fHat (Multiplicative.ofAdd z)) :=
    ⟨N, fun z₁ z₂ hz => by change t ^ (z₁.val N).val = t ^ (z₂.val N).val; rw [hz]⟩
  have hcomp : ∀ k : ℤ, fHat (Multiplicative.ofAdd (intToZHat k)) = f (Multiplicative.ofAdd k) := by
    intro k
    change t ^ ((k : ZMod N.val).val) = f (Multiplicative.ofAdd k)
    rw [ht_zpow]
    change f (Multiplicative.ofAdd 1) ^ k = f (Multiplicative.ofAdd k)
    rw [← map_zpow]; congr 1
    change Multiplicative.ofAdd (k • (1 : ℤ)) = Multiplicative.ofAdd k
    simp
  refine ⟨fHat, ⟨hcont, hcomp⟩, ?_⟩
  rintro h ⟨⟨M, hM⟩, hhcomp⟩
  ext x
  let z := Multiplicative.toAdd x
  let L : ℕ+ := ⟨N.val * M.val, Nat.mul_pos N.pos M.pos⟩
  let k : ℤ := (z.val L).val
  have hmodN : (intToZHat k).val N = z.val N := by
    have hd : N.val ∣ L.val := ⟨M.val, rfl⟩
    rw [← z.compat N L hd]
    change ((k : ZMod N.val)) = ZMod.castHom hd (ZMod N.val) (z.val L)
    simp [k, ZMod.castHom_apply]
  have hmodM : (intToZHat k).val M = z.val M := by
    have hd : M.val ∣ L.val := ⟨N.val, mul_comm _ _⟩
    rw [← z.compat M L hd]
    change ((k : ZMod M.val)) = ZMod.castHom hd (ZMod M.val) (z.val L)
    simp [k, ZMod.castHom_apply]
  have hx : x = Multiplicative.ofAdd z := rfl
  rw [hx]
  calc h (Multiplicative.ofAdd z)
      = h (Multiplicative.ofAdd (intToZHat k)) := hM z (intToZHat k) hmodM.symm
    _ = f (Multiplicative.ofAdd k) := hhcomp k
    _ = fHat (Multiplicative.ofAdd (intToZHat k)) := (hcomp k).symm
    _ = fHat (Multiplicative.ofAdd z) := by
        change t ^ ((intToZHat k).val N).val = t ^ (z.val N).val; rw [hmodN]

/-- Explicit injection `(ℕ → Bool) ↪ ZHat`. -/
private lemma cantors_emb : ∃ emb : (ℕ → Bool) → ZHat, Function.Injective emb := by
  let emb : (ℕ → Bool) → ZHat := fun s =>
    mkZHat fun p => if s (Nat.count Nat.Prime p) then 1 else 0
  refine ⟨emb, fun s₁ s₂ h => ?_⟩
  funext i
  let p : ℕ := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime i
  have hn := congrArg (fun z : ZHat => z.val ⟨p, hp.pos⟩) h
  change (crtAux (fun q => if s₁ (Nat.count Nat.Prime q) then 1 else 0) p : ZMod p) =
      (crtAux (fun q => if s₂ (Nat.count Nat.Prime q) then 1 else 0) p : ZMod p) at hn
  have h1 : (crtAux (fun q => if s₁ (Nat.count Nat.Prime q) then 1 else 0) p : ZMod p) =
      ((if s₁ (Nat.count Nat.Prime p) then 1 else 0 : ℕ) : ZMod p) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have hm := crtAux_modEq (fun q => if s₁ (Nat.count Nat.Prime q) then 1 else 0) p hp.pos p hp
    simpa [hp.factorization_self] using hm
  have h2 : (crtAux (fun q => if s₂ (Nat.count Nat.Prime q) then 1 else 0) p : ZMod p) =
      ((if s₂ (Nat.count Nat.Prime p) then 1 else 0 : ℕ) : ZMod p) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have hm := crtAux_modEq (fun q => if s₂ (Nat.count Nat.Prime q) then 1 else 0) p hp.pos p hp
    simpa [hp.factorization_self] using hm
  rw [h1, h2, Nat.count_nth_of_infinite Nat.infinite_setOf_prime i] at hn
  haveI : Fact p.Prime := ⟨hp⟩
  cases hs1 : s₁ i <;> cases hs2 : s₂ i
  · rfl
  · simp [hs1, hs2] at hn
  · simp [hs1, hs2] at hn
  · rfl

/-- Cardinality of `ℤ →+ ZMod n` is `n`. -/
private lemma card_int_hom_zmod (n : ℕ+) : Nat.card (ℤ →+ ZMod n.val) = n.val := by
  let e : (ℤ →+ ZMod n.val) ≃ ZMod n.val := {
    toFun := fun f => f 1
    invFun := fun y => zmultiplesHom (ZMod n.val) y
    left_inv := fun f => by ext; simp
    right_inv := fun y => by simp
  }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- Homomorphism decomposition for `(Fin r → ℤ) × T →+ ZMod n`. -/
private lemma card_prod_hom_zmod (r : ℕ) (T : Type) [AddCommGroup T] [Finite T] (n : ℕ+) :
    Nat.card (((Fin r → ℤ) × T) →+ ZMod n.val) =
      n.val ^ r * Nat.card (T →+ ZMod n.val) := by
  let e : (((Fin r → ℤ) × T) →+ ZMod n.val) ≃ (Fin r → ZMod n.val) × (T →+ ZMod n.val) := {
    toFun := fun f => (fun i => f (Pi.single i 1, 0), f.comp (AddMonoidHom.inr _ _))
    invFun := fun ⟨v, g⟩ => {
      toFun := fun ⟨x, t⟩ => (∑ i : Fin r, x i • v i) + g t
      map_zero' := by simp
      map_add' := fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib, map_add]
        abel
    }
    left_inv := fun f => by
      ext ⟨x, t⟩
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply, AddMonoidHom.inr_apply]
      have hx : (x, (0 : T)) = ∑ i : Fin r, x i • ((Pi.single i 1 : Fin r → ℤ), (0 : T)) := by
        apply Prod.ext
        · funext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      have hxt : (x, t) = (x, (0 : T)) + (0, t) := by ext <;> simp
      rw [hxt, map_add, hx, map_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _
      exact (map_zsmul f (x i) (Pi.single i 1, (0 : T))).symm
    right_inv := fun ⟨v, g⟩ => by
      apply Prod.ext
      · funext i
        simp [Pi.single_apply]
      · ext t; simp
  }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Abelian rigidity: if `ℤ^r × T` (`T` finite) has the same homomorphisms to all `ZMod n` as `ℤ`, then `ℤ^r × T ≃+ ℤ`. -/
private lemma abelian_rigidity (r : ℕ) (T : Type) [AddCommGroup T] [Finite T]
    (h : ∀ n : ℕ+, Nonempty ((((Fin r → ℤ) × T) →+ ZMod n.val) ≃ (ℤ →+ ZMod n.val))) :
    Nonempty (((Fin r → ℤ) × T) ≃+ ℤ) := by
  have hcard : ∀ n : ℕ+, n.val ^ r * Nat.card (T →+ ZMod n.val) = n.val := fun n => by
    obtain ⟨e⟩ := h n
    rw [← card_prod_hom_zmod, Nat.card_congr e, card_int_hom_zmod]
  have hr_le : r ≤ 1 := by
    have h2 := hcard ⟨2, by norm_num⟩
    haveI : Finite (T →+ ZMod 2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hT_pos : 0 < Nat.card (T →+ ZMod 2) := Nat.card_pos
    have hpow_le : 2 ^ r ≤ 2 := by
      calc 2 ^ r = 2 ^ r * 1 := (mul_one _).symm
        _ ≤ 2 ^ r * Nat.card (T →+ ZMod 2) := Nat.mul_le_mul_left _ hT_pos
        _ = 2 := h2
    by_contra hgt
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hr_eq : r = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le with rfl | rfl
    · exfalso
      have hposT : 0 < Nat.card T := Nat.card_pos
      obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (Nat.card T + 1)
      have hp_eq : Nat.card (T →+ ZMod p) = p := by
        have h' := hcard ⟨p, hp.pos⟩
        rw [pow_zero, one_mul] at h'
        exact h'
      have hsub : Subsingleton (T →+ ZMod p) := by
        refine ⟨fun f g => ?_⟩
        ext t
        have hft : Nat.card T • f t = 0 := by
          rw [← map_nsmul]
          have hord : addOrderOf t ∣ Nat.card T := addOrderOf_dvd_natCard t
          have h0 : Nat.card T • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hord
          rw [h0, map_zero]
        have hgt0 : Nat.card T • g t = 0 := by
          rw [← map_nsmul]
          have hord : addOrderOf t ∣ Nat.card T := addOrderOf_dvd_natCard t
          have h0 : Nat.card T • t = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hord
          rw [h0, map_zero]
        haveI : Fact p.Prime := ⟨hp⟩
        have hne : (Nat.card T : ZMod p) ≠ 0 := by
          intro hz
          have hd := (ZMod.natCast_eq_zero_iff (Nat.card T) p).mp hz
          have := Nat.le_of_dvd hposT hd; omega
        have hf0 : f t = 0 := by
          have : (Nat.card T : ZMod p) * f t = 0 := by simpa [nsmul_eq_mul] using hft
          exact (mul_eq_zero.mp this).resolve_left hne
        have hg0 : g t = 0 := by
          have : (Nat.card T : ZMod p) * g t = 0 := by simpa [nsmul_eq_mul] using hgt0
          exact (mul_eq_zero.mp this).resolve_left hne
        rw [hf0, hg0]
      have h1 : Nat.card (T →+ ZMod p) = 1 := Nat.card_eq_one_iff_exists.mpr ⟨0, fun f => Subsingleton.elim f 0⟩
      rw [h1] at hp_eq
      have := hp.two_le; omega
    · rfl
  subst hr_eq
  have hT_sub : Subsingleton T := by
    by_contra hnsub
    rw [not_subsingleton_iff_nontrivial] at hnsub
    obtain ⟨ι, _, p, hp_prime, e, ⟨eT⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite T
    classical
    let d : ι → ℕ := fun i => p i ^ e i
    have hcardT_pos : 0 < Nat.card T := Nat.card_pos
    let M : ℕ+ := ⟨Nat.card T, hcardT_pos⟩
    have hM := hcard M
    have hT1 : Nat.card (T →+ ZMod M.val) = 1 := by
      simp only [pow_one] at hM
      exact Nat.eq_of_mul_eq_mul_left M.pos (by simpa using hM)
    obtain ⟨t₁, t₂, htne⟩ := exists_pair_ne T
    have hne : eT (t₁ - t₂) ≠ 0 := by
      intro h0
      exact htne (sub_eq_zero.mp (eT.injective (by rw [h0, map_zero])))
    obtain ⟨i, hi⟩ : ∃ i, eT (t₁ - t₂) i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (DFinsupp.ext hall)
    let proj : T →+ ZMod (d i) := (DFinsupp.evalAddMonoidHom i).comp eT.toAddMonoidHom
    have hproj_ne : proj (t₁ - t₂) ≠ 0 := hi
    haveI : Nontrivial (ZMod (d i)) := ⟨⟨proj (t₁ - t₂), 0, hproj_ne⟩⟩
    have hni_gt1 : 1 < d i := by
      by_contra hle
      have hpos : 0 < d i := pow_pos (hp_prime i).pos (e i)
      have h1 : d i = 1 := by omega
      have : Subsingleton (ZMod (d i)) := by rw [h1]; infer_instance
      exact hproj_ne (Subsingleton.elim _ _)
    have hdvd : d i ∣ M.val := by
      have hinj : Function.Injective (fun x : ZMod (d i) => eT.symm (DFinsupp.single i x)) := by
        intro a b hab
        have h1 := congrArg (fun y => (eT y) i) hab
        dsimp only at h1
        rw [eT.apply_symm_apply, eT.apply_symm_apply, DFinsupp.single_eq_same, DFinsupp.single_eq_same] at h1
        exact h1
      let H : AddSubgroup T := (AddMonoidHom.comp eT.symm.toAddMonoidHom (DFinsupp.singleAddHom (fun j => ZMod (d j)) i)).range
      have hcardH : Nat.card H = d i := by
        have h1 : Nat.card H = Nat.card (ZMod (d i)) := by
          symm
          exact Nat.card_congr (Equiv.ofInjective _ hinj)
        rw [h1, Nat.card_zmod]
      rw [← hcardH]
      exact ⟨H.index, (AddSubgroup.card_mul_index H).symm⟩
    obtain ⟨q, hq⟩ := hdvd
    let embHom : ℤ →+ ZMod M.val := {
      toFun := fun k => (k * (q : ℤ) : ZMod M.val)
      map_zero' := by simp
      map_add' := fun a b => by push_cast; ring
    }
    have hemb_ker : embHom (d i) = 0 := by
      change ((d i : ℤ) : ZMod M.val) * ((q : ℤ) : ZMod M.val) = 0
      rw [← Int.cast_mul, show (d i : ℤ) * (q : ℤ) = (M.val : ℤ) from by exact_mod_cast hq.symm,
        Int.cast_natCast, ZMod.natCast_self]
    let emb : ZMod (d i) →+ ZMod M.val := ZMod.lift (d i) ⟨embHom, hemb_ker⟩
    let nonzero : T →+ ZMod M.val := emb.comp proj
    have hnz : nonzero ≠ 0 := by
      intro h0
      have h1 : emb 1 = 0 := by
        have h1' : (emb.comp ((DFinsupp.evalAddMonoidHom i).comp eT.toAddMonoidHom)) (eT.symm (DFinsupp.single i 1)) = 0 := by
          change nonzero _ = 0; rw [h0]; rfl
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          eT.apply_symm_apply] at h1'
        change emb ((DFinsupp.single (β := fun j => ZMod (p j ^ e j)) i (1 : ZMod (p i ^ e i))) i) = 0 at h1'
        rw [DFinsupp.single_eq_same] at h1'
        exact h1'
      have hq_cast : (q : ZMod M.val) = 0 := by
        rw [show (1 : ZMod (d i)) = ((1 : ℤ) : ZMod (d i)) from by simp] at h1
        change (ZMod.lift (d i) ⟨embHom, hemb_ker⟩) ((1 : ℤ) : ZMod (d i)) = 0 at h1
        rw [ZMod.lift_coe] at h1
        simpa [embHom] using h1
      have hMdvd : M.val ∣ q := (ZMod.natCast_eq_zero_iff q M.val).mp hq_cast
      have hq_pos : 0 < q := by
        by_contra h0q; push_neg at h0q
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        exact M.pos.ne' hq
      have hle : M.val ≤ q := Nat.le_of_dvd hq_pos hMdvd
      nlinarith
    haveI : Subsingleton (T →+ ZMod M.val) := (Nat.card_eq_one_iff_unique.mp hT1).1
    exact hnz (Subsingleton.elim nonzero 0)
  haveI : Subsingleton T := hT_sub
  exact ⟨{
    toFun := fun ⟨x, _⟩ => x 0
    invFun := fun k => (fun _ => k, 0)
    left_inv := fun ⟨x, t⟩ => Prod.ext (funext fun i => by fin_cases i; rfl) (Subsingleton.elim 0 t)
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
  }⟩

end OMA.P_mo_330850

theorem OMA.solution : type_of% @OMA.S_mo_330850.main := by
  refine ⟨OMA.P_mo_330850.pillar1, OMA.P_mo_330850.pillar2, ?_, ?_⟩
  · refine ⟨OMA.P_mo_330850.semiToHat_injective _, OMA.P_mo_330850.semiToHat_injective _,
      OMA.P_mo_330850.semiToHat_univ, ?_⟩
    intro F _ _
    obtain ⟨Φ, hΦ, hΦs⟩ := OMA.P_mo_330850.pillar2
    have hto : ∀ f : OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit2 →* F,
        ∃ g : OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit8 →* F,
          ∃ fHat : OMA.S_mo_330850.SemiZ11Hat OMA.S_mo_330850.unit2 →* F,
            OMA.S_mo_330850.SemiHatContinuous fHat ∧
            fHat.comp (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit2) = f ∧
            g = (fHat.comp Φ.symm.toMonoidHom).comp (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit8) := by
      intro f
      obtain ⟨fHat, ⟨hc, hcomp⟩, _⟩ := OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F f
      exact ⟨_, fHat, hc, hcomp, rfl⟩
    let toF : (OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit2 →* F) →
        (OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit8 →* F) := fun f =>
      ((OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F f).choose.comp Φ.symm.toMonoidHom).comp
        (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit8)
    let invF : (OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit8 →* F) →
        (OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit2 →* F) := fun g =>
      ((OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit8 F g).choose.comp Φ.toMonoidHom).comp
        (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit2)
    let e : (OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit2 →* F) ≃
        (OMA.S_mo_330850.SemiZ11 OMA.S_mo_330850.unit8 →* F) := {
      toFun := toF
      invFun := invF
      left_inv := fun f => by
        let hf := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F f).choose_spec
        let hg := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit8 F (toF f)).choose_spec
        let fHat := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F f).choose
        let gHat := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit8 F (toF f)).choose
        have hc' : OMA.S_mo_330850.SemiHatContinuous (fHat.comp Φ.symm.toMonoidHom) := by
          obtain ⟨N, hN⟩ := hf.1.1
          exact ⟨N, fun a b hx hz => hN _ _ (hΦs N a b hx hz).1 (hΦs N a b hx hz).2⟩
        have huniq : gHat = fHat.comp Φ.symm.toMonoidHom := (hg.2 _ ⟨hc', rfl⟩).symm
        change (gHat.comp Φ.toMonoidHom).comp (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit2) = f
        rw [huniq]
        ext x
        change fHat (Φ.symm (Φ (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit2 x))) = f x
        rw [Φ.symm_apply_apply]
        exact congrFun (congrArg DFunLike.coe hf.1.2) x
      right_inv := fun g => by
        let hg := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit8 F g).choose_spec
        let hf := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F (invF g)).choose_spec
        let gHat := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit8 F g).choose
        let fHat := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F (invF g)).choose
        have hc' : OMA.S_mo_330850.SemiHatContinuous (gHat.comp Φ.toMonoidHom) := by
          obtain ⟨N, hN⟩ := hg.1.1
          exact ⟨N, fun a b hx hz => hN _ _ (hΦ N a b hx hz).1 (hΦ N a b hx hz).2⟩
        have huniq : fHat = gHat.comp Φ.toMonoidHom := (hf.2 _ ⟨hc', rfl⟩).symm
        change (fHat.comp Φ.symm.toMonoidHom).comp (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit8) = g
        rw [huniq]
        ext x
        change gHat (Φ (Φ.symm (OMA.S_mo_330850.semiToHat OMA.S_mo_330850.unit8 x))) = g x
        rw [Φ.apply_symm_apply]
        exact congrFun (congrArg DFunLike.coe hg.1.2) x
    }
    refine ⟨e, fun f => ?_⟩
    let hf := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F f).choose_spec
    let fHat := (OMA.P_mo_330850.semiToHat_univ OMA.S_mo_330850.unit2 F f).choose
    have hc' : OMA.S_mo_330850.SemiHatContinuous (fHat.comp Φ.symm.toMonoidHom) := by
      obtain ⟨N, hN⟩ := hf.1.1
      exact ⟨N, fun a b hx hz => hN _ _ (hΦs N a b hx hz).1 (hΦs N a b hx hz).2⟩
    have h1 := OMA.P_mo_330850.semiToHat_surj_iff (toF f) (fHat.comp Φ.symm.toMonoidHom) hc' rfl
    have h2 := OMA.P_mo_330850.semiToHat_surj_iff f fHat hf.1.1 hf.1.2
    have h3 : Function.Surjective (fHat.comp Φ.symm.toMonoidHom) ↔ Function.Surjective fHat := by
      constructor
      · intro hs y; obtain ⟨x, hx⟩ := hs y; exact ⟨Φ.symm x, hx⟩
      · intro hs y; obtain ⟨x, hx⟩ := hs y; exact ⟨Φ x, by simpa using hx⟩
    exact h1.symm.trans (h3.trans h2)
  · refine ⟨⟨OMA.P_mo_330850.intToZHat_injective, OMA.P_mo_330850.intToZHat_univ,
      OMA.P_mo_330850.cantors_emb, ?_⟩, OMA.P_mo_330850.abelian_rigidity⟩
    refine ⟨fun φ => ?_⟩
    obtain ⟨emb, hemb⟩ := OMA.P_mo_330850.cantors_emb
    haveI : Countable (ℕ → Bool) :=
      Function.Injective.countable (φ.symm.injective.comp hemb)
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨k, hk⟩ := hg (fun n => !(g n n))
    have hdiag := congrFun hk k
    cases hval : g k k <;> simp [hval] at hdiag
