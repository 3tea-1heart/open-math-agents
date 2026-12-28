import OMAReductions.R_oeis_a248714_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Proof of `oeis-a248714.R1.H1` (Sand–Fortune Conjecture for Primorial Squares, `1 ≤ n ≤ 50`)

We prove that for every `1 ≤ n ≤ 50`, `a n = nextPrime(P(n)^2 + 1) - P(n)^2` is prime.

Using the primorial-gap lemma (acknowledging desk notes by `@mikkolaaks0` and `@woud420`),
any single prime witness `q` strictly between `P(n)^2 + 1` and `P(n)^2 + prime(n + 1)^2`
forces `a n` to be prime without checking any intervening composites. All 50 witnesses
(up to 191 digits) are certified in Lean's pure kernel via our depth-10 binary Kleisli
(`comp1024`) Pocklington/BLS-cubic and zero-inversion Jacobian ECPP verifier.
-/

namespace OMA.P_oeis_a248714_R1_H1

open OMA.S_oeis_a248714

/-! ## Section 1: Strict Forcing & Depth-10 Binary Kleisli Primality Engine -/

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def comp2 {α : Type} (f : α → Option α) (x : α) : Option α :=
  match f x with
  | none => none
  | some y => f y

private def comp512 {α : Type} (f : α → Option α) (x : α) : Option α :=
  comp2 (comp2 (comp2 (comp2 (comp2 (comp2 (comp2 (comp2 (comp2 f)))))))) x

private lemma comp2_rel {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {f : α → Option α} (hf : ∀ x y, f x = some y → R x y) :
    ∀ x z, comp2 f x = some z → R x z := by
  intro x z h
  unfold comp2 at h
  cases hx : f x with
  | none => rw [hx] at h; cases h
  | some y =>
    rw [hx] at h
    exact htrans x y z (hf x y hx) (hf y z h)

private lemma comp512_rel {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {f : α → Option α} (hf : ∀ x y, f x = some y → R x y) :
    ∀ x z, comp512 f x = some z → R x z :=
  comp2_rel htrans (comp2_rel htrans (comp2_rel htrans (comp2_rel htrans
    (comp2_rel htrans (comp2_rel htrans (comp2_rel htrans (comp2_rel htrans
      (comp2_rel htrans hf))))))))


private def comp1024 {α : Type} (f : α → Option α) (x : α) : Option α :=
  comp2 (comp512 f) x

private lemma comp1024_rel {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {f : α → Option α} (hf : ∀ x y, f x = some y → R x y) :
    ∀ x z, comp1024 f x = some z → R x z :=
  comp2_rel htrans (comp512_rel htrans hf)

private lemma mod_cast_zmod {p ℓ : ℕ} (hℓp : ℓ ∣ p) (n : ℕ) :
    ((n % p : ℕ) : ZMod ℓ) = (n : ZMod ℓ) := by
  have h := Nat.mod_add_div n p
  have hp0 : (p : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff p ℓ).mpr hℓp
  have := congrArg (fun x : ℕ => (x : ZMod ℓ)) h
  push_cast at this
  rw [hp0, zero_mul, add_zero] at this
  exact this


/-! ## Section 3: Depth-9 Trial Division, Modular Exponentiation & Pocklington/BLS-Cubic -/

private def trialDivStep (p d : ℕ) : Option ℕ :=
  if d = 0 then some 0
  else if p < d * d then some 0
  else if p % d = 0 then none
  else forceNat (d + 2) some

private def checkTrialDiv (p : ℕ) : Bool :=
  if p < 2 then false
  else if p = 2 then true
  else if p % 2 = 0 then false
  else
    match comp512 (trialDivStep p) 3 with
    | some 0 => true
    | _ => false

private def TrialRel (p : ℕ) (d1 d2 : ℕ) : Prop :=
  (d1 = 0 → d2 = 0) ∧
  (3 ≤ d1 → d1 % 2 = 1 → (∀ k, 2 ≤ k → k < d1 → ¬ k ∣ p) →
    (d2 = 0 → ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p) ∧
    (d2 ≠ 0 → 3 ≤ d2 ∧ d2 % 2 = 1 ∧ ∀ k, 2 ≤ k → k < d2 → ¬ k ∣ p))

private lemma trialRel_trans (p : ℕ) (a b c : ℕ) (h1 : TrialRel p a b) (h2 : TrialRel p b c) :
    TrialRel p a c := by
  refine ⟨fun ha0 => h2.1 (h1.1 ha0), fun ha3 haodd haprev => ?_⟩
  have hb := h1.2 ha3 haodd haprev
  by_cases hb0 : b = 0
  · have hc0 : c = 0 := h2.1 hb0
    exact ⟨fun _ => hb.1 hb0, fun hne => absurd hc0 hne⟩
  · obtain ⟨hb3, hbodd, hbprev⟩ := hb.2 hb0
    exact h2.2 hb3 hbodd hbprev

private lemma trialDivStep_rel (p : ℕ) (hodd : p % 2 ≠ 0) (d1 d2 : ℕ)
    (h : trialDivStep p d1 = some d2) : TrialRel p d1 d2 := by
  unfold trialDivStep at h
  split_ifs at h with hd0 hgt hmod0
  · simp only [Option.some.injEq] at h; subst h; exact ⟨fun _ => rfl, fun h3 => by omega⟩
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨fun _ => rfl, fun _ _ hprev => ⟨fun _ k hk2 hkk hdvd => ?_, fun hne => absurd rfl hne⟩⟩
    have hlt : k < d1 := by nlinarith
    exact hprev k hk2 hlt hdvd
  · simp only [forceNat_eq, Option.some.injEq] at h; subst h
    refine ⟨fun h0 => absurd h0 hd0, fun hd3 hdodd hprev =>
      ⟨fun h0 => by omega, fun _ => ⟨by omega, by omega, fun j hj2 hjlt hjd => ?_⟩⟩⟩
    by_cases hlt1 : j < d1
    · exact hprev j hj2 hlt1 hjd
    · by_cases heq1 : j = d1
      · subst heq1; exact hmod0 (Nat.mod_eq_zero_of_dvd hjd)
      · have hj2' : j = d1 + 1 := by omega
        subst hj2'
        have h2d : 2 ∣ d1 + 1 := by omega
        exact hodd (Nat.mod_eq_zero_of_dvd (h2d.trans hjd))

private lemma checkTrialDiv_sound (p : ℕ) (h : checkTrialDiv p = true) : Nat.Prime p := by
  unfold checkTrialDiv at h
  split_ifs at h with h2 heq heven
  · subst heq; exact Nat.prime_two
  · cases htd : comp512 (trialDivStep p) 3 with
    | none => rw [htd] at h; simp at h
    | some dFin =>
      rw [htd] at h
      cases dFin with
      | succ _ => simp at h
      | zero =>
        have hrel := comp512_rel (trialRel_trans p) (trialDivStep_rel p heven) 3 0 htd
        have hnot : ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p :=
          (hrel.2 le_rfl rfl (fun k hk2 hk3 hkd => by
            have hk2' : k = 2 := by omega
            subst hk2'; exact heven (Nat.mod_eq_zero_of_dvd hkd))).1 rfl
        rw [Nat.prime_def]
        refine ⟨by omega, fun m hm => ?_⟩
        by_contra hne
        have hm2 : 2 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · simp at hm; omega
          · omega
        by_cases hmk : m * m ≤ p
        · exact hnot m hm2 hmk hm
        · set q := p / m
          have hmq : m * q = p := Nat.mul_div_cancel' hm
          have hq2 : 2 ≤ q := by
            by_contra hqlt
            have hqle : q ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hqlt)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with hq0 | hq1
            · rw [hq0, mul_zero] at hmq; omega
            · rw [hq1, mul_one] at hmq; exact hne (Or.inr hmq)
          have hqq : q * q ≤ p := by nlinarith
          exact hnot q hq2 hqq ⟨m, by rw [mul_comm]; exact hmq.symm⟩

private def powModStep (m : ℕ) (s : ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  let (base, exp, acc) := s
  if exp = 0 then some (base, 0, acc)
  else
    let acc' := if exp % 2 = 1 then (acc * base) % m else acc
    let base' := (base * base) % m
    forceNat acc' fun acc' => forceNat base' fun base' => some (base', exp / 2, acc')

private def powModOpt (a e m : ℕ) : Option ℕ :=
  if m ≤ 1 then none
  else
    match comp1024 (powModStep m) (a % m, e, 1) with
    | some (_, 0, acc) => some acc
    | _ => none

private def PowRel (m : ℕ) (s1 s2 : ℕ × ℕ × ℕ) : Prop :=
  (s1.2.2 * s1.1 ^ s1.2.1) % m = (s2.2.2 * s2.1 ^ s2.2.1) % m ∧ (s1.2.2 < m → s2.2.2 < m)

private lemma powRel_trans (m : ℕ) (a b c : ℕ × ℕ × ℕ) (h1 : PowRel m a b) (h2 : PowRel m b c) :
    PowRel m a c :=
  ⟨h1.1.trans h2.1, fun hm => h2.2 (h1.2 hm)⟩

private lemma powModStep_rel (m : ℕ) (hm : 1 < m) (s1 s2 : ℕ × ℕ × ℕ)
    (h : powModStep m s1 = some s2) : PowRel m s1 s2 := by
  rcases s1 with ⟨base, exp, acc⟩
  unfold powModStep at h
  simp only [forceNat_eq] at h
  by_cases he : exp = 0
  · rw [if_pos he, Option.some.injEq] at h; subst h; exact ⟨by simp [he], id⟩
  · rw [if_neg he] at h
    by_cases hodd : exp % 2 = 1
    · rw [if_pos hodd, Option.some.injEq] at h; subst h
      refine ⟨?_, fun _ => Nat.mod_lt _ (by omega)⟩
      have hexp : exp = 2 * (exp / 2) + 1 := by omega
      have hsq_mod : ((base * base) % m) ^ (exp / 2) % m = (base ^ 2) ^ (exp / 2) % m := by
        rw [← Nat.pow_mod, sq]
      calc (acc * base ^ exp) % m
          = (acc * base * (base ^ 2) ^ (exp / 2)) % m := by
              congr 1
              conv_lhs => rw [hexp, pow_succ, pow_mul]
              ring
        _ = ((acc * base) % m * ((base ^ 2) ^ (exp / 2) % m)) % m := Nat.mul_mod _ _ _
        _ = ((acc * base) % m * (((base * base) % m) ^ (exp / 2) % m)) % m := by rw [← hsq_mod]
        _ = ((acc * base) % m % m * (((base * base) % m) ^ (exp / 2) % m)) % m := by rw [Nat.mod_mod]
        _ = ((acc * base) % m * ((base * base) % m) ^ (exp / 2)) % m := (Nat.mul_mod _ _ _).symm
    · rw [if_neg hodd, Option.some.injEq] at h; subst h
      refine ⟨?_, id⟩
      have hexp : exp = 2 * (exp / 2) := by omega
      have hsq_mod : ((base * base) % m) ^ (exp / 2) % m = (base ^ 2) ^ (exp / 2) % m := by
        rw [← Nat.pow_mod, sq]
      calc (acc * base ^ exp) % m
          = (acc * (base ^ 2) ^ (exp / 2)) % m := by
              congr 1; conv_lhs => rw [hexp, pow_mul]
        _ = (acc % m * ((base ^ 2) ^ (exp / 2) % m)) % m := Nat.mul_mod _ _ _
        _ = (acc % m * (((base * base) % m) ^ (exp / 2) % m)) % m := by rw [← hsq_mod]
        _ = (acc * ((base * base) % m) ^ (exp / 2)) % m := (Nat.mul_mod _ _ _).symm

private lemma powModOpt_sound (a e m r : ℕ) (h : powModOpt a e m = some r) :
    1 < m ∧ r = a ^ e % m := by
  unfold powModOpt at h
  split_ifs at h with hm
  have hm1 : 1 < m := by omega
  cases hcomp : comp1024 (powModStep m) (a % m, e, 1) with
  | none => rw [hcomp] at h; cases h
  | some sFin =>
    rcases sFin with ⟨bFin, eFin, accFin⟩
    rw [hcomp] at h
    cases eFin with
    | succ _ => cases h
    | zero =>
      simp only [Option.some.injEq] at h
      subst h
      have hrel := comp1024_rel (powRel_trans m) (powModStep_rel m hm1) _ _ hcomp
      have hlt : accFin < m := hrel.2 hm1
      have heq := hrel.1
      simp only [one_mul, pow_zero, mul_one, ← Nat.pow_mod, Nat.mod_eq_of_lt hlt] at heq
      exact ⟨hm1, heq.symm⟩

private lemma pocklington_dvd_sub_one (p F : ℕ) (hp : 2 < p)
    (factors : List (ℕ × ℕ × ℕ))
    (hF : (factors.map fun t => t.1 ^ t.2.1).prod = F)
    (hF_dvd : F ∣ p - 1)
    (hfac : ∀ t ∈ factors, Nat.Prime t.1 ∧ 0 < t.2.1 ∧
      t.2.2 ^ (p - 1) % p = 1 ∧
      0 < t.2.2 ^ ((p - 1) / t.1) % p ∧
      Nat.Coprime (t.2.2 ^ ((p - 1) / t.1) % p - 1) p)
    (hnd : (factors.map Prod.fst).Nodup)
    (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hℓp : ℓ ∣ p) : F ∣ ℓ - 1 := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hpe_dvd : ∀ t ∈ factors, t.1 ^ t.2.1 ∣ ℓ - 1 := by
    intro ⟨q, e, a⟩ hmem
    obtain ⟨hq, hepos, hpow1, hpos_r, hcop⟩ := hfac (q, e, a) hmem
    have hqep : q ^ e ∣ p - 1 := (List.dvd_prod (List.mem_map_of_mem hmem)).trans (hF ▸ hF_dvd)
    have hq_dvd_pm1 : q ∣ p - 1 := (dvd_pow_self q hepos.ne').trans hqep
    have ha_mod_l : (a : ZMod ℓ) ^ (p - 1) = 1 := by
      have h1 : p ∣ a ^ (p - 1) - 1 := by
        have := Nat.mod_add_div (a ^ (p - 1)) p
        rw [hpow1] at this
        have hge : 1 ≤ a ^ (p - 1) := by omega
        exact ⟨a ^ (p - 1) / p, by omega⟩
      have h2 : ℓ ∣ a ^ (p - 1) - 1 := hℓp.trans h1
      have hge : 1 ≤ a ^ (p - 1) := by
        have := Nat.mod_add_div (a ^ (p - 1)) p; rw [hpow1] at this; omega
      have h0 : ((a ^ (p - 1) - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr h2
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have ha_sub_ne : (a : ZMod ℓ) ^ ((p - 1) / q) ≠ 1 := by
      intro heq
      set r := a ^ ((p - 1) / q) % p
      have hr_cast : (r : ZMod ℓ) = 1 := by
        rw [show r = a ^ ((p - 1) / q) % p from rfl, mod_cast_zmod hℓp, Nat.cast_pow]
        exact heq
      have hℓ_r1 : ℓ ∣ r - 1 := by
        apply (ZMod.natCast_eq_zero_iff (r - 1) ℓ).mp
        rw [Nat.cast_sub hpos_r, hr_cast, Nat.cast_one, sub_self]
      have hℓ_gcd : ℓ ∣ Nat.gcd (r - 1) p := Nat.dvd_gcd hℓ_r1 hℓp
      rw [hcop.gcd_eq_one] at hℓ_gcd
      exact hℓ.ne_one (Nat.dvd_one.mp hℓ_gcd)
    set ord := orderOf (a : ZMod ℓ)
    have hord_dvd_pm1 : ord ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_mod_l
    have hord_not_dvd : ¬ ord ∣ (p - 1) / q := by
      intro hd; exact ha_sub_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hord_dvd_lm1 : ord ∣ ℓ - 1 := by
      have ha0 : (a : ZMod ℓ) ≠ 0 := by
        intro h0
        have hp1 : p - 1 ≠ 0 := by omega
        rw [h0, zero_pow hp1] at ha_mod_l
        exact zero_ne_one ha_mod_l
      exact ZMod.orderOf_dvd_card_sub_one ha0
    have hpm1_ne : p - 1 ≠ 0 := by omega
    have hord_ne : ord ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hord_dvd_pm1 (by omega))
    let _ : Fact q.Prime := ⟨hq⟩
    have hq_pow_dvd_ord : q ^ e ∣ ord := by
      have hle_e : e ≤ padicValNat q (p - 1) := (padicValNat_dvd_iff_le hpm1_ne).mp hqep
      have hval_le : padicValNat q (p - 1) ≤ padicValNat q ord := by
        by_contra hlt
        push Not at hlt
        have hdiv : (p - 1) / q * q = p - 1 := Nat.div_mul_cancel hq_dvd_pm1
        apply hord_not_dvd
        have hqdiv_ne : (p - 1) / q ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hdiv; omega
        rw [← Nat.factorization_le_iff_dvd hord_ne hqdiv_ne]
        intro r
        by_cases hrp : r.Prime
        · let _ : Fact r.Prime := ⟨hrp⟩
          rw [Nat.factorization_def ord hrp, Nat.factorization_def ((p - 1) / q) hrp]
          have hval_split : padicValNat r (p - 1) = padicValNat r ((p - 1) / q) + padicValNat r q := by
            conv_lhs => rw [← hdiv]
            exact padicValNat.mul hqdiv_ne hq.ne_zero
          by_cases hrq : r = q
          · subst hrq; rw [padicValNat.self hrp.one_lt] at hval_split; omega
          · have h0 : padicValNat r q = 0 := padicValNat.eq_zero_of_not_dvd (by
              intro hdvd; exact hrq ((Nat.prime_dvd_prime_iff_eq hrp hq).mp hdvd))
            rw [h0, add_zero] at hval_split
            have hle_r := (Nat.factorization_le_iff_dvd hord_ne hpm1_ne).mpr hord_dvd_pm1 r
            rw [Nat.factorization_def ord hrp, Nat.factorization_def (p - 1) hrp] at hle_r
            omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hrp]
      exact (padicValNat_dvd_iff_le hord_ne).mpr (hle_e.trans hval_le)
    exact hq_pow_dvd_ord.trans hord_dvd_lm1
  rw [← hF]
  clear hF hF_dvd
  induction factors with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons, List.nodup_cons] at hnd ⊢
    have ht_dvd := hpe_dvd t (by simp)
    have hts_dvd := ih (fun x hx => hfac x (by simp [hx])) hnd.2 (fun x hx => hpe_dvd x (by simp [hx]))
    have hcop_t : Nat.Coprime (t.1 ^ t.2.1) ((ts.map fun x => x.1 ^ x.2.1).prod) := by
      have hcop_list : ∀ l : List (ℕ × ℕ × ℕ), (∀ x ∈ l, Nat.Coprime (t.1 ^ t.2.1) (x.1 ^ x.2.1)) →
          Nat.Coprime (t.1 ^ t.2.1) ((l.map fun x => x.1 ^ x.2.1).prod) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.prod_cons]
          exact (hl x (by simp)).mul_right (ihx fun y hy => hl y (by simp [hy]))
      refine hcop_list ts fun x hx => ?_
      have hne : t.1 ≠ x.1 := fun h => hnd.1 (List.mem_map.mpr ⟨x, hx, h.symm⟩)
      have hpt := (hfac t (by simp)).1
      have hpx := (hfac x (by simp [hx])).1
      exact ((Nat.coprime_primes hpt hpx).mpr hne).pow t.2.1 x.2.1
    exact hcop_t.mul_dvd_of_dvd_of_dvd ht_dvd hts_dvd

private lemma prime_of_all_prime_dvd_sub_one (p F s : ℕ) (hp : 2 < p) (hFpos : 0 < F)
    (hF_dvd : F ∣ p - 1)
    (hmod : ∀ ℓ, Nat.Prime ℓ → ℓ ∣ p → F ∣ ℓ - 1)
    (hbound : p < F * F ∨
      (p < F * F * F ∧
        let R := (p - 1) / F
        let c2 := R / F
        let c1 := R % F
        c1 * c1 < 4 * c2 ∨
          (s * s < c1 * c1 - 4 * c2 ∧ c1 * c1 - 4 * c2 < (s + 1) * (s + 1)))) :
    Nat.Prime p := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  set ℓ1 := p.minFac
  have hℓ1 : Nat.Prime ℓ1 := Nat.minFac_prime hp1
  have hℓ1p : ℓ1 ∣ p := Nat.minFac_dvd p
  have hFℓ1 : F ∣ ℓ1 - 1 := hmod ℓ1 hℓ1 hℓ1p
  have hℓ1_gt : F < ℓ1 := by
    have h1 := Nat.le_of_dvd (by have := hℓ1.two_le; omega) hFℓ1; omega
  set m := p / ℓ1
  have hm_eq : ℓ1 * m = p := Nat.mul_div_cancel' hℓ1p
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hmle : m ≤ 1 := not_lt.mp hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmle with hm0 | hm1
    · rw [hm0, mul_zero] at hm_eq; omega
    · rw [hm1, mul_one] at hm_eq; exact hnp (hm_eq ▸ hℓ1)
  set ℓ2 := m.minFac
  have hℓ2 : Nat.Prime ℓ2 := Nat.minFac_prime (by omega)
  have hℓ2m : ℓ2 ∣ m := Nat.minFac_dvd m
  have hℓ2p : ℓ2 ∣ p := hℓ2m.trans ⟨ℓ1, by rw [mul_comm]; exact hm_eq.symm⟩
  have hFℓ2 : F ∣ ℓ2 - 1 := hmod ℓ2 hℓ2 hℓ2p
  have hℓ2_gt : F < ℓ2 := by
    have h1 := Nat.le_of_dvd (by have := hℓ2.two_le; omega) hFℓ2; omega
  set r := m / ℓ2
  have hr_eq : ℓ2 * r = m := Nat.mul_div_cancel' hℓ2m
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    rw [hr0, mul_zero] at hr_eq; omega
  have hp_fac : p = ℓ1 * ℓ2 * r := by rw [← hm_eq, ← hr_eq, mul_assoc]
  rcases hbound with hsq | ⟨hcub, hbls⟩
  · have : F * F < ℓ1 * ℓ2 := Nat.mul_lt_mul_of_lt_of_lt hℓ1_gt hℓ2_gt
    have : ℓ1 * ℓ2 ≤ p := by rw [hp_fac]; exact Nat.le_mul_of_pos_right _ hr_pos
    omega
  · have hr1 : r = 1 := by
      by_contra hne
      have hℓ3 : Nat.Prime r.minFac := Nat.minFac_prime (by omega)
      have hℓ3r : r.minFac ∣ r := Nat.minFac_dvd r
      have hℓ3p : r.minFac ∣ p := hℓ3r.trans ⟨ℓ1 * ℓ2, by rw [mul_comm]; exact hp_fac⟩
      have hℓ3_gt : F < r.minFac := by
        have h1 := Nat.le_of_dvd (by have := hℓ3.two_le; omega) (hmod _ hℓ3 hℓ3p); omega
      have hr_gt : F < r := lt_of_lt_of_le hℓ3_gt (Nat.le_of_dvd hr_pos hℓ3r)
      have h1 : F * F < ℓ1 * ℓ2 := Nat.mul_lt_mul_of_lt_of_lt hℓ1_gt hℓ2_gt
      have h2 : F * F * F < ℓ1 * ℓ2 * r := Nat.mul_lt_mul_of_lt_of_lt h1 hr_gt
      omega
    rw [hr1, mul_one] at hp_fac
    obtain ⟨k1, hk1⟩ := hFℓ1
    obtain ⟨k2, hk2⟩ := hFℓ2
    have hℓ1_eq : ℓ1 = k1 * F + 1 := by have := hℓ1.two_le; rw [mul_comm] at hk1; omega
    have hℓ2_eq : ℓ2 = k2 * F + 1 := by have := hℓ2.two_le; rw [mul_comm] at hk2; omega
    have hk1_pos : 1 ≤ k1 := by
      by_contra h0; have hk0 : k1 = 0 := by omega
      rw [hk0, zero_mul, zero_add] at hℓ1_eq; exact hℓ1.ne_one hℓ1_eq
    have hk2_pos : 1 ≤ k2 := by
      by_contra h0; have hk0 : k2 = 0 := by omega
      rw [hk0, zero_mul, zero_add] at hℓ2_eq; exact hℓ2.ne_one hℓ2_eq
    have hp_exp : p - 1 = (k1 * k2 * F + (k1 + k2)) * F := by
      have : p = (k1 * k2 * F + (k1 + k2)) * F + 1 := by
        rw [hp_fac, hℓ1_eq, hℓ2_eq]; ring
      omega
    have hR_eq : (p - 1) / F = k1 * k2 * F + (k1 + k2) := by
      rw [hp_exp, Nat.mul_div_cancel _ hFpos]
    have hsum_lt : k1 + k2 < F := by
      by_contra hge
      have h1 : k1 + k2 - 1 ≤ k1 * k2 := by
        cases k1 with
        | zero => omega
        | succ a =>
          cases k2 with
          | zero => omega
          | succ b =>
            simp only [Nat.succ_mul, Nat.mul_succ]
            omega
      have hprod_ge : F - 1 ≤ k1 * k2 := by omega
      have hterm1 : (F - 1) * F ≤ k1 * k2 * F := Nat.mul_le_mul_right F hprod_ge
      have hterm2 : F * F ≤ k1 * k2 * F + (k1 + k2) := by
        have hff : (F - 1) * F + F = F * F := by
          cases F with
          | zero => omega
          | succ f => simp [Nat.succ_mul]
        omega
      have hterm3 : F * F * F ≤ (k1 * k2 * F + (k1 + k2)) * F := Nat.mul_le_mul_right F hterm2
      omega
    have hc2_eq : (p - 1) / F / F = k1 * k2 := by
      rw [hR_eq, mul_comm (k1 * k2) F, Nat.mul_add_div hFpos, Nat.div_eq_of_lt hsum_lt, add_zero]
    have hc1_eq : (p - 1) / F % F = k1 + k2 := by
      rw [hR_eq, mul_comm (k1 * k2) F, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
    dsimp only at hbls
    rw [hc2_eq, hc1_eq] at hbls
    have h4le : 4 * (k1 * k2) ≤ (k1 + k2) * (k1 + k2) := by
      zify
      nlinarith [sq_nonneg ((k1 : ℤ) - (k2 : ℤ))]
    have hdisc_sq : (k1 + k2) * (k1 + k2) - 4 * (k1 * k2) =
        (Int.natAbs ((k1 : ℤ) - (k2 : ℤ))) ^ 2 := by
      zify [h4le]
      rw [sq_abs]
      ring
    rcases hbls with hlt4 | ⟨hlo, hhi⟩
    · omega
    · rw [hdisc_sq, sq] at hlo hhi
      set d := Int.natAbs ((k1 : ℤ) - (k2 : ℤ))
      have h1 : s < d := by nlinarith only [hlo]
      have h2 : d < s + 1 := by nlinarith only [hhi]
      omega

private def checkNoDupFst : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (q, _, _) :: rest => !(rest.any fun t => decide (t.1 = q)) && checkNoDupFst rest

private lemma checkNoDupFst_sound :
    ∀ l : List (ℕ × ℕ × ℕ), checkNoDupFst l = true → (l.map Prod.fst).Nodup
  | [], _ => by simp
  | (q, e, a) :: rest, h => by
    simp only [checkNoDupFst, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, checkNoDupFst_sound rest h.2⟩
    intro hm
    obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hm
    have hfalse := List.any_eq_false.mp h.1 t ht
    simp [hteq] at hfalse

private def prodPow (factors : List (ℕ × ℕ × ℕ)) : ℕ :=
  factors.foldl (fun acc t => acc * t.1 ^ t.2.1) 1

private lemma foldl_prodPow_eq (l : List (ℕ × ℕ × ℕ)) (a : ℕ) :
    l.foldl (fun acc t => acc * t.1 ^ t.2.1) a = a * (l.map fun t => t.1 ^ t.2.1).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

private lemma prodPow_eq (l : List (ℕ × ℕ × ℕ)) :
    prodPow l = (l.map fun t => t.1 ^ t.2.1).prod := by
  simp [prodPow, foldl_prodPow_eq]

private def checkBound (p F s : ℕ) : Bool :=
  if p < F * F then true
  else if p < F * F * F then
    let R := (p - 1) / F
    let c2 := R / F
    let c1 := R % F
    if c1 * c1 < 4 * c2 then true
    else
      let d := c1 * c1 - 4 * c2
      decide (s * s < d ∧ d < (s + 1) * (s + 1))
  else false

private def checkPock (p F s : ℕ) (factors : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (2 < p) && decide (0 < F) &&
    decide (prodPow factors = F) &&
    decide ((p - 1) % F = 0) &&
    checkBound p F s &&
    checkNoDupFst factors &&
    factors.all fun t =>
      decide (0 < t.2.1) &&
        decide (powModOpt t.2.2 (p - 1) p = some 1) &&
        match powModOpt t.2.2 ((p - 1) / t.1) p with
        | some r => decide (0 < r) && decide (Nat.gcd (r - 1) p = 1)
        | none => false

private def checkPock1 (p F s a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (2 < p) && decide (0 < F) &&
    decide (factors.foldl (fun acc t => acc * t.1 ^ t.2) 1 = F) &&
    decide ((p - 1) % F = 0) &&
    checkBound p F s &&
    checkNoDupFst (factors.map fun t => (t.1, t.2, a)) &&
    decide (powModOpt a (p - 1) p = some 1) &&
    factors.all fun t =>
      decide (0 < t.2) &&
        match powModOpt a ((p - 1) / t.1) p with
        | some r => decide (0 < r) && decide (Nat.gcd (r - 1) p = 1)
        | none => false

private lemma checkBound_sound (p F s : ℕ) (h : checkBound p F s = true) :
    p < F * F ∨
      (p < F * F * F ∧
        let R := (p - 1) / F
        let c2 := R / F
        let c1 := R % F
        c1 * c1 < 4 * c2 ∨
          (s * s < c1 * c1 - 4 * c2 ∧ c1 * c1 - 4 * c2 < (s + 1) * (s + 1))) := by
  unfold checkBound at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl h1
  · exact Or.inr ⟨h2, Or.inl h3⟩
  · exact Or.inr ⟨h2, Or.inr (of_decide_eq_true h)⟩

private lemma checkPock_sound (p F s : ℕ) (factors : List (ℕ × ℕ × ℕ))
    (h : checkPock p F s factors = true)
    (hprimes : ∀ t ∈ factors, Nat.Prime t.1) : Nat.Prime p := by
  unfold checkPock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hp2, hFpos⟩, hFcalc⟩, hmod0⟩, hbd⟩, hnd⟩, hall⟩ := h
  have hF_eq : (factors.map fun t => t.1 ^ t.2.1).prod = F := by
    rw [← prodPow_eq]; exact hFcalc
  have hF_dvd : F ∣ p - 1 := Nat.dvd_of_mod_eq_zero hmod0
  refine prime_of_all_prime_dvd_sub_one p F s hp2 hFpos hF_dvd ?_ (checkBound_sound p F s hbd)
  intro ℓ hℓ hℓp
  refine pocklington_dvd_sub_one p F hp2 factors hF_eq hF_dvd ?_ (checkNoDupFst_sound factors hnd) ℓ hℓ hℓp
  intro t ht
  obtain ⟨⟨hepos, hpow1_opt⟩, hrem⟩ := hall t ht
  have hpow1 : t.2.2 ^ (p - 1) % p = 1 := (powModOpt_sound _ _ _ _ hpow1_opt).2.symm
  cases hopt : powModOpt t.2.2 ((p - 1) / t.1) p with
  | none => rw [hopt] at hrem; cases hrem
  | some r =>
    rw [hopt] at hrem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrem
    have hr_eq : r = t.2.2 ^ ((p - 1) / t.1) % p := (powModOpt_sound _ _ _ _ hopt).2
    rw [hr_eq] at hrem
    exact ⟨hprimes t ht, hepos, hpow1, hrem.1, hrem.2⟩

private lemma checkPock1_sound (p F s a : ℕ) (factors : List (ℕ × ℕ))
    (h : checkPock1 p F s a factors = true)
    (hprimes : ∀ t ∈ factors, Nat.Prime t.1) : Nat.Prime p := by
  apply checkPock_sound p F s (factors.map fun t => (t.1, t.2, a))
  · unfold checkPock1 at h
    unfold checkPock
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨hp2, hFpos⟩, hFcalc⟩, hmod0⟩, hbd⟩, hnd⟩, hpow1⟩, hall⟩ := h
    have hpp : prodPow (factors.map fun t => (t.1, t.2, a)) = F := by
      rw [prodPow_eq, List.map_map]
      have hfold : factors.foldl (fun acc t => acc * t.1 ^ t.2) 1 =
          (factors.map fun t => t.1 ^ t.2).prod := by
        have hgen : ∀ (l : List (ℕ × ℕ)) (c : ℕ),
            l.foldl (fun acc t => acc * t.1 ^ t.2) c = c * (l.map fun t => t.1 ^ t.2).prod := by
          intro l; induction l with
          | nil => intro c; simp
          | cons x xs ih => intro c; simp [ih, mul_assoc]
        simpa using hgen factors 1
      exact hfold.symm.trans hFcalc
    refine ⟨⟨⟨⟨⟨⟨hp2, hFpos⟩, hpp⟩, hmod0⟩, hbd⟩, hnd⟩, ?_⟩
    intro t ht
    obtain ⟨⟨q, e⟩, hmem, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hepos, hrem⟩ := hall (q, e) hmem
    exact ⟨⟨hepos, hpow1⟩, hrem⟩
  · intro t ht
    obtain ⟨⟨q, e⟩, hmem, rfl⟩ := List.mem_map.mp ht
    exact hprimes (q, e) hmem

private lemma mem_nil_p2 : ∀ t ∈ ([] : List (ℕ × ℕ)), Nat.Prime t.1 := by simp
private lemma mem_cons_p2 {q e : ℕ} {l : List (ℕ × ℕ)} (hq : Nat.Prime q)
    (hl : ∀ t ∈ l, Nat.Prime t.1) : ∀ t ∈ (q, e) :: l, Nat.Prime t.1 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht'
  · exact hq
  · exact hl t ht'

private lemma mem_nil_p3 : ∀ t ∈ ([] : List (ℕ × ℕ × ℕ)), Nat.Prime t.1 := by simp
private lemma mem_cons_p3 {q e a : ℕ} {l : List (ℕ × ℕ × ℕ)} (hq : Nat.Prime q)
    (hl : ∀ t ∈ l, Nat.Prime t.1) : ∀ t ∈ (q, e, a) :: l, Nat.Prime t.1 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht'
  · exact hq
  · exact hl t ht'

/-! ## Section 4: Zero-Inversion Jacobian ECPP Verifier -/

private def ecDblJac (p A : ℕ) (P : Option (ℕ × ℕ × ℕ)) (dProd : ℕ) :
    Option (ℕ × ℕ × ℕ) × ℕ :=
  match P with
  | none => (none, dProd)
  | some (X1, Y1, Z1) =>
    let twoY := (2 * Y1) % p
    if twoY = 0 then (none, dProd)
    else
      let Y1sq := (Y1 * Y1) % p
      let S := (4 * X1 * Y1sq) % p
      let Z1sq := (Z1 * Z1) % p
      let Z1q := (Z1sq * Z1sq) % p
      let M := (3 * X1 * X1 + A * Z1q) % p
      let X3 := (M * M + 2 * p - (2 * S) % p) % p
      let Y3 := (M * (S + p - X3) + p - (8 * Y1sq * Y1sq) % p) % p
      let Z3 := (twoY * Z1) % p
      let d' := (dProd * twoY) % p
      forceNat X3 fun X3 => forceNat Y3 fun Y3 => forceNat Z3 fun Z3 => forceNat d' fun d' =>
        (some (X3, Y3, Z3), d')

private def ecAddJac (p A : ℕ) (P Q : Option (ℕ × ℕ × ℕ)) (dProd : ℕ) :
    Option (Option (ℕ × ℕ × ℕ) × ℕ) :=
  match P, Q with
  | none, Q => some (Q, dProd)
  | P, none => some (P, dProd)
  | some (X1, Y1, Z1), some (X2, Y2, Z2) =>
    let Z1sq := (Z1 * Z1) % p
    let Z2sq := (Z2 * Z2) % p
    let U1 := (X1 * Z2sq) % p
    let U2 := (X2 * Z1sq) % p
    let S1 := (Y1 * Z2sq * Z2) % p
    let S2 := (Y2 * Z1sq * Z1) % p
    if U1 = U2 then
      if (S1 + S2) % p = 0 then some (none, dProd)
      else if S1 = S2 then some (ecDblJac p A (some (X1, Y1, Z1)) dProd)
      else none
    else
      let H := (U2 + p - U1) % p
      let R := (S2 + p - S1) % p
      let H2 := (H * H) % p
      let H3 := (H * H2) % p
      let U1H2 := (U1 * H2) % p
      let X3 := (R * R + 3 * p - H3 - (2 * U1H2) % p) % p
      let Y3 := (R * (U1H2 + p - X3) + p - (S1 * H3) % p) % p
      let Z3 := (Z1 * Z2 * H) % p
      let d' := (dProd * H) % p
      forceNat X3 fun X3 => forceNat Y3 fun Y3 => forceNat Z3 fun Z3 => forceNat d' fun d' =>
        some (some (X3, Y3, Z3), d')

private abbrev JacState := Option (ℕ × ℕ × ℕ) × Option (ℕ × ℕ × ℕ) × ℕ × ℕ

private def ecMulJacStep (p A : ℕ) (s : JacState) : Option JacState :=
  let (cur, acc, k, dProd) := s
  if k = 0 then some (cur, acc, 0, dProd)
  else
    let step1 := if k % 2 = 1 then ecAddJac p A acc cur dProd else some (acc, dProd)
    match step1 with
    | none => none
    | some (acc', d1) =>
      if k / 2 = 0 then some (cur, acc', 0, d1)
      else
        let (cur', d2) := ecDblJac p A cur d1
        some (cur', acc', k / 2, d2)

private def checkECPP (p A B qx qy q invProd : ℕ) : Bool :=
  let disc := (4 * A * A * A + 27 * B * B) % p
  decide (3 < p) && decide (p % 2 = 1) && decide (qx < p) && decide (qy < p) &&
    decide (4 * p < (q - 1) * (q - 1)) &&
    decide ((qy * qy) % p = (qx * qx * qx + A * qx + B) % p) &&
    match comp1024 (ecMulJacStep p A) (some (qx, qy, 1), none, q, disc) with
    | some (_, none, 0, dOut) => decide ((dOut * invProd) % p = 1)
    | _ => false

private def shortW (ℓ A B : ℕ) : WeierstrassCurve.Affine (ZMod ℓ) :=
  ⟨0, 0, 0, (A : ZMod ℓ), (B : ZMod ℓ)⟩

private def jacValid (p ℓ A B : ℕ) [Fact ℓ.Prime] : Option (ℕ × ℕ × ℕ) → Prop
  | none => True
  | some (X, Y, Z) =>
    X < p ∧ Y < p ∧ Z < p ∧ (Z : ZMod ℓ) ≠ 0 ∧
      (shortW ℓ A B).Equation ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)

private def jacNS (ℓ A B : ℕ) [Fact ℓ.Prime] : Option (ℕ × ℕ × ℕ) → Prop
  | none => True
  | some (X, Y, Z) =>
    (shortW ℓ A B).Nonsingular ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)

private def jacPt {ℓ A B : ℕ} [Fact ℓ.Prime] : (O : Option (ℕ × ℕ × ℕ)) → jacNS ℓ A B O → (shortW ℓ A B).Point
  | none, _ => 0
  | some (X, Y, Z), hns =>
    WeierstrassCurve.Affine.Point.some ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) hns

private lemma shortW_nonsingular {ℓ A B : ℕ} [Fact ℓ.Prime] (hodd : 2 < ℓ)
    (hdisc : (4 * (A : ZMod ℓ) ^ 3 + 27 * (B : ZMod ℓ) ^ 2) ≠ 0)
    (x y : ZMod ℓ) (heq : (shortW ℓ A B).Equation x y) :
    (shortW ℓ A B).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  simp only [shortW, WeierstrassCurve.Affine.equation_iff, zero_mul, add_zero] at heq hx hy
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h0
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hy2 : (2 : ZMod ℓ) * y = 0 := by linear_combination hy
  have hy0 : y = 0 := (mul_eq_zero.mp hy2).resolve_left h2ne
  have heq0 : x ^ 3 + (A : ZMod ℓ) * x + (B : ZMod ℓ) = 0 := by
    rw [hy0] at heq; linear_combination -heq
  have hx0 : 3 * x ^ 2 + (A : ZMod ℓ) = 0 := by linear_combination -hx
  apply hdisc
  linear_combination (4 * (A : ZMod ℓ) + 3 * x ^ 2) * (3 * x ^ 2 + (A : ZMod ℓ)) * hx0 +
    27 * ((B : ZMod ℓ) - x ^ 3 - (A : ZMod ℓ) * x) * heq0

private lemma jacNS_of_valid {p ℓ A B : ℕ} [Fact ℓ.Prime] (hodd : 2 < ℓ)
    (hdisc : (4 * (A : ZMod ℓ) ^ 3 + 27 * (B : ZMod ℓ) ^ 2) ≠ 0)
    (O : Option (ℕ × ℕ × ℕ)) (hO : jacValid p ℓ A B O) : jacNS ℓ A B O := by
  cases O with
  | none => trivial
  | some xyz => exact shortW_nonsingular hodd hdisc _ _ hO.2.2.2.2

private lemma ecDblJac_dProd {p ℓ A : ℕ} (hℓp : ℓ ∣ p) (P : Option (ℕ × ℕ × ℕ)) (dIn : ℕ) :
    ∃ c : ℕ, ((ecDblJac p A P dIn).2 : ZMod ℓ) = (dIn : ZMod ℓ) * (c : ZMod ℓ) := by
  cases P with
  | none => exact ⟨1, by simp [ecDblJac]⟩
  | some xyz =>
    rcases xyz with ⟨X1, Y1, Z1⟩
    simp only [ecDblJac, forceNat_eq]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨(2 * Y1) % p, by rw [mod_cast_zmod hℓp, Nat.cast_mul]⟩

private lemma ecAddJac_dProd {p ℓ A : ℕ} (hℓp : ℓ ∣ p) (P Q R : Option (ℕ × ℕ × ℕ)) (dIn dOut : ℕ)
    (h : ecAddJac p A P Q dIn = some (R, dOut)) :
    ∃ c : ℕ, (dOut : ZMod ℓ) = (dIn : ZMod ℓ) * (c : ZMod ℓ) := by
  cases P with
  | none =>
    simp only [ecAddJac, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨1, by rw [h.2]; simp⟩
  | some xyz1 =>
    cases Q with
    | none =>
      simp only [ecAddJac, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨1, by rw [h.2]; simp⟩
    | some xyz2 =>
      rcases xyz1 with ⟨X1, Y1, Z1⟩
      rcases xyz2 with ⟨X2, Y2, Z2⟩
      simp only [ecAddJac, forceNat_eq] at h
      split_ifs at h with h1 h2 h3
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨1, by rw [h.2]; simp⟩
      · simp only [Option.some.injEq] at h
        have hd : dOut = (ecDblJac p A (some (X1, Y1, Z1)) dIn).2 := (congrArg Prod.snd h).symm
        rw [hd]
        exact ecDblJac_dProd hℓp (some (X1, Y1, Z1)) dIn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        refine ⟨(X2 * (Z1 * Z1 % p) % p + p - X1 * (Z2 * Z2 % p) % p) % p, ?_⟩
        rw [← h.2, mod_cast_zmod hℓp, Nat.cast_mul]

private lemma ecDblJac_sound {p ℓ A B : ℕ} [Fact ℓ.Prime] (hodd : 2 < ℓ) (hℓp : ℓ ∣ p) (hp_pos : 0 < p)
    (hdisc : (4 * (A : ZMod ℓ) ^ 3 + 27 * (B : ZMod ℓ) ^ 2) ≠ 0)
    (P : Option (ℕ × ℕ × ℕ)) (dIn : ℕ)
    (hP : jacValid p ℓ A B P)
    (hdOut : ((ecDblJac p A P dIn).2 : ZMod ℓ) ≠ 0) :
    jacValid p ℓ A B (ecDblJac p A P dIn).1 ∧
      (∀ (hp : jacNS ℓ A B P) (hr : jacNS ℓ A B (ecDblJac p A P dIn).1),
        jacPt P hp + jacPt P hp = jacPt (ecDblJac p A P dIn).1 hr) := by
  have hp0 : (p : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff p ℓ).mpr hℓp
  cases P with
  | none => exact ⟨trivial, fun _ _ => by simp [ecDblJac, jacPt]⟩
  | some xyz =>
    rcases xyz with ⟨X1, Y1, Z1⟩
    obtain ⟨hX1, hY1, hZ1, hZ1ne, heq1⟩ := hP
    set twoY := (2 * Y1) % p
    by_cases h2y0 : twoY = 0
    · have hres : ecDblJac p A (some (X1, Y1, Z1)) dIn = (none, dIn) := by
        simp [ecDblJac, twoY, h2y0]
      rw [hres]
      refine ⟨trivial, fun hp _ => ?_⟩
      dsimp only [jacPt, jacNS] at hp ⊢
      have hY1_2 : (2 : ZMod ℓ) * (Y1 : ZMod ℓ) = 0 := by
        have h1 := mod_cast_zmod hℓp (2 * Y1)
        change (twoY : ZMod ℓ) = _ at h1
        rw [h2y0, Nat.cast_zero] at h1
        push_cast at h1; exact h1.symm
      have hy_eq : (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3 =
          (shortW ℓ A B).negY ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) ((Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3) := by
        simp only [shortW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
        have h2 : (2 : ZMod ℓ) * ((Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3) = 0 := by
          rw [mul_div_assoc', hY1_2, zero_div]
        linear_combination h2
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy_eq
    · set Y1sq := (Y1 * Y1) % p
      set S := (4 * X1 * Y1sq) % p
      set Z1sq := (Z1 * Z1) % p
      set Z1q := (Z1sq * Z1sq) % p
      set M := (3 * X1 * X1 + A * Z1q) % p
      set X3 := (M * M + 2 * p - (2 * S) % p) % p
      set Y3 := (M * (S + p - X3) + p - (8 * Y1sq * Y1sq) % p) % p
      set Z3 := (twoY * Z1) % p
      have hres : ecDblJac p A (some (X1, Y1, Z1)) dIn = (some (X3, Y3, Z3), (dIn * twoY) % p) := by
        simp [ecDblJac, forceNat_eq, twoY, h2y0, Y1sq, S, Z1sq, Z1q, M, X3, Y3, Z3]
      rw [hres] at hdOut ⊢
      have htwoY_cast : (twoY : ZMod ℓ) = 2 * (Y1 : ZMod ℓ) := by
        dsimp only [twoY]; rw [mod_cast_zmod hℓp]; push_cast; rfl
      have h2Y_ne : 2 * (Y1 : ZMod ℓ) ≠ 0 := by
        rw [mod_cast_zmod hℓp, Nat.cast_mul, htwoY_cast] at hdOut
        exact (mul_ne_zero_iff.mp hdOut).2
      have hZ3_cast : (Z3 : ZMod ℓ) = 2 * (Y1 : ZMod ℓ) * (Z1 : ZMod ℓ) := by
        dsimp only [Z3]; rw [mod_cast_zmod hℓp, Nat.cast_mul, htwoY_cast]
      have hZ3_ne : (Z3 : ZMod ℓ) ≠ 0 := by rw [hZ3_cast]; exact mul_ne_zero h2Y_ne hZ1ne
      set x1 : ZMod ℓ := (X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2
      set y1 : ZMod ℓ := (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3
      have hy_ne_neg : y1 ≠ (shortW ℓ A B).negY x1 y1 := by
        simp only [shortW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
        intro h0
        have h2y1 : 2 * y1 = 0 := by linear_combination h0
        have hZ3p : (Z1 : ZMod ℓ) ^ 3 ≠ 0 := pow_ne_zero 3 hZ1ne
        have : 2 * (Y1 : ZMod ℓ) = 0 := by
          have := congrArg (· * (Z1 : ZMod ℓ) ^ 3) h2y1
          simp only [y1, zero_mul] at this
          rw [mul_div_assoc', div_mul_cancel₀ _ hZ3p] at this
          exact this
        exact h2Y_ne this
      have hY1sq_c : (Y1sq : ZMod ℓ) = (Y1 : ZMod ℓ) ^ 2 := by
        dsimp only [Y1sq]; rw [mod_cast_zmod hℓp (Y1 * Y1)]; push_cast; ring
      have hS_c : (S : ZMod ℓ) = 4 * (X1 : ZMod ℓ) * (Y1 : ZMod ℓ) ^ 2 := by
        dsimp only [S]; rw [mod_cast_zmod hℓp (4 * X1 * Y1sq)]; push_cast; rw [hY1sq_c]
      have hZ1sq_c : (Z1sq : ZMod ℓ) = (Z1 : ZMod ℓ) ^ 2 := by
        dsimp only [Z1sq]; rw [mod_cast_zmod hℓp (Z1 * Z1)]; push_cast; ring
      have hZ1q_c : (Z1q : ZMod ℓ) = (Z1 : ZMod ℓ) ^ 4 := by
        dsimp only [Z1q]; rw [mod_cast_zmod hℓp (Z1sq * Z1sq)]; push_cast; rw [hZ1sq_c]; ring
      have hM_c : (M : ZMod ℓ) = 3 * (X1 : ZMod ℓ) ^ 2 + (A : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 4 := by
        dsimp only [M]; rw [mod_cast_zmod hℓp (3 * X1 * X1 + A * Z1q)]; push_cast; rw [hZ1q_c]; ring
      have hX3_c : (X3 : ZMod ℓ) = (M : ZMod ℓ) ^ 2 - 2 * (S : ZMod ℓ) := by
        have hle : (2 * S) % p ≤ M * M + 2 * p := by have := Nat.mod_lt (2 * S) hp_pos; omega
        have h1 : (X3 : ZMod ℓ) = ((M * M + 2 * p - (2 * S) % p : ℕ) : ZMod ℓ) :=
          mod_cast_zmod hℓp (M * M + 2 * p - (2 * S) % p)
        rw [h1, Nat.cast_sub hle, mod_cast_zmod hℓp (2 * S)]
        push_cast; rw [hp0]; ring
      have hY3_c : (Y3 : ZMod ℓ) = (M : ZMod ℓ) * ((S : ZMod ℓ) - (X3 : ZMod ℓ)) - 8 * (Y1 : ZMod ℓ) ^ 4 := by
        have hX3lt : X3 < p := Nat.mod_lt _ hp_pos
        have hle1 : X3 ≤ S + p := by omega
        have hle2 : (8 * Y1sq * Y1sq) % p ≤ M * (S + p - X3) + p := by
          have := Nat.mod_lt (8 * Y1sq * Y1sq) hp_pos; omega
        have h1 : (Y3 : ZMod ℓ) = ((M * (S + p - X3) + p - (8 * Y1sq * Y1sq) % p : ℕ) : ZMod ℓ) :=
          mod_cast_zmod hℓp (M * (S + p - X3) + p - (8 * Y1sq * Y1sq) % p)
        rw [h1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle1,
          mod_cast_zmod hℓp (8 * Y1sq * Y1sq)]
        push_cast; rw [hY1sq_c, hp0]; ring
      have h2ne : (2 : ZMod ℓ) ≠ 0 := (mul_ne_zero_iff.mp h2Y_ne).1
      have hY1ne : (Y1 : ZMod ℓ) ≠ 0 := (mul_ne_zero_iff.mp h2Y_ne).2
      have hslope : (shortW ℓ A B).slope x1 x1 y1 y1 = (M : ZMod ℓ) / (Z3 : ZMod ℓ) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
        simp only [shortW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
        have h2y_ne' : y1 - -y1 ≠ 0 := by
          intro h0; apply hy_ne_neg; simp only [shortW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
          exact sub_eq_zero.mp h0
        rw [div_eq_div_iff h2y_ne' hZ3_ne, hM_c, hZ3_cast]
        dsimp only [x1, y1]
        field_simp [hZ1ne]
        ring
      have hx3_eq : (X3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 2 =
          (shortW ℓ A B).addX x1 x1 ((shortW ℓ A B).slope x1 x1 y1 y1) := by
        rw [hslope]
        simp only [shortW, WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero]
        rw [hX3_c, hS_c, hZ3_cast]
        dsimp only [x1]
        field_simp [hZ1ne, h2ne, hY1ne]
        ring
      have hy3_eq : (Y3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 3 =
          (shortW ℓ A B).addY x1 x1 y1 ((shortW ℓ A B).slope x1 x1 y1 y1) := by
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, ← hx3_eq, hslope]
        simp only [shortW, zero_mul, sub_zero]
        rw [hY3_c, hS_c, hZ3_cast]
        dsimp only [x1, y1]
        field_simp [hZ1ne, h2ne, hY1ne]
        ring
      have hns1 := shortW_nonsingular hodd hdisc x1 y1 heq1
      have hns3 := WeierstrassCurve.Affine.nonsingular_add hns1 hns1 (fun h => hy_ne_neg h.2)
      have hns3' : (shortW ℓ A B).Nonsingular ((X3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 2)
          ((Y3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 3) := by rw [hx3_eq, hy3_eq]; exact hns3
      refine ⟨⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, hZ3_ne, hns3'.1⟩,
        fun hp hr => ?_⟩
      dsimp only [jacPt, jacNS] at hp hr ⊢
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx3_eq.symm, hy3_eq.symm⟩

private lemma ecAddJac_sound {p ℓ A B : ℕ} [Fact ℓ.Prime] (hodd : 2 < ℓ) (hℓp : ℓ ∣ p) (hp_pos : 0 < p)
    (hdisc : (4 * (A : ZMod ℓ) ^ 3 + 27 * (B : ZMod ℓ) ^ 2) ≠ 0)
    (P Q R : Option (ℕ × ℕ × ℕ)) (dIn dOut : ℕ)
    (hP : jacValid p ℓ A B P) (hQ : jacValid p ℓ A B Q)
    (hadd : ecAddJac p A P Q dIn = some (R, dOut))
    (hdOut : (dOut : ZMod ℓ) ≠ 0) :
    jacValid p ℓ A B R ∧
      (∀ (hp : jacNS ℓ A B P) (hq : jacNS ℓ A B Q) (hr : jacNS ℓ A B R),
        jacPt P hp + jacPt Q hq = jacPt R hr) := by
  have hp0 : (p : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff p ℓ).mpr hℓp
  cases P with
  | none =>
    simp only [ecAddJac, Option.some.injEq, Prod.mk.injEq] at hadd
    obtain ⟨rfl, rfl⟩ := hadd
    exact ⟨hQ, fun _ _ _ => by simp [jacPt]⟩
  | some xyz1 =>
    cases Q with
    | none =>
      simp only [ecAddJac, Option.some.injEq, Prod.mk.injEq] at hadd
      obtain ⟨rfl, rfl⟩ := hadd
      exact ⟨hP, fun _ _ _ => by simp [jacPt]⟩
    | some xyz2 =>
      rcases xyz1 with ⟨X1, Y1, Z1⟩
      rcases xyz2 with ⟨X2, Y2, Z2⟩
      obtain ⟨hX1, hY1, hZ1, hZ1ne, heq1⟩ := hP
      obtain ⟨hX2, hY2, hZ2, hZ2ne, heq2⟩ := hQ
      set Z1sq := (Z1 * Z1) % p
      set Z2sq := (Z2 * Z2) % p
      set U1 := (X1 * Z2sq) % p
      set U2 := (X2 * Z1sq) % p
      set S1 := (Y1 * Z2sq * Z2) % p
      set S2 := (Y2 * Z1sq * Z1) % p
      set x1 : ZMod ℓ := (X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2
      set y1 : ZMod ℓ := (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3
      set x2 : ZMod ℓ := (X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2
      set y2 : ZMod ℓ := (Y2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 3
      have hU1_c : (U1 : ZMod ℓ) = (X1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 2 := by
        dsimp only [U1, Z2sq]; rw [mod_cast_zmod hℓp, Nat.cast_mul, mod_cast_zmod hℓp]; push_cast; ring
      have hU2_c : (U2 : ZMod ℓ) = (X2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 2 := by
        dsimp only [U2, Z1sq]; rw [mod_cast_zmod hℓp, Nat.cast_mul, mod_cast_zmod hℓp]; push_cast; ring
      have hS1_c : (S1 : ZMod ℓ) = (Y1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 3 := by
        dsimp only [S1, Z2sq]; rw [mod_cast_zmod hℓp, Nat.cast_mul, Nat.cast_mul, mod_cast_zmod hℓp]
        push_cast; ring
      have hS2_c : (S2 : ZMod ℓ) = (Y2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 3 := by
        dsimp only [S2, Z1sq]; rw [mod_cast_zmod hℓp, Nat.cast_mul, Nat.cast_mul, mod_cast_zmod hℓp]
        push_cast; ring
      have hadd' : (if U1 = U2 then
          if (S1 + S2) % p = 0 then some (none, dIn)
          else if S1 = S2 then some (ecDblJac p A (some (X1, Y1, Z1)) dIn)
          else none
        else
          let H := (U2 + p - U1) % p
          let R_s := (S2 + p - S1) % p
          let H2 := (H * H) % p
          let H3 := (H * H2) % p
          let U1H2 := (U1 * H2) % p
          let X3 := (R_s * R_s + 3 * p - H3 - (2 * U1H2) % p) % p
          let Y3 := (R_s * (U1H2 + p - X3) + p - (S1 * H3) % p) % p
          let Z3 := (Z1 * Z2 * H) % p
          some (some (X3, Y3, Z3), (dIn * H) % p)) = some (R, dOut) := by
        simpa [ecAddJac, forceNat_eq, Z1sq, Z2sq, U1, U2, S1, S2] using hadd
      by_cases hU : U1 = U2
      · rw [if_pos hU] at hadd'
        have hx12 : x1 = x2 := by
          dsimp only [x1, x2]
          rw [div_eq_div_iff (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)]
          rw [← hU1_c, ← hU2_c, hU]
        by_cases hSsum : (S1 + S2) % p = 0
        · rw [if_pos hSsum, Option.some.injEq, Prod.mk.injEq] at hadd'
          obtain ⟨rfl, rfl⟩ := hadd'
          refine ⟨trivial, fun hp hq _ => ?_⟩
          dsimp only [jacPt, jacNS] at hp hq ⊢
          have hS0 : (S1 : ZMod ℓ) + (S2 : ZMod ℓ) = 0 := by
            have := mod_cast_zmod hℓp (S1 + S2)
            rw [hSsum, Nat.cast_zero] at this; push_cast at this; exact this.symm
          have hy12 : y1 = (shortW ℓ A B).negY x2 y2 := by
            simp only [shortW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
            dsimp only [y1, y2]
            rw [eq_neg_iff_add_eq_zero, div_add_div _ _ (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne),
              div_eq_zero_iff]
            left
            rw [hS1_c, hS2_c] at hS0
            linear_combination hS0
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx12 hy12
        · rw [if_neg hSsum] at hadd'
          by_cases hSeq : S1 = S2
          · rw [if_pos hSeq, Option.some.injEq] at hadd'
            have hR_eq : R = (ecDblJac p A (some (X1, Y1, Z1)) dIn).1 := (congrArg Prod.fst hadd').symm
            have hd_eq : dOut = (ecDblJac p A (some (X1, Y1, Z1)) dIn).2 := (congrArg Prod.snd hadd').symm
            rw [hd_eq] at hdOut
            have ⟨hval, hdbl_eq⟩ := ecDblJac_sound hodd hℓp hp_pos hdisc (some (X1, Y1, Z1)) dIn
              ⟨hX1, hY1, hZ1, hZ1ne, heq1⟩ hdOut
            rw [← hR_eq] at hval hdbl_eq
            have hy12 : y1 = y2 := by
              dsimp only [y1, y2]
              rw [div_eq_div_iff (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne), ← hS1_c, ← hS2_c, hSeq]
            refine ⟨hval, fun hp hq hr => ?_⟩
            have hPQ : jacPt (some (X1, Y1, Z1)) hp = jacPt (some (X2, Y2, Z2)) hq := by
              dsimp only [jacPt, jacNS] at hp hq ⊢
              simp only [WeierstrassCurve.Affine.Point.some.injEq]
              exact ⟨hx12, hy12⟩
            rw [← hPQ]
            exact hdbl_eq hp hr
          · rw [if_neg hSeq] at hadd'; cases hadd'
      · rw [if_neg hU] at hadd'
        dsimp only at hadd'
        simp only [Option.some.injEq, Prod.mk.injEq] at hadd'
        set H := (U2 + p - U1) % p
        set R_s := (S2 + p - S1) % p
        set H2 := (H * H) % p
        set H3 := (H * H2) % p
        set U1H2 := (U1 * H2) % p
        set X3 := (R_s * R_s + 3 * p - H3 - (2 * U1H2) % p) % p
        set Y3 := (R_s * (U1H2 + p - X3) + p - (S1 * H3) % p) % p
        set Z3 := (Z1 * Z2 * H) % p
        obtain ⟨rfl, rfl⟩ := hadd'
        have hH_c : (H : ZMod ℓ) = (U2 : ZMod ℓ) - (U1 : ZMod ℓ) := by
          have hU1lt : U1 < p := Nat.mod_lt _ hp_pos
          have hle : U1 ≤ U2 + p := by omega
          have h1 : (H : ZMod ℓ) = ((U2 + p - U1 : ℕ) : ZMod ℓ) := mod_cast_zmod hℓp (U2 + p - U1)
          rw [h1, Nat.cast_sub hle, Nat.cast_add, hp0, add_zero]
        have hH_ne : (H : ZMod ℓ) ≠ 0 := by
          rw [mod_cast_zmod hℓp (dIn * H), Nat.cast_mul] at hdOut
          exact (mul_ne_zero_iff.mp hdOut).2
        have hx_ne : x1 ≠ x2 := by
          intro hx
          apply hH_ne
          rw [hH_c, hU1_c, hU2_c]
          dsimp only [x1, x2] at hx
          rw [div_eq_div_iff (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)] at hx
          linear_combination -hx
        have hR_c : (R_s : ZMod ℓ) = (S2 : ZMod ℓ) - (S1 : ZMod ℓ) := by
          have hS1lt : S1 < p := Nat.mod_lt _ hp_pos
          have hle : S1 ≤ S2 + p := by omega
          have h1 : (R_s : ZMod ℓ) = ((S2 + p - S1 : ℕ) : ZMod ℓ) := mod_cast_zmod hℓp (S2 + p - S1)
          rw [h1, Nat.cast_sub hle, Nat.cast_add, hp0, add_zero]
        have hH2_c : (H2 : ZMod ℓ) = (H : ZMod ℓ) ^ 2 := by
          have h1 : (H2 : ZMod ℓ) = ((H * H : ℕ) : ZMod ℓ) := mod_cast_zmod hℓp (H * H)
          rw [h1]; push_cast; ring
        have hH3_c : (H3 : ZMod ℓ) = (H : ZMod ℓ) ^ 3 := by
          have h1 : (H3 : ZMod ℓ) = ((H * H2 : ℕ) : ZMod ℓ) := mod_cast_zmod hℓp (H * H2)
          rw [h1, Nat.cast_mul, hH2_c]; ring
        have hU1H2_c : (U1H2 : ZMod ℓ) = (U1 : ZMod ℓ) * (H : ZMod ℓ) ^ 2 := by
          have h1 : (U1H2 : ZMod ℓ) = ((U1 * H2 : ℕ) : ZMod ℓ) := mod_cast_zmod hℓp (U1 * H2)
          rw [h1, Nat.cast_mul, hH2_c]
        have hZ3_c : (Z3 : ZMod ℓ) = (Z1 : ZMod ℓ) * (Z2 : ZMod ℓ) * (H : ZMod ℓ) := by
          have h1 : (Z3 : ZMod ℓ) = ((Z1 * Z2 * H : ℕ) : ZMod ℓ) := mod_cast_zmod hℓp (Z1 * Z2 * H)
          rw [h1]; push_cast; rfl
        have hZ3_ne : (Z3 : ZMod ℓ) ≠ 0 := by
          rw [hZ3_c]; exact mul_ne_zero (mul_ne_zero hZ1ne hZ2ne) hH_ne
        have hX3_c : (X3 : ZMod ℓ) = (R_s : ZMod ℓ) ^ 2 - (H : ZMod ℓ) ^ 3 - 2 * (U1 : ZMod ℓ) * (H : ZMod ℓ) ^ 2 := by
          have hH3lt : H3 < p := Nat.mod_lt _ hp_pos
          have h2lt : (2 * U1H2) % p < p := Nat.mod_lt _ hp_pos
          have hle : H3 + (2 * U1H2) % p ≤ R_s * R_s + 3 * p := by omega
          have h1 : (X3 : ZMod ℓ) = ((R_s * R_s + 3 * p - H3 - (2 * U1H2) % p : ℕ) : ZMod ℓ) :=
            mod_cast_zmod hℓp (R_s * R_s + 3 * p - H3 - (2 * U1H2) % p)
          rw [h1, Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
            Nat.cast_mul, Nat.cast_ofNat, mod_cast_zmod hℓp (2 * U1H2), Nat.cast_mul, Nat.cast_ofNat,
            hH3_c, hU1H2_c, hp0]
          ring
        have hY3_c : (Y3 : ZMod ℓ) =
            (R_s : ZMod ℓ) * ((U1 : ZMod ℓ) * (H : ZMod ℓ) ^ 2 - (X3 : ZMod ℓ)) - (S1 : ZMod ℓ) * (H : ZMod ℓ) ^ 3 := by
          have hX3lt : X3 < p := Nat.mod_lt _ hp_pos
          have hle1 : X3 ≤ U1H2 + p := by omega
          have hle2 : (S1 * H3) % p ≤ R_s * (U1H2 + p - X3) + p := by
            have := Nat.mod_lt (S1 * H3) hp_pos; omega
          have h1 : (Y3 : ZMod ℓ) = ((R_s * (U1H2 + p - X3) + p - (S1 * H3) % p : ℕ) : ZMod ℓ) :=
            mod_cast_zmod hℓp (R_s * (U1H2 + p - X3) + p - (S1 * H3) % p)
          rw [h1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_add,
            mod_cast_zmod hℓp (S1 * H3), Nat.cast_mul, hU1H2_c, hH3_c, hp0]
          ring
        have hslope : (shortW ℓ A B).slope x1 x2 y1 y2 = (R_s : ZMod ℓ) / (Z3 : ZMod ℓ) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, div_eq_div_iff (sub_ne_zero.mpr hx_ne) hZ3_ne,
            hR_c, hZ3_c, hH_c, hU1_c, hU2_c, hS1_c, hS2_c]
          dsimp only [x1, x2, y1, y2]
          field_simp [hZ1ne, hZ2ne]
          ring
        have hx3_eq : (X3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 2 =
            (shortW ℓ A B).addX x1 x2 ((shortW ℓ A B).slope x1 x2 y1 y2) := by
          rw [hslope]
          simp only [shortW, WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero]
          rw [hX3_c, hZ3_c, hH_c, hU1_c, hU2_c]
          dsimp only [x1, x2]
          have hsub_ne : (X2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 2 - (X1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 2 ≠ 0 := by
            rw [← hU1_c, ← hU2_c, ← hH_c]; exact hH_ne
          field_simp [hZ1ne, hZ2ne, hsub_ne]
          ring
        have hy3_eq : (Y3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 3 =
            (shortW ℓ A B).addY x1 x2 y1 ((shortW ℓ A B).slope x1 x2 y1 y2) := by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, ← hx3_eq, hslope]
          simp only [shortW, zero_mul, sub_zero]
          rw [hY3_c, hZ3_c, hH_c, hU1_c, hU2_c, hS1_c]
          dsimp only [x1, y1]
          have hsub_ne : (X2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 2 - (X1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 2 ≠ 0 := by
            rw [← hU1_c, ← hU2_c, ← hH_c]; exact hH_ne
          field_simp [hZ1ne, hZ2ne, hsub_ne]
          ring
        have hns1 := shortW_nonsingular hodd hdisc x1 y1 heq1
        have hns2 := shortW_nonsingular hodd hdisc x2 y2 heq2
        have hns3 := WeierstrassCurve.Affine.nonsingular_add hns1 hns2 (fun h => hx_ne h.1)
        have hns3' : (shortW ℓ A B).Nonsingular ((X3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 2)
            ((Y3 : ZMod ℓ) / (Z3 : ZMod ℓ) ^ 3) := by rw [hx3_eq, hy3_eq]; exact hns3
        refine ⟨⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, hZ3_ne, hns3'.1⟩,
          fun hp hq hr => ?_⟩
        dsimp only [jacPt, jacNS] at hp hq hr ⊢
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx3_eq.symm, hy3_eq.symm⟩

private def DProdRel (ℓ : ℕ) (s1 s2 : JacState) : Prop :=
  ∃ c : ℕ, (s2.2.2.2 : ZMod ℓ) = (s1.2.2.2 : ZMod ℓ) * (c : ZMod ℓ)

private lemma dProdRel_trans {ℓ : ℕ} (a b c : JacState)
    (h1 : DProdRel ℓ a b) (h2 : DProdRel ℓ b c) : DProdRel ℓ a c := by
  obtain ⟨m1, hm1⟩ := h1; obtain ⟨m2, hm2⟩ := h2
  exact ⟨m1 * m2, by rw [hm2, hm1]; push_cast; ring⟩

private lemma ecMulJacStep_dProd {p ℓ A : ℕ} (hℓp : ℓ ∣ p) (s1 s2 : JacState)
    (h : ecMulJacStep p A s1 = some s2) : DProdRel ℓ s1 s2 := by
  rcases s1 with ⟨cur, acc, k, dIn⟩
  unfold ecMulJacStep at h
  dsimp only at h
  by_cases hk0 : k = 0
  · rw [if_pos hk0, Option.some.injEq] at h; subst h; exact ⟨1, by simp⟩
  · rw [if_neg hk0] at h
    by_cases hodd_k : k % 2 = 1
    · rw [if_pos hodd_k] at h
      cases hadd : ecAddJac p A acc cur dIn with
      | none => rw [hadd] at h; cases h
      | some p1 =>
        rcases p1 with ⟨acc', d1⟩
        rw [hadd] at h
        dsimp only at h
        obtain ⟨c1, hc1⟩ := ecAddJac_dProd hℓp acc cur acc' dIn d1 hadd
        by_cases hhalf : k / 2 = 0
        · rw [if_pos hhalf, Option.some.injEq] at h; subst h; exact ⟨c1, hc1⟩
        · rw [if_neg hhalf, Option.some.injEq] at h; subst h
          obtain ⟨c2, hc2⟩ := ecDblJac_dProd (A := A) hℓp cur d1
          exact ⟨c1 * c2, by rw [hc2, hc1]; push_cast; ring⟩
    · rw [if_neg hodd_k] at h; dsimp only at h
      have hhalf : k / 2 ≠ 0 := by omega
      rw [if_neg hhalf, Option.some.injEq] at h; subst h
      exact ecDblJac_dProd (A := A) hℓp cur dIn

private def JacRel (p ℓ A B : ℕ) [Fact ℓ.Prime] (s1 s2 : JacState) : Prop :=
  DProdRel ℓ s1 s2 ∧
  ((s2.2.2.2 : ZMod ℓ) ≠ 0 → jacValid p ℓ A B s1.1 → jacValid p ℓ A B s1.2.1 →
    jacValid p ℓ A B s2.1 ∧ jacValid p ℓ A B s2.2.1 ∧
    (∀ (hc1 : jacNS ℓ A B s1.1) (ha1 : jacNS ℓ A B s1.2.1)
       (hc2 : jacNS ℓ A B s2.1) (ha2 : jacNS ℓ A B s2.2.1),
      jacPt s1.2.1 ha1 + s1.2.2.1 • jacPt s1.1 hc1 =
        jacPt s2.2.1 ha2 + s2.2.2.1 • jacPt s2.1 hc2))

private lemma jacRel_trans {p ℓ A B : ℕ} [Fact ℓ.Prime] (hodd : 2 < ℓ)
    (hdisc : (4 * (A : ZMod ℓ) ^ 3 + 27 * (B : ZMod ℓ) ^ 2) ≠ 0) :
    ∀ s1 s2 s3, JacRel p ℓ A B s1 s2 → JacRel p ℓ A B s2 s3 → JacRel p ℓ A B s1 s3 := by
  intro s1 s2 s3 h12 h23
  obtain ⟨hd12, hr12⟩ := h12
  obtain ⟨hd23, hr23⟩ := h23
  refine ⟨dProdRel_trans s1 s2 s3 hd12 hd23, ?_⟩
  intro hd3 hc1 ha1
  obtain ⟨m2, hm2⟩ := hd23
  have hd2 : (s2.2.2.2 : ZMod ℓ) ≠ 0 := by rw [hm2] at hd3; exact (mul_ne_zero_iff.mp hd3).1
  obtain ⟨hc2, ha2, heq1⟩ := hr12 hd2 hc1 ha1
  obtain ⟨hc3, ha3, heq2⟩ := hr23 hd3 hc2 ha2
  refine ⟨hc3, ha3, fun hc1n ha1n hc3n ha3n => ?_⟩
  have hc2n := jacNS_of_valid hodd hdisc s2.1 hc2
  have ha2n := jacNS_of_valid hodd hdisc s2.2.1 ha2
  exact (heq1 hc1n ha1n hc2n ha2n).trans (heq2 hc2n ha2n hc3n ha3n)

private lemma ecMulJacStep_rel {p ℓ A B : ℕ} [Fact ℓ.Prime] (hodd : 2 < ℓ) (hℓp : ℓ ∣ p) (hp_pos : 0 < p)
    (hdisc : (4 * (A : ZMod ℓ) ^ 3 + 27 * (B : ZMod ℓ) ^ 2) ≠ 0) :
    ∀ s1 s2, ecMulJacStep p A s1 = some s2 → JacRel p ℓ A B s1 s2 := by
  intro s1 s2 h
  refine ⟨ecMulJacStep_dProd hℓp s1 s2 h, ?_⟩
  rcases s1 with ⟨cur, acc, k, dIn⟩
  unfold ecMulJacStep at h
  dsimp only at h
  by_cases hk0 : k = 0
  · rw [if_pos hk0, Option.some.injEq] at h; subst h
    exact fun _ hc ha => ⟨hc, ha, fun _ _ _ _ => by simp [hk0]⟩
  · rw [if_neg hk0] at h
    by_cases hodd_k : k % 2 = 1
    · rw [if_pos hodd_k] at h
      cases hadd : ecAddJac p A acc cur dIn with
      | none => rw [hadd] at h; cases h
      | some p1 =>
        rcases p1 with ⟨acc', d1⟩
        rw [hadd] at h
        dsimp only at h
        by_cases hhalf : k / 2 = 0
        · rw [if_pos hhalf, Option.some.injEq] at h; subst h
          intro hd1 hc ha
          have ⟨hacc', heq1⟩ := ecAddJac_sound hodd hℓp hp_pos hdisc acc cur acc' dIn d1 ha hc hadd hd1
          refine ⟨hc, hacc', fun hcn han _ ha'n => ?_⟩
          have hk1 : k = 1 := by omega
          rw [hk1, one_nsmul, zero_nsmul, add_zero]
          exact heq1 han hcn ha'n
        · rw [if_neg hhalf, Option.some.injEq] at h; subst h
          intro hd2 hc ha
          obtain ⟨m2, hm2⟩ := ecDblJac_dProd (A := A) hℓp cur d1
          have hd1 : (d1 : ZMod ℓ) ≠ 0 := by rw [hm2] at hd2; exact (mul_ne_zero_iff.mp hd2).1
          have ⟨hacc', heq1⟩ := ecAddJac_sound hodd hℓp hp_pos hdisc acc cur acc' dIn d1 ha hc hadd hd1
          have ⟨hcur', heq2⟩ := ecDblJac_sound hodd hℓp hp_pos hdisc cur d1 hc hd2
          refine ⟨hcur', hacc', fun hcn han hc'n ha'n => ?_⟩
          rw [← heq1 han hcn ha'n, ← heq2 hcn hc'n]
          have hk_eq : k = 2 * (k / 2) + 1 := by omega
          conv_lhs => rw [hk_eq]
          rw [add_nsmul, one_nsmul, mul_nsmul, two_nsmul]
          abel
    · rw [if_neg hodd_k] at h; dsimp only at h
      have hhalf_ne : k / 2 ≠ 0 := by omega
      rw [if_neg hhalf_ne, Option.some.injEq] at h; subst h
      intro hd2 hc ha
      have ⟨hcur', heq2⟩ := ecDblJac_sound hodd hℓp hp_pos hdisc cur dIn hc hd2
      refine ⟨hcur', ha, fun hcn han hc'n ha'n => ?_⟩
      rw [← heq2 hcn hc'n]
      have hk_eq : k = 2 * (k / 2) := by omega
      conv_lhs => rw [hk_eq]
      rw [mul_nsmul, two_nsmul]

private lemma card_shortW_le {ℓ A B : ℕ} [Fact ℓ.Prime] :
    ∃ (_ : Fintype (shortW ℓ A B).Point), Fintype.card (shortW ℓ A B).Point ≤ 2 * ℓ + 1 := by
  let enc : (shortW ℓ A B).Point → Option (ZMod ℓ × Bool)
    | 0 => none
    | WeierstrassCurve.Affine.Point.some x y _ => some (x, decide (y.val ≤ (-y).val))
  have hinj : Function.Injective enc := by
    intro P Q h
    cases P with
    | zero => cases Q with | zero => rfl | some _ _ _ => simp [enc] at h
    | some x1 y1 h1 =>
      cases Q with
      | zero => simp [enc] at h
      | some x2 y2 h2 =>
        simp only [enc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, hb⟩ := h
        rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | hneg
        · rfl
        · simp only [shortW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at hneg
          by_cases h12 : y1 = y2
          · subst h12; rfl
          · exfalso
            have hval_ne : y1.val ≠ y2.val := fun hv => h12 (ZMod.val_injective ℓ hv)
            have hneg2 : -y1 = y2 := by rw [hneg, neg_neg]
            rw [hneg2, ← hneg] at hb
            by_cases hle : y1.val ≤ y2.val
            · have hlt : ¬ y2.val ≤ y1.val := by omega
              simp [hle, hlt] at hb
            · have hle2 : y2.val ≤ y1.val := by omega
              simp [hle, hle2] at hb
  let : Fintype (shortW ℓ A B).Point := Fintype.ofInjective enc hinj
  refine ⟨inferInstance, ?_⟩
  have hle := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hle
  omega

private lemma checkECPP_sound (p A B qx qy q invProd : ℕ)
    (h : checkECPP p A B qx qy q invProd = true) (hq : Nat.Prime q) : Nat.Prime p := by
  unfold checkECPP at h
  dsimp only at h
  set disc := (4 * A * A * A + 27 * B * B) % p
  cases hmul : comp1024 (ecMulJacStep p A) (some (qx, qy, 1), none, q, disc) with
  | none => rw [hmul] at h; simp at h
  | some pOut =>
    rcases pOut with ⟨cFin, aFin, kFin, dOut⟩
    rw [hmul] at h
    cases aFin with
    | some _ => simp at h
    | none =>
      cases kFin with
      | succ _ => simp at h
      | zero =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨hp3, hpodd⟩, hqxlt⟩, hqylt⟩, hbound⟩, heq_mod⟩, hdOut_inv⟩ := h
        by_contra hnp
        set ℓ := p.minFac
        have hℓ : Nat.Prime ℓ := Nat.minFac_prime (by omega)
        have hℓp : ℓ ∣ p := Nat.minFac_dvd p
        have hℓ_le : ℓ ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
        have hodd : 2 < ℓ := by
          have h2 := hℓ.two_le
          by_contra hle
          have hℓ2 : ℓ = 2 := by omega
          rw [hℓ2] at hℓp
          have := Nat.mod_eq_zero_of_dvd hℓp; omega
        let _ : Fact ℓ.Prime := ⟨hℓ⟩
        have hdOut_ne : (dOut : ZMod ℓ) ≠ 0 := by
          intro h0
          have h1 := mod_cast_zmod hℓp (dOut * invProd)
          rw [hdOut_inv, Nat.cast_one, Nat.cast_mul, h0, zero_mul] at h1
          exact one_ne_zero h1
        have hdisc_ne_mod : (disc : ZMod ℓ) ≠ 0 := by
          obtain ⟨c, hc⟩ := comp1024_rel dProdRel_trans (ecMulJacStep_dProd hℓp) _ _ hmul
          rw [hc] at hdOut_ne
          exact (mul_ne_zero_iff.mp hdOut_ne).1
        have hdisc_ne : (4 * (A : ZMod ℓ) ^ 3 + 27 * (B : ZMod ℓ) ^ 2) ≠ 0 := by
          intro h0
          apply hdisc_ne_mod
          dsimp only [disc]
          rw [mod_cast_zmod hℓp]; push_cast; linear_combination h0
        have heq_Q : (shortW ℓ A B).Equation ((qx : ZMod ℓ) / (1 : ZMod ℓ) ^ 2)
            ((qy : ZMod ℓ) / (1 : ZMod ℓ) ^ 3) := by
          simp only [one_pow, div_one, WeierstrassCurve.Affine.equation_iff, shortW, zero_mul, add_zero]
          have h1 := mod_cast_zmod hℓp (qy * qy)
          have h2 := mod_cast_zmod hℓp (qx * qx * qx + A * qx + B)
          rw [heq_mod] at h1
          have h3 := h1.symm.trans h2
          push_cast at h3
          linear_combination h3
        have hns_Q : jacNS ℓ A B (some (qx, qy, 1)) := by
          simpa [jacNS] using shortW_nonsingular hodd hdisc_ne _ _ heq_Q
        have hval_Q : jacValid p ℓ A B (some (qx, qy, 1)) := by
          refine ⟨hqxlt, hqylt, by omega, by simp, ?_⟩
          simpa using heq_Q
        have hrel := comp1024_rel (jacRel_trans hodd hdisc_ne)
          (ecMulJacStep_rel hodd hℓp (by omega) hdisc_ne) _ _ hmul
        obtain ⟨_, hr⟩ := hrel
        obtain ⟨hcFin, _, heqFin⟩ := hr hdOut_ne hval_Q trivial
        have hcFin_ns := jacNS_of_valid hodd hdisc_ne cFin hcFin
        set Q : (shortW ℓ A B).Point := jacPt (some (qx, qy, 1)) hns_Q
        have hqQ0 : q • Q = 0 := by
          have h1 := heqFin hns_Q trivial hcFin_ns trivial
          simpa [Q, jacPt] using h1
        have hQne : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns_Q
        have hord_dvd : addOrderOf Q ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hqQ0
        have hord_ne1 : addOrderOf Q ≠ 1 := by
          intro h1
          have h0 : (1 : ℕ) • Q = 0 := h1 ▸ addOrderOf_nsmul_eq_zero Q
          rw [one_nsmul] at h0
          exact hQne h0
        have hord_eq : addOrderOf Q = q := (hq.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
        obtain ⟨hft, hcard_le⟩ := card_shortW_le (ℓ := ℓ) (A := A) (B := B)
        have hq_dvd_card : q ∣ Fintype.card (shortW ℓ A B).Point := by
          rw [← hord_eq]; exact addOrderOf_dvd_card
        have hcard_pos : 0 < Fintype.card (shortW ℓ A B).Point := Fintype.card_pos_iff.mpr ⟨0⟩
        have hq_le : q ≤ 2 * ℓ + 1 := (Nat.le_of_dvd hcard_pos hq_dvd_card).trans hcard_le
        have hsq : (q - 1) * (q - 1) ≤ (2 * ℓ) * (2 * ℓ) := Nat.mul_le_mul (by omega) (by omega)
        nlinarith only [hbound, hsq, hℓ_le]





/-! ## Section 2: First 51 Primes & Primorial-Gap Lemma -/

private def primes51 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
   31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13]

private def isCompositeSmall (m : ℕ) : Bool :=
  decide (m < 2) || smallDivs.any (fun d => decide (d < m ∧ m % d = 0))

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private lemma isCompositeSmall_sound (m : ℕ) (h : isCompositeSmall m = true) : ¬ Nat.Prime m := by
  unfold isCompositeSmall at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with hlt | ⟨d, hd, hdm, hmod⟩
  · intro hp; have := hp.two_le; omega
  · intro hp
    have hd2 : 2 ≤ d := smallDivs_ge2 d hd
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma primes51_len : primes51.length = 51 := by decide
private lemma primes51_all_prime_chk : primes51.all checkTrialDiv = true := by decide
private lemma primes51_prime (p : ℕ) (hp : p ∈ primes51) : Nat.Prime p :=
  checkTrialDiv_sound p (List.all_eq_true.mp primes51_all_prime_chk p hp)
private lemma primes51_pairwise_lt : primes51.Pairwise (· < ·) := by decide
private lemma primes51_le_233_chk : primes51.all (fun p => decide (p ≤ 233)) = true := by decide
private lemma primes51_le_233 (p : ℕ) (hp : p ∈ primes51) : p ≤ 233 :=
  of_decide_eq_true (List.all_eq_true.mp primes51_le_233_chk p hp)

private def checkCoverStep (m : ℕ) : Option ℕ :=
  if 234 ≤ m then some 234
  else if decide (m ∈ primes51) || isCompositeSmall m then forceNat (m + 1) some
  else none

private def CoverRel (a b : ℕ) : Prop :=
  (∀ k < a, k ∈ primes51 ∨ isCompositeSmall k = true) →
    (∀ k < b, k ∈ primes51 ∨ isCompositeSmall k = true)

private lemma coverRel_trans (a b c : ℕ) (h1 : CoverRel a b) (h2 : CoverRel b c) : CoverRel a c :=
  fun ha => h2 (h1 ha)

private lemma checkCoverStep_rel (a b : ℕ) (h : checkCoverStep a = some b) : CoverRel a b := by
  unfold checkCoverStep at h
  split_ifs at h with hge hok
  · simp only [Option.some.injEq] at h; subst h
    intro ha k hk; exact ha k (by omega)
  · simp only [forceNat_eq, Option.some.injEq] at h; subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    intro ha k hk
    by_cases hlt : k < a
    · exact ha k hlt
    · have heq : k = a := by omega
      subst heq; exact hok

private lemma range234_cover_chk : comp512 checkCoverStep 0 = some 234 := by decide

private lemma prime_iff_mem_primes51 (m : ℕ) (hm : m ≤ 233) :
    Nat.Prime m ↔ m ∈ primes51 := by
  constructor
  · intro hp
    have hrel := comp512_rel coverRel_trans checkCoverStep_rel 0 234 range234_cover_chk
    rcases hrel (fun _ hk => by omega) m (by omega) with hmem | hcomp
    · exact hmem
    · exact absurd hp (isCompositeSmall_sound m hcomp)
  · exact primes51_prime m

private lemma getElem_lt_iff {i j : ℕ} (hi : i < primes51.length) (hj : j < primes51.length) :
    primes51[i] < primes51[j] ↔ i < j := by
  have hpw := List.pairwise_iff_getElem.mp primes51_pairwise_lt
  constructor
  · intro hlt
    by_contra hge
    have hle : j ≤ i := not_lt.mp hge
    rcases eq_or_lt_of_le hle with rfl | hji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hpw j i hj hi hji)
  · exact hpw i j hi hj

private lemma count_prime_getElem (k : ℕ) (hk : k < 51) :
    Nat.count Nat.Prime (primes51[k]'(by rw [primes51_len]; exact hk)) = k := by
  have hklen : k < primes51.length := by rw [primes51_len]; exact hk
  rw [Nat.count_eq_card_filter_range]
  have hle233 : primes51[k] ≤ 233 := primes51_le_233 _ (List.getElem_mem hklen)
  have heq : (Finset.range (primes51[k])).filter Nat.Prime =
      (Finset.range k).image (fun i => primes51.getD i 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxlt, hxp⟩
      have hxmem : x ∈ primes51 := (prime_iff_mem_primes51 x (by omega)).mp hxp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxmem
      refine ⟨i, (getElem_lt_iff hi hklen).mp hxlt, ?_⟩
      exact List.getD_eq_getElem primes51 0 hi
    · rintro ⟨i, hik, rfl⟩
      have hilen : i < primes51.length := by rw [primes51_len]; omega
      rw [List.getD_eq_getElem primes51 0 hilen]
      exact ⟨(getElem_lt_iff hilen hklen).mpr hik, primes51_prime _ (List.getElem_mem hilen)⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hilen : i < primes51.length := by rw [primes51_len]; omega
    have hjlen : j < primes51.length := by rw [primes51_len]; omega
    dsimp only at hij
    rw [List.getD_eq_getElem primes51 0 hilen, List.getD_eq_getElem primes51 0 hjlen] at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt ((getElem_lt_iff hilen hjlen).mpr hlt)) hij
    · exact (ne_of_gt ((getElem_lt_iff hjlen hilen).mpr hgt)) hij

private lemma nth_eq_getD (k : ℕ) (hk : k < 51) :
    Nat.nth Nat.Prime k = primes51.getD k 0 := by
  have hklen : k < primes51.length := by rw [primes51_len]; exact hk
  rw [List.getD_eq_getElem primes51 0 hklen]
  have hp : Nat.Prime (primes51[k]'hklen) := primes51_prime _ (List.getElem_mem hklen)
  have hc := count_prime_getElem k hk
  conv_lhs => rw [← hc]
  exact Nat.nth_count hp

private lemma prod_getD_eq_take_prod (n : ℕ) (hn : n ≤ 51) :
    (∏ j ∈ Finset.range n, primes51.getD j 0) = (primes51.take n).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hklen : k < primes51.length := by rw [primes51_len]; omega
    rw [Finset.prod_range_succ, ih (by omega), List.take_succ_eq_append_getElem hklen,
      List.prod_append, List.prod_singleton, List.getD_eq_getElem primes51 0 hklen]

private lemma P_eq (n : ℕ) (hn : n ≤ 50) : P n = (primes51.take n).prod := by
  unfold P
  have h1 : ∀ j ∈ Finset.range n, Nat.nth Nat.Prime j = primes51.getD j 0 := fun j hj =>
    nth_eq_getD j (by simp only [Finset.mem_range] at hj; omega)
  rw [Finset.prod_congr rfl h1]
  exact prod_getD_eq_take_prod n (by omega)

private lemma P_pos (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 50) : 2 ≤ P n := by
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h2 : Nat.nth Nat.Prime 0 ∣ P n := Finset.dvd_prod_of_mem _ h0
  have h2eq : Nat.nth Nat.Prime 0 = 2 := by rw [nth_eq_getD 0 (by omega)]; rfl
  rw [h2eq] at h2
  have hpos : 0 < P n := by
    unfold P
    exact Finset.prod_pos fun j hj =>
      (Nat.prime_nth_prime j).pos
  exact Nat.le_of_dvd hpos h2

private def checkECPPk (p k c qx qy q invProd : ℕ) : Bool :=
  checkECPP p ((3 * k * c * c) % p) ((2 * k * c * c * c) % p) qx qy q invProd

private lemma T {p : ℕ} (h : checkTrialDiv p = true) : p.Prime := checkTrialDiv_sound p h
private lemma E {p q : ℕ} (A B x y i : ℕ) (h : checkECPP p A B x y q i = true) (hq : q.Prime) :
    p.Prime := checkECPP_sound p A B x y q i h hq
private lemma K {p q : ℕ} (k c x y i : ℕ) (h : checkECPPk p k c x y q i = true) (hq : q.Prime) :
    p.Prime := checkECPP_sound p ((3 * k * c * c) % p) ((2 * k * c * c * c) % p) x y q i h hq
private lemma P1 {p : ℕ} (F s a : ℕ) (fs : List (ℕ × ℕ)) (h : checkPock1 p F s a fs = true)
    (hp : ∀ t ∈ fs, t.1.Prime) : p.Prime := checkPock1_sound p F s a fs h hp
private lemma P3 {p : ℕ} (F s : ℕ) (fs : List (ℕ × ℕ × ℕ)) (h : checkPock p F s fs = true)
    (hp : ∀ t ∈ fs, t.1.Prime) : p.Prime := checkPock_sound p F s fs h hp
private abbrev c2 := @mem_cons_p2
private abbrev n2 := @mem_nil_p2
private abbrev c3 := @mem_cons_p3
private abbrev n3 := @mem_nil_p3

/-- Primorial-gap lemma: any single prime witness `q` strictly between `P(n)^2 + 1` and
`P(n)^2 + prime(n + 1)^2` forces `a n` to be prime (since `a n` is coprime to `P n` and
`2 ≤ a n < prime(n + 1)^2`). Credits: @mikkolaaks0 and @woud420 desk notes. -/
private lemma gap_witness_ok {q : ℕ} (n k : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 50)
    (hk2 : 2 ≤ k) (hklt : k < (primes51.getD n 0) ^ 2)
    (hq_eq : ((primes51.take n).prod) ^ 2 + k = q)
    (hq_prime : q.Prime) : (a n).Prime := by
  have hPn : P n = (primes51.take n).prod := P_eq n hn
  have hPn2 : 2 ≤ P n := P_pos n hn1 hn
  have hnext : Nat.nth Nat.Prime n = primes51.getD n 0 := nth_eq_getD n (by omega)
  set S : Set ℕ := {p | p.Prime ∧ P n ^ 2 + 1 < p}
  have hqS : q ∈ S := ⟨hq_prime, by rw [hPn]; omega⟩
  set p := sInf S
  have hpS : p ∈ S := Nat.sInf_mem ⟨q, hqS⟩
  obtain ⟨hp_prime, hp_gt⟩ := hpS
  have hp_le : p ≤ q := Nat.sInf_le hqS
  have ha_eq : a n = p - P n ^ 2 := rfl
  have ha_ge2 : 2 ≤ a n := by omega
  have ha_lt : a n < (primes51.getD n 0) ^ 2 := by rw [ha_eq, hPn] at *; omega
  by_contra hnot
  set r := (a n).minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_a : r ∣ a n := Nat.minFac_dvd (a n)
  have hr_sq : r ^ 2 ≤ a n := Nat.minFac_sq_le_self (by omega) hnot
  have hr_lt : r < primes51.getD n 0 := by nlinarith
  have hnlen : n < primes51.length := by rw [primes51_len]; omega
  rw [List.getD_eq_getElem primes51 0 hnlen] at hr_lt
  have hle233 : primes51[n] ≤ 233 := primes51_le_233 _ (List.getElem_mem hnlen)
  have hr_mem : r ∈ primes51 := (prime_iff_mem_primes51 r (by omega)).mp hr_prime
  obtain ⟨j, hjlen, hjr⟩ := List.mem_iff_getElem.mp hr_mem
  rw [← hjr] at hr_lt hr_prime hr_dvd_a
  have hjlt : j < n := (getElem_lt_iff hjlen hnlen).mp hr_lt
  have hr_eq_nth : primes51[j] = Nat.nth Nat.Prime j := by
    rw [nth_eq_getD j (by rw [primes51_len] at hjlen; omega), List.getD_eq_getElem primes51 0 hjlen]
  have hr_dvd_P : primes51[j] ∣ P n := by
    rw [hr_eq_nth]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hjlt)
  have hr_dvd_P2 : primes51[j] ∣ P n ^ 2 := hr_dvd_P.trans (dvd_pow_self _ (by decide))
  have hr_dvd_p : primes51[j] ∣ p := by
    have hsum : P n ^ 2 + a n = p := by omega
    rw [← hsum]
    exact dvd_add hr_dvd_P2 hr_dvd_a
  have hr_lt_p : primes51[j] < p := by
    have h1 : primes51[j] ≤ a n := Nat.le_of_dvd (by omega) hr_dvd_a
    have hP2pos : 0 < P n ^ 2 := by nlinarith
    omega
  rcases hp_prime.eq_one_or_self_of_dvd _ hr_dvd_p with h1 | h2
  · exact hr_prime.ne_one h1
  · omega

/-! ## Section 3: Verified Primality Certificate DAG -/

private theorem t0 : Nat.Prime 7 := T (by decide)
private theorem t1 : Nat.Prime 41 := T (by decide)
private theorem t2 : Nat.Prime 907 := T (by decide)
private theorem t3 : Nat.Prime 44111 := T (by decide)
private theorem t4 : Nat.Prime 293 := T (by decide)
private theorem t5 : Nat.Prime 157 := T (by decide)
private theorem t6 : Nat.Prime 5336117 := P1 46001 0 2 [(293,1),(157,1)] (by decide) (c2 t4 (c2 t5 n2))
private theorem t7 : Nat.Prime 175039 := T (by decide)
private theorem t8 : Nat.Prime 901800929 := P1 175039 0 2 [(175039,1)] (by decide) (c2 t7 n2)
private theorem t9 : Nat.Prime 27449 := T (by decide)
private theorem t10 : Nat.Prime 408496019 := P1 27449 0 2 [(27449,1)] (by decide) (c2 t9 n2)
private theorem t11 : Nat.Prime 0x3cae30a05b := P1 408496019 0 2 [(408496019,1)] (by decide) (c2 t10 n2)
private theorem t12 : Nat.Prime 379877 := T (by decide)
private theorem t13 : Nat.Prime 64579091 := P1 379877 0 2 [(379877,1)] (by decide) (c2 t12 n2)
private def v14 : ℕ := 0x223a4107333
private theorem t14 : Nat.Prime v14 := P1 64579091 0 2 [(64579091,1)] (by decide) (c2 t13 n2)
private def v15 : ℕ := 0x4474820e667
private theorem t15 : Nat.Prime v15 := P1 0x223a4107333 0 2 [(v14,1)] (by decide) (c2 t14 n2)
private theorem t16 : Nat.Prime 0x5591a292000d := P1 0x4474820e667 0 2 [(v15,1)] (by decide) (c2 t15 n2)
private theorem t17 : Nat.Prime 5527 := T (by decide)
private theorem t18 : Nat.Prime 2 := T (by decide)
private def v19 : ℕ := 0x43de6d41
private theorem t19 : Nat.Prime v19 := P1 353728 0 5 [(5527,1),(2,6)] (by decide) (c2 t17 (c2 t18 n2))
private theorem t20 : Nat.Prime 0xb0d1f0efb1c641 := P1 0x43de6d41 0 2 [(v19,1)] (by decide) (c2 t19 n2)
private theorem t21 : Nat.Prime 8233 := T (by decide)
private theorem t22 : Nat.Prime 2909 := T (by decide)
private def v23 : ℕ := 0xba783d793
private theorem t23 : Nat.Prime v23 := P1 23949797 0 2 [(8233,1),(2909,1)] (by decide) (c2 t21 (c2 t22 n2))
private def v24 : ℕ := 0x3f6d6e48fcc7d
private theorem t24 : Nat.Prime v24 := P1 0xba783d793 0 2 [(v23,1)] (by decide) (c2 t23 n2)
private theorem t25 : Nat.Prime 0x244e1b0836f03ec69 := P1 0x3f6d6e48fcc7d 0 2 [(v24,1)] (by decide) (c2 t24 n2)
private theorem t26 : Nat.Prime 951943 := T (by decide)
private def v27 : ℕ := 0xfa397197
private theorem t27 : Nat.Prime v27 := P1 951943 0 2 [(951943,1)] (by decide) (c2 t26 n2)
private def v28 : ℕ := 0x115b70131b6f
private theorem t28 : Nat.Prime v28 := P1 0xfa397197 0 2 [(v27,1)] (by decide) (c2 t27 n2)
private def v29 : ℕ := 0x400e31da837de35
private theorem t29 : Nat.Prime v29 := P1 0x115b70131b6f 0 2 [(v28,1)] (by decide) (c2 t28 n2)
private theorem t30 : Nat.Prime 0x88493379d63bdb9eb9d := P1 0x400e31da837de35 0 2 [(v29,1)] (by decide) (c2 t29 n2)
private theorem t31 : Nat.Prime 587 := T (by decide)
private theorem t32 : Nat.Prime 277 := T (by decide)
private theorem t33 : Nat.Prime 83 := T (by decide)
private theorem t34 : Nat.Prime 13 := T (by decide)
private theorem t35 : Nat.Prime 5 := T (by decide)
private theorem t36 : Nat.Prime 0x2d8cf74468aa61973b1f27 := P1 0x6892adca 0x62824050 17 [(587,1),(277,1),(83,1),(13,1),(5,1),(2,1)] (by decide) (c2 t31 (c2 t32 (c2 t33 (c2 t34 (c2 t35 (c2 t18 n2))))))
private theorem t37 : Nat.Prime 135533 := T (by decide)
private theorem t38 : Nat.Prime 85213 := T (by decide)
private theorem t39 : Nat.Prime 0x33698bdc7fbcdfd := P1 0x2b0626719 0 2 [(135533,1),(85213,1)] (by decide) (c2 t37 (c2 t38 n2))
private theorem t40 : Nat.Prime 0x12b1aa3a83346cad20b34336f := E 0 17 0x10f0eb1249f36958633ee27e3 0x9a97cedb5b0769c17b2c1679 0x3de4510e75bcceddecde7dcb (by decide) t39
private theorem t41 : Nat.Prime 2659 := T (by decide)
private theorem t42 : Nat.Prime 139 := T (by decide)
private theorem t43 : Nat.Prime 10348829 := P1 369601 0 2 [(2659,1),(139,1)] (by decide) (c2 t41 (c2 t42 n2))
private theorem t44 : Nat.Prime 151 := T (by decide)
private theorem t45 : Nat.Prime 43 := T (by decide)
private theorem t46 : Nat.Prime 3311431 := P1 6493 0 2 [(151,1),(43,1)] (by decide) (c2 t44 (c2 t45 n2))
private theorem t47 : Nat.Prime 0xb529c994eedff1 := P1 0x1f2af963f20b 0 2 [(10348829,1),(3311431,1)] (by decide) (c2 t43 (c2 t46 n2))
private theorem t48 : Nat.Prime 0x870536809da5a4ee712ec039255 := E 1 0 0x54565010c0c7ebb89bb2764dd84 0x1d725852bec87cc702d350dfb2a 0x132f89d78dc46a24cea8c2754f (by decide) t47
private theorem t49 : Nat.Prime 785363 := T (by decide)
private def v50 : ℕ := 0x50b3e0f5
private theorem t50 : Nat.Prime v50 := P1 785363 0 2 [(785363,1)] (by decide) (c2 t49 n2)
private theorem t51 : Nat.Prime 33343 := T (by decide)
private theorem t52 : Nat.Prime 0x3505fab52c126a89 := P1 0x290f3480c64b 0 2 [(v50,1),(33343,1)] (by decide) (c2 t50 (c2 t51 n2))
private theorem t53 : Nat.Prime 0x48d13fb4bd052542d7ea468ac43211 := E 35 0 0xef21d176143d5105cd20edea4591c 0x3f29d69fdb16e9fa32127ae5b27b8c 0x44ae60a77d9df908cd0ef25f4fbf71 (by decide) t52
private theorem t54 : Nat.Prime 31159 := T (by decide)
private theorem t55 : Nat.Prime 50415263 := P1 31159 0 2 [(31159,1)] (by decide) (c2 t54 n2)
private theorem t56 : Nat.Prime 132103 := T (by decide)
private theorem t57 : Nat.Prime 1321031 := P1 132103 0 2 [(132103,1)] (by decide) (c2 t56 n2)
private theorem t58 : Nat.Prime 0x480c507cba74bc801 := P1 0x3c928ccf6e19 0 2 [(50415263,1),(1321031,1)] (by decide) (c2 t55 (c2 t57 n2))
private theorem t59 : Nat.Prime 0x31f0004062e0d75da7329a008a27ec46f := E 0 1 0x19ac1a95930e8519bbd9d1b8be923e8b0 0x157e738739596599b501c5549cd8711e2 0x1b4690d33a5cef7a7adf7227b4ca4ac5c (by decide) t58
private theorem t60 : Nat.Prime 400823 := T (by decide)
private theorem t61 : Nat.Prime 59771 := T (by decide)
private def v62 : ℕ := 0x2791c2758939
private theorem t62 : Nat.Prime v62 := P1 0x593fbd5ed 0 2 [(400823,1),(59771,1)] (by decide) (c2 t60 (c2 t61 n2))
private theorem t63 : Nat.Prime 0x2e321c1a246befdbe4d := P1 0x2791c2758939 0 2 [(v62,1)] (by decide) (c2 t62 n2)
private theorem t64 : Nat.Prime 0x2a708736b80835078767f10115698d59e141 := E 7 0 0x10f84a0b765a22612faa8b158590acece3b7 0x1ef67d3f0c6c926cbce184be516101357d38 0x5fb31a17d4f4614c1cb6d01d649a868abbb (by decide) t63
private theorem t65 : Nat.Prime 17729 := T (by decide)
private theorem t66 : Nat.Prime 2657 := T (by decide)
private def v67 : ℕ := 0xaacfa49c97
private theorem t67 : Nat.Prime v67 := P1 47105953 0 2 [(17729,1),(2657,1)] (by decide) (c2 t65 (c2 t66 n2))
private theorem t68 : Nat.Prime 0x1559f49392e1 := P1 0xaacfa49c97 0 2 [(v67,1)] (by decide) (c2 t67 n2)
private theorem t69 : Nat.Prime 0x3d162436d413ffdfe93bd := K 0x23ad9fcaf9e06884e6c67 1 0x2e7088c7edacd6352e173 0x12f486f504e086567b560 0x2cc20152272d3dbed945b (by decide) t68
private theorem t70 : Nat.Prime 0x268dd9d5a58ef4aca6f25ce08c03b378f434d95 := K 0x157c9a27bca222ba348b73cfea9cf2ccb5b5dde 1 0x2f2f0279f77ec9fe5269b31f02537123cf1b85 0x1bf22ae2496c43e526168c985433b0c390c51d3 0x22e942e9522310342167ec9c0a336b16be00215 (by decide) t69
private theorem t71 : Nat.Prime 173357 := T (by decide)
private theorem t72 : Nat.Prime 25310123 := P1 173357 0 2 [(173357,1)] (by decide) (c2 t71 n2)
private theorem t73 : Nat.Prime 3037 := T (by decide)
private theorem t74 : Nat.Prime 3006631 := P1 3037 0 2 [(3037,1)] (by decide) (c2 t73 n2)
private theorem t75 : Nat.Prime 0x56837dc169b05 := P1 0x4535fe34548d 0 2 [(25310123,1),(3006631,1)] (by decide) (c2 t72 (c2 t74 n2))
private theorem t76 : Nat.Prime 0x17263c74b35c810ba3663475 := E 2 0 0x7f96f6b7408883dc7c7435 0x1bc7b9635418206eb7e0a6 0x70d3411a8790233879ef3dd (by decide) t75
private theorem t77 : Nat.Prime 0x2a40d60c35417c0677b6fde9d772ce613f231aeb01 := K 0xec7ded9f285055c36969c522e2102b8d37a5419d 1 0x194e850483fffa161ca706a32e4ebbe88e6ced5dfe 0x1f65d5c4ffe43f0de5860b40443c06d93177bf7263 0x13f37bf843c9bc2a800e184bf7c70f7c62d6a94823 (by decide) t76
private theorem t78 : Nat.Prime 263399 := T (by decide)
private theorem t79 : Nat.Prime 373 := T (by decide)
private def v80 : ℕ := 0x12068c947d
private theorem t80 : Nat.Prime v80 := P1 98247827 0 2 [(263399,1),(373,1)] (by decide) (c2 t78 (c2 t79 n2))
private theorem t81 : Nat.Prime 60733 := T (by decide)
private theorem t82 : Nat.Prime 45914149 := P1 60733 0 2 [(60733,1)] (by decide) (c2 t81 n2)
private theorem t83 : Nat.Prime 0x16c32bd1284f1331983 := P1 0x31549ee47047ae11 0 2 [(v80,1),(45914149,1)] (by decide) (c2 t80 (c2 t82 n2))
private theorem t84 : Nat.Prime 0x315dba8e2cb881618f0b05bda0865 := K 0x1c241fe2a2bcf93190612de854d65 1 0xc61200b702815cfd1f9bc0f393f9 0x1b963ff8e71bad119e008b1717fa4 0x9a2313a7bc534dbfc0f19705c118 (by decide) t83
private theorem t85 : Nat.Prime 0x34006b6e664ae7b3b5b5a5de9ab7bb1e8ec4244cdd103 := K 0x17266a386067598e7b073c57dbaf4f32d86a3fc690056 1 0xaea51c47ce367b2aa74e13d863a7ee5b34b7a70f69a0 0x9f81d3d1b3fcb676750815f48b9a000ce7bf9e308614 0x1b68564b944dbb5f2411bacf2210af7d1f7044b35216 (by decide) t84
private theorem t86 : Nat.Prime 127403 := T (by decide)
private theorem t87 : Nat.Prime 2548061 := P1 127403 0 2 [(127403,1)] (by decide) (c2 t86 n2)
private def v88 : ℕ := 0x525122e7
private theorem t88 : Nat.Prime v88 := P1 2548061 0 2 [(2548061,1)] (by decide) (c2 t87 n2)
private def v89 : ℕ := 0x42a0f85625bb
private theorem t89 : Nat.Prime v89 := P1 0x525122e7 0 2 [(v88,1)] (by decide) (c2 t88 n2)
private theorem t90 : Nat.Prime 0x66c266404cbcc167 := P1 0x42a0f85625bb 0 2 [(v89,1)] (by decide) (c2 t89 n2)
private theorem t91 : Nat.Prime 0x671bd6964c4c89a68c76bbd773 := K 0x601c9fef87ada5488707c46966 1 0x924d9bc131b533fcee75599b7 0x606458d19e95caf7ec17a1e04a 0xb0ca7da2b9734dff7cf73c6bf (by decide) t90
private theorem t92 : Nat.Prime 0x43a7cbc551f5d4133e98a41ced2aa9e2719e0f7a3fd4a94f := K 0x5857538803b2e0606402d8aba341f796ba5eb2bc6136ec4 3 0x1a024affcd8d763379f3d8f5eb734a7a8767a9cff9be4a49 0x22d08d66dff9ac4e7e5e7c28e918e32332a77b34007a54e8 0x26fd751bdf41b453142a31f6df24b806d89d9c7d1a93b78b (by decide) t91
private theorem t93 : Nat.Prime 37 := T (by decide)
private theorem t94 : Nat.Prime 29 := T (by decide)
private theorem t95 : Nat.Prime 9618373 := P1 89059 0 2 [(83,1),(37,1),(29,1)] (by decide) (c2 t33 (c2 t93 (c2 t94 n2)))
private theorem t96 : Nat.Prime 444979 := T (by decide)
private theorem t97 : Nat.Prime 0x12bf72dd0831d53b79 := P1 0x3e48254723f 0 2 [(9618373,1),(444979,1)] (by decide) (c2 t95 (c2 t96 n2))
private theorem t98 : Nat.Prime 0x32c0ee679615f16f04601b57b1daca5 := K 0x146fcf3c4b65525a4062f0d583fea8d 2 0x313881e1e99749924d41fe4c99bae2d 0x16534e2a9149fc42c36cd3968927f23 0x3244fb0ab6380005561f8621c19324f (by decide) t97
private theorem t99 : Nat.Prime 0x6715daeb5731a0729290738e531dd179973de57534e1f1d31f7 := K 0x669e667b6c68616fd67618219a8d0c47907243262480bd86d3e 3 0x22becf3be153167138bea67a228b7dad9b809844689dfb54e19 0x259e05041d5ea19f9eca69596e53986f1d54df50bc1779c1167 0x1693dbbbc39368df88e8922e3a8f622e87fdfbe04bb1468c1e8 (by decide) t98
private theorem t100 : Nat.Prime 4177 := T (by decide)
private theorem t101 : Nat.Prime 2247227 := P1 4177 0 2 [(4177,1)] (by decide) (c2 t100 n2)
private def v102 : ℕ := 0x1a11af1af
private theorem t102 : Nat.Prime v102 := P1 2247227 0 2 [(2247227,1)] (by decide) (c2 t101 n2)
private def v103 : ℕ := 0x21b81f9db7af
private theorem t103 : Nat.Prime v103 := P1 0x1a11af1af 0 2 [(v102,1)] (by decide) (c2 t102 n2)
private def v104 : ℕ := 0x544c4f0a4b3581
private theorem t104 : Nat.Prime v104 := P1 0x21b81f9db7af 0 2 [(v103,1)] (by decide) (c2 t103 n2)
private theorem t105 : Nat.Prime 0x320d4eee1ca7c499 := P1 0x544c4f0a4b3581 0 2 [(v104,1)] (by decide) (c2 t104 n2)
private theorem t106 : Nat.Prime 0x1199d80a026684e228612dae20b79 := E 5 0 0xebff1b018c420dc764962f6a172a 0x6fd6d8dc4fbbf2ad445595747ca5 0xf3d0105c511e75724330915249b2 (by decide) t105
private theorem t107 : Nat.Prime 0xad60b20270d6676ab2a1135a0faad6a0106f0a3bf0c143485cf4d1 := E 0 1 0x5d634b7fc71350a77e5c0ab531af9a51ba429d776d76df49ab6550 0x80d150d61585ce928d56bd2be1e4188e03a2097140d569373c5a30 0x161d2fe64f130d8121c432394f7a43844878fc42dcdf61948d2dff (by decide) t106
private theorem t108 : Nat.Prime 1381 := T (by decide)
private theorem t109 : Nat.Prime 509 := T (by decide)
private theorem t110 : Nat.Prime 122309647 := P1 702929 0 2 [(1381,1),(509,1)] (by decide) (c2 t108 (c2 t109 n2))
private theorem t111 : Nat.Prime 0x29dbc7dbcb41d := P1 122309647 0 2 [(122309647,1)] (by decide) (c2 t110 n2)
private theorem t112 : Nat.Prime 0xb7782716da72159ef57daf27 := K 0xb464f7addf0f758a7acde860 3 0x5ed2e96827c01846c2c93889 0x1e859591c8ec26366cc8074f 0x5599c205d7cbc7cae672faf2 (by decide) t111
private theorem t113 : Nat.Prime 0x2adb59828f63042ce05622b0be992f949ff1f := K 0x24ed7a83868efddf6d951cc550dae97e0e9b7 1 0x103b621738fb6a5ef12f118e72b833f5ef40 0x444a9b32ead08d248d7623e4dc1654516d27 0xc159bf79539e0e7edf8dfce33af1e4ba84ed (by decide) t112
private theorem t114 : Nat.Prime 0x14f48ce3dd8559f5dc6109e7c59ec4face9c7bbba8a44bd2d2033dc3c9 := K 0xad71643dbcea549b0ed54eeec358fd928bb3ee1cb2abef8802f04aea6 1 0xaf52972960803eaa55a07cf573c765ea55a57ef4b1362e69038dfcf18 0x3d1182efef59bf99e0c5f106c0909882277dca726b2c8c38f39d4b175 0x12f17b83afcf35315b63a49d5bd33b16f1efa400436e8e90d1ab8960b3 (by decide) t113
private theorem t115 : Nat.Prime 2767 := T (by decide)
private theorem t116 : Nat.Prime 653 := T (by decide)
private theorem t117 : Nat.Prime 101183657 := P1 1806851 0 2 [(2767,1),(653,1)] (by decide) (c2 t115 (c2 t116 n2))
private theorem t118 : Nat.Prime 79847 := T (by decide)
private theorem t119 : Nat.Prime 0x151d12359831e9aa81 := P1 0x7591687777f 0 2 [(101183657,1),(79847,1)] (by decide) (c2 t117 (c2 t118 n2))
private theorem t120 : Nat.Prime 0x56e8891c25f31d73724e6d15ba11ed := K 0x47368de7953f84333d5f0b2109b84f 1 0x627d11e9d0c1fce2ddbecf5905227 0x12d44fc8d4f16b24277f593d923ca4 0x4c198b124e8a4cb694c1e72d996d60 (by decide) t119
private theorem t121 : Nat.Prime 0x2a2ca23755bf5f133b342d5ee314b2bd180baf9052d := K 0x24444ec5e4db4e7c5bcf1192ff4bf6fe3c1498f2ceb 2 0x191e8841713e151afaac55dd73315dba6397516ae8 0x10c590cd711cc10705c3d1671f1e09187325c826d4d 0x70656f091cea5594d371b1e367647b330daacc768c (by decide) t120
private theorem t122 : Nat.Prime 0x302302e42f0c22f6558ca8d0f865065c623c55fac313e86cf78c91fc8c8d9 := E 4 0 0x5e6963bc1dd02e2208955d8af356f1a914f0da0ffc520b1250f630cafaec 0x1f5aa44554f5df017665be1453d0ea1482f7e6bc28899b8520ca63e073e3d 0x2c1a5c359a9dd8e5e13396e3d637baa61b288e4f548be79895b55b9a2aed8 (by decide) t121
private theorem t123 : Nat.Prime 47 := T (by decide)
private theorem t124 : Nat.Prime 3699841 := P1 6016 0 7 [(2,7),(47,1)] (by decide) (c2 t18 (c2 t123 n2))
private theorem t125 : Nat.Prime 155393323 := P1 3699841 0 2 [(3699841,1)] (by decide) (c2 t124 n2)
private def v126 : ℕ := 0xad164399ca57
private theorem t126 : Nat.Prime v126 := P1 155393323 0 2 [(155393323,1)] (by decide) (c2 t125 n2)
private def v127 : ℕ := 0x5f466351e53a8787
private theorem t127 : Nat.Prime v127 := P1 0xad164399ca57 0 2 [(v126,1)] (by decide) (c2 t126 n2)
private theorem t128 : Nat.Prime 0x36ef79ec8c884b7d1b45 := P1 0x5f466351e53a8787 0 2 [(v127,1)] (by decide) (c2 t127 n2)
private theorem t129 : Nat.Prime 0x9b2c39791d10a91609b0ca9156a6a47 := K 0x309cd0b71ff9f8b8ab88beff12c7a82 5 0x2d40068321e3fb90a3c8fc32d3ea064 0x922579dcc592856713d8712ecc3c02b 0x42adbdfdf604400f9066fee145a69fd (by decide) t128
private theorem t130 : Nat.Prime 0x77d466f8ab07f32b500148a2507666fc665a89229d5e3 := K 0x17e26b9651a030a1767e0e9c9fed031ef97d7406fa693 1 0x4ec893a21b66a8a8ec112dba3839bc935a8ea32b80626 0x20ff5db0bd06acae26d8b6e1e544419e7c473efa1e9ff 0x45a34829ffae6105311f168a4962a175fb7fa65b4f00f (by decide) t129
private theorem t131 : Nat.Prime 0x77e231e3696ba9d29d6f1f2eef9f19a7746763e154764489e1440653874b888f := K 0x76b711f6a7452fe704b1e7fc93762063f384d2b039b07fc0ed0af8ca7aff71c4 5 0x162658f0441987e8e9f85a23af8f73efa78aef556759235a828352d3d20edb5c 0x1c38ad2cf41ae147e69ff9d84d3aa88b4181d54efce68ca3a191184e97c55d11 0x2d55b07cdb3d143ba24c0d560be6f9895273e1488391d314e8d27d2d8f875159 (by decide) t130
private theorem t132 : Nat.Prime 230771 := T (by decide)
private theorem t133 : Nat.Prime 1091 := T (by decide)
private theorem t134 : Nat.Prime 0xc8710da511661 := P1 251771161 0 2 [(230771,1),(1091,1)] (by decide) (c2 t132 (c2 t133 n2))
private theorem t135 : Nat.Prime 0x3bfc6d95ea3824f601449d := E 6 0 0xca03b98d5bdc9a14a1afd 0x10bcb7d8b713481a94ac29 0x5696d02f1523efd05a8a4 (by decide) t134
private theorem t136 : Nat.Prime 0x28d7a70c765cc136b9c21661147d2b4d0e840b := K 0x100de5b3bf5e8f68b72205affc590556e7a7d2 2 0x236af7b3c50f0a91371d43815be57c66cff02a 0x166810068cdacee0c88b796943906d2bba54c0 0x27b23b311ad624a46c8eee0658972f6ace6fb8 (by decide) t135
private theorem t137 : Nat.Prime 0x3a43c3aa66143a24699642c7b3fd09bfacb79a073214edf := K 0x2206797e77d156cd01a168139b51269d18c47fd0a4d53bc 7 0x39627efd39af7b50a44ab539d5b934140a4b2e6adbb9f78 0x1e24cdf091034614f4adf036199f29451ece4aec2ca4cbb 0xb3f15fc7c148ffd16b0b6818b21a5029ea85cea8c04423 (by decide) t136
private theorem t138 : Nat.Prime 0x136824d57143c6b8b12e4a0b48184056248ef0a22cfd392e55f0540a2b89d079ec59 := K 0x3b9a95c1b2cfefc1cdd65ecb4d29df51eae2bf86c4274899a21c319150d6bb1d247 1 0x8fb56eec863d231259598660654f043925d508e9b7916421f6ef25de4e11aa0b6a2 0x740ca182a8aed96cce9745c3a7d6f3c426f7b51267d1c8dbaddc1a616990d23dc7 0x36889b59adac5844014866db85a3829d81e3d6d15f526335ab388510efba902dc8b (by decide) t137
private theorem t139 : Nat.Prime 11587 := T (by decide)
private theorem t140 : Nat.Prime 613 := T (by decide)
private theorem t141 : Nat.Prime 284113241 := P1 7102831 0 2 [(11587,1),(613,1)] (by decide) (c2 t139 (c2 t140 n2))
private theorem t142 : Nat.Prime 0x61becb6254b := P1 284113241 0 2 [(284113241,1)] (by decide) (c2 t141 n2)
private theorem t143 : Nat.Prime 0x40b0318667bb04a0c62eb := K 0x2ddf21236d3d00b1243a0 2 0x29d83887a7dba95d7602 0x3f4563d8a829d5f16d0df 0xc5036ad0d3ba5ed3c8fb (by decide) t142
private theorem t144 : Nat.Prime 0xafdc7fd080b62c7b0132616982e972b91 := K 0x1069f700c4aef18ee5cf0e75ec2369e6b 1 0x6c4da3f7f8e27fb574bece344f05ebbdf 0x945203f55a5fbb6ed71734531aa48cd45 0x7fd4c90b429157f7a42356dcd294e2861 (by decide) t143
private theorem t145 : Nat.Prime 0x7d46079c86889894ad7f3ec6f86e4e83680ff23f3f75ea901bf := K 0x5b52cb0480ba1aa1add522c961a0ef35245d3f875b53fbc005e 3 0x1e476cfd57395f40cc7358681840be34ab171cafa50716794d9 0x7b91cb92a851e461bf362e3e02b093585341fd632beb70b3eac 0x2c976f218999555ce30084bf67f6dddb2549b053733b7261c3b (by decide) t144
private theorem t146 : Nat.Prime 0x363ec974db6802259ebff2d728b44954c88fca7c4ee08d24941691e7ad5266c9c47ab6b := E 0 9 0x1635677e1b0129dd68987b2fba09d40a11c82ff4a0388c1aee645098ec0235ed15817d5 0x346e1825171445d1c4cddfc2268b942eff0f4a112afcf8c8bbaf69a613cc97a3759403e 0x341e23071c7f8450b86bfe9e76cc4b394845361b67c57f0dda9248ad28428aca5f8d86b (by decide) t145
private theorem t147 : Nat.Prime 436811 := T (by decide)
private theorem t148 : Nat.Prime 44554723 := P1 436811 0 2 [(436811,1)] (by decide) (c2 t147 n2)
private def v149 : ℕ := 0x4caeb37ab
private theorem t149 : Nat.Prime v149 := P1 44554723 0 2 [(44554723,1)] (by decide) (c2 t148 n2)
private theorem t150 : Nat.Prime 0x27fc85d279a9b491d := P1 0x4caeb37ab 0 2 [(v149,1)] (by decide) (c2 t149 n2)
private theorem t151 : Nat.Prime 0x33ae568dcadd330adfe1e7d1fc7aaa3 := K 0xce52311e9c26b8cf17fba177364f80 2 0x1d719f29da22dc831feb1a191ad6c64 0x2a7eab64cde5a40786a3730267d23b7 0x10b3f4d3c14931c762f7b06db510b7c (by decide) t150
private theorem t152 : Nat.Prime 0x16a3b2ff581ae771e20db8f2226e53cd67bd63b9adce8fc5ad := K 0x13917eb327093fd8774fa2346bc471b0f871dc3620566c7220 1 0x138164da2b087652ba49ceb9ec7d7a1223a9dd17ed50358a02 0x144691655866247a49fc7a6951699eddc14973f802c9783d03 0x375373535ed4764d1108a31e51807c261b551abb78daa90c (by decide) t151
private theorem t153 : Nat.Prime 0x9d587f3a05aae0ba3f49a5d4390171f4fd0195c6328b376769ccb79792ae5446a0f7e18de1 := K 0x7aefb798d5ab5f7509a125171ca30bb87b92c748e37dd7cf2f86c39eb447de818636b63928 1 0x1ddd9d6cc2f0536c716a45cdc90f052f978d4c2ff640a3494445bde100bb1dc5c578c6eeaf 0x417d6914eeabbbe394558e390f7a9a139d0eb54c18873e71724a879396f698f5f244c748db 0x5caddfcf83f464fc1588b74c42db5865103641d4a76b5db1c1b72b47f215911157cca36a2e (by decide) t152
private theorem t154 : Nat.Prime 32869 := T (by decide)
private theorem t155 : Nat.Prime 337 := T (by decide)
private def v156 : ℕ := 0x16090570f
private theorem t156 : Nat.Prime v156 := P1 11076853 0 2 [(32869,1),(337,1)] (by decide) (c2 t154 (c2 t155 n2))
private def v157 : ℕ := 0xb5ca6ce3bd
private theorem t157 : Nat.Prime v157 := P1 0x16090570f 0 2 [(v156,1)] (by decide) (c2 t156 n2)
private theorem t158 : Nat.Prime 0xaa6dc6158131 := P1 0xb5ca6ce3bd 0 2 [(v157,1)] (by decide) (c2 t157 n2)
private theorem t159 : Nat.Prime 0x8ab01c3381a19900fa386a1 := E 13 0 0x6f30172d9a68fb6eeb3b6b 0x19ae709b8c8461f26a47c81 0x33caef54941ca4e694efa4f (by decide) t158
private theorem t160 : Nat.Prime 0xd8c090d58112c95bd168df0d5533d4acf := K 0x839d779a6f18a89256d452e0b9ddb90a7 1 0x7e0fda00001b75fb927e49087627ff322 0xa46f51d886a3e460f0e9063259a80ac49 0x34908678ab2c7bef8450c8aa86418fb7f (by decide) t159
private theorem t161 : Nat.Prime 0x3d2ac1850afb6ccabd50e20932b9a477b64fe217b := K 0x5719bdeaac5382269e564279d8c68599fa61ca55 2 0x2ec6fd6eb7212aed74df599acc7541269aaa0900d 0xf446b03aa80d440ac8e9dfda4fe7be7493883d00 0x17d905f89de5edc608b53a57d23d9e3187377333f (by decide) t160
private theorem t162 : Nat.Prime 0x1c73cb89a7a04680115673fa47570f04109434df8a994ec555e259 := K 0xaa47ca4fe17581028161336465cf73551440dada96b201dde1fe3 5 0x7fbf4b9fac7933e76a980f8bed576ea9741678e9300c77a3ee2c0 0x9aaf7aaea18e757bae117a80e9a70e3f4d3432862ecfe2ea05706 0x13b68e38c43fa35121ea7ffa165f7acd2b23e714e1f670bc2c6a2 (by decide) t161
private theorem t163 : Nat.Prime 0x2fb71f00d208ced77b1f00d8c13d11bceae6bef6bcf9770cfcf81de0c371a5 := E 5 0 0x192423ea8dcadeb557ed7630c728f9f72b41002128e6041f4ebfd05bda59fa 0x1110094c5d445dd3509202f3e45e0878cf6941f9cb15f083be2014e34f0cf1 0x273ad2eabd40efe875c8a7d425fff18783288fd5ebcff393141a5860686dce (by decide) t162
private theorem t164 : Nat.Prime 0x1ea83b21ed14b03329ceb8785e6f61150cbfac0f92df11f67d242c115f4b495996e2ec087fb00f := E 0 12 0x7aea1286af5ce009b0eda5e3282789af728f086a21659eb28d6a92173b1aa50ea3d90735cf90b 0xfc8fb10bad5061916e35d8748f8703af633862ad6c44f1fc48a5a5eb4289051b2d81a09ac0e59 0x1735e21186573639a2d40c42c8a012f172a9b3b815731fe7780f8835ca7c86d6d3bcac7a020b7 (by decide) t163
private theorem t165 : Nat.Prime 66553 := T (by decide)
private theorem t166 : Nat.Prime 276194951 := P1 66553 0 2 [(66553,1)] (by decide) (c2 t165 n2)
private theorem t167 : Nat.Prime 0x44514293fc7229 := P1 276194951 0 2 [(276194951,1)] (by decide) (c2 t166 n2)
private theorem t168 : Nat.Prime 0x467d80c53c187579b97e669 := E 11 0 0xcace341a6a3481b956a6d5 0x3d8252543bd6da2dd19c945 0x2bda77f275168a420790a31 (by decide) t167
private theorem t169 : Nat.Prime 0x28429b8419c9b1955a9e8de7aa0b1b487 := K 0x229592aedcd662a412ab41a04a8507a6 3 0x2636924ea8007add63b1b0ce1bfabd34c 0x2362e2517f83f081bfc295f11499b893e 0x1addf79eb0731477db18b4cefb28a3dba (by decide) t168
private theorem t170 : Nat.Prime 0x3b075577cc2e98df2212356204bb99f2b53a8f38e1995a81 := E 0 4 0x156086abf53c71f24b6ca8f93e63cfb8e2930e6aab50b7f3 0x29e2bd03d8c9f5c9ba765e14af9c1719543779f981c2aa47 0x1e7d22177426953fb6debf8a4d13c96eafea9b8c9a89ca9d (by decide) t169
private theorem t171 : Nat.Prime 0x9390d2cea40d54b345b64fa73d851e1a674c7cd6e99dbd8b15beeb9c4041fec1 := K 0x5ace66ccaea04f709628f8716796fd6f01852f913df40ed06453b5f37753ef99 1 0x5b282b6d770a83ba038be81493391dad15d324c86e51aac66d601b78729b5e5d 0x6569038729c0457e53bf150d05a50ad268e06d43caf2994229fbf7f7840c0b07 0x6035f2dc1708cb97d6266311d61cf096da6d3fe46376d336aed4dbc6e695d7af (by decide) t170
private theorem t172 : Nat.Prime 0x78b8535947a0471477d093457b5c7538f3838178134784abac263fc7284e658557b6ef9037307e823 := K 0x376ec301cfe8f19e4bea392cf756dd02a40ffa24d9d515bc8b213ca1faff6d4f83b4a779141e1abe5 1 0x74eccffa4d7b1adaa985ae812ed7c5cec0c7bf731e9c44154b0f019e9259cee196fb27bb1ba493891 0x3eec02e61a982a157512686e287500334f93c3b63ecba94d3f9a61e4345d60fd23c1ca97b1485f469 0x341e5a625ac7eae57429f0f97902dc22be5c4ff4266e55e6d8c4784d508d7ee681536d40d56311335 (by decide) t171
private theorem t173 : Nat.Prime 16231 := T (by decide)
private theorem t174 : Nat.Prime 62034883 := P1 16231 0 2 [(16231,1)] (by decide) (c2 t173 n2)
private theorem t175 : Nat.Prime 89 := T (by decide)
private theorem t176 : Nat.Prime 16353751 := P1 55625 0 5 [(5,4),(89,1)] (by decide) (c2 t35 (c2 t175 n2))
private theorem t177 : Nat.Prime 0x880f5d1a33124cd := P1 0x39aaf64b873c5 0 2 [(62034883,1),(16353751,1)] (by decide) (c2 t174 (c2 t176 n2))
private theorem t178 : Nat.Prime 0xac8299b3a3dd37b4dbc6731f15 := E 5 0 0x7f273b93e7857939057f33fd98 0x338ee063b3a9ace6037402bace 0x96f5b8d61804cfbdee65a5cce9 (by decide) t177
private theorem t179 : Nat.Prime 0x25474348777a3e9f8064645dc70860b7e92f55f84f := K 0x34d0524ae6eeaa2e1b92731b8901c87d662c1c8ef 1 0xc0f71deb66f02f18d7b3c4ee584bb6904f5669014 0x20c5be928403ebeb566f51f69a9cdf7e75e84ae37f 0x21a65eec59e659a5c9f6ea209e00963d804153d82e (by decide) t178
private theorem t180 : Nat.Prime 0x787b1192a157832ac84b6db9b7be0ac2f8f046509a3bd4c56581dff := K 0xb9f9567e991b4501eb8e8dd327f92d9572f6732ff34cae8c5dfe24 11 0x1f3691bcc553cf1dc7a22ce9af98251f3ff45ddd1e03c7efe0cb9a9 0x766a77e1f488bc709041d4413e76796ff4d4abe3271f3277918faa9 0x1d54c425c8061c0276bac672a5a0d0e8a42adf226a28219465a0ae7 (by decide) t179
private theorem t181 : Nat.Prime 0x56ec79e51d4bcda425ff625215094a294aa8af195b6d134e9add939605e600764b := K 0x1843f7fe2f60bc11792c3480c1d1194f31f20dca32d3af33c04674002a1934c859 2 0x15c4ed3d68fae622686f866d72472a87f5ccdc082cca8e4f17270ee1bee84e7a1e 0x9030ced5746fdceff2155ff5016085fe8fef1c2f131bb7bd65a6c0caf6b76ddee 0x19c63f13471f7431789b068cc763c5b3447aa758a7f8e1e9be76a39fef76766edb (by decide) t180
private theorem t182 : Nat.Prime 0x1f9c7c4b4be2773cdb13cce05cba88ee06bbfa81fa44653c981710095d8cef5377a4f6212a83a1c265f07 := K 0x1f72655689cc4c1dac797a13f530cc868231170e7c6576c9efa70b83a8398e650c75dbabb104f4ba1bfc1 1 0x15cb065a20531043d68b46c10696af34b441c9a90a1355aa07abbd2f936b3b675accf29127b76004c2807 0x202a54f23da88778f61a0c2355f468ed2923e217cd9f8fcd7a32269145b58ae8e53dc09067a71139191b 0x5919ef845794cc2aa5213ae70fd16de72cc5972e034eceebf37c2d252174b46d9c89817c9b2e17e143be (by decide) t181
private theorem t183 : Nat.Prime 2539 := T (by decide)
private theorem t184 : Nat.Prime 31 := T (by decide)
private theorem t185 : Nat.Prime 18417907 := P1 78709 0 2 [(2539,1),(31,1)] (by decide) (c2 t183 (c2 t184 n2))
private theorem t186 : Nat.Prime 569 := T (by decide)
private theorem t187 : Nat.Prime 353 := T (by decide)
private theorem t188 : Nat.Prime 2008571 := P1 200857 0 2 [(569,1),(353,1)] (by decide) (c2 t186 (c2 t187 n2))
private theorem t189 : Nat.Prime 0xf2779269ccdc025f := P1 0x21a542ca6541 0 2 [(18417907,1),(2008571,1)] (by decide) (c2 t185 (c2 t188 n2))
private theorem t190 : Nat.Prime 0x58f010027f9d9a928dd199561102a1 := K 0x45e0d0d15139df7fae8c9556ff61b2 1 0x42b782482f5d448245461d4be4b09c 0x37d29eceebc20078a74314b8ce7d92 0x1fcf9cef90dd25d75b652ea82daec8 (by decide) t189
private theorem t191 : Nat.Prime 0x16415d0ff8a9b36f7841103e73f3cd197783142087a9 := K 0x27757b7a6a0c3605b7990b3cc3f7bd2d21a58ad5de5 11 0x3e81dab689eca154da1784ab35121682ce58b9420cd 0x15e2300495c40a0c4f8eb58f87c87fb92f2b03eb5b58 0x129c7475f2c5e9141e002bfe0ebd52b60bd167506c53 (by decide) t190
private theorem t192 : Nat.Prime 0xb9d9a3a823b683640e66fd3acf18ce381af87ff45d6f2e180226086789 := K 0x999c60156be29b9e7464cc13df6ab4e53add10f128a7a619117306f24e 1 0xa8675c7ef12bb9a4df5ce792c7afbe7c1335a651889ff38fb1ab3e6203 0x88a0eded78e67fcc8485d1c728d75a29168c217317d469a9ec65046fb 0x7d9ef9f7fb6e4e7352b5b24ee4750537ed5b78f30a318d24701f8cb2e0 (by decide) t191
private theorem t193 : Nat.Prime 0x143accbb2e3f2db4790e238af389a7d5c98fe2d4653c98c19691e6d9a0bf90bdf180705 := E 2 0 0x8811a7219a06da5a791063295d18eb759434c49c5ddca870da95599d973bd27f52dccd 0x54f0b6eaef1edb01de9756f5610c79f2efe58628a32a5f93d59e301ed2715d4bfbca5 0x13599dee41b97e341d62b9b7037432c8add068a290ff54dcc4562be6acf674d608460c6 (by decide) t192
private theorem t194 : Nat.Prime 0x90d9ff4cc7696a814b9f6afcd6e8811333bbbe9537db0824f8ab2debea3c9d68686e561559dfcc69d6e89bd5 := E 1 0 0x18ec547b03e680c462697328118f615e4f90f4d95ccf2614ad0ba5ff02a74ac5aa8da22b87be290da12ad51 0x84e28d263ebc7985177863774ae46d6c161dda06118d97ae77581b07dcdd5b7b1487ab74007a606399392e20 0x63d187d4c109b18a41fbba0df013a3675722c606e1354b41c260bc74f74615c4662e4a071359de045fb64b8f (by decide) t193
private theorem t195 : Nat.Prime 9643 := T (by decide)
private theorem t196 : Nat.Prime 22718909 := P1 9643 0 2 [(9643,1)] (by decide) (c2 t195 n2)
private theorem t197 : Nat.Prime 234007 := T (by decide)
private def v198 : ℕ := 0x7d738cd4b6f247
private theorem t198 : Nat.Prime v198 := P1 0x4d5d12a09fb 0 2 [(22718909,1),(234007,1)] (by decide) (c2 t196 (c2 t197 n2))
private theorem t199 : Nat.Prime 0x4e683804f2576c7 := P1 0x7d738cd4b6f247 0 2 [(v198,1)] (by decide) (c2 t198 n2)
private theorem t200 : Nat.Prime 0x22144cec1c667794bfcc911f9f := K 0x231a5ed4b67d512614398c9d2 1 0x3c6df6607f49dd029e1689842 0xd60d8c1e0f5f719c2f2214eb4 0x4b212f06e7d0c2aae64926736 (by decide) t199
private theorem t201 : Nat.Prime 0x20e3f482ca1f924d0abca9bffb79c0b6f2fb137 := K 0x1d94c30d705349dbbd20ca68149f996f63521c8 1 0x76d1e3295dc1023c895edc08169c4074a0eedf 0x120362690678adc60636a564a46025220b92982 0x1b0fd51be7532b042b6fce95404f5893cc9939e (by decide) t200
private theorem t202 : Nat.Prime 0x1ddc1a85b6089a3a2048fbddf8b05fa207df700373b24e53a7f1f7 := K 0xf1690fe93f7410d853b4bc99fb28dfb0cd49c7bdd0a7027a8827b 1 0x87cb188cdd342c1b4d014b7c9f8bd0e2031225ca362651763ecff 0x590c91e9e1b5e311b2f33ab4d10431a7b8a3e518009ae7f290a04 0x1bdb60eca9a3a868d1d7ca683cdb9126d1d6aa85acc19c7c8eac71 (by decide) t201
private theorem t203 : Nat.Prime 0x342599173e1166d8d33cf10efd1e80881681635a34f75ff41dce80cbe2bbfb6b3cc61 := K 0xf98046d9044d03e5b41ce7653aa07b4e533e92b69f3c1987f4378f0c581de3db0220 1 0x658098c1cd873bb0867d104fa5347d59aca17b9097af0861b57ad36f54ec46b735ac 0x30bd57f575b0626eb5d22db65dee16c83a4bde09d123565f316381b6fd1a1fd9a9ba0 0x2ad2c98e09908c904ffe99b60d8fad3ccef18d3f2204995fa3d5a750ddabb3d7b4d22 (by decide) t202
private theorem t204 : Nat.Prime 0xb54e4c80e19dc8883d7405d340dffc1e3d9a39358d4a823c967fcf1b9844b80076aab9a1a25 := K 0x6f8bb8b58c7fa108b84d3d59cabab9f61c315e4a7e710479ce5399858797c25f0287093fd2c 2 0x26488c6d68c614406f6bbb35d2a251a819ee25fc317b8c3a14c7ff945c8c8c212d59624f8ea 0x5185000cce7221a5717d4aa92e79bda4548f0e632fbeb21682ba505340a8887bb37eb9b45d 0x3d0507fcb9a8c49f5a3289d63ce1676f0c7d4556240587fb405105b6dfa27819378c50745b9 (by decide) t203
private theorem t205 : Nat.Prime 0x2ab454d529b62307384472b1a477b1b5a23b7492cbe491e9ae53af5cd22178c3fcf1af5ef16c0baa9ffcb20620c9 := K 0x2485261bade692d1922adaef6e173d8428c795ad133f68865553f52f4f4cd222840597205e8c170c2eb59447a71c 1 0x610d10719a4b6affcb97a8d70b84ad19d9242d3af20706c49600f768769cb2874db0c3b43867cac2a4fd7d81b4b 0x1f483b485ef208608bdda4f9d30a3b5d9387b290b129a00cd5423780ee34b760f8fc8d0b2c69874b67ba0416b1ea 0xc7fab5166bf026603de91243e7141540313cda31266acaab1cfb8b6a3027416f4c5843d775587fea97b21a8347 (by decide) t204
private theorem t206 : Nat.Prime 54167 := T (by decide)
private theorem t207 : Nat.Prime 161200993 := P1 54167 0 2 [(54167,1)] (by decide) (c2 t206 n2)
private def v208 : ℕ := 0x1b45a6ba32b
private theorem t208 : Nat.Prime v208 := P1 161200993 0 2 [(161200993,1)] (by decide) (c2 t207 n2)
private theorem t209 : Nat.Prime 0x44d2befe222274dd := P1 0x1b45a6ba32b 0 2 [(v208,1)] (by decide) (c2 t208 n2)
private theorem t210 : Nat.Prime 0x2b6150c9585a7d028ed553852a7 := K 0x245d248a68de7f18060fca4a76a 7 0xffd8ead64d7172dd34c0113855 0x81aba97f382851b5634acf78b8 0x23a99ca208a91a61a0e0c0f5509 (by decide) t209
private theorem t211 : Nat.Prime 0x9a210b75c610f111af78c663b15699a7c681f90ed1 := K 0x5eba6c732e313b3a2296e0eeb342e7920c0e2b3029 1 0x752076db3e9b2b958d8966504484f0b77d0250a0a6 0x756ef177525397dc937732f9d295df4f2c4f5d2138 0x4ad359ecfea81d592fef0204ccfae94357fb451dfa (by decide) t210
private theorem t212 : Nat.Prime 0x137c9ebd18b8ed2e380a3bb08f7cfd440d6d0f8dd054386ac8070a9b3 := K 0x910849e0545bf18b097f7e82b228fdc4a59fc430b2a1b35ba6c0d2a3 2 0xe8d791285c7150b0e8e64c85a78541e9e4cfa4c7a3dedca4deba5144 0x2d565132ee4812b3a33d9cb0f8d23c4bd418cf12e09a7ce05aff0734 0x11936a809e1fef17b49ab5e7c5ce43d4e6e876e9d31a88f5a2b1b7de (by decide) t211
private theorem t213 : Nat.Prime 0x52c0008218499bba57fc041729d389fc189f9bf23c1da466c8993a0ea5d39fa32f19e2ba4f1 := K 0x2959bdbfb1ca6c88579d59bdecfa418a9db8e7de80a86e430b53f8dd97eb3201d624b7c703e 19 0x495e1e107216dd870990186c6e1c58886ef0486077ea37a27069a2043049d63de05909c19db 0x4d73cecd80bb3a4eb58b77c5be3b669a8325f5f80404871136aa7baf59fa51ffedd298ca6b4 0x39c694d36d9dfb847bff074734076ecee8da0445c877d3ad5e87d61ebdf20a3742b35ab9a21 (by decide) t212
private theorem t214 : Nat.Prime 0x3ff77364908e466517ab4b9977d10995e378c124a98283c19f6a4e2dfeac140841818d602b94ef1 := E 9 0 0xea0baf01459036e4a5eb7d63c01e6e03d465296c828a6bcdf1507e2f50d77c73a7ec1ab89143ef 0x11c7e21bbd1d2e62124b7f636680535c317689788bf858c19d44296c181dfb7324adfcb61f73c52 0x3cc38dbe8e8f9f93f41c234695529855dfd5d3fc975ca234fc44a7bb06e407ac4b5ec9912e8b392 (by decide) t213
private theorem t215 : Nat.Prime 0xe7770d0ea0e5463bd1ea7fe8fa0103270c236208e942131f26f1762e8ab18c21c9afb91a0b6c2ffc00c816aaf6c36f9 := K 0x5da83e539ebb9d0366ec0149073b9263dde226c8c00f3b0808db01d5ce69175ebe5d98fcd67b4fb22d093116cd26624 1 0x8360912437f130239999f262fd3248cf3f4cd5539886335c253cf59cc1b4da41ccfdd10dc3c179a482b22081102215d 0x797fb25722701e8e7586a2acc873cae8520270c806d0e94b4a7e856d1c78584caa6ef255decb73fa3c27df736257234 0xdab90cf9f5e9d8f263b4411614eae0327cc89d5150d9bb55db712220e8451d3f0d3a9a15512f5737f33f1f8d6ba17ab (by decide) t214
private theorem t216 : Nat.Prime 354253 := T (by decide)
private theorem t217 : Nat.Prime 107 := T (by decide)
private theorem t218 : Nat.Prime 0x5097b7ece59ca1 := P1 0xf1bf3f25 0 2 [(354253,1),(107,2)] (by decide) (c2 t216 (c2 t217 n2))
private theorem t219 : Nat.Prime 0xdaf8eb7b56c4d6a37e82c81f9 := K 0x6596ea0154ab2a30e75b1d77e 3 0x4dfad01aaf5c1afb3d7bb052d 0x2638b193c84d912e83a186280 0x856d926772321211f55f39472 (by decide) t218
private theorem t220 : Nat.Prime 0x86d8e80329e2ff14816d8a34287e4aa43290a4af699 := K 0x72280c3370aa7e8b4394443c68b6c3ede1a9db54d5f 1 0x353ef42d35091e206ef0087f4e061bbf7810d13c9fb 0x77ce6629a0e662804bdc65d072007efdfde550f62c3 0x60888dc47012b8c025e78bd58f563a522dd04661061 (by decide) t219
private theorem t221 : Nat.Prime 0x19271f89a99d40e7eed60034e2607d8bd2d4ae0a7925e223d6b7d1 := E 22 0 0x1a528324cf3f07b31a0c821fb2c617a3ae96ab6f27eb10f590800 0x1463b17fadb709374f0dc7df6ea0dc8fbf5aa1edc623e91a7521a4 0x218331e815d311fb7b3daa559e9a080cd6be1d0fb8d060890ac3e (by decide) t220
private theorem t222 : Nat.Prime 0x2eed66e27561d438a9d42e21cf533fae3d099c9cf709247a5bbf8d1bf5f80bc6f014d := K 0x3b1ed347b149027f597d2f968b2483fc50c89fb8cd01009f7032eb14ca805ca7e014 1 0x235aac518b91c174b82eb60c40b04fae7dfd87aa643073a481c99979553cfabe28013 0x1374fa6a00a017f823bce7d4307c3d1fb119bf86376d09fe545b3b99064140e23bd53 0x211bf716f5943c94a678d19a1557a9d29100bf6a7c94037f4fb840786a11785168ab (by decide) t221
private theorem t223 : Nat.Prime 0x46945828ed318652222c9469d1c6f66f8d454a9f8dd63ba75384d470bb771c2e4bed7d7bbb13 := K 0x350a70f3cba8e95e914c78d20a7778b3fdfad93fc59b8ff69eccd0c5ba27cd4038fe04e18dca 1 0x18d05897b8d368da793b2b66c9f5c15721da814f69ee644f79bbc6f667840ac7b966b859eddf 0x3b12d9c759a378fb995998cbdd38a41a3d2efa3dc255c59d32fdb999418a597d53a2f911be70 0x45c3d786c5c36204d78695b0e3a71ccb5743018c2d8d72ab8210e6460ef268c75a6ab6471bd3 (by decide) t222
private theorem t224 : Nat.Prime 0x5087c271f3e864a475f3770a7d62f429c8d01b6e9baf7609199b881f074eef820d5c7c0558b35eddcc019d2af12438798c1 := K 0x12d74effc99c13ff652bed15d157d6ce484e78783d12a59bb9f3ec494b699c802a2f075d82fcb6e97053fb7b78b289265c 3 0x349e543de377e881b6bcde0ff7bb57725d632022bfd8e7a5d0e4bea493c0e3a44c23cb47bf031b4db771d4a52551db192e6 0x42f2ec2f5f277ab6eec9920d535816abfb323b65a20d93cad9656c76375646c098c26bfbbaa54d5d2538979a0e23e75cf2 0x367562899a8993b28d19bae1ef0a68831768e759d4a6d226387108c3e29a3706ec181b4a4adffd30e372ec02f5fbfdb5e04 (by decide) t223
private theorem t225 : Nat.Prime 3083 := T (by decide)
private theorem t226 : Nat.Prime 3255649 := P1 3083 0 2 [(3083,1)] (by decide) (c2 t225 n2)
private theorem t227 : Nat.Prime 109661 := T (by decide)
private def v228 : ℕ := 0x5f76a6ea360f
private theorem t228 : Nat.Prime v228 := P1 0x531fea283d 0 2 [(3255649,1),(109661,1)] (by decide) (c2 t226 (c2 t227 n2))
private theorem t229 : Nat.Prime 0xd6caf78ef9a1d := P1 0x5f76a6ea360f 0 2 [(v228,1)] (by decide) (c2 t228 n2)
private theorem t230 : Nat.Prime 0x31f00747d68f9ce3fe1c74981 := K 0xba9071beeb8479541de705f3 3 0x78756cb25fc811fadfbd920d 0x2d1afa77d700a1ef6da5fc662 0x31e305e1ba75f723d9c3a7fba (by decide) t229
private theorem t231 : Nat.Prime 0x8dbd78a943da9a9daa04e17ebeb7ccc90b192b := K 0x5464f50a8f99bdbdcad5be8141dbde2acb547d 2 0x283ecc2835ab4367ab9d1b047dabb93973928d 0x290da42c82221c42d333851685d3c5d2b90078 0x5a95fc971bede1b1aeeeacd494133b080999ff (by decide) t230
private theorem t232 : Nat.Prime 0x26822c0a1c766a3b97ec460e1d8ca31ce3a53d3ef8efc255ad4ddc56bb636f := K 0x2249c756927de4a55dbd4f19f0346571ad5a2f032be9faf9209d309dc35a94 1 0x235ea0ede2e61d2f342952a7941d54c485b00f84d364cca13e913e764f447e 0x21c5428c22dc7ebcf10bbb6235e51a3ae7ba7804daf15802a162d4ff94c42d 0x7587c8803a2bfbf5b8622a88aba80c473ef9d95409d85c277830ee98cf3cf (by decide) t231
private theorem t233 : Nat.Prime 0xd34e2c959721310ae4fc9d66cfbaea7e5fc45bbbcb3227b53c8eeab055557df6653c533d501 := K 0x4a974bbc3af389fce5a307fd472f3a026c90af56c23467cb6d15568e75a0f8e5a6329b3e222 1 0x11558083ad9e7f6bc3e06af65c925f35a1f27b8a908bc58b907678f472cbdde10e0804fb037 0x703d7099f6b51b87fa63ee128163e1d1bb4d66388c69f54328fba6689889a37331b63b653e1 0x6004712897a2df06b791f53b7999135117d018982a0656e9b78357d5c7d8ab5637095d9c082 (by decide) t232
private theorem t234 : Nat.Prime 0x273f7e02b5d0300ac8fff29b0e718d5171bfaa4335f4b368a77d96e263eadc0aabd9af72c17d42f8fe2f03 := K 0x239799aece2c88605dda799f946072dacae42cf83693d3c641f31411eed81b4c5c39438a8ba7033d613cfe 1 0x20471585f08cfff1c4c89d3d9560d4de27ee8ba3ff234da78e7fbe4a8febf178330d0710c82f4d55ed4f3 0x24612bf5d51fb5e0c5cc21a14454916bb742b71e0a8f1d77d84b3aad774286ac60d8a1f2c086747f9ac1ca 0x21ebe3749e4dfea607b5f9d1461e676b1bb5b18044f47e84340d15b7b6f3a60820a32a75b20718b8eb279c (by decide) t233
private theorem t235 : Nat.Prime 0x1e49dfa12df5b3025f20ef10e102dcc74b384da14cec314c1232a0657396af5311187de15ec98eb939bfc765ebac5881936c51d := K 0xae6d1ad6d28769323aa036770cf28fe1cf9315061079827ba8ea8deb263d4b6d53ba29f024b653d7166bf74f37599eb31bc98e 2 0x982eb74bcb0e8fe604dcf0fc84701259088d28620a26008567b8691408f1f768f1e2366c7e5f3167fff1e04ba885b7e6ec4fb 0xf775a5f7c73235d8b758183e904286500565e19198dbbb322e1e5833d17c4e2c2038ae9e226d15acd2970c9dbb38ab0d5afc7b 0xf786f29656066ab39a937498804dd13fe9144a7e13eeb00cdd3d7a9ce19101f06165d0a80e911ff14146c01dfc09a3f0b63a6e (by decide) t234
private theorem t236 : Nat.Prime 6451 := T (by decide)
private theorem t237 : Nat.Prime 691 := T (by decide)
private def v238 : ℕ := 0x9111f073
private theorem t238 : Nat.Prime v238 := P1 4457641 0 2 [(6451,1),(691,1)] (by decide) (c2 t236 (c2 t237 n2))
private theorem t239 : Nat.Prime 0x15bb0eba6712eb := P1 0x9111f073 0 2 [(v238,1)] (by decide) (c2 t238 n2)
private theorem t240 : Nat.Prime 0xb3e06d4c149e7b27e85709ef7 := K 0xdd2e3f602b4c73340a33020d 1 0x79baa063ea171c62dcb5fa5c0 0x7960b14b3f675f95a07594a7b 0x3236035701e3bd90a98fda838 (by decide) t239
private theorem t241 : Nat.Prime 0xa4ada37985178929275f0b8759bcfb8366639 := K 0x5a0391dfe53435947ef103f2be322b88027af 7 0x42f8bfe725ab4e46d089e5013944fcd4abf95 0x32a0347c5aed8920487c072f1d37e28a98f9a 0x1b37988960d10973220a8ba7ad5229f9bef3f (by decide) t240
private theorem t242 : Nat.Prime 0x44fa7069a82c0331ed30070a2869695485d81b472d8f726abd414081a4ed5 := K 0x2fb20fa854d52338d09a5b9c785cb6f0644ae45aee3e719e6c019badb298f 2 0x8eccdbb94bcd15f84dc4cf1fbb894f81b56eab26f761a399fd7f92d39b84 0x6295cb212e379629c30ee6ede709c6bfd68ee2c970692a2fed4a7785f4e2 0x1fe073e1a186f6f2ec411b07e0b0c9e3887f0c0e5d3ce936a09d289fe2916 (by decide) t241
private theorem t243 : Nat.Prime 0x9fdb01c114d3d4285c765e6fd6a72edcc99bf53fe3ee0d53fcac2189cf50d0efb1749ae9db := K 0xe0fd8e621a680b9e5b5fd75daa8ba52091371961e4a8569d2c5d0444eedb95c56dce82ab5 2 0x72866304409f957cac0aca93298f638db8b6733bafc30f9daf927606b282657fe135cc1a0e 0x64432a449781d70758e9786899569cdaec542fca905adfe7d238b7d204f19e6006b269786d 0x80dc1f1c065162a3560459d34ca01456771768e99e01c8f5d390d1c734bd667b9776ded45 (by decide) t242
private theorem t244 : Nat.Prime 0x276c99409cbf09b7ea86b907c0fa706dc95e18e5cc04fb9a2a536095f155f9e03ff1655f7667f5b357ca33 := K 0x2408ccbc9d92792fd830feb815d2134bd4c3c2bfe833e18e5c8f14a310224e34f6c4fdda9ff75b6127fe0c 2 0x2f91003766339e4a08c32160ff36daf7aa4a96de96863952f34fe1d201e023ab8946b0d6f2fd428444814 0xb6f78e7530c68a5738d934b877d1dace485de19503f804f2fa1a87fc6e2dd8a5db32fff67ed827acd353e 0x161293d82b16263026a400ec17d28b135c19b66fa3df1f021481c732f01e5503b08c8684f7be6b28462133 (by decide) t243
private theorem t245 : Nat.Prime 0xc4780fa6f0af0ef8122f10b7ec8d21387bdb670d9986d48500ca848c12961da141946e0831684ad95aa80cd90d861eda00d288d51f := E 0 21 0x8dd78a468abbe3347e0d62064baa8f3a26921a783303a2df68ec0e42386cb52936c4c799d0cffbfd27229548db4752365c6909a51f 0x6d6b74c0fa38a19cd634303ffb34a860d9e2e6eb449e65e1d654914167624d3c08772f469f326e3bae8966127d37fb46fdbd39e71c 0x84cdebbfe1608c32986271565526c85b2d4669c27f64058ebb7a1a2fb341058c718c26d5cfcb3e3b8c0985e985a08cdaa5120d911c (by decide) t244
private theorem t246 : Nat.Prime 528137 := T (by decide)
private theorem t247 : Nat.Prime 294293 := T (by decide)
private def v248 : ℕ := 0x10e55897f92b5848c2b
private theorem t248 : Nat.Prime v248 := P1 0x24302c253d 0 2 [(528137,1),(294293,1)] (by decide) (c2 t246 (c2 t247 n2))
private theorem t249 : Nat.Prime 0x6560138fd70411b4903 := P1 0x10e55897f92b5848c2b 0 2 [(v248,1)] (by decide) (c2 t248 n2)
private theorem t250 : Nat.Prime 0x270d90d67de2948c22961c740426c764bc3 := K 0x21df5baa5d8337b303e03d400e0cbc9de71 1 0x184af34a30b07cf225570e2a5626e037517 0x14164edca6441711dfe5ecb2c3bb0a0e05d 0x11f4904c97a8e51fef484f6b78fe875d54f (by decide) t249
private theorem t251 : Nat.Prime 0x18dbe3d5320fd93891d6b077ecaf5732f0526051ffa702709b := K 0xf562ed0716e705c01e86426e1fa2157a9195dd3e6a873cdb1 2 0x116fe6add1ba589f608c99c2ba172ab16239024a76d071c17 0x14a3713ba6195cb2f411340a9cda85b49f0b221ce993972406 0xd66a4a59668847983c0d92c849985ab71ec0adf3b1379c4fe (by decide) t250
private theorem t252 : Nat.Prime 0x35b599d5cf1729bf230271b30ac1ba37383b49579b1e34b2267eee0038febd43 := K 0x2a7fbd22d1ceba68f4986c018b726a1e023c5243e359ab4bbcf140e5cc2eb97f 1 0x280cef09a35d0a7f825e5dfb7532a1d34b29131ef0798a7a7fb650423c7f2fa6 0x19330919f706cd56d8b737aec6a3f529bf22599a1d12a3aab2d8609f2c574b45 0x3481d9065dc38f9b9f68e96683d23dce2b3880a56b154a298fe5cfb373fb63d8 (by decide) t251
private theorem t253 : Nat.Prime 0x1e48bb4fdb6071b71a6516d6bff745821db8d372b10bf1a5f175ea8ac6df18f2ece54a005 := K 0xf0fdb20f1d94774cd775b463c4217bbf91c433d1b1a4201434420abf68cc1e93e49672cd 2 0xc9f4c249a20467f2ffb76b9b21ddb788d7a1349345f2983ddb181ecd0aca3ab6e8ffff42 0x11357cca27e59ffc363334702c380704bf35d81850285e9e036fad1e0750a5b27f1ef104a 0xc2c581d3e048061dbea29ed2ea89988ee4c550afd9bf61d6b0f7fcd4c9e9cabe17068988 (by decide) t252
private theorem t254 : Nat.Prime 0xd6327ab31736fd45b1429ee73ab5eee4fb50a340a0f47abc762536165294483d68ad53edd0d07a5290fcb := K 0xc3ddf7bb91d97e1d74422c3ae91deb98d4936822eee522f38a94f621afca5b2e753bed4bcc884edc10010 2 0x10030e870115e59ec0b73c381ddf539512eb7c5b9fff4ba9a3e8c31a2bace7e02fca937a9f7f65ed59fdd 0xcc9d36ea3afb55714000c36a43d79ac0cc01c8bee582a1fa6de65412d8df0063c3789ec96fabd08885bfa 0x5b585edbf8a87cacb781068decb1e2fd936b00f965e8663117edb87b63e0fb4a2124a7abdbf4d284ff1ef (by decide) t253
private theorem t255 : Nat.Prime 0x539b9ba129b26f1dbf34f95c54f13ae01a6d2905c09269962d8b2e91dfb4d3d1ec795b270a8e82c228dd3d9faa0a5047039397e37a6679 := K 0x3daefab7e7be3a3a4095d40b166af516699e1c155917292806fd88821c8d624576d2043fdfbdffbb9e1ebbbf1a38aadeef3a4d0c0bd96b 1 0x21653680cd37cd5764eaa4702579a92f992315c252d4c575eb065689d20f9177762b999178e1421674b470bad1cc93b5113f3149f21659 0xeb19454b7ba1d842e0db041873e1e0202e36cb86129b7d2df5c2e94f0fedf9380843edc5cc23f218cb1f2326f7667c379293f6eaff557 0x263e343814ddbadd1ba269b85cb728a6656a1aa9a9f7da17df76b295bd15df2ac4420c77f5b79d41e674793075761bb408fd5a9e0878f0 (by decide) t254
private theorem t256 : Nat.Prime 49123 := T (by decide)
private theorem t257 : Nat.Prime 16996559 := P1 49123 0 2 [(49123,1)] (by decide) (c2 t256 n2)
private theorem t258 : Nat.Prime 35353 := T (by decide)
private theorem t259 : Nat.Prime 3323183 := P1 35353 0 2 [(35353,1)] (by decide) (c2 t258 n2)
private theorem t260 : Nat.Prime 0x4d0e58c07d819 := P1 0x335ee5d5a901 0 2 [(16996559,1),(3323183,1)] (by decide) (c2 t257 (c2 t259 n2))
private theorem t261 : Nat.Prime 0xbc8e1cc0e3890265d172149f := K 0x71690dc607ed9e06ce30cf09 3 0xb2a9a6c2007d17fe180e532d 0x6d7a3684d884519421080e06 0x2c8095d9d3c8612ec5c49329 (by decide) t260
private theorem t262 : Nat.Prime 0x49c220a5ae3e25c2bf0fcc94e640e8ed795a40ff := K 0x298959540560998a30d27190fd8f859c564d0284 3 0x324deb9f3f06efb4b43e6db3152852934bfd4ce5 0x342ffa42ab167c668c0f0eaf9b8afe2f3e0bfcbf 0x1791605653a259f05ee531a89eeed42a2914d1fe (by decide) t261
private theorem t263 : Nat.Prime 0x7bc9a1f3c0315855427186adb1b7cd79c40faf61f3ae9aeada56b := K 0x1807b43021be8d3ff3c15fdbe53c1a5a29d408164cc955e412cb 1 0x24723c43eb328a323b7c97b0447b7b33a7624bfeb1c5417ce58c9 0x2aad2799bc66c9d5e77050420fc4bd508b56281926b64dc016315 0x3fac48b24ef7fb2427d0133d1e8bdec7a41b045e3833e06559a42 (by decide) t262
private theorem t264 : Nat.Prime 0x4a7ec5977e6afd2753c0504032581ce0e5607e7338986a8af27ef57b842db := K 0x2684b56918c553f9fe1cf79c26d6df8170acc92ecad32f828c38cc61f672c 1 0x394868f0c0051b42a4491384d8de0f3d1656571a056eb59377915af27b4b7 0x309b140ccfe6d9a402f81b9d4422137fa61622c3d5a5eaef840c7d3439df5 0x47673019d20bca6ab5438c64cdf1898f31e8ae5d983d8b6fedf9ef56bf9e0 (by decide) t263
private theorem t265 : Nat.Prime 0x1511fb45eda64b090a53528e59856cf98546457e5caf2dfcdd5ea1bb4f27709ea6a5d80232b := K 0xd86143512b5a144ed85ffa4e681a74645fa76afd2320d7af8faa256e8bdff66029c88d1470 1 0x7eaf391d8eb81e4226f52af5af82904cf0f96dea4d1e735d1b1e11d3f8cc98865351505ce1 0x2aec2eb3b266115578f5a4d5e5ed71b90e0f1ef92bc33437afd5696daefdd7ea968fc5c734 0x13b111f711b15f83cd818a67e9c3640f737fad3438d57e87c658a55bcdec4cb673d63196a75 (by decide) t264
private theorem t266 : Nat.Prime 0x74b3a29714789d220b21d0fb1cf4f05783bb6579ae949a2072a276649815beaea1ad220a741c590817739 := K 0x661bedb5be7314322f0e3f2300094e0f9550e4d92197ec01d72627677b705f3f67a7551ddb0fba1c673cb 1 0x34cb43e53f6ee81448606d52bd54922cba2fa27226b831417d809fe286229f0c53b29014f78ecc065c2a6 0xd2a2fc2ebc01dc5d43e10c6db860810b884fe6ff19485c355c2cc6d53405508a40dec9d802a7592085d4 0x47bab745d2ad18129ec1665b79271c105b565185156c45eb03dc5b92b521b8b40009b40db18772f38ba9d (by decide) t265
private theorem t267 : Nat.Prime 0x11596a15f071b6fb89e8852f43716b06256ceb5cb343470715fd7abcfbe1a65931ec9f20f2123cd5d64da7782d757 := K 0x5dbf29eacca8e37c75ec5bd4953a99e370a64553babb8a0b87fdfc15ed58fc5fce2bb88e83a07833ce3f8c4054 3 0xe118093766bbe1dd82349eff07ade47b7cf2325efaf940da08c1cd7702cd0c5cd0306a09871a8d4db033c2dd131b 0x65dff644cd5ea087a0daeb4bcc82cfbf959490c20cad61957f186248ee1b268805c0d05b83cfada43dc7f1d354b1 0xbeb4ffc1bf1596800aa8f4faaa4527106eaa19ee1da464d008fa9d6a33fc0030dbe2ffbb7c1e5d9fc2891f30dff0 (by decide) t266
private theorem t268 : Nat.Prime 0x22a1f286c5fcd6f6add3168086658f40d2e084d537956ad23bd7fff99da3253d32c472bc1d6ba65663ffb5a5c6f3e147cdd39d := K 0xe8a2984698799af8ed09395419dc400fe9cda00cba4c925f1ce7fe352cacec7951732e62312b3fcc2e97edd0b621ec263c807 2 0x203a843813d29a44245c679a5acc6b1f85298248c44eacf297370651ec531e386c9f9d23a0fc1245f1d86140dfa8d7a77aca02 0x285865cc210398dd05e1648efc2e6ac7d262b2716b15b5d470357ae5bb3b31802e6c5c96adf08d0ccc80dab64dce44c06fc67 0x10108e261c6c9a422866dea38f2caadccce9fc082ad02101c00ac737d1ac9715b20d0cf347b0a94a98ce39879061fc6e469ef8 (by decide) t267
private theorem t269 : Nat.Prime 0x262e9b25ac93cdc09cb70834cb869e3c21f183f0f17e9d1a265284c77c228b8fe93737c1a7512ef4fd3b71496f5e6fc33e412228517c932261 := E 0 1 0x8759365b84d278cb98ff742782bd3b4ecf03625c12b2b024506173aaabd1de0334c20f152d342eaa39f5c56dfaf68bdbed8dcf8222a4aea44 0x197758199577bd3038a3181579ec953770ad01db373216e42780ede6a2353d5002f0dc7b44ba48052619646d4d0abd8713521f47dc81eee16d 0x20e3d86aea886d65dcc9dc06445068653d09c129dbc4799cb4404b53744b096dc7700d27671317f578716e7245c4862d176894eb2c7bd05919 (by decide) t268
private theorem t270 : Nat.Prime 15383 := T (by decide)
private theorem t271 : Nat.Prime 28920041 := P1 15383 0 2 [(15383,1)] (by decide) (c2 t270 n2)
private def v272 : ℕ := 0x1088115b8c3
private theorem t272 : Nat.Prime v272 := P1 28920041 0 2 [(28920041,1)] (by decide) (c2 t271 n2)
private def v273 : ℕ := 0x1088115b8c31
private theorem t273 : Nat.Prime v273 := P1 0x1088115b8c3 0 2 [(v272,1)] (by decide) (c2 t272 n2)
private theorem t274 : Nat.Prime 0xaa7b330015b951 := P1 0x1088115b8c31 0 2 [(v273,1)] (by decide) (c2 t273 n2)
private theorem t275 : Nat.Prime 0x13727ff5d9a7bfcf0b413462039d := K 0xffb8df23bab039a434243e0811d 1 0xdd0002c23b6bef04b41c05988a4 0xbede7a0577b3fe50ed5a6390d68 0x327af72f93f4baa212f05ce16bc (by decide) t274
private theorem t276 : Nat.Prime 0x5174e8ad97e6bf9b800a959404b9fef3b680dd := K 0x37904c9766f3d63ab062f8f81d172854cf0ecc 2 0xeac784a896d7e81d732a16e6f1b1ce062c731 0x4c23a6e33198e017e6855f18642a75532b93e 0x40eee646d06990c83ec9404799974d035bf363 (by decide) t275
private theorem t277 : Nat.Prime 0x1a674d19a6de88e11d801fdebf753893150474a0808c919c7e08506a3 := K 0x163a329e62bd4406e1fabd858029c67d12f0a473d2d6e315169792829 1 0xb47bcf0d5ad11ff86216f1fd37141563e8c107a35adba11932bc1e58 0x6595a68f4003a8cd5c75f170d9c8cd6e9a71d8da32b02ab3505b0516 0x9a82011bdee12f4a4b081c1742319c123ab8d0ec224f750233808703 (by decide) t276
private theorem t278 : Nat.Prime 0x4967a94adec38ebdcc00c9e774ec5bd2aeb690978aaaaef701aa263db3f566ce2d886d50911 := K 0x2b7b8c5e2d892902aef05855deff92cf9e739b8988978419bc29d2e0ff88f917e92b139d85f 3 0x3109dd09dfcad8593c1af52a2a5ae7b87abd571d0323c4ff35168b3953c22e97637059a8c96 0xbd16f7b08e6077959fd04cf3486ce57f85f6fabe32c3b0006db4e781f0c365d7e3fd67677a 0x24b7fd66e5bf3fd74e2e43c168a71d1417b2a1a50186ff233fdf89400ee37976a9f63fb9058 (by decide) t277
private theorem t279 : Nat.Prime 0x1249d461e9d88daa880f057e5542e49a77f71aee54fea08938c341a37d1def6bfe458300947ba8cc0ef7ebe37 := K 0x41f0ed8796d767327d35a5fc783c0414688dc637f453e9572c0a96e7b8e76924dd77642a8f166debd249c735 1 0x10344594d41154e21115774e03f32713ec1b0fa0a34107184c3c1abee11cdc4d0e3030d80ff04579e63547fe3 0x74b25fc6ff2b4488c7b5d963ea8bada122dbce0bca8791453866045dfad500179f0adad92288c6e3f89a3cd0 0x4fd716fb576d78aa27d38db6708b27e32cd3c2442f6d846100bf0afee6431776ef7a130d2af8ae04561964aa (by decide) t278
private theorem t280 : Nat.Prime 0x176fd5f98fdab0e54f88ded99cfce969597de08449029bd1c3d6ab59a099b7761293cec23f6eef1a8522c948a39fed21b99 := K 0xf2611090ba71eb1bd2e74bca3ab9932639785e98ef9edb1a9a18536e3d7bcba9611d9959def91e2448044b6f7ca875f5df 3 0x10060cdc6f25f1206cb62f108577dbeebcfc6ccd5fbdd32ecba6865b82d79c9ad5243a28466f40f4352f5b2ccdec3c572ab 0x7767195f1b1c3d2f449476c6c26d616edefd1588c2d5b8b20be589139ca24ccb1227afdb106148344dd9b42aaf03e2d4dd 0x6e4be5cb1692e32d8152d46c60a222d2025e9fdb4effc4d3cbb6c4cb6c2d06c78c9302484a0b4a53e728e800fc0665fe89 (by decide) t279
private theorem t281 : Nat.Prime 0x12aadf383e4ccf23005e785217d553d2b4345d1ac7817ffcede66e0cab8fbfad9eec50117cb66fee24e294d60023f2b23baac61c283ee0c52f4925 := E 8 0 0x7dee334f47f4272627dd81662dae3622b8f228ea5768db88af76c5b0607609110e21b66ab00e3f7e77d7f269fe9251ab1b9ac42c31086716c547a 0x10e24144828fb46b1126ce539171463b8ba6659fb8d6cc3bbfd532424de1293eaefbaeec50239bbfc7143989c805b849de66539967017a343a6511 0x99d45a56b08d929ca4660c8a31c2a33a5518b08d18485325ad4e00e0f0fceba7a1b8bc362608b53520bd3e1a88d71c5bec6c02dcc6922afef4b86 (by decide) t280
private theorem t282 : Nat.Prime 556537 := T (by decide)
private theorem t283 : Nat.Prime 468371 := T (by decide)
private theorem t284 : Nat.Prime 0x955b51e435b3 := P1 0x3cb0e452fb 0 2 [(556537,1),(468371,1)] (by decide) (c2 t282 (c2 t283 n2))
private theorem t285 : Nat.Prime 0xa77df71f16343d4ebfd77f := K 0x730d90240d76ce61839437 7 0xdcd3f1535c9e44dc57c72 0x3f0d9e8bff609767d720ea 0x4e749e6d37dba70f02e730 (by decide) t284
private theorem t286 : Nat.Prime 0x464afc3e1bc8a9ab82591b00ba605d777efa21 := K 0x281638f9b152ab8f4dbfdf9d9b59cf643d20bb 1 0xe81844d5ec6275a4b08e06c7db5e52b2631a0 0x13d9b5cc8d9c6e80087ed923ec4b79bb72d478 0xbacb16c7b64f9eadc7ef341c702288583db88 (by decide) t285
private theorem t287 : Nat.Prime 0x46742c6740af7386256e6e6312056cecefb30717372ee15b5 := K 0x39fe8f2a1c3af0804d46bbec37ded45e8083972fc4bd828a5 1 0x13b36df6a02f21b126ea59fb59ad12f123fdec1ba12257d16 0x3358aa719f725efe75471a0533906cd7c2b210b0d5dab62e1 0x22dcbb3c3219c7292f8f9315350dcc1ee78d5fc4fc5c0e95 (by decide) t286
private theorem t288 : Nat.Prime 0x5a9219468eb6b3d9518fb233a477e64f75b3cb3bc43ac4586ce06f47e5b8c691 := K 0x2d3d2686fabbac6dae26bfba9ccf154aa86f644fbd6d6c6852e9746a0f7ab9a2 5 0x4979d1c3ca0a60d50576a0467fe07484498b91951c5fb5e025fd4f4a604e6427 0x94061fcc142d2299bcada3d1a0fbcbc8323a5e5be3f74acd303c2aa4170c2da 0x2c9d607483d23ac120b1a4c41675dd8dc38b71a72aabda0dc412b58ef1148005 (by decide) t287
private theorem t289 : Nat.Prime 0x34843c9e786cf70156c8660efb654b63f0e954314e75108c979dbf9588700dbf0080dab4c252d := E 6 0 0x5a972a0f0e18243f223d974b3a9fe2b8072f7c96649e85c1717037f05598d7c5d5957ad3af5a 0x49ae5b6ee519355adb1049fc6ca5baf8459584eea1da71d5adc127c70a1d9a1f38162f0f25db 0x96507488f670b1db47f50a493a0a6351eb5ebdcec1898bbe195e7ffe6a45b5d9eae0ebaf5e13 (by decide) t288
private theorem t290 : Nat.Prime 0x1e5fac536d2c348dc06042cd9477b301d6782ee7f060d150b5ab8e0c06d0bfae1ad000299732b8f3bbb3168d7 := K 0x9db4e1db5e889b8982a5e523fcdb490774887f76be43bfafd92ee80c1cf1cebf59d3e41127885e695cd84e30 1 0x11f9a78ffd8882b5f7a025a44027fa65be3e3fa090cd7340d8d819c8e47c0da83ccb2d3e0223381c72833ed03 0x1e4407f4b9de977549fa7d197ec2c6eec61c795c5eda1c33a7c96e9b4c9b09400c3761a2ece88d8a048b5a8c5 0x2f5f0e6f394210b4216dd439a7d4ce1f78d2dd8ef516b577d1d8814e4f1d2c388f629af7c462c8033310f88d (by decide) t289
private theorem t291 : Nat.Prime 0x2583f0b3c395cafb2420366edf7e7e538721edc8c576c075cbd364ed8e45c413649bb53c84bd28719874b6bd17e5bde3 := K 0xfdebc057fa8f45c6c27e6ab4cfb52a2fea60e78d33a5f7873d920e5e061910fab1e1c88997198d7854207205d73bd9a 2 0xa7aae2b64c773c723b271cbbe9247ec151d98c875775e311eb021bc5527c1b70b62942e851bfc6f6bc85c1ae9618b30 0x22215c568d068314a0363dc1f30bdc334403fa2791e1cb25cdc7ba2a7ec3ea4ad05374f2efb881c28149a265df236b4e 0x1182dc2066578c7909f28d5b084c54428d2274432d37c5035a0d13f988335f935e320737e304bcf921ac8cd1858c5232 (by decide) t290
private theorem t292 : Nat.Prime 0x3a376f28a3c358b3c7dc6c74eeecaef1e7c38f21e0f4e97376ac278fcb45f444b83dd35ad4542faf7ae3d2dd73f37a2556c7a2ac4ed := K 0x7aab41784ddf5443a23e1e956a32abc9b66e8814d3bd3f43323ddb9aede82ae4d9f462c6cba1d90c00e685f9f30aa9427a597b0762 1 0x120920fc9fb2a76d26fd261791dbe058870866a31889d734ed6b3d50e30a547ccb1cc6f3198f73d97b09b98020a044249f3281ed022 0x278e217937316286b17a120793af60b415bb015e567eb6819257724d9bd97fe859f7aab4cf1aef91853523e69d02f51e2f90bfbbf46 0x2f03ab3a146caab19bfa7206f1de2c9c40e35c71911741ecb66e9a5aa25d2c414bce0fa69c703cd6ea9acef630fc6d849ab90475780 (by decide) t291
private theorem t293 : Nat.Prime 0x954ecf0049cb377d63a3993c1ac03140f57411ed8054b73f708b5b9536f2ee891b6cf928de0cefa02ee4838ee37f85d7af5c162a95a56aa7233e7bc9f := K 0x27f2cd097349ca416c371dcb03214acc6014e2aa2b987e45be83c5ad190bdb58ac5798ae396f2af03911f25521b89f00426729b9296103e249bb63933 1 0x7d41eabb5d19a3a02cb3affd38da9e607f12dd5393fba96f7901c9d355438e0a51edfc4dd21ad16c10204cdefe1c7a86b9577e3471ea1da6b2ea28d73 0x2720dad23af2f71cf6302c270b4fa4540071f0d9c1c0e4f6412514b65288e163d3859dc817dd1936b630606b93e5b8adfe6dbd8f682841b7e12dc53c4 0x6544d0f51f3973295cae8f5d55710b1120e0f4dad033238f17e1af302fcb7a06928f7d82a34ab49b9b8dae9f70f08f76b3e8da45043b0e4202b61c26c (by decide) t292
private theorem t294 : Nat.Prime 377599 := T (by decide)
private theorem t295 : Nat.Prime 253746529 := P1 377599 0 2 [(377599,1)] (by decide) (c2 t294 n2)
private theorem t296 : Nat.Prime 699221 := T (by decide)
private def v297 : ℕ := 0x2eebd5e09bd072b6b
private theorem t297 : Nat.Prime v297 := P1 0xa15df43e4c35 0 2 [(253746529,1),(699221,1)] (by decide) (c2 t295 (c2 t296 n2))
private theorem t298 : Nat.Prime 0x119870343a6e2b0483 := P1 0x2eebd5e09bd072b6b 0 2 [(v297,1)] (by decide) (c2 t297 n2)
private theorem t299 : Nat.Prime 0x98762872b1daf6e09717b2e821f := E 0 1 0x49ee8d1ba696fdaa42903af3a0a 0x95a21a620bb958385dcf3545c69 0x8bace4b534415af162559a457ce (by decide) t298
private theorem t300 : Nat.Prime 0x25ec6539882ccefe8a64b7055bb18f2f9ca3800dad7d := K 0x48f22512ea0b62424b678efcf70fb292983fbe7e848 1 0x102f3d43bf0a81506120e0d909ace56adf9d454d09fd 0x1d9c4f6e0a2b31a83d5a79435c0ab65868a05ff0c769 0x114fab6b3f8869dcb941688a064a8bc2f95ac9c91890 (by decide) t299
private theorem t301 : Nat.Prime 0x27451281e75c744f88460de82ba868cc3e452940c13a5453b8dc577d := E 0 6 0xc02c967ba29857a5cb670d03205e3df23ee7e2b13ad62356055ce06 0xcca732f85301f5a846dce5f1341ebd3956caf45c7a4c9cba875135 0x1071bdbc85ed727ce569fafa3cf874ca04ba0689fae8261e55b1e02 (by decide) t300
private theorem t302 : Nat.Prime 0x1728f46e3621e96e5379a659aaea503f95151f1735ba38d42ab43abd231fa3668b81 := K 0x2b9b725369326c259bc199986291501eb5b04d83648c105c53205f037b319ec8508 5 0xe26ff3bc4cb00da192375ce86977e8103590660845603d28a28d61a7d1e160ef198 0x2a035f8c0266510164837350b050e1c630b607ace81c4c6105795d965f5d1d62053 0xd6c69cd89acded389d5bea6b99eb2ed0e47a66dc24d09d4c3c3f77e6d9abf4242b8 (by decide) t301
private theorem t303 : Nat.Prime 0xcd29ee5b8300738ab913cc83aee4b2a8153fa200fe5ed7519a0817c212e587c46c8543b6c2a5048ee59 := E 0 13 0x9607d86a187326404265784871b89c58b47f098f72379224400cfc8bf0b3e93910f6f0bbd5b2b325d3 0x422465be7ddff441b49895ecb0ff2475d6f3b6d174e950257422d2c635c255b049ab7d698d254b0a1e6 0x19662f4b28af04447c40a2c5bd1cda960180aeb20ea4fd6d59c2ad8713923743749327e7d638b377979 (by decide) t302
private theorem t304 : Nat.Prime 0x3575f89554730677c2ef9a46b9005d4785771c875b7e2a04e6f2770ac23edeedbb7ec889e416734028197e376dde725 := K 0x33a02294888be0eb47623a16acc3c0564eb79ad17cc0b9f9b6c8109a72a0bd81632d8d00f4021d9e3c3577153251bc5 1 0x2424bc6ce382fdd0ea684c1f3623933127a1a9b0c906d83508e1a8f283f15d25af7ebee44fc15900e7c4fde5df5d8b8 0x33c398ebb1dcf175e233f36e4eec381eba6d403053fcf206fc841b5b7bf3a638cad15b4fc9d2c584fa1928f4b9f689c 0xc87259b48f6c641d0ed85d2399dde546904217cdf4218b1a37c212265feed421be527139ad95b031f323108af60204 (by decide) t303
private theorem t305 : Nat.Prime 0x55a4f11ed4057446c826e17dd7bbdc2f058900d13cbb95b7124c8488976bfc4db74502b305165072841e1f170d98da9a4bd3 := K 0x29a7d3bdfb4a19292a89ea302489854434b1ba09b802805f7f4c3d18819ddff33de295abdab4afba27cbe31a4337de832048 2 0x54eb537923f30aa19700388c30dda44b217d37a8c5aefb6cceba46180e41fd8453bca954da13854a1e87497fa31c01db4aa1 0x4aa8f1b8cfe4d9cb4027cf5c8b895f3773f601940fb13862a899bd7e2811dbc00b8cc2aeb2238528376dfba8a11cd9c9322b 0x548bdc40e29d6704ef95e6e02808c0980514b45260852b09174fe212a1ef2b4eda2c97c695f772e9a60e1b2e61011715463f (by decide) t304
private theorem t306 : Nat.Prime 0x8b8e1d6a905eded47df00f3c656462aa86de0a0a1eb5e4fd0bc5d3c8180b260a847c9e218373f8e076808871382a00a38d2244abf5d961813 := K 0x7fea42317fe5fd74290c6040de8a8c262e0e68200a4fef02eb398fefba52bfb84bee999e7470ad6dbc6478fec8980876c2234f537408ccc64 2 0x6408f5e129eb46a65aaac54905c3b321c1ba5840fd948a1b2f8a5200634aaeb4c592167f17548529e8900c586e11443a453b95aefd4baf41d 0x3613a944de29aa160ce80cadc44b915af7d0a4a55aa307b95074517711e9e007075a41f2b4499e746aea7dd228b7a57421a8dc6d2037ecb23 0x10bddf56743f232da5b0c2dcbdc75e6f5d84dcf9b3baf2db0b4733d75d128b1c8b61465de7da6ec29193e8f8552804ccd4ec0ef9e4b8fa8e1 (by decide) t305
private theorem t307 : Nat.Prime 0x531cf3887813e82e8373f46f8e20162ad9e2116ec5dca85587650305eaab70ba404d441e38c3116f99ba621f8d315f8014f471b2ca77298373c56a9da0b53 := E 0 3 0x2d6b87f163d70e432f0b05e0bc3c3a0498d805b0b94905d62b1f81a1d155f3a47de34650f4bd076e28e00910e4accfe83032e9ea6ad206f88738aeab1c36e 0x504fd8daf87b41ebf950ebc2b21a93aec72d4011fd21280136674b01e6309410b89e427fa386bbbe30e264e06aa9e3be1f5e3b98cc831fccd4b94290c498 0x1768078fccf2efb6a89050e5bd1dbc0c9e0a1847de80880337dd47805b4bbe37797724adca99ce78b4ce44c5359b5c2c8eb48352d08a55ad2f3bffb84087e (by decide) t306
private theorem t308 : Nat.Prime 4517 := T (by decide)
private theorem t309 : Nat.Prime 5908237 := P1 4517 0 2 [(4517,1)] (by decide) (c2 t308 n2)
private def v310 : ℕ := 0x4d798f2d
private theorem t310 : Nat.Prime v310 := P1 5908237 0 2 [(5908237,1)] (by decide) (c2 t309 n2)
private def v311 : ℕ := 0x9af31e5b
private theorem t311 : Nat.Prime v311 := P1 0x4d798f2d 0 2 [(v310,1)] (by decide) (c2 t310 n2)
private def v312 : ℕ := 0x3a1b2b623
private theorem t312 : Nat.Prime v312 := P1 0x9af31e5b 0 2 [(v311,1)] (by decide) (c2 t311 n2)
private def v313 : ℕ := 0x1057a4339d9
private theorem t313 : Nat.Prime v313 := P1 0x3a1b2b623 0 2 [(v312,1)] (by decide) (c2 t312 n2)
private def v314 : ℕ := 0x368c8996496d29
private theorem t314 : Nat.Prime v314 := P1 0x1057a4339d9 0 2 [(v313,1)] (by decide) (c2 t313 n2)
private theorem t315 : Nat.Prime 0x4b5bd5721e08a6a4f9bb := P1 0x368c8996496d29 0 2 [(v314,1)] (by decide) (c2 t314 n2)
private theorem t316 : Nat.Prime 0x352ea38ee4550f923bbf1ee766b90fda81 := K 0x84fa940714d2babb044c254ce6082381b 1 0xa8c23200c9dc0a3f4c51ee6024d50b4dc 0x2b5101320f1d465810180d169ac0909490 0x1ce23f8da935c0a797ddbbfbbc1fe02bdb (by decide) t315
private theorem t317 : Nat.Prime 0x55f5a2b656acb881ab97551341a1d8d8ee39dab77074e149 := K 0x2e0b401ecebbb77c191c130ad1cbb6be7586363e879e8439 1 0x278e17636671a3c7bad58462f9be973bdaa39aa279eb180a 0x2d476ac5b6f6ad7a2e01c77eec098b672a061418e7ee51ea 0xe2093f1a6349d3a98d212b956b3b23a332766f085c401b1 (by decide) t316
private theorem t318 : Nat.Prime 0x44ba688f721ecc7bc1bb66d473f65bef900093a66804905a65c5f3ef575 := E 2 0 0x1b6f1308556f2832530f5d3dd32257afc07c79defc682757046c8964abc 0x31aa67f65a6f0a909bf0b089aeac79afce065e9cdfa9d75b2b91a3256c5 0x28d3e79e287196e9f8a22b880727c295607afddcd8c6aa994fa7f987441 (by decide) t317
private theorem t319 : Nat.Prime 0x110807ad3fec42594ccdb086ea544ab4392ca2d1561fd4341d810fd027e2cb01b93631a1ed := K 0xaa47c13c95a183dfe7df132c83eb298baa6e3bf5d07a7326367c9e004bbf46ccb8ea6b398 2 0xc1c53a4417d697a3a9f08da98a63af268a7391135ca6b59e0e4d1100df6bc1ee4d4b0398b 0x7088533a77718f3f5acbd2c0eb6360904a3c4c90b94e593617ca48355047f89eb5b5bfc99 0x6065e76934229d4624e88987f914b8910643c674642f35890fdaf9d0d738567a73114f27c (by decide) t318
private theorem t320 : Nat.Prime 0x2eb31369034511e3beb1ee223ab41a34f1da7bd2ac2c339e66fffd65535eabf64ada1b08437346a8b3ca91d := K 0x1fdef7430378e8419d910ae574cdc5c2fa1fdc318136dedbc249622a498029751dd2d4588570c754c4eb2ae 1 0x18ea4a694eb14f5123208f9ddf6da4efe0943e828adfd59e958fbf5d9d026115f99bc544528e72ff79bc5c0 0x216e7621037f8576c102247af8a00af0601df6928716eff3c104c68e11ec92e629fde9ca8f960cb0cdef5de 0x2119a9f62bc6cfe4a4b1606a086b1b10732b670e303e1eb1696102747d40f634ac13f14d1e71f669767d093 (by decide) t319
private theorem t321 : Nat.Prime 0xa4de223b7da78ceaa2c4a9901cbaf894e556ad0652358a69acdf0cda850037888b52f2f27f6f1cf07e842f868e0c690df9 := K 0x667458ce7da83bbc2a9c6a920ba2d53754bc27f7ebb83c044a7dd00e0782233a2f296abbe65315e7aeda7653fa42032416 5 0x2a06d093a689d4f91536c2d419bb56f12b44fdade5a096447fdbae924e81caa9cacdaa82788ea9150a111d1f2fc11d843a 0x201842708bbf97ae8e4e6d30af7abb2cc7a667cb83f81729a310a5634450f158d12cd4be14d40977f0cf39d556c18ac4f9 0x9f9d7ca71218834666db491292ccd88062c54f6f24808b782af2b3e390fba522a1e0ec4825022ec12963e3fe82b9fa10d1 (by decide) t320
private theorem t322 : Nat.Prime 0xcbbde2162372355aa34dd0e443fa3d7765276d6b2a0adec19a2076caefe32682ad877707f2ba10b70ff73425040d74370d81be4178297 := K 0x9b1d967970df4debe151644bcbea895dfead6b26fe8c4d050ad1091f0af2add0361e9ee201ce4d6790ef8365435ffbd6e426749f378be 1 0xabce9d205abf9a3b90d4254d769a8ed38c550752f103ebc29aa21c3080a7041c3fd3e162510901c5d8c1526500e32c2b2b33e37d61288 0x2190ac2e8deb7668490979197e6357819352edb0cf7e6021e0ca2c8737b575c2208a772c65e1f0d86fccad1faf0a5f5e2edcd245a894 0x66b142481d74d4ad4aefc6d021393c794c184dfb3289a0feeac88a22cbd3126587488a3c58d09a28d0b15c7d0bf6f7715e19919a76288 (by decide) t321
private theorem t323 : Nat.Prime 0x57e7ec9dcc64400fd851508a58eb5b4e0abf9c4e7580295e44c98de818c931ef22711123b5809886bf2c76ab9747f514d84cc77328fc2a0f86d37 := K 0x1b46f31df1c2cd76c05d468fbe3bfed1b39069a5a7bf0c2b144b8c1649b7b160845b684fe8b25baf66094277bf67019d8170cd455391190f512a7 1 0x2b53ec1913c1ba02502ef67c9a1df1f7a677b6ec54b4131d4eae12aaefde3527e2581bbada824f850ae1ff3528c025e8c02c0ac7094828ccf157c 0x45077e2468390c4f5694898151e0d11d862788159ef26e4d503557a941b994db00df4faf0b3ef590ec48c77c8d342e74dc6623beee685b1074ac 0x5198c4b7ee63a4927b4b2cddeb497a7d7fab18494f4938fd9537c052c5fe263d1dfb82a1cc585f4613c653f79a4c674a265de71a68c6fcaf22a08 (by decide) t322
private theorem t324 : Nat.Prime 0x2f3d478703c7c88a57e4eae15bb6cab97100d6ca86e3af8944c9709cdfe65b3d4c462a847161172bff4f087f50df1cf8ab6903938fc5848f5fd027de014fb4503 := E 0 7 0x1a6c253d04a69ac5e71ec4c005e841d439e2ca52628a3418831ea771b15686bcbd080e85ccaa14b58ba1f3dbd46acdee7e03d08b769abd1669859e39b43f2c840 0x101d7b409d5fbc8c253beb0e59d2043664928373b1cbba1bba7cc722adb60bf077dbc7cd195d58703fd0ba9980eb66e1c67903599b2a340f3098a608f363cee0c 0x1142a4adc24e0fbd9930d021d75d4e7499e381f0cd30ad8b51e8ae718b8552705cfea1506b7280017e223b565aa3a10d66ea4163ba8746d9c5128a4598c5a9208 (by decide) t323
private theorem t325 : Nat.Prime 664109 := T (by decide)
private theorem t326 : Nat.Prime 1328219 := P1 664109 0 2 [(664109,1)] (by decide) (c2 t325 n2)
private theorem t327 : Nat.Prime 159386281 := P1 1328219 0 2 [(1328219,1)] (by decide) (c2 t326 n2)
private def v328 : ℕ := 0x22258f50ed17
private theorem t328 : Nat.Prime v328 := P1 159386281 0 2 [(159386281,1)] (by decide) (c2 t327 n2)
private theorem t329 : Nat.Prime 0x87788b433f265730f := P1 0x22258f50ed17 0 2 [(v328,1)] (by decide) (c2 t328 n2)
private theorem t330 : Nat.Prime 0x23210bcb0fd34386b69c49e99fc87e95 := K 0x23105c83712950398559faeee3e14b86 2 0x1968cef5403f32ceda1d7cb398fe75d5 0x2190ff6330ec7af9c030495371b99896 0x12cb50af06a956dca550b847fa1dff99 (by decide) t329
private theorem t331 : Nat.Prime 0x2a291cfc78f3bafd712d844fdd2c440c3fe8813c879c3 := K 0x1397c2a2952c879f94176e09902a2dc5bc122e8f70315 1 0x24246ebae0bc29178daec7e8fa8688f8f4208513fb6e2 0x65bed3d6c674c12acc8759f8ef136fc4a934dbcca4d5 0x24e4f5f4133a1af57a22b4e1d78576c0e1cc663215457 (by decide) t330
private theorem t332 : Nat.Prime 0x8ca39723a68b0ed47a61714f07b210b6a61524ba7be1f8b3cc952356239fcf5ab := K 0x74d3be90bf2bb9b1db805a0f886ca2e0ddf10e41835a301e29445a4e53c5c4a0a 2 0x59763db83029a8fce2faf285a46b988737f04fb838f29f9e068c08dbcb72d7866 0x139643fee4dc7a6888fb70c2dcc9fb3b65c331819b74cd5b98b0707252e0587d8 0x5365f090439c35887b2fa7cdb3fe14f320e1a53b000972e4de6badbdc44ec0033 (by decide) t331
private theorem t333 : Nat.Prime 0x11772062db587916addf9778a5e7669f2e4c801f2b84c3ff3d6ef26feb6f0e30381ca125013399c84a9 := K 0xbc77c57ba55e56858b734cf21a61c0811713c3fc21f36ed370b65ffe4de81b5be29007ebd1bdfd2b10 5 0xae8cf469f809d164640416f3e10004d9b5f945f50b179d2874c2b03d732c4f602d4dc7dcf97a5130ce 0xf17d6d303ba99e273663fa386fc80f459d47f009249a06e5deb401d47403595564e68e9b80b3953b2 0xcd1f2713fcf42448c1210ad267f777b270179b7add85902cd59b3524275802e5338f84356418163bec (by decide) t332
private theorem t334 : Nat.Prime 0xefa6b3b76cb108119c2b7b315ca1798c884e8684168d21276e347a9a4498a4aeeed062527a0b71a523341d062751 := K 0xad9ff5243c75cefd15b7030c407f6f9238f4f8f734e8dbf028a8a1f79a2fe50692e556e8296654f26a7bf5ae410d 1 0x473ac4c7c99cf150373fb018ae9c6a37e3c7eb6c84fb29e8cce29346102a5bbba4ade26ba329a6c674677766772c 0x4bf019529631180b469fe13203683c8ef934cb12208cb4083a8af9bbad85018a49a8cc1d73d72c517ad166c3a71a 0x2cbc0c208512060a6fe83a2bf43b4d84d0470cce40867e96f4405a690d05d382dc48321b49c510a235aa159483dc (by decide) t333
private theorem t335 : Nat.Prime 0x40033573af654590870f040f531d5a4c7a9788e4fb708a06e068b7e30773f7f627bea49abaf36724f44a2087114f188cc5e517f := K 0x83ff96b7dad9d7c85da1e7c6c2f746186c3e6ed75071e389d7ea1ea592bfc0e1a35957aca5f6baaa6b20e6a3dd84ca92cdce56 3 0x3e3f82c3bc5cd35a5f4d1e711bec453b184cb21a36636347369eb6e0a3041ba3fda2fdfed08c7294b6c17afb3961a279566d28b 0x1a373539a17c635875d34da6f569b4324ce539123fd2a23bf14719a476b839539af8a77841daf62c5256149f2d2e01ec22466c5 0x30acc038da1eedf6a5a1edf128d9749bc47624b57731534ee3e1ea9143460caab740ad8c931183876eb6084eb2f159b5a3c37c2 (by decide) t334
private theorem t336 : Nat.Prime 0x39cafda7ac6fea536c801e15637fda6f2393e34d999fccb89fdc009a6926a840fb2bf68041872baf4f35e0c18093da74ac0c3d1389df05a089b := K 0x2ed2c4ef027b688c9d3f0949b9d96c0f8d2049298b1e041617459a84157f34cc806db8e6453bcdb4890717cd3e7658c0e3d3bc3cd5f05ae2e2d 1 0x2ec2bec7f48effac5bf01e18614929a10b85fb79d2e09856d7db264d66fe54ff847a21dbbe162eeac6d3fdf9cb4d2ffad76bd0c7fbc76c8e34c 0x2cf4cdea3bc510cd65fa20c2129b81515f866c9d4d9d76e77b40ee2e96a8aa6fa31aefa7cc94be4af913e74b4506ef006e4744e2f66c6bbf1f8 0x30c1b16e6884cea20e3641c1ed452271878327fe9663d72bd42c8c79e9d45a7071e83843b3e74d39ec3cc81028ae54250d06b6d56c5cd69663e (by decide) t335
private theorem t337 : Nat.Prime 0x1bf960d062ec19b074868e5b4dc8a1d28a7c0831d49aea9de09cedd0d5d2b07daf9ff903880807b1cce3343f2ccaef6efdb962df2cfe6e3ccb340aebc674cb1d13ccb := K 0x291ad76672021b4c6c87056c09cdfd740f67e23ec575eb07547e198673a885f226a1eb491b7983783248a05cd41a846465254d5cd4662f0af656eb79cacaf6352cc3 1 0x16ec08b2ef006f028f695fddac8a57763efdb5b5301b96327eb309d20eda9e938cfaf7f4592734edea1aafca2111418a3a15eb69decc30bb71a9de5a2d9138ef5c3c5 0x11d285a95f089e78adc04062d250a59eb01d8ef45e06f8e6ed516749f255c23d6796766622c3a28c76cf528acc7dc0e84379badcad155153bf6bed145ee4719a8a638 0x1b5a58e5cd1e5d4aa474966c8279ca2a48654d6d34f6555989fcb482e240d487a91f970f0b37f8d404a7842648fbc20253d60d8f5aaa1158c6079302bc00a34ad7490 (by decide) t336
private theorem t338 : Nat.Prime 264919 := T (by decide)
private def v339 : ℕ := 0x77ba8fc2b
private theorem t339 : Nat.Prime v339 := P1 264919 0 2 [(264919,1)] (by decide) (c2 t338 n2)
private def v340 : ℕ := 0x59cbebd205
private theorem t340 : Nat.Prime v340 := P1 0x77ba8fc2b 0 2 [(v339,1)] (by decide) (c2 t339 n2)
private def v341 : ℕ := 0x21ac786ec1f
private theorem t341 : Nat.Prime v341 := P1 0x59cbebd205 0 2 [(v340,1)] (by decide) (c2 t340 n2)
private theorem t342 : Nat.Prime 0x30bbfd84a5989abaa1 := P1 0x21ac786ec1f 0 2 [(v341,1)] (by decide) (c2 t341 n2)
private theorem t343 : Nat.Prime 0x16ab6545b180c48908d72fa7c6dcff := K 0xee4708e90e3c5987abb5af65f88ab 13 0xac7ce2b870f1e1ed21c441c7f8c43 0x1317a8e34d8fa4a9bf305cd2abef75 0x14a1056363375615f9d517636850df (by decide) t342
private theorem t344 : Nat.Prime 0xb0bc79bfab1e9b8e74a0b1c07e9821b47796df1fd := K 0x4aaf190a748bc70a89495d0c3a077d3a85f943a51 1 0x1eb194d4ed0d18599adcf976824fedf5c0494722e 0x96458456f680b0d5667b2685dc945b1772b4e662 0xa0a8b8b678b5dc5c4c09ec49950d402c3df56a10 (by decide) t343
private theorem t345 : Nat.Prime 0x1b274515494c5fcb06f7fedb4546e7bacf92df0db4639bb370f8b := K 0x6c8bc2c72f0151977fe9d92b900d543d9f45dbe9811a918dd5c4 1 0xe35ef08aa98320cdd16a05f3ed19cc9534e1846b4e93af399c10 0x1495aab374729d64a7950d4a600e5b9db0ff77e7c514110a36faa 0x134ff2bf7dc4d89b23b0918bc51c117aa7285f3081896d58fa483 (by decide) t344
private theorem t346 : Nat.Prime 0x1831b75e0bf4627f4c682a7c4734da48e5d6f6d01f9a2732285ee7e064023577 := K 0xa88cd652b659912533fc1bff089156005f54e33d833f36f04aa450922c7c879 1 0x170ee2a4b1819ed1c5998c4a610fdfbeaa0699ffe977976f443283730ffb09a3 0x95558cd635fbb0c1008232c6ac97b0fc14a6751d3a8ee313b127d69d5e4c5ac 0xfa731b1a33aad4a2ebce7425fa5cc38f278207e8f284c0063a309cfc47aa0fa (by decide) t345
private theorem t347 : Nat.Prime 0x5c69149f0b2cde1424a1d3f708d4a94cc7d4401b8d30d805de2dba0f882fe17ae88e0fe57 := K 0x124d398a0f041243ade3bd8e69c46f838baa60fb71af8bc1a0116eac33821c1299c73761a 1 0xcff7e8ec75d79285de2ce48cb99c561f2294c7d38d4ffc776fd995a0057c7b67f2d0c48 0x59acddb5c03b35f1638c77f4c17f7867c3fcea949d65a16d2e89374a9a7d0903d076270d5 0x46b6f422dc4dc794c9752caac7d197d94663cc102a2860e068fef7d2a9bc76bae167b6c33 (by decide) t346
private theorem t348 : Nat.Prime 0x7a0da50d69310785e30063c6844961fc36bfcfc7d6ae8d5d6a28749c2f7dcc48c311110534b898325ed75d := K 0x135011e03e7d4421426016782cc86b619e81b0557b4cd7fb6034a83aa682fcd1b5e2129d705a569dd72eb0 1 0x40319a6f53d87ce4e7842b7e8c5b8e4a54ce531b72ef6d93f826e7b57180c89fe68af87a32962a1e0814fc 0x60ae0f7877f014fef1dd0bff501d9cd55f98b106a16dc8aae36b72dfc62ae374db87bd6c8d3ff0ca0763f 0x56f1cdf3e7a2971e0d75b8ff65b5ad4553829d48ffcca098e3056f3b26087b9e0d942c8f8e735558577838 (by decide) t347
private theorem t349 : Nat.Prime 0xfd0b87509afc542c5085b8305c4b852e9744bd245aa90c0e20e09d549a057da5303a72a621e74365f7a88995a280f := K 0x2a518792a0beb0a7cde3858c21190fa02888310e22485f7db0e53d6d5b25d71945700c2ac56d732c613f8055f73b1 5 0x9d1717d89f6d0d39bd5dfc8cd1bc8b48cfac1ac31d65cd0ff69c256dd87f52dff79486f4857b5184ef5f44b6e0aca 0x5e64b0fea1e409796332169520188d66b302f9bc6928021bcfd692f558cc51b52abda8f49e8b0ef79a6e0e17b996a 0xb9805579cd2e2e92de62d9a9416b46de515eccffa2e270c8db17daa0a635aca00f014d3d5982146ba355ce374515f (by decide) t348
private theorem t350 : Nat.Prime 0x2aa980b0f7ee117f1b0cd0e2b7c88667bcc5ce9b898caa2927de5153742d0890cbc27ce5dff9c23776b69cde7616c9a9e1a351 := K 0x2a95af9e2d32d9e2458d414455cf073abd9c853a5688c3d4a26cc2098ee94b008e44331a601d299ee0e1a3af9b25c173feb50d 3 0x2289398866fb02354c1f38680c9f44331e1ee54d6c9654f83793b840df2ec0118f3ced8dc616bae73ce1a1dc094474f6ce3c15 0x47b9f9885665bdcfa7fa62783cef1d9eeb40f4b0ddd06f6db0a1658cca7ca91f65c40b907b4033e9cf7e19505eb22ce58a28b 0x4a95226b34c0921e751026ba2f5f978ae5c714b9685b44fbd30e9200f920e06391aeb13ee743ebc8d84b43244c65c8a884048 (by decide) t349
private theorem t351 : Nat.Prime 0x27f86c39aafbfb02742dad4016cbeb5b0ed1845878dfc781dce80d5f23811db085722e2951187eb44670d751df581f1829bdc6198abc0db1f0472491 := K 0x6230f35b6560e9dffb6e6132f7afec7eba52e291f8f90e8612846c7bad0d65f914677dc9beb5bf5c9e881b23bf6dff52c3aa3b94b8c68e8122a6bf 5 0xbc944df804f986d36113cc09d27a35d3c937efefbbab6c0832dc70050d86fc3be19997d12cbc4e5451d731ad10909c0a67ecc58043595193bc2ab53 0xc1eeaa89dff4054191774042c423b65d71ec5656620f717c1288d6723fad4748237df746a986e77dc2cdc28a6993db7a40fed56a7bbdd43072a94ce 0x146887e775d002d5000cddb752a3af618f0c31831acf59b44d97de3ff4bba6009a53b8ade4225f798d6f216f0769dab5eea19c71b1d36a95fb2420e9 (by decide) t350
private theorem t352 : Nat.Prime 0x10e75ba94b966cb1e91982ab59eb791089e05cafa459303f3046b3900e0494d7a28ca9674b45e22e472f568520a00c58505ef2a79d5f2a3aca45cd8d626678efec4aa92cd := E 2 0 0x943278ad53c945af9d4fc2e55d2471df16c475b2e04f642a06d17416a82e0478a4fbc97612ad3ccb1278aa10e8909bd01954dba577233225d41672b7eab06604bdf9b754 0xe45043a64545ed73ae47fd8905043f34da95fe4bc16f4c3267414a8d6c8d8831a6c235cee03ae0c09e0a8d5ddda95c53fc9f493be08a8abe7f9ac85cf2dab4c89b860c71 0x10c8c1447da40daa80a95191c016dd0aebbe36c9c1ac8c12f5380176b4202f8080b4cb4b3cd23ace5141678df135b9b96264254c135894c0cc41771de08bf00319f378eac (by decide) t351
private theorem t353 : Nat.Prime 50341 := T (by decide)
private theorem t354 : Nat.Prime 10873657 := P1 50341 0 2 [(50341,1)] (by decide) (c2 t353 n2)
private theorem t355 : Nat.Prime 0x31bd5c03f7d9 := P1 10873657 0 2 [(10873657,1)] (by decide) (c2 t354 n2)
private theorem t356 : Nat.Prime 0x372f87abb3c86e48fc1ab := K 0xac8dec664fc6f371f9bc 1 0x32c9645e11a825ff86943 0x2548e2f4d5bc8b8d7b558 0x2c10cfbf8b32ff9d42f6b (by decide) t355
private theorem t357 : Nat.Prime 0x32cd070831f1d0485cea2753c46d7fc39 := K 0x1461e7d50b0d47a8fdea48164d08926ae 31 0x1f63445a729935332812f5012649351b0 0x18409cafd38a57db82acf67fd9018155d 0x2498dbbe54839f855bbffac0cf3d87972 (by decide) t356
private theorem t358 : Nat.Prime 0x66d8164d29148ae6a631e8aab5bc3e3f3633231aa05623 := K 0x4fd6d36cb938212ac5a837ac8839e05ff1c877e5db31c9 2 0x1603dd804429f3e9920afef96780a5519806eeff47242c 0x58d3be0999af3de03bded44e4967cbe3e7b897c2126fce 0x368f0fc5d4530365123863ac3b1e936c8ae3e7b6284b9b (by decide) t357
private theorem t359 : Nat.Prime 0x50d248f5aa3d59a2b78e664ea449d5e6f5b22892556688bd571dec81314b1 := K 0xb3d861761e8f21b1dbd4685c064591f4c1a1df241ae3921f7e399899e564 3 0x2e75e0e59fcec7e0f44a7cc6022dfcf3c189446324737e7b1023eba8b3916 0x20dd544b268e5b1c73511352721de068000fbf31ff0eb08e90bea616f36d9 0x1a19f240ce2b3f07f54da8c7b42ef43c208406ef626f1c8b3fec2385cca83 (by decide) t358
private theorem t360 : Nat.Prime 0x74c3cd2614e3e3b3bd46dcfe619c43af9829cce814470b480a2ee1458b2a955b0caa13b44395 := K 0x5c072a73abcf198d4574334396db70b716b0eb9944d6c65901b74749a5dec71bd75e2c79715d 1 0x3be2f698f4e28f912e229ebdd094c690ed5c5abf8b95721420e5a0fc24f46f9060c07f88116d 0x39ab2d88116d25611290d78114fceae655f70e931cbaa886b3d3c541d4ec88fe9f9354ec33dc 0x452fdba6f51028013c4e247170b1f24bc5ba2b4b0666c90506180f24236d32c4792db9999028 (by decide) t359
private theorem t361 : Nat.Prime 0x126e04213d92d787b5632f50fca54f5e8fa590853b084c9ba0b74c30771c3214eaa99b537093004b64bf := K 0x1b2f06d8d0b12bbec93e3728cdf1dd85b0fe237a4c778a2d06afda73529babf816a760766b73b257011 1 0x10a477b0376a564a4c90d749ad29eea05e541534d55610b1a89d65ca66e82fc299d124c0e8c4bd86f513 0x1504829ec3d0841458927046f57f5410cb53f93a63822b92bb4c76bdadf8ac72c893e9c3d4d07c43081 0x528cf9b16ffcaaae61a8e92e297292e99fdeb4b32265b08b9c57fc73a39b8e2786445fca08db6dd832d (by decide) t360
private theorem t362 : Nat.Prime 0x81d3b870d56381991ef4c07c8416e136a9ee32468acff3936e99849b20df4a9f10b50d30e957a699d0237f73efed1 := K 0x13912d3877cd4a8da6554440d0eddb3d6ca6ff0b92dd645e17940b0165a65bc04a70ac5ab16a9419dea47d1651dd6 5 0xe19d8633a29743e244dbb2335a97890ebe08fd9bff25f4ba7d402db8c7d8c091d7ad1d33c925c341ce77e98893a6 0x7e1a7da8d0ff010ffac8aefc43a27ca738f0dd33e0623831c6059c4e67e627b852d2d102ed0cb0d776e3e57335e6b 0x50e7ef22f7953c26ffb9669eadf94c0d84fe63fa826ea00ae881328955b01be7ae7ad8066ecd3e65cf88a54fe1f77 (by decide) t361
private theorem t363 : Nat.Prime 0xd0ca7230f293890144348629d3de9d4f6c6ecb0acddf00221fa9a904591662b21c74d1d2c9122b367a63e579bf58241ac3b8a1 := K 0xa0a54790a7e64dfa4c3456228387c49e58e201cf479503ff320c0e106330e2c4d8648a945584fe94a04271dd2987cd13a1142b 1 0xc96ed85edd8d637f35ed182b64362ad024db47ade7040a17a05759c4664af58e916e77a9bc50401a14bef3e4245c68bcc8c923 0x45d7d18ad3457896053078aa8d9d7a2a563aaa5ea284d23011403a7265ea76d11254377bcfda575a65aa31983136d4b5bf118c 0xcbd65995acad2e425b13473e214d0f4a89c2be0066ea042e5cd0199b8ac083cf8c7fb5a4ebab68a13cb7950c2a1256f0bedf4d (by decide) t362
private theorem t364 : Nat.Prime 0x708eebbf8ba26e6d8081479a5ecae164eb401460a345dcd77e3e994f2643d87762c8d77874755bbb83838ff2c53e7f9e7d3f0a86520ec3002a61 := K 0x18a073354f39f0673f43eb0bf85850315b4a4532fb0908b41fcd216769c64193cf54e67e6ff1ac9e23f6ae4d3c6ab2b46be4f4c7f2266fc4969f 5 0x3499e4c3de6a033b0095e8cc3bc63257e6956924046160a163e4d7350840796266f327be0c0bc42c19fe88dd84c458c9a3fbf887ff0cf99e24ab 0x40050343f14916845ad6359752eccc5d3837935e045682fba2b05b4b06d6ab0151110d2dd71e91de569565a0986e127f14595dadbbcc65519a9b 0x8b2a812bfc18ad51c696de49c5ef0c950150288f65720b9c937940f2812b9cab30075cbb5eac7cdeaac21bcca5564cca30e7d4581a5f64a75e4 (by decide) t363
private theorem t365 : Nat.Prime 0xb7bbb83d52a735d28736585b9b8f8215d3a1bd70decdac79d22b7b1c795dac1311c0080fce1bc742239c78db636da02eab150661fe78b272a334570a12dcefe350c82e6fb8e5 := E 0 3 0x4fb30e69c0cd83db42da7fae04c7008bd3ad64648c54cfff42f29332bcda70bee3b75d5c89717afad146007c0ff0ff84c3238346216d18de46a6720c99d3967637b9729d80f4 0x9cf2eeda4b0e03fd55a020f853bc5abeeb723b2fe7b6381ca490b4646c2ad668a8ecc9a216b92254c97ee63d152e21f26ae60b521aaf2ed1c3f0935d32d9179d4896113d9742 0x4eb453d52a675f207c417eec21599cd63a362605e6fdd242a64e9d6f1642db1e5060c41ba8eec071a4504b5b03a91bc94d31bcaa8e7f5951d7c2c843bc769852ecd0dbcca798 (by decide) t364
private theorem t366 : Nat.Prime 71 := T (by decide)
private theorem t367 : Nat.Prime 31458113 := P1 195392 0 3 [(71,1),(2,6),(43,1)] (by decide) (c2 t366 (c2 t18 (c2 t45 n2)))
private theorem t368 : Nat.Prime 3041 := T (by decide)
private theorem t369 : Nat.Prime 19438073 := P1 142927 0 2 [(3041,1),(47,1)] (by decide) (c2 t368 (c2 t123 n2))
private theorem t370 : Nat.Prime 0x346ee93301e587fcd := P1 0x22c2477fd0339 0 2 [(31458113,1),(19438073,1)] (by decide) (c2 t367 (c2 t369 n2))
private theorem t371 : Nat.Prime 0x6ea432ceefe1011195e411541f7 := K 0x277605861825bbfb63e7857efa8 3 0x41b8f91acff7589c2dd3fec96d7 0x3e332d72f97ba2020bfe3b8a4b8 0x42119405e706ac7cafa7225c0f7 (by decide) t370
private theorem t372 : Nat.Prime 0x109d1f8b3e0910087cd4095cc530cb32a4a9409b3 := K 0xd0a20d8b1fd22ef258a960eee110d8e2b2dafe6c 1 0xc6b0f00af8f9ad971a444472ad34f78b4b8b51c 0x5cee3a8ce080a964804a61048cd5767e5ff4d9db 0xacc3cff735f0f9fd3b20c4aff5735d3a0e293772 (by decide) t371
private theorem t373 : Nat.Prime 0xbd1c8da285b3a3148787b6f81b4e071031142d106b7aa2236db89921 := K 0x72350d71b728e04471c50365db4d59e01c8124878201cb85c58f7e02 5 0x411b9fd15296ee1d5918422bbf7b697d0cd4585a1ca5ad6e8810dd9e 0x7c1e77904c48eeda7d7339cdbfe16d13162bc3d3d78f1780178e415e 0x70622ea053f61c102758c3e3b58ae0cefbc359ce65574382fb15f28b (by decide) t372
private theorem t374 : Nat.Prime 0x13d9d9f2d79785721429ace74874e12c1fe0f3fdc6b5763cad73f9c1c360ef8cc942c5b91 := K 0xef411425138e7600fbbdfa276c141cf3a385da554713a32d5259896a3226282ed103f91c 5 0x45cf8fcb57e78b67b7e3fcefeebb91aaea813d25f5635ef54d02a543fc13be910e850dd8 0x114afb2cc13469cdba0c96dba190e4063e462fd6c2a7bb04f0222e33da384a02de649936b 0xf801563b56b77f2c55ee7a803f5c440d02d4d2787a46494b809c775ff7a71eefeff10764 (by decide) t373
private theorem t375 : Nat.Prime 0x19d584b44c184cef84f58e834596769d01840723e1dde11ac158620fb61a36fce6441eac2edbe212cca1 := K 0x16ef2f473e54444ccc3d426f50100608c543936662a303eb580d2808b92c2b975eb4a31105071ee6e4ad 5 0x15332173e717f036a28ea9520132393ff380b2c0ea68246c8f5fc6b60bbbcae7344ff94282a765e2e056 0x15da7bcee58756a78c3481be9f3103cdcf0de3fb1a07cd49db04a10f768d6fb893575a4719d4d3b20b35 0x799029d00f51482cb162f46856265b1680c13c0204587cb5abce268f38b6bea543d41ab7e5aa59f5fcd (by decide) t374
private theorem t376 : Nat.Prime 0xa47ca96ffccffea73af038585224bfe40843ec756413cc9cd86ec973197db4db5ca729ce519379715efc7dbacdf734a165 := K 0x234525d4253e10ad96de2d04776a3021ecd02fb55dd158498db8f0cf52d0998e59bb0c7518fa31fe5c3a21f2292b868b66 2 0x89cc26673e7182dc270fd924b6b2fae9709753bdef3a3a7c2244193eaf77d96b30869e9cd60bab3e9b7c5ca54b69e026f7 0x7ef618e416cc6f5498494674369cbb129402e7b53a12252ec7f019dda6ccd726e78d8df0b175f45b55f902e3d3f4345a3e 0x8e923d4c66407e7f701814199b1cfdd4b83f4c98a304c5a616aaa4561cd85c00344c41d0ae8c6637010e5bf27dda2527b5 (by decide) t375
private theorem t377 : Nat.Prime 0x62a6ba654a483c211ccc6f6b3d4b1b907a537a25c05a8b9dd05d5d83525e11d3698cf12fa7140905b6316cf386380307a8eb4b431d49 := K 0x421679294fc4dcea170502dc214aaad8842fb7685bbe07f1a8d4957dceeacbd2b6f9cc426714b3e985c4df892aee0cbcbf9558e5a098 1 0x107b01358ef4a6c8dc816bc6137cc64c2b9fea462322e26b352078dbc5328344c5032ef8e029f2bee2a6ade31bec80c30b2ba745e3e8 0x13dd51eb7f0b112aceeeb3de4251b46fc4363549f0097dcd306f3718a33460edae3714e9eab2660d3bdcafbc530f25a90d2f3c688d42 0x2a6d4c3588bdbbe5e978c142d95467d024627563bc4f756682f8bca25ed27c3b4468648c6e7e4fe67da79793245fbf818451000b37dc (by decide) t376
private theorem t378 : Nat.Prime 0xa0245c546917158243454ad468567e148779a36a0c294b7dfbb04aca31519c02ad68195f1dd3955e0e7570ff6ca918e4f22fe59e540da328b8c87 := K 0x7de5b86e9bd7eab6e0eb537923dd4b37c8e88a63a27743fee771113ee14b48164fc19bc28d2211237ab78678683484b679f7fcc8fda404dce376e 1 0x7a45c5e475edff9c5ba9b4d3d4814ef9979807f93cc29e2f82c570befb7839995cd4418d634989cb03cd0a0624a3f9584dd626ed030778fc9322c 0x6d9c62e9a7619921a39d3922c3b42b9662508fe921671ef907213821884679d7dcaed199e37a4cb48cac7afbfed05ecdd924fdb3b8381db6eb969 0xcea3b51393782d85b2c3727aea51f7b0bab2e9ba28da73cd44faffeea6b4d6ec69226fb07d9d354534632792ebc0e3efa51ad4c75ae550436ce7 (by decide) t377
private theorem t379 : Nat.Prime 0x33587aad5bc7f626cb85bbb988339a2ee27e8e1dd4c2c7005f19bc6a470c0e18447772221aa2506dbc2a435abb433c276467d0858e1fedd214d0c962b9a0bc5 := K 0x17e023d709a61cab0a3b9ee4c0bc9ecf3ee8fd0a93570bc0e6a5bdd20949d974b4656343f77e4a5f9327387ccfbefdc7c5280b8fc8d8b111a931805bc2e292f 2 0x2c2905a87c39a0153d671aff688300d9d5431fe5487d26cd533c6216f5440a695a4eaef9d87095e662ebc277977e98c780a0cd874747bc336442440ed1d845d 0x3fd5ecbcba66dcc1cd1b90f7c9c804c1baff67f20f635141e3f5c3db5c842d0ec96c26f27fa676e3f5247165142040bfcc3f18411ae1e9b59470374f4cb13e 0x2d48c8dcc1b315f97da90e112e950d7ccdec015e6944276e99cd25901cbf0bda18a57cfa7dade9c7ee867ccce966a193d89cda83c624921329202df8531e9fe (by decide) t378
private theorem t380 : Nat.Prime 0x8b6ae8484034b33e34eb83c1db25400491eb4da0a2806eed1c335055d633cd2f244b07de0634620db6c79e50f10d5239097f5f2ce1b913e02ec91a3fbbda37e32bef36046e8109a7 := K 0x51b539532cb75f6f07549c88cc7521cb40892f12def542cc03957f14bd8fb19185ac4138e484058c2aa5ffd2be73c1ad5951b76d8b6e37287ece74dc141d3dafe9dcbf3262f5fd5d 3 0x88e5aa035b590e3f6fce40853c4f3a2691ddc8c42045dba156a59a5df0b17e02abdf17a4a8d4df9053b7dd807bf00b6a816e671f9d07f5e766be15eb64843984a272cc0be57a7e41 0x75e88320ecc5ece3a08800258bd10a58db9e5be7e6798ab629a221ac34f908b0622d21d4ec29f444c4e092774cdc9bc5e68b29a5a1f70ae85b13b5c59c9397d772ce71a688f9bb3f 0x2c409010089d9dc9872a4fe8b849cf6467cbc0bf747d2049c7a9b6a9d922890519aa3505a78e3a00112175222145211df47d036c87cbdc36e0e4275ea5822d43865d303de53527fa (by decide) t379
private theorem t381 : Nat.Prime 1693 := T (by decide)
private theorem t382 : Nat.Prime 3 := T (by decide)
private theorem t383 : Nat.Prime 17278759 := P1 1234197 0 3 [(1693,1),(3,6)] (by decide) (c2 t381 (c2 t382 n2))
private theorem t384 : Nat.Prime 207345109 := P1 17278759 0 2 [(17278759,1)] (by decide) (c2 t383 n2)
private def v385 : ℕ := 0x3fa0cee69f
private theorem t385 : Nat.Prime v385 := P1 207345109 0 2 [(207345109,1)] (by decide) (c2 t384 n2)
private theorem t386 : Nat.Prime 0x1198bd7dc76313985c5 := P1 0x3fa0cee69f 0 2 [(v385,1)] (by decide) (c2 t385 n2)
private theorem t387 : Nat.Prime 0x1b96e27b70e2f9de1e76ffbb87a02f := K 0x3b9a8854e0b986f2a999a26f78d68 1 0x3a68896a489cfbc629934f13d90fa 0x161864d4dfb4e4d80b9305b0c23454 0xf865bdc45499bf4a087e582c7d6f2 (by decide) t386
private theorem t388 : Nat.Prime 0x5d5d04d683f90a83ccd777fb84a9fd1d569af94c9bfb := K 0x4006782a1f24e3af1fc7f2658735f086351f4300c859 1 0x5d48376d6300034f42a5edf46386f4d8c14e38e2824b 0x28ab9065fad8be30e43eaa30f78027a9de90284c37e2 0x3aff5d1ee76ba399c7e6a37e8a09bd4b88fa516b25c0 (by decide) t387
private theorem t389 : Nat.Prime 0x47f9f696a5aee209ac68660bd7c3c27b51cebf7d15ecc8d916024d7ab53f9d := K 0x319c1b3959ec7adea7af82d8053091937c88a7dbcb8b5e7380f2d04a55c81d 2 0x3cfea3c6f0c445238f1d3266a0a464888a9a677629938dd3ab1861eda476d7 0x35795581451ed2498ddc6c2d0bd83da2fce858b450e27a12c0783497f1ec95 0x4314d68ef68560ef4a2800522bb8a6dee5d2f9f99b0574e626c700e482de56 (by decide) t388
private theorem t390 : Nat.Prime 0x2a7087822385d30833a9f0f5eb5aecc0d9dd5d3b8548b19b1b3bd72ef9e908d2052970e089 := K 0x81b966e0622b60a273c306aac1d3bb966a6306b4aa84cb1105066de8216205b43a0b7378f 1 0x688b006a335df69de201b7850c6007bd9dd151e601fecf660b5caedaa141ae1d66c1d9a57 0x1843b2745453693bed42f199d054adbf57ef69a3734574e5ff1baab07c1b6640d5faf16c40 0x81a76a45fe0486c4308bd158d73219076a56c1e90470723b4f5faa4a33963bf1c79852e2e (by decide) t389
private theorem t391 : Nat.Prime 0x5d536bff1f3e3000d72b811a4165afdac686d3507b77c0cfc11d1dfb3ed98911cda3aebf2c0b2aecd67931b7 := K 0x1d1b83fdbae5fc02421c8a132ada59c77a4cfb8b60e4f9c40a53ef66d03bdce71cb4cc35a2f20467cf1e5060 1 0x3e888daab0cc6930838e5d345e471d831d5e7c32107757e13e8afb0a97cfceb31c73b2ccc4d64171f53c1d61 0x40afe08f1fa06dc54c9f09ce636b17e9f25347c128482e5108751dba84840ec06502c464a7c4b95f48f5c71a 0xc9caa227380af4eaa8434ac08fc624d99c87f1ef978880a709eedd634c8222db957d23579af3edff626f761 (by decide) t390
private theorem t392 : Nat.Prime 0x13825b166d7f3d70e603b3c57904e81fa299da3416e67562c20b7514a8175899bb209c45533d1ae6f6af3bb01f80fb29a9f := K 0xd273c79ca1164b613ae43fc65547bc7408a2f3644f017f0ee373cc5e6725d0ef8af1f0a5233a3cf8f75f051b4c0af4c647 3 0x13301288fb1d8cae8759941eb844d3c464846c65762451a616c05128087671c69d4e618d59d153161e336a9150d59bee60 0xe1b2367e1f5f8ee2b76ad8cfd6c014f4f7fd9a0702a46f9cc24a682fb68c4af32fb7851f3726f9f983d2616e18e1c35098 0xe30c7d5c251af9a0b5c64ab950add0a8243a77567f4201f62340804708825913a0563f5d58ac2f655fa2bbc788d2f264b0 (by decide) t391
private theorem t393 : Nat.Prime 0x5641eeedb42dcb2d0e37a03ac918bc01571040f4aee31831c66bcbc7b2ded1d4b9fb7b64c78d158e10798333c0b611a8d5b23ea9e9 := K 0x457a5eb956777df7158d5362500af36790de41a72c66408f52ab839765fbb0b4888bac3e4452144b6797b92ebd204cf39081de3362 5 0x416d2503ad365b2cf8d003c5556307694bc27f83064d0ea36fc4e97a014766598088cd08e0e5622e5846061e1a878dcf6eed964d43 0x2da27ef11bc71d466866e1df8321c3d2055acb32b2c13a54913aaee8c69361c1b493ccb1a9de832131bcbef3430e8970af49ccd9dc 0x2d7b035609809a229be107697fcf23038467b05b2aac377e9b6fa71b14f7013c1fcc31af9e02b592101c5df57ee4b6d20e8b28b9cd (by decide) t392
private theorem t394 : Nat.Prime 0x4176575766da6d6e5c1f0381c2dc6b870e7d3c3e220c4a97ef5020b672ab85fd3f48a53e6fac70a0ae4f20a1aa758db0d232ff257d1e3cb6d9fd81b := K 0x2c39bca424d82d4fc1b2f52658b960aa78a8adee044d4b065f8c63b06b7371d5351dc33ca81635bb20fe60d96d6ec150c7710d06ec9a0649f3ffb07 1 0x33c2023912ec382d81cdd48dca17c227c236cf75524dc4b445c9f3ed8fc45c5c49a662e891987325217abdc9f3540d0d15116cd67907263449157ee 0x1763e657bb1a3cd4cf5bb9d47ce364e3995f0f0e772899c4826fc91070c64fd0686a11e82cda5385fff6421ef53d80576980de957640196a93b20a4 0x183d09853ec3103509499d12c62b352232d89299817ae9621bd07ffb6b14eb180cf59f59d801e8b5f1a977586a87d373db08e356739be574b59998d (by decide) t393
private theorem t395 : Nat.Prime 0x11ec60157eda3d519406eadc5489774d1e8a28e4d79b54841805b42b3e0730895e68c680e2935aff2ecf00932bbf7eb1d23f5debcb7a142f1747e9bb965dbe942a5 := K 0x10acec0a4bd81b8ecc19591b657a541d5c15f038f0ec0f45e1d04606504fa344df309e7c18e9fa5ccde45dde65037eba272a33bd84c398467d627f94c7709cbe53c 1 0xdaf992a64bb524f9dbf54b8f77484123bf18bc9be3f5dcf5125e9764921fe82437b3825ddda3933c90166c1ee2a40cab167e02d2bc3d76200d2587dcd4fb21857e 0xe2169efff5df3d6477c427d8d77b214dc5f78b050c0abb78161baa9c91a5b07b98562bc44681720c3dbb82b2f1d9ca62c7ef51fb2a763c99bad2f54edf9d0be227 0xf8389a62efa273570a40dc04a5e883face1a09c7282d7b235bedc84782054b741d34835e4874a771cc3c89c712be9652261277dd5489adb77639f67ff4437e9b2f (by decide) t394
private theorem t396 : Nat.Prime 0x6d9eb1dcf703afc2f44a019bc757bce2d7df5c0c42652db7ccc154b54da8c0df85f04292912ee5ecba6bda39b258325b3ab8b70c6106ae61afa93cf486aae71b4d46589fe206c7147579 := K 0x21d54ba3e4ff43abfa727a4225c9d1864e8b0feb759bf1f69ab9743e5fe4308f4f24f0b13d8f18cfc7308bd3292652e9fd79b7c5a48ff1abbc7fa11e08ba4c807c49bea55723d1ddd813 1 0x4183641ca876ea1ca2e0efbc0c9f1571688f9a830899b53b5b466044c61d99a93c4a1d773135b183d0e5c09253184bcdc26eea6e053701638e02de8e2e8dfb41a1a1d53df36c0e01ac75 0x2594e2529b6451451b488611a729056569cc879e08a9ae69562d8fddfbe883390f4db9ae4f158dcb9bc8aec5a3d5be06a44fd29d1adb95837aa69fbdf682eea446ca0575c5b5a34b45d4 0x3d1c41e2be3f8f583d1c03cc20468fd4f0000f4533dc7097ed56d2a6531f8c15b3d8b2f5d44f8f8d9f56863073d977db6cff693bc0147b340f6d2b9e3a9f37b5ab3bd339593c635fbd95 (by decide) t395
private theorem t397 : Nat.Prime 481619 := T (by decide)
private theorem t398 : Nat.Prime 95441 := T (by decide)
private theorem t399 : Nat.Prime 0x3fae56c4c249d := P1 0xab3cc88c3 0 2 [(481619,1),(95441,1)] (by decide) (c2 t397 (c2 t398 n2))
private theorem t400 : Nat.Prime 0x2119b4fbae40e4605fcf7ab25 := E 3 0 0x108af6023137d276ccb5cf16c 0x105d7857e5f1a02d7d59f0384 0x1ed91ff2fa7851d3387bf316a (by decide) t399
private theorem t401 : Nat.Prime 0xeb82a2409402a8dc6c377f3887659c703f01ad := K 0x4c4e4345d78b9bb3e9ad1b215048aa0a22ec1a 2 0x9e9cc0efb0ddc4f24556f2de769d1c4a294945 0xc074c4e11b9cf3d169aa3f8abaf9d1fbb583f5 0xb9f0dc7e92741b69c5da207d5cba1a24b63bc4 (by decide) t400
private theorem t402 : Nat.Prime 0xc8b6b6d8255dc27dd1bc8f054e081a32862daac46211e303c6dae3 := K 0x79d0807791ec68f8619aa69074fb401f1df7eac97b951627cfe4a4 2 0x655eb46a3bea437fb3d6bc9164dcc033f240fc9804e1c43a03d5fd 0x5f0872b468bbb2a4ecd087750275f0f3e6614bffd6e03aace5dc50 0x9cad9ddadfd93cba3023f29cc5b66cd7c6c27f2fa30c4eaa94565c (by decide) t401
private theorem t403 : Nat.Prime 0xc0d0c0192569479c2002be60e3476160e656f9b24d5c51c86775fe792439bca5 := K 0x4d4628afec165328bea793af01d3d916062a3d181bb6c3d9bd44c44b3a186cf2 1 0x640833421de5c56cf4ca9ce2980f35b5246ef6b5a1c3aadab14f18634a1ace6 0x81d1fdcdec740064901532761e3d77f74747d5f7dc7f6a8c1aacd7c06ef7474b 0x30d987e7b08a1d000a303e37ea85850603e723919f8f30d5ef781b245984670e (by decide) t402
private theorem t404 : Nat.Prime 0x45a9ccaa3a71c38bb3992224799efc86a8c448969c3350e2b8fc4eb5a0b65dc8cc508d99a45c8dcb := K 0x31b175c00cd11a25c877cf8d78b56b63051fdbe3350e2cf03de3f55112c274f449ed8fc976ba0804 1 0x2969f6d7397637aaf32bd827bb06445d7c260d3157039319786f88861e3fb58451c19587715b703e 0x190f02d47e0e973113bc8225d52e3e13a2036a90091654e4368b72b6c5a528cfcb5d84f4a321004d 0x569ca9dbc8735c82c43856d651209d985221659e6e544866da82008835e3783037934da6d7790d2 (by decide) t403
private theorem t405 : Nat.Prime 0x10678636aaea55c48d73da43e4527a4bfb4f6c17ea2ef5c297fe7cfc1e9cf19a6d555d34f08f46179aee87977 := E 0 1 0xeaa8cd24dcb908070cd5eefbca19efb54fef873d19e0ebf2af476fadbf60d16959ab287578ed3e7aca682667 0xe41641c5e4915654daf6d9287c79ef56dbd8cfaf256fa315cf20c02078276c2f8032676e8c2274293655f9f6 0xa29ae09e55376861e687874a30385d85073a269dc4031cf3157b5aeca068c684c4508485323bec53565bb7e6 (by decide) t404
private theorem t406 : Nat.Prime 0x1d68dde54869ec6fafbd35d62b1d5ba487f7a7b25b8bf73022f42a9fce1f93fdec3cbf507864517014bebcf49c57153039bd1e1 := K 0xaad17af67f0ff7baf08e666dffec52d719f4d477cf8cf96a4263ea899e2337c654a0e92e03b94316c1b6a636d69d1360737751 1 0xcd1d5d1316481a5fd265e1248aa2339a1df478813ecd193dd3bf3a460e7751e0aa75ba60799a49992ff89b3f6b922586f61dea 0x1202438b830a65c78e98bd5d5a2262f8f6f844278643bcd93689d48b13b10cd8fabcb0f7e9f69f0e8692d80a498136d1b128448 0xe00e6339447ef4b62b606833a81641115e9789620470e5a19ca392480282f745b7a1b0f6e07ed6f5073c7ab03aee259233446a (by decide) t405
private theorem t407 : Nat.Prime 0x99df43f7c8e25f82fc039eb8d05b04fd61c8d40dcf0f591bc3dcdc128422abd5457518343e4628dbe5b5058070c2588f467c73272afabdd57 := K 0x86f35db358a0207545c31d2a163055043d360fe1b552921fba459ddd2fcde2404047f55fb6df6ec06590622cbeda782ef491fa1471f623415 1 0x64730a2b9825e3012d827f08b018495aacde9e300e75bf550620f8b766bbdbdfa6787ab46c3ad76f738bd326784fb53f1d24fd4d4ebc9089b 0x5734a406d09c18a25db1e80f6aaace408ddaab14efbfa5c9a3fea688172b15c5ea03929dcde7cf02380f0a4f25a3bb7e217dfea7582853ea 0x8175e29b2c10e9e9b59be21edcdbd52c73f87b779c6a39c96f376a47e266d1866c5a8d35734951a1be64f9e2755a63a433cfa85597a37f5a6 (by decide) t406
private theorem t408 : Nat.Prime 0x1ff8ae3f0661b567960f0de769dfd07f628c7c595063bc84fa5458a35eee3bb4e232cf5f3a6166bf45dae9dad1b6c8916486ce5b1ef2a9cf9b95db72b70e449c73f := K 0xa423e5a8542e440e5c1d914eeb36dd945c351ad3b6a3dce352966302817066abdb86ce558881ad7dcf0c89c397676296c5333a97dcc87b5bace5f5b48859a93dcc 1 0xb9afa23c7a30196e0a361f7c9f58e4681546d7456a01af164960810a9ea0bb1ea6faae72b665e9f275ee48aea221e12a4c8bee7f05bda002a19bebb1e7fa1bb137 0x3c7dc2733cdb6d4478719c96e4789e39fbfde56c5037d8eeeb5ae3568b40f7c767d8834a420bc24672f583fe3ebb3918cb2c45a9bd1e9075de8ddc45e8851ce12b 0x18fa70e12979ae5fef58ac0874d32efd0d003ee42f5993b4f865fb62efcdc024b26745e0b78555f7a96b56d1d228117e3527c65f2c71182433cf507d3e77bd4a43d (by decide) t407
private theorem t409 : Nat.Prime 0x57b76140d924522f56ec0c037fe5e3e3e04ef9aecb4ce83237f69f6147914dbd9c33fdb539ee6ff98a37f751f50674e3621ff87106cf919fa8c8c30786965707a7b88f4087a3fe6308e2fc69 := K 0x399146cd72d7685e3a93cb9579cdbd7250b76c127c5ba568e9c75a6eadff323e45506da9bd617647d580ba60c907b829e46f4094ffd170dcbebc4d42170d82bbf743fe9e6d1bcbd90bb3f06 1 0x169c5ac5f2fb28329d3772fd34cc6173b1a792dfd5f1f32e03b0eff78d4009884e67ae81574802669889e274b6fcd7d7fef953ac1b920376bbca6a4cfdcf0c2e2624bd6c4a45d9f9f4ee7ae2 0x28469df5dd2e87ee8bca8b8e62d9ea5873fe2c21c429d0ea85c83bba4d75a193a483edda6116b9adcaff34701e6a79ffd7bbf2af41c2deef88cf057895d289c1a0703c9cb3a69f05fc531675 0x1ea1a158d1575a258fbad2d153b018043be3e3f17e49ae10576cbe006704f2150aaab98a5254fbc6e25ca48e9af1a022a54b09c2710967ff425e2701b32f781e6348521ed28a70e8dfe0ffd0 (by decide) t408

/-! ## Section 4: Final Assembly -/

private theorem h1_proof : OMA.R_oeis_a248714_R1.H1 := by
  intro n hn1 hn
  interval_cases n
  · exact gap_witness_ok 1 3 (by omega) (by omega) (by omega) (by decide) (by decide) t0
  · exact gap_witness_ok 2 5 (by omega) (by omega) (by omega) (by decide) (by decide) t1
  · exact gap_witness_ok 3 7 (by omega) (by omega) (by omega) (by decide) (by decide) t2
  · exact gap_witness_ok 4 11 (by omega) (by omega) (by omega) (by decide) (by decide) t3
  · exact gap_witness_ok 5 17 (by omega) (by omega) (by omega) (by decide) (by decide) t6
  · exact gap_witness_ok 6 29 (by omega) (by omega) (by omega) (by decide) (by decide) t8
  · exact gap_witness_ok 7 23 (by omega) (by omega) (by omega) (by decide) (by decide) t11
  · exact gap_witness_ok 8 41 (by omega) (by omega) (by omega) (by decide) (by decide) t16
  · exact gap_witness_ok 9 29 (by omega) (by omega) (by omega) (by decide) (by decide) t20
  · exact gap_witness_ok 10 37 (by omega) (by omega) (by omega) (by decide) (by decide) t25
  · exact gap_witness_ok 11 89 (by omega) (by omega) (by omega) (by decide) (by decide) t30
  · exact gap_witness_ok 12 131 (by omega) (by omega) (by omega) (by decide) (by decide) t36
  · exact gap_witness_ok 13 139 (by omega) (by omega) (by omega) (by decide) (by decide) t40
  · exact gap_witness_ok 14 401 (by omega) (by omega) (by omega) (by decide) (by decide) t48
  · exact gap_witness_ok 15 1741 (by omega) (by omega) (by omega) (by decide) (by decide) t53
  · exact gap_witness_ok 16 1867 (by omega) (by omega) (by omega) (by decide) (by decide) t59
  · exact gap_witness_ok 17 701 (by omega) (by omega) (by omega) (by decide) (by decide) t64
  · exact gap_witness_ok 18 241 (by omega) (by omega) (by omega) (by decide) (by decide) t70
  · exact gap_witness_ok 19 829 (by omega) (by omega) (by omega) (by decide) (by decide) t77
  · exact gap_witness_ok 20 1663 (by omega) (by omega) (by omega) (by decide) (by decide) t85
  · exact gap_witness_ok 21 907 (by omega) (by omega) (by omega) (by decide) (by decide) t92
  · exact gap_witness_ok 22 691 (by omega) (by omega) (by omega) (by decide) (by decide) t99
  · exact gap_witness_ok 23 2029 (by omega) (by omega) (by omega) (by decide) (by decide) t107
  · exact gap_witness_ok 24 2341 (by omega) (by omega) (by omega) (by decide) (by decide) t114
  · exact gap_witness_ok 25 821 (by omega) (by omega) (by omega) (by decide) (by decide) t122
  · exact gap_witness_ok 26 1163 (by omega) (by omega) (by omega) (by decide) (by decide) t131
  · exact gap_witness_ok 27 661 (by omega) (by omega) (by omega) (by decide) (by decide) t138
  · exact gap_witness_ok 28 3271 (by omega) (by omega) (by omega) (by decide) (by decide) t146
  · exact gap_witness_ok 29 1181 (by omega) (by omega) (by omega) (by decide) (by decide) t153
  · exact gap_witness_ok 30 1867 (by omega) (by omega) (by omega) (by decide) (by decide) t164
  · exact gap_witness_ok 31 863 (by omega) (by omega) (by omega) (by decide) (by decide) t172
  · exact gap_witness_ok 32 2083 (by omega) (by omega) (by omega) (by decide) (by decide) t182
  · exact gap_witness_ok 33 6577 (by omega) (by omega) (by omega) (by decide) (by decide) t194
  · exact gap_witness_ok 34 4549 (by omega) (by omega) (by omega) (by decide) (by decide) t205
  · exact gap_witness_ok 35 1301 (by omega) (by omega) (by omega) (by decide) (by decide) t215
  · exact gap_witness_ok 36 1181 (by omega) (by omega) (by omega) (by decide) (by decide) t224
  · exact gap_witness_ok 37 1753 (by omega) (by omega) (by omega) (by decide) (by decide) t235
  · exact gap_witness_ok 38 5563 (by omega) (by omega) (by omega) (by decide) (by decide) t245
  · exact gap_witness_ok 39 2389 (by omega) (by omega) (by omega) (by decide) (by decide) t255
  · exact gap_witness_ok 40 3229 (by omega) (by omega) (by omega) (by decide) (by decide) t269
  · exact gap_witness_ok 41 6337 (by omega) (by omega) (by omega) (by decide) (by decide) t281
  · exact gap_witness_ok 42 3931 (by omega) (by omega) (by omega) (by decide) (by decide) t293
  · exact gap_witness_ok 43 1039 (by omega) (by omega) (by omega) (by decide) (by decide) t307
  · exact gap_witness_ok 44 6079 (by omega) (by omega) (by omega) (by decide) (by decide) t324
  · exact gap_witness_ok 45 4903 (by omega) (by omega) (by omega) (by decide) (by decide) t337
  · exact gap_witness_ok 46 8297 (by omega) (by omega) (by omega) (by decide) (by decide) t352
  · exact gap_witness_ok 47 2017 (by omega) (by omega) (by omega) (by decide) (by decide) t365
  · exact gap_witness_ok 48 4003 (by omega) (by omega) (by omega) (by decide) (by decide) t380
  · exact gap_witness_ok 49 1621 (by omega) (by omega) (by omega) (by decide) (by decide) t396
  · exact gap_witness_ok 50 5861 (by omega) (by omega) (by omega) (by decide) (by decide) t409

end OMA.P_oeis_a248714_R1_H1

theorem OMA.solution : OMA.R_oeis_a248714_R1.H1 :=
  OMA.P_oeis_a248714_R1_H1.h1_proof
