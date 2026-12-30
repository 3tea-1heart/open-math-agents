import OMAReductions.R_opg_olsons_conjecture_R1_H2_R1_H1_R1

-- Step opg-olsons-conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction opg-olsons-conjecture.R1.H2.R1.H1.R1
-- Credit: @bdolan02

/-!
# Proof of `opg-olsons-conjecture.R1.H2.R1.H1.R1.H1` (Olson's conjecture for non-abelian groups of order 6)

Credits: J. E. Olson (ordered Erdős–Ginzburg–Ziv conjecture for finite groups), `@ishaanzee`
(statement `statements/opg-olsons-conjecture.lean`), `@zxcipo753` (reduction
`reductions/opg-olsons-conjecture.R1.H2.R1.H1.R1.lean`).

Proof outline:
1. Classify every non-abelian finite group `G` of order `6` as isomorphic to the concrete model
   `(Fin 6, s3Mul)` of `S₃` via Cauchy's theorem (`exists_prime_orderOf_dvd_card`) for primes `3`
   and `2` (`exists_s3_equiv`).
2. Verify unconditionally that every sequence `a : Fin 11 → Fin 6` has a strictly increasing
   6-term subsequence with ordered `s3Mul`-product `0` (`olson_s3`), using a sound monotone
   `Aut(S₃)`-invariant dynamic-programming antichain certificate of 251 states across layers
   `t = 0..10` (`[1, 3, 9, 22, 47, 79, 59, 20, 7, 3, 1]`), where layer `10` consists of the
   single full length-5 mask `⟨M0, M0, M0, M0, M63⟩`.
-/

namespace OMA.P_opg_olsons_conjecture_R1_H2_R1_H1_R1_H1

/-- Concrete multiplication on `S₃ ≃ Fin 6`: `b * 3 + a` represents `r^a * s^b`. -/
private def s3Mul (x y : Fin 6) : Fin 6 :=
  let a1 := x.val % 3; let b1 := x.val / 3
  let a2 := y.val % 3; let b2 := y.val / 3
  let a := if b1 = 0 then (a1 + a2) % 3 else (a1 + 3 - a2) % 3
  let b := (b1 + b2) % 2
  ⟨b * 3 + a, by dsimp only [a, b, a1, b1, a2, b2]; split_ifs <;> omega⟩

/-- The 6 automorphisms of `S₃` indexed by `k : Fin 6`: `(a, b) ↦ ((c*a + d*b) % 3, b)`. -/
private def s3Aut (k x : Fin 6) : Fin 6 :=
  let c := k.val / 3 + 1; let d := k.val % 3
  let a := x.val % 3; let b := x.val / 3
  ⟨b * 3 + (c * a + d * b) % 3, by omega⟩

private lemma s3Mul_zero_left (x : Fin 6) : s3Mul 0 x = x := by decide +revert
private lemma s3Aut_mul (k x y : Fin 6) :
    s3Aut k (s3Mul x y) = s3Mul (s3Aut k x) (s3Aut k y) := by decide +revert
private lemma s3Aut_zero (k : Fin 6) : s3Aut k 0 = 0 := by decide +revert
private lemma s3Aut_inv (k : Fin 6) : ∃ k' : Fin 6, ∀ x : Fin 6, s3Aut k' (s3Aut k x) = x := by
  decide +revert
private lemma s3Aut_comp (k1 k2 : Fin 6) :
    ∃ k3 : Fin 6, ∀ x : Fin 6, s3Aut k3 x = s3Aut k1 (s3Aut k2 x) := by decide +revert

/-- Classification: every non-abelian finite group of order 6 is isomorphic to `(Fin 6, s3Mul)`. -/
private theorem exists_s3_equiv (G : Type) [Group G] [Fintype G]
    (hcard : Fintype.card G = 6) (hnc : ¬ ∀ x y : G, x * y = y * x) :
    ∃ e : Fin 6 ≃ G, e 0 = 1 ∧ ∀ x y : Fin 6, e (s3Mul x y) = e x * e y := by
  have h3dvd : 3 ∣ Fintype.card G := by omega
  have h2dvd : 2 ∣ Fintype.card G := by omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  have hr3 : r ^ 3 = 1 := by rw [← hr, pow_orderOf_eq_one]
  have hs2 : s ^ 2 = 1 := by rw [← hs, pow_orderOf_eq_one]
  have hr1 : r ≠ 1 := by intro h; rw [h, orderOf_one] at hr; omega
  have hs1 : s ≠ 1 := by intro h; rw [h, orderOf_one] at hs; omega
  have hr2 : r ^ 2 ≠ 1 := by
    intro h
    have hdvd : orderOf r ∣ 2 := orderOf_dvd_of_pow_eq_one h
    rw [hr] at hdvd; omega
  have hs_not_r : s ≠ r := by intro h; rw [h] at hs; omega
  have hs_not_r2 : s ≠ r ^ 2 := by
    intro h
    have hpow : (r ^ 2) ^ 2 = 1 := by rw [← h, hs2]
    have hpow' : r ^ 4 = 1 := by simpa [← pow_mul] using hpow
    have h1 : r = 1 := by
      calc r = r ^ 3 * r := by rw [hr3, one_mul]
        _ = r ^ 4 := (pow_succ r 3).symm
        _ = 1 := hpow'
    exact hr1 h1
  let φ : Fin 6 → G := fun x => r ^ (x.val % 3) * s ^ (x.val / 3)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    dsimp only [φ] at hxy
    have hx : x.val < 6 := x.isLt
    have hy : y.val < 6 := y.isLt
    have hpow_eq : ∀ a c : ℕ, a < 3 → c < 3 → r ^ a = r ^ c → a = c := by
      intro a c ha hc heq
      interval_cases a <;> interval_cases c
      · rfl
      · simp only [pow_zero, pow_one] at heq; exact (hr1 heq.symm).elim
      · simp only [pow_zero] at heq; exact (hr2 heq.symm).elim
      · simp only [pow_zero, pow_one] at heq; exact (hr1 heq).elim
      · rfl
      · have : r = 1 := mul_left_cancel (a := r) (by simpa [sq] using heq.symm)
        exact (hr1 this).elim
      · simp only [pow_zero] at heq; exact (hr2 heq).elim
      · have : r = 1 := mul_left_cancel (a := r) (by simpa [sq] using heq)
        exact (hr1 this).elim
      · rfl
    have hneq_s : ∀ a c : ℕ, a < 3 → c < 3 → r ^ a ≠ r ^ c * s := by
      intro a c ha hc heq
      have hs_eq : s = r ^ ((3 - c + a) % 3) := by
        have hrc : r ^ (3 - c) * r ^ c = 1 := by
          rw [← pow_add, show 3 - c + c = 3 by omega, hr3]
        have hs1' : s = r ^ (3 - c) * r ^ a := by
          calc s = 1 * s := (one_mul s).symm
            _ = (r ^ (3 - c) * r ^ c) * s := by rw [hrc]
            _ = r ^ (3 - c) * (r ^ c * s) := by rw [mul_assoc]
            _ = r ^ (3 - c) * r ^ a := by rw [heq.symm]
        rw [hs1', ← pow_add]
        conv_lhs => rw [← Nat.div_add_mod (3 - c + a) 3]
        rw [pow_add, pow_mul, hr3, one_pow, one_mul]
      have hlt : (3 - c + a) % 3 < 3 := Nat.mod_lt _ (by decide)
      generalize (3 - c + a) % 3 = k at hs_eq hlt
      interval_cases k
      · simp only [pow_zero] at hs_eq; exact hs1 hs_eq
      · simp only [pow_one] at hs_eq; exact hs_not_r hs_eq
      · exact hs_not_r2 hs_eq
    have hdiv : x.val / 3 = y.val / 3 := by
      have hx2 : x.val / 3 = 0 ∨ x.val / 3 = 1 := by omega
      have hy2 : y.val / 3 = 0 ∨ y.val / 3 = 1 := by omega
      rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
      · omega
      · rw [hx0, hy1, pow_zero, mul_one, pow_one] at hxy
        exact (hneq_s _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hxy).elim
      · rw [hx1, hy0, pow_zero, mul_one, pow_one] at hxy
        exact (hneq_s _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hxy.symm).elim
      · omega
    have hmod : x.val % 3 = y.val % 3 := by
      rw [hdiv] at hxy
      exact hpow_eq _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (mul_right_cancel hxy)
    ext
    omega
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hcard]⟩
  let e : Fin 6 ≃ G := Equiv.ofBijective φ hφ_bij
  have hr_mod : ∀ k : ℕ, r ^ k = r ^ (k % 3) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, hr3, one_pow, one_mul]
  have hs_mod : ∀ k : ℕ, s ^ k = s ^ (k % 2) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, hs2, one_pow, one_mul]
  have hsr : s * r = r ^ 2 * s := by
    obtain ⟨k, hk⟩ := hφ_bij.2 (s * r)
    dsimp only [φ] at hk
    fin_cases k <;> simp at hk
    · have : s = r ^ 2 := by
        calc s = s * r ^ 3 := by rw [hr3, mul_one]
          _ = s * (r * r ^ 2) := by rw [pow_succ']
          _ = (s * r) * r ^ 2 := (mul_assoc s r (r ^ 2)).symm
          _ = 1 * r ^ 2 := by rw [← hk]
          _ = r ^ 2 := one_mul _
      exact (hs_not_r2 this).elim
    · exact (hs1 hk).elim
    · exact (hs_not_r (mul_right_cancel (b := r) (by rw [← sq]; exact hk.symm))).elim
    · exact (hr1 hk).elim
    · exfalso
      apply hnc
      have hcomm : s * r = r * s := hk.symm
      have hcomm_pow : ∀ a b : ℕ, s ^ b * r ^ a = r ^ a * s ^ b := fun a b =>
        (Commute.pow_left (Commute.pow_right hcomm.symm b) a).symm
      intro x y
      obtain ⟨ix, rfl⟩ := hφ_bij.2 x
      obtain ⟨iy, rfl⟩ := hφ_bij.2 y
      dsimp only [φ]
      calc r ^ (ix.val % 3) * s ^ (ix.val / 3) * (r ^ (iy.val % 3) * s ^ (iy.val / 3))
          = r ^ (ix.val % 3) * (s ^ (ix.val / 3) * r ^ (iy.val % 3)) * s ^ (iy.val / 3) := by
            simp only [mul_assoc]
        _ = r ^ (ix.val % 3) * (r ^ (iy.val % 3) * s ^ (ix.val / 3)) * s ^ (iy.val / 3) := by
            rw [hcomm_pow]
        _ = (r ^ (ix.val % 3) * r ^ (iy.val % 3)) * (s ^ (ix.val / 3) * s ^ (iy.val / 3)) := by
            simp only [mul_assoc]
        _ = (r ^ (iy.val % 3) * r ^ (ix.val % 3)) * (s ^ (iy.val / 3) * s ^ (ix.val / 3)) := by
            rw [← pow_add, ← pow_add, Nat.add_comm (ix.val % 3), pow_add,
                ← pow_add, ← pow_add, Nat.add_comm (ix.val / 3), pow_add]
        _ = r ^ (iy.val % 3) * (r ^ (ix.val % 3) * s ^ (iy.val / 3)) * s ^ (ix.val / 3) := by
            simp only [mul_assoc]
        _ = r ^ (iy.val % 3) * (s ^ (iy.val / 3) * r ^ (ix.val % 3)) * s ^ (ix.val / 3) := by
            rw [← hcomm_pow]
        _ = r ^ (iy.val % 3) * s ^ (iy.val / 3) * (r ^ (ix.val % 3) * s ^ (ix.val / 3)) := by
            simp only [mul_assoc]
    · exact hk.symm
  have hsr2 : s * r ^ 2 = r * s := by
    calc s * r ^ 2 = (s * r) * r := by rw [sq, mul_assoc]
      _ = (r ^ 2 * s) * r := by rw [hsr]
      _ = r ^ 2 * (s * r) := by rw [mul_assoc]
      _ = r ^ 2 * (r ^ 2 * s) := by rw [hsr]
      _ = (r ^ 2 * r ^ 2) * s := by rw [mul_assoc]
      _ = r ^ 4 * s := by rw [← pow_add]
      _ = r ^ (4 % 3) * s := by rw [hr_mod]
      _ = r * s := by simp
  have hs_rpow : ∀ c : ℕ, c < 3 → s * r ^ c = r ^ (3 - c) * s := by
    intro c hc
    interval_cases c
    · simp [hr3]
    · simpa using hsr
    · simpa using hsr2
  refine ⟨e, ?_, ?_⟩
  · change r ^ 0 * s ^ 0 = 1; simp
  · intro x y
    change φ (s3Mul x y) = φ x * φ y
    dsimp only [φ, s3Mul]
    have hx : x.val < 6 := x.isLt
    have hy : y.val < 6 := y.isLt
    have hb1 : x.val / 3 = 0 ∨ x.val / 3 = 1 := by omega
    have ha2 : y.val % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases hb1 with h0 | h1
    · have hdiv : ((0 + y.val / 3) % 2 * 3 + (x.val % 3 + y.val % 3) % 3) / 3 =
          (0 + y.val / 3) % 2 := by omega
      have hmod : ((0 + y.val / 3) % 2 * 3 + (x.val % 3 + y.val % 3) % 3) % 3 =
          (x.val % 3 + y.val % 3) % 3 := by omega
      simp only [h0, ↓reduceIte]
      rw [hdiv, hmod, pow_zero, mul_one, Nat.zero_add, ← mul_assoc, ← pow_add, ← hr_mod, ← hs_mod]
    · have hdiv : ((1 + y.val / 3) % 2 * 3 + (x.val % 3 + 3 - y.val % 3) % 3) / 3 =
          (1 + y.val / 3) % 2 := by omega
      have hmod : ((1 + y.val / 3) % 2 * 3 + (x.val % 3 + 3 - y.val % 3) % 3) % 3 =
          (x.val % 3 + 3 - y.val % 3) % 3 := by omega
      simp only [h1, show ¬ (1 = 0) by decide, ↓reduceIte]
      rw [hdiv, hmod, pow_one]
      calc r ^ ((x.val % 3 + 3 - y.val % 3) % 3) * s ^ ((1 + y.val / 3) % 2)
          = r ^ (x.val % 3 + (3 - y.val % 3)) * s ^ (1 + y.val / 3) := by
            rw [← hs_mod, ← hr_mod,
                show x.val % 3 + (3 - y.val % 3) = x.val % 3 + 3 - y.val % 3 by omega]
        _ = (r ^ (x.val % 3) * r ^ (3 - y.val % 3)) * (s * s ^ (y.val / 3)) := by
            rw [pow_add, pow_add, pow_one]
        _ = r ^ (x.val % 3) * (r ^ (3 - y.val % 3) * s) * s ^ (y.val / 3) := by
            simp only [mul_assoc]
        _ = r ^ (x.val % 3) * (s * r ^ (y.val % 3)) * s ^ (y.val / 3) := by
            rw [← hs_rpow (y.val % 3) ha2]
        _ = r ^ (x.val % 3) * s * (r ^ (y.val % 3) * s ^ (y.val / 3)) := by
            simp only [mul_assoc]

/-- 6-bit mask over `Fin 6` represented as 6 `Bool`s for instant kernel reduction. -/
private structure Mask where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

namespace Mask

private def get (m : Mask) (g : Fin 6) : Bool :=
  match g with
  | ⟨0, _⟩ => m.b0
  | ⟨1, _⟩ => m.b1
  | ⟨2, _⟩ => m.b2
  | ⟨3, _⟩ => m.b3
  | ⟨4, _⟩ => m.b4
  | ⟨5, _⟩ => m.b5

private def single (x : Fin 6) : Mask :=
  match x with
  | ⟨0, _⟩ => ⟨true, false, false, false, false, false⟩
  | ⟨1, _⟩ => ⟨false, true, false, false, false, false⟩
  | ⟨2, _⟩ => ⟨false, false, true, false, false, false⟩
  | ⟨3, _⟩ => ⟨false, false, false, true, false, false⟩
  | ⟨4, _⟩ => ⟨false, false, false, false, true, false⟩
  | ⟨5, _⟩ => ⟨false, false, false, false, false, true⟩

private def or (m n : Mask) : Mask :=
  ⟨m.b0 || n.b0, m.b1 || n.b1, m.b2 || n.b2, m.b3 || n.b3, m.b4 || n.b4, m.b5 || n.b5⟩

private def sub (m n : Mask) : Bool :=
  (!m.b0 || n.b0) && (!m.b1 || n.b1) && (!m.b2 || n.b2) &&
  (!m.b3 || n.b3) && (!m.b4 || n.b4) && (!m.b5 || n.b5)

private def rmul (m : Mask) (x : Fin 6) : Mask :=
  match x with
  | ⟨0, _⟩ => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, m.b5⟩
  | ⟨1, _⟩ => ⟨m.b2, m.b0, m.b1, m.b4, m.b5, m.b3⟩
  | ⟨2, _⟩ => ⟨m.b1, m.b2, m.b0, m.b5, m.b3, m.b4⟩
  | ⟨3, _⟩ => ⟨m.b3, m.b4, m.b5, m.b0, m.b1, m.b2⟩
  | ⟨4, _⟩ => ⟨m.b4, m.b5, m.b3, m.b2, m.b0, m.b1⟩
  | ⟨5, _⟩ => ⟨m.b5, m.b3, m.b4, m.b1, m.b2, m.b0⟩

private def aut (k : Fin 6) (m : Mask) : Mask :=
  match k with
  | ⟨0, _⟩ => ⟨m.b0, m.b1, m.b2, m.b3, m.b4, m.b5⟩
  | ⟨1, _⟩ => ⟨m.b0, m.b1, m.b2, m.b5, m.b3, m.b4⟩
  | ⟨2, _⟩ => ⟨m.b0, m.b1, m.b2, m.b4, m.b5, m.b3⟩
  | ⟨3, _⟩ => ⟨m.b0, m.b2, m.b1, m.b3, m.b5, m.b4⟩
  | ⟨4, _⟩ => ⟨m.b0, m.b2, m.b1, m.b4, m.b3, m.b5⟩
  | ⟨5, _⟩ => ⟨m.b0, m.b2, m.b1, m.b5, m.b4, m.b3⟩

private def win (m : Mask) (x : Fin 6) : Bool :=
  match x with
  | ⟨0, _⟩ => m.b0
  | ⟨1, _⟩ => m.b2
  | ⟨2, _⟩ => m.b1
  | ⟨3, _⟩ => m.b3
  | ⟨4, _⟩ => m.b4
  | ⟨5, _⟩ => m.b5

private lemma get_or (m n : Mask) (g : Fin 6) : (m.or n).get g = (m.get g || n.get g) := by
  cases m; cases n; fin_cases g <;> rfl

private lemma get_single (x g : Fin 6) : (single x).get g = true ↔ g = x := by
  fin_cases x <;> fin_cases g <;> decide

private lemma sub_sound {m n : Mask} (h : m.sub n = true) (g : Fin 6) (hg : m.get g = true) :
    n.get g = true := by
  cases m; cases n; fin_cases g <;> simp_all [sub, get]

private lemma rmul_get (m : Mask) (x g : Fin 6) :
    (m.rmul x).get g = true → ∃ g0 : Fin 6, m.get g0 = true ∧ s3Mul g0 x = g := by
  cases m
  fin_cases x <;> fin_cases g <;> intro h
  all_goals first
    | exact ⟨0, h, by decide⟩
    | exact ⟨1, h, by decide⟩
    | exact ⟨2, h, by decide⟩
    | exact ⟨3, h, by decide⟩
    | exact ⟨4, h, by decide⟩
    | exact ⟨5, h, by decide⟩

private lemma aut_get (k : Fin 6) (m : Mask) (g : Fin 6) :
    (m.aut k).get (s3Aut k g) = m.get g := by
  cases m; fin_cases k <;> fin_cases g <;> rfl

private lemma win_sound {m : Mask} {x : Fin 6} (h : m.win x = true) :
    ∃ g : Fin 6, m.get g = true ∧ s3Mul g x = 0 := by
  cases m
  fin_cases x
  · exact ⟨0, h, by decide⟩
  · exact ⟨2, h, by decide⟩
  · exact ⟨1, h, by decide⟩
  · exact ⟨3, h, by decide⟩
  · exact ⟨4, h, by decide⟩
  · exact ⟨5, h, by decide⟩

end Mask

private structure State where
  m1 : Mask
  m2 : Mask
  m3 : Mask
  m4 : Mask
  m5 : Mask
  deriving DecidableEq

private def State.step (st : State) (x : Fin 6) : State :=
  ⟨st.m1.or (Mask.single x),
   st.m2.or (st.m1.rmul x),
   st.m3.or (st.m2.rmul x),
   st.m4.or (st.m3.rmul x),
   st.m5.or (st.m4.rmul x)⟩

private def State.aut (k : Fin 6) (st : State) : State :=
  ⟨st.m1.aut k, st.m2.aut k, st.m3.aut k, st.m4.aut k, st.m5.aut k⟩

private def State.sub (s1 s2 : State) : Bool :=
  s1.m1.sub s2.m1 && s1.m2.sub s2.m2 && s1.m3.sub s2.m3 && s1.m4.sub s2.m4 && s1.m5.sub s2.m5

private def HasProd (a : Fin 11 → Fin 6) (t L : Nat) (g : Fin 6) : Prop :=
  ∃ j : Fin L → Fin 11, StrictMono j ∧ (∀ i, (j i).val < t) ∧
    (List.ofFn fun i => a (j i)).foldl s3Mul 0 = g

private lemma list_ofFn_snoc {α : Type*} {L : Nat} (f : Fin L → α) (x : α) :
    List.ofFn (Fin.snoc f x : Fin (L + 1) → α) = List.ofFn f ++ [x] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma strictMono_snoc {L : Nat} {j : Fin L → Fin 11} {p : Fin 11}
    (hj : StrictMono j) (hlt : ∀ i, j i < p) :
    StrictMono (Fin.snoc j p : Fin (L + 1) → Fin 11) := by
  intro u v
  refine Fin.lastCases ?_ (fun u' => ?_) u
  · intro huv; exfalso; exact absurd huv (not_lt.mpr (Fin.le_last v))
  · refine Fin.lastCases ?_ (fun v' => ?_) v
    · intro _; simp [Fin.snoc_castSucc, Fin.snoc_last, hlt u']
    · intro huv; simp only [Fin.snoc_castSucc]
      exact hj (Fin.castSucc_lt_castSucc_iff.mp huv)

private lemma hasProd_mono {a : Fin 11 → Fin 6} {t t' L : Nat} {g : Fin 6}
    (ht : t ≤ t') (h : HasProd a t L g) : HasProd a t' L g := by
  obtain ⟨j, hsm, hlt, hprod⟩ := h
  exact ⟨j, hsm, fun i => lt_of_lt_of_le (hlt i) ht, hprod⟩

private lemma hasProd_single (a : Fin 11 → Fin 6) {t : Nat} (ht : t < 11) :
    HasProd a (t + 1) 1 (a ⟨t, ht⟩) := by
  refine ⟨fun _ => ⟨t, ht⟩, ?_, ?_, ?_⟩
  · intro u v huv; omega
  · intro _; simp
  · simp [s3Mul_zero_left]

private lemma hasProd_snoc {a : Fin 11 → Fin 6} {t L : Nat} {g : Fin 6}
    (ht : t < 11) (h : HasProd a t L g) :
    HasProd a (t + 1) (L + 1) (s3Mul g (a ⟨t, ht⟩)) := by
  obtain ⟨j, hsm, hlt, hprod⟩ := h
  let p : Fin 11 := ⟨t, ht⟩
  refine ⟨Fin.snoc j p, strictMono_snoc hsm (fun i => hlt i), ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [p]
    · simp only [Fin.snoc_castSucc]
      exact Nat.lt_succ_of_lt (hlt i')
  · have hfn : (fun i : Fin (L + 1) => a ((Fin.snoc j p : Fin (L + 1) → Fin 11) i)) =
        (Fin.snoc (fun i : Fin L => a (j i)) (a p) : Fin (L + 1) → Fin 6) := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
    rw [hfn, list_ofFn_snoc, List.foldl_append, hprod]
    rfl

private lemma foldl_s3Aut (k : Fin 6) (l : List (Fin 6)) (acc : Fin 6) :
    (l.map (s3Aut k)).foldl s3Mul (s3Aut k acc) = s3Aut k (l.foldl s3Mul acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ← s3Aut_mul, ih]

private lemma hasProd_aut {a : Fin 11 → Fin 6} {t L : Nat} {g : Fin 6} (k : Fin 6)
    (h : HasProd a t L g) : HasProd (s3Aut k ∘ a) t L (s3Aut k g) := by
  obtain ⟨j, hsm, hlt, hprod⟩ := h
  refine ⟨j, hsm, hlt, ?_⟩
  have hmap : (List.ofFn fun i => (s3Aut k ∘ a) (j i)) =
      (List.ofFn fun i => a (j i)).map (s3Aut k) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hmap, ← s3Aut_zero k, foldl_s3Aut, hprod]

private def Valid (a : Fin 11 → Fin 6) (t : Nat) (st : State) : Prop :=
  (∀ g, st.m1.get g = true → HasProd a t 1 g) ∧
  (∀ g, st.m2.get g = true → HasProd a t 2 g) ∧
  (∀ g, st.m3.get g = true → HasProd a t 3 g) ∧
  (∀ g, st.m4.get g = true → HasProd a t 4 g) ∧
  (∀ g, st.m5.get g = true → HasProd a t 5 g)

private lemma valid_step {a : Fin 11 → Fin 6} {t : Nat} {st : State}
    (ht : t < 11) (hv : Valid a t st) : Valid a (t + 1) (st.step (a ⟨t, ht⟩)) := by
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rw [State.step, Mask.get_or, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact hasProd_mono (Nat.le_succ t) (h1 g hg)
    · rw [Mask.get_single] at hg; subst hg; exact hasProd_single a ht
  · intro g hg
    rw [State.step, Mask.get_or, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact hasProd_mono (Nat.le_succ t) (h2 g hg)
    · obtain ⟨g0, hg0, rfl⟩ := Mask.rmul_get _ _ _ hg
      exact hasProd_snoc ht (h1 g0 hg0)
  · intro g hg
    rw [State.step, Mask.get_or, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact hasProd_mono (Nat.le_succ t) (h3 g hg)
    · obtain ⟨g0, hg0, rfl⟩ := Mask.rmul_get _ _ _ hg
      exact hasProd_snoc ht (h2 g0 hg0)
  · intro g hg
    rw [State.step, Mask.get_or, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact hasProd_mono (Nat.le_succ t) (h4 g hg)
    · obtain ⟨g0, hg0, rfl⟩ := Mask.rmul_get _ _ _ hg
      exact hasProd_snoc ht (h3 g0 hg0)
  · intro g hg
    rw [State.step, Mask.get_or, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact hasProd_mono (Nat.le_succ t) (h5 g hg)
    · obtain ⟨g0, hg0, rfl⟩ := Mask.rmul_get _ _ _ hg
      exact hasProd_snoc ht (h4 g0 hg0)

private lemma valid_sub {a : Fin 11 → Fin 6} {t : Nat} {s1 s2 : State}
    (hsub : s1.sub s2 = true) (hv : Valid a t s2) : Valid a t s1 := by
  simp only [State.sub, Bool.and_eq_true] at hsub
  rcases hsub with ⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨fun g hg => h1 g (Mask.sub_sound hs1 g hg),
         fun g hg => h2 g (Mask.sub_sound hs2 g hg),
         fun g hg => h3 g (Mask.sub_sound hs3 g hg),
         fun g hg => h4 g (Mask.sub_sound hs4 g hg),
         fun g hg => h5 g (Mask.sub_sound hs5 g hg)⟩

private lemma valid_aut_pull {a : Fin 11 → Fin 6} {t : Nat} {st : State} (k1 k2 : Fin 6)
    (hv : Valid (s3Aut k1 ∘ a) t (st.aut k2)) :
    ∃ k3 : Fin 6, Valid (s3Aut k3 ∘ a) t st := by
  obtain ⟨k2', hk2'⟩ := s3Aut_inv k2
  obtain ⟨k3, hk3⟩ := s3Aut_comp k2' k1
  refine ⟨k3, ?_⟩
  have hcomp : s3Aut k3 ∘ a = s3Aut k2' ∘ (s3Aut k1 ∘ a) := by
    funext i; exact hk3 (a i)
  rw [hcomp]
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  have lift : ∀ {L : Nat} {m : Mask},
      (∀ g, (m.aut k2).get g = true → HasProd (s3Aut k1 ∘ a) t L g) →
      (∀ g, m.get g = true → HasProd (s3Aut k2' ∘ (s3Aut k1 ∘ a)) t L g) := by
    intro L m hm g hg
    have hg' : (m.aut k2).get (s3Aut k2 g) = true := by rw [Mask.aut_get]; exact hg
    have hp := hasProd_aut k2' (hm (s3Aut k2 g) hg')
    simpa [hk2' g] using hp
  exact ⟨lift h1, lift h2, lift h3, lift h4, lift h5⟩

private lemma win_of_valid {a : Fin 11 → Fin 6} {t : Nat} {st : State} {k : Fin 6}
    (ht : t < 11) (hv : Valid (s3Aut k ∘ a) t st)
    (hwin : st.m5.win (s3Aut k (a ⟨t, ht⟩)) = true) :
    HasProd a 11 6 0 := by
  obtain ⟨g, hg, hmul⟩ := Mask.win_sound hwin
  have h5 := hv.2.2.2.2 g hg
  have h6 := hasProd_snoc ht h5
  change HasProd (s3Aut k ∘ a) (t + 1) 6 (s3Mul g (s3Aut k (a ⟨t, ht⟩))) at h6
  rw [hmul] at h6
  obtain ⟨k', hk'⟩ := s3Aut_inv k
  have h6' := hasProd_aut k' h6
  have ha : s3Aut k' ∘ (s3Aut k ∘ a) = a := by funext i; exact hk' (a i)
  rw [ha, s3Aut_zero] at h6'
  exact hasProd_mono (by omega) h6'

private abbrev Wit := Option (Fin 6 × Nat)
private abbrev WitRow := Wit × Wit × Wit × Wit × Wit × Wit

private def checkOne (nxtLen : Nat) (nxt : Nat → State) (st : State) (x : Fin 6) (w : Wit) : Bool :=
  match w with
  | none => st.m5.win x
  | some (k, j) => decide (j < nxtLen) && ((nxt j).aut k).sub (st.step x)

private def checkRow (nxtLen : Nat) (nxt : Nat → State) (st : State) (row : WitRow) : Bool :=
  checkOne nxtLen nxt st 0 row.1 && checkOne nxtLen nxt st 1 row.2.1 &&
  checkOne nxtLen nxt st 2 row.2.2.1 && checkOne nxtLen nxt st 3 row.2.2.2.1 &&
  checkOne nxtLen nxt st 4 row.2.2.2.2.1 && checkOne nxtLen nxt st 5 row.2.2.2.2.2

private def checkLayerAux (cur : Nat → State) (nxtLen : Nat) (nxt : Nat → State) :
    Nat → List WitRow → Bool
  | _, [] => true
  | idx, row :: rest => checkRow nxtLen nxt (cur idx) row && checkLayerAux cur nxtLen nxt (idx + 1) rest

private lemma checkLayerAux_sound {cur nxt : Nat → State} {nxtLen : Nat} {wits : List WitRow}
    {start : Nat} (hchk : checkLayerAux cur nxtLen nxt start wits = true)
    {a : Fin 11 → Fin 6} {t : Nat} (ht : t < 11)
    {k : Fin 6} {idx : Nat}
    (hge : start ≤ idx) (hlt : idx < start + wits.length)
    (hv : Valid (s3Aut k ∘ a) t (cur idx)) :
    HasProd a 11 6 0 ∨ ∃ k' : Fin 6, ∃ j, j < nxtLen ∧ Valid (s3Aut k' ∘ a) (t + 1) (nxt j) := by
  induction wits generalizing start with
  | nil => simp at hlt; omega
  | cons row rest ih =>
    simp only [checkLayerAux, Bool.and_eq_true] at hchk
    by_cases heq : idx = start
    · subst heq
      simp only [checkRow, Bool.and_eq_true] at hchk
      rcases hchk.1 with ⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩
      have step_one : ∀ (x : Fin 6) (w : Wit),
          s3Aut k (a ⟨t, ht⟩) = x → checkOne nxtLen nxt (cur idx) x w = true →
          HasProd a 11 6 0 ∨ ∃ k' : Fin 6, ∃ j, j < nxtLen ∧ Valid (s3Aut k' ∘ a) (t + 1) (nxt j) := by
        intro x w hx hc
        cases w with
        | none =>
          left; simp only [checkOne] at hc; rw [← hx] at hc; exact win_of_valid ht hv hc
        | some p =>
          rcases p with ⟨kw, j⟩
          simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at hc
          right
          have hv1 : Valid (s3Aut k ∘ a) (t + 1) ((cur idx).step x) := by
            rw [← hx]; exact valid_step ht hv
          have hv2 : Valid (s3Aut k ∘ a) (t + 1) ((nxt j).aut kw) := valid_sub hc.2 hv1
          obtain ⟨k', hk'⟩ := valid_aut_pull k kw hv2
          exact ⟨k', j, hc.1, hk'⟩
      generalize hx : s3Aut k (a ⟨t, ht⟩) = x
      fin_cases x
      · exact step_one 0 row.1 hx hc0
      · exact step_one 1 row.2.1 hx hc1
      · exact step_one 2 row.2.2.1 hx hc2
      · exact step_one 3 row.2.2.2.1 hx hc3
      · exact step_one 4 row.2.2.2.2.1 hx hc4
      · exact step_one 5 row.2.2.2.2.2 hx hc5
    · exact ih hchk.2 (by omega) (by simp at hlt; omega)

private lemma advance_layer {cur nxt : Nat → State} {curLen nxtLen : Nat} {wits : List WitRow}
    (hlen : wits.length = curLen)
    (hchk : checkLayerAux cur nxtLen nxt 0 wits = true)
    {a : Fin 11 → Fin 6} {t : Nat} (ht : t < 11)
    (h : HasProd a 11 6 0 ∨ ∃ k : Fin 6, ∃ idx, idx < curLen ∧ Valid (s3Aut k ∘ a) t (cur idx)) :
    HasProd a 11 6 0 ∨ ∃ k : Fin 6, ∃ j, j < nxtLen ∧ Valid (s3Aut k ∘ a) (t + 1) (nxt j) := by
  rcases h with hwin | ⟨k, idx, hidx, hv⟩
  · exact Or.inl hwin
  · exact checkLayerAux_sound hchk ht (Nat.zero_le idx) (by omega) hv



private def M0 : Mask := ⟨false, false, false, false, false, false⟩
private def M1 : Mask := ⟨true, false, false, false, false, false⟩
private def M2 : Mask := ⟨false, true, false, false, false, false⟩
private def M3 : Mask := ⟨true, true, false, false, false, false⟩
private def M4 : Mask := ⟨false, false, true, false, false, false⟩
private def M5 : Mask := ⟨true, false, true, false, false, false⟩
private def M6 : Mask := ⟨false, true, true, false, false, false⟩
private def M7 : Mask := ⟨true, true, true, false, false, false⟩
private def M8 : Mask := ⟨false, false, false, true, false, false⟩
private def M9 : Mask := ⟨true, false, false, true, false, false⟩
private def M10 : Mask := ⟨false, true, false, true, false, false⟩
private def M11 : Mask := ⟨true, true, false, true, false, false⟩
private def M12 : Mask := ⟨false, false, true, true, false, false⟩
private def M13 : Mask := ⟨true, false, true, true, false, false⟩
private def M14 : Mask := ⟨false, true, true, true, false, false⟩
private def M15 : Mask := ⟨true, true, true, true, false, false⟩
private def M16 : Mask := ⟨false, false, false, false, true, false⟩
private def M17 : Mask := ⟨true, false, false, false, true, false⟩
private def M18 : Mask := ⟨false, true, false, false, true, false⟩
private def M19 : Mask := ⟨true, true, false, false, true, false⟩
private def M20 : Mask := ⟨false, false, true, false, true, false⟩
private def M21 : Mask := ⟨true, false, true, false, true, false⟩
private def M22 : Mask := ⟨false, true, true, false, true, false⟩
private def M23 : Mask := ⟨true, true, true, false, true, false⟩
private def M24 : Mask := ⟨false, false, false, true, true, false⟩
private def M25 : Mask := ⟨true, false, false, true, true, false⟩
private def M26 : Mask := ⟨false, true, false, true, true, false⟩
private def M27 : Mask := ⟨true, true, false, true, true, false⟩
private def M28 : Mask := ⟨false, false, true, true, true, false⟩
private def M29 : Mask := ⟨true, false, true, true, true, false⟩
private def M30 : Mask := ⟨false, true, true, true, true, false⟩
private def M31 : Mask := ⟨true, true, true, true, true, false⟩
private def M32 : Mask := ⟨false, false, false, false, false, true⟩
private def M33 : Mask := ⟨true, false, false, false, false, true⟩
private def M34 : Mask := ⟨false, true, false, false, false, true⟩
private def M35 : Mask := ⟨true, true, false, false, false, true⟩
private def M36 : Mask := ⟨false, false, true, false, false, true⟩
private def M37 : Mask := ⟨true, false, true, false, false, true⟩
private def M38 : Mask := ⟨false, true, true, false, false, true⟩
private def M39 : Mask := ⟨true, true, true, false, false, true⟩
private def M40 : Mask := ⟨false, false, false, true, false, true⟩
private def M41 : Mask := ⟨true, false, false, true, false, true⟩
private def M42 : Mask := ⟨false, true, false, true, false, true⟩
private def M43 : Mask := ⟨true, true, false, true, false, true⟩
private def M44 : Mask := ⟨false, false, true, true, false, true⟩
private def M45 : Mask := ⟨true, false, true, true, false, true⟩
private def M46 : Mask := ⟨false, true, true, true, false, true⟩
private def M47 : Mask := ⟨true, true, true, true, false, true⟩
private def M48 : Mask := ⟨false, false, false, false, true, true⟩
private def M49 : Mask := ⟨true, false, false, false, true, true⟩
private def M50 : Mask := ⟨false, true, false, false, true, true⟩
private def M51 : Mask := ⟨true, true, false, false, true, true⟩
private def M52 : Mask := ⟨false, false, true, false, true, true⟩
private def M53 : Mask := ⟨true, false, true, false, true, true⟩
private def M54 : Mask := ⟨false, true, true, false, true, true⟩
private def M55 : Mask := ⟨true, true, true, false, true, true⟩
private def M56 : Mask := ⟨false, false, false, true, true, true⟩
private def M57 : Mask := ⟨true, false, false, true, true, true⟩
private def M58 : Mask := ⟨false, true, false, true, true, true⟩
private def M59 : Mask := ⟨true, true, false, true, true, true⟩
private def M60 : Mask := ⟨false, false, true, true, true, true⟩
private def M61 : Mask := ⟨true, false, true, true, true, true⟩
private def M62 : Mask := ⟨false, true, true, true, true, true⟩
private def M63 : Mask := ⟨true, true, true, true, true, true⟩


private def emptyState : State := ⟨M0, M0, M0, M0, M0⟩


private def layer0 : Nat → State
  | 0 => ⟨M0, M0, M0, M0, M0⟩
  | _ => emptyState

private def layer1 : Nat → State
  | 0 => ⟨M8, M0, M0, M0, M0⟩
  | 1 => ⟨M1, M0, M0, M0, M0⟩
  | 2 => ⟨M2, M0, M0, M0, M0⟩
  | _ => emptyState

private def layer2 : Nat → State
  | 0 => ⟨M8, M1, M0, M0, M0⟩
  | 1 => ⟨M1, M1, M0, M0, M0⟩
  | 2 => ⟨M2, M4, M0, M0, M0⟩
  | 3 => ⟨M9, M8, M0, M0, M0⟩
  | 4 => ⟨M10, M16, M0, M0, M0⟩
  | 5 => ⟨M24, M2, M0, M0, M0⟩
  | 6 => ⟨M3, M2, M0, M0, M0⟩
  | 7 => ⟨M6, M1, M0, M0, M0⟩
  | 8 => ⟨M10, M32, M0, M0, M0⟩
  | _ => emptyState

private def layer3 : Nat → State
  | 0 => ⟨M1, M1, M1, M0, M0⟩
  | 1 => ⟨M8, M1, M8, M0, M0⟩
  | 2 => ⟨M2, M4, M1, M0, M0⟩
  | 3 => ⟨M10, M36, M16, M0, M0⟩
  | 4 => ⟨M3, M3, M2, M0, M0⟩
  | 5 => ⟨M10, M20, M32, M0, M0⟩
  | 6 => ⟨M3, M6, M4, M0, M0⟩
  | 7 => ⟨M10, M33, M2, M0, M0⟩
  | 8 => ⟨M6, M3, M4, M0, M0⟩
  | 9 => ⟨M10, M17, M2, M0, M0⟩
  | 10 => ⟨M26, M36, M2, M0, M0⟩
  | 11 => ⟨M56, M6, M8, M0, M0⟩
  | 12 => ⟨M10, M49, M4, M0, M0⟩
  | 13 => ⟨M14, M17, M32, M0, M0⟩
  | 14 => ⟨M10, M52, M8, M0, M0⟩
  | 15 => ⟨M24, M7, M32, M0, M0⟩
  | 16 => ⟨M26, M42, M4, M0, M0⟩
  | 17 => ⟨M11, M26, M16, M0, M0⟩
  | 18 => ⟨M26, M50, M4, M0, M0⟩
  | 19 => ⟨M26, M26, M1, M0, M0⟩
  | 20 => ⟨M25, M26, M2, M0, M0⟩
  | 21 => ⟨M11, M42, M32, M0, M0⟩
  | _ => emptyState

private def layer4 : Nat → State
  | 0 => ⟨M1, M1, M1, M1, M0⟩
  | 1 => ⟨M8, M1, M8, M1, M0⟩
  | 2 => ⟨M2, M4, M1, M2, M0⟩
  | 3 => ⟨M3, M6, M5, M1, M0⟩
  | 4 => ⟨M6, M3, M5, M2, M0⟩
  | 5 => ⟨M24, M3, M24, M2, M0⟩
  | 6 => ⟨M10, M33, M10, M32, M0⟩
  | 7 => ⟨M10, M17, M10, M16, M0⟩
  | 8 => ⟨M9, M9, M9, M8, M0⟩
  | 9 => ⟨M3, M3, M3, M2, M0⟩
  | 10 => ⟨M10, M36, M17, M8, M0⟩
  | 11 => ⟨M10, M20, M33, M8, M0⟩
  | 12 => ⟨M10, M21, M34, M4, M0⟩
  | 13 => ⟨M3, M7, M6, M4, M0⟩
  | 14 => ⟨M10, M37, M18, M4, M0⟩
  | 15 => ⟨M6, M7, M6, M1, M0⟩
  | 16 => ⟨M14, M21, M34, M8, M0⟩
  | 17 => ⟨M14, M19, M36, M8, M0⟩
  | 18 => ⟨M10, M53, M10, M4, M0⟩
  | 19 => ⟨M10, M52, M25, M32, M0⟩
  | 20 => ⟨M14, M17, M38, M1, M0⟩
  | 21 => ⟨M26, M36, M26, M1, M0⟩
  | 22 => ⟨M10, M52, M41, M16, M0⟩
  | 23 => ⟨M26, M52, M11, M4, M0⟩
  | 24 => ⟨M26, M44, M19, M4, M0⟩
  | 25 => ⟨M14, M49, M26, M4, M0⟩
  | 26 => ⟨M14, M49, M28, M2, M0⟩
  | 27 => ⟨M26, M30, M33, M4, M0⟩
  | 28 => ⟨M10, M53, M52, M2, M0⟩
  | 29 => ⟨M11, M46, M52, M16, M0⟩
  | 30 => ⟨M26, M46, M52, M1, M0⟩
  | 31 => ⟨M11, M30, M52, M32, M0⟩
  | 32 => ⟨M26, M54, M44, M1, M0⟩
  | 33 => ⟨M26, M55, M38, M16, M0⟩
  | 34 => ⟨M26, M59, M13, M32, M0⟩
  | 35 => ⟨M26, M62, M28, M1, M0⟩
  | 36 => ⟨M27, M26, M27, M1, M0⟩
  | 37 => ⟨M26, M59, M21, M32, M0⟩
  | 38 => ⟨M26, M47, M38, M8, M0⟩
  | 39 => ⟨M15, M31, M49, M32, M0⟩
  | 40 => ⟨M57, M62, M14, M8, M0⟩
  | 41 => ⟨M27, M62, M38, M2, M0⟩
  | 42 => ⟨M27, M58, M54, M4, M0⟩
  | 43 => ⟨M11, M62, M60, M8, M0⟩
  | 44 => ⟨M27, M58, M46, M4, M0⟩
  | 45 => ⟨M11, M59, M53, M4, M0⟩
  | 46 => ⟨M25, M31, M39, M32, M0⟩
  | _ => emptyState

private def layer5 : Nat → State
  | 0 => ⟨M1, M1, M1, M1, M1⟩
  | 1 => ⟨M2, M4, M1, M2, M4⟩
  | 2 => ⟨M8, M1, M8, M1, M8⟩
  | 3 => ⟨M10, M33, M10, M33, M2⟩
  | 4 => ⟨M10, M17, M10, M17, M2⟩
  | 5 => ⟨M3, M3, M3, M3, M2⟩
  | 6 => ⟨M3, M6, M5, M3, M2⟩
  | 7 => ⟨M10, M36, M17, M10, M32⟩
  | 8 => ⟨M10, M20, M33, M10, M16⟩
  | 9 => ⟨M6, M3, M5, M6, M1⟩
  | 10 => ⟨M10, M21, M42, M20, M32⟩
  | 11 => ⟨M10, M21, M35, M12, M1⟩
  | 12 => ⟨M10, M37, M26, M36, M16⟩
  | 13 => ⟨M10, M37, M19, M12, M1⟩
  | 14 => ⟨M14, M17, M46, M17, M32⟩
  | 15 => ⟨M10, M49, M14, M49, M4⟩
  | 16 => ⟨M14, M19, M37, M10, M16⟩
  | 17 => ⟨M10, M52, M41, M26, M32⟩
  | 18 => ⟨M14, M21, M35, M12, M16⟩
  | 19 => ⟨M10, M52, M25, M42, M16⟩
  | 20 => ⟨M56, M7, M56, M6, M8⟩
  | 21 => ⟨M24, M7, M56, M7, M32⟩
  | 22 => ⟨M26, M37, M26, M36, M2⟩
  | 23 => ⟨M10, M53, M10, M52, M8⟩
  | 24 => ⟨M10, M53, M27, M36, M1⟩
  | 25 => ⟨M10, M53, M43, M20, M1⟩
  | 26 => ⟨M14, M19, M38, M11, M4⟩
  | 27 => ⟨M26, M36, M27, M25, M4⟩
  | 28 => ⟨M14, M23, M38, M9, M16⟩
  | 29 => ⟨M10, M53, M53, M10, M1⟩
  | 30 => ⟨M10, M52, M57, M50, M8⟩
  | 31 => ⟨M26, M30, M33, M28, M2⟩
  | 32 => ⟨M14, M21, M38, M13, M2⟩
  | 33 => ⟨M26, M52, M43, M22, M1⟩
  | 34 => ⟨M14, M51, M28, M42, M1⟩
  | 35 => ⟨M14, M51, M44, M26, M1⟩
  | 36 => ⟨M26, M44, M51, M14, M1⟩
  | 37 => ⟨M30, M43, M28, M41, M2⟩
  | 38 => ⟨M26, M52, M27, M53, M2⟩
  | 39 => ⟨M11, M46, M53, M25, M8⟩
  | 40 => ⟨M26, M43, M30, M42, M4⟩
  | 41 => ⟨M26, M46, M53, M25, M2⟩
  | 42 => ⟨M26, M54, M45, M25, M2⟩
  | 43 => ⟨M26, M27, M27, M26, M1⟩
  | 44 => ⟨M30, M45, M26, M41, M4⟩
  | 45 => ⟨M26, M44, M27, M45, M2⟩
  | 46 => ⟨M14, M49, M30, M23, M32⟩
  | 47 => ⟨M58, M30, M35, M28, M32⟩
  | 48 => ⟨M14, M51, M60, M50, M1⟩
  | 49 => ⟨M11, M27, M27, M26, M16⟩
  | 50 => ⟨M26, M51, M30, M50, M4⟩
  | 51 => ⟨M25, M27, M27, M26, M2⟩
  | 52 => ⟨M26, M60, M27, M38, M1⟩
  | 53 => ⟨M11, M43, M43, M42, M32⟩
  | 54 => ⟨M11, M30, M53, M41, M8⟩
  | 55 => ⟨M14, M51, M62, M44, M1⟩
  | 56 => ⟨M14, M51, M62, M28, M1⟩
  | 57 => ⟨M26, M62, M53, M14, M1⟩
  | 58 => ⟨M26, M62, M45, M22, M1⟩
  | 59 => ⟨M26, M62, M61, M49, M2⟩
  | 60 => ⟨M26, M62, M61, M41, M2⟩
  | 61 => ⟨M26, M63, M45, M39, M16⟩
  | 62 => ⟨M15, M31, M55, M42, M8⟩
  | 63 => ⟨M11, M63, M53, M54, M2⟩
  | 64 => ⟨M26, M63, M53, M39, M8⟩
  | 65 => ⟨M27, M30, M63, M37, M4⟩
  | 66 => ⟨M11, M62, M61, M57, M32⟩
  | 67 => ⟨M58, M30, M63, M37, M8⟩
  | 68 => ⟨M11, M62, M61, M57, M16⟩
  | 69 => ⟨M15, M31, M55, M44, M8⟩
  | 70 => ⟨M58, M30, M63, M37, M16⟩
  | 71 => ⟨M27, M62, M62, M27, M1⟩
  | 72 => ⟨M27, M62, M62, M53, M1⟩
  | 73 => ⟨M27, M62, M62, M45, M1⟩
  | 74 => ⟨M27, M62, M62, M29, M1⟩
  | 75 => ⟨M27, M59, M63, M53, M32⟩
  | 76 => ⟨M27, M63, M55, M54, M16⟩
  | 77 => ⟨M27, M59, M63, M45, M32⟩
  | 78 => ⟨M27, M63, M47, M46, M8⟩
  | _ => emptyState

private def layer6 : Nat → State
  | 0 => ⟨M6, M3, M5, M6, M3⟩
  | 1 => ⟨M3, M3, M3, M3, M3⟩
  | 2 => ⟨M3, M6, M5, M3, M6⟩
  | 3 => ⟨M10, M17, M10, M17, M10⟩
  | 4 => ⟨M10, M36, M17, M10, M36⟩
  | 5 => ⟨M10, M20, M33, M10, M20⟩
  | 6 => ⟨M24, M3, M24, M3, M24⟩
  | 7 => ⟨M9, M9, M9, M9, M9⟩
  | 8 => ⟨M10, M33, M10, M33, M10⟩
  | 9 => ⟨M10, M37, M19, M14, M33⟩
  | 10 => ⟨M10, M37, M26, M37, M18⟩
  | 11 => ⟨M10, M21, M42, M21, M34⟩
  | 12 => ⟨M10, M21, M35, M14, M17⟩
  | 13 => ⟨M10, M37, M27, M44, M17⟩
  | 14 => ⟨M10, M21, M43, M28, M33⟩
  | 15 => ⟨M10, M53, M53, M10, M49⟩
  | 16 => ⟨M14, M19, M39, M11, M21⟩
  | 17 => ⟨M10, M53, M27, M52, M25⟩
  | 18 => ⟨M10, M53, M43, M52, M41⟩
  | 19 => ⟨M14, M21, M39, M13, M19⟩
  | 20 => ⟨M10, M53, M59, M54, M9⟩
  | 21 => ⟨M26, M46, M53, M27, M42⟩
  | 22 => ⟨M26, M54, M45, M27, M50⟩
  | 23 => ⟨M11, M46, M53, M27, M42⟩
  | 24 => ⟨M11, M30, M53, M43, M26⟩
  | 25 => ⟨M10, M53, M62, M55, M52⟩
  | 26 => ⟨M26, M44, M59, M47, M51⟩
  | 27 => ⟨M26, M52, M59, M55, M43⟩
  | 28 => ⟨M30, M43, M29, M59, M42⟩
  | 29 => ⟨M26, M62, M53, M30, M51⟩
  | 30 => ⟨M26, M62, M45, M30, M43⟩
  | 31 => ⟨M30, M45, M27, M61, M44⟩
  | 32 => ⟨M14, M55, M62, M59, M49⟩
  | 33 => ⟨M58, M30, M51, M31, M43⟩
  | 34 => ⟨M14, M55, M62, M59, M25⟩
  | 35 => ⟨M26, M59, M31, M59, M13⟩
  | 36 => ⟨M58, M62, M31, M54, M25⟩
  | 37 => ⟨M58, M62, M31, M46, M25⟩
  | 38 => ⟨M58, M30, M43, M31, M51⟩
  | 39 => ⟨M26, M62, M61, M59, M26⟩
  | 40 => ⟨M14, M51, M62, M63, M35⟩
  | 41 => ⟨M14, M55, M62, M59, M41⟩
  | 42 => ⟨M26, M59, M31, M59, M21⟩
  | 43 => ⟨M26, M60, M27, M63, M27⟩
  | 44 => ⟨M14, M51, M62, M63, M19⟩
  | 45 => ⟨M58, M30, M63, M61, M14⟩
  | 46 => ⟨M26, M63, M53, M63, M11⟩
  | 47 => ⟨M58, M30, M63, M61, M22⟩
  | 48 => ⟨M26, M63, M45, M63, M19⟩
  | 49 => ⟨M27, M30, M63, M61, M30⟩
  | 50 => ⟨M25, M31, M63, M63, M39⟩
  | 51 => ⟨M27, M62, M63, M61, M51⟩
  | 52 => ⟨M57, M63, M63, M62, M14⟩
  | 53 => ⟨M27, M62, M63, M61, M27⟩
  | 54 => ⟨M27, M59, M63, M62, M46⟩
  | 55 => ⟨M27, M62, M63, M61, M43⟩
  | 56 => ⟨M11, M59, M63, M63, M53⟩
  | 57 => ⟨M58, M62, M63, M63, M11⟩
  | 58 => ⟨M27, M59, M63, M62, M54⟩
  | _ => emptyState

private def layer7 : Nat → State
  | 0 => ⟨M0, M10, M53, M53, M10⟩
  | 1 => ⟨M0, M27, M36, M27, M36⟩
  | 2 => ⟨M0, M11, M37, M22, M11⟩
  | 3 => ⟨M0, M7, M7, M7, M7⟩
  | 4 => ⟨M0, M11, M52, M11, M52⟩
  | 5 => ⟨M0, M7, M56, M7, M56⟩
  | 6 => ⟨M0, M11, M21, M38, M11⟩
  | 7 => ⟨M0, M11, M23, M39, M13⟩
  | 8 => ⟨M0, M11, M39, M23, M13⟩
  | 9 => ⟨M0, M11, M53, M43, M21⟩
  | 10 => ⟨M0, M27, M27, M36, M27⟩
  | 11 => ⟨M0, M11, M53, M30, M41⟩
  | 12 => ⟨M0, M11, M53, M27, M37⟩
  | 13 => ⟨M0, M11, M53, M46, M25⟩
  | 14 => ⟨M0, M30, M45, M51, M30⟩
  | 15 => ⟨M0, M30, M43, M53, M30⟩
  | 16 => ⟨M0, M27, M45, M62, M41⟩
  | 17 => ⟨M0, M27, M27, M27, M27⟩
  | 18 => ⟨M0, M27, M53, M62, M49⟩
  | 19 => ⟨M0, M31, M59, M30, M35⟩
  | _ => emptyState

private def layer8 : Nat → State
  | 0 => ⟨M0, M0, M27, M45, M27⟩
  | 1 => ⟨M0, M0, M27, M54, M45⟩
  | 2 => ⟨M0, M0, M15, M23, M39⟩
  | 3 => ⟨M0, M0, M27, M46, M53⟩
  | 4 => ⟨M0, M0, M27, M53, M27⟩
  | 5 => ⟨M0, M0, M27, M47, M51⟩
  | 6 => ⟨M0, M0, M27, M55, M43⟩
  | _ => emptyState

private def layer9 : Nat → State
  | 0 => ⟨M0, M0, M0, M31, M47⟩
  | 1 => ⟨M0, M0, M0, M31, M59⟩
  | 2 => ⟨M0, M0, M0, M63, M27⟩
  | _ => emptyState

private def layer10 : Nat → State
  | 0 => ⟨M0, M0, M0, M0, M63⟩
  | _ => emptyState

private def wits0 : List WitRow := [
  (some (0, 1), some (0, 2), some (3, 2), some (0, 0), some (1, 0), some (2, 0))
]

private def wits1 : List WitRow := [
  (some (0, 3), some (0, 8), some (3, 8), some (0, 0), some (4, 5), some (2, 5)),
  (some (0, 1), some (0, 6), some (3, 6), some (0, 3), some (1, 3), some (2, 3)),
  (some (0, 6), some (0, 2), some (0, 7), some (0, 4), some (1, 4), some (2, 4))
]

private def wits2 : List WitRow := [
  (some (0, 0), some (0, 7), some (3, 7), some (0, 1), some (1, 1), some (2, 1)),
  (some (0, 0), some (0, 4), some (3, 4), some (0, 1), some (1, 1), some (2, 1)),
  (some (0, 6), some (0, 2), some (3, 8), some (0, 5), some (1, 5), some (2, 5)),
  (some (0, 1), some (0, 21), some (3, 21), some (0, 0), some (4, 20), some (2, 20)),
  (some (0, 17), some (0, 14), some (0, 13), some (0, 9), some (0, 2), some (2, 18)),
  (some (0, 20), some (0, 16), some (3, 2), some (1, 1), some (0, 15), some (0, 11)),
  (some (0, 4), some (0, 6), some (0, 0), some (0, 17), some (1, 17), some (2, 17)),
  (some (0, 0), some (3, 8), some (0, 8), some (0, 1), some (1, 1), some (2, 1)),
  (some (0, 21), some (0, 3), some (0, 1), some (0, 12), some (0, 10), some (2, 19))
]

private def wits3 : List WitRow := [
  (some (0, 0), some (0, 9), some (3, 9), some (0, 8), some (1, 8), some (2, 8)),
  (some (0, 8), some (0, 6), some (3, 6), some (0, 1), some (4, 5), some (2, 5)),
  (some (0, 3), some (0, 2), some (3, 4), some (0, 11), some (1, 11), some (2, 11)),
  (some (0, 29), some (0, 10), some (0, 6), some (0, 28), some (0, 21), some (2, 27)),
  (some (0, 9), some (0, 13), some (0, 0), some (0, 7), some (1, 7), some (2, 7)),
  (some (0, 31), some (0, 22), some (0, 16), some (0, 12), some (0, 2), some (2, 32)),
  (some (0, 13), some (0, 3), some (0, 2), some (0, 31), some (1, 31), some (2, 31)),
  (some (0, 9), some (0, 14), some (0, 1), some (0, 7), some (1, 7), some (2, 7)),
  (some (3, 2), some (0, 15), some (0, 4), some (3, 7), some (4, 7), some (5, 7)),
  (some (0, 9), some (0, 18), some (0, 20), some (0, 7), some (1, 7), some (2, 7)),
  (some (0, 41), some (0, 24), some (0, 1), some (0, 33), some (0, 6), some (0, 10)),
  (some (0, 40), some (2, 10), some (4, 10), some (0, 1), some (3, 5), some (0, 5)),
  (some (0, 45), some (0, 1), some (3, 25), some (0, 6), some (0, 10), some (2, 34)),
  (some (0, 39), some (0, 7), some (0, 17), some (3, 26), some (0, 2), some (2, 1)),
  (some (0, 43), some (0, 19), some (0, 7), some (0, 1), some (0, 23), some (0, 2)),
  (some (0, 46), some (1, 10), some (3, 10), some (4, 5), some (0, 5), some (0, 1)),
  (some (0, 44), some (0, 30), some (0, 4), some (0, 37), some (0, 38), some (1, 11)),
  (some (0, 7), some (0, 43), some (0, 39), some (0, 9), some (0, 3), some (2, 42)),
  (some (0, 42), some (0, 35), some (0, 4), some (1, 7), some (0, 11), some (1, 11)),
  (some (0, 36), some (0, 2), some (3, 2), some (1, 6), some (1, 10), some (2, 10)),
  (some (0, 5), some (0, 44), some (3, 3), some (1, 8), some (0, 46), some (0, 40)),
  (some (0, 6), some (0, 29), some (0, 8), some (0, 45), some (0, 41), some (2, 36))
]

private def wits4 : List WitRow := [
  (some (0, 0), some (0, 5), some (3, 5), some (0, 2), some (1, 2), some (2, 2)),
  (some (0, 0), some (0, 3), some (3, 3), some (0, 2), some (1, 2), some (2, 2)),
  (some (0, 6), some (0, 1), some (3, 9), some (0, 8), some (1, 8), some (2, 8)),
  (some (0, 0), some (0, 6), some (0, 1), some (0, 54), some (1, 54), some (2, 54)),
  (some (3, 1), some (0, 1), some (0, 9), some (3, 10), some (4, 10), some (5, 10)),
  (some (0, 51), some (0, 40), some (4, 13), some (1, 2), some (0, 21), some (0, 20)),
  (some (0, 53), some (0, 12), some (0, 2), some (0, 15), some (0, 22), some (2, 43)),
  (some (0, 49), some (0, 23), some (0, 14), some (0, 4), some (1, 11), some (2, 50)),
  (some (0, 2), some (0, 53), some (3, 53), some (0, 0), some (4, 51), some (2, 51)),
  (some (0, 5), some (0, 1), some (0, 0), some (0, 49), some (1, 49), some (2, 49)),
  (some (0, 39), some (0, 7), some (0, 12), some (0, 29), some (0, 27), some (2, 31)),
  (some (0, 54), some (0, 17), some (0, 18), some (0, 11), some (0, 1), some (2, 42)),
  (some (0, 1), some (0, 25), some (0, 32), some (0, 10), some (1, 10), some (2, 10)),
  (some (0, 1), some (0, 0), some (3, 1), some (0, 10), some (1, 10), some (2, 10)),
  (some (0, 1), some (0, 13), some (0, 3), some (0, 10), some (0, 2), some (2, 10)),
  (some (0, 0), some (3, 1), some (0, 1), some (0, 2), some (1, 2), some (2, 2)),
  (some (0, 62), some (0, 10), some (0, 28), some (3, 34), some (0, 1), some (2, 4)),
  (some (0, 69), some (0, 14), some (0, 16), some (0, 55), some (0, 1), some (3, 44)),
  (some (0, 1), some (0, 24), some (0, 4), some (0, 10), some (1, 10), some (0, 8)),
  (some (0, 66), some (0, 19), some (0, 23), some (0, 1), some (0, 38), some (2, 57)),
  (some (0, 0), some (0, 4), some (0, 26), some (0, 2), some (1, 2), some (2, 2)),
  (some (0, 71), some (0, 45), some (4, 37), some (0, 2), some (1, 2), some (0, 7)),
  (some (0, 68), some (0, 30), some (0, 10), some (0, 4), some (0, 33), some (0, 1)),
  (some (0, 1), some (0, 52), some (0, 4), some (0, 10), some (0, 23), some (2, 7)),
  (some (0, 1), some (0, 36), some (0, 3), some (0, 7), some (0, 2), some (2, 47)),
  (some (0, 1), some (3, 35), some (0, 3), some (0, 46), some (0, 2), some (3, 7)),
  (some (3, 1), some (3, 4), some (0, 48), some (3, 14), some (0, 7), some (5, 10)),
  (some (0, 65), some (0, 58), some (3, 1), some (1, 12), some (1, 7), some (0, 70)),
  (some (0, 63), some (0, 1), some (3, 56), some (0, 12), some (0, 7), some (2, 61)),
  (some (0, 12), some (0, 39), some (0, 7), some (0, 63), some (0, 71), some (2, 65)),
  (some (0, 72), some (0, 41), some (0, 1), some (0, 64), some (1, 2), some (2, 67)),
  (some (0, 10), some (0, 68), some (0, 62), some (0, 1), some (0, 6), some (2, 73)),
  (some (0, 73), some (0, 59), some (0, 1), some (0, 2), some (0, 8), some (1, 8)),
  (some (0, 76), some (0, 2), some (1, 8), some (0, 22), some (0, 29), some (2, 15)),
  (some (0, 77), some (1, 2), some (4, 8), some (1, 15), some (0, 22), some (1, 29)),
  (some (0, 74), some (0, 60), some (0, 1), some (0, 2), some (1, 2), some (1, 8)),
  (some (0, 0), some (0, 6), some (3, 6), some (0, 2), some (1, 2), some (0, 7)),
  (some (0, 75), some (1, 2), some (4, 12), some (0, 40), some (1, 3), some (1, 11)),
  (some (0, 78), some (1, 12), some (1, 2), some (0, 11), some (0, 40), some (1, 3)),
  (some (0, 14), some (0, 8), some (0, 69), some (0, 1), some (0, 6), some (0, 0)),
  (some (0, 20), some (2, 39), some (4, 39), some (0, 0), some (3, 51), some (0, 51)),
  (some (0, 22), some (0, 1), some (0, 0), some (0, 76), some (0, 53), some (1, 7)),
  (some (0, 50), some (0, 74), some (3, 1), some (1, 49), some (0, 54), some (1, 54)),
  (some (0, 23), some (0, 66), some (0, 8), some (0, 0), some (0, 1), some (0, 6)),
  (some (0, 40), some (0, 72), some (3, 1), some (0, 75), some (0, 78), some (0, 8)),
  (some (0, 15), some (0, 0), some (3, 1), some (0, 53), some (1, 7), some (2, 77)),
  (some (0, 21), some (1, 39), some (3, 39), some (4, 51), some (0, 51), some (0, 0))
]

private def wits5 : List WitRow := [
  (none, some (0, 1), some (3, 1), some (0, 7), some (1, 7), some (2, 7)),
  (some (0, 2), none, some (3, 0), some (0, 5), some (1, 5), some (2, 5)),
  (some (0, 7), some (0, 8), some (3, 8), none, some (4, 6), some (2, 6)),
  (some (0, 1), some (0, 10), none, some (0, 3), some (1, 3), some (2, 3)),
  (some (0, 1), some (0, 3), none, some (0, 3), some (1, 3), some (2, 3)),
  (some (0, 1), some (0, 2), none, some (0, 3), some (1, 3), some (2, 3)),
  (some (0, 1), some (0, 2), none, some (0, 24), some (1, 24), some (2, 24)),
  (some (0, 23), some (0, 4), some (0, 9), some (0, 15), some (0, 4), none),
  (some (0, 24), some (0, 5), some (0, 12), some (0, 12), none, some (2, 22)),
  (none, some (3, 0), some (0, 0), some (3, 12), some (4, 12), some (5, 12)),
  (some (0, 5), some (0, 18), some (0, 11), some (0, 11), some (1, 12), none),
  (none, some (0, 14), some (0, 19), some (0, 14), some (1, 14), some (2, 11)),
  (some (0, 4), some (0, 13), some (0, 3), some (0, 25), none, some (0, 13)),
  (none, some (0, 9), some (0, 10), some (0, 9), some (1, 14), some (2, 14)),
  (some (3, 9), some (0, 3), some (3, 10), some (0, 3), some (0, 9), none),
  (some (0, 56), none, some (3, 3), some (0, 3), some (1, 3), some (2, 35)),
  (some (3, 4), some (0, 5), some (3, 9), some (3, 9), none, some (3, 31)),
  (some (0, 23), some (0, 4), some (0, 12), some (0, 11), some (1, 5), none),
  (some (0, 5), some (0, 12), some (3, 4), some (0, 14), none, some (3, 4)),
  (some (0, 23), some (0, 4), some (0, 12), some (0, 5), none, some (2, 29)),
  (some (0, 52), some (1, 4), some (5, 4), none, some (2, 6), some (0, 6)),
  (some (0, 50), some (0, 4), some (4, 4), some (0, 6), some (0, 6), none),
  (some (0, 4), some (0, 13), none, some (0, 11), some (0, 8), some (0, 13)),
  (some (0, 4), some (0, 17), some (0, 3), none, some (1, 14), some (2, 4)),
  (none, some (0, 13), some (0, 3), some (0, 4), some (0, 3), some (2, 9)),
  (none, some (0, 20), some (0, 11), some (0, 11), some (1, 14), some (2, 4)),
  (some (0, 0), none, some (0, 16), some (3, 3), some (4, 3), some (0, 3)),
  (some (1, 4), none, some (4, 28), some (0, 3), some (0, 13), some (0, 4)),
  (some (3, 9), some (3, 4), some (0, 5), some (3, 41), none, some (2, 3)),
  (none, some (0, 4), some (0, 12), some (0, 12), some (0, 4), some (2, 48)),
  (some (0, 23), some (0, 5), some (0, 9), none, some (0, 27), some (2, 5)),
  (some (0, 49), some (0, 30), none, some (1, 13), some (1, 4), some (0, 47)),
  (some (0, 0), some (0, 11), none, some (0, 3), some (1, 3), some (2, 3)),
  (none, some (1, 4), some (0, 11), some (0, 11), some (1, 12), some (1, 4)),
  (none, some (3, 11), some (3, 14), some (3, 11), some (0, 0), some (0, 0)),
  (none, some (3, 3), some (3, 13), some (0, 44), some (3, 0), some (3, 8)),
  (none, some (0, 4), some (1, 3), some (0, 9), some (0, 4), some (2, 38)),
  (some (0, 3), some (1, 3), none, some (3, 3), some (1, 3), some (0, 0)),
  (some (0, 2), some (0, 43), none, some (0, 3), some (0, 3), some (0, 4)),
  (some (0, 7), some (0, 23), some (3, 3), none, some (1, 4), some (2, 49)),
  (some (0, 54), none, some (3, 3), some (0, 42), some (1, 10), some (1, 4)),
  (some (0, 53), some (0, 21), none, some (0, 46), some (1, 8), some (2, 45)),
  (some (0, 53), some (0, 21), none, some (0, 3), some (0, 5), some (0, 4)),
  (none, some (0, 4), some (3, 9), some (1, 8), some (0, 4), some (1, 4)),
  (some (3, 3), none, some (3, 3), some (3, 3), some (1, 3), some (3, 0)),
  (some (0, 2), some (0, 26), none, some (0, 3), some (1, 3), some (2, 33)),
  (some (0, 0), some (0, 3), some (3, 10), some (0, 3), some (4, 6), none),
  (some (0, 4), some (2, 36), some (2, 3), some (1, 13), some (1, 4), none),
  (none, some (3, 3), some (3, 13), some (3, 11), some (0, 0), some (3, 3)),
  (some (0, 3), some (0, 4), some (3, 9), some (0, 1), none, some (2, 58)),
  (some (0, 58), none, some (3, 3), some (1, 3), some (0, 4), some (1, 4)),
  (some (0, 6), some (0, 54), none, some (1, 7), some (0, 50), some (0, 52)),
  (none, some (0, 5), some (0, 3), some (0, 4), some (0, 3), some (0, 37)),
  (some (0, 8), some (0, 4), some (0, 7), some (0, 56), some (0, 4), none),
  (some (0, 7), some (0, 23), some (0, 5), none, some (0, 2), some (2, 53)),
  (none, some (3, 32), some (0, 0), some (3, 10), some (0, 0), some (0, 0)),
  (none, some (3, 34), some (0, 0), some (0, 40), some (3, 0), some (0, 0)),
  (none, some (0, 4), some (0, 0), some (0, 9), some (0, 4), some (1, 21)),
  (none, some (1, 4), some (0, 0), some (1, 3), some (1, 9), some (1, 4)),
  (some (0, 51), some (0, 39), none, some (0, 3), some (1, 3), some (1, 5)),
  (some (0, 55), some (0, 22), none, some (0, 8), some (1, 3), some (2, 57)),
  (some (0, 1), some (1, 3), some (0, 0), some (0, 4), none, some (0, 6)),
  (some (0, 3), some (3, 3), some (3, 9), none, some (0, 2), some (0, 0)),
  (some (0, 2), some (0, 1), none, some (0, 4), some (0, 1), some (0, 1)),
  (some (0, 1), some (0, 3), some (0, 0), none, some (0, 3), some (0, 6)),
  (some (1, 13), none, some (0, 2), some (1, 4), some (0, 2), some (0, 4)),
  (some (0, 7), some (0, 23), some (3, 3), some (0, 1), some (0, 2), none),
  (some (0, 4), some (1, 21), some (0, 3), none, some (0, 3), some (0, 6)),
  (some (0, 7), some (0, 23), some (3, 3), some (0, 1), none, some (0, 2)),
  (some (3, 8), some (0, 7), some (3, 4), none, some (0, 2), some (0, 3)),
  (some (0, 4), some (1, 57), some (0, 3), some (1, 4), none, some (1, 6)),
  (none, some (0, 2), some (4, 3), some (0, 1), some (0, 4), some (0, 2)),
  (none, some (0, 53), some (0, 0), some (0, 1), some (0, 1), some (0, 4)),
  (none, some (0, 51), some (0, 0), some (0, 4), some (0, 1), some (2, 21)),
  (none, some (0, 55), some (0, 0), some (0, 1), some (1, 4), some (0, 2)),
  (some (1, 7), some (0, 1), some (0, 2), some (0, 3), some (0, 1), none),
  (some (0, 2), some (1, 4), some (0, 0), some (0, 4), none, some (1, 4)),
  (some (0, 7), some (0, 1), some (0, 2), some (0, 7), some (0, 2), none),
  (some (0, 2), some (0, 4), some (0, 0), none, some (0, 4), some (0, 1))
]

private def wits6 : List WitRow := [
  (none, some (0, 3), none, some (1, 2), some (0, 2), some (0, 2)),
  (none, some (0, 3), none, some (0, 17), some (1, 17), some (2, 17)),
  (some (0, 3), none, none, some (4, 15), some (5, 15), some (3, 15)),
  (some (0, 17), some (5, 1), none, none, some (5, 1), some (0, 1)),
  (some (2, 14), none, some (4, 6), some (5, 10), some (5, 0), none),
  (some (4, 15), none, some (4, 2), some (4, 2), none, some (4, 15)),
  (some (0, 17), some (2, 1), some (1, 1), none, none, some (0, 5)),
  (none, some (2, 17), some (4, 17), none, some (4, 17), some (2, 17)),
  (some (2, 17), some (5, 4), none, none, some (5, 4), some (2, 17)),
  (none, some (5, 6), some (4, 7), some (4, 11), some (5, 0), none),
  (some (2, 0), some (5, 9), none, some (5, 1), none, some (3, 1)),
  (some (1, 0), some (5, 1), none, some (4, 4), some (5, 1), none),
  (none, some (4, 2), some (4, 8), some (4, 11), none, some (0, 6)),
  (none, some (5, 13), some (5, 1), some (4, 0), none, some (2, 19)),
  (none, some (5, 16), some (4, 12), some (4, 12), some (5, 2), none),
  (none, some (5, 0), some (5, 13), some (5, 13), none, none),
  (none, none, some (1, 7), some (1, 1), none, some (0, 1)),
  (none, some (5, 18), some (5, 1), none, none, some (3, 2)),
  (none, some (5, 11), some (5, 1), none, some (5, 11), none),
  (none, some (4, 8), none, some (5, 1), none, some (4, 1)),
  (none, some (4, 2), some (5, 1), none, some (5, 1), some (3, 0)),
  (some (0, 0), some (2, 14), none, none, some (5, 0), none),
  (some (0, 0), some (0, 14), none, some (1, 0), none, none),
  (some (0, 0), some (2, 14), none, none, some (5, 0), none),
  (some (0, 0), some (0, 14), none, none, none, some (0, 0)),
  (some (1, 0), none, some (5, 1), some (5, 1), none, none),
  (none, some (5, 0), none, some (0, 0), none, none),
  (none, some (3, 0), none, none, some (5, 1), none),
  (some (0, 0), some (3, 0), none, none, some (0, 0), none),
  (none, some (2, 0), none, some (2, 2), none, none),
  (none, some (0, 0), none, none, some (0, 2), none),
  (some (3, 0), none, some (2, 0), none, some (3, 1), none),
  (none, some (1, 0), some (4, 0), some (1, 1), none, none),
  (none, some (2, 0), none, none, some (0, 0), none),
  (none, some (1, 0), some (4, 0), none, none, some (0, 0)),
  (none, none, some (0, 1), none, some (0, 0), some (0, 0)),
  (none, some (3, 0), some (0, 0), none, none, some (3, 2)),
  (none, some (4, 0), some (0, 0), none, none, some (1, 2)),
  (none, some (1, 0), none, some (4, 1), none, none),
  (some (0, 0), some (0, 14), none, none, none, some (0, 0)),
  (none, some (1, 1), none, some (1, 1), some (0, 0), none),
  (none, some (1, 0), some (4, 0), none, some (0, 0), none),
  (none, none, some (0, 1), some (1, 1), none, some (0, 0)),
  (none, some (3, 0), none, none, none, some (2, 0)),
  (none, some (1, 1), none, some (1, 1), none, some (0, 0)),
  (some (0, 0), none, none, none, some (0, 0), some (0, 0)),
  (none, some (0, 0), none, none, some (0, 0), some (0, 0)),
  (some (0, 0), none, none, some (0, 0), none, some (1, 0)),
  (none, some (0, 0), none, some (0, 0), none, some (0, 0)),
  (some (0, 0), none, none, none, none, some (0, 0)),
  (none, none, none, some (0, 0), some (0, 0), none),
  (none, some (0, 0), none, some (0, 0), none, none),
  (some (0, 0), none, none, none, some (0, 0), some (0, 0)),
  (none, some (0, 0), none, none, none, some (0, 0)),
  (some (0, 0), none, none, none, some (0, 0), none),
  (none, some (0, 0), none, none, some (0, 0), none),
  (none, none, some (0, 0), some (0, 0), none, none),
  (none, some (0, 0), none, none, some (0, 0), some (0, 0)),
  (some (0, 0), none, none, some (1, 0), none, none)
]

private def wits7 : List WitRow := [
  (some (2, 0), some (5, 3), none, none, some (5, 3), some (2, 0)),
  (some (0, 0), none, some (5, 4), some (0, 0), some (5, 4), none),
  (none, some (5, 2), none, none, some (5, 1), some (3, 1)),
  (none, none, none, some (0, 0), some (0, 0), some (0, 0)),
  (some (0, 0), none, some (5, 0), some (5, 0), none, none),
  (some (0, 0), some (0, 0), some (0, 0), none, none, none),
  (none, some (1, 1), none, none, some (5, 1), some (3, 1)),
  (none, none, some (1, 2), none, some (1, 0), some (3, 0)),
  (none, none, some (5, 1), none, some (5, 0), some (3, 0)),
  (none, none, some (5, 5), some (4, 4), none, some (0, 0)),
  (none, some (5, 3), none, none, none, some (5, 3)),
  (none, some (1, 3), some (5, 1), none, some (5, 6), none),
  (none, none, some (5, 0), some (3, 0), some (5, 4), none),
  (none, some (5, 0), some (5, 3), none, none, some (0, 0)),
  (some (0, 0), none, none, none, none, some (4, 0)),
  (some (0, 0), none, none, none, none, some (0, 0)),
  (none, some (3, 0), some (3, 1), none, some (5, 1), none),
  (none, some (0, 0), none, none, none, some (0, 0)),
  (none, some (3, 0), some (5, 1), some (2, 1), none, none),
  (none, some (0, 1), none, some (1, 0), some (2, 0), none)
]

private def wits8 : List WitRow := [
  (none, some (2, 1), none, none, none, some (2, 1)),
  (none, none, some (5, 0), none, some (5, 0), none),
  (none, none, none, some (0, 0), some (0, 0), none),
  (none, none, some (0, 0), some (5, 2), none, none),
  (none, some (0, 2), none, none, none, some (0, 0)),
  (none, some (2, 0), none, some (0, 0), none, none),
  (none, some (0, 0), none, none, some (1, 1), none)
]

private def wits9 : List WitRow := [
  (none, none, none, none, some (0, 0), none),
  (none, some (0, 0), none, none, none, none),
  (none, some (0, 0), none, none, none, some (0, 0))
]

private theorem chk0 : checkLayerAux layer0 3 layer1 0 wits0 = true := by decide
private theorem chk1 : checkLayerAux layer1 9 layer2 0 wits1 = true := by decide
private theorem chk2 : checkLayerAux layer2 22 layer3 0 wits2 = true := by decide
private theorem chk3 : checkLayerAux layer3 47 layer4 0 wits3 = true := by decide
private theorem chk4 : checkLayerAux layer4 79 layer5 0 wits4 = true := by decide
private theorem chk5 : checkLayerAux layer5 59 layer6 0 wits5 = true := by decide
private theorem chk6 : checkLayerAux layer6 20 layer7 0 wits6 = true := by decide
private theorem chk7 : checkLayerAux layer7 7 layer8 0 wits7 = true := by decide
private theorem chk8 : checkLayerAux layer8 3 layer9 0 wits8 = true := by decide
private theorem chk9 : checkLayerAux layer9 1 layer10 0 wits9 = true := by decide


private theorem olson_s3 (a : Fin 11 → Fin 6) : HasProd a 11 6 0 := by
  have h0 : HasProd a 11 6 0 ∨ ∃ k : Fin 6, ∃ idx, idx < 1 ∧ Valid (s3Aut k ∘ a) 0 (layer0 idx) := by
    right
    refine ⟨0, 0, by decide, ?_⟩
    refine ⟨fun g h => ?_, fun g h => ?_, fun g h => ?_, fun g h => ?_, fun g h => ?_⟩
    all_goals (fin_cases g <;> simp [layer0, M0, Mask.get] at h)
  have h1 := advance_layer (by rfl : wits0.length = 1) chk0 (by decide : 0 < 11) h0
  have h2 := advance_layer (by rfl : wits1.length = 3) chk1 (by decide : 1 < 11) h1
  have h3 := advance_layer (by rfl : wits2.length = 9) chk2 (by decide : 2 < 11) h2
  have h4 := advance_layer (by rfl : wits3.length = 22) chk3 (by decide : 3 < 11) h3
  have h5 := advance_layer (by rfl : wits4.length = 47) chk4 (by decide : 4 < 11) h4
  have h6 := advance_layer (by rfl : wits5.length = 79) chk5 (by decide : 5 < 11) h5
  have h7 := advance_layer (by rfl : wits6.length = 59) chk6 (by decide : 6 < 11) h6
  have h8 := advance_layer (by rfl : wits7.length = 20) chk7 (by decide : 7 < 11) h7
  have h9 := advance_layer (by rfl : wits8.length = 7) chk8 (by decide : 8 < 11) h8
  have h10 := advance_layer (by rfl : wits9.length = 3) chk9 (by decide : 9 < 11) h9
  rcases h10 with hwin | ⟨k, idx, hidx, hv⟩
  · exact hwin
  · have hidx0 : idx = 0 := by omega
    subst hidx0
    have hwin : (layer10 0).m5.win (s3Aut k (a ⟨10, by decide⟩)) = true := by
      generalize s3Aut k (a ⟨10, by decide⟩) = x
      fin_cases x <;> rfl
    exact win_of_valid (by decide : 10 < 11) hv hwin

private lemma map_foldl_s3Mul {G : Type} [Group G] (e : Fin 6 ≃ G)
    (hemul : ∀ x y : Fin 6, e (s3Mul x y) = e x * e y)
    (l : List (Fin 6)) (acc : Fin 6) :
    e (l.foldl s3Mul acc) = e acc * (l.map e).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, hemul, mul_assoc]

theorem main : OMA.R_opg_olsons_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro G _ _ hcard hnc _ a _
  obtain ⟨e, he0, hemul⟩ := exists_s3_equiv G hcard hnc
  obtain ⟨j, hsm, _, hprod⟩ := olson_s3 (fun i => e.symm (a i))
  refine ⟨j, hsm, ?_⟩
  have h1 := congrArg e hprod
  rw [map_foldl_s3Mul e hemul, he0, one_mul] at h1
  have h2 : (List.ofFn fun i => e.symm (a (j i))).map e = List.ofFn fun i => a (j i) := by
    simp
  rwa [h2] at h1

end OMA.P_opg_olsons_conjecture_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_opg_olsons_conjecture_R1_H2_R1_H1_R1.H1 :=
  OMA.P_opg_olsons_conjecture_R1_H2_R1_H1_R1_H1.main
