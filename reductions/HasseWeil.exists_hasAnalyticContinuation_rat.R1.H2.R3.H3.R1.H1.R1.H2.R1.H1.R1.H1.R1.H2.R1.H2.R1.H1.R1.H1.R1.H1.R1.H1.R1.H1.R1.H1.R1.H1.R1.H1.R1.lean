import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  let n := Nat.card Gal(L/K)
  ∃ (N : ℕ) (A : Type) (_ : CommGroup A) (_ : Finite A) (r : Ideal (𝓞 K) → A),
    0 < N ∧ Nat.card A = n ∧
    let good := fun P : Ideal (𝓞 K) => Prime P ∧ P.absNorm.Coprime N
    Subgroup.closure (r '' {P | good P}) = ⊤ ∧
    (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 → (∀ e : K →+* ℝ, 0 < e (x : K)) →
      ((normalizedFactors (span {x})).map r).prod = 1) ∧
    ∀ P, good P → ∀ m : ℕ, 1 < m → m.Coprime N → m.Coprime P.absNorm →
      (∀ k : ℕ, P.absNorm ^ k ≡ 1 [MOD m] → n ∣ k) →
    ∃ B : ℕ, 0 < B ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime B →
      ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] → r Q = r P ^ k

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∃ d : ℕ, 0 < d ∧ ∀ (m t u v : ℕ), 0 < m → 0 < t → m.Coprime t →
    m.Coprime d → t.Coprime d → u.Coprime m → v.Coprime t →
    ∀ (g : Gal(L/K)) (B : ℕ), 0 < B →
    ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q.absNorm.Coprime B ∧
      ∃ i : ℕ, i.Coprime (Nat.card Gal(L/K)) ∧ a Q = g ^ i ∧
        Q.absNorm ≡ u ^ i [MOD m] ∧ Q.absNorm ≡ v ^ i [MOD t]

def H3 : Prop :=
  ∀ (q n B : ℕ), 1 < q → 0 < n → 0 < B →
    ∃ m : ℕ, 1 < m ∧ m.Coprime B ∧ m.Coprime q ∧ ∀ k : ℕ, q ^ k ≡ 1 [MOD m] → n ∣ k

def H4 : Prop :=
  ∀ (I G A : Type) [Group G] [Finite G] [CommGroup A] [Finite A],
    Nat.card A = Nat.card G → ∀ (a : I → G) (r : I → A) (good : I → Prop) (P : I),
    Subgroup.closure (r '' {x | good x}) = ⊤ →
    (∀ x, good x → ∃ k i : ℕ, a x = a P ^ k ∧ i.Coprime (Nat.card G) ∧
       r x ^ i = (r P ^ k) ^ i) →
    ∀ (θ : G →* ℂ) (s : Multiset I), (∀ x ∈ s, good x) → (s.map r).prod = 1 →
      (s.map (fun x => θ (a x))).prod = 1

private lemma coprime_span {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {N : ℕ} (ha : (N : 𝓞 K) ∣ a - 1) : (absNorm (span {a})).Coprime N := by
  by_contra h
  obtain ⟨p, hp, hd, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨Q, hQ, hu, hdQ⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hd
  have hpQ : (p : ℤ) ∈ Q.under ℤ := by
    rw [hu]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_under] at hpQ
  have hpQ' : (p : 𝓞 K) ∈ Q := by simpa only [map_natCast] using hpQ
  have hNQ := Q.mem_of_dvd (Nat.cast_dvd_cast hpN) hpQ'
  have haQ : a ∈ Q := Ideal.dvd_iff_le.mp hdQ (Ideal.mem_span_singleton_self a)
  have hone := Q.sub_mem haQ (Q.mem_of_dvd ha hNQ)
  rw [sub_sub_cancel] at hone
  exact hQ.isPrime.one_notMem hone

private lemma norm_gt {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Prime P) : 1 < P.absNorm := by
  have h₀ := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
  have h₁ : P.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr
    (fun e => hP.not_isUnit (Ideal.isUnit_iff.mpr e))
  omega

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro index density aux compare K L _ _ _ _ _ _ _ a ha θ
  let G := Gal(L/K)
  let n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  obtain ⟨N, A, cA, fA, r, hN, hcard, hgen, hprod, htest⟩ := index K L a ha
  obtain ⟨d, hd, hprime⟩ := density K L a ha
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  obtain ⟨P, hP, hPN, i, hi, hp, _, _⟩ :=
    hprime 1 1 1 1 one_pos one_pos (by simp) (by simp) (by simp) (by simp) (by simp) g N hN
  obtain ⟨j, hj⟩ :=
    exists_pow_eq_self_of_coprime (x := g) (hi.of_dvd_right (orderOf_dvd_natCard g))
  have hpg : a P ^ j = g := by rw [hp]; exact hj
  obtain ⟨m, hm, hmc, hmp, hper⟩ :=
    aux P.absNorm n (N * d) (norm_gt hP) hn (Nat.mul_pos hN hd)
  obtain ⟨hmN, hmd⟩ := Nat.coprime_mul_iff_right.mp hmc
  obtain ⟨B, hB, hcmp⟩ := htest P ⟨hP, hPN⟩ m hm hmN hmp hper
  let good := fun Q : Ideal (𝓞 K) => Prime Q ∧ Q.absNorm.Coprime N
  have bridge (Q : Ideal (𝓞 K)) (hq : good Q) :
      ∃ k u : ℕ, a Q = a P ^ k ∧ u.Coprime n ∧ r Q ^ u = (r P ^ k) ^ u := by
    obtain ⟨k₀, hk₀⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (a Q))
    let k := j * k₀
    have hk : a Q = a P ^ k := by unfold k; rw [pow_mul, hpg, hk₀]
    obtain ⟨t, ht, htc, htq, htp⟩ :=
      aux Q.absNorm n (N * d * m) (norm_gt hq.1) hn
        (Nat.mul_pos (Nat.mul_pos hN hd) (by omega))
    obtain ⟨htnd, htm⟩ := Nat.coprime_mul_iff_right.mp htc
    obtain ⟨htN, htd⟩ := Nat.coprime_mul_iff_right.mp htnd
    obtain ⟨C, hC, hcmp'⟩ := htest Q hq t ht htN htq htp
    obtain ⟨R, hR, hbc, u, hu, hf, hmR, htR⟩ :=
      hprime m t (P.absNorm ^ k) Q.absNorm (by omega) (by omega) htm.symm
        hmd htd (hmp.symm.pow_left k) htq.symm (a Q) (B * C) (Nat.mul_pos hB hC)
    obtain ⟨hRB, hRC⟩ := Nat.coprime_mul_iff_right.mp hbc
    refine ⟨k, u, hk, hu, ?_⟩
    rw [← hcmp' R hR hRC u hf htR, ← pow_mul]
    exact hcmp R hR hRB (k * u) (by rw [pow_mul, ← hk, hf]) (by rw [pow_mul]; exact hmR)
  refine ⟨N, hN, ?_⟩
  intro x hx hdx he
  refine compare _ G A hcard a r good P hgen bridge θ _ ?_ (hprod x hx hdx he)
  intro Q hQ
  exact ⟨prime_of_normalized_factor Q hQ,
    (coprime_span hdx).of_dvd_left (Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hQ)))⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
