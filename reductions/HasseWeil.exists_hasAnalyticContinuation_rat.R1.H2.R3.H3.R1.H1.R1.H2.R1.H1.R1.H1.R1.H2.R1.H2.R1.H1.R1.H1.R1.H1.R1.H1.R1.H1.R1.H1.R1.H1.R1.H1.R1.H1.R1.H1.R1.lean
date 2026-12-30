import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Apache-2.0. Adapted the signed ideal and inertia conditions for this comparison.
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean
/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open NumberField NumberField.InfinitePlace Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M],
  IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
    (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔
      ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥)) ∧
    ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ →
    let V : Finset {v : InfinitePlace K // v.IsReal} :=
      Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex
    let s := fun a : 𝓞 K => a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ V, 0 < embedding_of_isReal v.2 (a : K)
    let t := fun A : Ideal (𝓞 M) => A ≠ ⊥ ∧ IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M)))
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (f : Ideal (𝓞 K) → G),
      Nat.card Gal(M/K) ≤ Nat.card G ∧ Function.Surjective f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (∀ I J, I ≠ 0 → J ≠ 0 → f (I * J) = f I * f J) ∧
      (∀ P, Prime P → ¬ IsCoprime P m → f P = 1) ∧
      (∀ a, s a → f (Ideal.span {a}) = 1) ∧
      ∀ J, t J → Ideal.relNorm (𝓞 K) J ≠ ⊥ → IsCoprime (Ideal.relNorm (𝓞 K) J) m →
        f (Ideal.relNorm (𝓞 K) J) = 1

def H2 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (B : ℕ), 0 < B →
    ∀ (G : Type) [CommGroup G] [Finite G] (f : Ideal (𝓞 F) → G),
    f 1 = 1 →
    (∀ I J : Ideal (𝓞 F), I ≠ 0 → J ≠ 0 → I.absNorm.Coprime B → J.absNorm.Coprime B →
      f (I * J) = f I * f J) →
    (∀ x : 𝓞 F, x ≠ 0 → x - 1 ∈ Ideal.span {(B : 𝓞 F)} → (∀ e : F →+* ℝ, 0 < e (x : F)) →
      f (Ideal.span {x}) = 1) →
    (∀ J : Ideal (𝓞 E), J.IsMaximal → Prime (Ideal.relNorm (𝓞 F) J) →
      J.absNorm.Coprime B → f (Ideal.relNorm (𝓞 F) J) = 1) →
    ∃ H : Subgroup G, Nat.card H ≤ Nat.card Gal(E/F) ∧
      ∀ I : Ideal (𝓞 F), I ≠ 0 → I.absNorm.Coprime B → f I ∈ H

def H3 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
    (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∃ b : Ideal (𝓞 K), b ≠ ⊥ ∧ ∀ N : ℕ, 0 < N → Ideal.span {(N : 𝓞 K)} ≤ b →
    ∀ P : Ideal (𝓞 K), Prime P → P.absNorm.Coprime N →
    ∀ m : ℕ, 1 < m → m.Coprime N → m.Coprime P.absNorm →
    (∀ k : ℕ, P.absNorm ^ k ≡ 1 [MOD m] → Nat.card Gal(L/K) ∣ k) →
    ∃ (F D E : Type) (_ : Field F) (_ : NumberField F) (_ : Field D) (_ : NumberField D)
      (_ : Field E) (_ : NumberField E) (_ : Algebra K F) (_ : Algebra F D)
      (_ : Algebra F E) (_ : IsGalois F D) (_ : IsCyclic Gal(D/F)) (_ : IsGalois F E),
      Nat.card Gal(D/F) ∣ Nat.card Gal(L/K) ∧
      (∀ y : (ZMod m)ˣ, (y : ZMod m) = P.absNorm →
        Nat.card Gal(E/F) ≤ Nat.card Gal(D/F) * orderOf y) ∧
      (∀ R : Ideal (𝓞 F), R.IsMaximal → (∃ J : Ideal (𝓞 D), J.IsMaximal ∧ J.under (𝓞 F) = R ∧ J.inertia Gal(D/F) ≠ ⊥) →
        R.absNorm.Coprime P.absNorm) ∧
      (∀ J : Ideal (𝓞 E), J.IsMaximal → Prime (Ideal.relNorm (𝓞 F) J) →
        J.absNorm.Coprime (N*m) →
        (∃ U : Ideal (𝓞 L), Ideal.relNorm (𝓞 K) U = Ideal.relNorm (𝓞 K) (Ideal.relNorm (𝓞 F) J)) ∧
        (∃ V : Ideal (𝓞 D), Ideal.relNorm (𝓞 F) V = Ideal.relNorm (𝓞 F) J) ∧
        (J.absNorm : ZMod m) = 1) ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime (N*m) →
        ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] →
          ∃ J : Ideal (𝓞 D), Ideal.relNorm (𝓞 K) (Ideal.relNorm (𝓞 F) J) = Q

def H4 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (N m : ℕ) (x : 𝓞 F), x ≠ 0 → x - 1 ∈ Ideal.span {((N*m : ℕ) : 𝓞 F)} →
    (∀ e : F →+* ℝ, 0 < e (x : F)) →
    let y := Algebra.intNorm (𝓞 K) (𝓞 F) x
    y ≠ 0 ∧ y - 1 ∈ Ideal.span {(N : 𝓞 K)} ∧ (∀ e : K →+* ℝ, 0 < e (y : K)) ∧
      ((Ideal.span {x}).absNorm : ZMod m) = 1

/-- A cyclic factor on both sides of the surjection scales the two
cardinality bounds equally and leaves the comparison witnesses intact. -/
theorem padDiagram {K : Type} [Field K] [NumberField K]
    {A U : Type} [CommGroup A] [Group U]
    {r : Ideal (𝓞 K) → A} {a : Ideal (𝓞 K) → U}
    {P : Ideal (𝓞 K)} {m h n : ℕ} (hn : 0 < n) (hd : h ∣ n)
    (small :
    ∃ (B : ℕ) (X T : Type) (_ : CommGroup X) (_ : Finite X) (_ : CommGroup T)
      (_ : Finite T) (ρ : X →* A) (π : X →* T) (z : X →* (ZMod m)ˣ) (c : X),
      0 < B ∧ h ≤ Nat.card T ∧ Nat.card X ≤ h * orderOf (z c) ∧ Function.Surjective π ∧
      π c = 1 ∧ ρ c = r P ∧ (z c : ZMod m) = P.absNorm ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime B →
        ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] →
        ∃ x : X, π x = 1 ∧ ρ x = r Q ∧ (z x : ZMod m) = Q.absNorm) :
    ∃ (B : ℕ) (X T : Type) (_ : CommGroup X) (_ : Finite X) (_ : CommGroup T)
      (_ : Finite T) (ρ : X →* A) (π : X →* T) (z : X →* (ZMod m)ˣ) (c : X),
      0 < B ∧ n ≤ Nat.card T ∧ Nat.card X ≤ n * orderOf (z c) ∧ Function.Surjective π ∧
      π c = 1 ∧ ρ c = r P ∧ (z c : ZMod m) = P.absNorm ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime B →
        ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] →
        ∃ x : X, π x = 1 ∧ ρ x = r Q ∧ (z x : ZMod m) = Q.absNorm := by
  classical
  obtain ⟨d, rfl⟩ := hd
  haveI : NeZero d := ⟨fun he => by rw [he, mul_zero] at hn; exact (lt_irrefl 0) hn⟩
  let W := Multiplicative (ZMod d)
  have hw : Nat.card W = d := by
    change Nat.card (ZMod d) = d
    rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨B, X, T, gX, fX, gT, fT, ρ, π, z, c, hB, ht, hx, hs, hc, hr, hz, hq⟩ := small
  let ρ' : X × W →* A := ρ.comp (MonoidHom.fst _ _)
  let z' : X × W →* (ZMod m)ˣ := z.comp (MonoidHom.fst _ _)
  let π' : X × W →* T × W :=
    { toFun := fun y => (π y.1, y.2)
      map_one' := Prod.ext (map_one π) rfl
      map_mul' := fun y t => Prod.ext (map_mul π y.1 t.1) rfl }
  refine ⟨B, X × W, T × W, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ', π', z', (c, 1), hB, ?_, ?_, ?_, Prod.ext hc rfl, hr, hz, ?_⟩
  · rw [Nat.card_prod, hw]
    exact Nat.mul_le_mul_right d ht
  · change Nat.card (X × W) ≤ h * d * orderOf (z c)
    rw [Nat.card_prod, hw, mul_right_comm h d]
    exact Nat.mul_le_mul_right d hx
  · rintro ⟨t, w⟩
    obtain ⟨x, he⟩ := hs t
    exact ⟨(x, w), Prod.ext he rfl⟩
  · intro Q hp hb k ha hm
    obtain ⟨x, he, hu, hv⟩ := hq Q hp hb k ha hm
    exact ⟨(x, 1), Prod.ext he rfl, hu, hv⟩


section
variable {K : Type} [Field K] [NumberField K] {A : Type} [CommGroup A]

theorem rational_support {N : ℕ} (hN : 0 < N) {P : Ideal (𝓞 K)} (hp : Prime P)
    (hc : IsCoprime P (Ideal.span {(N : 𝓞 K)})) : P.absNorm.Coprime N := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  obtain ⟨p, n, hn, hmem, hpr, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [he, Nat.coprime_pow_left_iff hn, hpr.coprime_iff_not_dvd]
  rintro ⟨k, rfl⟩
  apply hp.not_unit
  apply hc.isUnit_of_dvd
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
  exact P.mul_mem_right _ hmem

lemma goodCover {N : ℕ} (hn : 0 < N) (f : Ideal (𝓞 K) → A)
    (hs : Function.Surjective f) (hz : f 0 = 1) (ho : f 1 = 1)
    (hm : ∀ I J, I ≠ 0 → J ≠ 0 → f (I*J) = f I * f J)
    (hb : ∀ P, Prime P → ¬ IsCoprime P (Ideal.span {(N : 𝓞 K)}) → f P = 1) :
    ∀ g, ∃ I : Ideal (𝓞 K), I ≠ 0 ∧ I.absNorm.Coprime N ∧ f I = g := by
  intro g
  obtain ⟨I,rfl⟩ := hs g
  refine induction_on_prime I ?_ ?_ ?_
  · exact ⟨1,one_ne_zero,by rw [map_one]; exact Nat.coprime_one_left _,ho.trans hz.symm⟩
  · intro J hj
    rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm]
    exact ⟨1,one_ne_zero,by rw [map_one]; exact Nat.coprime_one_left _,rfl⟩
  intro J P hj hp ih
  obtain ⟨U,hu,huN,eu⟩ := ih
  rw [hm P J hp.ne_zero hj]
  by_cases hc : IsCoprime P (Ideal.span {(N : 𝓞 K)})
  · refine ⟨P * U, mul_ne_zero hp.ne_zero hu, ?_, ?_⟩
    · rw [map_mul, Nat.coprime_mul_iff_left]
      exact ⟨rational_support hn hp hc, huN⟩
    rw [hm P U hp.ne_zero hu, eu]
  rw [hb P hp hc,one_mul]
  exact ⟨U,hu,huN,eu⟩

lemma factors (f : Ideal (𝓞 K) → A) (hz : f 0 = 1) (ho : f 1 = 1)
    (hm : ∀ I J, I ≠ 0 → J ≠ 0 → f (I*J) = f I * f J) (I : Ideal (𝓞 K)) :
    ((normalizedFactors I).map f).prod = f I := by
  refine induction_on_prime I ?_ ?_ ?_
  · rw [normalizedFactors_zero, Multiset.map_zero, Multiset.prod_zero, hz]
  · intro J hj
    have he : J = 1 := (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm
    rw [he, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero, ho]
  intro J P hj hp ih
  have hfac : normalizedFactors P = {P} := by
    simpa only [Multiset.prod_singleton] using
      (normalizedFactors_prod_of_prime (m := {P}) (by simpa using hp))
  rw [normalizedFactors_mul hp.ne_zero hj, hfac, Multiset.map_add, Multiset.prod_add,
    Multiset.map_singleton, Multiset.prod_singleton, ih, hm _ _ hp.ne_zero hj]


end
section
variable {F : Type} [Field F] [NumberField F]

lemma coprime_modulus {I : Ideal (𝓞 F)} {B : ℕ} (h : I.absNorm.Coprime B) :
    IsCoprime I (Ideal.span {(B : 𝓞 F)}) := by
  obtain ⟨u, v, he⟩ := h.cast (R := 𝓞 F)
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_, I.mul_mem_left u I.absNorm_mem, _, (Ideal.span {(B : 𝓞 F)}).mul_mem_left v
      (Ideal.mem_span_singleton_self _), he⟩

lemma norm_coprime {K : Type} [Field K] [NumberField K] [Algebra K F]
    {J : Ideal (𝓞 F)} {M : Ideal (𝓞 K)}
    (hc : IsCoprime (Ideal.relNorm (𝓞 K) J) M) :
    IsCoprime J (M.map (algebraMap (𝓞 K) (𝓞 F))) := by
  obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.mp hc
  let i := algebraMap (𝓞 K) (𝓞 F)
  refine Ideal.isCoprime_iff_exists.mpr ⟨i x, Ideal.relNorm_le_comap (𝓞 K) J hx,
    i y, Ideal.mem_map_of_mem i hy, ?_⟩
  rw [← map_add, e, map_one]

end

lemma killNorm {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {G : Type} [CommGroup G] {N : ℕ}
    (f : Ideal (𝓞 K) → G)
    (hn : ∀ J, (J ≠ ⊥ ∧ IsCoprime J ((Ideal.span {(N : 𝓞 K)}).map (algebraMap (𝓞 K) (𝓞 L)))) →
      Ideal.relNorm (𝓞 K) J ≠ ⊥ → IsCoprime (Ideal.relNorm (𝓞 K) J) (Ideal.span {(N : 𝓞 K)}) →
      f (Ideal.relNorm (𝓞 K) J) = 1)
    (J : Ideal (𝓞 L)) (hj : Ideal.relNorm (𝓞 K) J ≠ 0)
    (hc : (Ideal.relNorm (𝓞 K) J).absNorm.Coprime N) : f (Ideal.relNorm (𝓞 K) J) = 1 := by
  have h := coprime_modulus hc
  exact hn J ⟨Ideal.relNorm_eq_bot_iff.not.mp hj, norm_coprime h⟩ hj h

lemma conductorAvoid (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (q : ℕ)
    (hr : ∀ R : Ideal (𝓞 K), R.IsMaximal → (∃ J : Ideal (𝓞 L), J.IsMaximal ∧ J.under (𝓞 K) = R ∧ J.inertia Gal(L/K) ≠ ⊥) →
      R.absNorm.Coprime q)
    (M : Ideal (𝓞 K)) (hm : M ≠ ⊥)
    (hs : ∀ R : Ideal (𝓞 K), R.IsMaximal → (M ≤ R ↔ (∃ J : Ideal (𝓞 L), J.IsMaximal ∧ J.under (𝓞 K) = R ∧ J.inertia Gal(L/K) ≠ ⊥))) :
    M.absNorm.Coprime q := by
  suffices ∀ I : Ideal (𝓞 K), I ∣ M → I.absNorm.Coprime q from this M (dvd_refl _)
  intro I
  refine induction_on_prime I ?_ ?_ ?_
  · intro h
    exact (hm (zero_dvd_iff.mp h)).elim
  · intro J hj _
    rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm, map_one]
    exact Nat.coprime_one_left _
  intro J P hj hp ih hd
  have hmax := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hle := Ideal.dvd_iff_le.mp ((dvd_mul_right P J).trans hd)
  rw [map_mul, Nat.coprime_mul_iff_left]
  exact ⟨hr P hmax ((hs P hmax).mp hle), ih ((dvd_mul_left J P).trans hd)⟩

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro packet upper fields principal K L _ _ _ _ _ _ _ a ha n
  obtain ⟨b,hb,tower⟩ := fields K L a ha
  obtain ⟨Y,hY,_,base⟩ := packet K L inferInstance
  let N := Ideal.absNorm (b * Y)
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero hb hY))
  let M := Ideal.span {(N : 𝓞 K)}
  have hMY : M ≤ b * Y :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem _)
  have hM : M ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨A,gA,fA,r,hl,hs,hz,ho,hmul,hbad,hray,hnorm⟩ := base M hM (hMY.trans Ideal.mul_le_right)
  have ray (x : 𝓞 K) (hx : x ≠ 0) (he : x - 1 ∈ M) (hp : ∀ e : K →+* ℝ, 0 < e (x : K)) :
      r (Ideal.span {x}) = 1 :=
    hray x ⟨hx,he,fun v _ => hp (embedding_of_isReal v.2)⟩
  obtain ⟨H,hh,hin⟩ := upper K L N hN A r ho (fun I J hi hj _ _ => hmul I J hi hj) ray
    (fun J _ hp hc => killNorm (N := N) r hnorm J hp.ne_zero (by rw [Ideal.absNorm_relNorm]; exact hc))
  have cover := goodCover hN r hs hz ho hmul hbad
  refine ⟨N,A,gA,fA,r,hN,le_antisymm ?_ hl,?_,?_,?_⟩
  · refine le_trans (Nat.card_le_card_of_surjective (fun y : H => (y : A)) ?_) hh
    intro x
    obtain ⟨I,hi,hc,rfl⟩ := cover x
    exact ⟨⟨r I,hin I hi hc⟩,rfl⟩
  · apply top_unique
    intro x _
    obtain ⟨I,rfl⟩ := hs x
    rw [← factors r hz ho hmul I]
    apply Subgroup.multiset_prod_mem
    intro y hy
    obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hy
    have hp' := prime_of_normalized_factor P hp
    by_cases hc : IsCoprime P M
    · exact Subgroup.subset_closure ⟨P,⟨hp',rational_support hN hp' hc⟩,rfl⟩
    rw [hbad P hp' hc]
    exact one_mem _
  · intro x hx he hp
    rw [factors r hz ho hmul]
    exact ray x hx (Ideal.mem_span_singleton.mpr he) hp
  intro P hP m hm hmN hmP hper
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨F,D,E,fF,nF,fD,nD,fE,nE,kF,fD',fE',gFD,cyc,gFE,hd,hdeg,hr,transfer,lift⟩ :=
    tower N hN (hMY.trans Ideal.mul_le_left) P hP.1 hP.2 m hm hmN hmP hper
  obtain ⟨Z,hZ,hcond,aux⟩ := packet F D cyc
  have havoid := conductorAvoid F D P.absNorm hr Z hZ hcond
  let B := N * m * Z.absNorm
  have hB : 0 < B := mul_pos (mul_pos hN (by omega)) (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hZ))
  have hPB : P.absNorm.Coprime B :=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨hP.2,hmP.symm⟩,havoid.symm⟩
  have hdiv : N*m ∣ B := dvd_mul_right _ _
  let W := Ideal.span {(B : 𝓞 F)}
  have hW : W ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hB.ne')
  have hWZ : W ≤ Z := by
    unfold W B
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    exact Z.mul_mem_left _ Z.absNorm_mem
  obtain ⟨T,gT,fT,v,ht,vs,vz,vo,vm,vbad,vr,vn⟩ := aux W hW hWZ
  let w := fun I : Ideal (𝓞 F) => if h : I.absNorm.Coprime m then ZMod.unitOfCoprime _ h else 1
  have wval {I : Ideal (𝓞 F)} (h : I.absNorm.Coprime m) : (w I : ZMod m) = I.absNorm := by
    unfold w
    rw [dif_pos h, ZMod.coe_unitOfCoprime]
  let u := fun I : Ideal (𝓞 F) => (r (Ideal.relNorm (𝓞 K) I),v I,w I)
  have u1 : u 1 = 1 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change r (Ideal.relNorm (𝓞 K) 1) = 1
      rw [map_one,ho]
    · exact vo
    · change w 1 = 1
      apply Units.ext
      rw [wval (I := 1) (by rw [map_one]; exact Nat.coprime_one_left _),map_one,Nat.cast_one,Units.val_one]
  have cp {I : Ideal (𝓞 F)} (h : I.absNorm.Coprime B) : I.absNorm.Coprime m :=
    (Nat.coprime_mul_iff_right.mp (h.of_dvd_right hdiv)).2
  have um (I J : Ideal (𝓞 F)) (hi : I ≠ 0) (hj : J ≠ 0)
      (ci : I.absNorm.Coprime B) (cj : J.absNorm.Coprime B) : u (I*J) = u I * u J := by
    refine Prod.ext ?_ (Prod.ext (vm I J hi hj) ?_)
    · change r (Ideal.relNorm (𝓞 K) (I*J)) = r (Ideal.relNorm (𝓞 K) I) * r (Ideal.relNorm (𝓞 K) J)
      rw [map_mul, hmul _ _ (Ideal.relNorm_eq_bot_iff.not.mpr hi) (Ideal.relNorm_eq_bot_iff.not.mpr hj)]
    · change w (I*J) = w I * w J
      apply Units.ext
      have cij : (I*J).absNorm.Coprime m := by
        rw [map_mul]
        exact Nat.coprime_mul_iff_left.mpr ⟨cp ci,cp cj⟩
      rw [Units.val_mul,wval cij,wval (cp ci),wval (cp cj),map_mul,Nat.cast_mul]
  have ur (x : 𝓞 F) (hx : x ≠ 0) (he : x - 1 ∈ W) (hp : ∀ e : F →+* ℝ, 0 < e (x : F)) :
      u (Ideal.span {x}) = 1 := by
    have incl : W ≤ Ideal.span {((N*m : ℕ) : 𝓞 F)} :=
      Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast hdiv)
    obtain ⟨hn,he',hp',hz'⟩ := principal K F N m x hx (incl he) hp
    refine Prod.ext ?_ (Prod.ext (vr x ⟨hx,he,fun e _ => hp (embedding_of_isReal e.2)⟩) ?_)
    · change r (Ideal.relNorm (𝓞 K) (Ideal.span {x})) = 1
      rw [Ideal.relNorm_singleton]
      exact ray _ hn he' hp'
    · change w (Ideal.span {x}) = 1
      apply Units.ext
      have hc : (Ideal.span {x}).absNorm.Coprime m := by
        rw [← ZMod.isUnit_iff_coprime, hz']
        exact isUnit_one
      rw [wval hc,hz',Units.val_one]
  have un (J : Ideal (𝓞 E)) (hJ : J.IsMaximal) (hi : Prime (Ideal.relNorm (𝓞 F) J))
      (hc : J.absNorm.Coprime B) : u (Ideal.relNorm (𝓞 F) J) = 1 := by
    obtain ⟨⟨U,hu⟩,⟨V,hv⟩,he⟩ := transfer J hJ hi (hc.of_dvd_right hdiv)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change r (Ideal.relNorm (𝓞 K) (Ideal.relNorm (𝓞 F) J)) = 1
      rw [← hu]
      apply killNorm (N := N) r hnorm
      · rw [hu]
        exact Ideal.relNorm_eq_bot_iff.not.mpr hi.ne_zero
      rw [hu,Ideal.absNorm_relNorm,Ideal.absNorm_relNorm]
      exact (Nat.coprime_mul_iff_right.mp (hc.of_dvd_right hdiv)).1
    · change v (Ideal.relNorm (𝓞 F) J) = 1
      rw [← hv]
      apply killNorm (N := B) v vn
      · rw [hv]; exact hi.ne_zero
      rw [hv,Ideal.absNorm_relNorm]
      exact hc
    · change w (Ideal.relNorm (𝓞 F) J) = 1
      apply Units.ext
      have hw : (Ideal.relNorm (𝓞 F) J).absNorm.Coprime m := by rw [Ideal.absNorm_relNorm]; exact (Nat.coprime_mul_iff_right.mp (hc.of_dvd_right hdiv)).2
      rw [wval hw,Ideal.absNorm_relNorm,he,Units.val_one]
  obtain ⟨X,hX,inside⟩ := upper F E B hB _ u u1 um ur un
  let ρ : X →* A := (MonoidHom.fst _ _).comp X.subtype
  let π : X →* T := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp X.subtype)
  let z : X →* (ZMod m)ˣ := (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp X.subtype)
  have hit (Q : Ideal (𝓞 K)) (hq : Prime Q) (hbq : Q.absNorm.Coprime B)
      (k : ℕ) (he : a Q = a P ^ k) (hk : Q.absNorm ≡ P.absNorm ^ k [MOD m]) :
      ∃ x : X, π x = 1 ∧ ρ x = r Q ∧ (z x : ZMod m) = Q.absNorm := by
    obtain ⟨J,hj⟩ := lift Q hq (hbq.of_dvd_right hdiv) k he hk
    let I := Ideal.relNorm (𝓞 F) J
    have hi : I ≠ 0 := fun h0 => hq.ne_zero (hj.symm.trans (Ideal.relNorm_eq_bot_iff.mpr h0))
    have heq : I.absNorm = Q.absNorm := by
      rw [← hj]
      symm
      apply Ideal.absNorm_relNorm
    have hib : I.absNorm.Coprime B := heq.symm ▸ hbq
    refine ⟨⟨u I, inside I hi hib⟩, killNorm (N := B) v vn J hi hib, congrArg r hj, ?_⟩
    change (w I : ZMod m) = Q.absNorm
    rw [wval (cp hib),heq]
  obtain ⟨c,hπ,hρ,hz'⟩ := hit P hP.1 hPB 1 (pow_one _).symm (by rw [pow_one])
  apply padDiagram (h := Nat.card Gal(D/F)) (n := n) Nat.card_pos hd
  refine ⟨B,X,T,inferInstance,inferInstance,gT,fT,ρ,π,z,c,hB,ht,hX.trans (hdeg (z c) hz'),?_,hπ,hρ,hz',hit⟩
  intro t
  obtain ⟨I,hi,hc,he⟩ := goodCover hB v vs vz vo vm vbad t
  exact ⟨⟨u I,inside I hi hc⟩,he⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
