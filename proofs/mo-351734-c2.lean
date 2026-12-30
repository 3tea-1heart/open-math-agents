import OMAStatements.S_mo_351734_c2

universe u v

namespace OMA.P_mo_351734_c2

open Polynomial IntermediateField

section general
variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (p : ℕ) [ExpChar F p]

omit [Algebra.IsAlgebraic F E] [ExpChar F p] in
lemma pow_mem_mono {x : E} {i j : ℕ} (hij : i ≤ j) (h : x ^ p ^ i ∈ separableClosure F E) :
    x ^ p ^ j ∈ separableClosure F E := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, pow_mul]
  exact pow_mem h _

lemma deg_adjoin (x : E) : Module.finrank F F⟮x⟯ = (minpoly F x).natDegree :=
  IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)

lemma deg_factor (α : E) : ∃ n : ℕ,
    (minpoly F α).natDegree = (minpoly F (α ^ p ^ n)).natDegree * p ^ n ∧
    α ^ p ^ n ∈ separableClosure F E ∧
    ∀ e, α ^ p ^ e ∈ separableClosure F E → n ≤ e := by
  have hα : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hirr := minpoly.irreducible hα
  rcases expChar_is_prime_or_one F p with hp' | hp'
  swap
  · subst hp'
    have : CharZero F := charZero_of_expChar_one' F
    refine ⟨0, by simp, ?_, fun e _ => Nat.zero_le e⟩
    rw [mem_separableClosure_iff]
    exact Algebra.IsSeparable.isSeparable F _
  obtain ⟨g, hg, n, hn⟩ := hirr.hasSeparableContraction p
  have hp : 0 < p ^ n := pow_pos (expChar_pos F p) n
  have hgm : g.Monic := by
    have := minpoly.monic hα
    rw [← hn] at this
    exact (monic_expand_iff hp).1 this
  have hgi : Irreducible g := by
    rw [← hn] at hirr
    exact of_irreducible_expand hp.ne' hirr
  have hroot : aeval (α ^ p ^ n) g = 0 := by
    rw [← expand_aeval, hn, minpoly.aeval]
  have hgmin : g = minpoly F (α ^ p ^ n) := minpoly.eq_of_irreducible_of_monic hgi hroot hgm
  have hdeg : (minpoly F α).natDegree = (minpoly F (α ^ p ^ n)).natDegree * p ^ n := by
    rw [← hgmin, ← hn, natDegree_expand]
  have hsep : α ^ p ^ n ∈ separableClosure F E := by
    rw [mem_separableClosure_iff, IsSeparable, ← hgmin]; exact hg
  refine ⟨n, hdeg, hsep, fun e he => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  have hbs : IsSeparable F (α ^ p ^ e) := mem_separableClosure_iff.1 he
  have h1 := adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable F E hbs p k
  rw [← pow_mul, ← pow_add] at h1
  have h2 : (minpoly F (α ^ p ^ (e + k))).natDegree = (minpoly F (α ^ p ^ e)).natDegree := by
    rw [← deg_adjoin F E, ← deg_adjoin F E, h1]
  have hb : IsIntegral F (α ^ p ^ e) := Algebra.IsIntegral.isIntegral _
  have hdvd : minpoly F α ∣ expand F (p ^ e) (minpoly F (α ^ p ^ e)) := by
    apply minpoly.dvd
    rw [expand_aeval, minpoly.aeval]
  have hpe : 0 < p ^ e := pow_pos (expChar_pos F p) e
  have hle := natDegree_le_of_dvd hdvd ((monic_expand_iff hpe).2 (minpoly.monic hb)).ne_zero
  rw [natDegree_expand, hdeg, h2] at hle
  have hpos := minpoly.natDegree_pos hb
  have h3 : p ^ (e + k) ≤ p ^ e := Nat.le_of_mul_le_mul_left hle hpos
  exact absurd (Nat.pow_lt_pow_right hp'.one_lt hlt) (by omega)

lemma deg_dvd (e : ℕ) (he : ∀ x : E, x ^ p ^ e ∈ separableClosure F E) (α : E) :
    (minpoly F α).natDegree ∣ Module.finrank F (separableClosure F E) * p ^ e := by
  obtain ⟨n, h1, h2, h3⟩ := deg_factor F E p α
  rw [h1]
  refine Nat.mul_dvd_mul ?_ (pow_dvd_pow _ (h3 e (he α)))
  have := minpoly.degree_dvd (K := F) (x := (⟨α ^ p ^ n, h2⟩ : separableClosure F E))
    (Algebra.IsIntegral.isIntegral _)
  rwa [IntermediateField.minpoly_eq] at this

lemma deg_attained [FiniteDimensional F (separableClosure F E)] (e : ℕ)
    (he : IsLeast {k : ℕ | ∀ x : E, x ^ p ^ k ∈ separableClosure F E} e) :
    ∃ α : E, (minpoly F α).natDegree = Module.finrank F (separableClosure F E) * p ^ e := by
  have key : ∀ α : E, ∀ y : separableClosure F E, F⟮y⟯ = ⊤ → α ^ p ^ e = y →
      (∀ i, α ^ p ^ i ∈ separableClosure F E → e ≤ i) →
      (minpoly F α).natDegree = Module.finrank F (separableClosure F E) * p ^ e := by
    intro α y hy hαy hi
    obtain ⟨n, h1, h2, h3⟩ := deg_factor F E p α
    have hne : n = e := le_antisymm (h3 e (he.1 α)) (hi n h2)
    subst hne
    rw [h1, hαy, ← IntermediateField.minpoly_eq, ← deg_adjoin F (separableClosure F E), hy,
      IntermediateField.finrank_top']
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element F (separableClosure F E)
  rcases e with _ | e
  · exact ⟨γ, key γ γ hγ (by simp) (fun i _ => Nat.zero_le i)⟩
  have hex : ∃ β : E, β ^ p ^ e ∉ separableClosure F E := by
    by_contra hcon
    push Not at hcon
    have := he.2 hcon
    omega
  obtain ⟨β, hβ⟩ := hex
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap F E).injective p
  have : ExpChar (separableClosure F E) p :=
    expChar_of_injective_algebraMap (algebraMap F (separableClosure F E)).injective p
  have hinf : Infinite F := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hβ (mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable F _))
  set q := p ^ (e + 1) with hq
  let b : separableClosure F E := ⟨β ^ q, he.1 β⟩
  have hg : F⟮γ ^ q⟯ = ⊤ := by
    rw [← hγ]
    exact (adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable' F _ γ p (e + 1)).symm
  have : Finite (IntermediateField F (separableClosure F E)) :=
    Field.finite_intermediateField_of_exists_primitive_element F _ ⟨γ, hγ⟩
  obtain ⟨c, d, hcd, hM⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun c : F => F⟮b + algebraMap F _ (c ^ q) * γ ^ q⟯)
  have hfro : c ^ q - d ^ q ≠ 0 := by
    rw [hq, ← sub_pow_expChar_pow]
    exact pow_ne_zero _ (sub_ne_zero.2 hcd)
  have htop : F⟮b + algebraMap F _ (c ^ q) * γ ^ q⟯ = ⊤ := by
    rw [eq_top_iff, ← hg, adjoin_simple_le_iff]
    have m1 := mem_adjoin_simple_self F (b + algebraMap F _ (c ^ q) * γ ^ q)
    have m2 := mem_adjoin_simple_self F (b + algebraMap F _ (d ^ q) * γ ^ q)
    rw [← hM] at m2
    have m3 := sub_mem m1 m2
    have m4 := mul_mem (IntermediateField.algebraMap_mem F⟮b + algebraMap F _ (c ^ q) * γ ^ q⟯ (c ^ q - d ^ q)⁻¹) m3
    convert m4 using 1
    have : algebraMap F (separableClosure F E) (c ^ q - d ^ q) ≠ 0 :=
      (_root_.map_ne_zero _).2 hfro
    rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ this, map_sub]
    ring
  refine ⟨β + algebraMap F E c * γ, key _ _ htop ?_ ?_⟩
  · rw [hq, add_pow_expChar_pow, ← hq, mul_pow]
    simp [b]
  · intro i hi
    by_contra hlt
    have h := pow_mem_mono F E p (show i ≤ e by omega) hi
    rw [add_pow_expChar_pow] at h
    apply hβ
    have h' : (algebraMap F E c * (γ : E)) ^ p ^ e ∈ separableClosure F E :=
      pow_mem (mul_mem (IntermediateField.algebraMap_mem _ c) γ.2) _
    simpa using sub_mem h h'

lemma finite_of_bdd (N : ℕ) (hN : ∀ α : E, (minpoly F α).natDegree ≤ N) :
    FiniteDimensional F (separableClosure F E) := by
  have hN' : ∀ α : separableClosure F E, (minpoly F α).natDegree ≤ N := fun α => by
    rw [IntermediateField.minpoly_eq]; exact hN α
  generalize hS : (separableClosure F E) = S at *
  have hsep : Algebra.IsSeparable F S := by subst hS; infer_instance
  have hbdd : BddAbove (Set.range fun α : S => (minpoly F α).natDegree) :=
    ⟨N, by rintro _ ⟨α, rfl⟩; exact hN' α⟩
  obtain ⟨x, hx⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  have hmax : ∀ α : S, (minpoly F α).natDegree ≤ (minpoly F x).natDegree := fun α => by
    have := le_csSup hbdd ⟨α, rfl⟩
    simp only at hx
    rwa [← hx] at this
  have htop : F⟮x⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have : FiniteDimensional F F⟮x, y⟯ :=
      IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
    obtain ⟨z, hz⟩ := Field.exists_primitive_element F F⟮x, y⟯
    have h1 : Module.finrank F F⟮x, y⟯ = (minpoly F (z : S)).natDegree := by
      rw [← IntermediateField.minpoly_eq, ← deg_adjoin F F⟮x, y⟯, hz,
        IntermediateField.finrank_top']
    have hle : F⟮x⟯ ≤ F⟮x, y⟯ := adjoin.mono _ _ _ (by simp)
    have := IntermediateField.eq_of_le_of_finrank_le hle (by
      rw [h1, deg_adjoin F S]; exact hmax _)
    rw [this]
    exact subset_adjoin _ _ (by simp)
  have : FiniteDimensional F F⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  rw [htop] at this
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := F) (E := S)).toLinearEquiv

lemma bdd_iff : (∃ N : ℕ, ∀ α : E, (minpoly F α).natDegree ≤ N) ↔
    (FiniteDimensional F (separableClosure F E) ∧
      ∃ e : ℕ, ∀ x : E, x ^ p ^ e ∈ separableClosure F E) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨finite_of_bdd F E N hN, N, fun x => ?_⟩
    obtain ⟨n, h1, h2, h3⟩ := deg_factor F E p x
    rcases expChar_is_prime_or_one F p with hp | hp
    · refine pow_mem_mono F E p ?_ h2
      have h4 : p ^ n ≤ (minpoly F x).natDegree := by
        rw [h1]
        exact Nat.le_mul_of_pos_left _ (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _))
      exact (Nat.lt_pow_self hp.one_lt).le.trans (h4.trans (hN x))
    · subst hp
      simpa using h2
  · rintro ⟨hfin, e, he⟩
    exact ⟨_, fun α => Nat.le_of_dvd
      (Nat.mul_pos Module.finrank_pos (pow_pos (expChar_pos F p) e)) (deg_dvd F E p e he α)⟩

end general

section example_
variable (p : ℕ) [hp : Fact p.Prime]

noncomputable abbrev K := FractionRing (MvPolynomial ℕ (ZMod p))

instance : CharP (K p) p :=
  charP_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (K p)) p

noncomputable abbrev K0 : Subfield (K p) := (frobenius (K p) p).fieldRange

lemma poly_indep (s : Finset ℕ) (q : ℕ → MvPolynomial ℕ (ZMod p))
    (h : ∑ i ∈ s, q i ^ p * MvPolynomial.X i = 0) : ∀ i ∈ s, q i = 0 := by
  intro j hj
  have h2 := congrArg (MvPolynomial.pderiv j) h
  rw [map_sum, map_zero, Finset.sum_eq_single j] at h2
  · simpa [Derivation.leibniz, Derivation.leibniz_pow, hp.out.ne_zero] using h2
  · intro i _ hij
    simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne hij]
  · exact fun h => absurd hj h

lemma indep : LinearIndependent (K0 p)
    (fun i : ℕ => algebraMap (MvPolynomial ℕ (ZMod p)) (K p) (MvPolynomial.X i)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hroot : ∀ i, ∃ h : K p, h ^ p = (g i : K p) := fun i => by
    obtain ⟨h, hh⟩ := (g i).2
    exact ⟨h, hh⟩
  choose h hh using hroot
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial ℕ (ZMod p))) s h
  have hb' : ∀ i, ∃ q : MvPolynomial ℕ (ZMod p), i ∈ s →
      algebraMap _ (K p) q = algebraMap _ (K p) (b : MvPolynomial ℕ (ZMod p)) * h i := fun i => by
    by_cases his : i ∈ s
    · obtain ⟨q, hq⟩ := hb i his
      exact ⟨q, fun _ => by rw [hq]; simp [Algebra.smul_def]⟩
    · exact ⟨0, fun h => absurd h his⟩
  choose q hq using hb'
  have hinj := IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (K p)
  have hzero := poly_indep p s q (hinj (by
    rw [map_sum, map_zero]
    have : ∀ i ∈ s, algebraMap _ (K p) (q i ^ p * MvPolynomial.X i) =
        algebraMap _ (K p) (b : MvPolynomial ℕ (ZMod p)) ^ p *
          (g i • algebraMap _ (K p) (MvPolynomial.X i)) := fun i hi => by
      rw [map_mul, map_pow, hq i hi, mul_pow, hh, Subfield.smul_def, smul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hg, mul_zero])) i hi
  have h0 := hq i hi
  rw [hzero, map_zero] at h0
  have hbne : algebraMap _ (K p) (b : MvPolynomial ℕ (ZMod p)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact nonZeroDivisors.ne_zero b.2
  have h1 : h i = 0 := by
    rcases mul_eq_zero.1 h0.symm with h | h
    · exact absurd h hbne
    · exact h
  apply Subtype.ext
  rw [← hh i, h1]
  simp [hp.out.ne_zero]

lemma pow_mem_range (x : K p) : x ^ p ∈ (algebraMap (K0 p) (K p)).range :=
  ⟨⟨x ^ p, x, rfl⟩, rfl⟩

lemma example_ : ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E),
    CharP F p ∧ Algebra.IsAlgebraic F E ∧ ¬ FiniteDimensional F E ∧
      ∀ α : E, (minpoly F α).natDegree ∣ p := by
  have hC : CharP (K0 p) p := RingHom.charP (algebraMap (K0 p) (K p)) (algebraMap (K0 p) (K p)).injective p
  have : ExpChar (K0 p) p := .prime hp.out
  have hins : IsPurelyInseparable (K0 p) (K p) :=
    (isPurelyInseparable_iff_pow_mem (K0 p) p).2 fun x => ⟨1, by
      rw [pow_one]; exact pow_mem_range p x⟩
  refine ⟨K0 p, K p, inferInstance, inferInstance, inferInstance, hC, inferInstance, ?_, ?_⟩
  · intro hfin
    exact not_finite_iff_infinite.2 inferInstance (indep p).finite
  · intro α
    obtain ⟨n, h1, h2, h3⟩ := deg_factor (K0 p) (K p) p α
    have hmem : α ^ p ^ 1 ∈ separableClosure (K0 p) (K p) := by
      rw [pow_one]
      obtain ⟨y, hy⟩ := pow_mem_range p α
      rw [← hy]
      exact IntermediateField.algebraMap_mem _ y
    have hn := h3 1 hmem
    rw [separableClosure.eq_bot_of_isPurelyInseparable] at h2
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 h2
    rw [h1, ← hy, minpoly.eq_X_sub_C, natDegree_X_sub_C, one_mul]
    simpa using pow_dvd_pow p hn

end example_

end OMA.P_mo_351734_c2

theorem OMA.solution : type_of% @OMA.S_mo_351734_c2.main := by
  refine ⟨?_, ?_⟩
  · intro F E _ _ _ _ p _
    exact ⟨OMA.P_mo_351734_c2.bdd_iff F E p, fun hfin e he =>
      ⟨OMA.P_mo_351734_c2.deg_dvd F E p e he.1, OMA.P_mo_351734_c2.deg_attained F E p e he⟩⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    exact OMA.P_mo_351734_c2.example_ p
