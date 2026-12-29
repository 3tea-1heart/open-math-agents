import OMAStatements.S_mo_18372_c2

namespace OMA.P_mo_18372_c2
open OMA.S_mo_18372_c2

/-- A subspace of small codimension contains a vector with prescribed value of the form. -/
lemma exists_value {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → ι) (hσ : ∀ i, σ (σ i) = i)
    {T : Type} [AddCommGroup T] [Module ℂ T] (φ : (ι → ℂ) →ₗ[ℂ] T) (m : ℕ)
    (hm : Module.finrank ℂ (LinearMap.range φ) ≤ m) (hc : 2 * m < Fintype.card ι) (t : ℂ) :
    ∃ v, φ v = 0 ∧ ∑ i, v i * v (σ i) = t := by
  classical
  let β : (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ (ι → ℂ) :=
    { toFun := fun v => { toFun := fun w => ∑ i, w i * v (σ i)
                          map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
                          map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc] }
      map_add' := fun a b => by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext; simp [Finset.mul_sum, mul_left_comm] }
  have hβ : ∀ v w, β v w = ∑ i, w i * v (σ i) := fun _ _ => rfl
  have βinj : Function.Injective β := by
    intro a b h
    funext i
    have := congrArg (fun f => f (Pi.single (σ i) 1)) h
    simp only [hβ] at this
    simpa [Pi.single_apply, hσ] using this
  have βsymm : ∀ v w, β v w = β w v := by
    intro v w
    rw [hβ, hβ]
    refine Finset.sum_bij' (fun i _ => σ i) (fun i _ => σ i) ?_ ?_ ?_ ?_ ?_ <;> simp [hσ, mul_comm]
  obtain ⟨v, hv, hq⟩ : ∃ v ∈ LinearMap.ker φ, β v v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : (LinearMap.ker φ).map β ≤ (LinearMap.ker φ).dualAnnihilator := by
      rintro _ ⟨v, hv, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      have h1 := hcon (v + w) (Submodule.add_mem _ hv hw)
      have h2 := hcon v hv
      have h3 := hcon w hw
      have h4 := βsymm v w
      simp only [map_add, LinearMap.add_apply, h2, h3] at h1
      rw [← h4] at h1
      have : 2 * β v w = 0 := by linear_combination h1
      simpa using this
    have h1 := Submodule.finrank_mono hle
    rw [← (Submodule.equivMapOfInjective β βinj _).finrank_eq] at h1
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker φ)
    have h3 := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fintype_fun_eq_card] at h2 h3
    omega
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t / β v v) (n := 2) (by norm_num)
  refine ⟨s • v, by rw [map_smul, LinearMap.mem_ker.1 hv, smul_zero], ?_⟩
  have : ∑ i, (s • v) i * (s • v) (σ i) = s ^ 2 * β v v := by
    rw [hβ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  rw [this, hs, div_mul_cancel₀ _ hq]

section comm
variable {α : Type} [DecidableEq α] {Q : Type} [CommRing Q] [Algebra ℂ Q] (g : α → Q)

/-- squarefree monomial -/
noncomputable def G (K : Finset α) : Q := ∏ i ∈ K, g i

/-- span of the squarefree monomials of degree k on the set Z -/
noncomputable def R (Z : Finset α) (k : ℕ) : Submodule ℂ Q :=
  Submodule.span ℂ (G g '' {K | K ⊆ Z ∧ K.card = k})

variable {g}

lemma G_disj {K L : Finset α} (h : Disjoint K L) : G g K * G g L = G g (K ∪ L) := by
  rw [G, G, G, Finset.prod_union h]

lemma G_ndisj (hg : ∀ i, g i * g i = 0) {K L : Finset α} (h : ¬ Disjoint K L) :
    G g K * G g L = 0 := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨i, hK, hL⟩ := h
  rw [G, G, ← Finset.mul_prod_erase _ _ hK, ← Finset.mul_prod_erase _ _ hL]
  linear_combination (∏ x ∈ K.erase i, g x) * (∏ x ∈ L.erase i, g x) * hg i

lemma R_mono {Z Z' : Finset α} (h : Z ⊆ Z') (k : ℕ) : R g Z k ≤ R g Z' k :=
  Submodule.span_mono (Set.image_mono fun _ hK => ⟨hK.1.trans h, hK.2⟩)

lemma R_mul (hg : ∀ i, g i * g i = 0) {Z : Finset α} {k l : ℕ} {x y : Q} (hx : x ∈ R g Z k)
    (hy : y ∈ R g Z l) : x * y ∈ R g Z (k + l) := by
  have : R g Z k * R g Z l ≤ R g Z (k + l) := by
    rw [R, R, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨L, hL, rfl⟩, rfl⟩
    by_cases h : Disjoint K L
    · simp only [G_disj h]
      exact Submodule.subset_span ⟨_, ⟨Finset.union_subset hK.1 hL.1, by
        rw [Finset.card_union_of_disjoint h, hK.2, hL.2]⟩, rfl⟩
    · simp only [G_ndisj hg h]; exact Submodule.zero_mem _
  exact this (Submodule.mul_mem_mul hx hy)

lemma R_top {Z : Finset α} {n : ℕ} (hZ : Z.card = n + 1) :
    R g Z n = Submodule.span ℂ (Set.range fun i : Z => G g (Z.erase i)) := by
  rw [R]; congr 1; ext q; constructor
  · rintro ⟨K, ⟨hK, hc⟩, rfl⟩
    have : (Z \ K).card = 1 := by rw [Finset.card_sdiff_of_subset hK]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 this
    have hiZ : i ∈ Z \ K := by rw [hi]; simp
    refine ⟨⟨i, (Finset.mem_sdiff.1 hiZ).1⟩, ?_⟩
    simp only
    rw [← Finset.sdiff_singleton_eq_erase, ← hi, Finset.sdiff_sdiff_eq_self hK]
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem i.2]; omega⟩, rfl⟩

lemma R_top_dim {Z : Finset α} {n : ℕ} (hZ : Z.card = n + 1) :
    Module.finrank ℂ (R g Z n) ≤ n + 1 := by
  rw [R_top hZ]
  refine (finrank_range_le_card _).trans ?_
  simp [hZ]

instance (Z : Finset α) (k : ℕ) : Module.Finite ℂ (R g Z k) := by
  have : (G g '' {K | K ⊆ Z ∧ K.card = k}).Finite :=
    (Z.powerset.finite_toSet.subset fun K hK => by simpa using hK.1).image _
  exact Module.Finite.span_of_finite ℂ this

/-- one step: a vector on `Y` with prescribed square, killed by `x` and `w`. -/
lemma step (hg : ∀ i, g i * g i = 0) {k : ℕ} (hk : 4 * (2 * k + 1) < (2 * k).choose k)
    {Z : Finset α} (hZ : Z.card = 2 * k + 1) {x w : Q} (hx : x ∈ R g Z k) (hw : w ∈ R g Z k)
    {i : α} (hi : i ∈ Z) (t : ℂ) :
    ∃ v ∈ R g Z k, x * v = 0 ∧ w * v = 0 ∧ v * v = t • G g (Z.erase i) := by
  set Y := Z.erase i with hY
  have hYc : Y.card = 2 * k := by rw [hY, Finset.card_erase_of_mem hi]; omega
  let I := {K : Finset α // K ∈ Y.powersetCard k}
  let σ : I → I := fun K => ⟨Y \ K.1, by
    have := Finset.mem_powersetCard.1 K.2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset this.1]; omega⟩⟩
  have hσ : ∀ K, σ (σ K) = K := fun K => Subtype.ext
    (Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 K.2).1)
  let val : (I → ℂ) →ₗ[ℂ] Q := Fintype.linearCombination ℂ (fun K : I => G g K.1)
  have hval : ∀ v, val v = ∑ K, v K • G g K.1 := fun v => rfl
  have valR : ∀ v, val v ∈ R g Z k := fun v => by
    rw [hval]
    refine Submodule.sum_mem _ fun K _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have := Finset.mem_powersetCard.1 K.2
    exact ⟨_, ⟨this.1.trans (Finset.erase_subset _ _), this.2⟩, rfl⟩
  let φ : (I → ℂ) →ₗ[ℂ] R g Z (k + k) × R g Z (k + k) :=
    LinearMap.prod
      (LinearMap.codRestrict _ ((LinearMap.mulLeft ℂ x).comp val) fun v => R_mul hg hx (valR v))
      (LinearMap.codRestrict _ ((LinearMap.mulLeft ℂ w).comp val) fun v => R_mul hg hw (valR v))
  have hd : Module.finrank ℂ (R g Z (k + k)) ≤ 2 * k + 1 := by
    have := R_top_dim (g := g) (Z := Z) (n := k + k) (by omega)
    omega
  obtain ⟨v, hv, hq⟩ := exists_value σ hσ φ (2 * (2 * k + 1)) (by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_prod]; omega) (by
    have : Fintype.card I = (2 * k).choose k := by simp [I, hYc]
    omega) t
  have h1 := congrArg (fun p => (p.1 : Q)) hv
  have h2 := congrArg (fun p => (p.2 : Q)) hv
  refine ⟨val v, valR v, h1, h2, ?_⟩
  rw [← hq, Finset.sum_smul]
  conv_lhs => rw [hval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hK := Finset.mem_powersetCard.1 K.2
  rw [Finset.mul_sum, Finset.sum_eq_single (σ K)]
  · have hd : Disjoint K.1 (σ K).1 := Finset.disjoint_sdiff
    have hu : K.1 ∪ (σ K).1 = Y := Finset.union_sdiff_of_subset hK.1
    rw [smul_mul_smul_comm, G_disj hd, hu]
  · intro L _ hL
    have hL' := Finset.mem_powersetCard.1 L.2
    rw [smul_mul_smul_comm, G_ndisj hg, smul_zero]
    intro hd
    refine hL (Subtype.ext ?_)
    refine Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.2 ⟨hL'.1, hd.symm⟩) ?_
    change (Y \ K.1).card ≤ _
    rw [Finset.card_sdiff_of_subset hK.1]; omega
  · simp

lemma base (hg : ∀ i, g i * g i = 0) {k : ℕ} (hk : 4 * (2 * k + 1) < (2 * k).choose k)
    {Z : Finset α} (hZ : Z.card = 2 * k + 1) {x : Q} (hx : x ∈ R g Z k) :
    ∃ w ∈ R g Z k, x * w = 0 ∧ w * w = (-1 / 4 : ℂ) • (x * x) := by
  have hxx : x * x ∈ R g Z (k + k) := R_mul hg hx hx
  rw [R_top (by omega)] at hxx
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hxx
  have key : ∀ J : Finset Z, ∃ w ∈ R g Z k, x * w = 0 ∧
      w * w = ∑ i ∈ J, ((-1 / 4 : ℂ) * t i) • G g (Z.erase i) := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨0, Submodule.zero_mem _, by simp, by simp⟩
    | insert i J hi ih =>
      obtain ⟨w, hw, hxw, hww⟩ := ih
      obtain ⟨v, hv, hxv, hwv, hvv⟩ := step hg hk hZ hx hw i.2 ((-1 / 4 : ℂ) * t i)
      refine ⟨w + v, Submodule.add_mem _ hw hv, by rw [mul_add, hxw, hxv, add_zero], ?_⟩
      rw [Finset.sum_insert hi, ← hww, ← hvv]
      linear_combination 2 * hwv
  obtain ⟨w, hw, hxw, hww⟩ := key Finset.univ
  refine ⟨w, hw, hxw, ?_⟩
  rw [hww, ← ht, Finset.smul_sum]
  simp [smul_smul]

lemma split_com (hg : ∀ i, g i * g i = 0) {Z : Finset α} {z : α} {k : ℕ} {x : Q}
    (hx : x ∈ R g Z k) (hz : z ∈ Z) :
    ∃ y x', x = y + x' ∧ y ∈ R g Z k ∧ y * y = 0 ∧ x' ∈ R g (Z.erase z) k := by
  suffices h : ∃ y x', x = g z * y + x' ∧ g z * y ∈ R g Z k ∧ x' ∈ R g (Z.erase z) k by
    obtain ⟨y, x', h1, h2, h3⟩ := h
    exact ⟨g z * y, x', h1, h2, by linear_combination y * y * hg z, h3⟩
  rw [R] at hx
  induction hx using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨K, hK, rfl⟩ := hq
    by_cases h : z ∈ K
    · have e : g z * G g (K.erase z) = G g K := Finset.mul_prod_erase _ _ h
      exact ⟨G g (K.erase z), 0, by rw [e, add_zero], by
        rw [e]; exact Submodule.subset_span ⟨K, hK, rfl⟩, Submodule.zero_mem _⟩
    · exact ⟨0, G g K, by simp, by rw [mul_zero]; exact Submodule.zero_mem _,
        Submodule.subset_span ⟨K, ⟨Finset.subset_erase.2 ⟨hK.1, h⟩, hK.2⟩, rfl⟩⟩
  | zero => exact ⟨0, 0, by simp, by rw [mul_zero]; exact Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, x', rfl, h2, h3⟩ := ha
    obtain ⟨y1, x1, rfl, h4, h5⟩ := hb
    exact ⟨y + y1, x' + x1, by ring, by rw [mul_add]; exact Submodule.add_mem _ h2 h4,
      Submodule.add_mem _ h3 h5⟩
  | smul c a _ ha =>
    obtain ⟨y, x', rfl, h2, h3⟩ := ha
    exact ⟨c • y, c • x', by rw [smul_add, mul_smul_comm], by
      rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h2, Submodule.smul_mem _ _ h3⟩

lemma com_main (hg : ∀ i, g i * g i = 0) {k : ℕ} (hk : 4 * (2 * k + 1) < (2 * k).choose k) (e : ℕ) :
    ∀ Z : Finset α, Z.card = 2 * k + 1 + e → ∀ x ∈ R g Z k,
    ∃ u : Fin (e + 2) → Q, (∀ j, u j ∈ R g Z k ∧ u j ^ 2 = 0) ∧ x = ∑ j, u j := by
  induction e with
  | zero =>
    intro Z hZ x hx
    obtain ⟨w, hw, hxw, hww⟩ := base hg hk hZ hx
    have h1 : ((1 / 2 : ℂ) • x) * ((1 / 2 : ℂ) • x) = (1 / 4 : ℂ) • (x * x) := by
      rw [smul_mul_smul_comm]; norm_num
    have h2 : (1 / 4 : ℂ) • (x * x) + w * w = 0 := by
      rw [hww, ← add_smul]; norm_num
    have h3 : ((1 / 2 : ℂ) • x) * w = 0 := by rw [smul_mul_assoc, hxw, smul_zero]
    have h4 : (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • x = x := by rw [← add_smul]; norm_num
    refine ⟨![(1 / 2 : ℂ) • x + w, (1 / 2 : ℂ) • x - w], ?_, ?_⟩
    · intro j
      fin_cases j
      · exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hx) hw, by
          change ((1 / 2 : ℂ) • x + w) ^ 2 = 0
          linear_combination h1 + h2 + 2 * h3⟩
      · exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) hw, by
          change ((1 / 2 : ℂ) • x - w) ^ 2 = 0
          linear_combination h1 + h2 - 2 * h3⟩
    · rw [Fin.sum_univ_two]
      change x = ((1 / 2 : ℂ) • x + w) + ((1 / 2 : ℂ) • x - w)
      linear_combination -h4
  | succ e ih =>
    intro Z hZ x hx
    obtain ⟨z, hz⟩ : Z.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y, x', rfl, hy, hy0, hx'⟩ := split_com hg hx hz
    obtain ⟨u, hu, rfl⟩ := ih (Z.erase z) (by rw [Finset.card_erase_of_mem hz]; omega) x' hx'
    refine ⟨Fin.cons y u, ?_, by rw [Fin.sum_cons]⟩
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨hy, by simpa [pow_two] using hy0⟩
    · exact ⟨R_mono (Finset.erase_subset _ _) _ (hu j).1, (hu j).2⟩
end comm

lemma choose_big (k : ℕ) (hk : 4 ≤ k) : 4 * (2 * k + 1) < (2 * k).choose k := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := Nat.succ_mul_centralBinom_succ k
    by_contra hcon
    push Not at hcon
    nlinarith

lemma comp_eq (n k : ℕ) : SqZeroAlg.component n k =
    R (fun i : Fin n => (Ideal.Quotient.mk _ (MvPolynomial.X i) : SqZeroAlg n)) Finset.univ k := by
  have hg : ∀ i : Fin n, (Ideal.Quotient.mk _ (MvPolynomial.X i) : SqZeroAlg n) *
      Ideal.Quotient.mk _ (MvPolynomial.X i) = 0 := fun i => by
    rw [← map_mul, ← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p.IsHomogeneous k := hp
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : ∑ i, m i = k := by
      have := hp' (MvPolynomial.mem_support_iff.1 hm)
      rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
    have e : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        (MvPolynomial.coeff m p) • ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ m i := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul, Finsupp.prod_fintype]
      simp
    rw [e, map_smul]
    refine Submodule.smul_mem _ _ ?_
    change (Ideal.Quotient.mk _ (∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ m i) :
      SqZeroAlg n) ∈ _
    rw [map_prod]
    simp only [map_pow]
    by_cases h : ∀ i, m i ≤ 1
    · refine Submodule.subset_span ⟨Finset.univ.filter fun i => m i = 1, ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [← hdeg, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := h i
        split_ifs <;> omega
      · rw [G, Finset.prod_filter]
        refine Finset.prod_congr rfl fun i _ => ?_
        have := h i
        split_ifs with h1
        · rw [h1, pow_one]
        · rw [show m i = 0 by omega, pow_zero]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have : (Ideal.Quotient.mk _ (MvPolynomial.X i) : SqZeroAlg n) ^ m i = 0 := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m i by omega)
        rw [hr, pow_add, pow_two, hg, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) this]
      exact Submodule.zero_mem _
  · rw [R, Submodule.span_le]
    rintro _ ⟨K, hK, rfl⟩
    refine ⟨∏ i ∈ K, MvPolynomial.X i, ?_, ?_⟩
    · have := MvPolynomial.IsHomogeneous.prod K (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))
        (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
      simpa [hK.2] using this
    · change Ideal.Quotient.mk _ _ = _
      rw [map_prod]; rfl

theorem com_final (k d : ℕ) (hk : 4 ≤ k) (hd : 1 ≤ d) :
    AllSums (SqZeroAlg.component (2 * k + d) k) (d + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  intro x hx
  rw [comp_eq] at hx ⊢
  refine com_main (fun i => ?_) (choose_big k hk) d Finset.univ (by simp; omega) x hx
  rw [← map_mul, ← pow_two]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)


open ExteriorAlgebra

/-- degree k part generated by a subspace -/
noncomputable def P {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) (k : ℕ) :
    Submodule ℂ (ExteriorAlgebra ℂ V) := (W.map (ι ℂ)) ^ k

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma swap (z : V) (y : ExteriorAlgebra ℂ V) : ∃ y', y * ι ℂ z = ι ℂ z * y' := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap _ _ r, Algebra.commutes _ _⟩
  | ι v => exact ⟨-ι ℂ v, by
      have := ι_add_mul_swap (R := ℂ) v z
      rw [mul_neg]; exact eq_neg_of_add_eq_zero_left this⟩
  | mul a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' * b', by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [add_mul, ha, hb, mul_add]⟩

lemma zyz (z : V) (y : ExteriorAlgebra ℂ V) : ι ℂ z * y * ι ℂ z = 0 := by
  obtain ⟨y', h⟩ := swap z y
  rw [mul_assoc, h, ← mul_assoc, ι_sq_zero, zero_mul]

lemma star_sq (z : V) (y : ExteriorAlgebra ℂ V) : (ι ℂ z * y) ^ 2 = 0 := by
  rw [pow_two, ← mul_assoc, zyz, zero_mul]

lemma P_mono {W W' : Submodule ℂ V} (h : W ≤ W') (k : ℕ) : P W k ≤ P W' k :=
  by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, P, pow_succ, pow_succ]
    exact mul_le_mul' ih (Submodule.map_mono h)

lemma split_aux {A : Type} [Ring A] [Algebra ℂ A] (M N : Submodule ℂ A) (h : N * M ≤ M * N) (k : ℕ) :
    (M ⊔ N) ^ (k + 1) ≤ M * (M ⊔ N) ^ k ⊔ N ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (M ⊔ N) (k + 1), Submodule.sup_mul]
    refine sup_le le_sup_left ((mul_le_mul' le_rfl ih).trans ?_)
    rw [Submodule.mul_sup]
    refine sup_le ?_ ?_
    · refine le_trans ?_ le_sup_left
      rw [← mul_assoc]
      refine (mul_le_mul' h le_rfl).trans ?_
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [pow_succ']
      exact mul_le_mul' le_sup_right le_rfl
    · rw [← pow_succ']; exact le_sup_right

lemma split {W : Submodule ℂ V} {z : V} {W' : Submodule ℂ V} (hW : W = Submodule.span ℂ {z} ⊔ W')
    (k : ℕ) {x : ExteriorAlgebra ℂ V} (hx : x ∈ P W (k + 1)) :
    ∃ y x', x = ι ℂ z * y + x' ∧ ι ℂ z * y ∈ P W (k + 1) ∧ x' ∈ P W' (k + 1) := by
  have hz : z ∈ W := by rw [hW]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self z)
  have e : W.map (ι ℂ) = Submodule.span ℂ {ι ℂ z} ⊔ W'.map (ι ℂ) := by
    rw [hW, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  have hs := split_aux (Submodule.span ℂ {ι ℂ z}) (W'.map (ι ℂ)) (by
    rw [Submodule.mul_le]
    rintro _ ⟨v, hv, rfl⟩ n hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hn
    have : ι ℂ v * c • ι ℂ z = (c • ι ℂ z) * (-ι ℂ v) := by
      have := eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := ℂ) v z)
      rw [mul_smul_comm, this, smul_mul_assoc, mul_neg]
    rw [this]
    exact Submodule.mul_mem_mul hn (Submodule.neg_mem _ ⟨v, hv, rfl⟩)) k
  rw [← e] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hs hx)
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
  refine ⟨y, b, rfl, ?_, hb⟩
  rw [P, pow_succ']
  exact Submodule.mul_mem_mul ⟨z, hz, rfl⟩ hy

lemma contract_zero {W' : Submodule ℂ V} (f : Module.Dual ℂ V) (hf : ∀ w ∈ W', f w = 0) (k : ℕ) :
    ∀ y ∈ P W' k, CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) f y = 0 := by
  induction k with
  | zero =>
    intro y hy
    rw [P, pow_zero, Submodule.mem_one] at hy
    obtain ⟨r, rfl⟩ := hy
    exact CliffordAlgebra.contractLeft_algebraMap _ _ _
  | succ k ih =>
    intro y hy
    rw [P, pow_succ'] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      obtain ⟨v, hv, rfl⟩ := hm
      have := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ V)) (d := f) v n
      rw [hf v hv, ih n hn] at this
      simpa using this
    | add a _ b _ ha hb => rw [map_add, ha, hb, add_zero]

lemma inj {W' : Submodule ℂ V} {v : V} (hv : v ∉ W') (k : ℕ) {y : ExteriorAlgebra ℂ V}
    (hy : y ∈ P W' k) (h : ι ℂ v * y = 0) : y = 0 := by
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hf'' : ∀ w ∈ W', f w = 0 := fun w hw => by
    have : f w ∈ W'.map f := ⟨w, hw, rfl⟩
    rw [hf'] at this; simpa using this
  have := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ V)) (d := f) v y
  rw [contract_zero f hf'' k y hy] at this
  have h' : CliffordAlgebra.ι (0 : QuadraticForm ℂ V) v * y = 0 := h
  rw [h'] at this
  simp only [map_zero, mul_zero, sub_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left hf

lemma top_dim [FiniteDimensional ℂ V] (W : Submodule ℂ V) (n : ℕ) (hn : Module.finrank ℂ W = n) :
    Module.finrank ℂ (P W n) ≤ 1 := by
  have e : P W n = (⋀[ℂ]^n W).map (ExteriorAlgebra.map W.subtype).toLinearMap := by
    rw [P]
    change _ = Submodule.map _ (LinearMap.range (ι ℂ) ^ n)
    rw [Submodule.map_pow]
    congr 1
    rw [← LinearMap.range_comp]
    ext x
    simp [LinearMap.mem_range]
  rw [e]
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [exteriorPower.finrank_eq, hn, Nat.choose_self]

lemma P_fin [FiniteDimensional ℂ V] (W : Submodule ℂ V) (n : ℕ) : Module.Finite ℂ (P W n) :=
  Module.Finite.iff_fg.2 (Submodule.FG.pow ((Module.Finite.iff_fg.1 inferInstance).map _) n)

lemma compl [FiniteDimensional ℂ V] (W : Submodule ℂ V) {z : V} (hz : z ∈ W) (h0 : z ≠ 0) :
    ∃ W' : Submodule ℂ V, W = Submodule.span ℂ {z} ⊔ W' ∧ z ∉ W' ∧
      Module.finrank ℂ W = Module.finrank ℂ W' + 1 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span ℂ {z})
  have hle : Submodule.span ℂ {z} ≤ W := by simpa using hz
  have e : W = Submodule.span ℂ {z} ⊔ (C ⊓ W) := by
    rw [← sup_inf_assoc_of_le C hle, hC.sup_eq_top, top_inf_eq]
  have d : Submodule.span ℂ {z} ⊓ (C ⊓ W) = ⊥ := by
    rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  refine ⟨C ⊓ W, e, fun hzC => h0 ?_, ?_⟩
  · have : z ∈ Submodule.span ℂ {z} ⊓ (C ⊓ W) := ⟨Submodule.mem_span_singleton_self z, hzC⟩
    rw [d] at this; simpa using this
  · have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {z}) (C ⊓ W)
    rw [← e, d, finrank_bot, finrank_span_singleton h0] at this
    omega

lemma ext_main [FiniteDimensional ℂ V] (k : ℕ) (e : ℕ) : ∀ W : Submodule ℂ V,
    Module.finrank ℂ W = 2 * (k + 1) + 1 + e → ∀ x ∈ P W (k + 1),
    ∃ u : Fin (e + 2) → ExteriorAlgebra ℂ V, (∀ j, u j ∈ P W (k + 1) ∧ u j ^ 2 = 0) ∧ x = ∑ j, u j := by
  induction e with
  | zero =>
    intro W hW x hx
    have hxx : x * x ∈ P W (2 * (k + 1)) := by
      rw [P, two_mul, pow_add]; exact Submodule.mul_mem_mul hx hx
    -- a vector killing x^2
    obtain ⟨v, hv, h0, hvx⟩ : ∃ v ∈ W, v ≠ 0 ∧ ι ℂ v * (x * x) = 0 := by
      let φ : W →ₗ[ℂ] P W (2 * (k + 1) + 1) :=
        LinearMap.codRestrict _ ((LinearMap.mulRight ℂ (x * x)).comp ((ι ℂ).comp W.subtype)) (by
          intro c
          rw [P, pow_succ']
          exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem c.2) hxx)
      have h1 := top_dim W (2 * (k + 1) + 1) hW
      have := P_fin W (2 * (k + 1) + 1)
      have h2 := LinearMap.finrank_range_add_finrank_ker φ
      have h3 := Submodule.finrank_le (LinearMap.range φ)
      have h4 : 0 < Module.finrank ℂ (LinearMap.ker φ) := by omega
      obtain ⟨⟨c, hc⟩, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h4
      refine ⟨c, c.2, fun h => hc0 (by ext; simpa using h), ?_⟩
      exact congrArg Subtype.val (LinearMap.mem_ker.1 hc)
    obtain ⟨W', hW', hvW, -⟩ := compl W hv h0
    obtain ⟨y, x', rfl, hy, hx'⟩ := split hW' k hx
    have key : x' * x' = 0 := by
      refine inj hvW ((k + 1) + (k + 1)) ?_ ?_
      · rw [P, pow_add]; exact Submodule.mul_mem_mul hx' hx'
      · rw [← hvx]
        have a1 := zyz v y
        have a2 := zyz v x'
        have a3 := ι_sq_zero (R := ℂ) v
        have : ι ℂ v * ((ι ℂ v * y + x') * (ι ℂ v * y + x')) =
            (ι ℂ v * ι ℂ v) * y * (ι ℂ v * y + x') + (ι ℂ v * x' * ι ℂ v) * y
              + ι ℂ v * (x' * x') := by noncomm_ring
        rw [this, a2, a3]; simp
    refine ⟨![ι ℂ v * y, x'], ?_, by simp⟩
    intro j
    fin_cases j
    · exact ⟨hy, star_sq v y⟩
    · exact ⟨P_mono (by rw [hW']; exact le_sup_right) _ hx', by simpa [pow_two] using key⟩
  | succ e ih =>
    intro W hW x hx
    have : 0 < Module.finrank ℂ W := by omega
    obtain ⟨z, hz0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 this
    obtain ⟨W', hW', -, hd⟩ := compl W z.2 (by simpa using hz0)
    obtain ⟨y, x', rfl, hy, hx'⟩ := split hW' k hx
    obtain ⟨u, hu, rfl⟩ := ih W' (by omega) x' hx'
    refine ⟨Fin.cons (ι ℂ (z : V) * y) u, ?_, by rw [Fin.sum_cons]⟩
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨hy, star_sq _ y⟩
    · exact ⟨P_mono (by rw [hW']; exact le_sup_right) _ (hu j).1, (hu j).2⟩

theorem ext_final (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    AllSums (⋀[ℂ]^k (Fin (2 * k + d) → ℂ)) (d + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have e : P (⊤ : Submodule ℂ (Fin (2 * (k + 1) + (d + 1)) → ℂ)) (k + 1) = ⋀[ℂ]^(k + 1) _ := by
    rw [P, Submodule.map_top]
  intro x hx
  rw [← e] at hx ⊢
  exact ext_main k d ⊤ (by simp; omega) x hx

end OMA.P_mo_18372_c2

theorem OMA.solution : type_of% @OMA.S_mo_18372_c2.main := by
  exact ⟨OMA.P_mo_18372_c2.com_final, OMA.P_mo_18372_c2.ext_final⟩
