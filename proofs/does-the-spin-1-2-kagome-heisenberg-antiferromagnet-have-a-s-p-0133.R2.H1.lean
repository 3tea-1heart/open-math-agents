import OMAReductions.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R2

-- Step does-the-spin-1-2-kagome-heisenberg-antiferromagnet-have-a-s-p-0133.R2.H1
-- Credit: @Zac0dev

/-
# Spectral decomposition and ground-state attainment on the S = 0 and S = 1 spin sectors

For every `k ≥ 1` (`L = 2 * k`, `3 L² = 12 k²` sites) and `S ∈ {0, 1}`:
1. Every Heisenberg exchange operator `spinDot i j` is Hermitian and commutes with `totalSpinSq L`
   (because `∑_{u ≠ v} P_{uv}` is central under every site transposition `Equiv.swap i j`), so
   `kagomeHamiltonian L` restricts to a symmetric operator on the `S`-sector eigenspace `W`.
2. Pairing the `12 k²` sites into `6 k²` disjoint dimers yields explicit nonzero valence-bond
   product states in both `S = 0` (all singlets) and `S = 1` (one triplet, rest singlets), proved
   via the 16-case finite swap identities on two dimers. Hence `0 < finrank ℂ W ≤ 2 ^ (12 k²)`.
3. Applying the finite-dimensional spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`) on
   `W` gives the finite set `A` of real eigenvalues with `|A| ≤ 2 ^ (12 k²) ≤ exp (12 k²)`,
   exact characterization `levels k S A`, and Rayleigh–Ritz attainment `sectorGroundEnergy = min A`.
-/

namespace OMA.Proof_kagome_R2_H1

open OMA.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133
open scoped BigOperators ComplexConjugate

/- ### Part 1: Basic properties of `swapSites`, `spinDot`, Hermiticity, and commutation -/

private lemma swapSites_comm {L : ℕ} (i j : Site L) (σ : SpinConfig L) :
    swapSites i j σ = swapSites j i σ := by
  funext s
  simp only [swapSites]
  by_cases hi : s = i
  · subst hi
    by_cases hj : s = j
    · subst hj; simp
    · simp [hj]
  · by_cases hj : s = j
    · subst hj; simp [hi]
    · simp [hi, hj]

private lemma swapSites_invol {L : ℕ} (i j : Site L) (σ : SpinConfig L) :
    swapSites i j (swapSites i j σ) = σ := by
  funext s
  simp only [swapSites]
  by_cases hi : s = i
  · subst hi
    by_cases hj : s = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · by_cases hj : s = j
    · subst hj; simp [hi]
    · simp [hi, hj]

private lemma swapSites_eq_iff {L : ℕ} (i j : Site L) (σ τ : SpinConfig L) :
    σ = swapSites i j τ ↔ swapSites i j σ = τ := by
  constructor
  · intro h; rw [h, swapSites_invol]
  · intro h; rw [← h, swapSites_invol]

private lemma swapSites_comp_swap {L : ℕ} (i j u v : Site L) (σ : SpinConfig L) :
    swapSites i j (swapSites u v σ) =
      swapSites (Equiv.swap i j u) (Equiv.swap i j v) (swapSites i j σ) := by
  funext s
  have h1 : ∀ a b t (τ : SpinConfig L), swapSites a b τ t = τ (Equiv.swap a b t) := by
    intro a b t τ
    simp only [swapSites, Equiv.swap_apply_def]
    split_ifs <;> rfl
  rw [h1, h1, h1, h1]
  congr 1
  let e : Site L ≃ Site L := Equiv.swap i j
  have hconj : ∀ t : Site L,
      Equiv.swap (e u) (e v) (e t) = e (Equiv.swap u v t) := by
    intro t
    by_cases htu : t = u
    · subst htu; simp
    · by_cases htv : t = v
      · subst htv; simp
      · rw [Equiv.swap_apply_of_ne_of_ne htu htv,
            Equiv.swap_apply_of_ne_of_ne (e.injective.ne htu) (e.injective.ne htv)]
  have h2 := congrArg e (hconj (e s))
  simpa only [e, Equiv.swap_apply_self] using h2.symm

private lemma spinDot_mulVec {L : ℕ} (i j : Site L) (ψ : SpinConfig L → ℂ) (σ : SpinConfig L) :
    ((spinDot i j).mulVec ψ) σ = (1 / 2 : ℂ) * ψ (swapSites i j σ) - (1 / 4 : ℂ) * ψ σ := by
  simp only [Matrix.mulVec, dotProduct, spinDot, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ τ : SpinConfig L, (if σ = swapSites i j τ then (1 / 2 : ℂ) else 0) * ψ τ =
      (1 / 2 : ℂ) * ψ (swapSites i j σ) := by
    rw [Finset.sum_eq_single (swapSites i j σ)]
    · rw [swapSites_invol, if_pos rfl]
    · intro τ _ hne
      rw [if_neg]
      · simp
      · intro heq
        exact hne ((swapSites_eq_iff i j σ τ).mp heq).symm
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ τ : SpinConfig L, (if σ = τ then (1 / 4 : ℂ) else 0) * ψ τ =
      (1 / 4 : ℂ) * ψ σ := by
    rw [Finset.sum_eq_single σ]
    · rw [if_pos rfl]
    · intro τ _ hne
      rw [if_neg (Ne.symm hne), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2]

private lemma spinDot_isHermitian {L : ℕ} (i j : Site L) : (spinDot i j).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, spinDot, Matrix.of_apply, star_sub]
  have h1 : star (if τ = swapSites i j σ then (1 / 2 : ℂ) else 0) =
      if σ = swapSites i j τ then (1 / 2 : ℂ) else 0 := by
    by_cases h : σ = swapSites i j τ
    · have h' : τ = swapSites i j σ := ((swapSites_eq_iff i j σ τ).mp h).symm
      rw [if_pos h, if_pos h']
      norm_num
    · have h' : τ ≠ swapSites i j σ := fun heq => h ((swapSites_eq_iff i j σ τ).mpr heq.symm)
      rw [if_neg h, if_neg h']
      simp
  have h2 : star (if τ = σ then (1 / 4 : ℂ) else 0) = if σ = τ then (1 / 4 : ℂ) else 0 := by
    by_cases h : σ = τ
    · rw [if_pos h, if_pos h.symm]; norm_num
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  rw [h1, h2]

private lemma kagomeHamiltonian_isHermitian (L : ℕ) : (kagomeHamiltonian L).IsHermitian := by
  unfold kagomeHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun b _ => spinDot_isHermitian _ _

private lemma totalSpinSq_mulVec {L : ℕ} (ψ : SpinConfig L → ℂ) (σ : SpinConfig L) :
    ((totalSpinSq L).mulVec ψ) σ =
      ((3 : ℂ) / 4) * (Fintype.card (Site L) : ℂ) * ψ σ +
        ∑ u : Site L, ∑ v : Site L,
          if u ≠ v then ((1 / 2 : ℂ) * ψ (swapSites u v σ) - (1 / 4 : ℂ) * ψ σ) else 0 := by
  unfold totalSpinSq
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u ≠ v
  · rw [if_pos huv, if_pos huv, spinDot_mulVec]
  · rw [if_neg huv, if_neg huv, Matrix.zero_mulVec]; rfl

private lemma swap_comm_totalSpinSq_mulVec {L : ℕ} (i j : Site L) (ψ : SpinConfig L → ℂ)
    (σ : SpinConfig L) :
    ((totalSpinSq L).mulVec (fun τ => ψ (swapSites i j τ))) σ =
      ((totalSpinSq L).mulVec ψ) (swapSites i j σ) := by
  rw [totalSpinSq_mulVec, totalSpinSq_mulVec]
  congr 1
  let e : Site L ≃ Site L := Equiv.swap i j
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hne : e u ≠ e v ↔ u ≠ v := e.injective.ne_iff
  by_cases huv : u ≠ v
  · rw [if_pos huv, if_pos (hne.mpr huv), swapSites_comp_swap]
    simp only [e, Equiv.swap_apply_self]
  · rw [if_neg huv, if_neg (mt hne.mp huv)]

private lemma spinDot_comm_totalSpinSq_mulVec {L : ℕ} (i j : Site L) (ψ : SpinConfig L → ℂ) :
    (totalSpinSq L).mulVec ((spinDot i j).mulVec ψ) =
      (spinDot i j).mulVec ((totalSpinSq L).mulVec ψ) := by
  funext σ
  have hfun : (spinDot i j).mulVec ψ =
      (1 / 2 : ℂ) • (fun τ => ψ (swapSites i j τ)) - (1 / 4 : ℂ) • ψ := by
    funext τ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, spinDot_mulVec]
  rw [hfun, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    swap_comm_totalSpinSq_mulVec, spinDot_mulVec]

private lemma kagomeHamiltonian_comm_totalSpinSq_mulVec (L : ℕ) (ψ : SpinConfig L → ℂ) :
    (totalSpinSq L).mulVec ((kagomeHamiltonian L).mulVec ψ) =
      (kagomeHamiltonian L).mulVec ((totalSpinSq L).mulVec ψ) := by
  unfold kagomeHamiltonian
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact spinDot_comm_totalSpinSq_mulVec _ _ ψ

/- ### Part 2: Explicit nonzero eigenstates in the `S = 0` and `S = 1` sectors -/

private abbrev PairIdx (k : ℕ) := Fin k × Fin (2 * k) × Fin 3

private def pairEquiv (k : ℕ) : Site (2 * k) ≃ PairIdx k × Bool where
  toFun u := ((⟨u.1.val / 2, by omega⟩, u.2.1, u.2.2), decide (u.1.val % 2 = 1))
  invFun p := (⟨2 * p.1.1.val + match p.2 with | false => 0 | true => 1, by
    rcases p with ⟨⟨⟨a, ha⟩, y, s⟩, b⟩; cases b <;> dsimp <;> omega⟩, p.1.2.1, p.1.2.2)
  left_inv u := by
    rcases u with ⟨⟨x, hx⟩, y, s⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega
  right_inv p := by
    rcases p with ⟨⟨⟨a, ha⟩, y, s⟩, b⟩
    cases b <;> dsimp <;> simp only [Prod.mk.injEq, Fin.mk.injEq, and_true] <;>
      refine ⟨by omega, ?_⟩ <;> simp <;> omega

private def pSite {k : ℕ} (r : PairIdx k) : Site (2 * k) := (pairEquiv k).symm (r, false)
private def qSite {k : ℕ} (r : PairIdx k) : Site (2 * k) := (pairEquiv k).symm (r, true)

private lemma pSite_ne_qSite {k : ℕ} (r : PairIdx k) : pSite r ≠ qSite r := by
  intro h
  have h' := (pairEquiv k).symm.injective h
  simp at h'

private lemma pSite_ne_of_ne {k : ℕ} {r s : PairIdx k} (h : r ≠ s) : pSite r ≠ pSite s := by
  intro heq
  exact h (congrArg Prod.fst ((pairEquiv k).symm.injective heq))

private lemma pSite_ne_qSite_of_ne {k : ℕ} {r s : PairIdx k} (h : r ≠ s) : pSite r ≠ qSite s := by
  intro heq
  exact h (congrArg Prod.fst ((pairEquiv k).symm.injective heq))

private lemma qSite_ne_pSite_of_ne {k : ℕ} {r s : PairIdx k} (h : r ≠ s) : qSite r ≠ pSite s := by
  intro heq
  exact h (congrArg Prod.fst ((pairEquiv k).symm.injective heq))

private lemma qSite_ne_of_ne {k : ℕ} {r s : PairIdx k} (h : r ≠ s) : qSite r ≠ qSite s := by
  intro heq
  exact h (congrArg Prod.fst ((pairEquiv k).symm.injective heq))

private def sVal (a b : Fin 2) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private def tVal (a b : Fin 2) : ℤ :=
  if a = 0 ∧ b = 0 then 1 else 0

private lemma sVal_swap (a b : Fin 2) : sVal b a = -sVal a b := by
  revert a b; decide

private lemma tVal_swap (a b : Fin 2) : tVal b a = tVal a b := by
  revert a b; decide

private lemma ss_cross_id (a b c d : Fin 2) :
    sVal c b * sVal a d + sVal d b * sVal c a + sVal a c * sVal b d + sVal a d * sVal c b =
      2 * (sVal a b * sVal c d) := by
  revert a b c d; decide

private lemma ts_cross_id (a b c d : Fin 2) :
    tVal c b * sVal a d + tVal d b * sVal c a + tVal a c * sVal b d + tVal a d * sVal c b =
      2 * (tVal a b * sVal c d) := by
  revert a b c d; decide

private lemma st_cross_id (a b c d : Fin 2) :
    sVal c b * tVal a d + sVal d b * tVal c a + sVal a c * tVal b d + sVal a d * tVal c b =
      2 * (sVal a b * tVal c d) := by
  revert a b c d; decide

private def dimerState {k : ℕ} (w : PairIdx k → Fin 2 → Fin 2 → ℤ)
    (σ : SpinConfig (2 * k)) : ℂ :=
  ∏ r : PairIdx k, (w r (σ (pSite r)) (σ (qSite r)) : ℂ)

private lemma dimerState_swap_same {k : ℕ} (w : PairIdx k → Fin 2 → Fin 2 → ℤ)
    (r : PairIdx k) (σ : SpinConfig (2 * k))
    (hswap : ∀ a b, w r b a = (if w r = sVal then -w r a b else w r a b)) :
    dimerState w (swapSites (pSite r) (qSite r) σ) =
      (if w r = sVal then (-1 : ℂ) else 1) * dimerState w σ := by
  unfold dimerState
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have hpr : swapSites (pSite r) (qSite r) σ (pSite r) = σ (qSite r) := by
    simp [swapSites]
  have hqr : swapSites (pSite r) (qSite r) σ (qSite r) = σ (pSite r) := by
    simp [swapSites, (pSite_ne_qSite r).symm]
  have hrest :
      ∏ t ∈ Finset.univ.erase r,
          (w t (swapSites (pSite r) (qSite r) σ (pSite t))
               (swapSites (pSite r) (qSite r) σ (qSite t)) : ℂ) =
      ∏ t ∈ Finset.univ.erase r, (w t (σ (pSite t)) (σ (qSite t)) : ℂ) := by
    refine Finset.prod_congr rfl fun t ht => ?_
    have htr : t ≠ r := Finset.ne_of_mem_erase ht
    have h1 : swapSites (pSite r) (qSite r) σ (pSite t) = σ (pSite t) := by
      simp [swapSites, pSite_ne_of_ne htr, pSite_ne_qSite_of_ne htr]
    have h2 : swapSites (pSite r) (qSite r) σ (qSite t) = σ (qSite t) := by
      simp [swapSites, qSite_ne_pSite_of_ne htr, qSite_ne_of_ne htr]
    rw [h1, h2]
  rw [hpr, hqr, hrest, hswap]
  split_ifs <;> push_cast <;> ring

private lemma dimerState_swap_cross {k : ℕ} (w : PairIdx k → Fin 2 → Fin 2 → ℤ)
    {r s : PairIdx k} (hrs : r ≠ s) (σ : SpinConfig (2 * k))
    (hid : ∀ a b c d : Fin 2,
      w r c b * w s a d + w r d b * w s c a + w r a c * w s b d + w r a d * w s c b =
        2 * (w r a b * w s c d)) :
    dimerState w (swapSites (pSite r) (pSite s) σ) +
      dimerState w (swapSites (pSite r) (qSite s) σ) +
      dimerState w (swapSites (qSite r) (pSite s) σ) +
      dimerState w (swapSites (qSite r) (qSite s) σ) =
      2 * dimerState w σ := by
  let rest : Finset (PairIdx k) := (Finset.univ.erase r).erase s
  have hsplit : ∀ τ : SpinConfig (2 * k),
      dimerState w τ =
        (w r (τ (pSite r)) (τ (qSite r)) : ℂ) *
        (w s (τ (pSite s)) (τ (qSite s)) : ℂ) *
        ∏ t ∈ rest, (w t (τ (pSite t)) (τ (qSite t)) : ℂ) := by
    intro τ
    unfold dimerState
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase (Finset.univ.erase r) _
          (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩),
        mul_assoc]
  have hprod_eq : ∀ (u v : Site (2 * k)),
      (u = pSite r ∨ u = qSite r) → (v = pSite s ∨ v = qSite s) →
      ∏ t ∈ rest,
          (w t (swapSites u v σ (pSite t)) (swapSites u v σ (qSite t)) : ℂ) =
      ∏ t ∈ rest, (w t (σ (pSite t)) (σ (qSite t)) : ℂ) := by
    intro u v hu hv
    refine Finset.prod_congr rfl fun t ht => ?_
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have htr : t ≠ r := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
    have hpt_u : pSite t ≠ u := by
      rcases hu with rfl | rfl
      · exact pSite_ne_of_ne htr
      · exact pSite_ne_qSite_of_ne htr
    have hpt_v : pSite t ≠ v := by
      rcases hv with rfl | rfl
      · exact pSite_ne_of_ne hts
      · exact pSite_ne_qSite_of_ne hts
    have hqt_u : qSite t ≠ u := by
      rcases hu with rfl | rfl
      · exact qSite_ne_pSite_of_ne htr
      · exact qSite_ne_of_ne htr
    have hqt_v : qSite t ≠ v := by
      rcases hv with rfl | rfl
      · exact qSite_ne_pSite_of_ne hts
      · exact qSite_ne_of_ne hts
    simp [swapSites, hpt_u, hpt_v, hqt_u, hqt_v]
  rw [hsplit, hsplit, hsplit, hsplit, hsplit]
  rw [hprod_eq (pSite r) (pSite s) (Or.inl rfl) (Or.inl rfl),
      hprod_eq (pSite r) (qSite s) (Or.inl rfl) (Or.inr rfl),
      hprod_eq (qSite r) (pSite s) (Or.inr rfl) (Or.inl rfl),
      hprod_eq (qSite r) (qSite s) (Or.inr rfl) (Or.inr rfl)]
  have hpp_pr : swapSites (pSite r) (pSite s) σ (pSite r) = σ (pSite s) := by simp [swapSites]
  have hpp_qr : swapSites (pSite r) (pSite s) σ (qSite r) = σ (qSite r) := by
    simp [swapSites, (pSite_ne_qSite r).symm, qSite_ne_pSite_of_ne hrs]
  have hpp_ps : swapSites (pSite r) (pSite s) σ (pSite s) = σ (pSite r) := by
    simp [swapSites, pSite_ne_of_ne hrs.symm]
  have hpp_qs : swapSites (pSite r) (pSite s) σ (qSite s) = σ (qSite s) := by
    simp [swapSites, qSite_ne_pSite_of_ne hrs.symm, (pSite_ne_qSite s).symm]
  have hpq_pr : swapSites (pSite r) (qSite s) σ (pSite r) = σ (qSite s) := by simp [swapSites]
  have hpq_qr : swapSites (pSite r) (qSite s) σ (qSite r) = σ (qSite r) := by
    simp [swapSites, (pSite_ne_qSite r).symm, qSite_ne_of_ne hrs]
  have hpq_ps : swapSites (pSite r) (qSite s) σ (pSite s) = σ (pSite s) := by
    simp [swapSites, pSite_ne_of_ne hrs.symm, pSite_ne_qSite s]
  have hpq_qs : swapSites (pSite r) (qSite s) σ (qSite s) = σ (pSite r) := by
    simp [swapSites, qSite_ne_pSite_of_ne hrs.symm]
  have hqp_pr : swapSites (qSite r) (pSite s) σ (pSite r) = σ (pSite r) := by
    simp [swapSites, pSite_ne_qSite r, pSite_ne_of_ne hrs]
  have hqp_qr : swapSites (qSite r) (pSite s) σ (qSite r) = σ (pSite s) := by simp [swapSites]
  have hqp_ps : swapSites (qSite r) (pSite s) σ (pSite s) = σ (qSite r) := by
    simp [swapSites, pSite_ne_qSite_of_ne hrs.symm]
  have hqp_qs : swapSites (qSite r) (pSite s) σ (qSite s) = σ (qSite s) := by
    simp [swapSites, qSite_ne_of_ne hrs.symm, (pSite_ne_qSite s).symm]
  have hqq_pr : swapSites (qSite r) (qSite s) σ (pSite r) = σ (pSite r) := by
    simp [swapSites, pSite_ne_qSite r, pSite_ne_qSite_of_ne hrs]
  have hqq_qr : swapSites (qSite r) (qSite s) σ (qSite r) = σ (qSite s) := by simp [swapSites]
  have hqq_ps : swapSites (qSite r) (qSite s) σ (pSite s) = σ (pSite s) := by
    simp [swapSites, pSite_ne_qSite_of_ne hrs.symm, pSite_ne_qSite s]
  have hqq_qs : swapSites (qSite r) (qSite s) σ (qSite s) = σ (qSite r) := by
    simp [swapSites, qSite_ne_of_ne hrs.symm]
  rw [hpp_pr, hpp_qr, hpp_ps, hpp_qs, hpq_pr, hpq_qr, hpq_ps, hpq_qs,
      hqp_pr, hqp_qr, hqp_ps, hqp_qs, hqq_pr, hqq_qr, hqq_ps, hqq_qs]
  have hcast := congrArg (Int.cast : ℤ → ℂ)
    (hid (σ (pSite r)) (σ (qSite r)) (σ (pSite s)) (σ (qSite s)))
  push_cast at hcast
  linear_combination (∏ t ∈ rest, (w t (σ (pSite t)) (σ (qSite t)) : ℂ)) * hcast

private lemma sum_site_eq_pairs {k : ℕ} (F : Site (2 * k) → ℂ) :
    ∑ u : Site (2 * k), F u = ∑ r : PairIdx k, (F (pSite r) + F (qSite r)) := by
  rw [← Equiv.sum_comp (pairEquiv k).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_bool, pSite, qSite, add_comm]

private lemma card_pairIdx (k : ℕ) : Fintype.card (PairIdx k) = 6 * k ^ 2 := by
  simp only [PairIdx, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma card_site_two_mul (k : ℕ) : Fintype.card (Site (2 * k)) = 12 * k ^ 2 := by
  simp only [Site, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma exists_nonzero_in_sector (k : ℕ) (hk : 1 ≤ k) (S : ℕ) (hS : S ≤ 1) :
    ∃ ψ : SpinConfig (2 * k) → ℂ, ψ ≠ 0 ∧ InTotalSpinSector (2 * k) S ψ := by
  have hcardS : (Fintype.card (Site (2 * k)) : ℂ) = 2 * (Fintype.card (PairIdx k) : ℂ) := by
    rw [card_site_two_mul, card_pairIdx]; push_cast; ring
  have htotal_split : ∀ (ψ : SpinConfig (2 * k) → ℂ) (σ : SpinConfig (2 * k)),
      ((totalSpinSq (2 * k)).mulVec ψ) σ =
        ((3 : ℂ) / 4 * (Fintype.card (Site (2 * k)) : ℂ) -
          (1 / 4 : ℂ) * ((Fintype.card (Site (2 * k)) : ℂ) *
            ((Fintype.card (Site (2 * k)) : ℂ) - 1))) * ψ σ +
        (1 / 2 : ℂ) *
          (∑ r : PairIdx k,
              (ψ (swapSites (pSite r) (qSite r) σ) + ψ (swapSites (qSite r) (pSite r) σ)) +
           ∑ r : PairIdx k, ∑ s ∈ Finset.univ.erase r,
              (ψ (swapSites (pSite r) (pSite s) σ) + ψ (swapSites (pSite r) (qSite s) σ) +
               ψ (swapSites (qSite r) (pSite s) σ) + ψ (swapSites (qSite r) (qSite s) σ))) := by
    intro ψ σ
    rw [totalSpinSq_mulVec]
    have hsplit_if :
        (∑ u : Site (2 * k), ∑ v : Site (2 * k),
          if u ≠ v then ((1 / 2 : ℂ) * ψ (swapSites u v σ) - (1 / 4 : ℂ) * ψ σ) else 0) =
        (1 / 2 : ℂ) * (∑ u : Site (2 * k), ∑ v : Site (2 * k),
          if u ≠ v then ψ (swapSites u v σ) else 0) -
        (1 / 4 : ℂ) * ((Fintype.card (Site (2 * k)) : ℂ) *
          ((Fintype.card (Site (2 * k)) : ℂ) - 1)) * ψ σ := by
      have h1 : ∀ u v : Site (2 * k),
          (if u ≠ v then ((1 / 2 : ℂ) * ψ (swapSites u v σ) - (1 / 4 : ℂ) * ψ σ) else 0) =
          (1 / 2 : ℂ) * (if u ≠ v then ψ (swapSites u v σ) else 0) -
          (1 / 4 : ℂ) * (if u ≠ v then (1 : ℂ) else 0) * ψ σ := by
        intro u v; split_ifs <;> ring
      have hcnt : (∑ u : Site (2 * k), ∑ v : Site (2 * k), if u ≠ v then (1 : ℂ) else 0) =
          (Fintype.card (Site (2 * k)) : ℂ) * ((Fintype.card (Site (2 * k)) : ℂ) - 1) := by
        have hinner : ∀ u : Site (2 * k),
            (∑ v : Site (2 * k), if u ≠ v then (1 : ℂ) else 0) =
              (Fintype.card (Site (2 * k)) : ℂ) - 1 := by
          intro u
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
          have h2 : ∑ v ∈ Finset.univ.erase u, (if u ≠ v then (1 : ℂ) else 0) =
              ∑ _v ∈ Finset.univ.erase u, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [if_pos (Finset.ne_of_mem_erase hv).symm]
          rw [h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, nsmul_eq_mul, mul_one,
            Nat.cast_sub (by rw [card_site_two_mul]; nlinarith)]
          simp
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc
        (∑ u : Site (2 * k), ∑ v : Site (2 * k),
            if u ≠ v then ((1 / 2 : ℂ) * ψ (swapSites u v σ) - (1 / 4 : ℂ) * ψ σ) else 0)
            = ∑ u : Site (2 * k), ∑ v : Site (2 * k),
                ((1 / 2 : ℂ) * (if u ≠ v then ψ (swapSites u v σ) else 0) -
                 (1 / 4 : ℂ) * (if u ≠ v then (1 : ℂ) else 0) * ψ σ) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h1 u v
        _ = (∑ u : Site (2 * k), ∑ v : Site (2 * k),
                (1 / 2 : ℂ) * (if u ≠ v then ψ (swapSites u v σ) else 0)) -
            (∑ u : Site (2 * k), ∑ v : Site (2 * k),
                (1 / 4 : ℂ) * (if u ≠ v then (1 : ℂ) else 0) * ψ σ) := by
              simp_rw [Finset.sum_sub_distrib]
        _ = (1 / 2 : ℂ) * (∑ u : Site (2 * k), ∑ v : Site (2 * k),
                if u ≠ v then ψ (swapSites u v σ) else 0) -
            (1 / 4 : ℂ) * (∑ u : Site (2 * k), ∑ v : Site (2 * k),
                if u ≠ v then (1 : ℂ) else 0) * ψ σ := by
              congr 1
              · simp_rw [← Finset.mul_sum]
              · simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (1 / 2 : ℂ) * (∑ u : Site (2 * k), ∑ v : Site (2 * k),
                if u ≠ v then ψ (swapSites u v σ) else 0) -
            (1 / 4 : ℂ) * ((Fintype.card (Site (2 * k)) : ℂ) *
              ((Fintype.card (Site (2 * k)) : ℂ) - 1)) * ψ σ := by
              rw [hcnt]
    rw [hsplit_if]
    have hpair_sum :
        (∑ u : Site (2 * k), ∑ v : Site (2 * k), if u ≠ v then ψ (swapSites u v σ) else 0) =
        ∑ r : PairIdx k,
            (ψ (swapSites (pSite r) (qSite r) σ) + ψ (swapSites (qSite r) (pSite r) σ)) +
        ∑ r : PairIdx k, ∑ s ∈ Finset.univ.erase r,
            (ψ (swapSites (pSite r) (pSite s) σ) + ψ (swapSites (pSite r) (qSite s) σ) +
             ψ (swapSites (qSite r) (pSite s) σ) + ψ (swapSites (qSite r) (qSite s) σ)) := by
      rw [sum_site_eq_pairs]
      simp_rw [sum_site_eq_pairs]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, add_zero,
        pSite_ne_qSite r, (pSite_ne_qSite r).symm, not_false_eq_true]
      have hrest :
          (∑ s ∈ Finset.univ.erase r,
              ((if pSite r ≠ pSite s then ψ (swapSites (pSite r) (pSite s) σ) else 0) +
               (if pSite r ≠ qSite s then ψ (swapSites (pSite r) (qSite s) σ) else 0))) +
          (∑ s ∈ Finset.univ.erase r,
              ((if qSite r ≠ pSite s then ψ (swapSites (qSite r) (pSite s) σ) else 0) +
               (if qSite r ≠ qSite s then ψ (swapSites (qSite r) (qSite s) σ) else 0))) =
          ∑ s ∈ Finset.univ.erase r,
              (ψ (swapSites (pSite r) (pSite s) σ) + ψ (swapSites (pSite r) (qSite s) σ) +
               ψ (swapSites (qSite r) (pSite s) σ) + ψ (swapSites (qSite r) (qSite s) σ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
        rw [if_pos (pSite_ne_of_ne hrs), if_pos (pSite_ne_qSite_of_ne hrs),
            if_pos (qSite_ne_pSite_of_ne hrs), if_pos (qSite_ne_of_ne hrs)]
        ring
      linear_combination hrest
    rw [hpair_sum]
    ring
  have hS01 : S = 0 ∨ S = 1 := by omega
  rcases hS01 with rfl | rfl
  · let w : PairIdx k → Fin 2 → Fin 2 → ℤ := fun _ => sVal
    refine ⟨dimerState w, ?_, ?_⟩
    · intro h0
      let σ0 : SpinConfig (2 * k) := fun u => if (pairEquiv k u).2 then 1 else 0
      have hval : dimerState w σ0 = 1 := by
        unfold dimerState
        refine Finset.prod_eq_one fun r _ => ?_
        have hp : σ0 (pSite r) = 0 := by simp [σ0, pSite]
        have hq : σ0 (qSite r) = 1 := by simp [σ0, qSite]
        rw [hp, hq]; norm_num [w, sVal]
      have := congrFun h0 σ0
      rw [hval] at this
      exact one_ne_zero this
    · unfold InTotalSpinSector
      funext σ
      rw [htotal_split]
      have hsame : ∀ r : PairIdx k,
          dimerState w (swapSites (pSite r) (qSite r) σ) +
            dimerState w (swapSites (qSite r) (pSite r) σ) = (-2 : ℂ) * dimerState w σ := by
        intro r
        rw [swapSites_comm (qSite r) (pSite r)]
        have hs := dimerState_swap_same w r σ (fun a b => by
          dsimp only [w]; rw [if_pos rfl]; exact sVal_swap a b)
        simp only [w, ↓reduceIte] at hs
        rw [hs]
        ring
      have hcross : ∀ (r : PairIdx k) (s : PairIdx k), s ∈ Finset.univ.erase r →
          dimerState w (swapSites (pSite r) (pSite s) σ) +
            dimerState w (swapSites (pSite r) (qSite s) σ) +
            dimerState w (swapSites (qSite r) (pSite s) σ) +
            dimerState w (swapSites (qSite r) (qSite s) σ) = 2 * dimerState w σ := by
        intro r s hs
        exact dimerState_swap_cross w (Finset.ne_of_mem_erase hs).symm σ ss_cross_id
      simp_rw [hsame]
      have hcsum :
          (∑ r : PairIdx k, ∑ s ∈ Finset.univ.erase r,
            (dimerState w (swapSites (pSite r) (pSite s) σ) +
              dimerState w (swapSites (pSite r) (qSite s) σ) +
              dimerState w (swapSites (qSite r) (pSite s) σ) +
              dimerState w (swapSites (qSite r) (qSite s) σ))) =
          (Fintype.card (PairIdx k) : ℂ) * ((Fintype.card (PairIdx k) : ℂ) - 1) *
            (2 * dimerState w σ) := by
        have h1 : ∀ r : PairIdx k,
            (∑ s ∈ Finset.univ.erase r,
              (dimerState w (swapSites (pSite r) (pSite s) σ) +
                dimerState w (swapSites (pSite r) (qSite s) σ) +
                dimerState w (swapSites (qSite r) (pSite s) σ) +
                dimerState w (swapSites (qSite r) (qSite s) σ))) =
            ((Fintype.card (PairIdx k) : ℂ) - 1) * (2 * dimerState w σ) := by
          intro r
          rw [Finset.sum_congr rfl (hcross r), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub (by rw [card_pairIdx]; nlinarith)]
          simp
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      rw [hcsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardS]
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_zero, zero_mul]
      ring
  · let r0 : PairIdx k := (⟨0, by omega⟩, ⟨0, by omega⟩, 0)
    let w : PairIdx k → Fin 2 → Fin 2 → ℤ := fun r => if r = r0 then tVal else sVal
    have hts_ne : tVal ≠ sVal := by
      intro h
      have := congrFun (congrFun h 0) 0
      simp [tVal, sVal] at this
    refine ⟨dimerState w, ?_, ?_⟩
    · intro h0
      let σ1 : SpinConfig (2 * k) := fun u =>
        if (pairEquiv k u).1 = r0 then 0 else if (pairEquiv k u).2 then 1 else 0
      have hval : dimerState w σ1 = 1 := by
        unfold dimerState
        refine Finset.prod_eq_one fun r _ => ?_
        by_cases hr : r = r0
        · rw [hr]
          have hp : σ1 (pSite r0) = 0 := by simp [σ1, pSite]
          have hq : σ1 (qSite r0) = 0 := by simp [σ1, qSite]
          rw [hp, hq]; norm_num [w, tVal]
        · have hp : σ1 (pSite r) = 0 := by simp [σ1, pSite, hr]
          have hq : σ1 (qSite r) = 1 := by simp [σ1, qSite, hr]
          rw [hp, hq]; simp [w, hr, sVal]
      have := congrFun h0 σ1
      rw [hval] at this
      exact one_ne_zero this
    · unfold InTotalSpinSector
      funext σ
      rw [htotal_split]
      have hsame_r0 :
          dimerState w (swapSites (pSite r0) (qSite r0) σ) +
            dimerState w (swapSites (qSite r0) (pSite r0) σ) = (2 : ℂ) * dimerState w σ := by
        rw [swapSites_comm (qSite r0) (pSite r0)]
        have hs := dimerState_swap_same w r0 σ (fun a b => by
          simp only [w, ↓reduceIte, hts_ne]; exact tVal_swap a b)
        simp only [w, ↓reduceIte, hts_ne] at hs
        rw [hs]
        ring
      have hsame_ne : ∀ r : PairIdx k, r ≠ r0 →
          dimerState w (swapSites (pSite r) (qSite r) σ) +
            dimerState w (swapSites (qSite r) (pSite r) σ) = (-2 : ℂ) * dimerState w σ := by
        intro r hr
        rw [swapSites_comm (qSite r) (pSite r)]
        have hs := dimerState_swap_same w r σ (fun a b => by
          simp only [w, if_neg hr, ↓reduceIte]; exact sVal_swap a b)
        simp only [w, if_neg hr, ↓reduceIte] at hs
        rw [hs]
        ring
      have hsame_sum :
          (∑ r : PairIdx k,
            (dimerState w (swapSites (pSite r) (qSite r) σ) +
              dimerState w (swapSites (qSite r) (pSite r) σ))) =
          ((2 : ℂ) + ((Fintype.card (PairIdx k) : ℂ) - 1) * (-2 : ℂ)) * dimerState w σ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0), hsame_r0]
        have hrest :
            ∑ r ∈ Finset.univ.erase r0,
              (dimerState w (swapSites (pSite r) (qSite r) σ) +
                dimerState w (swapSites (qSite r) (pSite r) σ)) =
            ((Fintype.card (PairIdx k) : ℂ) - 1) * (-2 * dimerState w σ) := by
          rw [Finset.sum_congr rfl (fun r hr => hsame_ne r (Finset.ne_of_mem_erase hr)),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r0),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by rw [card_pairIdx]; nlinarith)]
          simp
        rw [hrest]
        ring
      have hcross : ∀ (r : PairIdx k) (s : PairIdx k), s ∈ Finset.univ.erase r →
          dimerState w (swapSites (pSite r) (pSite s) σ) +
            dimerState w (swapSites (pSite r) (qSite s) σ) +
            dimerState w (swapSites (qSite r) (pSite s) σ) +
            dimerState w (swapSites (qSite r) (qSite s) σ) = 2 * dimerState w σ := by
        intro r s hs
        have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
        refine dimerState_swap_cross w hrs σ ?_
        by_cases hr : r = r0
        · have hs0 : s ≠ r0 := hr ▸ hrs.symm
          simp only [w, if_pos hr, if_neg hs0]
          exact ts_cross_id
        · by_cases hs0 : s = r0
          · simp only [w, if_neg hr, if_pos hs0]
            exact st_cross_id
          · simp only [w, if_neg hr, if_neg hs0]
            exact ss_cross_id
      have hcsum :
          (∑ r : PairIdx k, ∑ s ∈ Finset.univ.erase r,
            (dimerState w (swapSites (pSite r) (pSite s) σ) +
              dimerState w (swapSites (pSite r) (qSite s) σ) +
              dimerState w (swapSites (qSite r) (pSite s) σ) +
              dimerState w (swapSites (qSite r) (qSite s) σ))) =
          (Fintype.card (PairIdx k) : ℂ) * ((Fintype.card (PairIdx k) : ℂ) - 1) *
            (2 * dimerState w σ) := by
        have h1 : ∀ r : PairIdx k,
            (∑ s ∈ Finset.univ.erase r,
              (dimerState w (swapSites (pSite r) (pSite s) σ) +
                dimerState w (swapSites (pSite r) (qSite s) σ) +
                dimerState w (swapSites (qSite r) (pSite s) σ) +
                dimerState w (swapSites (qSite r) (qSite s) σ))) =
            ((Fintype.card (PairIdx k) : ℂ) - 1) * (2 * dimerState w σ) := by
          intro r
          rw [Finset.sum_congr rfl (hcross r), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub (by rw [card_pairIdx]; nlinarith)]
          simp
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      rw [hsame_sum, hcsum, hcardS]
      simp only [Pi.smul_apply, smul_eq_mul]
      norm_num
      ring

/- ### Part 3: Spectral theorem and Rayleigh–Ritz on the `S`-sector eigenspace -/

private lemma normSqVec_eq_norm_sq {L : ℕ} (v : EuclideanSpace ℂ (SpinConfig L)) :
    normSqVec v.ofLp = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold normSqVec
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.normSq_eq_norm_sq]

private lemma expectRe_eq_inner {L : ℕ} (A : Matrix (SpinConfig L) (SpinConfig L) ℂ)
    (v : EuclideanSpace ℂ (SpinConfig L)) :
    expectRe A v.ofLp = (@inner ℂ _ _ v (WithLp.toLp 2 (A.mulVec v.ofLp))).re := by
  unfold expectRe
  rw [PiLp.inner_apply, Complex.re_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [RCLike.inner_apply, mul_comm]

private lemma two_pow_le_exp (m : ℕ) : ((2 ^ m : ℕ) : ℝ) ≤ Real.exp (m : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc
    ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    _ ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2 m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

theorem main :
    OMA.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R2.H1 := by
  dsimp only [OMA.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R2.H1]
  intro k hk S hS
  let L := 2 * k
  let H := kagomeHamiltonian L
  let T : EuclideanSpace ℂ (SpinConfig L) →ₗ[ℂ] EuclideanSpace ℂ (SpinConfig L) :=
    Matrix.toEuclideanLin H
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (kagomeHamiltonian_isHermitian L)
  let W : Submodule ℂ (EuclideanSpace ℂ (SpinConfig L)) :=
    { carrier := {v | InTotalSpinSector L S v.ofLp}
      add_mem' := by
        intro a b ha hb
        show (totalSpinSq L).mulVec (a + b).ofLp = ((S * (S + 1) : ℕ) : ℂ) • (a + b).ofLp
        rw [WithLp.ofLp_add, Matrix.mulVec_add, ha, hb, smul_add]
      zero_mem' := by
        show (totalSpinSq L).mulVec (0 : EuclideanSpace ℂ (SpinConfig L)).ofLp =
          ((S * (S + 1) : ℕ) : ℂ) • (0 : EuclideanSpace ℂ (SpinConfig L)).ofLp
        rw [WithLp.ofLp_zero, Matrix.mulVec_zero, smul_zero]
      smul_mem' := by
        intro c a ha
        show (totalSpinSq L).mulVec (c • a).ofLp = ((S * (S + 1) : ℕ) : ℂ) • (c • a).ofLp
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, ha, smul_comm] }
  have hW_inv : ∀ v ∈ W, T v ∈ W := by
    intro v hv
    show (totalSpinSq L).mulVec (H.mulVec v.ofLp) = ((S * (S + 1) : ℕ) : ℂ) • H.mulVec v.ofLp
    rw [kagomeHamiltonian_comm_totalSpinSq_mulVec L v.ofLp, hv, Matrix.mulVec_smul]
  have hTW_symm := hT_symm.restrict_invariant hW_inv
  let n := Module.finrank ℂ W
  have hn_pos : 0 < n := by
    obtain ⟨ψ, hψ_ne, hψ_sec⟩ := exists_nonzero_in_sector k hk S hS
    have hv_ne : (⟨WithLp.toLp 2 ψ, hψ_sec⟩ : W) ≠ 0 := by
      intro h0
      apply hψ_ne
      exact congrArg (fun w : W => w.1.ofLp) h0
    have : Nontrivial W := ⟨⟨⟨WithLp.toLp 2 ψ, hψ_sec⟩, 0, hv_ne⟩⟩
    exact Module.finrank_pos
  have hn_le : n ≤ 2 ^ (12 * k ^ 2) := by
    calc
      n ≤ Module.finrank ℂ (EuclideanSpace ℂ (SpinConfig L)) := Submodule.finrank_le W
      _ = Fintype.card (SpinConfig L) := by simp
      _ = 2 ^ (12 * k ^ 2) := by
        simp [SpinConfig, Fintype.card_pi, L]; ring
  let ev : Fin n → ℝ := hTW_symm.eigenvalues rfl
  let eb : OrthonormalBasis (Fin n) ℂ W := hTW_symm.eigenvectorBasis rfl
  let A : Finset ℝ := Finset.univ.image ev
  have hA_nonempty : A.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    exact Finset.univ_nonempty.image ev
  have hlevels : ∀ x : ℝ, x ∈ A ↔ ∃ ψ : SpinConfig L → ℂ,
      normSqVec ψ = 1 ∧ InTotalSpinSector L S ψ ∧ H.mulVec ψ = (x : ℂ) • ψ := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨(eb i).1.ofLp, ?_, (eb i).2, ?_⟩
      · rw [normSqVec_eq_norm_sq]
        have hnorm : ‖(eb i).1‖ = 1 := eb.orthonormal.1 i
        rw [hnorm, one_pow]
      · have heig := hTW_symm.apply_eigenvectorBasis rfl i
        exact congrArg (fun w : W => w.1.ofLp) heig
    · rintro ⟨ψ, hnorm1, hsec, heig⟩
      let w : W := ⟨WithLp.toLp 2 ψ, hsec⟩
      have hw_ne : w ≠ 0 := by
        intro h0
        have hψ0 : ψ = 0 := congrArg (fun u : W => u.1.ofLp) h0
        rw [hψ0] at hnorm1
        simp [normSqVec] at hnorm1
      have hTw : (T.restrict hW_inv) w = (x : ℂ) • w := by
        apply Subtype.ext
        apply WithLp.ofLp_injective 2
        exact heig
      have hhas : Module.End.HasEigenvalue (T.restrict hW_inv) (x : ℂ) :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTw, hw_ne⟩
      obtain ⟨i, hi⟩ := hTW_symm.exists_eigenvalues_eq rfl hhas
      have hxeq : ev i = x := Complex.ofReal_injective hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxeq⟩
  have hcard : (A.card : ℝ) ≤ Real.exp (12 * (k : ℝ) ^ 2) := by
    have h1 : A.card ≤ 2 ^ (12 * k ^ 2) :=
      (Finset.card_image_le.trans (by simp)).trans hn_le
    have h2 : (A.card : ℝ) ≤ ((2 ^ (12 * k ^ 2) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((2 ^ (12 * k ^ 2) : ℕ) : ℝ) ≤ Real.exp ((12 * k ^ 2 : ℕ) : ℝ) :=
      two_pow_le_exp (12 * k ^ 2)
    have h4 : ((12 * k ^ 2 : ℕ) : ℝ) = 12 * (k : ℝ) ^ 2 := by push_cast; ring
    rw [h4] at h3
    exact h2.trans h3
  let E : Set ℝ := {e : ℝ | ∃ ψ : SpinConfig L → ℂ,
    normSqVec ψ = 1 ∧ InTotalSpinSector L S ψ ∧ e = expectRe H ψ}
  let m : ℝ := A.min' hA_nonempty
  have hm_mem : m ∈ A := Finset.min'_mem A hA_nonempty
  have hm_le_ev : ∀ i : Fin n, m ≤ ev i := fun i =>
    Finset.min'_le A (ev i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hA_sub_E : ∀ x ∈ A, x ∈ E := by
    intro x hx
    obtain ⟨ψ, hnorm1, hsec, heig⟩ := (hlevels x).mp hx
    refine ⟨ψ, hnorm1, hsec, ?_⟩
    unfold expectRe
    rw [heig]
    have hsum : (∑ σ : SpinConfig L, conj (ψ σ) * (((x : ℂ) • ψ) σ)) =
        (x : ℂ) * (normSqVec ψ : ℂ) := by
      unfold normSqVec
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Complex.mul_conj]
      ring
    rw [hsum, hnorm1]
    simp
  have hm_lb : ∀ e ∈ E, m ≤ e := by
    rintro e ⟨ψ, hnorm1, hsec, rfl⟩
    let w : W := ⟨WithLp.toLp 2 ψ, hsec⟩
    have hw_norm : ‖w‖ ^ 2 = 1 := by
      change ‖w.1‖ ^ 2 = 1
      rw [← normSqVec_eq_norm_sq]
      exact hnorm1
    have hrep : w = ∑ i : Fin n, (@inner ℂ _ _ (eb i) w) • eb i := (eb.sum_repr' w).symm
    have hTw_rep : (T.restrict hW_inv) w = ∑ i : Fin n, ((ev i : ℂ) * (@inner ℂ _ _ (eb i) w)) • eb i := by
      conv_lhs => rw [hrep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hTW_symm.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
      rfl
    have hinner : @inner ℂ _ _ w ((T.restrict hW_inv) w) =
        ∑ i : Fin n, (ev i : ℂ) * (‖@inner ℂ _ _ (eb i) w‖ ^ 2 : ℂ) := by
      change @inner ℂ (EuclideanSpace ℂ (SpinConfig L)) _ w.1 ((T.restrict hW_inv) w).1 = _
      rw [hTw_rep, AddSubmonoidClass.coe_finsetSum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, inner_smul_right]
      have hconj : @inner ℂ (EuclideanSpace ℂ (SpinConfig L)) _ w.1 (eb i).1 =
          conj (@inner ℂ _ _ (eb i) w) :=
        (inner_conj_symm (x := w.1) (y := (eb i).1)).symm
      rw [hconj]
      have hnsq : conj (@inner ℂ _ _ (eb i) w) * (@inner ℂ _ _ (eb i) w) =
          (‖@inner ℂ _ _ (eb i) w‖ ^ 2 : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      linear_combination (ev i : ℂ) * hnsq
    have hexp : expectRe H ψ = ∑ i : Fin n, ev i * ‖@inner ℂ _ _ (eb i) w‖ ^ 2 := by
      have h1 : expectRe H ψ = (@inner ℂ _ _ w ((T.restrict hW_inv) w)).re := expectRe_eq_inner H w.1
      rw [h1, hinner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((ev i : ℂ) * (‖@inner ℂ _ _ (eb i) w‖ ^ 2 : ℂ)) =
          ((ev i * ‖@inner ℂ _ _ (eb i) w‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hpars : ∑ i : Fin n, ‖@inner ℂ _ _ (eb i) w‖ ^ 2 = 1 := by
      rw [eb.sum_sq_norm_inner_right w, hw_norm]
    rw [hexp]
    calc
      m = ∑ i : Fin n, m * ‖@inner ℂ _ _ (eb i) w‖ ^ 2 := by
        rw [← Finset.mul_sum, hpars, mul_one]
      _ ≤ ∑ i : Fin n, ev i * ‖@inner ℂ _ _ (eb i) w‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm_le_ev i) (sq_nonneg _)
  have hsInf_eq : sectorGroundEnergy L S = m := by
    change sInf E = m
    apply le_antisymm
    · exact csInf_le ⟨m, hm_lb⟩ (hA_sub_E m hm_mem)
    · exact le_csInf ⟨m, hA_sub_E m hm_mem⟩ hm_lb
  refine ⟨A, hlevels, hcard, ?_, ?_⟩
  · rw [hsInf_eq]; exact hm_mem
  · intro x hx
    rw [hsInf_eq]
    exact Finset.min'_le A x hx

end OMA.Proof_kagome_R2_H1

theorem OMA.solution :
    OMA.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R2.H1 :=
  OMA.Proof_kagome_R2_H1.main
