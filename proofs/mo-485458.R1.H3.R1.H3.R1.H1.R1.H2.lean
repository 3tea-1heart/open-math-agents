import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory
open OMA.S_mo_485458
open scoped BigOperators

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H2_Data

abbrev Pattern (K : ℕ) := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)

abbrev Placement {K : ℕ} (F : Pattern K) (n : ℕ) := Fin F.1.val ↪ Fin n

def plantedCylinder {K n : ℕ} (F : Pattern K) (f : Placement F n) :
    Set (SimpleGraph (Fin n)) := Set.Ici (F.2.map f)

def Subpattern {K : ℕ} (J F : Pattern K) : Prop :=
  (∃ u v, J.2.Adj u v) ∧ ∃ f : Placement J F.1.val, J.2.map f ≤ F.2

noncomputable def countIn {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : Pattern K)
    (S : Set (SimpleGraph (Fin n))) : ℝ := by
  classical
  exact ∑ f : Placement F n, (SimpleGraph.binomialRandom (Fin n) p).real (plantedCylinder F f ∩ S)

noncomputable def meanCount {K : ℕ} (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) : ℝ :=
  countIn p F (Set.univ : Set (SimpleGraph (Fin n)))

noncomputable def secondMoment {K : ℕ} (n : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (F : Pattern K) : ℝ := by
  classical
  exact ∑ f : Placement F n, ∑ g : Placement F n,
    (SimpleGraph.binomialRandom (Fin n) p).real (plantedCylinder F f ∩ plantedCylinder F g)

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H2_Data

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1

open OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H2_Data

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H2

private abbrev Cyl {K n : ℕ} (F : Pattern K) (f : Placement F n) :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H2_Data.plantedCylinder F f

theorem mean_formula {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) :
    meanCount n p F = (n.descFactorial F.1.val : ℝ) * (p : ℝ) ^ F.2.edgeSet.ncard := by
  classical
  have hf (f : Placement F n) :
      (SimpleGraph.binomialRandom (Fin n) p).real (plantedCylinder F f) = (p : ℝ) ^ F.2.edgeSet.ncard := by
    change (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f)) = _
    rw [upward_cylinder, mapped_edges F.2 f]
  simp only [meanCount, countIn, Set.inter_univ, hf, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Placement, Fintype.card_embedding_eq, Fintype.card_fin]

private noncomputable def inclusion {k : ℕ} (S : Finset (Fin k)) : Fin S.card ↪ Fin k :=
  S.equivFin.symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ S))

private theorem inclusion_range {k : ℕ} (S : Finset (Fin k)) :
    Set.range (inclusion S) = (↑S : Set (Fin k)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (S.equivFin.symm y).2
  · intro hx
    refine ⟨S.equivFin ⟨x, hx⟩, ?_⟩
    simp [inclusion]

private noncomputable def restricted {K : ℕ} (F : Pattern K) (S : Finset (Fin F.1.val)) :
    Pattern K :=
  ⟨⟨S.card, S.card_le_univ.trans_lt (by simpa using F.1.isLt)⟩,
    F.2.comap (inclusion S)⟩

private def overlap {k n : ℕ} (f g : Fin k ↪ Fin n) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => g i ∈ Set.range f

private theorem mem_overlap {k n : ℕ} (f g : Fin k ↪ Fin n) (i : Fin k) :
    i ∈ overlap f g ↔ g i ∈ Set.range f := by
  classical
  simp [overlap]

private theorem inf_le_restricted {K n : ℕ} (F : Pattern K) (f g : Placement F n) :
    F.2.map f ⊓ F.2.map g ≤
      (restricted F (overlap f g)).2.map ((inclusion (overlap f g)).trans g) := by
  rintro a b ⟨hf, hg⟩
  obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj g F.2 a b).mp hg
  obtain ⟨x, y, _, hx, hy⟩ := (SimpleGraph.map_adj f F.2 (g u) (g v)).mp hf
  have hu : u ∈ overlap f g := (mem_overlap f g u).mpr ⟨x, hx⟩
  have hv : v ∈ overlap f g := (mem_overlap f g v).mpr ⟨y, hy⟩
  rw [← Finset.mem_coe, ← inclusion_range] at hu hv
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  apply (SimpleGraph.map_adj _ _ _ _).mpr
  refine ⟨i, j, ?_, congrArg g hi, congrArg g hj⟩
  change F.2.Adj (inclusion (overlap f g) i) (inclusion (overlap f g) j)
  rwa [hi, hj]

private theorem edge_count_overlap {K n : ℕ} (F : Pattern K) (f g : Placement F n) :
    (F.2.map f ⊓ F.2.map g).edgeSet.ncard ≤
      (restricted F (overlap f g)).2.edgeSet.ncard := by
  have h := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (inf_le_restricted F f g))
  exact h.trans_eq (mapped_edges (restricted F (overlap f g)).2
    ((inclusion (overlap f g)).trans g))

private theorem restricted_subpattern {K : ℕ} (F : Pattern K) (S : Finset (Fin F.1.val))
    (h : 0 < (restricted F S).2.edgeSet.ncard) : Subpattern (restricted F S) F := by
  refine ⟨?_, inclusion S, SimpleGraph.map_comap_le _ _⟩
  have hne := (Set.ncard_pos (Set.toFinite _)).mp h
  obtain ⟨e, he⟩ := hne
  induction e with
  | h a b => exact ⟨a, b, he⟩

private theorem overlap_card {k n : ℕ} (f : Fin k ↪ Fin n) (S : Finset (Fin k)) :
    Fintype.card {g : Fin k ↪ Fin n // overlap f g = S} ≤ k ^ S.card * n ^ (k - S.card) := by
  classical
  let a (g : {g : Fin k ↪ Fin n // overlap f g = S}) (i : S) : Set.range f :=
    ⟨g.1 i, (mem_overlap f g.1 i).mp (g.2.symm ▸ i.2)⟩
  let b : {g : Fin k ↪ Fin n // overlap f g = S} → (↑(Sᶜ) : Set (Fin k)) → Fin n :=
    fun g i => g.1 i
  have hinj : Function.Injective (fun g => (a g, b g)) := by
    intro g g' hh
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases hi : i ∈ S
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hh) ⟨i, hi⟩)
    · exact congrFun (congrArg Prod.snd hh) ⟨i, by simpa using hi⟩
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_range f,
    Fintype.card_coe] at h
  change _ ≤ _ * _ ^ Fintype.card ↥(Sᶜ) at h
  rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin] at h
  exact h

private theorem n_power_bound {k n : ℕ} (hn : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * n.descFactorial k := by
  calc
    n ^ k ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ k * (n + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * n.descFactorial k := Nat.mul_le_mul_left _ (n.pow_sub_le_descFactorial k)


-- Count placements by their restrictions inside and outside the first copy.
private theorem overlap_product {K k n : ℕ} (hk : k ≤ K) (hn : 2 * K ≤ n)
    (f : Fin k ↪ Fin n) (S : Finset (Fin k)) :
    Fintype.card {g : Fin k ↪ Fin n // overlap f g = S} * n.descFactorial S.card ≤
      ((K + 1) ^ K * 2 ^ K) * n.descFactorial k := by
  classical
  have hs : S.card ≤ k := by simpa using S.card_le_univ
  have hkpow : k ^ S.card ≤ (K + 1) ^ K :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hs.trans hk))
  have htwo : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk
  calc
    _ ≤ (k ^ S.card * n ^ (k - S.card)) * n ^ S.card :=
      Nat.mul_le_mul (overlap_card f S) (n.descFactorial_le_pow _)
    _ = k ^ S.card * n ^ k := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
    _ ≤ (K + 1) ^ K * (2 ^ K * n.descFactorial k) :=
      Nat.mul_le_mul hkpow ((n_power_bound (by omega)).trans (Nat.mul_le_mul_right _ htwo))
    _ = _ := (mul_assoc _ _ _).symm

private theorem overlap_covariance {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ))
    (F : Pattern K) (f g : Placement F n) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let q := (p : ℝ) ^ F.2.edgeSet.ncard
    let b := (restricted F (overlap f g)).2.edgeSet.ncard
    μ.real (Cyl F f ∩ Cyl F g) - q ^ 2 ≤ if b = 0 then 0 else q ^ 2 / (p : ℝ) ^ b := by
  classical
  intro μ q b
  have hset : Cyl F f ∩ Cyl F g = Set.Ici (F.2.map f ⊔ F.2.map g) := by
    ext G
    change F.2.map f ≤ G ∧ F.2.map g ≤ G ↔ F.2.map f ⊔ F.2.map g ≤ G
    exact sup_le_iff.symm
  rw [hset]
  change (SimpleGraph.binomialRandom (Fin n) p).real _ - _ ≤ _
  rw [upward_cylinder]
  let u := (F.2.map f ⊔ F.2.map g).edgeSet.ncard
  have hcount := Set.ncard_union_add_ncard_inter (F.2.map f).edgeSet (F.2.map g).edgeSet
  rw [← SimpleGraph.edgeSet_sup, ← SimpleGraph.edgeSet_inf,
    mapped_edges F.2 f, mapped_edges F.2 g] at hcount
  have hb := edge_count_overlap F f g
  have hexp : F.2.edgeSet.ncard + F.2.edgeSet.ncard ≤ u + b := by
    change _ + _ ≤ (F.2.map f ⊔ F.2.map g).edgeSet.ncard + _
    omega
  have hpow : (p : ℝ) ^ u * (p : ℝ) ^ b ≤ q ^ 2 := by
    rw [← pow_add, pow_two]
    change (p : ℝ) ^ (u + b) ≤ (p : ℝ) ^ F.2.edgeSet.ncard * (p : ℝ) ^ F.2.edgeSet.ncard
    rw [← pow_add]
    exact pow_le_pow_of_le_one hp.le p.2.2 hexp
  change (p : ℝ) ^ u - q ^ 2 ≤ _
  by_cases h : b = 0
  · simp only [h, pow_zero, mul_one] at hpow
    simp only [if_pos h]
    linarith
  · rw [if_neg h]
    exact (sub_le_self _ (sq_nonneg _)).trans ((le_div_iff₀ (pow_pos hp _)).mpr hpow)

theorem abundant_variance : H2 := by
  classical
  intro K ε hε
  let C : ℝ := (K + 1 : ℝ) ^ K * 2 ^ K
  let B : ℝ := (2 : ℝ) ^ K * C / ε ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, 2 * K, ?_⟩
  intro n hn p
  change ∀ F : Pattern K, (∃ u v, F.2.Adj u v) →
    (∀ J : Pattern K, (∃ u v, J.2.Adj u v) →
      (∃ f : Fin J.1.val ↪ Fin F.1.val, J.2.map f ≤ F.2) → B ≤ meanCount n p J) →
    secondMoment n p F - (meanCount n p F) ^ 2 ≤ (ε * meanCount n p F) ^ 2
  intro F he hAb
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let e := F.2.edgeSet.ncard
  let q := (p : ℝ) ^ e
  let M : ℝ := n.descFactorial F.1.val
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmean : meanCount n p F = M * q := mean_formula p F
  have hcard : (Fintype.card (Placement F n) : ℝ) = M := by simp [Placement, M]
  have hp : 0 < (p : ℝ) := by
    by_contra! hnp
    have hp0 : (p : ℝ) = 0 := le_antisymm hnp p.2.1
    have hepos : e ≠ 0 := by
      obtain ⟨u, v, huv⟩ := he
      have hne : F.2.edgeSet.Nonempty := ⟨s(u, v), huv⟩
      exact ne_of_gt ((Set.ncard_pos (Set.toFinite _)).mpr hne)
    have hself : Subpattern F F := ⟨he, Function.Embedding.refl _, by
      change F.2.map id ≤ F.2
      rw [SimpleGraph.map_id]⟩
    have hm := hAb F hself.1 hself.2
    rw [hmean, show q = 0 from by simp [q, hp0, hepos], mul_zero] at hm
    exact (not_le_of_gt hB) hm
  let cov (f g : Placement F n) := μ.real (Cyl F f ∩ Cyl F g) - q ^ 2
  let cap (S : Finset (Fin F.1.val)) :=
    let b := (restricted F S).2.edgeSet.ncard
    if b = 0 then 0 else q ^ 2 / (p : ℝ) ^ b
  have hS (f : Placement F n) (S : Finset (Fin F.1.val)) :
      (Fintype.card {g : Placement F n // overlap f g = S} : ℝ) * cap S ≤
        (C * M * q ^ 2) / B := by
    let J := restricted F S
    let b := J.2.edgeSet.ncard
    let R : ℝ := Fintype.card {g : Placement F n // overlap f g = S}
    change R * (if b = 0 then 0 else q ^ 2 / (p : ℝ) ^ b) ≤ _
    by_cases hz : b = 0
    · rw [if_pos hz, mul_zero]
      positivity
    have hbp : 0 < b := Nat.pos_of_ne_zero hz
    have hj := restricted_subpattern F S hbp
    have hab := hAb J hj.1 hj.2
    rw [mean_formula] at hab
    change B ≤ (n.descFactorial S.card : ℝ) * (p : ℝ) ^ b at hab
    have hprod : R * (n.descFactorial S.card : ℝ) ≤ C * M := by
      dsimp [R, C, M]
      exact_mod_cast overlap_product (Nat.lt_succ_iff.mp F.1.isLt) hn f S
    have ht : 0 < (p : ℝ) ^ b := pow_pos hp _
    have hr : 0 ≤ R := by dsimp [R]; positivity
    have hRT : R * B ≤ C * M * (p : ℝ) ^ b := calc
      _ ≤ R * ((n.descFactorial S.card : ℝ) * (p : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_left hab hr
      _ = (R * (n.descFactorial S.card : ℝ)) * (p : ℝ) ^ b := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod ht.le
    have hdiv := (div_le_div_iff₀ ht hB).mpr hRT
    rw [if_neg hz]
    calc
      _ = (R / (p : ℝ) ^ b) * q ^ 2 := by ring
      _ ≤ (C * M / B) * q ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg q)
      _ = _ := by ring
  -- Group the covariance terms by the vertices mapped into the first copy.
  have hrow (f : Placement F n) : (∑ g : Placement F n, cov f g) ≤
      (2 : ℝ) ^ K * ((C * M * q ^ 2) / B) := by
    calc
      _ ≤ ∑ g : Placement F n, cap (overlap f g) :=
        Finset.sum_le_sum fun g _ => overlap_covariance p hp F f g
      _ = ∑ S : Finset (Fin F.1.val),
          (Fintype.card {g : Placement F n // overlap f g = S} : ℝ) * cap S := by
        rw [← (Equiv.sigmaFiberEquiv (overlap f)).sum_comp (fun g => cap (overlap f g)),
          Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro S _
        calc
          (∑ g : {g : Placement F n // overlap f g = S}, cap (overlap f g)) =
              ∑ _g : {g : Placement F n // overlap f g = S}, cap S :=
            Finset.sum_congr rfl fun g _ => congrArg cap g.2
          _ = _ := by simp
      _ ≤ ∑ _ : Finset (Fin F.1.val), (C * M * q ^ 2) / B :=
        Finset.sum_le_sum fun S _ => hS f S
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_finset,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp F.1.isLt)) (by positivity)
  have hv : secondMoment n p F - (meanCount n p F) ^ 2 =
      ∑ f : Placement F n, ∑ g : Placement F n, cov f g := by
    simp only [cov, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      secondMoment, hcard, hmean, Cyl, μ]
    ring
  rw [hv, hmean]
  calc
    _ ≤ ∑ _ : Placement F n, (2 : ℝ) ^ K * ((C * M * q ^ 2) / B) :=
      Finset.sum_le_sum fun f _ => hrow f
    _ = (ε * (M * q)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      dsimp [B]
      field_simp [ne_of_gt hC, ne_of_gt hε]

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H2.abundant_variance
