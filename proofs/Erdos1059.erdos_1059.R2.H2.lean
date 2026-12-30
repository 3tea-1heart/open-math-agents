import OMAReductions.R_Erdos1059_erdos_1059_R2
import Mathlib
/-! Adapted from Johan Land, https://github.com/beetree/math_erdos_1059
   Prime avoidance for a sparse set of shifts (2026).
   Changes: specialized, pruned, combined and ported to Lean 4.33.1.
   保留两个独立的估计。NormalizerParameters.eventually_normalizer_lower_bound
   控制删去整除位移及位移差的素数之后的归一化因子。
   EulerBounds.sum_divisors_rho_mul_rpow_le 用 Mertens 估计控制加权除数和。 -/
/- Normalization and tilted Euler product.
   OpenAI, Improved Long Gaps Between Primes (03a1190, Apache 2.0).
   Mertens estimates from Terence Tao's Mathlib fork (da1f94d, Apache 2.0).
   Both via Land's Analytic sources. -/
-- Parameters
section
namespace Erdos1059.Parameters
open Real Filter Asymptotics Topology
noncomputable def x (X : ℝ) : ℝ := Real.log X
noncomputable def z (X : ℝ) : ℝ := (x X) ^ 100
noncomputable def y (X : ℝ) : ℝ := Real.exp (x X / (Real.log (x X)) ^ 5)
noncomputable def D (X : ℝ) : ℝ := X ^ ((1 : ℝ) / 100)
noncomputable def u (X : ℝ) : ℝ := Real.log (D X) / Real.log (y X)
theorem log_y_eq (X : ℝ) : Real.log (y X) = x X / (Real.log (x X)) ^ 5 := by
  unfold y
  exact Real.log_exp _
theorem eventually_x_pos : ∀ᶠ X in atTop, 0 < x X :=
  Real.tendsto_log_atTop.eventually_gt_atTop 0
theorem tendsto_x_atTop : Tendsto x atTop atTop :=
  Real.tendsto_log_atTop
theorem tendsto_log_x_atTop : Tendsto (fun X ↦ Real.log (x X)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_x_atTop
theorem tendsto_z_atTop : Tendsto z atTop atTop := by
  unfold z
  have h : Tendsto (fun t : ℝ ↦ t ^ 100) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 100 ≠ 0)
  exact h.comp tendsto_x_atTop
lemma tendsto_div_log_pow_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t / (Real.log t) ^ n) atTop atTop := by
  have h_comp := (tendsto_exp_div_pow_atTop n).comp Real.tendsto_log_atTop
  have h_eq : (fun t : ℝ ↦ t / (Real.log t) ^ n) =ᶠ[atTop]
      (fun t : ℝ ↦ Real.exp (Real.log t) / (Real.log t) ^ n) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.exp_log ht]
  exact h_comp.congr' h_eq.symm
theorem tendsto_log_y_atTop : Tendsto (fun X ↦ Real.log (y X)) atTop atTop := by
  have h_eq : (fun X ↦ Real.log (y X)) = (fun X ↦ x X / (Real.log (x X)) ^ 5) := by
    ext X; exact log_y_eq X
  rw [h_eq]
  exact (tendsto_div_log_pow_atTop 5).comp tendsto_x_atTop
theorem eventually_z_lt_y : ∀ᶠ X in atTop, z X < y X := by
  have h_div6 := (tendsto_div_log_pow_atTop 6).comp Real.tendsto_log_atTop
  have h_ev := h_div6.eventually_gt_atTop 100
  filter_upwards [h_ev, Real.tendsto_log_atTop.eventually_gt_atTop 1] with X hX hx
  unfold z y
  have hX_comp : 100 < x X / (Real.log (x X)) ^ 6 := hX
  have hlogx_pos : 0 < Real.log (x X) := Real.log_pos (by unfold x; exact hx)
  have h_pow5_pos : 0 < (Real.log (x X)) ^ 5 := pow_pos hlogx_pos 5
  have h_pow6_pos : 0 < (Real.log (x X)) ^ 6 := pow_pos hlogx_pos 6
  have h_mul : 100 * (Real.log (x X)) ^ 6 < x X := by
    rwa [lt_div_iff₀ h_pow6_pos] at hX_comp
  rw [← Real.log_lt_log_iff (by positivity) (Real.exp_pos _)]
  rw [Real.log_exp, Real.log_pow]
  norm_cast
  have h_eq : (100 : ℝ) * Real.log (x X) = 100 * (Real.log (x X)) ^ 6 / (Real.log (x X)) ^ 5 := by
    have : (Real.log (x X)) ^ 5 ≠ 0 := h_pow5_pos.ne'
    field_simp
  rw [h_eq]
  exact div_lt_div_of_pos_right h_mul h_pow5_pos
end Erdos1059.Parameters
end

-- Supports
section
namespace Erdos1059
open scoped BigOperators Classical
structure SupportTuple (ι : Type*) (α : Type*) (P : Finset α) where
  supp : ι → Finset α
  pairwise_disjoint : ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → Disjoint (supp i₁) (supp i₂)
  subset_aux : ∀ i, supp i ⊆ P
namespace SupportTuple
section Basic
variable {ι α : Type*} {P : Finset α}
theorem ext {s t : SupportTuple ι α P} (h : ∀ i, s.supp i = t.supp i) : s = t := by
  cases s; cases t
  congr
  funext i
  exact h i
def empty : SupportTuple ι α P where
  supp _ := ∅
  pairwise_disjoint _ _ _ := by simp
  subset_aux _ := Finset.empty_subset _
instance : Inhabited (SupportTuple ι α P) := ⟨empty⟩
end Basic
section TotalSupp
variable {ι α : Type*} [DecidableEq α] [Fintype ι] {P : Finset α}
end TotalSupp
section Deletion
variable {ι α : Type*} [DecidableEq α] {P : Finset α}
def delete (s : SupportTuple ι α P) (R : Finset α) : SupportTuple ι α P where
  supp i := s.supp i \ R
  pairwise_disjoint _ _ hne :=
    (s.pairwise_disjoint hne).mono Finset.sdiff_subset Finset.sdiff_subset
  subset_aux i := Finset.sdiff_subset.trans (s.subset_aux i)
@[simp]
theorem delete_supp (s : SupportTuple ι α P) (R : Finset α) (i : ι) :
    (s.delete R).supp i = s.supp i \ R := rfl
end Deletion
section CoordinateAssignment
variable {ι α : Type*} {P : Finset α}
end CoordinateAssignment
section DeletedPieces
variable {ι α : Type*} [DecidableEq α] {P : Finset α}
end DeletedPieces
section Reconstruction
variable {ι α : Type*} {P : Finset α}
def piecesFromAssignment [DecidableEq ι] (R : Finset α) (σ : α → Option ι) (i : ι) : Finset α :=
  R.filter (fun q => σ q = some i)
theorem piecesFromAssignment_subset [DecidableEq ι] (R : Finset α) (σ : α → Option ι) (i : ι) :
    piecesFromAssignment R σ i ⊆ R :=
  Finset.filter_subset _ _
theorem piecesFromAssignment_pairwise_disjoint [DecidableEq ι] (R : Finset α) (σ : α → Option ι) :
    ∀ ⦃i₁ i₂ : ι⦄, i₁ ≠ i₂ → Disjoint (piecesFromAssignment R σ i₁) (piecesFromAssignment R σ i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [piecesFromAssignment, Finset.mem_filter] at hx1 hx2
  have h1 := hx1.2
  have h2 := hx2.2
  rw [h1] at h2
  cases h2
  exact hne rfl
theorem piecesFromAssignment_subset_aux [DecidableEq ι] (R : Finset α) (σ : α → Option ι)
    (hR : R ⊆ P) (i : ι) :
    piecesFromAssignment R σ i ⊆ P :=
  (piecesFromAssignment_subset R σ i).trans hR
def reconstruct [DecidableEq α] [DecidableEq ι] (s' : SupportTuple ι α P) (R : Finset α)
    (hR : R ⊆ P) (hs' : ∀ i, Disjoint (s'.supp i) R) (σ : α → Option ι) : SupportTuple ι α P where
  supp i := s'.supp i ∪ piecesFromAssignment R σ i
  pairwise_disjoint := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨s'.pairwise_disjoint hne, (hs' i₁).mono_right (piecesFromAssignment_subset R σ i₂)⟩,
            ⟨((hs' i₂).mono_right (piecesFromAssignment_subset R σ i₁)).symm,
             piecesFromAssignment_pairwise_disjoint R σ hne⟩⟩
  subset_aux i := Finset.union_subset (s'.subset_aux i) (piecesFromAssignment_subset_aux R σ hR i)
@[simp]
theorem reconstruct_supp [DecidableEq α] [DecidableEq ι] (s' : SupportTuple ι α P) (R : Finset α)
    (hR : R ⊆ P) (hs' : ∀ i, Disjoint (s'.supp i) R) (σ : α → Option ι) (i : ι) :
    (reconstruct s' R hR hs' σ).supp i = s'.supp i ∪ piecesFromAssignment R σ i := rfl
end Reconstruction
section PairEncoding
variable {ι α : Type*} {P : Finset α}
end PairEncoding
section ConductorCoverage
variable {ι α : Type*} {P : Finset α}
def NontrivialAssignment (ι : Type*) :=
  { p : Option ι × Option ι // p ≠ (none, none) }
instance [DecidableEq ι] : DecidableEq (NontrivialAssignment ι) :=
  inferInstanceAs (DecidableEq { p : Option ι × Option ι // p ≠ (none, none) })
instance [Fintype ι] [DecidableEq ι] : Fintype (NontrivialAssignment ι) :=
  inferInstanceAs (Fintype { p : Option ι × Option ι // p ≠ (none, none) })
end ConductorCoverage
section SupportProducts
variable {ι : Type*} {P : Finset ℕ}
end SupportProducts
end SupportTuple
end Erdos1059
end

-- Coefficients
section
namespace Erdos1059
open scoped BigOperators
noncomputable section
def a (B : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then 1 else -(1 / (B * Real.log (d : ℝ)))
abbrev coefficient := a
@[simp]
theorem a_one (B : ℝ) : a B 1 = 1 := by simp [a]
@[simp]
theorem abs_a_one (B : ℝ) : |a B 1| = 1 := by simp [a_one]
def normalizer (S : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S.erase 1, rho d / Real.log (d : ℝ)
abbrev B := normalizer
def secondMoment (B : ℝ) (S : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, (a B d) ^ 2 * rho d
abbrev A := secondMoment
end
end Erdos1059
end

-- PrimeProducts
section
namespace Erdos1059
namespace PrimeProducts
open scoped BigOperators
noncomputable section
def localRho (q : ℕ) : ℝ := 1 / ((q : ℝ) - 2)
def rho (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, localRho q
@[simp]
theorem rho_one : rho 1 = 1 := by
  simp [rho]
theorem squarefree_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    rw [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
  · intro p hp
    exact (hs p hp).squarefree
theorem squarefree_prod_of_subset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {s : Finset ℕ} (hs : s ⊆ P) :
    Squarefree (∏ p ∈ s, p) :=
  squarefree_prod_of_primes (fun p hp => hP p (hs hp))
theorem squarefree_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) :=
  squarefree_prod_of_subset hP (subset_rfl)
theorem squarefree_of_mem_divisors {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {d : ℕ} (hd : d ∈ (∏ p ∈ P, p).divisors) : Squarefree d :=
  (squarefree_prod hP).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
theorem primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s :=
  Nat.primeFactors_prod hs
theorem divisors_eq_image_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).divisors = P.powerset.image (fun s => ∏ p ∈ s, p) := by
  ext d
  rw [Finset.mem_image]
  constructor
  · intro hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hN_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
    have hN_sq : Squarefree (∏ p ∈ P, p) := squarefree_prod_of_primes hP
    have hd_sq : Squarefree d := hN_sq.squarefree_of_dvd hdvd
    have hd_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
    refine ⟨d.primeFactors, ?_, hd_eq⟩
    rw [Finset.mem_powerset]
    rw [← Nat.primeFactors_prod hP]
    exact Nat.primeFactors_mono hdvd (ne_of_gt hN_pos)
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_powerset] at hs
    have hN_ne : ∏ p ∈ P, p ≠ 0 := (Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'
    have hdvd : ∏ p ∈ s, p ∣ ∏ p ∈ P, p := Finset.prod_dvd_prod_of_subset s P (fun p => p) hs
    exact Nat.mem_divisors.mpr ⟨hdvd, hN_ne⟩
theorem prod_primes_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
  intro s hs t ht heq
  dsimp at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hs ht
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hP p (hs hp)
  have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => hP p (ht hp)
  have h1 := Nat.primeFactors_prod hs_prime
  have h2 := Nat.primeFactors_prod ht_prime
  rw [heq] at h1
  exact h1.symm.trans h2
theorem sum_divisors_eq_sum_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, f d =
      ∑ s ∈ P.powerset, f (∏ p ∈ s, p) := by
  rw [divisors_eq_image_powerset hP]
  rw [Finset.sum_image]
  intro s hs t ht heq
  exact prod_primes_injOn P hP hs ht heq
theorem sum_divisors_prime_factor_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (g : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, (∏ p ∈ d.primeFactors, g p) =
      ∏ p ∈ P, (1 + g p) := by
  rw [sum_divisors_eq_sum_powerset hP]
  have hterms : ∀ s ∈ P.powerset, (∏ p ∈ (∏ p ∈ s, p).primeFactors, g p) = ∏ p ∈ s, g p := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    rw [primeFactors_prod_of_primes (fun p hp => hP p (hs hp))]
  rw [Finset.sum_congr rfl hterms]
  exact (Finset.prod_one_add P).symm
@[simp]
theorem prod_empty_eq_one : (∏ p ∈ (∅ : Finset ℕ), p) = 1 :=
  Finset.prod_empty
@[simp]
theorem divisors_one_eq_singleton : (1 : ℕ).divisors = {1} :=
  Nat.divisors_one
theorem one_mem_divisors_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    1 ∈ (∏ p ∈ P, p).divisors := by
  have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
  exact Nat.mem_divisors.mpr ⟨one_dvd _, ne_of_gt hpos⟩
end
end PrimeProducts
end Erdos1059
end

-- AuxiliaryPrimes
section
open scoped BigOperators
namespace Erdos1059.AuxiliaryPrimes
section Definitions
def unorderedPairs (ι : Type*) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  Finset.filter (fun p => p.1 < p.2) Finset.univ
def shiftProd {ι : Type*} [Fintype ι] (h : ι → ℕ) : ℕ :=
  ∏ i : ι, h i
def diffProd {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) : ℕ :=
  ∏ p ∈ unorderedPairs ι, Nat.dist (h p.1) (h p.2)
def Delta {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) : ℕ :=
  shiftProd h * diffProd h
end Definitions
section Positivity
theorem shiftProd_pos {ι : Type*} [Fintype ι] {h : ι → ℕ} (hpos : ∀ i, 0 < h i) :
    0 < shiftProd h :=
  Finset.prod_pos fun i _ => hpos i
theorem diffProd_pos {ι : Type*} [Fintype ι] [LinearOrder ι] {h : ι → ℕ}
    (hinj : Function.Injective h) :
    0 < diffProd h := by
  apply Finset.prod_pos
  intro p hp
  rw [unorderedPairs, Finset.mem_filter] at hp
  have hne : p.1 ≠ p.2 := ne_of_lt hp.2
  have hhne : h p.1 ≠ h p.2 := fun h_eq => hne (hinj h_eq)
  exact Nat.dist_pos_of_ne hhne
theorem Delta_pos {ι : Type*} [Fintype ι] [LinearOrder ι] {h : ι → ℕ}
    (hpos : ∀ i, 0 < h i) (hinj : Function.Injective h) :
    0 < Delta h :=
  mul_pos (shiftProd_pos hpos) (diffProd_pos hinj)
end Positivity
section ModuloPrimes
end ModuloPrimes
section UnitRoots
end UnitRoots
section AuxiliaryPrimesSet
def auxiliaryPrimes (z y : ℕ) (Δ : ℕ) : Finset ℕ :=
  (Finset.Ioc z y).filter (fun q => q.Prime ∧ ¬(q ∣ Δ))
end AuxiliaryPrimesSet
section DeltaBounds
theorem nat_dist_le_of_mem_Icc {a b X : ℕ} (_ha : 1 ≤ a) (haX : a ≤ X)
    (_hb : 1 ≤ b) (hbX : b ≤ X) :
    Nat.dist a b ≤ X := by
  rcases le_total a b with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
    omega
theorem shiftProd_le_pow {ι : Type*} [Fintype ι] (h : ι → ℕ) (X : ℕ)
    (hX : ∀ i, h i ≤ X) :
    shiftProd h ≤ X ^ Fintype.card ι := by
  dsimp [shiftProd]
  have hprod : ∏ i : ι, h i ≤ ∏ i : ι, X :=
    Finset.prod_le_prod' fun i _ => hX i
  rw [Finset.prod_const, Finset.card_univ] at hprod
  exact hprod
theorem diffProd_le_pow {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) (X : ℕ)
    (h_ge : ∀ i, 1 ≤ h i) (h_le : ∀ i, h i ≤ X) :
    diffProd h ≤ X ^ (unorderedPairs ι).card := by
  dsimp [diffProd]
  have hprod : ∏ p ∈ unorderedPairs ι, Nat.dist (h p.1) (h p.2) ≤ ∏ p ∈ unorderedPairs ι, X :=
    Finset.prod_le_prod' fun p _ => nat_dist_le_of_mem_Icc (h_ge p.1) (h_le p.1) (h_ge p.2) (h_le p.2)
  rw [Finset.prod_const] at hprod
  exact hprod
theorem Delta_le_pow {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) (X : ℕ)
    (h_ge : ∀ i, 1 ≤ h i) (h_le : ∀ i, h i ≤ X) :
    Delta h ≤ X ^ (Fintype.card ι + (unorderedPairs ι).card) := by
  dsimp [Delta]
  have hshift := shiftProd_le_pow h X h_le
  have hdiff := diffProd_le_pow h X h_ge h_le
  have hmul : shiftProd h * diffProd h ≤ X ^ Fintype.card ι * X ^ (unorderedPairs ι).card :=
    Nat.mul_le_mul hshift hdiff
  rw [← pow_add] at hmul
  exact hmul
theorem card_unorderedPairs_le (ι : Type*) [Fintype ι] [LinearOrder ι] :
    (unorderedPairs ι).card ≤ (Fintype.card ι) ^ 2 := by
  calc
    (unorderedPairs ι).card ≤ (Finset.univ : Finset (ι × ι)).card :=
      Finset.card_filter_le _ _
    _ = Fintype.card (ι × ι) := by rw [Finset.card_univ]
    _ = (Fintype.card ι) ^ 2 := by rw [Fintype.card_prod, sq]
end DeltaBounds
end Erdos1059.AuxiliaryPrimes
end

-- OmittedPrimes
section
open scoped BigOperators
open Erdos1059.AuxiliaryPrimes
namespace Erdos1059.OmittedPrimes
section DivisibilityAndCounting
theorem prod_primes_dvd {s : Finset ℕ} (n : ℕ) (hn : n ≠ 0)
    (hs_prime : ∀ p ∈ s, p.Prime) (hs_dvd : ∀ p ∈ s, p ∣ n) :
    ∏ p ∈ s, p ∣ n := by
  have hs_sub : s ⊆ n.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors]
    exact ⟨hs_prime p hp, hs_dvd p hp, hn⟩
  have hprod_dvd : ∏ p ∈ s, p ∣ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p) hs_sub
  exact dvd_trans hprod_dvd (Nat.prod_primeFactors_dvd n)
theorem card_mul_log_le_log {s : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hs_prime : ∀ p ∈ s, p.Prime) (hs_dvd : ∀ p ∈ s, p ∣ n)
    {z : ℝ} (hz : 1 < z) (hz_le : ∀ p ∈ s, z ≤ (p : ℝ)) :
    (s.card : ℝ) * Real.log z ≤ Real.log (n : ℝ) := by
  by_cases hs : s.Nonempty
  · have hprod_dvd : ∏ p ∈ s, p ∣ n :=
      prod_primes_dvd n (ne_of_gt hn) hs_prime hs_dvd
    have hprod_le : ∏ p ∈ s, p ≤ n := Nat.le_of_dvd hn hprod_dvd
    have hprod_pos : 0 < ∏ p ∈ s, p :=
      Finset.prod_pos fun p hp => (hs_prime p hp).pos
    have hcast_le : (∏ p ∈ s, (p : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr hprod_le
    have hcast_pos : 0 < (∏ p ∈ s, (p : ℝ)) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_pos.mpr hprod_pos
    have hlog_le : Real.log (∏ p ∈ s, (p : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hcast_pos hcast_le
    have hlog_prod : Real.log (∏ p ∈ s, (p : ℝ)) = ∑ p ∈ s, Real.log (p : ℝ) := by
      apply Real.log_prod
      intro p hp
      exact ne_of_gt (Nat.cast_pos.mpr (hs_prime p hp).pos)
    have hterm_le : ∀ p ∈ s, Real.log z ≤ Real.log (p : ℝ) := by
      intro p hp
      exact Real.log_le_log (by linarith) (hz_le p hp)
    have hsum_le : (s.card : ℝ) * Real.log z ≤ ∑ p ∈ s, Real.log (p : ℝ) := by
      calc
        (s.card : ℝ) * Real.log z = ∑ _ ∈ s, Real.log z := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ s, Real.log (p : ℝ) := Finset.sum_le_sum hterm_le
    calc
      (s.card : ℝ) * Real.log z ≤ ∑ p ∈ s, Real.log (p : ℝ) := hsum_le
      _ = Real.log (∏ p ∈ s, (p : ℝ)) := hlog_prod.symm
      _ ≤ Real.log (n : ℝ) := hlog_le
  · rw [Finset.nonempty_iff_ne_empty, not_not] at hs
    subst hs
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one this
theorem card_le_log_div_log {s : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hs_prime : ∀ p ∈ s, p.Prime) (hs_dvd : ∀ p ∈ s, p ∣ n)
    {z : ℝ} (hz : 1 < z) (hz_le : ∀ p ∈ s, z ≤ (p : ℝ)) :
    (s.card : ℝ) ≤ Real.log (n : ℝ) / Real.log z := by
  have hlogz_pos : 0 < Real.log z := by
    rw [← Real.log_one]
    exact Real.log_lt_log zero_lt_one hz
  have hmul := card_mul_log_le_log hn hs_prime hs_dvd hz hz_le
  exact (le_div_iff₀ hlogz_pos).mpr hmul
end DivisibilityAndCounting
section ReciprocalSums
theorem sum_inv_sub_one_le {s : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hs_prime : ∀ p ∈ s, p.Prime) (hs_dvd : ∀ p ∈ s, p ∣ n)
    {z : ℝ} (hz : 1 < z) (hz_le : ∀ p ∈ s, z ≤ (p : ℝ)) :
    ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (n : ℝ) / ((z - 1) * Real.log z) := by
  have hzm1_pos : 0 < z - 1 := by linarith
  have hterm_le : ∀ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ (1 : ℝ) / (z - 1) := by
    intro p hp
    have hpz : z - 1 ≤ (p : ℝ) - 1 := by linarith [hz_le p hp]
    exact div_le_div_of_nonneg_left (by norm_num) hzm1_pos hpz
  have hsum_le : ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ ∑ _ ∈ s, (1 : ℝ) / (z - 1) :=
    Finset.sum_le_sum hterm_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard_le := card_le_log_div_log hn hs_prime hs_dvd hz hz_le
  have heq : (Real.log (n : ℝ) / Real.log z) / (z - 1) = Real.log (n : ℝ) / ((z - 1) * Real.log z) := by
    rw [div_div, mul_comm (Real.log z)]
  calc
    ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ (s.card : ℝ) * (1 / (z - 1)) := hsum_le
    _ = (s.card : ℝ) / (z - 1) := by ring
    _ ≤ (Real.log (n : ℝ) / Real.log z) / (z - 1) :=
      div_le_div_of_nonneg_right hcard_le (le_of_lt hzm1_pos)
    _ = Real.log (n : ℝ) / ((z - 1) * Real.log z) := heq
theorem sum_inv_sub_one_le_two_mul {s : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hs_prime : ∀ p ∈ s, p.Prime) (hs_dvd : ∀ p ∈ s, p ∣ n)
    {z : ℝ} (hz : 2 ≤ z) (hz_le : ∀ p ∈ s, z ≤ (p : ℝ)) :
    ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * Real.log (n : ℝ) / (z * Real.log z) := by
  have hz_gt1 : 1 < z := by linarith
  have hbound1 := sum_inv_sub_one_le hn hs_prime hs_dvd hz_gt1 hz_le
  have hzm1_pos : 0 < z - 1 := by linarith
  have hz_pos : 0 < z := by linarith
  have h2z : (1 : ℝ) / (z - 1) ≤ 2 / z := by
    rw [div_le_div_iff₀ hzm1_pos hz_pos]
    linarith
  have h1 : Real.log (n : ℝ) / ((z - 1) * Real.log z) = (Real.log (n : ℝ) / Real.log z) * (1 / (z - 1)) := by
    rw [div_mul_div_comm, mul_one, mul_comm (z - 1)]
  have h2 : 2 * Real.log (n : ℝ) / (z * Real.log z) = (Real.log (n : ℝ) / Real.log z) * (2 / z) := by
    rw [div_mul_div_comm, mul_comm 2, mul_comm z]
  have hscale : Real.log (n : ℝ) / ((z - 1) * Real.log z) ≤ 2 * Real.log (n : ℝ) / (z * Real.log z) := by
    have hratio_nonneg : 0 ≤ Real.log (n : ℝ) / Real.log z := by
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_n : 0 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_one]
        exact Real.log_le_log zero_lt_one hn_ge
      have hlog_z : 0 ≤ Real.log z := le_of_lt (Real.log_pos hz_gt1)
      exact div_nonneg hlog_n hlog_z
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left h2z hratio_nonneg
  exact le_trans hbound1 hscale
end ReciprocalSums
section PrimeFilters
noncomputable def fullPrimes (z y : ℝ) : Finset ℕ :=
  (Finset.Ioc (Nat.floor z) (Nat.floor y)).filter (fun q => q.Prime ∧ z < (q : ℝ))
noncomputable def auxiliaryPrimesReal (z y : ℝ) (Δ : ℕ) : Finset ℕ :=
  (fullPrimes z y).filter (fun q => ¬(q ∣ Δ))
noncomputable def removedPrimes (z y : ℝ) (Δ : ℕ) : Finset ℕ :=
  (fullPrimes z y).filter (fun q => q ∣ Δ)
theorem mem_fullPrimes_iff {z y : ℝ} {q : ℕ} (hy : 0 ≤ y) :
    q ∈ fullPrimes z y ↔ q.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ y := by
  rw [fullPrimes, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_hz, hqy⟩, hprime, hzq⟩
    have hq_le_y : (q : ℝ) ≤ y := by
      calc
        (q : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast hqy
        _ ≤ y := Nat.floor_le hy
    exact ⟨hprime, hzq, hq_le_y⟩
  · rintro ⟨hprime, hzq, hqy⟩
    have hq_le_floor : q ≤ Nat.floor y := Nat.le_floor hqy
    have hfloor_lt_q : Nat.floor z < q := by
      rcases le_or_gt 0 z with hz0 | hz0
      · have : (Nat.floor z : ℝ) ≤ z := Nat.floor_le hz0
        exact_mod_cast (show (Nat.floor z : ℝ) < (q : ℝ) by linarith)
      · have : Nat.floor z = 0 := Nat.floor_of_nonpos hz0.le
        rw [this]
        exact hprime.pos
    exact ⟨⟨hfloor_lt_q, hq_le_floor⟩, hprime, hzq⟩
theorem mem_auxiliaryPrimesReal_iff {z y : ℝ} {Δ q : ℕ} (hy : 0 ≤ y) :
    q ∈ auxiliaryPrimesReal z y Δ ↔ q.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ ¬(q ∣ Δ) := by
  rw [auxiliaryPrimesReal, Finset.mem_filter, mem_fullPrimes_iff hy]
  tauto
theorem mem_removedPrimes_iff {z y : ℝ} {Δ q : ℕ} (hy : 0 ≤ y) :
    q ∈ removedPrimes z y Δ ↔ q.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ q ∣ Δ := by
  rw [removedPrimes, Finset.mem_filter, mem_fullPrimes_iff hy]
  tauto
end PrimeFilters
section OmissionMass
noncomputable def etaPhi (z y : ℝ) (Δ : ℕ) : ℝ :=
  ∑ q ∈ removedPrimes z y Δ, (1 : ℝ) / ((q : ℝ) - 1)
theorem etaPhi_le_two_mul {z y : ℝ} {Δ : ℕ} (hΔ : 0 < Δ) (hz : 2 ≤ z) (hy : 0 ≤ y) :
    etaPhi z y Δ ≤ 2 * Real.log (Δ : ℝ) / (z * Real.log z) := by
  dsimp [etaPhi]
  have hs_prime : ∀ p ∈ removedPrimes z y Δ, p.Prime := fun p hp =>
    ((mem_removedPrimes_iff hy).mp hp).1
  have hs_dvd : ∀ p ∈ removedPrimes z y Δ, p ∣ Δ := fun p hp =>
    ((mem_removedPrimes_iff hy).mp hp).2.2.2
  have hz_le : ∀ p ∈ removedPrimes z y Δ, z ≤ (p : ℝ) := fun p hp =>
    le_of_lt (((mem_removedPrimes_iff hy).mp hp).2.1)
  exact sum_inv_sub_one_le_two_mul hΔ hs_prime hs_dvd hz hz_le
end OmissionMass
section UniformBounds
theorem log_Delta_le_sq_real {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) (X : ℝ)
    (hX : 1 ≤ X) (h_ge : ∀ i, 1 ≤ h i) (hinj : Function.Injective h) (h_le : ∀ i, (h i : ℝ) ≤ X) :
    Real.log (Delta h : ℝ) ≤ ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) * Real.log X := by
  have hX_nat_le : ∀ i, h i ≤ Nat.floor X := fun i => Nat.le_floor (h_le i)
  have hDelta_le_pow := Delta_le_pow h (Nat.floor X) h_ge hX_nat_le
  have hpos : 0 < Delta h := Delta_pos h_ge hinj
  have hcast_pos : 0 < (Delta h : ℝ) := Nat.cast_pos.mpr hpos
  have hfloor_le_X : (Nat.floor X : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hpow_le : ((Nat.floor X : ℕ) : ℝ) ^ (Fintype.card ι + (unorderedPairs ι).card) ≤
      X ^ (Fintype.card ι + (unorderedPairs ι).card) := by
    have : (0 : ℝ) ≤ (Nat.floor X : ℝ) := by positivity
    gcongr
  have hDelta_real_le : (Delta h : ℝ) ≤ X ^ (Fintype.card ι + (unorderedPairs ι).card) := by
    calc
      (Delta h : ℝ) ≤ ((Nat.floor X : ℕ) : ℝ) ^ (Fintype.card ι + (unorderedPairs ι).card) := by
        exact_mod_cast hDelta_le_pow
      _ ≤ X ^ (Fintype.card ι + (unorderedPairs ι).card) := hpow_le
  have hlog_le := Real.log_le_log hcast_pos hDelta_real_le
  rw [Real.log_pow X] at hlog_le
  have hcard_le : (↑(Fintype.card ι + (unorderedPairs ι).card) : ℝ) ≤
      (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2 := by
    push_cast
    have := card_unorderedPairs_le ι
    have hcast : ((unorderedPairs ι).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
      exact_mod_cast this
    linarith
  have hlogX_nonneg : 0 ≤ Real.log X := by
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one hX
  calc
    Real.log (Delta h : ℝ) ≤ (↑(Fintype.card ι + (unorderedPairs ι).card) : ℝ) * Real.log X := hlog_le
    _ ≤ ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) * Real.log X :=
      mul_le_mul_of_nonneg_right hcard_le hlogX_nonneg
theorem log_Delta_le_two_mul_cube {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) (X : ℝ)
    (hX : 1 ≤ X) (h_ge : ∀ i, 1 ≤ h i) (hinj : Function.Injective h) (h_le : ∀ i, (h i : ℝ) ≤ X)
    (hlogX : 1 ≤ Real.log X) (hk : (Fintype.card ι : ℝ) ≤ Real.log X) :
    Real.log (Delta h : ℝ) ≤ 2 * (Real.log X) ^ 3 := by
  have hsq := log_Delta_le_sq_real h X hX h_ge hinj h_le
  have hk_nonneg : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hk2 : (Fintype.card ι : ℝ) ^ 2 ≤ (Real.log X) ^ 2 := by
    nlinarith
  have hcard_add : (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2 ≤
      Real.log X + (Real.log X) ^ 2 := by
    linarith
  have hlog_add : Real.log X + (Real.log X) ^ 2 ≤ 2 * (Real.log X) ^ 2 := by
    have : Real.log X ≤ (Real.log X) ^ 2 := by
      nlinarith
    linarith
  have hscale_le : ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) * Real.log X ≤
      (2 * (Real.log X) ^ 2) * Real.log X := by
    have hlog_nonneg : 0 ≤ Real.log X := by linarith
    have : (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2 ≤ 2 * (Real.log X) ^ 2 :=
      le_trans hcard_add hlog_add
    exact mul_le_mul_of_nonneg_right this hlog_nonneg
  have hcube : (2 * (Real.log X) ^ 2) * Real.log X = 2 * (Real.log X) ^ 3 := by ring
  rw [hcube] at hscale_le
  exact le_trans hsq hscale_le
theorem etaPhi_uniform_bound {ι : Type*} [Fintype ι] [LinearOrder ι] (h : ι → ℕ) (X : ℝ)
    (z y : ℝ) (hz2 : 2 ≤ z) (hy : 0 ≤ y)
    (hX : 1 ≤ X) (h_ge : ∀ i, 1 ≤ h i) (hinj : Function.Injective h) (h_le : ∀ i, (h i : ℝ) ≤ X)
    (hlogX : 1 ≤ Real.log X) (hk : (Fintype.card ι : ℝ) ≤ Real.log X) :
    etaPhi z y (Delta h) ≤ 4 * (Real.log X) ^ 3 / (z * Real.log z) := by
  have hpos : 0 < Delta h := Delta_pos h_ge hinj
  have hbound := etaPhi_le_two_mul hpos hz2 hy
  have hlogD := log_Delta_le_two_mul_cube h X hX h_ge hinj h_le hlogX hk
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := by
    rw [← Real.log_one]
    exact Real.log_lt_log zero_lt_one (by linarith)
  have hdenom_pos : 0 < z * Real.log z := mul_pos hz_pos hlogz_pos
  calc
    etaPhi z y (Delta h) ≤ 2 * Real.log (Delta h : ℝ) / (z * Real.log z) := hbound
    _ ≤ 2 * (2 * (Real.log X) ^ 3) / (z * Real.log z) := by
      have : 2 * Real.log (Delta h : ℝ) ≤ 2 * (2 * (Real.log X) ^ 3) := by linarith [hlogD]
      exact div_le_div_of_nonneg_right this (le_of_lt hdenom_pos)
    _ = 4 * (Real.log X) ^ 3 / (z * Real.log z) := by ring
theorem eventual_bound_le_eps {x z ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε)
    (hxε : 4 / ε ≤ x) (hz : x ^ (100 : ℕ) ≤ z) :
    4 * x ^ 3 / (z * Real.log z) ≤ ε := by
  have hx_pos : 0 < x := by linarith
  have hx100_ge_4 : (4 : ℝ) ≤ x ^ (100 : ℕ) := by
    have h2_100 : (4 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this]
      have : (2 : ℕ) ≤ 100 := by norm_num
      gcongr
      norm_num
    have h2_le_x : (2 : ℝ) ^ (100 : ℕ) ≤ x ^ (100 : ℕ) := by
      gcongr
    linarith
  have hz4 : 4 ≤ z := le_trans hx100_ge_4 hz
  have hz_pos : 0 < z := by linarith
  have hlogz_ge1 : 1 ≤ Real.log z := by
    have : Real.exp 1 ≤ (4 : ℝ) := by
      have := Real.exp_one_lt_three
      linarith
    have : Real.exp 1 ≤ z := le_trans this hz4
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog := Real.log_le_log hpos this
    rw [Real.log_exp] at hlog
    exact hlog
  have hdenom : x ^ (100 : ℕ) ≤ z * Real.log z := by
    calc
      x ^ (100 : ℕ) ≤ z := hz
      _ = z * 1 := (mul_one z).symm
      _ ≤ z * Real.log z := mul_le_mul_of_nonneg_left hlogz_ge1 (by linarith)
  have hdenom_pos : 0 < z * Real.log z := by positivity
  have hdiv_le : 4 * x ^ 3 / (z * Real.log z) ≤ 4 * x ^ 3 / x ^ (100 : ℕ) := by
    have hnum_nonneg : 0 ≤ 4 * x ^ 3 := by positivity
    exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hdenom
  have h4x3_div : 4 * x ^ 3 / x ^ (100 : ℕ) = 4 / x ^ (97 : ℕ) := by
    have hpow : x ^ (100 : ℕ) = x ^ (97 : ℕ) * x ^ 3 := by
      rw [← pow_add]
    rw [hpow]
    have hx3_ne : x ^ 3 ≠ 0 := by positivity
    exact mul_div_mul_right 4 (x ^ (97 : ℕ)) hx3_ne
  rw [h4x3_div] at hdiv_le
  have hx_le_x97 : x ≤ x ^ (97 : ℕ) := by
    have : x = x ^ (1 : ℕ) := (pow_one x).symm
    nth_rw 1 [this]
    have : (1 : ℕ) ≤ 97 := by norm_num
    have : 1 ≤ x := by linarith
    gcongr
  have h4_div_le : 4 / x ^ (97 : ℕ) ≤ 4 / x :=
    div_le_div_of_nonneg_left (by norm_num) hx_pos hx_le_x97
  have h4x_le_eps : 4 / x ≤ ε := by
    rw [div_le_iff₀ hx_pos]
    rw [div_le_iff₀ hε] at hxε
    linarith
  calc
    4 * x ^ 3 / (z * Real.log z) ≤ 4 / x ^ (97 : ℕ) := hdiv_le
    _ ≤ 4 / x := h4_div_le
    _ ≤ ε := h4x_le_eps
end UniformBounds
end Erdos1059.OmittedPrimes
end

-- LongGapsSource
section
namespace LongGapsBetweenPrimes
noncomputable section
def normalizer (P : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.erase 1, 1 / ((d.totient : ℝ) * Real.log d)
def coefficient (P d : ℕ) : ℝ :=
  if d = 1 then 1 else -1 / (normalizer P * Real.log d)
lemma one_lt_of_mem_divisors_erase_one {P d : ℕ}
    (hd : d ∈ P.divisors.erase 1) : 1 < d := by
  exact lt_of_le_of_ne (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
    (Finset.ne_of_mem_erase hd).symm
lemma totient_eq_prod_sub_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  exact mul_right_cancel₀ hd.ne_zero (h.trans (mul_comm _ _))
def coefficientAbsMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors.erase 1, |coefficient P d| * (d : ℝ) ^ γ / d.totient
lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith
def eulerProduct (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹
def natPowerHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma sum_smooth_le_eulerProduct {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ eulerProduct N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natPowerHom σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum
theorem tsum_succ_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := neg_lt_neg hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num))
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num), Nat.cast_one, Real.one_rpow,
    show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq] at htail
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hexp)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  apply add_le_add le_rfl
  simpa only [Nat.cast_add, Nat.cast_one] using htail
lemma eulerProduct_le_zeta_bound {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    eulerProduct N σ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have ht := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-σ))
    ((N + 1).smoothNumbers) (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := natPowerHom σ) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (by linarith)) (N + 1)).2
  change HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ (-σ))
    (eulerProduct N σ) at hseries
  rw [hseries.tsum_eq] at ht
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add] at ht
  simp only [Nat.cast_add, Nat.cast_one] at ht
  exact ht.trans (tsum_succ_rpow_le hσ)
lemma euler_factor_comparison {p r : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1 - p ^ (-(1 : ℝ)))⁻¹ ≤
      (1 - p ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hden : 0 < 1 - p ^ (-(1 + r)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hlog : 0 ≤ r * Real.log p := mul_nonneg hr (Real.log_pos hp1).le
  have hpow : 1 - p ^ (-r) ≤ r * Real.log p := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log p * -r)
    nlinarith
  rw [Real.rpow_neg_one, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rw [← div_eq_inv_mul]
  calc
    (1 - p ^ (-(1 + r))) / (1 - p⁻¹) =
        1 + (1 - p ^ (-r)) / (p - 1) := by
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
      field_simp
      ring
    _ ≤ 1 + (r * Real.log p) / (p - 1) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hpow hpm.le)
    _ ≤ 1 + 2 * r * Real.log p / p := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]
    _ ≤ Real.exp (2 * r * Real.log p / p) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * r * Real.log p / p)
theorem eulerProduct_comparison (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    eulerProduct N 1 ≤ eulerProduct N (1 + r) *
      Real.exp (2 * r * ∑ p ∈ N.primesLE, Real.log p / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE,
        (1 - (p : ℝ) ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
      apply Finset.prod_le_prod
      · intro p hp
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        exact (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
          (by norm_num : -(1 : ℝ) < 0)).le
      · intro p hp
        exact euler_factor_comparison
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) hr
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
theorem eulerProduct_one_le {N : ℕ} (hN : 2 ≤ N) :
    eulerProduct N 1 ≤ Real.exp 6 * (1 + Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log N := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ N.primesLE, Real.log p / p) ≤ 3 * Real.log N := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hcost : 2 * (Real.log N)⁻¹ * (∑ p ∈ N.primesLE, Real.log p / p) ≤ 6 := by
    calc
      _ ≤ 2 * (Real.log N)⁻¹ * (3 * Real.log N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 := by field_simp; norm_num
  have hzeta : eulerProduct N (1 + (Real.log N)⁻¹) ≤ 1 + Real.log N := by
    simpa using eulerProduct_le_zeta_bound
      (lt_add_of_pos_right 1 (inv_pos.mpr hlog)) N
  calc
    _ ≤ eulerProduct N (1 + (Real.log N)⁻¹) *
        Real.exp (2 * (Real.log N)⁻¹ * ∑ p ∈ N.primesLE, Real.log p / p) :=
      eulerProduct_comparison N (inv_nonneg.mpr hlog.le)
    _ ≤ (1 + Real.log N) * Real.exp 6 :=
      mul_le_mul hzeta (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _) (by positivity)
    _ = _ := mul_comm _ _
def divisorEulerMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors, (d : ℝ) ^ γ / d.totient
lemma divisorEulerMoment_primeProduct (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (γ : ℝ) :
    divisorEulerMoment (∏ p ∈ ps, p) γ =
      ∏ p ∈ ps, (1 + (p : ℝ) ^ γ / ((p : ℝ) - 1)) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => (n : ℝ) ^ γ / n.totient, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b hab
      change ((a * b : ℕ) : ℝ) ^ γ / ((a * b).totient : ℝ) =
        ((a : ℝ) ^ γ / a.totient) * ((b : ℝ) ^ γ / b.totient)
      rw [Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact (div_mul_div_comm _ _ _ _).symm
  have hsq : Squarefree (∏ p ∈ ps, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hps p hp) (hps q hq)).mpr hpq))
      (fun p hp => (hps p hp).squarefree)
  have h := hf.prodPrimeFactors_one_add_of_squarefree hsq
  rw [Nat.primeFactors_prod hps] at h
  calc
    _ = ∏ p ∈ ps, (1 + f p) := h.symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      change 1 + (p : ℝ) ^ γ / p.totient = _
      rw [Nat.totient_prime (hps p hp), Nat.cast_sub (hps p hp).one_le, Nat.cast_one]
lemma eulerProduct_pos (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < eulerProduct N σ := by
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)))
lemma eulerProduct_antitone (N : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) :
    eulerProduct N τ ≤ eulerProduct N σ := by
  apply Finset.prod_le_prod
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)).le)
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have hden : 0 < 1 - (p : ℝ) ^ (-σ) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le hden
    have h := Real.rpow_le_rpow_of_exponent_le hp1.le (show -τ ≤ -σ by linarith)
    linarith
def auxiliaryPrimes (Z Y : ℕ) : Finset ℕ := Y.primesLE \ Z.primesLE
def auxiliaryProduct (Z Y : ℕ) : ℕ := ∏ p ∈ auxiliaryPrimes Z Y, p
lemma auxiliaryPrimes_prime {Z Y p : ℕ} (hp : p ∈ auxiliaryPrimes Z Y) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
lemma mem_auxiliaryPrimes {Z Y p : ℕ} :
    p ∈ auxiliaryPrimes Z Y ↔ p.Prime ∧ Z < p ∧ p ≤ Y := by
  simp only [auxiliaryPrimes, Finset.mem_sdiff, Nat.mem_primesLE, not_and_or, not_le]
  tauto
lemma auxiliaryProduct_pos (Z Y : ℕ) : 0 < auxiliaryProduct Z Y :=
  Finset.prod_pos (fun _ hp => (auxiliaryPrimes_prime hp).pos)
lemma auxiliary_euler_factorization {Z Y : ℕ} (hZY : Z ≤ Y) (σ : ℝ) :
    (∏ p ∈ auxiliaryPrimes Z Y, (1 - (p : ℝ) ^ (-σ))⁻¹) * eulerProduct Z σ =
      eulerProduct Y σ := Finset.prod_sdiff (Nat.primesLE_mono hZY)
lemma squarefree_euler_factor_ge {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    (1 - p ^ (-(1 + t)))⁻¹ ≤ 1 + p ^ (-t) / (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : p ^ (-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos ht)
  have hden : 0 < 1 - p ^ (-(1 + t)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  rw [← one_div, div_le_iff₀ hden, neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  field_simp
  nlinarith [mul_nonneg (Real.rpow_nonneg hp0.le (-t)) (sub_nonneg.mpr hpow.le)]
theorem divisorEulerMoment_ge_eulerProduct {Z Y : ℕ} (hZY : Z ≤ Y) {t : ℝ} (ht : 0 < t) :
    eulerProduct Y (1 + t) ≤
      divisorEulerMoment (auxiliaryProduct Z Y) (-t) * eulerProduct Z (1 + t) := by
  classical
  rw [← auxiliary_euler_factorization hZY (1 + t)]
  apply mul_le_mul_of_nonneg_right _ (eulerProduct_pos Z (by linarith)).le
  rw [auxiliaryProduct, divisorEulerMoment_primeProduct _
    (fun _ hp => auxiliaryPrimes_prime hp)]
  apply Finset.prod_le_prod
  · intro p hp
    exact (inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (auxiliaryPrimes_prime hp).one_lt) (by linarith)))).le
  · intro p hp
    exact squarefree_euler_factor_ge
      (by exact_mod_cast (auxiliaryPrimes_prime hp).one_lt) ht
lemma eulerProduct_ge_power_integral (Y : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 - ((Y : ℝ) + 1) ^ (-t)) / t ≤ eulerProduct Y (1 + t) := by
  calc
    _ = ∫ x : ℝ in 1..(Y : ℝ) + 1, x ^ (-(1 + t)) := by
      rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
      · rw [show -(1 + t) + 1 = -t by ring, Real.one_rpow]
        ring
      · rw [Set.uIcc_of_le (le_add_of_nonneg_left (Nat.cast_nonneg Y))]
        norm_num
    _ ≤ ∑ n ∈ Finset.Ico 1 (Y + 1), (n : ℝ) ^ (-(1 + t)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        AntitoneOn.integral_le_sum_Ico (a := 1) (b := Y + 1)
          (f := fun x : ℝ => x ^ (-(1 + t))) (by omega) (by
            intro x hx y _ hxy
            exact Real.rpow_le_rpow_of_nonpos
              (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith))
    _ ≤ _ := sum_smooth_le_eulerProduct (by linarith)
      (Finset.Ico 1 (Y + 1)) (fun n hn => Nat.mem_smoothNumbers_of_lt
        (by have := Finset.mem_Ico.mp hn; omega) (Finset.mem_Ico.mp hn).2)
lemma eulerProduct_ge_one_div_two_mul (Y : ℕ) {t : ℝ} (ht : 0 < t)
    (hscale : 1 ≤ t * Real.log ((Y : ℝ) + 1)) :
    1 / (2 * t) ≤ eulerProduct Y (1 + t) := by
  have hpow : ((Y : ℝ) + 1) ^ (-t) ≤ 1 / 2 := by
    rw [Real.rpow_def_of_pos (by positivity),
      show Real.log ((Y : ℝ) + 1) * -t = -(t * Real.log ((Y : ℝ) + 1)) by ring,
      Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp (t * Real.log ((Y : ℝ) + 1))])
  calc
    1 / (2 * t) = (1 / 2) / t := by ring
    _ ≤ (1 - ((Y : ℝ) + 1) ^ (-t)) / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    _ ≤ eulerProduct Y (1 + t) := eulerProduct_ge_power_integral Y ht
lemma divisorEulerMoment_nonneg (P : ℕ) (γ : ℝ) : 0 ≤ divisorEulerMoment P γ :=
  Finset.sum_nonneg (fun _d _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Nat.cast_nonneg _))
theorem divisorEulerMoment_lower {Z Y : ℕ} (hZY : Z ≤ Y) {t A : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hZA : eulerProduct Z 1 ≤ A)
    (hscale : 1 ≤ t * Real.log ((Y : ℝ) + 1)) :
    1 / (2 * t * A) ≤ divisorEulerMoment (auxiliaryProduct Z Y) (-t) := by
  have hZ := (eulerProduct_antitone Z (by norm_num : (0 : ℝ) < 1)
    (by linarith : 1 ≤ 1 + t)).trans hZA
  have h := (eulerProduct_ge_one_div_two_mul Y ht hscale).trans
    ((divisorEulerMoment_ge_eulerProduct hZY ht).trans
      (mul_le_mul_of_nonneg_left hZ (divisorEulerMoment_nonneg _ _)))
  calc
    1 / (2 * t * A) = (1 / (2 * t)) / A := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ divisorEulerMoment (auxiliaryProduct Z Y) (-t) := (div_le_iff₀ hA).mpr h
lemma continuous_divisorEulerMoment (P : ℕ) :
    Continuous (fun t : ℝ => divisorEulerMoment P (-t)) := by
  unfold divisorEulerMoment
  apply continuous_finsetSum
  intro d hd
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  simp only [Real.rpow_def_of_pos hdpos]
  fun_prop
lemma integral_exp_decay_le {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (b : ℝ) :
    (∫ t : ℝ in a..b, Real.exp (-L * t)) ≤ 1 / L := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hL.ne'),
    integral_exp, smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (Real.exp_nonneg _)).trans
      (Real.exp_le_one_iff.mpr (by nlinarith))) hL.le
theorem normalizer_integral_le {P : ℕ} (hP : P ≠ 0) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (∫ t : ℝ in a..b, divisorEulerMoment P (-t) - 1) ≤ normalizer P := by
  have hsum (t : ℝ) : divisorEulerMoment P (-t) - 1 =
      ∑ d ∈ P.divisors.erase 1, (d : ℝ) ^ (-t) / d.totient := by
    rw [divisorEulerMoment,
      ← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.mpr hP)]
    simp
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum]
  · unfold normalizer
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast one_lt_of_mem_divisors_erase_one hd
    have hlog : 0 < Real.log d := Real.log_pos hd1
    simp_rw [Real.rpow_def_of_pos (zero_lt_one.trans hd1), mul_neg,
      ← neg_mul]
    rw [intervalIntegral.integral_div]
    calc
      (∫ t : ℝ in a..b, Real.exp (-Real.log d * t)) / (d.totient : ℝ) ≤
          (1 / Real.log d) / (d.totient : ℝ) :=
        div_le_div_of_nonneg_right (integral_exp_decay_le hlog ha b) (Nat.cast_nonneg _)
      _ = 1 / ((d.totient : ℝ) * Real.log d) := by ring
  · intro d hd
    have hdpos : 0 < (d : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
    apply Continuous.intervalIntegrable
    simp_rw [Real.rpow_def_of_pos hdpos]
    fun_prop
theorem normalizer_lower_integral {Z Y : ℕ} (hZY : Z ≤ Y) {A a b : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) (hZA : eulerProduct Z 1 ≤ A)
    (hscale : 1 ≤ a * Real.log ((Y : ℝ) + 1)) :
    (Real.log b - Real.log a) / (2 * A) - (b - a) ≤ normalizer (auxiliaryProduct Z Y) := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ha.trans_le ht.1
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) MeasureTheory.volume a b :=
    (continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')).intervalIntegrable
  calc
    _ = ∫ t : ℝ in a..b, (1 / t) / (2 * A) - 1 := by
      rw [intervalIntegral.integral_sub (hinv.div_const _) intervalIntegrable_const,
        intervalIntegral.integral_div, integral_one_div (by
          intro ht
          exact (hpos 0 ht).false),
        Real.log_div (ha.trans_le hab).ne' ha.ne']
      simp
    _ ≤ ∫ t : ℝ in a..b, divisorEulerMoment (auxiliaryProduct Z Y) (-t) - 1 := by
      apply intervalIntegral.integral_mono_on hab
        ((hinv.div_const _).sub intervalIntegrable_const)
        (((continuous_divisorEulerMoment _).sub continuous_const).intervalIntegrable a b)
      intro t ht
      have htpos := ha.trans_le ht.1
      have htscale : 1 ≤ t * Real.log ((Y : ℝ) + 1) :=
        hscale.trans (mul_le_mul_of_nonneg_right ht.1
          (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg Y))))
      calc
        (1 / t) / (2 * A) - 1 = 1 / (2 * t * A) - 1 := by ring
        _ ≤ _ := sub_le_sub_right (divisorEulerMoment_lower hZY htpos hA hZA htscale) 1
    _ ≤ normalizer (auxiliaryProduct Z Y) :=
      normalizer_integral_le (auxiliaryProduct_pos Z Y).ne' ha.le b
lemma normalizer_lower_bound {Z Y : ℕ} (hZY : Z ≤ Y) {A : ℝ}
    (hA : 0 < A) (hZA : eulerProduct Z 1 ≤ A)
    (hAY : A ≤ Real.log ((Y : ℝ) + 1)) :
    Real.log (Real.log ((Y : ℝ) + 1)) - Real.log A - 2 ≤
      2 * A * normalizer (auxiliaryProduct Z Y) := by
  have hlog : 0 < Real.log ((Y : ℝ) + 1) := hA.trans_le hAY
  have h := normalizer_lower_integral hZY hA (one_div_pos.mpr hlog)
    (one_div_le_one_div_of_le hA hAY) hZA
    (by rw [one_div_mul_cancel hlog.ne'])
  simp only [one_div, Real.log_inv] at h
  have hmul := (div_le_iff₀ (show 0 < 2 * A by positivity)).mp
    (sub_le_iff_le_add.mp h)
  nlinarith [mul_inv_cancel₀ hA.ne',
    mul_nonneg hA.le (inv_nonneg.mpr hlog.le)]
structure CoefficientEstimates (P : ℕ) (β C : ℝ) : Prop where
  one_lt : 1 < P
  squarefree : Squarefree P
  abs_le_one : ∀ d ∈ P.divisors, |coefficient P d| ≤ 1
  absMoment_le : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 2 * β → coefficientAbsMoment P γ ≤ C
  moment_control : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 2 * β →
    coefficientAbsMoment P γ ≤ C * normalizer P
end
end LongGapsBetweenPrimes
end

-- NormalizerBounds
section
namespace Erdos1059
open scoped BigOperators
open Erdos1059.PrimeProducts
noncomputable section
def phiWeight (d : ℕ) : ℝ := 1 / (d.totient : ℝ)
def Bphi (P : Finset ℕ) : ℝ :=
  Erdos1059.normalizer (∏ p ∈ P, p).divisors phiWeight
def Brho (P : Finset ℕ) : ℝ :=
  Erdos1059.normalizer (∏ p ∈ P, p).divisors PrimeProducts.rho
def etaLoss (P0 P : Finset ℕ) : ℝ :=
  ∑ q ∈ P0 \ P, 1 / ((q : ℝ) - 1)
def termPhi (s : Finset ℕ) : ℝ :=
  1 / (((∏ p ∈ s, p).totient : ℝ) * Real.log ((∏ p ∈ s, p : ℕ) : ℝ))
lemma termPhi_nonneg (s : Finset ℕ) : 0 ≤ termPhi s := by
  dsimp [termPhi]
  positivity
lemma totient_eq_prod_sub_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  exact mul_right_cancel₀ hd.ne_zero (h.trans (mul_comm _ _))
theorem one_div_totient_le_rho_of_squarefree {d : ℕ} (hd_sq : Squarefree d)
    (hprimes : ∀ q ∈ d.primeFactors, 3 ≤ q) :
    1 / (d.totient : ℝ) ≤ rho d := by
  have htot_eq := totient_eq_prod_sub_one_of_squarefree hd_sq
  rw [htot_eq]
  have hcast_prod : ((∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℝ) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp3 := hprimes p hp
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hcast_prod, one_div, ← Finset.prod_inv_distrib]
  dsimp [rho, localRho]
  apply Finset.prod_le_prod
  · intro p hp
    have hp3 := hprimes p hp
    have : (1 : ℝ) < (p : ℝ) := by
      have : 1 < p := by omega
      exact_mod_cast this
    positivity
  · intro p hp
    have hp3 := hprimes p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by
      have : 2 < p := by omega
      exact_mod_cast this
    have hsub : (p : ℝ) - 2 ≤ (p : ℝ) - 1 := by linarith
    have hden1 : 0 < (p : ℝ) - 2 := by linarith
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hden1 hsub
theorem Bphi_le_Brho {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_ge : ∀ p ∈ P, 3 ≤ p) :
    Bphi P ≤ Brho P := by
  dsimp [Bphi, Brho, Erdos1059.normalizer]
  apply Finset.sum_le_sum
  intro d hd
  have hd_div := Finset.mem_of_mem_erase hd
  have hd_ne1 := Finset.ne_of_mem_erase hd
  have hd_pos := Nat.pos_of_mem_divisors hd_div
  have hd_gt1 : 1 < d := by omega
  have hd_sq := PrimeProducts.squarefree_of_mem_divisors hP_prime hd_div
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd_gt1)
  have hd_primes : ∀ q ∈ d.primeFactors, 3 ≤ q := by
    intro q hq
    have hq_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
    have hq_dvd_N : q ∣ ∏ p ∈ P, p := hq_dvd.trans (Nat.dvd_of_mem_divisors hd_div)
    have hN_pos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP_prime p hp).pos)
    have hq_mem_P : q ∈ P := by
      rw [← Nat.primeFactors_prod hP_prime]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hq_dvd_N, ne_of_gt hN_pos⟩
    exact hP_ge q hq_mem_P
  have hle := one_div_totient_le_rho_of_squarefree hd_sq hd_primes
  dsimp [phiWeight]
  exact div_le_div_of_nonneg_right hle (le_of_lt hlog_pos)
theorem Bphi_eq_sum_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Bphi P = ∑ s ∈ P.powerset.erase ∅, termPhi s := by
  dsimp [Bphi, Erdos1059.normalizer, phiWeight, termPhi]
  have h1 : 1 ∈ (∏ p ∈ P, p).divisors := one_mem_divisors_prod hP
  have hemb : ∅ ∈ P.powerset := Finset.empty_mem_powerset P
  have htot := sum_divisors_eq_sum_powerset hP
    (fun d => (1 / (d.totient : ℝ)) / Real.log (d : ℝ))
  rw [← Finset.add_sum_erase _ _ h1] at htot
  rw [← Finset.add_sum_erase _ _ hemb] at htot
  have hprod_empty : ∏ p ∈ (∅ : Finset ℕ), p = 1 := Finset.prod_empty
  rw [hprod_empty] at htot
  have heq_terms : ∀ s ∈ P.powerset.erase ∅,
      (1 / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) / Real.log ((∏ p ∈ s, p : ℕ) : ℝ) =
        1 / (((∏ p ∈ s, p).totient : ℝ) * Real.log ((∏ p ∈ s, p : ℕ) : ℝ)) := by
    intro s _
    ring
  rw [Finset.sum_congr rfl heq_terms] at htot
  linarith
theorem Bphi_diff_eq_sum_sdiff {P0 P : Finset ℕ} (hP : P ⊆ P0)
    (hP0_prime : ∀ p ∈ P0, p.Prime) :
    Bphi P0 - Bphi P = ∑ s ∈ (P0.powerset.erase ∅) \ (P.powerset.erase ∅), termPhi s := by
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => hP0_prime p (hP hp)
  rw [Bphi_eq_sum_powerset hP0_prime, Bphi_eq_sum_powerset hP_prime]
  have hsub : P.powerset.erase ∅ ⊆ P0.powerset.erase ∅ := by
    intro s hs
    rw [Finset.mem_erase] at hs ⊢
    exact ⟨hs.1, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs.2).trans hP)⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
lemma sum_powerset_filter_mem_eq_sum_erase_powerset
    {α : Type*} [DecidableEq α] (P0 : Finset α) {q : α} (hq : q ∈ P0)
    (f : Finset α → ℝ) :
    ∑ s ∈ P0.powerset.filter (fun s => q ∈ s), f s =
      ∑ t ∈ (P0.erase q).powerset, f (insert q t) := by
  refine Finset.sum_bij (fun s _ => s.erase q) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hs.1 hx.2⟩
  · intro s1 hs1 s2 hs2 heq
    rw [Finset.mem_filter] at hs1 hs2
    rw [← Finset.insert_erase hs1.2, heq, Finset.insert_erase hs2.2]
  · intro t ht
    rw [Finset.mem_powerset] at ht
    have hq_not_t : q ∉ t := fun h => (Finset.mem_erase.mp (ht h)).1 rfl
    refine ⟨insert q t, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, Finset.mem_insert_self q t⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_t
      · exact hq
      · exact Finset.mem_of_mem_erase (ht hx_t)
    · exact Finset.erase_insert hq_not_t
  · intro s hs
    rw [Finset.mem_filter] at hs
    congr 1
    exact (Finset.insert_erase hs.2).symm
lemma coprime_prime_prod_of_not_mem {q : ℕ} (hq : q.Prime)
    {t : Finset ℕ} (ht_prime : ∀ p ∈ t, p.Prime) (hqt : q ∉ t) :
    Nat.Coprime q (∏ p ∈ t, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  have hp_prime := ht_prime p hp
  have hne : q ≠ p := fun h => hqt (h ▸ hp)
  exact (Nat.coprime_primes hq hp_prime).mpr hne
lemma prod_primes_ge_of_ge {s : Finset ℕ} (hs_ne : s.Nonempty)
    {z : ℝ} (hz : 1 < z) (hs_ge : ∀ p ∈ s, z ≤ (p : ℝ)) :
    z ≤ ((∏ p ∈ s, p : ℕ) : ℝ) := by
  obtain ⟨p0, hp0⟩ := hs_ne
  have hp0_le : (p0 : ℝ) ≤ ((∏ p ∈ s, p : ℕ) : ℝ) := by
    have hp0_dvd : p0 ∣ ∏ p ∈ s, p := Finset.dvd_prod_of_mem (fun x => x) hp0
    have hp0_pos : 0 < p0 := by
      have : 1 < (p0 : ℝ) := hz.trans_le (hs_ge p0 hp0)
      exact_mod_cast (by linarith : 0 < (p0 : ℝ))
    have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => by
      have : 1 < (p : ℝ) := hz.trans_le (hs_ge p hp)
      exact_mod_cast (by linarith : 0 < (p : ℝ)))
    exact_mod_cast Nat.le_of_dvd hpos hp0_dvd
  exact (hs_ge p0 hp0).trans hp0_le
lemma termPhi_insert_empty {q : ℕ} (hq : q.Prime) {z : ℝ} (hz : 1 < z)
    (hqz : z ≤ (q : ℝ)) :
    termPhi ({q} : Finset ℕ) ≤ (1 / ((q : ℝ) - 1)) * (1 / Real.log z) := by
  dsimp [termPhi]
  rw [Finset.prod_singleton]
  have htot : q.totient = q - 1 := Nat.totient_prime hq
  rw [htot]
  have hcast_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    have : 1 ≤ q := hq.one_le
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [hcast_sub]
  have hq_gt1 : 1 < (q : ℝ) := hz.trans_le hqz
  have hlog_z_pos : 0 < Real.log z := Real.log_pos hz
  have hlog_q_ge : Real.log z ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by linarith) hqz
  have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
  have hdenom1 : 0 < ((q : ℝ) - 1) * Real.log z := mul_pos hq1_pos hlog_z_pos
  have hdenom2 : ((q : ℝ) - 1) * Real.log z ≤ ((q : ℝ) - 1) * Real.log (q : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_q_ge (le_of_lt hq1_pos)
  rw [div_mul_div_comm, mul_one]
  exact one_div_le_one_div_of_le hdenom1 hdenom2
lemma termPhi_insert_nonempty {q : ℕ} (hq : q.Prime)
    {t : Finset ℕ} (ht_ne : t.Nonempty) (ht_prime : ∀ p ∈ t, p.Prime)
    (hqt : q ∉ t) {z : ℝ} (hz : 1 < z)
    (hqz : z ≤ (q : ℝ)) (ht_ge : ∀ p ∈ t, z ≤ (p : ℝ)) :
    termPhi (insert q t) ≤ (1 / ((q : ℝ) - 1)) * termPhi t := by
  dsimp [termPhi]
  rw [Finset.prod_insert hqt]
  have hcop : Nat.Coprime q (∏ p ∈ t, p) :=
    coprime_prime_prod_of_not_mem hq ht_prime hqt
  have htot : (q * ∏ p ∈ t, p).totient = (q - 1) * (∏ p ∈ t, p).totient := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hq]
  rw [htot]
  have hcast_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    have : 1 ≤ q := hq.one_le
    rw [Nat.cast_sub this, Nat.cast_one]
  have hcast_tot : (((q - 1) * (∏ p ∈ t, p).totient : ℕ) : ℝ) =
      ((q : ℝ) - 1) * (((∏ p ∈ t, p).totient : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hcast_sub]
  rw [hcast_tot]
  have hprod_t_pos : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp => (ht_prime p hp).pos)
  have hcast_mul_prod : ((q * ∏ p ∈ t, p : ℕ) : ℝ) = (q : ℝ) * ((∏ p ∈ t, p : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast_mul_prod]
  have hq_pos : 0 < (q : ℝ) := by
    have : 1 < (q : ℝ) := hz.trans_le hqz
    linarith
  have ht_pos : 0 < ((∏ p ∈ t, p : ℕ) : ℝ) := by exact_mod_cast hprod_t_pos
  rw [Real.log_mul hq_pos.ne' ht_pos.ne']
  have hlog_q_pos : 0 < Real.log (q : ℝ) := Real.log_pos (hz.trans_le hqz)
  have hlog_le : Real.log ((∏ p ∈ t, p : ℕ) : ℝ) ≤ Real.log (q : ℝ) + Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
    linarith
  have htot_t_pos : 0 < (((∏ p ∈ t, p).totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hprod_t_pos
  have hq1_pos : 0 < (q : ℝ) - 1 := by
    have : 1 < (q : ℝ) := hz.trans_le hqz
    linarith
  have hprod_t_ge : (1 : ℝ) < ((∏ p ∈ t, p : ℕ) : ℝ) := by
    have := prod_primes_ge_of_ge ht_ne hz ht_ge
    exact hz.trans_le this
  have hlog_t_pos : 0 < Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := Real.log_pos hprod_t_ge
  have hden1 : 0 < ((q : ℝ) - 1) * (((∏ p ∈ t, p).totient : ℕ) : ℝ) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
    positivity
  have hden2 : ((q : ℝ) - 1) * (((∏ p ∈ t, p).totient : ℕ) : ℝ) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ) ≤
      ((q : ℝ) - 1) * (((∏ p ∈ t, p).totient : ℕ) : ℝ) * (Real.log (q : ℝ) + Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left hlog_le
    positivity
  have hstep : 1 / (((q : ℝ) - 1) * (((∏ p ∈ t, p).totient : ℕ) : ℝ) *
      (Real.log (q : ℝ) + Real.log ((∏ p ∈ t, p : ℕ) : ℝ))) ≤
      1 / (((q : ℝ) - 1) * (((∏ p ∈ t, p).totient : ℕ) : ℝ) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) :=
    one_div_le_one_div_of_le hden1 hden2
  have hrewrite : 1 / (((q : ℝ) - 1) * (((∏ p ∈ t, p).totient : ℕ) : ℝ) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) =
      (1 / ((q : ℝ) - 1)) * (1 / ((((∏ p ∈ t, p).totient : ℕ) : ℝ) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ))) := by
    rw [div_mul_div_comm, mul_one, mul_assoc]
  rw [hrewrite] at hstep
  exact hstep
theorem sum_powerset_filter_mem_termPhi_le (P0 : Finset ℕ) {q : ℕ} (hq : q ∈ P0)
    (hP0_prime : ∀ p ∈ P0, p.Prime) {z : ℝ} (hz : 1 < z)
    (hP0_ge : ∀ p ∈ P0, z ≤ (p : ℝ)) :
    ∑ s ∈ P0.powerset.filter (fun s => q ∈ s), termPhi s ≤
      (1 / ((q : ℝ) - 1)) * (Bphi P0 + 1 / Real.log z) := by
  have hq_prime : q.Prime := hP0_prime q hq
  have hqz : z ≤ (q : ℝ) := hP0_ge q hq
  rw [sum_powerset_filter_mem_eq_sum_erase_powerset P0 hq]
  have hempty : ∅ ∈ (P0.erase q).powerset := Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ hempty]
  have hinsert_empty : insert q (∅ : Finset ℕ) = {q} := rfl
  rw [hinsert_empty]
  have hterm_empty := termPhi_insert_empty hq_prime hz hqz
  have hsum_nonempty_le :
      ∑ t ∈ (P0.erase q).powerset.erase ∅, termPhi (insert q t) ≤
        (1 / ((q : ℝ) - 1)) * Bphi P0 := by
    have hterm_le : ∀ t ∈ (P0.erase q).powerset.erase ∅,
        termPhi (insert q t) ≤ (1 / ((q : ℝ) - 1)) * termPhi t := by
      intro t ht
      rw [Finset.mem_erase, Finset.mem_powerset] at ht
      have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht.1
      have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
        hP0_prime p (Finset.mem_of_mem_erase (ht.2 hp))
      have hqt : q ∉ t := fun h => (Finset.mem_erase.mp (ht.2 h)).1 rfl
      have ht_ge : ∀ p ∈ t, z ≤ (p : ℝ) := fun p hp =>
        hP0_ge p (Finset.mem_of_mem_erase (ht.2 hp))
      exact termPhi_insert_nonempty hq_prime ht_ne ht_prime hqt hz hqz ht_ge
    have hsum1 : ∑ t ∈ (P0.erase q).powerset.erase ∅, termPhi (insert q t) ≤
        ∑ t ∈ (P0.erase q).powerset.erase ∅, (1 / ((q : ℝ) - 1)) * termPhi t :=
      Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum1
    have hsub : (P0.erase q).powerset.erase ∅ ⊆ P0.powerset.erase ∅ := by
      intro t ht
      rw [Finset.mem_erase, Finset.mem_powerset] at ht ⊢
      exact ⟨ht.1, ht.2.trans (Finset.erase_subset q P0)⟩
    have hsum2 : ∑ t ∈ (P0.erase q).powerset.erase ∅, termPhi t ≤
        ∑ t ∈ P0.powerset.erase ∅, termPhi t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => termPhi_nonneg t)
    rw [← Bphi_eq_sum_powerset hP0_prime] at hsum2
    have hq1_pos : 0 < (q : ℝ) - 1 := by
      have : 1 < (q : ℝ) := hz.trans_le hqz
      linarith
    have hmul_le : (1 / ((q : ℝ) - 1)) * ∑ t ∈ (P0.erase q).powerset.erase ∅, termPhi t ≤
        (1 / ((q : ℝ) - 1)) * Bphi P0 :=
      mul_le_mul_of_nonneg_left hsum2 (by positivity)
    exact hsum1.trans hmul_le
  calc
    termPhi {q} + ∑ t ∈ (P0.erase q).powerset.erase ∅, termPhi (insert q t)
      ≤ (1 / ((q : ℝ) - 1)) * (1 / Real.log z) + (1 / ((q : ℝ) - 1)) * Bphi P0 :=
        add_le_add hterm_empty hsum_nonempty_le
    _ = (1 / ((q : ℝ) - 1)) * (Bphi P0 + 1 / Real.log z) := by ring
lemma sum_diff_le_sum_filter
    (P0 P : Finset ℕ) :
    ∑ s ∈ (P0.powerset.erase ∅) \ (P.powerset.erase ∅), termPhi s ≤
      ∑ q ∈ P0 \ P, ∑ s ∈ P0.powerset.filter (fun s => q ∈ s), termPhi s := by
  let D := (P0.powerset.erase ∅) \ (P.powerset.erase ∅)
  have hD_sub : D ⊆ P0.powerset := by
    intro s hs
    have hs1 : s ∈ P0.powerset.erase ∅ := (Finset.mem_sdiff.mp hs).1
    exact Finset.mem_of_mem_erase hs1
  have h_le_each (s : Finset ℕ) (hs : s ∈ D) :
      termPhi s ≤ ∑ q ∈ P0 \ P, if q ∈ s then termPhi s else 0 := by
    have hs_mem1 : s ∈ P0.powerset.erase ∅ := (Finset.mem_sdiff.mp hs).1
    have hs_not_mem2 : s ∉ P.powerset.erase ∅ := (Finset.mem_sdiff.mp hs).2
    have hs_ne : s ≠ ∅ := Finset.ne_of_mem_erase hs_mem1
    have hs_sub_P0 : s ⊆ P0 := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hs_mem1)
    have hs_not_sub_P : ¬s ⊆ P := by
      intro hs_sub
      apply hs_not_mem2
      rw [Finset.mem_erase]
      exact ⟨hs_ne, Finset.mem_powerset.mpr hs_sub⟩
    have h_diff_ne : (s \ P).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h_empty
      apply hs_not_sub_P
      intro x hx
      by_contra hxP
      have : x ∈ s \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
      rw [h_empty] at this
      simp at this
    have hcard : 1 ≤ (s \ P).card := Finset.card_pos.mpr h_diff_ne
    have hcard_real : (1 : ℝ) ≤ ((s \ P).card : ℝ) := by exact_mod_cast hcard
    have hterm_le : termPhi s ≤ ((s \ P).card : ℝ) * termPhi s := by
      have := mul_le_mul_of_nonneg_right hcard_real (termPhi_nonneg s)
      simpa using this
    have hcard_sum : ((s \ P).card : ℝ) * termPhi s = ∑ q ∈ s \ P, termPhi s := by
      simp [Finset.sum_const]
    rw [hcard_sum] at hterm_le
    have heq_sum : (∑ q ∈ s \ P, termPhi s) = ∑ q ∈ P0 \ P, if q ∈ s then termPhi s else 0 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext q
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hq_s, hq_not_P⟩
          exact ⟨⟨hs_sub_P0 hq_s, hq_not_P⟩, hq_s⟩
        · rintro ⟨⟨hq_P0, hq_not_P⟩, hq_s⟩
          exact ⟨hq_s, hq_not_P⟩
      · intro q _
        rfl
    rwa [heq_sum] at hterm_le
  have hsum1 : ∑ s ∈ D, termPhi s ≤
      ∑ s ∈ D, ∑ q ∈ P0 \ P, if q ∈ s then termPhi s else 0 :=
    Finset.sum_le_sum h_le_each
  have hsum2 : (∑ s ∈ D, ∑ q ∈ P0 \ P, if q ∈ s then termPhi s else 0) ≤
      ∑ s ∈ P0.powerset, ∑ q ∈ P0 \ P, if q ∈ s then termPhi s else 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hD_sub
    intro s _ _
    apply Finset.sum_nonneg
    intro q _
    split_ifs
    · exact termPhi_nonneg s
    · exact le_rfl
  have hcomm : (∑ s ∈ P0.powerset, ∑ q ∈ P0 \ P, if q ∈ s then termPhi s else 0) =
      ∑ q ∈ P0 \ P, ∑ s ∈ P0.powerset, if q ∈ s then termPhi s else 0 := Finset.sum_comm
  rw [hcomm] at hsum2
  have hsum3 : (∑ q ∈ P0 \ P, ∑ s ∈ P0.powerset, if q ∈ s then termPhi s else 0) =
      ∑ q ∈ P0 \ P, ∑ s ∈ P0.powerset.filter (fun s => q ∈ s), termPhi s := by
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_filter]
  linarith
theorem Bphi_sub_le_etaLoss {P0 P : Finset ℕ} (hP : P ⊆ P0)
    (hP0_prime : ∀ p ∈ P0, p.Prime) {z : ℝ} (hz : 1 < z)
    (hP0_ge : ∀ p ∈ P0, z ≤ (p : ℝ)) :
    Bphi P0 - Bphi P ≤ etaLoss P0 P * (Bphi P0 + 1 / Real.log z) := by
  rw [Bphi_diff_eq_sum_sdiff hP hP0_prime]
  have hdiff := sum_diff_le_sum_filter P0 P
  have hsum : ∑ q ∈ P0 \ P, ∑ s ∈ P0.powerset.filter (fun s => q ∈ s), termPhi s ≤
      ∑ q ∈ P0 \ P, (1 / ((q : ℝ) - 1)) * (Bphi P0 + 1 / Real.log z) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq_in_P0 : q ∈ P0 := (Finset.mem_sdiff.mp hq).1
    exact sum_powerset_filter_mem_termPhi_le P0 hq_in_P0 hP0_prime hz hP0_ge
  rw [← Finset.sum_mul] at hsum
  exact hdiff.trans hsum
theorem Bphi_lower_bound_of_loss {P0 P : Finset ℕ} (hP : P ⊆ P0)
    (hP0_prime : ∀ p ∈ P0, p.Prime) {z : ℝ} (hz : 1 < z)
    (hP0_ge : ∀ p ∈ P0, z ≤ (p : ℝ)) :
    (1 - etaLoss P0 P) * Bphi P0 - etaLoss P0 P / Real.log z ≤ Bphi P := by
  have hloss := Bphi_sub_le_etaLoss hP hP0_prime hz hP0_ge
  have hring : (1 - etaLoss P0 P) * Bphi P0 - etaLoss P0 P / Real.log z =
      Bphi P0 - etaLoss P0 P * (Bphi P0 + 1 / Real.log z) := by ring
  rw [hring]
  linarith
theorem Brho_lower_bound_of_loss {P0 P : Finset ℕ} (hP : P ⊆ P0)
    (hP0_prime : ∀ p ∈ P0, p.Prime) {z : ℝ} (hz : 1 < z)
    (hP0_ge : ∀ p ∈ P0, z ≤ (p : ℝ)) (hP0_ge3 : ∀ p ∈ P0, 3 ≤ p) :
    (1 - etaLoss P0 P) * Bphi P0 - etaLoss P0 P / Real.log z ≤ Brho P := by
  have hBphi := Bphi_lower_bound_of_loss hP hP0_prime hz hP0_ge
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => hP0_prime p (hP hp)
  have hP_ge3 : ∀ p ∈ P, 3 ≤ p := fun p hp => hP0_ge3 p (hP hp)
  have hBrho := Bphi_le_Brho hP_prime hP_ge3
  exact hBphi.trans hBrho
theorem Bphi_eq_openAI_normalizer (P : Finset ℕ) :
    Bphi P = LongGapsBetweenPrimes.normalizer (∏ p ∈ P, p) := by
  dsimp [Bphi, Erdos1059.normalizer, LongGapsBetweenPrimes.normalizer, phiWeight]
  apply Finset.sum_congr rfl
  intro d _
  ring
theorem Bphi_auxiliaryProduct_eq (Z Y : ℕ) :
    Bphi (LongGapsBetweenPrimes.auxiliaryPrimes Z Y) =
      LongGapsBetweenPrimes.normalizer (LongGapsBetweenPrimes.auxiliaryProduct Z Y) := by
  rw [Bphi_eq_openAI_normalizer]
  rfl
theorem Bphi_auxiliaryPrimes_lower_bound {Z Y : ℕ} (hZY : Z ≤ Y) {A : ℝ}
    (hA : 0 < A) (hZA : LongGapsBetweenPrimes.eulerProduct Z 1 ≤ A)
    (hAY : A ≤ Real.log ((Y : ℝ) + 1)) :
    (Real.log (Real.log ((Y : ℝ) + 1)) - Real.log A - 2) / (2 * A) ≤
      Bphi (LongGapsBetweenPrimes.auxiliaryPrimes Z Y) := by
  have h := LongGapsBetweenPrimes.normalizer_lower_bound hZY hA hZA hAY
  rw [← Bphi_auxiliaryProduct_eq] at h
  have h2A : 0 < 2 * A := by positivity
  rw [mul_comm] at h
  exact (div_le_iff₀ h2A).mpr h
theorem Brho_auxiliaryPrimes_subset_lower_bound {Z Y : ℕ} (hZY : Z ≤ Y) {A : ℝ}
    (hA : 0 < A) (hZA : LongGapsBetweenPrimes.eulerProduct Z 1 ≤ A)
    (hAY : A ≤ Real.log ((Y : ℝ) + 1))
    {P : Finset ℕ} (hP : P ⊆ LongGapsBetweenPrimes.auxiliaryPrimes Z Y)
    {z : ℝ} (hz : 1 < z) (hZz : z ≤ (Z + 1 : ℝ)) (hZ3 : 2 ≤ Z)
    (heta_le : etaLoss (LongGapsBetweenPrimes.auxiliaryPrimes Z Y) P ≤ 1) :
    (1 - etaLoss (LongGapsBetweenPrimes.auxiliaryPrimes Z Y) P) *
        ((Real.log (Real.log ((Y : ℝ) + 1)) - Real.log A - 2) / (2 * A)) -
      etaLoss (LongGapsBetweenPrimes.auxiliaryPrimes Z Y) P / Real.log z ≤
      Brho P := by
  let P0 := LongGapsBetweenPrimes.auxiliaryPrimes Z Y
  have hP0_prime : ∀ p ∈ P0, p.Prime := fun p hp =>
    LongGapsBetweenPrimes.auxiliaryPrimes_prime hp
  have hP0_ge : ∀ p ∈ P0, z ≤ (p : ℝ) := by
    intro p hp
    have hp_prop := (LongGapsBetweenPrimes.mem_auxiliaryPrimes.mp hp).2.1
    have hp_ge : Z + 1 ≤ p := hp_prop
    have hp_cast : (Z + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    exact hZz.trans hp_cast
  have hP0_ge3 : ∀ p ∈ P0, 3 ≤ p := by
    intro p hp
    have hp_prop := (LongGapsBetweenPrimes.mem_auxiliaryPrimes.mp hp).2.1
    omega
  have hloss := Brho_lower_bound_of_loss hP hP0_prime hz hP0_ge hP0_ge3
  have hb0 := Bphi_auxiliaryPrimes_lower_bound hZY hA hZA hAY
  have hfactor_nonneg : 0 ≤ 1 - etaLoss P0 P := by linarith
  have hmul_le := mul_le_mul_of_nonneg_left hb0 hfactor_nonneg
  calc
    (1 - etaLoss P0 P) * ((Real.log (Real.log ((Y : ℝ) + 1)) - Real.log A - 2) / (2 * A)) -
        etaLoss P0 P / Real.log z
      ≤ (1 - etaLoss P0 P) * Bphi P0 - etaLoss P0 P / Real.log z := by linarith
    _ ≤ Brho P := hloss
theorem fullPrimes_sdiff_auxiliaryPrimesReal (z y : ℝ) (Δ : ℕ) :
    OmittedPrimes.fullPrimes z y \ OmittedPrimes.auxiliaryPrimesReal z y Δ =
      OmittedPrimes.removedPrimes z y Δ := by
  classical
  rw [OmittedPrimes.auxiliaryPrimesReal, OmittedPrimes.removedPrimes]
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  tauto
theorem etaLoss_fullPrimes_auxiliaryPrimesReal_eq_etaPhi (z y : ℝ) (Δ : ℕ) :
    etaLoss (OmittedPrimes.fullPrimes z y) (OmittedPrimes.auxiliaryPrimesReal z y Δ) =
      OmittedPrimes.etaPhi z y Δ := by
  dsimp [etaLoss, OmittedPrimes.etaPhi]
  rw [fullPrimes_sdiff_auxiliaryPrimesReal]
end
end Erdos1059
end

-- NormalizerParameters
section
open Erdos1059
open Erdos1059.Parameters
open Filter Topology
namespace Erdos1059.NormalizerParameters
noncomputable def bConstant : ℝ := 1 / (3200 * Real.exp 6)
theorem bConstant_pos : 0 < bConstant := by
  dsimp [bConstant]
  positivity
noncomputable def bZero : ℝ := 1 / (800 * Real.exp 6)
theorem bZero_pos : 0 < bZero := by
  dsimp [bZero]
  positivity
lemma bConstant_eq_quarter_bZero : bConstant = (1 / 4 : ℝ) * bZero := by
  dsimp [bConstant, bZero]
  ring
noncomputable def AParam (X : ℝ) : ℝ := Real.exp 6 * (1 + Real.log (z X))
theorem AParam_pos {X : ℝ} (hz : 1 ≤ z X) : 0 < AParam X := by
  dsimp [AParam]
  have hz_log : 0 ≤ Real.log (z X) := Real.log_nonneg hz
  positivity
theorem eulerProduct_floor_z_le_AParam {X : ℝ} (hz : 2 ≤ z X) :
    LongGapsBetweenPrimes.eulerProduct ⌊z X⌋₊ 1 ≤ AParam X := by
  have hz_nonneg : 0 ≤ z X := by linarith
  have hZ_nat : 2 ≤ ⌊z X⌋₊ := Nat.le_floor hz
  have h_prod := LongGapsBetweenPrimes.eulerProduct_one_le hZ_nat
  dsimp [AParam]
  have hZ_le_z : (⌊z X⌋₊ : ℝ) ≤ z X := Nat.floor_le hz_nonneg
  have hZ_pos : 0 < (⌊z X⌋₊ : ℝ) := by
    have : (2 : ℝ) ≤ (⌊z X⌋₊ : ℝ) := by exact_mod_cast hZ_nat
    linarith
  have hlog_le : Real.log (⌊z X⌋₊ : ℝ) ≤ Real.log (z X) := Real.log_le_log hZ_pos hZ_le_z
  have h1 : 1 + Real.log (⌊z X⌋₊ : ℝ) ≤ 1 + Real.log (z X) := by linarith
  have h_exp : 0 ≤ Real.exp 6 := (Real.exp_pos 6).le
  exact h_prod.trans (mul_le_mul_of_nonneg_left h1 h_exp)
theorem eventually_AParam_le_log_floor_y_add_one :
    ∀ᶠ X in atTop, AParam X ≤ Real.log ((⌊y X⌋₊ : ℝ) + 1) := by
  have hdiv7 := (tendsto_div_log_pow_atTop 7).comp tendsto_x_atTop
  have h101exp6 : ∀ᶠ X in atTop, 101 * Real.exp 6 ≤ x X / (Real.log (x X)) ^ 7 :=
    hdiv7.eventually_ge_atTop (101 * Real.exp 6)
  have hlogx_ge1 := tendsto_log_x_atTop.eventually_ge_atTop 1
  filter_upwards [h101exp6, hlogx_ge1, eventually_x_pos] with X hdiv hlogx hx_pos
  dsimp [AParam]
  have hz_eq : Real.log (z X) = 100 * Real.log (x X) := by
    unfold z
    rw [Real.log_pow, Nat.cast_ofNat]
  have hA_le : Real.exp 6 * (1 + Real.log (z X)) ≤
      101 * Real.exp 6 * Real.log (x X) := by
    rw [hz_eq]
    have : 1 + 100 * Real.log (x X) ≤ 101 * Real.log (x X) := by linarith
    have h_exp : 0 ≤ Real.exp 6 := (Real.exp_pos 6).le
    have := mul_le_mul_of_nonneg_left this h_exp
    linarith
  have hlogx_pos : 0 < Real.log (x X) := by linarith
  have hlogx_pow5_pos : 0 < (Real.log (x X)) ^ 5 := pow_pos hlogx_pos 5
  have hlogx_pow7_pos : 0 < (Real.log (x X)) ^ 7 := pow_pos hlogx_pos 7
  have hdiv_mul : 101 * Real.exp 6 * (Real.log (x X)) ^ 7 ≤ x X := by
    rwa [le_div_iff₀ hlogx_pow7_pos] at hdiv
  have hdiv_pow6 : 101 * Real.exp 6 * Real.log (x X) ≤ x X / (Real.log (x X)) ^ 5 := by
    have hpow6_le : 101 * Real.exp 6 * Real.log (x X) * (Real.log (x X)) ^ 5 ≤
        101 * Real.exp 6 * (Real.log (x X)) ^ 7 := by
      have : (Real.log (x X)) ^ 5 ≤ (Real.log (x X)) ^ 6 := by
        have : 1 ≤ Real.log (x X) := hlogx
        nlinarith
      have : Real.log (x X) * (Real.log (x X)) ^ 5 ≤ (Real.log (x X)) ^ 7 := by
        have h_eq : Real.log (x X) * (Real.log (x X)) ^ 5 = (Real.log (x X)) ^ 6 := by ring
        rw [h_eq]
        have : (Real.log (x X)) ^ 6 ≤ (Real.log (x X)) ^ 7 := by
          have : 1 ≤ Real.log (x X) := hlogx
          nlinarith
        exact this
      nlinarith
    have h_le_x : 101 * Real.exp 6 * Real.log (x X) * (Real.log (x X)) ^ 5 ≤ x X :=
      hpow6_le.trans hdiv_mul
    rwa [le_div_iff₀ hlogx_pow5_pos]
  have hlog_y : x X / (Real.log (x X)) ^ 5 = Real.log (y X) := (log_y_eq X).symm
  have hy_pos : 0 < y X := by unfold y; positivity
  have hlt : y X < (⌊y X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (y X)
  have hlog_y_le : Real.log (y X) ≤ Real.log ((⌊y X⌋₊ : ℝ) + 1) :=
    Real.log_le_log hy_pos hlt.le
  calc
    Real.exp 6 * (1 + Real.log (z X)) ≤ 101 * Real.exp 6 * Real.log (x X) := hA_le
    _ ≤ x X / (Real.log (x X)) ^ 5 := hdiv_pow6
    _ = Real.log (y X) := hlog_y
    _ ≤ Real.log ((⌊y X⌋₊ : ℝ) + 1) := hlog_y_le
lemma eventually_six_log_log_add_le_half_log :
    ∀ᶠ X in atTop, 6 * Real.log (Real.log (x X)) + (2 + Real.log (101 * Real.exp 6)) ≤
      (1 / 2 : ℝ) * Real.log (x X) := by
  have h_comp := (tendsto_div_log_pow_atTop 1).comp tendsto_log_x_atTop
  have h24 := h_comp.eventually_ge_atTop 24
  have h_log_log := (Real.tendsto_log_atTop.comp tendsto_log_x_atTop).eventually_ge_atTop
    ((2 + Real.log (101 * Real.exp 6)) / 6)
  have h_logx_pos := tendsto_log_x_atTop.eventually_gt_atTop 1
  filter_upwards [h24, h_log_log, h_logx_pos] with X h24_le h_log_log_le h_logx_gt1
  dsimp only [Function.comp_apply] at h24_le h_log_log_le
  rw [pow_one] at h24_le
  have h_log_log_pos : 0 < Real.log (Real.log (x X)) := Real.log_pos h_logx_gt1
  have h_div : 24 * Real.log (Real.log (x X)) ≤ Real.log (x X) := by
    rwa [le_div_iff₀ h_log_log_pos] at h24_le
  have hC : 2 + Real.log (101 * Real.exp 6) ≤ 6 * Real.log (Real.log (x X)) := by
    linarith [h_log_log_le]
  calc
    6 * Real.log (Real.log (x X)) + (2 + Real.log (101 * Real.exp 6))
      ≤ 6 * Real.log (Real.log (x X)) + 6 * Real.log (Real.log (x X)) := by linarith
    _ = 12 * Real.log (Real.log (x X)) := by ring
    _ = (1 / 2 : ℝ) * (24 * Real.log (Real.log (x X))) := by ring
    _ ≤ (1 / 2 : ℝ) * Real.log (x X) := by linarith
theorem eventually_openAI_lower_bound_ge_bZero :
    ∀ᶠ X in atTop, bZero ≤
      (Real.log (Real.log ((⌊y X⌋₊ : ℝ) + 1)) - Real.log (AParam X) - 2) / (2 * AParam X) := by
  have hlog_y_gt1 : ∀ᶠ X in atTop, 1 < Real.log (y X) :=
    tendsto_log_y_atTop.eventually_gt_atTop 1
  have hlog_x_ge1 := tendsto_log_x_atTop.eventually_ge_atTop 1
  have h_six := eventually_six_log_log_add_le_half_log
  filter_upwards [hlog_y_gt1, hlog_x_ge1, h_six, eventually_x_pos] with X hlogy1 hlogx1 hsix hx_pos
  dsimp [AParam, bZero]
  have hz_eq : Real.log (z X) = 100 * Real.log (x X) := by
    unfold z
    rw [Real.log_pow, Nat.cast_ofNat]
  have hA_pos : 0 < Real.exp 6 * (1 + Real.log (z X)) := by
    rw [hz_eq]
    have : 0 < Real.log (x X) := by linarith
    positivity
  have hlogx_pos : 0 < Real.log (x X) := by linarith
  have hA_le : Real.exp 6 * (1 + Real.log (z X)) ≤ 101 * Real.exp 6 * Real.log (x X) := by
    rw [hz_eq]
    have : 1 + 100 * Real.log (x X) ≤ 101 * Real.log (x X) := by linarith
    have h_exp : 0 ≤ Real.exp 6 := (Real.exp_pos 6).le
    have := mul_le_mul_of_nonneg_left this h_exp
    linarith
  have h2A_le : 2 * (Real.exp 6 * (1 + Real.log (z X))) ≤ 400 * Real.exp 6 * Real.log (x X) := by
    calc
      2 * (Real.exp 6 * (1 + Real.log (z X))) ≤ 2 * (101 * Real.exp 6 * Real.log (x X)) := by linarith [hA_le]
      _ ≤ 400 * Real.exp 6 * Real.log (x X) := by
        have : 0 ≤ Real.log (x X) := by linarith
        nlinarith [Real.exp_pos 6]
  have hy_pos : 0 < y X := by unfold y; positivity
  have hlt : y X < (⌊y X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (y X)
  have hlog_y_le : Real.log (y X) ≤ Real.log ((⌊y X⌋₊ : ℝ) + 1) :=
    Real.log_le_log hy_pos hlt.le
  have hlog_log_y_le : Real.log (Real.log (y X)) ≤ Real.log (Real.log ((⌊y X⌋₊ : ℝ) + 1)) :=
    Real.log_le_log (by linarith) hlog_y_le
  have hlog_y_eq : Real.log (y X) = x X / (Real.log (x X)) ^ 5 := log_y_eq X
  have hlog_log_y_eq : Real.log (Real.log (y X)) = Real.log (x X) - 5 * Real.log (Real.log (x X)) := by
    rw [hlog_y_eq]
    have hpow5_pos : 0 < (Real.log (x X)) ^ 5 := pow_pos hlogx_pos 5
    rw [Real.log_div hx_pos.ne' hpow5_pos.ne']
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [hlog_log_y_eq] at hlog_log_y_le
  have hlog_A_le : Real.log (Real.exp 6 * (1 + Real.log (z X))) ≤
      Real.log (101 * Real.exp 6) + Real.log (Real.log (x X)) := by
    have h_prod_pos : 0 < (101 * Real.exp 6) * Real.log (x X) := by positivity
    have h_le := Real.log_le_log hA_pos hA_le
    have h_split : Real.log (101 * Real.exp 6 * Real.log (x X)) =
        Real.log (101 * Real.exp 6) + Real.log (Real.log (x X)) := by
      rw [Real.log_mul (by positivity) hlogx_pos.ne']
    rwa [h_split] at h_le
  have h_num_ge : (1 / 2 : ℝ) * Real.log (x X) ≤
      Real.log (Real.log ((⌊y X⌋₊ : ℝ) + 1)) - Real.log (Real.exp 6 * (1 + Real.log (z X))) - 2 := by
    linarith
  have h2A_pos : 0 < 2 * (Real.exp 6 * (1 + Real.log (z X))) := by linarith
  have h1 : ((1 / 2 : ℝ) * Real.log (x X)) / (400 * Real.exp 6 * Real.log (x X)) ≤
      ((1 / 2 : ℝ) * Real.log (x X)) / (2 * (Real.exp 6 * (1 + Real.log (z X)))) :=
    div_le_div_of_nonneg_left (by positivity) h2A_pos h2A_le
  have h2 : ((1 / 2 : ℝ) * Real.log (x X)) / (2 * (Real.exp 6 * (1 + Real.log (z X)))) ≤
      (Real.log (Real.log ((⌊y X⌋₊ : ℝ) + 1)) - Real.log (Real.exp 6 * (1 + Real.log (z X))) - 2) /
        (2 * (Real.exp 6 * (1 + Real.log (z X)))) :=
    div_le_div_of_nonneg_right h_num_ge h2A_pos.le
  have h_ratio_le := h1.trans h2
  have h_simp : ((1 / 2 : ℝ) * Real.log (x X)) / (400 * Real.exp 6 * Real.log (x X)) =
      1 / (800 * Real.exp 6) := by
    have hne : Real.log (x X) ≠ 0 := hlogx_pos.ne'
    field_simp
    ring
  rwa [h_simp] at h_ratio_le
theorem eventually_normalizer_lower_bound :
    ∀ᶠ X in atTop, ∀ (k : ℕ) (h : Fin k → ℕ),
      (∀ i, 1 ≤ h i) → Function.Injective h → (∀ i, (h i : ℝ) ≤ X) →
      ((k : ℝ) ≤ Real.log X) →
      bConstant ≤ Brho (OmittedPrimes.auxiliaryPrimesReal (z X) (y X) (AuxiliaryPrimes.Delta h)) := by
  have h_b0 := eventually_openAI_lower_bound_ge_bZero
  have h_A_le := eventually_AParam_le_log_floor_y_add_one
  have hz_ge4 : ∀ᶠ X in atTop, 4 ≤ z X := tendsto_z_atTop.eventually_ge_atTop 4
  have hlogz_ge1 : ∀ᶠ X in atTop, 1 ≤ Real.log (z X) := by
    have := (Real.tendsto_log_atTop.comp tendsto_z_atTop).eventually_ge_atTop 1
    exact this
  have hx_ge2 : ∀ᶠ X in atTop, 2 ≤ Real.log X := tendsto_x_atTop.eventually_ge_atTop 2
  have hx_ge_eps : ∀ᶠ X in atTop, 4 / bConstant ≤ Real.log X :=
    tendsto_x_atTop.eventually_ge_atTop (4 / bConstant)
  have hz_pow : ∀ᶠ X in atTop, (Real.log X) ^ (100 : ℕ) ≤ z X := by
    filter_upwards with X
    unfold z x
    rfl
  have hy_nonneg : ∀ᶠ X in atTop, 0 ≤ y X := by
    filter_upwards with X; unfold y; positivity
  have hzy : ∀ᶠ X in atTop, z X ≤ y X := by
    filter_upwards [eventually_z_lt_y] with X h; exact h.le
  have hX1 : ∀ᶠ X in atTop, (1 : ℝ) ≤ X := eventually_ge_atTop (1 : ℝ)
  filter_upwards [h_b0, h_A_le, hz_ge4, hlogz_ge1, hx_ge2, hx_ge_eps, hz_pow, hy_nonneg, hzy, hX1]
    with X hb0 hAle hz4 hlogz1 hlogX2 hlogXeps hzpow hy0 hzy_le hX_ge1
  intro k h h_ge hinj h_le hk
  let Z := ⌊z X⌋₊
  let Y := ⌊y X⌋₊
  let Δ := AuxiliaryPrimes.Delta h
  let P := OmittedPrimes.auxiliaryPrimesReal (z X) (y X) Δ
  let P0 := LongGapsBetweenPrimes.auxiliaryPrimes Z Y
  have hZY : Z ≤ Y := Nat.floor_le_floor hzy_le
  have hA_pos : 0 < AParam X := AParam_pos (by linarith)
  have hZA : LongGapsBetweenPrimes.eulerProduct Z 1 ≤ AParam X :=
    eulerProduct_floor_z_le_AParam (by linarith)
  have hAY : AParam X ≤ Real.log ((Y : ℝ) + 1) := hAle
  have hz_gt1 : 1 < z X := by linarith
  have hZz : z X ≤ (Z + 1 : ℝ) := (Nat.lt_floor_add_one (z X)).le
  have hZ3 : 2 ≤ Z := Nat.le_floor (by linarith : (2 : ℝ) ≤ z X)
  have hP_sub : P ⊆ P0 := by
    intro q hq
    rw [OmittedPrimes.mem_auxiliaryPrimesReal_iff hy0] at hq
    rw [LongGapsBetweenPrimes.mem_auxiliaryPrimes]
    refine ⟨hq.1, ?_, Nat.le_floor hq.2.2.1⟩
    have hZ : (Z : ℝ) ≤ z X := Nat.floor_le (by linarith)
    have hZq : (Z : ℝ) < (q : ℝ) := hZ.trans_lt hq.2.1
    exact_mod_cast hZq
  have hk_card : (Fintype.card (Fin k) : ℝ) ≤ Real.log X := by simpa using hk
  have heta_bound := OmittedPrimes.etaPhi_uniform_bound h X (z X) (y X)
    (by linarith) hy0 hX_ge1 h_ge hinj h_le (by linarith) hk_card
  have heta_eps := OmittedPrimes.eventual_bound_le_eps hlogX2 bConstant_pos hlogXeps hzpow
  have heta_le_eps : OmittedPrimes.etaPhi (z X) (y X) Δ ≤ bConstant :=
    heta_bound.trans heta_eps
  have hbConst_le_quarter : bConstant ≤ 1 / 4 := by
    dsimp [bConstant]
    have : (4 : ℝ) ≤ 3200 * Real.exp 6 := by
      have : 1 ≤ Real.exp 6 := (Real.one_le_exp_iff).mpr (by norm_num)
      nlinarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have heta_le_one : OmittedPrimes.etaPhi (z X) (y X) Δ ≤ 1 :=
    heta_le_eps.trans (by linarith)
  have hfull_eq : OmittedPrimes.fullPrimes (z X) (y X) = P0 := by
    ext q
    rw [OmittedPrimes.mem_fullPrimes_iff hy0]
    rw [LongGapsBetweenPrimes.mem_auxiliaryPrimes]
    constructor
    · rintro ⟨hq_prime, hzq, hqy⟩
      refine ⟨hq_prime, ?_, Nat.le_floor hqy⟩
      have hZ : (Z : ℝ) ≤ z X := Nat.floor_le (by linarith)
      have hZq : (Z : ℝ) < (q : ℝ) := hZ.trans_lt hzq
      exact_mod_cast hZq
    · rintro ⟨hq_prime, hZq, hqY⟩
      refine ⟨hq_prime, ?_, ?_⟩
      · have hZ1 : Z + 1 ≤ q := hZq
        have hz_lt : z X < (Z : ℝ) + 1 := Nat.lt_floor_add_one (z X)
        have hq_ge : (Z : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hZ1
        exact hz_lt.trans_le hq_ge
      · calc
          (q : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
          _ ≤ y X := Nat.floor_le hy0
  have hetaLoss_eq : etaLoss P0 P = OmittedPrimes.etaPhi (z X) (y X) Δ := by
    rw [← hfull_eq]
    exact etaLoss_fullPrimes_auxiliaryPrimesReal_eq_etaPhi (z X) (y X) Δ
  have hetaLoss_le_one : etaLoss P0 P ≤ 1 := by
    rwa [hetaLoss_eq]
  have h_openAI_bound := Brho_auxiliaryPrimes_subset_lower_bound
    hZY hA_pos hZA hAY hP_sub hz_gt1 hZz hZ3 hetaLoss_le_one
  rw [hetaLoss_eq] at h_openAI_bound
  have h_diff_ge : bConstant ≤
      (1 - OmittedPrimes.etaPhi (z X) (y X) Δ) *
          ((Real.log (Real.log ((Y : ℝ) + 1)) - Real.log (AParam X) - 2) / (2 * AParam X)) -
        OmittedPrimes.etaPhi (z X) (y X) Δ / Real.log (z X) := by
    have h1 : (1 - bConstant) * bZero - bConstant ≤
        (1 - OmittedPrimes.etaPhi (z X) (y X) Δ) *
            ((Real.log (Real.log ((Y : ℝ) + 1)) - Real.log (AParam X) - 2) / (2 * AParam X)) -
          OmittedPrimes.etaPhi (z X) (y X) Δ / Real.log (z X) := by
      have h_factor : 1 - bConstant ≤ 1 - OmittedPrimes.etaPhi (z X) (y X) Δ := by linarith
      have h_term1 : (1 - bConstant) * bZero ≤
          (1 - OmittedPrimes.etaPhi (z X) (y X) Δ) *
            ((Real.log (Real.log ((Y : ℝ) + 1)) - Real.log (AParam X) - 2) / (2 * AParam X)) := by
        have hb0_pos : 0 ≤ bZero := bZero_pos.le
        have h_pos_factor : 0 ≤ 1 - bConstant := by linarith
        nlinarith
      have h_term2 : OmittedPrimes.etaPhi (z X) (y X) Δ / Real.log (z X) ≤ bConstant := by
        calc
          OmittedPrimes.etaPhi (z X) (y X) Δ / Real.log (z X)
            ≤ bConstant / Real.log (z X) := div_le_div_of_nonneg_right heta_le_eps (by linarith)
          _ ≤ bConstant / 1 := div_le_div_of_nonneg_left bConstant_pos.le (by linarith) hlogz1
          _ = bConstant := div_one _
      linarith
    have h2 : bConstant ≤ (1 - bConstant) * bZero - bConstant := by
      rw [bConstant_eq_quarter_bZero]
      have h_alg : (1 - (1 / 4 : ℝ) * bZero) * bZero - (1 / 4 : ℝ) * bZero =
          (3 / 4 : ℝ) * bZero - (1 / 4 : ℝ) * (bZero ^ 2) := by ring
      rw [h_alg]
      have hb0_le_one : bZero ≤ 1 := by
        dsimp [bZero]
        have h_den : (1 : ℝ) ≤ 800 * Real.exp 6 := by
          have : 1 ≤ Real.exp 6 := Real.one_le_exp_iff.mpr (by norm_num)
          nlinarith
        rw [div_le_one (by positivity)]
        exact h_den
      have h_sq : (1 / 4 : ℝ) * (bZero ^ 2) ≤ (1 / 4 : ℝ) * bZero := by
        have : bZero ^ 2 ≤ bZero := by
          nlinarith [bZero_pos]
        linarith
      linarith [bZero_pos]
    exact h2.trans h1
  exact h_diff_ge.trans h_openAI_bound
end Erdos1059.NormalizerParameters
end

-- MertensSource
section
namespace Complex
open Set MeasureTheory
theorem hasDerivAt_Gamma {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Gamma (∫ t : ℝ in Ioi 0, t ^ (s - 1) * (Real.log t * Real.exp (-t))) s := by
  have : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  apply (hasDerivAt_GammaIntegral (by simpa using hs)).congr_of_eventuallyEq
  filter_upwards [this.mem_nhds hs] with a using Gamma_eq_integral
end Complex
namespace Nat.Primes
open Set
theorem tsum_eq_tsum_ite_bridge {α : Type*} [AddCommGroup α] [UniformSpace α]
    [IsUniformAddGroup α] [CompleteSpace α] [T0Space α] (f : Nat.Primes → α) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if hn : Nat.Prime n then f (⟨n, hn⟩ : Nat.Primes) else 0 := by
  convert tsum_subtype {n | Nat.Prime n}
    (fun n => if hn : Nat.Prime n then f (⟨n, hn⟩ : Nat.Primes) else 0) using 1
  · exact tsum_congr fun p => by obtain ⟨n, hn⟩ := p; simp [hn]
  · exact tsum_congr fun n => by by_cases h : Nat.Prime n <;> simp [Set.indicator, h]
end Nat.Primes
section LogGamma
open Set MeasureTheory Real
theorem integrableOn_log_log_mul_rpow {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t ↦ log (log t) * t ^ (-s)) (Ioi 1) := by
  have hcomp := MeasureTheory.integrableOn_comp_exp_Ioi (E := ℝ)
    (fun t ↦ log (log t) * t ^ (-s)) 0
  simp only [smul_eq_mul] at hcomp
  rw [← exp_zero, ← hcomp]
  apply Integrable.mono' (g := fun x ↦ (2 * x ^ (- (1 : ℝ) / 2) + x) * exp (-(s - 1) * x))
  · simp only [add_mul, mul_assoc]
    refine (Integrable.const_mul ?_ _).add ?_
    · simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : -1 < (-1 : ℝ) / 2) one_pos (by linarith : 0 < s - 1)
    simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by norm_num : -1 < (1 : ℝ)) one_pos (by linarith : 0 < s - 1)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [mem_Ioi] at hx
  simp only [log_exp, norm_mul, norm_eq_abs, abs_exp, neg_sub, ← exp_mul]
  rw [mul_comm, mul_assoc, ← exp_add]
  gcongr
  · rw [abs_le]; constructor
    · grw [neg_le, ← log_inv, log_le_rpow_div (by positivity) (by positivity : 0 < (1 : ℝ) / 2)]
      simp [← rpow_neg_eq_inv_rpow]; ring_nf; linarith
    grw [log_le_self hx.le, le_add_iff_nonneg_left]
    positivity
  grind
end LogGamma
section EulerMascheroni
open Set MeasureTheory Real Filter
theorem deriv_Gamma_one_eq_integral_log : deriv Real.Gamma 1 = ∫ t in Ioi 0, log t * exp (-t) := by
  have h : HasDerivAt (fun x : ℝ => (Complex.Gamma (x : ℂ)).re)
      ((∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))).re) 1 :=
    (Complex.hasDerivAt_Gamma (by norm_num : 0 < (1 : ℂ).re)).real_of_complex
  rw [show Real.Gamma = fun x : ℝ => (Complex.Gamma (x : ℂ)).re from
    funext fun x => by simp [Complex.Gamma_ofReal], h.deriv]
  simp [Complex.cpow_zero]
  norm_cast
theorem deriv_Gamma_one_eq_integral_log_log {s : ℝ} (hs : 1 < s) :
    deriv Real.Gamma 1 = (s - 1) * (∫ t in Ioi 1, log (log t) * t ^ (-s)) + log (s - 1) := by
  have hmul := MeasureTheory.integral_comp_mul_left_Ioi' (E := ℝ)
    (fun t ↦ Real.log t * Real.exp (-t)) (0 : ℝ) (show (0 : ℝ) < s - 1 by linarith)
  simp only [smul_eq_mul] at hmul
  rw [deriv_Gamma_one_eq_integral_log, ← mul_zero (s - 1), ← hmul, ← Real.log_one]
  have hlog := MeasureTheory.integral_comp_log_Ioi (E := ℝ)
    (fun x ↦ Real.log ((s - 1) * x) * Real.exp (-((s - 1) * x))) zero_lt_one
  simp only [smul_eq_mul] at hlog
  rw [← hlog]
  have hs' : s - 1 ≠ 0 := by linarith
  calc
    _ = (s - 1) * ∫ (t : ℝ) in Ioi 1, (log (log t) + log (s - 1)) * t ^ (-s) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
      simp only [mem_Ioi] at hx
      have h2 : log ((s - 1) * log x) = log (s - 1) + log (log x) := by
        rw [log_mul hs' (by linarith [log_pos hx] : log x ≠ 0)]
      calc
        _ = log ((s - 1) * log x) * (x⁻¹ * rexp (-((s - 1) * log x))) := by ring
        _ = log ((s - 1) * log x) * x ^ (-s) := by
          rw [show rexp (-((s - 1) * log x)) = x ^ (-(s - 1)) by
                rw [rpow_def_of_pos (by linarith)]; ring_nf,
              show x⁻¹ = x ^ (-1 : ℝ) by rw [rpow_neg_one], ← rpow_add (by linarith)]
          ring_nf
        _ = (log (log x) + log (s - 1)) * x ^ (-s) := by rw [h2, add_comm]
    _ = (s - 1) * ((∫ t in Ioi 1, log (log t) * t ^ (-s)) + log (s - 1) * (s - 1)⁻¹) := by
      congr
      simp_rw [add_mul]
      convert integral_add (integrableOn_log_log_mul_rpow hs) (.const_mul ?_ _)
      · rw [integral_const_mul]; congr; symm
        convert! integral_Ioi_rpow_of_lt (a := -s) (c := 1) (by linarith) zero_lt_one using 1
        simp; grind
      exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    _ = _ := by field_simp
theorem eulerMascheroniConstant_eq_neg_integral_log_log {s : ℝ} (hs : 1 < s) :
    eulerMascheroniConstant = -((s - 1) * (∫ t in Ioi 1, log (log t) * t ^ (-s)) + log (s - 1)) := by
  rw [eulerMascheroniConstant_eq_neg_deriv, deriv_Gamma_one_eq_integral_log_log hs]
end EulerMascheroni
namespace Mertens
open Nat hiding log log_pos
open Finset Filter Real Chebyshev intervalIntegral Asymptotics MeasureTheory Topology
open ArithmeticFunction hiding log
open scoped Nat.Prime
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have (n : ℕ) : log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← floor_div_natCast]
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x - x + log x + 1
    := by
  have h1 := floor_le (by linarith : 0 ≤ x)
  have h2 : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≤ (∫ t in (1:ℕ)..⌊x⌋₊, log t) + log x := by
      rw [← Icc_add_one_left_eq_Ioc, ← sum_Ico_add_eq_sum_Icc (by simpa)]
      gcongr
      exact (strictMonoOn_log.monotoneOn.mono (by grind)).sum_le_integral_Ico h2
    _ ≤ (∫ t in 1..x, log t) + log x := by
      norm_cast; gcongr
      apply integral_mono_interval (by rfl) (mod_cast h2) h1 _ intervalIntegrable_log'
      exact ae_restrict_of_forall_mem (by measurability) (fun _ _ ↦ (log_pos (by grind)).le)
    _ = _ := by simp; ring
theorem sum_log_le' {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x := by
  linarith [sum_log_le hx, log_le_sub_one_of_pos (by linarith)]
theorem le_sum_log {x : ℝ} (hx : 1 ≤ x) :
    x * log x - x - log x + 1 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n := by
  have : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
      rw [← Icc_add_one_left_eq_Ioc, zero_add, ← add_sum_Ioc_eq_sum_Icc this, cast_one,
      log_one, ← Ico_add_one_add_one_eq_Ioc, zero_add, ← sum_Ico_add']
      exact_mod_cast ((strictMonoOn_log.mono (by grind)).monotoneOn.integral_le_sum_Ico this).ge
    _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
      nth_rw 3 [integral_symm]
      rw [sub_neg_eq_add, integral_add_adjacent_intervals] <;> simp
    _ ≥ (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log x := by
      gcongr
      apply integral_mono_on (floor_le (by linarith)) (by simp) (by simp)
      intro _ _; rify at this; gcongr <;> grind
    _ ≥ _ := by
      have : 0 ≤ log x := log_nonneg hx
      have : x - ⌊x⌋₊ ≤ 1 := by linarith [lt_floor_add_one x]
      grw [integral_log, log_one, intervalIntegral.integral_const, smul_eq_mul, this]
      linarith
theorem le_sum_log' {x : ℝ} (hx : 1 ≤ x) : x * log x - 2 * x ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n := by
  linarith [le_sum_log hx, log_le_self (by linarith)]
lemma inv_div_log_sq_nonneg {x t : ℝ} (ht : t ∈ Set.Ioi x) (hx : 1 < x)
    : 0 ≤ t⁻¹ / (log t)^2 := by
  have : 0 < t := by grind
  positivity
lemma integrable_const_div_mul_log_sq {x : ℝ} (C : ℝ) (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ (t⁻¹ / (log t)^2) * C) (.Ioi x) volume :=
  (integrableOn_inv_div_log_sq_Ioi (by linarith)).mul_const _
lemma integ_div_mul_log_sq {x : ℝ} (C : ℝ) (hx : 2 ≤ x) :
    ∫ (t : ℝ) in .Ioi x, (t⁻¹ / (log t)^2) * C = C / log x := by
  rw [MeasureTheory.integral_mul_const, integral_inv_div_log_sq_Ioi (by linarith)]
  field
class Weight where
  toFun : ℕ → ℝ
  map_zero' : toFun 0 = 0
  map_one' : toFun 1 = 0
  lowerBound : ℝ
  upperBound : ℝ
  le_first' : ∀ x ≥ 1, lowerBound ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, toFun n - log x
  first_le' : ∀ x ≥ 1, ∑ n ∈ Ioc 0 ⌊x⌋₊, toFun n - log x ≤ upperBound
  C₀ : ℝ
  toFun_bound (n : ℕ) : |toFun n| ≤ C₀ * log n / n
namespace Weight
noncomputable instance instCoefn : CoeFun Weight (fun _ ↦ ℕ → ℝ) where
  coe f := f.toFun
open intervalIntegral
variable [f : Weight] (x : ℝ) (N : ℕ)
@[simp]
lemma map_zero : f 0 = 0 := f.map_zero'
@[simp]
theorem map_one : f 1 = 0 := f.map_one'
noncomputable def E₁ := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - log x
lemma sum_eq : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n = log x + E₁ x := by grind [E₁]
lemma sum_eq' : ∑ n ∈ Icc 0 ⌊x⌋₊, f n = log x + E₁ x := by
  simpa [← add_sum_Ioc_eq_sum_Icc] using sum_eq x
lemma le_first {t : ℝ} (ht : t ≥ 1) : lowerBound ≤ E₁ t := le_first' t ht
lemma first_le {t : ℝ} (ht : t ≥ 1) : E₁ t ≤ upperBound := first_le' t ht
lemma apply_bound (n : ℕ) : |f n| ≤ C₀ * log n / n := f.toFun_bound n
lemma hi_nonneg : 0 ≤ upperBound := by
  simpa [(by rfl : Icc 0 1 = {0, 1})] using first_le' 1 (by rfl)
lemma lo_nonpos : lowerBound ≤ 0 := by
  simpa [(by rfl : Icc 0 1 = {0, 1})] using le_first' 1 (by rfl)
lemma C₀_nonneg : 0 ≤ C₀ := by
  refine le_of_mul_le_mul_of_pos_right ?_ (by positivity : 0 < log (2 : ℕ) / (2 : ℕ))
  grw [← mul_div_assoc C₀, ← apply_bound 2]
  simp
noncomputable def C₁ := max (-lowerBound) upperBound
noncomputable def C₂ := upperBound - lowerBound
lemma C₂_nonneg : 0 ≤ C₂ := by grind [C₂, hi_nonneg, lo_nonpos]
theorem E₁_bound {x : ℝ} (hx : 1 ≤ x) : |E₁ x| ≤ C₁ := by
  grw [abs_le, ← le_first hx, first_le hx]; grind [C₁]
noncomputable def M := (∫ t in .Ioi 2, (t⁻¹ / (log t)^2) * E₁ t) + 1 - log (log 2)
noncomputable def E₂ := ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n - log (log x) - M
lemma sum_div_log_eq' : ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n = log (log x) + M + E₂ x := by
  grind [E₂]
lemma sum_div_log_eq : ∑ n ∈ Ioc 0 ⌊x⌋₊, (log n)⁻¹ * f n = log (log x) + M + E₂ x := by
  simpa [← add_sum_Ioc_eq_sum_Icc, map_zero] using sum_div_log_eq' x
lemma integrable_mul_E₁ {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ (t⁻¹ / (log t)^2) * E₁ t) (.Ioi x) volume := by
  apply Integrable.mono (integrable_const_div_mul_log_sq C₁ hx)
  · exact Measurable.aestronglyMeasurable (by unfold E₁; fun_prop)
  filter_upwards [ae_restrict_mem (by measurability)] with t ht
  simp only [Set.mem_Ioi, norm_mul, norm_eq_abs] at ht ⊢
  have : 0 < log t := log_pos (by linarith)
  grw [f.E₁_bound (by linarith), le_abs_self f.C₁]
theorem E₂_eq {x : ℝ} (hx : 2 ≤ x) :
    E₂ x = (log x)⁻¹ * E₁ x - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * E₁ t := by
  have hcont : ContinuousOn (fun t ↦  -t⁻¹ / log t ^ 2) (.Icc 2 x) := by
    fun_prop (disch := grind [log_ne_zero])
  have : 0 < log x := log_pos (by linarith)
  suffices ∫ t in 2..x, (t⁻¹ / (log t)^2) * E₁ t = ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n -
    (log x)⁻¹ * (∑ n ∈ Icc 0 ⌊x⌋₊, f n) - log (log x) + log (log 2) by
    have := integral_interval_add_Ioi (integrable_mul_E₁ (by rfl)) (integrable_mul_E₁ hx)
    have : (log x)⁻¹ * E₁ x = (log x)⁻¹ * (∑ n ∈ Icc 0 ⌊x⌋₊, f n) - 1 := by
      rw [sum_eq']; field_simp; abel
    unfold E₂ M; linarith
  have : ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * ∑ n ∈ Icc 0 ⌊t⌋₊, f n =
      (∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * log t)
      + ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * E₁ t := by
    simp only [sum_eq', mul_add]
    apply intervalIntegral.integral_add
    <;> rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    · apply (ContinuousOn.integrableOn_Icc _).mono_set Set.Ioc_subset_Icc_self
      fun_prop (disch := grind [log_ne_zero])
    · apply Integrable.mono (g := fun t ↦ t⁻¹ / (log 2 ^ 2) * C₁)
      · apply (ContinuousOn.integrableOn_Icc _).mono_set Set.Ioc_subset_Icc_self
        fun_prop (disch := grind)
      · exact Measurable.aestronglyMeasurable (by unfold E₁; fun_prop)
      · filter_upwards [ae_restrict_mem (by measurability)] with t ht
        simp only [norm_mul, norm_eq_abs, Set.mem_Ioc] at ht ⊢
        grw [f.E₁_bound (by linarith), le_abs_self f.C₁]
        have : 0 < t := by linarith
        gcongr; order
  have : ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * log t = log (log x) - log (log 2) := by
    rw [← integral_inv_div_log (by norm_num) (by linarith)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by grind [Set.uIcc_of_le, log_pos]
  rw [sum_mul_eq_sub_integral_mul₁ _ map_zero map_one x (f := fun t ↦ (log t)⁻¹)]
  · suffices ∫ t in .Ioc 2 x, deriv (fun t ↦ (log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k =
        - ∫ t in 2..x, (t⁻¹ / (log t)^2) * ∑ n ∈ Icc 0 ⌊t⌋₊, f n by linarith
    rw [← intervalIntegral.integral_neg, integral_of_le hx]
    exact setIntegral_congr_fun (by measurability) (fun _ _ ↦ by simp [field])
  · intro t _
    have : log t ≠ 0 := log_ne_zero.mpr (by grind)
    fun_prop (disch := grind)
  · exact ContinuousOn.integrableOn_Icc (by simpa using hcont)
theorem E₂_bound {x : ℝ} (hx : 2 ≤ x) : |f.E₂ x| ≤ C₂ / log x := by
  have hx' : 1 < x := by linarith
  have := log_pos hx'
  have := f.integrable_mul_E₁ hx
  have : NullMeasurableSet (.Ioi x) volume := by measurability
  rw [f.E₂_eq hx, abs_le, C₂]
  constructor
  · calc
      _ ≥ (log x)⁻¹ * lowerBound - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * upperBound := by
        gcongr with t ht
        exacts [le_first hx'.le, integrable_const_div_mul_log_sq _ hx,
          inv_div_log_sq_nonneg ht hx', first_le (by grind)]
      _ = _ := by rw [integ_div_mul_log_sq _ hx]; simp [field]
  · calc
      _ ≤ (log x)⁻¹ * upperBound - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * lowerBound := by
        gcongr with t ht
        exacts [first_le hx'.le, integrable_const_div_mul_log_sq _ hx,
          inv_div_log_sq_nonneg ht hx', le_first (by grind)]
      _ = _ := by rw [integ_div_mul_log_sq _ hx]; simp [field]
theorem E₂_bound_weak {x : ℝ} (hx : 1 ≤ x) :
   |f.E₂ x| ≤ |log (log x)| + |M| + C₂ / log 2 := by
  have := C₂_nonneg
  rcases le_or_gt 2 x with hx' | hx'
  · grw [E₂_bound hx', hx', le_add_iff_nonneg_left]
    positivity
  unfold E₂
  grw [abs_sub, abs_sub, sum_eq_zero, abs_zero, zero_add, le_add_iff_nonneg_right]
  · exact div_nonneg C₂_nonneg (log_nonneg (by grind))
  intro n hn
  grw [mem_Icc, le_floor_iff (by linarith), hx'] at hn
  have : n = 0 ∨ n = 1 := by norm_cast at hn; omega
  rcases this with rfl | rfl <;> simp
theorem sum_div_log_sub_sub_bound {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, (log n)⁻¹ * f n - log (log x) - M| ≤ C₂ / log x := by
  grw [← E₂_bound hx, sum_div_log_eq x]; ring_nf; simp
open ENNReal hiding log
theorem sum_div_log_mul_pow_eq {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (log n)⁻¹ * f n * n ^ (1 - s) = - log (s - 1) - eulerMascheroniConstant + M
    + ∫ x in .Ioi 1, (E₂ (x ^ (s - 1)⁻¹)) * x ^ (-2 : ℝ) := calc
  _ = ∑' n : ℕ, ∫ x in .Ioi 1, (log n)⁻¹ * f n * (Set.Ioi (n : ℝ)).indicator
      (fun x ↦ ((s - 1) * x ^ (-s))) x := by
    congr! with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have : max 1  (n : ℝ) = n := mod_cast (by omega)
    simp only [MeasureTheory.integral_const_mul, measurableSet_Ioi, setIntegral_indicator,
      Set.Ioi_inter_Ioi, this, mul_eq_mul_left_iff, _root_.mul_eq_zero, inv_eq_zero, log_eq_zero,
      cast_eq_zero, cast_eq_one]
    rw [integral_Ioi_rpow_of_lt] <;> grind
  _ = ∫ x in .Ioi 1, ∑' n : ℕ, (log n)⁻¹ * f n * (Set.Ioi (n : ℝ)).indicator
      (fun x ↦ ((s - 1) * x ^ (-s))) x := by
    rw [integral_tsum]
    · exact fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop (disch := measurability))
    · simp_rw [enorm_mul, ne_eq, ←lt_top_iff_ne_top, enorm_indicator_eq_indicator_enorm]
      calc
        _ = ∑' (i : ℕ), .ofReal (|(log i)⁻¹| * |toFun i| * (i : ℝ)^(1 - s)) := by
          congr! with n
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          have : max (n : ℝ) 1 = n := mod_cast (by omega)
          rw [lintegral_const_mul' _ _ (by finiteness), setLIntegral_indicator measurableSet_Ioi,
            Set.Ioi_inter_Ioi, this, ← ofReal_integral_norm_eq_lintegral_enorm]
          · simp only [enorm_eq_ofReal_abs, abs_inv, norm_mul, norm_eq_abs,
            MeasureTheory.integral_const_mul]
            rw [setIntegral_congr_fun (g := (· ^ (- s))) (by measurability),
              integral_Ioi_rpow_of_lt (by linarith) (by positivity)]
            · rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
                abs_of_nonneg (by linarith : 0 ≤ s - 1)]
              grind
            · intro x _
              have : 0 ≤ x := by grind
              exact abs_of_nonneg (by positivity)
          · apply Integrable.const_mul (integrableOn_Ioi_rpow_of_lt ..) <;> grind
        _ ≤ ∑' (i : ℕ), ENNReal.ofReal (C₀ * (i:ℝ)^(-s)) := by
          refine ENNReal.tsum_le_tsum fun n ↦ ofReal_le_ofReal ?_
          rcases eq_or_ne n 0 with rfl | _
          · simp [zero_rpow (by grind : -s ≠ 0)]
          rcases eq_or_ne n 1 with rfl | _
          · simp [C₀_nonneg]
          have : 0 < log n := log_pos (mod_cast (by omega))
          grw [apply_bound n, abs_of_nonneg (by positivity)]
          field_simp
          rw [mul_assoc, ← rpow_one_add' (by positivity) (by linarith)]
          grind
        _ < ⊤ := by
          simp_rw [ofReal_mul C₀_nonneg, ENNReal.tsum_mul_left]
          suffices ∑' (i : ℕ), ENNReal.ofReal (i ^ (-s)) < ⊤ by finiteness
          exact (summable_nat_rpow.mpr (by linarith)).tsum_ofReal_lt_top
  _ = ∫ x in .Ioi 1, (∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n) * ((s - 1) * x ^ (-s)) := by
    apply setIntegral_congr_ae (by measurability)
    have : ∀ᵐ (x : ℝ), ∀ n : ℕ, x ≠ n :=
      eventually_countable_forall.mpr fun n ↦ Measure.ae_ne volume (n : ℝ)
    filter_upwards [this] with x hx
    intro hx'
    calc
      _ = ∑' (n : ℕ), Set.indicator (Icc 0 ⌊x⌋₊)
          (fun (n : ℕ) ↦ (log n)⁻¹ * toFun n * (s - 1) * x ^ (-s)) n := by
        congr! with n
        have : 0 ≤ x := by grind
        specialize hx n
        simp only [Set.indicator, coe_Icc, Set.mem_Icc, le_floor_iff this]
        split_ifs <;> grind
      _ = _ := by
        rw [← sum_eq_tsum_indicator, ← sum_mul, ← sum_mul]
        ring
  _ = (s - 1) * ∫ x in .Ioi 1, log (log x) * x ^ (-s) + M * x ^ (-s) + E₂ x * x ^ (-s) := by
    simp_rw [sum_div_log_eq', add_mul, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun (by measurability) (by intro; grind)
  _ = _ := by
    have h1 := integrableOn_log_log_mul_rpow hs
    have h2 (C : ℝ) : IntegrableOn (C * · ^ (-s)) (.Ioi 1) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)) C
    have h3 : IntegrableOn (fun x ↦ E₂ x * x ^ (-s)) (.Ioi 1) := by
      refine Integrable.mono'
        (g := fun x ↦ |log (log x) * x ^ (-s)| + (|M| + C₂ / log 2) * x ^ (-s))
        (h1.abs.add (h2 _)) (Measurable.aestronglyMeasurable (by unfold E₂; fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx ↦ ?_))
      have : 0 < x := by grind
      have : 0 ≤ x ^ (-s) := by positivity
      grw [norm_mul, abs_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg this, E₂_bound_weak]
      <;> grind
    have hrpow {g : ℝ → ℝ} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
        ∫ x in Set.Ioi (c ^ p⁻¹), (p * x ^ (p - 1)) * g (x ^ p) = ∫ y in Set.Ioi c, g y := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_comp_rpow_Ioi_of_pos' (E := ℝ) hp hc
    rw [MeasureTheory.integral_add, MeasureTheory.integral_add, mul_add, mul_add,
        eulerMascheroniConstant_eq_neg_integral_log_log hs, MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
    · nth_rw 4 [← hrpow (by linarith : 0 < s - 1) (by norm_num)]
      simp only [Real.one_rpow, neg_add_rev, sub_add_cancel_left, neg_neg]
      congr
      · grind
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun (by measurability) (fun x hx ↦ ?_)
      have : 0 < x := by grind
      rw [← rpow_mul this.le, ← rpow_mul this.le, mul_inv_cancel₀ (by linarith), Real.rpow_one]
      calc
        _ = (s - 1) * (E₂ x * (x ^ (s - 1 - 1) * x ^ ((s - 1) * -2))) := by
          rw [← rpow_add this]; ring_nf
        _ = _ := by ring
    exacts [h1, h2 M, h1.add (h2 M), h3]
theorem sum_div_log_mul_pow_add_tendsto :
    Tendsto (fun s ↦ ∑' n : ℕ, (log n)⁻¹ * f n * n ^ (1 - s) + log (s - 1)) (𝓝[>] 1)
    (𝓝 (M - eulerMascheroniConstant)) := by
  have := C₂_nonneg
  suffices Tendsto (fun (s : ℝ) ↦ ∫ x in .Ioi 1, (E₂ (x ^ (s - 1)⁻¹)) * x ^ (-2 : ℝ)) (𝓝[>] 1)
      (𝓝 0) by
    rw [← tendsto_sub_nhds_zero_iff]
    apply this.congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [sum_div_log_mul_pow_eq hs]
    ring
  refine squeeze_zero_norm (fun _ ↦ norm_integral_le_lintegral_norm _) ?_
  apply (tendsto_toReal zero_ne_top).comp
  convert tendsto_lintegral_filter_of_dominated_convergence (l := 𝓝[>] (1 : ℝ)) (f := 0)
    (fun x ↦ ENNReal.ofReal ((|log (log x)| + |M| + C₂ / log 2) * x ^ (-2 : ℝ)))
    ?_ ?_ ?_ ?_
  · simp
  · unfold E₂; filter_upwards with _; fun_prop
  · filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds] with s hs hs'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    gcongr
    rw [Set.mem_Ioi] at hs hx
    have : 0 < s - 1 := by linarith
    grw [norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ (-2 : ℝ))]
    gcongr
    rcases le_or_gt 2 (x ^ (s - 1)⁻¹) with h | h
    · grw [E₂_bound h, ← h, le_add_iff_nonneg_left]
      positivity
    · have hx' : x ≤ x ^ (s - 1)⁻¹ := self_le_rpow_of_one_le hx.le (by field_simp; linarith)
      have : 1 ≤ x ^ (s - 1)⁻¹ := by linarith
      grw [E₂_bound_weak this]
      gcongr 2
      grw [← neg_le_abs, abs_of_nonpos, neg_le_neg_iff]
      · exact log_le_log (log_pos hx) (log_le_log (by linarith) hx')
      apply log_nonpos (log_nonneg this)
      grw [h, log_two_lt_d9]
      norm_num
  · rw [lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun _ ↦ by simp only [Pi.zero_apply, rpow_neg_ofNat]; positivity)]
    simp_rw [add_assoc, add_mul _ (|M| + C₂ / log 2)]
    apply Integrable.add
    exacts [IntegrableOn.congr_fun (integrableOn_log_log_mul_rpow (by norm_num : 1 < (2 : ℝ))).abs
      (fun _ _ ↦ by simp [zpow_ofNat]) measurableSet_Ioi,
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    suffices Tendsto (fun s : ℝ ↦ E₂ (x ^ (s - 1)⁻¹) * x ^ (-2 : ℝ)) (𝓝[>] 1)
        (𝓝 (0 * x ^ (-2 : ℝ))) by simpa using ENNReal.tendsto_ofReal this.norm
    have h1 : Tendsto E₂ atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := (C₂ / log ·)) _ (tendsto_log_atTop.const_div_atTop _)
      filter_upwards [eventually_ge_atTop 2] with x hx
      simpa using E₂_bound hx
    have h2 : Tendsto (· - (1 : ℝ)) (𝓝[>] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h : Tendsto (· - 1) (𝓝 1) (𝓝 (1 - 1 : ℝ)) :=
          (continuous_id.sub continuous_const).tendsto 1
        simpa using h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simp at hx ⊢
        linarith
    exact (h1.comp ((tendsto_rpow_atTop_of_base_gt_one _ hx).comp
           (tendsto_inv_nhdsGT_zero.comp h2))).mul_const _
end Weight
section ConstructWeights
variable (x : ℝ) (N : ℕ)
noncomputable def vonMangoldtFun : ℕ → ℝ := fun n ↦ Λ n / n
noncomputable def primeFun : ℕ → ℝ := fun n ↦ if n.Prime then log n / n else 0
lemma sum_prime_eq' : ∑ n ∈ Ioc 0 N, primeFun n = ∑ p ∈ primesLE N, log p / p := by
  simp [primeFun, primesLE_eq_filter_Ioc_zero, sum_filter]
lemma le_mul_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n := calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by simp [mul_sum, vonMangoldtFun]; ring_nf
  _ ≥ _ := by
    rw [sum_log_eq_sum_mangoldt]
    gcongr
    exact floor_le <| div_nonneg (by linarith) (by linarith)
lemma mul_sum_prime_le :
    x * ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n + θ x := calc
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * (x / p) := by rw [sum_prime_eq', mul_sum]; ring_nf
  _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p * (⌊x / p⌋₊ + 1) := by gcongr; exact lt_floor_add_one _|>.le
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * ⌊x / p⌋₊ + θ x := by
    simp [mul_add, sum_add_distrib, theta, primesLE_eq_filter_Ioc_zero]
  _ ≤ _ := by
    rw [sum_log_eq_sum_mangoldt, primesLE_eq_filter_Ioc_zero, sum_filter]
    gcongr
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    positivity
lemma sum_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ log x + log 4 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  grw [mul_sum_prime_le, theta_le_log4_mul_x (by linarith), sum_log_le' hx]
  simp [field]
noncomputable def e₁ : ℕ → ℝ := fun p ↦ if p.Prime then log p / (p * (p - 1)) else 0
noncomputable def E₁ : ℝ := ∑' p : ℕ, e₁ p
theorem e₁_nonneg (p : ℕ) : 0 ≤ e₁ p := by
  unfold e₁
  split_ifs with h
  · have : 1 ≤ (p : ℝ) := mod_cast h.one_le
    positivity
  simp
theorem e₁_summable : Summable e₁ := by
  refine (summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 : ℝ) / 2) |>.const_div
    4).of_nonneg_of_le e₁_nonneg fun p ↦ ?_
  unfold e₁
  split_ifs with h
  · have : 2 ≤ (p : ℝ) := mod_cast h.two_le
    have denom : p * ((p : ℝ) - 1) ≥ p ^ 2 / 2 := by nlinarith
    grw [log_le_rpow_div (cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2), denom]
    · field_simp
      rw [mul_assoc, ← rpow_add (by positivity)]
      ring_nf; norm_cast
    grind
  · positivity
theorem E₁_le : E₁ ≤ 1 := by
  refine e₁_summable.tsum_le_of_sum_range_le (fun N ↦ ?_)
  have : ∑ n ∈ range N, _ ≤ ∑ n ∈ range (2 * N + 5), _ :=
    sum_le_sum_of_subset_of_nonneg (by grind) (fun n _ _ ↦ e₁_nonneg n)
  have : ∑ n ∈ range (2 * N + 5), e₁ n = log 2 / 2 + log 3 / 6 + ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n
      := by
    convert sum_union (s₁ := {0,1,2,3,4}) (s₂ := .Ico 5 (2 * N + 5)) (by grind [disjoint_left])
    · ext; simp; omega
    norm_num [e₁]
  have : ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n = ∑ n ∈ .range N, e₁ (2 * n + 5) := by
    apply (sum_of_injOn (2 * · + 5) (by intro; grind) (by intro; grind) _ (by simp)).symm
    simp only [mem_Ico, coe_range, Set.mem_image, Set.mem_Iio, not_exists, e₁, ite_eq_right_iff]
    intro p _ h hp
    obtain ⟨ m, rfl ⟩ := hp.odd_of_ne_two (by omega)
    specialize h (m - 2)
    omega
  let g : ℝ → ℝ := fun t ↦ log (2 * t + 3) / (2 * t + 3) ^ 2
  have : ∑ n ∈ .range N, e₁ (2 * n + 5) ≤ (5 / 4) * ∑ n ∈ .range N, g (n + 1) := by
    simp only [e₁, g, cast_add, cast_mul, cast_ofNat, mul_sum]
    gcongr with i _
    ring_nf
    have : 0 ≤ log (5 + (i : ℝ) * 2) := log_nonneg (by norm_cast; omega)
    split_ifs
    · field_simp; ring_nf; gcongr <;> norm_num
    positivity
  have : ∑ n ∈ .range N, g (n + 1) ≤ ∫ x in 0..N, g x := by
    convert (antitoneOn_of_deriv_nonpos (convex_Icc 0 _) ..).sum_le_integral (a := N) (f := g)
        using 1
    · simp
    · simp
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      simp only [Set.mem_Icc, g] at ht ⊢
      have : (2 * t + 3) ≠ 0 := by linarith
      fun_prop (disch := grind)
    · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
      rw [interior_Icc, Set.mem_Ioo] at ht
      have : (2 * t + 3) ^ 2 ≠ 0 := by simp; linarith
      fun_prop (disch := grind)
    · intro t ht
      simp at ht
      rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind),
        deriv_comp_mul_left 2 (fun t ↦ log (t + 3)), deriv_comp_add_const,
        deriv_comp_mul_left 2 (fun t ↦ (t + 3) ^ 2)]
      simp
      field_simp
      have : 0 ≤ 2 * t + 3 := by linarith
      have : 1 ≤ 2 * log (2 * t + 3) := by grw [← ht.1]; simp; linarith [log_three_gt_d9]
      grw [this]; simp
  have : ∫ x in 0..N, g x ≤ (log 3 + 1) / 6 := by
    let f : ℝ → ℝ := fun t ↦ (-log (2 * t + 3) - 1) / (2 * (2 * t + 3))
    have {x : ℝ} (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
      have : HasDerivAt (2 * · + 3) 2 x := HasDerivAt.add_const _ (hasDerivAt_const_mul 2)
      convert! HasDerivAt.comp x ?_ this (h₂ := fun t ↦ (-log t - 1) / (2 * t))
        (h₂' := log (2 * x + 3) / (2 * (2 * x + 3)^2)) using 1
      · grind
      convert! HasDerivAt.fun_div (c' := -1 / (2 * x + 3)) _ (hasDerivAt_const_mul 2) _ using 1
      · field
      · convert! hasDerivAt_log (by linarith : 2 * x + 3 ≠ 0)|>.neg.sub_const _ using 1
        grind
      linarith
    have hN : 0 ≤ (N : ℝ) := cast_nonneg' N
    rw [integral_eq_sub_of_hasDerivAt (f := f)]
    · simp [f]; field_simp; grind [log_nonneg]
    · simp; grind
    · exact ContinuousOn.log (f := (2 * · + 3)) (by fun_prop) (by simp; grind)|>.div₀
        (by fun_prop) (by simp; grind)|>.intervalIntegrable
  linarith [log_two_lt_d9, log_three_lt_d9]
theorem sum_vonMangoldt_le_sum_prime_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p / p + E₁ := by
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, sum_PrimePow_eq_sum_sum _
    (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x ^ (1 / (k : ℝ))⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Prime.pow_minFac (by simp_all) (by grind)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    rw [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
    grw [← le_max_right]
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p / p +
      ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
  _ ≤ _ := by
    gcongr
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊, e₁ p := by
      unfold e₁
      rw [← sum_filter, ← primesLE_eq_filter_Ioc_zero, sum_comm]
      gcongr with p hp
      simp_rw [← mul_one_div (log p), cast_pow, ← one_div_pow, ← mul_sum]
      rw [primesLE_eq_filter_Ioc_zero, mem_filter, mem_Ioc] at hp
      gcongr
      grw [← Ico_add_one_add_one_eq_Ioc, geom_sum_Ico_le_of_lt_one (by simp)]
      · have : 0 < (p : ℝ) := mod_cast hp.1.1.pos
        norm_num; field_simp; simp
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := e₁_summable.sum_le_tsum _ fun p _ ↦ e₁_nonneg p
noncomputable abbrev Weight.vonMangoldt : Weight := {
  toFun := vonMangoldtFun
  map_zero' := by simp [vonMangoldtFun]
  map_one' := by simp [vonMangoldtFun]
  lowerBound := -2
  upperBound := log 4 + 1
  le_first' x hx := by
    suffices x * (log x - 2) ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n by
      linarith [le_of_mul_le_mul_left this (by linarith)]
    grw [← le_mul_sum_vonMangoldt (by linarith), ← le_sum_log' hx]
    grind [Real.log_le_self]
  first_le' x hx := by
    unfold vonMangoldtFun
    linarith [sum_prime_le hx, E₁_le, sum_vonMangoldt_le_sum_prime_add_E₁ hx, sum_prime_eq' ⌊x⌋₊]
  C₀ := 1
  toFun_bound n := by
    unfold vonMangoldtFun
    grw [abs_of_nonneg (by positivity), one_mul, vonMangoldt_le_log]
}
@[simp]
lemma Weight.vonMangoldt_apply : vonMangoldt N = Λ N / N := rfl
@[simp]
lemma Weight.vonMangoldt_lowerBound_eq : vonMangoldt.lowerBound = -2 := rfl
@[simp]
lemma Weight.vonMangoldt_upperBound_eq : vonMangoldt.upperBound = log 4 + 1 := rfl
@[simp]
lemma Weight.vonMangoldt_C₁_eq : vonMangoldt.C₁ = log 4 + 1 := by
  simp [C₁]; linarith [log_four_eq, log_two_gt_d9]
@[simp]
lemma Weight.vonMangoldt_C₂_eq : vonMangoldt.C₂ = log 4 + 3 := by simp [C₂]; linarith
@[simp]
lemma Weight.vonMangoldt_M_eq : vonMangoldt.M = eulerMascheroniConstant := by
  rw [← sub_eq_zero]
  apply tendsto_nhds_unique vonMangoldt.sum_div_log_mul_pow_add_tendsto
  have := log_riemannZeta_add_log_sub_isLittleO_ofReal
  rw [isLittleO_one_iff] at this
  refine tendsto_nhdsWithin_congr (fun s hs ↦ ?_) this
  rw [log_riemannZeta_eq hs]
  congr! 3 with n
  rcases eq_or_ne 0 n with rfl | h <;> simp
  field_simp
  rw [mul_assoc, ← rpow_add (mod_cast (by omega))]
  ring_nf
  grind [rpow_one]
noncomputable abbrev Weight.prime : Weight := {
  toFun := primeFun
  map_zero' := by simp [primeFun]
  map_one' := by simp [primeFun]
  lowerBound := -3
  upperBound := log 4
  le_first' x hx := by
    have : -2 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x := Weight.vonMangoldt.le_first' x hx
    linarith [E₁_le, sum_vonMangoldt_le_sum_prime_add_E₁ hx, sum_prime_eq' ⌊x⌋₊]
  first_le' x hx := by linarith [sum_prime_le hx]
  C₀ := 1
  toFun_bound n := by
    unfold primeFun
    split_ifs
    · rw [abs_of_nonneg, one_mul]; positivity
    · rw [abs_zero]; positivity
}
@[simp]
lemma Weight.prime_apply : prime N = if N.Prime then log N / N else 0 := rfl
@[simp]
lemma Weight.prime_lowerBound_eq : prime.lowerBound = -3 := rfl
@[simp]
lemma Weight.prime_upperBound_eq : prime.upperBound = log 4 := rfl
@[simp]
lemma Weight.prime_C₁_eq : prime.C₁ = 3 := by simp [C₁]; linarith [log_four_eq, log_two_lt_d9]
@[simp]
lemma Weight.prime_C₂_eq : prime.C₂ = log 4 + 3 := by simp [C₂]
lemma neg_inv_sub_log_sub_inv_eq (p : Primes) : - (1 / p + log (1 - 1 / p))
    = ∑' (k : ℕ), 1 / ((↑k + 2) * (p : ℝ) ^ ((k + 2))) := by
  symm; apply HasSum.tsum_eq
  let c : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℝ) * (p : ℝ) ^ ((k + 1)))
  suffices HasSum (fun k ↦ c (k + 1)) (- (1 / p + log (1 - 1 / p))) by
    convert this using 2 with n; unfold c; norm_cast
  rw [hasSum_nat_add_iff 1]
  have : 1 < (p : ℝ) := mod_cast p.prop.one_lt
  convert! (1 / (p : ℝ)).hasSum_pow_div_log_of_abs_lt_one
      (by grw [abs_of_pos (by positivity), ← this, div_one]) using 1
  <;> simp +contextual [c, division_def]
lemma tsum_inv_mul_pow_le {s : ℝ} (hs : 1 ≤ s) (p : Primes) :
    ∑' (k : ℕ), 1 / ((↑k + 2) * (p : ℝ) ^ ((↑k + 2) * s)) ≤ 1 / p ^ 2 := by
  have h0 : 0 < (p : ℝ) := mod_cast p.prop.pos
  have h2 : 2 ≤ (p : ℝ) := mod_cast p.prop.two_le
  refine tsum_le_of_sum_range_le (by intro; positivity) fun N ↦ ?_
  grw [← hs]
  · simp_rw [mul_one, rpow_add h0, rpow_ofNat, one_div, mul_inv_rev, mul_assoc, ← mul_sum]
    apply mul_le_of_le_one_right (by positivity)
    calc
      _ ≤ ∑ n ∈ range N, (1 - (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ n := by
        apply sum_le_sum; intros
        grw [← h2, inv_pow, rpow_natCast]
        field_simp; grind
      _ ≤ _ := by rw [← mul_sum, mul_neg_geom_sum, sub_le_self_iff]; positivity
  · linarith
theorem Weight.prime_M_eq : prime.M = eulerMascheroniConstant
  + ∑' p : Primes, (log (1 - 1 / p) + 1 / p) := by
  rw [← sub_eq_iff_eq_add']
  apply tendsto_nhds_unique prime.sum_div_log_mul_pow_add_tendsto
  have h := log_riemannZeta_add_log_sub_isLittleO_ofReal
  rw [isLittleO_one_iff] at h
  suffices Tendsto (fun s : ℝ ↦ ∑' (p : Primes) (k : ℕ), 1 / ((k + 2) * (p : ℝ) ^ ((k + 2) * s)))
    (𝓝[>] 1) (𝓝 (∑' p : Primes, - (1 / p + log (1 - 1 / p)))) by
    convert tendsto_nhdsWithin_congr (fun s hs ↦ ?_) (h.sub this)
    · grind [tsum_neg]
    rw [log_riemannZeta_eq hs]
    nth_rw 1 [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers]
    · have : ∑' p : Primes, Λ p / (p ^ s * log p)
          = ∑' n : ℕ, (log n)⁻¹ * prime n * (n : ℝ) ^ (1 - s) := by
        rw [Primes.tsum_eq_tsum_ite_bridge (fun p ↦ Λ p / (p ^ s * log p))]
        refine tsum_congr fun n ↦ ?_
        split_ifs with h <;> simp [vonMangoldt_apply_prime, h]
        have := h.pos
        have := h.log_pos
        field_simp (disch := positivity); rw [← rpow_add (by positivity)]; simp
      have :  ∑' (p : Primes) (k : ℕ),
          Λ (p ^ (k + 2)) / ((p ^ (k + 2) : ℕ) ^ s * log (p ^ (k + 2) : ℕ))
          = ∑' (p : Primes) (k : ℕ), 1 / ((k + 2) * (p : ℝ) ^ ((k + 2 : ℝ) * s)) := by
        refine tsum_congr fun p ↦ tsum_congr fun k ↦ ?_
        simp [ArithmeticFunction.vonMangoldt, p.prop.isPrimePow.pow, p.prop.pow_minFac]
        have : 0 < log p := p.prop.log_pos
        field_simp (disch := positivity)
        rw [rpow_mul (by positivity)]
        norm_cast
      linarith
    · apply (summable_one_div_nat_rpow.mpr hs).of_norm_bounded
      intro n
      rcases (by omega : n = 0 ∨ n = 1 ∨ 1 < n) with rfl | rfl | h
      · simp [zero_rpow_nonneg]
      · simp
      · have : 0 < log n := log_pos (mod_cast h)
        grw [norm_eq_abs, abs_div, abs_mul, vonMangoldt_le_log]
        field_simp
        apply le_abs_self
    · intro; simp +contextual [vonMangoldt_ne_zero_iff]
  apply tendsto_tsum_of_dominated_convergence ((summable_one_div_nat_pow.mpr one_lt_two).subtype _)
  · intro p
    rw [neg_inv_sub_log_sub_inv_eq p]
    have : 1 ≤ (p : ℝ) := mod_cast p.prop.one_le
    have : 2 ≤ (p : ℝ) := mod_cast p.prop.two_le
    apply tendsto_tsum_of_dominated_convergence summable_geometric_two
    · intro k
      convert! tendsto_const_nhds.div (b := (k + 2) * (p : ℝ) ^ (k + 2))
        (Tendsto.mono_left _ nhdsWithin_le_nhds) (by positivity) using 1
      have : Continuous (fun s : ℝ ↦ (k + 2) * (p : ℝ) ^ ((k + 2) * s)) := by
        fun_prop (disch := positivity)
      convert this.tendsto 1
      norm_cast; simp
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      rw [Set.mem_Ioi] at hs
      intro
      grw [norm_eq_abs, abs_of_nonneg (by positivity), ← hs, ← this, one_div_pow]
      norm_cast; gcongr; grind
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    rw [Set.mem_Ioi] at hs
    intro p
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    exact tsum_inv_mul_pow_le hs.le p
end ConstructWeights
open Weight
section FirstTheorem
variable {x : ℝ} (N : ℕ)
theorem abs_sum_prime_log_div_sub_log_le_nat {N : ℕ} (hN : 0 < N) :
    |∑ p ∈ primesLE N, log p / p - log N| ≤ 3 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsum : ∑ n ∈ Ioc 0 N, Weight.prime n = ∑ p ∈ primesLE N, log p / p := by
    simpa [Weight.prime_apply, primeFun] using sum_prime_eq' N
  have heq := Weight.sum_eq (f := Weight.prime) ((N : ℕ) : ℝ)
  rw [Nat.floor_natCast, hsum] at heq
  have hb := Weight.E₁_bound (f := Weight.prime) hN1
  rw [Weight.prime_C₁_eq] at hb
  have hrw : ∑ p ∈ primesLE N, log p / p - log ((N : ℕ) : ℝ)
      = Weight.E₁ (f := Weight.prime) ((N : ℕ) : ℝ) := by linarith
  rw [hrw]
  exact hb
end FirstTheorem
section SecondTheorem
variable {x : ℝ} {N : ℕ}
lemma Weight.prime_sum_inv_log_mul_eq :
    ∑ n ∈ Ioc 0 N, (log n)⁻¹ * Weight.prime n = ∑ p ∈ primesLE N, 1 / (p : ℝ) := by
  simp only [prime_apply, mul_ite, mul_zero, primesLE_eq_filter_Ioc_zero, sum_filter]
  congr! 2 with p _ hp
  have := hp.log_pos
  field_simp (disch := positivity)
theorem sum_prime_inv_sub_sub_bound (hx : 2 ≤ x) :
    |∑ p ∈ primesLE ⌊x⌋₊, 1 / (p : ℝ) - log (log x) - prime.M| ≤ (log 4 + 3) / log x := by
  simpa only [prime_sum_inv_log_mul_eq, prime_C₂_eq] using prime.sum_div_log_sub_sub_bound hx
end SecondTheorem
section ThirdTheorem
lemma neg_inv_sub_log_sub_inv_nonneg (p : Primes) : 0 ≤ - (1 / p + log (1 - 1 / p)) := by
  have : 1 < (p : ℝ) := mod_cast p.prop.one_lt
  grw [log_le_sub_one_of_pos] <;> field_simp <;> grind
lemma neg_inv_sub_log_sub_inv_le (p : Primes) : - (1 / p + log (1 - 1 / p))
    ≤ 1 / p ^ 2 := by
  rw [neg_inv_sub_log_sub_inv_eq p]
  have := tsum_inv_mul_pow_le (le_refl _) p
  norm_cast at this
  simpa using this
noncomputable def E₃ (x : ℝ) :=
  ∑ p ∈ primesLE ⌊x⌋₊, log (1 - 1 / (p : ℝ)) + log (log x) + eulerMascheroniConstant
theorem prod_prime_one_minus_inv_eq {x : ℝ} (hx : 1 < x) : ∏ p ∈ primesLE ⌊x⌋₊, (1 - (1 : ℝ) / p) =
    exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog := log_pos hx
  have hpos {p : ℕ} (hp : p.Prime) : (0 : ℝ) < 1 - 1 / p := by
    grind [one_div_le_one_div_of_le two_pos (mod_cast hp.two_le : (2 : ℝ) ≤ p)]
  simp_rw [E₃, exp_add, exp_sum, exp_log hlog, exp_neg]
  field_simp
  exact prod_congr rfl fun p hp ↦ (exp_log (hpos (mem_filter.mp hp).2)).symm
theorem E₃_bound {x : ℝ} (hx : 2 ≤ x) : |E₃ x| ≤ (log 4 + 3) / log x + 1 / ⌊x⌋₊ := by
  have hx' := floor_mono hx
  simp only [floor_ofNat] at hx'
  have := sum_prime_inv_sub_sub_bound hx
  rw [prime_M_eq, Nat.Primes.tsum_eq_tsum_ite_bridge fun p ↦ log (1 - 1 / p) + 1 / p,
      ← Summable.sum_add_tsum_nat_add (⌊x⌋₊ + 1)] at this
  · have h {a b c d : ℝ} (ha : |a| ≤ b) (hac : |a + c| ≤ d) : |c| ≤ b + d := by
      grw [abs_add' c a, ha, hac]
    have key : ∑ i ∈ range (⌊x⌋₊ + 1), (if hn : Nat.Prime i then log (1 - 1 / ((⟨i, hn⟩ : Nat.Primes) : ℝ)) + 1 / ((⟨i, hn⟩ : Nat.Primes) : ℝ) else (0 : ℝ))
        = ∑ p ∈ primesLE ⌊x⌋₊, (log (1 - 1 / (p : ℝ)) + (1 : ℝ) / (p : ℝ)) := by
      have dite_eq_ite (i : ℕ) : (if hn : Nat.Prime i then log (1 - 1 / ((⟨i, hn⟩ : Nat.Primes) : ℝ)) + 1 / ((⟨i, hn⟩ : Nat.Primes) : ℝ) else (0 : ℝ))
          = (if Nat.Prime i then log (1 - 1 / (i : ℝ)) + (1 : ℝ) / (i : ℝ) else (0 : ℝ)) := by
        by_cases h : Nat.Prime i
        · simp [h]
        · simp [h]
      rw [Finset.sum_congr rfl (fun i _ => dite_eq_ite i)]
      rw [← Finset.sum_filter]
      rw [primesLE_eq_filter_range]
    rw [key] at this
    apply h this
    rw [Finset.sum_add_distrib, E₃]
    ring_nf
    have (i : ℕ) : 0 ≤ - if hp : Nat.Prime (1 + i + ⌊x⌋₊) then ((1 + i + ⌊x⌋₊ : ℕ) : ℝ)⁻¹
        + log (1 - ((1 + i + ⌊x⌋₊ : ℕ) : ℝ)⁻¹) else 0 := by
      split_ifs with hp
      · grind [neg_inv_sub_log_sub_inv_nonneg ⟨ _, hp ⟩]
      · simp
    grw [← tsum_neg, abs_of_nonneg (tsum_nonneg this)]
    apply tsum_le_of_sum_range_le this; intro N
    calc
      _ ≤ ∑ i ∈ range N, (((⌊x⌋₊ + i : ℕ): ℝ)⁻¹ - ((⌊x⌋₊ + (i + 1) : ℕ): ℝ)⁻¹) := by
        apply sum_le_sum; intro i _
        split_ifs with h
        · calc
            _ ≤ 1 / ((1 + i + ⌊x⌋₊ : ℕ) : ℝ) ^ 2 := by
              convert neg_inv_sub_log_sub_inv_le ⟨ _, h ⟩ <;> grind
            _ ≤ _ := by
              rw [inv_sub_inv (by positivity) (by positivity)]
              push_cast; ring_nf; gcongr <;> grind
        · simp only [neg_zero, cast_add, cast_one, sub_nonneg]; gcongr; linarith
      _ ≤ _ := by
        rw [sum_range_sub', add_zero, cast_add, tsub_le_iff_right, le_add_iff_nonneg_right]
        positivity
  · apply Summable.of_norm_bounded (g := fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ))
      (summable_one_div_nat_rpow.mpr (by norm_num : 1 < (2 : ℝ)))
    intro n
    by_cases h : Nat.Prime n
    · have h1 := neg_inv_sub_log_sub_inv_nonneg ⟨n, h⟩
      have h2 := neg_inv_sub_log_sub_inv_le ⟨n, h⟩
      have eq1 : (if hn : Nat.Prime n then log (1 - 1 / ((⟨n, hn⟩ : Nat.Primes) : ℝ)) + 1 / ((⟨n, hn⟩ : Nat.Primes) : ℝ) else (0 : ℝ)) = log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) := by
        simp [h]
      rw [eq1]
      have h1' : log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) ≤ 0 := by
        have : 1 / (n : ℝ) + log (1 - 1 / (n : ℝ)) ≤ 0 := by linarith [h1]
        linarith [this, add_comm (1 / (n : ℝ)) (log (1 - 1 / (n : ℝ)))]
      have h6 : ‖log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)‖ = -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) := by
        rw [norm_eq_abs, abs_of_nonpos h1']
      rw [h6]
      have h5 : -(log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) ^ (2 : ℝ) := by
        have h2' : -(1 / (n : ℝ) + log (1 - 1 / (n : ℝ))) ≤ 1 / (n : ℝ) ^ 2 := by
          simpa using h2
        have heq2 : (1 / (n : ℝ) ^ (2 : ℕ) : ℝ) = 1 / (n : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast]
          rfl
        have : log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) = -( -(1 / (n : ℝ) + log (1 - 1 / (n : ℝ)))) := by ring
        rw [this]
        linarith [h2', heq2]
      exact h5
    · simp [h]
end ThirdTheorem
end Mertens
end

-- EulerBounds
section
open scoped BigOperators
namespace Erdos1059
namespace EulerBounds
theorem sum_divisors_rho_mul_rpow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (γ : ℝ) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, PrimeProducts.rho d * (d : ℝ) ^ γ =
      ∏ p ∈ P, (1 + (p : ℝ) ^ γ / ((p : ℝ) - 2)) := by
  have h_id := PrimeProducts.sum_divisors_prime_factor_prod hP (fun p => (p : ℝ) ^ γ / ((p : ℝ) - 2))
  rw [← h_id]
  apply Finset.sum_congr rfl
  intro d hd
  have hd_sq : Squarefree d := PrimeProducts.squarefree_of_mem_divisors hP hd
  have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
  have hd_rpow : (d : ℝ) ^ γ = ∏ p ∈ d.primeFactors, (p : ℝ) ^ γ := by
    rw [hd_prod]
    have hpos : ∀ p ∈ d.primeFactors, 0 ≤ (p : ℝ) := fun p _ => Nat.cast_nonneg p
    rw [← Real.finsetProd_rpow d.primeFactors (fun p => (p : ℝ)) hpos γ]
  have hrho : PrimeProducts.rho d = ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 2)) := rfl
  rw [hrho, hd_rpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  ring
theorem local_factor_identity (q : ℝ) (hq : 2 < q) (A : ℝ) :
    1 + A / (q - 2) = (1 - 1 / q)⁻¹ * (1 + 1 / (q * (q - 2))) * (1 + (A - 1) / (q - 1)) := by
  have _hq0 : q ≠ 0 := by linarith
  have _hq1 : q - 1 ≠ 0 := by linarith
  have _hq2 : q - 2 ≠ 0 := by linarith
  have hq_inv : 1 - 1 / q = (q - 1) / q := by
    field_simp
  rw [hq_inv]
  rw [inv_div]
  field_simp
  ring
theorem sum_inv_mul_sub_two_le (s : Finset ℕ) (hs : ∀ q ∈ s, 4 ≤ q) :
    ∑ q ∈ s, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 2)) ≤ (1 / 2 : ℝ) := by
  have h_le : ∀ q ∈ s, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 2)) ≤ (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) := by
    intro q hq
    have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs q hq
    have hq0 : 0 < (q : ℝ) := by linarith
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    have hq2 : 0 < (q : ℝ) - 2 := by linarith
    have h_eq : 1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1) = 1 / (((q : ℝ) - 1) * ((q : ℝ) - 2)) := by
      rw [div_sub_div _ _ (ne_of_gt hq2) (ne_of_gt hq1)]
      ring_nf
    rw [h_eq]
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact mul_pos hq1 hq2
    · nlinarith
  have h_sum_le : ∑ q ∈ s, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 2)) ≤ ∑ q ∈ s, (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) :=
    Finset.sum_le_sum (fun q hq => h_le q hq)
  let M := max 5 (s.sup id + 1)
  have h4M : 4 ≤ M := by
    dsimp [M]
    omega
  have h_sub : s ⊆ Finset.Ico 4 M := by
    intro q hq
    rw [Finset.mem_Ico]
    refine ⟨hs q hq, ?_⟩
    have : q ≤ s.sup id := Finset.le_sup (f := id) hq
    dsimp [M]
    omega
  let g : ℕ → ℝ := fun i => - (1 / ((i : ℝ) - 2))
  have h_pos : ∀ i ∈ Finset.Ico 4 M, 0 ≤ g (i + 1) - g i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi4 : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    have : 0 < (i : ℝ) - 1 := by linarith
    have : 0 < (i : ℝ) - 2 := by linarith
    dsimp [g]
    have : - (1 / (((i + 1 : ℕ) : ℝ) - 2)) - - (1 / ((i : ℝ) - 2)) =
        1 / ((i : ℝ) - 2) - 1 / ((i : ℝ) - 1) := by
      push_cast
      ring
    rw [this]
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    have h_num : 0 ≤ 1 * ((i : ℝ) - 1) - ((i : ℝ) - 2) * 1 := by ring_nf; linarith
    exact div_nonneg h_num (by positivity)
  have h_eq_terms : ∑ q ∈ s, (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) =
      ∑ q ∈ s, (g (q + 1) - g q) := by
    apply Finset.sum_congr rfl
    intro q hq
    have _hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs q hq
    dsimp [g]
    push_cast
    ring
  have h_subset_sum : ∑ q ∈ s, (g (q + 1) - g q) ≤
      ∑ i ∈ Finset.Ico 4 M, (g (i + 1) - g i) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun i hi _ => h_pos i hi)
  have h_telescope := Finset.sum_Ico_sub g h4M
  rw [h_telescope] at h_subset_sum
  have hg4 : g 4 = - (1 / 2) := by
    dsimp [g]
    norm_num
  have hgM : g M ≤ 0 := by
    dsimp [g]
    have : (2 : ℝ) ≤ (M : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h4M
      linarith
    have : 0 < (M : ℝ) - 2 := by linarith
    have : 0 < 1 / ((M : ℝ) - 2) := by positivity
    linarith
  have h_diff : g M - g 4 ≤ (1 / 2 : ℝ) := by
    rw [hg4]
    linarith
  rw [h_eq_terms] at h_sum_le
  exact le_trans (le_trans h_sum_le h_subset_sum) h_diff
theorem prod_one_add_inv_mul_sub_two_le (s : Finset ℕ) (hs : ∀ q ∈ s, 4 ≤ q) :
    ∏ q ∈ s, (1 + (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 2))) ≤ Real.exp (1 / 2) := by
  have h_sum := sum_inv_mul_sub_two_le s hs
  have h_term : ∀ q ∈ s, 1 + (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 2)) ≤ Real.exp (1 / ((q : ℝ) * ((q : ℝ) - 2))) := by
    intro q _
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h_prod : ∏ q ∈ s, (1 + (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 2))) ≤
      ∏ q ∈ s, Real.exp (1 / ((q : ℝ) * ((q : ℝ) - 2))) := by
    apply Finset.prod_le_prod
    · intro q hq
      have _hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs q hq
      have : 0 < (q : ℝ) - 2 := by linarith
      have : 0 ≤ (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 2)) := by positivity
      linarith
    · intro q hq
      exact h_term q hq
  rw [← Real.exp_sum] at h_prod
  exact le_trans h_prod (Real.exp_le_exp.mpr h_sum)
theorem exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  have h2 : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u := by
    nlinarith [Real.exp_pos u, h1]
  rw [← Real.exp_add] at h2
  have h3 : -u + u = 0 := by ring
  rw [h3, Real.exp_zero] at h2
  linarith
theorem log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this]
    have : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [← this]
    nlinarith [h2]
  have hpos : 0 < (4 : ℝ) := by norm_num
  have hlog := Real.log_le_log hpos h4.le
  rw [Real.log_exp] at hlog
  exact hlog
theorem one_le_log_four : 1 ≤ Real.log 4 := by
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he4 : Real.exp 1 < (4 : ℝ) := by linarith
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog := Real.log_le_log hpos he4.le
  rw [Real.log_exp] at hlog
  exact hlog
theorem one_le_log_of_four_le {y : ℝ} (hy : 4 ≤ y) : 1 ≤ Real.log y := by
  have h1 := one_le_log_four
  have hpos : 0 < (4 : ℝ) := by norm_num
  have hlog := Real.log_le_log hpos hy
  linarith
theorem gamma_mul_log_add_three_le {y γ : ℝ} (hy : 4 ≤ y) (_hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 2 / Real.log y) :
    γ * (Real.log y + 3) ≤ 8 := by
  have hlogy1 : 1 ≤ Real.log y := one_le_log_of_four_le hy
  have hlogy_pos : 0 < Real.log y := by linarith
  have h1 : γ * Real.log y ≤ 2 := by
    rwa [le_div_iff₀ hlogy_pos] at hγ
  have h2 : γ * 3 ≤ 6 := by
    calc
      γ * 3 ≤ (2 / Real.log y) * 3 := mul_le_mul_of_nonneg_right hγ (by norm_num)
      _ = 6 / Real.log y := by ring
      _ ≤ 6 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hlogy1
      _ = 6 := by norm_num
  calc
    γ * (Real.log y + 3) = γ * Real.log y + γ * 3 := by ring
    _ ≤ 2 + 6 := add_le_add h1 h2
    _ = 8 := by norm_num
theorem rpow_sub_one_div_sub_one_le {q y γ : ℝ} (hq : 4 ≤ q) (hqy : q ≤ y)
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ 2 / Real.log y) :
    (q ^ γ - 1) / (q - 1) ≤ 2 * Real.exp 2 * γ * (Real.log q / q) := by
  have hq0 : 0 < q := by linarith
  have hy : 4 ≤ y := le_trans hq hqy
  have hlogy_pos : 0 < Real.log y := by
    have : (1 : ℝ) < y := by linarith
    exact Real.log_pos this
  have hlogq_nonneg : 0 ≤ Real.log q := by
    have : (1 : ℝ) ≤ q := by linarith
    exact Real.log_nonneg this
  have hu_le : γ * Real.log q ≤ 2 := by
    have h1 : Real.log q ≤ Real.log y := Real.log_le_log hq0 hqy
    have h2 : γ * Real.log q ≤ γ * Real.log y := mul_le_mul_of_nonneg_left h1 hγ_nonneg
    have h3 : γ * Real.log y ≤ 2 := by
      rwa [le_div_iff₀ hlogy_pos] at hγ
    linarith
  have hrpow : q ^ γ = Real.exp (γ * Real.log q) := by
    rw [Real.rpow_def_of_pos hq0, mul_comm]
  rw [hrpow]
  have hu_nonneg : 0 ≤ γ * Real.log q := mul_nonneg hγ_nonneg hlogq_nonneg
  have h_exp := exp_sub_one_le_mul_exp (γ * Real.log q)
  have h_exp_le : Real.exp (γ * Real.log q) ≤ Real.exp 2 := Real.exp_le_exp.mpr hu_le
  have h_num_le : Real.exp (γ * Real.log q) - 1 ≤ γ * Real.log q * Real.exp 2 := by
    calc
      Real.exp (γ * Real.log q) - 1 ≤ (γ * Real.log q) * Real.exp (γ * Real.log q) := h_exp
      _ ≤ (γ * Real.log q) * Real.exp 2 := mul_le_mul_of_nonneg_left h_exp_le hu_nonneg
  have hqm1_pos : 0 < q - 1 := by linarith
  have hqm1_inv_le : 1 / (q - 1) ≤ 2 / q := by
    rw [div_le_div_iff₀ hqm1_pos hq0]
    linarith
  have h_div_le : (Real.exp (γ * Real.log q) - 1) / (q - 1) ≤
      (γ * Real.log q * Real.exp 2) * (2 / q) := by
    have : (Real.exp (γ * Real.log q) - 1) / (q - 1) =
        (Real.exp (γ * Real.log q) - 1) * (1 / (q - 1)) := by ring
    rw [this]
    have hnum_nonneg : 0 ≤ Real.exp (γ * Real.log q) - 1 := by
      have : 1 ≤ Real.exp (γ * Real.log q) := by
        have := Real.exp_le_exp.mpr hu_nonneg
        rwa [Real.exp_zero] at this
      linarith
    have hinv_nonneg : 0 ≤ 1 / (q - 1) := by positivity
    exact mul_le_mul h_num_le hqm1_inv_le hinv_nonneg (by positivity)
  have h_id : (γ * Real.log q * Real.exp 2) * (2 / q) =
      2 * Real.exp 2 * γ * (Real.log q / q) := by ring
  rw [h_id] at h_div_le
  exact h_div_le
theorem sum_prime_log_div_le {y : ℝ} (hy : 4 ≤ y) {P : Finset ℕ}
    (hP_sub : P ⊆ Nat.primesLE ⌊y⌋₊) :
    ∑ q ∈ P, Real.log (q : ℝ) / (q : ℝ) ≤ Real.log y + 3 := by
  have h4 : 4 ≤ ⌊y⌋₊ := Nat.le_floor hy
  have hfloor_pos : 0 < ⌊y⌋₊ := by omega
  have h_nonneg : ∀ p ∈ Nat.primesLE ⌊y⌋₊, 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by
    intro p hp
    have hp_prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_pos : 0 ≤ Real.log (p : ℝ) := by
      have : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 1 ≤ p by linarith [hp_prime.two_le])
      exact Real.log_nonneg this
    exact div_nonneg hlog_pos (by positivity)
  have h_sub_le : ∑ q ∈ P, Real.log (q : ℝ) / (q : ℝ) ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun p hp _ => h_nonneg p hp)
  have h_mertens := Mertens.abs_sum_prime_log_div_sub_log_le_nat hfloor_pos
  rw [abs_le] at h_mertens
  have h_bound : ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (⌊y⌋₊ : ℝ) + 3 := by
    linarith [h_mertens.2]
  have h_floor_le : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y := by
    have h1 : 0 < (⌊y⌋₊ : ℝ) := by exact_mod_cast hfloor_pos
    have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    exact Real.log_le_log h1 h2
  linarith
theorem prod_one_add_tilt_le {y γ : ℝ} (hy : 4 ≤ y) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 2 / Real.log y) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ y) :
    ∏ p ∈ P, (1 + ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1)) ≤ Real.exp (16 * Real.exp 2) := by
  have hP_sub : P ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    have hp_prop := hP p hp
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor hp_prop.2.2, hp_prop.1⟩
  have h_term_le : ∀ p ∈ P,
      ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1) ≤ 2 * Real.exp 2 * γ * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp_prop := hP p hp
    exact rpow_sub_one_div_sub_one_le hp_prop.2.1 hp_prop.2.2 hγ0 hγ
  have h_sum_le : ∑ p ∈ P, ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1) ≤ 16 * Real.exp 2 := by
    have h1 : ∑ p ∈ P, ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1) ≤
        ∑ p ∈ P, 2 * Real.exp 2 * γ * (Real.log (p : ℝ) / (p : ℝ)) :=
      Finset.sum_le_sum (fun p hp => h_term_le p hp)
    rw [← Finset.mul_sum] at h1
    have h_mertens := sum_prime_log_div_le hy hP_sub
    have h_gamma_bound := gamma_mul_log_add_three_le hy hγ0 hγ
    have h_scale : 2 * Real.exp 2 * γ * (Real.log y + 3) ≤ 16 * Real.exp 2 := by
      have : 2 * Real.exp 2 * γ * (Real.log y + 3) = 2 * Real.exp 2 * (γ * (Real.log y + 3)) := by ring
      rw [this]
      nlinarith [Real.exp_pos 2, h_gamma_bound]
    have h2 : 2 * Real.exp 2 * γ * ∑ q ∈ P, Real.log (q : ℝ) / (q : ℝ) ≤
        2 * Real.exp 2 * γ * (Real.log y + 3) := by
      have h_nonneg : 0 ≤ 2 * Real.exp 2 * γ := by
        have : 0 < Real.exp 2 := Real.exp_pos 2
        positivity
      nlinarith [h_mertens, h_nonneg]
    linarith [h1, h2, h_scale]
  have h_prod_le : ∏ p ∈ P, (1 + ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ P, Real.exp (((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp_prop := hP p hp
      have : 0 < (p : ℝ) - 1 := by linarith [hp_prop.2.1]
      have : (1 : ℝ) ≤ (p : ℝ) ^ γ := by
        have : (1 : ℝ) ≤ (p : ℝ) := by linarith [hp_prop.2.1]
        exact Real.one_le_rpow this hγ0
      have : 0 ≤ ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1) := by
        exact div_nonneg (by linarith) (by linarith)
      linarith
    · intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
  rw [← Real.exp_sum] at h_prod_le
  exact le_trans h_prod_le (Real.exp_le_exp.mpr h_sum_le)
theorem prod_prime_one_minus_inv_pos {x : ℝ} (_hx : 1 < x) :
    0 < ∏ p ∈ ⌊x⌋₊.primesLE, (1 - (1 : ℝ) / p) := by
  apply Finset.prod_pos
  intro p hp
  have hp_prime := (Nat.mem_primesLE.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hp_pos : 0 < (p : ℝ) := by linarith
  have : (1 : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    linarith
  linarith
theorem E3_le_six {x : ℝ} (hx : 4 ≤ x) : |Mertens.E₃ x| ≤ 6 := by
  have h2x : 2 ≤ x := by linarith
  have hb := Mertens.E₃_bound h2x
  have hlog_ge1 : 1 ≤ Real.log x := by
    have h1 := one_le_log_four
    have hpos : 0 < (4 : ℝ) := by norm_num
    have hlog := Real.log_le_log hpos hx
    linarith
  have hterm1 : (Real.log 4 + 3) / Real.log x ≤ 5 := by
    have hnum : Real.log 4 + 3 ≤ 5 := by linarith [log_four_le_two]
    calc
      (Real.log 4 + 3) / Real.log x ≤ 5 / Real.log x :=
        div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ 5 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hlog_ge1
      _ = 5 := by norm_num
  have hterm2 : (1 : ℝ) / (⌊x⌋₊ : ℝ) ≤ 1 := by
    have h4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hpos : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
    have : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊)
    rw [div_le_iff₀ hpos]
    linarith
  linarith
theorem mertens_ratio_bound {z y : ℝ} (hz : 4 ≤ z) (hzy : z ≤ y) :
    (∏ p ∈ ⌊z⌋₊.primesLE, (1 - (1 : ℝ) / p)) /
    (∏ p ∈ ⌊y⌋₊.primesLE, (1 - (1 : ℝ) / p)) ≤
    Real.exp 12 * (Real.log y / Real.log z) := by
  have hz1 : 1 < z := by linarith
  have hy1 : 1 < y := by linarith
  have hy : 4 ≤ y := le_trans hz hzy
  have hz_eq := Mertens.prod_prime_one_minus_inv_eq hz1
  have hy_eq := Mertens.prod_prime_one_minus_inv_eq hy1
  rw [hz_eq, hy_eq]
  have hlogz_pos : 0 < Real.log z := by
    have : 1 ≤ Real.log 4 := one_le_log_four
    have : Real.log 4 ≤ Real.log z := Real.log_le_log (by norm_num) hz
    linarith
  have hlogy_pos : 0 < Real.log y := by
    have : 1 ≤ Real.log 4 := one_le_log_four
    have : Real.log 4 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    linarith
  have h_div_div :
      (Real.exp (-Real.eulerMascheroniConstant) * Real.exp (Mertens.E₃ z) / Real.log z) /
      (Real.exp (-Real.eulerMascheroniConstant) * Real.exp (Mertens.E₃ y) / Real.log y) =
      (Real.exp (Mertens.E₃ z) / Real.exp (Mertens.E₃ y)) * (Real.log y / Real.log z) := by
    field_simp
  rw [h_div_div]
  have h_exp_sub : Real.exp (Mertens.E₃ z) / Real.exp (Mertens.E₃ y) =
      Real.exp (Mertens.E₃ z - Mertens.E₃ y) := by
    rw [← Real.exp_sub]
  rw [h_exp_sub]
  have hz_E3 := E3_le_six hz
  have hy_E3 := E3_le_six hy
  rw [abs_le] at hz_E3 hy_E3
  have h_diff_le : Mertens.E₃ z - Mertens.E₃ y ≤ 12 := by
    linarith
  have h_exp_le : Real.exp (Mertens.E₃ z - Mertens.E₃ y) ≤ Real.exp 12 :=
    Real.exp_le_exp.mpr h_diff_le
  have h_log_ratio_nonneg : 0 ≤ Real.log y / Real.log z :=
    div_nonneg (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_right h_exp_le h_log_ratio_nonneg
theorem prod_inv_one_minus_inv_le {z y : ℝ} (hz : 4 ≤ z) (hzy : z ≤ y)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ y) :
    ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp 12 * (Real.log y / Real.log z) := by
  let A := ⌊z⌋₊.primesLE
  let B := ⌊y⌋₊.primesLE
  let S := B \ A
  have h_floor_le : ⌊z⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hzy
  have hAB : A ⊆ B := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans h_floor_le, hp.2⟩
  have hP_sub_S : P ⊆ S := by
    intro p hp
    have hp_prop := hP p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨⟨?_, hp_prop.1⟩, ?_⟩
    · exact Nat.le_floor hp_prop.2.2
    · intro h_in_A
      have : (p : ℝ) ≤ z := by
        calc
          (p : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast h_in_A.1
          _ ≤ z := Nat.floor_le (by linarith)
      linarith [hp_prop.2.1]
  have hS_one_le : ∀ p ∈ S, 1 ≤ (1 - (1 : ℝ) / p)⁻¹ := by
    intro p hp
    have hp_prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : 0 < (p : ℝ) := by linarith
    have h1 : (1 : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      linarith
    have h2 : 0 < 1 - (1 : ℝ) / p := by linarith
    have h3 : 1 - (1 : ℝ) / p ≤ 1 := by
      have : 0 ≤ (1 : ℝ) / p := by positivity
      linarith
    rw [one_le_inv₀ h2]
    exact h3
  have h_dec : S = P ∪ (S \ P) := (Finset.union_sdiff_of_subset hP_sub_S).symm
  have h_disj_PS : Disjoint P (S \ P) := Finset.disjoint_sdiff
  have h_prod_S : ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ =
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) * ∏ p ∈ S \ P, (1 - (1 : ℝ) / p)⁻¹ := by
    conv_lhs => rw [h_dec]
    rw [Finset.prod_union h_disj_PS]
  have hP_nonneg : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    have hp_prime := (hP p hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have : 0 < 1 - (1 : ℝ) / p := by
      have hp_pos : 0 < (p : ℝ) := by linarith
      have : (1 : ℝ) / p ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        linarith
      linarith
    exact le_of_lt (inv_pos.mpr this)
  have hrem_ge1 : 1 ≤ ∏ p ∈ S \ P, (1 - (1 : ℝ) / p)⁻¹ :=
    Finset.one_le_prod (fun p hp => hS_one_le p (Finset.mem_sdiff.mp hp).1)
  have hP_le_S : ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ := by
    rw [h_prod_S]
    nlinarith [hrem_ge1, hP_nonneg]
  have h_union : B = A ∪ S := (Finset.union_sdiff_of_subset hAB).symm
  have h_disj : Disjoint A S := Finset.disjoint_sdiff
  have h_prod_B : ∏ p ∈ B, (1 - (1 : ℝ) / p) =
      (∏ p ∈ A, (1 - (1 : ℝ) / p)) * ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    rw [h_union, Finset.prod_union h_disj]
  have _hA_pos : 0 < ∏ p ∈ A, (1 - (1 : ℝ) / p) := prod_prime_one_minus_inv_pos (by linarith)
  have _hB_pos : 0 < ∏ p ∈ B, (1 - (1 : ℝ) / p) := prod_prime_one_minus_inv_pos (by linarith)
  have _hS_pos : 0 < ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    apply Finset.prod_pos
    intro p hp
    have hp_prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : 0 < (p : ℝ) := by linarith
    have : (1 : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      linarith
    linarith
  have hS_prod_eq : ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ =
      (∏ p ∈ A, (1 - (1 : ℝ) / p)) / ∏ p ∈ B, (1 - (1 : ℝ) / p) := by
    rw [Finset.prod_inv_distrib]
    rw [h_prod_B]
    field_simp
  rw [hS_prod_eq] at hP_le_S
  have h_ratio := mertens_ratio_bound hz hzy
  exact le_trans hP_le_S h_ratio
noncomputable def absoluteEulerConstant : ℝ :=
  Real.exp (1 / 2 + 16 * Real.exp 2 + 12)
theorem sum_divisors_rho_mul_rpow_le {z y : ℝ} (hz : 4 ≤ z) (hzy : z ≤ y)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / Real.log y)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ y) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, PrimeProducts.rho d * (d : ℝ) ^ γ ≤
      absoluteEulerConstant * (Real.log y / Real.log z) := by
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hy : 4 ≤ y := le_trans hz hzy
  rw [sum_divisors_rho_mul_rpow hP_prime γ]
  have h_factor : ∀ p ∈ P,
      1 + (p : ℝ) ^ γ / ((p : ℝ) - 2) =
        (1 - 1 / (p : ℝ))⁻¹ * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) * (1 + ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1)) := by
    intro p hp
    have hp_prop := hP p hp
    have : (2 : ℝ) < (p : ℝ) := by linarith [hz, hp_prop.2.1]
    exact local_factor_identity (p : ℝ) this ((p : ℝ) ^ γ)
  have h_prod_eq : ∏ p ∈ P, (1 + (p : ℝ) ^ γ / ((p : ℝ) - 2)) =
      (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) *
      (∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) *
      ∏ p ∈ P, (1 + ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_congr rfl h_factor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [h_prod_eq]
  have hM := prod_inv_one_minus_inv_le hz hzy hP
  have hT_ge4 : ∀ p ∈ P, 4 ≤ p := by
    intro p hp
    have hp_prop := hP p hp
    have h1 : (4 : ℝ) < (p : ℝ) := by linarith [hz, hp_prop.2.1]
    have h2 : 4 < p := by exact_mod_cast h1
    omega
  have hT := prod_one_add_inv_mul_sub_two_le P hT_ge4
  have hU_prop : ∀ p ∈ P, p.Prime ∧ 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ y := by
    intro p hp
    have hp_prop := hP p hp
    refine ⟨hp_prop.1, by linarith [hz, hp_prop.2.1], hp_prop.2.2⟩
  have hU := prod_one_add_tilt_le hy hγ0 hγ hU_prop
  have hM_nonneg : 0 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    have hp_prime := (hP p hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : 0 < (p : ℝ) := by linarith
    have : 0 < 1 - (1 : ℝ) / p := by
      have : (1 : ℝ) / p ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        linarith
      linarith
    exact le_of_lt (inv_pos.mpr this)
  have hT_nonneg : 0 ≤ ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp4 := hT_ge4 p hp
    have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    have : 0 < (p : ℝ) - 2 := by linarith
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by positivity
    linarith
  have hU_nonneg : 0 ≤ ∏ p ∈ P, (1 + ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp_prop := hP p hp
    have : 0 < (p : ℝ) - 1 := by linarith [hz, hp_prop.2.1]
    have : (1 : ℝ) ≤ (p : ℝ) ^ γ := by
      have : (1 : ℝ) ≤ (p : ℝ) := by linarith [hz, hp_prop.2.1]
      exact Real.one_le_rpow this hγ0
    have : 0 ≤ ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    linarith
  have h_const_eq : Real.exp 12 * Real.exp (1 / 2) * Real.exp (16 * Real.exp 2) =
      absoluteEulerConstant := by
    dsimp [absoluteEulerConstant]
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have _h_log_nonneg : 0 ≤ Real.log y / Real.log z := by
    have h1 : 0 < Real.log z := by
      have : 1 ≤ Real.log 4 := one_le_log_four
      have : Real.log 4 ≤ Real.log z := Real.log_le_log (by norm_num) hz
      linarith
    have h2 : 0 ≤ Real.log y := by
      have : 1 ≤ Real.log 4 := one_le_log_four
      have : Real.log 4 ≤ Real.log y := Real.log_le_log (by norm_num) hy
      linarith
    exact div_nonneg h2 (by linarith)
  have h_step1 : (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤
      (Real.exp 12 * (Real.log y / Real.log z)) * Real.exp (1 / 2) := by
    nlinarith [hM, hT, hM_nonneg, hT_nonneg]
  have h_step1_nonneg : 0 ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) :=
    mul_nonneg hM_nonneg hT_nonneg
  have h_step2 : (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) *
      (∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) *
      ∏ p ∈ P, (1 + ((p : ℝ) ^ γ - 1) / ((p : ℝ) - 1)) ≤
      ((Real.exp 12 * (Real.log y / Real.log z)) * Real.exp (1 / 2)) * Real.exp (16 * Real.exp 2) := by
    nlinarith [h_step1, hU, hU_nonneg, h_step1_nonneg]
  have h_reorder : ((Real.exp 12 * (Real.log y / Real.log z)) * Real.exp (1 / 2)) * Real.exp (16 * Real.exp 2) =
      absoluteEulerConstant * (Real.log y / Real.log z) := by
    calc
      ((Real.exp 12 * (Real.log y / Real.log z)) * Real.exp (1 / 2)) * Real.exp (16 * Real.exp 2) =
        (Real.exp 12 * Real.exp (1 / 2) * Real.exp (16 * Real.exp 2)) * (Real.log y / Real.log z) := by ring
      _ = absoluteEulerConstant * (Real.log y / Real.log z) := by rw [h_const_eq]
  rw [h_reorder] at h_step2
  exact h_step2
end EulerBounds
end Erdos1059
end

theorem OMA.solution : OMA.R_Erdos1059_erdos_1059_R2.H2 :=
  ⟨by
     intro z y hz hy γ hγ hγ' P hp
     exact Erdos1059.EulerBounds.sum_divisors_rho_mul_rpow_le hz hy hγ hγ' hp,
   Erdos1059.NormalizerParameters.eventually_normalizer_lower_bound⟩
