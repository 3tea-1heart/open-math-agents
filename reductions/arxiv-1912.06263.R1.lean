import OMAStatements.S_arxiv_1912_06263

-- Reduction arxiv-1912.06263.R1: Gath's Heisenberg Gauss circle conjecture (kappa_q = 3 for q >= 3)
-- via exact vertical-slice decomposition into the sum-of-2q-squares smooth error and the sawtooth
-- exponential sum, separated from the proved Omega-result.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT STRUCTURAL DECOMPOSITION.
-- Yoav A. Gath (arXiv:1912.06263) studies the lattice-point error term
--   E_q(x) = |Z^{2q+1} cap delta_x B| - vol(B) x^{2q+2}
-- for Heisenberg dilates of the Cygan-Koranyi ball B = {(v, w) in R^{2q} x R : |v|^4 + w^2 <= 1},
-- conjecturing kappa_q = sup {alpha > 0 : E_q(x) = O(x^{2q+2-alpha})} = 3 for all q >= 3.
-- Slicing the lattice count by n = |z|_2^2 = sum_{i=1}^{2q} z_i^2 in {0, ..., floor(x^2)} and
-- expanding 2 * floor(u) + 1 = 2*u - 2*psi(u) (where psi(u) = u - floor(u) - 1/2 is the sawtooth
-- function) yields Gath's exact decomposition (arXiv:1912.06263, Section 2):
--   E_q(x) = (2 * sum_{n <= x^2} r_{2q}(n) sqrt(x^4 - n^2) - vol(B) x^{2q+2})
--            - 2 * sum_{n <= x^2} r_{2q}(n) psi(sqrt(x^4 - n^2)).
-- The conjecture kappa_q = 3 therefore factors cleanly into three orthogonal parts:
-- 1. H1 (Proved Omega-result, Gath 2022 Theorem 1.2): for q >= 3 and alpha > 3, E_q(x) is NOT
--    O(x^{2q+2-alpha}), establishing kappa_q <= 3.
-- 2. H2 (Proved smooth sphere-slice bound, Gath 2022 via Poisson-Bessel summation): for q >= 3
--    and every eps > 0, the smooth slice error
--      2 * sum_{n <= x^2} r_{2q}(n) sqrt(x^4 - n^2) - vol(B) x^{2q+2}
--    is O(x^{2q - 1 + eps}) (in fact O(x^{2q - 1})).
-- 3. H3 (Sawtooth exponential-sum open core, Gath 2022 / Mao-Yang 2026): for q >= 3 and every
--    eps > 0, the vertical sawtooth sum
--      sum_{n <= x^2} r_{2q}(n) psi(sqrt(x^4 - n^2))
--    is O(x^{2q - 1 + eps}). This is the exact open analytic core (currently known to O(x^{2q-2/3})
--    by Gath 2022 and O(x^{2q-1+241/753}) for q >= 4 by Mao-Yang 2026).
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Exact lattice-slice identity for every q : N and every x >= 0:
--      latticeCount q x = sum_{n <= floor(x^2)} r_{2q}(n) * (2 * floor(sqrt(x^4 - n^2)) + 1),
--    proved via finite-box containment, fiberwise Finset counting over normSq z = n, and exact
--    counting of integer slices m in [-floor(sqrt(x^4 - n^2)), floor(sqrt(x^4 - n^2))].
-- 2. Exact sawtooth decomposition E_q(x) = M_err_q(x) - 2 * S_psi_q(x) for all x >= 0.
-- 3. Asymptotics.IsBigO transfer on Filter.atTop and exact csSup evaluation yielding kappa q = 3.

namespace OMA.R_arxiv_1912_06263_R1

open OMA.S_arxiv_1912_06263

/- ### Part 1: Sum-of-squares fiber counting and exact lattice-slice identity -/

private def normSq {q : ℕ} (z : Fin (2 * q) → ℤ) : ℕ :=
  ∑ i : Fin (2 * q), (z i).natAbs ^ 2

private lemma normSq_cast_int {q : ℕ} (z : Fin (2 * q) → ℤ) :
    (normSq z : ℤ) = ∑ i : Fin (2 * q), (z i) ^ 2 := by
  unfold normSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sq_abs (z i)

private lemma normSq_cast_real {q : ℕ} (z : Fin (2 * q) → ℤ) :
    (normSq z : ℝ) = ∑ i : Fin (2 * q), ((z i : ℤ) : ℝ) ^ 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (normSq_cast_int z)
  simpa using h

private lemma natAbs_le_normSq {q : ℕ} (z : Fin (2 * q) → ℤ) (i : Fin (2 * q)) :
    (z i).natAbs ≤ normSq z := by
  have h1 : (z i).natAbs ≤ (z i).natAbs ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : (z i).natAbs ^ 2 ≤ normSq z :=
    Finset.single_le_sum (f := fun j => (z j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_trans h1 h2

private lemma card_int_Icc_neg (K : ℕ) :
    (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
  rw [Int.card_Icc]
  omega

private lemma r2q_ncard_eq_filter_card (q n M : ℕ) (hnM : n ≤ M) :
    Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} =
      ((Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
        (fun z => normSq z = n)).card := by
  let box : Finset (Fin (2 * q) → ℤ) :=
    Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(M : ℤ)) (M : ℤ)
  have heq : {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} =
      ((box.filter fun z => normSq z = n) : Set (Fin (2 * q) → ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, box, Fintype.mem_piFinset,
      Finset.mem_Icc]
    constructor
    · intro hz
      have hnsq : normSq z = n := by
        have hcast : (normSq z : ℤ) = (n : ℤ) := by rw [normSq_cast_int, hz]
        exact Int.ofNat.inj hcast
      refine ⟨fun i => ?_, hnsq⟩
      have hle : (z i).natAbs ≤ M := le_trans (natAbs_le_normSq z i) (hnsq ▸ hnM)
      constructor <;> omega
    · rintro ⟨_, hnsq⟩
      rw [← normSq_cast_int, hnsq]
  rw [heq, Set.ncard_coe_finset]

private lemma real_sq_add_sq_le_iff {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : (n : ℝ) ≤ x ^ 2) (m : ℤ) :
    (n : ℝ) ^ 2 + (m : ℝ) ^ 2 ≤ x ^ 4 ↔
      -(Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) : ℤ) ≤ m ∧
        m ≤ (Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) : ℤ) := by
  have hsub_nonneg : 0 ≤ x ^ 4 - (n : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith
    nlinarith
  set R : ℝ := Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = x ^ 4 - (n : ℝ) ^ 2 := Real.sq_sqrt hsub_nonneg
  have h1 : (n : ℝ) ^ 2 + (m : ℝ) ^ 2 ≤ x ^ 4 ↔ (m : ℝ) ^ 2 ≤ R ^ 2 := by
    constructor <;> intro h <;> linarith
  have h2 : (m : ℝ) ^ 2 ≤ R ^ 2 ↔ |(m : ℝ)| ≤ R := by
    constructor
    · intro h
      have hsq : |(m : ℝ)| ^ 2 ≤ R ^ 2 := by simpa [sq_abs] using h
      nlinarith [abs_nonneg (m : ℝ)]
    · intro h
      have hsq : |(m : ℝ)| ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg (m : ℝ)]
      simpa [sq_abs] using hsq
  have h3 : |(m : ℝ)| ≤ R ↔ m.natAbs ≤ Nat.floor R := by
    have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, Nat.le_floor_iff hR_nonneg]
  have h4 : m.natAbs ≤ Nat.floor R ↔ -(Nat.floor R : ℤ) ≤ m ∧ m ≤ (Nat.floor R : ℤ) := by
    omega
  exact h1.trans (h2.trans (h3.trans h4))

private lemma latticeCount_eq_sum_r2q (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    latticeCount q x =
      ∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
        Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} *
          (2 * Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) + 1) := by
  set M : ℕ := Nat.floor (x ^ 2)
  let boxZ : Finset (Fin (2 * q) → ℤ) :=
    Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(M : ℤ)) (M : ℤ)
  let boxM : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S : Finset ((Fin (2 * q) → ℤ) × ℤ) :=
    (boxZ ×ˢ boxM).filter fun p => (normSq p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x ^ 4
  have hset : {p : (Fin (2 * q) → ℤ) × ℤ |
      (∑ i, ((p.1 i : ℤ) : ℝ) ^ 2) ^ 2 + ((p.2 : ℤ) : ℝ) ^ 2 ≤ x ^ 4} =
      (S : Set ((Fin (2 * q) → ℤ) × ℤ)) := by
    ext ⟨z, m⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product,
      boxZ, boxM, Fintype.mem_piFinset, Finset.mem_Icc]
    rw [← normSq_cast_real z]
    constructor
    · intro h
      have hnsq_sq : (normSq z : ℝ) ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith
      have hnsq_le_x2 : (normSq z : ℝ) ≤ x ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (normSq z)]
      have hnsq_le_M : normSq z ≤ M := (Nat.le_floor_iff (sq_nonneg x)).mpr hnsq_le_x2
      have hm_sq : (m : ℝ) ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith
      have hm_abs : (m.natAbs : ℝ) ≤ x ^ 2 := by
        have habs : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hsq : |(m : ℝ)| ^ 2 ≤ (x ^ 2) ^ 2 := by simpa [sq_abs] using hm_sq
        rw [habs]
        nlinarith [abs_nonneg (m : ℝ), sq_nonneg x]
      have hm_le_M : m.natAbs ≤ M := (Nat.le_floor_iff (sq_nonneg x)).mpr hm_abs
      refine ⟨⟨fun i => ?_, ?_⟩, h⟩
      · have hle := le_trans (natAbs_le_normSq z i) hnsq_le_M
        constructor <;> omega
      · constructor <;> omega
    · exact And.right
  rw [latticeCount, hset, Set.ncard_coe_finset]
  have hmaps : ∀ p ∈ S, normSq p.1 ∈ Finset.range (M + 1) := by
    intro ⟨z, m⟩ hp
    have h := (Finset.mem_filter.mp hp).2
    have hnsq_le_x2 : (normSq z : ℝ) ≤ x ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (normSq z)]
    have hnsq_le_M : normSq z ≤ M := (Nat.le_floor_iff (sq_nonneg x)).mpr hnsq_le_x2
    exact Finset.mem_range.mpr (by dsimp only; omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hnx2 : (n : ℝ) ≤ x ^ 2 :=
    le_trans (Nat.cast_le.mpr hnM) (Nat.floor_le (sq_nonneg x))
  set K : ℕ := Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2))
  have hKM : K ≤ M := by
    have hsub : x ^ 4 - (n : ℝ) ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith
    have hsq : Real.sqrt (x ^ 4 - (n : ℝ) ^ 2) ≤ x ^ 2 := by
      calc Real.sqrt (x ^ 4 - (n : ℝ) ^ 2) ≤ Real.sqrt ((x ^ 2) ^ 2) := Real.sqrt_le_sqrt hsub
        _ = x ^ 2 := Real.sqrt_sq (sq_nonneg x)
    exact Nat.floor_mono hsq
  have hfiber : S.filter (fun p => normSq p.1 = n) =
      (boxZ.filter fun z => normSq z = n) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    ext ⟨z, m⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, boxM, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hz, _⟩, hle⟩, rfl⟩
      exact ⟨⟨hz, rfl⟩, (real_sq_add_sq_le_iff hx hnx2 m).mp hle⟩
    · rintro ⟨⟨hz, rfl⟩, hmK⟩
      have hmM : -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) := by omega
      exact ⟨⟨⟨hz, hmM⟩, (real_sq_add_sq_le_iff hx hnx2 m).mpr hmK⟩, rfl⟩
  rw [hfiber, Finset.card_product, r2q_ncard_eq_filter_card q n M hnM, card_int_Icc_neg K]

private lemma E_eq_smooth_sub_sawtooth (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    E q x =
      (2 * (∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
          ((Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} : ℕ) : ℝ) *
            Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) -
        (MeasureTheory.volume (ball q)).toReal * x ^ (2 * q + 2)) -
      2 * (∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
        ((Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} : ℕ) : ℝ) *
          (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2) -
            (Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) : ℝ) - 1 / 2)) := by
  unfold E
  rw [latticeCount_eq_sum_r2q q hx]
  push_cast
  have hsum :
      (∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
        ((Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} : ℕ) : ℝ) *
          (2 * (Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) : ℝ) + 1)) =
      2 * (∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
          ((Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} : ℕ) : ℝ) *
            Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) -
      2 * (∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
          ((Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} : ℕ) : ℝ) *
            (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2) -
              (Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) : ℝ) - 1 / 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  linarith

/- ### Hypotheses H1, H2, and H3 -/

/-- **Omega-estimate / upper bound `kappa q <= 3` (PROVED: Gath, arXiv:1912.06263, Theorem 1.2).**
For every `q >= 3` and every `alpha > 3`, `E_q(x)` is NOT `O(x^{2q + 2 - alpha})` as `x -> oo`.

In Gath (2022), this follows from the explicit lower bound
`E_q(x) = Omega(x^{2q - 1} (log x)^{1/4} (log log x)^{1/8})`. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ α : ℝ, 3 < α →
    ¬ Asymptotics.IsBigO Filter.atTop (E q) (fun x : ℝ => x ^ ((2 * q + 2 : ℝ) - α))

/-- **Smooth sphere-slice error bound (PROVED: Gath, arXiv:1912.06263, via Poisson–Bessel
summation).** For every `q >= 3` and every `eps > 0`, the smooth radial slice error
  `2 * sum_{n <= floor(x^2)} r_{2q}(n) * sqrt(x^4 - n^2) - vol(B_q) * x^{2q + 2}`
is `O(x^{2q - 1 + eps})` as `x -> oo`. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ =>
        2 * (∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
          ((Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} : ℕ) : ℝ) *
            Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) -
        (MeasureTheory.volume (ball q)).toReal * x ^ (2 * q + 2))
      (fun x : ℝ => x ^ ((2 * q - 1 : ℝ) + ε))

/-- **Vertical sawtooth exponential-sum bound (THE OPEN CORE of Gath's conjecture).**
For every `q >= 3` and every `eps > 0`, the sawtooth exponential sum
  `sum_{n <= floor(x^2)} r_{2q}(n) * psi(sqrt(x^4 - n^2))`
(where `psi(u) = u - floor(u) - 1/2`) is `O(x^{2q - 1 + eps})` as `x -> oo`.

Currently known unconditionally up to `O(x^{2q - 2/3})` for `q >= 3` (Gath 2022) and
`O(x^{2q - 1 + 241/753})` for `q >= 4` (Mao–Yang 2026). Proving `O(x^{2q - 1 + eps})` closes
Gath's conjecture completely. -/
def H3 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ =>
        ∑ n ∈ Finset.range (Nat.floor (x ^ 2) + 1),
          ((Set.ncard {z : Fin (2 * q) → ℤ | ∑ i, (z i : ℤ) ^ 2 = (n : ℤ)} : ℕ) : ℝ) *
            (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2) -
              (Nat.floor (Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) : ℝ) - 1 / 2))
      (fun x : ℝ => x ^ ((2 * q - 1 : ℝ) + ε))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1912_06263.main := by
  intro h1 h2 h3 q hq
  unfold kappa
  set A : Set ℝ := {α : ℝ | 0 < α ∧
    Asymptotics.IsBigO Filter.atTop (E q) (fun x : ℝ => x ^ ((2 * q + 2 : ℝ) - α))}
  have hmem : ∀ α : ℝ, 0 < α → α < 3 → α ∈ A := by
    intro α hα0 hα3
    refine ⟨hα0, ?_⟩
    have hε : 0 < 3 - α := by linarith
    have hexp : (fun x : ℝ => x ^ ((2 * q - 1 : ℝ) + (3 - α))) =
        (fun x : ℝ => x ^ ((2 * q + 2 : ℝ) - α)) := by
      funext x
      congr 1
      ring
    have hM := h2 q hq (3 - α) hε
    have hS := (h3 q hq (3 - α) hε).const_mul_left 2
    have hcomb := hM.sub hS
    rw [hexp] at hcomb
    refine hcomb.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact (E_eq_smooth_sub_sawtooth q hx).symm
  have hne : A.Nonempty := ⟨1, hmem 1 (by norm_num) (by norm_num)⟩
  have hbdd : BddAbove A := by
    refine ⟨3, fun α hα => ?_⟩
    by_contra hgt
    push Not at hgt
    exact h1 q hq α hgt hα.2
  apply le_antisymm
  · exact csSup_le hne fun α hα => by
      by_contra hgt
      push Not at hgt
      exact h1 q hq α hgt hα.2
  · by_contra hlt
    push Not at hlt
    let α : ℝ := max 1 ((sSup A + 3) / 2)
    have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hα3 : α < 3 := max_lt (by norm_num) (by linarith)
    have hle : α ≤ sSup A := le_csSup hbdd (hmem α hα0 hα3)
    have hgt : sSup A < α := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith

end OMA.R_arxiv_1912_06263_R1
