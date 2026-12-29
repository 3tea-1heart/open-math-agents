import FormalConjectures.ErdosProblems.«644»
import Mathlib

-- Reduction Erdos644.erdos_644.parts.ii.R3 of Erdős Problem 644(ii)
-- Credit: @TheBeems
-- Compare R1.H1.R1 (bounded loss for arbitrary sums) and R1 (ratio limit).
-- Only two fixed dilations are required here. For general monotone sequences
-- this is weaker: round n down to the largest 2^a 3^b below or equal to n.
-- Both dilations work without loss, yet gaps between consecutive such
-- products are unbounded, giving unbounded loss for arbitrary sums.

open Filter Asymptotics Erdos644
open scoped Topology

namespace OMA.R_Erdos644_erdos_644_parts_ii_R3

theorem amplify (F : ℕ → ℝ) (p : ℕ)
    (h : ∀ n : ℕ, (p : ℝ) * F n ≤ F (p*n)) (i m : ℕ) :
    ((p^i : ℕ) : ℝ) * F m ≤ F (p^i*m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Nat.cast_mul, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg p)).trans (h _)

-- Monotonicity and a supply of examples with arbitrarily large transversal
-- number. For the latter consider all k-subsets on k + floor(k/r) points.
def H1 : Prop := ∀ r : ℕ, 3 ≤ r →
  let f (k : ℕ) := ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)
  Monotone f ∧ ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < f n

-- The same loss per added copy, independent of the rank.
def H2 : Prop := ∀ r : ℕ, 3 ≤ r →
  let f (k : ℕ) := ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)
  ∃ C : ℝ, 0 ≤ C ∧ (∀ n : ℕ, 2 * f n ≤ f (2*n) + C) ∧
    (∀ n : ℕ, 3 * f n ≤ f (3*n) + 2*C)

-- Arithmetic only. In logarithmic coordinates use a finite net of
-- fractional parts of j log₂(3), then choose i by rounding down.
def H3 : Prop := ∀ m : ℕ, 0 < m → ∀ a b : ℝ, 0 < b → a < b →
  ∀ᶠ k : ℕ in atTop, ∃ i j : ℕ, 2^i * (3^j * m) ≤ k ∧
    a * k < b * ((2^i * (3^j * m) : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → type_of% @Erdos644.erdos_644.parts.ii := by
  intro basic scale dense r hr
  let f (k : ℕ) := ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)
  obtain ⟨mono, unbounded⟩ := basic r hr
  obtain ⟨C, hC, two, three⟩ := scale r hr
  let F (k : ℕ) := f k - C
  have hmono : Monotone F := by
    intro i j hij
    have h : f i ≤ f j := mono hij
    change f i - C ≤ f j - C
    linarith only [h]
  have h2 : ∀ n : ℕ, ((2 : ℕ) : ℝ) * F n ≤ F (2*n) := by
    intro n
    have ht : 2 * f n ≤ f (2*n) + C := two n
    simp only [F, Nat.cast_ofNat]
    linarith only [ht]
  have h3 : ∀ n : ℕ, ((3 : ℕ) : ℝ) * F n ≤ F (3*n) := by
    intro n
    have ht : 3 * f n ≤ f (3*n) + 2*C := three n
    simp only [F, Nat.cast_ofNat]
    linarith only [ht]
  let S : Set ℝ := {z | ∃ m : ℕ, 0 < m ∧ z = F m / (m : ℝ)}
  have bd : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    have he := ENat.toNat_le_toNat (erdos_644.variants.elementary_upper_bound m r hr)
      (ENat.natCast_lt_top (2*m)).ne
    have hh : (Hypergraph.subfamilyTransversalBound m r 2).toNat ≤ 2*m := by
      simpa only [ENat.toNat_coe] using he
    have hu : f m ≤ 2 * (m : ℝ) := by unfold f; exact_mod_cast hh
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mpr
    exact (sub_le_self _ hC).trans hu
  let c := sSup S
  have hc : 0 < c := by
    obtain ⟨m, hm, big⟩ := unbounded C
    have pos : 0 < F m := sub_pos.mpr big
    exact (div_pos pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).trans_le
      (le_csSup bd (show F m / (m : ℝ) ∈ S from ⟨m, hm, rfl⟩))
  have lim : Tendsto (fun k : ℕ => F k / (k : ℝ)) atTop (𝓝 c) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      have hlt : max a 0 < sSup S := max_lt ha hc
      have hne : S.Nonempty := ⟨F 1 / ((1 : ℕ) : ℝ), 1, by decide, rfl⟩
      obtain ⟨b, hb, hbig⟩ := exists_lt_of_lt_csSup hne hlt
      obtain ⟨m, hm, eq⟩ := hb
      have bpos := (le_max_right a 0).trans_lt hbig
      have ab := (le_max_left a 0).trans_lt hbig
      have bm : b * (m : ℝ) = F m := by rw [eq, div_mul_cancel₀ _ (by positivity)]
      filter_upwards [dense m hm a b bpos ab, eventually_gt_atTop 0] with k h hk
      obtain ⟨i, j, below, near⟩ := h
      apply (lt_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mpr
      refine near.trans_le ?_
      calc
        _ = ((2^i : ℕ) : ℝ) * (((3^j : ℕ) : ℝ) * F m) := by
          rw [Nat.cast_mul, Nat.cast_mul, ← bm]
          ring
        _ ≤ ((2^i : ℕ) : ℝ) * F (3^j*m) :=
          mul_le_mul_of_nonneg_left (amplify F 3 h3 j m) (by positivity)
        _ ≤ F (2^i*(3^j*m)) := amplify F 2 h2 i _
        _ ≤ F k := hmono below
    · intro a ha
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      exact lt_of_le_of_lt (le_csSup bd (show F k / (k : ℝ) ∈ S from ⟨k, hk, rfl⟩)) ha
  refine ⟨c, hc, ?_⟩
  have hz : Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := (lim.add hz).div_const c
  rw [add_zero, div_self hc.ne'] at hlim
  refine Asymptotics.isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards with k
  change ((f k - C) / (k : ℝ) + C / (k : ℝ)) / c = f k / (c * (k : ℝ))
  rw [← add_div, sub_add_cancel, div_div, mul_comm (k : ℝ)]

end OMA.R_Erdos644_erdos_644_parts_ii_R3
