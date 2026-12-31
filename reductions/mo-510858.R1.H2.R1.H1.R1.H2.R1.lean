import OMAReductions.R_mo_510858_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_510858_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph
open OMA.S_mo_510858 (QuasiIsometricToLattice)

theorem finiteBall {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hc : G.Connected) (v : V) (r : ℕ) : ({x : V | G.dist v x ≤ r} : Set V).Finite := by
  classical
  induction r generalizing v with
  | zero =>
    refine (Set.finite_singleton v).subset ?_
    intro x hx
    have hzero : G.dist v x = 0 := Nat.eq_zero_of_le_zero hx
    have hEq := (G.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
      (fun hn => hn (hc v x))
    simpa using hEq.symm
  | succ r ih =>
    refine ((Set.finite_singleton v).union
      ((Set.toFinite (G.neighborSet v)).biUnion fun y _ => ih y)).subset ?_
    intro x hx
    by_cases hvx : v = x
    · exact Or.inl hvx.symm
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v x
    obtain ⟨y, hadj, q, rfl⟩ := Walk.exists_eq_cons_of_ne hvx p
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨y, hadj, ?_⟩)
    have hq := G.dist_le q
    change G.dist v x ≤ r + 1 at hx
    simp only [Walk.length_cons] at hp
    show G.dist y x ≤ r
    omega

theorem one_le_ballCard {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hc : G.Connected) (v : V) (r : ℕ) : 1 ≤ ({x : V | G.dist v x ≤ r} : Set V).ncard := by
  apply Set.ncard_pos (finiteBall hc v r) |>.mpr
  exact ⟨v, by simp⟩

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [G.LocallyFinite] (v : V),
    let volume := fun r : ℕ => ({x : V | G.dist v x ≤ r} : Set V).ncard
    G.Connected →
    (∀ c : ℝ, 0 < c → ∃ r : ℕ, 1 ≤ r ∧ (volume r : ℝ) < c * (r : ℝ) ^ 4) →
    ∀ (N : ℕ) (c : ℝ), 0 < c → ∃ r : ℕ, N ≤ r ∧
      (volume r : ℝ) < c * (r : ℝ) ^ 4 ∧ volume (3 * r) ≤ 625 * volume r

-- H2 has a single scale meeting both finitary inputs: small volume and bounded tripling.
-- Theorem 2.3 of Tessera and Tointon, arXiv:1908.06044, can use the tripling bound.
-- The small volume excludes nonabelian models by the quartic growth gap.
-- H3 supplies the dimension bounds, leaving only existence of a lattice model.
def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ) (v : V),
    G.Connected → 3 ≤ d → d ≤ 4 → G.IsRegularOfDegree d →
    (∀ x y : V, ∃ e : G ≃g G, e x = y) →
    (∀ x y : V,
      ({z : V | ∃ e : G ≃g G, e x = x ∧ e y = z} : Set V).ncard =
      ({z : V | ∃ e : G ≃g G, e y = y ∧ e x = z} : Set V).ncard) →
    (∀ (N : ℕ) (c : ℝ), 0 < c → ∃ r : ℕ, N ≤ r ∧
      (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c * (r : ℝ) ^ 4 ∧
      ({x : V | G.dist v x ≤ 3 * r} : Set V).ncard ≤
        625 * ({x : V | G.dist v x ≤ r} : Set V).ncard) →
    ∃ k : ℕ, QuasiIsometricToLattice G k

def H3 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) (k : ℕ),
    G.Connected →
    (∀ c : ℝ, 0 < c → ∃ r : ℕ, 1 ≤ r ∧
      (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c * (r : ℝ) ^ 4) →
    QuasiIsometricToLattice G k →
    1 ≤ k ∧ k ≤ 3

theorem main : H1 → H2 → H3 → OMA.R_mo_510858_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 V _ G _ d v hc hd3 hd4 hdegree htrans _ hunim hvol
  have hsmall : ∀ c : ℝ, 0 < c → ∃ r : ℕ, 1 ≤ r ∧
      (({x : V | G.dist v x ≤ r} : Set V).ncard : ℝ) < c * (r : ℝ) ^ 4 := by
    obtain ⟨δ, hδ, hδvol⟩ := hvol
    intro c hcpos
    obtain ⟨r, hr, hvolr⟩ := hδvol c hcpos
    refine ⟨r, hr, hvolr.trans_le ?_⟩
    have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hpow := Real.rpow_le_rpow_of_exponent_le hrreal
      (show (4 : ℝ) - δ ≤ ↑(4 : ℕ) by norm_num; linarith)
    rw [Real.rpow_natCast] at hpow
    exact mul_le_mul_of_nonneg_left hpow hcpos.le
  obtain ⟨k, hk⟩ := h2 V G d v hc hd3 hd4 hdegree htrans hunim
    (h1 V G v hc hsmall)
  obtain ⟨hkpos, hkbound⟩ := h3 V G v k hc hsmall hk
  exact ⟨k, hkpos, hkbound, hk⟩

end OMA.R_mo_510858_R1_H2_R1_H1_R1_H2_R1
