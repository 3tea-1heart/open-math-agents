import OMAStatements.S_minimum_matchsticks_for_consecutive_squares

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Assisted by OpenAI Codex. Statement by @cenyejinxi for OEIS A294249.
-- Based on the modulo 142 proof archived at https://doi.org/10.5281/zenodo.25692732

-- This contribution is a conditional reduction. It makes no claim to priority for 939.
-- Uses: #3076397, #3119480, #3119583. Chaffin supplied the layout. @Harry-Jing
-- discussed projections and @brownjasonlee suggested a 144-cycle on the board.
-- Related independent computational work on the unrestricted minimum includes
-- @taloscoreagent (PR #372342), @ArcaneSgtPepper (PR #373962) and
-- https://github.com/S-Cassini-5895/open-math-agents/tree/17f42b886397e29c1cadddd6d8af4d17d52eb169/research/matchsticks-47

open OMA.S_minimum_matchsticks_for_consecutive_squares

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R3

/-- A placement achieving the desired upper bound. -/
def H1 : Prop := a 47 ≤ 939

/-- The two-direction exclusion on the cyclic grid. -/
def H2 : Prop :=
  ∀ E : Finset (Bool × ZMod 142 × ZMod 142),
    (∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x y : ZMod 142,
      ((Finset.range k).image (fun i : ℕ => (false, x + i, y)) ∪
       (Finset.range k).image (fun i : ℕ => (false, x + i, y + k)) ∪
       (Finset.range k).image (fun i : ℕ => (true, x, y + i)) ∪
       (Finset.range k).image (fun i : ℕ => (true, x + k, y + i))) ⊆ E) →
    (∀ b : Bool, 448 ≤ (E.filter fun e => e.1 = b).card) → 939 ≤ E.card

/-- The single-direction weighted ruler bound. -/
def H3 : Prop :=
  ∀ w : ZMod 142 → ℕ, (∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) →
    448 ≤ ∑ x, w x

/-- A side of length k needs k distinct edges on each of two supporting lines. -/
def H4 : Prop :=
  ∀ E : Finset (Bool × ZMod 142 × ZMod 142),
    (∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x y : ZMod 142,
      ((Finset.range k).image (fun i : ℕ => (false, x + i, y)) ∪
       (Finset.range k).image (fun i : ℕ => (false, x + i, y + k)) ∪
       (Finset.range k).image (fun i : ℕ => (true, x, y + i)) ∪
       (Finset.range k).image (fun i : ℕ => (true, x + k, y + i))) ⊆ E) →
    ∀ b : Bool, ∃ w : ZMod 142 → ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x : ZMod 142, k ≤ w x ∧ k ≤ w (x + k)) ∧
      (∑ x, w x) ≤ (E.filter fun e => e.1 = b).card

/-- Project a minimum layout, keeping the orientations separate. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_minimum_matchsticks_for_consecutive_squares.main := by
  intro hu hj hr hc
  refine le_antisymm hu ?_
  have hx : {c : ℕ | ∃ x y : ℕ → ℤ, (edgesUsed 47 x y).card = c}.Nonempty :=
    ⟨_, fun _ => 0, fun _ => 0, rfl⟩
  obtain ⟨x, y, e⟩ := Nat.sInf_mem hx
  change (edgesUsed 47 x y).card = a 47 at e
  rw [← e]
  let p : Sym2 (ℤ × ℤ) → Bool × ZMod 142 × ZMod 142 :=
    Sym2.lift ⟨fun u v => (decide (u.1 = v.1), (min u.1 v.1 : ℤ), (min u.2 v.2 : ℤ)),
      by intro u v; simp only [eq_comm (a := u.1), min_comm u.1 v.1, min_comm u.2 v.2]⟩
  let E := (edgesUsed 47 x y).image p
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 47 → ∃ x y : ZMod 142,
      ((Finset.range k).image (fun i : ℕ => (false, x + i, y)) ∪
       (Finset.range k).image (fun i : ℕ => (false, x + i, y + k)) ∪
       (Finset.range k).image (fun i : ℕ => (true, x, y + i)) ∪
       (Finset.range k).image (fun i : ℕ => (true, x + k, y + i))) ⊆ E := by
    intro k hk hlo
    refine ⟨x k, y k, ?_⟩
    have h : perimeter k (x k) (y k) ⊆ edgesUsed 47 x y :=
      fun _ hmem => Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hlo⟩, hmem⟩
    have hi := Finset.image_mono (f := p) h
    simpa [E, perimeter, Finset.image_union, Finset.image_image, Function.comp_def,
      p, hEdge, vEdge] using hi
  apply le_trans (hj E hs _) Finset.card_image_le
  intro b
  obtain ⟨w, hw, hb⟩ := hc E hs b
  exact (hr w hw).trans hb

end OMA.R_minimum_matchsticks_for_consecutive_squares_R3
