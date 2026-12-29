import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1

open MeynielConjecture

private lemma sizes {n a b d K : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hd : 1 ≤ d) (hdb : 2*d ≤ b) (hK : 4 ≤ K) (hbad : K*n < b^2)
    (hsmall : a < n → (b-d)^2 ≤ K*a) :
    n < 4*a ∧ (n-a)^2 < d^2*n := by
  by_cases han : a < n
  · have hgap : (b-d)^2 * n < b^2 * a := by
      calc
        _ ≤ K*a*n := Nat.mul_le_mul_right _ (hsmall han)
        _ = K*n*a := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right hbad ha
    have hbd : b-d+d = b := by omega
    have hb : 0 < b := by omega
    constructor
    · apply Nat.lt_of_mul_lt_mul_left (a := b^2)
      have hu : b^2 ≤ (2*(b-d))^2 := Nat.pow_le_pow_left (by omega) _
      nlinarith only [Nat.mul_le_mul_right n hu, hgap]
    · have he : (n-a)*b < 2*d*n := by
        apply Nat.lt_of_mul_lt_mul_left (a := b)
        have hid : b*((n-a)*b) + b^2*a + d^2*n = (b-d)^2*n + b*(2*d*n) := by
          have hna : n-a+a = n := by omega
          have he : b*(2*d*n) = (b-d+d)*(2*d*n) := by rw [hbd]
          calc
            _ = b^2*((n-a)+a) + d^2*n := by ring
            _ = (b-d+d)^2*n + d^2*n := by rw [hna, hbd]
            _ = _ := by rw [he]; ring
        nlinarith only [hid, hgap, Nat.zero_le (d^2*n)]
      have hs := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
      have hl : 4*n ≤ b^2 := le_trans (Nat.mul_le_mul_right n hK) hbad.le
      apply Nat.lt_of_mul_lt_mul_left (a := 4*n)
      nlinarith only [Nat.mul_le_mul_left ((n-a)^2) hl, hs]
  · have : n-a = 0 := by omega
    rw [this, zero_pow (by decide : 2 ≠ 0)]
    exact ⟨by omega, by positivity⟩

/- A test reads a height that changes by at most one on each edge, then looks
up the vertex at that height along a walk with waiting allowed. Examples are
a constant and the projection onto a geodesic by distance from one end. -/

/- A family of subsets indexed by tuples. Each set avoids the closed
neighbourhoods of the tuple. Moving the tuple one step moves the set
by at most one in Hausdorff distance. -/

/- Simultaneous tracking. From evasion of d + m cops extract a single
family for d coordinates. Every test leaves a connected region on
which even m cops still fail. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ d m : ℕ, ¬ CopsWin G (d + m) →
    ∃ R : (Fin d → V) → Set V,
      ((∀ x r, r ∈ R x → ∀ i, ¬ Step G (x i) r) ∧
      (∀ x r, r ∈ R x → ∀ y, (∀ i, Step G (x i) (y i)) → ∃ z, Step G r z ∧ z ∈ R y)) ∧
      ∀ f : Fin d → V → V, (∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
        (∀ j, Step G (p j) (p (j+1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
        ∀ x, f i x = p (h x)) →
        ∃ s : Set V, s ⊆ {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)} ∧ (G.induce s).Connected ∧ ¬ CopsWin (G.induce s) m

/- Constant tests and distance projections recover both metric restrictions. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ R : (Fin 1 → V) → Set V,
        ((∀ x r, r ∈ R x → ∀ i, ¬ Step G (x i) r) ∧
        (∀ x r, r ∈ R x → ∀ y, (∀ i, Step G (x i) (y i)) → ∃ z, Step G r z ∧ z ∈ R y)) ∧
      ∀ f : Fin 1 → V → V, (∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
          (∀ j, Step G (p j) (p (j+1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
          ∀ x, f i x = p (h x)) →
        ∃ s : Set V, s ⊆ {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)} ∧ (G.induce s).Connected ∧
          Fintype.card V < 4 * s.ncard ∧ (Fintype.card V - s.ncard)^2 < 1^2 * Fintype.card V) →
    (∀ v : V, (G.neighborSet v).ncard ^ 2 < Fintype.card V) ∧
    (∀ u v : V, G.dist u v ^ 2 < Fintype.card V)

/- The open step is a static packing bound. It only concerns graphs with
large connected regions for EVERY choice of tests, even mixed tuples of
constant maps and geodesic projections. In particular any d such closed
neighbourhoods and paths together must leave a connected set missing fewer
than d times the square root of the order, and containing over a quarter of
the graph. This excludes sparse separators even in small diameter graphs.
No strategy or time horizon appears in this step. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v : V, (G.neighborSet v).ncard ^ 2 < Fintype.card V) →
    (∀ u v : V, G.dist u v ^ 2 < Fintype.card V) →
    ∀ b : ℕ, (∀ d : ℕ, 1 ≤ d → 2*d ≤ b →
      (∃ R : (Fin d → V) → Set V,
          ((∀ x r, r ∈ R x → ∀ i, ¬ Step G (x i) r) ∧
          (∀ x r, r ∈ R x → ∀ y, (∀ i, Step G (x i) (y i)) → ∃ z, Step G r z ∧ z ∈ R y)) ∧
        ∀ f : Fin d → V → V, (∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
            (∀ j, Step G (p j) (p (j+1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
            ∀ x, f i x = p (h x)) →
          ∃ s : Set V, s ⊆ {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)} ∧ (G.induce s).Connected ∧
            Fintype.card V < 4 * s.ncard ∧ (Fintype.card V - s.ncard)^2 < d^2 * Fintype.card V)) → b^2 ≤ K * Fintype.card V

theorem main : H1 → H2 → H3 → OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1.H2 := by
  rintro h1 h2 ⟨C, h3⟩
  let K := C+4
  have hK : 4 ≤ K := by unfold K; omega
  have bound : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → copNumber G ^ 2 ≤ K*n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro V _ G he hG
    classical
    have : Nonempty V := hG.nonempty
    have hn : 0 < n := he ▸ Fintype.card_pos
    by_contra! hbad
    let b := copNumber G
    have hb : 2 ≤ b := by
      change K*n < b^2 at hbad
      by_contra! ht
      have := Nat.pow_le_pow_left (show b ≤ 1 by omega) 2
      nlinarith
    let Dense (d : ℕ) : Prop :=
      ∃ R : (Fin d → V) → Set V,
            ((∀ x r, r ∈ R x → ∀ i, ¬ Step G (x i) r) ∧
            (∀ x r, r ∈ R x → ∀ y, (∀ i, Step G (x i) (y i)) → ∃ z, Step G r z ∧ z ∈ R y)) ∧
          ∀ f : Fin d → V → V, (∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
              (∀ j, Step G (p j) (p (j+1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
              ∀ x, f i x = p (h x)) →
            ∃ s : Set V, s ⊆ {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)} ∧ (G.induce s).Connected ∧
              Fintype.card V < 4 * s.ncard ∧ (Fintype.card V - s.ncard)^2 < d^2 * Fintype.card V
    have hdense : ∀ d : ℕ, 1 ≤ d → 2*d ≤ b → Dense d := by
      intro d hd hdb
      have hfail : ¬ CopsWin G (d + (b-d-1)) := by
        intro hw
        have : b ≤ d + (b-d-1) := Nat.sInf_le hw
        omega
      obtain ⟨R, hr, hf⟩ := h1 V G hG d _ hfail
      refine ⟨R, hr, fun f ht => ?_⟩
      obtain ⟨s, hs, hc, hw⟩ := hf f ht
      refine ⟨s, hs, hc, ?_⟩
      have : Nonempty s := hc.nonempty
      have he' : Fintype.card s = s.ncard := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
      rw [he, ← he']
      apply sizes hn Fintype.card_pos hd hdb hK hbad
      intro hlt
      have hle : b-d ≤ copNumber (G.induce s) := by
        by_contra! hlt'
        exact hw (R_MeynielConjecture_meyniel_conjecture_R1.copsWin_mono _
          (show copNumber (G.induce s) ≤ b-d-1 by omega)
          (R_MeynielConjecture_meyniel_conjecture_R1.copsWin_copNumber _))
      exact le_trans (Nat.pow_le_pow_left hle _) (ih _ hlt s _ rfl hc)
    obtain ⟨hdeg, hdist⟩ := h2 V G hG (hdense 1 le_rfl hb)
    have hu := h3 V G hG hdeg hdist b hdense
    rw [he] at hu
    exact (not_le_of_gt hbad) (le_trans hu (Nat.mul_le_mul_right n (Nat.le_add_right C 4)))
  refine ⟨K, by omega, ?_⟩
  intro N V _ G hG hn _ _
  exact le_trans (bound _ V G rfl hG) (Nat.mul_le_mul_left K hn)

end OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1
