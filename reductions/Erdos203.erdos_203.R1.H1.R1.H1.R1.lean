import OMAReductions.R_Erdos203_erdos_203_R1_H1_R1

/-
# Exact-Order Prime-Pool Covering Reduction for `Erdos203.erdos_203.R1.H1.R1.H1`

Reduces the surjective partition + Hall-matching frontier `Erdos203.erdos_203.R1.H1.R1.H1`
of Erdős Problem 203 by eliminating both the partition/surjectivity requirement and the global
Hall marriage condition unconditionally:

1. **Overlap-to-partition**: any finite family of congruence rectangles
   `x ≡ r_i [MOD a_i]`, `y ≡ s_i [MOD b_i]` (`a_i ∣ N`, `b_i ∣ N`) covering `Fin N × Fin N`
   induces a surjective partition `c : Fin N × Fin N → Fin n` on its active subset.
2. **Disjoint exact-order pools imply Hall's condition**: grouping candidate primes by their
   exact multiplicative order pair `(orderOf (2 : ZMod p), orderOf (3 : ZMod p))` makes the
   prime pools pairwise disjoint across distinct modulus pairs, so a simple per-modulus count
   bound `#{i | (a_i, b_i) = d} ≤ (pool d).card` automatically implies Hall's condition
   `s.card ≤ (s.biUnion t).card` for every subset `s`.

This splits `Erdos203.erdos_203.R1.H1.R1.H1` into two independent hypotheses:
- `H1`: Existence of an overlapping 2D congruence cover of `Fin N × Fin N` whose per-modulus
  multiplicity is bounded by exact-order prime pools `pool (d.1, d.2)`.
- `H2`: Elementary order-to-periodicity bridge in `ZMod p` for primes `p ∤ g`.
-/

namespace OMA.R_Erdos203_erdos_203_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Overlapping 2D congruence cover of `Fin N × Fin N` with per-modulus multiplicity bounded
by finite pools of primes having exact multiplicative orders `(d.1, d.2)` for bases `2` and `3`. -/
def H1 : Prop :=
  ∃ (N m : ℕ) (a b r s : Fin m → ℕ) (pool : ℕ × ℕ → Finset ℕ),
    0 < N ∧
    (∀ i : Fin m, a i ∣ N ∧ b i ∣ N) ∧
    (∀ x y : Fin N, ∃ i : Fin m, x.val ≡ r i [MOD a i] ∧ y.val ≡ s i [MOD b i]) ∧
    (∀ d : ℕ × ℕ,
      (Finset.univ.filter (fun i : Fin m => (a i, b i) = d)).card ≤ (pool d).card) ∧
    (∀ (d : ℕ × ℕ) (p : ℕ), p ∈ pool d →
      p.Prime ∧ ¬ p ∣ 6 ∧ orderOf (2 : ZMod p) = d.1 ∧ orderOf (3 : ZMod p) = d.2)

/-- Elementary order-to-periodicity bridge: if `p` is prime, `¬ p ∣ g`, `orderOf (g : ZMod p) = d`,
and `d ∣ N`, then `g ^ N ≡ 1 [MOD p]` and `u ≡ v [MOD d] → g ^ u ≡ g ^ v [MOD p]`. -/
def H2 : Prop :=
  ∀ (p g d N : ℕ), p.Prime → ¬ p ∣ g → orderOf (g : ZMod p) = d → d ∣ N →
    g ^ N ≡ 1 [MOD p] ∧ ∀ u v : ℕ, u ≡ v [MOD d] → g ^ u ≡ g ^ v [MOD p]

section Helpers

private lemma pool_disjoint (pool : ℕ × ℕ → Finset ℕ)
    (hpool : ∀ (d : ℕ × ℕ) (p : ℕ), p ∈ pool d →
      p.Prime ∧ ¬ p ∣ 6 ∧ orderOf (2 : ZMod p) = d.1 ∧ orderOf (3 : ZMod p) = d.2) :
    Pairwise (fun d1 d2 => Disjoint (pool d1) (pool d2)) := by
  intro d1 d2 hne
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := hpool d1 p hp1
  have h2 := hpool d2 p hp2
  exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))

private lemma hall_of_disjoint_pools {n m : ℕ} (e : Fin n → Fin m) (he : Function.Injective e)
    (ab : Fin m → ℕ × ℕ) (pool : ℕ × ℕ → Finset ℕ)
    (hdisj : Pairwise (fun d1 d2 => Disjoint (pool d1) (pool d2)))
    (hcap : ∀ d : ℕ × ℕ, (Finset.univ.filter (fun i : Fin m => ab i = d)).card ≤ (pool d).card)
    (s : Finset (Fin n)) :
    s.card ≤ (s.biUnion (fun j => pool (ab (e j)))).card := by
  let D : Finset (ℕ × ℕ) := s.image (fun j => ab (e j))
  have hfib : s.card = ∑ d ∈ D, (s.filter (fun j => ab (e j) = d)).card :=
    Finset.card_eq_sum_card_fiberwise (fun j hj => Finset.mem_image_of_mem _ hj)
  have hle : ∑ d ∈ D, (s.filter (fun j => ab (e j) = d)).card ≤ ∑ d ∈ D, (pool d).card := by
    refine Finset.sum_le_sum fun d _ => ?_
    calc (s.filter (fun j => ab (e j) = d)).card
        ≤ (Finset.univ.filter (fun i : Fin m => ab i = d)).card := by
          refine Finset.card_le_card_of_injOn e ?_ (fun j1 _ j2 _ h => he h)
          intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.2
      _ ≤ (pool d).card := hcap d
  have hbi : (D.biUnion pool).card = ∑ d ∈ D, (pool d).card :=
    Finset.card_biUnion (fun d1 _ d2 _ hne => hdisj hne)
  have heq : D.biUnion pool = s.biUnion (fun j => pool (ab (e j))) := by ext p; simp [D]
  rw [hfib, ← heq, hbi]
  exact hle

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos203_erdos_203_R1_H1_R1.H1 := by
  rintro ⟨N, m, a, b, r, s, pool, hN, hdvd, hcov, hcap, hpool⟩ hord
  let pick : Fin N × Fin N → Fin m := fun x => (hcov x.1 x.2).choose
  have hpick : ∀ x : Fin N × Fin N,
      x.1.val ≡ r (pick x) [MOD a (pick x)] ∧ x.2.val ≡ s (pick x) [MOD b (pick x)] :=
    fun x => (hcov x.1 x.2).choose_spec
  let S : Finset (Fin m) := Finset.univ.image pick
  let eqv : {i : Fin m // i ∈ S} ≃ Fin S.card := S.equivFin
  let c : Fin N × Fin N → Fin S.card :=
    fun x => eqv ⟨pick x, Finset.mem_image_of_mem pick (Finset.mem_univ x)⟩
  let e : Fin S.card → Fin m := fun j => (eqv.symm j).1
  have he : Function.Injective e := fun j1 j2 h => eqv.symm.injective (Subtype.ext h)
  have hc_surj : Function.Surjective c := by
    intro j
    rcases Finset.mem_image.mp (eqv.symm j).2 with ⟨x, _, hx⟩
    refine ⟨x, ?_⟩
    dsimp only [c]
    have hsub : (⟨pick x, Finset.mem_image_of_mem pick (Finset.mem_univ x)⟩ : {i // i ∈ S}) =
        eqv.symm j := Subtype.ext hx
    rw [hsub, Equiv.apply_symm_apply]
  have hpick_eq : ∀ x j, c x = j → pick x = e j := by
    intro x j hcx
    have h := congrArg eqv.symm hcx
    rw [Equiv.symm_apply_apply] at h
    exact congrArg Subtype.val h
  let t : Fin S.card → Finset ℕ := fun j => pool (a (e j), b (e j))
  refine ⟨N, S.card, c, t, hN, hc_surj,
    hall_of_disjoint_pools e he (fun i => (a i, b i)) pool (pool_disjoint pool hpool) hcap, ?_⟩
  intro j p hp_mem
  obtain ⟨hp, hp6, ho2, ho3⟩ := hpool (a (e j), b (e j)) p hp_mem
  have hp2 : ¬ p ∣ 2 := fun h => hp6 (dvd_trans h (by decide))
  have hp3 : ¬ p ∣ 3 := fun h => hp6 (dvd_trans h (by decide))
  obtain ⟨h2N, h2mod⟩ := hord p 2 (a (e j)) N hp hp2 ho2 (hdvd (e j)).1
  obtain ⟨h3N, h3mod⟩ := hord p 3 (b (e j)) N hp hp3 ho3 (hdvd (e j)).2
  refine ⟨hp, hp6, h2N, h3N, ?_⟩
  intro x y hcx hcy
  have hx := hpick x
  have hy := hpick y
  rw [hpick_eq x j hcx] at hx
  rw [hpick_eq y j hcy] at hy
  exact ⟨h2mod x.1.val y.1.val (hx.1.trans hy.1.symm),
    h3mod x.2.val y.2.val (hx.2.trans hy.2.symm)⟩

end OMA.R_Erdos203_erdos_203_R1_H1_R1_H1_R1
