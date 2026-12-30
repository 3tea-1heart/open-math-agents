import OMAReductions.R_wp_1_factorization_conjecture_R3

/-!
# Complete-Graph Circular 1-Factorization Discharge and Parity Split for the 1-Factorization Conjecture (`R3.H2`)

Unconditionally discharges:
- `n = 0` (empty edge set) and `n = 1` (impossible since `k ≥ 2 > 1`);
- `k ≥ 2 * n` (impossible by `G.degree_lt_card_verts`);
- `k = 2 * n - 1` (any `(2n-1)`-regular graph on `2n` vertices is properly `(2n-1)`-edge-colored by
  the explicit circular 1-factorization of `K_{2n}`: `s(a, b) ↦ (a + b) % (2n - 1)` on `{0..2n-2}`
  and `s(a, 2n-1) ↦ (2a) % (2n - 1)`).

Splits the remaining proper subgraphs (`2 ≤ n`, `k < 2 * n - 1`) into:
- `H1`: odd `n` (`3 ≤ n`, `n ≤ k < 2 * n - 1`);
- `H2`: even `n` (`2 ≤ n`, `n - 1 ≤ k < 2 * n - 1`).
-/

open SimpleGraph

namespace OMA.R_wp_1_factorization_conjecture_R3_H2_R2

private def pairColor (n : ℕ) (hn : 2 ≤ n) (a b : Fin (2 * n)) : Fin (2 * n - 1) :=
  if a.val < 2 * n - 1 ∧ b.val < 2 * n - 1 then
    ⟨(a.val + b.val) % (2 * n - 1), Nat.mod_lt _ (by omega)⟩
  else if a.val < 2 * n - 1 then
    ⟨(2 * a.val) % (2 * n - 1), Nat.mod_lt _ (by omega)⟩
  else if b.val < 2 * n - 1 then
    ⟨(2 * b.val) % (2 * n - 1), Nat.mod_lt _ (by omega)⟩
  else
    ⟨0, by omega⟩

private lemma pairColor_symm (n : ℕ) (hn : 2 ≤ n) (a b : Fin (2 * n)) :
    pairColor n hn a b = pairColor n hn b a := by
  unfold pairColor
  by_cases ha : a.val < 2 * n - 1 <;> by_cases hb : b.val < 2 * n - 1
  · simp [ha, hb, add_comm]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

private lemma coprime_two_odd (n : ℕ) (hn : 2 ≤ n) : Nat.Coprime 2 (2 * n - 1) := by
  rw [Nat.coprime_two_left]
  exact ⟨n - 1, by omega⟩

private lemma pairColor_injective_right (n : ℕ) (hn : 2 ≤ n) (u x y : Fin (2 * n))
    (hxu : x ≠ u) (hyu : y ≠ u) (heq : pairColor n hn u x = pairColor n hn u y) : x = y := by
  have hval : (pairColor n hn u x).val = (pairColor n hn u y).val := congrArg Fin.val heq
  unfold pairColor at hval
  by_cases hu : u.val < 2 * n - 1
  · by_cases hx : x.val < 2 * n - 1 <;> by_cases hy : y.val < 2 * n - 1
    · simp only [hu, hx, hy, and_self, ↓reduceIte] at hval
      have hmod : u.val + x.val ≡ u.val + y.val [MOD 2 * n - 1] := hval
      have hxy : x.val ≡ y.val [MOD 2 * n - 1] := Nat.ModEq.add_left_cancel' u.val hmod
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hxy hx hy)
    · simp only [hu, hx, hy, and_self, and_false, ↓reduceIte] at hval
      have hmod : u.val + x.val ≡ u.val + u.val [MOD 2 * n - 1] := by
        rw [two_mul u.val] at hval
        exact hval
      have hxu' : x.val ≡ u.val [MOD 2 * n - 1] := Nat.ModEq.add_left_cancel' u.val hmod
      exact absurd (Fin.ext (Nat.ModEq.eq_of_lt_of_lt hxu' hx hu)) hxu
    · simp only [hu, hx, hy, and_self, and_false, ↓reduceIte] at hval
      have hmod : u.val + u.val ≡ u.val + y.val [MOD 2 * n - 1] := by
        rw [two_mul u.val] at hval
        exact hval
      have huy' : u.val ≡ y.val [MOD 2 * n - 1] := Nat.ModEq.add_left_cancel' u.val hmod
      exact absurd (Fin.ext (Nat.ModEq.eq_of_lt_of_lt huy' hu hy)).symm hyu
    · exact Fin.ext (by omega)
  · have hx : x.val < 2 * n - 1 := by
      have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
      omega
    have hy : y.val < 2 * n - 1 := by
      have hne : y.val ≠ u.val := fun h => hyu (Fin.ext h)
      omega
    simp only [hu, hx, hy, false_and, ↓reduceIte] at hval
    have hmod : 2 * x.val ≡ 2 * y.val [MOD 2 * n - 1] := hval
    have hxy : x.val ≡ y.val [MOD 2 * n - 1] :=
      Nat.ModEq.cancel_left_of_coprime (coprime_two_odd n hn).symm hmod
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hxy hx hy)

private lemma circular_edge_coloring (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin (2 * n))) :
    Nonempty (G.lineGraph.Coloring (Fin (2 * n - 1))) := by
  let col : Sym2 (Fin (2 * n)) → Fin (2 * n - 1) :=
    Sym2.lift ⟨pairColor n hn, pairColor_symm n hn⟩
  refine ⟨SimpleGraph.Coloring.mk (fun e : G.edgeSet => col e.val) ?_⟩
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hadj heq
  rcases hadj with ⟨hne, hshared⟩
  obtain ⟨v, hv₁, hv₂⟩ := hshared
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := (G.mem_edgeSet.mp he₁).ne
      have hcd : c ≠ d := (G.mem_edgeSet.mp he₂).ne
      dsimp only at heq hv₁ hv₂ hne
      have heq' : pairColor n hn a b = pairColor n hn c d := heq
      rcases Sym2.mem_iff.mp hv₁ with hva | hvb <;>
        rcases Sym2.mem_iff.mp hv₂ with hvc | hvd
      · have hca : c = a := hvc.symm.trans hva
        subst hca
        have hbd : b = d := pairColor_injective_right n hn c b d hab.symm hcd.symm heq'
        exact hne (Subtype.ext (show s(c, b) = s(c, d) by rw [hbd]))
      · have hda : d = a := hvd.symm.trans hva
        subst hda
        have heq'' : pairColor n hn d b = pairColor n hn d c := heq'.trans (pairColor_symm n hn c d)
        have hbc : b = c := pairColor_injective_right n hn d b c hab.symm hcd heq''
        exact hne (Subtype.ext (show s(d, b) = s(c, d) by rw [hbc, Sym2.eq_swap]))
      · have hcb : c = b := hvc.symm.trans hvb
        subst hcb
        have heq'' : pairColor n hn c a = pairColor n hn c d := (pairColor_symm n hn a c).symm.trans heq'
        have had : a = d := pairColor_injective_right n hn c a d hab hcd.symm heq''
        exact hne (Subtype.ext (show s(a, c) = s(c, d) by rw [had, Sym2.eq_swap]))
      · have hdb : d = b := hvd.symm.trans hvb
        subst hdb
        have heq'' : pairColor n hn d a = pairColor n hn d c :=
          (pairColor_symm n hn a d).symm.trans (heq'.trans (pairColor_symm n hn c d))
        have hac : a = c := pairColor_injective_right n hn d a c hab hcd heq''
        exact hne (Subtype.ext (show s(a, d) = s(c, d) by rw [hac]))

/-- Odd `n` (`3 ≤ n`, `n ≤ k < 2 * n - 1`) regular Hamiltonian graphs on `2 * n` vertices. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → Odd n → n ≤ k → k < 2 * n - 1 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.IsHamiltonian → Nonempty (G.lineGraph.Coloring (Fin k))

/-- Even `n` (`2 ≤ n`, `2 ≤ k`, `n - 1 ≤ k < 2 * n - 1`) regular Hamiltonian graphs on `2 * n` vertices. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → Even n → 2 ≤ k → n - 1 ≤ k → k < 2 * n - 1 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.IsHamiltonian → Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R3.H2 := by
  intro h1 h2 n k hk2 hthresh G _ hreg hham
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨SimpleGraph.Coloring.mk (fun e => ⟨0, by omega⟩) ?_⟩
    rintro ⟨e, he⟩ _ _
    induction e using Sym2.ind with
    | _ a _ => exact Fin.elim0 a
  · have hn1 : 1 ≤ n := by omega
    have hdeg_lt : k < 2 * n := by
      have h0 := hreg ⟨0, by omega⟩
      have hlt := G.degree_lt_card_verts ⟨0, by omega⟩
      rw [Fintype.card_fin] at hlt
      omega
    have hn2 : 2 ≤ n := by omega
    by_cases hkn : k = 2 * n - 1
    · subst hkn
      exact circular_edge_coloring n hn2 G
    · have hklt : k < 2 * n - 1 := by omega
      rcases hthresh with ⟨hodd, hnk⟩ | ⟨hev, hnk⟩
      · have hn3 : 3 ≤ n := by
          rcases hodd with ⟨m, hm⟩
          omega
        exact h1 n k hn3 hodd hnk hklt G hreg hham
      · exact h2 n k hn2 hev hk2 hnk hklt G hreg hham

end OMA.R_wp_1_factorization_conjecture_R3_H2_R2
