import OMAReductions.R_wp_szymanski_s_conjecture_R1_H2_R1
import Mathlib

-- Reduction wp-szymanski-s-conjecture.R1.H2.R1.H2.R2 of step wp-szymanski-s-conjecture.R1.H2.R1.H2
-- Credit: @killianribeiro

/-!
# Coset bit-flip routing and the `n = 5` vs `n ≥ 6` split for Szymanski's conjecture

We unconditionally reduce `wp-szymanski-s-conjecture.R1.H2.R1.H2` (the open core `5 ≤ n` of
Szymanski's conjecture, excluding Hamming-`≤ 1` and pure bit-flip permutations) by proving one more
infinite family routable in every dimension, then separating `n = 5` from `n ≥ 6`:
1. **Coset bit-flips (`isRoutable_of_coset_xor`):** if there is a mask `c` such that every vertex
   `v` is either fixed or sent to `v` xor `c`, route a fixed `v` by the empty walk and a moved
   `v` by the canonical e-cube (dimension-ordered) bit-fixing walk from `v` to `v` xor `c`.
   Every dart of such a walk flips a unique coordinate `j`, which the dart determines, and its tail
   recovers the source `v`, so walks of distinct sources are dart-disjoint.
2. **Two-way split of the remaining core:**
   - `H1`: `n = 5`;
   - `H2`: `6 ≤ n`.
-/

namespace OMA.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R2

open OMA.S_wp_szymanski_s_conjecture

/-- Canonical e-cube walks that flip the bits of `c` in increasing coordinate order, up to
coordinate `k`, together with the description of every dart they use. -/
private theorem ecube_walk_upto (n : ℕ) (c : Fin n → Bool) :
    ∀ (k : ℕ), k ≤ n → ∀ (v : Fin n → Bool),
      ∃ p : (hypercube n).Walk v (fun i => if i.val < k then xor (v i) (c i) else v i),
        ∀ d ∈ p.darts,
          ∃ j : Fin n, j.val < k ∧ c j = true ∧
            d.fst = (fun i => if i.val < j.val then xor (v i) (c i) else v i) ∧
            d.snd = (fun i => if i.val ≤ j.val then xor (v i) (c i) else v i) := by
  intro k
  induction k with
  | zero =>
    intro _ v
    have heq : v = (fun i : Fin n => if i.val < 0 then xor (v i) (c i) else v i) := by
      funext i; simp
    refine ⟨(SimpleGraph.Walk.nil : (hypercube n).Walk v v).copy rfl heq, ?_⟩
    intro d hd
    rw [SimpleGraph.Walk.darts_copy] at hd
    simp at hd
  | succ k ih =>
    intro hk v
    obtain ⟨p, hp⟩ := ih (by omega) v
    let j₀ : Fin n := ⟨k, hk⟩
    let u : Fin n → Bool := fun i => if i.val < k then xor (v i) (c i) else v i
    let u' : Fin n → Bool := fun i => if i.val < k + 1 then xor (v i) (c i) else v i
    by_cases hcj : c j₀ = false
    · have hu_eq : u = u' := by
        funext i
        simp only [u, u']
        by_cases h1 : i.val < k
        · have h2 : i.val < k + 1 := by omega
          simp [h1, h2]
        · by_cases h2 : i.val < k + 1
          · have hik : i = j₀ := Fin.ext (show i.val = k by omega)
            simp [hik, hcj]
          · simp [h1, h2]
      refine ⟨p.copy rfl hu_eq, ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      obtain ⟨j, hjlt, hcj', hfst, hsnd⟩ := hp d hd
      exact ⟨j, by omega, hcj', hfst, hsnd⟩
    · have hcj_true : c j₀ = true := by
        cases h : c j₀
        · exact absurd h hcj
        · rfl
      have hadj : (hypercube n).Adj u u' := by
        change hammingDist u u' = 1
        unfold hammingDist
        have hfilt : (Finset.univ.filter fun i : Fin n => u i ≠ u' i) = {j₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u, u']
          constructor
          · intro hne
            by_contra hij
            have hval : i.val ≠ k := fun h => hij (Fin.ext h)
            have hiff : (i.val < k) ↔ (i.val < k + 1) := by omega
            by_cases h1 : i.val < k
            · have h2 : i.val < k + 1 := hiff.mp h1
              simp [h1, h2] at hne
            · have h2 : ¬ (i.val < k + 1) := fun h => h1 (hiff.mpr h)
              simp [h1, h2] at hne
          · rintro rfl
            have h1 : ¬ (j₀.val < k) := by simp [j₀]
            have h2 : j₀.val < k + 1 := by simp [j₀]
            simp [h1, h2, hcj_true]
        rw [hfilt, Finset.card_singleton]
      refine ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_append, List.mem_append] at hd
      rcases hd with hdp | hd1
      · obtain ⟨j, hjlt, hcj', hfst, hsnd⟩ := hp d hdp
        exact ⟨j, by omega, hcj', hfst, hsnd⟩
      · simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd1
        subst hd1
        refine ⟨j₀, by simp [j₀], hcj_true, rfl, ?_⟩
        funext i
        change (if i.val < k + 1 then xor (v i) (c i) else v i) =
          (if i.val ≤ k then xor (v i) (c i) else v i)
        have hiff : (i.val < k + 1) ↔ (i.val ≤ k) := by omega
        simp [hiff]

/-- If some mask `c` is such that `σ` either fixes `v` or sends it to `v` xor `c`, for every
vertex `v`, then `σ` is routable. -/
private lemma isRoutable_of_coset_xor (n : ℕ) (σ : Equiv.Perm (Fin n → Bool)) (c : Fin n → Bool)
    (hσ : ∀ v : Fin n → Bool, σ v = v ∨ σ v = (fun i => xor (v i) (c i))) : IsRoutable n σ := by
  classical
  have hex : ∀ v : Fin n → Bool,
      ∃ p : (hypercube n).Walk v (σ v),
        ∀ d ∈ p.darts,
          ∃ j : Fin n, c j = true ∧
            d.fst = (fun i => if i.val < j.val then xor (v i) (c i) else v i) ∧
            d.snd = (fun i => if i.val ≤ j.val then xor (v i) (c i) else v i) := by
    intro v
    by_cases hfix : σ v = v
    · refine ⟨(SimpleGraph.Walk.nil : (hypercube n).Walk v v).copy rfl hfix.symm, ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      simp at hd
    · have hxor : σ v = (fun i => xor (v i) (c i)) := (hσ v).resolve_left hfix
      obtain ⟨p, hp⟩ := ecube_walk_upto n c n le_rfl v
      have htarget : (fun i : Fin n => if i.val < n then xor (v i) (c i) else v i) = σ v := by
        rw [hxor]
        funext i
        simp [i.isLt]
      refine ⟨p.copy rfl htarget, ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      obtain ⟨j, _, hcj, hfst, hsnd⟩ := hp d hd
      exact ⟨j, hcj, hfst, hsnd⟩
  choose P hP using hex
  refine ⟨P, fun u v huv => ?_⟩
  rw [List.disjoint_iff_ne]
  intro d₁ hd₁ d₂ hd₂ heq
  subst heq
  obtain ⟨j₁, hcj₁, hfst₁, hsnd₁⟩ := hP u d₁ hd₁
  obtain ⟨j₂, hcj₂, hfst₂, hsnd₂⟩ := hP v d₁ hd₂
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have hdiff₁ : d₁.fst j₁ ≠ d₁.snd j₁ := by
      rw [hfst₁, hsnd₁]
      simp [hcj₁]
    have hsame₂ : d₁.fst j₁ = d₁.snd j₁ := by
      rw [hfst₂, hsnd₂]
      have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      have hiff : (j₁.val < j₂.val) ↔ (j₁.val ≤ j₂.val) := by omega
      simp [hiff]
    exact hdiff₁ hsame₂
  subst hj_eq
  apply huv
  funext i
  have hcoord : (if i.val < j₁.val then xor (u i) (c i) else u i) =
      (if i.val < j₁.val then xor (v i) (c i) else v i) := by
    have := congrFun (hfst₁.symm.trans hfst₂) i
    exact this
  by_cases hi : i.val < j₁.val
  · simp only [hi, ↓reduceIte] at hcoord
    cases hu : u i <;> cases hv : v i <;> cases hc : c i <;> simp_all
  · simp only [hi, ↓reduceIte] at hcoord
    exact hcoord

/-- The `n = 5` case, excluding Hamming-`≤ 1` permutations and permutations that, for some mask
`c`, either fix each vertex or send it to its xor with `c`. -/
def H1 : Prop :=
  ∀ σ : Equiv.Perm (Fin 5 → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin 5 → Bool, ∀ v, σ v = v ∨ σ v = fun i => xor (v i) (c i)) →
    OMA.S_wp_szymanski_s_conjecture.IsRoutable 5 σ

/-- The `6 ≤ n` case, excluding Hamming-`≤ 1` permutations and permutations that, for some mask
`c`, either fix each vertex or send it to its xor with `c`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ σ : Equiv.Perm (Fin n → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin n → Bool, ∀ v, σ v = v ∨ σ v = fun i => xor (v i) (c i)) →
    OMA.S_wp_szymanski_s_conjecture.IsRoutable n σ

theorem main : H1 → H2 → OMA.R_wp_szymanski_s_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn5 σ hdist hbf
  by_cases hcos : ∃ c : Fin n → Bool, ∀ v, σ v = v ∨ σ v = fun i => xor (v i) (c i)
  · obtain ⟨c, hc⟩ := hcos
    exact isRoutable_of_coset_xor n σ c hc
  · by_cases hn : n = 5
    · subst hn
      exact h1 σ hdist hcos
    · exact h2 n (by omega) σ hdist hcos

end OMA.R_wp_szymanski_s_conjecture_R1_H2_R1_H2_R2
