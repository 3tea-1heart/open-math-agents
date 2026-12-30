import OMAReductions.R_arxiv_2003_09162_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @kumagi
/-!
# Vertex scores for the boundary case of the critical graph conjecture
Li, Ma, Shi, Wang and Wu, arXiv:2003.09162, Conjecture 1.3.
A matching from score slots to edges gives the orientation. Only
inequalities on sets of at most half the vertices have to be checked.
-/
namespace OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1_H2_R1
open Finset
open scoped Classical

section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V)

private theorem realize (d : V → ℕ) (total : ∑ v, d v = Fintype.card E)
    (cuts : ∀ S : Finset V, 2 * #S ≤ Fintype.card V →
      #(univ.filter fun i => t i ∈ S ∧ h i ∈ S) ≤ ∑ v ∈ S, d v ∧
      ∑ v ∈ S, d v ≤ #(univ.filter fun i => t i ∈ S ∨ h i ∈ S)) :
    ∃ b : E → V, (∀ i, t i = b i ∨ h i = b i) ∧
      ∀ v, ∑ i, (if b i = v then 1 else 0 : ℕ) = d v := by
  have upper : ∀ S : Finset V,
      ∑ v ∈ S, d v ≤ #(univ.filter fun i => t i ∈ S ∨ h i ∈ S) := by
    intro S
    by_cases hs : 2 * #S ≤ Fintype.card V
    · exact (cuts S hs).2
    have sizes := card_add_card_compl S
    have hc := (cuts Sᶜ (by omega)).1
    have split := sum_add_sum_compl S d
    have ee := card_filter_add_card_filter_not (s := univ)
      (fun i => t i ∈ S ∨ h i ∈ S)
    simp only [not_or, card_univ] at ee
    simp only [mem_compl] at hc
    omega
  let N := fun z : Σ v, Fin (d v) => univ.filter fun i => t i = z.1 ∨ h i = z.1
  have hall : ∀ A, #A ≤ #(A.biUnion N) := by
    intro A
    let S := A.image Sigma.fst
    have inc : A ⊆ S.sigma (fun v => (univ : Finset (Fin (d v)))) := by
      intro z hz
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩
    have lim := card_le_card inc
    rw [card_sigma] at lim
    simp only [card_univ, Fintype.card_fin] at lim
    refine lim.trans ((upper S).trans (card_le_card ?_))
    intro i hi
    rcases (mem_filter.mp hi).2 with l|r
    · obtain ⟨z,hz,eq⟩ := mem_image.mp l
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _, Or.inl eq.symm⟩⟩
    · obtain ⟨z,hz,eq⟩ := mem_image.mp r
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _, Or.inr eq.symm⟩⟩
  obtain ⟨f,hf,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [Fintype.card_sigma, total]⟩
  let e := Equiv.ofBijective f bij
  refine ⟨fun i => (e.symm i).1,?_,?_⟩
  · intro i
    have ok : e (e.symm i) ∈ N (e.symm i) := hit _
    rw [Equiv.apply_symm_apply] at ok
    exact (mem_filter.mp ok).2
  · intro v
    rw [← e.sum_comp (fun i => if (e.symm i).1 = v then (1 : ℕ) else 0), Fintype.sum_sigma]
    simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem balance (W : Finset E) (o : E → Bool) (b : E → V)
    (hb : ∀ i, b i = if o i then h i else t i) (v : V) :
    (∑ i ∈ W, ((if h i = v then (if o i then (1:ℤ) else -1) else 0) -
        (if t i = v then (if o i then (1:ℤ) else -1) else 0))) =
      2 * (↑(∑ i ∈ W, (if b i = v then 1 else 0 : ℕ)) : ℤ) -
        (∑ i ∈ W, ((if h i = v then (1:ℤ) else 0) + (if t i = v then 1 else 0))) := by
  rw [Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hb]
  cases hi : o i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] in
private theorem necessary (W : Finset E) (o : E → Bool)
    (ok : ∀ v, 3 ∣ ∑ i ∈ W,
      ((if h i = v then (if o i then (1:ℤ) else -1) else 0) -
       (if t i = v then (if o i then (1:ℤ) else -1) else 0))) :
    ∃ d : V → ℕ, ∑ v, d v = #W ∧
      (∀ v, (3:ℤ) ∣ 2 * (d v : ℤ) -
        ∑ i ∈ W, ((if h i = v then (1:ℤ) else 0) + (if t i = v then 1 else 0))) ∧
      ∀ S : Finset V, 2 * #S ≤ Fintype.card V →
        #(W.filter fun i => t i ∈ S ∧ h i ∈ S) ≤ ∑ v ∈ S, d v ∧
        ∑ v ∈ S, d v ≤ #(W.filter fun i => t i ∈ S ∨ h i ∈ S) := by
  let b := fun i => if o i then h i else t i
  let d := fun v => ∑ i ∈ W, (if b i = v then 1 else 0 : ℕ)
  have count (S : Finset V) : ∑ v ∈ S, d v = #(W.filter fun i => b i ∈ S) := by
    unfold d
    rw [sum_comm, card_filter]
    simp
  refine ⟨d,by simp [count],?_,?_⟩
  · intro v
    rw [← balance t h W o b (fun _ => rfl) v]
    exact ok v
  · intro S _
    rw [count]
    constructor
    · apply card_le_card
      intro i hi
      obtain ⟨wi,l,r⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨wi,by unfold b; split <;> assumption⟩
    · apply card_le_card
      intro i hi
      obtain ⟨wi,bi⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨wi,?_⟩
      unfold b at bi
      split at bi
      · exact Or.inr bi
      · exact Or.inl bi

end


/-- In a minimal failed test every vertex is necessary, so we need only
check lower and upper bounds separately on sets passing the corresponding
strict test at every vertex. -/
private theorem prune {V : Type} [DecidableEq V] (n : ℕ)
    (d : V → ℕ) (L U : Finset V → ℕ)
    (test : ∀ S, 2 * #S ≤ n →
      ((∀ v ∈ S, L (S.erase v) + d v < L S) → L S ≤ ∑ v ∈ S, d v) ∧
      ((∀ v ∈ S, U S < U (S.erase v) + d v) → ∑ v ∈ S, d v ≤ U S)) :
    ∀ S, 2 * #S ≤ n → L S ≤ ∑ v ∈ S, d v ∧ ∑ v ∈ S, d v ≤ U S := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro small
    have prev (v) (hv : v ∈ S) := ih _ (erase_ssubset hv)
      (by have := card_le_card (erase_subset v S); omega)
    constructor
    · by_contra! bad
      refine bad.not_ge ((test S small).1 ?_)
      intro v hv
      have := (prev v hv).1
      have eq := sum_erase_add _ d hv
      omega
    · by_contra! bad
      refine bad.not_ge ((test S small).2 ?_)
      intro v hv
      have := (prev v hv).2
      have eq := sum_erase_add _ d hv
      omega

/-- Orders with all subset tests of size at most four. -/
def H1 : Prop :=
  ∀ n m : ℕ, 7 ≤ n → n ≤ 9 → m = 3 * n - 7 → m ≤ n.choose 2 →
    ∀ t h : Fin m → Fin n, (∀ e, t e ≠ h e) → Function.Injective (fun e => s(t e, h e)) →
    let feasible := fun W : Finset (Fin m) =>
      ∃ d : Fin n → ℕ, ∑ v, d v = #W ∧
        (∀ v, (3:ℤ) ∣ 2 * (d v : ℤ) -
          ∑ i ∈ W, ((if h i = v then (1:ℤ) else 0) + (if t i = v then 1 else 0))) ∧
        let L := fun S : Finset (Fin n) => #(W.filter fun i => t i ∈ S ∧ h i ∈ S)
        let U := fun S : Finset (Fin n) => #(W.filter fun i => t i ∈ S ∨ h i ∈ S)
        ∀ S, 2 * #S ≤ n →
          ((∀ v ∈ S, L (S.erase v) + d v < L S) → L S ≤ ∑ v ∈ S, d v) ∧
          ((∀ v ∈ S, U S < U (S.erase v) + d v) → ∑ v ∈ S, d v ≤ U S)
    (∀ e, feasible (univ.erase e)) → feasible univ

/-- Orders requiring tests of size five or six as well. -/
def H2 : Prop :=
  ∀ n m : ℕ, 10 ≤ n → n ≤ 12 → m = 3 * n - 7 → m ≤ n.choose 2 →
    ∀ t h : Fin m → Fin n, (∀ e, t e ≠ h e) → Function.Injective (fun e => s(t e, h e)) →
    let feasible := fun W : Finset (Fin m) =>
      ∃ d : Fin n → ℕ, ∑ v, d v = #W ∧
        (∀ v, (3:ℤ) ∣ 2 * (d v : ℤ) -
          ∑ i ∈ W, ((if h i = v then (1:ℤ) else 0) + (if t i = v then 1 else 0))) ∧
        let L := fun S : Finset (Fin n) => #(W.filter fun i => t i ∈ S ∧ h i ∈ S)
        let U := fun S : Finset (Fin n) => #(W.filter fun i => t i ∈ S ∨ h i ∈ S)
        ∀ S, 2 * #S ≤ n →
          ((∀ v ∈ S, L (S.erase v) + d v < L S) → L S ≤ ∑ v ∈ S, d v) ∧
          ((∀ v ∈ S, U S < U (S.erase v) + d v) → ∑ v ∈ S, d v ≤ U S)
    (∀ e, feasible (univ.erase e)) → feasible univ

theorem main : H1 → H2 → OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1.H2 := by
  intro small large n m lo hi eq lim t h loops simple delete
  have anyOrder : ∀ n m : ℕ, 7 ≤ n → n ≤ 12 → m = 3 * n - 7 → m ≤ n.choose 2 →
    ∀ t h : Fin m → Fin n, (∀ e, t e ≠ h e) → Function.Injective (fun e => s(t e, h e)) →
    let feasible := fun W : Finset (Fin m) =>
      ∃ d : Fin n → ℕ, ∑ v, d v = #W ∧
        (∀ v, (3:ℤ) ∣ 2 * (d v : ℤ) -
          ∑ i ∈ W, ((if h i = v then (1:ℤ) else 0) + (if t i = v then 1 else 0))) ∧
        let L := fun S : Finset (Fin n) => #(W.filter fun i => t i ∈ S ∧ h i ∈ S)
        let U := fun S : Finset (Fin n) => #(W.filter fun i => t i ∈ S ∨ h i ∈ S)
        ∀ S, 2 * #S ≤ n →
          ((∀ v ∈ S, L (S.erase v) + d v < L S) → L S ≤ ∑ v ∈ S, d v) ∧
          ((∀ v ∈ S, U S < U (S.erase v) + d v) → ∑ v ∈ S, d v ≤ U S)
    (∀ e, feasible (univ.erase e)) → feasible univ := by
    intro a b ha hb
    by_cases c : a ≤ 9
    · exact small a b ha c
    · exact large a b (by omega) hb
  obtain ⟨d,tot,modulo,cuts⟩ := anyOrder n m lo hi eq lim t h loops simple (by
    intro e
    obtain ⟨o,ho⟩ := delete e
    suffices ok : ∀ v, 3 ∣ ∑ i ∈ univ.erase e,
        ((if h i = v then (if o i then (1:ℤ) else -1) else 0) -
         (if t i = v then (if o i then (1:ℤ) else -1) else 0)) by
      obtain ⟨d,ds,dm,dc⟩ := necessary t h (univ.erase e) o ok
      simp only [Fintype.card_fin] at dc
      exact ⟨d,ds,dm,fun S hs => ⟨fun _ => (dc S hs).1,fun _ => (dc S hs).2⟩⟩
    intro v
    specialize ho v
    rw [show (univ.erase e) = univ.filter (fun i => e ≠ i) by
      ext i; simp [ne_comm], sum_filter]
    convert ho using 1
    apply sum_congr rfl
    intro i _
    by_cases ei : e = i <;> simp [ei])
  rw [card_univ] at tot
  obtain ⟨b,be,bd⟩ := realize t h d tot (by
    simp only [Fintype.card_fin]
    exact prune n d _ _ cuts)
  let o : Fin m → Bool := fun i => decide (h i = b i)
  have hb : ∀ i, b i = if o i then h i else t i := by
    intro i
    rcases be i with et|eh
    · by_cases a : h i = b i
      · simp [o,a]
      · simp [o,a,et]
    · simp [o,eh]
  refine ⟨o,?_⟩
  intro v
  rw [balance t h univ o b hb, bd]
  exact modulo v

end OMA.R_arxiv_2003_09162_R2_H1_R1_H1_R1_H2_R1
