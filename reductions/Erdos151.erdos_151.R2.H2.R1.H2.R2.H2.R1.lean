import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R2

-- Reduction Erdos151.erdos_151.R2.H2.R1.H2.R2.H2.R1 of step Erdos151.erdos_151.R2.H2.R1.H2.R2.H2
-- Credit: @ThatServerGuy
/-!
It suffices to switch the parity of a matching in a single vertex
link, with Hall's condition only on its complement. Complete the
partial matching once. The two completions then differ in sign, so
at least one gives an odd permutation relative to the prescribed
matching. An even cycle of that permutation gives the desired arrows.
-/
namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2_H2_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Equiv.Perm α),
    Equiv.Perm.sign σ = -1 → ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ → α,
      Set.InjOn p (Set.Iio (2*k)) ∧ p (2*k) = p 0 ∧ ∀ i < 2*k, p (i+1) = σ (p i)

def H2 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (_M : α ≃ β) (A : Finset α) (B : Finset β) (N : ↥A ≃ ↥B),
    (∀ X ⊆ Aᶜ, X.card ≤ (Bᶜ.filter fun y => ∃ x ∈ X, R x y).card) →
    ∃ K : α ≃ β, (∀ x : ↥A, K x.val = (N x).val) ∧ ∀ x ∉ A, R x (K x)

def H3 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (T : Finset (Finset (Fin m))),
    let E := fun t : Finset (Fin m) => t.sym2.filter (fun e => ¬ e.IsDiag)
    let F := T.biUnion E
    G.CliqueFree 4 → (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ e ∈ F, (T.filter (fun t => e ∈ E t)).card = 3) → T.Nonempty →
    ∃ (v : Fin m) (A : Finset ↥T) (B : Finset ↥F) (N : ↥A ≃ ↥B) (σ : Equiv.Perm ↥T),
      (∀ t ∈ A, v ∈ t.val) ∧ (∀ e ∈ B, v ∈ e.val) ∧
      Equiv.Perm.sign σ = -1 ∧ (∀ t ∉ A, σ t = t) ∧
      (∀ t : ↥A, (N t).val.val ∈ E t.val.val) ∧
      (∀ t ∈ A, ∃ h : σ t ∈ A, (N ⟨σ t,h⟩).val.val ∈ E t.val) ∧
      (∀ X ⊆ Aᶜ, X.card ≤ (Bᶜ.filter fun y => ∃ x ∈ X, y.val ∈ E x.val).card)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2.H2 := by
  intro cycle extend link m G T E free tri reg _ witness M _
  obtain ⟨D,dt,dn,_⟩ := witness
  obtain ⟨v,A,B,N,σ,_,_,sgn,fixed,base,other,hall⟩ :=
    link m G T free tri reg (dn.mono dt.1)
  obtain ⟨K,agrees,away⟩ := extend ↥T ↥(T.biUnion E) (fun t e => e.val ∈ E t.val) M A B N hall
  let ρ : Equiv.Perm ↥T := K.trans M.symm
  have eq (t : ↥T) : M (ρ t) = K t := M.apply_symm_apply (K t)
  have active (t : ↥T) : (K t).val ∈ E t.val := by
    by_cases ta : t ∈ A
    · rw [agrees ⟨t,ta⟩]
      exact base ⟨t,ta⟩
    exact away t ta
  have existsOdd : ∃ π : Equiv.Perm ↥T, Equiv.Perm.sign π = -1 ∧
      ∀ t : ↥T, (M (π t)).val ∈ E t.val := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with pos|neg
    · refine ⟨ρ * σ,by rw [map_mul,pos,one_mul,sgn],?_⟩
      intro t
      rw [Equiv.Perm.mul_apply,eq]
      by_cases ta : t ∈ A
      · obtain ⟨h,a⟩ := other t ta
        rw [agrees ⟨σ t,h⟩]
        exact a
      rw [fixed t ta]
      exact active t
    exact ⟨ρ,neg,fun t => by rw [eq]; exact active t⟩
  obtain ⟨π,neg,adj⟩ := existsOdd
  obtain ⟨k,hk,p,inj,close,step⟩ := cycle _ π neg
  refine ⟨k,hk,p,inj,close,?_⟩
  intro i hi
  rw [step i hi]
  exact adj (p i)

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2_H2_R1
