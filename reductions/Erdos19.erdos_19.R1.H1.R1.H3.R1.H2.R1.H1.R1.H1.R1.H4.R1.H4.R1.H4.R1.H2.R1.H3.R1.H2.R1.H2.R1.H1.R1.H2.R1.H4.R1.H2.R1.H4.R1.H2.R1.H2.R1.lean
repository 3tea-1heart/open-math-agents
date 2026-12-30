import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Finite n=13 reduction for Erdos #19. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,3,2,2,1,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 2) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 2) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,3,2,2,1,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 2) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 3) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,3,2,2,1,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 2) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 6) → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,3,2,2,1,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 4) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 6) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hex
  obtain ⟨cb1, cb2, hcb1, hcb2, hmem⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hp0, hq0⟩ | ⟨hp1, hq1⟩ | ⟨hp2, hq2⟩ | ⟨hp3, hq3⟩
  · have hc1 : cb1 = 2 := Fin.ext hp0; have hc2 : cb2 = 2 := Fin.ext hq0; subst hc1; subst hc2
    exact h1 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2
  · have hc1 : cb1 = 2 := Fin.ext hp1; have hc2 : cb2 = 3 := Fin.ext hq1; subst hc1; subst hc2
    exact h2 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2
  · have hc1 : cb1 = 2 := Fin.ext hp2; have hc2 : cb2 = 4 := Fin.ext hq2; subst hc1; subst hc2
    let σ : Fin 7 ≃ Fin 7 := Equiv.swap (4 : Fin 7) 6
    have hsz' : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 (σ c)).card = [3,3,2,2,1,1,1].getD c.1 0 := fun c => by
      rw [hsz (σ c)]; fin_cases c <;> decide
    have hcb1' : ∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 (σ 2) := fun h => by rw [hcb1 h]; exact congrArg c7 (by decide)
    have hcb2' : ∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 (σ 6) := fun h => by rw [hcb2 h]; exact congrArg c7 (by decide)
    exact h3 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 (fun i => c7 (σ i)) (hc7_inj.comp σ.injective) hc3 hne_all hwsq hsz' hcb1' hcb2'
  · have hc1 : cb1 = 4 := Fin.ext hp3; have hc2 : cb2 = 5 := Fin.ext hq3; subst hc1; subst hc2
    let σ : Fin 7 ≃ Fin 7 := Equiv.swap (5 : Fin 7) 6
    have hsz' : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 (σ c)).card = [3,3,2,2,1,1,1].getD c.1 0 := fun c => by
      rw [hsz (σ c)]; fin_cases c <;> decide
    have hcb1' : ∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 (σ 4) := fun h => by rw [hcb1 h]; exact congrArg c7 (by decide)
    have hcb2' : ∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 (σ 6) := fun h => by rw [hcb2 h]; exact congrArg c7 (by decide)
    exact h4 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 (fun i => c7 (σ i)) (hc7_inj.comp σ.injective) hc3 hne_all hwsq hsz' hcb1' hcb2'

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
