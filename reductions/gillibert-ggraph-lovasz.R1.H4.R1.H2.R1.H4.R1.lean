import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1

/-- Prime-power systems and nilpotent systems of prime order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) → 3 ≤ Nat.card S → Nat.card S < 2 * r →
    (((∃ K : Subgroup G, (∃ p : ℕ, p.Prime ∧ IsPGroup p K) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) ∨
    (∃ (s : S) (p n : ℕ), p.Prime ∧ Nat.card (Cycles (s : G)) = p^n ∧ ¬ p ∣ r) ∨
    (Group.IsNilpotent G ∧ r.Prime ∧ ((∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) ∨
      ((∀ s : S, (s:G) ∉ frattini G) ∧
      (∀ b : S, ∀ X : Set S, X.Nonempty → b ∉ X → X.ncard + r ≤ Nat.card S →
       ¬∀ L : Subgroup G, (b:G) ∈ L → (∀ t ∈ X, (t:G) ∈ L) → L = ⊤))))) ∨
     ¬(∀ a : S, ∀ p n : ℕ, p.Prime → Nat.card (Cycles (a:G)) = p^n →
      (¬∃ m : ℕ, Nat.card S = p^m) ∧
      (Nat.card S ≤ p →
        (¬∀ u v : Vertex G S, ∃ f : gGraph G S ≃g gGraph G S, f u = v ∧
          ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1) ∧
        (¬∀ s t : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
          (x ∈ Subgroup.zpowers (s:G) ↔ φ x ∈ Subgroup.zpowers (t:G)))) ∧
      (Nat.card S = 3 → 3 ≤ p →
        (∀ x y u v : Vertex G S, (gGraph G S).Adj x y → (gGraph G S).Adj u v →
          ∃ f : gGraph G S ≃g gGraph G S, f x = u ∧ f y = v) ∧
        (r = p → ¬Group.IsSolvable (gGraph G S ≃g gGraph G S)) ∧
        (r.Prime → ∀ u v w : Vertex G S, (gGraph G S).Adj u v → (gGraph G S).Adj v w →
          (gGraph G S).Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2)) ∧
      (Nat.card S < p → r = p → Group.IsSolvable (gGraph G S ≃g gGraph G S) →
        ¬∀ u v w : Vertex G S, (gGraph G S).Adj u v → (gGraph G S).Adj v w →
          (gGraph G S).Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2))) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Low-order symmetry, cyclic derived groups, triple exceptions and spare generators. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    (∀ s : S, orderOf (s : G) = r) →
    3 ≤ Nat.card S →
    (((4 ≤ Nat.card S ∧ ∃ x, {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard = 2) ∨
    (Nat.card S = 3 ∧ ((∃ a b : S, a ≠ b ∧
      (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
      (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)) ∨
    (r = 3 ∧ ∃ u v w : Vertex G S, (gGraph G S).Adj u v ∧ (gGraph G S).Adj v w ∧
      (gGraph G S).Adj w u ∧ ¬∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
        Quotient.mk _ x = w.2)))) ∨
    (Group.IsNilpotent G ∧
     let Z := fun s : S => Subgroup.zpowers (s:G)
     let k := Nat.card S
     let pal := ∀ u v : Vertex G S, ∃ f : gGraph G S ≃g gGraph G S, f u = v ∧
       ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1
     (k=3 ∧ ¬4 ∣ r ∧ pal) ∨
     ((∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) ∧
       ((∀ C : Subgroup G, C.Characteristic → ∀ s t : S, Nat.card ↥(C ⊓ Z s) = Nat.card ↥(C ⊓ Z t)) ∨
        (∀ s t : S, ∃ (τ : Equiv.Perm S) (f : Equiv.Perm (Vertex G S)), τ s = t ∧
          ∀ x : G, ∃ y : G, ∀ u : S, f ⟨u,Quotient.mk _ x⟩ = ⟨τ u,Quotient.mk _ y⟩) ∨
        (pal ∧ (k ≤ 5 ∨ Squarefree r))))) ∨
    (∃ q : ℕ, q.Prime ∧ IsCyclic (commutator G) ∧ IsPGroup q (commutator G) ∧
      ((r.Prime ∧ r ≠ q ∧ Nat.card S ≤ r+1) ∨
       (Nat.card S = 3 ∧ ¬2 ∣ r) ∨
       ((∀ p : ℕ, p.Prime → p ∣ r → Nat.card S ≤ p) ∧
        (∀ s : S, Disjoint (Subgroup.zpowers (s:G)) (commutator G))))) ∨
    (r.Prime ∧ IsPGroup r G ∧ ∃ (d : ℕ) (D : Set G), 2 ≤ d ∧ d < r ∧
     Subgroup.closure D = ⊤ ∧ D.ncard ≤ d ∧
     d + r ≤ {s : S | (s:G) ∉ frattini G}.ncard)) →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

/-- Pairwise disjoint nonpermuting triples. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    let Γ := gGraph G S
    let V := Vertex G S
    let Z := fun s : S => Subgroup.zpowers (s:G)
    let k := Nat.card S
    Γ.Connected → IsVertexTransitive Γ →
    (∀ s : S, orderOf (s : G) = r) → k = 3 → 3 ≤ r →
    Subgroup.closure S = ⊤ → Function.Injective (fun s : S => Z s) →
    (∀ x, {y | Γ.neighborSet y = Γ.neighborSet x}.ncard < 3) →
    (∀ a b : S, a ≠ b → Z a ⊓ Z b = ⊥) →
    (¬ ((∃ K : Subgroup G, (∃ p : ℕ, p.Prime ∧ IsPGroup p K) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Z a) ∨
    (∃ (s : S) (p n : ℕ), p.Prime ∧ Nat.card (Cycles (s : G)) = p^n ∧ ¬ p ∣ r) ∨
    (Group.IsNilpotent G ∧ r.Prime ∧ ((∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) ∨
      ((∀ s : S, (s:G) ∉ frattini G) ∧
      (∀ b : S, ∀ X : Set S, X.Nonempty → b ∉ X → X.ncard + r ≤ k →
       ¬∀ L : Subgroup G, (b:G) ∈ L → (∀ t ∈ X, (t:G) ∈ L) → L = ⊤)))))) →
    (¬ ((∃ a b : S, a ≠ b ∧
      (Z a : Set G) * (Z b : Set G) =
      (Z b : Set G) * (Z a : Set G)) ∨
    (r = 3 ∧ ∃ u v w : V, Γ.Adj u v ∧ Γ.Adj v w ∧
      Γ.Adj w u ∧ ¬∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
        Quotient.mk _ x = w.2))) →
    (∀ a : S, ∀ p n : ℕ, p.Prime → Nat.card (Cycles (a:G)) = p^n → 3 ≤ p →
      p ≠ 3 ∧ (∀ x y u v : V, Γ.Adj x y → Γ.Adj u v →
        ∃ f : Γ ≃g Γ, f x = u ∧ f y = v) ∧
      (r = p → ¬Group.IsSolvable (Γ ≃g Γ)) ∧
      (r.Prime → ∀ u v w : V, Γ.Adj u v → Γ.Adj v w →
        Γ.Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
        Quotient.mk _ x = w.2)) →
    (Group.IsNilpotent G → (∀ u v : V, ∃ f : Γ ≃g Γ, f u = v ∧ ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1) → 4 ∣ r) →
    (∀ q : ℕ, q.Prime → IsCyclic (commutator G) → IsPGroup q (commutator G) →
      2 ∣ r) →
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian

/-- Remaining systems with four or more distinct cyclic subgroups. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (r : ℕ),
    let Γ := gGraph G S
    let V := Vertex G S
    let Z := fun s : S => Subgroup.zpowers (s:G)
    let k := Nat.card S
    let C := commutator G
    let pal := ∀ u v : V, ∃ f : Γ ≃g Γ, f u = v ∧ ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1
    Γ.Connected → IsVertexTransitive Γ →
    (∀ s : S, orderOf (s:G) = r) → 4 ≤ k → 3 ≤ r →
    k < 81 → 2*k < 3*r →
    Function.Injective Z →
    (∀ x, {y | Γ.neighborSet y = Γ.neighborSet x}.ncard < 2) →
    ((¬ ∃ K : Subgroup G, (∀ x ∈ K, ∀ y ∈ K, x*y = y*x) ∧
        ∀ s x, ∃! k : K, x*(k:G)⁻¹ ∈ Z s) ∧
      (∀ σ : Equiv.Perm S, σ.IsCycleOn Set.univ → ∀ b : S, ∃ s : S, s ≠ b ∧
        (Z s : Set G) * (Z (σ s) : Set G) ≠
        (Z (σ s) : Set G) * (Z s : Set G))) →
    (¬ ((∃ K : Subgroup G, (∃ p : ℕ, p.Prime ∧ IsPGroup p K) ∧
      ∀ a x, ∃! k : K, x*(k:G)⁻¹ ∈ Z a) ∨
    (∃ (s : S) (p n : ℕ), p.Prime ∧ Nat.card (Cycles (s:G)) = p^n ∧ ¬ p ∣ r) ∨
    (Group.IsNilpotent G ∧ r.Prime ∧ ((∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) ∨
      ((∀ s : S, (s:G) ∉ frattini G) ∧
      (∀ b : S, ∀ X : Set S, X.Nonempty → b ∉ X → X.ncard + r ≤ k →
       ¬∀ L : Subgroup G, (b:G) ∈ L → (∀ t ∈ X, (t:G) ∈ L) → L = ⊤)))))) →
    (∀ a : S, ∀ p n : ℕ, p.Prime → Nat.card (Cycles (a:G)) = p^n →
      (¬∃ m : ℕ, k = p^m) ∧
      (k ≤ p →
        ¬pal ∧
        (¬∀ s t : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
          (x ∈ Z s ↔ φ x ∈ Z t))) ∧
      (k < p → r = p → Group.IsSolvable (Γ ≃g Γ) →
        ¬∀ u v w : V, Γ.Adj u v → Γ.Adj v w →
          Γ.Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2)) →
    (Group.IsNilpotent G → k ≤ 5 → pal →
      ¬∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) →
    (∀ q : ℕ, q.Prime → IsCyclic C → IsPGroup q C →
      (r.Prime → k ≤ r+1 → r=q) ∧
      ((∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) → ¬∀ s : S, Disjoint (Z s) C)) →
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1.H4 := by
  intro prime triple hard wider G grp fin S r big k bound size ord gen hc vt inj sep disj many
  by_cases regular :
    (∀ a : S, ∀ p n : ℕ, p.Prime → Nat.card (Cycles (a:G)) = p^n →
      (¬∃ m : ℕ, Nat.card S = p^m) ∧
      (Nat.card S ≤ p →
        (¬∀ u v : Vertex G S, ∃ f : gGraph G S ≃g gGraph G S, f u = v ∧
          ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1) ∧
        (¬∀ s t : S, ∃ φ : MulAut G, ∀ x : G, (∃ i : ℕ, x ^ (p^i) = 1) →
          (x ∈ Subgroup.zpowers (s:G) ↔ φ x ∈ Subgroup.zpowers (t:G)))) ∧
      (Nat.card S = 3 → 3 ≤ p →
        (∀ x y u v : Vertex G S, (gGraph G S).Adj x y → (gGraph G S).Adj u v →
          ∃ f : gGraph G S ≃g gGraph G S, f x = u ∧ f y = v) ∧
        (r = p → ¬Group.IsSolvable (gGraph G S ≃g gGraph G S)) ∧
        (r.Prime → ∀ u v w : Vertex G S, (gGraph G S).Adj u v → (gGraph G S).Adj v w →
          (gGraph G S).Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2)) ∧
      (Nat.card S < p → r = p → Group.IsSolvable (gGraph G S ≃g gGraph G S) →
        ¬∀ u v w : Vertex G S, (gGraph G S).Adj u v → (gGraph G S).Adj v w →
          (gGraph G S).Adj w u → ∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
          Quotient.mk _ x = w.2))
  case neg => exact prime G S r hc vt ord k (by omega) (.inr regular)
  by_cases p : (∃ K : Subgroup G, (∃ p : ℕ, p.Prime ∧ IsPGroup p K) ∧
      ∀ a : S, ∀ x : G, ∃! k : K, x * (k : G)⁻¹ ∈ Subgroup.zpowers (a : G)) ∨
    (∃ (s : S) (p n : ℕ), p.Prime ∧ Nat.card (Cycles (s : G)) = p^n ∧ ¬ p ∣ r) ∨
    (Group.IsNilpotent G ∧ r.Prime ∧ ((∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) ∨
      ((∀ s : S, (s:G) ∉ frattini G) ∧
      (∀ b : S, ∀ X : Set S, X.Nonempty → b ∉ X → X.ncard + r ≤ Nat.card S →
       ¬∀ L : Subgroup G, (b:G) ∈ L → (∀ t ∈ X, (t:G) ∈ L) → L = ⊤))))
  · exact prime G S r hc vt ord k (by omega) (.inl p)
  by_cases nil : (Group.IsNilpotent G ∧
     let Z := fun s : S => Subgroup.zpowers (s:G)
     let k := Nat.card S
     let pal := ∀ u v : Vertex G S, ∃ f : gGraph G S ≃g gGraph G S, f u = v ∧
       ∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1
     (k=3 ∧ ¬4 ∣ r ∧ pal) ∨
     ((∀ p : ℕ, p.Prime → p ∣ r → k ≤ p) ∧
       ((∀ C : Subgroup G, C.Characteristic → ∀ s t : S, Nat.card ↥(C ⊓ Z s) = Nat.card ↥(C ⊓ Z t)) ∨
        (∀ s t : S, ∃ (τ : Equiv.Perm S) (f : Equiv.Perm (Vertex G S)), τ s = t ∧
          ∀ x : G, ∃ y : G, ∀ u : S, f ⟨u,Quotient.mk _ x⟩ = ⟨τ u,Quotient.mk _ y⟩) ∨
        (pal ∧ (k ≤ 5 ∨ Squarefree r)))))
  · exact triple G S r hc vt ord k (.inr (.inl nil))
  by_cases cyclic : (∃ q : ℕ, q.Prime ∧ IsCyclic (commutator G) ∧ IsPGroup q (commutator G) ∧
      ((r.Prime ∧ r ≠ q ∧ Nat.card S ≤ r+1) ∨
       (Nat.card S = 3 ∧ ¬2 ∣ r) ∨
       ((∀ p : ℕ, p.Prime → p ∣ r → Nat.card S ≤ p) ∧
        (∀ s : S, Disjoint (Subgroup.zpowers (s:G)) (commutator G)))))
  · exact triple G S r hc vt ord k (.inr (.inr (.inl cyclic)))
  by_cases spare : (r.Prime ∧ IsPGroup r G ∧ ∃ (d : ℕ) (D : Set G), 2 ≤ d ∧ d < r ∧
     Subgroup.closure D = ⊤ ∧ D.ncard ≤ d ∧
     d + r ≤ {s : S | (s:G) ∉ frattini G}.ncard)
  · exact triple G S r hc vt ord k (.inr (.inr (.inr spare)))
  by_cases three : Nat.card S = 3
  · by_cases t : (∃ a b : S, a ≠ b ∧
      (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
      (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)) ∨
    (r = 3 ∧ ∃ u v w : Vertex G S, (gGraph G S).Adj u v ∧ (gGraph G S).Adj v w ∧
      (gGraph G S).Adj w u ∧ ¬∃ x : G, Quotient.mk _ x = u.2 ∧ Quotient.mk _ x = v.2 ∧
        Quotient.mk _ x = w.2)
    · exact triple G S r hc vt ord k (.inl (.inr ⟨three,t⟩))
    refine hard G S r hc vt ord three big gen inj sep (disj three) p t (by
      intro a p n hp card big
      obtain ⟨nm,_,tri,_⟩ := regular a p n hp card
      exact ⟨fun e => nm ⟨1,by rw [pow_one,e,three]⟩,tri three big⟩) ?_ ?_
    · exact fun hg tr => Classical.byContradiction fun div => nil ⟨hg,.inl ⟨three,div,tr⟩⟩
    · exact fun q hq cy power => Classical.byContradiction fun odd =>
        cyclic ⟨q,hq,cy,power,.inr (.inl ⟨three,odd⟩)⟩
  by_cases distinct : ∀ x, {y | (gGraph G S).neighborSet y = (gGraph G S).neighborSet x}.ncard < 2
  swap
  · push Not at distinct
    obtain ⟨x,hx⟩ := distinct
    have := sep x
    exact triple G S r hc vt ord k (.inl (.inl ⟨by omega,x,by omega⟩))
  refine wider G S r hc vt ord (by omega) big bound size inj distinct
    ⟨(many (by omega)).2.1,(many (by omega)).2.2.2⟩ p (by
      intro a p n hp card
      obtain ⟨nm,pal,_,sol⟩ := regular a p n hp card
      exact ⟨nm,pal,sol⟩) ?_ ?_
  · exact fun hg five tr le =>
      nil ⟨hg,.inr ⟨le,.inr (.inr ⟨tr,.inl five⟩)⟩⟩
  · intro q hq cy power
    exact ⟨fun pr small => Classical.byContradiction fun ne =>
      cyclic ⟨q,hq,cy,power,.inl ⟨pr,ne,small⟩⟩,fun ht hf =>
      cyclic ⟨q,hq,cy,power,.inr (.inr ⟨ht,hf⟩)⟩⟩

end OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1
end
