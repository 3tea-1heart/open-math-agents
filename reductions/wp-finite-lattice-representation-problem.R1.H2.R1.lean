import OMAReductions.R_wp_finite_lattice_representation_problem_R1

/-!
A finite family of partitions can be realized by taking all unary maps
preserving the partitions, provided it passes a test on pairs. For a fixed
pair, draw an undirected edge between its two images under each such map.
Connectivity must recover the least partition in the family identifying
the pair. This prevents extra congruences.

For distributive lattices we construct the partitions on the lattice itself.
Removing a fixed element by co-Heyting subtraction and then joining a
constant gives the edges in a path of length at most four.
-/

namespace OMA.R_wp_finite_lattice_representation_problem_R1_H2_R1

open OMA.S_wp_finite_lattice_representation_problem
open Relation

variable {L A : Type} [Lattice L]

private def Preserves (e : L ↪o Setoid A) (f : A → A) : Prop :=
  ∀ a : L, ∀ x y : A, e a x y → e a (f x) (f y)

private def Edge (e : L ↪o Setoid A) (x y u v : A) : Prop :=
  ∃ f : A → A, Preserves e f ∧ f x = u ∧ f y = v

private def HasPartitions (L : Type) [Lattice L] [BoundedOrder L] : Prop :=
  ∃ (A : Type) (_ : Finite A) (e : L ↪o Setoid A),
    e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧
    (∀ a b, e (a ⊓ b) = e a ⊓ e b) ∧
    (∀ a b, e (a ⊔ b) = e a ⊔ e b) ∧
    ∀ x y u v, (∀ a, e a x y → e a u v) → EqvGen (Edge e x y) u v

/-- A compatible relation containing the original pair contains every edge
and hence every pair in the same connected component. -/
private theorem path_mem (e : L ↪o Setoid A) (r : Setoid A)
    (hr : ∀ f, Preserves e f → ∀ x y, r x y → r (f x) (f y))
    {x y u v : A} (hxy : r x y) (h : EqvGen (Edge e x y) u v) : r u v := by
  induction h with
  | rel a b hab =>
    obtain ⟨f, hf, rfl, rfl⟩ := hab
    exact hr f hf x y hxy
  | refl a => exact r.iseqv.refl a
  | symm _ _ _ ih => exact r.iseqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact r.iseqv.trans ih₁ ih₂

theorem represent [Finite L] [BoundedOrder L] (h : HasPartitions L) :
    ∃ (B : Type) (_ : Finite B) (ι : Type) (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → B) → B),
      Nonempty (L ≃o {r : Setoid B // IsCongruence ar op r}) := by
  obtain ⟨B, hB, e, hb, ht, hmeet, hjoin, paths⟩ := h
  let I := {f : B → B // Preserves e f}
  let ar : I → ℕ := fun _ => 1
  let op : ∀ i : I, (Fin (ar i) → B) → B := fun i t => i.val (t 0)
  let lift : L → {r : Setoid B // IsCongruence ar op r} :=
    fun a => ⟨e a, fun i x y hxy => i.property a (x 0) (y 0) (hxy 0)⟩
  let emb := OrderEmbedding.ofMapLEIff lift (fun _ _ => e.le_iff_le)
  refine ⟨B, hB, I, ar, op, ⟨OrderIso.ofSurjective emb ?_⟩⟩
  rintro ⟨r, hr⟩
  have stable : ∀ f, Preserves e f → ∀ x y, r x y → r (f x) (f y) :=
    fun f hf x y hxy => hr ⟨f, hf⟩ (fun _ => x) (fun _ => y) (fun _ => hxy)
  -- The join law makes a maximal partition below r the greatest one.
  obtain ⟨a, ha, maxa⟩ := (Set.toFinite {a : L | e a ≤ r}).exists_maximal
    ⟨⊥, by change e ⊥ ≤ r; rw [hb]; exact bot_le⟩
  refine ⟨a, Subtype.ext (show e a = r from le_antisymm ha ?_)⟩
  intro x y hxy
  obtain ⟨b, hxyb, minb⟩ := (Set.toFinite {b : L | e b x y}).exists_minimal
    ⟨⊤, by change e ⊤ x y; rw [ht]; trivial⟩
  have least (c : L) (hc : e c x y) : b ≤ c := by
    have hbc : e (b ⊓ c) x y := by
      rw [hmeet]
      exact ⟨hxyb, hc⟩
    exact (minb hbc inf_le_left).trans inf_le_right
  have hbr : e b ≤ r := by
    intro u v huv
    exact path_mem e r stable hxy (paths x y u v (fun c hc => e.monotone (least c hc) huv))
  have hj : e (a ⊔ b) ≤ r := by rw [hjoin]; exact sup_le ha hbr
  exact e.monotone (le_sup_right.trans (maxa hj le_sup_left)) hxyb

section Distributive

variable {D : Type} [CompleteDistribLattice D]

private def kernel (a : D) : Setoid D where
  r x y := x ⊔ a = y ⊔ a
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private theorem kernel_mono (a b : D) : kernel a ≤ kernel b ↔ a ≤ b := by
  constructor
  · intro h
    have h₀ : kernel a ⊥ a := by change ⊥ ⊔ a = a ⊔ a; simp
    have h₁ : ⊥ ⊔ b = a ⊔ b := h h₀
    rw [bot_sup_eq] at h₁
    exact sup_eq_right.mp h₁.symm
  · intro hab x y hxy
    change x ⊔ a = y ⊔ a at hxy
    change x ⊔ b = y ⊔ b
    simpa only [sup_assoc, sup_eq_right.mpr hab] using congrArg (· ⊔ b) hxy

private def kernels (D : Type) [CompleteDistribLattice D] : D ↪o Setoid D :=
  OrderEmbedding.ofMapLEIff kernel kernel_mono

private theorem kernel_join (a b : D) : kernel (a ⊔ b) = kernel a ⊔ kernel b := by
  refine le_antisymm ?_ (sup_le ((kernel_mono _ _).mpr le_sup_left)
    ((kernel_mono _ _).mpr le_sup_right))
  intro x y h
  let r := kernel a ⊔ kernel b
  have add (z : D) : r z (z ⊔ a) := by
    apply (show kernel a ≤ r from le_sup_left)
    change z ⊔ a = (z ⊔ a) ⊔ a
    rw [sup_assoc, sup_idem]
  have mid : r (x ⊔ a) (y ⊔ a) := by
    apply (show kernel b ≤ r from le_sup_right)
    change (x ⊔ a) ⊔ b = (y ⊔ a) ⊔ b
    rw [sup_assoc, sup_assoc]
    exact h
  exact r.iseqv.trans (add x) (r.iseqv.trans mid (r.iseqv.symm (add y)))

private theorem cut (c w : D) : Preserves (kernels D) (fun z => w ⊔ (z \ c)) := by
  intro a x y h
  change x ⊔ a = y ⊔ a at h
  change (w ⊔ (x \ c)) ⊔ a = (w ⊔ (y \ c)) ⊔ a
  have aux (t : D) : ((t ⊔ a) \ c) ⊔ a = (t \ c) ⊔ a := by
    rw [sup_sdiff, sup_assoc, sup_eq_right.mpr sdiff_le]
  rw [sup_assoc, sup_assoc, ← aux x, h, aux]

private theorem connect (x y w : D) :
    EqvGen (Edge (kernels D) x y) w (w ⊔ ((x \ y) ⊔ (y \ x))) := by
  rw [← sup_assoc]
  apply EqvGen.trans _ (w ⊔ (x \ y)) _
  · apply EqvGen.symm
    exact EqvGen.rel _ _ ⟨_, cut y w, rfl, by simp⟩
  · exact EqvGen.rel _ _ ⟨_, cut x (w ⊔ (x \ y)), by simp, rfl⟩

theorem distributive_partitions [Finite D] : HasPartitions D := by
  refine ⟨D, inferInstance, kernels D, ?_, ?_, ?_, kernel_join, ?_⟩
  · apply Setoid.ext
    intro x y
    change x ⊔ ⊥ = y ⊔ ⊥ ↔ x = y
    simp
  · apply Setoid.ext
    intro x y
    change x ⊔ ⊤ = y ⊔ ⊤ ↔ True
    simp
  · intro a b
    refine le_antisymm (le_inf ((kernels D).monotone inf_le_left)
      ((kernels D).monotone inf_le_right)) ?_
    intro x y h
    have ha : x ⊔ a = y ⊔ a := h.1
    have hb : x ⊔ b = y ⊔ b := h.2
    change x ⊔ (a ⊓ b) = y ⊔ (a ⊓ b)
    rw [sup_inf_left, sup_inf_left, ha, hb]
  · intro x y u v h
    let d := (x \ y) ⊔ (y \ x)
    have hxy : x ⊔ d = y ⊔ d := by
      apply le_antisymm
      · exact sup_le (sdiff_le_iff.mp le_sup_left) le_sup_right
      · exact sup_le (sdiff_le_iff.mp le_sup_right) le_sup_right
    have huv : u ⊔ d = v ⊔ d := h d hxy
    have p : EqvGen (Edge (kernels D) x y) u (u ⊔ d) := connect x y u
    rw [huv] at p
    exact EqvGen.trans _ _ _ p (EqvGen.symm _ _ (connect x y v))

end Distributive

/-- The modular case after excluding distributive lattices. -/
def H1 : Prop :=
  ∀ (D : Type) [Lattice D] [BoundedOrder D] [Finite D], IsModularLattice D →
    (∃ a b c : D, ¬ a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c)) →
    ∃ (A : Type) (_ : Finite A) (e : D ↪o Setoid A),
      e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧
      (∀ a b, e (a ⊓ b) = e a ⊓ e b) ∧
      (∀ a b, e (a ⊔ b) = e a ⊔ e b) ∧
      ∀ x y u v, (∀ a, e a x y → e a u v) →
        EqvGen (fun i j => ∃ f : A → A,
          (∀ a : D, ∀ s t, e a s t → e a (f s) (f t)) ∧ f x = i ∧ f y = j) u v

/-- The nonmodular case. -/
def H2 : Prop :=
  ∀ (D : Type) [Lattice D] [BoundedOrder D] [Finite D],
    ¬ IsModularLattice D →
    ∃ (A : Type) (_ : Finite A) (e : D ↪o Setoid A),
      e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧
      (∀ a b, e (a ⊓ b) = e a ⊓ e b) ∧
      (∀ a b, e (a ⊔ b) = e a ⊔ e b) ∧
      ∀ x y u v, (∀ a, e a x y → e a u v) →
        EqvGen (fun i j => ∃ f : A → A,
          (∀ a : D, ∀ s t, e a s t → e a (f s) (f t)) ∧ f x = i ∧ f y = j) u v

theorem main : H1 → H2 → OMA.R_wp_finite_lattice_representation_problem_R1.H2 := by
  intro h₁ h₂ D _ _ _ _
  classical
  let := Fintype.ofFinite D
  let := Fintype.toBoundedOrder D
  apply represent
  by_cases hd : ∀ a b c : D, a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c)
  · let := DistribLattice.ofInfSupLe hd
    let := Fintype.toCompleteDistribLattice D
    exact distributive_partitions
  by_cases hm : IsModularLattice D
  · push Not at hd
    exact h₁ D hm hd
  · exact h₂ D hm

end OMA.R_wp_finite_lattice_representation_problem_R1_H2_R1
