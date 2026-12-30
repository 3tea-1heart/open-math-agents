import OMAStatements.S_mo_497537_c2

namespace OMA.P_mo_497537_c2
open OMA.S_mo_497537_c2

variable {G : Type} [Group G]

lemma mem_conj (g x : G) (K : Subgroup G) : x ∈ conj g K ↔ g⁻¹ * x * g ∈ K := by
  unfold conj
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

def Strong (A B : Family G) : Prop :=
  ∃ e : Quotient A.rel ≃ Quotient B.rel, ∀ x y, e (Quotient.mk A.rel x) = Quotient.mk B.rel y →
    ∃ g : G, conj g (A.grp x) = B.grp y

lemma Strong.agree {A B : Family G} (h : Strong A B) : Agree A B := by
  obtain ⟨e, he⟩ := h
  intro t u ht hu
  exact ⟨e, fun q => he _ _ (by rw [ht, hu])⟩

lemma Strong.symm {A B : Family G} (h : Strong A B) : Strong B A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y hxy => ?_⟩
  obtain ⟨g, hg⟩ := he y x (by rw [← hxy]; simp)
  refine ⟨g⁻¹, ?_⟩
  rw [← hg]
  ext z
  simp [mem_conj, mul_assoc]

lemma Strong.trans {A B C : Family G} (h : Strong A B) (h' : Strong B C) : Strong A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun x z hxz => ?_⟩
  obtain ⟨y, hy⟩ := Quotient.exists_rep (e (Quotient.mk A.rel x))
  obtain ⟨g, hg⟩ := he x y hy.symm
  obtain ⟨k, hk⟩ := hf y z (by rw [hy]; exact hxz)
  refine ⟨k * g, ?_⟩
  rw [← hk, ← hg]
  ext z
  simp [mem_conj, mul_assoc]

lemma strong_of_map {X Y : Type} (r : Setoid X) (s : Setoid Y) (K : X → Subgroup G)
    (L : Y → Subgroup G) (f : X → Y)
    (hr : ∀ x y, r x y ↔ s (f x) (f y)) (hs : ∀ y, ∃ x, s (f x) y)
    (hK : ∀ x, ∃ g : G, conj g (K x) = L (f x))
    (hB : ∀ x y, s x y → ∃ g : G, conj g (L x) = L y) : Strong ⟨X, r, K⟩ ⟨Y, s, L⟩ := by
  refine ⟨Equiv.ofBijective (Quotient.map' (s₁ := r) (s₂ := s) f
    (fun x y h => (hr x y).1 h)) ⟨?_, ?_⟩, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    intro h
    exact Quotient.sound ((hr _ _).2 (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨x, hx⟩ := hs y
      exact ⟨Quotient.mk r x, Quotient.sound hx⟩
  · intro x y h
    have h' : s (f x) y := Quotient.exact h
    obtain ⟨g, hg⟩ := hK x
    obtain ⟨k, hk⟩ := hB _ _ h'
    refine ⟨k * g, ?_⟩
    change conj (k * g) (K x) = L y
    rw [← hk, ← hg]
    ext z
    simp [mem_conj, mul_assoc]

lemma dc_rel (H I : Subgroup G) (x y : G) :
    DoubleCoset.setoid (H : Set G) (I : Set G) x y ↔ ∃ a ∈ H, ∃ b ∈ I, y = a * x * b :=
  DoubleCoset.rel_iff

lemma mem_cosets (H I : Subgroup G) (g z : G) :
    z ∈ (MulAction.stabilizer H (g : G ⧸ I)).map H.subtype ↔ z ∈ H ∧ g⁻¹ * z * g ∈ I := by
  constructor
  · rintro ⟨⟨w, hw⟩, hs, rfl⟩
    refine ⟨hw, ?_⟩
    have h1 : ((w * g : G) : G ⧸ I) = (g : G ⧸ I) := hs
    have h2 := QuotientGroup.eq.1 h1.symm
    simpa [mul_assoc] using h2
  · rintro ⟨h, h2⟩
    refine ⟨⟨z, h⟩, ?_, rfl⟩
    have h1 : ((z * g : G) : G ⧸ I) = (g : G ⧸ I) :=
      (QuotientGroup.eq.2 (by simpa [mul_assoc] using h2)).symm
    exact h1

lemma coset_orbits (H I : Subgroup G) :
    Strong (intersectionsByCoset H I) (orbitsOnCosets H I) := by
  refine strong_of_map (DoubleCoset.setoid (H : Set G) (I : Set G))
    (MulAction.orbitRel H (G ⧸ I)) (fun g => H ⊓ conj g I)
    (fun x => (MulAction.stabilizer H x).map H.subtype)
    (fun g : G => (g : G ⧸ I)) ?_ ?_ ?_ ?_
  · intro x y
    rw [dc_rel]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine (MulAction.orbitRel H (G ⧸ I)).symm ?_
      refine ⟨⟨a, ha⟩, ?_⟩
      change ((a * x : G) : G ⧸ I) = ((a * x * b : G) : G ⧸ I)
      exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)
    · intro h
      obtain ⟨⟨a, ha⟩, h⟩ := (MulAction.orbitRel H (G ⧸ I)).symm h
      have h' : ((a * x : G) : G ⧸ I) = (y : G ⧸ I) := h
      exact ⟨a, ha, _, QuotientGroup.eq.1 h', by group⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨g, (MulAction.orbitRel H (G ⧸ I)).refl _⟩
  · intro g
    refine ⟨1, ?_⟩
    ext z
    rw [mem_cosets]
    simp [mem_conj]
  · intro x y h
    obtain ⟨⟨a, ha⟩, h⟩ := (MulAction.orbitRel H (G ⧸ I)).symm h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h' : ((a * g : G) : G ⧸ I) = y := h
    subst h'
    refine ⟨a, ?_⟩
    ext z
    have := H.mul_mem_cancel_left (H.inv_mem ha) (y := z * a)
    have h3 := H.mul_mem_cancel_right ha (y := z)
    rw [mem_conj, mem_cosets, mem_cosets]
    simp only [mul_inv_rev, mul_assoc] at *
    rw [this, h3]

lemma mem_pairs (H I : Subgroup G) (g k z : G) :
    z ∈ MulAction.stabilizer G ((g : G ⧸ H), (k : G ⧸ I)) ↔
      g⁻¹ * z * g ∈ H ∧ k⁻¹ * z * k ∈ I := by
  have e : z ∈ MulAction.stabilizer G ((g : G ⧸ H), (k : G ⧸ I)) ↔
      ((z * g : G) : G ⧸ H) = g ∧ ((z * k : G) : G ⧸ I) = k := Prod.ext_iff
  rw [e, eq_comm, QuotientGroup.eq, eq_comm (b := (k : G ⧸ I)), QuotientGroup.eq]
  simp [mul_assoc]

lemma coset_pairs (H I : Subgroup G) :
    Strong (intersectionsByCoset H I) (orbitsOnPairs H I) := by
  refine strong_of_map (DoubleCoset.setoid (H : Set G) (I : Set G))
    (MulAction.orbitRel G ((G ⧸ H) × (G ⧸ I))) (fun g => H ⊓ conj g I) (fun x => MulAction.stabilizer G x)
    (fun g : G => (((1 : G) : G ⧸ H), (g : G ⧸ I))) ?_ ?_ ?_ ?_
  · intro x y
    rw [dc_rel]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine (MulAction.orbitRel G ((G ⧸ H) × (G ⧸ I))).symm ⟨a, Prod.ext ?_ ?_⟩
      · change ((a * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
        exact QuotientGroup.eq.2 (by simpa using ha)
      · change ((a * x : G) : G ⧸ I) = ((a * x * b : G) : G ⧸ I)
        exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)
    · intro h
      obtain ⟨a, h⟩ := (MulAction.orbitRel G ((G ⧸ H) × (G ⧸ I))).symm h
      have h1 : ((a * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := congrArg Prod.fst h
      have h2 : ((a * x : G) : G ⧸ I) = (y : G ⧸ I) := congrArg Prod.snd h
      exact ⟨a, by simpa using QuotientGroup.eq.1 h1, _, QuotientGroup.eq.1 h2, by group⟩
  · rintro ⟨p, q⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨(g⁻¹ * k : G), (MulAction.orbitRel G ((G ⧸ H) × (G ⧸ I))).symm ⟨g, Prod.ext ?_ ?_⟩⟩
    · change ((g * 1 : G) : G ⧸ H) = _
      simp
    · change ((g * (g⁻¹ * k) : G) : G ⧸ I) = _
      simp
  · intro g
    refine ⟨1, ?_⟩
    ext z
    rw [mem_pairs]
    simp [mem_conj]
  · rintro ⟨p, q⟩ y h
    obtain ⟨a, h⟩ := (MulAction.orbitRel G ((G ⧸ H) × (G ⧸ I))).symm h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    have h' : (((a * g : G) : G ⧸ H), ((a * k : G) : G ⧸ I)) = y := h
    subst h'
    refine ⟨a, ?_⟩
    ext z
    rw [mem_conj, mem_pairs, mem_pairs]
    simp [mul_assoc]

lemma coset_inv (H I : Subgroup G) :
    Strong (intersectionsByCoset H I) (intersectionsByCoset I H) := by
  refine strong_of_map (DoubleCoset.setoid (H : Set G) (I : Set G))
    (DoubleCoset.setoid (I : Set G) (H : Set G)) (fun g => H ⊓ conj g I)
    (fun g => I ⊓ conj g H)
    (fun g : G => (g⁻¹ : G)) ?_ ?_ ?_ ?_
  · intro x y
    rw [dc_rel, dc_rel]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b⁻¹, I.inv_mem hb, a⁻¹, H.inv_mem ha, by group⟩
    · rintro ⟨b, hb, a, ha, h⟩
      exact ⟨a⁻¹, H.inv_mem ha, b⁻¹, I.inv_mem hb, by rw [← inv_inv y, h]; group⟩
  · intro y
    refine ⟨(y⁻¹ : G), ?_⟩
    rw [inv_inv]
  · intro g
    refine ⟨(g⁻¹ : G), ?_⟩
    ext z
    simp [mem_conj, mul_assoc, and_comm]
  · intro x y h
    obtain ⟨b, hb, a, ha, h⟩ := (dc_rel I H x y).1 h
    subst h
    refine ⟨b, ?_⟩
    ext z
    have h1 := I.mul_mem_cancel_left (I.inv_mem hb) (y := z * b)
    have h2 := I.mul_mem_cancel_right hb (y := z)
    have h3 (w : G) := H.mul_mem_cancel_left (H.inv_mem ha) (y := w * a)
    have h4 (w : G) := H.mul_mem_cancel_right ha (y := w)
    simp only [Subgroup.mem_inf, mem_conj, mul_inv_rev]
    have e1 : b⁻¹ * z * b = b⁻¹ * (z * b) := by group
    have e2 : a⁻¹ * (x⁻¹ * b⁻¹) * z * (b * x * a) = a⁻¹ * (x⁻¹ * (b⁻¹ * z * b) * x * a) := by
      group
    have e3 : a⁻¹ * ((b * x)⁻¹) * z * (b * x * a) = a⁻¹ * (x⁻¹ * (b⁻¹ * z * b) * x * a) := by
      group
    first
      | rw [e2, h3, h4, e1, h1, h2]
      | rw [e3, h3, h4, e1, h1, h2]

lemma hub (H I : Subgroup G) (i : Fin 5) :
    Strong (intersectionsByCoset H I) (withMultiplicity H I i) := by
  fin_cases i
  · exact (coset_inv H I).trans (coset_inv I H)
  · exact coset_inv H I
  · exact coset_orbits H I
  · exact (coset_inv H I).trans (coset_orbits I H)
  · exact coset_pairs H I

abbrev P := Equiv.Perm (Fin 4)

lemma mem_H (g : P) : g ∈ pointStabilizer ↔ g 3 = 3 := Iff.rfl

def V : Subgroup P where
  carrier := {g | g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 2 3 ∨
    g = Equiv.swap 0 1 * Equiv.swap 2 3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide +kernel
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide +kernel

lemma mem_I (g : P) : g ∈ twoSwaps ↔ g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 2 3 ∨
    g = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  have h1 : (Equiv.swap 0 1 : P) ∈ twoSwaps := Subgroup.subset_closure (by simp)
  have h2 : (Equiv.swap 2 3 : P) ∈ twoSwaps := Subgroup.subset_closure (by simp)
  constructor
  · intro h
    have : twoSwaps ≤ V := by
      refine (Subgroup.closure_le _).2 ?_
      rintro x (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    exact this h
  · rintro (rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact h1
    · exact h2
    · exact Subgroup.mul_mem _ h1 h2

instance : DecidablePred (· ∈ pointStabilizer) := fun g => decidable_of_iff _ (mem_H g).symm
instance : DecidablePred (· ∈ twoSwaps) := fun g => decidable_of_iff _ (mem_I g).symm

/-- Every intersection is conjugate, inside the point stabilizer, to the one for `g = 1`. -/
lemma one_class : ∀ g : P, ∃ h : P, h ∈ pointStabilizer ∧ ∀ z : P,
    ((h⁻¹ * z * h ∈ pointStabilizer ∧ h⁻¹ * z * h ∈ twoSwaps) ↔
      (z ∈ pointStabilizer ∧ g⁻¹ * z * g ∈ twoSwaps)) := by
  decide +kernel

lemma sub_class : Subsingleton (Quotient (intersectionsByClass pointStabilizer twoSwaps).rel) := by
  have key : ∀ x : (intersectionsByClass pointStabilizer twoSwaps).X,
      (intersectionsByClass pointStabilizer twoSwaps).rel ⟨_, 1, rfl⟩ x := by
    rintro ⟨K, g, rfl⟩
    obtain ⟨h, hh, H⟩ := one_class g
    refine ⟨h, hh, ?_⟩
    ext z
    simpa [mem_conj] using H z
  constructor
  intro p q
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  exact Quotient.sound (Setoid.trans' _ (Setoid.symm' _ (key _)) (key _))

lemma two_cosets : ¬ ∃ a : P, a ∈ pointStabilizer ∧ ∃ b : P, b ∈ twoSwaps ∧
    (Equiv.swap 0 3 : P) = a * 1 * b := by
  decide +kernel

lemma two_classes : ∀ h : P, h ∈ twoSwaps → ¬ ∀ z : P,
    ((h⁻¹ * z * h ∈ twoSwaps ∧ (1 : P)⁻¹ * (h⁻¹ * z * h) * 1 ∈ pointStabilizer) ↔
      (z ∈ twoSwaps ∧ (Equiv.swap 0 3 : P)⁻¹ * z * Equiv.swap 0 3 ∈ pointStabilizer)) := by
  decide +kernel

lemma nontriv_coset : Nontrivial (Quotient (intersectionsByCoset pointStabilizer twoSwaps).rel) := by
  refine ⟨Quotient.mk _ (1 : P), Quotient.mk _ (Equiv.swap 0 3 : P), fun h => ?_⟩
  exact two_cosets ((dc_rel pointStabilizer twoSwaps (1 : P) (Equiv.swap 0 3 : P)).1
    (Quotient.exact h))

lemma nontriv_class : Nontrivial (Quotient (intersectionsByClass twoSwaps pointStabilizer).rel) := by
  refine ⟨Quotient.mk _ ⟨_, 1, rfl⟩, Quotient.mk _ ⟨_, Equiv.swap 0 3, rfl⟩, fun h => ?_⟩
  obtain ⟨h, hh, e⟩ := Quotient.exact h
  have e' := fun z => (SetLike.ext_iff.1 e z)
  simp only [mem_conj, Subgroup.mem_inf] at e'
  exact two_classes h hh e'

end OMA.P_mo_497537_c2

open OMA.S_mo_497537_c2 OMA.P_mo_497537_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_497537_c2.main := by
  refine ⟨fun G _ H I i j => ((hub H I i).symm.trans (hub H I j)).agree, fun j hj => ⟨fun e => ?_⟩⟩
  have hs : Subsingleton (Quotient (withoutMultiplicity pointStabilizer twoSwaps 0).rel) := sub_class
  have hn : Nontrivial (Quotient (withoutMultiplicity pointStabilizer twoSwaps j).rel) := by
    have := nontriv_coset
    fin_cases j
    · exact absurd rfl hj
    · exact nontriv_class
    · exact (hub pointStabilizer twoSwaps 2).choose.symm.nontrivial
    · exact (hub pointStabilizer twoSwaps 3).choose.symm.nontrivial
    · exact (hub pointStabilizer twoSwaps 4).choose.symm.nontrivial
  have := e.symm.subsingleton
  exact not_subsingleton _ this
