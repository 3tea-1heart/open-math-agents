import OMAReductions.R_mo_487456_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace ReflectionProof

open OMA.S_mo_487456 (MoufangLoop Generates Admissible)

section
variable {L : Type} [ml : MoufangLoop L]

private lemma cancelL (a : L) : Function.Injective (fun b : L => a * b) :=
  (ml.leftBijective a).1
private lemma cancelR (a : L) : Function.Injective (fun b : L => b * a) :=
  (ml.rightBijective a).1

private lemma flex (x y : L) : (x * y) * x = x * (y * x) := by
  simpa only [mul_one, one_mul] using (ml.moufang x 1 y).symm

private noncomputable def invL (x : L) : L :=
  Classical.choose ((ml.leftBijective x).2 1)

@[simp] private lemma mul_invL (x : L) : x * invL x = 1 :=
  Classical.choose_spec ((ml.leftBijective x).2 1)

@[simp] private lemma invL_mul (x : L) : invL x * x = 1 := by
  apply cancelL x
  change x * (invL x * x) = x * 1
  rw [← flex, mul_invL, one_mul, mul_one]

private lemma invL_eq_of_eq_one {x y : L} (h : x * y = 1) : invL x = y :=
  cancelL x ((mul_invL x).trans h.symm)

@[simp] private lemma invL_one : invL (1 : L) = 1 :=
  invL_eq_of_eq_one (one_mul 1)

@[simp] private lemma invL_invL (x : L) : invL (invL x) = x :=
  invL_eq_of_eq_one (invL_mul x)

@[simp] private lemma mul_invL_left (x y : L) : x * (invL x * y) = y := by
  have h := ml.moufang x (invL x) y
  rw [mul_invL, one_mul] at h
  exact (cancelR x h).symm

@[simp] private lemma invL_mul_left (x y : L) : invL x * (x * y) = y := by
  simpa only [invL_invL] using mul_invL_left (invL x) y

@[simp] private lemma mul_invL_right (x y : L) : (y * invL x) * x = y := by
  have h := ml.moufang x y (invL x)
  rw [invL_mul, mul_one, flex] at h
  exact (cancelL x h).symm

@[simp] private lemma invL_mul_right (x y : L) : (y * x) * invL x = y := by
  simpa only [invL_invL] using mul_invL_right (invL x) y

private lemma invL_product (x y : L) : invL (x * y) = invL y * invL x := by
  apply invL_eq_of_eq_one
  have h := ml.moufang (x * y) (invL y) (invL x)
  rw [invL_mul_right, invL_mul_left] at h
  apply cancelR (x * y)
  change ((x * y) * (invL y * invL x)) * (x * y) = 1 * (x * y)
  rw [one_mul]
  exact h.symm

private abbrev Point (L : Type) := Fin 3 × L

private def edge (a b c : L) : Prop := a * b = invL c

private lemma edge_cycle {a b c : L} (h : edge a b c) : edge b c a := by
  change a * b = invL c at h
  change b * c = invL a
  have hc := congrArg invL h
  rw [invL_product, invL_invL] at hc
  rw [← hc, mul_invL_left]

private def incident (p q r : Point L) : Prop :=
  (p.1 = 0 ∧ q.1 = 1 ∧ r.1 = 2 ∧ edge p.2 q.2 r.2) ∨
  (p.1 = 1 ∧ q.1 = 2 ∧ r.1 = 0 ∧ edge r.2 p.2 q.2) ∨
  (p.1 = 2 ∧ q.1 = 0 ∧ r.1 = 1 ∧ edge q.2 r.2 p.2) ∨
  (p.1 = 0 ∧ q.1 = 2 ∧ r.1 = 1 ∧ edge p.2 r.2 q.2) ∨
  (p.1 = 2 ∧ q.1 = 1 ∧ r.1 = 0 ∧ edge r.2 q.2 p.2) ∨
  (p.1 = 1 ∧ q.1 = 0 ∧ r.1 = 2 ∧ edge q.2 p.2 r.2)

private lemma incident_swap {p q r : Point L} (h : incident p q r) :
    incident q p r := by
  rcases h with h|h|h|h|h|h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
  · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩

private lemma incident_rotate {p q r : Point L} (h : incident p q r) :
    incident q r p := by
  rcases h with h|h|h|h|h|h
  · exact Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩))
  · exact Or.inl ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩)))

private lemma incident_colors {p q r : Point L} (h : incident p q r) :
    p.1 ≠ q.1 ∧ q.1 ≠ r.1 ∧ r.1 ≠ p.1 := by
  unfold incident at h
  rcases h with h|h|h|h|h|h <;> rw [h.1, h.2.1, h.2.2.1] <;> decide

private lemma edge_unique₁ {x x' b c : L} (h : edge x b c) (h' : edge x' b c) :
    x = x' := cancelR b (h.trans h'.symm)
private lemma edge_unique₂ {a x x' c : L} (h : edge a x c) (h' : edge a x' c) :
    x = x' := cancelL a (h.trans h'.symm)
private lemma edge_unique₃ {a b x x' : L} (h : edge a b x) (h' : edge a b x') :
    x = x' := by
  have hh := congrArg invL (h.symm.trans h')
  simpa only [invL_invL] using hh

private lemma incident_unique {p q r s : Point L}
    (h : incident p q r) (h' : incident p q s) : r = s := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  obtain ⟨k,c⟩ := r
  obtain ⟨n,d⟩ := s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases n <;>
    simp [incident] at h h' ⊢ <;>
    first | exact edge_unique₁ h h' | exact edge_unique₂ h h' | exact edge_unique₃ h h'

private noncomputable def reflect (p q : Point L) : Point L :=
  match p.1.val, q.1.val with
  | 0, 0 => (0, (p.2 * invL q.2) * p.2)
  | 1, 1 => (1, (p.2 * invL q.2) * p.2)
  | 2, 2 => (2, (p.2 * invL q.2) * p.2)
  | 0, 1 => (2, invL (p.2 * q.2))
  | 1, 2 => (0, invL (p.2 * q.2))
  | 2, 0 => (1, invL (p.2 * q.2))
  | 0, 2 => (1, invL (q.2 * p.2))
  | 1, 0 => (2, invL (q.2 * p.2))
  | _, _ => (0, invL (q.2 * p.2))

private lemma edge_complete (a b : L) : edge a b (invL (a * b)) := by
  simp [edge]

private lemma reflect_edge {p q : Point L} (h : p.1 ≠ q.1) :
    incident p q (reflect p q) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  fin_cases i <;> fin_cases j <;> simp [incident, reflect] at h ⊢ <;>
    first
    | exact edge_complete _ _
    | exact edge_cycle (edge_complete _ _)
    | exact edge_cycle (edge_cycle (edge_complete _ _))

private lemma reflect_fix (p : Point L) : reflect p p = p := by
  obtain ⟨i,a⟩ := p
  fin_cases i <;> simp [reflect]

private lemma reflect_invol (p q : Point L) : reflect p (reflect p q) = q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  fin_cases i <;> fin_cases j <;>
    simp [reflect, invL_product]

private lemma reflect_color (p q r : Point L) :
    (reflect p q).1 = (reflect p r).1 ↔ q.1 = r.1 := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  obtain ⟨k,c⟩ := r
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [reflect]

private lemma reflection_edge {a b c : L} (h : edge a b c) (x : L) :
    edge ((x * invL a) * x) (invL (c * x)) (invL (x * b)) := by
  change a * b = invL c at h
  have hm := ml.moufang (invL x) (a * b) (invL b)
  rw [invL_mul_right] at hm
  have hr : edge (invL (c * x)) (invL (x * b)) ((x * invL a) * x) := by
    change invL (c * x) * invL (x * b) = invL ((x * invL a) * x)
    rw [invL_product c x, ← h, invL_product x b, invL_product, invL_product,
      invL_invL, ← flex]
    exact hm
  exact edge_cycle (edge_cycle hr)

private lemma reflect_preserves {p q r : Point L} (s : Point L) (h : incident p q r) :
    incident (reflect s p) (reflect s q) (reflect s r) := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,a⟩ := p
  obtain ⟨k,b⟩ := q
  obtain ⟨n,c⟩ := r
  fin_cases j <;> fin_cases k <;> fin_cases n <;> simp [incident] at h
  all_goals
    fin_cases i <;> simp [incident, reflect]
    all_goals
      first
      | exact reflection_edge h x
      | exact edge_cycle (reflection_edge h x)
      | exact edge_cycle (edge_cycle (reflection_edge h x))
      | exact reflection_edge (edge_cycle h) x
      | exact edge_cycle (reflection_edge (edge_cycle h) x)
      | exact edge_cycle (edge_cycle (reflection_edge (edge_cycle h) x))
      | exact reflection_edge (edge_cycle (edge_cycle h)) x
      | exact edge_cycle (reflection_edge (edge_cycle (edge_cycle h)) x)

private lemma reflect_distrib_of_ne (s p q : Point L) (h : p.1 ≠ q.1) :
    reflect s (reflect p q) = reflect (reflect s p) (reflect s q) := by
  apply incident_unique (reflect_preserves s (reflect_edge h))
  exact reflect_edge (mt (reflect_color s p q).mp h)

private lemma reflect_distrib (s p q : Point L) :
    reflect s (reflect p q) = reflect (reflect s p) (reflect s q) := by
  by_cases hpq : p.1 = q.1
  · let u : Point L := (q.1 + 1, 1)
    have hqu : q.1 ≠ u.1 := by
      change q.1 ≠ q.1 + 1
      generalize q.1 = i
      fin_cases i <;> decide
    let v := reflect q u
    have huv : incident q u v := reflect_edge hqu
    have hpu : p.1 ≠ u.1 := hpq ▸ hqu
    have hpv : p.1 ≠ v.1 := hpq ▸ (incident_colors huv).2.2.symm
    have h₁ := reflect_preserves s (reflect_preserves p huv)
    have h₂ := reflect_preserves (reflect s p) (reflect_preserves s huv)
    rw [reflect_distrib_of_ne s p u hpu, reflect_distrib_of_ne s p v hpv] at h₁
    exact incident_unique (incident_rotate h₁) (incident_rotate h₂)
  · exact reflect_distrib_of_ne s p q hpq

private lemma reflect_pair_at_one (ord : ∀ x : L, x * x = 1 ∨ (x * x) * x = 1)
    (i : Fin 3) (b : L) :
    reflect (i, 1) (i, b) = (i, b) ∨
      reflect (i, 1) (i, b) = reflect (i, b) (i, 1) := by
  rcases ord b with h | h
  · have hi := invL_eq_of_eq_one h
    fin_cases i <;> simp [reflect, hi]
  · have hi : invL b = b * b := cancelR b ((invL_mul b).trans h.symm)
    fin_cases i <;> simp [reflect, hi]

private lemma reflect_pair (ord : ∀ x : L, x * x = 1 ∨ (x * x) * x = 1)
    (p q : Point L) :
    reflect p q = q ∨ reflect p q = reflect q p := by
  by_cases hpq : p.1 = q.1
  · let s : Point L := (p.1 + 2, invL p.2)
    have hp : (reflect s p).2 = 1 := by
      obtain ⟨i,a⟩ := p
      fin_cases i <;> simp [s, reflect]
    have hcolor := (reflect_color s p q).2 hpq
    have he : reflect s p = ((reflect s q).1, 1) := Prod.ext hcolor hp
    have h := reflect_pair_at_one ord (reflect s q).1 (reflect s q).2
    rw [← he, Prod.eta] at h
    rw [← reflect_distrib, ← reflect_distrib] at h
    rcases h with h | h
    · left
      simpa only [reflect_invol] using congrArg (reflect s) h
    · right
      simpa only [reflect_invol] using congrArg (reflect s) h
  · right
    exact incident_unique (reflect_edge hpq) (incident_swap (reflect_edge (Ne.symm hpq)))
end


private def FiveGenerated {X : Type} (r : X → X → X) : Prop :=
  ∃ d : Fin 5 → X, ∀ S : Set X, (∀ i, d i ∈ S) →
    (∀ p q : X, p ∈ S → q ∈ S → r p q ∈ S) → S = Set.univ

private lemma reflect_generates {L : Type} [MoufangLoop L] {a b c : L}
    (hg : Generates L a b c) : FiveGenerated (reflect : Point L → Point L → Point L) := by
  refine ⟨![(0, 1), (1, 1), (0, a), (0, b), (0, c)], ?_⟩
  intro S hd hcl
  have hzero : (0, 1) ∈ S := hd 0
  have hone : (1, 1) ∈ S := hd 1
  have ha : (0, a) ∈ S := hd 2
  have hb : (0, b) ∈ S := hd 3
  have hc : (0, c) ∈ S := hd 4
  have htwo : (2, (1 : L)) ∈ S := by
    simpa [reflect] using hcl (0, 1) (1, 1) hzero hone
  have lift₁ (x : L) (hx : (0, x) ∈ S) : (1, x) ∈ S := by
    have h : (1, invL x) ∈ S := by
      simpa [reflect] using hcl (2, 1) (0, x) htwo hx
    simpa [reflect] using hcl (1, 1) (1, invL x) hone h
  have lift₂ (x : L) (hx : (0, x) ∈ S) : (2, x) ∈ S := by
    have h : (2, invL x) ∈ S := by
      simpa [reflect] using hcl (1, 1) (0, x) hone hx
    simpa [reflect] using hcl (2, 1) (2, invL x) htwo h
  let T : Set L := {x | (0, x) ∈ S}
  have hinv (x : L) (hx : x ∈ T) : invL x ∈ T := by
    change (0, invL x) ∈ S
    simpa [reflect] using hcl (0, 1) (0, x) hzero hx
  have hmul (x y : L) (hx : x ∈ T) (hy : y ∈ T) : x * y ∈ T := by
    change (0, x * y) ∈ S
    have h : (2, invL (x * y)) ∈ S := hcl (0, x) (1, y) hx (lift₁ y hy)
    simpa [reflect] using hcl (1, 1) (2, invL (x * y)) hone h
  have hleft (x y z : L) (hx : x ∈ T) (hz : z ∈ T) (e : x * y = z) : y ∈ T := by
    have h := hmul (invL x) z (hinv x hx) hz
    rwa [← e, invL_mul_left] at h
  have hright (x y z : L) (hy : y ∈ T) (hz : z ∈ T) (e : x * y = z) : x ∈ T := by
    have h := hmul z (invL y) hz (hinv y hy)
    rwa [← e, invL_mul_right] at h
  have all : T = Set.univ := hg T hzero ha hb hc hmul hleft hright
  apply Set.eq_univ_of_forall
  rintro ⟨i, x⟩
  have hx : (0, x) ∈ S := by
    change x ∈ T
    rw [all]
    exact Set.mem_univ x
  fin_cases i
  · exact hx
  · exact lift₁ x hx
  · exact lift₂ x hx


private def FiveReflections {G : Type} [Group G] (d : Fin 5 → G) (D : Set G) : Prop :=
  Subgroup.closure (Set.range d) = ⊤ ∧
  (∀ i, d i ∈ D) ∧
  (∀ g x : G, x ∈ D → g * x * g⁻¹ ∈ D) ∧
  (∀ x : G, x ∈ D → x ^ 2 = 1) ∧
  (∀ x y : G, x ∈ D → y ∈ D → (x * y) ^ 2 = 1 ∨ (x * y) ^ 3 = 1)

section
variable {X : Type} {r : X → X → X}
variable (inv : ∀ p q, r p (r p q) = q)
variable (dist : ∀ s p q, r s (r p q) = r (r s p) (r s q))

private def permR (p : X) : Equiv.Perm X where
  toFun := r p
  invFun := r p
  left_inv := inv p
  right_inv := inv p

private lemma permR_sq (p : X) : permR inv p ^ 2 = 1 := by
  ext x
  rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact inv p x

include dist in
private lemma permR_tri (p q : X) :
    permR inv p * permR inv q * permR inv p = permR inv (r p q) := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  change r p (r q (r p x)) = r (r p q) x
  rw [dist p q (r p x), inv p x]

include dist in
private lemma permR_pair
    (hpq : ∀ p q, r p q = q ∨ r p q = r q p) (p q : X) :
    (permR inv p * permR inv q) ^ 2 = 1 ∨ (permR inv p * permR inv q) ^ 3 = 1 := by
  have hp := permR_sq inv p
  have hq := permR_sq inv q
  have h₁ := permR_tri inv dist p q
  have h₂ := permR_tri inv dist q p
  rcases hpq p q with h | h
  · left
    rw [h] at h₁
    calc
      (permR inv p * permR inv q) ^ 2 =
          (permR inv p * permR inv q * permR inv p) * permR inv q := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by rw [h₁, ← pow_two, hq]
  · right
    rw [h, ← h₂] at h₁
    calc
      (permR inv p * permR inv q) ^ 3 =
          (permR inv p * permR inv q * permR inv p) *
            (permR inv q * permR inv p * permR inv q) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = permR inv (r p q) ^ 2 := by
        rw [← h₁, permR_tri inv dist p q, pow_two]
      _ = 1 := permR_sq inv (r p q)

private def preserving (r : X → X → X) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ p q, g (r p q) = r (g p) (g q)}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg p q => by
    change f (g (r p q)) = r (f (g p)) (f (g q))
    rw [hg p q, hf]
  inv_mem' := fun {f} hf p q => by
    apply f.injective
    change f (f.symm (r p q)) = f (r (f.symm p) (f.symm q))
    rw [hf, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]

include inv dist in
private lemma reflection_group
    (pairLaw : ∀ p q, r p q = q ∨ r p q = r q p)
    (hg : FiveGenerated r) :
    ∃ (G : Type) (grp : Group G) (d : Fin 5 → G) (D : Set G),
      @FiveReflections G grp d D ∧ Nonempty (X ↪ Fin 5 × G) := by
  obtain ⟨d, hg⟩ := hg
  let K := Subgroup.closure (Set.range (permR inv ∘ d))
  have hd (i : Fin 5) : permR inv (d i) ∈ K := Subgroup.subset_closure ⟨i, rfl⟩
  have hmem (x : X) : permR inv x ∈ K := by
    let S : Set X := {p | permR inv p ∈ K}
    have hs : S = Set.univ := hg S hd (fun p q hp hq => by
      change permR inv (r p q) ∈ K
      rw [← permR_tri inv dist]
      exact K.mul_mem (K.mul_mem hp hq) hp)
    change x ∈ S
    rw [hs]
    exact Set.mem_univ x
  have hpres : K ≤ preserving r := by
    apply (Subgroup.closure_le (preserving r)).2
    rintro _ ⟨i, rfl⟩
    exact dist (d i)
  let e (p : X) : K := ⟨permR inv p, hmem p⟩
  let D := Set.range e
  refine ⟨K, inferInstance, e ∘ d, D, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · let A := Subgroup.closure (Set.range (e ∘ d))
    have hm : A.map K.subtype = K := by
      change (Subgroup.closure (Set.range (e ∘ d))).map K.subtype = K
      rw [MonoidHom.map_closure, ← Set.range_comp]
      rfl
    apply top_unique
    intro x _
    have hx : (x : Equiv.Perm X) ∈ A.map K.subtype := by
      rw [hm]
      exact x.property
    obtain ⟨y, hy, he⟩ := hx
    exact (Subtype.ext he : y = x) ▸ hy
  · intro i
    exact ⟨d i, rfl⟩
  · rintro g _ ⟨x, rfl⟩
    refine ⟨g.val x, Subtype.ext ?_⟩
    have h₀ := hpres g.property
    ext p
    change r (g.val x) p = g.val (r x (g.val.symm p))
    rw [h₀ x (g.val.symm p), g.val.apply_symm_apply]
  · rintro _ ⟨x, rfl⟩
    exact Subtype.ext (permR_sq inv x)
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact (permR_pair inv dist pairLaw x y).imp Subtype.ext Subtype.ext
  · let f : Fin 5 × K → X := fun z => z.2.val (d z.1)
    have hf : Function.Surjective f := by
      have hS : Set.range f = Set.univ := hg _ (fun i => ⟨(i, 1), rfl⟩) (by
        intro p q _ hq
        obtain ⟨⟨i, g⟩, rfl⟩ := hq
        exact ⟨(i, e p * g), rfl⟩)
      intro x
      have hh : x ∈ Set.range f := by
        rw [hS]
        exact Set.mem_univ x
      exact hh
    obtain ⟨choose, hchoose⟩ := hf.hasRightInverse
    exact ⟨⟨choose, hchoose.injective⟩⟩

end

end ReflectionProof

open ReflectionProof in
theorem OMA.solution : OMA.R_mo_487456_R1_H3_R1_H3_R1.H1 := by
  intro L _ hL
  obtain ⟨⟨a, b, c, hgen⟩, ord⟩ := hL
  obtain ⟨G, grp, d, D, hD, ⟨e⟩⟩ :=
    reflection_group reflect_invol reflect_distrib (reflect_pair ord) (reflect_generates hgen)
  rcases hD with ⟨gen, mem, conj, sq, prod⟩
  exact ⟨G, grp, d, D, gen, mem, conj, sq, prod, ⟨(⟨fun x : L => (0, x), fun _ _ h => congrArg Prod.snd h⟩ :
    L ↪ Point L).trans e⟩⟩

