import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step mo-440101.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-440101.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @MonMothma1ABY
-- H1 := ∀ (L : Type) [Group L] [Finite L] (R : Subgroup L),     let q := (Nat.card L).minFac     (q^2+q-1) * Nat.card L ^ 2 <       q^3 * Nat.card {z : L × L // ⁅z.1,z.2⁆ ∈ R} →       commutator L ≤ R

open scoped commutatorElement
variable {G : Type} [Group G]

-- For finite R, one-sided normalization is enough.
private lemma normalizer_if [Finite G] (R : Subgroup G) (g : G)
    (h : ∀ r ∈ R, g*r*g⁻¹ ∈ R) : g ∈ Subgroup.normalizer (R : Set G) := by
  let f : R → R := fun r => ⟨g*r.val*g⁻¹,h _ r.property⟩
  have hi : Function.Injective f := by
    intro a b he
    have eq : g*a.val*g⁻¹ = g*b.val*g⁻¹ := congrArg (fun u : R => u.val) he
    exact Subtype.ext (mul_left_cancel (mul_right_cancel eq))
  apply Subgroup.mem_normalizer_iff.mpr
  intro r
  refine ⟨h r, fun hr => ?_⟩
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective hi (⟨g*r*g⁻¹,hr⟩ : R)
  have eq : g*t.val*g⁻¹ = g*r*g⁻¹ := congrArg (fun u : R => u.val) ht
  exact (mul_left_cancel (mul_right_cancel eq) : t.val = r) ▸ t.property

-- If R is not normal use its normalizer. Otherwise pull back the
-- centralizer of a noncentral element modulo R. In either case B is
-- proper, and each row x outside B has a failure with second entry in B.
private lemma blocking_choice [Finite G] (R : Subgroup G) (hne : ¬ commutator G ≤ R) :
    ∃ B : Subgroup G, B ≠ ⊤ ∧
      B ≤ Subgroup.normalizer (R : Set G) ∧ ∀ x ∉ B, ∃ t ∈ B, ⁅x,t⁆ ∉ R := by
  classical
  by_cases h : R.Normal
  · let : R.Normal := h
    let q := QuotientGroup.mk' R
    have he : ∃ u v : G, ⁅u,v⁆ ∉ R := by
      by_contra! hh
      exact hne (Subgroup.commutator_le.mpr (fun a _ b _ => hh a b))
    obtain ⟨u,v,hv⟩ := he
    let B := (Subgroup.centralizer ({q v} : Set (G ⧸ R))).comap q
    have hb (x : G) : x ∈ B ↔ ⁅x,v⁆ ∈ R := by
      change q x ∈ Subgroup.centralizer {q v} ↔ _
      rw [Subgroup.mem_centralizer_singleton_iff, ← commutatorElement_eq_one_iff_mul_comm,
        ← map_commutatorElement]
      exact QuotientGroup.eq_one_iff ⁅x,v⁆
    have hn : B ≠ ⊤ := fun htop => hv ((hb u).mp (by rw [htop]; trivial))
    have hvB : v ∈ B := Subgroup.mem_centralizer_singleton_iff.mpr rfl
    exact ⟨B,hn,by rw [Subgroup.normalizer_eq_top_iff.mpr h]; exact le_top,
      fun x hx => ⟨v,hvB,mt (hb x).mpr hx⟩⟩
  · refine ⟨Subgroup.normalizer (R : Set G),mt Subgroup.normalizer_eq_top_iff.mp h,le_rfl,?_⟩
    intro x hx
    have he : ∃ t ∈ R, x*t*x⁻¹ ∉ R := by
      by_contra! hh
      exact hx (normalizer_if R x hh)
    obtain ⟨t,ht,hx'⟩ := he
    have ht' : t ∈ Subgroup.normalizer (R : Set G) := Subgroup.le_normalizer ht
    refine ⟨t,ht',?_⟩
    intro hc
    apply hx'
    simpa only [commutatorElement_def, mul_assoc, inv_mul_cancel, mul_one] using R.mul_mem hc ht

-- The successful second entries need not form a subgroup of G.
-- Their intersection with B is a subgroup A of B. Representatives
-- of distinct cosets of A translate the ENTIRE row disjointly.
private lemma small_index [Finite G] (A : Subgroup G) (ha : A ≠ ⊤) :
    2 ≤ A.index := by
  have h0 := Subgroup.index_ne_zero_of_finite (H := A)
  have h1 := mt Subgroup.index_eq_one.mp ha
  omega

private lemma selections [Finite G] {R B : Subgroup G} {x : G}
    (hn : B ≤ Subgroup.normalizer (R : Set G)) (h : ∃ t ∈ B, ⁅x,t⁆ ∉ R) :
    ∃ f : Fin (Nat.card G).minFac → G, (∀ i, f i ∈ B) ∧
     (∀ i j y z, ⁅x,y⁆ ∈ R → ⁅x,z⁆ ∈ R → f i*y = f j*z → i = j ∧ y = z) := by
  let A : Subgroup B := {
    carrier := {u | ⁅x,u.val⁆ ∈ R}
    one_mem' := by change ⁅x,(1:G)⁆ ∈ R; simp [commutatorElement_def]
    mul_mem' := by
      intro a b ha hb
      change ⁅x,a.val*b.val⁆ ∈ R
      rw [show ⁅x,a.val*b.val⁆ = ⁅x,a.val⁆ * (a.val * ⁅x,b.val⁆ * a.val⁻¹) by
        simp only [commutatorElement_def]; group]
      exact R.mul_mem ha ((Subgroup.mem_normalizer_iff.mp (hn a.property) _).mp hb)
    inv_mem' := by
      intro a ha
      change ⁅x,a.val⁻¹⁆ ∈ R
      rw [show ⁅x,a.val⁻¹⁆ = a.val⁻¹ * ⁅x,a.val⁆⁻¹ * a.val by
        simp only [commutatorElement_def]; group]
      exact (Subgroup.mem_normalizer_iff''.mp (hn a.property) _).mp (R.inv_mem ha) }
  obtain ⟨t,ht,hne⟩ := h
  have ha : A ≠ ⊤ := by
    intro he
    exact hne (show (⟨t,ht⟩ : B) ∈ A by rw [he]; trivial)
  have hi := Nat.minFac_le_of_dvd (small_index A ha)
    (dvd_trans A.index_dvd_card B.card_subgroup_dvd_card)
  let : Fintype (B ⧸ A) := Fintype.ofFinite _
  rw [A.index_eq_card,@Nat.card_eq_fintype_card (B ⧸ A) _] at hi
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (Nat.card G).minFac) ≤ Fintype.card (B ⧸ A) by simpa only [Fintype.card_fin] using hi)
  let f := fun i => (g i).out.val
  have hf : ∀ i, f i ∈ B := fun i => (g i).out.property
  refine ⟨f,hf,?_⟩
  intro i j y z hy hz he
  let u := (f j)⁻¹ * f i
  have hu : u ∈ B := B.mul_mem (B.inv_mem (hf j)) (hf i)
  have hz' : z = u*y := by
    unfold u
    rw [mul_assoc,he,inv_mul_cancel_left]
  have hc : ⁅x,u⁆ ∈ R := by
    have hconj := (Subgroup.mem_normalizer_iff.mp (hn hu) _).mp hy
    rw [hz'] at hz
    rw [show ⁅x,u⁆ = ⁅x,u*y⁆ * (u * ⁅x,y⁆ * u⁻¹)⁻¹ by
      simp only [commutatorElement_def]; group]
    exact R.mul_mem hz (R.inv_mem hconj)
  have hu' : (g j).out⁻¹ * (g i).out ∈ A := by
    exact hc
  have hji : j = i := by
    apply g.injective
    simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr hu')
  subst j
  exact ⟨rfl,mul_left_cancel he⟩

-- Move the second coordinate when the first is outside B, and
-- the first coordinate otherwise. The two images are disjoint by
-- membership of their first coordinate in B. Reserve B × B itself.
private lemma outside_bound [Finite G] (R B : Subgroup G)
    (hn : B ≤ Subgroup.normalizer (R : Set G))
    (h : ∀ x ∉ B, ∃ t ∈ B, ⁅x,t⁆ ∉ R) :
    let S := {z : G × G // ⁅z.1,z.2⁆ ∈ R ∧ ¬(z.1 ∈ B ∧ z.2 ∈ B)}
    (Nat.card G).minFac * Nat.card S + Nat.card B ^ 2 ≤ Nat.card G ^ 2 := by
  classical
  intro S
  let q := (Nat.card G).minFac
  choose! t ht hm using fun x hx => selections hn (h x hx)
  have swap (x y : G) : ⁅y,x⁆ ∈ R ↔ ⁅x,y⁆ ∈ R := by
    rw [← commutatorElement_inv,Subgroup.inv_mem_iff]
  let f : Fin q × S → G × G := fun ⟨i,z⟩ =>
    if z.val.1 ∈ B then (t z.val.2 i*z.val.1,z.val.2)
    else (z.val.1,t z.val.1 i*z.val.2)
  have out (i : Fin q) (z : S) : ¬ ((f (i,z)).1 ∈ B ∧ (f (i,z)).2 ∈ B) := by
    by_cases hx : z.val.1 ∈ B
    · have hy : z.val.2 ∉ B := fun hy => z.property.2 ⟨hx,hy⟩
      simp [f,hx,hy]
    · simp [f,hx]
  have hf : Function.Injective f := by
    rintro ⟨i,⟨⟨a,b⟩,ha,hb⟩⟩ ⟨j,⟨⟨c,d⟩,hc,hd⟩⟩ he
    simp only [f] at he
    change (⁅a,b⁆ ∈ R) at ha
    change (⁅c,d⁆ ∈ R) at hc
    split_ifs at he with h1 h2 h3
      <;> obtain ⟨hx,hy⟩ := Prod.mk.inj he
    · subst d
      have hbo : b ∉ B := fun h => hb ⟨h1,h⟩
      obtain ⟨rfl,rfl⟩ := hm b hbo i j a c ((swap _ _).mpr ha) ((swap _ _).mpr hc) hx
      rfl
    · have hbo : b ∉ B := fun h => hb ⟨h1,h⟩
      exact (h2 (hx ▸ B.mul_mem (ht b hbo i) h1)).elim
    · have hdo : d ∉ B := fun h => hd ⟨h3,h⟩
      exact (h1 (hx.symm ▸ B.mul_mem (ht d hdo j) h3)).elim
    · subst c
      obtain ⟨rfl,rfl⟩ := hm a h1 i j b d ha hc hy
      rfl
  let e : ((Fin q × S) ⊕ (B × B)) → G × G :=
    Sum.elim f (fun w => (w.1.val,w.2.val))
  have hi : Function.Injective e := by
    rintro (⟨i,z⟩|⟨a,b⟩) (⟨j,w⟩|⟨c,d⟩) he
    · exact congrArg Sum.inl (hf he)
    · exact (out i z (by change f (i,z) = (c.val,d.val) at he; rw [he]; exact ⟨c.property,d.property⟩)).elim
    · exact (out j w (by change (a.val,b.val) = f (j,w) at he; rw [← he]; exact ⟨a.property,b.property⟩)).elim
    · have hh : (a.val,b.val) = (c.val,d.val) := he
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (Prod.mk.inj hh).1)
        (Subtype.ext (Prod.mk.inj hh).2))
  have hle := Nat.card_le_card_of_injective e hi
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_fin] at hle
  simpa only [sq] using hle

-- The remaining successful pairs consume at most the whole square.
private lemma success_bound [Finite G] (R B : Subgroup G) :
    let S := {z : G × G // ⁅z.1,z.2⁆ ∈ R ∧ ¬(z.1 ∈ B ∧ z.2 ∈ B)}
    Nat.card {z : G × G // ⁅z.1,z.2⁆ ∈ R} ≤ Nat.card S + Nat.card B ^ 2 := by
  classical
  intro S
  let F := {z : G × G // ⁅z.1,z.2⁆ ∈ R}
  let f : F → S ⊕ (B × B) := fun z =>
    if h : z.val.1 ∈ B ∧ z.val.2 ∈ B then
      Sum.inr (⟨z.val.1,h.1⟩,⟨z.val.2,h.2⟩)
    else Sum.inl ⟨z.val,z.property,h⟩
  let u : S ⊕ (B × B) → G × G := Sum.elim (fun z => z.val) (fun z => (z.1.val,z.2.val))
  have h (z : F) : u (f z) = z.val := by unfold f; split <;> rfl
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← h x,he,h]
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum,Nat.card_prod] at hb
  simpa only [sq] using hb

-- Write g = |G|, b = |B|, a for all successes, s for successes
-- outside B × B. From q s + b² ≤ g² and a ≤ s + b² we obtain
-- q a ≤ g² + (q-1) b². Now use q b ≤ g.
private lemma count_arithmetic (q g b a s : ℕ) (hq : 0 < q) (hb : q*b ≤ g)
    (ha : a ≤ s+b^2) (hs : q*s+b^2 ≤ g^2) :
    q^3*a ≤ (q^2+q-1)*g^2 := by
  have h1 : q*a + b^2 ≤ g^2 + q*b^2 := by nlinarith [Nat.mul_le_mul_left q ha]
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  have h2 := Nat.mul_le_mul_left (q^2) h1
  have h3 := Nat.mul_self_le_mul_self hb
  have h4 := Nat.mul_le_mul_left (q-1) h3
  rw [Nat.sub_mul, Nat.sub_mul] at h4
  have h5 : q*(q*b*(q*b)) + g*g ≤ q*(g*g) + (q*b*(q*b)) := by
    nlinarith [Nat.sub_add_cancel (Nat.le_mul_of_pos_left (q*b*(q*b)) hq),
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left (g*g) hq)]
  nlinarith

private lemma commutator_mass [Finite G] (R : Subgroup G)
    (h : let q := (Nat.card G).minFac
         (q^2+q-1) * Nat.card G ^ 2 < q^3 * Nat.card {z : G × G // ⁅z.1,z.2⁆ ∈ R}) :
    commutator G ≤ R := by
  by_contra hn
  obtain ⟨B,hb,hN,ht⟩ := blocking_choice R hn
  have hq := Nat.minFac_le_of_dvd (small_index B hb) B.index_dvd_card
  have hcard := (Nat.mul_le_mul_right (Nat.card B) hq).trans_eq B.index_mul_card
  exact h.not_ge (count_arithmetic _ _ _ _ _ (Nat.minFac_pos _) hcard
    (success_bound R B) (outside_bound R B hN ht))

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro L gL fL R
  exact commutator_mass R
