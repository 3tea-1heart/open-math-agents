import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R2
import Mathlib

/-!
# Signed grid matchings for the interior slice step

For the Jacobian in the reduction of Friedland's Conjecture 5.1
(arXiv:0805.3777), think of rows as cells and of columns as axis vertices
with one color per summand. Omit a fixed vertex on each of the last two axes
in every color. The dimension count is exactly Hall's condition for this
smaller set of slots (`matching`).

Multiplying each column by its own variable makes the nonzero entries
in a row identical within each color. The exponent vector then records
just the one-dimensional margins of the colored cells. The determinant
test `grid` asks if even and odd admissible permutations differ in number
for some margins. In the perfect case `perfect_iff` proves that *any*
pinned matching tests surjectivity. With slack, H2 allows choosing the
columns. The two signed counting assertions H1 and H2 remain open.
-/

open Finset

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c+1 < (a-1)*(b-1) →
    (c+1=b+(a-3) → ∀ d : ℕ, 12≤d → d%4=0 → a=2*d+2 → 2*b<d*(4*d-1)) →
    let r := (a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2))
    a*b*(c+1) = r*(a+b+(c+1)-2) →
    let I := (Fin a × Fin b) × Fin (c+1)
    let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let E := fun (x : I) (v : V) =>
      v.2 = .inl x.1.1 ∨ v.2 = .inr (.inl x.1.2) ∨ v.2 = .inr (.inr x.2)
    let w := fun (x : I) (v : V) =>
      (Finsupp.single ((v.1, Sum.inl x.1.1) : V) 1 +
       Finsupp.single ((v.1, Sum.inr (Sum.inl x.1.2)) : V) 1 +
       Finsupp.single ((v.1, Sum.inr (Sum.inr x.2)) : V) 1 : V →₀ ℕ)
    let win := fun f : I → V => ∃ D : V →₀ ℕ, (∑ σ : Equiv.Perm I,
      if (∀ i, E (σ i) (f i)) ∧ ∑ i, w (σ i) (f i) = D then
        (Equiv.Perm.sign σ : ℤ) else 0 : ℤ) ≠ 0
    ∀ j₀ : Fin b, ∀ k₀ : Fin (c+1), ∀ f : I → V, Function.Injective f →
      (∀ x, (f x).2 = .inl x.1.1 ∨
        ((f x).2 = .inr (.inl x.1.2) ∧ x.1.2 ≠ j₀) ∨
        ((f x).2 = .inr (.inr x.2) ∧ x.2 ≠ k₀)) → win f

def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c+1 < (a-1)*(b-1) →
    (c+1=b+(a-3) → ∀ d : ℕ, 12≤d → d%4=0 → a=2*d+2 → 2*b<d*(4*d-1)) →
    let r := (a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2))
    a*b*(c+1) < r*(a+b+(c+1)-2) →
    let I := (Fin a × Fin b) × Fin (c+1)
    let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let E := fun (x : I) (v : V) =>
      v.2 = .inl x.1.1 ∨ v.2 = .inr (.inl x.1.2) ∨ v.2 = .inr (.inr x.2)
    let w := fun (x : I) (v : V) =>
      (Finsupp.single ((v.1, Sum.inl x.1.1) : V) 1 +
       Finsupp.single ((v.1, Sum.inr (Sum.inl x.1.2)) : V) 1 +
       Finsupp.single ((v.1, Sum.inr (Sum.inr x.2)) : V) 1 : V →₀ ℕ)
    let win := fun f : I → V => ∃ D : V →₀ ℕ, (∑ σ : Equiv.Perm I,
      if (∀ i, E (σ i) (f i)) ∧ ∑ i, w (σ i) (f i) = D then
        (Equiv.Perm.sign σ : ℤ) else 0 : ℤ) ≠ 0
    ∃ f : I → V, win f

theorem shrink {u v w U r : ℕ} (hu : u ≤ U) (hv : 0 < v) (hw : 0 < w)
    (h : U*v*w ≤ r*(U+v+w-2)) : u*v*w ≤ r*(u+v+w-2) := by
  have e : U+v+w-2 = (u+v+w-2)+(U-u) := by omega
  by_cases hsmall : v*w ≤ r
  · rw [mul_assoc, mul_comm u]
    exact Nat.mul_le_mul hsmall (by omega)
  · have hle := Nat.mul_le_mul_left (U-u) (le_of_not_ge hsmall)
    rw [e] at h
    have he : U = u+(U-u) := by omega
    nlinarith only [hle,h,congrArg (fun x : ℕ => x*v*w) he]

theorem subbox {a b c r u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hua : u ≤ a) (hvb : v ≤ b) (hwc : w ≤ c) (h : a*b*c ≤ r*(a+b+c-2)) :
    u*v*w ≤ r*(u+v+w-2) := by
  have h₁ := shrink hua (hv.trans_le hvb) (hw.trans_le hwc) h
  rw [mul_comm u b, add_comm u b] at h₁
  have h₂ := shrink hvb hu (hw.trans_le hwc) h₁
  have h₃ : c*u*v ≤ r*(c+u+v-2) := by
    rw [show c*u*v = v*u*c by ring, show c+u+v = v+u+c by omega]
    exact h₂
  rw [show u*v*w = w*u*v by ring, show u+v+w = w+u+v by omega]
  exact shrink hwc hu hv h₃

/-- Exact threshold for an ordinary matching, even with two slots
deleted from each summand. The deleted indices need not be special. -/
theorem matching {a b c r : ℕ} (j₀ : Fin b) (k₀ : Fin c) :
    a*b*c ≤ r*(a+b+c-2) ↔
    ∃ f : ((Fin a × Fin b) × Fin c) → Fin r × (Fin a ⊕ (Fin b ⊕ Fin c)),
      Function.Injective f ∧ ∀ x,
      (f x).2 = .inl x.1.1 ∨
      ((f x).2 = .inr (.inl x.1.2) ∧ x.1.2 ≠ j₀) ∨
      ((f x).2 = .inr (.inr x.2) ∧ x.2 ≠ k₀) := by
  let R := (Fin a × Fin b) × Fin c
  let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let N := fun x : R => (univ : Finset V).filter fun y =>
      y.2 = .inl x.1.1 ∨
      (y.2 = .inr (.inl x.1.2) ∧ x.1.2 ≠ j₀) ∨ (y.2 = .inr (.inr x.2) ∧ x.2 ≠ k₀)
  have mem (x : R) (y : V) : y ∈ N x ↔
      y.2 = .inl x.1.1 ∨
      (y.2 = .inr (.inl x.1.2) ∧ x.1.2 ≠ j₀) ∨ (y.2 = .inr (.inr x.2) ∧ x.2 ≠ k₀) := by
    simp [N]
  constructor
  · intro h
    suffices ht : ∀ S : Finset R, S.card ≤ (S.biUnion N).card by
      obtain ⟨f,hf,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp ht
      exact ⟨f,hf,fun x => (mem x _).mp (hg x)⟩
    intro S
    by_cases he : S = ∅
    · simp [he]
    have hs := Finset.nonempty_iff_ne_empty.mpr he
    let I := S.image (fun x => x.1.1)
    let J := S.image (fun x => x.1.2)
    let K := S.image (fun x => x.2)
    have hb : S ⊆ (I ×ˢ J) ×ˢ K := by
      intro x hx
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,
        mem_image_of_mem _ hx⟩
    have hh : (univ : Finset (Fin r)) ×ˢ (I.disjSum ((J.erase j₀).disjSum (K.erase k₀)))
        ⊆ S.biUnion N := by
      rintro ⟨t,i|j|k⟩ hy
      · simp [I] at hy
        obtain ⟨x,hx,rfl⟩ := hy
        exact mem_biUnion.mpr ⟨x,hx,(mem x _).mpr (.inl rfl)⟩
      · simp [J] at hy
        obtain ⟨hne,x,hx,rfl⟩ := hy
        exact mem_biUnion.mpr ⟨x,hx,(mem x _).mpr (.inr (.inl ⟨rfl,hne⟩))⟩
      · simp [K] at hy
        obtain ⟨hne,x,hx,rfl⟩ := hy
        exact mem_biUnion.mpr ⟨x,hx,(mem x _).mpr (.inr (.inr ⟨rfl,hne⟩))⟩
    have b₁ : S.card ≤ I.card * J.card * K.card :=
      (card_le_card hb).trans_eq ((card_product _ _).trans (by rw [card_product]))
    have b₂ := card_le_card hh
    simp only [card_product, card_disjSum, card_univ, Fintype.card_fin] at b₂
    refine b₁.trans (le_trans ?_ b₂)
    refine (subbox (a:=a) (b:=b) (c:=c) (u:=I.card) (v:=J.card) (w:=K.card) (card_pos.mpr (hs.image _)) (card_pos.mpr (hs.image _))
      (card_pos.mpr (hs.image _)) (by simpa using card_le_univ I)
      (by simpa using card_le_univ J) (by simpa using card_le_univ K) h).trans ?_
    apply Nat.mul_le_mul_left
    have hj := Finset.pred_card_le_card_erase (s := J) (a := j₀)
    have hk := Finset.pred_card_le_card_erase (s := K) (a := k₀)
    omega
  · rintro ⟨f,hf,hh⟩
    let D := (univ : Finset (Fin r)) ×ˢ ((univ : Finset (Fin a)).disjSum
      (((univ : Finset (Fin b)).erase j₀).disjSum ((univ : Finset (Fin c)).erase k₀)))
    have he : univ.image f ⊆ D := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      apply mem_product.mpr
      refine ⟨mem_univ _,?_⟩
      rcases hh x with h|⟨h,h'⟩|⟨h,h'⟩ <;> rw [h] <;> simp_all
    have h := card_le_card he
    rw [card_image_of_injective _ hf] at h
    simp [D,Fintype.card_prod] at h
    rw [show a+b+c-2 = a + (b-1+(c-1)) by have := j₀.isLt; have := k₀.isLt; omega]
    exact h

open MvPolynomial

theorem product_monomials {I V : Type} (s : Finset I) (w : I → V →₀ ℕ) :
    (∏ i ∈ s, monomial (w i) (1 : ℂ)) = monomial (∑ i ∈ s, w i) (1 : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, monomial_mul, one_mul]

theorem signed_coeff {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (E : I → V → Prop) [inst : ∀ i v, Decidable (E i v)]
    (w : I → V → V →₀ ℕ) (P : Matrix I V (MvPolynomial V ℂ))
    (h : ∀ i v, P i v = if E i v then monomial (w i v) 1 else 0)
    (f : I → V) (D : V →₀ ℕ) :
    coeff D (P.submatrix id f).det =
    ((∑ σ : Equiv.Perm I,
      if (∀ i, E (σ i) (f i)) ∧ ∑ i, w (σ i) (f i) = D then
        (Equiv.Perm.sign σ : ℤ) else 0 : ℤ) : ℂ) := by
  rw [Matrix.det_apply, coeff_sum, Int.cast_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.submatrix_apply,id_eq,h,Finset.prod_ite_zero,Finset.mem_univ,
    forall_const, Units.smul_def]
  by_cases hσ : ∀ i, E (σ i) (f i)
  · rw [if_pos hσ, product_monomials, coeff_smul, coeff_monomial]
    by_cases e : ∑ i, w (σ i) (f i) = D <;> simp [e, hσ]
  · rw [if_neg hσ]
    simp [hσ]

theorem minor_test {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (E : I → V → Prop) [inst : ∀ i v, Decidable (E i v)]
    (w : I → V → V →₀ ℕ) (P : Matrix I V (MvPolynomial V ℂ))
    (h : ∀ i v, P i v = if E i v then monomial (w i v) 1 else 0)
    (f : I → V) :
    (P.submatrix id f).det ≠ 0 ↔
    ∃ D : V →₀ ℕ, (∑ σ : Equiv.Perm I,
      if (∀ i, E (σ i) (f i)) ∧ ∑ i, w (σ i) (f i) = D then
        (Equiv.Perm.sign σ : ℤ) else 0 : ℤ) ≠ 0 := by
  constructor
  · intro hd
    by_contra! hz
    apply hd
    apply MvPolynomial.ext
    intro D
    rw [signed_coeff E w P h f D, hz D]
    simp
  · rintro ⟨D,hd⟩ hzero
    have hh := signed_coeff E w P h f D
    rw [hzero, coeff_zero, eq_comm] at hh
    exact hd (by exact_mod_cast hh)

theorem full_of_minor {I V : Type} [Fintype I] [Fintype V] [DecidableEq I]
    (P : Matrix I V (MvPolynomial V ℂ)) (f : I → V)
    (h : (P.submatrix id f).det ≠ 0) :
    (P.map (algebraMap (MvPolynomial V ℂ) (FractionRing (MvPolynomial V ℂ)))).rank =
      Fintype.card I := by
  let R := MvPolynomial V ℂ
  let K := FractionRing R
  let φ := algebraMap R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  have hu : IsUnit ((P.map φ).submatrix id f) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (φ.mapMatrix (P.submatrix id f)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun e => h (inj (e.trans (map_zero φ).symm))
  exact le_antisymm (Matrix.rank_le_card_height _) (by
    rw [← Matrix.rank_of_isUnit _ hu]
    exact Matrix.rank_submatrix_le _ _ _)

theorem rescaled_iff {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (E : I → V → Prop) [inst : ∀ i v, Decidable (E i v)]
    (w : I → V → V →₀ ℕ) (P : Matrix I V (MvPolynomial V ℂ))
    (h : ∀ i v, X v * P i v = if E i v then monomial (w i v) 1 else 0)
    (f : I → V) :
    (P.submatrix id f).det ≠ 0 ↔
    ∃ D : V →₀ ℕ, (∑ σ : Equiv.Perm I,
      if (∀ i, E (σ i) (f i)) ∧ ∑ i, w (σ i) (f i) = D then
        (Equiv.Perm.sign σ : ℤ) else 0 : ℤ) ≠ 0 := by
  let Q : Matrix I V (MvPolynomial V ℂ) := fun i v => X v * P i v
  rw [← minor_test E w Q h f]
  have he : (Q.submatrix id f).det = (∏ i, X (f i)) * (P.submatrix id f).det :=
    Matrix.det_mul_row (fun i => X (f i)) (P.submatrix id f)
  rw [he, mul_ne_zero_iff]
  exact (and_iff_right (Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)).symm

set_option maxHeartbeats 600000 in
theorem grid {a b c r : ℕ}
    (P : Matrix ((Fin a × Fin b) × Fin (c+1)) (Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1))))
      (MvPolynomial (Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))) ℂ))
    (hp : ∀ x t v, P x (t,v) =
      v.elim (fun i => if i=x.1.1 then X (t,.inr (.inl x.1.2))*X (t,.inr (.inr x.2)) else 0)
        (Sum.elim (fun j => if j=x.1.2 then X (t,.inl x.1.1)*X (t,.inr (.inr x.2)) else 0)
          (fun k => if k=x.2 then X (t,.inl x.1.1)*X (t,.inr (.inl x.1.2)) else 0))) :
    let I := (Fin a × Fin b) × Fin (c+1)
    let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let E := fun (x : I) (v : V) =>
      v.2 = .inl x.1.1 ∨ v.2 = .inr (.inl x.1.2) ∨ v.2 = .inr (.inr x.2)
    let w := fun (x : I) (v : V) =>
      (Finsupp.single ((v.1, Sum.inl x.1.1) : V) 1 +
       Finsupp.single ((v.1, Sum.inr (Sum.inl x.1.2)) : V) 1 +
       Finsupp.single ((v.1, Sum.inr (Sum.inr x.2)) : V) 1 : V →₀ ℕ)
    let win := fun f : I → V => ∃ D : V →₀ ℕ, (∑ σ : Equiv.Perm I,
      if (∀ i, E (σ i) (f i)) ∧ ∑ i, w (σ i) (f i) = D then
        (Equiv.Perm.sign σ : ℤ) else 0 : ℤ) ≠ 0
    ∀ f : I → V, (P.submatrix id f).det ≠ 0 ↔ win f := by
  intro I V E w win f
  apply rescaled_iff E w P _ f
  rintro ⟨⟨i,j⟩,k⟩ ⟨t,u|v|z⟩ <;> rw [hp] <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · by_cases h : u=i
    · subst u
      simp [E, w, X, monomial_mul, add_assoc]
    · simp [E,h]
  · by_cases h : v=j
    · subst v
      simp [E, w, X, monomial_mul, add_assoc]
      exact add_left_comm _ _ _
    · simp [E,h]
  · by_cases h : z=k
    · subst z
      simp [E, w, X, monomial_mul]
      exact add_comm _ _
    · simp [E,h]

open Matrix

/-- The two missing slots per summand are redundant. The weighted sums
over each of the three axes agree, so a left-kernel vector killing
the retained columns also kills the omitted ones. -/
theorem pinned {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
    {a b c r : ℕ} (j₀ : Fin b) (k₀ : Fin c)
    (G : Matrix I (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) K)
    (z : (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) → K) (hz : ∀ u, z u ≠ 0)
    (eq : ∀ x t,
      (∑ i : Fin a, G x (t,.inl i) * z (t,.inl i)) =
        (∑ j : Fin b, G x (t,.inr (.inl j)) * z (t,.inr (.inl j))) ∧
      (∑ i : Fin a, G x (t,.inl i) * z (t,.inl i)) =
        (∑ k : Fin c, G x (t,.inr (.inr k)) * z (t,.inr (.inr k))))
    (f : I → Fin r × (Fin a ⊕ (Fin b ⊕ Fin c)))
    (cover : ∀ u : Fin r × (Fin a ⊕ (Fin b ⊕ Fin c)), u.2 ≠ Sum.inr (Sum.inl j₀) → u.2 ≠ Sum.inr (Sum.inr k₀) →
      ∃ i, f i = u)
    (hs : Function.Surjective G.mulVec) : (G.submatrix id f).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.vecMul_injective_iff_isUnit]
  intro v w he
  let u := v-w
  have hu : u ᵥ* (G.submatrix id f) = 0 := by
    unfold u
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr he
  let g := u ᵥ* G
  have vanish (y : Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) (hj : y.2 ≠ Sum.inr (Sum.inl j₀)) (hk : y.2 ≠ Sum.inr (Sum.inr k₀)) :
      g y = 0 := by
    obtain ⟨i,rfl⟩ := cover y hj hk
    exact congrFun hu i
  have hx (t : Fin r) : (∑ i : Fin a, g (t,.inl i) * z (t,.inl i)) = 0 := by
    exact sum_eq_zero fun i _ => by rw [vanish _ (by simp) (by simp),zero_mul]
  have transfer {A : Type} [Fintype A] [DecidableEq A] (t : Fin r)
      (q : A → Fin r × (Fin a ⊕ (Fin b ⊕ Fin c)))
      (l : A) (hv : ∀ i, i ≠ l → g (q i) = 0)
      (hr : ∀ x, (∑ i : Fin a, G x (t,.inl i) * z (t,.inl i)) =
        ∑ i, G x (q i) * z (q i)) : g (q l) = 0 := by
    have h : (∑ i, g (q i) * z (q i)) = ∑ i : Fin a, g (t,.inl i) * z (t,.inl i) := by
      simp only [g, Matrix.vecMul, dotProduct, sum_mul, mul_assoc]
      rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset I)) (f := fun i x =>
        u x * (G x (t,Sum.inl i) * z (t,Sum.inl i)))]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, ← mul_sum, hr x]
    rw [hx, sum_eq_single l] at h
    · exact (mul_eq_zero.mp h).resolve_right (hz _)
    · exact fun i _ hi => by rw [hv i hi, zero_mul]
    · simp
  have hzero : u ᵥ* G = 0 := by
    funext y
    change g y = 0
    rcases y with ⟨t,i|j|k⟩
    · exact vanish _ (by simp) (by simp)
    · by_cases e : j = j₀
      · subst j
        exact transfer t (fun j => (t,.inr (.inl j))) j₀
          (fun i hi => vanish _ (by simp [hi]) (by simp)) (fun x => (eq x t).1)
      · exact vanish _ (by simp [e]) (by simp)
    · by_cases e : k = k₀
      · subst k
        exact transfer t (fun k => (t,.inr (.inr k))) k₀
          (fun i hi => vanish _ (by simp) (by simp [hi])) (fun x => (eq x t).2)
      · exact vanish _ (by simp) (by simp [e])
  apply sub_eq_zero.mp
  funext i
  obtain ⟨x,hx⟩ := hs (Pi.single i 1)
  have h : u ⬝ᵥ (Pi.single i 1) = 0 := by
    rw [← hx,dotProduct_mulVec,hzero,zero_dotProduct]
  simpa [dotProduct,u,Pi.single_apply] using h
/- At equality in the dimension count every pinned matching tests
the full span. The choice of matching cannot affect success. -/
set_option maxHeartbeats 1250000 in
theorem perfect_iff {a b c r : ℕ}
    (P : Matrix ((Fin a × Fin b) × Fin (c+1)) (Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1))))
      (MvPolynomial (Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))) ℂ))
    (hp : ∀ x t v, P x (t,v) =
      v.elim (fun i => if i=x.1.1 then X (t,.inr (.inl x.1.2))*X (t,.inr (.inr x.2)) else 0)
        (Sum.elim (fun j => if j=x.1.2 then X (t,.inl x.1.1)*X (t,.inr (.inr x.2)) else 0)
          (fun k => if k=x.2 then X (t,.inl x.1.1)*X (t,.inr (.inl x.1.2)) else 0)))
    (he : a*b*(c+1) = r*(a+b+(c+1)-2))
    (j₀ : Fin b) (k₀ : Fin (c+1))
    (f : ((Fin a × Fin b) × Fin (c+1)) → Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1))))
    (hf : Function.Injective f)
    (hm : ∀ x, (f x).2 = .inl x.1.1 ∨
        ((f x).2 = .inr (.inl x.1.2) ∧ x.1.2 ≠ j₀) ∨
        ((f x).2 = .inr (.inr x.2) ∧ x.2 ≠ k₀)) :
    let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let R := MvPolynomial V ℂ
    let G := P.map (algebraMap R (FractionRing R))
    Function.Surjective G.mulVec ↔ (P.submatrix id f).det ≠ 0 := by
  intro V R G
  let K := FractionRing R
  let φ := algebraMap R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  let z := fun v : V => φ (MvPolynomial.X v)
  have hz (u : V) : z u ≠ 0 := fun e => X_ne_zero u (inj (e.trans (map_zero φ).symm))
  let D := (univ : Finset (Fin r)) ×ˢ ((univ : Finset (Fin a)).disjSum
    (((univ : Finset (Fin b)).erase j₀).disjSum ((univ : Finset (Fin (c+1))).erase k₀)))
  have sub : univ.image f ⊆ D := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    apply mem_product.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hm x with h|⟨h,h'⟩|⟨h,h'⟩ <;> rw [h] <;> simp_all
  have hd : univ.image f = D := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ hf]
    simp [D,Fintype.card_prod,he]
    have := j₀.isLt
    exact Nat.mul_le_mul_left _ (by omega)
  have cov (u : V) (hj : u.2 ≠ Sum.inr (Sum.inl j₀)) (hk : u.2 ≠ Sum.inr (Sum.inr k₀)) :
      ∃ i, f i = u := by
    have hu : u ∈ D := by
      apply mem_product.mpr
      refine ⟨mem_univ _,?_⟩
      rcases u with ⟨t,i|j|k⟩ <;> simp at hj hk ⊢ <;> assumption
    rw [← hd] at hu
    simpa using hu
  constructor
  · intro hs
    have hdet : (G.submatrix id f).det ≠ 0 := by
      refine pinned j₀ k₀ G z hz ?_ f cov hs
      rintro ⟨⟨i,j⟩,k⟩ t
      simp [G, z, Matrix.map_apply, hp, apply_ite, ite_mul, φ, K]
      constructor <;> ring
    intro h
    apply hdet
    change (φ.mapMatrix (P.submatrix id f)).det = 0
    rw [← RingHom.map_det, h, map_zero]
  · intro h
    exact (UnrestrictedSlice.surjective_iff_row_card G).mpr (full_of_minor P f h)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro perfect slack a b c ha hb hc htop hrest r V R coord P G old
  have cap : a*b*(c+1) ≤ r*(a+b+(c+1)-2) := by
    rw [mul_comm r]
    exact (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+(c+1)-2)).mp le_rfl
  have crit := grid (a:=a) (b:=b) (c:=c) (r:=r) P (fun _ _ _ => rfl)
  have full : Function.Surjective G.mulVec := by
    apply (UnrestrictedSlice.surjective_iff_row_card G).mpr
    rcases cap.eq_or_lt with he | hl
    · let j₀ : Fin b := ⟨0,by omega⟩
      let k₀ : Fin (c+1) := ⟨0,by omega⟩
      obtain ⟨f, hf, hE⟩ := (matching (a:=a) (r:=r) j₀ k₀).mp he.le
      have hw := perfect a b c ha hb hc htop hrest he j₀ k₀ f hf hE
      exact full_of_minor P f ((crit f).mpr hw)
    · obtain ⟨f, hw⟩ := slack a b c ha hb hc htop hrest hl
      exact full_of_minor P f ((crit f).mpr hw)
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    ((UnrestrictedSlice.surjective_iff_increment G).mp full).2

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R2_H2_R1
