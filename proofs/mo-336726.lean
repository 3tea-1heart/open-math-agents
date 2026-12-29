import OMAStatements.S_mo_336726
import Mathlib

noncomputable section
-- The rational Hamilton algebra, its quaternion group basis and the index test.
namespace Place
open Module TensorProduct OMA.S_mo_336726
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/KaplanskyUInvariant.u_invariant_values.variants.kaplansky_conjecture.R1.H2.lean#L163-L199 (via LTS Wiki)
/-- Scalar extension of a quaternion algebra applies the field inclusion to
each parameter and each coordinate. -/
noncomputable def quaternion_basechange (K L : Type*) [Field K] [Field L] [Algebra K L]
    (a b c : K) :
    L ⊗[K] QuaternionAlgebra K a b c ≃ₐ[L]
      QuaternionAlgebra L (algebraMap K L a) (algebraMap K L b) (algebraMap K L c) := by
  classical
  let f := algebraMap K L
  let Q := QuaternionAlgebra K a b c
  let T := QuaternionAlgebra L (f a) (f b) (f c)
  let incl : Q →ₗ[K] T :=
    { toFun := fun x => ⟨f x.re,f x.imI,f x.imJ,f x.imK⟩
      map_add' := by intro x y; ext <;> simp [Q,T]
      map_smul' := by
        intro k x
        ext <;> change f (k * _) = k • f _ <;> rw [Algebra.smul_def] <;> exact map_mul f k _ }
  have one : incl 1=1 := by ext <;> simp [incl,Q,T]
  have mul (x y : Q) : incl (x*y) = incl x*incl y := by
    rcases x with ⟨_,_,_,_⟩
    rcases y with ⟨_,_,_,_⟩
    simp [incl,Q,T,QuaternionAlgebra.mk_mul_mk]
  let extended := incl.liftBaseChange L
  have surj : Function.Surjective extended := by
    rintro ⟨x,y,z,t⟩
    refine ⟨(x ⊗ₜ[K] (⟨1,0,0,0⟩ : Q)) + (y ⊗ₜ[K] (⟨0,1,0,0⟩ : Q)) +
      (z ⊗ₜ[K] (⟨0,0,1,0⟩ : Q)) + (t ⊗ₜ[K] (⟨0,0,0,1⟩ : Q)),?_⟩
    ext <;> simp [extended,incl,Q,T]
  have dim : finrank L (L ⊗[K] Q) = finrank L T :=
    (finrank_eq_card_basis ((QuaternionAlgebra.basisOneIJK a b c).baseChange L)).trans
      (finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK (f a) (f b) (f c))).symm
  let : FiniteDimensional L (L ⊗[K] Q) := Module.Finite.of_basis ((QuaternionAlgebra.basisOneIJK a b c).baseChange L)
  let e : (L ⊗[K] Q) ≃ₗ[L] T := LinearEquiv.ofBijective extended
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,surj⟩
  refine Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct e ?_ ?_
  · intro r s x y
    change extended ((r*s) ⊗ₜ[K] (x*y)) = extended (r ⊗ₜ[K] x) * extended (s ⊗ₜ[K] y)
    simp [extended,mul,smul_smul,mul_comm r s]
  · change extended (1 ⊗ₜ[K] 1) = 1
    simp [extended,one]

lemma hamilton_equiv (L : Type) [Field L] [Algebra ℚ L] :
    Nonempty (L ⊗[ℚ] Quaternion ℚ ≃ₐ[L] Quaternion L) := by
  have e := quaternion_basechange ℚ L (-1) 0 (-1)
  rw [map_neg,map_one,map_zero] at e
  exact ⟨e⟩

lemma hamilton_finrank (K : Type) [Field K] :
    finrank K (Quaternion K) = 4 := by
  exact (finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK (-1 : K) 0 (-1))).trans (Fintype.card_fin _)
end Place
end

noncomputable section
namespace Place
open OMA.S_mo_336726

lemma hamilton_central (q : Quaternion ℚ)
    (h : ∀ b : Quaternion ℚ, q*b = b*q) : ∃ t : ℚ, algebraMap ℚ (Quaternion ℚ) t = q := by
  let I : Quaternion ℚ := ⟨0,1,0,0⟩
  let J : Quaternion ℚ := ⟨0,0,1,0⟩
  have h₁ := congrArg (fun x : Quaternion ℚ => x.imK) (h J)
  have h₂ := congrArg (fun x : Quaternion ℚ => x.imK) (h I)
  have h₃ := congrArg (fun x : Quaternion ℚ => x.imJ) (h I)
  change (q*J).imK = (J*q).imK at h₁
  change (q*I).imK = (I*q).imK at h₂
  change (q*I).imJ = (I*q).imJ at h₃
  rw [Quaternion.imK_mul,Quaternion.imK_mul] at h₁ h₂
  rw [Quaternion.imJ_mul,Quaternion.imJ_mul] at h₃
  simp [I,J] at h₁ h₂ h₃
  refine ⟨q.re,Quaternion.ext _ _ rfl ?_ ?_ ?_⟩
  · change 0 = q.imI
    linarith
  · change 0 = q.imJ
    linarith
  · change 0 = q.imK
    linarith

def integral8 : Fin 8 → Quaternion ℤ :=
  ![1,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩,-1,⟨0,-1,0,0⟩,⟨0,0,-1,0⟩,⟨0,0,0,-1⟩]

def rationalize (q : Quaternion ℤ) : Quaternion ℚ := ⟨q.re,q.imI,q.imJ,q.imK⟩

lemma rationalize_mul (a b : Quaternion ℤ) : rationalize (a*b) = rationalize a * rationalize b := by
  apply Quaternion.ext
  · change ((a*b).re : ℚ) = _
    rw [Quaternion.re_mul,Quaternion.re_mul]
    simp [rationalize]
  · change ((a*b).imI : ℚ) = _
    rw [Quaternion.imI_mul,Quaternion.imI_mul]
    simp [rationalize]
  · change ((a*b).imJ : ℚ) = _
    rw [Quaternion.imJ_mul,Quaternion.imJ_mul]
    simp [rationalize]
  · change ((a*b).imK : ℚ) = _
    rw [Quaternion.imK_mul,Quaternion.imK_mul]
    simp [rationalize]

def basis8 (i : Fin 8) := rationalize (integral8 i)

set_option maxHeartbeats 700000 in
lemma mult_closed (i j : Fin 8) : ∃ k, basis8 i * basis8 j = basis8 k := by
  have h : ∀ i j : Fin 8, ∃ k, Quaternion.equivProd ℤ (integral8 i * integral8 j) =
      Quaternion.equivProd ℤ (integral8 k) := by decide +kernel
  obtain ⟨k,hk⟩ := h i j
  exact ⟨k,(rationalize_mul _ _).symm.trans (congrArg rationalize ((Quaternion.equivProd ℤ).injective hk))⟩

lemma basis_inverses (i : Fin 8) : ∃ j, basis8 i * basis8 j = 1 ∧ basis8 j * basis8 i = 1 := by
  have h : ∀ i : Fin 8, ∃ j, Quaternion.equivProd ℤ (integral8 i * integral8 j) = Quaternion.equivProd ℤ 1 ∧
      Quaternion.equivProd ℤ (integral8 j * integral8 i) = Quaternion.equivProd ℤ 1 := by decide +kernel
  obtain ⟨j,h1,h2⟩ := h i
  refine ⟨j,?_,?_⟩ <;> unfold basis8 <;> rw [← rationalize_mul]
  · rw [(Quaternion.equivProd ℤ).injective h1]; rfl
  · rw [(Quaternion.equivProd ℤ).injective h2]; rfl

lemma hamilton_schur : HasSchurBasis ℚ (Quaternion ℚ) := by
  let H : Subgroup (Quaternion ℚ)ˣ := {
    carrier := {a | (a : Quaternion ℚ) ∈ Set.range basis8}
    one_mem' := ⟨0,rfl⟩
    mul_mem' := by
      rintro a b ⟨i,hi⟩ ⟨j,hj⟩
      obtain ⟨r,hr⟩ := mult_closed i j
      exact ⟨r,by rw [← hr,hi,hj];rfl⟩
    inv_mem' := by
      rintro a ⟨i,hi⟩
      obtain ⟨j,hj,_⟩ := basis_inverses i
      refine ⟨j,?_⟩
      exact left_inv_eq_right_inv (Units.inv_mul a) (hi ▸ hj) |>.symm
  }
  have hf : Finite H := by
    let f (x : H) : ↥(Set.range basis8) := ⟨x.val.val,x.property⟩
    have : Finite ↥(Set.range basis8) := Set.finite_range _
    exact Finite.of_injective f (fun a b h => Subtype.ext (Units.ext (congrArg Subtype.val h)))
  refine ⟨H,inferInstance,hf,H.subtype,?_⟩
  let W := Submodule.span ℚ (Set.range fun h : H => (h.val : Quaternion ℚ))
  have hb (i : Fin 8) : basis8 i ∈ W := by
    obtain ⟨j,hij,hji⟩ := basis_inverses i
    let u : (Quaternion ℚ)ˣ := ⟨basis8 i,basis8 j,hij,hji⟩
    exact Submodule.subset_span ⟨⟨u,i,rfl⟩,rfl⟩
  apply top_unique
  intro q _
  have he : q = q.re • basis8 0 + q.imI • basis8 1 + q.imJ • basis8 2 + q.imK • basis8 3 := by
    apply Quaternion.ext
    · change q.re = q.re * 1 + q.imI * 0 + q.imJ * 0 + q.imK * 0
      ring
    · change q.imI = q.re * 0 + q.imI * 1 + q.imJ * 0 + q.imK * 0
      ring
    · change q.imJ = q.re * 0 + q.imI * 0 + q.imJ * 1 + q.imK * 0
      ring
    · change q.imK = q.re * 0 + q.imI * 0 + q.imJ * 0 + q.imK * 1
      ring
  rw [he]
  exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ (hb 0)) (W.smul_mem _ (hb 1)))
    (W.smul_mem _ (hb 2))) (W.smul_mem _ (hb 3))
end Place
end

noncomputable section
namespace Place
variable {K : Type} [Field K]

lemma two_squares_zero (h : ¬ ∃ x y : K, x^2 + y^2 = -1)
    {a b : K} (e : a^2 + b^2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb] at e
    exact ⟨e,hb⟩
  exfalso
  apply h
  refine ⟨a/b,0,?_⟩
  field_simp
  linear_combination e

lemma four_squares_zero (h : ¬ ∃ x y : K, x^2 + y^2 = -1)
    {a b c d : K} (e : a^2 + b^2 + c^2 + d^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases hn : c^2 + d^2 = 0
  · obtain ⟨rfl,rfl⟩ := two_squares_zero h hn
    obtain ⟨rfl,rfl⟩ := two_squares_zero (a := a) (b := b) h (by simpa using e)
    simp
  apply False.elim
  apply h
  refine ⟨(a*c+b*d)/(c^2+d^2),(a*d-b*c)/(c^2+d^2),?_⟩
  field_simp
  linear_combination (c^2+d^2) * e

lemma hamilton_domain (h : ¬ ∃ x y : K, x^2 + y^2 = -1) :
    NoZeroDivisors (Quaternion K) := by
  have hn (a : Quaternion K) (ha : Quaternion.normSq a = 0) : a = 0 := by
    rw [Quaternion.normSq_def'] at ha
    obtain ⟨h1,h2,h3,h4⟩ := four_squares_zero h ha
    exact Quaternion.ext _ _ h1 h2 h3 h4
  constructor
  intro a b e
  have hm : Quaternion.normSq a * Quaternion.normSq b = 0 := by
    rw [← map_mul,e]
    rw [Quaternion.normSq_def']
    change (0 : K)^2 + 0^2 + 0^2 + 0^2 = 0
    ring
  exact (mul_eq_zero.mp hm).imp (hn _) (hn _)

lemma hamilton_zero_divisors (h : ∃ x y : K, x^2 + y^2 = -1) :
    ¬ NoZeroDivisors (Quaternion K) := by
  rintro hn
  obtain ⟨x,y,e⟩ := h
  let q : Quaternion K := ⟨x,y,1,0⟩
  have hz : Quaternion.normSq q = 0 := by
    rw [Quaternion.normSq_def']
    change x^2+y^2+1^2+0^2 = 0
    rw [e];ring
  have hq : q ≠ 0 := fun he => one_ne_zero (α := K) (congrArg (fun z : Quaternion K => z.imJ) he)
  have h0 : q * star q = 0 := by
    rw [Quaternion.self_mul_star,hz]
    rfl
  exact (mul_ne_zero hq (star_ne_zero.mpr hq)) h0
end Place
end

noncomputable section
namespace Place
open OMA.S_mo_336726 Module TensorProduct
variable {K : Type} [Field K]

lemma nzd_iff_of_equiv {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) :
    NoZeroDivisors A ↔ NoZeroDivisors B := by
  constructor
  · intro h
    exact ⟨fun {a b} hab => by
      have he : e.symm a * e.symm b = 0 := by rw [← map_mul,hab,map_zero]
      simpa using mul_eq_zero.mp he⟩
  · intro h
    exact ⟨fun {a b} hab => by
      have he : e a * e b = 0 := by rw [← map_mul,hab,map_zero]
      simpa using mul_eq_zero.mp he⟩

lemma matrix_nzd (D : Type) [DivisionRing D] (n : ℕ) (hn : n ≠ 0) :
    NoZeroDivisors (Matrix (Fin n) (Fin n) D) ↔ n = 1 := by
  constructor
  · intro h
    by_contra he
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let M : Matrix (Fin n) (Fin n) D := Matrix.single i j 1
    have hh : j ≠ i := by intro hj;have := congrArg Fin.val hj;exact Nat.one_ne_zero this
    have hz : M * M = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hh _
    have h0 : M = 0 := or_self_iff.mp (mul_eq_zero.mp hz)
    have he' := congrArg (fun m => m i j) h0
    simp [M] at he'
  · rintro rfl
    have hh (M : Matrix (Fin 1) (Fin 1) D) (h : M 0 0 = 0) : M = 0 := by
      ext i j
      fin_cases i;fin_cases j;exact h
    refine ⟨fun {A B} he => ?_⟩
    have hm := congrArg (fun m => m 0 0) he
    simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.zero_apply] at hm
    exact (mul_eq_zero.mp hm).imp (hh _) (hh _)

lemma hamilton_index [Algebra ℚ K] (d : ℕ) (h : HasIndex K (K ⊗[ℚ] Quaternion ℚ) d) :
    NoZeroDivisors (Quaternion K) ↔ d = 2 := by
  obtain ⟨D,_,_,n,hn,hd,⟨e⟩⟩ := h
  obtain ⟨j⟩ := hamilton_equiv K
  let f := j.symm.trans e
  have hdim := f.toLinearEquiv.finrank_eq
  rw [hamilton_finrank,finrank_matrix,hd,Fintype.card_fin] at hdim
  have he : n*d = 2 := by
    have hs : (n*d)^2 = 4 := by rw [hdim];ring
    generalize n*d = t at hs ⊢
    nlinarith only [hs]
  rw [nzd_iff_of_equiv f.toRingEquiv,matrix_nzd _ _ hn]
  constructor <;> rintro rfl <;> omega

lemma index_separation [Algebra ℚ K] {L : Type} [Field L] [Algebra ℚ L]
    (hK : ¬ ∃ a b : K, a^2 + b^2 = -1)
    (hL : ∃ a b : L, a^2 + b^2 = -1) :
    ¬ ∃ d, HasIndex K (K ⊗[ℚ] Quaternion ℚ) d ∧ HasIndex L (L ⊗[ℚ] Quaternion ℚ) d := by
  rintro ⟨d,h₁,h₂⟩
  exact hamilton_zero_divisors hL ((hamilton_index d h₂).mpr
    ((hamilton_index d h₁).mp (hamilton_domain hK)))
end Place
end

noncomputable section
-- The number field argument starts with square classes of S-units.
namespace UnitNorm
open Subgroup

abbrev sq (G : Type) [CommGroup G] : Subgroup G := (powMonoidHom (α := G) 2).range
abbrev classes (G : Type) [CommGroup G] := G ⧸ sq G

variable {G H K : Type} [CommGroup G] [CommGroup H] [CommGroup K]

lemma mem_sq (a : G) : a ∈ sq G ↔ ∃ b : G, b^2=a := Iff.rfl

lemma sq_saturate (i : G →* H) (hi : Function.Injective i)
    (h : ∀ x : H, x^2 ∈ i.range → x ∈ i.range) : (sq H).comap i = sq G := by
  ext a
  rw [mem_comap,mem_sq,mem_sq]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,rfl⟩ := h x ⟨a,hx.symm⟩
    exact ⟨b,hi (by rw [map_pow,hx])⟩
  · rintro ⟨b,rfl⟩
    exact ⟨i b,(map_pow i b 2).symm⟩

lemma sq_rel (i : G →* H) (hi : Function.Injective i)
    (h : ∀ x : H, x^2 ∈ i.range → x ∈ i.range) :
    (sq H).relIndex i.range = (sq G).index := by
  rw [← sq_saturate i hi h, ← relIndex_top_right,relIndex_comap]
  rw [MonoidHom.range_eq_map]

lemma sq_exact (i : G →* H) (f : H →* K) (hi : Function.Injective i)
    (hf : Function.Surjective f) (he : i.range = f.ker)
    (ht : ∀ x : K, x^2=1 → x=1) :
    (sq H).index = (sq G).index * (sq K).index := by
  have hs : ∀ x : H, x^2 ∈ i.range → x ∈ i.range := by
    rw [he]
    intro x hx
    rw [MonoidHom.mem_ker,map_pow] at hx
    exact ht _ hx
  have hm : (sq H).map f = sq K := by
    ext x
    rw [mem_map,mem_sq]
    constructor
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      exact ⟨f z,(map_pow f z 2).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := hf y
      exact ⟨z^2,⟨z,rfl⟩,map_pow _ _ _⟩
  have hm' := Subgroup.index_map (sq H) f
  rw [hm,MonoidHom.range_eq_top.mpr hf,index_top,mul_one,← he] at hm'
  rw [← Subgroup.relIndex_mul_index (le_sup_left : sq H ≤ sq H ⊔ i.range),
    relIndex_sup_left, sq_rel i hi hs,← hm']

lemma sq_free (G : Type) [CommGroup G] [Module.Free ℤ (Additive G)]
    [Module.Finite ℤ (Additive G)] :
    (sq G).index = 2 ^ Module.finrank ℤ (Additive G) :=
  AddSubgroup.index_range_nsmul (Additive G) 2

lemma sq_finite (G : Type) [CommGroup G] [Finite G] :
    (sq G).index = Nat.card (powMonoidHom (α := G) 2).ker := by
  let f := powMonoidHom (α := G) 2
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.range))
  change Nat.card f.range * f.range.index = _
  rw [card_mul_index,mul_comm,← index_ker f,card_mul_index]
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField NumberField.Units Subgroup
variable (F : Type) [Field F] [NumberField F]

lemma sq_torsion : (sq (torsion F)).index = 2 := by
  rw [sq_finite,Nat.card_eq_two_iff]
  let a : torsion F := ⟨-1,neg_one_mem_torsion⟩
  have ha : a^2=1 := by
    apply Subtype.ext
    change (-1 : (𝓞 F)ˣ)^2=1
    simp
  let b : (powMonoidHom (α := torsion F) 2).ker := ⟨a,ha⟩
  refine ⟨1,b,?_,Set.eq_univ_of_forall ?_⟩
  · intro h
    have he : (1 : 𝓞 F) = -1 := congrArg (fun z => z.val.val.val) h
    have h2 : (2 : 𝓞 F) = 0 := by linear_combination he
    exact two_ne_zero h2
  intro x
  have hx : x.val^2=1 := x.property
  have hh : x.val.val.val^2=1 := by
    simpa only [Subgroup.coe_pow,Subgroup.coe_one,Units.val_pow_eq_pow_val,Units.val_one]
      using congrArg (fun z : torsion F => z.val.val) hx
  rcases sq_eq_one_iff.mp hh with h|h
  · exact .inl (Subtype.ext (Subtype.ext (Units.ext h)))
  · exact .inr (Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext (Units.ext h))))

lemma sq_units : (sq (𝓞 F)ˣ).index = 2 ^ (rank F + 1) := by
  let T := torsion F
  have ht (x : (𝓞 F)ˣ ⧸ T) (h : x^2=1) : x=1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective T x
    rw [← map_pow,← MonoidHom.mem_ker,QuotientGroup.ker_mk'] at h
    rw [← MonoidHom.mem_ker,QuotientGroup.ker_mk']
    exact IsOfFinOrder.of_pow h (by decide : 2 ≠ 0)
  have hker : T.subtype.range = (QuotientGroup.mk' T).ker := by rw [QuotientGroup.ker_mk',range_subtype]
  rw [sq_exact (G := ↥T) (H := (𝓞 F)ˣ) (K := (𝓞 F)ˣ ⧸ T) T.subtype (QuotientGroup.mk' T) T.subtype_injective
    (QuotientGroup.mk'_surjective T) hker ht]
  rw [sq_torsion,sq_free,finrank_modTorsion,pow_succ,mul_comm]
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup IsDedekindDomain
open scoped nonZeroDivisors
abbrev Pr (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
variable {F : Type} [Field F] [NumberField F]

lemma sq_bij {G H : Type} [CommGroup G] [CommGroup H] (f : G →* H)
    (hf : Function.Bijective f) : (sq H).index = (sq G).index := by
  have h := sq_rel f hf.1 (by rw [MonoidHom.range_eq_top.mpr hf.2];simp)
  rwa [MonoidHom.range_eq_top.mpr hf.2,relIndex_top_right] at h

abbrev sUnits (F : Type) [Field F] [NumberField F] (S : Finset (Pr F)) := (S : Set (Pr F)).unit F

lemma mem_sUnits (S : Finset (Pr F)) (x : Fˣ) :
    x ∈ sUnits F S ↔ ∀ v : Pr F, v ∉ S → v.valuation F x = 1 := Iff.rfl

lemma sq_empty : (sq (sUnits F ∅)).index = 2 ^ (NumberField.Units.rank F + 1) := by
  let f := algebraMap (𝓞 F) F
  have hf : Function.Injective f := IsFractionRing.injective (𝓞 F) F
  let g := Units.map f.toMonoidHom
  have hg (x : (𝓞 F)ˣ) : g x ∈ sUnits F ∅ := by
    intro v _
    rw [← v.valuationOfNeZero_eq,show v.valuationOfNeZero (g x) = 1 from v.valuation_of_unit_eq x]
    rfl
  let j := g.codRestrict (sUnits F ∅) hg
  rw [sq_bij j, sq_units]
  constructor
  · exact fun x y e => Units.ext (hf (congrArg (fun a => a.val.val) e))
  intro x
  have aux (z : sUnits F ∅) : ∃ a : 𝓞 F, f a = z.val.val := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one F z.val.val
    exact fun v => (z.property v (by simp)).le
  obtain ⟨a,ha⟩ := aux x
  obtain ⟨b,hb⟩ := aux x⁻¹
  have hab : a*b=1 := by
    apply hf
    rw [map_mul,ha,hb,map_one]
    exact Units.mul_inv x.val
  exact ⟨⟨a,b,hab,mul_comm a b ▸ hab⟩,Subtype.ext (Units.ext ha)⟩

lemma principal_power (v : Pr F) :
    ∃ k : ℕ, 0<k ∧ (v.asIdeal^k).IsPrincipal := by
  let I : (Ideal (𝓞 F))⁰ := ⟨v.asIdeal,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  refine ⟨Nat.card (ClassGroup (𝓞 F)),Nat.card_pos,?_⟩
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem I.property _)]
  change ClassGroup.mk0 (I^(Nat.card (ClassGroup (𝓞 F)))) = 1
  rw [map_pow,pow_card_eq_one']
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]

lemma prime_element (v : Pr F) :
    ∃ x : Fˣ, v.valuation F x ≠ 1 ∧ ∀ w : Pr F, w ≠ v → w.valuation F x = 1 := by
  obtain ⟨k,hk,hp⟩ := principal_power v
  obtain ⟨a,ha⟩ := hp
  change v.asIdeal^k = Ideal.span {a} at ha
  have hn : a ≠ 0 := by
    intro hz
    rw [hz,Ideal.span_singleton_eq_bot.mpr rfl] at ha
    exact pow_ne_zero k v.ne_bot ha
  refine ⟨Units.mk0 (algebraMap (𝓞 F) F a) ((map_ne_zero_iff _
    (IsFractionRing.injective (𝓞 F) F)).mpr hn),?_,?_⟩
  · apply ne_of_lt
    rw [Units.val_mk0,v.valuation_lt_one_iff_dvd,← ha]
    exact dvd_pow_self _ hk.ne'
  intro w hw
  rw [Units.val_mk0, w.valuation_eq_one_iff_notMem]
  intro h
  have hle : v.asIdeal^k ≤ w.asIdeal := by rw [ha,Ideal.span_singleton_le_iff_mem];exact h
  have hle' : v.asIdeal ≤ w.asIdeal := fun x hx => w.isPrime.mem_of_pow_mem _ (hle (Ideal.pow_mem_pow hx _))
  exact hw (HeightOneSpectrum.ext ((v.isMaximal.eq_of_le w.isPrime.ne_top hle').symm))

lemma sq_zsub (H : Subgroup (Multiplicative ℤ)) [Nontrivial H] : (sq H).index = 2 := by
  obtain ⟨e⟩ := LinearOrderedCommGroup.isCyclic_iff_nonempty_equiv_int.mp
    (inferInstance : IsCyclic H)
  rw [sq_bij e.toMulEquiv.symm.toMonoidHom e.toMulEquiv.symm.bijective]
  exact (AddSubgroup.index_range_nsmul ℤ 2).trans (by simp)

open scoped Classical in
lemma sq_insert (S : Finset (Pr F)) (v : Pr F) (hv : v ∉ S) :
    (sq (sUnits F (insert v S))).index = (sq (sUnits F S)).index * 2 := by
  let A := sUnits F S
  let B := sUnits F (insert v S)
  have ab : A ≤ B := by
    intro x hx w hw
    exact hx w (fun h => hw (Finset.mem_insert_of_mem h))
  let i := Subgroup.inclusion ab
  let f : B →* Multiplicative ℤ := v.valuationOfNeZero.comp B.subtype
  have he (x : B) : (f x : WithZero (Multiplicative ℤ)) = v.valuation F x.val := v.valuationOfNeZero_eq _
  have : Nontrivial f.range := by
    obtain ⟨a,ha,h⟩ := prime_element v
    have hb : a ∈ B := fun w hw => h w (fun eq => hw (Finset.mem_insert.mpr (.inl eq)))
    let x : B := ⟨a,hb⟩
    refine ⟨f.rangeRestrict x,1,fun hh => ha ?_⟩
    have hn : f x = 1 := congrArg Subtype.val hh
    rw [← show (f x : WithZero (Multiplicative ℤ)) = v.valuation F a from he x,hn]
    rfl
  have hk : i.range = f.rangeRestrict.ker := by
    ext x
    have hx : x ∈ f.rangeRestrict.ker ↔ v.valuation F x.val = 1 := by
      rw [MonoidHom.mem_ker,Subtype.ext_iff,← he]
      exact (WithZero.coe_inj (a := f x) (b := 1)).symm
    rw [hx]
    constructor
    · rintro ⟨a,rfl⟩
      exact a.property v hv
    · intro h
      have hx' : x.val ∈ A := by
        intro w hw
        by_cases h' : w=v
        · subst w; exact h
        exact x.property w (by simp [h',hw])
      exact ⟨⟨_,hx'⟩,rfl⟩
  have ht (x : f.range) (hx : x^2=1) : x=1 := by
    apply pow_left_injective (by decide : 2 ≠ 0)
    exact hx.trans (one_pow 2).symm
  exact (sq_exact i f.rangeRestrict (Subgroup.inclusion_injective _) f.rangeRestrict_surjective
    hk ht).trans (by rw [sq_zsub])

theorem card_sunits (S : Finset (Pr F)) :
    (sq (sUnits F S)).index = 2 ^ (NumberField.Units.rank F + 1 + S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (sq_empty (F := F))
  | @insert v S h ih =>
    rw [sq_insert S v h,ih,Finset.card_insert_of_notMem h,← add_assoc,pow_succ]
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup IsDedekindDomain
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

lemma class_away {R : Type} [CommRing R] [IsDedekindDomain R]
    (D : Ideal R) (hd : D ≠ 0) (c : ClassGroup R) :
    ∃ J : (Ideal R)⁰, ClassGroup.mk0 J = c ∧ D + J.val = 1 := by
  obtain ⟨I,hi⟩ := ClassGroup.mk0_surjective c⁻¹
  have hn : I.val ≠ 0 := nonZeroDivisors.coe_ne_zero I
  have hx : ∃ x : R, x ≠ 0 ∧ I.val * D ⊔ Ideal.span {x} = I.val := by
    obtain ⟨x,he⟩ := exists_sup_span_eq (Ideal.mul_le_left : I.val * D ≤ I.val) (mul_ne_zero hn hd)
    by_cases hz : x=0
    · rw [hz,Ideal.span_singleton_eq_bot.mpr rfl,sup_bot_eq] at he
      obtain ⟨y,hy,hny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      refine ⟨y,hny,?_⟩
      rw [he,sup_eq_left]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hy
    exact ⟨x,hz,he⟩
  obtain ⟨x,hx,he⟩ := hx
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr
    (show Ideal.span {x} ≤ I.val from le_sup_right.trans_eq he)
  have hj : J ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hJ
    exact hx (Ideal.span_singleton_eq_bot.mp hJ)
  refine ⟨⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩,?_,?_⟩
  · rw [← inv_inv c,← hi,ClassGroup.mk0_eq_mk0_inv_iff]
    exact ⟨x,hx,(mul_comm J I.val).trans hJ.symm⟩
  · apply mul_left_cancel₀ hn
    rw [mul_add,mul_one]
    change I.val * D + I.val * J = I.val
    rwa [← hJ,Ideal.add_eq_sup]

def OddSet (B : Finset (Pr F)) := ∀ v ∈ B, (2 : 𝓞 F) ∉ v.asIdeal

def Covers (B : Finset (Pr F)) : Prop :=
  ∀ v : Pr F, v ∉ B → ∃ x : Fˣ,
    v.valuationOfNeZero x = Multiplicative.ofAdd (-1) ∧
    ∀ w : Pr F, w ∉ B → w ≠ v → w.valuationOfNeZero x = 1

lemma uniform (v : Pr F) (J : Ideal (𝓞 F)) (a : 𝓞 F) (ha : a ≠ 0)
    (he : v.asIdeal*J = Ideal.span {a}) (hv : ¬ v.asIdeal ∣ J) :
    ∃ x : Fˣ, v.valuationOfNeZero x = Multiplicative.ofAdd (-1) ∧
      ∀ w : Pr F, ¬ w.asIdeal ∣ J → w ≠ v → w.valuationOfNeZero x = 1 := by
  let x := Units.mk0 (algebraMap (𝓞 F) F a) ((map_ne_zero_iff _
    (IsFractionRing.injective (𝓞 F) F)).mpr ha)
  have h : multiplicity v.asIdeal (Ideal.span {a}) = 1 := by
    rw [← he]
    refine multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one];exact dvd_mul_right _ _) ?_
    rw [pow_two]
    rintro ⟨k,hk⟩
    exact hv ⟨k,mul_left_cancel₀ v.ne_bot (hk.trans (mul_assoc _ _ _))⟩
  refine ⟨x,?_,?_⟩
  · apply WithZero.coe_inj.mp
    rw [v.valuationOfNeZero_eq,show x.val = algebraMap (𝓞 F) F a from rfl,
      v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha,h]
    rfl
  intro w hw hwv
  apply WithZero.coe_inj.mp
  rw [w.valuationOfNeZero_eq,show x.val = algebraMap (𝓞 F) F a from rfl,
    WithZero.coe_one,w.valuation_eq_one_iff_notMem]
  intro hm
  have hd := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  rw [← he] at hd
  have hle := Ideal.dvd_iff_le.mp ((w.prime.dvd_or_dvd hd).resolve_right hw)
  exact hwv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm)

theorem choose_cover (F : Type) [Field F] [NumberField F] :
    ∃ B : Finset (Pr F), OddSet B ∧ Covers B := by
  classical
  let D := Ideal.span ({2} : Set (𝓞 F))
  have hd : D ≠ 0 := fun h => two_ne_zero (Ideal.span_singleton_eq_bot.mp h)
  choose J hJ hD using class_away D hd
  let U := ⋃ c, {v : Pr F | v.asIdeal ∣ (J c).val}
  have hu : U.Finite := Set.finite_iUnion (fun c =>
    Ideal.finite_factors (nonZeroDivisors.coe_ne_zero (J c)))
  have hn (v : Pr F) (hv : v ∉ hu.toFinset) (c) : ¬ v.asIdeal ∣ (J c).val := by
    intro h
    exact hv (hu.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨c,h⟩))
  refine ⟨hu.toFinset,?_,?_⟩
  · intro v hv h
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (hu.mem_toFinset.mp hv)
    have h1 : D ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr h
    have h2 : (J c).val ≤ v.asIdeal := Ideal.dvd_iff_le.mp hc
    have ht := sup_le h1 h2
    rw [← Ideal.add_eq_sup,hD,Ideal.one_eq_top] at ht
    exact v.isPrime.ne_top (top_unique ht)
  intro v hv
  let I : (Ideal (𝓞 F))⁰ := ⟨v.asIdeal,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  let c := (ClassGroup.mk0 I)⁻¹
  have hh : ClassGroup.mk0 I = (ClassGroup.mk0 (J c))⁻¹ := by rw [hJ];exact (inv_inv _).symm
  obtain ⟨a,ha,he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hh
  obtain ⟨x,hx,h⟩ := uniform v _ a ha he (hn v hv c)
  exact ⟨x,hx,fun w hw => h w (hn w hw c)⟩
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
abbrev orderAt (v : Pr F) : Fˣ →* Multiplicative ℤ := v.valuationOfNeZero

lemma ord_unit (v : Pr F) (x : Fˣ) :
    orderAt v x = 1 ↔ v.valuation F x = 1 := by
  rw [← v.valuationOfNeZero_eq,← WithZero.coe_one (α := Multiplicative ℤ), WithZero.coe_inj]

lemma units_iff (S : Finset (Pr F)) (x : Fˣ) :
    x ∈ sUnits F S ↔ ∀ v : Pr F, v ∉ S → orderAt v x = 1 := by
  simp only [ord_unit,mem_sUnits]

lemma support_finite (x : Fˣ) : {v : Pr F | orderAt v x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) (x : F)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) ((x : F)⁻¹))).subset ?_
  intro v hv
  change orderAt v x ≠ 1 at hv
  rw [Ne,ord_unit] at hv
  rcases lt_or_gt_of_ne hv with h|h
  · right
    change 1 < v.valuation F ((x : F)⁻¹)
    rw [map_inv₀]
    exact one_lt_inv₀ (show 0 < v.valuation F x by exact pos_iff_ne_zero.mpr ((map_ne_zero _).mpr x.ne_zero)) |>.mpr h
  exact .inl h

lemma Covers.mono {B S : Finset (Pr F)} (hB : Covers B) (hs : B ⊆ S) : Covers S := by
  intro v hv
  obtain ⟨x,hx,h⟩ := hB v (mt (fun h => hs h) hv)
  exact ⟨x,hx,fun w hw => h w (fun h => hw (hs h))⟩

lemma Covers.prescribe {B : Finset (Pr F)} (hB : Covers B)
    (a : Pr F → Multiplicative ℤ) (ha : {v | a v ≠ 1}.Finite) :
    ∃ y : Fˣ, ∀ v : Pr F, v ∉ B → orderAt v y = a v := by
  classical
  let T := ha.toFinset \ B
  have H : ∀ v : Pr F, ∃ x : Fˣ, ∀ w : Pr F, w ∉ B →
      orderAt w x = if w=v then a w else 1 := by
    intro v
    by_cases hv : v ∈ B
    · exact ⟨1,fun w hw => by rw [map_one,if_neg (by rintro rfl; contradiction)]⟩
    obtain ⟨x,hx,h⟩ := hB v hv
    refine ⟨x ^ (-(a v).toAdd),?_⟩
    intro w hw
    rw [map_zpow]
    by_cases he : w=v
    · subst w
      rw [if_pos rfl,show orderAt v x = _ from hx]
      apply Multiplicative.toAdd.injective
      simp
    · rw [if_neg he,show orderAt w x = 1 from h w hw he,one_zpow]
  choose x hx using H
  refine ⟨∏ v ∈ T, x v,?_⟩
  intro w hw
  rw [map_prod]
  simp_rw [fun v => hx v w hw]
  by_cases he : a w = 1
  · simp [he]
  · simp [T,hw,he]

lemma Covers.adjust {S : Finset (Pr F)} (hS : Covers S) (x : Fˣ)
    (h : ∀ v : Pr F, v ∉ S → ∃ m : Multiplicative ℤ, orderAt v x = m^2) :
    ∃ y : Fˣ, x/y^2 ∈ sUnits F S := by
  classical
  have aux (v : Pr F) : ∃ m : Multiplicative ℤ, (v ∉ S → orderAt v x = m^2) ∧
      (orderAt v x = 1 → m=1) := by
    by_cases he : orderAt v x = 1
    · exact ⟨1,by simp [he]⟩
    by_cases hv : v ∈ S
    · exact ⟨1,by simp [hv]⟩
    obtain ⟨m,hm⟩ := h v hv
    exact ⟨m,fun _ => hm,fun hh => (he hh).elim⟩
  choose m hm using aux
  obtain ⟨y,hy⟩ := hS.prescribe m ((support_finite x).subset
    (fun v hv h1 => hv ((hm v).2 h1)))
  refine ⟨y,(units_iff _ _).mpr ?_⟩
  intro v hv
  rw [map_div,map_pow,hy v hv,(hm v).1 hv,div_self']
end UnitNorm
end

noncomputable section
namespace UnitNorm
open Subgroup
variable {G H : Type} [CommGroup G] [CommGroup H]

lemma norm_index_bound (i : G →* H) (N : H →* G) (hG : (sq G).index ≠ 0)
    (hNi : ∀ a, N (i a) = a^2)
    (hs : ∀ b, N b ∈ sq G → ∃ a c, b = i a * c^2)
    (he : ∃ a, a ∉ sq G ∧ i a ∈ sq H) :
    2 * (sq H).index * N.range.index ≤ (sq G).index ^ 2 := by
  have ha : sq G ≤ N.range := by
    rintro _ ⟨a,rfl⟩
    exact ⟨i a,hNi a⟩
  have h1 : sq H ≤ (sq G).comap N := by
    rintro _ ⟨b,rfl⟩
    exact ⟨N b,(map_pow N b 2).symm⟩
  have h2 : (sq G).comap N = sq H ⊔ i.range := by
    apply le_antisymm
    · intro b hb
      obtain ⟨a,c,rfl⟩ := hs b hb
      exact (sq H ⊔ i.range).mul_mem ((le_sup_right : i.range ≤ sq H ⊔ i.range) (show i a ∈ i.range from ⟨a,rfl⟩)) ((le_sup_left : sq H ≤ sq H ⊔ i.range) (show c^2 ∈ sq H from ⟨c,rfl⟩))
    · refine sup_le h1 ?_
      rintro _ ⟨a,rfl⟩
      exact ⟨a,(hNi a).symm⟩
  have h3 : sq G ≤ (sq H).comap i := by
    rintro _ ⟨a,rfl⟩
    exact ⟨i a,(map_pow i a 2).symm⟩
  have ha' := relIndex_mul_index h3
  have he' : 2 ≤ (sq G).relIndex ((sq H).comap i) := by
    obtain ⟨a,ha,h⟩ := he
    have hn : (sq G).relIndex ((sq H).comap i) ≠ 1 := fun e => ha ((relIndex_eq_one.mp e) h)
    have hz : (sq G).relIndex ((sq H).comap i) ≠ 0 := left_ne_zero_of_mul (ha'.trans_ne hG)
    omega
  have hb : 2 * ((sq H).comap i).index ≤ (sq G).index :=
    (Nat.mul_le_mul_right _ he').trans_eq ha'
  have hc : (sq H).relIndex ((sq G).comap N) = ((sq H).comap i).index := by
    rw [h2,relIndex_sup_left,index_comap]
  rw [← relIndex_mul_index h1,hc,← mul_assoc, mul_assoc _ _ N.range.index,
    (sq G).index_comap N,relIndex_mul_index ha,pow_two]
  exact Nat.mul_le_mul_right _ hb

lemma norm_index_estimate (i : G →* H) (N : H →* G) (m r : ℕ)
    (hG : (sq G).index = 2^m)
    (hH : (sq H).index * 2^r = 2^(2*m))
    (hNi : ∀ a, N (i a) = a^2)
    (hs : ∀ b, N b ∈ sq G → ∃ a c, b = i a * c^2)
    (he : ∃ a, a ∉ sq G ∧ i a ∈ sq H) :
    2 * N.range.index ≤ 2^r := by
  have h := norm_index_bound i N (by rw [hG];positivity) hNi hs he
  rw [hG,← pow_mul,mul_comm m,← hH,mul_comm 2 (sq H).index,mul_assoc] at h
  have hpos : 0 < (sq H).index := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hH.trans_ne (by positivity)))
  exact le_of_mul_le_mul_left h hpos
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup IsDedekindDomain
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def below (F : Type) [Field F] [NumberField F] [Algebra F L] (w : Pr L) : Pr F :=
  ⟨w.asIdeal.under (𝓞 F),inferInstance,Ideal.under_ne_bot _ w.ne_bot⟩

lemma above_iff (v : Pr F) (w : Pr L) :
    below F w = v ↔ w.asIdeal.LiesOver v.asIdeal := by
  rw [Ideal.liesOver_iff,HeightOneSpectrum.ext_iff]
  exact eq_comm

variable (L) in
lemma exists_above (v : Pr F) : ∃ w : Pr L, below F w = v := by
  obtain ⟨P,hP⟩ := Set.nonempty_of_ncard_ne_zero
    (IsDedekindDomain.primesOver_ncard_ne_zero v.asIdeal (𝓞 L))
  exact ⟨⟨P,hP.1,Ideal.ne_bot_of_mem_primesOver v.ne_bot hP⟩,(above_iff _ _).mpr hP.2⟩

variable (L) in
lemma above_finite (v : Pr F) : {w : Pr L | below F w = v}.Finite := by
  refine (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 L) v.ne_bot)).subset ?_
  intro w hw
  exact (Ideal.liesOver_iff_dvd_map w.isPrime.ne_top).mp ((above_iff _ _).mp hw)

variable (L) in
open scoped Classical in
def above (S : Finset (Pr F)) : Finset (Pr L) :=
  S.biUnion (fun v => (above_finite L v).toFinset)

lemma above_mem (S : Finset (Pr F)) (w : Pr L) :
    w ∈ above L S ↔ below F w ∈ S := by
  simp [above]

omit [Algebra F L] in
lemma val_transport (f : F →+* L) (g : 𝓞 F →+* 𝓞 L)
    (hg : ∀ a, f (algebraMap (𝓞 F) F a) = algebraMap (𝓞 L) L (g a))
    (v : Pr F) (w : Pr L) (h : v.asIdeal = w.asIdeal.comap g) (x : F) :
    w.valuation L (f x) ≤ 1 ↔ v.valuation F x ≤ 1 := by
  by_cases hx : v.valuation F x ≤ 1
  · obtain ⟨n,d,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    have hd : w.valuation L (algebraMap (𝓞 L) L (g d.val)) = 1 := by
      rw [w.valuation_eq_one_iff_notMem,← Ideal.mem_comap,← h]
      exact d.prop
    apply_fun f at he
    rw [map_mul,hg,hg] at he
    rw [iff_true_intro hx,iff_true,← mul_one (w.valuation L (f x)),← hd,← map_mul,he,hd]
    exact w.valuation_le_one (K := L) (g n)
  have ht : 1 < v.valuation F x := lt_of_not_ge hx
  have hx' : v.valuation F x⁻¹ < 1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  obtain ⟨n,d,he⟩ := v.exists_primeCompl_mul_eq_of_integer x⁻¹ hx'.le
  have hn : n ∈ v.asIdeal := by
    rw [← v.valuation_lt_one_iff_mem (K := F)]
    change v.valuation F (algebraMap (𝓞 F) F n) < 1
    rw [← he,map_mul,
      v.valuation_eq_one_iff_notMem.mpr d.prop,mul_one]
    exact hx'
  have hd : w.valuation L (algebraMap (𝓞 L) L (g d.val)) = 1 := by
    rw [w.valuation_eq_one_iff_notMem,← Ideal.mem_comap,← h]
    exact d.prop
  rw [h] at hn
  have hn' := (w.valuation_lt_one_iff_mem (K := L) _).mpr (show g n ∈ w.asIdeal from hn)
  apply_fun f at he
  rw [map_mul,hg,hg,map_inv₀] at he
  change w.valuation L (algebraMap (𝓞 L) L (g n)) < 1 at hn'
  rw [← he,map_mul,hd,mul_one,map_inv₀] at hn'
  have h0 : x ≠ 0 := by intro e; simp [e] at ht
  have h0' : 0 < w.valuation L (f x) := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ((map_ne_zero_iff _ f.injective).mpr h0))
  exact iff_of_false (not_le.mpr ((inv_lt_one₀ h0').mp hn')) hx

omit [Algebra F L] in
lemma val_unit_transport (f : F →+* L) (g : 𝓞 F →+* 𝓞 L)
    (hg : ∀ a, f (algebraMap (𝓞 F) F a) = algebraMap (𝓞 L) L (g a))
    (v : Pr F) (w : Pr L) (h : v.asIdeal = w.asIdeal.comap g) (x : F) :
    w.valuation L (f x) = 1 ↔ v.valuation F x = 1 := by
  by_cases hx : x=0
  · simp [hx]
  have h0 : 0 < v.valuation F x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have h0' : 0 < w.valuation L (f x) := pos_iff_ne_zero.mpr
    ((map_ne_zero _).mpr ((map_ne_zero_iff _ f.injective).mpr hx))
  rw [le_antisymm_iff,le_antisymm_iff (a := v.valuation F x),
    ← inv_le_one₀ h0',← inv_le_one₀ h0,← map_inv₀,← map_inv₀,← map_inv₀]
  exact and_congr (val_transport f g hg v w h x) (val_transport f g hg v w h x⁻¹)

lemma val_lift (w : Pr L) (x : F) :
    w.valuation L (algebraMap F L x) = 1 ↔ (below F w).valuation F x = 1 :=
  val_unit_transport (algebraMap F L) (algebraMap (𝓞 F) (𝓞 L))
    (by intro a;rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]) _ _ rfl _

def turn (σ : L ≃ₐ[F] L) (w : Pr L) : Pr L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapAlgEquiv σ).toRingEquiv.toRingHom
    (RingOfIntegers.mapAlgEquiv σ).surjective w

lemma turn_below (σ : L ≃ₐ[F] L) (w : Pr L) : below F (turn σ w) = below F w := by
  apply HeightOneSpectrum.ext
  ext x
  change RingOfIntegers.mapAlgEquiv σ (algebraMap (𝓞 F) (𝓞 L) x) ∈ w.asIdeal ↔
    algebraMap (𝓞 F) (𝓞 L) x ∈ w.asIdeal
  rw [AlgEquiv.commutes]

omit [NumberField F] in
lemma val_turn (σ : L ≃ₐ[F] L) (w : Pr L) (x : L) :
    w.valuation L (σ x) = 1 ↔ (turn σ w).valuation L x = 1 :=
  val_unit_transport σ.toRingEquiv.toRingHom
    (RingOfIntegers.mapAlgEquiv σ).toRingEquiv.toRingHom (fun _ => rfl) _ _ rfl x
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain QuadraticAlgebra
variable {F : Type} [Field F]
abbrev Quad (d : F) := QuadraticAlgebra F d 0

def conjugation (d : F) : Quad d ≃ₐ[F] Quad d where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' a b := (star_mul a b).trans (mul_comm _ _)
  map_add' := star_add
  commutes' a := by ext <;> simp

variable {d : F}
def incl (d : F) := Units.map (algebraMap F (Quad d)).toMonoidHom
def down (d : F) := Units.map (norm : Quad d →* F)

lemma incl_val (a : Fˣ) : (incl d a).val = algebraMap F (Quad d) a := rfl
lemma down_val (b : (Quad d)ˣ) : (down d b).val = b.val.norm := rfl
lemma down_incl (a : Fˣ) : down d (incl d a) = a^2 := Units.ext (norm_algebraMap _)

variable [NumberField F] [Fact (∀ r : F, r^2 ≠ d+0*r)]

instance quadNumber : NumberField (Quad d) := NumberField.of_module_finite F _

lemma incl_sunit (S : Finset (Pr F)) (x : Fˣ) :
    incl d x ∈ sUnits (Quad d) (above (Quad d) S) ↔ x ∈ sUnits F S := by
  rw [mem_sUnits,mem_sUnits]
  constructor
  · intro h v hv
    obtain ⟨w,rfl⟩ := exists_above (Quad d) v
    exact (val_lift w _).mp (h w (mt (above_mem S w).mp hv))
  intro h w hw
  exact (val_lift w _).mpr (h _ (mt (above_mem S w).mpr hw))

abbrev upUnits (d : F) [Fact (∀ r : F, r^2 ≠ d+0*r)] (S : Finset (Pr F)) :=
  sUnits (Quad d) (above (Quad d) S)

lemma star_sunit {S : Finset (Pr F)} (x : upUnits d S) (w : Pr (Quad d))
    (hw : w ∉ above (Quad d) S) : w.valuation (Quad d) (star x.val.val) = 1 := by
  apply (val_turn (conjugation d) w _).mpr
  apply x.property
  change turn (conjugation d) w ∉ above (Quad d) S
  rwa [above_mem,turn_below,← above_mem]

lemma down_sunit {S : Finset (Pr F)} (x : upUnits d S) :
    down d x.val ∈ sUnits F S := by
  rw [← incl_sunit (d := d),mem_sUnits]
  intro w hw
  rw [incl_val,down_val,algebraMap_norm_eq_mul_star,map_mul,x.property w hw,
    star_sunit x w hw, one_mul]

lemma trace_sunit {S : Finset (Pr F)} (x : upUnits d S)
    (v : Pr F) (hv : v ∉ S) : v.valuation F x.val.val.trace ≤ 1 := by
  obtain ⟨w,rfl⟩ := exists_above (Quad d) v
  have hw : w ∉ above (Quad d) S := mt (above_mem _ _).mp hv
  rw [← val_transport (algebraMap F (Quad d)) (algebraMap (𝓞 F) (𝓞 (Quad d)))
    (fun a => by rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply])
    (below F w) w rfl,algebraMap_trace_eq_add_star]
  exact ((w.valuation (Quad d)).map_add _ _).trans (by rw [x.property w hw, star_sunit x w hw,max_self])

def extendU (d : F) [Fact (∀ r : F, r^2 ≠ d+0*r)] (S : Finset (Pr F)) :
    sUnits F S →* upUnits d S :=
  ((incl d).comp (sUnits F S).subtype).codRestrict _ (fun x => (incl_sunit S x.val).mpr x.property)

def normU (d : F) [Fact (∀ r : F, r^2 ≠ d+0*r)] (S : Finset (Pr F)) :
    upUnits d S →* sUnits F S :=
  ((down d).comp (upUnits d S).subtype).codRestrict _ down_sunit
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain QuadraticAlgebra
open scoped WithZero
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
-- Control the norm kernel even above two by completing the quadratic form integrally.
lemma quadratic_dominates (v : Valuation F ℤᵐ⁰) (p y c e : F)
    (hc : v c ≤ 1) (he : v e ≤ 1)
    (hy : v (y^2) < v (p^2+c*y*p-e*y^2)) :
    v (p^2+c*y*p-e*y^2) = v (p^2) := by
  have h1 : v (e*y^2) ≤ v (y^2) := by rw [map_mul];exact mul_le_of_le_one_left' he
  have h2 : v (c*y*p) ≤ v y * v p := by
    rw [map_mul,map_mul]
    exact mul_le_mul_left (mul_le_of_le_one_left' hc) _
  have hp : v y < v p := by
    by_contra! h
    apply hy.not_ge
    apply (v.map_sub _ _).trans
    refine max_le ((v.map_add _ _).trans (max_le ?_ ?_)) h1
    · rw [map_pow,map_pow]; exact pow_le_pow_left₀ zero_le h 2
    · rw [map_pow,pow_two];exact h2.trans (by gcongr)
  have hp' : v p ≠ 0 := ne_of_gt (zero_le.trans_lt hp)
  have h3 : v (c*y*p) < v (p^2) := by
    rw [map_pow,pow_two]
    exact h2.trans_lt (mul_lt_mul_of_pos_right hp (pos_iff_ne_zero.mpr hp'))
  rw [v.map_sub_eq_of_lt_left ((h1.trans_lt hy).trans_le (by
    have h4 := v.map_sub (p^2+c*y*p) (e*y^2)
    exact le_of_not_gt (fun h => (max_lt h ((h1.trans_lt hy))).not_ge h4))),
    v.map_add_eq_of_lt_left h3]

def LocalShape (v : Pr F) (d : F) : Prop :=
  ∃ c e : F, v.valuation F c ≤ 1 ∧ v.valuation F e ≤ 1 ∧ d=c^2+4*e

lemma parity_step (v : Pr F) (a : Fˣ) (y t d : F)
    (ht : v.valuation F t = 1) (hd : v.valuation F d = 1) (hl : LocalShape v d)
    (h : a.val*(a.val-4*t)=d*y^2) (ha : v.valuation F a.val ≤ 1) :
    ∃ m : Multiplicative ℤ, orderAt v a = m^2 := by
  let w := v.valuation F
  have h4 : w 4 ≤ 1 := by
    simpa only [map_ofNat] using (v.valuation_le_one (K := F) 4)
  have hle : w (y^2) ≤ w a.val := by
    have hb : w (a.val-4*t) ≤ 1 := (w.map_sub _ _).trans (max_le ha
      (by rw [map_mul,show w t = 1 from ht,mul_one];exact h4))
    rw [← one_mul (w (y^2)),← show w d = 1 from hd,← map_mul,← h,map_mul]
    exact mul_le_of_le_one_right' hb
  suffices hs : ∃ x : F, w (x^2)=w a.val by
    obtain ⟨x,hx⟩ := hs
    have hn : x ≠ 0 := by
      intro hz
      rw [hz,zero_pow (by decide),map_zero] at hx
      exact (map_ne_zero w).mpr a.ne_zero hx.symm
    refine ⟨orderAt v (Units.mk0 x hn),WithZero.coe_inj.mp ?_⟩
    rw [WithZero.coe_pow,v.valuationOfNeZero_eq,v.valuationOfNeZero_eq,Units.val_mk0,← map_pow]
    exact hx.symm
  rcases hle.eq_or_lt with he|hlt
  · exact ⟨y,he⟩
  obtain ⟨c,e,hc,he,hd'⟩ := hl
  let p := (a.val-c*y)/2
  have hp : p^2+c*y*p-e*y^2=a.val*t := by
    dsimp [p]
    rw [hd'] at h
    linear_combination h / 4
  have hr : w (p^2+c*y*p-e*y^2)=w a.val := by rw [hp,map_mul,show w t = 1 from ht,mul_one]
  exact ⟨p,(quadratic_dominates w p y c e hc he (hlt.trans_eq hr.symm)).symm.trans hr⟩
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain QuadraticAlgebra
variable {F : Type} [Field F] [NumberField F]

lemma sunit_square {S : Finset (Pr F)} (x : Fˣ) (h : x^2 ∈ sUnits F S) :
    x ∈ sUnits F S := by
  rw [units_iff] at h ⊢
  intro v hv
  specialize h v hv
  rw [map_pow] at h
  exact pow_left_injective (by decide : 2 ≠ 0) (h.trans (one_pow _).symm)

variable {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)] {S : Finset (Pr F)}

lemma descend_class (x : upUnits d S) (a : Fˣ) (y : Fˣ)
    (h : a/y^2 ∈ sUnits F S) (z : Quad d)
    (hz : z^2 = algebraMap F (Quad d) a * x.val.val) :
    ∃ t u, x = extendU d S t * u^2 := by
  let g : sUnits F S := ⟨a/y^2,h⟩
  have hn : z ≠ 0 := by
    intro he
    have hs : algebraMap F (Quad d) a * x.val.val ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (algebraMap F (Quad d)).injective).mpr a.ne_zero) x.val.ne_zero
    exact hs (by rw [← hz,he];simp)
  let b := Units.mk0 z hn / incl d y
  have hh : b^2 = incl d g.val * x.val := by
    change (Units.mk0 z hn / incl d y)^2 = incl d (a/y^2) * x.val
    rw [div_pow,map_div,map_pow,div_mul_eq_mul_div]
    congr 1
    exact Units.ext hz
  have hb : b ∈ upUnits d S := sunit_square b (by
    rw [hh]
    exact (upUnits d S).mul_mem ((incl_sunit S _).mpr h) x.property)
  refine ⟨g⁻¹,⟨b,hb⟩,Subtype.ext ?_⟩
  change x.val = incl d g.val⁻¹ * b^2
  rw [map_inv,hh,inv_mul_cancel_left]

lemma kernel_descent (hS : Covers S) (hd : ∀ v : Pr F, v ∉ S →
    v.valuation F d = 1 ∧ LocalShape v d)
    (x : upUnits d S) (h : normU d S x ∈ sq (sUnits F S)) :
    ∃ a b, x = extendU d S a * b^2 := by
  obtain ⟨t,ht⟩ := (mem_sq _).mp h
  have hn : x.val.val.norm = t.val.val^2 := congrArg (fun x => x.val.val) ht.symm
  let A := x.val.val.trace + 2*t.val.val
  let f := algebraMap F (Quad d)
  let z := x.val.val + f t.val.val
  have hz : z^2 = f A * x.val.val := by
    dsimp [z,A,f]
    rw [add_sq,sq_eq_trace_smul_sub_norm,Algebra.smul_def,hn,map_pow,map_add,map_mul,map_ofNat]
    ring
  by_cases hA : A=0
  · rw [hA,map_zero,zero_mul,sq_eq_zero_iff] at hz
    have hx : x.val.val = f (-t.val.val) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hz
    have hm : -t.val ∈ sUnits F S := by
      intro v hv
      rw [Units.val_neg, Valuation.map_neg]
      exact t.property v hv
    exact ⟨⟨_,hm⟩,1,by rw [one_pow,mul_one];exact Subtype.ext (Units.ext hx)⟩
  let a := Units.mk0 A hA
  suffices hs : ∀ v : Pr F, v ∉ S → ∃ m : Multiplicative ℤ, orderAt v a = m^2 by
    obtain ⟨y,hy⟩ := hS.adjust a hs
    exact descend_class x a y hy z hz
  intro v hv
  apply parity_step v a (2*x.val.val.im) t.val.val d (t.property v hv) (hd v hv).1 (hd v hv).2
  · change A*(A-4*t.val.val) = _
    simp only [A,trace_def,norm_def] at hn ⊢
    linear_combination 4*hn
  · have h2 : v.valuation F 2 ≤ 1 := by
      simpa only [map_ofNat] using v.valuation_le_one (K := F) 2
    apply ((v.valuation F).map_add _ _).trans
    exact max_le (trace_sunit x v hv) (by rw [map_mul,t.property v hv,mul_one];exact h2)
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain QuadraticAlgebra
open scoped WithZero
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma lift_small (w : Pr L) (x : F) :
    w.valuation L (algebraMap F L x) < 1 ↔ (below F w).valuation F x < 1 := by
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne, Ne,Ne,val_lift]
  exact and_congr (val_transport _ (algebraMap (𝓞 F) (𝓞 L))
    (fun a => by rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]) _ _ rfl _) Iff.rfl

omit [NumberField F] in
lemma turn_small (σ : L ≃ₐ[F] L) (w : Pr L) (x : L) :
    w.valuation L (σ x) < 1 ↔ (turn σ w).valuation L x < 1 := by
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne, Ne,Ne,val_turn]
  exact and_congr (val_transport σ.toRingEquiv.toRingHom
    (RingOfIntegers.mapAlgEquiv σ).toRingEquiv.toRingHom (fun _ => rfl) _ _ rfl _) Iff.rfl

def Splits (v : Pr F) (d : F) : Prop :=
  ∃ y : F, v.valuation F (d/y^2-1) < 1

omit [NumberField F] in
lemma two_roots (V : Valuation F ℤᵐ⁰) (h2 : V 2=1) (x : F)
    (h : V (x^2-1) < 1) : ¬ (V (-x-1) < 1 ↔ V (x-1) < 1) := by
  intro he
  have hor : V (x-1)<1 ∨ V (-x-1)<1 := by
    by_contra! hh
    apply h.not_ge
    rw [show x^2-1 = -((x-1)*(-x-1)) by ring,V.map_neg,map_mul]
    exact one_le_mul_of_one_le_of_one_le hh.1 hh.2
  have hx := hor.elim id he.mp
  have hh := (V.map_add (x-1) (-x-1)).trans_lt (max_lt hx (he.mpr hx))
  rw [show x-1+(-x-1) = -2 by ring,V.map_neg,h2] at hh
  exact lt_irrefl _ hh

variable {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]

lemma two_above (w : Pr (Quad d)) (ho : (below F w).valuation F 2 = 1)
    (h : Splits (below F w) d) : turn (conjugation d) w ≠ w := by
  intro he
  obtain ⟨y,hy⟩ := h
  let f := algebraMap F (Quad d)
  let z : Quad d := omega / f y
  have hz : z^2-1 = f (d/y^2-1) := by
    dsimp [z,f]
    rw [map_sub,map_one,map_div₀,map_pow,div_pow,pow_two (omega : Quad d),
      omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have hσ : conjugation d z = -z := by
    have hu : conjugation d omega = -(omega : Quad d) := by
      change star (omega : Quad d) = _
      ext <;> simp
    dsimp [z,f]
    rw [map_div₀,hu,AlgEquiv.commutes,neg_div]
  have h2 : w.valuation (Quad d) 2 = 1 := by
    simpa only [map_ofNat] using (val_lift w _).mpr ho
  apply two_roots (w.valuation (Quad d)) h2 z (by rw [hz];exact (lift_small w _).mpr hy)
  have hu := turn_small (conjugation d) w (z-1)
  rwa [map_sub,hσ,map_one,he] at hu
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField InfinitePlace IsDedekindDomain QuadraticAlgebra
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

def bad (S : Finset (Pr F)) (d : F) := S.filter (fun v => ¬ Splits v d)

lemma odd_val (v : Pr F) (h : (2 : 𝓞 F) ∉ v.asIdeal) : v.valuation F 2 = 1 := by
  simpa only [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := F)).mpr h

lemma degree_count (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] :
    Module.finrank ℚ F = 2*(NumberField.Units.rank F + 1) := by
  rw [IsTotallyComplex.finrank,NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero]
  have h : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [IsTotallyComplex.finrank] at h
  omega

variable (d : F) [Fact (∀ r : F, r^2 ≠ d+0*r)]

lemma above_count (S : Finset (Pr F)) (ho : OddSet S) :
    2*S.card ≤ (above (Quad d) S).card + (bad S d).card := by
  have hdisj : (S : Set (Pr F)).PairwiseDisjoint
      (fun v => (above_finite (Quad d) v).toFinset) := by
    intro v _ u _ h
    simp only [Function.onFun,Finset.disjoint_left,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact fun w hw hw' => h (hw.symm.trans hw')
  rw [above,bad,Finset.card_biUnion hdisj,Finset.card_filter,← Finset.sum_add_distrib]
  have h2 : 2*S.card = ∑ _v ∈ S, 2 := by simp [mul_comm]
  rw [h2]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨w,rfl⟩ := exists_above (Quad d) v
  have hw : w ∈ (above_finite (Quad d) (below F w)).toFinset := by simp
  split_ifs with hs
  · rw [add_zero]
    exact Finset.one_lt_card.mpr ⟨turn (conjugation d) w,by simp [turn_below],w,hw,
      two_above w (odd_val _ (ho _ hv)) hs⟩
  · exact Nat.succ_le_succ (Finset.card_pos.mpr ⟨w,hw⟩)

variable [IsTotallyComplex F]

lemma quadratic_rank :
    NumberField.Units.rank (Quad d) + 1 = 2*(NumberField.Units.rank F+1) := by
  have := isTotallyComplex_of_algebra F (Quad d)
  have h := Module.finrank_mul_finrank ℚ F (Quad d)
  rw [finrank_eq_two,degree_count F,degree_count (Quad d)] at h
  omega

lemma norm_card (S : Finset (Pr F)) (ho : OddSet S) :
    (sq (sUnits F S)).index ^ 2 ≤
      (sq (upUnits d S)).index * 2^(bad S d).card := by
  rw [card_sunits, card_sunits,quadratic_rank,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := above_count d S ho
  omega
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain QuadraticAlgebra
variable {F : Type} [Field F] [NumberField F]
variable {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]

omit [NumberField F] in
lemma no_root (x : F) : x^2 ≠ d := by
  simpa using (Fact.out (p := ∀ r : F, r^2 ≠ d+0*r) x)

lemma new_square (S : Finset (Pr F)) (hd : ∀ v : Pr F, v ∉ S → v.valuation F d = 1) :
    ∃ a, a ∉ sq (sUnits F S) ∧ extendU d S a ∈ sq (upUnits d S) := by
  have hd0 : d ≠ 0 := by intro h; exact no_root (d := d) 0 (by simp [h])
  let a : sUnits F S := ⟨Units.mk0 d hd0,hd⟩
  have h : (omega : Quad d)^2=algebraMap F (Quad d) d := by
    rw [pow_two,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have hu : (omega : Quad d) ≠ 0 := by
    intro he
    apply ((map_ne_zero_iff _ (algebraMap F (Quad d)).injective).mpr hd0)
    rw [← h,he];simp
  let z := Units.mk0 (omega : Quad d) hu
  have he : z^2 = incl d a.val := Units.ext h
  have hz : z ∈ upUnits d S := sunit_square z (by rw [he];exact (incl_sunit S _).mpr a.property)
  refine ⟨a,?_,⟨⟨z,hz⟩,Subtype.ext he⟩⟩
  rintro ⟨b,hb⟩
  exact no_root (d := d) b.val.val (congrArg (fun x : sUnits F S => x.val.val) hb)

theorem first_inequality [IsTotallyComplex F] (S : Finset (Pr F)) (ho : OddSet S)
    (hS : Covers S) (hd : ∀ v : Pr F, v ∉ S → v.valuation F d = 1 ∧ LocalShape v d) :
    2 * (normU d S).range.index ≤ 2^(bad S d).card := by
  have hG : (sq (sUnits F S)).index ≠ 0 := by rw [card_sunits];positivity
  have hH : 0 < (sq (upUnits d S)).index := by rw [card_sunits];positivity
  have h := (norm_index_bound (extendU d S) (normU d S) hG
    (fun a => Subtype.ext (down_incl a.val)) (kernel_descent hS hd)
    (new_square S (fun v hv => (hd v hv).1))).trans (norm_card d S ho)
  rw [mul_comm 2 (sq (upUnits d S)).index,mul_assoc] at h
  exact le_of_mul_le_mul_left h hH
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsLocalRing
variable {F : Type} [Field F] [NumberField F]
abbrev LocalR (v : Pr F) := (v.valuation F).valuationSubring
abbrev Res (v : Pr F) := ResidueField (LocalR v)
abbrev red (v : Pr F) := residue (LocalR v)
def localMap (v : Pr F) : 𝓞 F →+* LocalR v :=
  (algebraMap (𝓞 F) F).codRestrict (LocalR v).toSubring (fun x => v.valuation_le_one (K := F) x)
def residueO (v : Pr F) : 𝓞 F →+* Res v := (red v).comp (localMap v)

lemma red_zero (v : Pr F) (x : LocalR v) :
    red v x = 0 ↔ v.valuation F x.val < 1 :=
  (residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff F _)

lemma red_eq (v : Pr F) (x y : LocalR v) :
    red v x = red v y ↔ v.valuation F (x.val-y.val)<1 := by
  rw [← sub_eq_zero,← map_sub]
  exact red_zero v _

lemma residueO_zero (v : Pr F) (x : 𝓞 F) : residueO v x = 0 ↔ x ∈ v.asIdeal :=
  (red_zero v (localMap v x)).trans (v.valuation_lt_one_iff_mem (K := F) _)

def residueLift (v : Pr F) : (𝓞 F ⧸ v.asIdeal) →+* Res v :=
  Ideal.Quotient.lift _ (residueO v) (fun a => (residueO_zero v a).mpr)

lemma residue_onto (v : Pr F) : Function.Surjective (residueLift v) := by
  let _ := Ideal.Quotient.field v.asIdeal
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨a,b,e⟩ := v.exists_primeCompl_mul_eq_of_integer x.val x.property
  have h : red v x * residueO v b.val = residueO v a :=
     (map_mul (red v) x (localMap v b.val)).symm.trans
      (congrArg (red v) (show x*localMap v b.val=localMap v a from Subtype.ext e))
  refine ⟨Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal b.val,?_⟩
  rw [map_div₀]
  change residueO v a / residueO v b.val = red v x
  exact (div_eq_iff (mt (residueO_zero v _).mp b.prop)).mpr h.symm

lemma res_card (v : Pr F) : Nat.card (Res v) = Ideal.absNorm v.asIdeal := by
  let _ := Ideal.Quotient.field v.asIdeal
  exact (Nat.card_eq_of_bijective _ ⟨(residueLift v).injective,residue_onto v⟩).symm

instance (v : Pr F) : Finite (Res v) :=
  (Nat.card_pos_iff.mp (by
    rw [res_card]
    exact Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero v.ne_bot))).2
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]

lemma prime_step (v : Pr F) : ∃ π : Fˣ, orderAt v π = Multiplicative.ofAdd (-1) := by
  obtain ⟨p,hp⟩ := v.valuation_exists_uniformizer F
  have hn : p ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hp
    exact WithZero.coe_ne_zero hp.symm
  refine ⟨Units.mk0 p hn,WithZero.coe_inj.mp ?_⟩
  rw [v.valuationOfNeZero_eq,Units.val_mk0,hp]
  rfl

def piV (v : Pr F) := (prime_step v).choose
def ordZ (v : Pr F) (x : Fˣ) : ℤ := (orderAt v x).toAdd

def unitV (v : Pr F) : Fˣ →* Fˣ where
  toFun x := x * (piV v)^(ordZ v x)
  map_one' := by simp [ordZ]
  map_mul' := by intro x y; simp [ordZ,zpow_add]; ac_rfl

lemma unitV_val (v : Pr F) (x : Fˣ) :
    v.valuation F (unitV v x) = 1 := by
  rw [← ord_unit]
  change orderAt v (x * (piV v)^(ordZ v x)) = 1
  rw [map_mul,map_zpow,show orderAt v (piV v) = _ from (prime_step v).choose_spec]
  apply Multiplicative.toAdd.injective
  simp [ordZ]

lemma unitV_eq (v : Pr F) (x : Fˣ) (h : v.valuation F x = 1) : unitV v x = x := by
  have he : ordZ v x = 0 := congrArg Multiplicative.toAdd ((ord_unit v x).mpr h)
  change x * (piV v)^(ordZ v x) = x
  rw [he,zpow_zero,mul_one]

def residueV (v : Pr F) : Fˣ →* (Res v)ˣ :=
  let g : Fˣ →* LocalR v := {
    toFun := fun x => ⟨_,(unitV_val v x).le⟩
    map_one' := Subtype.ext (congrArg Units.val (map_one (unitV v)))
    map_mul' := fun x y => Subtype.ext (congrArg Units.val (map_mul (unitV v) x y)) }
  ((red v).toMonoidHom.comp g).toHomUnits

lemma residueV_eq (v : Pr F) (x : Fˣ) (h : v.valuation F x=1) :
    (residueV v x).val = red v ⟨x.val,h.le⟩ := by
  apply congrArg (red v)
  exact Subtype.ext (congrArg Units.val (unitV_eq v x h))

open scoped Classical
local instance (v : Pr F) : Fintype (Res v) := Fintype.ofFinite _
def sgn (v : Pr F) : Fˣ →* ℤˣ :=
  (Units.map (quadraticChar (Res v)).toMonoidHom).comp (residueV v)

lemma sgn_eq (v : Pr F) (x : Fˣ) : sgn v x = 1 ↔ IsSquare (residueV v x).val := by
  rw [← Units.val_inj]
  exact quadraticChar_one_iff_isSquare (residueV v x).ne_zero

lemma sign_sq (x : ℤˣ) : x^2 = 1 := by
  rcases Int.units_eq_one_or x with h|h <;> simp [h]

lemma sign_card : Nat.card ℤˣ = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1,-1,by decide,Set.eq_univ_of_forall ?_⟩
  intro x
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using Int.units_eq_one_or x
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsLocalRing
variable {F : Type} [Field F] [NumberField F]
open scoped WithZero

def par (v : Pr F) : Fˣ →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (ordZ v x : ZMod 2)
  map_one' := by simp [ordZ]
  map_mul' := by intro x y; simp [ordZ]

lemma par_iff (v : Pr F) (x : Fˣ) :
    par v x = 1 ↔ ∃ z : ℤ, ordZ v x = 2*z := by
  change (Multiplicative.ofAdd ((ordZ v x : ℤ) : ZMod 2) = Multiplicative.ofAdd 0) ↔ _
  rw [EmbeddingLike.apply_eq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num [dvd_def]

lemma par_one (v : Pr F) (x : Fˣ) (hx : v.valuation F x = 1) : par v x = 1 := by
  exact (par_iff _ _).mpr ⟨0,by simp [ordZ,(ord_unit v x).mpr hx]⟩

lemma res_one (v : Pr F) (x : Fˣ) (hx : v.valuation F x = 1) :
    residueV v x = 1 ↔ v.valuation F (x.val-1) < 1 := by
  rw [← Units.val_inj,residueV_eq v x hx,Units.val_one,← map_one (red v),red_eq]
  rfl

lemma res_onto (v : Pr F) (u : (Res v)ˣ) :
    ∃ x : Fˣ, v.valuation F x=1 ∧ residueV v x=u := by
  obtain ⟨a,ha⟩ := residue_surjective u.val
  have he : v.valuation F a.val = 1 :=
    eq_of_le_of_not_lt a.property (fun h => u.ne_zero (ha.symm.trans ((red_zero v a).mpr h)))
  have hn : a.val ≠ 0 := by intro h; simp [h] at he
  exact ⟨Units.mk0 a.val hn, he, Units.ext ((residueV_eq _ _ he).trans ha)⟩

lemma split_sign (v : Pr F) (x : Fˣ) (hs : Splits v x.val) : sgn v x=1 := by
  obtain ⟨y,hy⟩ := hs
  have h0 : y ≠ 0 := by intro h; simp [h] at hy
  let z := Units.mk0 y h0
  have hh : v.valuation F ((x/z^2).val-1)<1 := by
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val];exact hy
  have ht : v.valuation F (x/z^2).val = 1 := by
    have e : v.valuation F ((x/z^2).val-1)<v.valuation F 1 := by rw [map_one];exact hh
    exact ((v.valuation F).map_eq_of_sub_lt e).trans (map_one _)
  have h : sgn v (x/z^2) = 1 := by
    rw [sgn_eq,(res_one v _ ht).mpr hh]
    exact ⟨1,by simp⟩
  rwa [map_div,map_pow,sign_sq,div_one] at h

lemma local_square (v : Pr F) (x : Fˣ) (hp : par v x = 1) (hs : sgn v x=1) :
    Splits v x.val := by
  obtain ⟨a,ha⟩ := (sgn_eq v _).mp hs
  have ha0 : a ≠ 0 := by
    intro hz
    exact (residueV v x).ne_zero (by rw [ha,hz,zero_mul])
  obtain ⟨y,hy,hey⟩ := res_onto v (Units.mk0 a ha0)
  obtain ⟨m,hm⟩ := (par_iff v _).mp hp
  let z := y/(piV v)^m
  have he : x/z^2 = unitV v x / y^2 := by
    change x / (y / piV v ^ m)^2 = x * piV v^(ordZ v x) / y^2
    rw [hm,mul_comm 2 m,zpow_mul, zpow_ofNat,div_pow,div_div_eq_mul_div]
  have hu : v.valuation F (x/z^2).val = 1 := by
    rw [he, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,map_div₀,map_pow,unitV_val,hy]
    simp
  have hr : residueV v (x/z^2) = 1 := by
    rw [map_div,map_pow,div_eq_one]
    have hh : residueV v z = residueV v y := by
      have ht : unitV v z = y := by
        have hm' : ordZ v z = m := by
          simp [ordZ,z,(ord_unit v y).mpr hy, piV, (prime_step v).choose_spec,orderAt]
        change z * piV v ^ ordZ v z = y
        rw [hm']; exact div_mul_cancel _ _
      apply Units.ext
      rw [residueV_eq v y hy]
      exact congrArg (red v) (Subtype.ext (congrArg Units.val ht))
    rw [hh,hey]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,pow_two]
    exact ha
  have tt := (res_one v _ hu).mp hr
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] at tt
  exact ⟨z.val,tt⟩
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain QuadraticAlgebra
open scoped WithZero
variable {F : Type} [Field F] [NumberField F]

lemma par_val (v : Pr F) (x y : Fˣ) (h : v.valuation F x = v.valuation F y) :
    par v x = par v y := by
  have he : orderAt v x = orderAt v y := by
    apply WithZero.coe_inj.mp
    rwa [v.valuationOfNeZero_eq,v.valuationOfNeZero_eq]
  exact congrArg (fun z : Multiplicative ℤ => Multiplicative.ofAdd (z.toAdd : ZMod 2)) he

lemma par_sq (v : Pr F) (x : Fˣ) : par v (x^2) = 1 := by
  rw [map_pow]
  exact (show ∀ u : Multiplicative (ZMod 2), u^2=1 by decide) _

lemma par_dominant (v : Pr F) (x d : Fˣ) (y : F)
    (h : v.valuation F x = v.valuation F (d.val*y^2)) :
    par v x = par v d := by
  have hn : y ≠ 0 := by
    intro he
    exact (map_ne_zero (v.valuation F)).mpr x.ne_zero (by rw [he,zero_pow (by decide),mul_zero,map_zero] at h;exact h)
  rw [par_val v x (d*(Units.mk0 y hn)^2) h,map_mul,par_sq,mul_one]

lemma minus_one_test (v : Pr F) (x : Fˣ) (a : F)
    (h : v.valuation F (x.val-a^2) < v.valuation F (a^2)) :
    Splits v x.val := by
  have hp := zero_le.trans_lt h
  have hn : a^2 ≠ 0 := fun e => by rw [e,map_zero] at hp; exact (lt_irrefl _ hp)
  exact ⟨a,by rw [div_sub_one hn,map_div₀,div_lt_one₀ hp];exact h⟩

lemma local_norm_test (v : Pr F) (x d : Fˣ) (a b : F) (hx : x.val = a^2-d.val*b^2)
    (h : ¬ Splits v d.val) :
    (par v d = 1 → par v x = 1) ∧ (par v d ≠ 1 → par v x = 1 → sgn v x = 1) := by
  let V := v.valuation F
  have hx0 : 0 < V x.val := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr x.ne_zero)
  rcases lt_trichotomy (V (d.val*b^2)) (V (a^2)) with lt|eq|gt
  · have he : V x.val = V (1*a^2) := by rw [hx,one_mul,V.map_sub_eq_of_lt_left lt]
    have hsign : sgn v x = 1 := by
      apply split_sign
      apply minus_one_test v x a
      rw [hx,sub_right_comm,sub_self,zero_sub,Valuation.map_neg]
      exact lt
    exact ⟨fun _ => (par_dominant v x 1 a he).trans (map_one _),fun _ _ => hsign⟩
  · have he : V x.val ≤ V (a^2) := by rw [hx];exact (V.map_sub _ _).trans (max_le le_rfl eq.le)
    have hp := hx0.trans_le he
    have ha : a^2 ≠ 0 := fun e => by rw [e,map_zero] at hp;exact (lt_irrefl _ hp)
    have hh : V x.val = V (a^2) := by
      refine he.eq_or_lt.resolve_right fun hh => h ⟨a/b,?_⟩
      rw [div_pow,div_div_eq_mul_div,div_sub_one ha,← neg_sub,← hx, map_div₀,Valuation.map_neg]
      exact (div_lt_one₀ hp).mpr hh
    have h₁ : par v x = 1 := (par_dominant v x 1 a (by rw [Units.val_one,one_mul];exact hh)).trans (map_one _)
    have h₂ := par_dominant v x d b (hh.trans eq.symm)
    exact ⟨fun _ => h₁,fun hd => (hd (h₂.symm.trans h₁)).elim⟩
  · have he : V x.val = V (d.val*b^2) := by rw [hx,V.map_sub_eq_of_lt_right gt]
    rw [par_dominant v x d b he]
    exact ⟨id,fun hh h => (hh h).elim⟩
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {B T S : Finset (Pr F)}

def FullSigns (B T : Finset (Pr F)) : Prop :=
  ∀ f : Pr F → ℤˣ, ∃ x : sUnits F B, ∀ v ∈ T, sgn v x.val = f v

lemma su_mono (hs : B ⊆ S) : sUnits F B ≤ sUnits F S :=
  fun _ hx v hv => hx v (fun h => hv (hs h))

-- Local tests at odd primes.
abbrev Bit := Multiplicative (ZMod 2)

lemma prescribe_par (hb : Covers B) (hd : Disjoint B T) (f : Pr F → Bit) :
    ∃ x : sUnits F (B ∪ T), ∀ v ∈ T, par v x.val = f v := by
  let a : Pr F → Multiplicative ℤ := fun v =>
    if v ∈ T then Multiplicative.ofAdd (f v).toAdd.val else 1
  obtain ⟨x,hx⟩ := hb.prescribe a ((Finset.finite_toSet T).subset (by
    intro v hv
    by_contra hn
    exact hv (if_neg hn)))
  have hm : x ∈ sUnits F (B ∪ T) := by
    apply (units_iff _ _).mpr
    intro v hv
    simp only [Finset.mem_union,not_or] at hv
    exact (hx v hv.1).trans (if_neg hv.2)
  refine ⟨⟨x,hm⟩,?_⟩
  intro v hv
  have hn : v ∉ B := fun h => Finset.disjoint_left.mp hd h hv
  change Multiplicative.ofAdd ((orderAt v x).toAdd : ZMod 2) = f v
  simp [hx v hn,a,hv]

lemma prescribe_local (hb : Covers B) (hd : Disjoint B T) (ht : FullSigns B T)
    (f : Pr F → Bit) (g : Pr F → ℤˣ) :
    ∃ x : sUnits F (B ∪ T), ∀ v ∈ T, par v x.val = f v ∧ sgn v x.val = g v := by
  obtain ⟨x,hx⟩ := prescribe_par hb hd f
  obtain ⟨y,hy⟩ := ht (fun v => g v / sgn v x.val)
  have hm : y.val ∈ sUnits F (B ∪ T) := su_mono Finset.subset_union_left y.property
  refine ⟨⟨y.val*x.val,mul_mem hm x.property⟩,?_⟩
  intro v hv
  have hn : v ∉ B := fun h => Finset.disjoint_left.mp hd h hv
  change par v (y.val*x.val) = _ ∧ sgn v (y.val*x.val) = _
  rw [map_mul,map_mul,par_one _ _ (y.property v hn),one_mul,hx v hv,hy v hv,div_mul_cancel]
  exact ⟨rfl,rfl⟩

lemma finite_by_squares {H : Subgroup (sUnits F S)} (h : sq (sUnits F S) ≤ H) :
    Finite ((sUnits F S) ⧸ H) := by
  apply Nat.finite_of_card_ne_zero
  change H.index ≠ 0
  exact ne_zero_of_dvd_ne_zero (by rw [card_sunits];positivity) (index_dvd_of_le h)

lemma bit_card : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card];decide

def code (x : Bit) : ℤˣ := if x=1 then 1 else -1

lemma code_injective : Function.Injective code := by
  exact of_decide_eq_true rfl
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup QuadraticAlgebra
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S B T : Finset (Pr F)}
variable {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]

lemma norms_contain_sq (d : F) [Fact (∀ r : F, r^2 ≠ d+0*r)] (S : Finset (Pr F)) :
    sq (sUnits F S) ≤ (normU d S).range := by
  rintro _ ⟨a,rfl⟩
  exact ⟨extendU d S a,Subtype.ext (down_incl a.val)⟩

lemma test_range (v : Pr F) (D : Fˣ) (hD : D.val=d) (h : ¬ Splits v d)
    (x : sUnits F S) (hx : x ∈ (normU d S).range) :
    (par v D = 1 → par v x.val=1) ∧ (par v D ≠ 1 → par v x.val=1 → sgn v x.val=1) := by
  obtain ⟨b,rfl⟩ := hx
  apply local_norm_test v _ D b.val.val.re b.val.val.im
  · change b.val.val.norm = _
    rw [hD,norm_def];ring
  · rwa [hD]

lemma cosets_lb (hb : Covers B) (hd : Disjoint B T) (ht : FullSigns B T)
    (hs : ∀ v ∈ B, Splits v d) : 2^(bad (B ∪ T) d).card ≤ (normU d (B ∪ T)).range.index := by
  let P := bad (B ∪ T) d
  let A := sUnits F (B ∪ T)
  let N := normU d (B ∪ T)
  have hn : d ≠ 0 := fun h => no_root (d := d) 0 (by simp [h])
  let D := Units.mk0 d hn
  have aux (f : P → Bit) : ∃ x : A, ∀ v : P,
      par v.val x.val = (if par v.val D=1 then f v else 1) ∧ sgn v.val x.val = code (f v) := by
    let g (v : Pr F) := if h : v ∈ P then f ⟨v,h⟩ else 1
    obtain ⟨x,hx⟩ := prescribe_local hb hd ht (fun v => if par v D = 1 then g v else 1)
      (fun v => code (g v))
    refine ⟨x,?_⟩
    intro v
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp v.property
    have ht' := (Finset.mem_union.mp h).resolve_left (fun he => hv (hs _ he))
    simpa [g,v.property] using hx _ ht'
  choose x hx using aux
  let q : (P → Bit) → (A ⧸ N.range) := fun f => QuotientGroup.mk (x f)
  have hq : Function.Injective q := by
    intro f g he
    have hy : x f / x g ∈ N.range := QuotientGroup.eq_iff_div_mem.mp he
    funext v
    obtain ⟨h₁,h₂⟩ := test_range (d := d) (S := B ∪ T) v.val D rfl (Finset.mem_filter.mp v.property).2 _ hy
    rw [Subgroup.coe_div,map_div,(hx f v).1,(hx g v).1] at h₁
    rw [Subgroup.coe_div,map_div,map_div,(hx f v).1,(hx g v).1,(hx f v).2,(hx g v).2] at h₂
    by_cases hp : par v.val D = 1
    · simpa only [if_pos hp,div_eq_one] using h₁ hp
    exact code_injective (div_eq_one.mp (h₂ hp (by simp [hp])))
  have : Finite (A ⧸ N.range) := finite_by_squares (norms_contain_sq d _)
  have h := Nat.card_le_card_of_injective q hq
  rw [Nat.card_fun,bit_card,Nat.card_eq_fintype_card (α := ↥P),Fintype.card_coe] at h
  exact h

lemma force_square [IsTotallyComplex F] (hb : Covers B) (hd : Disjoint B T) (ht : FullSigns B T)
    (ho : OddSet (B ∪ T)) (x : sUnits F (B ∪ T)) (hs : ∀ v ∈ B, Splits v x.val.val)
    (hl : ∀ v : Pr F, v ∉ B ∪ T → LocalShape v x.val.val) :
    x ∈ sq (sUnits F (B ∪ T)) := by
  by_contra h
  have hf : Fact (∀ r : F, r^2 ≠ x.val.val+0*r) := by
    refine ⟨fun r hr => ?_⟩
    rw [zero_mul,add_zero] at hr
    have hn : r ≠ 0 := by intro e; exact x.val.ne_zero (by rw [← hr,e];simp)
    let y := Units.mk0 r hn
    have he : y^2 = x.val := Units.ext hr
    exact h ⟨⟨y,sunit_square y (he.symm ▸ x.property)⟩,Subtype.ext he⟩
  have h1 := first_inequality (d := x.val.val) _ ho (hb.mono Finset.subset_union_left)
    (fun v hv => ⟨x.property v hv,hl v hv⟩)
  have h2 := cosets_lb hb hd ht hs
  have h3 : 0 < 2^(bad (B ∪ T) x.val.val).card := by positivity
  omega
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S B T : Finset (Pr F)}

lemma full_kernel {G Y : Type} [CommGroup G] [CommGroup Y] [Finite Y] (f : G →* Y)
    (N P : Subgroup G) (hr : N ≤ P) (hs : sq G ≤ N) (hp : P ⊓ f.ker ≤ sq G)
    (hg : (sq G).index ≠ 0) (hb : N.index * Nat.card Y ≤ (sq G).index) :
    N = P := by
  have hn := ne_zero_of_dvd_ne_zero hg (index_dvd_of_le hs)
  have ho := ne_zero_of_dvd_ne_zero hn (index_dvd_of_le hr)
  have hy : 0 < Nat.card Y := Nat.card_pos
  have hf : f.ker.index ≠ 0 := by rw [index_ker];exact Nat.card_pos.ne'
  have : P.FiniteIndex := finiteIndex_iff.mpr ho
  have hk : (P ⊓ f.ker).index ≠ 0 := index_ne_zero_of_finite
  have ht := (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (index_dvd_of_le hp)).trans
    (index_inf_le (H := P) (K := f.ker))
  have hm : f.ker.index ≤ Nat.card Y := by
    rw [index_ker]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have he : N.index ≤ P.index := le_of_mul_le_mul_right
    (hb.trans (ht.trans (Nat.mul_le_mul_left _ hm))) hy
  have h := relIndex_mul_index hr
  have hle : N.relIndex P ≤ 1 := le_of_mul_le_mul_right
    (by rw [h,one_mul];exact he) (Nat.pos_of_ne_zero ho)
  have hn' : N.relIndex P ≠ 0 := left_ne_zero_of_mul (h.trans_ne hn)
  exact le_antisymm hr (relIndex_eq_one.mp (by omega))

def DyadicBound (S : Finset (Pr F)) : Prop :=
  ∃ (Y : Type) (_ : CommGroup Y) (_ : Finite Y) (f : sUnits F S →* Y),
    Nat.card Y ≤ 2^Module.finrank ℚ F ∧
    ∀ x ∈ f.ker, ∀ v : Pr F, v ∉ S → LocalShape v x.val.val

def parityMap (S A : Finset (Pr F)) : sUnits F S →* (A → Bit) where
  toFun x v := par v.val x.val
  map_one' := by ext v; simp
  map_mul' := by intro x y;ext v;simp

def signMap (S A : Finset (Pr F)) : sUnits F S →* (A → ℤˣ) where
  toFun x v := sgn v.val x.val
  map_one' := by ext v; simp
  map_mul' := by intro x y;ext v;simp

lemma detecting_kernel [IsTotallyComplex F] (hb : Covers B) (hd : Disjoint B T)
    (ht : FullSigns B T) (ho : OddSet (B ∪ T)) (h4 : DyadicBound (B ∪ T))
    (A : Finset (Pr F)) :
    ∃ (M : Type) (_ : CommGroup M) (_ : Finite M) (g : sUnits F (B ∪ T) →* M),
      Nat.card M ≤ 2 ^ ((B \ A).card + B.card + Module.finrank ℚ F) ∧
      (parityMap (B ∪ T) A).ker ⊓ g.ker ≤ sq (sUnits F (B ∪ T)) := by
  obtain ⟨Y,_,_,f,hf,hl⟩ := h4
  let S := B ∪ T
  let g := ((parityMap S (B \ A)).prod (signMap S B)).prod f
  refine ⟨((↥(B \ A) → Bit) × (↥B → ℤˣ)) × Y,inferInstance,inferInstance,g,?_,?_⟩
  · rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fun,bit_card,sign_card,
      Nat.card_eq_fintype_card (α := ↥(B \ A)), Nat.card_eq_fintype_card (α := ↥B),
      Fintype.card_coe,Fintype.card_coe,pow_add,pow_add]
    exact Nat.mul_le_mul_left _ hf
  · intro x hx
    obtain ⟨ha,hg⟩ := Subgroup.mem_inf.mp hx
    obtain ⟨h,hx'⟩ := Prod.mk.inj (show ((parityMap S (B \ A) x,signMap S B x),f x) =
      ((1,1),1) from hg)
    obtain ⟨hp,hq⟩ := Prod.mk.inj h
    refine force_square hb hd ht ho x (fun v hv => local_square v x.val ?_ ?_) (hl x hx')
    · by_cases e : v ∈ A
      · exact congrFun (show parityMap S A x = 1 from ha) ⟨v,e⟩
      exact congrFun hp ⟨v,Finset.mem_sdiff.mpr ⟨hv,e⟩⟩
    · exact congrFun hq ⟨v,hv⟩
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup QuadraticAlgebra
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S B T : Finset (Pr F)}

lemma shape_seven (a : F) (h : a^2=7) (v : Pr F) : LocalShape v (-1) := by
  refine ⟨a,-2,?_,?_,by linear_combination -h⟩
  · have ht : v.valuation F 7 ≤ 1 := by
      simpa only [map_ofNat] using v.valuation_le_one (K := F) 7
    rw [← h,map_pow] at ht
    exact le_of_not_gt (fun hh => ht.not_gt (one_lt_pow₀ hh (by decide)))
  · rw [Valuation.map_neg]
    simpa only [map_ofNat] using v.valuation_le_one (K := F) 2

def AuxSet (B T : Finset (Pr F)) : Prop :=
  Disjoint B T ∧ FullSigns B T ∧ OddSet (B ∪ T) ∧ (∀ v ∈ T, Splits v (-1)) ∧
  T.card = NumberField.Units.rank F + B.card

lemma aux_count [IsTotallyComplex F] (ht : AuxSet B T) (A : Finset (Pr F)) (ha : A ⊆ B)
    (n : ℕ) (hn : 2*n ≤ 2^A.card) :
    n * 2^((B \ A).card+B.card+Module.finrank ℚ F) ≤ (sq (sUnits F (B ∪ T))).index := by
  obtain ⟨hd,_,_,_,hc⟩ := ht
  rw [card_sunits,Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset ha,
    degree_count F]
  have he := Finset.card_le_card ha
  refine le_of_mul_le_mul_left ?_ (by decide : 0<2)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  rw [← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma auxiliary_norm [IsTotallyComplex F] (hb : Covers B) (ht : AuxSet B T)
    (h4 : DyadicBound (B ∪ T)) (a : F) (ha : a^2=7) : ∃ u v : F, u^2+v^2= -1 := by
  by_cases hn : ∃ u : F, u^2= -1
  · obtain ⟨u,hu⟩ := hn
    exact ⟨u,0,by simp [hu]⟩
  have : Fact (∀ r : F, r^2 ≠ -1+0*r) := ⟨fun r hr => hn ⟨r,by simpa using hr⟩⟩
  let S := B ∪ T
  let A := bad S (-1)
  let N := normU (-1 : F) S
  have hd (v : Pr F) : v.valuation F (-1) = 1 := by simp
  have hs := first_inequality (d := (-1 : F)) S ht.2.2.1 (hb.mono Finset.subset_union_left)
    (fun v _ => ⟨hd v,shape_seven a ha v⟩)
  have hA : A ⊆ B := by
    intro v hv
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp hv
    exact (Finset.mem_union.mp h).resolve_right (fun e => hv (ht.2.2.2.1 v e))
  obtain ⟨M,_,_,g,hg,hk⟩ := detecting_kernel hb ht.1 ht.2.1 ht.2.2.1 h4 A
  have hle : N.range ≤ (parityMap S A).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    funext v
    exact (test_range (d := (-1 : F)) v.val (-1) rfl
      (Finset.mem_filter.mp v.property).2 x hx).1 (par_one _ _ (hd _))
  have eq := full_kernel g _ _ hle (norms_contain_sq _ _) hk
    (by rw [card_sunits];positivity)
    ((Nat.mul_le_mul_left _ hg).trans (aux_count ht A hA N.range.index hs))
  let z : sUnits F S := ⟨-1,fun v _ => hd v⟩
  have hu : z ∈ N.range := eq.symm ▸ (show z ∈ (parityMap S A).ker from
    MonoidHom.mem_ker.mpr (funext fun v => par_one v.val z.val (hd _)))
  obtain ⟨x,hx⟩ := hu
  have hh : x.val.val.norm = -1 := congrArg (fun b : sUnits F S => b.val.val) hx
  refine ⟨x.val.val.re,x.val.val.im,?_⟩
  rw [norm_def] at hh
  linear_combination hh
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
abbrev modN (F : Type) [Field F] [NumberField F] (n : ℕ) := Ideal.span {(n : 𝓞 F)}
abbrev ModO (F : Type) [Field F] [NumberField F] (n : ℕ) := 𝓞 F ⧸ modN F n

lemma mod_card (n : ℕ) : Nat.card (ModO F n) = n ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank F]
  exact Ideal.absNorm_span_natCast n

instance finite_mod4 : Finite (ModO F 4) :=
  Nat.finite_of_card_ne_zero (by rw [mod_card];positivity)
instance finite_mod2 : Finite (ModO F 2) :=
  Nat.finite_of_card_ne_zero (by rw [mod_card];positivity)

lemma half_integer (x y : 𝓞 F) (hx : x^2-1=4*y) : (2 : 𝓞 F) ∣ x-1 := by
  let f := algebraMap (𝓞 F) F
  let a := (f x - 1)/2
  have he : a^2+a=f y := by
    apply_fun f at hx
    rw [map_sub,map_pow,map_one,map_mul,map_ofNat] at hx
    dsimp [a]
    linear_combination hx/4
  have hi : a ∈ f.range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one F
    intro v
    by_contra! h
    have ha : v.valuation F a < v.valuation F (a^2) := by
      rw [map_pow,pow_two]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans h) h
    have h' : v.valuation F (f y) ≤ 1 := v.valuation_le_one (K := F) y
    rw [← he,(v.valuation F).map_add_eq_of_lt_left ha] at h'
    exact h.not_ge (ha.le.trans h')
  obtain ⟨b,hb⟩ := hi
  refine ⟨b,IsFractionRing.injective (𝓞 F) F ?_⟩
  change f (x-1) = f (2*b)
  rw [map_sub,map_one,map_mul,map_ofNat,hb]
  dsimp [a]
  ring

lemma four_eq (x y : 𝓞 F) :
    Ideal.Quotient.mk (modN F 4) x = Ideal.Quotient.mk (modN F 4) y ↔
      (4 : 𝓞 F) ∣ x-y := by
  rw [Ideal.Quotient.eq,modN,Ideal.mem_span_singleton]
  norm_num

lemma four_kernel_bound :
    Nat.card (classes (ModO F 4)ˣ) ≤ 2^Module.finrank ℚ F := by
  let K := (powMonoidHom (α := (ModO F 4)ˣ) 2).ker
  let f := Ideal.Quotient.mk (modN F 4)
  let g := Ideal.Quotient.mk (modN F 2)
  have hx (x : K) : ∃ a : 𝓞 F, f (1+2*a)=x.val.val := by
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective x.val.val
    have hh : f (z^2)=f 1 := by
      rw [map_pow,map_one]
      rw [show f z = _ from hz]
      exact congrArg Units.val (show x.val^2=1 from x.property)
    obtain ⟨y,hy⟩ := (four_eq _ _).mp hh
    obtain ⟨a,ha⟩ := half_integer z y hy
    exact ⟨a,by rw [← ha,add_sub_cancel];exact hz⟩
  choose a ha using hx
  have hi : Function.Injective (fun x : K => g (a x)) := by
    intro x y e
    change Ideal.Quotient.mk (modN F 2) (a x) = Ideal.Quotient.mk (modN F 2) (a y) at e
    rw [Ideal.Quotient.eq,modN,Ideal.mem_span_singleton] at e
    norm_num at e
    obtain ⟨b,hb⟩ := e
    refine Subtype.ext (Units.ext ?_)
    rw [← ha,← ha]
    exact (four_eq _ _).mpr ⟨b,by linear_combination 2*hb⟩
  change (sq (ModO F 4)ˣ).index ≤ _
  rw [sq_finite,← mod_card]
  exact Nat.card_le_card_of_injective _ hi
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField
variable {F : Type} [Field F] [NumberField F] {S : Finset (Pr F)}

def denIdeal (x : F) : Ideal (𝓞 F) where
  carrier := {a | ∃ b : 𝓞 F, x*algebraMap (𝓞 F) F a = algebraMap (𝓞 F) F b}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,mul_add,hu,hv,map_add]⟩
  smul_mem' := by
    rintro a b ⟨c,hc⟩
    exact ⟨a*c,by rw [smul_eq_mul,map_mul,map_mul,← hc];ring⟩

def Presents (x : F) (a : 𝓞 F) : Prop :=
  ∃ b : 𝓞 F, x*algebraMap (𝓞 F) F (1+4*b) = algebraMap (𝓞 F) F a

lemma present (ho : OddSet S) (x : sUnits F S) : ∃ a, Presents x.val.val a := by
  let I := denIdeal x.val.val
  have ht : I ⊔ modN F 4 = ⊤ := by
    by_contra h
    obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal _ h
    have hm : (4 : 𝓞 F) ∈ P := (sup_le_iff.mp hIP).2 (by
      unfold modN; norm_num)
    have h2 : (2 : 𝓞 F) ∈ P := hP.isPrime.mem_of_pow_mem 2 (by norm_num;exact hm)
    have hp : P ≠ ⊥ := by intro e; rw [e,Ideal.mem_bot] at h2;exact two_ne_zero h2
    let v : Pr F := ⟨P,hP.isPrime,hp⟩
    have hv : v ∉ S := fun e => ho v e h2
    obtain ⟨n,d,he⟩ := v.exists_primeCompl_mul_eq_of_integer _ (x.property v hv).le
    exact d.property ((sup_le_iff.mp hIP).1 (show d.val ∈ I from ⟨n,he⟩))
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (show (1 : 𝓞 F) ∈ I ⊔ modN F 4 by rw [ht];trivial)
  obtain ⟨c,hc⟩ := ha
  rw [modN,Ideal.mem_span_singleton] at hb
  norm_num at hb
  obtain ⟨z,rfl⟩ := hb
  exact ⟨c,-z,by rw [show 1+4*(-z) = a by linear_combination -he];exact hc⟩

lemma Presents.unique {x : F} {a b : 𝓞 F} (h : Presents x a) (g : Presents x b) :
    Ideal.Quotient.mk (modN F 4) a = Ideal.Quotient.mk (modN F 4) b := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  have he : a*(1+4*v)=b*(1+4*u) := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [map_mul,map_mul,← hu,← hv]
    ring
  exact (four_eq _ _).mpr ⟨b*u-a*v,by linear_combination he⟩

omit [NumberField F] in
lemma Presents.mul {x y : F} {a b : 𝓞 F} (h : Presents x a) (g : Presents y b) :
    Presents (x*y) (a*b) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  refine ⟨u+v+4*u*v,?_⟩
  rw [show 1+4*(u+v+4*u*v)=(1+4*u)*(1+4*v) by ring,map_mul,map_mul,← hu,← hv]
  ring

def modFourMap (ho : OddSet S) : sUnits F S →* (ModO F 4)ˣ :=
  let f : sUnits F S →* ModO F 4 := {
    toFun := fun x => Ideal.Quotient.mk (modN F 4) (present ho x).choose
    map_one' := by
      rw [← map_one (Ideal.Quotient.mk (modN F 4))]
      exact (present ho 1).choose_spec.unique ⟨0, by simp⟩
    map_mul' := by
      intro x y
      rw [← map_mul]
      exact (present ho (x*y)).choose_spec.unique ((present ho x).choose_spec.mul (present ho y).choose_spec) }
  f.toHomUnits
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField
variable {F : Type} [Field F] [NumberField F] {S : Finset (Pr F)}

lemma shape_of_congruence (ho : OddSet S) (x : sUnits F S)
    (h : modFourMap ho x ∈ sq (ModO F 4)ˣ) (v : Pr F) (hv : v ∉ S) :
    LocalShape v x.val.val := by
  obtain ⟨u,hu⟩ := (mem_sq _).mp h
  let f := algebraMap (𝓞 F) F
  let a := (present ho x).choose
  obtain ⟨b,hb⟩ := (present ho x).choose_spec
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective u.val
  have he : Ideal.Quotient.mk (modN F 4) a = Ideal.Quotient.mk (modN F 4) (z^2) := by
    rw [map_pow,hz,← Units.val_pow_eq_pow_val,hu];rfl
  obtain ⟨c,hc⟩ := (four_eq _ _).mp he
  refine ⟨f z, f c - x.val.val*f b, v.valuation_le_one (K := F) z,?_,?_⟩
  · apply ((v.valuation F).map_sub _ _).trans
    rw [map_mul,x.property v hv,one_mul]
    exact max_le (v.valuation_le_one (K := F) c) (v.valuation_le_one (K := F) b)
  apply_fun f at hc
  change x.val.val * f (1+4*b) = f a at hb
  rw [map_sub,map_pow,map_mul,map_ofNat] at hc
  rw [map_add,map_one,map_mul,map_ofNat] at hb
  linear_combination hb+hc

theorem dyadic_bound (ho : OddSet S) : DyadicBound S := by
  let g := (QuotientGroup.mk' (sq (ModO F 4)ˣ)).comp (modFourMap ho)
  refine ⟨classes (ModO F 4)ˣ,inferInstance,inferInstance,g,four_kernel_bound,?_⟩
  intro x hx
  exact shape_of_congruence ho x ((QuotientGroup.eq_one_iff _).mp hx)

lemma sum_sq_of_aux [IsTotallyComplex F] (hb : Covers S) (a : F) (ha : a^2=7)
    (ht : ∃ T, AuxSet S T) : ∃ u v : F, u^2+v^2= -1 := by
  obtain ⟨T,hT⟩ := ht
  exact auxiliary_norm hb hT (dyadic_bound hT.2.2.1) a ha
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {B T : Finset (Pr F)}

lemma index_signs (h : FullSigns B T) : (signMap B T).ker.index = 2^T.card := by
  have hs : Function.Surjective (signMap B T) := by
    intro f
    obtain ⟨x,hx⟩ := h (fun v => if hv : v ∈ T then f ⟨v,hv⟩ else 1)
    exact ⟨x,funext fun v => (hx v.val v.property).trans (dif_pos v.property)⟩
  rw [index_ker,MonoidHom.range_eq_top.mpr hs]
  rw [Nat.card_congr (Subgroup.topEquiv).toEquiv,Nat.card_fun,sign_card,
    Nat.card_eq_fintype_card,Fintype.card_coe]

lemma class_small {G : Type} [CommGroup G] (H : Subgroup G) (z : G)
    (h : ∀ x ∈ H, x ∈ sq G ∨ x/z ∈ sq G) :
    (sq G).relIndex H ≤ 2 := by
  let f := QuotientGroup.mk' (sq G)
  have hk : sq G = f.ker := (QuotientGroup.ker_mk' _).symm
  rw [hk,relIndex_ker]
  let T : Finset (classes G) := {1,f z}
  have hl : (↑(H.map f) : Set (classes G)) ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    rcases h x hx with ha|ha
    · rw [hk] at ha
      simp [T,MonoidHom.mem_ker.mp ha]
    rw [hk,MonoidHom.mem_ker,map_div,div_eq_one] at ha
    simp [T,ha]
  calc
    _ ≤ Nat.card T := Nat.card_le_card_of_injective (Set.inclusion hl) (Set.inclusion_injective hl)
    _ ≤ 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_coe];exact Finset.card_le_two

lemma square_unit {x : sUnits F B} (h : ∃ r : F, r^2=x.val.val) :
    x ∈ sq (sUnits F B) := by
  obtain ⟨r,hr⟩ := h
  have hn : r ≠ 0 := by intro e;exact x.val.ne_zero (by rw [← hr,e];simp)
  let y := Units.mk0 r hn
  have he : y^2 = x.val := Units.ext hr
  exact ⟨⟨y,sunit_square y (he.symm ▸ x.property)⟩,Subtype.ext he⟩

lemma next_class (h : FullSigns B T) (hc : T.card < NumberField.Units.rank F + B.card) :
    ∃ x : sUnits F B, signMap B T x=1 ∧
      (¬ ∃ r : F, r^2=x.val.val) ∧ (¬ ∃ r : F, r^2= -x.val.val) := by
  by_contra! e
  let z : sUnits F B := ⟨-1,fun v _ => by simp⟩
  let H := (signMap B T).ker
  have h1 : (sq (sUnits F B)).relIndex H ≤ 2 := by
    apply class_small H z
    intro x hx
    by_cases ha : ∃ r : F, r^2=x.val.val
    · exact .inl (square_unit ha)
    right
    apply square_unit
    have he : (x/z).val.val = -x.val.val := by
      rw [Subgroup.coe_div,Units.val_div_eq_div_val]
      change x.val.val / (-1) = _
      rw [div_neg,div_one]
    rw [he]
    exact e x hx (not_exists.mp ha)
  have h2 : sq (sUnits F B) ≤ H := by
    rintro _ ⟨a,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change signMap B T (a^2)=1
    rw [map_pow]
    exact funext fun v => sign_sq _
  have he := relIndex_mul_index h2
  rw [card_sunits] at he
  have hi : H.index = 2^T.card := index_signs h
  rw [hi] at he
  have ht := (Nat.mul_le_mul_right (2^T.card) h1)
  rw [he,← pow_succ'] at ht
  exact ht.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Subgroup
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {B T : Finset (Pr F)}

def DetectPrimes (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ x : F, (¬ ∃ r : F, r^2=x) → (¬ ∃ r : F, r^2= -x) → ∀ S : Finset (Pr F),
    ∃ v : Pr F, v ∉ S ∧ (2 : 𝓞 F) ∉ v.asIdeal ∧ Splits v (-1) ∧ ¬ Splits v x

lemma full_insert (h : FullSigns B T) (v : Pr F)
    (x : sUnits F B) (hx : signMap B T x=1) (hv : sgn v x.val ≠ 1) :
    FullSigns B (insert v T) := by
  intro f
  obtain ⟨y,hy⟩ := h f
  by_cases he : sgn v y.val = f v
  · refine ⟨y,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact he
    exact hy _ hw
  have ha : sgn v x.val = -1 := (Int.units_eq_one_or _).resolve_left hv
  have hb : sgn v x.val * sgn v y.val = f v := by
    rw [ha]
    rcases Int.units_eq_one_or (sgn v y.val) with e|e <;>
      rcases Int.units_eq_one_or (f v) with g|g <;> simp_all
  refine ⟨x*y,?_⟩
  intro w hw
  rw [Subgroup.coe_mul,map_mul]
  rcases Finset.mem_insert.mp hw with rfl|hw
  · exact hb
  have hh : sgn w x.val=1 := congrFun hx ⟨w,hw⟩
  rw [hh,one_mul,hy _ hw]

lemma find_aux (hp : DetectPrimes F) (ho : OddSet B)
    (k : ℕ) (hk : k ≤ NumberField.Units.rank F+B.card) :
    ∃ T, Disjoint B T ∧ FullSigns B T ∧ OddSet (B ∪ T) ∧
      (∀ v ∈ T, Splits v (-1)) ∧ T.card=k := by
  induction k with
  | zero =>
    exact ⟨∅,by simp,fun _ => ⟨1,by simp⟩,by simpa using ho,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨T,hd,ht,hodd,hs,hc⟩ := ih (by omega)
    obtain ⟨x,hx,h1,h2⟩ := next_class ht (by omega)
    obtain ⟨v,hv,hv2,hvs,hvx⟩ := hp _ h1 h2 (B ∪ T)
    simp only [Finset.mem_union,not_or] at hv
    have hh : sgn v x.val ≠ 1 := fun e =>
      hvx (local_square v _ (par_one _ _ (x.property v hv.1)) e)
    refine ⟨insert v T,by simp [hd,hv.1],full_insert ht v x hx hh,?_,?_,by simp [hc,hv.2]⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with h|h
      · exact ho w h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hv2
      exact hodd w (Finset.mem_union_right _ h)
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact hvs
    exact hs _ h

theorem sum_sq_of_primes [IsTotallyComplex F] (hp : DetectPrimes F)
    (a : F) (ha : a^2=7) : ∃ u v : F, u^2+v^2= -1 := by
  obtain ⟨B,ho,hb⟩ := choose_cover F
  exact sum_sq_of_aux hb a ha (find_aux hp ho _ le_rfl)
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain
open scoped Classical
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma norm_of_pair (hd : Module.finrank F L = 2) (v : Pr F) (w z : Pr L)
    (hw : below F w=v) (hz : below F z=v) (hne : w ≠ z) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal := by
  have hw' := (above_iff _ _).mp hw
  have hz' := (above_iff _ _).mp hz
  let T := v.asIdeal.primesOver (𝓞 L)
  let p : T := ⟨w.asIdeal,w.isPrime,hw'⟩
  let q : T := ⟨z.asIdeal,z.isPrime,hz'⟩
  have hpq : p ≠ q := fun h => hne (HeightOneSpectrum.ext (congrArg Subtype.val h))
  let f (r : T) := r.val.ramificationIdx (𝓞 F) * r.val.inertiaDeg (𝓞 F)
  have hf : ∑ r, f r = 2 := by
    rw [← hd,IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
    exact v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L)
  have h : f p + f q ≤ 2 := by
    rw [← hf,← Finset.sum_pair (f := f) hpq]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hq : 0 < f q := Nat.mul_pos (Ideal.ramificationIdx_pos z.asIdeal _)
    (Ideal.inertiaDeg_pos z.asIdeal _)
  have hp : w.asIdeal.inertiaDeg (𝓞 F) ≤ f p := Nat.le_mul_of_pos_left _
    (Ideal.ramificationIdx_pos w.asIdeal _)
  have hwf : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    have := w.asIdeal.inertiaDeg_pos (𝓞 F)
    omega
  rw [← v.asIdeal.absNorm_pow_inertiaDeg w.asIdeal,hwf,pow_one]

def TwoLifts (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : Pr F) : Prop :=
  ∃ w z : Pr L, below F w = v ∧ below F z = v ∧ w ≠ z ∧
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ∧
    Ideal.absNorm z.asIdeal = Ideal.absNorm v.asIdeal

lemma two_lifts_of_split {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)] (v : Pr F)
    (ho : (2 : 𝓞 F) ∉ v.asIdeal) (hs : Splits v d) : TwoLifts F (Quad d) v := by
  obtain ⟨w,rfl⟩ := exists_above (Quad d) v
  have ht := turn_below (conjugation d) w
  have he := two_above w (odd_val _ ho) hs
  exact ⟨_,w,ht,rfl,he,norm_of_pair (QuadraticAlgebra.finrank_eq_two d 0) _ _ _ ht rfl he,
    norm_of_pair (QuadraticAlgebra.finrank_eq_two d 0) _ _ _ rfl ht he.symm⟩
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
abbrev IntIdeal (F : Type) [Field F] [NumberField F] := (Ideal (𝓞 F))⁰
abbrev Good (S : Finset (Pr F)) := {I : IntIdeal F // ∀ v ∈ S, ¬ v.asIdeal ∣ I.val}
abbrev normI (I : IntIdeal F) := Ideal.absNorm I.val
abbrev LargePrime (S : Finset (Pr F)) := {v : Pr F // v ∉ S}

lemma normI_pos (I : IntIdeal F) : 0 < normI I := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr I.property

lemma factors_good {S : Finset (Pr F)} (I : Good S) :
    ∃ m : Multiset (LargePrime S), (m.map (fun v => v.val.asIdeal)).prod = I.val.val := by
  let s := normalizedFactors I.val.val
  have h (p : Ideal (𝓞 F)) (hp : p ∈ s) : ∃ v : LargePrime S, v.val.asIdeal=p := by
    have hpp := prime_of_normalized_factor _ hp
    let v : Pr F := ⟨p,Ideal.isPrime_of_prime hpp,hpp.ne_zero⟩
    have hv : v ∉ S := fun e => I.property v e (dvd_of_mem_normalizedFactors hp)
    exact ⟨⟨v,hv⟩,rfl⟩
  choose f hf using h
  let g (p : {p // p ∈ s}) := f p.val p.property
  refine ⟨s.attach.map g,?_⟩
  rw [Multiset.map_map]
  have he : s.attach.map ((fun v : LargePrime S => v.val.asIdeal) ∘ g) = s.attach.map Subtype.val :=
    Multiset.map_congr rfl (fun p _ => hf p.val p.property)
  rw [he, Multiset.attach_map_val]
  exact associated_iff_eq.mp (prod_normalizedFactors (nonZeroDivisors.coe_ne_zero I.val))

def lifted {S : Finset (Pr F)} (j : LargePrime S → Pr L) (I : Good S) : Ideal (𝓞 L) :=
  (((factors_good I).choose).map (fun v => (j v).asIdeal)).prod

lemma lifted_factors {S : Finset (Pr F)} (j : LargePrime S → Pr L) (I : Good S) :
    normalizedFactors (lifted j I) =
    ((factors_good I).choose).map (fun v => (j v).asIdeal) := by
  apply normalizedFactors_prod_of_prime
  intro p hp
  obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hp
  exact (j v).prime

lemma lifted_norm {S : Finset (Pr F)} (j : LargePrime S → Pr L)
    (h : ∀ v, Ideal.absNorm (j v).asIdeal = Ideal.absNorm v.val.asIdeal) (I : Good S) :
    Ideal.absNorm (lifted j I) = normI I.val := by
  unfold lifted normI
  conv_rhs => rw [← (factors_good I).choose_spec]
  rw [map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun v _ => h v)

lemma lifted_ne {S : Finset (Pr F)} (j : LargePrime S → Pr L) (I : Good S) :
    lifted j I ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨v,_,e⟩ := Multiset.mem_map.mp h
  exact (j v).ne_bot e

lemma recover {S : Finset (Pr F)} (j k : LargePrime S → Pr L)
    (hj : Function.Injective j) (hk : ∀ v w, j v ≠ k w) :
    ∃ f : Ideal (𝓞 L) → Ideal (𝓞 F), ∀ I J : Good S, f (lifted j I * lifted k J) = I.val.val := by
  let g (p : Ideal (𝓞 L)) :=
    if h : ∃ v, (j v).asIdeal=p then h.choose.val.asIdeal else (1 : Ideal (𝓞 F))
  have hg (v) : g (j v).asIdeal = v.val.asIdeal := by
    unfold g
    split
    · rename_i h
      rw [hj (HeightOneSpectrum.ext h.choose_spec)]
    · exact False.elim (by rename_i h;exact h ⟨v,rfl⟩)
  have hg' (v) : g (k v).asIdeal = 1 := by
    unfold g
    exact dif_neg (fun ⟨w,e⟩ => hk w v (HeightOneSpectrum.ext e))
  refine ⟨fun p => ((normalizedFactors p).map g).prod,?_⟩
  intro I J
  dsimp only
  rw [normalizedFactors_mul (lifted_ne _ _) (lifted_ne _ _),lifted_factors,lifted_factors,
    Multiset.map_add,Multiset.prod_add,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,hg,hg',Multiset.prod_map_one,mul_one]
  exact (factors_good I).choose_spec

theorem inject_ideals [Algebra F L] (S : Finset (Pr F))
    (h : ∀ v : Pr F, v ∉ S → TwoLifts F L v) :
    ∃ f : Good S × Good S → IntIdeal L, Function.Injective f ∧
      ∀ a, normI (f a) = normI a.1.val * normI a.2.val := by
  choose j k hj hk hn nj nk using fun v : LargePrime S => h v.val v.property
  have ji : Function.Injective j := fun v w e => Subtype.ext
    ((hj v).symm.trans ((congrArg (below F) e).trans (hj w)))
  have ki : Function.Injective k := fun v w e => Subtype.ext
    ((hk v).symm.trans ((congrArg (below F) e).trans (hk w)))
  have hne (v w) : j v ≠ k w := by
    intro e
    have he : v=w := Subtype.ext ((hj v).symm.trans ((congrArg (below F) e).trans (hk w)))
    subst w
    exact hn v e
  obtain ⟨p,hp⟩ := recover j k ji hne
  obtain ⟨q,hq⟩ := recover k j ki (fun v w => (hne w v).symm)
  refine ⟨fun a => ⟨lifted j a.1 * lifted k a.2,
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (lifted_ne _ _) (lifted_ne _ _))⟩,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    have he : lifted j a * lifted k b = lifted j c * lifted k d := congrArg Subtype.val e
    have he' : lifted k b * lifted j a = lifted k d * lifted j c := by rw [mul_comm,he,mul_comm]
    exact Prod.ext (Subtype.ext (Subtype.ext ((hp a b).symm.trans ((congrArg p he).trans (hp c d)))))
      (Subtype.ext (Subtype.ext ((hq b a).symm.trans ((congrArg q he').trans (hq d c)))))
  intro a
  exact (map_mul Ideal.absNorm _ _).trans (congrArg₂ (· * ·) (lifted_norm j nj _) (lifted_norm k nk _))
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Filter Topology
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

lemma finite_cut (F : Type) [Field F] [NumberField F] (x : ℝ) :
    {I : IntIdeal F | (normI I : ℝ) ≤ x}.Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le₀ ⌈x⌉₊).subset ?_
  intro I h
  exact Nat.cast_le.mp ((show (normI I : ℝ) ≤ x from h).trans (Nat.le_ceil x))

def cut (F : Type) [Field F] [NumberField F] (x : ℝ) := (finite_cut F x).toFinset
def boxI (S : Finset (Pr F)) (x : ℝ) : Finset (Good S) :=
  ((finite_cut F x).preimage (f := fun i : Good S => i.val) Subtype.val_injective.injOn).toFinset

lemma mem_box (S : Finset (Pr F)) (a : Good S) (x : ℝ) :
    a ∈ boxI S x ↔ (normI a.val : ℝ) ≤ x := Set.Finite.mem_toFinset _

lemma mem_cut (x : ℝ) (a : IntIdeal F) : a ∈ cut F x ↔ (normI a : ℝ) ≤ x :=
  Set.Finite.mem_toFinset _

lemma box_empty (x : ℝ) : (boxI (∅ : Finset (Pr F)) x).card = (cut F x).card := by
  apply Finset.card_bij (fun a _ => a.val)
  · exact fun a h => (mem_cut _ _).mpr ((mem_box _ _ _).mp h)
  · exact fun _ _ _ _ h => Subtype.ext h
  intro b hb
  exact ⟨⟨b,by simp⟩,(mem_box _ _ _).mpr ((mem_cut _ _).mp hb),rfl⟩

lemma prime_mul (v : Pr F) {S : Finset (Pr F)} (hv : v ∉ S) (a : Good S) :
    ∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal*a.val.val := by
  intro w hw h
  have h' := (w.prime.dvd_or_dvd h).resolve_right (a.property w hw)
  have he := v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp h')
  exact hv ((IsDedekindDomain.HeightOneSpectrum.ext he).symm ▸ hw)

lemma filter_mul (S : Finset (Pr F)) (v : Pr F) (hv : v ∉ S) (x : ℝ) :
    (boxI S (x / Ideal.absNorm v.asIdeal)).card =
      ((boxI S x).filter fun a => v.asIdeal ∣ a.val.val).card := by
  let f (a : Good S) : Good S := ⟨⟨v.asIdeal*a.val.val,mem_nonZeroDivisors_of_ne_zero
    (mul_ne_zero v.ne_bot (nonZeroDivisors.coe_ne_zero a.val))⟩,prime_mul v hv a⟩
  have hp : (0 : ℝ) < Ideal.absNorm v.asIdeal := Nat.cast_pos.mpr
    (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero v.ne_bot))
  have hf (a : Good S) : a ∈ boxI S (x / Ideal.absNorm v.asIdeal) ↔ f a ∈ boxI S x := by
    rw [mem_box,mem_box,le_div_iff₀ hp, mul_comm]
    change _ ↔ (Ideal.absNorm (v.asIdeal*a.val.val) : ℝ) ≤ _
    rw [map_mul,Nat.cast_mul]
  apply Finset.card_bij (fun a _ => f a)
  · exact fun a h => Finset.mem_filter.mpr ⟨(hf a).mp h,dvd_mul_right _ _⟩
  · exact fun a _ b _ h => Subtype.ext (Subtype.ext (mul_left_cancel₀ v.ne_bot
      (congrArg (fun x : Good S => x.val.val) h)))
  intro b hb
  obtain ⟨h,⟨c,hc⟩⟩ := Finset.mem_filter.mp hb
  have hn : c ≠ 0 := right_ne_zero_of_mul (hc.symm.trans_ne (nonZeroDivisors.coe_ne_zero b.val))
  have hd (w : Pr F) (hw : w ∈ S) : ¬ w.asIdeal ∣ c := fun e => b.property w hw
    (hc.symm ▸ dvd_mul_of_dvd_right e v.asIdeal)
  let a : Good S := ⟨⟨c,mem_nonZeroDivisors_of_ne_zero hn⟩,hd⟩
  have he : f a=b := Subtype.ext (Subtype.ext hc.symm)
  exact ⟨a,(hf a).mpr (he.symm ▸ h),he⟩

lemma filter_not (S : Finset (Pr F)) (v : Pr F) (x : ℝ) :
    (boxI (insert v S) x).card =
      ((boxI S x).filter fun a => ¬ v.asIdeal ∣ a.val.val).card := by
  let f (a : Good (insert v S)) : Good S :=
    ⟨a.val,fun w hw => a.property w (Finset.mem_insert_of_mem hw)⟩
  apply Finset.card_bij (fun a _ => f a)
  · exact fun a h => Finset.mem_filter.mpr ⟨(mem_box _ _ _).mpr ((mem_box (insert v S) a x).mp h),
      a.property v (Finset.mem_insert_self _ _)⟩
  · exact fun _ _ _ _ e => Subtype.ext (congrArg (fun z : Good S => z.val) e)
  intro b hb
  obtain ⟨h,hb⟩ := Finset.mem_filter.mp hb
  have ha (w : Pr F) (hw : w ∈ insert v S) : ¬ w.asIdeal ∣ b.val.val := by
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hb
    exact b.property _ hw
  exact ⟨⟨b.val,ha⟩,(mem_box _ _ _).mpr ((mem_box S b x).mp h),rfl⟩
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Filter Topology
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

lemma cut_growth (F : Type) [Field F] [NumberField F] :
    Tendsto (fun x : ℝ => ((cut F x).card : ℝ)/x) atTop (𝓝 (dedekindZeta_residue F)) := by
  refine (NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).congr ?_
  intro x
  change (Nat.card (↥{I : IntIdeal F | (normI I : ℝ) ≤ x}) : ℝ) / x = _
  rw [Nat.card_coe_set_eq,← Set.ncard_coe_finset (cut F x)]
  simp [cut]

lemma scaled_count (f : ℝ → ℝ) (c : ℝ) (h : Tendsto (fun x => f x/x) atTop (𝓝 c))
    (a : ℝ) (ha : 0<a) : Tendsto (fun x => f (x/a)/x) atTop (𝓝 (c/a)) := by
  refine ((h.comp (tendsto_id.atTop_div_const ha)).div_const a).congr ?_
  intro x
  change f (x/a)/(x/a)/a = _
  rw [div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ ha.ne']

theorem good_growth (S : Finset (Pr F)) : ∃ c : ℝ, 0<c ∧
    Tendsto (fun x => ((boxI S x).card : ℝ)/x) atTop (𝓝 c) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_,dedekindZeta_residue_pos F,(cut_growth F).congr fun x => by rw [box_empty]⟩
  | @insert v S hv ih =>
    obtain ⟨c,hc,h⟩ := ih
    have hp : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    refine ⟨c - c / Ideal.absNorm v.asIdeal, sub_pos.mpr (div_lt_self hc hp),?_⟩
    refine (h.sub (scaled_count _ c h _ (zero_lt_one.trans hp))).congr ?_
    intro x
    rw [← sub_div,filter_mul S v hv,filter_not S v]
    have he := Finset.card_filter_add_card_filter_not (s := boxI S x) (fun a => v.asIdeal ∣ a.val.val)
    rw [← he,Nat.cast_add,add_sub_cancel_left]
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField Filter Topology
open scoped Classical
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
variable {S : Finset (Pr F)}

lemma normI_pos_real (a : IntIdeal F) : (0 : ℝ) < normI a :=
  Nat.cast_pos.mpr (normI_pos a)

lemma box_lower (f : Good S × Good S → IntIdeal L) (hi : Function.Injective f)
    (hn : ∀ a, normI (f a) = normI a.1.val * normI a.2.val) (T : Finset (Good S)) (x : ℝ) :
    (∑ a ∈ T, ((boxI S (x / normI a.val)).card : ℝ)) ≤ ((cut L x).card : ℝ) := by
  let Q (a : Good S) := boxI S (x / normI a.val)
  let g (a : Σ _ : Good S, Good S) := f (a.1,a.2)
  have hg : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b)=(c,d) from hi e)
    rfl
  have h : (T.sigma Q).card ≤ (cut L x).card := by
    apply Finset.card_le_card_of_injOn g _ hg.injOn
    intro y hy
    have ht := (mem_box _ _ _).mp (Finset.mem_sigma.mp hy).2
    apply (mem_cut _ _).mpr
    rw [div_eq_mul_inv] at ht
    dsimp only [g]
    rw [hn,Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ (normI_pos_real _)).mp ht
  rw [Finset.card_sigma] at h
  exact_mod_cast h

lemma bounded_harmonic (f : Good S × Good S → IntIdeal L) (hi : Function.Injective f)
    (hn : ∀ a, normI (f a) = normI a.1.val * normI a.2.val) {c : ℝ}
    (h : Tendsto (fun x => ((boxI S x).card : ℝ)/x) atTop (𝓝 c))
    (T : Finset (Good S)) :
    ∑ a ∈ T, c / (normI a.val : ℝ) ≤ dedekindZeta_residue L := by
  have ht := tendsto_finsetSum T (fun a _ => scaled_count _ c h _ (normI_pos_real a.val))
  apply le_of_tendsto_of_tendsto ht (cut_growth L)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (box_lower f hi hn T x) hx.le

lemma improve {c C : ℝ} (hc : 0<c)
    (h : Tendsto (fun x => ((boxI S x).card : ℝ)/x) atTop (𝓝 c))
    (hb : ∀ T : Finset (Good S), ∑ a ∈ T, c / (normI a.val : ℝ) ≤ C)
    (T : Finset (Good S)) :
    ∑ a ∈ T, c / (normI a.val : ℝ) ≤ C - c*c := by
  rw [le_sub_iff_add_le]
  have h0 : Tendsto (fun x : ℝ => (T.card : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hg := (h.sub h0).const_mul c
  rw [sub_zero] at hg
  apply le_of_tendsto (hg.const_add _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  let U := boxI S x \ T
  have hdis : Disjoint T U := Finset.disjoint_sdiff
  have h1 : ((boxI S x).card : ℝ) - T.card ≤ U.card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (Finset.card_le_card (show boxI S x ⊆ U ∪ T from by
      intro a ha
      by_cases h' : a ∈ T
      · exact Finset.mem_union_right _ h'
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h'⟩))).trans
        (Finset.card_union_le U T)
  have h2 : c * (((boxI S x).card : ℝ)/x - T.card/x) ≤ ∑ a ∈ U, c / (normI a.val : ℝ) := by
    calc
      _ ≤ c * ((U.card : ℝ) / x) := by rw [← sub_div];gcongr
      _ = ∑ _a ∈ U, c / x := by simp;ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        exact div_le_div_of_nonneg_left hc.le (normI_pos_real _) ((mem_box _ _ _).mp (Finset.mem_sdiff.mp ha).1)
  have h3 := hb (T ∪ U)
  rw [Finset.sum_union hdis] at h3
  exact (add_le_add le_rfl h2).trans h3

lemma no_double_growth (f : Good S × Good S → IntIdeal L) (hi : Function.Injective f)
    (hn : ∀ a, normI (f a) = normI a.1.val * normI a.2.val) : False := by
  obtain ⟨c,hc,h⟩ := good_growth S
  let C := dedekindZeta_residue L
  have hb (k : ℕ) (T : Finset (Good S)) :
      ∑ a ∈ T, c / (normI a.val : ℝ) ≤ C - k*(c*c) := by
    induction k generalizing T with
    | zero => simpa [C] using bounded_harmonic f hi hn h T
    | succ k ih =>
      exact (improve hc h ih T).trans_eq (by push_cast;ring)
  obtain ⟨k,hk⟩ := exists_nat_gt (C/(c*c))
  have he := hb k ∅
  rw [div_lt_iff₀ (by positivity : 0<c*c)] at hk
  rw [Finset.sum_empty] at he
  exact (sub_neg.mpr hk).not_ge he

theorem missing_lifts [Algebra F L] (S : Finset (Pr F)) :
    ∃ v : Pr F, v ∉ S ∧ ¬ TwoLifts F L v := by
  by_contra! h
  obtain ⟨f,hi,hn⟩ := inject_ideals S h
  exact no_double_growth f hi hn
end UnitNorm
end

noncomputable section
namespace UnitNorm
open NumberField IsDedekindDomain QuadraticAlgebra
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
lemma sqrt_unit (x : F) (h : ¬ ∃ r : F, r^2=x) :
    Fact (∀ r : F, r^2 ≠ x+0*r) := ⟨fun r e => h ⟨r,by simpa using e⟩⟩

lemma no_root_up [Fact (∀ r : F, r^2 ≠ -1+0*r)] (x : F)
    (h : ¬ ∃ r : F, r^2=x) (h' : ¬ ∃ r : F, r^2= -x) :
    ¬ ∃ r : Quad (-1 : F), r^2=algebraMap F _ x := by
  rintro ⟨⟨a,b⟩,hr⟩
  rw [pow_two] at hr
  have hre := congrArg QuadraticAlgebra.re hr
  have him := congrArg QuadraticAlgebra.im hr
  simp at hre him
  have he : 2*(a*b)=0 := by linear_combination him
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left two_ne_zero) with e|e
  · subst a
    exact h' ⟨b,by linear_combination -hre⟩
  · subst b
    exact h ⟨a,by linear_combination hre⟩

lemma sign_cases (v : Pr F) (x : Fˣ) (hu : v.valuation F x.val=1) (hs : ¬ Splits v (-1)) :
    Splits v x.val ∨ Splits v (-x.val) := by
  have ha : sgn v (-1) ≠ 1 :=
    fun h => hs (local_square v (-1) (par_one v _ (by simp)) h)
  by_cases h : sgn v x = 1
  · exact .inl (local_square v x (par_one v _ hu) h)
  right
  apply local_square v (-x)
  · apply par_one
    rw [Units.val_neg,Valuation.map_neg]; exact hu
  rw [← neg_one_mul x,map_mul,(Int.units_eq_one_or _).resolve_left ha,
    (Int.units_eq_one_or _).resolve_left h]
  simp

lemma ascend_split [Fact (∀ r : F, r^2 ≠ -1+0*r)] (w : Pr (Quad (-1 : F))) (x : F)
    (h : Splits (below F w) x ∨ Splits (below F w) (-x)) :
    Splits w (algebraMap F (Quad (-1 : F)) x) := by
  let f := algebraMap F (Quad (-1 : F))
  rcases h with ⟨y,hy⟩|⟨y,hy⟩
  · refine ⟨f y,?_⟩
    have e := (lift_small w _).mpr hy
    rw [map_sub,map_div₀,map_pow,map_one] at e
    exact e
  · have hi : (omega : Quad (-1 : F))^2= -1 := by
      rw [pow_two,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero,map_neg,map_one]
    refine ⟨omega * f y,?_⟩
    have e := (lift_small w _).mpr hy
    rw [map_sub,map_div₀,map_pow,map_one,map_neg] at e
    rw [mul_pow,hi,neg_one_mul,div_neg]
    rwa [neg_div] at e

lemma two_finite (F : Type) [Field F] [NumberField F] :
    {v : Pr F | (2 : 𝓞 F) ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (show Ideal.span {(2 : 𝓞 F)} ≠ 0 by simp)).subset
    (fun v h => Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))

theorem detect [Fact (∀ r : F, r^2 ≠ -1+0*r)] : DetectPrimes F := by
  intro x h h' S
  have h0 : x ≠ 0 := fun e => h ⟨0,by simp [e]⟩
  let u := Units.mk0 x h0
  let E := Quad (-1 : F)
  let a := algebraMap F E x
  have : Fact (∀ r : E, r^2 ≠ a+0*r) := sqrt_unit _ (no_root_up x h h')
  let U := S ∪ (two_finite F).toFinset ∪ (support_finite u).toFinset
  obtain ⟨w,hw,hn⟩ := missing_lifts (L := Quad a) (above E U)
  rw [above_mem] at hw
  let v := below F w
  change v ∉ U at hw
  simp only [U,Finset.mem_union,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_or,not_not] at hw
  have hv : v.valuation F x = 1 := (ord_unit _ u).mp hw.2
  have h2 : (2 : 𝓞 E) ∉ w.asIdeal := by
    have he := (val_lift w _).mpr (odd_val v hw.1.2)
    apply (w.valuation_eq_one_iff_notMem (K := E)).mp
    simpa only [map_ofNat] using he
  have ha : ¬ (Splits v x ∨ Splits v (-x)) :=
    fun hsp => hn (two_lifts_of_split w h2 (ascend_split w x hsp))
  exact ⟨v,hw.1.1,hw.1.2,Classical.byContradiction (fun e => ha (sign_cases v u hv e)),fun e => ha (.inl e)⟩

/-- In a totally complex number field containing a square root of seven,
minus one is a sum of two squares. -/
-- For the extension by i, minus one meets every inert parity condition.
theorem level_seven [IsTotallyComplex F] (a : F) (ha : a^2=7) :
    ∃ u v : F, u^2+v^2= -1 := by
  by_cases h : ∃ r : F, r^2= -1
  · obtain ⟨r,hr⟩ := h
    exact ⟨r,0,by simp [hr]⟩
  have := sqrt_unit (-1) h
  exact sum_sq_of_primes detect a ha
end UnitNorm
end

noncomputable section
namespace Place

-- From here on the constant field of the conic contains a square root of seven.
abbrev B := QuadraticAlgebra ℚ 7 0
instance sevenFact : Fact (∀ r : ℚ, r^2 ≠ 7+0*r) := by
  constructor
  intro r h
  have h' : IsSquare ((7 : ℕ) : ℚ) := ⟨r, by simpa [pow_two] using h.symm⟩
  obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp h'
  have : n ≤ 2 := by nlinarith
  interval_cases n <;> norm_num at hn

def realB : B →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨Real.sqrt 7,by
  rw [← pow_two,Real.sq_sqrt (by norm_num), Algebra.smul_def,zero_smul]
  norm_num⟩

instance orderedB : LinearOrder B := LinearOrder.lift' realB realB.injective
instance strictB : IsStrictOrderedRing B :=
  Function.Injective.isStrictOrderedRing realB (map_zero _) (map_one _) (map_add _) (map_mul _)
    Iff.rfl Iff.rfl

lemma omega_seven : (QuadraticAlgebra.omega : B)^2 = 7 := by
  rw [pow_two]
  simp [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_ofNat]

lemma span_seven {L : Type} [Field L] [Algebra B L] [Algebra ℚ L] [IsScalarTower ℚ B L]
    (R : Subring L) (hr : ∀ q : ℚ, algebraMap ℚ L q ∈ R)
    (h : algebraMap B L QuadraticAlgebra.omega ∈ R) : ∀ b : B, algebraMap B L b ∈ R := by
  rintro ⟨x,y⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def,map_add,map_mul,
    ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  exact R.add_mem (hr x) (R.mul_mem (hr y) h)
end Place
end

noncomputable section
namespace Place

lemma mod_three (a : ℤ) : (3 : ℤ) ∣ a ↔ (a : ZMod 3) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

lemma forbidden_denominator (d : ℤ) (hd : d ≠ 0) (w x y z : ℤ)
    (he : w^2 + y^2 + 7*(x^2+z^2) = 21*d^2) (ho : w*x+y*z=0) : False := by
  induction d using WellFounded.induction (measure Int.natAbs).wf generalizing w x y z with
  | h d ih =>
    have h : (w : ZMod 3)^2 + (y : ZMod 3)^2 + ((x : ZMod 3)^2+(z : ZMod 3)^2) = 0 := by
      have he' := congrArg (Int.castRingHom (ZMod 3)) he
      simpa [show (21 : ZMod 3) = 0 by decide,show (7 : ZMod 3) = 1 by decide] using he'
    have h' : (w : ZMod 3)*x+(y : ZMod 3)*z = 0 := by
      simpa using congrArg (Int.castRingHom (ZMod 3)) ho
    have hh : ∀ a b c e : ZMod 3, a^2+c^2+(b^2+e^2)=0 → a*b+c*e=0 →
        a=0 ∧ b=0 ∧ c=0 ∧ e=0 := by decide
    obtain ⟨h1,h2,h3,h4⟩ := hh _ _ _ _ h h'
    obtain ⟨a,rfl⟩ := (mod_three w).mpr h1
    obtain ⟨b,rfl⟩ := (mod_three x).mpr h2
    obtain ⟨c,rfl⟩ := (mod_three y).mpr h3
    obtain ⟨e,rfl⟩ := (mod_three z).mpr h4
    have hq : 3 * (a^2 + c^2 + 7*(b^2+e^2)) = 7*d^2 := by linarith only [he]
    have he' := congrArg (Int.castRingHom (ZMod 3)) hq
    have hz : (d : ZMod 3) = 0 := by
      have h7 : (7 : ZMod 3) = 1 := by decide
      simpa [h7,show (3 : ZMod 3) = 0 by decide,eq_comm] using he'
    obtain ⟨r,rfl⟩ := (mod_three d).mpr hz
    have hr : r ≠ 0 := right_ne_zero_of_mul hd
    have hlt : r.natAbs < (3*r).natAbs := by
      rw [Int.natAbs_mul]
      have hp := Int.natAbs_pos.mpr hr
      norm_num
      omega
    exact ih r hlt hr a b c e (by linarith only [hq]) (by linarith only [ho])

theorem not_two_squares_21 : ¬ ∃ a b : B, a^2 + b^2 = 21 := by
  rintro ⟨⟨a,b⟩,⟨c,e⟩,h⟩
  rw [pow_two,pow_two,← map_ofNat (algebraMap ℚ B) 21] at h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  change _ = (21 : ℚ) at hr
  change _ = (0 : ℚ) at hi
  simp at hr hi
  have hs : a^2+c^2+7*(b^2+e^2)=21 := by linear_combination hr
  have ho : a*b+c*e=0 := by linarith only [hi]
  have hu (x : ℚ) : (x.num : ℚ) = x * (x.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp (Rat.num_div_den x)
  apply forbidden_denominator ((a.den : ℤ)*b.den*c.den*e.den)
    (by exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero a.den_ne_zero b.den_ne_zero)
        c.den_ne_zero) e.den_ne_zero)
    (a.num*b.den*c.den*e.den) (b.num*a.den*c.den*e.den)
    (c.num*a.den*b.den*e.den) (e.num*a.den*b.den*c.den)
  all_goals
    apply Rat.intCast_injective
    push_cast
    rw [hu,hu,hu,hu]
  · linear_combination ((a.den : ℚ)*b.den*c.den*e.den)^2*hs
  · linear_combination ((a.den : ℚ)*b.den*c.den*e.den)^2*ho
end Place
end

noncomputable section
namespace Place
open Polynomial

lemma sum_sq_poly (r s t : B[X]) (h : r^2+s^2+t^2 = 0) : r=0 ∧ s=0 ∧ t=0 := by
  have hh (a : B) : r.eval a = 0 ∧ s.eval a = 0 ∧ t.eval a = 0 := by
    have ha := congrArg (eval a) h
    simp only [eval_add, eval_pow, eval_zero] at ha
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (r.eval a),sq_nonneg (s.eval a),sq_nonneg (t.eval a)]
  refine ⟨?_,?_,?_⟩ <;> apply Polynomial.funext <;> intro x <;> rw [eval_zero]
  · exact (hh x).1
  · exact (hh x).2.1
  · exact (hh x).2.2

-- Cassels-Pfister denominator descent and reflection exclude a generic representation.
lemma descent_identity (d p u v w r s t : B[X])
    (he : (r+d*u)^2 + (s+d*v)^2 + (t+d*w)^2 = d^2*p) :
    let l := p - (u^2+v^2+w^2)
    let m := d*l-2*(u*r+v*s+w*t)
    d*m = r^2+s^2+t^2 ∧
    (m*u-l*r)^2+(m*v-l*s)^2+(m*w-l*t)^2 = m^2*p := by
  intro l m
  have h : d*m = r^2+s^2+t^2 := by
    dsimp [m,l]
    linear_combination -he
  refine ⟨h,?_⟩
  calc
    _ = m^2 * (u^2+v^2+w^2) - 2*m*l*(u*r+v*s+w*t) + l^2*(r^2+s^2+t^2) := by ring
    _ = _ := by
      have hm : m = d*l-2*(u*r+v*s+w*t) := rfl
      have hl : l = p-(u^2+v^2+w^2) := rfl
      rw [← h]
      linear_combination -m*l*hm + m^2*hl

theorem descend_squares (p d : B[X]) (hd : d ≠ 0) (a b c : B[X])
    (he : a^2+b^2+c^2 = d^2*p) : ∃ u v w : B[X], u^2+v^2+w^2 = p := by
  induction d using WellFounded.induction (measure Polynomial.natDegree).wf generalizing a b c with
  | h d ih =>
    have h := descent_identity d p (a/d) (b/d) (c/d) (a%d) (b%d) (c%d)
      (by simpa only [EuclideanDomain.mod_add_div] using he)
    let m := d*(p-((a/d)^2+(b/d)^2+(c/d)^2)) - 2*((a/d)*(a%d)+(b/d)*(b%d)+(c/d)*(c%d))
    have hm : d*m = (a%d)^2+(b%d)^2+(c%d)^2 := h.1
    by_cases hz : m = 0
    · rw [hz,mul_zero] at hm
      obtain ⟨r,s,t⟩ := sum_sq_poly _ _ _ hm.symm
      refine ⟨a/d,b/d,c/d,mul_left_cancel₀ (pow_ne_zero 2 hd) ?_⟩
      rw [← he, mul_add,mul_add, ← mul_pow, ← mul_pow, ← mul_pow]
      have hx (x : B[X]) (hx : x%d=0) : d*(x/d)=x := by
        simpa only [hx,zero_add] using EuclideanDomain.mod_add_div x d
      rw [hx a r,hx b s,hx c t]
    have hpos : d.natDegree ≠ 0 := by
      intro h0
      have hmod (x : B[X]) : x%d=0 := by
        have hu : IsUnit d := isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hd,h0]; rfl)
        exact EuclideanDomain.mod_eq_zero.mpr hu.dvd
      rw [hmod,hmod,hmod] at hm
      exact mul_ne_zero hd hz (by simpa using hm)
    have hlt : m.natDegree < d.natDegree := by
      have hh := natDegree_add_le ((a%d)^2+(b%d)^2) ((c%d)^2)
      rw [← hm,natDegree_mul hd hz,natDegree_pow] at hh
      have ha := natDegree_add_le ((a%d)^2) ((b%d)^2)
      rw [natDegree_pow,natDegree_pow] at ha
      have h1 := natDegree_mod_lt a hpos
      have h2 := natDegree_mod_lt b hpos
      have h3 := natDegree_mod_lt c hpos
      omega
    exact ih m hlt hz _ _ _ h.2
end Place
end

noncomputable section
namespace Place
open Polynomial

lemma top_square (p : B[X]) (n : ℕ) (hn : p.natDegree ≤ n) :
    (p^2).coeff (n+n) = (p.coeff n)^2 := by
  rcases hn.eq_or_lt with rfl|h
  · rw [pow_two,coeff_mul_degree_add_degree, coeff_natDegree,pow_two]
  rw [coeff_eq_zero_of_natDegree_lt h,coeff_eq_zero_of_natDegree_lt
    (by rw [natDegree_pow]; omega : (p^2).natDegree < n+n),zero_pow (by decide)]

lemma reflect_three (x y z a b c : B) (h : x^2+y^2+z^2=1)
    (hp : a^2+b^2+c^2=21) (ho : x*a+y*b+z*c=0) : False := by
  apply not_two_squares_21
  by_cases hz : z = 1
  · rw [hz] at h ho
    have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    rw [hx,hy] at ho
    have hc : c=0 := by linarith
    exact ⟨a,b,by rw [hc] at hp; linarith⟩
  refine ⟨a+c*x/(1-z),b+c*y/(1-z),?_⟩
  have h0 : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  field_simp
  linear_combination (1-z)^2*hp + 2*c*(1-z)*ho + c^2*h

theorem poly_three (u v w : B[X]) (he : u^2+v^2+w^2 = X^2+21) : False := by
  let n := max u.natDegree (max v.natDegree w.natDegree)
  have hu : u.natDegree ≤ n := le_max_left _ _
  have hv : v.natDegree ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hw : w.natDegree ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn : n ≤ 1 := by
    by_contra! h
    have hdeg : (X^2+21 : B[X]).natDegree < n+n := by
      have h21 : (21 : B[X]).natDegree = 0 := by
        have hh : (21 : B[X]) = C 21 := by rw [map_ofNat]
        rw [hh,natDegree_C]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [natDegree_X_pow,h21]
      omega
    have hh := congrArg (fun p : B[X] => p.coeff (n+n)) he
    simp only [coeff_add (p := u^2+v^2), coeff_add (p := u^2),top_square u n hu,top_square v n hv,
      top_square w n hw, coeff_eq_zero_of_natDegree_lt hdeg] at hh
    have h1 : u.coeff n = 0 := by nlinarith [sq_nonneg (v.coeff n), sq_nonneg (w.coeff n)]
    have h2 : v.coeff n = 0 := by nlinarith [sq_nonneg (u.coeff n), sq_nonneg (w.coeff n)]
    have h3 : w.coeff n = 0 := by nlinarith [sq_nonneg (u.coeff n), sq_nonneg (v.coeff n)]
    have aux (p : B[X]) (hp : p.natDegree ≤ n) (hc : p.coeff n = 0) : p.natDegree < n := by
      refine lt_of_le_of_ne hp ?_
      intro eq
      rw [← eq, coeff_natDegree, leadingCoeff_eq_zero] at hc
      rw [hc,natDegree_zero] at eq
      omega
    have := aux u hu h1
    have := aux v hv h2
    have := aux w hw h3
    unfold n at *
    omega
  obtain ⟨x,a,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (hu.trans hn)
  obtain ⟨y,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (hv.trans hn)
  obtain ⟨z,c,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (hw.trans hn)
  have eq (r : B) : (x*r+a)^2+(y*r+b)^2+(z*r+c)^2=r^2+21 := by
    simpa using congrArg (eval r) he
  exact reflect_three x y z a b c (by linarith [eq 0,eq 1,eq (-1)])
    (by linarith [eq 0]) (by linarith [eq 1,eq (-1)])
end Place
end

noncomputable section
namespace Place
open Polynomial

lemma ratfunc_num (u : RatFunc B) :
    algebraMap B[X] (RatFunc B) u.num = u * algebraMap B[X] (RatFunc B) u.denom :=
  (div_eq_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective B)).mpr u.denom_ne_zero)).mp
    u.num_div_denom

theorem fraction_three (p : B[X]) (x y z : RatFunc B)
    (he : x^2+y^2+z^2 = algebraMap B[X] (RatFunc B) p) :
    ∃ u v w : B[X], u^2+v^2+w^2=p := by
  apply descend_squares p (x.denom*y.denom*z.denom)
    (mul_ne_zero (mul_ne_zero x.denom_ne_zero y.denom_ne_zero) z.denom_ne_zero)
    (x.num*y.denom*z.denom) (x.denom*y.num*z.denom) (x.denom*y.denom*z.num)
  apply RatFunc.algebraMap_injective B
  simp only [map_add,map_mul,map_pow,ratfunc_num,← he]
  ring

theorem ratfunc_three (x y z : RatFunc B) (h : x^2+y^2+z^2 = RatFunc.X^2+21) : False := by
  obtain ⟨u,v,w,he⟩ := fraction_three (X^2+21) x y z (by simpa [map_ofNat] using h)
  exact poly_three u v w he

theorem ratfunc_neg (x y z : RatFunc B) (p : B[X]) (hp : p.eval 0 < 0)
    (h : x^2+y^2+z^2=algebraMap B[X] (RatFunc B) p) : False := by
  obtain ⟨u,v,w,he⟩ := fraction_three p x y z h
  rw [← he,eval_add,eval_add,eval_pow,eval_pow,eval_pow] at hp
  exact hp.not_ge (by positivity)
end Place
end

noncomputable section
namespace Place

abbrev radicand : RatFunc B := -(RatFunc.X^2+21)

theorem root_free : ∀ r : RatFunc B, r^2 ≠ radicand + 0*r := by
  intro r h
  exact ratfunc_neg r 0 0 (-(Polynomial.X^2+21)) (by norm_num)
    (by simpa [radicand, RatFunc.algebraMap_X, map_ofNat] using h)

instance conicFact : Fact (∀ r : RatFunc B, r^2 ≠ radicand + 0*r) := ⟨root_free⟩

abbrev Conic := QuadraticAlgebra (RatFunc B) radicand 0

def conicX : Conic := algebraMap (RatFunc B) Conic RatFunc.X
def conicY : Conic := QuadraticAlgebra.omega

theorem conic_eq : conicX^2+conicY^2= -21 := by
  have hy : conicY^2 = algebraMap (RatFunc B) Conic radicand := by
    rw [pow_two]
    simp [conicY,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  rw [hy,conicX,← map_pow,← map_add]
  simp [radicand, map_ofNat]

theorem no_generic_norm : ¬ ∃ x y : Conic, x^2+y^2= -1 := by
  rintro ⟨⟨u,v⟩,⟨w,z⟩,h⟩
  rw [pow_two,pow_two] at h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [show (1 : Conic).re = 1 from rfl, show (1 : Conic).im = 0 from rfl] at hi hr
  let d := v^2+z^2
  have h1 : 1+u^2+w^2 = (RatFunc.X^2+21)*d := by
    dsimp [d]
    linear_combination hr
  have ho : u*v+w*z=0 := by
    apply mul_left_cancel₀ (show (2 : RatFunc B) ≠ 0 by norm_num)
    linear_combination hi
  have hd : d ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h1
    exact ratfunc_neg u w 0 (-1) (by simp) (by simp; linear_combination h1)
  apply ratfunc_three (v/d) (z/d) ((u*z-v*w)/d)
  rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (pow_ne_zero _ hd)]
  calc
    _ = d*(1+u^2+w^2)-(u*v+w*z)^2 := by dsimp [d]; ring
    _ = _ := by rw [ho,h1]; ring
end Place
end

noncomputable section
namespace Place
open Polynomial IntermediateField
lemma tower_rat {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] :
    IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

lemma span_constants (R : Subring Conic) (hr : ∀ q : ℚ, algebraMap ℚ Conic q ∈ R)
    (h : algebraMap B Conic QuadraticAlgebra.omega ∈ R) : ∀ b : B, algebraMap B Conic b ∈ R := by
  have he (q : ℚ) : algebraMap B Conic (algebraMap ℚ B q) = algebraMap ℚ Conic q :=
    DFunLike.congr_fun (Subsingleton.elim ((algebraMap B Conic).comp (algebraMap ℚ B))
      (algebraMap ℚ Conic)) q
  rintro ⟨x,y⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def,map_add,map_mul]
  have hs (q : ℚ) : algebraMap B Conic (algebraMap ℚ (QuadraticAlgebra ℚ 7 0) q) ∈ R := by
    rw [he]
    exact hr q
  exact R.add_mem (hs x) (R.mul_mem (hs y) h)


lemma conic_span (R : Subring Conic) (hy : conicY ∈ R)
    (ha : ∀ a : RatFunc B, algebraMap (RatFunc B) Conic a ∈ R) : ∀ x : Conic, x ∈ R := by
  rintro ⟨a,b⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  exact R.add_mem (ha a) (R.mul_mem (ha b) hy)

lemma conic_aeval (p : B[X]) :
    aeval conicX p = algebraMap (RatFunc B) Conic (algebraMap B[X] (RatFunc B) p) := by
  rw [conicX, aeval_algebraMap_apply]
  exact congrArg (algebraMap (RatFunc B) Conic) (RatFunc.aeval_X_left_eq_algebraMap p)

theorem conic_nonalg : ¬ Algebra.IsAlgebraic ℚ Conic := by
  intro h
  let := tower_rat (K:=B) (L:=Conic)
  obtain ⟨p,hp,he⟩ := (h.isAlgebraic conicX).tower_top B
  rw [conic_aeval] at he
  apply hp
  apply RatFunc.algebraMap_injective B
  apply (algebraMap (RatFunc B) Conic).injective
  simpa using he

lemma conic_fraction (a : RatFunc B) :
    algebraMap (RatFunc B) Conic a = aeval conicX a.num / aeval conicX a.denom := by
  rw [conic_aeval,conic_aeval,← map_div₀, RatFunc.num_div_denom]

theorem conic_fg : ∃ s : Finset Conic, adjoin ℚ (s : Set Conic) = ⊤ := by
  classical
  refine ⟨{conicX, conicY, algebraMap B Conic QuadraticAlgebra.omega}, ?_⟩
  let T := adjoin ℚ (({conicX, conicY, algebraMap B Conic QuadraticAlgebra.omega} : Finset Conic) : Set Conic)
  have hx : conicX ∈ T := subset_adjoin _ _ (by simp)
  have hy : conicY ∈ T := subset_adjoin _ _ (by simp)
  have hz : algebraMap B Conic QuadraticAlgebra.omega ∈ T := subset_adjoin _ _ (by simp)
  have ht := span_constants T.toSubring T.algebraMap_mem hz
  have hp (p : B[X]) : aeval conicX p ∈ T := by
    let _ : Algebra B T := ((algebraMap B Conic).codRestrict T.toSubring ht).toAlgebra
    let inc : T →ₐ[B] Conic := { T.toSubring.subtype with commutes' := fun _ => rfl }
    let x : T := ⟨_,hx⟩
    rw [show conicX = inc x from rfl,aeval_algHom_apply]
    exact (aeval x p).property
  refine top_unique fun x _ => conic_span T.toSubring hy ?_ x
  intro a
  rw [conic_fraction]
  exact T.div_mem (hp _) (hp _)
end Place
end

noncomputable section
namespace Place
open Polynomial OMA.S_mo_336726 IsLocalRing

-- Every proper residue field represents minus one by two squares.
lemma integral_square {K : Type} [Field K] (V : ValuationSubring K) (x : K)
    (h : x^2 ∈ V) : x ∈ V := by
  by_cases hv : x ∈ V
  · exact hv
  have hn : x ≠ 0 := fun he => hv (he.symm ▸ V.zero_mem)
  have he := V.toSubring.mul_mem h ((V.mem_or_inv_mem x).resolve_left hv)
  rwa [pow_two,mul_assoc,mul_inv_cancel₀ hn,mul_one] at he

lemma residue_algebraic (V : ValuationSubring Conic) (hV : ∀ a : B, algebraMap B Conic a ∈ V)
    (ht : V ≠ ⊤) (hx : conicX ∈ V) (hy : conicY ∈ V) :
    letI : Algebra B (ResidueField V) := (residueMap B Conic V hV).toAlgebra
    IsAlgebraic B (residue V ⟨conicX,hx⟩) := by
  let _ : Algebra B (ResidueField V) := (residueMap B Conic V hV).toAlgebra
  let g := (algebraMap B Conic).codRestrict V.toSubring hV
  let _ : Algebra B V := g.toAlgebra
  let ev : V →ₐ[B] ResidueField V := { residue V with commutes' := fun _ => rfl }
  let inc : V →ₐ[B] Conic := { V.toSubring.subtype with commutes' := fun _ => rfl }
  let x : V := ⟨conicX,hx⟩
  by_contra ha
  apply ht
  refine top_unique fun y _ => conic_span V.toSubring hy ?_ y
  intro a
  rw [conic_fraction,show conicX = inc x from rfl,aeval_algHom_apply,aeval_algHom_apply]
  have hu : IsUnit (aeval x a.denom) := by
    rw [← residue_ne_zero_iff_isUnit]
    change ev (aeval x a.denom) ≠ 0
    rw [← aeval_algHom_apply]
    exact fun h => ha ⟨a.denom,a.denom_ne_zero,h⟩
  obtain ⟨u,hu⟩ := hu
  have hi : (inc u.val)⁻¹ = inc (u⁻¹).val := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,Units.mul_inv,map_one]
  rw [← hu,div_eq_mul_inv,hi]
  exact V.toSubring.mul_mem (aeval x a.num).property ((u⁻¹).val).property
end Place
end

noncomputable section
namespace Place
open OMA.S_mo_336726 IsLocalRing

lemma algebraic_point {L : Type} [Field L] [Algebra B L]
    (x y : L) (he : x^2+y^2 = -21) (hx : IsAlgebraic B x) :
    ∃ u v : L, u^2+v^2 = -1 := by
  classical
  have hy : IsAlgebraic B y := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [show y^2 = -21-x^2 by linear_combination he]
    have hc := isAlgebraic_algebraMap (x := (-21 : B)) (A := L)
    rw [map_neg,map_ofNat] at hc
    exact hc.sub (hx.pow _)
  let M := IntermediateField.adjoin B ({x,y} : Set L)
  have hfin : FiniteDimensional B M := IntermediateField.finiteDimensional_adjoin (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact hx.isIntegral
    · exact hy.isIntegral)
  have : NumberField M := @NumberField.of_module_finite B M _ _ _ (IntermediateField.algebra' M) hfin
  let a : M := ⟨x,IntermediateField.subset_adjoin _ _ (by simp)⟩
  let b : M := ⟨y,IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hab : a^2+b^2= -21 := by
    apply M.val.injective
    rw [map_add,map_pow,map_pow,map_neg,map_ofNat]
    exact he
  have hM : NumberField.IsTotallyComplex M := by
    rw [NumberField.isTotallyComplex_iff]
    intro v
    apply NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
    intro hv
    let ι := NumberField.InfinitePlace.embedding_of_isReal hv
    have h := congrArg ι hab
    rw [map_add,map_pow,map_pow,map_neg,map_ofNat] at h
    nlinarith [sq_nonneg (ι a), sq_nonneg (ι b)]
  have h7 : (algebraMap B M QuadraticAlgebra.omega)^2 = 7 := by
    rw [← map_pow,omega_seven,map_ofNat]
  obtain ⟨u,v,e⟩ := UnitNorm.level_seven _ h7
  exact ⟨M.val u, M.val v, by rw [← map_pow,← map_pow,← map_add,e,map_neg,map_one]⟩

lemma residue_norm (V : ValuationSubring Conic)
    (hQ : ∀ a : ℚ, algebraMap ℚ Conic a ∈ V) (ht : V ≠ ⊤) :
    ∃ u v : ResidueField V, u^2+v^2 = -1 := by
  have hV : ∀ a : B, algebraMap B Conic a ∈ V := by
    apply span_constants V.toSubring hQ
    apply integral_square V
    rw [← map_pow,omega_seven,map_ofNat]
    simpa only [map_ofNat] using hQ 7
  let _ : Algebra B (ResidueField V) := (residueMap B Conic V hV).toAlgebra
  let j := V.toSubring.subtype
  have hj : Function.Injective j := Subtype.val_injective
  have h21 : (21 : Conic) ∈ V := by
    simpa only [map_ofNat] using hV 21
  by_cases hx : conicX ∈ V
  · have hy : conicY ∈ V := by
      apply integral_square
      rw [show conicY^2 = -21-conicX^2 by linear_combination conic_eq]
      exact V.toSubring.sub_mem (V.toSubring.neg_mem h21) (V.toSubring.pow_mem hx _)
    let a : V := ⟨conicX,hx⟩
    let b : V := ⟨conicY,hy⟩
    have hab : a^2+b^2= -21 := by
      apply hj
      rw [map_add,map_pow,map_pow,map_neg,map_ofNat]
      exact conic_eq
    exact algebraic_point (residue V a) (residue V b)
      (by rw [← map_pow,← map_pow,← map_add,hab,map_neg,map_ofNat])
      (residue_algebraic V hV ht hx hy)
  · obtain ⟨hi,hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      ((V.inv_mem_nonunits_iff).mpr (.inr hx))
    have hn : conicX ≠ 0 := fun e => hx (e.symm ▸ V.zero_mem)
    have eq : (conicY*conicX⁻¹)^2 = -1-21*(conicX⁻¹)^2 := by
      field_simp
      linear_combination conic_eq
    have hw : conicY*conicX⁻¹ ∈ V := by
      apply integral_square
      rw [eq]
      exact V.toSubring.sub_mem (V.toSubring.neg_mem V.one_mem)
        (V.toSubring.mul_mem h21 (V.toSubring.pow_mem hi _))
    let i : V := ⟨_,hi⟩
    let w : V := ⟨_,hw⟩
    have he : w^2 = -1-21*i^2 := by
      apply hj
      rw [map_sub,map_neg,map_one,map_mul,map_ofNat,map_pow,map_pow]
      exact eq
    refine ⟨residue V w,0,?_⟩
    rw [← map_pow,he,map_sub,map_mul,map_pow,(residue_eq_zero_iff i).mpr hm]
    simp
end Place
end

noncomputable section
open Place
open OMA.S_mo_336726 IsLocalRing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336726.main) := by
  intro H
  have comm (f g : ℚ ≃ₐ[ℚ] ℚ) : f*g=g*f := Subsingleton.elim _ _
  obtain ⟨V,hV,ht,he⟩ := H ℚ Conic (Quaternion ℚ) comm conic_fg conic_nonalg
    hamilton_central hamilton_schur
  let _ : Algebra ℚ (ResidueField V) := (residueMap ℚ Conic V hV).toAlgebra
  exact index_separation no_generic_norm (residue_norm V hV ht) he
end
