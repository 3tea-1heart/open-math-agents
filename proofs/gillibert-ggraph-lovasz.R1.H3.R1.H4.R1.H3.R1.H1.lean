import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- Cyclic layers and p-group reductions inspired by Maghsoudi, Marušič, Miraftab,
https://arxiv.org/abs/2611.13415v1. -/
open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
/-! A mean of roots of unity that is an algebraic integer is either zero
or has absolute value one. Use the NumberField form of Kronecker's theorem. -/

open scoped Classical
noncomputable section
namespace Gillibert.Conjugacy
open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


theorem mean {r : Multiset ℂ} {m : ℕ} (hm : 0 < m)
    (roots : ∀ x ∈ r, x^m = 1) (int : IsIntegral ℤ (r.sum / (r.card:ℂ)))
    (nz : r.sum / (r.card:ℂ) ≠ 0) : ‖r.sum / (r.card:ℂ)‖ = 1 := by
  let S : Set ℂ := ↑r.toFinset
  let K := IntermediateField.adjoin ℚ S
  have sph (x : ℂ) (hx : x ∈ S) : x ^ m = 1 := roots _ (Multiset.mem_toFinset.mp hx)
  have : Finite S := r.toFinset.finite_toSet
  have fin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x hx => IsIntegral.of_pow hm (by rw [sph x hx];exact isIntegral_one))
  let : NumberField K := NumberField.mk
  let u (x : {a // a ∈ r}) : K := ⟨x.1,IntermediateField.subset_adjoin ℚ S
    (Multiset.mem_toFinset.mpr x.2)⟩
  let a := (r.attach.map u).sum / (r.card:K)
  let f := algebraMap K ℂ
  have val : f a = r.sum / (r.card:ℂ) := by
    unfold a
    rw [map_div₀,map_multiset_sum,map_natCast,Multiset.map_map]
    exact congrArg (fun s : Multiset ℂ => s.sum / (r.card:ℂ)) r.attach_map_val
  have ne : a ≠ 0 := fun h => nz (by rw [← val,h,map_zero])
  have ai : IsIntegral ℤ a :=
    IsIntegral.tower_bot (algebraMap K ℂ).injective (val.symm ▸ int : IsIntegral ℤ (f a))
  have bnd (φ : K →+* ℂ) : ‖φ a‖ ≤ 1 := by
    have le (x : {a // a ∈ r}) : ‖φ (u x)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one
        (by rw [← map_pow,show (u x)^m = 1 from Subtype.ext (roots x.1 x.2),map_one]) hm.ne'
    unfold a
    rw [map_div₀,map_multiset_sum,map_natCast,norm_div,Complex.norm_natCast]
    refine div_le_one_of_le₀ ((norm_multiset_sum_le _).trans ?_) (by positivity)
    simp only [Multiset.map_map,Function.comp_def,le,Multiset.map_const',Multiset.sum_replicate,
      Multiset.card_attach,nsmul_eq_mul,mul_one,le_refl]
  obtain ⟨e,he,eq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ ne ai bnd
  rw [← val]
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,eq,map_one]) he.ne'

theorem root_power {f : End ℂ V} {m : ℕ} (h : f^m = 1) (x : ℂ)
    (hx : x ∈ f.charpoly.roots) : x^m = 1 := by
  have eig := ((End.hasEigenvalue_iff_isRoot_charpoly f x).mpr
    ((Polynomial.mem_roots f.charpoly_monic.ne_zero).mp hx)).pow m
  rw [h] at eig
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  apply smul_left_injective ℂ hv.2
  change x^m • v = (1:ℂ) • v
  rw [← End.mem_eigenspace_iff.mp hv.1]
  simp

theorem char_int [Finite G] (ρ : Representation ℂ G V) (x : G) : IsIntegral ℤ (ρ.character x) := by
  have eq : (ρ x)^Nat.card G = 1 := by rw [← map_pow,pow_card_eq_one',map_one]
  rw [Representation.character,End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  exact IsIntegral.multiset_sum fun a ha =>
    IsIntegral.of_pow Nat.card_pos (by rw [root_power eq a ha];exact isIntegral_one)

theorem char_norm [Finite G] (ρ : Representation ℂ G V) (x : G)
    (int : IsIntegral ℤ (ρ.character x / (finrank ℂ V : ℂ)))
    (nz : ρ.character x / (finrank ℂ V : ℂ) ≠ 0) :
    ‖ρ.character x / (finrank ℂ V : ℂ)‖ = 1 := by
  have eq : (ρ x)^Nat.card G = 1 := by rw [← map_pow,pow_card_eq_one',map_one]
  rw [Representation.character,End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
     ← (ρ x).charpoly_natDegree,(IsAlgClosed.splits _).natDegree_eq_card_roots] at int nz ⊢
  exact mean Nat.card_pos (root_power eq) int nz

end Gillibert.Conjugacy
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Conjugacy
open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


/-- If an average of translations acts by a scalar of norm one, all
translations in the average are identical on the given function. -/
theorem rigidity [Fintype G] {s : Finset G} {μ : ℂ} (hμ : ‖μ‖ = 1) (f : G → ℂ)
    (eig : ∀ g, ∑ x ∈ s, f (g*x) = s.card • (μ * f g)) (x : G) (hx : x ∈ s) :
    f x = μ * f 1 := by
  let d (g a : G) := ‖f (g*a) - μ*f g‖ ^ 2
  have row (g : G) : ∑ a ∈ s, d g a =
      ∑ a ∈ s, ‖f (g*a)‖^2 - s.card • ‖f g‖^2 := by
    unfold d
    simp_rw [norm_sub_sq_real]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← sum_inner,
      eig,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left,real_inner_self_eq_norm_sq,
      Finset.sum_const,norm_mul,hμ,one_mul,nsmul_eq_mul]
    ring
  have zero : ∑ g : G, ∑ a ∈ s, d g a = 0 := by
    simp_rw [row]
    rw [Finset.sum_sub_distrib,Finset.sum_comm]
    have perm (a : G) : ∑ g : G, ‖f (g*a)‖ ^ 2 = ∑ g : G, ‖f g‖ ^ 2 :=
      Equiv.sum_comp (Equiv.mulRight a) (fun g => ‖f g‖^2)
    simp_rw [perm]
    rw [Finset.sum_const,Finset.sum_nsmul,sub_self]
  have z := (Finset.sum_eq_zero_iff_of_nonneg
    (fun g _ => Finset.sum_nonneg (fun a (_ : a ∈ s) => sq_nonneg _))).mp zero 1
      (Finset.mem_univ _)
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ s) => sq_nonneg _)).mp z x hx
  simpa [d,sub_eq_zero] using e

theorem scalar [Finite G] (ρ : Representation ℂ G V) {s : Finset G} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (eq : ∑ x ∈ s, ρ x = (s.card:ℂ) • μ • (1 : End ℂ V)) (x : G) (hx : x ∈ s) :
    ρ x = μ • (1 : End ℂ V) := by
  let _ := Fintype.ofFinite G
  ext v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let f (g : G) := l (ρ g v)
  have avg (g : G) : ∑ a ∈ s, f (g*a) = s.card • (μ * f g) := by
    simp only [f,map_mul,End.mul_apply]
    rw [← map_sum,← map_sum,← LinearMap.sum_apply,eq]
    simp [nsmul_eq_mul]
  have e := rigidity hμ f avg x hx
  simpa [f,sub_eq_zero] using (sub_eq_zero.mpr e)


end Gillibert.Conjugacy
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Conjugacy
open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


omit [FiniteDimensional ℂ V] in
theorem int_sum [Finite G] (ρ : Representation ℂ G V) (s : Finset G) :
    IsIntegral ℤ (∑ x ∈ s, ρ x) := by
  let : Module.Finite ℤ (MonoidAlgebra ℤ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  let : Algebra.IsIntegral ℤ (MonoidAlgebra ℤ G) :=
    Algebra.IsIntegral.of_finite ℤ _
  let f := MonoidAlgebra.lift ℤ (End ℂ V) G ρ
  have int := (Algebra.IsIntegral.isIntegral (R := ℤ) (∑ x ∈ s, MonoidAlgebra.of ℤ G x)).map f
  simpa only [map_sum,f,MonoidAlgebra.lift_of] using int

theorem bezout {n k : ℕ} (co : n.Coprime k) {μ : ℂ}
    (a : IsIntegral ℤ ((n:ℂ)*μ)) (b : IsIntegral ℤ ((k:ℂ)*μ)) :
    IsIntegral ℤ μ := by
  have e := Nat.gcd_eq_gcd_ab n k
  rw [co.gcd_eq_one] at e
  have ee : (1:ℂ) = n * (n.gcdA k : ℂ) + k * (n.gcdB k : ℂ) := by exact_mod_cast e
  have eq : μ = (n.gcdA k:ℂ)*(n*μ) + (n.gcdB k:ℂ)*(k*μ) := by
    conv => lhs;rw [← one_mul μ,ee]
    ring
  rw [eq]
  exact ((isIntegral_intCast _).mul a).add ((isIntegral_intCast _).mul b)

theorem schur [Finite G] [Nontrivial V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (s : Finset G) (z : G) (mem : ∀ x, x ∈ s ↔ IsConj z x) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ ∑ x ∈ s, ρ x = c • (1 : End ℂ V) ∧
        (finrank ℂ V:ℂ) * c = s.card * ρ.character z := by
  have conj (g : G) (x : G) (hx : x ∈ s) : g*x*g⁻¹ ∈ s :=
    (mem _).mpr (((mem _).mp hx).trans (isConj_iff.mpr ⟨g,rfl⟩))
  let T := ∑ x ∈ s, ρ x
  have comm (g : G) : T * ρ g = ρ g * T := by
    unfold T
    rw [Finset.sum_mul,Finset.mul_sum]
    symm
    apply Finset.sum_bij (fun x _ => g*x*g⁻¹) (conj g)
    · intro a _ b _ eq
      exact mul_left_cancel (mul_right_cancel eq)
    · intro a ha
      exact ⟨_,conj g⁻¹ a ha,by group⟩
    · intro a _
      simp only [← map_mul,inv_mul_cancel_right]
  obtain ⟨c,eq⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 ⟨T,comm⟩
  have te : ∑ x ∈ s, ρ x = c • (1 : End ℂ V) :=
    congrArg (fun u : ρ.IntertwiningMap ρ => u.toLinearMap) eq.symm
  have tint := int_sum ρ s
  rw [te] at tint
  refine ⟨c,IsIntegral.tower_bot (algebraMap ℂ (End ℂ V)).injective tint,te,?_⟩
  have tr := congrArg (LinearMap.trace ℂ V) te
  rw [map_sum,map_smul,LinearMap.trace_one,smul_eq_mul,mul_comm c] at tr
  rw [← tr]
  have same (x : G) (hx : x ∈ s) : LinearMap.trace ℂ V (ρ x) = ρ.character z := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp ((mem x).mp hx)
    exact ρ.char_conj z g
  rw [Finset.sum_eq_card_nsmul same,nsmul_eq_mul]

theorem vanish_or_scalar [Finite G] [Nontrivial V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (s : Finset G) (z : G) (mem : ∀ x, x ∈ s ↔ IsConj z x)
    (co : (finrank ℂ V).Coprime s.card) (nz : ρ.character z ≠ 0) :
    ∃ μ : ℂ, ρ z = μ • (1 : End ℂ V) := by
  obtain ⟨c,ic,te,eq⟩ := schur ρ s z mem
  let n := finrank ℂ V
  have ne : (n : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'
  let μ := ρ.character z / (n:ℂ)
  have a : (n : ℂ)*μ = ρ.character z := mul_div_cancel₀ _ ne
  have b : (s.card : ℂ)*μ = c := by
    apply mul_left_cancel₀ ne
    rw [mul_left_comm,a]
    exact eq.symm
  have i : IsIntegral ℤ μ := bezout co (a.symm ▸ char_int ρ z : IsIntegral ℤ ((n:ℂ)*μ))
    (b.symm ▸ ic : IsIntegral ℤ ((s.card:ℂ)*μ))
  apply Exists.intro μ
  apply scalar ρ (s := s) (char_norm ρ z i (div_ne_zero nz ne))
  · rw [te,← b,mul_smul]
  · exact (mem z).mpr (IsConj.refl _)


end Gillibert.Conjugacy
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Conjugacy
open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


def Primitive (f : G → ℂ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (ρ : Representation ℂ G W), ρ.IsIrreducible ∧ ρ.character = f

variable [Fintype G]

def pairing (f h : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, f g * h g⁻¹

theorem pairing_add (f g h : G → ℂ) : pairing (f+g) h = pairing f h + pairing g h := by
  simp only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]

theorem orthogonal {f h : G → ℂ} (pf : Primitive f) (ph : Primitive h) :
    pairing f h = if f = h then 1 else 0 := by
  let : Invertible (Nat.card G:ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  by_cases e : f = h
  · subst h
    obtain ⟨W,_,_,_,ρ,_,rfl⟩ := pf
    have eq : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl _⟩
    rw [pairing,Representation.char_orthonormal,if_pos eq,if_pos rfl]
  rw [if_neg e]
  obtain ⟨W,_,_,_,ρ,_,rfl⟩ := pf
  obtain ⟨U,_,_,_,σ,_,rfl⟩ := ph
  have ne : ¬Nonempty (σ.Equiv ρ) := fun ⟨u⟩ => e (Representation.char_iso u).symm
  rw [pairing,Representation.char_orthonormal,if_neg ne]

def Spanned (f : G → ℂ) : Prop :=
  ∃ s : Finset (G → ℂ), (∀ g ∈ s, Primitive g) ∧
  ∀ t : Finset (G → ℂ), s ⊆ t → (∀ g ∈ t, Primitive g) →
  ∀ x : G, f x = ∑ g ∈ t, pairing f g * g x

theorem Primitive.spanned {f : G → ℂ} (pf : Primitive f) : Spanned f := by
  refine ⟨{f},by simpa using pf,?_⟩
  intro t sub pt x
  rw [Finset.sum_eq_single_of_mem f (sub (Finset.mem_singleton_self _)),orthogonal pf pf,
    if_pos rfl,one_mul]
  intro g hg ne
  rw [orthogonal pf (pt g hg),if_neg (Ne.symm ne),zero_mul]

theorem Spanned.add {f g : G → ℂ} (pf : Spanned f) (pg : Spanned g) : Spanned (f + g) := by
  obtain ⟨s,ps,es⟩ := pf
  obtain ⟨t,pt,et⟩ := pg
  refine ⟨s ∪ t,fun h hh => (Finset.mem_union.mp hh).elim (ps h) (pt h),?_⟩
  intro u sub pu x
  obtain ⟨su,tu⟩ := Finset.union_subset_iff.mp sub
  simp only [Pi.add_apply,pairing_add,add_mul,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (es u su pu x) (et u tu pu x)

omit [Fintype G] in
theorem split_character (ρ : Representation ℂ G V) (P Q : Subrepresentation ρ)
    (pq : IsCompl P Q) : ρ.character = P.toRepresentation.character + Q.toRepresentation.character := by
  have pq' : IsCompl P.toSubmodule Q.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg (fun a : Subrepresentation ρ => a.toSubmodule) pq.inf_eq_bot),
     codisjoint_iff.mpr (congrArg (fun a : Subrepresentation ρ => a.toSubmodule) pq.sup_eq_top)⟩
  let e := Submodule.prodEquivOfIsCompl P.toSubmodule Q.toSubmodule pq'
  funext x
  let f := LinearMap.prodMap (P.toRepresentation x) (Q.toRepresentation x)
  have he : e.conj f = ρ x := by
    ext v
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]
    exact (map_add (ρ x) a.1 b.1).symm
  simp only [Representation.character,Pi.add_apply,← he,LinearMap.trace_conj',f,
    LinearMap.trace_prodMap']

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem nonzero [Nontrivial V] (ρ : Representation ℂ G V) :
    Nontrivial (Subrepresentation ρ) :=
  ⟨⊥,⊤,fun h => bot_ne_top (α := Submodule ℂ V)
    (congrArg (fun a : Subrepresentation ρ => a.toSubmodule) h)⟩

theorem spanned_aux (n : ℕ) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) (dim : finrank ℂ W < n) : Spanned ρ.character := by
  induction n generalizing W with
  | zero => omega
  | succ n ih =>
    cases subsingleton_or_nontrivial W with
    | inl sub =>
      have e : ρ.character = 0 := by
        funext g
        rw [Representation.character,Subsingleton.elim (ρ g) 0,map_zero]
        rfl
      rw [e]
      exact ⟨∅,by simp,fun t _ _ x => by simp [pairing]⟩
    | inr ne =>
      let := nonzero ρ
      by_cases simple : ∀ a : Subrepresentation ρ, a = ⊥ ∨ a = ⊤
      · apply Primitive.spanned
        exact ⟨W,_,_,inferInstance,ρ,IsSimpleOrder.mk simple,rfl⟩
      push Not at simple
      obtain ⟨a,a0,a1⟩ := simple
      have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
      obtain ⟨b,hb⟩ := exists_isCompl a
      have b1 : b ≠ ⊤ := by
        intro he
        apply a0
        simpa [he] using hb.inf_eq_bot
      rw [split_character ρ a b hb]
      apply Spanned.add
      · exact ih a.toRepresentation (lt_of_lt_of_le (Submodule.finrank_lt
          (fun h => a1 (Subrepresentation.toSubmodule_injective h))) (Nat.le_of_lt_succ dim))
      · exact ih b.toRepresentation (lt_of_lt_of_le (Submodule.finrank_lt
          (fun h => b1 (Subrepresentation.toSubmodule_injective h))) (Nat.le_of_lt_succ dim))

theorem spanned (ρ : Representation ℂ G V) : Spanned ρ.character :=
  spanned_aux (finrank ℂ V + 1) ρ (by omega)


end Gillibert.Conjugacy
end


open scoped Classical
noncomputable section
namespace Gillibert.Conjugacy
open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


theorem trivial_primitive : Primitive (fun _ : G => 1) := by
  let ρ := Representation.trivial ℂ G ℂ
  have : Nontrivial (Subrepresentation ρ) := nonzero ρ
  refine ⟨ℂ,_,_,inferInstance,ρ,IsSimpleOrder.mk ?_,?_⟩
  · intro P
    rcases eq_bot_or_eq_top P.toSubmodule with e|e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)
  · funext g
    change LinearMap.trace ℂ ℂ 1 = 1
    simp

variable [Fintype G]

theorem regular (g : G) : (Representation.leftRegular ℂ G).character g =
    if g = 1 then (Nat.card G : ℂ) else 0 := by
  rw [Representation.character,LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ),
    Matrix.trace]
  have entry (i : G) : (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (Representation.leftRegular ℂ G g)) i i = if g = 1 then 1 else 0 := by
    rw [LinearMap.toMatrix_apply,MonoidAlgebra.basis_apply,Representation.leftRegular,
      Representation.ofMulAction_single]
    change (MonoidAlgebra.single (g*i) (1:ℂ) : MonoidAlgebra ℂ G).coeff i = _
    simp [MonoidAlgebra.coeff_single,Finsupp.single_apply]
  simp only [Matrix.diag_apply,entry,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  split <;> simp

theorem column {z : G} (ne : z ≠ 1) :
    ∃ t : Finset (G → ℂ), (∀ f ∈ t, Primitive f ∧ f ≠ (fun _ => 1)) ∧
       (∑ f ∈ t, f 1 * f z) + 1 = 0 := by
  let : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  let r := (Representation.leftRegular ℂ G).character
  have pair (f : G → ℂ) : pairing r f = f 1 := by
    have ne' : (Nat.card G:ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    unfold pairing r
    simp_rw [regular,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _),inv_one,inv_mul_cancel_left₀ ne']
  let c : G → ℂ := fun _ => 1
  obtain ⟨s,ps,es⟩ := spanned (Representation.leftRegular ℂ G)
  let u := insert c s
  have pu (f : G → ℂ) (hf : f ∈ u) : Primitive f := by
    rcases Finset.mem_insert.mp hf with rfl | h
    · exact trivial_primitive
    · exact ps _ h
  have cu : c ∈ u := Finset.mem_insert_self _ _
  refine ⟨u.erase c,fun f hf => ⟨pu f (Finset.mem_of_mem_erase hf), (Finset.mem_erase.mp hf).1⟩,?_⟩
  have eq : r z = ∑ f ∈ u, pairing r f * f z := es u (Finset.subset_insert c s) pu z
  simp_rw [pair] at eq
  rw [← Finset.sum_erase_add _ _ cu,show c 1 * c z = 1 from one_mul 1] at eq
  exact eq.symm.trans ((regular z).trans (if_neg ne))


end Gillibert.Conjugacy
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Conjugacy
open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


theorem inv_not_integral {p : ℕ} (prime : Nat.Prime p) :
    ¬IsIntegral ℤ ((p:ℂ)⁻¹) := by
  intro hi
  have int : IsIntegral ℤ ((p:ℚ)⁻¹) := by
    apply IsIntegral.tower_bot (algebraMap ℚ ℂ).injective
    simpa using hi
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
  have e : (1:ℚ) = (p:ℚ) * (a:ℚ) := by
    change (a:ℚ) = _ at ha
    rw [ha,mul_inv_cancel₀ pn]
  have ez : (1:ℤ) = (p:ℤ) * a := by exact_mod_cast e
  have d : p ∣ 1 := by exact_mod_cast (show (p:ℤ) ∣ (1:ℤ) from ⟨a,ez⟩)
  exact prime.not_dvd_one d

variable [Fintype G] [IsSimpleGroup G]

theorem faithful (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (ne : ρ.character ≠ fun _ => 1) (nz : ∃ z, ρ.character z ≠ 0) : Function.Injective ρ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.asGroupHom.ker (by infer_instance) with e|e
  · intro a b eq
    exact ((MonoidHom.ker_eq_bot_iff _).mp e) (Units.ext eq)
  have he (x : G) : ρ x = 1 := by
    have h : x ∈ ρ.asGroupHom.ker := e.symm ▸ (Subgroup.mem_top x)
    exact congrArg Units.val (MonoidHom.mem_ker.mp h)
  have pc : Primitive ρ.character := ⟨V,_,_,inferInstance,ρ,inferInstance,rfl⟩
  have h := orthogonal pc trivial_primitive
  rw [if_neg ne,pairing] at h
  obtain ⟨z,hz⟩ := nz
  simp only [Representation.character,he,mul_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Nat.card_eq_fintype_card] at h hz
  have cn : (Nat.card G:ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [inv_mul_cancel_left₀ cn] at h
  exact False.elim (hz h)

theorem integral_term {s : Finset G} {z : G} (mem : ∀ x, x ∈ s ↔ IsConj z x)
    {p a : ℕ} (prime : Nat.Prime p) (size : s.card = p^a)
    (nc : z ∉ Subgroup.center G) {f : G → ℂ}
    (pf : Primitive f) (ne : f ≠ fun _ => 1) :
    IsIntegral ℤ ((p:ℂ)⁻¹ * (f 1 * f z)) := by
  by_cases zero : f z = 0
  · rw [zero,mul_zero,mul_zero]; exact isIntegral_zero
  obtain ⟨W,_,_,_,ρ,_,rfl⟩ := pf
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast prime.ne_zero
  rw [Representation.char_one]
  by_cases d : p ∣ finrank ℂ W
  · obtain ⟨m,hm⟩ := d
    rw [hm,Nat.cast_mul,mul_assoc,inv_mul_cancel_left₀ pn]
    exact (isIntegral_natCast _).mul (char_int ρ z)
  have nt : Nontrivial W := by
    by_contra! h
    apply zero
    rw [Representation.character,Subsingleton.elim (ρ z) 0,map_zero]
  have co : (finrank ℂ W).Coprime s.card := by
    rw [size]
    exact (prime.coprime_iff_not_dvd.mpr d).symm.pow_right a
  obtain ⟨c,eq⟩ := vanish_or_scalar ρ s z mem co zero
  exfalso
  apply nc
  rw [Subgroup.mem_center_iff]
  intro x
  apply faithful ρ ne ⟨z,zero⟩
  rw [map_mul,map_mul,eq,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

/-- Burnside's conjugacy class argument. -/
theorem central {p a : ℕ} (prime : Nat.Prime p) {z : G}
    (hi : (Subgroup.centralizer ({z} : Set G)).index = p^a) : z ∈ Subgroup.center G := by
  by_contra nc
  have ne : z ≠ 1 := fun e => nc (e.symm ▸ (Subgroup.center G).one_mem)
  let s := (ConjClasses.mk z).carrier.toFinset
  have mem (x : G) : x ∈ s ↔ IsConj z x := by
    rw [Set.mem_toFinset,ConjClasses.mem_carrier_iff_mk_eq,eq_comm,
      ConjClasses.mk_eq_mk_iff_isConj]
  have size : s.card = p^a := by
    rw [← hi,Set.toFinset_card,ConjClasses.card_carrier,← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card,← Subgroup.nat_card_centralizer_nat_card_stabilizer]
    rw [← (Subgroup.centralizer ({z} : Set G)).index_mul_card,Nat.mul_div_cancel]
    exact Nat.card_pos
  obtain ⟨t,pt,eq⟩ := column ne
  have h := IsIntegral.sum (fun f : G → ℂ => (p:ℂ)⁻¹ * (f 1 * f z))
    (fun f hf => integral_term mem prime size nc (pt f hf).1 (pt f hf).2)
  rw [← Finset.mul_sum,eq_neg_of_add_eq_zero_left eq,mul_neg,mul_one] at h
  apply inv_not_integral prime
  simpa only [neg_neg] using h.neg


end Gillibert.Conjugacy
end
end

section
/-!
Directed cyclic layers in the sense of Maghsoudi, Marušič, Miraftab,
arXiv:2611.13415, Lemma 2.4. We work directly on a set with a group action.
The proof below shrinks the group by component potentials after removing
one orbit of arcs at a time.
-/

open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop}

/-- A directed graph with no sources or sinks whose underlying graph is connected. -/
structure Base (R : V → V → Prop) : Prop where
  out (x : V) : ∃ y, R x y
  back (y : V) : ∃ x, R x y
  linked (x y : V) : EqvGen R x y

def Stable (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop :=
  ∀ (g : G) {x y : V}, R x y → R (g • x) (g • y)

def Follows (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop :=
  ∀ {x y z : V}, R x y → R x z → ∃ g : G, g • y = z

def Semiregular (G V : Type) [Group G] [MulAction G V] : Prop :=
  ∀ g : G, ∀ x : V, g • x = x → ∀ y : V, g • y = y

structure Layers (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) : Prop
    extends Base R where
  stable : Stable G R
  follows : Follows G R

def Deterministic (R : V → V → Prop) : Prop :=
  ∀ {x y z : V}, R x y → R x z → y = z

/-- A spanning directed cycle contained in R, allowing one- and two-vertex cycles. -/
def Tour (R : V → V → Prop) : Prop :=
  ∃ T : V → V → Prop, T ≤ R ∧ Base T ∧ Deterministic T

theorem Tour.mono (h : Tour T) (sub : T ≤ R) : Tour R := by
  obtain ⟨U,ut,base,det⟩ := h
  exact ⟨U,ut.trans sub,base,det⟩

theorem equiv_of_arcs {W : Type} {S : W → W → Prop} (f : V → W)
    (h : ∀ {x y}, R x y → EqvGen S (f x) (f y)) {x y : V} (path : EqvGen R x y) :
    EqvGen S (f x) (f y) := by
  induction path with
  | rel x y e => exact h e
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem Stable.walk (h : Stable G R) (g : G) {x y : V} (path : EqvGen R x y) :
    EqvGen R (g • x) (g • y) :=
  equiv_of_arcs (g • ·) (fun {_ _} e => .rel _ _ (h g e)) path

theorem fix_iff (U : V → Prop) (h : ∀ {x y}, R x y → (U x ↔ U y))
    {x y : V} (w : EqvGen R x y) : U x ↔ U y := by
  induction w with
  | rel x y e => exact h e
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- A component stabilizer in a group preserving a relation. -/
def componentGroup (x : V) (h : Stable G R) : Subgroup G where
  carrier := {g | EqvGen R x (g • x)}
  one_mem' := by simpa using EqvGen.refl (r := R) x
  mul_mem' := by
    intro g k hg hk
    simpa [mul_smul] using EqvGen.trans _ _ _ hg (h.walk g hk)
  inv_mem' := by
    intro g hg
    simpa using EqvGen.symm _ _ (h.walk g⁻¹ hg)

theorem component_mem (x : V) (h : Stable G R) {g k : G}
    (eq : EqvGen R (g • x) (k • x)) : g⁻¹*k ∈ componentGroup x h := by
  change EqvGen R x ((g⁻¹*k) • x)
  simpa [mul_smul] using h.walk g⁻¹ eq

/-- Every component of a spanning subgraph with an outgoing arc at each
vertex meets every orbit of the original action. -/
theorem covers_components (h : Layers G R) (sub : T ≤ R) (stable : Stable G T)
    (out : ∀ x, ∃ y, T x y) (x y : V) : ∃ g : G, EqvGen T (g • x) y := by
  let U := fun z : V => ∃ g : G, EqvGen T (g • x) z
  have invariant (z : V) (k : G) : U z ↔ U (k • z) := by
    constructor
    · rintro ⟨g,e⟩
      exact ⟨k*g,by simpa [mul_smul] using stable.walk k e⟩
    · rintro ⟨g,e⟩
      exact ⟨k⁻¹*g,by simpa [mul_smul] using stable.walk k⁻¹ e⟩
  have steps : ∀ {a b : V}, R a b → (U a ↔ U b) := by
    intro a b e
    obtain ⟨c,f⟩ := out a
    obtain ⟨k,rfl⟩ := h.follows (sub a c f) e
    refine Iff.trans ?_ (invariant c k)
    exact ⟨fun ⟨g,t⟩ => ⟨g,.trans _ _ _ t (.rel _ _ f)⟩,
      fun ⟨g,t⟩ => ⟨g,.trans _ _ _ t (.symm _ _ (.rel _ _ f))⟩⟩
  exact (fix_iff U steps (h.linked x y)).mp ⟨1,by simpa using EqvGen.refl (r := T) x⟩

theorem linked_of_component_top (x : V) (h : Stable G R)
    (cover : ∀ y, ∃ g : G, EqvGen R (g • x) y)
    (full : componentGroup x h = ⊤) : ∀ a b, EqvGen R a b := by
  have all (y : V) : EqvGen R x y := by
    obtain ⟨g,t⟩ := cover y
    have hg : g ∈ componentGroup x h := full ▸ Subgroup.mem_top g
    exact .trans _ _ _ hg t
  exact fun a b => .trans _ _ _ (.symm _ _ (all a)) (all b)

end Gillibert.Two.Layer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {P W : Subgroup G} {p : ℕ}

def FixGenerated (W : Subgroup G) (V : Type) [MulAction G V] : Prop :=
  ∀ L : Subgroup G, (∀ g ∈ W, ∀ v : V, g • v = v → g ∈ L) → W ≤ L

theorem Semiregular.mono (h : Semiregular P V) (le : W ≤ P) : Semiregular W V :=
  fun g => h ⟨g,le g.2⟩

theorem semi_bot : Semiregular (⊥ : Subgroup G) V := by
  intro g _ _ v
  rw [Subgroup.smul_def,Subgroup.mem_bot.mp g.2,one_smul]

theorem semi_kernel (h : Semiregular P V) :
    Semiregular (P ⊔ (toPermHom G V).ker : Subgroup G) V := by
  intro g x e y
  rw [Subgroup.smul_def] at e ⊢
  obtain ⟨a,ha,b,hb,m⟩ := Subgroup.mem_sup_of_normal_right.mp g.2
  have trivial (z : V) : b • z = z := Equiv.ext_iff.mp (MonoidHom.mem_ker.mp hb) z
  rw [← m,mul_smul,trivial] at e ⊢
  exact h ⟨a,ha⟩ x e y

theorem power_witness {v : V} (n : ℕ) {g : G}
    (mem : g ∈ W) (fix : g • v = v) (bad : ∃ y : V, g • y ≠ y) (pow : g^(p^n) = 1) :
    ∃ w ∈ W, w • v = v ∧ (∃ y : V, w • y ≠ y) ∧ w^p ∈ (toPermHom G V).ker := by
  induction n generalizing g with
  | zero =>
    simp at pow
    obtain ⟨y,e⟩ := bad
    exact (e (by rw [pow,one_smul])).elim
  | succ n ih =>
    by_cases h : g^p ∈ (toPermHom G V).ker
    · exact ⟨g,mem,fix,bad,h⟩
    have fix' : g^p • v = v := mem_stabilizer_iff.mp ((stabilizer G v).pow_mem fix _)
    have bad' : ∃ y : V, g^p • y ≠ y := by
      by_contra! contra
      exact h (MonoidHom.mem_ker.mpr (Equiv.ext contra))
    rw [pow_succ',pow_mul] at pow
    exact ih (W.pow_mem mem _) fix' bad' pow

theorem central_step [Finite G] [Fact p.Prime] (gp : IsPGroup p P)
    (bad : ¬ Semiregular P V) :
    ∃ n : ℕ, ¬ Semiregular (P.lowerCentralSeries n) V ∧
      Semiregular (P.lowerCentralSeries (n+1)) V := by
  obtain ⟨m,e⟩ := (P.isNilpotent_iff_lowerCentralSeries).mp gp.isNilpotent
  have some : ∃ n, Semiregular (P.lowerCentralSeries n) V :=
    ⟨m,by rw [e]; exact semi_bot⟩
  have nz : Nat.find some ≠ 0 := by
    intro eq
    have h := Nat.find_spec some
    rw [eq,Subgroup.lowerCentralSeries_zero] at h
    exact bad h
  let n := Nat.find some - 1
  have hn : n + 1 = Nat.find some := Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)
  exact ⟨n,Nat.find_min some (show n < Nat.find some by omega),by rw [hn]; exact Nat.find_spec some⟩

theorem closure_powers {D : Subgroup G} [D.Normal] {u : G} (up : u^p ∈ D)
    (comm : ⁅Subgroup.normalClosure {u},Subgroup.normalClosure {u}⁆ ≤ D)
    (w : G) (hw : w ∈ Subgroup.normalClosure {u}) : w^p ∈ D := by
  let q := QuotientGroup.mk' D
  suffices q w ^ p = 1 by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [← QuotientGroup.mk'_apply D,map_pow]
    exact this
  change w ∈ Subgroup.closure (Group.conjugatesOfSet {u}) at hw
  induction hw using Subgroup.closure_induction with
  | one => simp
  | mem z hz =>
    obtain ⟨a,ha,e⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain ⟨g,rfl⟩ := isConj_iff.mp e
    rw [← map_pow,conj_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.Normal.conj_mem inferInstance _ up _)
  | mul x y hx hy ix iy =>
    have c : Commute (q x) (q y) := by
      rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (comm (Subgroup.commutator_mem_commutator hx hy))
    rw [map_mul,c.mul_pow,ix,iy,one_mul]
  | inv x _ ih => rw [map_inv,inv_pow,ih,inv_one]

/-- At the last obstructed step of the lower central series, take the
normal closure of a stabilizer element whose action has order p. -/
theorem exists_section [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (bad : ¬ Semiregular P V) :
    ∃ W D : Subgroup G, W.Normal ∧ W ≤ P ∧ ¬ Semiregular W V ∧ FixGenerated W V ∧
      D ≤ W ∧ Semiregular D V ∧ ⁅W,P⁆ ≤ D ∧ ∀ w ∈ W, w^p ∈ D := by
  obtain ⟨n,fail,ok⟩ := central_step gp bad
  let L := P.lowerCentralSeries n
  let U := P.lowerCentralSeries (n+1) ⊔ (toPermHom G V).ker
  have lp : L ≤ P := P.lowerCentralSeries_le_self n
  unfold Semiregular at fail
  push Not at fail
  obtain ⟨g,v,fix,y,move⟩ := fail
  obtain ⟨m,pow⟩ := gp ⟨g,lp g.2⟩
  obtain ⟨u,hu,uv,⟨z,uz⟩,up⟩ := power_witness (p := p) m g.2
    (show (g:G) • v = v from fix) ⟨y,move⟩ (congrArg P.subtype pow)
  let W := Subgroup.normalClosure {u}
  have uw : u ∈ W := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have wl : W ≤ L := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hu)
  have wp := wl.trans lp
  have cu : ⁅W,P⁆ ≤ U := (Subgroup.commutator_mono wl le_rfl).trans le_sup_left
  refine ⟨W,W ⊓ U,inferInstance,wp,fun h => uz (h ⟨u,uw⟩ v uv z),?_,inf_le_left,
    (semi_kernel ok).mono inf_le_right,le_inf (Subgroup.commutator_le_left _ _) cu,?_⟩
  · intro K k
    unfold W
    apply (Subgroup.closure_le _).mpr
    intro a ha
    have aw : a ∈ W := Subgroup.conjugatesOfSet_subset_normalClosure ha
    obtain ⟨b,hb,e⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp hb
    obtain ⟨x,rfl⟩ := isConj_iff.mp e
    apply k _ aw (x • v)
    simp only [mul_smul,inv_smul_smul,uv]
  · intro w hw
    exact ⟨W.pow_mem hw _,closure_powers
      (show u^p ∈ U from (show (toPermHom G V).ker ≤ U from le_sup_right) up)
      ((Subgroup.commutator_mono le_rfl wp).trans cu) w hw⟩

end Gillibert.Two.Layer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {P W N D : Subgroup G} {p : ℕ}

def Transitive (G V : Type) [Group G] [MulAction G V] : Prop :=
  ∀ x y : V, ∃ g : G, g • x = y

def AtMostTwo (P : Subgroup G) (V : Type) [MulAction G V] : Prop :=
  ∃ x y : V, ∀ z, z ∈ orbit P x ∨ z ∈ orbit P y

theorem Semiregular.card (h : Semiregular N V) (x y : V) :
    (orbit N x).ncard = (orbit N y).ncard := by
  have eq : stabilizer N x = stabilizer N y := by
    ext g
    rw [mem_stabilizer_iff,mem_stabilizer_iff]
    exact ⟨fun e => h g x e y,fun e => h g y e x⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_congr (orbitEquivQuotientStabilizer N x),
    Nat.card_congr (orbitEquivQuotientStabilizer N y),eq]

theorem normal_orbit [h : W.Normal] (g : G) (x : V) :
    (fun z : V => g • z) '' orbit W x = orbit W (g • x) := by
  ext y
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨⟨_,h.conj_mem _ w.2 g⟩,by simp [Subgroup.smul_def,mul_smul]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨⟨_,h.conj_mem' _ w.2 g⟩,rfl⟩,by simp [Subgroup.smul_def,mul_smul]⟩

theorem normal_card [W.Normal] (tr : Transitive G V) (x y : V) :
    (orbit W x).ncard = (orbit W y).ncard := by
  obtain ⟨g,rfl⟩ := tr x y
  rw [← normal_orbit]
  exact (Set.ncard_image_of_injective _ (fun _ _ h => smul_left_cancel g h)).symm

theorem orbit_sub (le : N ≤ W) (x : V) : orbit N x ⊆ orbit W x := by
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨n,le n.2⟩,rfl⟩

/-- N and the W-stabilizer of a vertex together. -/
def fiber (N W : Subgroup G) (x : V) := N ⊔ W ⊓ stabilizer G x

theorem fiber_smul [h : W.Normal] (comm : ⁅W,P⁆ ≤ N)
    (x : V) (g : P) : fiber N W (g • x) ≤ fiber N W x := by
  refine sup_le le_sup_left ?_
  rintro w ⟨hw,fix⟩
  have f : (g:G)⁻¹*w*g ∈ W ⊓ stabilizer G x := by
    refine ⟨h.conj_mem' _ hw _,mem_stabilizer_iff.mpr ?_⟩
    change w • ((g:G) • x) = (g:G) • x at fix
    rw [mul_smul,mul_smul,fix,inv_smul_smul]
  have c := comm (Subgroup.commutator_mem_commutator hw (P.inv_mem g.2))
  have m := (fiber N W x).mul_mem ((show N ≤ fiber N W x from le_sup_left) c)
    ((show W ⊓ stabilizer G x ≤ fiber N W x from le_sup_right) f)
  simpa [commutatorElement_def,mul_assoc] using m

theorem orbit_of_fiber (nw : N ≤ W) (norm : W ≤ Subgroup.normalizer (N : Set G))
    {x : V} (full : W ≤ fiber N W x) : orbit N x = orbit W x := by
  refine Set.Subset.antisymm (orbit_sub nw x) ?_
  rintro _ ⟨w,rfl⟩
  have m : (w:G) ∈ (↑(N ⊔ W ⊓ stabilizer G x) : Set G) := full w.2
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ (inf_le_left.trans norm)] at m
  obtain ⟨a,ha,b,hb,e⟩ := m
  refine ⟨⟨a,ha⟩,?_⟩
  have bx : b • x = x := hb.2
  change a • x = (w:G) • x
  change a*b = (w:G) at e
  rw [← e,mul_smul,bx]

theorem outside_two {U L : Subgroup G} (h : ¬ W ≤ U) (k : ¬ W ≤ L) :
    ∃ w ∈ W, w ∉ U ∧ w ∉ L := by
  obtain ⟨x,hx,xu⟩ := Set.not_subset.mp h
  obtain ⟨y,hy,yl⟩ := Set.not_subset.mp k
  by_cases xl : x ∈ L
  · by_cases yu : y ∈ U
    · exact ⟨x*y,W.mul_mem hx hy,fun e => xu ((U.mul_mem_cancel_right yu).mp e),
        fun e => yl ((L.mul_mem_cancel_left xl).mp e)⟩
    · exact ⟨y,hy,yu,yl⟩
  · exact ⟨x,hx,xu,xl⟩

theorem prime_step {U : Subgroup G} (hp : p.Prime) {w : G} (out : w ∉ U)
    (pow : w^p ∈ N) (le : N ≤ U) {i : ℕ} (wi : w^i ∈ U) : w^i ∈ N := by
  by_cases dvd : p ∣ i
  · obtain ⟨k,rfl⟩ := dvd
    rw [pow_mul]
    exact N.pow_mem pow _
  have cop := hp.coprime_iff_not_dvd.mpr dvd
  have e : (1:ℤ) = p * p.gcdA i + i * p.gcdB i := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  exfalso
  apply out
  have t := U.mul_mem (U.zpow_mem (le pow) (p.gcdA i)) (U.zpow_mem wi (p.gcdB i))
  rwa [← zpow_natCast w p,← zpow_natCast w i,← zpow_mul,← zpow_mul,← zpow_add,← e,zpow_one] at t

theorem enlarge_semi [Finite G] (hp : p.Prime) (semi : Semiregular N V)
    (nw : N ≤ W) (norm : W ≤ Subgroup.normalizer (N : Set G))
    {w : G} (hw : w ∈ W) (out : ∀ x : V, w ∉ fiber N W x) (pow : w^p ∈ N) :
    Semiregular (N ⊔ Subgroup.zpowers w : Subgroup G) V := by
  intro g x fix
  have gg : (g:G) ∈ W := (sup_le nw (Subgroup.zpowers_le.mpr hw)) g.2
  have gf : (g:G) ∈ fiber N W x := (show W ⊓ stabilizer G x ≤ fiber N W x from le_sup_right)
    ⟨gg,fix⟩
  have m : (g:G) ∈ (↑(N ⊔ Subgroup.zpowers w) : Set G) := g.2
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ ((Subgroup.zpowers_le.mpr hw).trans norm)] at m
  obtain ⟨a,ha,b,hb,e⟩ := m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hb)
  have nf : N ≤ fiber N W x := le_sup_left
  rw [← e] at gf
  have wi := ((fiber N W x).mul_mem_cancel_left (nf ha)).mp gf
  have gn : (g:G) ∈ N := e ▸ N.mul_mem ha (prime_step hp (out x) pow nf wi)
  exact semi ⟨g,gn⟩ x fix

/-- In a central elementary abelian section, at most two stabilizer images
of the same size admit a common complement. The preimage N acts
semiregularly and has the same orbits as W. -/
theorem common_subgroup [Finite G] [Finite V] [W.Normal] (hp : p.Prime)
    (tr : Transitive G V) (two : AtMostTwo P V) (wp : W ≤ P)
    (dw : D ≤ W) (sd : Semiregular D V) (comm : ⁅W,P⁆ ≤ D) (pow : ∀ w ∈ W, w^p ∈ D) :
    ∃ N : Subgroup G, N ≤ W ∧ Semiregular N V ∧ ∀ x : V, orbit N x = orbit W x := by
  let Good := fun A : Subgroup G => A ≤ W ∧ Semiregular A V
  have base : Good D := ⟨dw,sd⟩
  obtain ⟨N,dn,⟨nw,sn⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have cn := comm.trans dn
  have norm : W ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.le_normalizer_iff_commutator_le_left.mpr ((Subgroup.commutator_mono nw wp).trans cn)
  obtain ⟨x,y,cover⟩ := two
  have one : ∃ v : V, W ≤ fiber N W v := by
    by_contra! h
    obtain ⟨w,hw,hx,hy⟩ := outside_two (h x) (h y)
    have out (z : V) : w ∉ fiber N W z := by
      intro hz
      rcases cover z with ⟨g,rfl⟩ | ⟨g,rfl⟩
      · exact hx (fiber_smul cn x g hz)
      · exact hy (fiber_smul cn y g hz)
    have j : Good (N ⊔ Subgroup.zpowers w) :=
      ⟨sup_le nw (Subgroup.zpowers_le.mpr hw),enlarge_semi hp sn nw norm hw out (dn (pow w hw))⟩
    have le := max j le_sup_left
    exact hx ((show N ≤ fiber N W x from le_sup_left) ((Subgroup.zpowers_le.mp (le_sup_right.trans le))))
  obtain ⟨v,hv⟩ := one
  refine ⟨N,nw,sn,fun z => Set.eq_of_subset_of_ncard_le (orbit_sub nw z) ?_⟩
  rw [sn.card z v,normal_card (W := W) tr z v,orbit_of_fiber nw norm hv]

end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W : Subgroup G} {R : V → V → Prop} {q : V → Y}

structure Projection (W : Subgroup G) (q : V → Y) : Prop where
  onto : Function.Surjective q
  act (g : G) (x : V) : q (g • x) = g • q x
  fibers (x y : V) : q x = q y ↔ x ∈ orbit W y

theorem exists_projection (V : Type) [MulAction G V] (W : Subgroup G) [W.Normal] :
    ∃ (Y : Type) (_ : MulAction G Y) (q : V → Y), Projection W q := by
  let Q := orbitRel.Quotient W V
  let q : V → Q := Quotient.mk _
  have well (g : G) {x y : V} (h : orbitRel W V x y) :
      orbitRel W V (g • x) (g • y) := by
    apply orbitRel_apply.mpr
    rw [← normal_orbit]
    exact ⟨x,orbitRel_apply.mp h,rfl⟩
  let a : MulAction G Q := {
    smul := fun g => Quotient.map (g • ·) (fun _ _ h => well g h)
    one_smul := by
      intro x
      obtain ⟨v,rfl⟩ := Quotient.exists_rep x
      exact congrArg q (one_smul _ v)
    mul_smul := by
      intro g k x
      obtain ⟨v,rfl⟩ := Quotient.exists_rep x
      exact congrArg q (mul_smul g k v) }
  exact ⟨Q,a,q,Quotient.exists_rep,fun _ _ => rfl,fun _ _ => Quotient.eq.trans orbitRel_apply⟩

theorem Projection.card_lt [Finite V] (proj : Projection W q) (bad : ¬ Semiregular W V) :
    Nat.card Y < Nat.card V := by
  have le := Nat.card_le_card_of_surjective q proj.onto
  refine lt_of_le_of_ne le ?_
  intro h
  have bij := (Nat.bijective_iff_surjective_and_card q).mpr ⟨proj.onto,h.symm⟩
  exact bad (fun g _ _ y => bij.1 ((proj.fibers _ _).mpr ⟨g,rfl⟩))

theorem Projection.transitive (proj : Projection W q) (tr : Transitive G V) :
    Transitive G Y := by
  intro x y
  obtain ⟨a,rfl⟩ := proj.onto x
  obtain ⟨b,rfl⟩ := proj.onto y
  obtain ⟨g,rfl⟩ := tr a b
  exact ⟨g,(proj.act _ _).symm⟩

theorem Projection.two (proj : Projection W q) (two : AtMostTwo P V) : AtMostTwo P Y := by
  obtain ⟨a,b,t⟩ := two
  refine ⟨q a,q b,?_⟩
  intro z
  obtain ⟨v,rfl⟩ := proj.onto z
  rcases t v with ⟨g,rfl⟩|⟨g,rfl⟩
  · exact Or.inl ⟨g,(proj.act g _).symm⟩
  · exact Or.inr ⟨g,(proj.act g _).symm⟩

def imageRel (q : V → Y) (R : V → V → Prop) (x y : Y) : Prop :=
  ∃ a b : V, q a = x ∧ q b = y ∧ R a b

theorem Projection.image_stable (proj : Projection W q) (s : Stable G R) :
    Stable G (imageRel q R) := by
  rintro g _ _ ⟨a,b,rfl,rfl,e⟩
  exact ⟨g • a,g • b,proj.act _ _,proj.act _ _,s g e⟩

theorem Projection.quot_eq (proj : Projection W q) (g : W) (x : V) :
    q (g • x) = q x := (proj.fibers _ _).mpr ⟨g,rfl⟩

theorem Projection.preimage_out (proj : Projection W q) (s : Stable G R)
    {a : V} {z : Y} (e : imageRel q R (q a) z) : ∃ b, R a b ∧ q b = z := by
  obtain ⟨b,c,h,rfl,t⟩ := e
  obtain ⟨g,rfl⟩ := (proj.fibers _ _).mp h.symm
  exact ⟨g • c,s g t,proj.quot_eq g c⟩

theorem Projection.preimage_back (proj : Projection W q) (s : Stable G R)
    {b : V} {z : Y} (e : imageRel q R z (q b)) : ∃ a, R a b ∧ q a = z := by
  obtain ⟨a,c,rfl,h,t⟩ := e
  obtain ⟨g,rfl⟩ := (proj.fibers _ _).mp h.symm
  exact ⟨g • a,s g t,proj.quot_eq g a⟩

theorem Projection.image_base (proj : Projection W q) (h : Base R) : Base (imageRel q R) where
  out x := by
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,e⟩ := h.out a
    exact ⟨q b,a,b,rfl,rfl,e⟩
  back y := by
    obtain ⟨b,rfl⟩ := proj.onto y
    obtain ⟨a,e⟩ := h.back b
    exact ⟨q a,a,b,rfl,rfl,e⟩
  linked x y := by
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,rfl⟩ := proj.onto y
    exact equiv_of_arcs q (fun {u v} e => .rel _ _ ⟨u,v,rfl,rfl,e⟩) (h.linked a b)

theorem Projection.image_layers (proj : Projection W q) (s : Stable G R)
    (h : Layers P R) : Layers P (imageRel q R) where
  toBase := proj.image_base h.toBase
  stable := fun g => proj.image_stable s g.1
  follows := by
    intro x y z xy xz
    obtain ⟨a,rfl⟩ := proj.onto x
    obtain ⟨b,e,rfl⟩ := proj.preimage_out s xy
    obtain ⟨c,f,rfl⟩ := proj.preimage_out s xz
    obtain ⟨g,rfl⟩ := h.follows e f
    exact ⟨g,(proj.act g _).symm⟩

end Gillibert.Two.Layer
end

section
open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop} {x y : V}

def SameArc (G : Type) [Group G] [MulAction G V] (x y a b : V) : Prop :=
  ∃ g : G, g • x = a ∧ g • y = b

def eraseOrbit (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) (x y : V) :
    V → V → Prop := fun a b => R a b ∧ ¬ SameArc G x y a b

theorem SameArc.smul (g : G) {a b : V} (t : SameArc G x y a b) :
    SameArc G x y (g • a) (g • b) := by
  obtain ⟨k,rfl,rfl⟩ := t
  exact ⟨g*k,mul_smul _ _ _,mul_smul _ _ _⟩

theorem Semiregular.equal (h : Semiregular G V) {a b : G} {x : V} (e : a • x = b • x)
    (y : V) : a • y = b • y := by
  apply smul_left_cancel a⁻¹
  rw [inv_smul_smul,← mul_smul]
  exact (h _ x (by rw [mul_smul,← e,inv_smul_smul]) y).symm

theorem stable_erase (h : Stable G R) (x y : V) : Stable G (eraseOrbit G R x y) := by
  intro g a b e
  refine ⟨h g e.1,fun t => e.2 ?_⟩
  simpa using t.smul g⁻¹

theorem regular_erase (h : Layers G R) (free : Semiregular G V)
    (hy : R x y) {z : V} (hz : R x z) (ne : y ≠ z) :
    (∀ a, ∃ b, eraseOrbit G R x y a b) ∧ (∀ b, ∃ a, eraseOrbit G R x y a b) := by
  let T := eraseOrbit G R x y
  have stable := stable_erase h.stable x y
  have remain : T x z := by
    refine ⟨hz,?_⟩
    rintro ⟨g,e,f⟩
    exact ne ((free g x e y).symm.trans f)
  constructor
  · intro a
    obtain ⟨b,e⟩ := h.out a
    by_cases t : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := t
      exact ⟨g • z,stable g remain⟩
    · exact ⟨b,e,t⟩
  · intro b
    obtain ⟨a,e⟩ := h.back b
    by_cases t : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := t
      obtain ⟨k,hk⟩ := h.follows hz hy
      exact ⟨g • k • x,stable g (by simpa only [hk] using stable k remain)⟩
    · exact ⟨a,e,t⟩

theorem eq_of_arcs {W : Type} (f : V → W)
    (h : ∀ {a b}, T a b → f a = f b) {a b : V} (e : EqvGen T a b) : f a = f b := by
  induction e with
  | rel x y e => exact h e
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

/-- Descend the coloring by components to a quotient of the acting group. -/
theorem coloring (x : V) (s : Stable G T)
    (cover : ∀ y, ∃ g : G, EqvGen T (g • x) y)
    (M : Subgroup G) [M.Normal] (le : componentGroup x s ≤ M) :
    ∃ f : V → G ⧸ M, (∀ g : G, ∀ v, f (g • v) = (QuotientGroup.mk' M) g * f v) ∧
      ∀ a b, T a b → f a = f b := by
  choose t path using cover
  let q := QuotientGroup.mk' M
  refine ⟨fun y => q (t y),?_,?_⟩
  · intro g v
    rw [← map_mul]
    apply QuotientGroup.eq.mpr
    apply le
    apply component_mem
    exact .trans _ _ _ (path _) (.symm _ _ (by simpa [mul_smul] using s.walk g (path v)))
  · intro a b e
    apply QuotientGroup.eq.mpr
    apply le
    apply component_mem
    exact .trans _ _ _ (path a) (.trans _ _ _ (.rel _ _ e) (.symm _ _ (path b)))

theorem nonzero_jump (h : Base R) (x y : V) (M : Subgroup G) [M.Normal] (ne : M ≠ ⊤)
    (f : V → G ⧸ M) (act : ∀ g : G, ∀ v, f (g • v) = (QuotientGroup.mk' M) g * f v)
    (flat : ∀ a b, eraseOrbit G R x y a b → f a = f b) :
    f y * (f x)⁻¹ ≠ 1 := by
  intro eq
  have e : f y = f x := mul_inv_eq_one.mp eq
  have along : ∀ {a b}, R a b → f a = f b := by
    intro a b t
    by_cases omitE : SameArc G x y a b
    · obtain ⟨g,rfl,rfl⟩ := omitE
      rw [act,act,e]
    · exact flat _ _ ⟨t,omitE⟩
  apply ne
  apply top_unique
  intro g _
  have g1 := eq_of_arcs f along (h.linked (g • x) x)
  rw [act] at g1
  exact (QuotientGroup.eq_one_iff _).mp (mul_right_cancel (g1.trans (one_mul _).symm))

variable [Finite G] {p : ℕ} [Fact p.Prime]

omit [Finite G] in
theorem coatom_hom (gp : IsPGroup p G) (M : Subgroup G) [M.Normal] (co : IsCoatom M)
    (d : G ⧸ M) (ne : d ≠ 1) :
    ∃ f : (G ⧸ M) →* Multiplicative (ZMod p), f d = Multiplicative.ofAdd 1 := by
  let q := QuotientGroup.mk' M
  let L := (Subgroup.zpowers d).comap q
  have lt : M < L := by
    apply lt_of_le_of_ne
    · intro x hx
      change q x ∈ Subgroup.zpowers d
      rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact Subgroup.one_mem _
    · intro e
      obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective M d
      have xm : x ∈ M := by
        rw [e]
        change (QuotientGroup.mk' M) x ∈ Subgroup.zpowers d
        rw [hx]
        exact Subgroup.mem_zpowers _
      exact ne (hx.symm.trans ((QuotientGroup.eq_one_iff _).mpr xm))
  have gen : ∀ z, z ∈ Subgroup.zpowers d := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective M z
    exact (show x ∈ L by rw [co.2 _ lt]; trivial)
  have dvd : orderOf (Multiplicative.ofAdd (1 : ZMod p)) ∣ orderOf d := by
    change addOrderOf (1 : ZMod p) ∣ orderOf d
    rw [ZMod.addOrderOf_one]
    exact (gp.to_quotient M).dvd_orderOf ne
  exact ⟨monoidHomOfForallMemZpowers gen dvd,monoidHomOfForallMemZpowers_apply_gen gen dvd⟩

/-- In a minimal connected system, every removable orbit induces a potential
which increases by one exactly on that orbit. -/
theorem potential (gp : IsPGroup p G) (h : Layers G R) (x y : V)
    (out : ∀ a, ∃ b, eraseOrbit G R x y a b)
    (bad : ¬ ∀ a b, EqvGen (eraseOrbit G R x y) a b) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (f : V → ZMod p),
      (∀ g : G, ∀ v, f (g • v) = Multiplicative.toAdd (χ g) + f v) ∧
      ∀ a b, R a b → f b - f a = if SameArc G x y a b then 1 else 0 := by
  let T := eraseOrbit G R x y
  have s : Stable G T := stable_erase h.stable x y
  have cover := covers_components h (show T ≤ R from fun _ _ e => e.1) s out x
  have proper : componentGroup x s ≠ ⊤ := fun e => bad (linked_of_component_top x s cover e)
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left proper
  have : Group.IsNilpotent G := gp.isNilpotent
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  obtain ⟨c,act,flat⟩ := coloring x s cover M le
  have non := nonzero_jump h.toBase x y M co.1 c act flat
  obtain ⟨u,hu⟩ := coatom_hom gp M co _ non
  let χ := u.comp (QuotientGroup.mk' M)
  let f := fun v => Multiplicative.toAdd (u (c v))
  have a (g : G) (v : V) : f (g • v) = Multiplicative.toAdd (χ g) + f v := by
    unfold f
    rw [act,map_mul]
    rfl
  refine ⟨χ,f,a,?_⟩
  intro j k e
  split_ifs with same
  · obtain ⟨g,rfl,rfl⟩ := same
    rw [a,a,add_sub_add_left_eq_sub,sub_eq_add_neg]
    rw [map_mul,map_inv] at hu
    exact congrArg Multiplicative.toAdd hu
  · apply sub_eq_zero.mpr
    exact congrArg (fun z => Multiplicative.toAdd (u z)) (flat j k ⟨e,same⟩).symm

end Gillibert.Two.Layer
end

section
open scoped Classical
open Relation MulAction
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V] {R T : V → V → Prop}
    {x y : V} [Finite V] {p : ℕ} [Fact p.Prime]

/-- A potential with unit increment across one layer cannot be constant
on each layer. The sum of its increments around the quotient would be one. -/
theorem jump_not_invariant (h : Layers G R) (x : V)
    (f : V → ZMod p) (inc : ∀ a b, R a b → f b - f a = if a ∈ orbit G x then 1 else 0) :
    ¬ ∀ (g : G) (v : V), f (g • v) = f v := by
  intro inv
  let Q := Set.range (orbit G : V → Set V)
  let q := fun v : V => (⟨orbit G v,v,rfl⟩ : Q)
  have eq (a b : V) : q a = q b ↔ a ∈ orbit G b := by
    exact (Subtype.ext_iff.trans orbit_eq_iff)
  have sur : Function.Surjective q := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  choose r hr using (show ∀ z, ∃ v, q v = z from sur)
  choose u hu using h.out
  let next := fun z : Q => q (u (r z))
  have step (a b : V) (ab : R a b) : next (q a) = q b := by
    obtain ⟨g,e⟩ := mem_orbit_iff.mp ((eq _ _).mp (hr (q a)))
    have t : R (r (q a)) (g • b) := e ▸ h.stable g ab
    obtain ⟨k,d⟩ := h.follows t (hu (r (q a)))
    exact (eq _ _).mpr ⟨k*g,(mul_smul _ _ _).trans d⟩
  have onto : Function.Surjective next := by
    intro z
    obtain ⟨v,rfl⟩ := sur z
    obtain ⟨a,e⟩ := h.back v
    exact ⟨q a,step _ _ e⟩
  let nice := Equiv.ofBijective next ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  let F := fun z : Q => f (r z)
  have fq (v : V) : F (q v) = f v := by
    obtain ⟨g,e⟩ := mem_orbit_iff.mp ((eq _ _).mp (hr (q v)))
    exact (congrArg f e.symm).trans (inv g v)
  have one (z : Q) : F (nice z) - F z = if z = q x then 1 else 0 := by
    obtain ⟨v,rfl⟩ := sur z
    change F (next (q v)) - _ = _
    rw [step _ _ (hu v),fq,fq,inc _ _ (hu v)]
    simp only [eq]
  let _ := Fintype.ofFinite Q
  have bad : (0 : ZMod p) = 1 := by
    calc
      _ = ∑ z : Q, (F (nice z) - F z) := by
        rw [Finset.sum_sub_distrib,nice.sum_comp F,sub_self]
      _ = _ := by simp [one]
  exact zero_ne_one bad

variable [Finite G]

theorem sum_potentials (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V)
    (min : ∀ T : V → V → Prop, T ≤ R → Layers G T → R ≤ T)
    {z : V} (hy : R x y) (hz : R x z) (ne : y ≠ z) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (f : V → ZMod p),
      (∀ g : G, ∀ v, f (g • v) = Multiplicative.toAdd (χ g) + f v) ∧
      ∀ a b, R a b → f b - f a = if a ∈ orbit G x then 1 else 0 := by
  let A := {w : V // R x w}
  let _ := Fintype.ofFinite A
  have reg (w : A) :
      (∀ a, ∃ b, eraseOrbit G R x w a b) ∧ (∀ b, ∃ a, eraseOrbit G R x w a b) := by
    by_cases wy : (w:V) = y
    · exact regular_erase h free w.2 hz (wy ▸ ne)
    · exact regular_erase h free w.2 hy wy
  have bad (w : A) : ¬ ∀ a b, EqvGen (eraseOrbit G R x w) a b := by
    intro linked
    have le := min (eraseOrbit G R x w) (fun _ _ e => e.1)
      ⟨⟨(reg w).1,(reg w).2,linked⟩,stable_erase h.stable x w,
        fun {_ _ _} e d => h.follows e.1 d.1⟩
    exact (le x w w.2).2 ⟨1,one_smul _ _,one_smul _ _⟩
  have p' (w : A) := potential gp h x w (reg w).1 (bad w)
  choose χ f act inc using p'
  refine ⟨∏ w, χ w,fun v => ∑ w, f w v,?_,?_⟩
  · intro g v
    simp only [act,MonoidHom.finsetProd_apply,toAdd_prod,Finset.sum_add_distrib]
  · intro a b e
    rw [← Finset.sum_sub_distrib]
    simp_rw [fun w => inc w a b e]
    split_ifs with m
    · obtain ⟨g,rfl⟩ := mem_orbit_iff.mp m
      have ex : R x (g⁻¹ • b) := by simpa using h.stable g⁻¹ e
      let w : A := ⟨_,ex⟩
      have same : SameArc G x w (g • x) b := ⟨g,rfl,smul_inv_smul _ _⟩
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
      · exact if_pos same
      · intro t _ nt
        apply if_neg
        rintro ⟨k,d,u⟩
        rw [free.equal d t] at u
        exact nt (Subtype.ext ((smul_eq_iff_eq_inv_smul g).mp u))
    · apply Finset.sum_eq_zero
      intro t _
      exact if_neg (fun ⟨g,d,_⟩ => m ⟨g,d⟩)

theorem shrink (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V)
    (min : ∀ T : V → V → Prop, T ≤ R → Layers G T → R ≤ T)
    (bad : ¬ Deterministic R) : ∃ K : Subgroup G, K < ⊤ ∧ Layers K R := by
  unfold Deterministic at bad
  push Not at bad
  obtain ⟨x,y,z,hy,hz,ne⟩ := bad
  obtain ⟨χ,f,act,inc⟩ := sum_potentials gp h free min hy hz ne
  refine ⟨χ.ker,lt_top_iff_ne_top.mpr ?_,h.toBase,fun g => h.stable g.1,?_⟩
  · intro full
    apply jump_not_invariant h x f inc
    intro g v
    have m : χ g = 1 := MonoidHom.mem_ker.mp (full ▸ Subgroup.mem_top g)
    rw [act,m]
    exact zero_add _
  · intro a b c e d
    obtain ⟨g,rfl⟩ := h.follows e d
    have ef : f (g • b) = f b :=
      sub_left_inj.mp ((inc a _ d).trans (inc a b e).symm)
    have m : g ∈ χ.ker := by
      apply MonoidHom.mem_ker.mpr
      apply Multiplicative.toAdd.injective
      rw [act] at ef
      exact add_right_cancel (ef.trans (zero_add _).symm)
    exact ⟨⟨g,m⟩,rfl⟩

/-- Directed cyclic-layer theorem for p-groups. -/
theorem cyclic_layers {G : Type} [Group G] [Finite G] [MulAction G V] {R : V → V → Prop}
    (gp : IsPGroup p G) (h : Layers G R) (free : Semiregular G V) :
    Tour R := by
  let family := {T : V → V → Prop | T ≤ R ∧ Layers G T}
  obtain ⟨T,⟨sub,ht⟩,min⟩ := (Set.toFinite family).exists_minimal
    (show family.Nonempty from ⟨R,le_rfl,h⟩)
  by_cases det : Deterministic T
  · exact ⟨T,sub,ht.toBase,det⟩
  obtain ⟨K,lt,lay⟩ := shrink gp ht free
    (fun U ut hu => min ⟨ut.trans sub,hu⟩ ut) det
  have fk : Semiregular K V := fun g x e => free g x e
  exact (cyclic_layers (G := K) (R := T) (gp.to_subgroup K) lay fk).mono sub
termination_by Nat.card G
decreasing_by
  have le := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr lt)
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at le
  exact lt_of_lt_of_eq (show Nat.card K < Nat.card (⊤ : Subgroup G) from le) Subgroup.card_top


end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W N : Subgroup G} {R : V → V → Prop} {q : V → Y} {T : Y → Y → Prop}
    {p : ℕ}

/-- An invariant spanning relation that meets all W-orbits in every component
is connected when the W-stabilizers generate W. -/
theorem linked_of_generated [Finite G] [Group.IsNilpotent W]
    (s : Stable W R) (gen : FixGenerated W V) (x : V)
    (cover : ∀ y, ∃ g : W, EqvGen R (g • x) y) : ∀ a b, EqvGen R a b := by
  apply linked_of_component_top x s cover
  by_contra ne
  obtain ⟨M,co,le⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left ne
  have norm : Subgroup.normalizer (M : Set W) = ⊤ :=
    co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top)
  have gen' : W ≤ M.map W.subtype := by
    refine gen _ ?_
    intro g hg v fix
    let u : W := ⟨g,hg⟩
    obtain ⟨k,e⟩ := cover v
    have d : EqvGen R (u • k • x) v := by
      have uv : u • v = v := fix
      simpa only [uv] using s.walk u e
    have m : k⁻¹*(u*k) ∈ M := by
      apply le
      apply component_mem
      rw [mul_smul]
      exact .trans _ _ _ e (.symm _ _ d)
    have kn : k ∈ Subgroup.normalizer (M : Set W) := norm ▸ Subgroup.mem_top k
    have um : u ∈ M := by
      apply (Subgroup.mem_normalizer_iff''.mp kn _).mpr
      rwa [mul_assoc]
    exact Subgroup.mem_map.mpr ⟨u,um,rfl⟩
  apply co.1
  apply top_unique
  intro u _
  obtain ⟨v,hv,e⟩ := Subgroup.mem_map.mp (gen' u.2)
  exact (show v = u from Subtype.ext e) ▸ hv

def restrictRel (q : V → Y) (R : V → V → Prop) (T : Y → Y → Prop) (x y : V) : Prop :=
  R x y ∧ T (q x) (q y)

theorem Projection.restrict_stable (proj : Projection W q) (s : Stable G R) (T : Y → Y → Prop) :
    Stable W (restrictRel q R T) := by
  intro g a b e
  exact ⟨s g e.1,by rw [proj.quot_eq,proj.quot_eq];exact e.2⟩

theorem Projection.restrict_cover (proj : Projection W q) (s : Stable G R)
    (sub : T ≤ imageRel q R) (base : Base T) (x y : V) :
    ∃ g : W, EqvGen (restrictRel q R T) (g • x) y := by
  let L := restrictRel q R T
  have stable := proj.restrict_stable s T
  let U := fun z : Y => ∀ v, q v = z → ∃ g : W, EqvGen L (g • x) v
  have same {v : V} (t : ∃ g : W, EqvGen L (g • x) v) : U (q v) := by
    intro w e
    obtain ⟨k,rfl⟩ := (proj.fibers _ _).mp e
    obtain ⟨g,d⟩ := t
    exact ⟨k*g,by simpa [mul_smul] using stable.walk k d⟩
  have steps : ∀ {a b}, T a b → (U a ↔ U b) := by
    intro a b e
    obtain ⟨i,j,rfl,rfl,r⟩ := sub _ _ e
    have d : EqvGen L i j := .rel _ _ ⟨r,e⟩
    constructor
    · intro hi
      obtain ⟨g,t⟩ := hi i rfl
      exact same ⟨g,.trans _ _ _ t d⟩
    · intro hj
      obtain ⟨g,t⟩ := hj j rfl
      exact same ⟨g,.trans _ _ _ t (.symm _ _ d)⟩
  have start : U (q x) := same ⟨1,by simpa using EqvGen.refl (r := L) x⟩
  exact (fix_iff U steps (base.linked (q x) (q y))).mp start y rfl

theorem Projection.lift_tour [Finite V] [Finite G] [Fact p.Prime] (proj : Projection W q)
    (s : Stable G R) (gp : IsPGroup p W) (gen : FixGenerated W V)
    (nw : N ≤ W) (semi : Semiregular N V) (same : ∀ x : V, orbit N x = orbit W x)
    (tour : Tour (imageRel q R)) : Tour R := by
  obtain ⟨T,sub,base,det⟩ := tour
  have : Group.IsNilpotent W := gp.isNilpotent
  let L := restrictRel q R T
  have h : Layers N L := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro a
      obtain ⟨b,e⟩ := base.out (q a)
      obtain ⟨v,d,rfl⟩ := proj.preimage_out s (sub _ _ e)
      exact ⟨v,d,e⟩
    · intro b
      obtain ⟨a,e⟩ := base.back (q b)
      obtain ⟨u,d,rfl⟩ := proj.preimage_back s (sub _ _ e)
      exact ⟨u,d,e⟩
    · intro a b
      exact linked_of_generated (proj.restrict_stable s T) gen a
        (proj.restrict_cover s sub base a) a b
    · intro g a b e
      exact proj.restrict_stable s T ⟨g,nw g.2⟩ e
    · intro a b c e d
      have m := (proj.fibers _ _).mp (det d.2 e.2)
      rw [← same] at m
      exact mem_orbit_iff.mp m
  exact (cyclic_layers (gp.to_le nw) h semi).mono (fun _ _ e => e.1)

/-- At most two cyclic layers. A normal p-group may have nontrivial
stabilizers, provided its ambient symmetry group is transitive. -/
theorem two_layers {V : Type} [Finite V] [MulAction G V] {R : V → V → Prop}
    [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (tr : Transitive G V) (two : AtMostTwo P V) (s : Stable G R) (h : Layers P R) :
    Tour R := by
  by_cases free : Semiregular P V
  · exact cyclic_layers gp h free
  obtain ⟨W,D,norm,wp,bad,gen,dw,sd,comm,pow⟩ := exists_section gp free
  obtain ⟨N,nw,semi,same⟩ := common_subgroup (Fact.out : p.Prime) tr two wp dw sd comm pow
  obtain ⟨Y,act,q,proj⟩ := exists_projection V W
  have : Finite Y := Finite.of_surjective q proj.onto
  have tour := two_layers (V := Y) (R := imageRel q R) gp (proj.transitive tr) (proj.two two)
    (proj.image_stable s) (proj.image_layers s h)
  exact proj.lift_tour s (gp.to_le wp) gen nw semi same tour
termination_by Nat.card V
decreasing_by exact proj.card_lt bad


end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Layer

variable {V G : Type} [Group G] [MulAction G V]
    {H P N : Subgroup G} {R : V → V → Prop} {p n : ℕ}

theorem orbit_card (G : Type) [Group G] [MulAction G V] (x : V) :
    (orbit G x).ncard = (stabilizer G x).index := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (orbitEquivQuotientStabilizer G x),
    Subgroup.index_eq_card]

/-- Every Sylow p subgroup is transitive on each p-power orbit. -/
theorem sylow_orbit [Finite V] [Finite G] [Fact p.Prime] (P : Sylow p G) (x : V)
    (card : (orbit G x).ncard = p^n) : orbit (P : Subgroup G) x = orbit G x := by
  let Q : Subgroup G := P
  have div : (stabilizer G x).index ∣ Q.index * (stabilizer Q x).index := by
    let A := Q ⊓ stabilizer G x
    have e : (stabilizer Q x) = A.subgroupOf Q := by
      ext g
      exact ⟨fun h => ⟨g.2,h⟩,fun h => h.2⟩
    rw [mul_comm,e]
    change (stabilizer G x).index ∣ A.relIndex Q * Q.index
    rw [Subgroup.relIndex_mul_index (show A ≤ Q from inf_le_left)]
    exact Subgroup.index_dvd_of_le inf_le_right
  rw [← orbit_card,← orbit_card,card] at div
  have cop : (p^n).Coprime Q.index :=
    ((Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index).symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨g,rfl⟩
    exact ⟨g.1,rfl⟩
  · rw [card]
    have pos : 0 < (orbit Q x).ncard := by
      rw [← Nat.card_coe_set_eq]
      have : Nonempty (orbit Q x) := ⟨x,mem_orbit_self _⟩
      exact Nat.card_pos
    exact Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_left div)

theorem mapped_orbit (Q : Subgroup H) (x : V) :
    orbit (Q.map H.subtype) x = orbit Q x := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨a,ha,e⟩ := Subgroup.mem_map.mp g.2
    exact ⟨⟨a,ha⟩,congrArg (fun z : G => z • x) e⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,Subgroup.mem_map_of_mem H.subtype g.2⟩,rfl⟩

theorem transitive_normalizer [H.Normal] (tr : Transitive G V)
    (orbits : ∀ v : V, orbit P v = orbit H v)
    (frattini : Subgroup.normalizer (P : Set G) ⊔ H = ⊤) :
    Transitive (Subgroup.normalizer (P : Set G)) V := by
  intro x y
  obtain ⟨g,rfl⟩ := tr x y
  obtain ⟨k,hk,h,hh,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ Subgroup.normalizer (P : Set G) ⊔ H by rw [frattini];trivial)
  have m : h • x ∈ orbit P x := by rw [orbits]; exact ⟨⟨h,hh⟩,rfl⟩
  obtain ⟨u,hu⟩ := mem_orbit_iff.mp m
  exact ⟨⟨k*u,(Subgroup.normalizer (P : Set G)).mul_mem hk (Subgroup.le_normalizer u.2)⟩,
    by rw [Subgroup.smul_def,mul_smul,mul_smul];exact congrArg (k • ·) hu⟩

/-- A normal subgroup with one or two cyclic layers of common p-power
size can be replaced by a Sylow subgroup and its transitive normalizer. -/
theorem two_power_orbits [Finite V] [Finite G] [H.Normal] [Fact p.Prime]
    (tr : Transitive G V) (two : AtMostTwo H V) (s : Stable G R) (h : Layers H R)
    (card : ∀ x : V, (orbit H x).ncard = p^n) : Tour R := by
  let Q : Sylow p H := Classical.choice inferInstance
  let P := (Q : Subgroup H).map H.subtype
  let N := Subgroup.normalizer (P : Set G)
  let A := P.subgroupOf N
  have pn : P ≤ N := Subgroup.le_normalizer
  have : A.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (show N ≤ N from le_rfl)
  have gp : IsPGroup p A := (Q.isPGroup'.map H.subtype).comap_subtype
  have same (x : V) : orbit P x = orbit H x :=
    (mapped_orbit (Q : Subgroup H) x).trans (sylow_orbit Q x (card x))
  have an (x : V) : orbit A x = orbit H x := by
    rw [← mapped_orbit A x,Subgroup.map_subgroupOf_eq_of_le pn,same]
  have two' : AtMostTwo A V := by
    obtain ⟨x,y,t⟩ := two
    exact ⟨x,y,fun z => by rw [an,an];exact t z⟩
  have hn : Layers A R := by
    refine ⟨h.toBase,fun g => s g.1.1,?_⟩
    intro x y z e d
    apply mem_orbit_iff.mp
    rw [an]
    exact mem_orbit_iff.mpr (h.follows e d)
  exact two_layers gp (transitive_normalizer tr same Q.normalizer_sup_eq_top) two'
    (fun g => s g.1) hn


end Gillibert.Two.Layer
end

section
open scoped Classical
open MulAction Relation
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two.Layer

variable {V G A : Type} [Group G] [MulAction G V] {R : V → V → Prop} {c : V → A}

def Preservers (G : Type) [Group G] [MulAction G V] (c : V → A) : Subgroup G where
  carrier := {g | ∀ x : V, c (g • x) = c x}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul,hg,hh]
  inv_mem' := by
    intro g hg x
    exact (hg (g⁻¹ • x)).symm.trans (by rw [smul_inv_smul])

def TwoColors (c : V → A) : Prop :=
  ∀ x y z, c x ≠ c y → c x ≠ c z → c y = c z

theorem preserves_of_fixed (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    {g : G} {x : V} (fixed : c (g • x) = c x) : g ∈ Preservers G c := by
  let U := fun z => c (g • z) = c z
  have inv : ∀ {a b}, R a b → (U a ↔ U b) := by
    intro a b e
    constructor
    · intro fa
      exact two a (g • b) b (fun d => diff (s g e) (fa.trans d)) (diff e)
    · intro fb
      exact two b (g • a) a (fun d => (diff (s g e)).symm (fb.trans d)) (diff e).symm
  exact fun y => (fix_iff U inv (h.linked x y)).mp fixed

theorem preserves_equal (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    (g : G) {x y : V} (e : c x = c y) : c (g • x) = c (g • y) := by
  by_cases fix : g ∈ Preservers G c
  · exact (fix x).trans (e.trans (fix y).symm)
  have change (z : V) : c z ≠ c (g • z) :=
    fun m => fix (preserves_of_fixed s h diff two m.symm)
  exact two x _ _ (change x) (e ▸ change y)

theorem color_layers {p n : ℕ} [Fact p.Prime] [Finite V] [Finite G]
    (tr : Transitive G V) (s : Stable G R) (h : Base R)
    (diff : ∀ {a b}, R a b → c a ≠ c b) (two : TwoColors c)
    (x : V) (card : {v | c v = c x}.ncard = p^n) : Tour R := by
  let H := Preservers G c
  have : H.Normal := by
    constructor
    intro k hk g v
    rw [mul_smul,mul_smul]
    exact (preserves_equal s h diff two g (hk (g⁻¹ • v))).trans (by rw [smul_inv_smul])
  have fiber (v : V) : orbit H v = {w | c w = c v} := by
    ext w
    constructor
    · rintro ⟨g,rfl⟩
      exact g.2 v
    · intro e
      obtain ⟨g,rfl⟩ := tr v w
      exact ⟨⟨g,preserves_of_fixed s h diff two e⟩,rfl⟩
  have both : AtMostTwo H V := by
    obtain ⟨y,d⟩ := h.out x
    refine ⟨x,y,fun z => ?_⟩
    rw [fiber,fiber]
    by_cases zx : c z = c x
    · exact Or.inl zx
    · exact Or.inr (two x z y (Ne.symm zx) (diff d))
  refine two_power_orbits (p := p) (n := n) tr both s ⟨h,fun g => s g.1,?_⟩ ?_
  · intro a b d e f
    apply mem_orbit_iff.mp
    rw [fiber]
    exact two a d b (diff f) (diff e)
  · intro v
    rw [normal_card (W := H) tr v x,fiber,card]

theorem graph_base {Γ : SimpleGraph V} (hc : Γ.Connected)
    (out : ∀ x, ∃ y, Γ.Adj x y) : Base Γ.Adj where
  out := out
  back y := by
    obtain ⟨x,h⟩ := out y
    exact ⟨x,h.symm⟩
  linked x y := by
    have h := hc.preconnected x y
    rw [SimpleGraph.reachable_eq_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ e)

/-- Bipartite vertex-transitive graphs with p-power part size have a
directed tour in their symmetric orientation. -/
theorem bipartite_tour [Finite V] {Γ : SimpleGraph V}
    (hc : Γ.Connected) (vt : IsVertexTransitive Γ)
    (out : ∀ x, ∃ y, Γ.Adj x y)
    (diff : ∀ {a b}, Γ.Adj a b → c a ≠ c b) (two : TwoColors c)
    {p n : ℕ} (hp : p.Prime) (x : V) (card : {v | c v = c x}.ncard = p^n) :
    Tour Γ.Adj := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Γ ≃g Γ) := DFunLike.finite _
  exact color_layers (G := Γ ≃g Γ) vt
    (fun g {_ _} e => g.map_adj_iff.mpr e) (graph_base hc out) diff two x card


end Gillibert.Two.Layer
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} [Finite V] {R : V → V → Prop}

theorem Layer.Tour.permutation (tour : Layer.Tour R) (x : V) :
    ∃ f : V → V, (∀ v, R v (f v)) ∧ ∀ v, ∃ i : ℕ, f^[i] x = v := by
  obtain ⟨T,sub,base,det⟩ := tour
  choose f hf using base.out
  have bij : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    intro v
    obtain ⟨a,e⟩ := base.back v
    exact ⟨a,det (hf a) e⟩
  let U := {y : V | ∃ i : ℕ, f^[i] x = y}
  have step (a : V) (ha : a ∈ U) : f a ∈ U := by
    obtain ⟨i,rfl⟩ := ha
    exact ⟨i+1,Function.iterate_succ_apply' f _ x⟩
  let g : U → U := fun z => ⟨f z,step z z.2⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (bij (congrArg Subtype.val e))
  have inv : ∀ {a b}, T a b → (a ∈ U ↔ b ∈ U) := by
    intro a b e
    rw [det e (hf a)]
    refine ⟨step _ ,fun h => ?_⟩
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨f a,h⟩
    exact (show (z:V) = a from bij (congrArg Subtype.val hz)) ▸ z.2
  exact ⟨f,fun v => sub _ _ (hf v),
    fun v => (Layer.fix_iff (· ∈ U) inv (base.linked x v)).mp ⟨0,rfl⟩⟩

theorem Layer.Tour.path [DecidableEq V] {Γ : SimpleGraph V} (tour : Layer.Tour Γ.Adj) (x : V) :
    ∃ (u v : V) (q : Γ.Walk u v), q.IsHamiltonian := by
  obtain ⟨f,arcs,sur⟩ := tour.permutation x
  let e := fun i : ℕ => f^[i] x
  let n := Nat.card V
  have bij := orbit_bijective e sur (fun i j k h => by
    unfold e at *
    rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply,h]) rfl
  let l := (List.range n).map e
  have all (v : V) : v ∈ l := by
    obtain ⟨i,hi⟩ := bij.2 v
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr i.isLt,hi⟩
  refine path_of_order l (List.ne_nil_of_mem (all x)) ?_ ?_ all
  · unfold l
    rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i _
    change Γ.Adj (f^[i] x) (f^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact arcs _
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj eq
    exact congrArg Fin.val (bij.1 (a₁ := ⟨i,List.mem_range.mp hi⟩)
      (a₂ := ⟨j,List.mem_range.mp hj⟩) eq)

variable {G : Type} [Group G] {S : Set G}

theorem path_of_two_power_classes [Finite G]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have out (u : Vertex G S) : ∃ v, (gGraph G S).Adj u v := by
    obtain ⟨x,hx⟩ := pt_covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_pt u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_pt u.1 s x (h ▸ ne.symm)⟩
  have two : Layer.TwoColors (fun v : Vertex G S => v.1) := by
    intro x y z hy hz
    rcases all x.1 with e|e
    · exact ((all y.1).resolve_left (fun f => hy (e.trans f.symm))).trans
        ((all z.1).resolve_left (fun f => hz (e.trans f.symm))).symm
    · exact ((all y.1).resolve_right (fun f => hy (e.trans f.symm))).trans
        ((all z.1).resolve_right (fun f => hz (e.trans f.symm))).symm
  have size : {v : Vertex G S | v.1 = (point s 1).1}.ncard = p^n := by
    let A := {v : Vertex G S | v.1 = s}
    let f : Cycles (s:G) → A := fun u => ⟨⟨s,u⟩,rfl⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G)) (congrArg Subtype.val h),?_⟩
      rintro ⟨⟨u,c⟩,h⟩
      change u = s at h
      subst u
      exact ⟨c,rfl⟩
    change A.ncard = p^n
    rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),card]
  exact (Layer.bipartite_tour hc vt out (fun {_ _} h => h.1) two hp (point s 1) size).path
    (point s 1)


end Gillibert.Two
end

section
/-!
Symmetries of bipartite incidence graphs, with a transitive group on
oriented edges starting from either color.
-/

open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product

open Layer

variable {V G : Type} [Group G] [MulAction G V] {R : V → V → Prop} {c : V → Bool}

def VT (R : V → V → Prop) : Prop := ∀ a b, ∃ f : R ≃r R, f a = b

def nb (R : V → V → Prop) (x : V) := {y | R x y}

noncomputable def deg (R : V → V → Prop) (x : V) := (nb R x).ncard

noncomputable def overlap (R : V → V → Prop) (x y : V) := (nb R x ∩ nb R y).ncard

structure Incidence (G : Type) [Group G] [MulAction G V] (R : V → V → Prop)
    (c : V → Bool) : Prop where
  base : Base R
  sym : ∀ {a b}, R a b → R b a
  swap : ∀ {a b}, R a b → c b = !(c a)
  stable : Stable G R
  color : ∀ g : G, ∀ a, c (g • a) = c a
  arcs : ∀ {a b x y}, R a b → R x y → c a = c x → ∃ g : G, g • a = x ∧ g • b = y

theorem overlap_self (R : V → V → Prop) (x : V) : overlap R x x = deg R x := by
  simp [overlap,deg]

theorem overlap_comm (R : V → V → Prop) (x y : V) : overlap R x y = overlap R y x := by
  rw [overlap,overlap,Set.inter_comm]

theorem overlap_le [Finite V] (R : V → V → Prop) (x y : V) : overlap R x y ≤ deg R x :=
  Set.ncard_mono Set.inter_subset_left

theorem overlap_map (f : R ≃r R) (x y : V) :
    overlap R (f x) (f y) = overlap R x y := by
  have eq : nb R (f x) ∩ nb R (f y) = f '' (nb R x ∩ nb R y) := by
    ext z
    obtain ⟨a,rfl⟩ := f.surjective z
    constructor
    · exact fun ⟨u,v⟩ => ⟨a,⟨f.map_rel_iff.mp u,f.map_rel_iff.mp v⟩,rfl⟩
    · rintro ⟨b,⟨u,v⟩,e⟩
      have ba := f.injective e
      subst b
      exact ⟨f.map_rel_iff.mpr u,f.map_rel_iff.mpr v⟩
  exact congrArg Set.ncard eq |>.trans (Set.ncard_image_of_injective _ f.injective)

theorem deg_map (f : R ≃r R) (x : V) : deg R (f x) = deg R x := by
  simpa only [overlap_self] using overlap_map f x x

theorem Incidence.act (h : Incidence G R c) (g : G) : ∀ {a b}, R (g • a) (g • b) ↔ R a b :=
  fun {_ _} => ⟨fun e => by simpa using h.stable g⁻¹ e,h.stable g⟩

noncomputable def Incidence.iso (h : Incidence G R c) (g : G) : R ≃r R where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := h.act g

theorem Incidence.orbit_eq (h : Incidence G R c) (x : V) :
    orbit G x = {v | c v = c x} := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    exact h.color _ _
  · intro e
    obtain ⟨y,a⟩ := h.base.out x
    obtain ⟨w,b⟩ := h.base.out v
    obtain ⟨g,r,_⟩ := h.arcs a b (Eq.symm e)
    exact ⟨g,r⟩

theorem Incidence.deg_dvd (h : Incidence G R c) (x : V) : deg R x ∣ Nat.card G := by
  obtain ⟨y,e⟩ := h.base.out x
  have eq : nb R x = orbit (stabilizer G x) y := by
    ext z
    constructor
    · intro t
      obtain ⟨g,a,b⟩ := h.arcs e t rfl
      exact ⟨⟨g,a⟩,b⟩
    · rintro ⟨g,rfl⟩
      have fix : (g:G) • x = x := g.2
      have m := h.stable g.1 e
      rw [fix] at m
      exact m
  rw [deg,eq,orbit_card]
  exact (Subgroup.index_dvd_card _).trans ((stabilizer G x).card_subgroup_dvd_card)

theorem Incidence.layer_dvd (h : Incidence G R c) (x : V) :
    {v | c v = c x}.ncard ∣ Nat.card G := by
  rw [← h.orbit_eq x,orbit_card]
  exact Subgroup.index_dvd_card _

theorem Incidence.deg_eq (h : Incidence G R c) {x y : V} (e : c x = c y) :
    deg R x = deg R y := by
  obtain ⟨g,rfl⟩ := (show y ∈ orbit G x by rw [h.orbit_eq];exact e.symm)
  exact (deg_map (h.iso g) x).symm

theorem Incidence.overlap_color [Finite V] (h : Incidence G R c)
    {x y : V} (pos : 0 < overlap R x y) : c x = c y := by
  obtain ⟨z,hx,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  exact (h.swap (h.sym hx)).trans (h.swap (h.sym hy)).symm

theorem Incidence.deg_pos [Finite V] (h : Incidence G R c) (x : V) : 0 < deg R x :=
  (Set.ncard_pos (Set.toFinite _)).mpr (h.base.out x)

theorem Incidence.overlap_eq [Finite V] (h : Incidence G R c)
    {x y : V} (e : overlap R x y = deg R x) : nb R x = nb R y := by
  have same := h.overlap_color (e.symm ▸ h.deg_pos x)
  have incl : nb R x ∩ nb R y = nb R x :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left e.ge
  exact Set.eq_of_subset_of_ncard_le
    (by rw [← incl];exact Set.inter_subset_right) (h.deg_eq same).ge

theorem Incidence.power_tour [Finite V] (h : Incidence G R c) (vt : VT R)
    {p n : ℕ} (hp : p.Prime) (x : V) (size : {v | c v = c x}.ncard = p^n) : Tour R := by
  have : Finite (R ≃r R) := DFunLike.finite _
  have : Fact p.Prime := ⟨hp⟩
  refine color_layers (G := R ≃r R) vt (fun f {_ _} e => f.map_rel_iff.mpr e)
    h.base ?_ ?_ x size
  · intro a b e
    rw [h.swap e]
    cases c a <;> decide
  · intro a b d
    cases c a <;> cases c b <;> cases c d <;> decide

end Gillibert.Two.Product
end

section
/-!
Orient the quotient cycle of four equal orbits.  All edges lie over that
cycle, so passing to the directed relation preserves connectivity.
-/

open scoped Classical
open MulAction Relation
namespace Gillibert.Two.Product
open Layer

variable {V G : Type} [Group G] [MulAction G V] {P : Subgroup G}
    {R : V → V → Prop} {c : V → Bool} {m : ℕ}

namespace Incidence

def arrows (R : V → V → Prop) (A : Set V) := {e : V × V | e.1 ∈ A ∧ R e.1 e.2}

theorem arrows_card [Finite V] (vt : VT R) (A : Set V) (x : V) :
    (arrows R A).ncard = A.ncard * deg R x := by
  let f : (Σ a : A, nb R a) → arrows R A :=
    fun z => ⟨(z.1,z.2),z.1.2,z.2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨v,hv⟩,⟨w,hw⟩⟩ t
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (v,w) from congrArg Subtype.val t)
      rfl
    · rintro ⟨⟨a,b⟩,ha,hb⟩
      exact ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,rfl⟩
  let _ := Fintype.ofFinite A
  have reg (a : A) : Nat.card (nb R a) = deg R x := by
    obtain ⟨u,t⟩ := vt x a
    rw [Nat.card_coe_set_eq,← t]
    exact deg_map u x
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sigma]
  simp_rw [reg]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem equal_neighbors [Finite V] (h : Incidence G R c) (vt : VT R)
    {A B : Set V} (eq : A.ncard = B.ncard) (closed : ∀ a ∈ A, ∀ b, R a b → b ∈ B)
    {x y : V} (bx : x ∈ B) (xy : R x y) : y ∈ A := by
  let f := Prod.swap (α := V) (β := V)
  have incl : f '' arrows R A ⊆ arrows R B := by
    rintro _ ⟨⟨a,b⟩,⟨ha,e⟩,rfl⟩
    exact ⟨closed a ha b e,h.sym e⟩
  have full : f '' arrows R A = arrows R B := by
    apply Set.eq_of_subset_of_ncard_le incl
    have inj : Function.Injective f := fun _ _ he => by simpa [f] using congrArg Prod.swap he
    rw [Set.ncard_image_of_injective _ inj,arrows_card vt A x,arrows_card vt B x,eq]
  obtain ⟨⟨a,b⟩,⟨ha,_⟩,e⟩ := (show (x,y) ∈ f '' arrows R A by rw [full];exact ⟨bx,xy⟩)
  exact (show a = y from congrArg Prod.snd e) ▸ ha

theorem color_orbit (h : Incidence G R c) {a b : V} (m : b ∈ orbit P a) : c b = c a := by
  obtain ⟨g,rfl⟩ := m
  exact h.color g a

theorem fork [Finite V] (h : Incidence G R c) (vt : VT R)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x y : V) (xy : R x y) :
    ∃ z, R x z ∧ z ∉ orbit P y := by
  by_contra! no
  let A := orbit P x
  let B := orbit P y
  have closed (a : V) (ha : a ∈ A) (b : V) (ab : R a b) : b ∈ B := by
    obtain ⟨g,rfl⟩ := ha
    have t : R x ((g:G)⁻¹ • b) := by simpa [Subgroup.smul_def] using h.stable (g:G)⁻¹ ab
    obtain ⟨k,e⟩ := no _ t
    change k • y = _ at e
    exact ⟨g*k,(mul_smul g k y).trans ((congrArg (g • ·) e).trans (smul_inv_smul (g:G) b))⟩
  have eq : A.ncard = B.ncard := (size x).trans (size y).symm
  let U := fun a => a ∈ A ∨ a ∈ B
  have go {a b : V} (ab : R a b) : U a → U b := by
    rintro (ha|ha)
    · exact Or.inr (closed a ha b ab)
    · exact Or.inl (h.equal_neighbors vt eq closed ha ab)
  have incl : {v | c v = c x} ⊆ A := by
    intro v hv
    rcases (fix_iff U (fun {_ _} e => ⟨go e,go (h.sym e)⟩) (h.base.linked x v)).mp
      (.inl (mem_orbit_self _)) with t|t
    · exact t
    · have bad : c x = !(c x) := hv.symm.trans ((h.color_orbit t).trans (h.swap xy))
      exact (show ∀ z : Bool, z ≠ !z by decide) (c x) bad |>.elim
  have pos : 0 < (orbit P x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  have le := Set.ncard_mono incl
  rw [layer,show A = orbit P x from rfl,size] at le
  rw [size] at pos
  omega

theorem split_layer [Finite V] (h : Incidence G R c)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m)
    {x y : V} (col : c x = c y) (ne : y ∉ orbit P x) :
    orbit P x ∪ orbit P y = {v | c v = c x} := by
  have disj : Disjoint (orbit P x) (orbit P y) := by
    refine Set.disjoint_left.mpr ?_
    intro z zx zy
    exact ne (orbit_eq_iff.mp ((orbit_eq_iff.mpr zy).symm.trans (orbit_eq_iff.mpr zx)))
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro a (ax|ay)
    · exact h.color_orbit ax
    · exact (h.color_orbit ay).trans col.symm
  · rw [layer,Set.ncard_union_eq disj,size,size,two_mul]

theorem label [Finite V] (h : Incidence G R c)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x : V) :
    ∃ b : V → Bool, ∀ a z, c a = c z → (b a = b z ↔ z ∈ orbit P a) := by
  obtain ⟨y,e⟩ := h.base.out x
  have repr (i : Bool) : ∃ v, c v = i := by
    by_cases q : c x = i
    · exact ⟨x,q⟩
    · refine ⟨y,(h.swap e).trans ?_⟩
      revert q
      cases c x <;> cases i <;> decide
  choose r hr using repr
  refine ⟨fun a => decide (a ∈ orbit P (r (c a))),?_⟩
  intro a z col
  rw [decide_eq_decide,← col]
  constructor
  · intro equiv
    by_cases m : a ∈ orbit P (r (c a))
    · exact orbit_eq_iff.mp ((orbit_eq_iff.mpr (equiv.mp m)).trans (orbit_eq_iff.mpr m).symm)
    have full := h.split_layer layer size (hr (c a)) m
    have mem : z ∈ orbit P (r (c a)) ∪ orbit P a := by
      rw [full]
      exact col.symm.trans (hr _).symm
    exact mem.resolve_left (fun e => m (equiv.mpr e))
  · intro za
    exact ⟨fun ha => orbit_eq_iff.mp ((orbit_eq_iff.mpr za).trans (orbit_eq_iff.mpr ha)),
      fun hz => orbit_eq_iff.mp ((orbit_eq_iff.mpr za).symm.trans (orbit_eq_iff.mpr hz))⟩

theorem four_layers [Finite V] (h : Incidence G R c) (vt : VT R)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x : V) :
    ∃ L, L ≤ R ∧ Layers P L := by
  obtain ⟨b,hb⟩ := h.label layer size x
  let L := fun a z => R a z ∧ b z = (b a ^^ c a)
  have orient {a z : V} (e : R a z) : L z a ↔ ¬ L a z := by
    simp only [L,e,h.sym e,true_and,h.swap e]
    cases c a <;> cases b a <;> cases b z <;> decide
  have both (a : V) : (∃ z, L a z) ∧ (∃ z, L z a) := by
    obtain ⟨u,eu⟩ := h.base.out a
    obtain ⟨v,ev,no⟩ := h.fork vt layer size a u eu
    have diff : b u ≠ b v := fun eq => no ((hb u v
      ((h.swap eu).trans (h.swap ev).symm)).mp eq)
    by_cases q : b u = (b a ^^ c a)
    · exact ⟨⟨u,eu,q⟩,v,(orient ev).mpr (fun t => diff (q.trans t.2.symm))⟩
    · refine ⟨⟨v,ev,?_⟩,u,(orient eu).mpr (fun t => q t.2)⟩
      revert q diff
      cases b u <;> cases b v <;> cases b a ^^ c a <;> decide
  refine ⟨L,fun _ _ e => e.1,⟨fun a => (both a).1,fun a => (both a).2,?_⟩,?_,?_⟩
  · intro a z
    have go {u v : V} (e : R u v) : EqvGen L u v := by
      by_cases eo : L u v
      · exact .rel _ _ eo
      · exact .symm _ _ (.rel _ _ ((orient e).mpr eo))
    exact equiv_of_arcs id go (h.base.linked a z)
  · intro g a z e
    have gc (w : V) : c (g • w) = c w := h.color g w
    have gb (w : V) : b (g • w) = b w := (hb _ _ (gc w)).mpr (mem_orbit_smul _ _)
    exact ⟨h.stable g e.1,by rw [gb,gb,gc];exact e.2⟩
  · intro a u v e f
    exact mem_orbit_iff.mp ((hb u v ((h.swap e.1).trans (h.swap f.1).symm)).mp
      (e.2.trans f.2.symm))

theorem four_tour [Finite V] [Finite G] (h : Incidence G R c) (vt : VT R)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit P a).ncard = m) (x : V)
    {p : ℕ} [Fact p.Prime] (gp : IsPGroup p P) (free : Semiregular P V) : Tour R := by
  obtain ⟨L,le,hl⟩ := h.four_layers vt layer size x
  exact (cyclic_layers gp hl free).mono le

end Incidence
end Gillibert.Two.Product
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G}

namespace Product

/-- Left action by inverse right translations on the coset vertices. -/
local instance rightAction : MulAction G (Vertex G S) where
  smul g v := ⟨v.1,Quotient.map (· * g⁻¹) (by
    intro x y he
    apply QuotientGroup.rightRel_apply.mpr
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp he) v.2⟩
  one_smul := by
    rintro ⟨s,u⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep u
    change point s (x * (1:G)⁻¹) = point s x
    rw [inv_one,mul_one]
  mul_smul := by
    rintro g k ⟨s,u⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep u
    change point s (x * (g*k)⁻¹) = point s (x * k⁻¹ * g⁻¹)
    rw [mul_inv_rev,mul_assoc]



theorem point_right (g : G) (s : S) (x : G) :
    g • point s x = point s (x*g⁻¹) := rfl

theorem right_of_tag {g : G} {a b : Vertex G S} {x y : G}
    (hx : Quotient.mk _ x = a.2) (hy : Quotient.mk _ y = b.2)
    (eq : a.1 = b.1) (move : x * g⁻¹ = y) : g • a = b := by
  have ha := (Core.pt_rep_iff a x).mpr hx
  have hb := (Core.pt_rep_iff b y).mpr hy
  exact (congrArg (g • ·) ha.symm).trans (by rw [point_right,move,eq,hb])

theorem incidence_of_pair (hc : (gGraph G S).Connected)
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) :
    Incidence G (gGraph G S).Adj (fun v => decide (v.1 = s)) := by
  let c := fun v : Vertex G S => decide (v.1 = s)
  have out (u : Vertex G S) : ∃ v, (gGraph G S).Adj u v := by
    obtain ⟨x,hx⟩ := pt_covers u
    rcases all u.1 with h|h
    · exact ⟨point t x,hx ▸ adj_pt u.1 t x (h ▸ ne)⟩
    · exact ⟨point s x,hx ▸ adj_pt u.1 s x (h ▸ ne.symm)⟩
  have same (a b : Vertex G S) (e : c a = c b) : a.1 = b.1 := by
    rcases all a.1 with h|h <;> rcases all b.1 with k|k <;> simp [c,h,k,ne.symm] at e ⊢
  have swap {a b : Vertex G S} (e : (gGraph G S).Adj a b) : c b = !(c a) := by
    have d := e.1
    rcases all a.1 with h|h <;> rcases all b.1 with k|k <;> simp [c,h,k,ne.symm] at d ⊢
  refine ⟨Layer.graph_base hc out,fun {_ _} e => e.symm,swap,?_,fun _ _ => rfl,?_⟩
  · rintro g a b ⟨d,x,hx,kx⟩
    have map (v : Vertex G S) (e : Quotient.mk _ x = v.2) :
        g • v = point v.1 (x*g⁻¹) :=
      (congrArg (g • ·) ((Core.pt_rep_iff v x).mpr e).symm).trans (point_right _ _ _)
    rw [map a hx,map b kx]
    exact adj_pt _ _ _ d
  · intro a b v w ab vw col
    change c a = c v at col
    have col' : c b = c w := by rw [swap ab,swap vw,col]
    obtain ⟨_,x,hx,kx⟩ := ab
    obtain ⟨_,y,hy,ky⟩ := vw
    let g := y⁻¹*x
    have move : x*g⁻¹ = y := by simp [g]
    exact ⟨g,right_of_tag hx hy (same a v col) move,right_of_tag kx ky (same b w col') move⟩

theorem vt_of_graph {V : Type} {Γ : SimpleGraph V} (vt : IsVertexTransitive Γ) :
    VT Γ.Adj := by
  intro a b
  obtain ⟨f,h⟩ := vt a b
  exact ⟨⟨f.toEquiv,fun {_ _} => f.map_adj_iff⟩,h⟩

end Product

end Gillibert.Two
end

section
open scoped Classical
open MulAction Relation
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

open Layer

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {S : Set G}

theorem Product.Incidence.double_tour [Finite V] [Finite G]
    (h : Product.Incidence G R c) (vt : Product.VT R) (x : V)
    {p n d : ℕ} (hp : p.Prime) (cop : ¬ p ∣ d)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*p^n)
    (size : Nat.card G = 2*p^n*d) : Tour R := by
  have : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  have dvd : p^n ∣ Nat.card G := by rw [size]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨P,cp⟩ := Sylow.exists_subgroup_card_pow_prime p dvd
  have stab (a : V) : Nat.card (stabilizer G a) = d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*p^n by positivity)
    rw [← size,← layer a,← h.orbit_eq,orbit_card,Subgroup.index_mul_card]
  have bot (a : V) : stabilizer P a = ⊥ := by
    have disj : Disjoint P (stabilizer G a) := Subgroup.disjoint_of_coprime_natCard
      (by rw [cp,stab];exact (hp.coprime_pow_of_not_dvd cop).symm)
    apply bot_unique
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    have t : g.val ∈ P ⊓ stabilizer G a := ⟨g.2,hg⟩
    rwa [disjoint_iff.mp disj,Subgroup.mem_bot] at t
  have free : Semiregular P V := by
    intro g a fix b
    have t : g ∈ stabilizer P a := fix
    rw [bot,Subgroup.mem_bot] at t
    rw [t,one_smul]
  have small (a : V) : (orbit P a).ncard = p^n := by
    rw [orbit_card,bot,Subgroup.index_bot,cp]
  exact h.four_tour vt layer small x (IsPGroup.of_card cp) free

theorem path_of_two_double_classes [Finite G]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    {p n : ℕ} (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = 2*p^n)
    (cop : ¬ p ∣ orderOf (s:G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let : MulAction G (Vertex G S) := Product.rightAction
  have : Finite (Vertex G S) := finite_vertex
  have h := Product.incidence_of_pair hc s t ne all
  have layers (a : Vertex G S) :
      {v : Vertex G S | decide (v.1 = s) = decide (a.1 = s)}.ncard = 2*p^n := by
    let A := {v : Vertex G S | v.1 = a.1}
    have eq : {v : Vertex G S | decide (v.1 = s) = decide (a.1 = s)} = A := by
      ext v
      change decide (v.1 = s) = decide (a.1 = s) ↔ v.1 = a.1
      rcases all v.1 with h|h <;> rcases all a.1 with k|k <;> simp [h,k,ne,ne.symm]
    let f : Cycles (a.1:G) → A := fun u => ⟨⟨a.1,u⟩,rfl⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G)) (congrArg Subtype.val h),?_⟩
      rintro ⟨⟨u,v⟩,h⟩
      change u = a.1 at h
      subst u
      exact ⟨v,rfl⟩
    rw [eq,← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f bij),
      ← General.equal_classes vt s a.1,card]
  have size := (General.classes_mul_order (s:G)).symm
  rw [card] at size
  exact (h.double_tour (Product.vt_of_graph vt) (point s 1) hp cop layers size).path (point s 1)


end Gillibert.Two
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


def seed (p : ℕ) (G V : Type) [Group G] [MulAction G V] : Subgroup G :=
  Subgroup.closure {a : G | a^p = 1 ∧ ∃ x : V, a • x = x}

theorem mem_seed {a : G} {x : V} (pow : a^p = 1) (fix : a • x = x) :
    a ∈ seed p G V := Subgroup.subset_closure ⟨pow,x,fix⟩

theorem seed_generated : FixGenerated (seed p G V) V := by
  intro L h
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨pow,x,fix⟩
  exact h a (mem_seed pow fix) x fix

theorem map_seed {F : MulAut G} {σ : V → V} (act : ∀ g v, σ (g • v) = F g • σ v)
    {a : G} (ha : a ∈ seed p G V) : F a ∈ seed p G V := by
  suffices seed p G V ≤ (seed p G V).comap F.toMonoidHom from this ha
  apply (Subgroup.closure_le _).mpr
  rintro b ⟨pwr,x,eq⟩
  apply mem_seed (x := σ x) (show (F b) ^ p = 1 by rw [← map_pow,pwr,map_one])
  rw [← act,eq]

instance seed_normal : (seed p G V).Normal where
  conj_mem a ha g := map_seed (F := MulAut.conj g) (σ := (g • ·))
    (fun k v => by simp [MulAut.conj_apply,mul_smul]) ha

theorem index_equation (P : Subgroup G) (x : V) :
    (orbit P x).ncard * P.index = P.relIndex (stabilizer G x) * (orbit G x).ncard := by
  rw [orbit_card,orbit_card,← Subgroup.inf_relIndex_right]
  have eq : stabilizer P x = (P ⊓ stabilizer G x).subgroupOf P := by
    ext g
    exact ⟨fun h => ⟨g.2,h⟩,fun h => h.2⟩
  rw [eq,Subgroup.relIndex_mul_index inf_le_right]
  exact Subgroup.relIndex_mul_index inf_le_left

section
variable [Finite G] [Finite V] [Fact p.Prime] (A : Sylow p G)
    (odd : 2 < p)
include odd

theorem sylow_size (x : V) (size : (orbit G x).ncard = 2*p^n) :
    (orbit (A : Subgroup G) x).ncard = p^n := by
  let P : Subgroup G := A
  have hp := (Fact.out : p.Prime)
  have pos := hp.pos
  have eq := index_equation P x
  rw [size] at eq
  have dvd : p^n ∣ (orbit P x).ncard :=
    ((hp.coprime_pow_of_not_dvd A.not_dvd_index).symm).dvd_of_dvd_mul_right
      (eq.symm ▸ (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  have sub : orbit P x ⊆ orbit G x := by rintro _ ⟨g,rfl⟩; exact ⟨g.1,rfl⟩
  have le := (Set.ncard_mono sub).trans size.le
  obtain ⟨k,card⟩ := A.isPGroup'.card_orbit x
  rw [Nat.card_coe_set_eq] at card
  change (orbit P x).ncard = p^k at card
  rw [card] at le dvd ⊢
  have kn : k ≤ n := by
    by_contra! contra
    have big : p^(n+1) ≤ p^k := Nat.pow_le_pow_right hp.pos contra
    rw [pow_succ'] at big
    exact (not_lt.mpr (big.trans le)) (Nat.mul_lt_mul_of_pos_right odd (by positivity))
  exact le_antisymm (Nat.pow_le_pow_right hp.pos kn) (Nat.le_of_dvd (by positivity) dvd)

theorem local_coprime (x : V) (size : (orbit G x).ncard = 2*p^n) :
    p.Coprime ((A : Subgroup G).relIndex (stabilizer G x)) := by
  let P : Subgroup G := A
  have eq := index_equation P x
  rw [sylow_size A odd x size,size,mul_comm (p^n),← mul_assoc] at eq
  have pos := (Fact.out : p.Prime).pos
  have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr A.not_dvd_index
  rw [Nat.eq_of_mul_eq_mul_right (show 0 < p^n by positivity) eq] at cop
  exact (Nat.coprime_mul_iff_right.mp cop).1

theorem seed_le (size : ∀ x : V, (orbit G x).ncard = 2*p^n)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) :
    seed p G V ≤ (A : Subgroup G) := by
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨pwr,x,fix⟩
  let H := stabilizer G x
  let B := (A : Subgroup G).subgroupOf H
  let g : H := ⟨a,fix⟩
  let : IsCyclic H := cyc x
  let : IsMulCommutative H := IsCyclic.isMulCommutative
  let : B.Normal := Subgroup.normal_of_isMulCommutative B
  let q := QuotientGroup.mk' B
  have hp : q g ^ p = 1 := by rw [← map_pow,show g^p = 1 from Subtype.ext pwr,map_one]
  have hi : q g ^ B.index = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (B.pow_index_mem g)
  have he := pow_gcd_eq_one.mpr ⟨hp,hi⟩
  have cop : p.Coprime B.index := local_coprime A odd x (size x)
  rw [cop.gcd_eq_one,pow_one] at he
  change g ∈ B
  exact (QuotientGroup.eq_one_iff g).mp he
end

end
end Gillibert.Transfer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


def Linear (W : Subgroup G) (f : G → ZMod p) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, f (a*b) = f a + f b

def Invar (W P : Subgroup G) (f : G → ZMod p) : Prop :=
  ∀ g ∈ P, ∀ a ∈ W, f (g * a * g⁻¹) = f a

def Detect (f : G → ZMod p) (x : V) : Prop :=
  ∃ a : G, a ^ p = 1 ∧ a • x = x ∧ f a ≠ 0

theorem Invar.act {f : G → ZMod p} (inv : Invar (seed p G V) P f) {x y : V}
    (lit : Detect f x) (mem : y ∈ orbit P x) : Detect f y := by
  obtain ⟨g,rfl⟩ := mem
  obtain ⟨a,pow,fix,val⟩ := lit
  refine ⟨g.val*a*g.val⁻¹,by rw [conj_pow,pow]; simp,?_,?_⟩
  · simp [mul_smul,Subgroup.smul_def,fix]
  · rwa [inv _ g.2 _ (mem_seed pow fix)]

theorem exists_invar [Finite G] [Fact p.Prime] (gp : IsPGroup p P)
    (le : seed p G V ≤ P) (ne : seed p G V ≠ ⊥) :
    ∃ f : G → ZMod p, Linear (seed p G V) f ∧ Invar (seed p G V) P f ∧
      ∃ x : V, Detect f x := by
  let W := seed p G V
  have wp : W ≤ P := le
  have proper : (⁅W,P⁆ : Subgroup G).subgroupOf W ≠ ⊤ := by
    intro eq
    have sub : W ≤ ⁅W,P⁆ := fun a ha =>
      (show (⟨a,ha⟩ : W) ∈ (⁅W,P⁆ : Subgroup G).subgroupOf W by rw [eq];trivial)
    have all (i : ℕ) : W ≤ P.lowerCentralSeries i := by
      induction i with
      | zero => exact wp
      | succ i ih => exact sub.trans (Subgroup.commutator_mono ih le_rfl)
    obtain ⟨m,hm⟩ := (P.isNilpotent_iff_lowerCentralSeries).mp gp.isNilpotent
    exact ne (bot_unique ((all m).trans hm.le))
  obtain ⟨M,co,cm⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left proper
  have gw := gp.of_injective (Subgroup.inclusion wp) (Subgroup.inclusion_injective wp)
  have : Group.IsNilpotent W := gw.isNilpotent
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (co.2 _ (Group.normalizerCondition_of_isNilpotent M co.lt_top))
  have witness : ∃ a : G, a^p = 1 ∧ (∃ x : V, a • x = x) ∧ a ∉ M.map W.subtype := by
    by_contra! h
    have incl : W ≤ M.map W.subtype := by
      apply (Subgroup.closure_le _).mpr
      exact fun a ha => h a ha.1 ha.2
    apply co.1
    apply top_unique
    intro u _
    obtain ⟨v,hv,e⟩ := Subgroup.mem_map.mp (incl u.2)
    exact (show v = u from Subtype.ext e) ▸ hv
  obtain ⟨a,pow,⟨x,fix⟩,bad⟩ := witness
  let b : W := ⟨a,mem_seed pow fix⟩
  have e : (QuotientGroup.mk' M) b ≠ 1 :=
    fun h => bad (Subgroup.mem_map.mpr ⟨b,(QuotientGroup.eq_one_iff _).mp h,rfl⟩)
  obtain ⟨u,hu⟩ := coatom_hom gw M co _ e
  let ψ := u.comp (QuotientGroup.mk' M)
  let f (z : G) : ZMod p := if hz : z ∈ W then (ψ ⟨z,hz⟩).toAdd else 0
  have eval (z : G) (hz : z ∈ W) : f z = (ψ ⟨z,hz⟩).toAdd := dif_pos hz
  have lin : Linear W f := by
    intro r hr s hs
    rw [eval _ (W.mul_mem hr hs),eval r hr,eval s hs]
    exact congrArg Multiplicative.toAdd (map_mul ψ ⟨r,hr⟩ ⟨s,hs⟩)
  refine ⟨f,lin,?_,x,a,pow,fix,?_⟩
  · intro g hg z hz
    have zz := Subgroup.Normal.conj_mem (show W.Normal from inferInstance) z hz g
    have cd : z * (g * z * g⁻¹)⁻¹ ∈ ⁅W,P⁆ := by
      simpa only [commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc] using
        (Subgroup.commutator_mem_commutator (show z ∈ W from hz) hg)
    let w : W := ⟨z,hz⟩
    let r : W := ⟨_,zz⟩
    have m : w*r⁻¹ ∈ M := cm cd
    have one : ψ (w*r⁻¹) = 1 := by
      change u ((QuotientGroup.mk' M) (w*r⁻¹)) = 1
      rw [show (QuotientGroup.mk' M) (w*r⁻¹) = 1 from (QuotientGroup.eq_one_iff _).mpr m,map_one]
    rw [map_mul,map_inv,mul_inv_eq_one] at one
    rw [eval _ zz,eval z hz]
    exact congrArg Multiplicative.toAdd one.symm
  · rw [eval a b.2]
    change (u ((QuotientGroup.mk' M) b)).toAdd ≠ 0
    rw [hu]
    exact one_ne_zero

end
end Gillibert.Transfer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


def term (P : Subgroup G) (f : G → ZMod p) (a : G) (z : G ⧸ P) :=
    f (z.out⁻¹ * a * z.out)

variable {f : G → ZMod p}

theorem inv_conj [W.Normal] {a : G} (ha : a ∈ W) (g : G) : g⁻¹ * a * g ∈ W := by
  simpa only [inv_inv] using (Subgroup.Normal.conj_mem (show W.Normal from inferInstance) a ha g⁻¹)

theorem term_mk [W.Normal] (inv : Invar W P f) {a : G} (ha : a ∈ W) (g : G) :
    term P f a (QuotientGroup.mk g) = f (g⁻¹*a*g) := by
  let z : G ⧸ P := QuotientGroup.mk g
  have e : (QuotientGroup.mk z.out : G ⧸ P) = QuotientGroup.mk g := Quotient.out_eq z
  have m := QuotientGroup.eq.mp e
  have t := inv _ m _ (inv_conj ha g)
  convert t using 2
  unfold term
  change f (z.out⁻¹ * a * z.out) = _
  congr 1
  group

variable [Finite G]

def trace (P : Subgroup G) (f : G → ZMod p) (a : G) : ZMod p :=
  let _ := Fintype.ofFinite (G ⧸ P)
  ∑ z : G ⧸ P, term P f a z

theorem trace_linear [W.Normal] (lin : Linear W f) : Linear W (trace P f) := by
  intro a ha b hb
  let _ := Fintype.ofFinite (G ⧸ P)
  unfold trace
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  unfold term
  rw [show z.out⁻¹ * (a*b) * z.out = (z.out⁻¹*a*z.out)*(z.out⁻¹*b*z.out) by group]
  exact lin _ (inv_conj ha _) _ (inv_conj hb _)

theorem trace_invar [W.Normal] (inv : Invar W P f) : Invar W ⊤ (trace P f) := by
  intro g _ a ha
  have hm := Subgroup.Normal.conj_mem (show W.Normal from inferInstance) a ha g
  let _ := Fintype.ofFinite (G ⧸ P)
  unfold trace
  dsimp only
  let e : Equiv.Perm (G ⧸ P) := MulAction.toPerm g⁻¹
  rw [← Equiv.sum_comp e (term P f a)]
  apply Finset.sum_congr rfl
  intro z _
  induction z using QuotientGroup.induction_on with
  | _ k =>
    rw [term_mk inv hm]
    change _ = term P f a (QuotientGroup.mk (g⁻¹ * k))
    rw [term_mk inv ha]
    congr 1
    group

theorem trace_at [Fact p.Prime] {x : V} (inv : Invar (seed p G V) P f)
    (cyc : IsCyclic (stabilizer G x)) (cop : p.Coprime (P.relIndex (stabilizer G x)))
    (lit : Detect f x) (dark : ∀ g : G, g⁻¹ • x ∉ orbit P x → ¬ Detect f (g⁻¹ • x)) :
    Detect (trace P f) x := by
  let H := stabilizer G x
  let z₀ : G ⧸ P := QuotientGroup.mk 1
  let T := orbit H z₀
  have stab : stabilizer H z₀ = P.subgroupOf H := by
    ext g
    change (g:G) ∈ stabilizer G (QuotientGroup.mk (s := P) 1) ↔ (g:G) ∈ P
    rw [stabilizer_quotient]
  have count : ¬ p ∣ T.ncard := by
    rw [orbit_card,stab]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp cop
  obtain ⟨a,pow,fix,val⟩ := lit
  refine ⟨a,pow,fix,?_⟩
  have ha := mem_seed pow fix
  have summand (z : G ⧸ P) : term P f a z = if z ∈ T then f a else 0 := by
    split
    · rename_i ht
      obtain ⟨h,rfl⟩ := ht
      change term P f a (QuotientGroup.mk (h.val*1)) = f a
      rw [mul_one,term_mk inv ha]
      let : CommGroup H := IsCyclic.commGroup
      have e : h.val⁻¹ * a * h.val = a :=
        congrArg H.subtype (show h⁻¹ * (⟨a,fix⟩ : H) * h = ⟨a,fix⟩ by
          rw [mul_comm h⁻¹,mul_assoc,inv_mul_cancel,mul_one])
      rw [e]
    · rename_i notmem
      induction z using QuotientGroup.induction_on with
      | _ g =>
        rw [term_mk inv ha]
        have d : g⁻¹ • x ∉ orbit P x := by
          rintro ⟨u,eu⟩
          apply notmem
          have hg : g*u.val ∈ H := by
            change (g*u.val) • x = x
            rw [mul_smul,show u.val • x = _ from eu,smul_inv_smul]
          refine ⟨⟨_,hg⟩,?_⟩
          change (QuotientGroup.mk (g*u.val*1) : G ⧸ P) = QuotientGroup.mk g
          apply Eq.symm
          apply QuotientGroup.eq.mpr
          simp
        by_contra v
        apply dark g d
        refine ⟨_,?_,?_,v⟩
        · simpa only [inv_inv] using (show (g⁻¹*a*(g⁻¹)⁻¹)^p = 1 by rw [conj_pow,pow]; simp)
        · simp [mul_smul,fix]
  let _ := Fintype.ofFinite (G ⧸ P)
  unfold trace
  dsimp only
  simp_rw [summand]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have card : (Finset.univ.filter (fun z => z ∈ T)).card = T.ncard := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext
    simp
  rw [card]
  exact mul_ne_zero (fun e => count ((ZMod.natCast_eq_zero_iff _ _).mp e)) val

end
end Gillibert.Transfer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


def Paired (G : Type) [Group G] [MulAction G V] (R : V → V → Prop) (c : V → Bool) : Prop :=
  ∃ (F : MulAut G) (σ : R ≃r R), (∀ g v, σ (g • v) = F g • σ v) ∧ (∀ v, c (σ v) = !c v)

theorem Paired.align (h : Product.Incidence G R c) (sym : Paired G R c) (a b : V) :
    ∃ (F : MulAut G) (σ : R ≃r R), (∀ g v, σ (g • v) = F g • σ v) ∧ σ a = b := by
  have move (x : V) (e : c x = c b) : ∃ g : G, g • x = b := by
    apply mem_orbit_iff.mp
    rw [h.orbit_eq]
    exact e.symm
  by_cases e : c a = c b
  · obtain ⟨g,eg⟩ := move a e
    refine ⟨MulAut.conj g,h.iso g,?_,eg⟩
    intro k v
    change g • k • v = _ • g • v
    simp [MulAut.conj_apply,mul_smul]
  obtain ⟨F,σ,act,swap⟩ := sym
  obtain ⟨g,eg⟩ := move (σ a) (by rw [swap]; cases hh : c a <;> cases hj : c b <;> simp_all)
  refine ⟨F.trans (MulAut.conj g),σ.trans (h.iso g),?_,eg⟩
  intro k v
  change g • σ (k • v) = MulAut.conj g (F k) • g • σ v
  simp [MulAut.conj_apply,mul_smul,act]

theorem Paired.vt (h : Product.Incidence G R c) (sym : Paired G R c) : Product.VT R := by
  intro a b
  obtain ⟨_,σ,_,e⟩ := sym.align h a b
  exact ⟨σ,e⟩

theorem reverse_act {F : MulAut G} {σ : R ≃r R} (act : ∀ g v, σ (g • v) = F g • σ v)
    (g : G) (v : V) : σ.symm (g • v) = F.symm g • σ.symm v := by
  apply σ.injective
  simp [act]

theorem detect_both (sym : Paired G R c) {f : G → ZMod p}
    (lin : Linear (seed p G V) f) (some : ∃ x : V, Detect f x)
    (uni : ∀ x y, c x = c y → Detect f x → Detect f y) :
    ∃ ψ : G → ZMod p, Linear (seed p G V) ψ ∧ ∀ x : V, Detect ψ x := by
  by_cases e : ∀ x : V, Detect f x
  · exact ⟨f,lin,e⟩
  push Not at e
  obtain ⟨y,d⟩ := e
  obtain ⟨x,l⟩ := some
  obtain ⟨F,σ,act,swap⟩ := sym
  have diff : c x ≠ c y := fun e => d (uni _ _ e l)
  have dark (v : V) (e : c v = c y) (a : G) (pow : a^p = 1) (fix : a • v = v) : f a = 0 := by
    by_contra ne
    exact d (uni v y e ⟨a,pow,fix,ne⟩)
  let ψ := fun a => f a + f (F a)
  refine ⟨ψ,?_,?_⟩
  · intro a ha b hb
    unfold ψ
    rw [lin a ha b hb,map_mul,lin _ (map_seed act ha) _ (map_seed act hb)]
    abel
  intro z
  by_cases yes : c x = c z
  · obtain ⟨a,pow,fix,nz⟩ := uni _ _ yes l
    refine ⟨a,pow,fix,?_⟩
    have e : c (σ z) = c y := by rw [swap,← yes]; cases hh : c x <;> cases hj : c y <;> simp_all
    unfold ψ
    rwa [dark _ e (F a) (by rw [← map_pow,pow,map_one]) (by rw [← act,fix]),add_zero]
  · have eq : c z = c y := by cases hh : c x <;> cases hj : c y <;> cases hk : c z <;> simp_all
    have yes' : c x = c (σ z) := by rw [swap,eq]; cases hh : c x <;> cases hj : c y <;> simp_all
    obtain ⟨a,pow,fix,nz⟩ := uni _ _ yes' l
    have pw : (F.symm a)^p = 1 := by rw [← map_pow,pow,map_one]
    have fx : F.symm a • z = z := by apply σ.injective; simpa [act] using fix
    refine ⟨F.symm a,pw,fx,?_⟩
    unfold ψ
    rwa [dark _ eq _ pw fx,zero_add,MulEquiv.apply_symm_apply]

theorem all_detect [Finite G] [Finite V] [Fact p.Prime] (odd : 2 < p)
    (h : Product.Incidence G R c) (sym : Paired G R c)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (size : ∀ x : V, (orbit G x).ncard = 2*p^n)
    (ne : seed p G V ≠ ⊥) :
    ∃ ψ : G → ZMod p, Linear (seed p G V) ψ ∧ ∀ x : V, Detect ψ x := by
  let A : Sylow p G := Classical.choice inferInstance
  let P : Subgroup G := A
  obtain ⟨f,lin,inv,some⟩ := exists_invar A.isPGroup' (seed_le A odd size cyc) ne
  by_cases uni : ∀ x y, c x = c y → Detect f x → Detect f y
  · exact detect_both sym lin some uni
  push Not at uni
  obtain ⟨x,y,col,l,d⟩ := uni
  have layer (a : V) : {v | c v = c a}.ncard = 2*p^n := by rw [← h.orbit_eq,size]
  have lt (a : V) : (orbit P a).ncard = p^n := sylow_size A odd a (size a)
  have no : y ∉ orbit P x := fun m => d (inv.act l m)
  have dark (g : G) (ng : g⁻¹ • x ∉ orbit P x) : ¬Detect f (g⁻¹ • x) := by
    have sub : g⁻¹ • x ∈ orbit P x ∪ orbit P y := by
      rw [h.split_layer layer lt col no]
      exact h.color _ _
    have mem : y ∈ orbit P (g⁻¹ • x) := orbit_eq_iff.mp (orbit_eq_iff.mpr (sub.resolve_left ng)).symm
    exact fun lit => d (inv.act lit mem)
  have pos := trace_at inv (cyc x) (local_coprime A odd x (size x)) l dark
  refine detect_both sym (trace_linear lin) ⟨x,pos⟩ ?_
  intro u v e lu
  apply (trace_invar inv).act lu
  have m : v ∈ orbit G u := by rw [h.orbit_eq]; exact e.symm
  obtain ⟨g,rfl⟩ := m
  exact ⟨⟨g,trivial⟩,rfl⟩

end
end Gillibert.Transfer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


theorem mem_of_pow_card [Finite G] {K A : Subgroup G} [IsCyclic A] (ka : K ≤ A)
    {x : G} (hx : x ∈ A) (pow : x ^ Nat.card K = 1) : x ∈ K := by
  let _ := Fintype.ofFinite A
  let R := Finset.univ.filter (fun y : A => y ^ Nat.card K = 1)
  have incl (z : K) : (⟨z.val,ka z.property⟩ : A) ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext ?_⟩
    exact congrArg (fun q : K => q.val) (pow_card_eq_one' (x := z))
  let f (z : K) : ↥R := ⟨_,incl z⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥R => z.val.val) h)
  have le : Nat.card ↥R ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective f inj) le⟩).2
  obtain ⟨y,hy⟩ := surj ⟨⟨x,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext pow⟩⟩
  exact (show y.val = x from congrArg (fun z : ↥R => z.val.val) hy) ▸ y.2

variable {f : G → ZMod p}

theorem Linear.one (lin : Linear W f) : f 1 = 0 := by
  have t := lin _ W.one_mem _ W.one_mem
  rwa [one_mul,eq_comm,add_eq_left] at t

theorem Linear.powers (lin : Linear W f) {a : G} (ha : a ∈ W) (m : ℕ) :
    f (a ^ m) = m * f a := by
  induction m with
  | zero => simp [lin.one]
  | succ n ih =>
    rw [pow_succ,lin _ (W.pow_mem ha n) _ ha,ih,Nat.cast_succ,add_mul,one_mul]

def kernel (lin : Linear W f) : Subgroup G where
  carrier := {a | a ∈ W ∧ f a = 0}
  one_mem' := ⟨W.one_mem,lin.one⟩
  mul_mem' := by
    rintro a b ⟨ha,e⟩ ⟨hb,d⟩
    exact ⟨W.mul_mem ha hb,by rw [lin a ha b hb,e,d,zero_add]⟩
  inv_mem' := by
    rintro a ⟨ha,e⟩
    refine ⟨W.inv_mem ha,?_⟩
    have eq := lin a ha _ (W.inv_mem ha)
    rwa [mul_inv_cancel,lin.one,e,zero_add,eq_comm] at eq

theorem kernel_sub (lin : Linear W f) : kernel lin ≤ W := fun _ h => h.1

theorem kernel_semi [Finite G] [Fact p.Prime] (lin : Linear W f)
    (det : ∀ x : V, Detect f x) (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (gp : IsPGroup p W) :
    Semiregular (kernel lin) V := by
  intro g x fix y
  let K := kernel lin ⊓ stabilizer G x
  have gk : g.val ∈ K := ⟨g.2,fix⟩
  by_cases e : g.val = 1
  · rw [Subgroup.smul_def,e,one_smul]
  have sub : K ≤ W := inf_le_left.trans (kernel_sub lin)
  have pgroup := gp.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)
  let t : K := ⟨_,gk⟩
  have nz : t ≠ 1 := fun h => e (congrArg K.subtype h)
  obtain ⟨m,hm⟩ := (pgroup.dvd_orderOf nz).trans (orderOf_dvd_natCard t)
  obtain ⟨a,pow,ax,v⟩ := det x
  have ak : a ∈ K := mem_of_pow_card (A := stabilizer G x) inf_le_right ax
    (by rw [hm,pow_mul,pow,one_pow])
  exact (v ak.1.2).elim

theorem kernel_same [Fact p.Prime] (lin : Linear (seed p G V) f)
    (det : ∀ x : V, Detect f x) (x : V) :
    orbit (kernel lin) x = orbit (seed p G V) x := by
  let W := seed p G V
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,g.property.1⟩,rfl⟩
  rintro ⟨g,rfl⟩
  obtain ⟨a,pow,fix,val⟩ := det x
  let m := (-f g / f a).val
  have ha := mem_seed pow fix
  have mem : g.val * a ^ m ∈ kernel lin := by
    refine ⟨W.mul_mem g.2 (W.pow_mem ha _),?_⟩
    rw [lin _ g.2 _ (W.pow_mem ha _),lin.powers ha]
    unfold m
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ val,add_neg_cancel]
  have e : (a^m) • x = x := mem_stabilizer_iff.mp ((stabilizer G x).pow_mem fix m)
  exact ⟨⟨_,mem⟩,by change (g.val * a ^ m) • x = g.val • x; rw [mul_smul,e]⟩

theorem lift [Finite G] [Finite V] [Fact p.Prime] (odd : 2 < p)
    (h : Product.Incidence G R c) (sym : Paired G R c)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (size : ∀ x : V, (orbit G x).ncard = 2*p^n)
    (ne : seed p G V ≠ ⊥) {Y : Type} [MulAction G Y] {q : V → Y}
    (proj : Projection (seed p G V) q) (tour : Tour (imageRel q R)) : Tour R := by
  obtain ⟨ψ,lin,det⟩ := all_detect odd h sym cyc size ne
  let A : Sylow p G := Classical.choice inferInstance
  have le := seed_le A odd size cyc
  have gp := A.isPGroup'.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  exact proj.lift_tour h.stable gp seed_generated (kernel_sub lin)
    (kernel_semi lin det cyc gp) (kernel_same lin det) tour


end
end Gillibert.Transfer
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Symmetry
open Subgroup
variable {G : Type} [Group G] [Finite G] {p n : ℕ}

theorem involution {H : Subgroup G} [IsCyclic H] {z : G}
    (hz : z ∈ H) (ord : orderOf z = 2) {x : G} (hx : x*z*x⁻¹ ∈ H) :
    x ∈ centralizer ({z} : Set G) := by
  have pow : z^2 = 1 := (orderOf_dvd_iff_pow_eq_one.mp ord.dvd)
  have h := Transfer.mem_of_pow_card (zpowers_le.mpr hz) hx
    (by rw [Nat.card_zpowers,ord,conj_pow,pow]; simp)
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
  rw [Finset.mem_range,ord] at hi
  rw [mem_centralizer_singleton_iff]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · have eq : z = 1 := by
      have hh := congrArg (fun y => x⁻¹*y*x) e.symm
      simpa [mul_assoc] using hh
    simp [eq]
  · rw [pow_one] at e
    rw [← mul_inv_eq_iff_eq_mul]
    exact e.symm

theorem small_rel {A : Subgroup G} (P : Sylow 2 G) (ap : A ≤ P)
    {m : ℕ} (co : Nat.Coprime 2 m) (div : A.index ∣ 2*m) :
    (P : Subgroup G) ≤ normalizer (A : Set G) := by
  have d := (relIndex_dvd_index_of_le ap).trans div
  obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
  have c : (A.relIndex P).Coprime m :=
    Nat.Coprime.coprime_dvd_left (relIndex_dvd_card A P) (hk.symm ▸ co.pow_left k)
  apply (normal_subgroupOf_iff_le_normalizer ap).mp
  rcases (Nat.dvd_prime Nat.prime_two).mp (c.dvd_of_dvd_mul_right d) with e|e
  · exact normal_of_index_eq_one e
  · exact normal_of_index_eq_two e

theorem odd_centralizer (H : Subgroup G) [IsCyclic H]
    {m : ℕ} (co : Nat.Coprime 2 m) (div : H.index ∣ 2*m) (even : 2 ∣ Nat.card H) :
    ∃ z ∈ H, orderOf z = 2 ∧ ¬2 ∣ (centralizer ({z} : Set G)).index := by
  let Q : Sylow 2 H := Classical.arbitrary _
  let A := (Q : Subgroup H).map H.subtype
  have ah : A ≤ H := by rintro x ⟨y,_,rfl⟩;exact y.2
  obtain ⟨P,ap⟩ := (Q.isPGroup'.map H.subtype).exists_le_sylow
  have np : (P : Subgroup G) ≤ normalizer (A : Set G) := by
    apply small_rel P ap (Nat.coprime_mul_iff_right.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr Q.not_dvd_index,co⟩)
    rw [index_map_subtype,mul_left_comm]
    exact Nat.mul_dvd_mul_left _ div
  have two : 2 ∣ Nat.card A := by
    rw [card_map_of_injective H.subtype_injective]
    exact Q.dvd_card_of_dvd_card even
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2 two
  have o : orderOf z.val = 2 := (Subgroup.orderOf_coe z).trans hz
  have pc : (P : Subgroup G) ≤ centralizer ({z.val} : Set G) := by
    intro x hx
    exact involution (ah z.2) o (ah ((mem_normalizer_iff.mp (np hx) _).mp z.2))
  exact ⟨z.val,ah z.2,o,fun d => P.not_dvd_index (d.trans (index_dvd_of_le pc))⟩

variable [IsSimpleGroup G]

theorem even_once {m : ℕ} (co : Nat.Coprime 2 m) (div : Nat.card G ∣ 2*m)
    (even : 2 ∣ Nat.card G) : Nat.Prime (Nat.card G) := by
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2 even
  have two : Nat.card (zpowers z) = 2 := (Nat.card_zpowers _).trans hz
  have nd : ¬2 ∣ (zpowers z).index := by
    rw [← (zpowers z).card_mul_index,two] at div
    have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) div
    exact fun h => (Nat.prime_two.coprime_iff_not_dvd.mp co) (h.trans d)
  let P := (IsPGroup.of_card (two.trans (pow_one 2).symm)).toSylow nd
  have cyc : IsCyclic (P : Subgroup G) := (inferInstance : IsCyclic (zpowers z))
  have eq := cyc.isComplement' ((Nat.minFac_eq_two_iff _).mpr even)
  let K := (MonoidHom.transferSylow P
    (cyc.normalizer_le_centralizer ((Nat.minFac_eq_two_iff _).mpr even))).ker
  have cmp : K.IsComplement' (zpowers z) := eq
  have card := cmp.card_mul_card
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K (by unfold K; infer_instance) with h|h
  · rw [h,card_bot,two,one_mul] at card
    rw [← card]
    exact Nat.prime_two
  · have hh := disjoint_iff.mp cmp.disjoint
    rw [h,top_inf_eq] at hh
    rw [hh,card_bot] at two
    contradiction

theorem central_of_dvd {z : G} (hp : p.Prime)
    (div : (centralizer ({z} : Set G)).index ∣ p^n) : z ∈ center G := by
  let _ := Fintype.ofFinite G
  obtain ⟨a,_,e⟩ := (Nat.dvd_prime_pow hp).mp div
  exact Conjugacy.central hp e

omit [Finite G] in
theorem prime_of_center {z : G} (hz : z ≠ 1) (c : z ∈ center G) :
    Nat.Prime (Nat.card G) := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) (by infer_instance) with h|h
  · exact (hz (mem_bot.mp (h ▸ c))).elim
  · let : CommGroup G := Group.commGroupOfCenterEqTop h
    exact CommGroup.is_simple_iff_prime_card.mp (by infer_instance)

theorem odd_index (H : Subgroup G) [IsCyclic H] (hp : p.Prime)
    (div : H.index ∣ p^n) : Nat.Prime (Nat.card G) := by
  by_cases e : H = ⊥
  · rw [e,index_bot] at div
    obtain ⟨z,hz⟩ := exists_ne (1 : G)
    exact prime_of_center hz (central_of_dvd hp ((index_dvd_card _).trans div))
  have hx : ∃ z ∈ H, z ≠ (1 : G) := by
    by_contra! h
    exact e (le_bot_iff.mp (fun _ hx => mem_bot.mpr (h _ hx)))
  obtain ⟨z,hz,ne⟩ := hx
  apply prime_of_center ne
  apply central_of_dvd hp
  apply dvd_trans _ div
  apply index_dvd_of_le
  apply le_trans (le_centralizer_iff_isMulCommutative.mpr IsCyclic.isMulCommutative)
  exact centralizer_le (Set.singleton_subset_iff.mpr hz)

theorem prime (H : Subgroup G) [IsCyclic H] (hp : p.Prime) (odd : 2 < p)
    (div : H.index ∣ 2*p^n) : Nat.Prime (Nat.card G) := by
  have co : Nat.Coprime 2 (p^n) :=
    hp.coprime_pow_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  by_cases e : 2 ∣ Nat.card H
  · obtain ⟨z,hz,ord,nd⟩ := odd_centralizer H co div e
    have ne : z ≠ 1 := by intro h; rw [h,orderOf_one] at ord; contradiction
    apply prime_of_center ne
    apply central_of_dvd hp (n := n)
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left
    apply dvd_trans _ div
    apply index_dvd_of_le
    apply le_trans (le_centralizer_iff_isMulCommutative.mpr IsCyclic.isMulCommutative)
    exact centralizer_le (Set.singleton_subset_iff.mpr hz)
  by_cases b : 2 ∣ Nat.card G
  · apply even_once (Nat.coprime_mul_iff_right.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr e,co⟩) _ b
    rw [← H.card_mul_index,mul_left_comm]
    exact Nat.mul_dvd_mul_left _ div
  have nd : ¬ 2 ∣ H.index := fun d => b (d.trans H.index_dvd_card)
  exact odd_index H hp ((Nat.prime_two.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left div)


end Gillibert.Symmetry
end
end

section
/-! # A common semiregular subgroup for at most p layers

The two-layer construction extends to p layers because p proper subgroups
cannot cover a group of exponent p. This uses the central sections and
the semiregular lifting method of `Two.Common`.
-/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G : Type} [Group G] [MulAction G V] {P W N D : Subgroup G} {p : ℕ}

def Few (P : Subgroup G) (V : Type) [MulAction G V] (p : ℕ) :=
  ∃ x : Fin p → V, ∀ z, ∃ i, z ∈ orbit P (x i)

theorem one_hit (hp : p.Prime) {U : Subgroup G} {x y : G} (out : x ∉ U)
    (pow : x ^ p ∈ U) (i j : Fin p) (a : y * x ^ (i : ℕ) ∈ U)
    (b : y * x ^ (j : ℕ) ∈ U) : i = j := by
  by_contra ne
  wlog lt : i < j generalizing i j
  · exact this j i b a (Ne.symm ne) (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm ne))
  let d := j.val - i.val
  have pos : 0 < d := Nat.sub_pos_of_lt lt
  have small : d < p := (Nat.sub_le _ _).trans_lt j.isLt
  have mem : x ^ d ∈ U := by
    have e : y * x ^ j.val = (y * x ^ i.val) * x ^ d := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le (show i.val ≤ j.val from lt.le)]
    rw [e] at b
    exact (U.mul_mem_cancel_left a).mp b
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)
  have e : (1:ℤ) = p * p.gcdA d + d * p.gcdB d := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  apply out
  have t := U.mul_mem (U.zpow_mem pow (p.gcdA d)) (U.zpow_mem mem (p.gcdB d))
  rwa [← zpow_natCast x p,← zpow_natCast x d,← zpow_mul,← zpow_mul,← zpow_add,← e,zpow_one] at t

theorem outside (hp : p.Prime) (pow : ∀ w ∈ W, w^p ∈ D)
    {I : Type} (U : I → Subgroup G) (bad : ∀ i, ¬ W ≤ U i) (sub : ∀ i, D ≤ U i)
    (S : Finset I) (small : S.card ≤ p) : ∃ w ∈ W, ∀ i ∈ S, w ∉ U i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,W.one_mem,by simp⟩
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at small
    obtain ⟨x,hx,out⟩ := ih (by omega)
    obtain ⟨y,hy,yo⟩ := Set.not_subset.mp (bad i)
    by_cases xi : x ∈ U i
    · by_contra! h
      have each (k : Fin p) : ∃ j : ↥S, y*x^k.val ∈ U j.val := by
        obtain ⟨j,hj,hk⟩ := h _ (W.mul_mem hy (W.pow_mem hx k.val))
        rcases Finset.mem_insert.mp hj with rfl|hs
        · exact (yo (((U _).mul_mem_cancel_right ((U _).pow_mem xi _)).mp hk)).elim
        exact ⟨⟨j,hs⟩,hk⟩
      choose f hf using each
      obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
        (by rw [Fintype.card_fin,Fintype.card_coe];omega)
      have v := hf a
      rw [eq] at v
      exact ne (one_hit hp (out _ (f b).property) (sub _ (pow x hx)) a b v (hf b))
    refine ⟨x,hx,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact xi
    exact out j hs

theorem common [Finite G] [Finite V] [W.Normal] (hp : p.Prime)
    (uniform : ∀ x y : V, (orbit W x).ncard = (orbit W y).ncard) (few : Few P V p) (wp : W ≤ P)
    (dw : D ≤ W) (sd : Semiregular D V) (comm : ⁅W,P⁆ ≤ D) (pow : ∀ w ∈ W, w^p ∈ D) :
    ∃ N : Subgroup G, N ≤ W ∧ Semiregular N V ∧ ∀ x : V, orbit N x = orbit W x := by
  let Good := fun A : Subgroup G => A ≤ W ∧ Semiregular A V
  have base : Good D := ⟨dw,sd⟩
  obtain ⟨N,dn,⟨nw,sn⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have cn := comm.trans dn
  have norm : W ≤ Subgroup.normalizer (N : Set G) :=
    Subgroup.le_normalizer_iff_commutator_le_left.mpr ((Subgroup.commutator_mono nw wp).trans cn)
  obtain ⟨x,cover⟩ := few
  have one : ∃ v : V, W ≤ fiber N W v := by
    by_contra! h
    obtain ⟨w,hw,hx⟩ := outside hp pow (fun i => fiber N W (x i))
      (fun i => h _) (fun _ => dn.trans le_sup_left) Finset.univ (by simp)
    have out (z : V) : w ∉ fiber N W z := by
      obtain ⟨i,g,rfl⟩ := cover z
      exact fun hz => hx i (Finset.mem_univ _) (fiber_smul cn _ g hz)
    have j : Good (N ⊔ Subgroup.zpowers w) :=
      ⟨sup_le nw (Subgroup.zpowers_le.mpr hw),enlarge_semi hp sn nw norm hw out (dn (pow w hw))⟩
    have le := max j le_sup_left
    exact hx ⟨0,hp.pos⟩ (Finset.mem_univ _)
      ((show N ≤ fiber N W _ from le_sup_left) (Subgroup.zpowers_le.mp (le_sup_right.trans le)))
  obtain ⟨v,hv⟩ := one
  refine ⟨N,nw,sn,fun z => Set.eq_of_subset_of_ncard_le (orbit_sub nw z) ?_⟩
  rw [sn.card z v,uniform z v,orbit_of_fiber nw norm hv]


end
end Gillibert.General.ManyPower
end

section
/-! # At most p cyclic layers moved by a normal p-group

Only the p-group needs to preserve the arcs. The action of the larger
transitive group keeps the orbit sizes uniform during the induction.
-/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {P W N : Subgroup G} {R : V → V → Prop} {q : V → Y} {p n : ℕ}

theorem smaller_orbit (wp : W ≤ P) (x : V) : orbit (W.subgroupOf P) x = orbit W x := by
  rw [← mapped_orbit (W.subgroupOf P) x,Subgroup.map_subgroupOf_eq_of_le wp]

theorem smaller_projection (wp : W ≤ P) (proj : Projection W q) :
    Projection (W.subgroupOf P) q := by
  refine ⟨proj.onto,fun g => proj.act g.val,fun x y => ?_⟩
  rw [smaller_orbit wp,proj.fibers]

theorem smaller_fixed (wp : W ≤ P) (gen : FixGenerated W V) :
    FixGenerated (W.subgroupOf P) V := by
  intro L h
  have sub : W ≤ L.map P.subtype := by
    refine gen _ ?_
    intro g hg x fix
    exact Subgroup.mem_map.mpr ⟨⟨g,wp hg⟩,h _ hg x fix,rfl⟩
  intro g hg
  obtain ⟨w,hw,e⟩ := Subgroup.mem_map.mp (sub hg)
  exact (show w = g from Subtype.ext e) ▸ hw

theorem smaller_lift [Finite V] [Finite G] [Fact p.Prime] (gp : IsPGroup p P)
    (wp : W ≤ P) (proj : Projection W q) (stable : Stable P R)
    (gen : FixGenerated W V) (nw : N ≤ W) (semi : Semiregular N V)
    (same : ∀ x : V, orbit N x = orbit W x) (tour : Tour (imageRel q R)) : Tour R := by
  have sub : N.subgroupOf P ≤ W.subgroupOf P := fun _ h => nw h
  have sn : Semiregular (N.subgroupOf P) V := fun g x e => semi ⟨g.val.val,g.property⟩ x e
  have eq (x : V) : orbit (N.subgroupOf P) x = orbit (W.subgroupOf P) x := by
    rw [smaller_orbit (nw.trans wp),smaller_orbit wp,same]
  exact (smaller_projection wp proj).lift_tour stable (gp.to_subgroup _)
    (smaller_fixed wp gen) sub sn eq tour

theorem project_layers (wp : W ≤ P) (proj : Projection W q) (h : Layers P R) :
    Layers P (imageRel q R) := by
  have pr := smaller_projection wp proj
  refine ⟨proj.image_base h.toBase,pr.image_stable h.stable,?_⟩
  intro x y z xy xz
  obtain ⟨a,rfl⟩ := proj.onto x
  obtain ⟨b,e,rfl⟩ := pr.preimage_out h.stable xy
  obtain ⟨c,f,rfl⟩ := pr.preimage_out h.stable xz
  obtain ⟨g,rfl⟩ := h.follows e f
  exact ⟨g,(proj.act g _).symm⟩

theorem project_few (proj : Projection W q) (few : Few P V p) : Few P Y p := by
  obtain ⟨x,hx⟩ := few
  refine ⟨q ∘ x,?_⟩
  intro y
  obtain ⟨v,rfl⟩ := proj.onto y
  obtain ⟨i,g,rfl⟩ := hx v
  exact ⟨i,g,(proj.act g _).symm⟩

theorem layers {V : Type} [Finite V] [MulAction G V] {R : V → V → Prop}
    [Finite G] [P.Normal] [Fact p.Prime] (gp : IsPGroup p P)
    (tr : Transitive G V) (few : Few P V p) (h : Layers P R) : Tour R := by
  by_cases free : Semiregular P V
  · exact cyclic_layers gp h free
  obtain ⟨W,D,norm,wp,bad,gen,dw,sd,comm,pow⟩ := exists_section gp free
  obtain ⟨N,nw,semi,same⟩ := common (Fact.out : p.Prime) (normal_card tr) few wp dw sd comm pow
  obtain ⟨Y,act,q,proj⟩ := exists_projection V W
  have : Finite Y := Finite.of_surjective q proj.onto
  have tour := layers (V := Y) (R := imageRel q R) gp (proj.transitive tr)
    (project_few proj few) (project_layers wp proj h)
  exact smaller_lift gp wp proj h.stable gen nw semi same tour
termination_by Nat.card V
decreasing_by exact proj.card_lt bad

theorem power_orbits [Finite V] [Finite G] [W.Normal] [Fact p.Prime]
    (tr : Transitive G V) (few : Few W V p) (h : Layers W R)
    (card : ∀ x : V, (orbit W x).ncard = p^n) : Tour R := by
  let Q : Sylow p W := Classical.choice inferInstance
  let H := (Q : Subgroup W).map W.subtype
  let M := Subgroup.normalizer (H : Set G)
  let A := H.subgroupOf M
  have hm : H ≤ M := Subgroup.le_normalizer
  have : A.Normal := Subgroup.normal_subgroupOf_of_le_normalizer (show M ≤ M from le_rfl)
  have gp : IsPGroup p A := (Q.isPGroup'.map W.subtype).comap_subtype
  have same (x : V) : orbit H x = orbit W x :=
    (mapped_orbit (Q : Subgroup W) x).trans (sylow_orbit Q x (card x))
  have an (x : V) : orbit A x = orbit W x := (smaller_orbit hm x).trans (same x)
  have few' : Few A V p := by
    obtain ⟨x,hx⟩ := few
    exact ⟨x,fun z => by simpa only [an] using hx z⟩
  have incl : H ≤ W := by
    intro g hg
    obtain ⟨u,_,rfl⟩ := Subgroup.mem_map.mp hg
    exact u.property
  have hn : Layers A R := by
    refine ⟨h.toBase,fun g => h.stable ⟨g.val.val,incl g.property⟩,?_⟩
    intro x y z e d
    apply mem_orbit_iff.mp
    rw [an]
    exact mem_orbit_iff.mpr (h.follows e d)
  exact layers gp (transitive_normalizer tr same Q.normalizer_sup_eq_top) few' hn


end
end Gillibert.General.ManyPower
end

section
/-! # The next characteristic central section of exponent p -/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {p : ℕ}

def first (G : Type) [Group G] (p : ℕ) : Subgroup G where
  carrier := {g | g ∈ Subgroup.center G ∧ g ^ p = 1}
  one_mem' := ⟨(Subgroup.center G).one_mem,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    refine ⟨(Subgroup.center G).mul_mem hx hy,?_⟩
    have comm : Commute x y := (Subgroup.mem_center_iff.mp hy x)
    rw [comm.mul_pow,px,py,mul_one]
  inv_mem' := by
    rintro x ⟨hx,px⟩
    exact ⟨(Subgroup.center G).inv_mem hx,by rw [inv_pow,px,inv_one]⟩

instance : (first G p).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro f x hx
  obtain ⟨g,⟨hg,hp⟩,rfl⟩ := Subgroup.mem_map.mp hx
  have hc : (Subgroup.center G).Characteristic := inferInstance
  refine ⟨Subgroup.characteristic_iff_map_le.mp hc f (Subgroup.mem_map_of_mem _ hg),?_⟩
  rw [← map_pow,hp,map_one]

theorem exists_basic [Finite G] [Nontrivial G] [Fact p.Prime] (gp : IsPGroup p G) :
    ∃ x ∈ first G p, x ≠ 1 := by
  have : Nontrivial (Subgroup.center G) := gp.center_nontrivial
  obtain ⟨z,ne⟩ := exists_ne (1 : Subgroup.center G)
  have out : (z : G) ≠ 1 := fun e => ne (Subtype.ext e)
  obtain ⟨m,h⟩ := gp z.val
  suffices ∀ (k : ℕ) (g : G), g ∈ Subgroup.center G → g ≠ 1 → g^(p^k) = 1 →
      ∃ x ∈ first G p, x ≠ 1 from this m z z.property out h
  intro k
  induction k with
  | zero => intro g hg ne e; exact (ne (by simpa using e)).elim
  | succ k ih =>
    intro g hg ne e
    by_cases pow : g ^ p = 1
    · exact ⟨g,⟨hg,pow⟩,ne⟩
    rw [pow_succ',pow_mul] at e
    exact ih _ ((Subgroup.center G).pow_mem hg _) pow e

theorem next_section [Finite G] [Fact p.Prime] (gp : IsPGroup p G)
    {D : Subgroup G} [D.Characteristic] (small : D ≠ ⊤) :
    ∃ C : Subgroup G, C.Characteristic ∧ D < C ∧ ⁅C, (⊤ : Subgroup G)⁆ ≤ D ∧
      ∀ c ∈ C, c^p ∈ D := by
  have : Nontrivial (G ⧸ D) := QuotientGroup.nontrivial_iff.mpr small
  let q := QuotientGroup.mk' D
  let C := (first (G ⧸ D) p).comap q
  have ch : C.Characteristic := Subgroup.Characteristic.comap_quotient_mk inferInstance
  refine ⟨C,ch,lt_iff_le_not_ge.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    apply Subgroup.mem_comap.mpr
    change (x : G ⧸ D) ∈ first _ _
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact Subgroup.one_mem _
  · intro le
    obtain ⟨x,hx,ne⟩ := exists_basic (gp.to_quotient D)
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact ne ((QuotientGroup.eq_one_iff g).mpr (le hx))
  · apply Subgroup.commutator_le.mpr
    intro x hx y _
    have mem : x ∈ D.upperCentralSeriesStep := by
      rw [Subgroup.upperCentralSeriesStep_eq_comap_center]
      exact (Subgroup.mem_comap.mp hx).1
    exact (Subgroup.mem_upperCentralSeriesStep D x).mp mem y
  · intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact (Subgroup.mem_comap.mp hx).2


end
end Gillibert.General.ManyPower
end

section
/-! # Equal orbit sizes along a characteristic series -/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {W C : Subgroup G} {q : V → Y}

def Uniform (W : Subgroup G) (V : Type) [MulAction G V] :=
  ∀ x y : V, (orbit W x).ncard = (orbit W y).ncard

def Aligned (D : Subgroup G) (V : Type) [MulAction G V] :=
  ∀ U : Subgroup G, U.Characteristic → D ≤ U → Uniform U V

theorem product (J : Subgroup G) (x : V) :
    (orbit J x).ncard * Nat.card ↥(J ⊓ stabilizer G x : Subgroup G) = Nat.card J := by
  let f : stabilizer J x ≃ ↥(J ⊓ stabilizer G x : Subgroup G) :=
    { toFun := fun g => ⟨g.val.val,g.val.property,g.property⟩
      invFun := fun g => ⟨⟨g.val,g.property.1⟩,g.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr f,← Nat.card_coe_set_eq,← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup J x)

variable [Finite G] [Finite V]

omit [Finite V] in
theorem uniform_of_stabilizers
    (same : ∀ x y : V, Nat.card ↥(W ⊓ stabilizer G x : Subgroup G) =
      Nat.card ↥(W ⊓ stabilizer G y : Subgroup G)) : Uniform W V := by
  intro x y
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(W ⊓ stabilizer G x : Subgroup G)))
  rw [product,same x y,product]

omit [Finite G] in
theorem Uniform.stabilizers (reg : Uniform W V) (x y : V) :
    Nat.card ↥(W ⊓ stabilizer G x : Subgroup G) =
      Nat.card ↥(W ⊓ stabilizer G y : Subgroup G) := by
  have pos : 0 < (orbit W x).ncard := by
    rw [← Nat.card_coe_set_eq]
    have : Nonempty (orbit W x) := ⟨x,mem_orbit_self _⟩
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [product,reg x y,product]

omit [Finite G] in
theorem orbit_mul [Finite Y] (proj : Projection W q) (wc : W ≤ C) (reg : Uniform W V)
    (x : V) : (orbit C (q x)).ncard * (orbit W x).ncard = (orbit C x).ncard := by
  let A := orbit C x
  let B := orbit C (q x)
  let f : A → B := fun a => ⟨q a.val,by
    obtain ⟨v,hv⟩ := a
    obtain ⟨g,rfl⟩ := hv
    exact ⟨g,(proj.act g _).symm⟩⟩
  have card (b : B) : Nat.card {a // f a = b} = (orbit W x).ncard := by
    obtain ⟨g,eg⟩ := b.property
    have e : q (g • x) = b.val := (proj.act g _).trans eg
    let m : {a // f a = b} → orbit W (g • x) := fun a => ⟨a.val.val,
      (proj.fibers _ _).mp ((congrArg Subtype.val a.property).trans e.symm)⟩
    have bij : Function.Bijective m := by
      refine ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : orbit W (g • x) => z.val) h)),?_⟩
      rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := hv
      have inC : w • g • x ∈ A := ⟨(⟨w,wc w.property⟩ : C)*g,mul_smul _ _ _⟩
      exact ⟨⟨⟨_,inC⟩,Subtype.ext ((proj.quot_eq w _).trans e)⟩,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective m bij)).trans
      ((Nat.card_coe_set_eq _).trans (reg _ _))
  let _ := Fintype.ofFinite B
  have eq := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at eq
  simp only [card,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at eq
  exact eq

omit [Finite G] in
theorem aligned_image [Finite Y] (proj : Projection W q) (wc : W ≤ C)
    (reg : Uniform W V) (h : Aligned C V) : Aligned C Y := by
  intro U ch cu a b
  obtain ⟨x,rfl⟩ := proj.onto a
  obtain ⟨y,rfl⟩ := proj.onto b
  have pos : 0 < (orbit W x).ncard := by
    rw [← Nat.card_coe_set_eq]
    have : Nonempty (orbit W x) := ⟨x,mem_orbit_self _⟩
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [orbit_mul proj (wc.trans cu) reg,reg x y,orbit_mul proj (wc.trans cu) reg,h U ch cu x y]


end
end Gillibert.General.ManyPower
end

section
/-! # A p-group with equal orbit sizes for characteristic subgroups

Choose a maximal characteristic subgroup acting semiregularly. In the next
central section generate W by all elements fixing a point. Passing to W-orbits
makes the whole next section semiregular, while all larger characteristic
subgroups retain equal orbit sizes. The ambient action need not be transitive.
-/
namespace Gillibert.General.ManyPower
open Gillibert.Two.Layer MulAction
open scoped Classical
noncomputable section

variable {V G Y : Type} [Group G] [MulAction G V] [MulAction G Y]
    {W C : Subgroup G} {q : V → Y} {p : ℕ}

theorem obstruction [Finite G] [Finite V] [C.Normal] (bad : ¬ Semiregular C V)
    (reg : Uniform C V) :
    ∃ W : Subgroup G, W.Normal ∧ W ≤ C ∧ ¬ Semiregular W V ∧ Uniform W V ∧
      FixGenerated W V ∧ ∀ g ∈ C, ∀ v : V, g • v = v → g ∈ W := by
  let U := {g : G | g ∈ C ∧ ∃ x : V, g • x = x}
  let W := Subgroup.normalClosure U
  have wc : W ≤ C := Subgroup.normalClosure_le_normal (fun _ h => h.1)
  have incl (g : G) (hg : g ∈ C) (v : V) (e : g • v = v) : g ∈ W :=
    Subgroup.subset_normalClosure ⟨hg,v,e⟩
  refine ⟨W,inferInstance,wc,?_,?_,?_,incl⟩
  · intro semi
    exact bad (fun g v e => semi ⟨g,incl g g.property v e⟩ v e)
  · have eq (x : V) : W ⊓ stabilizer G x = C ⊓ stabilizer G x := by
      exact le_antisymm (inf_le_inf_right _ wc)
        (fun g hg => ⟨incl g hg.1 x hg.2,hg.2⟩)
    apply uniform_of_stabilizers
    intro x y
    rw [eq,eq,reg.stabilizers x y]
  · intro K k
    unfold W
    apply (Subgroup.closure_le _).mpr
    intro a ha
    have aw : a ∈ W := Subgroup.conjugatesOfSet_subset_normalClosure ha
    obtain ⟨b,⟨_,x,hx⟩,e⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨g,rfl⟩ := isConj_iff.mp e
    apply k _ aw (g • x)
    simp only [mul_smul,inv_smul_smul,hx]

theorem semi_after (proj : Projection W q) (wc : W ≤ C)
    (incl : ∀ g ∈ C, ∀ v : V, g • v = v → g ∈ W) :
    Semiregular C Y := by
  intro g y e z
  obtain ⟨x,rfl⟩ := proj.onto y
  obtain ⟨u,rfl⟩ := proj.onto z
  have eq : q (g • x) = q x := (proj.act g _).trans e
  obtain ⟨w,hw⟩ := (proj.fibers _ _).mp eq
  have mem : (w:G)⁻¹*(g:G) ∈ W := by
    refine incl _ (C.mul_mem (C.inv_mem (wc w.property)) g.property) x ?_
    change (w:G) • x = (g:G) • x at hw
    rw [mul_smul,← hw,inv_smul_smul]
  have gw : (g:G) ∈ W := (W.mul_mem_cancel_left (W.inv_mem w.property)).mp mem
  exact (proj.act g u).symm.trans (proj.quot_eq ⟨g,gw⟩ u)

theorem aligned_tour [Finite G] [Fact p.Prime] (gp : IsPGroup p G)
    {V : Type} [Finite V] [MulAction G V] {R : V → V → Prop}
    (few : Few (⊤ : Subgroup G) V p) (h : Layers (⊤ : Subgroup G) R)
    {B : Subgroup G} (bc : B.Characteristic) (bs : Semiregular B V) (align : Aligned B V) :
    Tour R := by
  let P := (⊤ : Subgroup G)
  have pg := gp.to_subgroup P
  by_cases free : Semiregular P V
  · exact cyclic_layers pg h free
  let Good := fun D : Subgroup G => D.Characteristic ∧ Semiregular D V
  have base : Good B := ⟨bc,bs⟩
  obtain ⟨D,bd,⟨dc,ds⟩,max⟩ := Finite.exists_le_maximal (p := Good) base
  have small : D ≠ ⊤ := fun e => free (show Semiregular (⊤ : Subgroup G) V from e ▸ ds)
  obtain ⟨C,cc,lt,comm,pow⟩ := next_section gp small
  have bad : ¬Semiregular C V := fun ok => lt.not_ge (max ⟨cc,ok⟩ lt.le)
  obtain ⟨W,wn,wc,fail,reg,gen,inc⟩ := obstruction bad (align C cc (bd.trans lt.le))
  have sw : Semiregular (W ⊓ D : Subgroup G) V := ds.mono inf_le_right
  have cen : ⁅W,P⁆ ≤ W ⊓ D := le_inf (Subgroup.commutator_le_left _ _)
    ((Subgroup.commutator_mono wc le_rfl).trans comm)
  have pw : ∀ w ∈ W, w^p ∈ W ⊓ D := fun w hw => ⟨W.pow_mem hw _,pow _ (wc hw)⟩
  obtain ⟨N,nw,semi,same⟩ := common (Fact.out : p.Prime) reg few (show W ≤ P from le_top)
    inf_le_left sw cen pw
  obtain ⟨Y,act,q,proj⟩ := exists_projection V W
  have : Finite Y := Finite.of_surjective q proj.onto
  have ac : Aligned C V := fun U hu le => align U hu (bd.trans (lt.le.trans le))
  have tour := aligned_tour (V := Y) gp (project_few proj few) (project_layers le_top proj h)
    cc (semi_after proj wc inc) (aligned_image proj wc reg ac)
  exact smaller_lift pg le_top proj h.stable gen nw semi same tour
termination_by Nat.card V
decreasing_by exact proj.card_lt fail


end
end Gillibert.General.ManyPower
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Symmetry
open Subgroup
variable {G : Type} [Group G] [Finite G] {p n : ℕ}

/-- In a group with a cyclic subgroup of index dividing twice an odd
prime power, every proper normal subgroup is contained in a normal
subgroup of prime index. -/
theorem normal_prime (H : Subgroup G) [IsCyclic H] (hp : p.Prime) (odd : 2 < p)
    (div : H.index ∣ 2*p^n) (L : Subgroup G) [L.Normal] (small : L ≠ ⊤) :
    ∃ M : Subgroup G, M.Normal ∧ L ≤ M ∧ M.index.Prime := by
  let s := {K : Subgroup G | K.Normal ∧ L ≤ K ∧ K ≠ ⊤}
  obtain ⟨M,⟨nm,lm,mt⟩,max⟩ := (Set.toFinite s).exists_maximal
    ⟨L,by exact ⟨inferInstance,le_rfl,small⟩⟩
  let q := QuotientGroup.mk' M
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective M
  have simple : IsSimpleGroup (G ⧸ M) := by
    have := QuotientGroup.nontrivial_iff.mpr mt
    refine { eq_bot_or_eq_top_of_normal := ?_ }
    intro J nj
    have mk : M ≤ J.comap q := by
      exact (QuotientGroup.ker_mk' M).symm.le.trans (ker_le_comap q J)
    by_cases jt : J.comap q = ⊤
    · exact Or.inr (comap_injective sur (jt.trans (comap_top q).symm))
    left
    apply comap_injective sur
    rw [MonoidHom.comap_bot,show q.ker = M from QuotientGroup.ker_mk' _]
    exact le_antisymm (max ⟨nj.comap q,lm.trans mk,jt⟩ mk) mk
  have : IsCyclic (H.map q) := isCyclic_of_surjective _ (q.subgroupMap_surjective _)
  exact ⟨M,nm,lm,prime (H.map q) hp odd ((H.index_map_dvd sur).trans div)⟩

open MulAction
variable {V : Type} [MulAction G V] [Finite V]

theorem intersection_core {N : Subgroup G} (uniform : General.ManyPower.Uniform N V)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (x : V) :
    N ⊓ stabilizer G x ≤ N.normalCore := by
  intro a ha g
  let y := g • x
  have eq : Nat.card ↥(N ⊓ stabilizer G y : Subgroup G) =
      Nat.card ↥(N ⊓ stabilizer G x : Subgroup G) := by
    have pos : 0 < (orbit N x).ncard := by
      have : Nonempty (orbit N x) := ⟨x,mem_orbit_self _⟩
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [General.ManyPower.product,uniform x y,General.ManyPower.product]
  have : IsCyclic (stabilizer G y) := cyc y
  have mem : g*a*g⁻¹ ∈ stabilizer G y := by
    have fix : a • x = x := ha.2
    rw [mem_stabilizer_iff]
    simp [y,mul_smul,fix]
  let b : ↥(N ⊓ stabilizer G x : Subgroup G) := ⟨a,ha⟩
  have pow : (g*a*g⁻¹) ^ Nat.card ↥(N ⊓ stabilizer G y : Subgroup G) = 1 := by
    rw [conj_pow,eq,show a ^ Nat.card ↥(N ⊓ stabilizer G x : Subgroup G) = 1 from
      congrArg Subtype.val (pow_card_eq_one' (x := b)),mul_one,mul_inv_cancel]
  exact (Transfer.mem_of_pow_card inf_le_right mem pow).1

theorem swap_some [Fact p.Prime] (A : Sylow p G) (odd : 2 < p)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (size : ∀ x : V, (orbit G x).ncard = 2*p^n)
    (gen : ∀ M : Subgroup G, (∀ x : V, stabilizer G x ≤ M) → M = ⊤) (x₀ : V) :
    ∃ a ∈ normalizer (A : Set G), ∃ x : V, a • x ∉ orbit (A : Subgroup G) x := by
  by_contra! h
  let P : Subgroup G := A
  let N := normalizer (A : Set G)
  have pn : P ≤ N := le_normalizer
  have op (x : V) : orbit N x = orbit P x := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact h _ a.2 x
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a.val,pn a.2⟩,rfl⟩
  have on (x : V) : (orbit N x).ncard = p^n := (congrArg Set.ncard (op x)).trans
    (Transfer.sylow_size A odd x (size x))
  have small : N.normalCore ≠ ⊤ := by
    intro e
    have nt : N = ⊤ := top_unique (e ▸ N.normalCore_le)
    have eq : orbit N x₀ = orbit G x₀ := by
      ext y
      exact ⟨fun ⟨a,e⟩ => ⟨a.val,e⟩,fun ⟨a,e⟩ => ⟨⟨a,nt.symm ▸ mem_top a⟩,e⟩⟩
    have bad : p^n = 2*p^n := (on _).symm.trans ((congrArg Set.ncard eq).trans (size _))
    have pos := pow_pos (Fact.out : p.Prime).pos n
    omega
  have : IsCyclic (stabilizer G x₀) := cyc x₀
  obtain ⟨M,nm,le,pr⟩ := normal_prime (stabilizer G x₀) (Fact.out : p.Prime) odd
    (n := n) (by rw [← Two.Layer.orbit_card,size]) N.normalCore small
  have core (x : V) : N ⊓ stabilizer G x ≤ M :=
    (intersection_core (fun x y => (on x).trans (on y).symm) cyc x).trans le
  have mt : M ≠ ⊤ := fun e => pr.ne_one (index_eq_one.mpr e)
  by_cases eq : M.index = p
  · apply mt
    apply gen
    intro x
    rw [← relIndex_eq_one]
    have d := relIndex_dvd_of_le_left (stabilizer G x)
      ((inf_le_inf_right (stabilizer G x) pn).trans (core x))
    rw [inf_relIndex_right] at d
    exact Nat.eq_one_of_dvd_coprimes
      (eq.symm ▸ Transfer.local_coprime A odd x (size x) :
        M.index.Coprime (P.relIndex (stabilizer G x))) (relIndex_dvd_index_of_normal _ _) d
  have pm : P ≤ M := by
    rw [← relIndex_eq_one]
    have cop := (Nat.coprime_primes pr (Fact.out : p.Prime)).mpr eq
    obtain ⟨i,hi⟩ := A.isPGroup'.exists_card_eq
    exact Nat.eq_one_of_dvd_coprimes (cop.pow_right i)
      (relIndex_dvd_index_of_normal M P) ((relIndex_dvd_card _ _).trans hi.dvd)
  have nm' : N ≤ M := by
    intro a ha
    obtain ⟨b,hb⟩ := h a ha x₀
    change (↑b : G) • x₀ = a • x₀ at hb
    have m : (↑b : G)⁻¹ * a ∈ M := core x₀
      ⟨N.mul_mem (N.inv_mem (pn b.2)) ha,by
        change ((↑b : G)⁻¹ * a) • x₀ = x₀
        rw [mul_smul,← hb,inv_smul_smul]⟩
    exact (M.mul_mem_cancel_left (M.inv_mem (pm b.2))).mp m
  exact mt ((sup_of_le_right nm').symm.trans (A.normalizer_sup_eq_top' pm))


end Gillibert.Symmetry
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Symmetry
open Subgroup
variable {G : Type} [Group G] [Finite G] {p n : ℕ}
open MulAction Two.Layer Two.Product General.ManyPower
variable {V K : Type} [Group K] [MulAction K V] [MulAction G V] {R : V → V → Prop} {c : V → Bool}

omit [Finite G] in
theorem normalize_orbit {A : Subgroup G} {a : G} (ha : a ∈ normalizer (A : Set G))
    {x y : V} (h : y ∈ orbit A x) : a • y ∈ orbit A (a • x) := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨⟨a * b.val * a⁻¹,(mem_normalizer_iff.mp ha _).mp b.2⟩,?_⟩
  change (a * b.val * a⁻¹) • (a • x) = a • (b.val • x)
  rw [mul_smul,inv_smul_smul,mul_smul]

omit [Finite G] in
theorem normalize_permutable {A : Subgroup G} {k : K}
    (fwd : ∀ {x y : V}, y ∈ orbit A x → k • y ∈ orbit A (k • x))
    (bwd : ∀ {x y : V}, y ∈ orbit A x → k⁻¹ • y ∈ orbit A (k⁻¹ • x)) :
    k ∈ normalizer (Preservers K (fun x : V => orbit A x) : Set K) := by
  rw [mem_normalizer_iff]
  intro d
  constructor
  · intro hd x
    rw [mul_smul,mul_smul]
    have m := fwd (orbit_eq_iff.mp (hd (k⁻¹ • x)))
    rw [smul_inv_smul] at m
    exact orbit_eq_iff.mpr m
  · intro hd x
    have eq := hd (k • x)
    rw [mul_smul,inv_smul_smul,mul_smul] at eq
    have m := bwd (orbit_eq_iff.mp eq)
    rw [inv_smul_smul,inv_smul_smul] at m
    exact orbit_eq_iff.mpr m

omit [Finite G] in
theorem lift_normalizer {A : Subgroup G} {a : G} (ha : a ∈ normalizer (A : Set G))
    (f : G →* K) (act : ∀ g : G, ∀ x : V, f g • x = g • x) :
    f a ∈ normalizer (Preservers K (fun x : V => orbit A x) : Set K) := by
  apply normalize_permutable
  · intro x y h
    rw [act,act]
    exact normalize_orbit ha h
  · intro x y h
    rw [← map_inv,act,act]
    exact normalize_orbit ((normalizer (A : Set G)).inv_mem ha) h

omit [Finite G] in
theorem lift_equiorbit {A : Subgroup G} {B : Subgroup K} {k : K}
    (hk : k ∈ normalizer (B : Set K)) (eq : ∀ x : V, orbit A x = orbit B x) :
    k ∈ normalizer (Preservers K (fun x : V => orbit A x) : Set K) := by
  apply normalize_permutable
  · intro x y h
    rw [eq] at h ⊢
    exact normalize_orbit hk h
  · intro x y h
    rw [eq] at h ⊢
    exact normalize_orbit ((normalizer (B : Set K)).inv_mem hk) h

omit [Finite G] in
theorem fixed_orbits (A : Subgroup G) (f : G →* K) (act : ∀ g : G, ∀ x : V, f g • x = g • x)
    (x : V) : orbit (Preservers K (fun x : V => orbit A x)) x = orbit A x := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact orbit_eq_iff.mp (g.2 x)
  · rintro ⟨g,rfl⟩
    refine ⟨⟨f g.val,fun z => orbit_eq_iff.mpr ?_⟩,act _ _⟩
    rw [act]
    exact ⟨g,rfl⟩

end Gillibert.Symmetry
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Symmetry
open Subgroup
variable {G : Type} [Group G] [Finite G] {p n : ℕ}
open MulAction Two.Layer Two.Product General.ManyPower
variable {V K : Type} [Group K] [MulAction K V] [MulAction G V] {R : V → V → Prop} {c : V → Bool}

omit [Finite G] in
theorem respects (h : Incidence G R c) (stab : Stable K R) (k : K)
    {x y : V} (e : c x = c y) : c (k • x) = c (k • y) := by
  apply preserves_equal stab h.base _ _ k e
  · intro x y he
    rw [h.swap he]
    cases c x <;> decide
  · intro a b d
    cases c a <;> cases c b <;> cases c d <;> decide

omit [Finite G] in
theorem color_normal (h : Incidence G R c) (stab : Stable K R) : (Preservers K c).Normal := by
  refine ⟨fun f hf k x => ?_⟩
  rw [mul_smul,mul_smul]
  exact (respects h stab k (hf (k⁻¹ • x))).trans (by rw [smul_inv_smul])

omit [Finite G] in
theorem color_incidence (h : Incidence G R c) (stab : Stable K R)
    (f : G →* K) (act : ∀ g : G, ∀ x : V, f g • x = g • x) :
    Incidence (Preservers K c) R c := by
  refine ⟨h.base,h.sym,h.swap,fun g => stab g.1,fun g => g.2,?_⟩
  intro a b x y ab xy col
  obtain ⟨g,ga,gb⟩ := h.arcs ab xy col
  have gf : f g ∈ Preservers K c := fun z => by rw [act,h.color]
  exact ⟨⟨f g,gf⟩,(act g _).trans ga,(act g _).trans gb⟩

variable [Finite V] [Finite K] [Fact p.Prime]

theorem extend_orbits (A : Sylow p G) (odd : 2 < p)
    (h : Incidence G R c) (stab : Stable K R)
    (f : G →* K) (act : ∀ g : G, ∀ x : V, f g • x = g • x)
    (size : ∀ x : V, (orbit G x).ncard = 2*p^n) :
    ∃ B : Sylow p (Preservers K c),
      ∀ x : V, orbit (A : Subgroup G) x = orbit ((B : Subgroup _).map (Preservers K c).subtype) x := by
  let k := color_incidence h stab f act
  let j := f.codRestrict (Preservers K c) (fun g z => by rw [act,h.color])
  obtain ⟨B,hb⟩ := (A.isPGroup'.map j).exists_le_sylow
  refine ⟨B,fun x => ?_⟩
  rw [mapped_orbit]
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨u,rfl⟩
    exact ⟨⟨j u.val,hb (mem_map_of_mem j u.2)⟩,act u.val x⟩
  · have card : (orbit (Preservers K c) x).ncard = 2*p^n := by
      rw [k.orbit_eq,← h.orbit_eq,size]
    rw [Transfer.sylow_size B odd x card,Transfer.sylow_size A odd x (size x)]

theorem reaches_either (A : Sylow p G) (odd : 2 < p)
    (h : Incidence G R c) (stab : Stable K R) (tr : Transitive K V)
    (f : G →* K) (act : ∀ g : G, ∀ x : V, f g • x = g • x)
    (size : ∀ x : V, (orbit G x).ncard = 2*p^n) (x y : V) :
    ∃ k ∈ normalizer (Preservers K (fun t : V => orbit (A : Subgroup G) t) : Set K),
      c (k • x) = c y := by
  obtain ⟨B,e⟩ := extend_orbits A odd h stab f act size
  have : (Preservers K c).Normal := color_normal h stab
  obtain ⟨g,rfl⟩ := tr x y
  obtain ⟨k,hk,d,hd,rfl⟩ := mem_sup_of_normal_right.mp (show
    g ∈ normalizer (((B : Subgroup _).map (Preservers K c).subtype) : Set K) ⊔ Preservers K c by
      rw [B.normalizer_sup_eq_top]
      exact mem_top _)
  rw [mul_smul]
  exact ⟨k,lift_equiorbit hk e,respects h stab k (hd x).symm⟩



end Gillibert.Symmetry
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Symmetry
open Subgroup
variable {G : Type} [Group G] [Finite G] {p n : ℕ}
open MulAction Two.Layer Two.Product General.ManyPower
variable {V K : Type} [Group K] [MulAction K V] [MulAction G V] {R : V → V → Prop} {c : V → Bool}

variable [Finite V] [Finite K] [Fact p.Prime]

theorem transitive_blocks (A : Sylow p G) (odd : 2 < p)
    (h : Incidence G R c) (stab : Stable K R) (tr : Transitive K V)
    (f : G →* K) (act : ∀ g : G, ∀ x : V, f g • x = g • x)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (size : ∀ x : V, (orbit G x).ncard = 2*p^n)
    (gen : ∀ M : Subgroup G, (∀ x : V, stabilizer G x ≤ M) → M = ⊤) (x₀ : V) :
    Transitive (normalizer (Preservers K (fun t : V => orbit (A : Subgroup G) t) : Set K)) V := by
  let P : Subgroup G := A
  let H := Preservers K (fun t : V => orbit P t)
  let D := normalizer (H : Set K)
  have incl (x : V) : orbit P x ⊆ orbit D x := by
    rw [← fixed_orbits P f act x]
    rintro y ⟨b,e⟩
    exact ⟨⟨b.val,le_normalizer b.2⟩,e⟩
  have layer (x : V) : {v | c v = c x}.ncard = 2*p^n := by rw [← h.orbit_eq,size]
  have small (x : V) := Transfer.sylow_size A odd x (size x)
  obtain ⟨a,ha,x,no⟩ := swap_some A odd cyc size gen x₀
  have mem : a • x ∈ orbit D x := ⟨⟨f a,lift_normalizer ha f act⟩,act _ _⟩
  have eq := h.split_layer layer small (h.color a x).symm no
  have whole (z : V) : z ∈ orbit D x := by
    obtain ⟨k,hk,hz⟩ := reaches_either A odd h stab tr f act size z x
    have m : k • z ∈ orbit P x ∪ orbit P (a • x) := by rw [eq]; exact hz
    have q : k • z ∈ orbit D x := by
      rcases m with m|m
      · exact incl _ m
      · rw [← orbit_eq_iff.mpr mem]
        exact incl _ m
    obtain ⟨u,hu⟩ := q
    let d : D := ⟨k,hk⟩
    change u • x = k • z at hu
    exact ⟨d⁻¹*u,by change (d⁻¹*u) • x = z; rw [mul_smul,hu]; exact inv_smul_smul d z⟩
  intro u v
  apply mem_orbit_iff.mp
  rw [orbit_eq_iff.mpr (whole u)]
  exact whole v

omit [Finite G] [Finite K] [Fact p.Prime] in
theorem few_four {m : ℕ} (u : Incidence G R c)
    {A : Subgroup G} {B : Subgroup K} (le : 4 ≤ p)
    (layer : ∀ a, {v | c v = c a}.ncard = 2*m)
    (size : ∀ a : V, (orbit A a).ncard = m) (x : V)
    (e : ∀ a : V, orbit B a = orbit A a) : Few B V p := by
  obtain ⟨b,hb⟩ := u.label layer size x
  let : Nonempty V := ⟨x⟩
  let i : Bool × Bool ↪ Fin p := (Finite.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using le))
  let j := fun z : V => i (c z,b z)
  refine ⟨Function.invFun j,fun v => ⟨j v,?_⟩⟩
  have eq := i.injective (show j (Function.invFun j (j v)) = j v from
    Function.invFun_eq ⟨v,rfl⟩)
  rw [e]
  exact (hb _ _ (congrArg Prod.fst eq)).mp (congrArg Prod.snd eq)



end Gillibert.Symmetry
end
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Symmetry
open Subgroup
variable {G : Type} [Group G] [Finite G] {p n : ℕ}
open MulAction Two.Layer Two.Product General.ManyPower
variable {V K : Type} [Group K] [MulAction K V] [MulAction G V] {R : V → V → Prop} {c : V → Bool}

variable [Finite V] [Finite K] [Fact p.Prime]

theorem tour (A : Sylow p G) (le : 4 ≤ p)
    (h : Incidence G R c) (vt : VT R) (stab : Stable K R) (tr : Transitive K V)
    (f : G →* K) (act : ∀ g : G, ∀ x : V, f g • x = g • x)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (size : ∀ x : V, (orbit G x).ncard = 2*p^n)
    (gen : ∀ M : Subgroup G, (∀ x : V, stabilizer G x ≤ M) → M = ⊤) (x₀ : V) :
    Tour R := by
  let P : Subgroup G := A
  let H := Preservers K (fun t : V => orbit P t)
  let D := normalizer (H : Set K)
  let C := Preservers K c
  let W := H.subgroupOf D
  let U := H.subgroupOf C
  have hd : H ≤ D := le_normalizer
  have hc : H ≤ C := by
    intro k hk x
    have mem : k • x ∈ orbit P x := orbit_eq_iff.mp (hk x)
    obtain ⟨g,e⟩ := mem
    rw [← e]
    exact h.color g.val x
  have so (x : V) : orbit U x = orbit P x :=
    (smaller_orbit hc x).trans (fixed_orbits P f act x)
  have sw (x : V) : orbit W x = orbit P x :=
    (smaller_orbit hd x).trans (fixed_orbits P f act x)
  have : W.Normal := normal_subgroupOf_of_le_normalizer (show D ≤ D from le_rfl)
  have odd : 2 < p := by omega
  have t : Transitive D V := transitive_blocks A odd h stab tr f act cyc size gen x₀
  have layer (x : V) : {v | c v = c x}.ncard = 2*p^n := by rw [← h.orbit_eq,size]
  have small (x : V) := Transfer.sylow_size A odd x (size x)
  have few : Few W V p := few_four h le layer small x₀ sw
  have u := color_incidence h stab f act
  obtain ⟨L,sub,hl⟩ := u.four_layers vt layer (fun x => (congrArg Set.ncard (so x)).trans (small x)) x₀
  have hw : Layers W L := by
    refine ⟨hl.toBase,?_,?_⟩
    · intro w x y b
      exact hl.stable (⟨⟨w.val.val,hc w.2⟩,w.2⟩ : U) b
    · intro x y z b d
      apply mem_orbit_iff.mp
      rw [sw,← so]
      exact mem_orbit_iff.mpr (hl.follows b d)
  exact (power_orbits t few hw (fun x => (congrArg Set.ncard (sw x)).trans (small x))).mono sub



end Gillibert.Symmetry
end
end

section
/- Equal cyclic orders give a matching between any two layers by Hall's theorem. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
open Finset
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem count_coset [Fintype G] (s : S) (c : Cycles (s : G)) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) = c).card =
      orderOf (s : G) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  rw [← Nat.card_zpowers]
  let A := Subgroup.zpowers (s : G)
  let _ := Fintype.ofFinite A
  change _ = Nat.card A
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have h (x : G) : (Quotient.mk _ x : Cycles (s:G)) = Quotient.mk _ z ↔ x*z⁻¹ ∈ A :=
    by rw [eq_comm,Quotient.eq,QuotientGroup.rightRel_apply]
  refine card_bij' (fun x hx => (⟨x*z⁻¹,(h x).mp (mem_filter.mp hx).2⟩ : A))
    (fun a _ => a.val*z) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (by rw [mul_inv_cancel_right]; exact a.2)⟩
  · intro x _
    exact inv_mul_cancel_right _ _
  · intro a _
    exact Subtype.ext (mul_inv_cancel_right _ _)

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  let _ := Fintype.ofFinite (Cycles (s : G))
  let p := fun x : G => (Quotient.mk _ x : Cycles (s:G))
  rw [card_filter,← sum_fiberwise _ p]
  calc
    _ = ∑ c : Cycles (s : G), if c ∈ D then orderOf (s : G) else 0 := by
      apply sum_congr rfl
      intro c _
      have h : ∑ x ∈ univ.filter (fun x => p x = c), (if p x ∈ D then 1 else 0) =
          ∑ _x ∈ univ.filter (fun x => p x = c), (if c ∈ D then (1:ℕ) else 0) :=
        sum_congr rfl fun x hx => if_congr (by rw [(mem_filter.mp hx).2]) rfl rfl
      rw [h,sum_const,show (univ.filter fun x => p x = c).card = _ from count_coset s c]
      split <;> simp
    _ = _ := by rw [← sum_filter]; simp

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) ≃ Cycles (t : G), ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t:G))
  let R (c : Cycles (s:G)) (d : Cycles (t:G)) :=
    ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d
  have pos := orderOf_pos (s : G)
  have hc : Nat.card (Cycles (s:G)) = Nat.card (Cycles (t:G)) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [General.classes_mul_order,eq,General.classes_mul_order]
  suffices ∃ f, Function.Injective f ∧ ∀ x, R x (f x) by
    obtain ⟨f,inj,hf⟩ := this
    exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,hc⟩),hf⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro D
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← count_layer s D,eq,← count_layer t]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Quotient.mk _ x,(mem_filter.mp hx).2,x,rfl,rfl⟩⟩

theorem layer_permutation [Finite G] (σ : Equiv.Perm S)
    (ord : ∀ s : S, orderOf (s:G) = orderOf (σ s:G)) (ne : ∀ s, σ s ≠ s) :
    ∃ f : Equiv.Perm (Vertex G S), ∀ v, (f v).1 = σ v.1 ∧ (gGraph G S).Adj v (f v) := by
  choose e he using fun s : S => layer_matching s (σ s) (ord s)
  refine ⟨Equiv.sigmaCongr σ e,?_⟩
  rintro ⟨s,c⟩
  exact ⟨rfl,(ne s).symm,he s c⟩


end Gillibert.Core
end

section
/- A directed version of the maximal-trail argument, allowing multiple edges and loops.
   Labels E have tails l, and the head map is a permutation of the tail map. -/
namespace Gillibert.Core.Directed
open scoped Classical
open Finset
variable {E A : Type} {l r : E → A} {x y z : A} {e : E} {s t : List E}

inductive Trail (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trail l r x x []
  | cons (e : E) {y : A} {s : List E} :
      Trail l r (r e) y s → Trail l r (l e) y (e :: s)

theorem Trail.append (p : Trail l r x y s) (q : Trail l r y z t) :
    Trail l r x z (s ++ t) := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Trail.split (p : Trail l r x y s) (h : e ∈ s) :
    ∃ a b, s = a ++ e::b ∧ Trail l r x (l e) a ∧ Trail l r (r e) y b := by
  induction p with
  | nil => simp at h
  | @cons i y s step ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact ⟨[],s,rfl,.nil _,step⟩
    · obtain ⟨a,b,eq,h₁,h₂⟩ := ih hs
      exact ⟨i::a,b,by rw [eq]; rfl,.cons _ h₁,h₂⟩

theorem Trail.boundary [DecidableEq E] (p : Trail l r x y s)
    (nd : s.Nodup) (f : A → ℤ) :
    ∑ e ∈ s.toFinset, (f (l e) - f (r e)) = f x - f y := by
  induction p with
  | nil => simp
  | @cons i y s _ ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),ih hs]
    abel

theorem Trail.first (h : Trail l r x y (e :: s)) : x = l e := by
  cases h
  rfl

theorem Trail.chain (p : Trail l r x y s) :
    s.IsChain (fun i j => r i = l j) := by
  induction p with
  | nil => simp
  | @cons i y s step ih =>
    cases s with
    | nil => simp
    | cons j u =>
      apply List.isChain_cons_cons.mpr
      exact ⟨step.first,ih⟩

theorem euler [Finite E] [Nonempty E] (l r : E → A)
    (balanced : ∃ f : Equiv.Perm E, ∀ e, l (f e) = r e)
    (linked : ∀ U : Set A, (∃ i, r i ∈ U) →
      (∀ i, r i ∈ U → l i ∈ U) → ∀ i, r i ∈ U) :
    ∃ s : List E, s.Nodup ∧ (∀ i, i ∈ s) ∧ s.IsChain (fun i j => r i = l j) := by
  let _ := Fintype.ofFinite E
  let T := {t : Finset E // ∃ x y s, Trail l r x y s ∧ s.Nodup ∧ s.toFinset = t}
  let i₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l i₀,l i₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨t,mt⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,tr,nd,eq⟩ := t.property
  have incoming : ∀ {a b u}, Trail l r a b u → s.Perm u →
      ∀ i, r i = a → i ∈ s := by
    intro a b u p perm i h
    subst a
    by_contra miss
    have nd' := List.nodup_cons.mpr ⟨show i ∉ u from fun h => miss (perm.mem_iff.mpr h),
      perm.nodup_iff.mp nd⟩
    have le := mt ⟨_,_,_,_,.cons i p,nd',rfl⟩
    change (i::u).toFinset.card ≤ t.val.card at le
    rw [← eq,List.toFinset_card_of_nodup nd',List.toFinset_card_of_nodup nd,
        List.length_cons,perm.length_eq] at le
    omega
  have closes : x = y := by
    by_contra ne
    let f : A → ℤ := fun a => if a=x then 1 else 0
    have le : ∑ i ∈ s.toFinset, (f (l i) - f (r i)) ≤
        ∑ i, (f (l i) - f (r i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ h
      have hn : r i ≠ x := fun e => h (List.mem_toFinset.mpr (incoming tr (.refl _) i e))
      simp [f,hn]; split <;> decide
    obtain ⟨σ,hσ⟩ := balanced
    have same := Equiv.sum_comp σ (fun i => f (l i))
    simp only [hσ] at same
    rw [tr.boundary nd,Finset.sum_sub_distrib,same,sub_self] at le
    simp [f,Ne.symm ne] at le
  subst y
  let U := {a | ∃ u, Trail l r a a u ∧ s.Perm u}
  have back (i : E) (h : r i ∈ U) : i ∈ s := by
    obtain ⟨u,p,perm⟩ := h
    exact incoming p perm i rfl
  have stable (i : E) (h : r i ∈ U) : l i ∈ U := by
    obtain ⟨a,b,e,p,q⟩ := tr.split (back i h)
    exact ⟨(i::b) ++ a,(Trail.cons i q).append p,by rw [e]; exact List.perm_append_comm⟩
  have seed : ∃ i, r i ∈ U := by
    cases s with
    | nil =>
      have le := mt ⟨_,_,_,[i₀],.cons i₀ (.nil _),by simp,rfl⟩
      change [i₀].toFinset.card ≤ t.val.card at le
      simp [← eq] at le
    | cons i p =>
      obtain ⟨σ,hσ⟩ := balanced
      refine ⟨σ.symm i,?_⟩
      rw [← hσ, σ.apply_symm_apply]
      rw [← tr.first]
      exact ⟨_,tr,.refl _⟩
  exact ⟨s,nd,fun i => back i (linked U seed stable i),tr.chain⟩

end Gillibert.Core.Directed
end

section
/- An interchangeable class of departures forms a complete bipartite graph
with its set of matched arrivals. Collapse each such class to a node,
then use the vertices of the original graph as arcs of a directed tour. -/
open scoped Classical
namespace Gillibert.Core
variable {V : Type} [Finite V]

theorem stable_iff (f : Equiv.Perm V) (P : V → Prop)
    (step : ∀ v, P (f v) → P v) (v : V) : P v ↔ P (f v) := by
  refine ⟨fun h => ?_,step v⟩
  let g : Subtype P → Subtype P := fun u => ⟨f.symm u.1, step _ (by simpa using u.2)⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.symm.injective
    (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective inj ⟨v,h⟩
  have e : f.symm w = v := congrArg Subtype.val hw
  rw [← e,f.apply_symm_apply]
  exact w.property

theorem switch_path [DecidableEq V] {A : Type} [Nonempty V] {Γ : SimpleGraph V}
    (f : Equiv.Perm V) (c : V → A)
    (edge : ∀ i j, c i = c j → Γ.Adj i (f j))
    (linked : ∀ P : V → Prop, (∀ v, P v ↔ P (f v)) →
      (∀ i j, c i = c j → (P i ↔ P j)) → ∀ i j, P i → P j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let l := fun v => c (f.symm v)
  have link : ∀ U : Set A, (∃ i, c i ∈ U) →
      (∀ i, c i ∈ U → l i ∈ U) → ∀ i, c i ∈ U := by
    rintro U ⟨i,hi⟩ back j
    let P := fun k => c k ∈ U
    refine linked P (stable_iff f P ?_) (fun x y e => by simp [P,e]) i j hi
    intro k hk
    simpa [l] using back (f k) hk
  obtain ⟨s,nd,all,chain⟩ := Directed.euler l c ⟨f,fun v => by simp [l]⟩ link
  refine path_of_order s ?_ (chain.imp ?_) nd all
  · intro e
    simpa [e] using all (Classical.arbitrary V)
  · intro i j h
    simpa using edge i (f.symm j) h


end Gillibert.Core
end

section
/- A cyclic schedule of layers works if all transitions but possibly one
are unions of complete bipartite components. The final arbitrary matching
does not break connectivity. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem square_of_permute {v w u q : Vertex G S} (e : v.1 = u.1) (e' : w.1 = q.1)
    (perm : (Subgroup.zpowers (v.1 : G) : Set G) * (Subgroup.zpowers (w.1 : G) : Set G) =
      (Subgroup.zpowers (w.1 : G) : Set G) * (Subgroup.zpowers (v.1 : G) : Set G))
    (vw : (gGraph G S).Adj v w) (uw : (gGraph G S).Adj u w) (uq : (gGraph G S).Adj u q) :
    (gGraph G S).Adj v q := by
  obtain ⟨ne,x,hvx,hwx⟩ := vw
  obtain ⟨_,y,huy,hwy⟩ := uw
  obtain ⟨_,z,huz,hqz⟩ := uq
  have a : z*y⁻¹ ∈ Subgroup.zpowers (v.1:G) := by
    rw [e]
    exact (pt_eq _ _ _).mp (((pt_rep_iff u _).mpr huy).trans
      ((pt_rep_iff u _).mpr huz).symm)
  have b : y*x⁻¹ ∈ Subgroup.zpowers (w.1:G) := (pt_eq _ _ _).mp
    (((pt_rep_iff w _).mpr hwx).trans ((pt_rep_iff w _).mpr hwy).symm)
  have ab : z*x⁻¹ ∈ (Subgroup.zpowers (q.1:G) : Set G) * (Subgroup.zpowers (v.1:G) : Set G) := by
    rw [← e',← perm]
    exact ⟨_,a,_,b,by group⟩
  have h := (adj_product v.1 q.1 x z).mpr ⟨e' ▸ ne,ab⟩
  rwa [(pt_rep_iff v _).mpr hvx,(pt_rep_iff q _).mpr hqz] at h

theorem ignore_one {T : Type} [Finite T] {σ : Equiv.Perm T}
    (cyc : σ.IsCycleOn Set.univ) (b : T) (P : T → Prop)
    (step : ∀ t, t ≠ b → (P t ↔ P (σ t))) (s t : T) : P s ↔ P t := by
  have all (r : T) : P r ↔ P (σ r) := by
    by_cases h : P b
    · exact stable_iff σ P (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).mpr hx) r
    · apply not_iff_not.mp
      exact stable_iff σ (fun v => ¬P v) (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).not.mpr hx) r
  obtain ⟨n,rfl⟩ := cyc.exists_pow_eq' (Set.toFinite _) (Set.mem_univ s) (Set.mem_univ t)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (all _)

theorem at_witness (P : Vertex G S → Prop)
    (same : ∀ x : G, ∀ s t : S, P (point s x) ↔ P (point t x))
    (hc : (gGraph G S).Connected) (v w : Vertex G S) (hv : P v) : P w := by
  have h := hc.preconnected v w
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hv
  | @tail a b _ adj ih =>
    obtain ⟨_,x,ha,hb⟩ := adj
    have e := same x a.1 b.1
    rw [(pt_rep_iff a _).mpr ha,(pt_rep_iff b _).mpr hb] at e
    exact e.mp ih

theorem path_of_schedule [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) (b : S)
    (perm : ∀ s : S, s ≠ b →
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) =
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  obtain ⟨f,hf⟩ := layer_permutation σ (fun s => General.equal_orders vt s (σ s)) ne
  let c (v : Vertex G S) := {w | w.1 = σ v.1 ∧ (gGraph G S).Adj v w}
  have sub (v u w : Vertex G S) (e : v.1 = u.1) (good : v.1 ≠ b) (h : w ∈ c v) (k : w ∈ c u) :
      c u ⊆ c v := by
    intro q hq
    refine ⟨e.symm ▸ hq.1,square_of_permute e (h.1.trans (by rw [e]; exact hq.1.symm))
      ?_ h.2 k.2 hq.2⟩
    rw [h.1]
    exact perm _ good
  refine switch_path f c (fun i j e => (show f j ∈ c i from e.symm ▸ hf j).2) ?_
  intro P matchP color
  refine at_witness P ?_ hc
  intro x
  apply ignore_one cyc b
  intro s good
  let v := point s x
  let w := point (σ s) x
  let u := f.symm w
  have hw : w ∈ c v := ⟨rfl,adj_pt s (σ s) x (ne s).symm⟩
  have hw' : w ∈ c u := by
    have hu : f u ∈ c u := hf _
    rwa [show f u = w from f.apply_symm_apply w] at hu
  have e : v.1 = u.1 := σ.injective (hw.1.symm.trans hw'.1)
  have eq := Set.Subset.antisymm (sub u v w e.symm (e ▸ good) hw' hw) (sub v u w e good hw hw')
  have := (color v u eq).trans (matchP u)
  rwa [show f u = w from f.apply_symm_apply w] at this

theorem path_of_permute [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (perm : ∀ s t : S, (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) =
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact path_of_schedule hc vt σ cyc (Classical.arbitrary _) fun s _ => perm s _

theorem path_of_comm [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (comm : ∀ x y : G, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_permute hc vt
  intro s t
  ext x
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,comm _ _⟩


end Gillibert.Core
end

section
/-! # A cyclic orientation through all tag classes -/
namespace Gillibert.General.ManyPower
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer MulAction Relation
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {p n : ℕ}

def arcs (σ : Equiv.Perm S) (x y : Vertex G S) :=
  (gGraph G S).Adj x y ∧ σ x.1 = y.1

theorem orientation [Nontrivial S] (hc : (gGraph G S).Connected)
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) : Base (arcs σ) := by
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  have step (x : G) (s : S) : arcs σ (point s x) (point (σ s) x) :=
    ⟨adj_pt s (σ s) x (ne s).symm,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := pt_covers a
    exact ⟨point (σ a.1) x,hx ▸ step x a.1⟩
  · intro a
    obtain ⟨x,hx⟩ := pt_covers a
    have := step x (σ.symm a.1)
    rw [σ.apply_symm_apply,hx] at this
    exact ⟨_,this⟩
  · intro a b
    refine Core.at_witness (EqvGen (arcs σ) a) ?_ hc a b (.refl a)
    intro x
    apply Core.ignore_one cyc (Classical.arbitrary S)
    intro s _
    have rel := EqvGen.rel _ _ (step x s)
    exact ⟨fun h => .trans _ _ _ h rel,fun h => .trans _ _ _ h (.symm _ _ rel)⟩

omit [Finite G] in
theorem tag_count (s : S) :
    {v : Vertex G S | v.1 = s}.ncard = Nat.card (Cycles (s:G)) := by
  let A := {v : Vertex G S | v.1 = s}
  let f : Cycles (s:G) → A := fun u => ⟨⟨s,u⟩,rfl⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => sigma_mk_injective (β := fun u : S => Cycles (u:G))
      (congrArg Subtype.val h),?_⟩
    rintro ⟨⟨u,c⟩,h⟩
    change u = s at h
    subst u
    exact ⟨c,rfl⟩
  exact (Nat.card_coe_set_eq A).symm.trans (Nat.card_congr (Equiv.ofBijective f bij)).symm

variable {H : Type} [Group H] [MulAction H (Vertex G S)]

theorem tag_layers [Nontrivial S] (hc : (gGraph G S).Connected)
    (fiber : ∀ x : Vertex G S, orbit H x = {y | y.1 = x.1})
    (s : Stable H (gGraph G S).Adj) (σ : Equiv.Perm S)
    (cyc : σ.IsCycleOn Set.univ) : Layers H (arcs σ) := by
  have same (g : H) (x : Vertex G S) : (g • x).1 = x.1 := by
    change g • x ∈ {y : Vertex G S | y.1 = x.1}
    rw [← fiber]
    exact ⟨g,rfl⟩
  refine ⟨orientation hc σ cyc,?_,?_⟩
  · intro g x y h
    exact ⟨s g h.1,by rw [same,same,h.2]⟩
  · intro x y z hy hz
    apply mem_orbit_iff.mp
    rw [fiber]
    exact hz.2.symm.trans hy.2

theorem tag_few {K : Subgroup H} (small : Nat.card S ≤ p) [Nonempty S]
    (fiber : ∀ x : Vertex G S, orbit K x = {y | y.1 = x.1}) :
    Few K (Vertex G S) p := by
  let i : S ↪ Fin p := (Finite.equivFin S).toEmbedding.trans (Fin.castLEEmb small)
  let f := Function.invFun i
  refine ⟨fun j => point (f j) 1,fun v => ⟨i v.1,?_⟩⟩
  rw [fiber]
  exact (Function.leftInverse_invFun i.injective v.1).symm

theorem by_group [Finite H] [Nontrivial S] [Fact p.Prime] {K : Subgroup H} [K.Normal]
    (hc : (gGraph G S).Connected) (tr : Transitive H (Vertex G S))
    (small : Nat.card S ≤ p) (a : S) (card : Nat.card (Cycles (a:G)) = p^n)
    (fiber : ∀ x : Vertex G S, orbit K x = {y | y.1 = x.1})
    (s : Stable K (gGraph G S).Adj) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have tour := power_orbits (n := n) tr (tag_few small fiber)
    (tag_layers hc fiber s σ cyc) (fun x => by
      rw [normal_card (W := K) tr x (point a 1),fiber,tag_count]
      exact card)
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path (point a 1)


end
end Gillibert.General.ManyPower
end

section
/-! # The right translation action and its Sylow p-subgroups -/
namespace Gillibert.General.ManyPower
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two.Layer Gillibert.Two.Product MulAction
open scoped Classical Pointwise
noncomputable section

local instance actionPowerRight {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {G : Type} [Group G] {S : Set G} {p n : ℕ}

theorem right_orbit (v : Vertex G S) : orbit G v = {w | w.1 = v.1} := by
  ext w
  constructor
  · rintro ⟨g,rfl⟩
    rfl
  · intro h
    obtain ⟨x,hx⟩ := pt_covers v
    obtain ⟨y,hy⟩ := pt_covers w
    refine ⟨y⁻¹*x,right_of_tag ((Core.pt_rep_iff _ _).mp hx)
      ((Core.pt_rep_iff _ _).mp hy) (Eq.symm h) ?_⟩
    group

theorem right_stable : Stable G (gGraph G S).Adj := by
  rintro g a b ⟨d,x,hx,kx⟩
  have move (v : Vertex G S) (e : Quotient.mk _ x = v.2) :
      g • v = point v.1 (x*g⁻¹) :=
    (congrArg (g • ·) ((Core.pt_rep_iff v x).mpr e).symm).trans (point_right _ _ _)
  rw [move a hx,move b kx]
  exact adj_pt _ _ _ d

variable [Finite G] [Fact p.Prime] (P : Sylow p G)

theorem sylow_tag (vt : IsVertexTransitive (gGraph G S)) (a : S) (card : Nat.card (Cycles (a:G)) = p^n)
    (v : Vertex G S) : orbit P v = {w | w.1 = v.1} := by
  have : Finite (Vertex G S) := finite_vertex
  exact (sylow_orbit P v (n := n) (by rw [right_orbit,tag_count,equal_classes vt _ a,card])).trans
    (right_orbit v)

theorem by_sylow [Nontrivial S] (hc : (gGraph G S).Connected)
    (small : Nat.card S ≤ p) (fiber : ∀ v : Vertex G S, orbit P v = {w | w.1 = v.1})
    (align : Aligned (⊥ : Subgroup P) (Vertex G S)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  have eq (v : Vertex G S) : orbit (⊤ : Subgroup P) v = {w | w.1 = v.1} := by
    rw [← fiber]
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g.val,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨⟨g,Subgroup.mem_top _⟩,rfl⟩
  have tour := aligned_tour P.isPGroup' (tag_few small eq)
    (tag_layers hc eq (fun g => right_stable g.val.val) σ cyc)
    (B := ⊥) inferInstance semi_bot align
  exact (tour.mono (R := (gGraph G S).Adj) (fun _ _ h => h.1)).path
    (point (Classical.arbitrary S) 1)

theorem adjust (φ : MulAut G) :
    ∃ (g : G) (f : MulAut P), ∀ x : P, (f x : G) = g * φ x * g⁻¹ := by
  obtain ⟨g,hg⟩ := exists_smul_eq G (φ • P) P
  let ψ : MulAut G := MulAut.conj g * φ
  have eq : ψ • P = P := by
    rw [show ψ = MulAut.conj g * φ from rfl,mul_smul,← Sylow.smul_def,hg]
  have lift (Q : Sylow p G) (h : ψ • P = Q) : ∃ f : P ≃* Q, ∀ x : P, (f x : G) = ψ x := by
    subst Q
    exact ⟨Subgroup.equivSMul ψ (P : Subgroup G),fun _ => rfl⟩
  obtain ⟨f,hf⟩ := lift P eq
  exact ⟨g,f,hf⟩


end
end Gillibert.General.ManyPower
end

section
open scoped Classical
noncomputable section
namespace Gillibert.Symmetry
open Subgroup
variable {G : Type} [Group G] [Finite G] {p n : ℕ}
open MulAction Two.Layer Two.Product General.ManyPower
open OMA.S_gillibert_ggraph_lovasz Gillibert
local instance actionGraph {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {S : Set G}

omit [Finite G] in
theorem cyclic_stabilizer (v : Vertex G S) : IsCyclic (stabilizer G v) := by
  obtain ⟨s,x,rfl⟩ := (show ∃ s x, point s x = v from ⟨v.1,pt_covers v⟩)
  let F : MulAut G := MulAut.conj x⁻¹
  have eq : stabilizer G (point s x) = (zpowers (s:G)).map F.toMonoidHom := by
    ext a
    rw [mem_stabilizer_iff,point_right,pt_eq,mul_inv_rev,inv_inv,← mul_assoc]
    constructor
    · intro h
      exact ⟨_,h,show x⁻¹*(x*a*x⁻¹)*(x⁻¹)⁻¹ = a by group⟩
    · rintro ⟨b,hb,rfl⟩
      change x*(x⁻¹*b*(x⁻¹)⁻¹)*x⁻¹ ∈ zpowers (s:G)
      simpa [mul_assoc] using hb
  rw [eq]
  exact isCyclic_of_surjective _ (F.toMonoidHom.subgroupMap_surjective _)

omit [Finite G] in
theorem generate (hc : (gGraph G S).Connected)
    (M : Subgroup G) (incl : ∀ v : Vertex G S, stabilizer G v ≤ M) : M = ⊤ := by
  apply top_unique
  rw [← Core.generates hc]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  let s : S := ⟨g,hg⟩
  apply incl (point s 1)
  rw [mem_stabilizer_iff,point_right,pt_eq]
  simp [s]

theorem path_of_double_large (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    (hp : p.Prime) (le : 4 ≤ p) (card : Nat.card (Cycles (s:G)) = 2*p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  have : Fact p.Prime := ⟨hp⟩
  let Γ := gGraph G S
  let K := Γ ≃g Γ
  have : Finite K := DFunLike.finite _
  let A : Sylow p G := Classical.arbitrary _
  have h := incidence_of_pair hc s t ne all
  let f : G →* K := {
    toFun := fun g => ⟨MulAction.toPerm g,h.act g⟩
    map_one' := by ext a : 1; exact one_smul G a
    map_mul' := by intro a b; ext v : 1; exact mul_smul a b v }
  have layer (x : Vertex G S) : (orbit G x).ncard = 2*p^n := by
    rw [right_orbit,tag_count,General.equal_classes vt x.1 s,card]
  have stab : Stable K Γ.Adj := fun g {_ _} e => g.map_adj_iff.mpr e
  exact (tour A le h (Two.Product.vt_of_graph vt) stab vt f (fun _ _ => rfl)
    cyclic_stabilizer layer (generate hc) (point s 1)).path (point s 1)



end Gillibert.Symmetry
end
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


variable {Y : Type} [MulAction G Y] {q : V → Y} [W.Normal]

theorem quotient_action (proj : Projection W q) :
    ∃ _ : MulAction (G ⧸ W) Y, ∀ (g : G) (y : Y), (QuotientGroup.mk (s := W) g) • y = g • y := by
  let f := toPermHom G Y
  have sub : W ≤ f.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro y
    obtain ⟨x,rfl⟩ := proj.onto y
    change g • q x = q x
    rw [← proj.act]
    exact proj.quot_eq ⟨g,hg⟩ x
  exact ⟨MulAction.compHom Y (QuotientGroup.lift W f sub),fun _ _ => rfl⟩

omit [W.Normal] in
theorem quotient_color (proj : Projection W q) (h : Product.Incidence G R c) :
    ∃ col : Y → Bool, ∀ x, col (q x) = c x := by
  let k := Function.surjInv proj.onto
  refine ⟨fun y => c (k y),?_⟩
  intro x
  have e : q (k (q x)) = q x := Function.surjInv_eq proj.onto _
  obtain ⟨g,hg⟩ := (proj.fibers _ _).mp e
  exact (congrArg c hg.symm).trans (h.color g x)

variable [MulAction (G ⧸ W) Y]
    (act : ∀ (g : G) (y : Y), (QuotientGroup.mk (s := W) g) • y = g • y)
include act

theorem incidence (proj : Projection W q) (h : Product.Incidence G R c)
    {col : Y → Bool} (qc : ∀ x, col (q x) = c x) :
    Product.Incidence (G ⧸ W) (imageRel q R) col := by
  refine ⟨proj.image_base h.base,?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨a,b,rfl,rfl,e⟩
    exact ⟨b,a,rfl,rfl,h.sym e⟩
  · rintro _ _ ⟨a,b,rfl,rfl,e⟩
    rw [qc,qc,h.swap e]
  · intro z x y e
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective W z
    rw [QuotientGroup.mk'_apply,act,act]
    exact proj.image_stable h.stable g e
  · intro z x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective W z
    obtain ⟨v,rfl⟩ := proj.onto x
    rw [QuotientGroup.mk'_apply,act,← proj.act,qc,qc,h.color]
  · rintro _ _ _ _ ⟨a,b,rfl,rfl,e⟩ ⟨x,y,rfl,rfl,d⟩ same
    rw [qc,qc] at same
    obtain ⟨g,ga,gb⟩ := h.arcs e d same
    exact ⟨QuotientGroup.mk g,by rw [act,← proj.act,ga],by rw [act,← proj.act,gb]⟩

theorem stabilizer_map (proj : Projection W q) (x : V) :
    stabilizer (G ⧸ W) (q x) = (stabilizer G x).map (QuotientGroup.mk' W) := by
  ext u
  constructor
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective W u
    intro h
    rw [mem_stabilizer_iff,QuotientGroup.mk'_apply,act,← proj.act] at h
    obtain ⟨k,e⟩ := (proj.fibers _ _).mp h
    apply Subgroup.mem_map.mpr
    refine ⟨k.val⁻¹ * g,?_,?_⟩
    · rw [mem_stabilizer_iff,mul_smul,← show k.val • x = _ from e,inv_smul_smul]
    · have ek : (QuotientGroup.mk' W) k.val = 1 := (QuotientGroup.eq_one_iff _).mpr k.2
      rw [map_mul,map_inv,ek,inv_one,one_mul]
  · rintro ⟨g,hg,rfl⟩
    rw [mem_stabilizer_iff,QuotientGroup.mk'_apply,act,← proj.act,mem_stabilizer_iff.mp hg]

theorem cyclic (proj : Projection W q) (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (y : Y) :
    IsCyclic (stabilizer (G ⧸ W) y) := by
  obtain ⟨x,rfl⟩ := proj.onto y
  rw [stabilizer_map act proj]
  exact isCyclic_of_surjective _ ((QuotientGroup.mk' W).subgroupMap_surjective _)

theorem product_size [Finite G] (proj : Projection W q) (x : V) :
    (orbit W x).ncard * (orbit (G ⧸ W) (q x)).ncard = (orbit G x).ncard := by
  let H := stabilizer G x
  have eq := index_equation W x
  rw [orbit_card (G ⧸ W),stabilizer_map act proj,Subgroup.index_map,
    QuotientGroup.ker_mk',MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective W),
    Subgroup.index_top,mul_one]
  have ix : W.relIndex H * (H ⊔ W).index = W.index := by
    rw [← Subgroup.relIndex_sup_right]
    exact Subgroup.relIndex_mul_index le_sup_right
  have pos : 0 < W.relIndex H := by
    change 0 < (W.subgroupOf H).index
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← mul_assoc,mul_comm (W.relIndex H),mul_assoc,ix]
  exact eq

end
end Gillibert.Transfer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


theorem Paired.equal (h : Product.Incidence G R c) (sym : Paired G R c) (a b : V) :
    (orbit G a).ncard = (orbit G b).ncard := by
  obtain ⟨F,σ,act,rfl⟩ := sym.align h a b
  have eq : σ '' orbit G a = orbit G (σ a) := by
    ext z
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨F g,(act g a).symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨F.symm g • a,⟨_,rfl⟩,by simp [act]⟩
  rw [← eq,Set.ncard_image_of_injective _ σ.injective]

theorem map_seed_eq {F : MulAut G} {σ : R ≃r R} (act : ∀ g v, σ (g • v) = F g • σ v) :
    (seed p G V).map F.toMonoidHom = seed p G V := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact map_seed act hb
  · exact fun ha => ⟨F.symm a,map_seed (reverse_act act) ha,F.apply_symm_apply a⟩

variable {Y : Type} [MulAction G Y] {q : V → Y}

theorem descend (proj : Projection (seed p G V) q) {F : MulAut G} {σ : R ≃r R}
    (act : ∀ g v, σ (g • v) = F g • σ v) :
    ∃ f : Y → Y, ∀ x, f (q x) = q (σ x) := by
  let k := Function.surjInv proj.onto
  refine ⟨fun y => q (σ (k y)),?_⟩
  intro x
  have e : q (k (q x)) = q x := Function.surjInv_eq proj.onto _
  obtain ⟨g,hg⟩ := (proj.fibers _ _).mp e
  apply (proj.fibers _ _).mpr
  exact ⟨⟨_,map_seed act g.2⟩,(act g x).symm.trans (congrArg σ hg)⟩

theorem descend_iso (proj : Projection (seed p G V) q) {F : MulAut G} {σ : R ≃r R}
    (act : ∀ g v, σ (g • v) = F g • σ v) :
    ∃ τ : imageRel q R ≃r imageRel q R, ∀ x, τ (q x) = q (σ x) := by
  obtain ⟨f,hf⟩ := descend proj act
  obtain ⟨g,hg⟩ := descend proj (reverse_act act)
  have left : Function.LeftInverse g f := by
    intro y
    obtain ⟨x,rfl⟩ := proj.onto y
    rw [hf,hg,RelIso.symm_apply_apply]
  have right : Function.RightInverse g f := by
    intro y
    obtain ⟨x,rfl⟩ := proj.onto y
    rw [hg,hf,RelIso.apply_symm_apply]
  let e : Y ≃ Y := ⟨f,g,left,right⟩
  refine ⟨⟨e,?_⟩,hf⟩
  intro a b
  change imageRel q R (f a) (f b) ↔ imageRel q R a b
  constructor
  · rintro ⟨x,y,hx,hy,r⟩
    exact ⟨σ.symm x,σ.symm y,by rw [← hg,hx,left a],by rw [← hg,hy,left b],σ.symm.map_rel_iff.mpr r⟩
  · rintro ⟨x,y,rfl,rfl,r⟩
    exact ⟨σ x,σ y,(hf _).symm,(hf _).symm,σ.map_rel_iff.mpr r⟩

theorem paired [MulAction (G ⧸ seed p G V) Y] (proj : Projection (seed p G V) q)
    (action : ∀ (g : G) (y : Y), (QuotientGroup.mk (s := seed p G V) g) • y = g • y)
    (sym : Paired G R c) {col : Y → Bool} (qc : ∀ x, col (q x) = c x) :
    Paired (G ⧸ seed p G V) (imageRel q R) col := by
  obtain ⟨F,σ,act,swap⟩ := sym
  obtain ⟨τ,hτ⟩ := descend_iso proj act
  let W := seed p G V
  let D := QuotientGroup.congr W W F (map_seed_eq act)
  refine ⟨D,τ,?_,?_⟩
  · intro u y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective W u
    obtain ⟨x,rfl⟩ := proj.onto y
    change τ (QuotientGroup.mk (s := W) g • q x) = QuotientGroup.mk (s := W) (F g) • τ (q x)
    rw [action,action,← proj.act,hτ,hτ,act,proj.act]
  · intro y
    obtain ⟨x,rfl⟩ := proj.onto y
    rw [hτ,qc,qc,swap]

end
end Gillibert.Transfer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


theorem smaller [Finite G] [W.Normal] (ne : W ≠ ⊥) : Nat.card (G ⧸ W) < Nat.card G := by
  rw [← Subgroup.index_eq_card,← W.card_mul_index]
  exact lt_mul_of_one_lt_left (by rw [Subgroup.index_eq_card];exact Nat.card_pos)
    (Finite.one_lt_card_iff_nontrivial.mpr (W.nontrivial_iff_ne_bot.mpr ne))

theorem cancel_power {j m : ℕ} (odd : 2 < p) (e : p^j * m = 2*p^n) (pos : 0 < m) :
    m = 2*p^(n-j) := by
  have hp : 0 < p := by omega
  have le : j ≤ n := by
    by_contra! h
    have big := Nat.pow_le_pow_right hp (show n+1 ≤ j from h)
    have t := (big.trans (Nat.le_mul_of_pos_right (p^j) pos)).trans e.le
    rw [pow_succ'] at t
    exact (not_lt.mpr t) (Nat.mul_lt_mul_of_pos_right odd (by positivity))
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^j by positivity)
  rw [e,mul_left_comm,← pow_add,Nat.add_sub_of_le le]

theorem tour_bound [Finite G] [Finite V] [Fact p.Prime] (odd : 2 < p)
    (h : Product.Incidence G R c) (sym : Paired G R c)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (x : V)
    (size : (orbit G x).ncard = 2*p^n)
    (m : ℕ) (bound : Nat.card G ≤ m) : Tour R := by
  induction m generalizing G V n with
  | zero => exact (not_lt.mpr bound Nat.card_pos).elim
  | succ m ih =>
    have hp := (Fact.out : p.Prime)
    have sizes (v : V) : (orbit G v).ncard = 2*p^n := (sym.equal h v x).trans size
    by_cases ne : seed p G V = ⊥
    · have cop : ¬ p ∣ Nat.card (stabilizer G x) := by
        intro div
        obtain ⟨g,eg⟩ := exists_prime_orderOf_dvd_card' p div
        have pow : g ^ p = 1 := eg ▸ pow_orderOf_eq_one g
        have mem : g.val ∈ seed p G V := mem_seed (x := x)
          (congrArg (stabilizer G x).subtype pow) g.2
        rw [ne,Subgroup.mem_bot] at mem
        rw [show g = 1 from Subtype.ext mem,orderOf_one] at eg
        exact hp.ne_one eg.symm
      refine h.double_tour (n := n) (sym.vt h) x hp cop ?_ ?_
      · intro a
        rw [← h.orbit_eq,sizes]
      · rw [← size,orbit_card,Subgroup.index_mul_card]
    let W := seed p G V
    obtain ⟨Y,act,q,proj⟩ := exists_projection V W
    have : Finite Y := Finite.of_surjective q proj.onto
    apply lift odd h sym cyc sizes ne proj
    obtain ⟨a,action⟩ := quotient_action proj
    obtain ⟨col,qc⟩ := quotient_color proj h
    have little := incidence action proj h qc
    have pair := paired proj action sym qc
    let A : Sylow p G := Classical.choice inferInstance
    have le := seed_le A odd sizes cyc
    have gp : IsPGroup p W := A.isPGroup'.of_injective
      (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
    obtain ⟨j,hj⟩ := gp.card_orbit x
    rw [Nat.card_coe_set_eq] at hj
    have eq := (product_size action proj x).trans size
    rw [hj] at eq
    have pos : 0 < (orbit (G ⧸ W) (q x)).ncard := by
      rw [← Nat.card_coe_set_eq]
      have : Nonempty (orbit (G ⧸ W) (q x)) := ⟨q x,mem_orbit_self _⟩
      exact Nat.card_pos
    exact ih little pair (cyclic action proj cyc) (q x) (cancel_power odd eq pos)
      (Nat.le_of_lt_succ ((smaller ne).trans_le bound))

theorem tour [Finite G] [Finite V] (hp : p.Prime) (odd : 2 < p)
    (h : Product.Incidence G R c) (sym : Paired G R c)
    (cyc : ∀ x : V, IsCyclic (stabilizer G x)) (x : V)
    (size : (orbit G x).ncard = 2*p^n) : Tour R := by
  have : Fact p.Prime := ⟨hp⟩
  exact tour_bound odd h sym cyc x size _ le_rfl


end
end Gillibert.Transfer
end

section
open scoped Classical Pointwise
open MulAction
namespace Gillibert.Transfer
open Two Two.Layer
noncomputable section

variable {V G : Type} [Group G] [MulAction G V]
    {R : V → V → Prop} {c : V → Bool} {P W : Subgroup G} {p n : ℕ}


theorem Paired.cyclic (h : Product.Incidence G R c) (sym : Paired G R c) (x : V)
    (cyc : IsCyclic (stabilizer G x)) (y : V) : IsCyclic (stabilizer G y) := by
  obtain ⟨F,σ,act,rfl⟩ := sym.align h x y
  have eq : stabilizer G (σ x) = (stabilizer G x).map F.toMonoidHom := by
    ext a
    constructor
    · intro m
      refine ⟨F.symm a,mem_stabilizer_iff.mpr (σ.injective ?_),F.apply_symm_apply a⟩
      rw [act,MulEquiv.apply_symm_apply,mem_stabilizer_iff.mp m]
    · rintro ⟨b,hb,rfl⟩
      change F b • σ x = σ x
      rw [← act,mem_stabilizer_iff.mp hb]
  rw [eq]
  exact isCyclic_of_surjective _ (F.toMonoidHom.subgroupMap_surjective _)

open OMA.S_gillibert_ggraph_lovasz Gillibert
open Two.Product
local instance actionGraph {G : Type} [Group G] {S : Set G} : MulAction G (Vertex G S) := rightAction
variable {S : Set G}

theorem transport (F : MulAut G) (π : Equiv.Perm S)
    (mp : ∀ (u : S) (a : G), a ∈ Subgroup.zpowers (u:G) ↔ F a ∈ Subgroup.zpowers (π u : G)) :
    ∃ f : Vertex G S → Vertex G S, (∀ u x, f (point u x) = point (π u) (F x)) ∧
      ∀ a b, (gGraph G S).Adj a b → (gGraph G S).Adj (f a) (f b) := by
  choose k hk using (fun v : Vertex G S => pt_covers v)
  let f (v : Vertex G S) := point (π v.1) (F (k v))
  have msg (v : Vertex G S) (x : G) (eq : point v.1 x = v) :
      f v = point (π v.1) (F x) := by
    apply (pt_eq _ _ _).mpr
    rw [← map_inv,← map_mul,← mp]
    exact (pt_eq _ _ _).mp ((hk v).trans eq.symm)
  refine ⟨f,fun u x => msg (point u x) x rfl,?_⟩
  rintro a b ⟨ne,x,hx,hy⟩
  rw [msg a x ((Core.pt_rep_iff a x).mpr hx),msg b x ((Core.pt_rep_iff b x).mpr hy)]
  exact adj_pt _ _ _ (π.injective.ne ne)

theorem graph_paired (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    (F : MulAut G)
    (st : ∀ a : G, a ∈ Subgroup.zpowers (s:G) ↔ F a ∈ Subgroup.zpowers (t:G))
    (ts : ∀ a : G, a ∈ Subgroup.zpowers (t:G) ↔ F a ∈ Subgroup.zpowers (s:G)) :
    Paired G (gGraph G S).Adj (fun v => decide (v.1 = s)) := by
  let π := Equiv.swap s t
  have mp (u : S) (a : G) : a ∈ Subgroup.zpowers (u:G) ↔ F a ∈ Subgroup.zpowers (π u : G) := by
    rcases all u with rfl|rfl
    · simpa [π] using st a
    · simpa [π] using ts a
  obtain ⟨f,hf,af⟩ := transport F π mp
  obtain ⟨g,hg,ag⟩ := transport F.symm π.symm
    (fun u a => by simpa using (mp (π.symm u) (F.symm a)).symm)
  have left : Function.LeftInverse g f := by
    intro v
    obtain ⟨s,x,rfl⟩ := (show ∃ s x, point s x = v from ⟨v.1,pt_covers v⟩)
    simp [hf,hg]
  have right : Function.RightInverse g f := by
    intro v
    obtain ⟨s,x,rfl⟩ := (show ∃ s x, point s x = v from ⟨v.1,pt_covers v⟩)
    simp [hf,hg]
  let e : Equiv.Perm (Vertex G S) := ⟨f,g,left,right⟩
  refine ⟨F,⟨e,?_⟩,?_,?_⟩
  · intro a b
    change (gGraph G S).Adj (f a) (f b) ↔ _
    exact ⟨fun h => by simpa only [left a,left b] using ag _ _ h,af _ _⟩
  · intro a v
    obtain ⟨u,x,rfl⟩ := (show ∃ u x, point u x = v from ⟨v.1,pt_covers v⟩)
    change f (a • point u x) = F a • f (point u x)
    rw [point_right,hf,hf,point_right,map_mul,map_inv]
  · intro v
    obtain ⟨u,x,rfl⟩ := (show ∃ u x, point u x = v from ⟨v.1,pt_covers v⟩)
    change decide ((f (point u x)).1 = s) = !decide (u = s)
    rw [hf]
    change decide (π u = s) = _
    rcases all u with e|e <;> simp [e,π,ne.symm]

theorem path_of_paired_double [Finite G] (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (ne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t)
    (F : MulAut G)
    (st : ∀ a : G, a ∈ Subgroup.zpowers (s:G) ↔ F a ∈ Subgroup.zpowers (t:G))
    (ts : ∀ a : G, a ∈ Subgroup.zpowers (t:G) ↔ F a ∈ Subgroup.zpowers (s:G))
    (hp : p.Prime) (card : Nat.card (Cycles (s:G)) = 2*p^n) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  rcases eq_or_lt_of_le hp.two_le with e|odd
  · subst p
    exact path_of_two_power_classes hc vt s t ne all hp (n := n+1) (by rwa [pow_succ'])
  have h := incidence_of_pair hc s t ne all
  have sym := graph_paired s t ne all F st ts
  have eq : stabilizer G (point s 1) = Subgroup.zpowers (s:G) := by
    ext g
    simp [mem_stabilizer_iff,point_right,pt_eq]
  have cyc : IsCyclic (stabilizer G (point s 1)) := by rw [eq];infer_instance
  have size : (orbit G (point s 1)).ncard = 2*p^n := by
    rw [orbit_card,eq,Subgroup.index_eq_card,← card]
    exact (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)).symm
  exact (tour hp odd h sym (sym.cyclic h _ cyc) _ size).path (point s 1)


end
end Gillibert.Transfer
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro G grp fin S hc vt s t ne all hyp
  obtain ⟨p,n,hp,size,large|⟨F,st,ts⟩⟩ := hyp
  · exact Symmetry.path_of_double_large hc vt s t ne all hp large size
  exact Transfer.path_of_paired_double hc vt s t ne all F st ts hp size
end
