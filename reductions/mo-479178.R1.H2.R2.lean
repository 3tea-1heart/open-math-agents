import OMAReductions.R_mo_479178_R1

-- Reduction mo-479178.R1.H2.R2 of step mo-479178.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_479178_R1_H2_R2

open CategoryTheory Matrix
open scoped ComplexConjugate ComplexOrder Classical
open OMA.S_mo_479178

variable {G : Type} [Group G] [Fintype G]

/- Let X be the class of x, m its size, and P the centralizer of x.
The fibre consists of the members of X whose square is x². Both questions
concern groups left after passing to the faithful image.

The first count sees only two-element P-orbits on commuting conjugates.
Every mover interchanges y and the third member of a triple with product 1.
Its square must lie outside the center of P. Each pair contributes two,
so the remaining assertion is parity of the number of such pairs. -/

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ → x ∈ commutator G →
    Subgroup.center G = ⊥ →
    (∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥) →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ → ∀ g : G ⧸ N, IsConj g g⁻¹) →
    (∃ s : ℕ, 0 < s ∧ Nat.card (Subgroup.centralizer {x}) = 4^(s+1)) →
    256 ≤ Nat.card (Subgroup.centralizer {x}) →
    Odd (Nat.card {g : G // IsConj g x ∧ g^2=x^2}) →
    Odd (Nat.card {y : G // IsConj y x}) →
    4 ∣ Nat.card {y : G // IsConj y x ∧ x*y=y*x ∧
      (∃ t : G, t*x=x*t ∧ t*y≠y*t) ∧
      (∀ t : G, t*x=x*t → t*y≠y*t →
        t*y*t⁻¹*y=x⁻¹ ∧ t^2 ∉ Subgroup.centralizer (Subgroup.centralizer {x}:Set G))}

/- For an even fibre there is a central involution v in P with x and xv
interchanged by a normalizer. Only a bounded set of positive exponents t
needs testing. For P of order 16 there is just one possible t, the exponent
of two in m. The sum uses only real shifts and simultaneous P-orbits
of size less than the modulus. -/

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ → x ∈ commutator G →
    Subgroup.center G = ⊥ →
    (∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥) →
    (∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ → ∀ g : G ⧸ N, IsConj g g⁻¹) →
    (∃ s : ℕ, 0 < s ∧ Nat.card (Subgroup.centralizer {x}) = 4^(s+1)) →
    Even (Nat.card {g : G // IsConj g x ∧ g^2=x^2}) →
    (∃ u v : G, v≠1 ∧ v≠x^2 ∧ v^2=1 ∧
      v ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G) ∧
      u*x*u⁻¹=x*v ∧ u*v=v*u ∧
      ∀ j : G, j*x=x*j → (u*j*u⁻¹)*x=x*(u*j*u⁻¹)) →
    ∀ t : ℕ, 0 < t → 2^(t+1) < Nat.card {y : G // IsConj y x} →
    (Nat.card (Subgroup.centralizer {x}) = 16 → Group.IsPerfect G ∧
      ∃ w : ℕ, Odd w ∧ Nat.card {y : G // IsConj y x} = 2^t*w) →
    (∃ y : G, IsConj y x ∧ ¬ IsConj (y*x) (y*x)⁻¹ ∧
      Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 2^(t+2)) →
    let ε := fun u : G => (if IsConj u x then (1:ℤ) else 0) -
      (if IsConj u x⁻¹ then 1 else 0)
    ¬ (8:ℤ)*4^t ∣ (∑ p : G × G,
        if Nat.card {q : G × G // ∃ j : G, j*x=x*j ∧
          (j*p.1*j⁻¹,j*p.2*j⁻¹)=q} < 8*4^t then
          if IsConj p.1 p.1⁻¹ ∧ IsConj p.2 x then
            ε (x*p.1) * ε (p.2*p.1)
          else 0
        else 0) - 6*4^t

/-- The invariant Gram matrix argument from @DoyeonKim3604,
reduction mo-479178.R1.H2.R1, PR 263691. -/
lemma inv_value (V : FDRep ℂ G) (g : G) : V.character g⁻¹ = conj (V.character g) := by
  classical
  let b := Module.finBasis ℂ V
  let M := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ
  let H := ∑ j : G, (M j)ᴴ * M j
  have hu : IsUnit H := by
    have hp (j : G) : ((M j)ᴴ * M j).PosDef := by
      simpa using (Matrix.PosDef.one (n := Fin (Module.finrank ℂ V)) (R := ℂ)).conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit ((Group.isUnit j).map M))
    have hs (s : Finset G) (hne : s.Nonempty) : (∑ j ∈ s, (M j)ᴴ * M j).PosDef := by
      induction s using Finset.induction_on with
      | empty => simp at hne
      | @insert j s hjs ih =>
        rw [Finset.sum_insert hjs]
        by_cases ne : s.Nonempty
        · exact (hp j).add (ih ne)
        · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty, add_zero]
          exact hp j
    exact (hs _ Finset.univ_nonempty).isUnit
  have hcov : (M g)ᴴ * H * M g = H := by
    unfold H
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun j => (M j)ᴴ * M j))
    apply Finset.sum_congr rfl
    intro j _
    simp [conjTranspose_mul, mul_assoc]
  have hinv : (M g)ᴴ * H = H * M g⁻¹ := by
    apply Eq.symm
    conv_lhs => rw [← hcov]
    rw [mul_assoc _ (M g), ← map_mul, mul_inv_cancel, map_one, mul_one]
  have htr (j : G) : V.character j = (M j).trace :=
    LinearMap.trace_eq_matrix_trace ℂ b _
  rw [htr, htr, ← Complex.star_def, ← Matrix.trace_conjTranspose]
  have hi : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H (hu.map Matrix.detMonoidHom)
  have hi' : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (hu.map Matrix.detMonoidHom)
  calc
    _ = (H⁻¹ * (H * M g⁻¹)).trace := by rw [← mul_assoc, hi, one_mul]
    _ = _ := by rw [← hinv, ← mul_assoc, Matrix.trace_mul_cycle, hi', one_mul]

omit [Fintype G] in
lemma value_conj (V : FDRep ℂ G) {g j : G} (h : IsConj g j) :
    V.character g = V.character j := by
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  rw [← ha,V.char_conj]

lemma nonreal_support {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) {j : G} (hj : ¬ IsConj j j⁻¹) :
    IsConj j x ∨ IsConj j x⁻¹ := by
  have hs : ({ConjClasses.mk x, ConjClasses.mk x⁻¹} : Set (ConjClasses G)) =
      nonRealClasses G := by
    apply Set.eq_of_subset_of_ncard_le
    · intro c h
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl|rfl
      · exact ⟨x,rfl,hnc⟩
      · exact ⟨x⁻¹,rfl,fun he => hnc (by simpa using he.symm)⟩
    · rw [hc,Set.ncard_pair (fun h => hnc (ConjClasses.mk_eq_mk_iff_isConj.mp h))]
    · exact Set.toFinite _
  have h : ConjClasses.mk j ∈ nonRealClasses G := ⟨j,rfl,hj⟩
  rwa [← hs,Set.mem_insert_iff,Set.mem_singleton_iff,
    ConjClasses.mk_eq_mk_iff_isConj,ConjClasses.mk_eq_mk_iff_isConj] at h

lemma nonreal_of_im (V : FDRep ℂ G) {x : G} (hi : (V.character x).im ≠ 0) :
    ¬ IsConj x x⁻¹ := by
  intro h
  exact hi (Complex.conj_eq_iff_im.mp ((inv_value V x).symm.trans (value_conj V h).symm))

lemma im_at_x {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) (h : ∃ g, (V.character g).im ≠ 0) :
    (V.character x).im ≠ 0 := by
  obtain ⟨g,hg⟩ := h
  intro hz
  apply hg
  rcases nonreal_support hc hnc (nonreal_of_im V hg) with h|h
  · rw [value_conj V h,hz]
  · rw [value_conj V h,inv_value,Complex.conj_im,hz,neg_zero]

omit [Fintype G] in
/-- Apply the simple-endomorphism form of Schur's lemma as in PR 263691. -/
lemma comm_scalar (V : FDRep ℂ G) [Simple V] (T : Module.End ℂ V)
    (hc : ∀ j : G, T * V.ρ j = V.ρ j * T) :
    ∃ c : ℂ, c • (1 : Module.End ℂ V) = T := by
  let F : V ⟶ V := ⟨InducedCategory.homMk (ModuleCat.ofHom T), fun j => by
    ext1
    exact hc j⟩
  obtain ⟨c,h⟩ := endomorphism_simple_eq_smul_id ℂ F
  exact ⟨c,congrArg (fun f : V ⟶ V => f.hom.hom.hom) h⟩

omit [Fintype G] in
/-- A normal subgroup not contained in the kernel has zero average. -/
lemma normal_average (V : FDRep ℂ G) [Simple V]
    (N : Subgroup G) [N.Normal] [Fintype N] (hN : ¬ N ≤ V.ρ.ker) :
    ∑ n : N, V.ρ (n:G) = 0 := by
  classical
  let T := ∑ n : N, V.ρ (n:G)
  have hcomm (g : G) : T * V.ρ g = V.ρ g * T := by
    unfold T
    rw [Finset.sum_mul,Finset.mul_sum]
    rw [← Equiv.sum_comp (MulAut.conjNormal g (H:=N)).toEquiv (fun n : N => V.ρ (n:G)*V.ρ g)]
    apply Finset.sum_congr rfl
    intro n _
    change V.ρ ((MulAut.conjNormal g n : N):G) * V.ρ g = _
    rw [MulAut.conjNormal_apply,← map_mul,inv_mul_cancel_right,map_mul]
  obtain ⟨c,hc⟩ := comm_scalar V T hcomm
  have hz : c = 0 := by
    by_contra hne
    apply hN
    intro n hn
    have h : V.ρ n * T = T := by
      unfold T
      rw [Finset.mul_sum]
      simp_rw [← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft (⟨n,hn⟩ : N)) (fun n : N => V.ρ (n:G))
    rw [← hc,mul_smul_comm,mul_one] at h
    exact (smul_right_injective (Module.End ℂ V) hne) h
  rw [hz,zero_smul] at hc
  exact hc.symm

lemma coset_inv {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (N : Subgroup G) [N.Normal] (hN : ¬ N ≤ V.ρ.ker) :
    ∃ z : N, IsConj ((z:G) * x) x⁻¹ := by
  classical
  let := Fintype.ofFinite N
  have ht : ∑ z : N, V.character ((z:G)*x) = 0 := by
    have h := congrArg (fun T : Module.End ℂ V => LinearMap.trace ℂ V (T * V.ρ x))
        (normal_average V N hN)
    simpa only [FDRep.character,Finset.sum_mul,map_sum,map_mul,zero_mul,map_zero] using h
  by_contra! hn
  let f := fun z : N => (V.character ((z:G)*x)).im * (V.character x).im
  have hf : 0 < ∑ z : N, f z := by
    apply Finset.sum_pos'
    · intro z _
      unfold f
      by_cases h : (V.character ((z:G)*x)).im = 0
      · rw [h,zero_mul]
      have hw := (nonreal_support hc hnc (nonreal_of_im V h)).resolve_right (hn z)
      rw [value_conj V hw]
      exact mul_self_nonneg _
    · refine ⟨1,Finset.mem_univ _,?_⟩
      simpa [f] using mul_self_pos.mpr hi
  unfold f at hf
  rw [← Finset.sum_mul,← Complex.im_sum,ht,Complex.zero_im,zero_mul] at hf
  exact lt_irrefl _ hf

omit [Fintype G] in
/-- Elements in a common odd coset with equal squares are conjugate
by a square root of their ratio inside that subgroup. -/
lemma equal_squares (N : Subgroup G) [Finite N] (ho : Odd (Nat.card N))
    {x y : G} (hh : x^2 = y^2) (hm : x*y⁻¹ ∈ N) :
    ∃ u ∈ N, u*y*u⁻¹ = x := by
  let z := x*y⁻¹
  have hz : z^(Nat.card N) = 1 := by
    have hn := pow_card_eq_one' (x:=(⟨z,hm⟩ : N))
    exact congrArg (fun n : N => (n:G)) hn
  have hi : MulAut.conj y z = z⁻¹ := by
    rw [MulAut.conj_apply]
    dsimp [z]
    calc
      _ = y * x * (y^2)⁻¹ := by group
      _ = _ := by rw [← hh]; group
  obtain ⟨k,hk⟩ := ho
  let u := z^(k+1)
  have hu : u*u=z := by
    unfold u
    rw [← pow_add,show k+1+(k+1)=Nat.card N+1 by omega,pow_succ,hz,one_mul]
  have hu' : y*u⁻¹*y⁻¹=u := by
    change MulAut.conj y u⁻¹ = u
    unfold u
    rw [map_inv,map_pow,hi,inv_pow,inv_inv]
  refine ⟨u,N.pow_mem hm _,?_⟩
  calc
    _ = u*(y*u⁻¹*y⁻¹)*y := by group
    _ = x := by rw [hu',hu]; exact inv_mul_cancel_right _ _

omit [Fintype G] in
lemma lift_four (N : Subgroup G) [N.Normal] [Finite N] (ho : Odd (Nat.card N))
    {x y : G} (hx : x^4=1) (hy : y^4=1)
    (he : (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk y) : IsConj y x := by
  let q := QuotientGroup.mk' N
  have he' : q x = q y := he
  have h2 : x^2 * (y^2)⁻¹ ∈ N := by
    rw [← div_eq_mul_inv,← QuotientGroup.eq_iff_div_mem]
    change q (x^2) = q (y^2)
    rw [map_pow,map_pow,he']
  obtain ⟨u,hu,h⟩ := equal_squares N ho
    (show (x^2)^2 = (y^2)^2 by rw [← pow_mul,← pow_mul]; exact hx.trans hy.symm) h2
  have hq : q u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
  have hmem : x * (u*y*u⁻¹)⁻¹ ∈ N := by
    rw [← div_eq_mul_inv,← QuotientGroup.eq_iff_div_mem]
    change q x = q (u*y*u⁻¹)
    rw [map_mul,map_mul,map_inv,hq,one_mul,inv_one,mul_one,he']
  have hsq : x^2 = (u*y*u⁻¹)^2 := by
    rw [← h]; exact map_pow (MulAut.conj u) y 2
  obtain ⟨v,_,hv⟩ := equal_squares N ho hsq hmem
  exact (isConj_iff.mpr ⟨u,rfl⟩).trans (isConj_iff.mpr ⟨v,hv⟩)

lemma odd_in_kernel {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹)
    (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (N : Subgroup G) [N.Normal] (ho : Odd (Nat.card N)) : N ≤ V.ρ.ker := by
  by_contra h
  obtain ⟨z,hz⟩ := coset_inv hc hnc V hi N h
  have hz4 : ((z:G)*x)^4=1 := by
    have h4 := IsConj.pow 4 hz
    rw [inv_pow,hx,inv_one] at h4
    simpa using h4
  apply hnc
  exact (lift_four N ho hz4 hx (by
    rw [QuotientGroup.eq_iff_div_mem,div_eq_mul_inv,mul_inv_cancel_right]
    exact z.property)).trans hz

lemma fourth_exception {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹)
    (z : G) (hz : ¬ IsConj z z⁻¹) : z^4 = 1 := by
  rcases nonreal_support hc hnc hz with h|h
  · simpa [hx] using IsConj.pow 4 h
  · simpa [inv_pow,hx] using IsConj.pow 4 h

lemma central_four {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹)
    (V : FDRep ℂ G) (z : G) (hz : ∀ g : G, V.ρ z * V.ρ g = V.ρ g * V.ρ z) :
    (V.ρ z)^4=1 := by
  by_cases h : IsConj z z⁻¹
  · obtain ⟨g,hg⟩ := isConj_iff.mp h
    have he : V.ρ z = V.ρ z⁻¹ := by
      rw [← hg,map_mul,map_mul,← hz g,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    have hs : (V.ρ z)^2=1 := by
      rw [pow_two]
      exact (congrArg (fun T => T * V.ρ z) he).trans (by rw [← map_mul,inv_mul_cancel,map_one])
    rw [show 4=2*2 by decide,pow_mul,hs,one_pow]
  rw [← map_pow,fourth_exception hc hx hnc z h,map_one]

lemma neg_at_x {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) (hi : (V.character x).im ≠ 0)
    {z : G} (hz : V.ρ z = -1) : (V.character x).re=0 := by
  have hv : V.character (z*x) = -(V.character x) := by
    rw [FDRep.character,FDRep.character,map_mul,hz,neg_one_mul,map_neg]
  have him : (V.character (z*x)).im ≠ 0 := by simpa [hv] using hi
  have hm := nonreal_support hc hnc (nonreal_of_im V him)
  have he : (V.character (z*x)).re = (V.character x).re := by
    rcases hm with h|h
    · rw [value_conj V h]
    · rw [value_conj V h,inv_value,Complex.conj_re]
  rw [hv,Complex.neg_re] at he
  linarith

lemma no_center {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹)
    (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (ha : (V.character x).re ≠ 0) (z : G)
    (hz : ∀ g : G, V.ρ z * V.ρ g = V.ρ g * V.ρ z) : V.ρ z = 1 := by
  obtain ⟨c,hc'⟩ := comm_scalar V (V.ρ z) hz
  have hc4 := central_four hc hx hnc V z hz
  have hh : c^4=1 := by
    have hh := congrArg (fun M : Module.End ℂ V => LinearMap.trace ℂ V (M * V.ρ x)) hc4
    rw [← hc',smul_pow,one_pow] at hh
    have h : c^4 * V.character x = 1 * V.character x := by
      simpa only [FDRep.character,smul_mul_assoc,one_mul,map_smul,smul_eq_mul] using hh
    exact mul_right_cancel₀ (by intro he; simp [he] at hi) h
  have hsq : (c-1)*(c+1)*(c^2+1)=0 := by linear_combination hh
  rcases mul_eq_zero.mp hsq with he|he
  · rcases mul_eq_zero.mp he with he|he
    · rw [← hc',sub_eq_zero.mp he,one_smul]
    · exfalso
      apply ha
      apply neg_at_x hc hnc V hi (z:=z)
      rw [← hc',eq_neg_of_add_eq_zero_left he,neg_smul,one_smul]
  · exfalso
    apply ha
    apply neg_at_x hc hnc V hi (z:=z^2)
    rw [map_pow,← hc',smul_pow,one_pow,eq_neg_of_add_eq_zero_left he,neg_smul,one_smul]

/- Passing to the faithful image preserves the non-real pair and the order
of x. A counterexample then forces the center and the odd core to vanish,
and every nontrivial normal quotient has only real classes. -/

/-- Simplicity descends to the quotient through which the representation factors.
Use the character norm criterion, also suggested by the mo-328391 library entry. -/
lemma simple_quot (V : FDRep ℂ G) [Simple V] (N : Subgroup G)
    [N.Normal] [Fintype (G ⧸ N)] (W : FDRep ℂ (G ⧸ N))
    (h : ∀ g : G, W.character (QuotientGroup.mk' N g) = V.character g) :
    Simple W := by
  classical
  let _ := Fintype.ofFinite N
  let f := fun g : G ⧸ N => W.character g * W.character g⁻¹
  let e := Subgroup.groupEquivQuotientProdSubgroup (s:=N)
  have he (g : G) : (e g).1 = QuotientGroup.mk' N g := by rfl
  have hsum : (∑ g : G ⧸ N, f g) * (Nat.card N : ℂ) = (Nat.card G : ℂ) := by
    calc
      _ = ∑ g : (G ⧸ N) × N, f g.1 := by
        rw [Fintype.sum_prod_type,Finset.sum_mul]
        simp [Nat.card_eq_fintype_card,mul_comm]
      _ = ∑ g : G, f (e g).1 := (Equiv.sum_comp e (fun g => f g.1)).symm
      _ = ∑ g : G, V.character g * V.character g⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he]
        unfold f
        rw [← map_inv,h,h]
      _ = _ := (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
  rw [N.card_eq_card_quotient_mul_card_subgroup,Nat.cast_mul] at hsum
  apply (FDRep.simple_iff_char_is_norm_one W).mpr
  exact mul_right_cancel₀ (by exact_mod_cast (Nat.card_pos (α:=N)).ne') hsum

lemma pass_to_image (V : FDRep ℂ G) [Simple V] [Fintype (G ⧸ V.ρ.ker)] :
    ∃ W : FDRep ℂ (G ⧸ V.ρ.ker), Simple W ∧ W.ρ.ker = ⊥ ∧
      ∀ g : G, W.character (QuotientGroup.mk' V.ρ.ker g) = V.character g := by
  let N := V.ρ.ker
  let T : Representation ℂ (G ⧸ N) V := QuotientGroup.lift N V.ρ le_rfl
  let W := FDRep.of T
  have hh (g : G) : W.character (QuotientGroup.mk' N g) = V.character g := by rfl
  refine ⟨W,simple_quot V N W hh,?_,hh⟩
  apply le_antisymm _ bot_le
  intro g hg
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N g
  exact (QuotientGroup.eq_one_iff x).mpr (show x ∈ N from hg)

omit [Fintype G] in
lemma conj_descend {H : Type} [Group H] (f : G →* H)
    {a b : G} (h : IsConj a b) : IsConj (f a) (f b) := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f u,by rw [map_mul,map_mul,map_inv]⟩

lemma nonreal_quot {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) {H : Type} [Group H] (q : G →* H)
    (hq : Function.Surjective q) (h : ¬ IsConj (q x) (q x)⁻¹) :
    (nonRealClasses H).ncard = 2 := by
  have he : nonRealClasses H = {ConjClasses.mk (q x),ConjClasses.mk (q x)⁻¹} := by
    ext c
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨u,rfl,hu⟩
      obtain ⟨g,rfl⟩ := hq u
      have hg : ¬ IsConj g g⁻¹ := fun hh => hu (by simpa using conj_descend q hh)
      rw [ConjClasses.mk_eq_mk_iff_isConj,ConjClasses.mk_eq_mk_iff_isConj]
      rcases nonreal_support hc hnc hg with hh|hh
      · exact Or.inl (conj_descend q hh)
      · exact Or.inr (by simpa using conj_descend q hh)
    · rintro (rfl|rfl)
      · exact ⟨_,rfl,h⟩
      · exact ⟨_,rfl,fun he => h (by simpa using he.symm)⟩
  rw [he,Set.ncard_pair (fun hh => h (ConjClasses.mk_eq_mk_iff_isConj.mp hh))]

omit [Fintype G] in
lemma inv_pair {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨t,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨t,by simp [mul_assoc]⟩

omit [Fintype G] in
lemma real_of_conj {a b : G} (h : IsConj a b) (hb : IsConj b b⁻¹) :
    IsConj a a⁻¹ :=
  h.trans (hb.trans (inv_pair h).symm)

lemma real_quot {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (hker : V.ρ.ker = ⊥) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (g : G ⧸ N) : IsConj g g⁻¹ := by
  let q := QuotientGroup.mk' N
  have hnk : ¬ N ≤ V.ρ.ker := by rw [hker,le_bot_iff]; exact hN
  obtain ⟨z,hz⟩ := coset_inv hc hnc V hi N hnk
  have hqx := conj_descend q hz
  rw [map_mul,map_inv,show q (z:G)=1 from (QuotientGroup.eq_one_iff _).mpr z.property,
    one_mul] at hqx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N g
  by_cases ha : IsConj a a⁻¹
  · simpa only [map_inv] using conj_descend q ha
  rcases nonreal_support hc hnc ha with h|h
  · exact real_of_conj (conj_descend q h) hqx
  · apply real_of_conj (conj_descend q h)
    simpa only [map_inv,inv_inv] using hqx.symm

lemma center_eq_bot {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4=1)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (ha : (V.character x).re ≠ 0) (hker : V.ρ.ker = ⊥) : Subgroup.center G = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [← hker]
  apply no_center hc hx hnc V hi ha g
  intro j
  rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp hg j)]

lemma no_odd {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4=1)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (hker : V.ρ.ker = ⊥) (N : Subgroup G) [N.Normal] (ho : Odd (Nat.card N)) :
    N = ⊥ := by
  have hn := odd_in_kernel hc hx hnc V hi N ho
  rw [hker] at hn
  exact le_bot_iff.mp hn

lemma sum_square_zero {x : G} (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0) :
    (∑ g : G, V.character g * V.character g) = 0 := by
  classical
  let W := FDRep.of (Representation.dual V.ρ)
  have hs : Simple W := by
    apply (FDRep.simple_iff_char_is_norm_one W).mpr
    have hh := (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
    simpa only [W,FDRep.char_dual,inv_inv,mul_comm] using hh
  have hn : ¬ Nonempty (V ≅ W) := by
    rintro ⟨e⟩
    have h := congrFun (FDRep.char_iso e) x
    rw [show W.character x = V.character x⁻¹ from FDRep.char_dual V x,inv_value] at h
    exact hi (Complex.conj_eq_iff_im.mp h.symm)
  have hnz : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=G)).ne'
  let _ := invertibleOfNonzero hnz
  have he := FDRep.char_orthonormal V W
  rw [if_neg hn] at he
  simp only [W,FDRep.char_dual,inv_inv] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hnz)

lemma real_sq_lt_im_sq {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (hd : 0 < Module.finrank ℂ V) :
    (V.character x).re ^ 2 < (V.character x).im ^ 2 := by
  by_contra! ha
  have hm : 0 < ∑ g : G, (V.character g * V.character g).re := by
    apply Finset.sum_pos'
    · intro g _
      rw [Complex.mul_re,← sq,← sq,sub_nonneg]
      by_cases h : (V.character g).im = 0
      · rw [h,zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      rcases nonreal_support hc hnc (nonreal_of_im V h) with he|he
      · rw [value_conj V he]
        exact ha
      · rw [value_conj V he,inv_value,Complex.conj_re,Complex.conj_im,neg_sq]
        exact ha
    · refine ⟨1,Finset.mem_univ _,?_⟩
      rw [FDRep.char_one,Complex.mul_re]
      simp only [Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
      positivity
  rw [← Complex.re_sum,sum_square_zero V hi,Complex.zero_re] at hm
  exact lt_irrefl _ hm

omit [Fintype G] in
lemma fourth_projector (V : FDRep ℂ G) (A : Module.End ℂ V) (h : A^4=1) :
    ∃ n : ℕ, 4 * (n : ℂ) = LinearMap.trace ℂ V 1 + LinearMap.trace ℂ V A +
      LinearMap.trace ℂ V (A^2) + LinearMap.trace ℂ V (A^3) := by
  let T := 1 + A + A^2 + A^3
  have ht : A*T=T := by
    unfold T
    rw [mul_add,mul_add,mul_add,mul_one,← pow_two,← pow_succ',← pow_succ',h]
    abel
  have ht2 : A^2*T=T := by rw [pow_two,mul_assoc,ht,ht]
  have ht3 : A^3*T=T := by rw [pow_succ,mul_assoc,ht,ht2]
  have ht' : T*T=(4:ℂ) • T := by
    change (1+A+A^2+A^3)*T=_
    rw [add_mul,add_mul,add_mul,one_mul,ht,ht2,ht3]
    module
  let P := (4:ℂ)⁻¹ • T
  have hp : P * P = P := by
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,ht',inv_smul_smul₀ (by norm_num : (4:ℂ) ≠ 0)]
  have hproj : LinearMap.IsProj (LinearMap.range P) P := by
    refine ⟨fun z => ⟨z,rfl⟩,?_⟩
    rintro _ ⟨z,rfl⟩
    exact LinearMap.congr_fun hp z
  refine ⟨Module.finrank ℂ (LinearMap.range P),?_⟩
  rw [← hproj.trace]
  unfold P T
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by norm_num : (4:ℂ) ≠ 0),
    one_mul,map_add,map_add,map_add]

omit [Fintype G] in
lemma trace_integral (V : FDRep ℂ G) (A : Module.End ℂ V) (h : A^4=1) :
    ∃ n : ℤ, 2*(n:ℂ) = LinearMap.trace ℂ V A + LinearMap.trace ℂ V (A^3) := by
  obtain ⟨p,hp⟩ := fourth_projector V A h
  obtain ⟨q,hq⟩ := fourth_projector V (-A) (by rw [Even.neg_pow (by decide : Even 4),h])
  rw [neg_sq,show (-A)^3 = -(A^3) from Odd.neg_pow (by decide : Odd 3) A,
    map_neg,map_neg] at hq
  refine ⟨(p:ℤ)-q,?_⟩
  push_cast
  linear_combination hp/2 - hq/2

lemma integral_parts {x : G} (hx : x^4=1) (V : FDRep ℂ G) :
    ∃ a b : ℤ, (V.character x).re = (a:ℝ) ∧ (V.character x).im = (b:ℝ) := by
  have h : (V.ρ x)^4=1 := by rw [← map_pow,hx,map_one]
  have hx3 : x^3=x⁻¹ := by
    apply mul_right_cancel (b:=x)
    rw [← pow_succ,inv_mul_cancel]
    exact hx
  have ht : LinearMap.trace ℂ V ((V.ρ x)^3) = conj (V.character x) := by
    rw [← map_pow,hx3,← inv_value]
    rfl
  obtain ⟨a,ha⟩ := trace_integral V (V.ρ x) h
  obtain ⟨b,hb⟩ := trace_integral V (Complex.I • V.ρ x) (by
    rw [smul_pow,h,show Complex.I^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num,
      one_smul])
  rw [ht] at ha
  rw [smul_pow,map_smul,map_smul,ht,smul_eq_mul,smul_eq_mul] at hb
  have h3 : Complex.I^3= -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  rw [h3] at hb
  change 2*(a:ℂ) = V.character x + conj (V.character x) at ha
  change 2*(b:ℂ) = Complex.I * V.character x + -Complex.I * conj (V.character x) at hb
  have hare := congrArg Complex.re ha
  have hbre := congrArg Complex.re hb
  simp [Complex.mul_re] at hare hbre
  refine ⟨a,-b,by linarith,?_⟩
  push_cast
  linarith

lemma small_imaginary {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hx : x^4 = 1) (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V]
    (hi : (V.character x).im ≠ 0) (hd : 0 < Module.finrank ℂ V)
    (hb : (V.character x).im^2 < 4) : (V.character x).re = 0 := by
  have h := real_sq_lt_im_sq hc hnc V hi hd
  obtain ⟨a,b,ha,hb'⟩ := integral_parts hx V
  rw [ha,hb'] at h
  rw [hb'] at hb
  have h1 : a^2 < b^2 := by exact_mod_cast h
  have h2 : b^2 < 4 := by exact_mod_cast hb
  have h3 : -2 < b ∧ b < 2 := by constructor <;> by_contra! hh <;> nlinarith
  have h4 : b^2 ≤ 1 := by nlinarith [show -1 ≤ b by omega,show b ≤ 1 by omega]
  have h5 : a = 0 := by nlinarith [sq_nonneg a,show a^2 ≤ 0 by omega]
  simp [ha,h5]

lemma class_length (x : G) :
    Nat.card {g : G // IsConj g x} * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbit (ConjAct G) x)
  let _ := Fintype.ofFinite (MulAction.stabilizer (ConjAct G) x)
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [ConjAct.card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card,ConjAct.orbit_eq_carrier_conjClasses,
    ConjAct.stabilizer_eq_centralizer] at h
  have he : (ConjClasses.mk x).carrier = {g : G | IsConj g x} := by
    ext g
    rw [ConjClasses.mem_carrier_iff_mk_eq,ConjClasses.mk_eq_mk_iff_isConj]
    rfl
  rw [he] at h
  exact h

lemma im_sq_sum {x : G} (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0) :
    2 * ∑ g : G, (V.character g).im ^ 2 = (Nat.card G : ℝ) := by
  have h₁ := (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
  calc
    _ = ∑ g : G, ((V.character g * V.character g⁻¹).re -
        (V.character g * V.character g).re) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [inv_value,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Complex.re_sum,← Complex.re_sum,h₁,sum_square_zero V hi]
      simp

lemma im_class_sum {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) :
    ∑ g : G, (V.character g).im ^ 2 =
      2 * (Nat.card {g : G // IsConj g x} : ℝ) * (V.character x).im ^ 2 := by
  classical
  let f := fun g : G => if IsConj g x then (1:ℝ) else 0
  have hsum : (∑ g : G, f g) = (Nat.card {g : G // IsConj g x} : ℝ) := by
    simp only [f, Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e (g : G) : (V.character g).im ^ 2 = (f g + f g⁻¹) * (V.character x).im ^ 2 := by
    unfold f
    by_cases h : IsConj g x
    · have h' : ¬ IsConj g⁻¹ x := fun he => hnc (he.symm.trans (inv_pair h))
      rw [if_pos h,if_neg h',add_zero,one_mul,value_conj V h]
    rw [if_neg h, zero_add]
    by_cases h' : IsConj g⁻¹ x
    · have he : IsConj g x⁻¹ := by simpa using inv_pair h'
      rw [if_pos h',one_mul,value_conj V he,inv_value,Complex.conj_im,neg_sq]
    have hz : (V.character g).im = 0 := by
      by_contra ne
      have hw := (nonreal_support hc hnc (nonreal_of_im V ne)).resolve_left h
      exact h' (by simpa using inv_pair hw)
    rw [if_neg h',zero_mul,hz,zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_congr (s₁:=Finset.univ) rfl (fun g _ => e g)]
  have hfi : (∑ g : G, f g⁻¹) = ∑ g : G, f g := Equiv.sum_comp (Equiv.inv G) f
  rw [← Finset.sum_mul,Finset.sum_add_distrib,hfi,hsum,two_mul]

/-- The centralizer calculation from Wilde's Question B, using row orthogonality. -/
lemma centralizer_square {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0) :
    (Nat.card (Subgroup.centralizer {x}) : ℝ) = 4 * (V.character x).im ^ 2 := by
  let _ : Nonempty {g : G // IsConj g x} := ⟨⟨x,IsConj.refl _⟩⟩
  have hn : (Nat.card {g : G // IsConj g x} : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α:={g : G // IsConj g x})).ne'
  have hh := im_sq_sum V hi
  rw [im_class_sum hc hnc V,← class_length x,Nat.cast_mul] at hh
  apply mul_left_cancel₀ hn
  rw [← hh]
  ring

omit [Fintype G] in
lemma odd_power_recovers {x : G} (hx : x^4 = 1) {p : ℕ} (hp : p % 2 = 1) :
    (x^p)^p=x := by
  have hh : p*p=4*((p/2)*(p/2)+p/2)+1 := by
    have he : p=2*(p/2)+1 := by omega
    conv_lhs => rw [he]
    ring
  rw [← pow_mul,hh,pow_succ,pow_mul,hx,one_pow,one_mul]

lemma centralizer_prime {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4 = 1)
    (hnc : ¬ IsConj x x⁻¹) {p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ Nat.card (Subgroup.centralizer {x})) : p = 2 := by
  rcases hp.eq_two_or_odd with h|h
  · exact h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  have hc' : Commute (z:G) x := Subgroup.mem_centralizer_singleton_iff.mp z.property
  have hz' : orderOf (z:G) = p := (Subgroup.orderOf_coe z).trans hz
  have hzp : (z:G)^p = 1 := by rw [← hz',pow_orderOf_eq_one]
  have hzxr : ¬ IsConj ((z:G)*x) ((z:G)*x)⁻¹ := by
    intro hh
    have hh' := (hh.pow p).pow p
    rw [inv_pow,inv_pow,hc'.mul_pow,hzp,one_mul,odd_power_recovers hx h] at hh'
    exact hnc hh'
  have hv := fourth_exception hc hx hnc _ hzxr
  rw [hc'.mul_pow,hx,mul_one] at hv
  have hd' := orderOf_dvd_of_pow_eq_one hv
  rw [hz'] at hd'
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd'))

lemma imaginary_power {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4 = 1)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0) :
    ∃ k : ℕ, (V.character x).im ^ 2 = ((2:ℝ)^k)^2 ∧
      Nat.card (Subgroup.centralizer {x}) = 4^(k+1) := by
  obtain ⟨a,b,_,hb⟩ := integral_parts hx V
  have h := centralizer_square hc hnc V hi
  rw [hb] at h
  have he : (Nat.card (Subgroup.centralizer {x}):ℤ) = 4 * b^2 := by exact_mod_cast h
  rw [← Int.natAbs_pow_two b] at he
  have hh : Nat.card (Subgroup.centralizer {x}) = 4 * b.natAbs^2 := by exact_mod_cast he
  have hn : b.natAbs ≠ 0 := by simpa [hb] using hi
  have hp : ∀ {d : ℕ}, d.Prime → d ∣ b.natAbs → d = 2 := by
    intro p hp hd
    apply centralizer_prime hc hx hnc hp
    rw [hh]
    exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd hn hp
  refine ⟨b.natAbs.primeFactorsList.length,?_,?_⟩
  · rw [hb]
    have hb2 := (Int.natAbs_pow_two b).symm
    rw [heq] at hb2
    exact_mod_cast hb2
  · let k := b.natAbs.primeFactorsList.length
    have heq' : b.natAbs = 2^k := heq
    change _ = 4^(k+1)
    rw [hh, pow_succ 4 k, mul_comm _ 4]
    apply congrArg (4 * ·)
    calc
      _ = (2^k)^2 := congrArg (·^2) heq'
      _ = (2^2)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
      _ = _ := rfl

/- Write a + bi for the character at x and d for the degree.
Tom Wilde's product counts and the Schur average in the earlier reduction
motivate the signed function F(g) = sum over y in X of ε(yg).
Here ε is 1 on X, -1 on its inverse and 0 elsewhere. -/

omit [Fintype G] in
/-- Schur averaging as in PR 263691, over the distinct conjugates and
with independent second argument. -/
lemma average_class (V : FDRep ℂ G) [Simple V] (x g : G)
    [Fintype {y : G // IsConj y x}] :
    (Module.finrank ℂ V : ℂ) * (∑ y : {y : G // IsConj y x}, V.character (y.1 * g)) =
      Nat.card {y : G // IsConj y x} * (V.character x * V.character g) := by
  let conjAction (j x : G) : Equiv.Perm {y : G // IsConj y x} := {
    toFun y := ⟨j*y.1*j⁻¹, (isConj_iff.mpr ⟨j,rfl⟩).symm.trans y.2⟩
    invFun y := ⟨j⁻¹*y.1*(j⁻¹)⁻¹, (isConj_iff.mpr ⟨j⁻¹,rfl⟩).symm.trans y.2⟩
    left_inv y := Subtype.ext (by dsimp; group)
    right_inv y := Subtype.ext (by dsimp; group) }
  let T := ∑ y : {y : G // IsConj y x}, V.ρ y.1
  have hcomm (j : G) : T * V.ρ j = V.ρ j * T := by
    unfold T
    rw [Finset.sum_mul,Finset.mul_sum]
    rw [← Equiv.sum_comp (conjAction j x) (fun y => V.ρ y.1 * V.ρ j)]
    apply Finset.sum_congr rfl
    intro y _
    change V.ρ (j*y.1*j⁻¹) * V.ρ j = _
    rw [← map_mul,inv_mul_cancel_right,map_mul]
  obtain ⟨c,ht⟩ := comm_scalar V T hcomm
  have htrace : c * Module.finrank ℂ V = Nat.card {y : G // IsConj y x} * V.character x := by
    have h : ∀ y : {y : G // IsConj y x}, LinearMap.trace ℂ V (V.ρ y.1) = V.character x :=
      fun y => value_conj V y.2
    simpa only [T,map_smul,smul_eq_mul,LinearMap.trace_one,map_sum,h,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card] using
      congrArg (LinearMap.trace ℂ V) ht
  have hg : c * V.character g =
      ∑ y : {y : G // IsConj y x}, V.character (y.1 * g) := by
    simpa only [T,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,Finset.sum_mul,map_sum,
      FDRep.character,map_mul] using
      congrArg (fun M : Module.End ℂ V => LinearMap.trace ℂ V (M * V.ρ g)) ht
  rw [← hg,← mul_assoc,mul_comm _ c,htrace,mul_assoc]

lemma signed_im
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) (g : G) :
    (V.character g).im = orientation x g * (V.character x).im := by
  rw [orientation_rule]
  by_cases h : IsConj g x
  · have he : ¬ IsConj g x⁻¹ := fun he => hnc (h.symm.trans he)
    rw [if_pos h,if_neg he,value_conj V h]
    norm_num
  by_cases he : IsConj g x⁻¹
  · rw [if_neg h,if_pos he,value_conj V he,inv_value,Complex.conj_im]
    norm_num
  have hz : (V.character g).im = 0 := by
    by_contra hne
    exact (nonreal_support hc hnc (nonreal_of_im V hne)).elim h he
  rw [if_neg h,if_neg he,hz]
  norm_num

lemma signed_average
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    [Fintype {y : G // IsConj y x}] (g : G) :
    (Module.finrank ℂ V : ℝ) * (∑ y : {y : G // IsConj y x}, (orientation x (y.1*g) : ℝ)) =
      Nat.card {y : G // IsConj y x} *
        ((V.character x).re * orientation x g + (V.character g).re) := by
  have h := congrArg Complex.im (average_class V x g)
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,add_zero,Complex.im_sum] at h
  conv_lhs at h => arg 2; arg 2; ext y; rw [signed_im orientation orientation_rule hc hnc V (y.val*g)]
  rw [← Finset.sum_mul] at h
  have hh : (V.character x).re * (V.character g).im =
      (V.character x).re * orientation x g * (V.character x).im := by
    rw [signed_im orientation orientation_rule hc hnc V g, mul_assoc]
  rw [hh] at h
  apply mul_right_cancel₀ hi
  linear_combination h

lemma zero_orientation
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x j : G} (h : ¬ IsConj j x) (h' : ¬ IsConj j x⁻¹) :
    orientation x j = 0 := by rw [orientation_rule,if_neg h,if_neg h',sub_zero]

lemma one_orientation
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x : G} (hnc : ¬ IsConj x x⁻¹) : orientation x x = 1 := by
  rw [orientation_rule,if_pos (IsConj.refl _),if_neg hnc,sub_zero]

lemma annihilate_x
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4=1)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (ha : (V.character x).re ≠ 0) {A : Type} [CommGroup A] (q : G →* A) : q x = 1 := by
  classical
  by_contra hh
  have h : ∀ y : {y : G // IsConj y x}, orientation x (y.1*x)=0 := by
    intro y
    have hy : q y.1 = q x := isConj_iff_eq.mp (conj_descend q y.property)
    apply zero_orientation orientation orientation_rule
    · intro he
      apply hh
      have he' := isConj_iff_eq.mp (conj_descend q he)
      rw [map_mul,hy] at he'
      exact mul_right_cancel (he'.trans (one_mul (q x)).symm)
    · intro he
      apply hh
      have he' := isConj_iff_eq.mp (conj_descend q he)
      rw [map_mul,hy,map_inv] at he'
      have hx3 : q x ^ 3 = 1 := by rw [pow_succ,pow_two,he',inv_mul_cancel]
      have hx4 : q x ^ 4 = 1 := by rw [← map_pow,hx,map_one]
      rwa [pow_succ,hx3,one_mul] at hx4
  let _ : Nonempty {y : G // IsConj y x} := ⟨⟨x,IsConj.refl _⟩⟩
  have hpos : (Nat.card {y : G // IsConj y x} : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α:={y : G // IsConj y x})).ne'
  have hv := signed_average orientation orientation_rule hc hnc V hi x
  simp only [h,Int.cast_zero,Finset.sum_const_zero,mul_zero,
    one_orientation orientation orientation_rule hnc, Int.cast_one,mul_one] at hv
  apply ha
  linarith [(mul_eq_zero.mp hv.symm).resolve_left hpos]

lemma vanish_off
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    {A : Type} [Group A] (q : G →* A) (hq : q x = 1)
    (g : G) (hg : q g ≠ 1) : V.character g = 0 := by
  classical
  have hz (y : G) (hy : q y ≠ 1) : orientation x y = 0 := by
    apply zero_orientation orientation orientation_rule
    · intro h
      apply hy
      have h' := conj_descend q h
      simpa [hq] using h'
    · intro h
      apply hy
      have h' := conj_descend q h
      simpa [map_inv,hq] using h'
  have h (y : {y : G // IsConj y x}) : orientation x (y.1*g) = 0 := by
    have he : q y.1 = 1 := by simpa [hq] using conj_descend q y.2
    exact hz _ (by rwa [map_mul,he,one_mul])
  let _ : Nonempty {y : G // IsConj y x} := ⟨⟨x,IsConj.refl _⟩⟩
  have hpos : (Nat.card {y : G // IsConj y x} : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α:={y : G // IsConj y x})).ne'
  have hv := signed_average orientation orientation_rule hc hnc V hi g
  simp only [h,hz g hg,Int.cast_zero,Finset.sum_const_zero,mul_zero,zero_add] at hv
  apply Complex.ext
  · exact (mul_eq_zero.mp hv.symm).resolve_left hpos
  · rw [signed_im orientation orientation_rule hc hnc V g,hz g hg,Int.cast_zero,zero_mul,Complex.zero_im]

lemma twist_order (V : FDRep ℂ G) [Simple V] (φ : G →* ℂ)
    (h : ∀ g, φ g ≠ 1 → V.character g = 0) (g : G) :
    φ g ^ Module.finrank ℂ V = 1 := by
  classical
  let T : Representation ℂ G V :=
    { toFun := fun g => φ g • V.ρ g
      map_one' := by rw [map_one,map_one,one_smul]
      map_mul' := fun a b => by rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  let W := FDRep.of T
  have hw : W.character = V.character := by
    funext j
    change LinearMap.trace ℂ V (φ j • V.ρ j) = LinearMap.trace ℂ V _
    rw [map_smul,smul_eq_mul]
    by_cases hj : φ j = 1
    · rw [hj,one_mul]
    · change φ j * V.character j = V.character j
      rw [h j hj,mul_zero]
  have hs : Simple W := by
    rw [FDRep.simple_iff_char_is_norm_one W,hw]
    exact (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
  have hnz : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=G)).ne'
  let _ := invertibleOfNonzero hnz
  have hiso : Nonempty (V ≅ W) := by
    by_contra hn
    have he := FDRep.char_orthonormal V W
    rw [if_neg hn,hw,(FDRep.simple_iff_char_is_norm_one V).mp inferInstance,inv_mul_cancel₀ hnz] at he
    exact one_ne_zero he
  obtain ⟨e⟩ := hiso
  have hdet : LinearMap.det (φ g • V.ρ g) = LinearMap.det (V.ρ g) := by
    change LinearMap.det (W.ρ g) = _
    rw [FDRep.Iso.conj_ρ e]
    exact LinearMap.det_conj _ _
  rw [LinearMap.det_smul] at hdet
  have hd : LinearMap.det (V.ρ g) ≠ 0 := ((Group.isUnit g).map V.ρ).map LinearMap.det |>.ne_zero
  exact mul_right_cancel₀ hd (hdet.trans (one_mul _).symm)

lemma odd_degree_perfect
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4=1)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (ha : (V.character x).re ≠ 0) (hd : Odd (Module.finrank ℂ V)) :
    Group.IsPerfect G := by
  let q : G →* Abelianization G := Abelianization.of
  have hqx := annihilate_x orientation orientation_rule hc hx hnc V hi ha q
  refine ⟨top_unique ?_⟩
  intro g _
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]
  change q g = 1
  by_contra hn
  have hqg : q g ^ 2 = 1 := by
    by_cases h : IsConj g g⁻¹
    · have hr := isConj_iff_eq.mp (conj_descend q h)
      rw [map_inv] at hr
      rw [pow_two]
      exact (congrArg (fun a => a * q g) hr).trans (inv_mul_cancel _)
    rcases nonreal_support hc hnc h with hh|hh
    · rw [isConj_iff_eq.mp (conj_descend q hh),hqx,one_pow]
    · rw [isConj_iff_eq.mp (conj_descend q hh),map_inv,hqx,inv_one,one_pow]
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Abelianization G) ℂ hn
  let ψ : G →* ℂ := (Units.coeHom ℂ).comp (φ.comp q)
  have hψ (j : G) (hj : ψ j ≠ 1) : V.character j = 0 := by
    apply vanish_off orientation orientation_rule hc hnc V hi q hqx j
    intro he
    apply hj
    simp only [ψ,MonoidHom.comp_apply,he,map_one]
  have h2 : ψ g ^ 2 = 1 := by
    rw [← map_pow]
    simp only [ψ,MonoidHom.comp_apply,map_pow q,hqg,map_one]
  have he := twist_order V ψ hψ g
  obtain ⟨k,hk⟩ := hd
  rw [hk,pow_succ,pow_mul,h2,one_pow,one_mul] at he
  exact hφ (Units.ext he)

lemma multiplicities {x : G} (hx : x^4=1) (V : FDRep ℂ G) :
    ∃ p q r s : ℕ, Module.finrank ℂ V = p + q + r + s ∧
      (V.character x).re = (p:ℝ)-q ∧ (V.character x).im = (r:ℝ)-s ∧
      (V.character (x^2)).re = (p:ℝ)+q-r-s := by
  have h : (V.ρ x)^4=1 := by rw [← map_pow,hx,map_one]
  have hx3 : x^3=x⁻¹ := by
    apply mul_right_cancel (b:=x)
    rw [← pow_succ,inv_mul_cancel]
    exact hx
  have ht : LinearMap.trace ℂ V ((V.ρ x)^3) = conj (V.character x) := by
    rw [← map_pow,hx3,← inv_value]
    rfl
  have ht2 : LinearMap.trace ℂ V ((V.ρ x)^2) = V.character (x^2) := by
    rw [← map_pow]
    rfl
  have ht1 : LinearMap.trace ℂ V (V.ρ x) = V.character x := rfl
  have hi3 : Complex.I^3= -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  have hi4 : Complex.I^4=1 := by rw [pow_succ,hi3,neg_mul,Complex.I_mul_I,neg_neg]
  obtain ⟨p,hp⟩ := fourth_projector V (V.ρ x) h
  obtain ⟨q,hq⟩ := fourth_projector V (-V.ρ x) (by
    rw [Even.neg_pow (by decide : Even 4),h])
  obtain ⟨r,hr⟩ := fourth_projector V (-Complex.I • V.ρ x) (by
    rw [smul_pow,Even.neg_pow (by decide : Even 4),h,hi4,one_smul])
  obtain ⟨s,hs⟩ := fourth_projector V (Complex.I • V.ρ x) (by
    rw [smul_pow,h,hi4,one_smul])
  simp only [neg_smul,neg_sq,Odd.neg_pow (by decide : Odd 3),smul_pow,map_smul,map_neg,
    smul_eq_mul,hi3,Complex.I_sq,LinearMap.trace_one,ht,ht2,ht1] at hp hq hr hs
  have ep := congrArg Complex.re hp
  have eq := congrArg Complex.re hq
  have er := congrArg Complex.re hr
  have es := congrArg Complex.re hs
  simp [Complex.mul_re] at ep eq er es
  refine ⟨p,q,r,s,?_,?_,?_,?_⟩
  · have he : (Module.finrank ℂ V:ℝ) = p + (q:ℝ) + r + s := by linarith
    exact_mod_cast he
  all_goals linarith

lemma exceptional_16
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4=1)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (ha : (V.character x).re ≠ 0) (hd : 0 < Module.finrank ℂ V)
    (h16 : Nat.card (Subgroup.centralizer {x}) = 16) :
    Odd (Module.finrank ℂ V) ∧ Group.IsPerfect G ∧
      ((V.character x).re=1 ∨ (V.character x).re= -1) := by
  have hh := centralizer_square hc hnc V hi
  rw [h16] at hh
  norm_num at hh
  have hi2 : (V.character x).im^2 = 4 := by linarith
  have ha2 := real_sq_lt_im_sq hc hnc V hi hd
  obtain ⟨p,q,r,s,hdeg,hp,hr,_⟩ := multiplicities hx V
  rw [hi2,hp] at ha2
  rw [hp] at ha
  rw [hr] at hi2
  have h1 : ((p:ℤ)-q)^2 < 4 := by exact_mod_cast ha2
  have h2 : ((r:ℤ)-s)^2 = 4 := by exact_mod_cast hi2
  have h3 : p ≠ q := fun he => ha (by rw [he,sub_self])
  have h4 : -2 < (p:ℤ)-q ∧ (p:ℤ)-q < 2 := by constructor <;> by_contra! h <;> nlinarith
  have h5 : (r:ℤ)-s=2 ∨ (r:ℤ)-s= -2 := by
    have he : ((r:ℤ)-s-2)*((r:ℤ)-s+2)=0 := by linarith
    rcases mul_eq_zero.mp he with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hodd : Odd (Module.finrank ℂ V) := Nat.odd_iff.mpr (by omega)
  refine ⟨hodd,odd_degree_perfect orientation orientation_rule hc hx hnc V hi ?_ hodd,?_⟩
  · rwa [hp]
  rw [hp]
  rcases (show (p:ℤ)-q=1 ∨ (p:ℤ)-q= -1 by omega) with h|h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

/- On real shifts g, d F(g) = m χ(g). Orthogonality therefore gives
d² E = 2 m³ (b² - a²) for E the sum of F(g)² over real shifts.
Also d F(x) = 2 m a. We will use both constraints. -/

lemma signed_square
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (g : G) (hg : IsConj g g⁻¹) :
    (Module.finrank ℂ V : ℝ)^2 * (difference x g : ℝ)^2 =
      (Nat.card {y : G // IsConj y x} : ℝ)^2 * (V.character g * V.character g).re := by
  have hor : orientation x g = 0 := by
    apply zero_orientation orientation orientation_rule
    · intro he
      exact hnc (real_of_conj he.symm hg)
    · intro he
      have h := real_of_conj he.symm hg
      rw [inv_inv] at h
      exact hnc h.symm
  have hz : (V.character g).im = 0 := by rw [signed_im orientation orientation_rule hc hnc V g,hor,Int.cast_zero,zero_mul]
  have ht := signed_average orientation orientation_rule hc hnc V hi g
  rw [hor,Int.cast_zero,mul_zero,zero_add] at ht
  rw [difference_rule,Int.cast_sum,← mul_pow,ht,mul_pow,Complex.mul_re,hz,zero_mul,sub_zero,sq (V.character g).re]

lemma energy_constraint
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (realEnergy : G → ℤ) (realEnergy_rule : ∀ x, realEnergy x =
      ∑ g : G, if IsConj g g⁻¹ then (difference x g)^2 else 0)
    {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0) :
    (Module.finrank ℂ V : ℝ)^2 * (realEnergy x : ℝ) =
      2 * (Nat.card {y : G // IsConj y x} : ℝ)^3 *
        ((V.character x).im^2 - (V.character x).re^2) := by
  let m := (Nat.card {y : G // IsConj y x} : ℝ)
  let b := (V.character x).im
  let a := (V.character x).re
  let f := fun g : G => if IsConj g x then (1:ℝ) else 0
  have hm : ∑ g : G, f g = m := by
    simp only [f,m,Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hm' : ∑ g : G, f g⁻¹ = m := (Equiv.sum_comp (Equiv.inv G) f).trans hm
  have hv (g : G) : (Module.finrank ℂ V : ℝ)^2 *
      ((if IsConj g g⁻¹ then (difference x g)^2 else 0 : ℤ):ℝ) =
      m^2 * ((V.character g * V.character g).re + (f g + f g⁻¹) * (b^2-a^2)) := by
    by_cases hg : IsConj g g⁻¹
    · have hf : f g = 0 := if_neg (fun h => hnc (real_of_conj h.symm hg))
      have hf' : f g⁻¹ = 0 := if_neg (fun h => hnc (real_of_conj h.symm (by simpa using hg.symm)))
      rw [if_pos hg,Int.cast_pow,hf,hf',add_zero,zero_mul,add_zero]
      exact signed_square orientation orientation_rule difference difference_rule hc hnc V hi g hg
    rw [if_neg hg,Int.cast_zero,mul_zero]
    unfold f a b
    rcases nonreal_support hc hnc hg with h|h
    · have h' : ¬ IsConj g⁻¹ x := fun hh => hnc (hh.symm.trans (inv_pair h))
      rw [if_pos h,if_neg h',value_conj V h,Complex.mul_re]
      ring
    · have h' : IsConj g⁻¹ x := by simpa using inv_pair h
      have he : ¬ IsConj g x := fun hh => hnc (hh.symm.trans h)
      rw [if_neg he,if_pos h',value_conj V h,inv_value,Complex.mul_re,Complex.conj_im,Complex.conj_re]
      ring
  rw [realEnergy_rule,Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun g _ => hv g),← Finset.mul_sum,Finset.sum_add_distrib,
    ← Complex.re_sum,sum_square_zero V hi,Complex.zero_re,← Finset.sum_mul,
    Finset.sum_add_distrib,hm,hm']
  unfold a b m
  ring

lemma D_value
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    {x : G} (hc : (nonRealClasses G).ncard = 2) (hnc : ¬ IsConj x x⁻¹)
    (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0) (g : G) :
    (Module.finrank ℂ V : ℝ) * (difference x g : ℝ) = Nat.card {y : G // IsConj y x} *
        ((V.character x).re * orientation x g + (V.character g).re) := by
  rw [difference_rule, Int.cast_sum]
  exact signed_average orientation orientation_rule hc hnc V hi g

lemma reverse_orientation
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    {x g : G} (V : FDRep ℂ G) (hi : (V.character x).im ≠ 0)
    (hc : (nonRealClasses G).ncard = 2) (hnc : ¬ IsConj x x⁻¹) :
    orientation x g⁻¹ = - orientation x g := by
  have hh := signed_im orientation orientation_rule hc hnc V g⁻¹
  rw [inv_value,Complex.conj_im,signed_im orientation orientation_rule hc hnc V g,← neg_mul] at hh
  exact_mod_cast mul_right_cancel₀ hi hh.symm

lemma pair_sum_value
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (pairSum : G → G → ℤ) (pairSum_rule : ∀ x z, pairSum x z =
      ∑ y : {y : G // IsConj y x}, difference x (y.val*z⁻¹))
    {x : G} (hc : (nonRealClasses G).ncard = 2) (hnc : ¬ IsConj x x⁻¹)
    (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (z : G) (hz : IsConj z x) :
    (Module.finrank ℂ V : ℝ)^2 * (pairSum x z : ℝ) =
      (Nat.card {y : G // IsConj y x} : ℝ)^2 *
        ((V.character x).re^2+(V.character x).im^2) := by
  have hor : orientation x z⁻¹ = -1 := by
    rw [reverse_orientation orientation orientation_rule V hi hc hnc,orientation_rule,if_pos hz,
      if_neg (fun h => hnc (hz.symm.trans h)),sub_zero]
  have hd := signed_average orientation orientation_rule hc hnc V hi z⁻¹
  rw [hor,inv_value,value_conj V hz,Complex.conj_re,Int.cast_neg,Int.cast_one,
      mul_neg_one,neg_add_cancel,mul_zero] at hd
  have ht := congrArg Complex.re (average_class V x z⁻¹)
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.re_sum,inv_value,value_conj V hz,Complex.conj_re,
    Complex.conj_im] at ht
  rw [pairSum_rule,Int.cast_sum,pow_two, mul_assoc, Finset.mul_sum]
  simp_rw [D_value orientation orientation_rule difference difference_rule hc hnc V hi]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination
    (Nat.card {y : G // IsConj y x}:ℝ) * (V.character x).re * hd +
    (Nat.card {y : G // IsConj y x}:ℝ) * ht

/- For A the sum of F(y x⁻¹) over y in X we need its parity, including
when the class has even size. Pass to P-fixed points, then pair the
off-diagonal summands. The surviving parity is the size of the fibre. -/

lemma sum_mod_two {I : Type} [Fintype I] (f : I → I → ZMod 2)
    (hs : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = ∑ a, f a a := by
  classical
  let g := fun p : I × I => f p.1 p.2 - if p.1 = p.2 then f p.1 p.1 else 0
  have hg : ∑ p : I × I, g p = 0 := by
    apply Finset.sum_involution (fun p _ => Prod.swap p)
    · rintro ⟨a,b⟩ _
      by_cases he : a=b
      · simp [g,he]
      · simp only [g, Prod.swap_prod_mk, if_neg he, if_neg (Ne.symm he),sub_zero]
        rw [hs a b,← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
    · rintro ⟨a,b⟩ _ hn he
      have e : b=a := congrArg Prod.fst he
      exact hn (by simp [g,e])
    · exact fun _ _ => Finset.mem_univ _
    · exact fun _ _ => rfl
  rw [Fintype.sum_prod_type] at hg
  simp only [g,Finset.sum_sub_distrib,Fintype.sum_ite_eq] at hg
  exact sub_eq_zero.mp hg

lemma fixed_subset (H : Subgroup G) (hp : IsPGroup 2 H) (p : G → Prop)
    (stable : ∀ j : H, ∀ y : G, p y → p (j.val*y*j.val⁻¹)) :
    Nat.card {y : G // p y} ≡
      Nat.card {y : G // p y ∧ y ∈ Subgroup.centralizer (H:Set G)} [MOD 2] := by
  let X := {y : G // p y}
  let _ : MulAction H X := {
    smul := fun j y => ⟨j.val*y.val*j.val⁻¹,stable j y.val y.property⟩
    one_smul := fun y => Subtype.ext (by change (1:G)*y.val*1⁻¹=y.val; simp)
    mul_smul := fun j k y => Subtype.ext (by
      change j.val*k.val*y.val*(j.val*k.val)⁻¹=j.val*(k.val*y.val*k.val⁻¹)*j.val⁻¹
      group) }
  let e : MulAction.fixedPoints H X ≃
      {y : G // p y ∧ y ∈ Subgroup.centralizer (H:Set G)} := {
    toFun := fun y => ⟨y.val.val,y.val.property,Subgroup.mem_centralizer_iff.mpr (by
      intro j hj
      have he : j*y.val.val*j⁻¹=y.val.val := congrArg Subtype.val
        ((MulAction.mem_fixedPoints.mp y.property) (⟨j,hj⟩ : H))
      exact (mul_inv_eq_iff_eq_mul.mp he))⟩
    invFun := fun y => ⟨⟨y.val,y.property.1⟩,MulAction.mem_fixedPoints.mpr (by
      intro j
      apply Subtype.ext
      change j.val*y.val*j.val⁻¹=y.val
      exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp y.property.2 _ j.property))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  exact hp.card_modEq_card_fixedPoints X

omit [Fintype G] in
lemma mem_Z (x : G) : x ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) := by
  exact Subgroup.mem_centralizer_iff.mpr
    (fun _ h => Subgroup.mem_centralizer_singleton_iff.mp h)

omit [Fintype G] in
lemma Z_le (x : G) : (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) ≤ Subgroup.centralizer {x} := by
  apply Subgroup.centralizer_le
  exact Set.singleton_subset_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)

lemma zmod_fixed {x : G} (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (f : G → ZMod 2)
    (hs : ∀ j : Subgroup.centralizer {x}, ∀ g : G, f (j.val*g*j.val⁻¹) = f g) :
    ∑ g : {g : G // IsConj g x}, f g.val =
      ∑ g : {g : G // IsConj g x}, if g.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then f g.val else 0 := by
  let p := fun g : G => IsConj g x ∧ f g=1
  have hst (j : Subgroup.centralizer {x}) (y : G) (hy : p y) : p (j.val*y*j.val⁻¹) :=
    ⟨(isConj_iff.mpr ⟨j.val,rfl⟩).symm.trans hy.1, (hs j y).trans hy.2⟩
  have hcard : (Nat.card {g : G // p g} : ZMod 2) =
      (Nat.card {g : G // p g ∧ g ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))} : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (fixed_subset _ hp p hst)
  let s := Finset.univ.filter (fun y : G => IsConj y x)
  have hs' (y : G) : y ∈ s ↔ IsConj y x := by
    unfold s
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  rw [← Finset.sum_subtype s hs' f, ← Finset.sum_subtype s hs' (fun y => if y ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then f y else 0)]
  have e : ∀ a : ZMod 2, a = if a=1 then 1 else 0 := by decide
  have e' (g : G) : (if g ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then f g else 0) =
      if f g=1 ∧ g ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then (1:ZMod 2) else 0 := by
    by_cases h : g ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
    · simp only [and_true,h]
      exact e _
    simp [h]
  rw [Finset.sum_congr rfl (s₁:=s) (fun g _ => e (f g)),
    Finset.sum_congr rfl (s₁:=s) (fun g _ => e' g), Finset.sum_boole,Finset.sum_boole]
  simpa only [p,s,Finset.filter_filter,Nat.card_eq_fintype_card,Fintype.card_subtype,
    and_assoc] using hcard

lemma orientation_conj
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (x g j : G) :
    orientation x (j*g*j⁻¹) = orientation x g := by
  have he : IsConj g (j*g*j⁻¹) := isConj_iff.mpr ⟨j,rfl⟩
  have h (a : G) : IsConj (j*g*j⁻¹) a ↔ IsConj g a := ⟨he.trans,he.symm.trans⟩
  simp only [orientation_rule,h]

lemma difference_conj
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (x g j : G) :
    difference x (j*g*j⁻¹) = difference x g := by
  let conjAction (j x : G) : Equiv.Perm {y : G // IsConj y x} := {
    toFun y := ⟨j*y.1*j⁻¹, (isConj_iff.mpr ⟨j,rfl⟩).symm.trans y.2⟩
    invFun y := ⟨j⁻¹*y.1*(j⁻¹)⁻¹, (isConj_iff.mpr ⟨j⁻¹,rfl⟩).symm.trans y.2⟩
    left_inv y := Subtype.ext (by dsimp; group)
    right_inv y := Subtype.ext (by dsimp; group) }
  rw [difference_rule,difference_rule]
  rw [← Equiv.sum_comp (conjAction j x) (fun y => orientation x (y.val*(j*g*j⁻¹)))]
  apply Finset.sum_congr rfl
  intro y _
  change orientation x (j*y.val*j⁻¹*(j*g*j⁻¹))=_
  rw [show j*y.val*j⁻¹*(j*g*j⁻¹) = j*(y.val*g)*j⁻¹ by group,orientation_conj orientation orientation_rule]

lemma pair_diagonal
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (pairSum : G → G → ℤ) (pairSum_rule : ∀ x z, pairSum x z =
      ∑ y : {y : G // IsConj y x}, difference x (y.val*z⁻¹))
    {x : G} (hp : IsPGroup 2 (Subgroup.centralizer {x})) :
    (pairSum x x:ZMod 2) =
      ∑ y : {y : G // IsConj y x}, (orientation x (y.val^2*x⁻¹):ZMod 2) := by
  let X := {y : G // IsConj y x}
  let f := fun y z : X => if y.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then
    if z.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then (orientation x (z.val*(y.val*x⁻¹)):ZMod 2) else 0 else 0
  have hf (y z : X) : f y z = f z y := by
    by_cases hy : y.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
    · by_cases hz : z.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
      · have he := Subgroup.mem_centralizer_iff.mp hy z.val (Z_le x hz)
        simp only [f,if_pos hy,if_pos hz,← mul_assoc,he]
      simp [f,hz]
    simp [f,hy]
  have hrow (y : X) :
      (if y.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then (difference x (y.val*x⁻¹):ZMod 2) else 0) = ∑ z : X, f y z := by
    by_cases hy : y.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
    · simp only [f,if_pos hy,difference_rule,Int.cast_sum]
      apply zmod_fixed hp (fun z => (orientation x (z*(y.val*x⁻¹)):ZMod 2))
      intro j g
      have hm : j.val*(y.val*x⁻¹)=(y.val*x⁻¹)*j.val := by
        apply Subgroup.mem_centralizer_iff.mp (((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).mul_mem hy (((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).inv_mem (mem_Z _))) _
        exact j.property
      rw [show j.val*g*j.val⁻¹*(y.val*x⁻¹)=j.val*(g*(y.val*x⁻¹))*j.val⁻¹ from by
        rw [← mul_assoc j.val g (y.val*x⁻¹),mul_assoc _ (y.val*x⁻¹),← (show Commute j.val (y.val*x⁻¹) from hm).inv_left.eq,← mul_assoc]; group,
        orientation_conj orientation orientation_rule]
    simp [f,hy]
  have hbase (j : Subgroup.centralizer {x}) (g : G) :
      (difference x (j.val*g*j.val⁻¹*x⁻¹):ZMod 2) = (difference x (g*x⁻¹):ZMod 2) := by
    have hx : Commute j.val x := Subgroup.mem_centralizer_singleton_iff.mp j.property
    rw [show j.val*g*j.val⁻¹*x⁻¹=j.val*(g*x⁻¹)*j.val⁻¹ from by
      rw [mul_assoc _ _ x⁻¹,hx.inv_left.inv_right.eq]; group,difference_conj orientation orientation_rule difference difference_rule]
  have hdiag (j : Subgroup.centralizer {x}) (g : G) :
      (orientation x ((j.val*g*j.val⁻¹)^2*x⁻¹):ZMod 2) =
      (orientation x (g^2*x⁻¹):ZMod 2) := by
    have hx : Commute j.val x := Subgroup.mem_centralizer_singleton_iff.mp j.property
    rw [show (j.val*g*j.val⁻¹)^2 = j.val*g^2*j.val⁻¹ from (map_pow (MulAut.conj j.val) g 2).symm,
        show j.val*g^2*j.val⁻¹*x⁻¹=j.val*(g^2*x⁻¹)*j.val⁻¹ from by
          rw [mul_assoc _ _ x⁻¹,hx.inv_left.inv_right.eq]; group,orientation_conj orientation orientation_rule]
  rw [pairSum_rule,Int.cast_sum,zmod_fixed hp (fun y => (difference x (y*x⁻¹):ZMod 2)) hbase,
    Finset.sum_congr rfl (fun y _ => hrow y),sum_mod_two f hf,
    zmod_fixed hp (fun y => (orientation x (y^2*x⁻¹):ZMod 2)) hdiag]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) <;> simp only [f,h,if_true,if_false,pow_two,mul_assoc]

lemma double_row {x : G} (f : G → G → ℤ)
    (h : ∀ j y z, f (j*y*j⁻¹) (j*z*j⁻¹) = f y z) :
    ∑ y : {g : G // IsConj g x}, f y.val x =
      ∑ z : {g : G // IsConj g x}, f x z.val := by
  let conjAction (j x : G) : Equiv.Perm {y : G // IsConj y x} := {
    toFun y := ⟨j*y.1*j⁻¹, (isConj_iff.mpr ⟨j,rfl⟩).symm.trans y.2⟩
    invFun y := ⟨j⁻¹*y.1*(j⁻¹)⁻¹, (isConj_iff.mpr ⟨j⁻¹,rfl⟩).symm.trans y.2⟩
    left_inv y := Subtype.ext (by dsimp; group)
    right_inv y := Subtype.ext (by dsimp; group) }
  let X := {g : G // IsConj g x}
  let _ : Nonempty X := ⟨⟨x,IsConj.refl _⟩⟩
  have r (z : X) : (∑ y : X, f y.val z.val) = ∑ y : X, f y.val x := by
    obtain ⟨j,hj⟩ := isConj_iff.mp z.property.symm
    rw [← Equiv.sum_comp (conjAction j x) (fun y => f y.val z.val)]
    apply Finset.sum_congr rfl
    intro y _
    rw [← hj]
    exact h j y.val x
  have c (y : X) : (∑ z : X, f y.val z.val) = ∑ z : X, f x z.val := by
    obtain ⟨j,hj⟩ := isConj_iff.mp y.property.symm
    rw [← Equiv.sum_comp (conjAction j x) (fun z => f y.val z.val)]
    apply Finset.sum_congr rfl
    intro z _
    rw [← hj]
    exact h j x z.val
  have he := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun z y : X => f y.val z.val)
  simp only [r,c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by positivity : (Fintype.card X:ℤ)≠0) he

lemma diagonal_difference
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (pairSum : G → G → ℤ) (pairSum_rule : ∀ x z, pairSum x z =
      ∑ y : {y : G // IsConj y x}, difference x (y.val*z⁻¹))
    {x : G} (hx : x^4=1)
    (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (hc : (nonRealClasses G).ncard = 2) (hnc : ¬ IsConj x x⁻¹)
    (V : FDRep ℂ G) (hi : (V.character x).im ≠ 0) :
    (pairSum x x:ZMod 2) = (difference x (x^2):ZMod 2) := by
  have h := double_row (x:=x) (fun y z => orientation x (y^2*z⁻¹)) (by
    intro j y z
    rw [show (j*y*j⁻¹)^2 = j*y^2*j⁻¹ from (map_pow (MulAut.conj j) y 2).symm,
        show j*y^2*j⁻¹*(j*z*j⁻¹)⁻¹=j*(y^2*z⁻¹)*j⁻¹ by group,orientation_conj orientation orientation_rule])
  rw [pair_diagonal orientation orientation_rule difference difference_rule pairSum pairSum_rule hp,← Int.cast_sum,h,difference_rule,Int.cast_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hx2 : x^2=(x^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact hx)
  have he : x^2*y.val⁻¹=(y.val*x^2)⁻¹ := by rw [_root_.mul_inv_rev,← hx2]
  rw [he,reverse_orientation orientation orientation_rule V hi hc hnc,Int.cast_neg]
  exact (show ∀ j : ZMod 2, -j=j by decide) _

lemma expand_orientation
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (x g : G) :
    (orientation x g:ZMod 2) =
      ∑ z : {z : G // IsConj z x},
        ((if z.val=g then (1:ZMod 2) else 0) - (if z.val=g⁻¹ then (1:ZMod 2) else 0)) := by
  let s := Finset.univ.filter (fun y : G => IsConj y x)
  have hs (y : G) : y ∈ s ↔ IsConj y x := by
    unfold s
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have he : IsConj g⁻¹ x ↔ IsConj g x⁻¹ :=
    ⟨fun h => by simpa using inv_pair h,fun h => by simpa using inv_pair h⟩
  rw [Finset.sum_sub_distrib,
    ← Finset.sum_subtype s hs (fun z => if z=g then (1:ZMod 2) else 0),
    ← Finset.sum_subtype s hs (fun z => if z=g⁻¹ then (1:ZMod 2) else 0),
    Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp only [orientation_rule,hs,he,Int.cast_sub]
  split_ifs <;> norm_num

omit [Fintype G] in
lemma symmetric_preimage {x t : G} (ht : t^2=1) (hz : t ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))) (u v : G) :
    (if u ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then
        ((if v = u*t then (1:ZMod 2) else 0) - (if v = (u*t)⁻¹ then (1:ZMod 2) else 0)) else 0) =
    (if v ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then
        ((if u = v*t then (1:ZMod 2) else 0) - (if u = (v*t)⁻¹ then (1:ZMod 2) else 0)) else 0) := by
  have h₁ : v = u*t ↔ u = v*t := by
    exact ⟨fun h => by rw [h,mul_assoc,← pow_two,ht,mul_one],
      fun h => by rw [h,mul_assoc,← pow_two,ht,mul_one]⟩
  have h₂ (hu : u ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))) : v = (u*t)⁻¹ ↔ u = (v*t)⁻¹ := by
    have hcomm : Commute u t := Subgroup.mem_centralizer_iff.mp hz u (Z_le x hu)
    constructor
    · intro h
      rw [h,hcomm.eq]
      group
    · intro h
      have h' : v=u⁻¹*t⁻¹ := by rw [h]; group
      rw [h',hcomm.eq,_root_.mul_inv_rev]
  by_cases hu : u ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
  · by_cases hv : v ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
    · simp only [if_pos hu,if_pos hv,h₁,h₂ hu]
    · have h₃ : v ≠ u*t := by intro h; exact hv (h ▸ ((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).mul_mem hu hz)
      have h₄ : v ≠ (u*t)⁻¹ := by intro h; exact hv (h ▸ ((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).inv_mem (((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).mul_mem hu hz))
      rw [if_pos hu,if_neg hv,if_neg h₃,if_neg h₄,sub_zero]
  by_cases hv : v ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
  · have h₃ : u ≠ v*t := by intro h; exact hu (h ▸ ((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).mul_mem hv hz)
    have h₄ : u ≠ (v*t)⁻¹ := by intro h; exact hu (h ▸ ((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).inv_mem (((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).mul_mem hv hz))
    rw [if_neg hu,if_pos hv,if_neg h₃,if_neg h₄,sub_zero]
  rw [if_neg hu,if_neg hv]

lemma difference_fibre
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    {x : G} (hx : orderOf x = 4)
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) :
    (difference x (x^2):ZMod 2) = ((Nat.card {g : G // IsConj g x ∧ g^2=x^2}):ZMod 2) := by
  let X := {g : G // IsConj g x}
  let t := x^2
  have ht : t^2=1 := by
    unfold t
    rw [← pow_mul]
    exact (show x^4=1 from by rw [← hx,pow_orderOf_eq_one])
  have hz : t ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) := ((Subgroup.centralizer (Subgroup.centralizer {x}:Set G))).pow_mem (mem_Z x) 2
  have ht' : t≠1 := by
    intro h
    have h' := orderOf_dvd_of_pow_eq_one (show x^2=1 from h)
    rw [hx] at h'
    norm_num at h'
  let f := fun u v : X => if u.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then
    ((if v.val = u.val*t then (1:ZMod 2) else 0) -
      (if v.val = (u.val*t)⁻¹ then (1:ZMod 2) else 0)) else 0
  have hf (u v : X) : f u v = f v u := symmetric_preimage ht hz _ _
  have hr (u : X) : (if u.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then (orientation x (u.val*t):ZMod 2) else 0) =
      ∑ v : X, f u v := by
    by_cases hu : u.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
    · simp only [f,if_pos hu]
      exact expand_orientation orientation orientation_rule x _
    simp [f,hu]
  have hd (u : X) : f u u = if u.val ∈ (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) then
      (if u.val^2=t then (1:ZMod 2) else 0) else 0 := by
    have hne : u.val ≠ u.val*t := fun h => ht' (mul_left_cancel (h.symm.trans (mul_one _).symm))
    have he : u.val = (u.val*t)⁻¹ ↔ u.val^2=t := by
      rw [← mul_eq_one_iff_eq_inv,← mul_assoc,← pow_two,mul_eq_one_iff_eq_inv]
      rw [show t⁻¹=t from (eq_inv_of_mul_eq_one_left (by rwa [← pow_two])).symm]
    simp only [f,if_neg hne,he,zero_sub,show ∀ a : ZMod 2, -a=a by decide]
  have h₁ (j : Subgroup.centralizer {x}) (g : G) :
      (orientation x (j.val*g*j.val⁻¹*t):ZMod 2) = (orientation x (g*t):ZMod 2) := by
    have h : Commute j.val t := Subgroup.mem_centralizer_iff.mp hz _ j.property
    rw [show j.val*g*j.val⁻¹*t=j.val*(g*t)*j.val⁻¹ by rw [mul_assoc _ _ t,h.inv_left.eq]; group,
      orientation_conj orientation orientation_rule]
  have h₂ (j : Subgroup.centralizer {x}) (g : G) :
      (if (j.val*g*j.val⁻¹)^2=t then (1:ZMod 2) else 0) =
        if g^2=t then 1 else 0 := by
    have hm : (MulAut.conj j.val) t = t :=
      mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hz _ j.property)
    have he : (j.val*g*j.val⁻¹)^2=t ↔ g^2=t := by
      change (MulAut.conj j.val g)^2=t ↔ _
      rw [← map_pow]
      exact ⟨fun h => (MulAut.conj j.val).injective (h.trans hm.symm),fun h => by rw [h,hm]⟩
    simp only [he]
  change (difference x t:ZMod 2) = _
  rw [difference_rule,Int.cast_sum,zmod_fixed hp (fun y => (orientation x (y*t):ZMod 2)) h₁,
    Finset.sum_congr rfl (fun y _ => hr y),sum_mod_two f hf,Finset.sum_congr rfl (fun y _ => hd y),
    ← zmod_fixed hp (fun y => if y^2=t then (1:ZMod 2) else 0) h₂]
  let s := Finset.univ.filter (fun y : G => IsConj y x)
  have hs (y : G) : y ∈ s ↔ IsConj y x := by
    unfold s
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  rw [← Finset.sum_subtype s hs (fun y => if y^2=t then (1:ZMod 2) else 0),
    Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [s,t,Finset.filter_filter]

lemma odd_square {u : ℤ} (h : u % 2 ≠ 0) : ∃ j : ℤ, u^2 = 4*j+1 := by
  have he : u = 2*(u/2)+1 := by omega
  refine ⟨(u/2)^2+u/2,?_⟩
  conv_lhs => rw [he]
  ring

/- Put D = F(x), L = E/m. Eliminating d gives 2 a² L = D² (b² - a²).
The absolute value of b is a power of two, strictly larger than that of a.
If a is nonzero, stripping powers of two from D gives an obstruction
L congruent to 6 times 4^t modulo 8 times 4^t, with t = v₂(D) - 1. -/

lemma scaled_congruence {q u : ℕ} (hq : Odd q) (hu : Odd u)
    (B : ℤ) (k n : ℕ) (h : 2*(q:ℤ)^2*B =
      ((2:ℤ)^n * u)^2 * (((2:ℤ)^(k+1))^2-(q:ℤ)^2)) :
    ∃ t : ℕ, n=t+1 ∧ (8:ℤ)*4^t ∣ B-6*4^t := by
  have hq' : Odd (q:ℤ) := by exact_mod_cast hq
  have hu' : Odd (u:ℤ) := by exact_mod_cast hu
  obtain ⟨v,hv⟩ := odd_square (show (q:ℤ)%2≠0 by rw [Int.odd_iff.mp hq']; decide)
  obtain ⟨w,hw⟩ := odd_square (show (u:ℤ)%2≠0 by rw [Int.odd_iff.mp hu']; decide)
  have hbase : ((2:ℤ)^(k+1))^2 = 4*((2:ℤ)^k)^2 := by rw [pow_succ]; ring
  cases n with
  | zero =>
    rw [pow_zero,one_mul,hbase,hv,hw] at h
    have aux : 2*((4*v+1)*B-(8*w*((2:ℤ)^k)^2 - 8*w*v - 2*w + 2*((2:ℤ)^k)^2 - 2*v)) = -1 := by
      linear_combination h
    omega
  | succ t =>
    refine ⟨t,rfl,?_⟩
    have hcop : IsCoprime ((8:ℤ)*4^t) ((q:ℤ)^2) := by
      rw [show (8:ℤ)*4^t=2^(3+2*t) by rw [pow_add,pow_mul]; norm_num]
      exact (Int.isCoprime_two_left.mpr hq').pow_left.pow_right
    apply hcop.dvd_of_dvd_mul_left
    have hh : (q:ℤ)^2 * B =
        2 * (4:ℤ)^t * (u:ℤ)^2 * (4*((2:ℤ)^k)^2-(q:ℤ)^2) := by
      rw [mul_pow, pow_succ (2:ℤ) t,mul_pow,hbase] at h
      rw [show ((2:ℤ)^t)^2=4^t by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num] at h
      apply mul_left_cancel₀ (by norm_num : (2:ℤ)≠0)
      linear_combination h
    refine ⟨(4*w+1)*(((2:ℤ)^k)^2-v)-w-3*v-1,?_⟩
    rw [mul_sub,hh,hw,hv]
    ring

lemma dyadic_bound {a B D : ℤ} {s : ℕ} (ha : a≠0) (hd : D≠0)
    (hl : a^2 < ((2:ℤ)^s)^2)
    (he : 2*a^2*B=D^2*(((2:ℤ)^s)^2-a^2)) :
    ∃ t : ℕ, 2^(t+1) ≤ D.natAbs ∧ (∃ u : ℕ, Odd u ∧ D.natAbs=2^(t+1)*u) ∧
      ¬ (2:ℤ)^(t+2) ∣ D ∧ (8:ℤ)*4^t ∣ B-6*4^t := by
  obtain ⟨k,q,hq,hk⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha)
  obtain ⟨n,u,hu,hn⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hd)
  have hs : k<s := by
    have h : a.natAbs<2^s := by
      rw [← Int.natAbs_pow_two] at hl
      have hp : (0:ℤ) < 2^s := by positivity
      have hh : (a.natAbs:ℤ)<2^s := by nlinarith
      exact_mod_cast hh
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)) ⟨q,hk⟩) h)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [← Int.natAbs_pow_two a,← Int.natAbs_pow_two D,hk,hn,
    show k+1+j=k+(j+1) by omega,pow_add (2:ℤ) k] at he
  push_cast at he
  have hh : 2*(q:ℤ)^2 * B = ((2:ℤ)^n*u)^2 * (((2:ℤ)^(j+1))^2-(q:ℤ)^2) := by
    apply mul_left_cancel₀ (by positivity : ((2:ℤ)^k)^2 ≠ 0)
    linear_combination he
  obtain ⟨t,rfl,ht⟩ := scaled_congruence hq hu B j n hh
  refine ⟨t,Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd)) ⟨u,hn⟩,⟨u,hu,hn⟩,?_,ht⟩
  rintro ⟨r,hr⟩
  have hh' : D.natAbs = 2^(t+2)*r.natAbs := by
    rw [hr,Int.natAbs_mul,Int.natAbs_pow]
    rfl
  have hu' : u = 2*r.natAbs := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(t+1))
    rw [← hn,hh',pow_succ 2 (t+1),mul_assoc]
  rw [Nat.odd_iff] at hu
  omega

lemma shift_energy
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (realEnergy : G → ℤ) (realEnergy_rule : ∀ x, realEnergy x =
      ∑ g : G, if IsConj g g⁻¹ then (difference x g)^2 else 0)
    (realShift : G → ℤ) (realShift_rule : ∀ x, realShift x =
      ∑ g : G, if IsConj g g⁻¹ then orientation x (x*g)*difference x g else 0)
    (x : G) :
    (Nat.card {y : G // IsConj y x}:ℤ) * realShift x = realEnergy x := by
  let f := fun y g : G => if IsConj g g⁻¹ then orientation x (y*g)*difference x g else 0
  have hsame (y : {y : G // IsConj y x}) : ∑ g : G, f y.val g = realShift x := by
    obtain ⟨j,hj⟩ := isConj_iff.mp y.property.symm
    rw [← Equiv.sum_comp (MulAut.conj j).toEquiv (f y.val),realShift_rule]
    apply Finset.sum_congr rfl
    intro g _
    have h : IsConj g (j*g*j⁻¹) := isConj_iff.mpr ⟨j,rfl⟩
    have he : IsConj (j*g*j⁻¹) (j*g*j⁻¹)⁻¹ ↔ IsConj g g⁻¹ :=
      ⟨real_of_conj h,real_of_conj h.symm⟩
    change f y.val (j*g*j⁻¹) = _
    unfold f
    rw [← hj, show j*x*j⁻¹*(j*g*j⁻¹) = j*(x*g)*j⁻¹ by group,orientation_conj orientation orientation_rule,difference_conj orientation orientation_rule difference difference_rule]
    simp only [he]
  have he : (∑ y : {y : G // IsConj y x}, ∑ g : G, f y.val g) = realEnergy x := by
    rw [Finset.sum_comm,realEnergy_rule]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : IsConj g g⁻¹
    · simp only [f,if_pos h, ← Finset.sum_mul, pow_two]
      rw [difference_rule]
    simp only [f,if_neg h,Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun y _ => hsame y),Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at he
  rwa [Nat.card_eq_fintype_card]

lemma square_four (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  by_cases he : x%2=0
  · have hx : x=2*(x/2) := by omega
    have ha : x^2=4*(x/2)^2 := by
      conv_lhs => rw [hx]
      ring
    omega
  obtain ⟨k,hk⟩ := odd_square he
  omega

lemma even_of_square {x : ℤ} (h : x^2%4=0) : x%2=0 := by
  by_contra he
  obtain ⟨k,hk⟩ := odd_square he
  omega

lemma even_D_aux {A D : ℤ} {d : ℕ} (hd : d>0) {u v : ℤ}
    (hA : (d:ℤ)^2*A=u^2+v^2) (hD : (d:ℤ)*D=2*u) :
    D%2=0 := by
  induction d using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    by_cases he : d%2=0
    · have hd' : (d:ℤ)=2*((d/2:ℕ):ℤ) := by omega
      have h : u^2+v^2=4*(((d/2:ℕ):ℤ)^2*A) := by rw [← hA,hd']; ring
      have hu := even_of_square (x:=u) (by have := square_four u; have := square_four v; omega)
      have hv := even_of_square (x:=v) (by have := square_four u; have := square_four v; omega)
      have eu : u=2*(u/2) := by omega
      have ev : v=2*(v/2) := by omega
      apply ih (d/2) (by omega) (by omega) (u:=u/2) (v:=v/2)
      · rw [eu,ev] at h
        apply mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0)
        linear_combination -h
      · rw [hd',eu] at hD
        apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
        linear_combination hD
    have hd' : (d:ℤ) = 2*((d/2:ℕ):ℤ)+1 := by omega
    rw [hd'] at hD
    have h : D=2*(u-((d/2:ℕ):ℤ)*D) := by linear_combination hD
    omega

lemma energy_system
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (pairSum : G → G → ℤ) (pairSum_rule : ∀ x z, pairSum x z =
      ∑ y : {y : G // IsConj y x}, difference x (y.val*z⁻¹))
    (realEnergy : G → ℤ) (realEnergy_rule : ∀ x, realEnergy x =
      ∑ g : G, if IsConj g g⁻¹ then (difference x g)^2 else 0)
    {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : x^4=1)
    (hnc : ¬ IsConj x x⁻¹) (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (hd : 0 < Module.finrank ℂ V) :
    difference x x % 2 = 0 ∧
    realEnergy x = (Nat.card {y : G // IsConj y x}:ℤ)*(2*pairSum x x - difference x x^2) := by
  let m := Nat.card {y : G // IsConj y x}
  let d := Module.finrank ℂ V
  have ha := pair_sum_value orientation orientation_rule difference difference_rule pairSum pairSum_rule hc hnc V hi x (IsConj.refl x)
  have he := energy_constraint orientation orientation_rule difference difference_rule realEnergy realEnergy_rule hc hnc V hi
  have hh := D_value orientation orientation_rule difference difference_rule hc hnc V hi x
  rw [one_orientation orientation orientation_rule hnc,Int.cast_one,mul_one,← two_mul] at hh
  obtain ⟨a,b,ha',hb'⟩ := integral_parts hx V
  rw [ha',hb'] at ha he
  rw [ha'] at hh
  have hAI : (d:ℤ)^2*pairSum x x = (m:ℤ)^2*(a^2+b^2) := by exact_mod_cast ha
  have hEI : (d:ℤ)^2*realEnergy x = 2*(m:ℤ)^3*(b^2-a^2) := by exact_mod_cast he
  have hDI : (d:ℤ)*difference x x = (m:ℤ)*(2*a) := by exact_mod_cast hh
  constructor
  · apply even_D_aux (A:=pairSum x x) hd (u:=(m:ℤ)*a) (v:=(m:ℤ)*b)
    · rw [hAI]; ring
    · rw [hDI]; ring
  · have hd' : 0 < d := hd
    apply mul_left_cancel₀ (by positivity : (d:ℤ)^2 ≠ 0)
    have hd2 := congrArg (fun z : ℤ => z^2) hDI
    change (d:ℤ)^2*realEnergy x=(d:ℤ)^2*((m:ℤ)*(2*pairSum x x - difference x x^2))
    linear_combination hEI - 2*(m:ℤ)*hAI + (m:ℤ)*hd2

lemma delta_lt
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    {x : G} (hnc : ¬ IsConj x x⁻¹) (hx : x^4=1) :
    (difference x x).natAbs < Nat.card {y : G // IsConj y x} := by
  have hs : (x*x)*(x*x)=1 := by rw [← pow_two,← pow_two,← pow_mul]; exact hx
  have hr : IsConj (x*x) (x*x)⁻¹ := by
    nth_rw 2 [eq_inv_of_mul_eq_one_left hs]
    rw [inv_inv]
  have ho : orientation x (x*x) = 0 :=
    zero_orientation orientation orientation_rule (fun h => hnc (real_of_conj h.symm hr))
      (fun h => hnc (by simpa using (real_of_conj h.symm hr).symm))
  let X := {y : G // IsConj y x}
  let f := fun y : X => orientation x (y.val*x)
  have hh : (∑ y : X, |f y|) < ∑ _ : X, (1:ℤ) := by
    apply Finset.sum_lt_sum
    · intro y _
      unfold f; rw [orientation_rule]
      split_ifs <;> norm_num
    · refine ⟨⟨x,IsConj.refl _⟩,Finset.mem_univ _,?_⟩
      change |orientation x (x*x)| < 1
      rw [ho,abs_zero]
      exact zero_lt_one
  have he := lt_of_le_of_lt (Finset.abs_sum_le_sum_abs f Finset.univ) hh
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    ← Int.natCast_natAbs] at he
  rw [difference_rule]
  exact_mod_cast he

lemma local_bound
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (pairSum : G → G → ℤ) (pairSum_rule : ∀ x z, pairSum x z =
      ∑ y : {y : G // IsConj y x}, difference x (y.val*z⁻¹))
    (realEnergy : G → ℤ) (realEnergy_rule : ∀ x, realEnergy x =
      ∑ g : G, if IsConj g g⁻¹ then (difference x g)^2 else 0)
    (realShift : G → ℤ) (realShift_rule : ∀ x, realShift x =
      ∑ g : G, if IsConj g g⁻¹ then orientation x (x*g)*difference x g else 0)
    {x : G} (hc : (nonRealClasses G).ncard = 2) (hx : orderOf x=4)
    (hnc : ¬ IsConj x x⁻¹) (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (V : FDRep ℂ G) [Simple V] (hi : (V.character x).im ≠ 0)
    (ha : (V.character x).re ≠ 0) (hd : 0 < Module.finrank ℂ V) :
    ∃ t : ℕ, 2^(t+1)<Nat.card {y : G // IsConj y x} ∧
      (Nat.card (Subgroup.centralizer {x}) = 16 → Group.IsPerfect G ∧
        ∃ w : ℕ, Odd w ∧ Nat.card {y : G // IsConj y x} = 2^t*w) ∧
      ¬ (2:ℤ)^(t+2) ∣ difference x x ∧
        (t=0 ↔ Odd ((Nat.card {g : G // IsConj g x ∧ g^2=x^2}))) ∧
        (8:ℤ)*4^t ∣ realShift x - 6*4^t := by
  let m := (Nat.card {y : G // IsConj y x}:ℤ)
  let d := (Module.finrank ℂ V:ℤ)
  let _ : Nonempty {y : G // IsConj y x} := ⟨⟨x,IsConj.refl _⟩⟩
  have hm : m≠0 := by unfold m; exact_mod_cast (Nat.card_pos (α:={y : G // IsConj y x})).ne'
  have hd' : d≠0 := by unfold d; positivity
  have hx4 : x^4=1 := by rw [← hx,pow_orderOf_eq_one]
  have he' : m * realShift x = realEnergy x := shift_energy orientation orientation_rule difference difference_rule realEnergy realEnergy_rule realShift realShift_rule x
  obtain ⟨a,b,hare,_⟩ := integral_parts hx4 V
  have ha' : a ≠ 0 := by intro h; apply ha; rw [hare,h,Int.cast_zero]
  obtain ⟨s,hk,_⟩ := imaginary_power hc hx4 hnc V hi
  have hlt := real_sq_lt_im_sq hc hnc V hi hd
  rw [hk,hare] at hlt
  have he := energy_constraint orientation orientation_rule difference difference_rule realEnergy realEnergy_rule hc hnc V hi
  rw [hk,hare] at he
  have hEI : d^2*realEnergy x=2*m^3*(((2:ℤ)^s)^2-a^2) := by
    unfold d m
    exact_mod_cast he
  have hL : d^2*realShift x=2*m^2*(((2:ℤ)^s)^2-a^2) := by
    apply mul_left_cancel₀ hm
    rw [← he'] at hEI
    linear_combination hEI
  have hΔ := D_value orientation orientation_rule difference difference_rule hc hnc V hi x
  rw [one_orientation orientation orientation_rule hnc,Int.cast_one,mul_one,← two_mul,hare] at hΔ
  have hD : d*difference x x=m*(2*a) := by unfold d m; exact_mod_cast hΔ
  have hdn : difference x x ≠ 0 := by
    intro h
    rw [h,mul_zero] at hD
    exact mul_ne_zero hm (mul_ne_zero (by decide) ha') hD.symm
  have hsq := congrArg (fun k : ℤ => k^2) hD
  have hl : 2*a^2*realShift x=difference x x^2*(((2:ℤ)^s)^2-a^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    linear_combination 2*a^2*hL - (((2:ℤ)^s)^2-a^2)*hsq
  obtain ⟨t,hbound,⟨u,hu,hu'⟩,hnd,hmod⟩ := dyadic_bound ha' hdn (by exact_mod_cast hlt) hl
  refine ⟨t,lt_of_le_of_lt hbound (delta_lt orientation orientation_rule difference difference_rule hnc hx4),?_,hnd,?_,hmod⟩
  · intro h16
    obtain ⟨ho,hperfect,hsign⟩ := exceptional_16 orientation orientation_rule
      hc hx4 hnc V hi ha hd h16
    have ha1 : a.natAbs=1 := by
      rw [hare] at hsign
      rcases hsign with h|h
      · rw [show a=1 by exact_mod_cast h]; rfl
      · rw [show a= -1 by exact_mod_cast h]; rfl
    have hnat := congrArg Int.natAbs hD
    rw [Int.natAbs_mul,Int.natAbs_mul, Int.natAbs_mul,ha1,hu',mul_one] at hnat
    change Module.finrank ℂ V * (2^(t+1)*u)=Nat.card {y : G // IsConj y x}*2 at hnat
    refine ⟨hperfect,Module.finrank ℂ V * u,ho.mul hu,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0<2)
    rw [← hnat,pow_succ]
    ring
  obtain ⟨hpair,hE⟩ := energy_system orientation orientation_rule difference difference_rule pairSum pairSum_rule realEnergy realEnergy_rule hc hx4 hnc V hi hd
  have hVal : realShift x = 2*pairSum x x-difference x x^2 :=
    mul_left_cancel₀ hm (he'.trans hE)
  have hD4 : difference x x^2%4=0 := by
    have hh : difference x x=2*(difference x x/2) := by omega
    have h : difference x x^2=4*(difference x x/2)^2 := by
      conv_lhs => rw [hh]
      ring
    omega
  have hf : (pairSum x x:ZMod 2) = ((Nat.card {g : G // IsConj g x ∧ g^2=x^2}):ZMod 2) :=
    (diagonal_difference orientation orientation_rule difference difference_rule pairSum pairSum_rule hx4 hp hc hnc V hi).trans (difference_fibre orientation orientation_rule difference difference_rule hx hp)
  have h0 : (pairSum x x:ZMod 2)=0 ↔ ((Nat.card {g : G // IsConj g x ∧ g^2=x^2}):ZMod 2)=0 := by rw [hf]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,CharP.cast_eq_zero_iff (ZMod 2) 2,
    Int.dvd_iff_emod_eq_zero,Nat.dvd_iff_mod_eq_zero] at h0
  rw [Nat.odd_iff]
  obtain ⟨j,hj⟩ := hmod
  cases t with
  | zero => rw [pow_zero] at hj; omega
  | succ n =>
    have h : realShift x = 4*(6*4^n+8*4^n*j) := by
      rw [pow_succ (4:ℤ) n] at hj
      linear_combination hj
    omega

/- Trim a weighted sum by throwing away orbits large enough to have
zero contribution at the chosen power of two. -/

lemma orbit_sum_dvd {P M : Type} [Group P] [Fintype M] [MulAction P M]
    (hp : IsPGroup 2 P) (f : M → ℤ) (hf : ∀ j : P, ∀ a : M, f (j • a)=f a)
    (n : ℕ) (hs : ∀ a : M, Nat.card (MulAction.orbit P a) < 2^n → f a=0) :
    (2:ℤ)^n ∣ ∑ a : M, f a := by
  classical
  suffices hh : ∀ s : Finset M, (∀ a ∈ s, ∀ j : P, j • a ∈ s) → (2:ℤ)^n ∣ ∑ a ∈ s, f a from
    hh _ (fun _ _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hst
    by_cases hne : s.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
      exact dvd_zero _
    obtain ⟨a,ha⟩ := hne
    let o := (MulAction.orbit P a).toFinset
    have ho (b : M) : b ∈ o ↔ b ∈ MulAction.orbit P a := Set.mem_toFinset
    have hos : o ⊆ s := by
      intro b hb
      obtain ⟨j,rfl⟩ := MulAction.mem_orbit_iff.mp ((ho b).mp hb)
      exact hst a ha j
    have hn : o.Nonempty := ⟨a,(ho a).mpr (MulAction.mem_orbit_self a)⟩
    rw [← Finset.sum_sdiff hos]
    apply dvd_add
    · apply ih _ (Finset.sdiff_ssubset hos hn)
      intro b hb j
      obtain ⟨hbs,hbo⟩ := Finset.mem_sdiff.mp hb
      apply Finset.mem_sdiff.mpr
      refine ⟨hst b hbs j, fun h => hbo ?_⟩
      rw [ho,← MulAction.orbit_eq_iff]
      rw [ho,← MulAction.orbit_eq_iff,MulAction.orbit_smul] at h
      exact h
    have hf' : ∑ b ∈ o, f b = (Nat.card (MulAction.orbit P a):ℤ) * f a := by
      have he (b : M) (hb : b ∈ o) : f b=f a := by
        obtain ⟨j,rfl⟩ := MulAction.mem_orbit_iff.mp ((ho b).mp hb)
        exact hf j _
      rw [Finset.sum_congr rfl he, Finset.sum_const,nsmul_eq_mul,
        Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']
    rw [hf']
    by_cases hh : Nat.card (MulAction.orbit P a) < 2^n
    · rw [hs a hh,mul_zero]
      exact dvd_zero _
    obtain ⟨k,hk⟩ := hp.card_orbit a
    rw [hk] at hh ⊢
    push_cast
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (le_of_not_gt hh))) _

lemma orbit_trim {P M : Type} [Group P] [Fintype M] [MulAction P M]
    (hp : IsPGroup 2 P) (f : M → ℤ) (hf : ∀ j : P, ∀ a : M, f (j • a)=f a)
    (n : ℕ) :
    (2:ℤ)^n ∣ ((∑ a : M, f a) - ∑ a : M,
      if Nat.card (MulAction.orbit P a) < 2^n then f a else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply orbit_sum_dvd hp _ _ n
  · intro a ha
    rw [if_pos ha,sub_self]
  · intro j a
    simp only [hf j a,MulAction.orbit_smul]

lemma local_trim
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    (realShift : G → ℤ) (realShift_rule : ∀ x, realShift x =
      ∑ g : G, if IsConj g g⁻¹ then orientation x (x*g)*difference x g else 0)
    {x : G} (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (n : ℕ) :
    (2:ℤ)^n ∣ realShift x -
      ∑ p : G × G,
        if Nat.card {q : G × G // ∃ j : G, j*x=x*j ∧
          (j*p.1*j⁻¹,j*p.2*j⁻¹)=q} < 2^n then
          if IsConj p.1 p.1⁻¹ ∧ IsConj p.2 x then
            orientation x (x*p.1) * orientation x (p.2*p.1)
          else 0
        else 0 := by
  let P := Subgroup.centralizer {x}
  let f := fun p : G × G =>
    if IsConj p.1 p.1⁻¹ ∧ IsConj p.2 x then
      orientation x (x*p.1)*orientation x (p.2*p.1)
    else 0
  let act : MulAction P (G × G) := {
    smul := fun j p => (j.val*p.1*j.val⁻¹,j.val*p.2*j.val⁻¹)
    one_smul := fun p => by change ((1:G)*p.1*1⁻¹,(1:G)*p.2*1⁻¹)=p; simp
    mul_smul := fun j k p => by
      change (j.val*k.val*p.1*(j.val*k.val)⁻¹,j.val*k.val*p.2*(j.val*k.val)⁻¹)=
        (j.val*(k.val*p.1*k.val⁻¹)*j.val⁻¹,j.val*(k.val*p.2*k.val⁻¹)*j.val⁻¹)
      apply Prod.ext <;> dsimp <;> group }
  let _ : SMul P (G × G) := act.toSMul
  have hf (j : P) (p : G × G) : f (j • p) = f p := by
    rcases p with ⟨g,y⟩
    change f ((j:G)*g*j.val⁻¹,j.val*y*j.val⁻¹) = _
    have hg : IsConj g (j.val*g*j.val⁻¹) := isConj_iff.mpr ⟨j.val,rfl⟩
    have hy : IsConj y (j.val*y*j.val⁻¹) := isConj_iff.mpr ⟨j.val,rfl⟩
    have he : IsConj (j.val*g*j.val⁻¹) (j.val*g*j.val⁻¹)⁻¹ ↔ IsConj g g⁻¹ :=
      ⟨real_of_conj hg,real_of_conj hg.symm⟩
    have he' : IsConj (j.val*y*j.val⁻¹) x ↔ IsConj y x := ⟨hy.trans,hy.symm.trans⟩
    have hj : j.val*x=x*j.val := Subgroup.mem_centralizer_singleton_iff.mp j.property
    have hxg : x*(j.val*g*j.val⁻¹)=j.val*(x*g)*j.val⁻¹ := by
      simp only [← mul_assoc,hj]
    have hyg : j.val*y*j.val⁻¹*(j.val*g*j.val⁻¹)=j.val*(y*g)*j.val⁻¹ := by group
    simp only [f,he,he',hxg,hyg,orientation_conj orientation orientation_rule]
  have hsum : ∑ p : G × G, f p = realShift x := by
    rw [Fintype.sum_prod_type,realShift_rule]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : IsConj g g⁻¹
    · simp only [f,hg,true_and,if_true,difference_rule,Finset.mul_sum]
      rw [← Finset.sum_filter]
      apply Finset.sum_subtype
      intro y
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    simp only [f,if_neg hg,if_neg (fun h : IsConj g g⁻¹ ∧ _ => hg h.1),Finset.sum_const_zero]
  have he (p : G × G) : MulAction.orbit P p =
      {q : G × G | ∃ j : G, j*x=x*j ∧ (j*p.1*j⁻¹,j*p.2*j⁻¹)=q} := by
    ext q
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨j,hj⟩ => ⟨j.val,Subgroup.mem_centralizer_singleton_iff.mp j.property,hj⟩,
      fun ⟨j,hj,h⟩ => ⟨⟨j,Subgroup.mem_centralizer_singleton_iff.mpr hj⟩,h⟩⟩
  have hm := @orbit_trim P (G × G) _ _ act hp f hf n
  rw [hsum] at hm
  simp only [he] at hm
  exact hm

lemma same_center_card {x y : G} (hy : IsConj y x) :
    Nat.card (Subgroup.centralizer {y}) = Nat.card (Subgroup.centralizer {x}) := by
  have he : {u : G | IsConj u y} = {u : G | IsConj u x} := by
    ext u
    exact ⟨fun h => IsConj.trans h hy,fun h => IsConj.trans h hy.symm⟩
  have h := class_length y
  have hh : Nat.card {u : G // IsConj u y} = Nat.card {u : G // IsConj u x} :=
    congrArg (fun s : Set G => Nat.card s) he
  rw [hh] at h
  let _ : Nonempty {u : G // IsConj u x} := ⟨⟨x,IsConj.refl _⟩⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans (class_length x).symm)

lemma centralizer_orbit (x y : G) :
    Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} *
      Nat.card (Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} : Subgroup G) =
        Nat.card (Subgroup.centralizer {x}) := by
  let P := Subgroup.centralizer {x}
  let R := (P ⊓ Subgroup.centralizer {y} : Subgroup G)
  let act : MulAction P G := {
    smul := fun j w => j.val*w*j.val⁻¹
    one_smul := fun w => by change (1:G)*w*1⁻¹=w; simp
    mul_smul := fun j k w => by
      change j.val*k.val*w*(j.val*k.val)⁻¹=j.val*(k.val*w*k.val⁻¹)*j.val⁻¹
      group }
  let _ : SMul P G := act.toSMul
  have he : MulAction.orbit P y =
      {z : G | ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} := by
    ext z
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨j,hj⟩ => ⟨j.val,Subgroup.mem_centralizer_singleton_iff.mp j.property,hj⟩,
      fun ⟨j,hj,h⟩ => ⟨⟨j,Subgroup.mem_centralizer_singleton_iff.mpr hj⟩,h⟩⟩
  have hs (j : P) : j ∈ MulAction.stabilizer P y ↔ j.val ∈ Subgroup.centralizer {y} := by
    rw [MulAction.mem_stabilizer_iff,Subgroup.mem_centralizer_singleton_iff]
    exact mul_inv_eq_iff_eq_mul
  let e : MulAction.stabilizer P y ≃ R :=
    { toFun := fun j => ⟨j.val.val,j.val.property,(hs j.val).mp j.property⟩
      invFun := fun j => ⟨⟨j.val,j.property.1⟩,(hs _).mpr j.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite (MulAction.orbit P y)
  let _ := Fintype.ofFinite (MulAction.stabilizer P y)
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P y
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_congr e,he] at h
  exact h

lemma orbit_two {x y : G}
    (h : Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 4)
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) : x^2*y=y*x^2 := by
  let U := {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z}
  let R := (Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} : Subgroup G)
  have hdiv : Nat.card U ∣ Nat.card (Subgroup.centralizer {x}) :=
    ⟨Nat.card R,(centralizer_orbit x y).symm⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
  rw [hk] at hdiv
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hu : Nat.card U ≤ 2 := by
    change Nat.card U < 4 at h
    rw [hl] at h ⊢
    have hl' := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^l < 2^2 from h)
    interval_cases l <;> decide
  let a : U := ⟨y,1,by simp,by simp⟩
  let b : U := ⟨x*y*x⁻¹,x,rfl,rfl⟩
  let c : U := ⟨x^2*y*(x^2)⁻¹,x^2,by group,rfl⟩
  by_contra hn
  have hc : x*y*x⁻¹ ≠ y := by
    intro hh
    apply hn
    have he := mul_inv_eq_iff_eq_mul.mp hh
    rw [pow_two,mul_assoc,he,← mul_assoc,he,mul_assoc]
  have hba : b ≠ a := fun hh => hc (congrArg Subtype.val hh)
  have hca : c ≠ a := fun hh => hn (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hh))
  have hcb : c ≠ b := by
    intro e
    have he : x^2*y*(x^2)⁻¹=x*y*x⁻¹ := congrArg Subtype.val e
    apply hc
    calc
      _ = x⁻¹*(x^2*y*(x^2)⁻¹)*x := by group
      _ = _ := by rw [he]; group
  let _ := Fintype.ofFinite U
  have ht := Finset.card_le_univ ({c,b,a} : Finset U)
  simp [hba,hca,hcb,← Nat.card_eq_fintype_card] at ht
  omega

/- The odd fibre. The centralizer ideas and the two-point obstruction
come from @neurofoo's notes 2422974, 2425160, 2425493 and 2425851.
We start with odd fibre size. Inversion pairs off any real orbit of
square roots. A second central involution would then pair the fixed
roots of the indicated class up to inversion, contradicting parity. -/

lemma involution_even {Y : Type} [Finite Y] (f : Y → Y)
    (h : ∀ y, f (f y) = y) (hne : ∀ y, f y ≠ y) :
    2 ∣ Nat.card Y := by
  classical
  let _ := Fintype.ofFinite Y
  have hh : ∑ _ : Y, (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun y _ => f y)
    · intro _ _
      decide
    · intro y _ _
      exact hne y
    · exact fun _ _ => Finset.mem_univ _
    · exact fun y _ => h y
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    CharP.cast_eq_zero_iff (ZMod 2) 2] at hh
  exact hh

omit [Fintype G] in
lemma orbit_fibre (x : G) :
    {z : G | ∃ j : G, j*x^2=x^2*j ∧ j*x*j⁻¹=z} =
      {z : G | IsConj z x ∧ z^2=x^2} := by
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨(isConj_iff.mpr ⟨j,rfl⟩).symm,?_⟩
    change (MulAut.conj j x)^2=x^2
    rw [← map_pow]
    exact mul_inv_eq_iff_eq_mul.mpr hj
  · rintro ⟨hz,he⟩
    obtain ⟨j,rfl⟩ := isConj_iff.mp hz.symm
    refine ⟨j,mul_inv_eq_iff_eq_mul.mp ?_,rfl⟩
    change MulAut.conj j (x^2)=x^2
    rw [map_pow]
    exact he

lemma fibre_length (x : G) :
    Nat.card {z : G // IsConj z x ∧ z^2=x^2} * Nat.card (Subgroup.centralizer {x}) =
      Nat.card (Subgroup.centralizer {x^2}) := by
  have h := centralizer_orbit (x^2) x
  have he := congrArg (fun s : Set G => Nat.card s) (orbit_fibre x)
  have hle : Subgroup.centralizer {x} ≤ Subgroup.centralizer {x^2} := by
    intro j hj
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [Subgroup.mem_centralizer_singleton_iff] at hj
    exact (show Commute j x from hj).pow_right 2
  rw [inf_eq_right.mpr hle] at h
  exact (congrArg (· * Nat.card (Subgroup.centralizer {x})) he.symm).trans h

lemma real_even_orbit {x y : G} (hy : IsConj y y⁻¹) (hy2 : y^2 ≠ 1)
    (hxy : y^2=x^2) (hx : x^4=1) :
    2 ∣ Nat.card {z : G // ∃ j : G, j*x^2=x^2*j ∧ j*y*j⁻¹=z} := by
  let Y := {z : G // ∃ j : G, j*x^2=x^2*j ∧ j*y*j⁻¹=z}
  have hxx : (x^2)^2=1 := by rw [← pow_mul]; exact hx
  have hx' : (x^2)⁻¹=x^2 := by rw [pow_two] at hxx; exact (eq_inv_of_mul_eq_one_left hxx).symm
  obtain ⟨j,hj⟩ := isConj_iff.mp hy
  have hj' : j*x^2=x^2*j := by
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj j (x^2)=x^2
    rw [← hxy,map_pow,MulAut.conj_apply,hj,inv_pow,hxy,hx']
  have hiv (z : Y) : ∃ t : G, t*x^2=x^2*t ∧ t*y*t⁻¹=z.val⁻¹ := by
    obtain ⟨z,g,hg,rfl⟩ := z
    refine ⟨g*j,by rw [mul_assoc,hj',← mul_assoc,hg,mul_assoc],?_⟩
    change g*j*y*(g*j)⁻¹=(g*y*g⁻¹)⁻¹
    calc
      _ = g*(j*y*j⁻¹)*g⁻¹ := by group
      _ = _ := by rw [hj]; group
  let f : Y → Y := fun z => ⟨z.val⁻¹,hiv z⟩
  refine involution_even f (fun z => Subtype.ext (inv_inv z.val)) ?_
  intro z hz
  have he : z.val⁻¹=z.val := congrArg Subtype.val hz
  obtain ⟨z,g,_,h⟩ := z
  change z⁻¹=z at he
  apply hy2
  apply (MulAut.conj g).injective
  rw [map_pow,MulAut.conj_apply,h,pow_two,map_one]
  simpa only [he] using inv_mul_cancel z

lemma root_not_real {x y : G} (hx : x^4=1) (hx2 : x^2≠1)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hy : y ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) (hxy : y^2=x^2) :
    ¬ IsConj y y⁻¹ := by
  intro hh
  obtain ⟨n,hn⟩ := real_even_orbit hh (by rwa [hxy]) hxy hx
  have hle : Subgroup.centralizer {x} ≤
      (Subgroup.centralizer {x^2} ⊓ Subgroup.centralizer {y} : Subgroup G) := by
    intro j hj
    refine ⟨?_,Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hy j hj)⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [Subgroup.mem_centralizer_singleton_iff] at hj
    exact (show Commute j x from hj).pow_right 2
  obtain ⟨r,hr⟩ := Subgroup.card_dvd_of_le hle
  have hav := centralizer_orbit (x^2) y
  rw [hn,hr,← fibre_length x] at hav
  have h : Nat.card {z : G // IsConj z x ∧ z^2=x^2} = 2*n*r := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=Subgroup.centralizer {x}))
    rw [← hav]; ring
  rw [Nat.odd_iff,h] at hk
  rw [mul_assoc] at hk
  omega

lemma odd_fixed_roots {x : G}
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) :
    Odd (Nat.card {z : G // (IsConj z x ∧ z^2=x^2) ∧
      z ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G)}) := by
  have h := fixed_subset _ hp (fun z => IsConj z x ∧ z^2=x^2) (by
    intro j z hz
    refine ⟨(isConj_iff.mpr ⟨j.val,rfl⟩).symm.trans hz.1,?_⟩
    change (MulAut.conj j.val z)^2 = _
    rw [← map_pow,hz.2]
    have hj : Commute j.val x := Subgroup.mem_centralizer_singleton_iff.mp j.property
    exact mul_inv_eq_iff_eq_mul.mpr (hj.pow_right 2))
  rw [Nat.odd_iff]
  exact Eq.trans h.symm (Nat.odd_iff.mp hk)

lemma unique_central_involution {x : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) {v : G}
    (hv : v ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
    (hv2 : v^2=1) (hv1 : v≠1) : v=x^2 := by
  by_contra hxv
  let Z := Subgroup.centralizer (Subgroup.centralizer {x}:Set G)
  let Y := {z : G // (IsConj z x ∧ z^2=x^2) ∧ z ∈ Z}
  have ht : (x^2)⁻¹=x^2 := (eq_inv_of_mul_eq_one_left (by
    rw [← pow_two,← pow_mul]; exact hx)).symm
  have hc' (z : Y) : Commute z.val v :=
    Subgroup.mem_centralizer_iff.mp hv _ (Z_le x z.property.2)
  have hs (z : Y) : (z.val*v)^2=x^2 := by rw [(hc' z).mul_pow,z.property.1.2,hv2,mul_one]
  let τ := fun z : Y => if IsConj (z.val*v) x then z.val*v else (z.val*v)⁻¹
  have hτ (z : Y) : (IsConj (τ z) x ∧ τ z^2=x^2) ∧ τ z ∈ Z := by
    have hm := Z.mul_mem z.property.2 hv
    have hn := root_not_real hx hx2 hk hm (hs z)
    unfold τ
    split_ifs with h
    · exact ⟨⟨h,hs z⟩,hm⟩
    · have hr := (nonreal_support hc hnc hn).resolve_left h
      have hi : IsConj (z.val*v)⁻¹ x := by
        obtain ⟨j,hj⟩ := isConj_iff.mp hr.symm
        exact (isConj_iff.mpr ⟨j,by rw [← hj]; group⟩).symm
      exact ⟨⟨hi,by rw [inv_pow,hs z,ht]⟩, Z.inv_mem hm⟩
  let f : Y → Y := fun z => ⟨τ z,hτ z⟩
  have hff (z : Y) : f (f z)=z := by
    apply Subtype.ext
    change (if IsConj (τ z*v) x then τ z*v else (τ z*v)⁻¹)=z.val
    unfold τ
    by_cases h : IsConj (z.val*v) x
    · have e : z.val*v*v=z.val := by rw [mul_assoc,← pow_two,hv2,mul_one]
      simp only [if_pos h,e,if_pos z.property.1.1]
    have e : (z.val*v)⁻¹*v=z.val⁻¹ := by rw [(hc' z).eq,_root_.mul_inv_rev,inv_mul_cancel_right]
    have hn : ¬ IsConj z.val⁻¹ x := by
      intro h'
      have hi : IsConj z.val⁻¹ x⁻¹ := by
        obtain ⟨j,hj⟩ := isConj_iff.mp z.property.1.1.symm
        exact (isConj_iff.mpr ⟨j,by rw [← hj]; group⟩).symm
      exact hnc (h'.symm.trans hi)
    simp only [if_neg h,e,if_neg hn,inv_inv]
  have hne (z : Y) : f z≠z := by
    intro e
    have h : τ z=z.val := congrArg Subtype.val e
    unfold τ at h
    split_ifs at h
    · exact hv1 (mul_left_cancel (h.trans (mul_one _).symm))
    · apply hxv
      have e' : z.val*v=z.val⁻¹ := by simpa using congrArg Inv.inv h
      have e'' : v=(z.val^2)⁻¹ := by
        calc
          _ = z.val⁻¹*(z.val*v) := (inv_mul_cancel_left _ _).symm
          _ = _ := by rw [e']; group
      rw [e'',z.property.1.2,ht]
  have he : 2 ∣ Nat.card Y := involution_even f hff hne
  have ho : Odd (Nat.card Y) := odd_fixed_roots hk hp
  rw [Nat.odd_iff] at ho
  omega

lemma only_fixed {x : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) {y : G} (hy : IsConj y x)
    (hz : y ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G)) : y=x := by
  let Z := Subgroup.centralizer (Subgroup.centralizer {x}:Set G)
  have hy4 : y^4=1 := by simpa [hx] using hy.pow 4
  have hy2 : y^2 ≠ 1 := by
    intro h
    apply hx2
    simpa [h] using (hy.symm.pow 2)
  have hy' := unique_central_involution hc hx hx2 hnc hk hp (Z.pow_mem hz 2)
    (by rw [← pow_mul];exact hy4) hy2
  by_contra hn
  have hcomm : Commute y x⁻¹ := (show Commute y x from
    Subgroup.mem_centralizer_singleton_iff.mp (Z_le x hz)).inv_right
  have hm : (y*x⁻¹)^2=1 := by rw [hcomm.mul_pow,hy',inv_pow,mul_inv_cancel]
  have he := unique_central_involution hc hx hx2 hnc hk hp (Z.mul_mem hz (Z.inv_mem (mem_Z x))) hm
    (fun h => hn (mul_inv_eq_one.mp h))
  have hh : y=x⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul] at he
    apply mul_right_cancel (b:=x)
    rw [inv_mul_cancel,he,← pow_succ,← pow_succ,hx]
  rw [hh] at hy
  exact hnc hy.symm

lemma odd_class {x : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) :
    Odd (Nat.card {y : G // IsConj y x}) := by
  have he : {z : G | IsConj z x ∧ z ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G)}
      = {x} := by
    ext z
    rw [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    exact ⟨fun h => only_fixed hc hx hx2 hnc hk hp h.1 h.2,
      by rintro rfl;exact ⟨IsConj.refl _,mem_Z _⟩⟩
  have h := fixed_subset _ hp (fun z => IsConj z x)
    (fun j _ hz => (isConj_iff.mpr ⟨j.val,rfl⟩).symm.trans hz)
  have ht : Nat.card {z : G // IsConj z x ∧ z ∈
      Subgroup.centralizer (Subgroup.centralizer {x}:Set G)} = 1 := by
    change Nat.card (↑{z : G | IsConj z x ∧ z ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G)})=1
    rw [he]
    simp
  rw [ht] at h
  exact Nat.odd_iff.mpr h

/- In a short orbit, y² commutes with x by reversing the two centralizers.
If x moved y, this would put y² in the center of P. Hence x commutes
with y. To determine the sign, compare the two ways to move the pair,
using one element of each centralizer. -/

lemma all_orbit_two {x y : G}
    (h : Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 4)
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) {j : G} (hj : j*x=x*j)
    (hj' : j*y ≠ y*j) :
    ∀ u : G, u*x=x*u → u*y*u⁻¹ = y ∨ u*y*u⁻¹ = j*y*j⁻¹ := by
  let U := {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z}
  let R := (Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} : Subgroup G)
  have hdiv : Nat.card U ∣ Nat.card (Subgroup.centralizer {x}) :=
    ⟨Nat.card R,(centralizer_orbit x y).symm⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
  rw [hk] at hdiv
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hu : Nat.card U ≤ 2 := by
    change Nat.card U < 4 at h
    rw [hl] at h ⊢
    have hl' := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^l < 2^2 from h)
    interval_cases l <;> decide
  intro u hu'
  let a : U := ⟨y,1,by simp,by simp⟩
  let b : U := ⟨j*y*j⁻¹,j,hj,rfl⟩
  let c : U := ⟨u*y*u⁻¹,u,hu',rfl⟩
  by_contra! hn
  have hba : b ≠ a := fun hh => hj' (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hh))
  have hca : c ≠ a := fun hh => hn.1 (congrArg Subtype.val hh)
  have hcb : c ≠ b := fun hh => hn.2 (congrArg Subtype.val hh)
  let _ := Fintype.ofFinite U
  have ht := Finset.card_le_univ ({c,b,a} : Finset U)
  simp [hba,hca,hcb,← Nat.card_eq_fintype_card] at ht
  omega

omit [Fintype G] in
lemma equal_square_real {x y : G} (hx : x^4=1) (he : y^2=x^2) : IsConj (y*x) (y*x)⁻¹ := by
  have hf : x^2*y^2=1 := by rw [he,← pow_add];exact hx
  have hi : x⁻¹*y⁻¹=x*y := by
    calc
      _ = x⁻¹*(x^2*y^2)*y⁻¹ := by rw [hf];group
      _ = _ := by group
  refine isConj_iff.mpr ⟨x,?_⟩
  rw [_root_.mul_inv_rev,hi]
  group

lemma short_symmetric {x y : G}
    (hy : IsConj y x) (h : Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 4) :
    Nat.card {z : G // ∃ j : G, j*y=y*j ∧ j*x*j⁻¹=z} < 4 := by
  have he := centralizer_orbit y x
  rw [inf_comm,same_center_card hy,← centralizer_orbit x y] at he
  rwa [Nat.eq_of_mul_eq_mul_right Nat.card_pos he]

lemma commute_witness {x y : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (hy : IsConj y x) (hn : ¬ IsConj (y*x) (y*x)⁻¹)
    (h : Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 4) :
    x*y=y*x := by
  have hy2 : y^2≠1 := fun he => hx2 (by simpa [he] using hy.symm.pow 2)
  have hy4 : y^4=1 := by simpa [hx] using hy.pow 4
  have hp' : IsPGroup 2 (Subgroup.centralizer {y}) := by
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
    exact IsPGroup.of_card ((same_center_card hy).trans hk)
  have he := orbit_two (short_symmetric hy h) hp'
  by_contra hxy
  have hz : y^2 ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro j hj
    have hh := all_orbit_two h hp (j:=x) rfl hxy j (Subgroup.mem_centralizer_singleton_iff.mp hj)
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj j (y^2)=y^2
    rw [map_pow,MulAut.conj_apply]
    rcases hh with h1|h1
    · rw [h1]
    rw [h1]
    change (MulAut.conj x y)^2=_
    rw [← map_pow]
    exact mul_inv_eq_iff_eq_mul.mpr he.symm
  exact hn (equal_square_real hx (unique_central_involution hc hx hx2 hnc hk hp hz
    (by rw [← pow_mul]; exact hy4) hy2))

lemma two_conjugates {x y : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (hy : IsConj y x) (hne : y≠x) (hxy : x*y=y*x)
    (h : Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 4) :
    ∃ j : G, j*x=x*j ∧ j*y≠y*j ∧
      (j*y*j⁻¹*y=x ∨ j*y*j⁻¹*y=x⁻¹) := by
  have hn : ¬ y ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G) :=
    fun hh => hne (only_fixed hc hx hx2 hnc hk hp hy hh)
  rw [Subgroup.mem_centralizer_iff] at hn
  push Not at hn
  obtain ⟨j,hj,hj'⟩ := hn
  have hjx := Subgroup.mem_centralizer_singleton_iff.mp hj
  refine ⟨j,hjx,hj',?_⟩
  let z := j*y*j⁻¹
  have hzy : z≠y := fun he => hj' (mul_inv_eq_iff_eq_mul.mp he)
  have hswap (u : G) (hu : u*x=x*u) :
      (MulAut.conj u y=y ∧ MulAut.conj u z=z) ∨
      (MulAut.conj u y=z ∧ MulAut.conj u z=y) := by
    have h₁ : MulAut.conj u y=y ∨ MulAut.conj u y=z := all_orbit_two h hp hjx hj' u hu
    have h₂ : MulAut.conj u z=y ∨ MulAut.conj u z=z := by
      change u*(j*y*j⁻¹)*u⁻¹=y ∨ u*(j*y*j⁻¹)*u⁻¹=z
      rw [show u*(j*y*j⁻¹)*u⁻¹=u*j*y*(u*j)⁻¹ by group]
      exact all_orbit_two h hp hjx hj' (u*j) (by rw [mul_assoc,hjx,← mul_assoc,hu,mul_assoc])
    have h₃ : MulAut.conj u z ≠ MulAut.conj u y := (MulAut.conj u).injective.ne hzy
    rcases h₁ with e|e <;> rcases h₂ with f|f
    · exact False.elim (h₃ (f.trans e.symm))
    · exact Or.inl ⟨e,f⟩
    · exact Or.inr ⟨e,f⟩
    · exact False.elim (h₃ (f.trans e.symm))
  have hcomm : Commute y z := by
    have hu := hswap y hxy.symm
    have hh : MulAut.conj y y=y := by simp
    exact mul_inv_eq_iff_eq_mul.mp
      ((hu.resolve_right (fun he => hzy (he.1.symm.trans hh))).2)
  let Z := Subgroup.centralizer (Subgroup.centralizer {x}:Set G)
  have hmem : z*y ∈ Z := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro u hu
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj u (z*y) = _
    rw [map_mul]
    rcases hswap u (Subgroup.mem_centralizer_singleton_iff.mp hu) with e|e
    · rw [e.1,e.2]
    · rw [e.1,e.2,hcomm.eq]
  have hz' : IsConj z x := (isConj_iff.mpr ⟨j,rfl⟩).symm.trans hy
  have hy4 : y^4=1 := by simpa [hx] using hy.pow 4
  have hz4 : z^4=1 := by simpa [hx] using hz'.pow 4
  have hw : (z*y)^2≠1 := by
    intro hh
    have he' : z^2=y^2 := by
      rw [hcomm.symm.mul_pow] at hh
      exact (eq_inv_of_mul_eq_one_left hh).trans
        (eq_inv_of_mul_eq_one_left (by rw [← pow_two,← pow_mul];exact hy4)).symm
    have hzy2 : y^2 ∈ Z := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro u hu
      apply mul_inv_eq_iff_eq_mul.mp
      change MulAut.conj u (y^2) = _
      rw [map_pow]
      rcases hswap u (Subgroup.mem_centralizer_singleton_iff.mp hu) with e|e
      · rw [e.1]
      · rw [e.1,he']
    have hys := unique_central_involution hc hx hx2 hnc hk hp hzy2
      (by rw [← pow_mul];exact hy4) (fun h => hx2 (by simpa [h] using hy.symm.pow 2))
    have hw' := unique_central_involution hc hx hx2 hnc hk hp hmem hh
    by_cases h1 : z*y=1
    · have heq := eq_inv_of_mul_eq_one_left h1
      have hn : IsConj y y⁻¹ := by rw [← heq]; exact isConj_iff.mpr ⟨j,rfl⟩
      exact hnc (real_of_conj hy.symm hn)
    have heq := hw' h1
    rw [← hys,pow_two] at heq
    exact hzy (mul_right_cancel heq)
  have hs := unique_central_involution hc hx hx2 hnc hk hp (Z.pow_mem hmem 2)
    (by rw [← pow_mul]; change (z*y)^4=1;rw [hcomm.symm.mul_pow,hz4,hy4,one_mul]) hw
  rcases nonreal_support hc hnc (root_not_real hx hx2 hk hmem hs) with hr|hr
  · exact Or.inl (only_fixed hc hx hx2 hnc hk hp hr hmem)
  have hinv : IsConj (z*y)⁻¹ x := by simpa using inv_pair hr
  have hroot := only_fixed hc hx hx2 hnc hk hp hinv (Z.inv_mem hmem)
  exact Or.inr (by simpa using congrArg Inv.inv hroot)

omit [Fintype G] in
lemma no_positive {x y j k : G} (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹)
    (hy : IsConj y x) (hxy : x*y=y*x) (hj : j*x=x*j) (hk : k*y=y*k)
    (hj' : j*y*j⁻¹*y=x) (hk' : k*x*k⁻¹*x=y ∨ k*x*k⁻¹*x=y⁻¹) : False := by
  let J := MulAut.conj j
  let K := MulAut.conj k
  have hJ : J x=x := mul_inv_eq_iff_eq_mul.mpr hj
  have hK : K y=y := mul_inv_eq_iff_eq_mul.mpr hk
  have hJy : J y=x*y⁻¹ := eq_mul_inv_of_mul_eq hj'
  have hXY : Commute x y := hxy
  have hJ' (z : G) : IsConj z (J z) := isConj_iff.mpr ⟨j,rfl⟩
  have hK' (z : G) : IsConj z (K z) := isConj_iff.mpr ⟨k,rfl⟩
  apply hnc
  rcases hk' with e|e
  · have hKx : K x=y*x⁻¹ := eq_mul_inv_of_mul_eq e
    have hh : K x=(J y)⁻¹ := by rw [hKx,hJy,_root_.mul_inv_rev,inv_inv]
    exact (hK' x).trans (hh.symm ▸ inv_pair ((hJ' y).symm.trans hy))
  have hKx : K x=y⁻¹*x⁻¹ := eq_mul_inv_of_mul_eq e
  have e₁ : J (K (J y))=y^2*x := by
    rw [hJy,map_mul,hKx,map_inv,hK,map_mul,map_mul,map_inv,hJy,map_inv,hJ,
      _root_.mul_inv_rev,inv_inv]
    calc
      _ = y*(x⁻¹)^2*y*x⁻¹ := by group
      _ = y^2*(x⁻¹)^3 := by rw [mul_assoc y,
        (hXY.inv_left.pow_left 2).eq,pow_two y];group
      _ = _ := by
        congr 1
        apply mul_left_cancel (a:=x^3)
        rw [← pow_succ,hx]; group
  have e₂ : K (J (K (J y)))=y*x⁻¹ := by rw [e₁,map_mul,map_pow,hK,hKx];group
  have he := (hJ' y).trans ((hK' _).trans ((hJ' _).trans (hK' _)))
  rw [e₂,show y*x⁻¹=(J y)⁻¹ by rw [hJy,_root_.mul_inv_rev,inv_inv]] at he
  exact hy.symm.trans (he.trans (inv_pair ((hJ' y).symm.trans hy)))

lemma swap_forced {x y : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (hy : IsConj y x) (hn : ¬ IsConj (y*x) (y*x)⁻¹)
    (h : Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 4) :
    x*y=y*x ∧ ∃ j : G, j*x=x*j ∧ j*y≠y*j ∧ j*y*j⁻¹*y=x⁻¹ := by
  have hxy := commute_witness hc hx hx2 hnc hk hp hy hn h
  have hy4 : y^4=1 := by simpa [hx] using hy.pow 4
  have hy2 : y^2≠1 := fun he => hx2 (by simpa [he] using hy.symm.pow 2)
  have hny : ¬ IsConj y y⁻¹ := fun he => hnc (real_of_conj hy.symm he)
  have hne : y≠x := fun he => hn (equal_square_real hx (by rw [he]))
  have hp' : IsPGroup 2 (Subgroup.centralizer {y}) := by
    obtain ⟨k,hk'⟩ := IsPGroup.iff_card.mp hp
    exact IsPGroup.of_card ((same_center_card hy).trans hk')
  have hk' : Odd (Nat.card {z : G // IsConj z y ∧ z^2=y^2}) := by
    have hh := fibre_length y
    rw [same_center_card hy,same_center_card (hy.pow 2),← fibre_length x] at hh
    rwa [Nat.eq_of_mul_eq_mul_right Nat.card_pos hh]
  obtain ⟨j,hj,hj',hj''⟩ := two_conjugates hc hx hx2 hnc hk hp hy hne hxy h
  obtain ⟨k,hk₁,_,hk₂⟩ := two_conjugates hc hy4 hy2 hny hk' hp' hy.symm hne.symm
    hxy.symm (short_symmetric hy h)
  exact ⟨hxy,j,hj,hj',hj''.resolve_left (fun he => no_positive hx hnc hy hxy hj hk₁ he hk₂)⟩

/- A square cannot be non-real. If the square of a mover were central
in P, some successive square would be a central root of x², or else
multiplying the mover by y would give a square in an exceptional class. -/

lemma no_nonreal_square {x : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹) (j : G) : IsConj (j^2) (j^2)⁻¹ := by
  by_cases h : IsConj j j⁻¹
  · simpa only [inv_pow] using h.pow 2
  have he := fourth_exception hc hx hnc j h
  have h' : j^2=(j^2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_two,← pow_mul];exact he)
  exact (congrArg (IsConj (j^2)) h').mp (IsConj.refl _)

lemma swap_square {x y : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (hyx : x*y=y*x) {j : G} (hj : j*x=x*j) (he : j*y*j⁻¹*y=x⁻¹) :
    j^2 ∉ Subgroup.centralizer (Subgroup.centralizer {x}:Set G) := by
  intro hz
  have hr := no_nonreal_square hc hx hnc
  obtain ⟨k,hk'⟩ := IsPGroup.iff_card.mp hp
  have hjp : j^(2^k)=1 := by
    have h := pow_card_eq_one' (x:=(⟨j,Subgroup.mem_centralizer_singleton_iff.mpr hj⟩ :
        Subgroup.centralizer {x}))
    rw [hk'] at h
    exact congrArg Subtype.val h
  let Z := Subgroup.centralizer (Subgroup.centralizer {x}:Set G)
  have co (n : ℕ) (hn : (j^2)^(2^n)=1) : (j^2)^2=1 := by
    induction n with
    | zero => simp at hn;rw [hn,one_pow]
    | succ n ih =>
      by_cases h : (j^2)^(2^n)=1
      · exact ih h
      rw [pow_succ 2 n,pow_mul] at hn
      have heq := unique_central_involution hc hx hx2 hnc hk hp (Z.pow_mem hz (2^n)) hn h
      cases n with
      | zero => simpa using hn
      | succ n =>
        exfalso
        rw [pow_succ 2 n,pow_mul] at heq
        exact root_not_real hx hx2 hk (Z.pow_mem hz (2^n)) heq
          (by rw [← pow_mul,Nat.mul_comm,pow_mul];exact hr _)
  have h4 := co k (by rw [← pow_mul,Nat.mul_comm,pow_mul,hjp,one_pow])
  have h := hr (j*y)
  have hcomm : y*j^2=j^2*y := Subgroup.mem_centralizer_iff.mp hz y
    (Subgroup.mem_centralizer_singleton_iff.mpr hyx.symm)
  have he' : (j*y)^2 = x⁻¹*j^2 := by
    calc
      _ = j*y*j⁻¹*(j^2*y) := by rw [pow_two (j*y)];group
      _ = _ := by rw [← hcomm,← mul_assoc,he]
  rw [he'] at h
  by_cases hu : j^2=1
  · simp only [hu,mul_one,inv_inv] at h
    exact hnc h.symm
  rw [unique_central_involution hc hx hx2 hnc hk hp hz h4 hu,
    pow_two,inv_mul_cancel_left] at h
  exact hnc h

lemma difference_trim
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    {x : G} (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (n : ℕ) :
    (2:ℤ)^n ∣ difference x x - ∑ y : G,
      if Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 2^n then
        if IsConj y x then orientation x (y*x) else 0
      else 0 := by
  let P := Subgroup.centralizer {x}
  let f := fun y : G => if IsConj y x then orientation x (y*x) else 0
  let act : MulAction P G := {
    smul := fun j y => j.val*y*j.val⁻¹
    one_smul := fun y => by change (1:G)*y*1⁻¹=y; simp
    mul_smul := fun j k y => by
      change j.val*k.val*y*(j.val*k.val)⁻¹=j.val*(k.val*y*k.val⁻¹)*j.val⁻¹
      group }
  let _ : SMul P G := act.toSMul
  have hf (j : P) (y : G) : f (j • y) = f y := by
    change f (j.val*y*j.val⁻¹) = _
    have hy : IsConj y (j.val*y*j.val⁻¹) := isConj_iff.mpr ⟨j.val,rfl⟩
    have he : IsConj (j.val*y*j.val⁻¹) x ↔ IsConj y x := ⟨hy.trans,hy.symm.trans⟩
    have hj : j.val*x=x*j.val := Subgroup.mem_centralizer_singleton_iff.mp j.property
    have hx : j.val*y*j.val⁻¹*x=j.val*(y*x)*j.val⁻¹ := by
      have hci : j.val⁻¹*x=x*j.val⁻¹ := (show Commute j.val x from hj).inv_left
      rw [mul_assoc, hci]
      group
    simp only [f,he,hx,orientation_conj orientation orientation_rule]
  have hsum : ∑ y : G, f y = difference x x := by
    unfold f
    rw [← Finset.sum_filter,difference_rule]
    apply Finset.sum_subtype
    intro y
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have he (y : G) : MulAction.orbit P y =
      {z : G | ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} := by
    ext z
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨j,hj⟩ => ⟨j.val,Subgroup.mem_centralizer_singleton_iff.mp j.property,hj⟩,
      fun ⟨j,hj,h⟩ => ⟨⟨j,Subgroup.mem_centralizer_singleton_iff.mpr hj⟩,h⟩⟩
  have hm := @orbit_trim P G _ _ act hp f hf n
  rw [hsum] at hm
  simp only [he] at hm
  exact hm

lemma short_witness
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    {x : G} (hnc : ¬ IsConj x x⁻¹) (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (n : ℕ) (hnd : ¬ (2:ℤ)^n ∣ difference x x) :
    ∃ y : G, IsConj y x ∧ ¬ IsConj (y*x) (y*x)⁻¹ ∧
      Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 2^n := by
  by_contra h
  have hh := difference_trim orientation orientation_rule difference difference_rule hp n
  apply hnd
  suffices he : (∑ y : G,
      if Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 2^n then
        if IsConj y x then orientation x (y*x) else 0
      else 0) = 0 by rwa [he,sub_zero] at hh
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with hy ha
  · have hr : IsConj (y*x) (y*x)⁻¹ := Classical.byContradiction fun hh => h ⟨y,ha,hh,hy⟩
    exact zero_orientation orientation orientation_rule (fun hh => hnc (real_of_conj hh.symm hr))
      (fun hh => hnc (by simpa using (real_of_conj hh.symm hr).symm))
  all_goals rfl

lemma short_triple {x y : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) :
    (IsConj y x ∧ x*y=y*x ∧
      (∃ t : G, t*x=x*t ∧ t*y≠y*t) ∧
      (∀ t : G, t*x=x*t → t*y≠y*t →
        t*y*t⁻¹*y=x⁻¹ ∧ t^2 ∉ Subgroup.centralizer (Subgroup.centralizer {x}:Set G))) ↔
    (Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 4 ∧
      IsConj y x ∧ ¬ IsConj (y*x) (y*x)⁻¹) := by
  constructor
  · rintro ⟨hy,hxy,⟨j,hj,hj'⟩,hs⟩
    have hjs := (hs j hj hj').1
    have he : j*y*j⁻¹=(y*x)⁻¹ := by rw [_root_.mul_inv_rev];exact eq_mul_inv_of_mul_eq hjs
    have hnv : IsConj (y*x)⁻¹ x := (isConj_iff.mpr ⟨j,he⟩).symm.trans hy
    refine ⟨?_,hy,fun hh => hnc (real_of_conj hnv.symm (by simpa using hh.symm))⟩
    let U := {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z}
    have hu (z : U) : z.val ∈ ({y,(y*x)⁻¹} : Set G) := by
      obtain ⟨z,u,hux,rfl⟩ := z
      by_cases huy : u*y=y*u
      · exact Or.inl (mul_inv_eq_iff_eq_mul.mpr huy)
      rw [Set.mem_insert_iff,Set.mem_singleton_iff]
      exact Or.inr (by rw [_root_.mul_inv_rev];exact eq_mul_inv_of_mul_eq (hs u hux huy).1)
    have hle : Nat.card U ≤ Nat.card (↑({y,(y*x)⁻¹}:Set G)) :=
      Nat.card_le_card_of_injective (fun z : U => (⟨z.val,hu z⟩ : ↑({y,(y*x)⁻¹}:Set G)))
        (fun a b e => Subtype.ext (show a.val = b.val from congrArg
          (fun z : ↑({y,(y*x)⁻¹}:Set G) => z.val) e))
    have hne : y≠(y*x)⁻¹ := fun h => hj' (mul_inv_eq_iff_eq_mul.mp (he.trans h.symm))
    rw [Nat.card_coe_set_eq,Set.ncard_pair hne] at hle
    exact lt_of_le_of_lt hle (by decide)
  · rintro ⟨ho,hy,hn⟩
    obtain ⟨hxy,j,hj,hj',he⟩ := swap_forced hc hx hx2 hnc hk hp hy hn ho
    refine ⟨hy,hxy,⟨j,hj,hj'⟩,?_⟩
    intro t ht ht'
    have hh := (all_orbit_two ho hp hj hj' t ht).resolve_left
      (fun h => ht' (mul_inv_eq_iff_eq_mul.mp h))
    have he' : t*y*t⁻¹*y=x⁻¹ := by rw [hh,he]
    exact ⟨he',swap_square hc hx hx2 hnc hk hp hxy ht he'⟩

lemma tally
    (orientation : G → G → ℤ) (orientation_rule : ∀ x y, orientation x y =
      (if IsConj y x then 1 else 0) - (if IsConj y x⁻¹ then 1 else 0))
    (difference : G → G → ℤ) (difference_rule : ∀ x g, difference x g =
      ∑ y : {y : G // IsConj y x}, orientation x (y.val*g))
    {x : G} (hc : (nonRealClasses G).ncard=2)
    (hx : x^4=1) (hx2 : x^2≠1) (hnc : ¬ IsConj x x⁻¹)
    (hk : Odd (Nat.card {z : G // IsConj z x ∧ z^2=x^2}))
    (hp : IsPGroup 2 (Subgroup.centralizer {x})) :
    (4:ℤ) ∣ difference x x + Nat.card {y : G // IsConj y x ∧ x*y=y*x ∧
      (∃ t : G, t*x=x*t ∧ t*y≠y*t) ∧
      (∀ t : G, t*x=x*t → t*y≠y*t →
        t*y*t⁻¹*y=x⁻¹ ∧ t^2 ∉ Subgroup.centralizer (Subgroup.centralizer {x}:Set G))} := by
  let p := fun y : G => IsConj y x ∧ x*y=y*x ∧
      (∃ t : G, t*x=x*t ∧ t*y≠y*t) ∧
      (∀ t : G, t*x=x*t → t*y≠y*t →
        t*y*t⁻¹*y=x⁻¹ ∧ t^2 ∉ Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
  have he (y : G) :
      (if Nat.card {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z} < 2^2 then
        if IsConj y x then orientation x (y*x) else 0
      else 0) = -(if p y then 1 else 0) := by
    have hiff : p y ↔ _ := short_triple (y:=y) hc hx hx2 hnc hk hp
    by_cases hf : p y
    · obtain ⟨ho,hy,hn⟩ := hiff.mp hf
      obtain ⟨_,j,_,_,hh⟩ := swap_forced hc hx hx2 hnc hk hp hy hn ho
      have he : j*y*j⁻¹=(y*x)⁻¹ := by rw [_root_.mul_inv_rev];exact eq_mul_inv_of_mul_eq hh
      have ha : IsConj (y*x) x⁻¹ := by
        simpa using inv_pair ((isConj_iff.mpr ⟨j,he⟩).symm.trans hy)
      have hb : ¬ IsConj (y*x) x := fun h => hnc (h.symm.trans ha)
      rw [if_pos hf,if_pos (show _ < 2^2 from ho),if_pos hy,orientation_rule,if_neg hb,if_pos ha]
      ring
    rw [if_neg hf,neg_zero]
    split_ifs with ho hy
    · have hr : IsConj (y*x) (y*x)⁻¹ := Classical.byContradiction
        (fun h => hf (hiff.mpr ⟨ho,hy,h⟩))
      exact zero_orientation orientation orientation_rule (fun h => hnc (real_of_conj h.symm hr))
        (fun h => hnc (by simpa using (real_of_conj h.symm hr).symm))
    all_goals rfl
  have h := difference_trim orientation orientation_rule difference difference_rule hp 2
  rw [Finset.sum_congr rfl (fun y _ => he y), Finset.sum_neg_distrib,Finset.sum_boole,
    sub_neg_eq_add] at h
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact h

/- Size bound without a split-extension assumption. The powers of x and y
give 16 elements in the common centralizer. A mover has square in this
centralizer and fails to commute with another of its elements. This gives
three disjoint translates of the 16 products, so P has at least 96 elements.
Since its order is a power of four, it has at least 256. -/

omit [Fintype G] in
lemma independent_powers {x y j : G}
    (hx : orderOf x=4) (hy : IsConj y x) (hxy : x*y=y*x) (hj : j*x=x*j)
    (hs : j*y*j⁻¹*y=x⁻¹) :
    Function.Injective (fun p : Fin 4 × Fin 4 => x^(p.1.val)*y^(p.2.val)) := by
  have h4 : x^4=1 := by rw [← hx,pow_orderOf_eq_one]
  have h4y : y^4=1 := by simpa [h4] using hy.pow 4
  let T := MulAut.conj j
  let v := y*(T y)⁻¹
  have hty : T y=x⁻¹*y⁻¹ := eq_mul_inv_of_mul_eq hs
  have htx : T x=x := mul_inv_eq_iff_eq_mul.mpr hj
  have hcomm : Commute x y := hxy
  have he : v=y^2*x := by unfold v;rw [hty,_root_.mul_inv_rev,inv_inv,inv_inv,pow_two,mul_assoc]
  have hv2 : v^2=x^2 := by rw [he,(hcomm.symm.pow_left 2).mul_pow,← pow_mul,
    show (2:ℕ)*2=4 by decide,h4y,one_mul]
  have hve : orderOf v=4 := by
    have hv4 : v^4=1 := by
      rw [show 4=2*2 by decide,pow_mul,hv2,← pow_mul]; exact h4
    have hvn : v^2≠1 := by
      rw [hv2]
      intro h
      have ht := orderOf_dvd_of_pow_eq_one h
      rw [hx] at ht
      norm_num at ht
    have hd : orderOf v ∣ 2^2 := orderOf_dvd_of_pow_eq_one hv4
    obtain ⟨i,hi,he'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    interval_cases i
    · exact False.elim (hvn (orderOf_dvd_iff_pow_eq_one.mp (by rw [he']; decide)))
    · exact False.elim (hvn (orderOf_dvd_iff_pow_eq_one.mp (by rw [he']; decide)))
    · exact he'
  have hid (a b : ℕ) : (T (x^a*y^b))⁻¹ * (x^a*y^b) = v^b := by
    have hh : Commute y (T y)⁻¹ := by
      rw [hty,_root_.mul_inv_rev,inv_inv,inv_inv]
      exact (Commute.refl y).mul_right hcomm.symm
    rw [map_mul,map_pow,map_pow,htx, _root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    change _ = (y*(T y)⁻¹)^b
    rw [hh.eq,hh.symm.mul_pow,inv_pow]
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change x^a.val*y^b.val=x^c.val*y^d.val at h
  have hb : b=d := by
    have ha := hid a.val b.val
    rw [h,hid] at ha
    rw [pow_inj_mod,hve,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt d.isLt] at ha
    exact Fin.ext ha.symm
  subst d
  have ha := mul_right_cancel h
  rw [pow_inj_mod,hx,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt c.isLt] at ha
  rw [Fin.ext ha]

omit [Fintype G] in
lemma triple_injection {I : Type} {a b : G} (hab : a*b ≠ b*a)
    (f : I → G) (hf : Function.Injective f)
    (hfa : ∀ i, Commute a (f i)) (hfb : ∀ i, Commute b (f i)) :
    ∃ F : Fin 3 × I → G, Function.Injective F ∧
      ∀ z, F z = f z.2 ∨ F z = a*f z.2 ∨ F z = b*f z.2 := by
  let u : Fin 3 → G := ![1,a,b]
  let F := fun z : Fin 3 × I => u z.1*f z.2
  have ha : ∀ i : Fin 3, ∀ t : I, Commute a (u i*f t) ↔ i ≠ 2 := by
    intro i t
    have h : Commute a (u i*f t) ↔ Commute a (u i) := by
      change a*(u i*f t)=u i*f t*a ↔ a*u i=u i*a
      rw [← mul_assoc,mul_assoc (u i),← (hfa t).eq,← mul_assoc,mul_left_inj]
    rw [h]
    fin_cases i
    · exact iff_of_true (Commute.one_right _) (by decide)
    · exact iff_of_true (Commute.refl _) (by decide)
    · exact iff_of_false hab (by decide)
  have hb : ∀ i : Fin 3, ∀ t : I, Commute b (u i*f t) ↔ i ≠ 1 := by
    intro i t
    have h : Commute b (u i*f t) ↔ Commute b (u i) := by
      change b*(u i*f t)=u i*f t*b ↔ b*u i=u i*b
      rw [← mul_assoc,mul_assoc (u i),← (hfb t).eq,← mul_assoc,mul_left_inj]
    rw [h]
    fin_cases i
    · exact iff_of_true (Commute.one_right _) (by decide)
    · exact iff_of_false (Ne.symm hab) (by decide)
    · exact iff_of_true (Commute.refl _) (by decide)
  refine ⟨F,?_,?_⟩
  · rintro ⟨i,t⟩ ⟨j,v⟩ h
    change u i*f t=u j*f v at h
    have h1 := ha i t
    have h2 := hb i t
    rw [h,ha] at h1
    rw [h,hb] at h2
    have h3 : i=j := by omega
    subst j
    rw [hf (mul_left_cancel h)]
  · rintro ⟨i,t⟩
    change u i*f t=f t ∨ u i*f t=a*f t ∨ u i*f t=b*f t
    fin_cases i
    · exact Or.inl (one_mul _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

lemma big_intersection {x y t : G} (hx : orderOf x=4) (hy : IsConj y x)
    (hxy : x*y=y*x) (ht : t*x=x*t) (hs : t*y*t⁻¹*y=x⁻¹)
    (hsq : t^2 ∉ Subgroup.centralizer (Subgroup.centralizer {x}:Set G))
    (hpair : ∀ j, j*x=x*j → j*y≠y*j → j*y*j⁻¹*y=x⁻¹) :
    48 ≤ Nat.card (Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} : Subgroup G) := by
  let R := (Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} : Subgroup G)
  have hR (u : G) : u ∈ R ↔ Commute u x ∧ Commute u y := by
    rw [Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    rfl
  rw [Subgroup.mem_centralizer_iff] at hsq
  push Not at hsq
  obtain ⟨u,hu,hu'⟩ := hsq
  have htx : Commute t x := ht
  have hux : Commute u x := Subgroup.mem_centralizer_singleton_iff.mp hu
  let T := MulAut.conj t
  have hTy : T y=x⁻¹*y⁻¹ := eq_mul_inv_of_mul_eq hs
  have hTx : T x=x := mul_inv_eq_iff_eq_mul.mpr ht
  have hxy' : Commute x y := hxy
  have ha : t^2 ∈ R := by
    refine (hR _).mpr ⟨htx.pow_left 2,?_⟩
    apply mul_inv_eq_iff_eq_mul.mp
    have e : T (T y)=y := by rw [hTy,map_mul,map_inv,hTx,map_inv,hTy,
      _root_.mul_inv_rev,inv_inv,inv_inv,← hxy,inv_mul_cancel_left]
    calc
      _ = t*(t*y*t⁻¹)*t⁻¹ := by rw [pow_two t];group
      _ = _ := e
  have hb : ∃ b ∈ R, t^2*b ≠ b*t^2 := by
    by_cases h : u*y=y*u
    · exact ⟨u,(hR _).mpr ⟨hux,h⟩,Ne.symm hu'⟩
    refine ⟨t⁻¹*u,(hR _).mpr ⟨htx.inv_left.mul_left hux,?_⟩,?_⟩
    · apply mul_inv_eq_iff_eq_mul.mp
      have h' := mul_right_cancel ((hpair u hux.eq h).trans hs.symm)
      calc
        _ = t⁻¹*(u*y*u⁻¹)*t := by group
        _ = _ := by rw [h'];group
    · intro e
      apply hu'
      calc
        _ = t*(t⁻¹*u*t^2) := by group
        _ = _ := by rw [← e]; group
  obtain ⟨b,hb,hab⟩ := hb
  let f := fun p : Fin 4 × Fin 4 => x^p.1.val*y^p.2.val
  have hf : Function.Injective f := independent_powers hx hy hxy ht hs
  have hcom (r : G) (hr : r ∈ R) (p : Fin 4 × Fin 4) : Commute r (f p) := by
    obtain ⟨a,c⟩ := (hR _).mp hr
    exact (a.pow_right _).mul_right (c.pow_right _)
  have hfR (p : Fin 4 × Fin 4) : f p ∈ R :=
    R.mul_mem (R.pow_mem ((hR _).mpr ⟨Commute.refl _,hxy'⟩) _)
      (R.pow_mem ((hR _).mpr ⟨hxy'.symm,Commute.refl _⟩) _)
  obtain ⟨F,hF,hFr⟩ := triple_injection hab f hf (hcom _ ha) (hcom _ hb)
  have hFR (z : Fin 3 × Fin 4 × Fin 4) : F z ∈ R := by
    rcases hFr z with he|he|he
    · rw [he];exact hfR _
    · rw [he];exact R.mul_mem ha (hfR _)
    · rw [he];exact R.mul_mem hb (hfR _)
  have hcard := Nat.card_le_card_of_injective (fun z => (⟨F z,hFR z⟩ : R))
    (fun _ _ e => hF (congrArg (fun z : R => z.val) e))
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin] at hcard
  exact hcard

lemma large_odd {x : G} (hx : orderOf x=4) {s : ℕ}
    (hs : Nat.card (Subgroup.centralizer {x}) = 4^(s+1))
    (hw : ∃ y : G, IsConj y x ∧ x*y=y*x ∧
      (∃ t : G, t*x=x*t ∧ t*y≠y*t) ∧
      (∀ t : G, t*x=x*t → t*y≠y*t →
        t*y*t⁻¹*y=x⁻¹ ∧ t^2 ∉ Subgroup.centralizer (Subgroup.centralizer {x}:Set G))) : 256 ≤ Nat.card (Subgroup.centralizer {x}) := by
  obtain ⟨y,hy,hxy,⟨j,hj,hj'⟩,hh⟩ := hw
  obtain ⟨he,he'⟩ := hh j hj hj'
  have hR := big_intersection hx hy hxy hj he he' (fun u h k => (hh u h k).1)
  let U := {z : G // ∃ j : G, j*x=x*j ∧ j*y*j⁻¹=z}
  let a : U := ⟨y,1,by simp,by simp⟩
  let b : U := ⟨j*y*j⁻¹,j,hj,rfl⟩
  have hba : b ≠ a := fun e => hj' (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val e))
  have hcard : 2 ≤ Nat.card U := by
    have h := Finset.card_le_univ ({b,a} : Finset U)
    simpa [hba,Nat.card_eq_fintype_card] using h
  have hh' : 2*48 ≤ 4^(s+1) := by
    rw [← hs,← centralizer_orbit x y]
    exact Nat.mul_le_mul hcard hR
  rw [hs]
  have hs' : 3 < s+1 := by
    by_contra! h
    have h₁ : s≤2 := by omega
    interval_cases s <;> norm_num at hh'
  exact Nat.pow_le_pow_right (by decide : 0<4) (show 4 ≤ s+1 from hs')

/- The even fibre. Pair the P-fixed roots by inverting their transporters.
The symmetric incidence relation has even total size, so the diagonal
contains a second root in addition to x. Its transporter normalizes P
and interchanges the two roots. -/

lemma even_exchange {x : G}
    (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (he : Even (Nat.card {g : G // IsConj g x ∧ g^2=x^2})) :
    ∃ u y : G, y≠x ∧ y^2=x^2 ∧ y ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G) ∧
      u*x*u⁻¹=y ∧ u*y*u⁻¹=x ∧
      ∀ j : G, j*x=x*j → (u*j*u⁻¹)*x=x*(u*j*u⁻¹) := by
  let P := Subgroup.centralizer {x}
  let Z := Subgroup.centralizer (P:Set G)
  let Y := {y : G // (IsConj y x ∧ y^2=x^2) ∧ y ∈ Z}
  let _ := Fintype.ofFinite Y
  let a : Y := ⟨x,⟨IsConj.refl _,rfl⟩,mem_Z _⟩
  have hfs := fixed_subset _ hp (fun y => IsConj y x ∧ y^2=x^2) (by
    intro j z hz
    refine ⟨(isConj_iff.mpr ⟨j.val,rfl⟩).symm.trans hz.1,?_⟩
    change (MulAut.conj j.val z)^2 = _
    rw [← map_pow,hz.2]
    have hj : Commute j.val x := Subgroup.mem_centralizer_singleton_iff.mp j.property
    exact mul_inv_eq_iff_eq_mul.mpr (hj.pow_right 2))
  have hzero : (Nat.card Y : ZMod 2)=0 := by
    rw [CharP.cast_eq_zero_iff (ZMod 2) 2,Nat.dvd_iff_mod_eq_zero]
    exact Eq.trans hfs.symm (Nat.even_iff.mp he)
  have hm (y : Y) (u : G) (h : u*x*u⁻¹=y.val) (j : G) (hj : j*x=x*j) :
      (u*j*u⁻¹)*x=x*(u*j*u⁻¹) := by
    have heq : P = Subgroup.centralizer {y.val} := by
      apply Subgroup.eq_of_le_of_card_ge _ (same_center_card y.property.1.1).le
      exact fun z hz => Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_iff.mp y.property.2 z hz)
    apply Subgroup.mem_centralizer_singleton_iff.mp
    change _ ∈ P
    rw [heq,Subgroup.mem_centralizer_singleton_iff,← h]
    change MulAut.conj u j * MulAut.conj u x = MulAut.conj u x * MulAut.conj u j
    rw [← map_mul,← map_mul,hj]
  let R := fun y z : Y => ∃ u : G, u*x*u⁻¹=y.val ∧ u*z.val*u⁻¹=x
  have hs (y z : Y) (h : R y z) : R z y := by
    obtain ⟨u,hy,hz⟩ := h
    have hh (b c : G) (he : u*b*u⁻¹=c) : u⁻¹*c*(u⁻¹)⁻¹=b := by rw [← he];group
    exact ⟨u⁻¹,hh _ _ hz,hh _ _ hy⟩
  let f := fun y z : Y => if R y z then (1:ZMod 2) else 0
  have hsym (y z : Y) : f y z=f z y := by
    have hh : R y z ↔ R z y := ⟨hs y z,hs z y⟩
    simp only [f,hh]
  have hb (z : Y) : (∑ b : Y, if b=z then (1:ZMod 2) else 0)=1 := by
    rw [Finset.sum_eq_single z]
    · exact if_pos rfl
    · intro b _ h;exact if_neg h
    · exact fun h => False.elim (h (Finset.mem_univ _))
  have hr (y : Y) : ∑ z, f y z = 1 := by
    obtain ⟨u,hu⟩ := isConj_iff.mp y.property.1.1.symm
    let w := u⁻¹*x*u
    have hw : (IsConj w x ∧ w^2=x^2) ∧ w ∈ Z := by
      have ht : u*x^2*u⁻¹=x^2 := by
        change MulAut.conj u (x^2)=_
        rw [map_pow,MulAut.conj_apply,hu,y.property.1.2]
      refine ⟨⟨(isConj_iff.mpr ⟨u⁻¹,by simp [w]⟩).symm,?_⟩,?_⟩
      · have h' (b : G) (h : u*b*u⁻¹=b) : u⁻¹*b*u=b := by
          rw [mul_assoc,← mul_inv_eq_iff_eq_mul.mp h,inv_mul_cancel_left]
        unfold w
        calc
          _ = u⁻¹*x^2*u := by rw [pow_two (u⁻¹*x*u),pow_two x];group
          _ = _ := h' _ ht
      apply Subgroup.mem_centralizer_iff.mpr
      intro j hj
      have ht := hm y u hu j (Subgroup.mem_centralizer_singleton_iff.mp hj)
      unfold w
      calc
        _ = u⁻¹*((u*j*u⁻¹)*x)*u := by group
        _ = _ := by rw [ht];group
    let z : Y := ⟨w,hw⟩
    have he (b : Y) : R y b ↔ b=z := by
      constructor
      · rintro ⟨v,hv,hvb⟩
        have hju := hm y v hv (v⁻¹*u) (mul_inv_eq_iff_eq_mul.mp (by
          calc
            _ = v⁻¹*(u*x*u⁻¹)*v := by group
            _ = _ := by rw [hu,← hv];group))
        rw [show v*(v⁻¹*u)*v⁻¹=u*v⁻¹ by group] at hju
        apply Subtype.ext
        change b.val=w
        unfold w
        calc
          _ = v⁻¹*(v*b.val*v⁻¹)*v := by group
          _ = v⁻¹*x*v := by rw [hvb]
          _ = u⁻¹*((u*v⁻¹)*x)*v := by group
          _ = _ := by rw [hju];group
      · rintro rfl
        exact ⟨u,hu,by change u*(u⁻¹*x*u)*u⁻¹=x;group⟩
    simp only [f,he]
    exact hb z
  by_contra hn
  have hd (y : Y) : f y y=if y=a then 1 else 0 := by
    have hh : R y y ↔ y=a := by
      constructor
      · rintro ⟨u,h,h'⟩
        by_contra hne
        exact hn ⟨u,y.val,fun e => hne (Subtype.ext e),y.property.1.2,y.property.2,h,h',hm y u h⟩
      · rintro rfl
        exact ⟨1,by simp [a],by simp [a]⟩
    simp only [f,hh]
  have hh := sum_mod_two f hsym
  simp_rw [hr,hd] at hh
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card,hzero] at hh
  exact zero_ne_one (hh.trans (hb a))

lemma even_partner {x : G} (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹)
    (hp : IsPGroup 2 (Subgroup.centralizer {x}))
    (he : Even (Nat.card {g : G // IsConj g x ∧ g^2=x^2})) :
    (∃ u v : G, v≠1 ∧ v≠x^2 ∧ v^2=1 ∧
      v ∈ Subgroup.centralizer (Subgroup.centralizer {x}:Set G) ∧
      u*x*u⁻¹=x*v ∧ u*v=v*u ∧
      ∀ j : G, j*x=x*j → (u*j*u⁻¹)*x=x*(u*j*u⁻¹)) := by
  obtain ⟨u,y,hy,hy2,hz,hux,huy,hu⟩ := even_exchange hp he
  let v := x⁻¹*y
  have hxy : Commute x y := (show Commute y x from
      Subgroup.mem_centralizer_singleton_iff.mp (Z_le x hz)).symm
  have hv : v^2=1 := by unfold v; rw [hxy.inv_left.mul_pow,inv_pow,hy2,inv_mul_cancel]
  have hyv : x*v=y := mul_inv_cancel_left _ _
  refine ⟨u,v,fun h => hy (by rw [← hyv,h,mul_one]),?_,hv,
    (Subgroup.centralizer (Subgroup.centralizer {x}:Set G)).mul_mem
      ((Subgroup.centralizer (Subgroup.centralizer {x}:Set G)).inv_mem (mem_Z _)) hz,
      hux.trans hyv.symm,?_,hu⟩
  · intro h
    apply hnc
    refine isConj_iff.mpr ⟨u,?_⟩
    rw [hux,← hyv,h]
    apply mul_right_cancel (b:=x)
    rw [inv_mul_cancel,← pow_succ',← pow_succ,hx]
  · apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj u (x⁻¹*y)=v
    rw [map_mul,map_inv,MulAut.conj_apply,MulAut.conj_apply,hux,huy]
    have he' : v⁻¹=v := (eq_inv_of_mul_eq_one_left (by rw [← pow_two,hv])).symm
    calc
      _ = v⁻¹ := by unfold v;group
      _ = _ := he'

/- Assemble the two obstructions in the faithful case, then descend the
original character to its image. -/

lemma faithful_stage (h₁ : H1) (h₂ : H2) {x : G} (hc : (nonRealClasses G).ncard = 2)
    (hx : orderOf x=4) (hnc : ¬ IsConj x x⁻¹)
    (W : FDRep ℂ G) [Simple W] (hker : W.ρ.ker = ⊥) (hd : 0 < Module.finrank ℂ W)
    (hi : (W.character x).im ≠ 0) (ha : (W.character x).re ≠ 0) : False := by
  have hx4 : x^4=1 := by rw [← hx,pow_orderOf_eq_one]
  have hx2 : x^2≠1 := by
    intro h
    have ht := orderOf_dvd_of_pow_eq_one h
    rw [hx] at ht
    norm_num at ht
  let ε := fun x y : G => (if IsConj y x then (1:ℤ) else 0) -
    (if IsConj y x⁻¹ then 1 else 0)
  let F := fun x g : G => ∑ y : {y : G // IsConj y x}, ε x (y.val*g)
  let A := fun x z : G => ∑ y : {y : G // IsConj y x}, F x (y.val*z⁻¹)
  let E := fun x : G => ∑ g : G, if IsConj g g⁻¹ then (F x g)^2 else 0
  let L := fun x : G => ∑ g : G, if IsConj g g⁻¹ then ε x (x*g)*F x g else 0
  have hder : x ∈ commutator G := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker]
    exact annihilate_x ε (fun _ _ => rfl) hc hx4 hnc W hi ha Abelianization.of
  have hz := center_eq_bot hc hx4 hnc W hi ha hker
  have hodd (N : Subgroup G) (hN : N.Normal) : Odd (Nat.card N) → N=⊥ := no_odd hc hx4 hnc W hi hker N
  have hquot (N : Subgroup G) [N.Normal] : N ≠ ⊥ → ∀ g : G ⧸ N, IsConj g g⁻¹ := real_quot hc hnc W hi hker N
  obtain ⟨s,hval,hs⟩ := imaginary_power hc hx4 hnc W hi
  have hspos : 0 < s := by
    by_contra! h
    apply ha
    apply small_imaginary hc hx4 hnc W hi hd
    rw [hval,show s=0 by omega]
    norm_num
  have hp : IsPGroup 2 (Subgroup.centralizer {x}) := by
    apply IsPGroup.of_card (n:=2*(s+1))
    rw [pow_mul];exact hs
  obtain ⟨t,hm,h16,hnd,hk,hres⟩ := local_bound ε (fun _ _ => rfl) F (fun _ _ => rfl)
    A (fun _ _ => rfl) E (fun _ => rfl) L (fun _ => rfl) hc hx hnc hp W hi ha hd
  obtain ⟨y,hy,hn,ho⟩ := short_witness ε (fun _ _ => rfl) F (fun _ _ => rfl) hnc hp (t+2) hnd
  by_cases ht : t=0
  · subst t
    have hk' := hk.mp rfl
    have hm' := odd_class hc hx4 hx2 hnc hk' hp
    have ha' := (short_triple (y:=y) hc hx4 hx2 hnc hk' hp).mpr ⟨ho,hy,hn⟩
    have hsize := large_odd hx hs ⟨y,ha'⟩
    have hcount := h₁ G hc x hx hnc hder hz hodd hquot ⟨s,hspos,hs⟩ hsize hk' hm'
    have hsum := tally ε (fun _ _ => rfl) F (fun _ _ => rfl) hc hx4 hx2 hnc hk' hp
    apply hnd
    change (4:ℤ) ∣ F x x
    exact (dvd_add_left (by exact_mod_cast hcount)).mp hsum
  have hke : Even (Nat.card {g : G // IsConj g x ∧ g^2=x^2}) := by
    have ho' := mt hk.mpr ht
    rwa [← Nat.not_odd_iff_even]
  have htrim := local_trim ε (fun _ _ => rfl) F (fun _ _ => rfl) L (fun _ => rfl) hp (3+2*t)
  rw [pow_add (2:ℤ) 3, pow_mul (2:ℤ) 2, pow_add (2:ℕ) 3, pow_mul (2:ℕ) 2] at htrim
  have hh := dvd_sub hres htrim
  rw [sub_sub_sub_cancel_left] at hh
  exact h₂ G hc x hx hnc hder hz hodd hquot ⟨s,hspos,hs⟩ hke
    (even_partner hx4 hnc hp hke) t
    (Nat.pos_of_ne_zero ht) hm h16 ⟨y,hy,hn,ho⟩ hh

omit [Fintype G] in
lemma fourth_order {x : G} (hx : x^4=1) (hnc : ¬ IsConj x x⁻¹) : orderOf x=4 := by
  have hne : x^2≠1 := by
    intro h
    have e := eq_inv_of_mul_eq_one_left (show x*x=1 by rw [← pow_two,h])
    exact hnc ((congrArg (IsConj x) e).mp (IsConj.refl x))
  have hd : orderOf x ∣ 2^2 := orderOf_dvd_of_pow_eq_one hx
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  interval_cases i
  · exact False.elim (hne (orderOf_dvd_iff_pow_eq_one.mp (by rw [he]; decide)))
  · exact False.elim (hne (orderOf_dvd_iff_pow_eq_one.mp (by rw [he]; decide)))
  · exact he

lemma finish (h₁ : H1) (h₂ : H2) : OMA.R_mo_479178_R1.H2 := by
  intro G _ _ hc x hx hnc V hV hd hi
  have him := im_at_x hc hnc V hi
  by_contra ha
  let _ := Fintype.ofFinite (G ⧸ V.ρ.ker)
  obtain ⟨W,hW,hker,hchar⟩ := pass_to_image V
  let q := QuotientGroup.mk' V.ρ.ker
  have hi' : (W.character (q x)).im ≠ 0 := by rw [hchar];exact him
  have ha' : (W.character (q x)).re ≠ 0 := by rw [hchar];exact ha
  have hn := nonreal_of_im W hi'
  have hc' := nonreal_quot hc hnc q (QuotientGroup.mk'_surjective _) hn
  have hx' : (q x)^4=1 := by rw [← map_pow,← hx,pow_orderOf_eq_one,map_one]
  have he := hchar 1
  rw [map_one,FDRep.char_one,FDRep.char_one] at he
  have hdeg : Module.finrank ℂ W = Module.finrank ℂ V := by exact_mod_cast he
  exact faithful_stage h₁ h₂ hc' (fourth_order hx' hn) hn W hker
    (hdeg.symm ▸ lt_trans Nat.zero_lt_one hd) hi' ha'

theorem main : H1 → H2 → OMA.R_mo_479178_R1.H2 := finish

end OMA.R_mo_479178_R1_H2_R2
