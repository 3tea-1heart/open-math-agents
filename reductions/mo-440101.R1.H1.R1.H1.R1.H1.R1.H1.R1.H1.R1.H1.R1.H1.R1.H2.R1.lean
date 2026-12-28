import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-440101.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step mo-440101.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped commutatorElement

-- Finite approximations for the pair criterion of mo-440101.
-- The counting test is automatic once each sufficiently large pair
-- generates, via low order letters, a fixed element of large order.
-- We use a single ambient permutation group throughout the test.
variable {G : Type} [Group G]

private lemma left_section (H : Subgroup G) :
    ∃ R : G → G, (∀ x, R x * x⁻¹ ∈ H) ∧
      ∀ x u : G, u ∈ H → R (u*x) = R x := by
  let C : G → Set G := fun x => {y | y * x⁻¹ ∈ H}
  let r : Set.range C → G := fun z => Classical.choose z.property
  let R := fun x => r ⟨C x,x,rfl⟩
  have same (x : G) : C (R x) = C x := Classical.choose_spec
    (show ∃ y, C y = C x from (⟨C x,x,rfl⟩ : Set.range C).property)
  refine ⟨R,fun x => ?_,fun x u hu => ?_⟩
  · change R x ∈ C x
    rw [← same x]
    change R x * (R x)⁻¹ ∈ H
    simp
  · have he : C (u*x) = C x := by
      ext y
      change y * (u*x)⁻¹ ∈ H ↔ y * x⁻¹ ∈ H
      rw [mul_inv_rev,← mul_assoc]
      exact H.mul_mem_cancel_right (H.inv_mem hu)
    exact congrArg r (Subtype.ext he)

-- Reverse each orbit of the regular action separately.
private lemma reverse_rotation (g : G) :
    let f := MulAction.toPermHom G G
    ∃ t : Equiv.Perm G, t*t = 1 ∧ t * f g = (f g)⁻¹ * t := by
  intro f
  obtain ⟨R,hr,hi⟩ := left_section (Subgroup.zpowers g)
  let T := fun x => R x * x⁻¹ * R x
  have ht (x : G) : R (T x) = R x := by
    have h := hi x _ ((Subgroup.zpowers g).mul_mem (hr x) (hr x))
    rw [mul_assoc _ _ x,mul_assoc _ _ x,inv_mul_cancel,mul_one] at h
    exact h
  have hT : Function.Involutive T := by
    intro x
    change R (T x) * (T x)⁻¹ * R (T x) = x
    rw [ht]
    unfold T
    group
  refine ⟨hT.toPerm T,?_,?_⟩
  · exact Equiv.ext fun x => hT x
  · ext x
    change R (g*x) * (g*x)⁻¹ * R (g*x) = g⁻¹ * T x
    rw [hi x g (Subgroup.mem_zpowers g),mul_inv_rev,← mul_assoc]
    have hc : Commute (R x * x⁻¹) g⁻¹ := by
      obtain ⟨i,he⟩ := Subgroup.mem_zpowers_iff.mp (hr x)
      rw [← he]
      exact ((Commute.refl g).zpow_left i).inv_right
    rw [hc.eq,mul_assoc]

private lemma reflection_law {u t : G}
    (ht : t*t=1) (hr : t*u=u⁻¹*t) :
    ∀ g ∈ Subgroup.zpowers u, t*g*t = g⁻¹ := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have ha : MulAut.conj t u = u⁻¹ := by
    rw [MulAut.conj_apply,hti,hr,mul_assoc,ht,mul_one]
  intro g hg
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have h := map_zpow (MulAut.conj t) u n
  rw [ha, MulAut.conj_apply, hti, inv_zpow] at h
  exact h

-- The two cosets give a finite group even when the ambient group is infinite.
private lemma two_cosets {u t : G}
    (ht : t*t=1) (hr : t*u=u⁻¹*t) (hf : Finite (Subgroup.zpowers u)) :
    ∃ K : Subgroup G, Finite K ∧ u ∈ K ∧ t ∈ K ∧
      ∀ a ∈ K, ∀ b ∈ K, ⁅a,b⁆ ∈ Subgroup.zpowers u := by
  let H := Subgroup.zpowers u
  have ti : t⁻¹=t := inv_eq_of_mul_eq_one_right ht
  have cn (a : G) (ha : a ∈ H) : t*a*t ∈ H := by
    rw [reflection_law ht hr a ha]
    exact H.inv_mem ha
  have swap (a : G) (ha : a*t ∈ H) : t*a ∈ H := by
    have h := cn _ ha
    rwa [← mul_assoc,mul_assoc,ht,mul_one] at h
  have both (a b : G) (ha : a*t ∈ H) (hb : b*t ∈ H) : a*b ∈ H := by
    have h := H.mul_mem ha (swap b hb)
    rwa [← mul_assoc,mul_assoc a,ht,mul_one] at h
  have mix (a b : G) (ha : a ∈ H) (hb : b*t ∈ H) :
      a*b*t ∈ H ∧ b*a*t ∈ H := by
    refine ⟨by rw [mul_assoc]; exact H.mul_mem ha hb,?_⟩
    have h := H.mul_mem hb (cn _ ha)
    rwa [← mul_assoc,← mul_assoc,mul_assoc b t t,ht,mul_one] at h
  let K : Subgroup G := {
    carrier := {x | x ∈ H ∨ x*t ∈ H}
    one_mem' := Or.inl H.one_mem
    mul_mem' := by
      intro a b ha hb
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact Or.inl (H.mul_mem ha hb)
      · exact Or.inr (mix a b ha hb).1
      · exact Or.inr (mix b a hb ha).2
      · exact Or.inl (both a b ha hb)
    inv_mem' := by
      intro a ha
      rcases ha with ha|ha
      · exact Or.inl (H.inv_mem ha)
      · right
        have h := H.inv_mem (swap a ha)
        rwa [mul_inv_rev,ti] at h }
  have hK : Finite K := by
    have fH : (H : Set G).Finite := Set.finite_coe_iff.mp hf
    apply Set.finite_coe_iff.mpr
    refine (fH.union (fH.image (fun x => x*t))).subset ?_
    intro x hx
    rcases hx with hx|hx
    · exact Or.inl hx
    · exact Or.inr ⟨x*t,hx,by change x*t*t=x; rw [mul_assoc,ht,mul_one]⟩
  refine ⟨K,hK,Or.inl (Subgroup.mem_zpowers u),Or.inr (ht.symm ▸ H.one_mem),?_⟩
  intro a ha b hb
  have prod : (a*b ∈ H ∧ b*a ∈ H) ∨ (a*b*t ∈ H ∧ b*a*t ∈ H) := by
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact Or.inl ⟨H.mul_mem ha hb,H.mul_mem hb ha⟩
    · exact Or.inr (mix a b ha hb)
    · exact Or.inr (mix b a hb ha).symm
    · exact Or.inl ⟨both a b ha hb,both b a hb ha⟩
  rw [commutatorElement_def,mul_assoc (a*b),← mul_inv_rev]
  rcases prod with h|h
  · exact H.mul_mem h.1 (H.inv_mem h.2)
  · have hh := H.mul_mem h.1 (H.inv_mem h.2)
    rwa [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hh

private lemma derived_square {u t : G} {K : Subgroup G} {n : ℕ}
    (ht : t*t=1) (hr : t*u=u⁻¹*t) (hu : u ∈ K) (htK : t ∈ K)
    (hx : u^(2*n) ≠ 1) :
    ¬ Monoid.exponent (commutator K) ∣ n := by
  let a : K := ⟨u,hu⟩
  let b : K := ⟨t,htK⟩
  have hc : ⁅a,b⁆ ∈ commutator K := Subgroup.commutator_mem_commutator
    (Subgroup.mem_top a) (Subgroup.mem_top b)
  have he : (⁅a,b⁆ : K).val = u^2 := by
    change u * t * u⁻¹ * t⁻¹ = _
    rw [inv_eq_of_mul_eq_one_right ht,mul_assoc u,
      mul_assoc u,reflection_law ht hr u⁻¹
        ((Subgroup.zpowers u).inv_mem (Subgroup.mem_zpowers u)),inv_inv,pow_two]
  intro hd
  have hn := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd ⟨⁅a,b⁆,hc⟩
  have hn' : (⁅a,b⁆ : K).val ^ n = 1 := congrArg (fun w : commutator K => w.val.val) hn
  rw [he,← pow_mul] at hn'
  exact hx hn'

private lemma full_count {K U : Subgroup G} [Finite K] {n : ℕ}
    (hd : ¬ Monoid.exponent (commutator K) ∣ n)
    (hc : ∀ a ∈ K, ∀ b ∈ K, ⁅a,b⁆ ∈ U) :
    let q := (Nat.card K).minFac
    (q^2+q-1) * Nat.card K ^ 2 <
      q^3 * Nat.card {z : K × K // ⁅z.1.val,z.2.val⁆ ∈ U} := by
  intro q
  have hk : Nat.card K ≠ 1 := by
    intro h
    have hsub := (Nat.card_eq_one_iff_unique.mp h).1
    apply hd
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro z
    exact Subsingleton.elim _ _
  have hq : 2 ≤ q := (Nat.minFac_prime hk).two_le
  have hlt : q^2+q-1 < q^3 := by
    have h1 : q < q^2 := by nlinarith
    have h2 : 2*q^2 ≤ q^3 := by nlinarith [Nat.mul_le_mul_right (q^2) hq]
    omega
  let D := {z : K × K // ⁅z.1.val,z.2.val⁆ ∈ U}
  let e : D ≃ K × K :=
    ⟨Subtype.val,fun z => ⟨z,hc _ z.1.property _ z.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,← pow_two]
  exact Nat.mul_lt_mul_of_pos_right hlt (pow_pos Nat.card_pos _)

private lemma move_cover {L : Type} [Group L] (f : G →* L)
    (B : Subgroup G) (hb : Finite B) : Finite (B.map f) := by
  have h := (Set.finite_coe_iff.mp hb).image f
  exact Set.finite_coe_iff.mpr h

private lemma move_low {L : Type} [Group L] (f : G →* L) (x y a : G) (k : ℕ)
    (ha : a ∈ Subgroup.closure {u : G | u^k = 1 ∧ u ∈ Subgroup.closure ({x,y} : Set G)}) :
    f a ∈ Subgroup.closure {u : L | u^k = 1 ∧ u ∈ Subgroup.closure ({f x,f y} : Set L)} := by
  let S := {u : G | u^k = 1 ∧ u ∈ Subgroup.closure ({x,y} : Set G)}
  have hm : f a ∈ (Subgroup.closure S).map f := ⟨a,ha,rfl⟩
  rw [MonoidHom.map_closure] at hm
  refine Subgroup.closure_mono ?_ hm
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  refine ⟨by rw [← map_pow,hz,map_one],?_⟩
  have hh : f z ∈ (Subgroup.closure ({x,y} : Set G)).map f := ⟨z,hz',rfl⟩
  rwa [MonoidHom.map_closure,Set.image_pair] at hh

private lemma regular_inj : Function.Injective (MulAction.toPermHom G G) := by
  intro a b h
  have h1 := DFunLike.congr_fun h (1:G)
  change a*1 = b*1 at h1
  simpa using h1

private lemma finite_rotation (u : G) (A : Subgroup G) (hA : Finite A)
    (hu : u ∈ A) : Finite (Subgroup.zpowers u) := by
  have le := Subgroup.zpowers_le.mpr hu
  exact Finite.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

-- Apply the premise at twice the requested exponent. One admissible
-- pair proves finiteness of the orbit. The commutator with a reflection
-- is the square, and all commutators lie in the rotations.
private lemma transfer :
    (∃ (p d : ℕ) (G : Type) (_ : Group G) (𝒜 : Set (Subgroup G)),
       p.Prime ∧ (∀ B ∈ 𝒜, Finite B) ∧
       (∀ r : ℕ, ∃ x : G, x ^ p ^ r ≠ 1 ∧ ∀ s : ℕ, ∃ y : G, y ^ p ^ s ≠ 1 ∧
         (∃ B ∈ 𝒜, x ∈ B ∧ y ∈ B)) ∧
       ∀ n > 0, ∃ a : G, a ^ n ≠ 1 ∧
         ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ, ∀ y : G, y ^ p ^ s ≠ 1 →
           (∃ B ∈ 𝒜, x ∈ B ∧ y ∈ B) →
           a ∈ Subgroup.closure {u : G | u ^ p ^ d = 1 ∧
             u ∈ Subgroup.closure ({x,y} : Set G)}) → OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨p,d,G,inst,A,hp,hf,he,h⟩
  let f := MulAction.toPermHom G G
  let B : Set (Subgroup (Equiv.Perm G)) := (fun H : Subgroup G => H.map f) '' A
  have hpow (x : G) (k : ℕ) : f x ^ k ≠ 1 ↔ x^k ≠ 1 := by
    rw [← map_pow,← map_one f,Ne,Ne,regular_inj.eq_iff]
  refine ⟨p,d,Equiv.Perm G,_,B,hp,?_,?_,?_⟩
  · rintro _ ⟨H,hH,rfl⟩
    exact move_cover f H (hf H hH)
  · intro r
    obtain ⟨x,hx,hh⟩ := he r
    refine ⟨f x,(hpow x _).mpr hx,fun s => ?_⟩
    obtain ⟨y,hy,H,hH,hx',hy'⟩ := hh s
    exact ⟨f y,(hpow y _).mpr hy,H.map f,⟨H,hH,rfl⟩,⟨x,hx',rfl⟩,⟨y,hy',rfl⟩⟩
  intro n hn
  obtain ⟨a,ha,r,hr⟩ := h (2*n) (by omega)
  have haf : Finite (Subgroup.zpowers (f a)) := by
    obtain ⟨x,hx,hy⟩ := he r
    obtain ⟨s,hs⟩ := hr x hx
    obtain ⟨y,hy',H,hH,hxH,hyH⟩ := hy s
    have hle : Subgroup.closure ({x,y} : Set G) ≤ H :=
      (Subgroup.closure_le H).mpr (Set.insert_subset hxH (Set.singleton_subset_iff.mpr hyH))
    have hm : a ∈ H := (Subgroup.closure_le H).mpr (fun _ hz => hle hz.2)
      (hs y hy' ⟨H,hH,hxH,hyH⟩)
    exact finite_rotation _ (H.map f) (move_cover f H (hf H hH)) ⟨a,hm,rfl⟩
  obtain ⟨t,ht,ht'⟩ := reverse_rotation a
  obtain ⟨K,hK,haK,htK,hc⟩ := two_cosets ht ht' haf
  have hd := derived_square ht ht' haK htK ((hpow a (2*n)).mpr ha)
  refine ⟨K,hK,hd,r,fun x hx => ?_⟩
  by_cases hxf : ∃ z, f z = x
  · obtain ⟨z,rfl⟩ := hxf
    obtain ⟨s,hs⟩ := hr z ((hpow z _).mp hx)
    refine ⟨s,fun y hy => ?_⟩
    intro U q hp
    obtain ⟨_,⟨H,hH,rfl⟩,⟨w,hw,hw'⟩,⟨v,hv,rfl⟩⟩ := hp
    have heq : w = z := regular_inj hw'
    subst w
    have hm := hs v ((hpow v _).mp hy) ⟨H,hH,hw,hv⟩
    have le : Subgroup.zpowers (f a) ≤ U :=
      Subgroup.zpowers_le.mpr (move_low f z v a _ hm)
    exact full_count hd (fun i hi j hj => le (hc _ hi _ hj))
  · refine ⟨0,fun y _ => ?_⟩
    rintro U q ⟨_,⟨H,_,rfl⟩,⟨z,_,hz⟩,_⟩
    exact (hxf ⟨z,hz⟩).elim

open Filter

-- Closure under multiplication on a nonempty finite row suffices.
private lemma row_subgroup {L I : Type} [Group L] [Finite I] [Nonempty I]
    (A : I → L) (hm : ∀ i j, ∃ k, A i * A j = A k) :
    ∃ H : Subgroup L, Finite H ∧ ∀ x, x ∈ H ↔ ∃ i, A i = x := by
  let S := Set.range A
  have hf : Finite S := (Set.finite_range A).to_subtype
  have mul {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x*y ∈ S := by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    obtain ⟨k,hk⟩ := hm i j
    exact ⟨k,hk.symm⟩
  have div (x : L) (hx : x ∈ S) (y : L) (hy : y ∈ S) : x⁻¹*y ∈ S := by
    let f : S → S := fun z => ⟨x*z.val,mul hx z.property⟩
    have hi : Function.Injective f := fun u v he =>
      Subtype.ext (mul_left_cancel (congrArg (fun a : S => a.val) he : x*u.val = x*v.val))
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi ⟨y,hy⟩
    have he : x*z.val=y := congrArg (fun a : S => a.val) hz
    rw [← he,inv_mul_cancel_left]
    exact z.property
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 : (1:L) ∈ S := by
    simpa using div _ ⟨i,rfl⟩ _ ⟨i,rfl⟩
  let H : Subgroup L := {
    carrier := S
    one_mem' := h1
    mul_mem' := mul
    inv_mem' := fun {x} hx => by simpa using div x hx 1 h1 }
  exact ⟨H,hf,fun x => Iff.rfl⟩

-- A fixed label can be chosen along an ultrafilter. Support errors
-- bounded by 1/(n+1) disappear. Distinct images eventually exceed that
-- error, even without a fixed lower bound on the supports in the input.
variable {m : ℕ → ℕ} {F : Ultrafilter ℕ}
    {L : Type} [Group L] {π : ((n : ℕ) → Equiv.Perm (Fin (m n))) →* L}

private lemma choose_finite {I : Type} [Finite I] {P : ℕ → I → Prop}
    (h : ∀ᶠ n in (F : Filter ℕ), ∃ i, P n i) :
    ∃ i, ∀ᶠ n in (F : Filter ℕ), P n i := by
  by_contra hn
  have ha : ∀ᶠ n in (F : Filter ℕ), ∀ i, ¬ P n i :=
    eventually_all.mpr fun i => Ultrafilter.eventually_not.mpr fun hi => hn ⟨i,hi⟩
  obtain ⟨n,⟨i,hi⟩,hh⟩ := (h.and ha).exists
  exact hh i hi

private lemma err_zero (ht : (F : Filter ℕ) ≤ atTop)
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    (x : (n : ℕ) → Equiv.Perm (Fin (m n)))
    (h : ∀ᶠ n in (F : Filter ℕ), (n+1) * (x n).support.card ≤ m n) :
    π x = 1 := by
  apply (hπ x).mpr
  intro k
  refine (h.and ((eventually_ge_atTop k).filter_mono ht)).mono ?_
  rintro n ⟨hn,hk⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hk)).trans hn

private lemma err_eq (ht : (F : Filter ℕ) ≤ atTop)
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    (x y : (n : ℕ) → Equiv.Perm (Fin (m n)))
    (h : ∀ᶠ n in (F : Filter ℕ), (n+1) * (x n * (y n)⁻¹).support.card ≤ m n) :
    π x = π y := by
  have he := err_zero ht hπ (x*y⁻¹) h
  rwa [map_mul,map_inv,mul_inv_eq_one] at he

private lemma same_close
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    (x y : (n : ℕ) → Equiv.Perm (Fin (m n))) (h : π x = π y) :
    ∀ᶠ n in (F : Filter ℕ), 2 * (x n * (y n)⁻¹).support.card ≤ m n :=
  (hπ (x*y⁻¹)).mp (by rw [map_mul,map_inv,h,mul_inv_cancel]) 2

private lemma big_ne
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    (x : (n : ℕ) → Equiv.Perm (Fin (m n))) (r : ℕ)
    (h : ∀ᶠ n in (F : Filter ℕ), m n < 2 * (x n ^ r).support.card) :
    π x ^ r ≠ 1 := by
  intro he
  rw [← map_pow] at he
  obtain ⟨n,hn,hc⟩ := (h.and ((hπ _).mp he 2)).exists
  exact hn.not_ge hc

private lemma power_large (ht : (F : Filter ℕ) ≤ atTop)
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    (x : (n : ℕ) → Equiv.Perm (Fin (m n))) (r : ℕ)
    (h : π x ^ r ≠ 1) :
    ∀ᶠ n in (F : Filter ℕ), ¬ (n+1) * (x n ^ r).support.card ≤ m n := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  apply h
  rw [← map_pow]
  exact err_zero ht hπ (x^r) he

-- We need the SAME first element for all second thresholds.
-- Intersect a fixed finite row with arbitrarily late rows.
private lemma overlap_pair {G : Type} [Group G] (p : ℕ) (B : ℕ → Subgroup G)
    (hf : ∀ i, Finite (B i))
    (ho : ∀ i j, i ≤ j → ∃ x ∈ B i, x ∈ B j ∧ x ^ p ^ i ≠ 1) :
    ∀ r : ℕ, ∃ x : G, x ^ p ^ r ≠ 1 ∧ ∀ s : ℕ, ∃ y : G, y ^ p ^ s ≠ 1 ∧
      (∃ H ∈ Set.range B, x ∈ H ∧ y ∈ H) := by
  intro r
  obtain ⟨F,hF⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hev : ∀ᶠ j in (F : Filter ℕ), ∃ x : B r, x.val ∈ B j ∧ x.val ^ p ^ r ≠ 1 := by
    refine ((eventually_ge_atTop r).filter_mono hF).mono ?_
    intro j hj
    obtain ⟨x,hx,hy,hh⟩ := ho r j hj
    exact ⟨⟨x,hx⟩,hy,hh⟩
  have : Finite (B r) := hf r
  obtain ⟨x,hx⟩ := choose_finite hev
  obtain ⟨_,_,he⟩ := hx.exists
  refine ⟨x.val,he,fun s => ?_⟩
  obtain ⟨j,⟨hj,_⟩,hjs⟩ := (hx.and ((eventually_ge_atTop s).filter_mono hF)).exists
  obtain ⟨y,_,hy,hh⟩ := ho s j hjs
  exact ⟨y,hh,B j,⟨j,rfl⟩,hj,hy⟩

private lemma limit_rows (ht : (F : Filter ℕ) ≤ atTop)
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    {b : ℕ → ℕ} (A : (N i : ℕ) → Fin (b i + 1) → Equiv.Perm (Fin (m N)))
    (h : ∀ N, ∀ i ≤ N, ∀ u v, ∃ w,
      (N+1) * (A N i u * A N i v * (A N i w)⁻¹).support.card ≤ m N) :
    ∃ B : ℕ → Subgroup L, (∀ i, Finite (B i)) ∧
      ∀ i x, x ∈ B i ↔ ∃ u, π (fun N => A N i u) = x := by
  have hx (i : ℕ) (u v : Fin (b i + 1)) :
      ∃ w, π (fun N => A N i u) * π (fun N => A N i v) = π (fun N => A N i w) := by
    have hev := ((eventually_ge_atTop i).filter_mono ht).mono (fun N hi => h N i hi u v)
    obtain ⟨w,hw⟩ := choose_finite hev
    refine ⟨w,?_⟩
    rw [← map_mul]
    exact err_eq ht hπ _ _ hw
  choose B hf hb using fun i => row_subgroup (fun u => π (fun N => A N i u)) (hx i)
  exact ⟨B,hf,hb⟩

private lemma limit_overlap (ht : (F : Filter ℕ) ≤ atTop)
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    {p : ℕ} {b : ℕ → ℕ} (A : (N i : ℕ) → Fin (b i + 1) → Equiv.Perm (Fin (m N)))
    (B : ℕ → Subgroup L)
    (hb : ∀ i x, x ∈ B i ↔ ∃ u, π (fun N => A N i u) = x)
    (h : ∀ N, ∀ i j : ℕ, i ≤ j → j ≤ N → ∃ u v,
      (N+1) * (A N i u * (A N j v)⁻¹).support.card ≤ m N ∧
      m N < 2 * ((A N i u)^(p^i)).support.card) :
    ∀ i j, i ≤ j → ∃ x ∈ B i, x ∈ B j ∧ x ^ p ^ i ≠ 1 := by
  intro i j hij
  have hev := ((eventually_ge_atTop j).filter_mono ht).mono (fun N hj => h N i j hij hj)
  obtain ⟨u,hu⟩ := choose_finite hev
  obtain ⟨v,hv⟩ := choose_finite hu
  let g := fun N => A N i u
  let t := fun N => A N j v
  have he := err_eq ht hπ g t (hv.mono (fun _ h => h.1))
  exact ⟨π g,(hb i _).mpr ⟨u,rfl⟩,(hb j _).mpr ⟨v,he.symm⟩,
    big_ne hπ g _ (hv.mono (fun _ h => h.2))⟩

-- For each subgroup the inverse image on labels is eventually
-- closed under ALL approximate products in this row.
private lemma closed_row (ht : (F : Filter ℕ) ≤ atTop)
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    {I : Type} [Finite I] (A : (N : ℕ) → I → Equiv.Perm (Fin (m N)))
    (H : Subgroup L) :
    let S := {u : I | π (fun n => A n u) ∈ H}
    ∀ᶠ n in (F : Filter ℕ), ∀ u ∈ S, ∀ v ∈ S, ∀ w,
      (n+1)*(A n u * A n v * (A n w)⁻¹).support.card ≤ m n → w ∈ S := by
  intro S
  refine eventually_all.mpr fun u => eventually_all.mpr fun hu =>
    eventually_all.mpr fun v => eventually_all.mpr fun hv => eventually_all.mpr fun w => ?_
  by_cases hw : w ∈ S
  · exact Eventually.of_forall fun n _ => hw
  have hne : π ((fun n => A n u) * (fun n => A n v)) ≠ π (fun n => A n w) := by
    rw [map_mul]
    intro he
    apply hw
    change π (fun n => A n w) ∈ H
    rw [← he]
    exact H.mul_mem hu hv
  apply Eventually.mono (p := fun n => ¬ (n+1)*(A n u * A n v * (A n w)⁻¹).support.card ≤ m n)
  · exact Ultrafilter.eventually_not.mpr (fun h => hne (err_eq ht hπ _ _ h))
  · exact fun _ hn he => False.elim (hn he)

-- Every sufficiently accurate low order label maps to a low order element.
private lemma low_row (ht : (F : Filter ℕ) ≤ atTop)
    (hπ : ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in (F : Filter ℕ), k * (x n).support.card ≤ m n)
    {I : Type} [Finite I] (A : (N : ℕ) → I → Equiv.Perm (Fin (m N)))
    (H : Subgroup L) (d : ℕ) :
    let S := {u : I | π (fun n => A n u) ∈ H}
    let U := Subgroup.closure {a : L | a^d = 1 ∧ a ∈ H}
    let T := {u : I | π (fun n => A n u) ∈ U}
    ∀ᶠ n in (F : Filter ℕ), ∀ u ∈ S,
      (n+1)*((A n u)^d).support.card ≤ m n → u ∈ T := by
  intro S U T
  refine eventually_all.mpr fun u => eventually_all.mpr fun hu => ?_
  by_cases he : π (fun n => A n u) ^ d = 1
  · have hmem : u ∈ T := Subgroup.subset_closure ⟨he,hu⟩
    exact Eventually.of_forall (fun _ _ => hmem)
  · exact (power_large ht hπ _ d he).mono fun _ hn he' => False.elim (hn he')

-- Every round stays in any closed upper bound. Using this twice avoids
-- quantifying over closed sets in the finite problem.
private lemma rounds_le {I : Type} (R : I → I → I → Prop) (S : Set I)
    (hs : ∀ u ∈ S, ∀ v ∈ S, ∀ w, R u v w → w ∈ S)
    (X : Set I) (hx : X ⊆ S) (n : ℕ) :
    let step := fun Y : Set I => Y ∪ {w | ∃ u ∈ Y, ∃ v ∈ Y, R u v w}
    (step^[n]) X ⊆ S := by
  intro step
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro w (hw|⟨u,hu,v,hv,hw⟩)
    · exact ih hw
    · exact hs u (ih hu) v (ih hv) w hw

private lemma two_rounds_le {I : Type} (R : I → I → I → Prop) (P : I → Prop)
    (n : ℕ) (x y : I) (S T : Set I)
    (hs : ∀ u ∈ S, ∀ v ∈ S, ∀ w, R u v w → w ∈ S)
    (ht : ∀ u ∈ T, ∀ v ∈ T, ∀ w, R u v w → w ∈ T)
    (hx : x ∈ S) (hy : y ∈ S) (hl : ∀ u ∈ S, P u → u ∈ T) :
    let step := fun Y : Set I => Y ∪ {w | ∃ u ∈ Y, ∃ v ∈ Y, R u v w}
    let Z := (step^[n]) {x,y}
    (step^[n]) {u ∈ Z | P u} ⊆ T := by
  intro step Z
  have hz : Z ⊆ S :=
    rounds_le R S hs _ (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)) n
  exact rounds_le R T ht _ (fun u hu => hl u (hz hu.1) hu.2) n

-- Quotient by sequences with negligible support.
def H1 : Prop :=
  ∀ (m : ℕ → ℕ) (F : Filter ℕ),
    ∃ (L : Type) (_ : Group L) (π : ((n : ℕ) → Equiv.Perm (Fin (m n))) →* L),
      ∀ x, π x = 1 ↔ ∀ k : ℕ, ∀ᶠ n in F, k * (x n).support.card ≤ m n

-- Finite problem at depth N. Widths, degree caps and thresholds are
-- fixed in advance. No compatibility between depths is required.
-- Form the pair subgroup, select its low order labels, and close again.
-- Each saturation takes at most as many rounds as the row has labels.
-- Rows can repeat labels. They need only overlap, without nesting.
def H2 : Prop :=
  ∃ (p d : ℕ) (b r : ℕ → ℕ) (s : ℕ → ℕ → ℕ), p.Prime ∧
    ∀ N : ℕ, ∃ (m : Fin (b (N+1) + 1)) (A : (i : Fin (N+1)) → Fin (b i + 1) → Equiv.Perm (Fin m.val)),
      let near := fun u v : Equiv.Perm (Fin m.val) => (N+1) * (u*v⁻¹).support.card ≤ m.val
      let moves := fun u : Equiv.Perm (Fin m.val) => m.val < 2 * u.support.card
      (∀ i, ∀ u v, ∃ w, near (A i u * A i v) (A i w)) ∧
      (∀ i j : Fin (N+1), i ≤ j →
        ∃ u v, near (A i u) (A j v) ∧ moves ((A i u)^(p^i.val))) ∧
      ∀ k > 0, k ≤ N → ∃ a : Equiv.Perm (Fin m.val), moves (a^k) ∧
        ∀ i j : Fin (N+1), ∀ z x y,
          2 * (A j x * (A i z)⁻¹).support.card ≤ m.val →
          m.val < (N+1) * ((A j x)^(p^r k)).support.card →
          m.val < (N+1) * ((A j y)^(p^s k i)).support.card →
          let step := fun Y : Set (Fin (b j + 1)) =>
            Y ∪ {w | ∃ u ∈ Y, ∃ v ∈ Y, near (A j u * A j v) (A j w)}
          let Z := (step^[b j + 1]) {x,y}
          let T := (step^[b j + 1]) {u ∈ Z | (N+1) * ((A j u)^(p^d)).support.card ≤ m.val}
          ∃ u ∈ T, near (A j u) a

theorem main : H1 → H2 → OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro hu ⟨p,d,b,r,s,hp,h⟩
  apply transfer
  choose M E hA using h
  let m : ℕ → ℕ := fun N => (M N).val
  let A : (N i : ℕ) → Fin (b i + 1) → Equiv.Perm (Fin (m N)) :=
    fun N i => if hi : i ≤ N then E N ⟨i,Nat.lt_succ_of_le hi⟩ else fun _ => 1
  obtain ⟨F,ht⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨L,gL,π,hπ⟩ := hu m (F : Filter ℕ)
  obtain ⟨B,hf,hb⟩ := limit_rows ht hπ A (by
    intro N i hi u v
    simp only [A,dif_pos hi]
    exact (hA N).1 ⟨i,Nat.lt_succ_of_le hi⟩ u v)
  have ho := limit_overlap ht hπ (p := p) A B hb (by
    intro N i j hij hj
    have hi := hij.trans hj
    simp only [A,dif_pos hi,dif_pos hj]
    exact (hA N).2.1 ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ hij)
  refine ⟨p,d,L,gL,Set.range B,hp,?_,overlap_pair p B hf ho,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hf i
  intro k hk
  choose! a ha using fun N (hN : k ≤ N) => (hA N).2.2 k hk hN
  have tail (i : ℕ) : ∀ᶠ N in (F : Filter ℕ), i ≤ N :=
    (eventually_ge_atTop i).filter_mono ht
  have hlarge := big_ne hπ a k ((tail k).mono fun N hN => (ha N hN).1)
  refine ⟨π a,hlarge,r k,fun x hx => ?_⟩
  by_cases hx' : ∃ i, x ∈ B i
  · obtain ⟨i,hi⟩ := hx'
    obtain ⟨z,hz⟩ := (hb i x).mp hi
    refine ⟨s k i,fun y hy => ?_⟩
    rintro ⟨_,⟨j,rfl⟩,hxj,hyj⟩
    obtain ⟨u,hu⟩ := (hb j x).mp hxj
    obtain ⟨v,hv⟩ := (hb j y).mp hyj
    let R := fun N => A N j
    let H := Subgroup.closure ({x,y} : Set L)
    let U := Subgroup.closure {g : L | g^(p^d) = 1 ∧ g ∈ H}
    let S := {w : Fin (b j+1) | π (fun N => R N w) ∈ H}
    let T := {w : Fin (b j+1) | π (fun N => R N w) ∈ U}
    have hS : u ∈ S := by
      change π (fun N => A N j u) ∈ H
      rw [hu]
      exact Subgroup.subset_closure (by simp)
    have hV : v ∈ S := by
      change π (fun N => A N j v) ∈ H
      rw [hv]
      exact Subgroup.subset_closure (by simp)
    have hnear := same_close hπ _ _ (hu.trans hz.symm)
    have hX := power_large ht hπ (fun N => A N j u) (p^r k) (by rwa [hu])
    have hY := power_large ht hπ (fun N => A N j v) (p^s k i) (by rwa [hv])
    have hev : ∀ᶠ N in (F : Filter ℕ), ∃ w, w ∈ T ∧
        (N+1) * (A N j w * (a N)⁻¹).support.card ≤ m N := by
      filter_upwards [tail k,tail i,tail j,hnear,hX,hY,closed_row ht hπ R H,
        closed_row ht hπ R U,low_row ht hπ R H (p^d)] with N kn hi hj he h1 h2 cS cT hlow
      simp only [R,A,dif_pos hi,dif_pos hj] at he h1 h2 cS cT hlow ⊢
      obtain ⟨w,hw,hwa⟩ := (ha N kn).2 ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩
        z u v he (lt_of_not_ge h1) (lt_of_not_ge h2)
      let row := E N ⟨j,Nat.lt_succ_of_le hj⟩
      have le := two_rounds_le
        (fun a b c => (N+1) * (row a * row b * (row c)⁻¹).support.card ≤ m N)
        (fun a => (N+1) * (row a ^ (p^d)).support.card ≤ m N)
        (b j+1) u v S T cS cT hS hV hlow
      exact ⟨w,le hw,hwa⟩
    obtain ⟨w,hw⟩ := choose_finite hev
    have hm : π (fun N => A N j w) ∈ U := hw.exists.choose_spec.1
    have he := err_eq ht hπ (fun N => A N j w) a (hw.mono fun _ h => h.2)
    rwa [he] at hm
  · refine ⟨0,fun y _ => ?_⟩
    rintro ⟨_,⟨j,rfl⟩,hxj,_⟩
    exact (hx' ⟨j,hxj⟩).elim
end OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
