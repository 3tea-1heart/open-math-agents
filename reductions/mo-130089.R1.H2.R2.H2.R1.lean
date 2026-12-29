import OMAReductions.R_mo_130089_R1_H2_R2
import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# An active support bound for unramified orders

Step mo-130089.R1.H2.R2.H2 of the question of Ramin Takloo-Bighash,
MathOverflow 130089. Credit: @samuelmichelich for the parent reduction after
@perturbedmuffin's first additive split. We use the parent's OrderPrecision
lemmas directly. For context in the split ring see Liu's irreducible
decomposition as reviewed in Chinta, Isham and Kaplan, arXiv:2412.18692.

We eliminate the ambient number field and all inactive local factors.
Writing k = d+1 for the additive corank, the residual problems are on
finite products of total rank m = k+1 and k+1 < m ≤ 2k respectively.
The exact additive slice is unchanged. Each unramified factor of rank t
is compared with a group of t split coordinates. Activity for a group
means missing some vector on that group, not on every axis in it.

The upper bound uses a finite reduced ring A and a subring B containing
no nonzero ideal of A. A single class of A/B separates every element of B.
Indeed choose y minimizing the annihilator of its class. If b annihilates
it, replace y by y + e*a for e a power of b with e*b=b and e*e=e. The
annihilator can only shrink, so b*a belongs to B for all a, forcing b=0.
Hence |B| ≤ [A:B]. We prove that a full residue axis would lift to a full
factor, so the estimate applies to the active subproduct modulo p.
The lower bound uses the unit and a direct lift of additive generators.
The two bounded-rank order comparisons remain hypotheses.
-/

namespace OrderSupport

variable {A : Type} [CommRing A] [Finite A] [IsReduced A]

theorem power_projector (b : A) : ∃ k : ℕ, b * b^(k+1) = b := by
  have rep : ∃ m n : ℕ, m < n ∧ b^m = b^n := by
    obtain ⟨m,n,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => b^n)
    rcases ne.lt_or_gt with h|h
    · exact ⟨m,n,h,eq⟩
    · exact ⟨n,m,h,eq.symm⟩
  obtain ⟨m,n,h,eq⟩ := rep
  let k := n - m - 1
  have ann : b^m * (1 - b^(k+1)) = 0 := by
    rw [mul_sub, mul_one, ← pow_add, show m+(k+1) = n by dsimp [k]; omega, eq, sub_self]
  have van : b * (1 - b^(k+1)) = 0 := by
    apply IsReduced.eq_zero
    refine ⟨m+1, ?_⟩
    rw [mul_pow, pow_succ' b, pow_succ' (1 - _), mul_assoc, ← mul_assoc (b^m), ann,
      zero_mul, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at van
  exact ⟨k,van.symm⟩

theorem residue_bound (B : Subring A) (h : ∀ b : A, (∀ a : A, b*a ∈ B) → b = 0) :
    Nat.card B ≤ B.toAddSubgroup.index := by
  classical
  let := Fintype.ofFinite A
  let K (y : A) := {b : A | b ∈ B ∧ b*y ∈ B}
  obtain ⟨y,_,min⟩ := Finset.univ.exists_min_image (fun x : A => (K x).ncard)
    Finset.univ_nonempty
  have sep (b : A) (hb : b ∈ B) (hy : b*y ∈ B) : b = 0 := by
    apply h b
    intro a
    obtain ⟨k,hk⟩ := power_projector b
    let e := b^(k+1)
    have he : e ∈ B := B.pow_mem hb _
    have ey : e*y ∈ B := by
      dsimp [e]
      rw [pow_succ, mul_assoc]
      exact B.mul_mem (B.pow_mem hb _) hy
    have ee : e*e = e := by
      change b^(k+1) * b^(k+1) = b^(k+1)
      rw [pow_succ b k, mul_assoc]
      rw [pow_succ b k] at hk
      exact congrArg (fun x => b^k*x) hk
    let z := y + e*a
    have incl : K z ⊆ K y := by
      rintro c ⟨hc,hz⟩
      refine ⟨hc, ?_⟩
      have eq : c*y = (1-e)*(c*z) + c*(e*y) := by
        calc
          _ = (1-e)*(c*z) + c*(e*y) + (e*e - e)*(c*a) := by dsimp [z]; ring
          _ = _ := by rw [ee, sub_self, zero_mul, add_zero]
      rw [eq]
      exact B.add_mem (B.mul_mem (B.sub_mem B.one_mem he) hz) (B.mul_mem hc ey)
    have hz : b ∈ K z := by
      by_contra no
      have ss := (Set.ssubset_iff_of_subset incl).mpr ⟨b,⟨hb,hy⟩,no⟩
      exact (min z (Finset.mem_univ _)).not_gt (Set.ncard_lt_ncard ss)
    have v := B.sub_mem hz.2 hy
    dsimp only [z] at v
    rw [mul_add, ← mul_assoc, show b*e=b from hk, add_sub_cancel_left] at v
    exact v
  let u (b : B) : A ⧸ B.toAddSubgroup := (b.val*y : A)
  apply Nat.card_le_card_of_injective u
  intro b c eq
  have hh : -(b.val*y) + c.val*y ∈ B := QuotientAddGroup.eq.mp eq
  rw [← neg_mul, ← add_mul] at hh
  exact Subtype.ext (neg_add_eq_zero.mp
    (sep _ (B.add_mem (B.neg_mem b.property) c.property) hh))

end OrderSupport

namespace OrderSupport
variable {A B : Type} [CommRing A] [CommRing B]
variable {p k m : ℕ}

theorem residue_generators (π : A →+* B) (hπ : Function.Surjective π) (S : Subring A)
    (hg : ∃ v : Fin k → A, ∀ x : A, ∃ c : Fin k → ℤ, x - ∑ i, c i • v i ∈ S) :
    ∃ v : Fin k → B, ∀ x : B, ∃ c : Fin k → ℤ, x - ∑ i, c i • v i ∈ S.map π := by
  obtain ⟨v,hv⟩ := hg
  refine ⟨π ∘ v, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hπ y
  obtain ⟨c,h⟩ := hv x
  exact ⟨c,_,h,by simp⟩

theorem residue_index (hp : p.Prime) (h0 : (p : B) = 0) (S : Subring B)
    (hg : ∃ v : Fin k → B, ∀ x : B, ∃ c : Fin k → ℤ, x - ∑ i, c i • v i ∈ S) :
    S.toAddSubgroup.index ≤ p ^ k := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let q := QuotientAddGroup.mk' S.toAddSubgroup
  let t := ZMod.castHom (show ringChar B ∣ p from (ringChar.spec B p).mp h0) B
  obtain ⟨v,hv⟩ := hg
  let u (c : Fin k → ZMod p) := q (∑ i, t (c i) * v i)
  have hu : Function.Surjective u := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective S.toAddSubgroup y
    obtain ⟨c,h⟩ := hv x
    refine ⟨fun i => (c i : ZMod p), ?_⟩
    simp only [u,map_intCast]
    symm
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    simpa only [zsmul_eq_mul] using! h
  have hn := Nat.card_le_card_of_surjective u hu
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod] using! hn

theorem rank_bound [Finite B] [IsReduced B]
    (hp : p.Prime) (π : A →+* B) (hπ : Function.Surjective π)
    (h0 : (p : B) = 0) (hcard : Nat.card B = p ^ m) (S : Subring A)
    (hg : ∃ v : Fin k → A, ∀ x : A, ∃ c : Fin k → ℤ, x - ∑ i, c i • v i ∈ S)
    (h : ∀ b : B, (∀ a : B, b*a ∈ S.map π) → b = 0) : m ≤ 2*k := by
  have hi := residue_index hp h0 (S.map π) (residue_generators π hπ S hg)
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  rw [← hcard, two_mul, pow_add, ← (S.map π).toAddSubgroup.index_mul_card]
  exact Nat.mul_le_mul hi ((residue_bound (S.map π) h).trans hi)

end OrderSupport

namespace OrderSupport
variable {A B : Type} [CommRing A] [CommRing B]
variable {p E : ℕ}

/-- A product in the residue conductor lifts into the conductor after taking a power. -/
theorem lift_power (π : A →+* B) (hk : ∀ x, π x = 0 → (p : A) ∣ x)
    (h0 : (p : A)^E = 0) (S : Subring A) (x : A) (hx : x ∈ S)
    (h : ∀ b : B, π x * b ∈ S.map π) (y : A) : x^E * y ∈ S := by
  have app (j : ℕ) : ∃ s ∈ S, ∃ z : A, x^j*y = s + (p : A)^j*z := by
    induction j with
    | zero => exact ⟨0,S.zero_mem,y,by simp⟩
    | succ j ih =>
      obtain ⟨s,hs,z,ez⟩ := ih
      obtain ⟨u,hu,eu⟩ := h (π z)
      obtain ⟨v,hv⟩ := hk (x*z-u) (by rw [map_sub, map_mul, eu, sub_self])
      refine ⟨x*s + (p:A)^j * u, S.add_mem (S.mul_mem hx hs)
        (S.mul_mem (S.pow_mem (natCast_mem S p) j) hu), v, ?_⟩
      rw [pow_succ' x, mul_assoc, ez, mul_add, mul_left_comm x ((p:A)^j),
        sub_eq_iff_eq_add.mp hv]
      ring
  obtain ⟨s,hs,z,ez⟩ := app E
  rwa [ez, h0, zero_mul, add_zero]

theorem lift_component (π : A →+* B) (hk : ∀ x, π x = 0 → (p : A) ∣ x)
    (h0 : (p : A)^E = 0) (S : Subring A) (e : A)
    (h : ∀ b : B, π e * b ∈ S.map π) (t : A) (ht : e*t = t) : t ∈ S := by
  obtain ⟨x,hx,ex⟩ := h 1
  rw [mul_one] at ex
  have hx' := lift_power π hk h0 S x hx (ex.symm ▸ h)
  obtain ⟨z,hz⟩ := hk (e-x) (by rw [map_sub,ex,sub_self])
  have zero : (1 - x)^E * t = 0 := by
    have eq (j : ℕ) : (1 - x)^j*t = (e - x)^j*t := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, mul_assoc, sub_mul, one_mul, pow_succ (e-x), mul_assoc, sub_mul, ht,
          mul_sub,mul_sub,ih,mul_left_comm _ x t,mul_left_comm ((e-x)^j) x t,ih]
    rw [eq, hz, mul_pow, h0, zero_mul, zero_mul]
  have diff (j : ℕ) : t - (1-x^E)^j * t ∈ S := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, sub_mul, one_mul, sub_sub_eq_add_sub]
      simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        S.add_mem ih (hx' ((1-x^E)^j * t))
  have dz : (1-x^E)^E * t = 0 := by
    obtain ⟨c,hc⟩ := (show 1-x ∣ 1-x^E by
      simpa using sub_dvd_pow_sub_pow 1 x E)
    rw [hc, mul_pow, mul_right_comm, zero, zero_mul]
  simpa only [dz, sub_zero] using diff E

end OrderSupport

namespace OrderSupport
open OrderPrecision

theorem encard_by {X I : Type} [Fintype I] (P : X → Prop) (f : X → I) :
    {x | P x}.encard = ∑ i : I, {x | P x ∧ f x = i}.encard := by
  let s (i : I) := {x | P x ∧ f x = i}
  have u : {x | P x} = ⋃ i, s i := by ext x; simp [s]
  have dis : ∀ i j : I, i ≠ j → Disjoint (s i) (s j) := by
    intro i j h
    apply Set.disjoint_left.mpr
    rintro x ⟨_,e⟩ ⟨_,e'⟩
    exact h (e.symm.trans e')
  rw [u, Set.encard_iUnion_of_finite (s:=s) (fun i j h => dis i j h),
    finsum_eq_sum_of_fintype]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem strip (R : ι → Type) [∀ i, CommRing (R i)]
    (P : ∀ (A : Type) [CommRing A], Subring A → Prop)
    (pass : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B),
      Function.Surjective f → ∀ T : Subring B, P A (T.comap f) ↔ P B T) (J : Set ι) :
    {S : Subring (∀ i, R i) | P _ S ∧ {i | ∃ x : R i, Pi.single i x ∉ S} = J}.encard =
    {T : Subring (∀ j : J, R j) | P _ T ∧ ∀ j : J, ∃ x : R j, Pi.single j x ∉ T}.encard := by
  classical
  let f : (∀ i, R i) →+* (∀ j : J, R j) := RingHom.pi fun j => Pi.evalRingHom R j.val
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun i => if h : i ∈ J then y ⟨i,h⟩ else 0, ?_⟩
    funext i
    change (if h : i.val ∈ J then y ⟨i.val,h⟩ else 0) = y i
    rw [dif_pos i.property]
  have onJ (j : J) (x : R j) : f (Pi.single j.val x) = Pi.single j x := by
    funext i
    change Pi.single j.val x i.val = _
    by_cases h : i = j
    · subst i
      simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (mt Subtype.ext h)]
  have offJ (i : ι) (hi : i ∉ J) (x : R i) : f (Pi.single i x) = 0 := by
    funext j
    exact Pi.single_eq_of_ne (show j.val ≠ i from fun e => hi (e ▸ j.property)) x
  apply pass_count hf
  · intro T
    rw [pass f hf]
    apply and_congr_right
    intro _
    constructor
    · intro e j
      have hm : j.val ∈ {i | ∃ x : R i, Pi.single i x ∉ T.comap f} := e.symm ▸ j.property
      obtain ⟨x,hx⟩ := hm
      exact ⟨x,fun h => hx (Subring.mem_comap.mpr ((onJ j x).symm ▸ h))⟩
    · intro h
      ext i
      constructor
      · rintro ⟨x,hx⟩
        by_contra hi
        apply hx
        rw [Subring.mem_comap, offJ i hi]
        exact T.zero_mem
      · intro hi
        obtain ⟨x,hx⟩ := h ⟨i,hi⟩
        exact ⟨x,fun u => hx ((onJ ⟨i,hi⟩ x) ▸ Subring.mem_comap.mp u)⟩
  · rintro S ⟨_,e⟩ x hx
    rw [← Finset.univ_sum_single x]
    apply S.sum_mem
    intro i _
    by_cases hi : i ∈ J
    · have h : x i = 0 := congrFun hx ⟨i,hi⟩
      simp [h]
    · by_contra u
      exact hi (e ▸ (show i ∈ {i | ∃ y : R i, Pi.single i y ∉ S} from ⟨x i,u⟩))

theorem compare_cores (R C : ι → Type) [∀ i, CommRing (R i)] [∀ i, CommRing (C i)]
    (P : ∀ (A : Type) [CommRing A], Subring A → Prop)
    (pass : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B),
      Function.Surjective f → ∀ T : Subring B, P A (T.comap f) ↔ P B T)
    (core : ∀ J : Set ι,
      {S : Subring (∀ j : J, R j) | P _ S ∧ ∀ j : J, ∃ x : R j, Pi.single j x ∉ S}.encard ≤
      {S : Subring (∀ j : J, C j) | P _ S ∧ ∀ j : J, ∃ x : C j, Pi.single j x ∉ S}.encard) :
    {S : Subring (∀ i, R i) | P _ S}.encard ≤ {S : Subring (∀ i, C i) | P _ S}.encard := by
  classical
  rw [encard_by (P _) (fun S => {i | ∃ x : R i, Pi.single i x ∉ S}),
      encard_by (P _) (fun S => {i | ∃ x : C i, Pi.single i x ∉ S})]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [strip R P pass J, strip C P pass J]
  exact core J

end OrderSupport

namespace OrderSupport
variable {ι : Type} [Fintype ι]

theorem split_equiv (t : ι → ℕ) {n : ℕ} (ht : ∑ i, t i = n) (m : ℕ) :
    Nonempty (((Fin n → ℤ) ⧸ Ideal.span {(m : Fin n → ℤ)}) ≃+*
        (∀ i, Fin (t i) → ZMod m)) := by
  classical
  let V := Fin n → ℤ
  let q : V →+* (Fin n → ZMod m) := RingHom.pi fun i =>
    (Int.castRingHom (ZMod m)).comp (Pi.evalRingHom (fun _ => ℤ) i)
  have surj : Function.Surjective q := by
    intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    exact ⟨z,funext hz⟩
  have ker : Ideal.span {(m : V)} = RingHom.ker q := by
    ext x
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      rw [map_mul, map_natCast]
      funext i
      simp
    · intro h
      choose y hy using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mp (congrFun h i)
      exact ⟨y, funext fun i => by simpa [V] using hy i⟩
  let I := Σ i, Fin (t i)
  let u : I ≃ Fin n := Fintype.equivOfCardEq (by simp [I,Fintype.card_sigma, ht])
  let r : (Fin n → ZMod m) ≃+* (∀ i, Fin (t i) → ZMod m) :=
    { toFun := fun v i j => v (u ⟨i,j⟩)
      invFun := fun w l => w (u.symm l).1 (u.symm l).2
      left_inv := fun v => funext fun l => by simp
      right_inv := fun w => funext fun i => funext fun j => congrArg (fun z : I => w z.1 z.2) (u.symm_apply_apply ⟨i,j⟩)
      map_add' := by intros; rfl
      map_mul' := by intros; rfl }
  exact ⟨((Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective surj)).trans r⟩

theorem equiv_count {R C : Type} [CommRing R] [CommRing C] (e : R ≃+* C)
    (P : ∀ (A : Type) [CommRing A], Subring A → Prop)
    (pass : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B),
      Function.Surjective f → ∀ T : Subring B, P A (T.comap f) ↔ P B T) :
    {S : Subring R | P R S}.encard = {T : Subring C | P C T}.encard := by
  apply OrderPrecision.pass_count (f:=e.toRingHom) e.surjective _ _ (pass _ e.surjective)
  intro S _ x hx
  rw [show x = 0 from e.injective (by rw [map_zero]; exact hx)]
  exact S.zero_mem

end OrderSupport

namespace OrderSupport
variable {R B : Type} [CommRing R] [CommRing B]
variable {d m p E : ℕ}

theorem lift_span (hp0 : (p : R)^E = 0) (π : R →+* B) (hk : ∀ x, π x = 0 → (p:R) ∣ x)
    (S : Subring R)
    (hg : ∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ,
      x - ∑ i, c i • v i ∈ (S.map π).comap π) :
    ∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S := by
  obtain ⟨v,hv⟩ := hg
  have rep (j : ℕ) (x : R) : ∃ c : Fin d → ℤ, ∃ z : R, x - ∑ i, c i • v i - (p:R)^j*z ∈ S := by
    induction j generalizing x with
    | zero => exact ⟨0,x,by simp⟩
    | succ j ih =>
      obtain ⟨a,y,hy,ey⟩ := hv x
      let w := x - ∑ i, a i • v i
      obtain ⟨u,hu⟩ := hk (w-y) (by rw [map_sub, ey, sub_self])
      obtain ⟨b,z,hz⟩ := ih u
      refine ⟨fun i => a i + (p:ℤ)*b i,z,?_⟩
      have eq : x - ∑ i, (a i + (p:ℤ)*b i) • v i - (p:R)^(j+1)*z =
          y + (p:R) * (u - ∑ i, b i • v i - (p:R)^j*z) := by
        simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [sub_add_eq_sub_sub, show x - ∑ i, a i • v i = y + (p:R)*u by
          exact (sub_eq_iff_eq_add'.mp hu)]
        simp only [zsmul_eq_mul, Int.cast_natCast]
        ring
      rw [eq]
      exact S.add_mem hy (S.mul_mem (natCast_mem S _) hz)
  refine ⟨v,fun x => ?_⟩
  obtain ⟨c,z,h⟩ := rep E x
  exact ⟨c, by simpa only [hp0, zero_mul, sub_zero] using h⟩

theorem min_rank [Finite B] (hp : p.Prime) (hp0 : (p : R)^E = 0)
    (π : R →+* B) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 → (p:R) ∣ x)
    (hc : Nat.card B = p^m) (S : Subring R)
    (hg : ¬ ∃ v : Fin d → R, ∀ x : R, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S) :
    d+2 ≤ m := by
  let U := S.map π
  have eq : U.toAddSubgroup.index * Nat.card U = p^m := U.toAddSubgroup.index_mul_card.trans hc
  obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_right_eq _ eq)
  have lt : d < j := by
    by_contra! small
    have hT : (U.comap π).toAddSubgroup.index = p^j := (OrderPrecision.pass_index hs U).trans ej
    exact hg (lift_span hp0 π hk S (OrderPrecision.generators_of_index d hp _ hT small))
  have hm : 0 < m := by omega
  let : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < Nat.card B by rw [hc]; exact Nat.one_lt_pow hm.ne' hp.one_lt)
  have lt' : p^j < p^m := by
    rw [← eq, ej]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos _) (Finite.one_lt_card (α:=U))
  have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp lt'
  omega

end OrderSupport

namespace OrderSupport
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R F : ι → Type} [∀ i, CommRing (R i)] [∀ i, Field (F i)] [∀ i, Finite (F i)]
variable {p E d : ℕ}

theorem active_range (hp : p.Prime) (t : ι → ℕ)
    (π : ∀ i, R i →+* F i) (hs : ∀ i, Function.Surjective (π i))
    (hk : ∀ i x, π i x = 0 → (p : R i) ∣ x)
    (h0 : ∀ i, (p : R i)^E = 0) (h1 : ∀ i, (p : F i) = 0)
    (hc : ∀ i, Nat.card (F i) = p ^ t i)
    (S : Subring (∀ i, R i))
    (hmin : ¬ ∃ v : Fin d → ∀ i, R i, ∀ x : ∀ i, R i, ∃ c : Fin d → ℤ,
      x - ∑ i, c i • v i ∈ S)
    (hg : ∃ v : Fin (d+1) → ∀ i, R i, ∀ x : ∀ i, R i, ∃ c : Fin (d+1) → ℤ,
      x - ∑ i, c i • v i ∈ S)
    (ha : ∀ i, ∃ x : R i, Pi.single i x ∉ S) : d+2 ≤ ∑ i, t i ∧ ∑ i, t i ≤ 2*(d+1) := by
  let f : (∀ i, R i) →+* (∀ i, F i) :=
    RingHom.pi fun i => (π i).comp (Pi.evalRingHom R i)
  have surj : Function.Surjective f := by
    intro b
    choose x hx using fun i => hs i (b i)
    exact ⟨x,funext hx⟩
  have ker (x) (h : f x = 0) : (p : ∀ i, R i) ∣ x := by
    choose y hy using fun i => hk i (x i) (congrFun h i)
    exact ⟨y,funext fun i => by simpa using hy i⟩
  have nilp : (p : ∀ i, R i)^E = 0 := by
    funext i
    simpa using h0 i
  have ch : (p : ∀ i, F i) = 0 := funext fun i => by simpa using h1 i
  have card : Nat.card (∀ i, F i) = p^(∑ i, t i) := by
    rw [Nat.card_pi]
    simp only [hc, Finset.prod_pow_eq_pow_sum]
  refine ⟨min_rank hp nilp f surj ker card S hmin, ?_⟩
  apply rank_bound hp f surj ch card S hg
  intro b hb
  funext i
  by_contra ne
  change b i ≠ 0 at ne
  let e : ∀ i, R i := Pi.single i 1
  have axis (a : ∀ i, F i) : f e * a ∈ S.map f := by
    have eq : f e * a = b * Pi.single i ((b i)⁻¹ * a i) := by
      funext j
      change π j (e j) * a j = b j * Pi.single i _ j
      by_cases hj : j = i
      · subst j
        simp [e,ne]
      · simp [e, Pi.single_eq_of_ne hj]
    rw [eq]
    exact hb _
  obtain ⟨x,hx⟩ := ha i
  apply hx
  apply lift_component f ker nilp S e axis
  funext j
  by_cases hj : j = i
  · subst j
    simp [e]
  · simp [e, Pi.single_eq_of_ne hj]

end OrderSupport

namespace OrderSupport
open Ideal NumberField
variable {p E : ℕ}

theorem unramified_factors (K : Type) [Field K] [NumberField K] (hp : p.Prime)
    (hu : ¬ ((p : ℤ) ∣ NumberField.discr K)) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Ideal (𝓞 K)),
      Function.Injective P ∧ (∀ i, Prime (P i)) ∧ (∀ i, (P i).IsMaximal) ∧
      ∏ i, P i = span {(p : 𝓞 K)} := by
  classical
  let q : Ideal ℤ := span {(p : ℤ)}
  have hzp := Nat.prime_iff_prime_int.mp hp
  have hq : q ≠ ⊥ := span_singleton_eq_bot.not.mpr hzp.ne_zero
  have hqm : q.IsMaximal :=
    ((span_singleton_prime hzp.ne_zero).mpr hzp).isMaximal hq
  have hun : Algebra.IsUnramifiedIn (𝓞 K) q :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hzp).mp hu
  let ι := ↥(q.primesOver (𝓞 K))
  let P (i : ι) : Ideal (𝓞 K) := i.val
  refine ⟨ι,inferInstance,P,Subtype.val_injective,fun i =>
    prime_of_isPrime (ne_bot_of_mem_primesOver hq i.property) i.property.1,
    fun i => isMaximal_of_mem_primesOver i.property,?_⟩
  have h := Ideal.map_algebraMap_eq_finsetProd_pow (R:=𝓞 K) hq
  rw [← Finset.prod_set_coe] at h
  have eq (i : ι) : (P i).ramificationIdx ℤ = 1 := hun.ramificationIdx_eq_one i.property.2
  have em : q.map (algebraMap ℤ (𝓞 K)) = span {(p : 𝓞 K)} := by
    simp [q,Ideal.map_span]
  rw [← em, h]
  apply Finset.prod_congr rfl
  intro i _
  change P i = P i ^ (P i).ramificationIdx ℤ
  rw [eq, pow_one]

variable {O ι : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O]
  [Module.Finite ℤ O] [Fintype ι]
variable (P : ι → Ideal O) (prod : ∏ i, P i = span {(p : O)})

include prod in
theorem degree_list (hp : p.Prime) (max : ∀ i, (P i).IsMaximal) :
    ∃ t : ι → ℕ, (∀ i, 0 < t i) ∧ (∀ i, (P i).absNorm = p^t i) ∧
      ∑ i, t i = Module.finrank ℤ O := by
  classical
  have total : ∏ i, (P i).absNorm = p ^ Module.finrank ℤ O := by
    rw [← map_prod, prod, absNorm_span_natCast]
  have dvd (i : ι) : (P i).absNorm ∣ p ^ Module.finrank ℤ O := by
    rw [← total]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose t _ ht using fun i => (Nat.dvd_prime_pow hp).mp (dvd i)
  refine ⟨t,fun i => Nat.pos_of_ne_zero ?_,ht,?_⟩
  · intro he
    exact (max i).ne_top (absNorm_eq_one_iff.mp (by rw [ht, he, pow_zero]))
  · simp only [ht, Finset.prod_pow_eq_pow_sum] at total
    exact Nat.pow_right_injective hp.one_lt total

omit [Module.Free ℤ O] [Module.Finite ℤ O] in
include prod in
theorem split_power (pr : ∀ i, Prime (P i)) (inj : Function.Injective P) (E : ℕ) :
    Nonempty ((O ⧸ Ideal.span {((p ^ E : ℕ) : O)}) ≃+* (∀ i, O ⧸ (P i)^E)) := by
  refine ⟨IsDedekindDomain.quotientEquivPiOfProdEq _ P (fun _ => E) pr
    (fun _ _ h e => h (inj e)) ?_⟩
  rw [Finset.prod_pow, prod, Ideal.span_singleton_pow, Nat.cast_pow]

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] in
include prod in
theorem local_kernel (inj : Function.Injective P) (max : ∀ i, (P i).IsMaximal)
    (hE : E ≠ 0) (i : ι) :
    (p : O ⧸ P i) = 0 ∧ (p : O ⧸ (P i)^E)^E = 0 ∧
    ∀ x, Ideal.Quotient.factor (Ideal.pow_le_self (I:=P i) hE) x = 0 →
      (p : O ⧸ (P i)^E) ∣ x := by
  classical
  let J := ∏ j ∈ Finset.univ.erase i, P j
  have eq : P i * J = span {(p:O)} :=
    (Finset.mul_prod_erase _ P (Finset.mem_univ i)).trans prod
  have mem : (p : O) ∈ P i :=
    Ideal.mul_le_left (show (p:O) ∈ P i * J from eq.symm ▸ Ideal.mem_span_singleton_self _)
  have cop : IsCoprime (P i) J := by
    apply IsCoprime.prod_right
    intro j hj
    have ne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact Ideal.isCoprime_iff_sup_eq.mpr ((max i).coprime_of_ne (max j) (fun e => ne (inj e)))
  refine ⟨?_,?_,?_⟩
  · rw [← map_natCast (Ideal.Quotient.mk (P i)), Ideal.Quotient.eq_zero_iff_mem]
    exact mem
  · rw [← map_natCast (Ideal.Quotient.mk ((P i)^E)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow mem _
  · intro x hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    have one : (1:O) ∈ J ⊔ (P i)^E := by
      rw [Ideal.isCoprime_iff_sup_eq.mp cop.symm.pow_right]
      exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp one
    have hdiv := Ideal.mul_mem_mul hx hu
    rw [eq,Ideal.mem_span_singleton] at hdiv
    have dz : Ideal.Quotient.mk ((P i)^E) v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    have eqy : y = y*u + y*v := by rw [← mul_add, e, mul_one]
    rw [eqy,map_add,map_mul _ y v,dz,mul_zero,add_zero,← map_natCast (Ideal.Quotient.mk _)]
    exact map_dvd _ hdiv

end OrderSupport

namespace OMA.R_mo_130089_R1_H2_R2_H2_R1
open OrderSupport

def H1 : Prop :=
  ∀ (p r d e : ℕ), p.Prime → 4 ≤ d → 2 ≤ e → d+e < r →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℕ),
    (∀ i, 0 < t i) → ∑ i, t i = d+2 →
    ∀ (R F : ι → Type) [∀ i, CommRing (R i)] [∀ i, Field (F i)]
      [∀ i, Finite (F i)] (π : ∀ i, R i →+* F i),
    (∀ i, Function.Surjective (π i)) →
    (∀ i x, π i x = 0 → (p : R i) ∣ x) →
    (∀ i, (p : R i)^(e+1) = 0) → (∀ i, (p : F i) = 0) →
    (∀ i, Nat.card (F i) = p^t i) →
    (∀ i, Nat.card (R i) = (p^t i)^(e+1)) →
    let Q (L : Type) [CommRing L] (S : Subring L) :=
      ((S.toAddSubgroup.index = p^r ∧
        ¬ (∃ v : Fin d → L, ∀ x : L, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → L, ∀ x : L, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : L, p^e • x ∈ S)
    let C (i : ι) := Fin (t i) → ZMod (p^(e+1))
    {S : Subring (∀ i, R i) | Q _ S ∧ ∀ i, ∃ x : R i, Pi.single i x ∉ S}.encard ≤
    {S : Subring (∀ i, C i) | Q _ S ∧ ∀ i, ∃ x : C i, Pi.single i x ∉ S}.encard

def H2 : Prop :=
  ∀ (p r d e : ℕ), p.Prime → 4 ≤ d → 2 ≤ e → d+e < r →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℕ),
    (∀ i, 0 < t i) → d+2 < ∑ i, t i → ∑ i, t i ≤ 2*(d+1) →
    ∀ (R F : ι → Type) [∀ i, CommRing (R i)] [∀ i, Field (F i)]
      [∀ i, Finite (F i)] (π : ∀ i, R i →+* F i),
    (∀ i, Function.Surjective (π i)) →
    (∀ i x, π i x = 0 → (p : R i) ∣ x) →
    (∀ i, (p : R i)^(e+1) = 0) → (∀ i, (p : F i) = 0) →
    (∀ i, Nat.card (F i) = p^t i) →
    (∀ i, Nat.card (R i) = (p^t i)^(e+1)) →
    let Q (L : Type) [CommRing L] (S : Subring L) :=
      ((S.toAddSubgroup.index = p^r ∧
        ¬ (∃ v : Fin d → L, ∀ x : L, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → L, ∀ x : L, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : L, p^e • x ∈ S)
    let C (i : ι) := Fin (t i) → ZMod (p^(e+1))
    {S : Subring (∀ i, R i) | Q _ S ∧ ∀ i, ∃ x : R i, Pi.single i x ∉ S}.encard ≤
    {S : Subring (∀ i, C i) | Q _ S ∧ ∀ i, ∃ x : C i, Pi.single i x ∉ S}.encard

theorem main : H1 → H2 → OMA.R_mo_130089_R1_H2_R2.H2 := by
  classical
  intro h₁ h₂ K _ _ p r hp hu d e hd he hr
  let O := NumberField.RingOfIntegers K
  obtain ⟨ι,fi,P,inj,pr,max,prod⟩ := unramified_factors K hp hu
  let _ : Fintype ι := fi
  obtain ⟨t,ht,hn,total⟩ := degree_list P prod hp max
  obtain ⟨a⟩ := split_power P prod pr inj (e+1)
  obtain ⟨b⟩ := split_equiv t (total.trans (NumberField.RingOfIntegers.rank K)) (p^(e+1))
  let R (i : ι) := O ⧸ (P i)^(e+1)
  let F (i : ι) := O ⧸ P i
  let C (i : ι) := Fin (t i) → ZMod (p^(e+1))
  let _ : ∀ i, (P i).IsMaximal := max
  let _ : ∀ i, Field (F i) := fun i => Ideal.Quotient.field (P i)
  let _ : ∀ i, Finite (F i) := fun i => (Ideal.absNorm_ne_zero_iff _).mp
    ((hn i).symm ▸ pow_ne_zero _ hp.ne_zero)
  let π (i : ι) : R i →+* F i := Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero e))
  have hs (i : ι) : Function.Surjective (π i) := Ideal.Quotient.factor_surjective _
  have localFacts := local_kernel P prod inj max (Nat.succ_ne_zero e)
  have hk (i : ι) (x : R i) : π i x = 0 → (p : R i) ∣ x := (localFacts i).2.2 x
  have h0 (i : ι) : (p : R i)^(e+1) = 0 := (localFacts i).2.1
  have ch (i : ι) : (p : F i) = 0 := (localFacts i).1
  have cf (i : ι) : Nat.card (F i) = p^t i := hn i
  have cr (i : ι) : Nat.card (R i) = (p^t i)^(e+1) := by
    change Ideal.absNorm ((P i)^(e+1)) = _
    rw [map_pow, hn]
  let Q (L : Type) [CommRing L] (S : Subring L) :=
      ((S.toAddSubgroup.index = p^r ∧
        ¬ (∃ v : Fin d → L, ∀ x : L, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
        (∃ v : Fin (d+1) → L, ∀ x : L, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S)) ∧
      ¬ (∀ x : L, p^e • x ∈ S)
  have pass {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
      (hf : Function.Surjective f) (S : Subring B) : Q A (S.comap f) ↔ Q B S := by
    unfold Q
    rw [OrderPrecision.pass_index hf, OrderPrecision.generation_iff hf,
      OrderPrecision.generation_iff hf, OrderPrecision.power_iff hf]
  let L := O ⧸ Ideal.span {((p ^ (e+1) : ℕ) : O)}
  let T := Fin (Module.finrank ℚ K) → ℤ
  let M := T ⧸ Ideal.span {((p ^ (e+1) : ℕ) : T)}
  change {S : Subring L | Q L S}.encard ≤ {S : Subring M | Q M S}.encard
  rw [equiv_count a Q pass, equiv_count b Q pass]
  refine compare_cores R C Q pass ?_
  intro J
  by_cases h : ∃ S : Subring (∀ j : J, R j), Q _ S ∧ ∀ j : J, ∃ x : R j, Pi.single j x ∉ S
  · obtain ⟨S,hq,ha⟩ := h
    let u (j : J) := t j
    obtain ⟨lo,hi⟩ := active_range hp u (R:=fun j : J => R j) (F:=fun j : J => F j)
      (fun j => π j) (fun j => hs j) (fun j => hk j) (fun j => h0 j) (fun j => ch j)
      (fun j => cf j) S hq.1.1.2 hq.1.2 ha
    rcases lo.eq_or_lt with eq|lt
    · exact h₁ p r d e hp hd he hr J u (fun j => ht j) eq.symm
        (fun j => R j) (fun j => F j) (fun j => π j)
        (fun j => hs j) (fun j => hk j) (fun j => h0 j) (fun j => ch j)
        (fun j => cf j) (fun j => cr j)
    · exact h₂ p r d e hp hd he hr J u (fun j => ht j) lt hi
        (fun j => R j) (fun j => F j) (fun j => π j)
        (fun j => hs j) (fun j => hk j) (fun j => h0 j) (fun j => ch j)
        (fun j => cf j) (fun j => cr j)
  · refine le_trans (b:=0) ?_ zero_le
    exact (Set.encard_eq_zero.mpr (Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp h))).le

end OMA.R_mo_130089_R1_H2_R2_H2_R1
