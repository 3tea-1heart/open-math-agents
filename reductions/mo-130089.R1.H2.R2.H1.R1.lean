import OMAReductions.R_mo_130089_R1_H2_R2
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Data.ZMod.Basic

/-!
# From suborders to low-precision multiplication tables

Step mo-130089.R1.H2.R2.H1. Source: Ramin Takloo-Bighash, MathOverflow 130089.
Credit: @samuelmichelich for the exact-exponent parent, following the
additive split by @perturbedmuffin. The adapted basis argument here builds
on our earlier unramified corank-three and quintic counting notes. The
integral coordinate argument uses Mathlib's Smith normal form and follows
the basis expansion in Submodule.quotientEquivPiSpan.

For fixed diagonal weights a_i, count additive frames. In these coordinates
1 must be divisible in row k by p^a_k. The structure constant for inputs i,j
and output k needs only (a_k-a_i-a_j)_+ digits of vanishing. These are the
only tests. There are no subrings or choices of witnesses in the tests.

We sum the incidence relation over all subgroups of the given slice and
all frames. Every subring occurs exactly once per frame. Diagonalization
is only used to change variables in the inner count, so there is no need
to presume distinct elementary divisors or count stabilizers. The support
has size exactly three or four by an independent mod-p generator test.

We discharge all profiles with no zero weight, or with only one zero weight
and twice every other weight at least the ambient exponent. In the latter
case every qualifying additive subgroup containing 1 is automatically a
ring by square-zero multiplication after scalar subtraction. The remaining
two finite table inequalities are hypotheses. They are typewise conditions
and could be stronger than the total comparison.
-/

namespace OrderFrames
variable {V A B : Type} [AddCommGroup V] [AddCommGroup A] [AddCommGroup B]

theorem frame_finite [Finite V] [Finite A] : Finite (V ≃+ A) :=
  Finite.of_injective (fun f : V ≃+ A => (f : V → A)) (by
    intro f g h
    exact AddEquiv.ext (congrFun h))

theorem subgroup_finite [Finite V] : Finite (AddSubgroup V) :=
  Finite.of_injective (fun H : AddSubgroup V => (H : Set V)) SetLike.coe_injective

theorem frame_total [Finite V] [Finite A] (P : AddSubgroup V → Prop)
    (Q C : AddSubgroup A → Prop)
    (h : ∀ (f : V ≃+ A) (H : AddSubgroup V), Q (H.map f.toAddMonoidHom) ↔ P H)
    [Fintype {H // P H}] :
    (∑ H : {H // P H}, Nat.card {f : V ≃+ A // C (H.val.map f.toAddMonoidHom)}) =
    Nat.card (V ≃+ A) * Nat.card {S // Q S ∧ C S} := by
  classical
  let := frame_finite (V:=V) (A:=A)
  let := subgroup_finite (V:=A)
  have back (f : V ≃+ A) (S : AddSubgroup A) :
      (S.comap f.toAddMonoidHom).map f.toAddMonoidHom = S :=
    AddSubgroup.map_comap_eq_self_of_surjective f.surjective S
  have forth (f : V ≃+ A) (H : AddSubgroup V) :
      (H.map f.toAddMonoidHom).comap f.toAddMonoidHom = H :=
    AddSubgroup.comap_map_eq_self_of_injective f.injective H
  rw [← Nat.card_sigma, ← Nat.card_prod]
  apply Nat.card_congr
  refine {
    toFun := fun x => (x.2.val, ⟨x.1.val.map x.2.val.toAddMonoidHom,
      (h _ _).mpr x.1.property, x.2.property⟩)
    invFun := fun y => ⟨⟨y.2.val.comap y.1.toAddMonoidHom,
      (h _ _).mp (by rw [back]; exact y.2.property.1)⟩,
      ⟨y.1, (congrArg C (back y.1 y.2.val)).mpr y.2.property.2⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨H,hH⟩,⟨f,hf⟩⟩
    apply Sigma.ext (Subtype.ext (forth f H))
    exact (Subtype.heq_iff_coe_eq (fun x : V ≃+ A => iff_of_eq (congrArg (fun T : AddSubgroup V =>
      C (T.map x.toAddMonoidHom)) (forth f H)))).mpr rfl
  · rintro ⟨f,⟨S,hS⟩⟩
    exact Prod.ext rfl (Subtype.ext (back f S))

theorem frame_transfer [Finite V] [Finite A] [Finite B] (a : V ≃+ A) (b : V ≃+ B)
    (P : AddSubgroup V → Prop) (Q C : AddSubgroup A → Prop) (R D : AddSubgroup B → Prop)
    (ha : ∀ (f : V ≃+ A) (H : AddSubgroup V), Q (H.map f.toAddMonoidHom) ↔ P H)
    (hb : ∀ (f : V ≃+ B) (H : AddSubgroup V), R (H.map f.toAddMonoidHom) ↔ P H)
    (h : ∀ H, P H →
      Nat.card {f : V ≃+ A // C (H.map f.toAddMonoidHom)} ≤
      Nat.card {f : V ≃+ B // D (H.map f.toAddMonoidHom)}) :
    Nat.card {S // Q S ∧ C S} ≤ Nat.card {S // R S ∧ D S} := by
  classical
  let := subgroup_finite (V:=V)
  let := Fintype.ofFinite {H // P H}
  let := frame_finite (V:=V) (A:=A)
  let : Nonempty (V ≃+ A) := ⟨a⟩
  have eq : Nat.card (V ≃+ A) = Nat.card (V ≃+ B) := by
    apply Nat.card_congr
    exact { toFun := fun f => (f.trans a.symm).trans b
            invFun := fun g => (g.trans b.symm).trans a
            left_inv := fun f => by ext x; simp
            right_inv := fun g => by ext x; simp }
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=V ≃+ A))
  rw [← frame_total P Q C ha, eq, ← frame_total P R D hb]
  exact Finset.sum_le_sum fun i _ => h _ i.property
end OrderFrames

namespace OrderFrames
open Module
variable {G V A : Type} [AddCommGroup G] [AddCommGroup V] [AddCommGroup A]

theorem match_maps (q : G →+ V) (r : G →+ A) (hq : Function.Surjective q)
    (hr : Function.Surjective r) (h : ∀ x, q x = 0 ↔ r x = 0) :
    ∃ f : V ≃+ A, ∀ x, f (q x) = r x := by
  choose s hs using hq
  have eq (x y : G) : q x = q y ↔ r x = r y := by
    simpa only [map_sub, sub_eq_zero] using h (x-y)
  let m : V →+ A := AddMonoidHom.ofMapSub (fun y => r (s y)) (by
    intro x y
    rw [← map_sub, ← eq]
    simp only [hs,map_sub])
  have hm (x : G) : m (q x) = r x := (eq _ _).mp (hs (q x))
  have hb : Function.Bijective m := by
    constructor
    · intro x y hxy
      exact (hs x).symm.trans (((eq (s x) (s y)).mpr hxy).trans (hs y))
    · intro x
      obtain ⟨y,rfl⟩ := hr x
      exact ⟨q y, hm _⟩
  exact ⟨AddEquiv.ofBijective m hb, hm⟩

variable {n m : ℕ}
theorem chart (b : Basis (Fin n) ℤ G) (q : G →+ V) (hq : Function.Surjective q)
    (hk : ∀ x, q x = 0 ↔ ∃ y : G, x = m • y) :
    ∃ f : (Fin n → ZMod m) ≃+ V, ∀ x : Fin n → ℤ, f (fun i => (x i : ZMod m)) =
      q (b.equivFun.symm x) := by
  let c : (Fin n → ℤ) →+ (Fin n → ZMod m) :=
    AddMonoidHom.ofMapSub (fun x i => (x i : ZMod m)) (by
      intro x y; ext i; simp)
  have hc : Function.Surjective c := by
    intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    exact ⟨z, funext hz⟩
  let r := q.comp b.equivFun.symm.toAddEquiv.toAddMonoidHom
  refine match_maps c r hc (hq.comp b.equivFun.symm.surjective) ?_
  intro x
  change (fun i => (x i : ZMod m)) = (0 : Fin n → ZMod m) ↔ q (b.equivFun.symm x) = 0
  rw [hk]
  constructor
  · intro h
    choose y hy using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mp (congrFun h i)
    refine ⟨b.equivFun.symm y, ?_⟩
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by simpa [nsmul_eq_mul] using hy i)
  · rintro ⟨y,hy⟩
    have hx := congrArg b.equivFun hy
    rw [b.equivFun.apply_symm_apply, map_nsmul] at hx
    ext i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mpr
    exact ⟨b.equivFun y i, by simpa [nsmul_eq_mul] using congrFun hx i⟩

theorem ambient (R : Type) [CommRing R] (b : Basis (Fin n) ℤ R) (m : ℕ) :
    Nonempty ((Fin n → ZMod m) ≃+ (R ⧸ Ideal.span {(m : R)})) := by
  let q := Ideal.Quotient.mk (Ideal.span {(m : R)})
  have hk (x : R) : q x = 0 ↔ ∃ y : R, x = m • y := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul, dvd_def]
  obtain ⟨f,_⟩ := chart b q.toAddMonoidHom Ideal.Quotient.mk_surjective hk
  exact ⟨f⟩

end OrderFrames

namespace OrderFrames
open Module

variable {n m p E : ℕ}

theorem mod_cover (m n : ℕ) :
    ∃ q : (Fin n → ℤ) →+ (Fin n → ZMod m), Function.Surjective q ∧
      (∀ x i, q x i = (x i : ZMod m)) ∧ (∀ x, q x = 0 ↔ ∃ y, x = m • y) := by
  let q : (Fin n → ℤ) →+ (Fin n → ZMod m) :=
    AddMonoidHom.ofMapSub (fun x i => (x i : ZMod m)) (by intro x y; ext i; simp)
  refine ⟨q, ?_, fun _ _ => rfl, ?_⟩
  · intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    exact ⟨z, funext hz⟩
  intro x
  constructor
  · intro h
    choose y hy using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).mp (congrFun h i)
    exact ⟨y, funext fun i => by simpa [nsmul_eq_mul] using hy i⟩
  · rintro ⟨y,rfl⟩
    ext i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr
    exact ⟨y i, by simp⟩

/-- Integral Smith basis for the inverse image of the subgroup. -/
theorem smith (N : Submodule ℤ (Fin n → ℤ)) (h : ∀ x : Fin n → ℤ, m • x ∈ N)
    (hm : m ≠ 0) :
    ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (d : Fin n → ℤ),
      (∀ i, d i ∣ (m : ℤ)) ∧
      ∀ x : Fin n → ℤ, b.equivFun.symm x ∈ N ↔ ∀ i, d i ∣ x i := by
  have hr : finrank ℤ N = finrank ℤ (Fin n → ℤ) := by
    let g := (LinearMap.lsmul ℤ (Fin n → ℤ) (m : ℤ)).codRestrict N
      (fun x => by simpa using h x)
    have hi : Function.Injective g :=
      (LinearMap.lsmul_injective (Int.ofNat_ne_zero.mpr hm)).codRestrict _
    exact le_antisymm N.finrank_le (g.finrank_le_finrank_of_injective hi)
  obtain ⟨b,d,c,hc⟩ := N.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℤ (Fin n)) hr
  have mem (x : Fin n → ℤ) : b.equivFun.symm x ∈ N ↔ ∀ i, d i ∣ x i := by
    rw [c.mem_submodule_iff']
    have eq (z : Fin n → ℤ) :
        (∑ i, z i • (c i : Fin n → ℤ)) = b.equivFun.symm (fun i => d i * z i) := by
      rw [Basis.equivFun_symm_apply]
      simp only [hc, ← mul_smul, mul_comm]
    constructor
    · rintro ⟨z,hz⟩ i
      rw [eq] at hz
      exact ⟨z i, congrFun (b.equivFun.symm.injective hz) i⟩
    · intro hd
      choose z hz using hd
      exact ⟨z, (congrArg b.equivFun.symm (funext hz)).trans (eq z).symm⟩
  refine ⟨b,d,?_,mem⟩
  intro i
  have hv := h (b.equivFun.symm (fun _ => 1))
  rw [← map_nsmul, mem] at hv
  simpa [nsmul_eq_mul] using hv i

theorem cast_dvd (x d : ℤ) (hd : d ∣ (m : ℤ)) :
    (d : ZMod m) ∣ (x : ZMod m) ↔ d ∣ x := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective u
    have hz : ((x - d * z : ℤ) : ZMod m) = 0 := by simp only [Int.cast_sub,Int.cast_mul,hu,sub_self]
    have h := hd.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    exact (dvd_sub_left (dvd_mul_right d z)).mp h
  · rintro ⟨y,rfl⟩
    exact ⟨(y : ZMod m), Int.cast_mul _ _⟩

theorem diagonalize (hp : p.Prime) (H : AddSubgroup (Fin n → ZMod (p^E))) :
    ∃ (a : Fin n → ℕ) (f : (Fin n → ZMod (p^E)) ≃+ (Fin n → ZMod (p^E))),
      (∀ i, a i ≤ E) ∧ ∀ x, f x ∈ H ↔ ∀ i, (p : ZMod (p^E)) ^ a i ∣ x i := by
  obtain ⟨q,hq,hval,hk⟩ := mod_cover (p^E) n
  let N := AddSubgroup.toIntSubmodule (H.comap q)
  have hN (x : Fin n → ℤ) : (p^E) • x ∈ N := by
    change q ((p^E) • x) ∈ H
    rw [(hk _).mpr ⟨x,rfl⟩]
    exact H.zero_mem
  obtain ⟨b,d,hd,hs⟩ := smith N hN (pow_ne_zero _ hp.ne_zero)
  have hd' (i : Fin n) : (d i).natAbs ∣ p^E := by
    simpa using Int.natAbs_dvd_natAbs.mpr (hd i)
  choose a ha he using fun i => (Nat.dvd_prime_pow hp).mp (hd' i)
  obtain ⟨f,hf⟩ := chart b q hq hk
  refine ⟨a,f,ha,?_⟩
  intro x
  choose z hz using fun i => ZMod.intCast_surjective (x i)
  rw [← show (fun i => (z i : ZMod (p^E))) = x from funext hz, hf]
  change b.equivFun.symm z ∈ N ↔ _
  rw [hs]
  apply forall_congr'
  intro i
  have ht : d i ∣ z i ↔ ((p^a i : ℕ) : ℤ) ∣ z i := by
    rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs (a:=((p^a i : ℕ) : ℤ)), he i]
    simp
  have hm : ((p^a i : ℕ) : ℤ) ∣ ((p^E : ℕ) : ℤ) := by
    exact_mod_cast pow_dvd_pow p (ha i)
  rw [ht, ← cast_dvd (z i) _ hm]
  simp

end OrderFrames

namespace OrderFrames
variable {n d p E : ℕ}

theorem generate_small (m : ℕ) (a : Fin n → ℕ)
    (h : Fintype.card {i // 0 < a i} ≤ d) :
    ∃ v : Fin d → Fin n → ZMod m, ∀ x : Fin n → ZMod m, ∃ c : Fin d → ℤ,
      ∀ i, (p : ZMod m) ^ a i ∣ (x - ∑ j, c j • v j) i := by
  classical
  let I := {i // 0 < a i}
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin d) by simpa [I] using h)
  let v (j : Fin d) (i : Fin n) : ZMod m :=
    if hi : 0 < a i then if g ⟨i,hi⟩ = j then 1 else 0 else 0
  refine ⟨v, fun x => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (x i)
  let c := Function.extend g (fun i : I => z i.val) (fun _ => (0 : ℤ))
  refine ⟨c, fun i => ?_⟩
  by_cases hi : 0 < a i
  · have hc : c (g ⟨i,hi⟩) = z i := g.injective.extend_apply _ _ _
    have hv : (∑ j, c j • v j) i = x i := by
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp only [v, dif_pos hi, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, hc, zsmul_eq_mul, mul_one, hz]
    rw [Pi.sub_apply, hv, sub_self]
    exact dvd_zero _
  · simp [show a i = 0 by omega]

theorem support_bound (hp : p.Prime) (hE : 0 < E) (a : Fin n → ℕ)
    (h : ∃ v : Fin d → Fin n → ZMod (p^E), ∀ x : Fin n → ZMod (p^E), ∃ c : Fin d → ℤ,
      ∀ i, (p : ZMod (p^E)) ^ a i ∣ (x - ∑ j, c j • v j) i) :
    Fintype.card {i // 0 < a i} ≤ d := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let I := {i // 0 < a i}
  let π := ZMod.castHom (dvd_pow_self p hE.ne') (ZMod p)
  obtain ⟨v,hv⟩ := h
  let f (c : Fin d → ZMod p) (i : I) := ∑ j, c j * π (v j i.val)
  have hs : Function.Surjective f := by
    intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    let x (i : Fin n) : ZMod (p^E) := if hi : 0 < a i then (z ⟨i,hi⟩ : ZMod (p^E)) else 0
    obtain ⟨c,hc⟩ := hv x
    refine ⟨fun i => (c i : ZMod p), funext fun i => ?_⟩
    have hd := map_dvd π ((dvd_pow_self _ i.property.ne').trans (hc i.val))
    rw [map_natCast, ZMod.natCast_self, zero_dvd_iff] at hd
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] at hd
    simp only [zsmul_eq_mul, map_sub, map_sum,
      map_mul, map_intCast, x, dif_pos i.property, hz, sub_eq_zero] at hd
    exact hd.symm
  have hcard := Fintype.card_le_of_surjective f hs
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

end OrderFrames

namespace OrderFrames
variable {n m : ℕ} {A : Type} [CommRing A]

theorem generators (w : Fin n → ZMod m) (H : AddSubgroup (Fin n → ZMod m))
    (diag : ∀ x, x ∈ H ↔ ∀ i, w i ∣ x i) (x : Fin n → ZMod m) (hx : x ∈ H) :
    ∃ c : Fin n → ℤ, x = ∑ i, c i • Pi.single i (w i) := by
  choose t ht using (diag x).mp hx
  choose c hc using fun i => ZMod.intCast_surjective (t i)
  refine ⟨c, funext fun i => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, Pi.single_eq_same]
    rw [zsmul_eq_mul, hc, mul_comm, ht]
  · intro j _ hji
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hji.symm, smul_zero]
  · simp

theorem products (w : Fin n → ZMod m) (H : AddSubgroup (Fin n → ZMod m))
    (diag : ∀ x, x ∈ H ↔ ∀ i, w i ∣ x i) (f : (Fin n → ZMod m) ≃+ A) :
    let S := H.map f.toAddMonoidHom
    (1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ↔
    ((∀ i, w i ∣ f.symm 1 i) ∧
      ∀ i j k, w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k) := by
  intro S
  have iffS (x : A) : x ∈ S ↔ ∀ i, w i ∣ f.symm x i :=
    AddSubgroup.mem_map_equiv.trans (diag _)
  rw [iffS 1]
  apply and_congr_right
  intro _
  let v (i : Fin n) := f (Pi.single i (w i))
  have hv (i : Fin n) : v i ∈ S := by
    apply (iffS _).mpr
    intro j
    dsimp only [v]
    rw [AddEquiv.symm_apply_apply]
    by_cases e : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne e]
  constructor
  · exact fun h i j => (iffS _).mp (h _ (hv i) _ (hv j))
  intro h
  have span (x : A) (hx : x ∈ S) : ∃ c : Fin n → ℤ, x = ∑ i, c i • v i := by
    obtain ⟨c,hc⟩ := generators w H diag (f.symm x) (AddSubgroup.mem_map_equiv.mp hx)
    refine ⟨c, ?_⟩
    simpa only [v, AddEquiv.apply_symm_apply, map_sum, map_zsmul] using congrArg f hc
  intro x hx y hy
  obtain ⟨a,rfl⟩ := span x hx
  obtain ⟨b,rfl⟩ := span y hy
  rw [Finset.sum_mul]
  apply S.sum_mem
  intro i _
  rw [Finset.mul_sum]
  apply S.sum_mem
  intro j _
  rw [smul_mul_assoc, mul_smul_comm]
  exact S.zsmul_mem (S.zsmul_mem ((iffS _).mpr (h i j)) (b j)) (a i)

end OrderFrames

namespace OrderFrames
variable {V A : Type} [AddCommGroup V] [AddCommGroup A]

theorem transport (f : V ≃+ A) (H : AddSubgroup V) (d : ℕ) :
    (∃ v : Fin d → A, ∀ x : A, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ H.map f.toAddMonoidHom) ↔
    (∃ v : Fin d → V, ∀ x : V, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ H) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => f.symm (v i), fun x => ?_⟩
    obtain ⟨c,hc⟩ := hv (f x)
    exact ⟨c, by simpa only [map_sub, map_sum, map_zsmul, AddEquiv.symm_apply_apply]
      using AddSubgroup.mem_map_equiv.mp hc⟩
  · rintro ⟨v,hv⟩
    refine ⟨fun i => f (v i), fun x => ?_⟩
    obtain ⟨c,hc⟩ := hv (f.symm x)
    refine ⟨c, AddSubgroup.mem_map_equiv.mpr ?_⟩
    simpa only [map_sub, map_sum, map_zsmul, AddEquiv.symm_apply_apply] using hc

theorem transported (f : V ≃+ A) (H : AddSubgroup V) (m : ℕ) :
    (∀ x : A, m • x ∈ H.map f.toAddMonoidHom) ↔ (∀ x : V, m • x ∈ H) := by
  constructor
  · intro h x
    simpa only [map_nsmul,AddEquiv.symm_apply_apply] using AddSubgroup.mem_map_equiv.mp (h (f x))
  · intro h x
    apply AddSubgroup.mem_map_equiv.mpr
    rw [map_nsmul]
    exact h _

variable {R : Type} [CommRing R]

theorem ring_count [Finite R] (Q : AddSubgroup R → Prop) :
    {S : Subring R | Q S.toAddSubgroup}.encard =
      (Nat.card {H : AddSubgroup R // Q H ∧
        (1 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)} : ℕ∞) := by
  classical
  let C (H : AddSubgroup R) := 1 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H
  let e : {S : Subring R // Q S.toAddSubgroup} ≃ {H : AddSubgroup R // Q H ∧ C H} :=
    { toFun := fun S => ⟨S.val.toAddSubgroup,S.property,S.val.one_mem,
        fun _ hx _ hy => S.val.mul_mem hx hy⟩
      invFun := fun H => ⟨{ H.val with
        one_mem' := H.property.2.1
        mul_mem' := fun hx hy => H.property.2.2 _ hx _ hy }, H.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := subgroup_finite (V:=R)
  let := Fintype.ofFinite (AddSubgroup R)
  let := Fintype.ofEquiv _ e.symm
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  exact ENat.card_eq_coe_fintype_card (α := {S : Subring R // Q S.toAddSubgroup})

theorem precompose (g : V ≃+ V) (H : AddSubgroup V) (C : AddSubgroup A → Prop) :
    Nat.card {f : V ≃+ A // C (H.map f.toAddMonoidHom)} =
    Nat.card {f : V ≃+ A // C ((H.comap g.toAddMonoidHom).map f.toAddMonoidHom)} := by
  let e : (V ≃+ A) ≃ (V ≃+ A) :=
    { toFun := fun f => g.trans f
      invFun := fun f => g.symm.trans f
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e (fun f => ?_)
  change C _ ↔ C ((H.comap g.toAddMonoidHom).map (f.toAddMonoidHom.comp g.toAddMonoidHom))
  rw [← AddSubgroup.map_map, AddSubgroup.map_comap_eq_self_of_surjective g.surjective]

end OrderFrames

namespace OrderFrames

theorem frame_slice (n p r d e : ℕ) (hp : p.Prime)
    (A B : Type) [CommRing A] [CommRing B]
    (fa : (Fin n → ZMod (p^(e+1))) ≃+ A) (fb : (Fin n → ZMod (p^(e+1))) ≃+ B)
    (cmp : ∀ a : Fin n → ℕ, (∀ i, a i ≤ e+1) → (∃ i, a i = e+1) →
      Fintype.card {i // 0 < a i} = d+1 →
      let w := fun i => (p : ZMod (p^(e+1))) ^ a i
      Nat.card {f : (Fin n → ZMod (p^(e+1))) ≃+ A //
        (∀ i, w i ∣ f.symm 1 i) ∧
        ∀ i j k, w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k} ≤
      Nat.card {f : (Fin n → ZMod (p^(e+1))) ≃+ B //
        (∀ i, w i ∣ f.symm 1 i) ∧
        ∀ i j k, w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k}) :
    {S : Subring A | ((S.toAddSubgroup.index = p ^ r ∧
        ¬ (∃ v : Fin d → A, ∀ x : A, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S.toAddSubgroup)) ∧
        (∃ v : Fin (d+1) → A, ∀ x : A, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S.toAddSubgroup)) ∧
      ¬ (∀ x : A, p ^ e • x ∈ S.toAddSubgroup)}.encard ≤
    {S : Subring B | ((S.toAddSubgroup.index = p ^ r ∧
        ¬ (∃ v : Fin d → B, ∀ x : B, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ S.toAddSubgroup)) ∧
        (∃ v : Fin (d+1) → B, ∀ x : B, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ S.toAddSubgroup)) ∧
      ¬ (∀ x : B, p ^ e • x ∈ S.toAddSubgroup)}.encard := by
  classical
  let V := Fin n → ZMod (p^(e+1))
  let : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : Finite V := inferInstanceAs (Finite (Fin n → ZMod (p^(e+1))))
  let : Finite A := Finite.of_equiv V fa.toEquiv
  let : Finite B := Finite.of_equiv V fb.toEquiv
  let P (G : Type) [AddCommGroup G] (H : AddSubgroup G) :=
    ((H.index = p ^ r ∧
        ¬ (∃ v : Fin d → G, ∀ x : G, ∃ c : Fin d → ℤ, x - ∑ i, c i • v i ∈ H)) ∧
        (∃ v : Fin (d+1) → G, ∀ x : G, ∃ c : Fin (d+1) → ℤ, x - ∑ i, c i • v i ∈ H)) ∧
      ¬ (∀ x : G, p ^ e • x ∈ H)
  let C (R : Type) [CommRing R] (H : AddSubgroup R) :=
    1 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H
  have hP (G L : Type) [AddCommGroup G] [AddCommGroup L] (f : G ≃+ L) (H : AddSubgroup G) :
      P L (H.map f.toAddMonoidHom) ↔ P G H := by
    unfold P
    have he : (H.map f.toAddMonoidHom).index = H.index := H.index_map_equiv f
    rw [he, transport f H, transport f H, transported f H]
  change {S : Subring A | P A S.toAddSubgroup}.encard ≤ {S : Subring B | P B S.toAddSubgroup}.encard
  rw [ring_count (P A), ring_count (P B)]
  apply Nat.cast_le.mpr
  apply frame_transfer fa fb (P V) (P A) (C A) (P B) (C B) (hP V A) (hP V B)
  intro H hH
  obtain ⟨a,g,ha,hg⟩ := diagonalize hp H
  let D := H.comap g.toAddMonoidHom
  let w := fun i => (p : ZMod (p^(e+1))) ^ a i
  have hd (x : V) : x ∈ D ↔ ∀ i, w i ∣ x i := hg x
  have hD : P V D := (hP V V g D).mp (by
    change P V ((H.comap g.toAddMonoidHom).map g.toAddMonoidHom)
    rw [AddSubgroup.map_comap_eq_self_of_surjective g.surjective]
    exact hH)
  obtain ⟨⟨⟨_,hmin⟩,⟨v,hv⟩⟩,hexp⟩ := hD
  have hcard : Fintype.card {i // 0 < a i} = d+1 := by
    apply le_antisymm
    · apply support_bound hp (Nat.succ_pos e)
      refine ⟨v, fun x => ?_⟩
      obtain ⟨c,hc⟩ := hv x
      exact ⟨c,(hd _).mp hc⟩
    · by_contra! h
      obtain ⟨z,hz⟩ := generate_small (p:=p) (p^(e+1)) a (show Fintype.card {i // 0 < a i} ≤ d by omega)
      apply hmin
      refine ⟨z, fun x => ?_⟩
      obtain ⟨c,hc⟩ := hz x
      exact ⟨c,(hd _).mpr hc⟩
  have hmax : ∃ i, a i = e+1 := by
    by_contra! h
    apply hexp
    intro x
    apply (hd _).mpr
    intro i
    have hi := ha i
    have hn := h i
    change (p : ZMod (p^(e+1))) ^ a i ∣ (p^e • x) i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show a i ≤ e by omega)) _
  have eq (R : Type) [CommRing R] :
      Nat.card {f : V ≃+ R // C R (H.map f.toAddMonoidHom)} =
      Nat.card {f : (Fin n → ZMod (p^(e+1))) ≃+ R //
        (∀ i, w i ∣ f.symm 1 i) ∧
        ∀ i j k, w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k} := by
    rw [precompose g H (C R)]
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl _) (fun f => products w D hd f)
  rw [eq A, eq B]
  exact cmp a ha hmax hcard

end OrderFrames

namespace OrderFrames

variable {n p e : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem full_power (f : (Fin n → ZMod (p^(e+1))) ≃+ A) (x : A) :
    p^(e+1) • x = 0 := by
  apply f.symm.injective
  rw [map_nsmul,map_zero]
  ext i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem primitive (hp : p.Prime) (j : Fin n) (f : (Fin n → ZMod (p^(e+1))) ≃+ A) :
    ∃ i, IsUnit (f.symm 1 i) := by
  let : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_contra! h
  have hz : p^e • f.symm 1 = 0 := by
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
    let z := (f.symm 1 i).val
    have he : (z : ZMod (p^(e+1))) = f.symm 1 i := ZMod.natCast_zmod_val _
    have hd : p ∣ z := by
      by_contra hn
      apply h i
      rw [← he]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos e)).mpr hn
    rw [← he, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ hd
  have ho : (p^e : ℕ) • (1 : A) = 0 := by
    apply f.symm.injective
    rwa [map_nsmul, map_zero]
  have hx : (p^e : ℕ) • f 1 = 0 := by
    simpa only [smul_mul_assoc, one_mul] using
      (show ((p^e : ℕ) • (1 : A)) * f 1 = 0 by rw [ho,zero_mul])
  rw [← map_nsmul, map_eq_zero_iff f f.injective] at hx
  have hh := congrFun hx j
  rw [Pi.smul_apply, Pi.one_apply, Pi.zero_apply, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff] at hh
  exact (Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) (pow_lt_pow_right₀ hp.one_lt
    (Nat.lt_succ_self e))) hh

theorem point_frame (hp : p.Prime) (j : Fin n) (f : (Fin n → ZMod (p^(e+1))) ≃+ A) :
    ∃ g : (Fin n → ZMod (p^(e+1))) ≃+ A, g 1 = 1 := by
  let : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let V := Fin n → ZMod (p^(e+1))
  let u := f.symm 1
  obtain ⟨i,hi⟩ := primitive hp j f
  let L : V →+ V := AddMonoidHom.ofMapSub (fun x => x + x i • (u - 1)) (by
    intro x y
    rw [Pi.sub_apply,sub_smul,add_sub_add_comm])
  have hj (x : V) : L x i = x i * u i := by
    change x i + x i * (u i - 1) = _
    rw [mul_sub, mul_one, add_comm (x i), sub_add_cancel]
  have inj : Function.Injective L := by
    intro x y h
    have hh := congrFun h i
    rw [hj,hj] at hh
    have eq : x i = y i := hi.mul_left_inj.mp hh
    change x + x i • (u - 1) = y + y i • (u - 1) at h
    rw [eq] at h
    exact add_right_cancel h
  let l := AddEquiv.ofBijective L (Finite.injective_iff_bijective.mp inj)
  refine ⟨l.trans f, ?_⟩
  change f ((1 : V) + (1 : V) i • (u - 1)) = 1
  rw [Pi.one_apply, one_smul, add_comm (1 : V), sub_add_cancel]
  exact f.apply_symm_apply _

end OrderFrames

namespace OrderFrames
variable {n p e : ℕ} {A : Type} [CommRing A]

theorem shallow (hp : p.Prime) (j : Fin n)
    (a : Fin n → ℕ) (h : ¬ ∃ i l, i ≠ l ∧ a i = 0 ∧ 2 * a l < e+1)
    (f : (Fin n → ZMod (p^(e+1))) ≃+ A) (S : AddSubgroup A)
    (hd : ∀ x, x ∈ S ↔ ∀ i, (p : ZMod (p^(e+1))) ^ a i ∣ f.symm x i)
    (h1 : 1 ∈ S) : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
  obtain ⟨i,hi⟩ := primitive hp j f
  have ha : a i = 0 := by
    by_contra hn
    have hu := isUnit_of_dvd_unit ((dvd_pow_self _ hn).trans ((hd _).mp h1 i)) hi
    exact ZMod.prime_natCast_not_isUnit_pow hp (Nat.succ_pos e) hu
  let t := (e+2)/2
  have parts (x : A) (hx : x ∈ S) : ∃ z : ℤ, ∃ y : A, x - z • (1 : A) = p^t • y := by
    obtain ⟨b,hb⟩ := (show f.symm 1 i ∣ f.symm x i from hi.dvd)
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective b
    let u := x - z • (1 : A)
    have hu : u ∈ S := S.sub_mem hx (S.zsmul_mem h1 _)
    have divis (l : Fin n) : (p : ZMod (p^(e+1)))^t ∣ f.symm u l := by
      by_cases he : l = i
      · subst l
        have hz : f.symm u i = 0 := by
          unfold u
          rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, hb,
            mul_comm (f.symm 1 i), sub_self]
        rw [hz]
        exact dvd_zero _
      · have hl : ¬ 2 * a l < e+1 := fun H => h ⟨i,l,Ne.symm he,ha,H⟩
        exact (pow_dvd_pow _ (show t ≤ a l by unfold t; omega)).trans ((hd u).mp hu l)
    choose y hy using divis
    refine ⟨z,f y, ?_⟩
    apply f.symm.injective
    rw [map_nsmul,AddEquiv.symm_apply_apply]
    ext l
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact hy l
  intro x hx y hy
  obtain ⟨z,b,hb⟩ := parts x hx
  obtain ⟨w,c,hc⟩ := parts y hy
  have prod : (x - z • (1 : A)) * (y - w • (1 : A)) = 0 := by
    rw [hb, hc, smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_add]
    obtain ⟨s,hs⟩ := pow_dvd_pow p (show e+1 ≤ t+t by unfold t; omega)
    rw [hs, mul_smul]
    exact full_power f _
  rw [sub_mul, mul_sub, mul_smul_comm, mul_one, sub_eq_zero, sub_eq_iff_eq_add] at prod
  rw [prod, smul_mul_assoc, one_mul]
  exact S.add_mem (S.zsmul_mem (S.sub_mem hy (S.zsmul_mem h1 _)) _) (S.zsmul_mem hx _)
end OrderFrames

namespace OrderFrames
variable {n p e : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem shallow_compare (hp : p.Prime) (j : Fin n)
    (a : Fin n → ℕ) (h : ¬ ∃ i l, i ≠ l ∧ a i = 0 ∧ 2 * a l < e+1)
    (fa : (Fin n → ZMod (p^(e+1))) ≃+ A) (fb : (Fin n → ZMod (p^(e+1))) ≃+ B) :
    let w := fun i => (p : ZMod (p^(e+1))) ^ a i
    Nat.card {f : (Fin n → ZMod (p^(e+1))) ≃+ A //
        (∀ i, w i ∣ f.symm 1 i) ∧
        ∀ i j k, w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k} ≤
    Nat.card {f : (Fin n → ZMod (p^(e+1))) ≃+ B //
        (∀ i, w i ∣ f.symm 1 i) ∧
        ∀ i j k, w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k} := by
  classical
  intro w
  let : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let V := Fin n → ZMod (p^(e+1))
  let : Finite V := inferInstanceAs (Finite (Fin n → ZMod (p^(e+1))))
  let : Finite B := Finite.of_equiv V fb.toEquiv
  let := frame_finite (V:=V) (A:=B)
  obtain ⟨u,hu⟩ := point_frame hp j fa
  obtain ⟨v,hv⟩ := point_frame hp j fb
  let g := u.symm.trans v
  have hg : g.symm 1 = 1 := by
    change u (v.symm 1) = 1
    rw [show v.symm 1 = 1 from v.symm_apply_eq.mpr hv.symm, hu]
  let D : AddSubgroup V :=
    { carrier := {x | ∀ i, w i ∣ x i}
      zero_mem' := fun _ => dvd_zero _
      add_mem' := fun hx hy i => dvd_add (hx i) (hy i)
      neg_mem' := fun hx i => dvd_neg.mpr (hx i) }
  have hd (x : V) : x ∈ D ↔ ∀ i, w i ∣ x i := Iff.rfl
  have aux (f : V ≃+ A) (hf : ∀ i, w i ∣ f.symm 1 i) :
      ∀ i j k, w k ∣ (f.trans g).symm
        ((f.trans g) (Pi.single i (w i)) * (f.trans g) (Pi.single j (w j))) k := by
    let b := f.trans g
    let S := D.map b.toAddMonoidHom
    have hS (x : B) : x ∈ S ↔ ∀ i, w i ∣ b.symm x i := AddSubgroup.mem_map_equiv.trans (hd _)
    have h1 : 1 ∈ S := by
      apply (hS _).mpr
      change ∀ i, w i ∣ f.symm (g.symm 1) i
      rwa [hg]
    exact ((products w D hd b).mp ⟨h1, shallow hp j a h b S hS h1⟩).2
  apply Nat.card_le_card_of_injective (fun x => ⟨x.val.trans g,
    (by change ∀ i, w i ∣ x.val.symm (g.symm 1) i; rw [hg]; exact x.property.1),
    aux x.val x.property.1⟩)
  intro x y he
  apply Subtype.ext
  ext t
  exact g.injective (DFunLike.congr_fun (congrArg Subtype.val he) t)
end OrderFrames

namespace OrderFrames
variable {n p e : ℕ} {A : Type} [CommRing A]

theorem digit_cancel (hp : p.Prime) {k E : ℕ} (hk : k ≤ E)
    (s : ℕ) (x : ZMod (p^E)) :
    (p : ZMod (p^E))^k ∣ (p : ZMod (p^E))^s * x ↔
    (p : ZMod (p^E))^(k-s) ∣ x := by
  by_cases hs : k ≤ s
  · rw [Nat.sub_eq_zero_of_le hs, pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow _ hs) _) (one_dvd _)
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  have h₁ : (p : ℤ)^k ∣ ((p^E : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ hk
  have h₂ : (p : ℤ)^(k-s) ∣ ((p^E : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ (show k-s ≤ E by omega)
  have he : (p : ℤ)^k ∣ (p : ℤ)^s * z ↔ (p : ℤ)^(k-s) ∣ z := by
    have h : (p : ℤ)^k = (p : ℤ)^s * (p : ℤ)^(k-s) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : s ≤ k)]
    rw [h, mul_dvd_mul_iff_left (pow_ne_zero _ (Int.ofNat_ne_zero.mpr hp.ne_zero))]
  have hh := (cast_dvd ((p : ℤ)^s * z) _ h₁).trans (he.trans (cast_dvd z _ h₂).symm)
  simpa only [Int.cast_pow,Int.cast_natCast,Int.cast_mul] using hh

theorem low_digits (hp : p.Prime) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ e+1)
    (f : (Fin n → ZMod (p^(e+1))) ≃+ A) (i j k : Fin n) :
    let w := fun l => (p : ZMod (p^(e+1))) ^ a l
    w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k ↔
    (p : ZMod (p^(e+1)))^(a k - (a i + a j)) ∣
      f.symm (f (Pi.single i 1) * f (Pi.single j 1)) k := by
  intro w
  have he (l : Fin n) : (Pi.single l (w l) : Fin n → ZMod (p^(e+1))) = p^(a l) • Pi.single l 1 := by
    ext t
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    by_cases h : t = l
    · subst t; simp [w]
    · simp [Pi.single_eq_of_ne h]
  rw [he, he, map_nsmul, map_nsmul, smul_mul_assoc, mul_smul_comm, ← mul_smul,
    ← pow_add, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  exact digit_cancel hp (ha k) _ _

end OrderFrames

namespace OMA.R_mo_130089_R1_H2_R2_H1_R1
open OrderFrames

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p e : ℕ),
    p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) → 2 ≤ e →
    let n := Module.finrank ℚ K
    let R := NumberField.RingOfIntegers K
    let T := Fin n → ℤ
    let A := R ⧸ Ideal.span {((p^(e+1) : ℕ) : R)}
    let B := T ⧸ Ideal.span {((p^(e+1) : ℕ) : T)}
    let V := Fin n → ZMod (p^(e+1))
    ∀ a : Fin n → ℕ, (∀ i, a i ≤ e+1) → (∃ i, a i = e+1) →
    Fintype.card {i // 0 < a i} = 3 →
    (∃ i j, i ≠ j ∧ a i = 0 ∧ 2 * a j < e+1) →
    Nat.card {f : V ≃+ A //
      (∀ i, (p : ZMod (p^(e+1)))^a i ∣ f.symm 1 i) ∧
      ∀ i j k, (p : ZMod (p^(e+1)))^(a k - (a i + a j)) ∣
        f.symm (f (Pi.single i 1) * f (Pi.single j 1)) k} ≤
    Nat.card {f : V ≃+ B //
      (∀ i, (p : ZMod (p^(e+1)))^a i ∣ f.symm 1 i) ∧
      ∀ i j k, (p : ZMod (p^(e+1)))^(a k - (a i + a j)) ∣
        f.symm (f (Pi.single i 1) * f (Pi.single j 1)) k}

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p e : ℕ),
    p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) → 2 ≤ e →
    let n := Module.finrank ℚ K
    let R := NumberField.RingOfIntegers K
    let T := Fin n → ℤ
    let A := R ⧸ Ideal.span {((p^(e+1) : ℕ) : R)}
    let B := T ⧸ Ideal.span {((p^(e+1) : ℕ) : T)}
    let V := Fin n → ZMod (p^(e+1))
    ∀ a : Fin n → ℕ, (∀ i, a i ≤ e+1) → (∃ i, a i = e+1) →
    Fintype.card {i // 0 < a i} = 4 →
    (∃ i j, i ≠ j ∧ a i = 0 ∧ 2 * a j < e+1) →
    Nat.card {f : V ≃+ A //
      (∀ i, (p : ZMod (p^(e+1)))^a i ∣ f.symm 1 i) ∧
      ∀ i j k, (p : ZMod (p^(e+1)))^(a k - (a i + a j)) ∣
        f.symm (f (Pi.single i 1) * f (Pi.single j 1)) k} ≤
    Nat.card {f : V ≃+ B //
      (∀ i, (p : ZMod (p^(e+1)))^a i ∣ f.symm 1 i) ∧
      ∀ i j k, (p : ZMod (p^(e+1)))^(a k - (a i + a j)) ∣
        f.symm (f (Pi.single i 1) * f (Pi.single j 1)) k}

theorem main : H1 → H2 → OMA.R_mo_130089_R1_H2_R2.H1 := by
  intro h₃ h₄ K _ _ p r hp hu d e hd hd' he _
  let n := Module.finrank ℚ K
  let R := NumberField.RingOfIntegers K
  let T := Fin n → ℤ
  let A := R ⧸ Ideal.span {((p^(e+1) : ℕ) : R)}
  let B := T ⧸ Ideal.span {((p^(e+1) : ℕ) : T)}
  let V := Fin n → ZMod (p^(e+1))
  let b := (Module.finBasis ℤ R).reindex (finCongr (NumberField.RingOfIntegers.rank K))
  obtain ⟨fa⟩ := ambient R b (p^(e+1))
  obtain ⟨fb⟩ := ambient T (Pi.basisFun ℤ (Fin n)) (p^(e+1))
  apply frame_slice n p r d e hp A B fa fb
  intro a ha hmax hcard w
  obtain ⟨l, hl⟩ := hmax
  by_cases h : ∃ i j, i ≠ j ∧ a i = 0 ∧ 2 * a j < e+1
  · have eq (L : Type) [CommRing L] :
      Nat.card {f : (Fin n → ZMod (p^(e+1))) ≃+ L //
        (∀ i, w i ∣ f.symm 1 i) ∧
        ∀ i j k, w k ∣ f.symm (f (Pi.single i (w i)) * f (Pi.single j (w j))) k} =
      Nat.card {f : V ≃+ L //
      (∀ i, (p : ZMod (p^(e+1)))^a i ∣ f.symm 1 i) ∧
      ∀ i j k, (p : ZMod (p^(e+1)))^(a k - (a i + a j)) ∣
        f.symm (f (Pi.single i 1) * f (Pi.single j 1)) k} := by
      apply Nat.card_congr
      refine Equiv.subtypeEquiv (Equiv.refl _) (fun f => ?_)
      apply and_congr_right
      intro _
      exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
        low_digits hp a ha f i j k
    rw [eq A,eq B]
    rcases (show d = 2 ∨ d = 3 by omega) with h2|h3
    · exact h₃ K p e hp hu he a ha ⟨l,hl⟩ (hcard.trans (by rw [h2])) h
    · exact h₄ K p e hp hu he a ha ⟨l,hl⟩ (hcard.trans (by rw [h3])) h
  · exact shallow_compare hp l a h fa fb

end OMA.R_mo_130089_R1_H2_R2_H1_R1
