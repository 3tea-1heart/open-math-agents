import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2.R1.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H3_R1

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open scoped nonZeroDivisors

/-
There are two independent square-class computations.

On A = E(F), let u be conjugation and write B and C for the kernels
of 1-u and 1+u. The sum map f from B × C and the map g with components
1+u and 1-u compose to doubling on A. Their kernels are isomorphic.
Writing j = [A : B+C] and t for the desired product of indices gives

  [A : 2A] |ker g|² = j² t |A[2]|.

This argument does not need finite generation. It reduces the question
to the square class of the size of the 2-Selmer group times |A[2]|,
provided we remove the contribution of the Tate-Shafarevich group X.

For that contribution, filter X[2] by the V_k = X[2] ∩ 2^k X.
At level k the required pairing is obtained by pairing a lift through
2^k with a class in V_k. Its radical should be V_(k+1). We do not
assume a perfect pairing on X[2] itself. We split off planes to prove
that consecutive sizes multiply to a square. Finiteness of X[2]
then turns elementwise separation into termination of the filtration.

Arithmetic background for the inputs
* T. and V. Dokchitser, Root numbers and parity of ranks of elliptic
  curves, Corollary 1.6, https://arxiv.org/abs/0906.1815
* T. Fisher, Higher descents on an elliptic curve with a rational
  2-torsion point, Theorem 3.1 on the Cassels-Tate pairing for general
  isogenies, https://www.dpmms.cam.ac.uk/~taf1000/papers/higherdesc.pdf
-/

/-- Parity at the finite 2-Selmer level, written via the Kummer sequence
and corrected by rational 2-torsion. Include the archimedean splitting
and take S to contain primes over 2 and the primes of bad reduction. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [Algebra.IsQuadraticExtension K F] [DecidableEq F],
      (∀ v : K →+* ℝ, ∃ w : F →+* ℝ, w.comp (algebraMap K F) = v) →
      (∀ p ∈ S, Nonempty (F →ₐ[K] p.adicCompletion K)) →
      let m := nsmulAddMonoidHom (α := (E⁄F).Point) 2
      let n := m.range.index * Nat.card m.ker *
        Nat.card (nsmulAddMonoidHom (α := (E⁄F).tateShafarevich) 2).ker
      0 < n ∧ IsSquare n

/-- Higher Cassels-Tate pairings at finite level. No assertion that
the filtration terminates is made here. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (k : ℕ),
    let V := (nsmulAddMonoidHom (α := W.tateShafarevich) 2).ker ⊓
      (nsmulAddMonoidHom (α := W.tateShafarevich) (2 ^ k)).range
    ∃ b : V →+ V →+ ZMod 2, (∀ x, b x x = 0) ∧
      ∀ x, b x = 0 ↔ x.val ∈
        (nsmulAddMonoidHom (α := W.tateShafarevich) (2 ^ (k+1))).range

/-- The conjectural input. Each nonzero class of order two has a
finite limit to its divisibility. The bound may depend on the class. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (x : W.tateShafarevich),
    (2 : ℕ) • x = 0 → x ≠ 0 →
      ∃ k : ℕ, ∀ y : W.tateShafarevich, (2 ^ k : ℕ) • y ≠ x

/-- Cancel a positive square, staying in the natural numbers. -/
lemma cancel_sq {n x : ℕ} (hn : n ≠ 0) (hs : IsSquare (x * (n * n))) : IsSquare x := by
  obtain ⟨y, hy⟩ := hs
  have hd : n ∣ y := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [pow_two, pow_two, ← hy]
    exact dvd_mul_left _ _
  obtain ⟨z, rfl⟩ := hd
  exact ⟨z, mul_right_cancel₀ (mul_ne_zero hn hn) (hy.trans (by ring))⟩

section Index

variable {A M : Type*} [AddCommGroup A] [AddCommGroup M]

/-- Multiplicativity of the index relative to the size of the kernel,
written without division. No finite generation is required. -/
lemma composition (f : M →+ A) (g : A →+ M) :
    (f.comp g).range.index * (Nat.card f.ker * Nat.card g.ker) =
      g.range.index * f.range.index * Nat.card (f.comp g).ker := by
  have hc : Nat.card (f.comp g).ker = Nat.card g.ker * Nat.card ↥(g.range ⊓ f.ker) := by
    have hk : g.ker ≤ (f.comp g).ker := by
      intro x hx
      change f (g x) = 0
      rw [AddMonoidHom.mem_ker.mp hx, map_zero]
    have h := AddSubgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hk
    rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left,
      AddSubgroup.relIndex_ker] at h
    change Nat.card g.ker * Nat.card ((f.ker.comap g).map g) = _ at h
    rw [AddSubgroup.map_comap_eq] at h
    exact h.symm
  have hf := AddSubgroup.relIndex_inf_mul_relIndex ⊥ g.range f.ker
  rw [bot_inf_eq, AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at hf
  have hg := AddSubgroup.relIndex_mul_index (show g.range ≤ g.range ⊔ f.ker from le_sup_left)
  rw [sup_comm, AddSubgroup.relIndex_sup_right, sup_comm] at hg
  rw [AddMonoidHom.range_comp, AddSubgroup.index_map, ← hf, ← hg, hc]
  ring

/-- Compute the index of the simultaneous map by first allowing
independent arguments, then imposing the diagonal. -/
lemma diagonal_index {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (p : A →+ U) (q : A →+ V) :
    (p.prod q).range.index = (p.ker ⊔ q.ker).index * (p.range.index * q.range.index) := by
  let v := p.prodMap q
  let δ := (AddMonoidHom.id A).prod (AddMonoidHom.id A)
  let w := (AddMonoidHom.id A).coprod (-AddMonoidHom.id A)
  have hw : Function.Surjective w := fun x => ⟨(x,0), by change x + -0 = x; simp⟩
  have he : δ.range ⊔ v.ker = (p.ker ⊔ q.ker).comap w := by
    ext ⟨x,y⟩
    change (x,y) ∈ δ.range ⊔ v.ker ↔ x + -y ∈ p.ker ⊔ q.ker
    constructor
    · intro h
      obtain ⟨_, ⟨t, rfl⟩, ⟨a,b⟩, hk, he⟩ := AddSubgroup.mem_sup.mp h
      change (t + a, t + b) = (x,y) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      change (p a, q b) = (0,0) at hk
      exact AddSubgroup.mem_sup.mpr ⟨a, (Prod.mk.inj hk).1, -b,
        q.ker.neg_mem (Prod.mk.inj hk).2, by abel⟩
    · intro h
      obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp h
      refine AddSubgroup.mem_sup.mpr ⟨_, ⟨x-a, rfl⟩, (a,-b), ?_, ?_⟩
      · change (p a, q (-b)) = (0,0)
        exact Prod.ext ha (q.ker.neg_mem hb)
      · change (x - a + a, x - a + -b) = (x,y)
        apply Prod.ext
        · exact sub_add_cancel _ _
        · change x - a + -b = y
          calc
            _ = x - (a + b) := by abel
            _ = y := by rw [e]; abel
  change (v.comp δ).range.index = _
  rw [AddMonoidHom.range_comp, AddSubgroup.index_map, he,
    AddSubgroup.index_comap_of_surjective _ hw]
  unfold v
  rw [AddMonoidHom.range_prodMap, AddSubgroup.index_prod]

lemma norm_square (u : A →+ A) (hu : ∀ x, u (u x) = x)
    (hpos : 0 < (nsmulAddMonoidHom (α := A) 2).range.index *
      Nat.card (nsmulAddMonoidHom (α := A) 2).ker)
    (hsq : IsSquare ((nsmulAddMonoidHom (α := A) 2).range.index *
      Nat.card (nsmulAddMonoidHom (α := A) 2).ker)) :
    let N := AddMonoidHom.id A + u
    let D := AddMonoidHom.id A - u
    IsSquare (N.range.relIndex D.ker * D.range.relIndex N.ker) := by
  intro N D
  have hN (x : A) : N x ∈ D.ker := by
    change (x + u x) - u (x + u x) = 0
    rw [map_add, hu, add_comm x, sub_self]
  have hD (x : A) : D x ∈ N.ker := by
    change (x - u x) + u (x - u x) = 0
    rw [map_sub, hu]; abel
  let p := N.codRestrict D.ker hN
  let q := D.codRestrict N.ker hD
  let g := p.prod q
  let f := D.ker.subtype.coprod N.ker.subtype
  have hg : g.range.index = (N.ker ⊔ D.ker).index *
      (N.range.relIndex D.ker * D.range.relIndex N.ker) := by
    have hp : p.ker = N.ker := by ext; exact Subtype.ext_iff
    have hq : q.ker = D.ker := by ext; exact Subtype.ext_iff
    have hpr : p.range = N.range.addSubgroupOf D.ker := by
      ext x
      exact ⟨fun ⟨a,e⟩ => ⟨a, congrArg Subtype.val e⟩, fun ⟨a,e⟩ => ⟨a, Subtype.ext e⟩⟩
    have hqr : q.range = D.range.addSubgroupOf N.ker := by
      ext x
      exact ⟨fun ⟨a,e⟩ => ⟨a, congrArg Subtype.val e⟩, fun ⟨a,e⟩ => ⟨a, Subtype.ext e⟩⟩
    unfold g
    rw [diagonal_index, hp, hq, hpr, hqr]
    rfl
  have hf : f.range = N.ker ⊔ D.ker := by
    rw [sup_comm]
    ext x
    rw [AddSubgroup.mem_sup]
    exact ⟨fun ⟨⟨a,b⟩, h⟩ => ⟨a, a.2, b, b.2, h⟩,
      fun ⟨a,ha,b,hb,h⟩ => ⟨(⟨a,ha⟩,⟨b,hb⟩), h⟩⟩
  have hfg : f.comp g = nsmulAddMonoidHom 2 := by
    ext x
    change x + u x + (x - u x) = (2 : ℕ) • x
    rw [two_smul]; abel
  have hb : ∀ a : A, a ∈ g.ker ↔ a ∈ D.ker ∧ a ∈ N.ker := by
    intro a
    change (p a, q a) = (0,0) ↔ _
    rw [Prod.mk.injEq, and_comm]
    exact and_congr Subtype.ext_iff Subtype.ext_iff
  have he : Nat.card f.ker = Nat.card g.ker := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨x.1.1, (hb _).mpr ⟨x.1.1.2, ?_⟩⟩
        invFun := fun x => ⟨(⟨x.1, ((hb _).mp x.2).1⟩, ⟨-x.1, N.ker.neg_mem ((hb _).mp x.2).2⟩),
          add_neg_cancel x.1⟩
        left_inv := ?_
        right_inv := fun _ => rfl }
    · have h : (x.1.1 : A) + x.1.2 = 0 := x.2
      rw [eq_neg_of_add_eq_zero_left h]
      exact N.ker.neg_mem x.1.2.2
    · intro x
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact Subtype.ext (eq_neg_of_add_eq_zero_right (show (x.1.1 : A) + x.1.2 = 0 from x.2)).symm
  let m := nsmulAddMonoidHom (α := A) 2
  have hi : (N.ker ⊔ D.ker).index ≠ 0 := by
    rw [← hf]
    exact ne_zero_of_dvd_ne_zero (Nat.pos_of_mul_pos_right hpos).ne'
      (AddSubgroup.index_dvd_of_le (by rw [← hfg, AddMonoidHom.range_comp]; exact AddSubgroup.map_le_range _ _))
  have ht : Nat.card m.ker ≠ 0 := (Nat.pos_of_mul_pos_left hpos).ne'
  have h := composition f g
  rw [hfg, hg, hf, he] at h
  apply cancel_sq (mul_ne_zero hi ht)
  convert hsq.mul (IsSquare.mul_self (Nat.card g.ker)) using 1 <;> try rfl
  change _ = m.range.index * Nat.card m.ker * _
  calc
    _ = (m.range.index * (Nat.card g.ker * Nat.card g.ker)) * Nat.card m.ker := by
      unfold m
      rw [h]
      ring
    _ = _ := by ring

end Index

section Pairing
variable {X : Type*} [AddCommGroup X]

/-- Split off a hyperbolic plane in the image of a pairing. Its
orthogonal complement has the same radical as the original group. -/
lemma cut_plane (b : X →+ X →+ ZMod 2) (alt : ∀ x, b x x = 0)
    (x y : X) (hne : b x y ≠ 0) :
    ∃ C : AddSubgroup X, Nat.card X = 4 * Nat.card C ∧
      ∃ c : C →+ C →+ ZMod 2, (∀ a, c a a = 0) ∧ Nat.card c.ker = Nat.card b.ker := by
  have sym (a z : X) : b a z = b z a := by
    have e := alt (a+z)
    simp only [map_add, AddMonoidHom.add_apply, alt, zero_add, add_zero] at e
    exact (eq_neg_of_add_eq_zero_right e).trans (ZMod.neg_eq_self_mod_two _)
  have hxy : b x y = 1 :=
    (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ hne
  let f := (b x).prod (b y)
  have hx : f x = (0,1) := Prod.ext (alt x) ((sym y x).trans hxy)
  have hy : f y = (1,0) := Prod.ext hxy (alt y)
  have hrep (w : ZMod 2 × ZMod 2) : ∃ t : X, f t = w ∧
      ∀ a : f.ker, b a.val t = 0 := by
    have he : w = (0,0) ∨ w = (0,1) ∨ w = (1,0) ∨ w = (1,1) :=
      (show ∀ z : ZMod 2 × ZMod 2, z = (0,0) ∨ z = (0,1) ∨ z = (1,0) ∨ z = (1,1) by decide) w
    have hax (a : f.ker) : b a.val x = 0 := (sym _ _).trans (congrArg Prod.fst a.2)
    have hay (a : f.ker) : b a.val y = 0 := (sym _ _).trans (congrArg Prod.snd a.2)
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨0, map_zero f, fun _ => map_zero _⟩
    · exact ⟨x,hx,hax⟩
    · exact ⟨y,hy,hay⟩
    · exact ⟨x+y, by rw [map_add,hx,hy]; decide,
        fun a => by rw [map_add,hax,hay,add_zero]⟩
  have hsur : Function.Surjective f := fun w => (hrep w).imp fun _ h => h.1
  refine ⟨f.ker, ?_, ?_⟩
  · have h := AddSubgroup.index_mul_card f.ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsur,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_prod,
      Nat.card_eq_fintype_card, ZMod.card] at h
    exact h.symm
  let c : f.ker →+ f.ker →+ ZMod 2 :=
    { toFun := fun a => (b a.val).comp f.ker.subtype
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hker (a : f.ker) : a ∈ c.ker ↔ a.val ∈ b.ker := by
    constructor
    · intro ha
      apply AddMonoidHom.mem_ker.mpr
      ext z
      obtain ⟨t,ht,hat⟩ := hrep (f z)
      have hm : z - t ∈ f.ker := by rw [AddMonoidHom.mem_ker,map_sub,ht,sub_self]
      have hz : b a.val (z - t) = 0 :=
        DFunLike.congr_fun (AddMonoidHom.mem_ker.mp ha) (⟨z-t,hm⟩ : f.ker)
      rw [map_sub, hat a, sub_zero] at hz
      exact hz
    · intro ha
      apply AddMonoidHom.mem_ker.mpr
      ext z
      exact DFunLike.congr_fun (AddMonoidHom.mem_ker.mp ha) (z : X)
  have hle : b.ker ≤ f.ker := by
    intro z hz
    change (b x z, b y z) = (0,0)
    rw [sym x, sym y, AddMonoidHom.mem_ker.mp hz]
    rfl
  refine ⟨c, fun a => alt a.val, Nat.card_congr ?_⟩
  exact
    { toFun := fun a => ⟨a.val.val, (hker a.val).mp a.2⟩
      invFun := fun a => ⟨⟨a.val, hle a.2⟩, (hker _).mpr a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The cardinal of a finite group times the cardinal of the radical
of an alternating pairing to F₂ is a square. -/
lemma alt_square {X : Type*} [AddCommGroup X] [Finite X] (b : X →+ X →+ ZMod 2) (alt : ∀ x, b x x = 0) :
    IsSquare (Nat.card X * Nat.card b.ker) := by
  by_cases h : ∀ x y, b x y = 0
  · have he : b.ker = ⊤ := by
      apply top_unique
      intro x _
      exact AddMonoidHom.mem_ker.mpr (AddMonoidHom.ext (h x))
    rw [he, Nat.card_congr AddSubgroup.topEquiv.toEquiv]
    exact IsSquare.mul_self _
  push Not at h
  obtain ⟨x,y,hne⟩ := h
  obtain ⟨C,hC,c,hc,he⟩ := cut_plane b alt x y hne
  have hi : Finite C := Subtype.finite
  have hlt : Nat.card C < Nat.card X := by
    have := Nat.card_pos (α := C)
    omega
  have ih := alt_square c hc
  rw [hC, ← he, mul_assoc]
  exact (show IsSquare (4 : ℕ) from ⟨2,rfl⟩).mul ih
termination_by Nat.card X

/-- An alternating pairing on each layer, with radical equal to the
next layer, transfers squareness back to the first layer. -/
lemma layers (T : AddSubgroup X) [Finite T] (V : ℕ → AddSubgroup X)
    (h0 : V 0 = T) (hd : Antitone V)
    (sep : ∀ x : T, (x : X) ≠ 0 → ∃ n, (x : X) ∉ V n)
    (pair : ∀ n : ℕ, ∃ b : V n →+ V n →+ ZMod 2,
      (∀ x, b x x = 0) ∧ (∀ x, b x = 0 ↔ x.val ∈ V (n+1))) :
    IsSquare (Nat.card T) := by
  classical
  have hle (n : ℕ) : V n ≤ T := h0 ▸ hd (Nat.zero_le n)
  have fin (n : ℕ) : Finite (V n) := Finite.of_injective
    (fun x : V n => (⟨x.val, hle n x.2⟩ : T)) (fun _ _ h => Subtype.ext (congrArg (fun z : T => (z : X)) h))
  have ex (x : T) : ∃ n : ℕ, (x : X) ∈ V n → (x : X) = 0 := by
    by_cases h : (x : X) = 0
    · exact ⟨0, fun _ => h⟩
    obtain ⟨n, hn⟩ := sep x h
    exact ⟨n, fun hx => (hn hx).elim⟩
  choose k hk using ex
  let := Fintype.ofFinite T
  let m := Finset.univ.sup k
  have hm : V m = ⊥ := by
    apply bot_unique
    intro a ha
    let x : T := ⟨a, hle m ha⟩
    have hkm : k x ≤ m := Finset.le_sup (f := k) (Finset.mem_univ x)
    exact hk x (hd hkm ha)
  have h : ∀ n : ℕ, IsSquare (Nat.card ↥(V n) * Nat.card ↥(V 0)) := by
    intro n
    induction n with
    | zero => exact IsSquare.mul_self _
    | succ n ih =>
      obtain ⟨b, hb, hr⟩ := pair n
      have : Finite (V n) := fin n
      have hs := alt_square b hb
      have he : Nat.card b.ker = Nat.card ↥(V (n+1)) := by
        apply Nat.card_congr
        exact
          { toFun := fun a => ⟨a.val.val, (hr _).mp a.2⟩
            invFun := fun a => ⟨⟨a.val, hd (Nat.le_succ n) a.2⟩, (hr _).mpr a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [he] at hs
      apply cancel_sq (Nat.card_pos (α := V n)).ne'
      convert hs.mul ih using 1 <;> first | rfl | ring
  have hs := h m
  rw [hm, h0, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, one_mul] at hs
  exact hs

end Pairing

/-- Transfer the square class from the corrected Selmer size, using
only the finite two-torsion in X and its successive layers of lifts. -/
lemma transfer {A X : Type*} [AddCommGroup A] [AddCommGroup X]
    (u : A →+ A) (hu : ∀ a, u (u a) = a)
    (h : let m := nsmulAddMonoidHom (α := A) 2
         let n := m.range.index * Nat.card m.ker * Nat.card (nsmulAddMonoidHom (α := X) 2).ker
         0 < n ∧ IsSquare n)
    (pair : ∀ k : ℕ,
      let V := (nsmulAddMonoidHom (α := X) 2).ker ⊓
        (nsmulAddMonoidHom (α := X) (2 ^ k)).range
      ∃ b : V →+ V →+ ZMod 2, (∀ x, b x x = 0) ∧
        ∀ x, b x = 0 ↔ x.val ∈ (nsmulAddMonoidHom (α := X) (2 ^ (k+1))).range)
    (sep : ∀ x : X, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ k : ℕ, ∀ y : X, (2 ^ k : ℕ) • y ≠ x) :
    let N := AddMonoidHom.id A + u
    let D := AddMonoidHom.id A - u
    IsSquare (N.range.relIndex D.ker * D.range.relIndex N.ker) := by
  let T := (nsmulAddMonoidHom (α := X) 2).ker
  let U (k : ℕ) := (nsmulAddMonoidHom (α := X) (2 ^ k)).range
  let V := fun k => T ⊓ U k
  have ht : 0 < Nat.card T := Nat.pos_of_mul_pos_left h.1
  have : Finite T := (Nat.card_pos_iff.mp ht).2
  have hs : IsSquare (Nat.card T) := by
    apply layers T V
    · apply le_antisymm inf_le_left
      exact fun x hx => ⟨hx, x, by change (2 ^ 0 : ℕ) • x = x; simp⟩
    · intro i j hij
      apply inf_le_inf_left
      rintro _ ⟨y, rfl⟩
      refine ⟨(2 ^ (j-i) : ℕ) • y, ?_⟩
      change (2 ^ i : ℕ) • _ = (2 ^ j : ℕ) • y
      rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hij]
    · intro x hx
      obtain ⟨k,hk⟩ := sep x.val x.2 hx
      exact ⟨k, fun ⟨_, y, e⟩ => hk y e⟩
    · intro k
      obtain ⟨b,hb,he⟩ := pair k
      exact ⟨b,hb,fun x => (he x).trans ⟨fun hx => ⟨x.2.1,hx⟩, fun hx => hx.2⟩⟩
  apply norm_square u hu (Nat.pos_of_mul_pos_right h.1)
  apply cancel_sq ht.ne'
  rw [← mul_assoc]
  exact h.2.mul hs

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1.H3 := by
  intro hp hb hd K _ _ E _
  obtain ⟨S, hS, h⟩ := hp K E
  refine ⟨S, hS, ?_⟩
  intro F _ _ _ _ _ hreal hsplit σ hn
  have : (E⁄F).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map E (algebraMap K F)).IsElliptic
  obtain ⟨τ, _, gen⟩ := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1.quadratic_generator
    (K := K) (F := F)
  have hs : σ * σ = 1 := by
    by_contra he
    have h' := (gen (σ * σ) he).trans (gen σ hn).symm
    exact hn (mul_left_cancel (show σ * σ = σ * 1 by rw [h', mul_one]))
  let u := Point.map (W' := E) σ.toAlgHom
  have hu (P : (E⁄F).Point) : u (u P) = P := by
    unfold u
    rw [Point.map_map]
    change Point.map (W' := E) (σ * σ).toAlgHom P = P
    rw [hs]
    cases P <;> rfl
  exact transfer (X := (E⁄F).tateShafarevich) u hu (h F hreal hsplit)
    (hb F (E⁄F)) (hd F (E⁄F))

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H3_R1
