import OMAStatements.S_mo_390918

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_390918

universe u
noncomputable section
namespace OMA.MO390918

abbrev NoMinimum : Prop :=
  ¬ ∀ (K : Type u) [Field K], ∃ Y : Scheme.{u}, ModelOf K Y ∧
    ∀ X : Scheme.{u}, ModelOf K X → FundamentalGroupSurjects X Y

def turn {C : Type*} [Category* C] {U : C} (s : U ⟶ U) : ℕ → (U ⟶ U)
  | 0 => 𝟙 U
  | n + 1 => turn s n ≫ s

lemma map_turn {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {U : C} (s : U ⟶ U) (n : ℕ) : F.map (turn s n) = turn (F.map s) n := by
  induction n with
  | zero => exact F.map_id U
  | succ n ih => rw [turn, turn, F.map_comp, ih]

def Witness (Y : Scheme.{u}) (p : ℕ) : Prop :=
  ∃ (U W : FiniteEtaleCovers Y) (s : U ⟶ U) (f g : W ⟶ U) (j : Fin p → (U ⟶ W)),
      (∀ r : U ⟶ U, s ≫ r ≠ r) ∧ (∀ i, j i ≫ f = 𝟙 U) ∧
      turn s p = 𝟙 U ∧ (∀ i, j i ≫ g = turn s i.val) ∧
      Nonempty (IsLimit (BinaryFan.mk f g)) ∧
      Nonempty (IsColimit (Cofan.mk W (fun i : Fin p ↦ j i)))

lemma transfer {X Y : Scheme.{u}} {p : ℕ} (h : FundamentalGroupSurjects X Y) :
    Witness Y p → Witness X p := by
  obtain ⟨F, h₁, h₂, h₃, h₄⟩ := h
  rintro ⟨U, W, s, f, g, j, hs, hj, ht, he, ⟨hf⟩, ⟨hg⟩⟩
  refine ⟨F.obj U, F.obj W, F.map s, F.map f, F.map g, fun i ↦ F.map (j i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨r, rfl⟩ := F.map_surjective (X := U) (Y := U) r
    rw [← F.map_comp]
    exact fun h ↦ hs r (F.map_injective h)
  · intro i
    rw [← F.map_comp, hj, F.map_id]
  · rw [← map_turn, ht, F.map_id]
  · intro i
    rw [← F.map_comp, he, map_turn]
  · exact ⟨(isLimitMapConeBinaryFanEquiv F f g) (isLimitOfPreserves F hf)⟩
  · exact ⟨isColimitCofanMkObjOfIsColimit F (fun _ : Fin p ↦ U) j hg⟩

namespace Radicals

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω]

def RootsFixed (E Ω : Type u) [Field E] [Field Ω] [Algebra E Ω] : Prop :=
  ∀ (σ : Gal(Ω/E)) (z : Ω) (p : ℕ), p.Prime → z ^ p = 1 → σ z = z

lemma quotient_pow {σ : Gal(Ω/E)} {x : Ω} (hx : x ≠ 0) {p : ℕ}
    (h : σ (x ^ p) = x ^ p) : (σ x / x) ^ p = 1 := by
  rw [div_pow, ← map_pow, h, div_self (pow_ne_zero p hx)]

lemma act_pow (hr : RootsFixed E Ω) {σ : Gal(Ω/E)} {x : Ω} (hx : x ≠ 0)
    {p : ℕ} (hp : p.Prime) (h : σ (x ^ p) = x ^ p) (n : ℕ) :
    (σ ^ n) x = (σ x / x) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow,
      hr _ _ _ hp (quotient_pow hx h), pow_succ, mul_assoc, div_mul_cancel₀ _ hx]

lemma act_full (hr : RootsFixed E Ω) {σ : Gal(Ω/E)} {x : Ω}
    {p : ℕ} (hp : p.Prime) (h : σ (x ^ p) = x ^ p) : (σ ^ p) x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [act_pow hr hx hp h, quotient_pow hx h, one_mul]

lemma primitive {σ : Gal(Ω/E)} {x : Ω} {p : ℕ} (hp : p.Prime)
    (h : σ (x ^ p) = x ^ p) (hm : σ x ≠ x) : IsPrimitiveRoot (σ x / x) p := by
  have hx : x ≠ 0 := by rintro rfl; simp at hm
  apply IsPrimitiveRoot.iff_orderOf.mpr
  refine ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (quotient_pow hx h))).resolve_left ?_
  intro he
  exact hm ((div_eq_one_iff_eq hx).mp (orderOf_eq_one_iff.mp he))

lemma move_pow (hr : RootsFixed E Ω) {σ : Gal(Ω/E)} {x : Ω}
    {p n : ℕ} (hp : p.Prime) (h : σ (x ^ p) = x ^ p) (hm : σ x ≠ x)
    (hn : ¬ p ∣ n) : (σ ^ n) x ≠ x := by
  have hx : x ≠ 0 := by rintro rfl; simp at hm
  rw [act_pow hr hx hp h]
  intro he
  exact hn ((primitive hp h hm).dvd_of_pow_eq_one n
    (mul_right_cancel₀ hx (he.trans (one_mul x).symm)))

lemma match_action (hr : RootsFixed E Ω) {σ τ : Gal(Ω/E)} {x : Ω}
    {p : ℕ} (hp : p.Prime) (hσ : σ (x ^ p) = x ^ p) (hτ : τ (x ^ p) = x ^ p)
    (hm : τ x ≠ x) : ∃ n : ℕ, (τ ^ n) x = σ x := by
  have hx : x ≠ 0 := by rintro rfl; simp at hm
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n, _, hn⟩ := (primitive hp hτ hm).eq_pow_of_pow_eq_one (quotient_pow hx hσ)
  exact ⟨n, by rw [act_pow hr hx hp hτ, hn, div_mul_cancel₀ _ hx]⟩

lemma fixed_pow {τ : Gal(Ω/E)} {x : Ω} (h : τ x = x) (n : ℕ) :
    (τ ^ n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

lemma fixed_closed [Algebra.IsIntegral E Ω] (x : Ω) :
    IsClosed {σ : Gal(Ω/E) | σ x = x} :=
  (MulAction.stabilizer Gal(Ω/E) x).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral x)

lemma moving_closed [Algebra.IsIntegral E Ω] (x : Ω) :
    IsClosed {σ : Gal(Ω/E) | σ x ≠ x} :=
  (stabilizer_isOpen_of_isIntegral (K := E) x).isClosed_compl

theorem correct [Algebra.IsIntegral E Ω] (hr : RootsFixed E Ω)
    {G : Subgroup Gal(Ω/E)} (hc : IsCompact (G : Set Gal(Ω/E))) {p : ℕ} (hp : p.Prime)
    {d : Ω} (hd : ∃ σ ∈ G, σ d ≠ d) (S : Set Ω)
    (hroot : ∀ σ ∈ G, ∀ x ∈ S, σ (x ^ p) = x ^ p)
    (hind : ∀ x ∈ S, (∀ σ ∈ G, σ x = x) ∨
      ∃ τ ∈ G, τ d = d ∧ τ x ≠ x ∧ ∀ y ∈ S, y ≠ x → τ y = y) :
    ∃ σ ∈ G, σ d ≠ d ∧ ∀ x ∈ S, σ x = x := by
  classical
  have hf (t : Finset S) : ∃ σ ∈ G, σ d ≠ d ∧ ∀ x ∈ t, σ x = (x : Ω) := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨σ, hσ, hm⟩ := hd
      exact ⟨σ, hσ, hm, by simp⟩
    | @insert x t hxt ih =>
      obtain ⟨σ, hσ, hm, hfix⟩ := ih
      rcases hind x x.property with h | ⟨τ, hτ, hτd, hτx, hτo⟩
      · exact ⟨σ, hσ, hm, by simpa only [Finset.forall_mem_insert] using And.intro (h σ hσ) hfix⟩
      obtain ⟨n, hn⟩ := match_action hr hp (hroot σ hσ x x.property)
        (hroot τ hτ x x.property) hτx
      refine ⟨(τ ^ n)⁻¹ * σ, G.mul_mem (G.inv_mem (G.pow_mem hτ n)) hσ, ?_, ?_⟩
      · intro hd'
        apply hm
        rw [AlgEquiv.mul_apply] at hd'
        exact ((τ ^ n).symm_apply_eq.mp hd').trans (fixed_pow hτd n)
      · rw [Finset.forall_mem_insert]
        refine ⟨?_, fun y hy ↦ ?_⟩
        · exact (τ ^ n).symm_apply_eq.mpr hn.symm
        · apply (τ ^ n).symm_apply_eq.mpr
          have hne : (y : Ω) ≠ x := fun he ↦ hxt ((show y = x from Subtype.ext he) ▸ hy)
          exact (hfix y hy).trans (fixed_pow (hτo y y.property hne) n).symm
  have hc' := hc.inter_right (moving_closed d)
  obtain ⟨σ, ⟨hσ, hm⟩, h⟩ := hc'.inter_iInter_nonempty
    (fun x : S ↦ {σ : Gal(Ω/E) | σ x = (x : Ω)}) (fun x ↦ fixed_closed (x : Ω))
    (fun t ↦ by
      obtain ⟨σ, hσ, hm, h⟩ := hf t
      exact ⟨σ, ⟨hσ, hm⟩, Set.mem_iInter₂.mpr h⟩)
  exact ⟨σ, hσ, hm, fun x hx ↦ Set.mem_iInter.mp h ⟨x, hx⟩⟩

structure Tower (E Ω : Type u) [Field E] [Field Ω] [Algebra E Ω] where
  K : ℕ → IntermediateField E Ω
  S : ℕ → ℕ → Set Ω
  start : K 0 = ⊥
  step (n : ℕ) : K (n + 1) = IntermediateField.adjoin E (K n ∪ S n 2 ∪ S n 3 : Set Ω)
  root (n p : ℕ) (x : Ω) : x ∈ S n p → x ^ p ∈ K n

namespace Tower

variable (T : Tower E Ω)

lemma mono : Monotone T.K := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [T.step]
  exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl hx))

lemma fixed_next {n : ℕ} {σ : Gal(Ω/E)} (hσ : σ ∈ (T.K n).fixingSubgroup)
    (h₂ : ∀ x ∈ T.S n 2, σ x = x) (h₃ : ∀ x ∈ T.S n 3, σ x = x) :
    σ ∈ (T.K (n + 1)).fixingSubgroup := by
  rw [T.step, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  refine IntermediateField.adjoin_induction E (p := fun y _ ↦ σ y = y) ?_ σ.commutes
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb])
    (fun a _ ha ↦ by rw [map_inv₀, ha]) (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb]) hx
  rintro y ((hy | hy) | hy)
  · exact ((T.K n).mem_fixingSubgroup_iff _).mp hσ y hy
  · exact h₂ y hy
  · exact h₃ y hy

lemma advance (hr : RootsFixed E Ω) {p : ℕ} (hp : p = 2 ∨ p = 3)
    {d : Ω} (hd : d ^ p ∈ T.K 0) {n : ℕ} {G : Subgroup Gal(Ω/E)}
    {σ : Gal(Ω/E)} (hσ : σ ∈ G ⊓ (T.K n).fixingSubgroup) (hm : σ d ≠ d)
    (hs : ∀ x ∈ T.S n p, σ x = x) :
    ∃ τ ∈ G ⊓ (T.K (n + 1)).fixingSubgroup, τ d ≠ d := by
  have hfix := ((T.K n).mem_fixingSubgroup_iff _).mp hσ.2
  have hdp := hfix _ (T.mono (Nat.zero_le n) hd)
  have hq {q : ℕ} (h : q.Prime) : ∀ x ∈ T.S n q, (σ ^ q) x = x :=
    fun x hx ↦ act_full hr h (hfix _ (T.root n q x hx))
  rcases hp with rfl | rfl
  · exact ⟨σ ^ 3, ⟨G.pow_mem hσ.1 _, T.fixed_next
      ((T.K n).fixingSubgroup.pow_mem hσ.2 _) (fun x hx ↦ fixed_pow (hs x hx) _)
      (hq (by decide))⟩, move_pow hr (by decide) hdp hm (by decide)⟩
  · exact ⟨σ ^ 2, ⟨G.pow_mem hσ.1 _, T.fixed_next
      ((T.K n).fixingSubgroup.pow_mem hσ.2 _) (hq (by decide))
      (fun x hx ↦ fixed_pow (hs x hx) _)⟩, move_pow hr (by decide) hdp hm (by decide)⟩

lemma control (hr : RootsFixed E Ω) {p : ℕ} (hp : p = 2 ∨ p = 3)
    {d : Ω} (hd : d ^ p ∈ T.K 0) {H : Subgroup Gal(Ω/E)}
    (hm : ∃ σ ∈ H, σ d ≠ d) (n : ℕ)
    (hs : ∀ m < n, ∀ σ ∈ H ⊓ (T.K m).fixingSubgroup, ∀ x ∈ T.S m p, σ x = x) :
    ∃ σ ∈ H ⊓ (T.K n).fixingSubgroup, σ d ≠ d := by
  induction n with
  | zero => simpa only [T.start, IntermediateField.fixingSubgroup_bot, inf_top_eq] using hm
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := ih (fun m lt ↦ hs m (Nat.lt_succ_of_lt lt))
    exact T.advance hr hp hd hσ h (hs n (Nat.lt_succ_self n) σ hσ)

def Controls (G : Subgroup Gal(Ω/E)) (p : ℕ) (d : Ω) : Prop :=
  ∀ n, ∀ x ∈ T.S n p,
    (∀ σ ∈ G ⊓ (T.K n).fixingSubgroup, σ x = x) ∨
    ∃ (H : Subgroup Gal(Ω/E)) (r : Ω),
      H ≤ G ∧ r ^ p ∈ T.K 0 ∧ (∃ σ ∈ H, σ r ≠ r) ∧
      (∀ m < n, ∀ σ ∈ H ⊓ (T.K m).fixingSubgroup, ∀ y ∈ T.S m p, σ y = y) ∧
      (∀ σ ∈ H ⊓ (T.K n).fixingSubgroup, σ r ≠ r → σ d = d ∧ σ x ≠ x ∧
        ∀ y ∈ T.S n p, y ≠ x → σ y = y)

lemma invariant [IsGalois E Ω] (hr : RootsFixed E Ω) {p : ℕ} (hp : p = 2 ∨ p = 3)
    {d : Ω} (hd : d ^ p ∈ T.K 0) {G : Subgroup Gal(Ω/E)}
    (hc : IsClosed (G : Set Gal(Ω/E))) (hm : ∃ σ ∈ G, σ d ≠ d) (ht : T.Controls G p d)
    (n : ℕ) : ∃ σ ∈ G ⊓ (T.K n).fixingSubgroup, σ d ≠ d := by
  induction n with
  | zero => simpa only [T.start, IntermediateField.fixingSubgroup_bot, inf_top_eq] using hm
  | succ n ih =>
    have hcomp : IsCompact (↑(G ⊓ (T.K n).fixingSubgroup) : Set Gal(Ω/E)) :=
      (hc.inter (InfiniteGalois.fixingSubgroup_isClosed (T.K n))).isCompact
    have hpp : p.Prime := by rcases hp with rfl | rfl <;> decide
    have hroot : ∀ σ ∈ G ⊓ (T.K n).fixingSubgroup, ∀ x ∈ T.S n p, σ (x ^ p) = x ^ p :=
      fun σ hσ x hx ↦ ((T.K n).mem_fixingSubgroup_iff _).mp hσ.2 _ (T.root n p x hx)
    suffices ∃ σ ∈ G ⊓ (T.K n).fixingSubgroup, σ d ≠ d ∧ ∀ x ∈ T.S n p, σ x = x by
      obtain ⟨σ, hσ, h, hs⟩ := this
      exact T.advance hr hp hd hσ h hs
    apply correct hr hcomp hpp ih (T.S n p) hroot
    intro x hx
    rcases ht n x hx with h | ⟨H, r, le, hrp, hmr, hprev, hnow⟩
    · exact Or.inl h
    obtain ⟨τ, hτ, h⟩ := T.control hr hp hrp hmr n hprev
    exact Or.inr ⟨τ, ⟨le hτ.1, hτ.2⟩, hnow τ hτ h⟩

def total : Subfield Ω := ⨆ n, (T.K n).toSubfield

lemma mem_total {x : Ω} : x ∈ T.total ↔ ∃ n, x ∈ T.K n :=
  Subfield.mem_iSup_of_directed (S := fun n ↦ (T.K n).toSubfield)
    (fun i j ↦ ⟨max i j, T.mono (le_max_left _ _), T.mono (le_max_right _ _)⟩)

lemma no_root [IsGalois E Ω] (hr : RootsFixed E Ω) {p : ℕ} (hp : p = 2 ∨ p = 3)
    {d : Ω} (hd : d ^ p ∈ T.K 0) {G : Subgroup Gal(Ω/E)}
    (hc : IsClosed (G : Set Gal(Ω/E))) (hm : ∃ σ ∈ G, σ d ≠ d) (ht : T.Controls G p d) :
    ¬ ∃ x ∈ T.total, x ^ p = d ^ p := by
  rintro ⟨x, hx, he⟩
  obtain ⟨n, hx⟩ := T.mem_total.mp hx
  obtain ⟨σ, hσ, h⟩ := T.invariant hr hp hd hc hm ht n
  have hd0 : d ≠ 0 := by rintro rfl; simp at h
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hx0 : x ≠ 0 := fun h' ↦ pow_ne_zero p hd0 (by rw [← he, h', zero_pow hpp.ne_zero])
  have hζ : (d / x) ^ p = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hd0)]
  have hxσ := ((T.K n).mem_fixingSubgroup_iff σ).mp hσ.2 x hx
  apply h
  calc
    σ d = σ (d / x * x) := by rw [div_mul_cancel₀ _ hx0]
    _ = d := by rw [map_mul, hr _ _ _ hpp hζ, hxσ, div_mul_cancel₀ _ hx0]

end Tower

end Radicals

namespace Radicals

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω]

lemma eval_closed [Algebra.IsIntegral E Ω] (x : Ω) (P : Ω → Prop) :
    IsClosed {σ : Gal(Ω/E) | P (σ x)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨(fun τ ↦ σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer Gal(Ω/E) x : Set Gal(Ω/E)),
    ?_, (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const_mul _), ?_⟩
  · intro τ hτ h
    change σ.symm (τ x) = x at hτ
    apply hσ
    change P (σ x)
    rw [← σ.symm_apply_eq.mp hτ]
    exact h
  · change σ.symm (σ x) = x
    simp

structure Point (Ω : Type u) [Field Ω] where
  B : Subring Ω
  Q : AddSubgroup Ω
  sub : (Q : Set Ω) ⊆ B
  mul : ∀ x ∈ B, ∀ y ∈ Q, x * y ∈ Q
  prime : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ Q → x ∈ Q ∨ y ∈ Q
  proper : (1 : Ω) ∉ Q
  closed : ∀ x : Ω, ∀ p : ℕ, 0 < p → x ^ p ∈ B → x ∈ B
  roots : ∀ x : Ω, ∀ p : ℕ, 0 < p → x ^ p = 1 → x ≠ 1 → (x - 1)⁻¹ ∈ B

namespace Point

variable (P : Point Ω)

def Congr (σ : Gal(Ω/E)) : Prop := ∀ x ∈ P.B, σ x - x ∈ P.Q

lemma congr_mul {σ τ : Gal(Ω/E)} (hs : P.Congr σ) (ht : P.Congr τ) :
    P.Congr (σ * τ) := by
  intro x hx
  have hy : τ x ∈ P.B := by simpa using P.B.add_mem (P.sub (ht _ hx)) hx
  rw [AlgEquiv.mul_apply]
  simpa using P.Q.add_mem (hs _ hy) (ht _ hx)

def inertia (E : Type u) [Field E] [Algebra E Ω] : Subgroup Gal(Ω/E) where
  carrier := {σ | P.Congr σ ∧ P.Congr σ⁻¹}
  one_mem' := by
    change P.Congr (1 : Gal(Ω/E)) ∧ P.Congr (1 : Gal(Ω/E))⁻¹
    rw [inv_one]; simp [Congr]
  mul_mem' := fun h g ↦ ⟨P.congr_mul h.1 g.1, by rw [mul_inv_rev]; exact P.congr_mul g.2 h.2⟩
  inv_mem' := fun h ↦ ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma inertia_closed [Algebra.IsIntegral E Ω] :
    IsClosed (P.inertia E : Set Gal(Ω/E)) := by
  have hc : IsClosed {σ : Gal(Ω/E) | P.Congr σ} := by
    simp only [Congr, Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      eval_closed x (fun z ↦ z - x ∈ P.Q)
  exact hc.inter (hc.preimage continuous_inv)

def Good (x : Ω) : Prop := x ∈ P.B ∧ x ∉ P.Q

def UnitAt (x : Ω) : Prop := ∃ d : Ω, P.Good d ∧ P.Good (d * x)

lemma one_good : P.Good 1 := ⟨P.B.one_mem, P.proper⟩

lemma good_mul {x y : Ω} (hx : P.Good x) (hy : P.Good y) : P.Good (x * y) :=
  ⟨P.B.mul_mem hx.1 hy.1, fun h ↦ (P.prime x hx.1 y hy.1 h).elim hx.2 hy.2⟩

lemma good_pow {x : Ω} (hx : P.Good x) (p : ℕ) : P.Good (x ^ p) := by
  induction p with
  | zero => simpa using P.one_good
  | succ p ih => rw [pow_succ]; exact P.good_mul ih hx

lemma good_ne {x : Ω} (hx : P.Good x) : x ≠ 0 := by
  rintro rfl
  exact hx.2 P.Q.zero_mem

lemma good_of_pow {x : Ω} {p : ℕ} (hp : 0 < p) (hx : P.Good (x ^ p)) : P.Good x := by
  have h := P.closed x p hp hx.1
  refine ⟨h, fun he ↦ hx.2 ?_⟩
  rw [← Nat.sub_add_cancel hp, pow_succ]
  exact P.mul _ (P.B.pow_mem h _) _ he
lemma unit_ne {x : Ω} (hx : P.UnitAt x) : x ≠ 0 := by
  obtain ⟨d, _, hd⟩ := hx
  exact right_ne_zero_of_mul (P.good_ne hd)

lemma unit_pow {x : Ω} (hx : P.UnitAt x) (p : ℕ) : P.UnitAt (x ^ p) := by
  obtain ⟨d, hd, h⟩ := hx
  exact ⟨d ^ p, P.good_pow hd p, by rw [← mul_pow]; exact P.good_pow h p⟩

lemma unit_of_pow {x : Ω} {p : ℕ} (hp : 0 < p) (hx : P.UnitAt (x ^ p)) :
    P.UnitAt x := by
  obtain ⟨d, hd, h⟩ := hx
  refine ⟨d, hd, P.good_of_pow hp ?_⟩
  rw [mul_pow, ← Nat.sub_add_cancel hp, pow_succ d, mul_assoc, Nat.sub_add_cancel hp]
  exact P.good_mul (P.good_pow hd _) h

lemma fixed_of_unit {σ : Gal(Ω/E)} (hσ : σ ∈ P.inertia E) {p : ℕ} (hp : 0 < p)
    {x : Ω} (hx : P.UnitAt (x ^ p)) (he : σ (x ^ p) = x ^ p) : σ x = x := by
  have hx' := P.unit_of_pow hp hx
  have hx0 := P.unit_ne hx'
  obtain ⟨d, hd, h⟩ := hx'
  by_contra hne
  have hz : (σ x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hx0)]
  have hi := P.roots _ _ hp hz (mt (div_eq_one_iff_eq hx0).mp hne)
  have hmul : σ d * (d * x) * (σ x / x - 1) ∈ P.Q := by
    convert P.Q.sub_mem (P.mul _ hd.1 _ (hσ.1 _ h.1)) (P.mul _ h.1 _ (hσ.1 _ hd.1)) using 1
    rw [map_mul]
    field_simp
    ring
  have hc := P.mul _ hi _ hmul
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (mt
    (div_eq_one_iff_eq hx0).mp hne)), mul_one] at hc
  have hs : P.Good (σ d) := by
    refine ⟨by simpa using P.B.add_mem (P.sub (hσ.1 _ hd.1)) hd.1, fun h' ↦ hd.2 ?_⟩
    simpa using P.Q.sub_mem h' (hσ.1 _ hd.1)
  exact (P.good_mul hs h).2 hc

lemma fixed_of_scaled {σ : Gal(Ω/E)} (hσ : σ ∈ P.inertia E) {p : ℕ} (hp : 0 < p)
    {x z : Ω} (hz : z ≠ 0) (hs : σ z = z)
    (hx : P.UnitAt (x ^ p * z ^ p)) (he : σ (x ^ p) = x ^ p) : σ x = x := by
  rw [← mul_pow] at hx
  have h := P.fixed_of_unit hσ hp hx (by rw [mul_pow, map_mul, he, map_pow, hs])
  rw [map_mul, hs] at h
  exact mul_right_cancel₀ hz h

lemma moved_of_same_order {σ : Gal(Ω/E)} (hσ : σ ∈ P.inertia E) {p : ℕ} (hp : 0 < p)
    {x r : Ω} (hu : P.UnitAt (x ^ p / r ^ p)) (he : σ (x ^ p) = x ^ p)
    (hr : σ (r ^ p) = r ^ p) (hm : σ r ≠ r) : σ x ≠ x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact P.unit_ne hu (by simp [zero_pow hp.ne'])
  rw [← div_pow] at hu
  have h := P.fixed_of_unit hσ hp hu (by rw [div_pow, map_div₀, he, hr])
  intro hh
  rw [map_div₀, hh, div_eq_mul_inv, div_eq_mul_inv] at h
  exact hm (inv_injective (mul_left_cancel₀ hx h))

end Point

end Radicals

namespace Radicals.Tower

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] (T : Tower E Ω)
  (P : Point Ω) (C : Subfield Ω) (p : ℕ) (d : Ω)

def Silent (n : ℕ) (x : Ω) : Prop :=
  x ∈ C ∨ ∃ z : Ω, (z ∈ T.K n ∨ z ∈ C) ∧ z ≠ 0 ∧ P.UnitAt (x ^ p * z ^ p)

def Fresh (n : ℕ) (x : Ω) : Prop :=
  ∃ (D : Point Ω) (r : Ω), r ^ p ∈ T.K 0 ∧
    (∃ σ ∈ (P.inertia E ⊓ (IntermediateField.adjoin E (C : Set Ω)).fixingSubgroup) ⊓ D.inertia E, σ r ≠ r) ∧
    D.UnitAt (d ^ p) ∧ D.UnitAt (x ^ p / r ^ p) ∧
    ∀ m ≤ n, ∀ y ∈ T.S m p, (m = n → y ≠ x) →
      T.Silent P C p m y ∨ D.UnitAt (y ^ p)

lemma silent_fixed (hp : 0 < p) {n : ℕ} {x : Ω} (hx : x ∈ T.S n p)
    (hs : T.Silent P C p n x) {σ : Gal(Ω/E)}
    (hσ : σ ∈ (P.inertia E ⊓ (IntermediateField.adjoin E (C : Set Ω)).fixingSubgroup) ⊓ (T.K n).fixingSubgroup) :
    σ x = x := by
  rcases hs with h | ⟨z, hz, hn, hu⟩
  · exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ.1.2 x
      (IntermediateField.subset_adjoin E _ h)
  have hf := ((T.K n).mem_fixingSubgroup_iff σ).mp hσ.2
  have hfix : σ z = z := hz.elim (hf _) fun h ↦
    (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ.1.2 z
      (IntermediateField.subset_adjoin E _ h)
  exact P.fixed_of_scaled hσ.1.1 hp hn hfix hu (hf _ (T.root n p x hx))

lemma controls_of_fresh (hp : 0 < p) (hd : d ^ p ∈ T.K 0)
    (hf : ∀ n, ∀ x ∈ T.S n p, T.Silent P C p n x ∨ T.Fresh P C p d n x) :
    T.Controls (P.inertia E ⊓ (IntermediateField.adjoin E (C : Set Ω)).fixingSubgroup) p d := by
  intro n x hx
  rcases hf n x hx with h | ⟨D, r, hr, hm, hdD, hxD, ho⟩
  · exact Or.inl fun _ hσ ↦ T.silent_fixed P C p hp hx h hσ
  let H := (P.inertia E ⊓ (IntermediateField.adjoin E (C : Set Ω)).fixingSubgroup) ⊓ D.inertia E
  have fix (m : ℕ) (hmn : m ≤ n) (σ : Gal(Ω/E))
      (hσ : σ ∈ H ⊓ (T.K m).fixingSubgroup) (y : Ω) (hy : y ∈ T.S m p)
      (hne : m = n → y ≠ x) : σ y = y := by
    rcases ho m hmn y hy hne with hs | hu
    · exact T.silent_fixed P C p hp hy hs ⟨hσ.1.1, hσ.2⟩
    exact D.fixed_of_unit hσ.1.2 hp hu
      (((T.K m).mem_fixingSubgroup_iff σ).mp hσ.2 _ (T.root m p y hy))
  refine Or.inr ⟨H, r, inf_le_left, hr, hm, ?_, ?_⟩
  · exact fun m lt σ hσ y hy ↦ fix m lt.le σ hσ y hy (fun h ↦ (lt.ne h).elim)
  · intro σ hσ hne
    have hs := ((T.K n).mem_fixingSubgroup_iff σ).mp hσ.2
    exact ⟨D.fixed_of_unit hσ.1.2 hp hdD (hs _ (T.mono (Nat.zero_le _) hd)),
      D.moved_of_same_order hσ.1.2 hp hxD (hs _ (T.root n p x hx))
        (hs _ (T.mono (Nat.zero_le _) hr)) hne,
      fun y hy h ↦ fix n le_rfl σ hσ y hy (fun _ ↦ h)⟩

theorem obstruction [IsGalois E Ω] (hr : RootsFixed E Ω) (hp : p = 2 ∨ p = 3)
    (hd : d ^ p ∈ T.K 0) (hm : ∃ σ ∈ P.inertia E ⊓ (IntermediateField.adjoin E (C : Set Ω)).fixingSubgroup, σ d ≠ d)
    (hf : ∀ n, ∀ x ∈ T.S n p, T.Silent P C p n x ∨ T.Fresh P C p d n x) :
    ¬ ∃ x ∈ T.total, x ^ p = d ^ p := by
  have hp' : 0 < p := by omega
  exact T.no_root hr hp hd (P.inertia_closed.inter (InfiniteGalois.fixingSubgroup_isClosed
    (IntermediateField.adjoin E (C : Set Ω))))
    hm (T.controls_of_fresh P C p d hp' hd hf)

end Radicals.Tower
namespace Forcing

open IsLocalRing

variable {K : Type u} [Field K]

structure Order (K : Type u) [Field K] where
  v : K → ℚ
  mul (x y : K) : x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  sum (x : K) : x ≠ 0 → 1 + x ≠ 0 → min 0 (v x) ≤ v (1 + x)
  pole (x : K) : x ≠ 0 → v x < 0 → v (1 + x) = v x

namespace Order

variable (D : Order K)

lemma one : D.v 1 = 0 := by
  simpa using D.mul 1 1 one_ne_zero one_ne_zero

lemma inv {x : K} (hx : x ≠ 0) : D.v x⁻¹ = -D.v x := by
  have he := D.mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, D.one] at he
  linarith

lemma div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D.v (x / y) = D.v x - D.v y := by
  rw [div_eq_mul_inv, D.mul x y⁻¹ hx (inv_ne_zero hy), D.inv hy, sub_eq_add_neg]

lemma pow {x : K} (hx : x ≠ 0) (n : ℕ) : D.v (x ^ n) = n • D.v x := by
  induction n with
  | zero => simp [D.one]
  | succ n ih => rw [pow_succ, D.mul _ _ (pow_ne_zero n hx) hx, ih, succ_nsmul]

lemma shift {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (n : ℕ) :
    D.v (x ^ n * y) = n • D.v x + D.v y := by
  rw [D.mul _ _ (pow_ne_zero _ hx) hy, D.pow hx]

lemma neg_large {x : K} (hx : x ≠ 0) (h : D.v x < 0) {y : K} (hy : y ≠ 0) :
    ∃ m : ℕ, ∀ n ≥ m, D.v (x ^ n * y) < 0 := by
  obtain ⟨m, hm⟩ := exists_lt_nsmul (neg_pos.mpr h) (D.v y)
  refine ⟨m, fun n hn ↦ ?_⟩
  have h' := hm.trans_le (nsmul_le_nsmul_left (neg_nonneg.mpr h.le) hn)
  rw [smul_neg] at h'
  rw [D.shift hx hy]
  linarith

lemma pos_large {x : K} (hx : x ≠ 0) (h : 0 < D.v x) {y : K} (hy : y ≠ 0) :
    ∃ m : ℕ, ∀ n ≥ m, 0 < D.v (x ^ n * y) := by
  obtain ⟨m, hm⟩ := exists_lt_nsmul h (-D.v y)
  refine ⟨m, fun n hn ↦ ?_⟩
  have h' := hm.trans_le (nsmul_le_nsmul_left h.le hn)
  rw [D.shift hx hy]
  linarith

end Order

variable (S : Subring K)

lemma present [IsFractionRing S K] {x : K} (hx : x ≠ 0) :
    ∃ a b : S, (a : K) ≠ 0 ∧ (b : K) ≠ 0 ∧ (a : K) / (b : K) = x := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective S x
  refine ⟨a, b, ?_, ?_, he⟩
  · change algebraMap S K a ≠ 0
    exact fun ha ↦ hx (by rw [← he, ha, zero_div])
  · change algebraMap S K b ≠ 0
    exact mt IsFractionRing.to_map_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp hb)

lemma inv_in {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have he : (a : K) * (b : K) = 1 := congrArg Subtype.val hb
  rw [inv_eq_of_mul_eq_one_right he]
  exact b.2

variable [IsLocalRing S]

lemma unit_one_add {a : S} (ha : a ∈ maximalIdeal S) : IsUnit (1 + a) := by
  apply isUnit_of_mem_nonunits_one_sub_self
  rw [← mem_maximalIdeal, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact (maximalIdeal S).neg_mem ha

lemma exists_nonunit [IsFractionRing S K] (h : S ≠ ⊤) :
    ∃ t : S, (t : K) ≠ 0 ∧ t ∈ maximalIdeal S := by
  obtain ⟨x, _, hx⟩ := Set.not_subset.mp (show ¬ (⊤ : Subring K) ≤ S from
    fun he ↦ h (top_unique he))
  obtain ⟨a, b, _, hb, he⟩ := present S (show x ≠ 0 from fun e ↦ hx (e ▸ S.zero_mem))
  refine ⟨b, hb, ?_⟩
  by_contra h'
  apply hx
  rw [← he, div_eq_mul_inv]
  exact S.mul_mem a.2 (inv_in S (notMem_maximalIdeal.mp h'))
lemma pole_in_ideal {D : Order K} {x t : S} (hx : (x : K) ≠ 0) (hp : D.v x < 0)
    (ht : (t : K) ≠ 0) (hnt : t ∈ maximalIdeal S) :
    ∃ c : S, (c : K) ≠ 0 ∧ c ∈ maximalIdeal S ∧ D.v c < 0 := by
  obtain ⟨m, hm⟩ := D.neg_large hx hp ht
  exact ⟨x ^ m * t, mul_ne_zero (pow_ne_zero _ hx) ht,
    (maximalIdeal S).mul_mem_left _ hnt, hm m le_rfl⟩

lemma witness_order [IsFractionRing S K] (D : Order K)
    (hD : ∃ a : K, a ≠ 0 ∧ D.v a ≠ 0)
    {t : S} (ht : (t : K) ≠ 0) (hnt : t ∈ maximalIdeal S) :
    ∃ y : S, (y : K) ≠ 0 ∧ y ∈ maximalIdeal S ∧ D.v y ≠ 0 := by
  obtain ⟨x, hx, hv⟩ := hD
  obtain ⟨a, b, ha, hb, he⟩ := present S hx
  have hm : D.v (t * a : S) ≠ 0 ∨ D.v (t * b : S) ≠ 0 := by
    rw [← he, D.div ha hb] at hv
    rw [S.coe_mul, S.coe_mul, D.mul _ _ ht ha, D.mul _ _ ht hb]
    by_contra! h
    exact hv (by linarith)
  rcases hm with h | h
  · exact ⟨t * a, mul_ne_zero ht ha, (maximalIdeal S).mul_mem_right _ hnt, h⟩
  · exact ⟨t * b, mul_ne_zero ht hb, (maximalIdeal S).mul_mem_right _ hnt, h⟩

def Mixed (S : Subring K) [IsLocalRing S] (D F : Order K) : Prop :=
  ∃ z : S, (z : K) ≠ 0 ∧ z ∈ maximalIdeal S ∧ D.v z < 0 ∧ 0 < F.v z

lemma opposite {D F : Order K} {c y : S}
    (hc : (c : K) ≠ 0) (hnc : c ∈ maximalIdeal S) (hd : D.v c < 0) (hf : F.v c = 0)
    (hy : (y : K) ≠ 0) (hny : y ∈ maximalIdeal S) (hne : F.v y ≠ 0) :
    Mixed S D F ∨ Mixed S F D := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hu := unit_one_add S hnc
    let b : S := ⟨((1 + c : S) : K)⁻¹, inv_in S hu⟩
    have h1 : (1 : K) + (c : K) ≠ 0 := fun e ↦ hu.ne_zero (Subtype.ext e)
    have hb : (b : K) ≠ 0 := inv_ne_zero h1
    have hd' : 0 < D.v b := by
      change 0 < D.v (1 + (c : K))⁻¹
      rw [D.inv h1, D.pole _ hc hd]
      exact neg_pos.mpr hd
    have hf' : F.v b ≤ 0 := by
      change F.v (1 + (c : K))⁻¹ ≤ 0
      rw [F.inv h1, neg_nonpos]
      simpa [hf] using F.sum c hc h1
    obtain ⟨n, hn⟩ := D.pos_large hb hd' hy
    refine Or.inr ⟨b ^ n * y, mul_ne_zero (pow_ne_zero _ hb) hy,
      (maximalIdeal S).mul_mem_left _ hny, ?_, hn n le_rfl⟩
    rw [S.coe_mul, S.coe_pow, F.shift hb hy]
    exact add_neg_of_nonpos_of_neg (smul_nonpos_of_nonneg_of_nonpos (Nat.zero_le _) hf') h
  · obtain ⟨n, hn⟩ := D.neg_large hc hd hy
    refine Or.inl ⟨c ^ n * y, mul_ne_zero (pow_ne_zero _ hc) hy,
      (maximalIdeal S).mul_mem_left _ hny, hn n le_rfl, ?_⟩
    rw [S.coe_mul, S.coe_pow, F.shift hc hy, hf, smul_zero, zero_add]
    exact h
variable [IsFractionRing S K]

lemma dependent (C : Subfield K) (hc : C ≠ ⊤) {D F : Order K} (hm : Mixed S D F) :
    ∃ x : S, x ∈ maximalIdeal S ∧ (x : K) ∉ C ∧ D.v x < 0 ∧ 0 < F.v x := by
  obtain ⟨z, hz, hnz, hd, hf⟩ := hm
  obtain ⟨d, _, hdc⟩ := Set.not_subset.mp (show ¬ (⊤ : Subfield K) ≤ C from
    fun he ↦ hc (top_unique he))
  obtain ⟨a, b, ha, hb, he⟩ := present S (show d ≠ 0 from fun e ↦ hdc (e ▸ C.zero_mem))
  obtain ⟨i, hi⟩ := D.neg_large hz hd ha
  obtain ⟨j, hj⟩ := F.pos_large hz hf ha
  obtain ⟨k, hk⟩ := D.neg_large hz hd hb
  obtain ⟨l, hl⟩ := F.pos_large hz hf hb
  let n := i + j + k + l + 1
  have hm : z ^ n ∈ maximalIdeal S :=
    Ideal.pow_mem_of_mem (maximalIdeal S) hnz n (by omega)
  by_cases h : (z : K) ^ n * (a : K) ∈ C
  · refine ⟨z ^ n * b, (maximalIdeal S).mul_mem_right _ hm, ?_,
      hk n (by omega), hl n (by omega)⟩
    intro h'
    apply hdc
    rw [← he, ← mul_div_mul_left (a : K) (b : K) (pow_ne_zero n hz)]
    exact C.div_mem h h'
  · exact ⟨z ^ n * a, (maximalIdeal S).mul_mem_right _ hm, h,
      hi n (by omega), hj n (by omega)⟩

structure Germ (K : Type u) [Field K] where
  R : Set K
  zero : (0 : K) ∈ R
  detect : ∀ x ∉ R, ∃ D : Order K, (∀ y ∈ R, y ≠ 0 → 0 ≤ D.v y) ∧ D.v x < 0
  other : ∀ x : K, x ≠ 0 → ∃ F : Order K, (∀ y ∈ R, y ≠ 0 → 0 ≤ F.v y) ∧
    F.v x = 0 ∧ ∃ a, a ≠ 0 ∧ F.v a ≠ 0

lemma indeterminate (C : Subfield K) (hc : C ≠ ⊤) (G : Germ K)
    (hs : S ≠ ⊤) (h : ¬ (S : Set K) ⊆ G.R) :
    ∃ x : S, x ∈ maximalIdeal S ∧ (x : K) ∉ C ∧ (x : K) ∉ G.R ∧ (x : K)⁻¹ ∉ G.R := by
  obtain ⟨a, ha, hg⟩ := Set.not_subset.mp h
  have ha0 : a ≠ 0 := fun e ↦ hg (e ▸ G.zero)
  obtain ⟨t, ht, hnt⟩ := exists_nonunit S hs
  obtain ⟨D, hd, hda⟩ := G.detect a hg
  obtain ⟨c, hnc, hmc, hdc⟩ := pole_in_ideal S (x := ⟨a, ha⟩) ha0 hda ht hnt
  obtain ⟨F, hf, hfc, ha'⟩ := G.other c hnc
  obtain ⟨y, hy, hny, hfy⟩ := witness_order S F ha' ht hnt
  have aux {V W : Order K} (hv : ∀ y ∈ G.R, y ≠ 0 → 0 ≤ V.v y)
      (hw : ∀ y ∈ G.R, y ≠ 0 → 0 ≤ W.v y) (hm : Mixed S V W) :
      ∃ x : S, x ∈ maximalIdeal S ∧ (x : K) ∉ C ∧ (x : K) ∉ G.R ∧ (x : K)⁻¹ ∉ G.R := by
    obtain ⟨x, hmx, hcx, hvx, hwx⟩ := dependent S C hc hm
    have hx : (x : K) ≠ 0 := fun e ↦ hcx (e ▸ C.zero_mem)
    refine ⟨x, hmx, hcx, fun h ↦ hvx.not_ge (hv x h hx), fun h ↦ ?_⟩
    have h' := hw _ h (inv_ne_zero hx)
    rw [W.inv hx] at h'
    exact hwx.not_ge (neg_nonneg.mp h')
  exact (opposite S hnc hmc hdc hfc hy hny hfy).elim (aux hd hf) (aux hf hd)
def Represented (S : Subring K) (p : ℕ) (w d : K) : Prop :=
  ∃ y z : K, y ≠ 0 ∧ z ∈ S ∧ d * y ^ p = 1 + (w - 1) ^ p * z ∧ (d * y ^ p)⁻¹ ∈ S

omit [IsFractionRing S K] in
lemma pencil {x : S} (hx : x ∈ maximalIdeal S) {c : K} (hc : c ∈ S) (a : ℕ) :
    1 + c * (a : K) * x ≠ 0 ∧ (1 + c * (a : K) * x)⁻¹ ∈ S ∧ 1 + c * (a : K) * x ∈ S := by
  let z := (⟨c, hc⟩ : S) * (a : S) * x
  have hu : IsUnit (1 + z) := unit_one_add S ((maximalIdeal S).mul_mem_left _ hx)
  exact ⟨fun he ↦ hu.ne_zero (Subtype.ext he), inv_in S hu, (1 + z).2⟩

omit [IsFractionRing S K] in
lemma represented_of_ratio {x : S} (hx : x ∈ maximalIdeal S) {w d y : K} {p a b : ℕ}
    (hw : w ∈ S) (hy : y ≠ 0)
    (he : d * y ^ p = (1 + (w - 1) ^ p * (a : K) * x) /
      (1 + (w - 1) ^ p * (b : K) * x)) : Represented S p w d := by
  have hc := S.pow_mem (S.sub_mem hw S.one_mem) p
  obtain ⟨_, ha, _⟩ := pencil S hx hc a
  obtain ⟨hn, hb, hb'⟩ := pencil S hx hc b
  refine ⟨y, ((a : K) - b) * x * (1 + (w - 1) ^ p * b * x)⁻¹, hy,
    S.mul_mem (S.mul_mem (S.sub_mem ((a : S).2) ((b : S).2)) x.2) hb, ?_, ?_⟩
  · rw [he]
    rw [div_eq_iff hn, add_mul, mul_assoc _ _ (1 + _), mul_assoc _ _ (1 + _), inv_mul_cancel₀ hn]
    ring
  · rw [he, inv_div, div_eq_mul_inv]
    exact S.mul_mem hb' ha

def Special (G : Germ K) (C : Subfield K) (p : ℕ) (w d : K) : Prop :=
  ∀ x : K, x ∉ C → x ∉ G.R → x⁻¹ ∉ G.R →
    ∃ (a b : ℕ) (y : K), y ≠ 0 ∧
      d * y ^ p = (1 + (w - 1) ^ p * (a : K) * x) / (1 + (w - 1) ^ p * (b : K) * x)

theorem forced [IsIntegrallyClosed S] {C : Subfield K} {G : Germ K} {p : ℕ} {w d : K}
    (hp : 1 < p) (hw : IsPrimitiveRoot w p) (hc : C ≠ ⊤)
    (hs : Special G C p w d) (hh : ¬ (S : Set K) ⊆ G.R) : Represented S p w d := by
  have hwS : w ∈ S := by
    obtain ⟨x, he⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (R := S) (K := K) (hw.isIntegral (by omega)).tower_top
    rw [← he]
    exact x.2
  by_cases h : S = ⊤
  · refine ⟨1, (d - 1) / (w - 1) ^ p, one_ne_zero, by simp [h], ?_, by simp [h]⟩
    have hne := pow_ne_zero p (sub_ne_zero.mpr (hw.ne_one hp))
    rw [one_pow, mul_one, mul_div_cancel₀ _ hne]
    ring
  obtain ⟨x, hx, hxc, hxr, hxr'⟩ := indeterminate S C hc G h hh
  obtain ⟨a, b, y, hy, he⟩ := hs _ hxc hxr hxr'
  exact represented_of_ratio S hx hwS hy he

end Forcing

namespace Plane

open Polynomial

variable {D : Type u} [Field D]

def left : D[X][X] →+* D[X][X] :=
  eval₂RingHom C (C X * X)

def right : D[X][X] →+* D[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X)

def face : D[X][X] →+* D[X] := mapRingHom (evalRingHom 0)

def axis : D[X][X] →+* D[X] := evalRingHom 0

def origin : D[X][X] →+* D := (evalRingHom 0).comp axis

def retract : D[X][X] →+* D[X][X] := (mapRingHom C).comp face

lemma left_axis (p : D[X][X]) : axis (left p) = axis p := by
  have he : (axis.comp left : D[X][X] →+* D[X]) = axis := by
    apply ringHom_ext
    · intro x; simp [axis, left]
    · simp [axis, left]
  exact DFunLike.congr_fun he p

lemma eval_zero_C : ((evalRingHom 0).comp C : D →+* D) = RingHom.id D := by
  ext; simp

lemma right_face (p : D[X][X]) : face (right p) = axis p := by
  have he : (face.comp right : D[X][X] →+* D[X]) = axis := by
    apply ringHom_ext
    · intro x
      simp [face, axis, right, Polynomial.map_map, eval_zero_C]
    · simp [face, axis, right]
  exact DFunLike.congr_fun he p

lemma left_face (p : D[X][X]) : face (left p) = C (origin p) := by
  have he : (face.comp left : D[X][X] →+* D[X]) = C.comp origin := by
    apply ringHom_ext
    · intro x; simp [face, origin, axis, left]
    · simp [face, origin, axis, left]
  exact DFunLike.congr_fun he p

lemma right_axis (p : D[X][X]) : axis (right p) = C (origin p) := by
  have he : (axis.comp right : D[X][X] →+* D[X]) = C.comp origin := by
    apply ringHom_ext
    · intro x; simp [axis, right, origin]
    · simp [axis, right, origin]
  exact DFunLike.congr_fun he p

lemma origin_face (p : D[X][X]) : origin p = eval 0 (face p) := by
  simp [origin, face, axis]

lemma face_retract (p : D[X][X]) : face (retract p) = face p := by
  unfold retract
  rw [RingHom.comp_apply]
  generalize face p = q
  simp [face, Polynomial.map_map, eval_zero_C]

lemma origin_retract (p : D[X][X]) : origin (retract p) = origin p := by
  rw [origin_face, face_retract, ← origin_face]

lemma right_retract (p : D[X][X]) : right (retract p) = left (retract p) := by
  have he : (right.comp (mapRingHom C) : D[X] →+* D[X][X]) = left.comp (mapRingHom C) := by
    apply ringHom_ext
    · intro x; simp [left, right]
    · simp [left, right]
  exact DFunLike.congr_fun he (face p)
lemma vanishing (g G : D[X][X]) (hg : origin g ≠ 0) (hG : origin G ≠ 0)
    (f F : D[X][X]) (hf : face f = 0)
    (he : left f * right G = right F * left g) : f = 0 := by
  generalize hn : f.natDegree = n
  induction n using Nat.strong_induction_on generalizing f F with
  | h n ih =>
    have hf' : origin f = 0 := by rw [origin_face, hf, eval_zero]
    have eq1 := congrArg face he
    rw [map_mul, map_mul, left_face, right_face, right_face, left_face, hf',
      map_zero, zero_mul] at eq1
    have hF : axis F = 0 := (mul_eq_zero.mp eq1.symm).resolve_right (by simpa using hg)
    have hF' : origin F = 0 := by simp [origin, hF]
    have eq2 := congrArg axis he
    rw [map_mul, map_mul, left_axis, right_axis, right_axis, left_axis, hF',
      map_zero, zero_mul] at eq2
    have hf'' : axis f = 0 := (mul_eq_zero.mp eq2).resolve_right (by simpa using hG)
    obtain ⟨p, rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero f).trans hf'')
    obtain ⟨P, rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero F).trans hF)
    by_cases hp : p = 0
    · rw [hp, mul_zero]
    rw [natDegree_X_mul hp] at hn
    have hf₀ : face X = (X : D[X]) := map_X _
    rw [map_mul, hf₀] at hf
    have hp' : face p = 0 := (mul_eq_zero.mp hf).resolve_left X_ne_zero
    have hl : left X = (C X * X : D[X][X]) := eval₂_X _ _
    have hr : right X = (C X * X : D[X][X]) := eval₂_X _ _
    rw [map_mul, map_mul, hl, hr, mul_assoc _ (left p), mul_assoc _ (right P)] at he
    have hne : (C X * X : D[X][X]) ≠ 0 := mul_ne_zero (by simp) X_ne_zero
    exact (hp (ih p.natDegree (by omega) p P hp' (mul_left_cancel₀ hne he) rfl)).elim

theorem intersection (f g F G : D[X][X]) (hg : origin g ≠ 0) (hG : origin G ≠ 0)
    (he : left f * right G = right F * left g) : f * retract g = retract f * g := by
  have h1 : origin (g * retract g) ≠ 0 := by
    rw [map_mul, origin_retract]
    exact mul_ne_zero hg hg
  have h2 : origin (G * retract g) ≠ 0 := by
    rw [map_mul, origin_retract]
    exact mul_ne_zero hG hg
  apply sub_eq_zero.mp
  apply vanishing _ _ h1 h2 _ (F * retract g - retract f * G)
  · simp only [map_sub, map_mul, face_retract, sub_self]
  · simp only [map_sub, map_mul, right_retract]
    linear_combination (left (retract g)) ^ 2 * he
variable {Ω : Type u} [Field Ω]

lemma left_injective : Function.Injective (left : D[X][X] →+* D[X][X]) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  change f.comp (C X * X) = 0 at hf
  exact (comp_eq_zero_iff.mp hf).resolve_right (by simp)

def Regular (φ : D[X][X] →+* Ω) (x : Ω) : Prop :=
  ∃ f g : D[X][X], origin g ≠ 0 ∧ φ f = x * φ g

theorem mem_of_regular (φ : D[X][X] →+* Ω) (hφ : Function.Injective φ)
    (L : Subfield Ω) (hs : ∀ f, φ (left (retract f)) ∈ L)
    {x : Ω} (ha : Regular (φ.comp left) x) (hb : Regular (φ.comp right) x) :
    x ∈ L := by
  obtain ⟨f, g, hg, he⟩ := ha
  obtain ⟨F, G, hG, hE⟩ := hb
  rw [RingHom.comp_apply, RingHom.comp_apply] at he hE
  have h : left f * right G = right F * left g := by
    apply hφ
    rw [map_mul, map_mul, he, hE]
    ring
  have eq := congrArg (φ.comp left) (intersection f g F G hg hG h)
  rw [map_mul, map_mul] at eq
  simp only [RingHom.comp_apply, he] at eq
  have ne (u : D[X][X]) (hu : origin u ≠ 0) : φ (left u) ≠ 0 :=
    fun h ↦ hu (by rw [left_injective (hφ (h.trans (by rw [map_zero, map_zero]))), map_zero])
  have hg' := ne g hg
  have hr := ne (retract g) (by rwa [origin_retract])
  have heq : x = φ (left (retract f)) / φ (left (retract g)) := by
    apply (eq_div_iff hr).mpr
    apply mul_right_cancel₀ hg'
    rw [← eq]; ring
  rw [heq]
  exact L.div_mem (hs _) (hs _)
variable {F : Type u} [Field F] [Algebra F Ω] [Normal F Ω]

lemma coeff_mem (R : Subring Ω) {x : Ω} (h : ∀ τ : Gal(Ω/F), τ x ∈ R) (n : ℕ) :
    algebraMap F Ω ((minpoly F x).coeff n) ∈ R := by
  let p := (minpoly F x).map (algebraMap F Ω)
  have hx := ((inferInstance : Normal F Ω).isIntegral x).isAlgebraic
  have hs : p.Splits := (inferInstance : Normal F Ω).splits x
  have hm : p.Monic := (minpoly.monic hx.isIntegral).map _
  have hl : p ∈ lifts R.subtype := by
    rw [hs.eq_prod_roots_of_monic hm]
    apply Subsemiring.multiset_prod_mem
    intro f hf
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hf
    have he := IsRoot.def.mp ((mem_roots hm.ne_zero).mp ha)
    unfold p at he
    rw [eval_map_algebraMap] at he
    obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' hx he
    exact (mem_lifts _).mpr ⟨X - C (⟨_, h τ⟩ : R), by simp⟩
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).mp hl n
  rw [← coeff_map]
  change p.coeff n ∈ R
  rw [← ha]
  exact a.2

lemma algebraic (L : Subfield Ω) (R S : Subring Ω)
    (h : ∀ a : F, algebraMap F Ω a ∈ R → algebraMap F Ω a ∈ S → algebraMap F Ω a ∈ L)
    {x : Ω} (hr : ∀ τ : Gal(Ω/F), τ x ∈ R) (hs : ∀ τ : Gal(Ω/F), τ x ∈ S) :
    IsAlgebraic L x := by
  have hl : (minpoly F x).map (algebraMap F Ω) ∈ lifts (algebraMap L Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n; rw [coeff_map]
    exact ⟨⟨_, h _ (coeff_mem R hr n) (coeff_mem S hs n)⟩, rfl⟩
  obtain ⟨f, he⟩ := (mem_lifts _).mp hl
  refine ⟨f, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at he
    exact ((minpoly.monic ((inferInstance : Normal F Ω).isIntegral x)).map (algebraMap F Ω)).ne_zero he.symm
  · rw [← eval_map_algebraMap, he, eval_map_algebraMap, minpoly.aeval]

theorem escape (φ : D[X][X] →+* Ω) (hφ : Function.Injective φ)
    (L : Subfield Ω) (hl : ∀ f, φ (left (retract f)) ∈ L)
    (R S : Subring Ω) (hr : ∀ a : F, algebraMap F Ω a ∈ R → Regular (φ.comp left) (algebraMap F Ω a))
    (hs : ∀ a : F, algebraMap F Ω a ∈ S → Regular (φ.comp right) (algebraMap F Ω a))
    (x y : Ω) (ht : Transcendental L (x / y)) :
    ∃ τ : Gal(Ω/F), τ x ∉ R ∨ τ y ∉ R ∨ τ x ∉ S ∨ τ y ∉ S := by
  by_contra! h
  have hm : ∀ a : F, algebraMap F Ω a ∈ R → algebraMap F Ω a ∈ S → algebraMap F Ω a ∈ L :=
    fun a h₁ h₂ ↦ mem_of_regular φ hφ L hl (hr a h₁) (hs a h₂)
  have hx := algebraic L R S hm (fun τ ↦ (h τ).1) (fun τ ↦ (h τ).2.2.1)
  have hy := algebraic L R S hm (fun τ ↦ (h τ).2.1) (fun τ ↦ (h τ).2.2.2)
  exact ht (by rw [div_eq_mul_inv]; exact hx.mul hy.inv)

end Plane

namespace Charts

open Polynomial Filter
open scoped Topology

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω]

lemma small_moves (H : ℕ → IntermediateField E Ω)
    (hh : ∀ x : Ω, ∀ᶠ i in atTop, x ∈ H i)
    (τ : ℕ → Gal(Ω/E)) (hf : ∀ i, ∀ x ∈ H i, τ i x = x) :
    Tendsto τ atTop (𝓝 1) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨F, hF, hsub⟩ := (krullTopology_mem_nhds_one_iff E Ω s).mp hs
  have fg : F.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨t, htf, ht⟩ := IntermediateField.fg_def.mp fg
  have he : ∀ᶠ i in atTop, ∀ x ∈ t, x ∈ H i :=
    (eventually_all_finite htf).mpr fun x _ ↦ hh x
  apply he.mono
  intro i hi
  have hle : F ≤ H i := by rw [← ht, IntermediateField.adjoin_le_iff]; exact hi
  exact hsub ((F.mem_fixingSubgroup_iff _).mpr fun x hx ↦ hf i x (hle hx))

structure Pair (E Ω : Type u) [Field E] [Field Ω] [Algebra E Ω] where
  H : IntermediateField E Ω
  D : Type u
  fieldD : Field D
  R : Subring Ω
  S : Subring Ω
  L : Subfield Ω
  t : Ω
  tr : Transcendental L t
  φ : D[X][X] →+* Ω
  inj : Function.Injective φ
  mem : ∀ f, φ (Plane.left (Plane.retract f)) ∈ L
  first (σ : Gal(Ω/E)) (a : H) : σ a ∈ R → Plane.Regular (φ.comp Plane.left) (a : Ω)
  second (σ : Gal(Ω/E)) (a : H) : σ a ∈ S → Plane.Regular (φ.comp Plane.right) (a : Ω)

def Pair.bad (J : Pair E Ω) (x y : Ω) (σ : Gal(Ω/E)) : Prop :=
  (σ x ∉ J.R ∨ σ y ∉ J.R) ∨ (σ x ∉ J.S ∨ σ y ∉ J.S)

variable [IsGalois E Ω]

lemma Pair.escape (J : Pair E Ω) (x y : Ω) (h : x / y = J.t) (σ : Gal(Ω/E)) :
    ∃ τ : Gal(Ω/E), (∀ z ∈ J.H, τ z = z) ∧ J.bad x y (σ * τ) := by
  let := J.fieldD
  obtain ⟨τ, ht⟩ := Plane.escape J.φ J.inj J.L J.mem
    (J.R.comap σ.toRingEquiv.toRingHom) (J.S.comap σ.toRingEquiv.toRingHom)
    (F := J.H) (J.first σ) (J.second σ) x y (h.symm ▸ J.tr)
  refine ⟨τ.restrictScalars E, ?_, ?_⟩
  · intro z hz
    exact τ.commutes ⟨z, hz⟩
  · rw [← or_assoc] at ht
    exact ht

lemma Pair.open_bad (J : Pair E Ω) (x y : Ω) : IsOpen {σ | J.bad x y σ} := by
  have aux (R : Subring Ω) (z : Ω) : IsOpen {σ : Gal(Ω/E) | σ z ∉ R} :=
    (Radicals.eval_closed z (fun t ↦ t ∈ R)).isOpen_compl
  exact ((aux J.R x).union (aux J.R y)).union ((aux J.S x).union (aux J.S y))
theorem frequent_bad (J : ℕ → Pair E Ω) (hh : ∀ x : Ω, ∀ᶠ i in atTop, x ∈ (J i).H)
    (a b : ℕ → Ω) (he : ∀ i, a i / b i = (J i).t) :
    ∃ σ : Gal(Ω/E), ∃ᶠ i in atTop, (J i).bad (a i) (b i) σ := by
  let U (n : ℕ) := ⋃ i ≥ n, {σ | (J i).bad (a i) (b i) σ}
  have ho (n : ℕ) : IsOpen (U n) :=
    isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (J i).open_bad _ _
  have hd (n : ℕ) : Dense (U n) := by
    rw [dense_iff_inter_open]
    rintro V hV ⟨σ, hσ⟩
    choose τ ht hb using fun i ↦ (J i).escape (a i) (b i) (he i) σ
    have hm := (small_moves (fun i ↦ (J i).H) hh τ ht).const_mul σ
    rw [mul_one] at hm
    obtain ⟨i, hi, hn⟩ := ((hm.eventually (hV.eventually_mem hσ)).and
      (eventually_ge_atTop n)).exists
    exact ⟨_, hi, Set.mem_iUnion₂.mpr ⟨i, hn, hb i⟩⟩
  obtain ⟨σ, hσ⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨σ, frequently_atTop.mpr fun n ↦ ?_⟩
  obtain ⟨i, hi, he⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hσ n)
  exact ⟨i, hi, he⟩

def branch (J : Pair E Ω) (p : ℕ) : Subring Ω := if p = 2 then J.R else J.S

theorem frequent_pole (J : ℕ → Pair E Ω) (hh : ∀ x : Ω, ∀ᶠ i in atTop, x ∈ (J i).H)
    (a b : ℕ → Ω) (he : ∀ i, a i / b i = (J i).t) :
    ∃ (p : ℕ) (σ : Gal(Ω/E)), (p = 2 ∨ p = 3) ∧
      ∃ᶠ i in atTop, σ (a i) ∉ branch (J i) p ∨ σ (b i) ∉ branch (J i) p := by
  obtain ⟨σ, hσ⟩ := frequent_bad J hh a b he
  unfold Pair.bad at hσ
  rcases frequently_or_distrib.mp hσ with h | h
  · exact ⟨2, σ, Or.inl rfl, h⟩
  · exact ⟨3, σ, Or.inr rfl, h⟩

omit [IsGalois E Ω] in
lemma not_cleared (J : ℕ → Pair E Ω) (p : ℕ) (σ : Gal(Ω/E))
    (hu : ∀ g : Ω, ∀ᶠ i in atTop, g ∈ branch (J i) p)
    (a b : ℕ → Ω)
    (hb : ∃ᶠ i in atTop, σ (a i) ∉ branch (J i) p ∨ σ (b i) ∉ branch (J i) p)
    {g : Ω} (hg : g ≠ 0)
    (ha : ∀ i, ∃ n : ℕ, ∀ j, g ^ n * σ (a i) ∈ branch (J j) p)
    (hc : ∀ i, ∃ n : ℕ, ∀ j, g ^ n * σ (b i) ∈ branch (J j) p) : False := by
  obtain ⟨i, hi, he⟩ := (hb.and_eventually (hu g⁻¹)).exists
  have aux (x : Ω) (h : ∃ n : ℕ, ∀ j, g ^ n * σ x ∈ branch (J j) p) :
      σ x ∈ branch (J i) p := by
    obtain ⟨n, hn⟩ := h
    simpa only [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg, one_pow, one_mul] using
      (branch (J i) p).mul_mem ((branch (J i) p).pow_mem he n) (hn i)
  exact hi.elim (fun h ↦ h (aux _ (ha i))) (fun h ↦ h (aux _ (hc i)))

end Charts

def H1 : Prop :=
  ∃ (K : Type u) (_ : Field K), CharZero K ∧
    (∀ p : ℕ, (p = 2 ∨ p = 3) → ∃ (w : K) (B : Subring K),
      IsPrimitiveRoot w p ∧ IsFractionRing B K ∧ IsIntegrallyClosed B ∧
      (∀ n : ℕ, (n : K)⁻¹ ∈ B) ∧
      ∀ d : K, d ≠ 0 →
        (∀ S : Subring K, IsLocalRing S → IsIntegrallyClosed S → B ≤ S →
          ∃ y : K, y ≠ 0 ∧ d * y ^ p ∈ S ∧ (d * y ^ p)⁻¹ ∈ S) →
        ∃ v : K, v ^ p = d) ∧
    ∀ A : Subring K, IsFractionRing A K →
      ∃ (p : ℕ) (w d : K), (p = 2 ∨ p = 3) ∧ IsPrimitiveRoot w p ∧ (¬ ∃ v : K, v ^ p = d) ∧
      (∀ S : Subring K, IsLocalRing S → IsIntegrallyClosed S → IsFractionRing S K →
        (∃ g : K, g ≠ 0 ∧ g ∈ S ∧ ∀ a ∈ A, ∃ n : ℕ, g ^ n * a ∈ S) →
        ∃ y z : K, y ≠ 0 ∧ z ∈ S ∧ d * y ^ p = 1 + (w - 1) ^ p * z ∧ (d * y ^ p)⁻¹ ∈ S)


open Radicals Charts Forcing Filter

structure System (E Ω : Type u) [Field E] [Field Ω] [Algebra E Ω] where
  I : Type u
  T : Tower E Ω
  p : I → ℕ
  P : I → Point Ω
  C : I → Subfield Ω
  r : I → Ω
  d : I → T.total
  w : ℕ → T.total
  B : ℕ → Subring T.total
  U : I → Subring T.total
  G : I → Germ T.total
  J : ℕ → Pair E Ω
  τ : I → Gal(Ω/E)
  fixed : RootsFixed E Ω
  pr (j : I) : p j = 2 ∨ p j = 3
  gen (j : I) : (d j : Ω) = r j ^ p j
  base (j : I) : r j ^ p j ∈ T.K 0
  variable_mem (j : I) : (d j : Ω) ∉ C j
  motion (j : I) : ∃ σ ∈ (P j).inertia E ⊓ (IntermediateField.adjoin E (C j : Set Ω)).fixingSubgroup, σ (r j) ≠ r j
  fresh (j : I) (n : ℕ) (x : Ω) : x ∈ T.S n (p j) →
    T.Silent (P j) (C j) (p j) n x ∨ T.Fresh (P j) (C j) (p j) (r j) n x
  support (x : Ω) : {j | x ∉ C j}.Finite
  full (q : ℕ) : q = 2 ∨ q = 3 → ∀ (n : ℕ) (x : Ω), x ^ q ∈ T.K n →
    (∀ j, p j = q → T.Silent (P j) (C j) q n x) → x ∈ T.K (n + 1)
  special (j : I) : Special (G j) ((C j).comap T.total.subtype) (p j) (w (p j)) (d j)
  ring (q : ℕ) : q = 2 ∨ q = 3 → IsPrimitiveRoot (w q) q ∧ IsFractionRing (B q) T.total ∧
    IsIntegrallyClosed (B q) ∧ ∀ n : ℕ, (n : T.total)⁻¹ ∈ B q
  normal (j : I) : IsLocalRing (U j) ∧ IsIntegrallyClosed (U j) ∧ B (p j) ≤ U j
  units (j : I) (z : T.total) : z ≠ 0 → z ∈ U j → z⁻¹ ∈ U j → (P j).UnitAt z
  tail_mem (x : Ω) : ∀ᶠ i in atTop, x ∈ (J i).H
  tail_reg (q : ℕ) (x : Ω) : ∀ᶠ i in atTop, x ∈ branch (J i) q
  coords (i : ℕ) : (J i).t ∈ T.total
  cover (q : ℕ) : q = 2 ∨ q = 3 → ∀ (σ : Gal(Ω/E)) (a b : ℕ → Ω),
    ∃ j, p j = q ∧ ∀ i, τ j (a i) = σ (a i) ∧ τ j (b i) = σ (b i)
  regular (j : I) (x : T.total) : x ∈ (G j).R → ∀ i, τ j x ∈ branch (J i) (p j)

namespace System

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] (M : System E Ω)

lemma eventually_mem (x : M.T.total) : ∀ᶠ n in atTop, (x : Ω) ∈ M.T.K n := by
  obtain ⟨m, hm⟩ := M.T.mem_total.mp x.2
  exact (eventually_ge_atTop m).mono fun _ h ↦ M.T.mono h hm

lemma nonconstant (j : M.I) :
    (M.C j).comap M.T.total.subtype ≠ ⊤ := by
  intro he
  have h : M.d j ∈ (M.C j).comap M.T.total.subtype := by simp [he]
  exact M.variable_mem j h

lemma not_power [IsGalois E Ω] (j : M.I) : ¬ ∃ x : M.T.total, x ^ M.p j = M.d j := by
  rintro ⟨x, hx⟩
  apply M.T.obstruction (M.P j) (M.C j) (M.p j) (M.r j) M.fixed (M.pr j)
    (M.base j) (M.motion j) (M.fresh j)
  refine ⟨x, x.2, ?_⟩
  exact (congrArg Subtype.val hx).trans (M.gen j)

theorem saturated [IsAlgClosed Ω] (q : ℕ) (hq : q = 2 ∨ q = 3) (z : M.T.total) (hz : z ≠ 0)
    (hloc : ∀ S : Subring M.T.total, IsLocalRing S → IsIntegrallyClosed S → M.B q ≤ S →
      ∃ y : M.T.total, y ≠ 0 ∧ z * y ^ q ∈ S ∧ (z * y ^ q)⁻¹ ∈ S) :
    ∃ v : M.T.total, v ^ q = z := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (z : Ω) (show 0 < q by omega)
  have hf : {j | x ∉ M.C j ∧ M.p j = q}.Finite :=
    (M.support x).subset (fun j h ↦ h.1)
  have hs : ∀ᶠ n in atTop, ∀ j ∈ {j | x ∉ M.C j ∧ M.p j = q},
      M.T.Silent (M.P j) (M.C j) q n x := by
    rw [eventually_all_finite hf]
    rintro j ⟨_, hj⟩
    obtain ⟨u, i, l⟩ := M.normal j
    rw [hj] at l
    obtain ⟨y, hy, h, h'⟩ := hloc (M.U j) u i l
    refine (M.eventually_mem y).mono fun n hn ↦ Or.inr ⟨y, Or.inl hn, ?_, ?_⟩
    · exact fun e ↦ hy (Subtype.ext e)
    · rw [hx]
      exact M.units j _ (mul_ne_zero hz (pow_ne_zero _ hy)) h h'
  obtain ⟨n, hn, hz⟩ := (hs.and (M.eventually_mem z)).exists
  have hf' : ∀ j, M.p j = q → M.T.Silent (M.P j) (M.C j) q n x :=
    fun j hj ↦ (em (x ∈ M.C j)).elim Or.inl (fun h ↦ hn j ⟨h, hj⟩)
  have hm := M.full q hq n x (by rwa [hx]) hf'
  exact ⟨⟨x, M.T.mem_total.mpr ⟨_, hm⟩⟩, Subtype.ext hx⟩

theorem visible [IsGalois E Ω] (A : Subring M.T.total) [IsFractionRing A M.T.total] :
    ∃ j, ∀ S : Subring M.T.total, IsLocalRing S → IsIntegrallyClosed S →
      IsFractionRing S M.T.total →
      (∃ g : M.T.total, g ≠ 0 ∧ g ∈ S ∧ ∀ a ∈ A, ∃ n : ℕ, g ^ n * a ∈ S) →
      Represented S (M.p j) (M.w (M.p j)) (M.d j) := by
  choose a b _ he using fun i ↦
    IsFractionRing.div_surjective A (⟨(M.J i).t, M.coords i⟩ : M.T.total)
  let f : A → Ω := fun x ↦ ((x : M.T.total) : Ω)
  have he' (i : ℕ) : f (a i) / f (b i) = (M.J i).t := congrArg Subtype.val (he i)
  obtain ⟨q, σ, hq, hbad⟩ := frequent_pole M.J M.tail_mem (f ∘ a) (f ∘ b) he'
  obtain ⟨j, hj, hσ⟩ := M.cover q hq σ (f ∘ a) (f ∘ b)
  refine ⟨j, ?_⟩
  rintro S hl hi hf ⟨g, hg, _, hS⟩
  apply forced S (by omega) (M.ring _ (M.pr j)).1 (M.nonconstant j) (M.special j)
  intro h
  have aux (x : A) : ∃ n : ℕ, ∀ i, M.τ j g ^ n * M.τ j (f x) ∈ branch (M.J i) q := by
    obtain ⟨n, hn⟩ := hS x x.2
    refine ⟨n, fun i ↦ ?_⟩
    rw [← hj, ← map_pow, ← map_mul]
    exact M.regular j _ (h hn) i
  have hgne : M.τ j g ≠ 0 := (map_ne_zero _).mpr (fun e ↦ hg (Subtype.ext e))
  apply not_cleared M.J q σ (M.tail_reg q) _ _ hbad hgne
  · intro i
    rw [← (hσ i).1]
    exact aux (a i)
  · intro i
    rw [← (hσ i).2]
    exact aux (b i)

include M in
theorem field_obstruction [CharZero Ω] [IsGalois E Ω] [IsAlgClosed Ω] : H1.{u} := by
  refine ⟨M.T.total, inferInstance, inferInstance, ?_, ?_⟩
  · intro q hq
    obtain ⟨hw, hf, hi, hc⟩ := M.ring q hq
    exact ⟨M.w q, M.B q, hw, hf, hi, hc, fun z ↦ M.saturated q hq z⟩
  · intro A hf
    obtain ⟨j, hj⟩ := M.visible A
    exact ⟨_, _, _, M.pr j, (M.ring _ (M.pr j)).1, M.not_power j, hj⟩


end System


def H2 : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (Y : Scheme.{u}), ModelOf K Y →
  ∃ A : Subring K, IsFractionRing A K ∧
    ∀ (p : ℕ) (w d : K), (p = 2 ∨ p = 3) → IsPrimitiveRoot w p → (¬ ∃ v : K, v ^ p = d) →
      (∀ S : Subring K, IsLocalRing S → IsIntegrallyClosed S → IsFractionRing S K →
        (∃ g : K, g ≠ 0 ∧ g ∈ S ∧ ∀ a ∈ A, ∃ n : ℕ, g ^ n * a ∈ S) →
        ∃ y z : K, y ≠ 0 ∧ z ∈ S ∧ d * y ^ p = 1 + (w - 1) ^ p * z ∧ (d * y ^ p)⁻¹ ∈ S) →
    Witness Y p

def H3 : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (p : ℕ) (w : K) (B : Subring K),
    (p = 2 ∨ p = 3) → IsPrimitiveRoot w p →
    (IsFractionRing B K ∧ IsIntegrallyClosed B ∧
      (∀ n : ℕ, (n : K)⁻¹ ∈ B) ∧
      ∀ d : K, d ≠ 0 →
        (∀ S : Subring K, IsLocalRing S → IsIntegrallyClosed S → B ≤ S →
          ∃ y : K, y ≠ 0 ∧ d * y ^ p ∈ S ∧ (d * y ^ p)⁻¹ ∈ S) →
        ∃ v : K, v ^ p = d) →
    ∃ X : Scheme.{u}, ModelOf K X ∧
    ¬ Witness X p

theorem disproof_of_system {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω]
    [CharZero Ω] [IsGalois E Ω] [IsAlgClosed Ω] (M : System E Ω)
    (h₂ : H2.{u}) (h₃ : H3.{u}) : NoMinimum.{u} := by
  intro h
  obtain ⟨K, k, c, b, a⟩ := M.field_obstruction
  obtain ⟨Y, hY, hy⟩ := h K
  obtain ⟨A, hA, uA⟩ := h₂ K Y hY
  obtain ⟨p, w, d, hp, hw, hd, e⟩ := a A hA
  obtain ⟨w', B, hw', hb⟩ := b p hp
  obtain ⟨X, hX, hx⟩ := h₃ K p w' B hp hw' hb
  exact hx (transfer (hy X hX) (uA p w d hp hw hd e))

namespace Radicals

lemma select_disjoint {A B D Z : Type u} (f : A → Z) (g : D → Z) (P : A → B → Prop)
    (foot : B → Set D) (hc : ∀ z, Countable {a // f a = z})
    (h : ∀ a : A, ∀ s : Set D, s.Finite → ∃ b : B, P a b ∧
      (foot b).Finite ∧ (∀ d ∈ foot b, g d = f a) ∧ Disjoint s (foot b)) :
    ∃ u : A → B, (∀ a, P a (u a)) ∧ Pairwise (fun a b ↦ Disjoint (foot (u a)) (foot (u b))) := by
  classical
  have he (z : Z) : ∃ e : {a // f a = z} → ℕ, Function.Injective e :=
    @Countable.exists_injective_nat _ (hc z)
  choose e hi using he
  let n : A → ℕ := fun a ↦ e (f a) ⟨a, rfl⟩
  have hn (a b : A) (hf : f a = f b) (he : n a = n b) : a = b := by
    have aux (z : Z) (a : A) (ha : f a = z) : n a = e z ⟨a, ha⟩ := by subst z; rfl
    rw [aux (f a) a rfl, aux (f a) b hf.symm] at he
    exact congrArg Subtype.val (hi _ he)
  have hs (a : A) : {b | f b = f a ∧ n b < n a}.Finite := by
    apply Set.Finite.of_finite_image (f := n)
    · exact (Set.finite_Iio (n a)).subset (by rintro _ ⟨b, h, rfl⟩; exact h.2)
    · exact fun b hb c hc hbc ↦ hn b c (hb.1.trans hc.1.symm) hbc
  let T (a : A) := {b : B // P a b ∧ (foot b).Finite ∧ ∀ d ∈ foot b, g d = f a}
  have lift (a : A) (v : ∀ b : A, n b < n a → T b) :
      ∃ y : T a, ∀ b (hb : n b < n a), Disjoint (foot (v b hb).val) (foot y.val) := by
    let S : Set D := ⋃ b, ⋃ (hb : f b = f a ∧ n b < n a), foot (v b hb.2).val
    have hS : S.Finite := (hs a).biUnion' (t := fun b hb ↦ foot (v b hb.2).val)
      (fun b hb ↦ (v b hb.2).2.2.1)
    obtain ⟨y, hy, hfy, hy', hd⟩ := h a S hS
    refine ⟨⟨y, hy, hfy, hy'⟩, fun b hb ↦ Set.disjoint_left.mpr ?_⟩
    intro d hd' hdy
    have eq := ((v b hb).2.2.2 d hd').symm.trans (hy' d hdy)
    exact Set.disjoint_left.mp hd (Set.mem_iUnion.mpr ⟨b,
      Set.mem_iUnion.mpr ⟨⟨eq, hb⟩, hd'⟩⟩) hdy
  choose pick hp using lift
  let u := (measure n).wf.fix (C := T) pick
  have aux (a b : A) (hb : n b < n a) : Disjoint (foot (u b).val) (foot (u a).val) := by
    have heu : u a = pick a (fun c _ ↦ u c) := WellFounded.fix_eq _ _ _
    rw [heu]
    exact hp a (fun c _ ↦ u c) b hb
  refine ⟨fun a ↦ (u a).val, fun a ↦ (u a).2.1, fun a b hab ↦ ?_⟩
  rcases lt_trichotomy (n a) (n b) with h | h | h
  · exact aux b a h
  · exact Set.disjoint_left.mpr fun d hd hd' ↦ hab (hn _ _
      (((u a).2.2.2 d hd).symm.trans ((u b).2.2.2 d hd')) h)
  · exact (aux a b h).symm

end Radicals
namespace Restrict

variable {Ω : Type u} [Field Ω] (K : Subfield Ω) (R : Subring Ω)

lemma localize [IsLocalRing R] : IsLocalRing (R.comap K.subtype) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  let F : R.comap K.subtype →+* R :=
    (K.subtype.comp (R.comap K.subtype).subtype).codRestrict R (fun x ↦ x.2)
  have h (a : R.comap K.subtype) (ha : IsUnit (F a)) : IsUnit a := by
    have hi : ((a : K) : Ω)⁻¹ ∈ R := Forcing.inv_in R ha
    have hn : (a : K) ≠ 0 := fun e ↦ ha.ne_zero (by rw [show a = 0 from Subtype.ext e, map_zero])
    exact IsUnit.of_mul_eq_one ⟨(a : K)⁻¹, hi⟩ (Subtype.ext (mul_inv_cancel₀ hn))
  intro a
  exact (IsLocalRing.isUnit_or_isUnit_one_sub_self (F a)).imp (h a)
    (fun he ↦ h _ (by simpa using he))

lemma fraction (hc : ∀ x : Ω, ∃ b ∈ K, b ≠ 0 ∧ b ∈ R ∧ b * x ∈ R) :
    IsFractionRing (R.comap K.subtype) K := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨b, hb, hne, hbr, hbx⟩ := hc x
  let c : K := ⟨b, hb⟩
  have hn : c ≠ 0 := fun e ↦ hne (congrArg Subtype.val e)
  refine ⟨⟨c * x, hbx⟩, ⟨c, hbr⟩, ?_⟩
  exact (mul_div_cancel_left₀ x hn).symm

lemma normal [IsFractionRing (R.comap K.subtype) K]
    (hR : ∀ x : Ω, _root_.IsIntegral R x → x ∈ R) :
    IsIntegrallyClosed (R.comap K.subtype) := by
  let F : R.comap K.subtype →+* R :=
    (K.subtype.comp (R.comap K.subtype).subtype).codRestrict R (fun x ↦ x.2)
  apply Subring.isIntegrallyClosed_iff.mpr
  intro x hx
  exact hR _ (_root_.IsIntegral.map_of_comp_eq F K.subtype rfl hx)

open Forcing

def order (D : Order Ω) : Order K where
  v x := D.v x
  mul _ _ hx hy := D.mul _ _ (fun e ↦ hx (Subtype.ext e)) (fun e ↦ hy (Subtype.ext e))
  sum _ hx hn := D.sum _ (fun e ↦ hx (Subtype.ext e)) (fun e ↦ hn (Subtype.ext e))
  pole _ hx hn := D.pole _ (fun e ↦ hx (Subtype.ext e)) hn

def germ (hd : ∀ x ∉ R, ∃ D : Order Ω, (∀ y ∈ R, y ≠ 0 → 0 ≤ D.v y) ∧ D.v x < 0)
    (ho : ∀ x : Ω, x ≠ 0 → ∃ F : Order Ω, (∀ y ∈ R, y ≠ 0 → 0 ≤ F.v y) ∧
      F.v x = 0 ∧ ∃ a ∈ K, a ≠ 0 ∧ F.v a ≠ 0) : Germ K where
  R := (R.comap K.subtype : Set K)
  zero := R.zero_mem
  detect x hx := by
    obtain ⟨D, hD, hn⟩ := hd x hx
    exact ⟨order K D, fun y hy hn ↦ hD y hy (fun e ↦ hn (Subtype.ext e)), hn⟩
  other x hx := by
    obtain ⟨F, hF, he, a, ha, hn, hne⟩ := ho x (fun e ↦ hx (Subtype.ext e))
    exact ⟨order K F, fun y hy hn ↦ hF y hy (fun e ↦ hn (Subtype.ext e)),
      he, ⟨a, ha⟩, fun e ↦ hn (congrArg Subtype.val e), hne⟩

end Restrict
open Radicals Charts Forcing Filter

structure Atlas (E Ω : Type u) [Field E] [Field Ω] [Algebra E Ω] where
  I : Type u
  p : I → ℕ
  P : I → Point Ω
  C : I → Subfield Ω
  r : I → Ω
  w : ℕ → Ω
  R : I → Subring Ω
  fixed : RootsFixed E Ω
  pr (j : I) : p j = 2 ∨ p j = 3
  base (j : I) : r j ^ p j ∈ (⊥ : IntermediateField E Ω)
  base_w (q : ℕ) : w q ∈ (⊥ : IntermediateField E Ω)
  prim (q : ℕ) : q = 2 ∨ q = 3 → IsPrimitiveRoot (w q) q
  variable_mem (j : I) : r j ^ p j ∉ C j
  motion (j : I) : ∃ σ ∈ (P j).inertia E ⊓
    (IntermediateField.adjoin E (C j : Set Ω)).fixingSubgroup, σ (r j) ≠ r j
  support (x : Ω) : {j | x ∉ C j}.Finite

namespace Atlas

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] (A : Atlas E Ω)

def Task := {t : A.I × Ω // t.2 ∉ A.C t.1 ∧ t.2 ∉ A.R t.1 ∧ t.2⁻¹ ∉ A.R t.1}

def variableOf (i : A.Task) : Ω := i.val.2
def label (i : A.Task) : A.I := i.val.1
def degree (i : A.Task) : ℕ := A.p (A.label i)

def equation (i : A.Task) (y : Ω) : Prop :=
  y ≠ 0 ∧ ∃ a b : ℕ, A.r (A.label i) ^ A.degree i * y ^ A.degree i =
    (1 + (A.w (A.degree i) - 1) ^ A.degree i * (a : Ω) * A.variableOf i) /
    (1 + (A.w (A.degree i) - 1) ^ A.degree i * (b : Ω) * A.variableOf i)

def divisor (j : A.I) (y : Ω) (D : Point Ω) : Prop :=
  ∃ r : Ω, r ^ A.p j ∈ (⊥ : IntermediateField E Ω) ∧
    (∃ σ ∈ ((A.P j).inertia E ⊓ (IntermediateField.adjoin E (A.C j : Set Ω)).fixingSubgroup)
      ⊓ D.inertia E, σ r ≠ r) ∧
    D.UnitAt (A.r j ^ A.p j) ∧ D.UnitAt (y ^ A.p j / r ^ A.p j)

def quiet (j : A.I) (y : Ω) : Prop :=
  y ∈ A.C j ∨ ∃ z ∈ A.C j, z ≠ 0 ∧ (A.P j).UnitAt (y ^ A.p j * z ^ A.p j)

structure Selection where
  root : A.Task → Ω
  eqn (i : A.Task) : A.equation i (root i)
  split (i : A.Task) (j : A.I) : A.degree i = A.p j →
    A.quiet j (root i) ∨ ∃ D : Point Ω, A.divisor j (root i) D ∧
      ∀ k, A.degree k = A.p j → k ≠ i → D.UnitAt (root k ^ A.p j)

structure Pencils where
  Z : Type u
  Δ : Type u
  zone : A.Task → Z
  color : Δ → Z
  lifts : ℕ → Δ → Set (Point Ω)
  sparse (z : Z) : Countable {i // zone i = z}
  choose (i : A.Task) (s : Set Δ) : s.Finite →
    ∃ (y : Ω) (F : Set Δ), F.Finite ∧ Disjoint s F ∧ (∀ d ∈ F, color d = zone i) ∧
      A.equation i y ∧
      (∀ d ∉ F, ∀ D ∈ lifts (A.degree i) d, D.UnitAt (y ^ A.degree i)) ∧
      ∀ j, A.degree i = A.p j → A.quiet j y ∨
        ∃ d ∈ F, ∃ D ∈ lifts (A.p j) d, A.divisor j y D

def valid (B : A.Pencils) (i : A.Task) (c : Ω × Set B.Δ) : Prop :=
  A.equation i c.1 ∧
  (∀ d ∉ c.2, ∀ D ∈ B.lifts (A.degree i) d, D.UnitAt (c.1 ^ A.degree i)) ∧
  ∀ j, A.degree i = A.p j → A.quiet j c.1 ∨
    ∃ d ∈ c.2, ∃ D ∈ B.lifts (A.p j) d, A.divisor j c.1 D

lemma select (B : A.Pencils) : Nonempty A.Selection := by
  have h (i : A.Task) (s : Set B.Δ) (hs : s.Finite) :
      ∃ c : Ω × Set B.Δ, A.valid B i c ∧ c.2.Finite ∧
        (∀ d ∈ c.2, B.color d = B.zone i) ∧ Disjoint s c.2 := by
    obtain ⟨y, F, hf, hd, hc, he⟩ := B.choose i s hs
    exact ⟨(y, F), he, hf, hc, hd⟩
  obtain ⟨f, hf, hd⟩ := select_disjoint B.zone B.color (A.valid B) Prod.snd B.sparse h
  refine ⟨⟨fun i ↦ (f i).1, fun i ↦ (hf i).1, ?_⟩⟩
  intro i j he
  rcases (hf i).2.2 j he with h | ⟨d, hd', D, hD, hx⟩
  · exact Or.inl h
  refine Or.inr ⟨D, hx, fun k hk hki ↦ ?_⟩
  have hu := (hf k).2.1 d (Set.disjoint_right.mp (hd hki) hd')
  rw [hk] at hu
  exact hu D hD

variable (U : A.Selection)

def batch (L : IntermediateField E Ω) (q : ℕ) : Set Ω :=
  {x | x ^ q ∈ L ∧
    ((∀ j, A.p j = q → x ∈ A.C j ∨ ∃ z : Ω, (z ∈ L ∨ z ∈ A.C j) ∧ z ≠ 0 ∧ (A.P j).UnitAt (x ^ q * z ^ q)) ∨
      x ∉ L ∧ ∃ i, A.degree i = q ∧ U.root i = x)}

def stage : ℕ → IntermediateField E Ω
  | 0 => ⊥
  | n + 1 =>
    let L := stage n
    IntermediateField.adjoin E (L ∪ A.batch U L 2 ∪ A.batch U L 3 : Set Ω)

def build : Tower E Ω where
  K := A.stage U
  S := fun n ↦ A.batch U (A.stage U n)
  start := by rw [stage]
  step n := by rw [stage]
  root _ _ _ h := h.1

lemma inserted {n q : ℕ} (hq : q = 2 ∨ q = 3) {x : Ω}
    (hx : x ∈ (A.build U).S n q) : x ∈ (A.build U).K (n + 1) := by
  rw [(A.build U).step]
  rcases hq with rfl | rfl
  · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr hx))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)

lemma full (q : ℕ) (hq : q = 2 ∨ q = 3) (n : ℕ) (x : Ω) (hx : x ^ q ∈ (A.build U).K n)
    (hs : ∀ j, A.p j = q → (A.build U).Silent (A.P j) (A.C j) q n x) :
    x ∈ (A.build U).K (n + 1) :=
  A.inserted U hq ⟨hx, Or.inl hs⟩

lemma silent (j : A.I) (y : Ω) (hy : A.quiet j y) (n : ℕ) :
    (A.build U).Silent (A.P j) (A.C j) (A.p j) n y := by
  rcases hy with h | ⟨z, hz, h⟩
  · exact Or.inl h
  exact Or.inr ⟨z, Or.inr hz, h⟩

lemma fresh (j : A.I) (n : ℕ) (x : Ω) (hx : x ∈ (A.build U).S n (A.p j)) :
    (A.build U).Silent (A.P j) (A.C j) (A.p j) n x ∨
      (A.build U).Fresh (A.P j) (A.C j) (A.p j) (A.r j) n x := by
  rcases hx.2 with hs | ⟨hn, i, hi, rfl⟩
  · exact Or.inl (hs j rfl)
  rcases U.split i j hi with h | ⟨D, ⟨r, hr, hm, hd, hu⟩, hD⟩
  · exact Or.inl (A.silent U _ _ h n)
  refine Or.inr ⟨D, r, by rw [(A.build U).start]; exact hr, hm, hd, hu, ?_⟩
  intro m hmn y hy hne
  rcases hy.2 with hs | ⟨_, k, hk, rfl⟩
  · exact Or.inl (hs j rfl)
  refine Or.inr (hD k hk ?_)
  rintro rfl
  have hlt : m < n := lt_of_le_of_ne hmn (fun h ↦ hne h rfl)
  exact hn ((A.build U).mono hlt (A.inserted U (A.pr j) hy))

lemma special_root (i : A.Task) (hx : A.variableOf i ∈ (A.build U).total) :
    U.root i ∈ (A.build U).total := by
  let L := (A.build U).total
  have hb : (⊥ : IntermediateField E Ω).toSubfield ≤ L :=
    fun x h ↦ (A.build U).mem_total.mpr ⟨0, by rw [(A.build U).start]; exact h⟩
  have hd : A.r (A.label i) ^ A.degree i ∈ L := hb (A.base (A.label i))
  have hd0 : A.r (A.label i) ^ A.degree i ≠ 0 :=
    fun he ↦ A.variable_mem _ (he ▸ (A.C (A.label i)).zero_mem)
  have hw : (A.w (A.degree i) - 1) ^ A.degree i ∈ L :=
    L.pow_mem (L.sub_mem (hb (A.base_w _)) L.one_mem) _
  obtain ⟨_, a, b, he⟩ := U.eqn i
  have hp (c : ℕ) :
      1 + (A.w (A.degree i) - 1) ^ A.degree i * (c : Ω) * A.variableOf i ∈ L :=
    L.add_mem L.one_mem (L.mul_mem (L.mul_mem hw ((c : L).2)) hx)
  have h : U.root i ^ A.degree i ∈ L := by
    have hu : A.r (A.label i) ^ A.degree i * U.root i ^ A.degree i ∈ L :=
      he.symm ▸ L.div_mem (hp a) (hp b)
    simpa only [mul_div_cancel_left₀ _ hd0] using L.div_mem hu hd
  obtain ⟨n, hn⟩ := (A.build U).mem_total.mp h
  by_cases hx : U.root i ∈ (A.build U).K n
  · exact (A.build U).mem_total.mpr ⟨n, hx⟩
  have hs : U.root i ∈ (A.build U).S n (A.degree i) :=
    ⟨hn, Or.inr ⟨hx, i, rfl, rfl⟩⟩
  exact (A.build U).mem_total.mpr ⟨n + 1, A.inserted U (A.pr (A.label i)) hs⟩

structure Geometry where
  B : ℕ → Subring Ω
  J : ℕ → Pair E Ω
  τ : A.I → Gal(Ω/E)
  clear (q : ℕ) : q = 2 ∨ q = 3 → ∀ x : Ω,
    ∃ b ∈ (⊥ : IntermediateField E Ω), b ≠ 0 ∧ b ∈ B q ∧ b * x ∈ B q
  rational (q : ℕ) : q = 2 ∨ q = 3 → ∀ n : ℕ, (n : Ω)⁻¹ ∈ B q
  normB (q : ℕ) : q = 2 ∨ q = 3 → ∀ x : Ω, _root_.IsIntegral (B q) x → x ∈ B q
  normR (j : A.I) : ∀ x : Ω, _root_.IsIntegral (A.R j) x → x ∈ A.R j
  loc (j : A.I) : IsLocalRing (A.R j)
  incl (j : A.I) : B (A.p j) ≤ A.R j
  unit (j : A.I) (x : Ω) : x ≠ 0 → x ∈ A.R j → x⁻¹ ∈ A.R j → (A.P j).UnitAt x
  detect (j : A.I) : ∀ x ∉ A.R j, ∃ D : Order Ω, (∀ y ∈ A.R j, y ≠ 0 → 0 ≤ D.v y) ∧ D.v x < 0
  other (j : A.I) : ∀ x : Ω, x ≠ 0 → ∃ F : Order Ω, (∀ y ∈ A.R j, y ≠ 0 → 0 ≤ F.v y) ∧
    F.v x = 0 ∧ ∃ a ∈ (⊥ : IntermediateField E Ω), a ≠ 0 ∧ F.v a ≠ 0
  tail_mem (x : Ω) : ∀ᶠ i in atTop, x ∈ (J i).H
  tail_reg (q : ℕ) (x : Ω) : ∀ᶠ i in atTop, x ∈ branch (J i) q
  coords (i : ℕ) : (J i).t ∈ (⊥ : IntermediateField E Ω)
  cover (q : ℕ) : q = 2 ∨ q = 3 → ∀ (σ : Gal(Ω/E)) (a b : ℕ → Ω),
    ∃ j, A.p j = q ∧ ∀ i, τ j (a i) = σ (a i) ∧ τ j (b i) = σ (b i)
  regular (j : A.I) (x : Ω) : x ∈ A.R j → ∀ i, τ j x ∈ branch (J i) (A.p j)

variable (G : A.Geometry)

lemma old : (⊥ : IntermediateField E Ω).toSubfield ≤ (A.build U).total :=
  fun x h ↦ (A.build U).mem_total.mpr ⟨0, by rw [(A.build U).start]; exact h⟩

def atLabel (j : A.I) : Germ (A.build U).total := by
  apply Restrict.germ _ (A.R j) (G.detect j)
  intro x hx
  obtain ⟨F, hf, he, a, ha, h⟩ := G.other j x hx
  exact ⟨F, hf, he, a, A.old U ha, h⟩

def assemble : System E Ω where
  I := A.I
  T := A.build U
  p := A.p
  P := A.P
  C := A.C
  r := A.r
  d j := ⟨_, A.old U (A.base j)⟩
  w q := ⟨_, A.old U (A.base_w q)⟩
  B q := (G.B q).comap (A.build U).total.subtype
  U j := (A.R j).comap (A.build U).total.subtype
  G := A.atLabel U G
  J := G.J
  τ := G.τ
  fixed := A.fixed
  pr := A.pr
  gen _ := rfl
  base j := by rw [(A.build U).start]; exact A.base j
  variable_mem := A.variable_mem
  motion := A.motion
  fresh := A.fresh U
  support := A.support
  full := A.full U
  special j := by
    intro x hx hx' hx''
    let i : A.Task := ⟨(j, x), hx, hx', hx''⟩
    obtain ⟨hy, a, b, he⟩ := U.eqn i
    exact ⟨a, b, ⟨_, A.special_root U i x.2⟩,
      fun e ↦ hy (congrArg Subtype.val e), Subtype.ext he⟩
  ring q hq := by
    have hf : IsFractionRing ((G.B q).comap (A.build U).total.subtype) (A.build U).total := by
      apply Restrict.fraction
      intro x
      obtain ⟨b, hb, h⟩ := G.clear q hq x
      exact ⟨b, A.old U hb, h⟩
    have hp : IsPrimitiveRoot ((A.build U).total.subtype
        ⟨_, A.old U (A.base_w q)⟩) q := A.prim _ hq
    exact ⟨hp.of_map_of_injective (Subfield.subtype_injective _), hf,
      Restrict.normal _ _ (G.normB _ hq), G.rational _ hq⟩
  normal j := by
    have := G.loc j
    have hr : IsFractionRing ((A.R j).comap (A.build U).total.subtype) (A.build U).total := by
      apply Restrict.fraction
      intro x
      obtain ⟨b, hb, hn, hc, he⟩ := G.clear _ (A.pr j) x
      exact ⟨b, A.old U hb, hn, G.incl j hc, G.incl j he⟩
    exact ⟨Restrict.localize _ _, Restrict.normal _ _ (G.normR j), fun _ h ↦ G.incl _ h⟩
  units j z hz := G.unit j z (fun h ↦ hz (Subtype.ext h))
  tail_mem := G.tail_mem
  tail_reg := G.tail_reg
  coords i := A.old U (G.coords i)
  cover := G.cover
  regular j x := G.regular j x

include G in
theorem disproof [CharZero Ω] [IsGalois E Ω] [IsAlgClosed Ω] (B : A.Pencils)
    (h₂ : H2.{u}) (h₃ : H3.{u}) : NoMinimum.{u} := by
  obtain ⟨U⟩ := A.select B
  exact disproof_of_system (A.assemble U G) h₂ h₃

end Atlas


namespace Covers

lemma section_open {V W : Scheme.{u}} (f : W ⟶ V) [Etale f]
    (i : V ⟶ W) (hf : i ≫ f = 𝟙 V) : IsOpenImmersion i := by
  let T : W ⟶ pullback f f := pullback.lift (𝟙 W) (f ≫ i) (by simp [hf])
  have hp : IsPullback i i (pullback.diagonal f) T := by
    have h₁ : T ≫ pullback.fst f f = 𝟙 W := pullback.lift_fst _ _ _
    have h₂ : T ≫ pullback.snd f f = f ≫ i := pullback.lift_snd _ _ _
    refine IsPullback.mk' ?_ ?_ ?_
    · apply pullback.hom_ext <;> simp [h₁, h₂]
      rw [← Category.assoc, hf, Category.id_comp]
    · intro Z a b h _
      simpa [hf] using congrArg (fun g ↦ g ≫ f) h
    · intro Z a b h
      have he : a = b := by
        simpa [h₁, h₂] using congrArg (fun g ↦ g ≫ pullback.fst f f) h
      have he' : a = b ≫ f ≫ i := by
        simpa [h₁, h₂] using congrArg (fun g ↦ g ≫ pullback.snd f f) h
      exact ⟨b ≫ f, by rw [Category.assoc, ← he'], by rw [Category.assoc, ← he', he]⟩
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp inferInstance

variable {X : Scheme.{u}} {U V W : FiniteEtaleCovers X}

abbrev underlying (i : U ⟶ V) := i.hom.left

def mk (f : U.obj.left ⟶ V.obj.left) (h : f ≫ V.obj.hom = U.obj.hom) : U ⟶ V :=
  ObjectProperty.homMk (Over.homMk f h)

lemma ext (i j : U ⟶ V) (he : underlying i = underlying j) : i = j := by
  apply ObjectProperty.hom_ext
  exact Over.OverMorphism.ext he

lemma is_etale (f : U ⟶ V) : Etale (underlying f) := by
  have : Etale V.obj.hom := V.property.2
  have : Etale (underlying f ≫ V.obj.hom) := by rw [Over.w]; exact U.property.2
  exact Etale.of_comp _ V.obj.hom

lemma is_finite (f : U ⟶ V) : IsFinite (underlying f) := by
  have : IsFinite V.obj.hom := V.property.1
  have : IsFinite (underlying f ≫ V.obj.hom) := by rw [Over.w]; exact U.property.1
  exact IsFinite.of_comp _ V.obj.hom

lemma graph_open (f : W ⟶ U) (i : U ⟶ W) (hi : i ≫ f = 𝟙 U) :
    IsOpenImmersion (underlying i) := by
  have := is_etale f
  exact section_open (underlying f) _ (congrArg underlying hi)
lemma graph_cover {p : ℕ} (f : W ⟶ U) (j : Fin p → (U ⟶ W)) (hj : ∀ i, j i ≫ f = 𝟙 U)
    (hd : IsColimit (Cofan.mk W (fun i : Fin p ↦ j i))) (x : W.obj.left) :
    ∃ i, x ∈ Set.range (underlying (j i)) := by
  have hi (i : Fin p) := graph_open f (j i) (hj i)
  let V : W.obj.left.Opens :=
    ⟨⋃ i, Set.range (underlying (j i)), isOpen_iUnion (fun i ↦
      (underlying (j i)).isOpenEmbedding.isOpen_range)⟩
  have hc : IsClosed (Set.range V.ι) := by
    rw [Scheme.Opens.range_ι]
    exact isClosed_iUnion_of_finite fun i ↦
      have := is_finite (j i)
      (underlying (j i)).isClosedMap.isClosed_range
  have := IsClosedImmersion.of_isPreimmersion _ hc
  have : IsFinite W.obj.hom := W.property.1
  have : Etale W.obj.hom := W.property.2
  let T : FiniteEtaleCovers X := ⟨Over.mk (V.ι ≫ W.obj.hom),
    show IsFinite (V.ι ≫ W.obj.hom) ∧ Etale (V.ι ≫ W.obj.hom) from
      ⟨inferInstance, inferInstance⟩⟩
  let inc : T ⟶ W := mk V.ι rfl
  have h (i : Fin p) : Set.range (underlying (j i)) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.subset_iUnion (fun k ↦ Set.range (underlying (j k))) i
  have he (i : Fin p) : ∃ u : U ⟶ T, u ≫ inc = j i := by
    let a := IsOpenImmersion.lift V.ι (underlying (j i)) (h i)
    have ha : a ≫ V.ι = underlying (j i) := IsOpenImmersion.lift_fac _ _ _
    have hh : a ≫ (V.ι ≫ W.obj.hom) = U.obj.hom := by
      rw [← Category.assoc, ha, Over.w]
    exact ⟨mk a hh, ext _ _ ha⟩
  choose u hu using he
  let d : W ⟶ T := Cofan.IsColimit.desc hd u
  have he' : d ≫ inc = 𝟙 W := by
    apply Cofan.IsColimit.hom_ext hd
    intro i
    rw [← Category.assoc, Cofan.IsColimit.fac hd u, hu]
    exact (Category.comp_id (j i)).symm
  have hinc : underlying d ≫ V.ι = 𝟙 W.obj.left := congrArg underlying he'
  have hx : x ∈ Set.range V.ι :=
    ⟨underlying d x, congrArg (fun g : W.obj.left ⟶ W.obj.left ↦ g x) hinc⟩
  rw [Scheme.Opens.range_ι] at hx
  exact Set.mem_iUnion.mp hx

lemma lift_pair (f g : W ⟶ U) (hl : IsLimit (BinaryFan.mk f g)) {Z : Scheme.{u}}
    (a b : Z ⟶ U.obj.left) (he : a ≫ U.obj.hom = b ≫ U.obj.hom) :
    ∃ w : Z ⟶ W.obj.left, w ≫ underlying f = a ∧ w ≫ underlying g = b := by
  let r := U.obj.hom
  have : IsFinite r := U.property.1
  have : Etale r := U.property.2
  let T : FiniteEtaleCovers X := ⟨Over.mk (pullback.fst r r ≫ r),
    show IsFinite (pullback.fst r r ≫ r) ∧ Etale (pullback.fst r r ≫ r) from
      ⟨inferInstance, inferInstance⟩⟩
  let A : T ⟶ U := mk (pullback.fst r r) rfl
  let B : T ⟶ U := mk (pullback.snd r r) pullback.condition.symm
  let d : T ⟶ W := BinaryFan.IsLimit.lift hl A B
  have hd₁ : underlying d ≫ underlying f = pullback.fst r r :=
    congrArg underlying (BinaryFan.IsLimit.lift_fst hl A B)
  have hd₂ : underlying d ≫ underlying g = pullback.snd r r :=
    congrArg underlying (BinaryFan.IsLimit.lift_snd hl A B)
  refine ⟨pullback.lift a b he ≫ underlying d, ?_, ?_⟩
  · rw [Category.assoc, hd₁]; exact pullback.lift_fst _ _ _
  · rw [Category.assoc, hd₂]; exact pullback.lift_snd _ _ _
lemma orbit {p : ℕ} (s : U ⟶ U) (f g : W ⟶ U)
    (j : Fin p → (U ⟶ W)) (hj : ∀ i, j i ≫ f = 𝟙 U)
    (he : ∀ i, j i ≫ g = turn s i.val)
    (hl : IsLimit (BinaryFan.mk f g)) (hd : IsColimit (Cofan.mk W (fun i : Fin p ↦ j i)))
    {Z : Scheme.{u}} [Nonempty Z] [Subsingleton Z] (a b : Z ⟶ U.obj.left)
    (hab : a ≫ U.obj.hom = b ≫ U.obj.hom) :
    ∃ i : Fin p, b = a ≫ underlying (turn s i.val) := by
  obtain ⟨w, h₁, h₂⟩ := lift_pair f g hl a b hab
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨i, hi⟩ := graph_cover f j hj hd (w z)
  have := graph_open f (j i) (hj i)
  have hsub : Set.range w ⊆ Set.range (underlying (j i)) := by
    rintro _ ⟨z', rfl⟩
    rwa [Subsingleton.elim z' z]
  let d := IsOpenImmersion.lift _ _ hsub
  have hw : d ≫ underlying (j i) = w := IsOpenImmersion.lift_fac _ _ _
  have hf : underlying (j i) ≫ underlying f = 𝟙 U.obj.left := congrArg underlying (hj i)
  have hg : underlying (j i) ≫ underlying g = underlying (turn s i.val) :=
    congrArg underlying (he i)
  exact ⟨i, by rw [← h₁, ← h₂, ← hw, Category.assoc, hg, Category.assoc d, hf, Category.comp_id]⟩

lemma no_section (s : U ⟶ U) (hs : ∀ r : U ⟶ U, s ≫ r ≠ r) :
    ¬ ∃ a : X ⟶ U.obj.left, a ≫ U.obj.hom = 𝟙 X := by
  rintro ⟨a, ha⟩
  let r : U ⟶ U := mk (U.obj.hom ≫ a) (by rw [Category.assoc, ha, Category.comp_id])
  apply hs r
  apply ext
  change underlying s ≫ U.obj.hom ≫ a = _
  rw [← Category.assoc, Over.w]
  rfl
end Covers



namespace Covers

variable {R : Type u} [CommRing R] {p : ℕ}

def AlgebraWitness (R : Type u) [CommRing R] (p : ℕ) :=
  ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D) (s : D →ₐ[R] D),
    Nontrivial D ∧ Module.Finite R D ∧ Algebra.Etale R D ∧ IsEmpty (D →ₐ[R] R) ∧
    (∀ x : D, s^[p] x = x) ∧
    ∀ (Ω : Type u) [Field Ω] [Algebra R Ω] (a b : D →ₐ[R] Ω),
      ∃ i : Fin p, ∀ x, b x = a (s^[i.val] x)

lemma alg_witness (h : Witness (Spec (.of R)) p) : AlgebraWitness R p := by
  obtain ⟨U, W, s, f, g, j, hs, hj, ht, he, ⟨hl⟩, ⟨hd⟩⟩ := h
  have : IsFinite U.obj.hom := U.property.1
  have : Etale U.obj.hom := U.property.2
  have : IsAffine U.obj.left := isAffine_of_isAffineHom U.obj.hom
  let D := Γ(U.obj.left, ⊤)
  let e : U.obj.left ≅ Spec D := U.obj.left.isoSpec
  let r : CommRingCat.of R ⟶ D := Spec.preimage (e.inv ≫ U.obj.hom)
  let φ : D ⟶ D := Spec.preimage (e.inv ≫ underlying s ≫ e.hom)
  have hr : Spec.map r = e.inv ≫ U.obj.hom := Spec.map_preimage _
  have hp : Spec.map φ = e.inv ≫ underlying s ≫ e.hom := Spec.map_preimage _
  have heq : r ≫ φ = r := by
    apply Spec.map_injective
    rw [Spec.map_comp, hr, hp]
    simp [underlying]
  let : Algebra R D := r.hom.toAlgebra
  let t : D →ₐ[R] D := ⟨φ.hom, fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) x⟩
  have turn_eq (n : ℕ) :
      ∃ ψ : D ⟶ D, Spec.map ψ = e.inv ≫ underlying (turn s n) ≫ e.hom ∧
      ∀ x, ψ.hom x = t^[n] x := by
    induction n with
    | zero =>
      refine ⟨𝟙 D, ?_, fun _ ↦ rfl⟩
      change Spec.map (𝟙 D) = e.inv ≫ 𝟙 _ ≫ e.hom
      simp
    | succ n ih =>
      obtain ⟨ψ, hψ, hψt⟩ := ih
      refine ⟨φ ≫ ψ, ?_, fun x ↦ ?_⟩
      · rw [Spec.map_comp, hψ, hp]
        change _ = e.inv ≫ (underlying (turn s n) ≫ underlying s) ≫ e.hom
        simp
      · exact hψt (t x)
  refine ⟨D, inferInstance, inferInstance, t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! hem
    have heφ : φ = 𝟙 D := by ext; exact Subsingleton.elim _ _
    rw [heφ, Spec.map_id] at hp
    apply hs (𝟙 U)
    rw [Category.comp_id]
    apply ext
    change underlying s = 𝟙 _
    apply (cancel_epi e.inv).mp
    apply (cancel_mono e.hom).mp
    simpa using hp.symm
  · apply RingHom.finite_algebraMap.mp
    apply (IsFinite.SpecMap_iff r).mp
    rw [hr]
    infer_instance
  · apply RingHom.etale_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := r)).mp
    rw [hr]
    infer_instance
  · refine ⟨fun a ↦ no_section s hs ⟨Spec.map (CommRingCat.ofHom a.toRingHom) ≫ e.inv, ?_⟩⟩
    have ha : r ≫ CommRingCat.ofHom a.toRingHom = 𝟙 _ := by
      ext x
      exact a.commutes x
    rw [Category.assoc, ← hr, ← Spec.map_comp, ha, Spec.map_id]
  · intro x
    obtain ⟨ψ, hψ, hψt⟩ := turn_eq p
    rw [ht] at hψ
    have hp' : ψ = 𝟙 D := by
      apply Spec.map_injective
      change Spec.map ψ = e.inv ≫ 𝟙 _ ≫ e.hom at hψ
      simpa using hψ
    rw [← hψt, hp']
    rfl
  · intro Ω _ _ a b
    let A : D ⟶ CommRingCat.of Ω := CommRingCat.ofHom a.toRingHom
    let B : D ⟶ CommRingCat.of Ω := CommRingCat.ofHom b.toRingHom
    have ha : r ≫ A = r ≫ B := by
      ext x
      exact (a.commutes x).trans (b.commutes x).symm
    have eq : (Spec.map A ≫ e.inv) ≫ U.obj.hom = (Spec.map B ≫ e.inv) ≫ U.obj.hom := by
      rw [Category.assoc, Category.assoc, ← hr, ← Spec.map_comp, ← Spec.map_comp, ha]
    have : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
    have : Nonempty (Spec (.of Ω)) := inferInstanceAs (Nonempty (PrimeSpectrum Ω))
    obtain ⟨i, hi⟩ := orbit s f g j hj he hl hd _ _ eq
    obtain ⟨ψ, hψ, hψt⟩ := turn_eq i.val
    have hB : B = ψ ≫ A := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψ]
      simpa using congrArg (fun l ↦ l ≫ e.hom) hi
    refine ⟨i, fun x ↦ ?_⟩
    change B.hom x = A.hom _
    rw [hB, CommRingCat.hom_comp, RingHom.comp_apply, hψt]

end Covers

namespace NoCover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-406718.lean#L192-L205 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/statements/mo-406718.lean

open scoped TensorProduct

open Algebra.TensorProduct

lemma diag_idempotent (R D : Type u) [CommRing R] [CommRing D] [Algebra R D]
    [Algebra.Etale R D] :
    ∃ e : D ⊗[R] D, IsIdempotentElem e ∧
      RingHom.ker (lmul' R (S := D)).toRingHom = Ideal.span {e} := by
  let mu := lmul' R (S := D)
  have hs : Function.Surjective mu := fun x => ⟨1 ⊗ₜ x, by simp [mu, lmul'_apply_tmul]⟩
  let : Algebra (D ⊗[R] D) D := mu.toRingHom.toAlgebra
  have ht : IsScalarTower R (D ⊗[R] D) D :=
    IsScalarTower.of_algebraMap_eq fun r => (mu.commutes r).symm
  have hDE : Algebra.Etale R (D ⊗[R] D) := Algebra.Etale.comp R D _
  have hE : Algebra.Etale (D ⊗[R] D) D := Algebra.Etale.of_restrictScalars R _ _
  have hker := (Algebra.FormallyEtale.iff_of_surjective hs).mp
    (inferInstance : Algebra.FormallyEtale (D ⊗[R] D) D)
  exact (Ideal.isIdempotentElem_iff_of_fg _ (Algebra.FinitePresentation.ker_fG_of_surjective mu hs)).mp hker

variable {R D C : Type u} [CommRing R] [CommRing D] [CommRing C] [IsDomain C]
  [Algebra R D] [Algebra R C] [Algebra.Etale R D]

lemma differ (f g : D →ₐ[R] C) (h : f ≠ g) (Q : Ideal C) (hq : Q ≠ ⊤) :
    ∃ x : D, f x - g x ∉ Q := by
  by_contra! hn
  let L := Algebra.TensorProduct.lift f g (fun _ _ ↦ mul_comm _ _)
  have hL' (x y : D) : L (x ⊗ₜ[R] y) = f x * g y := lift_tmul _ _ _ _ _
  obtain ⟨e, he, hker⟩ := diag_idempotent R D
  have heq : (Ideal.Quotient.mkₐ R Q).comp L =
      ((Ideal.Quotient.mkₐ R Q).comp f).comp (lmul' R) := by
    ext x
    · simp [hL']
    · simp [hL']
      exact (Ideal.Quotient.eq.mpr (hn x)).symm
  have hm : lmul' R e = 0 := by
    change e ∈ RingHom.ker (lmul' R (S := D)).toRingHom
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hL : L e = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map L) with h₀ | h₁
    · exact h₀
    · have eq := DFunLike.congr_fun heq e
      simp only [AlgHom.comp_apply, hm, h₁, map_one, map_zero] at eq
      apply False.elim
      apply hq
      apply (Ideal.eq_top_iff_one Q).mpr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa using eq
  apply h
  ext x
  have hn' : x ⊗ₜ[R] (1 : D) - (1 : D) ⊗ₜ[R] x ∈ Ideal.span {e} := by
    rw [← hker, RingHom.mem_ker]
    simp [lmul'_apply_tmul]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn'
  have := congrArg L hz
  rw [map_mul, hL, mul_zero, map_sub] at this
  simpa [hL', sub_eq_zero] using this.symm

lemma exists_point [IsDomain R] [Nontrivial D] [Module.Finite R D]
    {Ω : Type u} [Field Ω] [Algebra R Ω] [Module.IsTorsionFree R Ω] [IsAlgClosed Ω] :
    Nonempty (D →ₐ[R] Ω) := by
  have hinj := FaithfulSMul.algebraMap_injective R D
  obtain ⟨Q, -, hp, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal R) (⊥ : Ideal D) (Ideal.comap_bot_of_injective _ hinj).le
  have : Module.IsTorsionFree R (D ⧸ Q) := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    rw [RingHom.injective_iff_ker_eq_bot]
    refine le_bot_iff.mp ?_
    intro x hx
    rw [← hq]
    change algebraMap R D x ∈ Q
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mp (RingHom.mem_ker.mp hx)
  exact ⟨(IsAlgClosed.lift (S := D ⧸ Q)).comp (Ideal.Quotient.mkₐ R Q)⟩
lemma eigen [IsDomain R] {p : ℕ} (hp : p = 2 ∨ p = 3)
    (w : R) (hw : IsPrimitiveRoot w p)
    (s : D →ₐ[R] D) (ht : ∀ x, s^[p] x = x)
    (f : D →ₐ[R] C) (hf : f.comp s ≠ f)
    (Q : Ideal C) [Q.IsPrime] (hq : (3 : C) ∉ Q) :
    ∃ x : D, s x = algebraMap R D w * x ∧ f x ∉ Q := by
  obtain ⟨x, hx⟩ := differ _ _ hf Q (Ideal.IsPrime.ne_top inferInstance)
  change f (s x) - f x ∉ Q at hx
  rcases hp with rfl | rfl
  · refine ⟨s x - x, ?_, by rwa [map_sub]⟩
    have ht' : s (s x) = x := ht x
    rw [map_sub, ht', hw.eq_neg_one_of_two_right, map_neg, map_one]
    ring
  · have e₃ : w ^ 2 + w + 1 = 0 := by
      apply (mul_eq_zero.mp (show (w ^ 2 + w + 1) * (w - 1) = 0 by
        linear_combination hw.pow_eq_one)).resolve_right
      exact sub_ne_zero.mpr (hw.ne_one (by decide))
    let z := algebraMap R D w
    have hz : z ^ 2 + z + 1 = 0 := by
      simpa [z] using congrArg (algebraMap R D) e₃
    have hz' : z ^ 3 = 1 := by
      simpa [z] using congrArg (algebraMap R D) hw.pow_eq_one
    have hs : s z = z := s.commutes w
    have ht' : s (s (s x)) = x := ht x
    let a := x + z ^ 2 * s x + z * s (s x)
    let b := x + z * s x + z ^ 2 * s (s x)
    have ha : s a = z * a := by
      simp only [a, map_add, map_mul, map_pow, hs, ht']
      linear_combination -s x * hz'
    have hb : s b = z ^ 2 * b := by
      simp only [b, map_add, map_mul, map_pow, hs, ht']
      linear_combination -(s x + z * s (s x)) * hz'
    by_cases h : f a ∈ Q
    · refine ⟨b ^ 2, ?_, ?_⟩
      · rw [map_pow, hb, mul_pow, ← pow_mul]
        change z ^ 4 * b ^ 2 = z * b ^ 2
        rw [show z ^ 4 = z ^ 3 * z by ring, hz', one_mul]
      · intro h'
        have hb' : f b ∈ Q := ‹Q.IsPrime›.mem_of_pow_mem 2 (by rwa [← map_pow])
        have hl : 3 * (s x - x) = (z - 1) * a + (z ^ 2 - 1) * b := by
          dsimp [a, b]
          linear_combination -(x + (2 * z - 3) * s x + (z ^ 2 - z) * s (s x)) * hz
        apply hx
        refine (‹Q.IsPrime›.mem_or_mem ?_).resolve_left hq
        rw [← map_sub, ← map_ofNat f 3, ← map_mul, hl, map_add, map_mul, map_mul]
        exact Q.add_mem (Q.mul_mem_left _ h) (Q.mul_mem_left _ hb')
    · exact ⟨a, ha, h⟩
section

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [Algebra R K] [Algebra R Ω]
  [IsScalarTower R K Ω] [IsGalois K Ω] [IsDomain R] [IsFractionRing R K]
  [IsIntegrallyClosed R]

lemma fixed (z : Ω) (hz : ∀ σ : Gal(Ω/K), σ z = z) :
    ∃ a : K, algebraMap K Ω a = z :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr hz)

omit [IsDomain R] in
lemma scalar (z : Ω) (hi : _root_.IsIntegral R z)
    (hz : ∀ σ : Gal(Ω/K), σ z = z) : ∃ a : R, algebraMap R Ω a = z := by
  obtain ⟨b, rfl⟩ := fixed z hz
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap K Ω).injective).mp hi)
  exact ⟨a, IsScalarTower.algebraMap_apply R K Ω a⟩

lemma injection (R K Ω : Type u) [CommRing R] [IsDomain R] [Field K] [Field Ω]
    [Algebra R K] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
    [IsFractionRing R K] : Function.Injective (algebraMap R Ω) := by
  rw [IsScalarTower.algebraMap_eq R K Ω]
  exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)

omit [Algebra.Etale R D] in
lemma moving [Module.Finite R D] [IsEmpty (D →ₐ[R] R)]
    (f : D →ₐ[R] Ω) : ∃ σ : Gal(Ω/K), ∃ x, σ (f x) ≠ f x := by
  by_contra! h
  let r := IsScalarTower.toAlgHom R R Ω
  let e : R ≃ₐ[R] r.range := AlgEquiv.ofInjective r (injection R K Ω)
  have hr (x : D) : f x ∈ r.range := by
    exact scalar (f x) ((Algebra.IsIntegral.isIntegral x).map f) (fun σ ↦ h σ x)
  exact isEmptyElim (e.symm.toAlgHom.comp (f.codRestrict r.range hr))

lemma unit_eigen [Module.Finite R D]
    {p : ℕ} (hp : p = 2 ∨ p = 3) (h3 : IsUnit (3 : R))
    (w : R) (hw : IsPrimitiveRoot w p)
    (s : D →ₐ[R] D) (ht : ∀ x, s^[p] x = x)
    (f : D →ₐ[R] Ω) (hf : f.comp s ≠ f)
    (hσ : ∀ σ : Gal(Ω/K), ∃ i : Fin p, ∀ x, σ (f x) = f (s^[i.val] x))
    (P : Ideal R) [P.IsPrime] :
    ∃ (x : D) (b : R), s x = algebraMap R D w * x ∧ b ∉ P ∧ algebraMap R Ω b = f x ^ p := by
  let C := integralClosure R Ω
  let g : D →ₐ[R] C := f.codRestrict C fun x ↦ (Algebra.IsIntegral.isIntegral x).map f
  have hg : g.comp s ≠ g := by
    intro h
    apply hf
    ext x
    exact congrArg Subtype.val (DFunLike.congr_fun h x)
  have hin : Function.Injective (algebraMap R C) := by
    intro a b h
    exact injection R K Ω (by simpa using congrArg Subtype.val h)
  obtain ⟨Q, hQ, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := C) P (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hin]; exact bot_le)
  have hn : (3 : C) ∉ Q := by
    intro h
    exact hQ.ne_top (Q.eq_top_of_isUnit_mem h (by rw [← map_ofNat (algebraMap R C) 3]; exact h3.map _))
  obtain ⟨x, hx, hx'⟩ := eigen hp w hw s ht g hg Q hn
  have hfix (σ : Gal(Ω/K)) : σ (f x ^ p) = f x ^ p := by
    obtain ⟨i, hi⟩ := hσ σ
    rw [map_pow, hi, ← map_pow]
    have h (n : ℕ) : s^[n] x ^ p = x ^ p := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← map_pow, ih, map_pow, hx, mul_pow,
          ← map_pow, hw.pow_eq_one, map_one, one_mul]
    rw [h, map_pow]
  obtain ⟨b, hb⟩ := scalar (R := R) (f x ^ p) (((Algebra.IsIntegral.isIntegral x).map f).pow p) hfix
  refine ⟨x, b, hx, ?_, hb⟩
  rw [← hq]
  intro h
  have he : algebraMap R C b = g x ^ p := by
    apply Subtype.ext
    rw [Subalgebra.coe_algebraMap, Subalgebra.coe_pow]
    exact hb
  exact hx' (hQ.mem_of_pow_mem p (by rw [← he]; exact h))
omit [IsGalois K Ω] [IsIntegrallyClosed R] in
lemma fixed_root {p : ℕ} [NeZero p] {w : R} (hw : IsPrimitiveRoot w p)
    {x : Ω} {v : K} (he : algebraMap K Ω v ^ p = x ^ p)
    (h : x ≠ 0) (σ : Gal(Ω/K)) : σ x = x := by
  have hn : algebraMap K Ω v ≠ 0 := fun h' ↦ (pow_ne_zero p h)
    (he.symm.trans (by rw [h', zero_pow (NeZero.ne _)]))
  obtain ⟨i, -, hi⟩ := (hw.map_of_injective (injection R K Ω)).eq_pow_of_pow_eq_one
    (ξ := x / algebraMap K Ω v) (by rw [div_pow, he, div_self (pow_ne_zero _ h)])
  have hi' := (eq_div_iff hn).mp hi
  rw [← hi', IsScalarTower.algebraMap_apply R K Ω, map_mul, map_pow, σ.commutes, σ.commutes]

omit [Algebra.Etale R D] [Algebra R K] [IsScalarTower R K Ω] [IsGalois K Ω]
  [IsDomain R] [IsFractionRing R K] [IsIntegrallyClosed R] in
lemma act {p : ℕ} (w : R) (s : D →ₐ[R] D) (f : D →ₐ[R] Ω)
    (σ : Gal(Ω/K)) (i : Fin p) (hi : ∀ x, σ (f x) = f (s^[i.val] x)) {x : D}
    (hx : s x = algebraMap R D w * x) :
    σ (f x) = algebraMap R Ω w ^ i.val * f x := by
  rw [hi]
  suffices ∀ n : ℕ, f (s^[n] x) = algebraMap R Ω w ^ n * f x from this i.val
  intro n
  have a (m : ℕ) : s^[m] x = algebraMap R D w ^ m * x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, s.commutes, hx, pow_succ, mul_assoc]
  rw [a, map_mul, map_pow, f.commutes]

lemma obstruction [Nontrivial D] [Module.Finite R D] [IsEmpty (D →ₐ[R] R)]
    {p : ℕ} (hp : p = 2 ∨ p = 3) (h3 : IsUnit (3 : R))
    (w : R) (hw : IsPrimitiveRoot w p) (s : D →ₐ[R] D) (ht : ∀ x, s^[p] x = x)
    (f : D →ₐ[R] Ω)
    (hσ : ∀ σ : Gal(Ω/K), ∃ i : Fin p, ∀ x, σ (f x) = f (s^[i.val] x)) :
    ∃ d : R, d ≠ 0 ∧ (¬ ∃ v : K, v ^ p = algebraMap R K d) ∧
      ∀ P : Ideal R, P.IsPrime → ∃ (y : K) (b : R), b ∉ P ∧
        algebraMap R K d * y ^ p = algebraMap R K b := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨σ, x, hx⟩ := moving (K := K) f
  obtain ⟨i, hi⟩ := hσ σ
  have hf : f.comp s ≠ f := by
    intro h
    apply hx
    rw [hi]
    suffices ∀ n : ℕ, f (s^[n] x) = f x from this i.val
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← AlgHom.comp_apply, h, ih]
  obtain ⟨a, d, ha, hd, he⟩ := unit_eigen hp h3 w hw s ht f hf hσ ⊥
  have hd' : d ≠ 0 := hd
  have hn : f a ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne p)] at he
    exact hd' ((injection R K Ω) (he.trans (map_zero _).symm))
  refine ⟨d, hd', ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have ht' : algebraMap K Ω v ^ p = f a ^ p := by
      rw [← map_pow, hv, ← IsScalarTower.algebraMap_apply R K Ω, he]
    have ht'' := (act w s f σ i hi ha).symm.trans (fixed_root hw ht' hn σ)
    have hi' : i.val ≠ 0 := by
      intro h
      exact hx (by rw [hi, h]; rfl)
    exact (hw.map_of_injective (injection R K Ω)).pow_ne_one_of_pos_of_lt hi' i.isLt
      ((mul_right_cancel₀ hn) (ht''.trans (one_mul _).symm))
  · intro P hP
    obtain ⟨c, b, hc, hb, he'⟩ := unit_eigen hp h3 w hw s ht f hf hσ P
    have hz (τ : Gal(Ω/K)) : τ (f c / f a) = f c / f a := by
      obtain ⟨j, hj⟩ := hσ τ
      rw [map_div₀, act w s f τ j hj hc, act w s f τ j hj ha, mul_div_mul_left]
      exact pow_ne_zero _ ((hw.map_of_injective (injection R K Ω)).ne_zero (NeZero.ne _))
    obtain ⟨y, hy⟩ := fixed _ hz
    refine ⟨y, b, hb, ?_⟩
    apply (algebraMap K Ω).injective
    rw [map_mul, map_pow, hy, ← IsScalarTower.algebraMap_apply R K Ω,
      ← IsScalarTower.algebraMap_apply R K Ω, he, he', div_pow,
      mul_div_cancel₀ _ (pow_ne_zero p hn)]

end

lemma model {K R : Type u} [Field K] [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] [IsIntegrallyClosed R] :
    ModelOf K (Spec (.of R)) := by
  let : Algebra R (Spec (.of R)).functionField := instAlgebraCarrierFunctionFieldSpec (.of R)
  have : IsFractionRing R (Spec (.of R)).functionField := functionField_isFractionRing_of_affine (.of R)
  refine ⟨inferInstance, ⟨IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl R)⟩, ?_⟩
  intro x
  refine ⟨inferInstance, ?_⟩
  change PrimeSpectrum R at x
  have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl
      (by intro a ha; exact mem_nonZeroDivisors_of_ne_zero fun h ↦ ha (h ▸ x.asIdeal.zero_mem))
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso (.of R) x).symm.commRingCatIsoToRingEquiv

lemma lower_bound {K R : Type u} [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] {p : ℕ}
    (hp : p = 2 ∨ p = 3) (h3 : IsUnit (3 : R)) (w : R) (hw : IsPrimitiveRoot w p)
    (h : Witness (Spec (.of R)) p) :
    ∃ d : R, d ≠ 0 ∧ (¬ ∃ v : K, v ^ p = algebraMap R K d) ∧
      ∀ P : Ideal R, P.IsPrime → ∃ (y : K) (b : R), b ∉ P ∧
        algebraMap R K d * y ^ p = algebraMap R K b := by
  obtain ⟨D, _, _, s, _, _, _, _, ht, orbit⟩ := Covers.alg_witness h
  let Ω := AlgebraicClosure K
  have : IsGalois K Ω := IsAlgClosure.isGalois _ _
  have : Module.IsTorsionFree R Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (injection R K Ω)
  obtain ⟨f⟩ := exists_point (D := D) (R := R) (Ω := Ω)
  apply obstruction hp h3 w hw s ht f
  intro σ
  exact orbit Ω f ((σ.restrictScalars R).toAlgHom.comp f)

end NoCover

theorem no_witness : H3.{u} := by
  rintro K _ _ p w B hp hw ⟨hf, hn, hi, hd⟩
  refine ⟨Spec (.of B), NoCover.model, ?_⟩
  intro h
  have h3 : IsUnit (3 : B) := by
    refine IsUnit.of_mul_eq_one (⟨(3 : K)⁻¹, by simpa using hi 3⟩ : B) ?_
    apply Subtype.ext
    change algebraMap B K 3 * (3 : K)⁻¹ = 1
    rw [map_ofNat, mul_inv_cancel₀ (by norm_num : (3 : K) ≠ 0)]
  have hw' : _root_.IsIntegral B w := by
    apply _root_.IsIntegral.of_pow (n := p) (by omega)
    rw [hw.pow_eq_one]
    exact isIntegral_one
  obtain ⟨w', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hw'
  obtain ⟨d, hd', hh, hh'⟩ := NoCover.lower_bound (K := K) hp h3 w'
    (hw.of_map_of_injective (IsFractionRing.injective B K)) h
  apply hh
  apply hd _
  · exact (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hd'
  intro S hS _ he
  let P := (IsLocalRing.maximalIdeal S).comap (Subring.inclusion he)
  obtain ⟨y, b, hb, hy⟩ := hh' P inferInstance
  have hu : IsUnit (Subring.inclusion he b) := IsLocalRing.notMem_maximalIdeal.mp hb
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  have hz' : algebraMap B K b * (z : K) = 1 := congrArg Subtype.val hz
  refine ⟨y, ?_, by rw [hy]; exact he b.2, by rw [hy, inv_eq_of_mul_eq_one_right hz']; exact z.2⟩
  intro e
  rw [e, zero_pow (by omega : p ≠ 0), mul_zero] at hy
  rw [← hy, zero_mul] at hz'
  exact zero_ne_one hz'

namespace Kummer
open Polynomial
open scoped IntermediateField Algebra

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-485676.lean#L226-L238 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/statements/mo-485676.lean
lemma isEtale_adjoinRoot {R : Type u} [CommRing R] (Q : R[X]) (hQ : Q.Monic)
    (hQ' : IsUnit (aeval (AdjoinRoot.root Q) (derivative Q))) :
    Algebra.Etale R (AdjoinRoot Q) := by
  let P : StandardEtalePair R := ⟨Q, hQ, derivative Q, ⟨1, 0, 1, by simp⟩⟩
  have hunit : IsUnit (AdjoinRoot.mk Q (derivative Q)) := by
    rwa [← AdjoinRoot.aeval_eq]
  let e₁ : P.Ring ≃ₐ[R] Localization.Away (AdjoinRoot.mk Q (derivative Q)) :=
    P.equivAwayAdjoinRoot
  let e₂ : Localization.Away (AdjoinRoot.mk Q (derivative Q)) ≃ₐ[R] AdjoinRoot Q :=
    ((IsLocalization.atUnits (AdjoinRoot Q) (Submonoid.powers (AdjoinRoot.mk Q (derivative Q)))
      (S := Localization.Away (AdjoinRoot.mk Q (derivative Q)))
      (by rintro _ ⟨n, rfl⟩; exact hunit.pow n)).symm).restrictScalars R
  exact Algebra.Etale.of_equiv (e₁.trans e₂)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-321517.lean#L324-L366 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/statements/mo-321517.lean
section
open scoped nonZeroDivisors TensorProduct
open Algebra.TensorProduct
private lemma integrallyClosed_of_etale_domain (A B : Type u) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [IsIntegrallyClosed A] [Algebra.Etale A B] :
    IsIntegrallyClosed B := by
  let K := FractionRing A
  let T := B ⊗[A] K
  let M := Algebra.algebraMapSubmonoid B A⁰
  have hi : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hm : M ≤ B⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  let : IsLocalization M T := IsLocalization.tensor K A⁰
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hm
  let : Algebra K T := Algebra.TensorProduct.rightAlgebra
  let : Algebra.Etale K T := Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight A K B)
  let : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
  let : Field T := (isField_of_isIntegral_of_isField' (Field.toIsField K)).toField
  let : FaithfulSMul B T :=
    (faithfulSMul_iff_algebraMap_injective B T).mpr (IsLocalization.injective T hm)
  let : IsFractionRing B T := IsFractionRing.of_field B T fun z => by
    obtain ⟨⟨b, a⟩, h⟩ := IsLocalization.surj M z
    exact ⟨b, a, (eq_div_iff (IsLocalization.map_units T a).ne_zero).mpr h⟩
  apply (isIntegrallyClosed_iff T).mpr
  intro z hz
  let F := TensorProduct.toIntegralClosure A B K
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := A) (S := B) (B := K)).surjective ⟨z, hz⟩
  have hF : ∀ x, ∃ b, algebraMap B T b = (F x : T) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b y =>
      obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).mp
        (inferInstance : IsIntegrallyClosed A) y.property
      refine ⟨a • b, ?_⟩
      change (a • b) ⊗ₜ[A] (1 : K) = b ⊗ₜ[A] (y : K)
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by simp [ha, hb]⟩
  obtain ⟨b, hb⟩ := hF t
  exact ⟨b, hb.trans (congrArg Subtype.val ht)⟩

end

variable {R K L : Type u} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [IsFractionRing R K]

include K in
lemma fraction_adjoin {x : L} (hx : K[x] = ⊤) : IsFractionRing R[x] L := by
  apply IsFractionRing.of_field
  intro y
  have aux : ∃ a : R, a ≠ 0 ∧ algebraMap R L a * y ∈ R[x] := by
    have hy : y ∈ K[x] := hx.symm ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem t ht => exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin (R := R) ht⟩
    | algebraMap t =>
      obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective R t
      have hb := mem_nonZeroDivisors_iff_ne_zero.mp hb
      refine ⟨b, hb, ?_⟩
      rw [← h, IsScalarTower.algebraMap_apply R K L, ← map_mul,
        mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb),
        ← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb =>
      obtain ⟨s, hs, h⟩ := ha
      obtain ⟨t, ht, h'⟩ := hb
      refine ⟨s*t, mul_ne_zero hs ht, ?_⟩
      rw [map_mul]
      convert (Algebra.adjoin R {x}).add_mem ((Algebra.adjoin R {x}).mul_mem ((Algebra.adjoin R {x}).algebraMap_mem t) h)
        ((Algebra.adjoin R {x}).mul_mem ((Algebra.adjoin R {x}).algebraMap_mem s) h') using 1
      ring
    | mul a b _ _ ha hb =>
      obtain ⟨s, hs, h⟩ := ha
      obtain ⟨t, ht, h'⟩ := hb
      refine ⟨s*t, mul_ne_zero hs ht, ?_⟩
      rw [map_mul, mul_mul_mul_comm]
      exact (Algebra.adjoin R {x}).mul_mem h h'
  obtain ⟨a, ha, h⟩ := aux
  refine ⟨⟨_, h⟩, ⟨_, (Algebra.adjoin R {x}).algebraMap_mem a⟩, ?_⟩
  have ne : algebraMap R L a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha)
  exact (mul_div_cancel_left₀ y ne).symm

lemma finite_etale [IsIntegrallyClosed R] {x : L} (hx : K[x] = ⊤)
    {P : R[X]} (hP : P.Monic) (he : aeval x P = 0)
    (hd : P.natDegree = Module.finrank K L)
    (hu : IsUnit (aeval (AdjoinRoot.root P) (derivative P))) :
    Module.Finite R (integralClosure R L) ∧ Algebra.Etale R (integralClosure R L) := by
  have hI : _root_.IsIntegral R x := ⟨P, hP, he⟩
  have hK := hI.tower_top (A := K)
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have hm : P = minpoly R x := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hI) hP
      (minpoly.isIntegrallyClosed_dvd hI he)
    rw [hd, ← (minpoly.monic hI).natDegree_map (algebraMap R K),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' K hI,
      ← IntermediateField.adjoin.finrank hK,
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hK.isAlgebraic).mpr hx,
      IntermediateField.finrank_top']
  let b := Algebra.adjoin.powerBasis' hI
  have hb : P = minpoly R b.gen := by
    rw [← minpoly.algHom_eq (Algebra.adjoin R {x}).val Subtype.val_injective]
    dsimp [b]
    rw [Algebra.adjoin.powerBasis'_gen]
    exact hm
  let e := AdjoinRoot.equiv' P b (by rw [← hb, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by rw [hb]; exact minpoly.aeval _ _)
  have := isEtale_adjoinRoot P hP hu
  have : Algebra.Etale R R[x] := Algebra.Etale.of_equiv e
  have : Module.Finite R R[x] := b.finite
  have := integrallyClosed_of_etale_domain R R[x]
  have := fraction_adjoin (R := R) hx
  have := IsIntegralClosure.of_isIntegrallyClosed R[x] R L
  let g := IsIntegralClosure.equiv R R[x] L (integralClosure R L)
  exact ⟨Module.Finite.of_surjective g.toLinearMap g.surjective, Algebra.Etale.of_equiv g⟩

def poly (p : ℕ) (w z : R) : R[X] :=
  if p = 2 then X ^ 2 - X - C z
  else X ^ 3 + C (w ^ 2 - 1) * X ^ 2 - C (w ^ 2) * X - C z

lemma poly_monic {p : ℕ} (hp : p = 2 ∨ p = 3) (w z : R) :
    (poly p w z).Monic ∧ (poly p w z).natDegree = p := by
  have hd : (poly p w z).natDegree ≤ p := by
    rcases hp with rfl | rfl <;> norm_num [poly] <;> compute_degree!
  have hc : (poly p w z).coeff p = 1 := by
    rcases hp with rfl | rfl <;>
      norm_num [poly, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_X,
        -map_pow, -map_sub]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one p hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (hc ▸ one_ne_zero)⟩

lemma primitive_three {w : R} (hw : IsPrimitiveRoot w 3) : w ^ 2 + w + 1 = 0 := by
  have h := hw.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at h
  linear_combination h

lemma poly_eval {p : ℕ} (hp : p = 2 ∨ p = 3) {w : R} (hw : IsPrimitiveRoot w p)
    (z : R) {S : Type u} [CommRing S] [Algebra R S] (t : S) :
    (algebraMap R S w - 1) ^ p * aeval t (poly p w z) =
      (1 + (algebraMap R S w - 1) * t) ^ p - algebraMap R S (1 + (w - 1) ^ p * z) := by
  rcases hp with rfl | rfl
  · rw [hw.eq_neg_one_of_two_right]
    simp [poly]
    ring
  have h := congrArg (algebraMap R S) (primitive_three hw)
  simp only [map_add, map_pow, map_one, map_zero] at h
  let v := algebraMap R S w
  have hw3 : (v - 1) ^ 2 * v ^ 2 = -3 := by
    linear_combination (v^2 - 3*v + 3) * h
  have hv3 : (v - 1) * (v ^ 2 - 1) = 3 := by
    linear_combination (v - 2) * h
  norm_num [poly]
  linear_combination -(v - 1) * t * hw3 + (v - 1) ^ 2 * t ^ 2 * hv3

lemma poly_deriv {p : ℕ} (hp : p = 2 ∨ p = 3) {w : R} (hw : IsPrimitiveRoot w p)
    (z : R) {S : Type u} [CommRing S] [Algebra R S] (t : S) :
    aeval t (derivative (poly p w z)) =
      -(algebraMap R S w ^ 2) * (1 + (algebraMap R S w - 1) * t) ^ (p - 1) := by
  rcases hp with rfl | rfl
  · rw [hw.eq_neg_one_of_two_right]
    norm_num [poly, derivative_X_pow]
    rw [map_ofNat]
    ring
  have h := congrArg (algebraMap R S) (primitive_three hw)
  simp only [map_add, map_pow, map_one, map_zero] at h
  let v := algebraMap R S w
  have hw3 : (v - 1) ^ 2 * v ^ 2 = -3 := by
    linear_combination (v^2 - 3*v + 3) * h
  norm_num [poly, derivative_X_pow, -map_pow, -map_sub]
  simp only [map_ofNat, map_sub, map_pow, map_one, aeval_X]
  linear_combination t ^ 2 * hw3 + 2 * t * (v - 1) * h

lemma poly_unit {p : ℕ} (hp : p = 2 ∨ p = 3) {w : R} (hw : IsPrimitiveRoot w p)
    (z : R) (hu : IsUnit (1 + (w - 1) ^ p * z)) :
    IsUnit (aeval (AdjoinRoot.root (poly p w z)) (derivative (poly p w z))) := by
  let P := poly p w z
  let f := algebraMap R (AdjoinRoot P)
  have hn : p ≠ 0 := by omega
  have h := poly_eval hp hw z (AdjoinRoot.root P)
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, mul_zero, eq_comm, sub_eq_zero] at h
  rw [poly_deriv hp hw]
  have h' := (isUnit_pow_iff hn).mp (h.symm ▸ hu.map f :
    IsUnit ((1 + (f w - 1) * AdjoinRoot.root P) ^ p))
  exact (((hw.isUnit hn).map f).pow 2).neg.mul (h'.pow _)

theorem kummer_etale [IsIntegrallyClosed R] {p : ℕ} (hp : p = 2 ∨ p = 3)
    {w : R} (hw : IsPrimitiveRoot w p) (z : R) (hu : IsUnit (1 + (w - 1) ^ p * z))
    (u : L) (he : u ^ p = algebraMap R L (1 + (w - 1) ^ p * z))
    (hg : K[u] = ⊤) (hf : Module.finrank K L = p) :
    Module.Finite R (integralClosure R L) ∧ Algebra.Etale R (integralClosure R L) := by
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hne : algebraMap R L w - 1 ≠ 0 :=
    sub_ne_zero.mpr ((hw.map_of_injective hi).ne_one (by omega))
  let x := (u - 1) / (algebraMap R L w - 1)
  have hux : 1 + (algebraMap R L w - 1) * x = u := by
    dsimp [x]; rw [mul_div_cancel₀ _ hne]; ring
  have hg' : K[x] = ⊤ := by
    rw [eq_top_iff, ← hg, Algebra.adjoin_le_iff]
    rintro _ (rfl : _ = u)
    rw [← hux, IsScalarTower.algebraMap_apply R K L]
    let A := Algebra.adjoin K {x}
    exact A.add_mem A.one_mem (A.mul_mem (A.sub_mem (A.algebraMap_mem _) A.one_mem)
      (Algebra.subset_adjoin (Set.mem_singleton _)))
  refine finite_etale hg' (poly_monic hp w z).1 ?_ ((poly_monic hp w z).2.trans hf.symm)
    (poly_unit hp hw z hu)
  have h := poly_eval hp hw z x
  rw [hux, he, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hne)

end Kummer
namespace Kummer
open TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] {K : Type u} [Field K]
  (e : X.functionField ≃+* K)

def chart (U : X.Opens) [Nonempty U] : Γ(X, U) →+* K :=
  e.toRingHom.comp (X.germToFunctionField U).hom

def localMap (x : X) : X.presheaf.stalk x →+* K :=
  e.toRingHom.comp (algebraMap _ X.functionField)

lemma fraction_range {R : Type u} [CommRing R] [Algebra R X.functionField]
    [IsFractionRing R X.functionField] :
    IsFractionRing (e.toRingHom.comp (algebraMap R X.functionField)).range K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective R (e.symm z)
  refine ⟨⟨e (algebraMap _ _ a), a, rfl⟩, ⟨e (algebraMap _ _ b), b, rfl⟩, ?_⟩
  change z = e (algebraMap _ _ a) / e (algebraMap _ _ b)
  rw [← map_div₀, h, e.apply_symm_apply]

lemma local_props (x : X) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    IsLocalRing (localMap e x).range ∧ IsIntegrallyClosed (localMap e x).range ∧
    IsFractionRing (localMap e x).range K := by
  let f := localMap e x
  have hf : Function.Injective f := e.injective.comp (IsFractionRing.injective _ _)
  let g : X.presheaf.stalk x ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he ↦ hf (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
  have h : IsLocalRing f.range := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    obtain ⟨a, rfl⟩ := g.surjective x
    simpa using (IsLocalRing.isUnit_or_isUnit_one_sub_self a).imp
      (fun h ↦ h.map g) (fun h ↦ h.map g)
  exact ⟨h,
    IsIntegrallyClosed.of_equiv g, fraction_range (R := X.presheaf.stalk x) e⟩

lemma res {U V : X.Opens} [Nonempty U] [Nonempty V] (le : V ≤ U) (a : Γ(X, U)) :
    chart e V (X.presheaf.map (homOfLE le).op a) = chart e U a :=
  congrArg e (X.presheaf.germ_res_apply (homOfLE le) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)) a)

lemma germ {V : X.Opens} [Nonempty V] {x : X} (hx : x ∈ V) (a : Γ(X, V)) :
    localMap e x (X.presheaf.germ V x hx a) = chart e V a :=
  congrArg e (X.algebraMap_germ_eq_germToFunctionField hx a)

lemma common (U : X.Opens) [Nonempty U] (x : X) :
    ∃ g : K, g ≠ 0 ∧ g ∈ (localMap e x).range ∧
      ∀ a ∈ (chart e U).range, ∃ n : ℕ, g ^ n * a ∈ (localMap e x).range := by
  let V := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange _
  have hx : x ∈ V := X.affineCover.covers x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have hg (W : X.Opens) [Nonempty W] : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)
  obtain ⟨f, hle, hf⟩ := hV.exists_basicOpen_le (⟨_, hg U⟩ : U) (hg V)
  have : Nonempty (X.basicOpen f) := ⟨⟨_, hf⟩⟩
  have hn : f ≠ 0 := by
    intro h
    subst f
    rw [X.basicOpen_zero] at hf
    exact hf.elim
  have hi : Function.Injective (chart e V) := e.injective.comp (X.germToFunctionField_injective V)
  refine ⟨chart e V f, fun h ↦ hn (hi (h.trans (map_zero _).symm)), ⟨_, germ e hx f⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  have := hV.isLocalization_basicOpen f
  obtain ⟨n, b, he⟩ := IsLocalization.Away.surj f (X.presheaf.map (homOfLE hle).op a)
  refine ⟨n, X.presheaf.germ V x hx b, ?_⟩
  rw [germ, mul_comm, ← res e hle, ← res e (X.basicOpen_le f) b,
    ← res e (X.basicOpen_le f) f, ← map_pow, ← map_mul]
  exact congrArg (chart e _) he.symm

end Kummer

namespace Kummer
open TopologicalSpace
variable {X : Scheme.{u}} [IsIntegral X] {K : Type u} [Field K]
  (e : X.functionField ≃+* K)

lemma normal_open (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] : IsIntegrallyClosed Γ(X, U) := by
  apply isIntegrallyClosed_ofLocalizationMaximal
  intro m hm _
  let y : PrimeSpectrum Γ(X, U) := ⟨m, inferInstance⟩
  let x : U := ⟨hU.fromSpec y, by
    rw [← SetLike.mem_coe, hU.range_fromSpec.symm]
    exact Set.mem_range_self y⟩
  have he : hU.primeIdealOf x = y :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf x)
  let _hA := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have : IsLocalization.AtPrime (X.presheaf.stalk x) m := by
    have hh := hU.isLocalization_stalk x
    rw [he] at hh
    exact hh
  have := hn x
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv m.primeCompl (X.presheaf.stalk x) (Localization.AtPrime m)).toRingEquiv

lemma chart_fraction {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    let : Algebra Γ(X, U) K := (chart e U).toAlgebra
    IsFractionRing Γ(X, U) K := by
  let : Algebra Γ(X, U) K := (chart e U).toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  exact IsFractionRing.of_algEquiv
    (show X.functionField ≃ₐ[Γ(X, U)] K from { e with commutes' := fun _ ↦ rfl })

lemma extend {x : X} {a : K} (ha : a ∈ (localMap e x).range) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, ∀ _ : Nonempty V,
      V ≤ U → a ∈ (chart e V).range := by
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨U, hu, c, rfl⟩ := X.presheaf.exists_germ_eq b
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  exact ⟨U, hu, fun _ _ h ↦ ⟨_, (res e h c).trans (germ e hu c).symm⟩⟩

def Nice (p : ℕ) (d : K) (U : X.Opens) [Nonempty U] : Prop :=
  ∃ (w z : Γ(X, U)) (y : K), IsPrimitiveRoot w p ∧ y ≠ 0 ∧ IsUnit (1 + (w-1)^p * z) ∧
    d * y ^ p = chart e U (1 + (w-1)^p * z)

lemma spread (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {w d : K} (hp : p = 2 ∨ p = 3) (hw : IsPrimitiveRoot w p)
    (hd : ¬ ∃ y : K, y ^ p = d) (x : X) (y z : K) (hy : y ≠ 0)
    (hz : z ∈ (localMap e x).range) (he : d * y ^ p = 1 + (w - 1) ^ p * z)
    (hi : (d * y ^ p)⁻¹ ∈ (localMap e x).range) :
    ∃ (U : X.affineOpens), x ∈ U.1 ∧ ∃ _ : Nonempty U.1, Nice e p d U.1 := by
  obtain ⟨V, hv, hv'⟩ := extend e hz
  obtain ⟨W, hw', hw''⟩ := extend e hi
  have h : x ∈ V ⊓ W := ⟨hv, hw'⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open h (V ⊓ W).isOpen
  have hu : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨v, hv⟩ := hv' U hu (le_trans (show U ≤ V ⊓ W from hle) inf_le_left)
  obtain ⟨b, hb⟩ := hw'' U hu (le_trans (show U ≤ V ⊓ W from hle) inf_le_right)
  let : Algebra Γ(X, U) K := (chart e U).toAlgebra
  have := chart_fraction e hU
  have := normal_open hn hU
  have hw0 : _root_.IsIntegral Γ(X, U) w :=
    _root_.IsIntegral.of_pow (n := p) (by omega) (by rw [hw.pow_eq_one]; exact isIntegral_one)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hw0
  change chart e U r = w at hr
  have hf : Function.Injective (chart e U) := e.injective.comp (X.germToFunctionField_injective U)
  have hr' : IsPrimitiveRoot r p :=
    IsPrimitiveRoot.of_map_of_injective (hr.symm ▸ hw) hf
  have he' : d * y ^ p = chart e U (1 + (r - 1)^p * v) := by
    rw [he, map_add, map_mul, map_pow, map_sub, map_one, hr, hv]
  refine ⟨⟨U, hU⟩, hx, hu, r, v, y, hr', hy, IsUnit.of_mul_eq_one b (hf ?_), he'⟩
  have hd0 : d ≠ 0 := fun he ↦ hd ⟨0, by rw [zero_pow (by omega : p ≠ 0), he]⟩
  rw [map_mul, ← he', hb, map_one, mul_inv_cancel₀ (mul_ne_zero hd0 (pow_ne_zero _ hy))]

end Kummer

namespace Kummer
open TopologicalSpace
variable {X : Scheme.{u}} [IsIntegral X] {K : Type u} [Field K]
    (e : X.functionField ≃+* K)
    (L : Type u) [Field L] [Algebra K L]

def point : Spec (CommRingCat.of L) ⟶ X :=
  Spec.map (CommRingCat.ofHom ((algebraMap K L).comp e.toRingHom)) ≫
    X.fromSpecStalk (genericPoint X)

lemma generic (x : Spec (CommRingCat.of L)) : point e L x = genericPoint X := by
  rw [point, Scheme.Hom.comp_apply]
  exact (congrArg _ (Subsingleton.elim _ _)).trans Scheme.fromSpecStalk_closedPoint

instance : QuasiSeparated (point e L) := by infer_instance
instance : QuasiCompact (point e L) := by
  constructor
  intro U _ _
  exact Set.finite_univ.subset (Set.subset_univ _) |>.isCompact

lemma preimage (U : X.Opens) [Nonempty U] :
    (point e L) ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro x _
  change point e L x ∈ U
  rw [generic]
  exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

def sections (U : X.Opens) [Nonempty U] :
    Γ(Spec (CommRingCat.of L), (point e L) ⁻¹ᵁ U) ≅ CommRingCat.of L :=
  (asIso ((Spec (CommRingCat.of L)).presheaf.map (eqToHom (preimage e L U).symm).op)) ≪≫
    Scheme.ΓSpecIso _

lemma image (U : X.Opens) [Nonempty U] :
    (point e L).app U ≫ (sections e L U).hom =
      CommRingCat.ofHom ((algebraMap K L).comp (chart e U)) := by
  let f : X.functionField ⟶ CommRingCat.of L := CommRingCat.ofHom ((algebraMap K L).comp e.toRingHom)
  have hu : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  let m := X.fromSpecStalk (genericPoint X)
  have hm : ⊤ ≤ m ⁻¹ᵁ U := by
    apply le_of_eq
    symm
    apply (IsLocalRing.closedPoint_mem_iff _).mp
    change X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint _) ∈ U
    rwa [Scheme.fromSpecStalk_closedPoint]
  have h1 : m.appLE U ⊤ hm = X.germToFunctionField U ≫ (Scheme.ΓSpecIso _).inv := by
    dsimp [m, Scheme.Hom.appLE]
    rw [Scheme.fromSpecStalk_app hu, Category.assoc, Category.assoc, ← Functor.map_comp]
    have hi : ∀ i : Opposite.op (⊤ : (Spec X.functionField).Opens) ⟶ Opposite.op ⊤,
        (Spec X.functionField).presheaf.map i = 𝟙 _ := by
      intro i
      rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]
    rw [hi, Category.comp_id]
  have h2 : (Spec.map f).appLE ⊤ ⊤ (by simp) = (Spec.map f).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  change (point e L).app U ≫ _ ≫ _ = _
  rw [← Category.assoc]
  change (Spec.map f ≫ m).appLE U ⊤ _ ≫ _ = _
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map f) m U ⊤ ⊤ hm (by simp),
    h1, h2, Category.assoc, Scheme.ΓSpecIso_naturality]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

lemma transport {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    [Algebra R L] (g : T ≃ₐ[R] L) (h : Algebra.Etale R (integralClosure R L)) :
    Algebra.Etale R (integralClosure R T) := by
  let S := integralClosure R T
  let : Algebra S L := (g.toRingEquiv.toRingHom.comp (algebraMap S T)).toAlgebra
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [show algebraMap S L (algebraMap R S x) =
      g (algebraMap S T (algebraMap R S x)) from rfl, ← IsScalarTower.algebraMap_apply,
      g.commutes]
  have := IsIntegralClosure.of_algEquiv S g (fun _ ↦ rfl)
  exact Algebra.Etale.of_equiv (IsIntegralClosure.equiv R (integralClosure R L) L S)

open scoped Algebra

lemma etale_app (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {d : K} (hp : p = 2 ∨ p = 3)
    (a : L) (ha : a ^ p = algebraMap K L d)
    (hg : K[a] = ⊤) (hf : Module.finrank K L = p)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) (hnice : Nice e p d U) :
    ((point e L).fromNormalization.app U).hom.Etale := by
  obtain ⟨w, z, y, hw, hy, hu, he⟩ := hnice
  let : Algebra Γ(X, U) K := (chart e U).toAlgebra
  let : Algebra Γ(X, U) L := Algebra.compHom L (chart e U)
  have : IsScalarTower Γ(X, U) K L := IsScalarTower.of_algebraMap_eq' rfl
  have := chart_fraction e hU
  have := normal_open hn hU
  have h' : K[a * algebraMap K L y] = ⊤ := by
    rw [eq_top_iff, ← hg, Algebra.adjoin_le_iff]
    intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    let A := Algebra.adjoin K {a * algebraMap K L y}
    change a ∈ A
    have h := A.mul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (A.algebraMap_mem y⁻¹)
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel₀ hy, map_one, mul_one] using h
  have he' : (a * algebraMap K L y) ^ p = algebraMap Γ(X, U) L (1 + (w-1)^p * z) := by
    rw [mul_pow, ha, ← map_pow, ← map_mul, he]
    rfl
  have het := (kummer_etale hp hw z hu _ he' h' hf).2
  let f := point e L
  let T := Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)
  let : Algebra Γ(X, U) T := (f.app U).hom.toAlgebra
  let g : T ≃+* L := (sections e L U).commRingCatIsoToRingEquiv
  have hg : ∀ x : Γ(X,U), g (algebraMap Γ(X,U) T x) = algebraMap Γ(X,U) L x :=
    fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (image e L U)) x
  have htt := transport L (AlgEquiv.ofRingEquiv hg) het
  rw [Scheme.Hom.fromNormalization_app _ hU]
  apply (RingHom.Etale.respectsIso.cancel_right_isIso _ _).mpr
  exact RingHom.etale_algebraMap.mpr htt

omit [IsIntegral X] in
lemma restrict_etale {Y : Scheme.{u}} {f : Y ⟶ X} [IsAffineHom f]
    (U : X.Opens) (hU : IsAffineOpen U) (h : (f.app U).hom.Etale) :
    Etale (f ∣_ U) := by
  have : IsAffine U := hU
  have : IsAffine (f ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hU
  apply (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mpr
  rw [morphismRestrict_appTop]
  apply (RingHom.Etale.respectsIso.cancel_right_isIso _ _).mpr
  rwa [U.ι_image_top]

lemma cover_etale (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {d : K} (hp : p = 2 ∨ p = 3)
    (a : L) (ha : a ^ p = algebraMap K L d)
    (hg : K[a] = ⊤) (hf : Module.finrank K L = p)
    (hc : ∀ x : X, ∃ (U : X.affineOpens), x ∈ U.1 ∧ ∃ _ : Nonempty U.1, Nice e p d U.1) :
    IsFinite (point e L).fromNormalization ∧ Etale (point e L).fromNormalization := by
  choose U hx hu hv using hc
  have he : Etale (point e L).fromNormalization := by
    have := HasRingHomProperty.instIsZariskiLocalAtTarget @Etale.{u}
    apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Etale) (fun x ↦ (U x).1)
    · apply top_unique
      intro x _
      exact le_iSup (fun x ↦ (U x).1) x (hx x)
    · intro x
      exact restrict_etale _ (U x).2 (etale_app e L hn hp a ha hg hf _ (U x).2 (hv x))
  exact ⟨(IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨inferInstance, inferInstance⟩, he⟩

end Kummer

namespace Kummer
variable {X Y : Scheme.{u}} {F L : Type u} [Field F] [Field L]

def evalAt (t : Spec (CommRingCat.of L) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ t ⁻¹ᵁ V) :
    Γ(Y, V) →+* L :=
  (t.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom

lemma eval_ext {V : Y.Opens} (hv : IsAffineOpen V)
    (a b : Spec (CommRingCat.of F) ⟶ Y) (ha : ⊤ ≤ a ⁻¹ᵁ V) (hb : ⊤ ≤ b ⁻¹ᵁ V)
    (he : evalAt a V ha = evalAt b V hb) : a = b := by
  have h : a.appLE V ⊤ ha = b.appLE V ⊤ hb := by
    apply (cancel_mono (Scheme.ΓSpecIso _).hom).mp
    exact CommRingCat.hom_ext he
  apply (cancel_epi (isAffineOpen_top _).fromSpec).mp
  rw [← hv.SpecMap_appLE_fromSpec a (isAffineOpen_top _) ha,
    ← hv.SpecMap_appLE_fromSpec b (isAffineOpen_top _) hb, h]

lemma eval_comp (a : Spec (CommRingCat.of F) ⟶ Y) (g : Y ⟶ X) (U : X.Opens)
    (ha : ⊤ ≤ (a ≫ g) ⁻¹ᵁ U) :
    evalAt (a ≫ g) U ha = (evalAt a (g ⁻¹ᵁ U) ha).comp (g.app U).hom := by
  unfold evalAt
  rw [Scheme.Hom.comp_appLE, Category.assoc]
  rfl

lemma eval_map (t : Spec (CommRingCat.of L) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ t ⁻¹ᵁ V)
    (b : L →+* F) (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom b) ≫ t) ⁻¹ᵁ V) :
    evalAt (Spec.map (CommRingCat.ofHom b) ≫ t) V h' = b.comp (evalAt t V h) := by
  let f := CommRingCat.ofHom b
  change ((Spec.map f ≫ t).appLE _ _ _ ≫ _).hom = _
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map f) t V ⊤ ⊤ h (by simp)]
  have h2 : (Spec.map f).appLE ⊤ ⊤ (by simp) = (Spec.map f).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  rw [h2, Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-130401.R1.H1.lean#L84-L95 (via LTS Wiki)
theorem injective_of_algebraic {R S T : Type u} [CommRing R] [CommRing S] [IsDomain S]
    [CommRing T] [Algebra R S] [Algebra.IsAlgebraic R S] (f : S →+* T)
    (hf : Function.Injective (f.comp (algebraMap R S))) : Function.Injective f := by
  refine (RingHom.injective_iff_ker_eq_bot f).2 (eq_bot_iff.mpr ?_)
  intro x hx
  change x = 0
  by_contra hn
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  have hz : f x = 0 := RingHom.mem_ker.mp hx
  apply hr (hf (a₂ := 0) ?_)
  simp [RingHom.comp_apply, hd, hz]

set_option maxHeartbeats 800000 in
lemma lift_point {t : Spec (CommRingCat.of L) ⟶ Y} {g : Y ⟶ X} [IsIntegralHom g]
    [IsIntegral Y] [IsIntegral X] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (ht : ⊤ ≤ t ⁻¹ᵁ (g ⁻¹ᵁ U))
    (hf : let : Algebra Γ(Y, g ⁻¹ᵁ U) L := (evalAt t _ ht).toAlgebra
          IsFractionRing Γ(Y, g ⁻¹ᵁ U) L)
    (a : Spec (CommRingCat.of F) ⟶ Y)
    (ha : ⊤ ≤ (a ≫ g) ⁻¹ᵁ U)
    (hi : Function.Injective (evalAt (a ≫ g) U ha)) :
    ∃ b : L →+* F, Spec.map (CommRingCat.ofHom b) ≫ t = a := by
  let V := g ⁻¹ᵁ U
  have hv : IsAffineOpen V := IsAffineHom.isAffine_preimage _ hU
  have : Nonempty V :=
    ⟨⟨t (IsLocalRing.closedPoint L), ht (show IsLocalRing.closedPoint L ∈ ⊤ from trivial)⟩⟩
  let : Algebra Γ(Y, V) L := (evalAt t V ht).toAlgebra
  let : Algebra Γ(X, U) Γ(Y,V) := (g.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, U) Γ(Y,V) := ⟨g.isIntegral_app U hU⟩
  let c := evalAt a V ha
  rw [eval_comp] at hi
  have hc : Function.Injective c := injective_of_algebraic (R := Γ(X,U)) c hi
  let b : L →+* F := IsFractionRing.lift hc
  have h : ⊤ ≤ (Spec.map (CommRingCat.ofHom b) ≫ t) ⁻¹ᵁ V := fun _ _ ↦ ht trivial
  refine ⟨b, eval_ext hv _ a h ha ?_⟩
  rw [eval_map t V ht]
  exact RingHom.ext (fun x ↦ IsFractionRing.lift_algebraMap hc x)

lemma mono_point {t : Spec (CommRingCat.of L) ⟶ Y} {V : Y.Opens}
    (ht : ⊤ ≤ t ⁻¹ᵁ V)
    (hf : let : Algebra Γ(Y, V) L := (evalAt t _ ht).toAlgebra
          IsFractionRing Γ(Y, V) L)
    (a b : L →+* F) (h : Spec.map (CommRingCat.ofHom a) ≫ t =
      Spec.map (CommRingCat.ofHom b) ≫ t) : a = b := by
  let : Algebra Γ(Y, V) L := (evalAt t V ht).toAlgebra
  apply IsFractionRing.ringHom_ext (A := Γ(Y, V))
  have ha : ⊤ ≤ (Spec.map (CommRingCat.ofHom a) ≫ t) ⁻¹ᵁ V := fun _ _ ↦ ht trivial
  have hb : ⊤ ≤ (Spec.map (CommRingCat.ofHom b) ≫ t) ⁻¹ᵁ V := fun _ _ ↦ ht trivial
  have he : a.comp (evalAt t V ht) = b.comp (evalAt t V ht) := by
    rw [← eval_map t _ ht a ha, ← eval_map t _ ht b hb]
    congr
  exact DFunLike.congr_fun he

lemma integral_fraction {R T S K : Type u} [CommRing R] [IsDomain R] [CommRing T] [CommRing S]
    [Algebra R T] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [Algebra.IsAlgebraic K L] (g : T ≃ₐ[R] L)
    (f : S ≃+* integralClosure R T) (a : S →+* L) (ha : ∀ x, a x = g (f x)) :
    let : Algebra S L := a.toAlgebra
    IsFractionRing S L := by
  let : Algebra S L := a.toAlgebra
  have hi : Function.Injective a := by
    intro x y h
    rw [ha, ha] at h
    exact f.injective (Subtype.ext (g.injective h))
  have : FaithfulSMul S L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  apply IsFractionRing.of_field
  intro x
  have halg := (IsFractionRing.isAlgebraic_iff R K L (x := x)).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨b, hb, he⟩ := halg.exists_integral_multiple
  rw [Algebra.smul_def] at he
  have h (z : L) (hz : _root_.IsIntegral R z) : ∃ s, a s = z := by
    obtain ⟨s, hs⟩ := f.surjective ⟨g.symm z, hz.map g.symm.toAlgHom⟩
    refine ⟨s, ?_⟩
    rw [ha, hs]
    exact g.apply_symm_apply _
  obtain ⟨s, hs⟩ := h _ he
  obtain ⟨t, ht⟩ := h (algebraMap R L b) isIntegral_algebraMap
  refine ⟨s, t, ?_⟩
  change x = a s / a t
  rw [hs, ht, mul_div_cancel_left₀]
  rw [IsScalarTower.algebraMap_apply R K L]
  exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb)

variable [IsIntegral X] {K : Type u} [Field K] (e : X.functionField ≃+* K)
    (L : Type u) [Field L] [Algebra K L]

lemma hits (U : X.Opens) [Nonempty U] :
    ⊤ ≤ (point e L).toNormalization ⁻¹ᵁ ((point e L).fromNormalization ⁻¹ᵁ U) := by
  change ⊤ ≤ ((point e L).toNormalization ≫ (point e L).fromNormalization) ⁻¹ᵁ U
  rw [Scheme.Hom.toNormalization_fromNormalization, preimage]

set_option maxHeartbeats 800000 in
lemma generic_fraction [Algebra.IsAlgebraic K L] {U : X.Opens} [Nonempty U]
    (hU : IsAffineOpen U) :
    let f := point e L
    let : Algebra Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) L :=
      (evalAt f.toNormalization _ (hits e L U)).toAlgebra
    IsFractionRing Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) L := by
  let : Algebra Γ(X, U) K := (chart e U).toAlgebra
  let : Algebra Γ(X, U) L := Algebra.compHom L (chart e U)
  have : IsScalarTower Γ(X, U) K L := IsScalarTower.of_algebraMap_eq' rfl
  have := chart_fraction e hU
  let f := point e L
  let T := Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)
  let : Algebra Γ(X, U) T := (f.app U).hom.toAlgebra
  let g : T ≃+* L := (sections e L U).commRingCatIsoToRingEquiv
  have hg : ∀ x : Γ(X,U), g (algebraMap Γ(X,U) T x) = algebraMap Γ(X,U) L x :=
    fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (image e L U)) x
  refine integral_fraction (K := K) (AlgEquiv.ofRingEquiv hg)
    (f.normalizationObjIso hU).commRingCatIsoToRingEquiv
    (evalAt f.toNormalization _ (hits e L U)) ?_
  intro x
  have he := congrArg (fun m ↦ m ≫ (sections e L U).hom) (f.normalizationObjIso_hom_val hU)
  change _ = _ ≫ _ ≫ _ at he
  rw [← Category.assoc _ _ (Scheme.ΓSpecIso _).hom] at he
  erw [Scheme.Hom.appLE_map f.toNormalization _ (eqToHom (preimage e L U).symm).op] at he
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he.symm) x

variable [Algebra.IsAlgebraic K L]

lemma lift_generic (b : L →+* F) (a : Spec (CommRingCat.of F) ⟶ (point e L).normalization)
    (ha : a ≫ (point e L).fromNormalization =
      Spec.map (CommRingCat.ofHom b) ≫ point e L) :
    ∃ c : L →+* F, Spec.map (CommRingCat.ofHom c) ≫ (point e L).toNormalization = a ∧
      c.comp (algebraMap K L) = b.comp (algebraMap K L) := by
  let U := (X.affineCover.f (X.affineCover.idx (genericPoint X))).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have : Nonempty U := ⟨⟨_, X.affineCover.covers (genericPoint X)⟩⟩
  have ht : ⊤ ≤ (a ≫ (point e L).fromNormalization) ⁻¹ᵁ U := by
    rw [ha]
    exact fun _ _ ↦ (preimage e L U).ge trivial
  have hi : Function.Injective (evalAt (a ≫ (point e L).fromNormalization) U ht) := by
    have he : evalAt (a ≫ (point e L).fromNormalization) U ht =
        b.comp (evalAt (point e L) U (preimage e L U).ge) := by
      rw [← eval_map _ _ _ b (ha ▸ ht)]
      congr
    rw [he]
    have h : evalAt (point e L) U (preimage e L U).ge =
        (algebraMap K L).comp (chart e U) :=
      congrArg CommRingCat.Hom.hom ((Category.assoc _ _ _).trans (image e L U))
    rw [h]
    exact b.injective.comp ((algebraMap K L).injective.comp
      (e.injective.comp (X.germToFunctionField_injective U)))
  obtain ⟨c, hc⟩ := lift_point hU (hits e L U) (generic_fraction e L hU) a ht hi
  refine ⟨c, hc, ?_⟩
  rw [← hc, Category.assoc, Scheme.Hom.toNormalization_fromNormalization] at ha
  simp only [point, ← Category.assoc, cancel_mono, ← Spec.map_comp] at ha
  have eq := congrArg CommRingCat.Hom.hom (Spec.map_injective ha)
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  exact DFunLike.congr_fun eq x

lemma generic_mono (a b : L →+* F) (he :
    Spec.map (CommRingCat.ofHom a) ≫ (point e L).toNormalization =
    Spec.map (CommRingCat.ofHom b) ≫ (point e L).toNormalization) : a = b := by
  let U := (X.affineCover.f (X.affineCover.idx (genericPoint X))).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have : Nonempty U := ⟨⟨_, X.affineCover.covers (genericPoint X)⟩⟩
  exact mono_point (hits e L U) (generic_fraction e L hU) _ _ he

end Kummer

namespace Kummer
open scoped Algebra

structure Generator (K L : Type u) [Field K] [Field L] [Algebra K L] (p : ℕ) (d : K) where
  a : L
  w : K
  σ : Gal(L/K)
  hp : 1 < p
  hw : IsPrimitiveRoot w p
  ha : a ^ p = algebraMap K L d
  hn : a ≠ 0
  hg : K[a] = ⊤
  hf : Module.finrank K L = p
  hs : σ a = algebraMap K L w * a

open Polynomial in
lemma exists_generator {K : Type u} [Field K] {p : ℕ} {d w : K}
    (hp : p = 2 ∨ p = 3) (hw : IsPrimitiveRoot w p) (hd : ¬ ∃ x, x ^ p = d) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Nonempty (Generator K L p d) := by
  have h : Nat.Prime p := by rcases hp with rfl | rfl <;> decide
  have : NeZero p := ⟨h.ne_zero⟩
  let P := X ^ p - C d
  have : Fact (Irreducible P) :=
    ⟨X_pow_sub_C_irreducible_of_prime h (fun x hx ↦ hd ⟨x, hx⟩)⟩
  let a := AdjoinRoot.root P
  have ha : a ^ p = algebraMap K (AdjoinRoot P) d := by
    have hh : aeval a P = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simpa [P, sub_eq_zero] using hh
  have hn : a ≠ 0 := by
    intro e
    apply hd
    refine ⟨0, (algebraMap K (AdjoinRoot P)).injective ?_⟩
    rw [map_pow, map_zero, ← ha, e]
  refine ⟨AdjoinRoot P, inferInstance, inferInstance, ⟨a, w,
    autAdjoinRootXPowSubC p d hw.toRootsOfUnity,
    h.one_lt, hw, ha, hn, AdjoinRoot.adjoinRoot_eq_top, ?_, ?_⟩⟩
  · rw [(AdjoinRoot.powerBasis' (monic_X_pow_sub_C d h.ne_zero)).finrank,
      AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]
  · rw [autAdjoinRootXPowSubC_root, Algebra.smul_def]
    rfl

namespace Generator

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {p : ℕ} {d : K}
    (D : Generator K L p d)

lemma action (n : ℕ) : (D.σ ^ n) D.a = (algebraMap K L D.w) ^ n * D.a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, AlgEquiv.commutes, D.hs,
      pow_succ, mul_assoc]

include D in
lemma ext_hom {F : Type u} [Field F] (b c : L →+* F)
    (hc : c.comp (algebraMap K L) = b.comp (algebraMap K L)) (he : c D.a = b D.a) :
    c = b := by
  ext z
  have hz : z ∈ K[D.a] := D.hg.symm ▸ Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem x h => rwa [Set.mem_singleton_iff.mp h]
  | algebraMap t => exact DFunLike.congr_fun hc t
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

lemma period : D.σ ^ p = 1 := by
  have e := D.ext_hom (RingHom.id L) (D.σ ^ p).toRingEquiv.toRingHom
    (RingHom.ext fun x ↦ (D.σ ^ p).commutes x)
    (by change (D.σ ^ p) D.a = D.a; rw [D.action, ← map_pow, D.hw.pow_eq_one, map_one, one_mul])
  exact AlgEquiv.ext (fun x ↦ DFunLike.congr_fun e x)

def rot (i : ℕ) : L →+* L := (D.σ ^ i).toRingEquiv.toRingHom

lemma free {F : Type u} [Field F] (b : L →+* F) (i j : Fin p)
    (he : b.comp (D.rot i) = b.comp (D.rot j)) : i = j := by
  have e : (D.σ ^ (i : ℕ)) D.a = (D.σ ^ (j : ℕ)) D.a :=
    b.injective (DFunLike.congr_fun he D.a)
  rw [D.action, D.action] at e
  exact Fin.ext ((D.hw.map_of_injective (algebraMap K L).injective).pow_inj i.isLt j.isLt
    (mul_right_cancel₀ D.hn e))

lemma orbit {F : Type u} [Field F] (b c : L →+* F)
    (hc : c.comp (algebraMap K L) = b.comp (algebraMap K L)) :
    ∃ i : Fin p, c = b.comp (D.rot i) := by
  have hn : b D.a ≠ 0 := (map_ne_zero b).mpr D.hn
  have h : (c D.a / b D.a) ^ p = 1 := by
    rw [div_pow, ← map_pow, ← map_pow, D.ha, show c (algebraMap K L d) =
      b (algebraMap K L d) from DFunLike.congr_fun hc d, div_self]
    rw [← D.ha, map_pow]
    exact pow_ne_zero _ hn
  have : NeZero p := ⟨(Nat.zero_lt_of_lt D.hp).ne'⟩
  obtain ⟨i, hi, he⟩ := ((D.hw.map_of_injective (algebraMap K L).injective).map_of_injective
    b.injective).eq_pow_of_pow_eq_one h
  refine ⟨⟨i, hi⟩, D.ext_hom _ _ (hc.trans ?_) ?_⟩
  · exact RingHom.ext fun x ↦ congrArg b ((D.σ ^ i).commutes x).symm
  · change c D.a = b ((D.σ ^ i) D.a)
    rw [D.action, map_mul, map_pow, he, div_mul_cancel₀ _ hn]

lemma moves (c : L →+* L) (hc : c.comp (algebraMap K L) = algebraMap K L) :
    (D.rot 1).comp c ≠ c := by
  obtain ⟨i, rfl⟩ := D.orbit (RingHom.id L) c hc
  intro he
  have h : (D.σ ^ (i : ℕ)) (D.σ D.a) = (D.σ ^ (i : ℕ)) D.a := by
    rw [← AlgEquiv.mul_apply, ← pow_succ, pow_succ', AlgEquiv.mul_apply]
    have h1 : (D.σ ^ 1) ((D.σ ^ (i : ℕ)) D.a) = (D.σ ^ (i : ℕ)) D.a :=
      DFunLike.congr_fun he D.a
    rwa [pow_one] at h1
  have h' := (D.σ ^ (i : ℕ)).injective h
  rw [D.hs] at h'
  have hn := (D.hw.map_of_injective (algebraMap K L).injective).ne_one D.hp
  exact hn (mul_right_cancel₀ D.hn (h'.trans (one_mul _).symm))

end Generator
end Kummer

namespace Kummer

variable {X V : Scheme.{u}} {L : Type u} [Field L]

def OrbitData (t : Spec (CommRingCat.of L) ⟶ V) (g : V ⟶ X) (s : V ⟶ V) (p : ℕ) : Prop :=
  s ≫ g = g ∧ turn s p = 𝟙 V ∧ (∀ r : V ⟶ V, r ≫ g = g → s ≫ r ≠ r) ∧
    ∀ (F : Type u) [Field F] (b : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L))
      (a : Spec (CommRingCat.of F) ⟶ V), a ≫ g = b ≫ t ≫ g →
      ∃! i : Fin p, a = b ≫ t ≫ turn s i

variable [IsIntegral X] {K : Type u} [Field K] [Algebra K L]
    (e : X.functionField ≃+* K) {p : ℕ} {d : K} (D : Generator K L p d)

lemma rot_comp (n : ℕ) :
    Spec.map (CommRingCat.ofHom (D.rot n)) ≫ point e L = point e L := by
  rw [point, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  exact (D.σ ^ n).commutes _

def deck : (point e L).normalization ⟶ (point e L).normalization :=
  (point e L).normalizationDesc
    (Spec.map (CommRingCat.ofHom (D.rot 1)) ≫ (point e L).toNormalization)
    (point e L).fromNormalization (by rw [Category.assoc,
      Scheme.Hom.toNormalization_fromNormalization, rot_comp])

lemma deck_turn (n : ℕ) :
    (point e L).toNormalization ≫ turn (deck e D) n =
      Spec.map (CommRingCat.ofHom (D.rot n)) ≫ (point e L).toNormalization := by
  induction n with
  | zero =>
    rw [turn, Category.comp_id, Generator.rot, pow_zero]
    exact (Category.id_comp _).symm.trans
      (congrArg (fun f ↦ f ≫ _) (Spec.map_id (CommRingCat.of L)).symm)
  | succ n ih =>
    have hd : (point e L).toNormalization ≫ deck e D =
        Spec.map (CommRingCat.ofHom (D.rot 1)) ≫ (point e L).toNormalization :=
      Scheme.Hom.toNormalization_normalizationDesc ..
    rw [turn, ← Category.assoc, ih, Category.assoc, hd, ← Category.assoc, ← Spec.map_comp]
    congr 2

omit [IsIntegral X] in
lemma turn_comp (g : V ⟶ X) (s : V ⟶ V) (h : s ≫ g = g) (n : ℕ) : turn s n ≫ g = g := by
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih => rw [turn, Category.assoc, h, ih]

lemma deck_data : OrbitData (point e L).toNormalization
    (point e L).fromNormalization (deck e D) p := by
  have : Module.Finite K L := Module.finite_of_finrank_pos
    (D.hf.symm ▸ Nat.zero_lt_of_lt D.hp)
  have hg : deck e D ≫ (point e L).fromNormalization = (point e L).fromNormalization :=
    Scheme.Hom.normalizationDesc_comp ..
  refine ⟨hg, ?_, ?_, ?_⟩
  · apply Scheme.Hom.normalization.hom_ext (point e L) _ _ (point e L).fromNormalization _
      (turn_comp _ _ hg p) (Category.id_comp _)
    rw [deck_turn, Category.comp_id, Generator.rot, D.period]
    exact (congrArg (fun z ↦ z ≫ _) (Spec.map_id (CommRingCat.of L))).trans (Category.id_comp _)
  · intro r hr he
    obtain ⟨c, hc, hk⟩ := lift_generic e L (RingHom.id L) ((point e L).toNormalization ≫ r)
      (by rw [Category.assoc, hr, Scheme.Hom.toNormalization_fromNormalization]
          exact ((congrArg (fun z ↦ z ≫ _) (Spec.map_id (CommRingCat.of L))).trans
            (Category.id_comp _)).symm)
    have ht := deck_turn e D 1
    rw [turn, turn, Category.id_comp] at ht
    apply D.moves c hk
    apply generic_mono e L
    rw [show CommRingCat.ofHom ((D.rot 1).comp c) =
      CommRingCat.ofHom c ≫ CommRingCat.ofHom (D.rot 1) from rfl,
      Spec.map_comp, Category.assoc, hc, ← Category.assoc, ← ht, Category.assoc, he]
  · intro F _ b a ha
    rw [← Spec.map_preimage b] at ha ⊢
    rw [Scheme.Hom.toNormalization_fromNormalization] at ha
    obtain ⟨c, hc, hk⟩ := lift_generic e L (Spec.preimage b).hom a ha
    have h (i : Fin p) :
        a = Spec.map (Spec.preimage b) ≫ (point e L).toNormalization ≫ turn (deck e D) i ↔
          c = (Spec.preimage b).hom.comp (D.rot i) := by
      rw [deck_turn, ← Category.assoc, ← Spec.map_comp, ← hc]
      exact ⟨generic_mono e L _ _, fun h ↦ congrArg
        (fun f : L →+* F ↦ Spec.map (CommRingCat.ofHom f) ≫ (point e L).toNormalization) h⟩
    obtain ⟨i, hi⟩ := D.orbit _ _ hk
    exact ⟨i, (h i).mpr hi, fun j hj ↦ D.free _ j i (((h j).mp hj).symm.trans hi)⟩
end Kummer

namespace Kummer

variable {X V : Scheme.{u}} {L : Type u} [Field L] {p : ℕ}
    {t : Spec (CommRingCat.of L) ⟶ V} {g : V ⟶ X} {s : V ⟶ V}
    (D : OrbitData t g s p)

def graph (i : Fin p) : V ⟶ pullback g g :=
  pullback.lift (𝟙 V) (turn s i.val)
    ((Category.id_comp _).trans (turn_comp g s D.1 i).symm)

lemma graph_fst (i : Fin p) : graph D i ≫ pullback.fst g g = 𝟙 V :=
  pullback.lift_fst ..

lemma graph_snd (i : Fin p) : graph D i ≫ pullback.snd g g = turn s i :=
  pullback.lift_snd ..

variable [Etale g]

instance (i : Fin p) : IsOpenImmersion (graph D i) :=
  Covers.section_open _ _ (graph_fst D i)

lemma graph_at (w : ↥(pullback g g)) (hw : pullback.fst g g w ∈ Set.range t) :
    ∃! i : Fin p, w ∈ Set.range (graph D i) := by
  obtain ⟨v, hv⟩ := hw
  let r := pullback.fst g g
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback v w hv
  let F := (pullback t r).residueField z
  let c := (pullback t r).fromSpecResidueField z
  let b := c ≫ pullback.fst t r
  let y := c ≫ pullback.snd t r
  let a := y ≫ pullback.snd g g
  have hy : y ≫ pullback.fst g g = b ≫ t := by
    dsimp [y, b, r]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have he : a ≫ g = b ≫ t ≫ g := by
    rw [← Category.assoc b, ← hy, Category.assoc, ← pullback.condition, ← Category.assoc y]
  have hr (x : Spec F) : y x = w := by
    rw [show y = c ≫ pullback.snd t r from rfl, Scheme.Hom.comp_apply]
    exact (congrArg (pullback.snd t r) (Scheme.fromSpecResidueField_apply z x)).trans hz
  obtain ⟨i, hi, hu⟩ := D.2.2.2 F b a he
  have eq : (b ≫ t) ≫ graph D i = y := by
    apply pullback.hom_ext
    · rw [Category.assoc, graph_fst, Category.comp_id, hy]
    · rw [Category.assoc, graph_snd, Category.assoc]; exact hi.symm
  obtain ⟨x⟩ : Nonempty (Spec F) := inferInstance
  refine ⟨i, ⟨(b ≫ t) x, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, eq, hr]
  · intro j hj
    have hsub : Set.range y ⊆ Set.range (graph D j) := by
      rintro _ ⟨z', rfl⟩
      rwa [hr]
    let d := IsOpenImmersion.lift _ _ hsub
    have hd : d ≫ graph D j = y := IsOpenImmersion.lift_fac _ _ _
    apply hu
    change y ≫ pullback.snd g g = _
    rw [← Category.assoc b, ← hy, ← hd, Category.assoc, graph_snd,
      Category.assoc d, graph_fst, Category.comp_id]

lemma graph_colimit [IsFinite g] [IsDominant t] :
    Nonempty (IsColimit (Cofan.mk (pullback g g) (graph D))) := by
  have e : DenseRange (⇑t) := IsDominant.denseRange
  have hh (U : Set ↥(pullback g g)) (ho : IsOpen U) (hu : U.Nonempty) :
      ∃ w ∈ U, ∃! i : Fin p, w ∈ Set.range (graph D i) := by
    obtain ⟨v, w, hw, hv⟩ := e.exists_mem_open
      ((pullback.fst g g).isOpenMap U ho) (hu.image _)
    exact ⟨w, hw, graph_at D w ⟨v, hv.symm⟩⟩
  apply nonempty_isColimit_cofanMk_of
  · apply top_unique
    intro w _
    by_contra h
    let U := ⋃ i, Set.range (graph D i)
    have hu : IsClosed U := by
      refine isClosed_iUnion_of_finite (fun i ↦ ?_)
      have : IsFinite (graph D i ≫ pullback.fst g g) := by rw [graph_fst]; infer_instance
      have := IsFinite.of_comp (graph D i) (pullback.fst g g)
      exact (graph D i).isClosedMap.isClosed_range
    have hw : w ∈ Uᶜ := by
      intro hw
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
      exact h (le_iSup (fun i ↦ (graph D i).opensRange) i hi)
    obtain ⟨y, hy, i, hi, _⟩ := hh Uᶜ hu.isOpen_compl ⟨w, hw⟩
    exact hy (Set.mem_iUnion.mpr ⟨i, hi⟩)
  · intro i j h
    rw [Function.onFun, disjoint_iff_inf_le]
    intro w hw
    obtain ⟨y, hy, he⟩ := hh _ ((graph D i).opensRange.isOpen.inter
      (graph D j).opensRange.isOpen) ⟨w, hw⟩
    exact (h (he.unique hy.1 hy.2)).elim
end Kummer

namespace Covers

variable {X : Scheme.{u}} {U W : FiniteEtaleCovers X}

lemma underlying_turn (s : U ⟶ U) (n : ℕ) :
    underlying (turn s n) = turn (underlying s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turn, turn]
    exact congrArg (fun a ↦ a ≫ underlying s) ih

lemma prod_limit (f g : W ⟶ U)
    (h : IsPullback (underlying f) (underlying g) U.obj.hom U.obj.hom) :
    Nonempty (IsLimit (BinaryFan.mk f g)) := by
  let l {T : FiniteEtaleCovers X} (a b : T ⟶ U) : T ⟶ W :=
    mk (h.lift (underlying a) (underlying b) (by rw [Over.w, Over.w]))
      (by rw [← Over.w f.hom, ← Category.assoc, h.lift_fst, Over.w])
  have hf {T : FiniteEtaleCovers X} (a b : T ⟶ U) : l a b ≫ f = a :=
    ext _ _ (h.lift_fst ..)
  have hg {T : FiniteEtaleCovers X} (a b : T ⟶ U) : l a b ≫ g = b :=
    ext _ _ (h.lift_snd ..)
  refine ⟨BinaryFan.IsLimit.mk _ l hf hg ?_⟩
  intro T a b m hm hn
  apply ext
  exact h.hom_ext (congrArg underlying (hm.trans (hf a b).symm))
    (congrArg underlying (hn.trans (hg a b).symm))

lemma sum_colimit {p : ℕ} (j : Fin p → (U ⟶ W))
    (h : IsColimit (Cofan.mk W.obj.left (fun i ↦ underlying (j i)))) :
    Nonempty (IsColimit (Cofan.mk W j)) := by
  let l (T : Cofan fun _ : Fin p ↦ U) : W ⟶ T.pt :=
    mk (Cofan.IsColimit.desc h fun i ↦ underlying (T.inj i)) (by
      apply Cofan.IsColimit.hom_ext h
      intro i
      rw [← Category.assoc, Cofan.IsColimit.fac h, Over.w]
      exact (Over.w (j i).hom).symm)
  have hl (T : Cofan fun _ : Fin p ↦ U) (i : Fin p) : j i ≫ l T = T.inj i :=
    ext _ _ (Cofan.IsColimit.fac h (fun i ↦ underlying (T.inj i)) i)
  refine ⟨Cofan.IsColimit.mk _ l hl ?_⟩
  intro T m hm
  apply ext
  exact Cofan.IsColimit.hom_ext h _ _ (fun i ↦ congrArg underlying ((hm i).trans (hl T i).symm))

end Covers

namespace Kummer
open Covers

lemma witness {X V : Scheme.{u}} {L : Type u} [Field L] {p : ℕ}
    {t : Spec (CommRingCat.of L) ⟶ V} {g : V ⟶ X} {s : V ⟶ V}
    [Etale g] [IsFinite g] [IsDominant t] (D : OrbitData t g s p) : Witness X p := by
  let U : FiniteEtaleCovers X := ⟨Over.mk g, show IsFinite g ∧ Etale g from
    ⟨inferInstance, inferInstance⟩⟩
  let r := pullback.fst g g ≫ g
  let W : FiniteEtaleCovers X := ⟨Over.mk r, show IsFinite r ∧ Etale r from
    ⟨inferInstance, inferInstance⟩⟩
  let a : U ⟶ U := mk s D.1
  let f : W ⟶ U := mk (pullback.fst g g) rfl
  let i : W ⟶ U := mk (pullback.snd g g) pullback.condition.symm
  let j (k : Fin p) : U ⟶ W := mk (graph D k) (by
    change graph D k ≫ pullback.fst g g ≫ g = g
    rw [← Category.assoc, graph_fst, Category.id_comp])
  refine ⟨U, W, a, f, i, j, ?_, fun k ↦ ext _ _ (graph_fst D k), ?_, ?_, ?_, ?_⟩
  · intro b he
    exact D.2.2.1 (underlying b) (Over.w b.hom) (congrArg underlying he)
  · exact ext _ _ ((underlying_turn a p).trans D.2.1)
  · exact fun k ↦ ext _ _ ((graph_snd D k).trans (underlying_turn a k).symm)
  · exact prod_limit f i (IsPullback.of_hasPullback g g)
  · exact sum_colimit j (graph_colimit D).some

open TopologicalSpace

theorem has_witness : H2.{u} := by
  intro K _ _ X h
  obtain ⟨hirr, ⟨e⟩, hn⟩ := h
  have hd : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x ↦ (hn x).1
  have hr : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x ↦ by infer_instance
  have : IsIntegral X := (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
    ⟨hirr, isReduced_of_isReduced_stalk X⟩
  have hn' : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x) := fun x ↦ (hn x).2
  let U := (X.affineCover.f (X.affineCover.idx (genericPoint X))).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have : Nonempty U := ⟨⟨_, X.affineCover.covers (genericPoint X)⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  refine ⟨(chart e U).range, fraction_range (R := Γ(X, U)) e, ?_⟩
  intro p w d hp hw hd ht
  obtain ⟨L, k, alg, ⟨D⟩⟩ := exists_generator hp hw hd
  have he := cover_etale e L hn' hp D.a D.ha D.hg D.hf (fun x ↦ by
    obtain ⟨hl, hi, hf⟩ := local_props e x
    obtain ⟨y, z, hy, hz, he, hv⟩ := ht _ hl hi hf (common e U x)
    exact spread e hn' hp hw hd x y z hy hz he hv)
  have := he.1
  have := he.2
  exact witness (deck_data e D)

end Kummer

namespace Descent

open Polynomial

variable {A B K L : Type u} [CommRing A] [CommRing B] [Algebra A B]

lemma exists_coeff [Nontrivial B] (Q : Ideal B) [hQ : Q.IsPrime] (c : B)
    (hc : IsIntegral A c) (hn : c ∉ Q) :
    ∃ i < (minpoly A c).natDegree, algebraMap A B ((minpoly A c).coeff i) ∉ Q := by
  by_contra! h
  have he := minpoly.aeval A c
  rw [aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hc).coeff_natDegree,
    one_smul, add_comm, add_eq_zero_iff_eq_neg] at he
  apply hn
  apply (hQ.pow_mem_iff_mem _ (minpoly.natDegree_pos hc)).mp
  rw [he]
  apply Q.neg_mem
  apply Ideal.sum_mem
  intro i hi
  rw [Algebra.smul_def]
  exact Q.mul_mem_right _ (h i (Finset.mem_range.mp hi))

variable [IsDomain A] [IsDomain B] [IsIntegrallyClosed A] [Module.IsTorsionFree A B]

lemma compare (c z : B) (hc : IsIntegral A c) (hz : IsIntegral A z)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (he : a • c = b • z) (i : ℕ) :
    (minpoly A c).coeff i * a ^ ((minpoly A c).natDegree - i) =
      (minpoly A z).coeff i * b ^ ((minpoly A c).natDegree - i) := by
  have hm : (minpoly A c).scaleRoots a = (minpoly A z).scaleRoots b := by
    rw [← IsIntegrallyClosed.minpoly_smul ha hc, ← IsIntegrallyClosed.minpoly_smul hb hz, he]
  have hd := congrArg natDegree hm
  simp only [natDegree_scaleRoots] at hd
  simpa only [coeff_scaleRoots, hd] using congrArg (fun f ↦ f.coeff i) hm
variable [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] in
lemma clear {x : K} {d e : A} {m : ℕ} (hm : 0 < m)
    (he : algebraMap A K d * x ^ m = algebraMap A K e) :
    ∃ r, algebraMap A K d * x = algebraMap A K r := by
  apply Exists.imp (fun _ h ↦ Eq.symm h)
  apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hm
  rw [mul_pow]
  have he' : algebraMap A K d ^ m * x ^ m = algebraMap A K (d ^ (m - 1) * e) := by
    rw [map_mul, map_pow, ← he, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  rw [he']
  exact isIntegral_algebraMap

variable [Field L] [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A B L]
  [IsScalarTower A K L]

theorem local_descent (Q : Ideal B) [Q.IsPrime] (x : K)
    (inj : Function.Injective (algebraMap B L))
    (c z : B) (hc : IsIntegral A c) (hn : c ∉ Q) (hz : IsIntegral A z)
    (he : algebraMap K L x * algebraMap B L c = algebraMap B L z) :
    ∃ d : A, algebraMap A B d ∉ Q ∧ ∃ r, algebraMap A K d * x = algebraMap A K r := by
  by_cases hx : x = 0
  · exact ⟨1, by simpa using (show (1 : B) ∉ Q from Q.one_notMem), 0, by simp [hx]⟩
  obtain ⟨a, b, hb, hx'⟩ := IsFractionRing.div_surjective A x
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Ne.symm hx] at hx'
  have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbK : algebraMap A K b ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hb'
  have hax : algebraMap A K a = x * algebraMap A K b := (div_eq_iff hbK).mp hx'
  have he' : a • c = b • z := by
    apply inj
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply A K L, hax, ← he]
    ring
  obtain ⟨i, hi, hq⟩ := exists_coeff Q c hc hn
  refine ⟨_, hq, clear (e := (minpoly A z).coeff i) (Nat.sub_pos_of_lt hi) ?_⟩
  have h := congrArg (algebraMap A K) (compare c z hc hz ha hb' he' i)
  simp only [map_mul, map_pow, hax, mul_pow, ← mul_assoc] at h
  exact mul_right_cancel₀ (pow_ne_zero _ hbK) h

end Descent



theorem disproof_of_arithmetic (h : H1.{u}) : NoMinimum.{u} := by
  intro ht
  obtain ⟨K, k, c, b, a⟩ := h
  obtain ⟨Y, hY, hy⟩ := ht K
  obtain ⟨A, hA, uA⟩ := Kummer.has_witness K Y hY
  obtain ⟨p, w, d, hp, hw, hd, e⟩ := a A hA
  obtain ⟨w', B, hw', hb⟩ := b p hp
  obtain ⟨X, hX, hx⟩ := no_witness K p w' B hp hw' hb
  exact hx (transfer (hy X hX) (uA p w d hp hw hd e))

theorem disproof_of_geometry {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω]
    [CharZero Ω] [IsGalois E Ω] [IsAlgClosed Ω] (A : Atlas E Ω)
    (G : A.Geometry) (B : A.Pencils) : NoMinimum.{u} :=
  A.disproof G B Kummer.has_witness no_witness

namespace Radicals.Point

variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] (P : Point Ω)
    (F : IntermediateField E Ω)

structure Residue : Prop where
  stable : ∀ σ ∈ F.fixingSubgroup, ∀ x ∈ P.B, σ x ∈ P.B
  lift : ∀ x ∈ P.B, ∃ a ∈ F, a ∈ P.B ∧ x - a ∈ P.Q
  inverse : ∀ x : Ω, P.Good x → ∃ a ∈ F, a ∈ P.B ∧ 1 - a * x ∈ P.Q
  char : ∀ n : ℕ, 0 < n → (n : Ω) ∉ P.Q

lemma prod_zero {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hb : ∀ i ∈ s, f i ∈ P.B) (h : ∃ i ∈ s, f i ∈ P.Q) :
    ∏ i ∈ s, f i ∈ P.Q := by
  classical
  obtain ⟨i, hi, he⟩ := h
  rw [← s.mul_prod_erase _ hi, mul_comm]
  exact P.mul _ (P.B.prod_mem (fun j hj ↦ hb j (Finset.mem_of_mem_erase hj))) _ he

lemma prod_one {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, f i - 1 ∈ P.Q) : (∏ i ∈ s, f i) - 1 ∈ P.Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hx := h a (Finset.mem_insert_self ..)
    have hy : f a ∈ P.B := by simpa using P.B.add_mem (P.sub hx) P.B.one_mem
    have ht := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    convert P.Q.add_mem (P.mul _ hy _ ht) hx using 1
    ring

variable [IsGalois E Ω]

def values (x : Ω) := {y | ∃ σ ∈ F.fixingSubgroup, σ x = y}

lemma finite_values (x : Ω) : (values F x).Finite := by
  have h : IsCompact (F.fixingSubgroup : Set Gal(Ω/E)) :=
    (InfiniteGalois.fixingSubgroup_isClosed F).isCompact
  obtain ⟨s, hs⟩ := h.elim_finite_subcover (fun y : Ω ↦ {σ | σ x = y})
    (fun y ↦ by
      rw [← isClosed_compl_iff]
      exact eval_closed x (fun z ↦ z ≠ y))
    (fun σ _ ↦ Set.mem_iUnion.mpr ⟨σ x, rfl⟩)
  apply s.finite_toSet.subset
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hσ)
  obtain ⟨hy, he⟩ := Set.mem_iUnion.mp hy
  exact (show σ x = y from he).symm ▸ hy
variable {P F} (R : P.Residue F)

include R in
lemma single {x : Ω} (hx : x ∈ P.B) :
    ∃ z ∈ P.B, ∀ σ ∈ F.fixingSubgroup,
      (σ x - x ∈ P.Q → σ z - 1 ∈ P.Q) ∧ (σ x - x ∉ P.Q → σ z ∈ P.Q) := by
  classical
  obtain ⟨a, ha, ha', he⟩ := R.lift x hx
  let S := {y ∈ values F x | y - x ∉ P.Q}
  have hf : S.Finite := (finite_values F x).subset (fun _ h ↦ h.1)
  have hi (y : S) : P.Good (y - a) := by
    obtain ⟨σ, hσ, h⟩ := y.property.1
    refine ⟨P.B.sub_mem (h ▸ R.stable σ hσ x hx) ha', fun hy ↦ y.property.2 ?_⟩
    simpa using P.Q.sub_mem hy he
  choose c hc hB hQ using fun y ↦ R.inverse _ (hi y)
  have := hf.fintype
  let f (y : S) := 1 - c y * (x - a)
  have hb (y : S) : f y ∈ P.B := P.B.sub_mem P.B.one_mem (P.B.mul_mem (hB y)
    (P.B.sub_mem hx ha'))
  refine ⟨∏ y, f y, P.B.prod_mem (fun y _ ↦ hb y), fun σ hσ ↦ ?_⟩
  rw [map_prod]
  have eq (y : S) : σ (f y) = 1 - c y * (σ x - a) := by
    simp only [f, map_sub, map_one, map_mul,
      (F.mem_fixingSubgroup_iff σ).mp hσ _ (hc y), (F.mem_fixingSubgroup_iff σ).mp hσ _ ha]
  constructor
  · intro h
    apply P.prod_one
    intro y _
    rw [eq, sub_right_comm, sub_self, zero_sub]
    exact P.Q.neg_mem (P.mul _ (hB y) _ (by simpa using P.Q.add_mem h he))
  · intro h
    apply P.prod_zero _ _ (fun y _ ↦ R.stable σ hσ _ (hb y))
    let y : S := ⟨σ x, ⟨σ, hσ, rfl⟩, h⟩
    exact ⟨y, Finset.mem_univ _, (eq y).symm ▸ hQ y⟩

include R in
lemma separate (r : Ω) (h : ∀ σ ∈ F.fixingSubgroup, P.Congr σ → σ r = r) :
    ∃ z ∈ P.B, z - 1 ∈ P.Q ∧ ∀ σ ∈ F.fixingSubgroup,
      σ z ∈ P.Q ∨ σ r = r ∧ σ z - 1 ∈ P.Q := by
  classical
  have hk : IsCompact ((F.fixingSubgroup : Set Gal(Ω/E)) ∩ {σ | σ r ≠ r}) :=
    ((InfiniteGalois.fixingSubgroup_isClosed F).inter
      (eval_closed r (fun a ↦ a ≠ r))).isCompact
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover (fun x : P.B ↦ {σ | σ x - (x : Ω) ∉ P.Q})
    (fun x ↦ (eval_closed (x : Ω) (fun y ↦ y - x ∈ P.Q)).isOpen_compl) (by
      intro σ hσ
      by_contra he
      apply hσ.2
      apply h _ hσ.1
      intro x hx
      by_contra hy
      exact he (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hy⟩))
  choose f hf he using fun x : P.B ↦ single R x.2
  refine ⟨∏ x ∈ s, f x, P.B.prod_mem (fun x _ ↦ hf x), ?_, fun σ hσ ↦ ?_⟩
  · exact P.prod_one _ _ (fun x _ ↦ (he x 1 F.fixingSubgroup.one_mem).1
      (by change (x : Ω) - x ∈ P.Q; simp))
  rw [map_prod]
  by_cases h' : ∀ x ∈ s, σ x - (x : Ω) ∈ P.Q
  · refine Or.inr ⟨?_, P.prod_one _ _ (fun x hx ↦ (he x σ hσ).1 (h' x hx))⟩
    by_contra hne
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs ⟨hσ, hne⟩)
    obtain ⟨hx, hbad⟩ := Set.mem_iUnion.mp hx
    exact hbad (h' x hx)
  push Not at h'
  obtain ⟨x, hx, hn⟩ := h'
  exact Or.inl (P.prod_zero _ _ (fun y _ ↦ R.stable σ hσ _ (hf y))
    ⟨x, hx, (he x σ hσ).2 hn⟩)
lemma fixed_sum {x : Ω} {s : Finset Ω} (hs : ∀ y, y ∈ s ↔ y ∈ values F x) :
    ∑ y ∈ s, y ∈ F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [map_sum]
  apply Finset.sum_bijective (f := fun a ↦ σ a) (g := fun a ↦ a) σ σ.bijective
  · intro y
    rw [hs, hs]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨σ * τ, F.fixingSubgroup.mul_mem hσ hτ, rfl⟩
    · rintro ⟨τ, hτ, he⟩
      exact ⟨σ⁻¹ * τ, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hσ) hτ,
        by rw [AlgEquiv.mul_apply, he]; simp⟩
  · intro a _
    rfl

include R in
theorem moves {p : ℕ} (hp : 0 < p) {r : Ω} (hr : r ≠ 0) (hb : r ^ p ∈ F)
    (h : ∀ v ∈ F, ¬P.Good (v / r)) :
    ∃ σ ∈ P.inertia E ⊓ F.fixingSubgroup, σ r ≠ r := by
  classical
  by_contra! hm
  obtain ⟨z, _, hz, he⟩ := separate R r (by
    intro σ hσ hc
    apply hm
    refine ⟨⟨hc, ?_⟩, hσ⟩
    intro x hx
    have h' := hc _ (R.stable _ (F.fixingSubgroup.inv_mem hσ) _ hx)
    change σ (σ.symm x) - σ.symm x ∈ P.Q at h'
    rw [AlgEquiv.apply_symm_apply] at h'
    simpa using P.Q.neg_mem h')
  let s := (finite_values F (z * r)).toFinset
  have hs : ∀ y, y ∈ s ↔ y ∈ values F (z * r) := fun _ ↦ Set.Finite.mem_toFinset _
  have hu (y : Ω) (hy : y ∈ s) : y / r ∈ P.Q ∨ y / r - 1 ∈ P.Q := by
    obtain ⟨σ, hσ, rfl⟩ := (hs y).mp hy
    rw [map_mul]
    rcases he σ hσ with hz | ⟨he, hz⟩
    · left
      have h' : σ r / r ∈ P.B := P.closed _ p hp (by
        rw [div_pow, ← map_pow, (F.mem_fixingSubgroup_iff σ).mp hσ _ hb,
          div_self (pow_ne_zero p hr)]
        exact P.B.one_mem)
      rw [mul_div_assoc, mul_comm]
      exact P.mul _ h' _ hz
    · right
      rwa [he, mul_div_cancel_right₀ _ hr]
  let t := s.filter (fun y ↦ y / r ∉ P.Q)
  have ht : 0 < t.card := by
    apply Finset.card_pos.mpr
    refine ⟨z * r, Finset.mem_filter.mpr ⟨(hs _).mpr ⟨1, F.fixingSubgroup.one_mem, rfl⟩, ?_⟩⟩
    rw [mul_div_cancel_right₀ _ hr]
    exact fun h ↦ P.proper (by simpa using P.Q.sub_mem h hz)
  have hv : (∑ y ∈ s, y) / r - t.card ∈ P.Q := by
    unfold t
    rw [Finset.sum_div, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    refine P.Q.sum_mem (fun y hy ↦ ?_)
    split
    · exact (hu y hy).resolve_left (by assumption)
    · rw [sub_zero]
      exact not_not.mp (by assumption)
  apply h _ (fixed_sum hs)
  refine ⟨?_, fun hn ↦ R.char _ ht (by simpa using P.Q.sub_mem hn hv)⟩
  simpa using P.B.add_mem (P.sub hv) ((t.card : P.B).2)
end Radicals.Point



namespace Radicals.Point
variable {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω]
    {A : Type u} [CommRing A] [Algebra A Ω] [Algebra ℚ A] [CharZero Ω]
    (Q : Ideal (integralClosure A Ω)) [Q.IsPrime]

def closedPoint : Point Ω where
  B := (integralClosure A Ω).toSubring
  Q := Q.toAddSubgroup.map (integralClosure A Ω).val.toRingHom.toAddMonoidHom
  sub := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  mul := by
    rintro x hx _ ⟨y, hy, rfl⟩
    exact ⟨⟨x, hx⟩ * y, Q.mul_mem_left _ hy, rfl⟩
  prime := by
    rintro x hx y hy ⟨z, hz, he⟩
    let a : integralClosure A Ω := ⟨x, hx⟩
    let b : integralClosure A Ω := ⟨y, hy⟩
    have h : a * b ∈ Q := (show z = a * b from Subtype.ext he) ▸ hz
    exact (Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› h).imp (fun h ↦ ⟨a, h, rfl⟩)
      (fun h ↦ ⟨b, h, rfl⟩)
  proper := by
    rintro ⟨z, hz, he⟩
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsPrime.ne_top ‹Q.IsPrime›)
      ((show z = 1 from Subtype.ext he) ▸ hz)
  closed x p hp h := _root_.IsIntegral.of_pow hp h
  roots := by
    intro x p hp he _
    have hx : _root_.IsIntegral ℚ x :=
      _root_.IsIntegral.of_pow hp (by rw [he]; exact isIntegral_one)
    exact ((hx.isAlgebraic.sub isAlgebraic_one).inv.isIntegral).tower_top

lemma closed_mem (x : integralClosure A Ω) : (x : Ω) ∈ (closedPoint Q).Q ↔ x ∈ Q := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (show y = x from Subtype.ext he) ▸ hy
  · exact fun h ↦ ⟨x, h, rfl⟩

lemma closed_base (a : A) :
    algebraMap A Ω a ∈ (closedPoint Q).Q ↔ algebraMap A (integralClosure A Ω) a ∈ Q :=
  closed_mem Q (algebraMap A (integralClosure A Ω) a)

section
variable (F : IntermediateField E Ω) [Algebra A F] [IsScalarTower A F Ω]

include F in
lemma stable_closed (σ : Gal(Ω/E)) (hσ : σ ∈ F.fixingSubgroup)
    (x : Ω) (hx : x ∈ (closedPoint Q).B) : σ x ∈ (closedPoint Q).B := by
  apply _root_.IsIntegral.map_of_comp_eq (RingHom.id A) σ.toRingEquiv.toRingHom _ hx
  ext a
  change algebraMap A Ω a = σ (algebraMap A Ω a)
  rw [IsScalarTower.algebraMap_apply A F Ω]
  exact ((F.mem_fixingSubgroup_iff σ).mp hσ _ (algebraMap A F a).2).symm

omit [Algebra ℚ A] [CharZero Ω] in
include F in
lemma base_mem (a : A) : algebraMap A Ω a ∈ F := by
  rw [IsScalarTower.algebraMap_apply A F Ω]
  exact (algebraMap A F a).2

lemma residue
    (h : ∀ x : integralClosure A Ω, ∃ a : A,
      x - algebraMap A (integralClosure A Ω) a ∈ Q)
    (hinv : ∀ x : integralClosure A Ω, x ∉ Q → ∃ a : A,
      1 - algebraMap A (integralClosure A Ω) a * x ∈ Q) :
    (closedPoint Q).Residue F := by
  refine ⟨stable_closed Q F, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := h ⟨x, hx⟩
    exact ⟨_, base_mem F a, isIntegral_algebraMap, (closed_mem Q _).mpr ha⟩
  · rintro x ⟨hx, hn⟩
    obtain ⟨a, ha⟩ := hinv ⟨x, hx⟩ ((closed_mem Q _).not.mp hn)
    exact ⟨_, base_mem F a, isIntegral_algebraMap, (closed_mem Q _).mpr ha⟩
  · intro n hn hq
    have h : (n : Ω)⁻¹ ∈ (closedPoint Q).B := by
      have hr : (n : Ω)⁻¹ = algebraMap A Ω (algebraMap ℚ A (n : ℚ)⁻¹) := by
        rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast]
      rw [hr]
      exact isIntegral_algebraMap
    exact (closedPoint Q).proper (by
      simpa [inv_mul_cancel₀ (show (n : Ω) ≠ 0 by exact_mod_cast hn.ne')] using
        (closedPoint Q).mul _ h _ hq)

set_option maxHeartbeats 800000 in
lemma over_closed {C : Type u} [Field C] [IsAlgClosed C] [Algebra C A]
    (hc : ∀ a : A, ∃ c : C, algebraMap A (integralClosure A Ω) (a - algebraMap C A c) ∈ Q) :
    (closedPoint Q).Residue F := by
  let B := integralClosure A Ω
  let : Algebra C B := ((algebraMap A B).comp (algebraMap C A)).toAlgebra
  have : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq' rfl
  have h (a : A) : ∃ c : C, algebraMap C (B ⧸ Q) c =
      algebraMap A (B ⧸ Q) a := by
    obtain ⟨c, hc⟩ := hc a
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply C B, IsScalarTower.algebraMap_apply A B,
      IsScalarTower.algebraMap_apply C A]
    exact (Ideal.Quotient.eq.mpr (by rwa [← map_sub])).symm
  choose l hl using h
  let f := algebraMap C (B ⧸ Q)
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  have : Nontrivial (B ⧸ Q) := @IsDomain.toNontrivial _ _ this
  let φ : A →+* C :=
    { toFun := l
      map_zero' := f.injective (by rw [map_zero, hl, map_zero])
      map_one' := f.injective (by rw [map_one, hl, map_one])
      map_add' := fun a b ↦ f.injective (by rw [map_add, hl, hl, hl, map_add])
      map_mul' := fun a b ↦ f.injective (by rw [map_mul, hl, hl, hl, map_mul]) }
  have : Algebra.IsIntegral C (B ⧸ Q) := by
    constructor
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact _root_.IsIntegral.map_of_comp_eq φ (Ideal.Quotient.mk Q)
      (RingHom.ext hl) (Algebra.IsIntegral.isIntegral x)
  have hs := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := B ⧸ Q)).2
  apply residue Q F
  · intro x
    obtain ⟨c, he⟩ := hs (Ideal.Quotient.mk Q x)
    refine ⟨algebraMap C A c, Ideal.Quotient.eq.mp ?_⟩
    rw [IsScalarTower.algebraMap_apply C B, IsScalarTower.algebraMap_apply C A] at he
    exact he.symm
  · intro x hx
    obtain ⟨c, he⟩ := hs (Ideal.Quotient.mk Q x)
    have hn : c ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at he
      exact hx he
    refine ⟨algebraMap C A c⁻¹, Ideal.Quotient.eq.mp ?_⟩
    rw [map_one, map_mul, ← he]
    change 1 = algebraMap C (B ⧸ Q) c⁻¹ * _
    rw [← map_mul, inv_mul_cancel₀ hn, map_one]

lemma simple [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A F]
    (l u : A) (hl : ∀ a : A, algebraMap A (integralClosure A Ω) a ∈ Q ↔ l ∣ a)
    (hu : ¬ l ∣ u) {r : Ω} {p : ℕ} (hp : 1 < p) (hr : r ≠ 0)
    (he : r ^ p = algebraMap A Ω (l * u)) (v : Ω) (hv : v ∈ F) :
    ¬(closedPoint Q).Good (v / r) := by
  intro h
  let P := closedPoint Q
  have hpos := Nat.zero_lt_of_lt hp
  have hrb : r ∈ P.B := P.closed _ _ hpos (by rw [he]; exact isIntegral_algebraMap)
  have hrq : r ∈ P.Q := by
    by_contra h'
    apply (P.good_pow ⟨hrb, h'⟩ p).2
    rw [he, closed_base, hl]
    exact dvd_mul_right _ _
  have hvb : _root_.IsIntegral A v := by simpa [hr] using
    (show _root_.IsIntegral A (v / r * r) from P.B.mul_mem h.1 hrb)
  have hvq : v ∈ P.Q := by simpa [hr] using P.mul _ h.1 _ hrq
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (R := A) (algebraMap F Ω).injective).mp
      (show _root_.IsIntegral A (algebraMap F Ω (⟨v, hv⟩ : F)) from hvb))
  have hav : algebraMap A Ω a = v := by rw [IsScalarTower.algebraMap_apply A F Ω, ha]; rfl
  have hd := (hl a).mp ((closed_base Q a).mp (hav.symm ▸ hvq))
  obtain ⟨b, hb⟩ := hd
  have hu' : P.Good (algebraMap A Ω u) :=
    ⟨isIntegral_algebraMap, fun h ↦ hu ((hl u).mp ((closed_base Q u).mp h))⟩
  have hr' : r ^ p = algebraMap A Ω l * algebraMap A Ω u := by rw [he, map_mul]
  have hn := left_ne_zero_of_mul (hr'.symm ▸ pow_ne_zero p hr :
    algebraMap A Ω l * algebraMap A Ω u ≠ 0)
  apply (P.good_mul (P.good_pow h p) hu').2
  have he' : (v / r) ^ p * algebraMap A Ω u =
      v ^ (p - 2) * algebraMap A Ω b * v := by
    apply mul_right_cancel₀ hn
    rw [mul_assoc, mul_comm (algebraMap A Ω u), ← hr', ← mul_pow, div_mul_cancel₀ _ hr]
    have ev : v = algebraMap A Ω l * algebraMap A Ω b := by rw [← map_mul, ← hb, hav]
    calc
      _ = v ^ (p - 2) * v * v := by rw [← pow_succ, ← pow_succ, show p-2+1+1=p by omega]
      _ = _ := by rw [ev]; ring
  rw [he']
  exact P.mul _ (P.B.mul_mem (P.B.pow_mem hvb _) isIntegral_algebraMap) _ hvq

end
open Polynomial
section

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [IsGalois E Ω] (F : IntermediateField E Ω) [Algebra k[X] Ω] [Algebra k[X] F]
    [IsScalarTower k[X] F Ω] [IsFractionRing k[X] F]

lemma simple_moves (D : Ideal (integralClosure k[X] Ω)) [D.IsPrime]
    (c : k) (hd : ∀ a : k[X], algebraMap _ (integralClosure k[X] Ω) a ∈ D ↔ a.eval c = 0)
    (u : k[X]) (hu : u.eval c ≠ 0) {r : Ω} {p : ℕ} (hp : 1 < p)
    (he : r ^ p = algebraMap k[X] Ω ((X - C c) * u)) :
    ∃ σ ∈ (closedPoint D).inertia E ⊓ F.fixingSubgroup, σ r ≠ r := by
  have hr : r ≠ 0 := by
    intro e
    have hne : (X - C c) * u ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _)
      (by intro h; simp [h] at hu)
    apply hne
    apply IsFractionRing.injective k[X] F
    apply (algebraMap F Ω).injective
    rw [← IsScalarTower.algebraMap_apply, ← he, e, zero_pow (by omega), map_zero, map_zero]
  have hl : ∀ a : k[X], algebraMap _ (integralClosure k[X] Ω) a ∈ D ↔ X - C c ∣ a := by
    intro a
    rw [hd, dvd_iff_isRoot, IsRoot.def]
  have hlift := over_closed D F (C := k) (fun a ↦
    ⟨a.eval c, (hl _).mpr (show X - C c ∣ a - C (a.eval c) from X_sub_C_dvd_sub_C_eval)⟩)
  exact moves hlift (Nat.zero_lt_of_lt hp) hr (by rw [he]; exact base_mem F _)
    (simple D F _ u hl (by rwa [dvd_iff_isRoot, IsRoot.def]) hp hr he)

end

omit [CharZero Ω] in
lemma restrict_inertia (D P : Point Ω) (h : P.B ≤ D.B)
    (hs : ∀ σ : Gal(Ω/E), ∀ x ∈ P.B, σ x ∈ P.B)
    (he : ∀ x ∈ P.B, x ∈ D.Q → x ∈ P.Q) :
    D.inertia E ≤ P.inertia E := by
  have aux (σ : Gal(Ω/E)) (hd : D.Congr σ) : P.Congr σ := by
    intro x hx
    apply he
    · exact P.B.sub_mem (hs σ x hx) hx
    exact hd x (h hx)
  exact fun σ hσ ↦ ⟨aux σ hσ.1, aux _ hσ.2⟩
end Radicals.Point

namespace PencilCurve

open MvPolynomial

variable {k Ω ι : Type u} [Field k] [Field Ω] [Algebra k Ω]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-29771.lean#L986-L1006 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/statements/mo-29771.lean
lemma pderiv_ne_zero_of_mem_vars {ι' : Type*} [CharZero k] {P : MvPolynomial ι' k}
    {i : ι'} (hi : i ∈ P.vars) : MvPolynomial.pderiv i P ≠ 0 := by
  obtain ⟨m, hm, hmi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  intro h0
  let m' : ι' →₀ ℕ := m - Finsupp.single i 1
  have hcoeff := congrArg (fun Q : MvPolynomial ι' k => Q.coeff m') h0
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hcoeff
  have hmi_pos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
  have hadd : m' + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi_pos)
  rw [hadd] at hcoeff
  have hm0 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hcoeff_eq : m' i + 1 = m i := by
    simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hmi0 : ((m' i : k) + 1) ≠ 0 := by
    have : ((m' i + 1 : ℕ) : k) ≠ 0 := by
      rw [hcoeff_eq]
      exact Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact mul_ne_zero hm0 hmi0 hcoeff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-29771.lean#L1008-L1032 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/statements/mo-29771.lean
lemma totalDegree_pderiv_lt {ι' : Type*}  {P : MvPolynomial ι' k}
    {i : ι'} (hi : i ∈ P.vars) : (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hpos : 0 < P.totalDegree := by
    rw [MvPolynomial.mem_vars_iff_mem_support] at hi
    obtain ⟨m, hm, hmi⟩ := hi
    have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
    have h2 : m i ≤ m.sum (fun _ k => k) :=
      Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hmi
    have h3 : m.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    omega
  have hle : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hsupp : m + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      simp [h0] at hm
    have h3 : (m + Finsupp.single i 1).sum (fun _ k => k) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree hsupp
    have hsum : (m + Finsupp.single i 1).sum (fun _ k => k) = m.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    omega
  omega

def Full (a : ι → Ω) (k : Type u) [Field k] [Algebra k Ω] (i : ι) :=
  AlgebraicIndependent k (a ∘ (Subtype.val : {j // j ≠ i} → ι))

lemma occurs {a : ι → Ω} {f : MvPolynomial ι k} (hf : f ≠ 0) (hz : aeval a f = 0)
    (i : ι) (hi : Full a k i) : i ∈ f.vars := by
  by_contra hn
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f
    (Subtype.val : {j // j ≠ i} → ι) Subtype.val_injective
    (fun j hj ↦ ⟨⟨j, fun h ↦ hn (h ▸ hj)⟩, rfl⟩)
  rw [aeval_rename] at hz
  exact hf (by rw [algebraicIndependent_iff.mp hi g hz, map_zero])

theorem equation [CharZero k] (a : ι → Ω) (h : ¬ AlgebraicIndependent k a) :
    ∃ f : MvPolynomial ι k, Irreducible f ∧ aeval a f = 0 ∧
      ∀ i, Full a k i → aeval a (pderiv i f) ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  have he : ∃ n, ∃ f : MvPolynomial ι k, f ≠ 0 ∧ aeval a f = 0 ∧ f.totalDegree = n := by
    obtain ⟨f, hz, hf⟩ := h
    exact ⟨_, f, hf, hz, rfl⟩
  obtain ⟨f, hf, hz, hd⟩ := Nat.find_spec he
  have hm (g : MvPolynomial ι k) (hg : g ≠ 0) (hg' : aeval a g = 0) :
      f.totalDegree ≤ g.totalDegree := by
    rw [hd]
    exact Nat.find_min' he ⟨g, hg, hg', rfl⟩
  refine ⟨f, irreducible_of_forall_totalDegree_le hm hf hz, hz, ?_⟩
  intro i hi hh
  have hi' := occurs hf hz i hi
  exact (totalDegree_pderiv_lt hi').not_ge (hm _ (pderiv_ne_zero_of_mem_vars hi') hh)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R2.H1.lean#L102-L113 (via LTS Wiki)
private lemma isPrimitive_of_irreducible_natDegree_pos {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) :
    f.IsPrimitive := by
  intro r hr
  obtain ⟨q, hfq⟩ := hr
  rcases hf.isUnit_or_isUnit hfq with hCr | hq
  · exact Polynomial.isUnit_C.mp hCr
  · obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hq
    have h0 : f.natDegree = 0 := by
      rw [hfq, ← hu, ← Polynomial.C_mul]
      exact Polynomial.natDegree_C _
    exact absurd h0 hdeg

def readAt {R : Type*} [CommRing R] [Algebra k R] (v : ι → R) (x : R) :
    MvPolynomial (Option ι) k →ₐ[k] R :=
  aeval (fun i ↦ i.elim x v)

def spec (c : k) : MvPolynomial (Option ι) k →ₐ[k] MvPolynomial ι k :=
  readAt X (C c)

lemma spec_eq (f : MvPolynomial (Option ι) k) (c : k) :
    spec c f = ((optionEquivLeft k ι) f).eval (C c) := by
  induction f using induction_on with
  | C a => simp [spec, readAt]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    cases i <;> simp [spec, readAt]

lemma spec_deriv (f : MvPolynomial (Option ι) k) (i : ι) (c : k) :
    spec c (pderiv (some i) f) = pderiv i (spec c f) := by
  classical
  induction f using induction_on with
  | C a => simp [spec, readAt]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, pderiv_mul, hp]
    suffices spec c (pderiv (some i) (X j)) = pderiv i (spec c (X j)) by rw [this]
    cases j with
    | none => simp [spec, readAt]
    | some j =>
      by_cases h : j = i
      · subst j; simp [spec, readAt]
      · rw [pderiv_X_of_ne (by simpa using h), map_zero]
        simp [spec, readAt, pderiv_X_of_ne h]

lemma spec_val {R : Type*} [CommRing R] [Algebra k R] (v : ι → R) (c : k)
    (f : MvPolynomial (Option ι) k) :
    aeval v (spec c f) = readAt v (algebraMap k R c) f := by
  change ((aeval v).comp (spec c)) f = _
  suffices (aeval v).comp (spec c) = readAt v (algebraMap k R c) by rw [this]
  ext i
  cases i <;> simp [spec, readAt]

lemma degree_pos {v : ι → Ω} (hv : AlgebraicIndependent k v) (x : Ω)
    {f : MvPolynomial (Option ι) k} (hi : Irreducible f) (hz : readAt v x f = 0) :
    ((optionEquivLeft k ι) f).natDegree ≠ 0 := by
  intro hd
  obtain ⟨g, hg⟩ := Polynomial.natDegree_eq_zero.mp hd
  have he : (optionEquivLeft k ι) (rename some g) = Polynomial.C g := by
    clear hg
    induction g using induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, rename_X, optionEquivLeft_X_some]
  have h := (optionEquivLeft k ι).injective (he.trans hg)
  rw [← h, readAt, aeval_rename] at hz
  exact hi.ne_zero (by rw [← h, algebraicIndependent_iff.mp hv g hz, map_zero])

lemma finite_bad {v : ι → Ω} (hv : AlgebraicIndependent k v) (x : Ω)
    {f : MvPolynomial (Option ι) k} (hi : Irreducible f) (hz : readAt v x f = 0)
    {δ : MvPolynomial ι k} (hd : Prime δ) :
    {c : k | δ ∣ spec c f}.Finite := by
  let P := Ideal.span {δ}
  have : P.IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd
  let e := Ideal.Quotient.mk P
  let g := optionEquivLeft k ι f
  have hprim := isPrimitive_of_irreducible_natDegree_pos (hi.map (optionEquivLeft k ι))
    (degree_pos hv x hi hz)
  have hne : g.map e ≠ 0 := by
    intro he
    apply hd.not_isUnit
    apply hprim δ
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
    change e (g.coeff n) = 0
    rw [← Polynomial.coeff_map, he, Polynomial.coeff_zero]
  have hf := (Polynomial.finite_setOfPred_isRoot hne).preimage (e.comp C).injective.injOn
  refine hf.subset ?_
  intro c hc
  change (g.map e).IsRoot (e (C c))
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (by rw [← show spec c f = g.eval (C c) from spec_eq _ _]; exact hc))

section

variable {R : Type*} [CommRing R] [Algebra k R]

lemma change_value (v : ι → R) (x y : R) (f : MvPolynomial (Option ι) k) :
    ∃ u w : R, readAt v y f - readAt v x f = (y - x) * u ∧
      u - readAt v x (pderiv none f) = (y - x) * w := by
  induction f using induction_on with
  | C a => exact ⟨0, 0, by simp [readAt], by simp⟩
  | add f g hf hg =>
    obtain ⟨u, w, hu, hw⟩ := hf
    obtain ⟨z, t, hz, ht⟩ := hg
    refine ⟨u + z, w + t, ?_, ?_⟩
    · simp only [map_add]
      linear_combination hu + hz
    · simp only [map_add]
      linear_combination hw + ht
  | mul_X f i hf =>
    obtain ⟨u, w, hu, hw⟩ := hf
    cases i with
    | some j =>
      refine ⟨u * v j, w * v j, ?_, ?_⟩
      · simp only [readAt, map_mul, aeval_X, Option.elim_some] at *
        linear_combination v j * hu
      · simp [readAt] at *
        linear_combination v j * hw
    | none =>
      refine ⟨y * u + readAt v x f, x * w + u, ?_, ?_⟩
      · simp [readAt] at *
        linear_combination y * hu
      · simp [readAt] at *
        linear_combination x * hw
lemma local_test (Q : Ideal R) (v : ι → R) (x : R) {δ : MvPolynomial ι k}
    (hD : ∀ g : MvPolynomial ι k, aeval v g ∈ Q ↔ δ ∣ g)
    {c : k} (hc : x - algebraMap k R c ∈ Q) (f : MvPolynomial (Option ι) k) :
    δ ∣ spec c f ↔ readAt v x f ∈ Q := by
  obtain ⟨u, _, h, _⟩ := change_value v x (algebraMap k R c) f
  have hs : readAt v (algebraMap k R c) f - readAt v x f ∈ Q := by
    rw [h]; exact Q.mul_mem_right _ (by simpa using Q.neg_mem hc)
  rw [← hD, spec_val]
  constructor
  · intro hm; simpa using Q.sub_mem hm hs
  · intro hm; simpa using Q.add_mem hs hm

lemma fresh (Q : Ideal R) (v : ι → R) (x : R) {δ : MvPolynomial ι k}
    (hD : ∀ g : MvPolynomial ι k, aeval v g ∈ Q ↔ δ ∣ g)
    {c : k} (hc : x - algebraMap k R c ∈ Q) (f : MvPolynomial (Option ι) k)
    (hf : readAt v x f = 0) (i : ι)
    (hi : readAt v x (pderiv (some i) f) ∉ Q)
    (h0 : readAt v x (pderiv none f) ∉ Q) :
    i ∈ δ.vars ∧ ∃ u w : R, u ∉ Q ∧ w ∉ Q ∧
      (x - algebraMap k R c) * u = aeval v δ * w := by
  obtain ⟨g, hg⟩ := (local_test Q v x hD hc f).mpr (hf.symm ▸ Q.zero_mem)
  have hn := (local_test Q v x hD hc _).not.mpr hi
  rw [spec_deriv, hg, pderiv_mul] at hn
  have hng : ¬ δ ∣ g := fun h ↦ hn (dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _))
  refine ⟨?_, ?_⟩
  · by_contra h
    apply hn
    rw [pderiv_eq_zero_of_notMem_vars h, zero_mul, zero_add]
    exact dvd_mul_right _ _
  obtain ⟨u, w, hu, hw⟩ := change_value v x (algebraMap k R c) f
  have hs : u - readAt v x (pderiv none f) ∈ Q := by
    rw [hw]
    exact Q.mul_mem_right _ (by simpa using Q.neg_mem hc)
  refine ⟨u, -(aeval v g), fun h ↦ h0 (by simpa using Q.sub_mem h hs),
    fun h ↦ hng ((hD g).mp ((Q.neg_mem_iff).mp h)), ?_⟩
  rw [hf, sub_zero, ← spec_val, hg, map_mul] at hu
  rw [mul_neg, hu, ← neg_mul, neg_sub]

end

def rest (v : ι → Ω) (i : ι) := v ∘ (Subtype.val : {j // j ≠ i} → ι)

lemma full_none {v : ι → Ω} (hv : AlgebraicIndependent k v) (x : Ω) :
    Full (fun o : Option ι ↦ o.elim x v) k none := by
  let φ : {o : Option ι // o ≠ none} → ι
    | ⟨some j, _⟩ => j
  have hin : Function.Injective φ := by
    rintro ⟨_ | j, h⟩ ⟨_ | i, h'⟩ he <;> first | exact (h rfl).elim | exact (h' rfl).elim | exact Subtype.ext (congrArg some he)
  unfold Full
  convert hv.comp φ hin using 1
  funext o
  rcases o with ⟨_ | i, h⟩
  · exact (h rfl).elim
  · rfl

lemma full_some {v : ι → Ω} (hv : AlgebraicIndependent k v) (x : Ω) (i : ι)
    (ht : Transcendental (Algebra.adjoin k (Set.range (rest v i))) x) :
    Full (fun o : Option ι ↦ o.elim x v) k (some i) := by
  let φ : {o : Option ι // o ≠ some i} → Option {j // j ≠ i}
    | ⟨none, _⟩ => none
    | ⟨some j, h⟩ => some ⟨j, fun e ↦ h (congrArg some e)⟩
  have hin : Function.Injective φ := by
    rintro ⟨_ | j, h⟩ ⟨_ | i, h'⟩ he <;> simp_all [φ]
  have hv' : AlgebraicIndependent k (rest v i) := hv.comp _ Subtype.val_injective
  unfold Full
  convert ((hv'.option_iff_transcendental x).mpr ht).comp φ hin using 1
  funext o
  rcases o with ⟨_ | j, h⟩ <;> rfl

structure Curve (k : Type u) [Field k] [Algebra k Ω] (v : ι → Ω) (x : Ω) where
  f : MvPolynomial (Option ι) k
  relation : readAt v x f = 0
  exceptions (δ : MvPolynomial ι k) : Prime δ → {c : k | δ ∣ spec c f}.Finite
  simple : readAt v x (pderiv none f) ≠ 0
  dependent (i : ι) : Transcendental (Algebra.adjoin k (Set.range (rest v i))) x →
    readAt v x (pderiv (some i) f) ≠ 0

theorem curve [CharZero k] {v : ι → Ω} (hv : AlgebraicIndependent k v) (x : Ω)
    (hx : IsAlgebraic (Algebra.adjoin k (Set.range v)) x) : Nonempty (Curve k v x) := by
  obtain ⟨f, hi, hz, hd⟩ := equation (k := k) (fun o : Option ι ↦ o.elim x v)
    (fun h ↦ (hv.option_iff_transcendental x).mp h hx)
  exact ⟨⟨f, hz, fun _ ↦ finite_bad hv x hi hz, hd _ (full_none hv x),
    fun i hi ↦ hd _ (full_some hv x i hi)⟩⟩

open Filter IsLocalRing

structure Local (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] where
  R : Subalgebra k Ω
  loc : IsLocalRing R

namespace Local

variable (A : Local k Ω)

def Away (x : Ω) : Prop := ∃ z : A.R, IsUnit z ∧ (z : Ω) = x

def Vanish (x : Ω) : Prop := ∃ z : A.R, ¬ IsUnit z ∧ (z : Ω) = x

lemma away_ne {x : Ω} (h : A.Away x) : x ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := h
  exact fun h ↦ hz.ne_zero (Subtype.ext h)

lemma distinct {x : Ω} (h : A.Away x) (g : A.Vanish x) : False := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨y, hy, he⟩ := g
  exact hy ((show y = z from Subtype.ext he).symm ▸ hz)

lemma away_mul {x y : Ω} (h : A.Away x) (g : A.Away y) : A.Away (x * y) := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := g
  exact ⟨z * w, hz.mul hw, rfl⟩

lemma away_inv {x : Ω} (h : A.Away x) : A.Away x⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw⟩ := hz.exists_right_inv
  exact ⟨w, isUnit_of_mul_isUnit_right (hw.symm ▸ isUnit_one),
    (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hw : (z : Ω) * (w : Ω) = 1)).symm⟩

lemma away_div {x y : Ω} (h : A.Away x) (g : A.Away y) : A.Away (x / y) := by
  rw [div_eq_mul_inv]; exact A.away_mul h (A.away_inv g)

lemma away_const (c : k) (hc : c ≠ 0) : A.Away (algebraMap k Ω c) :=
  ⟨_, (isUnit_iff_ne_zero.mpr hc).map (algebraMap k A.R), rfl⟩

lemma away_of_not_vanish {x : Ω} (hx : x ∈ A.R) (h : ¬ A.Vanish x) : A.Away x := by
  by_cases he : IsUnit (⟨x, hx⟩ : A.R)
  · exact ⟨_, he, rfl⟩
  exact (h ⟨_, he, rfl⟩).elim

lemma away_coe {z : A.R} (h : A.Away z) : IsUnit z := by
  obtain ⟨y, hy, he⟩ := h
  exact (show y = z from Subtype.ext he) ▸ hy

lemma lift_x {x : Ω} {c : k} (h : A.Vanish (x - algebraMap k Ω c)) :
    ∃ y : A.R, (y : Ω) = x ∧ ¬ IsUnit (y - algebraMap k A.R c) := by
  obtain ⟨z, hz, he⟩ := h
  exact ⟨z + algebraMap k A.R c, by simp [he], by simpa using hz⟩

end Local

structure Divisor (v : ι → Ω) (δ : MvPolynomial ι k) extends Local k Ω where
  key (i : ι) : v i ∈ R
  above : ∀ f : MvPolynomial ι k,
    ¬ IsUnit (aeval (fun i ↦ (⟨v i, key i⟩ : R)) f) ↔ δ ∣ f

namespace Divisor

variable {v : ι → Ω} {δ : MvPolynomial ι k} (D : Divisor v δ)

def lift (i : ι) : D.R := ⟨v i, D.key i⟩

lemma val_read (f : MvPolynomial (Option ι) k) (x : D.R) :
    (readAt D.lift x f : Ω) = readAt v (x : Ω) f := by
  have ee := MvPolynomial.comp_aeval (fun o : Option ι ↦ o.elim x D.lift) D.R.val
  suffices D.R.val.comp (readAt D.lift x) = readAt v (x : Ω) by
    exact DFunLike.congr_fun this f
  unfold readAt
  rw [ee]
  congr 1
  funext o
  cases o <;> rfl

lemma test {x : Ω} {c : k} (f : MvPolynomial (Option ι) k)
    (hz : readAt v x f = 0) (hc : D.Vanish (x - algebraMap k Ω c)) : δ ∣ spec c f := by
  let := D.loc
  obtain ⟨z, rfl, h⟩ := D.lift_x hc
  have he : readAt D.lift z f = 0 := Subtype.ext ((D.val_read f z).trans hz)
  exact (local_test (maximalIdeal D.R) D.lift z D.above (c := c) h f).mpr
    (he.symm ▸ (maximalIdeal D.R).zero_mem)
lemma separate {x : Ω} {c : k} (f : MvPolynomial (Option ι) k)
    (hz : readAt v x f = 0) (hc : D.Vanish (x - algebraMap k Ω c))
    (hd : aeval v δ ≠ 0)
    (i : ι) (hi : D.Away (readAt v x (pderiv (some i) f)))
    (hn : D.Away (readAt v x (pderiv none f))) :
    i ∈ δ.vars ∧ D.Away ((x - algebraMap k Ω c) / aeval v δ) := by
  let := D.loc
  obtain ⟨z, rfl, h⟩ := D.lift_x hc
  have he : readAt D.lift z f = 0 := Subtype.ext ((D.val_read f z).trans hz)
  have hu (g : MvPolynomial (Option ι) k) (hg : D.Away (readAt v (z : Ω) g)) :
      readAt D.lift z g ∉ maximalIdeal D.R :=
    notMem_maximalIdeal.mpr (D.away_coe (by rwa [D.val_read]))
  obtain ⟨hv, a, b, ha, hb, hq⟩ := fresh (maximalIdeal D.R) D.lift z D.above
    (c := c) h f he i (hu _ hi) (hu _ hn)
  have ha' : D.Away a := ⟨a, notMem_maximalIdeal.mp ha, rfl⟩
  have hb' : D.Away b := ⟨b, notMem_maximalIdeal.mp hb, rfl⟩
  have ht : (aeval D.lift δ : Ω) = aeval v δ :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval D.lift D.R.val) δ
  refine ⟨hv, ?_⟩
  convert D.away_div hb' ha' using 1
  rw [div_eq_div_iff hd (D.away_ne ha'), mul_comm (b : Ω)]
  rw [← ht]
  exact congrArg D.R.val hq

end Divisor
structure Sheet (v : ι → Ω) (k : Type u) [Field k] [Algebra k Ω] (Δ : Type u) where
  poly : Δ → MvPolynomial ι k
  good (d : Δ) : Prime (poly d)
  family (d : Δ) : Set (Divisor v (poly d))
  support (x : Ω) : x ≠ 0 →
    {d | ∃ D ∈ family d, ¬ D.Away x}.Finite

namespace Sheet

variable {v : ι → Ω} {Δ I : Type u} (B : Sheet v k Δ)

def face (mark : I → ι) (d : Δ) := {i | mark i ∈ (B.poly d).vars}

def exception (x : Ω) : Set Δ := {d | ∃ D ∈ B.family d, ¬ D.Away x}

lemma legal {x : Ω} (F : Curve k v x) (s : Set Δ) (hs : s.Finite) :
    ∀ᶠ c : k in cofinite, ∀ d ∈ s, ∀ D ∈ B.family d,
      ¬ D.Vanish (x - algebraMap k Ω c) := by
  refine (eventually_all_finite hs).mpr fun d _ ↦ ?_
  have h : ∀ᶠ c : k in cofinite, ¬ B.poly d ∣ spec c F.f := by
    rw [eventually_cofinite]
    simpa using F.exceptions _ (B.good d)
  exact h.mono fun _ hc D _ hu ↦ hc (D.test _ F.relation hu)

theorem general (hv : AlgebraicIndependent k v) {x : Ω} (F : Curve k v x)
    (mark : I → ι) (J : Set I) (hj : J.Finite) (hne : J.Nonempty)
    (htr : ∀ j ∈ J, Transcendental (Algebra.adjoin k (Set.range (rest v (mark j)))) x)
    (hmiss : ∀ j ∉ J, ∀ d, j ∈ B.face mark d → ∀ D ∈ B.family d,
      ∀ c : k, D.Away (x - algebraMap k Ω c))
    (s : Set Δ) (hs : s.Finite) :
    ∀ᶠ c : k in cofinite, ∀ d, ∀ D ∈ B.family d, D.Vanish (x - algebraMap k Ω c) →
      d ∉ s ∧ B.face mark d = J ∧ D.Away ((x - algebraMap k Ω c) / aeval v (B.poly d)) := by
  let t := readAt v x (pderiv none F.f)
  let g (i : I) := readAt v x (pderiv (some (mark i)) F.f)
  have h1 : (B.exception t).Finite := B.support t F.simple
  have h2 : (⋃ i ∈ J, B.exception (g i)).Finite :=
    hj.biUnion fun i hi ↦ B.support _ (F.dependent _ (htr i hi))
  filter_upwards [B.legal F s hs, B.legal F _ h1, B.legal F _ h2] with c hc ht hg
  intro d D hd hu
  have ht' : D.Away t := by
    by_contra h
    exact ht _ ⟨D, hd, h⟩ _ hd hu
  have hδ : aeval v (B.poly d) ≠ 0 :=
    fun h ↦ (B.good d).ne_zero (algebraicIndependent_iff.mp hv _ h)
  have hstep (j : I) (hj : j ∈ J) : mark j ∈ (B.poly d).vars ∧
      D.Away ((x - algebraMap k Ω c) / aeval v (B.poly d)) := by
    apply D.separate F.f F.relation hu hδ (mark j) _ ht'
    by_contra h
    exact hg d (Set.mem_iUnion₂.mpr ⟨j, hj, D, hd, h⟩) _ hd hu
  refine ⟨fun h ↦ hc d h D hd hu, Set.Subset.antisymm ?_ (fun j hj ↦ (hstep j hj).1),
    (hstep _ hne.choose_spec).2⟩
  intro j h
  by_contra hn
  exact D.distinct (hmiss j hn d h D hd c) hu

end Sheet

end PencilCurve


namespace PencilCurve.Local

open Filter IsLocalRing
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (A : Local k Ω)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-226660.lean#L722-L728 (via LTS Wiki)
private lemma one_add_unit {L : Type*} [CommRing L] [IsLocalRing L]
    {x : L} (hx : x ∈ maximalIdeal L) : IsUnit (1 + x) := by
  by_contra h
  have hg := (IsLocalRing.mem_maximalIdeal _).mpr h
  have h1 := (maximalIdeal L).sub_mem hg hx
  rw [add_sub_cancel_right] at h1
  exact (maximalIdeal.isMaximal L).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)


lemma away_of_diff {x y : Ω} (hx : A.Vanish x) (h : A.Away (y - x)) : A.Away y := by
  let := A.loc
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, he⟩ := h
  have h' : IsUnit (b + a) := by
    by_contra hn
    apply notMem_maximalIdeal.mpr hb
    simpa using (maximalIdeal A.R).sub_mem ((mem_maximalIdeal _).mpr hn)
      ((mem_maximalIdeal _).mpr ha)
  exact ⟨_, h', by simp [he]⟩

lemma centers {x : Ω} {a b : k} (hx : A.Vanish (x - algebraMap k Ω a))
    (hne : a ≠ b) : A.Away (x - algebraMap k Ω b) := by
  apply A.away_of_diff hx
  convert A.away_const (a-b) (sub_ne_zero.mpr hne) using 1
  rw [map_sub]; ring

lemma few (x : Ω) : ∀ᶠ c : k in cofinite, ¬ A.Vanish (x - algebraMap k Ω c) := by
  rw [eventually_cofinite]
  apply Set.Subsingleton.finite
  intro a ha b hb
  by_contra hn
  exact A.distinct (A.centers (not_not.mp ha) hn) (not_not.mp hb)

lemma at_pole {x : Ω} (hx : A.Vanish x⁻¹) (a : k) : A.Away (1 - algebraMap k Ω a * x⁻¹) := by
  let := A.loc
  obtain ⟨b, hb, he⟩ := hx
  refine ⟨1 + -(algebraMap k A.R a * b), one_add_unit ?_, by simp [he, sub_eq_add_neg]⟩
  exact (maximalIdeal A.R).neg_mem ((maximalIdeal A.R).mul_mem_left (algebraMap k A.R a) (mem_maximalIdeal _ |>.mpr hb))

lemma dichotomy {x : Ω} (hx : x ∉ A.R) (hy : x⁻¹ ∈ A.R) : A.Vanish x⁻¹ := by
  by_contra h
  obtain ⟨z, _, he⟩ := A.away_inv (A.away_of_not_vanish hy h)
  exact hx ((by simpa using he : (z : Ω) = x) ▸ z.2)

lemma ratio {x : Ω} (h : x ∈ A.R ∨ x⁻¹ ∈ A.R) {a b : k}
    (ha : ¬ A.Vanish (x - algebraMap k Ω a)) (hb : ¬ A.Vanish (x - algebraMap k Ω b)) :
    A.Away ((x - algebraMap k Ω a) / (x - algebraMap k Ω b)) := by
  by_cases hx : x ∈ A.R
  · exact A.away_div (A.away_of_not_vanish (A.R.sub_mem hx (A.R.algebraMap_mem _)) ha)
      (A.away_of_not_vanish (A.R.sub_mem hx (A.R.algebraMap_mem _)) hb)
  have hz : x ≠ 0 := by rintro rfl; exact hx A.R.zero_mem
  have hv := A.dichotomy hx (h.resolve_left hx)
  convert A.away_div (A.at_pole hv a) (A.at_pole hv b) using 1
  rw [← mul_div_mul_right _ _ (inv_ne_zero hz)]
  simp [sub_mul, hz]

lemma detect {x : Ω} (hx : x ∉ A.R) (hy : x⁻¹ ∉ A.R) (a : k) :
    (x - algebraMap k Ω a)⁻¹ ∉ A.R := by
  intro h
  have hx' : x - algebraMap k Ω a ∉ A.R :=
    fun h' ↦ hx (by simpa using A.R.add_mem h' (A.R.algebraMap_mem a))
  have hz : x - algebraMap k Ω a ≠ 0 := by
    intro he
    exact hx' (he.symm ▸ A.R.zero_mem)
  have hu := A.at_pole (A.dichotomy hx' h) (-a)
  obtain ⟨z, _, he⟩ := A.away_inv hu
  apply hy
  have h' : x⁻¹ = (x - algebraMap k Ω a)⁻¹ * z := by
    rw [he, map_neg, neg_mul, sub_neg_eq_add, ← mul_inv, mul_add, mul_one,
      mul_left_comm _ (algebraMap k Ω a), mul_inv_cancel₀ hz, mul_one, sub_add_cancel]
  rw [h']; exact A.R.mul_mem h z.2

end PencilCurve.Local

namespace Atlas

open PencilCurve Radicals Filter

variable {E Ω k ι Δ : Type u} [Field E] [Field Ω] [Field k] [Algebra E Ω]
  [Algebra k Ω] (A : Atlas E Ω)

lemma pin [CharZero k] (w₀ : k) (hw : w₀ ≠ 0) (x : Ω)
    {P : k → Prop} (h : ∀ᶠ c : k in cofinite, P c) :
    ∃ c : k, P c ∧ ∃ (n : ℕ) (t : k), t ≠ 0 ∧
      1 + algebraMap k Ω w₀ * n * x = algebraMap k Ω t * (x - algebraMap k Ω c) := by
  let f (n : ℕ) := -(w₀ * (n : k))⁻¹
  have hf : Function.Injective f := by
    intro n m e
    exact Nat.cast_injective (R := k) (mul_left_cancel₀ hw
      (inv_injective (neg_injective e)))
  obtain ⟨n, hn, hp⟩ := ((eventually_cofinite_ne (0 : ℕ)).and
    (hf.tendsto_cofinite.eventually h)).exists
  have hu := mul_ne_zero hw (Nat.cast_ne_zero (R := k) |>.mpr hn)
  refine ⟨f n, hp, n, _, hu, ?_⟩
  have he : w₀ * (n : k) * f n = -1 := by unfold f; rw [mul_neg, mul_inv_cancel₀ hu]
  rw [mul_sub, ← map_mul, he, map_neg, map_one, sub_neg_eq_add, add_comm, map_mul, map_natCast]

def coordinate (j : A.I) := A.r j ^ A.p j
def region (i : A.Task) := {j | A.variableOf i ∉ A.C j}

lemma primary (i : A.Task) : A.label i ∈ A.region i := i.2.1

lemma cord_ne (j : A.I) : A.coordinate j ≠ 0 :=
  fun h ↦ A.variable_mem j (h.symm ▸ (A.C j).zero_mem : A.coordinate j ∈ A.C j)

structure Grid (k ι Δ : Type u) [Field k] [Algebra k Ω] where
  v : ℕ → ι → Ω
  independent (p : ℕ) : AlgebraicIndependent k (v p)
  alg (p : ℕ) (x : Ω) : IsAlgebraic (Algebra.adjoin k (Set.range (v p))) x
  mark : A.I → ι
  sheet (p : ℕ) : Sheet (v p) k Δ
  face : Δ → Set A.I
  valid (p : ℕ) (d : Δ) : (sheet p).face mark d = face d
  clean : Δ → Prop
  finite (J : Set A.I) : J.Finite → {d | face d = J ∧ ¬ clean d}.Finite
  sparse (J : Set A.I) : Countable {i // A.region i = J}
  loc : A.I → Local k Ω
  loc_eq (j : A.I) (x : Ω) : x ∈ (loc j).R ↔ x ∈ A.R j
  loc_unit (j : A.I) (x : Ω) : (loc j).Away x → (A.P j).UnitAt x
  constant (p : ℕ) : ∃ t : k, algebraMap k Ω t = A.w p
  coeff (j : A.I) (x : k) : algebraMap k Ω x ∈ A.C j
  pure (j : A.I) (x : Ω) (n : ℕ) : 0 < n → x ^ n ∈ A.C j → x ∈ A.C j
  outside (j h : A.I) : h ≠ j → A.coordinate h ∈ A.C j
  essential (p : ℕ) (j : A.I) (x : Ω) : x ∉ A.C j →
    Transcendental (Algebra.adjoin k (Set.range (rest (v p) (mark j)))) x
  point (p : ℕ) (d : Δ) : Divisor (v p) ((sheet p).poly d) → Point Ω
  local_unit (p : ℕ) (d : Δ) (D) : D ∈ (sheet p).family d →
    ∀ x : Ω, D.Away x → (point p d D).UnitAt x
  unit_coord (p : ℕ) (d : Δ) : clean d → ∀ D ∈ (sheet p).family d,
    ∀ j : A.I, D.Away (A.coordinate j)
  unit_const (p : ℕ) (d : Δ) (D) : D ∈ (sheet p).family d →
    ∀ j ∈ face d, ∀ x ∈ A.C j, x ≠ 0 → D.Away x
  valuation (p : ℕ) (d : Δ) (D) : D ∈ (sheet p).family d →
    ∀ x : Ω, x ∈ D.R ∨ x⁻¹ ∈ D.R
  center (p : ℕ) (j : A.I) : p = A.p j → ∀ x ∉ A.R j,
    ∃ d, ∃ D ∈ (sheet p).family d, A.R j ≤ D.R.toSubring ∧ D.Vanish x⁻¹
  move (p : ℕ) (d : Δ) (D) : D ∈ (sheet p).family d →
    ∀ j ∈ face d, p = A.p j → A.R j ≤ D.R.toSubring →
    ∃ r : Ω, r ^ p = MvPolynomial.aeval (v p) ((sheet p).poly d) ∧
      r ^ p ∈ (⊥ : IntermediateField E Ω) ∧
      ∃ σ ∈ ((A.P j).inertia E ⊓ (IntermediateField.adjoin E (A.C j : Set Ω)).fixingSubgroup)
        ⊓ (point p d D).inertia E, σ r ≠ r

namespace Grid

variable {A} (G : A.Grid k ι Δ)

def zeros (i : A.Task) (a : k) : Set Δ :=
  {d | ∃ D ∈ (G.sheet (A.degree i)).family d,
    D.Vanish (A.variableOf i - algebraMap k Ω a)}

def eligible (i : A.Task) (s : Set Δ) (a : k) : Prop :=
  (∀ j ∈ A.region i, ¬ (G.loc j).Vanish (A.variableOf i - algebraMap k Ω a)) ∧
  ∀ d, ∀ D ∈ (G.sheet (A.degree i)).family d,
    D.Vanish (A.variableOf i - algebraMap k Ω a) →
    d ∉ s ∧ G.face d = A.region i ∧ G.clean d ∧
    D.Away ((A.variableOf i - algebraMap k Ω a) /
      MvPolynomial.aeval (G.v (A.degree i)) ((G.sheet (A.degree i)).poly d))

include G in
lemma nonconstant (i : A.Task) (a : k) :
    A.variableOf i - algebraMap k Ω a ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  exact A.primary i (he.symm ▸ G.coeff (A.label i) a : A.variableOf i ∈ A.C (A.label i))

lemma varying [CharZero k] (i : A.Task) (s : Set Δ) (hs : s.Finite) :
    ∀ᶠ a in cofinite, G.eligible i s a := by
  let p := A.degree i
  let x := A.variableOf i
  have hj : (A.region i).Finite := A.support x
  obtain ⟨F⟩ := curve (G.independent p) x (G.alg p x)
  have ho (j : A.I) (hj : j ∉ A.region i) (d : Δ) (hd : j ∈ (G.sheet p).face G.mark d)
      (D) (hD : D ∈ (G.sheet p).family d) (a : k) :
      D.Away (x - algebraMap k Ω a) := by
    rw [G.valid] at hd
    exact G.unit_const p d D hD j hd _ ((A.C j).sub_mem (not_not.mp hj) (G.coeff j a))
      (G.nonconstant i a)
  have hg := (G.sheet p).general (G.independent p) F G.mark (A.region i)
    hj ⟨_, A.primary i⟩ (fun j h ↦ G.essential p j x h) ho _ (hs.union (G.finite _ hj))
  have hl : ∀ᶠ a in cofinite, ∀ j ∈ A.region i, ¬ (G.loc j).Vanish (x - algebraMap k Ω a) :=
    (eventually_all_finite hj).mpr fun j _ ↦ (G.loc j).few x
  filter_upwards [hg, hl] with a ha h
  refine ⟨h, fun d D hD hd ↦ ?_⟩
  obtain ⟨hn, he, hu⟩ := ha d D hD hd
  rw [G.valid] at he
  exact ⟨fun h ↦ hn (.inl h), he, Classical.byContradiction fun h ↦ hn (.inr ⟨he, h⟩), hu⟩

lemma small (i : A.Task) (a : k) : (G.zeros i a).Finite := by
  apply ((G.sheet _).support _ (G.nonconstant i a)).subset
  rintro d ⟨D, hD, hd⟩
  exact ⟨D, hD, fun hu ↦ D.distinct hu hd⟩

lemma clean_zero {i : A.Task} {s : Set Δ} {a : k} (h : G.eligible i s a)
    {d : Δ} (hd : d ∈ G.zeros i a) : d ∉ s ∧ G.face d = A.region i ∧ G.clean d := by
  obtain ⟨D, hD, hv⟩ := hd
  obtain ⟨hn, he, hc, _⟩ := h.2 d D hD hv
  exact ⟨hn, he, hc⟩

structure Data (i : A.Task) (s : Set Δ) where
  a : k
  b : k
  ha : G.eligible i s a
  hb : G.eligible i s b
  ne : a ≠ b
  y : Ω
  eqn : A.equation i y
  t : k
  nz : t ≠ 0
  rel : y ^ A.degree i =
    algebraMap k Ω t *
    ((A.variableOf i - algebraMap k Ω a) / (A.variableOf i - algebraMap k Ω b)) /
    A.coordinate (A.label i)

lemma prepare [CharZero k] [IsAlgClosed Ω] (i : A.Task) (s : Set Δ) (hs : s.Finite) :
    Nonempty (G.Data i s) := by
  let p := A.degree i
  let x := A.variableOf i
  obtain ⟨w, hw⟩ := G.constant p
  have hp := A.pr (A.label i)
  change p = 2 ∨ p = 3 at hp
  have h1 : 1 < p := by omega
  have hn : w ≠ 1 := fun e ↦ (A.prim _ hp).ne_one h1 (hw.symm.trans (by rw [e, map_one]))
  have h := pow_ne_zero p (sub_ne_zero.mpr hn)
  have h0 : algebraMap k Ω ((w - 1) ^ p) = (A.w p - 1) ^ p := by rw [map_pow, map_sub, hw, map_one]
  obtain ⟨a, ha, m, u, hu, hm⟩ := pin _ h x (G.varying i s hs)
  obtain ⟨b, ⟨hb, hne⟩, n, v, hv, hn'⟩ := pin _ h x
    ((G.varying i s hs).and (eventually_cofinite_ne a))
  let z := algebraMap k Ω (u/v) * ((x - algebraMap k Ω a) / (x - algebraMap k Ω b))
  have hz : z ≠ 0 := mul_ne_zero ((map_ne_zero (algebraMap k Ω)).mpr (div_ne_zero hu hv))
      (div_ne_zero (G.nonconstant i a) (G.nonconstant i b))
  let d := A.coordinate (A.label i)
  have hd : d ≠ 0 := A.cord_ne (A.label i)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z / d) (show 0 < p by omega)
  refine ⟨⟨a, b, ha, hb, Ne.symm hne, y, ⟨?_, m, n, ?_⟩, u/v, div_ne_zero hu hv, hy⟩⟩
  · rintro rfl
    exact (div_ne_zero hz hd) (hy.symm.trans (zero_pow (by omega)))
  · change d * y ^ p = (1 + (A.w p - 1) ^ p * m * x) / (1 + (A.w p - 1) ^ p * n * x)
    rw [← h0, hm, hn', hy, mul_div_cancel₀ _ hd]
    unfold z
    rw [map_div₀, div_mul_div_comm]

def fibers (p : ℕ) (d : Δ) : Set (Point Ω) :=
  {P | G.clean d ∧ ∃ D ∈ (G.sheet p).family d, G.point p d D = P}

namespace Data

variable {G} {i : A.Task} {s : Set Δ} (T : G.Data i s)

def projections := G.zeros i T.a ∪ G.zeros i T.b

lemma color {d : Δ} (h : d ∈ T.projections) : d ∉ s ∧ G.face d = A.region i ∧ G.clean d :=
  h.elim (G.clean_zero T.ha) (G.clean_zero T.hb)

lemma units {d : Δ} (hd : d ∉ T.projections) : ∀ P ∈ G.fibers (A.degree i) d,
    P.UnitAt (T.y ^ A.degree i) := by
  rintro _ ⟨hc, D, hD, rfl⟩
  apply G.local_unit _ _ _ hD
  rw [T.rel]
  exact D.away_div (D.away_mul (D.away_const T.t T.nz)
    (D.ratio (G.valuation _ _ _ hD _)
      (fun h ↦ hd (.inl ⟨D, hD, h⟩)) (fun h ↦ hd (.inr ⟨D, hD, h⟩))))
    (G.unit_coord _ _ hc _ hD _)

lemma outside (j : A.I) (hj : j ∉ A.region i) : A.quiet j T.y := by
  have he : A.label i ≠ j := fun e ↦ hj (e ▸ A.primary i)
  have h : A.variableOf i ∈ A.C j := not_not.mp hj
  have hp := A.pr (A.label i)
  apply Or.inl
  apply G.pure j T.y (A.degree i) (by unfold degree; omega)
  rw [T.rel]
  exact (A.C j).div_mem ((A.C j).mul_mem (G.coeff _ _)
    ((A.C j).div_mem ((A.C j).sub_mem h (G.coeff _ _)) ((A.C j).sub_mem h (G.coeff _ _))))
      (G.outside _ _ he)

lemma regular (j : A.I) (hj : j ∈ A.region i) (hp : A.degree i = A.p j)
    (hx : A.variableOf i ∈ (G.loc j).R ∨ (A.variableOf i)⁻¹ ∈ (G.loc j).R) :
    A.quiet j T.y := by
  have he : A.label i ≠ j := by
    intro e
    rw [← e, G.loc_eq, G.loc_eq] at hx
    exact hx.elim i.2.2.1 i.2.2.2
  apply Or.inr
  refine ⟨A.r (A.label i), ?_, ?_, ?_⟩
  · apply G.pure _ _ (A.degree i) _ (G.outside _ _ he)
    unfold degree; rcases A.pr (A.label i) with h|h <;> omega
  · intro e
    apply A.cord_ne (A.label i)
    unfold coordinate
    rw [e, zero_pow]
    rcases A.pr (A.label i) with h|h <;> omega
  · rw [← hp, T.rel]
    change (A.P j).UnitAt (_ / A.coordinate (A.label i) * A.coordinate (A.label i))
    rw [div_mul_cancel₀ _ (A.cord_ne _)]
    exact G.loc_unit _ _ ((G.loc j).away_mul ((G.loc j).away_const _ T.nz)
      ((G.loc j).ratio hx (T.ha.1 j hj) (T.hb.1 j hj)))

theorem split (j : A.I) (hp : A.degree i = A.p j) :
    A.quiet j T.y ∨ ∃ d ∈ T.projections, ∃ P ∈ G.fibers (A.p j) d, A.divisor j T.y P := by
  by_cases hj : j ∈ A.region i
  · by_cases hx : A.variableOf i ∈ (G.loc j).R ∨ (A.variableOf i)⁻¹ ∈ (G.loc j).R
    · exact Or.inl (T.regular j hj hp hx)
    apply Or.inr
    have hf := (G.loc j).detect (not_or.mp hx).1 (not_or.mp hx).2 T.a
    rw [G.loc_eq] at hf
    obtain ⟨d, D, hD, hR, hu⟩ := G.center _ j hp _ hf
    rw [inv_inv] at hu
    obtain ⟨_, he, hc, hz⟩ := T.ha.2 d D hD hu
    obtain ⟨r, hr, hb, hs⟩ := G.move _ d _ hD j (he.symm ▸ hj) hp hR
    refine ⟨d, .inl ⟨D, hD, hu⟩, G.point _ d D, ?_, r, ?_, hs, ?_, ?_⟩
    · rw [← hp]; exact ⟨hc, D, hD, rfl⟩
    · rw [← hp]; exact hb
    · exact G.local_unit _ _ _ hD _ (G.unit_coord _ _ hc _ hD j)
    · apply G.local_unit _ _ _ hD
      rw [← hp, T.rel, hr]
      convert D.away_div (D.away_mul (D.away_const _ T.nz)
        (D.away_div hz (D.centers hu T.ne))) (G.unit_coord _ _ hc _ hD (A.label i)) using 1
      simp only [div_eq_mul_inv]
      ring
  exact Or.inl (T.outside j hj)

end Data

noncomputable def pencils [CharZero k] [IsAlgClosed Ω] : A.Pencils where
  Z := Set A.I
  Δ := Δ
  zone := A.region
  color := G.face
  lifts := G.fibers
  sparse := G.sparse
  choose i s hs := by
    obtain ⟨T⟩ := G.prepare i s hs
    exact ⟨T.y, T.projections, (G.small i T.a).union (G.small i T.b),
      Set.disjoint_left.mpr fun _ hd he ↦ (T.color he).1 hd, fun _ hd ↦ (T.color hd).2.1,
      T.eqn, fun _ hd ↦ T.units hd, T.split⟩

theorem disproof [CharZero k] [CharZero Ω] [IsAlgClosed Ω] [IsGalois E Ω]
    (M : A.Geometry) (G : A.Grid k ι Δ) :
    NoMinimum.{u} :=
  disproof_of_geometry A M G.pencils

end Grid

end Atlas

end OMA.MO390918

end
end

universe u
noncomputable section

namespace OMA.MO390918.Height

open Polynomial
variable {A Ω : Type u} [CommRing A] [Field Ω] [Algebra A Ω]

structure Above (V : ValuationSubring Ω) (d : A) : Prop where
  mem (a : A) : algebraMap A Ω a ∈ V
  van (a : A) : V.valuation (algebraMap A Ω a) < 1 ↔ d ∣ a

theorem above_exists (inj : Function.Injective (algebraMap A Ω)) {d : A} (hd : Prime d) :
    ∃ V : ValuationSubring Ω, Above V d := by
  let P := Ideal.span {d}
  have : P.IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd
  let L := Localization.AtPrime P
  have h (a : P.primeCompl) : IsUnit (algebraMap A Ω a.val) := by
    rw [isUnit_iff_ne_zero, ne_eq, ← map_zero (algebraMap A Ω), inj.eq_iff]
    exact fun he ↦ a.2 (by rw [he]; exact P.zero_mem)
  let f : L →+* Ω := IsLocalization.lift h
  obtain ⟨V, hv, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  have he (a : A) : f (algebraMap A L a) = algebraMap A Ω a := IsLocalization.lift_eq h a
  refine ⟨V, fun a ↦ he a ▸ hv _, fun a ↦ ?_⟩
  rw [← he, ← Ideal.mem_span_singleton]
  let g := f.codRestrict V.toSubring hv
  change V.valuation ((g (algebraMap A L a) : V) : Ω) < 1 ↔ a ∈ P
  rw [← V.valuation_lt_one_iff]
  change ¬ IsUnit (g (algebraMap A L a)) ↔ _
  rw [isUnit_map_iff, IsLocalization.AtPrime.isUnit_to_map_iff L P]
  exact not_not

lemma twice {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Nontrivial Γ]
    (v : Valuation Ω Γ) (s : Finset ℕ) (f : ℕ → Ω)
    (h : ∑ i ∈ s, f i = 0) (e : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ v (f i) = v (f j) ∧ f i ≠ 0 := by
  obtain ⟨k, hk, hfk⟩ := e
  obtain ⟨i, hi, hm⟩ := s.exists_max_image (fun j ↦ v (f j)) ⟨k, hk⟩
  have hp := (v.pos_iff.mpr hfk).trans_le (hm k hk)
  by_cases t : ∃ j ∈ s, i ≠ j ∧ v (f i) = v (f j)
  · obtain ⟨j, hj, ne, he⟩ := t
    rcases ne.lt_or_gt with lt | gt
    · exact ⟨i, hi, j, hj, lt, he, v.pos_iff.mp hp⟩
    · exact ⟨j, hj, i, hi, gt, he.symm, v.pos_iff.mp (he ▸ hp)⟩
  have eq := v.map_sum_eq_of_lt (f := f) hi (by
    intro j hj
    obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
    exact (hm j hj).lt_of_ne fun e ↦ t ⟨j, hj, Ne.symm (by simpa using hn), e.symm⟩)
  rw [h, map_zero] at eq
  exact (hp.ne eq).elim

variable [IsDomain A] [WfDvdMonoid A] {V : ValuationSubring Ω} {d : A}

lemma Above.power (h : Above V d) (hd : Prime d) {a : A} (ha : a ≠ 0) :
    ∃ n : ℕ, V.valuation (algebraMap A Ω a) = V.valuation (algebraMap A Ω d) ^ n := by
  obtain ⟨n,b,hb,rfl⟩ := WfDvdMonoid.max_power_factor ha hd.irreducible
  have he := ((V.valuation_le_one_iff _).mpr (h.mem b)).eq_of_not_lt ((h.van b).not.mpr hb)
  exact ⟨n, by rw [map_mul, map_pow, map_mul, map_pow, he, mul_one]⟩

lemma Above.ratio (h : Above V d) (hd : Prime d)
    (inj : Function.Injective (algebraMap A Ω))
    {x : Ω} (hx : x ≠ 0) (ha : IsAlgebraic A x) :
    ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, V.valuation x ^ n = V.valuation (algebraMap A Ω d) ^ m := by
  obtain ⟨f, hf, he⟩ := ha
  rw [aeval_eq_sum_range] at he
  simp only [Algebra.smul_def] at he
  have hne {a : A} (h : a ≠ 0) : algebraMap A Ω a ≠ 0 := by
    rwa [ne_eq, ← map_zero (algebraMap A Ω), inj.eq_iff]
  obtain ⟨i, _, j, _, hij, eq, hi⟩ := twice V.valuation _ _ he
    ⟨f.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), mul_ne_zero
      (hne (by rwa [coeff_natDegree, leadingCoeff_ne_zero])) (pow_ne_zero _ hx)⟩
  have hj := V.valuation.ne_zero_iff.mp (eq ▸ V.valuation.ne_zero_iff.mpr hi)
  obtain ⟨r, hr⟩ := h.power hd (a := f.coeff i) (by intro e; simp [e] at hi)
  obtain ⟨s, hs⟩ := h.power hd (a := f.coeff j) (by intro e; simp [e] at hj)
  refine ⟨j-i, Nat.sub_pos_of_lt hij, (r : ℤ) - s, ?_⟩
  have hn := V.valuation.ne_zero_iff.mpr (hne hd.ne_zero)
  rw [zpow_sub₀ hn, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hn)]
  rw [map_mul, map_mul, map_pow, map_pow, hr, hs] at eq
  apply mul_right_cancel₀ (pow_ne_zero i (V.valuation.ne_zero_iff.mpr hx))
  rw [eq, mul_comm (V.valuation x ^ (j-i)), mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]

section
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {z a b : Γ} {r s : ℚ}

def Link (z a : Γ) (r : ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, a ^ n = z ^ m ∧ r = m / (n : ℚ)

lemma Link.mul (hz : z ≠ 0) (ha : Link z a r) (hb : Link z b s) :
    Link z (a*b) (r+s) := by
  obtain ⟨n, hn, m, ha, rfl⟩ := ha
  obtain ⟨j, hj, i, hb, rfl⟩ := hb
  refine ⟨n*j, by positivity, m*j+i*n, ?_, ?_⟩
  · rw [mul_pow, pow_mul, mul_comm n, pow_mul, ha, hb, zpow_add₀ hz, zpow_mul,
      zpow_mul z i, zpow_natCast, zpow_natCast]
  · push_cast
    field_simp

lemma Link.anti (hz : 0 < z) (hl : z < 1) (ha : Link z a r) (hb : Link z b s) :
    a ≤ b ↔ s ≤ r := by
  obtain ⟨n, hn, m, ha, rfl⟩ := ha
  obtain ⟨j, hj, i, hb, rfl⟩ := hb
  have hanti : StrictAnti fun e : ℤ ↦ z ^ e :=
    fun _ _ ↦ zpow_lt_zpow_right_of_lt_one₀ hz hl
  rw [← pow_le_pow_iff_left₀ (show 0 ≤ a from zero_le) (show 0 ≤ b from zero_le) (Nat.mul_pos hn hj).ne',
    pow_mul, mul_comm n, pow_mul, ha, hb, ← zpow_natCast, ← zpow_natCast (z ^ i),
    ← zpow_mul, ← zpow_mul, hanti.le_iff_ge, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

end

lemma Above.order (h : Above V d) (hd : Prime d)
    (inj : Function.Injective (algebraMap A Ω)) (alg : ∀ x : Ω, IsAlgebraic A x) :
    ∃ D : Forcing.Order Ω, ∀ x : Ω, x ≠ 0 → (x ∈ V ↔ 0 ≤ D.v x) := by
  let z := V.valuation (algebraMap A Ω d)
  have hz : 0 < z := V.valuation.pos_iff.mpr (by
    rw [ne_eq, ← map_zero (algebraMap A Ω), inj.eq_iff]
    exact hd.ne_zero)
  have hl : z < 1 := (h.van _).mpr dvd_rfl
  have he (x : Ω) : ∃ r : ℚ, x ≠ 0 → Link z (V.valuation x) r := by
    by_cases hx : x = 0
    · exact ⟨0, fun e ↦ (e hx).elim⟩
    obtain ⟨n, hn, m, hm⟩ := h.ratio hd inj hx (alg x)
    exact ⟨_, fun _ ↦ ⟨n, hn, m, hm, rfl⟩⟩
  choose v hv using he
  have ho : Link z 1 0 := ⟨1, one_pos, 0, by simp⟩
  have hmem (x : Ω) (hx : x ≠ 0) : x ∈ V ↔ 0 ≤ v x :=
    (V.valuation_le_one_iff x).symm.trans ((hv x hx).anti hz hl ho)
  refine ⟨⟨v, ?_, ?_, ?_⟩, hmem⟩
  · intro x y hx hy
    have hf := hv _ (mul_ne_zero hx hy)
    rw [map_mul] at hf
    have hg := (hv x hx).mul hz.ne' (hv y hy)
    exact le_antisymm ((hg.anti hz hl hf).mp le_rfl) ((hf.anti hz hl hg).mp le_rfl)
  · intro x hx hne
    have ha := V.valuation.map_add 1 x
    rw [map_one] at ha
    rcases le_max_iff.mp ha with ht | ht
    · exact min_le_of_left_le (((hv _ hne).anti hz hl ho).mp ht)
    · exact min_le_of_right_le (((hv _ hne).anti hz hl (hv x hx)).mp ht)
  · intro x hx hvx
    have ht : V.valuation 1 < V.valuation x := by
      rw [map_one, ← not_le, (hv _ hx).anti hz hl ho]
      exact hvx.not_ge
    have he := V.valuation.map_add_eq_of_lt_right ht
    have hn : 1+x ≠ 0 := V.valuation.ne_zero_iff.mp (he.symm ▸ V.valuation.ne_zero_iff.mpr hx)
    exact le_antisymm (((hv x hx).anti hz hl (hv _ hn)).mp he.ge)
      (((hv _ hn).anti hz hl (hv x hx)).mp he.le)

end OMA.MO390918.Height

namespace OMA.MO390918.Height

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/ErdosUlamProblem.erdos_ulam_problem.variants.solymosi_de_zeeuw.R1.H1.R1.H2.R1.H1.lean#L59-L66 (via LTS Wiki)

namespace SolymosiDeZeeuw.FinitePoles

open IsDedekindDomain

open scoped nonZeroDivisors Polynomial IntermediateField.algebraAdjoinAdjoin

theorem mem_of_integral {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (v : ValuationSubring K) (h : ∀ r : R, algebraMap R K r ∈ v)
    {x : K} (hx : IsIntegral R x) : x ∈ v := by
  let ρ : R →+* v := (algebraMap R K).codRestrict v.toSubring h
  let : Algebra R v := ρ.toAlgebra
  let : IsScalarTower R v K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := v))
  exact hz ▸ z.property

end SolymosiDeZeeuw.FinitePoles

open Polynomial IsFractionRing SolymosiDeZeeuw.FinitePoles
variable {A Ω : Type u} [CommRing A] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} {d : A}

lemma Above.integral (h : Above V d) {x : Ω} (hx : IsIntegral A x) : x ∈ V :=
  mem_of_integral V h.mem hx

lemma Above.nvan (h : Above V d) {a : A} (ha : ¬ d ∣ a) :
    V.valuation (algebraMap A Ω a) = 1 :=
  ((V.valuation_le_one_iff _).mpr (h.mem a)).eq_of_not_lt ((h.van _).not.mpr ha)

variable (E : Type u) [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
    [Algebra E Ω] [IsScalarTower A E Ω] [IsGalois E Ω]

include E in
lemma inj_base : Function.Injective (algebraMap A Ω) := by
  rw [IsScalarTower.algebraMap_eq A E Ω]
  exact (algebraMap E Ω).injective.comp (IsFractionRing.injective A E)

include E in
lemma alg_base (x : Ω) : IsAlgebraic A x := by
  have : Algebra.IsAlgebraic A E := IsLocalization.isAlgebraic E (nonZeroDivisors A)
  exact (Algebra.IsAlgebraic.isAlgebraic (R := E) x).restrictScalars A

include E in
lemma clear (x : Ω) : ∃ a : A, a ≠ 0 ∧ IsIntegral A (algebraMap A Ω a * x) := by
  simpa only [Algebra.smul_def] using (alg_base (A := A) E x).exists_integral_multiple

include E in
lemma conj_integral (σ : Gal(Ω/E)) (x : Ω) (hx : IsIntegral A x) : IsIntegral A (σ x) :=
  hx.map (σ.restrictScalars A)

variable [UniqueFactorizationMonoid A]

lemma integer (x : E)
    (h : ∀ d : A, Prime d → ∃ V : ValuationSubring Ω, Above V d ∧ algebraMap E Ω x ∈ V) :
    x ∈ Set.range (algebraMap A E) := by
  apply isInteger_of_isUnit_den
  by_contra hn
  obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hn
    (mem_nonZeroDivisors_iff_ne_zero.mp (den A x).2)
  obtain ⟨V, hv, hx⟩ := h p hp.prime
  have he : algebraMap A E (num A x) = x * algebraMap A E (den A x) :=
    (div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den A x).2)).mp (mk'_num_den' A x)
  refine hp.not_isUnit (num_den_reduced A x ?_ hd)
  apply (hv.van _).mp
  rw [IsScalarTower.algebraMap_apply A E Ω, he, map_mul, map_mul,
    ← IsScalarTower.algebraMap_apply A E Ω]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((V.valuation_le_one_iff _).mpr hx) zero_le)
  rw [one_mul]
  exact (hv.van _).mpr hd

theorem global (x : Ω)
    (h : ∀ d : A, Prime d → ∃ V : ValuationSubring Ω, Above V d ∧ ∀ σ : Gal(Ω/E), σ x ∈ V) :
    IsIntegral A x := by
  have hl : minpoly E x ∈ lifts (algebraMap A E) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    apply integer (Ω := Ω) E
    intro d hd
    obtain ⟨V, hv, hσ⟩ := h d hd
    exact ⟨V, hv, Plane.coeff_mem V.toSubring hσ i⟩
  obtain ⟨f, hf⟩ := (mem_lifts _).mp hl
  refine ⟨f, monic_of_injective (IsFractionRing.injective A E) ?_, ?_⟩
  · rw [hf]
    exact minpoly.monic (Algebra.IsIntegral.isIntegral x)
  · change aeval x f = 0
    rw [← aeval_map_algebraMap E, hf, minpoly.aeval]

lemma Above.assoc {e : A} (h : Above V d) (he : Associated d e) : Above V e :=
  ⟨h.mem, fun a ↦ (h.van a).trans he.dvd_iff_dvd_left⟩

include E in
lemma fix_base (σ : Gal(Ω/E)) (a : A) : σ (algebraMap A Ω a) = algebraMap A Ω a := by
  rw [IsScalarTower.algebraMap_apply A E Ω, σ.commutes]

include E in
lemma Above.cancel (hv : Above V d) {b : A} (hb : ¬ d ∣ b)
    {x : Ω} (hx : IsIntegral A (algebraMap A Ω b * x)) (σ : Gal(Ω/E)) :
    σ x ∈ V := by
  have h := (V.valuation_le_one_iff _).mpr (hv.integral (conj_integral E σ _ hx))
  rw [map_mul, fix_base, map_mul, hv.nvan hb, one_mul] at h
  exact (V.valuation_le_one_iff _).mp h

lemma multiplier (S : Submonoid Ω) (hi : ∀ c ∈ S, IsIntegral A c) (x : Ω)
    (h : ∀ d : A, Prime d → ∃ V : ValuationSubring Ω, Above V d ∧
      ∃ c ∈ S, ∀ σ : Gal(Ω/E), σ (c*x) ∈ V) :
    ∃ c ∈ S, IsIntegral A (c*x) := by
  have aux (b : A) (hb : b ≠ 0) :
      ∃ c ∈ S, ∀ d : A, Prime d → d ∣ b →
        ∃ V : ValuationSubring Ω, Above V d ∧ ∀ σ : Gal(Ω/E), σ (c*x) ∈ V := by
    induction b using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => contradiction
    | h₂ x hx =>
      exact ⟨1, S.one_mem, fun d hd e ↦ (hd.not_unit (isUnit_of_dvd_unit e hx)).elim⟩
    | h₃ a p ha hp ih =>
      obtain ⟨c, hc, hca⟩ := ih ha
      obtain ⟨V, hv, t, ht, htV⟩ := h p hp
      refine ⟨c*t, S.mul_mem hc ht, fun d hd he ↦ ?_⟩
      rcases hd.dvd_or_dvd he with e | e
      · refine ⟨V, hv.assoc (hd.associated_of_dvd hp e).symm, fun σ ↦ ?_⟩
        rw [mul_assoc, map_mul]
        exact V.toSubring.mul_mem (hv.integral (conj_integral E σ _ (hi c hc))) (htV σ)
      · obtain ⟨W, hw, hcW⟩ := hca d hd e
        refine ⟨W, hw, fun σ ↦ ?_⟩
        rw [mul_comm c, mul_assoc, map_mul]
        exact W.toSubring.mul_mem (hw.integral (conj_integral E σ _ (hi t ht))) (hcW σ)
  obtain ⟨b, hb, he⟩ := clear (A := A) E x
  obtain ⟨c, hc, hcb⟩ := aux b hb
  refine ⟨c, hc, global E _ fun d hd ↦ ?_⟩
  by_cases e : d ∣ b
  · exact hcb d hd e
  obtain ⟨V, hv⟩ := above_exists (inj_base (Ω := Ω) E) hd
  refine ⟨V, hv, fun σ ↦ ?_⟩
  rw [map_mul]
  exact V.toSubring.mul_mem (hv.integral (conj_integral E σ _ (hi c hc))) (hv.cancel E e he σ)

lemma Above.conj (hv : Above V d) (σ : Gal(Ω/E)) :
    Above (V.comap σ.toRingEquiv.toRingHom) d := by
  constructor
  · intro a
    change σ (algebraMap A Ω a) ∈ V
    rw [fix_base]
    exact hv.mem _
  · intro a
    rw [← hv.van, ← ValuationSubring.mem_nonunits_iff,
      ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_nonunits_iff_or]
    change _ ∨ σ _ ∉ V ↔ _
    rw [map_inv₀, fix_base]

lemma comb (S : Submonoid Ω) (hi : ∀ c ∈ S, IsIntegral A c)
    (x : Ω) (hv : Above V d) (h : ∀ σ : Gal(Ω/E), ∃ c ∈ S, σ (c*x) ∈ V) :
    ∃ c ∈ S, ∀ σ : Gal(Ω/E), σ (c*x) ∈ V := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_univ (X := Gal(Ω/E))).elim_finite_subcover
    (fun c : S ↦ {σ | σ (c.val * x) ∈ V})
    (fun c ↦ by
      simpa only [Set.compl_setOf, not_not] using
        (Radicals.eval_closed (E := E) (c.val*x) (fun y ↦ y ∉ V)).isOpen_compl) (by
      intro σ _
      obtain ⟨c,hc,he⟩ := h σ
      exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩, he⟩)
  refine ⟨∏ c ∈ s, c.val, S.prod_mem (fun c _ ↦ c.2), fun σ ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ σ))
  rw [← s.mul_prod_erase _ hc, mul_comm c.val, mul_assoc, map_mul]
  exact V.toSubring.mul_mem
    (hv.integral (conj_integral E σ _ (hi _ (S.prod_mem fun c _ ↦ c.2)))) he

include E in
theorem detect (S : Submonoid Ω) (hi : ∀ c ∈ S, IsIntegral A c)
    (x : Ω) (hx : ∀ c ∈ S, ¬IsIntegral A (c*x)) :
    ∃ d : A, Prime d ∧ ∃ V : ValuationSubring Ω, Above V d ∧ x ∉ V ∧ ∀ c ∈ S, c⁻¹ ∈ V := by
  by_contra! bad
  refine (show ¬ ∃ c ∈ S, IsIntegral A (c*x) from fun ⟨c,hc,h⟩ ↦ hx c hc h)
    (multiplier E S hi x ?_)
  intro d hd
  obtain ⟨V,hv⟩ := above_exists (inj_base (Ω := Ω) E) hd
  refine ⟨V, hv, comb E S hi x hv fun σ ↦ ?_⟩
  let W := V.comap σ.toRingEquiv.toRingHom
  have hw : Above W d := hv.conj E σ
  by_cases e : x ∈ W
  · exact ⟨1, S.one_mem, by rw [one_mul]; exact e⟩
  obtain ⟨c,hc,hn⟩ := bad d hd W hw e
  have hc0 : c ≠ 0 := by rintro rfl; exact hn (by simp)
  have hx0 : x ≠ 0 := by rintro rfl; exact e W.zero_mem
  obtain ⟨D, hD⟩ := hw.order hd (inj_base E) (alg_base E)
  rw [hD _ (inv_ne_zero hc0), D.inv hc0, not_le, neg_neg_iff_pos] at hn
  obtain ⟨n,hn⟩ := D.pos_large hc0 hn hx0
  exact ⟨c^n, S.pow_mem hc _, (hD _ (mul_ne_zero (pow_ne_zero n hc0) hx0)).mpr
    (hn n le_rfl).le⟩

lemma Above.clear (hv : Above V d) (hd : Prime d) {x : Ω} (hx : ∀ σ : Gal(Ω/E), σ x ∈ V) :
    ∃ b : A, ¬ d ∣ b ∧ IsIntegral A (algebraMap A Ω b * x) := by
  obtain ⟨a, ha, hx'⟩ := Height.clear (A := A) E x
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor ha hd.irreducible
  rw [map_mul, mul_assoc] at hx'
  refine ⟨b, hb, global E _ fun p hp ↦ ?_⟩
  by_cases he : p ∣ d
  · refine ⟨V, hv.assoc (hp.associated_of_dvd hd he).symm, fun σ ↦ ?_⟩
    rw [map_mul, fix_base]
    exact V.toSubring.mul_mem (hv.mem b) (hx σ)
  obtain ⟨W, hw⟩ := above_exists (inj_base (Ω := Ω) E) hp
  exact ⟨W, hw, hw.cancel E (mt hp.dvd_of_dvd_pow he) hx'⟩

variable [Algebra ℚ A] [CharZero Ω]
open Radicals

include E in
lemma Above.shift (hv : Above V d) (hd : Prime d) (x : Ω) :
    ∃ n : ℕ, ∀ σ : Gal(Ω/E), σ x + (n : Ω) ∉ V.nonunits := by
  have hf (y : Ω) : {n : ℕ | y + (n : Ω) ∈ V.nonunits}.Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    have h : algebraMap A Ω ((a : A) - b) ∈ V.nonunits := by
      simpa using V.nonunits.sub_mem (show y + a ∈ V.nonunits from ha)
        (show y + b ∈ V.nonunits from hb)
    by_contra he
    have hunit : IsUnit ((a : A) - b) := by
      simpa using (isUnit_iff_ne_zero.mpr
        (show (a : ℚ) - b ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast he))).map (algebraMap ℚ A)
    exact hd.not_unit (isUnit_of_dvd_unit ((hv.van _).mp (V.mem_nonunits_iff.mp h)) hunit)
  obtain ⟨n, hn⟩ := ((Point.finite_values (⊥ : IntermediateField E Ω) x).biUnion
    (fun y _ ↦ hf y)).exists_notMem
  exact ⟨n, fun σ h ↦ hn (Set.mem_iUnion₂.mpr
    ⟨σ x, ⟨σ, by rw [IntermediateField.fixingSubgroup_bot]; trivial, rfl⟩, h⟩)⟩

include E in
lemma Above.denom (hv : Above V d) (hd : Prime d) {x : Ω} (hx : x ∈ V) :
    ∃ c : Ω, IsIntegral A c ∧ c ∉ V.nonunits ∧ IsIntegral A (c*x) := by
  obtain ⟨n, hn⟩ := hv.shift E hd x
  have ho : x + n ∉ V.nonunits := hn 1
  obtain ⟨hne, _⟩ := not_or.mp (mt V.mem_nonunits_iff_or.mpr ho)
  obtain ⟨b, hb, h⟩ := hv.clear E hd (x := (x+n)⁻¹) (fun σ ↦ by
    rw [map_inv₀, map_add, map_natCast]
    exact not_not.mp (fun he ↦ hn σ (V.mem_nonunits_iff_or.mpr (.inr he))))
  refine ⟨_, h, ?_, ?_⟩
  · rw [V.mem_nonunits_iff, map_mul, hv.nvan hb, one_mul, ← V.mem_nonunits_iff,
      V.inv_mem_nonunits_iff]
    exact not_or.mpr ⟨hne, not_not.mpr (V.toSubring.add_mem hx (by simpa using hv.mem (n : A)))⟩
  · have he : algebraMap A Ω b * (x+n)⁻¹ * x =
        algebraMap A Ω b - algebraMap A Ω b * (x+n)⁻¹ * n := by
      rw [eq_sub_iff_add_eq, ← mul_add, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [he]
    exact isIntegral_algebraMap.sub (h.mul (isIntegral_natCast _))

end OMA.MO390918.Height

namespace OMA.MO390918.Height

open Radicals IsLocalRing
variable {A Ω : Type u} [CommRing A] [Field Ω] [Algebra A Ω]

section
variable (Q : Ideal (integralClosure A Ω)) [Q.IsPrime]

abbrev loc := (LocalSubring.ofPrime (integralClosure A Ω).toSubring Q).toSubring

instance locAlg : Algebra (integralClosure A Ω) (loc Q) :=
  LocalSubring.instAlgebraSubtypeMemSubringToSubringOfPrime (integralClosure A Ω).toSubring Q

instance locPrime : IsLocalization.AtPrime (loc Q) Q :=
  LocalSubring.instAtPrimeSubtypeMemSubringToSubringOfPrime (integralClosure A Ω).toSubring Q

lemma incl : (integralClosure A Ω).toSubring ≤ loc Q := LocalSubring.le_ofPrime _ _

def goods : Submonoid Ω := Q.primeCompl.map (integralClosure A Ω).val.toMonoidHom

lemma goods_mem (c : Ω) : c ∈ goods Q ↔ ∃ a : integralClosure A Ω, a ∉ Q ∧ (a:Ω) = c :=
  Iff.rfl

lemma goods_int (c : Ω) (hc : c ∈ goods Q) : IsIntegral A c := by
  obtain ⟨a,_,rfl⟩ := (goods_mem Q _).mp hc
  exact a.2

lemma inv_good {a : integralClosure A Ω} (ha : a ∉ Q) : (a:Ω)⁻¹ ∈ loc Q := by
  have hu := IsLocalization.map_units (loc Q) (M := Q.primeCompl) ⟨a,ha⟩
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
  have he : (a:Ω) * (b:Ω) = 1 := congrArg Subtype.val hb
  rw [inv_eq_of_mul_eq_one_right he]
  exact b.2

lemma not_prime {a : integralClosure A Ω} (ha : (a:Ω) ≠ 0) (hi : (a:Ω)⁻¹ ∈ loc Q) :
    a ∉ Q := by
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (loc Q) Q]
  exact fun he ↦ he (isUnit_iff_exists_inv.mpr ⟨⟨_,hi⟩, Subtype.ext (mul_inv_cancel₀ ha)⟩)

lemma loc_mem (x : Ω) :
    x ∈ loc Q ↔ ∃ c ∈ goods Q, IsIntegral A (c*x) := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj Q.primeCompl (⟨x,hx⟩ : loc Q)
    have he : x * (b.val:Ω) = a := congrArg Subtype.val h
    exact ⟨_, (goods_mem Q _).mpr ⟨b.val,b.2,rfl⟩, by rw [mul_comm,he]; exact a.2⟩
  · rintro ⟨c, hc, hx⟩
    obtain ⟨a,ha,rfl⟩ := (goods_mem Q _).mp hc
    have hn : (a:Ω) ≠ 0 := fun e ↦ ha ((show a = 0 from Subtype.ext e).symm ▸ Q.zero_mem)
    simpa [← mul_assoc, inv_mul_cancel₀ hn] using
      (loc Q).mul_mem (inv_good Q ha) (incl Q hx)

lemma loc_anti {P : Ideal (integralClosure A Ω)} [P.IsPrime] (hp : P ≤ Q) :
    loc Q ≤ loc P := by
  intro x hx
  obtain ⟨c,hc,h⟩ := (loc_mem Q _).mp hx
  obtain ⟨a,ha,rfl⟩ := (goods_mem Q _).mp hc
  exact (loc_mem P _).mpr ⟨_, (goods_mem P _).mpr ⟨a, mt (@hp a) ha,rfl⟩, h⟩

variable [Algebra ℚ A] [CharZero Ω]

lemma good_iff (x : Ω) : (Point.closedPoint Q).Good x ↔ x ∈ goods Q := by
  constructor
  · rintro ⟨h,hn⟩
    exact (goods_mem Q _).mpr ⟨⟨x,h⟩, mt (Point.closed_mem Q _).mpr hn,rfl⟩
  · intro h
    obtain ⟨a,ha,rfl⟩ := (goods_mem Q _).mp h
    exact ⟨a.2, (Point.closed_mem Q _).not.mpr ha⟩

lemma unit {x : Ω} (hn : x ≠ 0) (hx : x ∈ loc Q) (hi : x⁻¹ ∈ loc Q) :
    (Point.closedPoint Q).UnitAt x := by
  obtain ⟨c,hc,h⟩ := (loc_mem Q _).mp hx
  refine ⟨c, (good_iff Q _).mpr hc, ?_⟩
  obtain ⟨a,ha,rfl⟩ := (goods_mem Q _).mp hc
  have hn' : (a:Ω) ≠ 0 := fun e ↦ ha ((show a = 0 from Subtype.ext e).symm ▸ Q.zero_mem)
  refine (good_iff Q _).mpr ((goods_mem Q _).mpr ⟨⟨_,h⟩, not_prime Q (mul_ne_zero hn' hn) ?_,rfl⟩)
  change ((a:Ω) * x)⁻¹ ∈ loc Q
  rw [mul_inv]
  exact (loc Q).mul_mem (inv_good Q ha) hi

end

variable {V : ValuationSubring Ω} {d : A}

def Above.center (h : Above V d) : Ideal (integralClosure A Ω) :=
  (maximalIdeal V).comap ((integralClosure A Ω).val.toRingHom.codRestrict
    V.toSubring (fun x ↦ h.integral x.2))

instance (h : Above V d) : h.center.IsPrime :=
  Ideal.comap_isPrime _ _

lemma Above.center_mem (h : Above V d) (x : integralClosure A Ω) :
    x ∈ h.center ↔ (x:Ω) ∈ V.nonunits :=
  (V.coe_mem_nonunits_iff (a := ⟨x,h.integral x.2⟩)).symm

lemma Above.center_le (h : Above V d) (Q : Ideal (integralClosure A Ω)) [Q.IsPrime]
    (hl : loc Q ≤ V.toSubring) : h.center ≤ Q := by
  intro x hx
  by_contra e
  rcases V.mem_nonunits_iff_or.mp ((h.center_mem _).mp hx) with he | he
  · exact e ((show x = 0 from Subtype.ext he).symm ▸ Q.zero_mem)
  · exact he (hl (inv_good Q e))

lemma Above.le (h : Above V d) : loc h.center ≤ V.toSubring := by
  intro x hx
  obtain ⟨c,hc,hx⟩ := (loc_mem h.center x).mp hx
  obtain ⟨a,ha,rfl⟩ := (goods_mem _ _).mp hc
  rw [h.center_mem, V.mem_nonunits_iff_or, not_or, not_not] at ha
  simpa [← mul_assoc, inv_mul_cancel₀ ha.1] using V.toSubring.mul_mem ha.2 (h.integral hx)

variable (E : Type u) [IsDomain A] [UniqueFactorizationMonoid A] [Field E]
  [Algebra A E] [IsFractionRing A E] [Algebra E Ω] [IsScalarTower A E Ω] [IsGalois E Ω]

include E in
lemma pole (Q : Ideal (integralClosure A Ω)) [Q.IsPrime] (x : Ω) (hx : x ∉ loc Q) :
    ∃ d : A, Prime d ∧ ∃ V : ValuationSubring Ω, Above V d ∧ loc Q ≤ V.toSubring ∧ x ∉ V := by
  obtain ⟨d, hd, V, hv, hn, hi⟩ := detect E (goods Q) (goods_int Q) x
    (fun c hc he ↦ hx ((loc_mem Q x).mpr ⟨c,hc,he⟩))
  refine ⟨d, hd, V, hv, fun y hy ↦ ?_, hn⟩
  obtain ⟨c,hc,he⟩ := (loc_mem Q _).mp hy
  have hne : c ≠ 0 := by
    obtain ⟨a,ha,rfl⟩ := (goods_mem _ _).mp hc
    exact fun e ↦ ha ((show a = 0 from Subtype.ext e).symm ▸ Q.zero_mem)
  simpa [← mul_assoc, inv_mul_cancel₀ hne] using V.toSubring.mul_mem (hi c hc) (hv.integral he)

include E in
lemma normal (Q : Ideal (integralClosure A Ω)) [Q.IsPrime] (x : Ω)
    (h : IsIntegral (loc Q) x) : x ∈ loc Q := by
  by_contra he
  obtain ⟨_,_,V,_,hv,hn⟩ := pole E Q x he
  exact hn (SolymosiDeZeeuw.FinitePoles.mem_of_integral V (fun a ↦ hv a.2) h)

include E in
lemma fiber (Q : Ideal (integralClosure A Ω)) [Q.IsPrime] (hd : Prime d)
    (hq : algebraMap A _ d ∈ Q) :
    ∃ V : ValuationSubring Ω, Above V d ∧ loc Q ≤ V.toSubring := by
  have hn : algebraMap A Ω d ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap A Ω), (inj_base E).eq_iff]
    exact hd.ne_zero
  obtain ⟨p,hp,V,hv,hq',he⟩ := pole E Q (algebraMap A Ω d)⁻¹
    (fun h ↦ not_prime Q (a := algebraMap A _ d) hn h hq)
  have h := (hv.van _).mp (V.mem_nonunits_iff.mp (V.mem_nonunits_iff_or.mpr (.inr he)))
  exact ⟨V, hv.assoc (hp.associated_of_dvd hd h), hq'⟩

variable [Algebra ℚ A] [CharZero Ω]
include E in
lemma Above.loc_eq (hv : Above V d) (hd : Prime d) : loc hv.center = V.toSubring := by
  refine le_antisymm hv.le fun x hx ↦ ?_
  obtain ⟨c,hc,hn,h⟩ := hv.denom E hd hx
  exact (loc_mem hv.center x).mpr
    ⟨c,(goods_mem _ _).mpr ⟨⟨_,hc⟩,(hv.center_mem _).not.mpr hn,rfl⟩,h⟩

end OMA.MO390918.Height

namespace OMA.MO390918.Height

open Radicals Polynomial
variable {A Ω : Type u} [CommRing A] [IsDomain A] [Field Ω]
  {E : Type u} [Field E] [Algebra E Ω]

lemma fraction [Algebra A E] [Algebra A Ω] [IsScalarTower A E Ω]
    (hi : Function.Injective (algebraMap A Ω))
    (h : ∀ L : Subfield Ω, (∀ a : A, algebraMap A Ω a ∈ L) → ∀ b : E, algebraMap E Ω b ∈ L) :
    IsFractionRing A E := by
  let g : FractionRing A →+* Ω := IsFractionRing.lift hi
  have hga (x : A) : g (algebraMap A _ x) = algebraMap A Ω x :=
    IsFractionRing.lift_algebraMap hi _
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    rw [IsScalarTower.algebraMap_eq A E Ω] at hi
    exact Function.Injective.of_comp hi)
  refine IsFractionRing.of_field _ _ (fun z ↦ ?_)
  obtain ⟨x,hx⟩ := h g.fieldRange (fun a ↦ ⟨_, hga a⟩) z
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  refine ⟨a,b,(algebraMap E Ω).injective ?_⟩
  rw [map_div₀, ← IsScalarTower.algebraMap_apply A E Ω,
    ← IsScalarTower.algebraMap_apply A E Ω, ← hx, map_div₀, hga, hga]

variable {L : Type u} [Field L] [IsAlgClosed L]
  {V : ValuationSubring Ω}

lemma simple_at {I : Ideal L[X]} [I.IsPrime] {f : L[X]}
    (hf : f ∈ I) (hd : derivative f ∉ I) :
    ∃ c : L, (∀ a : L[X], a ∈ I ↔ a.eval c = 0) ∧
      ∃ u : L[X], u.eval c ≠ 0 ∧ f = (X - C c) * u := by
  have hn : I ≠ ⊥ := by
    rintro rfl
    simp only [Ideal.mem_bot] at hf
    simp [hf] at hd
  have hp := Submodule.IsPrincipal.prime_generator_of_isPrime I hn
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root _ (mt isUnit_iff_degree_eq_zero.mpr hp.not_unit)
  have e := (prime_X_sub_C c).associated_of_dvd hp (dvd_iff_isRoot.mpr hc)
  have he (a : L[X]) : a ∈ I ↔ a.eval c = 0 := by
    rw [Submodule.IsPrincipal.mem_iff_generator_dvd, ← e.dvd_iff_dvd_left,
      dvd_iff_isRoot, IsRoot.def]
  obtain ⟨u,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot f c from (he f).mp hf)
  refine ⟨c, he, u, fun hu ↦ hd ((he _).mpr ?_), rfl⟩
  simp [derivative_mul,hu]

lemma pol_mem {K : Type u} [Field K] [Algebra K Ω] (R : Subring Ω)
    (hc : ∀ a : K, algebraMap K Ω a ∈ R) (t : Ω) (ht : t ∈ R)
    (f : K[X]) : aeval t f ∈ R := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc _
  | add f g hf hg => rw [map_add]; exact R.add_mem hf hg
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact R.mul_mem (hc _) (R.pow_mem ht _)

variable [Algebra A E] [IsFractionRing A E] [Algebra A Ω] [IsScalarTower A E Ω]
  [Algebra ℚ A] [IsGalois E Ω] [CharZero Ω] {d : A}

lemma Above.restrict (hv : Above V d) (Q : Ideal (integralClosure A Ω)) [Q.IsPrime]
    (hl : loc Q ≤ V.toSubring) :
    (Point.closedPoint hv.center).inertia E ≤ (Point.closedPoint Q).inertia E := by
  refine Point.restrict_inertia _ _ (fun _ h ↦ h) (fun σ x hx ↦ conj_integral E σ x hx) ?_
  intro x hx he
  exact (Point.closed_mem Q ⟨x,hx⟩).mpr (hv.center_le Q hl
    ((Point.closed_mem _ ⟨x,hx⟩).mp he))

variable [CharZero L]

set_option maxHeartbeats 700000 in
lemma Above.moving (hv : Above V d) (F : IntermediateField E Ω)
    [Algebra L[X] Ω] [Algebra L[X] F] [IsScalarTower L[X] F Ω] [IsFractionRing L[X] F]
    (φ : A →+* L[X]) (he : ∀ a : A, algebraMap L[X] Ω (φ a) = algebraMap A Ω a)
    (hm : ∀ f : L[X], algebraMap L[X] Ω f ∈ V)
    (hd : algebraMap L[X] Ω (derivative (φ d)) ∉ V.nonunits)
    {p : ℕ} (hp : 1 < p) {r : Ω} (hr : r ^ p = algebraMap A Ω d) :
    ∃ σ ∈ (Point.closedPoint hv.center).inertia E ⊓ F.fixingSubgroup, σ r ≠ r := by
  let T := integralClosure L[X] Ω
  let D := (IsLocalRing.maximalIdeal V).comap
    (T.val.toRingHom.codRestrict V.toSubring (fun x ↦
      SolymosiDeZeeuw.FinitePoles.mem_of_integral V hm x.2))
  have : D.IsPrime := Ideal.comap_isPrime _ _
  have hD (x : T) : x ∈ D ↔ (x:Ω) ∈ V.nonunits :=
    (V.coe_mem_nonunits_iff (a := ⟨x,
      SolymosiDeZeeuw.FinitePoles.mem_of_integral V hm x.2⟩)).symm
  let I := D.comap (algebraMap L[X] T)
  have : I.IsPrime := Ideal.comap_isPrime _ _
  have hI (f : L[X]) : f ∈ I ↔ algebraMap L[X] Ω f ∈ V.nonunits :=
    hD (algebraMap _ _ f)
  have h : φ d ∈ I := by
    rw [hI, he, V.mem_nonunits_iff, hv.van]
  obtain ⟨c, hc, u, hu, heq⟩ := simple_at h ((hI _).not.mpr hd)
  obtain ⟨σ,hs,hr'⟩ := Point.simple_moves F D c hc u hu hp (r := r)
    (by rw [← heq, he, hr])
  have hincl : (Point.closedPoint hv.center).B ≤ (Point.closedPoint D).B := by
    intro x hx
    exact IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (RingHom.ext he) (show IsIntegral A x from hx)
  refine ⟨σ, ⟨?_,hs.2⟩, hr'⟩
  refine Point.restrict_inertia _ _ hincl (fun τ x hx ↦ conj_integral E τ x hx) ?_ hs.1
  intro x hx hx'
  exact (Point.closed_mem _ ⟨x,hx⟩).mpr ((hv.center_mem _).mpr
    ((hD _).mp ((Point.closed_mem D ⟨x,hincl hx⟩).mp hx')))

set_option maxHeartbeats 900000 in
lemma Above.over_variable (hv : Above V d) (K : Subfield Ω) [IsAlgClosed K]
    (t : Ω) (ht : Transcendental K t) (hte : t ∈ (⊥ : IntermediateField E Ω))
    (hk : K.toSubring ≤ V.toSubring) (htv : t ∈ V)
    (φ : A →+* Polynomial K) (he : ∀ a : A, aeval t (φ a) = algebraMap A Ω a)
    (hd : aeval t (derivative (φ d)) ∉ V.nonunits)
    {p : ℕ} (hp : 1 < p) {r : Ω} (hr : r ^ p = algebraMap A Ω d) :
    ∃ σ ∈ (Point.closedPoint hv.center).inertia E ⊓
      (IntermediateField.adjoin E (K : Set Ω)).fixingSubgroup, σ r ≠ r := by
  let F := IntermediateField.adjoin E (K : Set Ω)
  have hf : ∀ a : Polynomial K, aeval t a ∈ F :=
    pol_mem F.toSubalgebra.toSubring
      (fun a : K ↦ IntermediateField.subset_adjoin E _ a.2) t (bot_le (a := F) hte)
  letI : Algebra (Polynomial K) Ω := (aeval t (R := K)).toRingHom.toAlgebra
  letI : Algebra (Polynomial K) F :=
    ((aeval t (R := K)).toRingHom.codRestrict F hf).toAlgebra
  have : IsScalarTower (Polynomial K) F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing (Polynomial K) F := by
    refine fraction (Ω := Ω) (transcendental_iff_injective.mp ht) (fun M hm z ↦ ?_)
    apply IntermediateField.adjoin_le_subfield E (K : Set Ω) (K := M) _ _ z.2
    · rintro _ ⟨a,rfl⟩
      obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective A a
      rw [map_div₀, ← IsScalarTower.algebraMap_apply A E Ω,
        ← IsScalarTower.algebraMap_apply A E Ω, ← he, ← he c]
      exact M.div_mem (hm _) (hm _)
    · intro x hx
      have hx' : aeval t (C (⟨x,hx⟩ : K)) ∈ M := hm _
      rw [aeval_C] at hx'
      exact hx'
  exact hv.moving F φ he (pol_mem V.toSubring (fun x : K ↦ hk x.2) t htv) hd hp hr

end OMA.MO390918.Height

namespace OMA.MO390918.Coordinate

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-389220.lean#L33-L47 (via LTS Wiki)
-- Credit: @julianibarz

open Filter Topology Set UniformSpace Polynomial

namespace Mo389220

theorem polynomial_countable {K : Type*} [Semiring K] [Countable K] : Countable K[X] := by
  let f (p : K[X]) : ℕ →₀ K := ⟨p.support, p.coeff, fun _ => mem_support_iff⟩
  apply Function.Injective.countable (f := f)
  intro p q h
  ext n
  exact congrArg (fun g : ℕ →₀ K => g n) h

theorem algebraic_countable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Countable K] [Algebra.IsAlgebraic K L] : Countable L := by
  classical
  let := polynomial_countable (K := K)
  let Z := fun p : {p : K[X] // p ≠ 0} => (↑((p.1.map (algebraMap K L)).roots.toFinset) : Set L)
  have hZ : (⋃ p, Z p) = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion]
    obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
    refine ⟨⟨p, hp⟩, ?_⟩
    change x ∈ ((p.map (algebraMap K L)).roots.toFinset : Set L)
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (f := algebraMap K L) hp)]
    simpa only [IsRoot, aeval_def, eval₂_eq_eval_map] using hx
  have h : (univ : Set L).Countable := hZ ▸ countable_iUnion fun p => (Finset.finite_toSet _).countable
  exact countable_univ_iff.mp h

end Mo389220
end

open AlgebraicIndependent
variable {k Ω ι : Type u} [Field k] [Field Ω] [Algebra k Ω] {v : ι → Ω}
  {s r : Set Ω} {x : Ω}

def hull (k : Type u) [Field k] [Algebra k Ω] (s : Set Ω) : Subfield Ω :=
  (algebraicClosure (IntermediateField.adjoin k s) Ω).toSubfield

variable (k) in
lemma mem_hull : x ∈ hull k s ↔ IsAlgebraic (Algebra.adjoin k s) x := by
  change x ∈ algebraicClosure (IntermediateField.adjoin k s) Ω ↔ _
  rw [mem_algebraicClosure_iff, IntermediateField.isAlgebraic_adjoin_iff]

variable (k) in
lemma coe_hull (s : Set Ω) : (hull k s : Set Ω) = (matroid k Ω).closure s := by
  ext x
  rw [matroid_closure_eq]
  exact (mem_hull k).trans (Subalgebra.mem_algebraicClosure _ _).symm

lemma subset_hull (k : Type u) [Field k] [Algebra k Ω] (s : Set Ω) :
    s ⊆ hull k s := by
  rw [coe_hull]
  exact Matroid.subset_closure _ _

lemma coeff (s : Set Ω) (a : k) : algebraMap k Ω a ∈ hull k s :=
  (algebraicClosure (IntermediateField.adjoin k s) Ω).algebraMap_mem
    (algebraMap _ _ a)

lemma hull_le (k : Type u) [Field k] [Algebra k Ω] (h : s ⊆ hull k r) :
    hull k s ≤ hull k r := by
  rw [coe_hull] at h
  have he := (matroid k Ω).closure_subset_closure h
  rw [Matroid.closure_closure, ← coe_hull, ← coe_hull] at he
  exact he

lemma mono (k : Type u) [Field k] [Algebra k Ω] (h : s ⊆ r) : hull k s ≤ hull k r :=
  hull_le k (h.trans (subset_hull k r))

instance (k : Type u) [Field k] [Algebra k Ω] [IsAlgClosed Ω] (s : Set Ω) :
    IsAlgClosed (hull k s) := by
  change IsAlgClosed (algebraicClosure (IntermediateField.adjoin k s) Ω)
  exact IsAlgClosure.isAlgClosed (IntermediateField.adjoin k s)

lemma power (k : Type u) [Field k] [Algebra k Ω] {n : ℕ} (hn : 0 < n)
    (h : x^n ∈ hull k s) : x ∈ hull k s := by
  apply mem_algebraicClosure_iff.mpr
  exact (IsIntegral.of_pow hn (mem_algebraicClosure_iff.mp h).isIntegral).isAlgebraic

lemma tr (hv : AlgebraicIndependent k v) {s : Set ι} {i : ι} (hi : i ∉ s) :
    Transcendental (hull k (v '' s)) (v i) := by
  intro ha
  apply hv.transcendental_adjoin hi
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  change IsAlgebraic (algebraicClosure (IntermediateField.adjoin k (v '' s)) Ω) (v i) at ha
  exact ha.restrictScalars _

lemma miss (hv : AlgebraicIndependent k v) {s : Set ι} {i : ι} (hi : i ∉ s) :
    v i ∉ hull k (v '' s) :=
  fun h ↦ hv.transcendental_adjoin hi ((mem_hull k).mp h)

lemma small [Countable k] (hs : s.Countable) : Countable (hull k s) := by
  have : Countable s := Set.countable_coe_iff.mpr hs
  have : Countable (IntermediateField.adjoin k s) :=
    Cardinal.mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le k s).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  change Countable (algebraicClosure (IntermediateField.adjoin k s) Ω)
  exact Mo389220.algebraic_countable (K := IntermediateField.adjoin k s)

lemma finite_support (hv : AlgebraicIndependent k v) (hx : x ∈ hull k (Set.range v)) :
    ∃ s : Set ι, s.Finite ∧ x ∈ hull k (v '' s) := by
  rw [← SetLike.mem_coe, coe_hull] at hx
  obtain ⟨t, ht, hf, _, he⟩ := Matroid.exists_mem_finite_closure_of_mem_closure hx
  refine ⟨v ⁻¹' t, hf.preimage hv.injective.injOn, ?_⟩
  rw [Set.image_preimage_eq_of_subset ht, ← SetLike.mem_coe, coe_hull]
  exact he

lemma omit_many (hv : AlgebraicIndependent k v) {s : Set ι}
    (hx : x ∈ hull k (Set.range v))
    (h : ∀ i ∉ s, x ∈ hull k (v '' {i}ᶜ)) : x ∈ hull k (v '' s) := by
  let F (i : Option (↥sᶜ)) : Set Ω := i.elim (Set.range v) (fun i ↦ v '' {i.val}ᶜ)
  have hsub (i) : F i ⊆ Set.range v := by
    cases i
    · exact Set.Subset.rfl
    · exact Set.image_subset_range ..
  have hi : (matroid k Ω).Indep (Set.range v) :=
    matroid_indep_iff.mpr hv.to_subtype_range
  have he : x ∈ (matroid k Ω).closure (⋂ i, F i) := by
    rw [hi.closure_iInter_eq_biInter_closure_of_forall_subset hsub, Set.mem_iInter]
    intro i
    rw [← coe_hull]
    cases i with
    | none => exact hx
    | some i => exact h i i.2
  rw [← coe_hull] at he
  refine mono k ?_ he
  intro y hy
  obtain ⟨i,rfl⟩ := (show y ∈ Set.range v from Set.mem_iInter.mp hy none)
  refine ⟨i, ?_, rfl⟩
  by_contra hn
  obtain ⟨j,hj,e⟩ := (show v i ∈ v '' {i}ᶜ from Set.mem_iInter.mp hy (some ⟨i,hn⟩))
  exact hj (hv.injective e)

open MvPolynomial

lemma limited {s : Set ι} (hx : x ∈ Algebra.adjoin k (v '' s)) :
    ∃ f : MvPolynomial ι k, aeval v f = x ∧ (f.vars : Set ι) ⊆ s := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨X i, aeval_X _ _, by simpa using hi⟩
  | algebraMap c => exact ⟨C c, aeval_C _ _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,rfl,hp⟩ := hx
    obtain ⟨q,rfl,hq⟩ := hy
    exact ⟨p+q, map_add _ _ _, fun _ h ↦
      (Finset.mem_union.mp (vars_add_subset _ _ h)).elim (@hp _) (@hq _)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p,rfl,hp⟩ := hx
    obtain ⟨q,rfl,hq⟩ := hy
    exact ⟨p*q, map_mul _ _ _, fun _ h ↦
      (Finset.mem_union.mp (vars_mul _ _ h)).elim (@hp _) (@hq _)⟩

lemma hull_in (v : ι → Ω) (s : Set ι) (R : Subring Ω)
    (hn : ∀ y : Ω, IsIntegral R y → y ∈ R)
    (h : ∀ f : MvPolynomial ι k, (f.vars : Set ι) ⊆ s → aeval v f ∈ R ∧ (aeval v f)⁻¹ ∈ R) :
    (hull k (v '' s)).toSubring ≤ R := by
  let B := IntermediateField.adjoin k (v '' s)
  have hb (a : B) : (a : Ω) ∈ R := by
    obtain ⟨p,hp,q,hq,e⟩ := IntermediateField.mem_adjoin_iff_div.mp a.2
    obtain ⟨f,rfl,hf⟩ := limited hp
    obtain ⟨g,rfl,hg⟩ := limited hq
    rw [e,div_eq_mul_inv]
    exact R.mul_mem (h f hf).1 (h g hg).2
  intro x hx
  apply hn
  exact IsIntegral.map_of_comp_eq ((algebraMap B Ω).codRestrict R hb)
    (RingHom.id Ω) rfl (mem_algebraicClosure_iff.mp hx).isIntegral

lemma preserve (v : ι → Ω) (s : Set ι) (σ : Ω →+* Ω)
    (h : ∀ f : MvPolynomial ι k, σ (aeval v f) = aeval v f)
    (hx : x ∈ hull k (v '' s)) : σ x ∈ hull k (v '' s) := by
  let B := IntermediateField.adjoin k (v '' s)
  apply mem_algebraicClosure_iff.mpr
  have he : (algebraMap B Ω).comp (RingHom.id B) = σ.comp (algebraMap B Ω) := by
    ext a
    change (a : Ω) = σ a
    obtain ⟨p,hp,q,hq,e⟩ := IntermediateField.mem_adjoin_iff_div.mp a.2
    obtain ⟨f,rfl,_⟩ := limited hp
    obtain ⟨g,rfl,_⟩ := limited hq
    rw [e, map_div₀, h, h]
  exact (IsIntegral.map_of_comp_eq _ _ he (mem_algebraicClosure_iff.mp hx).isIntegral).isAlgebraic

lemma dvd_vars {d f : MvPolynomial ι k} {i : ι} (hd : d ∣ f) (hf : f ≠ 0)
    (hi : i ∈ d.vars) : i ∈ f.vars := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp hf
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq h h']
  exact Nat.ne_of_gt (Nat.add_pos_left
    (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)) _)

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open MvPolynomial Height Radicals

variable {k E Ω ι : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω]
  [Algebra E Ω] {v : ι → Ω}

abbrev other (k : Type u) [Field k] [Algebra k Ω] (v : ι → Ω) (i : ι) :=
  hull k (v '' {i}ᶜ)

lemma slice (k : Type u) [Field k] [Algebra k Ω] (v : ι → Ω) (i : ι) :
    ∃ φ : MvPolynomial ι k →+* Polynomial (other k v i),
      (∀ f, Polynomial.aeval (v i) (φ f) = aeval v f) ∧
      ∀ f, Polynomial.derivative (φ f) = φ (pderiv i f) := by
  classical
  let K := other k v i
  let f : k →+* K := (algebraMap k Ω).codRestrict K (fun a ↦ coeff _ a)
  let w (j : ι) : Polynomial K :=
    if h : j = i then Polynomial.X else
      Polynomial.C (⟨v j, subset_hull k _ ⟨j,h,rfl⟩⟩ : K)
  let φ := eval₂Hom (Polynomial.C.comp f) w
  refine ⟨φ, ?_, ?_⟩
  · suffices (Polynomial.aeval (v i) (R := K)).toRingHom.comp φ = (aeval v (R := k)).toRingHom
      from fun g ↦ DFunLike.congr_fun this g
    apply ringHom_ext
    · intro a
      change Polynomial.aeval _ (φ (C a)) = aeval v (C a)
      rw [aeval_C, show φ (C a) = Polynomial.C (f a) from eval₂Hom_C .., Polynomial.aeval_C]
      rfl
    · intro j
      change Polynomial.aeval _ (φ (X j)) = aeval v (X j)
      rw [aeval_X, show φ (X j) = w j from eval₂Hom_X' ..]
      by_cases h : j = i
      · rw [show w j = Polynomial.X from dif_pos h, Polynomial.aeval_X, h]
      · rw [show w j = _ from dif_neg h, Polynomial.aeval_C]
        rfl
  · intro g
    induction g using MvPolynomial.induction_on with
    | C a => rw [pderiv_C, map_zero, show φ (C a) = Polynomial.C (f a) from eval₂Hom_C ..,
        Polynomial.derivative_C]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, Polynomial.derivative_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
      rw [show φ (X j) = w j from eval₂Hom_X' ..]
      by_cases h : j = i
      · subst j
        simp [w]
      · simp [w,h,pderiv_X_of_ne h]

variable [Algebra (MvPolynomial ι k) E] [IsFractionRing (MvPolynomial ι k) E]
  [Algebra (MvPolynomial ι k) Ω] [IsScalarTower (MvPolynomial ι k) E Ω]
  [IsGalois E Ω] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
  (e : ∀ f : MvPolynomial ι k, algebraMap _ Ω f = aeval v f)
  {V : ValuationSubring Ω} {d : MvPolynomial ι k}

include e in
lemma away_other (hv : Above V d) {i : ι} (hi : i ∈ d.vars) :
    (other k v i).toSubring ≤ V.toSubring := by
  apply hull_in
  · intro x hx
    exact Height.SolymosiDeZeeuw.FinitePoles.mem_of_integral V (fun a ↦ a.2) hx
  intro f hf
  rw [← e]
  refine ⟨hv.mem _, ?_⟩
  by_cases h : f = 0
  · simp [h]
  by_contra he
  exact hf (dvd_vars ((hv.van _).mp (V.mem_nonunits_iff.mp
    (V.mem_nonunits_iff_or.mpr (.inr he)))) h hi) rfl

include e in
lemma base (E : Type u) [Field E] [Algebra E Ω] [Algebra (MvPolynomial ι k) E]
    [IsScalarTower (MvPolynomial ι k) E Ω] (f : MvPolynomial ι k) :
    aeval v f ∈ (⊥ : IntermediateField E Ω) := by
  rw [← e, IsScalarTower.algebraMap_apply _ E Ω]
  exact IntermediateField.algebraMap_mem _ _

include e in
lemma moving (hv : Above V d) (hind : AlgebraicIndependent k v) {i : ι} (hi : i ∈ d.vars)
    {p : ℕ} (hp : 1 < p) {r : Ω} (hr : r ^ p = aeval v d) :
    ∃ σ ∈ (Radicals.Point.closedPoint hv.center).inertia E ⊓
      (IntermediateField.adjoin E (other k v i : Set Ω)).fixingSubgroup, σ r ≠ r := by
  have t : v i = algebraMap (MvPolynomial ι k) Ω (X i) := by rw [e, aeval_X]
  have ht : v i ∈ (⊥ : IntermediateField E Ω) := by
    rw [t, IsScalarTower.algebraMap_apply _ E Ω]
    exact IntermediateField.algebraMap_mem _ _
  obtain ⟨φ,hφ,hφ'⟩ := slice k v i
  refine hv.over_variable (other k v i) (v i) (tr hind (by simp)) ht (away_other e hv hi)
    (t.symm ▸ hv.mem _) φ (fun a ↦ (hφ a).trans (e a).symm) ?_ hp (hr.trans (e d).symm)
  rw [hφ', hφ, ← e, V.mem_nonunits_iff, hv.van]
  exact fun h ↦ (PencilCurve.totalDegree_pderiv_lt hi).not_ge
    (totalDegree_le_of_dvd_of_isDomain h (PencilCurve.pderiv_ne_zero_of_mem_vars hi))

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open OMA.MO390918.Height IsLocalRing
variable {A E Ω : Type u} [CommRing A] [IsDomain A] [Field E] [Field Ω]
  [Algebra A Ω] [Algebra E Ω] [Algebra A E] [IsFractionRing A E]
  [IsScalarTower A E Ω] [IsGalois E Ω]

def conj (σ : Gal(Ω/E)) : integralClosure A Ω →+* integralClosure A Ω :=
  (σ.toRingEquiv.toRingHom.comp (integralClosure A Ω).val.toRingHom).codRestrict
    _ (fun x ↦ conj_integral E σ x x.2)

def pull (Q : Ideal (integralClosure A Ω)) (σ : Gal(Ω/E)) :=
  Q.comap (conj σ)

instance (Q : Ideal (integralClosure A Ω)) [Q.IsPrime] (σ : Gal(Ω/E)) :
    (pull Q σ).IsPrime := Ideal.comap_isPrime _ _

instance [UniqueFactorizationMonoid A] (Q : Ideal (integralClosure A Ω)) {p : Ideal A} [h : Q.LiesOver p]
    (σ : Gal(Ω/E)) : (pull Q σ).LiesOver p := by
  constructor
  ext a
  rw [Ideal.mem_of_liesOver Q p]
  change _ ↔ conj σ (algebraMap _ _ a) ∈ Q
  rw [show conj (A := A) σ (algebraMap _ _ a) = algebraMap _ _ a from Subtype.ext (fix_base E σ a)]

lemma pull_loc (Q : Ideal (integralClosure A Ω)) [Q.IsPrime] (σ : Gal(Ω/E)) (x : Ω) :
    x ∈ loc (pull Q σ) ↔ σ x ∈ loc Q := by
  rw [loc_mem, loc_mem]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨c,hc,rfl⟩ := (goods_mem _ _).mp ha
    refine ⟨σ c, (goods_mem _ _).mpr ⟨conj σ c,hc,rfl⟩, ?_⟩
    rw [← map_mul]
    exact conj_integral E σ _ h
  · rintro ⟨a,ha,h⟩
    obtain ⟨c,hc,rfl⟩ := (goods_mem _ _).mp ha
    have he : conj σ (conj σ.symm c) = c := Subtype.ext (σ.apply_symm_apply _)
    refine ⟨σ.symm c, (goods_mem _ _).mpr ⟨conj σ.symm c,?_,rfl⟩, ?_⟩
    · change conj σ (conj σ.symm c) ∉ Q
      rwa [he]
    · simpa only [map_mul, σ.symm_apply_apply] using conj_integral E σ.symm _ h

variable (E) in
include E in
lemma faithful : FaithfulSMul A (integralClosure A Ω) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    intro a b e
    apply inj_base E (Ω := Ω)
    exact congrArg Subtype.val e)

section
open MvPolynomial
variable {ι k : Type u} [Field k]

def origin (ι k : Type u) [Field k] : Ideal (MvPolynomial ι k) :=
  RingHom.ker (constantCoeff (σ := ι) (R := k))

instance : (origin ι k).IsPrime := RingHom.ker_isPrime _

open Classical in
def cut (k : Type u) [Field k] (s : Set ι) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval (R := k) (fun i ↦ if i ∈ s then X i else (0 : MvPolynomial ι k)))

instance (s : Set ι) : (cut k s).IsPrime := RingHom.ker_isPrime _

lemma cut_le (s : Set ι) : cut k s ≤ origin ι k := by
  classical
  let g (i : ι) := if i ∈ s then X i else (0 : MvPolynomial ι k)
  have h : constantCoeff.comp (aeval g (R := k)).toRingHom = constantCoeff := by
    apply ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_X, constantCoeff_X]
      unfold g
      split <;> simp
  intro f hf
  change aeval g f = 0 at hf
  change constantCoeff f = 0
  rw [← h, RingHom.comp_apply]
  exact (congrArg constantCoeff hf).trans (map_zero _)

lemma cut_avoid {s : Set ι} {f : MvPolynomial ι k} (hf : (f.vars : Set ι) ⊆ s)
    (hn : f ≠ 0) : f ∉ cut k s := by
  classical
  intro h
  apply hn
  rw [← aeval_X_left_apply f, aeval_eq_eval₂Hom]
  refine (eval₂Hom_congr' rfl (g₂ := fun i ↦ if i ∈ s then X i else 0)
    (fun i hi _ ↦ (if_pos (hf hi)).symm) rfl).trans h

lemma cut_zero {s : Set ι} {i : ι} (hi : i ∉ s) : (X i : MvPolynomial ι k) ∈ cut k s := by
  classical
  simp [cut,RingHom.mem_ker,hi]

variable [Algebra (MvPolynomial ι k) Ω] [Algebra (MvPolynomial ι k) E]
  [IsFractionRing (MvPolynomial ι k) E] [IsScalarTower (MvPolynomial ι k) E Ω]

variable (E) in
include E in
lemma origin_exists :
    ∃ Q : Ideal (integralClosure (MvPolynomial ι k) Ω), Q.IsPrime ∧ Q.LiesOver (origin ι k) := by
  obtain ⟨Q,hq,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := integralClosure (MvPolynomial ι k) Ω) (origin ι k) (fun x hx ↦ by
      have e : algebraMap (MvPolynomial ι k) Ω x = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hx)
      rw [← map_zero (algebraMap (MvPolynomial ι k) Ω), (inj_base E).eq_iff] at e
      exact e.symm ▸ Ideal.zero_mem _)
  exact ⟨Q,hq,⟨h.symm⟩⟩

variable (E) in
include E in
lemma cut_exists (Q : Ideal (integralClosure (MvPolynomial ι k) Ω))
    [Q.IsPrime] [Q.LiesOver (origin ι k)] (s : Set ι) :
    ∃ P ≤ Q, P.IsPrime ∧ P.LiesOver (cut k s) := by
  have := faithful (A := MvPolynomial ι k) (Ω := Ω) E
  exact Ideal.exists_ideal_le_liesOver_of_le Q (cut_le s)
end

section
open MvPolynomial
variable {ι k : Type u} [Field k] [Algebra k Ω]
    [Algebra (MvPolynomial ι k) Ω] [Algebra (MvPolynomial ι k) E]
    [IsFractionRing (MvPolynomial ι k) E] [IsScalarTower (MvPolynomial ι k) E Ω]
    {v : ι → Ω} (e : ∀ f : MvPolynomial ι k, algebraMap _ Ω f = aeval v f)
    {s : Set ι} (P : Ideal (integralClosure (MvPolynomial ι k) Ω))
    [P.IsPrime] [P.LiesOver (cut k s)]

include e E in
lemma cut_hull : (hull k (v '' s)).toSubring ≤ loc P := by
  apply hull_in _ _ _ (normal E P)
  intro f hf
  rw [← e]
  refine ⟨incl P isIntegral_algebraMap, ?_⟩
  by_cases h : f = 0
  · simp [h]
  exact inv_good P (a := algebraMap _ _ f) ((Ideal.mem_of_liesOver P (cut k s) _).not.mp
    (cut_avoid hf h))

include e in
lemma cut_var {i : ι} (hi : i ∉ s) : ∃ z : loc P, ↑z = v i ∧ z ∈ maximalIdeal (loc P) := by
  let a := algebraMap _ (integralClosure (MvPolynomial ι k) Ω) (X i : MvPolynomial ι k)
  refine ⟨algebraMap _ _ a, ?_, (IsLocalization.AtPrime.to_map_mem_maximal_iff (loc P) P a).mpr
    ((Ideal.mem_of_liesOver P (cut k s) _).mp (cut_zero hi))⟩
  change algebraMap (MvPolynomial ι k) Ω (X i) = v i
  rw [e,aeval_X]
end

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open OMA.MO390918.Height Polynomial IsLocalRing
variable {A B D E Ω : Type u} [CommRing A] [CommRing B] [Field D]
    [Field E] [Field Ω] [Algebra A Ω] [Algebra E Ω]

lemma transfer [Algebra B Ω] (hi : Function.Injective (algebraMap B Ω))
    (h : ∀ a : A, algebraMap A Ω a ∈ (algebraMap B Ω).range)
    {x : Ω} (hx : IsIntegral A x) : IsIntegral B x := by
  let g := algebraMap B Ω
  let e := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ he ↦ hi (congrArg Subtype.val he), g.rangeRestrict_surjective⟩
  let f := e.symm.toRingHom.comp ((algebraMap A Ω).codRestrict g.range h)
  refine IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext (fun a ↦ ?_)) hx
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_,h a⟩)

lemma bi_ext {W : Type u} [CommRing W] {g h : D[X][X] →+* W}
    (hc : ∀ c, g (C (C c)) = h (C (C c))) (hx : g X = h X)
    (hy : g (C X) = h (C X)) : g = h :=
  ringHom_ext (fun a ↦ DFunLike.congr_fun
    (ringHom_ext (f := g.comp C) (g := h.comp C) hc hy) a) hx

lemma bi_zero {W : Type u} [CommRing W] (g : D[X][X] →+* W)
    (hx : g X = 0) (hy : g (C X) = 0) {f : D[X][X]} (hf : Plane.origin f = 0) :
    g f = 0 := by
  have h : g = ((g.comp C).comp C).comp Plane.origin := by
    apply bi_ext <;> simp [Plane.origin,Plane.axis,hx,hy]
  exact (DFunLike.congr_fun h f).trans (by rw [RingHom.comp_apply, hf, map_zero])

set_option maxHeartbeats 1000000 in
lemma descent (P : Ideal (integralClosure A Ω)) [P.IsPrime]
    (H : IntermediateField E Ω) (φ : D[X][X] →+* Ω)
    (hi : Function.Injective φ) (hc : ∀ a : A, algebraMap A Ω a ∈ φ.range)
    (hH : ∀ g, φ g ∈ H) (hh : ∀ M : Subfield Ω, (∀ g, φ g ∈ M) → H.toSubfield ≤ M)
    (hu : ∀ g, φ g ∈ loc P)
    (hx : ∃ z : loc P, (z:Ω) = φ X ∧ z ∈ maximalIdeal (loc P))
    (hy : ∃ z : loc P, (z:Ω) = φ (C X) ∧ z ∈ maximalIdeal (loc P))
    (x : H) (h : (x:Ω) ∈ loc P) : Plane.Regular φ (x:Ω) := by
  letI : Algebra D[X][X] Ω := φ.toAlgebra
  letI : Algebra D[X][X] H := (φ.codRestrict H hH).toAlgebra
  letI : Algebra D[X][X] (loc P) := (φ.codRestrict (loc P) hu).toAlgebra
  have : IsScalarTower D[X][X] H Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower D[X][X] (loc P) Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing D[X][X] H :=
    fraction (Ω := Ω) hi (fun M hm y ↦ hh _ hm y.2)
  have : Module.IsTorsionFree D[X][X] (loc P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (fun _ _ he ↦ hi (congrArg Subtype.val he))
  have hint (a : Ω) (ha : IsIntegral A a) :
      IsIntegral D[X][X] (⟨a, incl P ha⟩ : loc P) :=
    IsIntegral.tower_bot (show Function.Injective (algebraMap (loc P) Ω) from Subtype.val_injective) (transfer hi hc ha)
  obtain ⟨c,hc',hz⟩ := (loc_mem P _).mp h
  obtain ⟨a,ha,rfl⟩ := (goods_mem _ _).mp hc'
  obtain ⟨d,hd,b,hb⟩ := Descent.local_descent (maximalIdeal (loc P)) x
    (L := Ω) (show Function.Injective (algebraMap (loc P) Ω) from Subtype.val_injective) _ _ (hint _ a.2)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff (loc P) P a).not.mpr ha)
    (hint _ hz) (mul_comm _ _)
  refine ⟨b,d,fun e ↦ hd ?_,?_⟩
  · obtain ⟨a',ha',he⟩ := hx
    obtain ⟨b',hb',hf⟩ := hy
    apply (residue_eq_zero_iff _).mp
    exact bi_zero ((residue (loc P)).comp (algebraMap D[X][X] (loc P)))
      (by rw [RingHom.comp_apply, show algebraMap D[X][X] (loc P) X = a' from
        Subtype.ext ha'.symm]; exact (residue_eq_zero_iff _).mpr he)
      (by rw [RingHom.comp_apply, show algebraMap D[X][X] (loc P) (C X) = b' from
        Subtype.ext hb'.symm]; exact (residue_eq_zero_iff _).mpr hf) e
  · rw [mul_comm]
    exact congrArg Subtype.val hb.symm

variable {L K : Subfield Ω} {s t u : Ω}

def bi (L : Subfield Ω) (s t : Ω) : (Polynomial (Polynomial L)) →+* Ω :=
  eval₂RingHom (aeval t (R := L)).toRingHom s

lemma bi_X : bi L s t X = s := eval₂_X .. 
lemma bi_C (f) : bi L s t (C f) = aeval t f := eval₂_C ..
lemma bi_inner : bi L s t (C X) = t := by rw [bi_C, aeval_X]
lemma bi_const (c) : bi L s t (C (C c)) = c := by rw [bi_C, aeval_C]; rfl

lemma bi_inj (hL : L ≤ K) (ht : t ∈ K) (ht' : Transcendental L t)
    (hs : Transcendental K s) : Function.Injective (bi L s t) := by
  have h : ∀ f : Polynomial L, aeval t f ∈ K :=
    pol_mem K.toSubring (fun a : L ↦ hL a.2) _ ht
  let g := (aeval t (R := L)).toRingHom.codRestrict K h
  have hg : Function.Injective g :=
    fun _ _ he ↦ (transcendental_iff_injective.mp ht') (congrArg Subtype.val he)
  have he (f) : aeval s (Polynomial.map g f) = bi L s t f := by
    rw [aeval_def, eval₂_map]
    rfl
  intro a b e
  exact map_injective g hg ((transcendental_iff_injective.mp hs)
    ((he a).trans (e.trans (he b).symm)))

lemma left_eq (h : t * u = s) : (bi L u t).comp Plane.left = bi L s t := by
  apply bi_ext
  · intro c
    simp [Plane.left,bi_const]
  · simp [Plane.left,bi_X,bi_inner,h]
  · simp [Plane.left,bi_inner]

lemma right_eq (h : t * u = s) : (bi L u t).comp Plane.right = bi L s u := by
  apply bi_ext
  · intro c
    simp [Plane.right,bi_const]
  · simp [Plane.right,bi_X,bi_inner,h]
  · simp [Plane.right,bi_X,bi_inner]

lemma pol_in {R : Type u} [CommRing R] (g : R →+* Ω) (M : Subring Ω)
    (hm : ∀ c, g c ∈ M) (hs : s ∈ M) (a : R[X]) : eval₂RingHom g s a ∈ M := by
  induction a using Polynomial.induction_on with
  | C a => rw [coe_eval₂RingHom, eval₂_C]; exact hm _
  | add a b ha hb => rw [map_add]; exact M.add_mem ha hb
  | monomial n a _ =>
    rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X]
    exact M.mul_mem (hm _) (M.pow_mem hs _)

lemma bi_mem (M : Subring Ω) (hL : L.toSubring ≤ M) (hs : s ∈ M) (ht : t ∈ M)
    (a : Polynomial (Polynomial L)) : bi L s t a ∈ M :=
  pol_in _ M (pol_mem M (fun c : L ↦ hL c.2) _ ht) hs a

lemma retract_mem (hL : L ≤ K) (hs : s ∈ K) (htu : t*u = s)
    (a : Polynomial (Polynomial L)) : bi L u t (Plane.left (Plane.retract a)) ∈ K := by
  have he : (bi L s t).comp (mapRingHom C) = (aeval s (R := L)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [bi_const]
      rfl
    · simp [bi_X]
  change ((bi L u t).comp Plane.left) (Plane.retract a) ∈ K
  rw [left_eq htu]
  change ((bi L s t).comp (mapRingHom C)) (Plane.face a) ∈ K
  rw [he]
  exact pol_mem K.toSubring (fun c : L ↦ hL c.2) _ hs _

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open OMA.MO390918.Height MvPolynomial
variable {k E Ω ι : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {v : ι → Ω}

abbrev planeK (k : Type u) [Field k] [Algebra k Ω] (v : ι → Ω) (a b : ι) :=
  hull k (v '' ({a,b} : Set ι)ᶜ)

lemma mv_mem (M : Subring Ω) (hc : ∀ c, algebraMap k Ω c ∈ M) (hx : ∀ i, v i ∈ M)
    (f : MvPolynomial ι k) : aeval v f ∈ M := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hc _
  | add a b ha hb => rw [map_add]; exact M.add_mem ha hb
  | mul_X a i ha => rw [map_mul, aeval_X]; exact M.mul_mem ha (hx _)

lemma in_range (a b : ι) (f : MvPolynomial ι k) :
    aeval v f ∈ (bi (planeK k v a b) (v a) (v b)).range := by
  let L := planeK k v a b
  apply mv_mem
  · exact fun c ↦ ⟨_,bi_const (L := L) ⟨_,coeff _ c⟩⟩
  · intro i
    by_cases h : i = a
    · subst i
      exact ⟨_,bi_X⟩
    by_cases h' : i = b
    · subst i
      exact ⟨_,bi_inner⟩
    exact ⟨_,bi_const (L := L) ⟨_,subset_hull k _ ⟨i,by simp [h,h'],rfl⟩⟩⟩

lemma pk_le (k : Type u) [Field k] [Algebra k Ω] (v : ι → Ω) (a b : ι) :
    planeK k v a b ≤ other k v a :=
  mono k (Set.image_mono (by simp))

lemma in_other (k : Type u) [Field k] [Algebra k Ω] (v : ι → Ω) {a b : ι} (h : b ≠ a) :
    v b ∈ other k v a := subset_hull k _ ⟨b,h,rfl⟩

variable [Algebra (MvPolynomial ι k) Ω] [Algebra (MvPolynomial ι k) E]
  [IsFractionRing (MvPolynomial ι k) E] [IsScalarTower (MvPolynomial ι k) E Ω]
  [IsGalois E Ω] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
  (e : ∀ f : MvPolynomial ι k, algebraMap _ Ω f = aeval v f)

include e in
lemma key (E : Type u) [Field E] [Algebra E Ω] [Algebra (MvPolynomial ι k) E]
    [IsScalarTower (MvPolynomial ι k) E Ω] (i : ι) : v i ∈ (⊥ : IntermediateField E Ω) := by
  simpa using base e E (X i)

include e in
lemma bi_regular (hv : AlgebraicIndependent k v) {a b : ι} (hab : b ≠ a)
    (P : Ideal (integralClosure (MvPolynomial ι k) Ω))
    [P.IsPrime] [P.LiesOver (cut k ({a,b} : Set ι)ᶜ)]
    (x : IntermediateField.adjoin E (planeK k v a b : Set Ω)) (h : (x:Ω) ∈ loc P) :
    Plane.Regular (bi (planeK k v a b) (v a) (v b)) (x:Ω) := by
  let L := planeK k v a b
  let H := IntermediateField.adjoin E (L : Set Ω)
  let φ := bi L (v a) (v b)
  have hc : ∀ f : MvPolynomial ι k, algebraMap _ Ω f ∈ φ.range :=
    fun f ↦ by rw [e]; exact in_range a b f
  have ha : a ∉ ({a,b} : Set ι)ᶜ := by simp
  have hb : b ∉ ({a,b} : Set ι)ᶜ := by simp
  have hx := cut_var e P ha
  have hy := cut_var e P hb
  refine descent P H φ (bi_inj (pk_le k v a b) (in_other k v hab) (tr hv hb)
    (tr hv (by simp))) hc ?_ ?_ ?_ ?_ ?_ x h
  · exact bi_mem H.toSubalgebra.toSubring (IntermediateField.subset_adjoin E _)
      (bot_le (a := H) (key e E a)) (bot_le (a := H) (key e E b))
  · intro M hm
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨y,rfl⟩
      obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) y
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact M.div_mem (Set.range_subset_iff.mpr hm (hc p)) (Set.range_subset_iff.mpr hm (hc q))
    · intro y hy
      change (⟨y,hy⟩ : L).val ∈ M
      rw [← bi_const (s := v a) (t := v b)]
      exact hm _
  · refine bi_mem _ (cut_hull (E := E) e P) ?_ ?_
    · obtain ⟨z,hz,_⟩ := hx
      exact hz ▸ z.2
    · obtain ⟨z,hz,_⟩ := hy
      exact hz ▸ z.2
  · simpa only [φ,bi_X] using hx
  · simpa only [φ,bi_inner] using hy


def RegularAt (E : Type u) [Field E] [Algebra E Ω] (L : Subfield Ω) (s t : Ω)
    (U : Subring Ω) : Prop := L.toSubring ≤ U ∧ ∀ (σ : Gal(Ω/E))
      (x : IntermediateField.adjoin E (L : Set Ω)), σ x ∈ U → Plane.Regular (bi L s t) (x:Ω)

include e in
lemma plane_exists (hv : AlgebraicIndependent k v) {a b : ι} (hab : b ≠ a)
    (Q : Ideal (integralClosure (MvPolynomial ι k) Ω))
    [Q.IsPrime] [Q.LiesOver (origin ι k)] :
    ∃ U : Subring Ω, loc Q ≤ U ∧ RegularAt E (planeK k v a b) (v a) (v b) U := by
  obtain ⟨P,hp,hP,hl⟩ := cut_exists E Q ({a,b} : Set ι)ᶜ
  exact ⟨loc P, loc_anti Q hp, cut_hull (E := E) e P,
    fun σ x hx ↦ bi_regular e hv hab (pull P σ) x ((pull_loc P σ x).mpr hx)⟩

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open OMA.MO390918.Height MvPolynomial
variable {k E Ω ι : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {v : ι → Ω}

open UniqueFactorizationMonoid PencilCurve

abbrev Index (A : Type u) [CommRing A] := {d : Associates A // Prime d}

section
variable {A : Type u} [CommRing A]

def poly (d : Index A) : A := (Associates.mk_surjective d.val).choose

lemma poly_eq (d : Index A) : Associates.mk (poly d) = d.val :=
  (Associates.mk_surjective d.val).choose_spec

lemma good (d : Index A) : Prime (poly d) := by
  rw [← Associates.prime_mk,poly_eq]
  exact d.2

lemma name {f : A} (h : Prime f) : ∃ d : Index A, Associated f (poly d) :=
  ⟨⟨Associates.mk f,Associates.prime_mk.mpr h⟩,
    Associates.mk_eq_mk_iff_associated.mp (poly_eq ⟨Associates.mk f,Associates.prime_mk.mpr h⟩).symm⟩

lemma few [IsDomain A] [UniqueFactorizationMonoid A] {f : A} (h : f ≠ 0) :
    {d : Index A | poly d ∣ f}.Finite := by
  classical
  refine ((normalizedFactors (Associates.mk f)).toFinset.finite_toSet.preimage
    (Subtype.val_injective (p := fun d : Associates A ↦ Prime d)).injOn).subset ?_
  intro d hd
  rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
    mem_normalizedFactors_iff (Associates.mk_ne_zero.mpr h)]
  exact ⟨d.2, (poly_eq d) ▸ Associates.mk_dvd_mk.mpr hd⟩

end

abbrev Label (ι k : Type u) [Field k] := Index (MvPolynomial ι k)

variable {I : Type u}

def face (mark : I → ι) (d : Label ι k) := {j | mark j ∈ (poly d).vars}
def clean (mark : I → ι) (d : Label ι k) := ∀ j, ¬ poly d ∣ X (mark j)

lemma few_dirty (mark : I → ι) (J : Set I) (hJ : J.Finite) :
    {d : Label ι k | face mark d = J ∧ ¬ clean mark d}.Finite := by
  refine (hJ.biUnion (fun i _ ↦ few (X_ne_zero (R := k) (mark i)))).subset ?_
  rintro d ⟨he,hd⟩
  obtain ⟨i,hi⟩ := not_forall.mp hd
  have h := not_not.mp hi
  have ha := ((good d).associated_of_dvd X_prime h).symm.dvd
  refine Set.mem_biUnion ?_ h
  rw [← he]
  exact dvd_vars ha (good d).ne_zero (by simp)

def asLocal (k : Type u) [Field k] [Algebra k Ω] (R : Subring Ω)
    (h : ∀ a : k, algebraMap k Ω a ∈ R) (hl : IsLocalRing R) : Local k Ω where
  R := { R with algebraMap_mem' := h }
  loc := hl

lemma away_iff (L : Local k Ω) (x : Ω) : L.Away x ↔ x ≠ 0 ∧ x ∈ L.R ∧ x⁻¹ ∈ L.R := by
  refine ⟨fun h ↦ ⟨L.away_ne h, ?_,?_⟩, ?_⟩
  · obtain ⟨z,_,rfl⟩ := h
    exact z.2
  · obtain ⟨z,_,e⟩ := L.away_inv h
    exact e ▸ z.2
  · rintro ⟨hn,h,hi⟩
    let z : L.R := ⟨x,h⟩
    let y : L.R := ⟨x⁻¹,hi⟩
    exact ⟨z,isUnit_of_mul_isUnit_left (y := y)
      ((show z*y = 1 from Subtype.ext (mul_inv_cancel₀ hn)).symm ▸ isUnit_one),rfl⟩

lemma vanish_iff (L : Local k Ω) (x : Ω) :
    L.Vanish x ↔ x ∈ L.R ∧ (x = 0 ∨ x⁻¹ ∉ L.R) := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z.2, or_iff_not_imp_left.mpr fun hn h ↦ hz ?_⟩
    exact L.away_coe ((away_iff L z).mpr ⟨hn,z.2,h⟩)
  · rintro ⟨h,hx⟩
    refine ⟨⟨_,h⟩, fun hu ↦ ?_,rfl⟩
    obtain ⟨hn,_,hi⟩ := (away_iff L x).mp ⟨_,hu,rfl⟩
    exact hx.elim hn (fun h ↦ h hi)


variable [Algebra (MvPolynomial ι k) Ω] [Algebra (MvPolynomial ι k) E]
  [IsFractionRing (MvPolynomial ι k) E] [IsScalarTower (MvPolynomial ι k) E Ω]
  [IsGalois E Ω] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
  (e : ∀ f : MvPolynomial ι k, algebraMap _ Ω f = aeval v f)

variable {d : Label ι k} {V : ValuationSubring Ω}

include e in
lemma pack (hv : Above V (poly d)) :
    ∃ D : Divisor v (poly d), D.R.toSubring = V.toSubring := by
  let L := asLocal k V.toSubring (fun a ↦ by
    simpa only [e,aeval_C] using! hv.mem (C a)) V.isLocalRing
  have hm (i) : v i ∈ L.R := by
    simpa only [e,aeval_X] using! hv.mem (X i)
  let w (i) : L.R := ⟨v i,hm i⟩
  refine ⟨⟨L,hm,?_⟩, rfl⟩
  intro f
  have he : (aeval w f : Ω) = aeval v f := DFunLike.congr_fun (comp_aeval w L.R.val) f
  rw [← hv.van, e, ← V.mem_nonunits_iff, ← he]
  exact (V.coe_mem_nonunits_iff (a := (aeval w f : L.R))).symm

def family (v : ι → Ω) (d : Label ι k) : Set (Divisor v (poly d)) :=
  {D | ∃ V : ValuationSubring Ω, Above V (poly d) ∧ D.R.toSubring = V.toSubring}

variable {D : Divisor v (poly d)}

lemma awayV (h : D.R.toSubring = V.toSubring) (x : Ω) :
    D.Away x ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  rw [away_iff]
  change (_ ∧ x ∈ D.R.toSubring ∧ x⁻¹ ∈ D.R.toSubring) ↔ _
  rw [h]
  rfl

lemma vanishV (h : D.R.toSubring = V.toSubring) {x : Ω} (hx : x ∉ V) : D.Vanish x⁻¹ := by
  apply (vanish_iff _ _).mpr
  change x⁻¹ ∈ D.R.toSubring ∧ (x⁻¹ = 0 ∨ x⁻¹⁻¹ ∉ D.R.toSubring)
  rw [h, inv_inv]
  exact ⟨(V.mem_or_inv_mem x).resolve_left hx,Or.inr hx⟩

include E in
lemma sheet_finite (x : Ω) (hx : x ≠ 0) :
    {d : Label ι k | ∃ D ∈ family v d, ¬ D.Away x}.Finite := by
  obtain ⟨f,hf,hi⟩ := clear (A := MvPolynomial ι k) E x
  obtain ⟨g,hg,hj⟩ := clear (A := MvPolynomial ι k) E x⁻¹
  refine ((few hf).union (few hg)).subset ?_
  rintro d ⟨D,⟨V,hv,h⟩,hn⟩
  by_contra he
  obtain ⟨ha,hb⟩ := not_or.mp he
  exact hn ((awayV h _).mpr ⟨hx,hv.cancel E ha hi 1,hv.cancel E hb hj 1⟩)

variable (E) in
include E in
def sheet (v : ι → Ω) : Sheet v k (Label ι k) :=
  ⟨poly,good,family v,sheet_finite (E := E)⟩


open Radicals

include e E in
lemma center_grid (Q : Ideal (integralClosure (MvPolynomial ι k) Ω)) [Q.IsPrime]
    (x : Ω) (hx : x ∉ loc Q) :
    ∃ d, ∃ D ∈ family v (k := k) d, loc Q ≤ D.R.toSubring ∧ D.Vanish x⁻¹ := by
  obtain ⟨p,hp,V,hv,hl,hn⟩ := pole E Q x hx
  obtain ⟨d,hd⟩ := name hp
  obtain ⟨D,h⟩ := pack e (hv.assoc hd)
  exact ⟨d,D,⟨V,hv.assoc hd,h⟩,h.symm ▸ hl,vanishV h hn⟩

include e in
lemma grid_coord {i : ι} (h : D ∈ family v d) (hi : ¬ poly d ∣ X i) :
    D.Away (v i) := by
  obtain ⟨V,hv,h⟩ := h
  have hm := hv.mem (X i)
  have hn := (hv.van (X i)).not.mpr hi
  rw [e,aeval_X] at hm
  rw [e,aeval_X,← V.mem_nonunits_iff,V.mem_nonunits_iff_or,not_or,not_not] at hn
  exact (awayV h _).mpr ⟨hn.1,hm,hn.2⟩

include e in
lemma grid_const {i : ι} (h : D ∈ family v d) (hi : i ∈ (poly d).vars)
    {x : Ω} (hx : x ∈ other k v i) (hn : x ≠ 0) : D.Away x := by
  obtain ⟨V,hv,h⟩ := h
  have hm := away_other e hv hi
  exact (awayV h _).mpr ⟨hn,hm hx,hm ((other k v i).inv_mem hx)⟩

lemma grid_val (h : D ∈ family v d) (x : Ω) : x ∈ D.R ∨ x⁻¹ ∈ D.R := by
  obtain ⟨V,_,h⟩ := h
  change x ∈ D.R.toSubring ∨ x⁻¹ ∈ D.R.toSubring
  rw [h]
  exact V.mem_or_inv_mem x

include E in
lemma grid_point (d : Label ι k) (D : Divisor v (poly d)) :
    ∃ P : Point Ω, D ∈ family v d → (∀ x : Ω, D.Away x → P.UnitAt x) ∧
      ∃ (V : ValuationSubring Ω) (hv : Above V (poly d)),
        D.R.toSubring = V.toSubring ∧ P = Point.closedPoint hv.center := by
  by_cases h : D ∈ family v d
  · obtain ⟨V,hv,h⟩ := h
    refine ⟨Point.closedPoint hv.center,fun _ ↦ ⟨?_, V,hv,h,rfl⟩⟩
    intro x hx
    obtain ⟨hn,hx,hi⟩ := (awayV h _).mp hx
    apply unit _ hn <;> rw [hv.loc_eq E (good d)] <;> assumption
  · obtain ⟨Q,hq,_⟩ := origin_exists (ι := ι) (k := k) (Ω := Ω) E
    exact ⟨Point.closedPoint Q, fun hd ↦ (h hd).elim⟩


include e in
lemma grid_motion (hv : AlgebraicIndependent k v)
    (Q : Ideal (integralClosure (MvPolynomial ι k) Ω)) [Q.IsPrime]
    {P : Point Ω} (hP : ∃ (V : ValuationSubring Ω) (hv : Above V (poly d)),
      D.R.toSubring = V.toSubring ∧ P = Point.closedPoint hv.center)
    {i : ι} (hi : i ∈ (poly d).vars) {p : ℕ} (hp : 1 < p) (hl : loc Q ≤ D.R.toSubring) :
    ∃ r : Ω, r ^ p = aeval v (poly d) ∧ r ^ p ∈ (⊥ : IntermediateField E Ω) ∧
      ∃ σ ∈ ((Point.closedPoint Q).inertia E ⊓
        (IntermediateField.adjoin E (other k v i : Set Ω)).fixingSubgroup) ⊓
        P.inertia E, σ r ≠ r := by
  obtain ⟨V,h,hD,rfl⟩ := hP
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (aeval v (poly d)) (by omega : 0 < p)
  obtain ⟨σ,⟨hs,ht⟩,hn⟩ := moving (E := E) e h hv hi hp hr
  exact ⟨r,hr,hr.symm ▸ base e E _,σ,⟨⟨h.restrict Q (hl.trans hD.le) hs,ht⟩,hs⟩,hn⟩

include e in
lemma variable_motion (hv : AlgebraicIndependent k v)
    (Q : Ideal (integralClosure (MvPolynomial ι k) Ω)) [Q.IsPrime] [Q.LiesOver (origin ι k)]
    (i : ι) {p : ℕ} (hp : 1 < p) {r : Ω} (hr : r ^ p = v i) :
    ∃ σ ∈ (Point.closedPoint Q).inertia E ⊓
      (IntermediateField.adjoin E (other k v i : Set Ω)).fixingSubgroup, σ r ≠ r := by
  have ho : (X i : MvPolynomial ι k) ∈ origin ι k := by simp [origin, RingHom.mem_ker]
  obtain ⟨V,h,hl⟩ := fiber E Q X_prime ((Ideal.mem_of_liesOver Q _ _).mp ho)
  obtain ⟨σ,⟨hs,ht⟩,hn⟩ := moving (E := E) e h hv
    (i := i) (by simp) hp (hr.trans (aeval_X v i).symm)
  exact ⟨σ,⟨h.restrict Q hl hs,ht⟩,hn⟩

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open OMA.MO390918.Height MvPolynomial
variable {k E Ω ι : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {v : ι → Ω}
open Forcing PencilCurve Radicals

structure Chart (k E : Type u) [Field k] [Field E] [Algebra k Ω] [Algebra E Ω] (v : ι → Ω) where
  B : Subring Ω
  L : Gal(Ω/E) → Local k Ω
  P : Gal(Ω/E) → Point Ω
  R : Gal(Ω/E) → Subring Ω
  loc_eq (σ : Gal(Ω/E)) : (L σ).R.toSubring = R σ
  independent : AlgebraicIndependent k v
  alg (x : Ω) : x ∈ hull k (Set.range v)
  base (i : ι) : v i ∈ (⊥ : IntermediateField E Ω)
  const (c : k) : algebraMap k Ω c ∈ (⊥ : IntermediateField E Ω)
  motion (σ : Gal(Ω/E)) (i : ι) {p : ℕ} : 1 < p → ∀ r : Ω, r ^ p = v i →
    ∃ τ ∈ (P σ).inertia E ⊓ (IntermediateField.adjoin E (other k v i : Set Ω)).fixingSubgroup,
      τ r ≠ r
  clear (x : Ω) : ∃ b ∈ (⊥ : IntermediateField E Ω), b ≠ 0 ∧ b ∈ B ∧ b * x ∈ B
  rational (n : ℕ) : (n : Ω)⁻¹ ∈ B
  normB (x : Ω) : IsIntegral B x → x ∈ B
  normR (σ : Gal(Ω/E)) (x : Ω) : IsIntegral (R σ) x → x ∈ R σ
  loc (σ : Gal(Ω/E)) : IsLocalRing (R σ)
  incl (σ : Gal(Ω/E)) : B ≤ R σ
  unit (σ : Gal(Ω/E)) (x : Ω) : x ≠ 0 → x ∈ R σ → x⁻¹ ∈ R σ → (P σ).UnitAt x
  detect (σ : Gal(Ω/E)) (x : Ω) : x ∉ R σ →
    ∃ D : Order Ω, (∀ y ∈ R σ, y ≠ 0 → 0 ≤ D.v y) ∧ D.v x < 0
  fresh (σ : Gal(Ω/E)) (x : Ω) : x ≠ 0 →
    ∃ F : Order Ω, (∀ y ∈ R σ, y ≠ 0 → 0 ≤ F.v y) ∧
      F.v x = 0 ∧ ∃ a ∈ (⊥ : IntermediateField E Ω), a ≠ 0 ∧ F.v a ≠ 0
  plane (a b : ι) : b ≠ a → ∃ U : Subring Ω, RegularAt E (planeK k v a b) (v a) (v b) U ∧
    ∀ (σ : Gal(Ω/E)) (x : Ω), x ∈ R σ → σ x ∈ U
  fam (d : Label ι k) : Set (Divisor v (poly d))
  support (x : Ω) : x ≠ 0 → {d | ∃ D ∈ fam d, ¬ D.Away x}.Finite
  point (d : Label ι k) : Divisor v (poly d) → Point Ω
  local_unit (d : Label ι k) (D) : D ∈ fam d →
    ∀ x : Ω, D.Away x → (point d D).UnitAt x
  unit_coord (d : Label ι k) (D) : D ∈ fam d → ∀ i, ¬ poly d ∣ X i → D.Away (v i)
  unit_const (d : Label ι k) (D) : D ∈ fam d →
    ∀ i ∈ (poly d).vars, ∀ x ∈ other k v i, x ≠ 0 → D.Away x
  valuation (d : Label ι k) (D) : D ∈ fam d → ∀ x : Ω, x ∈ D.R ∨ x⁻¹ ∈ D.R
  center (σ : Gal(Ω/E)) (x : Ω) : x ∉ R σ →
    ∃ d, ∃ D ∈ fam d, R σ ≤ D.R.toSubring ∧ D.Vanish x⁻¹
  move (d : Label ι k) (D) : D ∈ fam d → ∀ i ∈ (poly d).vars, ∀ (σ : Gal(Ω/E)),
    R σ ≤ D.R.toSubring → ∀ p : ℕ, 1 < p →
    ∃ r : Ω, r ^ p = aeval v (poly d) ∧ r ^ p ∈ (⊥ : IntermediateField E Ω) ∧
      ∃ τ ∈ ((P σ).inertia E ⊓ (IntermediateField.adjoin E (other k v i : Set Ω)).fixingSubgroup)
        ⊓ (point d D).inertia E, τ r ≠ r

def Chart.book (C : Chart k E v) : Sheet v k (Label ι k) := ⟨poly,good,C.fam,C.support⟩

lemma Chart.loc_unit (C : Chart k E v) (σ : Gal(Ω/E)) (x : Ω) (h : (C.L σ).Away x) :
    (C.P σ).UnitAt x := by
  obtain ⟨hn,hx,hi⟩ := (away_iff _ _).mp h
  apply C.unit _ _ hn <;> rw [← C.loc_eq] <;> assumption

section
variable [Algebra (MvPolynomial ι k) Ω] [Algebra (MvPolynomial ι k) E]
  [IsFractionRing (MvPolynomial ι k) E] [IsScalarTower (MvPolynomial ι k) E Ω]
  [IsGalois E Ω] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
  (e : ∀ f : MvPolynomial ι k, algebraMap _ Ω f = aeval v f)

variable (Q : Ideal (integralClosure (MvPolynomial ι k) Ω)) [Q.IsPrime]

include E in
lemma order_detect (x : Ω) (hx : x ∉ loc Q) :
    ∃ D : Order Ω, (∀ y ∈ loc Q, y ≠ 0 → 0 ≤ D.v y) ∧ D.v x < 0 := by
  obtain ⟨d,hd,V,hv,hl,hn⟩ := pole E Q x hx
  have h : x ≠ 0 := fun he ↦ hx (he.symm ▸ (loc Q).zero_mem)
  obtain ⟨D,hD⟩ := hv.order hd (inj_base E) (alg_base E)
  exact ⟨D, fun y hy h ↦ (hD y h).mp (hl hy), lt_of_not_ge ((hD x h).not.mp hn)⟩

variable [Infinite ι] [Q.LiesOver (origin ι k)]

lemma order_fresh (x : Ω) (hx : x ≠ 0) :
    ∃ F : Order Ω, (∀ y ∈ loc Q, y ≠ 0 → 0 ≤ F.v y) ∧
      F.v x = 0 ∧ ∃ a ∈ (⊥ : IntermediateField E Ω), a ≠ 0 ∧ F.v a ≠ 0 := by
  obtain ⟨f,hf,hi⟩ := clear (A := MvPolynomial ι k) E x
  obtain ⟨g,hg,hj⟩ := clear (A := MvPolynomial ι k) E x⁻¹
  obtain ⟨i,hn⟩ := (f.vars.finite_toSet.union g.vars.finite_toSet).exists_notMem
  have ho : (X i : MvPolynomial ι k) ∈ origin ι k := by simp [origin, RingHom.mem_ker]
  obtain ⟨V,h,hl⟩ := fiber E Q X_prime ((Ideal.mem_of_liesOver Q _ _).mp ho)
  obtain ⟨D,hD⟩ := h.order X_prime (inj_base E) (alg_base E)
  have hm : x ∈ V := h.cancel E (fun he ↦ hn (.inl (dvd_vars he hf (by simp)))) hi 1
  have hn' : x⁻¹ ∈ V := h.cancel E (fun he ↦ hn (.inr (dvd_vars he hg (by simp)))) hj 1
  let a := algebraMap (MvPolynomial ι k) Ω (X i)
  have ha : a ≠ 0 := (map_ne_zero_iff _ (inj_base E)).mpr (X_ne_zero _)
  refine ⟨D,fun y hy h ↦ (hD y h).mp (hl hy), ?_,a, ?_,ha, ?_⟩
  · have := (hD x hx).mp hm
    have he := (hD _ (inv_ne_zero hx)).mp hn'
    rw [D.inv hx] at he
    linarith
  · unfold a
    rw [IsScalarTower.algebraMap_apply _ E Ω]
    exact IntermediateField.algebraMap_mem _ _
  · intro he
    have hu : a⁻¹ ∈ V := (hD _ (inv_ne_zero ha)).mpr (by rw [D.inv ha,he,neg_zero])
    have hg := V.mem_nonunits_iff_or.mp (V.mem_nonunits_iff.mpr ((h.van _).mpr dvd_rfl))
    exact hg.elim ha (fun H ↦ H hu)


include e E in
lemma chart_alg (x : Ω) : x ∈ hull k (Set.range v) := by
  let H := IntermediateField.adjoin k (Set.range v)
  have h (f : MvPolynomial ι k) : algebraMap _ Ω f ∈ H := by
    rw [e]
    exact mv_mem H.toSubalgebra.toSubring H.algebraMap_mem
      (fun i ↦ IntermediateField.subset_adjoin k _ (Set.mem_range_self i)) f
  refine mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic ?_)
  apply transfer (A := E) (algebraMap H Ω).injective _ (Algebra.IsIntegral.isIntegral x)
  intro y
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) y
  rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  exact ⟨⟨_,H.div_mem (h a) (h b)⟩,rfl⟩

include e in
lemma chart_exists (hv : AlgebraicIndependent k v) : Nonempty (Chart k E v) := by
  obtain ⟨Q,hQ,hq⟩ := origin_exists (ι := ι) (k := k) (Ω := Ω) E
  let T := integralClosure (MvPolynomial ι k) Ω
  have hc (a : k) : algebraMap k Ω a ∈ T := by
    change IsIntegral (MvPolynomial ι k) _
    rw [← aeval_C v a,← e]
    exact isIntegral_algebraMap
  choose P hP using grid_point (k := k) (E := E) (v := v)
  refine ⟨{
    B := T.toSubring
    L := fun σ ↦ asLocal k (loc (pull Q σ)) (fun a ↦ incl _ (hc a)) inferInstance
    P := fun σ ↦ Point.closedPoint (pull Q σ)
    R := fun σ ↦ loc (pull Q σ)
    loc_eq := fun _ ↦ rfl
    independent := hv
    alg := chart_alg (E := E) e
    base := key e E
    const := fun c ↦ by simpa using base e E (C c)
    motion := fun σ i _ hp r hr ↦ variable_motion e hv (pull Q σ) i hp hr
    clear := ?_
    rational := ?_
    normB := fun x h ↦ isIntegral_trans (R := MvPolynomial ι k) (A := T) x h
    normR := fun σ ↦ normal E (pull Q σ)
    loc := fun _ ↦ inferInstance
    incl := fun σ ↦ incl (pull Q σ)
    unit := fun σ _ ↦ unit (pull Q σ)
    detect := fun σ ↦ order_detect (E := E) (pull Q σ)
    fresh := fun σ ↦ order_fresh (pull Q σ)
    plane := ?_
    fam := family v
    support := sheet_finite (E := E)
    point := P
    local_unit := fun d D h ↦ (hP d D h).1
    unit_coord := fun _ _ h _ hi ↦ grid_coord e h hi
    unit_const := fun _ _ h _ hi _ hx hn ↦ grid_const e h hi hx hn
    valuation := fun _ _ h ↦ grid_val h
    center := fun σ ↦ center_grid (E := E) e (pull Q σ)
    move := fun d D h _ hi σ hl _ hp ↦ grid_motion e hv (pull Q σ)
      (hP d D h).2 hi hp hl
  }⟩
  · intro x
    obtain ⟨b,hn,hb⟩ := clear (A := MvPolynomial ι k) E x
    refine ⟨_,?_,(map_ne_zero_iff _ (inj_base E)).mpr hn,isIntegral_algebraMap,hb⟩
    rw [e]
    exact base e E b
  · intro n
    simpa using! hc (n : k)⁻¹
  · intro a b hab
    obtain ⟨U,hU,hr⟩ := plane_exists (E := E) e hv hab Q
    exact ⟨U,hr,fun σ x hx ↦ hU ((pull_loc Q σ x).mp hx)⟩


end

structure Frame (k E : Type u) [Field k] [Field E] [Algebra k Ω] [Algebra E Ω] (v : ι → Ω) :
    Prop where
  independent : AlgebraicIndependent k v
  base (i : ι) : v i ∈ (⊥ : IntermediateField E Ω)
  const (c : k) : algebraMap k Ω c ∈ (⊥ : IntermediateField E Ω)
  gen (M : Subfield Ω) : (∀ c, algebraMap k Ω c ∈ M) → (∀ i, v i ∈ M) →
    ∀ x : E, algebraMap E Ω x ∈ M

lemma Frame.chart [Infinite ι] [IsGalois E Ω] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    (F : Frame k E v) : Nonempty (Chart k E v) := by
  let φ := (aeval v (R := k)).toRingHom
  let g := algebraMap E Ω
  have hm (a : MvPolynomial ι k) : φ a ∈ g.range :=
    mv_mem (⊥ : IntermediateField E Ω).toSubalgebra.toSubring F.const F.base a
  let e' := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ he ↦ g.injective (congrArg Subtype.val he), g.rangeRestrict_surjective⟩
  let f := e'.symm.toRingHom.comp (φ.codRestrict g.range hm)
  letI : Algebra (MvPolynomial ι k) E := f.toAlgebra
  letI : Algebra (MvPolynomial ι k) Ω := φ.toAlgebra
  have : IsScalarTower (MvPolynomial ι k) E Ω := IsScalarTower.of_algebraMap_eq fun a ↦
    congrArg Subtype.val (e'.apply_symm_apply (φ.codRestrict g.range hm a)).symm
  have : IsFractionRing (MvPolynomial ι k) E := by
    apply fraction (Ω := Ω) F.independent
    intro M h
    change ∀ a, aeval v (R := k) a ∈ M at h
    exact F.gen M (fun c ↦ by simpa using h (C c)) (fun i ↦ by simpa using h (X i))
  exact chart_exists (fun _ ↦ rfl) F.independent

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open OMA.MO390918.Height MvPolynomial
variable {k E Ω ι : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {v : ι → Ω}

lemma exchange {w : ι → Ω} (hv : AlgebraicIndependent k v)
    (a b : ι) (hab : a ≠ b) (he : w b = v a / v b)
    (hs : ∀ i, i ≠ b → w i = v i) : AlgebraicIndependent k w := by
  classical
  let z : {i // i ≠ b} → Ω := fun i ↦ v i.val
  have hz : AlgebraicIndependent k z := hv.comp _ Subtype.val_injective
  have ht : w b ∉ hull k (Set.range z) := by
    intro h
    have hx : v a ∈ hull k (Set.range z) := subset_hull k _ ⟨⟨a,hab⟩,rfl⟩
    have hy := (hull k _).div_mem hx h
    rw [he, div_div_cancel₀ (hv.ne_zero a)] at hy
    apply miss hv (s := {b}ᶜ) (i := b) (by simp)
    rw [Set.image_eq_range]
    exact hy
  have h := (hz.option_iff_transcendental (w b)).mpr (fun ha ↦ ht ((mem_hull k).mpr ha))
  let e := Equiv.optionSubtypeNe b
  have he' : (fun o : Option {i // i ≠ b} ↦ o.elim (w b) z) = w ∘ e := by
    funext o
    cases o with
    | none => rfl
    | some i => exact (hs _ i.2).symm
  rw [he'] at h
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
    h.comp e.symm e.symm.injective

abbrev Axis (I : Type u) := I ⊕ (ℕ ⊕ ℕ)
abbrev mark {I : Type u} (j : I) : Axis I := .inl j
abbrev left (I : Type u) (i : ℕ) : Axis I := .inr (.inl i)
abbrev right (I : Type u) (i : ℕ) : Axis I := .inr (.inr i)

variable {I : Type u} {x : Axis I → Ω}

def changeAt (x : Axis I → Ω) : Axis I → Ω
  | .inl j => x (mark j)
  | .inr (.inl i) => x (left I i)
  | .inr (.inr i) => x (left I i) / x (right I i)

open Classical in
def vary (x : Axis I → Ω) (s : Set ℕ) : Axis I → Ω
  | .inl j => x (mark j)
  | .inr (.inl i) => x (left I i)
  | .inr (.inr i) => if i ∈ s then changeAt x (right I i) else x (right I i)

lemma vary_indep (hv : AlgebraicIndependent k x) {s : Set ℕ} (hs : s.Finite) :
    AlgebraicIndependent k (vary x s) := by
  classical
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    have he : vary x ∅ = x := by
      funext i
      rcases i with j | i | i <;> simp [vary,left,right,mark]
    rwa [he]
  | @insert i s hi _ ih =>
    apply exchange ih (left I i) (right I i) (by simp [left,right])
    · simp [vary,left,right,hi,changeAt]
    · rintro (j|j|j) hj
      · rfl
      · rfl
      · have h : j ≠ i := fun he ↦ hj (he ▸ rfl)
        simp [vary,h]

lemma change_indep (hv : AlgebraicIndependent k x) :
    AlgebraicIndependent k (changeAt x) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  have h : Function.Injective (right I) := by simp [Function.Injective,right]
  have hi := vary_indep hv (hs.preimage h.injOn)
  have he : (fun i : s ↦ changeAt x i) = vary x (right I ⁻¹' s) ∘ Subtype.val := by
    funext i
    obtain ⟨j,hj⟩ := i
    rcases j with j|j|j
    · rfl
    · rfl
    · exact (if_pos (show j ∈ right I ⁻¹' s from hj)).symm
  rw [he]
  exact hi.comp _ Subtype.val_injective

lemma change_change (hv : AlgebraicIndependent k x) : changeAt (changeAt x) = x := by
  funext i
  rcases i with j|j|j
  · rfl
  · rfl
  · exact div_div_cancel₀ (hv.ne_zero _)

lemma Frame.change (F : Frame k E x) : Frame k E (changeAt x) := by
  refine ⟨change_indep F.independent, ?_, F.const, ?_⟩
  · rintro (j|i|i)
    · exact F.base _
    · exact F.base _
    · exact IntermediateField.div_mem _ (F.base _) (F.base _)
  · intro M hc hm
    apply F.gen M hc
    rw [← change_change F.independent]
    rintro (j|i|i)
    · exact hm (mark j)
    · exact hm (left I i)
    · exact M.div_mem (hm _) (hm _)


lemma swap_le (k : Type u) [Field k] [Algebra k Ω] (x : Axis I → Ω) {s : Set (Axis I)}
    (h : ∀ i, right I i ∈ s → left I i ∈ s) :
    hull k (changeAt x '' s) ≤ hull k (x '' s) := by
  apply hull_le
  rintro _ ⟨j,hj,rfl⟩
  rcases j with i|i|i
  · exact subset_hull k _ ⟨mark i,hj,rfl⟩
  · exact subset_hull k _ ⟨left I i,hj,rfl⟩
  · exact (hull k _).div_mem (subset_hull k _ ⟨left I i,h _ hj,rfl⟩)
      (subset_hull k _ ⟨right I i,hj,rfl⟩)

lemma swap_eq (hv : AlgebraicIndependent k x) {s : Set (Axis I)}
    (h : ∀ i, right I i ∈ s → left I i ∈ s) :
    hull k (changeAt x '' s) = hull k (x '' s) := by
  refine le_antisymm (swap_le k x h) ?_
  simpa only [change_change hv] using swap_le k (changeAt x) h

lemma other_eq (hv : AlgebraicIndependent k x) (j : I) :
    other k (changeAt x) (mark j) = other k x (mark j) :=
  swap_eq hv (by simp [mark,left,right])

lemma pk_eq (hv : AlgebraicIndependent k x) (i : ℕ) :
    planeK k (changeAt x) (left I i) (right I i) = planeK k x (left I i) (right I i) :=
  swap_eq hv (by simp [left,right])

open Charts Filter

abbrev fieldAt (k : Type u) [Field k] [Algebra k Ω] (x : Axis I → Ω) (i : ℕ) :=
  planeK k x (left I i) (right I i)

lemma paired (F : Chart k E x) (G : Chart k E (changeAt x)) (i : ℕ) :
    ∃ J : Pair E Ω, J.t ∈ (⊥ : IntermediateField E Ω) ∧
      (∀ z ∈ fieldAt k x i, z ∈ J.H ∧ z ∈ J.R ∧ z ∈ J.S) ∧
      (∀ (σ : Gal(Ω/E)) (z : Ω), z ∈ F.R σ → σ z ∈ J.R) ∧
      (∀ (σ : Gal(Ω/E)) (z : Ω), z ∈ G.R σ → σ z ∈ J.S) := by
  let a := left I i
  let b := right I i
  let L := fieldAt k x i
  let s := x a
  let t := x b
  let u := changeAt x b
  have hv := F.independent
  have hab : b ≠ a := by simp [a,b,left,right]
  obtain ⟨U,hu,hu'⟩ := F.plane a b hab
  obtain ⟨W,hw,hw'⟩ := G.plane a b hab
  rw [pk_eq hv i] at hw
  have he : t*u = s := mul_div_cancel₀ _ (hv.ne_zero b)
  have ht : t ∈ other k x a := in_other k x hab
  have ht' : Transcendental L t := tr hv (by simp [b,right])
  have hs : Transcendental (other k x a) u := by
    intro h
    have hm : IsAlgebraic (other k x a) t := isAlgebraic_algebraMap (⟨_,ht⟩ : other k x a)
    apply tr hv (s := {a}ᶜ) (i := a) (by simp)
    change IsAlgebraic (other k x a) s
    rw [← he]
    exact hm.mul h
  have hl : L ≤ other k x b := mono k (Set.image_mono (by simp [a,b,left,right]))
  refine ⟨{
    H := IntermediateField.adjoin E (L : Set Ω)
    D := L
    fieldD := inferInstance
    R := U
    S := W
    L := other k x b
    t := t
    tr := tr hv (by simp)
    φ := bi L u t
    inj := bi_inj (pk_le k x a b) ht ht' hs
    mem := retract_mem hl (in_other k x hab.symm) he
    first := ?_
    second := ?_
  }, F.base b,fun z hz ↦ ⟨IntermediateField.subset_adjoin E _ hz,hu.1 hz,hw.1 hz⟩,
    hu',hw'⟩
  · rw [left_eq he]
    exact hu.2
  · rw [right_eq he]
    exact hw.2

lemma tail (F : Chart k E x) (z : Ω) : ∀ᶠ i in atTop, z ∈ fieldAt k x i := by
  obtain ⟨s,hs,hz⟩ := finite_support F.independent (F.alg z)
  have hl : Function.Injective (left I) := by simp [Function.Injective,left]
  have hr : Function.Injective (right I) := by simp [Function.Injective,right]
  obtain ⟨m,hm⟩ := ((hs.preimage hl.injOn).union (hs.preimage hr.injOn)).bddAbove
  refine eventually_atTop.mpr ⟨m+1, fun i hi ↦ mono k (Set.image_mono ?_) hz⟩
  intro j hj he
  rcases (show j = left I i ∨ j = right I i from he) with rfl|rfl
  · exact (Nat.not_le.mpr hi) (hm (Or.inl hj))
  · exact (Nat.not_le.mpr hi) (hm (Or.inr hj))

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open MvPolynomial PencilCurve Radicals Charts Filter
variable {k E Ω I : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {x : Axis I → Ω}

lemma fix_roots [IsAlgClosed k] [IsAlgClosed Ω] (F : Chart k E x) : RootsFixed E Ω := by
  intro σ z p hp hz
  have h : z ∈ algebraicClosure k Ω := by
    apply mem_algebraicClosure_iff.mpr
    exact (IsIntegral.of_pow hp.pos (hz.symm ▸ (isIntegral_one (R := k) (B := Ω)))).isAlgebraic
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff k Ω).mpr inferInstance] at h
  obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp h
  obtain ⟨e,he⟩ := IntermediateField.mem_bot.mp (F.const c)
  rw [← he,σ.commutes]

lemma prim (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ w : ℕ → k, ∀ n, n = 2 ∨ n = 3 → IsPrimitiveRoot (w n) n := by
  have h (n : ℕ) : ∃ a : k, n = 2 ∨ n = 3 → IsPrimitiveRoot a n := by
    by_cases hn : n = 2 ∨ n = 3
    · have : NeZero n := ⟨by omega⟩
      obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
      exact ⟨a,fun _ ↦ ha⟩
    exact ⟨0,fun h ↦ (hn h).elim⟩
  exact Classical.axiomOfChoice h

lemma support (F : Chart k E x) (z : Ω) : {j | z ∉ other k x (mark j)}.Finite := by
  obtain ⟨s,hs,hz⟩ := finite_support F.independent (F.alg z)
  have hm : Function.Injective (mark (I := I)) := Sum.inl_injective
  refine (hs.preimage hm.injOn).subset ?_
  intro j h
  by_contra hn
  change mark j ∉ s at hn
  exact h (mono k (Set.image_mono (fun i hi he ↦ hn ((show i = mark j from he) ▸ hi))) hz)

def used (J : Set I) : Set (Axis I) := mark '' J ∪ Set.range (left I) ∪ Set.range (right I)

lemma depends (F : Chart k E x) (z : Ω) :
    z ∈ hull k (x '' used {j | z ∉ other k x (mark j)}) := by
  apply omit_many F.independent (F.alg z)
  rintro (j|i|i) h
  · by_contra hn
    exact h (Or.inl (Or.inl ⟨j,hn,rfl⟩))
  · exact (h (Or.inl (Or.inr ⟨i,rfl⟩))).elim
  · exact (h (Or.inr ⟨i,rfl⟩)).elim

lemma used_count [Countable k] (x : Axis I → Ω) {J : Set I} (hj : J.Finite) :
    Countable (hull k (x '' used J)) :=
  small ((((hj.countable.image _).union (Set.countable_range _)).union
    (Set.countable_range _)).image _)

lemma sparse [Countable k] (A : Atlas E Ω) {x : Axis A.I → Ω} (F : Chart k E x)
    (hc : ∀ j : A.I, A.C j = other k x (mark j))
    (J : Set A.I) : Countable {i // A.region i = J} := by
  by_cases h : J.Finite
  · have : Countable J := Set.countable_coe_iff.mpr h.countable
    have : Countable (hull k (x '' used J)) := used_count x h
    have hm (i : A.Task) (hi : A.region i = J) :
        A.variableOf i ∈ hull k (x '' used J) := by
      rw [← hi]
      have he : A.region i = {j | A.variableOf i ∉ other k x (mark j)} := by
        ext j
        exact not_congr (by rw [hc])
      rw [he]
      exact depends F _
    let g (i : {i // A.region i = J}) : J × (hull k (x '' used J)) :=
      (⟨A.label i.val,(Set.ext_iff.mp i.2 _).mp (A.primary i.val)⟩,⟨_,hm i.val i.2⟩)
    apply Function.Injective.countable (f := g)
    intro i j he
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.val) he)
      (congrArg (fun z ↦ z.2.val) he)))
  · have : IsEmpty {i // A.region i = J} := ⟨fun i ↦ h ((show A.region i.val = J from i.2) ▸ A.support (A.variableOf i.val))⟩
    infer_instance

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open MvPolynomial PencilCurve Radicals Charts Filter
variable {k E Ω I : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {x : Axis I → Ω}

structure Schedule (E Ω I : Type u) [Field E] [Field Ω] [Algebra E Ω] where
  p : I → ℕ
  τ : I → Gal(Ω/E)
  pr (j : I) : p j = 2 ∨ p j = 3
  cover (q : ℕ) : q = 2 ∨ q = 3 → ∀ (σ : Gal(Ω/E)) (a b : ℕ → Ω),
    ∃ j, p j = q ∧ ∀ i, τ j (a i) = σ (a i) ∧ τ j (b i) = σ (b i)

structure Design (k E : Type u) [Field k] [Field E] [Algebra k Ω] [Algebra E Ω]
    (x : Axis I → Ω) extends Schedule E Ω I where
  F : Chart k E x
  G : Chart k E (changeAt x)
  r : I → Ω
  root (j : I) : r j ^ p j = x (mark j)
  w : ℕ → k
  prim (q : ℕ) : q = 2 ∨ q = 3 → IsPrimitiveRoot (w q) q

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω]

lemma design_exists [IsGalois E Ω] [CharZero Ω] [Infinite (Axis I)]
    (S : Schedule E Ω I) (H : Frame k E x) : Nonempty (Design k E x) := by
  obtain ⟨F⟩ := H.chart
  obtain ⟨G⟩ := H.change.chart
  obtain ⟨w,hw⟩ := prim k
  choose r hr using fun j ↦ IsAlgClosed.exists_pow_nat_eq (x (mark j))
    (show 0 < S.p j by have := S.pr j; omega)
  exact ⟨⟨S,F,G,r,hr,w,hw⟩⟩

def vec (x : Axis I → Ω) : ℕ → Axis I → Ω
  | 2 => x
  | _ => changeAt x

namespace Design

variable (B : Design k E x)

def chart : (p : ℕ) → Chart k E (vec x p)
  | 0 => B.G
  | 1 => B.G
  | 2 => B.F
  | _ + 3 => B.G

lemma vec_mark (x : Axis I → Ω) (p : ℕ) (j : I) : vec x p (mark j) = x (mark j) := by
  unfold vec
  split <;> rfl

lemma vec_other (hv : AlgebraicIndependent k x) (p : ℕ) (j : I) :
    other k (vec x p) (mark j) = other k x (mark j) := by
  unfold vec
  split
  · rfl
  · exact other_eq hv j

lemma degree (j : I) : 1 < B.p j := by have := B.pr j; omega

abbrev atlas : Atlas E Ω where
  I := I
  p := B.p
  P := fun j ↦ (B.chart (B.p j)).P (B.τ j)
  C := fun j ↦ other k x (mark j)
  r := B.r
  w := fun q ↦ algebraMap k Ω (B.w q)
  R := fun j ↦ (B.chart (B.p j)).R (B.τ j)
  fixed := fix_roots B.F
  pr := B.pr
  base := fun j ↦ by rw [B.root]; exact B.F.base _
  base_w := fun q ↦ B.F.const _
  prim := fun q h ↦ (B.prim _ h).map_of_injective (algebraMap k Ω).injective
  variable_mem := fun j ↦ by
    rw [B.root]
    exact miss B.F.independent (by simp)
  motion := fun j ↦ by
    rw [← vec_other B.F.independent (B.p j) j]
    exact (B.chart (B.p j)).motion (B.τ j) _ (B.degree j) _ ((B.root j).trans
      (vec_mark _ _ _).symm)
  support := support B.F


lemma rings (p : ℕ) (σ : Gal(Ω/E)) : (B.chart p).R σ =
    if p = 2 then B.F.R σ else B.G.R σ := by
  rcases p with _ | _ | _ | p <;> rfl

lemma geometry : Nonempty B.atlas.Geometry := by
  choose J hJ ht hr hs using paired B.F B.G
  refine ⟨{
    B := fun q ↦ (B.chart q).B
    J := J
    τ := B.τ
    clear := fun q _ ↦ (B.chart q).clear
    rational := fun q _ ↦ (B.chart q).rational
    normB := fun q _ ↦ (B.chart q).normB
    normR := fun j ↦ (B.chart (B.p j)).normR _
    loc := fun j ↦ (B.chart (B.p j)).loc _
    incl := fun j ↦ (B.chart (B.p j)).incl _
    unit := fun j ↦ (B.chart (B.p j)).unit _
    detect := fun j ↦ (B.chart (B.p j)).detect _
    other := fun j ↦ (B.chart (B.p j)).fresh _
    tail_mem := fun z ↦ (tail B.F z).mono (fun i h ↦ (ht i _ h).1)
    tail_reg := ?_
    coords := hJ
    cover := B.cover
    regular := ?_
  }⟩
  · intro q z
    refine (tail B.F z).mono fun i h ↦ ?_
    unfold branch
    split
    · exact (ht i _ h).2.1
    · exact (ht i _ h).2.2
  · intro j z hz i
    change z ∈ (B.chart (B.p j)).R (B.τ j) at hz
    change B.τ j z ∈ branch (J i) (B.p j)
    rw [B.rings] at hz
    unfold branch
    split
    · exact hr i _ _ (by simpa [*] using hz)
    · exact hs i _ _ (by simpa [*] using hz)

lemma grid [Countable k] : Nonempty (B.atlas.Grid k (Axis I) (Label (Axis I) k)) := by
  refine ⟨{
    v := vec x
    independent := fun p ↦ (B.chart p).independent
    alg := fun p z ↦ (mem_hull k).mp ((B.chart p).alg z)
    mark := mark
    sheet := fun p ↦ (B.chart p).book
    face := face mark
    valid := fun _ _ ↦ rfl
    clean := clean mark
    finite := few_dirty mark
    sparse := sparse B.atlas (x := x) B.F (fun _ ↦ rfl)
    loc := fun j ↦ (B.chart (B.p j)).L (B.τ j)
    loc_eq := ?_
    loc_unit := fun j ↦ (B.chart (B.p j)).loc_unit _
    constant := fun p ↦ ⟨B.w p,rfl⟩
    coeff := fun _ a ↦ coeff _ a
    pure := fun _ _ _ hn h ↦ power k hn h
    outside := ?_
    essential := ?_
    point := fun p ↦ (B.chart p).point
    local_unit := fun p ↦ (B.chart p).local_unit
    unit_coord := ?_
    unit_const := ?_
    valuation := fun p ↦ (B.chart p).valuation
    center := ?_
    move := ?_
  }⟩
  · intro j z
    change z ∈ ((B.chart (B.p j)).L (B.τ j)).R.toSubring ↔ _
    rw [Chart.loc_eq]
  · intro j h hn
    change B.r h ^ B.p h ∈ other k x (mark j)
    rw [B.root]
    exact in_other k x (fun e ↦ hn (Sum.inl.inj e))
  · intro p j z hz ha
    change z ∉ other k x (mark j) at hz
    rw [← vec_other B.F.independent p j] at hz
    apply hz
    apply (mem_hull k).mpr
    rw [Set.image_eq_range]
    exact ha
  · intro p d hd D h j
    change D.Away (B.r j ^ B.p j)
    rw [B.root, ← vec_mark x p j]
    exact (B.chart p).unit_coord d D h _ (hd j)
  · intro p d D h j hj z hz hn
    apply (B.chart p).unit_const d D h (mark j) hj z _ hn
    rw [vec_other B.F.independent]
    exact hz
  · intro p j hp
    subst p
    exact (B.chart (B.p j)).center (B.τ j)
  · intro p d D h j hj hp hl
    subst p
    have H := (B.chart (B.p j)).move d D h (mark j) hj (B.τ j) hl _ (B.degree j)
    rw [vec_other B.F.independent] at H
    exact H

include B in
theorem finish [CharZero Ω] [Countable k] [IsGalois E Ω] :
    NoMinimum.{u} := by
  obtain ⟨M⟩ := B.geometry
  obtain ⟨G⟩ := B.grid
  exact Atlas.Grid.disproof M G

end Design

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open MvPolynomial PencilCurve Radicals Charts Filter
variable {k E Ω I : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {x : Axis I → Ω}

open Cardinal
abbrev Copy := ULift.{u} ℝ
abbrev Marks := Copy.{u} ⊕ Copy.{u}

lemma marks_le : Cardinal.mk (Axis Marks.{u}) ≤ 𝔠 := by
  unfold Axis Marks Copy
  simp only [mk_sum, mk_uLift,mk_real, mk_nat, lift_id, lift_continuum,
    lift_aleph0, continuum_add_self, aleph0_add_aleph0]
  exact (add_le_add le_rfl aleph0_le_continuum).trans_eq continuum_add_self

lemma seq_le (h : Cardinal.mk Ω ≤ 𝔠) : Cardinal.mk (ℕ → Ω) ≤ 𝔠 := by
  rw [mk_arrow, mk_nat, lift_aleph0]
  exact (power_le_power_right (show Cardinal.lift (Cardinal.mk Ω) ≤ 𝔠 from
    (lift_le.mpr h).trans_eq lift_continuum)).trans_eq continuum_power_aleph0

lemma prod_le {α β : Type u} (ha : Cardinal.mk α ≤ 𝔠) (hb : Cardinal.mk β ≤ 𝔠) :
    Cardinal.mk (α × β) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' ha hb).trans_eq continuum_mul_self

lemma schedule (h : Cardinal.mk Ω ≤ 𝔠) : Nonempty (Schedule E Ω Marks.{u}) := by
  classical
  let Z := (ℕ → Ω) × (ℕ → Ω)
  let Realizes (t : Z × Z) (σ : Gal(Ω/E)) :=
    ∀ i, σ (t.1.1 i) = t.2.1 i ∧ σ (t.1.2 i) = t.2.2 i
  let T := {t : Z × Z // ∃ σ, Realizes t σ}
  have ht : Cardinal.mk T ≤ Cardinal.mk Copy.{u} := by
    rw [show Cardinal.mk Copy.{u} = 𝔠 by rw [mk_uLift,mk_real,lift_continuum]]
    have hz : Cardinal.mk Z ≤ 𝔠 := prod_le (seq_le h) (seq_le h)
    exact (mk_subtype_le _).trans (prod_le hz hz)
  obtain ⟨f⟩ := (Cardinal.le_def T Copy.{u}).mp ht
  let ψ (t : T) := t.2.choose
  let τ := Function.extend f ψ (fun _ ↦ 1)
  refine ⟨⟨Sum.elim (fun _ ↦ 2) (fun _ ↦ 3),Sum.elim τ τ,?_,?_⟩⟩
  · rintro (i|i)
    · exact Or.inl rfl
    · exact Or.inr rfl
  intro q hq σ a b
  let t : T := ⟨((a,b),(σ ∘ a, σ ∘ b)),σ,fun _ ↦ ⟨rfl,rfl⟩⟩
  have he : Realizes t.val (τ (f t)) := by
    unfold τ
    rw [f.injective.extend_apply]
    exact t.2.choose_spec
  rcases hq with rfl|rfl
  · exact ⟨Sum.inl (f t),rfl,he⟩
  · exact ⟨Sum.inr (f t),rfl,he⟩

abbrev RationalField (k : Type u) [Field k] := FractionRing (MvPolynomial (Axis Marks.{u}) k)

lemma omega_le (k : Type u) [Field k] [Countable k] :
    Cardinal.mk (AlgebraicClosure (RationalField k)) ≤ 𝔠 := by
  apply (Algebra.IsAlgebraic.cardinalMk_le_max (RationalField k) _).trans
  refine max_le ?_ aleph0_le_continuum
  rw [FractionRing.cardinalMk]
  exact MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le (mk_le_aleph0.trans aleph0_le_continuum) marks_le) aleph0_le_continuum)

end OMA.MO390918.Coordinate

namespace OMA.MO390918.Coordinate

open MvPolynomial PencilCurve Radicals Charts Filter
variable {k E Ω I : Type u} [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]
    {x : Axis I → Ω}

lemma canonical_frame {ι : Type u} [Algebra (MvPolynomial ι k) E]
    [IsFractionRing (MvPolynomial ι k) E]
    (h : ∀ c : k, algebraMap k Ω c = algebraMap E Ω (algebraMap (MvPolynomial ι k) E (C c))) :
    ∃ v : ι → Ω, Frame k E v := by
  let φ := (algebraMap E Ω).comp (algebraMap (MvPolynomial ι k) E)
  let v (i : ι) := φ (X i)
  have e : (aeval v (R := k)).toRingHom = φ := by
    apply ringHom_ext
    · intro c
      exact (aeval_C v c).trans (h c)
    · intro i
      exact aeval_X v i
  refine ⟨v, ?_, fun i ↦ IntermediateField.algebraMap_mem _ _, ?_, ?_⟩
  · change Function.Injective (aeval v (R := k)).toRingHom
    rw [e]
    exact (algebraMap E Ω).injective.comp (IsFractionRing.injective _ _)
  · intro c
    rw [h]
    exact IntermediateField.algebraMap_mem _ _
  · intro M hc hm y
    have hf (f : MvPolynomial ι k) : φ f ∈ M := by
      rw [← e]
      exact mv_mem M.toSubring hc hm _
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) y
    rw [map_div₀]
    exact M.div_mem (hf a) (hf b)

lemma from_field (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    (E Ω : Type u) [Field E] [Field Ω] [Algebra E Ω]
    [CharZero Ω] [IsAlgClosed Ω] [IsGalois E Ω]
    [Algebra (MvPolynomial (Axis Marks.{u}) k) E]
    [IsFractionRing (MvPolynomial (Axis Marks.{u}) k) E]
    (h : Cardinal.mk Ω ≤ Cardinal.continuum) :
    NoMinimum.{u} := by
  let φ := (algebraMap E Ω).comp (algebraMap (MvPolynomial (Axis Marks.{u}) k) E)
  letI : Algebra k Ω := (φ.comp C).toAlgebra
  obtain ⟨v,F⟩ := canonical_frame (k := k) (E := E) (Ω := Ω) (ι := Axis Marks.{u}) (fun _ ↦ rfl)
  obtain ⟨S⟩ := schedule (E := E) h
  obtain ⟨B⟩ := design_exists S F
  exact B.finish

lemma counter (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Countable k] :
    NoMinimum.{u} := by
  let E := RationalField k
  let Ω := AlgebraicClosure E
  exact from_field k E Ω (omega_le k)

lemma counterexample : NoMinimum.{u} := by
  let k := AlgebraicClosure (ULift.{u} ℚ)
  have : CharZero (ULift.{u} ℚ) := ULift.ringEquiv.toRingHom.charZero
  have : Countable k := Mo389220.algebraic_countable (K := ULift.{u} ℚ)
  exact counter k

end OMA.MO390918.Coordinate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390918.main) := by
  exact OMA.MO390918.Coordinate.counterexample

end
