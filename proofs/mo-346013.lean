import OMAStatements.S_mo_346013

namespace OMA.S_mo_346013.Proof

open OMA.S_mo_346013

/-! ### Part 1: Classical First-Order Logic in `L_∈` -/

lemma consEnv_liftRen {α : Type} (ρ : Nat → α) (x : α) (f : Nat → Nat) :
    (fun n => consEnv ρ x (liftRen f n)) = consEnv (fun k => ρ (f k)) x := by
  funext n; cases n <;> rfl

lemma consEnv_inst {α : Type} (ρ : Nat → α) (k : Nat) :
    (fun n => ρ (inst0 k n)) = consEnv ρ (ρ k) := by
  funext n; cases n <;> rfl

lemma Sat_ren (M : SetStruct) (φ : Formula) (ρ : Nat → M.Dom) (f : Nat → Nat) :
    Sat M ρ (ren f φ) ↔ Sat M (fun n => ρ (f n)) φ := by
  induction φ generalizing ρ f <;> simp [Sat, ren, *, consEnv_liftRen]

lemma part1_deduction (Γ : Formula → Prop) (φ ψ : Formula)
    (hclosed : ren shift1 φ = φ) (hprov : Provable (addAxiom Γ φ) ψ) :
    Provable Γ (Formula.imp φ ψ) := by
  have w : ∀ {χ}, Provable Γ χ → Provable Γ (Formula.imp φ χ) := .mp (.k _ _)
  induction hprov with
  | ax h => exact h.elim (fun h => w (.ax h)) fun h => h ▸ .mp (.mp (.s _ _ _) (.k _ _)) (.k _ φ)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.s _ _ _) ih1) ih2
  | gen _ ih =>
    have h := Provable.all_vac (Γ := Γ) φ
    rw [hclosed] at h
    exact .mp (.mp (.s _ _ _) (w (.mp (.all_dist _ _) (.gen ih)))) h
  | _ => exact w (by open Provable in solve_by_elim [k, s, dn, all_inst, all_dist, all_vac, eq_refl, eq_symm, eq_trans, eq_mem_left, eq_mem_right])

lemma part1_reductio (Γ : Formula → Prop) (σ : Formula)
    (hclosed : ren shift1 σ = σ) (hincons : ¬ IsConsistent (addAxiom Γ (neg σ))) :
    Provable Γ σ :=
  .mp (.dn σ) (part1_deduction Γ (neg σ) .bot (congrArg neg hclosed)
    (Classical.byContradiction hincons))

/-! ### Part 2: `Δ_0`-Absoluteness and Set-Model Satisfaction Absoluteness -/

lemma consEnv_comp {α β : Type} (f : α → β) (ρ : Nat → α) (x : α) :
    (fun n => f (consEnv ρ x n)) = consEnv (fun n => f (ρ n)) (f x) := by
  funext n; cases n <;> rfl

/-! ### Part 3: Concrete Levy Collapse `Col(ω, X)` (Zero AC) -/

lemma ext_func {X : Type} {p : ColCond X} {n : Nat} {x : X} (h : ∀ a, (n, a) ∉ p.val) :
    IsFunc ((n, x) :: p.val) := fun m a b _ _ => by
  have := p.func m a b
  grind

/-! ### Part 4: Cohen Forcing Semantics & Soundness of Classical FOL -/

variable {P : Poset} (I : ForcingInterp P)

lemma regClose_map2 {A B C : P.Cond → Prop} {p : P.Cond}
    (hm : ∀ a b, P.le b a → A a → A b) (h : ∀ r, A r → B r → C r)
    (ha : regClose P A p) (hb : regClose P B p) : regClose P C p := by
  unfold regClose at *; grind [Poset.le_trans]

lemma part4_mono (φ : Formula) :
    ∀ (p q : P.Cond) (ρ : Nat → I.Dom), P.le q p → Forces I p ρ φ → Forces I q ρ φ := by
  intro p q ρ hq
  induction φ generalizing ρ <;> grind [Forces, regClose, Poset.le_trans]

lemma part4_dn (φ : Formula) (p : P.Cond) (ρ : Nat → I.Dom) :
    Forces I p ρ (neg (neg φ)) ↔ Forces I p ρ φ := by
  refine ⟨?_, fun h q hq hn => hn q (P.le_refl q) (part4_mono I φ p q ρ hq h)⟩
  induction φ generalizing p ρ with
  | mem | eq => exact fun h q hq hn => h q hq fun r hr ha => ha r (P.le_refl r) fun s hs => hn s (P.le_trans _ _ _ hs hr)
  | bot => exact fun h => h p (P.le_refl p) fun _ _ => id
  | imp φ ψ _ ih => exact fun h q hq hφ => ih _ _ fun r hr hn => h r (P.le_trans _ _ _ hr hq) fun s hs hf => hn s hs (hf s (P.le_refl s) (part4_mono I φ q s ρ (P.le_trans _ _ _ hs hr) hφ))
  | all _ ih => exact fun h x => ih _ _ fun q hq hn => h q hq fun r hr ha => hn r hr (ha x)

lemma Forces_ren (φ : Formula) (p : P.Cond) (ρ : Nat → I.Dom)
    (f : Nat → Nat) : Forces I p ρ (ren f φ) ↔ Forces I p (fun n => ρ (f n)) φ := by
  induction φ generalizing p ρ f <;> simp [Forces, ren, *, consEnv_liftRen]

lemma part4_soundness (Γ : Formula → Prop) (φ : Formula)
    (hprov : Provable Γ φ) (hΓ : ForcesTheory I Γ) :
    ∀ (p : P.Cond) (ρ : Nat → I.Dom), Forces I p ρ φ := by
  induction hprov with
  | ax h => exact hΓ _ h
  | k => exact fun _ _ q _ h r hr _ => part4_mono I _ q r _ hr h
  | s => exact fun _ _ _ _ h1 r hr h2 s hs h => h1 s (P.le_trans _ _ _ hs hr) h s (P.le_refl s) (h2 s hs h)
  | dn => exact fun _ _ _ _ => (part4_dn ..).mp
  | mp _ _ ih1 ih2 => exact fun p ρ => ih1 p ρ p (P.le_refl p) (ih2 p ρ)
  | eq_refl => exact fun _ _ q _ h => h q (P.le_refl q) (I.eq_refl q _)
  | eq_symm => exact fun _ _ _ _ h => regClose_map2 (fun _ _ => I.eq_mono) (fun _ h _ => I.eq_symm h) h h
  | eq_trans => exact fun _ _ _ _ h _ hr => regClose_map2 (fun _ _ => I.eq_mono) (fun _ => I.eq_trans) (part4_mono I _ _ _ _ hr h)
  | eq_mem_left => exact fun _ _ _ _ h _ hr => regClose_map2 (fun _ _ => I.eq_mono) (fun _ => I.eq_mem_left) (part4_mono I _ _ _ _ hr h)
  | eq_mem_right => exact fun _ _ _ _ h _ hr => regClose_map2 (fun _ _ => I.eq_mono) (fun _ => I.eq_mem_right) (part4_mono I _ _ _ _ hr h)
  | _ => intro p ρ; simp_all [Forces, Forces_ren, consEnv_inst, consEnv, shift1]

end OMA.S_mo_346013.Proof

/-! ### Part 5 and assembly: MO-346013 Transfer Theorem & Concrete Witnesses -/

theorem OMA.solution : type_of% @OMA.S_mo_346013.main :=
  open OMA.S_mo_346013 in
  ⟨⟨fun Γ φ hprov M hM => by
      induction hprov with
      | ax h => exact hM _ h
      | _ => intro ρ; simp_all [Sat, neg, Proof.Sat_ren, Proof.consEnv_inst, consEnv, shift1],
    Proof.part1_deduction,
    Proof.part1_reductio⟩,
   ⟨fun e φ h => by
      induction h with
      | ball k _ ih =>
        intro ρ
        simp only [Sat, ih, Proof.consEnv_comp]
        refine ⟨fun h y hy => ?_, fun h x hx => h _ ((e.mem_iff _ _).mp hx)⟩
        obtain ⟨x, rfl⟩ := e.downward (ρ k) y hy
        exact h x ((e.mem_iff _ _).mpr hy)
      | _ => intro; simp [Sat, *, e.mem_iff, Function.Injective.eq_iff fun _ _ => e.inj _ _],
    fun e φ => by
      induction φ with
      | all _ ih =>
        intro ρ
        simp only [Sat, ih, Proof.consEnv_comp]
        exact ⟨fun h y => e.right_inv y ▸ h (e.invFun y), fun h x => h _⟩
      | _ => intro; simp [Sat, *, e.mem_iff, (Function.LeftInverse.injective e.left_inv).eq_iff]⟩,
   ⟨fun X x p => ⟨⟨((p.val.map Prod.fst).max?.getD 0 + 1, x) :: p.val, Proof.ext_func fun _ h =>
        Nat.not_succ_le_self _ (List.le_max?_getD_of_mem (List.mem_map_of_mem (f := Prod.fst) h))⟩,
        fun _ => .tail _, _, .head _⟩,
    fun X ⟨x⟩ n p => Classical.byCases (fun h => ⟨p, fun _ => id, h⟩) fun h =>
      ⟨⟨(n, x) :: p.val, Proof.ext_func fun a ha => h ⟨a, ha⟩⟩, fun _ => .tail _, x, .head _⟩,
    fun X G hG hran => ⟨fun n x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩ =>
        let ⟨r, _, hrp, hrq⟩ := hG.compat p q hp hq
        r.func n x y (hrp _ hpx) (hrq _ hqy),
      fun x => let ⟨p, hp, n, h⟩ := hran x; ⟨n, p, hp, h⟩⟩⟩,
   ⟨Proof.part4_mono,
    Proof.part4_dn,
    fun _ _ _ => id,
    Proof.part4_soundness⟩,
   ⟨fun ZF τ _ I hτ hZF h =>
      h (Poset.top _) (fun _ => I.base) _ (Poset.le_refl _ _) (Proof.part4_soundness I ZF τ hτ hZF _ _),
    fun ZF σ τ hclosed hτ hrefl => Proof.part1_reductio ZF σ hclosed fun h =>
      let ⟨_, I, hZF, hneg⟩ := hrefl h
      hneg (Poset.top _) (fun _ => I.base) _ (Poset.le_refl _ _) (Proof.part4_soundness I ZF τ hτ hZF _ _),
    ⟨⟨⟨fun b => (cond b 1 0 : Fin 3),
        fun x y h => (by cases x <;> cases y <;> first | rfl | cases h),
        fun x y => by cases x <;> cases y <;> simp [bool2Struct, fin3Struct],
        fun a y hy => ⟨false, Fin.ext (by revert hy; cases a <;> simp [fin3Struct] <;> omega)⟩⟩⟩,
      ⟨⟨Unit, (), fun _ _ _ => True, fun _ _ _ => False, fun _ => id, fun _ => id, fun _ _ => trivial, id,
        fun _ => id, fun _ => id, fun _ => id⟩⟩⟩⟩⟩
