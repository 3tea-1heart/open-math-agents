import OMAReductions.R_arxiv_2008_00573_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2008_00573_R3_H2_R1_H2_R1_H1

open Finset OMA.S_arxiv_2008_00573

structure Plan (A V F : Type) where
  p : A → A
  q : A → A
  v : A → V
  f : A → F
  p_inv : Function.Involutive p
  q_inv : Function.Involutive q
  p_ne : ∀ x, p x ≠ x
  q_ne : ∀ x, q x ≠ x
  commute : ∀ x, p (q x) = q (p x)
  diag_ne : ∀ x, p (q x) ≠ x
  vp : ∀ x, v (p x) = v x
  fq : ∀ x, f (q x) = f x
  connV : ∀ u : A → Bool, (∀ x, u (p x) = u x) →
    (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
    ∀ x y, v x = v y → u x = u y
  connF : ∀ u : A → Bool, (∀ x, u (q x) = u x) →
    (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
    ∀ x y, f x = f y → u x = u y
  conn : ∀ u : A → Bool, (∀ x y, v x = v y → u x = u y) →
    (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y

def Plan.EvenCorners {A V F : Type} [Fintype A] [DecidableEq V] [DecidableEq F]
    (P : Plan A V F) : Prop :=
  ∀ c : V × F, Even (univ.filter (fun x => (P.v x, P.f x) = c)).card
structure Input (n m : ℕ) where
  e : ℕ
  d : Fin n → ℕ
  t : Fin m → ℕ
  ds : ∑ i, d i = 2 * e
  ts : ∑ j, t j = 2 * e

def Input.Witness {n m : ℕ} (X : Input n m) : Prop :=
  ∃ P : Plan (Fin (4 * X.e)) (Fin n) (Fin m),
    P.EvenCorners ∧
    (∀ i, (univ.filter (fun x => P.v x = i)).card = 2 * X.d i) ∧
    (∀ j, (univ.filter (fun x => P.f x = j)).card = 2 * X.t j) ∧
    ∃ x, (P.v (P.p (P.q x)), P.f (P.p (P.q x))) = (P.v x, P.f x)


abbrev Square := Bool × Bool

def Plan.relabel {A B V F : Type} (P : Plan A V F) (i : A ≃ B) : Plan B V F where
  p x := i (P.p (i.symm x))
  q x := i (P.q (i.symm x))
  v x := P.v (i.symm x)
  f x := P.f (i.symm x)
  p_inv x := by simp only [i.symm_apply_apply, P.p_inv (i.symm x), i.apply_symm_apply]
  q_inv x := by simp only [i.symm_apply_apply, P.q_inv (i.symm x), i.apply_symm_apply]
  p_ne x h := P.p_ne _ (by simpa using congrArg i.symm h)
  q_ne x h := P.q_ne _ (by simpa using congrArg i.symm h)
  commute x := by simp [P.commute]
  diag_ne x h := P.diag_ne _ (by simpa using congrArg i.symm h)
  vp x := by simp [P.vp]
  fq x := by simp [P.fq]
  connV u hu hc x y h := by
    have h' := P.connV (u ∘ i) (fun z => by simpa using hu (i z))
      (fun z w h => by apply hc (i z) (i w); simpa using h) _ _ h
    simpa using h'
  connF u hu hc x y h := by
    have h' := P.connF (u ∘ i) (fun z => by simpa using hu (i z))
      (fun z w h => by apply hc (i z) (i w); simpa using h) _ _ h
    simpa using h'
  conn u hv hf x y := by
    have h := P.conn (u ∘ i)
      (fun z w h => by apply hv (i z) (i w); simpa using h)
      (fun z w h => by apply hf (i z) (i w); simpa using h)
      (i.symm x) (i.symm y)
    simpa using h

theorem card_relabel {A B L : Type} [Fintype A] [Fintype B] [DecidableEq L]
    (g : A → L) (i : A ≃ B) (c : L) :
    (univ.filter (fun x : B => g (i.symm x) = c)).card =
    (univ.filter (fun x : A => g x = c)).card := by
  apply Finset.card_bij (fun x _ => i.symm x)
  · intro x hx
    simpa using hx
  · intro x _ y _ h
    exact i.symm.injective h
  · intro x hx
    exact ⟨i x, by simpa using hx, i.symm_apply_apply x⟩

abbrev Stub {V : Type} (a : V → ℕ) := Σ i : V, Fin (a i)

theorem card_stub_label {V : Type} [Fintype V] [DecidableEq V] (a : V → ℕ) (v : V) :
    (univ.filter (fun x : Stub a => x.1 = v)).card = a v := by
  let eqv : {x : Stub a // x.1 = v} ≃ Fin (a v) :=
    { toFun := fun x => x.property ▸ x.val.2
      invFun := fun x => ⟨⟨v, x⟩, rfl⟩
      left_inv := by rintro ⟨⟨i, x⟩, h⟩; change i = v at h; subst i; rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fin]

theorem card_label_subset {A V : Type} [Fintype A] [DecidableEq V]
    (g : A → V) (s : Finset V) :
    (univ.filter fun x => g x ∈ s).card =
      ∑ i ∈ s, (univ.filter fun x => g x = i).card :=
  (sum_card_fiberwise_eq_card_filter univ s g).symm

theorem pad_sums {V : Type} (d d' a : V → ℕ) (s : Finset V)
    (h : ∀ i, d i = d' i + 2 * a i) :
    (∑ i ∈ s, d i) = (∑ i ∈ s, d' i) + 2 * (∑ i ∈ s, a i) := by
  simp_rw [h, sum_add_distrib, mul_sum]

-- Each stub requires one loop. Hall matches vertex and face stubs at existing corners.
theorem match_stubs {n m : ℕ} {X Y : Input n m} (hcmp : (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
      (∑ i ∈ I, Y.d i) ≤ (∑ j ∈ J, Y.t j) →
      (∑ i ∈ I, X.d i) + (∑ j ∈ J, Y.t j) ≤
        (∑ j ∈ J, X.t j) + (∑ i ∈ I, Y.d i)))
    (P : Plan (Fin (4 * Y.e)) (Fin n) (Fin m))
    (hd : ∀ i, (univ.filter fun x => P.v x = i).card = 2 * Y.d i)
    (ht : ∀ j, (univ.filter fun x => P.f x = j).card = 2 * Y.t j)
    (a : Fin n → ℕ) (b : Fin m → ℕ)
    (ha : ∀ i, X.d i = Y.d i + 2 * a i)
    (hb : ∀ j, X.t j = Y.t j + 2 * b j) :
    ∃ M : Stub a ≃ Stub b, ∀ x, ∃ z, P.v z = x.1 ∧ P.f z = (M x).1 := by
  classical
  let r (x : Stub a) (y : Stub b) := ∃ z, P.v z = x.1 ∧ P.f z = y.1
  have hall : ∀ s : Finset (Stub a),
      s.card ≤ (univ.filter fun y => ∃ x ∈ s, r x y).card := by
    intro s
    let I := s.image Sigma.fst
    let J := (univ : Finset (Fin m)).filter
      fun j => ∃ z, P.v z ∈ I ∧ P.f z = j
    have hflags : (univ.filter fun z => P.v z ∈ I) ⊆ (univ.filter fun z => P.f z ∈ J) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_univ _, z, (mem_filter.mp hz).2, rfl⟩⟩
    have hsmall := card_le_card hflags
    simp_rw [card_label_subset, hd, ht, ← mul_sum] at hsmall
    have hsmall' : (∑ i ∈ I, Y.d i) ≤ (∑ j ∈ J, Y.t j) := by omega
    have hgap := hcmp I J hsmall'
    rw [pad_sums _ _ _ I ha, pad_sums _ _ _ J hb] at hgap
    have hstubs : (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) := by omega
    have hsub : s ⊆ univ.filter (fun x : Stub a => x.1 ∈ I) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem Sigma.fst hx⟩
    have hnbr : (univ.filter fun y => ∃ x ∈ s, r x y) =
        (univ.filter fun y : Stub b => y.1 ∈ J) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, J, I, r, mem_image]
      constructor
      · rintro ⟨x, hx, z, hz, hf⟩
        exact ⟨z, ⟨x, hx, hz.symm⟩, hf⟩
      · rintro ⟨z, ⟨x, hx, hz⟩, hf⟩
        exact ⟨x, hx, z, hz.symm, hf⟩
    have hs := card_le_card hsub
    simp only [card_label_subset, card_stub_label] at hs
    rw [hnbr, card_label_subset]
    simpa only [card_stub_label] using hs.trans hstubs
  obtain ⟨f, hfi, hfr⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  have hA := pad_sums _ _ _ univ ha
  have hB := pad_sums _ _ _ univ hb
  rw [X.ds, Y.ds] at hA
  rw [X.ts, Y.ts] at hB
  have eq : Fintype.card (Stub a) = Fintype.card (Stub b) := by
    simp only [Stub, Fintype.card_sigma, Fintype.card_fin]
    omega
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, eq⟩
  exact ⟨Equiv.ofBijective f bij, hfr⟩

def Plan.addLoops {A K V F : Type} (P : Plan A V F) (a : K → A) : Plan (A ⊕ (K × Square)) V F where
  p := Sum.map P.p (fun s => (s.1, s.2.1, !s.2.2))
  q := Sum.map P.q (fun s => (s.1, !s.2.1, s.2.2))
  v := Sum.elim P.v (fun s => P.v (a s.1))
  f := Sum.elim P.f (fun s => P.f (a s.1))
  p_inv x := by cases x with
    | inl x => simpa using P.p_inv x
    | inr x => simp
  q_inv x := by cases x with
    | inl x => simpa using P.q_inv x
    | inr x => simp
  p_ne x := by
    cases x with
    | inl x => simpa using P.p_ne x
    | inr s => rcases s with ⟨k, b, c⟩; cases c <;> simp
  q_ne x := by
    cases x with
    | inl x => simpa using P.q_ne x
    | inr s => rcases s with ⟨k, b, c⟩; cases b <;> simp
  commute x := by cases x <;> simp [P.commute]
  diag_ne x := by
    cases x with
    | inl x => simpa using P.diag_ne x
    | inr s => rcases s with ⟨k, b, c⟩; cases b <;> simp
  vp x := by cases x <;> simp [P.vp]
  fq x := by cases x <;> simp [P.fq]
  connV u hu hc x y hxy := by
    let r : A ⊕ (K × Square) → A := Sum.elim id (fun s => a s.1)
    have hr (z : A ⊕ (K × Square)) : u z = u (.inl (r z)) := by
      cases z with
      | inl _ => rfl
      | inr _ => exact hc _ _ rfl
    rw [hr x, hr y]
    apply P.connV (u ∘ Sum.inl) (fun z => hu (.inl z))
      (fun z w h => hc (.inl z) (.inl w) h)
    have he (z : A ⊕ (K × Square)) :
        P.v (r z) = Sum.elim P.v (fun s : K × Square => P.v (a s.1)) z := by cases z <;> rfl
    rwa [he, he]
  connF u hu hc x y hxy := by
    let r : A ⊕ (K × Square) → A := Sum.elim id (fun s => a s.1)
    have hr (z : A ⊕ (K × Square)) : u z = u (.inl (r z)) := by
      cases z with
      | inl _ => rfl
      | inr _ => exact hc _ _ rfl
    rw [hr x, hr y]
    apply P.connF (u ∘ Sum.inl) (fun z => hu (.inl z))
      (fun z w h => hc (.inl z) (.inl w) h)
    have he (z : A ⊕ (K × Square)) :
        P.f (r z) = Sum.elim P.f (fun s : K × Square => P.f (a s.1)) z := by cases z <;> rfl
    rwa [he, he]
  conn u hv hf x y := by
    let r : A ⊕ (K × Square) → A := Sum.elim id (fun s => a s.1)
    have hr (z : A ⊕ (K × Square)) : u z = u (.inl (r z)) := by
      cases z with
      | inl _ => rfl
      | inr _ => exact hv _ _ rfl
    rw [hr x, hr y]
    exact P.conn (u ∘ Sum.inl)
      (fun z w h => hv (.inl z) (.inl w) h)
      (fun z w h => hf (.inl z) (.inl w) h) _ _


theorem card_addLoops_label {A K L : Type} [Fintype A] [Fintype K] [DecidableEq L]
    (g : A → L) (c : K → L) (y : L) :
    (univ.filter (fun x : A ⊕ (K × Square) => Sum.elim g (fun s => c s.1) x = y)).card =
    (univ.filter (fun x => g x = y)).card + 4 * (univ.filter (fun x => c x = y)).card := by
  let l := univ.filter (fun x => g x = y)
  let r := (univ.filter (fun x => c x = y)).product (univ : Finset Square)
  have h : (univ.filter (fun x : A ⊕ (K × Square) =>
      Sum.elim g (fun s => c s.1) x = y)) = l.disjSum r := by
    ext x
    cases x <;> simp [l, r]
  simp [h, l, r, Square, Nat.mul_comm]

theorem card_label_equiv {A B L : Type} [Fintype A] [Fintype B] [DecidableEq L]
    (g : B → L) (i : A ≃ B) (c : L) :
    (univ.filter (fun x : A => g (i x) = c)).card =
    (univ.filter (fun x : B => g x = c)).card :=
  card_relabel g i.symm c

theorem Input.pad {n m : ℕ} {X Y : Input n m} (hcmp : (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
      (∑ i ∈ I, Y.d i) ≤ (∑ j ∈ J, Y.t j) →
      (∑ i ∈ I, X.d i) + (∑ j ∈ J, Y.t j) ≤
        (∑ j ∈ J, X.t j) + (∑ i ∈ I, Y.d i)))
    (hvd : ∀ i, Y.d i ≤ X.d i ∧ Even (X.d i - Y.d i))
    (hfd : ∀ j, Y.t j ≤ X.t j ∧ Even (X.t j - Y.t j))
    (hY : Y.Witness) : X.Witness := by
  classical
  obtain ⟨P, he, hd, ht, x, hx⟩ := hY
  let a i := (X.d i - Y.d i) / 2
  let b j := (X.t j - Y.t j) / 2
  have ha (i) : X.d i = Y.d i + 2 * a i := by
    obtain ⟨hle, j, hj⟩ := hvd i
    dsimp [a]
    omega
  have hb (j) : X.t j = Y.t j + 2 * b j := by
    obtain ⟨hle, i, hi⟩ := hfd j
    dsimp [b]
    omega
  obtain ⟨M, hm⟩ := match_stubs hcmp P hd ht a b ha hb
  choose c hc using hm
  have hs := pad_sums _ _ _ univ ha
  rw [X.ds, Y.ds] at hs
  let Q := Plan.addLoops P c
  let i : Fin (4 * Y.e) ⊕ (Stub a × Square) ≃ Fin (4 * X.e) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Stub, Square,
        Fintype.card_sigma, Fintype.card_bool]
      omega)
  refine ⟨Plan.relabel Q i, ?_, ?_, ?_, ?_⟩
  · intro l
    let g z := (P.v z, P.f z)
    change Even (univ.filter (fun z => (Q.v (i.symm z), Q.f (i.symm z)) = l)).card
    rw [card_relabel (fun z => (Q.v z, Q.f z)) i]
    have eq (z : Fin (4 * Y.e) ⊕ (Stub a × Square)) :
        (Q.v z, Q.f z) = Sum.elim g (fun s => g (c s.1)) z := by
      cases z <;> rfl
    simp_rw [eq]
    rw [card_addLoops_label g (fun k => g (c k)) l]
    exact (he l).add ⟨2 * (univ.filter (fun k => g (c k) = l)).card, by omega⟩
  · intro v
    change (univ.filter (fun z => Q.v (i.symm z) = v)).card = _
    rw [card_relabel Q.v i]
    change (univ.filter (fun z => Sum.elim P.v (fun s : Stub a × Square => P.v (c s.1)) z = v)).card = _
    rw [card_addLoops_label P.v (fun k => P.v (c k)) v]
    simp_rw [fun k => (hc k).1]
    rw [card_stub_label, hd, ha]
    omega
  · intro f
    change (univ.filter (fun z => Q.f (i.symm z) = f)).card = _
    rw [card_relabel Q.f i]
    change (univ.filter (fun z => Sum.elim P.f (fun s : Stub a × Square => P.f (c s.1)) z = f)).card = _
    rw [card_addLoops_label P.f (fun k => P.f (c k)) f]
    simp_rw [fun k => (hc k).2]
    rw [card_label_equiv Sigma.fst M, card_stub_label, ht, hb]
    omega
  · exact ⟨i (.inl x), by simpa [Plan.relabel, Q, Plan.addLoops] using hx⟩

theorem extend_witness : OMA.R_arxiv_2008_00573_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_arxiv_2008_00573_R3_H2_R1_H2_R1.H1
  intro n m
  dsimp only
  intro k e a d b t has hbs hds hts hvd hfd hcmp hsmall
  obtain ⟨p, q, v, f, hp, hq, hm, hl, hv, hf, he, hc, hg, hx⟩ := hsmall
  let Y : Input n m := ⟨k, a, b, has, hbs⟩
  let X : Input n m := ⟨e, d, t, hds, hts⟩
  let P : Plan (Flag k) (Fin n) (Fin m) :=
    ⟨p, q, v, f, hp, hq, fun z => (hm z).1, fun z => (hm z).2.1,
      fun z => (hm z).2.2.1, fun z => (hm z).2.2.2, fun z => (hl z).1,
      fun z => (hl z).2, fun u hu h => (hc u h).1 hu,
      fun u hu h => (hc u h).2 hu, hg⟩
  have hy : Y.Witness := ⟨P, he, hv, hf, hx⟩
  obtain ⟨Q, qe, qv, qf, qx⟩ := Input.pad (X := X) hcmp hvd hfd hy
  exact ⟨Q.p, Q.q, Q.v, Q.f, Q.p_inv, Q.q_inv,
    fun z => ⟨Q.p_ne z, Q.q_ne z, Q.commute z, Q.diag_ne z⟩,
    fun z => ⟨Q.vp z, Q.fq z⟩, qv, qf, qe,
    fun u h => ⟨fun hu => Q.connV u hu h, fun hu => Q.connF u hu h⟩, Q.conn, qx⟩

end OMA.P_arxiv_2008_00573_R3_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H2_R1_H2_R1.H1 :=
  OMA.P_arxiv_2008_00573_R3_H2_R1_H2_R1_H1.extend_witness
