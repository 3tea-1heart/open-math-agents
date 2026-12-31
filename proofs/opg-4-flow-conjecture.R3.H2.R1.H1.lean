import OMAReductions.R_opg_4_flow_conjecture_R3_H2_R1

open Finset OMA.S_opg_4_flow_conjecture

namespace Opg4FlowSmall

/-- A finite loopless cubic multigraph with no 1-edge cut. -/
structure MGraph where
  V : Type
  E : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finE : Fintype E]
  [decE : DecidableEq E]
  src : E → V
  tgt : E → V
  loopless : ∀ e, src e ≠ tgt e
  cubic : ∀ v, (Finset.univ.filter fun e => src e = v ∨ tgt e = v).card = 3
  no1cut : ∀ S : Finset V,
    (Finset.univ.filter fun e => (src e ∈ S ∧ tgt e ∉ S) ∨ (tgt e ∈ S ∧ src e ∉ S)).card ≠ 1

private instance (M : MGraph) : Fintype M.V := M.finV
private instance (M : MGraph) : DecidableEq M.V := M.decV
private instance (M : MGraph) : Fintype M.E := M.finE
private instance (M : MGraph) : DecidableEq M.E := M.decE

def Inc (M : MGraph) (v : M.V) (e : M.E) : Prop :=
  M.src e = v ∨ M.tgt e = v

def Ends (M : MGraph) (e : M.E) (u w : M.V) : Prop :=
  (M.src e = u ∧ M.tgt e = w) ∨ (M.src e = w ∧ M.tgt e = u)

def MAdj (M : MGraph) (u w : M.V) : Prop :=
  ∃ e : M.E, Ends M e u w

def IsSimple (M : MGraph) : Prop :=
  ∀ e₁ e₂ : M.E, Ends M e₁ (M.src e₂) (M.tgt e₂) → e₁ = e₂

def NoTriangle (M : MGraph) : Prop :=
  ∀ a b c : M.V, MAdj M a b → MAdj M b c → ¬ MAdj M c a

def NoFourCycle (M : MGraph) : Prop :=
  ∀ a b c d : M.V, a ≠ c → b ≠ d →
    MAdj M a b → MAdj M b c → MAdj M c d → ¬ MAdj M d a

def Is3Color (M : MGraph) (c : M.E → Fin 3) : Prop :=
  ∀ e₁ e₂ : M.E, e₁ ≠ e₂ → (∃ v, Inc M v e₁ ∧ Inc M v e₂) → c e₁ ≠ c e₂

noncomputable def cut (M : MGraph) (S : Finset M.V) : Finset M.E := by
  classical
  exact Finset.univ.filter fun e => (M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.tgt e ∈ S ∧ M.src e ∉ S)

lemma no1cut_cut (M : MGraph) (S : Finset M.V) : (cut M S).card ≠ 1 := by
  have h : cut M S = Finset.univ.filter fun e =>
      (M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.tgt e ∈ S ∧ M.src e ∉ S) := by
    ext e; simp [cut]
  rw [h]
  exact M.no1cut S

lemma mem_cut (M : MGraph) (S : Finset M.V) (e : M.E) :
    e ∈ cut M S ↔ (M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.tgt e ∈ S ∧ M.src e ∉ S) := by
  classical
  simp [cut]

lemma cut_compl (M : MGraph) (S : Finset M.V) : cut M Sᶜ = cut M S := by
  classical
  ext e
  simp only [mem_cut, Finset.mem_compl]
  tauto

lemma Ends.symm {M : MGraph} {e : M.E} {u w : M.V} (h : Ends M e u w) : Ends M e w u :=
  h.elim Or.inr Or.inl

lemma Ends.ne {M : MGraph} {e : M.E} {u w : M.V} (h : Ends M e u w) : u ≠ w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact M.loopless e
  · exact (M.loopless e).symm

lemma Ends.inc_left {M : MGraph} {e : M.E} {u w : M.V} (h : Ends M e u w) : Inc M u e := by
  rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma Ends.inc_right {M : MGraph} {e : M.E} {u w : M.V} (h : Ends M e u w) : Inc M w e :=
  h.symm.inc_left

lemma Ends.other_eq {M : MGraph} {e : M.E} {u w z : M.V}
    (h : Ends M e u w) (hz : Inc M z e) : z = u ∨ z = w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl <;> tauto

lemma MAdj.symm {M : MGraph} {u w : M.V} (h : MAdj M u w) : MAdj M w u := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

lemma MAdj.ne {M : MGraph} {u w : M.V} (h : MAdj M u w) : u ≠ w := by
  obtain ⟨e, he⟩ := h
  exact he.ne

lemma fin3_other_two (k : Fin 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by
  fin_cases k <;> decide

lemma fin3_third {a b : Fin 3} (h : a ≠ b) : -(a + b) ≠ a ∧ -(a + b) ≠ b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma incident_three (M : MGraph) (v : M.V) :
    ∃ e₁ e₂ e₃ : M.E, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      ∀ e, Inc M v e ↔ e = e₁ ∨ e = e₂ ∨ e = e₃ := by
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp (M.cubic v)
  refine ⟨e₁, e₂, e₃, h12, h13, h23, fun e => ?_⟩
  have hm : e ∈ Finset.univ.filter (fun e => M.src e = v ∨ M.tgt e = v) ↔
      e ∈ ({e₁, e₂, e₃} : Finset M.E) := by rw [hset]
  simpa [Inc] using hm

lemma third_incident (M : MGraph) (v : M.V) (e₁ e₂ : M.E) (h12 : e₁ ≠ e₂)
    (h1 : Inc M v e₁) (h2 : Inc M v e₂) :
    ∃ e₃ : M.E, Inc M v e₃ ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧
      ∀ e, Inc M v e → e = e₁ ∨ e = e₂ ∨ e = e₃ := by
  obtain ⟨f₁, f₂, f₃, hf12, hf13, hf23, hinc⟩ := incident_three M v
  rcases (hinc e₁).mp h1 with rfl | rfl | rfl <;>
    rcases (hinc e₂).mp h2 with rfl | rfl | rfl
  · exact absurd rfl h12
  · exact ⟨f₃, (hinc f₃).mpr (Or.inr (Or.inr rfl)), hf13.symm, hf23.symm,
      fun e he => (hinc e).mp he⟩
  · exact ⟨f₂, (hinc f₂).mpr (Or.inr (Or.inl rfl)), hf12.symm, hf23,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
  · exact ⟨f₃, (hinc f₃).mpr (Or.inr (Or.inr rfl)), hf23.symm, hf13.symm,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
  · exact absurd rfl h12
  · exact ⟨f₁, (hinc f₁).mpr (Or.inl rfl), hf12, hf13,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩
  · exact ⟨f₂, (hinc f₂).mpr (Or.inr (Or.inl rfl)), hf23, hf12.symm,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl⟩
  · exact ⟨f₁, (hinc f₁).mpr (Or.inl rfl), hf13, hf12,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl⟩
  · exact absurd rfl h12

lemma Ends.ne_of_not_mem {M : MGraph} {e₁ e₂ : M.E} {u w z : M.V}
    (h1 : Ends M e₁ u w) (h2 : Inc M z e₂) (hzu : z ≠ u) (hzw : z ≠ w) : e₁ ≠ e₂ := by
  intro h; subst h; rcases h1.other_eq h2 with rfl | rfl; exact hzu rfl; exact hzw rfl

lemma mem_cut_of_inc_not_mem {M : MGraph} {R : Finset M.V} {v : M.V} {e : M.E}
    (hv : v ∉ R) (hinc : Inc M v e) (hnot : ¬ (M.src e ∉ R ∧ M.tgt e ∉ R)) :
    e ∈ cut M R := by
  rw [mem_cut]
  rcases hinc with rfl | rfl
  · exact Or.inr ⟨by_contra fun ht => hnot ⟨hv, ht⟩, hv⟩
  · exact Or.inl ⟨by_contra fun hs => hnot ⟨hs, hv⟩, hv⟩

lemma IsSimple.eq_of_ends {M : MGraph} (hs : IsSimple M) {e₁ e₂ : M.E} {u w : M.V}
    (h1 : Ends M e₁ u w) (h2 : Ends M e₂ u w) : e₁ = e₂ := by
  apply hs e₁ e₂
  rcases h2 with ⟨h2s, h2t⟩ | ⟨h2s, h2t⟩
  · rw [h2s, h2t]; exact h1
  · rw [h2s, h2t]; exact h1.symm

lemma nbr3_of_simple (M : MGraph) (hsimple : IsSimple M) (v : M.V) :
    ∃ u₁ u₂ u₃ : M.V, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      MAdj M v u₁ ∧ MAdj M v u₂ ∧ MAdj M v u₃ ∧
      ∀ w, MAdj M v w → w = u₁ ∨ w = u₂ ∨ w = u₃ := by
  classical
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩ := incident_three M v
  let other (e : M.E) : M.V := if M.src e = v then M.tgt e else M.src e
  have hends : ∀ e, Inc M v e → Ends M e v (other e) := fun e he => by
    dsimp only [other]; rcases he with h | h
    · left; simp [h]
    · right; have hne : M.src e ≠ v := fun h' => M.loopless e (h'.trans h.symm); simp [h, hne]
  have he1 := hends e₁ ((hinc e₁).mpr (Or.inl rfl))
  have he2 := hends e₂ ((hinc e₂).mpr (Or.inr (Or.inl rfl)))
  have he3 := hends e₃ ((hinc e₃).mpr (Or.inr (Or.inr rfl)))
  have hu12 : other e₁ ≠ other e₂ := fun h => h12 (hsimple.eq_of_ends (h ▸ he1) he2)
  have hu13 : other e₁ ≠ other e₃ := fun h => h13 (hsimple.eq_of_ends (h ▸ he1) he3)
  have hu23 : other e₂ ≠ other e₃ := fun h => h23 (hsimple.eq_of_ends (h ▸ he2) he3)
  refine ⟨other e₁, other e₂, other e₃, hu12, hu13, hu23, ⟨e₁, he1⟩, ⟨e₂, he2⟩, ⟨e₃, he3⟩, ?_⟩
  rintro w ⟨e, he⟩
  rcases (hinc e).mp he.inc_left with rfl | rfl | rfl
  · rcases he1.other_eq he.inc_right with rfl | rfl
    · exact absurd rfl he.ne
    · exact Or.inl rfl
  · rcases he2.other_eq he.inc_right with rfl | rfl
    · exact absurd rfl he.ne
    · exact Or.inr (Or.inl rfl)
  · rcases he3.other_eq he.inc_right with rfl | rfl
    · exact absurd rfl he.ne
    · exact Or.inr (Or.inr rfl)

lemma two_nbr_of_simple (M : MGraph) (hsimple : IsSimple M) (v₀ u : M.V) (hu : MAdj M v₀ u) :
    ∃ w₁ w₂ : M.V, w₁ ≠ w₂ ∧ w₁ ≠ v₀ ∧ w₂ ≠ v₀ ∧
      MAdj M u w₁ ∧ MAdj M u w₂ ∧ ∀ z, MAdj M u z → z = v₀ ∨ z = w₁ ∨ z = w₂ := by
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, hx1, hx2, hx3, hall⟩ := nbr3_of_simple M hsimple u
  rcases hall v₀ hu.symm with rfl | rfl | rfl
  · exact ⟨x₂, x₃, h23, h12.symm, h13.symm, hx2, hx3, hall⟩
  · exact ⟨x₁, x₃, h13, h12, h23.symm, hx1, hx3, fun z hz => by
      rcases hall z hz with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)⟩
  · exact ⟨x₁, x₂, h12, h13, h23, hx1, hx2, fun z hz => by
      rcases hall z hz with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl⟩

def tenVerts {M : MGraph} (v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32 : M.V) : Fin 10 → M.V
  | ⟨0, _⟩ => v₀
  | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂ | ⟨3, _⟩ => u₃
  | ⟨4, _⟩ => w11 | ⟨5, _⟩ => w12
  | ⟨6, _⟩ => w21 | ⟨7, _⟩ => w22
  | ⟨8, _⟩ => w31 | ⟨9, _⟩ => w32

lemma tenVerts_inj (M : MGraph) (hno3 : NoTriangle M) (hno4 : NoFourCycle M)
    (v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32 : M.V)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (ha1 : MAdj M v₀ u₁) (ha2 : MAdj M v₀ u₂) (ha3 : MAdj M v₀ u₃)
    (hw1 : w11 ≠ w12) (hw2 : w21 ≠ w22) (hw3 : w31 ≠ w32)
    (hw11_0 : w11 ≠ v₀) (hw12_0 : w12 ≠ v₀)
    (hw21_0 : w21 ≠ v₀) (hw22_0 : w22 ≠ v₀)
    (hw31_0 : w31 ≠ v₀) (hw32_0 : w32 ≠ v₀)
    (h11 : MAdj M u₁ w11) (h12 : MAdj M u₁ w12)
    (h21 : MAdj M u₂ w21) (h22 : MAdj M u₂ w22)
    (h31 : MAdj M u₃ w31) (h32 : MAdj M u₃ w32) :
    Function.Injective (tenVerts v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32) := by
  let u : Fin 3 → M.V
    | ⟨0, _⟩ => u₁ | ⟨1, _⟩ => u₂ | ⟨2, _⟩ => u₃
  let w : Fin 3 → Fin 2 → M.V
    | ⟨0, _⟩, ⟨0, _⟩ => w11 | ⟨0, _⟩, ⟨1, _⟩ => w12
    | ⟨1, _⟩, ⟨0, _⟩ => w21 | ⟨1, _⟩, ⟨1, _⟩ => w22
    | ⟨2, _⟩, ⟨0, _⟩ => w31 | ⟨2, _⟩, ⟨1, _⟩ => w32
  have hu_adj : ∀ p : Fin 3, MAdj M v₀ (u p) := by
    intro p; fin_cases p; exact ha1; exact ha2; exact ha3
  have hu_inj : Function.Injective u := by
    intro p q hpq; fin_cases p <;> fin_cases q <;> dsimp only [u] at hpq
    · rfl
    · exact absurd hpq hu12
    · exact absurd hpq hu13
    · exact absurd hpq.symm hu12
    · rfl
    · exact absurd hpq hu23
    · exact absurd hpq.symm hu13
    · exact absurd hpq.symm hu23
    · rfl
  have hw_adj : ∀ p c, MAdj M (u p) (w p c) := by
    intro p c; fin_cases p <;> fin_cases c
    exact h11; exact h12; exact h21; exact h22; exact h31; exact h32
  have hw_ne0 : ∀ p c, w p c ≠ v₀ := by
    intro p c; fin_cases p <;> fin_cases c
    exact hw11_0; exact hw12_0; exact hw21_0; exact hw22_0; exact hw31_0; exact hw32_0
  have hw_sib : ∀ p, w p 0 ≠ w p 1 := by
    intro p; fin_cases p; exact hw1; exact hw2; exact hw3
  have hne_wu : ∀ p q c, u p ≠ w q c := by
    intro p q c hEq
    by_cases hpq : p = q
    · subst hpq; exact (hw_adj p c).ne hEq
    · exact hno3 v₀ (u q) (u p) (hu_adj q) (hEq ▸ hw_adj q c) (hu_adj p).symm
  let eval : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 2) → M.V
    | Sum.inl () => v₀
    | Sum.inr (Sum.inl p) => u p
    | Sum.inr (Sum.inr (p, c)) => w p c
  have heval_inj : Function.Injective eval := by
    rintro (⟨⟩ | (p | ⟨p, c⟩)) (⟨⟩ | (q | ⟨q, d⟩)) h
    · rfl
    · exact absurd h (hu_adj q).ne
    · exact absurd h (hw_ne0 q d).symm
    · exact absurd h.symm (hu_adj p).ne
    · exact congrArg (Sum.inr ∘ Sum.inl) (hu_inj h)
    · exact absurd h (hne_wu p q d)
    · exact absurd h.symm (hw_ne0 p c).symm
    · exact absurd h.symm (hne_wu q p c)
    · dsimp only [eval] at h
      by_cases hpq : p = q
      · subst hpq
        have hcd : c = d := by
          fin_cases c <;> fin_cases d
          · rfl
          · exact absurd h (hw_sib p)
          · exact absurd h.symm (hw_sib p)
          · rfl
        subst hcd; rfl
      · exfalso
        exact hno4 v₀ (u p) (w p c) (u q) (hw_ne0 p c).symm (fun he => hpq (hu_inj he))
          (hu_adj p) (hw_adj p c) (h ▸ hw_adj q d).symm (hu_adj q).symm
  let tag : Fin 10 → Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 2)
    | ⟨0, _⟩ => Sum.inl ()
    | ⟨1, _⟩ => Sum.inr (Sum.inl 0) | ⟨2, _⟩ => Sum.inr (Sum.inl 1) | ⟨3, _⟩ => Sum.inr (Sum.inl 2)
    | ⟨4, _⟩ => Sum.inr (Sum.inr (0, 0)) | ⟨5, _⟩ => Sum.inr (Sum.inr (0, 1))
    | ⟨6, _⟩ => Sum.inr (Sum.inr (1, 0)) | ⟨7, _⟩ => Sum.inr (Sum.inr (1, 1))
    | ⟨8, _⟩ => Sum.inr (Sum.inr (2, 0)) | ⟨9, _⟩ => Sum.inr (Sum.inr (2, 1))
  have htag_inj : Function.Injective tag := by decide
  have hcomp : tenVerts v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32 = eval ∘ tag := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]
  exact heval_inj.comp htag_inj

/-- Handshaking modulo 2: if `|cut M S|` is even, then `|S|` is even. -/
lemma even_card_of_even_cut (M : MGraph) (S : Finset M.V) (hcut : Even (cut M S).card) :
    Even S.card := by
  classical
  have hsum1 : ∑ v ∈ S, (Finset.univ.filter fun e : M.E => M.src e = v ∨ M.tgt e = v).card =
      3 * S.card := by
    simp [M.cubic, mul_comm]
  have hsum2 : ∑ v ∈ S, (Finset.univ.filter fun e : M.E => M.src e = v ∨ M.tgt e = v).card =
      ∑ e : M.E, (S.filter fun v => M.src e = v ∨ M.tgt e = v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  let inner : Finset M.E := Finset.univ.filter fun e => M.src e ∈ S ∧ M.tgt e ∈ S
  have hterm : ∀ e : M.E,
      (S.filter fun v => M.src e = v ∨ M.tgt e = v).card =
        (if e ∈ cut M S then 1 else 0) + 2 * (if e ∈ inner then 1 else 0) := by
    intro e
    have hne : M.src e ≠ M.tgt e := M.loopless e
    by_cases hs : M.src e ∈ S <;> by_cases ht : M.tgt e ∈ S
    · have hf : S.filter (fun v => M.src e = v ∨ M.tgt e = v) = {M.src e, M.tgt e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩ <;> tauto
        · rintro (rfl | rfl) <;> simp [hs, ht]
      rw [hf, Finset.card_pair hne, if_neg (by simp [mem_cut, hs, ht]),
        if_pos (by simp [inner, hs, ht])]
    · have hf : S.filter (fun v => M.src e = v ∨ M.tgt e = v) = {M.src e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl⟩; rfl; exact absurd hv ht
        · rintro rfl; exact ⟨hs, Or.inl rfl⟩
      rw [hf, Finset.card_singleton, if_pos (by simp [mem_cut, hs, ht]),
        if_neg (by simp [inner, hs, ht])]
    · have hf : S.filter (fun v => M.src e = v ∨ M.tgt e = v) = {M.tgt e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, rfl | rfl⟩; exact absurd hv hs; rfl
        · rintro rfl; exact ⟨ht, Or.inr rfl⟩
      rw [hf, Finset.card_singleton, if_pos (by simp [mem_cut, hs, ht]),
        if_neg (by simp [inner, hs, ht])]
    · have hf : S.filter (fun v => M.src e = v ∨ M.tgt e = v) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hv (rfl | rfl) <;> contradiction
      rw [hf, Finset.card_empty, if_neg (by simp [mem_cut, hs, ht]),
        if_neg (by simp [inner, hs, ht])]
  have htot : 3 * S.card = (cut M S).card + 2 * inner.card := by
    rw [← hsum1, hsum2]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    norm_cast
  rcases hcut with ⟨k, hk⟩
  refine ⟨k + inner.card - S.card, ?_⟩
  omega

/-- Cardinality of `{v : α // v ∉ R}`. -/
lemma card_compl_subtype {α : Type} [Fintype α] [DecidableEq α] (R : Finset α) :
    Fintype.card {v : α // v ∉ R} = Fintype.card α - R.card := by
  classical
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun v : α => v ∉ R) = Finset.univ \ R := by
    ext v; simp
  rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Helper: delete a closed component `R` (`cut M R = ∅`) to obtain a smaller `MGraph`. -/
noncomputable def deleteComp (M : MGraph) (R : Finset M.V) (hcut : cut M R = ∅) : MGraph := by
  classical
  let V' := {v : M.V // v ∉ R}
  let E' := {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R}
  refine
    { V := V'
      E := E'
      src := fun e => ⟨M.src e.1, e.2.1⟩
      tgt := fun e => ⟨M.tgt e.1, e.2.2⟩
      loopless := fun e h => M.loopless e.1 (congrArg Subtype.val h)
      cubic := ?_
      no1cut := ?_ }
  · intro ⟨v, hv⟩
    have hbij : (Finset.univ.filter fun e : E' => (⟨M.src e.1, e.2.1⟩ : V') = ⟨v, hv⟩ ∨
          (⟨M.tgt e.1, e.2.2⟩ : V') = ⟨v, hv⟩).card =
        (Finset.univ.filter fun e : M.E => M.src e = v ∨ M.tgt e = v).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq] at he ⊢
        exact he
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hnotcut : e ∉ cut M R := by rw [hcut]; simp
        rw [mem_cut] at hnotcut
        have hboth : M.src e ∉ R ∧ M.tgt e ∉ R := by
          rcases he with rfl | rfl <;> tauto
        refine ⟨⟨e, hboth⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq]
        exact he
    rw [hbij, M.cubic v]
  · intro S'
    let S : Finset M.V := S'.image Subtype.val
    have hbij : (Finset.univ.filter fun e : E' =>
          ((⟨M.src e.1, e.2.1⟩ : V') ∈ S' ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ S') ∨
          ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ S' ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ S')).card =
        (cut M S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [mem_cut]
        have hiff : ∀ (x : V'), x.1 ∈ S ↔ x ∈ S' := fun x => by
          simp only [S, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
        rw [hiff ⟨M.src e.1, e.2.1⟩, hiff ⟨M.tgt e.1, e.2.2⟩]
        exact he
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rw [mem_cut] at he
        have hsub : ∀ v ∈ S, v ∉ R := by
          intro v hv; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hv; exact hw
        have hnotcut : e ∉ cut M R := by rw [hcut]; simp
        rw [mem_cut] at hnotcut
        have hboth : M.src e ∉ R ∧ M.tgt e ∉ R := by
          rcases he with ⟨hs, _⟩ | ⟨ht, _⟩
          · have := hsub _ hs; tauto
          · have := hsub _ ht; tauto
        refine ⟨⟨e, hboth⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hiff : ∀ (x : V'), x.1 ∈ S ↔ x ∈ S' := fun x => by
          simp only [S, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
        rw [← hiff ⟨M.src e, hboth.1⟩, ← hiff ⟨M.tgt e, hboth.2⟩]
        exact he
    rw [hbij]
    exact no1cut_cut M S

/-- Helper: replace a 2-cut block `R` (`cut M R = {e₁, e₂}` with external endpoints `x₁ ≠ x₂`)
by a single new edge between `x₁` and `x₂`. -/
noncomputable def replace2Cut (M : MGraph) (R : Finset M.V)
    (e₁ e₂ : M.E) (he12 : e₁ ≠ e₂) (x₁ x₂ : M.V) (hx1 : x₁ ∉ R) (hx2 : x₂ ∉ R)
    (hx12 : x₁ ≠ x₂)
    (hend1 : ∃ u₁ ∈ R, Ends M e₁ u₁ x₁)
    (hend2 : ∃ u₂ ∈ R, Ends M e₂ u₂ x₂)
    (hcut : cut M R = {e₁, e₂}) : MGraph := by
  classical
  let V' := {v : M.V // v ∉ R}
  let E0 := {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R}
  let E' := Option E0
  let src' : E' → V'
    | none => ⟨x₁, hx1⟩
    | some e => ⟨M.src e.1, e.2.1⟩
  let tgt' : E' → V'
    | none => ⟨x₂, hx2⟩
    | some e => ⟨M.tgt e.1, e.2.2⟩
  have he1_out : ∀ v, v ∉ R → (Inc M v e₁ ↔ v = x₁) := by
    intro v hv
    obtain ⟨u₁, hu₁, h1⟩ := hend1
    constructor
    · intro hinc; rcases h1.other_eq hinc with rfl | rfl
      · exact absurd hu₁ hv
      · rfl
    · rintro rfl; exact h1.inc_right
  have he2_out : ∀ v, v ∉ R → (Inc M v e₂ ↔ v = x₂) := by
    intro v hv
    obtain ⟨u₂, hu₂, h2⟩ := hend2
    constructor
    · intro hinc; rcases h2.other_eq hinc with rfl | rfl
      · exact absurd hu₂ hv
      · rfl
    · rintro rfl; exact h2.inc_right
  have he1_notE0 : ¬ (M.src e₁ ∉ R ∧ M.tgt e₁ ∉ R) := by
    obtain ⟨u₁, hu₁, h1⟩ := hend1
    rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
  have he2_notE0 : ¬ (M.src e₂ ∉ R ∧ M.tgt e₂ ∉ R) := by
    obtain ⟨u₂, hu₂, h2⟩ := hend2
    rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
  refine
    { V := V'
      E := E'
      src := src'
      tgt := tgt'
      loopless := ?_
      cubic := ?_
      no1cut := ?_ }
  · rintro (_ | e) h
    · exact hx12 (congrArg Subtype.val h)
    · exact M.loopless e.1 (congrArg Subtype.val h)
  · intro ⟨v, hv⟩
    have hbij : (Finset.univ.filter fun e : E' => src' e = ⟨v, hv⟩ ∨ tgt' e = ⟨v, hv⟩).card =
        (Finset.univ.filter fun e : M.E => M.src e = v ∨ M.tgt e = v).card := by
      let f : E' → M.E
        | none => if v = x₁ then e₁ else e₂
        | some e => e.1
      refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
      · rintro (_ | e) he
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          dsimp only [V', src', tgt', f] at he ⊢
          simp only [Subtype.mk.injEq] at he
          rcases he with rfl | rfl
          · simp only [↓reduceIte]; exact (he1_out x₁ hx1).mpr rfl
          · simp only [hx12.symm, ↓reduceIte]; exact (he2_out x₂ hx2).mpr rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          dsimp only [V', src', tgt', f] at he ⊢
          simp only [Subtype.mk.injEq] at he
          exact he
      · rintro (_ | a) ha (_ | b) hb hab
        · rfl
        · simp only [f] at hab
          split_ifs at hab
          · exact absurd (hab ▸ b.2) he1_notE0
          · exact absurd (hab ▸ b.2) he2_notE0
        · simp only [f] at hab
          split_ifs at hab
          · exact absurd (hab.symm ▸ a.2) he1_notE0
          · exact absurd (hab.symm ▸ a.2) he2_notE0
        · exact congrArg some (Subtype.ext hab)
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        by_cases hboth : M.src e ∉ R ∧ M.tgt e ∉ R
        · refine ⟨some ⟨e, hboth⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [V', src', tgt']
          simp only [Subtype.mk.injEq]
          exact he
        · have hecut : e ∈ cut M R := mem_cut_of_inc_not_mem hv he hboth
          rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hecut
          rcases hecut with rfl | rfl
          · have hvx : v = x₁ := (he1_out v hv).mp he
            refine ⟨none, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [V', src', tgt']
              simp only [hvx, true_or]
            · dsimp only [f]; simp [hvx]
          · have hvx : v = x₂ := (he2_out v hv).mp he
            refine ⟨none, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [V', src', tgt']
              simp only [hvx, or_true]
            · dsimp only [f]; simp [hvx, hx12.symm]
    rw [hbij, M.cubic v]
  · intro S'
    let S0 : Finset M.V := S'.image Subtype.val
    have hiff : ∀ (x : V'), x.1 ∈ S0 ↔ x ∈ S' := fun x => by
      simp only [S0, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    have hsub : ∀ v ∈ S0, v ∉ R := by
      intro v hv; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hv; exact hw
    let S : Finset M.V := if (⟨x₁, hx1⟩ : V') ∈ S' ∧ (⟨x₂, hx2⟩ : V') ∈ S' then S0 ∪ R else S0
    have hcard_eq : (Finset.univ.filter fun e : E' =>
          (src' e ∈ S' ∧ tgt' e ∉ S') ∨ (tgt' e ∈ S' ∧ src' e ∉ S')).card = (cut M S).card := by
      let f : E' → M.E
        | none => if (⟨x₁, hx1⟩ : V') ∈ S' then e₁ else e₂
        | some e => e.1
      have hS_out : ∀ (x : V'), x.1 ∈ S ↔ x ∈ S' := fun x => by
        dsimp only [S]; split_ifs
        · simp [Finset.mem_union, hiff x, x.2]
        · exact hiff x
      have hS_in : ∀ u ∈ R, u ∈ S ↔ ((⟨x₁, hx1⟩ : V') ∈ S' ∧ (⟨x₂, hx2⟩ : V') ∈ S') := by
        intro u hu
        dsimp only [S]; split_ifs with h
        · simp [Finset.mem_union, hu, h]
        · simp only [h, iff_false]
          intro huS0; exact hsub u huS0 hu
      refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
      · rintro (_ | e) he
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          dsimp only [src', tgt'] at he
          rw [mem_cut]
          rcases he with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · dsimp only [f]; rw [if_pos h1]
            obtain ⟨u₁, hu₁, hend⟩ := hend1
            have hu1S : u₁ ∉ S := fun hu => h2 ((hS_in u₁ hu₁).mp hu).2
            have hx1S : x₁ ∈ S := (hS_out ⟨x₁, hx1⟩).mpr h1
            rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · exact Or.inr ⟨ht ▸ hx1S, hs ▸ hu1S⟩
            · exact Or.inl ⟨hs ▸ hx1S, ht ▸ hu1S⟩
          · dsimp only [f]; rw [if_neg h1]
            obtain ⟨u₂, hu₂, hend⟩ := hend2
            have hu2S : u₂ ∉ S := fun hu => h1 ((hS_in u₂ hu₂).mp hu).1
            have hx2S : x₂ ∈ S := (hS_out ⟨x₂, hx2⟩).mpr h2
            rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · exact Or.inr ⟨ht ▸ hx2S, hs ▸ hu2S⟩
            · exact Or.inl ⟨hs ▸ hx2S, ht ▸ hu2S⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          dsimp only [src', tgt', f] at he ⊢
          rw [mem_cut, hS_out ⟨M.src e.1, e.2.1⟩, hS_out ⟨M.tgt e.1, e.2.2⟩]
          exact he
      · rintro (_ | a) _ (_ | b) _ hab
        · rfl
        · dsimp only [f] at hab; split_ifs at hab
          · exact absurd (hab ▸ b.2) he1_notE0
          · exact absurd (hab ▸ b.2) he2_notE0
        · dsimp only [f] at hab; split_ifs at hab
          · exact absurd (hab.symm ▸ a.2) he1_notE0
          · exact absurd (hab.symm ▸ a.2) he2_notE0
        · exact congrArg some (Subtype.ext hab)
      · intro e he
        rw [mem_cut] at he
        by_cases hboth : M.src e ∉ R ∧ M.tgt e ∉ R
        · refine ⟨some ⟨e, hboth⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [src', tgt']
          rw [← hS_out ⟨M.src e, hboth.1⟩, ← hS_out ⟨M.tgt e, hboth.2⟩]
          exact he
        · have hecut : e ∈ cut M R := by
            by_contra hnc
            rw [mem_cut] at hnc
            have hbothin : M.src e ∈ R ∧ M.tgt e ∈ R := by
              rw [not_and_or, not_not, not_not] at hboth
              rcases hboth with hs | ht
              · exact ⟨hs, by_contra fun hnt => hnc (Or.inl ⟨hs, hnt⟩)⟩
              · exact ⟨by_contra fun hns => hnc (Or.inr ⟨ht, hns⟩), ht⟩
            have hsS := hS_in (M.src e) hbothin.1
            have htS := hS_in (M.tgt e) hbothin.2
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 (htS.mpr (hsS.mp h1))
            · exact h2 (hsS.mpr (htS.mp h1))
          rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hecut
          rcases hecut with rfl | rfl
          · obtain ⟨u₁, hu₁, hend⟩ := hend1
            have huS := hS_in u₁ hu₁
            have hxS := hS_out ⟨x₁, hx1⟩
            have h12 : (⟨x₁, hx1⟩ : V') ∈ S' ∧ (⟨x₂, hx2⟩ : V') ∉ S' := by
              have hux : (u₁ ∈ S ∧ x₁ ∉ S) ∨ (x₁ ∈ S ∧ u₁ ∉ S) := by
                rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩
                · rwa [hs, ht] at he
                · rw [hs, ht] at he; exact he.symm
              rcases hux with ⟨hu, hx⟩ | ⟨hx, hu⟩
              · exact absurd (huS.mp hu).1 (fun h => hx (hxS.mpr h))
              · exact ⟨hxS.mp hx, fun h2 => hu (huS.mpr ⟨hxS.mp hx, h2⟩)⟩
            refine ⟨none, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [src', tgt']
              exact Or.inl h12
            · dsimp only [f]; rw [if_pos h12.1]
          · obtain ⟨u₂, hu₂, hend⟩ := hend2
            have huS := hS_in u₂ hu₂
            have hxS := hS_out ⟨x₂, hx2⟩
            have h12 : (⟨x₂, hx2⟩ : V') ∈ S' ∧ (⟨x₁, hx1⟩ : V') ∉ S' := by
              have hux : (u₂ ∈ S ∧ x₂ ∉ S) ∨ (x₂ ∈ S ∧ u₂ ∉ S) := by
                rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩
                · rwa [hs, ht] at he
                · rw [hs, ht] at he; exact he.symm
              rcases hux with ⟨hu, hx⟩ | ⟨hx, hu⟩
              · exact absurd (huS.mp hu).2 (fun h => hx (hxS.mpr h))
              · exact ⟨hxS.mp hx, fun h1 => hu (huS.mpr ⟨h1, hxS.mp hx⟩)⟩
            refine ⟨none, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [src', tgt']
              exact Or.inr h12
            · dsimp only [f]; rw [if_neg h12.2]
    rw [hcard_eq]
    exact no1cut_cut M S

/-- Helper: in any 2-cut block `R` with `cut M R = {e₁, e₂}`, the two external endpoints are distinct. -/
lemma external_ne_of_two_cut (M : MGraph) (R : Finset M.V)
    (e₁ e₂ : M.E) (he12 : e₁ ≠ e₂) (x₁ x₂ : M.V) (hx1 : x₁ ∉ R) (hx2 : x₂ ∉ R)
    (hend1 : ∃ u₁ ∈ R, Ends M e₁ u₁ x₁)
    (hend2 : ∃ u₂ ∈ R, Ends M e₂ u₂ x₂)
    (hcut : cut M R = {e₁, e₂}) : x₁ ≠ x₂ := by
  classical
  intro hEq
  subst hEq
  obtain ⟨u₁, hu₁, h1⟩ := hend1
  obtain ⟨u₂, hu₂, h2⟩ := hend2
  have he1_inc : Inc M x₁ e₁ := h1.inc_right
  have he2_inc : Inc M x₁ e₂ := h2.inc_right
  obtain ⟨e₃, he3_inc, he31, he32, hinc_x⟩ := third_incident M x₁ e₁ e₂ he12 he1_inc he2_inc
  have he3_notcut : e₃ ∉ cut M R := by rw [hcut]; simp [he31, he32]
  have hcut_ins : cut M (insert x₁ R) = {e₃} := by
    ext e
    rw [mem_cut, Finset.mem_singleton]
    constructor
    · intro h
      by_cases hx : Inc M x₁ e
      · rcases hinc_x e hx with rfl | rfl | rfl
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu₁] at h
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu₂] at h
        · rfl
      · have hecut : e ∈ cut M R := by
          rw [mem_cut]
          simp only [Inc, not_or] at hx
          simp only [Finset.mem_insert, hx.1, hx.2, false_or] at h
          exact h
        rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hecut
        rcases hecut with rfl | rfl
        · exact absurd he1_inc hx
        · exact absurd he2_inc hx
    · intro heq; rw [heq]
      rw [mem_cut] at he3_notcut
      have hne := M.loopless e₃
      rcases he3_inc with h3 | h3
      · have htR : M.tgt e₃ ∉ R := fun ht => he3_notcut (Or.inr ⟨ht, h3.symm ▸ hx1⟩)
        have htx : M.tgt e₃ ≠ x₁ := by rw [← h3]; exact hne.symm
        left; simp [h3, htR, htx]
      · have hsR : M.src e₃ ∉ R := fun hs => he3_notcut (Or.inl ⟨hs, h3.symm ▸ hx1⟩)
        have hsx : M.src e₃ ≠ x₁ := by rw [← h3]; exact hne
        right; simp [h3, hsR, hsx]
  exact no1cut_cut M (insert x₁ R) (by rw [hcut_ins, Finset.card_singleton])

/-- Helper: Case 1 (digon — two parallel edges between `u` and `v`). -/
lemma color_of_digon (M : MGraph) (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V →
    ∃ c', Is3Color M' c')
    (e₁ e₂ : M.E) (he12 : e₁ ≠ e₂) (u v : M.V) (h1 : Ends M e₁ u v) (h2 : Ends M e₂ u v) :
    ∃ c, Is3Color M c := by
  classical
  have huv : u ≠ v := h1.ne
  obtain ⟨eu, heu_inc, heu1, heu2, hu_all⟩ :=
    third_incident M u e₁ e₂ he12 h1.inc_left h2.inc_left
  let R : Finset M.V := {u, v}
  have hR_card : R.card = 2 := Finset.card_pair huv
  by_cases h3v : Inc M v eu
  · -- Subcase 1a: `{u, v}` is an isolated K_2^(3) component with edges `{e₁, e₂, eu}`!
    have hcut0 : cut M R = ∅ := by
      ext e
      simp only [mem_cut, Finset.notMem_empty, iff_false, R, Finset.mem_insert,
        Finset.mem_singleton]
      have hve : ∀ e, Inc M v e → e = e₁ ∨ e = e₂ ∨ e = eu := by
        have hsub : ({e₁, e₂, eu} : Finset M.E) ⊆ Finset.univ.filter (fun e => M.src e = v ∨ M.tgt e = v) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl | rfl
          · exact h1.inc_right
          · exact h2.inc_right
          · exact h3v
        have hcard3 : ({e₁, e₂, eu} : Finset M.E).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [he12, heu1.symm]),
            Finset.card_insert_of_notMem (by simp [heu2.symm]), Finset.card_singleton]
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [M.cubic v, hcard3])
        intro x hx
        have : x ∈ ({e₁, e₂, eu} : Finset M.E) := by rw [heq]; simpa [Inc] using hx
        simpa using this
      intro h
      rcases h with ⟨hs | hs, ht⟩ | ⟨ht | ht, hs⟩
      · rcases hu_all e (Or.inl hs) with rfl | rfl | rfl
        · rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ht
        · rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ht
        · rcases h3v with h' | h'
          · exact huv (hs.symm.trans h')
          · exact ht (Or.inr h')
      · rcases hve e (Or.inl hs) with rfl | rfl | rfl
        · rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ht
        · rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at ht
        · rcases heu_inc with h' | h'
          · exact huv (h'.symm.trans hs)
          · exact ht (Or.inl h')
      · rcases hu_all e (Or.inr ht) with rfl | rfl | rfl
        · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hs
        · rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hs
        · rcases h3v with h' | h'
          · exact hs (Or.inr h')
          · exact huv (ht.symm.trans h')
      · rcases hve e (Or.inr ht) with rfl | rfl | rfl
        · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hs
        · rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hs
        · rcases heu_inc with h' | h'
          · exact hs (Or.inl h')
          · exact huv (h'.symm.trans ht)
    let M' := deleteComp M R hcut0
    have hlt : Fintype.card M'.V < Fintype.card M.V := by
      change Fintype.card {w : M.V // w ∉ R} < Fintype.card M.V
      rw [card_compl_subtype R, hR_card]
      have hpos : 2 ≤ Fintype.card M.V := by
        calc 2 = R.card := hR_card.symm
          _ ≤ Fintype.card M.V := Finset.card_le_univ R
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ R ∧ M.tgt e ∉ R then c' ⟨e, h⟩
      else if e = e₁ then 0 else if e = e₂ then 1 else 2
    have hnot_in_R : ∀ e, (∃ w ∈ R, Inc M w e) → ¬ (M.src e ∉ R ∧ M.tgt e ∉ R) := by
      rintro e ⟨w, hw, hinc⟩; rcases hinc with rfl | rfl
      · exact fun h => h.1 hw
      · exact fun h => h.2 hw
    have hc1 : col e₁ = 0 := by
      simp only [col, dif_neg (hnot_in_R e₁ ⟨u, by simp [R], h1.inc_left⟩), ↓reduceIte]
    have hc2 : col e₂ = 1 := by
      simp only [col, dif_neg (hnot_in_R e₂ ⟨u, by simp [R], h2.inc_left⟩), he12.symm, ↓reduceIte]
    have hcu : col eu = 2 := by
      simp only [col, dif_neg (hnot_in_R eu ⟨u, by simp [R], heu_inc⟩), heu1, heu2, ↓reduceIte]
    refine ⟨col, ?_⟩
    intro a b hab ⟨w, hwa, hwb⟩
    by_cases hwR : w ∈ R
    · have ha : a = e₁ ∨ a = e₂ ∨ a = eu := by
        have hsub : ({e₁, e₂, eu} : Finset M.E) = Finset.univ.filter (fun e => M.src e = v ∨ M.tgt e = v) := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with rfl | rfl | rfl; exact h1.inc_right; exact h2.inc_right; exact h3v
          · rw [M.cubic v, Finset.card_insert_of_notMem (by simp [he12, heu1.symm]),
              Finset.card_insert_of_notMem (by simp [heu2.symm]), Finset.card_singleton]
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl
        · exact hu_all a hwa
        · have : a ∈ ({e₁, e₂, eu} : Finset M.E) := by rw [hsub]; simpa [Inc] using hwa
          simpa using this
      have hb : b = e₁ ∨ b = e₂ ∨ b = eu := by
        have hsub : ({e₁, e₂, eu} : Finset M.E) = Finset.univ.filter (fun e => M.src e = v ∨ M.tgt e = v) := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with rfl | rfl | rfl; exact h1.inc_right; exact h2.inc_right; exact h3v
          · rw [M.cubic v, Finset.card_insert_of_notMem (by simp [he12, heu1.symm]),
              Finset.card_insert_of_notMem (by simp [heu2.symm]), Finset.card_singleton]
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl
        · exact hu_all b hwb
        · have : b ∈ ({e₁, e₂, eu} : Finset M.E) := by rw [hsub]; simpa [Inc] using hwb
          simpa using this
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · rw [hc1, hc2]; decide
      · rw [hc1, hcu]; decide
      · rw [hc2, hc1]; decide
      · exact absurd rfl hab
      · rw [hc2, hcu]; decide
      · rw [hcu, hc1]; decide
      · rw [hcu, hc2]; decide
      · exact absurd rfl hab
    · have ha : M.src a ∉ R ∧ M.tgt a ∉ R := by
        have hnc : a ∉ cut M R := by rw [hcut0]; simp
        rw [mem_cut] at hnc; rcases hwa with rfl | rfl <;> tauto
      have hb : M.src b ∉ R ∧ M.tgt b ∉ R := by
        have hnc : b ∉ cut M R := by rw [hcut0]; simp
        rw [mem_cut] at hnc; rcases hwb with rfl | rfl <;> tauto
      simp only [col, dif_pos ha, dif_pos hb]
      refine hc' ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h)) ⟨⟨w, hwR⟩, ?_, ?_⟩
      · rcases hwa with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rcases hwb with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
  · -- Subcase 1b: `eu` leaves `R` to `x ∉ R`, and `v` has a distinct 3rd edge `ev` leaving `R` to `y ∉ R`!
    obtain ⟨ev, hev_inc, hev1, hev2, hv_all⟩ :=
      third_incident M v e₁ e₂ he12 h1.inc_right h2.inc_right
    have heuv : eu ≠ ev := fun h => h3v (h ▸ hev_inc)
    have hev_notu : ¬ Inc M u ev := fun h => by
      rcases hu_all ev h with rfl | rfl | rfl <;> contradiction
    let x : M.V := if M.src eu = u then M.tgt eu else M.src eu
    let y : M.V := if M.src ev = v then M.tgt ev else M.src ev
    have heu_ends : Ends M eu u x := by
      dsimp only [x]; rcases heu_inc with h | h
      · left; simp [h]
      · right; have hne : M.src eu ≠ u := fun h' => M.loopless eu (h'.trans h.symm); simp [h, hne]
    have hev_ends : Ends M ev v y := by
      dsimp only [y]; rcases hev_inc with h | h
      · left; simp [h]
      · right; have hne : M.src ev ≠ v := fun h' => M.loopless ev (h'.trans h.symm); simp [h, hne]
    have hxR : x ∉ R := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨heu_ends.ne.symm, fun h => h3v (h ▸ heu_ends.inc_right)⟩
    have hyR : y ∉ R := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hev_notu (h ▸ hev_ends.inc_right), hev_ends.ne.symm⟩
    have hcutR : cut M R = {eu, ev} := by
      ext e; simp only [mem_cut, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have hincR : Inc M u e ∨ Inc M v e := by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hincR with hu | hv
        · rcases hu_all e hu with rfl | rfl | rfl
          · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [R] at h
          · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [R] at h
          · exact Or.inl rfl
        · rcases hv_all e hv with rfl | rfl | rfl
          · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [R] at h
          · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [R] at h
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · rcases heu_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · left; exact ⟨by simp [R, hs], ht.symm ▸ hxR⟩
          · right; exact ⟨by simp [R, ht], hs.symm ▸ hxR⟩
        · rcases hev_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · left; exact ⟨by simp [R, hs], ht.symm ▸ hyR⟩
          · right; exact ⟨by simp [R, ht], hs.symm ▸ hyR⟩
    have hxy : x ≠ y := external_ne_of_two_cut M R eu ev heuv x y hxR hyR
      ⟨u, by simp [R], heu_ends⟩ ⟨v, by simp [R], hev_ends⟩ hcutR
    let M' := replace2Cut M R eu ev heuv x y hxR hyR hxy
      ⟨u, by simp [R], heu_ends⟩ ⟨v, by simp [R], hev_ends⟩ hcutR
    have hlt : Fintype.card M'.V < Fintype.card M.V := by
      change Fintype.card {w : M.V // w ∉ R} < Fintype.card M.V
      rw [card_compl_subtype R, hR_card]
      have hpos : 2 ≤ Fintype.card M.V := by
        calc 2 = R.card := hR_card.symm
          _ ≤ Fintype.card M.V := Finset.card_le_univ R
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let k0 : Fin 3 := c' none
    have hk := fin3_other_two k0
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ R ∧ M.tgt e ∉ R then c' (some ⟨e, h⟩)
      else if e = e₁ then k0 + 1
      else if e = e₂ then k0 + 2
      else k0
    have hnot_in_R : ∀ e, (∃ w ∈ R, Inc M w e) → ¬ (M.src e ∉ R ∧ M.tgt e ∉ R) := by
      rintro e ⟨w, hw, hinc⟩; rcases hinc with rfl | rfl
      · exact fun h => h.1 hw
      · exact fun h => h.2 hw
    have hc1 : col e₁ = k0 + 1 := by
      simp only [col, dif_neg (hnot_in_R e₁ ⟨u, by simp [R], h1.inc_left⟩), ↓reduceIte]
    have hc2 : col e₂ = k0 + 2 := by
      simp only [col, dif_neg (hnot_in_R e₂ ⟨u, by simp [R], h2.inc_left⟩), he12.symm, ↓reduceIte]
    have hcu : col eu = k0 := by
      simp only [col, dif_neg (hnot_in_R eu ⟨u, by simp [R], heu_inc⟩), heu1, heu2, ↓reduceIte]
    have hcv : col ev = k0 := by
      simp only [col, dif_neg (hnot_in_R ev ⟨v, by simp [R], hev_inc⟩), hev1, hev2, ↓reduceIte]
    refine ⟨col, ?_⟩
    intro a b hab ⟨w, hwa, hwb⟩
    by_cases hwR : w ∈ R
    · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · rcases hu_all a hwa with rfl | rfl | rfl <;> rcases hu_all b hwb with rfl | rfl | rfl
        · exact absurd rfl hab
        · rw [hc1, hc2]; exact hk.2.2
        · rw [hc1, hcu]; exact hk.1
        · rw [hc2, hc1]; exact hk.2.2.symm
        · exact absurd rfl hab
        · rw [hc2, hcu]; exact hk.2.1
        · rw [hcu, hc1]; exact hk.1.symm
        · rw [hcu, hc2]; exact hk.2.1.symm
        · exact absurd rfl hab
      · rcases hv_all a hwa with rfl | rfl | rfl <;> rcases hv_all b hwb with rfl | rfl | rfl
        · exact absurd rfl hab
        · rw [hc1, hc2]; exact hk.2.2
        · rw [hc1, hcv]; exact hk.1
        · rw [hc2, hc1]; exact hk.2.2.symm
        · exact absurd rfl hab
        · rw [hc2, hcv]; exact hk.2.1
        · rw [hcv, hc1]; exact hk.1.symm
        · rw [hcv, hc2]; exact hk.2.1.symm
        · exact absurd rfl hab
    · -- w ∉ R: incident edges at w are either in E0 or in {eu, ev} (at most one since x ≠ y!).
      have hclass : ∀ e, Inc M w e → (M.src e ∉ R ∧ M.tgt e ∉ R) ∨ (e = eu ∧ w = x) ∨ (e = ev ∧ w = y) := by
        intro e he
        by_cases h : M.src e ∉ R ∧ M.tgt e ∉ R
        · exact Or.inl h
        · have hce : e ∈ cut M R := mem_cut_of_inc_not_mem hwR he h
          rw [hcutR, Finset.mem_insert, Finset.mem_singleton] at hce
          rcases hce with rfl | rfl
          · right; left; refine ⟨rfl, ?_⟩
            rcases heu_ends.other_eq he with rfl | rfl
            · exact absurd (by simp [R]) hwR
            · rfl
          · right; right; refine ⟨rfl, ?_⟩
            rcases hev_ends.other_eq he with rfl | rfl
            · exact absurd (by simp [R]) hwR
            · rfl
      rcases hclass a hwa with ha | ⟨rfl, hax⟩ | ⟨rfl, hay⟩ <;>
        rcases hclass b hwb with hb | ⟨rfl, hwx⟩ | ⟨rfl, hwy⟩
      · simp only [col, dif_pos ha, dif_pos hb]
        refine hc' (some ⟨a, ha⟩) (some ⟨b, hb⟩) (fun h => hab (congrArg (fun z => z.1) (Option.some.inj h)))
          ⟨⟨w, hwR⟩, ?_, ?_⟩
        · rcases hwa with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rcases hwb with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
      · rw [show col a = c' (some ⟨a, ha⟩) by simp only [col, dif_pos ha], hcu]
        refine hc' (some ⟨a, ha⟩) none (Option.some_ne_none _) ⟨⟨w, hwR⟩, ?_, ?_⟩
        · rcases hwa with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · left; exact Subtype.ext hwx.symm
      · rw [show col a = c' (some ⟨a, ha⟩) by simp only [col, dif_pos ha], hcv]
        refine hc' (some ⟨a, ha⟩) none (Option.some_ne_none _) ⟨⟨w, hwR⟩, ?_, ?_⟩
        · rcases hwa with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · right; exact Subtype.ext hwy.symm
      · rw [hcu, show col b = c' (some ⟨b, hb⟩) by simp only [col, dif_pos hb]]
        refine hc' none (some ⟨b, hb⟩) (Option.some_ne_none _).symm ⟨⟨w, hwR⟩, Or.inl (Subtype.ext hax.symm), ?_⟩
        · rcases hwb with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
      · exact absurd rfl hab
      · exact absurd (hax.symm.trans hwy) hxy
      · rw [hcv, show col b = c' (some ⟨b, hb⟩) by simp only [col, dif_pos hb]]
        refine hc' none (some ⟨b, hb⟩) (Option.some_ne_none _).symm ⟨⟨w, hwR⟩, Or.inr (Subtype.ext hay.symm), ?_⟩
        · rcases hwb with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
      · exact absurd (hwx.symm.trans hay) hxy
      · exact absurd rfl hab

/-- Helper: Case 2 (triangle in a simple cubic graph). Contract `{a, b, c}` to one vertex. -/
lemma color_of_triangle (M : MGraph) (hsimple : IsSimple M)
    (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V → ∃ c', Is3Color M' c')
    (a b c : M.V) (hab : MAdj M a b) (hbc : MAdj M b c) (hca : MAdj M c a) :
    ∃ col, Is3Color M col := by
  classical
  obtain ⟨eab, heab⟩ := hab
  obtain ⟨ebc, hebc⟩ := hbc
  obtain ⟨eca, heca⟩ := hca
  have hab_ne : a ≠ b := heab.ne
  have hbc_ne : b ≠ c := hebc.ne
  have hca_ne : c ≠ a := heca.ne
  have he12 : eab ≠ ebc := fun h => by
    subst h; rcases heab.other_eq hebc.inc_right with rfl | rfl
    · exact hca_ne rfl
    · exact hbc_ne rfl
  have he13 : eab ≠ eca := fun h => by
    subst h; rcases heab.other_eq heca.inc_left with rfl | rfl
    · exact hca_ne rfl
    · exact hbc_ne rfl
  have he23 : ebc ≠ eca := fun h => by
    subst h; rcases hebc.other_eq heca.inc_right with rfl | rfl
    · exact hab_ne rfl
    · exact hca_ne rfl
  let T : Finset M.V := {a, b, c}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]), Finset.card_pair hbc_ne]
  -- Every vertex in T has a unique 3rd edge leaving T.
  have hthird : ∀ (x y z : M.V) (exy exz : M.E),
      x ≠ y → x ≠ z → y ≠ z → Ends M exy x y → Ends M exz x z →
      ∃ ex : M.E, Inc M x ex ∧ ex ≠ exy ∧ ex ≠ exz ∧
        (∀ e, Inc M x e → e = exy ∨ e = exz ∨ e = ex) ∧
        (∀ w, Ends M ex x w → w ≠ x ∧ w ≠ y ∧ w ≠ z) := by
    intro x y z exy exz hxy hxz hyz h1 h2
    have h12 : exy ≠ exz := fun h => by
      subst h; rcases h1.other_eq h2.inc_right with rfl | rfl
      · exact hxz rfl
      · exact hyz rfl
    obtain ⟨ex, hex_inc, hex1, hex2, hall⟩ :=
      third_incident M x exy exz h12 h1.inc_left h2.inc_left
    refine ⟨ex, hex_inc, hex1, hex2, hall, fun w hw => ⟨hw.ne.symm, ?_, ?_⟩⟩
    · intro hwy
      exact hex1 (hsimple.eq_of_ends (hwy ▸ hw) h1)
    · intro hwz
      exact hex2 (hsimple.eq_of_ends (hwz ▸ hw) h2)
  obtain ⟨ea, hea_inc, hea1, hea2, ha_all, hea_out⟩ :=
    hthird a b c eab eca hab_ne hca_ne.symm hbc_ne heab heca.symm
  obtain ⟨eb, heb_inc, heb1, heb2, hb_all, heb_out⟩ :=
    hthird b a c eab ebc hab_ne.symm hbc_ne hca_ne.symm heab.symm hebc
  obtain ⟨ec, hec_inc, hec1, hec2, hc_all, hec_out⟩ :=
    hthird c a b eca ebc hca_ne hbc_ne.symm hab_ne heca hebc.symm
  have hother_notT : ∀ (x : M.V) (ex : M.E), x ∈ T → Inc M x ex →
      (∀ w, Ends M ex x w → w ∉ T) →
      (M.src ex ∈ T ∧ M.tgt ex ∉ T) ∨ (M.tgt ex ∈ T ∧ M.src ex ∉ T) := by
    intro x ex hx hinc hout
    rcases hinc with hs | ht
    · left; refine ⟨hs ▸ hx, hout (M.tgt ex) (Or.inl ⟨hs, rfl⟩)⟩
    · right; refine ⟨ht ▸ hx, hout (M.src ex) (Or.inr ⟨rfl, ht⟩)⟩
  have hea_cut : (M.src ea ∈ T ∧ M.tgt ea ∉ T) ∨ (M.tgt ea ∈ T ∧ M.src ea ∉ T) :=
    hother_notT a ea (by simp [T]) hea_inc (fun w hw => by
      have := hea_out w hw; simp [T, this.1, this.2.1, this.2.2])
  have heb_cut : (M.src eb ∈ T ∧ M.tgt eb ∉ T) ∨ (M.tgt eb ∈ T ∧ M.src eb ∉ T) :=
    hother_notT b eb (by simp [T]) heb_inc (fun w hw => by
      have := heb_out w hw; simp [T, this.1, this.2.1, this.2.2])
  have hec_cut : (M.src ec ∈ T ∧ M.tgt ec ∉ T) ∨ (M.tgt ec ∈ T ∧ M.src ec ∉ T) :=
    hother_notT c ec (by simp [T]) hec_inc (fun w hw => by
      have := hec_out w hw; simp [T, this.1, this.2.1, this.2.2])
  have heab_in : M.src eab ∈ T ∧ M.tgt eab ∈ T := by
    rcases heab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
  have hebc_in : M.src ebc ∈ T ∧ M.tgt ebc ∈ T := by
    rcases hebc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
  have heca_in : M.src eca ∈ T ∧ M.tgt eca ∈ T := by
    rcases heca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
  have hinner_iff : ∀ e : M.E, (M.src e ∈ T ∧ M.tgt e ∈ T) ↔ (e = eab ∨ e = ebc ∨ e = eca) := by
    intro e; constructor
    · rintro ⟨hs, ht⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with hs | hs | hs
      · rcases ha_all e (Or.inl hs) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · rcases hea_cut with ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd ht h
          · exact absurd (by simp [T, hs]) h
      · rcases hb_all e (Or.inl hs) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases heb_cut with ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd ht h
          · exact absurd (by simp [T, hs]) h
      · rcases hc_all e (Or.inl hs) with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · rcases hec_cut with ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd ht h
          · exact absurd (by simp [T, hs]) h
    · rintro (rfl | rfl | rfl); exact heab_in; exact hebc_in; exact heca_in
  have hea_not : ¬ (M.src ea ∈ T ∧ M.tgt ea ∈ T) := by rcases hea_cut with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
  have heb_not : ¬ (M.src eb ∈ T ∧ M.tgt eb ∈ T) := by rcases heb_cut with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
  have hec_not : ¬ (M.src ec ∈ T ∧ M.tgt ec ∈ T) := by rcases hec_cut with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
  have heab_ea : ea ≠ eb := fun h => by
    subst h
    have ha_b : M.src ea ∈ T ∧ M.tgt ea ∈ T := by
      rcases hea_inc with h1 | h1 <;> rcases heb_inc with h2 | h2
      · exact absurd (h1.symm.trans h2) hab_ne
      · exact ⟨by simp [T, h1], by simp [T, h2]⟩
      · exact ⟨by simp [T, h2], by simp [T, h1]⟩
      · exact absurd (h1.symm.trans h2) hab_ne
    exact hea_not ha_b
  have heac_ea : ea ≠ ec := fun h => by
    subst h
    have ha_c : M.src ea ∈ T ∧ M.tgt ea ∈ T := by
      rcases hea_inc with h1 | h1 <;> rcases hec_inc with h2 | h2
      · exact absurd (h1.symm.trans h2) hca_ne.symm
      · exact ⟨by simp [T, h1], by simp [T, h2]⟩
      · exact ⟨by simp [T, h2], by simp [T, h1]⟩
      · exact absurd (h1.symm.trans h2) hca_ne.symm
    exact hea_not ha_c
  have hebc_eb : eb ≠ ec := fun h => by
    subst h
    have hb_c : M.src eb ∈ T ∧ M.tgt eb ∈ T := by
      rcases heb_inc with h1 | h1 <;> rcases hec_inc with h2 | h2
      · exact absurd (h1.symm.trans h2) hbc_ne
      · exact ⟨by simp [T, h1], by simp [T, h2]⟩
      · exact ⟨by simp [T, h2], by simp [T, h1]⟩
      · exact absurd (h1.symm.trans h2) hbc_ne
    exact heb_not hb_c
  -- Contract T to `none : Option {v : M.V // v ∉ T}`!
  let V' := Option {v : M.V // v ∉ T}
  let E' := {e : M.E // ¬ (M.src e ∈ T ∧ M.tgt e ∈ T)}
  let proj : M.V → V' := fun v => if h : v ∈ T then none else some ⟨v, h⟩
  have hproj_none : ∀ v, proj v = none ↔ v ∈ T := fun v => by
    dsimp only [proj]; split_ifs with h <;> simp [h]
  have hproj_some : ∀ v w (hw : w ∉ T), proj v = some ⟨w, hw⟩ ↔ v = w := fun v w hw => by
    dsimp only [proj]; split_ifs with h
    · simp only [reduceCtorEq, false_iff]; rintro rfl; exact hw h
    · exact ⟨fun heq => congrArg Subtype.val (Option.some.inj heq),
        fun heq => congrArg some (Subtype.ext heq)⟩
  let M' : MGraph :=
    { V := V'
      E := E'
      src := fun e => proj (M.src e.1)
      tgt := fun e => proj (M.tgt e.1)
      loopless := fun e h => by
        dsimp only [proj] at h
        by_cases h1 : M.src e.1 ∈ T <;> by_cases h2 : M.tgt e.1 ∈ T <;>
          simp only [h1, h2, ↓reduceDIte] at h
        · exact e.2 ⟨h1, h2⟩
        · cases h
        · cases h
        · exact M.loopless e.1 (congrArg Subtype.val (Option.some.inj h))
      cubic := fun v' => by
        cases v' with
        | none =>
          have hfilt : (Finset.univ.filter fun e : E' => proj (M.src e.1) = none ∨ proj (M.tgt e.1) = none) =
              {⟨ea, hea_not⟩, ⟨eb, heb_not⟩, ⟨ec, hec_not⟩} := by
            ext ⟨e, he⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hproj_none,
              Finset.mem_insert, Finset.mem_singleton]
            dsimp only [E']
            simp only [Subtype.mk.injEq]
            constructor
            · intro h
              have hT : M.src e ∈ T ∨ M.tgt e ∈ T := h
              have hincT : Inc M a e ∨ Inc M b e ∨ Inc M c e := by
                rcases hT with hs | ht
                · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
                  rcases hs with rfl | rfl | rfl
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr (Or.inl (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inl rfl))
                · simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr (Or.inl (Or.inr rfl))
                  · exact Or.inr (Or.inr (Or.inr rfl))
              rcases hincT with ha | hb | hc
              · rcases ha_all e ha with rfl | rfl | rfl
                · exact absurd heab_in he
                · exact absurd heca_in he
                · exact Or.inl rfl
              · rcases hb_all e hb with rfl | rfl | rfl
                · exact absurd heab_in he
                · exact absurd hebc_in he
                · exact Or.inr (Or.inl rfl)
              · rcases hc_all e hc with rfl | rfl | rfl
                · exact absurd heca_in he
                · exact absurd hebc_in he
                · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · rcases hea_cut with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
              · rcases heb_cut with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
              · rcases hec_cut with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
          rw [hfilt, Finset.card_insert_of_notMem (fun h => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h
              · exact heab_ea (congrArg Subtype.val h)
              · exact heac_ea (congrArg Subtype.val h)),
            Finset.card_insert_of_notMem (fun h =>
              hebc_eb (congrArg Subtype.val (Finset.mem_singleton.mp h))),
            Finset.card_singleton]
        | some w =>
          have hbij : (Finset.univ.filter fun e : E' => proj (M.src e.1) = some w ∨ proj (M.tgt e.1) = some w).card =
              (Finset.univ.filter fun e : M.E => M.src e = w.1 ∨ M.tgt e = w.1).card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hproj_some _ w.1 w.2] at he ⊢
              exact he
            · intro e₁ _ e₂ _ h; exact Subtype.ext h
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              have hne : ¬ (M.src e ∈ T ∧ M.tgt e ∈ T) := by
                rcases he with h1 | h1 <;> rintro ⟨hs, ht⟩
                · exact w.2 (h1 ▸ hs)
                · exact w.2 (h1 ▸ ht)
              refine ⟨⟨e, hne⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hproj_some _ w.1 w.2]
              exact he
          rw [hbij, M.cubic w.1]
      no1cut := fun S' => by
        let S : Finset M.V := Finset.univ.filter fun v => proj v ∈ S'
        have hbij : (Finset.univ.filter fun e : E' =>
              (proj (M.src e.1) ∈ S' ∧ proj (M.tgt e.1) ∉ S') ∨
              (proj (M.tgt e.1) ∈ S' ∧ proj (M.src e.1) ∉ S')).card = (cut M S).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            rw [mem_cut]; simpa [S] using he
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro e he
            rw [mem_cut] at he
            have hne : ¬ (M.src e ∈ T ∧ M.tgt e ∈ T) := by
              rintro ⟨hs, ht⟩
              have hp1 : proj (M.src e) = none := (hproj_none _).mpr hs
              have hp2 : proj (M.tgt e) = none := (hproj_none _).mpr ht
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hp1, hp2] at he
              rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
            refine ⟨⟨e, hne⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [S] using he
        rw [hbij]
        exact no1cut_cut M S }
  have hlt : Fintype.card M'.V < Fintype.card M.V := by
    change Fintype.card (Option {v : M.V // v ∉ T}) < Fintype.card M.V
    rw [Fintype.card_option, card_compl_subtype T, hT_card]
    have hge : 3 ≤ Fintype.card M.V := by
      calc 3 = T.card := hT_card.symm
        _ ≤ Fintype.card M.V := Finset.card_le_univ T
    omega
  obtain ⟨c', hc'⟩ := ih M' hlt
  have hne_ab : c' ⟨ea, hea_not⟩ ≠ c' ⟨eb, heb_not⟩ :=
    hc' ⟨ea, hea_not⟩ ⟨eb, heb_not⟩ (fun h => heab_ea (congrArg Subtype.val h))
      ⟨none, by rcases hea_cut with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Inc, M', hproj_none, h],
             by rcases heb_cut with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Inc, M', hproj_none, h]⟩
  have hne_ac : c' ⟨ea, hea_not⟩ ≠ c' ⟨ec, hec_not⟩ :=
    hc' ⟨ea, hea_not⟩ ⟨ec, hec_not⟩ (fun h => heac_ea (congrArg Subtype.val h))
      ⟨none, by rcases hea_cut with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Inc, M', hproj_none, h],
             by rcases hec_cut with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Inc, M', hproj_none, h]⟩
  have hne_bc : c' ⟨eb, heb_not⟩ ≠ c' ⟨ec, hec_not⟩ :=
    hc' ⟨eb, heb_not⟩ ⟨ec, hec_not⟩ (fun h => hebc_eb (congrArg Subtype.val h))
      ⟨none, by rcases heb_cut with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Inc, M', hproj_none, h],
             by rcases hec_cut with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Inc, M', hproj_none, h]⟩
  let col : M.E → Fin 3 := fun e =>
    if h : ¬ (M.src e ∈ T ∧ M.tgt e ∈ T) then c' ⟨e, h⟩
    else if e = ebc then c' ⟨ea, hea_not⟩
    else if e = eca then c' ⟨eb, heb_not⟩
    else c' ⟨ec, hec_not⟩
  have hcol_ea : col ea = c' ⟨ea, hea_not⟩ := by simp only [col, dif_pos hea_not]
  have hcol_eb : col eb = c' ⟨eb, heb_not⟩ := by simp only [col, dif_pos heb_not]
  have hcol_ec : col ec = c' ⟨ec, hec_not⟩ := by simp only [col, dif_pos hec_not]
  have hcol_ebc : col ebc = c' ⟨ea, hea_not⟩ := by
    simp only [col, dif_neg (not_not.mpr hebc_in), ↓reduceIte]
  have hcol_eca : col eca = c' ⟨eb, heb_not⟩ := by
    simp only [col, dif_neg (not_not.mpr heca_in), he23.symm, ↓reduceIte]
  have hcol_eab : col eab = c' ⟨ec, hec_not⟩ := by
    simp only [col, dif_neg (not_not.mpr heab_in), he12, he13, ↓reduceIte]
  refine ⟨col, ?_⟩
  intro e₁ e₂ hne ⟨w, hw1, hw2⟩
  by_cases hwT : w ∈ T
  · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
    rcases hwT with rfl | rfl | rfl
    · rcases ha_all e₁ hw1 with rfl | rfl | rfl <;> rcases ha_all e₂ hw2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_eab, hcol_eca]; exact hne_bc.symm
      · rw [hcol_eab, hcol_ea]; exact hne_ac.symm
      · rw [hcol_eca, hcol_eab]; exact hne_bc
      · exact absurd rfl hne
      · rw [hcol_eca, hcol_ea]; exact hne_ab.symm
      · rw [hcol_ea, hcol_eab]; exact hne_ac
      · rw [hcol_ea, hcol_eca]; exact hne_ab
      · exact absurd rfl hne
    · rcases hb_all e₁ hw1 with rfl | rfl | rfl <;> rcases hb_all e₂ hw2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_eab, hcol_ebc]; exact hne_ac.symm
      · rw [hcol_eab, hcol_eb]; exact hne_bc.symm
      · rw [hcol_ebc, hcol_eab]; exact hne_ac
      · exact absurd rfl hne
      · rw [hcol_ebc, hcol_eb]; exact hne_ab
      · rw [hcol_eb, hcol_eab]; exact hne_bc
      · rw [hcol_eb, hcol_ebc]; exact hne_ab.symm
      · exact absurd rfl hne
    · rcases hc_all e₁ hw1 with rfl | rfl | rfl <;> rcases hc_all e₂ hw2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_eca, hcol_ebc]; exact hne_ab.symm
      · rw [hcol_eca, hcol_ec]; exact hne_bc
      · rw [hcol_ebc, hcol_eca]; exact hne_ab
      · exact absurd rfl hne
      · rw [hcol_ebc, hcol_ec]; exact hne_ac
      · rw [hcol_ec, hcol_eca]; exact hne_bc.symm
      · rw [hcol_ec, hcol_ebc]; exact hne_ac.symm
      · exact absurd rfl hne
  · have h1 : ¬ (M.src e₁ ∈ T ∧ M.tgt e₁ ∈ T) := fun h => by
      rcases hw1 with hs | ht; exact hwT (hs ▸ h.1); exact hwT (ht ▸ h.2)
    have h2 : ¬ (M.src e₂ ∈ T ∧ M.tgt e₂ ∈ T) := fun h => by
      rcases hw2 with hs | ht; exact hwT (hs ▸ h.1); exact hwT (ht ▸ h.2)
    simp only [col, dif_pos h1, dif_pos h2]
    refine hc' ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h))
      ⟨some ⟨w, hwT⟩, ?_, ?_⟩
    · rcases hw1 with h | h
      · exact Or.inl ((hproj_some _ w hwT).mpr h)
      · exact Or.inr ((hproj_some _ w hwT).mpr h)
    · rcases hw2 with h | h
      · exact Or.inl ((hproj_some _ w hwT).mpr h)
      · exact Or.inr ((hproj_some _ w hwT).mpr h)

/-- Helper: in a simple triangle-free cubic graph with a 4-cycle `(a,b,c,d)` and outer edges
`ea, eb, ec, ed` to `a', b', c', d' ∉ C`, if deleting `C` and adding two edges `(a', b')` and `(c', d')`
leaves no 1-cut, then a 3-edge-coloring of the reduced graph lifts to `M`. -/
lemma color_of_c4_pair (M : MGraph)
    (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V → ∃ c', Is3Color M' c')
    (a b c d a' b' c' d' : M.V)
    (eab ebc ecd eda ea eb ec ed : M.E)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heab : Ends M eab a b) (hebc : Ends M ebc b c) (hecd : Ends M ecd c d) (heda : Ends M eda d a)
    (hea : Ends M ea a a') (heb : Ends M eb b b') (hec : Ends M ec c c') (hed : Ends M ed d d')
    (ha' : a' ∉ ({a, b, c, d} : Finset M.V)) (hb' : b' ∉ ({a, b, c, d} : Finset M.V))
    (hc' : c' ∉ ({a, b, c, d} : Finset M.V)) (hd' : d' ∉ ({a, b, c, d} : Finset M.V))
    (ha'b' : a' ≠ b') (hc'd' : c' ≠ d')
    (ha_all : ∀ e, Inc M a e → e = eab ∨ e = eda ∨ e = ea)
    (hb_all : ∀ e, Inc M b e → e = eab ∨ e = ebc ∨ e = eb)
    (hc_all : ∀ e, Inc M c e → e = ebc ∨ e = ecd ∨ e = ec)
    (hd_all : ∀ e, Inc M d e → e = ecd ∨ e = eda ∨ e = ed)
    (hno1 : ∀ S' : Finset {v : M.V // v ∉ ({a, b, c, d} : Finset M.V)},
      let E0 := {e : M.E // M.src e ∉ ({a, b, c, d} : Finset M.V) ∧ M.tgt e ∉ ({a, b, c, d} : Finset M.V)}
      let src' : E0 ⊕ Fin 2 → {v : M.V // v ∉ ({a, b, c, d} : Finset M.V)} :=
        Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then ⟨a', ha'⟩ else ⟨c', hc'⟩)
      let tgt' : E0 ⊕ Fin 2 → {v : M.V // v ∉ ({a, b, c, d} : Finset M.V)} :=
        Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then ⟨b', hb'⟩ else ⟨d', hd'⟩)
      (Finset.univ.filter fun e => (src' e ∈ S' ∧ tgt' e ∉ S') ∨ (tgt' e ∈ S' ∧ src' e ∉ S')).card ≠ 1) :
    ∃ col, Is3Color M col := by
  classical
  let C : Finset M.V := {a, b, c, d}
  have hC_card : C.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  -- Pairwise distinctness of the 8 edges of C + its spokes
  have hnot_in : ∀ (x y : M.V) (e : M.E), x ∈ C → y ∉ C → Ends M e x y →
      ¬ (M.src e ∉ C ∧ M.tgt e ∉ C) := by
    intro x y e hx _ he; rcases he with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
  have hcyc_not : ∀ (x y : M.V) (e : M.E), x ∈ C → Ends M e x y → ¬ (M.src e ∉ C ∧ M.tgt e ∉ C) := by
    intro x y e hx he; rcases he with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
  have haC : a ∈ C := by simp [C]
  have hbC : b ∈ C := by simp [C]
  have hcC : c ∈ C := by simp [C]
  have hdC : d ∈ C := by simp [C]
  have heab_ne_ebc : eab ≠ ebc := fun h => by subst h; rcases heab.other_eq hebc.inc_right with rfl | rfl <;> contradiction
  have heab_ne_ecd : eab ≠ ecd := fun h => by subst h; rcases heab.other_eq hecd.inc_left with rfl | rfl <;> contradiction
  have heab_ne_eda : eab ≠ eda := fun h => by subst h; rcases heab.other_eq heda.inc_left with rfl | rfl <;> contradiction
  have hebc_ne_ecd : ebc ≠ ecd := fun h => by subst h; rcases hebc.other_eq hecd.inc_right with rfl | rfl <;> contradiction
  have hebc_ne_eda : ebc ≠ eda := fun h => by subst h; rcases hebc.other_eq heda.inc_left with rfl | rfl <;> contradiction
  have hecd_ne_eda : ecd ≠ eda := fun h => by subst h; rcases hecd.other_eq heda.inc_right with rfl | rfl <;> contradiction
  have hspoke_ne_cyc : ∀ (e1 e2 : M.E) (x y z w : M.V), x ∈ C → y ∉ C → z ∈ C → w ∈ C →
      Ends M e1 x y → Ends M e2 z w → e1 ≠ e2 := by
    intro e1 e2 x y z w _ hy hz hw h1 h2 heq; subst heq
    rcases h2.other_eq h1.inc_right with rfl | rfl <;> contradiction
  have hspoke_ne_spoke : ∀ (e1 e2 : M.E) (x₁ y₁ x₂ y₂ : M.V), x₁ ∈ C → y₁ ∉ C → x₂ ∈ C → y₂ ∉ C →
      x₁ ≠ x₂ → Ends M e1 x₁ y₁ → Ends M e2 x₂ y₂ → e1 ≠ e2 := by
    intro e1 e2 x₁ y₁ x₂ y₂ _ hy1 hx2 _ h12 h1 h2 heq; subst heq
    rcases h1.other_eq h2.inc_left with rfl | rfl
    · exact h12 rfl
    · exact hy1 hx2
  have hea_eb : ea ≠ eb := hspoke_ne_spoke ea eb a a' b b' haC ha' hbC hb' hab hea heb
  have hea_ec : ea ≠ ec := hspoke_ne_spoke ea ec a a' c c' haC ha' hcC hc' hac hea hec
  have hea_ed : ea ≠ ed := hspoke_ne_spoke ea ed a a' d d' haC ha' hdC hd' had hea hed
  have heb_ec : eb ≠ ec := hspoke_ne_spoke eb ec b b' c c' hbC hb' hcC hc' hbc heb hec
  have heb_ed : eb ≠ ed := hspoke_ne_spoke eb ed b b' d d' hbC hb' hdC hd' hbd heb hed
  have hec_ed : ec ≠ ed := hspoke_ne_spoke ec ed c c' d d' hcC hc' hdC hd' hcd hec hed
  have hcutC : cut M C = {ea, eb, ec, ed} := by
    ext e; rw [mem_cut]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hincC : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ⟨rfl | rfl | rfl | rfl, _⟩ | ⟨rfl | rfl | rfl | rfl, _⟩ <;> simp [Inc]
      rcases hincC with ha | hb | hc | hd
      · rcases ha_all e ha with rfl | rfl | rfl
        · rcases heab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [haC, hbC] at h
        · rcases heda with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hdC, haC] at h
        · exact Or.inl rfl
      · rcases hb_all e hb with rfl | rfl | rfl
        · rcases heab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [haC, hbC] at h
        · rcases hebc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hbC, hcC] at h
        · exact Or.inr (Or.inl rfl)
      · rcases hc_all e hc with rfl | rfl | rfl
        · rcases hebc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hbC, hcC] at h
        · rcases hecd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcC, hdC] at h
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hd_all e hd with rfl | rfl | rfl
        · rcases hecd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcC, hdC] at h
        · rcases heda with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hdC, haC] at h
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · rcases hea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨haC, ha'⟩; exact Or.inr ⟨haC, ha'⟩
      · rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hbC, hb'⟩; exact Or.inr ⟨hbC, hb'⟩
      · rcases hec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hcC, hc'⟩; exact Or.inr ⟨hcC, hc'⟩
      · rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hdC, hd'⟩; exact Or.inr ⟨hdC, hd'⟩
  -- Build M' on V \ C with E0 ⊕ Fin 2
  let V' := {v : M.V // v ∉ C}
  let E0 := {e : M.E // M.src e ∉ C ∧ M.tgt e ∉ C}
  let E' := E0 ⊕ Fin 2
  let src' : E' → V' := Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then ⟨a', ha'⟩ else ⟨c', hc'⟩)
  let tgt' : E' → V' := Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then ⟨b', hb'⟩ else ⟨d', hd'⟩)
  have hsp_out : ∀ (e : M.E) (x y w : M.V), x ∈ C → w ∉ C → Ends M e x y → (Inc M w e ↔ w = y) := by
    intro e x y w hx hw he; constructor
    · intro h; rcases he.other_eq h with rfl | rfl; exact absurd hx hw; rfl
    · rintro rfl; exact he.inc_right
  let M' : MGraph :=
    { V := V'
      E := E'
      src := src'
      tgt := tgt'
      loopless := fun e h => by
        cases e with
        | inl e => exact M.loopless e.1 (congrArg Subtype.val h)
        | inr i =>
          fin_cases i
          · exact ha'b' (congrArg Subtype.val h)
          · exact hc'd' (congrArg Subtype.val h)
      cubic := fun ⟨v, hv⟩ => by
        -- Count edges of E' incident to v: old edges in E0 + (1 if v ∈ {a', b'}) + (1 if v ∈ {c', d'})
        -- Matches old edges in E0 + spoke edges in {ea, eb, ec, ed} incident to v!
        have hbij : (Finset.univ.filter fun e : E' => src' e = ⟨v, hv⟩ ∨ tgt' e = ⟨v, hv⟩).card =
            (Finset.univ.filter fun e : M.E => M.src e = v ∨ M.tgt e = v).card := by
          let f : E' → M.E
            | Sum.inl e => e.1
            | Sum.inr i => if i = 0 then (if v = a' then ea else eb) else (if v = c' then ec else ed)
          refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            cases e with
            | inl e =>
              dsimp only [V', src', tgt', f] at he ⊢
              simp only [Sum.elim_inl, Subtype.mk.injEq] at he
              exact he
            | inr i =>
              have hi : i = 0 ∨ i = 1 := by omega
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              rcases hi with rfl | rfl
              · dsimp only [V', src', tgt', f] at he ⊢
                simp only [Sum.elim_inr, ↓reduceIte, Subtype.mk.injEq] at he ⊢
                rcases he with rfl | rfl
                · simp only [↓reduceIte]; exact hea.inc_right
                · simp only [ha'b'.symm, ↓reduceIte]; exact heb.inc_right
              · dsimp only [V', src', tgt', f] at he ⊢
                simp only [Sum.elim_inr, h10, ↓reduceIte, Subtype.mk.injEq] at he ⊢
                rcases he with rfl | rfl
                · simp only [↓reduceIte]; exact hec.inc_right
                · simp only [hc'd'.symm, ↓reduceIte]; exact hed.inc_right
          · intro x hx y hy hxy
            cases x with
            | inl x =>
              cases y with
              | inl y => exact congrArg Sum.inl (Subtype.ext hxy)
              | inr j =>
                dsimp only [f] at hxy
                split_ifs at hxy
                · exact absurd (hxy ▸ x.2) (hnot_in a a' ea haC ha' hea)
                · exact absurd (hxy ▸ x.2) (hnot_in b b' eb hbC hb' heb)
                · exact absurd (hxy ▸ x.2) (hnot_in c c' ec hcC hc' hec)
                · exact absurd (hxy ▸ x.2) (hnot_in d d' ed hdC hd' hed)
            | inr i =>
              cases y with
              | inl y =>
                dsimp only [f] at hxy
                split_ifs at hxy
                · exact absurd (hxy.symm ▸ y.2) (hnot_in a a' ea haC ha' hea)
                · exact absurd (hxy.symm ▸ y.2) (hnot_in b b' eb hbC hb' heb)
                · exact absurd (hxy.symm ▸ y.2) (hnot_in c c' ec hcC hc' hec)
                · exact absurd (hxy.symm ▸ y.2) (hnot_in d d' ed hdC hd' hed)
              | inr j =>
                have hi : i = 0 ∨ i = 1 := by omega
                have hj : j = 0 ∨ j = 1 := by omega
                have h10 : (1 : Fin 2) ≠ 0 := by decide
                rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
                · rfl
                · dsimp only [f] at hxy
                  simp only [↓reduceIte, h10] at hxy
                  split_ifs at hxy
                  · exact absurd hxy hea_ec
                  · exact absurd hxy hea_ed
                  · exact absurd hxy heb_ec
                  · exact absurd hxy heb_ed
                · dsimp only [f] at hxy
                  simp only [↓reduceIte, h10] at hxy
                  split_ifs at hxy
                  · exact absurd hxy.symm hea_ec
                  · exact absurd hxy.symm heb_ec
                  · exact absurd hxy.symm hea_ed
                  · exact absurd hxy.symm heb_ed
                · rfl
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            by_cases hboth : M.src e ∉ C ∧ M.tgt e ∉ C
            · refine ⟨Sum.inl ⟨e, hboth⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [V', src', tgt']
              simp only [Sum.elim_inl, Subtype.mk.injEq]
              exact he
            · have hce : e ∈ cut M C := mem_cut_of_inc_not_mem hv he hboth
              rw [hcutC] at hce
              simp only [Finset.mem_insert, Finset.mem_singleton] at hce
              rcases hce with hce | hce | hce | hce
              · have hve : v = a' := (hsp_out ea a a' v haC hv hea).mp (hce ▸ he)
                refine ⟨Sum.inr 0, ?_, ?_⟩
                · simp [src', tgt', hve]
                · rw [hce]; simp [f, hve]
              · have hve : v = b' := (hsp_out eb b b' v hbC hv heb).mp (hce ▸ he)
                refine ⟨Sum.inr 0, ?_, ?_⟩
                · simp [src', tgt', hve]
                · rw [hce]; simp [f, hve, ha'b'.symm]
              · have hve : v = c' := (hsp_out ec c c' v hcC hv hec).mp (hce ▸ he)
                refine ⟨Sum.inr 1, ?_, ?_⟩
                · simp [src', tgt', hve]
                · rw [hce]; simp [f, hve]
              · have hve : v = d' := (hsp_out ed d d' v hdC hv hed).mp (hce ▸ he)
                refine ⟨Sum.inr 1, ?_, ?_⟩
                · simp [src', tgt', hve]
                · rw [hce]; simp [f, hve, hc'd'.symm]
        rw [hbij, M.cubic v]
      no1cut := hno1 }
  have hlt : Fintype.card M'.V < Fintype.card M.V := by
    change Fintype.card {v : M.V // v ∉ C} < Fintype.card M.V
    rw [card_compl_subtype C, hC_card]
    have hge : 4 ≤ Fintype.card M.V := by
      calc 4 = C.card := hC_card.symm
        _ ≤ Fintype.card M.V := Finset.card_le_univ C
    omega
  obtain ⟨col', hcol'⟩ := ih M' hlt
  let k1 : Fin 3 := col' (Sum.inr 0)
  let k2 : Fin 3 := col' (Sum.inr 1)
  -- Lift coloring:
  -- If k1 = k2: ea,eb,ec,ed ↦ k1; eab,ecd ↦ k1+1; ebc,eda ↦ k1+2.
  -- If k1 ≠ k2: let k3 = -(k1+k2); ea,eb ↦ k1; ec,ed ↦ k2; ebc,eda ↦ k3; eab ↦ k2; ecd ↦ k1.
  let c_eab : Fin 3 := if k1 = k2 then k1 + 1 else k2
  let c_ecd : Fin 3 := if k1 = k2 then k1 + 1 else k1
  let c_ebc : Fin 3 := if k1 = k2 then k1 + 2 else -(k1 + k2)
  let c_eda : Fin 3 := if k1 = k2 then k1 + 2 else -(k1 + k2)
  have hca_ab : k1 ≠ c_eab := by
    dsimp only [c_eab]; split_ifs with h; exact (fin3_other_two k1).1.symm; exact h
  have hca_da : k1 ≠ c_eda := by
    dsimp only [c_eda]; split_ifs with h; exact (fin3_other_two k1).2.1.symm; exact (fin3_third h).1.symm
  have hab_da : c_eab ≠ c_eda := by
    dsimp only [c_eab, c_eda]; split_ifs with h; exact (fin3_other_two k1).2.2; exact (fin3_third h).2.symm
  have hcb_bc : k1 ≠ c_ebc := by
    dsimp only [c_ebc]; split_ifs with h; exact (fin3_other_two k1).2.1.symm; exact (fin3_third h).1.symm
  have hab_bc : c_eab ≠ c_ebc := by
    dsimp only [c_eab, c_ebc]; split_ifs with h; exact (fin3_other_two k1).2.2; exact (fin3_third h).2.symm
  have hcc_bc : k2 ≠ c_ebc := by
    dsimp only [c_ebc]; split_ifs with h; rw [← h]; exact (fin3_other_two k1).2.1.symm; exact (fin3_third h).2.symm
  have hcc_cd : k2 ≠ c_ecd := by
    dsimp only [c_ecd]; split_ifs with h; rw [← h]; exact (fin3_other_two k1).1.symm; exact Ne.symm h
  have hbc_cd : c_ebc ≠ c_ecd := by
    dsimp only [c_ebc, c_ecd]; split_ifs with h; exact (fin3_other_two k1).2.2.symm; exact (fin3_third h).1
  have hcd_da : c_ecd ≠ c_eda := by
    dsimp only [c_ecd, c_eda]; split_ifs with h; exact (fin3_other_two k1).2.2; exact (fin3_third h).1.symm
  have hcd_ed : c_ecd ≠ k2 := hcc_cd.symm
  have hda_ed : c_eda ≠ k2 := hcc_bc.symm
  let col : M.E → Fin 3 := fun e =>
    if h : M.src e ∉ C ∧ M.tgt e ∉ C then col' (Sum.inl ⟨e, h⟩)
    else if e = ea ∨ e = eb then k1
    else if e = ec ∨ e = ed then k2
    else if e = eab then c_eab
    else if e = ebc then c_ebc
    else if e = ecd then c_ecd
    else c_eda
  have hcol_ea : col ea = k1 := by simp [col, hnot_in a a' ea haC ha' hea]
  have hcol_eb : col eb = k1 := by simp [col, hnot_in b b' eb hbC hb' heb]
  have hcol_ec : col ec = k2 := by simp [col, hnot_in c c' ec hcC hc' hec, hea_ec.symm, heb_ec.symm]
  have hcol_ed : col ed = k2 := by simp [col, hnot_in d d' ed hdC hd' hed, hea_ed.symm, heb_ed.symm]
  have hcol_eab : col eab = c_eab := by
    simp [col, hcyc_not a b eab haC heab,
      (hspoke_ne_cyc ea eab a a' a b haC ha' haC hbC hea heab).symm,
      (hspoke_ne_cyc eb eab b b' a b hbC hb' haC hbC heb heab).symm,
      (hspoke_ne_cyc ec eab c c' a b hcC hc' haC hbC hec heab).symm,
      (hspoke_ne_cyc ed eab d d' a b hdC hd' haC hbC hed heab).symm]
  have hcol_ebc : col ebc = c_ebc := by
    simp [col, hcyc_not b c ebc hbC hebc, heab_ne_ebc.symm,
      (hspoke_ne_cyc ea ebc a a' b c haC ha' hbC hcC hea hebc).symm,
      (hspoke_ne_cyc eb ebc b b' b c hbC hb' hbC hcC heb hebc).symm,
      (hspoke_ne_cyc ec ebc c c' b c hcC hc' hbC hcC hec hebc).symm,
      (hspoke_ne_cyc ed ebc d d' b c hdC hd' hbC hcC hed hebc).symm]
  have hcol_ecd : col ecd = c_ecd := by
    simp [col, hcyc_not c d ecd hcC hecd, heab_ne_ecd.symm, hebc_ne_ecd.symm,
      (hspoke_ne_cyc ea ecd a a' c d haC ha' hcC hdC hea hecd).symm,
      (hspoke_ne_cyc eb ecd b b' c d hbC hb' hcC hdC heb hecd).symm,
      (hspoke_ne_cyc ec ecd c c' c d hcC hc' hcC hdC hec hecd).symm,
      (hspoke_ne_cyc ed ecd d d' c d hdC hd' hcC hdC hed hecd).symm]
  have hcol_eda : col eda = c_eda := by
    simp [col, hcyc_not d a eda hdC heda, heab_ne_eda.symm, hebc_ne_eda.symm, hecd_ne_eda.symm,
      (hspoke_ne_cyc ea eda a a' d a haC ha' hdC haC hea heda).symm,
      (hspoke_ne_cyc eb eda b b' d a hbC hb' hdC haC heb heda).symm,
      (hspoke_ne_cyc ec eda c c' d a hcC hc' hdC haC hec heda).symm,
      (hspoke_ne_cyc ed eda d d' d a hdC hd' hdC haC hed heda).symm]
  refine ⟨col, ?_⟩
  intro e₁ e₂ hne ⟨w, hw1, hw2⟩
  by_cases hwC : w ∈ C
  · simp only [C, Finset.mem_insert, Finset.mem_singleton] at hwC
    rcases hwC with rfl | rfl | rfl | rfl
    · rcases ha_all e₁ hw1 with rfl | rfl | rfl <;> rcases ha_all e₂ hw2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_eab, hcol_eda]; exact hab_da
      · rw [hcol_eab, hcol_ea]; exact hca_ab.symm
      · rw [hcol_eda, hcol_eab]; exact hab_da.symm
      · exact absurd rfl hne
      · rw [hcol_eda, hcol_ea]; exact hca_da.symm
      · rw [hcol_ea, hcol_eab]; exact hca_ab
      · rw [hcol_ea, hcol_eda]; exact hca_da
      · exact absurd rfl hne
    · rcases hb_all e₁ hw1 with rfl | rfl | rfl <;> rcases hb_all e₂ hw2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_eab, hcol_ebc]; exact hab_bc
      · rw [hcol_eab, hcol_eb]; exact hca_ab.symm
      · rw [hcol_ebc, hcol_eab]; exact hab_bc.symm
      · exact absurd rfl hne
      · rw [hcol_ebc, hcol_eb]; exact hcb_bc.symm
      · rw [hcol_eb, hcol_eab]; exact hca_ab
      · rw [hcol_eb, hcol_ebc]; exact hcb_bc
      · exact absurd rfl hne
    · rcases hc_all e₁ hw1 with rfl | rfl | rfl <;> rcases hc_all e₂ hw2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_ebc, hcol_ecd]; exact hbc_cd
      · rw [hcol_ebc, hcol_ec]; exact hcc_bc.symm
      · rw [hcol_ecd, hcol_ebc]; exact hbc_cd.symm
      · exact absurd rfl hne
      · rw [hcol_ecd, hcol_ec]; exact hcc_cd.symm
      · rw [hcol_ec, hcol_ebc]; exact hcc_bc
      · rw [hcol_ec, hcol_ecd]; exact hcc_cd
      · exact absurd rfl hne
    · rcases hd_all e₁ hw1 with rfl | rfl | rfl <;> rcases hd_all e₂ hw2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hcol_ecd, hcol_eda]; exact hcd_da
      · rw [hcol_ecd, hcol_ed]; exact hcd_ed
      · rw [hcol_eda, hcol_ecd]; exact hcd_da.symm
      · exact absurd rfl hne
      · rw [hcol_eda, hcol_ed]; exact hda_ed
      · rw [hcol_ed, hcol_ecd]; exact hcd_ed.symm
      · rw [hcol_ed, hcol_eda]; exact hda_ed.symm
      · exact absurd rfl hne
  · -- w ∉ C: map incident edges at w to E' and invoke hcol'!
    have hmap2 : ∀ e, Inc M w e →
        (∃ h : M.src e ∉ C ∧ M.tgt e ∉ C, col e = col' (Sum.inl ⟨e, h⟩) ∧ Inc M' ⟨w, hwC⟩ (Sum.inl ⟨e, h⟩)) ∨
        ((e = ea ∧ w = a') ∨ (e = eb ∧ w = b')) ∨
        ((e = ec ∧ w = c') ∨ (e = ed ∧ w = d')) := by
      intro e he
      by_cases hboth : M.src e ∉ C ∧ M.tgt e ∉ C
      · left; refine ⟨hboth, by simp [col, dif_pos hboth], ?_⟩
        rcases he with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · have hce : e ∈ cut M C := mem_cut_of_inc_not_mem hwC he hboth
        rw [hcutC] at hce; simp only [Finset.mem_insert, Finset.mem_singleton] at hce
        rcases hce with hce | hce | hce | hce
        · right; left; exact Or.inl ⟨hce, (hsp_out ea a a' w haC hwC hea).mp (hce ▸ he)⟩
        · right; left; exact Or.inr ⟨hce, (hsp_out eb b b' w hbC hwC heb).mp (hce ▸ he)⟩
        · right; right; exact Or.inl ⟨hce, (hsp_out ec c c' w hcC hwC hec).mp (hce ▸ he)⟩
        · right; right; exact Or.inr ⟨hce, (hsp_out ed d d' w hdC hwC hed).mp (hce ▸ he)⟩
    have h01_inc_w : ∀ (e : M.E), ((e = ea ∧ w = a') ∨ (e = eb ∧ w = b')) →
        col e = col' (Sum.inr 0) ∧ Inc M' ⟨w, hwC⟩ (Sum.inr 0) := by
      rintro e (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hcol_ea, Or.inl rfl⟩
      · exact ⟨hcol_eb, Or.inr rfl⟩
    have h12_inc_w : ∀ (e : M.E), ((e = ec ∧ w = c') ∨ (e = ed ∧ w = d')) →
        col e = col' (Sum.inr 1) ∧ Inc M' ⟨w, hwC⟩ (Sum.inr 1) := by
      rintro e (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hcol_ec, Or.inl rfl⟩
      · exact ⟨hcol_ed, Or.inr rfl⟩
    rcases hmap2 e₁ hw1 with ⟨h1, hc1, hi1⟩ | h1 | h1 <;>
      rcases hmap2 e₂ hw2 with ⟨h2, hc2, hi2⟩ | h2 | h2
    · rw [hc1, hc2]
      exact hcol' _ _ (fun h => hne (congrArg Subtype.val (Sum.inl.inj h))) ⟨⟨w, hwC⟩, hi1, hi2⟩
    · rw [hc1, (h01_inc_w e₂ h2).1]
      exact hcol' _ _ (by simp) ⟨⟨w, hwC⟩, hi1, (h01_inc_w e₂ h2).2⟩
    · rw [hc1, (h12_inc_w e₂ h2).1]
      exact hcol' _ _ (by simp) ⟨⟨w, hwC⟩, hi1, (h12_inc_w e₂ h2).2⟩
    · rw [(h01_inc_w e₁ h1).1, hc2]
      exact hcol' _ _ (by simp) ⟨⟨w, hwC⟩, (h01_inc_w e₁ h1).2, hi2⟩
    · rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact absurd rfl hne
      · exact absurd (h1.symm.trans h2) ha'b'
      · exact absurd (h2.symm.trans h1) ha'b'
      · exact absurd rfl hne
    · rw [(h01_inc_w e₁ h1).1, (h12_inc_w e₂ h2).1]
      exact hcol' _ _ (fun h => by cases Sum.inr.inj h) ⟨⟨w, hwC⟩, (h01_inc_w e₁ h1).2, (h12_inc_w e₂ h2).2⟩
    · rw [(h12_inc_w e₁ h1).1, hc2]
      exact hcol' _ _ (by simp) ⟨⟨w, hwC⟩, (h12_inc_w e₁ h1).2, hi2⟩
    · rw [(h12_inc_w e₁ h1).1, (h01_inc_w e₂ h2).1]
      exact hcol' _ _ (fun h => by cases Sum.inr.inj h) ⟨⟨w, hwC⟩, (h12_inc_w e₁ h1).2, (h01_inc_w e₂ h2).2⟩
    · rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact absurd rfl hne
      · exact absurd (h1.symm.trans h2) hc'd'
      · exact absurd (h2.symm.trans h1) hc'd'
      · exact absurd rfl hne

/-- Helper: Case 3a (K_{3,3} or K_{3,3}-e block when `a' = c' = x` and `b' = d' = y`). -/
lemma color_of_k33_block (M : MGraph) (hsimple : IsSimple M)
    (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V → ∃ c', Is3Color M' c')
    (a b c d x y : M.V)
    (eab ebc ecd eda ea eb ec ed : M.E)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxy : x ≠ y)
    (hxC : x ∉ ({a, b, c, d} : Finset M.V)) (hyC : y ∉ ({a, b, c, d} : Finset M.V))
    (heab : Ends M eab a b) (hebc : Ends M ebc b c) (hecd : Ends M ecd c d) (heda : Ends M eda d a)
    (hea : Ends M ea a x) (heb : Ends M eb b y) (hec : Ends M ec c x) (hed : Ends M ed d y)
    (ha_all : ∀ e, Inc M a e → e = eab ∨ e = eda ∨ e = ea)
    (hb_all : ∀ e, Inc M b e → e = eab ∨ e = ebc ∨ e = eb)
    (hc_all : ∀ e, Inc M c e → e = ebc ∨ e = ecd ∨ e = ec)
    (hd_all : ∀ e, Inc M d e → e = ecd ∨ e = eda ∨ e = ed) :
    ∃ col, Is3Color M col := by
  classical
  let C : Finset M.V := {a, b, c, d}
  let K : Finset M.V := {a, b, c, d, x, y}
  have hxab : x ≠ a := fun h => hxC (by simp [h])
  have hxbb : x ≠ b := fun h => hxC (by simp [h])
  have hxcb : x ≠ c := fun h => hxC (by simp [h])
  have hxdb : x ≠ d := fun h => hxC (by simp [h])
  have hyab : y ≠ a := fun h => hyC (by simp [h])
  have hybb : y ≠ b := fun h => hyC (by simp [h])
  have hycb : y ≠ c := fun h => hyC (by simp [h])
  have hydb : y ≠ d := fun h => hyC (by simp [h])
  have hK_card : K.card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hxab.symm, hyab.symm]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hxbb.symm, hybb.symm]),
      Finset.card_insert_of_notMem (by simp [hcd, hxcb.symm, hycb.symm]),
      Finset.card_insert_of_notMem (by simp [hxdb.symm, hydb.symm]),
      Finset.card_pair hxy]
  have hea_ec : ea ≠ ec := fun h => by
    subst h; rcases hea.other_eq hec.inc_left with rfl | rfl; exact hac rfl; exact hxcb rfl
  have heb_ed : eb ≠ ed := fun h => by
    subst h; rcases heb.other_eq hed.inc_left with rfl | rfl; exact hbd rfl; exact hydb rfl
  -- Find 3rd edge `ex` at `x` and `ey` at `y`.
  obtain ⟨ex, hex_inc, hex1, hex2, hx_all⟩ :=
    third_incident M x ea ec hea_ec hea.inc_right hec.inc_right
  obtain ⟨ey, hey_inc, hey1, hey2, hy_all⟩ :=
    third_incident M y eb ed heb_ed heb.inc_right hed.inc_right
  -- Neither ex nor ey can touch a, b, c, d (their 3 incident edges are already accounted for!).
  have hex_notC : ∀ v ∈ C, ¬ Inc M v ex := by
    intro v hv hinc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rcases ha_all ex hinc with h | h | h
      · exact heab.ne_of_not_mem hex_inc hxab hxbb h.symm
      · exact heda.ne_of_not_mem hex_inc hxdb hxab h.symm
      · exact hex1 h
    · rcases hb_all ex hinc with h | h | h
      · exact heab.ne_of_not_mem hex_inc hxab hxbb h.symm
      · exact hebc.ne_of_not_mem hex_inc hxbb hxcb h.symm
      · exact heb.ne_of_not_mem hex_inc hxbb hxy h.symm
    · rcases hc_all ex hinc with h | h | h
      · exact hebc.ne_of_not_mem hex_inc hxbb hxcb h.symm
      · exact hecd.ne_of_not_mem hex_inc hxcb hxdb h.symm
      · exact hex2 h
    · rcases hd_all ex hinc with h | h | h
      · exact hecd.ne_of_not_mem hex_inc hxcb hxdb h.symm
      · exact heda.ne_of_not_mem hex_inc hxdb hxab h.symm
      · exact hed.ne_of_not_mem hex_inc hxdb hxy h.symm
  have hey_notC : ∀ v ∈ C, ¬ Inc M v ey := by
    intro v hv hinc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rcases ha_all ey hinc with h | h | h
      · exact heab.ne_of_not_mem hey_inc hyab hybb h.symm
      · exact heda.ne_of_not_mem hey_inc hydb hyab h.symm
      · exact hea.ne_of_not_mem hey_inc hyab hxy.symm h.symm
    · rcases hb_all ey hinc with h | h | h
      · exact heab.ne_of_not_mem hey_inc hyab hybb h.symm
      · exact hebc.ne_of_not_mem hey_inc hybb hycb h.symm
      · exact hey1 h
    · rcases hc_all ey hinc with h | h | h
      · exact hebc.ne_of_not_mem hey_inc hybb hycb h.symm
      · exact hecd.ne_of_not_mem hey_inc hycb hydb h.symm
      · exact hec.ne_of_not_mem hey_inc hycb hxy.symm h.symm
    · rcases hd_all ey hinc with h | h | h
      · exact hecd.ne_of_not_mem hey_inc hycb hydb h.symm
      · exact heda.ne_of_not_mem hey_inc hydb hyab h.symm
      · exact hey2 h
  -- Pairwise distinctness of the 8 inner edges
  have nab_bc : eab ≠ ebc := heab.ne_of_not_mem hebc.inc_right hac.symm hbc.symm
  have nab_cd : eab ≠ ecd := heab.ne_of_not_mem hecd.inc_left hac.symm hbc.symm
  have nab_da : eab ≠ eda := heab.ne_of_not_mem heda.inc_left had.symm hbd.symm
  have nab_a  : eab ≠ ea  := heab.ne_of_not_mem hea.inc_right hxab hxbb
  have nab_b  : eab ≠ eb  := heab.ne_of_not_mem heb.inc_right hyab hybb
  have nab_c  : eab ≠ ec  := heab.ne_of_not_mem hec.inc_right hxab hxbb
  have nab_d  : eab ≠ ed  := heab.ne_of_not_mem hed.inc_right hyab hybb
  have nbc_cd : ebc ≠ ecd := hebc.ne_of_not_mem hecd.inc_right hbd.symm hcd.symm
  have nbc_da : ebc ≠ eda := hebc.ne_of_not_mem heda.inc_left hbd.symm hcd.symm
  have nbc_a  : ebc ≠ ea  := hebc.ne_of_not_mem hea.inc_right hxbb hxcb
  have nbc_b  : ebc ≠ eb  := hebc.ne_of_not_mem heb.inc_right hybb hycb
  have nbc_c  : ebc ≠ ec  := hebc.ne_of_not_mem hec.inc_right hxbb hxcb
  have nbc_d  : ebc ≠ ed  := hebc.ne_of_not_mem hed.inc_right hybb hycb
  have ncd_da : ecd ≠ eda := hecd.ne_of_not_mem heda.inc_right hac had
  have ncd_a  : ecd ≠ ea  := hecd.ne_of_not_mem hea.inc_right hxcb hxdb
  have ncd_b  : ecd ≠ eb  := hecd.ne_of_not_mem heb.inc_right hycb hydb
  have ncd_c  : ecd ≠ ec  := hecd.ne_of_not_mem hec.inc_right hxcb hxdb
  have ncd_d  : ecd ≠ ed  := hecd.ne_of_not_mem hed.inc_right hycb hydb
  have nda_a  : eda ≠ ea  := heda.ne_of_not_mem hea.inc_right hxdb hxab
  have nda_b  : eda ≠ eb  := heda.ne_of_not_mem heb.inc_right hydb hyab
  have nda_c  : eda ≠ ec  := heda.ne_of_not_mem hec.inc_right hxdb hxab
  have nda_d  : eda ≠ ed  := heda.ne_of_not_mem hed.inc_right hydb hyab
  have na_b   : ea  ≠ eb  := hea.ne_of_not_mem heb.inc_left hab.symm hxbb.symm
  have na_c   : ea  ≠ ec  := hea_ec
  have na_d   : ea  ≠ ed  := hea.ne_of_not_mem hed.inc_left had.symm hxdb.symm
  have nb_c   : eb  ≠ ec  := heb.ne_of_not_mem hec.inc_left hbc.symm hycb.symm
  have nb_d   : eb  ≠ ed  := heb_ed
  have nc_d   : ec  ≠ ed  := hec.ne_of_not_mem hed.inc_left hcd.symm hxdb.symm
  -- Helper: check K-vertices coloring when ab,cd,ex,ey ↦ k0; eda,ec,eb ↦ k1; ea,ebc,ed ↦ k2
  have hK_col : ∀ (col : M.E → Fin 3) (k0 : Fin 3),
      col eab = k0 → col ecd = k0 → col ex = k0 → col ey = k0 →
      col eda = k0 + 1 → col ec = k0 + 1 → col eb = k0 + 1 →
      col ea = k0 + 2 → col ebc = k0 + 2 → col ed = k0 + 2 →
      ∀ w ∈ K, ∀ e₁ e₂ : M.E, e₁ ≠ e₂ → Inc M w e₁ → Inc M w e₂ → col e₁ ≠ col e₂ := by
    intro col k0 c_ab c_cd c_x c_y c_da c_c c_b c_a c_bc c_d w hw e₁ e₂ hne h1 h2
    have hk := fin3_other_two k0
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases ha_all e₁ h1 with rfl | rfl | rfl <;> rcases ha_all e₂ h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [c_ab, c_da]; exact hk.1.symm
      · rw [c_ab, c_a]; exact hk.2.1.symm
      · rw [c_da, c_ab]; exact hk.1
      · exact absurd rfl hne
      · rw [c_da, c_a]; exact hk.2.2
      · rw [c_a, c_ab]; exact hk.2.1
      · rw [c_a, c_da]; exact hk.2.2.symm
      · exact absurd rfl hne
    · rcases hb_all e₁ h1 with rfl | rfl | rfl <;> rcases hb_all e₂ h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [c_ab, c_bc]; exact hk.2.1.symm
      · rw [c_ab, c_b]; exact hk.1.symm
      · rw [c_bc, c_ab]; exact hk.2.1
      · exact absurd rfl hne
      · rw [c_bc, c_b]; exact hk.2.2.symm
      · rw [c_b, c_ab]; exact hk.1
      · rw [c_b, c_bc]; exact hk.2.2
      · exact absurd rfl hne
    · rcases hc_all e₁ h1 with rfl | rfl | rfl <;> rcases hc_all e₂ h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [c_bc, c_cd]; exact hk.2.1
      · rw [c_bc, c_c]; exact hk.2.2.symm
      · rw [c_cd, c_bc]; exact hk.2.1.symm
      · exact absurd rfl hne
      · rw [c_cd, c_c]; exact hk.1.symm
      · rw [c_c, c_bc]; exact hk.2.2
      · rw [c_c, c_cd]; exact hk.1
      · exact absurd rfl hne
    · rcases hd_all e₁ h1 with rfl | rfl | rfl <;> rcases hd_all e₂ h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [c_cd, c_da]; exact hk.1.symm
      · rw [c_cd, c_d]; exact hk.2.1.symm
      · rw [c_da, c_cd]; exact hk.1
      · exact absurd rfl hne
      · rw [c_da, c_d]; exact hk.2.2
      · rw [c_d, c_cd]; exact hk.2.1
      · rw [c_d, c_da]; exact hk.2.2.symm
      · exact absurd rfl hne
    · rcases hx_all e₁ h1 with rfl | rfl | rfl <;> rcases hx_all e₂ h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [c_a, c_c]; exact hk.2.2.symm
      · rw [c_a, c_x]; exact hk.2.1
      · rw [c_c, c_a]; exact hk.2.2
      · exact absurd rfl hne
      · rw [c_c, c_x]; exact hk.1
      · rw [c_x, c_a]; exact hk.2.1.symm
      · rw [c_x, c_c]; exact hk.1.symm
      · exact absurd rfl hne
    · rcases hy_all e₁ h1 with rfl | rfl | rfl <;> rcases hy_all e₂ h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [c_b, c_d]; exact hk.2.2
      · rw [c_b, c_y]; exact hk.1
      · rw [c_d, c_b]; exact hk.2.2.symm
      · exact absurd rfl hne
      · rw [c_d, c_y]; exact hk.2.1
      · rw [c_y, c_b]; exact hk.1.symm
      · rw [c_y, c_d]; exact hk.2.1.symm
      · exact absurd rfl hne
  by_cases hxy_eq : ex = ey
  · -- Subcase: `ex = ey` joins `x` and `y`, so `K` is an isolated `K_{3,3}` component!
    have hcut0 : cut M K = ∅ := by
      ext e; simp only [mem_cut, Finset.notMem_empty, iff_false]
      intro h
      have hincK : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e ∨ Inc M x e ∨ Inc M y e := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ⟨rfl | rfl | rfl | rfl | rfl | rfl, _⟩ | ⟨rfl | rfl | rfl | rfl | rfl | rfl, _⟩ <;> simp [Inc]
      have hbin : ∀ (u w : M.V), u ∈ K → w ∈ K → Ends M e u w → False := by
        intro u w hu hw he
        rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2 (ht ▸ hw)
        · exact h2 (hs ▸ hu)
        · exact h2 (ht ▸ hu)
        · exact h2 (hs ▸ hw)
      have haK : a ∈ K := by simp [K]
      have hbK : b ∈ K := by simp [K]
      have hcK : c ∈ K := by simp [K]
      have hdK : d ∈ K := by simp [K]
      have hxK : x ∈ K := by simp [K]
      have hyK : y ∈ K := by simp [K]
      have hex_ends : Ends M ex x y := by
        rcases hex_inc with h1 | h1 <;> rcases (hxy_eq ▸ hey_inc) with h2 | h2
        · exact absurd (h1.symm.trans h2) hxy
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.symm.trans h2) hxy
      rcases hincK with hi | hi | hi | hi | hi | hi
      · rcases ha_all e hi with rfl | rfl | rfl
        · exact hbin a b haK hbK heab
        · exact hbin d a hdK haK heda
        · exact hbin a x haK hxK hea
      · rcases hb_all e hi with rfl | rfl | rfl
        · exact hbin a b haK hbK heab
        · exact hbin b c hbK hcK hebc
        · exact hbin b y hbK hyK heb
      · rcases hc_all e hi with rfl | rfl | rfl
        · exact hbin b c hbK hcK hebc
        · exact hbin c d hcK hdK hecd
        · exact hbin c x hcK hxK hec
      · rcases hd_all e hi with rfl | rfl | rfl
        · exact hbin c d hcK hdK hecd
        · exact hbin d a hdK haK heda
        · exact hbin d y hdK hyK hed
      · rcases hx_all e hi with rfl | rfl | rfl
        · exact hbin a x haK hxK hea
        · exact hbin c x hcK hxK hec
        · exact hbin x y hxK hyK hex_ends
      · rcases hy_all e hi with rfl | rfl | rfl
        · exact hbin b y hbK hyK heb
        · exact hbin d y hdK hyK hed
        · exact hbin x y hxK hyK (hxy_eq ▸ hex_ends)
    let M' := deleteComp M K hcut0
    have hlt : Fintype.card M'.V < Fintype.card M.V := by
      change Fintype.card {w : M.V // w ∉ K} < Fintype.card M.V
      rw [card_compl_subtype K, hK_card]
      have hge : 6 ≤ Fintype.card M.V := by
        calc 6 = K.card := hK_card.symm
          _ ≤ Fintype.card M.V := Finset.card_le_univ K
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ K ∧ M.tgt e ∉ K then c' ⟨e, h⟩
      else if e = eda ∨ e = ec ∨ e = eb then 1
      else if e = ea ∨ e = ebc ∨ e = ed then 2
      else 0
    have hnotK : ∀ e, (∃ v ∈ K, Inc M v e) → ¬ (M.src e ∉ K ∧ M.tgt e ∉ K) := by
      rintro e ⟨v, hv, hinc⟩; rcases hinc with rfl | rfl
      · exact fun h => h.1 hv
      · exact fun h => h.2 hv
    have hex_ne : ex ≠ eda ∧ ex ≠ ec ∧ ex ≠ eb ∧ ex ≠ ea ∧ ex ≠ ebc ∧ ex ≠ ed := by
      refine ⟨?_, hex2, ?_, hex1, ?_, ?_⟩
      · intro h; subst h; exact hex_notC d (by simp [C]) heda.inc_left
      · intro h; subst h; exact hex_notC b (by simp [C]) heb.inc_left
      · intro h; subst h; exact hex_notC b (by simp [C]) hebc.inc_left
      · intro h; subst h; exact hex_notC d (by simp [C]) hed.inc_left
    refine ⟨col, ?_⟩
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    by_cases hwK : w ∈ K
    · refine hK_col col 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hwK e₁ e₂ hne hw1 hw2
      · simp [col, hnotK eab ⟨a, by simp [K], heab.inc_left⟩, nab_da, nab_c, nab_b, nab_a, nab_bc, nab_d]
      · simp [col, hnotK ecd ⟨c, by simp [K], hecd.inc_left⟩, ncd_da, ncd_c, ncd_b, ncd_a, nbc_cd.symm, ncd_d]
      · simp [col, hnotK ex ⟨x, by simp [K], hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1, hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      · rw [← hxy_eq]; simp [col, hnotK ex ⟨x, by simp [K], hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1, hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      · simp [col, hnotK eda ⟨d, by simp [K], heda.inc_left⟩]
      · simp [col, hnotK ec ⟨c, by simp [K], hec.inc_left⟩]
      · simp [col, hnotK eb ⟨b, by simp [K], heb.inc_left⟩]
      · simp [col, hnotK ea ⟨a, by simp [K], hea.inc_left⟩, nda_a.symm, na_c, na_b]
      · simp [col, hnotK ebc ⟨b, by simp [K], hebc.inc_left⟩, nbc_da, nbc_c, nbc_b]
      · simp [col, hnotK ed ⟨d, by simp [K], hed.inc_left⟩, nda_d.symm, nc_d.symm, nb_d.symm]
    · have h1 : M.src e₁ ∉ K ∧ M.tgt e₁ ∉ K := by
        have hnc : e₁ ∉ cut M K := by rw [hcut0]; simp
        rw [mem_cut] at hnc
        rcases hw1 with h | h
        · exact ⟨h.symm ▸ hwK, fun ht => hnc (Or.inr ⟨ht, h.symm ▸ hwK⟩)⟩
        · exact ⟨fun hs => hnc (Or.inl ⟨hs, h.symm ▸ hwK⟩), h.symm ▸ hwK⟩
      have h2 : M.src e₂ ∉ K ∧ M.tgt e₂ ∉ K := by
        have hnc : e₂ ∉ cut M K := by rw [hcut0]; simp
        rw [mem_cut] at hnc
        rcases hw2 with h | h
        · exact ⟨h.symm ▸ hwK, fun ht => hnc (Or.inr ⟨ht, h.symm ▸ hwK⟩)⟩
        · exact ⟨fun hs => hnc (Or.inl ⟨hs, h.symm ▸ hwK⟩), h.symm ▸ hwK⟩
      simp only [col, dif_pos h1, dif_pos h2]
      refine hc' ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) ⟨⟨w, hwK⟩, ?_, ?_⟩
      · rcases hw1 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rcases hw2 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
  · -- Subcase: `ex ≠ ey`, so `cut M K = {ex, ey}` is a 2-cut! Replace K by 1 edge!
    have hex_noty : ¬ Inc M y ex := fun h => by
      rcases hy_all ex h with rfl | rfl | rfl
      · exact hex_notC b (by simp [C]) heb.inc_left
      · exact hex_notC d (by simp [C]) hed.inc_left
      · exact hxy_eq rfl
    have hey_notx : ¬ Inc M x ey := fun h => by
      rcases hx_all ey h with rfl | rfl | rfl
      · exact hey_notC a (by simp [C]) hea.inc_left
      · exact hey_notC c (by simp [C]) hec.inc_left
      · exact hxy_eq rfl
    let x' : M.V := if M.src ex = x then M.tgt ex else M.src ex
    let y' : M.V := if M.src ey = y then M.tgt ey else M.src ey
    have hex_ends : Ends M ex x x' := by
      dsimp only [x']; rcases hex_inc with h | h
      · left; simp [h]
      · right; have hne : M.src ex ≠ x := fun h' => M.loopless ex (h'.trans h.symm); simp [h, hne]
    have hey_ends : Ends M ey y y' := by
      dsimp only [y']; rcases hey_inc with h | h
      · left; simp [h]
      · right; have hne : M.src ey ≠ y := fun h' => M.loopless ey (h'.trans h.symm); simp [h, hne]
    have hx'K : x' ∉ K := by
      intro h; simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h | h
      · exact hex_notC a (by simp [C]) (h ▸ hex_ends.inc_right)
      · exact hex_notC b (by simp [C]) (h ▸ hex_ends.inc_right)
      · exact hex_notC c (by simp [C]) (h ▸ hex_ends.inc_right)
      · exact hex_notC d (by simp [C]) (h ▸ hex_ends.inc_right)
      · exact hex_ends.ne h.symm
      · exact hex_noty (h ▸ hex_ends.inc_right)
    have hy'K : y' ∉ K := by
      intro h; simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h | h
      · exact hey_notC a (by simp [C]) (h ▸ hey_ends.inc_right)
      · exact hey_notC b (by simp [C]) (h ▸ hey_ends.inc_right)
      · exact hey_notC c (by simp [C]) (h ▸ hey_ends.inc_right)
      · exact hey_notC d (by simp [C]) (h ▸ hey_ends.inc_right)
      · exact hey_notx (h ▸ hey_ends.inc_right)
      · exact hey_ends.ne h.symm
    have hcutK : cut M K = {ex, ey} := by
      ext e; simp only [mem_cut, Finset.mem_insert, Finset.mem_singleton]
      have haK : a ∈ K := by simp [K]
      have hbK : b ∈ K := by simp [K]
      have hcK : c ∈ K := by simp [K]
      have hdK : d ∈ K := by simp [K]
      have hxK : x ∈ K := by simp [K]
      have hyK : y ∈ K := by simp [K]
      constructor
      · intro h
        have hincK : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e ∨ Inc M x e ∨ Inc M y e := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with ⟨rfl | rfl | rfl | rfl | rfl | rfl, _⟩ | ⟨rfl | rfl | rfl | rfl | rfl | rfl, _⟩ <;> simp [Inc]
        have hbin : ∀ (u w : M.V), u ∈ K → w ∈ K → Ends M e u w → False := by
          intro u w hu hw he
          rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · rcases h with ⟨_, hnt⟩ | ⟨_, hns⟩
            · exact hnt (ht ▸ hw)
            · exact hns (hs ▸ hu)
          · rcases h with ⟨_, hnt⟩ | ⟨_, hns⟩
            · exact hnt (ht ▸ hu)
            · exact hns (hs ▸ hw)
        rcases hincK with hi | hi | hi | hi | hi | hi
        · rcases ha_all e hi with rfl | rfl | rfl
          · exact False.elim (hbin a b haK hbK heab)
          · exact False.elim (hbin d a hdK haK heda)
          · exact False.elim (hbin a x haK hxK hea)
        · rcases hb_all e hi with rfl | rfl | rfl
          · exact False.elim (hbin a b haK hbK heab)
          · exact False.elim (hbin b c hbK hcK hebc)
          · exact False.elim (hbin b y hbK hyK heb)
        · rcases hc_all e hi with rfl | rfl | rfl
          · exact False.elim (hbin b c hbK hcK hebc)
          · exact False.elim (hbin c d hcK hdK hecd)
          · exact False.elim (hbin c x hcK hxK hec)
        · rcases hd_all e hi with rfl | rfl | rfl
          · exact False.elim (hbin c d hcK hdK hecd)
          · exact False.elim (hbin d a hdK haK heda)
          · exact False.elim (hbin d y hdK hyK hed)
        · rcases hx_all e hi with rfl | rfl | rfl
          · exact False.elim (hbin a x haK hxK hea)
          · exact False.elim (hbin c x hcK hxK hec)
          · exact Or.inl rfl
        · rcases hy_all e hi with rfl | rfl | rfl
          · exact False.elim (hbin b y hbK hyK heb)
          · exact False.elim (hbin d y hdK hyK hed)
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · rcases hex_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · exact Or.inl ⟨hs.symm ▸ hxK, ht.symm ▸ hx'K⟩
          · exact Or.inr ⟨ht.symm ▸ hxK, hs.symm ▸ hx'K⟩
        · rcases hey_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · exact Or.inl ⟨hs.symm ▸ hyK, ht.symm ▸ hy'K⟩
          · exact Or.inr ⟨ht.symm ▸ hyK, hs.symm ▸ hy'K⟩
    have hx'y' : x' ≠ y' := external_ne_of_two_cut M K ex ey hxy_eq x' y' hx'K hy'K
      ⟨x, by simp [K], hex_ends⟩ ⟨y, by simp [K], hey_ends⟩ hcutK
    let M' := replace2Cut M K ex ey hxy_eq x' y' hx'K hy'K hx'y'
      ⟨x, by simp [K], hex_ends⟩ ⟨y, by simp [K], hey_ends⟩ hcutK
    have hlt : Fintype.card M'.V < Fintype.card M.V := by
      change Fintype.card {w : M.V // w ∉ K} < Fintype.card M.V
      rw [card_compl_subtype K, hK_card]
      have hge : 6 ≤ Fintype.card M.V := by
        calc 6 = K.card := hK_card.symm
          _ ≤ Fintype.card M.V := Finset.card_le_univ K
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let k0 : Fin 3 := c' none
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ K ∧ M.tgt e ∉ K then c' (some ⟨e, h⟩)
      else if e = eda ∨ e = ec ∨ e = eb then k0 + 1
      else if e = ea ∨ e = ebc ∨ e = ed then k0 + 2
      else k0
    have hnotK : ∀ e, (∃ v ∈ K, Inc M v e) → ¬ (M.src e ∉ K ∧ M.tgt e ∉ K) := by
      rintro e ⟨v, hv, hinc⟩; rcases hinc with rfl | rfl
      · exact fun h => h.1 hv
      · exact fun h => h.2 hv
    have hex_ne : ex ≠ eda ∧ ex ≠ ec ∧ ex ≠ eb ∧ ex ≠ ea ∧ ex ≠ ebc ∧ ex ≠ ed :=
      ⟨fun h => hex_notC d (by simp [C]) (h ▸ heda.inc_left), hex2,
       fun h => hex_notC b (by simp [C]) (h ▸ heb.inc_left), hex1,
       fun h => hex_notC b (by simp [C]) (h ▸ hebc.inc_left),
       fun h => hex_notC d (by simp [C]) (h ▸ hed.inc_left)⟩
    have hey_ne : ey ≠ eda ∧ ey ≠ ec ∧ ey ≠ eb ∧ ey ≠ ea ∧ ey ≠ ebc ∧ ey ≠ ed :=
      ⟨fun h => hey_notC d (by simp [C]) (h ▸ heda.inc_left),
       fun h => hey_notC c (by simp [C]) (h ▸ hec.inc_left), hey1,
       fun h => hey_notC a (by simp [C]) (h ▸ hea.inc_left),
       fun h => hey_notC b (by simp [C]) (h ▸ hebc.inc_left), hey2⟩
    refine ⟨col, ?_⟩
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    by_cases hwK : w ∈ K
    · refine hK_col col k0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hwK e₁ e₂ hne hw1 hw2
      · simp [col, hnotK eab ⟨a, by simp [K], heab.inc_left⟩, nab_da, nab_c, nab_b, nab_a, nab_bc, nab_d]
      · simp [col, hnotK ecd ⟨c, by simp [K], hecd.inc_left⟩, ncd_da, ncd_c, ncd_b, ncd_a, nbc_cd.symm, ncd_d]
      · simp [col, hnotK ex ⟨x, by simp [K], hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1, hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      · simp [col, hnotK ey ⟨y, by simp [K], hey_inc⟩, hey_ne.1, hey_ne.2.1, hey_ne.2.2.1, hey_ne.2.2.2.1, hey_ne.2.2.2.2.1, hey_ne.2.2.2.2.2]
      · simp [col, hnotK eda ⟨d, by simp [K], heda.inc_left⟩]
      · simp [col, hnotK ec ⟨c, by simp [K], hec.inc_left⟩]
      · simp [col, hnotK eb ⟨b, by simp [K], heb.inc_left⟩]
      · simp [col, hnotK ea ⟨a, by simp [K], hea.inc_left⟩, nda_a.symm, na_c, na_b]
      · simp [col, hnotK ebc ⟨b, by simp [K], hebc.inc_left⟩, nbc_da, nbc_c, nbc_b]
      · simp [col, hnotK ed ⟨d, by simp [K], hed.inc_left⟩, nda_d.symm, nc_d.symm, nb_d.symm]
    · have hclass : ∀ e, Inc M w e →
          (M.src e ∉ K ∧ M.tgt e ∉ K) ∨ (e = ex ∧ w = x') ∨ (e = ey ∧ w = y') := by
        intro e he
        by_cases h : M.src e ∉ K ∧ M.tgt e ∉ K
        · exact Or.inl h
        · have hce : e ∈ cut M K := mem_cut_of_inc_not_mem hwK he h
          rw [hcutK, Finset.mem_insert, Finset.mem_singleton] at hce
          rcases hce with rfl | rfl
          · right; left; refine ⟨rfl, ?_⟩
            rcases hex_ends.other_eq he with rfl | rfl; exact absurd (by simp [K]) hwK; rfl
          · right; right; refine ⟨rfl, ?_⟩
            rcases hey_ends.other_eq he with rfl | rfl; exact absurd (by simp [K]) hwK; rfl
      have hcol_ex : col ex = k0 := by
        simp [col, hnotK ex ⟨x, by simp [K], hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1,
          hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      have hcol_ey : col ey = k0 := by
        simp [col, hnotK ey ⟨y, by simp [K], hey_inc⟩, hey_ne.1, hey_ne.2.1, hey_ne.2.2.1,
          hey_ne.2.2.2.1, hey_ne.2.2.2.2.1, hey_ne.2.2.2.2.2]
      rcases hclass e₁ hw1 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hclass e₂ hw2 with h2 | ⟨rfl, hwx⟩ | ⟨rfl, hwy⟩
      · simp only [col, dif_pos h1, dif_pos h2]
        refine hc' (some ⟨e₁, h1⟩) (some ⟨e₂, h2⟩)
          (fun h => hne (congrArg Subtype.val (Option.some.inj h))) ⟨⟨w, hwK⟩, ?_, ?_⟩
        · rcases hw1 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
        · rcases hw2 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rw [show col e₁ = c' (some ⟨e₁, h1⟩) by simp [col, dif_pos h1], hcol_ex]
        refine hc' (some ⟨e₁, h1⟩) none (Option.some_ne_none _) ⟨⟨w, hwK⟩, ?_, Or.inl (Subtype.ext hwx.symm)⟩
        · rcases hw1 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rw [show col e₁ = c' (some ⟨e₁, h1⟩) by simp [col, dif_pos h1], hcol_ey]
        refine hc' (some ⟨e₁, h1⟩) none (Option.some_ne_none _) ⟨⟨w, hwK⟩, ?_, Or.inr (Subtype.ext hwy.symm)⟩
        · rcases hw1 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rw [hcol_ex, show col e₂ = c' (some ⟨e₂, h2⟩) by simp [col, dif_pos h2]]
        refine hc' none (some ⟨e₂, h2⟩) (Option.some_ne_none _).symm ⟨⟨x', hx'K⟩, Or.inl rfl, ?_⟩
        · rcases hw2 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · exact absurd rfl hne
      · exact absurd hwy hx'y'
      · rw [hcol_ey, show col e₂ = c' (some ⟨e₂, h2⟩) by simp [col, dif_pos h2]]
        refine hc' none (some ⟨e₂, h2⟩) (Option.some_ne_none _).symm ⟨⟨y', hy'K⟩, Or.inr rfl, ?_⟩
        · rcases hw2 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · exact absurd hwx.symm hx'y'
      · exact absurd rfl hne

/-- Helper: Case 3 (4-cycle in a simple triangle-free cubic graph with `|V| ≤ 10`). -/
lemma color_of_c4 (M : MGraph) (hcard10 : Fintype.card M.V ≤ 10)
    (hsimple : IsSimple M) (hno3 : NoTriangle M)
    (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V → ∃ c', Is3Color M' c')
    (a b c d : M.V) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : MAdj M a b) (hbc : MAdj M b c) (hcd : MAdj M c d) (hda : MAdj M d a) :
    ∃ col, Is3Color M col := by
  classical
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have had_ne : a ≠ d := hda.ne.symm
  obtain ⟨eab, heab⟩ := hab
  obtain ⟨ebc, hebc⟩ := hbc
  obtain ⟨ecd, hecd⟩ := hcd
  obtain ⟨eda, heda⟩ := hda
  let C : Finset M.V := {a, b, c, d}
  have hC_card : C.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac, had_ne]),
      Finset.card_insert_of_notMem (by simp [hbc_ne, hbd]), Finset.card_pair hcd_ne]
  -- Extract unique 3rd spoke at each vertex of C, and prove its other endpoint is outside C!
  have hspoke : ∀ (x y z w : M.V) (exy exz : M.E),
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      Ends M exy x y → Ends M exz x z → MAdj M y w →
      ∃ ex : M.E, ∃ x' : M.V, Ends M ex x x' ∧ x' ∉ ({x, y, z, w} : Finset M.V) ∧
        ∀ e, Inc M x e → e = exy ∨ e = exz ∨ e = ex := by
    intro x y z w exy exz hxy hxz hxw hyz hyw hzw h1 h2 hyw_adj
    have h12 : exy ≠ exz := fun h => by
      subst h; rcases h1.other_eq h2.inc_right with rfl | rfl; exact hxz rfl; exact hyz rfl
    obtain ⟨ex, hex_inc, hex1, hex2, hall⟩ :=
      third_incident M x exy exz h12 h1.inc_left h2.inc_left
    let x' := if M.src ex = x then M.tgt ex else M.src ex
    have hex_ends : Ends M ex x x' := by
      dsimp only [x']; rcases hex_inc with h | h
      · left; simp [h]
      · right; have hne : M.src ex ≠ x := fun h' => M.loopless ex (h'.trans h.symm); simp [h, hne]
    refine ⟨ex, x', hex_ends, ?_, hall⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hex_ends.ne.symm, ?_, ?_, ?_⟩
    · intro h; exact hex1 (hsimple.eq_of_ends (h ▸ hex_ends) h1)
    · intro h; exact hex2 (hsimple.eq_of_ends (h ▸ hex_ends) h2)
    · intro h; exact hno3 x y w ⟨exy, h1⟩ hyw_adj ⟨ex, (h ▸ hex_ends).symm⟩
  obtain ⟨ea, a', hea, ha'C', ha_all⟩ :=
    hspoke a b d c eab eda hab_ne had_ne hac hbd hbc_ne hcd_ne.symm heab heda.symm ⟨ebc, hebc⟩
  obtain ⟨eb, b', heb, hb'C', hb_all⟩ :=
    hspoke b a c d eab ebc hab_ne.symm hbc_ne hbd hac had_ne hcd_ne heab.symm hebc ⟨eda, heda.symm⟩
  obtain ⟨ec, c', hec, hc'C', hc_all⟩ :=
    hspoke c b d a ebc ecd hbc_ne.symm hcd_ne hac.symm hbd hab_ne.symm had_ne.symm hebc.symm hecd ⟨eab, heab.symm⟩
  obtain ⟨ed, d', hed, hd'C', hd_all⟩ :=
    hspoke d c a b ecd eda hcd_ne.symm had_ne.symm hbd.symm hac.symm hbc_ne.symm hab_ne hecd.symm heda ⟨ebc, hebc.symm⟩
  have ha' : a' ∉ C := fun h => ha'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
  have hb' : b' ∉ C := fun h => hb'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
  have hc' : c' ∉ C := fun h => hc'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
  have hd' : d' ∉ C := fun h => hd'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
  -- Consecutive outer neighbors are distinct (otherwise triangle!).
  have ha'b' : a' ≠ b' := fun h => hno3 a b a' ⟨eab, heab⟩ ⟨eb, h ▸ heb⟩ ⟨ea, hea.symm⟩
  have hb'c' : b' ≠ c' := fun h => hno3 b c b' ⟨ebc, hebc⟩ ⟨ec, h ▸ hec⟩ ⟨eb, heb.symm⟩
  have hc'd' : c' ≠ d' := fun h => hno3 c d c' ⟨ecd, hecd⟩ ⟨ed, h ▸ hed⟩ ⟨ec, hec.symm⟩
  have hd'a' : d' ≠ a' := fun h => hno3 d a d' ⟨eda, heda⟩ ⟨ea, h ▸ hea⟩ ⟨ed, hed.symm⟩
  have hcutC : cut M C = {ea, eb, ec, ed} := by
    ext e; rw [mem_cut]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have haC : a ∈ C := by simp [C]
    have hbC : b ∈ C := by simp [C]
    have hcC : c ∈ C := by simp [C]
    have hdC : d ∈ C := by simp [C]
    constructor
    · intro h
      have hincC : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ⟨rfl | rfl | rfl | rfl, _⟩ | ⟨rfl | rfl | rfl | rfl, _⟩ <;> simp [Inc]
      rcases hincC with ha | hb | hc | hd
      · rcases ha_all e ha with rfl | rfl | rfl
        · rcases heab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [haC, hbC] at h
        · rcases heda with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hdC, haC] at h
        · exact Or.inl rfl
      · rcases hb_all e hb with rfl | rfl | rfl
        · rcases heab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [haC, hbC] at h
        · rcases hebc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hbC, hcC] at h
        · exact Or.inr (Or.inl rfl)
      · rcases hc_all e hc with rfl | rfl | rfl
        · rcases hebc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hbC, hcC] at h
        · rcases hecd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcC, hdC] at h
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hd_all e hd with rfl | rfl | rfl
        · rcases hecd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcC, hdC] at h
        · rcases heda with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hdC, haC] at h
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · rcases hea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨haC, ha'⟩; exact Or.inr ⟨haC, ha'⟩
      · rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hbC, hb'⟩; exact Or.inr ⟨hbC, hb'⟩
      · rcases hec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hcC, hc'⟩; exact Or.inr ⟨hcC, hc'⟩
      · rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨hdC, hd'⟩; exact Or.inr ⟨hdC, hd'⟩
  -- Key cut-counting helper for `H = M - C`:
  let V' := {v : M.V // v ∉ C}
  let E0 := {e : M.E // M.src e ∉ C ∧ M.tgt e ∉ C}
  let cutH (S' : Finset V') : Finset E0 :=
    Finset.univ.filter fun e =>
      ((⟨M.src e.1, e.2.1⟩ : V') ∈ S' ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ S') ∨
      ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ S' ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ S')
  -- For any S' ⊆ V', relate `cut M (S0)` and `cut M (S0 ∪ C)` to `cutH S'` + spokes!
  have hcut_lift : ∀ (S' : Finset V'),
      let S0 : Finset M.V := S'.image Subtype.val
      (cut M S0).card = (cutH S').card +
        (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M S0).card ∧
      (cut M (S0 ∪ C)).card = (cutH S').card +
        (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M (S0 ∪ C)).card := by
    intro S'
    let S0 : Finset M.V := S'.image Subtype.val
    have hiff : ∀ (x : V'), x.1 ∈ S0 ↔ x ∈ S' := fun x => by
      simp only [S0, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    have hsub : ∀ v ∈ S0, v ∉ C := by
      intro v hv; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hv; exact hw
    have hpart : ∀ (S : Finset M.V), (∀ v ∈ S, v ∉ C → v ∈ S0) → (∀ v ∈ S0, v ∈ S) →
        (∀ v ∈ C, v ∈ S) ∨ (∀ v ∈ C, v ∉ S) →
        (cut M S).card = (cutH S').card +
          (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M S).card := by
      intro S hS1 hS2 hC_side
      have hdisj : Disjoint ((cut M S).filter fun e => M.src e ∉ C ∧ M.tgt e ∉ C)
          (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M S) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 := (Finset.mem_filter.mp he1).2
        have h2 : e ∈ cut M C := by rw [hcutC]; exact (Finset.mem_filter.mp he2).1
        rw [mem_cut] at h2
        rcases h2 with ⟨hs, _⟩ | ⟨ht, _⟩
        · exact h1.1 hs
        · exact h1.2 ht
      have hunion : cut M S = ((cut M S).filter fun e => M.src e ∉ C ∧ M.tgt e ∉ C) ∪
          (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M S) := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          by_cases hb : M.src e ∉ C ∧ M.tgt e ∉ C
          · exact Or.inl ⟨he, hb⟩
          · right; refine ⟨?_, he⟩
            rw [← hcutC, mem_cut]
            by_contra hnc
            have hboth : M.src e ∈ C ∧ M.tgt e ∈ C := by
              rw [not_and_or, not_not, not_not] at hb
              rcases hb with hs | ht
              · exact ⟨hs, by_contra fun hnt => hnc (Or.inl ⟨hs, hnt⟩)⟩
              · exact ⟨by_contra fun hns => hnc (Or.inr ⟨ht, hns⟩), ht⟩
            rw [mem_cut] at he
            rcases hC_side with hCin | hCout
            · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h2 (hCin _ hboth.2)
              · exact h2 (hCin _ hboth.1)
            · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hCout _ hboth.1 h1
              · exact hCout _ hboth.2 h1
        · rintro (⟨he, _⟩ | ⟨_, he⟩) <;> exact he
      have hbij : ((cut M S).filter fun e => M.src e ∉ C ∧ M.tgt e ∉ C).card = (cutH S').card := by
        refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_
        · intro e he
          have ⟨hcutS, hb⟩ := Finset.mem_filter.mp he
          rw [mem_cut] at hcutS
          simp only [cutH, Finset.mem_filter, Finset.mem_univ, true_and]
          have hS_iff : ∀ (x : V'), x.1 ∈ S ↔ x ∈ S' := fun x =>
            ⟨fun hx => (hiff x).mp (hS1 x.1 hx x.2), fun hx => hS2 x.1 ((hiff x).mpr hx)⟩
          rw [← hS_iff ⟨M.src e, hb.1⟩, ← hS_iff ⟨M.tgt e, hb.2⟩]
          exact hcutS
        · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
        · intro ⟨e, hb⟩ he
          simp only [cutH, Finset.mem_filter, Finset.mem_univ, true_and] at he
          have hS_iff : ∀ (x : V'), x.1 ∈ S ↔ x ∈ S' := fun x =>
            ⟨fun hx => (hiff x).mp (hS1 x.1 hx x.2), fun hx => hS2 x.1 ((hiff x).mpr hx)⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨?_, hb⟩, rfl⟩
          rw [mem_cut, hS_iff ⟨M.src e, hb.1⟩, hS_iff ⟨M.tgt e, hb.2⟩]
          exact he
      conv_lhs => rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
    refine ⟨hpart S0 (fun _ h _ => h) (fun _ h => h) (Or.inr fun v hv hvS => hsub v hvS hv),
      hpart (S0 ∪ C) (fun v hv hvC => by simpa [hvC] using hv) (fun v hv => Finset.mem_union_left C hv)
        (Or.inl fun v hv => Finset.mem_union_right S0 hv)⟩
  -- Helper: compute the cardinality of the new-edges + cutH cut in `E0 ⊕ Fin 2`
  have hpair_cut : ∀ (p₁ q₁ p₂ q₂ : V') (S' : Finset V'),
      let src' : E0 ⊕ Fin 2 → V' := Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then p₁ else p₂)
      let tgt' : E0 ⊕ Fin 2 → V' := Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then q₁ else q₂)
      (Finset.univ.filter fun e => (src' e ∈ S' ∧ tgt' e ∉ S') ∨ (tgt' e ∈ S' ∧ src' e ∉ S')).card =
        (cutH S').card +
        (if (p₁ ∈ S' ∧ q₁ ∉ S') ∨ (q₁ ∈ S' ∧ p₁ ∉ S') then 1 else 0) +
        (if (p₂ ∈ S' ∧ q₂ ∉ S') ∨ (q₂ ∈ S' ∧ p₂ ∉ S') then 1 else 0) := by
    intro p₁ q₁ p₂ q₂ S'
    dsimp only
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, h10, cutH, Finset.card_filter]
    rw [add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : ((⟨M.src e.1, e.2.1⟩ : V') ∈ S' ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ S') ∨
          ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ S' ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ S') <;> simp [h]
    · by_cases h : (p₁ ∈ S' ∧ q₁ ∉ S') ∨ (q₁ ∈ S' ∧ p₁ ∉ S') <;> simp [h]
    · by_cases h : (p₂ ∈ S' ∧ q₂ ∉ S') ∨ (q₂ ∈ S' ∧ p₂ ∉ S') <;> simp [h]
  -- Helper: spoke membership in `cut M S0` and `cut M (S0 ∪ C)`
  have hsp_S0 : ∀ (S' : Finset V') (e : M.E) (x : M.V) (y : V'), x ∈ C → Ends M e x y.1 →
      (e ∈ cut M (S'.image Subtype.val) ↔ y ∈ S') ∧
      (e ∈ cut M (S'.image Subtype.val ∪ C) ↔ y ∉ S') := by
    intro S' e x y hx he
    have hiff : y.1 ∈ S'.image Subtype.val ↔ y ∈ S' := by
      simp only [Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨y.2, hy⟩⟩
    have hx_not : x ∉ S'.image Subtype.val := by
      intro h; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp h; exact hw hx
    constructor
    · rw [mem_cut]; rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, hx_not, hiff]
    · rw [mem_cut]; rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, hx, y.2, hiff]
  have hsp_ne : ea ≠ eb ∧ ea ≠ ec ∧ ea ≠ ed ∧ eb ≠ ec ∧ eb ≠ ed ∧ ec ≠ ed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h; subst h
    · rcases hea.other_eq heb.inc_left with rfl | rfl <;> [exact hab_ne rfl; exact ha' (by simp [C])]
    · rcases hea.other_eq hec.inc_left with rfl | rfl <;> [exact hac rfl; exact ha' (by simp [C])]
    · rcases hea.other_eq hed.inc_left with rfl | rfl <;> [exact had_ne rfl; exact ha' (by simp [C])]
    · rcases heb.other_eq hec.inc_left with rfl | rfl <;> [exact hbc_ne rfl; exact hb' (by simp [C])]
    · rcases heb.other_eq hed.inc_left with rfl | rfl <;> [exact hbd rfl; exact hb' (by simp [C])]
    · rcases hec.other_eq hed.inc_left with rfl | rfl <;> [exact hcd_ne rfl; exact hc' (by simp [C])]
  have h4filt : ∀ (P : M.E → Prop) [DecidablePred P],
      (({ea, eb, ec, ed} : Finset M.E).filter P).card =
        (if P ea then 1 else 0) + (if P eb then 1 else 0) +
        (if P ec then 1 else 0) + (if P ed then 1 else 0) := by
    intro P _
    rw [Finset.card_filter,
      Finset.sum_insert (by simp [hsp_ne.1, hsp_ne.2.1, hsp_ne.2.2.1]),
      Finset.sum_insert (by simp [hsp_ne.2.2.2.1, hsp_ne.2.2.2.2.1]),
      Finset.sum_insert (by simp [hsp_ne.2.2.2.2.2]),
      Finset.sum_singleton]
    omega
  -- Now split on coincidences among {a', b', c', d'}:
  by_cases hac' : a' = c'
  · by_cases hbd' : b' = d'
    · -- Subcase 3a: a' = c' and b' = d' -> K_{3,3} block!
      exact color_of_k33_block M hsimple ih a b c d a' b' eab ebc ecd eda ea eb ec ed
        hab_ne hac had_ne hbc_ne hbd hcd_ne ha'b' ha' hb' heab hebc hecd heda hea heb
        (hac' ▸ hec) (hbd' ▸ hed) ha_all hb_all hc_all hd_all
    · -- Subcase 3b: a' = c' and b' ≠ d' -> pair (a', b') and (c', d') ALWAYS has no 1-cut!
      refine color_of_c4_pair M ih a b c d a' b' c' d' eab ebc ecd eda ea eb ec ed
        hab_ne hac had_ne hbc_ne hbd hcd_ne heab hebc hecd heda hea heb hec hed
        ha' hb' hc' hd' ha'b' hc'd' ha_all hb_all hc_all hd_all ?_
      intro S'
      dsimp only
      intro h1
      rw [hpair_cut ⟨a', ha'⟩ ⟨b', hb'⟩ ⟨c', hc'⟩ ⟨d', hd'⟩ S'] at h1
      have ⟨hS0, hSC⟩ := hcut_lift S'
      rw [h4filt] at hS0 hSC
      have ha_m := hsp_S0 S' ea a ⟨a', ha'⟩ (by simp [C]) hea
      have hb_m := hsp_S0 S' eb b ⟨b', hb'⟩ (by simp [C]) heb
      have hc_m := hsp_S0 S' ec c ⟨c', hc'⟩ (by simp [C]) hec
      have hd_m := hsp_S0 S' ed d ⟨d', hd'⟩ (by simp [C]) hed
      have hne0 := no1cut_cut M (S'.image Subtype.val)
      have hneC := no1cut_cut M (S'.image Subtype.val ∪ C)
      have hac_sub : (⟨a', ha'⟩ : V') = ⟨c', hc'⟩ := Subtype.ext hac'
      rw [← hac_sub] at h1 hc_m
      by_cases hA : (⟨a', ha'⟩ : V') ∈ S' <;>
        by_cases hB : (⟨b', hb'⟩ : V') ∈ S' <;>
        by_cases hD : (⟨d', hd'⟩ : V') ∈ S' <;>
        simp only [hA, hB, hD, ha_m, hb_m, hc_m, hd_m, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, or_self, or_true, or_false, ↓reduceIte] at h1 hS0 hSC <;>
        omega
  · by_cases hbd' : b' = d'
    · -- Subcase 3b': b' = d' and a' ≠ c' -> pair (b', c') and (d', a') (rotated cycle b,c,d,a)!
      refine color_of_c4_pair M ih b c d a b' c' d' a' ebc ecd eda eab eb ec ed ea
        hbc_ne hbd hab_ne.symm hcd_ne hac.symm had_ne.symm hebc hecd heda heab heb hec hed hea
        (fun h => hb' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
        (fun h => hc' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
        (fun h => hd' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
        (fun h => ha' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
        hb'c' hd'a'
        (fun e he => by rcases hb_all e he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        hc_all
        hd_all
        (fun e he => by rcases ha_all e he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        ?_
      -- Transport S' to V' via C_rot = C
      intro S'_rot
      dsimp only
      intro h1
      have hCeq : ({b, c, d, a} : Finset M.V) = C := by
        ext v; simp only [C, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      let eV : {v : M.V // v ∉ ({b, c, d, a} : Finset M.V)} ≃ V' :=
        Equiv.subtypeEquivRight (fun v => by rw [hCeq])
      let S' : Finset V' := S'_rot.map eV.toEmbedding
      have h1' : (cutH S').card +
          (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
              ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) +
          (if ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') ∨
              ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') then 1 else 0) = 1 := by
        have hb'_rot : b' ∉ ({b, c, d, a} : Finset M.V) := hCeq.symm ▸ hb'
        have hc'_rot : c' ∉ ({b, c, d, a} : Finset M.V) := hCeq.symm ▸ hc'
        have hd'_rot : d' ∉ ({b, c, d, a} : Finset M.V) := hCeq.symm ▸ hd'
        have ha'_rot : a' ∉ ({b, c, d, a} : Finset M.V) := hCeq.symm ▸ ha'
        have hsum_rot : (Finset.univ.filter fun e :
              {e : M.E // M.src e ∉ ({b, c, d, a} : Finset M.V) ∧ M.tgt e ∉ ({b, c, d, a} : Finset M.V)} ⊕ Fin 2 =>
              (Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then ⟨b', hb'_rot⟩ else ⟨d', hd'_rot⟩) e ∈ S'_rot ∧
               Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then ⟨c', hc'_rot⟩ else ⟨a', ha'_rot⟩) e ∉ S'_rot) ∨
              (Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then ⟨c', hc'_rot⟩ else ⟨a', ha'_rot⟩) e ∈ S'_rot ∧
               Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then ⟨b', hb'_rot⟩ else ⟨d', hd'_rot⟩) e ∉ S'_rot)).card =
            (cutH S').card +
            (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
                ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) +
            (if ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') ∨
                ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') then 1 else 0) := by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          have hmem : ∀ (v : M.V) (hv1 : v ∉ ({b, c, d, a} : Finset M.V)) (hv2 : v ∉ C),
              (⟨v, hv1⟩ : {v : M.V // v ∉ ({b, c, d, a} : Finset M.V)}) ∈ S'_rot ↔ (⟨v, hv2⟩ : V') ∈ S' := by
            intro v hv1 hv2
            simp only [S', Finset.mem_map, Equiv.toEmbedding_apply, eV]
            constructor
            · intro h; exact ⟨⟨v, hv1⟩, h, rfl⟩
            · rintro ⟨⟨w, hw⟩, hwS, heq⟩
              have hvw : w = v := congrArg Subtype.val heq
              subst hvw; exact hwS
          rw [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]
          refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
          · dsimp only [cutH]
            rw [Finset.card_filter]
            refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by rw [hCeq]) _ _ (fun x => ?_)
            dsimp only [Sum.elim, Equiv.subtypeEquivRight_apply]
            have hms := hmem (M.src x.1) x.2.1 (hCeq ▸ x.2.1)
            have hmt := hmem (M.tgt x.1) x.2.2 (hCeq ▸ x.2.2)
            by_cases hs : (⟨M.src x.1, hCeq ▸ x.2.1⟩ : V') ∈ S' <;>
              by_cases ht : (⟨M.tgt x.1, hCeq ▸ x.2.2⟩ : V') ∈ S' <;>
              simp [hms, hmt, hs, ht]
          · dsimp only [Sum.elim]
            have hmb := hmem b' hb'_rot hb'
            have hmc := hmem c' hc'_rot hc'
            by_cases hbS : (⟨b', hb'⟩ : V') ∈ S' <;>
              by_cases hcS : (⟨c', hc'⟩ : V') ∈ S' <;>
              simp [hmb, hmc, hbS, hcS]
          · dsimp only [Sum.elim]
            have hmd := hmem d' hd'_rot hd'
            have hma := hmem a' ha'_rot ha'
            by_cases hdS : (⟨d', hd'⟩ : V') ∈ S' <;>
              by_cases haS : (⟨a', ha'⟩ : V') ∈ S' <;>
              simp [h10, hmd, hma, hdS, haS]
        exact hsum_rot.symm.trans h1
      have ⟨hS0, hSC⟩ := hcut_lift S'
      rw [h4filt] at hS0 hSC
      have ha_m := hsp_S0 S' ea a ⟨a', ha'⟩ (by simp [C]) hea
      have hb_m := hsp_S0 S' eb b ⟨b', hb'⟩ (by simp [C]) heb
      have hc_m := hsp_S0 S' ec c ⟨c', hc'⟩ (by simp [C]) hec
      have hd_m := hsp_S0 S' ed d ⟨d', hd'⟩ (by simp [C]) hed
      have hne0 := no1cut_cut M (S'.image Subtype.val)
      have hneC := no1cut_cut M (S'.image Subtype.val ∪ C)
      have hbd_sub : (⟨b', hb'⟩ : V') = ⟨d', hd'⟩ := Subtype.ext hbd'
      rw [← hbd_sub] at h1' hd_m
      by_cases hA : (⟨a', ha'⟩ : V') ∈ S' <;>
        by_cases hB : (⟨b', hb'⟩ : V') ∈ S' <;>
        by_cases hC : (⟨c', hc'⟩ : V') ∈ S' <;>
        simp only [hA, hB, hC, ha_m, hb_m, hc_m, hd_m, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, or_self, or_true, or_false, ↓reduceIte] at h1' hS0 hSC <;>
        omega
    · -- Subcase 3c: a', b', c', d' are PAIRWISE DISTINCT!
      -- Either pairing 1 `(a'b', c'd')` has no 1-cut, OR pairing 2 `(a'd', b'c')` has no 1-cut!
      by_cases hG1 : ∀ S' : Finset V',
          (cutH S').card +
          (if ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') ∨
              ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') then 1 else 0) +
          (if ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') ∨
              ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') then 1 else 0) ≠ 1
      · refine color_of_c4_pair M ih a b c d a' b' c' d' eab ebc ecd eda ea eb ec ed
          hab_ne hac had_ne hbc_ne hbd hcd_ne heab hebc hecd heda hea heb hec hed
          ha' hb' hc' hd' ha'b' hc'd' ha_all hb_all hc_all hd_all ?_
        intro S'
        dsimp only
        rw [hpair_cut ⟨a', ha'⟩ ⟨b', hb'⟩ ⟨c', hc'⟩ ⟨d', hd'⟩ S']
        exact hG1 S'
      · by_cases hG2 : ∀ S' : Finset V',
            (cutH S').card +
            (if ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') ∨
                ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') then 1 else 0) +
            (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
                ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) ≠ 1
        · -- Apply color_of_c4_pair to the reversed cycle (a, d, c, b)!
          refine color_of_c4_pair M ih a d c b a' d' c' b' eda ecd ebc eab ea ed ec eb
            had_ne hac hab_ne hcd_ne.symm hbd.symm hbc_ne.symm heda.symm hecd.symm hebc.symm heab.symm
            hea hed hec heb
            (fun h => ha' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
            (fun h => hd' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
            (fun h => hc' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
            (fun h => hb' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))
            hd'a'.symm hb'c'.symm
            (fun e he => by rcases ha_all e he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
            (fun e he => by rcases hd_all e he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
            (fun e he => by rcases hc_all e he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
            (fun e he => by rcases hb_all e he with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl))
            ?_
          intro S'_rev
          dsimp only
          have hCeq : ({a, d, c, b} : Finset M.V) = C := by
            ext v; simp only [C, Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
          let eV : {v : M.V // v ∉ ({a, d, c, b} : Finset M.V)} ≃ V' :=
            Equiv.subtypeEquivRight (fun v => by rw [hCeq])
          let S' : Finset V' := S'_rev.map eV.toEmbedding
          have ha'_rev : a' ∉ ({a, d, c, b} : Finset M.V) := hCeq.symm ▸ ha'
          have hd'_rev : d' ∉ ({a, d, c, b} : Finset M.V) := hCeq.symm ▸ hd'
          have hc'_rev : c' ∉ ({a, d, c, b} : Finset M.V) := hCeq.symm ▸ hc'
          have hb'_rev : b' ∉ ({a, d, c, b} : Finset M.V) := hCeq.symm ▸ hb'
          have heq_cut : (Finset.univ.filter fun e :
                {e : M.E // M.src e ∉ ({a, d, c, b} : Finset M.V) ∧ M.tgt e ∉ ({a, d, c, b} : Finset M.V)} ⊕ Fin 2 =>
                (Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then ⟨a', ha'_rev⟩ else ⟨c', hc'_rev⟩) e ∈ S'_rev ∧
                 Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then ⟨d', hd'_rev⟩ else ⟨b', hb'_rev⟩) e ∉ S'_rev) ∨
                (Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then ⟨d', hd'_rev⟩ else ⟨b', hb'_rev⟩) e ∈ S'_rev ∧
                 Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then ⟨a', ha'_rev⟩ else ⟨c', hc'_rev⟩) e ∉ S'_rev)).card =
              (cutH S').card +
              (if ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') ∨
                  ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') then 1 else 0) +
              (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
                  ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) := by
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have hmem : ∀ (v : M.V) (hv1 : v ∉ ({a, d, c, b} : Finset M.V)) (hv2 : v ∉ C),
                (⟨v, hv1⟩ : {v : M.V // v ∉ ({a, d, c, b} : Finset M.V)}) ∈ S'_rev ↔ (⟨v, hv2⟩ : V') ∈ S' := by
              intro v hv1 hv2
              simp only [S', Finset.mem_map, Equiv.toEmbedding_apply, eV]
              constructor
              · intro h; exact ⟨⟨v, hv1⟩, h, rfl⟩
              · rintro ⟨⟨w, hw⟩, hwS, heq⟩
                have hvw : w = v := congrArg Subtype.val heq
                subst hvw; exact hwS
            rw [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]
            refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
            · dsimp only [cutH]
              rw [Finset.card_filter]
              refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by rw [hCeq]) _ _ (fun x => ?_)
              dsimp only [Sum.elim, Equiv.subtypeEquivRight_apply]
              have hms := hmem (M.src x.1) x.2.1 (hCeq ▸ x.2.1)
              have hmt := hmem (M.tgt x.1) x.2.2 (hCeq ▸ x.2.2)
              by_cases hs : (⟨M.src x.1, hCeq ▸ x.2.1⟩ : V') ∈ S' <;>
                by_cases ht : (⟨M.tgt x.1, hCeq ▸ x.2.2⟩ : V') ∈ S' <;>
                simp [hms, hmt, hs, ht]
            · dsimp only [Sum.elim]
              have hma := hmem a' ha'_rev ha'
              have hmd := hmem d' hd'_rev hd'
              by_cases haS : (⟨a', ha'⟩ : V') ∈ S' <;>
                by_cases hdS : (⟨d', hd'⟩ : V') ∈ S' <;>
                simp [hma, hmd, haS, hdS]
            · dsimp only [Sum.elim]
              have hmc := hmem c' hc'_rev hc'
              have hmb := hmem b' hb'_rev hb'
              by_cases hcS : (⟨c', hc'⟩ : V') ∈ S' <;>
                by_cases hbS : (⟨b', hb'⟩ : V') ∈ S' <;>
                simp [h10, hmc, hmb, hcS, hbS]
          rw [heq_cut]
          exact hG2 S'
        · -- BOTH pairings have a 1-cut! Derive `12 ≤ Fintype.card M.V` contradicting `≤ 10`!
          exfalso
          push Not at hG1 hG2
          obtain ⟨S1_raw, hS1_raw⟩ := hG1
          obtain ⟨S2_raw, hS2_raw⟩ := hG2
          -- Normalize so `a' ∈ S1` and `a' ∈ S2` (taking complements preserves cutH and crossings).
          have hcutH_compl : ∀ S : Finset V', cutH Sᶜ = cutH S := fun S => by
            ext e; simp only [cutH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
            exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
              fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
          let S1 : Finset V' := if (⟨a', ha'⟩ : V') ∈ S1_raw then S1_raw else S1_rawᶜ
          let S2 : Finset V' := if (⟨a', ha'⟩ : V') ∈ S2_raw then S2_raw else S2_rawᶜ
          have hA1 : (⟨a', ha'⟩ : V') ∈ S1 := by dsimp only [S1]; split_ifs with h <;> simp [h]
          have hA2 : (⟨a', ha'⟩ : V') ∈ S2 := by dsimp only [S2]; split_ifs with h <;> simp [h]
          have hcompl_cross : ∀ (S : Finset V') (u w : V'),
              ((u ∈ Sᶜ ∧ w ∉ Sᶜ) ∨ (w ∈ Sᶜ ∧ u ∉ Sᶜ)) ↔ ((u ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ u ∉ S)) := by
            intro S u w; simp only [Finset.mem_compl, not_not]
            exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
              fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
          have hS1 : (cutH S1).card +
              (if ((⟨a', ha'⟩ : V') ∈ S1 ∧ (⟨b', hb'⟩ : V') ∉ S1) ∨
                  ((⟨b', hb'⟩ : V') ∈ S1 ∧ (⟨a', ha'⟩ : V') ∉ S1) then 1 else 0) +
              (if ((⟨c', hc'⟩ : V') ∈ S1 ∧ (⟨d', hd'⟩ : V') ∉ S1) ∨
                  ((⟨d', hd'⟩ : V') ∈ S1 ∧ (⟨c', hc'⟩ : V') ∉ S1) then 1 else 0) = 1 := by
            by_cases h : (⟨a', ha'⟩ : V') ∈ S1_raw
            · simp only [S1, if_pos h]; exact hS1_raw
            · simp only [S1, if_neg h, hcutH_compl, hcompl_cross]; exact hS1_raw
          have hS2 : (cutH S2).card +
              (if ((⟨a', ha'⟩ : V') ∈ S2 ∧ (⟨d', hd'⟩ : V') ∉ S2) ∨
                  ((⟨d', hd'⟩ : V') ∈ S2 ∧ (⟨a', ha'⟩ : V') ∉ S2) then 1 else 0) +
              (if ((⟨b', hb'⟩ : V') ∈ S2 ∧ (⟨c', hc'⟩ : V') ∉ S2) ∨
                  ((⟨c', hc'⟩ : V') ∈ S2 ∧ (⟨b', hb'⟩ : V') ∉ S2) then 1 else 0) = 1 := by
            by_cases h : (⟨a', ha'⟩ : V') ∈ S2_raw
            · simp only [S2, if_pos h]; exact hS2_raw
            · simp only [S2, if_neg h, hcutH_compl, hcompl_cross]; exact hS2_raw
          -- Deduce exact memberships in S1 and S2 + `(cutH S1).card = 1`, `(cutH S2).card = 1`!
          have h1_info : (⟨b', hb'⟩ : V') ∈ S1 ∧ (⟨c', hc'⟩ : V') ∉ S1 ∧ (⟨d', hd'⟩ : V') ∉ S1 ∧
              (cutH S1).card = 1 := by
            have ⟨hS0, hSC⟩ := hcut_lift S1
            rw [h4filt] at hS0 hSC
            have ha_m := hsp_S0 S1 ea a ⟨a', ha'⟩ (by simp [C]) hea
            have hb_m := hsp_S0 S1 eb b ⟨b', hb'⟩ (by simp [C]) heb
            have hc_m := hsp_S0 S1 ec c ⟨c', hc'⟩ (by simp [C]) hec
            have hd_m := hsp_S0 S1 ed d ⟨d', hd'⟩ (by simp [C]) hed
            have hne0 := no1cut_cut M (S1.image Subtype.val)
            have hneC := no1cut_cut M (S1.image Subtype.val ∪ C)
            by_cases hB : (⟨b', hb'⟩ : V') ∈ S1 <;>
              by_cases hC1 : (⟨c', hc'⟩ : V') ∈ S1 <;>
              by_cases hD : (⟨d', hd'⟩ : V') ∈ S1 <;>
              simp only [hA1, hB, hC1, hD, ha_m, hb_m, hc_m, hd_m, not_true_eq_false,
                not_false_eq_true, and_true, and_false, true_and, false_and, or_self,
                or_true, or_false, ↓reduceIte] at hS1 hS0 hSC <;>
              first | omega | exact ⟨hB, hC1, hD, by omega⟩
          have h2_info : (⟨d', hd'⟩ : V') ∈ S2 ∧ (⟨b', hb'⟩ : V') ∉ S2 ∧ (⟨c', hc'⟩ : V') ∉ S2 ∧
              (cutH S2).card = 1 := by
            have ⟨hS0, hSC⟩ := hcut_lift S2
            rw [h4filt] at hS0 hSC
            have ha_m := hsp_S0 S2 ea a ⟨a', ha'⟩ (by simp [C]) hea
            have hb_m := hsp_S0 S2 eb b ⟨b', hb'⟩ (by simp [C]) heb
            have hc_m := hsp_S0 S2 ec c ⟨c', hc'⟩ (by simp [C]) hec
            have hd_m := hsp_S0 S2 ed d ⟨d', hd'⟩ (by simp [C]) hed
            have hne0 := no1cut_cut M (S2.image Subtype.val)
            have hneC := no1cut_cut M (S2.image Subtype.val ∪ C)
            by_cases hB : (⟨b', hb'⟩ : V') ∈ S2 <;>
              by_cases hC1 : (⟨c', hc'⟩ : V') ∈ S2 <;>
              by_cases hD : (⟨d', hd'⟩ : V') ∈ S2 <;>
              simp only [hA2, hB, hC1, hD, ha_m, hb_m, hc_m, hd_m, not_true_eq_false,
                not_false_eq_true, and_true, and_false, true_and, false_and, or_self,
                or_true, or_false, ↓reduceIte] at hS2 hS0 hSC <;>
              first | omega | exact ⟨hD, hB, hC1, by omega⟩
          -- Form the 4 disjoint quadrants in V'
          let Q1 : Finset V' := S1 ∩ S2
          let Q2 : Finset V' := S1 \ S2
          let Q3 : Finset V' := S1ᶜ ∩ S2ᶜ
          let Q4 : Finset V' := S2 \ S1
          have hQ1_ne : Q1.Nonempty := ⟨⟨a', ha'⟩, Finset.mem_inter.mpr ⟨hA1, hA2⟩⟩
          have hQ2_ne : Q2.Nonempty := ⟨⟨b', hb'⟩, Finset.mem_sdiff.mpr ⟨h1_info.1, h2_info.2.1⟩⟩
          have hQ3_ne : Q3.Nonempty := ⟨⟨c', hc'⟩, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h1_info.2.1, Finset.mem_compl.mpr h2_info.2.2.1⟩⟩
          have hQ4_ne : Q4.Nonempty := ⟨⟨d', hd'⟩, Finset.mem_sdiff.mpr ⟨h2_info.1, h1_info.2.2.1⟩⟩
          -- Every quadrant has `1` spoke to C, so `(cut M (Qi.image val)).card = (cutH Qi).card + 1`.
          have hQ_cut : ∀ (Q : Finset V') (hsp : ((if (⟨a', ha'⟩ : V') ∈ Q then 1 else 0) +
              (if (⟨b', hb'⟩ : V') ∈ Q then 1 else 0) + (if (⟨c', hc'⟩ : V') ∈ Q then 1 else 0) +
              (if (⟨d', hd'⟩ : V') ∈ Q then 1 else 0)) = 1),
              (cut M (Q.image Subtype.val)).card = (cutH Q).card + 1 ∧ 1 ≤ (cutH Q).card := by
            intro Q hsp
            have h1 := (hcut_lift Q).1
            rw [h4filt] at h1
            have ha_m := (hsp_S0 Q ea a ⟨a', ha'⟩ (by simp [C]) hea).1
            have hb_m := (hsp_S0 Q eb b ⟨b', hb'⟩ (by simp [C]) heb).1
            have hc_m := (hsp_S0 Q ec c ⟨c', hc'⟩ (by simp [C]) hec).1
            have hd_m := (hsp_S0 Q ed d ⟨d', hd'⟩ (by simp [C]) hed).1
            simp only [ha_m, hb_m, hc_m, hd_m] at h1
            have hne := no1cut_cut M (Q.image Subtype.val)
            omega
          have hQ1_c := hQ_cut Q1 (by simp [Q1, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          have hQ2_c := hQ_cut Q2 (by simp [Q2, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          have hQ3_c := hQ_cut Q3 (by simp [Q3, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          have hQ4_c := hQ_cut Q4 (by simp [Q4, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          -- Sum of `(cutH Qi).card` ≤ 2 * `(cutH S1 ∪ cutH S2).card` ≤ 4!
          have hsum_cutH : (cutH Q1).card + (cutH Q2).card + (cutH Q3).card + (cutH Q4).card ≤ 4 := by
            have hle : (cutH Q1).card + (cutH Q2).card + (cutH Q3).card + (cutH Q4).card ≤
                2 * (cutH S1 ∪ cutH S2).card := by
              have hle_sum : (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q1 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q1) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q1 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q1) then 1 else 0) +
                  (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q2 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q2) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q2 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q2) then 1 else 0) +
                  (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q3 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q3) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q3 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q3) then 1 else 0) +
                  (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q4 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q4) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q4 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q4) then 1 else 0) ≤
                  ∑ e : E0, if e ∈ cutH S1 ∪ cutH S2 then 2 else 0 := by
                simp only [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun e _ => ?_
                simp only [Finset.mem_union, cutH, Finset.mem_filter, Finset.mem_univ, true_and,
                  Q1, Q2, Q3, Q4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]
                by_cases hs1 : (⟨M.src e.1, e.2.1⟩ : V') ∈ S1 <;>
                  by_cases hs2 : (⟨M.src e.1, e.2.1⟩ : V') ∈ S2 <;>
                  by_cases ht1 : (⟨M.tgt e.1, e.2.2⟩ : V') ∈ S1 <;>
                  by_cases ht2 : (⟨M.tgt e.1, e.2.2⟩ : V') ∈ S2 <;>
                  simp [hs1, hs2, ht1, ht2]
              have hrhs : (∑ e : E0, if e ∈ cutH S1 ∪ cutH S2 then 2 else 0) =
                  2 * (cutH S1 ∪ cutH S2).card := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, smul_eq_mul, mul_comm]
              have hlhs : (cutH Q1).card + (cutH Q2).card + (cutH Q3).card + (cutH Q4).card =
                  (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q1 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q1) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q1 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q1) then 1 else 0) +
                  (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q2 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q2) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q2 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q2) then 1 else 0) +
                  (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q3 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q3) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q3 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q3) then 1 else 0) +
                  (∑ e : E0, if ((⟨M.src e.1, e.2.1⟩ : V') ∈ Q4 ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ Q4) ∨ ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ Q4 ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ Q4) then 1 else 0) := by
                simp only [cutH, Finset.card_filter]
              rw [hlhs]
              exact hle_sum.trans_eq hrhs
            have hun : (cutH S1 ∪ cutH S2).card ≤ (cutH S1).card + (cutH S2).card :=
              Finset.card_union_le _ _
            have h12 : (cutH S1).card = 1 ∧ (cutH S2).card = 1 := ⟨h1_info.2.2.2, h2_info.2.2.2⟩
            omega
          -- Therefore every quadrant has `(cutH Qi).card = 1`, hence `(cut M (Qi.image val)).card = 2`,
          -- hence `Even Qi.card` and `2 ≤ Qi.card`!
          have hQ_ge2 : ∀ Q : Finset V', Q.Nonempty → (cut M (Q.image Subtype.val)).card = 2 → 2 ≤ Q.card := by
            intro Q hne hc2
            have hev := even_card_of_even_cut M (Q.image Subtype.val) (by rw [hc2]; exact ⟨1, rfl⟩)
            rw [Finset.card_image_of_injective _ Subtype.val_injective] at hev
            rcases hev with ⟨m, hm⟩
            have hpos : 0 < Q.card := hne.card_pos
            omega
          have hq1 : 2 ≤ Q1.card := hQ_ge2 Q1 hQ1_ne (by omega)
          have hq2 : 2 ≤ Q2.card := hQ_ge2 Q2 hQ2_ne (by omega)
          have hq3 : 2 ≤ Q3.card := hQ_ge2 Q3 hQ3_ne (by omega)
          have hq4 : 2 ≤ Q4.card := hQ_ge2 Q4 hQ4_ne (by omega)
          have hdisj12 : Disjoint Q1 Q2 := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [Q1, Q2, Finset.mem_inter, Finset.mem_sdiff] at h1 h2; exact h2.2 h1.2
          have hdisj12_3 : Disjoint (Q1 ∪ Q2) Q3 := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Q1, Q2, Q3, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl] at h1 h2
            rcases h1 with h1 | h1; exact h2.1 h1.1; exact h2.1 h1.1
          have hdisj123_4 : Disjoint (Q1 ∪ Q2 ∪ Q3) Q4 := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Q1, Q2, Q3, Q4, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl] at h1 h2
            rcases h1 with (h1 | h1) | h1; exact h2.2 h1.1; exact h2.2 h1.1; exact h1.2 h2.1
          have hV'_ge8 : 8 ≤ Fintype.card V' := by
            have hle := Finset.card_le_univ (Q1 ∪ Q2 ∪ Q3 ∪ Q4)
            rw [Finset.card_union_of_disjoint hdisj123_4,
              Finset.card_union_of_disjoint hdisj12_3,
              Finset.card_union_of_disjoint hdisj12] at hle
            omega
          have hV'_eq : Fintype.card V' = Fintype.card M.V - 4 := by
            rw [card_compl_subtype C, hC_card]
          omega

/-- Master Induction: every loopless bridgeless cubic multigraph on `≤ 10` vertices is either
3-edge-colorable, or has `10` vertices, is simple, triangle-free, and 4-cycle-free. -/
theorem small_cubic_colorable_or_girth5 :
    ∀ n : ℕ, n ≤ 10 → ∀ M : MGraph, Fintype.card M.V = n →
      (∃ c, Is3Color M c) ∨ (Fintype.card M.V = 10 ∧ IsSimple M ∧ NoTriangle M ∧ NoFourCycle M) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn10 M hcard
    have ih' : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V → ∃ c', Is3Color M' c' := by
      intro M' hlt
      have hm_lt : Fintype.card M'.V < n := hcard ▸ hlt
      rcases ih (Fintype.card M'.V) hm_lt (by omega) M' rfl with hc | ⟨h10, _⟩
      · exact hc
      · omega
    by_cases hsimple : IsSimple M
    · by_cases hno3 : NoTriangle M
      · by_cases hno4 : NoFourCycle M
        · -- Simple, triangle-free, 4-cycle-free! Either V is empty (0-colorable) or |V| ≥ 10!
          by_cases hemp : IsEmpty M.V
          · left
            refine ⟨fun e => False.elim (hemp.false (M.src e)), fun e₁ _ _ ⟨v, _⟩ => False.elim (hemp.false v)⟩
          · rw [not_isEmpty_iff] at hemp
            obtain ⟨v₀⟩ := hemp
            obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, ha1, ha2, ha3, _⟩ := nbr3_of_simple M hsimple v₀
            obtain ⟨w11, w12, hw1, hw11_0, hw12_0, h11, h12, _⟩ := two_nbr_of_simple M hsimple v₀ u₁ ha1
            obtain ⟨w21, w22, hw2, hw21_0, hw22_0, h21, h22, _⟩ := two_nbr_of_simple M hsimple v₀ u₂ ha2
            obtain ⟨w31, w32, hw3, hw31_0, hw32_0, h31, h32, _⟩ := two_nbr_of_simple M hsimple v₀ u₃ ha3
            have hfinj := tenVerts_inj M hno3 hno4 v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32
              hu12 hu13 hu23 ha1 ha2 ha3 hw1 hw2 hw3
              hw11_0 hw12_0 hw21_0 hw22_0 hw31_0 hw32_0 h11 h12 h21 h22 h31 h32
            have hge10 : 10 ≤ Fintype.card M.V := by
              simpa using Fintype.card_le_of_injective _ hfinj
            exact Or.inr ⟨by omega, hsimple, hno3, hno4⟩
        · -- Has a 4-cycle!
          left
          unfold NoFourCycle at hno4
          push Not at hno4
          obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hno4
          exact color_of_c4 M (hcard ▸ hn10) hsimple hno3 ih' a b c d hac hbd hab hbc hcd hda
      · -- Has a triangle!
        left
        unfold NoTriangle at hno3
        push Not at hno3
        obtain ⟨a, b, c, hab, hbc, hca⟩ := hno3
        exact color_of_triangle M hsimple ih' a b c hab hbc hca
    · -- Has a digon!
      left
      unfold IsSimple at hsimple
      push Not at hsimple
      obtain ⟨e₁, e₂, hends, hne⟩ := hsimple
      exact color_of_digon M ih' e₁ e₂ hne (M.src e₂) (M.tgt e₂) hends (Or.inl ⟨rfl, rfl⟩)

/-- Every 10-vertex simple cubic graph with girth ≥ 5 is isomorphic to the Petersen graph `K(5, 2)`. -/
theorem girth5_10_petersen (M : MGraph) (hcard10 : Fintype.card M.V = 10)
    (hsimple : IsSimple M) (hno3 : NoTriangle M) (hno4 : NoFourCycle M) :
    ∃ φ : {s : Finset (Fin 5) // s.card = 2} → M.V, Function.Injective φ ∧
      ∀ p q, petersen.Adj p q → MAdj M (φ p) (φ q) := by
  classical
  haveI : Nonempty M.V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty M.V›
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, ha1, ha2, ha3, _⟩ := nbr3_of_simple M hsimple v₀
  obtain ⟨w11, w12, hw1, hw11_0, hw12_0, h11, h12, _⟩ := two_nbr_of_simple M hsimple v₀ u₁ ha1
  obtain ⟨w21', w22', hw2', hw21'_0, hw22'_0, h21', h22', _⟩ := two_nbr_of_simple M hsimple v₀ u₂ ha2
  obtain ⟨w31', w32', hw3', hw31'_0, hw32'_0, h31', h32', _⟩ := two_nbr_of_simple M hsimple v₀ u₃ ha3
  have hne_wu : ∀ u w u', MAdj M v₀ u → MAdj M u w → MAdj M v₀ u' → w ≠ u' := by
    intro u w u' ha hb hc hEq; subst hEq
    by_cases hu : u = w
    · exact hb.ne hu
    · exact hno3 v₀ u w ha hb hc.symm
  let f10 : Fin 10 → M.V := tenVerts v₀ u₁ u₂ u₃ w11 w12 w21' w22' w31' w32'
  have hf10_inj : Function.Injective f10 :=
    tenVerts_inj M hno3 hno4 v₀ u₁ u₂ u₃ w11 w12 w21' w22' w31' w32'
      hu12 hu13 hu23 ha1 ha2 ha3 hw1 hw2' hw3'
      hw11_0 hw12_0 hw21'_0 hw22'_0 hw31'_0 hw32'_0 h11 h12 h21' h22' h31' h32'
  have hf10_surj : Function.Surjective f10 :=
    (Fintype.bijective_iff_injective_and_card f10).mpr ⟨hf10_inj, by simp [hcard10]⟩ |>.2
  have hall_verts : ∀ z : M.V, z = v₀ ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨
      z = w11 ∨ z = w12 ∨ z = w21' ∨ z = w22' ∨ z = w31' ∨ z = w32' := by
    intro z; obtain ⟨i, rfl⟩ := hf10_surj z; fin_cases i <;> simp [f10, tenVerts]
  -- Cleaner version of `w ≠ v₀`:
  have hw_other2 : ∀ (w w_sib u : M.V), w ≠ v₀ → MAdj M v₀ u → MAdj M u w → MAdj M u w_sib → w ≠ w_sib →
      ∃ z₁ z₂ : M.V, z₁ ≠ z₂ ∧ MAdj M w z₁ ∧ MAdj M w z₂ ∧
        z₁ ≠ u ∧ z₂ ≠ u ∧ z₁ ≠ v₀ ∧ z₂ ≠ v₀ ∧
        z₁ ≠ u₁ ∧ z₁ ≠ u₂ ∧ z₁ ≠ u₃ ∧ z₁ ≠ w ∧ z₁ ≠ w_sib ∧
        z₂ ≠ u₁ ∧ z₂ ≠ u₂ ∧ z₂ ≠ u₃ ∧ z₂ ≠ w ∧ z₂ ≠ w_sib := by
    intro w w_sib u hw0 hau huw hus hws
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hx1, hx2, hx3, hall⟩ := nbr3_of_simple M hsimple w
    have hpair : ∃ z₁ z₂, z₁ ≠ z₂ ∧ MAdj M w z₁ ∧ MAdj M w z₂ ∧ z₁ ≠ u ∧ z₂ ≠ u := by
      rcases hall u huw.symm with rfl | rfl | rfl
      · exact ⟨x₂, x₃, h23, hx2, hx3, h12.symm, h13.symm⟩
      · exact ⟨x₁, x₃, h13, hx1, hx3, h12, h23.symm⟩
      · exact ⟨x₁, x₂, h12, hx1, hx2, h13, h23⟩
    obtain ⟨z₁, z₂, hz12, hz1, hz2, hz1u, hz2u⟩ := hpair
    have hchk : ∀ z, MAdj M w z → z ≠ u →
        z ≠ v₀ ∧ z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ u₃ ∧ z ≠ w ∧ z ≠ w_sib := by
      intro z hwz hzu
      refine ⟨fun h => hno3 v₀ u w hau huw (h ▸ hwz), ?_, ?_, ?_, hwz.ne.symm,
        fun h => hno3 u w w_sib huw (h ▸ hwz) hus.symm⟩
      · intro h; exact hno4 v₀ u w u₁ hw0.symm (fun h' => hzu (h.trans h'.symm)) hau huw (h ▸ hwz) ha1.symm
      · intro h; exact hno4 v₀ u w u₂ hw0.symm (fun h' => hzu (h.trans h'.symm)) hau huw (h ▸ hwz) ha2.symm
      · intro h; exact hno4 v₀ u w u₃ hw0.symm (fun h' => hzu (h.trans h'.symm)) hau huw (h ▸ hwz) ha3.symm
    have c1 := hchk z₁ hz1 hz1u
    have c2 := hchk z₂ hz2 hz2u
    exact ⟨z₁, z₂, hz12, hz1, hz2, hz1u, hz2u, c1.1, c2.1,
      c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2,
      c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2⟩
  -- For w11: its two other neighbors z₁ ≠ z₂ lie in {w21', w22', w31', w32'}, and cannot BOTH be in {w21', w22'} (4-cycle!) or BOTH in {w31', w32'} (4-cycle!).
  obtain ⟨z1, z2, hz12, h11z1, h11z2, _, _, hz1_0, hz2_0, hz1_u1, hz1_u2, hz1_u3, hz1_11, hz1_12,
    hz2_u1, hz2_u2, hz2_u3, hz2_11, hz2_12⟩ := hw_other2 w11 w12 u₁ hw11_0 ha1 h11 h12 hw1
  have hz1_in : z1 = w21' ∨ z1 = w22' ∨ z1 = w31' ∨ z1 = w32' := by
    rcases hall_verts z1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hz1_0
    · exact absurd rfl hz1_u1
    · exact absurd rfl hz1_u2
    · exact absurd rfl hz1_u3
    · exact absurd rfl hz1_11
    · exact absurd rfl hz1_12
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hz2_in : z2 = w21' ∨ z2 = w22' ∨ z2 = w31' ∨ z2 = w32' := by
    rcases hall_verts z2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hz2_0
    · exact absurd rfl hz2_u1
    · exact absurd rfl hz2_u2
    · exact absurd rfl hz2_u3
    · exact absurd rfl hz2_11
    · exact absurd rfl hz2_12
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have h11_notboth2 : ¬ (MAdj M w11 w21' ∧ MAdj M w11 w22') := fun ⟨ha, hb⟩ =>
    hno4 w11 w21' u₂ w22' (hne_wu u₁ w11 u₂ ha1 h11 ha2) hw2' ha h21'.symm h22' hb.symm
  have h11_notboth3 : ¬ (MAdj M w11 w31' ∧ MAdj M w11 w32') := fun ⟨ha, hb⟩ =>
    hno4 w11 w31' u₃ w32' (hne_wu u₁ w11 u₃ ha1 h11 ha3) hw3' ha h31'.symm h32' hb.symm
  -- So relabel (w21, w22) and (w31, w32) so that MAdj M w11 w21 ∧ MAdj M w11 w31!
  have hrelabel : ∃ w21 w22 w31 w32 : M.V,
      ({w21, w22} : Finset M.V) = {w21', w22'} ∧
      ({w31, w32} : Finset M.V) = {w31', w32'} ∧
      w21 ≠ w22 ∧ w31 ≠ w32 ∧
      MAdj M u₂ w21 ∧ MAdj M u₂ w22 ∧ MAdj M u₃ w31 ∧ MAdj M u₃ w32 ∧
      MAdj M w11 w21 ∧ MAdj M w11 w31 := by
    rcases hz1_in with hz1 | hz1 | hz1 | hz1 <;> rcases hz2_in with hz2 | hz2 | hz2 | hz2
    · exact absurd (hz1.trans hz2.symm) hz12
    · exact absurd ⟨hz1 ▸ h11z1, hz2 ▸ h11z2⟩ h11_notboth2
    · exact ⟨w21', w22', w31', w32', rfl, rfl, hw2', hw3', h21', h22', h31', h32', hz1 ▸ h11z1, hz2 ▸ h11z2⟩
    · exact ⟨w21', w22', w32', w31', rfl, Finset.pair_comm _ _, hw2', hw3'.symm, h21', h22', h32', h31', hz1 ▸ h11z1, hz2 ▸ h11z2⟩
    · exact absurd ⟨hz2 ▸ h11z2, hz1 ▸ h11z1⟩ h11_notboth2
    · exact absurd (hz1.trans hz2.symm) hz12
    · exact ⟨w22', w21', w31', w32', Finset.pair_comm _ _, rfl, hw2'.symm, hw3', h22', h21', h31', h32', hz1 ▸ h11z1, hz2 ▸ h11z2⟩
    · exact ⟨w22', w21', w32', w31', Finset.pair_comm _ _, Finset.pair_comm _ _, hw2'.symm, hw3'.symm, h22', h21', h32', h31', hz1 ▸ h11z1, hz2 ▸ h11z2⟩
    · exact ⟨w21', w22', w31', w32', rfl, rfl, hw2', hw3', h21', h22', h31', h32', hz2 ▸ h11z2, hz1 ▸ h11z1⟩
    · exact ⟨w22', w21', w31', w32', Finset.pair_comm _ _, rfl, hw2'.symm, hw3', h22', h21', h31', h32', hz2 ▸ h11z2, hz1 ▸ h11z1⟩
    · exact absurd (hz1.trans hz2.symm) hz12
    · exact absurd ⟨hz1 ▸ h11z1, hz2 ▸ h11z2⟩ h11_notboth3
    · exact ⟨w21', w22', w32', w31', rfl, Finset.pair_comm _ _, hw2', hw3'.symm, h21', h22', h32', h31', hz2 ▸ h11z2, hz1 ▸ h11z1⟩
    · exact ⟨w22', w21', w32', w31', Finset.pair_comm _ _, Finset.pair_comm _ _, hw2'.symm, hw3'.symm, h22', h21', h32', h31', hz2 ▸ h11z2, hz1 ▸ h11z1⟩
    · exact absurd ⟨hz2 ▸ h11z2, hz1 ▸ h11z1⟩ h11_notboth3
    · exact absurd (hz1.trans hz2.symm) hz12
  obtain ⟨w21, w22, w31, w32, hset2, hset3, hw2, hw3, h21, h22, h31, h32, h11_21, h11_31⟩ := hrelabel
  have hall_verts' : ∀ z : M.V, z = v₀ ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨
      z = w11 ∨ z = w12 ∨ z = w21 ∨ z = w22 ∨ z = w31 ∨ z = w32 := by
    intro z
    have h2m : ∀ y, y = w21' ∨ y = w22' → y = w21 ∨ y = w22 := fun y hy => by
      have : y ∈ ({w21', w22'} : Finset M.V) := by simpa using hy
      rw [← hset2] at this; simpa using this
    have h3m : ∀ y, y = w31' ∨ y = w32' → y = w31 ∨ y = w32 := fun y hy => by
      have : y ∈ ({w31', w32'} : Finset M.V) := by simpa using hy
      rw [← hset3] at this; simpa using this
    rcases hall_verts z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rcases h2m _ (Or.inl rfl) with h | h <;> simp [h]
    · rcases h2m _ (Or.inr rfl) with h | h <;> simp [h]
    · rcases h3m _ (Or.inl rfl) with h | h <;> simp [h]
    · rcases h3m _ (Or.inr rfl) with h | h <;> simp [h]
  have hw21_0 : w21 ≠ v₀ := fun h => by
    have : w21 ∈ ({w21', w22'} : Finset M.V) := by rw [← hset2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact hw21'_0 h; exact hw22'_0 h
  have hw22_0 : w22 ≠ v₀ := fun h => by
    have : w22 ∈ ({w21', w22'} : Finset M.V) := by rw [← hset2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact hw21'_0 h; exact hw22'_0 h
  have hw31_0 : w31 ≠ v₀ := fun h => by
    have : w31 ∈ ({w31', w32'} : Finset M.V) := by rw [← hset3]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact hw31'_0 h; exact hw32'_0 h
  have hw32_0 : w32 ≠ v₀ := fun h => by
    have : w32 ∈ ({w31', w32'} : Finset M.V) := by rw [← hset3]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact hw31'_0 h; exact hw32'_0 h
  -- Now force the remaining 4 edges: w12-w22, w12-w32, w21-w32, w22-w31!
  have h12_not21 : ¬ MAdj M w12 w21 := fun h =>
    hno4 u₁ w11 w21 w12 (hne_wu u₂ w21 u₁ ha2 h21 ha1).symm hw1 h11 h11_21 h.symm h12.symm
  have h12_not31 : ¬ MAdj M w12 w31 := fun h =>
    hno4 u₁ w11 w31 w12 (hne_wu u₃ w31 u₁ ha3 h31 ha1).symm hw1 h11 h11_31 h.symm h12.symm
  have h12_edges : MAdj M w12 w22 ∧ MAdj M w12 w32 := by
    obtain ⟨y1, y2, hy12, h12y1, h12y2, _, _, hy1_0, hy2_0, hy1_u1, hy1_u2, hy1_u3, hy1_12, hy1_11,
      hy2_u1, hy2_u2, hy2_u3, hy2_12, hy2_11⟩ := hw_other2 w12 w11 u₁ hw12_0 ha1 h12 h11 hw1.symm
    have hy1_in : y1 = w22 ∨ y1 = w32 := by
      rcases hall_verts' y1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hy1_0
      · exact absurd rfl hy1_u1
      · exact absurd rfl hy1_u2
      · exact absurd rfl hy1_u3
      · exact absurd rfl hy1_11
      · exact absurd rfl hy1_12
      · exact absurd h12y1 h12_not21
      · exact Or.inl rfl
      · exact absurd h12y1 h12_not31
      · exact Or.inr rfl
    have hy2_in : y2 = w22 ∨ y2 = w32 := by
      rcases hall_verts' y2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hy2_0
      · exact absurd rfl hy2_u1
      · exact absurd rfl hy2_u2
      · exact absurd rfl hy2_u3
      · exact absurd rfl hy2_11
      · exact absurd rfl hy2_12
      · exact absurd h12y2 h12_not21
      · exact Or.inl rfl
      · exact absurd h12y2 h12_not31
      · exact Or.inr rfl
    rcases hy1_in with rfl | rfl <;> rcases hy2_in with rfl | rfl
    · exact absurd rfl hy12
    · exact ⟨h12y1, h12y2⟩
    · exact ⟨h12y2, h12y1⟩
    · exact absurd rfl hy12
  have h21_32 : MAdj M w21 w32 := by
    obtain ⟨y1, y2, hy12, h21y1, h21y2, _, _, hy1_0, hy2_0, hy1_u1, hy1_u2, hy1_u3, hy1_21, hy1_22,
      hy2_u1, hy2_u2, hy2_u3, hy2_21, hy2_22⟩ := hw_other2 w21 w22 u₂ hw21_0 ha2 h21 h22 hw2
    have h21_not31 : ¬ MAdj M w21 w31 := fun h => hno3 w11 w21 w31 h11_21 h h11_31.symm
    have h21_not12 : ¬ MAdj M w21 w12 := fun h => h12_not21 h.symm
    have hy_in : ∀ y, MAdj M w21 y → y ≠ v₀ → y ≠ u₁ → y ≠ u₂ → y ≠ u₃ → y ≠ w21 → y ≠ w22 →
        y = w11 ∨ y = w32 := by
      intro y hy h0 hu1 hu2 hu3 h21n h22n
      rcases hall_verts' y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl hu1
      · exact absurd rfl hu2
      · exact absurd rfl hu3
      · exact Or.inl rfl
      · exact absurd hy h21_not12
      · exact absurd rfl h21n
      · exact absurd rfl h22n
      · exact absurd hy h21_not31
      · exact Or.inr rfl
    rcases hy_in y1 h21y1 hy1_0 hy1_u1 hy1_u2 hy1_u3 hy1_21 hy1_22 with rfl | rfl <;>
      rcases hy_in y2 h21y2 hy2_0 hy2_u1 hy2_u2 hy2_u3 hy2_21 hy2_22 with rfl | rfl
    · exact absurd rfl hy12
    · exact h21y2
    · exact h21y1
    · exact absurd rfl hy12
  have h22_31 : MAdj M w22 w31 := by
    obtain ⟨y1, y2, hy12, h22y1, h22y2, _, _, hy1_0, hy2_0, hy1_u1, hy1_u2, hy1_u3, hy1_22, hy1_21,
      hy2_u1, hy2_u2, hy2_u3, hy2_22, hy2_21⟩ := hw_other2 w22 w21 u₂ hw22_0 ha2 h22 h21 hw2.symm
    have h22_not32 : ¬ MAdj M w22 w32 := fun h => hno3 w12 w22 w32 h12_edges.1 h h12_edges.2.symm
    have h22_not11 : ¬ MAdj M w22 w11 := fun h =>
      hno4 u₂ w21 w11 w22 (hne_wu u₁ w11 u₂ ha1 h11 ha2).symm hw2 h21 h11_21.symm h.symm h22.symm
    have hy_in : ∀ y, MAdj M w22 y → y ≠ v₀ → y ≠ u₁ → y ≠ u₂ → y ≠ u₃ → y ≠ w22 → y ≠ w21 →
        y = w12 ∨ y = w31 := by
      intro y hy h0 hu1 hu2 hu3 h22n h21n
      rcases hall_verts' y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl hu1
      · exact absurd rfl hu2
      · exact absurd rfl hu3
      · exact absurd hy h22_not11
      · exact Or.inl rfl
      · exact absurd rfl h21n
      · exact absurd rfl h22n
      · exact Or.inr rfl
      · exact absurd hy h22_not32
    rcases hy_in y1 h22y1 hy1_0 hy1_u1 hy1_u2 hy1_u3 hy1_22 hy1_21 with rfl | rfl <;>
      rcases hy_in y2 h22y2 hy2_0 hy2_u1 hy2_u2 hy2_u3 hy2_22 hy2_21 with rfl | rfl
    · exact absurd rfl hy12
    · exact h22y2
    · exact h22y1
    · exact absurd rfl hy12
  -- Define the explicit bijection φ = vmap ∘ idx : {s : Finset (Fin 5) // s.card = 2} → M.V!
  let idx : {s : Finset (Fin 5) // s.card = 2} → Fin 10 := fun p =>
    if p.1 = {0, 1} then 0
    else if p.1 = {2, 3} then 1
    else if p.1 = {2, 4} then 2
    else if p.1 = {3, 4} then 3
    else if p.1 = {0, 4} then 4
    else if p.1 = {1, 4} then 5
    else if p.1 = {1, 3} then 6
    else if p.1 = {0, 3} then 7
    else if p.1 = {1, 2} then 8
    else 9
  let vmap : Fin 10 → M.V := tenVerts v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32
  have h10_inj : Function.Injective vmap :=
    tenVerts_inj M hno3 hno4 v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32
      hu12 hu13 hu23 ha1 ha2 ha3 hw1 hw2 hw3
      hw11_0 hw12_0 hw21_0 hw22_0 hw31_0 hw32_0 h11 h12 h21 h22 h31 h32
  have hidx_inj : Function.Injective idx := by decide
  let petEdges : Finset (Fin 10 × Fin 10) :=
    {(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),
     (1,4),(4,1),(1,5),(5,1),(2,6),(6,2),(2,7),(7,2),(3,8),(8,3),(3,9),(9,3),
     (4,6),(6,4),(4,8),(8,4),(5,7),(7,5),(5,9),(9,5),(6,9),(9,6),(7,8),(8,7)}
  have hidx_adj : ∀ p q : {s : Finset (Fin 5) // s.card = 2},
      Disjoint p.1 q.1 → (idx p, idx q) ∈ petEdges := by decide
  refine ⟨vmap ∘ idx, h10_inj.comp hidx_inj, fun p q hadj => ?_⟩
  rw [petersen, SimpleGraph.fromRel_adj] at hadj
  have hdisj : Disjoint p.1 q.1 := by rcases hadj.2 with h | h; exact h; exact h.symm
  have hmem := hidx_adj p q hdisj
  have hv_adj : ∀ i j : Fin 10, (i, j) ∈ petEdges → MAdj M (vmap i) (vmap j) := by
    intro i j hij
    simp only [petEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha1
    · exact ha1.symm
    · exact ha2
    · exact ha2.symm
    · exact ha3
    · exact ha3.symm
    · exact h11
    · exact h11.symm
    · exact h12
    · exact h12.symm
    · exact h21
    · exact h21.symm
    · exact h22
    · exact h22.symm
    · exact h31
    · exact h31.symm
    · exact h32
    · exact h32.symm
    · exact h11_21
    · exact h11_21.symm
    · exact h11_31
    · exact h11_31.symm
    · exact h12_edges.1
    · exact h12_edges.1.symm
    · exact h12_edges.2
    · exact h12_edges.2.symm
    · exact h21_32
    · exact h21_32.symm
    · exact h22_31
    · exact h22_31.symm
  exact hv_adj (idx p) (idx q) hmem

end Opg4FlowSmall

namespace Opg4FlowGen

open Finset OMA.S_opg_4_flow_conjecture

/-- A general finite multigraph (loops, parallel edges, arbitrary degrees allowed). -/
structure GGraph where
  V : Type
  E : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finE : Fintype E]
  [decE : DecidableEq E]
  src : E → V
  tgt : E → V

private instance (G : GGraph) : Fintype G.V := G.finV
private instance (G : GGraph) : DecidableEq G.V := G.decV
private instance (G : GGraph) : Fintype G.E := G.finE
private instance (G : GGraph) : DecidableEq G.E := G.decE

def gdeg (G : GGraph) (v : G.V) : ℕ :=
  (Finset.univ.filter fun e => G.src e = v).card +
  (Finset.univ.filter fun e => G.tgt e = v).card

def gcut (G : GGraph) (S : Finset G.V) : Finset G.E :=
  Finset.univ.filter fun e => (G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S)

def GNo1Cut (G : GGraph) : Prop :=
  ∀ S : Finset G.V, (gcut G S).card ≠ 1

def GEnds (G : GGraph) (e : G.E) (u w : G.V) : Prop :=
  (G.src e = u ∧ G.tgt e = w) ∨ (G.src e = w ∧ G.tgt e = u)

def GAdj (G : GGraph) (u w : G.V) : Prop :=
  ∃ e : G.E, GEnds G e u w

def GLoopless (G : GGraph) : Prop :=
  ∀ e : G.E, G.src e ≠ G.tgt e

def GSimple (G : GGraph) : Prop :=
  GLoopless G ∧ ∀ e₁ e₂ : G.E, GEnds G e₁ (G.src e₂) (G.tgt e₂) → e₁ = e₂

def GTriFree (G : GGraph) : Prop :=
  ∀ a b c : G.V, GAdj G a b → GAdj G b c → ¬ GAdj G c a

abbrev V4 := ZMod 2 × ZMod 2

def vsum (G : GGraph) (f : G.E → V4) (v : G.V) : V4 :=
  ∑ e : G.E, ((if G.src e = v then f e else 0) + (if G.tgt e = v then f e else 0))

def IsZ2Flow (G : GGraph) (f : G.E → V4) : Prop :=
  (∀ e : G.E, f e ≠ (0, 0)) ∧ ∀ v : G.V, vsum G f v = (0, 0)

/-! ### Klein four-group `V4 = ZMod 2 × ZMod 2` helpers -/

private lemma v4_add_self (a : V4) : a + a = (0, 0) := by
  rcases a with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide

private lemma v4_add_cancel (a b : V4) : a + (a + b) = b := by
  rw [← add_assoc, v4_add_self]; simp

private lemma v4_exists_pair (s : V4) :
    ∃ a b : V4, a ≠ (0, 0) ∧ b ≠ (0, 0) ∧ a + b = s := by
  revert s; decide

private lemma v4_exists_avoid2 (s₁ s₂ : V4) :
    ∃ a : V4, a ≠ (0, 0) ∧ a + s₁ ≠ (0, 0) ∧ a + s₂ ≠ (0, 0) := by
  revert s₁ s₂; decide

/-! ### Converting a nowhere-zero `V4`-flow to an integer nowhere-zero 4-flow -/

private theorem even_has_pm1_flow {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] :
    ∀ (n : ℕ) (src tgt : E → V) (A : Finset E), A.card = n →
    (∀ x : V, Even (∑ e ∈ A, ((if src e = x then 1 else 0) + (if tgt e = x then 1 else 0) : ℤ))) →
    ∃ g : E → ℤ, (∀ e ∈ A, g e = 1 ∨ g e = -1) ∧ (∀ e, e ∉ A → g e = 0) ∧
      ∀ x : V, ∑ e : E, g e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro src tgt A hA _
    rw [Finset.card_eq_zero] at hA; subst hA
    exact ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e), fun _ _ => rfl, fun _ => by simp⟩
  | succ m ih =>
    intro src tgt A hA hev
    by_cases hloop : ∃ e ∈ A, src e = tgt e
    · obtain ⟨e, he, hl⟩ := hloop
      obtain ⟨g, h1, h2, h3⟩ := ih src tgt (A.erase e) (by rw [Finset.card_erase_of_mem he, hA]; rfl) (by
        intro x
        obtain ⟨r, hr⟩ := hev x
        rw [← Finset.add_sum_erase _ _ he] at hr
        refine ⟨r - (if src e = x then 1 else 0), ?_⟩
        rw [← hl] at hr; linarith)
      refine ⟨Function.update g e 1, ?_, ?_, ?_⟩
      · intro e' he'
        by_cases h : e' = e
        · subst h; simp
        · rw [Function.update_of_ne h]; exact h1 e' (Finset.mem_erase.2 ⟨h, he'⟩)
      · intro e' he'
        have h : e' ≠ e := fun h => he' (h ▸ he)
        rw [Function.update_of_ne h]
        exact h2 e' (fun h' => he' (Finset.mem_of_mem_erase h'))
      · intro x
        refine (Finset.sum_congr rfl fun e' _ => ?_).trans (h3 x)
        by_cases h : e' = e
        · subst h; rw [hl, sub_self, mul_zero, mul_zero]
        · rw [Function.update_of_ne h]
    · push Not at hloop
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e₁, he₁⟩ := hne
      let v : V := src e₁
      have hne₁ : v ≠ tgt e₁ := hloop e₁ he₁
      -- Since `v` has even degree in `A` and `src e₁ = v ≠ tgt e₁`, there is another `e₂ ∈ A.erase e₁` incident to `v`.
      have hex₂ : ∃ e₂ ∈ A.erase e₁, src e₂ = v ∨ tgt e₂ = v := by
        by_contra hno
        push Not at hno
        have hsum_er : ∑ e ∈ A.erase e₁,
            ((if src e = v then 1 else 0) + (if tgt e = v then 1 else 0) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have ⟨h1, h2⟩ := hno e he
          simp [h1, h2]
        obtain ⟨r, hr⟩ := hev v
        rw [← Finset.add_sum_erase _ _ he₁, hsum_er, add_zero] at hr
        have h1 : (if src e₁ = v then (1 : ℤ) else 0) = 1 := if_pos rfl
        have h2 : (if tgt e₁ = v then (1 : ℤ) else 0) = 0 := if_neg hne₁.symm
        rw [h1, h2] at hr
        omega
      obtain ⟨e₂, he₂er, he₂v⟩ := hex₂
      have he₂ne : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂er).1
      have he₂A : e₂ ∈ A := (Finset.mem_erase.mp he₂er).2
      rcases he₂v with hs₂ | ht₂
      · -- `src e₁ = v` and `src e₂ = v`: delete `e₁`, redirect `src' e₂ := tgt e₁`.
        let src' := Function.update src e₂ (tgt e₁)
        obtain ⟨g, h1, h2, h3⟩ := ih src' tgt (A.erase e₁) (by rw [Finset.card_erase_of_mem he₁, hA]; rfl) (by
          intro x
          obtain ⟨r, hr⟩ := hev x
          rw [← Finset.add_sum_erase _ _ he₁, ← Finset.add_sum_erase _ _ he₂er] at hr
          rw [← Finset.add_sum_erase _ _ he₂er]
          have hrest : ∑ e ∈ (A.erase e₁).erase e₂,
              ((if src' e = x then 1 else 0) + (if tgt e = x then 1 else 0) : ℤ) =
              ∑ e ∈ (A.erase e₁).erase e₂,
              ((if src e = x then 1 else 0) + (if tgt e = x then 1 else 0) : ℤ) := by
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [src', Function.update_of_ne (Finset.mem_erase.mp he).1]
          rw [hrest]
          have hs2' : src' e₂ = tgt e₁ := Function.update_self e₂ (tgt e₁) src
          rw [hs2']
          refine ⟨r - (if v = x then 1 else 0), ?_⟩
          have hs1eq : src e₁ = v := rfl
          rw [hs1eq, hs₂] at hr
          linarith)
        refine ⟨Function.update g e₁ (-g e₂), ?_, ?_, ?_⟩
        · intro e' he'
          by_cases h : e' = e₁
          · subst h; simp only [Function.update_self]
            rcases h1 e₂ he₂er with h2' | h2' <;> simp [h2']
          · rw [Function.update_of_ne h]; exact h1 e' (Finset.mem_erase.2 ⟨h, he'⟩)
        · intro e' he'
          have h : e' ≠ e₁ := fun h => he' (h ▸ he₁)
          rw [Function.update_of_ne h]
          exact h2 e' (fun h' => he' (Finset.mem_of_mem_erase h'))
        · intro x
          have htot := h3 x
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he₂ne, Finset.mem_univ e₂⟩)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he₂ne, Finset.mem_univ e₂⟩)] at htot
          have hrest : ∑ e ∈ (Finset.univ.erase e₁).erase e₂,
              Function.update g e₁ (-g e₂) e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) =
              ∑ e ∈ (Finset.univ.erase e₁).erase e₂,
              g e * ((if tgt e = x then 1 else 0) - (if src' e = x then 1 else 0)) := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hne2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
            have hne1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
            simp only [src', Function.update_of_ne hne1, Function.update_of_ne hne2]
          have hg1 : g e₁ = 0 := h2 e₁ (Finset.notMem_erase e₁ A)
          have hup1 : Function.update g e₁ (-g e₂) e₁ = -g e₂ := Function.update_self _ _ _
          have hup2 : Function.update g e₁ (-g e₂) e₂ = g e₂ := Function.update_of_ne he₂ne _ _
          have hs2' : src' e₂ = tgt e₁ := Function.update_self e₂ (tgt e₁) src
          have hs1eq : src e₁ = v := rfl
          rw [hrest, hup1, hup2, hs1eq, hs₂]
          rw [hg1, zero_mul, zero_add, hs2'] at htot
          linarith
      · -- `src e₁ = v` and `tgt e₂ = v`: delete `e₁`, redirect `tgt' e₂ := tgt e₁`.
        let tgt' := Function.update tgt e₂ (tgt e₁)
        obtain ⟨g, h1, h2, h3⟩ := ih src tgt' (A.erase e₁) (by rw [Finset.card_erase_of_mem he₁, hA]; rfl) (by
          intro x
          obtain ⟨r, hr⟩ := hev x
          rw [← Finset.add_sum_erase _ _ he₁, ← Finset.add_sum_erase _ _ he₂er] at hr
          rw [← Finset.add_sum_erase _ _ he₂er]
          have hrest : ∑ e ∈ (A.erase e₁).erase e₂,
              ((if src e = x then 1 else 0) + (if tgt' e = x then 1 else 0) : ℤ) =
              ∑ e ∈ (A.erase e₁).erase e₂,
              ((if src e = x then 1 else 0) + (if tgt e = x then 1 else 0) : ℤ) := by
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [tgt', Function.update_of_ne (Finset.mem_erase.mp he).1]
          rw [hrest]
          have ht2' : tgt' e₂ = tgt e₁ := Function.update_self e₂ (tgt e₁) tgt
          rw [ht2']
          refine ⟨r - (if v = x then 1 else 0), ?_⟩
          have hs1eq : src e₁ = v := rfl
          rw [hs1eq, ht₂] at hr
          linarith)
        refine ⟨Function.update g e₁ (g e₂), ?_, ?_, ?_⟩
        · intro e' he'
          by_cases h : e' = e₁
          · subst h; simp only [Function.update_self]; exact h1 e₂ he₂er
          · rw [Function.update_of_ne h]; exact h1 e' (Finset.mem_erase.2 ⟨h, he'⟩)
        · intro e' he'
          have h : e' ≠ e₁ := fun h => he' (h ▸ he₁)
          rw [Function.update_of_ne h]
          exact h2 e' (fun h' => he' (Finset.mem_of_mem_erase h'))
        · intro x
          have htot := h3 x
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he₂ne, Finset.mem_univ e₂⟩)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he₂ne, Finset.mem_univ e₂⟩)] at htot
          have hrest : ∑ e ∈ (Finset.univ.erase e₁).erase e₂,
              Function.update g e₁ (g e₂) e * ((if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)) =
              ∑ e ∈ (Finset.univ.erase e₁).erase e₂,
              g e * ((if tgt' e = x then 1 else 0) - (if src e = x then 1 else 0)) := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hne2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
            have hne1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
            simp only [tgt', Function.update_of_ne hne1, Function.update_of_ne hne2]
          have hg1 : g e₁ = 0 := h2 e₁ (Finset.notMem_erase e₁ A)
          have hup1 : Function.update g e₁ (g e₂) e₁ = g e₂ := Function.update_self _ _ _
          have hup2 : Function.update g e₁ (g e₂) e₂ = g e₂ := Function.update_of_ne he₂ne _ _
          have ht2' : tgt' e₂ = tgt e₁ := Function.update_self e₂ (tgt e₁) tgt
          have hs1eq : src e₁ = v := rfl
          rw [hrest, hup1, hup2, hs1eq, ht₂]
          rw [hg1, zero_mul, zero_add, ht2'] at htot
          linarith

private lemma nz4flow_of_z2flow (G : GGraph) (f : G.E → V4) (hf : IsZ2Flow G f) :
    ∃ F : G.E → ℤ, IsNowhereZeroFlow G.src G.tgt 4 F := by
  let A₁ : Finset G.E := Finset.univ.filter fun e => (f e).1 = 1
  let A₂ : Finset G.E := Finset.univ.filter fun e => (f e).2 = 1
  have hev_coord : ∀ (p : V4 → ZMod 2) (hp0 : p 0 = 0) (hpadd : ∀ a b, p (a + b) = p a + p b),
      let A : Finset G.E := Finset.univ.filter fun e => p (f e) = 1
      ∀ x : G.V, Even (∑ e ∈ A, ((if G.src e = x then 1 else 0) + (if G.tgt e = x then 1 else 0) : ℤ)) := by
    intro p hp0 hpadd A x
    have hzero : p (vsum G f x) = 0 := by rw [hf.2 x]; exact hp0
    let S_nat : ℕ := ∑ e ∈ A, ((if G.src e = x then 1 else 0) + (if G.tgt e = x then 1 else 0))
    have hsum_cast : ((S_nat : ℕ) : ZMod 2) = 0 := by
      rw [← hzero, vsum]
      have hmap : ∀ (s : Finset G.E) (g : G.E → V4), p (∑ e ∈ s, g e) = ∑ e ∈ s, p (g e) := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simpa using hp0
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hpadd, ih]
      rw [hmap]
      dsimp only [S_nat]
      rw [Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hpadd]
      have hz2 : p (f e) = 0 ∨ p (f e) = 1 := by
        generalize p (f e) = z; fin_cases z; exact Or.inl rfl; exact Or.inr rfl
      rcases hz2 with h0 | h1
      · simp only [h0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, Nat.cast_zero]
        split_ifs <;> simp [hp0, h0]
      · simp only [h1, ↓reduceIte, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        split_ifs <;> simp [hp0, h1]
    have hmod : S_nat % 2 = 0 := by
      have hv := congrArg ZMod.val hsum_cast
      simpa [ZMod.val_natCast] using hv
    have hcast_eq : (∑ e ∈ A, ((if G.src e = x then 1 else 0) + (if G.tgt e = x then 1 else 0) : ℤ)) = (S_nat : ℤ) := by
      dsimp only [S_nat]; push_cast; rfl
    rw [hcast_eq]
    exact ⟨((S_nat / 2 : ℕ) : ℤ), by omega⟩
  have hev₁ := hev_coord Prod.fst rfl (fun _ _ => rfl)
  have hev₂ := hev_coord Prod.snd rfl (fun _ _ => rfl)
  obtain ⟨g₁, hg₁_pm, hg₁_zero, hg₁_cons⟩ := even_has_pm1_flow A₁.card G.src G.tgt A₁ rfl hev₁
  obtain ⟨g₂, hg₂_pm, hg₂_zero, hg₂_cons⟩ := even_has_pm1_flow A₂.card G.src G.tgt A₂ rfl hev₂
  refine ⟨fun e => g₁ e + 2 * g₂ e, ?_, ?_⟩
  · intro e
    have h1 : g₁ e = 1 ∨ g₁ e = -1 ∨ g₁ e = 0 := by
      by_cases h : e ∈ A₁
      · rcases hg₁_pm e h with h' | h' <;> [exact Or.inl h'; exact Or.inr (Or.inl h')]
      · exact Or.inr (Or.inr (hg₁_zero e h))
    have h2 : g₂ e = 1 ∨ g₂ e = -1 ∨ g₂ e = 0 := by
      by_cases h : e ∈ A₂
      · rcases hg₂_pm e h with h' | h' <;> [exact Or.inl h'; exact Or.inr (Or.inl h')]
      · exact Or.inr (Or.inr (hg₂_zero e h))
    have hne : e ∈ A₁ ∨ e ∈ A₂ := by
      by_contra h
      push Not at h
      simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at h
      have h01 : (f e).1 = 0 := by
        have hne1 := h.1
        generalize (f e).1 = z at hne1 ⊢; fin_cases z
        · rfl
        · exact absurd rfl hne1
      have h02 : (f e).2 = 0 := by
        have hne2 := h.2
        generalize (f e).2 = z at hne2 ⊢; fin_cases z
        · rfl
        · exact absurd rfl hne2
      exact hf.1 e (Prod.ext h01 h02)
    have hnot00 : ¬ (g₁ e = 0 ∧ g₂ e = 0) := by
      rintro ⟨h10, h20⟩
      rcases hne with h | h
      · rcases hg₁_pm e h with h' | h' <;> omega
      · rcases hg₂_pm e h with h' | h' <;> omega
    dsimp only
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    all_goals try (rw [h1, h2]; norm_num; done)
    exact absurd ⟨h1, h2⟩ hnot00
  · intro v
    have hcons : ∑ e : G.E, (g₁ e + 2 * g₂ e) * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)) = 0 := by
      have hsplit : ∀ e : G.E, (g₁ e + 2 * g₂ e) * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)) =
          g₁ e * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)) +
          2 * (g₂ e * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0))) := fun e => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hg₁_cons v, hg₂_cons v]; ring
    have hsub : ∑ e : G.E, (g₁ e + 2 * g₂ e) * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)) =
        (∑ e ∈ Finset.univ.filter (fun e => G.tgt e = v), (g₁ e + 2 * g₂ e)) -
        (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (g₁ e + 2 * g₂ e)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    linarith

/-! ### `HasMinor` helpers -/

private lemma not_hasMinor_petersen_of_card_lt_ten {V E : Type} [Fintype V]
    (src tgt : E → V) (hlt : Fintype.card V < 10) : ¬ HasMinor src tgt petersen := by
  rintro ⟨B, hne, hdisj, _, _⟩
  let f : {s : Finset (Fin 5) // s.card = 2} → V := fun p => (hne p).some
  have hf_inj : Function.Injective f := by
    intro p q hpq
    by_contra hne_pq
    have hp : f p ∈ B p := (hne p).some_mem
    have hq : f p ∈ B q := hpq ▸ (hne q).some_mem
    exact Set.disjoint_left.mp (hdisj p q hne_pq) hp hq
  have hle : Fintype.card {s : Finset (Fin 5) // s.card = 2} ≤ Fintype.card V :=
    Fintype.card_le_of_injective f hf_inj
  have h10 : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by decide
  omega

private lemma hasMinor_of_edge_sub {V E : Type} (src tgt : E → V) (P : E → Prop)
    {Q : Type} (H : SimpleGraph Q)
    (h : HasMinor (fun e : {e : E // P e} => src e.1) (fun e : {e : E // P e} => tgt e.1) H) :
    HasMinor src tgt H := by
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := h
  refine ⟨B, hne, hdisj, ?_, ?_⟩
  · intro p u hu w hw
    induction hconn p u hu w hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail (ih hstep.1) ⟨hstep.1, hstep.2.1, let ⟨e, he⟩ := hstep.2.2; ⟨e.1, he⟩⟩
  · intro p q hpq
    obtain ⟨e, he⟩ := hadj p q hpq
    exact ⟨e.1, he⟩

/-! ### Graph arithmetic & Mantel's Theorem for simple triangle-free graphs -/

private lemma gcut_compl (G : GGraph) (S : Finset G.V) : gcut G Sᶜ = gcut G S := by
  ext e; simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨of_not_not h2, h1⟩
    · exact Or.inl ⟨of_not_not h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, not_not.mpr h1⟩
    · exact Or.inl ⟨h2, not_not.mpr h1⟩

private lemma gdeg_eq_card_inc (G : GGraph) (hloop : GLoopless G) (v : G.V) :
    gdeg G v = (Finset.univ.filter fun e => G.src e = v ∨ G.tgt e = v).card := by
  unfold gdeg
  have hdisj : Disjoint (Finset.univ.filter fun e => G.src e = v)
      (Finset.univ.filter fun e => G.tgt e = v) :=
    Finset.disjoint_filter.mpr fun e _ h1 h2 => hloop e (h1.trans h2.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext e; simp

private lemma gdeg_eq_cut_singleton (G : GGraph) (hloop : GLoopless G) (v : G.V) :
    gdeg G v = (gcut G {v}).card := by
  rw [gdeg_eq_card_inc G hloop v]
  congr 1; ext e
  simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, fun ht => hloop e (h.trans ht.symm)⟩
    · exact Or.inr ⟨h, fun hs => hloop e (hs.trans h.symm)⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h

open Classical in
private lemma gdeg_eq_nbr_card (G : GGraph) (hsimp : GSimple G) (v : G.V) :
    gdeg G v = (Finset.univ.filter fun w => GAdj G v w).card := by
  rw [gdeg_eq_card_inc G hsimp.1 v]
  refine Finset.card_bij (fun e _ => if G.src e = v then G.tgt e else G.src e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with hs | ht
    · refine ⟨e, Or.inl ⟨hs, by simp [hs]⟩⟩
    · have hns : G.src e ≠ v := fun h => hsimp.1 e (h.trans ht.symm)
      refine ⟨e, Or.inr ⟨by simp [hns], ht⟩⟩
  · intro e₁ h1 e₂ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hends : ∀ e, (G.src e = v ∨ G.tgt e = v) →
        GEnds G e v (if G.src e = v then G.tgt e else G.src e) := by
      intro e he; rcases he with hs | ht
      · exact Or.inl ⟨hs, by simp [hs]⟩
      · have hns : G.src e ≠ v := fun h => hsimp.1 e (h.trans ht.symm)
        exact Or.inr ⟨by simp [hns], ht⟩
    have he1 := hends e₁ h1
    have he2 := hends e₂ h2
    rw [heq] at he1
    set w := if G.src e₂ = v then G.tgt e₂ else G.src e₂
    have hmatch : GEnds G e₁ (G.src e₂) (G.tgt e₂) := by
      rcases he2 with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht]; exact he1
      · rw [hs, ht]; rcases he1 with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩
    exact hsimp.2 e₁ e₂ hmatch
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨e, he⟩ := hw
    rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hs⟩, by rw [if_pos hs, ht]⟩
    · have hns : G.src e ≠ v := fun h => hsimp.1 e (h.trans ht.symm)
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ht⟩, by rw [if_neg hns, hs]⟩

private lemma sum_gdeg_eq_two_inner_add_cut (G : GGraph) (S : Finset G.V) :
    ∑ x ∈ S, gdeg G x =
      2 * (Finset.univ.filter fun e : G.E => G.src e ∈ S ∧ G.tgt e ∈ S).card + (gcut G S).card := by
  have h1 : ∀ x : G.V, gdeg G x =
      ∑ e : G.E, ((if G.src e = x then 1 else 0) + (if G.tgt e = x then 1 else 0)) := by
    intro x; simp only [gdeg, Finset.card_filter, Finset.sum_add_distrib]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e : G.E,
      (∑ x ∈ S, ((if G.src e = x then 1 else 0) + (if G.tgt e = x then 1 else 0))) =
      2 * (if G.src e ∈ S ∧ G.tgt e ∈ S then 1 else 0) +
      (if (G.src e ∈ S ∧ G.tgt e ∉ S) ∨ (G.tgt e ∈ S ∧ G.src e ∉ S) then 1 else 0) := by
    intro e
    rw [Finset.sum_add_distrib]
    have hs : ∑ x ∈ S, (if G.src e = x then 1 else 0) = if G.src e ∈ S then 1 else 0 := by
      simp [Finset.sum_ite_eq]
    have ht : ∑ x ∈ S, (if G.tgt e = x then 1 else 0) = if G.tgt e ∈ S then 1 else 0 := by
      simp [Finset.sum_ite_eq]
    rw [hs, ht]
    by_cases h1 : G.src e ∈ S <;> by_cases h2 : G.tgt e ∈ S <;> simp [h1, h2]
  simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, gcut, Finset.card_filter]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have h : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hz : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by linarith
  exact_mod_cast hz

private lemma mantel_bound (G : GGraph) (hsimp : GSimple G) (htri : GTriFree G) (S : Finset G.V) :
    4 * (Finset.univ.filter fun e : G.E => G.src e ∈ S ∧ G.tgt e ∈ S).card ≤ S.card ^ 2 := by
  classical
  let E_in : Finset G.E := Finset.univ.filter fun e => G.src e ∈ S ∧ G.tgt e ∈ S
  let d (x : G.V) : ℕ := (E_in.filter fun e => G.src e = x ∨ G.tgt e = x).card
  -- For each x ∈ S, d x equals the number of neighbors of x inside S.
  have hd_eq : ∀ x ∈ S, d x = (S.filter fun y => GAdj G x y).card := by
    intro x hx
    refine Finset.card_bij (fun e _ => if G.src e = x then G.tgt e else G.src e) ?_ ?_ ?_
    · intro e he
      simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Finset.mem_filter]
      rcases he.2 with hs | ht
      · exact ⟨by simpa [hs] using he.1.2, ⟨e, Or.inl ⟨hs, by simp [hs]⟩⟩⟩
      · have hns : G.src e ≠ x := fun h => hsimp.1 e (h.trans ht.symm)
        exact ⟨by simpa [hns] using he.1.1, ⟨e, Or.inr ⟨by simp [hns], ht⟩⟩⟩
    · intro e₁ h1 e₂ h2 heq
      simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hends : ∀ e, (G.src e = x ∨ G.tgt e = x) →
          GEnds G e x (if G.src e = x then G.tgt e else G.src e) := by
        intro e he; rcases he with hs | ht
        · exact Or.inl ⟨hs, by simp [hs]⟩
        · have hns : G.src e ≠ x := fun h => hsimp.1 e (h.trans ht.symm)
          exact Or.inr ⟨by simp [hns], ht⟩
      have he1 := hends e₁ h1.2
      have he2 := hends e₂ h2.2
      rw [heq] at he1
      set w := if G.src e₂ = x then G.tgt e₂ else G.src e₂
      have hmatch : GEnds G e₁ (G.src e₂) (G.tgt e₂) := by
        rcases he2 with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · rw [hs, ht]; exact he1
        · rw [hs, ht]; rcases he1 with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩
      exact hsimp.2 e₁ e₂ hmatch
    · intro y hy
      simp only [Finset.mem_filter] at hy
      obtain ⟨e, he⟩ := hy.2
      rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm ▸ hx, ht.symm ▸ hy.1⟩, Or.inl hs⟩, by rw [if_pos hs, ht]⟩
      · have hns : G.src e ≠ x := fun h => hsimp.1 e (h.trans ht.symm)
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm ▸ hy.1, ht.symm ▸ hx⟩, Or.inr ht⟩, by rw [if_neg hns, hs]⟩
  -- For each edge e ∈ E_in, d (src e) + d (tgt e) ≤ S.card (disjoint neighborhoods by triangle-free).
  have hedge_le : ∀ e ∈ E_in, d (G.src e) + d (G.tgt e) ≤ S.card := by
    intro e he
    have ⟨hs, ht⟩ := (Finset.mem_filter.mp he).2
    rw [hd_eq (G.src e) hs, hd_eq (G.tgt e) ht]
    have hdisj : Disjoint (S.filter fun y => GAdj G (G.src e) y) (S.filter fun y => GAdj G (G.tgt e) y) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have hadj_st : GAdj G (G.src e) (G.tgt e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
      have hadj_ys : GAdj G y (G.src e) := by
        obtain ⟨e', he'⟩ := h1'; exact ⟨e', by rcases he' with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩⟩
      exact htri (G.src e) (G.tgt e) y hadj_st h2' hadj_ys
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
  -- Sum over e ∈ E_in equals ∑ x ∈ S, (d x)^2.
  have hsum_sq : ∑ x ∈ S, d x ^ 2 = ∑ e ∈ E_in, (d (G.src e) + d (G.tgt e)) := by
    have h1 : ∀ x ∈ S, d x ^ 2 = ∑ e ∈ E_in, ((if G.src e = x then d x else 0) + (if G.tgt e = x then d x else 0)) := by
      intro x _
      rw [Finset.sum_add_distrib]
      have hdisj : Disjoint (E_in.filter fun e => G.src e = x) (E_in.filter fun e => G.tgt e = x) :=
        Finset.disjoint_filter.mpr fun e _ h1 h2 => hsimp.1 e (h1.trans h2.symm)
      have hunion : E_in.filter (fun e => G.src e = x ∨ G.tgt e = x) =
          (E_in.filter fun e => G.src e = x) ∪ (E_in.filter fun e => G.tgt e = x) := by ext e; simp [and_or_left]
      have hdx : d x = (E_in.filter fun e => G.src e = x).card + (E_in.filter fun e => G.tgt e = x).card := by
        dsimp only [d]; rw [hunion, Finset.card_union_of_disjoint hdisj]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [← add_mul, ← hdx, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have ⟨hs, ht⟩ := (Finset.mem_filter.mp he).2
    rw [Finset.sum_add_distrib]
    have hA : ∑ x ∈ S, (if G.src e = x then d x else 0) = d (G.src e) := by simp [hs]
    have hB : ∑ x ∈ S, (if G.tgt e = x then d x else 0) = d (G.tgt e) := by simp [ht]
    rw [hA, hB]
  -- Sum of d x over x ∈ S equals 2 * E_in.card.
  have hsum_d : ∑ x ∈ S, d x = 2 * E_in.card := by
    have h1 : ∀ x ∈ S, d x = ∑ e ∈ E_in, ((if G.src e = x then 1 else 0) + (if G.tgt e = x then 1 else 0)) := by
      intro x _
      rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
      have hdisj : Disjoint (E_in.filter fun e => G.src e = x) (E_in.filter fun e => G.tgt e = x) :=
        Finset.disjoint_filter.mpr fun e _ h1 h2 => hsimp.1 e (h1.trans h2.symm)
      have hunion : E_in.filter (fun e => G.src e = x ∨ G.tgt e = x) =
          (E_in.filter fun e => G.src e = x) ∪ (E_in.filter fun e => G.tgt e = x) := by ext e; simp [and_or_left]
      dsimp only [d]; rw [hunion, Finset.card_union_of_disjoint hdisj]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ E_in, ∑ x ∈ S, ((if G.src e = x then 1 else 0) + (if G.tgt e = x then 1 else 0)) = 2 := by
      intro e he
      have ⟨hs, ht⟩ := (Finset.mem_filter.mp he).2
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq, hs, ht]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcs := sq_sum_le_card_mul_sum_sq S d
  have hle_sum : ∑ e ∈ E_in, (d (G.src e) + d (G.tgt e)) ≤ E_in.card * S.card := by
    calc ∑ e ∈ E_in, (d (G.src e) + d (G.tgt e))
        ≤ ∑ _e ∈ E_in, S.card := Finset.sum_le_sum hedge_le
      _ = E_in.card * S.card := by simp
  rw [hsum_d, hsum_sq] at hcs
  have h4 : (2 * E_in.card) ^ 2 ≤ S.card * (E_in.card * S.card) :=
    hcs.trans (Nat.mul_le_mul_left S.card hle_sum)
  by_cases hm : E_in.card = 0
  · change 4 * E_in.card ≤ S.card ^ 2; rw [hm]; simp
  · have hm_pos : 0 < E_in.card := Nat.pos_of_ne_zero hm
    have h4' : 4 * E_in.card * E_in.card ≤ S.card ^ 2 * E_in.card := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right h4' hm_pos

private lemma mantel_cut_ge_four (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hsimp : GSimple G) (htri : GTriFree G) (hmin3 : ∀ x, 3 ≤ gdeg G x)
    (v : G.V) (hv4 : 4 ≤ gdeg G v) (S : Finset G.V) (hS3 : 3 ≤ S.card) (hvS : v ∉ S) :
    4 ≤ (gcut G S).card := by
  by_cases hS4 : S.card ≤ 4
  · have hsum := sum_gdeg_eq_two_inner_add_cut G S
    have hmantel := mantel_bound G hsimp htri S
    have hlow : 3 * S.card ≤ ∑ x ∈ S, gdeg G x := by
      calc 3 * S.card = ∑ _x ∈ S, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ S, gdeg G x := Finset.sum_le_sum fun x _ => hmin3 x
    set m := (Finset.univ.filter fun e : G.E => G.src e ∈ S ∧ G.tgt e ∈ S).card
    have hSc : S.card = 3 ∨ S.card = 4 := by omega
    rcases hSc with h | h <;> rw [h] at hlow hmantel <;> omega
  · let T : Finset G.V := Sᶜ
    have hTcard : T.card = Fintype.card G.V - S.card := by
      simp [T, Finset.card_compl]
    have hvT : v ∈ T := Finset.mem_compl.mpr hvS
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hvT⟩
    have hT5 : T.card ≤ 5 := by omega
    have hsum := sum_gdeg_eq_two_inner_add_cut G T
    have hmantel := mantel_bound G hsimp htri T
    have hlow : 3 * T.card + 1 ≤ ∑ x ∈ T, gdeg G x := by
      rw [← Finset.add_sum_erase _ _ hvT]
      have her : 3 * (T.erase v).card ≤ ∑ x ∈ T.erase v, gdeg G x := by
        calc 3 * (T.erase v).card = ∑ _x ∈ T.erase v, 3 := by simp [mul_comm]
          _ ≤ ∑ x ∈ T.erase v, gdeg G x := Finset.sum_le_sum fun x _ => hmin3 x
      have hce : (T.erase v).card + 1 = T.card := by
        rw [Finset.card_erase_of_mem hvT]; omega
      omega
    rw [gcut_compl G S] at hsum
    set m := (Finset.univ.filter fun e : G.E => G.src e ∈ T ∧ G.tgt e ∈ T).card
    have hTc : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 ∨ T.card = 5 := by omega
    rcases hTc with h | h | h | h | h <;> rw [h] at hlow hmantel <;> omega

/-! ### Main Strong Induction: General Small 4-Flow Theorem (`|V| ≤ 10`) -/

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun x : α => x ≠ a) = Finset.univ.erase a by ext x; simp,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

private lemma vsum_split_sub (G : GGraph) (f : G.E → V4) (P : G.E → Prop) [DecidablePred P] (x : G.V) :
    vsum G f x =
      (∑ e : {e : G.E // P e}, ((if G.src e.1 = x then f e.1 else 0) + (if G.tgt e.1 = x then f e.1 else 0))) +
      (∑ e ∈ Finset.univ.filter (fun e => ¬ P e), ((if G.src e = x then f e else 0) + (if G.tgt e = x then f e else 0))) := by
  unfold vsum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  congr 1
  exact Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun e => by simp)
    (fun e => (if G.src e = x then f e else 0) + (if G.tgt e = x then f e else 0))


private lemma step_loop (N : ℕ) (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hN : Fintype.card G.V + Fintype.card G.E ≤ N + 1) (hno1 : GNo1Cut G)
    (hnopet : ¬ HasMinor G.src G.tgt petersen)
    (ih : ∀ G' : GGraph, Fintype.card G'.V ≤ 10 →
      Fintype.card G'.V + Fintype.card G'.E ≤ N →
      GNo1Cut G' → ¬ HasMinor G'.src G'.tgt petersen →
      ∃ f' : G'.E → V4, IsZ2Flow G' f')
    (hloop : ∃ e₀ : G.E, G.src e₀ = G.tgt e₀) :
    ∃ f : G.E → V4, IsZ2Flow G f := by
  classical
  obtain ⟨e₀, he₀⟩ := hloop
  let E' := {e : G.E // e ≠ e₀}
  let G' : GGraph := { V := G.V, E := E', src := fun e => G.src e.1, tgt := fun e => G.tgt e.1 }
  have hcardE' : Fintype.card E' + 1 = Fintype.card G.E := card_subtype_ne e₀
  have hno1' : GNo1Cut G' := by
    intro S
    have hbij : (gcut G' S).card = (gcut G S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        have hcross := (Finset.mem_filter.mp he).2
        have hne : e ≠ e₀ := by
          rintro rfl; rw [he₀] at hcross; rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
        exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross⟩, rfl⟩
    rw [hbij]; exact hno1 S
  have hnopet' : ¬ HasMinor G'.src G'.tgt petersen :=
    fun h => hnopet (hasMinor_of_edge_sub G.src G.tgt (· ≠ e₀) petersen h)
  obtain ⟨f', hf'ne, hf'cons⟩ := ih G' hcard10 (by change Fintype.card G.V + Fintype.card E' ≤ N; omega) hno1' hnopet'
  let f : G.E → V4 := fun e => if h : e = e₀ then (1, 0) else f' ⟨e, h⟩
  refine ⟨f, ?_, ?_⟩
  · intro e; by_cases h : e = e₀
    · simp [f, h]
    · simp only [f, dif_neg h]; exact hf'ne ⟨e, h⟩
  · intro x
    rw [vsum_split_sub G f (· ≠ e₀) x]
    have hfilt : (Finset.univ.filter fun e : G.E => ¬ e ≠ e₀) = {e₀} := by
      ext e; simp
    rw [hfilt, Finset.sum_singleton, he₀]
    have hloop0 : (if G.tgt e₀ = x then f e₀ else 0) + (if G.tgt e₀ = x then f e₀ else 0) = 0 :=
      v4_add_self _
    rw [hloop0, add_zero]
    have hsub_eq : (∑ e : E', ((if G.src e.1 = x then f e.1 else 0) + (if G.tgt e.1 = x then f e.1 else 0))) =
        vsum G' f' x := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [f, dif_neg e.2]; rfl
    rw [hsub_eq, hf'cons x]

private lemma step_iso (N : ℕ) (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hN : Fintype.card G.V + Fintype.card G.E ≤ N + 1) (hno1 : GNo1Cut G)
    (hLoopless : GLoopless G)
    (ih : ∀ G' : GGraph, Fintype.card G'.V ≤ 10 →
      Fintype.card G'.V + Fintype.card G'.E ≤ N →
      GNo1Cut G' → ¬ HasMinor G'.src G'.tgt petersen →
      ∃ f' : G'.E → V4, IsZ2Flow G' f')
    (hiso : ∃ v₀ : G.V, gdeg G v₀ = 0) :
    ∃ f : G.E → V4, IsZ2Flow G f := by
  classical
  obtain ⟨v₀, hv₀⟩ := hiso
  have hno_inc : ∀ e : G.E, G.src e ≠ v₀ ∧ G.tgt e ≠ v₀ := by
    intro e
    rw [gdeg_eq_card_inc G hLoopless v₀, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hv₀
    have := hv₀ (Finset.mem_univ e)
    push Not at this; exact this
  let V' := {v : G.V // v ≠ v₀}
  let G' : GGraph :=
    { V := V', E := G.E,
      src := fun e => ⟨G.src e, (hno_inc e).1⟩,
      tgt := fun e => ⟨G.tgt e, (hno_inc e).2⟩ }
  have hcardV' : Fintype.card V' + 1 = Fintype.card G.V := card_subtype_ne v₀
  have hno1' : GNo1Cut G' := by
    intro S'
    let S : Finset G.V := S'.image Subtype.val
    have hiff : ∀ (x : V'), x.1 ∈ S ↔ x ∈ S' := fun x => by
      simp only [S, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    have heq : gcut G' S' = gcut G S := by
      ext e; simp only [gcut, G', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hiff ⟨G.src e, (hno_inc e).1⟩, hiff ⟨G.tgt e, (hno_inc e).2⟩]
    rw [heq]; exact hno1 S
  have hnopet' : ¬ HasMinor G'.src G'.tgt petersen :=
    not_hasMinor_petersen_of_card_lt_ten G'.src G'.tgt (by change Fintype.card V' < 10; omega)
  obtain ⟨f', hf'ne, hf'cons⟩ := ih G' (by change Fintype.card V' ≤ 10; omega)
    (by change Fintype.card V' + Fintype.card G.E ≤ N; omega) hno1' hnopet'
  refine ⟨f', hf'ne, fun x => ?_⟩
  by_cases hx : x = v₀
  · subst hx; unfold vsum
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [(hno_inc e).1, (hno_inc e).2]
  · have hEq : vsum G f' x = vsum G' f' ⟨x, hx⟩ := by
      unfold vsum; refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [G', V']; simp only [Subtype.mk.injEq]
    rw [hEq, hf'cons ⟨x, hx⟩]

set_option maxHeartbeats 800000 in
private lemma step_digon (N : ℕ) (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hN : Fintype.card G.V + Fintype.card G.E ≤ N + 1) (hno1 : GNo1Cut G)
    (hLoopless : GLoopless G)
    (ih : ∀ G' : GGraph, Fintype.card G'.V ≤ 10 →
      Fintype.card G'.V + Fintype.card G'.E ≤ N →
      GNo1Cut G' → ¬ HasMinor G'.src G'.tgt petersen →
      ∃ f' : G'.E → V4, IsZ2Flow G' f')
    (hdigon : ∃ e₁ e₂ : G.E, e₁ ≠ e₂ ∧ GEnds G e₁ (G.src e₂) (G.tgt e₂)) :
    ∃ f : G.E → V4, IsZ2Flow G f := by
  classical
  obtain ⟨e₁, e₂, he12, hends12⟩ := hdigon
  let u : G.V := G.src e₂
  let v : G.V := G.tgt e₂
  have huv : u ≠ v := hLoopless e₂
  let V' := {x : G.V // x ≠ v}
  let E' := {e : G.E // e ≠ e₁ ∧ e ≠ e₂}
  let proj (x : G.V) : V' := if h : x ≠ v then ⟨x, h⟩ else ⟨u, huv⟩
  let G' : GGraph := { V := V', E := E', src := fun e => proj (G.src e.1), tgt := fun e => proj (G.tgt e.1) }
  have hcardV' : Fintype.card V' + 1 = Fintype.card G.V := card_subtype_ne v
  have hcardE' : Fintype.card E' ≤ Fintype.card G.E := Fintype.card_subtype_le _
  have hno1' : GNo1Cut G' := by
    intro S'
    let S : Finset G.V := Finset.univ.filter fun x => proj x ∈ S'
    have hmemS : ∀ x, x ∈ S ↔ proj x ∈ S' := fun x => by simp [S]
    have huvS : u ∈ S ↔ v ∈ S := by
      rw [hmemS, hmemS]; simp only [proj, dif_pos huv, dif_neg (not_not.mpr rfl)]
    have hnot1 : e₁ ∉ gcut G S := by
      simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hends12 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] <;>
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        first | exact h2 (huvS.mp h1) | exact h2 (huvS.mpr h1)
    have hnot2 : e₂ ∉ gcut G S := by
      simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h2 (huvS.mp h1)
      · exact h2 (huvS.mpr h1)
    have hbij : (gcut G' S').card = (gcut G S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        have hc := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [G', hmemS] using hc⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        have hne1 : e ≠ e₁ := fun h => hnot1 (h ▸ he)
        have hne2 : e ≠ e₂ := fun h => hnot2 (h ▸ he)
        have hc := (Finset.mem_filter.mp he).2
        exact ⟨⟨e, hne1, hne2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [G', hmemS] using hc⟩, rfl⟩
    rw [hbij]; exact hno1 S
  have hnopet' : ¬ HasMinor G'.src G'.tgt petersen :=
    not_hasMinor_petersen_of_card_lt_ten G'.src G'.tgt (by change Fintype.card V' < 10; omega)
  obtain ⟨f', hf'ne, hf'cons⟩ := ih G' (by change Fintype.card V' ≤ 10; omega)
    (by change Fintype.card V' + Fintype.card E' ≤ N; omega) hno1' hnopet'
  let sumE' (x : G.V) : V4 :=
    ∑ e : E', ((if G.src e.1 = x then f' e else 0) + (if G.tgt e.1 = x then f' e else 0))
  have hsum_uv : sumE' u + sumE' v = (0, 0) := by
    have hcomb : sumE' u + sumE' v = vsum G' f' ⟨u, huv⟩ := by
      simp only [sumE', vsum, G', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : (if G.src e.1 = u then f' e else 0) + (if G.src e.1 = v then f' e else 0) =
          if proj (G.src e.1) = ⟨u, huv⟩ then f' e else 0 := by
        by_cases ha : G.src e.1 = u
        · rw [ha]; simp [proj, V', huv]
        · by_cases hb : G.src e.1 = v
          · rw [hb]; simp [proj, V', huv.symm]
          · simp [proj, V', ha, hb]
      have h2 : (if G.tgt e.1 = u then f' e else 0) + (if G.tgt e.1 = v then f' e else 0) =
          if proj (G.tgt e.1) = ⟨u, huv⟩ then f' e else 0 := by
        by_cases ha : G.tgt e.1 = u
        · rw [ha]; simp [proj, V', huv]
        · by_cases hb : G.tgt e.1 = v
          · rw [hb]; simp [proj, V', huv.symm]
          · simp [proj, V', ha, hb]
      rw [← h1, ← h2]; abel
    rw [hcomb, hf'cons ⟨u, huv⟩]
  have hsum_other : ∀ x : G.V, x ≠ u → x ≠ v → sumE' x = (0, 0) := by
    intro x hxu hxv
    have hcomb : sumE' x = vsum G' f' ⟨x, hxv⟩ := by
      simp only [sumE', vsum, G']
      refine Finset.sum_congr rfl fun e _ => ?_
      have hpx : ∀ y : G.V, (proj y = ⟨x, hxv⟩) ↔ y = x := by
        intro y; by_cases hy : y = v
        · subst hy; dsimp only [proj, V']; rw [dif_neg (not_not.mpr rfl)]
          simp [Subtype.mk.injEq, hxu.symm, hxv.symm]
        · dsimp only [proj, V']; rw [dif_pos hy]; simp [Subtype.mk.injEq]
      have hs : (if G.src e.1 = x then f' e else 0) = if proj (G.src e.1) = ⟨x, hxv⟩ then f' e else 0 := by
        by_cases h : G.src e.1 = x <;> simp [h, hpx]
      have ht : (if G.tgt e.1 = x then f' e else 0) = if proj (G.tgt e.1) = ⟨x, hxv⟩ then f' e else 0 := by
        by_cases h : G.tgt e.1 = x <;> simp [h, hpx]
      rw [hs, ht]
    rw [hcomb, hf'cons ⟨x, hxv⟩]
  obtain ⟨a, b, ha0, hb0, hab⟩ := v4_exists_pair (sumE' u)
  let f : G.E → V4 := fun e =>
    if h1 : e = e₁ then a else if h2 : e = e₂ then b else f' ⟨e, h1, h2⟩
  refine ⟨f, ?_, ?_⟩
  · intro e; by_cases h1 : e = e₁
    · simp only [f, dif_pos h1]; exact ha0
    · by_cases h2 : e = e₂
      · simp only [f, dif_neg h1, dif_pos h2]; exact hb0
      · simp only [f, dif_neg h1, dif_neg h2]; exact hf'ne ⟨e, h1, h2⟩
  · intro x
    rw [vsum_split_sub G f (fun e => e ≠ e₁ ∧ e ≠ e₂) x]
    have hfilt : (Finset.univ.filter fun e : G.E => ¬ (e ≠ e₁ ∧ e ≠ e₂)) = {e₁, e₂} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hsum_eq : (∑ e : E', ((if G.src e.1 = x then f e.1 else 0) + (if G.tgt e.1 = x then f e.1 else 0))) = sumE' x := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [f, dif_neg e.2.1, dif_neg e.2.2]; rfl
    rw [hfilt, Finset.sum_pair he12, hsum_eq]
    have hfe1 : f e₁ = a := by simp only [f, ↓reduceDIte]
    have hfe2 : f e₂ = b := by simp only [f, dif_neg he12.symm, ↓reduceDIte]
    rw [hfe1, hfe2]
    by_cases hxu : x = u
    · subst x
      have hc1 : (if G.src e₁ = u then a else 0) + (if G.tgt e₁ = u then a else 0) = a := by
        rcases hends12 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, u, v, huv, huv.symm]
      have hc2 : (if G.src e₂ = u then b else 0) + (if G.tgt e₂ = u then b else 0) = b := by
        simp [u, v, huv, huv.symm]
      rw [hc1, hc2, hab, v4_add_self]
    · by_cases hxv : x = v
      · subst x
        have hc1 : (if G.src e₁ = v then a else 0) + (if G.tgt e₁ = v then a else 0) = a := by
          rcases hends12 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, u, v, huv, huv.symm]
        have hc2 : (if G.src e₂ = v then b else 0) + (if G.tgt e₂ = v then b else 0) = b := by
          simp [u, v, huv, huv.symm]
        have hsv : sumE' v = sumE' u := by
          have := congrArg (fun z => sumE' u + z) hsum_uv
          rw [v4_add_cancel] at this
          simpa only [show ((0 : ZMod 2), (0 : ZMod 2)) = (0 : V4) from rfl, add_zero] using this
        rw [hc1, hc2, hsv, hab, v4_add_self]
      · have hc1 : (if G.src e₁ = x then a else 0) + (if G.tgt e₁ = x then a else 0) = 0 := by
          rcases hends12 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, u, v, Ne.symm hxu, Ne.symm hxv]
        have hc2 : (if G.src e₂ = x then b else 0) + (if G.tgt e₂ = x then b else 0) = 0 := by
          simp [u, v, Ne.symm hxu, Ne.symm hxv]
        rw [hc1, hc2, hsum_other x hxu hxv]; simp

private lemma step_deg2 (N : ℕ) (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hN : Fintype.card G.V + Fintype.card G.E ≤ N + 1) (hno1 : GNo1Cut G)
    (hLoopless : GLoopless G)
    (ih : ∀ G' : GGraph, Fintype.card G'.V ≤ 10 →
      Fintype.card G'.V + Fintype.card G'.E ≤ N →
      GNo1Cut G' → ¬ HasMinor G'.src G'.tgt petersen →
      ∃ f' : G'.E → V4, IsZ2Flow G' f')
    (hdeg2 : ∃ v₀ : G.V, gdeg G v₀ = 2) :
    ∃ f : G.E → V4, IsZ2Flow G f := by
  classical
  obtain ⟨v₀, hv₀⟩ := hdeg2
  rw [gdeg_eq_card_inc G hLoopless v₀] at hv₀
  obtain ⟨e₁, e₂, he12, hinc_eq⟩ := Finset.card_eq_two.mp hv₀
  have hinc_iff : ∀ e : G.E, (G.src e = v₀ ∨ G.tgt e = v₀) ↔ e = e₁ ∨ e = e₂ := by
    intro e
    have := Finset.ext_iff.mp hinc_eq e
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] using this
  let u₁ : G.V := if G.src e₁ = v₀ then G.tgt e₁ else G.src e₁
  let u₂ : G.V := if G.src e₂ = v₀ then G.tgt e₂ else G.src e₂
  have he1_ends : GEnds G e₁ v₀ u₁ := by
    have h := (hinc_iff e₁).mpr (Or.inl rfl)
    dsimp only [u₁]; rcases h with hs | ht
    · exact Or.inl ⟨hs, by simp [hs]⟩
    · have hns : G.src e₁ ≠ v₀ := fun h => hLoopless e₁ (h.trans ht.symm)
      exact Or.inr ⟨by simp [hns], ht⟩
  have he2_ends : GEnds G e₂ v₀ u₂ := by
    have h := (hinc_iff e₂).mpr (Or.inr rfl)
    dsimp only [u₂]; rcases h with hs | ht
    · exact Or.inl ⟨hs, by simp [hs]⟩
    · have hns : G.src e₂ ≠ v₀ := fun h => hLoopless e₂ (h.trans ht.symm)
      exact Or.inr ⟨by simp [hns], ht⟩
  have hu1_ne : u₁ ≠ v₀ := by
    rcases he1_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact fun h => hLoopless e₁ (hs.trans (ht.trans h).symm)
    · exact fun h => hLoopless e₁ ((hs.trans h).trans ht.symm)
  have hu2_ne : u₂ ≠ v₀ := by
    rcases he2_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact fun h => hLoopless e₂ (hs.trans (ht.trans h).symm)
    · exact fun h => hLoopless e₂ ((hs.trans h).trans ht.symm)
  have hother_ne : ∀ e : G.E, e ≠ e₁ ∧ e ≠ e₂ → G.src e ≠ v₀ ∧ G.tgt e ≠ v₀ := by
    intro e ⟨h1, h2⟩
    have h := mt (hinc_iff e).mp (not_or.mpr ⟨h1, h2⟩)
    push Not at h; exact h
  let V' := {x : G.V // x ≠ v₀}
  let E0 := {e : G.E // e ≠ e₁ ∧ e ≠ e₂}
  let G' : GGraph :=
    { V := V', E := Option E0,
      src := fun o => match o with | none => ⟨u₁, hu1_ne⟩ | some e => ⟨G.src e.1, (hother_ne e.1 e.2).1⟩,
      tgt := fun o => match o with | none => ⟨u₂, hu2_ne⟩ | some e => ⟨G.tgt e.1, (hother_ne e.1 e.2).2⟩ }
  have hcardV' : Fintype.card V' + 1 = Fintype.card G.V := card_subtype_ne v₀
  have hcardE0 : Fintype.card E0 + 2 = Fintype.card G.E := by
    have hsub : (Finset.univ.filter fun e : G.E => e ≠ e₁ ∧ e ≠ e₂) = (Finset.univ.erase e₁).erase e₂ := by
      ext e; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hge2 : 2 ≤ Fintype.card G.E := by
      have : ({e₁, e₂} : Finset G.E).card ≤ Fintype.card G.E := Finset.card_le_univ _
      rw [Finset.card_pair he12] at this; exact this
    omega
  have hcardE' : Fintype.card (Option E0) + 1 = Fintype.card G.E := by
    rw [Fintype.card_option]; omega
  have hno1' : GNo1Cut G' := by
    intro S'
    let S0 : Finset G.V := S'.image Subtype.val
    have hiff : ∀ (x : V'), x.1 ∈ S0 ↔ x ∈ S' := fun x => by
      simp only [S0, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    have hv0S0 : v₀ ∉ S0 := by
      intro h; obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp h; exact hx heq
    have hcross_eq : ∀ (S : Finset G.V), (∀ x : V', x.1 ∈ S ↔ x ∈ S') →
        ∀ e : E0, (some e ∈ gcut G' S' ↔ e.1 ∈ gcut G S) := by
      intro S hS e
      simp only [gcut, G', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hS ⟨G.src e.1, (hother_ne e.1 e.2).1⟩, hS ⟨G.tgt e.1, (hother_ne e.1 e.2).2⟩]
    have he1_S : ∀ S : Finset G.V, e₁ ∈ gcut G S ↔ (v₀ ∈ S ∧ u₁ ∉ S) ∨ (u₁ ∈ S ∧ v₀ ∉ S) := by
      intro S; simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he1_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht]
      · rw [hs, ht]; exact or_comm
    have he2_S : ∀ S : Finset G.V, e₂ ∈ gcut G S ↔ (v₀ ∈ S ∧ u₂ ∉ S) ∨ (u₂ ∈ S ∧ v₀ ∉ S) := by
      intro S; simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he2_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht]
      · rw [hs, ht]; exact or_comm
    -- Choose S = S0 if u₁ ∉ S', or insert v₀ S0 if u₁ ∈ S' — then e₁ NEVER crosses S, and e₂ crosses S iff none crosses S'!
    let S : Finset G.V := if (⟨u₁, hu1_ne⟩ : V') ∈ S' then insert v₀ S0 else S0
    have hS_V' : ∀ x : V', x.1 ∈ S ↔ x ∈ S' := by
      intro x; by_cases hu : (⟨u₁, hu1_ne⟩ : V') ∈ S'
      · simp only [S, if_pos hu, Finset.mem_insert, x.2, false_or, hiff]
      · simp only [S, if_neg hu, hiff]
    have hv0S : v₀ ∈ S ↔ (⟨u₁, hu1_ne⟩ : V') ∈ S' := by
      by_cases hu : (⟨u₁, hu1_ne⟩ : V') ∈ S'
      · simp [S, hu]
      · simp [S, hu, hv0S0]
    have hnot1 : e₁ ∉ gcut G S := by
      rw [he1_S, hv0S, hS_V' ⟨u₁, hu1_ne⟩]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h2 h1
    have he2_iff : e₂ ∈ gcut G S ↔ none ∈ gcut G' S' := by
      rw [he2_S, hv0S, hS_V' ⟨u₂, hu2_ne⟩]
      simp [gcut, G']
    have hbij : (gcut G' S').card = (gcut G S).card := by
      refine Finset.card_bij (fun o _ => match o with | none => e₂ | some e => e.1) ?_ ?_ ?_
      · rintro (rfl | e) ho
        · exact he2_iff.mpr ho
        · exact (hcross_eq S hS_V' e).mp ho
      · rintro (rfl | e) _ (rfl | e') _ h
        · rfl
        · exact absurd h.symm e'.2.2
        · exact absurd h e.2.2
        · exact congrArg some (Subtype.ext h)
      · intro e he
        by_cases h2 : e = e₂
        · subst h2; exact ⟨none, he2_iff.mp he, rfl⟩
        · have h1 : e ≠ e₁ := fun h => hnot1 (h ▸ he)
          exact ⟨some ⟨e, h1, h2⟩, (hcross_eq S hS_V' ⟨e, h1, h2⟩).mpr he, rfl⟩
    rw [hbij]; exact hno1 S
  have hnopet' : ¬ HasMinor G'.src G'.tgt petersen :=
    not_hasMinor_petersen_of_card_lt_ten G'.src G'.tgt (by change Fintype.card V' < 10; omega)
  obtain ⟨f', hf'ne, hf'cons⟩ := ih G' (by change Fintype.card V' ≤ 10; omega)
    (by change Fintype.card V' + Fintype.card (Option E0) ≤ N; omega) hno1' hnopet'
  let f : G.E → V4 := fun e =>
    if h1 : e = e₁ then f' none else if h2 : e = e₂ then f' none else f' (some ⟨e, h1, h2⟩)
  refine ⟨f, ?_, ?_⟩
  · intro e; by_cases h1 : e = e₁
    · simp only [f, dif_pos h1]; exact hf'ne none
    · by_cases h2 : e = e₂
      · simp only [f, dif_neg h1, dif_pos h2]; exact hf'ne none
      · simp only [f, dif_neg h1, dif_neg h2]; exact hf'ne (some ⟨e, h1, h2⟩)
  · intro x
    rw [vsum_split_sub G f (fun e => e ≠ e₁ ∧ e ≠ e₂) x]
    have hfilt : (Finset.univ.filter fun e : G.E => ¬ (e ≠ e₁ ∧ e ≠ e₂)) = {e₁, e₂} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hfilt, Finset.sum_pair he12]
    have hfe1 : f e₁ = f' none := by simp only [f, ↓reduceDIte]
    have hfe2 : f e₂ = f' none := by simp only [f, dif_neg he12.symm, ↓reduceDIte]
    rw [hfe1, hfe2]
    by_cases hxv0 : x = v₀
    · subst x
      have hE0z : (∑ e : E0, ((if G.src e.1 = v₀ then f e.1 else 0) + (if G.tgt e.1 = v₀ then f e.1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        simp [(hother_ne e.1 e.2).1, (hother_ne e.1 e.2).2]
      have hc1 : (if G.src e₁ = v₀ then f' none else 0) + (if G.tgt e₁ = v₀ then f' none else 0) = f' none := by
        rcases he1_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, hu1_ne]
      have hc2 : (if G.src e₂ = v₀ then f' none else 0) + (if G.tgt e₂ = v₀ then f' none else 0) = f' none := by
        rcases he2_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, hu2_ne]
      rw [hE0z, hc1, hc2, zero_add, v4_add_self]
    · have hG' := hf'cons ⟨x, hxv0⟩
      unfold vsum at hG'
      rw [Fintype.sum_option] at hG'
      have hE0_eq : (∑ e : E0, ((if G.src e.1 = x then f e.1 else 0) + (if G.tgt e.1 = x then f e.1 else 0))) =
          ∑ e : E0, ((if G'.src (some e) = ⟨x, hxv0⟩ then f' (some e) else 0) +
                     (if G'.tgt (some e) = ⟨x, hxv0⟩ then f' (some e) else 0)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [G', V']; simp only [f, dif_neg e.2.1, dif_neg e.2.2, Subtype.mk.injEq]; rfl
      have hc1 : (if G.src e₁ = x then f' none else 0) + (if G.tgt e₁ = x then f' none else 0) =
          if G'.src none = ⟨x, hxv0⟩ then f' none else 0 := by
        dsimp only [G', V']; simp only [Subtype.mk.injEq]
        rcases he1_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, Ne.symm hxv0]
      have hc2 : (if G.src e₂ = x then f' none else 0) + (if G.tgt e₂ = x then f' none else 0) =
          if G'.tgt none = ⟨x, hxv0⟩ then f' none else 0 := by
        dsimp only [G', V']; simp only [Subtype.mk.injEq]
        rcases he2_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, Ne.symm hxv0]
      rw [hE0_eq, hc1, hc2, add_comm]
      exact hG'

private lemma step_triangle (N : ℕ) (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hN : Fintype.card G.V + Fintype.card G.E ≤ N + 1) (hno1 : GNo1Cut G)
    (hLoopless : GLoopless G)
    (ih : ∀ G' : GGraph, Fintype.card G'.V ≤ 10 →
      Fintype.card G'.V + Fintype.card G'.E ≤ N →
      GNo1Cut G' → ¬ HasMinor G'.src G'.tgt petersen →
      ∃ f' : G'.E → V4, IsZ2Flow G' f')
    (htri : ∃ a b c : G.V, GAdj G a b ∧ GAdj G b c ∧ GAdj G c a) :
    ∃ f : G.E → V4, IsZ2Flow G f := by
  classical
  obtain ⟨a, b, c, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨eca, heca⟩⟩ := htri
  have hab : a ≠ b := by rintro rfl; rcases heab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hLoopless eab (h1.trans h2.symm)
  have hbc : b ≠ c := by rintro rfl; rcases hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hLoopless ebc (h1.trans h2.symm)
  have hca : c ≠ a := by rintro rfl; rcases heca with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hLoopless eca (h1.trans h2.symm)
  have hedge_ne_tri : ∀ e₁ e₂ p₁ q₁ p₂ q₂, GEnds G e₁ p₁ q₁ → GEnds G e₂ p₂ q₂ →
      (p₁ ≠ p₂ ∨ q₁ ≠ q₂) → (p₁ ≠ q₂ ∨ q₁ ≠ p₂) → e₁ ≠ e₂ := by
    intro e₁ e₂ p₁ q₁ p₂ q₂ h1 h2 hc1 hc2 heq
    subst heq
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rcases hc1 with h | h; exact h (a1.symm.trans a2); exact h (b1.symm.trans b2)
    · rcases hc2 with h | h; exact h (a1.symm.trans a2); exact h (b1.symm.trans b2)
    · rcases hc2 with h | h; exact h (b1.symm.trans b2); exact h (a1.symm.trans a2)
    · rcases hc1 with h | h; exact h (b1.symm.trans b2); exact h (a1.symm.trans a2)
  have hne_ab_bc : eab ≠ ebc := hedge_ne_tri eab ebc a b b c heab hebc (Or.inl hab) (Or.inl hca.symm)
  have hne_ab_ca : eab ≠ eca := hedge_ne_tri eab eca a b c a heab heca (Or.inl hca.symm) (Or.inr hbc)
  have hne_bc_ca : ebc ≠ eca := hedge_ne_tri ebc eca b c c a hebc heca (Or.inl hbc) (Or.inl hab.symm)
  let V' := {x : G.V // x ≠ b ∧ x ≠ c}
  let E' := {e : G.E // e ≠ eab ∧ e ≠ ebc ∧ e ≠ eca}
  let proj (x : G.V) : V' := if h : x ≠ b ∧ x ≠ c then ⟨x, h⟩ else ⟨a, hab, hca.symm⟩
  let G' : GGraph := { V := V', E := E', src := fun e => proj (G.src e.1), tgt := fun e => proj (G.tgt e.1) }
  have hcardV' : Fintype.card V' + 2 = Fintype.card G.V := by
    have hsub : (Finset.univ.filter fun x : G.V => x ≠ b ∧ x ≠ c) = (Finset.univ.erase b).erase c := by
      ext x; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hge2 : 2 ≤ Fintype.card G.V := by
      have : ({b, c} : Finset G.V).card ≤ Fintype.card G.V := Finset.card_le_univ _
      rw [Finset.card_pair hbc] at this; exact this
    omega
  have hcardE' : Fintype.card E' ≤ Fintype.card G.E := Fintype.card_subtype_le _
  have hno1' : GNo1Cut G' := by
    intro S'
    let S : Finset G.V := Finset.univ.filter fun x => proj x ∈ S'
    have hmemS : ∀ x, x ∈ S ↔ proj x ∈ S' := fun x => by simp [S]
    have habS : a ∈ S ↔ b ∈ S := by
      rw [hmemS, hmemS]; dsimp only [proj]
      rw [dif_pos ⟨hab, hca.symm⟩, dif_neg (show ¬ (b ≠ b ∧ b ≠ c) by simp)]
    have hacS : a ∈ S ↔ c ∈ S := by
      rw [hmemS, hmemS]; dsimp only [proj]
      rw [dif_pos ⟨hab, hca.symm⟩, dif_neg (show ¬ (c ≠ b ∧ c ≠ c) by simp)]
    have hnot_in : ∀ e, (GEnds G e a b ∨ GEnds G e b c ∨ GEnds G e c a) → e ∉ gcut G S := by
      intro e he
      simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      have hbcS : b ∈ S ↔ c ∈ S := habS.symm.trans hacS
      rcases he with (⟨hs, ht⟩ | ⟨hs, ht⟩) | (⟨hs, ht⟩ | ⟨hs, ht⟩) | (⟨hs, ht⟩ | ⟨hs, ht⟩) <;>
        rw [hs, ht] <;>
        (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all only [habS, hacS, hbcS])
    have hbij : (gcut G' S').card = (gcut G S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [G', hmemS] using (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        have h1 : e ≠ eab := fun h => hnot_in eab (Or.inl heab) (h ▸ he)
        have h2 : e ≠ ebc := fun h => hnot_in ebc (Or.inr (Or.inl hebc)) (h ▸ he)
        have h3 : e ≠ eca := fun h => hnot_in eca (Or.inr (Or.inr heca)) (h ▸ he)
        exact ⟨⟨e, h1, h2, h3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [G', hmemS] using (Finset.mem_filter.mp he).2⟩, rfl⟩
    rw [hbij]; exact hno1 S
  have hnopet' : ¬ HasMinor G'.src G'.tgt petersen :=
    not_hasMinor_petersen_of_card_lt_ten G'.src G'.tgt (by change Fintype.card V' < 10; omega)
  obtain ⟨f', hf'ne, hf'cons⟩ := ih G' (by change Fintype.card V' ≤ 10; omega)
    (by change Fintype.card V' + Fintype.card E' ≤ N; omega) hno1' hnopet'
  let sumE' (x : G.V) : V4 :=
    ∑ e : E', ((if G.src e.1 = x then f' e else 0) + (if G.tgt e.1 = x then f' e else 0))
  have hsum_abc : sumE' a + sumE' b + sumE' c = (0, 0) := by
    have hcomb : sumE' a + sumE' b + sumE' c = vsum G' f' ⟨a, hab, hca.symm⟩ := by
      simp only [sumE', vsum, G', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : (if G.src e.1 = a then f' e else 0) + (if G.src e.1 = b then f' e else 0) +
          (if G.src e.1 = c then f' e else 0) = if proj (G.src e.1) = ⟨a, hab, hca.symm⟩ then f' e else 0 := by
        by_cases ha : G.src e.1 = a
        · rw [ha]; simp [proj, V', hab, hca.symm]
        · by_cases hb : G.src e.1 = b
          · rw [hb]; simp [proj, V', hab.symm, hbc]
          · by_cases hc : G.src e.1 = c
            · rw [hc]; simp [proj, V', hca, hbc.symm]
            · simp [proj, V', ha, hb, hc]
      have h2 : (if G.tgt e.1 = a then f' e else 0) + (if G.tgt e.1 = b then f' e else 0) +
          (if G.tgt e.1 = c then f' e else 0) = if proj (G.tgt e.1) = ⟨a, hab, hca.symm⟩ then f' e else 0 := by
        by_cases ha : G.tgt e.1 = a
        · rw [ha]; simp [proj, V', hab, hca.symm]
        · by_cases hb : G.tgt e.1 = b
          · rw [hb]; simp [proj, V', hab.symm, hbc]
          · by_cases hc : G.tgt e.1 = c
            · rw [hc]; simp [proj, V', hca, hbc.symm]
            · simp [proj, V', ha, hb, hc]
      rw [← h1, ← h2]; abel
    rw [hcomb, hf'cons ⟨a, hab, hca.symm⟩]
  have hsum_other : ∀ x : G.V, x ≠ a → x ≠ b → x ≠ c → sumE' x = (0, 0) := by
    intro x hxa hxb hxc
    have hcomb : sumE' x = vsum G' f' ⟨x, hxb, hxc⟩ := by
      simp only [sumE', vsum, G']
      refine Finset.sum_congr rfl fun e _ => ?_
      have hpx : ∀ y : G.V, (proj y = ⟨x, hxb, hxc⟩) ↔ y = x := by
        intro y; by_cases hy : y ≠ b ∧ y ≠ c
        · dsimp only [proj, V']; rw [dif_pos hy]; simp [Subtype.mk.injEq]
        · dsimp only [proj, V']; rw [dif_neg hy]; simp only [Subtype.mk.injEq, hxa.symm, false_iff]
          rintro rfl; exact hy ⟨hxb, hxc⟩
      have hs : (if G.src e.1 = x then f' e else 0) = if proj (G.src e.1) = ⟨x, hxb, hxc⟩ then f' e else 0 := by
        by_cases h : G.src e.1 = x <;> simp [h, hpx]
      have ht : (if G.tgt e.1 = x then f' e else 0) = if proj (G.tgt e.1) = ⟨x, hxb, hxc⟩ then f' e else 0 := by
        by_cases h : G.tgt e.1 = x <;> simp [h, hpx]
      rw [hs, ht]
    rw [hcomb, hf'cons ⟨x, hxb, hxc⟩]
  obtain ⟨val, hval0, hval_a, hval_b⟩ := v4_exists_avoid2 (sumE' a) (sumE' b)
  let f : G.E → V4 := fun e =>
    if h1 : e = eab then val
    else if h2 : e = eca then val + sumE' a
    else if h3 : e = ebc then val + sumE' b
    else f' ⟨e, h1, h3, h2⟩
  refine ⟨f, ?_, ?_⟩
  · intro e
    by_cases h1 : e = eab
    · simp only [f, dif_pos h1]; exact hval0
    · by_cases h2 : e = eca
      · simp only [f, dif_neg h1, dif_pos h2]; exact hval_a
      · by_cases h3 : e = ebc
        · simp only [f, dif_neg h1, dif_neg h2, dif_pos h3]; exact hval_b
        · simp only [f, dif_neg h1, dif_neg h2, dif_neg h3]; exact hf'ne ⟨e, h1, h3, h2⟩
  · intro x
    rw [vsum_split_sub G f (fun e => e ≠ eab ∧ e ≠ ebc ∧ e ≠ eca) x]
    have hfilt : (Finset.univ.filter fun e : G.E => ¬ (e ≠ eab ∧ e ≠ ebc ∧ e ≠ eca)) = {eab, ebc, eca} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hsum_eq : (∑ e : E', ((if G.src e.1 = x then f e.1 else 0) + (if G.tgt e.1 = x then f e.1 else 0))) = sumE' x := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [f, dif_neg e.2.1, dif_neg e.2.2.2, dif_neg e.2.2.1]; rfl
    have hnot1 : eab ∉ ({ebc, eca} : Finset G.E) := by simp [hne_ab_bc, hne_ab_ca]
    rw [hfilt, Finset.sum_insert hnot1, Finset.sum_pair hne_bc_ca, hsum_eq]
    have hf1 : f eab = val := by simp only [f, ↓reduceDIte]
    have hf2 : f ebc = val + sumE' b := by simp only [f, dif_neg hne_ab_bc.symm, dif_neg hne_bc_ca, ↓reduceDIte]
    have hf3 : f eca = val + sumE' a := by simp only [f, dif_neg hne_ab_ca.symm, ↓reduceDIte]
    rw [hf1, hf2, hf3]
    have hterm : ∀ (e : G.E) (p q : G.V) (hpq : p ≠ q) (he : GEnds G e p q) (w : V4),
        (if G.src e = x then w else 0) + (if G.tgt e = x then w else 0) =
          if x = p ∨ x = q then w else 0 := by
      intro e p q hpq he w
      rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht]
      · by_cases h1 : p = x <;> by_cases h2 : q = x
        · exact absurd (h1.trans h2.symm) hpq
        · simp [h1, h2, Ne.symm h2]
        · simp [h1, h2, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · by_cases h1 : p = x <;> by_cases h2 : q = x
        · exact absurd (h1.trans h2.symm) hpq
        · simp [h1, h2, Ne.symm h2]
        · simp [h1, h2, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [hterm eab a b hab heab val, hterm ebc b c hbc hebc (val + sumE' b),
      hterm eca c a hca heca (val + sumE' a)]
    by_cases hxa : x = a
    · subst x; simp only [true_or, or_true, hab, hca.symm, or_self, ↓reduceIte]
      calc sumE' a + (val + (0 + (val + sumE' a)))
          = (val + val) + (sumE' a + sumE' a) := by abel
        _ = (0, 0) := by rw [v4_add_self, v4_add_self]; simp
    · by_cases hxb : x = b
      · subst x; simp only [true_or, or_true, hab.symm, hbc, or_self, ↓reduceIte]
        calc sumE' b + (val + (val + sumE' b + 0))
            = (val + val) + (sumE' b + sumE' b) := by abel
          _ = (0, 0) := by rw [v4_add_self, v4_add_self]; simp
      · by_cases hxc : x = c
        · subst x; simp only [true_or, or_true, hca, hbc.symm, or_self, ↓reduceIte]
          calc sumE' c + (0 + (val + sumE' b + (val + sumE' a)))
              = (sumE' a + sumE' b + sumE' c) + (val + val) := by abel
            _ = (0, 0) := by rw [hsum_abc, v4_add_self]; simp
        · simp only [hxa, hxb, hxc, or_self, ↓reduceIte, hsum_other x hxa hxb hxc]; simp

set_option maxHeartbeats 800000 in
private lemma step_c4_split (N : ℕ) (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hN : Fintype.card G.V + Fintype.card G.E ≤ N + 1) (hno1 : GNo1Cut G)
    (hLoopless : GLoopless G) (hSimple : GSimple G) (hmin3 : ∀ v : G.V, 3 ≤ gdeg G v)
    (hTriFree : GTriFree G)
    (ih : ∀ G' : GGraph, Fintype.card G'.V ≤ 10 →
      Fintype.card G'.V + Fintype.card G'.E ≤ N →
      GNo1Cut G' → ¬ HasMinor G'.src G'.tgt petersen →
      ∃ f' : G'.E → V4, IsZ2Flow G' f')
    (hdeg4 : ∃ v : G.V, 4 ≤ gdeg G v) :
    ∃ f : G.E → V4, IsZ2Flow G f := by
  classical
  obtain ⟨v, hv4⟩ := hdeg4
  let A : Finset G.V := Finset.univ.filter fun u => GAdj G v u
  let R : Finset G.V := Finset.univ.filter fun z => z ≠ v ∧ z ∉ A
  have hvA : v ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact hLoopless e (h1.trans h2.symm)
  have hA4 : 4 ≤ A.card := by rw [← gdeg_eq_nbr_card G hSimple v]; exact hv4
  have hAR_disj : Disjoint A R :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 => h2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
  have hR_le : R.card ≤ 5 := by
    have hv_not : v ∉ A ∪ R := by simp [hvA, R]
    have hle : (insert v (A ∪ R)).card ≤ Fintype.card G.V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hAR_disj] at hle
    omega
  have huR : ∀ u ∈ A, 2 ≤ (R.filter fun z => GAdj G u z).card := by
    intro u hu
    have hadj_vu : GAdj G v u := (Finset.mem_filter.mp hu).2
    have hsub : (Finset.univ.filter fun z => GAdj G u z).erase v ⊆ R.filter (fun z => GAdj G u z) := by
      intro z hz
      have ⟨hzne, hadj_uz⟩ := Finset.mem_erase.mp hz
      have hadj_uz' : GAdj G u z := (Finset.mem_filter.mp hadj_uz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzne, ?_⟩, hadj_uz'⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hadj_vz
      have hadj_zv : GAdj G z v := by
        obtain ⟨e, he⟩ := hadj_vz; exact ⟨e, by rcases he with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩⟩
      exact hTriFree v u z hadj_vu hadj_uz' hadj_zv
    have hv_mem : v ∈ Finset.univ.filter (fun z => GAdj G u z) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨e, he⟩ := hadj_vu; exact ⟨e, by rcases he with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩⟩
    have hcard_u : (Finset.univ.filter fun z => GAdj G u z).card = gdeg G u := (gdeg_eq_nbr_card G hSimple u).symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_mem, hcard_u] at hle
    have := hmin3 u; omega
  -- Double-count edges between A and R to find z ∈ R with ≥ 2 neighbors in A!
  have hsum_ge8 : 8 ≤ ∑ z ∈ R, (A.filter fun u => GAdj G u z).card := by
    have hswap : ∑ u ∈ A, (R.filter fun z => GAdj G u z).card =
        ∑ z ∈ R, (A.filter fun u => GAdj G u z).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [← hswap]
    calc 8 ≤ 2 * A.card := by omega
      _ = ∑ _u ∈ A, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ A, (R.filter fun z => GAdj G u z).card := Finset.sum_le_sum huR
  have hex_z : ∃ z ∈ R, 2 ≤ (A.filter fun u => GAdj G u z).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ z ∈ R, (A.filter fun u => GAdj G u z).card ≤ R.card := by
      calc ∑ z ∈ R, (A.filter fun u => GAdj G u z).card
          ≤ ∑ _z ∈ R, 1 := Finset.sum_le_sum fun z hz => Nat.le_of_lt_succ (hall z hz)
        _ = R.card := by simp
    omega
  obtain ⟨z, hzR, hz2⟩ := hex_z
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter fun u => GAdj G u z).card)
  have huA : u ∈ A := (Finset.mem_filter.mp hu).1
  have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
  have ⟨evu, hevu⟩ : GAdj G v u := (Finset.mem_filter.mp huA).2
  have ⟨evw, hevw⟩ : GAdj G v w := (Finset.mem_filter.mp hwA).2
  have ⟨euz, heuz⟩ : GAdj G u z := (Finset.mem_filter.mp hu).2
  have ⟨ewz, hewz⟩ : GAdj G w z := (Finset.mem_filter.mp hw).2
  have hzv : z ≠ v := (Finset.mem_filter.mp hzR).2.1
  have hzA : z ∉ A := (Finset.mem_filter.mp hzR).2.2
  have huv : u ≠ v := fun h => hvA (h ▸ huA)
  have hwv : w ≠ v := fun h => hvA (h ▸ hwA)
  have huz : u ≠ z := fun h => hzA (h ▸ huA)
  have hwz : w ≠ z := fun h => hzA (h ▸ hwA)
  -- All 4 edges are pairwise distinct.
  have hedge_ne : ∀ e₁ e₂ p₁ q₁ p₂ q₂, GEnds G e₁ p₁ q₁ → GEnds G e₂ p₂ q₂ →
      (p₁ ≠ p₂ ∨ q₁ ≠ q₂) → (p₁ ≠ q₂ ∨ q₁ ≠ p₂) → e₁ ≠ e₂ := by
    intro e₁ e₂ p₁ q₁ p₂ q₂ h1 h2 hc1 hc2 heq
    subst heq
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rcases hc1 with h | h; exact h (a1.symm.trans a2); exact h (b1.symm.trans b2)
    · rcases hc2 with h | h; exact h (a1.symm.trans a2); exact h (b1.symm.trans b2)
    · rcases hc2 with h | h; exact h (b1.symm.trans b2); exact h (a1.symm.trans a2)
    · rcases hc1 with h | h; exact h (b1.symm.trans b2); exact h (a1.symm.trans a2)
  have n12 : evu ≠ evw := hedge_ne evu evw v u v w hevu hevw (Or.inr huw) (Or.inl hwv.symm)
  have n13 : evu ≠ euz := hedge_ne evu euz v u u z hevu heuz (Or.inl huv.symm) (Or.inl hzv.symm)
  have n14 : evu ≠ ewz := hedge_ne evu ewz v u w z hevu hewz (Or.inl hwv.symm) (Or.inl hzv.symm)
  have n23 : evw ≠ euz := hedge_ne evw euz v w u z hevw heuz (Or.inl huv.symm) (Or.inl hzv.symm)
  have n24 : evw ≠ ewz := hedge_ne evw ewz v w w z hevw hewz (Or.inl hwv.symm) (Or.inl hzv.symm)
  have n34 : euz ≠ ewz := hedge_ne euz ewz u z w z heuz hewz (Or.inl huw) (Or.inl huz)
  -- Contract `{u, w, z}` to `u` and delete `{evu, evw, euz, ewz}`!
  let V' := {x : G.V // x ≠ w ∧ x ≠ z}
  let E' := {e : G.E // e ≠ evu ∧ e ≠ evw ∧ e ≠ euz ∧ e ≠ ewz}
  let proj (x : G.V) : V' := if h : x ≠ w ∧ x ≠ z then ⟨x, h⟩ else ⟨u, huw, huz⟩
  let G' : GGraph := { V := V', E := E', src := fun e => proj (G.src e.1), tgt := fun e => proj (G.tgt e.1) }
  have hcardV' : Fintype.card V' + 2 = Fintype.card G.V := by
    have hsub : (Finset.univ.filter fun x : G.V => x ≠ w ∧ x ≠ z) = (Finset.univ.erase w).erase z := by
      ext x; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwz.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hge2 : 2 ≤ Fintype.card G.V := by
      have : ({w, z} : Finset G.V).card ≤ Fintype.card G.V := Finset.card_le_univ _
      rw [Finset.card_pair hwz] at this; exact this
    omega
  have hcardE' : Fintype.card E' ≤ Fintype.card G.E := Fintype.card_subtype_le _
  have hno1' : GNo1Cut G' := by
    intro S'
    let S : Finset G.V := Finset.univ.filter fun x => proj x ∈ S'
    have hmemS : ∀ x, x ∈ S ↔ proj x ∈ S' := fun x => by simp [S]
    have huwS : u ∈ S ↔ w ∈ S := by
      rw [hmemS, hmemS]; dsimp only [proj]
      rw [dif_pos ⟨huw, huz⟩, dif_neg (show ¬ (w ≠ w ∧ w ≠ z) by simp)]
    have huzS : u ∈ S ↔ z ∈ S := by
      rw [hmemS, hmemS]; dsimp only [proj]
      rw [dif_pos ⟨huw, huz⟩, dif_neg (show ¬ (z ≠ w ∧ z ≠ z) by simp)]
    have hnot3 : euz ∉ gcut G S := by
      simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases heuz with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] <;>
        (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all only [huzS])
    have hnot4 : ewz ∉ gcut G S := by
      simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      have hwzS : w ∈ S ↔ z ∈ S := huwS.symm.trans huzS
      rcases hewz with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] <;>
        (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all only [hwzS])
    have hevu_S : evu ∈ gcut G S ↔ (v ∈ S ∧ u ∉ S) ∨ (u ∈ S ∧ v ∉ S) := by
      simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hevu with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht]
      · rw [hs, ht]; exact or_comm
    have hevw_S : evw ∈ gcut G S ↔ (v ∈ S ∧ u ∉ S) ∨ (u ∈ S ∧ v ∉ S) := by
      simp only [gcut, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hevw with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht, ← huwS]
      · rw [hs, ht, ← huwS]; exact or_comm
    have hcard_rel : (gcut G' S').card =
        ((gcut G S).filter fun e => e ≠ evu ∧ e ≠ evw ∧ e ≠ euz ∧ e ≠ ewz).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [G', hmemS] using (Finset.mem_filter.mp he).2⟩, e.2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        have ⟨hc, hne⟩ := Finset.mem_filter.mp he
        exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [G', hmemS] using (Finset.mem_filter.mp hc).2⟩, rfl⟩
    by_cases hsame : v ∈ S ↔ u ∈ S
    · have hnot1 : evu ∉ gcut G S := by rw [hevu_S]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
      have hnot2 : evw ∉ gcut G S := by rw [hevw_S]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
      have heq : (gcut G S).filter (fun e => e ≠ evu ∧ e ≠ evw ∧ e ≠ euz ∧ e ≠ ewz) = gcut G S := by
        ext e; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro he; exact ⟨fun h => hnot1 (h ▸ he), fun h => hnot2 (h ▸ he), fun h => hnot3 (h ▸ he), fun h => hnot4 (h ▸ he)⟩
      rw [hcard_rel, heq]; exact hno1 S
    · have h1m : evu ∈ gcut G S := by
        rw [hevu_S]; by_cases hvS : v ∈ S <;> by_cases huS : u ∈ S <;> simp_all
      have h2m : evw ∈ gcut G S := by
        rw [hevw_S]; by_cases hvS : v ∈ S <;> by_cases huS : u ∈ S <;> simp_all
      have her : (gcut G S).filter (fun e => e ≠ evu ∧ e ≠ evw ∧ e ≠ euz ∧ e ≠ ewz) =
          ((gcut G S).erase evu).erase evw := by
        ext e; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨he, h1, h2, _, _⟩; exact ⟨h2, h1, he⟩
        · rintro ⟨h2, h1, he⟩; exact ⟨he, h1, h2, fun h => hnot3 (h ▸ he), fun h => hnot4 (h ▸ he)⟩
      rw [hcard_rel, her, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨n12.symm, h2m⟩),
        Finset.card_erase_of_mem h1m]
      -- Mantel bound gives `(gcut G S).card ≥ 4`!
      have hge4 : 4 ≤ (gcut G S).card := by
        by_cases hvS : v ∈ S
        · have huS' : u ∉ S := fun h => hsame ⟨fun _ => h, fun _ => hvS⟩
          have hwS' : w ∉ S := fun h => huS' (huwS.mpr h)
          have hzS' : z ∉ S := fun h => huS' (huzS.mpr h)
          have hS3 : 3 ≤ Sᶜ.card := by
            have hsub : ({u, w, z} : Finset G.V) ⊆ Sᶜ := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> simp [huS', hwS', hzS']
            have h3 : ({u, w, z} : Finset G.V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz]
            exact h3 ▸ Finset.card_le_card hsub
          rw [← gcut_compl G S]
          exact mantel_cut_ge_four G hcard10 hSimple hTriFree hmin3 v hv4 Sᶜ hS3 (by simp [hvS])
        · have huS' : u ∈ S := by_contra fun h => hsame ⟨fun hv => absurd hv hvS, fun hu => absurd hu h⟩
          have hwS' : w ∈ S := huwS.mp huS'
          have hzS' : z ∈ S := huzS.mp huS'
          have hS3 : 3 ≤ S.card := by
            have hsub : ({u, w, z} : Finset G.V) ⊆ S := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have h3 : ({u, w, z} : Finset G.V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz]
            exact h3 ▸ Finset.card_le_card hsub
          exact mantel_cut_ge_four G hcard10 hSimple hTriFree hmin3 v hv4 S hS3 hvS
      omega
  have hnopet' : ¬ HasMinor G'.src G'.tgt petersen :=
    not_hasMinor_petersen_of_card_lt_ten G'.src G'.tgt (by change Fintype.card V' < 10; omega)
  obtain ⟨f', hf'ne, hf'cons⟩ := ih G' (by change Fintype.card V' ≤ 10; omega)
    (by change Fintype.card V' + Fintype.card E' ≤ N; omega) hno1' hnopet'
  let sumE' (x : G.V) : V4 :=
    ∑ e : E', ((if G.src e.1 = x then f' e else 0) + (if G.tgt e.1 = x then f' e else 0))
  have hsum_uwz : sumE' u + sumE' w + sumE' z = (0, 0) := by
    have hcomb : sumE' u + sumE' w + sumE' z = vsum G' f' ⟨u, huw, huz⟩ := by
      simp only [sumE', vsum, G', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : (if G.src e.1 = u then f' e else 0) + (if G.src e.1 = w then f' e else 0) +
          (if G.src e.1 = z then f' e else 0) = if proj (G.src e.1) = ⟨u, huw, huz⟩ then f' e else 0 := by
        by_cases ha : G.src e.1 = u
        · rw [ha]; simp [proj, V', huw, huz]
        · by_cases hb : G.src e.1 = w
          · rw [hb]; simp [proj, V', huw.symm, hwz]
          · by_cases hc : G.src e.1 = z
            · rw [hc]; simp [proj, V', huz.symm, hwz.symm]
            · simp [proj, V', ha, hb, hc]
      have h2 : (if G.tgt e.1 = u then f' e else 0) + (if G.tgt e.1 = w then f' e else 0) +
          (if G.tgt e.1 = z then f' e else 0) = if proj (G.tgt e.1) = ⟨u, huw, huz⟩ then f' e else 0 := by
        by_cases ha : G.tgt e.1 = u
        · rw [ha]; simp [proj, V', huw, huz]
        · by_cases hb : G.tgt e.1 = w
          · rw [hb]; simp [proj, V', huw.symm, hwz]
          · by_cases hc : G.tgt e.1 = z
            · rw [hc]; simp [proj, V', huz.symm, hwz.symm]
            · simp [proj, V', ha, hb, hc]
      rw [← h1, ← h2]; abel
    rw [hcomb, hf'cons ⟨u, huw, huz⟩]
  have hsum_other : ∀ x : G.V, x ≠ u → x ≠ w → x ≠ z → sumE' x = (0, 0) := by
    intro x hxu hxw hxz
    have hcomb : sumE' x = vsum G' f' ⟨x, hxw, hxz⟩ := by
      simp only [sumE', vsum, G']
      refine Finset.sum_congr rfl fun e _ => ?_
      have hpx : ∀ y : G.V, (proj y = ⟨x, hxw, hxz⟩) ↔ y = x := by
        intro y; by_cases hy : y ≠ w ∧ y ≠ z
        · dsimp only [proj, V']; rw [dif_pos hy]; simp [Subtype.mk.injEq]
        · dsimp only [proj, V']; rw [dif_neg hy]; simp only [Subtype.mk.injEq, hxu.symm, false_iff]
          rintro rfl; exact hy ⟨hxw, hxz⟩
      have hs : (if G.src e.1 = x then f' e else 0) = if proj (G.src e.1) = ⟨x, hxw, hxz⟩ then f' e else 0 := by
        by_cases h : G.src e.1 = x <;> simp [h, hpx]
      have ht : (if G.tgt e.1 = x then f' e else 0) = if proj (G.tgt e.1) = ⟨x, hxw, hxz⟩ then f' e else 0 := by
        by_cases h : G.tgt e.1 = x <;> simp [h, hpx]
      rw [hs, ht]
    rw [hcomb, hf'cons ⟨x, hxw, hxz⟩]
  obtain ⟨val, hval0, hval_u, hval_w⟩ := v4_exists_avoid2 (sumE' u) (sumE' w)
  let f : G.E → V4 := fun e =>
    if h1 : e = evu then val
    else if h2 : e = evw then val
    else if h3 : e = euz then val + sumE' u
    else if h4 : e = ewz then val + sumE' w
    else f' ⟨e, h1, h2, h3, h4⟩
  refine ⟨f, ?_, ?_⟩
  · intro e
    by_cases h1 : e = evu
    · simp only [f, dif_pos h1]; exact hval0
    · by_cases h2 : e = evw
      · simp only [f, dif_neg h1, dif_pos h2]; exact hval0
      · by_cases h3 : e = euz
        · simp only [f, dif_neg h1, dif_neg h2, dif_pos h3]; exact hval_u
        · by_cases h4 : e = ewz
          · simp only [f, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]; exact hval_w
          · simp only [f, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]; exact hf'ne ⟨e, h1, h2, h3, h4⟩
  · intro x
    unfold vsum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : G.E => e ≠ evu ∧ e ≠ evw ∧ e ≠ euz ∧ e ≠ ewz)]
    have hfilt : (Finset.univ.filter fun e : G.E => ¬ (e ≠ evu ∧ e ≠ evw ∧ e ≠ euz ∧ e ≠ ewz)) =
        {evu, evw, euz, ewz} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hfe : ∀ e : E', f e.1 = f' e := fun e => by
      dsimp only [f]
      rw [dif_neg e.2.1, dif_neg e.2.2.1, dif_neg e.2.2.2.1, dif_neg e.2.2.2.2]
    have hsum_eq : (∑ e ∈ Finset.univ.filter (fun e : G.E => e ≠ evu ∧ e ≠ evw ∧ e ≠ euz ∧ e ≠ ewz),
        ((if G.src e = x then f e else 0) + (if G.tgt e = x then f e else 0))) = sumE' x := by
      symm
      refine Finset.sum_nbij Subtype.val (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        fun e _ => by rw [hfe e]
    have hnot1 : evu ∉ ({evw, euz, ewz} : Finset G.E) := by simp [n12, n13, n14]
    have hnot2 : evw ∉ ({euz, ewz} : Finset G.E) := by simp [n23, n24]
    rw [hfilt, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_pair n34, hsum_eq]
    have hf1 : f evu = val := by simp only [f, ↓reduceDIte]
    have hf2 : f evw = val := by simp only [f, dif_neg n12.symm, ↓reduceDIte]
    have hf3 : f euz = val + sumE' u := by simp only [f, dif_neg n13.symm, dif_neg n23.symm, ↓reduceDIte]
    have hf4 : f ewz = val + sumE' w := by simp only [f, dif_neg n14.symm, dif_neg n24.symm, dif_neg n34.symm, ↓reduceDIte]
    rw [hf1, hf2, hf3, hf4]
    have hterm : ∀ (e : G.E) (p q : G.V) (hpq : p ≠ q) (he : GEnds G e p q) (val0 : V4),
        (if G.src e = x then val0 else 0) + (if G.tgt e = x then val0 else 0) =
          if x = p ∨ x = q then val0 else 0 := by
      intro e p q hpq he val0
      rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht]
      · by_cases h1 : p = x <;> by_cases h2 : q = x
        · exact absurd (h1.trans h2.symm) hpq
        · simp [h1, h2, Ne.symm h2]
        · simp [h1, h2, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · by_cases h1 : p = x <;> by_cases h2 : q = x
        · exact absurd (h1.trans h2.symm) hpq
        · simp [h1, h2, Ne.symm h2]
        · simp [h1, h2, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [hterm evu v u huv.symm hevu val, hterm evw v w hwv.symm hevw val,
      hterm euz u z huz heuz (val + sumE' u), hterm ewz w z hwz hewz (val + sumE' w)]
    by_cases hxv : x = v
    · subst x
      simp only [true_or, or_true, huv.symm, hwv.symm, hzv.symm, or_self, ↓reduceIte,
        hsum_other v huv.symm hwv.symm hzv.symm, show ((0 : ZMod 2), (0 : ZMod 2)) = (0 : V4) from rfl]
      calc (0 : V4) + (val + (val + (0 + 0))) = val + val := by abel
        _ = 0 := v4_add_self val
    · by_cases hxu : x = u
      · subst x
        simp only [true_or, or_true, huv, huw, huz, or_self, ↓reduceIte]
        calc sumE' u + (val + (0 + (val + sumE' u + 0)))
            = (val + val) + (sumE' u + sumE' u) := by abel
          _ = (0, 0) := by rw [v4_add_self, v4_add_self]; simp
      · by_cases hxw : x = w
        · subst x
          simp only [true_or, or_true, hwv, huw.symm, hwz, or_self, ↓reduceIte]
          calc sumE' w + (0 + (val + (0 + (val + sumE' w))))
              = (val + val) + (sumE' w + sumE' w) := by abel
            _ = (0, 0) := by rw [v4_add_self, v4_add_self]; simp
        · by_cases hxz : x = z
          · subst x
            simp only [true_or, or_true, hzv, huz.symm, hwz.symm, or_self, ↓reduceIte]
            calc sumE' z + (0 + (0 + (val + sumE' u + (val + sumE' w))))
                = (sumE' u + sumE' w + sumE' z) + (val + val) := by abel
              _ = (0, 0) := by rw [hsum_uwz, v4_add_self]; simp
          · simp only [hxv, hxu, hxw, hxz, or_self, ↓reduceIte, hsum_other x hxu hxw hxz]; simp

private lemma step_cubic (G : GGraph) (hcard10 : Fintype.card G.V ≤ 10)
    (hno1 : GNo1Cut G) (hnopet : ¬ HasMinor G.src G.tgt petersen)
    (hLoopless : GLoopless G) (hmin3 : ∀ v : G.V, 3 ≤ gdeg G v)
    (hdeg4 : ∀ v : G.V, ¬ 4 ≤ gdeg G v) :
    ∃ f : G.E → V4, IsZ2Flow G f := by
  classical
  have hcubic' : ∀ v : G.V, (Finset.univ.filter fun e => G.src e = v ∨ G.tgt e = v).card = 3 := by
    intro v; rw [← gdeg_eq_card_inc G hLoopless v]; have := hmin3 v; have := hdeg4 v; omega
  let M : Opg4FlowSmall.MGraph :=
    { V := G.V, E := G.E, src := G.src, tgt := G.tgt,
      loopless := hLoopless, cubic := hcubic', no1cut := hno1 }
  rcases Opg4FlowSmall.small_cubic_colorable_or_girth5 (Fintype.card G.V) hcard10 M rfl with
    ⟨c, hc⟩ | ⟨h10, hMsimp, hno3, hno4⟩
  · -- Convert proper 3-edge-coloring `c : G.E → Fin 3` to a nowhere-zero `V4`-flow!
    let colV4 : Fin 3 → V4 := fun k => match k with | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1)
    refine ⟨fun e => colV4 (c e), ?_, ?_⟩
    · intro e; dsimp only [colV4]; generalize c e = k; fin_cases k <;> decide
    · intro v
      have huniq : ∀ k : Fin 3, ∃! e : G.E, (G.src e = v ∨ G.tgt e = v) ∧ c e = k := by
        intro k
        let inc : Finset G.E := Finset.univ.filter fun e => G.src e = v ∨ G.tgt e = v
        have hinj : Set.InjOn c (inc : Set G.E) := fun e₁ h1 e₂ h2 hceq => by
          by_contra hne
          exact hc e₁ e₂ hne ⟨v, (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
            (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2⟩ hceq
        have himg : inc.image c = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcubic' v]; decide)
        obtain ⟨e, he, hce⟩ := Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ k)
        refine ⟨e, ⟨(Finset.mem_filter.mp he).2, hce⟩, ?_⟩
        rintro e' ⟨he', hce'⟩
        exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'⟩))
          (Finset.mem_coe.mpr he) (hce'.trans hce.symm)
      obtain ⟨e0, ⟨hi0, hc0⟩, hu0⟩ := huniq 0
      obtain ⟨e1, ⟨hi1, hc1⟩, hu1⟩ := huniq 1
      obtain ⟨e2, ⟨hi2, hc2⟩, hu2⟩ := huniq 2
      have h01 : e0 ≠ e1 := fun h => by rw [h, hc1] at hc0; exact absurd hc0 (by decide)
      have h02 : e0 ≠ e2 := fun h => by rw [h, hc2] at hc0; exact absurd hc0 (by decide)
      have h12 : e1 ≠ e2 := fun h => by rw [h, hc2] at hc1; exact absurd hc1 (by decide)
      have hinc_eq : (Finset.univ.filter fun e : G.E => G.src e = v ∨ G.tgt e = v) = {e0, e1, e2} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi
          have hk : c e = 0 ∨ c e = 1 ∨ c e = 2 := by generalize c e = k; fin_cases k <;> simp
          rcases hk with h | h | h
          · exact Or.inl (hu0 e ⟨hi, h⟩)
          · exact Or.inr (Or.inl (hu1 e ⟨hi, h⟩))
          · exact Or.inr (Or.inr (hu2 e ⟨hi, h⟩))
        · rintro (rfl | rfl | rfl) <;> assumption
      have hsum_inc : vsum G (fun e => colV4 (c e)) v =
          ∑ e ∈ Finset.univ.filter (fun e : G.E => G.src e = v ∨ G.tgt e = v), colV4 (c e) := by
        unfold vsum
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v
        · exact absurd (hs.trans ht.symm) (hLoopless e)
        · simp [hs, ht]
        · simp [hs, ht]
        · simp [hs, ht]
      rw [hsum_inc, hinc_eq, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
        hc0, hc1, hc2]
      decide
  · exfalso
    obtain ⟨φ, hφ_inj, hφ_adj⟩ := Opg4FlowSmall.girth5_10_petersen M h10 hMsimp hno3 hno4
    refine hnopet ⟨fun p => {φ p}, fun p => Set.singleton_nonempty (φ p),
      fun p q hpq => Set.disjoint_singleton.mpr (fun h => hpq (hφ_inj h)),
      fun p u hu w hw => by rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hw],
      fun p q hpq => ?_⟩
    obtain ⟨e, he⟩ := hφ_adj p q hpq
    exact ⟨e, by rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩⟩


private theorem small_general_z2flow :
    ∀ (N : ℕ) (G : GGraph),
      Fintype.card G.V ≤ 10 →
      Fintype.card G.V + Fintype.card G.E ≤ N →
      GNo1Cut G →
      ¬ HasMinor G.src G.tgt petersen →
      ∃ f : G.E → V4, IsZ2Flow G f := by
  intro N
  induction N with
  | zero =>
    intro G _ hN _ _
    have hE : IsEmpty G.E := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨fun e => hE.elim e, fun e => hE.elim e, fun v => by simp [vsum]; rfl⟩
  | succ N ih =>
    intro G hcard10 hN hno1 hnopet
    by_cases hloop : ∃ e₀ : G.E, G.src e₀ = G.tgt e₀
    · exact step_loop N G hcard10 hN hno1 hnopet ih hloop
    push Not at hloop
    have hLoopless : GLoopless G := hloop
    by_cases hiso : ∃ v₀ : G.V, gdeg G v₀ = 0
    · exact step_iso N G hcard10 hN hno1 hLoopless ih hiso
    push Not at hiso
    have hmin2 : ∀ v : G.V, 2 ≤ gdeg G v := fun v => by
      have h0 := hiso v
      have h1 : gdeg G v ≠ 1 := by rw [gdeg_eq_cut_singleton G hLoopless v]; exact hno1 {v}
      omega
    by_cases hdigon : ∃ e₁ e₂ : G.E, e₁ ≠ e₂ ∧ GEnds G e₁ (G.src e₂) (G.tgt e₂)
    · exact step_digon N G hcard10 hN hno1 hLoopless ih hdigon
    push Not at hdigon
    have hSimple : GSimple G := ⟨hLoopless, fun e₁ e₂ h => by_contra fun hne => hdigon e₁ e₂ hne h⟩
    by_cases hdeg2 : ∃ v₀ : G.V, gdeg G v₀ = 2
    · exact step_deg2 N G hcard10 hN hno1 hLoopless ih hdeg2
    push Not at hdeg2
    have hmin3 : ∀ v : G.V, 3 ≤ gdeg G v := fun v => by have := hmin2 v; have := hdeg2 v; omega
    by_cases htri : ∃ a b c : G.V, GAdj G a b ∧ GAdj G b c ∧ GAdj G c a
    · exact step_triangle N G hcard10 hN hno1 hLoopless ih htri
    push Not at htri
    have hTriFree : GTriFree G := htri
    by_cases hdeg4 : ∃ v : G.V, 4 ≤ gdeg G v
    · exact step_c4_split N G hcard10 hN hno1 hLoopless hSimple hmin3 hTriFree ih hdeg4
    push Not at hdeg4
    exact step_cubic G hcard10 hno1 hnopet hLoopless hmin3 (fun v h => by have := hdeg4 v; omega)

/-- General Small 4-Flow Theorem: every bridgeless finite multigraph on `≤ 10` vertices
with no Petersen minor has a nowhere-zero 4-flow. -/
theorem small_4flow (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hcard10 : Fintype.card V ≤ 10)
    (hbridge : Bridgeless tail head) (hnopet : ¬ HasMinor tail head petersen) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  classical
  have hno1 : ∀ S : Finset V,
      (Finset.univ.filter fun e : E => (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S)).card ≠ 1 := by
    intro S h1
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hem : e ∈ Finset.univ.filter fun e : E => (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S) := by
      rw [he]; exact Finset.mem_singleton_self e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hem
    have hstay : ∀ u w, Relation.ReflTransGen (AdjWithout tail head e) u w → (u ∈ S ↔ w ∈ S) := by
      intro u w hr
      induction hr with
      | refl => rfl
      | tail _ hstep ih =>
        rw [ih]
        obtain ⟨e', he'ne, he'ends⟩ := hstep
        have he'not : e' ∉ Finset.univ.filter fun d : E => (tail d ∈ S ∧ head d ∉ S) ∨ (head d ∈ S ∧ tail d ∉ S) := by
          rw [he, Finset.mem_singleton]; exact he'ne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'not
        rcases he'ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hst := hstay (tail e) (head e) (hbridge e)
    rcases hem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hst.mp h1)
    · exact h2 (hst.mpr h1)
  let G : GGraph := { V := V, E := E, src := tail, tgt := head }
  obtain ⟨f, hf⟩ := small_general_z2flow (Fintype.card V + Fintype.card E) G hcard10 le_rfl hno1 hnopet
  exact nz4flow_of_z2flow G f hf

end Opg4FlowGen

theorem OMA.solution : OMA.R_opg_4_flow_conjecture_R3_H2_R1.H1 := by
  intro V E _ _ _ tail head hcard10 hbridge hnopet _ _
  exact Opg4FlowGen.small_4flow V E tail head hcard10 hbridge hnopet
