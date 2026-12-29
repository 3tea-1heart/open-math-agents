import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R1

open Finset OMA.S_opg_strong_5_cycle_double_cover_conjecture

namespace OpgStrong5CDC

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

def cut (M : MGraph) (S : Finset M.V) : Finset M.E :=
  Finset.univ.filter fun e => (M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.tgt e ∈ S ∧ M.src e ∉ S)

lemma no1cut_cut (M : MGraph) (S : Finset M.V) : (cut M S).card ≠ 1 :=
  M.no1cut S

lemma mem_cut (M : MGraph) (S : Finset M.V) (e : M.E) :
    e ∈ cut M S ↔ (M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.tgt e ∈ S ∧ M.src e ∉ S) := by
  simp [cut]

lemma cut_compl (M : MGraph) (S : Finset M.V) : cut M Sᶜ = cut M S := by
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

lemma simple_eq_of_ends {M : MGraph} (hsimple : IsSimple M) {e₁ e₂ : M.E} {u w : M.V}
    (h1 : Ends M e₁ u w) (h2 : Ends M e₂ u w) : e₁ = e₂ := by
  rcases h2 with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact hsimple e₁ e₂ (by rw [hs, ht]; exact h1)
  · exact hsimple e₁ e₂ (by rw [hs, ht]; exact h1.symm)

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

lemma third_edge_at (M : MGraph) (v : M.V) (e₁ e₂ : M.E) (h12 : e₁ ≠ e₂)
    (h1 : Inc M v e₁) (h2 : Inc M v e₂) :
    ∃ e₃ : M.E, Inc M v e₃ ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧
      ∀ e, Inc M v e → e = e₁ ∨ e = e₂ ∨ e = e₃ := by
  obtain ⟨f₁, f₂, f₃, hf12, hf13, hf23, hinc⟩ := incident_three M v
  rcases (hinc e₁).mp h1 with rfl | rfl | rfl <;>
    rcases (hinc e₂).mp h2 with rfl | rfl | rfl
  · exact absurd rfl h12
  · exact ⟨f₃, (hinc f₃).mpr (Or.inr (Or.inr rfl)), hf13.symm, hf23.symm, fun e he => (hinc e).mp he⟩
  · exact ⟨f₂, (hinc f₂).mpr (Or.inr (Or.inl rfl)), hf12.symm, hf23,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl <;> tauto⟩
  · exact ⟨f₃, (hinc f₃).mpr (Or.inr (Or.inr rfl)), hf23.symm, hf13.symm,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl <;> tauto⟩
  · exact absurd rfl h12
  · exact ⟨f₁, (hinc f₁).mpr (Or.inl rfl), hf12, hf13,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl <;> tauto⟩
  · exact ⟨f₂, (hinc f₂).mpr (Or.inr (Or.inl rfl)), hf23, hf12.symm,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl <;> tauto⟩
  · exact ⟨f₁, (hinc f₁).mpr (Or.inl rfl), hf13, hf12,
      fun e he => by rcases (hinc e).mp he with rfl | rfl | rfl <;> tauto⟩
  · exact absurd rfl h12

/-- Handshaking modulo 2: if `|cut M S|` is even, then `|S|` is even. -/
lemma even_card_of_even_cut (M : MGraph) (S : Finset M.V) (hcut : Even (cut M S).card) :
    Even S.card := by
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
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun v : α => v ∉ R) = Finset.univ \ R := by
    ext v; simp
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ]

/-- Delete a closed component `R` (`cut M R = ∅`) to obtain a smaller `MGraph`. -/
def deleteComp (M : MGraph) (R : Finset M.V) (hcut : cut M R = ∅) : MGraph where
  V := {v : M.V // v ∉ R}
  E := {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R}
  src := fun e => ⟨M.src e.1, e.2.1⟩
  tgt := fun e => ⟨M.tgt e.1, e.2.2⟩
  loopless := fun e h => M.loopless e.1 (congrArg Subtype.val h)
  cubic := fun ⟨v, hv⟩ => by
    have hbij : (Finset.univ.filter fun e : {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R} =>
          (⟨M.src e.1, e.2.1⟩ : {v : M.V // v ∉ R}) = ⟨v, hv⟩ ∨
          (⟨M.tgt e.1, e.2.2⟩ : {v : M.V // v ∉ R}) = ⟨v, hv⟩).card =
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
          rcases he with h | h
          · exact ⟨h.symm ▸ hv, fun ht => hnotcut (Or.inr ⟨ht, h.symm ▸ hv⟩)⟩
          · exact ⟨fun hs => hnotcut (Or.inl ⟨hs, h.symm ▸ hv⟩), h.symm ▸ hv⟩
        refine ⟨⟨e, hboth⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq]
        exact he
    rw [hbij, M.cubic v]
  no1cut := fun S' => by
    let S : Finset M.V := S'.image Subtype.val
    have hiff : ∀ (x : {v : M.V // v ∉ R}), x.1 ∈ S ↔ x ∈ S' := fun x => by
      simp only [S, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    have hsub : ∀ v ∈ S, v ∉ R := by
      intro v hv; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hv; exact hw
    have hbij : (Finset.univ.filter fun e : {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R} =>
          ((⟨M.src e.1, e.2.1⟩ : {v : M.V // v ∉ R}) ∈ S' ∧ (⟨M.tgt e.1, e.2.2⟩ : {v : M.V // v ∉ R}) ∉ S') ∨
          ((⟨M.tgt e.1, e.2.2⟩ : {v : M.V // v ∉ R}) ∈ S' ∧ (⟨M.src e.1, e.2.1⟩ : {v : M.V // v ∉ R}) ∉ S')).card =
        (cut M S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [mem_cut, hiff ⟨M.src e.1, e.2.1⟩, hiff ⟨M.tgt e.1, e.2.2⟩]
        exact he
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rw [mem_cut] at he
        have hnotcut : e ∉ cut M R := by rw [hcut]; simp
        rw [mem_cut] at hnotcut
        have hboth : M.src e ∉ R ∧ M.tgt e ∉ R := by
          rcases he with ⟨hs, _⟩ | ⟨ht, _⟩
          · have := hsub _ hs; tauto
          · have := hsub _ ht; tauto
        refine ⟨⟨e, hboth⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hiff ⟨M.src e, hboth.1⟩, ← hiff ⟨M.tgt e, hboth.2⟩]
        exact he
    rw [hbij]
    exact no1cut_cut M S

-- Replace a 2-cut block `R` (`cut M R = {e₁, e₂}` with external endpoints `x₁ ≠ x₂`)
-- by a single new edge between `x₁` and `x₂`.
set_option maxHeartbeats 800000 in
def replace2Cut (M : MGraph) (R : Finset M.V)
    (e₁ e₂ : M.E) (x₁ x₂ : M.V) (hx1 : x₁ ∉ R) (hx2 : x₂ ∉ R) (hx12 : x₁ ≠ x₂)
    (hend1 : ∃ u₁ ∈ R, Ends M e₁ u₁ x₁)
    (hend2 : ∃ u₂ ∈ R, Ends M e₂ u₂ x₂)
    (hcut : cut M R = {e₁, e₂}) : MGraph where
  V := {v : M.V // v ∉ R}
  E := Option {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R}
  src := fun e => match e with
    | none => ⟨x₁, hx1⟩
    | some d => ⟨M.src d.1, d.2.1⟩
  tgt := fun e => match e with
    | none => ⟨x₂, hx2⟩
    | some d => ⟨M.tgt d.1, d.2.2⟩
  loopless := fun e h => match e with
    | none => hx12 (congrArg Subtype.val h)
    | some d => M.loopless d.1 (congrArg Subtype.val h)
  cubic := fun ⟨v, hv⟩ => by
    have he1_out : ∀ w, w ∉ R → (Inc M w e₁ ↔ w = x₁) := by
      intro w hw; obtain ⟨u₁, hu₁, h1⟩ := hend1
      exact ⟨fun hi => (h1.other_eq hi).resolve_left (fun h => hw (h ▸ hu₁)), fun h => h ▸ h1.inc_right⟩
    have he2_out : ∀ w, w ∉ R → (Inc M w e₂ ↔ w = x₂) := by
      intro w hw; obtain ⟨u₂, hu₂, h2⟩ := hend2
      exact ⟨fun hi => (h2.other_eq hi).resolve_left (fun h => hw (h ▸ hu₂)), fun h => h ▸ h2.inc_right⟩
    have he1_notE0 : ¬ (M.src e₁ ∉ R ∧ M.tgt e₁ ∉ R) := by
      obtain ⟨u₁, hu₁, h1⟩ := hend1; rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
    have he2_notE0 : ¬ (M.src e₂ ∉ R ∧ M.tgt e₂ ∉ R) := by
      obtain ⟨u₂, hu₂, h2⟩ := hend2; rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
    let f : Option {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R} → M.E
      | none => if v = x₁ then e₁ else e₂
      | some d => d.1
    have hbij : (Finset.univ.filter fun e : Option {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R} =>
          (match e with | none => (⟨x₁, hx1⟩ : {w : M.V // w ∉ R}) | some d => ⟨M.src d.1, d.2.1⟩) = ⟨v, hv⟩ ∨
          (match e with | none => (⟨x₂, hx2⟩ : {w : M.V // w ∉ R}) | some d => ⟨M.tgt d.1, d.2.2⟩) = ⟨v, hv⟩).card =
        (Finset.univ.filter fun e : M.E => M.src e = v ∨ M.tgt e = v).card := by
      refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
      · rintro (_ | d) he
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq] at he ⊢
          rcases he with h | h
          · simp only [f, h.symm, ↓reduceIte]; exact (he1_out x₁ hx1).mpr rfl
          · have hne : v ≠ x₁ := fun h' => hx12 (h'.symm.trans h.symm)
            simp only [f, hne, ↓reduceIte]; exact (he2_out v hv).mpr h.symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq] at he ⊢
          exact he
      · rintro (_ | a) _ (_ | b) _ hab
        · rfl
        · simp only [f] at hab; split_ifs at hab
          · exact absurd (hab ▸ b.2) he1_notE0
          · exact absurd (hab ▸ b.2) he2_notE0
        · simp only [f] at hab; split_ifs at hab
          · exact absurd (hab.symm ▸ a.2) he1_notE0
          · exact absurd (hab.symm ▸ a.2) he2_notE0
        · exact congrArg some (Subtype.ext hab)
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        by_cases hboth : M.src e ∉ R ∧ M.tgt e ∉ R
        · refine ⟨some ⟨e, hboth⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq]
          exact he
        · have hecut : e ∈ cut M R := by
            rw [mem_cut]
            rcases he with h | h
            · exact Or.inr ⟨by by_contra ht; exact hboth ⟨h.symm ▸ hv, ht⟩, h.symm ▸ hv⟩
            · exact Or.inl ⟨by by_contra hs; exact hboth ⟨hs, h.symm ▸ hv⟩, h.symm ▸ hv⟩
          rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hecut
          rcases hecut with rfl | rfl
          · have hvx : v = x₁ := (he1_out v hv).mp he
            refine ⟨none, ?_, by simp [f, hvx]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq, hvx, true_or]
          · have hvx : v = x₂ := (he2_out v hv).mp he
            refine ⟨none, ?_, by simp [f, hvx, hx12.symm]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq, hvx, or_true]
    rw [hbij, M.cubic v]
  no1cut := fun S' => by
    let V' := {v : M.V // v ∉ R}
    let S0 : Finset M.V := S'.image Subtype.val
    have hiff : ∀ (x : V'), x.1 ∈ S0 ↔ x ∈ S' := fun x => by
      simp only [S0, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    have hsub : ∀ v ∈ S0, v ∉ R := by
      intro v hv; obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hv; exact hw
    have he1_notE0 : ¬ (M.src e₁ ∉ R ∧ M.tgt e₁ ∉ R) := by
      obtain ⟨u₁, hu₁, h1⟩ := hend1; rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
    have he2_notE0 : ¬ (M.src e₂ ∉ R ∧ M.tgt e₂ ∉ R) := by
      obtain ⟨u₂, hu₂, h2⟩ := hend2; rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
    let S : Finset M.V := if (⟨x₁, hx1⟩ : V') ∈ S' ∧ (⟨x₂, hx2⟩ : V') ∈ S' then S0 ∪ R else S0
    have hS_out : ∀ (x : V'), x.1 ∈ S ↔ x ∈ S' := fun x => by
      dsimp only [S]; split_ifs
      · simp [Finset.mem_union, hiff x, x.2]
      · exact hiff x
    have hS_in : ∀ u ∈ R, u ∈ S ↔ ((⟨x₁, hx1⟩ : V') ∈ S' ∧ (⟨x₂, hx2⟩ : V') ∈ S') := by
      intro u hu; dsimp only [S]; split_ifs with h
      · simp [Finset.mem_union, hu, h]
      · simp only [h, iff_false]; intro huS0; exact hsub u huS0 hu
    let f : Option {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R} → M.E
      | none => if (⟨x₁, hx1⟩ : V') ∈ S' then e₁ else e₂
      | some d => d.1
    have hcard_eq : (Finset.univ.filter fun e : Option {e : M.E // M.src e ∉ R ∧ M.tgt e ∉ R} =>
          ((match e with | none => (⟨x₁, hx1⟩ : V') | some d => ⟨M.src d.1, d.2.1⟩) ∈ S' ∧
           (match e with | none => (⟨x₂, hx2⟩ : V') | some d => ⟨M.tgt d.1, d.2.2⟩) ∉ S') ∨
          ((match e with | none => (⟨x₂, hx2⟩ : V') | some d => ⟨M.tgt d.1, d.2.2⟩) ∈ S' ∧
           (match e with | none => (⟨x₁, hx1⟩ : V') | some d => ⟨M.src d.1, d.2.1⟩) ∉ S')).card =
        (cut M S).card := by
      refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
      · rintro (_ | d) he
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [mem_cut]
          rcases he with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · simp only [f, h1, ↓reduceIte]
            obtain ⟨u₁, hu₁, hend⟩ := hend1
            have hu1S : u₁ ∉ S := fun hu => h2 ((hS_in u₁ hu₁).mp hu).2
            have hx1S : x₁ ∈ S := (hS_out ⟨x₁, hx1⟩).mpr h1
            rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · exact Or.inr ⟨ht ▸ hx1S, hs ▸ hu1S⟩
            · exact Or.inl ⟨hs ▸ hx1S, ht ▸ hu1S⟩
          · simp only [f, h1, ↓reduceIte]
            obtain ⟨u₂, hu₂, hend⟩ := hend2
            have hu2S : u₂ ∉ S := fun hu => h1 ((hS_in u₂ hu₂).mp hu).1
            have hx2S : x₂ ∈ S := (hS_out ⟨x₂, hx2⟩).mpr h2
            rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · exact Or.inr ⟨ht ▸ hx2S, hs ▸ hu2S⟩
            · exact Or.inl ⟨hs ▸ hx2S, ht ▸ hu2S⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [mem_cut, hS_out ⟨M.src d.1, d.2.1⟩, hS_out ⟨M.tgt d.1, d.2.2⟩]
          exact he
      · rintro (_ | a) _ (_ | b) _ hab
        · rfl
        · simp only [f] at hab; split_ifs at hab
          · exact absurd (hab ▸ b.2) he1_notE0
          · exact absurd (hab ▸ b.2) he2_notE0
        · simp only [f] at hab; split_ifs at hab
          · exact absurd (hab.symm ▸ a.2) he1_notE0
          · exact absurd (hab.symm ▸ a.2) he2_notE0
        · exact congrArg some (Subtype.ext hab)
      · intro e he
        rw [mem_cut] at he
        by_cases hboth : M.src e ∉ R ∧ M.tgt e ∉ R
        · refine ⟨some ⟨e, hboth⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hS_out ⟨M.src e, hboth.1⟩, ← hS_out ⟨M.tgt e, hboth.2⟩]
          exact he
        · have hecut : e ∈ cut M R := by
            by_contra hnc; rw [mem_cut] at hnc
            have hbi : M.src e ∈ R ∧ M.tgt e ∈ R :=
              ⟨by by_contra hs; exact hboth ⟨hs, fun ht => hnc (Or.inr ⟨ht, hs⟩)⟩,
               by by_contra ht; exact hboth ⟨fun hs => hnc (Or.inl ⟨hs, ht⟩), ht⟩⟩
            have h1 := hS_in (M.src e) hbi.1
            have h2 := hS_in (M.tgt e) hbi.2
            rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
            · exact ht (h2.mpr (h1.mp hs))
            · exact hs (h1.mpr (h2.mp ht))
          rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hecut
          rcases hecut with rfl | rfl
          · obtain ⟨u₁, hu₁, hend⟩ := hend1
            have h12 : (⟨x₁, hx1⟩ : V') ∈ S' ∧ (⟨x₂, hx2⟩ : V') ∉ S' := by
              have huS := hS_in u₁ hu₁
              have hxS := hS_out ⟨x₁, hx1⟩
              have hne : (u₁ ∈ S ∧ x₁ ∉ S) ∨ (x₁ ∈ S ∧ u₁ ∉ S) := by
                rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] at he
                · exact he
                · exact he.elim Or.inr Or.inl
              rcases hne with ⟨hu, hx⟩ | ⟨hx, hu⟩
              · exact absurd (hxS.mpr (huS.mp hu).1) hx
              · exact ⟨hxS.mp hx, fun h2 => hu (huS.mpr ⟨hxS.mp hx, h2⟩)⟩
            refine ⟨none, ?_, by simp [f, h12.1]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl h12
          · obtain ⟨u₂, hu₂, hend⟩ := hend2
            have h12 : (⟨x₂, hx2⟩ : V') ∈ S' ∧ (⟨x₁, hx1⟩ : V') ∉ S' := by
              have huS := hS_in u₂ hu₂
              have hxS := hS_out ⟨x₂, hx2⟩
              have hne : (u₂ ∈ S ∧ x₂ ∉ S) ∨ (x₂ ∈ S ∧ u₂ ∉ S) := by
                rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] at he
                · exact he
                · exact he.elim Or.inr Or.inl
              rcases hne with ⟨hu, hx⟩ | ⟨hx, hu⟩
              · exact absurd (hxS.mpr (huS.mp hu).2) hx
              · exact ⟨hxS.mp hx, fun h1 => hu (huS.mpr ⟨h1, hxS.mp hx⟩)⟩
            refine ⟨none, ?_, by simp [f, h12.2]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr h12
    rw [hcard_eq]
    exact no1cut_cut M S

/-- In any 2-cut block `R` with `cut M R = {e₁, e₂}`, the two external endpoints are distinct. -/
lemma external_ne_of_two_cut (M : MGraph) (R : Finset M.V)
    (e₁ e₂ : M.E) (he12 : e₁ ≠ e₂) (x₁ x₂ : M.V) (hx1 : x₁ ∉ R) (hx2 : x₂ ∉ R)
    (hend1 : ∃ u₁ ∈ R, Ends M e₁ u₁ x₁)
    (hend2 : ∃ u₂ ∈ R, Ends M e₂ u₂ x₂)
    (hcut : cut M R = {e₁, e₂}) : x₁ ≠ x₂ := by
  intro hEq
  subst hEq
  obtain ⟨u₁, hu₁, h1⟩ := hend1
  obtain ⟨u₂, hu₂, h2⟩ := hend2
  obtain ⟨e₃, he3_inc, he31, he32, hinc_x⟩ :=
    third_edge_at M x₁ e₁ e₂ he12 h1.inc_right h2.inc_right
  have he3_notcut : e₃ ∉ cut M R := by rw [hcut]; simp [he31, he32]
  have hcut_ins : cut M (insert x₁ R) = {e₃} := by
    ext e
    simp only [mem_cut, Finset.mem_singleton]
    constructor
    · intro h
      by_cases hx : Inc M x₁ e
      · rcases hinc_x e hx with rfl | rfl | rfl
        · rcases h1 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, hu₁] at h
        · rcases h2 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht, hu₂] at h
        · rfl
      · have hecut : e ∈ cut M R := by
          rw [mem_cut]
          simp only [Inc, not_or] at hx
          simp only [Finset.mem_insert, hx.1, hx.2, false_or] at h
          exact h
        rw [hcut, Finset.mem_insert, Finset.mem_singleton] at hecut
        rcases hecut with rfl | rfl
        · exact absurd h1.inc_right hx
        · exact absurd h2.inc_right hx
    · intro he_eq
      subst he_eq
      rw [mem_cut] at he3_notcut
      have hne := M.loopless e
      rcases he3_inc with h3 | h3
      · have htR : M.tgt e ∉ R := by rw [h3] at he3_notcut; tauto
        have htx : M.tgt e ≠ x₁ := by rw [← h3]; exact hne.symm
        left; exact ⟨by simp [h3], by simp [htx, htR]⟩
      · have hsR : M.src e ∉ R := by rw [h3] at he3_notcut; tauto
        have hsx : M.src e ≠ x₁ := by rw [← h3]; exact hne
        right; exact ⟨by simp [h3], by simp [hsx, hsR]⟩
  exact no1cut_cut M (insert x₁ R) (by rw [hcut_ins, Finset.card_singleton])

/-- Case 1: digon (two parallel edges between `u` and `v`). -/
lemma color_of_digon (M : MGraph) (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V →
    ∃ c', Is3Color M' c')
    (e₁ e₂ : M.E) (he12 : e₁ ≠ e₂) (u v : M.V) (h1 : Ends M e₁ u v) (h2 : Ends M e₂ u v) :
    ∃ c, Is3Color M c := by
  have huv : u ≠ v := h1.ne
  obtain ⟨eu, heu_inc, heu1, heu2, hu_all⟩ :=
    third_edge_at M u e₁ e₂ he12 h1.inc_left h2.inc_left
  let R : Finset M.V := {u, v}
  have hR_card : R.card = 2 := Finset.card_pair huv
  by_cases h3v : Inc M v eu
  · -- Subcase 1a: `{u, v}` is an isolated K_2^(3) component with edges `{e₁, e₂, eu}`.
    have hve : ∀ e, Inc M v e → e = e₁ ∨ e = e₂ ∨ e = eu := by
      have hsub : ({e₁, e₂, eu} : Finset M.E) ⊆ Finset.univ.filter (fun e => M.src e = v ∨ M.tgt e = v) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl; exact h1.inc_right; exact h2.inc_right; exact h3v
      have hcard3 : ({e₁, e₂, eu} : Finset M.E).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [he12, heu1.symm]),
          Finset.card_insert_of_notMem (by simp [heu2.symm]), Finset.card_singleton]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [M.cubic v, hcard3])
      intro x hx
      have : x ∈ ({e₁, e₂, eu} : Finset M.E) := by rw [heq]; simpa [Inc] using hx
      simpa using this
    have hcut0 : cut M R = ∅ := by
      ext e
      simp only [mem_cut, Finset.notMem_empty, iff_false, R, Finset.mem_insert, Finset.mem_singleton]
      intro h
      rcases h with ⟨hs | hs, ht⟩ | ⟨ht | ht, hs⟩
      · rcases hu_all e (Or.inl hs) with rfl | rfl | rfl
        · rcases h1 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [h'] at ht
        · rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [h'] at ht
        · rcases h3v with h' | h'
          · exact huv (hs.symm.trans h')
          · exact ht (Or.inr h')
      · rcases hve e (Or.inl hs) with rfl | rfl | rfl
        · rcases h1 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [h'] at ht
        · rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [h'] at ht
        · rcases heu_inc with h' | h'
          · exact huv (h'.symm.trans hs)
          · exact ht (Or.inl h')
      · rcases hu_all e (Or.inr ht) with rfl | rfl | rfl
        · rcases h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [h'] at hs
        · rcases h2 with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [h'] at hs
        · rcases h3v with h' | h'
          · exact hs (Or.inr h')
          · exact huv (ht.symm.trans h')
      · rcases hve e (Or.inr ht) with rfl | rfl | rfl
        · rcases h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [h'] at hs
        · rcases h2 with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [h'] at hs
        · rcases heu_inc with h' | h'
          · exact hs (Or.inl h')
          · exact huv (h'.symm.trans ht)
    let M' := deleteComp M R hcut0
    have hlt : Fintype.card M'.V < Fintype.card M.V := by
      change Fintype.card {w : M.V // w ∉ R} < Fintype.card M.V
      rw [card_compl_subtype R, hR_card]
      have hpos : 2 ≤ Fintype.card M.V := hR_card ▸ Finset.card_le_univ R
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ R ∧ M.tgt e ∉ R then c' ⟨e, h⟩
      else if e = e₁ then 0 else if e = e₂ then 1 else 2
    have hnot_e1 : ¬ (M.src e₁ ∉ R ∧ M.tgt e₁ ∉ R) := by
      rcases h1.inc_left with h | h <;> rw [h] <;> simp [R]
    have hnot_e2 : ¬ (M.src e₂ ∉ R ∧ M.tgt e₂ ∉ R) := by
      rcases h2.inc_left with h | h <;> rw [h] <;> simp [R]
    have hnot_eu : ¬ (M.src eu ∉ R ∧ M.tgt eu ∉ R) := by
      rcases heu_inc with h | h <;> rw [h] <;> simp [R]
    have hcol_e1 : col e₁ = 0 := by dsimp only [col]; rw [dif_neg hnot_e1, if_pos rfl]
    have hcol_e2 : col e₂ = 1 := by dsimp only [col]; rw [dif_neg hnot_e2, if_neg he12.symm, if_pos rfl]
    have hcol_eu : col eu = 2 := by dsimp only [col]; rw [dif_neg hnot_eu, if_neg heu1, if_neg heu2]
    refine ⟨col, ?_⟩
    intro a b hab ⟨w, hwa, hwb⟩
    by_cases hwR : w ∈ R
    · have ha : a = e₁ ∨ a = e₂ ∨ a = eu := by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl; exact hu_all a hwa; exact hve a hwa
      have hb : b = e₁ ∨ b = e₂ ∨ b = eu := by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl; exact hu_all b hwb; exact hve b hwb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · rw [hcol_e1, hcol_e2]; decide
      · rw [hcol_e1, hcol_eu]; decide
      · rw [hcol_e2, hcol_e1]; decide
      · exact absurd rfl hab
      · rw [hcol_e2, hcol_eu]; decide
      · rw [hcol_eu, hcol_e1]; decide
      · rw [hcol_eu, hcol_e2]; decide
      · exact absurd rfl hab
    · have ha : M.src a ∉ R ∧ M.tgt a ∉ R := by
        have hnc : a ∉ cut M R := by rw [hcut0]; simp
        rw [mem_cut] at hnc
        rcases hwa with h | h
        · exact ⟨h.symm ▸ hwR, fun ht => hnc (Or.inr ⟨ht, h.symm ▸ hwR⟩)⟩
        · exact ⟨fun hs => hnc (Or.inl ⟨hs, h.symm ▸ hwR⟩), h.symm ▸ hwR⟩
      have hb : M.src b ∉ R ∧ M.tgt b ∉ R := by
        have hnc : b ∉ cut M R := by rw [hcut0]; simp
        rw [mem_cut] at hnc
        rcases hwb with h | h
        · exact ⟨h.symm ▸ hwR, fun ht => hnc (Or.inr ⟨ht, h.symm ▸ hwR⟩)⟩
        · exact ⟨fun hs => hnc (Or.inl ⟨hs, h.symm ▸ hwR⟩), h.symm ▸ hwR⟩
      simp only [col, dif_pos ha, dif_pos hb]
      refine hc' ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h)) ⟨⟨w, hwR⟩, ?_, ?_⟩
      · rcases hwa with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rcases hwb with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
  · -- Subcase 1b: `eu` leaves `R` to `x ∉ R`, and `v` has a distinct 3rd edge `ev` leaving `R` to `y ∉ R`.
    obtain ⟨ev, hev_inc, hev1, hev2, hv_all⟩ :=
      third_edge_at M v e₁ e₂ he12 h1.inc_right h2.inc_right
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
      ext e
      simp only [mem_cut, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have hincR : Inc M u e ∨ Inc M v e := by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with ⟨h' | h', _⟩ | ⟨h' | h', _⟩
          · exact Or.inl (Or.inl h')
          · exact Or.inr (Or.inl h')
          · exact Or.inl (Or.inr h')
          · exact Or.inr (Or.inr h')
        rcases hincR with hu | hv
        · rcases hu_all e hu with rfl | rfl | rfl
          · rcases h1 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [R, hs, ht] at h
          · rcases h2 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [R, hs, ht] at h
          · exact Or.inl rfl
        · rcases hv_all e hv with rfl | rfl | rfl
          · rcases h1 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [R, hs, ht] at h
          · rcases h2 with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [R, hs, ht] at h
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · rcases heu_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · left; exact ⟨by simp [R, hs], by rw [ht]; exact hxR⟩
          · right; exact ⟨by simp [R, ht], by rw [hs]; exact hxR⟩
        · rcases hev_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · left; exact ⟨by simp [R, hs], by rw [ht]; exact hyR⟩
          · right; exact ⟨by simp [R, ht], by rw [hs]; exact hyR⟩
    have hxy : x ≠ y := external_ne_of_two_cut M R eu ev heuv x y hxR hyR
      ⟨u, by simp [R], heu_ends⟩ ⟨v, by simp [R], hev_ends⟩ hcutR
    let M' := replace2Cut M R eu ev x y hxR hyR hxy
      ⟨u, by simp [R], heu_ends⟩ ⟨v, by simp [R], hev_ends⟩ hcutR
    have hlt : Fintype.card M'.V < Fintype.card M.V := by
      change Fintype.card {w : M.V // w ∉ R} < Fintype.card M.V
      rw [card_compl_subtype R, hR_card]
      have hpos : 2 ≤ Fintype.card M.V := hR_card ▸ Finset.card_le_univ R
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let k0 : Fin 3 := c' none
    have hk := fin3_other_two k0
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ R ∧ M.tgt e ∉ R then c' (some ⟨e, h⟩)
      else if e = e₁ then k0 + 1
      else if e = e₂ then k0 + 2
      else k0
    have hnot_e1' : ¬ (M.src e₁ ∉ R ∧ M.tgt e₁ ∉ R) := by
      rcases h1.inc_left with h | h <;> rw [h] <;> simp [R]
    have hnot_e2' : ¬ (M.src e₂ ∉ R ∧ M.tgt e₂ ∉ R) := by
      rcases h2.inc_left with h | h <;> rw [h] <;> simp [R]
    have hnot_eu : ¬ (M.src eu ∉ R ∧ M.tgt eu ∉ R) := by
      rcases heu_ends with ⟨hs, _⟩ | ⟨_, ht⟩
      · simp [R, hs]
      · simp [R, ht]
    have hnot_ev : ¬ (M.src ev ∉ R ∧ M.tgt ev ∉ R) := by
      rcases hev_ends with ⟨hs, _⟩ | ⟨_, ht⟩
      · simp [R, hs]
      · simp [R, ht]
    have hcol_e1' : col e₁ = k0 + 1 := by dsimp only [col]; rw [dif_neg hnot_e1', if_pos rfl]
    have hcol_e2' : col e₂ = k0 + 2 := by dsimp only [col]; rw [dif_neg hnot_e2', if_neg he12.symm, if_pos rfl]
    have hcol_eu' : col eu = k0 := by dsimp only [col]; rw [dif_neg hnot_eu, if_neg heu1, if_neg heu2]
    have hcol_ev' : col ev = k0 := by dsimp only [col]; rw [dif_neg hnot_ev, if_neg hev1, if_neg hev2]
    refine ⟨col, ?_⟩
    intro a b hab ⟨w, hwa, hwb⟩
    by_cases hwR : w ∈ R
    · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · rcases hu_all a hwa with rfl | rfl | rfl <;> rcases hu_all b hwb with rfl | rfl | rfl
        · exact absurd rfl hab
        · rw [hcol_e1', hcol_e2']; exact hk.2.2
        · rw [hcol_e1', hcol_eu']; exact hk.1
        · rw [hcol_e2', hcol_e1']; exact hk.2.2.symm
        · exact absurd rfl hab
        · rw [hcol_e2', hcol_eu']; exact hk.2.1
        · rw [hcol_eu', hcol_e1']; exact hk.1.symm
        · rw [hcol_eu', hcol_e2']; exact hk.2.1.symm
        · exact absurd rfl hab
      · rcases hv_all a hwa with rfl | rfl | rfl <;> rcases hv_all b hwb with rfl | rfl | rfl
        · exact absurd rfl hab
        · rw [hcol_e1', hcol_e2']; exact hk.2.2
        · rw [hcol_e1', hcol_ev']; exact hk.1
        · rw [hcol_e2', hcol_e1']; exact hk.2.2.symm
        · exact absurd rfl hab
        · rw [hcol_e2', hcol_ev']; exact hk.2.1
        · rw [hcol_ev', hcol_e1']; exact hk.1.symm
        · rw [hcol_ev', hcol_e2']; exact hk.2.1.symm
        · exact absurd rfl hab
    · have hclass : ∀ e, Inc M w e → (M.src e ∉ R ∧ M.tgt e ∉ R) ∨ (e = eu ∧ w = x) ∨ (e = ev ∧ w = y) := by
        intro e he
        by_cases h : M.src e ∉ R ∧ M.tgt e ∉ R
        · exact Or.inl h
        · have hce : e ∈ cut M R := by
            rw [mem_cut]
            rcases he with h' | h'
            · exact Or.inr ⟨by by_contra ht; exact h ⟨h'.symm ▸ hwR, ht⟩, h'.symm ▸ hwR⟩
            · exact Or.inl ⟨by by_contra hs; exact h ⟨hs, h'.symm ▸ hwR⟩, h'.symm ▸ hwR⟩
          rw [hcutR, Finset.mem_insert, Finset.mem_singleton] at hce
          rcases hce with rfl | rfl
          · right; left; exact ⟨rfl, (heu_ends.other_eq he).resolve_left (fun h' => hwR (by simp [R, h']))⟩
          · right; right; exact ⟨rfl, (hev_ends.other_eq he).resolve_left (fun h' => hwR (by simp [R, h']))⟩
      rcases hclass a hwa with ha | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hclass b hwb with hb | ⟨rfl, hwx⟩ | ⟨rfl, hwy⟩
      · simp only [col, dif_pos ha, dif_pos hb]
        refine hc' (some ⟨a, ha⟩) (some ⟨b, hb⟩)
          (fun h => hab (congrArg Subtype.val (Option.some.inj h))) ⟨⟨w, hwR⟩, ?_, ?_⟩
        · rcases hwa with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
        · rcases hwb with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rw [show col a = c' (some ⟨a, ha⟩) by simp [col, dif_pos ha], hcol_eu']
        refine hc' (some ⟨a, ha⟩) none (Option.some_ne_none _) ⟨⟨w, hwR⟩, ?_, Or.inl (Subtype.ext hwx.symm)⟩
        · rcases hwa with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rw [show col a = c' (some ⟨a, ha⟩) by simp [col, dif_pos ha], hcol_ev']
        refine hc' (some ⟨a, ha⟩) none (Option.some_ne_none _) ⟨⟨w, hwR⟩, ?_, Or.inr (Subtype.ext hwy.symm)⟩
        · rcases hwa with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · rw [hcol_eu', show col b = c' (some ⟨b, hb⟩) by simp [col, dif_pos hb]]
        refine hc' none (some ⟨b, hb⟩) (Option.some_ne_none _).symm ⟨⟨x, hxR⟩, Or.inl rfl, ?_⟩
        · rcases hwb with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · exact absurd rfl hab
      · exact absurd hwy hxy
      · rw [hcol_ev', show col b = c' (some ⟨b, hb⟩) by simp [col, dif_pos hb]]
        refine hc' none (some ⟨b, hb⟩) (Option.some_ne_none _).symm ⟨⟨y, hyR⟩, Or.inr rfl, ?_⟩
        · rcases hwb with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · exact absurd hwx.symm hxy
      · exact absurd rfl hab

-- Case 2: triangle in a simple cubic graph. Contract `{a, b, c}` to one vertex.
set_option maxHeartbeats 1600000 in
lemma color_of_triangle (M : MGraph) (hsimple : IsSimple M)
    (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V → ∃ c', Is3Color M' c')
    (a b c : M.V) (hab : MAdj M a b) (hbc : MAdj M b c) (hca : MAdj M c a) :
    ∃ col, Is3Color M col := by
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
  have hthird : ∀ (x y z : M.V) (exy exz : M.E),
      x ≠ y → x ≠ z → y ≠ z → Ends M exy x y → Ends M exz x z →
      ∃ ex : M.E, Inc M x ex ∧ ex ≠ exy ∧ ex ≠ exz ∧
        (∀ e, Inc M x e → e = exy ∨ e = exz ∨ e = ex) ∧
        (∀ w, Ends M ex x w → w ≠ x ∧ w ≠ y ∧ w ≠ z) := by
    intro x y z exy exz hxy hxz hyz h1 h2
    have h12 : exy ≠ exz := fun h => by
      subst h; rcases h1.other_eq h2.inc_right with rfl | rfl; exact hxz rfl; exact hyz rfl
    obtain ⟨ex, hex_inc, hex1, hex2, hall⟩ := third_edge_at M x exy exz h12 h1.inc_left h2.inc_left
    refine ⟨ex, hex_inc, hex1, hex2, hall, fun w hw => ⟨hw.ne.symm, ?_, ?_⟩⟩
    · intro hwy; exact hex1 (simple_eq_of_ends hsimple (hwy ▸ hw) h1)
    · intro hwz; exact hex2 (simple_eq_of_ends hsimple (hwz ▸ hw) h2)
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
    rcases heab with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [T, hs, ht]
  have hebc_in : M.src ebc ∈ T ∧ M.tgt ebc ∈ T := by
    rcases hebc with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [T, hs, ht]
  have heca_in : M.src eca ∈ T ∧ M.tgt eca ∈ T := by
    rcases heca with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [T, hs, ht]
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
  let V' := Option {v : M.V // v ∉ T}
  let E' := {e : M.E // ¬ (M.src e ∈ T ∧ M.tgt e ∈ T)}
  let proj : M.V → V' := fun v => if h : v ∈ T then none else some ⟨v, h⟩
  have hproj_none : ∀ v, proj v = none ↔ v ∈ T := fun v => by
    dsimp only [proj]; split_ifs with h <;> simp [h]
  have hproj_some : ∀ v w (hw : w ∉ T), proj v = some ⟨w, hw⟩ ↔ v = w := fun v w hw => by
    dsimp only [proj]
    by_cases h : v ∈ T
    · rw [dif_pos h]; constructor
      · intro h0; cases h0
      · rintro rfl; exact absurd h hw
    · rw [dif_neg h]; constructor
      · intro h0; exact congrArg Subtype.val (Option.some.inj h0)
      · rintro rfl; rfl
  let M' : MGraph :=
    { V := V'
      E := E'
      src := fun e => proj (M.src e.1)
      tgt := fun e => proj (M.tgt e.1)
      loopless := fun e h => by
        dsimp only [proj] at h
        by_cases h1 : M.src e.1 ∈ T <;> by_cases h2 : M.tgt e.1 ∈ T
        · exact e.2 ⟨h1, h2⟩
        · rw [dif_pos h1, dif_neg h2] at h; exact Option.some_ne_none _ h.symm
        · rw [dif_neg h1, dif_pos h2] at h; exact Option.some_ne_none _ h
        · rw [dif_neg h1, dif_neg h2] at h; exact M.loopless e.1 (congrArg Subtype.val (Option.some.inj h))
      cubic := fun v' => by
        cases v' with
        | none =>
          have hfilt : (Finset.univ.filter fun e : E' => proj (M.src e.1) = none ∨ proj (M.tgt e.1) = none) =
              {⟨ea, hea_not⟩, ⟨eb, heb_not⟩, ⟨ec, hec_not⟩} := by
            ext ⟨e, he⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hproj_none,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              have hincT : Inc M a e ∨ Inc M b e ∨ Inc M c e := by
                rcases h with hs | ht
                · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
                  rcases hs with h' | h' | h'
                  · exact Or.inl (Or.inl h')
                  · exact Or.inr (Or.inl (Or.inl h'))
                  · exact Or.inr (Or.inr (Or.inl h'))
                · simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with h' | h' | h'
                  · exact Or.inl (Or.inr h')
                  · exact Or.inr (Or.inl (Or.inr h'))
                  · exact Or.inr (Or.inr (Or.inr h'))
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
            · rintro (h | h | h)
              · have h' : e = ea := congrArg Subtype.val h; rw [h']; rcases hea_cut with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1
              · have h' : e = eb := congrArg Subtype.val h; rw [h']; rcases heb_cut with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1
              · have h' : e = ec := congrArg Subtype.val h; rw [h']; rcases hec_cut with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1
          rw [hfilt,
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => heab_ea (congrArg Subtype.val h), fun h => heac_ea (congrArg Subtype.val h)⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_singleton]
              exact fun h => hebc_eb (congrArg Subtype.val h)),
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
                rcases he with h | h
                · exact fun ⟨hs, _⟩ => w.2 (h ▸ hs)
                · exact fun ⟨_, ht⟩ => w.2 (h ▸ ht)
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
              tauto
            refine ⟨⟨e, hne⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [S] using he
        rw [hbij]
        exact no1cut_cut M S }
  have hlt : Fintype.card M'.V < Fintype.card M.V := by
    change Fintype.card (Option {v : M.V // v ∉ T}) < Fintype.card M.V
    rw [Fintype.card_option, card_compl_subtype T, hT_card]
    have hge : 3 ≤ Fintype.card M.V := hT_card ▸ Finset.card_le_univ T
    omega
  obtain ⟨c', hc'⟩ := ih M' hlt
  have hinc_none : ∀ (e : E'), (M.src e.1 ∈ T ∨ M.tgt e.1 ∈ T) → Inc M' none e := fun e h => by
    rcases h with hs | ht
    · exact Or.inl ((hproj_none _).mpr hs)
    · exact Or.inr ((hproj_none _).mpr ht)
  have hne_ab : c' ⟨ea, hea_not⟩ ≠ c' ⟨eb, heb_not⟩ :=
    hc' ⟨ea, hea_not⟩ ⟨eb, heb_not⟩ (fun h => heab_ea (congrArg Subtype.val h))
      ⟨none, hinc_none ⟨ea, hea_not⟩ (hea_cut.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)),
             hinc_none ⟨eb, heb_not⟩ (heb_cut.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))⟩
  have hne_ac : c' ⟨ea, hea_not⟩ ≠ c' ⟨ec, hec_not⟩ :=
    hc' ⟨ea, hea_not⟩ ⟨ec, hec_not⟩ (fun h => heac_ea (congrArg Subtype.val h))
      ⟨none, hinc_none ⟨ea, hea_not⟩ (hea_cut.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)),
             hinc_none ⟨ec, hec_not⟩ (hec_cut.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))⟩
  have hne_bc : c' ⟨eb, heb_not⟩ ≠ c' ⟨ec, hec_not⟩ :=
    hc' ⟨eb, heb_not⟩ ⟨ec, hec_not⟩ (fun h => hebc_eb (congrArg Subtype.val h))
      ⟨none, hinc_none ⟨eb, heb_not⟩ (heb_cut.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)),
             hinc_none ⟨ec, hec_not⟩ (hec_cut.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))⟩
  let col : M.E → Fin 3 := fun e =>
    if h : ¬ (M.src e ∈ T ∧ M.tgt e ∈ T) then c' ⟨e, h⟩
    else if e = ebc then c' ⟨ea, hea_not⟩
    else if e = eca then c' ⟨eb, heb_not⟩
    else c' ⟨ec, hec_not⟩
  have hcol_out : ∀ (e : M.E) (h : ¬ (M.src e ∈ T ∧ M.tgt e ∈ T)), col e = c' ⟨e, h⟩ := fun _ h => dif_pos h
  have hcol_ea : col ea = c' ⟨ea, hea_not⟩ := hcol_out ea hea_not
  have hcol_eb : col eb = c' ⟨eb, heb_not⟩ := dif_pos heb_not
  have hcol_ec : col ec = c' ⟨ec, hec_not⟩ := dif_pos hec_not
  have hcol_ebc : col ebc = c' ⟨ea, hea_not⟩ := by
    dsimp only [col]; rw [dif_neg (not_not.mpr hebc_in), if_pos rfl]
  have hcol_eca : col eca = c' ⟨eb, heb_not⟩ := by
    dsimp only [col]; rw [dif_neg (not_not.mpr heca_in), if_neg he23.symm, if_pos rfl]
  have hcol_eab : col eab = c' ⟨ec, hec_not⟩ := by
    dsimp only [col]; rw [dif_neg (not_not.mpr heab_in), if_neg he12, if_neg he13]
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
  · have h1 : ¬ (M.src e₁ ∈ T ∧ M.tgt e₁ ∈ T) := by
      rcases hw1 with h | h
      · exact fun ⟨hs, _⟩ => hwT (h ▸ hs)
      · exact fun ⟨_, ht⟩ => hwT (h ▸ ht)
    have h2 : ¬ (M.src e₂ ∈ T ∧ M.tgt e₂ ∈ T) := by
      rcases hw2 with h | h
      · exact fun ⟨hs, _⟩ => hwT (h ▸ hs)
      · exact fun ⟨_, ht⟩ => hwT (h ▸ ht)
    rw [hcol_out e₁ h1, hcol_out e₂ h2]
    refine hc' ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h))
      ⟨some ⟨w, hwT⟩, ?_, ?_⟩
    · rcases hw1 with h | h
      · exact Or.inl ((hproj_some _ w hwT).mpr h)
      · exact Or.inr ((hproj_some _ w hwT).mpr h)
    · rcases hw2 with h | h
      · exact Or.inl ((hproj_some _ w hwT).mpr h)
      · exact Or.inr ((hproj_some _ w hwT).mpr h)

-- Helper: in a simple triangle-free cubic graph with a 4-cycle `(a,b,c,d)` and outer edges
-- `ea, eb, ec, ed` to `a', b', c', d' ∉ C`, if deleting `C` and adding two edges `(a', b')` and `(c', d')`
-- leaves no 1-cut, then a 3-edge-coloring of the reduced graph lifts to `M`.
set_option maxHeartbeats 800000 in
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
      (Finset.univ.filter fun e : {e : M.E // M.src e ∉ ({a, b, c, d} : Finset M.V) ∧ M.tgt e ∉ ({a, b, c, d} : Finset M.V)} ⊕ Fin 2 =>
        (Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then (⟨a', ha'⟩ : {v : M.V // v ∉ ({a, b, c, d} : Finset M.V)}) else ⟨c', hc'⟩) e ∈ S' ∧
         Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then (⟨b', hb'⟩ : {v : M.V // v ∉ ({a, b, c, d} : Finset M.V)}) else ⟨d', hd'⟩) e ∉ S') ∨
        (Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then (⟨b', hb'⟩ : {v : M.V // v ∉ ({a, b, c, d} : Finset M.V)}) else ⟨d', hd'⟩) e ∈ S' ∧
         Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then (⟨a', ha'⟩ : {v : M.V // v ∉ ({a, b, c, d} : Finset M.V)}) else ⟨c', hc'⟩) e ∉ S')).card ≠ 1) :
    ∃ col, Is3Color M col := by
  let C : Finset M.V := {a, b, c, d}
  have hC_card : C.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hnot_in : ∀ (x y : M.V) (e : M.E), x ∈ C → y ∉ C → Ends M e x y →
      ¬ (M.src e ∉ C ∧ M.tgt e ∉ C) := by
    intro x y e hx _ he
    rcases he with ⟨hs, _⟩ | ⟨_, ht⟩
    · rw [hs]; tauto
    · rw [ht]; tauto
  have hcyc_not : ∀ (x y : M.V) (e : M.E), x ∈ C → Ends M e x y → ¬ (M.src e ∉ C ∧ M.tgt e ∉ C) := by
    intro x y e hx he
    rcases he with ⟨hs, _⟩ | ⟨_, ht⟩
    · rw [hs]; tauto
    · rw [ht]; tauto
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
    rcases h1.other_eq h2.inc_left with rfl | rfl; exact h12 rfl; exact hy1 hx2
  have hea_eb : ea ≠ eb := hspoke_ne_spoke ea eb a a' b b' haC ha' hbC hb' hab hea heb
  have hea_ec : ea ≠ ec := hspoke_ne_spoke ea ec a a' c c' haC ha' hcC hc' hac hea hec
  have hea_ed : ea ≠ ed := hspoke_ne_spoke ea ed a a' d d' haC ha' hdC hd' had hea hed
  have heb_ec : eb ≠ ec := hspoke_ne_spoke eb ec b b' c c' hbC hb' hcC hc' hbc heb hec
  have heb_ed : eb ≠ ed := hspoke_ne_spoke eb ed b b' d d' hbC hb' hdC hd' hbd heb hed
  have hec_ed : ec ≠ ed := hspoke_ne_spoke ec ed c c' d d' hcC hc' hdC hd' hcd hec hed
  have hcutC : cut M C = {ea, eb, ec, ed} := by
    ext e; simp only [mem_cut, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hincC : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ⟨h' | h' | h' | h', _⟩ | ⟨h' | h' | h' | h', _⟩ <;> simp [Inc, h']
      rcases hincC with ha | hb | hc | hd
      · rcases ha_all e ha with rfl | rfl | rfl
        · rcases heab with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [haC, hbC, hs, ht] at h
        · rcases heda with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hdC, haC, hs, ht] at h
        · exact Or.inl rfl
      · rcases hb_all e hb with rfl | rfl | rfl
        · rcases heab with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [haC, hbC, hs, ht] at h
        · rcases hebc with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hbC, hcC, hs, ht] at h
        · exact Or.inr (Or.inl rfl)
      · rcases hc_all e hc with rfl | rfl | rfl
        · rcases hebc with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hbC, hcC, hs, ht] at h
        · rcases hecd with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hcC, hdC, hs, ht] at h
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hd_all e hd with rfl | rfl | rfl
        · rcases hecd with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hcC, hdC, hs, ht] at h
        · rcases heda with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hdC, haC, hs, ht] at h
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · rcases hea with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ haC, ht ▸ ha'⟩; exact Or.inr ⟨ht ▸ haC, hs ▸ ha'⟩
      · rcases heb with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ hbC, ht ▸ hb'⟩; exact Or.inr ⟨ht ▸ hbC, hs ▸ hb'⟩
      · rcases hec with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ hcC, ht ▸ hc'⟩; exact Or.inr ⟨ht ▸ hcC, hs ▸ hc'⟩
      · rcases hed with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ hdC, ht ▸ hd'⟩; exact Or.inr ⟨ht ▸ hdC, hs ▸ hd'⟩
  let V' := {v : M.V // v ∉ C}
  let E0 := {e : M.E // M.src e ∉ C ∧ M.tgt e ∉ C}
  let E' := E0 ⊕ Fin 2
  let src' : E' → V' := Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then ⟨a', ha'⟩ else ⟨c', hc'⟩)
  let tgt' : E' → V' := Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then ⟨b', hb'⟩ else ⟨d', hd'⟩)
  have hsp_out : ∀ (e : M.E) (x y w : M.V), x ∈ C → w ∉ C → Ends M e x y → (Inc M w e ↔ w = y) := by
    intro e x y w hx hw he; constructor
    · intro h; exact (he.other_eq h).resolve_left (fun h' => hw (h' ▸ hx))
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
        let f : E' → M.E
          | Sum.inl e => e.1
          | Sum.inr i => if i = 0 then (if v = a' then ea else eb) else (if v = c' then ec else ed)
        have hbij : (Finset.univ.filter fun e : E' => src' e = ⟨v, hv⟩ ∨ tgt' e = ⟨v, hv⟩).card =
            (Finset.univ.filter fun e : M.E => M.src e = v ∨ M.tgt e = v).card := by
          refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            match e with
            | Sum.inl d =>
              simp only [src', tgt', Sum.elim_inl] at he
              exact he.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))
            | Sum.inr 0 =>
              simp only [src', tgt', Sum.elim_inr, ↓reduceIte] at he
              rcases he with h | h
              · have hv' : a' = v := congrArg Subtype.val h
                simp only [f, ↓reduceIte, hv'.symm]; exact hea.inc_right
              · have hv' : b' = v := congrArg Subtype.val h
                have hne : v ≠ a' := fun h' => ha'b' (h'.symm.trans hv'.symm)
                simp only [f, ↓reduceIte, hne]; exact hv' ▸ heb.inc_right
            | Sum.inr 1 =>
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              simp only [src', tgt', Sum.elim_inr, h10, ↓reduceIte] at he
              rcases he with h | h
              · have hv' : c' = v := congrArg Subtype.val h
                simp only [f, h10, ↓reduceIte, hv'.symm]; exact hec.inc_right
              · have hv' : d' = v := congrArg Subtype.val h
                have hne : v ≠ c' := fun h' => hc'd' (h'.symm.trans hv'.symm)
                simp only [f, h10, ↓reduceIte, hne]; exact hv' ▸ hed.inc_right
          · intro x _ y _ hxy
            match x, y with
            | Sum.inl x, Sum.inl y => exact congrArg Sum.inl (Subtype.ext hxy)
            | Sum.inl x, Sum.inr j =>
              simp only [f] at hxy; split_ifs at hxy
              · exact absurd (hxy ▸ x.2) (hnot_in a a' ea haC ha' hea)
              · exact absurd (hxy ▸ x.2) (hnot_in b b' eb hbC hb' heb)
              · exact absurd (hxy ▸ x.2) (hnot_in c c' ec hcC hc' hec)
              · exact absurd (hxy ▸ x.2) (hnot_in d d' ed hdC hd' hed)
            | Sum.inr i, Sum.inl y =>
              simp only [f] at hxy; split_ifs at hxy
              · exact absurd (hxy.symm ▸ y.2) (hnot_in a a' ea haC ha' hea)
              · exact absurd (hxy.symm ▸ y.2) (hnot_in b b' eb hbC hb' heb)
              · exact absurd (hxy.symm ▸ y.2) (hnot_in c c' ec hcC hc' hec)
              · exact absurd (hxy.symm ▸ y.2) (hnot_in d d' ed hdC hd' hed)
            | Sum.inr 0, Sum.inr 0 => rfl
            | Sum.inr 1, Sum.inr 1 => rfl
            | Sum.inr 0, Sum.inr 1 =>
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              simp only [f, ↓reduceIte, h10] at hxy
              split_ifs at hxy
              · exact absurd hxy hea_ec
              · exact absurd hxy hea_ed
              · exact absurd hxy heb_ec
              · exact absurd hxy heb_ed
            | Sum.inr 1, Sum.inr 0 =>
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              simp only [f, ↓reduceIte, h10] at hxy
              split_ifs at hxy
              · exact absurd hxy.symm hea_ec
              · exact absurd hxy.symm heb_ec
              · exact absurd hxy.symm hea_ed
              · exact absurd hxy.symm heb_ed
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            by_cases hboth : M.src e ∉ C ∧ M.tgt e ∉ C
            · refine ⟨Sum.inl ⟨e, hboth⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, src', tgt', Sum.elim_inl]
              exact he.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
            · have hce : e ∈ cut M C := by
                rw [mem_cut]
                rcases he with h | h
                · exact Or.inr ⟨by by_contra ht; exact hboth ⟨h.symm ▸ hv, ht⟩, h.symm ▸ hv⟩
                · exact Or.inl ⟨by by_contra hs; exact hboth ⟨hs, h.symm ▸ hv⟩, h.symm ▸ hv⟩
              rw [hcutC] at hce
              simp only [Finset.mem_insert, Finset.mem_singleton] at hce
              rcases hce with h' | h' | h' | h'
              · rw [h'] at he
                have hve : v = a' := (hsp_out ea a a' v haC hv hea).mp he
                refine ⟨Sum.inr 0, ?_, by simp [f, h', hve]⟩
                simp [src', tgt', hve]
              · rw [h'] at he
                have hve : v = b' := (hsp_out eb b b' v hbC hv heb).mp he
                refine ⟨Sum.inr 0, ?_, by simp [f, h', hve, ha'b'.symm]⟩
                simp [src', tgt', hve]
              · rw [h'] at he
                have hve : v = c' := (hsp_out ec c c' v hcC hv hec).mp he
                refine ⟨Sum.inr 1, ?_, by simp [f, h', hve]⟩
                simp [src', tgt', hve]
              · rw [h'] at he
                have hve : v = d' := (hsp_out ed d d' v hdC hv hed).mp he
                refine ⟨Sum.inr 1, ?_, by simp [f, h', hve, hc'd'.symm]⟩
                simp [src', tgt', hve]
        rw [hbij, M.cubic v]
      no1cut := hno1 }
  have hlt : Fintype.card M'.V < Fintype.card M.V := by
    change Fintype.card {v : M.V // v ∉ C} < Fintype.card M.V
    rw [card_compl_subtype C, hC_card]
    have hge : 4 ≤ Fintype.card M.V := hC_card ▸ Finset.card_le_univ C
    omega
  obtain ⟨col', hcol'⟩ := ih M' hlt
  let k1 : Fin 3 := col' (Sum.inr 0)
  let k2 : Fin 3 := col' (Sum.inr 1)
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
  · have hmap2 : ∀ e, Inc M w e →
        (∃ h : M.src e ∉ C ∧ M.tgt e ∉ C, col e = col' (Sum.inl ⟨e, h⟩) ∧ Inc M' ⟨w, hwC⟩ (Sum.inl ⟨e, h⟩)) ∨
        ((e = ea ∧ w = a') ∨ (e = eb ∧ w = b')) ∨
        ((e = ec ∧ w = c') ∨ (e = ed ∧ w = d')) := by
      intro e he
      by_cases hboth : M.src e ∉ C ∧ M.tgt e ∉ C
      · left; refine ⟨hboth, by simp [col, dif_pos hboth], ?_⟩
        rcases he with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
      · have hce : e ∈ cut M C := by
          rw [mem_cut]
          rcases he with h | h
          · exact Or.inr ⟨by by_contra ht; exact hboth ⟨h.symm ▸ hwC, ht⟩, h.symm ▸ hwC⟩
          · exact Or.inl ⟨by by_contra hs; exact hboth ⟨hs, h.symm ▸ hwC⟩, h.symm ▸ hwC⟩
        rw [hcutC] at hce; simp only [Finset.mem_insert, Finset.mem_singleton] at hce
        rcases hce with rfl | rfl | rfl | rfl
        · right; left; exact Or.inl ⟨rfl, (hsp_out _ a a' w haC hwC hea).mp he⟩
        · right; left; exact Or.inr ⟨rfl, (hsp_out _ b b' w hbC hwC heb).mp he⟩
        · right; right; exact Or.inl ⟨rfl, (hsp_out _ c c' w hcC hwC hec).mp he⟩
        · right; right; exact Or.inr ⟨rfl, (hsp_out _ d d' w hdC hwC hed).mp he⟩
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
      exact hcol' _ _ (fun h => absurd (Sum.inr.inj h) (by decide)) ⟨⟨w, hwC⟩, (h01_inc_w e₁ h1).2, (h12_inc_w e₂ h2).2⟩
    · rw [(h12_inc_w e₁ h1).1, hc2]
      exact hcol' _ _ (by simp) ⟨⟨w, hwC⟩, (h12_inc_w e₁ h1).2, hi2⟩
    · rw [(h12_inc_w e₁ h1).1, (h01_inc_w e₂ h2).1]
      exact hcol' _ _ (fun h => absurd (Sum.inr.inj h) (by decide)) ⟨⟨w, hwC⟩, (h12_inc_w e₁ h1).2, (h01_inc_w e₂ h2).2⟩
    · rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact absurd rfl hne
      · exact absurd (h1.symm.trans h2) hc'd'
      · exact absurd (h2.symm.trans h1) hc'd'
      · exact absurd rfl hne

-- Case 3a: K_{3,3} or K_{3,3}-e block when `a' = c' = x` and `b' = d' = y`.
set_option maxHeartbeats 800000 in
lemma color_of_k33_block (M : MGraph)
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
  obtain ⟨ex, hex_inc, hex1, hex2, hx_all⟩ :=
    third_edge_at M x ea ec hea_ec hea.inc_right hec.inc_right
  obtain ⟨ey, hey_inc, hey1, hey2, hy_all⟩ :=
    third_edge_at M y eb ed heb_ed heb.inc_right hed.inc_right
  have hex_notC : ∀ v ∈ C, ¬ Inc M v ex := by
    intro v hv hinc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rcases ha_all ex hinc with rfl | rfl | rfl
      · rcases heab.other_eq hex_inc with rfl | rfl <;> contradiction
      · rcases heda.other_eq hex_inc with rfl | rfl <;> contradiction
      · exact hex1 rfl
    · rcases hb_all ex hinc with rfl | rfl | rfl
      · rcases heab.other_eq hex_inc with rfl | rfl <;> contradiction
      · rcases hebc.other_eq hex_inc with rfl | rfl <;> contradiction
      · rcases heb.other_eq hex_inc with rfl | rfl <;> contradiction
    · rcases hc_all ex hinc with rfl | rfl | rfl
      · rcases hebc.other_eq hex_inc with rfl | rfl <;> contradiction
      · rcases hecd.other_eq hex_inc with rfl | rfl <;> contradiction
      · exact hex2 rfl
    · rcases hd_all ex hinc with rfl | rfl | rfl
      · rcases hecd.other_eq hex_inc with rfl | rfl <;> contradiction
      · rcases heda.other_eq hex_inc with rfl | rfl <;> contradiction
      · rcases hed.other_eq hex_inc with rfl | rfl <;> contradiction
  have hey_notC : ∀ v ∈ C, ¬ Inc M v ey := by
    intro v hv hinc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rcases ha_all ey hinc with rfl | rfl | rfl
      · rcases heab.other_eq hey_inc with rfl | rfl <;> contradiction
      · rcases heda.other_eq hey_inc with rfl | rfl <;> contradiction
      · rcases hea.other_eq hey_inc with rfl | rfl <;> contradiction
    · rcases hb_all ey hinc with rfl | rfl | rfl
      · rcases heab.other_eq hey_inc with rfl | rfl <;> contradiction
      · rcases hebc.other_eq hey_inc with rfl | rfl <;> contradiction
      · exact hey1 rfl
    · rcases hc_all ey hinc with rfl | rfl | rfl
      · rcases hebc.other_eq hey_inc with rfl | rfl <;> contradiction
      · rcases hecd.other_eq hey_inc with rfl | rfl <;> contradiction
      · rcases hec.other_eq hey_inc with rfl | rfl <;> contradiction
    · rcases hd_all ey hinc with rfl | rfl | rfl
      · rcases hecd.other_eq hey_inc with rfl | rfl <;> contradiction
      · rcases heda.other_eq hey_inc with rfl | rfl <;> contradiction
      · exact hey2 rfl
  have hne_end : ∀ {e₁ e₂ : M.E} {u₁ v₁ u₂ v₂ : M.V},
      Ends M e₁ u₁ v₁ → Ends M e₂ u₂ v₂ → (u₂ ≠ u₁ ∧ u₂ ≠ v₁) ∨ (v₂ ≠ u₁ ∧ v₂ ≠ v₁) → e₁ ≠ e₂ := by
    rintro e₁ e₂ u₁ v₁ u₂ v₂ h1 h2 hor rfl
    rcases hor with ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases h1.other_eq h2.inc_left with rfl | rfl <;> contradiction
    · rcases h1.other_eq h2.inc_right with rfl | rfl <;> contradiction
  have nab_bc : eab ≠ ebc := hne_end heab hebc (Or.inr ⟨hac.symm, hbc.symm⟩)
  have nab_cd : eab ≠ ecd := hne_end heab hecd (Or.inl ⟨hac.symm, hbc.symm⟩)
  have nab_da : eab ≠ eda := hne_end heab heda (Or.inl ⟨had.symm, hbd.symm⟩)
  have nab_a  : eab ≠ ea  := hne_end heab hea  (Or.inr ⟨hxab, hxbb⟩)
  have nab_b  : eab ≠ eb  := hne_end heab heb  (Or.inr ⟨hyab, hybb⟩)
  have nab_c  : eab ≠ ec  := hne_end heab hec  (Or.inr ⟨hxab, hxbb⟩)
  have nab_d  : eab ≠ ed  := hne_end heab hed  (Or.inr ⟨hyab, hybb⟩)
  have nbc_cd : ebc ≠ ecd := hne_end hebc hecd (Or.inr ⟨hbd.symm, hcd.symm⟩)
  have nbc_da : ebc ≠ eda := hne_end hebc heda (Or.inl ⟨hbd.symm, hcd.symm⟩)
  have nbc_a  : ebc ≠ ea  := hne_end hebc hea  (Or.inr ⟨hxbb, hxcb⟩)
  have nbc_b  : ebc ≠ eb  := hne_end hebc heb  (Or.inr ⟨hybb, hycb⟩)
  have nbc_c  : ebc ≠ ec  := hne_end hebc hec  (Or.inr ⟨hxbb, hxcb⟩)
  have nbc_d  : ebc ≠ ed  := hne_end hebc hed  (Or.inr ⟨hybb, hycb⟩)
  have ncd_da : ecd ≠ eda := hne_end hecd heda (Or.inr ⟨hac, had⟩)
  have ncd_a  : ecd ≠ ea  := hne_end hecd hea  (Or.inr ⟨hxcb, hxdb⟩)
  have ncd_b  : ecd ≠ eb  := hne_end hecd heb  (Or.inr ⟨hycb, hydb⟩)
  have ncd_c  : ecd ≠ ec  := hne_end hecd hec  (Or.inr ⟨hxcb, hxdb⟩)
  have ncd_d  : ecd ≠ ed  := hne_end hecd hed  (Or.inr ⟨hycb, hydb⟩)
  have nda_a  : eda ≠ ea  := hne_end heda hea  (Or.inr ⟨hxdb, hxab⟩)
  have nda_b  : eda ≠ eb  := hne_end heda heb  (Or.inr ⟨hydb, hyab⟩)
  have nda_c  : eda ≠ ec  := hne_end heda hec  (Or.inr ⟨hxdb, hxab⟩)
  have nda_d  : eda ≠ ed  := hne_end heda hed  (Or.inr ⟨hydb, hyab⟩)
  have na_b   : ea  ≠ eb  := hne_end hea  heb  (Or.inl ⟨hab.symm, hxbb.symm⟩)
  have na_c   : ea  ≠ ec  := hea_ec
  have na_d   : ea  ≠ ed  := hne_end hea  hed  (Or.inl ⟨had.symm, hxdb.symm⟩)
  have nb_c   : eb  ≠ ec  := hne_end heb  hec  (Or.inl ⟨hbc.symm, hycb.symm⟩)
  have nb_d   : eb  ≠ ed  := heb_ed
  have nc_d   : ec  ≠ ed  := hne_end hec  hed  (Or.inl ⟨hcd.symm, hxdb.symm⟩)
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
  have haK : a ∈ K := by simp [K]
  have hbK : b ∈ K := by simp [K]
  have hcK : c ∈ K := by simp [K]
  have hdK : d ∈ K := by simp [K]
  have hxK : x ∈ K := by simp [K]
  have hyK : y ∈ K := by simp [K]
  have hnotK : ∀ e, (∃ v ∈ K, Inc M v e) → ¬ (M.src e ∉ K ∧ M.tgt e ∉ K) := by
    rintro e ⟨v, hv, hinc⟩; rcases hinc with h | h <;> rw [h] <;> tauto
  have hex_ne : ex ≠ eda ∧ ex ≠ ec ∧ ex ≠ eb ∧ ex ≠ ea ∧ ex ≠ ebc ∧ ex ≠ ed :=
    ⟨fun h => hex_notC d (by simp [C]) (h ▸ heda.inc_left), hex2,
     fun h => hex_notC b (by simp [C]) (h ▸ heb.inc_left), hex1,
     fun h => hex_notC b (by simp [C]) (h ▸ hebc.inc_left),
     fun h => hex_notC d (by simp [C]) (h ▸ hed.inc_left)⟩
  by_cases hxy_eq : ex = ey
  · have hcut0 : cut M K = ∅ := by
      ext e; simp only [mem_cut, Finset.notMem_empty, iff_false]
      intro h
      have hincK : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e ∨ Inc M x e ∨ Inc M y e := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ⟨h' | h' | h' | h' | h' | h', _⟩ | ⟨h' | h' | h' | h' | h' | h', _⟩ <;> simp [Inc, h']
      have hbin : ∀ (u w : M.V), u ∈ K → w ∈ K → Ends M e u w → False := fun u w hu hw he => by
        rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact h' (ht ▸ hw); exact h' (hs ▸ hu)
        · rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact h' (ht ▸ hu); exact h' (hs ▸ hw)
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
      have hge : 6 ≤ Fintype.card M.V := hK_card ▸ Finset.card_le_univ K
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ K ∧ M.tgt e ∉ K then c' ⟨e, h⟩
      else if e = eda ∨ e = ec ∨ e = eb then 1
      else if e = ea ∨ e = ebc ∨ e = ed then 2
      else 0
    refine ⟨col, ?_⟩
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    by_cases hwK : w ∈ K
    · refine hK_col col 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hwK e₁ e₂ hne hw1 hw2
      · simp [col, hnotK eab ⟨a, haK, heab.inc_left⟩, nab_da, nab_c, nab_b, nab_a, nab_bc, nab_d]
      · simp [col, hnotK ecd ⟨c, hcK, hecd.inc_left⟩, ncd_da, ncd_c, ncd_b, ncd_a, nbc_cd.symm, ncd_d]
      · simp [col, hnotK ex ⟨x, hxK, hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1, hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      · rw [← hxy_eq]; simp [col, hnotK ex ⟨x, hxK, hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1, hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      · simp [col, hnotK eda ⟨d, hdK, heda.inc_left⟩]
      · simp [col, hnotK ec ⟨c, hcK, hec.inc_left⟩]
      · simp [col, hnotK eb ⟨b, hbK, heb.inc_left⟩]
      · simp [col, hnotK ea ⟨a, haK, hea.inc_left⟩, nda_a.symm, na_c, na_b]
      · simp [col, hnotK ebc ⟨b, hbK, hebc.inc_left⟩, nbc_da, nbc_c, nbc_b]
      · simp [col, hnotK ed ⟨d, hdK, hed.inc_left⟩, nda_d.symm, nc_d.symm, nb_d.symm]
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
  · have hex_noty : ¬ Inc M y ex := fun h => by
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
      constructor
      · intro h
        have hincK : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e ∨ Inc M x e ∨ Inc M y e := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with ⟨h' | h' | h' | h' | h' | h', _⟩ | ⟨h' | h' | h' | h' | h' | h', _⟩ <;> simp [Inc, h']
        have hbin : ∀ (u w : M.V), u ∈ K → w ∈ K → Ends M e u w → False := fun u w hu hw he => by
          rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact h' (ht ▸ hw); exact h' (hs ▸ hu)
          · rcases h with ⟨_, h'⟩ | ⟨_, h'⟩; exact h' (ht ▸ hu); exact h' (hs ▸ hw)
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
          · exact Or.inl ⟨hs ▸ hxK, ht ▸ hx'K⟩
          · exact Or.inr ⟨ht ▸ hxK, hs ▸ hx'K⟩
        · rcases hey_ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · exact Or.inl ⟨hs ▸ hyK, ht ▸ hy'K⟩
          · exact Or.inr ⟨ht ▸ hyK, hs ▸ hy'K⟩
    have hx'y' : x' ≠ y' := external_ne_of_two_cut M K ex ey hxy_eq x' y' hx'K hy'K
      ⟨x, hxK, hex_ends⟩ ⟨y, hyK, hey_ends⟩ hcutK
    let M' := replace2Cut M K ex ey x' y' hx'K hy'K hx'y'
      ⟨x, hxK, hex_ends⟩ ⟨y, hyK, hey_ends⟩ hcutK
    have hlt : Fintype.card M'.V < Fintype.card M.V := by
      change Fintype.card {w : M.V // w ∉ K} < Fintype.card M.V
      rw [card_compl_subtype K, hK_card]
      have hge : 6 ≤ Fintype.card M.V := hK_card ▸ Finset.card_le_univ K
      omega
    obtain ⟨c', hc'⟩ := ih M' hlt
    let k0 : Fin 3 := c' none
    let col : M.E → Fin 3 := fun e =>
      if h : M.src e ∉ K ∧ M.tgt e ∉ K then c' (some ⟨e, h⟩)
      else if e = eda ∨ e = ec ∨ e = eb then k0 + 1
      else if e = ea ∨ e = ebc ∨ e = ed then k0 + 2
      else k0
    have hey_ne : ey ≠ eda ∧ ey ≠ ec ∧ ey ≠ eb ∧ ey ≠ ea ∧ ey ≠ ebc ∧ ey ≠ ed :=
      ⟨fun h => hey_notC d (by simp [C]) (h ▸ heda.inc_left),
       fun h => hey_notC c (by simp [C]) (h ▸ hec.inc_left), hey1,
       fun h => hey_notC a (by simp [C]) (h ▸ hea.inc_left),
       fun h => hey_notC b (by simp [C]) (h ▸ hebc.inc_left), hey2⟩
    refine ⟨col, ?_⟩
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    by_cases hwK : w ∈ K
    · refine hK_col col k0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hwK e₁ e₂ hne hw1 hw2
      · simp [col, hnotK eab ⟨a, haK, heab.inc_left⟩, nab_da, nab_c, nab_b, nab_a, nab_bc, nab_d]
      · simp [col, hnotK ecd ⟨c, hcK, hecd.inc_left⟩, ncd_da, ncd_c, ncd_b, ncd_a, nbc_cd.symm, ncd_d]
      · simp [col, hnotK ex ⟨x, hxK, hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1, hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      · simp [col, hnotK ey ⟨y, hyK, hey_inc⟩, hey_ne.1, hey_ne.2.1, hey_ne.2.2.1, hey_ne.2.2.2.1, hey_ne.2.2.2.2.1, hey_ne.2.2.2.2.2]
      · simp [col, hnotK eda ⟨d, hdK, heda.inc_left⟩]
      · simp [col, hnotK ec ⟨c, hcK, hec.inc_left⟩]
      · simp [col, hnotK eb ⟨b, hbK, heb.inc_left⟩]
      · simp [col, hnotK ea ⟨a, haK, hea.inc_left⟩, nda_a.symm, na_c, na_b]
      · simp [col, hnotK ebc ⟨b, hbK, hebc.inc_left⟩, nbc_da, nbc_c, nbc_b]
      · simp [col, hnotK ed ⟨d, hdK, hed.inc_left⟩, nda_d.symm, nc_d.symm, nb_d.symm]
    · have hclass : ∀ e, Inc M w e →
          (M.src e ∉ K ∧ M.tgt e ∉ K) ∨ (e = ex ∧ w = x') ∨ (e = ey ∧ w = y') := by
        intro e he
        by_cases h : M.src e ∉ K ∧ M.tgt e ∉ K
        · exact Or.inl h
        · have hce : e ∈ cut M K := by
            rw [mem_cut]
            rcases he with h' | h'
            · exact Or.inr ⟨by by_contra ht; exact h ⟨h'.symm ▸ hwK, ht⟩, h'.symm ▸ hwK⟩
            · exact Or.inl ⟨by by_contra hs; exact h ⟨hs, h'.symm ▸ hwK⟩, h'.symm ▸ hwK⟩
          rw [hcutK, Finset.mem_insert, Finset.mem_singleton] at hce
          rcases hce with rfl | rfl
          · right; left; exact ⟨rfl, (hex_ends.other_eq he).resolve_left (fun h' => hwK (h' ▸ hxK))⟩
          · right; right; exact ⟨rfl, (hey_ends.other_eq he).resolve_left (fun h' => hwK (h' ▸ hyK))⟩
      have hcol_ex : col ex = k0 := by
        simp [col, hnotK ex ⟨x, hxK, hex_inc⟩, hex_ne.1, hex_ne.2.1, hex_ne.2.2.1,
          hex_ne.2.2.2.1, hex_ne.2.2.2.2.1, hex_ne.2.2.2.2.2]
      have hcol_ey : col ey = k0 := by
        simp [col, hnotK ey ⟨y, hyK, hey_inc⟩, hey_ne.1, hey_ne.2.1, hey_ne.2.2.1,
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

-- Case 3: 4-cycle in a simple triangle-free cubic graph with `|V| ≤ 10`.
set_option maxHeartbeats 2400000 in
lemma color_of_c4 (M : MGraph) (hcard10 : Fintype.card M.V ≤ 10)
    (hsimple : IsSimple M) (hno3 : NoTriangle M)
    (ih : ∀ M' : MGraph, Fintype.card M'.V < Fintype.card M.V → ∃ c', Is3Color M' c')
    (a b c d : M.V) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : MAdj M a b) (hbc : MAdj M b c) (hcd : MAdj M c d) (hda : MAdj M d a) :
    ∃ col, Is3Color M col := by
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
  have hspoke : ∀ (x y z w : M.V) (exy exz : M.E),
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      Ends M exy x y → Ends M exz x z → MAdj M y w →
      ∃ ex : M.E, ∃ x' : M.V, Ends M ex x x' ∧ x' ∉ ({x, y, z, w} : Finset M.V) ∧
        ∀ e, Inc M x e → e = exy ∨ e = exz ∨ e = ex := by
    intro x y z w exy exz hxy hxz hxw hyz hyw hzw h1 h2 hyw_adj
    have h12 : exy ≠ exz := fun h => by
      subst h; rcases h1.other_eq h2.inc_right with rfl | rfl; exact hxz rfl; exact hyz rfl
    obtain ⟨ex, hex_inc, hex1, hex2, hall⟩ := third_edge_at M x exy exz h12 h1.inc_left h2.inc_left
    let x' := if M.src ex = x then M.tgt ex else M.src ex
    have hex_ends : Ends M ex x x' := by
      dsimp only [x']; rcases hex_inc with h | h
      · left; simp [h]
      · right; have hne : M.src ex ≠ x := fun h' => M.loopless ex (h'.trans h.symm); simp [h, hne]
    refine ⟨ex, x', hex_ends, ?_, hall⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hex_ends.ne.symm, ?_, ?_, ?_⟩
    · intro h; exact hex1 (simple_eq_of_ends hsimple (h ▸ hex_ends) h1)
    · intro h; exact hex2 (simple_eq_of_ends hsimple (h ▸ hex_ends) h2)
    · intro h; exact hno3 x y w ⟨exy, h1⟩ hyw_adj ⟨ex, (h ▸ hex_ends).symm⟩
  obtain ⟨ea, a', hea, ha'C', ha_all⟩ :=
    hspoke a b d c eab eda hab_ne had_ne hac hbd hbc_ne hcd_ne.symm heab heda.symm ⟨ebc, hebc⟩
  obtain ⟨eb, b', heb, hb'C', hb_all⟩ :=
    hspoke b a c d eab ebc hab_ne.symm hbc_ne hbd hac had_ne hcd_ne heab.symm hebc ⟨eda, heda.symm⟩
  obtain ⟨ec, c', hec, hc'C', hc_all⟩ :=
    hspoke c b d a ebc ecd hbc_ne.symm hcd_ne hac.symm hbd hab_ne.symm had_ne.symm hebc.symm hecd ⟨eab, heab.symm⟩
  obtain ⟨ed, d', hed, hd'C', hd_all⟩ :=
    hspoke d c a b ecd eda hcd_ne.symm had_ne.symm hbd.symm hac.symm hbc_ne.symm hab_ne hecd.symm heda ⟨ebc, hebc.symm⟩
  have ha' : a' ∉ C := by intro h; exact ha'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
  have hb' : b' ∉ C := by intro h; exact hb'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
  have hc' : c' ∉ C := by intro h; exact hc'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
  have hd' : d' ∉ C := by intro h; exact hd'C' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
  have ha'b' : a' ≠ b' := fun h => hno3 a b a' ⟨eab, heab⟩ ⟨eb, h ▸ heb⟩ ⟨ea, hea.symm⟩
  have hb'c' : b' ≠ c' := fun h => hno3 b c b' ⟨ebc, hebc⟩ ⟨ec, h ▸ hec⟩ ⟨eb, heb.symm⟩
  have hc'd' : c' ≠ d' := fun h => hno3 c d c' ⟨ecd, hecd⟩ ⟨ed, h ▸ hed⟩ ⟨ec, hec.symm⟩
  have hd'a' : d' ≠ a' := fun h => hno3 d a d' ⟨eda, heda⟩ ⟨ea, h ▸ hea⟩ ⟨ed, hed.symm⟩
  have haC : a ∈ C := by simp [C]
  have hbC : b ∈ C := by simp [C]
  have hcC : c ∈ C := by simp [C]
  have hdC : d ∈ C := by simp [C]
  have hcutC : cut M C = {ea, eb, ec, ed} := by
    ext e; simp only [mem_cut, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hincC : Inc M a e ∨ Inc M b e ∨ Inc M c e ∨ Inc M d e := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ⟨h' | h' | h' | h', _⟩ | ⟨h' | h' | h' | h', _⟩ <;> simp [Inc, h']
      rcases hincC with ha | hb | hc | hd
      · rcases ha_all e ha with rfl | rfl | rfl
        · rcases heab with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [haC, hbC, hs, ht] at h
        · rcases heda with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hdC, haC, hs, ht] at h
        · exact Or.inl rfl
      · rcases hb_all e hb with rfl | rfl | rfl
        · rcases heab with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [haC, hbC, hs, ht] at h
        · rcases hebc with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hbC, hcC, hs, ht] at h
        · exact Or.inr (Or.inl rfl)
      · rcases hc_all e hc with rfl | rfl | rfl
        · rcases hebc with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hbC, hcC, hs, ht] at h
        · rcases hecd with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hcC, hdC, hs, ht] at h
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hd_all e hd with rfl | rfl | rfl
        · rcases hecd with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hcC, hdC, hs, ht] at h
        · rcases heda with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hdC, haC, hs, ht] at h
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · rcases hea with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ haC, ht ▸ ha'⟩; exact Or.inr ⟨ht ▸ haC, hs ▸ ha'⟩
      · rcases heb with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ hbC, ht ▸ hb'⟩; exact Or.inr ⟨ht ▸ hbC, hs ▸ hb'⟩
      · rcases hec with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ hcC, ht ▸ hc'⟩; exact Or.inr ⟨ht ▸ hcC, hs ▸ hc'⟩
      · rcases hed with ⟨hs, ht⟩ | ⟨hs, ht⟩; exact Or.inl ⟨hs ▸ hdC, ht ▸ hd'⟩; exact Or.inr ⟨ht ▸ hdC, hs ▸ hd'⟩
  let V' := {v : M.V // v ∉ C}
  let E0 := {e : M.E // M.src e ∉ C ∧ M.tgt e ∉ C}
  let cutH (S' : Finset V') : Finset E0 :=
    Finset.univ.filter fun e =>
      ((⟨M.src e.1, e.2.1⟩ : V') ∈ S' ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ S') ∨
      ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ S' ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ S')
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
        rw [mem_cut] at h2; tauto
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
            have hboth : M.src e ∈ C ∧ M.tgt e ∈ C := by tauto
            rw [mem_cut] at he
            rcases hC_side with hCin | hCout
            · have := hCin _ hboth.1; have := hCin _ hboth.2; tauto
            · have := hCout _ hboth.1; have := hCout _ hboth.2; tauto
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
      calc (cut M S).card
          = (((cut M S).filter fun e => M.src e ∉ C ∧ M.tgt e ∉ C) ∪
              (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M S)).card := congrArg Finset.card hunion
        _ = ((cut M S).filter fun e => M.src e ∉ C ∧ M.tgt e ∉ C).card +
              (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M S).card := Finset.card_union_of_disjoint hdisj
        _ = (cutH S').card + (({ea, eb, ec, ed} : Finset M.E).filter fun e => e ∈ cut M S).card := by rw [hbij]
    refine ⟨hpart S0 (fun _ h _ => h) (fun _ h => h) (Or.inr fun v hv hvS => hsub v hvS hv),
      hpart (S0 ∪ C) (fun v hv hvC => by simpa [hvC] using hv) (fun v hv => Finset.mem_union_left C hv)
        (Or.inl fun v hv => Finset.mem_union_right S0 hv)⟩
  have hpair_cut : ∀ (p₁ q₁ p₂ q₂ : V') (S' : Finset V'),
      (Finset.univ.filter fun e : E0 ⊕ Fin 2 =>
        (Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then p₁ else p₂) e ∈ S' ∧
         Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then q₁ else q₂) e ∉ S') ∨
        (Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then q₁ else q₂) e ∈ S' ∧
         Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then p₁ else p₂) e ∉ S')).card =
        (cutH S').card +
        (if (p₁ ∈ S' ∧ q₁ ∉ S') ∨ (q₁ ∈ S' ∧ p₁ ∉ S') then 1 else 0) +
        (if (p₂ ∈ S' ∧ q₂ ∉ S') ∨ (q₂ ∈ S' ∧ p₂ ∉ S') then 1 else 0) := by
    intro p₁ q₁ p₂ q₂ S'
    rw [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, h10, cutH, Finset.card_filter]
    rw [add_assoc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) (congrArg₂ (· + ·) ?_ ?_)
    · by_cases h : ((⟨M.src e.1, e.2.1⟩ : V') ∈ S' ∧ (⟨M.tgt e.1, e.2.2⟩ : V') ∉ S') ∨
          ((⟨M.tgt e.1, e.2.2⟩ : V') ∈ S' ∧ (⟨M.src e.1, e.2.1⟩ : V') ∉ S') <;> simp [h]
    · by_cases h : (p₁ ∈ S' ∧ q₁ ∉ S') ∨ (q₁ ∈ S' ∧ p₁ ∉ S') <;> simp [h]
    · by_cases h : (p₂ ∈ S' ∧ q₂ ∉ S') ∨ (q₂ ∈ S' ∧ p₂ ∉ S') <;> simp [h]
  have hrot_cut : ∀ (C' : Finset M.V) (hCeq : C' = C)
      (p₁ q₁ p₂ q₂ : {v : M.V // v ∉ C'}) (S'_r : Finset {v : M.V // v ∉ C'}),
      let eV : {v : M.V // v ∉ C'} ≃ V' := Equiv.subtypeEquivRight (fun v => by rw [hCeq])
      let S' : Finset V' := S'_r.map eV.toEmbedding
      (Finset.univ.filter fun e : {e : M.E // M.src e ∉ C' ∧ M.tgt e ∉ C'} ⊕ Fin 2 =>
        (Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then p₁ else p₂) e ∈ S'_r ∧
         Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then q₁ else q₂) e ∉ S'_r) ∨
        (Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then q₁ else q₂) e ∈ S'_r ∧
         Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then p₁ else p₂) e ∉ S'_r)).card =
      (cutH S').card +
        (if (eV p₁ ∈ S' ∧ eV q₁ ∉ S') ∨ (eV q₁ ∈ S' ∧ eV p₁ ∉ S') then 1 else 0) +
        (if (eV p₂ ∈ S' ∧ eV q₂ ∉ S') ∨ (eV q₂ ∈ S' ∧ eV p₂ ∉ S') then 1 else 0) := by
    intro C' hCeq p₁ q₁ p₂ q₂ S'_r
    subst hCeq
    have hS' : ∀ (p : ∀ v : M.V, v ∉ C ↔ v ∉ C),
        S'_r.map (Equiv.subtypeEquivRight p).toEmbedding = S'_r := fun p => by
      ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.subtypeEquivRight_apply]
      exact ⟨fun ⟨y, hy, h⟩ => (Subtype.ext (congrArg Subtype.val h)) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    dsimp only
    rw [hS']
    exact hpair_cut p₁ q₁ p₂ q₂ S'_r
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
    · rcases hea.other_eq heb.inc_left with rfl | rfl <;> [exact hab_ne rfl; exact ha' hbC]
    · rcases hea.other_eq hec.inc_left with rfl | rfl <;> [exact hac rfl; exact ha' hcC]
    · rcases hea.other_eq hed.inc_left with rfl | rfl <;> [exact had_ne rfl; exact ha' hdC]
    · rcases heb.other_eq hec.inc_left with rfl | rfl <;> [exact hbc_ne rfl; exact hb' hcC]
    · rcases heb.other_eq hed.inc_left with rfl | rfl <;> [exact hbd rfl; exact hb' hdC]
    · rcases hec.other_eq hed.inc_left with rfl | rfl <;> [exact hcd_ne rfl; exact hc' hdC]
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
  by_cases hac' : a' = c'
  · by_cases hbd' : b' = d'
    · exact color_of_k33_block M ih a b c d a' b' eab ebc ecd eda ea eb ec ed
        hab_ne hac had_ne hbc_ne hbd hcd_ne ha'b' ha' hb' heab hebc hecd heda hea heb
        (hac' ▸ hec) (hbd' ▸ hed) ha_all hb_all hc_all hd_all
    · refine color_of_c4_pair M ih a b c d a' b' c' d' eab ebc ecd eda ea eb ec ed
        hab_ne hac had_ne hbc_ne hbd hcd_ne heab hebc hecd heda hea heb hec hed
        ha' hb' hc' hd' ha'b' hc'd' ha_all hb_all hc_all hd_all ?_
      intro S' h1
      change (Finset.univ.filter fun e : E0 ⊕ Fin 2 =>
        (Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then (⟨a', ha'⟩ : V') else ⟨c', hc'⟩) e ∈ S' ∧
         Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then (⟨b', hb'⟩ : V') else ⟨d', hd'⟩) e ∉ S') ∨
        (Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then (⟨b', hb'⟩ : V') else ⟨d', hd'⟩) e ∈ S' ∧
         Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then (⟨a', ha'⟩ : V') else ⟨c', hc'⟩) e ∉ S')).card = 1 at h1
      rw [hpair_cut ⟨a', ha'⟩ ⟨b', hb'⟩ ⟨c', hc'⟩ ⟨d', hd'⟩ S'] at h1
      have ⟨hS0, hSC⟩ := hcut_lift S'
      rw [h4filt] at hS0 hSC
      have ha_m := hsp_S0 S' ea a ⟨a', ha'⟩ haC hea
      have hb_m := hsp_S0 S' eb b ⟨b', hb'⟩ hbC heb
      have hc_m := hsp_S0 S' ec c ⟨c', hc'⟩ hcC hec
      have hd_m := hsp_S0 S' ed d ⟨d', hd'⟩ hdC hed
      have hne0 := no1cut_cut M (S'.image Subtype.val)
      have hneC := no1cut_cut M (S'.image Subtype.val ∪ C)
      have hac_sub : (⟨a', ha'⟩ : V') = ⟨c', hc'⟩ := Subtype.ext hac'
      rw [← hac_sub] at h1 hc_m
      by_cases hA : (⟨a', ha'⟩ : V') ∈ S' <;>
        by_cases hB : (⟨b', hb'⟩ : V') ∈ S' <;>
        by_cases hD : (⟨d', hd'⟩ : V') ∈ S' <;>
        simp only [hA, hB, hD, ha_m, hb_m, hc_m, hd_m, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, or_true, or_false, ↓reduceIte] at h1 hS0 hSC <;> omega
  · by_cases hbd' : b' = d'
    · refine color_of_c4_pair M ih b c d a b' c' d' a' ebc ecd eda eab eb ec ed ea
        hbc_ne hbd hab_ne.symm hcd_ne hac.symm had_ne.symm hebc hecd heda heab heb hec hed hea
        (fun h => hb' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
        (fun h => hc' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
        (fun h => hd' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
        (fun h => ha' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
        hb'c' hd'a'
        (fun e he => (hb_all e he).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
        hc_all
        hd_all
        (fun e he => (ha_all e he).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
        ?_
      intro S'_rot h1
      have hCeq : ({b, c, d, a} : Finset M.V) = C := by
        ext v; simp only [C, Finset.mem_insert, Finset.mem_singleton]; tauto
      let eV : {v : M.V // v ∉ ({b, c, d, a} : Finset M.V)} ≃ V' :=
        Equiv.subtypeEquivRight (fun v => by rw [hCeq])
      let S' : Finset V' := S'_rot.map eV.toEmbedding
      have h1' : (cutH S').card +
          (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
              ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) +
          (if ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') ∨
              ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') then 1 else 0) = 1 := by
        have hrot := hrot_cut {b, c, d, a} hCeq ⟨b', by rwa [hCeq]⟩ ⟨c', by rwa [hCeq]⟩
          ⟨d', by rwa [hCeq]⟩ ⟨a', by rwa [hCeq]⟩ S'_rot
        exact hrot.symm.trans h1
      have ⟨hS0, hSC⟩ := hcut_lift S'
      rw [h4filt] at hS0 hSC
      have ha_m := hsp_S0 S' ea a ⟨a', ha'⟩ haC hea
      have hb_m := hsp_S0 S' eb b ⟨b', hb'⟩ hbC heb
      have hc_m := hsp_S0 S' ec c ⟨c', hc'⟩ hcC hec
      have hd_m := hsp_S0 S' ed d ⟨d', hd'⟩ hdC hed
      have hne0 := no1cut_cut M (S'.image Subtype.val)
      have hneC := no1cut_cut M (S'.image Subtype.val ∪ C)
      have hbd_sub : (⟨b', hb'⟩ : V') = ⟨d', hd'⟩ := Subtype.ext hbd'
      rw [← hbd_sub] at h1' hd_m
      by_cases hA : (⟨a', ha'⟩ : V') ∈ S' <;>
        by_cases hB : (⟨b', hb'⟩ : V') ∈ S' <;>
        by_cases hC : (⟨c', hc'⟩ : V') ∈ S' <;>
        simp only [hA, hB, hC, ha_m, hb_m, hc_m, hd_m, not_true_eq_false, not_false_eq_true,
          and_true, and_false, true_and, false_and, or_true, or_false, ↓reduceIte] at h1' hS0 hSC <;> omega
    · by_cases hG1 : ∀ S' : Finset V',
          (cutH S').card +
          (if ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') ∨
              ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') then 1 else 0) +
          (if ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') ∨
              ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') then 1 else 0) ≠ 1
      · refine color_of_c4_pair M ih a b c d a' b' c' d' eab ebc ecd eda ea eb ec ed
          hab_ne hac had_ne hbc_ne hbd hcd_ne heab hebc hecd heda hea heb hec hed
          ha' hb' hc' hd' ha'b' hc'd' ha_all hb_all hc_all hd_all ?_
        intro S'
        change (Finset.univ.filter fun e : E0 ⊕ Fin 2 =>
          (Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then (⟨a', ha'⟩ : V') else ⟨c', hc'⟩) e ∈ S' ∧
           Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then (⟨b', hb'⟩ : V') else ⟨d', hd'⟩) e ∉ S') ∨
          (Sum.elim (fun e => ⟨M.tgt e.1, e.2.2⟩) (fun i => if i = 0 then (⟨b', hb'⟩ : V') else ⟨d', hd'⟩) e ∈ S' ∧
           Sum.elim (fun e => ⟨M.src e.1, e.2.1⟩) (fun i => if i = 0 then (⟨a', ha'⟩ : V') else ⟨c', hc'⟩) e ∉ S')).card ≠ 1
        rw [hpair_cut ⟨a', ha'⟩ ⟨b', hb'⟩ ⟨c', hc'⟩ ⟨d', hd'⟩ S']
        exact hG1 S'
      · by_cases hG2 : ∀ S' : Finset V',
            (cutH S').card +
            (if ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') ∨
                ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') then 1 else 0) +
            (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
                ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) ≠ 1
        · refine color_of_c4_pair M ih a d c b a' d' c' b' eda ecd ebc eab ea ed ec eb
            had_ne hac hab_ne hcd_ne.symm hbd.symm hbc_ne.symm heda.symm hecd.symm hebc.symm heab.symm
            hea hed hec heb
            (fun h => ha' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
            (fun h => hd' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
            (fun h => hc' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
            (fun h => hb' (by simp only [C, Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp [h]))
            hd'a'.symm hb'c'.symm
            (fun e he => (ha_all e he).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
            (fun e he => (hd_all e he).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
            (fun e he => (hc_all e he).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
            (fun e he => (hb_all e he).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
            ?_
          intro S'_rev h1
          have hCeq : ({a, d, c, b} : Finset M.V) = C := by
            ext v; simp only [C, Finset.mem_insert, Finset.mem_singleton]; tauto
          let eV : {v : M.V // v ∉ ({a, d, c, b} : Finset M.V)} ≃ V' :=
            Equiv.subtypeEquivRight (fun v => by rw [hCeq])
          let S' : Finset V' := S'_rev.map eV.toEmbedding
          have hrot := hrot_cut {a, d, c, b} hCeq ⟨a', by rwa [hCeq]⟩ ⟨d', by rwa [hCeq]⟩
            ⟨c', by rwa [hCeq]⟩ ⟨b', by rwa [hCeq]⟩ S'_rev
          have hor : (if ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') ∨
                         ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') then 1 else 0) =
                     (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
                         ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) := by
            by_cases hb : (⟨b', hb'⟩ : V') ∈ S' <;> by_cases hc : (⟨c', hc'⟩ : V') ∈ S' <;> simp [hb, hc]
          have h1' : (cutH S').card +
              (if ((⟨a', ha'⟩ : V') ∈ S' ∧ (⟨d', hd'⟩ : V') ∉ S') ∨
                  ((⟨d', hd'⟩ : V') ∈ S' ∧ (⟨a', ha'⟩ : V') ∉ S') then 1 else 0) +
              (if ((⟨b', hb'⟩ : V') ∈ S' ∧ (⟨c', hc'⟩ : V') ∉ S') ∨
                  ((⟨c', hc'⟩ : V') ∈ S' ∧ (⟨b', hb'⟩ : V') ∉ S') then 1 else 0) = 1 := by
            rw [← hor]; exact hrot.symm.trans h1
          exact hG2 S' h1'
        · exfalso
          push Not at hG1 hG2
          obtain ⟨S1_raw, hS1_raw⟩ := hG1
          obtain ⟨S2_raw, hS2_raw⟩ := hG2
          have hcutH_compl : ∀ S : Finset V', cutH Sᶜ = cutH S := fun S => by
            ext e; simp only [cutH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]; tauto
          have hite_compl : ∀ (S : Finset V') (u v : V'),
              (if (u ∈ Sᶜ ∧ v ∉ Sᶜ) ∨ (v ∈ Sᶜ ∧ u ∉ Sᶜ) then 1 else 0) =
              (if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then 1 else 0) := fun S u v => by
            by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
          let S1 : Finset V' := if (⟨a', ha'⟩ : V') ∈ S1_raw then S1_raw else S1_rawᶜ
          let S2 : Finset V' := if (⟨a', ha'⟩ : V') ∈ S2_raw then S2_raw else S2_rawᶜ
          have hA1 : (⟨a', ha'⟩ : V') ∈ S1 := by dsimp only [S1]; split_ifs with h; exact h; simp [h]
          have hA2 : (⟨a', ha'⟩ : V') ∈ S2 := by dsimp only [S2]; split_ifs with h; exact h; simp [h]
          have hS1 : (cutH S1).card +
              (if ((⟨a', ha'⟩ : V') ∈ S1 ∧ (⟨b', hb'⟩ : V') ∉ S1) ∨
                  ((⟨b', hb'⟩ : V') ∈ S1 ∧ (⟨a', ha'⟩ : V') ∉ S1) then 1 else 0) +
              (if ((⟨c', hc'⟩ : V') ∈ S1 ∧ (⟨d', hd'⟩ : V') ∉ S1) ∨
                  ((⟨d', hd'⟩ : V') ∈ S1 ∧ (⟨c', hc'⟩ : V') ∉ S1) then 1 else 0) = 1 := by
            by_cases h : (⟨a', ha'⟩ : V') ∈ S1_raw
            · simp only [S1, if_pos h]; exact hS1_raw
            · simp only [S1, if_neg h, hcutH_compl, hite_compl]; exact hS1_raw
          have hS2 : (cutH S2).card +
              (if ((⟨a', ha'⟩ : V') ∈ S2 ∧ (⟨d', hd'⟩ : V') ∉ S2) ∨
                  ((⟨d', hd'⟩ : V') ∈ S2 ∧ (⟨a', ha'⟩ : V') ∉ S2) then 1 else 0) +
              (if ((⟨b', hb'⟩ : V') ∈ S2 ∧ (⟨c', hc'⟩ : V') ∉ S2) ∨
                  ((⟨c', hc'⟩ : V') ∈ S2 ∧ (⟨b', hb'⟩ : V') ∉ S2) then 1 else 0) = 1 := by
            by_cases h : (⟨a', ha'⟩ : V') ∈ S2_raw
            · simp only [S2, if_pos h]; exact hS2_raw
            · simp only [S2, if_neg h, hcutH_compl, hite_compl]; exact hS2_raw
          have h1_info : (⟨b', hb'⟩ : V') ∈ S1 ∧ (⟨c', hc'⟩ : V') ∉ S1 ∧ (⟨d', hd'⟩ : V') ∉ S1 ∧
              (cutH S1).card = 1 := by
            have ⟨hS0, hSC⟩ := hcut_lift S1
            rw [h4filt] at hS0 hSC
            have ha_m := hsp_S0 S1 ea a ⟨a', ha'⟩ haC hea
            have hb_m := hsp_S0 S1 eb b ⟨b', hb'⟩ hbC heb
            have hc_m := hsp_S0 S1 ec c ⟨c', hc'⟩ hcC hec
            have hd_m := hsp_S0 S1 ed d ⟨d', hd'⟩ hdC hed
            have hne0 := no1cut_cut M (S1.image Subtype.val)
            have hneC := no1cut_cut M (S1.image Subtype.val ∪ C)
            by_cases hB : (⟨b', hb'⟩ : V') ∈ S1 <;>
              by_cases hC1 : (⟨c', hc'⟩ : V') ∈ S1 <;>
              by_cases hD : (⟨d', hd'⟩ : V') ∈ S1 <;>
              simp only [hA1, hB, hC1, hD, ha_m, hb_m, hc_m, hd_m, not_true_eq_false, not_false_eq_true,
                and_true, and_false, true_and, false_and, or_true, or_false, ↓reduceIte] at hS1 hS0 hSC <;>
              first | omega | exact ⟨hB, hC1, hD, by omega⟩
          have h2_info : (⟨d', hd'⟩ : V') ∈ S2 ∧ (⟨b', hb'⟩ : V') ∉ S2 ∧ (⟨c', hc'⟩ : V') ∉ S2 ∧
              (cutH S2).card = 1 := by
            have ⟨hS0, hSC⟩ := hcut_lift S2
            rw [h4filt] at hS0 hSC
            have ha_m := hsp_S0 S2 ea a ⟨a', ha'⟩ haC hea
            have hb_m := hsp_S0 S2 eb b ⟨b', hb'⟩ hbC heb
            have hc_m := hsp_S0 S2 ec c ⟨c', hc'⟩ hcC hec
            have hd_m := hsp_S0 S2 ed d ⟨d', hd'⟩ hdC hed
            have hne0 := no1cut_cut M (S2.image Subtype.val)
            have hneC := no1cut_cut M (S2.image Subtype.val ∪ C)
            by_cases hB : (⟨b', hb'⟩ : V') ∈ S2 <;>
              by_cases hC1 : (⟨c', hc'⟩ : V') ∈ S2 <;>
              by_cases hD : (⟨d', hd'⟩ : V') ∈ S2 <;>
              simp only [hA2, hB, hC1, hD, ha_m, hb_m, hc_m, hd_m, not_true_eq_false, not_false_eq_true,
                and_true, and_false, true_and, false_and, or_true, or_false, ↓reduceIte] at hS2 hS0 hSC <;>
              first | omega | exact ⟨hD, hB, hC1, by omega⟩
          let Q1 : Finset V' := S1 ∩ S2
          let Q2 : Finset V' := S1 \ S2
          let Q3 : Finset V' := S1ᶜ ∩ S2ᶜ
          let Q4 : Finset V' := S2 \ S1
          have hQ1_ne : Q1.Nonempty := ⟨⟨a', ha'⟩, Finset.mem_inter.mpr ⟨hA1, hA2⟩⟩
          have hQ2_ne : Q2.Nonempty := ⟨⟨b', hb'⟩, Finset.mem_sdiff.mpr ⟨h1_info.1, h2_info.2.1⟩⟩
          have hQ3_ne : Q3.Nonempty := ⟨⟨c', hc'⟩, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h1_info.2.1, Finset.mem_compl.mpr h2_info.2.2.1⟩⟩
          have hQ4_ne : Q4.Nonempty := ⟨⟨d', hd'⟩, Finset.mem_sdiff.mpr ⟨h2_info.1, h1_info.2.2.1⟩⟩
          have hQ_cut : ∀ (Q : Finset V') (hsp : ((if (⟨a', ha'⟩ : V') ∈ Q then 1 else 0) +
              (if (⟨b', hb'⟩ : V') ∈ Q then 1 else 0) + (if (⟨c', hc'⟩ : V') ∈ Q then 1 else 0) +
              (if (⟨d', hd'⟩ : V') ∈ Q then 1 else 0)) = 1),
              (cut M (Q.image Subtype.val)).card = (cutH Q).card + 1 ∧ 1 ≤ (cutH Q).card := by
            intro Q hsp
            have h1 := (hcut_lift Q).1
            rw [h4filt] at h1
            have ha_m := (hsp_S0 Q ea a ⟨a', ha'⟩ haC hea).1
            have hb_m := (hsp_S0 Q eb b ⟨b', hb'⟩ hbC heb).1
            have hc_m := (hsp_S0 Q ec c ⟨c', hc'⟩ hcC hec).1
            have hd_m := (hsp_S0 Q ed d ⟨d', hd'⟩ hdC hed).1
            simp only [ha_m, hb_m, hc_m, hd_m] at h1
            have hne := no1cut_cut M (Q.image Subtype.val)
            omega
          have hQ1_c := hQ_cut Q1 (by simp [Q1, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          have hQ2_c := hQ_cut Q2 (by simp [Q2, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          have hQ3_c := hQ_cut Q3 (by simp [Q3, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          have hQ4_c := hQ_cut Q4 (by simp [Q4, hA1, hA2, h1_info.1, h1_info.2.1, h1_info.2.2.1, h2_info.1, h2_info.2.1, h2_info.2.2.1])
          have hsum_cutH : (cutH Q1).card + (cutH Q2).card + (cutH Q3).card + (cutH Q4).card ≤ 4 := by
            have hle : (cutH Q1).card + (cutH Q2).card + (cutH Q3).card + (cutH Q4).card ≤
                2 * (cutH S1 ∪ cutH S2).card := by
              simp only [Finset.card_filter, cutH]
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
              exact hle_sum.trans_eq hrhs
            have hun : (cutH S1 ∪ cutH S2).card ≤ (cutH S1).card + (cutH S2).card :=
              Finset.card_union_le _ _
            have h12 : (cutH S1).card = 1 ∧ (cutH S2).card = 1 := ⟨h1_info.2.2.2, h2_info.2.2.2⟩
            omega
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
            rw [Finset.disjoint_left]; intro x h1 h2; simp [Q1, Q2] at h1 h2; exact h2.2 h1.2
          have hdisj12_3 : Disjoint (Q1 ∪ Q2) Q3 := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp [Q1, Q2, Q3] at h1 h2; tauto
          have hdisj123_4 : Disjoint (Q1 ∪ Q2 ∪ Q3) Q4 := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp [Q1, Q2, Q3, Q4] at h1 h2; tauto
          have hV'_ge8 : 8 ≤ Fintype.card V' := by
            have hle := Finset.card_le_univ (Q1 ∪ Q2 ∪ Q3 ∪ Q4)
            rw [Finset.card_union_of_disjoint hdisj123_4,
              Finset.card_union_of_disjoint hdisj12_3,
              Finset.card_union_of_disjoint hdisj12] at hle
            omega
          have hV'_eq : Fintype.card V' = Fintype.card M.V - 4 := by
            rw [card_compl_subtype C, hC_card]
          omega

/-- Three distinct neighbors of any vertex in a simple cubic graph. -/
lemma simple_nbr3 (M : MGraph) (hsimple : IsSimple M) (v : M.V) :
    ∃ u₁ u₂ u₃ : M.V, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      MAdj M v u₁ ∧ MAdj M v u₂ ∧ MAdj M v u₃ ∧
      ∀ w, MAdj M v w → w = u₁ ∨ w = u₂ ∨ w = u₃ := by
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩ := incident_three M v
  let other (e : M.E) : M.V := if M.src e = v then M.tgt e else M.src e
  have hends : ∀ e, Inc M v e → Ends M e v (other e) := fun e he => by
    dsimp only [other]; rcases he with h | h
    · left; simp [h]
    · right; have hne : M.src e ≠ v := fun h' => M.loopless e (h'.trans h.symm); simp [h, hne]
  have he1 := hends e₁ ((hinc e₁).mpr (Or.inl rfl))
  have he2 := hends e₂ ((hinc e₂).mpr (Or.inr (Or.inl rfl)))
  have he3 := hends e₃ ((hinc e₃).mpr (Or.inr (Or.inr rfl)))
  have hu12 : other e₁ ≠ other e₂ := fun h => h12 (simple_eq_of_ends hsimple (h ▸ he1) he2)
  have hu13 : other e₁ ≠ other e₃ := fun h => h13 (simple_eq_of_ends hsimple (h ▸ he1) he3)
  have hu23 : other e₂ ≠ other e₃ := fun h => h23 (simple_eq_of_ends hsimple (h ▸ he2) he3)
  refine ⟨other e₁, other e₂, other e₃, hu12, hu13, hu23, ⟨e₁, he1⟩, ⟨e₂, he2⟩, ⟨e₃, he3⟩, ?_⟩
  rintro w ⟨e, he⟩
  rcases (hinc e).mp he.inc_left with rfl | rfl | rfl
  · exact Or.inl ((he1.other_eq he.inc_right).resolve_left he.ne.symm)
  · exact Or.inr (Or.inl ((he2.other_eq he.inc_right).resolve_left he.ne.symm))
  · exact Or.inr (Or.inr ((he3.other_eq he.inc_right).resolve_left he.ne.symm))

-- In a girth-≥5 cubic graph, the 1 + 3 + 6 BFS tree vertices around `v₀` are pairwise distinct.
set_option maxHeartbeats 800000 in
lemma girth5_bfs10_inj (M : MGraph) (hno3 : NoTriangle M) (hno4 : NoFourCycle M)
    (v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32 : M.V)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (ha1 : MAdj M v₀ u₁) (ha2 : MAdj M v₀ u₂) (ha3 : MAdj M v₀ u₃)
    (hw1 : w11 ≠ w12) (hw2 : w21 ≠ w22) (hw3 : w31 ≠ w32)
    (hw11_0 : w11 ≠ v₀) (hw12_0 : w12 ≠ v₀) (hw21_0 : w21 ≠ v₀)
    (hw22_0 : w22 ≠ v₀) (hw31_0 : w31 ≠ v₀) (hw32_0 : w32 ≠ v₀)
    (h11 : MAdj M u₁ w11) (h12 : MAdj M u₁ w12)
    (h21 : MAdj M u₂ w21) (h22 : MAdj M u₂ w22)
    (h31 : MAdj M u₃ w31) (h32 : MAdj M u₃ w32) :
    Function.Injective (fun i : Fin 10 => match i with
      | ⟨0, _⟩ => v₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂ | ⟨3, _⟩ => u₃
      | ⟨4, _⟩ => w11 | ⟨5, _⟩ => w12 | ⟨6, _⟩ => w21 | ⟨7, _⟩ => w22
      | ⟨8, _⟩ => w31 | ⟨9, _⟩ => w32) := by
  have hne_wu : ∀ u w u', MAdj M v₀ u → MAdj M u w → MAdj M v₀ u' → w ≠ u' := by
    intro u w u' ha hb hc hEq
    by_cases hu : u = u'
    · exact hb.ne (hu.trans hEq.symm)
    · exact hno3 v₀ u u' ha (hEq ▸ hb) hc.symm
  have hne_ww : ∀ u w u' w', u ≠ u' → v₀ ≠ w → MAdj M v₀ u → MAdj M u w → MAdj M v₀ u' → MAdj M u' w' → w ≠ w' := by
    intro u w u' w' huu hvw ha hb hc hd hEq
    exact hno4 v₀ u w u' hvw huu ha hb (hEq ▸ hd).symm hc.symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
  all_goals first
    | rfl
    | exact absurd hij ha1.ne | exact absurd hij.symm ha1.ne
    | exact absurd hij ha2.ne | exact absurd hij.symm ha2.ne
    | exact absurd hij ha3.ne | exact absurd hij.symm ha3.ne
    | exact absurd hij hw11_0.symm | exact absurd hij.symm hw11_0.symm
    | exact absurd hij hw12_0.symm | exact absurd hij.symm hw12_0.symm
    | exact absurd hij hw21_0.symm | exact absurd hij.symm hw21_0.symm
    | exact absurd hij hw22_0.symm | exact absurd hij.symm hw22_0.symm
    | exact absurd hij hw31_0.symm | exact absurd hij.symm hw31_0.symm
    | exact absurd hij hw32_0.symm | exact absurd hij.symm hw32_0.symm
    | exact absurd hij hu12 | exact absurd hij.symm hu12
    | exact absurd hij hu13 | exact absurd hij.symm hu13
    | exact absurd hij hu23 | exact absurd hij.symm hu23
    | exact absurd hij hw1 | exact absurd hij.symm hw1
    | exact absurd hij hw2 | exact absurd hij.symm hw2
    | exact absurd hij hw3 | exact absurd hij.symm hw3
    | exact absurd hij.symm (hne_wu _ _ _ ha1 h11 ha1) | exact absurd hij (hne_wu _ _ _ ha1 h11 ha1)
    | exact absurd hij.symm (hne_wu _ _ _ ha1 h11 ha2) | exact absurd hij (hne_wu _ _ _ ha1 h11 ha2)
    | exact absurd hij.symm (hne_wu _ _ _ ha1 h11 ha3) | exact absurd hij (hne_wu _ _ _ ha1 h11 ha3)
    | exact absurd hij.symm (hne_wu _ _ _ ha1 h12 ha1) | exact absurd hij (hne_wu _ _ _ ha1 h12 ha1)
    | exact absurd hij.symm (hne_wu _ _ _ ha1 h12 ha2) | exact absurd hij (hne_wu _ _ _ ha1 h12 ha2)
    | exact absurd hij.symm (hne_wu _ _ _ ha1 h12 ha3) | exact absurd hij (hne_wu _ _ _ ha1 h12 ha3)
    | exact absurd hij.symm (hne_wu _ _ _ ha2 h21 ha1) | exact absurd hij (hne_wu _ _ _ ha2 h21 ha1)
    | exact absurd hij.symm (hne_wu _ _ _ ha2 h21 ha2) | exact absurd hij (hne_wu _ _ _ ha2 h21 ha2)
    | exact absurd hij.symm (hne_wu _ _ _ ha2 h21 ha3) | exact absurd hij (hne_wu _ _ _ ha2 h21 ha3)
    | exact absurd hij.symm (hne_wu _ _ _ ha2 h22 ha1) | exact absurd hij (hne_wu _ _ _ ha2 h22 ha1)
    | exact absurd hij.symm (hne_wu _ _ _ ha2 h22 ha2) | exact absurd hij (hne_wu _ _ _ ha2 h22 ha2)
    | exact absurd hij.symm (hne_wu _ _ _ ha2 h22 ha3) | exact absurd hij (hne_wu _ _ _ ha2 h22 ha3)
    | exact absurd hij.symm (hne_wu _ _ _ ha3 h31 ha1) | exact absurd hij (hne_wu _ _ _ ha3 h31 ha1)
    | exact absurd hij.symm (hne_wu _ _ _ ha3 h31 ha2) | exact absurd hij (hne_wu _ _ _ ha3 h31 ha2)
    | exact absurd hij.symm (hne_wu _ _ _ ha3 h31 ha3) | exact absurd hij (hne_wu _ _ _ ha3 h31 ha3)
    | exact absurd hij.symm (hne_wu _ _ _ ha3 h32 ha1) | exact absurd hij (hne_wu _ _ _ ha3 h32 ha1)
    | exact absurd hij.symm (hne_wu _ _ _ ha3 h32 ha2) | exact absurd hij (hne_wu _ _ _ ha3 h32 ha2)
    | exact absurd hij.symm (hne_wu _ _ _ ha3 h32 ha3) | exact absurd hij (hne_wu _ _ _ ha3 h32 ha3)
    | exact absurd hij (hne_ww _ _ _ _ hu12 hw11_0.symm ha1 h11 ha2 h21) | exact absurd hij.symm (hne_ww _ _ _ _ hu12 hw11_0.symm ha1 h11 ha2 h21)
    | exact absurd hij (hne_ww _ _ _ _ hu12 hw11_0.symm ha1 h11 ha2 h22) | exact absurd hij.symm (hne_ww _ _ _ _ hu12 hw11_0.symm ha1 h11 ha2 h22)
    | exact absurd hij (hne_ww _ _ _ _ hu13 hw11_0.symm ha1 h11 ha3 h31) | exact absurd hij.symm (hne_ww _ _ _ _ hu13 hw11_0.symm ha1 h11 ha3 h31)
    | exact absurd hij (hne_ww _ _ _ _ hu13 hw11_0.symm ha1 h11 ha3 h32) | exact absurd hij.symm (hne_ww _ _ _ _ hu13 hw11_0.symm ha1 h11 ha3 h32)
    | exact absurd hij (hne_ww _ _ _ _ hu12 hw12_0.symm ha1 h12 ha2 h21) | exact absurd hij.symm (hne_ww _ _ _ _ hu12 hw12_0.symm ha1 h12 ha2 h21)
    | exact absurd hij (hne_ww _ _ _ _ hu12 hw12_0.symm ha1 h12 ha2 h22) | exact absurd hij.symm (hne_ww _ _ _ _ hu12 hw12_0.symm ha1 h12 ha2 h22)
    | exact absurd hij (hne_ww _ _ _ _ hu13 hw12_0.symm ha1 h12 ha3 h31) | exact absurd hij.symm (hne_ww _ _ _ _ hu13 hw12_0.symm ha1 h12 ha3 h31)
    | exact absurd hij (hne_ww _ _ _ _ hu13 hw12_0.symm ha1 h12 ha3 h32) | exact absurd hij.symm (hne_ww _ _ _ _ hu13 hw12_0.symm ha1 h12 ha3 h32)
    | exact absurd hij (hne_ww _ _ _ _ hu23 hw21_0.symm ha2 h21 ha3 h31) | exact absurd hij.symm (hne_ww _ _ _ _ hu23 hw21_0.symm ha2 h21 ha3 h31)
    | exact absurd hij (hne_ww _ _ _ _ hu23 hw21_0.symm ha2 h21 ha3 h32) | exact absurd hij.symm (hne_ww _ _ _ _ hu23 hw21_0.symm ha2 h21 ha3 h32)
    | exact absurd hij (hne_ww _ _ _ _ hu23 hw22_0.symm ha2 h22 ha3 h31) | exact absurd hij.symm (hne_ww _ _ _ _ hu23 hw22_0.symm ha2 h22 ha3 h31)
    | exact absurd hij (hne_ww _ _ _ _ hu23 hw22_0.symm ha2 h22 ha3 h32) | exact absurd hij.symm (hne_ww _ _ _ _ hu23 hw22_0.symm ha2 h22 ha3 h32)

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
        · by_cases hemp : IsEmpty M.V
          · left
            exact ⟨fun e => False.elim (hemp.false (M.src e)), fun _ _ _ ⟨v, _⟩ => False.elim (hemp.false v)⟩
          · rw [not_isEmpty_iff] at hemp
            obtain ⟨v₀⟩ := hemp
            obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, ha1, ha2, ha3, _⟩ := simple_nbr3 M hsimple v₀
            have h2nbr : ∀ u, MAdj M v₀ u → ∃ w₁ w₂ : M.V, w₁ ≠ w₂ ∧ w₁ ≠ v₀ ∧ w₂ ≠ v₀ ∧
                MAdj M u w₁ ∧ MAdj M u w₂ := by
              intro u hu
              obtain ⟨x₁, x₂, x₃, h12, h13, h23, hx1, hx2, hx3, hall⟩ := simple_nbr3 M hsimple u
              rcases hall v₀ hu.symm with rfl | rfl | rfl
              · exact ⟨x₂, x₃, h23, h12.symm, h13.symm, hx2, hx3⟩
              · exact ⟨x₁, x₃, h13, h12, h23.symm, hx1, hx3⟩
              · exact ⟨x₁, x₂, h12, h13, h23, hx1, hx2⟩
            obtain ⟨w11, w12, hw1, hw11_0, hw12_0, h11, h12⟩ := h2nbr u₁ ha1
            obtain ⟨w21, w22, hw2, hw21_0, hw22_0, h21, h22⟩ := h2nbr u₂ ha2
            obtain ⟨w31, w32, hw3, hw31_0, hw32_0, h31, h32⟩ := h2nbr u₃ ha3
            have hfinj := girth5_bfs10_inj M hno3 hno4 v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32
              hu12 hu13 hu23 ha1 ha2 ha3 hw1 hw2 hw3 hw11_0 hw12_0 hw21_0 hw22_0 hw31_0 hw32_0
              h11 h12 h21 h22 h31 h32
            have hge10 : 10 ≤ Fintype.card M.V := by
              simpa using Fintype.card_le_of_injective _ hfinj
            exact Or.inr ⟨by omega, hsimple, hno3, hno4⟩
        · left
          unfold NoFourCycle at hno4
          push Not at hno4
          obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hno4
          exact color_of_c4 M (hcard ▸ hn10) hsimple hno3 ih' a b c d hac hbd hab hbc hcd hda
      · left
        unfold NoTriangle at hno3
        push Not at hno3
        obtain ⟨a, b, c, hab, hbc, hca⟩ := hno3
        exact color_of_triangle M hsimple ih' a b c hab hbc hca
    · left
      unfold IsSimple at hsimple
      push Not at hsimple
      obtain ⟨e₁, e₂, hends, hne⟩ := hsimple
      exact color_of_digon M ih' e₁ e₂ hne (M.src e₂) (M.tgt e₂) hends (Or.inl ⟨rfl, rfl⟩)

/-- Canonical 15 edges of the Petersen graph on `Fin 10`:
edges `0..8` form the BFS spanning tree rooted at `0`; edges `9..14` are the 6 chords. -/
def petEdge : Fin 15 → Fin 10 × Fin 10
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3)
  | 3  => (1, 4) | 4  => (1, 5) | 5  => (2, 6)
  | 6  => (2, 7) | 7  => (3, 8) | 8  => (3, 9)
  | 9  => (4, 6) | 10 => (4, 8) | 11 => (5, 7)
  | 12 => (5, 9) | 13 => (6, 9) | 14 => (7, 8)

-- Every 10-vertex simple cubic graph with girth ≥ 5 is isomorphic to the Petersen graph.
set_option maxHeartbeats 800000 in
theorem girth5_10_petersen_iso (M : MGraph) (hcard10 : Fintype.card M.V = 10)
    (hsimple : IsSimple M) (hno3 : NoTriangle M) (hno4 : NoFourCycle M) :
    ∃ vmap : Fin 10 ≃ M.V, ∀ k : Fin 15, MAdj M (vmap (petEdge k).1) (vmap (petEdge k).2) := by
  have hneV : Nonempty M.V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hneV
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, ha1, ha2, ha3, _⟩ := simple_nbr3 M hsimple v₀
  have h2nbr : ∀ u, MAdj M v₀ u → ∃ w₁ w₂ : M.V, w₁ ≠ w₂ ∧ w₁ ≠ v₀ ∧ w₂ ≠ v₀ ∧
      MAdj M u w₁ ∧ MAdj M u w₂ := by
    intro u hu
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hx1, hx2, hx3, hall⟩ := simple_nbr3 M hsimple u
    rcases hall v₀ hu.symm with rfl | rfl | rfl
    · exact ⟨x₂, x₃, h23, h12.symm, h13.symm, hx2, hx3⟩
    · exact ⟨x₁, x₃, h13, h12, h23.symm, hx1, hx3⟩
    · exact ⟨x₁, x₂, h12, h13, h23, hx1, hx2⟩
  obtain ⟨w11, w12, hw1, hw11_0, hw12_0, h11, h12⟩ := h2nbr u₁ ha1
  obtain ⟨w21', w22', hw2', hw21'_0, hw22'_0, h21', h22'⟩ := h2nbr u₂ ha2
  obtain ⟨w31', w32', hw3', hw31'_0, hw32'_0, h31', h32'⟩ := h2nbr u₃ ha3
  have hne_wu : ∀ u w u', MAdj M v₀ u → MAdj M u w → MAdj M v₀ u' → w ≠ u' := by
    intro u w u' ha hb hc hEq
    by_cases hu : u = u'
    · exact hb.ne (hu.trans hEq.symm)
    · exact hno3 v₀ u u' ha (hEq ▸ hb) hc.symm
  let f10 : Fin 10 → M.V
    | ⟨0, _⟩ => v₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂ | ⟨3, _⟩ => u₃
    | ⟨4, _⟩ => w11 | ⟨5, _⟩ => w12 | ⟨6, _⟩ => w21' | ⟨7, _⟩ => w22'
    | ⟨8, _⟩ => w31' | ⟨9, _⟩ => w32'
  have hf10_inj : Function.Injective f10 :=
    girth5_bfs10_inj M hno3 hno4 v₀ u₁ u₂ u₃ w11 w12 w21' w22' w31' w32'
      hu12 hu13 hu23 ha1 ha2 ha3 hw1 hw2' hw3' hw11_0 hw12_0 hw21'_0 hw22'_0 hw31'_0 hw32'_0
      h11 h12 h21' h22' h31' h32'
  have hf10_surj : Function.Surjective f10 :=
    ((Fintype.bijective_iff_injective_and_card f10).mpr ⟨hf10_inj, by simp [hcard10]⟩).2
  have hall_verts : ∀ z : M.V, z = v₀ ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨
      z = w11 ∨ z = w12 ∨ z = w21' ∨ z = w22' ∨ z = w31' ∨ z = w32' := by
    intro z; obtain ⟨i, rfl⟩ := hf10_surj z; fin_cases i <;> simp [f10]
  have hw_other2 : ∀ (w w_sib u : M.V), w ≠ v₀ → MAdj M v₀ u → MAdj M u w → MAdj M u w_sib → w ≠ w_sib →
      ∃ z₁ z₂ : M.V, z₁ ≠ z₂ ∧ MAdj M w z₁ ∧ MAdj M w z₂ ∧
        z₁ ≠ v₀ ∧ z₂ ≠ v₀ ∧
        z₁ ≠ u₁ ∧ z₁ ≠ u₂ ∧ z₁ ≠ u₃ ∧ z₁ ≠ w ∧ z₁ ≠ w_sib ∧
        z₂ ≠ u₁ ∧ z₂ ≠ u₂ ∧ z₂ ≠ u₃ ∧ z₂ ≠ w ∧ z₂ ≠ w_sib := by
    intro w w_sib u hw0 hau huw hus hws
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hx1, hx2, hx3, hall⟩ := simple_nbr3 M hsimple w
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
    exact ⟨z₁, z₂, hz12, hz1, hz2, c1.1, c2.1,
      c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2,
      c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2⟩
  obtain ⟨z1, z2, hz12, h11z1, h11z2, hz1_0, hz2_0, hz1_u1, hz1_u2, hz1_u3, hz1_11, hz1_12,
    hz2_u1, hz2_u2, hz2_u3, hz2_11, hz2_12⟩ := hw_other2 w11 w12 u₁ hw11_0 ha1 h11 h12 hw1
  have hz1_in : z1 = w21' ∨ z1 = w22' ∨ z1 = w31' ∨ z1 = w32' := by
    rcases hall_verts z1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hz2_in : z2 = w21' ∨ z2 = w22' ∨ z2 = w31' ∨ z2 = w32' := by
    rcases hall_verts z2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have h11_notboth2 : ¬ (MAdj M w11 w21' ∧ MAdj M w11 w22') := fun ⟨ha, hb⟩ =>
    hno4 w11 w21' u₂ w22' (hne_wu u₁ w11 u₂ ha1 h11 ha2) hw2' ha h21'.symm h22' hb.symm
  have h11_notboth3 : ¬ (MAdj M w11 w31' ∧ MAdj M w11 w32') := fun ⟨ha, hb⟩ =>
    hno4 w11 w31' u₃ w32' (hne_wu u₁ w11 u₃ ha1 h11 ha3) hw3' ha h31'.symm h32' hb.symm
  have hrelabel : ∃ w21 w22 w31 w32 : M.V,
      ({w21, w22} : Finset M.V) = {w21', w22'} ∧
      ({w31, w32} : Finset M.V) = {w31', w32'} ∧
      w21 ≠ w22 ∧ w31 ≠ w32 ∧
      MAdj M u₂ w21 ∧ MAdj M u₂ w22 ∧ MAdj M u₃ w31 ∧ MAdj M u₃ w32 ∧
      MAdj M w11 w21 ∧ MAdj M w11 w31 := by
    rcases hz1_in with h1 | h1 | h1 | h1 <;> rcases hz2_in with h2 | h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hz12
    · exact absurd ⟨h1 ▸ h11z1, h2 ▸ h11z2⟩ h11_notboth2
    · exact ⟨w21', w22', w31', w32', rfl, rfl, hw2', hw3', h21', h22', h31', h32', h1 ▸ h11z1, h2 ▸ h11z2⟩
    · exact ⟨w21', w22', w32', w31', rfl, Finset.pair_comm _ _, hw2', hw3'.symm, h21', h22', h32', h31', h1 ▸ h11z1, h2 ▸ h11z2⟩
    · exact absurd ⟨h2 ▸ h11z2, h1 ▸ h11z1⟩ h11_notboth2
    · exact absurd (h1.trans h2.symm) hz12
    · exact ⟨w22', w21', w31', w32', Finset.pair_comm _ _, rfl, hw2'.symm, hw3', h22', h21', h31', h32', h1 ▸ h11z1, h2 ▸ h11z2⟩
    · exact ⟨w22', w21', w32', w31', Finset.pair_comm _ _, Finset.pair_comm _ _, hw2'.symm, hw3'.symm, h22', h21', h32', h31', h1 ▸ h11z1, h2 ▸ h11z2⟩
    · exact ⟨w21', w22', w31', w32', rfl, rfl, hw2', hw3', h21', h22', h31', h32', h2 ▸ h11z2, h1 ▸ h11z1⟩
    · exact ⟨w22', w21', w31', w32', Finset.pair_comm _ _, rfl, hw2'.symm, hw3', h22', h21', h31', h32', h2 ▸ h11z2, h1 ▸ h11z1⟩
    · exact absurd (h1.trans h2.symm) hz12
    · exact absurd ⟨h1 ▸ h11z1, h2 ▸ h11z2⟩ h11_notboth3
    · exact ⟨w21', w22', w32', w31', rfl, Finset.pair_comm _ _, hw2', hw3'.symm, h21', h22', h32', h31', h2 ▸ h11z2, h1 ▸ h11z1⟩
    · exact ⟨w22', w21', w32', w31', Finset.pair_comm _ _, Finset.pair_comm _ _, hw2'.symm, hw3'.symm, h22', h21', h32', h31', h2 ▸ h11z2, h1 ▸ h11z1⟩
    · exact absurd ⟨h2 ▸ h11z2, h1 ▸ h11z1⟩ h11_notboth3
    · exact absurd (h1.trans h2.symm) hz12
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
    rcases this with h' | h'; exact hw21'_0 (h'.symm.trans h); exact hw22'_0 (h'.symm.trans h)
  have hw22_0 : w22 ≠ v₀ := fun h => by
    have : w22 ∈ ({w21', w22'} : Finset M.V) := by rw [← hset2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'; exact hw21'_0 (h'.symm.trans h); exact hw22'_0 (h'.symm.trans h)
  have hw31_0 : w31 ≠ v₀ := fun h => by
    have : w31 ∈ ({w31', w32'} : Finset M.V) := by rw [← hset3]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'; exact hw31'_0 (h'.symm.trans h); exact hw32'_0 (h'.symm.trans h)
  have hw32_0 : w32 ≠ v₀ := fun h => by
    have : w32 ∈ ({w31', w32'} : Finset M.V) := by rw [← hset3]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'; exact hw31'_0 (h'.symm.trans h); exact hw32'_0 (h'.symm.trans h)
  have h12_not21 : ¬ MAdj M w12 w21 := fun h =>
    hno4 u₁ w11 w21 w12 (hne_wu u₂ w21 u₁ ha2 h21 ha1).symm hw1 h11 h11_21 h.symm h12.symm
  have h12_not31 : ¬ MAdj M w12 w31 := fun h =>
    hno4 u₁ w11 w31 w12 (hne_wu u₃ w31 u₁ ha3 h31 ha1).symm hw1 h11 h11_31 h.symm h12.symm
  have h12_edges : MAdj M w12 w22 ∧ MAdj M w12 w32 := by
    obtain ⟨y1, y2, hy12, h12y1, h12y2, hy1_0, hy2_0, hy1_u1, hy1_u2, hy1_u3, hy1_12, hy1_11,
      hy2_u1, hy2_u2, hy2_u3, hy2_12, hy2_11⟩ := hw_other2 w12 w11 u₁ hw12_0 ha1 h12 h11 hw1.symm
    have hy_in : ∀ y, MAdj M w12 y → y ≠ v₀ → y ≠ u₁ → y ≠ u₂ → y ≠ u₃ → y ≠ w12 → y ≠ w11 →
        y = w22 ∨ y = w32 := by
      intro y hy h0 hu1 hu2 hu3 h12n h11n
      rcases hall_verts' y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl hu1
      · exact absurd rfl hu2
      · exact absurd rfl hu3
      · exact absurd rfl h11n
      · exact absurd rfl h12n
      · exact absurd hy h12_not21
      · exact Or.inl rfl
      · exact absurd hy h12_not31
      · exact Or.inr rfl
    rcases hy_in y1 h12y1 hy1_0 hy1_u1 hy1_u2 hy1_u3 hy1_12 hy1_11 with rfl | rfl <;>
      rcases hy_in y2 h12y2 hy2_0 hy2_u1 hy2_u2 hy2_u3 hy2_12 hy2_11 with rfl | rfl
    · exact absurd rfl hy12
    · exact ⟨h12y1, h12y2⟩
    · exact ⟨h12y2, h12y1⟩
    · exact absurd rfl hy12
  have h21_32 : MAdj M w21 w32 := by
    obtain ⟨y1, y2, hy12, h21y1, h21y2, hy1_0, hy2_0, hy1_u1, hy1_u2, hy1_u3, hy1_21, hy1_22,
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
    obtain ⟨y1, y2, hy12, h22y1, h22y2, hy1_0, hy2_0, hy1_u1, hy1_u2, hy1_u3, hy1_22, hy1_21,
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
  let vmapFun : Fin 10 → M.V
    | ⟨0, _⟩ => v₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂ | ⟨3, _⟩ => u₃
    | ⟨4, _⟩ => w11 | ⟨5, _⟩ => w12 | ⟨6, _⟩ => w21 | ⟨7, _⟩ => w22
    | ⟨8, _⟩ => w31 | ⟨9, _⟩ => w32
  have hvmap_inj : Function.Injective vmapFun :=
    girth5_bfs10_inj M hno3 hno4 v₀ u₁ u₂ u₃ w11 w12 w21 w22 w31 w32
      hu12 hu13 hu23 ha1 ha2 ha3 hw1 hw2 hw3 hw11_0 hw12_0 hw21_0 hw22_0 hw31_0 hw32_0
      h11 h12 h21 h22 h31 h32
  have hvmap_bij : Function.Bijective vmapFun :=
    (Fintype.bijective_iff_injective_and_card vmapFun).mpr ⟨hvmap_inj, by simp [hcard10]⟩
  refine ⟨Equiv.ofBijective vmapFun hvmap_bij, fun k => ?_⟩
  fin_cases k <;> dsimp only [Equiv.ofBijective_apply, petEdge, vmapFun]
  · exact ha1
  · exact ha2
  · exact ha3
  · exact h11
  · exact h12
  · exact h21
  · exact h22
  · exact h31
  · exact h32
  · exact h11_21
  · exact h11_31
  · exact h12_edges.1
  · exact h12_edges.2
  · exact h21_32
  · exact h22_31

/-- Cycle-space masks for the Petersen graph (6 fundamental cycles on edges `9..14`). -/
def cycMask (x : Fin 64) : ℕ :=
  (if x.val.testBit 0 then 555 else 0) ^^^
  (if x.val.testBit 1 then 1165 else 0) ^^^
  (if x.val.testBit 2 then 2131 else 0) ^^^
  (if x.val.testBit 3 then 4373 else 0) ^^^
  (if x.val.testBit 4 then 8486 else 0) ^^^
  (if x.val.testBit 5 then 16582 else 0)

def coverAArr : Array ℕ :=
  #[0, 14, 13, 13, 11, 11, 9, 8, 7, 6, 7, 4, 7, 2, 1, 1,
    6, 6, 4, 6, 2, 2, 1, 1, 6, 6, 4, 4, 6, 2, 1, 1,
    9, 8, 9, 9, 9, 8, 9, 8, 1, 1, 1, 1, 7, 2, 1, 1,
    6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 6]

def coverBArr : Array ℕ :=
  #[0, 54, 52, 52, 50, 50, 49, 49, 49, 49, 49, 50, 49, 52, 54, 54,
    43, 41, 43, 43, 45, 41, 42, 42, 41, 43, 41, 41, 43, 41, 40, 40,
    23, 23, 22, 23, 22, 22, 23, 22, 30, 30, 22, 22, 18, 20, 22, 22,
    11, 26, 11, 26, 30, 30, 14, 14, 14, 14, 21, 13, 22, 22, 21, 11]

def coverA (x : Fin 64) : Fin 64 := Fin.ofNat 64 (coverAArr.getD x.val 0)
def coverB (x : Fin 64) : Fin 64 := Fin.ofNat 64 (coverBArr.getD x.val 0)

lemma petEdge_distinct : ∀ k₁ k₂ : Fin 15,
    ((petEdge k₁).1 = (petEdge k₂).1 ∧ (petEdge k₁).2 = (petEdge k₂).2) ∨
    ((petEdge k₁).1 = (petEdge k₂).2 ∧ (petEdge k₁).2 = (petEdge k₂).1) → k₁ = k₂ := by
  decide

lemma petEdge_deg : ∀ v : Fin 10,
    (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = v ∨ (petEdge k).2 = v).card = 3 := by
  decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma pet_cyc_even : ∀ x : Fin 64, ∀ v : Fin 10,
    (Finset.univ.filter fun k : Fin 15 =>
      (cycMask x).testBit k.val = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)).card % 2 = 0 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma pet_cyc_chords : ∀ x : Fin 64, ∀ i : Fin 6,
    (cycMask x).testBit (9 + i.val) = x.val.testBit i.val := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma pet_cover_ok : ∀ x : Fin 64, x.val ≠ 0 → ∀ k : Fin 15,
    (cycMask x).testBit k.val = true ∨
    (cycMask (coverA x)).testBit k.val = true ∨
    (cycMask (coverB x)).testBit k.val = true := by
  decide +kernel

lemma testBit_six : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ i : Fin 6,
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
     (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)).testBit i.val =
    match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 := by
  decide +kernel

lemma pet_cyc_zero : ∀ k : Fin 15, (cycMask 0).testBit k.val = false := by decide

lemma pet_inc_4 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 4 ∨ (petEdge k).2 = 4) = {3, 9, 10} := by decide
lemma pet_inc_5 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 5 ∨ (petEdge k).2 = 5) = {4, 11, 12} := by decide
lemma pet_inc_6 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 6 ∨ (petEdge k).2 = 6) = {5, 9, 13} := by decide
lemma pet_inc_7 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 7 ∨ (petEdge k).2 = 7) = {6, 11, 14} := by decide
lemma pet_inc_8 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 8 ∨ (petEdge k).2 = 8) = {7, 10, 14} := by decide
lemma pet_inc_9 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 9 ∨ (petEdge k).2 = 9) = {8, 12, 13} := by decide
lemma pet_inc_1 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 1 ∨ (petEdge k).2 = 1) = {0, 3, 4} := by decide
lemma pet_inc_2 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 2 ∨ (petEdge k).2 = 2) = {1, 5, 6} := by decide
lemma pet_inc_3 : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = 3 ∨ (petEdge k).2 = 3) = {2, 7, 8} := by decide

lemma peel_triple {g : Fin 15 → Bool} {v : Fin 10} {a b c : Fin 15}
    (hinc : (Finset.univ.filter fun k : Fin 15 => (petEdge k).1 = v ∨ (petEdge k).2 = v) = {a, b, c})
    (hb : g b = false) (hc : g c = false)
    (heven : (Finset.univ.filter fun k : Fin 15 =>
      g k = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)).card % 2 = 0) :
    g a = false := by
  have hfilt : (Finset.univ.filter fun k : Fin 15 =>
      g k = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)) =
      ({a, b, c} : Finset (Fin 15)).filter (fun k => g k = true) := by
    rw [← hinc]; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hfilt] at heven
  cases ha : g a
  · rfl
  · exfalso
    have hsing : (({a, b, c} : Finset (Fin 15)).filter fun k => g k = true) = {a} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hk⟩
        · rfl
        · rw [hb] at hk; cases hk
        · rw [hc] at hk; cases hk
      · rintro rfl; exact ⟨Or.inl rfl, ha⟩
    rw [hsing, Finset.card_singleton] at heven
    omega

/-- Any even indicator function on `petEdge` equals `cycMask x` for its 6 chord bits `x`. -/
lemma pet_even_eq_cycMask (f : Fin 15 → Bool)
    (heven : ∀ v : Fin 10, (Finset.univ.filter fun k : Fin 15 =>
      f k = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)).card % 2 = 0) :
    ∃ x : Fin 64, ∀ k : Fin 15, f k = (cycMask x).testBit k.val := by
  let xNat : ℕ :=
    (if f 9 then 1 else 0) + (if f 10 then 2 else 0) + (if f 11 then 4 else 0) +
    (if f 12 then 8 else 0) + (if f 13 then 16 else 0) + (if f 14 then 32 else 0)
  have hxlt : xNat < 64 := by dsimp only [xNat]; split_ifs <;> omega
  let x : Fin 64 := ⟨xNat, hxlt⟩
  let g : Fin 15 → Bool := fun k => xor (f k) ((cycMask x).testBit k.val)
  have hxbit : ∀ i : Fin 6, x.val.testBit i.val = f ⟨9 + i.val, by omega⟩ := by
    intro i
    change xNat.testBit i.val = f ⟨9 + i.val, by omega⟩
    dsimp only [xNat]
    rw [testBit_six]
    fin_cases i <;> rfl
  have hg_chord : ∀ i : Fin 6, g ⟨9 + i.val, by omega⟩ = false := by
    intro i
    dsimp only [g]
    rw [pet_cyc_chords x i, hxbit i]
    cases f ⟨9 + i.val, by omega⟩ <;> rfl
  have hg9  : g 9  = false := hg_chord 0
  have hg10 : g 10 = false := hg_chord 1
  have hg11 : g 11 = false := hg_chord 2
  have hg12 : g 12 = false := hg_chord 3
  have hg13 : g 13 = false := hg_chord 4
  have hg14 : g 14 = false := hg_chord 5
  have hg_even : ∀ v : Fin 10, (Finset.univ.filter fun k : Fin 15 =>
      g k = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)).card % 2 = 0 := by
    intro v
    let P := Finset.univ.filter fun k : Fin 15 => f k = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)
    let Q := Finset.univ.filter fun k : Fin 15 => (cycMask x).testBit k.val = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)
    have hG : (Finset.univ.filter fun k : Fin 15 =>
        g k = true ∧ ((petEdge k).1 = v ∨ (petEdge k).2 = v)) = (P ∪ Q) \ (P ∩ Q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_inter, P, Q, g]
      cases f k <;> cases (cycMask x).testBit k.val <;> simp <;> tauto
    rw [hG, Finset.card_sdiff_of_subset Finset.inter_subset_union]
    have hu := Finset.card_union_add_card_inter P Q
    have hP := heven v
    have hQ := pet_cyc_even x v
    change P.card % 2 = 0 at hP
    change Q.card % 2 = 0 at hQ
    have hle1 := Finset.card_le_card (Finset.inter_subset_left : P ∩ Q ⊆ P)
    have hle2 := Finset.card_le_card (Finset.inter_subset_right : P ∩ Q ⊆ Q)
    omega
  have hg3 : g 3 = false := peel_triple pet_inc_4 hg9 hg10 (hg_even 4)
  have hg4 : g 4 = false := peel_triple pet_inc_5 hg11 hg12 (hg_even 5)
  have hg5 : g 5 = false := peel_triple pet_inc_6 hg9 hg13 (hg_even 6)
  have hg6 : g 6 = false := peel_triple pet_inc_7 hg11 hg14 (hg_even 7)
  have hg7 : g 7 = false := peel_triple pet_inc_8 hg10 hg14 (hg_even 8)
  have hg8 : g 8 = false := peel_triple pet_inc_9 hg12 hg13 (hg_even 9)
  have hg0 : g 0 = false := peel_triple pet_inc_1 hg3 hg4 (hg_even 1)
  have hg1 : g 1 = false := peel_triple pet_inc_2 hg5 hg6 (hg_even 2)
  have hg2 : g 2 = false := peel_triple pet_inc_3 hg7 hg8 (hg_even 3)
  refine ⟨x, fun k => ?_⟩
  have hgk : g k = false := by
    fin_cases k
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
    · exact hg6
    · exact hg7
    · exact hg8
    · exact hg9
    · exact hg10
    · exact hg11
    · exact hg12
    · exact hg13
    · exact hg14
  dsimp only [g] at hgk
  cases h1 : f k <;> cases h2 : (cycMask x).testBit k.val <;> simp [h1, h2] at hgk ⊢

end OpgStrong5CDC

theorem OMA.solution : OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R1.H1 := by
  classical
  intro V E _ _ _ _ ends hcard10 hloop hcubic hbr C hC hno
  exfalso
  have hex : ∀ e : E, ∃ pq : V × V, s(pq.1, pq.2) = ends e := fun e =>
    (ends e).inductionOn (fun a b => ⟨(a, b), rfl⟩)
  choose ep hep using hex
  let s : E → V := fun e => (ep e).1
  let t : E → V := fun e => (ep e).2
  have hends_eq : ∀ e, ends e = s(s e, t e) := fun e => (hep e).symm
  have hmem_iff : ∀ v e, v ∈ ends e ↔ s e = v ∨ t e = v := fun v e => by
    rw [hends_eq e, Sym2.mem_iff]; exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
      fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  have hloopless : ∀ e, s e ≠ t e := fun e h => hloop e (by rw [hends_eq e, Sym2.mk_isDiag_iff]; exact h)
  have hcubic' : ∀ v, (Finset.univ.filter fun e : E => s e = v ∨ t e = v).card = 3 := fun v => by
    have heq : (Finset.univ.filter fun e : E => s e = v ∨ t e = v) =
        (Finset.univ.filter fun e : E => v ∈ ends e) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
    rw [heq]; exact hcubic v
  have hno1 : ∀ S : Finset V,
      (Finset.univ.filter fun e : E => (s e ∈ S ∧ t e ∉ S) ∨ (t e ∈ S ∧ s e ∉ S)).card ≠ 1 := by
    intro S h1
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hem : e ∈ Finset.univ.filter fun e : E => (s e ∈ S ∧ t e ∉ S) ∨ (t e ∈ S ∧ s e ∉ S) := by
      rw [he]; exact Finset.mem_singleton_self e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hem
    have hwalk := hbr e (s e) (t e) (hends_eq e)
    have hstay : ∀ u w,
        Relation.ReflTransGen (fun a b => ∃ e', e' ≠ e ∧ ends e' = s(a, b)) u w → (u ∈ S ↔ w ∈ S) := by
      intro u w hr
      induction hr with
      | refl => rfl
      | tail _ hstep ih =>
        rw [ih]
        obtain ⟨e', he'ne, he'ends⟩ := hstep
        have he'not : e' ∉ Finset.univ.filter fun d : E => (s d ∈ S ∧ t d ∉ S) ∨ (t d ∈ S ∧ s d ∉ S) := by
          rw [he, Finset.mem_singleton]; exact he'ne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'not
        rw [hends_eq e'] at he'ends
        rcases Sym2.eq_iff.mp he'ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at he'not <;> tauto
    have hst := hstay (s e) (t e) hwalk
    tauto
  let M : OpgStrong5CDC.MGraph :=
    { V := V, E := E, src := s, tgt := t, loopless := hloopless, cubic := hcubic', no1cut := hno1 }
  rcases OpgStrong5CDC.small_cubic_colorable_or_girth5 (Fintype.card V) hcard10 M rfl with
    ⟨c, hc⟩ | ⟨h10, hMsimp, hno3, hno4⟩
  · -- Case 1: 3-edge-colorable -> two even sets A = {c ≠ 2}, B = {c ≠ 1} cover all edges!
    have huniq : ∀ (v : V) (k : Fin 3), ∃! e : E, v ∈ ends e ∧ c e = k := by
      intro v k
      let inc : Finset E := Finset.univ.filter fun e => v ∈ ends e
      have hinj : Set.InjOn c (inc : Set E) := fun e₁ h1 e₂ h2 hceq => by
        by_contra hne
        exact hc e₁ e₂ hne ⟨v, (hmem_iff v e₁).mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
          (hmem_iff v e₂).mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2⟩ hceq
      have himg : inc.image c = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcubic v]; decide)
      have hk : k ∈ inc.image c := by rw [himg]; exact Finset.mem_univ k
      obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hk
      refine ⟨e, ⟨(Finset.mem_filter.mp he).2, hce⟩, ?_⟩
      rintro e' ⟨he', hce'⟩
      exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'⟩))
        (Finset.mem_coe.mpr he) (hce'.trans hce.symm)
    have hcard_ne : ∀ k : Fin 3, IsEven ends (Finset.univ.filter fun e => c e ≠ k) := by
      intro k v
      obtain ⟨e₀, ⟨he0_inc, he0_c⟩, he0_u⟩ := huniq v k
      have hset : ((Finset.univ.filter fun e => c e ≠ k).filter fun e => v ∈ ends e) =
          (Finset.univ.filter fun e => v ∈ ends e) \ {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hck, hve⟩; exact ⟨hve, fun h => hck (h ▸ he0_c)⟩
        · rintro ⟨hve, hne⟩; exact ⟨fun hck => hne (he0_u e ⟨hve, hck⟩), hve⟩
      have hsub : ({e₀} : Finset E) ⊆ Finset.univ.filter fun e => v ∈ ends e := by
        intro e he; simp only [Finset.mem_singleton] at he; subst he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0_inc⟩
      rw [hset, Finset.card_sdiff_of_subset hsub, hcubic v, Finset.card_singleton]
      exact ⟨1, rfl⟩
    let A : Finset E := Finset.univ.filter fun e => c e ≠ 2
    let B : Finset E := Finset.univ.filter fun e => c e ≠ 1
    obtain ⟨e, _, heA, heB⟩ := hno A B (hcard_ne 2) (hcard_ne 1)
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at heA heB
    rw [heA] at heB
    exact absurd heB (by decide)
  · -- Case 2: Petersen graph! Transport C, look up covering pair (A, B), contradict hno.
    obtain ⟨vmap, hvadj⟩ := OpgStrong5CDC.girth5_10_petersen_iso M h10 hMsimp hno3 hno4
    choose emap hemap using hvadj
    have hemap_inj : Function.Injective emap := by
      intro k₁ k₂ hEq
      have h1 := hemap k₁
      have h2 := hEq ▸ hemap k₂
      have heq_pairs : ((OpgStrong5CDC.petEdge k₁).1 = (OpgStrong5CDC.petEdge k₂).1 ∧
                        (OpgStrong5CDC.petEdge k₁).2 = (OpgStrong5CDC.petEdge k₂).2) ∨
                       ((OpgStrong5CDC.petEdge k₁).1 = (OpgStrong5CDC.petEdge k₂).2 ∧
                        (OpgStrong5CDC.petEdge k₁).2 = (OpgStrong5CDC.petEdge k₂).1) := by
        rcases h1 with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases h2 with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
        · exact Or.inl ⟨vmap.injective (hs1.symm.trans hs2), vmap.injective (ht1.symm.trans ht2)⟩
        · exact Or.inr ⟨vmap.injective (hs1.symm.trans hs2), vmap.injective (ht1.symm.trans ht2)⟩
        · exact Or.inr ⟨vmap.injective (ht1.symm.trans ht2), vmap.injective (hs1.symm.trans hs2)⟩
        · exact Or.inl ⟨vmap.injective (ht1.symm.trans ht2), vmap.injective (hs1.symm.trans hs2)⟩
      exact OpgStrong5CDC.petEdge_distinct k₁ k₂ heq_pairs
    have hemap_inc : ∀ (i : Fin 10) (k : Fin 15),
        vmap i ∈ ends (emap k) ↔ (OpgStrong5CDC.petEdge k).1 = i ∨ (OpgStrong5CDC.petEdge k).2 = i := by
      intro i k
      rw [hmem_iff]
      rcases hemap k with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · change s (emap k) = _ at hs; change t (emap k) = _ at ht
        rw [hs, ht]; exact ⟨fun h => h.elim (fun h => Or.inl (vmap.injective h)) (fun h => Or.inr (vmap.injective h)),
          fun h => h.elim (fun h => Or.inl (congrArg vmap h)) (fun h => Or.inr (congrArg vmap h))⟩
      · change s (emap k) = _ at hs; change t (emap k) = _ at ht
        rw [hs, ht]; exact ⟨fun h => h.elim (fun h => Or.inr (vmap.injective h)) (fun h => Or.inl (vmap.injective h)),
          fun h => h.elim (fun h => Or.inr (congrArg vmap h)) (fun h => Or.inl (congrArg vmap h))⟩
    have hemap_surj : Function.Surjective emap := by
      intro e
      let i : Fin 10 := vmap.symm (s e)
      have hsub : ((Finset.univ.filter fun k : Fin 15 =>
          (OpgStrong5CDC.petEdge k).1 = i ∨ (OpgStrong5CDC.petEdge k).2 = i).image emap) ⊆
          (Finset.univ.filter fun d : E => vmap i ∈ ends d) := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hemap_inc i k).mpr (Finset.mem_filter.mp hk).2⟩
      have hcard_eq : ((Finset.univ.filter fun k : Fin 15 =>
          (OpgStrong5CDC.petEdge k).1 = i ∨ (OpgStrong5CDC.petEdge k).2 = i).image emap).card =
          (Finset.univ.filter fun d : E => vmap i ∈ ends d).card := by
        rw [Finset.card_image_of_injective _ hemap_inj, OpgStrong5CDC.petEdge_deg i, hcubic (vmap i)]
      have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have he_mem : e ∈ Finset.univ.filter fun d : E => vmap i ∈ ends d := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _ e).mpr (Or.inl ?_)⟩
        simp [i]
      rw [← heq_set] at he_mem
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he_mem
      exact ⟨k, rfl⟩
    let eEquiv : Fin 15 ≃ E := Equiv.ofBijective emap ⟨hemap_inj, hemap_surj⟩
    have heEquiv_apply : ∀ k, eEquiv k = emap k := fun _ => rfl
    let fC : Fin 15 → Bool := fun k => decide (eEquiv k ∈ C)
    have hfC_even : ∀ i : Fin 10, (Finset.univ.filter fun k : Fin 15 =>
        fC k = true ∧ ((OpgStrong5CDC.petEdge k).1 = i ∨ (OpgStrong5CDC.petEdge k).2 = i)).card % 2 = 0 := by
      intro i
      have hbij : (Finset.univ.filter fun k : Fin 15 =>
          fC k = true ∧ ((OpgStrong5CDC.petEdge k).1 = i ∨ (OpgStrong5CDC.petEdge k).2 = i)).card =
          (C.filter fun e => vmap i ∈ ends e).card := by
        refine Finset.card_bij (fun k _ => eEquiv k) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fC, decide_eq_true_eq] at hk
          exact Finset.mem_filter.mpr ⟨hk.1, (hemap_inc i k).mpr hk.2⟩
        · intro k₁ _ k₂ _ h; exact eEquiv.injective h
        · intro e he
          obtain ⟨heC, hve⟩ := Finset.mem_filter.mp he
          refine ⟨eEquiv.symm e, ?_, eEquiv.apply_symm_apply e⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fC, decide_eq_true_eq,
            Equiv.apply_symm_apply]
          exact ⟨heC, (hemap_inc i (eEquiv.symm e)).mp (by rwa [← heEquiv_apply, Equiv.apply_symm_apply])⟩
      rw [hbij]
      exact Nat.even_iff.mp (hC.2.1 (vmap i))
    obtain ⟨x, hx⟩ := OpgStrong5CDC.pet_even_eq_cycMask fC hfC_even
    have hx_ne : x.val ≠ 0 := by
      intro hx0
      have hx_eq0 : x = 0 := Fin.ext hx0
      obtain ⟨e₀, he₀⟩ := hC.1
      have h1 : fC (eEquiv.symm e₀) = true := by
        simp [fC, he₀]
      rw [hx, hx_eq0, OpgStrong5CDC.pet_cyc_zero] at h1
      cases h1
    let setOfMask (y : Fin 64) : Finset E :=
      Finset.univ.filter fun e => (OpgStrong5CDC.cycMask y).testBit (eEquiv.symm e).val = true
    have hmask_even : ∀ y : Fin 64, IsEven ends (setOfMask y) := by
      intro y v
      let i := vmap.symm v
      have hvi : vmap i = v := vmap.apply_symm_apply v
      rw [← hvi]
      have hbij : ((setOfMask y).filter fun e => vmap i ∈ ends e).card =
          (Finset.univ.filter fun k : Fin 15 =>
            (OpgStrong5CDC.cycMask y).testBit k.val = true ∧
            ((OpgStrong5CDC.petEdge k).1 = i ∨ (OpgStrong5CDC.petEdge k).2 = i)).card := by
        refine Finset.card_bij (fun e _ => eEquiv.symm e) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, setOfMask, Finset.mem_univ, true_and] at he ⊢
          have he2 : vmap i ∈ ends e := he.2
          exact ⟨he.1, (hemap_inc i (eEquiv.symm e)).mp (by rwa [← heEquiv_apply, Equiv.apply_symm_apply])⟩
        · intro e₁ _ e₂ _ h; exact eEquiv.symm.injective h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨eEquiv k, ?_, eEquiv.symm_apply_apply k⟩
          simp only [Finset.mem_filter, setOfMask, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hk.1, (hemap_inc i k).mpr hk.2⟩
      rw [hbij]
      exact Nat.even_iff.mpr (OpgStrong5CDC.pet_cyc_even y i)
    let A := setOfMask (OpgStrong5CDC.coverA x)
    let B := setOfMask (OpgStrong5CDC.coverB x)
    obtain ⟨e, heC, heA, heB⟩ := hno A B (hmask_even _) (hmask_even _)
    have hcov := OpgStrong5CDC.pet_cover_ok x hx_ne (eEquiv.symm e)
    rcases hcov with h1 | h2 | h3
    · have hf : fC (eEquiv.symm e) = true := by rw [hx]; exact h1
      simp only [fC, decide_eq_true_eq, Equiv.apply_symm_apply] at hf
      exact heC hf
    · exact heA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · exact heB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
