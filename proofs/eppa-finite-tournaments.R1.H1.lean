import OMAReductions.R_eppa_finite_tournaments_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex

open OMA.S_eppa_finite_tournaments

namespace OMA.P_eppa_finite_tournaments_R1_H1
abbrev V := Fin 7

-- The three nonzero squares mod 7 give the Paley tournament.
def arc (i j : V) : Prop := j - i = 1 ∨ j - i = 2 ∨ j - i = 4

instance (i j : V) : Decidable (arc i j) := by unfold arc; infer_instance

def act (m : Fin 3) (b x : V) : V := (2 : V) ^ m.val * x + b

theorem autos : ∀ (m : Fin 3) (b i j : V), arc i j ↔ arc (act m b i) (act m b j) := by
  decide +kernel

def emb (x y : V) (i : Fin 3) : V := if i = 0 then 0 else if i = 1 then x else y

def ok (e : Fin 3 → V) (i j : Fin 3) (u v : Option (Fin 3)) : Prop :=
  ∀ p q, u = some p → v = some q → p ≠ q ∧ (arc (e i) (e j) ↔ arc (e p) (e q))

instance (e : Fin 3 → V) (i j : Fin 3) (u v : Option (Fin 3)) : Decidable (ok e i j u v) := by
  unfold ok
  infer_instance

def hit (e : Fin 3 → V) (m : Fin 3) (b : V) (i : Fin 3) (u : Option (Fin 3)) : Prop :=
  ∀ p, u = some p → act m b (e i) = e p

instance (e : Fin 3 → V) (m : Fin 3) (b : V) (i : Fin 3) (u : Option (Fin 3)) :
    Decidable (hit e m b i u) := by unfold hit; infer_instance

local instance (p : Option (Fin 3) → Prop) [DecidablePred p] : Decidable (∀ i, p i) :=
  decidable_of_iff (p none ∧ ∀ i, p (some i)) (by
    constructor
    · rintro ⟨h, k⟩ (_ | i)
      · exact h
      · exact k i
    · intro h
      exact ⟨h _, fun i => h _⟩)

def extendable (e : Fin 3 → V) : Prop :=
    ∀ u v w : Option (Fin 3), ok e 0 1 u v → ok e 0 2 u w → ok e 1 2 v w →
      ∃ m t, hit e m t 0 u ∧ hit e m t 1 v ∧ hit e m t 2 w

instance (e : Fin 3 → V) : Decidable (extendable e) := by unfold extendable; infer_instance

-- Encode the three unordered pairs by three bits and check the 4^3
-- possible partial maps against the 21 affine automorphisms.
theorem witness : ∀ a b c : Bool, ∃ x y : V,
    (arc 0 x ↔ a) ∧ (arc 0 y ↔ b) ∧ (arc x y ↔ c) ∧
    (∀ i j, emb x y i = emb x y j → i = j) ∧ extendable (emb x y) := by
  decide +kernel

def paley : Tour 7 := ⟨arc, by decide +kernel, by decide +kernel⟩

theorem cancel_act : ∀ (m : Fin 3) (b i j : V), act m b i = act m b j → i = j := by
  decide +kernel

end OMA.P_eppa_finite_tournaments_R1_H1

open OMA.P_eppa_finite_tournaments_R1_H1

theorem OMA.solution : OMA.R_eppa_finite_tournaments_R1.H1 := by
  classical
  intro n hn A
  -- Pad to three slots. A missing vertex has no constraints on its image.
  let l := Fin.castLE hn
  have hl : Function.Injective l := Fin.castLE_injective hn
  let R (i j : Fin 3) := ∃ a b, l a = i ∧ l b = j ∧ A.r a b
  obtain ⟨x,y,h01,h02,h12,he,h⟩ :=
    witness (decide (R 0 1)) (decide (R 0 2)) (decide (R 1 2))
  let e := emb x y
  have inj : Function.Injective e := fun i j => he i j
  have up : ∀ i j, i < j → (arc (e i) (e j) ↔ R i j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact h01.trans decide_eq_true_iff
      | exact h02.trans decide_eq_true_iff
      | exact h12.trans decide_eq_true_iff
  have fw (i j) (ij : i < j) : A.r i j ↔ arc (e (l i)) (e (l j)) := by
    rw [up _ _ (show l i < l j from ij)]
    exact ⟨fun a => ⟨i,j,rfl,rfl,a⟩, by
      rintro ⟨a,b,ha,hb,hab⟩
      rwa [← hl ha, ← hl hb]⟩
  have arcs (i j) : A.r i j ↔ arc (e (l i)) (e (l j)) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact fw _ _ hlt
    · exact iff_of_false (A.irrefl _) (paley.irrefl _)
    · exact (A.total i j hgt.ne').trans ((not_congr (fw _ _ hgt)).trans
        (paley.total _ _ (inj.ne (hl.ne hgt.ne'))).symm)
  refine ⟨7, paley, ⟨e ∘ l, inj.comp hl⟩, arcs, ?_⟩
  intro f hf
  let F := Function.extend l (fun i => (f i).map l) (fun _ => none)
  have val (i) : F (l i) = (f i).map l := hl.extend_apply _ _ i
  have seen (i a) (ha : F i = some a) : ∃ j b, l j = i ∧ l b = a ∧ f j = some b := by
    by_cases hi : ∃ j, l j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [val] at ha
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨j,b,rfl,rfl,hb⟩
    · rw [show F i = none from Function.extend_apply' _ _ _ hi] at ha
      contradiction
  have good (i j) (hij : i ≠ j) : ok e i j (F i) (F j) := by
    intro p q hp hq
    obtain ⟨a,b,rfl,rfl,hab⟩ := seen _ _ hp
    obtain ⟨c,d,rfl,rfl,hcd⟩ := seen _ _ hq
    obtain ⟨eqv,iso⟩ := hf _ _ _ _ hab hcd
    exact ⟨hl.ne (fun heq => hij (congrArg l (eqv.mp heq))),
      (arcs _ _).symm.trans (iso.trans (arcs _ _))⟩
  obtain ⟨m,t,h0,h1,h2⟩ := h (F 0) (F 1) (F 2)
    (good _ _ (by decide)) (good _ _ (by decide)) (good _ _ (by decide))
  have hits (i) : hit e m t i (F i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hi : Function.Injective (act m t) := fun i j => cancel_act m t i j
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi), autos m t, ?_⟩
  intro i a ha
  exact hits (l i) (l a) (by rw [val, ha]; rfl)
