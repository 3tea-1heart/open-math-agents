import OMAStatements.S_reversible_3_states_3_symbols
import Mathlib

-- Reduction reversible-3-states-3-symbols.R2
-- Credit: @TheBeems
-- The table beating a proposed running-time bound may depend on the bound.
-- A finite family still yields a single table with undecidable halting.
namespace OMA.R_reversible_3_states_3_symbols_R2
open OMA.S_reversible_3_states_3_symbols

private theorem common_bound (L : List (List Quint))
    (P : List Quint → (Input → ℕ) → Prop)
    (each : ∀ T ∈ L, ∃ f, Computable f ∧ P T f) :
    ∃ g : Input → ℕ, Computable g ∧
      ∀ T ∈ L, ∃ f, P T f ∧ ∀ c, f c ≤ g c := by
  induction L with
  | nil => exact ⟨fun _ => 0, Computable.const 0, by simp⟩
  | cons T L ih =>
    obtain ⟨f, hf, pf⟩ := each T (by simp)
    obtain ⟨g, hg, pg⟩ := ih (fun U hu => each U (List.mem_cons_of_mem _ hu))
    refine ⟨fun c => f c + g c, Primrec.nat_add.to_comp.comp hf hg, ?_⟩
    intro U hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact ⟨f, pf, fun c => Nat.le_add_right _ _⟩
    · obtain ⟨k, pk, hk⟩ := pg U h
      exact ⟨k, pk, fun c => (hk c).trans (Nat.le_add_left _ _)⟩

-- The clock is total even on invalid and divergent inputs. Its value
-- matters only on valid halting inputs.
def H1 : Prop :=
  ∀ T : List Quint, Deterministic T → Reversible T → Size T 3 3 →
    ComputablePred (fun c : Input => valid 3 3 c ∧ Halts T (start c)) →
    ∃ f : Input → ℕ, Computable f ∧
      ∀ c, valid 3 3 c → Halts T (start c) →
        ∃ a : ℕ → ID, a 0 = start c ∧
          (∀ i < f c, StepR T (a i) (a (i+1))) ∧ ∀ b, ¬ StepR T (a (f c)) b

-- Only a prefix exceeding the proposed bound and separate evidence
-- of eventual halting are needed.
def H2 : Prop :=
  ∃ L : List (List Quint),
    (∀ T ∈ L, Deterministic T ∧ Reversible T ∧ Size T 3 3) ∧
    ∀ g : Input → ℕ, Computable g →
      ∃ T ∈ L, ∃ c, valid 3 3 c ∧ Halts T (start c) ∧
        ∃ a : ℕ → ID, a 0 = start c ∧ ∀ i ≤ g c, StepR T (a i) (a (i+1))

theorem main : H1 → H2 → type_of% @OMA.S_reversible_3_states_3_symbols.main := by
  intro clock family
  obtain ⟨L, specs, beat⟩ := family
  by_contra no
  let P := fun (T : List Quint) (f : Input → ℕ) =>
    ∀ c, valid 3 3 c → Halts T (start c) →
      ∃ a : ℕ → ID, a 0 = start c ∧
        (∀ i < f c, StepR T (a i) (a (i+1))) ∧ ∀ b, ¬ StepR T (a (f c)) b
  have each : ∀ T ∈ L, ∃ f, Computable f ∧ P T f := by
    intro T hT
    obtain ⟨hd, hr, hs⟩ := specs T hT
    apply clock T hd hr hs
    by_contra h
    exact no ⟨T, hd, hr, hs, h⟩
  obtain ⟨g, hg, bounds⟩ := common_bound L P each
  obtain ⟨T,hT,c,hc,halt,b,hb,steps⟩ := beat g hg
  obtain ⟨f, pf, le⟩ := bounds T hT
  obtain ⟨a,ha,path,stop⟩ := pf c hc halt
  have agree : ∀ i ≤ f c, a i = b i := by
    intro i
    induction i with
    | zero => exact fun _ => ha.trans hb.symm
    | succ i ih =>
      intro hi
      have e := ih (by omega)
      have h := steps i (by have := le c; omega)
      rw [← e] at h
      obtain ⟨r,hr,rp,rs,ra⟩ := path i hi
      obtain ⟨s,hs,sp,ss,sb⟩ := h
      have eq := (specs T hT).1 r hr s hs (rp.trans sp.symm) (rs.trans ss.symm)
      subst s
      exact ra.trans sb.symm
  have last := steps (f c) (le c)
  rw [← agree (f c) le_rfl] at last
  exact stop _ last

end OMA.R_reversible_3_states_3_symbols_R2
