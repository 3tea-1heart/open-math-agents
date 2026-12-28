import OMAReductions.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex
/-
For a triangle a → b → c → a, follow paths from a and b with all other
vertices outside the triangle. Each region misses its own source on exit.
Their intersection would have internal minimum outdegree one. The disjoint
regions then give two sets of internal minimum outdegree one meeting only at a.
-/
open OMA.S_opg_hoand_reed_conjecture Finset

theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ _ loop deg _ meet tri asym _
  classical
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  have nab : a ≠ b := fun e => loop b (e ▸ ab)
  have nbc : b ≠ c := fun e => loop c (e ▸ bc)
  have nca : c ≠ a := fun e => loop a (e ▸ ca)
  let core (S : Set V) := ∀ u ∈ S, ∃ v ∈ S, G.Adj u v
  have clash (S T : Set V) (hS : S.Nonempty) (hT : T.Nonempty)
      (cs : core S) (ct : core T) (z : V) (hz : ∀ v ∈ S, v ∈ T → v = z) : False := by
    have low (U : Set V) (hu : core U) (v : V) (hv : v ∈ U.toFinset) :
        1 ≤ (U.toFinset.filter fun w => G.Adj v w).card := by
      obtain ⟨w,hw,e⟩ := hu v (Set.mem_toFinset.mp hv)
      exact card_pos.mpr ⟨w,mem_filter.mpr ⟨Set.mem_toFinset.mpr hw,e⟩⟩
    have hi := meet S.toFinset T.toFinset 1 1 (by simpa) (by simpa)
      (by decide) (by decide) rfl (low S cs) (low T ct)
    rw [Set.coe_toFinset,Set.coe_toFinset] at hi
    have sub : S ∩ T ⊆ {z} := fun v h => hz v h.1 h.2
    have hu := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at hu
    omega
  have other (u d : V) : ∃ v, G.Adj u v ∧ v ≠ d := by
    by_contra! h
    have low := deg u
    unfold outdegree at low
    have sub : (univ.filter fun w => G.Adj u w) ⊆ {d} :=
      fun w hw => mem_singleton.mpr (h w (mem_filter.mp hw).2)
    have ub := card_le_card sub
    rw [card_singleton] at ub
    omega
  let D : Set V := {a,b,c}
  have cd : core D := by
    intro u hu
    simp [D] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨b,by simp [D],ab⟩
    · exact ⟨c,by simp [D],bc⟩
    · exact ⟨a,by simp [D],ca⟩
  let R (s : V) : Set V := {v | v ∉ D ∧ ∃ S : Set V, s ∈ S ∧
    (∀ u ∈ S, u ∈ D → u = s) ∧ (∀ u ∈ S, u ≠ v → ∃ w ∈ S, G.Adj u w)}
  have extR {s u v : V} (hu : u = s ∨ u ∈ R s) (e : G.Adj u v)
      (hv : v ∉ D) : v ∈ R s := by
    refine ⟨hv,?_⟩
    rcases hu with rfl|⟨_,S,hs,hd,step⟩
    · refine ⟨{u,v},by simp,?_,?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind
      · intro w hw h
        simp at hw
        exact ⟨v,by simp,by grind⟩
    · refine ⟨insert v S,by simp [hs],?_,?_⟩
      · intro w hw wd
        exact hd w ((Set.mem_insert_iff.mp hw).resolve_left (by grind)) wd
      · intro w hw ne
        have ws := (Set.mem_insert_iff.mp hw).resolve_left ne
        by_cases eq : w = u
        · exact ⟨v,by simp,eq.symm ▸ e⟩
        obtain ⟨z,hz,wz⟩ := step w ws eq
        exact ⟨z,Set.mem_insert_of_mem _ hz,wz⟩
  have back {s v : V} (hv : v ∈ R s) : ¬ G.Adj v s := by
    obtain ⟨_,S,hs,hd,step⟩ := hv
    intro e
    apply clash S D ⟨s,hs⟩ ⟨a,by simp [D]⟩ _ cd s hd
    intro u h
    by_cases eq : u = v
    · exact ⟨s,hs,eq.symm ▸ e⟩
    exact step u h eq
  have sep (u : V) (ha : u ∈ R a) (hb : u ∈ R b) : False := by
    apply clash (R a ∩ R b) D ⟨u,ha,hb⟩ ⟨a,by simp [D]⟩ _ cd a
    · exact fun v hv hd => (hv.1.1 hd).elim
    · intro v hv
      obtain ⟨w,e,ne⟩ := other v c
      have wa := back hv.1
      have wb := back hv.2
      have wd : w ∉ D := by simp [D]; grind
      exact ⟨w,⟨extR (.inr hv.1) e wd,extR (.inr hv.2) e wd⟩,e⟩
  have side (s t d : V) (eq : D = {s,t,d}) (ts : G.Adj t s) :
      core (insert t (insert s (R s))) := by
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact ⟨s,by simp,ts⟩
    have hu := Set.mem_insert_iff.mp hv
    obtain ⟨w,e,ne⟩ := other v d
    by_cases wd : w ∈ D
    · rw [eq] at wd
      simp at wd
      exact ⟨w,by simp; grind,e⟩
    exact ⟨w,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (extR hu e wd)),e⟩
  exfalso
  apply clash _ _ ⟨a,by simp⟩ ⟨a,by simp⟩
    (side a c b (by ext; simp [D]; tauto) ca)
    (side b a c (by ext; simp [D]; tauto) ab) a
  intro v ha hb
  have h1 : c ∉ R b := fun h => h.1 (by simp [D])
  have h2 : b ∉ R a := fun h => h.1 (by simp [D])
  simp only [Set.mem_insert_iff] at ha hb
  grind
