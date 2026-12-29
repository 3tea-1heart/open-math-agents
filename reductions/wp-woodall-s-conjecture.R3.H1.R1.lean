import OMAReductions.R_wp_woodall_s_conjecture_R3

-- Credit: @qixingyiguan
/-!
A minimal obstruction to polychromatic coloring has incomparable traces
on every cut. Maximize the number of colors on a single omitted cut.
Recoloring either copy of a duplicate color must break some other cut,
which therefore contains that copy but not its mate.
-/
open OMA.S_wp_woodall_s_conjecture
namespace OMA.R_wp_woodall_s_conjecture_R3_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    0 < k → k % 2 = 0 →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    ∀ F : Finset (Finset (V × V)),
      (∀ D ∈ F, ∃ S, IsDicutSet E S ∧ dicutEdges E S = D) →
      (∀ D ∈ F, ∃ e ∈ D, ∃ f ∈ D,
        (∃ A ∈ F.erase D, e ∈ A ∧ f ∉ A) ∧ (∃ B ∈ F.erase D, f ∈ B ∧ e ∉ B)) →
      (∀ D ∈ F, ∃ c : V × V → Fin k, ∀ A ∈ F.erase D, ∀ i, i ∈ A.image c) →
      (∀ D ∈ F, D.card = k) →
      ∃ c : V × V → Fin k, ∀ A ∈ F, ∀ i, i ∈ A.image c

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    0 < k → k % 2 = 0 →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    ∀ F : Finset (Finset (V × V)),
      (∀ D ∈ F, ∃ S, IsDicutSet E S ∧ dicutEdges E S = D) →
      (∀ D ∈ F, ∃ e ∈ D, ∃ f ∈ D,
        (∃ A ∈ F.erase D, e ∈ A ∧ f ∉ A) ∧ (∃ B ∈ F.erase D, f ∈ B ∧ e ∉ B)) →
      (∀ D ∈ F, ∃ c : V × V → Fin k, ∀ A ∈ F.erase D, ∀ i, i ∈ A.image c) →
      (∃ D ∈ F, k < D.card) →
      ∃ c : V × V → Fin k, ∀ A ∈ F, ∀ i, i ∈ A.image c

lemma trace {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (F : Finset (Finset α)) (D : Finset α) (size : k ≤ D.card)
    (bad : ¬ ∃ c : α → Fin k, ∀ A ∈ F, ∀ i, i ∈ A.image c)
    (ok : ∃ c : α → Fin k, ∀ A ∈ F.erase D, ∀ i, i ∈ A.image c) :
    ∃ e ∈ D, ∃ f ∈ D,
      (∃ A ∈ F.erase D, e ∈ A ∧ f ∉ A) ∧ (∃ B ∈ F.erase D, f ∈ B ∧ e ∉ B) := by
  classical
  let pool := Finset.univ.filter fun c : α → Fin k =>
    ∀ A ∈ F.erase D, ∀ i, i ∈ A.image c
  obtain ⟨c₀,h₀⟩ := ok
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image pool (fun c => (D.image c).card)
    ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩⟩
  have rest := (Finset.mem_filter.mp hc).2
  have absent : ∃ i, i ∉ D.image c := by
    by_contra! all
    apply bad
    refine ⟨c,fun A ha => ?_⟩
    by_cases eq : A = D
    · exact eq.symm ▸ all
    · exact rest A (Finset.mem_erase.mpr ⟨eq,ha⟩)
  obtain ⟨i,hi⟩ := absent
  have lt : (D.image c).card < k := by
    have sub := (Finset.ssubset_iff_of_subset (Finset.subset_univ (D.image c))).mpr
      ⟨i,Finset.mem_univ _,hi⟩
    simpa using Finset.card_lt_card sub
  have dup : ¬ Set.InjOn c (D : Set α) := by
    intro inj
    rw [Finset.card_image_iff.mpr inj] at lt
    exact (not_lt.mpr size) lt
  unfold Set.InjOn at dup
  push Not at dup
  obtain ⟨e,he,f,hf,eq,ne⟩ := dup
  have block (x y : α) (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) (same : c x = c y) :
      ∃ A ∈ F.erase D, x ∈ A ∧ y ∉ A := by
    by_contra! imp
    let d := fun z => if z = x then i else c z
    have keep (A : Finset α) (h : x ∈ A → y ∈ A) : A.image c ⊆ A.image d := by
      intro j hj
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
      by_cases en : z = x
      · subst z
        exact Finset.mem_image.mpr ⟨y,h hz,by simp [d,hxy.symm,same]⟩
      · exact Finset.mem_image.mpr ⟨z,hz,by simp [d,en]⟩
    have hd : d ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun A hA j => keep A (imp A hA) (rest A hA j)⟩
    have grow : D.image c ⊂ D.image d :=
      (Finset.ssubset_iff_of_subset (keep D (fun _ => hy))).mpr
        ⟨i,Finset.mem_image.mpr ⟨x,hx,by simp [d]⟩,hi⟩
    exact (not_lt.mpr (hmax d hd)) (Finset.card_lt_card grow)
  exact ⟨e,he,f,hf,block e f he hf ne eq,block f e hf he ne.symm eq.symm⟩

theorem main : H1 → H2 → OMA.R_wp_woodall_s_conjecture_R3.H1 := by
  classical
  intro tight loose V _ _ E k even bound
  by_cases hz : k = 0
  · subst k
    exact ⟨fun _ => ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have pos := Nat.pos_of_ne_zero hz
  let cuts := (Finset.univ.filter (IsDicutSet E)).image (dicutEdges E)
  let colorable := fun F : Finset (Finset (V × V)) =>
    ∃ c : V × V → Fin k, ∀ A ∈ F, ∀ i, i ∈ A.image c
  have all : colorable cuts := by
    by_contra bad
    let pool := cuts.powerset.filter (fun F => ¬ colorable F)
    obtain ⟨F,hF,hmin⟩ := Finset.exists_min_image pool Finset.card
      ⟨cuts,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),bad⟩⟩
    obtain ⟨sub,fail⟩ := Finset.mem_filter.mp hF
    have sub' := Finset.mem_powerset.mp sub
    have source (D) (h : D ∈ F) : ∃ S, IsDicutSet E S ∧ dicutEdges E S = D := by
      obtain ⟨S,hs,e⟩ := Finset.mem_image.mp (sub' h)
      exact ⟨S,(Finset.mem_filter.mp hs).2,e⟩
    have size (D) (h : D ∈ F) : k ≤ D.card := by
      obtain ⟨S,hs,rfl⟩ := source D h
      exact bound S hs
    have rest (D) (h : D ∈ F) : colorable (F.erase D) := by
      by_contra no
      have hmem : F.erase D ∈ pool := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub'),no⟩
      exact (not_lt.mpr (hmin _ hmem)) (Finset.card_erase_lt_of_mem h)
    have tr := fun D h => trace F D (size D h) fail (rest D h)
    apply fail
    by_cases h : ∀ D ∈ F, D.card = k
    · exact tight V E k pos even bound F source tr rest h
    · push Not at h
      obtain ⟨D,hd,ne⟩ := h
      exact loose V E k pos even bound F source tr rest ⟨D,hd,lt_of_le_of_ne (size D hd) ne.symm⟩
  obtain ⟨c,hc⟩ := all
  refine ⟨fun i => E.filter (fun e => c e = i), fun i => ⟨Finset.filter_subset _ _,?_⟩, ?_⟩
  · intro S hs
    have hd : dicutEdges E S ∈ cuts :=
      Finset.mem_image.mpr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
    obtain ⟨e,he,h⟩ := Finset.mem_image.mp (hc _ hd i)
    exact ⟨e,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,h⟩,he⟩⟩
  · intro i j ne
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      ne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

end OMA.R_wp_woodall_s_conjecture_R3_H1_R1
