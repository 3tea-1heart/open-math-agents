import OMAStatements.S_arxiv_2208_02726_c2
import Mathlib

namespace OMA.P_arxiv_2208_02726_c2
open OMA.S_arxiv_2208_02726_c2

lemma fits_iff {p n : ℕ} [Fact p.Prime] (V : Finset (Fin n → ZMod p)) (T) (S : Finset (Fin n)) :
    Fits V T S ↔ ∀ u ∈ V, ∀ v ∈ V, (∀ i ∈ S, u i = v i) → T u = T v := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩ u hu v hv huv
    rw [← h u hu, ← h v hv]
    exact MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => huv i (hf hi)) rfl
  · intro h
    let g : (S → ZMod p) → ZMod p := fun y =>
      if hy : ∃ v ∈ V, ∀ i : S, v i = y i then T hy.choose else 0
    have hs : g ∈ (MvPolynomial.restrictDegree S (ZMod p) (Fintype.card (ZMod p) - 1)).map
        (MvPolynomial.evalₗ (ZMod p) S) := by
      rw [MvPolynomial.map_restrict_dom_evalₗ]; trivial
    obtain ⟨q, -, hq⟩ := hs
    refine ⟨MvPolynomial.rename Subtype.val q, ?_, ?_⟩
    · intro i hi
      have := MvPolynomial.vars_rename (Subtype.val : S → Fin n) q hi
      simp only [Finset.mem_image] at this
      obtain ⟨a, -, rfl⟩ := this
      exact a.2
    · intro v hv
      rw [MvPolynomial.eval_rename]
      have e := congrFun hq (v ∘ Subtype.val)
      rw [MvPolynomial.evalₗ_apply] at e
      rw [e]
      have hy : ∃ w ∈ V, ∀ i : S, w i = (v ∘ Subtype.val) i := ⟨v, hv, fun i => rfl⟩
      simp only [g, dif_pos hy]
      exact h _ hy.choose_spec.1 v hv (fun i hi => hy.choose_spec.2 ⟨i, hi⟩)

lemma fits_mono {p n : ℕ} [Fact p.Prime] {V : Finset (Fin n → ZMod p)} {T} {S S' : Finset (Fin n)}
    (h : Fits V T S) (hS : S ⊆ S') : Fits V T S' := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf.trans hS, h⟩

lemma exists_minset {p n : ℕ} [Fact p.Prime] {V : Finset (Fin n → ZMod p)} {T}
    (S : Finset (Fin n)) (h : Fits V T S) : ∃ S' ⊆ S, IsMinset V T S' := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hm : ∃ S' : Finset (Fin n), S' ⊂ S ∧ Fits V T S'
    · obtain ⟨S', h1, h2⟩ := hm
      obtain ⟨S'', h3, h4⟩ := ih S' h1 h2
      exact ⟨S'', h3.trans h1.subset, h4⟩
    · push Not at hm
      exact ⟨S, subset_rfl, h, hm⟩

lemma backward {p n : ℕ} [Fact p.Prime] (V : Finset (Fin n → ZMod p))
    (h : ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (Step V u v) u v)
    (T : (Fin n → ZMod p) → ZMod p) : ∃! S : Finset (Fin n), IsMinset V T S := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun i =>
    ∃ a ∈ V, ∃ b ∈ V, (∀ j, j ≠ i → a j = b j) ∧ T a ≠ T b
  have hle : ∀ S, Fits V T S → R ⊆ S := by
    intro S hS i hi
    obtain ⟨-, a, ha, b, hb, hab, hT⟩ := Finset.mem_filter.1 hi
    by_contra hiS
    exact hT ((fits_iff V T S).1 hS a ha b hb fun j hj => hab j (by rintro rfl; exact hiS hj))
  have hR : Fits V T R := by
    rw [fits_iff]
    intro u hu v hv huv
    have key : ∀ w, Relation.ReflTransGen (Step V u v) u w → T u = T w := by
      intro w hw
      induction hw with
      | refl => rfl
      | tail _ hs ih =>
        obtain ⟨ha, hb, i, hi, -, hj⟩ := hs
        rw [ih]
        by_contra hT
        exact hi (huv i (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, ha, _, hb, hj, hT⟩))
    exact key v (h u hu v hv)
  refine ⟨R, ⟨hR, fun S' hS' hf => hS'.2 (hle S' hf)⟩, ?_⟩
  intro S hS
  by_contra hne
  exact hS.2 R (lt_of_le_of_ne (hle S hS.1) (Ne.symm hne)) hR

lemma forward {p n : ℕ} [Fact p.Prime] (V : Finset (Fin n → ZMod p))
    (h : ∀ T : (Fin n → ZMod p) → ZMod p, ∃! S : Finset (Fin n), IsMinset V T S) :
    ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (Step V u v) u v := by
  classical
  intro u hu v hv
  by_contra hno
  let T : (Fin n → ZMod p) → ZMod p := fun x =>
    if Relation.ReflTransGen (Step V u v) u x then 1 else 0
  have hTu : T u = 1 := if_pos Relation.ReflTransGen.refl
  have hTv : T v = 0 := if_neg hno
  obtain ⟨S, hS, huniq⟩ := h T
  have hex : ∃ i ∈ S, u i ≠ v i := by
    by_contra hc
    push Not at hc
    have := (fits_iff V T S).1 hS.1 u hu v hv hc
    rw [hTu, hTv] at this
    exact one_ne_zero this
  obtain ⟨i, hiS, hi⟩ := hex
  have hnf : ¬ Fits V T (Finset.univ.erase i) := by
    intro hf
    obtain ⟨S', h1, h2⟩ := exists_minset _ hf
    have e : S' = S := huniq S' h2
    exact Finset.notMem_erase i _ (h1 (e ▸ hiS))
  apply hnf
  rw [fits_iff]
  intro a ha b hb hab
  have hab' : ∀ j, j ≠ i → a j = b j := fun j hj => hab j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  by_cases he : a i = b i
  · have : a = b := by
      funext j
      by_cases hj : j = i
      · rw [hj, he]
      · exact hab' j hj
    rw [this]
  · have s1 : Step V u v a b := ⟨ha, hb, i, hi, he, hab'⟩
    have s2 : Step V u v b a := ⟨hb, ha, i, hi, Ne.symm he, fun j hj => (hab' j hj).symm⟩
    have hiff : Relation.ReflTransGen (Step V u v) u a ↔ Relation.ReflTransGen (Step V u v) u b :=
      ⟨fun q => q.tail s1, fun q => q.tail s2⟩
    simp only [T, hiff]

end OMA.P_arxiv_2208_02726_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726_c2.main := by
  intro p _ n V
  exact ⟨OMA.P_arxiv_2208_02726_c2.forward V, OMA.P_arxiv_2208_02726_c2.backward V⟩
