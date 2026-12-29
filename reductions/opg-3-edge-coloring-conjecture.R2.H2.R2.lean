import OMAReductions.R_opg_3_edge_coloring_conjecture_R2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

-- Reduction opg-3-edge-coloring-conjecture.R2.H2.R2
-- Credit: @jobiweiss
/-!
Short circuits and a local Kempe switch in the non-Hamiltonian branch.
The signed-flow translation below is from R4. The new argument isolates a
single edge between two edges of the same colour. A Kempe exchange on its
component makes another colour unique on the circuit. This rules out
lengths 2 to 7, including the two residual patterns at length 6.
-/
namespace OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R2
open OMA.S_opg_3_edge_coloring_conjecture

-- Credit: @zxcipo753, R4, PR #284191 (Kempe criterion and flow colouring).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/opg-3-edge-coloring-conjecture.R4.lean (via LTS Wiki)
section Kempe

variable {V E : Type} [DecidableEq V]

private theorem cons_of_inc [Fintype E] (src tgt : E → V) (g : E → ℤ)
    (h : ∀ v, (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * g e) = 0) : IsConservative src tgt g := by
  intro v
  have h1 : (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * g e) =
      (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), g e) -
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), g e := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have := h v
  linarith

private theorem trail [DecidableEq E] (src tgt : E → V) (S : Finset E) (a b : V)
    (par : ∀ v, (∑ e ∈ S, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0))) % 2 = ((if b = v then (1 : ℤ) else 0) - (if a = v then (1 : ℤ) else 0)) % 2) :
    ∃ g : E → ℤ, (∀ e, if e ∈ S then |g e| = 1 else g e = 0) ∧
      ∀ v, (∑ e ∈ S, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * g e) = (if b = v then (1 : ℤ) else 0) - (if a = v then (1 : ℤ) else 0) := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · have pick : ∃ e ∈ S, ∃ k : ℤ, ∃ c d : V, (k = 1 ∨ k = -1) ∧
          ∀ v, (if b = v then (1 : ℤ) else 0) - (if a = v then (1 : ℤ) else 0) = ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) * k + ((if d = v then (1 : ℤ) else 0) - (if c = v then (1 : ℤ) else 0)) := by
        by_cases hab : a = b
        · subst b
          obtain ⟨e, he⟩ := hs
          exact ⟨e, he, 1, tgt e, src e, Or.inl rfl, fun v => by ring⟩
        · have hin : ∃ e ∈ S, src e = a ∨ tgt e = a := by
            by_contra! h
            have hzero : (∑ e ∈ S, ((if tgt e = a then (1 : ℤ) else 0) - (if src e = a then (1 : ℤ) else 0))) = 0 := by
              apply Finset.sum_eq_zero
              intro e he
              simp [(h e he).1, (h e he).2]
            have ha := par a
            simp [hzero, Ne.symm hab] at ha
          obtain ⟨e, he, heq | heq⟩ := hin
          · exact ⟨e, he, 1, tgt e, b, Or.inl rfl, fun v => by rw [heq]; ring⟩
          · exact ⟨e, he, -1, src e, b, Or.inr rfl, fun v => by rw [heq]; ring⟩
      obtain ⟨e, he, k, c, d, hk, step⟩ := pick
      have par' : ∀ v, (∑ x ∈ S.erase e, ((if tgt x = v then (1 : ℤ) else 0) - (if src x = v then (1 : ℤ) else 0))) % 2 = ((if d = v then (1 : ℤ) else 0) - (if c = v then (1 : ℤ) else 0)) % 2 := by
        intro v
        have h := par v
        rw [← Finset.sum_erase_add _ _ he, step v] at h
        rcases hk with rfl | rfl <;> simp only [mul_one, mul_neg] at h <;> omega
      obtain ⟨g, hg, hnet⟩ := ih _ (Finset.erase_ssubset he) c d par'
      let h (x : E) : ℤ := if x = e then k else g x
      refine ⟨h, ?_, ?_⟩
      · intro x
        by_cases hx : x = e
        · subst x
          rcases hk with rfl | rfl <;> simp [h, he]
        · simpa [h, hx] using hg x
      · intro v
        rw [← Finset.sum_erase_add _ _ he]
        have heq : (∑ x ∈ S.erase e, ((if tgt x = v then (1 : ℤ) else 0) - (if src x = v then (1 : ℤ) else 0)) * h x) =
            ∑ x ∈ S.erase e, ((if tgt x = v then (1 : ℤ) else 0) - (if src x = v then (1 : ℤ) else 0)) * g x := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [h, (Finset.mem_erase.mp hx).1]
        rw [heq, hnet, step v]
        simp [h, add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at par ⊢
      have hab : a = b := by
        by_contra h
        have h' := par a
        simp [Ne.symm h] at h'
      subst b
      exact ⟨fun _ => 0, by simp, by simp⟩

/-- Every even edge set carries a conservative `{-1, 0, 1}`-flow supported exactly on it. -/
private theorem orient [Fintype E] [DecidableEq E] (src tgt : E → V) (S : Finset E)
    (heven : ∀ v, (∑ e ∈ S, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0))) % 2 = 0) :
    ∃ g : E → ℤ, IsConservative src tgt g ∧ ∀ e, if e ∈ S then |g e| = 1 else g e = 0 := by
  by_cases hs : S.Nonempty
  · obtain ⟨e, he⟩ := hs
    obtain ⟨g, hg, hb⟩ := trail src tgt S (src e) (src e) (by simpa using heven)
    refine ⟨g, cons_of_inc src tgt g fun v => ?_, hg⟩
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => ?_)]
    · simpa using hb v
    · have h₀ := hg x
      simp [hx] at h₀
      simp [h₀]
  · refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- In a loopless cubic multigraph with a proper `3`-edge-colouring, every colour class has odd
degree at every vertex. -/
private theorem class_odd [Fintype E] (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (c : E → Fin 3) (hc : (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) (k : Fin 3) (w : V) :
    (∑ e ∈ Finset.univ.filter (fun e => c e = k), ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) % 2 = 1 := by
  classical
  set I : Finset E := Finset.univ.filter (fun e => src e = w ∨ tgt e = w) with hIdef
  have hIu : I = (Finset.univ.filter fun e => src e = w) ∪
      (Finset.univ.filter fun e => tgt e = w) := by
    ext e
    simp [I]
  have hI : I.card = 3 := by
    rw [hIu, Finset.card_union_of_disjoint]
    · exact hdeg w
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hloop e (h1.trans h2.symm)
  have hinj : Set.InjOn c I := by
    intro d₁ h₁ d₂ h₂ heq
    by_contra hne
    refine hc d₁ d₂ hne ?_ heq
    rw [Finset.mem_coe] at h₁ h₂
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂.symm)
    · exact Or.inr (Or.inl (h₁.trans h₂.symm))
    · exact Or.inr (Or.inr (Or.inl (h₁.trans h₂.symm)))
    · exact Or.inr (Or.inr (Or.inr (h₁.trans h₂.symm)))
  have himg : I.image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hI]
    simp
  have hkmem : k ∈ I.image c := by
    rw [himg]
    exact Finset.mem_univ k
  obtain ⟨e, heI, hek⟩ := Finset.mem_image.mp hkmem
  have hsum : (∑ x ∈ Finset.univ.filter (fun e => c e = k), ((if tgt x = w then (1 : ℤ) else 0) - (if src x = w then (1 : ℤ) else 0))) =
      ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0)) := by
    rw [Finset.sum_eq_single e]
    · intro x hx hxe
      have hxI : x ∉ I := fun hxI =>
        hxe (hinj hxI heI ((Finset.mem_filter.mp hx).2.trans hek.symm))
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hxI
      simp [hxI.1, hxI.2]
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hek⟩) h
  rw [hsum]
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at heI
  rcases heI with h | h
  · have h' : tgt e ≠ w := fun h' => hloop e (h.trans h'.symm)
    simp [h, h']
  · have h' : src e ≠ w := fun h' => hloop e (h'.trans h.symm)
    simp [h, h']

/-- In a cubic multigraph the total signed incidence at each vertex is odd. -/
private theorem all_odd [Fintype E] (src tgt : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) (w : V) :
    (∑ e : E, ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) % 2 = 1 := by
  have h1 : (∑ e : E, ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) =
      ((Finset.univ.filter fun e => tgt e = w).card : ℤ) -
        (Finset.univ.filter fun e => src e = w).card := by
    simp only [Finset.sum_sub_distrib, Finset.sum_boole]
  have h2 := hdeg w
  rw [h1]
  omega

/-- Walking along a Kempe path and toggling its edges shifts the degree parity of an edge set
by the endpoints of the walk. -/
private theorem walk_par [Fintype E] [DecidableEq E] (src tgt : E → V) (c : E → Fin 3) (k : Fin 3)
    {x y : V} (p : (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ k ∧ src d = u₁ ∧ tgt d = u₂).Walk x y) :
    ∀ Q : Finset E, (∀ d ∈ Q, c d ≠ k) → ∃ P : Finset E, (∀ d ∈ P, c d ≠ k) ∧
      ∀ w, (∑ d ∈ P, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 =
        ((∑ d ∈ Q, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) + (if y = w then (1 : ℤ) else 0) - (if x = w then (1 : ℤ) else 0)) % 2 := by
  induction p with
  | nil =>
    intro Q hQ
    exact ⟨Q, hQ, fun w => by ring_nf⟩
  | @cons x z y hadj p ih =>
    intro Q hQ
    obtain ⟨d, hdk, hdinc⟩ : ∃ d, c d ≠ k ∧ ∀ w, (((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 = ((if z = w then (1 : ℤ) else 0) - (if x = w then (1 : ℤ) else 0)) % 2 := by
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with ⟨d, hdk, hs, ht⟩ | ⟨d, hdk, hs, ht⟩
      · exact ⟨d, hdk, fun w => by simp [hs, ht]⟩
      · refine ⟨d, hdk, fun w => ?_⟩
        simp only [hs, ht]
        omega
    let Q' : Finset E := if d ∈ Q then Q.erase d else insert d Q
    have hQ' : ∀ e ∈ Q', c e ≠ k := by
      intro e he
      by_cases hd : d ∈ Q
      · simp only [Q', hd, if_true] at he
        exact hQ e (Finset.mem_of_mem_erase he)
      · simp only [Q', hd, if_false, Finset.mem_insert] at he
        rcases he with rfl | he
        · exact hdk
        · exact hQ e he
    have hsumQ' : ∀ w, (∑ e ∈ Q', ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) % 2 =
        ((∑ e ∈ Q, ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) + (if z = w then (1 : ℤ) else 0) - (if x = w then (1 : ℤ) else 0)) % 2 := by
      intro w
      have hw := hdinc w
      by_cases hd : d ∈ Q
      · have h1 := Finset.sum_erase_add Q (fun e => ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) hd
        simp only [Q', hd, if_true]
        omega
      · have h1 := Finset.sum_insert (f := fun e => ((if tgt e = w then (1 : ℤ) else 0) - (if src e = w then (1 : ℤ) else 0))) hd
        simp only [Q', hd, if_false]
        omega
    obtain ⟨P, hP, hPsum⟩ := ih Q' hQ'
    refine ⟨P, hP, fun w => ?_⟩
    have h1 := hPsum w
    have h2 := hsumQ' w
    omega

/-- **Kempe-chain criterion.** If, for a proper `3`-edge-colouring of a loopless cubic
multigraph, the endpoints of an edge `e₀` are joined by a path avoiding the colour of `e₀`,
then `G - e₀` has a nowhere-zero `4`-flow. -/
private theorem kempe_case [Fintype V] [Fintype E] (src tgt : E → V) (hloop : ∀ e : E, src e ≠ tgt e)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (c : E → Fin 3) (hc : (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) (e₀ : E)
    (hr : (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e₀) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e₀) (tgt e₀)) :
    ∃ f : E → ℤ, f e₀ = 0 ∧ (∀ d, d ≠ e₀ → 0 < |f d| ∧ |f d| < 4) ∧
      IsConservative src tgt f := by
  classical
  set k : Fin 3 := c e₀ with hkdef
  have hk1 : k + 1 ≠ k := by
    have : ∀ j : Fin 3, j + 1 ≠ j := by decide
    exact this k
  obtain ⟨p⟩ := hr
  obtain ⟨P, hP, hPsum⟩ := walk_par src tgt c k p (Finset.univ.filter fun d => c d = k + 1)
    (fun d hd => by
      rw [(Finset.mem_filter.mp hd).2]
      exact hk1)
  -- the even set `A` of edges of colour `≠ k`
  set A : Finset E := Finset.univ.filter fun d => c d ≠ k with hAdef
  have hAeven : ∀ w, (∑ d ∈ A, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 = 0 := by
    intro w
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => c d = k)
      (fun d => ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)))
    have h2 := class_odd src tgt hloop hdeg c hc k w
    have h3 := all_odd src tgt hdeg w
    have h4 : (∑ d ∈ A, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) =
        ∑ d ∈ Finset.univ.filter (fun d => ¬ c d = k), ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)) := rfl
    omega
  -- the even set `B = (colour class k minus e₀) ∪ P`
  set M : Finset E := (Finset.univ.filter fun d => c d = k).erase e₀ with hMdef
  have he₀k : e₀ ∈ Finset.univ.filter (fun d => c d = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hMP : Disjoint M P := by
    rw [Finset.disjoint_left]
    intro d hdM hdP
    exact hP d hdP (Finset.mem_filter.mp (Finset.mem_of_mem_erase hdM)).2
  set B : Finset E := M ∪ P with hBdef
  have hBeven : ∀ w, (∑ d ∈ B, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) % 2 = 0 := by
    intro w
    have h1 : (∑ d ∈ B, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) =
        (∑ d ∈ M, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) + ∑ d ∈ P, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)) :=
      Finset.sum_union hMP
    have h2 : (∑ d ∈ M, ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0))) + ((if tgt e₀ = w then (1 : ℤ) else 0) - (if src e₀ = w then (1 : ℤ) else 0)) =
        ∑ d ∈ Finset.univ.filter (fun d => c d = k), ((if tgt d = w then (1 : ℤ) else 0) - (if src d = w then (1 : ℤ) else 0)) :=
      Finset.sum_erase_add _ _ he₀k
    have h3 := class_odd src tgt hloop hdeg c hc k w
    have h4 := class_odd src tgt hloop hdeg c hc (k + 1) w
    have h5 := hPsum w
    have h6 : ((if tgt e₀ = w then (1 : ℤ) else 0) - (if src e₀ = w then (1 : ℤ) else 0)) = (if (tgt e₀) = w then (1 : ℤ) else 0) - (if (src e₀) = w then (1 : ℤ) else 0) := rfl
    omega
  obtain ⟨gA, hgAc, hgA⟩ := orient src tgt A hAeven
  obtain ⟨gB, hgBc, hgB⟩ := orient src tgt B hBeven
  have he₀A : e₀ ∉ A := by simp [A, hkdef]
  have he₀B : e₀ ∉ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · simp [M] at h
    · exact hP e₀ h rfl
  refine ⟨fun d => 2 * gA d + gB d, ?_, ?_, ?_⟩
  · have h1 := hgA e₀
    have h2 := hgB e₀
    simp only [he₀A, he₀B, if_false] at h1 h2
    simp [h1, h2]
  · intro d hd
    show 0 < |2 * gA d + gB d| ∧ |2 * gA d + gB d| < 4
    have hB01 : gB d = 0 ∨ gB d = 1 ∨ gB d = -1 := by
      have h := hgB d
      split_ifs at h
      · rcases abs_eq (zero_le_one' ℤ) |>.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · exact Or.inl h
    by_cases hdk : c d = k
    · have hdA : d ∉ A := by simp [A, hdk]
      have hdB : d ∈ B :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hd, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hdk⟩⟩)
      have h1 := hgA d
      have h2 := hgB d
      simp only [hdA, hdB, if_false, if_true] at h1 h2
      rw [h1]
      simp [h2]
    · have hdA : d ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk⟩
      have h1 := hgA d
      simp only [hdA, if_true] at h1
      rcases abs_eq (zero_le_one' ℤ) |>.mp h1 with ha | ha <;>
        rcases hB01 with hb | hb | hb <;> rw [ha, hb] <;> norm_num
  · intro v
    have h1 := hgAc v
    have h2 := hgBc v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]

end Kempe
private theorem pair_ne (fa fb fc ga gb gc ea eb ec : ℤ) (hea : ea = 1 ∨ ea = -1)
    (heb : eb = 1 ∨ eb = -1) (hec : ec = 1 ∨ ec = -1)
    (hfa : fa ≠ 0 ∧ -4 < fa ∧ fa < 4) (hfb : fb ≠ 0 ∧ -4 < fb ∧ fb < 4)
    (hfc : fc ≠ 0 ∧ -4 < fc ∧ fc < 4)
    (hga : (fa % 2 = 1 ∧ (ga = 1 ∨ ga = -1)) ∨ (fa % 2 = 0 ∧ ga = 0))
    (hgb : (fb % 2 = 1 ∧ (gb = 1 ∨ gb = -1)) ∨ (fb % 2 = 0 ∧ gb = 0))
    (hgc : (fc % 2 = 1 ∧ (gc = 1 ∨ gc = -1)) ∨ (fc % 2 = 0 ∧ gc = 0))
    (hf : ea * fa + eb * fb + ec * fc = 0) (hg : ea * ga + eb * gb + ec * gc = 0) :
    (if fa % 2 = 0 then (0 : Fin 3) else if (ga * fa) % 4 = 1 then 1 else 2) ≠
      (if fb % 2 = 0 then (0 : Fin 3) else if (gb * fb) % 4 = 1 then 1 else 2) := by
  rcases hga with ⟨hpa, rfl | rfl⟩ | ⟨hpa, rfl⟩ <;>
  rcases hgb with ⟨hpb, rfl | rfl⟩ | ⟨hpb, rfl⟩ <;>
  rcases hgc with ⟨hpc, rfl | rfl⟩ | ⟨hpc, rfl⟩ <;>
  rcases hea with rfl | rfl <;> rcases heb with rfl | rfl <;> rcases hec with rfl | rfl <;>
  first
  | (exfalso; omega)
  | (split_ifs <;> first | decide | (exfalso; omega))

private theorem flow_col :
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (∀ e : E, src e ≠ tgt e) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) := by
  intro V E _ _ _ src tgt hloop hdeg hflow
  classical
  obtain ⟨f, hf, hcons⟩ := hflow
  -- conservation in incidence form
  have hinc : ∀ h : E → ℤ, IsConservative src tgt h → ∀ v : V,
      (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)) *
        h e) = 0 := by
    intro h hh v
    have h1 : (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) -
          (if src e = v then (1 : ℤ) else 0)) * h e) =
        (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), h e) -
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), h e := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [h1, hh v, sub_self]
  -- the three edges at a vertex
  have htri : ∀ x : V, ∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Finset.univ.filter (fun e => src e = x ∨ tgt e = x) = {a, b, c} := by
    intro x
    apply Finset.card_eq_three.mp
    have hu : Finset.univ.filter (fun e => src e = x ∨ tgt e = x) =
        (Finset.univ.filter fun e => src e = x) ∪ (Finset.univ.filter fun e => tgt e = x) := by
      ext e
      simp
    rw [hu, Finset.card_union_of_disjoint]
    · exact hdeg x
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hloop e (h1.trans h2.symm)
  -- sums of functions supported on the incident edges
  have hsum3 : ∀ (x : V) (a b c : E), a ≠ b → a ≠ c → b ≠ c →
      Finset.univ.filter (fun e => src e = x ∨ tgt e = x) = {a, b, c} →
      ∀ φ : E → ℤ, (∀ e, ¬ (src e = x ∨ tgt e = x) → φ e = 0) →
        ∑ e : E, φ e = φ a + φ b + φ c := by
    intro x a b c hab hac hbc hS φ hφ
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
      (fun e => src e = x ∨ tgt e = x))) (fun e _ he => hφ e (by simpa using he)), hS,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  -- incidence values
  have hincval : ∀ (x : V) (e : E), (src e = x ∨ tgt e = x) →
      ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0) = 1 ∨
        (if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0) = -1) := by
    intro x e he
    rcases he with he | he
    · have : tgt e ≠ x := fun h' => hloop e (he.trans h'.symm)
      right
      simp [he, this]
    · have : src e ≠ x := fun h' => hloop e (h'.trans he.symm)
      left
      simp [he, this]
  have hinczero : ∀ (x : V) (e : E), ¬ (src e = x ∨ tgt e = x) →
      (if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0) = 0 := by
    intro x e he
    simp only [not_or] at he
    simp [he.1, he.2]
  have hfb : ∀ d, f d ≠ 0 ∧ -4 < f d ∧ f d < 4 := by
    intro d
    obtain ⟨h1, h2⟩ := hf d
    refine ⟨abs_pos.mp h1, ?_, ?_⟩ <;> [linarith [neg_abs_le (f d)]; linarith [le_abs_self (f d)]]
  -- the odd edges form an even edge set
  set F : Finset E := Finset.univ.filter (fun d => f d % 2 = 1) with hFdef
  have hFeven : ∀ v, (∑ e ∈ F, ((if tgt e = v then (1 : ℤ) else 0) -
      (if src e = v then (1 : ℤ) else 0))) % 2 = 0 := by
    intro x
    obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := htri x
    have hmem : ∀ e, e = a ∨ e = b ∨ e = c → (src e = x ∨ tgt e = x) := by
      intro e he
      have : e ∈ ({a, b, c} : Finset E) := by simp [he]
      rw [← hS] at this
      simpa using this
    have hF1 := hsum3 x a b c hab hac hbc hS
      (fun e => if f e % 2 = 1 then ((if tgt e = x then (1 : ℤ) else 0) -
        (if src e = x then (1 : ℤ) else 0)) else 0)
      (fun e he => by simp only [hinczero x e he, ite_self])
    have hF2 := hsum3 x a b c hab hac hbc hS
      (fun e => ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0)) * f e)
      (fun e he => by simp only [hinczero x e he, zero_mul])
    rw [hinc f hcons x] at hF2
    rw [Finset.sum_filter, hF1]
    have ha := hincval x a (hmem a (Or.inl rfl))
    have hb := hincval x b (hmem b (Or.inr (Or.inl rfl)))
    have hc := hincval x c (hmem c (Or.inr (Or.inr rfl)))
    have hfa := hfb a
    have hfb' := hfb b
    have hfc := hfb c
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      rw [ha, hb, hc] at hF2 ⊢ <;> split_ifs <;> omega
  obtain ⟨g, hgcons, hgsupp⟩ :=
    orient src tgt F hFeven
  have hgval : ∀ d, (f d % 2 = 1 ∧ (g d = 1 ∨ g d = -1)) ∨ (f d % 2 = 0 ∧ g d = 0) := by
    intro d
    have h := hgsupp d
    by_cases hd : f d % 2 = 1
    · have hdF : d ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      simp only [hdF, if_true] at h
      exact Or.inl ⟨hd, (abs_eq (zero_le_one' ℤ)).mp h⟩
    · have hdF : d ∉ F := fun h' => hd (Finset.mem_filter.mp h').2
      simp only [hdF, if_false] at h
      exact Or.inr ⟨by omega, h⟩
  refine ⟨fun d => if f d % 2 = 0 then (0 : Fin 3) else if (g d * f d) % 4 = 1 then 1 else 2,
    ?_⟩
  intro d₁ d₂ hne hshare
  obtain ⟨x, hx1, hx2⟩ : ∃ x, (src d₁ = x ∨ tgt d₁ = x) ∧ (src d₂ = x ∨ tgt d₂ = x) := by
    rcases hshare with h | h | h | h
    · exact ⟨src d₁, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨src d₁, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨tgt d₁, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨tgt d₁, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := htri x
  have hin : ∀ e, (src e = x ∨ tgt e = x) → e = a ∨ e = b ∨ e = c := by
    intro e he
    have : e ∈ Finset.univ.filter (fun e => src e = x ∨ tgt e = x) := by simpa using he
    rw [hS] at this
    simpa using this
  have hmem : ∀ e, e = a ∨ e = b ∨ e = c → (src e = x ∨ tgt e = x) := by
    intro e he
    have : e ∈ ({a, b, c} : Finset E) := by simp [he]
    rw [← hS] at this
    simpa using this
  have hF2 := hsum3 x a b c hab hac hbc hS
    (fun e => ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0)) * f e)
    (fun e he => by simp only [hinczero x e he, zero_mul])
  have hG2 := hsum3 x a b c hab hac hbc hS
    (fun e => ((if tgt e = x then (1 : ℤ) else 0) - (if src e = x then (1 : ℤ) else 0)) * g e)
    (fun e he => by simp only [hinczero x e he, zero_mul])
  rw [hinc f hcons x] at hF2
  rw [hinc g hgcons x] at hG2
  have ha := hincval x a (hmem a (Or.inl rfl))
  have hb := hincval x b (hmem b (Or.inr (Or.inl rfl)))
  have hc := hincval x c (hmem c (Or.inr (Or.inr rfl)))
  have Pab := pair_ne _ _ _ _ _ _ _ _ _ ha hb hc (hfb a) (hfb b) (hfb c) (hgval a) (hgval b)
    (hgval c) hF2.symm hG2.symm
  have Pac := pair_ne _ _ _ _ _ _ _ _ _ ha hc hb (hfb a) (hfb c) (hfb b) (hgval a) (hgval c)
    (hgval b) (by linarith) (by linarith)
  have Pbc := pair_ne _ _ _ _ _ _ _ _ _ hb hc ha (hfb b) (hfb c) (hfb a) (hgval b) (hgval c)
    (hgval a) (by linarith) (by linarith)
  show (if f d₁ % 2 = 0 then (0 : Fin 3) else if (g d₁ * f d₁) % 4 = 1 then 1 else 2) ≠
    (if f d₂ % 2 = 0 then (0 : Fin 3) else if (g d₂ * f d₂) % 4 = 1 then 1 else 2)
  rcases hin d₁ hx1 with rfl | rfl | rfl <;> rcases hin d₂ hx2 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact Pab | exact Pab.symm | exact Pac | exact Pac.symm | exact Pbc | exact Pbc.symm


section Chords

variable {V E : Type}

/-- An edge whose colour differs from `k` is an edge of the Kempe graph avoiding `k`. -/
private theorem kadj (src tgt : E → V) (c : E → Fin 3) (k : Fin 3) (d : E) (hd : c d ≠ k)
    (x y : V) (hxy : x ≠ y) (hJ : (src d = x ∧ tgt d = y) ∨ (src d = y ∧ tgt d = x)) :
    (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ k ∧ src d = u₁ ∧ tgt d = u₂).Adj x y := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hxy, ?_⟩
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨d, hd, h1, h2⟩
  · exact Or.inr ⟨d, hd, h1, h2⟩

end Chords

/-- Remaining case with shortest circuit of length eight. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V),
    (underlying s t).Connected → ¬ (underlying s t).IsHamiltonian →
    4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, s e ≠ t e) →
    (∀ v : V, (Finset.univ.filter fun e => s e = v).card +
      (Finset.univ.filter fun e => t e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative s t f) →
    (∃ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y)) →
    (∀ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y) → (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x))) →
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → n ≤ 7 →
      ¬ (∃ (v : Fin n → V) (e : Fin n → E),
        (∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨
          (s (e j) = v (j+1) ∧ t (e j) = v j)) ∧ ∀ j, e j ≠ e (j+1))) →
    (∃ (v : Fin 8 → V) (e : Fin 8 → E),
        (∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨
          (s (e j) = v (j+1) ∧ t (e j) = v j)) ∧ ∀ j, e j ≠ e (j+1)) →
    ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
      IsConservative s t f

/-- Remaining case with shortest circuit of length at least nine. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V),
    (underlying s t).Connected → ¬ (underlying s t).IsHamiltonian →
    4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, s e ≠ t e) →
    (∀ v : V, (Finset.univ.filter fun e => s e = v).card +
      (Finset.univ.filter fun e => t e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative s t f) →
    (∃ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y)) →
    (∀ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y) → (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x))) →
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → n ≤ 7 →
      ¬ (∃ (v : Fin n → V) (e : Fin n → E),
        (∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨
          (s (e j) = v (j+1) ∧ t (e j) = v j)) ∧ ∀ j, e j ≠ e (j+1))) →
    ¬ (∃ (v : Fin 8 → V) (e : Fin 8 → E),
        (∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨
          (s (e j) = v (j+1) ∧ t (e j) = v j)) ∧ ∀ j, e j ≠ e (j+1)) →
    ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
      IsConservative s t f

section Local
open Fin.NatCast
variable {V E : Type} {s t : E → V}

/-- Endpoints of an edge not coloured k have the same component membership. -/
private theorem together (c : E → Fin 3) (k : Fin 3) (root : V)
    (e : E) (he : c e ≠ k) (hloop : ∀ d, s d ≠ t d) :
    let G := SimpleGraph.fromRel fun a b => ∃ j, c j ≠ k ∧ s j = a ∧ t j = b
    G.Reachable root (s e) ↔ G.Reachable root (t e) := by
  have h := (kadj s t c k e he (s e) (t e) (hloop e) (.inl ⟨rfl,rfl⟩)).reachable
  exact ⟨fun p => p.trans h, fun p => p.trans h.symm⟩

private theorem exchange (c : E → Fin 3)
    (hc : (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y)) (k : Fin 3) (root : V)
    (hloop : ∀ d, s d ≠ t d) (σ : Equiv.Perm (Fin 3)) (fixk : σ k = k)
    (P : V → Prop) [DecidablePred P]
    (hp : ∀ v, P v ↔ (SimpleGraph.fromRel fun a b => ∃ j, c j ≠ k ∧ s j = a ∧ t j = b).Reachable root v) :
    let g := fun d => if P (s d) then σ (c d) else c d
    (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → g x ≠ g y) := by
  intro g a b hab hj
  have ne := hc a b hab hj
  by_cases ha : c a = k
  · have hb : c b ≠ k := fun h => ne (ha.trans h.symm)
    have hsb : σ (c b) ≠ k := fun h => hb (σ.injective (h.trans fixk.symm))
    simp only [g, ha, fixk, ite_self]
    split <;> exact Ne.symm (by assumption)
  by_cases hb : c b = k
  · have hsa : σ (c a) ≠ k := fun h => ha (σ.injective (h.trans fixk.symm))
    simp only [g, hb, fixk, ite_self]
    split <;> assumption
  have pa := (hp (s a)).trans ((together c k root a ha hloop).trans (hp (t a)).symm)
  have pb := (hp (s b)).trans ((together c k root b hb hloop).trans (hp (t b)).symm)
  have hiff : P (s a) ↔ P (s b) := by
    rcases hj with h|h|h|h
    · rw [h]
    · rw [h]; exact pb.symm
    · rw [pa,h]
    · rw [pa,pb,h]
  by_cases h : P (s a)
  · simpa only [g, if_pos h, if_pos (hiff.mp h)] using σ.injective.ne ne
  · simpa only [g, if_neg h, if_neg (mt hiff.mpr h)] using ne

variable {n : ℕ} [NeZero n] (v : Fin n → V) (e : Fin n → E)

/-- If no edge has an alternate two-colour path, every colour on a
closed walk occurs at least twice. No simplicity assumption is needed. -/
private theorem repeat_on (c : E → Fin 3)
    (ends : ∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨ (s (e j) = v (j+1) ∧ t (e j) = v j))
    (loop : ∀ d, s d ≠ t d)
    (hn : (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x))) :
    ∀ i, ∃ j, j ≠ i ∧ c (e j) = c (e i) := by
  intro i
  by_contra ht
  let G := SimpleGraph.fromRel fun a b => ∃ j, c j ≠ c (e i) ∧ s j = a ∧ t j = b
  let R := G.Reachable (v (i+1))
  have step (j : Fin n) (h : R (v j)) : R (v (j+1)) := by
    by_cases hji : j = i
    · subst j; exact SimpleGraph.Reachable.rfl
    have hne : c (e j) ≠ c (e i) := fun q => ht ⟨j,hji,q⟩
    have hxy : v j ≠ v (j+1) := by
      rcases ends j with ⟨a,b⟩|⟨a,b⟩ <;> intro eq <;> apply loop (e j) <;> rw [a,b,eq]
    exact h.trans (kadj s t c _ (e j) hne _ _ hxy (ends j)).reachable
  have all (m : ℕ) : R (v (i+1+(Nat.cast m : Fin n))) := by
    induction m with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ m ih => rw [Nat.cast_succ, ← add_assoc]; exact step _ ih
  have rr := all (i - (i+1)).val
  rw [Fin.cast_val_eq_self, add_sub_cancel] at rr
  apply hn (e i)
  rcases ends i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact rr.symm
  · exact rr

/-- The component containing the middle edge cannot cross either flanking
edge. A swap in that component therefore changes just one edge of the
given word, leaving the other copy of its colour as a singleton. -/
private theorem no_switch
    (ends : ∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨ (s (e j) = v (j+1) ∧ t (e j) = v j)) (turn : ∀ i, e i ≠ e (i+1))
    (loop : ∀ d, s d ≠ t d)
    (c : E → Fin 3) (hc : (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y))
    (blocked : ∀ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y) → (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x)))
    (i : Fin n) : ¬ (let w := fun l => c (e l); (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i))) := by
  classical
  have diff (i : Fin n) : c (e i) ≠ c (e (i+1)) := by
    refine hc _ _ (turn i) ?_
    rcases ends i with ⟨a,b⟩|⟨a,b⟩ <;> rcases ends (i+1) with ⟨p,q⟩|⟨p,q⟩ <;>
      simp only [a,b,p,q] <;> simp
  rintro ⟨hd,⟨j,hjb,hj,unique⟩,close⟩
  let b := i+1
  let d := b+1
  let r := d+1
  let k := c (e i)
  let G := SimpleGraph.fromRel fun a z => ∃ y, c y ≠ k ∧ s y = a ∧ t y = z
  let P := G.Reachable (v b)
  have link (l : Fin n) (hl : c (e l) ≠ k) : P (v l) ↔ P (v (l+1)) := by
    have q := together c k (v b) (e l) hl loop
    change P (s (e l)) ↔ P (t (e l)) at q
    rcases ends l with ⟨u,z⟩|⟨u,z⟩ <;> rw [u,z] at q
    · exact q
    · exact q.symm
  have barrier (l : Fin n) (hl : c (e l) = k) (p : P (v l)) (q : P (v (l+1))) : False := by
    apply blocked c hc (e l)
    rw [hl]
    rcases ends l with ⟨u,z⟩|⟨u,z⟩ <;> rw [u,z]
    · exact p.symm.trans q
    · exact q.symm.trans p
  have hk : c (e b) ≠ k := (diff i).symm
  have pb : P (v b) := SimpleGraph.Reachable.rfl
  have pd : P (v d) := (link b hk).mp pb
  have left : ¬ P (v i) := fun h => barrier i rfl h pb
  have right : ¬ P (v r) := barrier d hd pd
  have inside : P (s (e b)) := by
    rcases ends b with ⟨u,z⟩|⟨u,z⟩ <;> rw [u]
    · exact pd
  have outside (l : Fin n) (h : l ≠ b) (hl : c (e l) ≠ k) : ¬ P (s (e l)) := by
    intro ps
    have pl : P (v l) := by
      rcases ends l with ⟨u,z⟩|⟨u,z⟩ <;> rw [u] at ps
      · exact ps
      · exact (link l hl).mpr ps
    have pn := (link l hl).mp pl
    rcases close l h hl with h1|h2|⟨h3,hn⟩|⟨h4,hn⟩
    · rw [h1] at pn; exact left pn
    · rw [h2] at pl; exact right pl
    · have hq := (link _ hn).mp pn
      rw [h3] at hq; exact left hq
    · change l = r+1 at h4
      rw [h4] at pl
      exact right ((link r hn).mpr pl)
  have third : ∀ x y : Fin 3, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨z,zx,zk⟩ := third _ _ hk
  let σ := Equiv.swap (c (e b)) z
  have fixk : σ k = k := Equiv.swap_apply_of_ne_of_ne hk.symm zk.symm
  let g := fun l => if P (s l) then σ (c l) else c l
  have hg : (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → g x ≠ g y) := exchange c hc k (v b) loop σ fixk P (fun _ => Iff.rfl)
  have unchanged (l : Fin n) (h : l ≠ b) : g (e l) = c (e l) := by
    by_cases he : c (e l) = k
    · simp only [g,he,fixk,ite_self]
    · exact if_neg (outside l h he)
  have changed : g (e b) = z := by simp only [g,if_pos inside,σ,Equiv.swap_apply_left]
  obtain ⟨l,hl,heq⟩ := repeat_on v e g ends loop (blocked g hg) j
  change c (e j) = c (e b) at hj
  rw [unchanged j hjb,hj] at heq
  by_cases h : l = b
  · rw [h,changed] at heq
    exact zx heq
  · rw [unchanged l h] at heq
    exact hl (unique l h heq)

private theorem obstruction
    (ends : ∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨ (s (e j) = v (j+1) ∧ t (e j) = v j)) (turn : ∀ i, e i ≠ e (i+1))
    (loop : ∀ d, s d ≠ t d)
    (c : E → Fin 3) (hc : (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y))
    (blocked : ∀ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y) → (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x)))
    (cert : ∀ w : Fin n → Fin 3, (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i))) : False := by
  have diff (i : Fin n) : c (e i) ≠ c (e (i+1)) := by
    refine hc _ _ (turn i) ?_
    rcases ends i with ⟨a,b⟩|⟨a,b⟩ <;> rcases ends (i+1) with ⟨p,q⟩|⟨p,q⟩ <;>
      simp only [a,b,p,q] <;> simp
  obtain ⟨i,hi⟩ := cert (fun l => c (e l)) diff (repeat_on v e c ends loop (blocked c hc))
  exact no_switch v e ends turn loop c hc blocked i hi

end Local

-- Finite colour words, checked by kernel reduction.
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem good2 : ∀ w : Fin 2 → Fin 3, (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
  have check : ∀ a0 a1 : Fin 3,
      let w : Fin 2 → Fin 3 := ![a0, a1]
      (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
    decide +kernel
  intro w
  have hw : w = ![w 0, w 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  exact check (w 0) (w 1)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem good3 : ∀ w : Fin 3 → Fin 3, (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
  have check : ∀ a0 a1 a2 : Fin 3,
      let w : Fin 3 → Fin 3 := ![a0, a1, a2]
      (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
    decide +kernel
  intro w
  have hw : w = ![w 0, w 1, w 2] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  exact check (w 0) (w 1) (w 2)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem good4 : ∀ w : Fin 4 → Fin 3, (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
  have check : ∀ a0 a1 a2 a3 : Fin 3,
      let w : Fin 4 → Fin 3 := ![a0, a1, a2, a3]
      (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
    decide +kernel
  intro w
  have hw : w = ![w 0, w 1, w 2, w 3] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  exact check (w 0) (w 1) (w 2) (w 3)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem good5 : ∀ w : Fin 5 → Fin 3, (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
  have check : ∀ a0 a1 a2 a3 a4 : Fin 3,
      let w : Fin 5 → Fin 3 := ![a0, a1, a2, a3, a4]
      (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
    decide +kernel
  intro w
  have hw : w = ![w 0, w 1, w 2, w 3, w 4] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  exact check (w 0) (w 1) (w 2) (w 3) (w 4)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem good6 : ∀ w : Fin 6 → Fin 3, (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) →
      ((w 2 = w 0 ∧ w 3 = w 1) ∨ (w 2 ≠ w 0 ∧ w 3 = w 0 ∧ w 4 = w 1)) ∨ ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
  have check : ∀ a0 a1 a2 a3 a4 a5 : Fin 3,
      let w : Fin 6 → Fin 3 := ![a0, a1, a2, a3, a4, a5]
      (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) →
      ((w 2 = w 0 ∧ w 3 = w 1) ∨ (w 2 ≠ w 0 ∧ w 3 = w 0 ∧ w 4 = w 1)) ∨ ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
    decide +kernel
  intro w
  have hw : w = ![w 0, w 1, w 2, w 3, w 4, w 5] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  exact check (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem good7 : ∀ w : Fin 7 → Fin 3, (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
  have check : ∀ a0 a1 a2 a3 a4 a5 a6 : Fin 3,
      let w : Fin 7 → Fin 3 := ![a0, a1, a2, a3, a4, a5, a6]
      (∀ i, w i ≠ w (i+1)) → (∀ i, ∃ j, j ≠ i ∧ w j = w i) → ∃ i, (let b := i+1;
          let d := b+1;
          let r := d+1;
          w d = w i ∧
          (∃ j, j ≠ b ∧ w j = w b ∧ ∀ l, l ≠ b → w l = w b → l = j) ∧
          ∀ l, l ≠ b → w l ≠ w i →
            l+1 = i ∨ l = r ∨ ((l+1)+1 = i ∧ w (l+1) ≠ w i) ∨ (l = r+1 ∧ w r ≠ w i)) := by
    decide +kernel
  intro w
  have hw : w = ![w 0, w 1, w 2, w 3, w 4, w 5, w 6] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  exact check (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)

section Six
variable {V E : Type} {s t : E → V}

/-- Residual six-letter words are alternating or periodic with period three.
Both patterns break under a switch after the first edge. -/
private theorem six_cycle (v : Fin 6 → V) (e : Fin 6 → E)
    (ends : ∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨ (s (e j) = v (j+1) ∧ t (e j) = v j)) (turn : ∀ i, e i ≠ e (i+1))
    (loop : ∀ d, s d ≠ t d)
    (c : E → Fin 3) (hc : (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y))
    (blocked : ∀ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y) → (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x))) : False := by
  classical
  have pattern (c : E → Fin 3) (hc : (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y)) :
      (c (e 2) = c (e 0) ∧ c (e 3) = c (e 1)) ∨
      (c (e 2) ≠ c (e 0) ∧ c (e 3) = c (e 0) ∧ c (e 4) = c (e 1)) := by
    have diff (i : Fin 6) : c (e i) ≠ c (e (i+1)) := by
      refine hc _ _ (turn i) ?_
      rcases ends i with ⟨a,b⟩|⟨a,b⟩ <;> rcases ends (i+1) with ⟨p,q⟩|⟨p,q⟩ <;>
        simp only [a,b,p,q] <;> simp
    rcases good6 (fun l => c (e l)) diff (repeat_on v e c ends loop (blocked c hc)) with h|⟨i,hi⟩
    · exact h
    · exact (no_switch v e ends turn loop c hc blocked i hi).elim
  let k := c (e 0)
  let G := SimpleGraph.fromRel fun a z => ∃ y, c y ≠ k ∧ s y = a ∧ t y = z
  let P := G.Reachable (v 1)
  have link (l : Fin 6) (hl : c (e l) ≠ k) : P (v l) ↔ P (v (l+1)) := by
    have q := together c k (v 1) (e l) hl loop
    change P (s (e l)) ↔ P (t (e l)) at q
    rcases ends l with ⟨u,z⟩|⟨u,z⟩ <;> rw [u,z] at q
    · exact q
    · exact q.symm
  have barrier (l : Fin 6) (hl : c (e l) = k) (p : P (v l)) (q : P (v (l+1))) : False := by
    apply blocked c hc (e l)
    rw [hl]
    rcases ends l with ⟨u,z⟩|⟨u,z⟩ <;> rw [u,z]
    · exact p.symm.trans q
    · exact q.symm.trans p
  have hk : c (e 1) ≠ k := by
    refine hc _ _ (turn 0).symm ?_
    rcases ends 1 with ⟨a,b⟩|⟨a,b⟩ <;> rcases ends 0 with ⟨p,q⟩|⟨p,q⟩ <;>
      simp only [a,b,p,q] <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl))
  have p1 : P (v 1) := SimpleGraph.Reachable.rfl
  have p2 : P (v 2) := (link 1 hk).mp p1
  have inside : P (s (e 1)) := by
    rcases ends 1 with ⟨u,z⟩|⟨u,z⟩ <;> rw [u]
    exact p2
  have third : ∀ x y : Fin 3, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨z,zx,zk⟩ := third _ _ hk
  let σ := Equiv.swap (c (e 1)) z
  have fixk : σ k = k := Equiv.swap_apply_of_ne_of_ne hk.symm zk.symm
  let g := fun l => if P (s l) then σ (c l) else c l
  have hg : (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → g x ≠ g y) := exchange c hc k (v 1) loop σ fixk P (fun _ => Iff.rfl)
  have fixed (l : Fin 6) : g (e l) = k ↔ c (e l) = k := by
    simp only [g]; split
    · exact ⟨fun h => σ.injective (h.trans fixk.symm), fun h => (congrArg σ h).trans fixk⟩
    · rfl
  have g0 : g (e 0) = k := (fixed 0).mpr rfl
  have g1 : g (e 1) = z := by simp only [g,if_pos inside,σ,Equiv.swap_apply_left]
  have outside (l : Fin 6) (hl : c (e l) = c (e 1)) (h : ¬ P (v l)) : g (e l) ≠ g (e 1) := by
    have hn : ¬ P (s (e l)) := by
      rcases ends l with ⟨u,y⟩|⟨u,y⟩ <;> rw [u]
      · exact h
      · exact mt (link l (hl ▸ hk : c (e l) ≠ k)).mpr h
    rw [g1, show g (e l) = c (e l) from if_neg hn, hl]
    exact zx.symm
  rcases pattern c hc with ⟨h2,h3⟩|⟨h2,h3,h4⟩
  · have ne := outside 3 h3 (barrier 2 h2 p2)
    rcases pattern g hg with ⟨_,q⟩|⟨q,_⟩
    · exact ne q
    · exact q (((fixed 2).mpr h2).trans g0.symm)
  · have ne := outside 4 h4 (barrier 3 h3 ((link 2 h2).mp p2))
    rcases pattern g hg with ⟨q,_⟩|⟨_,_,q⟩
    · exact h2 ((fixed 2).mp (q.trans g0))
    · exact ne q
end Six

/-- Independent of connectedness, vertex count and Hamiltonicity. -/
theorem short_cycle_removable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V)
    (loop : ∀ e : E, s e ≠ t e)
    (deg : ∀ v : V, (Finset.univ.filter fun e => s e = v).card +
      (Finset.univ.filter fun e => t e = v).card = 3)
    (flow : ∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative s t f)
    (n : ℕ) [NeZero n] (lo : 2 ≤ n) (hi : n ≤ 7)
    (walk : ∃ (v : Fin n → V) (e : Fin n → E),
        (∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨
          (s (e j) = v (j+1) ∧ t (e j) = v j)) ∧ ∀ j, e j ≠ e (j+1)) :
    ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
      IsConservative s t f := by
  classical
  by_contra fail
  have blocked : ∀ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y) → (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x)) :=
    fun c hc d h => fail ⟨d, kempe_case s t loop deg c hc d h⟩
  obtain ⟨c,hc⟩ := flow_col V E s t loop deg flow
  obtain ⟨v,e,ends,turn⟩ := walk
  have cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact obstruction v e ends turn loop c hc blocked good2
  · exact obstruction v e ends turn loop c hc blocked good3
  · exact obstruction v e ends turn loop c hc blocked good4
  · exact obstruction v e ends turn loop c hc blocked good5
  · exact six_cycle v e ends turn loop c hc blocked
  · exact obstruction v e ends turn loop c hc blocked good7

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R2.H2 := by
  intro h1 h2 V E _ _ _ s t conn ham four even loop deg flow
  classical
  by_contra fail
  have blocked : ∀ c : E → Fin 3, (∀ x y : E, x ≠ y → (s x = s y ∨ s x = t y ∨ t x = s y ∨ t x = t y) → c x ≠ c y) → (∀ x : E, ¬ (SimpleGraph.fromRel fun a b => ∃ d, c d ≠ c x ∧ s d = a ∧ t d = b).Reachable (s x) (t x)) :=
    fun c hc d h => fail ⟨d, kempe_case s t loop deg c hc d h⟩
  have col := flow_col V E s t loop deg flow
  have noShort : ∀ (n : ℕ) [NeZero n], 2 ≤ n → n ≤ 7 →
      ¬ (∃ (v : Fin n → V) (e : Fin n → E),
        (∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨
          (s (e j) = v (j+1) ∧ t (e j) = v j)) ∧ ∀ j, e j ≠ e (j+1)) :=
    fun n _ lo hi w => fail (short_cycle_removable s t loop deg flow n lo hi w)
  by_cases eight : ∃ (v : Fin 8 → V) (e : Fin 8 → E),
        (∀ j, (s (e j) = v j ∧ t (e j) = v (j+1)) ∨
          (s (e j) = v (j+1) ∧ t (e j) = v j)) ∧ ∀ j, e j ≠ e (j+1)
  · exact fail (h1 V E s t conn ham four even loop deg flow col blocked noShort eight)
  · exact fail (h2 V E s t conn ham four even loop deg flow col blocked noShort eight)

end OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R2
