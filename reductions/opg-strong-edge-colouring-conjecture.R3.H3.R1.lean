import OMAReductions.R_opg_strong_edge_colouring_conjecture_R3

-- Reduction opg-strong-edge-colouring-conjecture.R3.H3.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_strong_edge_colouring_conjecture_R3_H3_R1

open Finset SimpleGraph

/-- The strong clique bound, with no colouring to construct. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → 4 ≤ G.maxDegree →
    let clash := fun a b : G.edgeSet =>
      a ≠ b ∧ ∃ x ∈ a.val, ∃ y ∈ b.val, x = y ∨ G.Adj x y
    ∀ S : Finset G.edgeSet, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → clash a b) →
      S.card ≤ (if Even G.maxDegree then 5 * G.maxDegree ^ 2 / 4
      else (5 * G.maxDegree ^ 2 + 1 - 2*G.maxDegree) / 4)

/- Find a two-colour separator in some deletion of a large nonclique.
The cut must contain all i-neighbours and no j-neighbours of the hole.
Only crossings using the two selected colours are forbidden. -/
open Classical in
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → 4 ≤ G.maxDegree →
    let m := (if Even G.maxDegree then 5 * G.maxDegree ^ 2 / 4
      else (5 * G.maxDegree ^ 2 + 1 - 2*G.maxDegree) / 4)
    let clash := fun a b : G.edgeSet =>
      a ≠ b ∧ ∃ x ∈ a.val, ∃ y ∈ b.val, x = y ∨ G.Adj x y
    let proper := fun (T : Finset G.edgeSet) (f : G.edgeSet → Fin m) =>
      ∀ a ∈ T, ∀ b ∈ T, clash a b → f a ≠ f b
    ∀ S : Finset G.edgeSet, m + 2 ≤ S.card →
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ clash a b) →
      (∀ e ∈ S, m ≤ (S.filter (clash e)).card) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ clash a b →
        ∃ x ∈ S, clash a x ∧ ¬ clash b x) →
      (∀ U : Set G.edgeSet, ∀ a ∈ S, a ∈ U → ∀ b ∈ S, b ∉ U →
        ∀ z : G.edgeSet, z ≠ b →
        ∃ x ∈ S, ∃ y ∈ S, x ∈ U ∧ y ∉ U ∧ y ≠ z ∧ clash x y) →
      (∀ e ∈ S, ∃ c : G.edgeSet → Fin m, proper (S.erase e) c) →
      ∃ e ∈ S, ∃ (c : G.edgeSet → Fin m) (i j : Fin m) (U : Set G.edgeSet),
        proper (S.erase e) c ∧ i ≠ j ∧
        (∀ a ∈ S, clash e a → c a = i → a ∈ U) ∧
        (∀ a ∈ S, clash e a → c a = j → a ∉ U) ∧
        ∀ a ∈ S.erase e, ∀ b ∈ S.erase e, a ∈ U → b ∉ U → clash a b →
          ¬ ((c a = i ∧ c b = j) ∨ (c a = j ∧ c b = i))

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

/-- Assign distinct colours on T and extend the function arbitrarily. -/
lemma separate (T : Finset G.edgeSet) (k : Fin m) (h : T.card ≤ m) :
    ∃ c : G.edgeSet → Fin m, ∀ a ∈ T, ∀ b ∈ T, c a = c b → a = b := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin m) by simpa using h)
  refine ⟨fun a => if ha : a ∈ T then f ⟨a, ha⟩ else k, ?_⟩
  intro a ha b hb he
  simp only [dif_pos ha, dif_pos hb] at he
  exact congrArg Subtype.val (f.injective he)

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R3.H3 := by
  classical
  intro clique cut V _ G _ conn bip hd
  let m := (if Even G.maxDegree then 5 * G.maxDegree ^ 2 / 4
      else (5 * G.maxDegree ^ 2 + 1 - 2*G.maxDegree) / 4)
  have sq : 2 * G.maxDegree + 4 ≤ 5 * G.maxDegree ^ 2 := by nlinarith
  have pos : 0 < m := by unfold m; split <;> omega
  let k : Fin m := ⟨0, pos⟩
  let clash := fun a b : G.edgeSet =>
      a ≠ b ∧ ∃ x ∈ a.val, ∃ y ∈ b.val, x = y ∨ G.Adj x y
  let proper := fun (T : Finset G.edgeSet) (f : G.edgeSet → Fin m) =>
      ∀ a ∈ T, ∀ b ∈ T, clash a b → f a ≠ f b
  have rev {a b : G.edgeSet} (h : clash a b) : clash b a := by
    obtain ⟨hn, x, hx, y, hy, hxy⟩ := h
    exact ⟨hn.symm, y, hy, x, hx, hxy.imp Eq.symm (fun t => t.symm)⟩
  
  have fill {S : Finset G.edgeSet} {e : G.edgeSet} {c : G.edgeSet → Fin m}
      (hc : proper (S.erase e) c) (k : Fin m)
      (free : ∀ a ∈ S, clash e a → c a ≠ k) :
      ∃ d : G.edgeSet → Fin m, proper S d := by
    refine ⟨fun a => if a = e then k else c a, ?_⟩
    intro a ha b hb hab
    by_cases ae : a = e
    · subst a
      simpa only [↓reduceIte, if_neg hab.1.symm] using (free b hb hab).symm
    by_cases be : b = e
    · subst b
      simpa only [if_neg ae, ↓reduceIte] using free a ha (rev hab)
    simpa only [if_neg ae, if_neg be] using
      hc a (mem_erase.mpr ⟨ae, ha⟩) b (mem_erase.mpr ⟨be, hb⟩) hab
  suffices good : ∃ c : G.edgeSet → Fin m, proper univ c by
    obtain ⟨c, hc⟩ := good
    refine ⟨m, c, ?_, ?_, ?_⟩
    · intro a b hab he x hx y hy
      have hn := hc a (mem_univ a) b (mem_univ b)
      exact ⟨fun h => hn ⟨hab, x, hx, y, hy, Or.inl h⟩ he,
        fun h => hn ⟨hab, x, hx, y, hy, Or.inr h⟩ he⟩
    · intro h
      unfold m
      rw [if_pos h]
      omega
    · intro h
      unfold m
      rw [if_neg (Nat.not_even_iff_odd.mpr h)]
      omega
  by_contra fail
  let bad := fun T : Finset G.edgeSet => ¬ ∃ c : G.edgeSet → Fin m, proper T c
  let B := (univ : Finset G.edgeSet).powerset.filter bad
  have hB : (univ : Finset G.edgeSet) ∈ B :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fail⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image B Finset.card ⟨_, hB⟩
  have no := (mem_filter.mp hS).2
  have del : ∀ e ∈ S, ∃ c : G.edgeSet → Fin m, proper (S.erase e) c := by
    intro e he
    by_contra he'
    exact (card_erase_lt_of_mem he).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), he'⟩))
  have dense : ∀ e ∈ S, m ≤ (S.filter (clash e)).card := by
    intro e he
    obtain ⟨c, hc⟩ := del e he
    by_contra! small
    have lt : ((S.filter (clash e)).image c).card < (univ : Finset (Fin m)).card := by
      simpa using lt_of_le_of_lt (card_image_le (f := c)) small
    obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card lt
    apply no
    apply fill hc t
    intro a ha hca eq
    exact ht (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hca⟩,eq⟩)
  have pair : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ clash a b := by
    by_contra! all
    obtain ⟨c,hc⟩ := separate S k (clique V G conn bip hd S all)
    exact no ⟨c, fun a ha b hb h eq => h.1 (hc a ha b hb eq)⟩
  have large : m + 2 ≤ S.card := by
    obtain ⟨a, ha, b, hb, hn, hnc⟩ := pair
    have sub : S.filter (clash a) ⊆ (S.erase a).erase b := by
      intro t ht
      obtain ⟨hts, hct⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨fun h => hnc (h ▸ hct), mem_erase.mpr ⟨hct.1.symm,hts⟩⟩
    have hab := card_erase_lt_of_mem (mem_erase.mpr ⟨hn.symm, hb⟩)
    have hle := (dense a ha).trans (card_le_card sub)
    have hlt := card_erase_lt_of_mem ha
    omega
  -- Copying b's colour at a excludes domination by a compatible edge.
  have distinguish : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ clash a b →
      ∃ x ∈ S, clash a x ∧ ¬ clash b x := by
    intro a ha b hb ne h
    obtain ⟨c, hc⟩ := del a ha
    by_contra! dom
    apply no
    apply fill hc (c b)
    intro x hx ax
    exact (hc b (mem_erase.mpr ⟨ne.symm,hb⟩) x
      (mem_erase.mpr ⟨ax.1.symm,hx⟩) (dom x hx ax)).symm
  -- If every crossing ends at z, align two deletion colourings at z.
  have links : ∀ U : Set G.edgeSet, ∀ a ∈ S, a ∈ U → ∀ b ∈ S, b ∉ U →
      ∀ z : G.edgeSet, z ≠ b →
      ∃ x ∈ S, ∃ y ∈ S, x ∈ U ∧ y ∉ U ∧ y ≠ z ∧ clash x y := by
    intro U a ha ua b hb ub z zb
    obtain ⟨l, hl⟩ := del b hb
    obtain ⟨r, hr⟩ := del a ha
    by_contra absent
    let p := Equiv.swap (r z) (l z)
    have left : ∀ x ∈ S, x ∈ U → x ∈ S.erase b :=
      fun x hx ux => mem_erase.mpr ⟨fun eq => ub (eq ▸ ux),hx⟩
    have right : ∀ x ∈ S, x ∉ U → x ∈ S.erase a :=
      fun x hx ux => mem_erase.mpr ⟨fun eq => ux (eq.symm ▸ ua),hx⟩
    have bridge : ∀ x ∈ S, ∀ y ∈ S, x ∈ U → y ∉ U → clash x y → l x ≠ p (r y) := by
      intro x hx y hy ux uy h
      have yz : y = z := by
        by_contra ne
        exact absent ⟨x,hx,y,hy,ux,uy,ne,h⟩
      subst y
      unfold p
      rw [Equiv.swap_apply_left]
      exact hl x (left x hx ux) z (mem_erase.mpr ⟨zb,hy⟩) h
    apply no
    refine ⟨fun x => if x ∈ U then l x else p (r x), ?_⟩
    intro x hx y hy h
    by_cases ux : x ∈ U <;> by_cases uy : y ∈ U <;> simp only [ux,uy,↓reduceIte]
    · exact hl x (left x hx ux) y (left y hy uy) h
    · exact bridge x hx y hy ux uy h
    · exact (bridge y hy x hx uy ux (rev h)).symm
    · exact p.injective.ne (hr x (right x hx ux) y (right y hy uy) h)
  obtain ⟨e, _, c, i, j, U, hc, _, inside, outside, cross⟩ :=
    cut V G conn bip hd S large pair dense distinguish links del
  let d := fun a => if a ∈ U then Equiv.swap i j (c a) else c a
  have across : ∀ a ∈ S.erase e, ∀ b ∈ S.erase e, a ∈ U → b ∉ U →
      clash a b → Equiv.swap i j (c a) ≠ c b := by
    intro a ha b hb hu hv h eq
    by_cases ai : c a = i
    · rw [ai, Equiv.swap_apply_left] at eq
      exact cross a ha b hb hu hv h (Or.inl ⟨ai,eq.symm⟩)
    by_cases aj : c a = j
    · rw [aj, Equiv.swap_apply_right] at eq
      exact cross a ha b hb hu hv h (Or.inr ⟨aj,eq.symm⟩)
    rw [Equiv.swap_apply_of_ne_of_ne ai aj] at eq
    exact hc a ha b hb h eq
  have hd' : proper (S.erase e) d := by
    intro a ha b hb h
    unfold d
    by_cases hu : a ∈ U <;> by_cases hv : b ∈ U <;> simp only [hu,hv,↓reduceIte]
    · exact (Equiv.swap i j).injective.ne (hc a ha b hb h)
    · exact across a ha b hb hu hv h
    · exact (across b hb a ha hv hu (rev h)).symm
    · exact hc a ha b hb h
  apply no
  apply fill hd' i
  intro a ha h eq
  unfold d at eq
  split at eq
  · rename_i hu
    exact outside a ha h ((Equiv.swap i j).injective
      (eq.trans (Equiv.swap_apply_right i j).symm)) hu
  · rename_i hu
    exact hu (inside a ha h eq)

end OMA.R_opg_strong_edge_colouring_conjecture_R3_H3_R1
