import OMAStatements.S_mo_320282_c2

/-!
Proof of `mo-320282-c2`: the Total Colouring Conjecture passes to Cartesian products and to
Cayley graphs of products of cyclic groups (Zmazek–Žerovnik 2002), extended to infinite graphs of
bounded degree via Tychonoff compactness and finite Vizing's theorem (Misra–Gries fan + Kempe
chain argument).
-/

namespace OMAProof_mo_320282_c2

open SimpleGraph OMA.S_mo_320282_c2

/-! ### Part 1: Finite Vizing's Theorem (Misra–Gries) -/

section VizingFinite

variable {V : Type} [Fintype V] [DecidableEq V]

private def ValidEdgeCol (G : SimpleGraph V) {d : ℕ} (C : Sym2 V → Option (Fin (d + 1))) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → ∀ c, C s(u, v) = some c → C s(u, w) ≠ some c

private def FreeAt (G : SimpleGraph V) {d : ℕ} (C : Sym2 V → Option (Fin (d + 1)))
    (v : V) (c : Fin (d + 1)) : Prop :=
  ∀ w, G.Adj v w → C s(v, w) ≠ some c

omit [DecidableEq V] in
private lemma exists_freeAt (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ d)
    (C : Sym2 V → Option (Fin (d + 1))) (v : V) :
    ∃ c : Fin (d + 1), FreeAt G C v c := by
  classical
  let used : Finset (Fin (d + 1)) :=
    (G.neighborFinset v).biUnion fun w => (C s(v, w)).toFinset
  have hcard : used.card ≤ d := by
    calc used.card
        ≤ ∑ w ∈ G.neighborFinset v, ((C s(v, w)).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset v, 1 := by
          refine Finset.sum_le_sum fun w _ => ?_
          cases C s(v, w) <;> simp
      _ = (G.neighborFinset v).card := by simp
      _ ≤ d := hdeg v
  have hlt : used.card < (Finset.univ : Finset (Fin (d + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun w hw hEq => hc ?_⟩
  refine Finset.mem_biUnion.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw, ?_⟩
  simp [hEq]

private def kempeGraph (G : SimpleGraph V) {d : ℕ}
    (C : Sym2 V → Option (Fin (d + 1))) (a b : Fin (d + 1)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (C s(u, v) = some a ∨ C s(u, v) = some b)
  symm := ⟨fun u v ⟨h1, h2⟩ => by
    rw [Sym2.eq_swap]
    exact ⟨h1.symm, h2⟩⟩
  loopless := ⟨fun u ⟨h1, _⟩ => G.ne_of_adj h1 rfl⟩

omit [Fintype V] in
private lemma kempe_adj_at_most_two {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} (hV : ValidEdgeCol G C) {a b : Fin (d + 1)}
    {u v₁ v₂ v₃ : V}
    (h1 : (kempeGraph G C a b).Adj u v₁)
    (h2 : (kempeGraph G C a b).Adj u v₂)
    (h3 : (kempeGraph G C a b).Adj u v₃) :
    v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
  by_contra h
  push Not at h
  obtain ⟨h12, h13, h23⟩ := h
  rcases h1.2 with ha1 | hb1 <;> rcases h2.2 with ha2 | hb2 <;> rcases h3.2 with ha3 | hb3
  · exact hV u v₁ v₂ h1.1 h2.1 h12 a ha1 ha2
  · exact hV u v₁ v₂ h1.1 h2.1 h12 a ha1 ha2
  · exact hV u v₁ v₃ h1.1 h3.1 h13 a ha1 ha3
  · exact hV u v₂ v₃ h2.1 h3.1 h23 b hb2 hb3
  · exact hV u v₂ v₃ h2.1 h3.1 h23 a ha2 ha3
  · exact hV u v₁ v₃ h1.1 h3.1 h13 b hb1 hb3
  · exact hV u v₁ v₂ h1.1 h2.1 h12 b hb1 hb2
  · exact hV u v₁ v₂ h1.1 h2.1 h12 b hb1 hb2

omit [Fintype V] in
private lemma kempe_adj_at_most_one_of_free {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} (hV : ValidEdgeCol G C) {a b : Fin (d + 1)}
    {u v₁ v₂ : V} (hf : FreeAt G C u a ∨ FreeAt G C u b)
    (h1 : (kempeGraph G C a b).Adj u v₁) (h2 : (kempeGraph G C a b).Adj u v₂) :
    v₁ = v₂ := by
  by_contra hne
  rcases hf with hfa | hfb
  · have hb1 : C s(u, v₁) = some b := h1.2.resolve_left (hfa v₁ h1.1)
    have hb2 : C s(u, v₂) = some b := h2.2.resolve_left (hfa v₂ h2.1)
    exact hV u v₁ v₂ h1.1 h2.1 hne b hb1 hb2
  · have ha1 : C s(u, v₁) = some a := h1.2.resolve_right (hfb v₁ h1.1)
    have ha2 : C s(u, v₂) = some a := h2.2.resolve_right (hfb v₂ h2.1)
    exact hV u v₁ v₂ h1.1 h2.1 hne a ha1 ha2

omit [Fintype V] [DecidableEq V] in
private lemma path_getVert_inj {H : SimpleGraph V} {x y : V} {p : H.Walk x y} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  have hi' : i < p.support.length := by rw [Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [Walk.length_support]; omega
  have h1 : p.support[i]'hi' = p.support[j]'hj' := by
    rw [← Walk.getVert_eq_support_getElem p hi, ← Walk.getVert_eq_support_getElem p hj]
    exact heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp h1

omit [Fintype V] in
private lemma kempe_at_most_one_other_endpoint {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} (hV : ValidEdgeCol G C) {a b : Fin (d + 1)}
    {x u w : V} (hfx : FreeAt G C x a ∨ FreeAt G C x b)
    (hfu : FreeAt G C u a ∨ FreeAt G C u b)
    (hfw : FreeAt G C w a ∨ FreeAt G C w b)
    (hux : u ≠ x) (hwx : w ≠ x) (huw : u ≠ w) :
    ¬ ((kempeGraph G C a b).Reachable x u ∧ (kempeGraph G C a b).Reachable x w) := by
  rintro ⟨hru, hrw⟩
  let H := kempeGraph G C a b
  obtain ⟨p, hp⟩ := hru.exists_isPath
  obtain ⟨q, hq⟩ := hrw.exists_isPath
  have hagree : ∀ k, k ≤ p.length → k ≤ q.length → p.getVert k = q.getVert k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkp hkq
      rcases k with _ | k
      · simp
      · rcases k with _ | k
        · have hp0 : H.Adj x (p.getVert 1) := by
            simpa using p.adj_getVert_succ (show 0 < p.length by omega)
          have hq0 : H.Adj x (q.getVert 1) := by
            simpa using q.adj_getVert_succ (show 0 < q.length by omega)
          exact kempe_adj_at_most_one_of_free hV hfx hp0 hq0
        · have hprev : p.getVert k = q.getVert k := ih k (by omega) (by omega) (by omega)
          have hcur : p.getVert (k + 1) = q.getVert (k + 1) := ih (k + 1) (by omega) (by omega) (by omega)
          have ha1 : H.Adj (p.getVert (k + 1)) (p.getVert k) := (p.adj_getVert_succ (by omega)).symm
          have ha2 : H.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) := p.adj_getVert_succ (by omega)
          have ha3 : H.Adj (p.getVert (k + 1)) (q.getVert (k + 2)) := by
            rw [hcur]; exact q.adj_getVert_succ (by omega)
          rcases kempe_adj_at_most_two hV ha1 ha2 ha3 with h12 | h13 | h23
          · exfalso
            have := path_getVert_inj hp (by omega) (by omega) h12
            omega
          · exfalso
            rw [hprev] at h13
            have := path_getVert_inj hq (by omega) (by omega) h13
            omega
          · exact h23
  by_cases hlen : p.length ≤ q.length
  · have hlt : p.length < q.length := by
      rcases lt_or_eq_of_le hlen with h | h
      · exact h
      · exfalso
        have := hagree p.length le_rfl (by omega)
        rw [Walk.getVert_length, h, Walk.getVert_length] at this
        exact huw this
    have hp_pos : 0 < p.length := by
      by_contra h0
      have hz : p.length = 0 := by omega
      have : x = u := by
        calc x = p.getVert 0 := by simp
          _ = p.getVert p.length := by rw [hz]
          _ = u := p.getVert_length
      exact hux this.symm
    have hqu : q.getVert p.length = u := by
      rw [← hagree p.length le_rfl (by omega), Walk.getVert_length]
    have ha1 : H.Adj u (q.getVert (p.length - 1)) := by
      have h := q.adj_getVert_succ (show p.length - 1 < q.length by omega)
      rw [show p.length - 1 + 1 = p.length by omega, hqu] at h
      exact h.symm
    have ha2 : H.Adj u (q.getVert (p.length + 1)) := by
      have h := q.adj_getVert_succ hlt
      rwa [hqu] at h
    have heq := kempe_adj_at_most_one_of_free hV hfu ha1 ha2
    have := path_getVert_inj hq (by omega) (by omega) heq
    omega
  · have hlt : q.length < p.length := by omega
    have hq_pos : 0 < q.length := by
      by_contra h0
      have hz : q.length = 0 := by omega
      have : x = w := by
        calc x = q.getVert 0 := by simp
          _ = q.getVert q.length := by rw [hz]
          _ = w := q.getVert_length
      exact hwx this.symm
    have hpw : p.getVert q.length = w := by
      rw [hagree q.length (by omega) le_rfl, Walk.getVert_length]
    have ha1 : H.Adj w (p.getVert (q.length - 1)) := by
      have h := p.adj_getVert_succ (show q.length - 1 < p.length by omega)
      rw [show q.length - 1 + 1 = q.length by omega, hpw] at h
      exact h.symm
    have ha2 : H.Adj w (p.getVert (q.length + 1)) := by
      have h := p.adj_getVert_succ hlt
      rwa [hpw] at h
    have heq := kempe_adj_at_most_one_of_free hV hfw ha1 ha2
    have := path_getVert_inj hp (by omega) (by omega) heq
    omega

private noncomputable def kempeSwap (G : SimpleGraph V) {d : ℕ}
    (C : Sym2 V → Option (Fin (d + 1))) (a b : Fin (d + 1)) (x : V) :
    Sym2 V → Option (Fin (d + 1)) := by
  classical
  exact fun e =>
    if ∃ u ∈ e, (kempeGraph G C a b).Reachable x u then
      match C e with
      | some c => if c = a then some b else if c = b then some a else some c
      | none => none
    else C e

private lemma kempeSwap_none (G : SimpleGraph V) {d : ℕ}
    (C : Sym2 V → Option (Fin (d + 1))) (a b : Fin (d + 1)) (x : V) (e : Sym2 V) :
    kempeSwap G C a b x e = none ↔ C e = none := by
  classical
  unfold kempeSwap
  split_ifs with h
  · cases C e with
    | none => simp
    | some c => dsimp only; split_ifs <;> simp
  · rfl

private lemma kempeSwap_other (G : SimpleGraph V) {d : ℕ}
    (C : Sym2 V → Option (Fin (d + 1))) (a b c : Fin (d + 1)) (hca : c ≠ a) (hcb : c ≠ b)
    (x : V) (e : Sym2 V) :
    kempeSwap G C a b x e = some c ↔ C e = some c := by
  classical
  unfold kempeSwap
  split_ifs with h
  · cases hCe : C e with
    | none => simp
    | some c' =>
      by_cases h1 : c' = a
      · subst h1; simp [hcb.symm, hca.symm]
      · by_cases h2 : c' = b
        · subst h2; simp [h1, hca.symm, hcb.symm]
        · simp [h1, h2]
  · rfl

private lemma kempeSwap_at_in {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {a b : Fin (d + 1)} {x u v : V}
    (hru : (kempeGraph G C a b).Reachable x u) :
    kempeSwap G C a b x s(u, v) =
      match C s(u, v) with
      | some c => if c = a then some b else if c = b then some a else some c
      | none => none := by
  classical
  unfold kempeSwap
  rw [if_pos ⟨u, Sym2.mem_mk_left u v, hru⟩]

private lemma kempeSwap_at_out_ab {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {a b : Fin (d + 1)} {x u v : V}
    (hG : G.Adj u v) (hnu : ¬ (kempeGraph G C a b).Reachable x u)
    (hab : C s(u, v) = some a ∨ C s(u, v) = some b) :
    kempeSwap G C a b x s(u, v) = C s(u, v) := by
  classical
  unfold kempeSwap
  rw [if_neg]
  rintro ⟨z, hz, hrz⟩
  rw [Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · exact hnu hrz
  · exact hnu (hrz.trans (SimpleGraph.Adj.reachable ⟨hG.symm, by rwa [Sym2.eq_swap]⟩))

private lemma kempeSwap_at_out_eq {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {a b : Fin (d + 1)} {x u v : V}
    (hG : G.Adj u v) (hnu : ¬ (kempeGraph G C a b).Reachable x u) :
    kempeSwap G C a b x s(u, v) = C s(u, v) := by
  by_cases hab : C s(u, v) = some a ∨ C s(u, v) = some b
  · exact kempeSwap_at_out_ab hG hnu hab
  · push Not at hab
    cases hCe : C s(u, v) with
    | none => exact (kempeSwap_none G C a b x s(u, v)).mpr hCe
    | some c =>
      have hca : c ≠ a := fun h => hab.1 (by rw [hCe, h])
      have hcb : c ≠ b := fun h => hab.2 (by rw [hCe, h])
      exact (kempeSwap_other G C a b c hca hcb x s(u, v)).mpr hCe

private lemma kempeSwap_valid {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} (hV : ValidEdgeCol G C)
    (a b : Fin (d + 1)) (x : V) :
    ValidEdgeCol G (kempeSwap G C a b x) := by
  intro u v w huv huw hvw c h1 h2
  by_cases hru : (kempeGraph G C a b).Reachable x u
  · rw [kempeSwap_at_in hru] at h1 h2
    cases hCv : C s(u, v) with
    | none => simp [hCv] at h1
    | some cv =>
      cases hCw : C s(u, w) with
      | none => simp [hCw] at h2
      | some cw =>
        simp only [hCv] at h1
        simp only [hCw] at h2
        have hcvw : cv = cw := by
          split_ifs at h1 h2 <;> simp_all
        subst hcvw
        exact hV u v w huv huw hvw cv hCv hCw
  · rw [kempeSwap_at_out_eq huv hru] at h1
    rw [kempeSwap_at_out_eq huw hru] at h2
    exact hV u v w huv huw hvw c h1 h2

private lemma kempeSwap_free_in {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {a b : Fin (d + 1)} {x u : V}
    (hru : (kempeGraph G C a b).Reachable x u) :
    (FreeAt G (kempeSwap G C a b x) u b ↔ FreeAt G C u a) ∧
    (FreeAt G (kempeSwap G C a b x) u a ↔ FreeAt G C u b) := by
  by_cases hab : a = b
  · subst hab
    constructor <;> constructor <;> intro h w hw hEq
    · exact h w hw (by rw [kempeSwap_at_in hru, hEq]; simp)
    · rw [kempeSwap_at_in hru] at hEq
      cases hC : C s(u, w) with
      | none => simp [hC] at hEq
      | some c => simp only [hC] at hEq; split_ifs at hEq <;> simp_all [h w hw]
    · exact h w hw (by rw [kempeSwap_at_in hru, hEq]; simp)
    · rw [kempeSwap_at_in hru] at hEq
      cases hC : C s(u, w) with
      | none => simp [hC] at hEq
      | some c => simp only [hC] at hEq; split_ifs at hEq <;> simp_all [h w hw]
  · constructor <;> constructor <;> intro h w hw hEq
    · exact h w hw (by rw [kempeSwap_at_in hru, hEq]; simp)
    · rw [kempeSwap_at_in hru] at hEq
      cases hC : C s(u, w) with
      | none => simp [hC] at hEq
      | some c =>
        simp only [hC] at hEq
        split_ifs at hEq with h1 h2
        · subst h1; exact h w hw hC
        · simp [hab] at hEq
        · simp [h2] at hEq
    · exact h w hw (by rw [kempeSwap_at_in hru, hEq]; simp [Ne.symm hab])
    · rw [kempeSwap_at_in hru] at hEq
      cases hC : C s(u, w) with
      | none => simp [hC] at hEq
      | some c =>
        simp only [hC] at hEq
        split_ifs at hEq with h1 h2
        · simp [Ne.symm hab] at hEq
        · subst h2; exact h w hw hC
        · simp [h1] at hEq

private lemma kempeSwap_free_out {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {a b c : Fin (d + 1)} {x u : V}
    (hnu : ¬ (kempeGraph G C a b).Reachable x u) :
    FreeAt G (kempeSwap G C a b x) u c ↔ FreeAt G C u c := by
  constructor <;> intro h w hw hEq
  · exact h w hw (by rw [kempeSwap_at_out_eq hw hnu]; exact hEq)
  · rw [kempeSwap_at_out_eq hw hnu] at hEq
    exact h w hw hEq

private def IsFan (G : SimpleGraph V) {d : ℕ} (C : Sym2 V → Option (Fin (d + 1)))
    (x y₀ : V) (L : List V) : Prop :=
  L.Nodup ∧ (∀ y ∈ L, G.Adj x y) ∧ L.head? = some y₀ ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length),
    ∃ c : Fin (d + 1), C s(x, L[i + 1]'hi) = some c ∧ FreeAt G C (L[i]'(by omega)) c

private noncomputable def rotateFan {d : ℕ}
    (C : Sym2 V → Option (Fin (d + 1))) (x : V) (L : List V) (c0 : Fin (d + 1)) :
    Sym2 V → Option (Fin (d + 1)) := by
  classical
  exact fun e =>
    if h : ∃ i : Fin L.length, e = s(x, L[i.1]) then
      let i := Classical.choose h
      if hi : i.1 + 1 < L.length then C s(x, L[i.1 + 1]'hi) else some c0
    else C e

omit [Fintype V] in
private lemma rotateFan_at_mem {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {x : V} {L : List V} {c0 : Fin (d + 1)}
    (hnodup : L.Nodup) (hadj : ∀ y ∈ L, G.Adj x y) (i : Fin L.length) :
    rotateFan C x L c0 s(x, L[i.1]) =
      if hi : i.1 + 1 < L.length then C s(x, L[i.1 + 1]'hi) else some c0 := by
  classical
  have hex : ∃ j : Fin L.length, s(x, L[i.1]) = s(x, L[j.1]) := ⟨i, rfl⟩
  unfold rotateFan
  rw [dif_pos hex]
  have huniq : Classical.choose hex = i := by
    have hch := Classical.choose_spec hex
    rw [Sym2.eq_iff] at hch
    rcases hch with ⟨_, heq⟩ | ⟨hx, _⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq.symm)
    · exfalso; exact G.ne_of_adj (hadj _ (List.getElem_mem _)) hx
  rw [huniq]

omit [Fintype V] in
private lemma rotateFan_outside {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {x : V} {L : List V} {c0 : Fin (d + 1)} {e : Sym2 V}
    (hout : ∀ i : Fin L.length, e ≠ s(x, L[i.1])) :
    rotateFan C x L c0 e = C e := by
  classical
  unfold rotateFan
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hout i hi

private noncomputable def uncoloredCount (G : SimpleGraph V) {d : ℕ}
    (C : Sym2 V → Option (Fin (d + 1))) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet ∧ C e = none).card

omit [DecidableEq V] in
private lemma uncoloredCount_eq_zero_iff (G : SimpleGraph V) {d : ℕ}
    (C : Sym2 V → Option (Fin (d + 1))) :
    uncoloredCount G C = 0 ↔ ∀ e ∈ G.edgeSet, C e ≠ none := by
  classical
  unfold uncoloredCount
  simp [Finset.filter_eq_empty_iff]

private lemma rotateFan_valid_and_decreases {G : SimpleGraph V} {d : ℕ}
    {C : Sym2 V → Option (Fin (d + 1))} {x y₀ : V} {L : List V} {c0 : Fin (d + 1)}
    (hV : ValidEdgeCol G C) (hnone : C s(x, y₀) = none)
    (hfan : IsFan G C x y₀ L)
    (hfx : FreeAt G C x c0)
    (hflast : FreeAt G C (L[L.length - 1]'(by cases L with | nil => simp [IsFan] at hfan | cons _ tl => simp only [List.length_cons]; omega)) c0) :
    ValidEdgeCol G (rotateFan C x L c0) ∧
    uncoloredCount G (rotateFan C x L c0) < uncoloredCount G C := by
  classical
  obtain ⟨hnodup, hadj, hhead, hstep⟩ := hfan
  have hLpos : 0 < L.length := by
    rcases L with _ | ⟨_, _⟩
    · simp at hhead
    · simp
  let C' := rotateFan C x L c0
  have hC'_at : ∀ i : Fin L.length, C' s(x, L[i.1]) =
      if hi : i.1 + 1 < L.length then C s(x, L[i.1 + 1]'hi) else some c0 :=
    fun i => rotateFan_at_mem hnodup hadj i
  have hC'_val_at : ∀ u v, G.Adj u v → C' s(u, v) ≠ C s(u, v) →
      ∃ i : Fin L.length, s(u, v) = s(x, L[i.1]) := by
    intro u v _ hne
    by_contra h
    push Not at h
    exact hne (rotateFan_outside h)
  -- Check validity
  have hvalid : ValidEdgeCol G C' := by
    intro u v w huv huw hvw c h1 h2
    by_cases hux : u = x
    · subst hux
      -- Both edges are incident to x!
      have get_orig : ∀ z, G.Adj u z → C' s(u, z) = some c →
          (c = c0 ∧ ∃ i : Fin L.length, i.1 + 1 = L.length ∧ z = L[i.1]) ∨
          (∃ z', G.Adj u z' ∧ C s(u, z') = some c ∧
            (z' = z ∧ z ∉ L ∨ ∃ i : Fin L.length, ∃ hi : i.1 + 1 < L.length, z = L[i.1] ∧ z' = L[i.1 + 1]'hi)) := by
        intro z huz hCz
        by_cases hzL : z ∈ L
        · obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hzL
          let fi : Fin L.length := ⟨i, hi_len⟩
          rw [hC'_at fi] at hCz
          by_cases hi : i + 1 < L.length
          · rw [dif_pos hi] at hCz
            right
            exact ⟨L[i + 1]'hi, hadj _ (List.getElem_mem _), hCz, Or.inr ⟨fi, hi, rfl, rfl⟩⟩
          · rw [dif_neg hi] at hCz
            left
            exact ⟨(Option.some.inj hCz).symm, fi, by change i + 1 = L.length; omega, rfl⟩
        · have hout : ∀ i : Fin L.length, s(u, z) ≠ s(u, L[i.1]) := by
            intro i heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨hxu, _⟩
            · exact hzL (List.getElem_mem _)
            · exact G.ne_of_adj (hadj _ (List.getElem_mem _)) hxu
          rw [show C' s(u, z) = C s(u, z) from rotateFan_outside hout] at hCz
          right
          exact ⟨z, huz, hCz, Or.inl ⟨rfl, hzL⟩⟩
      rcases get_orig v huv h1 with ⟨rfl, iv, hiv, rfl⟩ | ⟨v', hv'adj, hv'C, hv'case⟩
      · rcases get_orig w huw h2 with ⟨_, iw, hiw, rfl⟩ | ⟨w', hw'adj, hw'C, _⟩
        · have : iv.1 = iw.1 := by omega
          exact hvw (by congr 1)
        · exact hfx w' hw'adj hw'C
      · rcases get_orig w huw h2 with ⟨rfl, _, _, _⟩ | ⟨w', hw'adj, hw'C, hw'case⟩
        · exact hfx v' hv'adj hv'C
        · have hv'w' : v' = w' := by
            by_contra hne
            exact hV u v' w' hv'adj hw'adj hne c hv'C hw'C
          subst hv'w'
          rcases hv'case with ⟨rfl, hvL⟩ | ⟨iv, hiv, rfl, hveq⟩ <;>
            rcases hw'case with ⟨rfl, hwL⟩ | ⟨iw, hiw, rfl, hweq⟩
          · exact hvw rfl
          · exact hvL (hweq ▸ List.getElem_mem _)
          · exact hwL (hveq ▸ List.getElem_mem _)
          · have hidx : iv.1 + 1 = iw.1 + 1 :=
              (List.Nodup.getElem_inj_iff hnodup).mp (hveq.symm.trans hweq)
            have : iv.1 = iw.1 := by omega
            exact hvw (by congr 1)
    · -- u ≠ x: at most one edge incident to u can have endpoint x!
      have not_both : ¬ ((∃ i : Fin L.length, s(u, v) = s(x, L[i.1])) ∧
                         (∃ j : Fin L.length, s(u, w) = s(x, L[j.1]))) := by
        rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        rw [Sym2.eq_iff] at hi hj
        rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hux h1
        · rcases hj with ⟨h3, _⟩ | ⟨_, h4⟩
          · exact hux h3
          · exact hvw (h2.trans h4.symm)
      by_cases h1in : ∃ i : Fin L.length, s(u, v) = s(x, L[i.1])
      · have h2out : ∀ j : Fin L.length, s(u, w) ≠ s(x, L[j.1]) :=
          fun j hj => not_both ⟨h1in, ⟨j, hj⟩⟩
        rw [show C' s(u, w) = C s(u, w) from rotateFan_outside h2out] at h2
        obtain ⟨i, hi⟩ := h1in
        have huL : u = L[i.1] ∧ v = x := by
          rw [Sym2.eq_iff] at hi
          rcases hi with ⟨hux', _⟩ | ⟨h1', h2'⟩
          · exact (hux hux').elim
          · exact ⟨h1', h2'⟩
        rcases huL with ⟨rfl, rfl⟩
        rw [Sym2.eq_swap, hC'_at i] at h1
        by_cases hilt : i.1 + 1 < L.length
        · rw [dif_pos hilt] at h1
          obtain ⟨c', hc', hfree'⟩ := hstep i.1 hilt
          have hcc' : c' = c := Option.some.inj (hc'.symm.trans h1)
          subst hcc'
          exact hfree' w huw h2
        · rw [dif_neg hilt] at h1
          have hcc0 : c0 = c := Option.some.inj h1
          subst hcc0
          have hilast : i.1 = L.length - 1 := by omega
          have hfl : FreeAt G C (L[i.1]) c0 := by convert hflast using 2
          exact hfl w huw h2
      · by_cases h2in : ∃ j : Fin L.length, s(u, w) = s(x, L[j.1])
        · have h1out : ∀ i : Fin L.length, s(u, v) ≠ s(x, L[i.1]) :=
            fun i hi => h1in ⟨i, hi⟩
          rw [show C' s(u, v) = C s(u, v) from rotateFan_outside h1out] at h1
          obtain ⟨j, hj⟩ := h2in
          have huL : u = L[j.1] ∧ w = x := by
            rw [Sym2.eq_iff] at hj
            rcases hj with ⟨hux', _⟩ | ⟨h1', h2'⟩
            · exact (hux hux').elim
            · exact ⟨h1', h2'⟩
          rcases huL with ⟨rfl, rfl⟩
          rw [Sym2.eq_swap, hC'_at j] at h2
          by_cases hjlt : j.1 + 1 < L.length
          · rw [dif_pos hjlt] at h2
            obtain ⟨c', hc', hfree'⟩ := hstep j.1 hjlt
            have hcc' : c' = c := Option.some.inj (hc'.symm.trans h2)
            subst hcc'
            exact hfree' v huv h1
          · rw [dif_neg hjlt] at h2
            have hcc0 : c0 = c := Option.some.inj h2
            subst hcc0
            have hjlast : j.1 = L.length - 1 := by omega
            have hfl : FreeAt G C (L[j.1]) c0 := by convert hflast using 2
            exact hfl v huv h1
        · rw [show C' s(u, v) = C s(u, v) from rotateFan_outside (fun i hi => h1in ⟨i, hi⟩)] at h1
          rw [show C' s(u, w) = C s(u, w) from rotateFan_outside (fun j hj => h2in ⟨j, hj⟩)] at h2
          exact hV u v w huv huw hvw c h1 h2
  -- Check uncoloredCount strictly decreases
  refine ⟨hvalid, ?_⟩
  unfold uncoloredCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(x, y₀), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hnone⟩
      have hy0L : y₀ ∈ L := List.mem_of_head? hhead
      exact hadj y₀ hy0L
    · rw [Finset.mem_filter]
      rintro ⟨_, _, hC'0⟩
      have hy0eq : L[0]'hLpos = y₀ := by
        rcases L with _ | ⟨a, tl⟩
        · simp at hhead
        · simp at hhead; exact hhead
      change C' s(x, y₀) = none at hC'0
      rw [← hy0eq, hC'_at ⟨0, hLpos⟩] at hC'0
      by_cases h1 : 0 + 1 < L.length
      · rw [dif_pos h1] at hC'0
        obtain ⟨c', hc', _⟩ := hstep 0 h1
        rw [hc'] at hC'0; simp at hC'0
      · rw [dif_neg h1] at hC'0; simp at hC'0
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, he.2.1, ?_⟩
    by_cases hin : ∃ i : Fin L.length, e = s(x, L[i.1])
    · exfalso
      obtain ⟨i, rfl⟩ := hin
      have hCe : C' s(x, L[i.1]) = none := he.2.2
      rw [hC'_at i] at hCe
      by_cases hi : i.1 + 1 < L.length
      · rw [dif_pos hi] at hCe
        obtain ⟨c', hc', _⟩ := hstep i.1 hi
        rw [hc'] at hCe; simp at hCe
      · rw [dif_neg hi] at hCe; simp at hCe
    · rw [rotateFan_outside (fun i hi => hin ⟨i, hi⟩)] at he
      exact he.2.2

private lemma vizing_step (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ d)
    (C : Sym2 V → Option (Fin (d + 1))) (hV : ValidEdgeCol G C)
    (x y₀ : V) (hxy : G.Adj x y₀) (hnone : C s(x, y₀) = none) :
    ∃ C' : Sym2 V → Option (Fin (d + 1)),
      ValidEdgeCol G C' ∧ uncoloredCount G C' < uncoloredCount G C := by
  classical
  -- Obtain a maximal fan starting with [y₀]
  have hex_max : ∃ L : List V, IsFan G C x y₀ L ∧ ∀ z : V, ¬ IsFan G C x y₀ (L ++ [z]) := by
    have hbound : ∀ L : List V, IsFan G C x y₀ L → L.length ≤ Fintype.card V :=
      fun L hL => hL.1.length_le_card
    suffices ∀ m (L : List V), IsFan G C x y₀ L → Fintype.card V - L.length ≤ m →
        ∃ L', IsFan G C x y₀ L' ∧ ∀ z, ¬ IsFan G C x y₀ (L' ++ [z]) by
      refine this (Fintype.card V) [y₀] ?_ (by omega)
      refine ⟨List.nodup_singleton y₀, fun y hy => by simp at hy; subst hy; exact hxy, rfl, ?_⟩
      intro i hi; simp at hi
    intro m
    induction m with
    | zero =>
      intro L hL hm
      refine ⟨L, hL, fun z hz => ?_⟩
      have := hbound (L ++ [z]) hz
      simp at this
      omega
    | succ m ih =>
      intro L hL hm
      by_cases hex : ∃ z, IsFan G C x y₀ (L ++ [z])
      · obtain ⟨z, hz⟩ := hex
        exact ih (L ++ [z]) hz (by simp; omega)
      · push Not at hex
        exact ⟨L, hL, hex⟩
  obtain ⟨L, hfan, hmax⟩ := hex_max
  have hLpos : 0 < L.length := by
    rcases L with _ | ⟨_, _⟩
    · simp [IsFan] at hfan
    · simp
  let m := L.length - 1
  have hm : m < L.length := by omega
  obtain ⟨c, hfc⟩ := exists_freeAt G hdeg C x
  obtain ⟨c', hfc'⟩ := exists_freeAt G hdeg C (L[m]'hm)
  by_cases hfx : FreeAt G C x c'
  · exact ⟨rotateFan C x L c', rotateFan_valid_and_decreases hV hnone hfan hfx hfc'⟩
  · -- c' is used at x on some edge s(x, w)
    have hne_cc' : c ≠ c' := fun h => hfx (h ▸ hfc)
    unfold FreeAt at hfx
    push Not at hfx
    obtain ⟨w, hxw, hCw⟩ := hfx
    have hwL : w ∈ L := by
      by_contra hnot
      apply hmax w
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨hfan.1, List.nodup_singleton w, fun a ha b hb => by
          simp at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩
      · intro y hy
        simp at hy
        rcases hy with hy | rfl
        · exact hfan.2.1 y hy
        · exact hxw
      · rcases L with _ | ⟨a, tl⟩
        · simp [IsFan] at hfan
        · simpa using hfan.2.2.1
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < L.length
        · obtain ⟨ci, hci, hfi⟩ := hfan.2.2.2 i hilt
          refine ⟨ci, ?_, ?_⟩
          · rw [List.getElem_append_left hilt]; exact hci
          · rw [List.getElem_append_left (by omega)]; exact hfi
        · have him : i = m := by omega
          refine ⟨c', ?_, ?_⟩
          · rw [List.getElem_append_right (by omega)]
            have : i + 1 - L.length = 0 := by omega
            simp only [this, List.getElem_singleton]
            exact hCw
          · rw [List.getElem_append_left (by omega)]
            simpa [him] using hfc'
    obtain ⟨k, hklt, hLk⟩ := List.mem_iff_getElem.mp hwL
    have hkpos : 0 < k := by
      by_contra hk0
      have hz : k = 0 := by omega
      have hL0 : L[0]'hLpos = y₀ := by
        rcases L with _ | ⟨a, tl⟩
        · simp [IsFan] at hfan
        · simpa using hfan.2.2.1
      have hwy0 : w = y₀ := by rw [← hLk, ← hL0]; congr 1
      rw [hwy0, hnone] at hCw; simp at hCw
    have hkltm : k < m := by
      by_contra hge
      have hkm : k = m := by omega
      have hwm : w = L[m]'hm := by rw [← hLk]; congr 1
      exact hfc' x (hwm ▸ hxw.symm) (by rw [← hwm, Sym2.eq_swap]; exact hCw)
    -- Perform Kempe (c, c') swap on Comp(x)!
    let C1 := kempeSwap G C c c' x
    have hV1 : ValidEdgeCol G C1 := kempeSwap_valid hV c c' x
    have hnone1 : C1 s(x, y₀) = none := (kempeSwap_none G C c c' x _).mpr hnone
    have hcnt1 : uncoloredCount G C1 = uncoloredCount G C := by
      unfold uncoloredCount
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, C1, kempeSwap_none]
    have hfx1 : FreeAt G C1 x c' :=
      (kempeSwap_free_in (SimpleGraph.Reachable.refl x)).1.mpr hfc
    -- Get the free-color property of L[k - 1]
    have hstepk := hfan.2.2.2 (k - 1) (by omega)
    have hfk1 : FreeAt G C (L[k - 1]'(by omega)) c' := by
      obtain ⟨ck, hck, hfk⟩ := hstepk
      have hck_eq : ck = c' := by
        have hidx : L[k - 1 + 1]'(by omega) = w := by convert hLk using 2; omega
        rw [hidx, hCw] at hck
        exact (Option.some.inj hck).symm
      rwa [← hck_eq]
    -- Helper: for any j < L.length - 1 with j ≠ k - 1, C s(x, L[j+1]) ≠ some c and ≠ some c'
    have hne_step : ∀ j (hj : j + 1 < L.length), j ≠ k - 1 →
        ∀ cj, C s(x, L[j + 1]'hj) = some cj → cj ≠ c ∧ cj ≠ c' := by
      intro j hj hjk cj hcj
      refine ⟨fun h => hfc (L[j + 1]'hj) (hfan.2.1 _ (List.getElem_mem _)) (h ▸ hcj), fun h => ?_⟩
      subst h
      have hne_v : L[j + 1]'hj ≠ w := by
        rw [← hLk]
        intro heq
        have := (List.Nodup.getElem_inj_iff hfan.1).mp heq
        omega
      exact hV x (L[j + 1]'hj) w (hfan.2.1 _ (List.getElem_mem _)) hxw hne_v cj hcj hCw
    by_cases hrk : (kempeGraph G C c c').Reachable x (L[k - 1]'(by omega))
    · -- L[k - 1] is in Comp(x), so L[m] is NOT in Comp(x)!
      have hnm : ¬ (kempeGraph G C c c').Reachable x (L[m]'hm) := by
        intro hrm
        have h1 : L[k - 1]'(by omega) ≠ x := (G.ne_of_adj (hfan.2.1 _ (List.getElem_mem _))).symm
        have h2 : L[m]'hm ≠ x := (G.ne_of_adj (hfan.2.1 _ (List.getElem_mem _))).symm
        have h3 : L[k - 1]'(by omega) ≠ L[m]'hm := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hfan.1).mp heq
          omega
        exact kempe_at_most_one_other_endpoint hV (Or.inl hfc) (Or.inr hfk1) (Or.inr hfc') h1 h2 h3 ⟨hrk, hrm⟩
      have hfan1 : IsFan G C1 x y₀ L := by
        refine ⟨hfan.1, hfan.2.1, hfan.2.2.1, fun i hi => ?_⟩
        by_cases hik : i = k - 1
        · subst hik
          refine ⟨c, ?_, ?_⟩
          · dsimp only [C1]
            rw [kempeSwap_at_in (SimpleGraph.Reachable.refl x)]
            have hidx : L[k - 1 + 1]'hi = w := by convert hLk using 2; omega
            rw [hidx, hCw]
            simp [Ne.symm hne_cc']
          · exact (kempeSwap_free_in hrk).2.mpr hfk1
        · obtain ⟨ci, hci, hfi⟩ := hfan.2.2.2 i hi
          obtain ⟨h1, h2⟩ := hne_step i hi hik ci hci
          refine ⟨ci, (kempeSwap_other G C c c' ci h1 h2 x _).mpr hci, ?_⟩
          intro z hz hEq
          rw [kempeSwap_other G C c c' ci h1 h2 x _] at hEq
          exact hfi z hz hEq
      have hfc'1 : FreeAt G C1 (L[m]'hm) c' := (kempeSwap_free_out hnm).mpr hfc'
      obtain ⟨hv, hdec⟩ := rotateFan_valid_and_decreases hV1 hnone1 hfan1 hfx1 hfc'1
      exact ⟨rotateFan C1 x L c', hv, hcnt1 ▸ hdec⟩
    · -- L[k - 1] is NOT in Comp(x): truncate fan to L' = L.take k!
      let L' := L.take k
      have hL'len : L'.length = k := List.length_take_of_le (by omega)
      have hfan1 : IsFan G C1 x y₀ L' := by
        refine ⟨hfan.1.sublist (List.take_sublist k L),
          fun y hy => hfan.2.1 y (List.mem_of_mem_take hy), ?_, ?_⟩
        · rcases L with _ | ⟨a, tl⟩
          · simp [IsFan] at hfan
          · rcases k with _ | k'
            · omega
            · simpa [L'] using hfan.2.2.1
        · intro i hi
          have hilt : i + 1 < k := by omega
          obtain ⟨ci, hci, hfi⟩ := hfan.2.2.2 i (by omega)
          obtain ⟨h1, h2⟩ := hne_step i (by omega) (by omega) ci hci
          refine ⟨ci, ?_, ?_⟩
          · rw [List.getElem_take]
            exact (kempeSwap_other G C c c' ci h1 h2 x _).mpr hci
          · rw [List.getElem_take]
            intro z hz hEq
            rw [kempeSwap_other G C c c' ci h1 h2 x _] at hEq
            exact hfi z hz hEq
      have hflast1 : FreeAt G C1 (L'[L'.length - 1]'(by omega)) c' := by
        have heq : L'[L'.length - 1]'(by omega) = L[k - 1]'(by omega) := by
          simp only [L', List.getElem_take]
          congr 1
          rw [List.length_take_of_le (by omega)]
        rw [heq]
        exact (kempeSwap_free_out hrk).mpr hfk1
      obtain ⟨hv, hdec⟩ := rotateFan_valid_and_decreases hV1 hnone1 hfan1 hfx1 hflast1
      exact ⟨rotateFan C1 x L' c', hv, hcnt1 ▸ hdec⟩

private theorem vizing_finite (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ d) :
    ∃ e : Sym2 V → Fin (d + 1),
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → e s(u, v) ≠ e s(u, w) := by
  classical
  have hmain : ∀ n (C : Sym2 V → Option (Fin (d + 1))),
      ValidEdgeCol G C → uncoloredCount G C ≤ n →
      ∃ C' : Sym2 V → Option (Fin (d + 1)), ValidEdgeCol G C' ∧ uncoloredCount G C' = 0 := by
    intro n
    induction n with
    | zero => intro C hV h0; exact ⟨C, hV, by omega⟩
    | succ n ih =>
      intro C hV hle
      by_cases hz : uncoloredCount G C = 0
      · exact ⟨C, hV, hz⟩
      · have hex : ∃ e ∈ G.edgeSet, C e = none := by
          by_contra h
          push Not at h
          exact hz ((uncoloredCount_eq_zero_iff G C).mpr h)
        obtain ⟨e, he_edge, he_none⟩ := hex
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := he_edge
          obtain ⟨C1, hV1, hlt1⟩ := vizing_step G hdeg C hV x y hxy he_none
          exact ih C1 hV1 (by omega)
  obtain ⟨C, hV, h0⟩ := hmain (uncoloredCount G (fun _ => none)) (fun _ => none)
    (fun _ _ _ _ _ _ _ h => by simp at h) le_rfl
  refine ⟨fun e => (C e).getD ⟨0, by omega⟩, fun u v w huv huw hvw => ?_⟩
  have hne_none : ∀ a b, G.Adj a b → C s(a, b) ≠ none :=
    fun a b hab => (uncoloredCount_eq_zero_iff G C).mp h0 s(a, b) hab
  obtain ⟨cv, hcv⟩ := Option.ne_none_iff_exists'.mp (hne_none u v huv)
  obtain ⟨cw, hcw⟩ := Option.ne_none_iff_exists'.mp (hne_none u w huw)
  dsimp only
  rw [hcv, hcw]
  simp only [Option.getD_some]
  intro heq; subst heq
  exact hV u v w huv huw hvw cv hcv hcw

private theorem vertex_coloring_finite (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ d) :
    ∃ p : V → Fin (d + 1), ∀ u v, G.Adj u v → p u ≠ p v := by
  classical
  suffices ∀ (A : Finset V), ∃ p : V → Fin (d + 1),
      ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → p u ≠ p v by
    obtain ⟨p, hp⟩ := this Finset.univ
    exact ⟨p, fun u v huv => hp u (Finset.mem_univ _) v (Finset.mem_univ _) huv⟩
  intro A
  induction A using Finset.induction with
  | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨p, hp⟩ := ih
    let used : Finset (Fin (d + 1)) := (G.neighborFinset a).image p
    have hcard : used.card < (Finset.univ : Finset (Fin (d + 1))).card := by
      calc used.card ≤ (G.neighborFinset a).card := Finset.card_image_le
        _ ≤ d := hdeg a
        _ < d + 1 := by omega
        _ = (Finset.univ : Finset (Fin (d + 1))).card := by simp
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Function.update p a c, fun u hu v hv huv => ?_⟩
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact (G.ne_of_adj huv rfl).elim
    · have hne : v ≠ u := (G.ne_of_adj huv).symm
      rw [Function.update_self, Function.update_of_ne hne]
      intro hEq
      exact hc (Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv, hEq.symm⟩)
    · have hne : u ≠ v := G.ne_of_adj huv
      rw [Function.update_of_ne hne, Function.update_self]
      intro hEq
      exact hc (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm, hEq⟩)
    · have h1 : u ≠ a := fun h => ha (h ▸ hu)
      have h2 : v ≠ a := fun h => ha (h ▸ hv)
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hp u hu v hv huv

end VizingFinite

/-! ### Part 2: Compactness Extension to Infinite Graphs of Bounded Degree -/

section InfiniteColoring

private lemma induce_deg_le {V : Type} (G : SimpleGraph V) (d : ℕ)
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ d) (A : Finset V) [DecidableRel (G.induce (A : Set V)).Adj]
    (v : {x // x ∈ (A : Set V)}) :
    ((G.induce (A : Set V)).neighborFinset v).card ≤ d := by
  have hsub : Subtype.val '' ((G.induce (A : Set V)).neighborFinset v : Set {x // x ∈ (A : Set V)}) ⊆ G.neighborSet v.1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
    exact hw
  have hle : (((G.induce (A : Set V)).neighborFinset v).card : ℕ∞) ≤ (d : ℕ∞) := by
    calc (((G.induce (A : Set V)).neighborFinset v).card : ℕ∞)
        = (((G.induce (A : Set V)).neighborFinset v : Set {x // x ∈ (A : Set V)}).encard) :=
            (Set.encard_coe_eq_coe_finsetCard _).symm
      _ = (Subtype.val '' ((G.induce (A : Set V)).neighborFinset v : Set {x // x ∈ (A : Set V)})).encard :=
          (Subtype.val_injective.injOn.encard_image).symm
      _ ≤ (G.neighborSet v.1).encard := Set.encard_le_encard hsub
      _ ≤ d := hdeg v.1
  exact Nat.cast_le.mp hle

private theorem vizing_bounded_degree {V : Type} (G : SimpleGraph V) (d : ℕ)
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ d) :
    ∃ e : Sym2 V → Fin (d + 1),
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → e s(u, v) ≠ e s(u, w) := by
  classical
  let _ : TopologicalSpace (Fin (d + 1)) := ⊥
  have _ : DiscreteTopology (Fin (d + 1)) := ⟨rfl⟩
  let K : Finset V → Set (Sym2 V → Fin (d + 1)) := fun A =>
    {e | ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, G.Adj u v → G.Adj u w → v ≠ w → e s(u, v) ≠ e s(u, w)}
  have hclosed : ∀ A : Finset V, IsClosed (K A) := by
    intro A
    have hK : K A = ⋂ u ∈ A, ⋂ v ∈ A, ⋂ w ∈ A,
        ⋂ (_ : G.Adj u v), ⋂ (_ : G.Adj u w), ⋂ (_ : v ≠ w),
        {e : Sym2 V → Fin (d + 1) | e s(u, v) ≠ e s(u, w)} := by
      ext e; simp [K]
    rw [hK]
    refine isClosed_biInter fun u _ => isClosed_biInter fun v _ => isClosed_biInter fun w _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    have hcont : Continuous (fun e : Sym2 V → Fin (d + 1) => (e s(u, v), e s(u, w))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact (isClosed_discrete {q : Fin (d + 1) × Fin (d + 1) | q.1 ≠ q.2}).preimage hcont
  have hne : ∀ A : Finset V, (K A).Nonempty := by
    intro A
    let GA := G.induce (A : Set V)
    obtain ⟨eA, heA⟩ := vizing_finite GA (induce_deg_le G d hdeg A)
    let e : Sym2 V → Fin (d + 1) := fun x =>
      if h : ∃ a b : {z // z ∈ (A : Set V)}, x = s(a.1, b.1) then
        let a := Classical.choose h
        let b := Classical.choose (Classical.choose_spec h)
        eA s(a, b)
      else ⟨0, by omega⟩
    have he_val : ∀ a b : {z // z ∈ (A : Set V)}, e s(a.1, b.1) = eA s(a, b) := by
      intro a b
      have hex : ∃ a' b' : {z // z ∈ (A : Set V)}, s(a.1, b.1) = s(a'.1, b'.1) := ⟨a, b, rfl⟩
      simp only [e, dif_pos hex]
      have hsp := Classical.choose_spec (Classical.choose_spec hex)
      have hsym : s(Classical.choose hex, Classical.choose (Classical.choose_spec hex)) = s(a, b) := by
        rw [Sym2.eq_iff] at hsp ⊢
        rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
        · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
      rw [hsym]
    refine ⟨e, fun u hu v hv w hw huv huw hvw => ?_⟩
    let u' : {z // z ∈ (A : Set V)} := ⟨u, hu⟩
    let v' : {z // z ∈ (A : Set V)} := ⟨v, hv⟩
    let w' : {z // z ∈ (A : Set V)} := ⟨w, hw⟩
    rw [he_val u' v', he_val u' w']
    exact heA u' v' w' huv huw (fun h => hvw (congrArg Subtype.val h))
  have hdir : Directed (fun s t => s ⊇ t) K := fun A B =>
    ⟨A ∪ B, fun e he u hu v hv w hw => he u (Finset.mem_union_left B hu) v (Finset.mem_union_left B hv)
        w (Finset.mem_union_left B hw),
      fun e he u hu v hv w hw => he u (Finset.mem_union_right A hu) v (Finset.mem_union_right A hv)
        w (Finset.mem_union_right A hw)⟩
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hne
    (fun A => (hclosed A).isCompact) hclosed
  refine ⟨e, fun u v w huv huw hvw => ?_⟩
  have hmem := Set.mem_iInter.mp he ({u, v, w} : Finset V)
  exact hmem u (by simp) v (by simp) w (by simp) huv huw hvw

private theorem vertex_coloring_bounded_degree {V : Type} (G : SimpleGraph V) (d : ℕ)
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ d) :
    ∃ p : V → Fin (d + 1), ∀ u v, G.Adj u v → p u ≠ p v := by
  classical
  let _ : TopologicalSpace (Fin (d + 1)) := ⊥
  have _ : DiscreteTopology (Fin (d + 1)) := ⟨rfl⟩
  let K : Finset V → Set (V → Fin (d + 1)) := fun A =>
    {p | ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → p u ≠ p v}
  have hclosed : ∀ A : Finset V, IsClosed (K A) := by
    intro A
    have hK : K A = ⋂ u ∈ A, ⋂ v ∈ A, ⋂ (_ : G.Adj u v), {p : V → Fin (d + 1) | p u ≠ p v} := by
      ext p; simp [K]
    rw [hK]
    refine isClosed_biInter fun u _ => isClosed_biInter fun v _ => isClosed_iInter fun _ => ?_
    have hcont : Continuous (fun p : V → Fin (d + 1) => (p u, p v)) :=
      (continuous_apply u).prodMk (continuous_apply v)
    exact (isClosed_discrete {q : Fin (d + 1) × Fin (d + 1) | q.1 ≠ q.2}).preimage hcont
  have hne : ∀ A : Finset V, (K A).Nonempty := by
    intro A
    let GA := G.induce (A : Set V)
    obtain ⟨pA, hpA⟩ := vertex_coloring_finite GA (induce_deg_le G d hdeg A)
    refine ⟨fun x => if h : x ∈ (A : Set V) then pA ⟨x, h⟩ else ⟨0, by omega⟩, fun u hu v hv huv => ?_⟩
    dsimp only
    rw [dif_pos (Finset.mem_coe.mpr hu), dif_pos (Finset.mem_coe.mpr hv)]
    exact hpA ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hdir : Directed (fun s t => s ⊇ t) K := fun A B =>
    ⟨A ∪ B, fun p hp u hu v hv => hp u (Finset.mem_union_left B hu) v (Finset.mem_union_left B hv),
      fun p hp u hu v hv => hp u (Finset.mem_union_right A hu) v (Finset.mem_union_right A hv)⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hne
    (fun A => (hclosed A).isCompact) hclosed
  refine ⟨p, fun u v huv => ?_⟩
  exact Set.mem_iInter.mp hp ({u, v} : Finset V) u (by simp) v (by simp) huv

end InfiniteColoring

/-! ### Part 3: Zmazek–Žerovnik Product Total Coloring (Conjuncts 1 & 2) -/

private theorem part1 (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (d k : ℕ)
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ d) (hdk : d + 1 ≤ k) (hH : TotalColorable H k) :
    TotalColorable (G.boxProd H) (d + k) := by
  classical
  obtain ⟨eG, heG⟩ := vizing_bounded_degree G d hdeg
  obtain ⟨pG, hpG⟩ := vertex_coloring_bounded_degree G d hdeg
  obtain ⟨cH, eH, hcH_v, heH_e, heH_v⟩ := hH
  -- Missing edge color at each vertex g of G
  have hex_miss : ∀ g : V, ∃ m : Fin (d + 1), ∀ g', G.Adj g g' → eG s(g, g') ≠ m := by
    intro g
    have hfin : (G.neighborSet g).Finite :=
      Set.encard_lt_top_iff.mp (lt_of_le_of_lt (hdeg g) (ENat.natCast_lt_top d))
    let used : Finset (Fin (d + 1)) := hfin.toFinset.image fun g' => eG s(g, g')
    have hcard : used.card < (Finset.univ : Finset (Fin (d + 1))).card := by
      have h1 : (hfin.toFinset.card : ℕ∞) ≤ d := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        exact hdeg g
      have h2 : hfin.toFinset.card ≤ d := Nat.cast_le.mp h1
      calc used.card ≤ hfin.toFinset.card := Finset.card_image_le
        _ ≤ d := h2
        _ < d + 1 := by omega
        _ = (Finset.univ : Finset (Fin (d + 1))).card := by simp
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨m, fun g' hg' hEq => hm ?_⟩
    exact Finset.mem_image.mpr ⟨g', hfin.mem_toFinset.mpr hg', hEq⟩
  let miss : V → Fin (d + 1) := fun g => Classical.choose (hex_miss g)
  have hmiss : ∀ g g', G.Adj g g' → eG s(g, g') ≠ miss g :=
    fun g => Classical.choose_spec (hex_miss g)
  -- Embed Fin (d + 1) into Fin (d + k): 0 ↦ 0, j (≥ 1) ↦ k + j - 1
  let emb : Fin (d + 1) → Fin (d + k) := fun j =>
    if hj : j.1 = 0 then ⟨0, by omega⟩ else ⟨k + j.1 - 1, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    unfold emb at h
    split_ifs at h with ha hb hb
    · exact Fin.ext (ha.trans hb.symm)
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  have hemb_ne_pos : ∀ (j : Fin (d + 1)) (r : ℕ) (_ : 0 < r) (hr2 : r < k), emb j ≠ ⟨r, by omega⟩ := by
    intro j r hr1 hr2 h
    unfold emb at h
    split_ifs at h with hj
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; omega
  have mod_two_k : ∀ x, x < 2 * k → x % k = if x < k then x else x - k := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  -- Map a shifted H-color r ∈ {0..k-1} at vertex g: 0 ↦ emb (miss g), r > 0 ↦ r
  let shift (g : V) (c : Fin k) : Fin (d + k) :=
    let r := (c.1 + (pG g).1) % k
    if hr : r = 0 then emb (miss g) else ⟨r, by have := Nat.mod_lt (c.1 + (pG g).1) (by omega : 0 < k); omega⟩
  have hshift_inj : ∀ g, Function.Injective (shift g) := by
    intro g c1 c2 h
    unfold shift at h
    dsimp only at h
    have hlt1 := c1.2
    have hlt2 := c2.2
    have hpgk : (pG g).1 < k := by omega
    split_ifs at h with h1 h2 h2
    · have hmod : (c1.1 + (pG g).1) % k = (c2.1 + (pG g).1) % k := h1.trans h2.symm
      rw [mod_two_k _ (by omega), mod_two_k _ (by omega)] at hmod
      exact Fin.ext (by split_ifs at hmod <;> omega)
    · exfalso
      have hlt2' := Nat.mod_lt (c2.1 + (pG g).1) (by omega : 0 < k)
      exact hemb_ne_pos (miss g) _ (by omega) hlt2' h
    · exfalso
      have hlt1' := Nat.mod_lt (c1.1 + (pG g).1) (by omega : 0 < k)
      exact hemb_ne_pos (miss g) _ (by omega) hlt1' h.symm
    · have hmod : (c1.1 + (pG g).1) % k = (c2.1 + (pG g).1) % k := congrArg Fin.val h
      rw [mod_two_k _ (by omega), mod_two_k _ (by omega)] at hmod
      exact Fin.ext (by split_ifs at hmod <;> omega)
  have hshift_ne_emb : ∀ g g' c, G.Adj g g' → shift g c ≠ emb (eG s(g, g')) := by
    intro g g' c hgg' hEq
    unfold shift at hEq
    dsimp only at hEq
    split_ifs at hEq with hr
    · exact hmiss g g' hgg' (hemb_inj hEq.symm)
    · have hlt := Nat.mod_lt (c.1 + (pG g).1) (by omega : 0 < k)
      exact hemb_ne_pos (eG s(g, g')) _ (by omega) hlt hEq.symm
  have hshift_ne_adj : ∀ g g' c, G.Adj g g' → shift g c ≠ shift g' c := by
    intro g g' c hgg' hEq
    have hpg : pG g ≠ pG g' := hpG g g' hgg'
    have hmod_ne : (c.1 + (pG g).1) % k ≠ (c.1 + (pG g').1) % k := by
      have h1 : (pG g).1 < k := by omega
      have h2 : (pG g').1 < k := by omega
      have hc : c.1 < k := c.2
      have hne : (pG g).1 ≠ (pG g').1 := fun h => hpg (Fin.ext h)
      intro hm
      rw [mod_two_k _ (by omega), mod_two_k _ (by omega)] at hm
      split_ifs at hm <;> omega
    unfold shift at hEq
    dsimp only at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hmod_ne (h1.trans h2.symm)
    · have hlt2 := Nat.mod_lt (c.1 + (pG g').1) (by omega : 0 < k)
      exact hemb_ne_pos (miss g) _ (by omega) hlt2 hEq
    · have hlt1 := Nat.mod_lt (c.1 + (pG g).1) (by omega : 0 < k)
      exact hemb_ne_pos (miss g') _ (by omega) hlt1 hEq.symm
    · exact hmod_ne (congrArg Fin.val hEq)
  -- Define vertex coloring and edge coloring on G □ H
  let cP : V × W → Fin (d + k) := fun ⟨g, h⟩ => shift g (cH h)
  let eP : Sym2 (V × W) → Fin (d + k) :=
    Sym2.lift ⟨fun p q =>
      if p.1 = q.1 then shift p.1 (eH s(p.2, q.2))
      else emb (eG s(p.1, q.1)),
      by
        intro p q
        dsimp only
        by_cases h : p.1 = q.1
        · rw [if_pos h, if_pos h.symm, h, Sym2.eq_swap]
        · rw [if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]⟩
  refine ⟨cP, eP, ?_, ?_, ?_⟩
  · -- Adjacent vertices
    intro p q hpq
    rw [SimpleGraph.boxProd_adj] at hpq
    rcases hpq with ⟨hG, h2⟩ | ⟨hH', h1⟩
    · rcases p with ⟨g, h⟩; rcases q with ⟨g', h'⟩; dsimp at h2; subst h2
      exact hshift_ne_adj g g' (cH h) hG
    · rcases p with ⟨g, h⟩; rcases q with ⟨g', h'⟩; dsimp at h1; subst h1
      exact fun hEq => hcH_v h h' hH' (hshift_inj g hEq)
  · -- Adjacent edges
    intro u v w huv huw hvw
    rw [SimpleGraph.boxProd_adj] at huv huw
    rcases u with ⟨g, h⟩; rcases v with ⟨gv, hv⟩; rcases w with ⟨gw, hw⟩
    dsimp only [eP, Sym2.lift_mk]
    rcases huv with ⟨hGv, rfl⟩ | ⟨hHv, rfl⟩ <;> rcases huw with ⟨hGw, rfl⟩ | ⟨hHw, rfl⟩
    · have h1 : g ≠ gv := G.ne_of_adj hGv
      have h2 : g ≠ gw := G.ne_of_adj hGw
      rw [if_neg h1, if_neg h2]
      have hgvw : gv ≠ gw := fun hEq => hvw (by subst hEq; rfl)
      exact fun hEq => heG g gv gw hGv hGw hgvw (hemb_inj hEq)
    · have h1 : g ≠ gv := G.ne_of_adj hGv
      rw [if_neg h1, if_pos rfl]
      exact (hshift_ne_emb g gv (eH s(h, hw)) hGv).symm
    · have h2 : g ≠ gw := G.ne_of_adj hGw
      rw [if_pos rfl, if_neg h2]
      exact hshift_ne_emb g gw (eH s(h, hv)) hGw
    · rw [if_pos rfl, if_pos rfl]
      have hhvw : hv ≠ hw := fun hEq => hvw (by subst hEq; rfl)
      exact fun hEq => heH_e h hv hw hHv hHw hhvw (hshift_inj g hEq)
  · -- Edge and endpoint
    intro u v huv
    rw [SimpleGraph.boxProd_adj] at huv
    rcases u with ⟨g, h⟩; rcases v with ⟨gv, hv⟩
    dsimp only [eP, Sym2.lift_mk, cP]
    rcases huv with ⟨hGv, rfl⟩ | ⟨hHv, rfl⟩
    · rw [if_neg (G.ne_of_adj hGv)]
      exact (hshift_ne_emb g gv (cH h) hGv).symm
    · rw [if_pos rfl]
      exact fun hEq => heH_v h hv hHv (hshift_inj g hEq)

private lemma totalColorable_mono {V : Type} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : TotalColorable G k₁) : TotalColorable G k₂ := by
  obtain ⟨c, e, h1, h2, h3⟩ := h
  refine ⟨fun v => Fin.castLE hk (c v), fun x => Fin.castLE hk (e x), ?_, ?_, ?_⟩
  · intro u v huv heq; exact h1 u v huv (Fin.castLE_injective hk heq)
  · intro u v w huv huw hvw heq; exact h2 u v w huv huw hvw (Fin.castLE_injective hk heq)
  · intro u v huv heq; exact h3 u v huv (Fin.castLE_injective hk heq)

private lemma totalColorable_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : TotalColorable H k) : TotalColorable G k := by
  obtain ⟨c, ce, h1, h2, h3⟩ := h
  refine ⟨fun v => c (e v), fun x => ce (Sym2.map e x), ?_, ?_, ?_⟩
  · intro u v huv; exact h1 (e u) (e v) (e.map_adj_iff.mpr huv)
  · intro u v w huv huw hvw
    exact h2 (e u) (e v) (e w) (e.map_adj_iff.mpr huv) (e.map_adj_iff.mpr huw) (e.injective.ne hvw)
  · intro u v huv; exact h3 (e u) (e v) (e.map_adj_iff.mpr huv)

private lemma tcc_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : TCC H) : TCC G := by
  intro d hd
  have hdH : ∀ w : W, (H.neighborSet w).encard ≤ d := by
    intro w
    have himg : e '' G.neighborSet (e.symm w) = H.neighborSet w := by
      ext y; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using e.map_adj_iff.mpr hx
      · intro hy; exact ⟨e.symm y, by simpa using e.symm.map_adj_iff.mpr hy, e.apply_symm_apply y⟩
    rw [← himg, e.injective.injOn.encard_image]
    exact hd (e.symm w)
  exact totalColorable_of_iso e (hH d hdH)

private lemma boxProd_neighborSet_encard {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) :
    ((G.boxProd H).neighborSet (v, w)).encard =
      (G.neighborSet v).encard + (H.neighborSet w).encard := by
  have hunion : (G.boxProd H).neighborSet (v, w) =
      ((fun v' : V => (v', w)) '' G.neighborSet v) ∪ ((fun w' : W => (v, w')) '' H.neighborSet w) := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.boxProd_adj, Set.mem_union, Set.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨a, h1, rfl, h2⟩
      · exact Or.inr ⟨b, h1, h2, rfl⟩
    · rintro (⟨a', ha', rfl, rfl⟩ | ⟨b', hb', rfl, rfl⟩)
      · exact Or.inl ⟨ha', rfl⟩
      · exact Or.inr ⟨hb', rfl⟩
  have hdisj : Disjoint ((fun v' : V => (v', w)) '' G.neighborSet v)
      ((fun w' : W => (v, w')) '' H.neighborSet w) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
    simp only [Prod.mk.injEq] at heq
    exact G.ne_of_adj (heq.1 ▸ ha) rfl
  have hinj1 : Function.Injective (fun v' : V => (v', w)) := fun a b h => (Prod.mk.inj h).1
  have hinj2 : Function.Injective (fun w' : W => (v, w')) := fun a b h => (Prod.mk.inj h).2
  rw [hunion, Set.encard_union_eq hdisj, hinj1.injOn.encard_image, hinj2.injOn.encard_image]

private theorem part2 (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : TCC G) (hH : TCC H) : TCC (G.boxProd H) := by
  classical
  intro d hdeg
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · obtain ⟨v₀⟩ := hV
      obtain ⟨w₀⟩ := hW
      have hGbd : ∀ v : V, (G.neighborSet v).encard ≤ d := fun v => by
        have := hdeg (v, w₀)
        rw [boxProd_neighborSet_encard] at this
        exact le_trans le_self_add this
      have hHbd : ∀ w : W, (H.neighborSet w).encard ≤ d := fun w => by
        have := hdeg (v₀, w)
        rw [boxProd_neighborSet_encard] at this
        exact le_trans le_add_self this
      -- Maximum finite degree in G and H
      let SG : Finset ℕ := (Finset.range (d + 1)).filter fun m => ∃ v : V, (G.neighborSet v).encard = m
      have hSGne : SG.Nonempty := by
        have hlt : (G.neighborSet v₀).encard < ⊤ := lt_of_le_of_lt (hGbd v₀) (ENat.natCast_lt_top d)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, v₀, hm.symm⟩⟩
        have : (m : ℕ∞) ≤ d := hm ▸ hGbd v₀
        have := Nat.cast_le.mp this; omega
      let dG := SG.max' hSGne
      have hdG_mem := Finset.mem_filter.mp (Finset.max'_mem SG hSGne)
      obtain ⟨vstar, hvstar⟩ := hdG_mem.2
      have hGmax : ∀ v : V, (G.neighborSet v).encard ≤ dG := fun v => by
        have hlt : (G.neighborSet v).encard < ⊤ := lt_of_le_of_lt (hGbd v) (ENat.natCast_lt_top d)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        have hmle : m ≤ d := Nat.cast_le.mp (hm ▸ hGbd v)
        have hmem : m ∈ SG := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), v, hm.symm⟩
        rw [← hm]
        exact Nat.cast_le.mpr (Finset.le_max' SG m hmem)
      let SH : Finset ℕ := (Finset.range (d + 1)).filter fun m => ∃ w : W, (H.neighborSet w).encard = m
      have hSHne : SH.Nonempty := by
        have hlt : (H.neighborSet w₀).encard < ⊤ := lt_of_le_of_lt (hHbd w₀) (ENat.natCast_lt_top d)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, w₀, hm.symm⟩⟩
        have : (m : ℕ∞) ≤ d := hm ▸ hHbd w₀
        have := Nat.cast_le.mp this; omega
      let dH := SH.max' hSHne
      have hdH_mem := Finset.mem_filter.mp (Finset.max'_mem SH hSHne)
      obtain ⟨wstar, hwstar⟩ := hdH_mem.2
      have hHmax : ∀ w : W, (H.neighborSet w).encard ≤ dH := fun w => by
        have hlt : (H.neighborSet w).encard < ⊤ := lt_of_le_of_lt (hHbd w) (ENat.natCast_lt_top d)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        have hmle : m ≤ d := Nat.cast_le.mp (hm ▸ hHbd w)
        have hmem : m ∈ SH := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), w, hm.symm⟩
        rw [← hm]
        exact Nat.cast_le.mpr (Finset.le_max' SH m hmem)
      have hsum : dG + dH ≤ d := by
        have := hdeg (vstar, wstar)
        rw [boxProd_neighborSet_encard, hvstar, hwstar, ← Nat.cast_add] at this
        exact Nat.cast_le.mp this
      by_cases hle : dG ≤ dH
      · have hcol := part1 V W G H dG (dH + 2) hGmax (by omega) (hH dH hHmax)
        exact totalColorable_mono (by omega) hcol
      · have hcol := part1 W V H G dH (dG + 2) hHmax (by omega) (hG dG hGmax)
        let iso : G.boxProd H ≃g H.boxProd G :=
          { toEquiv := Equiv.prodComm V W
            map_rel_iff' := by
              intro a b; simp [SimpleGraph.boxProd_adj, or_comm] }
        exact totalColorable_mono (by omega) (totalColorable_of_iso iso hcol)
    · exact ⟨fun p => (hW ⟨p.2⟩).elim, fun _ => ⟨0, by omega⟩,
        fun u => (hW ⟨u.2⟩).elim, fun u => (hW ⟨u.2⟩).elim, fun u => (hW ⟨u.2⟩).elim⟩
  · exact ⟨fun p => (hV ⟨p.1⟩).elim, fun _ => ⟨0, by omega⟩,
      fun u => (hV ⟨u.1⟩).elim, fun u => (hV ⟨u.1⟩).elim, fun u => (hV ⟨u.1⟩).elim⟩

/-! ### Part 4: Cayley Graphs of Products and Finitely Generated Abelian Groups (Conjuncts 3, 4, 5) -/

private theorem part3 (A B : Type) [AddGroup A] [AddGroup B] (S : Set A) (T : Set B) :
    addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T) = (addCayley S).boxProd (addCayley T) ∧
    (TCC (addCayley S) → TCC (addCayley T) →
      TCC (addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T))) := by
  have heq : addCayley (S ×ˢ ({0} : Set B) ∪ ({0} : Set A) ×ˢ T) =
      (addCayley S).boxProd (addCayley T) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [SimpleGraph.addCayley_adj, SimpleGraph.boxProd_adj, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq, ne_eq, not_and]
    constructor
    · rintro ⟨hne, (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
      · have hb' : b₁ = b₂ := eq_of_neg_add_eq_zero hb
        exact Or.inl ⟨⟨fun h => hne h hb', Or.inl ha⟩, hb'⟩
      · have ha' : a₁ = a₂ := eq_of_neg_add_eq_zero ha
        exact Or.inr ⟨⟨fun h => hne ha' h, Or.inl hb⟩, ha'⟩
      · have hb' : b₂ = b₁ := eq_of_neg_add_eq_zero hb
        exact Or.inl ⟨⟨fun h => hne h hb'.symm, Or.inr ha⟩, hb'.symm⟩
      · have ha' : a₂ = a₁ := eq_of_neg_add_eq_zero ha
        exact Or.inr ⟨⟨fun h => hne ha'.symm h, Or.inr hb⟩, ha'.symm⟩
    · rintro (⟨⟨hne, ha | ha⟩, rfl⟩ | ⟨⟨hne, hb | hb⟩, rfl⟩)
      · exact ⟨fun h _ => hne h, Or.inl (Or.inl ⟨ha, neg_add_cancel b₁⟩)⟩
      · exact ⟨fun h _ => hne h, Or.inr (Or.inl ⟨ha, neg_add_cancel b₁⟩)⟩
      · exact ⟨fun _ h => hne h, Or.inl (Or.inr ⟨neg_add_cancel a₁, hb⟩)⟩
      · exact ⟨fun _ h => hne h, Or.inr (Or.inr ⟨neg_add_cancel a₁, hb⟩)⟩
  refine ⟨heq, fun hS hT => ?_⟩
  rw [heq]
  exact part2 A B (addCayley S) (addCayley T) hS hT

private def addCayley_iso_of_addEquiv {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (S : Set A) :
    addCayley S ≃g addCayley (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.addCayley_adj, Set.mem_image]
    change (e u ≠ e v ∧ ((∃ g ∈ S, e g = -e u + e v) ∨ (∃ g ∈ S, e g = -e v + e u))) ↔ _
    constructor
    · rintro ⟨hne, (⟨g, hg, h1⟩ | ⟨g, hg, h1⟩)⟩
      · refine ⟨fun h => hne (congrArg e h), Or.inl ?_⟩
        rw [← map_neg, ← map_add] at h1
        exact (e.injective h1) ▸ hg
      · refine ⟨fun h => hne (congrArg e h), Or.inr ?_⟩
        rw [← map_neg, ← map_add] at h1
        exact (e.injective h1) ▸ hg
    · rintro ⟨hne, h1 | h1⟩
      · exact ⟨fun h => hne (e.injective h), Or.inl ⟨-u + v, h1, by simp⟩⟩
      · exact ⟨fun h => hne (e.injective h), Or.inr ⟨-v + u, h1, by simp⟩⟩

private theorem part4 :
    ∀ (r : ℕ) (n : Fin r → ℕ) (S : ∀ i, Set (ZMod (n i))),
      (∀ i, TCC (addCayley (S i))) →
        TCC (addCayley (⋃ i, Pi.single i '' S i : Set (∀ i, ZMod (n i)))) := by
  intro r
  induction r with
  | zero =>
    intro n S _ d _
    refine ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro u v huv; exact (SimpleGraph.ne_of_adj _ huv (Subsingleton.elim u v)).elim
    · intro u v _ huv; exact (SimpleGraph.ne_of_adj _ huv (Subsingleton.elim u v)).elim
    · intro u v huv; exact (SimpleGraph.ne_of_adj _ huv (Subsingleton.elim u v)).elim
  | succ r ih =>
    intro n S hS
    let e : (∀ i : Fin (r + 1), ZMod (n i)) ≃+
        ZMod (n 0) × (∀ j : Fin r, ZMod (n j.succ)) :=
      { toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, b⟩ => by ext <;> simp
        map_add' := fun f g => by ext <;> simp }
    have himg : e '' (⋃ i : Fin (r + 1), Pi.single i '' S i) =
        (S 0 ×ˢ ({0} : Set (∀ j : Fin r, ZMod (n j.succ)))) ∪
        (({0} : Set (ZMod (n 0))) ×ˢ (⋃ j : Fin r, Pi.single j '' S j.succ)) := by
      ext ⟨a, b⟩
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, ⟨i, x, hx, rfl⟩, hfe⟩
        revert x hx hfe
        refine Fin.cases ?_ ?_ i
        · intro x hx hfe
          left
          have h1 : a = x := by
            have := congrArg Prod.fst hfe; simpa [e] using this.symm
          have h2 : b = 0 := by
            have := congrArg Prod.snd hfe
            ext j
            have hj := congrFun this j
            simpa [e, Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using hj.symm
          exact ⟨h1 ▸ hx, h2⟩
        · intro j x hx hfe
          right
          have h1 : a = 0 := by
            have := congrArg Prod.fst hfe
            simpa [e, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm] using this.symm
          have h2 : b = Pi.single j x := by
            have := congrArg Prod.snd hfe
            ext j'
            have hj := congrFun this j'
            by_cases hjj : j' = j
            · subst hjj; simpa [e] using hj.symm
            · have hne : j'.succ ≠ j.succ := fun h => hjj (Fin.succ_injective _ h)
              simpa [e, Pi.single_eq_of_ne hjj, Pi.single_eq_of_ne hne] using hj.symm
          exact ⟨h1, j, x, hx, h2.symm⟩
      · rintro (⟨ha, rfl⟩ | ⟨rfl, j, x, hx, rfl⟩)
        · refine ⟨Pi.single 0 a, ⟨0, a, ha, rfl⟩, ?_⟩
          ext
          · simp [e]
          · simp [e]
        · refine ⟨Pi.single j.succ x, ⟨j.succ, x, hx, rfl⟩, ?_⟩
          ext
          · simp [e]
          · rename_i j'
            by_cases hjj : j' = j
            · subst hjj; simp [e]
            · have hne : j'.succ ≠ j.succ := fun h => hjj (Fin.succ_injective _ h)
              simp [e, Pi.single_eq_of_ne hjj, Pi.single_eq_of_ne hne]
    have hprod : TCC (addCayley (e '' (⋃ i : Fin (r + 1), Pi.single i '' S i))) := by
      rw [himg]
      exact (part3 _ _ _ _).2 (hS 0) (ih (fun j => n j.succ) (fun j => S j.succ) (fun j => hS j.succ))
    exact tcc_of_iso (addCayley_iso_of_addEquiv e _) hprod

/-! ### Part 5: Explicit Example `C₃ □ C₃` (Conjunct 6) -/

private theorem part6 :
    TotalColorable ((addCayley ({1, -1} : Set (ZMod 3))).boxProd
      (addCayley ({1, -1} : Set (ZMod 3)))) 5 ∧
    ¬ TotalColorable ((addCayley ({1, -1} : Set (ZMod 3))).boxProd
      (addCayley ({1, -1} : Set (ZMod 3)))) 4 := by
  let C3 : SimpleGraph (ZMod 3) := addCayley ({1, -1} : Set (ZMod 3))
  have hC3_adj : ∀ x y : ZMod 3, C3.Adj x y ↔ x ≠ y := by
    intro x y
    simp only [C3, SimpleGraph.addCayley_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact And.left
    · intro hne
      have hdec : ∀ a b : ZMod 3, a ≠ b → -a + b = 1 ∨ -a + b = -1 := by decide
      exact ⟨hne, Or.inl (hdec x y hne)⟩
  have hC3_col : TotalColorable C3 3 := by
    let c : ZMod 3 → Fin 3 := fun x => ⟨x.val, ZMod.val_lt x⟩
    let e : Sym2 (ZMod 3) → Fin 3 :=
      Sym2.lift ⟨fun x y => ⟨(-(x + y)).val, ZMod.val_lt _⟩,
        fun x y => by simp [add_comm]⟩
    refine ⟨c, e, ?_, ?_, ?_⟩
    · intro u v huv hEq
      have hne := (hC3_adj u v).mp huv
      have : u = v := ZMod.val_injective 3 (congrArg Fin.val hEq)
      exact hne this
    · intro u v w huv huw hvw hEq
      have : -(u + v) = -(u + w) := ZMod.val_injective 3 (congrArg Fin.val hEq)
      have : v = w := by
        have h1 : u + v = u + w := neg_inj.mp this
        exact add_left_cancel h1
      exact hvw this
    · intro u v huv hEq
      have hne := (hC3_adj u v).mp huv
      have h1 : -(u + v) = u := ZMod.val_injective 3 (congrArg Fin.val hEq)
      have hdec : ∀ a b : ZMod 3, a ≠ b → -(a + b) ≠ a := by decide
      exact hdec u v hne h1
  have hC3_deg : ∀ x : ZMod 3, (C3.neighborSet x).encard ≤ 2 := by
    intro x
    have hsub : C3.neighborSet x ⊆ ({x + 1, x + 2} : Finset (ZMod 3)) := by
      intro y hy
      have hne := (hC3_adj x y).mp hy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      have hdec : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ b = a + 2 := by decide
      exact hdec x y hne
    calc (C3.neighborSet x).encard
        ≤ (({x + 1, x + 2} : Finset (ZMod 3)) : Set (ZMod 3)).encard := Set.encard_le_encard hsub
      _ = (({x + 1, x + 2} : Finset (ZMod 3)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ 2 := by
          have : ({x + 1, x + 2} : Finset (ZMod 3)).card ≤ 2 := Finset.card_le_two
          exact_mod_cast this
  refine ⟨?_, ?_⟩
  · exact part1 (ZMod 3) (ZMod 3) C3 C3 2 3 hC3_deg (by omega) hC3_col
  · rintro ⟨c, e, _, he, hev⟩
    let v0 : ZMod 3 × ZMod 3 := (0, 0)
    let nbrs : Fin 4 → ZMod 3 × ZMod 3 := ![(1, 0), (2, 0), (0, 1), (0, 2)]
    have hadj : ∀ i : Fin 4, (C3.boxProd C3).Adj v0 (nbrs i) := by
      intro i
      fin_cases i <;> simp [v0, nbrs, SimpleGraph.boxProd_adj, hC3_adj] <;> decide
    have hnbr_inj : Function.Injective nbrs := by
      have hdec : ∀ i j : Fin 4, nbrs i = nbrs j → i = j := by decide
      exact hdec
    -- Five colors in Fin 4: c v0 and e s(v0, nbrs i) for i : Fin 4
    let f : Fin 5 → Fin 4 := fun i =>
      if hi : i.1 < 4 then e s(v0, nbrs ⟨i.1, hi⟩) else c v0
    have hf_inj : Function.Injective f := by
      intro i j hij
      unfold f at hij
      split_ifs at hij with hi hj hj
      · have heq : (⟨i.1, hi⟩ : Fin 4) = ⟨j.1, hj⟩ := by
          by_contra hne
          exact he v0 (nbrs ⟨i.1, hi⟩) (nbrs ⟨j.1, hj⟩) (hadj _) (hadj _)
            (fun h => hne (hnbr_inj h)) hij
        have hval : i.1 = j.1 := congrArg (Fin.val : Fin 4 → ℕ) heq
        exact Fin.ext hval
      · exact (hev v0 (nbrs ⟨i.1, hi⟩) (hadj _) hij).elim
      · exact (hev v0 (nbrs ⟨j.1, hj⟩) (hadj _) hij.symm).elim
      · exact Fin.ext (by omega)
    have hle := Fintype.card_le_of_injective f hf_inj
    simp at hle

private theorem main_proved : type_of% @OMA.S_mo_320282_c2.main :=
  ⟨part1, part2, part3, part4, fun hcyc r n S => part4 r n S (fun i => hcyc (n i) (S i)), part6⟩

end OMAProof_mo_320282_c2

theorem OMA.solution : type_of% @OMA.S_mo_320282_c2.main :=
  OMAProof_mo_320282_c2.main_proved
