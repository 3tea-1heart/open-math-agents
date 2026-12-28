import OMAStatements.S_mo_458401_c2

namespace OMA.P_mo_458401_c2
open OMA.S_mo_458401_c2

lemma lower {V : Type} [Fintype V] {G : Digraph V} {M H : Finset (V × V)}
    (hM : IsMaximumMatching G M) (hH : HasHamiltonianCircuit (addArcs G H)) :
    Fintype.card V ≤ M.card + H.card := by
  classical
  obtain ⟨σ, -, h⟩ := hH
  let f : V ↪ V × V := ⟨fun v => (v, σ v), fun a b hab => (Prod.ext_iff.1 hab).1⟩
  let A := Finset.univ.filter fun v => G.Adj v (σ v)
  have h1 : (A.map f).card ≤ M.card := by
    apply hM.2
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [A, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      exact hv
    · intro a ha b hb hab
      simp only [Finset.mem_map] at ha hb
      obtain ⟨v, -, rfl⟩ := ha
      obtain ⟨w, -, rfl⟩ := hb
      have hvw : v = w := hab
      rw [hvw]
    · intro a ha b hb hab
      simp only [Finset.mem_map] at ha hb
      obtain ⟨v, -, rfl⟩ := ha
      obtain ⟨w, -, rfl⟩ := hb
      have hvw : σ v = σ w := hab
      rw [σ.injective hvw]
  have h2 : (Aᶜ.map f).card ≤ H.card := by
    apply Finset.card_le_card
    intro a ha
    simp only [A, f, Finset.mem_map, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    exact (h v).resolve_left hv
  rw [Finset.card_map] at h1 h2
  have := Finset.card_add_card_compl A
  omega

lemma pair_append {V : Type} {P Q : List V} {a b : V} :
    [a, b] <:+: P ++ Q ↔ [a, b] <:+: P ∨ [a, b] <:+: Q ∨ (a ∈ P.getLast? ∧ b ∈ Q.head?) := by
  rw [List.infix_append_iff]
  constructor
  · rintro (h | h | ⟨l₁, l₂, h, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · match l₁, h, h1 with
      | [], h, _ =>
        simp only [List.nil_append] at h
        subst h
        exact Or.inr (Or.inl h2.isInfix)
      | [x], h, h1 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s, rfl⟩ := h1
        obtain ⟨t, rfl⟩ := h2
        right; right
        simp
      | [x, y], h, h1 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact Or.inl h1.isInfix
      | x :: y :: z :: l, h, _ => simp at h
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨[a], [b], rfl, ?_, ?_⟩)
      · obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h1
        exact ⟨s, rfl⟩
      · cases Q with
        | nil => simp at h2
        | cons c Q =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h2
          subst h2
          exact ⟨Q, rfl⟩

lemma exists_list {V : Type} [Fintype V] (M : Finset (V × V)) :
    (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) → (∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b) →
    (∀ v, ¬ Relation.TransGen (fun x y => (x, y) ∈ M) v v) → ∃ L, IsPathList M L := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    intro _ _ _
    refine ⟨Finset.univ.toList.map fun v => [v], ?_, ?_, ?_, ?_⟩
    · simp
    · have : (Finset.univ.toList.map fun v : V => [v]).flatten = Finset.univ.toList := by
        induction (Finset.univ : Finset V).toList <;> simp_all
      rw [this]
      exact Finset.nodup_toList _
    · simp
    · intro u v
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨P, hP, h⟩
      simp only [List.mem_map] at hP
      obtain ⟨w, -, rfl⟩ := hP
      have := h.length_le
      simp at this
  | insert e M' he ih =>
    obtain ⟨u, v⟩ := e
    intro h1 h2 h3
    have hmon : (fun x y => (x, y) ∈ M') ≤ (fun x y => (x, y) ∈ insert (u, v) M') :=
      fun a b hab => Finset.mem_insert_of_mem hab
    obtain ⟨L, hne, hnd, hall, hiff⟩ := ih
      (fun a ha b hb => h1 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      (fun a ha b hb => h2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      (fun x hx => h3 x (Relation.TransGen.mono hmon x x hx))
    obtain ⟨P, hP, huP⟩ := List.mem_flatten.1 (hall u)
    obtain ⟨Q, hQ, hvQ⟩ := List.mem_flatten.1 (hall v)
    obtain ⟨p, t, rfl⟩ := List.append_of_mem huP
    obtain ⟨s, q, rfl⟩ := List.append_of_mem hvQ
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons w t =>
        exfalso
        have hw : (u, w) ∈ M' := (hiff u w).2 ⟨_, hP, ⟨p, t, by simp⟩⟩
        have := h1 _ (Finset.mem_insert_of_mem hw) _ (Finset.mem_insert_self (u, v) M') rfl
        exact he (this ▸ hw)
    subst ht
    have hs : s = [] := by
      rcases List.eq_nil_or_concat s with rfl | ⟨s, w, rfl⟩
      · rfl
      · exfalso
        have hw : (w, v) ∈ M' := (hiff w v).2 ⟨_, hQ, ⟨s, q, by simp⟩⟩
        have := h2 _ (Finset.mem_insert_of_mem hw) _ (Finset.mem_insert_self (u, v) M') rfl
        exact he (this ▸ hw)
    subst hs
    simp only [List.nil_append] at hQ
    have hPQ : p ++ [u] ≠ v :: q := by
      intro hEq
      have hc : (v :: q).IsChain (fun x y => (x, y) ∈ insert (u, v) M') := by
        rw [List.isChain_iff_forall_rel_of_append_cons_cons]
        intro a b l₁ l₂ hl
        exact Finset.mem_insert_of_mem ((hiff a b).2 ⟨_, hQ, ⟨l₁, l₂, by simp [hl]⟩⟩)
      have hr : Relation.ReflTransGen (fun x y => (x, y) ∈ insert (u, v) M') v u := by
        refine List.relationReflTransGen_of_exists_isChain_cons q hc ?_
        simp only [← hEq, List.getLast_append, List.getLast_singleton]
        simp
      exact h3 v (Relation.TransGen.tail' hr (Finset.mem_insert_self (u, v) M'))
    have hperm : L.Perm ((p ++ [u]) :: (v :: q) :: (L.erase (p ++ [u])).erase (v :: q)) := by
      refine (List.perm_cons_erase hP).trans (List.Perm.cons _ ?_)
      exact List.perm_cons_erase ((List.mem_erase_of_ne hPQ.symm).2 hQ)
    generalize (L.erase (p ++ [u])).erase (v :: q) = R at hperm
    have hfl := hperm.flatten
    have hfl' : ((p ++ [u]) :: (v :: q) :: R).flatten = (((p ++ [u]) ++ (v :: q)) :: R).flatten := by
      simp
    rw [hfl'] at hfl
    refine ⟨((p ++ [u]) ++ (v :: q)) :: R, ?_, hfl.nodup_iff.1 hnd, fun x => hfl.mem_iff.1 (hall x), ?_⟩
    · intro P hP
      rcases List.mem_cons.1 hP with rfl | hP
      · simp
      · exact hne P (hperm.mem_iff.2 (by simp [hP]))
    · intro a b
      have e1 : (a ∈ (p ++ [u]).getLast? ∧ b ∈ (v :: q).head?) ↔ (a = u ∧ b = v) := by
        rw [List.getLast?_concat, List.head?_cons]
        simp only [Option.mem_def, Option.some.injEq]
        exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
      have hpa := pair_append (P := p ++ [u]) (Q := v :: q) (a := a) (b := b)
      rw [e1] at hpa
      constructor
      · intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact ⟨_, List.mem_cons_self, hpa.2 (Or.inr (Or.inr (Prod.mk.injEq .. ▸ h)))⟩
        · obtain ⟨P, hP, hi⟩ := (hiff a b).1 h
          rcases List.mem_cons.1 (hperm.mem_iff.1 hP) with rfl | hP
          · exact ⟨_, List.mem_cons_self, hpa.2 (Or.inl hi)⟩
          rcases List.mem_cons.1 hP with rfl | hP
          · exact ⟨_, List.mem_cons_self, hpa.2 (Or.inr (Or.inl hi))⟩
          · exact ⟨P, List.mem_cons_of_mem _ hP, hi⟩
      · rintro ⟨P, hP, hi⟩
        rcases List.mem_cons.1 hP with rfl | hP
        · rcases hpa.1 hi with hi | hi | ⟨rfl, rfl⟩
          · exact Finset.mem_insert_of_mem ((hiff a b).2 ⟨_, ‹_›, hi⟩)
          · exact Finset.mem_insert_of_mem ((hiff a b).2 ⟨_, hQ, hi⟩)
          · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((hiff a b).2
            ⟨P, hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP)), hi⟩)

lemma count {V : Type} [Fintype V] {M : Finset (V × V)} {L : List (List V)}
    (h1 : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) (hL : IsPathList M L) :
    L.length + M.card ≤ Fintype.card V := by
  classical
  obtain ⟨hne, hnd, hall, hiff⟩ := hL
  rw [List.nodup_flatten] at hnd
  obtain ⟨hn, hd⟩ := hnd
  have huniq : ∀ i j : Fin L.length, ∀ x, x ∈ L[i] → x ∈ L[j] → i = j := by
    intro i j x hi hj
    rw [List.pairwise_iff_getElem] at hd
    rcases lt_trichotomy i j with h | h | h
    · exact (hd i j i.2 j.2 h hi hj).elim
    · exact h
    · exact (hd j i j.2 i.2 h hj hi).elim
  let f : Fin L.length → V := fun i => L[i].getLast (hne _ (List.getElem_mem _))
  have hf : Function.Injective f := by
    intro i j hij
    refine huniq i j (f i) (List.getLast_mem _) ?_
    rw [hij]
    exact List.getLast_mem _
  have hT : (M.image Prod.fst).card = M.card :=
    Finset.card_image_of_injOn fun a ha b hb hab => h1 a ha b hb hab
  have hE : (Finset.univ.image f).card = L.length := by
    rw [Finset.card_image_of_injective _ hf]; simp
  have hdis : Disjoint (Finset.univ.image f) (M.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨a, w⟩, ha, hax⟩ := Finset.mem_image.1 hx'
    simp only at hax
    obtain ⟨P, hP, hinf⟩ := (hiff a w).1 ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    have haj : a ∈ L[j] := hinf.subset (by simp)
    have hai : a ∈ L[i] := by rw [hax]; exact List.getLast_mem _
    have hij := huniq i ⟨j, hj⟩ a hai haj
    subst hij
    obtain ⟨s, t, hst⟩ := hinf
    have hnn := hn _ hP
    have hl : a = (L[j]).getLast (hne _ hP) := hax
    have hl' : a ∈ (w :: t) := by
      have : (L[j]).getLast (hne _ hP) = (w :: t).getLast (by simp) := by
        have e : L[j] = (s ++ [a]) ++ (w :: t) := by rw [← hst]; simp
        simp only [e]
        rw [List.getLast_append_of_ne_nil]
      rw [hl, this]
      exact List.getLast_mem _
    rw [← hst] at hnn
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hnn
    exact (List.nodup_cons.1 (List.nodup_append.1 hnn).2.1).1 hl'
  rw [← hE, ← hT, ← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_univ _

lemma links_card {V : Type} [Fintype V] (L : List (List V)) : (links L).card ≤ L.length := by
  classical
  have key : ∀ a ∈ links L, ∃ i < L.length, ∃ P ∈ L[i]?, ∃ Q ∈ L[(i + 1) % L.length]?,
      a.1 ∈ P.getLast? ∧ a.2 ∈ Q.head? := by
    intro a ha
    simpa [links] using ha
  choose! g hg P hP Q hQ h1 h2 using key
  have := Finset.card_le_card_of_injOn (s := links L) (t := Finset.range L.length) g
    (fun a ha => by simpa using hg a ha) (by
      intro a ha b hb hab
      have p1 := hP a ha
      have p2 := hP b hb
      have q1 := hQ a ha
      have q2 := hQ b hb
      have a1 := h1 a ha
      have b1 := h1 b hb
      have a2 := h2 a ha
      have b2 := h2 b hb
      rw [hab] at p1 q1
      have e1 := Option.mem_unique p1 p2
      have e2 := Option.mem_unique q1 q2
      rw [e1] at a1
      rw [e2] at a2
      exact Prod.ext (Option.mem_unique a1 b1) (Option.mem_unique a2 b2))
  simpa using this

lemma pair_flatten {V : Type} {a b : V} (L : List (List V)) (hne : ∀ P ∈ L, P ≠ [])
    (h : [a, b] <:+: L.flatten) : (∃ P ∈ L, [a, b] <:+: P) ∨
      ∃ i, i + 1 < L.length ∧ ∃ P ∈ L[i]?, ∃ Q ∈ L[i + 1]?, a ∈ P.getLast? ∧ b ∈ Q.head? := by
  induction L with
  | nil => simpa using h.length_le
  | cons P L ih =>
    rw [List.flatten_cons, pair_append] at h
    rcases h with h | h | ⟨h1, h2⟩
    · exact Or.inl ⟨P, by simp, h⟩
    · rcases ih (fun P hP => hne P (by simp [hP])) h with ⟨P', hP', h⟩ | ⟨i, hi, P', hP', Q, hQ, h⟩
      · exact Or.inl ⟨P', by simp [hP'], h⟩
      · exact Or.inr ⟨i + 1, by simpa using hi, P', by simpa using hP', Q, by simpa using hQ, h⟩
    · right
      cases L with
      | nil => simp at h2
      | cons Q L =>
        have hQ := hne Q (by simp)
        refine ⟨0, by simp, P, by simp, Q, by simp, h1, ?_⟩
        cases Q with
        | nil => exact absurd rfl hQ
        | cons c Q => simpa using h2

lemma succ_cases {V : Type} [DecidableEq V] (l : List V) (hnd : l.Nodup) (v : V) (hv : v ∈ l) :
    [v, l.formPerm v] <:+: l ∨ (v ∈ l.getLast? ∧ l.formPerm v ∈ l.head?) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [List.formPerm_apply_getElem _ hnd]
  by_cases h : i + 1 < l.length
  · left
    simp only [Nat.mod_eq_of_lt h]
    refine ⟨l.take i, l.drop (i + 2), ?_⟩
    rw [List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
  · right
    have h0 : i + 1 = l.length := by omega
    have h1 : i = l.length - 1 := by omega
    constructor
    · rw [List.getLast?_eq_getElem?, ← h1]
      exact List.getElem?_eq_getElem hi
    · simp only [h0, Nat.mod_self]
      rw [List.head?_eq_getElem?]
      exact List.getElem?_eq_getElem _

lemma last_flatten {V : Type} (L : List (List V)) (hne : ∀ P ∈ L, P ≠ []) (x : V)
    (h : x ∈ L.flatten.getLast?) : ∃ P ∈ L[L.length - 1]?, x ∈ P.getLast? := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L', P, rfl⟩
  · simp at h
  · have hP : P ≠ [] := hne P (by simp)
    obtain ⟨p, c, rfl⟩ := (List.eq_nil_or_concat P).resolve_left hP
    refine ⟨p ++ [c], by simp, ?_⟩
    have e : (L' ++ [p ++ [c]]).flatten = (L'.flatten ++ p) ++ [c] := by simp
    simp only [List.concat_eq_append] at h
    rw [e, List.getLast?_concat] at h
    rw [List.getLast?_concat]
    exact h

lemma head_flatten {V : Type} (L : List (List V)) (hne : ∀ P ∈ L, P ≠ []) (x : V)
    (h : x ∈ L.flatten.head?) : 0 < L.length ∧ ∃ P ∈ L[0]?, x ∈ P.head? := by
  cases L with
  | nil => simp at h
  | cons P L =>
    refine ⟨by simp, P, by simp, ?_⟩
    have hP : P ≠ [] := hne P (by simp)
    cases P with
    | nil => exact absurd rfl hP
    | cons c P => simpa using h

lemma ham {V : Type} [Fintype V] {G : Digraph V} {M : Finset (V × V)} {L : List (List V)}
    (hM : ∀ a ∈ M, G.Adj a.1 a.2) (hL : IsPathList M L) :
    HasHamiltonianCircuit (addArcs G (links L)) := by
  classical
  obtain ⟨hne, hnd, hall, hiff⟩ := hL
  refine ⟨L.flatten.formPerm, ?_, ?_⟩
  · have := hnd.isCycleOn_formPerm
    have e : {a | a ∈ L.flatten} = (Set.univ : Set V) := Set.eq_univ_of_forall hall
    rwa [e] at this
  · intro v
    rcases succ_cases _ hnd v (hall v) with hinf | ⟨h1, h2⟩
    · rcases pair_flatten L hne hinf with ⟨P, hP, h⟩ | ⟨j, hj, P, hP, Q, hQ, h⟩
      · exact Or.inl (hM _ ((hiff _ _).2 ⟨P, hP, h⟩))
      · refine Or.inr ?_
        simp only [links, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, by omega, P, hP, Q, by rwa [Nat.mod_eq_of_lt hj], h⟩
    · refine Or.inr ?_
      simp only [links, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨hlen, Q, hQ, hQ'⟩ := head_flatten L hne _ h2
      obtain ⟨P, hP, hP'⟩ := last_flatten L hne _ h1
      refine ⟨L.length - 1, by omega, P, hP, Q, ?_, hP', hQ'⟩
      rwa [Nat.sub_add_cancel hlen, Nat.mod_self]

end OMA.P_mo_458401_c2

open OMA.S_mo_458401_c2 OMA.P_mo_458401_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_458401_c2.main := by
  classical
  intro V _ G _ hG
  constructor
  · obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun M : Finset (V × V) => IsMatching G M) Finset.card
      ⟨∅, by simp [IsMatching]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM hmax
    exact ⟨M, hM, hmax⟩
  · intro M hM
    have hmon : (fun x y => (x, y) ∈ M) ≤ G.Adj := fun a b hab => hM.1.1 (a, b) hab
    refine ⟨exists_list M hM.1.2.1 hM.1.2.2
      fun v hv => hG v (Relation.TransGen.mono hmon v v hv), ?_⟩
    intro L hL
    have h1 := ham hM.1.1 hL
    have h2 := lower hM h1
    have h3 := count hM.1.2.1 hL
    have h4 := links_card L
    refine ⟨h1, by omega, fun H hH => ?_⟩
    have h5 := lower hM hH
    omega
