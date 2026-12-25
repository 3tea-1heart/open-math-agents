import OMAReductions.R_mo_251558_R1_H2_R2_H3_R1
import Mathlib

-- Step mo-251558.R1.H2.R2.H3.R1.H1: the closed-set case (Thomassen 1997 / Li-Liu 2024)
-- Credit: @bigdegenenergy

namespace OMA.P_mo_251558_R1_H2_R2_H3_R1_H1

section ListAndWalk

variable {α : Type} [DecidableEq α]

def rotAux (x : α) : List α → List α → List α
  | acc, [] => acc
  | acc, y :: ys => if y = x then acc ++ y :: ys else rotAux x (y :: acc) ys

theorem rotAux_eq (x : α) (pre A : List α) (h : x ∉ pre) (acc : List α) :
    rotAux x acc (pre ++ x :: A) = pre.reverse ++ acc ++ x :: A := by
  induction pre generalizing acc with
  | nil => simp [rotAux]
  | cons y ys ih =>
    have hy : y ≠ x := fun e => h (by simp [e])
    have hx : x ∉ ys := fun e => h (by simp [e])
    simp [rotAux, hy, ih hx]

def rot (x : α) (l : List α) : List α := rotAux x [] l

theorem rot_eq (x : α) (pre A : List α) (h : x ∉ pre) :
    rot x (pre ++ x :: A) = pre.reverse ++ x :: A := by
  simp [rot, rotAux_eq x pre A h]

omit [DecidableEq α] in
theorem last_app (pre : List α) (x : α) (A : List α) :
    (pre ++ x :: A).getLast? = (x :: A).getLast? := by
  rw [List.getLast?_append]
  cases h : (x :: A).getLast? with
  | none => simp at h
  | some a => rfl

omit [DecidableEq α] in
theorem isChain_reverse {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x)
    {l : List α} (hl : l.IsChain R) : l.reverse.IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hl
      have hrev := ih hrest
      rw [List.reverse_cons]
      have hlast : (y :: ys).reverse.getLast? = some y := by simp
      rw [List.isChain_append]
      refine ⟨hrev, by simp, ?_⟩
      intro u hu v hv
      simp at hu hv
      subst hu; subst hv
      exact hsym x y hxy

omit [DecidableEq α] in
theorem exists_walk {V : Type} (G : SimpleGraph V) :
    ∀ (l : List V) (a b : V), l.IsChain G.Adj →
      l.head? = some a → l.getLast? = some b → ∃ q : G.Walk a b, q.support = l
  | [], _, _, _, h, _ => by simp at h
  | [x], a, b, _, h1, h2 => by
    simp at h1 h2
    subst h1; subst h2
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: r, a, b, hc, h1, h2 => by
    simp at h1
    subst h1
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨q, hq⟩ := exists_walk G (y :: r) y b hc' rfl (by simpa using h2)
    exact ⟨SimpleGraph.Walk.cons hxy q, by simp [hq]⟩

omit [DecidableEq α] in
theorem list_to_path {V : Type} (G : SimpleGraph V) {s t : V} (l : List V)
    (hnodup : l.Nodup) (hchain : l.IsChain G.Adj)
    (hhead : l.head? = some s) (hlast : l.getLast? = some t) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ Q.length + 1 = l.length := by
  obtain ⟨Q, hQ⟩ := exists_walk G l s t hchain hhead hlast
  refine ⟨Q, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hQ]
    exact hnodup
  · rw [← SimpleGraph.Walk.length_support, hQ]

omit [DecidableEq α] in
theorem getVert_inj {V : Type} {G : SimpleGraph V} {s t : V} {P : G.Walk s t}
    (hP : P.IsPath) {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length)
    (heq : P.getVert i = P.getVert j) : i = j := by
  have hnd : P.support.Nodup := hP.support_nodup
  have hlen : P.support.length = P.length + 1 := P.length_support
  have hi' : i < P.support.length := by omega
  have hj' : j < P.support.length := by omega
  rw [P.getVert_eq_support_getElem hi, P.getVert_eq_support_getElem hj] at heq
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

end ListAndWalk

section BipartiteLollipop

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem two_zero (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private theorem head_in_A_iff_even_len
    (A B : Finset α) (hAB : Disjoint A B)
    (adj : α → α → Prop)
    (hbip : ∀ x y, adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (a : α) (ha : a ∈ B) :
    ∀ (l : List α), l.IsChain adj → l.getLast? = some a →
      ∀ e, l.head? = some e → (e ∈ A ↔ Even l.length)
  | [], _, hlast, _, _ => by simp at hlast
  | [x], _, hlast, e, hhead => by
    simp at hlast hhead
    subst hlast; subst hhead
    have hxA : x ∉ A := Finset.disjoint_right.mp hAB ha
    simp [hxA]
  | x :: y :: r, hchain, hlast, e, hhead => by
    simp at hhead
    subst hhead
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hchain
    have hlast' : (y :: r).getLast? = some a := by simpa using hlast
    have ih := head_in_A_iff_even_len A B hAB adj hbip a ha (y :: r) hrest hlast' y rfl
    rcases hbip x y hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · have hyNotA : y ∉ A := Finset.disjoint_right.mp hAB hyB
      have hodd : ¬ Even (y :: r).length := fun h => hyNotA (ih.mpr h)
      simp only [hxA, true_iff, List.length_cons]
      exact (Nat.even_add_one).mpr hodd
    · have hxNotA : x ∉ A := Finset.disjoint_right.mp hAB hxB
      have heven : Even (y :: r).length := ih.mp hyA
      simp only [hxNotA, false_iff, List.length_cons]
      exact fun h => (Nat.even_add_one.mp h) heven

/-- Thomassen (1997) bipartite lollipop theorem: in a bipartite graph `(A, B)` where every vertex
in `A` has degree `3`, given one Hamiltonian `(a, b)`-path with `a, b ∈ B`, there is a second one.
Paths are stored end-first without `b` (ending at `a` last, starting at a neighbor of `b`). -/
theorem bipartite_lollipop
    (A B : Finset α) (hAB : Disjoint A B)
    (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x)
    (hbip : ∀ x y, adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (hdeg3 : ∀ x ∈ A, (B.filter (adj x)).card = 3)
    (a b : α) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b)
    (l0 : List α) (hl0_nd : l0.Nodup) (hl0_ch : l0.IsChain adj)
    (hl0_last : l0.getLast? = some a)
    (hl0_set : l0.toFinset = A ∪ B.erase b)
    (e0 : α) (hl0_head : l0.head? = some e0) (he0b : adj e0 b) :
    ∃ l1 : List α, l1 ≠ l0 ∧ l1.Nodup ∧ l1.IsChain adj ∧
      l1.getLast? = some a ∧ l1.toFinset = A ∪ B.erase b ∧
      ∃ e1, l1.head? = some e1 ∧ adj e1 b := by
  classical
  let U : Finset α := A ∪ B.erase b
  let IsHam : List α → Prop := fun l =>
    l.Nodup ∧ l.IsChain adj ∧ l.getLast? = some a ∧ l.toFinset = U
  let IsMove : List α → α → Prop := fun l w =>
    ∃ e rest, l = e :: rest ∧ adj e w ∧ w ≠ b ∧ rest.head? ≠ some w
  have he0A : e0 ∈ A := by
    rcases hbip e0 b he0b with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h (Finset.disjoint_right.mp hAB hb)
  have hl0_even : Even l0.length :=
    (head_in_A_iff_even_len A B hAB adj hbip a ha l0 hl0_ch hl0_last e0 hl0_head).mp he0A
  have hham_len : ∀ l, IsHam l → l.length = l0.length := by
    intro l hl
    have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl.1
    have h2 : l0.toFinset.card = l0.length := List.toFinset_card_of_nodup hl0_nd
    rw [← h1, ← h2, hl.2.2.2, hl0_set]
  have hham_head_A : ∀ l, IsHam l → ∃ e p r, l = e :: p :: r ∧ e ∈ A ∧ adj e p := by
    intro l hl
    cases l with
    | nil =>
      have := hl.2.2.1; simp at this
    | cons e rest =>
      have heven : Even (e :: rest).length := by rw [hham_len _ hl]; exact hl0_even
      have heA : e ∈ A :=
        (head_in_A_iff_even_len A B hAB adj hbip a ha (e :: rest) hl.2.1 hl.2.2.1 e rfl).mpr heven
      cases rest with
      | nil =>
        simp at heven
      | cons p r =>
        exact ⟨e, p, r, rfl, heA, (List.isChain_cons_cons.mp hl.2.1).1⟩
  have hmove_spec : ∀ l w, IsHam l → IsMove l w →
      IsHam (rot w l) ∧ IsMove (rot w l) w ∧ rot w (rot w l) = l ∧ rot w l ≠ l := by
    intro l w hl hM
    rcases hM with ⟨e, rest, rfl, hew, hwb, hrest_head⟩
    obtain ⟨e', p, r, heq, heA, _⟩ := hham_head_A (e :: rest) hl
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    have hwB : w ∈ B := by
      rcases hbip e w hew with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd heA (Finset.disjoint_right.mp hAB h)
    have hwU : w ∈ U := Finset.mem_union_right A (Finset.mem_erase.mpr ⟨hwb, hwB⟩)
    have hwl : w ∈ e :: p :: r := by
      rw [← List.mem_toFinset, hl.2.2.2]; exact hwU
    have hwe : w ≠ e := fun h => by
      subst h; exact Finset.disjoint_right.mp hAB hwB heA
    have hwp : w ≠ p := fun h => hrest_head (by simp [h])
    have hwr : w ∈ r := by
      rcases List.mem_cons.mp hwl with rfl | h1
      · exact absurd rfl hwe
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact absurd rfl hwp
        · exact h2
    obtain ⟨pre0, suf, rfl⟩ := List.append_of_mem hwr
    have hnd_full : ((e :: p :: pre0) ++ w :: suf).Nodup := by simpa using hl.1
    have hw_not_pre : w ∉ (e :: p :: pre0) := by
      have := (List.nodup_append.mp hnd_full).2.2 w
      intro hmem
      exact this hmem w (List.mem_cons_self ..) rfl
    have hrot : rot w ((e :: p :: pre0) ++ w :: suf) = (e :: p :: pre0).reverse ++ w :: suf :=
      rot_eq w (e :: p :: pre0) suf hw_not_pre
    have hrot_eq_l : rot w (e :: p :: (pre0 ++ w :: suf)) = (e :: p :: pre0).reverse ++ w :: suf := by
      simpa using hrot
    rw [hrot_eq_l]
    have hpre_ne : (p :: pre0).reverse ≠ [] := by simp
    obtain ⟨e2, mid, hrev_eq⟩ : ∃ e2 mid, (p :: pre0).reverse = e2 :: mid := by
      cases h : (p :: pre0).reverse with
      | nil => exact absurd h hpre_ne
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hfull_rev : (e :: p :: pre0).reverse = e2 :: (mid ++ [e]) := by
      rw [List.reverse_cons, hrev_eq]; simp
    have hchain_split : (e :: p :: pre0).IsChain adj ∧ (w :: suf).IsChain adj ∧
        adj e2 w := by
      have hc : ((e :: p :: pre0) ++ w :: suf).IsChain adj := by simpa using hl.2.1
      rw [List.isChain_append] at hc
      refine ⟨hc.1, hc.2.1, ?_⟩
      apply hc.2.2
      · have : (e :: p :: pre0).getLast? = (e :: p :: pre0).reverse.head? := by
          rw [List.head?_reverse]
        rw [this, hfull_rev]; rfl
      · rfl
    have hnd_rot : ((e :: p :: pre0).reverse ++ w :: suf).Nodup := by
      have hperm : ((e :: p :: pre0).reverse ++ w :: suf).Perm ((e :: p :: pre0) ++ w :: suf) :=
        List.Perm.append_right _ (List.reverse_perm _)
      exact hperm.nodup_iff.mpr hnd_full
    have hset_rot : ((e :: p :: pre0).reverse ++ w :: suf).toFinset = U := by
      have hperm : ((e :: p :: pre0).reverse ++ w :: suf).Perm ((e :: p :: pre0) ++ w :: suf) :=
        List.Perm.append_right _ (List.reverse_perm _)
      have horig : ((e :: p :: pre0) ++ w :: suf).toFinset = U := by simpa using hl.2.2.2
      ext x
      rw [List.mem_toFinset, hperm.mem_iff, ← List.mem_toFinset, horig]
    have hlast_rot : ((e :: p :: pre0).reverse ++ w :: suf).getLast? = some a := by
      rw [last_app]
      have := hl.2.2.1
      have h2 : ((e :: p :: pre0) ++ w :: suf).getLast? = some a := by simpa using this
      rw [last_app] at h2
      exact h2
    have hchain_rot : ((e :: p :: pre0).reverse ++ w :: suf).IsChain adj := by
      rw [List.isChain_append]
      refine ⟨isChain_reverse hsym hchain_split.1, hchain_split.2.1, ?_⟩
      intro u hu v hv
      simp at hv; subst hv
      rw [List.getLast?_reverse] at hu
      simp at hu; subst hu
      exact hew
    have hw_not_rev : w ∉ (e :: p :: pre0).reverse :=
      List.mem_reverse.not.mpr hw_not_pre
    have hinv : rot w ((e :: p :: pre0).reverse ++ w :: suf) = e :: p :: (pre0 ++ w :: suf) := by
      rw [rot_eq w (e :: p :: pre0).reverse suf hw_not_rev, List.reverse_reverse]
      simp
    have he2_ne_e : e2 ≠ e := by
      have hnd_rev : (e :: p :: pre0).reverse.Nodup :=
        List.nodup_reverse.mpr (List.nodup_append.mp hnd_full).1
      rw [hfull_rev] at hnd_rev
      intro heq2
      subst heq2
      exact (List.nodup_cons.mp hnd_rev).1 (by simp)
    have hne : (e :: p :: pre0).reverse ++ w :: suf ≠ e :: p :: (pre0 ++ w :: suf) := by
      rw [hfull_rev]
      intro heq2
      exact he2_ne_e (List.cons.inj heq2).1
    have hmove_rot : IsMove ((e :: p :: pre0).reverse ++ w :: suf) w := by
      rw [hfull_rev]
      refine ⟨e2, (mid ++ [e]) ++ w :: suf, by simp [List.append_assoc], hchain_split.2.2, hwb, ?_⟩
      cases mid with
      | nil =>
        simp [hwe.symm]
      | cons m ms =>
        simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
        intro hmw
        subst hmw
        apply hw_not_rev
        rw [hfull_rev]; simp
    exact ⟨⟨hnd_rot, hchain_rot, hlast_rot, hset_rot⟩, hmove_rot, hinv, hne⟩
  -- Finset of all Nodup lists
  let NL : Finset (List α) :=
    (Finset.univ : Finset {l : List α // l.Nodup}).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_NL : ∀ l : List α, l ∈ NL ↔ l.Nodup := by intro l; simp [NL]
  let HamSet : Finset (List α) := NL.filter IsHam
  have hmem_Ham : ∀ l : List α, l ∈ HamSet ↔ IsHam l := by
    intro l; simp only [HamSet, Finset.mem_filter, hmem_NL]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  let g : List α × α → ZMod 2 := fun p => if IsMove p.1 p.2 then 1 else 0
  let iota : List α × α → List α × α := fun p => if IsMove p.1 p.2 then (rot p.2 p.1, p.2) else p
  have hsum_zero : ∑ p ∈ HamSet ×ˢ (Finset.univ : Finset α), g p = 0 := by
    refine Finset.sum_involution (fun p _ => iota p) ?_ ?_ ?_ ?_
    · intro p hp
      have hH : IsHam p.1 := (hmem_Ham p.1).mp (Finset.mem_product.mp hp).1
      by_cases hM : IsMove p.1 p.2
      · have hs := hmove_spec p.1 p.2 hH hM
        simp only [g, iota, if_pos hM, if_pos hs.2.1]
        exact two_zero 1
      · simp [g, iota, hM]
    · intro p hp hne
      have hH : IsHam p.1 := (hmem_Ham p.1).mp (Finset.mem_product.mp hp).1
      by_cases hM : IsMove p.1 p.2
      · have hs := hmove_spec p.1 p.2 hH hM
        simp only [iota, if_pos hM]
        intro heq
        exact hs.2.2.2 (congrArg Prod.fst heq)
      · simp [g, hM] at hne
    · intro p hp
      have hH : IsHam p.1 := (hmem_Ham p.1).mp (Finset.mem_product.mp hp).1
      by_cases hM : IsMove p.1 p.2
      · have hs := hmove_spec p.1 p.2 hH hM
        simp only [iota, if_pos hM]
        exact Finset.mem_product.mpr ⟨(hmem_Ham _).mpr hs.1, Finset.mem_univ _⟩
      · simp only [iota, if_neg hM]; exact hp
    · intro p hp
      have hH : IsHam p.1 := (hmem_Ham p.1).mp (Finset.mem_product.mp hp).1
      by_cases hM : IsMove p.1 p.2
      · have hs := hmove_spec p.1 p.2 hH hM
        simp only [iota, if_pos hM, if_pos hs.2.1, hs.2.2.1]
      · simp only [iota, if_neg hM]
  -- Evaluate row sums
  have hrow : ∀ l ∈ HamSet, ∑ w : α, g (l, w) =
      if ∃ e, l.head? = some e ∧ adj e b then 1 else 0 := by
    intro l hl
    have hH : IsHam l := (hmem_Ham l).mp hl
    obtain ⟨e, p, r, rfl, heA, hep⟩ := hham_head_A l hH
    have hpB : p ∈ B := by
      rcases hbip e p hep with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd heA (Finset.disjoint_right.mp hAB h)
    have hpb : p ≠ b := by
      have hpU : p ∈ U := by rw [← hH.2.2.2, List.mem_toFinset]; simp
      rcases Finset.mem_union.mp hpU with hpA | hpB'
      · exact absurd hpA (Finset.disjoint_right.mp hAB hpB)
      · exact (Finset.mem_erase.mp hpB').1
    have hfilt : (Finset.univ.filter (fun w => IsMove (e :: p :: r) w)) =
        ((B.filter (adj e)).erase b).erase p := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨e', rest', heq, hew, hwb, hrh⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        have hwB : w ∈ B := by
          rcases hbip e w hew with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd heA (Finset.disjoint_right.mp hAB h)
        exact ⟨fun h => hrh (by simp [h]), hwb, hwB, hew⟩
      · rintro ⟨hwp, hwb, _, hew⟩
        exact ⟨e, p :: r, rfl, hew, hwb, by simp [Ne.symm hwp]⟩
    have hsum_card : (∑ w : α, g (e :: p :: r, w)) =
        ((Finset.univ.filter (fun w => IsMove (e :: p :: r) w)).card : ZMod 2) := by
      dsimp only [g]
      rw [Finset.sum_boole]
    rw [hsum_card, hfilt]
    have hp_mem : p ∈ (B.filter (adj e)).erase b :=
      Finset.mem_erase.mpr ⟨hpb, Finset.mem_filter.mpr ⟨hpB, hep⟩⟩
    have hcard_p : (((B.filter (adj e)).erase b).erase p).card =
        ((B.filter (adj e)).erase b).card - 1 := Finset.card_erase_of_mem hp_mem
    have hdeg := hdeg3 e heA
    by_cases heb : adj e b
    · have hb_mem : b ∈ B.filter (adj e) := Finset.mem_filter.mpr ⟨hb, heb⟩
      have hcard_b : ((B.filter (adj e)).erase b).card = 2 := by
        rw [Finset.card_erase_of_mem hb_mem, hdeg]
      rw [hcard_p, hcard_b]
      have hex : ∃ e', (e :: p :: r).head? = some e' ∧ adj e' b := ⟨e, rfl, heb⟩
      rw [if_pos hex]
      decide
    · have hb_nmem : b ∉ B.filter (adj e) := fun h => heb (Finset.mem_filter.mp h).2
      have hcard_b : ((B.filter (adj e)).erase b).card = 3 := by
        rw [Finset.erase_eq_of_notMem hb_nmem, hdeg]
      rw [hcard_p, hcard_b]
      have hnex : ¬ ∃ e', (e :: p :: r).head? = some e' ∧ adj e' b := by
        rintro ⟨e', h1, h2⟩; simp at h1; subst h1; exact heb h2
      rw [if_neg hnex]
      decide
  rw [Finset.sum_product] at hsum_zero
  have hterm_sum : ∑ l ∈ HamSet,
      (if ∃ e, l.head? = some e ∧ adj e b then (1 : ZMod 2) else 0) = 0 := by
    rw [Finset.sum_congr rfl (fun l hl => hrow l hl)] at hsum_zero
    exact hsum_zero
  have hl0_in : l0 ∈ HamSet := (hmem_Ham l0).mpr ⟨hl0_nd, hl0_ch, hl0_last, hl0_set⟩
  have hl0_term : ∃ e, l0.head? = some e ∧ adj e b := ⟨e0, hl0_head, he0b⟩
  by_contra hnone
  push_neg at hnone
  have hsingle : ∀ l ∈ HamSet, l ≠ l0 →
      (if ∃ e, l.head? = some e ∧ adj e b then (1 : ZMod 2) else 0) = 0 := by
    intro l hl hne
    have hH := (hmem_Ham l).mp hl
    have hno : ¬ ∃ e, l.head? = some e ∧ adj e b := by
      rintro ⟨e, h1, h2⟩
      exact hnone l hne hH.1 hH.2.1 hH.2.2.1 hH.2.2.2 e h1 h2
    simp [hno]
  rw [Finset.sum_eq_single l0 hsingle (fun h => absurd hl0_in h)] at hterm_sum
  simp [hl0_term] at hterm_sum

end BipartiteLollipop

section ClosedSetProof

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Insert an outside vertex `o` between consecutive path vertices `P.getVert i` and `P.getVert (i+1)`. -/
theorem longer_of_consecutive {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (i : ℕ) (o : V) (hi : i < P.length) (ho : o ∉ P.support)
    (h1 : G.Adj (P.getVert i) o) (h2 : G.Adj o (P.getVert (i + 1))) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  let l1 : List V := (List.range (i + 1)).map P.getVert
  let l2 : List V := (List.range' (i + 1) (P.length - i)).map P.getVert
  let l : List V := l1 ++ o :: l2
  have hmem_supp : ∀ k, k ≤ P.length → P.getVert k ∈ P.support := fun k _ => P.getVert_mem_support k
  have hrange_chain : ∀ a n, a + n ≤ P.length + 1 →
      ((List.range' a n).map P.getVert).IsChain G.Adj := by
    intro a n
    induction n generalizing a with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      cases n with
      | zero => simp
      | succ m =>
        rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, List.isChain_cons_cons]
        refine ⟨P.adj_getVert_succ (by omega), ?_⟩
        simpa [List.range'_succ] using ih (a + 1) (by omega)
  have hl1_eq : l1 = (List.range' 0 (i + 1)).map P.getVert := by
    simp [l1, List.range_eq_range']
  have hl1_ch : l1.IsChain G.Adj := by
    rw [hl1_eq]; exact hrange_chain 0 (i + 1) (by omega)
  have hl2_ch : l2.IsChain G.Adj := hrange_chain (i + 1) (P.length - i) (by omega)
  have hl_ch : l.IsChain G.Adj := by
    rw [show l = l1 ++ (o :: l2) from rfl, List.isChain_append]
    refine ⟨hl1_ch, ?_, ?_⟩
    · cases h : l2 with
      | nil => simp
      | cons y ys =>
        have hy : y = P.getVert (i + 1) := by
          have hhd2 : l2.head? = some (P.getVert (i + 1)) := by
            cases hne : P.length - i with
            | zero => omega
            | succ m => simp [l2, hne, List.range'_succ]
          rw [h] at hhd2
          exact Option.some.inj hhd2
        subst hy
        rw [List.isChain_cons_cons]
        exact ⟨h2, by rw [← h]; exact hl2_ch⟩
    · intro u hu v hv
      simp at hv; subst hv
      have hlast1 : l1.getLast? = some (P.getVert i) := by
        simp [l1, List.range_succ]
      rw [hlast1] at hu; cases hu; exact h1
  have hl1_nd : l1.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro x hx y hy heq
    simp only [List.mem_range] at hx hy
    exact getVert_inj hP (by omega) (by omega) heq
  have hl2_nd : l2.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range']
    intro x hx y hy heq
    simp only [List.mem_range'] at hx hy
    exact getVert_inj hP (by omega) (by omega) heq
  have hl_nd : l.Nodup := by
    rw [show l = l1 ++ o :: l2 from rfl, List.nodup_append, List.nodup_cons]
    refine ⟨hl1_nd, ⟨?_, hl2_nd⟩, ?_⟩
    · intro hmem
      simp only [l2, List.mem_map, List.mem_range'] at hmem
      rcases hmem with ⟨k, _, rfl⟩
      exact ho (P.getVert_mem_support k)
    · intro x hx y hy heq
      subst heq
      simp only [l1, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k1, hk1, rfl⟩
      rcases List.mem_cons.mp hy with heq2 | hy2
      · exact ho (heq2 ▸ P.getVert_mem_support k1)
      · simp only [l2, List.mem_map, List.mem_range'] at hy2
        rcases hy2 with ⟨k2, hk2, heq2⟩
        have := getVert_inj hP (by omega) (by omega) heq2
        omega
  have hl_head : l.head? = some s := by
    have h1 : l1.head? = some s := by
      simp [l1, List.range_eq_range', List.range'_succ]
    rw [show l = l1 ++ o :: l2 from rfl, List.head?_append, h1]; rfl
  have hl_last : l.getLast? = some t := by
    have h2 : l2.getLast? = some t := by
      cases hne : P.length - i with
      | zero => omega
      | succ m =>
        have : l2 = (List.range' (i + 1) m).map P.getVert ++ [P.getVert P.length] := by
          simp only [l2, hne, List.range'_concat, List.map_append, List.map_singleton, one_mul]
          rw [show i + 1 + m = P.length by omega]
        rw [this, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
    rw [show l = l1 ++ o :: l2 from rfl, last_app]
    cases hl2 : l2 with
    | nil =>
      rw [hl2] at h2; simp at h2
    | cons y ys =>
      rw [hl2] at h2; simpa using h2
  obtain ⟨Q, hQp, hQlen⟩ := list_to_path G l hl_nd hl_ch hl_head hl_last
  refine ⟨Q, hQp, ?_⟩
  have : l.length = P.length + 2 := by
    simp [l, l1, l2]; omega
  omega

/-- Index-based closed set on `0 .. P.length`. -/
def IsClosedIdx {s t : V} (P : G.Walk s t) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i ≤ P.length) ∧
  (∀ i ∈ S, i + 1 ∉ S) ∧
  (∃ i j k, i < j ∧ j < k ∧ i ∈ S ∧ k ∈ S ∧ j ∉ S ∧ (j - 1 ∈ S ∨ j + 1 ∈ S)) ∧
  (∀ i j k, i < j → j < k → i ∈ S → k ∈ S → j ∉ S → (j - 1 ∈ S ∨ j + 1 ∈ S) →
    ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o (P.getVert u))

private theorem mem_edges_getVert {V : Type} {G : SimpleGraph V}
    {u v : V} (Q : G.Walk u v) (i : ℕ) (hi : i < Q.length) :
    s(Q.getVert i, Q.getVert (i + 1)) ∈ Q.edges := by
  induction Q generalizing i with
  | nil => simp at hi
  | cons _ q ih =>
    cases i with
    | zero => simp
    | succ i => exact List.mem_cons_of_mem _ (ih i (by simpa using hi))

private theorem exists_closedIdx {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (hS : ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) :
    ∃ I : Finset ℕ, IsClosedIdx G P I := by
  classical
  rcases hS with ⟨S, hS_sub, hS_ind, hS_ex, hS_cl⟩
  let I : Finset ℕ := (Finset.range (P.length + 1)).filter (fun i => P.getVert i ∈ S)
  have hmemI : ∀ i, i ∈ I ↔ i ≤ P.length ∧ P.getVert i ∈ S := by
    intro i; simp [I, Nat.lt_succ_iff]
  refine ⟨I, fun i hi => (hmemI i).mp hi |>.1, ?_, ?_, ?_⟩
  · intro i hi hi1
    have h1 := (hmemI i).mp hi
    have h2 := (hmemI (i + 1)).mp hi1
    have hedge : s(P.getVert i, P.getVert (i + 1)) ∈ P.edges :=
      mem_edges_getVert P i (by omega)
    exact hS_ind (P.getVert i) h1.2 (P.getVert (i + 1)) hedge h2.2
  · rcases hS_ex with ⟨i, j, k, hij, hjk, hkL, hiS, hkS, hjS, hadj⟩
    refine ⟨i, j, k, hij, hjk, (hmemI i).mpr ⟨by omega, hiS⟩, (hmemI k).mpr ⟨hkL, hkS⟩,
      fun h => hjS ((hmemI j).mp h).2, ?_⟩
    rcases hadj with h | h
    · exact Or.inl ((hmemI (j - 1)).mpr ⟨by omega, h⟩)
    · exact Or.inr ((hmemI (j + 1)).mpr ⟨by omega, h⟩)
  · intro i j k hij hjk hiI hkI hjI hadj
    have hi := (hmemI i).mp hiI
    have hk := (hmemI k).mp hkI
    have hjS : P.getVert j ∉ S := fun h => hjI ((hmemI j).mpr ⟨by omega, h⟩)
    have hadjS : P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S := by
      rcases hadj with h | h
      · exact Or.inl ((hmemI (j - 1)).mp h).2
      · exact Or.inr ((hmemI (j + 1)).mp h).2
    obtain ⟨o, ho, hjo, u, huS, hou⟩ := hS_cl i j k hij hjk hk.1 hi.2 hk.2 hjS hadjS
    have hu_supp : u ∈ P.support := hS_sub u huS
    obtain ⟨r, hr, hrL⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu_supp
    exact ⟨o, ho, hjo, r, (hmemI r).mpr ⟨hrL, hr.symm ▸ huS⟩, hr.symm ▸ hou⟩

/-- Helper: a `Nodup` list whose consecutive pairs all lie in a linear path `pH` and which starts
at the same vertex and has the same length must equal `pH`. -/
private theorem eq_of_path_only {α : Type} [DecidableEq α]
    (pH qH : List α) (hp_nd : pH.Nodup) (hq_nd : qH.Nodup)
    (hlen : qH.length = pH.length)
    (hhead : ∀ h : 0 < pH.length, qH[0]'(by omega) = pH[0]'h)
    (hstep : ∀ k (hk : k + 1 < qH.length),
      ∃ (idx : ℕ) (hidx : idx < pH.length), qH[k]'(Nat.lt_of_succ_lt hk) = pH[idx]'hidx ∧
        ((∃ h1 : idx + 1 < pH.length, qH[k + 1]'hk = pH[idx + 1]'h1) ∨
         (∃ h2 : 0 < idx, qH[k + 1]'hk = pH[idx - 1]'(by omega)))) :
    qH = pH := by
  have hall : ∀ k (hk : k < pH.length), qH[k]'(by omega) = pH[k]'hk := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero => exact hhead hk
      | succ m =>
        have hm' : m < pH.length := by omega
        have hqm : qH[m]'(by omega) = pH[m]'hm' := ih m (by omega) hm'
        obtain ⟨idx, hidx, heq_idx, hdir⟩ := hstep m (by omega)
        have hidx_eq : idx = m :=
          (List.Nodup.getElem_inj_iff hp_nd).mp (heq_idx.symm.trans hqm)
        subst idx
        rcases hdir with ⟨_, hnext⟩ | ⟨hpos, hprev⟩
        · exact hnext
        · have hmm1 : qH[m - 1]'(by omega) = pH[m - 1]'(by omega) := ih (m - 1) (by omega) (by omega)
          have hbad : qH[m + 1]'(by omega) = qH[m - 1]'(by omega) := hprev.trans hmm1.symm
          have heq_idx2 : m + 1 = m - 1 := (List.Nodup.getElem_inj_iff hq_nd).mp hbad
          omega
  exact List.ext_getElem hlen (fun k hk1 hk2 => hall k hk2)

/-- Top-level helper: head? as getElem 0. -/
private theorem head?_eq_some_zero {α : Type} :
    ∀ (l : List α) (h : 0 < l.length), l.head? = some (l[0]'h)
  | [], h => by simp at h
  | _ :: _, _ => rfl

/-- Top-level helper: getLast? as getElem (length - 1). -/
private theorem getLast?_eq_some_last {α : Type} :
    ∀ (l : List α) (h : 0 < l.length), l.getLast? = some (l[l.length - 1]'(by omega))
  | [], h => by simp at h
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
    simpa [List.getLast?_cons_cons] using getLast?_eq_some_last (y :: ys) (by simp)

/-- Top-level helper: split a list around consecutive indices `k` and `k + 1`. -/
private theorem split_at_pair {α : Type} :
    ∀ (l : List α) (k : ℕ) (hk : k + 1 < l.length),
      l = l.take k ++ l[k]'(Nat.lt_of_succ_lt hk) :: l[k + 1]'hk :: l.drop (k + 2)
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => rfl
  | x :: y :: rest, k + 1, hk => by
    have hk' : k + 1 < (y :: rest).length := by simpa using hk
    have ih := split_at_pair (y :: rest) k hk'
    simpa [List.take_succ_cons, List.drop_succ_cons] using congrArg (List.cons x) ih

/-- Expand dummy vertices `Sum.inr d` back into path subsegments. -/
private def expandList (n : ℕ) : List (Fin n ⊕ Fin n) → List ℕ
  | [] => []
  | [Sum.inl x] => [x.val]
  | [Sum.inr _] => []
  | Sum.inl x :: Sum.inr d :: Sum.inl y :: rest =>
    let mid := if x.val = d.val then List.range' (d.val + 1) (y.val - d.val - 1)
               else (List.range' (d.val + 1) (x.val - d.val - 1)).reverse
    x.val :: mid ++ expandList n (Sum.inl y :: rest)
  | Sum.inl x :: rest => x.val :: expandList n rest
  | Sum.inr _ :: rest => expandList n rest

/-- Lift an index path `q` using chords into a vertex list in `G`, replacing shared-`o`
double-chord vertices `j1 - u - j2` with `j1 - o - j2` and single chords `(j, u)` with `j - o - u`. -/
private def liftList {V : Type} (getV : ℕ → V) (S : Finset ℕ)
    (isChord : ℕ → ℕ → Prop) [DecidableRel isChord] (chordO : ℕ → ℕ → V) [DecidableEq V] :
    List ℕ → List V
  | [] => []
  | [x] => [getV x]
  | x :: y :: rest =>
    if isChord x y then
      match rest with
      | z :: rest' =>
        if y ∈ S ∧ isChord y z ∧ chordO x y = chordO y z then
          getV x :: chordO x y :: liftList getV S isChord chordO (z :: rest')
        else
          getV x :: chordO x y :: liftList getV S isChord chordO (y :: z :: rest')
      | [] =>
        getV x :: chordO x y :: [getV y]
    else
      getV x :: liftList getV S isChord chordO (y :: rest)

/-- Preservation of consecutive `Sum.inl` pairs under `expandList`. -/
private theorem expandList_preserves_inl_pair (n : ℕ) :
    ∀ (l : List (Fin n ⊕ Fin n)) (x y : Fin n),
      (∃ l1 l2, l = l1 ++ Sum.inl x :: Sum.inl y :: l2) →
      ∃ q1 q2, expandList n l = q1 ++ x.val :: y.val :: q2 := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h len ih =>
    intro x y ⟨l1, l2, heq⟩
    cases l1 with
    | nil =>
      simp only [List.nil_append] at heq; subst heq
      exact ⟨[], (expandList n (Sum.inl y :: l2)).tail, by
        cases l2 with
        | nil => simp [expandList]
        | cons z zs =>
          cases z with
          | inl z => simp [expandList]
          | inr d =>
            cases zs with
            | nil => simp [expandList]
            | cons w ws =>
              cases w with
              | inl w => simp [expandList]
              | inr d2 => simp [expandList]⟩
    | cons a1 rest1 =>
      subst heq
      cases a1 with
      | inr d =>
        obtain ⟨q1, q2, hq12⟩ := ih (rest1 ++ Sum.inl x :: Sum.inl y :: l2).length (by simp [← hn])
          (rest1 ++ Sum.inl x :: Sum.inl y :: l2) rfl x y ⟨rest1, l2, rfl⟩
        exact ⟨q1, q2, by
          rw [List.cons_append]
          simpa [expandList] using hq12⟩
      | inl a1 =>
        cases rest1 with
        | nil =>
          obtain ⟨q1, q2, hq12⟩ := ih (Sum.inl x :: Sum.inl y :: l2).length (by simp [← hn])
            (Sum.inl x :: Sum.inl y :: l2) rfl x y ⟨[], l2, rfl⟩
          exact ⟨a1.val :: q1, q2, by
            change a1.val :: expandList n (Sum.inl x :: Sum.inl y :: l2) = _
            rw [hq12]; rfl⟩
        | cons a2 rest2 =>
          cases a2 with
          | inl a2 =>
            obtain ⟨q1, q2, hq12⟩ := ih (Sum.inl a2 :: rest2 ++ Sum.inl x :: Sum.inl y :: l2).length
              (by simp [← hn]) (Sum.inl a2 :: rest2 ++ Sum.inl x :: Sum.inl y :: l2) rfl x y
              ⟨Sum.inl a2 :: rest2, l2, rfl⟩
            exact ⟨a1.val :: q1, q2, by
              change a1.val :: expandList n (Sum.inl a2 :: rest2 ++ Sum.inl x :: Sum.inl y :: l2) = _
              rw [hq12]; rfl⟩
          | inr d =>
            cases rest2 with
            | nil =>
              obtain ⟨q1, q2, hq12⟩ := ih (Sum.inl x :: Sum.inl y :: l2).length (by simp [← hn])
                (Sum.inl x :: Sum.inl y :: l2) rfl x y ⟨[], l2, rfl⟩
              let mid := if a1.val = d.val then List.range' (d.val + 1) (x.val - d.val - 1)
                else (List.range' (d.val + 1) (a1.val - d.val - 1)).reverse
              exact ⟨a1.val :: mid ++ q1, q2, by
                change a1.val :: mid ++ expandList n (Sum.inl x :: Sum.inl y :: l2) = _
                rw [hq12]; simp [List.append_assoc]⟩
            | cons a3 rest3 =>
              cases a3 with
              | inl a3 =>
                obtain ⟨q1, q2, hq12⟩ := ih (Sum.inl a3 :: rest3 ++ Sum.inl x :: Sum.inl y :: l2).length
                  (by simp [← hn]) (Sum.inl a3 :: rest3 ++ Sum.inl x :: Sum.inl y :: l2) rfl x y
                  ⟨Sum.inl a3 :: rest3, l2, rfl⟩
                let mid := if a1.val = d.val then List.range' (d.val + 1) (a3.val - d.val - 1)
                  else (List.range' (d.val + 1) (a1.val - d.val - 1)).reverse
                exact ⟨a1.val :: mid ++ q1, q2, by
                  change a1.val :: mid ++ expandList n (Sum.inl a3 :: rest3 ++ Sum.inl x :: Sum.inl y :: l2) = _
                  rw [hq12]; simp [List.append_assoc]⟩
              | inr d2 =>
                obtain ⟨q1, q2, hq12⟩ := ih (Sum.inr d :: Sum.inr d2 :: rest3 ++ Sum.inl x :: Sum.inl y :: l2).length
                  (by simp [← hn]) (Sum.inr d :: Sum.inr d2 :: rest3 ++ Sum.inl x :: Sum.inl y :: l2) rfl x y
                  ⟨Sum.inr d :: Sum.inr d2 :: rest3, l2, rfl⟩
                exact ⟨a1.val :: q1, q2, by
                  change a1.val :: expandList n (Sum.inr d :: Sum.inr d2 :: rest3 ++ Sum.inl x :: Sum.inl y :: l2) = _
                  rw [hq12]; rfl⟩

/-- Specification of `expandList` on chains in the bipartite dummy-subdivided graph `H`. -/
private theorem expandList_spec (L a b : ℕ) (S Inner D_idx : Finset ℕ) (nextS uOf : ℕ → ℕ)
    (A_H B_H : Finset (Fin (L + 1) ⊕ Fin (L + 1)))
    (AdjH : (Fin (L + 1) ⊕ Fin (L + 1)) → (Fin (L + 1) ⊕ Fin (L + 1)) → Prop)
    (hS_le : ∀ x ∈ S, x ≤ L)
    (hbL : b ≤ L)
    (hmem_Inner : ∀ j, j ∈ Inner ↔ a < j ∧ j < b ∧ j ∉ S ∧ (j - 1 ∈ S ∨ j + 1 ∈ S))
    (hD_eq : ∀ d, d ∈ D_idx ↔ d ∈ Inner ∧ d + 1 ∉ S)
    (hnext_mem : ∀ j, j < b → nextS j ∈ S ∧ j < nextS j)
    (hnext_min : ∀ j x, j < b → x ∈ S → j < x → nextS j ≤ x)
    (hA_eq : A_H = Inner.image (fun i => Sum.inl ⟨min i L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))
    (hB_eq : B_H = (S.image (fun i => Sum.inl ⟨min i L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)) ∪
        (D_idx.image (fun i => Sum.inr ⟨min i L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)))
    (hAB_disj : Disjoint A_H B_H)
    (hAdjH_sym : ∀ x y, AdjH x y → AdjH y x)
    (hAdjH_bip : ∀ x y, AdjH x y → (x ∈ A_H ∧ y ∈ B_H) ∨ (x ∈ B_H ∧ y ∈ A_H))
    (hAdjH_inl_inl : ∀ x y : Fin (L + 1), AdjH (Sum.inl x) (Sum.inl y) →
      (x.val + 1 = y.val ∨ y.val + 1 = x.val) ∨
        (x.val ∈ Inner ∧ y.val = uOf x.val) ∨ (y.val ∈ Inner ∧ x.val = uOf y.val))
    (hR_neighbors : ∀ d ∈ D_idx, ∀ y,
      AdjH (Sum.inr ⟨min d L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) y →
        y = Sum.inl ⟨min d L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ ∨
        y = Sum.inl ⟨min (nextS d - 1) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) :
    ∀ l : List (Fin (L + 1) ⊕ Fin (L + 1)),
      l.IsChain AdjH → l.Nodup →
      (∀ x ∈ l, x ∈ A_H ∪ B_H) →
      (∃ u, l.head? = some (Sum.inl u)) →
      (∃ v, l.getLast? = some (Sum.inl v)) →
      (expandList (L + 1) l).head? = l.head?.map (Sum.elim Fin.val Fin.val) ∧
      (expandList (L + 1) l).getLast? = l.getLast?.map (Sum.elim Fin.val Fin.val) ∧
      (expandList (L + 1) l).Nodup ∧
      (∀ w, w ∈ expandList (L + 1) l ↔
        (Sum.inl ⟨min w L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ ∈ l ∧ w ≤ L) ∨
        ∃ d ∈ D_idx, Sum.inr ⟨min d L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ ∈ l ∧
          d < w ∧ w < nextS d - 1) ∧
      (expandList (L + 1) l).IsChain (fun x y => (x + 1 = y ∨ y + 1 = x) ∨
        (x ∈ Inner ∧ y = uOf x) ∨ (y ∈ Inner ∧ x = uOf y)) := by
  let mkL : ℕ → Fin (L + 1) ⊕ Fin (L + 1) := fun i =>
    Sum.inl ⟨min i L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let mkR : ℕ → Fin (L + 1) ⊕ Fin (L + 1) := fun i =>
    Sum.inr ⟨min i L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hmkL_inj : ∀ x y, x ≤ L → y ≤ L → mkL x = mkL y → x = y := by
    intro x y hx hy heq
    have h1 : min x L = min y L := by simpa [mkL] using heq
    rwa [Nat.min_eq_left hx, Nat.min_eq_left hy] at h1
  have hmkR_inj : ∀ x y, x ≤ L → y ≤ L → mkR x = mkR y → x = y := by
    intro x y hx hy heq
    have h1 : min x L = min y L := by simpa [mkR] using heq
    rwa [Nat.min_eq_left hx, Nat.min_eq_left hy] at h1
  have hgap_disj_AB : ∀ d ∈ D_idx, ∀ w, d < w → w < nextS d - 1 → mkL w ∉ A_H ∪ B_H := by
    intro d hdD w h1 h2 hwAB
    obtain ⟨hdI, _⟩ := (hD_eq d).mp hdD
    have hdb : d < b := ((hmem_Inner d).mp hdI).2.1
    have hnd := hnext_mem d hdb
    have hndL : nextS d ≤ L := hS_le _ hnd.1
    have hnoS : ∀ u, d < u → u < nextS d → u ∉ S := fun u hu1 hu2 huS =>
      by have := hnext_min d u hdb huS hu1; omega
    rcases Finset.mem_union.mp hwAB with hwA | hwB
    · rw [hA_eq] at hwA
      rcases Finset.mem_image.mp hwA with ⟨j, hjI, heq⟩
      have hjL : j ≤ L := by have := (hmem_Inner j).mp hjI; omega
      have hjw : j = w := hmkL_inj j w hjL (by omega) heq
      rcases ((hmem_Inner j).mp hjI).2.2.2 with h3 | h3
      · by_cases hdj : j - 1 = d
        · exact ((hmem_Inner d).mp hdI).2.2.1 (hdj ▸ h3)
        · exact hnoS (j - 1) (by omega) (by omega) h3
      · exact hnoS (j + 1) (by omega) (by omega) h3
    · rw [hB_eq] at hwB
      rcases Finset.mem_union.mp hwB with hwS | hwD
      · rcases Finset.mem_image.mp hwS with ⟨u, huS, heq⟩
        have huw : u = w := hmkL_inj u w (hS_le u huS) (by omega) heq
        exact hnoS u (by omega) (by omega) huS
      · rcases Finset.mem_image.mp hwD with ⟨_, _, heq⟩
        simp [mkL] at heq
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h len ih =>
    intro hch hnd hmem hhd hlt
    cases l with
    | nil => simp at hhd
    | cons x xs =>
      cases x with
      | inr d => simp at hhd
      | inl x =>
        have hx_ne : x.val ≤ L := Nat.le_of_lt_succ x.isLt
        have hmkx : mkL x.val = Sum.inl x := by simp [mkL, Nat.min_eq_left hx_ne]
        cases xs with
        | nil =>
          simp only [expandList, List.head?_cons, List.getLast?_singleton,
            Option.map_some, Sum.elim_inl, List.nodup_singleton, List.isChain_singleton,
            true_and, and_true]
          intro w
          constructor
          · intro hw
            simp only [List.mem_singleton] at hw
            subst hw
            left
            exact ⟨by rw [show Sum.inl ⟨min x.val L, _⟩ = mkL x.val from rfl, hmkx]; simp, hx_ne⟩
          · rintro (⟨h1, hwL⟩ | ⟨d, _, h1, _, _⟩)
            · simp only [List.mem_singleton] at h1 ⊢
              have hmkw : (Sum.inl ⟨min w L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
                  Fin (L + 1) ⊕ Fin (L + 1)) = Sum.inl ⟨w, Nat.lt_succ_of_le hwL⟩ := by
                simp [Nat.min_eq_left hwL]
              rw [hmkw] at h1; cases h1; rfl
            · simp at h1
        | cons y ys =>
          cases y with
          | inl y =>
            obtain ⟨hxy_adj, hrest_ch⟩ := List.isChain_cons_cons.mp hch
            obtain ⟨hx_nmem, hrest_nd⟩ := List.nodup_cons.mp hnd
            have hsub := ih (Sum.inl y :: ys).length (by simp [← hn]) (Sum.inl y :: ys) rfl
              hrest_ch hrest_nd (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              ⟨y, rfl⟩ (by simpa using hlt)
            have hexp_eq : expandList (L + 1) (Sum.inl x :: Sum.inl y :: ys) =
                x.val :: expandList (L + 1) (Sum.inl y :: ys) := rfl
            rw [hexp_eq]
            have hx_not_in_rest : x.val ∉ expandList (L + 1) (Sum.inl y :: ys) := by
              intro hmem_x
              rw [hsub.2.2.2.1 x.val] at hmem_x
              rcases hmem_x with ⟨h1, _⟩ | ⟨d, hdD, _, hdx, hxn⟩
              · exact hx_nmem (hmkx ▸ h1)
              · exact hgap_disj_AB d hdD x.val hdx hxn (hmkx.symm ▸ hmem (Sum.inl x) (List.mem_cons_self ..))
            refine ⟨rfl, ?_, List.nodup_cons.mpr ⟨hx_not_in_rest, hsub.2.2.1⟩, ?_, ?_⟩
            · have hne_exp : expandList (L + 1) (Sum.inl y :: ys) ≠ [] := by
                intro hemp; have h1 := hsub.1; rw [hemp] at h1; simp at h1
              rw [List.getLast?_cons_of_ne_nil hne_exp, hsub.2.1]; simp
            · intro w
              rw [List.mem_cons, hsub.2.2.2.1 w]
              constructor
              · rintro (rfl | ⟨h1, hwL⟩ | ⟨d, hd, hdl, h1, h2⟩)
                · left; exact ⟨by rw [show Sum.inl ⟨min x.val L, _⟩ = mkL x.val from rfl, hmkx]; simp, hx_ne⟩
                · left; exact ⟨List.mem_cons_of_mem _ h1, hwL⟩
                · right; exact ⟨d, hd, List.mem_cons_of_mem _ hdl, h1, h2⟩
              · rintro (⟨h1, hwL⟩ | ⟨d, hd, hdl, h1, h2⟩)
                · rcases List.mem_cons.mp h1 with h1' | h1'
                  · left
                    have : mkL w = Sum.inl ⟨w, Nat.lt_succ_of_le hwL⟩ := by simp [mkL, Nat.min_eq_left hwL]
                    have h1'' : mkL w = Sum.inl x := h1'
                    rw [this] at h1''; cases h1''; rfl
                  · right; left; exact ⟨h1', hwL⟩
                · rcases List.mem_cons.mp hdl with hbad | hdl'
                  · simp at hbad
                  · right; right; exact ⟨d, hd, hdl', h1, h2⟩
            · cases hexp : expandList (L + 1) (Sum.inl y :: ys) with
              | nil => have h1 := hsub.1; rw [hexp] at h1; simp at h1
              | cons y' ys' =>
                have hy' : y' = y.val := by
                  have h1 := hsub.1; rw [hexp] at h1; simpa using h1
                subst hy'
                exact List.isChain_cons_cons.mpr ⟨hAdjH_inl_inl x y hxy_adj,
                  by rw [← hexp]; exact hsub.2.2.2.2⟩
          | inr d =>
            cases ys with
            | nil => simp at hlt
            | cons z zs =>
              cases z with
              | inr d2 =>
                obtain ⟨_, h2⟩ := List.isChain_cons_cons.mp hch
                have hadj := (List.isChain_cons_cons.mp h2).1
                have hd1B : Sum.inr d ∈ B_H := by
                  rcases Finset.mem_union.mp (hmem (Sum.inr d) (by simp)) with hA | hB
                  · rw [hA_eq] at hA; rcases Finset.mem_image.mp hA with ⟨_, _, heq⟩; simp at heq
                  · exact hB
                have hd2B : Sum.inr d2 ∈ B_H := by
                  rcases Finset.mem_union.mp (hmem (Sum.inr d2) (by simp)) with hA | hB
                  · rw [hA_eq] at hA; rcases Finset.mem_image.mp hA with ⟨_, _, heq⟩; simp at heq
                  · exact hB
                rcases hAdjH_bip _ _ hadj with ⟨hA, _⟩ | ⟨_, hA⟩
                · exact absurd hA (Finset.disjoint_right.mp hAB_disj hd1B)
                · exact absurd hA (Finset.disjoint_right.mp hAB_disj hd2B)
              | inl z =>
                have hd_ne : d.val ≤ L := Nat.le_of_lt_succ d.isLt
                have hz_ne : z.val ≤ L := Nat.le_of_lt_succ z.isLt
                have hmkd : mkR d.val = Sum.inr d := by simp [mkR, Nat.min_eq_left hd_ne]
                have hmkz : mkL z.val = Sum.inl z := by simp [mkL, Nat.min_eq_left hz_ne]
                have hdD : d.val ∈ D_idx := by
                  rcases Finset.mem_union.mp (hmem (Sum.inr d) (by simp)) with hA | hB
                  · rw [hA_eq] at hA; rcases Finset.mem_image.mp hA with ⟨_, _, heq⟩; simp at heq
                  · rw [hB_eq] at hB
                    rcases Finset.mem_union.mp hB with hS' | hD'
                    · rcases Finset.mem_image.mp hS' with ⟨_, _, heq⟩; simp at heq
                    · rcases Finset.mem_image.mp hD' with ⟨d', hd', heq⟩
                      have hd'L : d' ≤ L := by have := (hmem_Inner d').mp ((hD_eq d').mp hd').1; omega
                      have := hmkR_inj d' d.val hd'L hd_ne (heq.trans hmkd.symm)
                      exact this ▸ hd'
                obtain ⟨hdI, hd1nS⟩ := (hD_eq d.val).mp hdD
                have hdb : d.val < b := ((hmem_Inner d.val).mp hdI).2.1
                have hnd_mem := hnext_mem d.val hdb
                have hnd_ge : d.val + 2 ≤ nextS d.val := by
                  by_contra hlt2
                  have : nextS d.val = d.val + 1 := by omega
                  exact hd1nS (this ▸ hnd_mem.1)
                have hndL : nextS d.val - 1 ≤ L := by have := hS_le (nextS d.val) hnd_mem.1; omega
                obtain ⟨hxd, hrest1⟩ := List.isChain_cons_cons.mp hch
                obtain ⟨hdz, hrest2⟩ := List.isChain_cons_cons.mp hrest1
                have hx_cases : x.val = d.val ∨ x.val = nextS d.val - 1 := by
                  have hdx : AdjH (mkR d.val) (Sum.inl x) := by rw [hmkd]; exact hAdjH_sym _ _ hxd
                  have h1 := hR_neighbors d.val hdD (Sum.inl x) hdx
                  rcases h1 with h1 | h1
                  · exact Or.inl (hmkL_inj x.val d.val hx_ne hd_ne (hmkx.trans h1))
                  · exact Or.inr (hmkL_inj x.val (nextS d.val - 1) hx_ne hndL (hmkx.trans h1))
                have hz_cases : z.val = d.val ∨ z.val = nextS d.val - 1 := by
                  have hdz' : AdjH (mkR d.val) (Sum.inl z) := by rw [hmkd]; exact hdz
                  have h1 := hR_neighbors d.val hdD (Sum.inl z) hdz'
                  rcases h1 with h1 | h1
                  · exact Or.inl (hmkL_inj z.val d.val hz_ne hd_ne (hmkz.trans h1))
                  · exact Or.inr (hmkL_inj z.val (nextS d.val - 1) hz_ne hndL (hmkz.trans h1))
                have hxz_ne : x.val ≠ z.val := by
                  intro heq
                  have hfx : x = z := Fin.ext heq
                  subst hfx
                  exact (List.nodup_cons.mp hnd).1 (by simp)
                have hsub := ih (Sum.inl z :: zs).length (by simp [← hn]) (Sum.inl z :: zs) rfl
                  hrest2 (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
                  (fun w hw => hmem w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
                  ⟨z, rfl⟩ (by simpa using hlt)
                let mid := if x.val = d.val then List.range' (d.val + 1) (z.val - d.val - 1)
                  else (List.range' (d.val + 1) (x.val - d.val - 1)).reverse
                have hexp_eq : expandList (L + 1) (Sum.inl x :: Sum.inr d :: Sum.inl z :: zs) =
                    x.val :: mid ++ expandList (L + 1) (Sum.inl z :: zs) := rfl
                rw [hexp_eq]
                have hmid_mem : ∀ w, w ∈ mid ↔ d.val < w ∧ w < nextS d.val - 1 := by
                  intro w
                  rcases hx_cases with hxd_eq | hxn_eq
                  · have hzn_eq : z.val = nextS d.val - 1 :=
                      hz_cases.resolve_left (fun h => hxz_ne (hxd_eq.trans h.symm))
                    dsimp only [mid]
                    rw [if_pos hxd_eq, hzn_eq, List.mem_range'_1]
                    omega
                  · have hne_xd : x.val ≠ d.val := by omega
                    dsimp only [mid]
                    rw [if_neg hne_xd, hxn_eq, List.mem_reverse, List.mem_range'_1]
                    omega
                have hmid_nd : mid.Nodup := by
                  by_cases h1 : x.val = d.val <;> simp [mid, h1, List.nodup_range']
                have hdisj_gaps : ∀ d2 ∈ D_idx, d2 ≠ d.val →
                    ∀ w, d.val < w → w < nextS d.val - 1 → ¬ (d2 < w ∧ w < nextS d2 - 1) := by
                  intro d2 hd2 hne2 w h1 h2 ⟨h3, h4⟩
                  obtain ⟨hd2I, hd21⟩ := (hD_eq d2).mp hd2
                  have hd2b : d2 < b := ((hmem_Inner d2).mp hd2I).2.1
                  have hd2_prevS : d2 - 1 ∈ S := ((hmem_Inner d2).mp hd2I).2.2.2.resolve_right hd21
                  have hd_prevS : d.val - 1 ∈ S := ((hmem_Inner d.val).mp hdI).2.2.2.resolve_right hd1nS
                  by_cases hlt_d : d.val < d2
                  · have : d2 - 1 = d.val ∨ (d.val < d2 - 1 ∧ d2 - 1 < nextS d.val) := by omega
                    rcases this with h | ⟨h5, h6⟩
                    · exact ((hmem_Inner d.val).mp hdI).2.2.1 (h ▸ hd2_prevS)
                    · have := hnext_min d.val (d2 - 1) hdb hd2_prevS h5; omega
                  · have hlt2 : d2 < d.val := by omega
                    have : d.val - 1 = d2 ∨ (d2 < d.val - 1 ∧ d.val - 1 < nextS d2) := by omega
                    rcases this with h | ⟨h5, h6⟩
                    · exact ((hmem_Inner d2).mp hd2I).2.2.1 (h ▸ hd_prevS)
                    · have := hnext_min d2 (d.val - 1) hd2b hd_prevS h5; omega
                have hd_not_rest : mkR d.val ∉ Sum.inl z :: zs := by
                  rw [hmkd]; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
                have hx_not_rest : x.val ∉ expandList (L + 1) (Sum.inl z :: zs) := by
                  intro hmx
                  rw [hsub.2.2.2.1 x.val] at hmx
                  rcases hmx with ⟨h1, _⟩ | ⟨d2, hd2, _, h1, h2⟩
                  · rw [show Sum.inl ⟨min x.val L, _⟩ = mkL x.val from rfl, hmkx] at h1
                    exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ h1)
                  · exact hgap_disj_AB d2 hd2 x.val h1 h2 (hmkx.symm ▸ hmem (Sum.inl x) (List.mem_cons_self ..))
                have hmid_disj_rest : ∀ w ∈ mid, w ∉ expandList (L + 1) (Sum.inl z :: zs) := by
                  intro w hwm hwr
                  obtain ⟨h1, h2⟩ := (hmid_mem w).mp hwm
                  rw [hsub.2.2.2.1 w] at hwr
                  rcases hwr with ⟨h3, _⟩ | ⟨d2, hd2, hdl2, h3, h4⟩
                  · exact hgap_disj_AB d.val hdD w h1 h2
                      (hmem (mkL w) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))
                  · have hne2 : d2 ≠ d.val := fun heq => hd_not_rest (heq ▸ hdl2)
                    exact hdisj_gaps d2 hd2 hne2 w h1 h2 ⟨h3, h4⟩
                have hx_not_mid : x.val ∉ mid := by
                  intro h; obtain ⟨h1, h2⟩ := (hmid_mem x.val).mp h
                  rcases hx_cases with h3 | h3 <;> omega
                have hnd_final : (x.val :: mid ++ expandList (L + 1) (Sum.inl z :: zs)).Nodup := by
                  rw [List.cons_append, List.nodup_cons, List.nodup_append]
                  refine ⟨fun h => ?_, hmid_nd, hsub.2.2.1, fun w hwm u hwr heq =>
                    hmid_disj_rest w hwm (heq ▸ hwr)⟩
                  rcases List.mem_append.mp h with h1 | h2
                  · exact hx_not_mid h1
                  · exact hx_not_rest h2
                have hrange_step : ∀ a0 n0, (List.range' a0 n0).IsChain (fun u v => u + 1 = v ∨ v + 1 = u) := by
                  intro a0 n0
                  induction n0 generalizing a0 with
                  | zero => simp
                  | succ n0 ih0 =>
                    cases n0 with
                    | zero => simp
                    | succ m0 =>
                      rw [List.range'_succ, List.range'_succ, List.isChain_cons_cons]
                      exact ⟨Or.inl rfl, by simpa [List.range'_succ] using ih0 (a0 + 1)⟩
                have hchain_xmidz : (x.val :: mid ++ [z.val]).IsChain (fun u v => u + 1 = v ∨ v + 1 = u) := by
                  rcases hx_cases with hxd_eq | hxn_eq
                  · have hzn_eq : z.val = nextS d.val - 1 :=
                      hz_cases.resolve_left (fun h => hxz_ne (hxd_eq.trans h.symm))
                    have heq_r : x.val :: mid ++ [z.val] = List.range' d.val (nextS d.val - d.val) := by
                      dsimp only [mid]
                      rw [if_pos hxd_eq, hxd_eq, hzn_eq]
                      have h1 : List.range' d.val (nextS d.val - d.val) =
                          d.val :: List.range' (d.val + 1) (nextS d.val - d.val - 1) := by
                        conv_lhs => rw [show nextS d.val - d.val = (nextS d.val - d.val - 1) + 1 by omega]
                        rw [List.range'_succ]
                      rw [h1]
                      have h2 : nextS d.val - d.val - 1 = (nextS d.val - 1 - d.val - 1) + 1 := by omega
                      rw [h2, List.range'_concat]
                      simp only [List.cons_append, one_mul, mul_one]
                      rw [show d.val + 1 + (nextS d.val - 1 - d.val - 1) = nextS d.val - 1 by omega]
                    rw [heq_r]; exact hrange_step d.val (nextS d.val - d.val)
                  · have hzd_eq : z.val = d.val :=
                      hz_cases.resolve_right (fun h => hxz_ne (hxn_eq.trans h.symm))
                    have hne_xd : x.val ≠ d.val := by omega
                    have heq_r : x.val :: mid ++ [z.val] = (List.range' d.val (nextS d.val - d.val)).reverse := by
                      dsimp only [mid]
                      rw [if_neg hne_xd, hxn_eq, hzd_eq]
                      have h1 : List.range' d.val (nextS d.val - d.val) =
                          d.val :: List.range' (d.val + 1) (nextS d.val - 1 - d.val - 1) ++ [nextS d.val - 1] := by
                        conv_lhs => rw [show nextS d.val - d.val = (nextS d.val - d.val - 1) + 1 by omega]
                        rw [List.range'_succ]
                        have h2 : nextS d.val - d.val - 1 = (nextS d.val - 1 - d.val - 1) + 1 := by omega
                        rw [h2, List.range'_concat]
                        simp only [List.cons_append, one_mul]
                        rw [show d.val + 1 + (nextS d.val - 1 - d.val - 1) = nextS d.val - 1 by omega]
                      rw [h1, List.reverse_append, List.reverse_cons]
                      simp [List.append_assoc]
                    rw [heq_r]
                    exact isChain_reverse (fun _ _ h => h.symm) (hrange_step d.val (nextS d.val - d.val))
                have hchain_final : (x.val :: mid ++ expandList (L + 1) (Sum.inl z :: zs)).IsChain
                    (fun u v => (u + 1 = v ∨ v + 1 = u) ∨
                      (u ∈ Inner ∧ v = uOf u) ∨ (v ∈ Inner ∧ u = uOf v)) := by
                  cases hexpz : expandList (L + 1) (Sum.inl z :: zs) with
                  | nil => have h1 := hsub.1; rw [hexpz] at h1; simp at h1
                  | cons z' zs' =>
                    have hz' : z' = z.val := by
                      have h1 := hsub.1; rw [hexpz] at h1; simpa using h1
                    subst hz'
                    have h1 : (x.val :: mid ++ [z.val]).IsChain
                        (fun u v => (u + 1 = v ∨ v + 1 = u) ∨
                          (u ∈ Inner ∧ v = uOf u) ∨ (v ∈ Inner ∧ u = uOf v)) :=
                      hchain_xmidz.imp (fun _ _ h => Or.inl h)
                    have h2 : (z.val :: zs').IsChain
                        (fun u v => (u + 1 = v ∨ v + 1 = u) ∨
                          (u ∈ Inner ∧ v = uOf u) ∨ (v ∈ Inner ∧ u = uOf v)) := by
                      rw [← hexpz]; exact hsub.2.2.2.2
                    have heq_app : x.val :: mid ++ z.val :: zs' = (x.val :: mid) ++ (z.val :: zs') := rfl
                    rw [heq_app, List.isChain_append]
                    rw [List.isChain_append] at h1
                    refine ⟨h1.1, h2, ?_⟩
                    intro u hu v hv
                    simp at hv; subst hv
                    exact h1.2.2 u hu z.val rfl
                refine ⟨by simp, ?_, hnd_final, ?_, hchain_final⟩
                · have hne_exp : expandList (L + 1) (Sum.inl z :: zs) ≠ [] := by
                    intro hemp; have h1 := hsub.1; rw [hemp] at h1; simp at h1
                  rw [List.getLast?_append_of_ne_nil _ hne_exp, hsub.2.1]; simp
                · intro w
                  rw [List.cons_append, List.mem_cons, List.mem_append, hmid_mem w, hsub.2.2.2.1 w]
                  constructor
                  · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, hwL⟩ | ⟨d2, hd2, hdl2, h1, h2⟩)
                    · left; exact ⟨by rw [show Sum.inl ⟨min x.val L, _⟩ = mkL x.val from rfl, hmkx]; simp, hx_ne⟩
                    · right; exact ⟨d.val, hdD, by rw [show Sum.inr ⟨min d.val L, _⟩ = mkR d.val from rfl, hmkd]; simp, h1, h2⟩
                    · left; exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), hwL⟩
                    · right; exact ⟨d2, hd2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdl2), h1, h2⟩
                  · rintro (⟨h1, hwL⟩ | ⟨d2, hd2, hdl2, h1, h2⟩)
                    · rcases List.mem_cons.mp h1 with h1' | h1'
                      · left
                        have : mkL w = Sum.inl ⟨w, Nat.lt_succ_of_le hwL⟩ := by simp [mkL, Nat.min_eq_left hwL]
                        have h1'' : mkL w = Sum.inl x := h1'
                        rw [this] at h1''; cases h1''; rfl
                      · rcases List.mem_cons.mp h1' with hbad | h1''
                        · simp at hbad
                        · right; right; left; exact ⟨h1'', hwL⟩
                    · rcases List.mem_cons.mp hdl2 with hbad | hdl2'
                      · simp at hbad
                      · rcases List.mem_cons.mp hdl2' with heqd | hdl2''
                        · have hd2L : d2 ≤ L := by have := (hmem_Inner d2).mp ((hD_eq d2).mp hd2).1; omega
                          have : d2 = d.val := hmkR_inj d2 d.val hd2L hd_ne (heqd.trans hmkd.symm)
                          subst this
                          right; left; exact ⟨h1, h2⟩
                        · right; right; right; exact ⟨d2, hd2, hdl2'', h1, h2⟩

/-- Lift a second Hamiltonian index path `q` on `[a..b]` (with at least one chord edge)
into a strictly longer simple `(s, t)`-path in `G`, using minimality of `S`. -/
private theorem lift_q_to_longer {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (S Inner : Finset ℕ) (a b : ℕ) (rep : V → ℕ) (oOf : ℕ → V) (uOf : ℕ → ℕ)
    (hS_le : ∀ x ∈ S, x ≤ P.length)
    (hS_ind : ∀ x ∈ S, x + 1 ∉ S)
    (hS_min : ∀ S' : Finset ℕ, IsClosedIdx G P S' → S.card ≤ S'.card)
    (haS : a ∈ S) (hbS : b ∈ S) (hab_lt : a + 2 ≤ b) (hbL : b ≤ P.length)
    (hS_ge_a : ∀ x ∈ S, a ≤ x) (hS_le_b : ∀ x ∈ S, x ≤ b)
    (hmem_Inner : ∀ j, j ∈ Inner ↔ a < j ∧ j < b ∧ j ∉ S ∧ (j - 1 ∈ S ∨ j + 1 ∈ S))
    (huOf_def : ∀ j, uOf j = rep (oOf j))
    (hoOf_spec : ∀ j ∈ Inner, oOf j ∉ P.support ∧ G.Adj (P.getVert j) (oOf j) ∧
      uOf j ∈ S ∧ G.Adj (oOf j) (P.getVert (uOf j)))
    (huOf_ne_consec : ∀ j ∈ Inner, uOf j ≠ j ∧ uOf j ≠ j - 1 ∧ uOf j ≠ j + 1)
    (q : List ℕ) (hq_head : q.head? = some a) (hq_last : q.getLast? = some b)
    (hq_nd : q.Nodup) (hq_mem_iff : ∀ w, w ∈ q ↔ a ≤ w ∧ w ≤ b)
    (hq_len : q.length = b - a + 1)
    (hq_ch : q.IsChain (fun x y => (x + 1 = y ∨ y + 1 = x) ∨
      (x ∈ Inner ∧ y = uOf x) ∨ (y ∈ Inner ∧ x = uOf y)))
    (hq_has_chord : ∃ (k : ℕ) (hk : k + 1 < q.length),
      (q[k]'(Nat.lt_of_succ_lt hk) ∈ Inner ∧ q[k + 1]'hk = uOf (q[k]'(Nat.lt_of_succ_lt hk))) ∨
      (q[k + 1]'hk ∈ Inner ∧ q[k]'(Nat.lt_of_succ_lt hk) = uOf (q[k + 1]'hk))) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  let isChord : ℕ → ℕ → Prop := fun x y =>
    (x ∈ Inner ∧ y = uOf x) ∨ (y ∈ Inner ∧ x = uOf y)
  have hchord_sym : ∀ x y, isChord x y → isChord y x := fun _ _ h => h.symm
  have hchord_ne_P : ∀ x y, isChord x y → x + 1 ≠ y ∧ y + 1 ≠ x := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · obtain ⟨_, h1, h2⟩ := huOf_ne_consec x hx
      exact ⟨fun h => h2 h.symm, fun h => h1 (by omega)⟩
    · obtain ⟨_, h1, h2⟩ := huOf_ne_consec y hy
      exact ⟨fun h => h1 (by omega), fun h => h2 h.symm⟩
  let adjInQ : ℕ → ℕ → Prop := fun x y =>
    ∃ (k : ℕ) (hk : k + 1 < q.length), (q[k]'(Nat.lt_of_succ_lt hk) = x ∧ q[k + 1]'hk = y) ∨
      (q[k]'(Nat.lt_of_succ_lt hk) = y ∧ q[k + 1]'hk = x)
  have hadjInQ_sym : ∀ x y, adjInQ x y → adjInQ y x := by
    rintro x y ⟨k, hk, h | h⟩
    · exact ⟨k, hk, Or.inr h⟩
    · exact ⟨k, hk, Or.inl h⟩
  have hadjInQ_rel : ∀ x y, adjInQ x y → (x + 1 = y ∨ y + 1 = x) ∨ isChord x y := by
    rintro x y ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact List.isChain_iff_getElem.mp hq_ch k hk
    · rcases List.isChain_iff_getElem.mp hq_ch k hk with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hq_idx_of_mem : ∀ x, a ≤ x → x ≤ b → ∃ (k : ℕ) (hk : k < q.length), q[k]'hk = x := by
    intro x hax hxb
    have hmem : x ∈ q := (hq_mem_iff x).mpr ⟨hax, hxb⟩
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hmem
    exact ⟨k, hk, hkx⟩
  have hq_int_two_nbs : ∀ x, a < x → x < b →
      ∃ n1 n2, n1 ≠ n2 ∧ adjInQ x n1 ∧ adjInQ x n2 ∧ ∀ y, adjInQ x y → y = n1 ∨ y = n2 := by
    intro x hax hxb
    obtain ⟨k, hk, hkx⟩ := hq_idx_of_mem x (by omega) (by omega)
    have hk0 : 0 < k := by
      by_contra h0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      have h1 := head?_eq_some_zero q hk
      rw [hq_head, hkx] at h1; cases h1; omega
    have hklast : k + 1 < q.length := by
      by_contra hge
      have hk_eq : k = q.length - 1 := by omega
      have h1 := getLast?_eq_some_last q (by omega)
      rw [hq_last] at h1
      have hkx' : q[q.length - 1]'(by omega) = x := by simpa [hk_eq] using hkx
      rw [hkx'] at h1; cases h1; omega
    let n1 := q[k - 1]'(by omega)
    let n2 := q[k + 1]'hklast
    have hne : n1 ≠ n2 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hq_nd).mp heq; omega
    refine ⟨n1, n2, hne, ?_, ?_, ?_⟩
    · refine ⟨k - 1, by omega, Or.inr ⟨rfl, ?_⟩⟩
      simpa [Nat.sub_add_cancel hk0] using hkx
    · exact ⟨k, hklast, Or.inl ⟨hkx, rfl⟩⟩
    · rintro y ⟨m, hm, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩
      · have hmk : m = k := (List.Nodup.getElem_inj_iff hq_nd).mp (hm1.trans hkx.symm)
        subst hmk; exact Or.inr hm2.symm
      · have hmk : m + 1 = k := (List.Nodup.getElem_inj_iff hq_nd).mp (hm2.trans hkx.symm)
        have : m = k - 1 := by omega
        subst this; exact Or.inl hm1.symm
  have hq_end_one_nb : ∀ x, (x = a ∨ x = b) →
      ∃ n1, adjInQ x n1 ∧ ∀ y, adjInQ x y → y = n1 := by
    intro x hx
    rcases hx with hxa | hxb
    · rw [hxa]
      have hlen2 : 1 < q.length := by omega
      have h0 : q[0]'(by omega) = a := by
        have h1 := head?_eq_some_zero q (by omega)
        rw [hq_head] at h1; exact Option.some.inj h1.symm
      refine ⟨q[1]'hlen2, ⟨0, hlen2, Or.inl ⟨h0, rfl⟩⟩, ?_⟩
      rintro y ⟨m, hm, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩
      · have : m = 0 := (List.Nodup.getElem_inj_iff hq_nd).mp (hm1.trans h0.symm)
        subst this; exact hm2.symm
      · have : m + 1 = 0 := (List.Nodup.getElem_inj_iff hq_nd).mp (hm2.trans h0.symm)
        omega
    · rw [hxb]
      have hlen2 : 1 < q.length := by omega
      have hlast_eq : q[q.length - 1]'(by omega) = b := by
        have h1 := getLast?_eq_some_last q (by omega)
        rw [hq_last] at h1; exact Option.some.inj h1.symm
      refine ⟨q[q.length - 2]'(by omega), ⟨q.length - 2, by omega, Or.inr ⟨rfl, ?_⟩⟩, ?_⟩
      · simpa [show q.length - 2 + 1 = q.length - 1 by omega] using hlast_eq
      · rintro y ⟨m, hm, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩
        · have : m = q.length - 1 := (List.Nodup.getElem_inj_iff hq_nd).mp (hm1.trans hlast_eq.symm)
          omega
        · have : m + 1 = q.length - 1 := (List.Nodup.getElem_inj_iff hq_nd).mp (hm2.trans hlast_eq.symm)
          have hm_eq : m = q.length - 2 := by omega
          subst hm_eq; exact hm1.symm
  have hS1_exists : ∃ u ∈ S, (∃ j, adjInQ u j ∧ isChord u j) ∧
      ¬ (∃ j1 j2, j1 ≠ j2 ∧ adjInQ u j1 ∧ isChord u j1 ∧ adjInQ u j2 ∧ isChord u j2) := by
    by_contra hnoS1
    push_neg at hnoS1
    let S2 : Finset ℕ := S.filter (fun u => ∃ j, adjInQ u j ∧ isChord u j)
    have hS2_two : ∀ u ∈ S2, ∃ j1 j2, j1 ≠ j2 ∧ adjInQ u j1 ∧ isChord u j1 ∧
        adjInQ u j2 ∧ isChord u j2 := by
      intro u hu
      obtain ⟨huS, hex⟩ := Finset.mem_filter.mp hu
      exact hnoS1 u huS hex
    have ha_not_S2 : a ∉ S2 := by
      intro ha2
      obtain ⟨j1, j2, hne, h1, _, h2, _⟩ := hS2_two a ha2
      obtain ⟨n1, _, hall⟩ := hq_end_one_nb a (Or.inl rfl)
      exact hne ((hall j1 h1).trans (hall j2 h2).symm)
    have hb_not_S2 : b ∉ S2 := by
      intro hb2
      obtain ⟨j1, j2, hne, h1, _, h2, _⟩ := hS2_two b hb2
      obtain ⟨n1, _, hall⟩ := hq_end_one_nb b (Or.inr rfl)
      exact hne ((hall j1 h1).trans (hall j2 h2).symm)
    have hS2_ne : S2.Nonempty := by
      obtain ⟨k, hk, hch_k⟩ := hq_has_chord
      rcases hch_k with ⟨hxI, hy_eq⟩ | ⟨hyI, hx_eq⟩
      · refine ⟨uOf (q[k]'(Nat.lt_of_succ_lt hk)), Finset.mem_filter.mpr ⟨(hoOf_spec _ hxI).2.2.1,
          q[k]'(Nat.lt_of_succ_lt hk), ⟨k, hk, Or.inr ⟨rfl, hy_eq⟩⟩, Or.inr ⟨hxI, rfl⟩⟩⟩
      · refine ⟨uOf (q[k + 1]'hk), Finset.mem_filter.mpr ⟨(hoOf_spec _ hyI).2.2.1,
          q[k + 1]'hk, ⟨k, hk, Or.inl ⟨hx_eq, rfl⟩⟩, Or.inr ⟨hyI, rfl⟩⟩⟩
    have hS2_no_P : ∀ u ∈ S2, ∀ y, adjInQ u y → isChord u y := by
      intro u hu y huy
      have huS := (Finset.mem_filter.mp hu).1
      have hau : a < u := lt_of_le_of_ne (hS_ge_a u huS) (fun h => ha_not_S2 (h ▸ hu))
      have hub : u < b := lt_of_le_of_ne (hS_le_b u huS) (fun h => hb_not_S2 (h ▸ hu))
      obtain ⟨j1, j2, hne, h1, hc1, h2, hc2⟩ := hS2_two u hu
      obtain ⟨n1, n2, _, _, _, hall⟩ := hq_int_two_nbs u hau hub
      have hj1 := hall j1 h1
      have hj2 := hall j2 h2
      have hy := hall y huy
      rcases hj1 with rfl | rfl <;> rcases hj2 with h | h
      · exact absurd h.symm hne
      · subst h; rcases hy with rfl | rfl <;> assumption
      · subst h; rcases hy with rfl | rfl <;> assumption
      · exact absurd h.symm hne
    have hS2_inner : ∀ j, (j - 1 ∈ S2 ∨ j + 1 ∈ S2) → j ∈ Inner ∧ uOf j ∈ S2 := by
      intro j hadj2
      have hu_ex : ∃ u ∈ S2, u + 1 = j ∨ j + 1 = u := by
        rcases hadj2 with h | h
        · have huS := (Finset.mem_filter.mp h).1
          have hau : a < j - 1 := lt_of_le_of_ne (hS_ge_a _ huS) (fun e => ha_not_S2 (e ▸ h))
          exact ⟨j - 1, h, Or.inl (by omega)⟩
        · exact ⟨j + 1, h, Or.inr rfl⟩
      obtain ⟨u, hu2, hju⟩ := hu_ex
      have huS := (Finset.mem_filter.mp hu2).1
      have hau : a < u := lt_of_le_of_ne (hS_ge_a u huS) (fun e => ha_not_S2 (e ▸ hu2))
      have hub : u < b := lt_of_le_of_ne (hS_le_b u huS) (fun e => hb_not_S2 (e ▸ hu2))
      have hjnS : j ∉ S := by
        rcases hju with rfl | rfl
        · exact hS_ind u huS
        · intro hjS; exact hS_ind j hjS huS
      have haj : a < j := by
        have hle : a ≤ j := by omega
        exact lt_of_le_of_ne hle (fun h => hjnS (h ▸ haS))
      have hjb : j < b := by
        have hle : j ≤ b := by omega
        exact lt_of_le_of_ne hle (fun h => hjnS (h ▸ hbS))
      have hjI : j ∈ Inner := by
        refine (hmem_Inner j).mpr ⟨haj, hjb, hjnS, ?_⟩
        rcases hju with rfl | rfl
        · exact Or.inl (by simpa using huS)
        · exact Or.inr huS
      have hnot_adj : ¬ adjInQ u j := by
        intro hadj
        have hc := hS2_no_P u hu2 j hadj
        have := hchord_ne_P u j hc
        rcases hju with h | h
        · exact this.1 h
        · exact this.2 h
      obtain ⟨n1, n2, hne, h1, h2, _⟩ := hq_int_two_nbs j haj hjb
      have hnb_set : ∀ y, adjInQ j y → y = j - 1 ∨ y = j + 1 ∨ y = uOf j := by
        intro y hjy
        rcases hadjInQ_rel j y hjy with (h | h) | (⟨_, h⟩ | ⟨hyI, h⟩)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr h)
        · exact absurd (h ▸ (hoOf_spec y hyI).2.2.1) hjnS
      have hn1_ne_u : n1 ≠ u := fun h => hnot_adj (hadjInQ_sym j u (h ▸ h1))
      have hn2_ne_u : n2 ≠ u := fun h => hnot_adj (hadjInQ_sym j u (h ▸ h2))
      have hch_in_q : adjInQ j (uOf j) := by
        rcases hnb_set n1 h1 with h1' | h1' | h1' <;> rcases hnb_set n2 h2 with h2' | h2' | h2'
        · exact absurd (h1'.trans h2'.symm) hne
        · rcases hju with h | h <;> [exact absurd (by omega : n1 = u) hn1_ne_u;
            exact absurd (by omega : n2 = u) hn2_ne_u]
        · exact h2' ▸ h2
        · rcases hju with h | h <;> [exact absurd (by omega : n2 = u) hn2_ne_u;
            exact absurd (by omega : n1 = u) hn1_ne_u]
        · exact absurd (h1'.trans h2'.symm) hne
        · exact h2' ▸ h2
        · exact h1' ▸ h1
        · exact h1' ▸ h1
        · exact h1' ▸ h1
      refine ⟨hjI, Finset.mem_filter.mpr ⟨(hoOf_spec j hjI).2.2.1, j,
        hadjInQ_sym j (uOf j) hch_in_q, Or.inr ⟨hjI, rfl⟩⟩⟩
    have hS2_closed : IsClosedIdx G P S2 := by
      refine ⟨fun x hx => hS_le x (Finset.mem_filter.mp hx).1,
        fun x hx hx1 => hS_ind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1, ?_, ?_⟩
      · obtain ⟨u0, hu0⟩ := hS2_ne
        have hS2_ne : S2.Nonempty := ⟨u0, hu0⟩
        have hu1 := (hS2_inner (u0 + 1) (Or.inl (by simpa using hu0)))
        have hu1_ne : uOf (u0 + 1) ≠ u0 := by
          have := (huOf_ne_consec (u0 + 1) hu1.1).2.1
          simpa using this
        let a2 := S2.min' hS2_ne
        let b2 := S2.max' hS2_ne
        have ha2 : a2 ∈ S2 := Finset.min'_mem S2 hS2_ne
        have hb2 : b2 ∈ S2 := Finset.max'_mem S2 hS2_ne
        have hab2 : a2 < b2 := by
          have h1 : a2 ≤ u0 := Finset.min'_le S2 u0 hu0
          have h2 : a2 ≤ uOf (u0 + 1) := Finset.min'_le S2 _ hu1.2
          have h3 : u0 ≤ b2 := Finset.le_max' S2 u0 hu0
          have h4 : uOf (u0 + 1) ≤ b2 := Finset.le_max' S2 _ hu1.2
          omega
        have ha21_nS2 : a2 + 1 ∉ S2 :=
          fun h => hS_ind a2 (Finset.mem_filter.mp ha2).1 (Finset.mem_filter.mp h).1
        have hab2_2 : a2 + 1 < b2 := by
          by_contra hge
          have : b2 = a2 + 1 := by omega
          exact ha21_nS2 (this ▸ hb2)
        exact ⟨a2, a2 + 1, b2, by omega, hab2_2, ha2, hb2, ha21_nS2, Or.inl (by simpa using ha2)⟩
      · intro i j k hij hjk hi2 hk2 hj2 hadj2
        obtain ⟨hjI, hu2⟩ := hS2_inner j hadj2
        obtain ⟨ho, hjo, _, hou⟩ := hoOf_spec j hjI
        exact ⟨oOf j, ho, hjo, uOf j, hu2, hou⟩
    have hcard_lt : S2.card < S.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ S, fun heq => ha_not_S2 (heq ▸ haS)⟩
    exact absurd (hS_min S2 hS2_closed) (by omega)
  let chordO : ℕ → ℕ → V := fun x y => if x ∈ Inner then oOf x else oOf y
  have hchordO_spec : ∀ x y, isChord x y →
      chordO x y ∉ P.support ∧ G.Adj (P.getVert x) (chordO x y) ∧
      G.Adj (chordO x y) (P.getVert y) ∧
      ((x ∈ Inner ∧ y ∈ S ∧ rep (chordO x y) = y) ∨
       (y ∈ Inner ∧ x ∈ S ∧ rep (chordO x y) = x)) := by
    rintro x y (⟨hxI, rfl⟩ | ⟨hyI, rfl⟩)
    · have hspec := hoOf_spec x hxI
      have hrep : rep (oOf x) = uOf x := (huOf_def x).symm
      refine ⟨by simp [chordO, hxI, hspec.1], by simp [chordO, hxI, hspec.2.1],
        by simp [chordO, hxI, hspec.2.2.2], Or.inl ⟨hxI, hspec.2.2.1, by simp [chordO, hxI, hrep]⟩⟩
    · have hspec := hoOf_spec y hyI
      have hxnI : uOf y ∉ Inner := fun h => ((hmem_Inner _).mp h).2.2.1 hspec.2.2.1
      have hrep : rep (oOf y) = uOf y := (huOf_def y).symm
      refine ⟨by simp [chordO, hxnI, hspec.1], by simp [chordO, hxnI, hspec.2.2.2.symm],
        by simp [chordO, hxnI, hspec.2.1.symm], Or.inr ⟨hyI, hspec.2.2.1, by simp [chordO, hxnI, hrep]⟩⟩
  let lift := liftList P.getVert S isChord chordO
  have hlift_spec : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, a ≤ x ∧ x ≤ b) →
      l.IsChain (fun x y => (x + 1 = y ∨ y + 1 = x) ∨ isChord x y) →
      (l ≠ [] → (lift l).head? = l.head?.map P.getVert ∧
        (lift l).getLast? = l.getLast?.map P.getVert) ∧
      (lift l).IsChain G.Adj ∧
      (lift l).Nodup ∧
      l.length ≤ (lift l).length ∧
      (∀ v ∈ lift l, (∃ w ∈ l, v = P.getVert w) ∨
        (v ∉ P.support ∧ ∃ (k : ℕ) (hk : k + 1 < l.length),
          isChord (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk) ∧
          v = chordO (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk))) := by
    suffices ∀ len (l : List ℕ), l.length = len → l.Nodup → (∀ x ∈ l, a ≤ x ∧ x ≤ b) →
      l.IsChain (fun x y => (x + 1 = y ∨ y + 1 = x) ∨ isChord x y) →
      (l ≠ [] → (lift l).head? = l.head?.map P.getVert ∧
        (lift l).getLast? = l.getLast?.map P.getVert) ∧
      (lift l).IsChain G.Adj ∧
      (lift l).Nodup ∧
      l.length ≤ (lift l).length ∧
      (∀ v ∈ lift l, (∃ w ∈ l, v = P.getVert w) ∨
        (v ∉ P.support ∧ ∃ (k : ℕ) (hk : k + 1 < l.length),
          isChord (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk) ∧
          v = chordO (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk))) from
      fun l => this l.length l rfl
    intro len
    induction len using Nat.strong_induction_on with
    | h len ih =>
      intro l hn hnd hbound hch
      cases l with
      | nil => simp [lift, liftList]
      | cons x xs =>
        cases xs with
        | nil =>
          refine ⟨fun _ => ⟨by simp [lift, liftList], by simp [lift, liftList]⟩,
            by simp [lift, liftList], by simp [lift, liftList], by simp [lift, liftList], ?_⟩
          intro v hv
          simp only [lift, liftList, List.mem_singleton] at hv
          exact Or.inl ⟨x, List.mem_singleton_self x, hv⟩
        | cons y rest =>
          obtain ⟨hxy, hch_rest⟩ := List.isChain_cons_cons.mp hch
          obtain ⟨hx_nmem, hnd_rest⟩ := List.nodup_cons.mp hnd
          have hbx := hbound x (by simp)
          have hby := hbound y (by simp)
          have hbound_rest : ∀ w ∈ y :: rest, a ≤ w ∧ w ≤ b :=
            fun w hw => hbound w (List.mem_cons_of_mem _ hw)
          by_cases hxyc : isChord x y
          · have hco := hchordO_spec x y hxyc
            cases rest with
            | nil =>
              have hlift_eq : lift [x, y] = [P.getVert x, chordO x y, P.getVert y] := by
                simp [lift, liftList, hxyc]
              rw [hlift_eq]
              have hxy_ne : P.getVert x ≠ P.getVert y := by
                intro heq
                have := getVert_inj hP (by omega) (by omega) heq
                exact hx_nmem (by simp [this])
              refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_, by simp, ?_⟩
              · rw [List.isChain_cons_cons, List.isChain_cons_cons]
                exact ⟨hco.2.1, hco.2.2.1, by simp⟩
              · rw [List.nodup_cons, List.nodup_cons]
                refine ⟨?_, ?_, by simp⟩
                · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
                  exact ⟨fun h => hco.1 (h ▸ P.getVert_mem_support x), hxy_ne⟩
                · simp only [List.mem_singleton]
                  exact fun h => hco.1 (h.symm ▸ P.getVert_mem_support y)
              · intro v hv
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl
                · exact Or.inl ⟨x, by simp, rfl⟩
                · exact Or.inr ⟨hco.1, 0, by simp, hxyc, rfl⟩
                · exact Or.inl ⟨y, by simp, rfl⟩
            | cons z rest' =>
              by_cases hskip : y ∈ S ∧ isChord y z ∧ chordO x y = chordO y z
              · have hlift_eq : lift (x :: y :: z :: rest') =
                    P.getVert x :: chordO x y :: lift (z :: rest') := by
                  simp [lift, liftList, hxyc, hskip]
                rw [hlift_eq]
                obtain ⟨_, hch_z⟩ := List.isChain_cons_cons.mp hch_rest
                obtain ⟨hy_nmem, hnd_z⟩ := List.nodup_cons.mp hnd_rest
                have hsub := ih (z :: rest').length (by simp [← hn]) (z :: rest') rfl hnd_z
                  (fun w hw => hbound_rest w (List.mem_cons_of_mem _ hw)) hch_z
                have hsub_hl := hsub.1 (by simp)
                have hco_yz := hchordO_spec y z hskip.2.1
                have hxo_adj : G.Adj (P.getVert x) (chordO x y) := hco.2.1
                have hoz_adj : G.Adj (chordO x y) (P.getVert z) := by
                  rw [hskip.2.2]; exact hco_yz.2.2.1
                have hchain_new : (P.getVert x :: chordO x y :: lift (z :: rest')).IsChain G.Adj := by
                  cases hzr : lift (z :: rest') with
                  | nil => have := hsub_hl.1; rw [hzr] at this; simp at this
                  | cons u us =>
                    have hu : u = P.getVert z := by
                      have := hsub_hl.1; rw [hzr] at this; simpa using this
                    subst hu
                    rw [List.isChain_cons_cons, List.isChain_cons_cons]
                    exact ⟨hxo_adj, hoz_adj, by rw [← hzr]; exact hsub.2.1⟩
                have ho_not_sub : chordO x y ∉ lift (z :: rest') := by
                  intro hmem
                  rcases hsub.2.2.2.2 _ hmem with ⟨w, _, heq⟩ | ⟨_, k, hk, hck, heq⟩
                  · exact hco.1 (heq ▸ P.getVert_mem_support w)
                  · have hrep_y : rep (chordO x y) = y := by
                      rcases hco.2.2.2 with ⟨_, _, h⟩ | ⟨hyI, _, _⟩
                      · exact h
                      · exact absurd hskip.1 ((hmem_Inner y).mp hyI).2.2.1
                    have hco_k := hchordO_spec _ _ hck
                    rcases hco_k.2.2.2 with ⟨_, _, hr⟩ | ⟨_, _, hr⟩
                    · rw [← heq, hrep_y] at hr
                      exact hy_nmem (hr ▸ List.getElem_mem hk)
                    · rw [← heq, hrep_y] at hr
                      exact hy_nmem (hr ▸ List.getElem_mem (Nat.lt_of_succ_lt hk))
                have hx_not_sub : P.getVert x ∉ chordO x y :: lift (z :: rest') := by
                  intro hmem
                  rcases List.mem_cons.mp hmem with heq | hmem2
                  · exact hco.1 (heq ▸ P.getVert_mem_support x)
                  · rcases hsub.2.2.2.2 _ hmem2 with ⟨w, hw, heq⟩ | ⟨hns, _, _, _, _⟩
                    · have hbw := hbound_rest w (List.mem_cons_of_mem _ hw)
                      have hxw := getVert_inj hP (by omega) (by omega) heq
                      exact hx_nmem (List.mem_cons_of_mem _ (hxw ▸ hw))
                    · exact hns (P.getVert_mem_support x)
                refine ⟨fun _ => ⟨rfl, ?_⟩, hchain_new,
                  List.nodup_cons.mpr ⟨hx_not_sub, List.nodup_cons.mpr ⟨ho_not_sub, hsub.2.2.1⟩⟩,
                  by simp; have := hsub.2.2.2.1; simp at this; omega, ?_⟩
                · cases hzr : lift (z :: rest') with
                  | nil => have := hsub_hl.1; rw [hzr] at this; simp at this
                  | cons u us =>
                    rw [hzr] at hsub_hl
                    simpa using hsub_hl.2
                · intro v hv
                  rcases List.mem_cons.mp hv with rfl | hv1
                  · exact Or.inl ⟨x, by simp, rfl⟩
                  · rcases List.mem_cons.mp hv1 with rfl | hv2
                    · exact Or.inr ⟨hco.1, 0, by simp, hxyc, rfl⟩
                    · rcases hsub.2.2.2.2 v hv2 with ⟨w, hw, rfl⟩ | ⟨hns, k, hk, hck, rfl⟩
                      · exact Or.inl ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw), rfl⟩
                      · exact Or.inr ⟨hns, k + 2, by simpa using hk, by simpa using hck, rfl⟩
              · have hlift_eq : lift (x :: y :: z :: rest') =
                    P.getVert x :: chordO x y :: lift (y :: z :: rest') := by
                  simp [lift, liftList, hxyc, hskip]
                rw [hlift_eq]
                have hsub := ih (y :: z :: rest').length (by simp [← hn]) (y :: z :: rest') rfl
                  hnd_rest hbound_rest hch_rest
                have hsub_hl := hsub.1 (by simp)
                have hchain_new : (P.getVert x :: chordO x y :: lift (y :: z :: rest')).IsChain G.Adj := by
                  cases hyr : lift (y :: z :: rest') with
                  | nil => have := hsub_hl.1; rw [hyr] at this; simp at this
                  | cons u us =>
                    have hu : u = P.getVert y := by
                      have := hsub_hl.1; rw [hyr] at this; simpa using this
                    subst hu
                    rw [List.isChain_cons_cons, List.isChain_cons_cons]
                    exact ⟨hco.2.1, hco.2.2.1, by rw [← hyr]; exact hsub.2.1⟩
                have ho_not_sub : chordO x y ∉ lift (y :: z :: rest') := by
                  intro hmem
                  rcases hsub.2.2.2.2 _ hmem with ⟨w, _, heq⟩ | ⟨_, k, hk, hck, heq⟩
                  · exact hco.1 (heq ▸ P.getVert_mem_support w)
                  · rcases hco.2.2.2 with ⟨hxI, hyS, hrepy⟩ | ⟨hyI, hxS, hrepx⟩
                    · cases k with
                      | zero =>
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hck heq
                        exact hskip ⟨hyS, hck, heq⟩
                      | succ m =>
                        have hy_nmem : y ∉ z :: rest' := (List.nodup_cons.mp hnd_rest).1
                        have hco_k := hchordO_spec _ _ hck
                        rcases hco_k.2.2.2 with ⟨_, _, hr⟩ | ⟨_, _, hr⟩
                        · rw [← heq, hrepy] at hr
                          have hmem_z : (y :: z :: rest')[m + 1 + 1]'hk ∈ z :: rest' :=
                            List.getElem_mem (by simpa using hk : m + 1 < (z :: rest').length)
                          exact hy_nmem (hr ▸ hmem_z)
                        · rw [← heq, hrepy] at hr
                          have hmem_z : (y :: z :: rest')[m + 1]'(Nat.lt_of_succ_lt hk) ∈ z :: rest' :=
                            List.getElem_mem (by simpa using Nat.lt_of_succ_lt hk : m < (z :: rest').length)
                          exact hy_nmem (hr ▸ hmem_z)
                    · have hco_k := hchordO_spec _ _ hck
                      rcases hco_k.2.2.2 with ⟨_, _, hr⟩ | ⟨_, _, hr⟩
                      · rw [← heq, hrepx] at hr
                        exact hx_nmem (hr ▸ List.getElem_mem hk)
                      · rw [← heq, hrepx] at hr
                        exact hx_nmem (hr ▸ List.getElem_mem (Nat.lt_of_succ_lt hk))
                have hx_not_sub : P.getVert x ∉ chordO x y :: lift (y :: z :: rest') := by
                  intro hmem
                  rcases List.mem_cons.mp hmem with heq | hmem2
                  · exact hco.1 (heq ▸ P.getVert_mem_support x)
                  · rcases hsub.2.2.2.2 _ hmem2 with ⟨w, hw, heq⟩ | ⟨hns, _, _, _, _⟩
                    · have hbw := hbound_rest w hw
                      have hxw := getVert_inj hP (by omega) (by omega) heq
                      exact hx_nmem (hxw ▸ hw)
                    · exact hns (P.getVert_mem_support x)
                refine ⟨fun _ => ⟨rfl, ?_⟩, hchain_new,
                  List.nodup_cons.mpr ⟨hx_not_sub, List.nodup_cons.mpr ⟨ho_not_sub, hsub.2.2.1⟩⟩,
                  by simp; have := hsub.2.2.2.1; simp at this; omega, ?_⟩
                · cases hyr : lift (y :: z :: rest') with
                  | nil => have := hsub_hl.1; rw [hyr] at this; simp at this
                  | cons u us =>
                    rw [hyr] at hsub_hl; simpa using hsub_hl.2
                · intro v hv
                  rcases List.mem_cons.mp hv with rfl | hv1
                  · exact Or.inl ⟨x, by simp, rfl⟩
                  · rcases List.mem_cons.mp hv1 with rfl | hv2
                    · exact Or.inr ⟨hco.1, 0, by simp, hxyc, rfl⟩
                    · rcases hsub.2.2.2.2 v hv2 with ⟨w, hw, rfl⟩ | ⟨hns, k, hk, hck, rfl⟩
                      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
                      · exact Or.inr ⟨hns, k + 1, by simpa using hk, hck, rfl⟩
          · have hlift_eq : lift (x :: y :: rest) = P.getVert x :: lift (y :: rest) := by
              cases rest <;> simp [lift, liftList, hxyc]
            rw [hlift_eq]
            have hP_adj : G.Adj (P.getVert x) (P.getVert y) := by
              rcases hxy.resolve_right hxyc with rfl | rfl
              · exact P.adj_getVert_succ (by omega)
              · exact (P.adj_getVert_succ (by omega)).symm
            have hsub := ih (y :: rest).length (by simp [← hn]) (y :: rest) rfl
              hnd_rest hbound_rest hch_rest
            have hsub_hl := hsub.1 (by simp)
            have hchain_new : (P.getVert x :: lift (y :: rest)).IsChain G.Adj := by
              cases hyr : lift (y :: rest) with
              | nil => have := hsub_hl.1; rw [hyr] at this; simp at this
              | cons u us =>
                have hu : u = P.getVert y := by
                  have := hsub_hl.1; rw [hyr] at this; simpa using this
                subst hu
                exact List.isChain_cons_cons.mpr ⟨hP_adj, by rw [← hyr]; exact hsub.2.1⟩
            have hx_not_sub : P.getVert x ∉ lift (y :: rest) := by
              intro hmem
              rcases hsub.2.2.2.2 _ hmem with ⟨w, hw, heq⟩ | ⟨hns, _, _, _, _⟩
              · have hbw := hbound_rest w hw
                have hxw := getVert_inj hP (by omega) (by omega) heq
                exact hx_nmem (hxw ▸ hw)
              · exact hns (P.getVert_mem_support x)
            refine ⟨fun _ => ⟨rfl, ?_⟩, hchain_new,
              List.nodup_cons.mpr ⟨hx_not_sub, hsub.2.2.1⟩,
              by simp; have := hsub.2.2.2.1; simp at this; omega, ?_⟩
            · cases hyr : lift (y :: rest) with
              | nil => have := hsub_hl.1; rw [hyr] at this; simp at this
              | cons u us => rw [hyr] at hsub_hl; simpa using hsub_hl.2
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | hv1
              · exact Or.inl ⟨x, by simp, rfl⟩
              · rcases hsub.2.2.2.2 v hv1 with ⟨w, hw, rfl⟩ | ⟨hns, k, hk, hck, rfl⟩
                · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
                · exact Or.inr ⟨hns, k + 1, by simpa using hk, by simpa using hck, rfl⟩
  have hlift_strict : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, a ≤ x ∧ x ≤ b) →
      l.IsChain (fun x y => (x + 1 = y ∨ y + 1 = x) ∨ isChord x y) →
      (∃ u ∈ S, (∃ (k : ℕ) (hk : k + 1 < l.length),
          ((l[k]'(Nat.lt_of_succ_lt hk) = u ∧ isChord (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk)) ∨
           (l[k + 1]'hk = u ∧ isChord (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk)))) ∧
        (∀ k1 k2 (hk1 : k1 + 1 < l.length) (hk2 : k2 + 1 < l.length),
          ((l[k1]'(Nat.lt_of_succ_lt hk1) = u ∧ isChord (l[k1]'(Nat.lt_of_succ_lt hk1)) (l[k1 + 1]'hk1)) ∨
           (l[k1 + 1]'hk1 = u ∧ isChord (l[k1]'(Nat.lt_of_succ_lt hk1)) (l[k1 + 1]'hk1))) →
          ((l[k2]'(Nat.lt_of_succ_lt hk2) = u ∧ isChord (l[k2]'(Nat.lt_of_succ_lt hk2)) (l[k2 + 1]'hk2)) ∨
           (l[k2 + 1]'hk2 = u ∧ isChord (l[k2]'(Nat.lt_of_succ_lt hk2)) (l[k2 + 1]'hk2))) →
          k1 = k2)) →
      l.length < (lift l).length := by
    suffices ∀ len (l : List ℕ), l.length = len → l.Nodup → (∀ x ∈ l, a ≤ x ∧ x ≤ b) →
      l.IsChain (fun x y => (x + 1 = y ∨ y + 1 = x) ∨ isChord x y) →
      (∃ u ∈ S, (∃ (k : ℕ) (hk : k + 1 < l.length),
          ((l[k]'(Nat.lt_of_succ_lt hk) = u ∧ isChord (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk)) ∨
           (l[k + 1]'hk = u ∧ isChord (l[k]'(Nat.lt_of_succ_lt hk)) (l[k + 1]'hk)))) ∧
        (∀ k1 k2 (hk1 : k1 + 1 < l.length) (hk2 : k2 + 1 < l.length),
          ((l[k1]'(Nat.lt_of_succ_lt hk1) = u ∧ isChord (l[k1]'(Nat.lt_of_succ_lt hk1)) (l[k1 + 1]'hk1)) ∨
           (l[k1 + 1]'hk1 = u ∧ isChord (l[k1]'(Nat.lt_of_succ_lt hk1)) (l[k1 + 1]'hk1))) →
          ((l[k2]'(Nat.lt_of_succ_lt hk2) = u ∧ isChord (l[k2]'(Nat.lt_of_succ_lt hk2)) (l[k2 + 1]'hk2)) ∨
           (l[k2 + 1]'hk2 = u ∧ isChord (l[k2]'(Nat.lt_of_succ_lt hk2)) (l[k2 + 1]'hk2))) →
          k1 = k2)) →
      l.length < (lift l).length from
      fun l => this l.length l rfl
    intro len
    induction len using Nat.strong_induction_on with
    | h len ih =>
      intro l hn hnd hbound hch ⟨u, huS, ⟨k0, hk0, hku⟩, huniq⟩
      cases l with
      | nil => simp at hk0
      | cons x xs =>
        cases xs with
        | nil => simp at hk0
        | cons y rest =>
          obtain ⟨_, hch_rest⟩ := List.isChain_cons_cons.mp hch
          obtain ⟨hx_nmem, hnd_rest⟩ := List.nodup_cons.mp hnd
          have hbound_rest : ∀ w ∈ y :: rest, a ≤ w ∧ w ≤ b :=
            fun w hw => hbound w (List.mem_cons_of_mem _ hw)
          by_cases hxyc : isChord x y
          · cases rest with
            | nil => simp [lift, liftList, hxyc]
            | cons z rest' =>
              by_cases hskip : y ∈ S ∧ isChord y z ∧ chordO x y = chordO y z
              · have hLift : lift (x :: y :: z :: rest') =
                    P.getVert x :: chordO x y :: lift (z :: rest') := by
                  simp [lift, liftList, hxyc, hskip]
                rw [hLift]
                have hco_xy := hchordO_spec x y hxyc
                have hco_yz := hchordO_spec y z hskip.2.1
                have hxI : x ∈ Inner := by
                  rcases hco_xy.2.2.2 with ⟨h, _, _⟩ | ⟨hyI, _, _⟩
                  · exact h
                  · exact absurd hskip.1 ((hmem_Inner y).mp hyI).2.2.1
                have hzI : z ∈ Inner := by
                  rcases hco_yz.2.2.2 with ⟨hyI, _, _⟩ | ⟨h, _, _⟩
                  · exact absurd hskip.1 ((hmem_Inner y).mp hyI).2.2.1
                  · exact h
                have hux : u ≠ x := fun h => ((hmem_Inner x).mp hxI).2.2.1 (h ▸ huS)
                have huz : u ≠ z := fun h => ((hmem_Inner z).mp hzI).2.2.1 (h ▸ huS)
                have huy : u ≠ y := by
                  intro heq; subst heq
                  have h01 : (0 : ℕ) = 1 := huniq 0 1 (by simp) (by simp)
                    (Or.inr ⟨rfl, hxyc⟩) (Or.inl ⟨rfl, hskip.2.1⟩)
                  omega
                have hk0_ge2 : 2 ≤ k0 := by
                  cases k0 with
                  | zero =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hku
                    rcases hku with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h.symm hux; exact absurd h.symm huy]
                  | succ m =>
                    cases m with
                    | zero =>
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hku
                      rcases hku with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h.symm huy; exact absurd h.symm huz]
                    | succ _ => omega
                obtain ⟨_, hch_z⟩ := List.isChain_cons_cons.mp hch_rest
                obtain ⟨_, hnd_z⟩ := List.nodup_cons.mp hnd_rest
                cases k0 with
                | zero => omega
                | succ m1 =>
                  cases m1 with
                  | zero => omega
                  | succ k' =>
                    have hsub := ih (z :: rest').length (by simp [← hn]) (z :: rest') rfl hnd_z
                      (fun w hw => hbound_rest w (List.mem_cons_of_mem _ hw)) hch_z
                      ⟨u, huS, ⟨k', by simpa using hk0, hku⟩, fun k1 k2 hk1 hk2 h1 h2 => by
                        have := huniq (k1 + 2) (k2 + 2) (by simpa using hk1) (by simpa using hk2) h1 h2
                        omega⟩
                    simp at hsub ⊢; omega
              · have hLift : lift (x :: y :: z :: rest') =
                    P.getVert x :: chordO x y :: lift (y :: z :: rest') := by
                  simp [lift, liftList, hxyc, hskip]
                rw [hLift]
                have hge := (hlift_spec (y :: z :: rest') hnd_rest hbound_rest hch_rest).2.2.2.1
                simp at hge ⊢; omega
          · have hLift : lift (x :: y :: rest) = P.getVert x :: lift (y :: rest) := by
              cases rest <;> simp [lift, liftList, hxyc]
            rw [hLift]
            have hk0_pos : 1 ≤ k0 := by
              cases k0 with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hku
                rcases hku with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h hxyc
              | succ _ => omega
            cases k0 with
            | zero => omega
            | succ k' =>
              have hsub := ih (y :: rest).length (by simp [← hn]) (y :: rest) rfl
                hnd_rest hbound_rest hch_rest
                ⟨u, huS, ⟨k', by simpa using hk0, hku⟩, fun k1 k2 hk1 hk2 h1 h2 => by
                  have := huniq (k1 + 1) (k2 + 1) (by simpa using hk1) (by simpa using hk2) h1 h2
                  omega⟩
              simp at hsub ⊢; omega
  have hq_bound : ∀ w ∈ q, a ≤ w ∧ w ≤ b := fun w hw => (hq_mem_iff w).mp hw
  have hq_lift_spec := hlift_spec q hq_nd hq_bound hq_ch
  have hq_ne : q ≠ [] := by intro h; rw [h] at hq_head; simp at hq_head
  have hq_lift_strict : q.length < (lift q).length := by
    obtain ⟨u, huS, ⟨j0, huj0, hc0⟩, hno2⟩ := hS1_exists
    refine hlift_strict q hq_nd hq_bound hq_ch ⟨u, huS, ?_, ?_⟩
    · rcases huj0 with ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨k, hk, Or.inl ⟨h1, by rw [h1, h2]; exact hc0⟩⟩
      · exact ⟨k, hk, Or.inr ⟨h2, by rw [h1, h2]; exact hchord_sym _ _ hc0⟩⟩
    · intro k1 k2 hk1 hk2 h1 h2
      by_contra hne
      have hget_nb : ∀ k (hk : k + 1 < q.length),
          ((q[k]'(Nat.lt_of_succ_lt hk) = u ∧ isChord (q[k]'(Nat.lt_of_succ_lt hk)) (q[k + 1]'hk)) ∨
           (q[k + 1]'hk = u ∧ isChord (q[k]'(Nat.lt_of_succ_lt hk)) (q[k + 1]'hk))) →
          ∃ j, adjInQ u j ∧ isChord u j ∧
            ((q[k]'(Nat.lt_of_succ_lt hk) = u ∧ q[k + 1]'hk = j) ∨
             (q[k + 1]'hk = u ∧ q[k]'(Nat.lt_of_succ_lt hk) = j)) := by
        rintro k hk (⟨heq, hc⟩ | ⟨heq, hc⟩)
        · exact ⟨q[k + 1]'hk, ⟨k, hk, Or.inl ⟨heq, rfl⟩⟩, heq ▸ hc, Or.inl ⟨heq, rfl⟩⟩
        · exact ⟨q[k]'(Nat.lt_of_succ_lt hk), ⟨k, hk, Or.inr ⟨rfl, heq⟩⟩, heq ▸ hchord_sym _ _ hc, Or.inr ⟨heq, rfl⟩⟩
      obtain ⟨j1, ha1, hc1, hp1⟩ := hget_nb k1 hk1 h1
      obtain ⟨j2, ha2, hc2, hp2⟩ := hget_nb k2 hk2 h2
      have hj_ne : j1 ≠ j2 := by
        intro heq; subst heq
        rcases hp1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hp2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact hne ((List.Nodup.getElem_inj_iff hq_nd).mp (a1.trans a2.symm))
        · have h12 := (List.Nodup.getElem_inj_iff hq_nd).mp (a1.trans a2.symm)
          have h21 := (List.Nodup.getElem_inj_iff hq_nd).mp (b1.trans b2.symm)
          omega
        · have h12 := (List.Nodup.getElem_inj_iff hq_nd).mp (a1.trans a2.symm)
          have h21 := (List.Nodup.getElem_inj_iff hq_nd).mp (b1.trans b2.symm)
          omega
        · have := (List.Nodup.getElem_inj_iff hq_nd).mp (a1.trans a2.symm); omega
      exact hno2 ⟨j1, j2, hj_ne, ha1, hc1, ha2, hc2⟩
  let prefP : List V := (List.range a).map P.getVert
  let sufP : List V := (List.range' (b + 1) (P.length - b)).map P.getVert
  let fullL : List V := prefP ++ lift q ++ sufP
  have hrange_chain : ∀ a0 n0, a0 + n0 ≤ P.length + 1 →
      ((List.range' a0 n0).map P.getVert).IsChain G.Adj := by
    intro a0 n0
    induction n0 generalizing a0 with
    | zero => intro _; simp
    | succ n0 ih0 =>
      intro hle
      cases n0 with
      | zero => simp
      | succ m0 =>
        rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, List.isChain_cons_cons]
        exact ⟨P.adj_getVert_succ (by omega), by simpa [List.range'_succ] using ih0 (a0 + 1) (by omega)⟩
  have hpref_ch : prefP.IsChain G.Adj := by
    rw [show prefP = (List.range' 0 a).map P.getVert by simp [prefP, List.range_eq_range']]
    exact hrange_chain 0 a (by omega)
  have hsuf_ch : sufP.IsChain G.Adj := hrange_chain (b + 1) (P.length - b) (by omega)
  have hqG_hl := hq_lift_spec.1 hq_ne
  have hqG_hd : (lift q).head? = some (P.getVert a) := by rw [hqG_hl.1, hq_head]; rfl
  have hqG_lt : (lift q).getLast? = some (P.getVert b) := by rw [hqG_hl.2, hq_last]; rfl
  have hfull_ch : fullL.IsChain G.Adj := by
    have h1 : (prefP ++ lift q).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hpref_ch, hq_lift_spec.2.1, ?_⟩
      intro u hu v hv
      rw [hqG_hd] at hv; simp at hv; subst hv
      cases ha0 : a with
      | zero => simp [prefP, ha0] at hu
      | succ a' =>
        have hlast_p : prefP.getLast? = some (P.getVert a') := by
          simp [prefP, ha0, List.range_succ]
        rw [hlast_p] at hu; simp at hu; subst hu
        have := P.adj_getVert_succ (i := a') (by omega)
        simpa [ha0] using this
    rw [show fullL = (prefP ++ lift q) ++ sufP from rfl, List.isChain_append]
    refine ⟨h1, hsuf_ch, ?_⟩
    intro u hu v hv
    have hqG_ne : lift q ≠ [] := by intro h; rw [h] at hqG_hd; simp at hqG_hd
    rw [List.getLast?_append_of_ne_nil _ hqG_ne, hqG_lt] at hu
    simp at hu; subst hu
    cases hb_eq : P.length - b with
    | zero => simp [sufP, hb_eq] at hv
    | succ m =>
      have hsuf_hd : sufP.head? = some (P.getVert (b + 1)) := by
        simp [sufP, hb_eq, List.range'_succ]
      rw [hsuf_hd] at hv; simp at hv; subst hv
      exact P.adj_getVert_succ (by omega)
  have hpref_nd : prefP.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro x hx y hy heq
    simp only [List.mem_range] at hx hy
    exact getVert_inj hP (by omega) (by omega) heq
  have hsuf_nd : sufP.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range']
    intro x hx y hy heq
    simp only [List.mem_range'] at hx hy
    exact getVert_inj hP (by omega) (by omega) heq
  have hqG_mem_range : ∀ v ∈ lift q, (∃ w, a ≤ w ∧ w ≤ b ∧ v = P.getVert w) ∨ v ∉ P.support := by
    intro v hv
    rcases hq_lift_spec.2.2.2.2 v hv with ⟨w, hw, rfl⟩ | ⟨hns, _, _, _, _⟩
    · have := (hq_mem_iff w).mp hw
      exact Or.inl ⟨w, this.1, this.2, rfl⟩
    · exact Or.inr hns
  have hfull_nd : fullL.Nodup := by
    rw [show fullL = (prefP ++ lift q) ++ sufP from rfl, List.nodup_append, List.nodup_append]
    refine ⟨⟨hpref_nd, hq_lift_spec.2.2.1, ?_⟩, hsuf_nd, ?_⟩
    · intro x hx y hy heq; subst heq
      simp only [prefP, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rcases hqG_mem_range _ hy with ⟨w, haw, hwb, heq2⟩ | hns
      · have := getVert_inj hP (by omega) (by omega) heq2; omega
      · exact hns (P.getVert_mem_support i)
    · intro x hx y hy heq; subst heq
      simp only [sufP, List.mem_map, List.mem_range'] at hy
      rcases hy with ⟨j, hj, rfl⟩
      rcases List.mem_append.mp hx with hx1 | hx2
      · simp only [prefP, List.mem_map, List.mem_range] at hx1
        rcases hx1 with ⟨i, hi, heq2⟩
        have := getVert_inj hP (by omega) (by omega) heq2; omega
      · rcases hqG_mem_range _ hx2 with ⟨w, haw, hwb, heq2⟩ | hns
        · have := getVert_inj hP (by omega) (by omega) heq2; omega
        · exact hns (P.getVert_mem_support j)
  have hfull_head : fullL.head? = some s := by
    rw [show fullL = prefP ++ (lift q ++ sufP) by simp [fullL, List.append_assoc]]
    cases ha0 : a with
    | zero =>
      simp only [prefP, ha0, List.range_zero, List.map_nil, List.nil_append]
      rw [List.head?_append, hqG_hd]; simp [ha0]
    | succ a' =>
      have hp_hd : prefP.head? = some s := by
        simp [prefP, ha0, List.range_eq_range', List.range'_succ]
      rw [List.head?_append, hp_hd]; rfl
  have hfull_last : fullL.getLast? = some t := by
    rw [show fullL = (prefP ++ lift q) ++ sufP from rfl]
    cases hb_eq : P.length - b with
    | zero =>
      have hbeq : b = P.length := by omega
      simp only [sufP, hb_eq, List.range'_zero, List.map_nil, List.append_nil]
      have hqG_ne : lift q ≠ [] := by intro h; rw [h] at hqG_hd; simp at hqG_hd
      rw [List.getLast?_append_of_ne_nil _ hqG_ne, hqG_lt, hbeq]; simp
    | succ m =>
      have hsuf_eq : sufP = (List.range' (b + 1) m).map P.getVert ++ [P.getVert P.length] := by
        simp only [sufP, hb_eq, List.range'_concat, List.map_append, List.map_singleton, one_mul]
        rw [show b + 1 + m = P.length by omega]
      have hsuf_ne : sufP ≠ [] := by rw [hsuf_eq]; simp
      rw [List.getLast?_append_of_ne_nil _ hsuf_ne, hsuf_eq,
          List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  obtain ⟨Q, hQp, hQlen⟩ := list_to_path G fullL hfull_nd hfull_ch hfull_head hfull_last
  refine ⟨Q, hQp, ?_⟩
  have hflen : fullL.length = a + (lift q).length + (P.length - b) := by
    simp [fullL, prefP, sufP]; omega
  omega

set_option maxHeartbeats 800000 in
/-- Main closed-set theorem: if `P` has a closed set `S`, then `G` has a strictly longer
`(s, t)`-path. -/
theorem longer_of_closed_set {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    (hS : ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  -- Handle consecutive-neighbor shortcut first
  by_cases hconsec : ∃ i o, i < P.length ∧ o ∉ P.support ∧
      G.Adj (P.getVert i) o ∧ G.Adj o (P.getVert (i + 1))
  · rcases hconsec with ⟨i, o, hi, ho, h1, h2⟩
    exact longer_of_consecutive G P hP i o hi ho h1 h2
  -- Pick a minimal closed index set S
  have hex_card : ∃ n, ∃ S : Finset ℕ, IsClosedIdx G P S ∧ S.card = n := by
    obtain ⟨I, hI⟩ := exists_closedIdx G P hP hS
    exact ⟨I.card, I, hI, rfl⟩
  let nMin := Nat.find hex_card
  obtain ⟨S, hS_cl, hS_card⟩ := Nat.find_spec hex_card
  have hS_min : ∀ S' : Finset ℕ, IsClosedIdx G P S' → S.card ≤ S'.card := by
    intro S' hS'
    rw [hS_card]
    exact Nat.find_min' hex_card ⟨S', hS', rfl⟩
  rcases hS_cl with ⟨hS_le, hS_ind, ⟨i0, j0, k0, hi0j, hj0k, hi0S, hk0S, hj0nS, _⟩, hS_inner⟩
  have hSne : S.Nonempty := ⟨i0, hi0S⟩
  let a : ℕ := S.min' hSne
  let b : ℕ := S.max' hSne
  have haS : a ∈ S := Finset.min'_mem S hSne
  have hbS : b ∈ S := Finset.max'_mem S hSne
  have hS_ge_a : ∀ x ∈ S, a ≤ x := fun x hx => Finset.min'_le S x hx
  have hS_le_b : ∀ x ∈ S, x ≤ b := fun x hx => Finset.le_max' S x hx
  have hab_lt : a + 2 ≤ b := by
    have h1 : a ≤ i0 := hS_ge_a i0 hi0S
    have h2 : k0 ≤ b := hS_le_b k0 hk0S
    omega
  have hbL : b ≤ P.length := hS_le b hbS
  -- Define Inner ends of S
  let Inner : Finset ℕ := (Finset.Ioo a b).filter (fun j => j ∉ S ∧ (j - 1 ∈ S ∨ j + 1 ∈ S))
  have hmem_Inner : ∀ j, j ∈ Inner ↔ a < j ∧ j < b ∧ j ∉ S ∧ (j - 1 ∈ S ∨ j + 1 ∈ S) := by
    intro j; simp [Inner, Finset.mem_Ioo, and_assoc]
  -- Define prevS and nextS for j ∈ Ioo a b
  have hprev_ne : ∀ j, a < j → (S.filter (· < j)).Nonempty :=
    fun j hj => ⟨a, Finset.mem_filter.mpr ⟨haS, hj⟩⟩
  have hnext_ne : ∀ j, j < b → (S.filter (j < ·)).Nonempty :=
    fun j hj => ⟨b, Finset.mem_filter.mpr ⟨hbS, hj⟩⟩
  let prevS : ℕ → ℕ := fun j =>
    if h : a < j then (S.filter (· < j)).max' (hprev_ne j h) else a
  let nextS : ℕ → ℕ := fun j =>
    if h : j < b then (S.filter (j < ·)).min' (hnext_ne j h) else b
  have hprev_mem : ∀ j, a < j → prevS j ∈ S ∧ prevS j < j := by
    intro j hj
    have h := Finset.max'_mem (S.filter (· < j)) (hprev_ne j hj)
    simpa [prevS, hj] using h
  have hprev_max : ∀ j x, a < j → x ∈ S → x < j → x ≤ prevS j := by
    intro j x hj hx hxj
    simpa [prevS, hj] using Finset.le_max' (S.filter (· < j)) x (Finset.mem_filter.mpr ⟨hx, hxj⟩)
  have hnext_mem : ∀ j, j < b → nextS j ∈ S ∧ j < nextS j := by
    intro j hj
    have h := Finset.min'_mem (S.filter (j < ·)) (hnext_ne j hj)
    simpa [nextS, hj] using h
  have hnext_min : ∀ j x, j < b → x ∈ S → j < x → nextS j ≤ x := by
    intro j x hj hx hjx
    simpa [nextS, hj] using Finset.min'_le (S.filter (j < ·)) x (Finset.mem_filter.mpr ⟨hx, hjx⟩)
  -- Consistent rep : V → ℕ, oOf : ℕ → V, uOf : ℕ → ℕ
  let hasHitS : V → Prop := fun o => ∃ u ∈ S, G.Adj o (P.getVert u)
  let rep : V → ℕ := fun o => if h : hasHitS o then Classical.choose h else a
  have hrep_spec : ∀ o, hasHitS o → rep o ∈ S ∧ G.Adj o (P.getVert (rep o)) := by
    intro o ho
    simp only [rep, dif_pos ho]
    exact Classical.choose_spec ho
  have hInner_ex : ∀ j ∈ Inner, ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ hasHitS o := by
    intro j hj
    obtain ⟨haj, hjb, hjnS, hadj⟩ := (hmem_Inner j).mp hj
    exact hS_inner a j b haj hjb haS hbS hjnS hadj
  let oOf : ℕ → V := fun j => if h : j ∈ Inner then Classical.choose (hInner_ex j h) else s
  let uOf : ℕ → ℕ := fun j => rep (oOf j)
  have hoOf_spec : ∀ j ∈ Inner, oOf j ∉ P.support ∧ G.Adj (P.getVert j) (oOf j) ∧
      uOf j ∈ S ∧ G.Adj (oOf j) (P.getVert (uOf j)) := by
    intro j hj
    have h1 := Classical.choose_spec (hInner_ex j hj)
    have h2 := hrep_spec (oOf j) (by simpa [oOf, hj] using h1.2.2)
    exact ⟨by simpa [oOf, hj] using h1.1, by simpa [oOf, hj] using h1.2.1, h2.1, h2.2⟩
  have huOf_ne_consec : ∀ j ∈ Inner, uOf j ≠ j ∧ uOf j ≠ j - 1 ∧ uOf j ≠ j + 1 := by
    intro j hj
    obtain ⟨haj, hjb, hjnS, _⟩ := (hmem_Inner j).mp hj
    obtain ⟨ho, hjo, huS, hou⟩ := hoOf_spec j hj
    refine ⟨fun h => hjnS (h ▸ huS), fun h => ?_, fun h => ?_⟩
    · apply hconsec
      refine ⟨j - 1, oOf j, by omega, ho, ?_, ?_⟩
      · rw [← h]; exact hou.symm
      · have : j - 1 + 1 = j := by omega
        rw [this]; exact hjo.symm
    · apply hconsec
      refine ⟨j, oOf j, by omega, ho, hjo, ?_⟩
      rw [← h]; exact hou
  -- Build bipartite graph H on α := Fin (P.length + 1) ⊕ Fin (P.length + 1)
  let mkL : ℕ → Fin (P.length + 1) ⊕ Fin (P.length + 1) := fun i =>
    Sum.inl ⟨min i P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let mkR : ℕ → Fin (P.length + 1) ⊕ Fin (P.length + 1) := fun i =>
    Sum.inr ⟨min i P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hmkL_inj : ∀ x y, x ≤ P.length → y ≤ P.length → mkL x = mkL y → x = y := by
    intro x y hx hy heq
    have h1 : min x P.length = min y P.length := by
      simpa [mkL] using heq
    rwa [Nat.min_eq_left hx, Nat.min_eq_left hy] at h1
  have hmkR_inj : ∀ x y, x ≤ P.length → y ≤ P.length → mkR x = mkR y → x = y := by
    intro x y hx hy heq
    have h1 : min x P.length = min y P.length := by
      simpa [mkR] using heq
    rwa [Nat.min_eq_left hx, Nat.min_eq_left hy] at h1
  let A_H : Finset (Fin (P.length + 1) ⊕ Fin (P.length + 1)) := Inner.image mkL
  let D_idx : Finset ℕ := Inner.filter (fun j => j + 1 ∉ S)
  let B_H : Finset (Fin (P.length + 1) ⊕ Fin (P.length + 1)) := (S.image mkL) ∪ (D_idx.image mkR)
  have hAB_disj : Disjoint A_H B_H := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨j, hjI, rfl⟩
    rcases Finset.mem_union.mp hxB with hxS | hxD
    · rcases Finset.mem_image.mp hxS with ⟨u, huS, heq⟩
      have hjL : j ≤ P.length := by have := (hmem_Inner j).mp hjI; omega
      have huL : u ≤ P.length := hS_le u huS
      have hju := hmkL_inj u j huL hjL heq
      subst hju
      exact ((hmem_Inner u).mp hjI).2.2.1 huS
    · rcases Finset.mem_image.mp hxD with ⟨d, _, heq⟩
      simp [mkL, mkR] at heq
  -- For j ∈ Inner, define its 3 neighbors in B_H: Lnb, Rnb, Cnb
  let Lnb : ℕ → Fin (P.length + 1) ⊕ Fin (P.length + 1) :=
    fun j => if j - 1 ∈ S then mkL (j - 1) else mkR (prevS j + 1)
  let Rnb : ℕ → Fin (P.length + 1) ⊕ Fin (P.length + 1) :=
    fun j => if j + 1 ∈ S then mkL (j + 1) else mkR j
  let Cnb : ℕ → Fin (P.length + 1) ⊕ Fin (P.length + 1) :=
    fun j => mkL (uOf j)
  have hLnb_mem : ∀ j ∈ Inner, Lnb j ∈ B_H := by
    intro j hj
    obtain ⟨haj, hjb, hjnS, hadj⟩ := (hmem_Inner j).mp hj
    by_cases h1 : j - 1 ∈ S
    · simp only [Lnb, if_pos h1]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem mkL h1)
    · simp only [Lnb, if_neg h1]
      apply Finset.mem_union_right
      apply Finset.mem_image_of_mem mkR
      have hp := hprev_mem j haj
      have hp1_lt : prevS j + 1 < j := by
        by_contra hge
        have : prevS j = j - 1 := by omega
        exact h1 (this ▸ hp.1)
      have hp1_nS : prevS j + 1 ∉ S := hS_ind (prevS j) hp.1
      have hp2_nS : prevS j + 1 + 1 ∉ S := by
        intro hmem
        have hlt : prevS j + 1 + 1 < j := by
          by_contra hge
          have : prevS j + 2 = j := by omega
          exact hjnS (this ▸ hmem)
        have := hprev_max j (prevS j + 1 + 1) haj hmem hlt
        omega
      refine Finset.mem_filter.mpr ⟨(hmem_Inner _).mpr ⟨?_, ?_, hp1_nS, Or.inl ?_⟩, hp2_nS⟩
      · have := hS_ge_a (prevS j) hp.1; omega
      · omega
      · simpa using hp.1
  have hRnb_mem : ∀ j ∈ Inner, Rnb j ∈ B_H := by
    intro j hj
    by_cases h1 : j + 1 ∈ S
    · simp only [Rnb, if_pos h1]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem mkL h1)
    · simp only [Rnb, if_neg h1]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem mkR (Finset.mem_filter.mpr ⟨hj, h1⟩))
  have hCnb_mem : ∀ j ∈ Inner, Cnb j ∈ B_H := by
    intro j hj
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem mkL (hoOf_spec j hj).2.2.1)
  have hnb_distinct : ∀ j ∈ Inner, Lnb j ≠ Rnb j ∧ Lnb j ≠ Cnb j ∧ Rnb j ≠ Cnb j := by
    intro j hj
    obtain ⟨haj, hjb, hjnS, hadj⟩ := (hmem_Inner j).mp hj
    have huL : uOf j ≤ P.length := hS_le _ (hoOf_spec j hj).2.2.1
    obtain ⟨hune0, hune1, hune2⟩ := huOf_ne_consec j hj
    refine ⟨?_, ?_, ?_⟩
    · by_cases h1 : j - 1 ∈ S <;> by_cases h2 : j + 1 ∈ S
      · simp only [Lnb, Rnb, if_pos h1, if_pos h2]
        intro heq
        have := hmkL_inj (j - 1) (j + 1) (by omega) (by omega) heq; omega
      · simp [Lnb, Rnb, h1, h2, mkL, mkR]
      · simp [Lnb, Rnb, h1, h2, mkL, mkR]
      · exact absurd hadj (by tauto)
    · by_cases h1 : j - 1 ∈ S
      · simp only [Lnb, Cnb, if_pos h1]
        intro heq
        exact hune1 (hmkL_inj (j - 1) (uOf j) (by omega) huL heq).symm
      · simp [Lnb, Cnb, h1, mkL, mkR]
    · by_cases h2 : j + 1 ∈ S
      · simp only [Rnb, Cnb, if_pos h2]
        intro heq
        exact hune2 (hmkL_inj (j + 1) (uOf j) (by omega) huL heq).symm
      · simp [Rnb, Cnb, h2, mkL, mkR]
  -- Define AdjH symmetrically
  let EdgeAB : (Fin (P.length + 1) ⊕ Fin (P.length + 1)) →
      (Fin (P.length + 1) ⊕ Fin (P.length + 1)) → Prop :=
    fun x y => ∃ j ∈ Inner, x = mkL j ∧ (y = Lnb j ∨ y = Rnb j ∨ y = Cnb j)
  let AdjH : (Fin (P.length + 1) ⊕ Fin (P.length + 1)) →
      (Fin (P.length + 1) ⊕ Fin (P.length + 1)) → Prop :=
    fun x y => EdgeAB x y ∨ EdgeAB y x
  have hAdjH_sym : ∀ x y, AdjH x y → AdjH y x := fun _ _ h => h.symm
  have hEdgeAB_bip : ∀ x y, EdgeAB x y → x ∈ A_H ∧ y ∈ B_H := by
    rintro x y ⟨j, hj, rfl, hy⟩
    refine ⟨Finset.mem_image_of_mem mkL hj, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact hLnb_mem j hj
    · exact hRnb_mem j hj
    · exact hCnb_mem j hj
  have hAdjH_bip : ∀ x y, AdjH x y → (x ∈ A_H ∧ y ∈ B_H) ∨ (x ∈ B_H ∧ y ∈ A_H) := by
    rintro x y (h | h)
    · exact Or.inl (hEdgeAB_bip x y h)
    · exact Or.inr ⟨(hEdgeAB_bip y x h).2, (hEdgeAB_bip y x h).1⟩
  have hAdjH_deg3 : ∀ x ∈ A_H, (B_H.filter (AdjH x)).card = 3 := by
    intro x hxA
    rcases Finset.mem_image.mp hxA with ⟨j, hj, rfl⟩
    have hjL : j ≤ P.length := by have := (hmem_Inner j).mp hj; omega
    have hfilt : B_H.filter (AdjH (mkL j)) = {Lnb j, Rnb j, Cnb j} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyB, hxy | hyx⟩
        · rcases hxy with ⟨j', hj', heq, hy⟩
          have hj'L : j' ≤ P.length := by have := (hmem_Inner j').mp hj'; omega
          have := hmkL_inj j j' hjL hj'L heq
          subst this; exact hy
        · exact absurd (hEdgeAB_bip y (mkL j) hyx).1 (Finset.disjoint_right.mp hAB_disj hyB)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hLnb_mem j hj, Or.inl ⟨j, hj, rfl, Or.inl rfl⟩⟩
        · exact ⟨hRnb_mem j hj, Or.inl ⟨j, hj, rfl, Or.inr (Or.inl rfl)⟩⟩
        · exact ⟨hCnb_mem j hj, Or.inl ⟨j, hj, rfl, Or.inr (Or.inr rfl)⟩⟩
    rw [hfilt]
    obtain ⟨h1, h2, h3⟩ := hnb_distinct j hj
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
  -- Build initial Hamiltonian path pH in H from mkL a to mkL b
  let emit : ℕ → List (Fin (P.length + 1) ⊕ Fin (P.length + 1)) := fun i =>
    if i ∈ S then [mkL i]
    else if i ∈ Inner then (if i + 1 ∈ S then [mkL i] else [mkL i, mkR i])
    else []
  let pH : List (Fin (P.length + 1) ⊕ Fin (P.length + 1)) :=
    (List.range' a (b - a + 1)).flatMap emit
  -- Key properties of pH
  have hpH_toFinset : pH.toFinset = A_H ∪ B_H := by
    ext x
    simp only [pH, List.mem_toFinset, List.mem_flatMap, List.mem_range'_1, Finset.mem_union]
    constructor
    · rintro ⟨i, hi, hx⟩
      by_cases hiS : i ∈ S
      · simp only [emit, if_pos hiS, List.mem_singleton] at hx
        rw [hx]
        exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem mkL hiS))
      · by_cases hiI : i ∈ Inner
        · by_cases hi1 : i + 1 ∈ S
          · simp only [emit, if_neg hiS, if_pos hiI, if_pos hi1, List.mem_singleton] at hx
            rw [hx]; exact Or.inl (Finset.mem_image_of_mem mkL hiI)
          · dsimp only [emit] at hx
            rw [if_neg hiS, if_pos hiI, if_neg hi1] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact Or.inl (Finset.mem_image_of_mem mkL hiI)
            · exact Or.inr (Finset.mem_union_right _
                (Finset.mem_image_of_mem mkR (Finset.mem_filter.mpr ⟨hiI, hi1⟩)))
        · simp [emit, hiS, hiI] at hx
    · intro hx
      rcases hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨j, hjI, rfl⟩
        obtain ⟨haj, hjb, hjnS, _⟩ := (hmem_Inner j).mp hjI
        refine ⟨j, by omega, ?_⟩
        by_cases hj1 : j + 1 ∈ S <;> simp [emit, hjnS, hjI, hj1]
      · rcases Finset.mem_union.mp hxB with hxS | hxD
        · rcases Finset.mem_image.mp hxS with ⟨u, huS, rfl⟩
          have hua := hS_ge_a u huS
          have hub := hS_le_b u huS
          exact ⟨u, by omega, by simp [emit, huS]⟩
        · rcases Finset.mem_image.mp hxD with ⟨j, hjD, rfl⟩
          obtain ⟨hjI, hj1⟩ := Finset.mem_filter.mp hjD
          obtain ⟨haj, hjb, hjnS, _⟩ := (hmem_Inner j).mp hjI
          exact ⟨j, by omega, by simp [emit, hjnS, hjI, hj1]⟩
  have hpH_nd : pH.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      by_cases hiS : i ∈ S
      · simp [emit, hiS]
      · by_cases hiI : i ∈ Inner
        · by_cases hi1 : i + 1 ∈ S
          · simp [emit, hiS, hiI, hi1]
          · simp [emit, hiS, hiI, hi1, mkL, mkR]
        · simp [emit, hiS, hiI]
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range'
      intro i j hi hj hne
      simp only [List.mem_range'] at hi hj
      intro x hxi hxj
      have hiL : i ≤ P.length := by omega
      have hjL : j ≤ P.length := by omega
      have hsub : ∀ k, k ≤ P.length → ∀ y ∈ emit k, y = mkL k ∨ y = mkR k := by
        intro k _ y hy
        by_cases hkS : k ∈ S
        · simp only [emit, if_pos hkS, List.mem_singleton] at hy; exact Or.inl hy
        · by_cases hkI : k ∈ Inner
          · by_cases hk1 : k + 1 ∈ S
            · simp only [emit, if_neg hkS, if_pos hkI, if_pos hk1, List.mem_singleton] at hy
              exact Or.inl hy
            · simp only [emit, if_neg hkS, if_pos hkI, if_neg hk1, List.mem_cons,
                List.not_mem_nil, or_false] at hy
              exact hy
          · simp [emit, hkS, hkI] at hy
      rcases hsub i hiL x hxi with rfl | rfl <;> rcases hsub j hjL _ hxj with h | h
      · exact hne (hmkL_inj i j hiL hjL h)
      · simp [mkL, mkR] at h
      · simp [mkL, mkR] at h
      · exact hne (hmkR_inj i j hiL hjL h)
  -- Track chain and endpoints of prefixes of pH!
  have hpH_prefix : ∀ n, n ≤ b - a →
      let pref := (List.range' a (n + 1)).flatMap emit
      pref.IsChain AdjH ∧ pref.head? = some (mkL a) ∧
      (a + n ∈ S → pref.getLast? = some (mkL (a + n))) ∧
      (a + n ∉ S → a + n ∈ Inner → a + n + 1 ∈ S → pref.getLast? = some (mkL (a + n))) ∧
      (a + n ∉ S → (a + n ∉ Inner ∨ a + n + 1 ∉ S) →
        pref.getLast? = some (mkR (prevS (a + n) + 1))) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.add_zero, List.range'_succ, List.range'_zero, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, emit, if_pos haS]
      exact ⟨by simp, rfl, fun _ => rfl, fun h => absurd haS h, fun h => absurd haS h⟩
    | succ m ih =>
      intro hle
      obtain ⟨hch, hhd, hS_last, hI_last, hR_last⟩ := ih (by omega)
      have hconcat : (List.range' a (m + 1 + 1)).flatMap emit =
          (List.range' a (m + 1)).flatMap emit ++ emit (a + m + 1) := by
        rw [List.range'_concat, List.flatMap_append, List.flatMap_singleton]
        congr 2; omega
      rw [hconcat]
      let k := a + m
      have hkm : a + (m + 1) = k + 1 := by omega
      simp only [hkm]
      have hpref_ne : (List.range' a (m + 1)).flatMap emit ≠ [] := by
        intro hemp; rw [hemp] at hhd; simp at hhd
      have hhd' : ((List.range' a (m + 1)).flatMap emit ++ emit (k + 1)).head? = some (mkL a) := by
        rw [List.head?_append, hhd]; rfl
      -- Case analysis on k + 1
      by_cases hk1S : k + 1 ∈ S
      · -- k + 1 ∈ S => k ∉ S (by independence) and k ∈ Inner (unless k = a? No, a ∈ S so k > a)
        have hknS : k ∉ S := fun h => hS_ind k h hk1S
        have hak : a < k := by
          by_contra hle2
          have : k = a := by omega
          exact hknS (this ▸ haS)
        have hkb : k < b := by omega
        have hkI : k ∈ Inner := (hmem_Inner k).mpr ⟨hak, hkb, hknS, Or.inr hk1S⟩
        have hprev_last : ((List.range' a (m + 1)).flatMap emit).getLast? = some (mkL k) :=
          hI_last hknS hkI hk1S
        have hemit : emit (k + 1) = [mkL (k + 1)] := by simp [emit, hk1S]
        rw [hemit]
        have hch' : ((List.range' a (m + 1)).flatMap emit ++ [mkL (k + 1)]).IsChain AdjH := by
          rw [List.isChain_append]
          refine ⟨hch, by simp, ?_⟩
          intro u hu v hv
          rw [hprev_last] at hu; simp at hu hv; subst hu; subst hv
          exact Or.inl ⟨k, hkI, rfl, Or.inr (Or.inl (by simp [Rnb, hk1S]))⟩
        refine ⟨hch', hemit ▸ hhd', fun _ => by simp, fun h => absurd hk1S h, fun h => absurd hk1S h⟩
      · by_cases hk1I : k + 1 ∈ Inner
        · by_cases hk2S : k + 1 + 1 ∈ S
          · have hemit : emit (k + 1) = [mkL (k + 1)] := by simp [emit, hk1S, hk1I, hk2S]
            rw [hemit]
            have hch' : ((List.range' a (m + 1)).flatMap emit ++ [mkL (k + 1)]).IsChain AdjH := by
              rw [List.isChain_append]
              refine ⟨hch, by simp, ?_⟩
              intro u hu v hv; simp at hv; subst hv
              by_cases hkS : k ∈ S
              · rw [hS_last hkS] at hu; simp at hu; subst hu
                exact Or.inr ⟨k + 1, hk1I, rfl, Or.inl (by simp [Lnb, hkS]; rfl)⟩
              · have hnot : k ∉ Inner ∨ k + 1 ∉ S := Or.inr hk1S
                rw [hR_last hkS hnot] at hu; simp at hu; subst hu
                have hprev_eq : prevS k = prevS (k + 1) := by
                  have hak : a < k := by
                    by_contra h
                    have : k = a := by omega
                    exact hkS (this ▸ haS)
                  have hp1 := hprev_mem k hak
                  have hp2 := hprev_mem (k + 1) (by omega)
                  apply le_antisymm
                  · exact hprev_max (k + 1) (prevS k) (by omega) hp1.1 (by omega)
                  · apply hprev_max k (prevS (k + 1)) hak hp2.1
                    by_contra hge
                    have : prevS (k + 1) = k := by omega
                    exact hkS (this ▸ hp2.1)
                rw [hprev_eq]
                exact Or.inr ⟨k + 1, hk1I, rfl, Or.inl (by simp [Lnb, hkS])⟩
            refine ⟨hch', hemit ▸ hhd', fun h => absurd h hk1S, fun _ _ _ => by simp,
              fun _ h => absurd hk1I (h.resolve_right (fun h2 => h2 hk2S))⟩
          · -- k + 1 ∈ Inner, k + 2 ∉ S => k ∈ S!
            have hkS : k ∈ S := by
              have := ((hmem_Inner (k + 1)).mp hk1I).2.2.2
              simpa [hk2S] using this
            have hemit : emit (k + 1) = [mkL (k + 1), mkR (k + 1)] := by
              simp [emit, hk1S, hk1I, hk2S]
            rw [hemit]
            have hch' : ((List.range' a (m + 1)).flatMap emit ++ [mkL (k + 1), mkR (k + 1)]).IsChain AdjH := by
              rw [List.isChain_append]
              refine ⟨hch, ?_, ?_⟩
              · rw [List.isChain_cons_cons]
                exact ⟨Or.inl ⟨k + 1, hk1I, rfl, Or.inr (Or.inl (by simp [Rnb, hk2S]))⟩, by simp⟩
              · intro u hu v hv
                rw [hS_last hkS] at hu; simp at hu hv; subst hu; subst hv
                exact Or.inr ⟨k + 1, hk1I, rfl, Or.inl (by simp [Lnb, hkS]; rfl)⟩
            have hprev_k1 : prevS (k + 1) = k := by
              have hp := hprev_mem (k + 1) (by omega)
              have hle2 := hprev_max (k + 1) k (by omega) hkS (by omega)
              omega
            refine ⟨hch', hemit ▸ hhd', fun h => absurd h hk1S, fun _ _ h => absurd h hk2S, ?_⟩
            intro _ _
            rw [hprev_k1]
            simp
        · -- k + 1 ∉ S and k + 1 ∉ Inner => emit (k + 1) = []
          have hemit : emit (k + 1) = [] := by simp [emit, hk1S, hk1I]
          rw [hemit, List.append_nil]
          have hknS : k ∉ S := by
            intro hkS
            apply hk1I
            refine (hmem_Inner (k + 1)).mpr ⟨by omega, ?_, hk1S, Or.inl (by simpa using hkS)⟩
            by_contra hge
            have : k + 1 = b := by omega
            exact hk1S (this ▸ hbS)
          have hprev_eq : prevS k = prevS (k + 1) := by
            have hak : a < k := by
              by_contra h
              have : k = a := by omega
              exact hknS (this ▸ haS)
            have hp1 := hprev_mem k hak
            have hp2 := hprev_mem (k + 1) (by omega)
            apply le_antisymm
            · exact hprev_max (k + 1) (prevS k) (by omega) hp1.1 (by omega)
            · apply hprev_max k (prevS (k + 1)) hak hp2.1
              by_contra hge
              have : prevS (k + 1) = k := by omega
              exact hknS (this ▸ hp2.1)
          refine ⟨hch, hhd, fun h => absurd h hk1S, fun _ h => absurd h hk1I, ?_⟩
          intro _ _
          rw [← hprev_eq]
          exact hR_last hknS (Or.inr hk1S)
  have hpH_spec := hpH_prefix (b - a) le_rfl
  have hpH_ch : pH.IsChain AdjH := hpH_spec.1
  have hpH_head : pH.head? = some (mkL a) := hpH_spec.2.1
  have hpH_last : pH.getLast? = some (mkL b) := by
    have : a + (b - a) = b := by omega
    simpa [this] using hpH_spec.2.2.1 (this.symm ▸ hbS)
  -- Strip last element (mkL b) from pH and reverse to get l0!
  have hpH_split : ∃ e0 r0, pH.reverse = mkL b :: e0 :: r0 := by
    have h1 : pH.reverse.head? = some (mkL b) := by rw [List.head?_reverse, hpH_last]
    cases hr : pH.reverse with
    | nil => rw [hr] at h1; simp at h1
    | cons x xs =>
      rw [hr] at h1; simp at h1; subst h1
      cases xs with
      | nil =>
        have h2 : pH = [mkL b] := by simpa using congrArg List.reverse hr
        rw [h2] at hpH_head; simp at hpH_head
        have := hmkL_inj a b (by omega) hbL hpH_head.symm; omega
      | cons e0 r0 => exact ⟨e0, r0, rfl⟩
  obtain ⟨e0, r0, hpH_rev⟩ := hpH_split
  let l0 := e0 :: r0
  have hpH_rev_ch : pH.reverse.IsChain AdjH := isChain_reverse hAdjH_sym hpH_ch
  rw [hpH_rev] at hpH_rev_ch
  obtain ⟨he0b_sym, hl0_ch⟩ := List.isChain_cons_cons.mp hpH_rev_ch
  have he0b : AdjH e0 (mkL b) := hAdjH_sym _ _ he0b_sym
  have hl0_nd_full : (mkL b :: l0).Nodup := by
    rw [← hpH_rev]; exact List.nodup_reverse.mpr hpH_nd
  obtain ⟨hb_not_l0, hl0_nd⟩ := List.nodup_cons.mp hl0_nd_full
  have hl0_last : l0.getLast? = some (mkL a) := by
    have h1 : pH.reverse.getLast? = some (mkL a) := by rw [List.getLast?_reverse, hpH_head]
    rw [hpH_rev] at h1; simpa [l0] using h1
  have hl0_set : l0.toFinset = A_H ∪ B_H.erase (mkL b) := by
    have h1 : (mkL b :: l0).toFinset = A_H ∪ B_H := by
      rw [← hpH_rev, List.toFinset_reverse, hpH_toFinset]
    ext x
    constructor
    · intro hx
      have hx_in : x ∈ A_H ∪ B_H := by rw [← h1]; simp [hx]
      have hxb : x ≠ mkL b := fun heq => hb_not_l0 (heq ▸ List.mem_toFinset.mp hx)
      rcases Finset.mem_union.mp hx_in with hA | hB
      · exact Finset.mem_union_left _ hA
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxb, hB⟩)
    · intro hx
      have hx_in : x ∈ A_H ∪ B_H := by
        rcases Finset.mem_union.mp hx with hA | hB
        · exact Finset.mem_union_left _ hA
        · exact Finset.mem_union_right _ (Finset.mem_erase.mp hB).2
      have hxb : x ≠ mkL b := by
        rcases Finset.mem_union.mp hx with hA | hB
        · intro heq; subst heq
          exact Finset.disjoint_right.mp hAB_disj
            (Finset.mem_union_left _ (Finset.mem_image_of_mem mkL hbS)) hA
        · exact (Finset.mem_erase.mp hB).1
      rw [← h1, List.toFinset_cons, Finset.mem_insert] at hx_in
      exact hx_in.resolve_left hxb
  -- Apply Thomassen's bipartite lollipop!
  have haB : mkL a ∈ B_H := Finset.mem_union_left _ (Finset.mem_image_of_mem mkL haS)
  have hbB : mkL b ∈ B_H := Finset.mem_union_left _ (Finset.mem_image_of_mem mkL hbS)
  have hab_ne : mkL a ≠ mkL b := fun h => by
    have := hmkL_inj a b (by omega) hbL h; omega
  obtain ⟨l1, hl1_ne, hl1_nd, hl1_ch, hl1_last, hl1_set, e1, hl1_head, he1b⟩ :=
    bipartite_lollipop A_H B_H hAB_disj AdjH hAdjH_sym hAdjH_bip hAdjH_deg3
      (mkL a) (mkL b) haB hbB hab_ne l0 hl0_nd hl0_ch hl0_last hl0_set e0 rfl he0b
  -- Build qH = (mkL b :: l1).reverse
  let qH := (mkL b :: l1).reverse
  have hqH_ne : qH ≠ pH := by
    intro heq
    have hrev := congrArg List.reverse heq
    simp only [qH, List.reverse_reverse, hpH_rev] at hrev
    exact hl1_ne (List.cons.inj hrev).2
  have hb_not_l1 : mkL b ∉ l1 := by
    intro hmem
    have h1 : mkL b ∈ A_H ∪ B_H.erase (mkL b) := by rw [← hl1_set, List.mem_toFinset]; exact hmem
    rcases Finset.mem_union.mp h1 with hA | hB
    · exact Finset.disjoint_right.mp hAB_disj hbB hA
    · exact (Finset.mem_erase.mp hB).1 rfl
  have hqH_nd : qH.Nodup := List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨hb_not_l1, hl1_nd⟩)
  have hqH_ch : qH.IsChain AdjH := by
    apply isChain_reverse hAdjH_sym
    cases hl1 : l1 with
    | nil => rw [hl1] at hl1_head; simp at hl1_head
    | cons y ys =>
      rw [hl1] at hl1_head hl1_ch
      simp at hl1_head; subst hl1_head
      exact List.isChain_cons_cons.mpr ⟨hAdjH_sym _ _ he1b, hl1_ch⟩
  have hqH_head : qH.head? = some (mkL a) := by
    rw [show qH = (mkL b :: l1).reverse from rfl, List.head?_reverse]
    cases hl1 : l1 with
    | nil => rw [hl1] at hl1_last; simp at hl1_last
    | cons y ys => rw [hl1] at hl1_last; simpa using hl1_last
  have hqH_last : qH.getLast? = some (mkL b) := by simp [qH]
  have hqH_set : qH.toFinset = A_H ∪ B_H := by
    simp only [qH, List.toFinset_reverse, List.toFinset_cons, hl1_set]
    ext x
    by_cases hxb : x = mkL b
    · subst hxb; simp [hbB]
    · simp [hxb]
  -- Extract raw ℕ ⊕ ℕ version and expand dummies into q : List ℕ!
  let toRaw : Fin (P.length + 1) ⊕ Fin (P.length + 1) → ℕ ⊕ ℕ := Sum.map Fin.val Fin.val
  have htoRaw_inj : Function.Injective toRaw := by
    rintro (x | x) (y | y) h <;> simp [toRaw] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr (Fin.ext h)
  -- Check that every dummy mkR d in qH is flanked by mkL d and mkL (nextS d - 1)!
  have hR_neighbors : ∀ d ∈ D_idx, ∀ y, AdjH (mkR d) y →
      y = mkL d ∨ y = mkL (nextS d - 1) := by
    intro d hd y hadj
    obtain ⟨hdI, hd1⟩ := Finset.mem_filter.mp hd
    obtain ⟨had, hdb, hdnS, hd_adj⟩ := (hmem_Inner d).mp hdI
    have hdL : d ≤ P.length := by omega
    have hR_B : mkR d ∈ B_H := Finset.mem_union_right _ (Finset.mem_image_of_mem mkR hd)
    rcases hadj with h1 | h2
    · exact absurd (hEdgeAB_bip _ _ h1).1 (Finset.disjoint_right.mp hAB_disj hR_B)
    · rcases h2 with ⟨j, hjI, rfl, hL | hR | hC⟩
      · by_cases hj1 : j - 1 ∈ S
        · simp [Lnb, hj1, mkL, mkR] at hL
        · simp only [Lnb, if_neg hj1] at hL
          obtain ⟨haj, hjb, hjnS, hj_adj⟩ := (hmem_Inner j).mp hjI
          have hj1S : j + 1 ∈ S := hj_adj.resolve_left hj1
          have hp := hprev_mem j haj
          have hp_eq : prevS j + 1 = d := (hmkR_inj d (prevS j + 1) hdL (by omega) hL).symm
          have hnd_eq : nextS d = j + 1 := by
            have hn := hnext_mem d hdb
            apply le_antisymm
            · exact hnext_min d (j + 1) hdb hj1S (by omega)
            · by_contra hlt
              have h1 : nextS d < j := by
                by_contra hge
                have : nextS d = j := by omega
                exact hjnS (this ▸ hn.1)
              have := hprev_max j (nextS d) haj hn.1 h1
              omega
          right; congr 1; omega
      · by_cases hj1 : j + 1 ∈ S
        · simp [Rnb, hj1, mkL, mkR] at hR
        · simp only [Rnb, if_neg hj1] at hR
          have hjL : j ≤ P.length := by have := (hmem_Inner j).mp hjI; omega
          have := hmkR_inj d j hdL hjL hR
          left; subst this; rfl
      · simp [Cnb, mkL, mkR] at hC
  -- Expand dummies using top-level expandList_spec
  let expand : List (Fin (P.length + 1) ⊕ Fin (P.length + 1)) → List ℕ := expandList (P.length + 1)
  have hAdjH_inl_inl : ∀ x y : Fin (P.length + 1), AdjH (Sum.inl x) (Sum.inl y) →
      (x.val + 1 = y.val ∨ y.val + 1 = x.val) ∨
        (x.val ∈ Inner ∧ y.val = uOf x.val) ∨ (y.val ∈ Inner ∧ x.val = uOf y.val) := by
    intro x y hxy_adj
    have hx_ne : x.val ≤ P.length := Nat.le_of_lt_succ x.isLt
    have hy_ne : y.val ≤ P.length := Nat.le_of_lt_succ y.isLt
    have hmkx : Sum.inl x = mkL x.val := by simp [mkL, Nat.min_eq_left hx_ne]
    have hmky : Sum.inl y = mkL y.val := by simp [mkL, Nat.min_eq_left hy_ne]
    rw [hmkx, hmky] at hxy_adj
    rcases hxy_adj with ⟨j, hjI, h1, h2⟩ | ⟨j, hjI, h1, h2⟩
    · have hjL : j ≤ P.length := by have := (hmem_Inner j).mp hjI; omega
      have hxj : x.val = j := hmkL_inj x.val j hx_ne hjL h1
      have hj_lt_b : j < b := ((hmem_Inner j).mp hjI).2.1
      have haj : a < j := ((hmem_Inner j).mp hjI).1
      rcases h2 with hL | hR | hC
      · by_cases hjs : j - 1 ∈ S
        · simp only [Lnb, if_pos hjs] at hL
          have := hmkL_inj y.val (j - 1) hy_ne (by omega) hL
          left; right; omega
        · simp [Lnb, hjs, mkL, mkR] at hL
      · by_cases hjs : j + 1 ∈ S
        · simp only [Rnb, if_pos hjs] at hR
          have := hmkL_inj y.val (j + 1) hy_ne (by omega) hR
          left; left; omega
        · simp [Rnb, hjs, mkL, mkR] at hR
      · simp only [Cnb] at hC
        have huL : uOf j ≤ P.length := hS_le _ (hoOf_spec j hjI).2.2.1
        have := hmkL_inj y.val (uOf j) hy_ne huL hC
        right; left; exact ⟨hxj ▸ hjI, by rw [hxj]; exact this⟩
    · have hjL : j ≤ P.length := by have := (hmem_Inner j).mp hjI; omega
      have hyj : y.val = j := hmkL_inj y.val j hy_ne hjL h1
      have hj_lt_b : j < b := ((hmem_Inner j).mp hjI).2.1
      have haj : a < j := ((hmem_Inner j).mp hjI).1
      rcases h2 with hL | hR | hC
      · by_cases hjs : j - 1 ∈ S
        · simp only [Lnb, if_pos hjs] at hL
          have := hmkL_inj x.val (j - 1) hx_ne (by omega) hL
          left; left; omega
        · simp [Lnb, hjs, mkL, mkR] at hL
      · by_cases hjs : j + 1 ∈ S
        · simp only [Rnb, if_pos hjs] at hR
          have := hmkL_inj x.val (j + 1) hx_ne (by omega) hR
          left; right; omega
        · simp [Rnb, hjs, mkL, mkR] at hR
      · simp only [Cnb] at hC
        have huL : uOf j ≤ P.length := hS_le _ (hoOf_spec j hjI).2.2.1
        have := hmkL_inj x.val (uOf j) hx_ne huL hC
        right; right; exact ⟨hyj ▸ hjI, by rw [hyj]; exact this⟩
  have hexpand_spec := expandList_spec P.length a b S Inner D_idx nextS uOf A_H B_H AdjH
    hS_le hbL hmem_Inner (fun d => Finset.mem_filter) hnext_mem hnext_min rfl rfl
    hAB_disj hAdjH_sym hAdjH_bip hAdjH_inl_inl hR_neighbors
  -- Apply hexpand_spec to qH!
  have hqH_hd_inl : ∃ u, qH.head? = some (Sum.inl u) :=
    ⟨⟨min a P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, hqH_head⟩
  have hqH_lt_inl : ∃ v, qH.getLast? = some (Sum.inl v) :=
    ⟨⟨min b P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, hqH_last⟩
  have hq_spec := hexpand_spec qH hqH_ch hqH_nd
    (fun x hx => by rw [← hqH_set, List.mem_toFinset]; exact hx) hqH_hd_inl hqH_lt_inl
  let q : List ℕ := expand qH
  have hq_head : q.head? = some a := by
    have h1 := hq_spec.1
    rw [hqH_head] at h1
    simpa [mkL, Nat.min_eq_left (by omega : a ≤ P.length)] using h1
  have hq_last : q.getLast? = some b := by
    have h1 := hq_spec.2.1
    rw [hqH_last] at h1
    simpa [mkL, Nat.min_eq_left hbL] using h1
  have hq_nd : q.Nodup := hq_spec.2.2.1
  have hq_ch : q.IsChain (fun x y => (x + 1 = y ∨ y + 1 = x) ∨
      (x ∈ Inner ∧ y = uOf x) ∨ (y ∈ Inner ∧ x = uOf y)) := hq_spec.2.2.2.2
  -- Show q visits EVERY vertex in Icc a b!
  have hq_mem_iff : ∀ w, w ∈ q ↔ a ≤ w ∧ w ≤ b := by
    intro w
    rw [hq_spec.2.2.2.1 w]
    constructor
    · rintro (⟨h1, hwL⟩ | ⟨d, hdD, _, h1, h2⟩)
      · have hAB : mkL w ∈ A_H ∪ B_H := by rw [← hqH_set, List.mem_toFinset]; exact h1
        rcases Finset.mem_union.mp hAB with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨j, hjI, heq⟩
          have hjL : j ≤ P.length := by have := (hmem_Inner j).mp hjI; omega
          have := hmkL_inj j w hjL hwL heq; subst this
          have := (hmem_Inner j).mp hjI; omega
        · rcases Finset.mem_union.mp hB with hS' | hD'
          · rcases Finset.mem_image.mp hS' with ⟨u, huS, heq⟩
            have := hmkL_inj u w (hS_le u huS) hwL heq; subst this
            exact ⟨hS_ge_a u huS, hS_le_b u huS⟩
          · rcases Finset.mem_image.mp hD' with ⟨_, _, heq⟩; simp [mkL, mkR] at heq
      · have hdI := (Finset.mem_filter.mp hdD).1
        have := (hmem_Inner d).mp hdI
        have hnd := hnext_mem d this.2.1
        have := hS_le_b (nextS d) hnd.1
        omega
    · rintro ⟨haw, hwb⟩
      have hwL : w ≤ P.length := by omega
      by_cases hwS : w ∈ S
      · left
        refine ⟨?_, hwL⟩
        rw [← List.mem_toFinset, hqH_set]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem mkL hwS))
      · by_cases hwI : w ∈ Inner
        · left
          refine ⟨?_, hwL⟩
          rw [← List.mem_toFinset, hqH_set]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem mkL hwI)
        · right
          have haw_lt : a < w := by
            by_contra h
            have : w = a := by omega
            exact hwS (this ▸ haS)
          have hwb_lt : w < b := by
            by_contra h
            have : w = b := by omega
            exact hwS (this ▸ hbS)
          have hp := hprev_mem w haw_lt
          let d := prevS w + 1
          have hd_lt : d < w := by
            by_contra hge
            have : w - 1 = prevS w := by omega
            exact hwI ((hmem_Inner w).mpr ⟨haw_lt, hwb_lt, hwS, Or.inl (this ▸ hp.1)⟩)
          have hd_nS : d ∉ S := hS_ind (prevS w) hp.1
          have hd_I : d ∈ Inner := (hmem_Inner d).mpr ⟨by have := hS_ge_a _ hp.1; omega,
            by omega, hd_nS, Or.inl (by simp [d, hp.1])⟩
          have hd1_nS : d + 1 ∉ S := by
            intro hmem
            by_cases heq : d + 1 = w
            · exact hwS (heq ▸ hmem)
            · have := hprev_max w (d + 1) haw_lt hmem (by omega); omega
          have hdD : d ∈ D_idx := Finset.mem_filter.mpr ⟨hd_I, hd1_nS⟩
          have hnd_gt : w < nextS d - 1 := by
            have hn := hnext_mem d (by omega)
            by_contra hle2
            by_cases h1 : nextS d ≤ w
            · have := hprev_max w (nextS d) haw_lt hn.1 (by
                by_contra hge
                have : nextS d = w := by omega
                exact hwS (this ▸ hn.1))
              omega
            · have : w + 1 = nextS d := by omega
              exact hwI ((hmem_Inner w).mpr ⟨haw_lt, hwb_lt, hwS, Or.inr (this ▸ hn.1)⟩)
          refine ⟨d, hdD, ?_, hd_lt, hnd_gt⟩
          rw [← List.mem_toFinset, hqH_set]
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem mkR hdD))
  have hq_len : q.length = b - a + 1 := by
    have h1 : q.toFinset = Finset.Icc a b := by
      ext w; simp [hq_mem_iff w, Finset.mem_Icc]
    have h2 := List.toFinset_card_of_nodup hq_nd
    rw [h1, Nat.card_Icc] at h2
    omega
  -- Show q has at least one chord edge (otherwise qH = pH)!
  let isChord : ℕ → ℕ → Prop := fun x y =>
    (x ∈ Inner ∧ y = uOf x) ∨ (y ∈ Inner ∧ x = uOf y)
  have hchord_sym : ∀ x y, isChord x y → isChord y x := fun _ _ h => h.symm
  have hchord_ne_P : ∀ x y, isChord x y → x + 1 ≠ y ∧ y + 1 ≠ x := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · obtain ⟨_, h1, h2⟩ := huOf_ne_consec x hx
      exact ⟨fun h => h2 h.symm, fun h => h1 (by omega)⟩
    · obtain ⟨_, h1, h2⟩ := huOf_ne_consec y hy
      exact ⟨fun h => h1 (by omega), fun h => h2 h.symm⟩
  -- Prove q has at least one chord edge!
  have hq_has_chord : ∃ (k : ℕ) (hk : k + 1 < q.length),
      isChord (q[k]'(Nat.lt_of_succ_lt hk)) (q[k + 1]'hk) := by
    by_contra hnoch
    push_neg at hnoch
    have hqH_has_chord : ∃ (k : ℕ) (hk : k + 1 < qH.length),
        ∃ j ∈ Inner, (qH[k]'(Nat.lt_of_succ_lt hk) = mkL j ∧ qH[k + 1]'hk = Cnb j) ∨
          (qH[k]'(Nat.lt_of_succ_lt hk) = Cnb j ∧ qH[k + 1]'hk = mkL j) := by
      by_contra hnoH
      push_neg at hnoH
      apply hqH_ne
      have hlen_pq : qH.length = pH.length := by
        rw [← List.toFinset_card_of_nodup hqH_nd, ← List.toFinset_card_of_nodup hpH_nd,
            hqH_set, hpH_toFinset]
      apply eq_of_path_only pH qH hpH_nd hqH_nd hlen_pq
      · intro h0
        have h1 := head?_eq_some_zero qH (by omega)
        have h2 := head?_eq_some_zero pH h0
        rw [hqH_head] at h1; rw [hpH_head] at h2
        exact Option.some.inj (h1.symm.trans h2)
      · intro k hk
        have hadj : AdjH (qH[k]'(Nat.lt_of_succ_lt hk)) (qH[k + 1]'hk) :=
          List.isChain_iff_getElem.mp hqH_ch k hk
        have hnonchord_in_pH : ∀ u v, AdjH u v →
            (∀ j ∈ Inner, ¬ ((u = mkL j ∧ v = Cnb j) ∨ (u = Cnb j ∧ v = mkL j))) →
            ∃ (idx : ℕ) (hidx : idx < pH.length), u = pH[idx]'hidx ∧
              ((∃ h1 : idx + 1 < pH.length, v = pH[idx + 1]'h1) ∨
               (∃ h2 : 0 < idx, v = pH[idx - 1]'(by omega))) := by
          intro u v huv hnc
          have hpH_adj_LR : ∀ j ∈ Inner,
              (∃ (idx : ℕ) (hidx : idx + 1 < pH.length), pH[idx]'(Nat.lt_of_succ_lt hidx) = Lnb j ∧ pH[idx + 1]'hidx = mkL j) ∧
              (∃ (idx : ℕ) (hidx : idx + 1 < pH.length), pH[idx]'(Nat.lt_of_succ_lt hidx) = mkL j ∧ pH[idx + 1]'hidx = Rnb j) := by
            intro j hjI
            obtain ⟨haj, hjb, hjnS, hj_adj⟩ := (hmem_Inner j).mp hjI
            let pre := (List.range' a (j - a)).flatMap emit
            let suf := (List.range' (j + 1) (b - j)).flatMap emit
            have hsplit : pH = pre ++ emit j ++ suf := by
              have h1 : List.range' a (b - a + 1) =
                  List.range' a (j - a) ++ [j] ++ List.range' (j + 1) (b - j) := by
                have ha1 : b - a + 1 = (j - a) + (1 + (b - j)) := by omega
                rw [ha1, ← List.range'_append]
                simp only [one_mul]
                have ha2 : a + (j - a) = j := by omega
                rw [ha2, show 1 + (b - j) = (b - j) + 1 by omega, List.range'_succ]
                simp [List.append_assoc]
              simp only [pH, pre, suf, h1, List.flatMap_append, List.flatMap_singleton]
            have hpre_spec := hpH_prefix (j - a - 1) (by omega)
            have hja1 : a + (j - a - 1) = j - 1 := by omega
            have hpre_eq : pre = (List.range' a (j - a - 1 + 1)).flatMap emit := by
              simp only [pre]; congr 2; omega
            have hpre_last : pre.getLast? = some (Lnb j) := by
              rw [hpre_eq]
              by_cases hj1S : j - 1 ∈ S
              · simp only [Lnb, if_pos hj1S]
                simpa [hja1] using hpre_spec.2.2.1 (hja1.symm ▸ hj1S)
              · simp only [Lnb, if_neg hj1S]
                have hnot : j - 1 ∉ Inner ∨ (j - 1) + 1 ∉ S := Or.inr (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hjnS)
                have h1 := hpre_spec.2.2.2.2 (hja1.symm ▸ hj1S) (by simpa [hja1] using hnot)
                have hpeq : prevS (j - 1) = prevS j := by
                  have hlt_a : a < j - 1 := by
                    by_contra hle2
                    have : j - 1 = a := by omega
                    exact hj1S (this ▸ haS)
                  have hp1 := hprev_mem (j - 1) hlt_a
                  have hp2 := hprev_mem j haj
                  apply le_antisymm
                  · exact hprev_max j (prevS (j - 1)) haj hp1.1 (by omega)
                  · apply hprev_max (j - 1) (prevS j) hlt_a hp2.1
                    by_contra hge
                    have : prevS j = j - 1 := by omega
                    exact hj1S (this ▸ hp2.1)
                simpa [hja1, hpeq] using h1
            have hpre_ne : pre ≠ [] := by intro h; rw [h] at hpre_last; simp at hpre_last
            have hpre_pos : 0 < pre.length := List.length_pos_of_ne_nil hpre_ne
            have hpre_idx : pre[pre.length - 1]'(by omega) = Lnb j := by
              have hgl := getLast?_eq_some_last pre hpre_pos
              rw [hpre_last] at hgl
              exact Option.some.inj hgl.symm
            constructor
            · have hemit_hd : ∃ rest, emit j = mkL j :: rest := by
                by_cases hj1 : j + 1 ∈ S <;> [exact ⟨[], by simp [emit, hjnS, hjI, hj1]⟩;
                  exact ⟨[mkR j], by simp [emit, hjnS, hjI, hj1]⟩]
              obtain ⟨rest, hrest⟩ := hemit_hd
              refine ⟨pre.length - 1, ?_, ?_, ?_⟩
              · rw [hsplit, hrest]; simp; omega
              · simp only [hsplit, hrest, List.append_assoc]
                rw [List.getElem_append_left (by omega)]
                exact hpre_idx
              · simp only [hsplit, hrest, List.append_assoc]
                rw [List.getElem_append_right (by omega)]
                have h0 : pre.length - 1 + 1 - pre.length = 0 := by omega
                simp [h0]
            · by_cases hj1 : j + 1 ∈ S
              · have hemit_j : emit j = [mkL j] := by simp [emit, hjnS, hjI, hj1]
                have hsuf_hd : ∃ rest, suf = mkL (j + 1) :: rest := by
                  cases hbj : b - j with
                  | zero => omega
                  | succ m =>
                    simp only [suf, hbj, List.range'_succ, List.flatMap_cons, emit, if_pos hj1]
                    exact ⟨_, rfl⟩
                obtain ⟨rest, hrest⟩ := hsuf_hd
                refine ⟨pre.length, ?_, ?_, ?_⟩
                · rw [hsplit, hemit_j, hrest]; simp
                · simp only [hsplit, hemit_j, hrest, List.append_assoc]
                  rw [List.getElem_append_right le_rfl]; simp
                · simp only [hsplit, hemit_j, hrest, List.append_assoc]
                  rw [List.getElem_append_right (by omega)]
                  simp [Rnb, hj1]
              · have hemit_j : emit j = [mkL j, mkR j] := by simp [emit, hjnS, hjI, hj1]
                refine ⟨pre.length, ?_, ?_, ?_⟩
                · rw [hsplit, hemit_j]; simp
                · simp only [hsplit, hemit_j, List.append_assoc]
                  rw [List.getElem_append_right le_rfl]; simp
                · simp only [hsplit, hemit_j, List.append_assoc]
                  rw [List.getElem_append_right (by omega)]
                  simp [Rnb, hj1]
          rcases huv with ⟨j, hjI, rfl, hL | hR | hC⟩ | ⟨j, hjI, rfl, hL | hR | hC⟩
          · subst hL
            obtain ⟨idx, hidx, h1, h2⟩ := (hpH_adj_LR j hjI).1
            exact ⟨idx + 1, hidx, h2.symm, Or.inr ⟨by omega, by simpa using h1.symm⟩⟩
          · subst hR
            obtain ⟨idx, hidx, h1, h2⟩ := (hpH_adj_LR j hjI).2
            exact ⟨idx, Nat.lt_of_succ_lt hidx, h1.symm, Or.inl ⟨hidx, h2.symm⟩⟩
          · subst hC; exact absurd (Or.inl ⟨rfl, rfl⟩) (hnc j hjI)
          · subst hL
            obtain ⟨idx, hidx, h1, h2⟩ := (hpH_adj_LR j hjI).1
            exact ⟨idx, Nat.lt_of_succ_lt hidx, h1.symm, Or.inl ⟨hidx, h2.symm⟩⟩
          · subst hR
            obtain ⟨idx, hidx, h1, h2⟩ := (hpH_adj_LR j hjI).2
            exact ⟨idx + 1, hidx, h2.symm, Or.inr ⟨by omega, by simpa using h1.symm⟩⟩
          · subst hC; exact absurd (Or.inr ⟨rfl, rfl⟩) (hnc j hjI)
        exact hnonchord_in_pH _ _ hadj (fun j hj => by
          have h := hnoH k hk j hj
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact h.1 h1 h2; exact h.2 h1 h2])
    have hexpand_preserves_inl_pair := expandList_preserves_inl_pair (P.length + 1)
    obtain ⟨k, hk, j, hjI, hpair⟩ := hqH_has_chord
    have hjL : j ≤ P.length := by have := (hmem_Inner j).mp hjI; omega
    have huL : uOf j ≤ P.length := hS_le _ (hoOf_spec j hjI).2.2.1
    have hsplit_qH := split_at_pair qH k hk
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hsplit_qH
      obtain ⟨q1, q2, hq12⟩ := hexpand_preserves_inl_pair qH
        ⟨min j P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        ⟨min (uOf j) P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        ⟨qH.take k, qH.drop (k + 2), hsplit_qH⟩
      have hq12' : q = q1 ++ j :: uOf j :: q2 := by
        simpa [q, expand, Nat.min_eq_left hjL, Nat.min_eq_left huL] using hq12
      have hk' : q1.length + 1 < q.length := by rw [hq12']; simp
      have hq_k : q[q1.length]'(Nat.lt_of_succ_lt hk') = j := by simp [hq12']
      have hq_k1 : q[q1.length + 1]'hk' = uOf j := by simp [hq12']
      exact hnoch q1.length hk' (by rw [hq_k, hq_k1]; exact Or.inl ⟨hjI, rfl⟩)
    · rw [h1, h2] at hsplit_qH
      obtain ⟨q1, q2, hq12⟩ := hexpand_preserves_inl_pair qH
        ⟨min (uOf j) P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        ⟨min j P.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        ⟨qH.take k, qH.drop (k + 2), hsplit_qH⟩
      have hq12' : q = q1 ++ uOf j :: j :: q2 := by
        simpa [q, expand, Nat.min_eq_left hjL, Nat.min_eq_left huL] using hq12
      have hk' : q1.length + 1 < q.length := by rw [hq12']; simp
      have hq_k : q[q1.length]'(Nat.lt_of_succ_lt hk') = uOf j := by simp [hq12']
      have hq_k1 : q[q1.length + 1]'hk' = j := by simp [hq12']
      exact hnoch q1.length hk' (by rw [hq_k, hq_k1]; exact Or.inr ⟨hjI, rfl⟩)
  exact lift_q_to_longer G P hP S Inner a b rep oOf uOf hS_le hS_ind hS_min haS hbS hab_lt hbL
    hS_ge_a hS_le_b hmem_Inner (fun _ => rfl) hoOf_spec huOf_ne_consec
    q hq_head hq_last hq_nd hq_mem_iff hq_len hq_ch hq_has_chord

end ClosedSetProof

end OMA.P_mo_251558_R1_H2_R2_H3_R1_H1

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R2_H3_R1.H1 := by
  intro V _ _ G _ s t P _ _ hP _ hS
  exact OMA.P_mo_251558_R1_H2_R2_H3_R1_H1.longer_of_closed_set G P hP hS
