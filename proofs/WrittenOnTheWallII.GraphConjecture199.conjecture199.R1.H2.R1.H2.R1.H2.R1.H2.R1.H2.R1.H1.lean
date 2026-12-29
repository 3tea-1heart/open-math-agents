import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Ore path insertion proof adapted from the root R2 reduction by @erubboli.

namespace OMA.P_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open SimpleGraph Finset
section Lists
variable {V : Type} {G : SimpleGraph V}

private theorem chain_join {L R : List V} {x y : V}
    (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y) (hxy : G.Adj x y) :
    (L ++ R).IsChain G.Adj := by
  apply hL.append hR
  intro a ha b hb
  have he : x = a := by simpa [hx] using ha
  have he' : y = b := by simpa [hy] using hb
  exact he ▸ he' ▸ hxy

private lemma rev {L : List V} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

private lemma bad_link {R : V → V → Prop} (L : List V) (h : ¬ L.IsChain R) :
    ∃ (P Q : List V) (x y : V), L = P ++ Q ∧ P.getLast? = some x ∧ Q.head? = some y ∧ ¬ R x y := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      by_cases e : R a b
      · obtain ⟨P,Q,x,y,eq,last,first,bad⟩ := ih (fun hc => h (.cons_cons e hc))
        have pn : P ≠ [] := by intro hh; simp [hh] at last
        exact ⟨a::P,Q,x,y, by rw [eq, List.cons_append],
          by rw [List.getLast?_cons_of_ne_nil pn]; exact last, first,bad⟩
      · exact ⟨[a],b::t,a,b,rfl,rfl,rfl,e⟩

private lemma chain_of_no_link (L : List V) (R : V → V → Prop)
    (ok : ∀ (P Q : List V) (x y : V), L = P ++ Q → P.getLast? = some x →
      Q.head? = some y → R x y) : L.IsChain R := by
  by_contra h
  obtain ⟨P,Q,x,y,e,hx,hy,bad⟩ := bad_link L h
  exact bad (ok P Q x y e hx hy)

/-- Along a leg, an A mark cannot immediately precede a B mark.
The final vertex has no A mark, so the B marks after the head and all
A marks can be charged injectively to gaps. -/
private lemma marks (A B : V → Bool) (a : V) (L : List V)
    (last : ∀ z ∈ (a::L).getLast?, A z ≠ true)
    (sep : (a::L).IsChain (fun x y => ¬ (A x = true ∧ B y = true))) :
    (a::L).countP A + L.countP B ≤ L.length := by
  induction L generalizing a with
  | nil => simp [last a (by simp)]
  | cons b t ih =>
    obtain ⟨no,tail⟩ := List.isChain_cons_cons.mp sep
    have bound := ih b (by simpa using last) tail
    rw [List.countP_cons, List.countP_cons (p := B), List.length_cons]
    split_ifs with ha hb
    · exact (no ⟨ha,hb⟩).elim
    all_goals omega

private lemma from_chain [DecidableEq V] {L : List V} (ch : L.IsChain G.Adj)
    (nd : L.Nodup) (full : ∀ z : V, z ∈ L) (v : V) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have ne : L ≠ [] := fun h => by simpa [h] using full v
  let p := Walk.ofSupport L ne ch
  have eq : p.support = L := Walk.support_ofSupport ne ch
  have path : p.IsPath := Walk.IsPath.mk' (by rwa [eq])
  exact ⟨_,_,p,path.isHamiltonian_of_mem fun z => by rw [eq]; exact full z⟩

/-- Orient both disjoint paths outwards, starting at x and y. If y can
jump to a prefix end and x to the next vertex, reversing that prefix
joins the two paths. -/
private lemma leg_bound [DecidableEq V] [DecidableRel G.Adj] (x y : V) (L Q : List V)
    (ch : (x::L).IsChain G.Adj) (cq : (y::Q).IsChain G.Adj)
    (nd : ((x::L) ++ (y::Q)).Nodup) (cover : ∀ z, z ∈ (x::L) ++ (y::Q))
    (bad : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    (x::L).countP (fun u => decide (G.Adj y u)) +
      (x::L).countP (fun u => decide (G.Adj x u)) ≤ L.length := by
  let A := fun u => decide (G.Adj y u)
  let B := fun u => decide (G.Adj x u)
  have impossible (M : List V) (hm : M.IsChain G.Adj) (pm : M.Perm ((x::L) ++ (y::Q))) : False :=
    bad (from_chain hm (pm.symm.nodup nd) (fun z => pm.mem_iff.mpr (cover z)) x)
  have last : ∀ z ∈ (x::L).getLast?, A z ≠ true := by
    intro z hz h
    have edge : G.Adj y z := of_decide_eq_true h
    exact impossible _ (chain_join ch cq hz rfl edge.symm) (List.Perm.refl _)
  have sep : (x::L).IsChain (fun a b => ¬ (A a = true ∧ B b = true)) := by
    apply chain_of_no_link
    rintro P T a b eq ha hb ⟨edge1,edge2⟩
    have ne : P ≠ [] := by intro hh; simp [hh] at ha
    have head : P.head? = some x := by
      rw [← List.head?_append_of_ne_nil P (l₂ := T) ne, ← eq]; rfl
    obtain ⟨cp,ct,_⟩ := List.isChain_append.mp (eq ▸ ch : (P ++ T).IsChain G.Adj)
    have joined := chain_join (rev cp) ct (by rw [List.getLast?_reverse]; exact head) hb
      (show G.Adj x b from of_decide_eq_true edge2)
    have hstart : (P.reverse ++ T).head? = some a := by
      rw [List.head?_append_of_ne_nil P.reverse (by simpa using ne), List.head?_reverse, ha]
    have route := chain_join (rev cq) joined (by simp) hstart
      (show G.Adj y a from of_decide_eq_true edge1)
    apply impossible _ route
    rw [eq]
    exact ((List.reverse_perm _).append ((List.reverse_perm P).append_right T)).trans
      List.perm_append_comm
  have count := marks A B x L last sep
  rw [List.countP_cons (p := fun u => decide (G.Adj x u))]
  simpa [A,B] using count

end Lists

section Closure
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private lemma count_degree [DecidableRel G.Adj] (x : V) (L : List V) (nd : L.Nodup)
    (all : ∀ v, v ∈ L) : L.countP (fun u => decide (G.Adj x u)) = G.degree x := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _),
    List.toFinset_filter, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  congr 1
  ext v
  simp [all v]

private lemma obstruction [DecidableRel G.Adj] (x y : V) (L R : List V)
    (ch : L.IsChain G.Adj) (cr : R.IsChain G.Adj)
    (last : L.getLast? = some x) (first : R.head? = some y)
    (nd : (L ++ R).Nodup) (cover : ∀ z, z ∈ L ++ R)
    (bad : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    G.degree x + G.degree y + 2 ≤ Fintype.card V := by
  have aux : ∀ (P Q : List V), P.IsChain G.Adj → Q.IsChain G.Adj →
      P.head? = some x → Q.head? = some y → (P ++ Q).Nodup → (∀ z, z ∈ P ++ Q) →
      G.degree x + G.degree y + 2 ≤ Fintype.card V := by
    rintro (_ | ⟨x',P⟩) (_ | ⟨y',Q⟩) hp hq hx hy hnd hc <;> simp only [List.head?_nil,
      List.head?_cons, Option.some.injEq, reduceCtorEq] at hx hy
    subst x'; subst y'
    have l := leg_bound x y P Q hp hq hnd hc bad
    have perm : ((y::Q) ++ (x::P)).Perm ((x::P) ++ (y::Q)) := List.perm_append_comm
    have r := leg_bound y x Q P hq hp (perm.symm.nodup hnd)
      (fun z => perm.mem_iff.mpr (hc z)) bad
    have eq : ((x::P) ++ (y::Q)).toFinset = Finset.univ := by ext z; simp only [List.mem_toFinset, hc z, mem_univ]
    have len := congrArg Finset.card eq
    rw [List.toFinset_card_of_nodup hnd, List.length_append, List.length_cons,
      List.length_cons, Finset.card_univ] at len
    rw [← count_degree G x _ hnd hc, ← count_degree G y _ hnd hc,
      List.countP_append, List.countP_append]
    omega
  have perm := (List.reverse_perm L).append_right R
  exact aux _ _ (rev ch) cr (by rwa [List.head?_reverse]) first (perm.symm.nodup nd)
    (fun z => perm.mem_iff.mpr (cover z))

private lemma insert_safe [DecidableRel G.Adj] (x y : V)
    (large : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (augmented : ∃ a b : V, ∃ p : (G ⊔ edge x y).Walk a b, p.IsHamiltonian) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hp⟩ := augmented
  have nd := hp.isPath.support_nodup
  have full := hp.mem_support
  by_contra bad
  have miss : ¬ p.support.IsChain G.Adj := fun h => bad (from_chain h nd full x)
  obtain ⟨L,R,u,v,eq,lu,rv,absent⟩ := bad_link _ miss
  have aug := p.isChain_adj_support
  rw [eq] at aug nd full
  obtain ⟨cl,cr,bridge⟩ := List.isChain_append.mp aug
  have ne := ((sup_adj _ _ _ _).mp (bridge u lu v rv)).resolve_left absent
  have pair := ((edge_adj _ _ _ _).mp ne).1
  have um : u ∈ L := List.mem_of_mem_getLast? lu
  have vm : v ∈ R := List.mem_of_mem_head? rv
  have dis := (List.nodup_append'.mp nd).2.2
  have restore (M : List V) (hM : M.IsChain (G ⊔ edge x y).Adj) (skip : u ∉ M ∨ v ∉ M) :
      M.IsChain G.Adj := by
    apply chain_of_no_link
    intro P Q s t e hs ht
    have ha := (List.isChain_append.mp (e ▸ hM : (P ++ Q).IsChain (G ⊔ edge x y).Adj)).2.2 s hs t ht
    have sm : s ∈ M := e.symm ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hs)
    have tm : t ∈ M := e.symm ▸ List.mem_append_right _ (List.mem_of_mem_head? ht)
    rcases (sup_adj _ _ _ _).mp ha with h|h
    · exact h
    have := ((edge_adj _ _ _ _).mp h).1
    aesop
  have cap := obstruction G u v L R (restore L cl (.inr fun h => dis h vm))
    (restore R cr (.inl fun h => dis um h)) lu rv nd full bad
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end Closure

end OMA.P_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ x y hlarge hpath
  exact OMA.P_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.insert_safe G x y hlarge hpath

