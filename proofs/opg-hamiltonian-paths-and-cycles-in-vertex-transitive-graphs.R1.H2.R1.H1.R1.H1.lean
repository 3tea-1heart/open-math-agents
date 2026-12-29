import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H1_R1

-- Source: https://www.openproblemgarden.org/op/hamiltonian_paths_and_cycles_in_vertex_transitive_graphs
-- Credit: @thatoneguy006
/-!
A longest path and its endpoint rotations suffice. If x is omitted, each
neighbor of the first vertex has a predecessor that can start the path.
These predecessors are distinct and avoid x, its neighborhood, and the
last vertex. Hence the degrees of x and the first vertex sum to at most n-2.
-/

open SimpleGraph

namespace NineVertexPath

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {u v : V}

private lemma longest (G : SimpleGraph V) (w : V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      ∀ {a b : V} (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ q.length = n
  have h0 : P 0 := ⟨w, w, .nil, .mk' (by simp), rfl⟩
  obtain ⟨a, b, p, hp, he⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
  refine ⟨a, b, p, hp, ?_⟩
  intro c d q hq
  rw [he]
  exact Nat.le_findGreatest (P := P) hq.length_lt.le ⟨c, d, q, hq, rfl⟩

private lemma rotate (p : G.Walk u v) (i : ℕ) (hi : i < p.length)
    (ha : G.Adj u (p.getVert (i+1))) :
    ∃ q : G.Walk (p.getVert i) v, q.support.Perm p.support := by
  refine ⟨(p.take i).reverse.append (.cons ha (p.drop (i+1))), ?_⟩
  rw [Walk.support_append, Walk.support_reverse, Walk.support_take, Walk.support_cons,
    List.tail_cons, Walk.drop_support_eq_support_drop_min, inf_eq_left.mpr hi]
  exact (List.reverse_perm (p.support.take (i+1))).append_right _ |>.trans
    (List.Perm.of_eq (List.take_append_drop _ _))

private lemma traceable (w : V) (hdeg : ∀ a b : V,
    Fintype.card V ≤ G.degree a + G.degree b + 1) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨a,b,p,hp,hmax⟩ := longest G w
  refine ⟨a,b,p,hp.isHamiltonian_of_mem ?_⟩
  intro x
  by_contra hx
  have extend {s t : V} (q : G.Walk s t) (perm : q.support.Perm p.support)
      {z : V} (hz : z ∉ p.support) : ¬ G.Adj z s := by
    intro hz'
    have hq : q.IsPath := .mk' (perm.nodup_iff.mpr hp.support_nodup)
    have he := hmax (.cons hz' q) (hq.cons (fun h => hz (perm.mem_iff.mp h)))
    have hl := perm.length_eq
    rw [Walk.length_support, Walk.length_support] at hl
    rw [Walk.length_cons] at he
    omega
  have hxb : ¬ G.Adj x b := extend p.reverse (by rw [Walk.support_reverse]; exact List.reverse_perm _) hx
  have hne : x ≠ b := fun e => hx (e.symm ▸ p.end_mem_support)
  let S := insert b (insert x (G.neighborFinset x))
  let idx := fun y : V => p.support.idxOf y - 1
  have pos (y : V) (hy : y ∈ G.neighborFinset a) :
      idx y < p.length ∧ p.getVert (idx y + 1) = y := by
    have hadj := (G.mem_neighborFinset a y).mp hy
    have hm : y ∈ p.support := by
      by_contra hn
      exact extend p (.refl _) hn hadj.symm
    have ht := List.idxOf_lt_length_iff.mpr hm
    rw [Walk.length_support] at ht
    have hz : p.support.idxOf y ≠ 0 := by
      intro he
      have eq := p.getVert_support_idxOf hm
      rw [he, Walk.getVert_zero] at eq
      exact hadj.ne eq
    have e : idx y + 1 = p.support.idxOf y := by unfold idx; omega
    exact ⟨by unfold idx; omega, by rw [e, p.getVert_support_idxOf hm]⟩
  have bound : (G.neighborFinset a).card ≤ (Sᶜ).card := by
    apply Finset.card_le_card_of_injOn (fun y => p.getVert (idx y))
    · intro y hy
      obtain ⟨hi,he⟩ := pos y hy
      obtain ⟨q,perm⟩ := rotate p (idx y) hi (by rw [he]; exact (G.mem_neighborFinset a y).mp hy)
      have hb : p.getVert (idx y) ≠ b := by
        intro eq
        have := hp.getVert_injOn hi.le (Nat.le_refl p.length) (eq.trans p.getVert_length.symm)
        omega
      have hn : p.getVert (idx y) ≠ x := fun e => hx (e ▸ p.getVert_mem_support (idx y))
      change p.getVert (idx y) ∈ Sᶜ
      simp [S, hb, hn, extend q perm hx]
    · intro y hy z hz he
      have e := hp.getVert_injOn (pos y hy).1.le (pos z hz).1.le he
      exact (pos y hy).2.symm.trans (by rw [e, (pos z hz).2])
  have hcard : S.card = G.degree x + 1 + 1 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp [hne.symm, hxb]),
        Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
  rw [Finset.card_compl, hcard, card_neighborFinset_eq_degree] at bound
  have hs := hdeg a x
  have ht := Finset.card_le_univ S
  rw [hcard] at ht
  omega

end NineVertexPath

theorem OMA.solution : OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ d h10 h9 ho _ hd _ hr hc _
  obtain ⟨w⟩ := hc.nonempty
  apply NineVertexPath.traceable w
  intro a b
  rw [hr a, hr b]
  obtain ⟨k,hk⟩ := ho
  omega
