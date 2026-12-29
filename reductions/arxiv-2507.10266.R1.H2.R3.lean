import OMAReductions.R_arxiv_2507_10266_R1

-- Reduction arxiv-2507.10266.R1.H2.R3 of step arxiv-2507.10266.R1.H2
-- Credit: @AI-Simulations

namespace OMA.R_arxiv_2507_10266_R1_H2_R3

open OMA.S_arxiv_2507_10266
open OMA.R_arxiv_2507_10266_R1 (not_digon_same_color)

/-- Colour just the symmetric part of the digraph. -/
def H1 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n),
    (∀ v, ¬ D v v) →
    9 ≤ Δ →
    Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    (∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ ∧ Δ - 1 ≤ inDegree D v) →
    (∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y) →
    (∃ v₀, inDegree D v₀ = Δ - 1 ∧ outDegree D v₀ = Δ ∧
      (∃ u₀, D u₀ v₀ ∧ ¬ D v₀ u₀) ∧
      (∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4)) →
    DiColorable (fun x y => D x y ∧ D y x) (Δ - 1)

/-- In a spanning subgraph retaining all digons, suppose each simple arc
is individually deletable to obtain a colouring, and each lies on a
cycle whose vertices are pairwise digon-free even in the original graph.
Find just one deletion colouring separating the ends of its deleted arc. -/
def H2 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n),
    (∀ v, ¬ D v v) →
    9 ≤ Δ →
    Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    (∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ ∧ Δ - 1 ≤ inDegree D v) →
    (∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y) →
    (∃ v₀, inDegree D v₀ = Δ - 1 ∧ outDegree D v₀ = Δ ∧
      (∃ u₀, D u₀ v₀ ∧ ¬ D v₀ u₀) ∧
      (∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4)) →
    ∀ E : Digraph n, (∀ x y, E x y → D x y) →
    (∀ x y, D x y → D y x → E x y) →
    (∃ u v, E u v ∧ ¬ D v u) →
    (∀ u v, E u v → ¬ D v u →
      DiColorable (fun x y => E x y ∧ ¬ (x = u ∧ y = v)) (Δ - 1)) →
    (∀ u v, E u v → ¬ D v u →
      ∃ (m : ℕ) (e : Fin m ↪ Fin n), 2 ≤ m ∧ IsCycle E e ∧
        (∃ i, e i = u ∧ e (next i) = v) ∧
        ∀ i j, D (e i) (e j) → ¬ D (e j) (e i)) →
    ∃ (u v : Fin n) (f : Fin n → Fin (Δ - 1)), E u v ∧ ¬ D v u ∧ f u ≠ f v ∧
      ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n,
        IsCycle (fun x y => E x y ∧ ¬ (x = u ∧ y = v)) e → ∃ i j, f (e i) ≠ f (e j)

/-- Every colouring after deletion has a monochromatic witness using the
deleted arc. No two vertices on the witness can form an original digon. -/
theorem witness {n k : ℕ} {D E : Digraph n} (loop : ∀ v, ¬ D v v)
    (keep : ∀ x y, D x y → D y x → E x y) (bad : ¬ DiColorable E k)
    {u v : Fin n} (simple : ¬ D v u) {f : Fin n → Fin k}
    (hf : ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n,
      IsCycle (fun x y => E x y ∧ ¬ (x = u ∧ y = v)) e → ∃ i j, f (e i) ≠ f (e j)) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin n), 2 ≤ m ∧ IsCycle E e ∧
      (∃ i, e i = u ∧ e (next i) = v) ∧ (∀ i j, f (e i) = f (e j)) ∧
      ∀ i j, D (e i) (e j) → ¬ D (e j) (e i) := by
  by_contra h
  apply bad
  refine ⟨f, ?_⟩
  intro m hm e hc
  by_contra mono
  push Not at mono
  have hit : ∃ i, e i = u ∧ e (next i) = v := by
    by_contra miss
    obtain ⟨i,j,hij⟩ := hf m hm e (fun r => ⟨hc r, fun hr => miss ⟨r,hr⟩⟩)
    exact hij (mono i j)
  have kept : ∀ x y, D x y → D y x → E x y ∧ ¬ (x = u ∧ y = v) := by
    intro x y hxy hyx
    refine ⟨keep x y hxy hyx, ?_⟩
    rintro ⟨rfl,rfl⟩
    exact simple hyx
  apply h
  refine ⟨m,e,hm,hc,hit,mono,?_⟩
  intro i j hij hji
  have ne : e i ≠ e j := fun eq => loop (e j) (by rwa [eq] at hij)
  exact not_digon_same_color hf ne (kept _ _ hij hji) (kept _ _ hji hij) (mono i j)

theorem main : H1 → H2 → OMA.R_arxiv_2507_10266_R1.H2 := by
  classical
  intro h1 h2 n Δ D loop hΔ hn hb ht hs hd hl hp
  have core := h1 n Δ D loop hΔ hn hb ht hs hd hl hp
  have hLift := h2 n Δ D loop hΔ hn hb ht hs hd hl hp
  by_contra bad
  let arcs := fun E : Digraph n => Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)
  have mem_arcs (G : Digraph n) (p : Fin n × Fin n) : p ∈ arcs G ↔ G p.1 p.2 := by
    simp [arcs]
  let P := fun t : ℕ => ∃ E : Digraph n, (arcs E).card = t ∧
    (∀ x y, E x y → D x y) ∧ (∀ x y, D x y → D y x → E x y) ∧ ¬ DiColorable E (Δ - 1)
  have ex : ∃ t, P t := ⟨_,D,rfl,fun _ _ h => h,fun _ _ h _ => h,bad⟩
  obtain ⟨E,size,sub,keep,hBad⟩ := (show P (Nat.find ex) from Nat.find_spec ex)
  have someArc : ∃ u v, E u v ∧ ¬ D v u := by
    by_contra none
    apply hBad
    obtain ⟨f,hf⟩ := core
    refine ⟨f, ?_⟩
    intro m hm e hc
    apply hf m hm e
    intro i
    exact ⟨sub _ _ (hc i), Classical.byContradiction fun rev => none ⟨_,_,hc i,rev⟩⟩
  have del : ∀ u v, E u v → ¬ D v u →
      DiColorable (fun x y => E x y ∧ ¬ (x = u ∧ y = v)) (Δ - 1) := by
    intro u v huv simple
    let F : Digraph n := fun x y => E x y ∧ ¬ (x = u ∧ y = v)
    have lt : (arcs F).card < (arcs E).card := by
      apply Finset.card_lt_card
      constructor
      · intro p h
        exact (mem_arcs E p).mpr ((mem_arcs F p).mp h).1
      · intro back
        have h : (u,v) ∈ arcs E := (mem_arcs E (u,v)).mpr huv
        exact ((mem_arcs F (u,v)).mp (back h)).2 ⟨rfl,rfl⟩
    by_contra hF
    have small : P (arcs F).card := by
      refine ⟨F,rfl,fun x y h => sub x y h.1,?_,hF⟩
      intro x y hxy hyx
      refine ⟨keep x y hxy hyx, ?_⟩
      rintro ⟨rfl,rfl⟩
      exact simple hyx
    exact (Nat.find_min' ex small).not_gt (lt.trans_eq size)
  have cycles : ∀ u v, E u v → ¬ D v u →
      ∃ (m : ℕ) (e : Fin m ↪ Fin n), 2 ≤ m ∧ IsCycle E e ∧
        (∃ i, e i = u ∧ e (next i) = v) ∧
        ∀ i j, D (e i) (e j) → ¬ D (e j) (e i) := by
    intro u v huv simple
    obtain ⟨f,hf⟩ := del u v huv simple
    obtain ⟨m,e,hm,hc,hit,_,free⟩ := witness loop keep hBad simple hf
    exact ⟨m,e,hm,hc,hit,free⟩
  obtain ⟨u,v,f,_,simple,ne,hf⟩ := hLift E sub keep someArc del cycles
  obtain ⟨m,e,_,_,⟨i,hi,hj⟩,mono,_⟩ := witness loop keep hBad simple hf
  exact ne (by rw [← hi, ← hj]; exact mono i (next i))

end OMA.R_arxiv_2507_10266_R1_H2_R3
