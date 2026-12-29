import OMAStatements.S_oeis_a222566

-- Reduction oeis-a222566.R2 of A222566: a(1)=2; for n>0, a(n+1) is the least prime p>a(n) such that 2*(a(n)+1)-p is prime.
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a222566_R2

open OMA.S_oeis_a222566 Function

/-- A Goldbach decomposition at every prime successor midpoint.
Neither the order nor the distinctness of the summands matters. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = 2 * (p + 1)

/-- No two infinite strictly ascending trajectories of the least-partner map
are disjoint. This makes no assertion of existence of such trajectories. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime →
    StrictMono (fun n : ℕ => g^[n] p) → StrictMono (fun n : ℕ => g^[n] q) →
    ∃ i j : ℕ, g^[i] p = g^[j] q

lemma spec {p : ℕ} (h : 0 < g p) :
    (g p).Prime ∧ p < g p ∧ (2 * (p + 1) - g p).Prime := by
  let S := {q : ℕ | q.Prime ∧ p < q ∧ (2 * (p+1) - q).Prime}
  by_cases e : S.Nonempty
  · exact Nat.sInf_mem e
  · change 0 < sInf S at h
    rw [Set.not_nonempty_iff_eq_empty.mp e, Nat.sInf_empty] at h
    exact (lt_irrefl _ h).elim

lemma next_prime (h : H1) {p : ℕ} (hp : p.Prime) :
    (g p).Prime ∧ p < g p := by
  obtain ⟨a,b,ha,hb,hs⟩ := h p hp
  have ne : {q : ℕ | q.Prime ∧ p < q ∧ (2 * (p+1) - q).Prime}.Nonempty := by
    by_cases hpa : p < a
    · exact ⟨a, ha, hpa, by rwa [show 2 * (p+1) - a = b by omega]⟩
    · exact ⟨b, hb, by omega, by rwa [show 2 * (p+1) - b = a by omega]⟩
  exact ⟨(Nat.sInf_mem ne).1,(Nat.sInf_mem ne).2.1⟩

lemma orbit (h : H1) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (g^[n] p).Prime ∧ G.Reachable p (g^[n] p) := by
  induction n with
  | zero => exact ⟨hp,SimpleGraph.Reachable.refl _⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    obtain ⟨hq,hlt⟩ := next_prime h ih.1
    have hadj : G.Adj (g^[n] p) (g (g^[n] p)) :=
      ⟨hlt.ne, Or.inl ⟨ih.1,hq,rfl⟩⟩
    exact ⟨hq,ih.2.trans hadj.reachable⟩

lemma rises (h : H1) {p : ℕ} (hp : p.Prime) :
    StrictMono (fun n : ℕ => g^[n] p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [iterate_succ_apply']
  exact (next_prime h (orbit h hp n).1).2

/-- Stop at a vertex with no outgoing edge. The zero sentinel in the
definition of g must never join two distinct terminal components. -/
lemma common {p q : ℕ} (hw : G.Reachable p q) :
    ∃ i j : ℕ, (fun x => max x (g x))^[i] p = (fun x => max x (g x))^[j] q := by
  let F := fun x => max x (g x)
  have step {x y : ℕ} (hy : y.Prime) (e : g x = y) : F x = y := by
    subst y
    exact max_eq_right (spec hy.pos).2.1.le
  rw [SimpleGraph.reachable_iff_reflTransGen] at hw
  induction hw with
  | refl => exact ⟨0,0,rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨i,j,he⟩ := ih
    change F^[i] p = F^[j] x at he
    rcases hxy.2 with ⟨_,hy,e⟩ | ⟨_,hx,e⟩
    · refine ⟨i+1,j,?_⟩
      change F^[i+1] p = F^[j] y
      rw [iterate_succ_apply',he,← iterate_succ_apply' (f := F),iterate_succ_apply,step hy e]
    · refine ⟨i,j+1,?_⟩
      change F^[i] p = F^[j+1] y
      rw [iterate_succ_apply,step hx e,he]

/-- Both hypotheses are necessary, including existence of a partner.
A component with a terminal vertex p only contains vertices ≤ p. -/
lemma necessary (hc : ∀ p q : ℕ, p.Prime → q.Prime → G.Reachable p q) : H1 ∧ H2 := by
  let F := fun x => max x (g x)
  constructor
  · intro p hp
    obtain ⟨q,hq,hpq⟩ := Nat.exists_infinite_primes (p+1)
    obtain ⟨i,j,hij⟩ := common (hc p q hp hpq)
    change F^[i] p = F^[j] q at hij
    have pos : 0 < g p := by
      by_contra! h
      have fx : F p = p := max_eq_left (by omega)
      rw [iterate_fixed fx] at hij
      have hle : q ≤ F^[j] q := id_le_iterate_of_id_le (f := F) (fun _ => le_max_left _ _) j q
      omega
    obtain ⟨ha,_,hb⟩ := spec pos
    exact ⟨g p,_,ha,hb, by have := hb.pos; omega⟩
  · intro p q hp hq sp sq
    have same (x : ℕ) (s : StrictMono (fun n : ℕ => g^[n] x)) (n : ℕ) :
        F^[n] x = g^[n] x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hlt : g^[n] x < g^[n+1] x := s (Nat.lt_succ_self n)
        rw [iterate_succ_apply'] at hlt
        rw [iterate_succ_apply',ih,iterate_succ_apply']
        exact max_eq_right hlt.le
    obtain ⟨i,j,hij⟩ := common (hc p q hp hq)
    exact ⟨i,j,(same p sp i).symm.trans (hij.trans (same q sq j))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222566.main := by
  intro h s p q hp hq
  obtain ⟨i,j,he⟩ := s p q hp hq (rises h hp) (rises h hq)
  exact (orbit h hp i).2.trans (he.symm ▸ (orbit h hq j).2.symm)

end OMA.R_oeis_a222566_R2
