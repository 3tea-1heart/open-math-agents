import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387118
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380152
-- The parity and speed bounds come from the diagonal argument of @nnkostov.

/-!
# An edge count on the early board and a sector comparison

Measure offsets (a,b) from the tip (4s,2s). Keep points below the
diagonal with b ≥ 0 and -b ≤ 2a ≤ b+12. Near the tip on the left
retain only the outer ray 2a = -b until height 13. Without the last
restriction, translation fails already at (-2,6) for s = 16.

The first hypothesis uses only the early snapshot. It asks for a
finite selection covering the entrance, with a lower bound on its
number of internal knight edges. Each edge is counted once, ordered
by coordinate sum. There is no choice of routes or of birth times.
The second hypothesis transfers the sector to the late board.

Orient internal edges anew, towards later births. Neighbouring births
never tie. No vertex can receive two edges, and the tip receives none.
The lower bound forces every other selected vertex to receive one.
Following those edges backwards terminates at the tip.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs knight_mem mem_nbrs' one_nbr)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 (speed birth_parity)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 (persists tips)

/-- A certificate on the early snapshot, with one count per unoriented edge. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    ∃ F : Finset (ℤ × ℤ), (4*s,2*s) ∈ F ∧
      (∀ z : ℤ × ℤ, 7*s ≤ z.1+z.2 → z.1+z.2 ≤ 7*s+2 →
        z.2 < z.1 → 2*z.1-z.2 ≤ 6*s+10 → z ∈ gen (3*2^m) → z ∈ F) ∧
      (∀ p ∈ F, p ∈ gen (3*2^m) ∧ p.2 < p.1 ∧
        let a := p.1-4*s
        let b := p.2-2*s
        0 ≤ b ∧ 0 ≤ 2*a+b ∧ 2*a-b ≤ 12 ∧ (13 ≤ b ∨ 0 < a ∨ 2*a+b = 0)) ∧
      F.card ≤ ((F ×ˢ F).filter fun e =>
        e.1.1+e.1.2 < e.2.1+e.2.2 ∧ e.2 ∈ nbrs e.1).card + 1

/-- One-way inclusion on a fixed sector of the terminal board. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    ∀ p : ℤ × ℤ, p ∈ gen (3*2^m) → p.2 < p.1 →
      let a := p.1-4*s
      let b := p.2-2*s
      0 ≤ b → 0 ≤ 2*a+b → 2*a-b ≤ 12 → (13 ≤ b ∨ 0 < a ∨ 2*a+b = 0) →
        p + (6*s,6*s) ∈ gen (7*2^m)

private lemma reverse {p q : ℤ × ℤ} (h : p ∈ nbrs q) : q ∈ nbrs p := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub p q]
  rcases (knight_mem _).mp h with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private lemma only {p q r : ℤ × ℤ} {t : ℕ}
    (hp : p ∈ gen (t+1) \ gen t) (hq : q ∈ nbrs p) (hr : r ∈ nbrs p)
    (aq : q ∈ gen t) (ar : r ∈ gen t) : q = r := by
  obtain ⟨z, hz⟩ := card_eq_one.mp (one_nbr hp)
  have a := mem_filter.mpr (And.intro hq aq)
  have b := mem_filter.mpr (And.intro hr ar)
  rw [hz, mem_singleton] at a b
  exact a.trans b.symm

/-- On a selected part of the closed half-plane, first appearances
give ranks with distinct values along edges and at most one neighbour
of smaller rank at each vertex. -/
lemma ranks {F : Finset (ℤ × ℤ)} {o : ℤ × ℤ} {A U : ℕ}
    (start : o ∈ gen A) (pos : 0 < A)
    (live : ∀ p ∈ F, p ∈ gen U) (right : ∀ p ∈ F, 3*(A:ℤ) ≤ p.1+p.2) :
    ∃ t : ℤ × ℤ → ℕ, (∀ p ∈ F, t o ≤ t p) ∧
      (∀ p ∈ F, ∀ q ∈ F, q ∈ nbrs p → t p ≠ t q) ∧
      ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, q ∈ nbrs p → r ∈ nbrs p →
        t q < t p → t r < t p → q = r := by
  classical
  let t (p : ℤ × ℤ) := if h : ∃ n, p ∈ gen n then Nat.find h else 0
  have lower {p : ℤ × ℤ} {n : ℕ} (h : p ∈ gen n) : t p ≤ n := by
    have h' : ∃ j, p ∈ gen j := ⟨n,h⟩
    simp only [t,dif_pos h']
    exact Nat.find_min' h' h
  have at_t (p : ℤ × ℤ) (hp : p ∈ F) : p ∈ gen (t p) := by
    have h : ∃ j, p ∈ gen j := ⟨U,live p hp⟩
    simp only [t,dif_pos h]
    exact Nat.find_spec h
  have min_t (p : ℤ × ℤ) (hp : p ∈ F) : A ≤ t p := by
    have := (speed _ _ (at_t p hp)).2.1
    have := right p hp
    omega
  have born (p : ℤ × ℤ) (hp : p ∈ F) : p ∈ gen (t p - 1 + 1) \ gen (t p - 1) := by
    have := min_t p hp
    rw [show t p - 1 + 1 = t p by omega]
    exact mem_sdiff.mpr ⟨at_t p hp,fun h => by have := lower h; omega⟩
  refine ⟨t,fun p hp => le_trans (lower start) (min_t p hp),?_,?_⟩
  · intro p hp q hq e he
    have a := birth_parity _ _ (born p hp)
    have b := birth_parity _ _ (born q hq)
    rw [he] at a
    rw [mem_nbrs'] at e
    rcases e with h|h|h|h|h|h|h|h <;> omega
  · intro p hp q hq r hr eq er lq lr
    exact only (born p hp) eq er (persists (by omega : t q ≤ t p-1) (at_t q hq))
      (persists (by omega : t r ≤ t p-1) (at_t r hr))

/-- Orient each edge by rank. The count gives a bijection from
edges to the vertices other than the root. -/
lemma complete {F : Finset (ℤ × ℤ)} {o : ℤ × ℤ}
    (root : o ∈ F) (t : ℤ × ℤ → ℕ)
    (least : ∀ p ∈ F, t o ≤ t p)
    (ties : ∀ p ∈ F, ∀ q ∈ F, q ∈ nbrs p → t p ≠ t q)
    (uniq : ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, q ∈ nbrs p → r ∈ nbrs p →
      t q < t p → t r < t p → q = r)
    (bound : F.card ≤ ((F ×ˢ F).filter fun e =>
      e.1.1+e.1.2 < e.2.1+e.2.2 ∧ e.2 ∈ nbrs e.1).card + 1) :
    ∀ p ∈ F, p ≠ o → ∃ q ∈ F, q ∈ nbrs p ∧ t q < t p := by
  let E := (F ×ˢ F).filter fun e => e.1.1+e.1.2 < e.2.1+e.2.2 ∧ e.2 ∈ nbrs e.1
  let u (e : (ℤ × ℤ) × (ℤ × ℤ)) := if t e.1 < t e.2 then e.1 else e.2
  let v (e : (ℤ × ℤ) × (ℤ × ℤ)) := if t e.1 < t e.2 then e.2 else e.1
  have label : ∀ e ∈ E, u e ∈ F ∧ v e ∈ F ∧ u e ∈ nbrs (v e) ∧ t (u e) < t (v e) := by
    intro e he
    obtain ⟨h,_,edge⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp h
    have ne := ties _ a _ b edge
    by_cases l : t e.1 < t e.2
    · simp only [u,v,if_pos l]
      exact ⟨a,b,reverse edge,l⟩
    · simp only [u,v,if_neg l]
      exact ⟨b,a,edge,by omega⟩
  have inj : Set.InjOn v (↑E : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    intro e he f hf eq
    obtain ⟨a,b,c,d⟩ := label e he
    obtain ⟨a',_,c',d'⟩ := label f hf
    rw [← eq] at c' d'
    have eq' := uniq _ b _ a _ a' c c' d d'
    have le := (mem_filter.mp he).2.1
    have lf := (mem_filter.mp hf).2.1
    by_cases se : t e.1 < t e.2 <;> by_cases sf : t f.1 < t f.2 <;>
      simp only [u,v,se,sf,if_true,if_false] at eq eq'
    · exact Prod.ext eq' eq
    · rw [eq,eq'] at le
      omega
    · rw [eq,eq'] at le
      omega
    · exact Prod.ext eq eq'
  have sub : E.image v ⊆ F.erase o := by
    intro p h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,_,l⟩ := label e he
    exact mem_erase.mpr ⟨fun h => by have := least _ a; rw [h] at l; omega,b⟩
  have all : E.image v = F.erase o := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj, card_erase_of_mem root]
    change F.card ≤ E.card + 1 at bound
    omega
  intro p hp ne
  have h := mem_erase.mpr (And.intro ne hp)
  rw [← all] at h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  have hl := label e he
  exact ⟨u e,hl.1,hl.2.2⟩

/-- Appending a neighbour may cause an immediate reversal. In that
case end the path at the previous vertex instead. -/
private lemma extend {V : ℤ × ℤ → Prop} {o p q : ℤ × ℤ}
    (path : ∃ (n : ℕ) (f : ℕ → ℤ × ℤ), f 0 = o ∧ f n = p ∧
      (∀ i ≤ n, V (f i)) ∧ (∀ i < n, f (i+1) ∈ nbrs (f i)) ∧
      ∀ i, i+2 ≤ n → f (i+2) ≠ f i)
    (mem : V q) (e : q ∈ nbrs p) :
    ∃ (n : ℕ) (f : ℕ → ℤ × ℤ), f 0 = o ∧ f n = q ∧
      (∀ i ≤ n, V (f i)) ∧ (∀ i < n, f (i+1) ∈ nbrs (f i)) ∧
      ∀ i, i+2 ≤ n → f (i+2) ≠ f i := by
  obtain ⟨n,f,st,en,m,a,b⟩ := path
  by_cases back : 0 < n ∧ q = f (n-1)
  · exact ⟨n-1,f,st,back.2.symm,fun i hi => m i (by omega),
      fun i hi => a i (by omega),fun i hi => b i (by omega)⟩
  let g (i : ℕ) := if i ≤ n then f i else q
  have g1 {i : ℕ} (h : i ≤ n) : g i = f i := if_pos h
  have g2 : g (n+1) = q := if_neg (by omega)
  refine ⟨n+1,g,(g1 (Nat.zero_le _)).trans st,g2,?_,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ n
    · rw [g1 h]
      exact m i h
    · rwa [show i = n+1 by omega,g2]
  · intro i hi
    by_cases h : i < n
    · rw [g1 (by omega : i+1 ≤ n),g1 (by omega : i ≤ n)]
      exact a i h
    · rwa [show i = n by omega,g2,g1 le_rfl,en]
  · intro i hi
    rw [g1 (by omega : i ≤ n)]
    by_cases h : i+2 ≤ n
    · rw [g1 h]
      exact b i h
    · rw [show i+2 = n+1 by omega,g2,show i = n-1 by omega]
      exact fun he => back ⟨by omega,he⟩

lemma from_count {F : Finset (ℤ × ℤ)} {o : ℤ × ℤ} {A U : ℕ}
    (start : o ∈ gen A) (pos : 0 < A) (root : o ∈ F)
    (live : ∀ p ∈ F, p ∈ gen U) (right : ∀ p ∈ F, 3*(A:ℤ) ≤ p.1+p.2)
    (bound : F.card ≤ ((F ×ˢ F).filter fun e =>
      e.1.1+e.1.2 < e.2.1+e.2.2 ∧ e.2 ∈ nbrs e.1).card + 1)
    (z : ℤ × ℤ) (hz : z ∈ F) :
    ∃ (n : ℕ) (p : ℕ → ℤ × ℤ), p 0 = o ∧ p n = z ∧
      (∀ i ≤ n, p i ∈ F) ∧ (∀ i < n, p (i+1) ∈ nbrs (p i)) ∧
      ∀ i, i+2 ≤ n → p (i+2) ≠ p i := by
  obtain ⟨t,h1,h2,h3⟩ := ranks start pos live right
  have prev := complete root t h1 h2 h3 bound
  induction z using WellFounded.induction (measure t).wf with
  | h z ih =>
    by_cases h : z = o
    · exact ⟨0,fun _ => o,rfl,h.symm,fun _ _ => root,by intros; omega,by intros; omega⟩
    obtain ⟨q,hq,edge,l⟩ := prev z hz h
    exact extend (V := fun p => p ∈ F) (ih q l hq) hz (reverse edge)

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro mask transfer m hm s v z l r diag top hit
  obtain ⟨F,root,cover,inside,bound⟩ := mask m hm
  have hz := cover z l r diag top hit
  have live : ∀ p ∈ F, p ∈ gen (3*2^m) := fun p hp => (inside p hp).1
  have right : ∀ p ∈ F, 6*s ≤ p.1+p.2 := by
    intro p hp
    obtain ⟨_,_,hb,le,_,_⟩ := inside p hp
    dsimp only [s]
    omega
  have rangeBound : ∀ p ∈ F, 3*((2*2^m:ℕ):ℤ) ≤ p.1+p.2 := by
    intro p hp
    have h := right p hp
    push_cast
    dsimp only [s] at h
    omega
  obtain ⟨n,p,st,en,mem,edge,turn⟩ :=
    from_count (tips m).1 (by positivity) root live rangeBound bound z hz
  refine ⟨n,p,st,en,?_,edge,turn⟩
  intro i hi
  have h := mem i hi
  obtain ⟨a,b,c,d,e,f⟩ := inside (p i) h
  exact ⟨right _ h,a,transfer m hm (p i) a b c d e f⟩

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
