import OMAReductions.R_santa_claus_config_lp_gap_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

/-!
Reduction of santa-claus-config-lp-gap.R1.H2. Credit: @iKzN.

H1 replaces a group with d players and d-1 private valuable items.
It preserves the threshold and loads, and extracts a coloring from
every allocation. The group model also appears in the public notes
by @Harry-Jing on santa-claus-config-lp-gap.

H2 asks for a finite obstruction using only positive integer light
values and colorings of the gifts. At the least bad dyadic depth,
even a resampling with repetition cannot halve the number of options
and preserve the load bound. Minimal rows at h = 1 are triples.
We can fill every load exactly by using d copies and auxiliary
groups with two private gifts of weight h. In the case of four triples
we retain ten different minimal deficiencies with distinct groups
within each. Each contains a three-row part whose removal loses five
gifts. These parts are pairwise disjoint, and the ten sets of five
lost gifts are pairwise disjoint as well.

The implication below constructs both the multiplicities and the
bounded-list certificate of the parent step. The prices certify lists
of every length by a strictly positive scalar product.
-/

namespace OMA.R_santa_claus_config_lp_gap_R1_H2_R1
open Finset

/-- Linear-size realization of a choice table by ordinary additive players. -/
def H1 : Prop :=
  ∀ (m n d T : ℕ) (u : Fin n → ℕ) (C : Fin m → Fin d → Finset (Fin n)),
    0 < m → 0 < d → (∀ i b, T ≤ ∑ j ∈ C i b, u j) →
    (∀ j, (∑ i, #{b | j ∈ C i b}) ≤ d) →
    ∃ (M N : ℕ) (v : Fin N → ℕ) (B : Fin M → Fin d → Finset (Fin N)),
      M = m*d ∧ N = n+m*(d-1) ∧ (∀ p b, T ≤ ∑ j ∈ B p b, v j) ∧
      (∀ j, (∑ p, #{b | j ∈ B p b}) ≤ d) ∧
      ∀ A : Fin M → Finset (Fin N), (∀ p, A p ⊆ univ.biUnion (B p)) →
        (∀ p q, p ≠ q → Disjoint (A p) (A q)) →
        ∃ f : Fin n → Fin m, ∀ i, ∃ p b,
          (∑ j ∈ A p, v j) ≤ ∑ j ∈ (C i b).filter (fun j => f j = i), u j

/-- A minimal-row dyadic table obstructing all gift colorings.
The half-size resampling maps need not be injective. -/
def H2 : Prop :=
  ∃ (m n k h : ℕ) (u : Fin n → ℕ) (C : Fin m → Fin (2^(k+2)) → Finset (Fin n)),
    0 < m ∧ 0 < h ∧ (∀ j, 1 ≤ u j ∧ u j ≤ h) ∧
    (∀ i b, 2*h+1 ≤ ∑ j ∈ C i b, u j) ∧
    (∀ i b, ∀ z ∈ C i b, (∑ j ∈ (C i b).erase z, u j) ≤ 2*h) ∧
    (∀ j, (∑ i, #{b | j ∈ C i b}) = 2^(k+2)) ∧
    (∀ f : Fin n → Fin m, ∃ i, ∀ b,
      (∑ j ∈ (C i b).filter (fun j => f j = i), u j) ≤ h) ∧
    (∀ r : Fin m → Fin (2^(k+1)) → Fin (2^(k+2)),
      ∃ j, 2^(k+1) < ∑ i, #{b | j ∈ C i (r i b)}) ∧
    (k = 0 → h = 1 → 25 ≤ m ∧ n = 3*m ∧
      (m ≤ 27 → ∃ i l, i ≠ l ∧ ∃ b c, 2 ≤ #(C i b ∩ C l c)) ∧
      let X := Fin m × Fin (2^(k+2))
      let R := fun x : X => C x.1 x.2
      ∃ (D : Finset (Finset X)) (E : Finset X → Finset X), 10 ≤ #D ∧
        (∀ s ∈ D, #s = 3 ∧ 6 ≤ #(s.biUnion R) ∧ s ⊆ E s ∧
          Set.InjOn (Prod.fst : X → Fin m) (E s) ∧
          (#((E s).biUnion R) < 2*#(E s) ∧ ∀ t ⊂ E s, 2*#t ≤ #(t.biUnion R)) ∧
          5 ≤ #(E s) ∧ 3*#(E s)+10 ≤ m ∧ #(s.biUnion R \ (E s \ s).biUnion R) = 5) ∧
        ∀ s ∈ D, ∀ t ∈ D, s ≠ t → E s ≠ E t ∧ Disjoint s t ∧
          Disjoint (s.biUnion R \ (E s \ s).biUnion R) (t.biUnion R \ (E t \ t).biUnion R))

theorem noTrade {n : ℕ} (D : Finset (Fin n → ℤ)) (w : Fin n → ℕ)
    (pos : ∀ a ∈ D, 0 < ∑ j, a j * (w j : ℤ))
    (L : List (Fin n → ℤ)) (ne : L ≠ []) (hs : ∀ a ∈ L, a ∈ D) :
    ∃ j, 0 < L.sum j := by
  have add (l : List (Fin n → ℤ)) (hl : ∀ a ∈ l, a ∈ D) (hne : l ≠ []) :
      0 < ∑ j, l.sum j * (w j : ℤ) := by
    induction l with
    | nil => exact (hne rfl).elim
    | cons a l ih =>
      have h := pos a (hl a (by simp))
      by_cases e : l = []
      · simpa [e] using h
      simp only [List.sum_cons,Pi.add_apply,add_mul,sum_add_distrib]
      exact add_pos h (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) e)
  by_contra! no
  exact (add L hs ne).not_ge (sum_nonpos fun j _ =>
    mul_nonpos_of_nonpos_of_nonneg (no j) (Int.natCast_nonneg _))

theorem main : H1 → H2 → OMA.R_santa_claus_config_lp_gap_R1.H2 := by
  classical
  rintro lift ⟨m,n,k,h,u,C,hm,_,_,hi,_,cap,blocked,_,_⟩
  let d := 2^(k+2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,N,v,B,me,_,cost,load,readout⟩ := lift m n d (2*h+1) u C hm hd hi (fun j => (cap j).le)
  have mp : 0 < M := me.symm ▸ Nat.mul_pos hm hd
  have den : d ≤ 3 ^ (2 ^ (N + (M + M)) - 1) := by
    have le : d ≤ M := me.symm ▸ Nat.le_mul_of_pos_left d hm
    have a := Nat.lt_two_pow_self (n:=N + (M + M))
    have b := Nat.lt_pow_self (a:=3) (n:=2 ^ (N + (M + M)) - 1) (by decide)
    omega
  let c (p : Fin M) (X : Finset (Fin N)) := #{b | B p b = X}
  have gather (p : Fin M) (S : Finset (Finset (Fin N))) :
      (∑ X ∈ S, c p X) = #{b | B p b ∈ S} := by
    unfold c
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by simp [sum_ite_eq]
  have present (p : Fin M) (X : Finset (Fin N)) (pos : 0 < c p X) :
      ∃ b, B p b = X := by
    obtain ⟨b,hb⟩ := card_pos.mp pos
    exact ⟨b,(mem_filter.mp hb).2⟩
  let row (p : Finset (Fin N) × Finset (Fin N)) (j : Fin N) : ℤ :=
    (if j ∈ p.1 then 1 else 0) - (if j ∈ p.2 then 2 else 0)
  let pairs := univ.filter (fun p : Finset (Fin N) × Finset (Fin N) =>
    2*h+1 ≤ (∑ j ∈ p.1, v j) ∧ (∑ j ∈ p.2, v j) ≤ h)
  let D := pairs.image row
  refine ⟨M,N,d,fun p => univ.biUnion (B p),c,D,mp,hd,den,?_,?_,?_,?_,?_,?_⟩
  · intro p X pos
    obtain ⟨b,rfl⟩ := present p X pos
    exact fun j hj => mem_biUnion.mpr ⟨b,mem_univ _,hj⟩
  · intro p
    rw [gather]
    simp
  · intro j
    simp_rw [gather]
    simpa using load j
  · intro a ha j
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    unfold row
    split_ifs <;> decide
  · intro A sub dj
    obtain ⟨f,link⟩ := readout A sub dj
    obtain ⟨i,low⟩ := blocked f
    obtain ⟨p,b,le⟩ := link i
    refine ⟨p,fun q X pos => ?_⟩
    obtain ⟨a,rfl⟩ := present q X pos
    exact mem_image.mpr ⟨(B q a,A p),mem_filter.mpr ⟨mem_univ _,cost q a,le.trans (low b)⟩,rfl⟩
  intro L ne _ allD
  refine noTrade D v ?_ L ne allD
  intro a ha
  obtain ⟨⟨X,Y⟩,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨good,bad⟩ := (mem_filter.mp hp).2
  have strict : 2 * (∑ j ∈ Y, v j) < ∑ j ∈ X, v j := by
    change 2*h+1 ≤ ∑ j ∈ X, v j at good
    change (∑ j ∈ Y, v j) ≤ h at bad
    omega
  have eq : (∑ j, row (X,Y) j * (v j : ℤ)) =
      (∑ j ∈ X, (v j : ℤ)) - 2 * ∑ j ∈ Y, (v j : ℤ) := by
    simp only [row,sub_mul,sum_sub_distrib]
    simp [ite_mul,sum_ite_mem,mul_sum]
  rw [eq]
  exact sub_pos.mpr (by exact_mod_cast strict)

end OMA.R_santa_claus_config_lp_gap_R1_H2_R1
