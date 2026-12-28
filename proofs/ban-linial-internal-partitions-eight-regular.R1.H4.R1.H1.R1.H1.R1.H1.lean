import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Order nineteen, the edge count and the choice of a first level

This file adapts the order-twenty proof in the same repository (Apache-2.0).
Source of the level, root, canonical labelling and board lemmas and of the
initial decision tree, including the bound on roots in a tight thirteen-set
https://github.com/lefttosolve2/open-math-agents/blob/a546333a38c2740d46e6b52823b9a8d55faab060/proofs/ban-linial-internal-partitions-eight-regular.R1.H4.R1.H1.R1.H2.lean
The source commit records the original contributor of that file.

The order-nineteen argument starts at outside19. If a tight ten-set has 24
edges, the outside of its tight twelve-set J has seven vertices and 14 edges.
Adding four common low neighbours of two adjacent sixes, then the two sixes,
would give four low vertices in a tight thirteen-set. This bounds the incidence
degrees and forces four fives and eight sixes in J.

The remaining local cases reuse the canonical branching order from the cited
proof. The terminal tests and the corresponding certificates are changed.
At order nineteen, a six-set spans at most eleven edges. At equality its
complement is a tight thirteen-set, so at most two outside vertices have three
neighbours in the six-set. This test finishes the argument entirely inside J.
The proof concludes by choosing a first level with the required preference.
-/

namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def inside (S : Finset V) (x : V) : ℕ := ∑ y ∈ S, if G.Adj x y then 1 else 0
def cut (S : Finset V) : ℕ := ∑ x ∈ S, inside G Sᶜ x
def twice (S : Finset V) : ℕ := ∑ x ∈ S, inside G S x
def Core (S : Finset V) : Prop := S.Nonempty ∧ ∀ x ∈ S, 4 ≤ inside G S x
def Eight : Prop := ∀ x, inside G univ x = 8

lemma inside_type (x : V) (S : Finset V) :
    Nat.card {y : V // G.Adj x y ∧ y ∈ S} = inside G S x := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, inside, sum_boole]
  congr 1
  ext
  simp [and_comm]

lemma eight_of_card (h : ∀ x, Nat.card {y : V // G.Adj x y} = 8) : Eight G := by
  intro x
  rw [← inside_type]
  simpa using h x

lemma inside_add (h : Eight G) (x : V) (S : Finset V) :
    inside G S x + inside G Sᶜ x = 8 :=
  (sum_add_sum_compl S (fun y => if G.Adj x y then 1 else 0)).trans (h x)

lemma cut_symm (S : Finset V) : cut G Sᶜ = cut G S := by
  unfold cut inside
  rw [compl_compl, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma degree_count (h : Eight G) (S : Finset V) : twice G S + cut G S = 8 * S.card := by
  unfold twice cut
  rw [← sum_add_distrib]
  simp [inside_add G h, mul_comm]

lemma twice_insert {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (hx : x ∉ S) :
    twice G (insert x S) = twice G S + 2 * inside G S x := by
  unfold twice inside
  rw [sum_insert hx, sum_insert hx]
  simp only [G.loopless.irrefl, ↓reduceIte, zero_add]
  have hs : ∀ z ∈ S, (∑ y ∈ insert x S, if G.Adj z y then (1:ℕ) else 0) =
      (if G.Adj x z then 1 else 0) + ∑ y ∈ S, if G.Adj z y then 1 else 0 := by
    intro z _
    simp only [sum_insert hx, G.adj_comm z x]
  rw [sum_congr rfl hs, sum_add_distrib]
  omega

lemma cut_drop (h : Eight G) {S : Finset V} {x : V} (hx : x ∈ S)
    (hx' : inside G S x < 4) : cut G (S.erase x) + 2 ≤ cut G S := by
  have e := twice_insert G (notMem_erase x S)
  have d : inside G S x = inside G (S.erase x) x := by
    conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
    simp [inside]
  rw [insert_erase hx] at e
  have a := degree_count G h S
  have b := degree_count G h (S.erase x)
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
  omega

lemma two_cores_internal (h : Eight G) {S : Finset V} (hS : Core G S)
    (hT : Core G Sᶜ) : ∃ part : V → Bool, IsInternal G part := by
  refine ⟨fun x => decide (x ∈ S), ?_, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := hT.1
    exact ⟨x, by simp [mem_compl.mp hx]⟩
  · obtain ⟨x,hx⟩ := hS.1
    exact ⟨x, by simp [hx]⟩
  · intro x
    have a := inside_add G h x S
    by_cases hx : x ∈ S
    · have b := hS.2 x hx
      have e : inside G Sᶜ x ≤ inside G S x := by omega
      rw [← inside_type, ← inside_type] at e
      simpa [hx] using e
    · have b := hT.2 x (mem_compl.mpr hx)
      have e : inside G S x ≤ inside G Sᶜ x := by omega
      rw [← inside_type, ← inside_type] at e
      simpa [hx] using e

/-- A symmetric family preserved by moving an unhappy vertex contains
a partition into two cores, provided it never admits an empty side. -/
lemma stable_family (h : Eight G) (P : Finset V → Prop)
    (existsP : ∃ S, P S) (swap : ∀ S, P S → P Sᶜ)
    (large : ∀ S, P S → S.Nonempty)
    (step : ∀ S, P S → ∀ x ∈ S, inside G S x < 4 → P (S.erase x)) :
    ∃ part : V → Bool, IsInternal G part := by
  obtain ⟨X, hX⟩ := existsP
  obtain ⟨S, hS, hm⟩ := exists_min_image (univ.filter P) (cut G)
    ⟨X, mem_filter.mpr ⟨mem_univ _, hX⟩⟩
  have hp := (mem_filter.mp hS).2
  have aux : ∀ A, P A → cut G A = cut G S → Core G A := by
    intro A ha ea
    refine ⟨large A ha, fun x hx => ?_⟩
    by_contra! bad
    have e := cut_drop G h hx bad
    have le := hm (A.erase x) (mem_filter.mpr ⟨mem_univ _, step A ha x hx bad⟩)
    omega
  exact two_cores_internal G h (aux S hp rfl) (aux Sᶜ (swap S hp) (cut_symm G S))

def Strong (S : Finset V) : Prop := ∃ U ⊆ S, Core G U
def Weak (S : Finset V) : Prop := ¬ Strong G S

lemma strong_mono {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hs : Strong G S) (hst : S ⊆ T) : Strong G T := by
  obtain ⟨U,hu,h⟩ := hs
  exact ⟨U, Subset.trans hu hst, h⟩

lemma inside_mono {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hst : S ⊆ T) (x : V) :
    inside G S x ≤ inside G T x := by
  simp only [inside, sum_boole, Nat.cast_id]
  exact card_le_card (filter_subset_filter _ hst)

lemma disjoint_cores (h : Eight G) {A : Finset V}
    (hA : Strong G A) (hB : Strong G Aᶜ) :
    ∃ part : V → Bool, IsInternal G part := by
  apply stable_family G h (fun S => Strong G S ∧ Strong G Sᶜ)
  · exact ⟨A,hA,hB⟩
  · intro S hs
    exact ⟨hs.2, by rw [compl_compl]; exact hs.1⟩
  · intro S hs
    obtain ⟨U,hu,⟨x,hx⟩,_⟩ := hs.1
    exact ⟨x,hu hx⟩
  · intro S hs x hx bad
    obtain ⟨U,hu,hc⟩ := hs.1
    have out : x ∉ U := fun h' => bad.not_ge ((hc.2 x h').trans (inside_mono G hu x))
    refine ⟨⟨U,?_,hc⟩,strong_mono G hs.2 ?_⟩
    · intro z hz
      exact mem_erase.mpr ⟨fun e => out (e ▸ hz), hu hz⟩
    · intro z hz
      exact mem_compl.mpr fun h' => mem_compl.mp hz (mem_erase.mp h').2

lemma twice_even {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ∃ k : ℕ, twice G S = 2*k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [twice]⟩
  | @insert x S hx ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + inside G S x, by rw [twice_insert G hx, hk, Nat.mul_add]⟩

lemma weak_point {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (h : Weak G S) (hs : S.Nonempty) :
    ∃ x ∈ S, inside G S x < 4 := by
  by_contra! bad
  exact h ⟨S,Subset.rfl,hs,bad⟩

lemma twice_cap {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : twice G S ≤ S.card * (S.card - 1) := by
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  have e : inside G S x = inside G (S.erase x) x := by
    conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
    simp [inside]
  rw [e, inside, sum_boole, Nat.cast_id]
  apply le_trans (card_filter_le _ _)
  rw [card_erase_of_mem hx]

lemma weak_cap {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (h : Weak G S) (hs : 3 ≤ S.card) :
    twice G S + 12 ≤ 6 * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.card = 3
    · have := twice_cap G S
      rw [he] at this
      omega
    obtain ⟨x,hx,hx'⟩ := weak_point G h (card_pos.mp (by omega))
    have hw : Weak G (S.erase x) := fun he' => h (strong_mono G he' (erase_subset _ _))
    have hk := card_erase_of_mem hx
    have hi := ih (S.erase x) (erase_ssubset hx) hw (by omega)
    have e := twice_insert G (notMem_erase x S)
    rw [insert_erase hx] at e
    have hm := inside_mono G (erase_subset x S) x
    omega

lemma core_cap (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (S : Finset V) (hs : Strong G S) (hc : 3 ≤ Sᶜ.card) :
    twice G S + 2 * Fintype.card V + 12 ≤ 10 * S.card := by
  have w : Weak G Sᶜ := fun h' => hn (disjoint_cores G h hs h')
  have h₁ := weak_cap G Sᶜ w hc
  have h₂ := degree_count G h S
  have h₃ := degree_count G h Sᶜ
  rw [cut_symm] at h₃
  rw [card_compl] at h₁ h₃ hc
  omega

def Densest (S : Finset V) : Prop := ∀ T : Finset V, T.card = S.card → twice G T ≤ twice G S

lemma inside_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (hx : x ∈ S) (y : V) :
    inside G S y = (if G.Adj x y then 1 else 0) + inside G (S.erase x) y := by
  conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
  simp only [G.adj_comm y x,inside]

lemma strong_weak (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hs : Core G S) : Weak G Sᶜ :=
  fun e => hn (disjoint_cores G h ⟨S,Subset.rfl,hs⟩ e)

lemma low_triangle (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A U : Finset V} (hm : Densest G A) (ha : 8 ≤ A.card)
    (hb : A.card ≤ Aᶜ.card + 1)
    (hu : U.card = A.card + 1) (he : twice G U = twice G A + 10)
    (hd : ∀ z ∈ U, 5 ≤ inside G U z)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hl : inside G U x = 5) (hr : inside G U y = 5) (hxy : G.Adj x y) :
    ∃ z ∈ U, inside G U z = 5 ∧ G.Adj x z ∧ G.Adj y z := by
  let R := (U.erase x).erase y
  have hy' : y ∈ U.erase x := mem_erase.mpr ⟨hxy.ne.symm, hy⟩
  have hc : R.card + 1 = A.card := by
    unfold R
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have e₁ := twice_insert G (notMem_erase x U)
  rw [insert_erase hx] at e₁
  have e₂ := twice_insert G (notMem_erase y (U.erase x))
  rw [insert_erase hy'] at e₂
  have d₁ := inside_erase G hx x
  have d₂ := inside_erase G hy' y
  have d₃ := inside_erase G hx y
  simp only [G.loopless.irrefl, hxy, ↓reduceIte] at d₁ d₂ d₃
  have er : twice G R + 8 = twice G A := by
    unfold R
    omega
  have hw : Weak G R := by
    intro hR
    have w' : Weak G Rᶜ := fun e => hn (disjoint_cores G h hR e)
    have c : Rᶜ.Nonempty := by
      rw [← card_pos, card_compl]
      rw [card_compl] at hb
      omega
    obtain ⟨v,hv,hdv⟩ := weak_point G w' c
    have e := mem_compl.mp hv
    have q := hm (insert v R) (by rw [card_insert_of_notMem e, hc])
    rw [twice_insert G e] at q
    have := inside_add G h v R
    omega
  obtain ⟨z,hz,hz'⟩ := weak_point G hw (card_pos.mp (by omega))
  have hzU := (mem_erase.mp (mem_erase.mp hz).2).2
  have h₁ := inside_erase G hx z
  have h₂ := inside_erase G hy' z
  have h₃ := hd z hzU
  unfold R at hz'
  refine ⟨z,hzU,?_⟩
  split at h₁ <;> split at h₂ <;> first | omega | exact ⟨by omega, by assumption, by assumption⟩

def Pivot (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ Strong G S ∧ Strong G (S.erase x)ᶜ

def Neutral (S : Finset V) : Prop := Weak G S ∧ Weak G Sᶜ

lemma full_strong {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : Eight G) (hn : 16 ≤ Fintype.card V) :
    Strong G univ := by
  exact ⟨univ, Subset.rfl, card_pos.mp (by rw [card_univ]; omega), fun x _ => by
    rw [h x]
    decide⟩

lemma weak_nonempty_compl (h : Eight G) (hn : 16 ≤ Fintype.card V)
    {S : Finset V} (hw : Weak G S) : Sᶜ.Nonempty := by
  by_contra bad
  have e : S = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => by
      by_contra a
      exact bad ⟨x, mem_compl.mpr a⟩⟩
  exact hw (e.symm ▸ full_strong G h hn)

lemma neutral_pivot (h : Eight G) (hn : 16 ≤ Fintype.card V)
    {T : Finset V} (ht : Neutral G T) :
    ∃ S x, Pivot G S x ∧ cut G S + 2 ≤ cut G T := by
  obtain ⟨X,hx,m⟩ := exists_min_image (univ.filter (Neutral G)) (cut G)
    ⟨T, mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have hX := (mem_filter.mp hx).2
  have le := m T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  have label : ∀ S, cut G S < cut G X → Strong G S ∨ Strong G Sᶜ := by
    intro S d
    by_contra! bad
    exact d.not_ge (m S (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have non : X.Nonempty := by
    simpa using weak_nonempty_compl G h hn hX.2
  obtain ⟨x,xx,dx⟩ := weak_point G hX.1 non
  obtain ⟨y,yy,dy⟩ := weak_point G hX.2 (weak_nonempty_compl G h hn hX.1)
  have ny := mem_compl.mp yy
  have d₁ := cut_drop G h xx (by omega)
  have d₂ := cut_drop G h yy (by omega)
  rw [cut_symm] at d₂
  have r := (label _ (show cut G (X.erase x) < cut G X by omega)).resolve_left
    (fun hs => hX.1 (strong_mono G hs (erase_subset _ _)))
  have q := (label _ (show cut G (Xᶜ.erase y) < cut G X by omega)).resolve_left
    (fun hs => hX.2 (strong_mono G hs (erase_subset _ _)))
  have e : (Xᶜ.erase y)ᶜ = insert y X := by ext z; simp
  rw [e] at q
  have d₃ : cut G (insert y X) + 2 ≤ cut G X := by rw [← e,cut_symm]; exact d₂
  have ex : x ∈ insert y X := mem_insert_of_mem xx
  have d₄ : cut G ((insert y X).erase x) ≤ cut G (insert y X) := by
    have de := inside_erase G (mem_insert_self y X) x
    rw [erase_insert ny] at de
    have bound : (if G.Adj y x then 1 else 0) ≤ (1:ℕ) := by split <;> decide
    have di := inside_mono G (erase_subset x (insert y X)) x
    have t := twice_insert G (notMem_erase x (insert y X))
    rw [insert_erase ex] at t
    have a := degree_count G h (insert y X)
    have b := degree_count G h ((insert y X).erase x)
    rw [card_erase_of_mem ex, card_insert_of_notMem ny] at b
    rw [card_insert_of_notMem ny] at a
    omega
  rcases label _ (show cut G ((insert y X).erase x) < cut G X by omega) with l | l
  · have ey : y ∈ (X.erase x)ᶜ := mem_compl.mpr fun hy => ny (mem_erase.mp hy).2
    have same : ((X.erase x)ᶜ.erase y)ᶜ = (insert y X).erase x := by
      have ne : y ≠ x := fun a => ny (a.symm ▸ xx)
      ext z
      simp
      grind
    exact ⟨_,_,⟨ey,r,by rw [same]; exact l⟩, by rw [cut_symm]; omega⟩
  · exact ⟨_,_,⟨ex,q,l⟩,by omega⟩

lemma pivot_reverse {S : Finset V} {x : V} (p : Pivot G S x) :
    Pivot G (S.erase x)ᶜ x := by
  have e : ((S.erase x)ᶜ.erase x)ᶜ = S := by
    ext y
    have hx := p.1
    simp
    grind
  exact ⟨mem_compl.mpr (notMem_erase _ _), p.2.2, by rw [e]; exact p.2.1⟩

lemma strong_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hs : Strong G S) {x : V}
    (bad : inside G S x < 4) : Strong G (S.erase x) := by
  obtain ⟨U,hu,hc⟩ := hs
  have out : x ∉ U := fun h' => bad.not_ge ((hc.2 x h').trans (inside_mono G hu x))
  refine ⟨U,?_,hc⟩
  intro z hz
  exact mem_erase.mpr ⟨fun e => out (e ▸ hz),hu hz⟩

lemma pivot_lower (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : Pivot G S x) : 4 ≤ inside G S x := by
  by_contra! bad
  exact hn (disjoint_cores G h (strong_erase G p.2.1 bad) p.2.2)

lemma pivot_tight (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : Pivot G S x) :
    inside G S x = 4 ∧ cut G (S.erase x) = cut G S := by
  have a := pivot_lower G h hn p
  have b := pivot_lower G h hn (pivot_reverse G p)
  have c := inside_add G h x (S.erase x)
  have d := inside_erase G p.1 x
  simp at d
  have t := twice_insert G (notMem_erase x S)
  rw [insert_erase p.1] at t
  have e := degree_count G h S
  have f := degree_count G h (S.erase x)
  rw [card_erase_of_mem p.1] at f
  have := card_pos.mpr (show S.Nonempty from ⟨x,p.1⟩)
  omega

def MinPivot (S : Finset V) (x : V) : Prop :=
  Pivot G S x ∧ ∀ T y, Pivot G T y → cut G S ≤ cut G T

def FirstPivot (S : Finset V) (x : V) : Prop :=
  MinPivot G S x ∧ ∀ T y, MinPivot G T y → S.card ≤ T.card

lemma min_reverse (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : MinPivot G S x) : MinPivot G (S.erase x)ᶜ x := by
  refine ⟨pivot_reverse G p.1, ?_⟩
  rw [cut_symm,(pivot_tight G h hn p.1).2]
  exact p.2

lemma min_core (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : MinPivot G S x) : Core G S := by
  refine ⟨⟨x,p.1.1⟩,fun y hy => ?_⟩
  by_contra! bad
  have ne : x ≠ y := by
    intro eq
    subst y
    exact bad.not_ge (pivot_lower G h hn p.1)
  have st := strong_erase G p.1.2.1 bad
  have o : (S.erase x)ᶜ ⊆ ((S.erase y).erase x)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    intro a
    obtain ⟨n,b⟩ := mem_erase.mp a
    exact mem_compl.mp hz (mem_erase.mpr ⟨n,(mem_erase.mp b).2⟩)
  have le := p.2 _ x ⟨mem_erase.mpr ⟨ne,p.1.1⟩,st,strong_mono G p.1.2.2 o⟩
  have := cut_drop G h hy bad
  omega

lemma first_tight (h : Eight G)
    (n : 16 ≤ Fintype.card V) {S : Finset V} {x : V} (p : FirstPivot G S x)
    {y : V} (hy : y ∈ S) (dt : inside G S y = 4) : MinPivot G S y := by
  refine ⟨⟨hy,p.1.1.2.1,?_⟩,p.1.2⟩
  have same : cut G (S.erase y) = cut G S := by
    have a := degree_count G h S
    have b := degree_count G h (S.erase y)
    rw [card_erase_of_mem hy] at b
    have t := twice_insert G (notMem_erase y S)
    rw [insert_erase hy] at t
    have d := inside_erase G hy y
    simp at d
    have := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
    omega
  by_contra out
  have st : Strong G (S.erase y) := by
    by_contra bad
    obtain ⟨T,z,pz,d⟩ := neutral_pivot G h n (show Neutral G (S.erase y) from ⟨bad,out⟩)
    have := p.1.2 _ _ pz
    omega
  have ne : x ≠ y := by
    intro eq
    subst y
    exact out p.1.1.2.2
  have o : (S.erase x)ᶜ ⊆ ((S.erase y).erase x)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    intro a
    obtain ⟨u,b⟩ := mem_erase.mp a
    exact mem_compl.mp hz (mem_erase.mpr ⟨u,(mem_erase.mp b).2⟩)
  have p' : MinPivot G (S.erase y) x :=
    ⟨⟨mem_erase.mpr ⟨ne,p.1.1.1⟩,st,strong_mono G p.1.1.2.2 o⟩, by rw [same]; exact p.1.2⟩
  have le := p.2 _ _ p'
  rw [card_erase_of_mem hy] at le
  have := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
  omega

lemma first_size (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : FirstPivot G S x) : 2*S.card ≤ Fintype.card V + 1 := by
  have le := p.2 _ _ (min_reverse G h hn p.1)
  rw [card_compl, card_erase_of_mem p.1.1.1] at le
  omega

lemma pivot_contact (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} {x : V} (p : MinPivot G S x)
    {y : V} (hy : y ∈ Sᶜ) (dy : inside G Sᶜ y < 4) :
    G.Adj x y ∧ inside G Sᶜ y = 3 := by
  have sub : y ∈ (S.erase x)ᶜ := mem_compl.mpr fun h' => mem_compl.mp hy (mem_erase.mp h').2
  have c := min_core G h hn (min_reverse G h hn p)
  have e := c.2 y sub
  have d := inside_erase G (mem_compl.mpr (notMem_erase x S) : x ∈ (S.erase x)ᶜ) y
  have er : (S.erase x)ᶜ.erase x = Sᶜ := by
    ext z
    have hx := p.1.1
    simp
    grind
  rw [er] at d
  split at d
  · exact ⟨by assumption, by omega⟩
  · omega

lemma pivot_triangle (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {S : Finset V} {x : V} (p : FirstPivot G S x) :
    ∃ y ∈ Sᶜ, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y ∧
      inside G (insert y S) x = 5 ∧ inside G (insert y S) y = 5 ∧
      inside G (insert y S) z = 5 ∧ ∀ t ∈ insert y S, 5 ≤ inside G (insert y S) t := by
  have co := min_core G h hn p.1
  have sz := first_size G h hn p
  have ne : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  obtain ⟨y,hy,dy⟩ := weak_point G (strong_weak G h hn co) ne
  have ny := mem_compl.mp hy
  have hw : Weak G (S.erase x) := fun a => hn (disjoint_cores G h a p.1.1.2.2)
  have ex : (S.erase x).Nonempty := by
    by_contra bad
    have d := (pivot_tight G h hn p.1.1).1
    have e := inside_erase G p.1.1.1 x
    rw [d,not_nonempty_iff_eq_empty.mp bad] at e
    simp [inside] at e
  obtain ⟨z,hz,dz⟩ := weak_point G hw ex
  have zs := (mem_erase.mp hz).2
  have zc := co.2 z zs
  have ze := inside_erase G p.1.1.1 z
  have xz : G.Adj x z := by
    by_contra a
    simp [a] at ze
    omega
  rw [if_pos xz] at ze
  have zp := first_tight G h n p zs (by omega)
  obtain ⟨xy,d₁⟩ := pivot_contact G h hn p.1 hy dy
  have zy := (pivot_contact G h hn zp hy dy).1
  have more : ∀ t, inside G (insert y S) t = (if G.Adj y t then 1 else 0) + inside G S t := by
    intro t
    have e := inside_erase G (mem_insert_self y S) t
    rwa [erase_insert ny] at e
  have ey : inside G (insert y S) y = 5 := by
    have a := inside_add G h y S
    simp only [more, SimpleGraph.irrefl, if_false]
    omega
  refine ⟨y,hy,z,zs,xy,xz,zy,?_,ey,?_,?_⟩
  · rw [more, if_pos xy.symm, (pivot_tight G h hn p.1.1).1]
  · rw [more, if_pos zy.symm,(pivot_tight G h hn zp.1).1]
  · intro t ht
    rcases mem_insert.mp ht with rfl | ts
    · exact ey.ge
    have tc := co.2 t ts
    by_cases a : inside G S t = 4
    · have ty := (pivot_contact G h hn (first_tight G h n p ts a) hy dy).1
      rw [more, if_pos ty.symm, a]
    · have := inside_mono G (subset_insert y S) t
      omega

lemma complete_links {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (adj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∀ x ∈ X, inside G Y x = Y.card := by
  intro x hx
  have a : Y.filter (fun y => G.Adj x y) = Y := by ext y; simp; exact fun hy => adj x hx y hy
  rw [inside, sum_boole, Nat.cast_id,a]

lemma no_four_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V)
    {X Y : Finset V} (hx : 4 ≤ X.card) (hy : 4 ≤ Y.card)
    (adj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) : False := by
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq hx
  obtain ⟨W,hw,cw⟩ := exists_subset_card_eq hy
  have a : ∀ x ∈ U, ∀ y ∈ W, G.Adj x y :=
    fun x u y w => adj x (hu u) y (hw w)
  have b : ∀ y ∈ W, ∀ x ∈ U, G.Adj y x := fun y w x u => (a x u y w).symm
  have dis : Disjoint U W := disjoint_left.mpr fun x u w => (a x u x w).ne rfl
  have sz : (U ∪ W).card = 8 := by rw [card_union_of_disjoint dis,cu,cw]
  have co : Core G (U ∪ W) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro x hx'
    rcases mem_union.mp hx' with u|w
    · have := inside_mono G (show W ⊆ U ∪ W from fun _ h => mem_union.mpr (.inr h)) x
      rw [complete_links G a x u,cw] at this
      exact this
    · have := inside_mono G (show U ⊆ U ∪ W from fun _ h => mem_union.mpr (.inl h)) x
      rw [complete_links G b x w,cu] at this
      exact this
  have bd := core_cap G h hn (U ∪ W) ⟨_,Subset.rfl,co⟩ (by rw [card_compl]; omega)
  have lo := sum_le_sum co.2
  rw [sum_const,smul_eq_mul,sz] at lo
  unfold twice at bd
  omega

lemma cross_sum {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, inside G T x = ∑ y ∈ T, inside G S y := by
  unfold inside
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma inside_split {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U S : Finset V} (hs : S ⊆ U) (x : V) :
    inside G U x = inside G (U \ S) x + inside G S x := by
  unfold inside
  rw [sum_sdiff hs]

lemma inside_card {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : inside G S x ≤ S.card := by
  rw [inside,sum_boole,Nat.cast_id]
  exact card_filter_le _ _

lemma inside_pos {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} :
    0 < inside G S x ↔ ∃ y ∈ S, G.Adj x y := by
  rw [inside,sum_boole,Nat.cast_id,card_pos]
  simp [Finset.Nonempty]

def roots (S : Finset V) : Finset V := S.filter fun x => inside G S x = 5

def links (S : Finset V) (x : V) : Finset V := S.filter (fun y => G.Adj x y)

section Arithmetic
end Arithmetic
lemma no_seven (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {K : Finset V} (le : K.card ≤ 7) (c : Core G K) : False := by
  have top := core_cap G h hn K ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have b := sum_le_sum c.2
  rw [sum_const,smul_eq_mul] at b
  unfold twice at top
  omega

lemma all_links {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (eq : inside G S x = S.card) :
    ∀ y ∈ S, G.Adj x y := by
  rw [inside,sum_boole,Nat.cast_id] at eq
  have e := eq_of_subset_of_card_le (filter_subset (fun y => G.Adj x y) S) eq.ge
  intro y hy
  rw [← e] at hy
  exact (mem_filter.mp hy).2

lemma two_in {W : Type} [DecidableEq W] {S : Finset W} (size : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, y ≠ x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx];omega)
  exact ⟨x,hx,y,(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩

lemma card_two_unique {W : Type} [DecidableEq W] {S : Finset W} (hc : S.card ≤ 2)
    {a b c : W} (ha : a ∈ S) (hb : b ∈ S) (hba : b ≠ a) (hc' : c ∈ S) (hca : c ≠ a) :
    b = c := by
  by_contra ne
  have be : b ∈ S.erase a := mem_erase.mpr ⟨hba,hb⟩
  have ce : c ∈ (S.erase a).erase b := mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr ⟨hca,hc'⟩⟩
  have lc := card_pos.mpr (show ((S.erase a).erase b).Nonempty from ⟨_,ce⟩)
  rw [card_erase_of_mem be,card_erase_of_mem ha] at lc
  omega

lemma two_cover {R L : Finset V} (cr : 2 ≤ R.card) (cl : L.card ≤ 2)
    (pair : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∃ z ∈ L, G.Adj r z ∧ G.Adj s z) :
    ∃ z ∈ L, ∀ r ∈ R, G.Adj r z := by
  obtain ⟨x,hx,y,hy,yx⟩ := two_in cr
  obtain ⟨a,ha,_⟩ := pair _ hy _ hx yx
  by_cases all : ∀ r ∈ R, G.Adj r a
  · exact ⟨a,ha,all⟩
  push Not at all
  obtain ⟨r,hr,ra⟩ := all
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (R.erase r).card by rw [card_erase_of_mem hr];omega)
  obtain ⟨sr,hs'⟩ := mem_erase.mp hs
  obtain ⟨b,hb,rb,_⟩ := pair _ hr _ hs' sr.symm
  have ba : b ≠ a := fun eq => ra (eq ▸ rb)
  refine ⟨b,hb,?_⟩
  intro t ht
  by_cases rt : r = t
  · exact rt ▸ rb
  obtain ⟨c,hc,rc,tc⟩ := pair _ hr _ ht rt
  have ca : c ≠ a := fun eq => ra (eq ▸ rc)
  rw [card_two_unique cl ha hb ba hc ca]
  exact tc

lemma inside_universal {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V}
    (a : ∀ r ∈ S, G.Adj r x) : inside G S x = S.card := by
  rw [inside,sum_boole,Nat.cast_id]
  congr 1
  ext y
  exact ⟨fun t => (mem_filter.mp t).1,fun hy => mem_filter.mpr ⟨hy,(a y hy).symm⟩⟩

lemma adjacent_unique {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x y z : V} (d : inside G S x ≤ 1)
    (hy : y ∈ S) (hz : z ∈ S) (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
  by_contra ne
  have e := inside_erase G hy x
  rw [if_pos xy.symm] at e
  have a := (inside_pos G).mpr (show ∃ v ∈ S.erase y, G.Adj x v from
    ⟨z,mem_erase.mpr ⟨Ne.symm ne,hz⟩,xz⟩)
  omega

lemma link_card {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : (links G S x).card = inside G S x := by
  rw [inside,sum_boole,Nat.cast_id]
  rfl

structure PairLayer (R B : Finset V) : Prop where
  roots : ∀ r ∈ R, inside G B r = 5
  pairs : ∀ x ∈ B, inside G B x + inside G R x = 6 →
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → G.Adj r x → G.Adj s x →
      ∃ y ∈ B, inside G B y + inside G R y = 6 ∧ G.Adj x y ∧ G.Adj r y ∧ G.Adj s y

lemma pair_mate {R B : Finset V} (p : PairLayer G R B) {x : V}
    (xb : x ∈ B) (light : inside G B x + inside G R x = 6)
    (many : 4 ≤ inside G R x) :
    ∃ y ∈ B, inside G B y + inside G R y = 6 ∧ G.Adj x y ∧
      ∀ r ∈ R, G.Adj r x → G.Adj r y := by
  let L := (links G B x).filter (fun y => inside G B y + inside G R y = 6)
  have c : L.card ≤ 2 := by
    have d : L.card ≤ (links G B x).card := card_filter_le _ _
    rw [link_card] at d
    omega
  have ht : 2 ≤ (links G R x).card := by rw [link_card];omega
  have pair : ∀ r ∈ links G R x, ∀ s ∈ links G R x, r ≠ s →
      ∃ z ∈ L, G.Adj r z ∧ G.Adj s z := by
    intro r hr s hs ne
    obtain ⟨yr,rx⟩ := mem_filter.mp hr
    obtain ⟨ys,sx⟩ := mem_filter.mp hs
    obtain ⟨y,hy,d,xy,ry,sy⟩ := p.pairs x xb light r yr s ys ne rx.symm sx.symm
    exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,xy⟩,d⟩,ry,sy⟩
  obtain ⟨y,hy,d⟩ := two_cover G ht c pair
  obtain ⟨yn,dy⟩ := mem_filter.mp hy
  obtain ⟨yb,xy⟩ := mem_filter.mp yn
  exact ⟨y,yb,dy,xy,fun r hr rx => d r (mem_filter.mpr ⟨hr,rx.symm⟩)⟩

lemma delete_data {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} {x : V} (hx : x ∈ T) :
    (T.erase x).card + 1 = T.card ∧
    twice G (T.erase x) + 2*inside G T x = twice G T := by
  have t := twice_insert G (notMem_erase x T)
  rw [insert_erase hx] at t
  have d := inside_erase G hx x
  simp at d
  have := card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
  rw [card_erase_of_mem hx]
  omega

structure Fan (U T : Finset V) : Prop where
  sub : T ⊆ U
  size : T.card = 3
  adj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y
  low : ∀ x ∈ T, inside G U x = 5
  piv : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → MinPivot G (U.erase x) y

lemma erase_degree (h : Eight G) {S : Finset V} {x : V} (hx : x ∈ S) :
    cut G (S.erase x) + 8 = cut G S + 2*inside G S x := by
  have a := degree_count G h S
  have b := degree_count G h (S.erase x)
  have c := twice_insert G (notMem_erase x S)
  rw [insert_erase hx] at c
  have d := inside_erase G hx x
  simp at d
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

lemma move_across (h : Eight G)
    {U : Finset V} {x y : V} (p : FirstPivot G (U.erase x) y)
    (hx : x ∈ U) (hy : y ∈ U) (dx : inside G U x = 5) (dy : inside G U y = 5)
    (mn : ∀ z ∈ U, 5 ≤ inside G U z) :
    FirstPivot G (U.erase y) x := by
  have ne := (mem_erase.mp p.1.1.1).1
  have xe : x ∈ U.erase y := mem_erase.mpr ⟨ne.symm,hx⟩
  have cy : Core G (U.erase y) := by
    refine ⟨⟨x,xe⟩,?_⟩
    intro z hz
    have d := mn z (mem_erase.mp hz).2
    have b := inside_erase G hy z
    split at b <;> omega
  have d : cut G (U.erase y) = cut G (U.erase x) := by
    have a := erase_degree G h hx
    have b := erase_degree G h hy
    omega
  have e : (U.erase y).card = (U.erase x).card := by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]
  refine ⟨⟨⟨xe,⟨_,Subset.rfl,cy⟩,?_⟩,by rw [d];exact p.1.2⟩,by rw [e];exact p.2⟩
  have eq : (U.erase y).erase x = (U.erase x).erase y := by ext; simp;tauto
  rw [eq]
  exact p.1.1.2.2

lemma fan_of_triangle (h : Eight G) (n : 16 ≤ Fintype.card V)
    {U T : Finset V} {x v : V} (p : FirstPivot G (U.erase x) v)
    (tx : x ∈ T) (sub : T ⊆ U) (size : T.card = 3)
    (adj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b)
    (low : ∀ a ∈ T, inside G U a = 5)
    (mn : ∀ z ∈ U, 5 ≤ inside G U z) : Fan G U T := by
  refine ⟨sub,size,adj,low,?_⟩
  have aux : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → inside G (U.erase a) b = 4 := by
    intro a ha b hb ne
    have e := inside_erase G (sub ha) b
    rw [if_pos (adj a ha b hb ne),low b hb] at e
    omega
  intro a ha b hb ne
  have ex : ∃ t, FirstPivot G (U.erase a) t := by
    by_cases eq : x = a
    · exact ⟨v,eq ▸ p⟩
    have q := first_tight G h n p (mem_erase.mpr ⟨Ne.symm eq,sub ha⟩) (aux x tx a ha eq)
    exact ⟨x,move_across G h (y := a) ⟨q,p.2⟩ (sub tx) (sub ha) (low x tx) (low a ha) mn⟩
  obtain ⟨t,pt⟩ := ex
  exact first_tight G h n pt (mem_erase.mpr ⟨ne.symm,sub hb⟩) (aux a ha b hb ne)

lemma initial_fan (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {S : Finset V} {x : V} (p : FirstPivot G S x) :
    ∃ U T, Fan G U T ∧ U.card = S.card+1 ∧ cut G U + 2 = cut G S ∧
      ∀ z ∈ U, 5 ≤ inside G U z := by
  obtain ⟨y,hy,z,hz,xy,xz,zy,dx,dy,dz,mn⟩ := pivot_triangle G h hn n p
  have out := mem_compl.mp hy
  have e := erase_degree G h (mem_insert_self y S)
  rw [erase_insert out] at e
  refine ⟨insert y S,{x,y,z},?_,card_insert_of_notMem out,by omega,mn⟩
  have pp : FirstPivot G ((insert y S).erase y) x := by rw [erase_insert out];exact p
  have hx := p.1.1.1
  apply fan_of_triangle G h n pp (by simp) _ _ _ _ mn
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp_all
  · simp [xy.ne,xz.ne,zy.ne.symm]
  · intro a ha b hb ne
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> grind [SimpleGraph.Adj.symm]
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption

lemma fan_height (h : Eight G) {U T S : Finset V} {x : V}
    (p : FirstPivot G S x) (f : Fan G U T) :
    S.card + 1 ≤ U.card ∧ cut G U + 2 = cut G S := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by rw [f.size]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (T.erase a).card by rw [card_erase_of_mem ha, f.size]; decide)
  have q := f.piv _ ha _ (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  have a₁ := p.2 _ _ q
  have a₂ := q.2 _ _ p.1.1
  have a₃ := p.1.2 _ _ q.1
  have a₄ := erase_degree G h (f.sub ha)
  have a₅ := f.low a ha
  have a₆ := card_pos.mpr (show U.Nonempty from ⟨a,f.sub ha⟩)
  rw [card_erase_of_mem (f.sub ha)] at a₁
  omega

def across (S T : Finset V) : ℕ := ∑ x ∈ S, inside G T x

lemma across_sym {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    across G S T = across G T S := cross_sum G S T

lemma across_sum {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (d : Disjoint S T) (P : Finset V) :
    across G (S ∪ T) P = across G S P + across G T P := sum_union d

lemma across_union {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (d : Disjoint S T) (P : Finset V) :
    across G P (S ∪ T) = across G P S + across G P T := by
  rw [across_sym,across_sum G d,across_sym G S,across_sym G T]

lemma twice_union {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (d : Disjoint S T) :
    twice G (S ∪ T) = twice G S + twice G T + 2 * across G S T := by
  change across G (S ∪ T) (S ∪ T) = across G S S + across G T T + 2 * across G S T
  rw [across_sum G d,across_union G d,across_union G d,across_sym G T S]
  omega

lemma across_compl (h : Eight G) (S T : Finset V) :
    across G S T + across G S Tᶜ = 8*S.card := by
  unfold across
  rw [← sum_add_distrib]
  simp [inside_add G h,mul_comm]

lemma across_diff {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P E : Finset V} (sub : P ⊆ E) (Q : Finset V) :
    across G Q E = across G Q P + across G Q (E \ P) := by
  have d : Disjoint P (E \ P) := disjoint_left.mpr fun _ hp a => (mem_sdiff.mp a).2 hp
  have e : P ∪ (E \ P) = E := by
    ext v
    have a : v ∈ P → v ∈ E := fun h => sub h
    simp
    tauto
  exact (congrArg (across G Q) e.symm).trans (across_union G d Q)

lemma twice_diff {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P E : Finset V} (sub : P ⊆ E) :
    twice G (E \ P) + 2 * across G P E = twice G E + twice G P := by
  have d : Disjoint P (E \ P) := disjoint_left.mpr fun _ hp a => (mem_sdiff.mp a).2 hp
  have e : P ∪ (E \ P) = E := by
    ext v
    have a : v ∈ P → v ∈ E := fun h => sub h
    simp
    tauto
  have a := twice_union G d
  rw [e] at a
  rw [across_diff G sub]
  change twice G (E \ P) + 2 * (twice G P + _) = _
  omega

lemma internal_bound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {x : V} (hx : x ∈ S) : inside G S x + 1 ≤ S.card := by
  have a := inside_erase G hx x
  simp at a
  have b := inside_card G (S.erase x) x
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

lemma color_min {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset V} (fc : 4 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (w : Weak G F) {x : V} (hx : x ∈ F) : 3 ≤ inside G F x := by
  obtain ⟨c,e⟩ := delete_data G hx
  have cap := weak_cap G (F.erase x) (fun s => w (strong_mono G s (erase_subset _ _))) (by omega)
  omega

lemma color_peel {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F T : Finset V} (fc : 3 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (tri : ∀ z ∈ T, inside G T z = 2) (extD : ∀ z ∈ T, inside G F z = 2) :
    ∃ P ⊆ F, P.card = 3 ∧ (∀ x ∈ P, 2 ≤ inside G P x) ∧
      (∀ z ∈ T, inside G P z = 2) ∧ ∃ x ∈ P, inside G T x ≤ 1 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have sub : F ⊆ F ∪ T := fun _ hz => mem_union.mpr (.inl hz)
    have ne : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx,dx⟩ := weak_point G w (ne.mono sub)
    have add : inside G (F ∪ T) x = inside G F x + inside G T x := by
      unfold inside
      rw [sum_union dis]
    have xf : x ∈ F := by
      rcases mem_union.mp hx with xf|xt
      · exact xf
      · rw [extD x xt,tri x xt] at add
        omega
    by_cases c : F.card = 3
    · have deg : ∀ y ∈ F, 2 ≤ inside G F y := by
        intro y hy
        obtain ⟨d,e⟩ := delete_data G hy
        have cap := twice_cap G (F.erase y)
        rw [show (F.erase y).card = 2 by omega] at cap
        omega
      have low := deg x xf
      exact ⟨F,Subset.rfl,c,deg,extD,x,xf,by omega⟩
    have low := color_min G (by omega : 4 ≤ F.card) fe (fun s => w (strong_mono G s sub)) xf
    obtain ⟨d,e⟩ := delete_data G xf
    have sub' : F.erase x ∪ T ⊆ F ∪ T := union_subset_union (erase_subset _ _) Subset.rfl
    have de : ∀ z ∈ T, inside G (F.erase x) z = 2 := by
      intro z hz
      have nx : ¬ G.Adj x z := by
        intro xz
        have a := (inside_pos G).mpr (show ∃ y ∈ T, G.Adj x y from ⟨z,hz,xz⟩)
        omega
      have a := inside_erase G xf z
      rw [if_neg nx,zero_add,extD z hz] at a
      exact a.symm
    obtain ⟨P,hp,rest⟩ := ih (F.erase x) (erase_ssubset xf) (by omega) (by omega)
      (Disjoint.mono_left (erase_subset _ _) dis) (fun s => w (strong_mono G s sub')) de
    exact ⟨P,Subset.trans hp (erase_subset _ _),rest⟩

namespace Seventeen
end Seventeen
lemma zero_away {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (a : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : twice G S = 0 := by
  apply sum_eq_zero
  intro x hx
  exact Nat.eq_zero_of_not_pos (fun b => by
    obtain ⟨y,hy,e⟩ := (inside_pos G).mp b
    exact a _ hx _ hy e)

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section
variable [Fintype V]
end
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def touches (S T : Finset V) := S.filter (fun x => 0 < inside G T x)

lemma ten_sum {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x ≤ n) :
    ∑ x ∈ P, f x ≤ P.card*n := by
  have s := sum_le_sum h
  rw [sum_const,smul_eq_mul] at s
  exact s

lemma ten_uniform {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x = n) :
    ∑ x ∈ P, f x = P.card*n := by
  rw [sum_congr rfl h,sum_const,smul_eq_mul]

lemma touches_sum (S T : Finset V) : across G (touches G S T) T = across G S T := by
  have z : ∀ x ∈ S \ touches G S T, inside G T x = 0 := by
    intro x hx
    obtain ⟨xs,xt⟩ := mem_sdiff.mp hx
    exact Nat.eq_zero_of_not_pos fun t => xt (mem_filter.mpr ⟨xs,t⟩)
  have a := sum_sdiff (f := inside G T) (show touches G S T ⊆ S from filter_subset _ _)
  rw [sum_congr rfl z,sum_const_zero,zero_add] at a
  exact a

end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace BudOrder
end BudOrder
end
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BudOrder
end BudOrder
namespace BudOrder
end BudOrder
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
end
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
structure Level (A S : Finset V) (k : ℕ) : Prop where
  size : S.card = A.card + k
  edges : twice G S = twice G A + 10*k

structure LevelBounds (A : Finset V) : Prop where
  ord : A.card = (Fintype.card V+1)/2
  top : ∀ k ≤ 3, ∀ S : Finset V, S.card = A.card+k → twice G S ≤ twice G A+10*k

lemma Level.strong_deg {A S : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A S (k+1)) (lim : k ≤ 3) :
    ∀ x ∈ S, 5 ≤ inside G S x := by
  intro x hx
  obtain ⟨c,e⟩ := delete_data G hx
  have := s.size
  have := s.edges
  have := b.top k lim (S.erase x) (by omega)
  omega

lemma down_level {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A S : Finset V} {k : ℕ} (s : Level G A S (k+1))
    {x : V} (hx : x ∈ roots G S) :
    Level G A (S.erase x) k := by
  obtain ⟨sx,dx⟩ := mem_filter.mp hx
  obtain ⟨c,e⟩ := delete_data G sx
  have := s.size
  have := s.edges
  exact ⟨by omega,by omega⟩

lemma up_level (h : Eight G) {A S : Finset V} (b : LevelBounds G A)
    {k : ℕ} (s : Level G A S k) (lim : k ≤ 2)
    {x : V} (hx : x ∈ Sᶜ) (low : inside G Sᶜ x ≤ 3) :
    inside G Sᶜ x = 3 ∧ Level G A (insert x S) (k+1) ∧ x ∈ roots G (insert x S) := by
  have xo := mem_compl.mp hx
  have c : (insert x S).card = A.card + (k+1) := by
    rw [card_insert_of_notMem xo,s.size];omega
  have cap := b.top _ (by omega : k+1 ≤ 3) _ c
  have i := inside_add G h x S
  have j := twice_insert G xo
  have e := s.edges
  have t := inside_erase G (mem_insert_self x S) x
  simp [erase_insert xo] at t
  exact ⟨by omega,⟨c,by omega⟩,mem_filter.mpr ⟨mem_insert_self _ _,by omega⟩⟩

lemma level_core {A S : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A S (k+1)) (lim : k ≤ 3) : Core G S := by
  exact ⟨card_pos.mp (by rw [s.size];omega),fun x hx =>
    le_trans (by decide) (Level.strong_deg G b s lim _ hx)⟩

lemma level_grow (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S : Finset V} (b : LevelBounds G A)
    {k : ℕ} (s : Level G A S (k+1)) (lim : k ≤ 1) :
    ∃ x ∈ Sᶜ, inside G Sᶜ x = 3 ∧ Level G A (insert x S) (k+2) ∧ x ∈ roots G (insert x S) := by
  have w := strong_weak G h hn (level_core G b s (by omega))
  have ord := b.ord
  obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by rw [card_compl,s.size];omega))
  exact ⟨x,hx,up_level G h b s (by omega) hx (by omega)⟩

lemma level_from_fan (h : Eight G) {A X U T : Finset V} {v : V}
    (p : FirstPivot G X v) (cut' : cut G X = cut G A)
    (f : Fan G U T) (size : U.card = A.card+1) :
    Level G A U 1 := by
  have a := degree_count G h U
  have b := degree_count G h A
  have := (fan_height G h p f).2
  exact ⟨size,by omega⟩

lemma initial_level (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A X : Finset V} {v : V}
    (p : FirstPivot G X v) (ord : X.card = A.card) (cut' : cut G X = cut G A) :
    ∃ U T, Level G A U 1 ∧ Fan G U T := by
  obtain ⟨U,T,f,s,_⟩ := initial_fan G h hn n p
  exact ⟨U,T,level_from_fan G h p cut' f (by omega),f⟩

structure OrderedLayers (A : Finset V) : Prop where
  bounds : LevelBounds G A
  maximal : Densest G A
  count : twice G A + 12 = 6*A.card ∨
    (Fintype.card V + 1 = 2*A.card ∧ twice G A + 10 = 6*A.card)
  least : ∃ X v, FirstPivot G X v ∧ X.card = A.card ∧ cut G X = cut G A
  limit : A.card + 3 ≤ 45

lemma starting_layers (h : Eight G) (n : 16 ≤ Fintype.card V)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A : Finset V} (l : OrderedLayers G A) :
    ∃ U T x y, Level G A U 1 ∧ Fan G U T ∧ x ∈ Uᶜ ∧
      Level G A (insert x U) 2 ∧ x ∈ roots G (insert x U) ∧
      y ∈ (insert x U)ᶜ ∧ Level G A (insert y (insert x U)) 3 ∧
      y ∈ roots G (insert y (insert x U)) := by
  obtain ⟨X,v,p,c,t⟩ := l.least
  obtain ⟨U,T,s,f⟩ := initial_level G h hn n p c t
  obtain ⟨x,xo,_,j,xr⟩ := level_grow G h hn n l.bounds s (by decide)
  obtain ⟨y,yo,_,u,yr⟩ := level_grow G h hn n l.bounds j (by decide)
  exact ⟨U,T,x,y,s,f,xo,j,xr,yo,u,yr⟩

lemma level_indep {A H : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A H (k+2)) (lim : k ≤ 1)
    {x y : V} (xR : x ∈ roots G H) (yR : y ∈ roots G H) : ¬ G.Adj x y := by
  intro xy
  have j := down_level G s xR
  obtain ⟨yh,dy⟩ := mem_filter.mp yR
  have := Level.strong_deg G b j (by omega) y (mem_erase.mpr ⟨xy.ne.symm,yh⟩)
  have h := inside_erase G (mem_filter.mp xR).1 y
  rw [if_pos xy] at h
  omega

lemma still_root {A H : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A H (k+2)) (lim : k ≤ 1)
    {x y : V} (xR : x ∈ roots G H) (yR : y ∈ roots G H) (xy : x ≠ y) :
    y ∈ roots G (H.erase x) := by
  obtain ⟨yh,dy⟩ := mem_filter.mp yR
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨xy.symm,yh⟩,?_⟩
  have h := inside_erase G (mem_filter.mp xR).1 y
  rwa [if_neg (level_indep G b s lim xR yR),zero_add,dy,eq_comm] at h

lemma light_root {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {x y : V} (xh : x ∈ H) (yh : y ∈ H)
    (dy : inside G H y = 6) (xy : G.Adj x y) : y ∈ roots G (H.erase x) := by
  have h := inside_erase G xh y
  rw [if_pos xy] at h
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨xy.ne.symm,yh⟩,by omega⟩

lemma common_light (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A J : Finset V} (b : LevelBounds G A)
    (s : Level G A J 2) {x y i : V}
    (xR : x ∈ roots G J) (yR : y ∈ roots G J) (xy : x ≠ y)
    (ij : i ∈ J) (di : inside G J i = 6) (xi : G.Adj x i) (yi : G.Adj y i) :
    ∃ j ∈ J, inside G J j = 6 ∧ G.Adj x j ∧ G.Adj y j ∧ G.Adj i j := by
  have u := down_level G s xR
  obtain ⟨yU,dy⟩ := mem_filter.mp (still_root G b s (by decide) xR yR xy)
  obtain ⟨iU,ei⟩ := mem_filter.mp (light_root G (mem_filter.mp xR).1 ij di xi)
  have hm : Densest G A := b.top 0 (by decide)
  have ord := b.ord
  obtain ⟨j,jU,dj,yj,ij'⟩ := low_triangle G h hn hm (by omega)
    (by rw [card_compl];omega) u.size u.edges (Level.strong_deg G b u (by decide)) yU iU dy ei yi
  have jJ := (mem_erase.mp jU).2
  have eq := inside_erase G (mem_filter.mp xR).1 j
  have xj : G.Adj x j := by
    by_contra bad
    rw [if_neg bad] at eq
    exact level_indep G b s (by decide) yR (mem_filter.mpr ⟨jJ,by omega⟩) yj
  rw [if_pos xj] at eq
  exact ⟨j,jJ,by omega,xj,yj,ij'⟩

lemma leaf_unique {A H : Finset V} (b : LevelBounds G A) (s : Level G A H 3)
    {x y i : V} (xR : x ∈ roots G H) (yR : y ∈ roots G H)
    (ih : i ∈ H) (di : inside G H i = 6) (xi : G.Adj x i) (yi : G.Adj y i) :
    x = y := by
  by_contra xy
  exact level_indep G b (down_level G s xR) (by decide)
    (still_root G b s (by decide) xR yR xy)
    (light_root G (mem_filter.mp xR).1 ih di xi) yi

lemma common_heavy (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A H : Finset V} (b : LevelBounds G A)
    (s : Level G A H 3) {x y z i : V}
    (xR : x ∈ roots G H) (yR : y ∈ roots G H) (zR : z ∈ roots G H)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ih : i ∈ H) (di : inside G H i = 7) (xi : G.Adj x i) (yi : G.Adj y i) (zi : G.Adj z i) :
    ∃ j ∈ H, inside G H j = 7 ∧ G.Adj x j ∧ G.Adj y j ∧ G.Adj z j ∧ G.Adj i j := by
  have xh := (mem_filter.mp xR).1
  have deg := inside_erase G xh i
  rw [if_pos xi] at deg
  obtain ⟨j,jJ,dj,yj,zj,ij⟩ := common_light G h hn n b (down_level G s xR)
    (still_root G b s (by decide) xR yR xy) (still_root G b s (by decide) xR zR xz)
    yz (mem_erase.mpr ⟨xi.ne.symm,ih⟩) (by omega) yi zi
  have jh := (mem_erase.mp jJ).2
  have dg := inside_erase G xh j
  have xj : G.Adj x j := by
    by_contra bad
    rw [if_neg bad] at dg
    exact yz (leaf_unique G b s yR zR jh (by omega) yj zj)
  rw [if_pos xj] at dg
  exact ⟨j,jh,by omega,xj,yj,zj,ij⟩

lemma leaf_edge (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A H : Finset V} (b : LevelBounds G A)
    (s : Level G A H 3) {x y i j : V}
    (xR : x ∈ roots G H) (yR : y ∈ roots G H)
    (ih : i ∈ H) (di : inside G H i = 6) (xi : G.Adj x i)
    (jh : j ∈ H) (dj : inside G H j = 6) (yj : G.Adj y j)
    (ij : G.Adj i j) :
    x ≠ y ∧ ∃ z ∈ H, inside G H z = 7 ∧ G.Adj x z ∧ G.Adj y z ∧ G.Adj i z ∧ G.Adj j z := by
  have xh := (mem_filter.mp xR).1
  have iR := light_root G xh ih di xi
  have J := down_level G s xR
  have xy : x ≠ y := by
    rintro rfl
    exact level_indep G b J (by decide) iR (light_root G xh jh dj yj) ij
  have dy := (mem_filter.mp yR).2
  have yi : y ≠ i := fun e => by rw [e] at dy;omega
  have xj := mt (fun h' => leaf_unique G b s xR yR jh dj h' yj) xy
  have deg := inside_erase G xh j
  rw [if_neg xj] at deg
  have xne : j ≠ x := by
    intro e
    have dx := (mem_filter.mp xR).2
    rw [e] at dj
    omega
  obtain ⟨z,zJ,dz,yz,iz,jz⟩ := common_light G h hn n b J
    (still_root G b s (by decide) xR yR xy) iR yi
    (mem_erase.mpr ⟨xne,jh⟩) (by omega) yj ij
  have zh := (mem_erase.mp zJ).2
  have dg := inside_erase G xh z
  have xz : G.Adj x z := by
    by_contra bad
    rw [if_neg bad] at dg
    have yh := (mem_filter.mp yR).1
    exact level_indep G b (down_level G s yR) (by decide)
      (light_root G yh jh dj yj) (light_root G yh zh (by omega) yz) jz
  rw [if_pos xz] at dg
  exact ⟨xy,z,zh,by omega,xz,yz,iz,jz⟩

lemma heavy_mate19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A H : Finset V} (b : LevelBounds G A)
    (s : Level G A H 3) {i : V} (ih : i ∈ H) (di : inside G H i = 7)
    (many : 4 ≤ inside G (roots G H) i) :
    ∃ j ∈ H, inside G H j = 7 ∧ G.Adj i j ∧ links G (roots G H) i ⊆ links G (roots G H) j := by
  let K := links G (roots G H) i
  let B := H \ roots G H
  let N := (links G B i).filter (fun j => inside G H j = 7)
  have kc : 3 ≤ K.card := by unfold K;rw [link_card];omega
  have nc : N.card ≤ 3 := by
    have d : N.card ≤ (links G B i).card := card_filter_le _ _
    rw [link_card] at d
    have sp := inside_split G (show roots G H ⊆ H from filter_subset _ _) i
    unfold B at d
    omega
  by_contra bad
  have miss (j : ↥N) : ∃ x ∈ K, x ∉ links G (roots G H) j.val := by
    obtain ⟨jB,dj⟩ := mem_filter.mp j.property
    obtain ⟨jb,ij⟩ := mem_filter.mp jB
    exact not_subset.mp (fun sub => bad ⟨j.val,(mem_sdiff.mp jb).1,dj,ij,sub⟩)
  choose f fk fm using miss
  have sub : N.attach.image f ⊆ K := image_subset_iff.mpr fun j _ => fk j
  have cnt : (N.attach.image f).card ≤ 3 := card_image_le.trans (by simpa using nc)
  obtain ⟨T,it,tk,tc⟩ := exists_subsuperset_card_eq sub cnt kc
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp tc
  obtain ⟨xr,ix⟩ := mem_filter.mp (tk (show x ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨yr,iy⟩ := mem_filter.mp (tk (show y ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨zr,iz⟩ := mem_filter.mp (tk (show z ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨j,jh,dj,xj,yj,zj,ij⟩ := common_heavy G h hn n b s xr yr zr xy xz yz ih di ix.symm iy.symm iz.symm
  have jb : j ∈ B := mem_sdiff.mpr ⟨jh,fun a => by have := (mem_filter.mp a).2;omega⟩
  let q : ↥N := ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨jb,ij⟩,dj⟩⟩
  have hit : {x,y,z} ⊆ links G (roots G H) j := insert_subset (mem_filter.mpr ⟨xr,xj.symm⟩)
    (insert_subset (mem_filter.mpr ⟨yr,yj.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨zr,zj.symm⟩)))
  exact fm q (hit (it (mem_image_of_mem _ (mem_attach N q))))
structure Grade (S R L H E : Finset V) : Prop where
  rs : R ⊆ S
  ls : L ⊆ S \ R
  hs : H ⊆ (S \ R) \ L
  eq : E = ((S \ R) \ L) \ H
  rd : ∀ x ∈ R, inside G S x = 5
  ld : ∀ x ∈ L, inside G S x = 6
  hd : ∀ x ∈ H, inside G S x = 7
  ed : ∀ x ∈ E, inside G S x = 8
  ind : ∀ x ∈ R, ∀ y ∈ R, ¬G.Adj x y

lemma grades (h : Eight G) {A S : Finset V} (b : LevelBounds G A)
    {k : ℕ} (s : Level G A S (k+2)) (lim : k ≤ 1) :
    ∃ L H E, Grade G S (roots G S) L H E := by
  let R := roots G S
  let L := (S \ R).filter fun x => inside G S x = 6
  let H := ((S \ R) \ L).filter fun x => inside G S x = 7
  refine ⟨L,H,((S \ R) \ L) \ H,filter_subset _ _,filter_subset _ _,filter_subset _ _,rfl,
    fun _ t => (mem_filter.mp t).2,fun _ t => (mem_filter.mp t).2,fun _ t => (mem_filter.mp t).2,?_,
    fun _ a _ c => level_indep G b s lim a c⟩
  intro x xe
  obtain ⟨xl,xh⟩ := mem_sdiff.mp xe
  obtain ⟨xr,nl⟩ := mem_sdiff.mp xl
  obtain ⟨xs,nr⟩ := mem_sdiff.mp xr
  have n5 : inside G S x ≠ 5 := fun e => nr (mem_filter.mpr ⟨xs,e⟩)
  have n6 : inside G S x ≠ 6 := fun e => nl (mem_filter.mpr ⟨xr,e⟩)
  have n7 : inside G S x ≠ 7 := fun e => xh (mem_filter.mpr ⟨xl,e⟩)
  have lower := Level.strong_deg G b s (by omega) x xs
  have := inside_add G h x S
  omega

lemma grade_count {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S R L H E : Finset V} (d : Grade G S R L H E) :
    S.card = R.card+L.card+H.card+E.card ∧
    twice G S + R.card = 6*S.card + H.card + 2*E.card ∧
    R.card*5 = across G L R + across G H R + across G E R := by
  have mass : ∀ f : V → ℕ, ∑ x ∈ S, f x =
      ∑ x ∈ R, f x + ∑ x ∈ L, f x + ∑ x ∈ H, f x + ∑ x ∈ E, f x := by
    intro f
    have p := sum_sdiff (f:=f) d.rs
    have q := sum_sdiff (f:=f) d.ls
    have r := sum_sdiff (f:=f) d.hs
    rw [d.eq]
    omega
  have c := mass (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at c
  have a := mass (inside G S)
  rw [ten_uniform d.rd,ten_uniform d.ld,ten_uniform d.hd,ten_uniform d.ed] at a
  have u : across G S R = twice G R + across G L R + across G H R + across G E R :=
    mass (inside G R)
  rw [across_sym G S R,zero_away G d.ind,zero_add] at u
  change ∑ x ∈ R, inside G S x = _ at u
  rw [ten_uniform d.rd] at u
  exact ⟨c,by unfold twice;omega,u⟩

lemma grade_rank {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S R L H E : Finset V} (d : Grade G S R L H E)
    (x : V) (xs : x ∈ S) :
    (inside G S x = 5 → x ∈ R) ∧ (inside G S x = 6 → x ∈ L) ∧
      (inside G S x = 7 → x ∈ H) ∧ (inside G S x = 8 → x ∈ E) := by
  by_cases xr : x ∈ R
  · have := d.rd x xr;exact ⟨fun _ => xr,by omega,by omega,by omega⟩
  by_cases xl : x ∈ L
  · have := d.ld x xl
    exact ⟨by omega,fun _ => xl,by omega,by omega⟩
  by_cases xh : x ∈ H
  · have := d.hd x xh
    exact ⟨by omega,by omega,fun _ => xh,by omega⟩
  have xe : x ∈ E := by rw [d.eq];simp [xs,xr,xl,xh]
  have := d.ed x xe
  exact ⟨by omega,by omega,by omega,fun _ => xe⟩

lemma grade_private {A S L H E : Finset V} (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E) :
    across G L (roots G S) ≤ L.card := by
  rw [← mul_one L.card]
  apply ten_sum
  intro x xl
  rw [← link_card,card_le_one]
  intro y hy z hz
  obtain ⟨yr,xy⟩ := mem_filter.mp hy
  obtain ⟨zr,xz⟩ := mem_filter.mp hz
  exact leaf_unique G b s yr zr (mem_sdiff.mp (d.ls xl)).1 (d.ld x xl) xy.symm xz.symm

lemma grade_contact (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    {i : V} (ih : i ∈ H) (many : 4 ≤ inside G (roots G S) i) :
    ∃ j ∈ H, G.Adj i j ∧ links G (roots G S) i ⊆ links G (roots G S) j := by
  have xi := (mem_sdiff.mp (mem_sdiff.mp (d.hs ih)).1).1
  obtain ⟨j,js,dj,ij,le⟩ := heavy_mate19 G h hn n b s xi (d.hd i ih) many
  exact ⟨j,(grade_rank G d _ js).2.2.1 dj,ij,le⟩

lemma grade_degree {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S R L H E : Finset V} (d : Grade G S R L H E)
    {i : V} (ih : i ∈ H) : inside G R i + inside G H i + inside G L i ≤ 7 := by
  have a := inside_split G d.rs i
  have b := inside_split G d.ls i
  have c := inside_split G d.hs i
  rw [d.hd i ih] at a
  omega

lemma grade_six (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    (i : V) (ih : i ∈ H) : inside G (roots G S) i ≤ 6 := by
  by_contra! bad
  obtain ⟨j,jh,ij,_⟩ := grade_contact G h hn n b s d ih (by omega)
  have a := (inside_pos G).mpr (show ∃ j ∈ H, G.Adj i j from ⟨j,jh,ij⟩)
  have := grade_degree G d ih
  omega

lemma no_bridge (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {a b x y : V}
    (ab : G.Adj a b) (xy : G.Adj x y)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    {T : Finset V} (tc : T.card = 3)
    (adj : ∀ z ∈ T, G.Adj a z ∧ G.Adj b z ∧ G.Adj x z ∧ G.Adj y z) : False := by
  let P : Finset V := {a,b,x,y}
  have pc : P.card = 4 := by simp [P,ab.ne,xy.ne,ax,ay,bx,by']
  have hit : ∀ w ∈ P, ∀ z ∈ T, G.Adj w z := by
    intro w hw z hz
    obtain ⟨u,v,p,q⟩ := adj z hz
    simp only [P,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> assumption
  have private' : ∀ w ∈ P, 0 < inside G P w := by
    intro w hw
    apply (inside_pos G).mpr
    simp only [P,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨b,by simp [P],ab⟩
    · exact ⟨a,by simp [P],ab.symm⟩
    · exact ⟨y,by simp [P],xy⟩
    · exact ⟨x,by simp [P],xy.symm⟩
  have dis : Disjoint P T := disjoint_left.mpr fun w wp wt => (hit _ wp _ wt).ne rfl
  have c : (P ∪ T).card = 7 := by rw [card_union_of_disjoint dis,pc,tc]
  apply no_seven G h hn n c.le
  refine ⟨card_pos.mp (by omega),?_⟩
  intro z hz
  rcases mem_union.mp hz with zp|zt
  · have u := private' z zp
    have v := complete_links G hit z zp
    have d : inside G (P ∪ T) z = inside G P z + inside G T z := sum_union dis
    omega
  · have u := inside_mono G (show P ⊆ P ∪ T from subset_union_left) z
    have v := inside_universal G (show ∀ x ∈ P, G.Adj x z from fun _ p => hit _ p _ zt)
    omega

lemma bridge_hit (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    {p q i : V} (pq : G.Adj p q) (link : links G (roots G S) p ⊆ links G (roots G S) q)
    (ih : i ∈ H) (pi : p ≠ i) (qi : q ≠ i)
    (many : (roots G S).card + 3 ≤ inside G (roots G S) p + inside G (roots G S) i) :
    G.Adj p i ∨ G.Adj q i := by
  let R := roots G S
  have c : 3 ≤ (links G R p ∩ links G R i).card := by
    have eq := card_union_add_card_inter (links G R p) (links G R i)
    have ub := card_le_card (show links G R p ∪ links G R i ⊆ R from
      union_subset (filter_subset _ _) (filter_subset _ _))
    rw [link_card,link_card] at eq
    unfold R at *
    omega
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq c
  obtain ⟨x,y,z,xy,xz,yz,et⟩ := card_eq_three.mp tc
  have on : ∀ t ∈ T, t ∈ R ∧ G.Adj p t ∧ G.Adj q t ∧ G.Adj i t := by
    intro t ht
    obtain ⟨tp,ti⟩ := mem_inter.mp (sub ht)
    exact ⟨(mem_filter.mp tp).1,(mem_filter.mp tp).2,(mem_filter.mp (link tp)).2,(mem_filter.mp ti).2⟩
  obtain ⟨xr,_,_,ix⟩ := on x (by simp [et])
  obtain ⟨yr,_,_,iy⟩ := on y (by simp [et])
  obtain ⟨zr,_,_,iz⟩ := on z (by simp [et])
  have is' := (mem_sdiff.mp (mem_sdiff.mp (d.hs ih)).1).1
  obtain ⟨j,_,_,xj,yj,zj,ij⟩ := common_heavy G h hn n b s xr yr zr xy xz yz is'
    (d.hd i ih) ix.symm iy.symm iz.symm
  by_contra! bad
  have pj : p ≠ j := fun e => bad.1 (e.symm ▸ ij.symm)
  have qj : q ≠ j := fun e => bad.2 (e.symm ▸ ij.symm)
  apply no_bridge G h hn n pq ij pi pj qi qj tc
  intro u hu
  obtain ⟨_,pu,qu,iu⟩ := on u hu
  refine ⟨pu,qu,iu,?_⟩
  simp only [et,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> apply SimpleGraph.Adj.symm <;> assumption
lemma no_complete_mass (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V)
    {X R : Finset V} (cx : 4 ≤ X.card) (cr : 4 ≤ R.card) :
    across G X R < X.card*R.card := by
  by_contra! bad
  apply no_four_four G h hn n cx cr
  intro x hx y hy
  have ub := ten_sum (fun z (_ : z ∈ X.erase x) => inside_card G R z)
  have eq := sum_erase_add X (inside G R) hx
  have dx := inside_card G R x
  unfold across at bad
  rw [card_erase_of_mem hx,Nat.sub_mul,one_mul] at ub
  have extra : R.card ≤ X.card * R.card := by
    simpa using Nat.mul_le_mul_right R.card (show 1 ≤ X.card by omega)
  exact all_links G (by omega : inside G R x = R.card) y hy

lemma rank_bound {e l w r a d k u v : ℕ} (total : r+l+w+e=13) (budget : w+2*e=r)
    (lower : 5 ≤ r) (upper : r ≤ 7) (rd : d ≤ r) (many : 5 ≤ d) (few : d ≤ 6)
    (kw : k ≤ w) (small : k+2*d≤14)
    (hits : r*5 ≤ l+a+e*r) (split : a=u+v)
    (big : u ≤ k*d) (rest : v ≤ (w-k)*(r+2-d))
    (rel : 4 ≤ k → u < k*r) : False := by
  rcases (show r = 5 ∨ r = 6 ∨ r = 7 by omega) with rfl|rfl|rfl <;>
    rcases (show d = 5 ∨ d = 6 by omega) with rfl|rfl <;> omega

lemma rank_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    (sc : S.card = 13) (se : twice G S = 78) : (roots G S).card ≤ 4 := by
  let R := roots G S
  change R.card ≤ 4
  by_contra! lower
  obtain ⟨total,mass,hits⟩ := grade_count G d
  rw [sc] at total mass
  rw [se] at mass
  have count : R.card + L.card + H.card + E.card = 13 := total.symm
  have budget : H.card + 2 * E.card = R.card := by unfold R;omega
  have ru : R.card ≤ 7 := by
    have ll : across G L R ≤ L.card*6 := ten_sum (fun x xl =>
      (inside_mono G d.rs x).trans (d.ld x xl).le)
    have hh : across G H R ≤ H.card*7 := ten_sum (fun x xh =>
      (inside_mono G d.rs x).trans (d.hd x xh).le)
    have ee : across G E R ≤ E.card*8 := ten_sum (fun x xe =>
      (inside_mono G d.rs x).trans (d.ed x xe).le)
    unfold R at *
    omega
  have load : R.card*5 ≤ L.card + across G H R + E.card*R.card := by
    have ll := grade_private G b s d
    have ee : across G E R ≤ E.card*R.card := ten_sum (fun x _ => inside_card G R x)
    unfold R at *
    omega
  have big : ∃ x ∈ H, 5 ≤ inside G R x := by
    by_contra! bad
    have u : across G H R ≤ H.card*4 := ten_sum (fun x xh => Nat.le_of_lt_succ (bad x xh))
    rcases (show R.card=5 ∨ R.card=6 ∨ R.card=7 by omega) with e|e|e <;>
      rw [e] at load <;> omega
  obtain ⟨x,xh,x5⟩ := big
  obtain ⟨p,ph,top⟩ := exists_max_image H (inside G R) ⟨x,xh⟩
  let m := inside G R p
  have many : 5 ≤ m := x5.trans (top x xh)
  have few : m ≤ 6 := grade_six G h hn (by omega) b s d p ph
  obtain ⟨q,qh,pq,link⟩ := grade_contact G h hn (by omega) b s d ph (show 4 ≤ m by omega)
  have eq : inside G R q = m := by
    apply Nat.le_antisymm (top q qh)
    rw [← link_card,← link_card]
    exact card_le_card link
  let X := H.filter fun i => R.card+3 ≤ m+inside G R i
  have xh' : X ⊆ H := filter_subset _ _
  have small : X.card+2*m ≤ 14 := by
    have sub : X ⊆ links G H p ∪ links G H q := by
      intro i ix
      obtain ⟨ih,ci⟩ := mem_filter.mp ix
      apply mem_union.mpr
      by_cases pi : p = i
      · exact .inr (mem_filter.mpr ⟨ih,pi ▸ pq.symm⟩)
      by_cases qi : q = i
      · exact .inl (mem_filter.mpr ⟨ih,qi ▸ pq⟩)
      rcases bridge_hit G h hn (by omega) b s d pq link ih pi qi ci with a|a
      · exact .inl (mem_filter.mpr ⟨ih,a⟩)
      · exact .inr (mem_filter.mpr ⟨ih,a⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    rw [link_card,link_card] at le
    have p' := grade_degree G d ph
    have q' := grade_degree G d qh
    unfold m R at *
    omega
  have a := across_diff G xh' R
  rw [across_sym G R H,across_sym G R X,across_sym G R (H \ X)] at a
  apply rank_bound count budget lower ru (inside_card G R p) many few (card_le_card xh')
    small load a (ten_sum (fun _ ix => top _ (xh' ix))) _ (fun k => no_complete_mass G h hn n k (by omega))
  rw [← card_sdiff_of_subset xh']
  apply ten_sum
  intro z zh
  obtain ⟨zH,zX⟩ := mem_sdiff.mp zh
  have z : ¬R.card+3 ≤ m+inside G R z := fun bad => zX (mem_filter.mpr ⟨zH,bad⟩)
  omega
lemma cover_twice {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T H : Finset V} (W : V → Finset V)
    (sub : ∀ h ∈ H, W h ⊆ T)
    (cover : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∃ h ∈ H, x ∈ W h ∧ y ∈ W h) :
    twice G T ≤ ∑ h ∈ H, twice G (W h) := by
  have step : ∀ x ∈ T, inside G T x ≤
      ∑ h ∈ H, if x ∈ W h then inside G (W h) x else 0 := by
    intro x hx
    have s : links G T x ⊆ (H.filter (fun h => x ∈ W h)).biUnion (fun h => links G (W h) x) := by
      intro y hy
      obtain ⟨yt,xy⟩ := mem_filter.mp hy
      obtain ⟨z,zh,xz,yz⟩ := cover x hx y yt xy
      exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨zh,xz⟩,mem_filter.mpr ⟨yz,xy⟩⟩
    have d := (card_le_card s).trans card_biUnion_le
    simpa only [link_card,sum_filter] using d
  have a := sum_le_sum step
  rw [sum_comm (s:=T) (t:=H)] at a
  apply a.trans
  apply le_of_eq
  apply sum_congr rfl
  intro z zh
  rw [← sum_filter]
  have eq : T.filter (fun v => v ∈ W z) = W z := by
    ext v
    simp only [mem_filter]
    exact ⟨fun a => a.2,fun h => ⟨sub _ zh h,h⟩⟩
  rw [eq]
  rfl

lemma short_wing (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {T : Finset V} {z : V}
    (all : ∀ x ∈ T, G.Adj z x) (size : T.card ≤ 4) :
    twice G T ≤ 10 ∧ (T.card ≤ 3 → twice G T ≤ 6) ∧ (T.card ≤ 2 → twice G T ≤ 2) := by
  have b : twice G T ≤ T.card * (T.card-1) :=
    ten_sum (fun _ xt => by have := internal_bound G xt;omega)
  have m : T.card ≤ 3 → twice G T ≤ 6 := fun a =>
    b.trans (Nat.mul_le_mul a (show T.card-1 ≤ 2 by omega))
  have p : T.card ≤ 2 → twice G T ≤ 2 := fun a =>
    b.trans (Nat.mul_le_mul a (show T.card-1 ≤ 1 by omega))
  refine ⟨?_,m,p⟩
  by_contra! bad
  have c : T.card = 4 := by omega
  obtain ⟨a,ha⟩ := twice_even G T
  have out : z ∉ T := fun e => (all _ e).ne rfl
  apply no_seven G h hn n (show (insert z T).card ≤ 7 by rw [card_insert_of_notMem out,c];decide)
  refine ⟨insert_nonempty _ _,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|xt
  · have eq := inside_universal G (fun y yt => (all y yt).symm)
    have := inside_mono G (subset_insert x T) x
    omega
  have mx : twice G T ≤ (T.erase x).card * 3 + inside G T x := by
    have u : ∑ i ∈ T.erase x, inside G T i ≤ (T.erase x).card * 3 :=
      ten_sum (fun _ t => by have := internal_bound G (mem_erase.mp t).2;omega)
    unfold twice
    rw [← sum_erase_add T (inside G T) xt]
    omega
  rw [card_erase_of_mem xt] at mx
  have d := inside_erase G (mem_insert_self z T) x
  rw [if_pos (all _ xt),erase_insert out] at d
  omega

def guarded {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V) (z : V) :=
  L.filter fun x => G.Adj z x ∧ ∃ y ∈ R, G.Adj y x ∧ G.Adj y z

lemma guarded_bound {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E) (empty : E = ∅)
    (lc : L.card ≤ 7) (hc : H.card = 3)
    {z : V} (zh : z ∈ H) (small : inside G (roots G S) z < (roots G S).card) :
    (guarded G L (roots G S) z).card ≤ 4 := by
  let R := roots G S
  let W := guarded G L R z
  obtain ⟨x,xr,nx⟩ : ∃ x ∈ R, ¬ G.Adj x z := by
    by_contra! all
    have := inside_universal G all
    exact small.ne this
  have xs := d.rs xr
  have ex : inside G R x = 0 :=
    Nat.eq_zero_of_not_pos fun pos => by
      obtain ⟨y,yr,xy⟩ := (inside_pos G).mp pos
      exact d.ind _ xr _ yr xy
  have eh : inside G H x < 3 := by
    have a := inside_card G H x
    by_contra! bad
    exact nx (all_links G (show inside G H x = H.card by omega) _ zh)
  have eq := inside_split G d.hs x
  rw [← d.eq,empty] at eq
  simp only [inside,sum_empty] at eq
  change inside G ((S \ R) \ L) x = 0 + inside G H x at eq
  have deg : 3 ≤ inside G L x := by
    have u := inside_split G d.rs x
    have v := inside_split G d.ls x
    have := d.rd x xr
    unfold R at *
    omega
  have sub : W ⊆ L \ links G L x := by
    intro i iw
    obtain ⟨il,_,y,yr,yi,yz⟩ := mem_filter.mp iw
    refine mem_sdiff.mpr ⟨il,fun hi => ?_⟩
    have e := leaf_unique G b s xr yr (mem_sdiff.mp (d.ls il)).1 (d.ld i il)
      (mem_filter.mp hi).2 yi
    exact nx (e.symm ▸ yz)
  have le := card_le_card sub
  rw [card_sdiff_of_subset (show links G L x ⊆ L from filter_subset _ _),link_card] at le
  change W.card ≤ 4
  omega

lemma high_nonempty (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    {i : V} (ih : i ∈ H) (many : 3 ≤ inside G (roots G S) i) :
    1 ≤ inside G H i := by
  rw [← link_card] at many
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq many
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp tc
  obtain ⟨xr,ix⟩ := mem_filter.mp (sub (show x ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨yr,iy⟩ := mem_filter.mp (sub (show y ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨zr,iz⟩ := mem_filter.mp (sub (show z ∈ ({x,y,z} : Finset V) by simp))
  obtain ⟨j,jh,dj,_,_,_,ij⟩ := common_heavy G h hn n b s xr yr zr xy xz yz ((mem_sdiff.mp (mem_sdiff.mp (d.hs ih)).1).1) (d.hd i ih) ix.symm iy.symm iz.symm
  exact (inside_pos G).mpr ⟨j,(grade_rank G d _ jh).2.2.1 dj,ij⟩

lemma small_rank (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A S L H E : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H E)
    (sc : S.card = 13) (se : twice G S = 78)
    (rc : 3 ≤ (roots G S).card) :
    E = ∅ ∧ ((roots G S).card = 3 ∧ H.card = 3 ∧ L.card = 7 ∧
      (across G H (roots G S) = 8 ∨ across G H (roots G S) = 9) ∨
      (roots G S).card = 4 ∧ H.card = 4 ∧ L.card = 5 ∧ across G H (roots G S) = 15) := by
  let R := roots G S
  have ru := rank_four G h hn n b s d sc se
  obtain ⟨total,mass,hits⟩ := grade_count G d
  rw [sc] at total mass
  rw [se] at mass
  have ll := grade_private G b s d
  have ee : across G E R ≤ E.card*R.card := ten_sum (fun x _ => inside_card G R x)
  have hh : across G H R ≤ H.card*R.card := ten_sum (fun x _ => inside_card G R x)
  have loose : 4 ≤ H.card → 4 ≤ R.card → across G H R < H.card*R.card :=
    fun a c => no_complete_mass G h hn n a c
  rw [← card_eq_zero]
  rcases (show R.card = 3 ∨ R.card = 4 by unfold R;omega) with eq|eq <;>
    rw [eq] at ee hh loose <;> unfold R at * <;> omega

lemma wing_pressure (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A S L H T : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (d : Grade G S (roots G S) L H ∅)
    (eq : T = touches G L (roots G S)) :
    T.card + across G H (roots G S) = (roots G S).card * 5 ∧
    5*T.card ≤ 6*(L.card-T.card) +
      ∑ z ∈ H, (inside G L z + twice G (guarded G L (roots G S) z)) := by
  let R := roots G S
  let W := guarded G L R
  have tl : T ⊆ L := by rw [eq];exact filter_subset _ _
  have ts : T ⊆ S := tl.trans (d.ls.trans sdiff_subset)
  have just : ∀ x ∈ T, inside G R x = 1 := by
    intro x xt
    have xl := tl xt
    rw [eq] at xt
    have p : 0 < inside G R x := (mem_filter.mp xt).2
    have q : inside G R x ≤ 1 := by
      rw [← link_card,card_le_one]
      intro y hy z hz
      obtain ⟨yr,xy⟩ := mem_filter.mp hy
      obtain ⟨zr,xz⟩ := mem_filter.mp hz
      exact leaf_unique G b s yr zr (mem_sdiff.mp (d.ls xl)).1 (d.ld x xl) xy.symm xz.symm
    omega
  have tj : across G T R = T.card := by rw [across,ten_uniform just,mul_one]
  have count : T.card + across G H R = R.card * 5 := by
    have a := (grade_count G d).2.2
    rw [← touches_sum G L _,← eq] at a
    have e : across G ∅ R = 0 := sum_empty
    unfold R at *
    omega
  refine ⟨count,?_⟩
  have upper : twice G T ≤ ∑ z ∈ H, twice G (W z) := by
    apply cover_twice
    · intro z _ x hx
      obtain ⟨xl,_,y,yr,yx,_⟩ := mem_filter.mp hx
      rw [eq]
      exact mem_filter.mpr ⟨xl,(inside_pos G).mpr ⟨y,yr,yx.symm⟩⟩
    intro x xt y yt xy
    obtain ⟨p,pr,xp⟩ := (inside_pos G).mp (show 0 < inside G R x by rw [just x xt];decide)
    obtain ⟨q,qr,yq⟩ := (inside_pos G).mp (show 0 < inside G R y by rw [just y yt];decide)
    obtain ⟨_,z,zs,dz,pz,qz,xz,yz⟩ := leaf_edge G h hn n b s pr qr
      (ts xt) (d.ld x (tl xt)) xp.symm (ts yt) (d.ld y (tl yt)) yq.symm xy
    exact ⟨z,(grade_rank G d z zs).2.2.1 dz,
      mem_filter.mpr ⟨tl xt,xz.symm,p,pr,xp.symm,pz⟩,mem_filter.mpr ⟨tl yt,yz.symm,q,qr,yq.symm,qz⟩⟩
  have a := across_diff G d.rs T
  have u := across_diff G d.ls T
  have v := across_diff G d.hs T
  rw [← d.eq] at v
  have e : across G T ∅ = 0 := by simp [across,inside]
  have p := across_diff G tl T
  rw [across_sym G T (L \ T)] at p
  have l : across G (L \ T) T ≤ (L.card-T.card)*6 := by
    rw [← card_sdiff_of_subset tl]
    exact ten_sum (fun _ t => (inside_mono G ts _).trans (d.ld _ (mem_sdiff.mp t).1).le)
  have q : across G T H ≤ across G H L := by
    rw [across_sym G T H]
    exact sum_le_sum (fun _ _ => inside_mono G tl _)
  have t : across G T S = T.card*6 := ten_uniform (fun _ xt => d.ld _ (tl xt))
  rw [sum_add_distrib]
  change 5*T.card ≤ 6*(L.card-T.card) + (across G H L + ∑ z ∈ H, twice G (W z))
  change across G T T ≤ _ at upper
  unfold R at tj
  omega

lemma third_two (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 19 ≤ Fintype.card V) {A S : Finset V}
    (b : LevelBounds G A) (s : Level G A S 3)
    (sc : S.card = 13) (se : twice G S = 78) : (roots G S).card ≤ 2 := by
  by_contra! low
  obtain ⟨L,H,E,d⟩ := grades G h b s (by decide)
  obtain ⟨rfl,cases19⟩ := small_rank G h hn n b s d sc se low
  let R := roots G S
  let T := touches G L R
  let W := guarded G L R
  let u := fun x => inside G L x + twice G (W x)
  obtain ⟨tc,press⟩ := wing_pressure G h hn (by omega) b s d (T:=T) rfl
  change T.card + across G H R = R.card*5 at tc
  change 5*T.card ≤ 6*(L.card-T.card) + ∑ z ∈ H, u z at press
  have rc : R.card = 3 ∨ R.card = 4 := cases19.imp And.left And.left
  have lb : ∀ z ∈ H, 2 ≤ inside G R z ∧
      (inside G R z = 2 → H.card=3) ∧ (across G H R = 9 → 3 ≤ inside G R z) := by
    intro z zh
    have t := ten_sum (fun i (_ : i ∈ H.erase z) => inside_card G R i)
    rw [card_erase_of_mem zh] at t
    have eq : across G H R = _ := (sum_erase_add H (inside G R) zh).symm
    rcases rc with c|c <;> rw [c] at t <;> unfold R at * <;> omega
  have local19 : ∀ z ∈ H, 2*u z + 11*inside G R z ≤ 52 ∧
      (3 ≤ inside G R z → u z ≤ 9) ∧
      (3 ≤ inside G R z → 2 ≤ inside G H z → u z ≤ 4) := by
    intro z zh
    obtain ⟨m,t,_⟩ := lb z zh
    have a := grade_degree G d zh
    have k := inside_card G R z
    have big : 3 ≤ inside G R z → 1 ≤ inside G H z :=
      fun hz => high_nonempty G h hn (by omega) b s d zh hz
    have sub : W z ⊆ links G L z := fun _ i =>
      mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.1⟩
    have le := card_le_card sub
    rw [link_card] at le
    change inside G R z + _ + _ ≤ 7 at a
    have cap : (W z).card ≤ 4 := by
      by_cases p : inside G R z = 2
      · exact guarded_bound G b s d rfl (by omega) (t p) zh (by unfold R at *;omega)
      omega
    obtain ⟨w1,w2,w3⟩ := short_wing G h hn (by omega)
      (fun _ v => (mem_filter.mp (sub v)).2) cap
    unfold u
    omega
  have sum := sum_le_sum (fun z zh => (local19 z zh).1)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at sum
  change 2*(∑ z∈H,u z)+11*across G H R ≤ H.card*52 at sum
  have C : across G H R = 9 := by unfold R at *; omega
  have heavy : ∃ z ∈ H, 2 ≤ inside G H z := by
    by_contra! no
    have q : twice G H = H.card*1 := by
      apply ten_uniform
      intro z zh
      exact le_antisymm (Nat.le_of_lt_succ (no z zh))
        (high_nonempty G h hn (by omega) b s d zh ((lb z zh).2.2 C))
    obtain ⟨k,kp⟩ := twice_even G H
    unfold R at *
    omega
  obtain ⟨z,zh,big⟩ := heavy
  have m := (local19 z zh).2.2 ((lb z zh).2.2 C) big
  have t := ten_sum (fun i (hi : i ∈ H.erase z) =>
    (local19 i (mem_of_mem_erase hi)).2.1 ((lb i (mem_of_mem_erase hi)).2.2 C))
  rw [card_erase_of_mem zh] at t
  have eq := sum_erase_add H u zh
  unfold R at *
  omega

end
end OMA.S_ban_linial_internal_partitions_eight_regular

namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical

section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The outside of a tight twelve-set has seven vertices and fourteen edges. -/
lemma outside19 (h : Eight G) (n : Fintype.card V = 19) {A J : Finset V}
    (b : LevelBounds G A) (s : Level G A J 2) (e : twice G A = 48) :
    Jᶜ.card = 7 ∧ twice G Jᶜ = 28 := by
  have := s.size
  have := s.edges
  have := b.ord
  have c := degree_count G h Jᶜ
  rw [cut_symm, card_compl] at c
  have := degree_count G h J
  rw [card_compl]
  omega

omit [Fintype V] in
lemma join_inside {U W : Finset V} (dis : Disjoint U W) (v : V) :
    inside G (U ∪ W) v = inside G U v + inside G W v := by
  unfold inside
  rw [sum_union dis]

omit [Fintype V] in
lemma point_inside {U : Finset V} {x : V} (hx : x ∉ U) (v : V) :
    inside G (insert x U) v = (if G.Adj v x then 1 else 0) + inside G U v := by
  unfold inside
  rw [sum_insert hx]

omit [Fintype V] in
lemma independent_inside {U : Finset V} (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
    (x : V) (hx : x ∈ U) : inside G U x = 0 := by
  exact Nat.eq_zero_of_not_pos fun pos => by
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp pos
    exact ind x hx y hy xy

/-- A common set of four low neighbours of adjacent sixes would become
    four low vertices at the next level, by switching to the complement. -/
lemma four_switch19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V}
    (b : LevelBounds G A) (s : Level G A J 2) (e : twice G A = 48)
    {x y : V} (xj : x ∈ J) (yj : y ∈ J)
    (dx : inside G J x = 6) (dy : inside G J y = 6) (xy : G.Adj x y)
    {K : Finset V} (k : K ⊆ roots G J) (kc : K.card = 4)
    (ax : ∀ z ∈ K, G.Adj x z) (ay : ∀ z ∈ K, G.Adj y z) : False := by
  obtain ⟨fc,fe⟩ := outside19 G h n b s e
  have kj : K ⊆ J := k.trans (filter_subset _ _)
  have kd : Disjoint K Jᶜ := disjoint_left.mpr fun _ hk hf => mem_compl.mp hf (kj hk)
  have ik : ∀ i ∈ K, inside G K i = 0 :=
    independent_inside G fun _ u _ v => level_indep G b s (by decide) (k u) (k v)
  have kf : ∀ i ∈ K, inside G Jᶜ i = 3 := by
    intro i hi
    have := inside_add G h i J
    have := (mem_filter.mp (k hi)).2
    omega
  have notin : ∀ z ∈ J, inside G J z = 6 → z ∉ K ∪ Jᶜ := by
    intro z hz dz u
    rcases mem_union.mp u with l|r
    · have := (mem_filter.mp (k l)).2
      omega
    · exact mem_compl.mp r hz
  have yo := notin y yj dy
  have xo : x ∉ insert y (K ∪ Jᶜ) :=
    fun m => (mem_insert.mp m).elim xy.ne (notin x xj dx)
  have total : ∀ z, inside G J z = 6 → (∀ i ∈ K, G.Adj z i) →
      inside G (K ∪ Jᶜ) z = 6 := by
    intro z dz az
    have zt : links G K z = K := filter_eq_self.mpr az
    have ds := link_card G K z
    rw [zt,kc] at ds
    have := inside_add G h z J
    rw [join_inside G kd]
    omega
  let W := insert x (insert y (K ∪ Jᶜ))
  have wc : W.card = 13 := by
    unfold W
    rw [card_insert_of_notMem xo,card_insert_of_notMem yo,card_union_of_disjoint kd,kc,fc]
  have we : twice G W = 78 := by
    have kk : twice G K = K.card * 0 := ten_uniform ik
    have kt : across G K Jᶜ = K.card * 3 := ten_uniform kf
    unfold W
    rw [twice_insert G xo,twice_insert G yo,point_inside G yo,if_pos xy,
      total x dx ax,total y dy ay,twice_union G kd,kk,kt,kc,fe]
  have sub : K ⊆ roots G W := by
    intro z hz
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hz)),?_⟩
    unfold W
    rw [point_inside G xo,point_inside G yo,if_pos (ax z hz).symm,if_pos (ay z hz).symm,
      join_inside G kd,ik z hz,kf z hz]
  have next : Level G A W 3 := ⟨by have := b.ord; omega, by omega⟩
  have := third_two G h hn (by omega) b next wc we
  have := card_le_card sub
  omega

/-- The two-cover argument used for order 20 works at order 19 after
    replacing its last step by the switch to a thirteen-set. -/
lemma links19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V}
    (b : LevelBounds G A) (s : Level G A J 2) (e : twice G A = 48)
    {x : V} (xj : x ∈ J) (dx : inside G J x = 6) :
    inside G (roots G J) x ≤ 3 := by
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have p : PairLayer G R (J \ R) := by
    constructor
    · intro i hi
      have no := independent_inside G (U := R)
        (fun _ u _ v => level_indep G b s (by decide) u v) i hi
      have t := inside_split G sub i
      rw [no,add_zero] at t
      exact t.symm.trans (mem_filter.mp hi).2
    · intro a ha da i hi j hj ne ia ja
      obtain ⟨y,yj,dy,iy,jy,ay⟩ := common_light G h hn (by omega) b s hi hj ne
        (mem_sdiff.mp ha).1 ((inside_split G sub a).trans da) ia ja
      have yr : y ∉ R := fun hy => by
        have : inside G J y = 5 := (mem_filter.mp hy).2
        omega
      exact ⟨y,mem_sdiff.mpr ⟨yj,yr⟩,(inside_split G sub y).symm.trans dy,ay,iy,jy⟩
  have xr : x ∉ R := fun hx => by
    have : inside G J x = 5 := (mem_filter.mp hx).2
    omega
  by_contra! low
  obtain ⟨y,yb,dy,xy,t⟩ := pair_mate G p (mem_sdiff.mpr ⟨xj,xr⟩)
    ((inside_split G sub x).symm.trans dx) low
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq
    (show 4 ≤ (links G R x).card by rw [link_card]; exact low)
  have tr : T ⊆ R := ts.trans (filter_subset _ _)
  exact four_switch19 G h hn n b s e xj (mem_sdiff.mp yb).1 dx
    ((inside_split G sub y).trans dy) xy tr tc
    (fun _ u => (mem_filter.mp (ts u)).2)
    (fun i u => (t i (tr u) (mem_filter.mp (ts u)).2.symm).symm)

/-- A tight twelve-set consists of four fives and eight sixes. -/
lemma four19 (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V}
    (b : LevelBounds G A) (s : Level G A J 2) (e : twice G A = 48) :
    (roots G J).card = 4 ∧ ∀ x ∈ J \ roots G J, inside G J x = 6 := by
  obtain ⟨L,H,E,d⟩ := grades G h b s (by decide)
  obtain ⟨sz,mass,count⟩ := grade_count G d
  have := b.ord
  have := s.size
  have := s.edges
  have l : across G L (roots G J) ≤ L.card*3 :=
    ten_sum fun i hi => links19 G h hn n b s e (mem_sdiff.mp (d.ls hi)).1 (d.ld i hi)
  have u : across G H (roots G J) ≤ H.card*7 :=
    ten_sum fun i hi => (inside_mono G d.rs i).trans (d.hd i hi).le
  have v : across G E (roots G J) ≤ E.card*8 :=
    ten_sum fun i hi => (inside_mono G d.rs i).trans (d.ed i hi).le
  have rc : (roots G J).card ≤ 5 := by omega
  have u' : across G H (roots G J) ≤ H.card*5 :=
    ten_sum fun i _ => (inside_card G _ i).trans rc
  refine ⟨by omega,?_⟩
  intro x xj
  apply d.ld
  have := card_sdiff_of_subset d.rs
  exact (eq_of_subset_of_card_le d.ls (by omega)).symm ▸ xj

end
end OMA.S_ban_linial_internal_partitions_eight_regular

namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical

section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Nineteen
def val (f : V → Fin 8) (x : V) : ℕ := 2^(f x).val

def wt (f : V → Fin 8) (S : Finset V) (x : V) : ℕ :=
  ∑ y ∈ S, if G.Adj x y then val f y else 0

def energy (W : V → ℕ) (f : V → Fin 8) (S : Finset V) : ℕ :=
  ∑ x ∈ S, val f x * (2 * W x + wt G f S x)

lemma energy_step {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) (f : V → Fin 8) {S : Finset V} {x : V}
    (hx : x ∉ S) :
    energy G W f (insert x S) =
      energy G W f S + 2 * (val f x * (W x + wt G f S x)) := by
  have a : ∀ y, wt G f (insert x S) y = wt G f S y +
      if G.Adj x y then val f x else 0 := by
    intro y
    unfold wt
    rw [sum_insert hx,add_comm]
    simp only [G.adj_comm y x]
  have b : (∑ y ∈ S, val f y * (2 * W y + wt G f (insert x S) y)) =
      energy G W f S + val f x * wt G f S x := by
    unfold energy
    conv => rhs; rhs; rw [wt,mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [a,← add_assoc,mul_add]
    split <;> simp [mul_comm]
  unfold energy
  rw [sum_insert hx,b,a,if_neg (G.loopless.irrefl x),add_zero]
  change val f x * _ + (energy G W f S + _) = energy G W f S + _
  rw [mul_add (val f x),mul_left_comm (val f x),mul_add (val f x)]
  omega

lemma energy_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) (f : V → Fin 8) {S : Finset V} {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (ne : x ≠ y) :
    energy G W f (insert x (insert y S)) =
      energy G W f S + 2 * (val f y * (W y + wt G f S y)) +
      2 * (val f x * (W x + wt G f S x)) +
      (if G.Adj x y then 2 * (val f x * val f y) else 0) := by
  rw [energy_step G W f (show x ∉ insert y S by simp [ne,hx]),energy_step G W f hy]
  have a : wt G f (insert y S) x = wt G f S x + if G.Adj x y then val f y else 0 := by
    rw [wt,sum_insert hy,add_comm,wt]
  rw [a,← add_assoc (W x),mul_add (val f x)]
  split <;> simp [mul_add,add_assoc]

lemma energy_max_order {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℕ) {S : Finset V} {f : V → Fin 8}
    (opt : ∀ g : V → Fin 8, Set.InjOn g ↑S → energy G W g S ≤ energy G W f S)
    (inj : Set.InjOn f ↑S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (lt : f x < f y) :
    W x + wt G f ((S.erase x).erase y) x ≤ W y + wt G f ((S.erase x).erase y) y := by
  let T := (S.erase x).erase y
  let g := f ∘ Equiv.swap x y
  have ne : x ≠ y := fun e => (ne_of_lt lt) (congrArg f e)
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have tx : x ∉ T := fun h => (notMem_erase _ _) (mem_erase.mp h).2
  have ty : y ∉ T := notMem_erase _ _
  have eq : insert x (insert y T) = S := by
    dsimp [T]
    rw [insert_erase hy',insert_erase hx]
  have st : ∀ z ∈ S, Equiv.swap x y z ∈ S := by
    intro z hz
    by_cases zx : z=x
    · simpa [zx] using hy
    by_cases zy : z=y
    · simpa [zy] using hx
    rwa [Equiv.swap_apply_of_ne_of_ne zx zy]
  have gi : Set.InjOn g ↑S := by
    intro i hi j hj e
    exact (Equiv.swap x y).injective (inj (st i hi) (st j hj) e)
  have same : ∀ z ∈ T, val g z = val f z := by
    intro z hz
    obtain ⟨zy,hz'⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp hz').1
    simp [val,g,Equiv.swap_apply_of_ne_of_ne zx zy]
  have sw : ∀ i, wt G g T i = wt G f T i := by
    intro i
    exact sum_congr rfl fun z hz => by rw [same z hz]
  have se : energy G W g T = energy G W f T := by
    exact sum_congr rfl fun z hz => by rw [same z hz,sw]
  have s := opt g gi
  rw [← eq,energy_two G W g tx ty ne,energy_two G W f tx ty ne,se,sw,sw] at s
  have gx : val g x = val f y := by simp [val,g]
  have gy : val g y = val f x := by simp [val,g]
  rw [gx,gy,mul_comm (val f y) (val f x)] at s
  have l : val f x < val f y := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  by_contra! bad
  let A := W x + wt G f T x
  let B := W y + wt G f T y
  have b : B < A := bad
  have q := Nat.mul_lt_mul_of_pos_left b (show 0 < val f y - val f x by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at q
  have l₁ := Nat.mul_le_mul_right A l.le
  have l₂ := Nat.mul_le_mul_right B l.le
  change energy G W f T + 2 * (val f x * B) + 2 * (val f y * A) + _ ≤
    energy G W f T + 2 * (val f y * B) + 2 * (val f x * A) + _ at s
  omega

lemma optimal_label (W : V → ℕ) {U : Finset V} (u : U.card = 8) :
    ∃ f : V → Fin 8, Set.InjOn f ↑U ∧ ∀ x ∈ U, ∀ y ∈ U, f x < f y →
      W x + wt G f ((U.erase x).erase y) x ≤ W y + wt G f ((U.erase x).erase y) y := by
  let e := Finset.equivFinOfCardEq u
  let f : V → Fin 8 := fun x => if h : x ∈ U then e ⟨x,h⟩ else 0
  have i : Set.InjOn f ↑U := by
    intro a ha b hb h
    dsimp [f] at h
    rw [dif_pos (show a ∈ U from ha),dif_pos (show b ∈ U from hb)] at h
    exact congrArg Subtype.val (e.injective h)
  obtain ⟨g,hg,hmax⟩ := exists_max_image
    (univ.filter (fun g : V → Fin 8 => Set.InjOn g ↑U))
    (fun g => energy G W g U) ⟨f,mem_filter.mpr ⟨mem_univ _,i⟩⟩
  have j := (mem_filter.mp hg).2
  exact ⟨g,j,fun _ hx _ hy lt =>
    energy_max_order G W (fun a ha => hmax a (mem_filter.mpr ⟨mem_univ _,ha⟩)) j hx hy lt⟩

def pack (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

def indices (m : ℕ) : Finset ℕ := (range 12).filter (fun i => m.testBit i)

def pick {V : Type} [DecidableEq V] (e : ℕ → V) (m : ℕ) : Finset V := (indices m).image e

def rowCode (e : ℕ → V) (i : ℕ) : ℕ :=
  pack ((range 12).filter (fun j => G.Adj (e i) (e j)))

lemma bit_pack (S : Finset ℕ) (j : ℕ) : (pack S).testBit j = true ↔ j ∈ S := by
  induction S using Finset.strongInductionOn generalizing j with
  | _ S ih =>
    by_cases pos : S.Nonempty
    · obtain ⟨i,hi,le⟩ := exists_max_image S id pos
      have h := ih (S.erase i) (erase_ssubset hi)
      have small : pack (S.erase i) < 2^i := by
        apply Nat.lt_pow_two_of_testBit
        intro k ge
        apply Bool.eq_false_iff.mpr
        intro q
        obtain ⟨ne,hk⟩ := mem_erase.mp ((h k).mp q)
        have a : k ≤ i := le k hk
        omega
      have e : pack S = pack (S.erase i) ||| 2^i := by
        rw [Nat.or_two_pow_eq_add_of_lt small,add_comm]
        unfold pack
        exact (add_sum_erase _ _ hi).symm
      rw [e,Nat.testBit_or,Bool.or_eq_true,h,Nat.testBit_two_pow,decide_eq_true_eq,mem_erase]
      exact ⟨by rintro (a|rfl); exact a.2; exact hi,
        fun hj => if he : j=i then Or.inr he.symm else Or.inl ⟨he,hj⟩⟩
    · rw [not_nonempty_iff_eq_empty.mp pos]
      simp [pack]

lemma bit_row {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) (i j : ℕ) :
    (rowCode G e i).testBit j = true ↔ j < 12 ∧ G.Adj (e i) (e j) := by
  rw [rowCode,bit_pack,mem_filter,mem_range]

lemma idx (m i : ℕ) : i ∈ indices m ↔ i < 12 ∧ m.testBit i = true := by
  rw [indices,mem_filter,mem_range]

lemma idx_and (m n : ℕ) : indices (m &&& n) = indices m ∩ indices n := by
  ext i
  simp only [idx,mem_inter,Nat.testBit_and,Bool.and_eq_true]
  tauto

lemma idx_or (m n : ℕ) : indices (m ||| n) = indices m ∪ indices n := by
  ext i
  simp only [idx,mem_union,Nat.testBit_or,Bool.or_eq_true]
  tauto

lemma idx_range {n : ℕ} (le : n ≤ 12) : indices (2^n-1) = range n := by
  ext i
  rw [idx,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,mem_range]
  omega

lemma idx_one {i : ℕ} (le : i < 12) : indices (2^i) = {i} := by
  ext j
  rw [idx,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  omega

lemma pick_card {V : Type} [DecidableEq V] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12)) (m : ℕ) :
    (pick e m).card = (indices m).card :=
  card_image_of_injOn (inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from
    fun _ hi => (mem_filter.mp hi).1))

lemma idx_row {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) (i m : ℕ) :
    indices (rowCode G e i &&& m) = (indices m).filter (fun j => G.Adj (e i) (e j)) := by
  ext j
  simp only [idx,Nat.testBit_and,Bool.and_eq_true,bit_row,mem_filter]
  tauto

lemma idx_deg {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12)) (i m : ℕ) :
    (indices (rowCode G e i &&& m)).card = inside G (pick e m) (e i) := by
  rw [idx_row,inside,pick,sum_image]
  · rw [sum_boole,Nat.cast_id]
  · exact inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from fun _ hi => (mem_filter.mp hi).1)

lemma pack_row {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) (i m : ℕ) :
    pack (indices (rowCode G e i &&& m)) = rowCode G e i &&& m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bit_pack,idx]
  simp only [Nat.testBit_and,Bool.and_eq_true,bit_row]
  tauto

lemma pick_degree_weight {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12))
    {f : V → Fin 8} (inv : ∀ i < 8, (f (e i)).val = i) (i m : ℕ)
    (sub : indices m ⊆ range 8) :
    wt G f (pick e m) (e i) = rowCode G e i &&& m := by
  rw [← pack_row G e i m,idx_row,pack,sum_filter,wt,pick,sum_image]
  · apply sum_congr rfl
    intro j hj
    simp only [val,inv j (mem_range.mp (sub hj))]
  · exact inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from fun _ hi => (mem_filter.mp hi).1)

def avoid (i j : ℕ) : ℕ := (2^8-1) ^^^ (2^i ||| 2^j)

lemma irange : indices 255 = range 8 := idx_range (by decide : 8 ≤ 12)

lemma avoid_indices {i j : ℕ} (hi : i<8) (hj : j<8) :
    indices (avoid i j) = ((range 8).erase i).erase j := by
  ext k
  unfold avoid
  rw [idx,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,
    Nat.testBit_two_pow,mem_erase,mem_erase,mem_range]
  by_cases a : k=i
  · subst k
    simp [hi]
  by_cases b : k=j
  · subst k
    simp [hj]
  simp [a,b,Ne.symm a,Ne.symm b]
  omega

lemma pick_inj {V : Type} [DecidableEq V] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12))
    {i : ℕ} (hi : i<12) {m : ℕ} :
    e i ∈ pick e m ↔ i ∈ indices m := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem e h⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  exact (inj (mem_filter.mp hj).1 (mem_range.mpr hi) he) ▸ hj

lemma pick_avoid {V : Type} [DecidableEq V] {e : ℕ → V} (inj : Set.InjOn e ↑(range 12))
    {i j : ℕ} (hi : i<8) (hj : j<8) :
    pick e (avoid i j) = ((pick e 255).erase (e i)).erase (e j) := by
  unfold pick
  rw [irange,avoid_indices hi hj]
  ext x
  simp only [mem_image,mem_erase,mem_range]
  constructor
  · rintro ⟨k,⟨kj,ki,hk⟩,rfl⟩
    have lt : ∀ l, l<8 → l ∈ range 12 := fun l e => mem_range.mpr (by omega)
    exact ⟨fun eq => kj (inj (lt k hk) (lt j hj) eq),
      fun eq => ki (inj (lt k hk) (lt i hi) eq),k,hk,rfl⟩
  · rintro ⟨xj,xi,k,hk,rfl⟩
    exact ⟨k,⟨fun a => xj (congrArg e a),fun a => xi (congrArg e a),hk⟩,rfl⟩

def tally (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,m => tally f n m + if m.testBit n then f n else 0

def count6 (m : ℕ) : ℕ :=
  (5266721624626081916652898579601397356032429460333936579656 >>> ((m % 64)*3)) &&& 7

def pop (m : ℕ) := count6 m + count6 (m >>> 6)

lemma tally_sum (f : ℕ → ℕ) (n m : ℕ) :
    tally f n m = ∑ i ∈ (range n).filter (fun i => m.testBit i), f i := by
  rw [sum_filter]
  induction n with
  | zero => simp [tally]
  | succ n h => rw [tally,h,sum_range_succ]

lemma count6_correct : ∀ k : Fin 64, count6 k = tally (fun _ => 1) 6 k := by
  decide +kernel

lemma tally_mod (m : ℕ) : tally (fun _ => 1) 6 m = count6 m := by
  have q := count6_correct (⟨m%64,Nat.mod_lt _ (by decide)⟩ : Fin 64)
  change count6 (m%64) = tally _ 6 (m%64) at q
  have h : count6 (m%64) = count6 m := by simp [count6]
  rw [← h,q,tally_sum,tally_sum]
  apply sum_congr _ (fun i _ => rfl)
  ext i
  simp only [mem_filter,mem_range]
  rw [show (64:ℕ) = 2^6 by decide,Nat.testBit_mod_two_pow]
  simp

lemma pop_count (m : ℕ) : pop m = (indices m).card := by
  have h : tally (fun _ => 1) 12 m = (indices m).card := by
    rw [tally_sum,indices,sum_const,smul_eq_mul,mul_one]
  rw [← h,pop,← tally_mod,← tally_mod]
  simp only [tally,Nat.testBit_shiftRight,← add_assoc,add_zero]

def row (a i : ℕ) := (a >>> (12*i)) &&& (2^12-1)

def cnt (a m i : ℕ) := pop (row a i &&& m)

def Below (a b : ℕ) : Prop := ∀ i : ℕ, a.testBit i = true → b.testBit i = true

lemma Below.and_right {a b : ℕ} (h : Below a b) (m : ℕ) :
    Below (a &&& m) (b &&& m) := by
  intro i
  simp only [Nat.testBit_and,Bool.and_eq_true]
  exact fun e => ⟨h i e.1,e.2⟩

lemma Below.le {a b : ℕ} (h : Below a b) : a ≤ b := Nat.le_of_testBit h

lemma Below.sub {a b : ℕ} (h : Below a b) : indices a ⊆ indices b := by
  intro i hi
  rw [idx] at hi ⊢
  exact ⟨hi.1,h i hi.2⟩

lemma Below.count {a b : ℕ} (h : Below a b) : pop a ≤ pop b := by
  rw [pop_count,pop_count]
  exact card_le_card h.sub

lemma row_bit (a i j : ℕ) : (row a i).testBit j = true ↔
    j<12 ∧ a.testBit (12*i+j) = true := by
  simp only [row,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq,and_comm]

def Fits (e : ℕ → V) (a b : ℕ) : Prop :=
  ∀ i < 12, Below (row a i) (rowCode G e i) ∧ Below (rowCode G e i) (row b i)

lemma fits_degrees {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (inj : Set.InjOn e ↑(range 12))
    (h : Fits G e a b) (m i : ℕ) (hi : i<12) :
    cnt a m i ≤ inside G (pick e m) (e i) ∧ inside G (pick e m) (e i) ≤ cnt b m i := by
  rw [← idx_deg G inj i m,← pop_count]
  exact ⟨((h i hi).1.and_right m).count,((h i hi).2.and_right m).count⟩

def edgeMask (i j : ℕ) : ℕ := 2^(12*i+j) ||| 2^(12*j+i)

lemma mask_bit {i j r t : ℕ} (hi : i<12) (hj : j<12) (ht : t<12) :
    (edgeMask i j).testBit (12*r+t) = true ↔ r=i ∧ t=j ∨ r=j ∧ t=i := by
  simp only [edgeMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
  omega

def strip (b m : ℕ) : ℕ := b ^^^ (b &&& m)

lemma strip_bit (b m i : ℕ) :
    (strip b m).testBit i = true ↔ b.testBit i = true ∧ ¬ m.testBit i = true := by
  unfold strip
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases b.testBit i <;> cases m.testBit i <;> decide

lemma fits_branch {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (h : Fits G e a b)
    {i j : ℕ} (hi : i<12) (hj : j<12) :
    Fits G e (a ||| edgeMask i j) b ∨ Fits G e a (strip b (edgeMask i j)) := by
  by_cases adj : G.Adj (e i) (e j)
  · left
    intro r hr
    refine ⟨?_,(h r hr).2⟩
    intro t ht
    rw [row_bit,Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with ⟨u,w|w⟩
    · exact (h r hr).1 t ((row_bit _ _ _).mpr ⟨u,w⟩)
    rw [bit_row]
    refine ⟨u,?_⟩
    rcases (mask_bit hi hj u).mp w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact adj
    · exact adj.symm
  right
  intro r hr
  refine ⟨(h r hr).1,?_⟩
  intro t ht
  have u := (h r hr).2 t ht
  rw [bit_row] at ht
  rw [row_bit] at u
  rw [row_bit,strip_bit,mask_bit hi hj ht.1]
  refine ⟨ht.1,u.2,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact adj ht.2
  exact adj ht.2.symm

def fullBoard := (2^144-1) ^^^ ((2^156-1)/8191)

lemma start_ok : (List.range 12).all (fun i =>
    (List.range 12).all (fun j => decide (i = j) || (row fullBoard i).testBit j)) = true := by
  decide +kernel

lemma fits_start {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (e : ℕ → V) : Fits G e 0 fullBoard := by
  intro i hi
  constructor
  · intro j hj
    simp [row] at hj
  · intro j hj
    obtain ⟨le,adj⟩ := (bit_row G e i j).mp hj
    have q := List.all_eq_true.mp (List.all_eq_true.mp start_ok i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr le)
    obtain ij|y := (Bool.or_eq_true _ _).mp q
    · exact (adj.ne (congrArg e (of_decide_eq_true ij))).elim
    exact y

def readCode (chunks : ℕ → ℕ) (pos : ℕ) : ℕ :=
  (chunks (pos/256) >>> (24*(pos%256))) % 16777216

lemma pick_subtract {V : Type} [DecidableEq V] (e : ℕ → V) (inj : Set.InjOn e ↑(range 12)) (m n : ℕ) :
    pick e (strip m n) = pick e m \ pick e n := by
  have s : indices (strip m n) = indices m \ indices n := by
    ext i
    simp only [idx,strip_bit,mem_sdiff]
    tauto
  unfold pick
  rw [s]
  ext x
  constructor
  · rintro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨mi,ni⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ mi,?_⟩
    rintro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    exact ni ((inj (mem_filter.mp hj).1 (mem_filter.mp mi).1 eq) ▸ hj)
  · rintro hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun h => hn (mem_image_of_mem _ h)⟩,rfl⟩

lemma pick_or {V : Type} [DecidableEq V] (e : ℕ → V) (m n : ℕ) : pick e (m ||| n) = pick e m ∪ pick e n := by
  rw [pick,idx_or,image_union]
  rfl

lemma pick_single {V : Type} [DecidableEq V] (e : ℕ → V) {i : ℕ} (hi : i<12) : pick e (2^i) = {e i} := by
  rw [pick,idx_one hi,image_singleton]

def each (m : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range 12).all (fun i => (!m.testBit i) || p i)

lemma each_true {m : ℕ} {p : ℕ → Bool} :
    each m p = true ↔ ∀ i ∈ indices m, p i = true := by
  simp only [each,List.all_eq_true,List.mem_range,idx,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro h i ⟨hi,hj⟩
    exact (h i hi).resolve_left (by simp [hj])
  intro h i hi
  cases w : m.testBit i
  · exact Or.inl rfl
  exact Or.inr (h i ⟨hi,w⟩)

end Nineteen
namespace Nineteen
def mark (r : Fin 4 → V) (x : V) : ℕ :=
  (if G.Adj x (r 0) then 1 else 0) + (if G.Adj x (r 1) then 2 else 0) +
    (if G.Adj x (r 2) then 4 else 0) + (if G.Adj x (r 3) then 8 else 0)

def marks (U : Finset V) (r : Fin 4 → V) :=
  ∑ x ∈ U, 9^(15 - mark G r x)

structure Canon (U R : Finset V) (e : ℕ → V) (r : Fin 4 → V) : Prop where
  inj : Set.InjOn e ↑(range 12)
  main : pick e 255 = U
  more : ∀ i : Fin 4, e (8+i.val) = r i
  root : ∀ i : Fin 4, r i ∈ R
  peak : ∀ i j : Fin 4, marks G U (r ∘ Equiv.swap i j) ≤ marks G U r
  order : ∀ i j : ℕ, i < j → j < 8 →
    256*mark G r (e i) + (rowCode G e i &&& avoid i j) ≤
    256*mark G r (e j) + (rowCode G e j &&& avoid i j)

lemma canon_exists {U R : Finset V} (u : U.card = 8) (rc : R.card = 4)
    (dis : Disjoint U R) : ∃ e r, Canon G U R e r := by
  let ρ := (Finset.equivFinOfCardEq rc).symm
  let rs := (univ : Finset (Fin 4 → V)).filter (fun r => Function.Injective r ∧ ∀ i, r i ∈ R)
  have ex : rs.Nonempty :=
    ⟨fun i => (ρ i).val,mem_filter.mpr ⟨mem_univ _,
      fun _ _ h => ρ.injective (Subtype.ext h),fun i => (ρ i).property⟩⟩
  obtain ⟨r,hr,optR⟩ := exists_max_image rs (marks G U) ex
  obtain ⟨ri,rr⟩ := (mem_filter.mp hr).2
  obtain ⟨f,inj,opt⟩ := optimal_label G (fun x => 256*mark G r x) u
  have sur : U.image f = univ := eq_univ_of_card _
    (by rw [card_image_of_injOn inj,u,Fintype.card_fin])
  have ev : ∀ i : ℕ, ∃ z : V, i<8 → z ∈ U ∧ (f z).val = i := by
    intro i
    by_cases h : i<8
    · obtain ⟨z,hz,eq⟩ := mem_image.mp (show (⟨i,h⟩ : Fin 8) ∈ U.image f by rw [sur];simp)
      exact ⟨z,fun _ => ⟨hz,congrArg Fin.val eq⟩⟩
    exact ⟨r 0,fun w => (h w).elim⟩
  choose g hg using ev
  let e := fun i => if i<8 then g i else r ⟨(i-8)%4,by omega⟩
  have h : ∀ i < 8, e i ∈ U ∧ (f (e i)).val = i := by
    intro i hi
    simpa [e,hi] using hg i hi
  have m : ∀ i : Fin 4, e (8+i.val) = r i := by
    intro i
    unfold e
    rw [if_neg (by omega)]
    apply congrArg r
    apply Fin.ext
    dsimp
    omega
  have t : ∀ i, 8 ≤ i → i<12 → ∃ j : Fin 4, i = 8+j.val ∧ e i = r j := by
    intro i lo hi
    let j : Fin 4 := ⟨i-8,by omega⟩
    have a : i = 8+j.val := by unfold j;dsimp;omega
    exact ⟨j,a,by rw [a,m]⟩
  have ie : Set.InjOn e ↑(range 12) := by
    intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    by_cases l : i<8
    · by_cases k : j<8
      · exact (h i l).2.symm.trans ((congrArg (fun z => (f z).val) eq).trans (h j k).2)
      obtain ⟨v,_,z⟩ := t j (by omega) b
      exact (disjoint_left.mp dis (h i l).1 ((eq.trans z).symm ▸ rr v)).elim
    obtain ⟨w,aw,q⟩ := t i (by omega) a
    by_cases k : j<8
    · exact (disjoint_left.mp dis (h j k).1 ((eq.symm.trans q).symm ▸ rr w)).elim
    obtain ⟨v,av,z⟩ := t j (by omega) b
    have wv := ri (q.symm.trans (eq.trans z))
    rw [aw,av,wv]
  have p : pick e 255 = U := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [irange] at hi
      exact (h i (mem_range.mp hi)).1
    rw [pick_card ie,irange,card_range,u]
  refine ⟨e,r,ie,p,m,rr,fun i j => optR _ (mem_filter.mpr ⟨mem_univ _,
    ri.comp (Equiv.swap i j).injective,fun _ => rr _⟩),?_⟩
  intro i j ij hj
  have hi := ij.trans hj
  have l : f (e i) < f (e j) := by
    change (f (e i)).val < (f (e j)).val
    rw [(h i hi).2,(h j hj).2]
    exact ij
  have z := opt _ (h i hi).1 _ (h j hj).1 l
  have a := pick_avoid ie hi hj
  rw [p] at a
  have sub : indices (avoid i j) ⊆ range 8 := by
    rw [avoid_indices hi hj]
    exact (erase_subset _ _).trans (erase_subset _ _)
  have w := pick_degree_weight G ie (f:=f) (fun k hk => (h k hk).2)
  rw [← a,w i _ sub,w j _ sub] at z
  exact z

end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V}
end Nineteen
namespace Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
lemma known {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (h : Fits G e a b) {i j : ℕ} (hi : i<12)
    (k : (row a i).testBit j = true) : G.Adj (e i) (e j) :=
  ((bit_row G e i j).mp ((h i hi).1 j k)).2

lemma possible {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {e : ℕ → V} {a b : ℕ} (h : Fits G e a b) {i j : ℕ} (hi : i<12) (hj : j<12)
    (k : G.Adj (e i) (e j)) : (row b i).testBit j = true :=
  (h i hi).2 j ((bit_row G e i j).mpr ⟨hj,k⟩)

end Nineteen
namespace Twelve19
open Nineteen
structure State (A J : Finset V) (e : ℕ → V) (r : Fin 4 → V) : Prop
    extends Canon G (J \ roots G J) (roots G J) e r where
  regular : Eight G
  none : ¬ ∃ part : V → Bool, IsInternal G part
  n : Fintype.card V = 19
  b : LevelBounds G A
  s : Level G A J 2
  ed : twice G A = 48

variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V}
lemma high (p : State G A J e r) {i : ℕ} (lo : 8 ≤ i) (hi : i < 12) :
    e i ∈ roots G J := by
  let j : Fin 4 := ⟨i-8,by omega⟩
  have a : i = 8+j.val := by dsimp [j];omega
  rw [a,p.more]
  exact p.root _

lemma low (p : State G A J e r) {i : ℕ} (hi : i < 8) :
    e i ∈ J \ roots G J := by
  rw [← p.main,pick_inj p.inj (by omega : i<12),irange,mem_range]
  exact hi

lemma main_j (p : State G A J e r) : pick e 4095 = J := by
  have m : indices 4095 = range 12 := idx_range (by decide : 12 ≤ 12)
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [m,mem_range] at hi
    by_cases k : i<8
    · exact (mem_sdiff.mp (low G p k)).1
    exact (mem_filter.mp (high G p (by omega) hi)).1
  have := p.n
  have := p.b.ord
  have := p.s.size
  rw [pick_card p.inj,m,card_range]
  omega

lemma main_r (p : State G A J e r) : pick e 3840 = roots G J := by
  have q := pick_subtract e p.inj 4095 255
  rw [main_j G p,p.main,Finset.sdiff_sdiff_eq_self (show roots G J ⊆ J from filter_subset _ _)] at q
  exact q

lemma deg_lo (p : State G A J e r) {i : ℕ} (hi : i<8) : inside G J (e i) = 6 :=
  (four19 G p.regular p.none p.n p.b p.s p.ed).2 _ (low G p hi)

lemma deg_all (p : State G A J e r) {i : ℕ} (hi : i<12) :
    inside G J (e i) = if i < 8 then 6 else 5 := by
  split
  · exact deg_lo G p ‹_›
  · exact (mem_filter.mp (high G p (by omega) hi)).2

lemma deg_high (p : State G A J e r) {i : ℕ} (lo : 8 ≤ i) (hi : i<12) :
    inside G (pick e 255) (e i) = 5 := by
  have q := high G p lo hi
  have no : inside G (roots G J) (e i) = 0 := Nat.eq_zero_of_not_pos (fun t => by
    obtain ⟨x,hx,ix⟩ := (inside_pos G).mp t
    exact level_indep G p.b p.s (by decide) q hx ix)
  have d := inside_split G (show roots G J ⊆ J from filter_subset _ _) (e i)
  rw [p.main,← Nat.add_zero (inside G (J \ roots G J) (e i)),← no,← d]
  exact (mem_filter.mp q).2

end Twelve19
namespace Twelve19
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
lemma pick_core (p : State G A J e r) (h : Fits G e a b) {m : ℕ}
    (mc : pop m = 4)
    (t : each (strip 4095 m) (fun i =>
      decide (4 ≤ cnt a (strip 4095 m) i ∨ cnt b m i + 4 ≤ if i<8 then 6 else 5)) = true) :
    False := by
  let D := pick e m
  have dj : D ⊆ J := by
    rw [← main_j G p]
    exact image_mono e (show indices m ⊆ indices 4095 by
      rw [show indices 4095 = range 12 from idx_range (by decide : 12 ≤ 12)]
      exact filter_subset _ _)
  have dc : D.card = 4 := by rw [pop_count] at mc;exact (pick_card p.inj _).trans mc
  have n := p.n
  have := p.s.size
  have := p.b.ord
  have sz : (J \ D).card = 8 := by rw [card_sdiff_of_subset dj];omega
  have q := pick_subtract e p.inj 4095 m
  rw [main_j G p] at q
  have c : Core G (J \ D) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro z hz
    rw [← show pick e (strip 4095 m) = J \ D from q] at hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have l := (idx _ _).mp hi |>.1
    rcases of_decide_eq_true (each_true.mp t i hi) with s|s
    · have v := (fits_degrees G p.inj h (strip 4095 m) i l).1
      rw [q] at v
      exact s.trans v
    have d := (fits_degrees G p.inj h m i l).2
    have g := inside_split G dj (e i)
    rw [deg_all G p l] at g
    change inside G D (e i) ≤ _ at d
    omega
  have cap := core_cap G p.regular p.none (J \ D) ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have le : (J \ D).card*4 ≤ twice G (J \ D) := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum c.2
  omega

lemma pick_pair (p : State G A J e r) (h : Fits G e a b) {x i j : ℕ}
    (hx : x<8) (li : 8 ≤ i) (hi : i<12) (lj : 8 ≤ j) (hj : j<12) (ne : i ≠ j)
    (xi : (row a x).testBit i = true) (xj : (row a x).testBit j = true)
    (no : row b x &&& row b i &&& row b j &&& 255 = 0) : False := by
  have hx' : x<12 := by omega
  obtain ⟨z,zj,dz,iz,jz,xz⟩ := common_light G p.regular p.none (by have := p.n;omega)
    p.b p.s (high G p li hi) (high G p lj hj)
    (fun eq => ne (p.inj (mem_range.mpr hi) (mem_range.mpr hj) eq))
    (mem_sdiff.mp (low G p hx)).1 (deg_lo G p hx)
    (known G h hx' xi).symm (known G h hx' xj).symm
  have zL : z ∈ J \ roots G J := mem_sdiff.mpr ⟨zj,fun hz => by
    have := (mem_filter.mp hz).2
    omega⟩
  rw [← p.main] at zL
  obtain ⟨t,ht,rfl⟩ := mem_image.mp zL
  obtain ⟨lt,tb⟩ := (idx _ _).mp ht
  have q := congrArg (fun w : ℕ => w.testBit t) no
  simp only [Nat.testBit_and,possible G h hx' lt xz,possible G h hi lt iz,
    possible G h hj lt jz,tb,Nat.zero_testBit] at q
  exact Bool.noConfusion q

lemma pick_tri (p : State G A J e r) (h : Fits G e a b) {x y i : ℕ}
    (hx : x<8) (hy : y<8) (li : 8 ≤ i) (hi : i<12)
    (xi : (row a x).testBit i = true) (yi : (row a y).testBit i = true)
    (xy : (row a x).testBit y = true)
    (no : row b x &&& row b y &&& (row b i ||| strip 3840 (2^i)) = 0) : False := by
  have hx' : x<12 := by omega
  have hy' : y<12 := by omega
  have ir := high G p li hi
  have ij := (mem_filter.mp ir).1
  have xx := light_root G ij (mem_sdiff.mp (low G p hx)).1 (deg_lo G p hx) (known G h hx' xi).symm
  have yy := light_root G ij (mem_sdiff.mp (low G p hy)).1 (deg_lo G p hy) (known G h hy' yi).symm
  have u := down_level G p.s ir
  have hm : Densest G A := p.b.top 0 (by decide)
  have := p.b.ord
  have := p.n
  obtain ⟨z,zu,dz,xz,yz⟩ := low_triangle G p.regular p.none hm (by omega)
    (by rw [card_compl];omega) u.size u.edges (Level.strong_deg G p.b u (by decide))
    (mem_filter.mp xx).1 (mem_filter.mp yy).1 (mem_filter.mp xx).2 (mem_filter.mp yy).2 (known G h hx' xy)
  obtain ⟨zi,zj⟩ := mem_erase.mp zu
  rw [← main_j G p] at zj
  obtain ⟨t,ht,rfl⟩ := mem_image.mp zj
  have lt := ((idx _ _).mp ht).1
  have tb : (row b i ||| strip 3840 (2^i)).testBit t = true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases a : G.Adj (e i) (e t)
    · exact Or.inl (possible G h hi lt a)
    have k := inside_erase G ij (e t)
    rw [if_neg a] at k
    have m : e t ∈ roots G J := mem_filter.mpr ⟨mem_of_mem_erase zu,by omega⟩
    rw [← main_r G p] at m
    have bt := ((idx _ _).mp ((pick_inj p.inj lt).mp m)).2
    have it : i ≠ t := fun h => zi (congrArg e h.symm)
    right
    rw [strip_bit,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨bt,it⟩
  have q := congrArg (fun w : ℕ => w.testBit t) no
  simp only [Nat.testBit_and,possible G h hx' lt xz,possible G h hy' lt yz,tb,Nat.zero_testBit] at q
  exact Bool.noConfusion q

end Twelve19
namespace Twelve19
open Nineteen
variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
def tag (w : ℕ) (s : Fin 4 → Fin 4) : ℕ :=
  (if w.testBit (8+(s 0).val) then 1 else 0) +
  (if w.testBit (8+(s 1).val) then 2 else 0) +
  (if w.testBit (8+(s 2).val) then 4 else 0) +
  (if w.testBit (8+(s 3).val) then 8 else 0)

lemma tag_mono {u v : ℕ} (h : Below u v) (s : Fin 4 → Fin 4) : tag u s ≤ tag v s := by
  have l : ∀ i : Fin 4, ∀ n : ℕ,
      (if u.testBit (8+(s i).val) then n else 0) ≤
      (if v.testBit (8+(s i).val) then n else 0) := by
    intro i n
    split
    · rw [if_pos (h _ ‹_›)]
    exact Nat.zero_le _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (l _ _) (l _ _)) (l _ _)) (l _ _)

lemma tag_eq (p : State G A J e r) (i : ℕ) (s : Fin 4 → Fin 4) :
    tag (rowCode G e i) s = mark G (r ∘ s) (e i) := by
  have l : ∀ j : Fin 4, (rowCode G e i).testBit (8+j.val) = true ↔ G.Adj (e i) (r j) := by
    intro j
    rw [bit_row,p.more,and_iff_right (by omega)]
  simp only [tag,mark,l,Function.comp_apply]

def price (a : ℕ) (s : Fin 4 → Fin 4) := tally (fun i => 9^(15 - tag (row a i) s)) 8 255

lemma price_bound (p : State G A J e r) (h : Fits G e a b) (s : Fin 4 → Fin 4) :
    price b s ≤ marks G (J \ roots G J) (r ∘ s) ∧
    marks G (J \ roots G J) (r ∘ s) ≤ price a s := by
  have q : (range 8).filter (fun i => (255:ℕ).testBit i) = indices 255 := by decide
  rw [price,price,tally_sum,tally_sum,q,← p.main,marks,pick,sum_image]
  · constructor
    · apply sum_le_sum
      intro i hi
      rw [← tag_eq G p]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (tag_mono (h i ((idx _ _).mp hi).1).2 _) _)
    apply sum_le_sum
    intro i hi
    rw [← tag_eq G p]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (tag_mono (h i ((idx _ _).mp hi).1).1 _) _)
  exact p.inj.mono (show (indices 255 : Set ℕ) ⊆ ↑(range 12) from fun _ hi => (mem_filter.mp hi).1)

lemma swap_bound (p : State G A J e r) (h : Fits G e a b) (i j : Fin 4) :
    price b (Equiv.swap i j) ≤ price a id :=
  (price_bound G p h _).1.trans ((p.peak i j).trans (price_bound G p h id).2)

lemma order_bound (p : State G A J e r) (h : Fits G e a b) {i j : ℕ} (ij : i < j) (hj : j<8) :
    256*tag (row a i) id + (row a i &&& avoid i j) ≤
    256*tag (row b j) id + (row b j &&& avoid i j) := by
  have l := (h i (by omega)).1
  have u := (h j (by omega)).2
  have d := tag_mono l id
  have f := tag_mono u id
  rw [tag_eq G p] at d f
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ d) (l.and_right _).le).trans
    ((p.order i j ij hj).trans (Nat.add_le_add (Nat.mul_le_mul_left _ f) (u.and_right _).le))

end Twelve19
namespace Twelve19
open Nineteen
def conflict (a b op z : ℕ) : Bool :=
  let x := z % 12
  let y := z / 12 % 12
  let i := z / 144
  if op = 144 then decide (x<8 ∧ (6 < cnt a 4095 x ∨ cnt b 4095 x < 6))
  else if op = 145 then decide (x<y ∧ y<8 ∧
    256*tag (row b y) id + (row b y &&& avoid x y) <
    256*tag (row a x) id + (row a x &&& avoid x y))
  else if op = 146 then decide (8 ≤ x ∧ (5 < cnt a 255 x ∨ cnt b 255 x < 5))
  else if op = 148 then decide (price a id < price b
    (Equiv.swap (⟨x%4,by omega⟩ : Fin 4) ⟨y%4,by omega⟩))
  else if op = 149 then decide (x<8 ∧ 8 ≤ y ∧ 8 ≤ i ∧ i<12 ∧ y ≠ i ∧
    (row a x).testBit y = true ∧ (row a x).testBit i = true ∧
    row b x &&& row b y &&& row b i &&& 255 = 0)
  else if op = 150 then decide (x<8 ∧ y<8 ∧ 8 ≤ i ∧ i<12 ∧
    (row a x).testBit i = true ∧ (row a y).testBit i = true ∧ (row a x).testBit y = true ∧
    row b x &&& row b y &&& (row b i ||| strip 3840 (2^i)) = 0)
  else if op = 152 then (pop z == 4) && each (strip 4095 z) (fun j =>
    decide (4 ≤ cnt a (strip 4095 z) j ∨ cnt b z j + 4 ≤ if j<8 then 6 else 5))
  else decide (8 ≤ x ∧ 8 ≤ y ∧ (row a x).testBit y = true)

variable {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b : ℕ}
lemma conflict_false (p : State G A J e r) (h : Fits G e a b) {op z : ℕ}
    (v : conflict a b op z = true) : False := by
  have lx : z%12<12 := by omega
  have ly : z/12%12<12 := by omega
  unfold conflict at v
  dsimp only at v
  split at v
  · obtain ⟨t,u⟩ := of_decide_eq_true v
    have d := fits_degrees G p.inj h 4095 _ lx
    rw [main_j G p,deg_lo G p t] at d
    omega
  split at v
  · obtain ⟨xy,t,u⟩ := of_decide_eq_true v
    exact u.not_ge (order_bound G p h xy t)
  split at v
  · obtain ⟨t,u⟩ := of_decide_eq_true v
    have d := fits_degrees G p.inj h 255 _ lx
    rw [deg_high G p t lx] at d
    omega
  split at v
  · exact (of_decide_eq_true v).not_ge (swap_bound G p h _ _)
  split at v
  · obtain ⟨t,l,j,k,d,u,w,m⟩ := of_decide_eq_true v
    exact pick_pair G p h t l ly j k d u w m
  split at v
  · obtain ⟨t,l,j,k,d,u,w,m⟩ := of_decide_eq_true v
    exact pick_tri G p h t l j k d u w m
  split at v
  · obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp v
    exact pick_core G p h (eq_of_beq u) w
  obtain ⟨u,w,t⟩ := of_decide_eq_true v
  exact level_indep G p.b p.s (by decide) (high G p u lx) (high G p w ly) (known G h lx t)

end Twelve19
end
end OMA.S_ban_linial_internal_partitions_eight_regular

namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical

section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

namespace Twelve19
open Nineteen

/-- In the 24-edge case a set of six has at most eleven edges. At equality
    at most two vertices outside it have three or more neighbours in it. -/
lemma six_bound (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A : Finset V} (b : LevelBounds G A) (e : twice G A = 48)
    {T : Finset V} (tc : T.card = 6) (te : 22 ≤ twice G T) :
    twice G T ≤ 22 ∧ ∀ W : Finset V, W ⊆ Tᶜ →
      (∀ x ∈ W, 3 ≤ inside G T x) → W.card ≤ 2 := by
  have := b.ord
  have c : Tᶜ.card = 13 := by rw [card_compl,n,tc]
  have d := degree_count G h Tᶜ
  rw [cut_symm] at d
  have := degree_count G h T
  have := b.top 3 (by decide) Tᶜ (by omega)
  have s : Level G A Tᶜ 3 := ⟨by omega,by omega⟩
  refine ⟨by omega,?_⟩
  intro W sub many
  have r : W ⊆ roots G Tᶜ := by
    intro x hx
    have := Level.strong_deg G b s (by decide) x (sub hx)
    have := many x hx
    have := inside_add G h x T
    exact mem_filter.mpr ⟨sub hx,by omega⟩
  exact (card_le_card r).trans (third_two G h hn (by omega) b s c (by omega))

/-- Certificate for a six-set in the lower adjacency matrix. It uses
    only edges known to be present. -/
def crowded (a m : ℕ) : Bool :=
  let w := tally (cnt a m) 12 m
  decide (pop m = 6 ∧ 22 ≤ w ∧
    (22 < w ∨ 3 ≤ tally (fun i => if 3 ≤ cnt a m i then 1 else 0) 12 (strip 4095 m)))

lemma crowded_false {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} {a b m : ℕ}
    (p : State G A J e r) (f : Fits G e a b) (bad : crowded a m = true) : False := by
  simp only [crowded,decide_eq_true_eq] at bad
  obtain ⟨mc,lower,alt⟩ := bad
  have size : (pick e m).card = 6 := by rw [pick_card p.inj,← pop_count,mc]
  have bound : tally (cnt a m) 12 m ≤ twice G (pick e m) := by
    rw [tally_sum,twice,pick,sum_image]
    · exact sum_le_sum fun i hi => (fits_degrees G p.inj f m i ((idx _ _).mp hi).1).1
    · exact p.inj.mono (show (indices m : Set ℕ) ⊆ ↑(range 12) from
        fun _ hi => (mem_filter.mp hi).1)
  obtain ⟨le,cap⟩ := six_bound G p.regular p.none p.n p.b p.ed size (lower.trans bound)
  rcases alt with hi | many
  · omega
  let I := (indices (strip 4095 m)).filter (fun i => 3 ≤ cnt a m i)
  have hi : 3 ≤ I.card := by
    rw [tally_sum, sum_boole, Nat.cast_id] at many
    exact many
  have ir : (I : Set ℕ) ⊆ ↑(range 12) :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have sub : I.image e ⊆ (pick e m)ᶜ := by
    intro x hx
    obtain ⟨i,iI,rfl⟩ := mem_image.mp hx
    have hmem : e i ∈ pick e (strip 4095 m) := mem_image_of_mem e (mem_filter.mp iI).1
    rw [pick_subtract e p.inj] at hmem
    exact mem_compl.mpr (mem_sdiff.mp hmem).2
  have high : ∀ x ∈ I.image e, 3 ≤ inside G (pick e m) x := by
    intro x hx
    obtain ⟨i,iI,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp iI).2.trans (fits_degrees G p.inj f m i (mem_range.mp (ir iI))).1
  have low := cap _ sub high
  rw [card_image_of_injOn (p.inj.mono ir)] at low
  omega
end Twelve19

end
end OMA.S_ban_linial_internal_partitions_eight_regular

namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Twelve19
open Nineteen
def scan (tape : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | fuel+1,pos,a,b =>
    let code := tape pos
    let op := code % 256
    let z := code / 256
    if op < 144 then
      let m := edgeMask (op / 12) (op % 12)
      scan tape fuel (pos+1) (a ||| m) b &&
        scan tape fuel (pos+z) a (strip b m)
    else if op = 154 then crowded a z
    else conflict a b op z

lemma scan_sound {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V} (p : State G A J e r)
    {tape : ℕ → ℕ} {fuel pos a b : ℕ} (fits : Fits G e a b)
    (verified : scan tape fuel pos a b = true) : False := by
  induction fuel generalizing pos a b with
  | zero => simp [scan] at verified
  | succ fuel ih =>
    rw [scan] at verified
    dsimp only at verified
    split at verified
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp verified
      rcases fits_branch G fits (show (tape pos % 256)/12 < 12 by omega)
        (show (tape pos % 256)%12 < 12 by omega) with f|f
      · exact ih f l
      exact ih f r
    split at verified
    · exact crowded_false G p fits verified
    exact conflict_false G p fits verified

def Branch (a b : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A J : Finset V} {e : ℕ → V} {r : Fin 4 → V},
       State G A J e r → Fits G e a b → False

lemma joinBranch (a b i j : ℕ) (hi : i<12) (hj : j<12)
    (l : Branch (a ||| edgeMask i j) b) (r : Branch a (strip b (edgeMask i j))) :
    Branch a b := by
  intro V _ _ G _ A J e ρ p f
  rcases fits_branch G f hi hj with q|q
  · exact l G p q
  exact r G p q

lemma checkedBranch (a b : ℕ) (tape : ℕ → ℕ)
    (q : scan (readCode tape) 67 0 a b = true) : Branch a b := by
  intro V _ _ G _ A J e ρ p f
  exact scan_sound G p f q

lemma finish (v : Branch 0 fullBoard)
    (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 19) {A J : Finset V} (b : LevelBounds G A)
    (s : Level G A J 2) (ed : twice G A = 48) : False := by
  have rc := (four19 G h hn n b s ed).1
  have sub : roots G J ⊆ J := filter_subset _ _
  have c : (J \ roots G J).card = 8 := by
    have := b.ord
    have := s.size
    rw [card_sdiff_of_subset sub];omega
  obtain ⟨e,r,p⟩ := canon_exists G c rc (disjoint_left.mpr (fun _ t => (mem_sdiff.mp t).2))
  exact v G (show State G A J e r from ⟨p,h,hn,n,b,s,ed⟩) (fits_start G e)

end Twelve19
end
end OMA.S_ban_linial_internal_partitions_eight_regular

namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
section
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Twelve19
open Nineteen

def bitsblock_1 (_j : ℕ) : ℕ := 0x7499

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_1 : PLift (Branch 0x100200000000000000000000000000 0x7ffbffdffefff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_1 (by decide +kernel)⟩

def bitsblock_3 (_j : ℕ) : ℕ := 0x8099

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_3 : PLift (Branch 0x100000400000000000000000000000000 0x7ffbffcffcfff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_3 (by decide +kernel)⟩

def bitsblock_5 (_j : ℕ) : ℕ := 0x8c99

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5 : PLift (Branch 0x100000000800000000000000000000000000 0x7ffaffcff8fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_5 (by decide +kernel)⟩

def bitsblock_7 (_j : ℕ) : ℕ := 0x8199

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_7 : PLift (Branch 0x200400000000000000000000000000000 0x6ffaffcff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_7 (by decide +kernel)⟩

def bitsblock_9 (_j : ℕ) : ℕ := 0x8d99

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9 : PLift (Branch 0x200000800000000000000000000000000000 0x6ff8ff8ff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_9 (by decide +kernel)⟩

def bitsblock_11 (_j : ℕ) : ℕ := 0x8e99

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11 : PLift (Branch 0x400800000000000000000000000000000000 0x4ff8ff0ff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_11 (by decide +kernel)⟩

def bitsblock_18 (_j : ℕ) : ℕ := 0xb92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_18 : PLift (Branch 0xfc000000000800800800800800800000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_18 (by decide +kernel)⟩

def bitsblock_20 (_j : ℕ) : ℕ := 0x1991

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_20 : PLift (Branch 0xfa000000000800800800800800000800000 0xfb0ff0ff0fff7ffbffdffefff77fbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_20 (by decide +kernel)⟩

def bitsblock_22 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_22 : PLift (Branch 0xf9000000000800800800800800000000800 0xf90ff0ff0fff7ffbffdffefff77fb7fdffe) :=
  ⟨checkedBranch _ _ bitsblock_22 (by decide +kernel)⟩

def bitsblock_29 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_29 : PLift (Branch 0xf80fc000000c00c00c00c00c00400000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_29 (by decide +kernel)⟩

def bitsblock_31 (_j : ℕ) : ℕ := 0x1991

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_31 : PLift (Branch 0xf80fa000000c00c00c00c00c00000400000 0xf80fb0ff0fff7ffbffdffefff73fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_31 (by decide +kernel)⟩

def bitsblock_33 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_33 : PLift (Branch 0xf80f9000000c00c00c00c00c00000000400 0xf80f90ff0fff7ffbffdffefff73fb3fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_33 (by decide +kernel)⟩

def bitsblock_39 (j : ℕ) : ℕ := (if j < 1 then 0x255000790000256003391000257000790000258005259008a5a008c08008e1400902000339100022c004091000238000892001991000214000892000c9100020800009000009000009000009000009000009005769500599100024d05759500029000059000023e00339100023f00059000024000199100025500079000025600339100025700079000025800105900069000024900069000024a00069000024b00069000024c00069000024d001c4f002001002202002403002604002805002a06057795004d91000259057595005a9100024d001991000255000790000256003391000257000790000258000790000259000e5a00120700089200020800401400442000339100022c000892000c9100020800199100021400019000019000019000019000019000019005769500589100024c00599100024d000090000c9100020700069000024800069000024a00069000024b00069000024c00069000024d000e4f00140c00160e00180f001a10001c11001e12057795004091000258004d9100025900009000029000029000029000019000009000019004b296000590000240000411000618000819000a1b000c1c000e1d00069000024904ca9600024a00069000024b00409100024c00069000024d001a0600079000025400079000025600079000025700409100025800079000025900265a002c13000c9100020800089200021400502000029000029000029000029000029000029005769500579100024b00589100024c00599100024d00019000199100021300069000024800069000024900069000024b00069000024c00069000024d000e4f001618001819001a1b001c1c001e1d00201e057795003391000257004091000258004d9100025900019000009000069000024800069000024a00339100024b00409100024c00069000024d000c12000c9100025400079000025500339100025700409100025800079000025900185a00201f000c9100020800199100021400089200022000482c009e3800e844017e5001865c000c91000209001991000215000992000221 else 0x892004091000238004d91000244005a9100025000089200339100022c004091000238004d91000244000892000892000892057695000790000c9100025400199100025504d69600019000019000019000019000009000009000009000009000009006119500339100023f060f9500049000023300059000023e00059000023f000840000c02000e0300100400120500140c00160e00180f001a10001c11000c9100024800069000024900224a00339100024b00409100024c005a9100024d000c91000254000790000255002e5600339100025700409100025800029000029000029000029004999600069004c896000248001991000249000618000819000a1b000c1c000e1d04ca96000c9100024800069000024900064a00339100024b00029000029000029000019000009000019000009000059000023c00059000023f000590000240000811000a18000c19000e1b00101c00121d04c89600024800199100024900069000024a00069000024b001c4c00029000019000059000023d00339100023f00059000024000081d04c89600024800199100024900069000024a00339100024b00069000024c00144d000c91000254001991)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_39 : PLift (Branch 0xf80f80f8000e00e00e00e00e00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_39 (by decide +kernel)⟩

def bitsblock_442 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x61395060795000790000257000458004d9100025900009000019000019000019000019000009000009006109500059000024000040500060c00080e000a0f000c10000e1100069000024900069000024a00069000024b00069000024c00069000024d001a0600079000025400079000025600079000025700079000025800079000025900265a002e13000c9100020800089200021400542000942c000892000c9100020800009000009000009000009000009000009005769500589100024c00599100024d00079004d596000255056696000256000290054e9600059000024000041d04d596000255056696000256000a57004091000258057495000590000240000790000255000790000256000790000257000790000258000c5900069000024900069000024a00069000024b00069000024c00069000024d00284f002e01003002003203003404003605003806057795004091000258004d9100025900029000029000029000029000029000069000019004bd9600059000024000041100064804c996000249000a18000c19000e1b00101c00121d055a9600024a005a9100024b00409100024c005a9100024d00079000025500079000025600079000025700409100025800079000025900265a002c0700089200020800681400019000019000019000019000019000019006069500589100024c00599100024d000090000c9100020700069000024800069000024a00069000024b00069000024c00069000024d000e4f00140c00160e00180f001a10001c11001e12060795004091000258004d9100025900009000019000019000019000019000009000009006049500059000024000040500060c00080e000a0f000c10000e1100069000024900069000024a00069000024b00409100024c00069000024d001a0600079000025400079000025600079000025700409100025800079000025900265a002c13000c91000208000892000214005020000c94000c9100020800089200021400089200022000082c00c438020044038c5003ac5c000c9100020900099200021503b821 else 0x254057595005a9100024d000790000254000655057595005a9100024d000c91000254000790000255000856057595005a9100024d000c91000254000790000255000790000256000a57057595005a9100024d000c91000254000790000255000790000256000790000257000c58000290004d9100021d055a9600024a000290054e9600059000024000041d04c896000248000690000249055a9600024a000c4b000290054e9600059000024000041d04c89600024800069000024900069000024a00069000024b000e4c061095000590000240000c9100024800069000024900069000024a00069000024b00069000024c000e4d000c9100025400079000025500079000025600079000025700079000025800385900605a006408006614000892000c9100020800009000009000009000009000009000009006069500599100024d060595061095000590000240000790000255000790000256000790000257000790000258000c5900069000024900069000024a00069000024b00069000024c00069000024d00184f001c01001e02002003002204002405002606060795004d91000259060595005a9100024d000790000255000790000256000790000257000790000258000790000259000e5a001207000892000208003c14004020000892000c9100020800009000009000009000009000009000009005769500599100024d057595061095000590000240000790000255000790000256000790000257000790000258000c5900069000024900069000024a00069000024b00069000024c00069000024d00184f001c01001e02002003002204002405002606057795004d91000259057595005a9100024d000790000255000790000256000790000257000790000258000790000259000e5a001207000892000208003c1400019000019000019000019000019000019006129506069500069000024b00044c00599100024d000090000c9100020700069000024800069000024a00069000024b00069000024c00069000024d000e4f00160c00180e001a0f001c10001e11002012) else (if j < 3 then 0x5729500069000024a00044b05729500069000024a00069000024b00064c05729500069000024a00069000024b00069000024c00084d000c9100025400079000025500079000025600079000025700079000025800325900ac5a00ae0800b01400b220000892000892057695000790000c91000254060395005a9100024b00409100024c005a9100024d000790000254000a55060395005a9100024b00409100024c005a9100024d000c91000254000790000255000c5600029000029000029000029000029000069004c89600024804c996000690000248000449000818000a19000c1b000e1c00101d055a9600024a000290000290000290000190000090000190000390000225000390000228000390000229000818000a19000c1b000e1c00101d000c91000248000690000249055a9600024a00184b00409100024c005a9100024d000c91000254000790000255000790000256003657004091000258060395000290000290000290000190000090000190054296000590000240000411000618000819000a1b000c1c000e1d000c91000248000690000249055a9600024a00164b06039500069000024b00044c06039500069000024b00069000024c00064d000c91000254000790000255000790000256000790000257000790000258002c59007e5a008008008214000892000c9100020800009000009000009000009000009000009006129506069500069000024b00044c06069500069000024b00069000024c00064d06039505729500079000025600045700409100025806039500079000025700079000025800065900069000024900069000024a00069000024b00069000024c00069000024d00184f002401002602002803002a04002c05002e06061395004091000258060795000790000257000790000258000659060395005a9100024b00409100024c005a9100024d00079000025500079000025600079000025700409100025800079000025900125a001c07000892000208004e1400522000d62c004091000238000892000892057795004d91000259000790000c91 else 0x992000c91000209001991000215000892004091000238004d91000244005a91000250000892000892000892000892061395004091000258004d91000259060395057295000790000256000457004091000258060395000790000257000790000258000659000e5a001408001614001820001a2c004091000238004d91000244000892000892000892060695000790000c91000254057295005a9100024a005a9100024b00409100024c005a9100024d000790000254000c5500069004c89600024804c99603849800024800044900019000019000019000019000009000009000009000009000009000039006109500059000024000042900029000021b00029000021c00029000021d000c02000e0300100400120500140c00160e00180f001a10001c11000c9100024800069000024900224a005a9100024b00409100024c005a9100024d000c91000254000790000255003456057295000190000190000190000190000090000090000090000090000090061095000290003f9a00022605429600023200049000023300059000023e00059000023f000c40000e0200100300120400140500160c00180e001a0f001c10001e11000c9100024800069000024900244a05729500069000024a00044b00409100024c005a9100024d000c9100025400079000025500079000025600345700409100025805729500019000019000019000019000009000009006109500059000024000040500060c00080e000a0f000c10000e11000c9100024800069000024900144a))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_442 : PLift (Branch 0xf80f80f0000e00e00e00e00c00000000000 0xf80f80f70fff7ffbffdffefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_442 (by decide +kernel)⟩

def bitsblock_1651 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_1651 : PLift (Branch 0xf80f80e8000e00e00e00c00e00000000000 0xf80f80ef0fff7ffbffdfdefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_1651 (by decide +kernel)⟩

def bitsblock_1655 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_1655 : PLift (Branch 0xf80f80e7000e00e00e00c00c00200200200 0xf80f80e70fff7ffbffdfdefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_1655 (by decide +kernel)⟩

def bitsblock_1657 (j : ℕ) : ℕ := (if j < 1 then 0x24900069000024a00069000024b00069000024c00069000024d00104f001601001802001a03001c04001e05002006061395060795000790000258000459061195005a9100024d001991000255000790000256000790000257000790000258000790000259000e5a001407000892000208003814008420000892000c94000208001991000214000c94000892000208000892000214000620000c2c009438000892001991000214000892060795004d91000259000790060595005a9100024d000454060595005a9100024d000790000254000655060595005a9100024d000790000254000790000255000856003391000257060595005a9100024d000790000254000790000255000790000256000790000257000c5800069004c896000248055996000249000190054d9600059000023e00339100023f000590000240000811000690000248000690000249000e4a00339100024b000190054d9600059000023e00059000023f00059000024000081104c89600024805599600024900069000024a00069000024b00124c05729500059000023e00339100023f00059000024000069000024800069000024900069000024a00339100024b00069000024c00124d00079000025400079000025500079000025600339100025700079000025800445900665a006a0800009000009000009000009000009000009006069500599100024d0605950003900c189800023300199100023d00059000023e00339100023f00059000024000199100025500079000025600339100025700079000025800145900069000024900069000024a00069000024b00069000024c00069000024d00204f002401002602002803002a04002c05002e06060795004d91000259060595005a9100024d001991000255000790000256003391000257000790000258000790000259000e5a00120700089200020800441400b02000339100022c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c00143800ca44021a50 else (if j < 2 then 0x1991000255000790000256000790000257000c5800069004c8960002480019910002490000900000900000900000900000900004900004900004900c189800339100023f000431000632000833000390000390000190000190048c96003f9a000219000490000232000610000825000a26000c28054d9600023d00059000023e00059000023f001440001e01002002002203002404002605000690000248000690000249002c4a00339100024b000090000090000090000090000090000390000390000390000590054d9600023d054e9600059000023d00043e000825000a26000c28000290000290048c96000190000190003f9a000225000490000233000610000819000a1b000c1c054d9600023d00059000023e00123f000390000290000490000232000428054d9600023d00059000023e00059000023f000c40002c01002e0200300300320400340504c89600024800199100024900069000024a00069000024b003e4c0000900003900c1898000233054d9600023d00059000023e00339100023f000590000240000c0504c89600024800199100024900069000024a00339100024b00069000024c00184d00079000025400199100025500079000025600339100025700079000025800945900b25a00b40800b61400b82000339100022c000892001991000214000892061395060795057795000790000256000790000257000658000859000790061195005a9100024d000454061195005a9100024d000790000254000655061195005a9100024d000790000254000790000255000856061195005a9100024d000790000254000790000255000790000256000a57061195005a9100024d000790000254000790000255000790000256000790000257000c5806049505729500069000024a00069000024b00064c06049500069000024c00044d00079000025400079000025500079000025600079000025700079000025800165900405a004a0800009000009000009000009000009000009006129506069500069000024c00044d061195060495000790000258000459000690 else 0x89200339100022c000892000892000892061395004d91000259060495057795001991000255000790000256000790000257000858060495000790000258000459000e5a001208001414001620000892001991000214000892061395004d9100025906079500339100025705729500079000025600079000025700065806079500339100025700079000025800065900105a001408000090000090000090000090000090000090061395004d9100025906079500339100025705779500199100025500079000025600079000025700085806079500339100025700079000025800065900125a001601001802001a03001c04001e05002006061395004d9100025906079500339100025700079000025800079000025900085a000c07000892000208003014004620004a2c006238004d91000244000892000892000892060695000790061195005a9100024d000454001991000255061195005a9100024d000790000254000790000255000856003391000257061195005a9100024d000790000254))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_1657 : PLift (Branch 0xf80f80e6080f00e00e00c00c00200200000 0xf80f80e60fff7ffbffdfdefdf73fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_1657 (by decide +kernel)⟩

def bitsblock_2801 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2801 : PLift (Branch 0xf80f80e6040e00f00e00c00c00200200000 0xf80f80e607fe7ffbffdfdefdf73fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_2801 (by decide +kernel)⟩

def bitsblock_2803 (_j : ℕ) : ℕ := 0x4d91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2803 : PLift (Branch 0xf80f80e6020e00e00f00c00c00200200000 0xf80f80e603fe7febffdfdefdf73fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_2803 (by decide +kernel)⟩

def bitsblock_2810 (_j : ℕ) : ℕ := 0x61395004d91000259000790001991000255061195005a9100024d000790000255000656003391000257061195005a9100024d001991000255000790000256000790000257000a58000690055996000249055a96000090000090000090000090000590054e9606039500049000199100023100039005719500019000021900042500029000021b000490000231000a32000e3300103d00123e00339100023f004d91000240001801001a02001c03001e04000590054d9600023d054e9600059000023d00043e00339100023f004d91000240000c05000690000248002e4900304a00339100024b000690000290000290057195000290000590054d9600023d00059000019006039500049000023300041000063c054d9600023d000a3f06039500049000023300043500121800141900161b00181c054e9606039500029005719500029000049000019004b09600039000022400040f000630001991000231000a18000c19000e1b00019000019000009000009004b29600039000022600040300060c00080e000a0f00049000023000049000023100103200202800059000023c00243d054e9600059000023d00043f004d91000240002c1d004648055996000249055a9600069000024900044a000290000290057195000290000590054d9600023d00339100023f060395000490000233000435000a18000c19000e1b00101c054e96000090000090000090000090060395000290000390000226001991000231000490000232000833000a01000c02000e0300100400059000023c00143d00339100023f054e9600059000023d00059000023f000640001e1d00069000024805599600024900069000024a00364b00844c0ee09a00024d00199100025500079000025600339100025700079000025800c45900da5a

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_2810 : PLift (Branch 0xf80f80e601fe01e00e00d00d00300300180 0xf80f80e601fe7febfedfdefdf73fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_2810 (by decide +kernel)⟩

def bitsblock_3323 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x79000025600079000025700065800225900069000024900264a06039500029000029000029005719500339100049000023700041900061c00081d000a1f00039000022500039000022600102806039500039000022800042900339100022b00069000024900069000024a001c4b060395000290000290000290057195048c9600039000022500039000022900039000022b000819000a1b000c1d000e1f00049000023100049000023200143306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00264c005a9100029005669600079000025500339100025700079000025800081f00059000023d00059000023e00059000023f00059000024000124300069000024900069000024a00069000024b00069000024c001c4d00924f009601061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049000190000190000190000190061195054d9600059000023e00059000023f000590000240000843000a0e000c0f000e10001011061195001991000790000256003391000257000790000258000859000a13000690000249001e4a06039500019000019000019000019000339100049000023700040e000610000811000a1300039000022500039000022600102806039500039000022800042900339100022b00069000024900069000024a001c4b06039500019000019000019000019004989600039000022600039000022900039000022b00080e000a0f000c11000e1300049000023100049000023200143306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00264c005a9100019005659600079000025600339100025700079000025800081300059000023d00059000023e00059000023f00059000024000124300069000024900069000024a00069000024b00069000024c001c4d008e4f000090000201009402012c0301ce04029805 else 0x56696000790000255000456003391000257000a31000c32000e3300029000029000019000019006039500049000023300041000061900081b000a1c05659600025500079000025600079000025700125800059000023d00059000023e00059000023f000590000240002a4300069000024900069000024a00069000024b00069000024c00344d00c04f00c40100c60200c803000090000090061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049061195055a96000390000390000390000590054d9600023d00029000021d000625000826000a2800339100023f004d91000240000790000255001256003391000257055a96000790000256000790000257000658001c5900069000024900204a061195003391000590054d9600023d054e9600059000023d00043e00029006039500049000023300041c054d9600023d00059000023e000a3f004d91000240001991000255000790000256003391000257001a58001c5900069000024900069000024a00224b06039504b09600049000023100049000023200063306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00184c005a91000390000390000390000790056596000255056696000790000255000456000825000a26000c28003391000257000390000290000490000232000428056596000255000790000256000790000257000c5800059000023d00059000023e00059000023f00059000024000244300069000024900069000024a00069000024b00069000024c002e4d009a4f009e0100a002000090061395004d91000259000690001991061195055996001991000255003391000257000790000258000859000a1f000c49061195055a96000590054d9600023d00019000019000019006039503069800023300029000021c00060e00080f000a1000059000023d000e3e00339100023f004d91000240000790000255001856003391000257055a96) else (if j < 3 then 0x104300039000022500039000022600162806039500039000022800042900339100022b00069000024900069000024a00224b060395061195000790001991000255000190000190000190011f9a00020e00040f000611000790000255000a5600339100025700104300049000023100049000023200163306039500049000023300043506039500049000023300049000023500063700069000024900069000024a00069000024b00284c005a91000790001991000255056696004d9100023e00339100023f004d91000240000790000255000a56003391000257000590054d9600023d004d9100023e004d9100023f004d9100024000199100025500079000025600079000025700105800205900069000024900069000024a00069000024b00069000024c002a4d00a44f00a80100aa0200ac0300ae04000090000090000090061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049061195055a9606039500049000049004989600029000021900029000021b00029000021d000831000a32000c33004d91000240000790000255001256003391000257055a96000790000256000790000257000658001c5900069000024900204a06039504a49600039000022500039000022600062806039500039000022800042900339100022b00069000024900069000024a00124b06119500079000199100025505669600019000019000019002e59a00020e00040f00061000059000023d000a3e05669600059000023e00043f05669600059000023e00059000023f000640000790000255001856003391000257000590054d9600023d054e9600059000023d00043e00029006039500049000023300041c054d9600023d00059000023e000a3f060395000490000233054d9600023d00059000023e00059000023f000a4000199100025500079000025600079000025700225800405900069000024900069000024a00069000024b00484c005a91060395000490000490000790056596000255 else 0x90000090000090000090061395004d91000259000690061195001991055996001991000255000456003391000257001991000790000256000790000257000658000e59001049061195055a9600059000339100023f004d9100024004989600029000021900029000021b00029000021c00081d000790000255001056003391000257055a96000790000256000790000257000658001a59000690000249001e4a06039506119500339100029000019000029000049000023200043d00063e000490000235001991000255000790000256000e58))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_3323 : PLift (Branch 0xf80f80e601fe00e01e00d00d00300300140 0xf80f80e601fe7eebfedfdefdf73fb3fd17e) :=
  ⟨checkedBranch _ _ bitsblock_3323 (by decide +kernel)⟩

def bitsblock_4676 (_j : ℕ) : ℕ := 0x90000090000090000090000090061395000790000790061195005a9100024d000455000656003391000257000790001991000255060395061195005a9100024d00019006119500069000024d000412000390000225000390000226000390000229000c2a000490000231000490000232001433060395000490000233000435060395000490000233000490000235000636000790000255002256060395000290000290048c9600019006119500069000024d00041200061900081d000a1e00039000022500039000022600039000022900039000022a000490000231000490000232001833060395000490000233000435060395000490000233000490000235000636001991000255000790000256002857004e5800585a000590004d91054d96001991000255054d96000790000255000456003391000257054d9600199100025500079000025600079000025700085800125a00143d004d91054e9600069000339100024b00069005599600024900019006039500049000023300041005599600024900084b000c4c04989600029000021900029000021b00029000021c00081e000790000255001a56003391000257054e9600079000025600079000025700065800245a00059000023d00283e060395004d9100079000199100025500019000019000019000339100049000023600040e000610000812000790000255000c56004d9100049000023600199100025500079000025600085800184f000390000225000390000226001e2806039500039000022800042a06039500039000022800039000022a00062b00059000023d00059000023e002e3f004d91060395000490000233000436004d9100049000023600043700059000023d00059000023e00059000023f001040004d910ee09a00025a00059000023d00059000023e00059000023f000590000240000c4200884300e20100e40200e60300e80400ea05

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_4676 : PLift (Branch 0xf80f80e601fe00e00e00d00d00300300100 0xf80f80e601fe7eebeedfdefdf73fb3fd13e) :=
  ⟨checkedBranch _ _ bitsblock_4676 (by decide +kernel)⟩

def bitsblock_5224 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5224 : PLift (Branch 0xf80f80e601ee00e00e00d00d00300300000 0xf80f80e601ee7febfedfdefdf73fb3fd0fe) :=
  ⟨checkedBranch _ _ bitsblock_5224 (by decide +kernel)⟩

def bitsblock_5225 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5225 : PLift (Branch 0xf80f80e601ce00e00e00d00d00300200000 0xf80f80e601de7febfedfdefdf73fb2fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_5225 (by decide +kernel)⟩

def bitsblock_5226 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5226 : PLift (Branch 0xf80f80e6018e00e00e00d00d00200200000 0xf80f80e601be7febfedfdefdf72fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_5226 (by decide +kernel)⟩

def bitsblock_5227 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5227 : PLift (Branch 0xf80f80e6010e00e00e00d00c00200200000 0xf80f80e6017e7febfedfdefcf73fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_5227 (by decide +kernel)⟩

def bitsblock_5228 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5228 : PLift (Branch 0xf80f80e6000e00e00e00c00c00200200000 0xf80f80e600fe7febfedfcefdf73fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_5228 (by decide +kernel)⟩

def bitsblock_5229 (_j : ℕ) : ℕ := 0x992000c91000209

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5229 : PLift (Branch 0xf80f80e4000e00e00e00c00c00200000000 0xf80f80e50fff7ffbffdfdefdf73fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5229 (by decide +kernel)⟩

def bitsblock_5232 (_j : ℕ) : ℕ := 0x992001991000215

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5232 : PLift (Branch 0xf80f80e0000e00e00e00c00c00000000000 0xf80f80e30fff7ffbffdfdefdf71fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5232 (by decide +kernel)⟩

def bitsblock_5236 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5236 : PLift (Branch 0xf80f80d0000e00e00c00e00c00000000000 0xf80f80df0fff7ffbfddffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5236 (by decide +kernel)⟩

def bitsblock_5238 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5238 : PLift (Branch 0xf80f80c8000e00e00c00c00e00000000000 0xf80f80cf0fff7ffbfddfdefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5238 (by decide +kernel)⟩

def bitsblock_5245 (_j : ℕ) : ℕ := 0x892001991000214000892000c91000208000c9400089200020800041400082000339100022c000892000c91000208001991000214000c94000c91000208000892000214000620000c94000c9100020800199100021400089200022000082c001438

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5245 : PLift (Branch 0xf80f80c70e0f00f00d00c00c00200200200 0xf80f80c70fff7ffbfddfdefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5245 (by decide +kernel)⟩

def bitsblock_5279 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5279 : PLift (Branch 0xf80f80c70d0f00f00c00d00c00200200200 0xf80f80c70dff7ffbfcdfdefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5279 (by decide +kernel)⟩

def bitsblock_5281 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5281 : PLift (Branch 0xf80f80c70c8f00f00c00c00d00200200200 0xf80f80c70cff7ffbfcdfcefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5281 (by decide +kernel)⟩

def bitsblock_5288 (_j : ℕ) : ℕ := 0x790

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5288 : PLift (Branch 0xf80f80c70c7f70f80c80c80c00300300300 0xf80f80c70c7f7ffbfcdfcefcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5288 (by decide +kernel)⟩

def bitsblock_5290 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5290 : PLift (Branch 0xf80f80c70c7f68f80c80c00c80300300300 0xf80f80c70c7f6ffbfcdfc6fcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5290 (by decide +kernel)⟩

def bitsblock_5292 (_j : ℕ) : ℕ := 0x790

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5292 : PLift (Branch 0xf80f80c70c7f64f80c80c00c00380300300 0xf80f80c70c7f67fbfcdfc6fc773fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5292 (by decide +kernel)⟩

def bitsblock_5294 (_j : ℕ) : ℕ := 0x1991

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5294 : PLift (Branch 0xf80f80c70c7f62f80c80c00c00300380300 0xf80f80c70c7f63fbfcdfc6fc7737b3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_5294 (by decide +kernel)⟩

def bitsblock_5296 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5296 : PLift (Branch 0xf80f80c70c7f61f80c80c00c00300300380 0xf80f80c70c7f61fbfcdfc6fc7737b37d3fe) :=
  ⟨checkedBranch _ _ bitsblock_5296 (by decide +kernel)⟩

def bitsblock_5298 (_j : ℕ) : ℕ := 0x4900004900004900004900c1898003391000229000430000631000832000a330cf09a000235000c9100024800199100024900069000024a00339100024b00069000024c

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5298 : PLift (Branch 0xf80f80c70c7f60fa0cc0c00c00300300300 0xf80f80c70c7f60fbfcdfc6fc7737b37d37e) :=
  ⟨checkedBranch _ _ bitsblock_5298 (by decide +kernel)⟩

def bitsblock_5888 (_j : ℕ) : ℕ := 0x390000390000390000390000590000590000590000490001991000231000490000c91000230000090000090003f9a00020c000290000219000602000490000230000a31000e3200123c00143d00163e0cf09a000240001a24001c25001e2600202800039000039000039000049000049000049000059000199100023d000590000c9100023c000090000090003f9a00020c00029000021900060200059000023c000a3d000e3e0012300014310016320cf09a000235001a24001c25001e26000390000390000290000290000290000290000590000c9100023c000090000090003f9a00020c00199100023100060400059000023c000a3d000190000490000231000c9100023c00059000023d000840001618001819001a1c001c1d001e2400202500039000019000019000019000019000199100009000199100049000023200040400059000023c00083e00199100059000023e000440000e0c00100e001210001411001624000090000090000090000090001891000c9100059000023d00043e00189100059000023e000440000a01000c02000e04001005000390000224001425002c26004e28006e29000c9100024800199100024900069000024a00069000024b

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_5888 : PLift (Branch 0xf80f80c70c7f60f90c80c40c00300300300 0xf80f80c70c7f60f9fc9fc6fc7737b37d37e) :=
  ⟨checkedBranch _ _ bitsblock_5888 (by decide +kernel)⟩

def bitsblock_7345 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_7345 : PLift (Branch 0xf80f80c70c7f60f88c80c00c40300300300 0xf80f80c70c7f60f8fc9fc2fc7737b37d37e) :=
  ⟨checkedBranch _ _ bitsblock_7345 (by decide +kernel)⟩

def bitsblock_7348 (_j : ℕ) : ℕ := 0x690

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_7348 : PLift (Branch 0xf80f80c70c7f60f86c80c00c00340340300 0xf80f80c70c7f60f87c9fc2fc3737b37d37e) :=
  ⟨checkedBranch _ _ bitsblock_7348 (by decide +kernel)⟩

def bitsblock_7350 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_7350 : PLift (Branch 0xf80f80c70c7f60f85c80c00c00340300340 0xf80f80c70c7f60f85c9fc2fc3737b33d37e) :=
  ⟨checkedBranch _ _ bitsblock_7350 (by decide +kernel)⟩

def bitsblock_7353 (_j : ℕ) : ℕ := 0x4900004900003900003900003900005900005900cb89a00023c00043d000590000c9100023c000090000090003f9a00020c0002900002190006020c189800023c000a3d000e3e0014240016250018260cb89a000229001c30001e31000490000190000190000190000190000390000390000590000c9100023c03039800021d0006240008260cb89a00023f000c0c000e0e00100f001211001430000090000090000090000090000390000390000c91003f9a00023d03039800021d000625000826000c9100059000023d00059000023e00063f001001001202001403001605000490000230001a31003032

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_7353 : PLift (Branch 0xf80f80c70c7f60f84c90c28c10340300300 0xf80f80c70c7f60f84c9fc2fc3737b33d33e) :=
  ⟨checkedBranch _ _ bitsblock_7353 (by decide +kernel)⟩

def bitsblock_8725 (_j : ℕ) : ℕ := 0x490000490000490000390000390000390000390000590000c9100023c000090000090003f9a00020c00029000021900060200059000023c000a3d000190000290000219000c9100023c00059000023d00083e001624001825001a26001c29001e30002031002232

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_8725 : PLift (Branch 0xf80f80c70c7f60f84c90c20c00340300300 0xf80f80c70c7f60f84c9fc27c2737b33d33e) :=
  ⟨checkedBranch _ _ bitsblock_8725 (by decide +kernel)⟩

def bitsblock_9011 (_j : ℕ) : ℕ := 0x4900004900004900004900c189800339100023f000430000631000832000a33

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9011 : PLift (Branch 0xf80f80c70c7f60f84c80c00c00340300300 0xf80f80c70c7f60f84c8fc0fc3737b33d33e) :=
  ⟨checkedBranch _ _ bitsblock_9011 (by decide +kernel)⟩

def bitsblock_9022 (_j : ℕ) : ℕ := 0x690000c91000248001991000249

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9022 : PLift (Branch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f60f83c9fc2fc3733b37d37e) :=
  ⟨checkedBranch _ _ bitsblock_9022 (by decide +kernel)⟩

def bitsblock_9028 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9028 : PLift (Branch 0xf80f80c70c7f50f80c00c80c00300300300 0xf80f80c70c7f5ffbfc5fcefcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_9028 (by decide +kernel)⟩

def bitsblock_9030 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9030 : PLift (Branch 0xf80f80c70c7f48f80c00c00c80300300300 0xf80f80c70c7f4ffbfc5fc6fcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_9030 (by decide +kernel)⟩

def bitsblock_9033 (_j : ℕ) : ℕ := 0x790

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9033 : PLift (Branch 0xf80f80c70c7f46f80c00c00c00380380300 0xf80f80c70c7f47fbfc5fc6fc773fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_9033 (by decide +kernel)⟩

def bitsblock_9035 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9035 : PLift (Branch 0xf80f80c70c7f45f80c00c00c00380300380 0xf80f80c70c7f45fbfc5fc6fc773fb37d3fe) :=
  ⟨checkedBranch _ _ bitsblock_9035 (by decide +kernel)⟩

def bitsblock_9037 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9037 : PLift (Branch 0xf80f80c70c7f44fa0c40c00c00380300300 0xf80f80c70c7f44fbfc5fc6fc773fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_9037 (by decide +kernel)⟩

def bitsblock_9039 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9039 : PLift (Branch 0xf80f80c70c7f44f90c00c40c00380300300 0xf80f80c70c7f44f9fc1fc6fc773fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_9039 (by decide +kernel)⟩

def bitsblock_9041 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9041 : PLift (Branch 0xf80f80c70c7f44f88c00c00c40380300300 0xf80f80c70c7f44f8fc1fc2fc773fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_9041 (by decide +kernel)⟩

def bitsblock_9043 (_j : ℕ) : ℕ := 0x59000339100023f00059000059000059000039000409100022800043c00063d00083e00059000059000049000049000049000039000039000039000009003039800020c000c91000218000290000219000824000a25000c26000e300010310012320004900004900003900c3a9a000225003391000226000630000831004091000232000c3300203c00223d000590000c9100023c00009000009000009003c59a00020200040300060400059000023c000a3d000e3e00323f003c40000c91000248000690000249

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9043 : PLift (Branch 0xf80f80c70c7f44f84c00c00c003c0300300 0xf80f80c70c7f44f87c1fc2fc373fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_9043 (by decide +kernel)⟩

def bitsblock_9634 (_j : ℕ) : ℕ := 0x690000c9100024800059000339100023f00059000059000059000039000409100022800043c00063d00083e000590000590000490000490000490000390000390000390000290003f9a00021800019000020e000624000825000a26000c30000e3100103200049000049000029000339100021b000430000631004091000232000a33001c3c001e3d000590000490000490000490000390000390000390000090003f9a00020c000290000218000290000219000824000a25000c26000e300010310012320004900004900003900003900c399a000224000425003391000226000830000a3100049000019000019003c69a00020e00040f000630004091000231000a32001633002a3c00009000009000009000009000049000049000039000029000022600043100063200049000039000339100022600019000020f000631000390003f9a00022500029000021b000490000231000832001033001801001a02001c03001e0400059000023c00223d004e3e006e3f007840000690000248007e49

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_9634 : PLift (Branch 0xf80f80c70c7f44f80c00c00c00380300300 0xf80f80c70c7f44f83c1fc2fc373bb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_9634 (by decide +kernel)⟩

def bitsblock_11036 (_j : ℕ) : ℕ := 0x790000c91000254001991000255

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11036 : PLift (Branch 0xf80f80c70c7f40f80c00c00c00300300300 0xf80f80c70c7f43fbfc5fc6fc7737b3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11036 (by decide +kernel)⟩

def bitsblock_11041 (_j : ℕ) : ℕ := 0x60695

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11041 : PLift (Branch 0xf80f80c70c7f00f00c00c00c00300300300 0xf80f80c70c7f3ff3fcdfcefcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11041 (by decide +kernel)⟩

def bitsblock_11042 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11042 : PLift (Branch 0xf80f80c70c6f00f00c00c00c00300300200 0xf80f80c70c6f7ffbfcdfcefcf73fb3fd2fe) :=
  ⟨checkedBranch _ _ bitsblock_11042 (by decide +kernel)⟩

def bitsblock_11043 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11043 : PLift (Branch 0xf80f80c70c4f00f00c00c00c00300200200 0xf80f80c70c5f7ffbfcdfcefcf73fb2fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11043 (by decide +kernel)⟩

def bitsblock_11044 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11044 : PLift (Branch 0xf80f80c70c0f00f00c00c00c00200200200 0xf80f80c70c3f7ffbfcdfcefcf72fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11044 (by decide +kernel)⟩

def bitsblock_11045 (_j : ℕ) : ℕ := 0x89200339100022c004091000238000892000892000892061295060595057795000c91000254001991000255000790000256003391000257000790000258000c59000e5a00100800121400142000339100022c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c001838003044

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11045 : PLift (Branch 0xf80f80c7080f00e00c00c00c00200200200 0xf80f80c70bff7febfddfdefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11045 (by decide +kernel)⟩

def bitsblock_11099 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11099 : PLift (Branch 0xf80f80c7040e00f00c00c00c00200200200 0xf80f80c707fe7ffbfddfdefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11099 (by decide +kernel)⟩

def bitsblock_11103 (_j : ℕ) : ℕ := 0x892001991000214000892000c91000208000c94000892000208000414000820

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11103 : PLift (Branch 0xf80f80c7038e00e00d00d00d00200200200 0xf80f80c703fe7febfddfdefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11103 (by decide +kernel)⟩

def bitsblock_11120 (_j : ℕ) : ℕ := 0x690001991000249055a96000c9100024800039000409100022806049500009004b09600199100023100049000023200049000023300080400059000023c00199100023d00059000023e001040001229000690000248001849001c4a000690055896000248001991000249055a96000c9100024800069000024900064a000c4b00409100024c000690055896000248001991000249055a96000c9100024800069000024900064a06049500029000019000049000023100049000023300061c000c9100023c00199100023d00059000023e00059000023f00104005589600024800199100024900069000024a00184b060495000390000490000233000c9100023c00199100023d00059000023e00059000023f000c4005589600024800199100024900069000024a00069000024b00164c003a4d000c91000254001991000255000790000256000790000257

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11120 : PLift (Branch 0xf80f80c7037e70e80d80d80c00300300300 0xf80f80c7037e7febfddfdefcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11120 (by decide +kernel)⟩

def bitsblock_11232 (_j : ℕ) : ℕ := 0x690001991000249055a96000c9100024800009000009000009000009006049500059000199100023d00039000039004be9603039800021c00042500062604be9600049000023200043300059000023d000e3e0cb89a00023f001440001601001802001a03001c0406049500039000039000039000049000199100023104bc9600019004b29600029000021800040e00063004bc96000490000230000431000c320010240012250014260cb89a00022800199100023d00059000023e00059000023f001e4000200500069000024800404900444a000690055896000248001991000249055a96000c9100024800069000024900064a000c4b000690055896000248001991000249055a96000c9100024800069000024900064a00029000029000029000029006049504b296000490000230000490000231000490000233000835000a18000c19000e1b00101c06049500019004be96000490000232000490000233000610000c9100023c00059000023d00059000023f000e4000101d05589600024800199100024900069000024a00284b00344c000690055896000248001991000249055a96000c9100024800069000024900064a060495000290000290000190000090000190000090000490000230000490000233000610000818000a19000c1b000e1c000c9100023c00199100023d00059000023e00059000023f00184005589600024800199100024900069000024a00204b005a9100024c002e4d000c91000254001991000255000790000256

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11232 : PLift (Branch 0xf80f80c7037e68e80d80d00c80300300300 0xf80f80c7037e6febfddfd6fcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11232 (by decide +kernel)⟩

def bitsblock_11965 (_j : ℕ) : ℕ := 0x790000c91000254001991000255056696000690000c910002480003900003900003900003900c189800059004bc96000190000090013b9a00020c00029000021800060e00083004bc9600049000023000043104bc9600049000023000049000023100063200143c00009004b0960004900002310004900002320006040c189800023c000a3d00204005599600029000021900029000021c00061d002824002a25002c26002e2806049500009000009000009000009000039000039004b09605599600019000021900043103039800021c000825000a2604b09600049000023100049000023200063300120100140200160300180400059000023c00059000023d00059000023e00204000222900069000024800544900584a056696000190000190000190000190060495000590000c9100023c0ce89a00023f00064004be9600029000021800029000021b00029000021c00081d00100c00120e00140f00161006049500009000009000009000009000039000039002cd9a00022500042604b096000490000231000490000232000633000c01000e0200100300120400059000023c00059000023e00059000023f001a40001c11000c9100024800069000024900384a003a4b05669600039000039000039000039006049500019000009000059000023c00059000023e000611000490000230000490000231000490000232000e35001024001225001426001628060495000190000090000490000230000490000232000490000233000810000c9100023c00059000023d00059000023e001040001229000c91000248000690000249002e4a05669600069000024a00044b00344c056696060495000390000390000190000090000190000090000490000230000490000232000610000824000a25000c26000e28000c9100023c00059000023d00059000023e00059000023f001840000c91000248000690000249001e4a005a9100024b005a9100024c00244d000c9100025400079000025500f056

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_11965 : PLift (Branch 0xf80f80c7037e60e80d80d00c00300300300 0xf80f80c7037e67ebfddfd6fc773fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_11965 (by decide +kernel)⟩

def bitsblock_12984 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12984 : PLift (Branch 0xf80f80c7037e50e80d00d80c00300300300 0xf80f80c7037e5febfd5fdefcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_12984 (by decide +kernel)⟩

def bitsblock_12988 (_j : ℕ) : ℕ := 0x790

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12988 : PLift (Branch 0xf80f80c7037e4ee80d00d00c80380380300 0xf80f80c7037e4febfd5fd6fcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_12988 (by decide +kernel)⟩

def bitsblock_12990 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12990 : PLift (Branch 0xf80f80c7037e4de80d00d00c80380300380 0xf80f80c7037e4debfd5fd6fcf73fb37d3fe) :=
  ⟨checkedBranch _ _ bitsblock_12990 (by decide +kernel)⟩

def bitsblock_12992 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12992 : PLift (Branch 0xf80f80c7037e4cea0d40d00c80380300300 0xf80f80c7037e4cebfd5fd6fcf73fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_12992 (by decide +kernel)⟩

def bitsblock_12994 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12994 : PLift (Branch 0xf80f80c7037e4ce90d00d40c80380300300 0xf80f80c7037e4ce9fd1fd6fcf73fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_12994 (by decide +kernel)⟩

def bitsblock_12996 (_j : ℕ) : ℕ := 0x56696000190000190000190000190060495000590000590000c9100023c00043e000090000c91000205000390000224000390000226000390000228000a3f00104000120c00140e00160f00181000019000019000019006049504bd9600049000409100023200409100023300063c00049000409100023303039800021c00059000023c00083e04bd9600059000023c00059000023e00063f00163500180c001a0e001c0f000190000190060495000590000390000390000490000c9100023000029000021c000624000826004091000233000c3c0ce89a00023f00104000009006049500059000024000040500029000021800029000021b00029000021c000c1d001e0c00200e00019006049500059000049003339a00023000409100023200409100023300083c00009004be9603039800023200049000023300060400059000023c000a3e001440000090060495000590000240000405000390000224000390000226000390000228000c2900220c00009000009000009000009002cd9a00020200040300060400080500019000020c000c0e00300f005210007011000c91000248000690000249008e4a

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_12996 : PLift (Branch 0xf80f80c7037e4ce88d00d00cc0380300300 0xf80f80c7037e4ce8fd1fd2fcf73fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_12996 (by decide +kernel)⟩

def bitsblock_13924 (_j : ℕ) : ℕ := 0x56696000690000c9100024800009000009000009000009006049500059000059005599600029000021900029000021b03039800021c00083d000a3e00059004b09600039005599600019000021900042603059800020f00083104bd9600049000023100043204b09600049000023100049000023200063300143d04be9603039800021c00059000023d00063e001c3f002840002a01002c02002e0300300400009000009000009006049504bc9600049000409100023200409100023300063d00049000409100023303039800021c00059000023d00083e04bc9600059000023d00059000023e00063f001635001801001a02001c0300009000009000039000409100022806049500039000039000049005599600019000021900043103039800021c000825000a260cb89a00023300059000023d00059000023e001240001429001801001a0200009006049500059000039000039000049004b296000232000190000210000625000826004091000233000c3d00039000039004be9603039800021c00042500062600409100023300059000023d000c3e000490000290000190013b9a00021900039000022500061b00083104b29600049000023100043200029000039000022600049000023100049000023200083300059000023d00059000023e001a3f00344000360104bc9600059000039000039004bd9603059800023100029000021c000625000826004091000233000c3d00019004b19600049000023200049000023300061000059000023d000a3f00184005719500029000021900029000021b00029000021c00081d000090000201002402005c0300780400960500069000024800ca4900ce4a

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_13924 : PLift (Branch 0xf80f80c7037e4ce80d00d00c80380300300 0xf80f80c7037e4ce87d1fd2fcb73fb37d37e) :=
  ⟨checkedBranch _ _ bitsblock_13924 (by decide +kernel)⟩

def bitsblock_14643 (_j : ℕ) : ℕ := 0x790000c91000254001991000255

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_14643 : PLift (Branch 0xf80f80c7037e48e80d00d00c80300300300 0xf80f80c7037e4bebfd5fd6fcf737b3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_14643 (by decide +kernel)⟩

def bitsblock_14648 (j : ℕ) : ℕ := (if j < 1 then 0x90000202000430000631056596000290000219000432000c3c04bd9600049005659600019000020e00043000063105659600029000021900043200059000023c000e3d04be9600029000021c00059000023c00059000023d00083e002435002624002825002a2600039000039006049500059005659605589604bc96000090000204000418000619004091000232000a3c05659605589604bd9600019000021000041800061900409100023200059000023c000c3d04be9600019000029000021900049000023000049000023100083200059000023c00059000023d000e3e002640002824002a2500039006049500059000019000409100021000043c04bd9600009005659600029000021900040200049000023000083100409100023200059000023c000e3d00144005659600029000021900029000021c00061d001c2406049500059004bc9600019005589600029000021800040e000630004091000231004091000232000c3c00009004b09600049000023100049000023200060400059000023c000a3d00184005659600029000021900029000021c00061d000390000224002225004026006c28009829009c480003900040910002280003900003900003900c2898000590000490001991000231057295000290000218000290000219000632000a3c00199100023d04be9600029000021c00059000023c00059000023d00083e001635001824001a25001c2600039000039006049500059000199100409100023200043c00009004be9600049000023200040400059000023c00083e000e4005719500019000020c00019000020e000190000210000811001824001a2500039006049500059004bc9605399a00023000199100023100409100023200083c00199100023d000c4005729500029000021800029000021900029000021c00081d00162400009000009000009000009002c79a000201000402000604000805000390000224000c25002426004028005e2900069000024800644901024a005a9100024b00409100024c005a9100024d000790000254010e55011256 else 0x790001991000255000790000c910002540006900019910002490006900003900040910002280003900003900003900c289800059000049004bc96055896)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_14648 : PLift (Branch 0xf80f80c7037e40e80d00d00c00300300300 0xf80f80c7037e47ebfd5fd6fc773fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_14648 (by decide +kernel)⟩

def bitsblock_15445 (_j : ℕ) : ℕ := 0x61295

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15445 : PLift (Branch 0xf80f80c7037e00e00d00d00c00300300300 0xf80f80c7037e3fe3fddfdefcf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15445 (by decide +kernel)⟩

def bitsblock_15446 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15446 : PLift (Branch 0xf80f80c7036e00e00d00d00c00300300200 0xf80f80c7036e7febfddfdefcf73fb3fd2fe) :=
  ⟨checkedBranch _ _ bitsblock_15446 (by decide +kernel)⟩

def bitsblock_15447 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15447 : PLift (Branch 0xf80f80c7034e00e00d00d00c00300200200 0xf80f80c7035e7febfddfdefcf73fb2fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15447 (by decide +kernel)⟩

def bitsblock_15448 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15448 : PLift (Branch 0xf80f80c7030e00e00d00d00c00200200200 0xf80f80c7033e7febfddfdefcf72fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15448 (by decide +kernel)⟩

def bitsblock_15449 (_j : ℕ) : ℕ := 0x89200339100022c

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15449 : PLift (Branch 0xf80f80c7020e00e00d00c00c00200200200 0xf80f80c702fe7febfddfcefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15449 (by decide +kernel)⟩

def bitsblock_15452 (_j : ℕ) : ℕ := 0x892004091000238

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15452 : PLift (Branch 0xf80f80c7000e00e00c00c00c00200200200 0xf80f80c701fe7febfcdfdefdf73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15452 (by decide +kernel)⟩

def bitsblock_15455 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15455 : PLift (Branch 0xf80f80c6000e00e00c00c00c00200200000 0xf80f80c60fff7ffbfddfdefdf73fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_15455 (by decide +kernel)⟩

def bitsblock_15456 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15456 : PLift (Branch 0xf80f80c4000e00e00c00c00c00200000000 0xf80f80c50fff7ffbfddfdefdf73fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15456 (by decide +kernel)⟩

def bitsblock_15457 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15457 : PLift (Branch 0xf80f80c0000e00e00c00c00c00000000000 0xf80f80c30fff7ffbfddfdefdf71fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15457 (by decide +kernel)⟩

def bitsblock_15458 (_j : ℕ) : ℕ := 0x99200339100022d004091000239004d91000245

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15458 : PLift (Branch 0xf80f8080000e00c00c00c00c00000000000 0xf80f80bf0fff7fdbffdffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15458 (by decide +kernel)⟩

def bitsblock_15465 (_j : ℕ) : ℕ := 0x992004091000239004d91000245005a91000251

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15465 : PLift (Branch 0xf80f8000000c00c00c00c00c00000000000 0xf80f807f0ffd7ffbffdffefff73fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15465 (by decide +kernel)⟩

def bitsblock_15474 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15474 : PLift (Branch 0xf80f6000000c00c00c00c00800400400000 0xf80f70ff0fff7ffbffdffefbf77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_15474 (by decide +kernel)⟩

def bitsblock_15476 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15476 : PLift (Branch 0xf80f5000000c00c00c00c00800400000400 0xf80f50ff0fff7ffbffdffefbf77fb3fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_15476 (by decide +kernel)⟩

def bitsblock_15481 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x24b000e4c05749500059000024000069000024800069000024900069000024a00069000024b00069000024c000e4d000790000254000790000255000790000256000790000257000790000258002c5900a45a00aa08001894000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c00be38013e4402105002305c000992000209023a15000892004091000238004d91000244005a9100025000089200089200089200089200259400020800041400062000082c004091000238004d91000244000892000892000892002594000208000414000620000892000892002594000208000414000892000c91000208002594000892000208000414000820000e2c004091000238000892000892002594000208000414000892000c91000208002594000892000208000414000820000892000c91000208002594000892000208000414002594000c91000208000892000214000620000e2c000892000c91000208002594000892000208000414002494000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c001638003244004a5000585c000c91000209000992000215006421000892004091000238004d91000244005a9100025000089200089200089200089200199400020800041400062000082c004091000238004d91000244000892000892000892001994000208000414000620000892000892001994000208000414000892000c91000208001994000892000208000414000820000e2c004091000238000892000892001994000208000414000892000c91000208001994000892000208000414000820000892000c91000208001994000892000208000414001994000c91000208000892000214000620000e2c000892000c91000208001994000892000208000414002494000c91000208000892000214000620001894000c9100020800089200021400089200022000082c001638003244004a5000585c000c9100020900099200021500099200022100662d else 0x892057795004d91000259000790057595005a9100024d000454057595005a9100024d000790000254000655057595005a9100024d000790000254000790000255000856057595005a9100024d000790000254000790000255000790000256000a57057595005a9100024d000790000254000790000255000790000256000790000257000c58000290004d9100021d05ea9600024a00029005de9600059000024000041d00069000024805599600024905ea9600024a000c4b00029005de9600059000024000041d04c89600024800069000024900069000024a00069000024b000e4c06109500059000024000069000024800069000024900069000024a00069000024b00069000024c000e4d00079000025400079000025500079000025600079000025700079000025800385900625a006608001894000892000208000414000c9400089200020800089200021400062000722c000892057795004091000258004d9100025900079000039000039000039000039000039000029005de9600059000024000041d05ea9600024a000824000a25000c26000e28001029067b9600024b00409100024c005a9100024d00185400039000039000039000039000039000029005de9600059000024000041d05ea9600024a000824000a25000c26000e28001029067b9600024b00409100024c005a9100024d000790000254001a5500039000039000039000039000039005f696000190054d9600059000024000041104c896000248055996000249000a4a000c24000e25001026001228001429067b9600024b00409100024c005a9100024d000790000254000790000255002056068796000290000290000290000190000090000190054d96000590000240000411000618000819000a1b000c1c000e1d04c89600024805599600024905ea9600024a00164b00409100024c005a9100024d000790000254000790000255000790000256002257004091000258000390004d91000229067b9600024b000390066f9600059000024000042900069000024800069000024900069000024a000690) else (if j < 3 then 0x244005a91000250000892000892000892000892061395004091000258004d91000259069395060295000790000256000457004091000258069395000790000257000790000258000659000e5a001408001614001820001a2c004091000238004d91000244000892000892000892002594000208000414000620000892000892001994000208000414000892057695000790069395005a9100024b00409100024c005a9100024d000854069395005a9100024b00409100024c005a9100024d000790000254000a55069395005a9100024b00409100024c005a9100024d000790000254000790000255000c56060295000190000190000190000190000090000090000090000090000090054196049896003f9a00022605d29600023206639600023300059000023e00059000023f000c40000e0200100300120400140500160c00180e001a0f001c10001e1109889800024805599600024900244a06029500069000024a00044b00409100024c005a9100024d00079000025400079000025500079000025600345700409100025806939506029500069000024a00044b06939500069000024b00044c06939500069000024b00069000024c00064d000790000254000790000255000790000256000790000257000790000258001a5900705a00720800009000009000009000009000009000009006129506969500069000024b00044c06969500069000024b00069000024c00064d06939506029500079000025600045700409100025806939500079000025700079000025800065900069000024900069000024a00069000024b00069000024c00069000024d00184f002401002602002803002a04002c05002e06061395004091000258069795000790000257000790000258000659069395005a9100024b00409100024c005a9100024d00079000025500079000025600079000025700409100025800079000025900125a001c07000892000208004e1400c22000c82c004091000238000892000892001994000208000414000892002694000208002494000892000208000414000820 else 0x992000c91000209000892004091000238004d91))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_15481 : PLift (Branch 0xf80f40f0000e00e00e00e00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_15481 (by decide +kernel)⟩

def bitsblock_16510 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16510 : PLift (Branch 0xf80f40ee000e00e00e00c00a00600200000 0xf80f40ef0fff7ffbffdfdefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_16510 (by decide +kernel)⟩

def bitsblock_16512 (_j : ℕ) : ℕ := 0xc91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16512 : PLift (Branch 0xf80f40ed000e00e00e00c00a00600000200 0xf80f40ed0fff7ffbffdfdefbf77fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_16512 (by decide +kernel)⟩

def bitsblock_16514 (j : ℕ) : ℕ := (if j < 1 then 0x804000a05000c0c000e0e00100f00121000141100069000024900069000024a00069000024b00069000024c00069000024d002006000790000254000790000256000790000257000790000258000790000259002c5a003813000c9100020800089200021400622000ac2c016438000892000892057795004d91000259000790000c91000254057595005a9100024d000790000254000655057595005a9100024d000c91000254000790000255000856057595005a9100024d000c91000254000790000255000790000256000a57057595005a9100024d000c91000254000790000255000790000256000790000257000c5800069004c89600024804c99600069000024800044900019006ac9500059000024000041104c896000248000690000249000a4a00019006ac9500059000024000041104c89600024800069000024900069000024a000c4b000190069f9500059000023f00059000024000061104c89600024800069000024900069000024a00069000024b00104c06ac95000590000240000c9100024800069000024900069000024a00069000024b00069000024c000e4d000c91000254000790000255000790000256000790000257000790000258004659006e5a007208007414000892000c91000208002594000892000208000414000820000892000c91000208001994000892000208000414001894000c91000208000892000214000620000e2c000892000c9100020800009000009000009000009000009000009005769500599100024d057595060495000590000240000790000255000790000256000790000257000790000258000c5900069000024900069000024a00069000024b00069000024c00069000024d00184f001c01001e02002003002204002405002606057795004d91000259057595005a9100024d000790000255000790000256000790000257000790000258000790000259000e5a001207000892000208003c14000c94000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c004e3800da44025450 else (if j < 2 then 0x141104c896000248000690000249001a4a00019000019000019000019000009000009000009000009000009006ad95000490000235000402000603000804000a05000c0c000e0e00100f00121000141104c89600024800069000024900069000024a001c4b00019000019000019000019000009006ad9500049000023500040c00060e00080f000a10000c11000c9100024800069000024900069000024a00069000024b00164c005a9100024d000c91000254000790000255000790000256000790000257005e58060495000190000190000190000190000090000090069f9500059000023f00059000024000060500080c000a0e000c0f000e10001011000c9100024800069000024900069000024a00069000024b001a4c06049500069000024c00044d000c91000254000790000255000790000256000790000257000790000258002a5900aa5a00ac0800ae14000892000c91000208002694000892000208000414000820000892000c9100020800009000009000009000009000009000009006069505769500069000024b00044c06069500069000024c00044d06049505739500079000025700045806049500079000025800045900069000024900069000024a00069000024b00069000024c00069000024d00144f001e01002002002203002404002605002806060795057795000790000257000458060795000790000258000459060495005a9100024c005a9100024d00079000025500079000025600079000025700079000025800079000025900105a001a0700089200020800461400019000019000019000019000019000019006ae9506a29500069000024b00044c06969500069000024b00069000024c00064d000090000c9100020700069000024800069000024a00069000024b00069000024c00069000024d000e4f001a0c001c0e001e0f00201000221100241206af9506a39500079000025700045806979500079000025700079000025800065900009000019000019000019000019000009000009000009000009000009006ac950c3098000240000402000603 else 0x89200089200089200089200199400020800041400062000082c000892000892000892002694000208000414000620000892000892060495057395061395000790000256000457000658004d91000259060495057395000790000257000458060495000790000258000459000a5a001408001614000892000c9100020800009000009000009000009000009000009006af9506a395061395000790000256000457000658004d9100025906979506079500079000025600045705779500079000025600079000025700065806979500079000025700079000025800065900125a001c01001e0200200300220400240500260606af9506a395000790000257000458004d9100025906979500079000025700079000025800079000025900085a001007000892000208003a14003e2000562c005e38004d91000244000892000892000892002594000208000414000620000892000892001994000208000414000892000c91000208001994000892000208000414000820000e2c000892000892057695000790000c91000254060495005a9100024c005a9100024d000790000254000855060495005a9100024c005a9100024d000c91000254000790000255000a56060495005a9100024c005a9100024d000c91000254000790000255000790000256000c5700069004c89600024804c99600069000024800044900019000019000019000019000009000009000009000009000009006ad95000490000235000402000603000804000a05000c0c000e0e00100f001210))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_16514 : PLift (Branch 0xf80f40ec080f00e00e00c00a00600000000 0xf80f40ec0fff7ffbffdfdefbf77fb1fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_16514 (by decide +kernel)⟩

def bitsblock_17216 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_17216 : PLift (Branch 0xf80f40ec040e00f00e00c00a00600000000 0xf80f40ec07fe7ffbffdfdefbf77fb1fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_17216 (by decide +kernel)⟩

def bitsblock_17218 (_j : ℕ) : ℕ := 0x4d91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_17218 : PLift (Branch 0xf80f40ec020e00e00f00c00a00600000000 0xf80f40ec03fe7febffdfdefbf77fb1fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_17218 (by decide +kernel)⟩

def bitsblock_17225 (j : ℕ) : ℕ := (if j < 1 then 0x19006ad9506939500049000023300043500060c00009000009000009000009006ad95000490000235000402000603000804000a0500019000020c000e0e00160f002010002c1100069000024900069000024a003e4b06ad9506939500049000023300043500069000024900069000024a00069000024b000c4c005a9100024d00c00600079000025400079000025600079000025700e05800009000009000009000009000009000059006ac95069f95060e9500069000024a00044b00064c00083d06ac95069f9500019006939500049000023300041000069000024900084b000a4c06029500029000021c00041e00059000023d00123e06ac95060e9500019006939500049000023300041000069000024900084a000a4c06939500039000022800042a00059000023d00059000023e00143f004d9106939500049000023300043600059000023d00059000023e00059000023f000c4006ac95005a9100024c00059000023d00059000023e00059000023f000590000240000c42004801004a02004c03004e0400500500069000009000009000009000009006ac95004d91000240000401000602000803000a0406ac95004d9100024000040500104900019000019000019000019006ac95004d9100024006029500029000021c00041d00080c000a0e000c0f000e1006ac95004d9100024000041100069000024900164a00019000019000019000019006ac95004d9100024006939500039000022800042900080c000a0e000c0f000e1006ac95004d9100024000041100069000024900069000024a00184b000190000190000190000190069f95060e9500009006939500049000023300040400059000023c00083e000a3f06939500049000023300043500100c00120e00140f001610069f95060e9500059000023e00043f004d9100024000081100069000024900069000024a00069000024b00264c06ac95004d9100024000069000024900069000024a00069000024b00069000024c000c4d00720600079000025400079000025600079000025700079000025800cc5902e25a else (if j < 2 then 0x90000201000802001003001c04002a05003a4900019000019000019000019006ac950c309800024000040c00060e00080f000a1000019000019000019006ac950c309800023500040c00060e00080f00019000019006119506029500029000021c00041d00060c00080e00019006a19506939500039000022800042900060c00009000009000009000009006a195000390000229000402000603000804000a0500019000020c000e0e00160f002010002a1100069000024900384a06a19506939500039000022800042900069000024900069000024a000a4b005a9100024c005a9100024d00820600079000025400079000025600a05700009000009000009000009000009006939506029500049000023200043306939500049000023300043506939500049000023300049000023500063600100100120200140300160400180500069000009000009000009000009006ad95069395000490000233000440000601000802000a03000c0400009000009000009006ad95069f95060e9500059000023e00043f000640000801000a02000c0300009000009006ad9506939500049000023300043500060100080200009006ad9506939500049000023300043500060106ad95069395000490000233000435000090000201000802001003001a0400280500364900019000019000019000019006ad9506939500049000023300044000060c00080e000a0f000c1000019000019000019006119506029500029000021c00041d00060c00080e000a0f00019000019006ad9506939500049000023300043500060c00080e00019006ad9506939500049000023300043500060c00009000009000009000009006ad95000490000235000402000603000804000a0500019000020c000e0e00160f002010002c11000690000249003c4a00019000019000019000019006ad9506939500049000023300044000060c00080e000a0f000c1000019000019000019006a19506939500039000022800042900060c00080e000a0f00019000019006ad9506939500049000023300043500060c00080e else 0x6af9506a395061395000790000256000457000658004d9100025900079000069000069006ac95069f95060e9500019000019000019006939505729500039000022600043300060c00080e000a0f069395060295000490000232000433000610000c9100023c00059000023d00163e00183f001a40001c48001e49005a9100024a005a9100024b005a9100024c005a9100024d00285400009000009000009000009000009006029505729500029000021b00041c06029500029000021c00041d06029500029000021c00029000021d00061e00100100120200140300160400180500069000009000009000009000009006ac95069f9506119506029500029000021c00059000023d00063e00083f000a40000c01000e0200100300120400009000009000009006ac95069f9506119500059000023e00043f000635000801000a02000c03000090000090069f950a289806119500059000023e000440000629000801000a0200009006ac95069f9506119500059000023e00043f00064000080106119506029500029000021c00041d000090000201000802001203001e04002c0500404906119506029500029000021c00041d00069000024900084a005a9100024b005a9100024c005a9100024d005006000790000254006c5600009000009000009000009000009006939505729500039000022600042806939500039000022800042906939500039000022800039000022900062a00100100120200140300160400180500069000009000009000009000009006ac9506a19506939500039000022800043f000640000801000a02000c03000e0400009000009000009006ac9506a195060e9500059000023e00043f000635000801000a02000c0300009000009006ac9506a195060e9500059000023e00043f000640000801000a0200009006a19506939500039000022800042900060106a195069395000390000228000429))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_17225 : PLift (Branch 0xf80f40ec01fe02e00e00d00b00700180100 0xf80f40ec01fe7febfedfdefbf77fb1fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_17225 (by decide +kernel)⟩

def bitsblock_17972 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x60295000490000232000433004d91000235069395000490000233000490000235000636000c91000254001056001257001458004d91000259000690000790000790000c91000254000456000790000c9100025406a195069395000390000228000429000c91000254000856000c57000790000c9100025406ad95069395000490000233000435000c9100025400085606ad95069395000490000233000435000c91000254000790000256000a57001658000790000c9100025406ac95004d91000240000c9100025400065606ac95004d91000240000c91000254000790000256000857069f95004d9100023f004d91000240000c91000254000790000256000790000257000c58001e5900464800009000009000009000009000079000079006a19500039000022900045600065706ad9500049000023500045806ac95069f9506449800025700045800059000023e00059000023f000590000240000c43001802001a03001c04001e05000c9100020700069000024800244a06939505729500039000022600042806939500039000022800042906939500039000022800039000022900062b00069000024800069000024a00144b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024800069000024a00069000024b00164c005a91000090000c9100020700059000023c00059000023e00059000023f000590000240000c4300069000024800069000024a00069000024b00069000024c00164d00ac4f00c40c0000900000900000900000900000900007900007900007900c9098000490000235000490000236000656000857000a58004d9100025900079000079006a19500039000022900045600065706ad9500049000023500045806ac95069f9500079000025700045800059000023e00059000023f000590000240000c4300069000024a00069000024b00069000024c00069000024d00204f002e02003003003204003405003606000c9100020700019000020c003c0e01020f01cc10029411034a12 else 0x69f9500079000025700045800059000023e00059000023f000590000240001043001602001803001a04001c05000c9100020700069000024800069000024a00069000024b00264c005a91000090000c9100020700059000023c00059000023e00059000023f000590000240000c4300069000024800069000024a00069000024b00069000024c00164d00a84f00c20c00c40e00c60f00019000019006af9506a395061395069395060295000490000232000433004d91000235069395000490000233000490000235000636000c91000254001056001257001458004d91000259000690000790000790000c91000254000456000790000c9100025406119506029500029000021c00041d000c91000254000856000c57000790000c9100025406ad95069395000490000233000435000c9100025400085606ad95069395000490000233000435000c91000254000790000256000a57001658000790000c9100025406ac95004d91000240000c9100025400065606ac95004d91000240000c91000254000790000256000857069f95004d9100023f004d91000240000c91000254000790000256000790000257000c58001e5900464806029505729500029000021b00041c06029500029000021c00041d06029500029000021c00029000021d00061f00069000024800124a00009000009000009000009000079000079006a19500039000022900045600065706ad9500049000023500045806ac95060e950a489800025600079000025700065800059000023e00059000023f000590000240000e43001a02001c03001e04002005000c9100020700069000024800069000024a00284b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024800069000024a00069000024b00164c005a91000090000c9100020700059000023c00059000023e00059000023f000590000240000c4300069000024800069000024a00069000024b00069000024c00164d00ae4f00c60c00c80e00019006af9506a395061395069395) else (if j < 3 then 0x235000c91000254000790000256000790000257000c5800225900384806029505729500029000021b00041c06029500029000021c00041d06029500029000021c00029000021d00061f00069000024800124a06939505729500039000022600042806939500039000022800042906939500039000022800039000022900062b00069000024800069000024a00144b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024800069000024a00069000024b00164c000090000090000090000090005a9106ac95069f9500079000025700045800059000023e00059000023f000590000240000c43000e02001003001204001405000c9100020700069000024800069000024a00069000024b00069000024c00204d00964f00ae0c00b00e00b20f00b41000019000019000019006af9506a39506139506939505729500039000022600042806939500039000022800042906939500039000022800039000022900062a000c91000254001256001457001658004d91000259000690000790000790000c91000254000456000790000c9100025406ac950c3098000235000c91000254000656000a57000790000c9100025406119506029500029000021c00041d000c9100025400085606a195069395000390000228000429000c91000254000790000256000a57001658000790000c9100025406ac95004d91000240000c9100025400065606ac95004d91000240000c91000254000790000256000857069f95004d9100023f004d91000240000c91000254000790000256000790000257000c58001e5900444806029505729500029000021b00041c06029500029000021c00041d06029500029000021c00029000021d00061f00069000024800124a06939505729500039000022600042806939500039000022800042906939500039000022800039000022900062b00069000024800069000024a00144b000090000090000090000090005a9106ad95000490000235000458069f95060e950c5098000256000457 else (if j < 4 then 0x254069395060295000490000232000433069395000490000233000435069395000490000233000490000235000636000c91000254001256069395060295000490000232000433069395000490000233000435069395000490000233000490000235000636000c91000254000790000256001457002a5800465a000590004d91000790000c9100025406ac95069f95000090069395000490000233000404000c9100024800084b000a4c06029500029000021c00041e000c9100025400125606ac95060e95000090069395000490000233000404000c9100024800084a000a4c06939500039000022800042a000c91000254000790000256001457069f95060e95000090069395000490000233000404000c9100024800084a000a4b069395000490000233000436000c9100025400079000025600079000025700165800405a00423c06029505729500029000021b00041c06029500029000021c00041e06029500029000021c00029000021e00061f00059000023c00123e06939505729500039000022600042806939500039000022800042a06939500039000022800039000022a00062b00059000023c00059000023e00143f004d91069395000490000233000436004d9100049000023600043700059000023c00059000023e00059000023f001040000090000c91000206000c9100020700059000023c00059000023e00059000023f000590000240000e4200884300e00c00e20e00e40f00e61000e81100019000019000019000019006af9506a395061395069395060295000490000232000433004d91000235069395000490000233000490000235000636000c91000254001056001257001458004d9100025900069006ad9506a195061195000790000790000c91000254000456069395000390000228000457069395000490000233000437000c9100023c00103e00123f001440000790000c9100025406ac95004d91000240004d9100021d000c9100025400085606ac95004d91000240004d91000229000c91000254000790000256000a57069f95004d9100023f004d91 else 0x19000019000019000019000019006af9506a39506139506ae9500599100024d069395000490000233000490000235000636000c91000254000c56000e57001058000790000790000c91000254000456000790000c9100025406939505729500039000022600042806939500039000022800042906939500039000022800039000022900062a000c91000254001256001657000790000c91)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_17972 : PLift (Branch 0xf80f40ec01fe00e00e00d00b00700100100 0xf80f40ec01fe7debfedfdefbf77fb17d1fe) :=
  ⟨checkedBranch _ _ bitsblock_17972 (by decide +kernel)⟩

def bitsblock_19047 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19047 : PLift (Branch 0xf80f40ec01ee00e00e00d00b00700100000 0xf80f40ec01ee7febfedfdefbf77fb1fd0fe) :=
  ⟨checkedBranch _ _ bitsblock_19047 (by decide +kernel)⟩

def bitsblock_19048 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19048 : PLift (Branch 0xf80f40ec01ce00e00e00d00b00700000000 0xf80f40ec01de7febfedfdefbf77fb0fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_19048 (by decide +kernel)⟩

def bitsblock_19049 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19049 : PLift (Branch 0xf80f40ec018e00e00e00d00b00600000000 0xf80f40ec01be7febfedfdefbf76fb1fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_19049 (by decide +kernel)⟩

def bitsblock_19050 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19050 : PLift (Branch 0xf80f40ec010e00e00e00d00a00600000000 0xf80f40ec017e7febfedfdefaf77fb1fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_19050 (by decide +kernel)⟩

def bitsblock_19051 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19051 : PLift (Branch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ec00fe7febfedfcefbf77fb1fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_19051 (by decide +kernel)⟩

def bitsblock_19054 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19054 : PLift (Branch 0xf80f40eb000e00e00e00c00a00400200200 0xf80f40eb0fff7ffbffdfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_19054 (by decide +kernel)⟩

def bitsblock_19056 (j : ℕ) : ℕ := (if j < 1 then 0x790000257000c5806049505739500069000024b00044c06049500069000024c00044d000790000254000790000255000790000256000790000257000790000258001459003e5a004608001894000892000208000414000c9400089200020800089200021400062000522c00e838000892000892001994000208000414000892057795004d91000259000790057595005a9100024d000454057595005a9100024d000790000254000655057595005a9100024d000790000254000790000255000856057595005a9100024d000790000254000790000255000790000256000a57057595005a9100024d000790000254000790000255000790000256000790000257000c5800069004c89600024805599600024900019006ac95000590000240000411000690000248055996000249000a4a00019006ac9500059000024000041104c89600024800069000024900069000024a000c4b000190054d9600059000023f00059000024000061104c89600024805599600024900069000024a00069000024b00104c06ac9500059000024000069000024800069000024900069000024a00069000024b00069000024c000e4d000790000254000790000255000790000256000790000257000790000258004459006e5a00720800009000009000009000009000009000009006969500599100024d06959506ac95000590000240000790000255000790000256000790000257000790000258000c5900069000024900069000024a00069000024b00069000024c00069000024d00184f001c01001e02002003002204002405002606069795004d91000259069595005a9100024d000790000255000790000256000790000257000790000258000790000259000e5a001207000892000208003c1400b020000892001894000208001894000892000208000414000c94000892000208000892000214000620000e2c000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c00163800da44027250 else (if j < 2 then 0x790000254000790000255000856061195005a9100024d000790000254000790000255000790000256000a57061195005a9100024d000790000254000790000255000790000256000790000257000c5805739506029500069000024a00044b05739500069000024b00044c05739500069000024b00069000024c00064d000790000254000790000255000790000256000790000257000790000258001a5900445a005008001994000892000208000414005620005c2c000892000892001994000208000414000892057695000790061195005a9100024d000454061195005a9100024d000790000254000655061195005a9100024d000790000254000790000255000856061195005a9100024d000790000254000790000255000790000256000a57061195005a9100024d000790000254000790000255000790000256000790000257000c5806949500019000019000019000019000009000009005359600059000023f00059000024000060500080c000a0e000c0f000e1000101100069000024805599600024900069000024a00069000024b001a4c06949500069000024c00044d000790000254000790000255000790000256000790000257000790000258002a5900545a00560800009000009000009000009000009000009006129506969500069000024c00044d06119506949500079000025800045900069000024900069000024a00069000024b00069000024c00069000024d00104f001601001802001a03001c04001e05002006061395069795000790000258000459061195005a9100024d000790000255000790000256000790000257000790000258000790000259000e5a001407000892000208003814009020000892061395060795057795000790000257000458000659000790061195005a9100024d000454061195005a9100024d000790000254000655061195005a9100024d000790000254000790000255000856061195005a9100024d000790000254000790000255000790000256000a57061195005a9100024d000790000254000790000255000790000256 else 0x89200089200089200089200199400020800041400062000082c000892000892000892061395004d91000259069495057195000790000255000790000256000790000257000858069495000790000258000459000e5a001208001414001620000892000892001994000208000414000892061395004d9100025905739506079500079000025600045705739500079000025700045805739500079000025700079000025800065900105a001408000090000090000090000090000090000090061395004d9100025906979506079500079000025600045705779500079000025500079000025600079000025700085806979500079000025700079000025800065900145a001801001a02001c03001e04002005002206061395004d9100025906979500079000025700079000025800079000025900085a000c07000892000208003214004820004e2c006638004d91000244000892000892000892069695000790061195005a9100024d000454061195005a9100024d000790000254000655061195005a9100024d000790000254000790000255000856061195005a9100024d000790000254000790000255000790000256000a57061195005a9100024d000790000254000790000255000790000256000790000257000c5806029505719500069000024900044a06029500069000024a00044b06029500069000024a00069000024b00064c06029500069000024a00069000024b00069000024c00084d000790000254000790000255000790000256000790000257000790000258002259004c5a004e08005014005220000892000892001994000208000414000892061395057795060795000790000256000457057795000790000257000458000a59000790061195005a9100024d000454061195005a9100024d000790000254000655061195005a9100024d))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19056 : PLift (Branch 0xf80f40ea080f00e00e00c00a00400200000 0xf80f40ea0fff7ffbffdfdefbf75fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_19056 (by decide +kernel)⟩

def bitsblock_19795 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x820200fa0301940402540502f606061395004d91000259000790061195005a9100024d000455061195005a9100024d000790000255000656061195005a9100024d000790000255000790000256000857061195005a9100024d000790000255000790000256000790000257000a5800069005599600024905ea9600024a00069000029000029000029000029006ac95004d91000240069395000390000228000429000818000a19000c1b000e1c05de96004d9100024000041d00144800029000029000029000029006ac95004d91000240069395000390000228000429000818000a19000c1b000e1c05de96004d9100024000041d00069000024800164905ea9600024a002e4b000690000290000290000290000290069f9500059000019006939500049000023300041000063c06939500019005149800022500049000023000049000023100083300059000023c000c3d00143f069395000490000233000435001a18001c19001e1b00201c05de96004d9100024000041d002648055996000249000190000190000190000190069f9500059006939506029500049000023200043300063c05de9600023e000a3f06939500049000023300043500100c00120e00140f001610054d96000090000090000090000090069395060295000490000232000433000601000802000a03000c0400059000023c05de9600023e00123f054d9600059000023f00044000181100069000024805599600024900344a000290000290000290000290000590054d9600023d06939500039000022800043f069395000490000233000435000c18000e1900101b00121c05de9600019006939500049000023300041000059000023c054d9600023d00059000023f000c40000e1d00069000024800069000024900069000024a00284b00864c00069006ac95004d91000240000448005a91000249005a9100024a005a9100024b005a9100024c000e4d00079000025500079000025600079000025700079000025800d05900ee5a00f207050608050814050a20050c2c050e38004d91000244005a91000250 else (if j < 2 then 0x69000024b00069000024c00184d00924f009601009802000090061395004d91000259000690000290000290000290000290061195004d9100024300041900061b00081c000a1d061195055996000790000255000790000257000790000258000859000a1f00164906119505ea9606ac95004d9100024000079000025500065605ea9600079000025600045705ea9600079000025600079000025700065800125900069000024900164a06939505719500039000022500039000022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9100029005f69600079000025800041f00059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a00069000024b00069000024c00184d00724f007601061395004d9100025900069006119505599606ac95004d91000240000455055996000790000255000456055996000790000255000790000256000657055996000790000255000790000256000790000257000858001859001a49000190000190000190000190061195054d9600059000023f00059000024000064300080e000a0f000c10000e1106119505ea96000790000256000790000257000790000258000859000a13000690000249001c4a06939505719500039000022500039000022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9100019006ac9500079000025800041300059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a00069000024b00069000024c00184d007c4f000090000201 else 0x5659600059000023d05de9600023e00063f069f9500059000023f000440000c55069f9505f69600059000023e00043f069f9500059000023f000440000790000255000c56000590054d9600023d05de9600023e06939500039000022800059000023d05de9600023e00083f00029006939500049000023300041c054d9600023d00059000023e00059000023f000c40000790000255000790000256001e57069f9500029006939500049000023300041c00059000023d05de9600023e000a3f069f9500059000023f000440000790000255000790000256000790000257001658004e5900069000024900069000024a00069000024b00564c005a9106ac95069f9500079000025700045800059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a00069000024b00069000024c00184d00b64f00ba0100bc0200be03000090000090061395004d9100025900069006119505599606ac95004d91000240000455055996000790000255000456055996000790000255000790000256000657055996000790000255000790000256000790000257000858001859001a4906119505ea9606ac95004d9100024000079000025500065605ea9600079000025600045705ea9600079000025600079000025700065800125900069000024900164a06119500079006ac95004d9100024000045506ac95004d9100024000079000025500065606ac95004d91000240000790000255000790000256000857000590054d9600023d05de9600023e00029006939500049000023300041c00059000023d05de9600023e000a3f004d91000240000790000255000790000256000790000257001858002c5900069000024900069000024a00324b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9106ac95069f9500079000025700045800059000023d00059000023e00059000023f000590000240000e4300069000024900069000024a)) else (if j < 4 then 0x59000023d00059000023e00059000023f00059000024000344200aa43011401011602011803011a04011c05000090000090000090000090061395004d9100025900069006119505599600029000029000029006ac95004d9100024000019000021100061900081b000a1c004d9100021d000e5505599600079000025500045605599600079000025500079000025600065705599600079000025500079000025600079000025700085800225900244906119505ea9606ac95004d9100024006029500029000021c00041d000790000255000a5605ea9600079000025600045705ea96000790000256000790000257000658001659000690000249001a4a06939505719500039000022500039000022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b06939506029500049000023200043306939500049000023300043506939500049000023300049000023500063700069000024900069000024a00069000024b00164c005a9100079006ac95004d9100024000045506ac95004d9100024000079000025500065606ac95004d91000240000790000255000790000256000857069f95004d9100023f004d91000240000790000255000790000256000790000257000c5800205900069000024900069000024a00069000024b00069000024c002a4d00964f009a01009c02009e0300a004000090000090000090061395004d9100025900069006119505599606ac95004d91000240000455055996000790000255000456055996000790000255000790000256000657055996000790000255000790000256000790000257000858001859001a4906119505ea9606ac95004d9100024000079000025500065605ea9600079000025600045705ea9600079000025600079000025700065800125900069000024900164a06939504a49600039000022500039000022600062806939500039000022800042906939500039000022800039000022900062b00069000024900069000024a00164b061195000790069f95 else (if j < 5 then 0x6939505719500039000022500039000022600062806939500039000022800042906939500039000022800039000022900062a00125506939505719500039000022500039000022600062806939500039000022800042906939500039000022800039000022900062a00079000025500145600285700079006939506029500049000023200043306939500049000023300043506939500049000023300049000023500063600105506939506029500049000023200043306939500049000023300043506939500049000023300049000023500063600079000025500125606939506029500049000023200043306939500049000023300043506939500049000023300049000023500063600079000025500079000025600145700385800685a000590004d91054d9600029000029000029006ac95069f9506939500039000023300044b00064c000190000212000a19000c1b000e1c05ea96069f9500069000024b00044c00061e001655054d96000790000255000456054d96000790000255000790000256000657054d96000790000255000790000256000790000257000858002a5a002c3d004d9105de9606ac95069f9500019006939500049000023300041000069000024900084b000a4c06029500029000021c00041e00079000025500125605de9600079000025600045705de96000790000256000790000257000658001e5a00059000023d00223e06939505719500039000022500039000022600062806939500039000022800042a06939500039000022800039000022a00062b00059000023d00059000023e00163f004d91069395000490000233000436004d9100049000023600043700059000023d00059000023e00059000023f001040004d9100079006ac95005a9100024c00045506ac95005a9100024c00079000025500065606ac95005a9100024c000790000255000790000256000857069f9500029006939500049000023300041c00069000024905ea9600024a000a4b069f9500069000024b00044c000790000255000790000256000790000257001658002a5a else 0x892000892000892000892000892000090000090000090000090000090061395000790000790061195005a9100024d000455000656000790)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_19795 : PLift (Branch 0xf80f40ea000e00e00e00c00a00400200000 0xf80f40ea07fe7ffbffdfdefbf75fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_19795 (by decide +kernel)⟩

def bitsblock_21094 (_j : ℕ) : ℕ := 0x992000c91000209

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_21094 : PLift (Branch 0xf80f40e8000e00e00e00c00a00400000000 0xf80f40e90fff7ffbffdfdefbf75fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_21094 (by decide +kernel)⟩

def bitsblock_21098 (_j : ℕ) : ℕ := 0x992000c9100020900089200089200089200089200089200269400020800041400062000082c000a38004d91000244005a9100025000089200089200089200089200259400020800041400062000082c000892000892000892002594000208000414000620000892000892002694000208000414000892002694000208002694000892000208000414000820000e2c001638004d91000244000892000892000892002594000208000414000620000892000892002694000208000414000892002694000208002594000892000208000414000820000e2c000892000892002594000208000414000892002694000208002494000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c001c38000892000892002594000208000414000892002494000208002494000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c00163800324400645000865c000992000209009815

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_21098 : PLift (Branch 0xf80f40e4000e00e00e00c00800600000000 0xf80f40e70fff7ffbffdfdef9f77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_21098 (by decide +kernel)⟩

def bitsblock_21253 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x190060295000490000232000410054c9600023c00059000023d000a3e000c24000e25001026001228066f9600023f004d91000240000c91000248000690000249001c4a067b96000290000290000190000090000190069395000490000233000410000618000819000a1b000c1c054c9600023c00059000023d05de9600023e00143f004d91000240000c9100024800069000024900069000024a001e4b000390060295000490000232000428066f9600023f000390000490000233054c9600023c00059000023d00059000023e00059000023f000c40000c9100024800069000024900069000024a00069000024b001c4c007a4d000c9100025400079000025500079000025600079000025700d05802b05902f05a02f40802f61402f82002fa2c02fc38004d91000244005a91000250000892000892000892000892061395004d9100025906939506029500079000025600045706939500079000025700045806939500079000025700079000025800065900105a001408001614001820001a2c000892000892000892002494000208000414000620000892000892001894000208000414000892000c91000208000c94000892000208000414000820000e2c001638004d91000244000892000892000892002494000208000414000620000892000892001894000208000414000892000c91000208000c94000892000208000414000820000e2c000892000892001894000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c001c38000892000892001894000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c00163800324400645000985c039a09039c15 else 0x24805599600069000024800044905ea9600024a000a4b000690055896000248055996000690000248000449000190000190000190057095068796000590054c9600023c05de9600023e00063f069395000490000233000435000c0c000e0e00100f001210068796054d9600059000023c05de9600023e00063f06879600059000023f000440000c1105589600024800069000024900244a000290000290000290000290000590054d96069395000190051498000225000c91000230000490000231000833000a3c000c3d06939500039000022800043f069395000490000233000435001618001819001a1b001c1c05de96000190069395000490000233000410054c9600023c00059000023d00059000023f000c40000e1d05589600024800069000024900069000024a00324b005e4c000690000c9100024806ac95004d9100024000069000024800064906ac95004d91000240000c9100024800069000024900084a06ac95004d91000240000c9100024800069000024900069000024a000a4b005a9100024c001e4d000c9100025400079000025500079000025600a057000690055996000390000390000390000390000590054d9600029000029000029005709500009000020c000418000619000c91000230000490000231000c1c000e3c00103d05de9600023e004d91000235001624001825001a26001c28004d9100022900204800224905ea9600024a067b9600024b000690055896000248055996000690000248000449069395060295000490000232000433069395000490000233000435055896000248000690000249000e4a06939506029500049000023200043306939500049000023300043505589600024800069000024900069000024a00104b00264c000690000c91000248000390000390000390000390000290000290000090000090054c9600059000023d000405000618000819000490000230000490000231000e1c05de9600023e001224001425001626001828066f9600023f004d9100024000069000024800204900039000039000039000039005ea96) else (if j < 3 then 0x602000490000230000490000231000c32000e3c00103d05de9600023e060295000490000232000435001824001a25001c26001e28066f96004d9100024000042905589600024800069000024900284a000290000290000290000290056596000590069395000090000090011f9a00020c051498000225000603000490000230000490000231000c33000e3c00103d066f9600023f069395000490000233000435001818001a19001c1b001e1c05de9605659600059000023d00059000023f00064000081d05589600024800069000024900069000024a002e4b007c4c00069006ac95004d9100024000044806ac95004d91000240000690000248000649005a9100024a005a9100024b005a9100024c00124d00079000025400b05500069005599600039000039000039000039006ac95004d91000240000424000625000826000a28004d91000229000e4800104900069005589600024805599600069000024800044900084a067b9600024b000690055896000248055996000690000248000449000390000390000390000390000590054d96060295000190000290000219000c91000230000490000231000832000a3c000c3d06029500029000021c00043e060295000490000232000435001624001825001a26001c28066f96004d9100024000042905589600024800069000024900264a00019000019000019005709505f696000590054c9600023c00043e066f9600023f069395000490000233000435000c0c000e0e00100f00121005f696054d9600059000023c00043e066f9600023f05f69600059000023e00059000023f000640000e1105589600024800069000024900069000024a00284b00564c000690000c9100024806ac95004d9100024000069000024800064906ac95004d91000240000c9100024800069000024900084a005a9100024b005a9100024c00164d000c91000254000790000255008c5600069005599600029000029000029000029006ac95004d9100024000041800061900081b000a1c004d9100021d000e4800104905ea9600024a000690055896 else 0x992000992000892000892000892000892000892061395004d91000259000790000790061195005a9100024d000454000655000790000c91000254061195005a9100024d000790000254000655000a56000790000c91000254061195005a9100024d000790000254000655061195005a9100024d000c91000254000790000255000856001257000790000c91000254061195005a9100024d000790000254000655061195005a9100024d000c91000254000790000255000856061195005a9100024d000c91000254000790000255000790000256000a57001c58000790000c9100025400069000069000039000039000039000039000029000029000029006ac95004d91000240000190000211000618000819000a1c004d9100021d000e24001025001226001428004d91000229001848001a4905ea9600024a067b9600024b00069005589600024800039000039000039000039000059000059000029000029000019000021900049000023000019000023100081c000a3c000c3d05de9600023e060295000490000232000435001424001625001826001a28066f96004d91000240000429000690000248002249000390000390000390000390056596000590060295000090000090011f9a00020c000290000219))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_21253 : PLift (Branch 0xf80f40e0000e00e00e00c00800400000000 0xf80f40e30fff7ffbffdfdef9f75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_21253 (by decide +kernel)⟩

def bitsblock_22681 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_22681 : PLift (Branch 0xf80f40d0000e00e00c00e00800400000000 0xf80f40df0fff7ffbfddffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_22681 (by decide +kernel)⟩

def bitsblock_22686 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_22686 : PLift (Branch 0xf80f40cf000e00e00c00c00a00600200200 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_22686 (by decide +kernel)⟩

def bitsblock_22688 (j : ℕ) : ℕ := (if j < 1 then 0x6029500069000024a00044b00409100024c005a9100024d000790000254000790000255000790000256002c5700409100025806939506029500069000024a00044b06939500069000024b00044c06939500069000024b00069000024c00064d000790000254000790000255000790000256000790000257000790000258001a5900685a00760800009000009000009000009000009000009006ae9506969500069000024b00044c06969500069000024b00069000024c00064d06939506029500079000025600045700409100025806939500079000025700079000025800065900069000024900069000024a00069000024b00069000024c00069000024d00184f002401002602002803002a04002c05002e0606af95004091000258069795000790000257000790000258000659069395005a9100024b00409100024c005a9100024d00079000025500079000025600079000025700409100025800079000025900125a001c07000892000208004e1400c62001382c00409100023800089200089206079506a39506139500079000025600045706a395000790000257000458000a59000790060595005a9100024d000454060595005a9100024d000790000254000655060595005a9100024d000790000254000790000255000856060595005a9100024d000790000254000790000255000790000256000a57060595005a9100024d000790000254000790000255000790000256000790000257000c58069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d000790000254000790000255000790000256000790000257000790000258001a5900445a005008005214000892000c94000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c00163800804401c250 else (if j < 2 then 0x85a001407000892000208004814006e20008a2c00089200089206079500409100025806a39506139500079000025600045706a395000790000257000458000a59060795004091000258057195000790000255000790000256000790000257000790000258000a59000e5a001c08001e14000892000c94000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c00363800c844000892000892000892002694000208000414000620000892000892060695000790069395005a9100024b00409100024c005a9100024d000854069395005a9100024b00409100024c005a9100024d000790000254000a55069395005a9100024b00409100024c005a9100024d000790000254000790000255000c56060e9500009000009000009000009000009006ac950c309800059005de9600049004379a00023100043206639600023300083d000a3e066f9600039000022800043f001040001201001402001603001804001a0504c89600024800069000024900204a060e9500069000024a00044b00409100024c005a9100024d000790000254000790000255000790000256003057004091000258069395060e9500069000024a00044b06939500069000024b00044c06939500069000024b00069000024c00064d000790000254000790000255000790000256000790000257000790000258001a59006c5a006e0800701400089206af95004091000258069795060795000790000256000457069795000790000257000458000a59000790069395005a9100024b00409100024c005a9100024d000854069395005a9100024b00409100024c005a9100024d000790000254000a55069395005a9100024b00409100024c005a9100024d000790000254000790000255000c5606029500019000019000019000019000009000009000009000009000009006ac950c3098000240000390000229000602000803000a04000c05000e0c00100e00120f001410001611000690000248000690000249001c4a else 0x89200089200089200089206af95004091000258069395060295000790000256000457069395000790000257000458000a59069395060295000790000256000457004091000258069395000790000257000790000258000659000e5a001c08001e1400202000222c00409100023800089200089200089200269400020800041400062000089200089206059506a39506139500079000025600045706a395000790000257000458000a59060595057795000790000255000790000256000790000257000790000258000a59000c5a001808001a1400089206af9506979506079500079000025600045700065806a39506139500079000025600045706a395000790000257000458000a5906979506079500079000025600045706979500079000025700045805779500079000025600079000025700079000025800085900125a00240800009000009000009000009000009000009006af9506979506079500079000025600045700065806a39506139500079000025600045706a395000790000257000458000a59069795060795000790000256000457069795000790000257000458057795000790000255000790000256000790000257000790000258000a5900145a002601002802002a03002c04002e0500300606af9506979500079000025700045806a395000790000257000790000258000659069795000790000257000790000258000790000259))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_22688 : PLift (Branch 0xf80f40ce080f00e00c00c00a00600200000 0xf80f40ce0fff7ffbfddfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_22688 (by decide +kernel)⟩

def bitsblock_23633 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_23633 : PLift (Branch 0xf80f40ce040e00f00c00c00a00600200000 0xf80f40ce07fe7ffbfddfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_23633 (by decide +kernel)⟩

def bitsblock_23639 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x23d000a3f00104005729500029000021900029000021b00029000021c00081d0a8898000249001c4a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256002a57004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00079000025500079000025600079000025700079000025800185900585a00660100680200009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059006939500409100023300043d00019006939505249800023300041000059000023d00083e000e400573950003900002250003900002260003900002280008290a8898000249001a4a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256002857004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00079000025500079000025600079000025700079000025800185900565a00640106af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9500019000019000019000019006939500039000022800039000022900060e00080f000a10000c110a889800024900104a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256001e57004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d000790000255000790000256000790000257000790000258001859004c5a000090000201005c0200c203012c04019e05020806028807000892000208 else 0x45706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059000059005729500029000021900029000021b00029000021c00083d000a3e05739500039000022500039000022600039000022800083f0014400a889800024900184a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256002657004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00079000025500079000025600079000025700079000025800185900545a00620100640200660300680400009000009000009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059006939500409100023300043d06939500409100023300029000021c00059000023d00083e060295000190000190030a9800022500029000022600063100083200039000022800059000023d00059000023e00103f001e350a889800024900224a060e9500069000024a00044b00409100024c005a9100024d000790000255000790000256003057004091000258069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d000790000255000790000256000790000257000790000258001859005e5a006c01006e0200700300009000009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9506ac9500059006939500409100023300043d00019004b196092898000232000490000233000610000590) else (if j < 3 then 0x60e95055996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a5900144906029505729500029000021900029000021b00061c05729500029000021900029000021b00029000021c00081d06029500029000021c00029000021d00061f00069000024900184a06939505739500039000022500039000022600062805739500039000022500039000022600039000022800082906939500039000022800039000022900062b00069000024900069000024a001a4b06949506049500049000023200043300409106939500059000023f000443000490000231000490000232000490000233000c3500409100023700069000024900069000024a00069000024b001a4c005a9106959500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00724f009801009a02009c03009e0400a00500a20600009000009000009000009000009006af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d00085506029505729500029000021900029000021b00061c05729500029000021900029000021b00029000021c00081d06029500029000021c00029000021d00061e00079000025500185606939505739500039000022500039000022600062805739500039000022500039000022600039000022800082906939500039000022800039000022900062a000790000255000790000256001a5700409100025806959506059500059000023e00043f069f95060e9500019006939500049000023300041000069000024900084a000a4b06939500049000023300043600059000023d00059000023e00059000023f00164006959500059000023f000590000240000642000790000255000790000256000790000257000790000258002a5900685a007601007802007a03007c04007e0500009000009000009000009006af9500409100025806a395061395000790000256 else 0x9000009000009000009000009000009006af9500409100025806959506059500059000023e00043f06a39506139506ae95069395000490000233000436000790000255000856000a5706ae9500049000023600043700059000023d00059000023e00059000023f00164006959500059000023f000590000240000642002259000690069f95))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_23639 : PLift (Branch 0xf80f40ce03ee00e00d00d00b00700300000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_23639 (by decide +kernel)⟩

def bitsblock_24452 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x85400009000009000009000009000009006029505729500029000021b00041c05729500029000021b00029000021c00061d06029500029000021c00029000021d00061e001201001402001603001804001a05069f95005a9100024b00409100024c005a9100024d00080600079000025400265600009000009000009000009000009006939505729500039000022600042805729500039000022600039000022800062906939500039000022800039000022900062a001201001402001603001804001a05060e9500019000019000019000019006ac9500059000059005299600029000021b00029000021c00063c00083e05299600039000022600039000022800063f00104000120c00140e00160f00181000019000019000019006ac9500059006939500409100023300043c06939500409100023300029000021c00059000023c00083e06029500009005299600029000022600043000063200039000022800059000023c00059000023e000e3f001c35001e0c00200e00220f05659600019006ac9500059006939500409100023300043c00009006939505249800023300040400059000023c00083e000e4005729500039000022600039000022800062900160c000090000090000090000090069395000390000228000390000229000602000803000a04000c0500019000020c00100e00280f002a10004e11000690000249006a4a060e9500069000024a00044b00409100024c005a9100024d00740600079000025400079000025600945700409100025800009000009000009000009000009006959506059500059000023e00043f069f95060e9505659600069000024900044a00064b06939500049000023300043600059000023d00059000023e00059000023f00124006959500059000023f000590000240000642001e01002002002203002404002605069f95060e9500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d00100600079000025400079000025600079000025700079000025800405901065a01141303a208 else 0x68498000236000402000603000804000a06000790000254000e5600105706ae9500049000023600043700059000023c00059000023e00059000023f001c4006959500059000023f00059000024000064200285905359606939505729500039000022600042805729500039000022600039000022800062906939500039000022800039000022900062b00069000024800069000024a00164b05359600069000024b00044c05359600069000024b00069000024c00064d00224f004e0c00009000009000009000009000009000079000409100025806959500059000023f00059000024000059000024200085905599600069000024a00069000024b00069000024c00069000024d000a4f001602001803001a04001c05001e0600009000009000009000009006ad9506939500049000023300049000023600049000023700059000023e00059000023f000c40005a9100024206959500059000023f000590000240000590000242000843001802001a03001c04001e0500009000009000009006ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f001602001803001a0400009000009006ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f00160200180300009006ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f00160206ae9506a29500069000024b00044c06a29500069000024b00069000024c00064d05599600069000024a00069000024b00069000024c00069000024d000a4f000090000202001803003004004a0500660600860700019000020c00a80e00f80f01501001c411021e1206af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d) else (if j < 3 then 0x22600042805299600039000022600039000022800062906939500039000022800039000022900062b00069000024800069000024a00164b05599600069000024a00069000024b00064c05599600069000024a00069000024b00069000024c00084d003a4f00520c00540e00560f00581000019000019000019006af9500409100025806959506059500059000023e00043f0000900000900000900000900007900007900a889806849800022a00045600065706ae95000490000236000458000c02000e0300100400120606a39506139500079000025600045706a395000790000257000458000a0700059000023c00059000023e00059000023f00244006959500059000023f00059000024000064200305905599606029505359600029000021b00041c05359600029000021b00029000021c00061d06029500029000021c00029000021d00061f00069000024800144a06939505299600039000022600042805299600039000022600039000022800062906939500039000022800039000022900062b00069000024800069000024a00164b05599600069000024a00069000024b00064c05599600069000024a00069000024b00069000024c00084d003a4f006e0c00700e00720f00019000019006af9500409100025806959506059500059000023e00043f06a39506139500009000009000009000009006ae950a8898000236000402000603000804000a06000790000254000e5600105706ae9500049000023600043700059000023c00059000023e00059000023f001c4006959500059000023f00059000024000064200285905299606029505729500029000021b00041c05729500029000021b00029000021c00061d06029500029000021c00029000021d00061f00069000024800144a05299600069000024a00044b05299600069000024a00069000024b00064c05299600069000024a00069000024b00069000024c00084d00284f00540c00560e00019006af9500409100025806959506059500059000023e00043f06a39506139500009000009000009000009006ae95 else 0x89200019000019000019000019000019006af9500409100025800079000079006029505299600029000021b00041c05299600029000021b00029000021c00061d06029500029000021c00029000021d00061e00125400145600079006939505299600039000022600042805299600039000022600039000022800062906939500039000022800039000022900062a00125406939505299600039000022600042805299600039000022600039000022800062906939500039000022800039000022900062a00079000025400145600285700409100025800405a06959506059500059000023e00043f06939506029500049000023200043306939500049000023300043606939500049000023300049000023600063700059000023c00059000023e00059000023f00164006959500059000023f00059000024000064200224300660c00680e006a0f006c10006e1100019000019000019000019006af9500409100025806a39506139506a29506939500039000022800039000022900062a000790000254000a56000c5706a39506139500079000025600045700065800145905599606029505359600029000021b00041c05359600029000021b00029000021c00061d06029500029000021c00029000021d00061f00069000024800144a069395052996000390))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_24452 : PLift (Branch 0xf80f40ce03ce00e00d00d00b00700200000 0xf80f40ce03de7febfddfdefbf77fb2fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_24452 (by decide +kernel)⟩

def bitsblock_25386 (j : ℕ) : ℕ := (if j < 1 then 0x22800062900019000020c00180e00340f003610005211006a4800009000009000009000009006049500059000059006939500409100023300043d00063e04a49600039000022500039000022600039000022800083f00104000120100140200160300180400009000009000009006049504bc9606939500409100023300043d04bc9600059000023d00043e00049005d29600023200039000022800059000023d00059000023e000a3f001435001601001802001a0300009000009006049500059006939500409100023300043d06939500409100023300059000023d00063e048c9600029005719500039000022500041b00063105d296000232048c9600049000023105d29600023200063300059000023d00059000023e00143f00204000220100240200009006049500059000029005d29600021c00043d06939500409100023300059000023d00063e000c4005719500039000022500039000022600039000022800082900160104bc9600059004a49600409100023300043d00019004a49600049000023300041000059000023d00083e000e40057195000390000225000390000226000390000228000829000090000201001a020032030058040074050a889800024800904900fc4a060e95005a9100024a00044b00409100024c005a9100024d000790000255000790000256010a57004091000258069f95060e9500019000019000019000019006049500059006939504bc9600049000023005d29600023200063300083c00009006939500049000023300040400059000023c00083e001240052996000390000226000390000228000629001a0c001c0e001e0f00201006049500009000009000009000009006939504bd9600049000023105d296000232000633000801000a02000c03000e0400059000023c00059000023e00059000023f001640001811000690000248000690000249003e4a00404b069f95060e9500069000024a00044b00064c069f95005a9100024b005a9100024c00064d00079000025500079000025600079000025700079000025800565901765a else 0x6af9500409100025806a39506139500079000025600045706a395000790000257000458000a59000790069f95005a9100024b00409100024c005a9100024d000855069f95005a9100024b00409100024c005a9100024d000790000255000a56060e9500069000019000019000019000019006049500059000059006939500409100023300043c00063e05299600039000022600039000022800063f000e4000100c00120e00140f00161000019000019000019006049504bd9606939500409100023300043c04bd9600059000023c00043e00049005d29600023200039000022800059000023c00059000023e000a3f00143500160c00180e001a0f05719500019006049500059000029005d29600021c00043c06939500409100023300059000023c00063e000c4000029005de96030a9800024000041d000390000224053696000226000390000228000c29001a0c04bd9600059006939500409100023300043c00009004b09600049000023300040400059000023c00083e000e40052996000390000226000390)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_25386 : PLift (Branch 0xf80f40ce03be01e00d00d00b00600300180 0xf80f40ce03be7febfddfdefbf76fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_25386 (by decide +kernel)⟩

def bitsblock_25773 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x39000022600039000022800082906939500039000022800039000022900062b00069000024900069000024a001a4b06049500029000029000029000029005de9600059000024300041900061b00081d000a1f00049000023100049000023200049000023300123500409100023700069000024900069000024a00069000024b001c4c005a9106049500059000024000044300069000024900069000024a00069000024b00069000024c000e4d00a44f00c40106af9500409100025806049506a39506139500019000019000019000019006ae9506849800023600040e00060f000810000a12000790000255000e5600105706ae9500049000023600043700059000023d00059000023e00059000023f001c40060495000590000240000442002259000690069f95060e95055996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a59001449000190000190000190000190069f9500079004a49600039000022800039000022900065600085700409100025806049500059000024000044300100e00120f001410001611069f9504bc9600059004a49600409100023300043d00019004a49600049000023300041000059000023d00083e000e40057195000390000225000390000226000390000228000829000790000256001a57004091000258069f95064498000257064498000258000659002413000690000249003e4a04a49605719500039000022500039000022600062805719500039000022500039000022600039000022800082904a49600039000022800039000022900062b00069000024900069000024a001a4b06049500019000019000019000019000409100059000024300040e00060f000811000a1300049000023100049000023200049000023300123500409100023700069000024900069000024a00069000024b001c4c005a9106049500059000024000044300069000024900069000024a00069000024b00069000024c000e4d00984f00009000020100c002018603028004033005042206 else 0x59000023f000c40064498000255000790000256001257069f95064498000257000458001859000690000249005c4a005a91060e9506049500059006939500409100023300043d048c9606939500049000023300041000059000023d00083e000e40057195000390000225000390000226000390000228000829000790000255001a56001c57004091000258060e95060495048c9606939500049000023300041000059000023d00059000023e00059000023f000c400a4898000255001056060e95000790000256000457060e950a4898000256000790000257000658001c5900069000024900069000024a00404b06049500409106939500059000023f000443000490000231000490000232000490000233000c3500409100023700069000024900069000024a00069000024b00164c005a9106049500059000024000044300069000024900069000024a00069000024b00069000024c000e4d00d64f00f60100f80200009006af9500409100025806049506a39506139506ae95069395000490000233000436000790000255000856000a5706ae9500049000023600043700059000023d00059000023e00059000023f001640060495000590000240000442001c59000690060e95069f95055996000790000255000457004091000258069f95000790000257000790000258000659000e1f001049069f9500079006049500059000029005d29600021c00043d06939500409100023300059000023d00063e000c4005719500039000022500039000022600039000022800082900165506049500059006939500409100023300043d00019006939500049000023300041000059000023d00083e000e40057195000390000225000390000226000390000228000829000790000255001a56003257004091000258069f9506049500029005d29600021c00059000023d00059000023e00059000023f000a40064498000255000790000256001057069f95064498000257000458001659000690000249004e4a069395057195000390000225000390000226000628057195000390000225) else (if j < 3 then 0x4bc9600059000023d00043e00049005d29600023200039000022800059000023d00059000023e000a3f00143500165506049504bc9606939500409100023300043d04bc9600059000023d00043e00049005d29600023200039000022800059000023d00059000023e000a3f001435000790000255001856003057004091000258069f9506049504bc9600059000023d00059000023e00059000023f000840064498000255000790000256000e57069f95064498000257000458001459000690000249004a4a06939504a49600039000022500039000022600062805719500039000022500039000022600039000022800082906939500039000022800039000022900062b00069000024900069000024a001a4b004091069f95060e9500079000025600045700409100025800085900069000024900069000024a00069000024b00104c005a9106049500059000024000044300069000024900069000024a00069000024b00069000024c000e4d00984f00aa0100ac0200ae0300009000009006af9500409100025806049506a39506139506ae95069395000490000233000436000790000255000856000a5706ae9500049000023600043700059000023d00059000023e00059000023f001640060495000590000240000442001c59000690069f95060e95055996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a59001449069f9500079006049500059006939500409100023300043d06939500409100023300059000023d00063e048c9600029005719500039000022500041b00063105d296000232048c9600049000023105d29600023200063300059000023d00059000023e00143f00204000225506049500059006939500409100023300043d048c96000190030a9800020f05d29600023200049000023300081000059000023d000c3f00124005de9600029000021c00041d000790000255001a56003e57004091000258069f95060495048c9606939500049000023300041000059000023d00059000023e else (if j < 4 then 0x790000255000456000657004091000237000a3d000c3e000590069f9504a496000390000225000390000226000390000228000857004091000237000c3d069f9504a49600039000022500039000022600039000022800085700409100023700059000023d000e3e001c3f002a40069f95060e95000790000256000457069f95000790000257000458000a59003649060495000590000590069f9500079006939500409100023300045505de9600029000021c000790000255000656000c5700409100023700103d00123e000590069f9504a496000390000225000390000226000390000228000857004091000237000c3d069f9504a49600039000022500039000022600039000022800085700409100023700059000023d000e3e001c3f003040069f9506049500059006939504bd9600049000023105d29600023200063300083d00019006939500049000023300041000059000023d00083e00124004a496000390000225000390000226000390000228000829064498000255000790000256002057069f95064498000257000458002659000690000249005a4a06939505719500039000022500039000022600062804a49600039000022500039000022600039000022800082906939500039000022800039000022900062b00069000024900069000024a001a4b06049504b09600049000023100049000023200049000023300083500409100023700069000024900069000024a00069000024b00124c005a91069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00069000024c00144d00d24f00ea0100ec0200ee0300f00400009000009000009006af9500409100025806049504bc9600059000023d00059000023e00059000023f000840060495000590000240000442000e59000690069f95060e95055996000790000255000456000657004091000258069f95060e95000790000256000457069f95000790000257000458000a59001449069f9500079006049504bc9606939500409100023300043d else 0x9000009000009000009000009006af95004091000258000790000790069f95005a9100024b00409100024c005a9100024d000855000a5600079006939505719500039000022500039000022600062805719500039000022500039000022600039000022800082906939500039000022800039000022900062a00165506939505719500039000022500039000022600062805719500039000022500039000022600039000022800082906939500039000022800039000022900062a000790000255001856003057004091000258003e5a06049506939506ae95000790000290000290000290069f9500039000022a00041900061b00081e000a55000190048c96000190069f9500039000022a00040e00060f000812000790000255000c5600029000019000029000039000022600044900064a00039000022a000790000255000790000256000e5700264f00049000023105d296000232002c3306939500049000023300043606939500049000023300049000023600063700059000023d00059000023e00059000023f003e40060495000590000240000442004443008601008802008a03008c04008e0500009000009000009000009006af9500409100025806a39506139506a29506939500039000022800039000022900062a000790000255000a56000c5706a395061395000790000256000457000658001459000690060495000590000590069f95060e95055996)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_25773 : PLift (Branch 0xf80f40ce03be00e00d00d00b00600300100 0xf80f40ce03be7eebfddfdefbf76fb3fd17e) :=
  ⟨checkedBranch _ _ bitsblock_25773 (by decide +kernel)⟩

def bitsblock_26974 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_26974 : PLift (Branch 0xf80f40ce03ae00e00d00d00b00600300000 0xf80f40ce03ae7febfddfdefbf76fb3fd0fe) :=
  ⟨checkedBranch _ _ bitsblock_26974 (by decide +kernel)⟩

def bitsblock_26975 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_26975 : PLift (Branch 0xf80f40ce038e00e00d00d00b00600200000 0xf80f40ce039e7febfddfdefbf76fb2fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_26975 (by decide +kernel)⟩

def bitsblock_26976 (_j : ℕ) : ℕ := 0x892000892000892002694000208000414000620

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_26976 : PLift (Branch 0xf80f40ce030e00e00d00d00a00600200000 0xf80f40ce037e7febfddfdefaf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_26976 (by decide +kernel)⟩

def bitsblock_26983 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x24c005a9100024d00079000025500305606ac95000490000490000490060e9500069006029505729500029000021900029000021b00061d00084806029505599600029000021900029000021b00061d0a8898000248000a4900144a060e95005a9100024a00044b001a30001c31001e32000490000490060e950006900693950573950003900002250003900002260006290008480693950573950003900002250003900002260006290a8898000248000a4900144a0c309800022a001830001a31000490060e950006900001900001900001900c309800020e00040f0006110008480693950573950003900002250003900002260006290a8898000248000a4900144a06939500039000022900042a001a30060e950006900693950573950003900002250003900002260006290008480000900000900000900c30980002020004030006050a8898000248000a4900144a06939500039000022900042a000490000230001c31003832005433007435005a9100024c005a9100024d000790000255000790000256007e57069f95060e9500019000019000019000019006ad9506939509289800039000022400039000022600039000022800083f000a40000c0c000e0e00100f00121000019000019000019006ad9506939506029500059000023e00043f00063500080c000a0e000c0f00019000019006029505739500029000021b00029000021c00061d00080c000a0e00019006939505729500039000022600039000022800062900080c000090000090000090000090069395030698000229000402000603000804000a0500019000020c000e0e00180f002410003211000690000248000690000249004a4a004c4b069f95005a9100024b00044c005a9100024d000790000255000790000256000790000257005a5806ac9506939506029500059000023e00043f000635069f95060e9500069000024a00044b00064c069f95005a9100024b005a9100024c00064d000790000255000790000256000790000257000790000258001c5901565a016807052a08052c14052e2005302c else (if j < 2 then 0x6139506a29506939500039000022900042a000790000255000856000a57000c5806939506029500059000023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690069f95060e95055996000790000255000456000657069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900184906029505729500029000021900029000021b00029000021c00081d06029500029000021d00041f00069000024900104a06939505739500039000022500039000022600039000022800082906939500039000022900042b00069000024900069000024a00124b000190000190000190000190005a9106ad9500049000023500045806939500059000023f000590000240000643000c0e000e0f001010001211005a91069f95000790000257000458069f95000790000257000790000258000659000c1300069000024900069000024a00069000024b00264c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00724f000090000201009202013a0301e20402960503360606af9506a39506139500079000025600045700065806a39506139500079000025600045706a395000790000257000458000a5900079006ac95000490000490000490069f95005a9100024b000430000631000832000490000490069f95005a9100024b000430000631000490069f95005a9100024b000430000090000090000090000090069f95005a9100024b000401000602000803000a05069f95005a9100024b000406000490000230001231001832002033002a35005a9100024c005a9100024d00305506ac95000490000490000490069f95005a9100024b0c309800021e000630000831000a32000490000490069f95005a9100024b000430000631000490069f95005a9100024b06029500029000021d00041e000830069f95005a9100024b06029500029000021d00041e000490000230000a31001432001c33002835005a91 else 0x857060e9506029505729500029000021900029000021b00029000021c00081d0a4898000255000c56060e95000790000256000457001258060e9506ac9506939500059000023f0004400a4898000255000856060e95000790000256000457060e950a489800025600079000025700065800145900069000024900069000024a00344b005a91069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00184c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00864f00a40100a60200009006af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c5806939506029500059000023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690069f95060e95055996000790000255000456000657069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a59001849069f9500079006ac9506939506029500059000023e00043f00063500085506ac950c3098000235000790000255000656001057069f95069395057395000390000225000390000226000390000228000829064498000255000790000256000e57001058069f9506ac9506939500059000023f000440064498000255000790000256000a57069f9506449800025700045800105900069000024900344a06939505739500039000022500039000022600039000022800082906939500039000022900042b00069000024900069000024a00124b005a91069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00184c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00884f00a60106af9506a395)) else (if j < 4 then 0x6af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c5806939506029500059000023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690000490000490000490000490069f9506939500039000022900045706939500059000023f000443000a31000c32000e33001035069f95060e95000790000256000457069f95000790000257000459000a37001c4900049000049000049000049006029500029000021d00029000021f000631000832000a33000c35069f9506ad9506939506029500059000023e00043f000635064498000255000790000256000c57069f9506449800025700045900123700069000024900224a00049000049000049000049006939500039000022900039000022b000631000832000a33000c35060e9506ad9506939506029500059000023e00043f0006350a4898000255000a56060e95000790000256000457060e950a489800025600079000025700065900163700069000024900069000024a00284b005a91069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00184c005a9106939500059000023f00059000024000064300069000024900069000024a00069000024b00069000024c00104d00904f00ae0100b00200b20300009000009006af9506a39506139506129506029500029000021d00041e000790000255000856000a57000c5806939506029500059000023e00043f06939500059000023f00044006939500059000023f000590000240000642001059000690069f95060e95055996000790000255000456000657069f95060e95000790000256000457000658069f95060e95000790000256000457069f95000790000257000458000a5900184906029505729500029000021900029000021b00029000021c00081d06029500029000021d00041f00069000024900104a005a91060e9506ac950c3098000235000790000255000656 else (if j < 5 then 0x6939500039000022900042a000e5506939505739500039000022500039000022600039000022800082906939500039000022900042a000790000255001056002057000790069f95060e9505659600069000024900044a00064b069f95005a9100024b00044c005a9100024d000e5506029505729500029000021900029000021b00029000021c00081d06029500029000021d00041e00079000025500105606939505739500039000022500039000022600039000022800082906939500039000022900042a00079000025500079000025600125700325800645a06939506029500059000023e00043f06939500059000023f00044006939500059000023f000590000240000642001043008201008402008603008804008a0500009000009000009000009006af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c5806a39506139506a29506939500039000022900042a000790000255000856000a5706a39506139500079000025600045700065800125900069006ad95069395060295069f9509289800039000022600039000022800062b00059000023d000a3e000c3f000e40069f95060e95000790000256000457069f95000790000257000458000a59001a4906029504989600029000021900029000021b00029000021c00081d06029500029000021d00041f00069000024900104a06939504a49600039000022500039000022600039000022800082906939500039000022900042b00069000024900069000024a00124b06ad95069395060295005a91000190069f95052498000257000413000490000231092898000232052498000233000c3700059000023d00103e00123f001440069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00264c005a91069f95060e95000790000256000457069f95000790000257000458000a5900069000024900069000024a00069000024b00069000024c00144d00784f009801009a02009c03009e04000090000090000090 else 0x89200089200089200089200009000009000009000009000009006af9506a39506139506a29506939500039000022900042a000790000255000856000a57000c5800079000079006029505729500029000021900029000021b00029000021c00081d06029500029000021d00041e000e55001056000790069395057395000390000225000390000226000390000228000829)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_26983 : PLift (Branch 0xf80f40ce020e00e00d00c00a00600200000 0xf80f40ce02fe7febfddfcefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_26983 (by decide +kernel)⟩

def bitsblock_28312 (_j : ℕ) : ℕ := 0x892004091000238

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_28312 : PLift (Branch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce01fe7febfcdfdefbf77fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_28312 (by decide +kernel)⟩

def bitsblock_28315 (_j : ℕ) : ℕ := 0x992000c91000209

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_28315 : PLift (Branch 0xf80f40cc000e00e00c00c00a00600000000 0xf80f40cd0fff7ffbfddfdefbf77fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_28315 (by decide +kernel)⟩

def bitsblock_28321 (j : ℕ) : ℕ := (if j < 1 then 0xe2c000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c001c38004044000892000892000892069695000790000c91000254069f95005a9100024b00409100024c005a9100024d000790000254000a55069f95005a9100024b00409100024c005a9100024d000c91000254000790000255000c5606029506ac950c309800059000059005de96000490000490000390000390053596000090003f9a00020c049896000218000290000219000824000a25000c26000e3000103100123206639600023300163c00183d001a3e000590000590066f96000490000490000290000190000090000090003f9a00020c000418000619053496000224000390000225000c1b000e3000103105d29600023200143300163c00183d000590000c9100023c000090000090000090000090066f96053496000390000225030398000226000633000801000a02000c03000e0400059000023c00123d00163e00303f004c40000c910002480a889800024900524a06029500069000024a00044b00409100024c005a9100024d000c91000254000790000255000790000256006257004091000258069f9506029500069000024a00044b069f9500069000024b00044c069f9500069000024b00069000024c00064d000c91000254000790000255000790000256000790000257000790000258001a5900985a009a08009c14009e20000892000892001894000208000414000892000c91000208000c94000892000208000414000820000e2c004091000238000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c00163800324400e250 else 0x892000892000892000892061295069395060295000790000256000457004091000258069395000790000257000790000258000659000e5a00100800121400142000162c004091000238000892000892000892061295069595057795000c91000254000790000255000790000256000790000257000790000258000c59000e5a001008001214001420000892000892001894000208000414000892000c91000208000c94000892000208000414000820)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_28321 : PLift (Branch 0xf80f40cb080f00e00c00c00a00400200200 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_28321 (by decide +kernel)⟩

def bitsblock_29139 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_29139 : PLift (Branch 0xf80f40cb040e00f00c00c00a00400200200 0xf80f40cb07fe7ffbfddfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_29139 (by decide +kernel)⟩

def bitsblock_29143 (_j : ℕ) : ℕ := 0x892000892001894000208000414000892000c91000208000c94000892000208000414000820

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_29143 : PLift (Branch 0xf80f40cb038e00e00d00d00b00400200200 0xf80f40cb03fe7febfddfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_29143 (by decide +kernel)⟩

def bitsblock_29161 (j : ℕ) : ℕ := (if j < 1 then 0x23c00059000023d00059000023f001a40001c1d00069000024800444905ea9600024a004a4b00069005589600024805599600069000024800044900019000019000019005709506949505ea9600049000023200049000023300063500080c000a0e000c0f000e1006949500009006029500049000023206639600023300060400059000023c00059000023e00059000023f000e4000101105589600024800069000024900244a00029000029000029000029006949500019000009005149800023c05149800023f000611000490000230000490000231000490000233000e3500101800121900141b00161c069495000190000090052498000230000490000232052498000233000810000c9100023c00059000023d00059000023f00104000121d000c9100024800069000024900069000024a00304b005c4c00069005589600024805599600069000024800044906949505ea9600059000023e00059000023f000640055896000248000690000249000c4a069495000290000290000190000090000190000090000490000230066396000233000610000818000a19000c1b000e1c000c9100023c00059000023d00059000023e00059000023f001840000c9100024800069000024900069000024a00204b005a9100024c00364d000c91000254000790000255000790000256014257069f95000690000c9100024800029000029000029000029006949500009000409105149800023f000405000490000230000490000231000490000233000c35000e1800101900121b00141c06949500009004b09605249800023100049000023205249800023300080400059000023c00059000023d00059000023f00104000121d000690000248002a4905ea9600024a00304b00409100024c069f9506949500029000019000049000023106639600023300061c000c9100023c00059000023d00059000023e00059000023f001040000c9100024800069000024900069000024a00184b069f9500069000024b00044c001e4d000c91000254000790000255000790000256000790000257005a58 else (if j < 2 then 0xc9100023c000090066f96000490000233000404000c9100023c00083f000c4004999600029000021800029000021b00029000021c00081d00160c00180e001a0f001c1006949500009000009000009000009000039005349606029500029000021c000425000626066396000233000a01000c02000e0300100400059000023c00059000023e00059000023f001840001a11000c91000248000690000249003c4a006a4b069f9500019000019000019005709506949504b196000490000230000490000232000490000233000835000a0c000c0e000e0f00101006949505f69600059000023e00059000023f000640000811000c9100024800069000024900069000024a00204b00224c069f95005a9100024b005a9100024c00064d000c91000254000790000255009856000690055996000290000290000290000290069495000590000c9100023c00039005359604bd9600019000021000042400062506639600023300059000023c000c3d000490000c91000230000090053496000390000225000403000490000230000831000190000390000225000c91000230000490000231000833000c9100023c00059000023d00183f002840002a18002c19002e1b00301c06949500039000039005359600049004b19600029004999605709500009000020c000418000619000830000a31000490000c91000230000090049896000290000219000402000490000230000831000c32001824001a25001c26066396000228000c9100023c00059000023d00059000023f00264000281d005a48005c4905ea9600024a000690000c9100024800029000029000029000029006949500059004bc9605359a00023004bc96000490000230000431066396000233000a3c00009004bd9600049000023106639600023300060400059000023c000a3d001640055996000390000225000390000228000629001e1800201900221b00241c06949500009000009000009000009004b09600029005349600039000022500041b00063105359a000232066396000233000c01000e02001003001204000590 else 0x790000c91000254069f9505659600029000029000029000029006949500059000039000039004bc9605709500009000020c000430000190000210000824000a25066396000233000e3c000090066f9600049000023300040400059000023c00083f00184005709500019000020c00019000020f00019000021000081100221800241900261b00281c06949500009000009000009000009000039005349602cb9a000225000426066396000233000801000a02000c03000e0400059000023c00059000023d00059000023f00164000181d00069000024800444905ea9600024a00484b069f9505659600069000024900069000024a00064b00084c069f95005a9100024b005a9100024c00064d000790000254005a55069f95000690000c9100024800009000009000009000009006949505f69600039005349604b09604989600019000021900043100029000021c000825000a2606639600023300059000023d00103e05f69600059000023e00043f001640001801001a02001c03001e0406949505f69600059000023e00059000023f000640000805000690000248002a49000190000190000190057095069495000590))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_29161 : PLift (Branch 0xf80f40cb037e60e80d80d00a00500300300 0xf80f40cb037e7febfddfdefaf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_29161 (by decide +kernel)⟩

def bitsblock_30591 (j : ℕ) : ℕ := (if j < 1 then 0x201800221900241b00029000029006949500059000039000039000049005709500009000020c000430000190000210000824000a25066396000233000e3c000090066f9600049000023300040400059000023c00083f00184005709500019000020c00019000020f00019000021000081100221800241900029006949500059000049000019000009003039800020c00039000022400060f000830004091000231066396000233000e3c00009004bd9600049000023106639600023300060400059000023c000a3d001a40066f96000390000228000429002018000090000090000090000090053496000190000225000390000228000390000229000801000a03000c04000e0500029000021800121900341b005a1c00801d00069000024800924905ea9600024a01324b00409100024c005a9100024d00079000025401e65505f6960006900558960002480559960a889800024800044900084a05f696000190000190000190057095069495000590000590000c9100023c00043e066f9600039000022800043f000a40000c0c000e0e00100f00121000019000019005709506949504bd9606029500409100023206639600023300063c00049003039800023300029000021c00059000023c00083e04bd9600059000023c03039800023e00063f00163500180c001a0e001c0f00019005709506949500059000039000039005349600022400042606639600023300083c000090066f9600049000023300040400059000023c00083f00124000009006049500059000024000040500029000021800029000021b00029000021c000c1d00200c00220e05709506949500059006029500409100023206639600023300063c000090000090000090049896000218000390000226000603000490000232030398000233000c0400059000023c00103e001840066f96000390000228000429001e0c05709500019000020c00040e00240f004810006611000c91000248000690000249007e4a00804b00409100024c005a9100024d000c91000254000790000255009256027c57004091000258 else (if j < 2 then 0x23000049000023100063300059000023c00059000023d000c3f002640002818069495000590000390000390049996000190000210000424000625066396000233000a3c000090066f9600049000023300040400059000023c00083f00144005709500019000020c00019000020f000190000210000811000290000218002019004a1b00641c00901d00a84800aa4905ea9600024a000690000290000290000290000290069495004091066f9600039000022800043f000640000818000a19000c1b000e1c00029000029000029006049500059000049004b196055896000090000203000430000631066396000233000a3c00049000049005659600019000020f00043000063106639600023300059000023c000c3d066f9600039000022800059000023c00059000023d00083f00203500221800241900261b000290000290069495000590056596055896000490004091000231000090000204000624000825066396000233000c3c05659605589600049005709500009000020c000430000190000210000824000a2506639600023300059000023c00103d066f9600019000039000022500049000023000049000023100083300059000023c00059000023d000e3f002c40002e1800301900029006949500059000019000409100021000043c04bd9604989600049000023000043106639600023300059000023c000a3d001040066f9600039000022800042900161806949500059004999600409100023106639600023300063c00009004b09600049000023106639600023300060400059000023c000a3d001240066f96000390000228000429000290000218001a1900321b00641c008c1d009c48000290000290000290000290069495004091066f9600039000022800043f000640000818000a19000c1b000e1c00029000029000029006049500059000049004b19600039005349600022400019000020f000630000831066396000233000c3c00049006639600023300019000021000059000023c00083d066f9600039000022800059000023c00059000023d00083f001e35 else 0x790000790069f95005a9100024b00409100024c005a9100024d000854000a55000790000c91000254069f95005a9100024b00409100024c005a9100024d000790000254000a55000e56000790000c91000254000690000690000290000290000290000290069495004091000590066f9600409100023300043c04bd9600019000021000059000023c00063d000c3f000e4000101800121900141b00161c00029000029000029006049500059000049004b196000390000190000225000430000631066396000233000a3c00049006639600023300019000021000059000023c00083d066f9600009004b096052498000231000404053496000224000390000225000a3300059000023c00059000023d00103f002435002618002819002a1b000290000290000390066396000228066f96066f96000090053496000390000225000403000490000230000490000231000a3300059000023c00059000023d00104000122900161800181900029006949500059000039000039000049004b196000231000090000204000624000825066396000233000c3c00039000039004bd9600019000021000042400062506639600023300059000023c000c3d066f96049896000490))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_30591 : PLift (Branch 0xf80f40cb037e40e80d00d00a00500300300 0xf80f40cb037e5febfd5fdefaf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_30591 (by decide +kernel)⟩

def bitsblock_31254 (_j : ℕ) : ℕ := 0x61295

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_31254 : PLift (Branch 0xf80f40cb037e00e00d00d00a00500300300 0xf80f40cb037e3fe3fddfdefaf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_31254 (by decide +kernel)⟩

def bitsblock_31255 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_31255 : PLift (Branch 0xf80f40cb036e00e00d00d00a00500300200 0xf80f40cb036e7febfddfdefaf75fb3fd2fe) :=
  ⟨checkedBranch _ _ bitsblock_31255 (by decide +kernel)⟩

def bitsblock_31256 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_31256 : PLift (Branch 0xf80f40cb034e00e00d00d00a00500200200 0xf80f40cb035e7febfddfdefaf75fb2fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_31256 (by decide +kernel)⟩

def bitsblock_31257 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_31257 : PLift (Branch 0xf80f40cb030e00e00d00d00a00400200200 0xf80f40cb033e7febfddfdefaf74fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_31257 (by decide +kernel)⟩

def bitsblock_31258 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x5a9100024c00064d00079000025400185506ac9506939506029500059000023e00043f000635069f95000190000190000190000190069395092898000390000224000390000226000390000228000829000a0c000c0e000e0f00101006939506029500059000023e00043f06939500059000023f000440000a11000c9100024800069000024900069000024a00224b00244c069f95005a9100024b005a9100024c00064d000c9100025400079000025500365606ac9506939506029500059000023e00043f000635000690055896000248055996000690000248000449000190000190000190000190069395000090000c91000205000390000224000390000226000390000228000a29000c0c000e0e00100f00121006939506029500059000023e00043f06939500059000023f000440000a1105589600024800069000024900224a069395057395000390000224000390000225000390000226000390000228000a29000c9100024800069000024900069000024a00124b003c4c00069005589600024805599600069000024800044906ac9506939500059000023f000440055896000248000690000249000a4a06ac9506939500059000023f000440000c9100024800069000024900069000024a000c4b005a9100024c00204d000c91000254000790000255000790000256006a57069f95000690000c9100024806029506939500009000009005249800020300040400059000023c00059000023d000a3f06939500059000023f00044000101d00069000024800144905ea9600024a001a4b069f9506029506939500019000019005249800020f000410000c9100023c00059000023d000a3f06939500059000023f00044000101d000c9100024800069000024900069000024a00184b001a4c069f9506939506029500059000023e00043f06939500059000023f000440000c9100024800069000024900069000024a00104b069f9500069000024b00044c00164d000c91000254000790000255000790000256000790000257005458011059042e5a04300804321404342004362c else 0x603000804000a0500019000020c000e0e001e0f003010003e11000c9100024800069000024900564a00a24b069f95005a9100024b00044c005a9100024d000c9100025400079000025500ae5600069005599606029500029000029000029006ad95069395000490000490057395000c91000224052498000225000630000831052498000228000c9100023c00059000023d00103f00123500141800161900181b00029000029005d296069395092898000190000390000225000c91000230052498000231000833000c9100023c00059000023d000e3f001040001218001419000290069395057395000390000224000390000225000390000228000829000a18069395057395000390000224000390000225000390000228000829000290000218000c1900181b002e1c00481d004a48004c4905ea9600024a000690000c91000248069395055996000390000225000390000226000390000228000829000690000248000c4905ea9600024a00124b00069005589600024805599600069000024800044900019000019000019000019006ad9505ea9600049000023200049000023300064000080c000a0e000c0f000e1000019000019000019006939500009006ad95000590000240000405000390000224000390000226000390000228000c29000e0c00100e00120f00019000019006ad9505ea9600049000023200049000023300063500080c000a0e00019006ad9505ea9600049000023200049000023300063500080c00009000009000009000009006ad95000490000235000402000603000804000a0500019000020c000e0e00180f002410003811055896000248000690000249004c4a069395057395000390000224000390000225000390000226000390000228000a29000c9100024800069000024900069000024a00124b00664c005a9100024d000c9100025400079000025500079000025600d05701de58000790000c9100025406ac9506939506029500059000023e00043f000635069f9505659600069000024900069000024a00064b00084c069f95005a9100024b) else (if j < 3 then 0x2032003033005035005a9100024c005a9100024d000c91000254000790000255005a5600d857000790000c91000254069f9505659606029500029000029000029006ad9506939500049000009000009005249800022400019000022500063000083105249800022800059000023c00059000023d00103f00123500141800161900181b00029000029005d29606939500009009289800020400059000023c00063f00084005719500019000020c00019000020f000190000210000811001218001419000290069395057395000390000224000390000225000390000228000829000a18000090000090000090000090069395030398000229000401000603000804000a05000290000218000e19001a1b00301c004a1d000690000248004e4905ea9600024a00524b069f95005a9100024b00044c005a9100024d000790000254005c55069f95000690000c9100024800009000009000009000009006ad9506939505599600039000022500039000022600039000022800083f000a40000c01000e0200100300120400009000009000009006ad9506939506029500059000023e00043f000635000801000a02000c0300009000009006ad9506939506029500059000023e00043f000640000801000a02000090069395055996000390000225000390000226000390000228000829000a01069395057195000390000225000390000226000390000228000829000090000201000c0200180300240400320500069000024800484900019000019000019000019006ad9506939509289800039000022403039800022600039000022800083f000a40000c0c000e0e00100f00121000019000019000019006ad9506939506029500059000023e00043f00063500080c000a0e000c0f00019000019006029500009006ad9500059000024000040500029000021800029000021b00029000021c000c1d000e0c00100e00019006939500009006ad95000590000240000405000390000224000390000226000390000228000c29000e0c000090000090000090000090069395000390000229000402 else (if j < 4 then 0xc9100025406ac95000490000490000490069f95005a9100024b000430000631000832000490000490069f95005a9100024b000430000631000490069f95005a9100024b000430000090000090000090000090069f95005a9100024b000401000602000803000a05069f95005a9100024b000406000490000230001231001832002033002a35005a9100024c005a9100024d000790000254003255003656000790000c9100025406ac9500049000049000049000069000069006029506939509289805739500039000022400039000022500062600059000023c00059000023d000c3f000e1d00104800124905ea9600024a000690069395056596000390000225000390000226000629000848069395057395000390000224000390000225000390000226000829000690000248000c4905ea9600024a00184b002e300030310032320004900004900006900006900002900002900c309800021b00041d00064800084905ea9600024a0c309800022a000e30001031000490000690000690069395057395000390000224000390000225000390000226000829000a48000c4905ea9600024a06939500039000022900042a001430000690000690069395057395000390000224000390000225000390000226000829000a48000c4905ea9600024a06939500039000022900042a000490000230001631002c32003e33007235005a9100024c005a9100024d000790000254007a5506ac9500049000049000049005f6960006900558960002480559960a889800024800044900084a05f696069395057395000390000224000390000225000390000226000829000c91000248000690000249000e4a00104b001a30001c31001e3200049000049005f6960006900558960002480559960a889800024800044900084a0c309800022a000c30000e3100049005f6960006900558960002480559960a889800024800044900084a06939500039000022900042a000e3005f6960006900558960002480559960a889800024800044900084a06939500039000022900042a000490000230001031 else 0x89200089200089200089206129500079000079006ac95000490000490000490069f95005a9100024b000430000631000832000490000490000290000290000290000290069f950c309800024b00041800061900081b000a1d05ea9600021e000e30001031000490069f95005a9100024b000430069f95005a9100024b000490000230000631000c32001e33002835005a9100024c005a9100024d002e54003055000790)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_31258 : PLift (Branch 0xf80f40cb020e00e00d00c00a00400200200 0xf80f40cb02fe7febfddfcefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_31258 (by decide +kernel)⟩

def bitsblock_32337 (_j : ℕ) : ℕ := 0x892004091000238

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32337 : PLift (Branch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb01fe7febfcdfdefbf75fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_32337 (by decide +kernel)⟩

def bitsblock_32340 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32340 : PLift (Branch 0xf80f40ca000e00e00c00c00a00400200000 0xf80f40ca0fff7ffbfddfdefbf75fb3fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_32340 (by decide +kernel)⟩

def bitsblock_32341 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32341 : PLift (Branch 0xf80f40c8000e00e00c00c00a00400000000 0xf80f40c90fff7ffbfddfdefbf75fb1fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_32341 (by decide +kernel)⟩

def bitsblock_32342 (_j : ℕ) : ℕ := 0x99200099200099200089200409100023800089200089200089200089200269400020800041400062000082c000892000892000892002494000208000414000620000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000e2c001638002044005a9100025000089200089200089200089200269400020800041400062000082c004091000238000892000892000892002494000208000414000620000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000e2c000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c001c38003244000892000892000892002494000208000414000620000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000e2c004091000238000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c001638003244004a5000885c00ae0900b01500b221

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32342 : PLift (Branch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40c70fff7ffbfddfdef9f77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_32342 (by decide +kernel)⟩

def bitsblock_32521 (j : ℕ) : ℕ := (if j < 1 then 0x64d003036000c91000254000790000255005c56005e57069f95060e95000790000256000457000658006659069f95060e9506ad9500059000059000059006029505de9600029000021c00041e00063c00083d000a3e000590000590069395066f9600039000022800042a00063c00083d000590069395066f9600039000022800042a00063c069395066f9600039000022800042a00059000023c00083d00103e001a3f00264006939506029500069000024a00044b06939500069000024b00044c000a4d000c91000254000790000255003656003857004091000258069f95060e95000790000256000457069f95000790000257000458000a5900465a00b00800b21400b42000b62c004091000238000892000892000892000c94000208000414000620000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000e2c000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c001c3800324400ec5000089200089200089200089206af95004091000258004d91000259069395060295000790000256000457004091000258069395000790000257000790000258000659000e5a001408001614001820001a2c004091000238004d91000244000892000892000892000c94000208000414000620000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000e2c004091000238000892000892000c94000208000414000892000c91000208000c94000892000208000414000820000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000e2c000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c001638003244004a50006a5c015c09015e1501602101622d004091000239004d91000245 else 0x992000992000992000992000892004091000238004d9100024400089200089200089200089206af95004091000258069f95060e9506ac9500049000049000049006029505d29600029000021d00041e000630000831000a3200049000049006939506639600039000022900042a00063000083100049006939506639600039000022900042a00063006939506639600039000022900042a000490000230000831001032001a330026350693950602950005900a889800023e000590000590000490000490054498000190000290000219000c91000224054498000225000826000a30000c3109489800023206849800022800123c00143d0a889800023e001840094898000390000226000390000228000629000c9100024800069000024900264a00284b06939506029500069000024a00044b)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32521 : PLift (Branch 0xf80f4080000e00c00c00c00800400000000 0xf80f40bf0fff7fdbffdffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_32521 (by decide +kernel)⟩

def bitsblock_32880 (_j : ℕ) : ℕ := 0x992004091000239004d91000245005a91000251

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32880 : PLift (Branch 0xf80f4000000c00c00c00c00800400000000 0xf80f407f0ffd7ffbffdffefbf77fb3fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_32880 (by decide +kernel)⟩

def bitsblock_32887 (_j : ℕ) : ℕ := 0xa92000c9100020a001991000216

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32887 : PLift (Branch 0xf80f0000000c00c00c00c00800000000000 0xf80f30ff0fff7ffbffdffefbf73fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_32887 (by decide +kernel)⟩

def bitsblock_32893 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32893 : PLift (Branch 0xf80e8000000c00c00c00800c00000000000 0xf80ef0ff0fff7ffbffdfbefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_32893 (by decide +kernel)⟩

def bitsblock_32897 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32897 : PLift (Branch 0xf80e7000000c00c00c00800800400400400 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_32897 (by decide +kernel)⟩

def bitsblock_32901 (j : ℕ) : ℕ := (if j < 1 then 0x89200089200089200089200199400020800041400062000082c000892000892000892001994000208000414000620000892000892001994000208000414000892001994000208001994000892000208000414000820000e2c001638004d91000244000892000892000892002494000208000414000620000892000892001994000208000414000892001994000208002494000892000208000414000820000e2c000892000892001994000208000414000892001994000208002494000892000208000414000820000892001894000208001894000892000208000414001894000892000208000892000214000620000e2c001c38000892000892002494000208000414000892002494000208002494000892000208000414000820000892001894000208001894000892000208000414001894000892000208000892000214000620000e2c000892001894000208001894000892000208000414001894000892000208000892000214000620000c9400089200020800089200021400089200022000082c00163800324400645000865c000992000209000992000215009a2100089200089200089200089200089200199400020800041400062000082c000a38004d91000244005a9100025000089200339100022c000892000892000892001994000208000414000620000892001991000214000892001994000208001994000892000208000414000820000c2c001438004d9100024400089200089200089200199400020800041400062000339100022c000892001991000214000892001994000208002494000892000208000414000820000892001894000208001991000214001894000892000208000892000214000620000c2c00183800089200199100021400089200199400020800249400089200020800041400082000339100022c00089200189400020800199100021400189400089200020800089200021400062000189400089200020800199100021400089200022000082c001438002244004450005e5c00099200020900199100021500099200022100742d019a39 else (if j < 2 then 0x5a9100025000089200339100022c000892000892000892002594000208000414000620000892001991000214000892002594000208002594000892000208000414000820000c2c001438004d9100024400089200089200089200249400020800041400062000339100022c000892001991000214000892002594000208002494000892000208000414000820000892002594000208001991000214000c94000892000208000892000214000620000c2c00183800089200199100021400089200249400020800249400089200020800041400082000339100022c000892002594000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002244004450005e5c00099200020900701500ea2100339100022d00099200089200089200089200089200089200199400020800041400062000082c000a38004d91000244005a9100025000089200089200089200089200199400020800041400062000082c000892000892000892002494000208000414000620000892001991000214000892001894000208000c94000892000208000414000820000c2c001438004d91000244000892000892000892002494000208000414000620000892001991000214000892001894000208000c94000892000208000414000820000c2c000892001991000214000892001894000208000c94000892000208000414000820000892001894000208001991000214000c94000892000208000892000214000620000c2c001838000892001991000214000892001894000208000c94000892000208000414000820000892001894000208001991000214000c94000892000208000892000214000620000c2c000892001894000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002c4400585000785c00880900199100021500089200089200089200089200089200199400020800041400062000082c000a38004d91000244005a91000250 else 0x99200199100021500099200089200089200089200089200089200259400020800041400062000082c000a38004d91000244005a9100025000089200339100022c000892000892000892002494000208000414000620000892000892002594000208000414000892001894000208000c94000892000208000414000820000e2c001638004d9100024400089200089200089200249400020800041400062000339100022c000892000892002494000208000414000892001894000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c001c38000892000892002494000208000414000892001894000208000c9400089200020800041400082000339100022c000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c001638002644004c5000685c00780900089200089200089200089200089200259400020800041400062000082c000a38004d91000244))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_32901 : PLift (Branch 0xf80e60e0000e00e00e00800800400400000 0xf80e60ff0fff7ffbffdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_32901 (by decide +kernel)⟩

def bitsblock_33551 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x89200089200249400020800041400062000339100022c000892001991000214000892001894000208000c94000892000208000414000820000892001894000208001991000214000c94000892000208000892000214000620000c2c001838000892001991000214000892001894000208000c9400089200020800041400082000339100022c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002244004450007e5c00a40900199100021500089200089200089200089200089200199400020800041400062000082c000a3800089200339100022c000892000892000892001994000208000414000620000892000892001994000208000414000892001994000208001994000892000208000414000820000e2c001638001a44005a9100025000089200339100022c000892000892000892001994000208000414000620000892000892001994000208000414000892001894000208001894000892000208000414000820000e2c00163800089200089200089200199400020800041400062000339100022c000892000892001994000208000414000892001994000208002494000892000208000414000820000892001894000208001894000892000208000414001894000892000208000892000214000620000e2c001c3800264400089200089200089200199400020800041400062000339100022c000892000892001994000208000414000892001894000208001894000892000208000414000820000892001894000208001894000892000208000414001894000892000208000892000214000620000e2c001c3800089200089200199400020800041400089200199400020800249400089200020800041400082000339100022c000892001894000208000c94000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c001638002644004c50008c5c00099200020900099200021500b82101602d else (if j < 2 then 0x41400062000082c000892000892000892002494000208000414000620000892001991000214000892001994000208002494000892000208000414000820000c2c001438000892000892000892002494000208000414000620000892001991000214000892002594000208002494000892000208000414000820000c2c000892001991000214000892002594000208002494000892000208000414000820000892002594000208001991000214000c94000892000208000892000214000620000c2c001838002c44000892000892000892002494000208000414000620000892001991000214000892002594000208002494000892000208000414000820000c2c000892001991000214000892002494000208001894000892000208000414000820000892001994000208001991000214000c94000892000208000892000214000620000c2c001838000892001991000214000892002494000208000c94000892000208000414000820000892002594000208001991000214000c94000892000208000892000214000620000c2c000892002594000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002c4400585000a25c00099200020900d015043c2100099200089200089200089200089200089200199400020800041400062000082c000a3800089200339100022c000892000892000892001994000208000414000620000892001991000214000892001894000208000c94000892000208000414000820000c2c001438001844005a9100025000089200339100022c000892000892000892001994000208000414000620000892001991000214000892001894000208000c94000892000208000414000820000c2c00143800089200089200089200249400020800041400062000339100022c000892001991000214000892001894000208000c94000892000208000414000820000892001894000208001991000214000c94000892000208000892000214000620000c2c001838002244000892 else 0x1894000208000c94000892000208000414000820002e2c000892000892002494000208000414000892001894000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c001c3800524400089200089200089200249400020800041400062000089200089206af9506a39506979500079000025700045800065900079006ad95005a9100024d00045406ad95005a9100024d00079000025400065506ad95005a9100024d00079000025400079000025500085606ad95005a9100024d000790000254000790000255000790000256000a5706ad95005a9100024d000790000254000790000255000790000256000790000257000c5806a0950693950ca09800024b00044c06a09500069000024c00044d000790000254000790000255000790000256000790000257000790000258001459003e5a004608004814000892001894000208000c9400089200020800041400082000522c000892000892001894000208000414000892001894000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c001c38000892000892000c94000208000414000892000c94000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c00163800324400a850011a5c036a0900089200089200089200089200089200199400020800041400062000082c000a3800089200089200089200089200259400020800041400062000082c000892000892000892002594000208000414000620000892001991000214000892002594000208002594000892000208000414000820000c2c001438001e44005a91000250000892000892000892000892002594000208)) else (if j < 4 then 0x57095000490000230000490000231000490000232000835000a24000c25000e2600102806019506949500029000029005b99600021900041b057095000490000230000490000231000632000c2800059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c29002e48000390000390000390000390069595057095000490000230000490000231000490000232000835000a24000c25000e26001028060195000090000090000090000090069495052896000490000232000433000601000802000a03000c0400059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c2900069000024800304900604a067b9600024b060e95069495057095000490000230000490000231000490000232000833057095000490000230000490000231000490000232000490000233000a3500069000024800069000024900184a060e9500069000024a00044b001e4c060e9506959506019500059000023d00059000023e00063f06019500059000023d00059000023e00059000023f00084000069000024800069000024900144a060e9500069000024a00044b060e9500069000024a00069000024b00064c00204d00079000025400079000025500079000025600079000025700aa5801be5902045a022408022614000892001894000208000c9400089200020800041400082002302c023838024244005a9100025000089200089200089200089200259400020800041400062000082c000892000892000892002494000208000414000620000892000892001994000208000414000892001894000208000c94000892000208000414000820000e2c00163800089200089200089200249400020800041400062000089200089206af9506a395061395000790000256000790000257000658000859069795060795000790000255000790000256000657069795000790000257000458057095000790000254000790000255000790000256000790000257000790000258000c5900185a002208002414000892 else (if j < 5 then 0x57095000490000230000490000231000490000232000835000a24000c25000e26001028060195000090000090000090000090069495052896000490000232000433000601000802000a03000c0400059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c2900069000024800069000024900324a060e9500069000024a00044b00384c06a095005a9100024c00044d00079000025400405506a095000690000390000390000390000390069595057095000490000230000490000231000490000232000835000a24000c25000e2600102806019506949500029000029005b99600021900041b057095000490000230000490000231000632000c2800059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c29002e4805e996000249000390000390000390000390069595057095000490000230000490000231000490000232000835000a24000c25000e26001028060195000090000090000090000090069495052896000490000232000433000601000802000a03000c0400059000023c00103d06019500059000023d00043e06019500059000023d00059000023e000640001c2900069000024800069000024900324a060195069595000090000090000090000090067b96052298000233000401000602000803000a0400059000023c00059000023e00103f00009005229800020400059000023c00059000023e00059000023f000a40001c1100069000024805e99600024900069000024a00244b00884c06a095005a9100024c00044d00079000025400079000025500925606a095060e95060195068796000090000090000090000090069495052298000233000401000602000803000a0400059000023c00059000023e00103f06879600059000023f000440001611000690000248000690000249001c4a060e9500069000024a00044b00224c06a095005a9100024c00044d000790000254000790000255000790000256002e57060e95000690000390000390000390000390069595 else 0x99200199100021500099200089200089200089200089200089200199400020800041400062000082c000a3800089200089200089200089200269400020800041400062000082c00089200089200089200249400020800041400062000089200089206af9506a39506139506ae9506959506019500059000023d00059000023e00063f06019500059000023d00059000023e00059000023f000840001042000790000254000790000255001656061395000790000256000457001c58001e5900079000079006ad95005a9100024d00045400065500079006ad95005a9100024d00045406ad95005a9100024d000790000254000655000c5600079006ad95005a9100024d00045406ad95005a9100024d00079000025400065506ad95005a9100024d00079000025400079000025500085600145700079006ad95005a9100024d00045406ad95005a9100024d00079000025400065506ad95005a9100024d00079000025400079000025500085606ad95005a9100024d000790000254000790000255000790000256000a57001e5800079006a095060e950564960ca0980002480ca09800024900064a060e950ca09800024a00044b000c4c06a095005a9100024c00044d00125406a095060e95000390000390000390000390069595)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_33551 : PLift (Branch 0xf80e60d0000e00e00c00a00800400400000 0xf80e60df0fff7ffbfddfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_33551 (by decide +kernel)⟩

def bitsblock_34990 (_j : ℕ) : ℕ := 0x99200099200099200089200089200089200089200089200259400020800041400062000082c000a3800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c001438001844005a9100025000089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c00143800089200089200089200249400020800041400062000339100022c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c00183800224400089200089200089200249400020800041400062000339100022c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838000892001991000214000892000c94000208000c9400089200020800041400082000339100022c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002244004450007e5c00a40900a61500a82100339100022d

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_34990 : PLift (Branch 0xf80e60c0000e00e00c00800800400400000 0xf80e60cf0fff7ffbfddf9efbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_34990 (by decide +kernel)⟩

def bitsblock_35162 (_j : ℕ) : ℕ := 0x4d91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_35162 : PLift (Branch 0xf80e60a0000e00c00e00800800400400000 0xf80e60bf0fff7fdbffdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_35162 (by decide +kernel)⟩

def bitsblock_35165 (j : ℕ) : ℕ := (if j < 3 then (if j < 1 then 0x6059500059005dd9600023d05de9600059000023d00043e00019000019000019000019004b09600039000022800039000022b00060e00080f000a10000c1305dd9600023d00059000023e00123f00019000019000019000019004a49600049000023300049000023700060e00080f000a10000c1305dd9600023d00059000023e00059000023f00144000019006a39500339100025700079000025800061300059000023d00059000023e00059000023f00059000024000104300069000024900069000024a00069000024b00069000024c00464d00484f000090000201004e02009c0300c20400fa05010e0606af95004d9100025906a39500339100025706139500199100025500079000025600079000025700085806a39500339100025700079000025800065900125a001607017008001991000214000c94000892000208000892000214000620017a2c02d83802e24402fa5000089200339100022c000892000892000892001994000208000414000620000892001991000214000892001994000208001894000892000208000414000820000c2c001438004d9100024400089200089200089200259400020800041400062000339100022c00089200199100021400089206af9506979506079500079000025600079000025700065800085906a39505779500079000025600045706139500079000025500079000025600079000025700085806a39500079000025700079000025800065900145a001e08000c94000892000208000414002420000892001994000208001991000214000c94000892000208000892000214000620000c2c003438000892001991000214000892002694000208000c9400089200020800041400082000339100022c000892060795004d91000259057495061395001991000255000790000256000790000257000858057495000790000258000459000e5a001208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c002438003244007050008a5c000992000209039415052621 else (if j < 2 then 0x199100025504b09606059500069004bc9605e99600059000023d00059000023e00063f00084900019004bc9600059000023f00041100069000024900084a00124d04bc9600039000022900042a000490000231000490000232001c3305739500049000023300043504b096000490000233000490000235000636000790000255002a5606139500199100025500079000025600065700345800385a06059504bc9600059000023f000590000240000642000843004201004402004603004804004a0500009000009000009000009006af95004d9100025906059504c89600069000024b00069000024c00064d00084f000c01000e0200100300120400009000009000009006af95004d9100025906059504a49600339100079000199100025500019000019000019005739500039000022800040e00060f000810000790000255000c5600339100025700123705dd9600023d00059000023e00183f04a49600059000023f00044004a49600059000023f00059000024000064300069000024900069000024a00069000024b00069000024c002c4d002e4f00320100340200360300009000009006af95004d9100025906059504b09606a39500339100025705739500049000023300043705dd9600023d00059000023e00059000023f000e4004b09600059000024000044300069000024900069000024a00069000024b00069000024c001c4d001e4f00220100240200009006af95004d9100025906059500059005dd9600023d05de9600059000023d00043e00029000029000029000029004b09600039000022800039000022b00061900081b000a1c000c1f05dd9600023d00059000023e00123f00029000029000029000029004a49600049000023300049000023700061900081b000a1c000c1f05dd9600023d00059000023e00059000023f00144000029006a39500339100025700079000025800061f00059000023d00059000023e00059000023f00059000024000104300069000024900069000024a00069000024b00069000024c00464d00484f004c0106af95004d91000259 else 0x69495069f95000490000233000435069f95000490000233000490000235000636000790000255000e5606139500079000025500079000025600065700225800745a06959506059500059000023e00059000023f00064004bc9600059000023e00059000023f000590000240000842001043008601008802008a03008c04008e0500009000009000009000009006af95004d9100025906969506069500069000024a00069000024b00064c04c89600069000024a00069000024b00069000024c00084d00104f001401001602001803001a0400009000009000009006af95004d9100025906969504c89600069000024a00069000024b00064c06949504989600059000023e00059000023f00064006949500059000024000044300069000024900069000024a00069000024b00069000024c00144d001c4f00200100220200240300009000009006af95004d9100025906969506069500069000024a00069000024b00064c06949506029500059000023e00059000023f00064006949500059000024000044300069000024900069000024a00069000024b00069000024c00144d001c4f00200100220200009006af95004d9100025904c89606069500069000024a00069000024b00064c04b09606029500059000023e00059000023f00064004b09600059000024000044300069000024900069000024a00069000024b00069000024c00144d001c4f00200106af95004d9100025906969506069500069000024a00069000024b00064c06949506029500059000023e00059000023f00064006949500059000024000044300069000024900069000024a00069000024b00069000024c00144d001c4f000090000201002202004403006804008e0500aa0606af95004d9100025906a39506139500079000025500079000025600065706139500079000025500079000025600079000025700085806a39500079000025700079000025800065900165a001a07015408000c94000892000208000414015a2000089200009000009000009000009000009006af9506a395003391000257000790)) else (if j < 4 then 0x2644011a5000089200339100022c000892000892000892002494000208000414000620000892000892001894000208000414000892001894000208000c94000892000208000414000820000e2c001638004d9100024400089200089200089200249400020800041400062000339100022c000892000892000c94000208000414000892000c94000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c001c38000892000892000c94000208000414000892000c94000208000c9400089200020800041400082000339100022c000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000c9400089200020800089200021400089200022000082c001638002644004c5000685c01900900089200089200089200089200089200199400020800041400062000082c000a38004d9100024400089200339100022c000892000892000892002594000208000414000620000892001991000214000892001994000208001894000892000208000414000820000c2c00143800089200089200089200269400020800041400062000339100022c00089200199100021400089200009000009000009000009000009006af9506a39500079006ad9500069006949506029500059000023e00059000023f00064000084906949506a09504989600049000023200043305dd9600023d00059000023e05449800023f000c4000069000024900104a06949506029500059000023e00059000023f00064000069000024900069000024a000c4b04bc9606a09504b09600049000023200043309509800023d00083e066f9600023f06029500059000023e00059000023f00064000069000024900069000024a00069000024b00184c003e4d00405506029505729500029000021c00041d04989600029000021c00029000021d00061e000790000255000e56005057000790069495069f95000490000233000435069f95000490000233000490000235000636000c55 else (if j < 5 then 0x21c00083d000a3e00059006a09506849800023300043d06029500029000021900029000021b05429800021c00059000023d000a3e00103f06a09500049000023300043500200100220200240300260400059006a095095098057495000490000230000431095098000490000231000432000a28000c3d06a09509509805749500049000023000043105429800023200082800059000023d000c3e09509806a09505749500049000023000049000023200063300081000059000023d00059000023e000e3f06a09505749500049000023000049000023100049000023200083300059000023d00059000023e00059000023f00104000380500069000024800624906069500069000024900044b00684c006a4d06849805729500029000021800029000021900061b06849800029000021b00041c05729500029000021800029000021900029000021b00029000021c000a1d00161e000790000254000790000255008656008857060e95069495069f95057495000490000230000490000231000490000232000833069f95000490000233000435000e36000790000254000790000255001456060e95000790000256000457001a5800a45906a395060e9506ad9506949506069500069000024900069000024a00069000024b00084c000a4d000790000254000790000255001056001257060e9506ad9506949506069500069000024900069000024a00069000024b00084c000a4d000790000254000790000255001056060e9500079000025600045700165806a395060e95000790000256000457060e95000790000256000790000257000658000c5900365a00dc0800de1400e020000892000892001894000208000414000892001894000208000c94000892000208000414000820000e2c00f03800089200089200089200249400020800041400062000339100022c000892000892000c94000208000414000892000c94000208000c94000892000208000414000820000892000c94000208000c94000892000208000414000c94000892000208000892000214000620000e2c001c38 else 0x99200199100021500099200089200089200089200089200089200199400020800041400062000082c000a38004d9100024400089200339100022c00089200089200089206af9506a395060e9506ae9506949506069500009000009000009000009000059000059006029500029000021900029000021b000290)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_35165 : PLift (Branch 0xf80e6098000e00c00c00a00a00400400000 0xf80e609f0fff7fdbfddfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_35165 (by decide +kernel)⟩

def bitsblock_36486 (_j : ℕ) : ℕ := 0x99200099200099200089200089200089200089200089200259400020800041400062000082c000a38004d9100024400089200089200089200089200249400020800041400062000082c000892000892000892002494000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c001438000892000892000892000c94000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838002c44004a5000089200089200089200089200249400020800041400062000082c000892000892000892002494000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c001438004d91000244000892000892000892000c94000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002c4400585000785c00d00900d21500d421

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36486 : PLift (Branch 0xf80e6090000e00c00c00a00800400400000 0xf80e60970fff7fdbfddfbef9f77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36486 (by decide +kernel)⟩

def bitsblock_36699 (_j : ℕ) : ℕ := 0x99200339100022d

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36699 : PLift (Branch 0xf80e6080000e00c00c00800800400400000 0xf80e608f0fff7fdbfddf9efbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36699 (by decide +kernel)⟩

def bitsblock_36703 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36703 : PLift (Branch 0xf80e6040000c00e00c00800800400400000 0xf80e607f0ffd7ffbffdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36703 (by decide +kernel)⟩

def bitsblock_36705 (_j : ℕ) : ℕ := 0x4d91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36705 : PLift (Branch 0xf80e6020000c00c00e00800800400400000 0xf80e603f0ffd7fdbffdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36705 (by decide +kernel)⟩

def bitsblock_36712 (_j : ℕ) : ℕ := 0x89200339100022c000892000892000892000c94000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c001438004d91000244000892000892000892000c9400020800041400062000339100022c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838000892001991000214000892000c94000208000c9400089200020800041400082000339100022c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002244004450

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36712 : PLift (Branch 0xf80e601f080d00c00c00a00a00600600200 0xf80e601f0ffd7fdbfddfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36712 (by decide +kernel)⟩

def bitsblock_36806 (_j : ℕ) : ℕ := 0x5a91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36806 : PLift (Branch 0xf80e601f040c00d00c00a00a00600600200 0xf80e601f07fc7fdbfddfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36806 (by decide +kernel)⟩

def bitsblock_36808 (_j : ℕ) : ℕ := 0x4d91

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36808 : PLift (Branch 0xf80e601f020c00c00d00a00a00600600200 0xf80e601f03fc7fcbfddfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36808 (by decide +kernel)⟩

def bitsblock_36819 (_j : ℕ) : ℕ := 0x790

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36819 : PLift (Branch 0xf80e601f01fc7cc80c80b80b80780700300 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36819 (by decide +kernel)⟩

def bitsblock_36821 (_j : ℕ) : ℕ := 0x1991

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36821 : PLift (Branch 0xf80e601f01fc7ac80c80b80b80700780300 0xf80e601f01fc7bcbfcdfbefbf777b7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_36821 (by decide +kernel)⟩

def bitsblock_36823 (_j : ℕ) : ℕ := 0x790

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36823 : PLift (Branch 0xf80e601f01fc79c80c80b80b80700700380 0xf80e601f01fc79cbfcdfbefbf777b77d3fe) :=
  ⟨checkedBranch _ _ bitsblock_36823 (by decide +kernel)⟩

def bitsblock_36825 (_j : ℕ) : ℕ := 0x6939500039000059005de9600059000069005e99600024905ea960000900601950002900002190004020ca098000248000849000a4a000e3c00103d00123e08f89a00024200162400009000009000009000009000059005de9600199105ea9600024a03059800021200063d00083e00029005de9600199100023d00041d00199100024900069000024a000a4d001401001602001805001a06000390000224001e2500009000009000009000009000059005de9600069005e99600024903039800021e00063d00083e00019005dd9600059000023e00041100199100024900069000024a000a4d001401001602001805001a0600039000022400039000022500202600009000009000009000009000069005e99600024905ea9600069000024900044a00029000059000023e00199100024900069000024a00084d001001001202001405001606000390000224000390000225000390000226001e2908f89a00022a000490000230000490000231000490000232007c33069395000490000233000435

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_36825 : PLift (Branch 0xf80e601f01fc78c90c80bc0b80700700300 0xf80e601f01fc78cbfcdfbefbf777b77d37e) :=
  ⟨checkedBranch _ _ bitsblock_36825 (by decide +kernel)⟩

def bitsblock_37516 (_j : ℕ) : ℕ := 0x69005ea9600069000059005de9600059006939500049000039008b99a000224001991000225003391000226000830001991000231000c3306019500029000021900029000021b00061c00143c00163d00183e00339100023f004d91000240001e4800204900224a00339100024b00069000199100024900069005ea960ce49a00023e00339100023f004d9100024000084800009000009000009000009000059000059006019500019000021900029000021b00029000021c00083d000a3e00339100023f004d9100023500100100120200140300160400059000199100023d0ce49a00023e00339100023f004d91000240000a05000690000248002449002e4a00339100024b00344d

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_37516 : PLift (Branch 0xf80e601f01fc78c80c80b80b80700700300 0xf80e601f01fc78cafcdfbafbf777b77d37e) :=
  ⟨checkedBranch _ _ bitsblock_37516 (by decide +kernel)⟩

def bitsblock_38441 (j : ℕ) : ℕ := (if j < 1 then 0xe1906019500029000021900041b06019500029000021900029000021b00061c06019500029000021900029000021b00029000021c00081d002248060195000090000090000090000090000390004d9100022900019000020f000190000210000190000211000a01000c03000e0400100500029000021800141906019500029000021900041b06019500029000021900029000021b00061c06019500029000021900029000021b00029000021c00081d000690000248002a49004e4a000690068896004d91000240000448000090000090000090000090068896004d91000235000401000602000803000a04068896004d91000240000405000690000248001249060195000090000090000090000090068896004d91000240000401000603000804000a05000290000218000e1906019500029000021900041b06019500029000021900029000021b00061c06019500029000021900029000021b00029000021c00081d00069000024800069000024900264a003e4b00944d069395000090000090000090000090000690000690000590066f9600023f00029000021d00064900084a00069005f69605e99600059000023d00043e066f9600023f00084906019500029000021900029000021b00029000021d000690000249000a4a00144d00059000059000069005e99600024900029000021e00063d00083e005a9100024d00039000022500039000022600039000022900122a00300100320200340300360500069005e99600024900059000059000059000039000039006019500029000021900042400062500029000021b000a3c000c3d000e3e066f9600023f00069000024900144a05f69600059000059000039008d99a00022400009006019500029000021900040200039000022400082500019000029000021900039000022400039000022500082600143c00163d00183e066f9600023f05e99600024900069000024a00204b0cf09a00024d003a06000490000230000490000231000490000232007833069395000490000233000435007e36000790000254000790000255 else 0x690000690000690068896004d9100024006019500029000021900029000021b00029000021c00081d000c48000e4900104a067b9600024b000690000690068896004d91000240000448000649000690060195000390000390000390068896004d91000240000424000625000828004d91000229000290000218)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_38441 : PLift (Branch 0xf80e601f01fc74c80c80b80b00780700300 0xf80e601f01fc77cbfcdfbefb777fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_38441 (by decide +kernel)⟩

def bitsblock_39290 (_j : ℕ) : ℕ := 0x79000069005ea96000690068896004d9100024000044800064900084a067b9600024b000690001991000249000690068896004d91000240000448068896004d91000240000690000248000649000c4a000690068896004d91000240000448001991000249068896004d9100024000069000024800069000024900084a00104b00204d06939500059005de9600059000069005e99600024905ea960003900019910002250601950002900002190004260ca098000248000a49000c4a00069008d99a00024805e99600024905ea960ca09800024900044a000a4b001a3c001c3d001e3e066f9600023f0cf09a00024d000490000230000490000231000490000232002a33069395000490000233000435003036005c54001991000255

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_39290 : PLift (Branch 0xf80e601f01fc70c80c80b80b00700700300 0xf80e601f01fc73cbfcdfbefb7777b7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_39290 (by decide +kernel)⟩

def bitsblock_39953 (j : ℕ) : ℕ := (if j < 1 then 0x59005dd9600023d066f9600023f000630000831000a33004d91000235000e48005a9100024900339100024b005a9100024c00164d00029000021800341906019500029000021900041b06019500029000021900029000021b00061c06019500029000021900029000021b00029000021c00081d00481e00b454000690067b9600024b067c9600069000059000059000059006939500049000039008799a000224001991000225003391000226000830001991000231000c3306019500029000021900029000021b00061c00143c00163d00183e066f9600023f06939506709608f89a000229000490000230000490000231000490000232000a33000c40002848001991000249002c4b002e4c00069000199100024900339100024b005a9100024c00084d060195000190000590067096000590004d91067c960000900693950004900002330004040ca09800024800084b000a4c000c3c000e3f001040000490004d91000235005a9100024c00064200180c000090000090000090000090000590067096004d9103119800022a00043f000640000490004d9100023500339100024b00069000024c00084d00100300120400140500160600019000020c001a0f000090000090000090000090000590067096004d9103099800023600043f000640000390004d9100022900339100024b00069000024c00084d00100300120400140500160600019000020c00019000020f001c10000090000090000090000090000690067b9600024b067c9600069000024b00044c00049000059000024000339100024b00069000024c00084d00100300120400140500160600019000020c00019000020f000190000210001e11000090000490004d91000240067b9600024b0ca09800024c00069000024d000a0600019000020c00019000020f00019000021000019000021100141200029000021800841906019500029000021900041b06019500029000021900029000021b00061c06019500029000021900029000021b00029000021c00081d00981e00079000025400d455018a56003391000257 else 0x790001991000255000790000690067b9600024b067c9600069005f69600059000059006939500049000019000339100020f000090000201000090000202000090000203000a3000039008d99a00022406019500019000020e000390000224000625003391000226000490000230000e31001a3306019500029000021900029000021b00061c00223c00243d00263e066f9600023f069395067096000190004d91000211000390000224000390000225000390000226000a29000490000230000490000231000490000232001233001440003e4805e99600024900424b00444c00069000069006939500049000049005e99606019500019000020e00019000020f000611000830000a3100049005f696004d9100021d00043005f696004d9100021d000490000230000631000c32001833004d91000240001c48001e4900339100024b005a9100024c00244d060195000590066f9600023f067096000590004d91067c960693950001900003900002250004900002300004900002310008330ca0980002480ca098000249000e4b00104c00123c05dd9600023d00163f001840000690069395000490000490)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_39953 : PLift (Branch 0xf80e601f01fc60c80c80b00b00700700300 0xf80e601f01fc6fcbfcdfb6fbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_39953 (by decide +kernel)⟩

def bitsblock_41135 (_j : ℕ) : ℕ := 0x79000079000079006ad95005a9100024200045400065500085600339100025700079000199100025500079006ad95005a9100024200045406ad95005a91000242000790000254000655000c5600079006ad95005a9100024200045400199100025506ad95005a91000242000790000254000790000255000856001057002058

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41135 : PLift (Branch 0xf80e601f01fc40c80c00b00b00700700300 0xf80e601f01fc5fcbfc5fbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41135 (by decide +kernel)⟩

def bitsblock_41178 (_j : ℕ) : ℕ := 0x6af95004d91000259

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41178 : PLift (Branch 0xf80e601f01fc00c00c00b00b00700700300 0xf80e601f01fc3fc3fcdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41178 (by decide +kernel)⟩

def bitsblock_41181 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41181 : PLift (Branch 0xf80e601f01ec00c00c00b00b00700700200 0xf80e601f01ec7fcbfcdfbefbf77fb7fd2fe) :=
  ⟨checkedBranch _ _ bitsblock_41181 (by decide +kernel)⟩

def bitsblock_41182 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41182 : PLift (Branch 0xf80e601f01cc00c00c00b00b00700600200 0xf80e601f01dc7fcbfcdfbefbf77fb6fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41182 (by decide +kernel)⟩

def bitsblock_41183 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41183 : PLift (Branch 0xf80e601f018c00c00c00b00b00600600200 0xf80e601f01bc7fcbfcdfbefbf76fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41183 (by decide +kernel)⟩

def bitsblock_41184 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41184 : PLift (Branch 0xf80e601f010c00c00c00b00a00600600200 0xf80e601f017c7fcbfcdfbefaf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41184 (by decide +kernel)⟩

def bitsblock_41185 (_j : ℕ) : ℕ := 0x892

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41185 : PLift (Branch 0xf80e601f000c00c00c00a00a00600600200 0xf80e601f00fc7fcbfcdfaefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41185 (by decide +kernel)⟩

def bitsblock_41186 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41186 : PLift (Branch 0xf80e601e000c00c00c00a00a00600600000 0xf80e601e0ffd7fdbfddfbefbf77fb7fd1fe) :=
  ⟨checkedBranch _ _ bitsblock_41186 (by decide +kernel)⟩

def bitsblock_41187 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41187 : PLift (Branch 0xf80e601c000c00c00c00a00a00600400000 0xf80e601d0ffd7fdbfddfbefbf77fb5fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41187 (by decide +kernel)⟩

def bitsblock_41188 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41188 : PLift (Branch 0xf80e6018000c00c00c00a00a00400400000 0xf80e601b0ffd7fdbfddfbefbf75fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41188 (by decide +kernel)⟩

def bitsblock_41189 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41189 : PLift (Branch 0xf80e6010000c00c00c00a00800400400000 0xf80e60170ffd7fdbfddfbef9f77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41189 (by decide +kernel)⟩

def bitsblock_41190 (_j : ℕ) : ℕ := 0x992

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41190 : PLift (Branch 0xf80e6000000c00c00c00800800400400000 0xf80e600f0ffd7fdbfddf9efbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_41190 (by decide +kernel)⟩

def bitsblock_41191 (_j : ℕ) : ℕ := 0xa92000c9100020a

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41191 : PLift (Branch 0xf80e4000000c00c00c00800800400000000 0xf80e50ff0fff7ffbffdfbefbf77fb3fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_41191 (by decide +kernel)⟩

def bitsblock_41194 (_j : ℕ) : ℕ := 0xa92001991000216

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41194 : PLift (Branch 0xf80e0000000c00c00c00800800000000000 0xf80e30ff0fff7ffbffdfbefbf73fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_41194 (by decide +kernel)⟩

def bitsblock_41198 (_j : ℕ) : ℕ := 0x4091

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41198 : PLift (Branch 0xf80d0000000c00c00800c00800000000000 0xf80df0ff0fff7ffbfbdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_41198 (by decide +kernel)⟩

def bitsblock_41200 (_j : ℕ) : ℕ := 0x3391

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41200 : PLift (Branch 0xf80c8000000c00c00800800c00000000000 0xf80cf0ff0fff7ffbfbdfbefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_41200 (by decide +kernel)⟩

def bitsblock_41205 (j : ℕ) : ℕ := (if j < 2 then (if j < 1 then 0x238000892000892000892002494000208000414000620000892000892001894000208000414000892000c91000208001894000892000208000414000820000e2c000892000892001894000208000414000892000c91000208001894000892000208000414000820000892000c91000208001894000892000208000414001894000c91000208000892000214000620000e2c001c38003244000892000892000892002494000208000414000620000892000892001894000208000414000892000c91000208001894000892000208000414000820000e2c004091000238000892000892001894000208000414000892000c91000208001894000892000208000414000820000892000c91000208001894000892000208000414001894000c91000208000892000214000620000e2c000892000c91000208001894000892000208000414001894000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c001638003244004a5000885c000c9100020900099200021500b22100089200409100023800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208001894000892000208000414000820000c2c001438001844005a9100025000089200339100022c00409100023800089200089200089200249400020800041400062000339100022c000892001991000214000892000c91000208001894000892000208000414000820000892000c91000208001991000214001894000c91000208000892000214000620000c2c00183800224400089200089200089200249400020800041400062000339100022c004091000238000892001991000214000892000c9100020800189400089200020800041400082000339100022c000892000c91000208001991000214001894000c91000208000892000214000620001894000c9100020800199100021400089200022000082c001438002244002e5000565c000c91000209001991000215000992000221007a2d01323901e245026051 else 0xc91000208001991000214000c94000c91000208000892000214000620000c94000c9100020800199100021400089200022000082c001438002244002e5000565c00740900761500782100339100022d004091000239000992001991000215000992000c9100020900089200089200089200089200089200249400020800041400062000082c000a3800089200339100022c000892000892000892002494000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c001438001844005a9100025000089200339100022c000892000892000892002494000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c00143800089200089200089200249400020800041400062000339100022c000892001991000214000892001894000208001894000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c00183800224400089200089200089200249400020800041400062000339100022c000892001991000214000892001894000208001894000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c00183800089200199100021400089200189400020800189400089200020800041400082000339100022c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002244004450007e5c00099200020900a61500aa2100339100022d000992000c9100020900199100021500089200409100023800089200089200089200089200249400020800041400062000082c000892000892000892002494000208000414000620000892000892001894000208000414000892000c91000208001894000892000208000414000820000e2c001638002044005a9100025000089200089200089200089200249400020800041400062000082c004091) else (if j < 3 then 0x1894000208000414000892000c91000208001894000892000208000414000820000e2c001638001a4400089200339100022c00409100023800089200089200089200249400020800041400062000339100022c000892000892001894000208000414000892000c91000208001894000892000208000414000820000892000c91000208001894000892000208000414001894000c91000208000892000214000620000e2c001c38002644002c5000089200339100022c00409100023800089200089200089200189400020800041400062000339100022c000892000892001894000208000414000892000c91000208001894000892000208000414000820000892000c91000208001894000892000208000414001894000c91000208000892000214000620000e2c001c3800264400089200089200089200249400020800041400062000339100022c004091000238000892000892001894000208000414000892000c9100020800189400089200020800041400082000339100022c000892000c91000208000c94000892000208000414000c94000c91000208000892000214000620000c94000c9100020800089200021400089200022000082c001638002644003250005e5c000c9100020900099200021500ac2100b22d01903902744500099200099200099200089200409100023800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c001438001844005a9100025000089200339100022c00409100023800089200089200089200249400020800041400062000339100022c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c00183800224400089200089200089200249400020800041400062000339100022c004091000238000892001991000214000892000c91000208000c9400089200020800041400082000339100022c000892 else (if j < 4 then 0x20800199100021400089200022000082c001438002244004450007e5c00dc0900de1500e02100339100022d000992001991000215000992000c9100020900089200409100023800089200089200089200089200249400020800041400062000082c000892000892000892001894000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c001438001e4400089200089200089200089200249400020800041400062000082c004091000238000892000892000892002494000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c000892001991000214000892001894000208001894000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838002c4400385000089200089200089200089200249400020800041400062000082c004091000238000892000892000892001894000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c000892001991000214000892001894000208001894000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c001838002c44000892000892000892002494000208000414000620000892001991000214000892000c94000208000c94000892000208000414000820000c2c004091000238000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002c44004250007a5c00099200020900d61500da21000992000c9100020900199100021500089200409100023800089200339100022c000892000892000892001894000208000414000620000892000892 else 0x99200339100022d00409100023900099200099200099200089200089200089200089200089200249400020800041400062000082c000a3800089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c00143800184400089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c00143800089200089200089200249400020800041400062000339100022c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c001838002244003a5000089200339100022c000892000892000892002494000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c00143800089200089200089200189400020800041400062000339100022c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c001838002244000892000892000892000c9400020800041400062000339100022c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c001838000892001991000214000892000c91000208000c9400089200020800041400082000339100022c000892000c91000208001991000214000c94000c91000208000892000214000620000c94000c91)))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_41205 : PLift (Branch 0xf80c7080000e00c00800800800400400400 0xf80c70ff0fff7ffbfbdfbefbf77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_41205 (by decide +kernel)⟩

def bitsblock_42446 (j : ℕ) : ℕ := (if j < 1 then 0x250000892000892000892000892000c9400020800041400062000082c004091000238000892000892000892000c94000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c001838002c44000892000892000892000c94000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c004091000238000892001991000214000892000c91000208000c94000892000208000414000820000892000c91000208001991000214000c94000c91000208000892000214000620000c2c000892000c91000208001991000214000c94000c91000208000892000214000620000c94000c9100020800199100021400089200022000082c001438002c44004250007a5c009e0900a01500a221000992001991000215000992000c9100020900089200409100023800089200339100022c000892000892000892001894000208000414000620000892001991000214000892001894000208001894000892000208000414000820000c2c001438001844005a9100025000089200339100022c00409100023800089200089200089200189400020800041400062000339100022c000892001991000214000892000c94000208000c94000892000208000414000820000892000c94000208001991000214000c94000892000208000892000214000620000c2c00183800224400089200089200089200249400020800041400062000339100022c004091000238000892001991000214000892000c94000208000c9400089200020800041400082000339100022c000892000c94000208001991000214000c94000892000208000892000214000620000c9400089200020800199100021400089200022000082c001438002244002e5000565c000992000209007615007a21007e2d012239012645005a91000251 else 0x99200409100023900099200339100022d00099200099200099200089200409100023800089200089200089200089200189400020800041400062000082c000892000892000892001894000208000414000620000892001991000214000892000c91000208000c94000892000208000414000820000c2c001438001e44005a91)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42446 : PLift (Branch 0xf80c7000000c00c00800800800400400400 0xf80c707f0ffd7ffbfbdfbefbf77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_42446 (by decide +kernel)⟩

def bitsblock_42745 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42745 : PLift (Branch 0xf80c6000000c00c00800800800400400000 0xf80c60ff0fff7ffbfbdfbefbf77fb7fd3fe) :=
  ⟨checkedBranch _ _ bitsblock_42745 (by decide +kernel)⟩

def bitsblock_42746 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42746 : PLift (Branch 0xf80c4000000c00c00800800800400000000 0xf80c50ff0fff7ffbfbdfbefbf77fb3fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_42746 (by decide +kernel)⟩

def bitsblock_42747 (_j : ℕ) : ℕ := 0xa92

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42747 : PLift (Branch 0xf80c0000000c00c00800800800000000000 0xf80c30ff0fff7ffbfbdfbefbf73fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_42747 (by decide +kernel)⟩

def bitsblock_42748 (_j : ℕ) : ℕ := 0xa9200339100022e00409100023a004d91000246

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42748 : PLift (Branch 0xf8080000000c00800800800800000000000 0xf80bf0ff0fff7fbbffdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_42748 (by decide +kernel)⟩

def bitsblock_42755 (_j : ℕ) : ℕ := 0xa9200409100023a004d91000246005a91000252

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42755 : PLift (Branch 0xf8000000000800800800800800000000000 0xf807f0ff0ffb7ffbffdffefff77fb7fd7fe) :=
  ⟨checkedBranch _ _ bitsblock_42755 (by decide +kernel)⟩

def bitsblock_42762 (_j : ℕ) : ℕ := 0xb92000c9100020b001991000217002691000223

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42762 : PLift (Branch 0xf0000000000800800800800000000000000 0xf70ff0ff0fff7ffbffdffef7f7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_42762 (by decide +kernel)⟩

def bitsblock_42769 (_j : ℕ) : ℕ := 0xb9200199100021700269100022300339100022f

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42769 : PLift (Branch 0xe0000000000800800800000000000000000 0xef0ff0ff0fff7ffbffdf7efff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_42769 (by decide +kernel)⟩

def bitsblock_42776 (_j : ℕ) : ℕ := 0xb9200269100022300339100022f00409100023b

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42776 : PLift (Branch 0xc0000000000800800000000000000000000 0xdf0ff0ff0fff7ffbf7dffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_42776 (by decide +kernel)⟩

def bitsblock_42783 (_j : ℕ) : ℕ := 0xb9200339100022f00409100023b004d91000247

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42783 : PLift (Branch 0x80000000000800000000000000000000000 0xbf0ff0ff0fff7f7bffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_42783 (by decide +kernel)⟩

def bitsblock_42790 (_j : ℕ) : ℕ := 0xb9200409100023b004d91000247005a91000253

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
def block_42790 : PLift (Branch 0x0 0x7f0ff0ff0ff77ffbffdffefff7ffbffdffe) :=
  ⟨checkedBranch _ _ bitsblock_42790 (by decide +kernel)⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
theorem complete : Branch 0 fullBoard :=
 (joinBranch 0x0 0x7ffbffdffefff7ffbffdffefff7ffbffdffe 8 9 (by decide) (by decide)
 block_1.down
 (joinBranch 0x0 0x7ffbffcffcfff7ffbffdffefff7ffbffdffe 8 10 (by decide) (by decide)
 block_3.down
 (joinBranch 0x0 0x7ffaffcff8fff7ffbffdffefff7ffbffdffe 8 11 (by decide) (by decide)
 block_5.down
 (joinBranch 0x0 0x6ffaffcff0fff7ffbffdffefff7ffbffdffe 9 10 (by decide) (by decide)
 block_7.down
 (joinBranch 0x0 0x6ff8ff8ff0fff7ffbffdffefff7ffbffdffe 9 11 (by decide) (by decide)
 block_9.down
 (joinBranch 0x0 0x4ff8ff0ff0fff7ffbffdffefff7ffbffdffe 10 11 (by decide) (by decide)
 block_11.down
 (joinBranch 0x0 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 7 11 (by decide) (by decide)
 (joinBranch 0x80000000000800000000000000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 6 11 (by decide) (by decide)
 (joinBranch 0xc0000000000800800000000000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 5 11 (by decide) (by decide)
 (joinBranch 0xe0000000000800800800000000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 4 11 (by decide) (by decide)
 (joinBranch 0xf0000000000800800800800000000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 3 11 (by decide) (by decide)
 (joinBranch 0xf8000000000800800800800800000000000 0xff0ff0ff0fff7ffbffdffefff7ffbffdffe 2 11 (by decide) (by decide)
 block_18.down
 (joinBranch 0xf8000000000800800800800800000000000 0xfb0ff0ff0fff7ffbffdffefff77fbffdffe 1 11 (by decide) (by decide)
 block_20.down
 (joinBranch 0xf8000000000800800800800800000000000 0xf90ff0ff0fff7ffbffdffefff77fb7fdffe 0 11 (by decide) (by decide)
 block_22.down
 (joinBranch 0xf8000000000800800800800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 7 10 (by decide) (by decide)
 (joinBranch 0xf8080000000c00800800800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 6 10 (by decide) (by decide)
 (joinBranch 0xf80c0000000c00c00800800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 5 10 (by decide) (by decide)
 (joinBranch 0xf80e0000000c00c00c00800800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 4 10 (by decide) (by decide)
 (joinBranch 0xf80f0000000c00c00c00c00800000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 3 10 (by decide) (by decide)
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80ff0ff0fff7ffbffdffefff77fb7fd7fe 2 10 (by decide) (by decide)
 block_29.down
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80fb0ff0fff7ffbffdffefff73fb7fd7fe 1 10 (by decide) (by decide)
 block_31.down
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80f90ff0fff7ffbffdffefff73fb3fd7fe 0 10 (by decide) (by decide)
 block_33.down
 (joinBranch 0xf80f8000000c00c00c00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 7 9 (by decide) (by decide)
 (joinBranch 0xf80f8080000e00c00c00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 6 9 (by decide) (by decide)
 (joinBranch 0xf80f80c0000e00e00c00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 5 9 (by decide) (by decide)
 (joinBranch 0xf80f80e0000e00e00e00c00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 4 9 (by decide) (by decide)
 (joinBranch 0xf80f80f0000e00e00e00e00c00000000000 0xf80f80ff0fff7ffbffdffefff73fb3fd3fe 3 9 (by decide) (by decide)
 block_39.down
 block_442.down)
 (joinBranch 0xf80f80e0000e00e00e00c00c00000000000 0xf80f80ef0fff7ffbffdfdefff73fb3fd3fe 3 9 (by decide) (by decide)
 block_1651.down
 (joinBranch 0xf80f80e0000e00e00e00c00c00000000000 0xf80f80e70fff7ffbffdfdefdf73fb3fd3fe 2 9 (by decide) (by decide)
 (joinBranch 0xf80f80e4000e00e00e00c00c00200000000 0xf80f80e70fff7ffbffdfdefdf73fb3fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80f80e6000e00e00e00c00c00200200000 0xf80f80e70fff7ffbffdfdefdf73fb3fd3fe 0 9 (by decide) (by decide)
 block_1655.down
 (joinBranch 0xf80f80e6000e00e00e00c00c00200200000 0xf80f80e60fff7ffbffdfdefdf73fb3fd1fe 7 8 (by decide) (by decide)
 block_1657.down
 (joinBranch 0xf80f80e6000e00e00e00c00c00200200000 0xf80f80e607fe7ffbffdfdefdf73fb3fd1fe 6 8 (by decide) (by decide)
 block_2801.down
 (joinBranch 0xf80f80e6000e00e00e00c00c00200200000 0xf80f80e603fe7febffdfdefdf73fb3fd1fe 5 8 (by decide) (by decide)
 block_2803.down
 (joinBranch 0xf80f80e6000e00e00e00c00c00200200000 0xf80f80e601fe7febfedfdefdf73fb3fd1fe 4 8 (by decide) (by decide)
 (joinBranch 0xf80f80e6010e00e00e00d00c00200200000 0xf80f80e601fe7febfedfdefdf73fb3fd1fe 3 8 (by decide) (by decide)
 (joinBranch 0xf80f80e6018e00e00e00d00d00200200000 0xf80f80e601fe7febfedfdefdf73fb3fd1fe 2 8 (by decide) (by decide)
 (joinBranch 0xf80f80e601ce00e00e00d00d00300200000 0xf80f80e601fe7febfedfdefdf73fb3fd1fe 1 8 (by decide) (by decide)
 (joinBranch 0xf80f80e601ee00e00e00d00d00300300000 0xf80f80e601fe7febfedfdefdf73fb3fd1fe 0 8 (by decide) (by decide)
 (joinBranch 0xf80f80e601fe00e00e00d00d00300300100 0xf80f80e601fe7febfedfdefdf73fb3fd1fe 0 7 (by decide) (by decide)
 block_2810.down
 (joinBranch 0xf80f80e601fe00e00e00d00d00300300100 0xf80f80e601fe7eebfedfdefdf73fb3fd17e 0 6 (by decide) (by decide)
 block_3323.down
 block_4676.down))
 block_5224.down)
 block_5225.down)
 block_5226.down)
 block_5227.down)
 block_5228.down)))))
 block_5229.down)
 block_5232.down)))
 (joinBranch 0xf80f80c0000e00e00c00c00c00000000000 0xf80f80df0fff7ffbfddffefff73fb3fd3fe 4 9 (by decide) (by decide)
 block_5236.down
 (joinBranch 0xf80f80c0000e00e00c00c00c00000000000 0xf80f80cf0fff7ffbfddfdefff73fb3fd3fe 3 9 (by decide) (by decide)
 block_5238.down
 (joinBranch 0xf80f80c0000e00e00c00c00c00000000000 0xf80f80c70fff7ffbfddfdefdf73fb3fd3fe 2 9 (by decide) (by decide)
 (joinBranch 0xf80f80c4000e00e00c00c00c00200000000 0xf80f80c70fff7ffbfddfdefdf73fb3fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80f80c6000e00e00c00c00c00200200000 0xf80f80c70fff7ffbfddfdefdf73fb3fd3fe 0 9 (by decide) (by decide)
 (joinBranch 0xf80f80c7000e00e00c00c00c00200200200 0xf80f80c70fff7ffbfddfdefdf73fb3fd3fe 7 8 (by decide) (by decide)
 (joinBranch 0xf80f80c7080f00e00c00c00c00200200200 0xf80f80c70fff7ffbfddfdefdf73fb3fd3fe 6 8 (by decide) (by decide)
 (joinBranch 0xf80f80c70c0f00f00c00c00c00200200200 0xf80f80c70fff7ffbfddfdefdf73fb3fd3fe 5 8 (by decide) (by decide)
 block_5245.down
 (joinBranch 0xf80f80c70c0f00f00c00c00c00200200200 0xf80f80c70dff7ffbfcdfdefdf73fb3fd3fe 4 8 (by decide) (by decide)
 block_5279.down
 (joinBranch 0xf80f80c70c0f00f00c00c00c00200200200 0xf80f80c70cff7ffbfcdfcefdf73fb3fd3fe 3 8 (by decide) (by decide)
 block_5281.down
 (joinBranch 0xf80f80c70c0f00f00c00c00c00200200200 0xf80f80c70c7f7ffbfcdfcefcf73fb3fd3fe 2 8 (by decide) (by decide)
 (joinBranch 0xf80f80c70c4f00f00c00c00c00300200200 0xf80f80c70c7f7ffbfcdfcefcf73fb3fd3fe 1 8 (by decide) (by decide)
 (joinBranch 0xf80f80c70c6f00f00c00c00c00300300200 0xf80f80c70c7f7ffbfcdfcefcf73fb3fd3fe 0 8 (by decide) (by decide)
 (joinBranch 0xf80f80c70c7f00f00c00c00c00300300300 0xf80f80c70c7f7ffbfcdfcefcf73fb3fd3fe 7 6 (by decide) (by decide)
 (joinBranch 0xf80f80c70c7f40f80c00c00c00300300300 0xf80f80c70c7f7ffbfcdfcefcf73fb3fd3fe 7 5 (by decide) (by decide)
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f7ffbfcdfcefcf73fb3fd3fe 7 4 (by decide) (by decide)
 block_5288.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f6ffbfcdfc6fcf73fb3fd3fe 7 3 (by decide) (by decide)
 block_5290.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f67fbfcdfc6fc773fb3fd3fe 7 2 (by decide) (by decide)
 block_5292.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f63fbfcdfc6fc7737b3fd3fe 7 1 (by decide) (by decide)
 block_5294.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f61fbfcdfc6fc7737b37d3fe 7 0 (by decide) (by decide)
 block_5296.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f60fbfcdfc6fc7737b37d37e 6 5 (by decide) (by decide)
 block_5298.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f60f9fc9fc6fc7737b37d37e 6 4 (by decide) (by decide)
 block_5888.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f60f8fc9fc2fc7737b37d37e 6 3 (by decide) (by decide)
 block_7345.down
 (joinBranch 0xf80f80c70c7f60f80c80c00c00300300300 0xf80f80c70c7f60f87c9fc2fc3737b37d37e 6 2 (by decide) (by decide)
 (joinBranch 0xf80f80c70c7f60f84c80c00c00340300300 0xf80f80c70c7f60f87c9fc2fc3737b37d37e 6 1 (by decide) (by decide)
 block_7348.down
 (joinBranch 0xf80f80c70c7f60f84c80c00c00340300300 0xf80f80c70c7f60f85c9fc2fc3737b33d37e 6 0 (by decide) (by decide)
 block_7350.down
 (joinBranch 0xf80f80c70c7f60f84c80c00c00340300300 0xf80f80c70c7f60f84c9fc2fc3737b33d33e 4 5 (by decide) (by decide)
 (joinBranch 0xf80f80c70c7f60f84c90c20c00340300300 0xf80f80c70c7f60f84c9fc2fc3737b33d33e 4 3 (by decide) (by decide)
 block_7353.down
 block_8725.down)
 block_9011.down)))
 block_9022.down)))))))))
 (joinBranch 0xf80f80c70c7f40f80c00c00c00300300300 0xf80f80c70c7f5ffbfc5fcefcf73fb3fd3fe 7 4 (by decide) (by decide)
 block_9028.down
 (joinBranch 0xf80f80c70c7f40f80c00c00c00300300300 0xf80f80c70c7f4ffbfc5fc6fcf73fb3fd3fe 7 3 (by decide) (by decide)
 block_9030.down
 (joinBranch 0xf80f80c70c7f40f80c00c00c00300300300 0xf80f80c70c7f47fbfc5fc6fc773fb3fd3fe 7 2 (by decide) (by decide)
 (joinBranch 0xf80f80c70c7f44f80c00c00c00380300300 0xf80f80c70c7f47fbfc5fc6fc773fb3fd3fe 7 1 (by decide) (by decide)
 block_9033.down
 (joinBranch 0xf80f80c70c7f44f80c00c00c00380300300 0xf80f80c70c7f45fbfc5fc6fc773fb37d3fe 7 0 (by decide) (by decide)
 block_9035.down
 (joinBranch 0xf80f80c70c7f44f80c00c00c00380300300 0xf80f80c70c7f44fbfc5fc6fc773fb37d37e 6 5 (by decide) (by decide)
 block_9037.down
 (joinBranch 0xf80f80c70c7f44f80c00c00c00380300300 0xf80f80c70c7f44f9fc1fc6fc773fb37d37e 6 4 (by decide) (by decide)
 block_9039.down
 (joinBranch 0xf80f80c70c7f44f80c00c00c00380300300 0xf80f80c70c7f44f8fc1fc2fc773fb37d37e 6 3 (by decide) (by decide)
 block_9041.down
 (joinBranch 0xf80f80c70c7f44f80c00c00c00380300300 0xf80f80c70c7f44f87c1fc2fc373fb37d37e 6 2 (by decide) (by decide)
 block_9043.down
 block_9634.down))))))
 block_11036.down))))
 block_11041.down)
 block_11042.down)
 block_11043.down)
 block_11044.down))))
 block_11045.down)
 (joinBranch 0xf80f80c7000e00e00c00c00c00200200200 0xf80f80c707fe7ffbfddfdefdf73fb3fd3fe 6 8 (by decide) (by decide)
 block_11099.down
 (joinBranch 0xf80f80c7000e00e00c00c00c00200200200 0xf80f80c703fe7febfddfdefdf73fb3fd3fe 5 8 (by decide) (by decide)
 (joinBranch 0xf80f80c7020e00e00d00c00c00200200200 0xf80f80c703fe7febfddfdefdf73fb3fd3fe 4 8 (by decide) (by decide)
 (joinBranch 0xf80f80c7030e00e00d00d00c00200200200 0xf80f80c703fe7febfddfdefdf73fb3fd3fe 3 8 (by decide) (by decide)
 block_11103.down
 (joinBranch 0xf80f80c7030e00e00d00d00c00200200200 0xf80f80c7037e7febfddfdefcf73fb3fd3fe 2 8 (by decide) (by decide)
 (joinBranch 0xf80f80c7034e00e00d00d00c00300200200 0xf80f80c7037e7febfddfdefcf73fb3fd3fe 1 8 (by decide) (by decide)
 (joinBranch 0xf80f80c7036e00e00d00d00c00300300200 0xf80f80c7037e7febfddfdefcf73fb3fd3fe 0 8 (by decide) (by decide)
 (joinBranch 0xf80f80c7037e00e00d00d00c00300300300 0xf80f80c7037e7febfddfdefcf73fb3fd3fe 7 6 (by decide) (by decide)
 (joinBranch 0xf80f80c7037e40e80d00d00c00300300300 0xf80f80c7037e7febfddfdefcf73fb3fd3fe 7 5 (by decide) (by decide)
 (joinBranch 0xf80f80c7037e60e80d80d00c00300300300 0xf80f80c7037e7febfddfdefcf73fb3fd3fe 7 4 (by decide) (by decide)
 block_11120.down
 (joinBranch 0xf80f80c7037e60e80d80d00c00300300300 0xf80f80c7037e6febfddfd6fcf73fb3fd3fe 7 3 (by decide) (by decide)
 block_11232.down
 block_11965.down))
 (joinBranch 0xf80f80c7037e40e80d00d00c00300300300 0xf80f80c7037e5febfd5fdefcf73fb3fd3fe 7 4 (by decide) (by decide)
 block_12984.down
 (joinBranch 0xf80f80c7037e40e80d00d00c00300300300 0xf80f80c7037e4febfd5fd6fcf73fb3fd3fe 7 3 (by decide) (by decide)
 (joinBranch 0xf80f80c7037e48e80d00d00c80300300300 0xf80f80c7037e4febfd5fd6fcf73fb3fd3fe 7 2 (by decide) (by decide)
 (joinBranch 0xf80f80c7037e4ce80d00d00c80380300300 0xf80f80c7037e4febfd5fd6fcf73fb3fd3fe 7 1 (by decide) (by decide)
 block_12988.down
 (joinBranch 0xf80f80c7037e4ce80d00d00c80380300300 0xf80f80c7037e4debfd5fd6fcf73fb37d3fe 7 0 (by decide) (by decide)
 block_12990.down
 (joinBranch 0xf80f80c7037e4ce80d00d00c80380300300 0xf80f80c7037e4cebfd5fd6fcf73fb37d37e 6 5 (by decide) (by decide)
 block_12992.down
 (joinBranch 0xf80f80c7037e4ce80d00d00c80380300300 0xf80f80c7037e4ce9fd1fd6fcf73fb37d37e 6 4 (by decide) (by decide)
 block_12994.down
 (joinBranch 0xf80f80c7037e4ce80d00d00c80380300300 0xf80f80c7037e4ce8fd1fd2fcf73fb37d37e 6 3 (by decide) (by decide)
 block_12996.down
 block_13924.down)))))
 block_14643.down)
 block_14648.down)))
 block_15445.down)
 block_15446.down)
 block_15447.down)
 block_15448.down))
 block_15449.down)
 block_15452.down)))
 block_15455.down)
 block_15456.down)
 block_15457.down))))
 block_15458.down)
 block_15465.down))))
 (joinBranch 0xf80f0000000c00c00c00c00800000000000 0xf80f70ff0fff7ffbffdffefbf77fb7fd7fe 2 10 (by decide) (by decide)
 (joinBranch 0xf80f4000000c00c00c00c00800400000000 0xf80f70ff0fff7ffbffdffefbf77fb7fd7fe 1 10 (by decide) (by decide)
 block_15474.down
 (joinBranch 0xf80f4000000c00c00c00c00800400000000 0xf80f50ff0fff7ffbffdffefbf77fb3fd7fe 0 10 (by decide) (by decide)
 block_15476.down
 (joinBranch 0xf80f4000000c00c00c00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 7 9 (by decide) (by decide)
 (joinBranch 0xf80f4080000e00c00c00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 6 9 (by decide) (by decide)
 (joinBranch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 5 9 (by decide) (by decide)
 (joinBranch 0xf80f40e0000e00e00e00c00800400000000 0xf80f40ff0fff7ffbffdffefbf77fb3fd3fe 4 9 (by decide) (by decide)
 block_15481.down
 (joinBranch 0xf80f40e0000e00e00e00c00800400000000 0xf80f40ef0fff7ffbffdfdefbf77fb3fd3fe 3 9 (by decide) (by decide)
 (joinBranch 0xf80f40e8000e00e00e00c00a00400000000 0xf80f40ef0fff7ffbffdfdefbf77fb3fd3fe 2 9 (by decide) (by decide)
 (joinBranch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ef0fff7ffbffdfdefbf77fb3fd3fe 1 9 (by decide) (by decide)
 block_16510.down
 (joinBranch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ed0fff7ffbffdfdefbf77fb1fd3fe 0 9 (by decide) (by decide)
 block_16512.down
 (joinBranch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ec0fff7ffbffdfdefbf77fb1fd1fe 7 8 (by decide) (by decide)
 block_16514.down
 (joinBranch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ec07fe7ffbffdfdefbf77fb1fd1fe 6 8 (by decide) (by decide)
 block_17216.down
 (joinBranch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ec03fe7febffdfdefbf77fb1fd1fe 5 8 (by decide) (by decide)
 block_17218.down
 (joinBranch 0xf80f40ec000e00e00e00c00a00600000000 0xf80f40ec01fe7febfedfdefbf77fb1fd1fe 4 8 (by decide) (by decide)
 (joinBranch 0xf80f40ec010e00e00e00d00a00600000000 0xf80f40ec01fe7febfedfdefbf77fb1fd1fe 3 8 (by decide) (by decide)
 (joinBranch 0xf80f40ec018e00e00e00d00b00600000000 0xf80f40ec01fe7febfedfdefbf77fb1fd1fe 2 8 (by decide) (by decide)
 (joinBranch 0xf80f40ec01ce00e00e00d00b00700000000 0xf80f40ec01fe7febfedfdefbf77fb1fd1fe 1 8 (by decide) (by decide)
 (joinBranch 0xf80f40ec01ee00e00e00d00b00700100000 0xf80f40ec01fe7febfedfdefbf77fb1fd1fe 0 8 (by decide) (by decide)
 (joinBranch 0xf80f40ec01fe00e00e00d00b00700100100 0xf80f40ec01fe7febfedfdefbf77fb1fd1fe 1 7 (by decide) (by decide)
 block_17225.down
 block_17972.down)
 block_19047.down)
 block_19048.down)
 block_19049.down)
 block_19050.down)
 block_19051.down))))))
 (joinBranch 0xf80f40e8000e00e00e00c00a00400000000 0xf80f40eb0fff7ffbffdfdefbf75fb3fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80f40ea000e00e00e00c00a00400200000 0xf80f40eb0fff7ffbffdfdefbf75fb3fd3fe 0 9 (by decide) (by decide)
 block_19054.down
 (joinBranch 0xf80f40ea000e00e00e00c00a00400200000 0xf80f40ea0fff7ffbffdfdefbf75fb3fd1fe 7 8 (by decide) (by decide)
 block_19056.down
 block_19795.down))
 block_21094.down))
 (joinBranch 0xf80f40e0000e00e00e00c00800400000000 0xf80f40e70fff7ffbffdfdef9f77fb3fd3fe 2 9 (by decide) (by decide)
 block_21098.down
 block_21253.down)))
 (joinBranch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40df0fff7ffbfddffefbf77fb3fd3fe 4 9 (by decide) (by decide)
 block_22681.down
 (joinBranch 0xf80f40c0000e00e00c00c00800400000000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 3 9 (by decide) (by decide)
 (joinBranch 0xf80f40c8000e00e00c00c00a00400000000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 2 9 (by decide) (by decide)
 (joinBranch 0xf80f40cc000e00e00c00c00a00600000000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40cf0fff7ffbfddfdefbf77fb3fd3fe 0 9 (by decide) (by decide)
 block_22686.down
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce0fff7ffbfddfdefbf77fb3fd1fe 7 8 (by decide) (by decide)
 block_22688.down
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce07fe7ffbfddfdefbf77fb3fd1fe 6 8 (by decide) (by decide)
 block_23633.down
 (joinBranch 0xf80f40ce000e00e00c00c00a00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 5 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce020e00e00d00c00a00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 4 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce030e00e00d00d00a00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 3 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce038e00e00d00d00b00600200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 2 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce03ce00e00d00d00b00700200000 0xf80f40ce03fe7febfddfdefbf77fb3fd1fe 1 8 (by decide) (by decide)
 block_23639.down
 block_24452.down)
 (joinBranch 0xf80f40ce038e00e00d00d00b00600200000 0xf80f40ce03be7febfddfdefbf76fb3fd1fe 1 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce03ae00e00d00d00b00600300000 0xf80f40ce03be7febfddfdefbf76fb3fd1fe 0 8 (by decide) (by decide)
 (joinBranch 0xf80f40ce03be00e00d00d00b00600300100 0xf80f40ce03be7febfddfdefbf76fb3fd1fe 0 7 (by decide) (by decide)
 block_25386.down
 block_25773.down)
 block_26974.down)
 block_26975.down))
 block_26976.down)
 block_26983.down)
 block_28312.down))))
 block_28315.down)
 (joinBranch 0xf80f40c8000e00e00c00c00a00400000000 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80f40ca000e00e00c00c00a00400200000 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe 0 9 (by decide) (by decide)
 (joinBranch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb0fff7ffbfddfdefbf75fb3fd3fe 7 8 (by decide) (by decide)
 block_28321.down
 (joinBranch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb07fe7ffbfddfdefbf75fb3fd3fe 6 8 (by decide) (by decide)
 block_29139.down
 (joinBranch 0xf80f40cb000e00e00c00c00a00400200200 0xf80f40cb03fe7febfddfdefbf75fb3fd3fe 5 8 (by decide) (by decide)
 (joinBranch 0xf80f40cb020e00e00d00c00a00400200200 0xf80f40cb03fe7febfddfdefbf75fb3fd3fe 4 8 (by decide) (by decide)
 (joinBranch 0xf80f40cb030e00e00d00d00a00400200200 0xf80f40cb03fe7febfddfdefbf75fb3fd3fe 3 8 (by decide) (by decide)
 block_29143.down
 (joinBranch 0xf80f40cb030e00e00d00d00a00400200200 0xf80f40cb037e7febfddfdefaf75fb3fd3fe 2 8 (by decide) (by decide)
 (joinBranch 0xf80f40cb034e00e00d00d00a00500200200 0xf80f40cb037e7febfddfdefaf75fb3fd3fe 1 8 (by decide) (by decide)
 (joinBranch 0xf80f40cb036e00e00d00d00a00500300200 0xf80f40cb037e7febfddfdefaf75fb3fd3fe 0 8 (by decide) (by decide)
 (joinBranch 0xf80f40cb037e00e00d00d00a00500300300 0xf80f40cb037e7febfddfdefaf75fb3fd3fe 7 6 (by decide) (by decide)
 (joinBranch 0xf80f40cb037e40e80d00d00a00500300300 0xf80f40cb037e7febfddfdefaf75fb3fd3fe 7 5 (by decide) (by decide)
 block_29161.down
 block_30591.down)
 block_31254.down)
 block_31255.down)
 block_31256.down)
 block_31257.down))
 block_31258.down)
 block_32337.down)))
 block_32340.down)
 block_32341.down))
 block_32342.down)))
 block_32521.down)
 block_32880.down)))
 block_32887.down))
 (joinBranch 0xf80e0000000c00c00c00800800000000000 0xf80ef0ff0fff7ffbffdfbefff77fb7fd7fe 3 10 (by decide) (by decide)
 block_32893.down
 (joinBranch 0xf80e0000000c00c00c00800800000000000 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe 2 10 (by decide) (by decide)
 (joinBranch 0xf80e4000000c00c00c00800800400000000 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe 1 10 (by decide) (by decide)
 (joinBranch 0xf80e6000000c00c00c00800800400400000 0xf80e70ff0fff7ffbffdfbefbf77fb7fd7fe 0 10 (by decide) (by decide)
 block_32897.down
 (joinBranch 0xf80e6000000c00c00c00800800400400000 0xf80e60ff0fff7ffbffdfbefbf77fb7fd3fe 7 9 (by decide) (by decide)
 (joinBranch 0xf80e6080000e00c00c00800800400400000 0xf80e60ff0fff7ffbffdfbefbf77fb7fd3fe 6 9 (by decide) (by decide)
 (joinBranch 0xf80e60c0000e00e00c00800800400400000 0xf80e60ff0fff7ffbffdfbefbf77fb7fd3fe 5 9 (by decide) (by decide)
 block_32901.down
 (joinBranch 0xf80e60c0000e00e00c00800800400400000 0xf80e60df0fff7ffbfddfbefbf77fb7fd3fe 4 9 (by decide) (by decide)
 block_33551.down
 block_34990.down))
 (joinBranch 0xf80e6080000e00c00c00800800400400000 0xf80e60bf0fff7fdbffdfbefbf77fb7fd3fe 5 9 (by decide) (by decide)
 block_35162.down
 (joinBranch 0xf80e6080000e00c00c00800800400400000 0xf80e609f0fff7fdbfddfbefbf77fb7fd3fe 4 9 (by decide) (by decide)
 (joinBranch 0xf80e6090000e00c00c00a00800400400000 0xf80e609f0fff7fdbfddfbefbf77fb7fd3fe 3 9 (by decide) (by decide)
 block_35165.down
 block_36486.down)
 block_36699.down)))
 (joinBranch 0xf80e6000000c00c00c00800800400400000 0xf80e607f0ffd7ffbffdfbefbf77fb7fd3fe 6 9 (by decide) (by decide)
 block_36703.down
 (joinBranch 0xf80e6000000c00c00c00800800400400000 0xf80e603f0ffd7fdbffdfbefbf77fb7fd3fe 5 9 (by decide) (by decide)
 block_36705.down
 (joinBranch 0xf80e6000000c00c00c00800800400400000 0xf80e601f0ffd7fdbfddfbefbf77fb7fd3fe 4 9 (by decide) (by decide)
 (joinBranch 0xf80e6010000c00c00c00a00800400400000 0xf80e601f0ffd7fdbfddfbefbf77fb7fd3fe 3 9 (by decide) (by decide)
 (joinBranch 0xf80e6018000c00c00c00a00a00400400000 0xf80e601f0ffd7fdbfddfbefbf77fb7fd3fe 2 9 (by decide) (by decide)
 (joinBranch 0xf80e601c000c00c00c00a00a00600400000 0xf80e601f0ffd7fdbfddfbefbf77fb7fd3fe 1 9 (by decide) (by decide)
 (joinBranch 0xf80e601e000c00c00c00a00a00600600000 0xf80e601f0ffd7fdbfddfbefbf77fb7fd3fe 0 9 (by decide) (by decide)
 (joinBranch 0xf80e601f000c00c00c00a00a00600600200 0xf80e601f0ffd7fdbfddfbefbf77fb7fd3fe 7 8 (by decide) (by decide)
 block_36712.down
 (joinBranch 0xf80e601f000c00c00c00a00a00600600200 0xf80e601f07fc7fdbfddfbefbf77fb7fd3fe 6 8 (by decide) (by decide)
 block_36806.down
 (joinBranch 0xf80e601f000c00c00c00a00a00600600200 0xf80e601f03fc7fcbfddfbefbf77fb7fd3fe 5 8 (by decide) (by decide)
 block_36808.down
 (joinBranch 0xf80e601f000c00c00c00a00a00600600200 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 4 8 (by decide) (by decide)
 (joinBranch 0xf80e601f010c00c00c00b00a00600600200 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 3 8 (by decide) (by decide)
 (joinBranch 0xf80e601f018c00c00c00b00b00600600200 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 2 8 (by decide) (by decide)
 (joinBranch 0xf80e601f01cc00c00c00b00b00700600200 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 1 8 (by decide) (by decide)
 (joinBranch 0xf80e601f01ec00c00c00b00b00700700200 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 0 8 (by decide) (by decide)
 (joinBranch 0xf80e601f01fc00c00c00b00b00700700300 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 7 6 (by decide) (by decide)
 (joinBranch 0xf80e601f01fc40c80c00b00b00700700300 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 7 5 (by decide) (by decide)
 (joinBranch 0xf80e601f01fc60c80c80b00b00700700300 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 7 4 (by decide) (by decide)
 (joinBranch 0xf80e601f01fc70c80c80b80b00700700300 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 7 3 (by decide) (by decide)
 (joinBranch 0xf80e601f01fc78c80c80b80b80700700300 0xf80e601f01fc7fcbfcdfbefbf77fb7fd3fe 7 2 (by decide) (by decide)
 block_36819.down
 (joinBranch 0xf80e601f01fc78c80c80b80b80700700300 0xf80e601f01fc7bcbfcdfbefbf777b7fd3fe 7 1 (by decide) (by decide)
 block_36821.down
 (joinBranch 0xf80e601f01fc78c80c80b80b80700700300 0xf80e601f01fc79cbfcdfbefbf777b77d3fe 7 0 (by decide) (by decide)
 block_36823.down
 (joinBranch 0xf80e601f01fc78c80c80b80b80700700300 0xf80e601f01fc78cbfcdfbefbf777b77d37e 4 6 (by decide) (by decide)
 block_36825.down
 block_37516.down))))
 (joinBranch 0xf80e601f01fc70c80c80b80b00700700300 0xf80e601f01fc77cbfcdfbefb777fb7fd3fe 7 2 (by decide) (by decide)
 block_38441.down
 block_39290.down))
 block_39953.down)
 block_41135.down)
 block_41178.down)
 block_41181.down)
 block_41182.down)
 block_41183.down)
 block_41184.down)
 block_41185.down))))
 block_41186.down)
 block_41187.down)
 block_41188.down)
 block_41189.down)
 block_41190.down)))))
 block_41191.down)
 block_41194.down)))
 (joinBranch 0xf80c0000000c00c00800800800000000000 0xf80df0ff0fff7ffbfbdffefff77fb7fd7fe 4 10 (by decide) (by decide)
 block_41198.down
 (joinBranch 0xf80c0000000c00c00800800800000000000 0xf80cf0ff0fff7ffbfbdfbefff77fb7fd7fe 3 10 (by decide) (by decide)
 block_41200.down
 (joinBranch 0xf80c0000000c00c00800800800000000000 0xf80c70ff0fff7ffbfbdfbefbf77fb7fd7fe 2 10 (by decide) (by decide)
 (joinBranch 0xf80c4000000c00c00800800800400000000 0xf80c70ff0fff7ffbfbdfbefbf77fb7fd7fe 1 10 (by decide) (by decide)
 (joinBranch 0xf80c6000000c00c00800800800400400000 0xf80c70ff0fff7ffbfbdfbefbf77fb7fd7fe 0 10 (by decide) (by decide)
 (joinBranch 0xf80c7000000c00c00800800800400400400 0xf80c70ff0fff7ffbfbdfbefbf77fb7fd7fe 7 9 (by decide) (by decide)
 block_41205.down
 block_42446.down)
 block_42745.down)
 block_42746.down)
 block_42747.down))))
 block_42748.down)
 block_42755.down))))
 block_42762.down)
 block_42769.down)
 block_42776.down)
 block_42783.down)
 block_42790.down)))))))

end Twelve19
end
end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro h n A r
  by_cases hn : ∃ c, IsInternal G c
  · exact Or.inl hn
  have g := eight_of_card G h
  obtain ⟨ord,cap,count,pivot,limit⟩ := r
  have z : OrderedLayers G A := ⟨⟨ord,cap⟩,cap 0 (by decide),count,pivot,limit⟩
  obtain ⟨U,T,x,y,u,_,_,j,_⟩ := starting_layers G g (by omega) hn z
  have ed : twice G A = 50 := by
    rcases z.count with bad | good
    · exact (Twelve19.finish G Twelve19.complete g hn n z.bounds j (by omega)).elim
    omega
  refine Or.inr ⟨ed,?_⟩
  let P := fun (S : Finset V) a b =>
    a ∉ S ∧ b ∉ S ∧ a ≠ b ∧ inside G S a = 5 ∧ inside G S b = 5
  by_cases pair : ∃ S : Finset V, Level G A S 1 ∧ ∃ a b, P S a b
  · obtain ⟨S,s,w⟩ := pair
    exact ⟨S,s.size,s.edges,Or.inr w⟩
  refine ⟨U,u.size,u.edges,Or.inl ?_⟩
  intro S lev a b w
  exact pair ⟨S,⟨lev.1,lev.2⟩,a,b,w⟩
