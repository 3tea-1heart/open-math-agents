import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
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

lemma cut_four (h : Eight G) (S : Finset V) (hs : S.card = 4) : 20 ≤ cut G S := by
  have a := degree_count G h S
  have b : twice G S ≤ S.card • (3:ℕ) := by
    apply sum_le_card_nsmul
    intro x hx
    have e : inside G S x = inside G (S.erase x) x := by
      conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
      simp [inside]
    rw [e, inside, sum_boole, Nat.cast_id]
    apply le_trans (card_filter_le _ _)
    rw [card_erase_of_mem hx, hs]
  rw [hs, smul_eq_mul] at b
  omega

lemma small_cut_internal (h : Eight G) (X : Finset V)
    (hX : 5 ≤ X.card) (hY : X.card ≤ Xᶜ.card)
    (hcut : cut G X ≤ 2 * X.card + 10) :
    ∃ part : V → Bool, IsInternal G part := by
  let Q := fun S : Finset V => 4 ≤ S.card ∧ cut G S ≤ 2 * S.card + 10
  apply stable_family G h (fun S => Q S ∧ Q Sᶜ)
  · refine ⟨X, ⟨by omega, hcut⟩, ?_⟩
    unfold Q
    rw [cut_symm]
    omega
  · intro S hs
    exact ⟨hs.2, by rw [compl_compl]; exact hs.1⟩
  · exact fun S hs => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hs.1.1)
  · intro S hs x hx hx'
    have e := cut_drop G h hx hx'
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hs
    have a' : 5 ≤ S.card := by
      by_contra! hc
      have := cut_four G h S (by omega)
      omega
    rw [cut_symm] at d
    unfold Q
    rw [cut_symm, card_compl, card_erase_of_mem hx]
    rw [card_compl] at c d
    omega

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

lemma small_set_cap (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part) (X : Finset V)
    (hX : 5 ≤ X.card) (hY : X.card ≤ Xᶜ.card) :
    twice G X + 12 ≤ 6 * X.card := by
  have hc : ¬ cut G X ≤ 2 * X.card + 10 := fun e =>
    hn (small_cut_internal G h X hX hY e)
  obtain ⟨k,hk⟩ := twice_even G X
  have := degree_count G h X
  omega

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

lemma extend_core_bound (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A : Finset V} (hm : Densest G A) :
    ∀ S : Finset V, Strong G S → S.card ≤ A.card →
      twice G S + 10 * (A.card - S.card) ≤ twice G A := by
  suffices aux : ∀ k : ℕ, ∀ S : Finset V, Strong G S → S.card + k = A.card →
      twice G S + 10*k ≤ twice G A by
    intro S hs hle
    exact aux _ S hs (by omega)
  intro k
  induction k with
  | zero =>
    intro S _ e
    simpa using hm S (by omega)
  | succ k ih =>
    intro S hs e
    have hw : Weak G Sᶜ := fun h' => hn (disjoint_cores G h hs h')
    have hb : Sᶜ.Nonempty := by
      have := card_le_univ A
      rw [← card_pos, card_compl]
      omega
    obtain ⟨x,hx,d⟩ := weak_point G hw hb
    have he := mem_compl.mp hx
    have hi := inside_add G h x S
    have h' := strong_mono G hs (subset_insert x S)
    have a := ih _ h' (by rw [card_insert_of_notMem he]; omega)
    rw [twice_insert G he] at a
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

lemma link_card {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : (links G S x).card = inside G S x := by
  rw [inside,sum_boole,Nat.cast_id]
  rfl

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

structure Peel (E P : Finset V) : Prop where
  sub : P ⊆ E
  cap : twice G E ≤ twice G (E \ P) + 6*P.card
  ends : ∀ w ∈ P, inside G (E \ P) w ≤ 3

lemma peel_exists {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset V} (w : Weak G E)
    (k : ℕ) (size : k ≤ E.card) : ∃ P, P.card = k ∧ Peel G E P := by
  induction k generalizing E with
  | zero =>
    refine ⟨∅,rfl,empty_subset _,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,dx⟩ := weak_point G w (card_pos.mp (by omega))
    have next : Weak G (E.erase x) := fun a => w (strong_mono G a (erase_subset _ _))
    obtain ⟨P,pc,p⟩ := ih next (by rw [card_erase_of_mem hx];omega)
    have nx : x ∉ P := fun a => notMem_erase x E (p.sub a)
    have sz := card_insert_of_notMem nx
    have eq : E \ insert x P = E.erase x \ P := by ext; simp;tauto
    have e := twice_insert G (notMem_erase x E)
    rw [insert_erase hx] at e
    have dd := inside_erase G hx x
    simp at dd
    refine ⟨insert x P,by omega,?_,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact hx
      · exact (mem_erase.mp (p.sub h')).2
    · rw [eq]
      have := p.cap
      omega
    · rw [eq]
      intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · exact le_trans (inside_mono G (show E.erase z \ P ⊆ E from
          fun _ a => (mem_erase.mp (mem_sdiff.mp a).1).2) z) (by omega)
      · exact p.ends _ h'
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma ten_uniform {V : Type} {P : Finset V} {f : V → ℕ} {n : ℕ} (h : ∀ x ∈ P, f x = n) :
    ∑ x ∈ P, f x = P.card*n := by
  rw [sum_congr rfl h,sum_const,smul_eq_mul]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def sees (w x : V) : ℕ := if G.Adj w x then 1 else 0

lemma sees_le {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (w x : V) : sees G w x ≤ 1 := by unfold sees;split <;> decide
lemma sees_one {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {w x : V} : sees G w x = 1 ↔ G.Adj w x := by simp [sees]
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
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

lemma level_core {A S : Finset V} (b : LevelBounds G A) {k : ℕ}
    (s : Level G A S (k+1)) (lim : k ≤ 3) : Core G S := by
  exact ⟨card_pos.mp (by rw [s.size];omega),fun x hx =>
    le_trans (by decide) (Level.strong_deg G b s lim _ hx)⟩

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

lemma leaf_unique {A H : Finset V} (b : LevelBounds G A) (s : Level G A H 3)
    {x y i : V} (xR : x ∈ roots G H) (yR : y ∈ roots G H)
    (ih : i ∈ H) (di : inside G H i = 6) (xi : G.Adj x i) (yi : G.Adj y i) :
    x = y := by
  by_contra xy
  exact level_indep G b (down_level G s xR) (by decide)
    (still_root G b s (by decide) xR yR xy)
    (light_root G (mem_filter.mp xR).1 ih di xi) yi
section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)

lemma add30 {X Y : Finset V} (d : Disjoint X Y) (v : V) :
    inside G (X ∪ Y) v = inside G X v + inside G Y v := by
  unfold inside
  rw [sum_union d]
end
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G} {A H D K : Finset V}
variable (G)

lemma deg30 {S : Finset V} {x : V} (xs : x ∈ S) : inside G S x < S.card := by
  have d := inside_erase G xs x
  simp at d
  have := inside_card G (S.erase x) x
  rw [card_erase_of_mem xs] at this
  have := card_pos.mpr (show S.Nonempty from ⟨x,xs⟩)
  omega
end
variable {G}
variable {x y z r : V}
end
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

    {H T : Finset V} {f : ℕ → V} {n : ℕ}
end
end Ring
namespace Ring
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

    {H T : Finset V} {f : ℕ → V} {n : ℕ}
variable [Fintype V]
end
end Ring
end
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}

structure Platform (A : Finset V) (τ : ℕ) : Prop where
  eight : Eight G
  bad : ¬ ∃ part : V → Bool, IsInternal G part
  b : LevelBounds G A
  n : Fintype.card V + 1 = 2*A.card
  ae : twice G A + 10 + 2*τ = 6*A.card
  ac : 11 ≤ A.card
  hi : A.card ≤ 29
  tau : τ ≤ 1
  strict : ∀ {K : Finset V}, A.card ≤ K.card + 5 → K.card < A.card →
    twice G K + 12 + 2*τ ≤ 6*K.card
  noTwin : ∀ {H : Finset V} {i j x y : V}, Level G A H 3 →
    i ∈ H → j ∈ H → x ∈ H → y ∈ H →
    inside G H i = 6 → inside G H j = 6 → inside G H x = 6 → inside G H y = 6 →
    G.Adj i j → G.Adj i x → G.Adj i y → G.Adj j x → G.Adj j y → x = y
end Orbit
namespace Orbit
variable {S A : Finset V} {τ : ℕ}

lemma Platform.headBound (p : Platform G A τ) (m : S.card ≤ A.card + 3) (co : Strong G S) :
    twice G S + 4*A.card + 10 + 2*τ ≤ 10*S.card := by
  by_cases h : S.card ≤ A.card
  · have hm : Densest G A := p.b.top 0 (by decide)
    have := extend_core_bound G p.eight p.bad hm S co h
    have := p.ae
    omega
  have := p.b.top (S.card-A.card) (by omega) S (by omega)
  have := p.ae
  omega
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}

structure Triad (U T : Finset V) : Prop where
  low : T ⊆ roots G U
  size : T.card = 3
  edge : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b
namespace Triad
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

    {T U : Finset V} {x : V}
lemma sub {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {U T : Finset V} (t : Triad G U T) : T ⊆ U := fun _ h => (mem_filter.mp (t.low h)).1
lemma deg (t : Triad G U T) (hx : x ∈ T) : inside G T x = 2 := by
  have l : links G T x = T.erase x := by
    ext z
    exact ⟨fun h => mem_erase.mpr ⟨(mem_filter.mp h).2.ne.symm,(mem_filter.mp h).1⟩,
      fun h => mem_filter.mpr ⟨(mem_erase.mp h).2,
        t.edge _ hx _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩⟩
  rw [← link_card,l,card_erase_of_mem hx,t.size]
lemma mass (t : Triad G U T) : twice G T = 6 := by
  have v : across G T T = T.card * 2 := ten_uniform (fun _ h => t.deg h)
  rw [t.size] at v
  exact v
lemma total {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {U T : Finset V} (t : Triad G U T) : across G T U = 15 := by
  have v : across G T U = T.card*5 := ten_uniform (fun _ h => (mem_filter.mp (t.low h)).2)
  rw [t.size] at v
  exact v
end Triad
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {i j : V} {S K J : Finset V}

structure Hinge (A H S : Finset V) (τ : ℕ) : Prop where
  p : Platform G A τ
  s : Level G A H 3
  sub : S ⊆ H
  size : S.card = 7
  dual : Level G A (H \ S)ᶜ 3
namespace Hinge
variable {G}

lemma rev (d : Hinge G A H S τ) : Hinge G A (H \ S)ᶜ S τ := by
  have e : ((H \ S)ᶜ : Finset V) \ S = Hᶜ := by
    ext z
    have u : z ∈ S → z ∈ H := fun h => d.sub h
    simp
    tauto
  refine ⟨d.p,d.dual,?_,d.size,?_⟩
  · intro z h
    exact mem_compl.mpr fun a => (mem_sdiff.mp a).2 h
  rw [e,compl_compl]
  exact d.s

lemma degree (d : Hinge G A H S τ) (z : V) :
    inside G H z + inside G (H \ S)ᶜ z = 8 + inside G S z := by
  have := inside_split G d.sub z
  have := inside_add G d.p.eight z (H \ S)
  omega

lemma mass (d : Hinge G A H S τ) : twice G (H \ S) + 12 + 2*τ = 6 * (H \ S).card := by
  have := degree_count G d.p.eight (H \ S)
  have q := degree_count G d.p.eight (H \ S)ᶜ
  rw [cut_symm] at q
  have := d.dual.size
  have := d.dual.edges
  have := d.p.n
  have := d.p.ae
  have := d.s.size
  have := d.size
  have := card_sdiff_of_subset d.sub
  have := d.p.ac
  omega

lemma weak (d : Hinge G A H S τ) : Weak G (H \ S) := by
  have k := strong_weak G d.p.eight d.p.bad (level_core G d.p.b d.dual (by decide))
  rwa [compl_compl] at k
end Hinge
end Orbit
namespace Orbit
variable {τ : ℕ}
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {S K R Q B : Finset V} {d : ℕ}

structure Shelf (A H K R : Finset V) (τ d : ℕ) : Prop where
  p : Platform G A τ
  s : Level G A H 3
  sub : K ⊆ H
  rest : R = H \ K
  weak : Weak G R
  mass : twice G R + 12 + 2*d = 6*R.card
  one : d ≤ τ
  low : 3 ≤ R.card

lemma Hinge.shelf {G : SimpleGraph V} [DecidableRel G.Adj] (g : Hinge G A H S τ) :
    Shelf G A H S (H \ S) τ τ := by
  have := g.p.ac
  have := g.s.size
  have := g.size
  have := card_sdiff_of_subset g.sub
  exact ⟨g.p,g.s,g.sub,rfl,g.weak,g.mass,le_rfl,by omega⟩
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {τ : ℕ} {K S J P Q B : Finset V} {i j : V}
namespace Platform
variable {G}

lemma seven (p : Platform G A τ) (s : Level G A H 3) (sub : S ⊆ H) (size : S.card = 7)
    (val : 2*across G S H + 14 ≤ 70 + twice G S) : Hinge G A H S τ := by
  have := p.ac
  have := p.n
  have := s.size
  have := s.edges
  have := twice_diff G sub
  have := card_sdiff_of_subset sub
  have c : (H \ S)ᶜ.card = A.card+3 := by rw [card_compl];omega
  have := p.b.top 3 (by decide) _ c
  have := degree_count G p.eight (H \ S)
  have q := degree_count G p.eight (H \ S)ᶜ
  rw [cut_symm] at q
  exact ⟨p,s,sub,size,c,by omega⟩
end Platform
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit
variable {A H F C U T D : Finset V} {x y z w u v a b c t : V}
variable {τ : ℕ} {K S J P Q B : Finset V} {i j : V}
variable {R : Finset V} {jloss : ℕ}

def Depth (τ jloss r : ℕ) : Prop :=
  (3 ≤ r ∧ jloss ≤ τ) ∨ (r = 2 ∧ 1 ≤ jloss ∧ jloss ≤ τ+1) ∨
  (r = 1 ∧ jloss = τ+3) ∨ (r = 0 ∧ jloss = τ+6)

structure Front (A H K R : Finset V) (τ jloss : ℕ) : Prop where
  p : Platform G A τ
  s : Level G A H 3
  sub : K ⊆ H
  rest : R = H \ K
  weak : Weak G R
  mass : twice G R + 12 + 2*τ = 6*R.card + 2*jloss
  depth : Depth τ jloss R.card
  low : 7 ≤ K.card

lemma Hinge.start {G : SimpleGraph V} [DecidableRel G.Adj] (d : Hinge G A H S τ) :
    Front G A H S (H \ S) τ 0 :=
  ⟨d.p,d.s,d.sub,rfl,d.weak,d.mass,Or.inl ⟨d.shelf.low,Nat.zero_le _⟩,d.size.ge⟩
namespace Front
variable {G}

lemma order (d : Front G A H K R τ jloss) : R.card+K.card=A.card+3 := by
  rw [d.rest,card_sdiff_add_card_eq_card d.sub,d.s.size]

lemma info (d : Front G A H K R τ jloss) : twice G K + 6*K.card + 14 = 2*across G K H + 2*jloss := by
  have p := twice_diff G d.sub
  rw [← d.rest] at p
  have := d.order
  have := d.mass
  have := d.s.edges
  have := d.p.ae
  omega

lemma degree (d : Front G A H K R τ jloss) (y : V) : inside G H y = inside G R y + inside G K y := by
  rw [d.rest,← inside_split G d.sub]

lemma advance (d : Front G A H K R τ jloss) (xr : x ∈ R) (l : inside G R x ≤ 3) :
    Front G A H (insert x K) (R.erase x) τ (jloss + (3-inside G R x)) := by
  have w : Weak G (R.erase x) := fun a => d.weak (strong_mono G a (erase_subset _ _))
  obtain ⟨a,b⟩ := delete_data G xr
  have c := d.mass
  have e := d.low
  refine ⟨d.p,d.s,?_,?_,w,by omega,?_,e.trans (card_le_card (subset_insert _ _))⟩
  · rw [d.rest] at xr
    exact insert_subset (mem_sdiff.mp xr).1 d.sub
  · rw [d.rest]
    ext
    simp
    tauto
  have := deg30 G xr
  by_cases h : 3 ≤ (R.erase x).card
  · have := weak_cap G _ w h
    exact Or.inl ⟨h,by omega⟩
  have cap := twice_cap G (R.erase x)
  rcases (show (R.erase x).card = 2 ∨ (R.erase x).card = 1 ∨ (R.erase x).card = 0 by omega) with r|r|r
  · rw [r] at cap
    exact Or.inr (Or.inl ⟨r,by omega,by omega⟩)
  · rw [r] at cap
    exact Or.inr (Or.inr (Or.inl ⟨r,by omega⟩))
  rw [r] at cap
  exact Or.inr (Or.inr (Or.inr ⟨r,by omega⟩))
end Front
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

/-- One level of a decision tree laid out in left-to-right leaf order.
A lane with neither bit set need not test a variable at this level. -/
structure Column (α : Type) where
  name : α
  lo : Nat
  hi : Nat

structure Check where
  lo : Nat
  hi : Nat
  bad : Nat
variable {α : Type} (diff : α → Nat) (val : α → Nat → Bool)

def change (z : Nat) := z ^^^ (z >>> 1)

def fold : List (Column α) → Check
  | [] => ⟨0,0,0⟩
  | c :: cs =>
    let t := fold cs
    let pivot := c.lo &&& (c.hi >>> 1)
    let changed := diff c.name ||| change c.lo ||| change c.hi
    ⟨c.lo ||| t.lo, c.hi ||| t.hi,
      ((changed ||| t.bad) ^^^ pivot) ||| (pivot &&& ((t.lo ||| (t.hi >>> 1)) ||| diff c.name))⟩

/-- The path misses to the left, matches, or misses to the right. -/
def side (i : Nat) : List (Column α) → Nat
  | [] => 1
  | c :: cs =>
    if val c.name i then
      if c.lo.testBit i then 0 else side i cs
    else
      if c.hi.testBit i then 2 else side i cs

theorem no_left (i : Nat) (cs : List (Column α))
    (h : (fold diff cs).lo.testBit i = false) : side val i cs ≠ 0 := by
  induction cs with
  | nil => simp [side]
  | cons c cs ih =>
    simp only [fold,Nat.testBit_or,Bool.or_eq_false_iff] at h
    rw [side]
    rw [h.1]
    split <;> split <;> first | contradiction | exact ih h.2 | decide

theorem no_right (i : Nat) (cs : List (Column α))
    (h : (fold diff cs).hi.testBit i = false) : side val i cs ≠ 2 := by
  induction cs with
  | nil => simp [side]
  | cons c cs ih =>
    simp only [fold,Nat.testBit_or,Bool.or_eq_false_iff] at h
    rw [side]
    rw [h.1]
    split <;> split <;> first | contradiction | exact ih h.2 | decide

theorem adjacent
    (st : ∀ a i, (diff a).testBit i = false → val a i = val a (i+1))
    (i : Nat) (cs : List (Column α)) (h : (fold diff cs).bad.testBit i = false)
    (l : side val i cs = 0) : side val (i+1) cs ≠ 2 := by
  induction cs with
  | nil => simp [side] at l
  | cons c cs ih =>
    simp only [fold,change,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      Nat.testBit_shiftRight,Nat.add_comm 1 i,Bool.or_eq_false_iff] at h
    by_cases q : c.lo.testBit i = true ∧ c.hi.testBit (i+1) = true
    · have hh := h.2
      simp [q.1,q.2] at hh
      have a := no_left diff val i cs hh.1.1
      have b := no_right diff val (i+1) cs hh.1.2
      have s := st c.name i hh.2
      rw [side,s] at l
      rw [side]
      split at l
      · rename_i v
        rw [if_pos v]
        split <;> first | exact b | decide
      · split at l <;> contradiction
    · have d := h.1
      have np : (c.lo.testBit i && c.hi.testBit (i+1)) = false := by simpa using q
      rw [np] at d
      simp at d
      have s := st c.name i d.1.1.1
      rw [side] at l ⊢
      rw [s,d.1.1.2,d.1.2] at l
      cases z : val c.name (i+1) <;> simp only [z,Bool.false_eq_true,if_false,if_true] at l ⊢
      · cases j : c.hi.testBit (i+1) <;> simp [j] at l ⊢
        exact ih d.2 l
      · cases j : c.lo.testBit (i+1) <;> simp [j] at l ⊢
        exact ih d.2 l

theorem alternatives (i : Nat) (cs : List (Column α)) :
    side val i cs = 0 ∨ side val i cs = 1 ∨ side val i cs = 2 := by
  induction cs with
  | nil => simp [side]
  | cons c cs ih =>
    rw [side]
    split <;> split <;> first | exact ih | decide

theorem covered {i : Nat} {cs : List (Column α)} (hit : side val i cs = 1)
    {c : Column α} (mem : c ∈ cs) :
    (c.lo.testBit i = true → val c.name i = false) ∧
    (c.hi.testBit i = true → val c.name i = true) := by
  induction cs with
  | nil => simp at mem
  | cons b bs ih =>
    rw [side] at hit
    rcases List.mem_cons.mp mem with same|tail
    · subst c
      cases a : val b.name i <;> simp [a] at hit ⊢
      · split at hit <;> simp_all
      · split at hit <;> simp_all
    · apply ih _ tail
      split at hit <;> split at hit <;> first | contradiction | exact hit
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

def pack (xs : List Nat) := xs.foldr (fun x q => x ||| (q <<< 2048)) 0
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

abbrev Planes := List Nat

def digit (i v : Nat) := (v.testBit i).toNat

def value (i : Nat) : Planes → Nat
  | [] => 0
  | a :: as => digit i a + 2 * value i as

def adder : Planes → Planes → Nat → Planes
  | a :: as, b :: bs, c =>
    let z := a ^^^ b
    (z ^^^ c) :: adder as bs ((a &&& b) ||| (z &&& c))
  | _,_,_ => []

theorem digit_sum (i a b c : Nat) :
    digit i (a ^^^ b ^^^ c) +
      2 * digit i ((a &&& b) ||| ((a ^^^ b) &&& c)) =
    digit i a + digit i b + digit i c := by
  simp only [digit,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

theorem adder_length (as bs : Planes) (c : Nat) (l : as.length = bs.length) :
    (adder as bs c).length = as.length := by
  induction as generalizing bs c with
  | nil => simp [adder]
  | cons a as ih =>
    cases bs with
    | nil => simp at l
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      simp only [adder,List.length_cons,ih bs _ l]

theorem adder_value (i : Nat) (as bs : Planes) (c : Nat)
    (l : as.length = bs.length)
    (bound : value i as + value i bs + digit i c < 2^as.length) :
    value i (adder as bs c) = value i as + value i bs + digit i c := by
  induction as generalizing bs c with
  | nil =>
    cases bs <;> simp [value,adder] at l bound ⊢
    omega
  | cons a as ih =>
    cases bs with
    | nil => simp at l
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      simp only [value,List.length_cons,Nat.pow_succ] at bound
      have eq := digit_sum i a b c
      simp only [adder,value]
      rw [ih bs _ l (by omega)]
      omega

def emptyWord (k : Nat) : Planes := List.replicate k 0

theorem empty_value (i k : Nat) : value i (emptyWord k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [emptyWord,List.replicate_succ,value,digit,Nat.zero_testBit,
      Bool.toNat_false,Nat.zero_add]
    rw [show value i (List.replicate k 0) = 0 from ih,Nat.mul_zero]

def addAll (k : Nat) : List Planes → Planes
  | [] => emptyWord k
  | x :: xs => adder x (addAll k xs) 0

theorem addAll_length {k : Nat} {xs : List Planes} (l : ∀ x ∈ xs, x.length = k) :
    (addAll k xs).length = k := by
  induction xs with
  | nil => simp [addAll,emptyWord]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at l
    rw [addAll,adder_length _ _ _ (l.1.trans (ih l.2).symm),l.1]

theorem addAll_value (i : Nat) {k : Nat} {xs : List Planes} (l : ∀ x ∈ xs, x.length = k)
    (bound : (xs.map (value i)).sum < 2^k) :
    value i (addAll k xs) = (xs.map (value i)).sum := by
  induction xs with
  | nil => simp [addAll,empty_value]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at l
    simp only [List.map_cons,List.sum_cons] at bound ⊢
    have eq := ih l.2 (by omega)
    have z : digit i 0 = 0 := by simp [digit]
    rw [addAll,adder_value _ _ _ _ (l.1.trans (addAll_length l.2).symm)
      (by rw [eq,z,Nat.add_zero,l.1]; exact bound),eq,z,Nat.add_zero]

def planeLT : Planes → Planes → Nat → Nat
  | a :: as, b :: bs, c =>
      planeLT as bs ((b ^^^ (a &&& b)) ||| (c ^^^ (c &&& (a ^^^ b))))
  | _,_,c => c

theorem planeLT_correct (i : Nat) (as bs : Planes) (c : Nat)
    (l : as.length = bs.length) :
    (planeLT as bs c).testBit i = true ↔ value i as < value i bs + digit i c := by
  induction as generalizing bs c with
  | nil =>
    cases bs <;> simp [value,planeLT,digit] at l ⊢
    cases c.testBit i <;> decide
  | cons a as ih =>
    cases bs with
    | nil => simp at l
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [planeLT,ih bs _ l]
      simp only [value,digit,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;>
        simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_and,Bool.true_and,
          Bool.false_or,Bool.true_or,Bool.false_xor,Bool.true_xor,Bool.not_false,
          Bool.not_true] <;> omega

def oneBit (k v : Nat) : Planes := v :: emptyWord k

theorem oneBit_length (k v : Nat) : (oneBit k v).length = k + 1 := by
  simp [oneBit,emptyWord]

theorem oneBit_value (i k v : Nat) : value i (oneBit k v) = digit i v := by
  simp [oneBit,value,empty_value]

def counter (k : Nat) (xs : List Nat) := addAll (k+1) (xs.map (oneBit k))

theorem counter_length (k : Nat) (xs : List Nat) :
    (counter k xs).length = k+1 := by
  exact addAll_length (by simp [oneBit_length])

theorem counter_value (i k : Nat) (xs : List Nat)
    (bound : (xs.map (digit i)).sum < 2^(k+1)) :
    value i (counter k xs) = (xs.map (digit i)).sum := by
  unfold counter
  rw [addAll_value i (by simp [oneBit_length])]
  · simp [List.map_map,Function.comp_def,oneBit_value]
  · simpa [List.map_map,Function.comp_def,oneBit_value] using bound

def literal : Nat → Nat → Nat → Planes
  | 0,_,_ => []
  | k+1,u,v => (if v%2=1 then u else 0) :: literal k u (v/2)

theorem literal_length (k u v : Nat) : (literal k u v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [literal,ih]

theorem literal_value {i u : Nat} (hi : u.testBit i = true)
    (k v : Nat) (bound : v < 2^k) :
    value i (literal k u v) = v := by
  induction k generalizing v with
  | zero => simp [literal,value];omega
  | succ k ih =>
    rw [Nat.pow_succ] at bound
    rw [literal,value,ih _ (by omega)]
    split <;> simp only [digit,hi,Nat.zero_testBit,Bool.toNat_true,Bool.toNat_false] <;> omega
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

def holds (i m : Nat) : Prop := m.testBit i = true

def inv (u m : Nat) := u ^^^ m

def minus (m n : Nat) := m ^^^ (m &&& n)

def anyN : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => anyN n f ||| f n

def allN (u n : Nat) (f : Nat → Nat) := inv u (anyN n (fun j => inv u (f j)))

def mass (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem mass_zero (f : Nat → Nat) : mass 0 f = 0 := rfl

theorem mass_step (n : Nat) (f : Nat → Nat) : mass (n+1) f = mass n f + f n := by
  simp [mass,List.range_succ]

theorem mass_mono {n : Nat} {f g : Nat → Nat} (le : ∀ j < n, f j ≤ g j) :
    mass n f ≤ mass n g := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_step,mass_step]
    exact Nat.add_le_add (ih (fun j h => le j (Nat.lt_succ_of_lt h))) (le n (Nat.lt_succ_self n))

theorem mass_congr {n : Nat} {f g : Nat → Nat} (eq : ∀ j < n, f j = g j) :
    mass n f = mass n g := by
  exact Nat.le_antisymm (mass_mono fun j h => by rw [eq j h]) (mass_mono fun j h => by rw [eq j h])

theorem mass_le {n k : Nat} {f : Nat → Nat} (le : ∀ j < n, f j ≤ k) :
    mass n f ≤ n*k := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_step,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j h => le j (Nat.lt_succ_of_lt h))) (le n (Nat.lt_succ_self n))

theorem digit_le (i x : Nat) : digit i x ≤ 1 := by
  unfold digit
  cases x.testBit i <;> decide

theorem holds_digit (i x : Nat) : holds i x ↔ digit i x = 1 := by
  unfold holds digit
  cases x.testBit i <;> decide

theorem holds_or (i a b : Nat) : holds i (a ||| b) ↔ holds i a ∨ holds i b := by
  simp [holds,Nat.testBit_or]

theorem holds_and (i a b : Nat) : holds i (a &&& b) ↔ holds i a ∧ holds i b := by
  simp [holds,Nat.testBit_and]

theorem holds_minus (i a b : Nat) : holds i (minus a b) ↔ holds i a ∧ ¬holds i b := by
  unfold holds minus
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide
variable {i u : Nat}

theorem holds_inv (h : holds i u) (a : Nat) : holds i (inv u a) ↔ ¬ holds i a := by
  unfold holds at *
  rw [inv,Nat.testBit_xor,h]
  cases a.testBit i <;> decide

theorem holds_any (i n : Nat) (f : Nat → Nat) :
    holds i (anyN n f) ↔ ∃ j < n, holds i (f j) := by
  induction n with
  | zero => simp [holds,anyN]
  | succ n ih =>
    rw [anyN,holds_or,ih]
    constructor
    · rintro (⟨j,h,hj⟩|h)
      · exact ⟨j,Nat.lt_succ_of_lt h,hj⟩
      · exact ⟨n,Nat.lt_succ_self n,h⟩
    rintro ⟨j,h,hj⟩
    by_cases e : j=n
    · subst j; exact Or.inr hj
    · exact Or.inl ⟨j,by omega,hj⟩

theorem holds_all (h : holds i u) (n : Nat) (f : Nat → Nat) :
    holds i (allN u n f) ↔ ∀ j < n, holds i (f j) := by
  simp only [allN,holds_inv h,holds_any]
  constructor
  · intro a j b
    exact Classical.byContradiction (fun nh => a ⟨j,b,nh⟩)
  · rintro a ⟨j,b,nh⟩
    exact nh (a j b)

def below (a b : Planes) := planeLT a b 0

theorem holds_below (i : Nat) {a b : Planes} (l : a.length = b.length) :
    holds i (below a b) ↔ value i a < value i b := by
  unfold holds below
  rw [planeLT_correct i _ _ _ l]
  simp [digit]
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

theorem mass_strict {n : Nat} {f g : Nat → Nat} (le : ∀ j < n, f j ≤ g j)
    {x : Nat} (lt : x < n) (hx : f x < g x) : mass n f < mass n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    have le' : ∀ j < n, f j ≤ g j := fun j h => le j (Nat.lt_succ_of_lt h)
    have a := le n (Nat.lt_succ_self _)
    rw [mass_step,mass_step]
    by_cases q : x=n
    · subst x
      have := mass_mono le'
      omega
    · have := ih le' (by omega)
      omega

theorem mass_exact {n : Nat} {f g : Nat → Nat} (le : ∀ j < n, f j ≤ g j)
    (rev : mass n g ≤ mass n f) {x : Nat} (lt : x < n) : f x = g x := by
  have a := le x lt
  by_cases q : f x = g x
  · exact q
  · have := mass_strict le lt (by omega)
    omega

abbrev Matrix := Nat → Nat → Nat

theorem digit_or (i a b : Nat) : digit i (a ||| b) = max (digit i a) (digit i b) := by
  unfold digit
  rw [Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem digit_and (i a b : Nat) : digit i (a &&& b) = min (digit i a) (digit i b) := by
  unfold digit
  rw [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

abbrev Tape := List (Column Nat)

def readCol (f : Column Nat → Nat) (j : Nat) : Tape → Nat
  | [] => 0
  | c :: cs => if j = c.name then f c else readCol f j cs

def Meets (v : Nat → Bool) (i : Nat) (cs : Tape) : Prop :=
  ∀ c ∈ cs, (c.lo.testBit i = true → v c.name = false) ∧
    (c.hi.testBit i = true → v c.name = true)
variable {i u : Nat} {v : Nat → Bool} {cs : Tape}

theorem Meets.low (m : Meets v i cs) (j : Nat) :
    digit i (readCol Column.hi j cs) ≤ (v j).toNat := by
  induction cs with
  | nil => simp [readCol,digit]
  | cons c cs ih =>
    simp only [Meets,List.forall_mem_cons] at m
    rw [readCol]
    split
    · subst j
      by_cases a : c.hi.testBit i = true
      · simp [digit,a,m.1.2 a]
      · simp [digit,show c.hi.testBit i = false by simpa using a]
    · exact ih m.2

theorem Meets.high (m : Meets v i cs) (live : holds i u) (j : Nat) :
    (v j).toNat ≤ digit i (inv u (readCol Column.lo j cs)) := by
  have hu : u.testBit i = true := live
  induction cs with
  | nil => cases v j <;> simp [readCol,digit,inv,hu]
  | cons c cs ih =>
    simp only [Meets,List.forall_mem_cons] at m
    rw [readCol]
    split
    · subst j
      by_cases a : c.lo.testBit i = true
      · simp [m.1.1 a]
      · have af : c.lo.testBit i = false := by simpa using a
        cases v c.name <;> simp [digit,inv,Nat.testBit_xor,hu,af]
    · exact ih m.2
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

instance holdsDecidable (i m : Nat) : Decidable (holds i m) := inferInstanceAs (Decidable (m.testBit i = true))

def pad (k : Nat) (a : Planes) := a ++ emptyWord k

theorem pad_value (i k : Nat) (a : Planes) : value i (pad k a) = value i a := by
  induction a with
  | nil => exact empty_value i k
  | cons x xs ih =>
    unfold pad at *
    rw [List.cons_append,value,value,ih]

def hide (m : Nat) (a : Planes) := a.map (fun y => m &&& y)

theorem hide_value (i m : Nat) (a : Planes) :
    value i (hide m a) = if holds i m then value i a else 0 := by
  induction a with
  | nil => simp [hide,value]
  | cons x xs ih =>
    unfold hide at *
    rw [List.map_cons,value,value,ih]
    by_cases h : holds i m
    · simp only [if_pos h]
      simp [digit,Nat.testBit_and,show m.testBit i = true from h]
    · simp only [if_neg h]
      have a : m.testBit i = false := by simpa [holds] using h
      simp [digit,Nat.testBit_and,a]

def chooseDigit (m y z : Nat) := (m &&& y) ||| minus z m

theorem chooseDigit_value (i m y z : Nat) :
    digit i (chooseDigit m y z) = if holds i m then digit i y else digit i z := by
  unfold chooseDigit minus digit
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and]
  by_cases h : holds i m
  · rw [if_pos h,show m.testBit i = true from h]
    cases y.testBit i <;> cases z.testBit i <;> decide
  · rw [if_neg h,show m.testBit i = false by simpa [holds] using h]
    cases y.testBit i <;> cases z.testBit i <;> decide

def mux (m : Nat) : Planes → Planes → Planes
  | x :: xs,y :: ys => chooseDigit m x y :: mux m xs ys
  | _,_ => []

theorem mux_length (m : Nat) (a b : Planes) (l : a.length = b.length) :
    (mux m a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at l
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      simp [mux,ih ys l]

theorem mux_value (i m : Nat) (a b : Planes) (l : a.length = b.length) :
    value i (mux m a b) = if holds i m then value i a else value i b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [mux,value] at l ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at l
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [mux,value,value,value,chooseDigit_value,ih ys l]
      split <;> rfl
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

abbrev Mask := Nat → Nat

def marks (i : Nat) (S : Mask) (x : Nat) := digit i (S x)

def insideRow (n : Nat) (C : Mask) (A : Matrix) (x : Nat) :=
  mass n (fun y => C y * A x y)

def doubleMass (n : Nat) (C : Mask) (A : Matrix) :=
  mass n (fun x => C x * insideRow n C A x)

def Degree (m : Nat) (A : Matrix) (x : Nat) := mass m (A x)
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
namespace LaneCover

def digits : Nat → Mask → Nat
  | 0,_ => 0
  | k+1,f => digits k f + 2^k * f k

theorem digits_lt (n : Nat) (f : Mask) (b : ∀ j < n, f j ≤ 1) : digits n f < 2^n := by
  induction n with
  | zero => simp [digits]
  | succ k ih =>
    have l := ih (fun j h => b j (Nat.lt_succ_of_lt h))
    have h := b k (Nat.lt_succ_self k)
    rw [digits,Nat.pow_succ]
    rcases Nat.eq_zero_or_pos (f k) with e|e
    · rw [e,Nat.mul_zero]; omega
    · rw [show f k = 1 by omega,Nat.mul_one]; omega

theorem digits_mono {n : Nat} {f g : Mask} (le : ∀ j < n, f j ≤ g j) :
    digits n f ≤ digits n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [digits,digits]
    exact Nat.add_le_add (ih (fun j h => le j (Nat.lt_succ_of_lt h)))
      (Nat.mul_le_mul_left _ (le k (Nat.lt_succ_self k)))

def compareGate (a b : Nat) (tail : Nat) :=
  minus b a ||| minus tail (a ^^^ b)

def lexGate : Nat → Mask → Mask → Nat → Nat
  | 0,_,_,flag => flag
  | n+1,a,b,flag => compareGate (a n) (b n) (lexGate n a b flag)

theorem compareGate_true (i a b flag : Nat) :
    holds i (compareGate a b flag) ↔
      digit i a < digit i b ∨ (digit i a = digit i b ∧ holds i flag) := by
  simp only [compareGate,minus,digit,holds,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> cases flag.testBit i <;> decide

theorem lexGate_true (i n : Nat) (a b : Mask) (flag : Nat)
    (h : holds i (lexGate n a b flag)) :
    digits n (marks i a) < digits n (marks i b) ∨
    (digits n (marks i a) = digits n (marks i b) ∧ holds i flag) := by
  induction n with
  | zero => exact Or.inr ⟨rfl,h⟩
  | succ n ih =>
    rw [lexGate,compareGate_true] at h
    rw [digits,digits]
    rcases h with lt|⟨eq,q⟩
    · have o : marks i a n = 0 := by
        have := digit_le i (b n)
        unfold marks; omega
      have u : marks i b n = 1 := by
        have := digit_le i (b n)
        unfold marks; omega
      rw [o,u,Nat.mul_zero,Nat.mul_one]
      have := digits_lt n (marks i a) (fun j _ => digit_le _ _)
      omega
    · have e : marks i a n = marks i b n := eq
      rw [e]
      rcases ih q with f|⟨f,g⟩
      · left;omega
      · exact Or.inr ⟨congrArg (fun z => z+2^n * marks i b n) f,g⟩
end LaneCover
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

/-- Carry a set of live lanes and the bit planes of their adjacency matrices. -/
structure Batch where
  active : Nat
  data : Matrix

structure Carries (n : Nat) (A : Matrix) (b : Batch) (i : Nat) : Prop where
  live : holds i b.active
  same : ∀ x < n, ∀ y < n, digit i (b.data x y) = A x y

structure Route where
  up : Bool
  step : Nat
  select : Nat

def Route.move (r : Route) (p : Nat) :=
  let q := p &&& r.select
  if r.up then q <<< r.step else q >>> r.step

def Route.send (r : Route) (p : Nat) := minus p r.select ||| r.move p

def Route.clean (r : Route) (p : Nat) :=
  (r.select &&& p == r.select) && (minus p r.select &&& r.move p == 0) &&
    (r.up || (r.select >>> r.step <<< r.step == r.select))

def Route.apply (r : Route) (b : Batch) : Batch :=
  ⟨r.send b.active, fun x y => r.send (b.data x y &&& b.active)⟩

def Route.index (r : Route) (i : Nat) :=
  if r.select.testBit i then (if r.up then i+r.step else i-r.step) else i
variable {n i : Nat} {A : Matrix} {b : Batch} {r : Route}

theorem Route.move_mono (r : Route) (a p : Nat) (i : Nat) (hit : holds i (r.move (a &&& p))) :
    holds i (r.move p) := by
  unfold move holds at *
  split at * <;> simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_and,
    Bool.and_eq_true] at * <;> grind

theorem Route.chosen (h : r.clean b.active = true) (m : r.select.testBit i = true) (p : Nat) :
    holds (r.index i) (r.move p) ↔ holds i p := by
  unfold move index holds
  rw [if_pos m]
  cases e : r.up
  · have le : r.step ≤ i := by
      simp only [clean,e,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at h
      have z := congrArg (fun q : Nat => q.testBit i) h.2
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,m] at z
      exact z.1
    simp [Nat.testBit_shiftRight,Nat.testBit_and,m,Nat.add_sub_of_le le]
  · simp [Nat.testBit_shiftLeft,Nat.testBit_and,m]

theorem Route.send_bit (h : r.clean b.active = true) (live : holds i b.active) (a : Nat) :
    holds (r.index i) (r.send (a &&& b.active)) ↔ holds i a := by
  have c := h
  simp only [clean,Bool.and_eq_true,beq_iff_eq] at c
  have dis (j : Nat) (l : holds j (minus b.active r.select)) (k : holds j (r.move b.active)) : False := by
    have w := (holds_and _ _ _).mpr ⟨l,k⟩
    rw [c.1.2] at w
    simp [holds] at w
  rw [send,holds_or,holds_minus,holds_and]
  by_cases m : r.select.testBit i = true
  · have e := (chosen h m b.active).mpr live
    rw [chosen h m,holds_and]
    exact ⟨fun d => d.elim (fun l => (dis _ ((holds_minus _ _ _).mpr ⟨l.1.2,l.2⟩) e).elim)
      And.left,fun d => Or.inr ⟨d,live⟩⟩
  · have ns : ¬ holds i r.select := m
    rw [show r.index i = i from if_neg m]
    exact ⟨fun d => d.elim (fun l => l.1.1) (fun e =>
      (dis _ ((holds_minus _ _ _).mpr ⟨live,ns⟩) (r.move_mono _ _ _ e)).elim),
      fun d => Or.inl ⟨⟨d,live⟩,ns⟩⟩

theorem Carries.route (g : Carries n A b i) (h : r.clean b.active = true) :
    Carries n A (r.apply b) (r.index i) := by
  constructor
  · have e := (Route.send_bit h g.live b.active).mpr g.live
    simpa [Route.apply] using e
  · intro x hx y hy
    rw [← g.same x hx y hy]
    have w := Route.send_bit h g.live (b.data x y)
    rw [holds_digit,holds_digit] at w
    simp only [Route.apply]
    have := digit_le i (b.data x y)
    have := digit_le (r.index i) (r.send (b.data x y &&& b.active))
    omega

def follow : List Route → Batch → Batch
  | [],w => w
  | a::as,w => follow as (a.apply w)

def safe : List Route → Nat → Bool
  | [],_ => true
  | a::as,p => a.clean p && safe as (a.send p)

theorem Carries.follow (g : Carries n A b i) {rs : List Route} (c : safe rs b.active = true) :
    ∃ j, Carries n A (LaneCover.follow rs b) j := by
  induction rs generalizing b i with
  | nil => exact ⟨i,g⟩
  | cons r rs ih =>
    rw [safe,Bool.and_eq_true] at c
    exact ih (g.route c.1) c.2

/-- Parallel extraction by shifting selected live lanes to the right.
The result is checked by safe, independently of the construction. -/
def gapParity : Nat → Nat → Nat → Nat
  | 0,_,p => p
  | k+1,d,p => gapParity k (d+d) (p ^^^ (p <<< d))

def compact : Nat → Nat → Nat → Nat → List Route
  | 0,_,_,_ => []
  | k+1,d,u,p =>
    let sel := p &&& gapParity (k+1) d (inv u p)
    let r : Route := ⟨false,d,sel⟩
    r :: compact k (d+d) u (r.send p)

def stretch (depth u target : Nat) :=
  (compact depth 1 u target).reverse.map fun r => Route.mk true r.step (r.move r.select)
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

def mismatch (n : Nat) (a b : Matrix) :=
  anyN n fun x => anyN n fun y => a x y ^^^ b x y

def link (n bound flow : Nat) (b c : Batch) (cs : Tape) :=
  let split := fold (fun _ => 0) cs
  let next := fun x y => c.data x y >>> 1
  ((flow >>> bound) == 0) &&
  (b.active &&& (split.hi ||| mismatch n b.data c.data) == 0) &&
  (minus b.active c.active == 0) &&
  (flow &&& (split.bad ||| mismatch n c.data next) == 0) &&
  (minus flow (c.active >>> 1) == 0) &&
  (minus c.active flow &&& split.lo == 0)
variable {n i bound flow : Nat} {A : Matrix} {b c : Batch} {cs : Tape}

theorem holds_empty {x : Nat} (e : x = 0) : ¬ holds i x := by
  simp [holds,e]

theorem mismatch_eq {a d : Matrix} (h : ¬ holds i (mismatch n a d))
    {x y : Nat} (hx : x<n) (hy : y<n) :
    digit i (a x y) = digit i (d x y) := by
  have miss : ¬ holds i (a x y ^^^ d x y) :=
    fun q => h ((holds_any _ _ _).mpr ⟨x,hx,(holds_any _ _ _).mpr ⟨y,hy,q⟩⟩)
  unfold holds at miss
  rw [Nat.testBit_xor] at miss
  unfold digit
  cases g : (a x y).testBit i <;> cases k : (d x y).testBit i <;> simp_all

theorem Carries.linked (g : Carries n A b i) (v : Nat → Bool)
    (h : link n bound flow b c cs = true) : ∃ j, Carries n A c j ∧ Meets v j cs := by
  simp only [link,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨bd,init⟩,incl⟩,step⟩,inc⟩,last⟩
  let d : Nat → Nat := fun _ => 0
  let z : Nat → Nat → Bool := fun x _ => v x
  have one (i : Nat) (g : Carries n A c i) (a : side z i cs ≠ 2)
      (k : Nat) (wk : bound ≤ i+k) : ∃ j, Carries n A c j ∧ Meets v j cs := by
    induction k generalizing i with
    | _ =>
      by_cases hit : side z i cs = 1
      · exact ⟨i,g,fun _ m => covered z hit m⟩
      have lo := (alternatives z i cs).resolve_right (not_or.mpr ⟨hit,a⟩)
      have openFlow : holds i flow := by
        apply Classical.byContradiction
        intro miss
        have l : (fold d cs).lo.testBit i = false := by
          apply Bool.eq_false_iff.mpr
          exact fun e => holds_empty last ((holds_and _ _ _).mpr
            ⟨(holds_minus _ _ _).mpr ⟨g.live,miss⟩,e⟩)
        exact no_left d z i cs l lo
      first
      | have over : holds (i-bound) (flow >>> bound) := by
          rw [holds,Nat.testBit_shiftRight,Nat.add_sub_of_le (show bound ≤ i by omega)]
          exact openFlow
        exact (holds_empty bd over).elim
      | rename_i k ih
        have good : ¬ holds i ((fold d cs).bad ||| mismatch n c.data (fun x y => c.data x y >>> 1)) :=
          fun e => holds_empty step ((holds_and _ _ _).mpr ⟨openFlow,e⟩)
        rw [holds_or,not_or] at good
        have ne := adjacent d z (by intros;rfl) i cs (Bool.eq_false_iff.mpr good.1) lo
        apply ih (i+1) _ ne (by omega)
        constructor
        · have hl : holds i (c.active >>> 1) := by
            apply Classical.byContradiction
            intro m
            exact holds_empty inc ((holds_minus _ _ _).mpr ⟨openFlow,m⟩)
          rw [holds,Nat.testBit_shiftRight,Nat.add_comm 1 i] at hl
          exact hl
        · intro x hx y hy
          have e := mismatch_eq good.2 hx hy
          rw [g.same _ hx _ hy] at e
          simpa only [digit,Nat.testBit_shiftRight,Nat.add_comm 1 i] using e.symm
  have h0 : ¬ holds i ((fold d cs).hi ||| mismatch n b.data c.data) :=
    fun e => holds_empty init ((holds_and _ _ _).mpr ⟨g.live,e⟩)
  rw [holds_or,not_or] at h0
  apply one i _ (no_right d z _ _ (Bool.eq_false_iff.mpr h0.1)) bound (by omega)
  constructor
  · apply Classical.byContradiction
    intro m
    exact holds_empty incl ((holds_minus _ _ _).mpr ⟨g.live,m⟩)
  · intro x hx y hy
    rw [← mismatch_eq h0.2 hx hy]
    exact g.same x hx y hy

def repeatRight : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,p => p
  | k+1,d,m,p =>
    repeatRight k (d+d) (m &&& (m <<< d)) (p ||| (m &&& (p <<< d)))

def broadcast (depth u : Nat) (b : Batch) : Batch :=
  let space := minus u b.active
  ⟨u,fun x y => repeatRight depth 1 space (b.data x y &&& b.active)⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

structure Row where
  lo : Mask
  hi : Mask

structure Contains (n i : Nat) (Y : Mask) (r : Row) : Prop where
  low : ∀ x < n, digit i (r.lo x) ≤ Y x
  high : ∀ x < n, Y x ≤ digit i (r.hi x)
variable {b : Batch} {n i u m t : Nat} {A : Matrix} {Y : Mask} {r : Row}

theorem Contains.hit (c : Contains n i Y r) {x : Nat} (hx : x<n)
    (e : holds i (r.lo x)) : Y x = 1 := by
  rw [holds_digit] at e
  have := c.low _ hx
  have := c.high _ hx
  have := digit_le i (r.hi x)
  omega

theorem Contains.miss (c : Contains n i Y r) {x : Nat} (hx : x<n)
    (e : ¬ holds i (r.hi x)) : Y x = 0 := by
  rw [holds_digit] at e
  have := c.high _ hx
  have := digit_le i (r.hi x)
  omega

def raw (u : Nat) (cs : Tape) : Row :=
  ⟨fun x => readCol Column.hi x cs,fun x => inv u (readCol Column.lo x cs)⟩

theorem raw_contains {v : Nat → Bool} {cs : Tape} (mv : Meets v i cs) (live : holds i u)
    (eq : ∀ x < n, (v x).toNat = Y x) : Contains n i Y (raw u cs) := by
  constructor
  · intro x hx
    rw [← eq _ hx]
    exact mv.low _
  · intro x hx
    rw [← eq _ hx]
    exact mv.high live _

def rowDone (n : Nat) (r : Row) := anyN n fun x => r.lo x ^^^ r.hi x

theorem Contains.exactRow (c : Contains n i Y r) (d : ¬ holds i (rowDone n r)) :
    ∀ x < n, digit i (r.lo x) = Y x := by
  intro x hx
  have p := c.low x hx
  have q := c.high x hx
  have eq : ¬ holds i (r.lo x ^^^ r.hi x) := fun e => d ((holds_any _ _ _).mpr ⟨x,hx,e⟩)
  simp only [digit,holds,Nat.testBit_xor] at p q eq ⊢
  cases h : (r.lo x).testBit i <;> cases k : (r.hi x).testBit i <;>
    simp [h,k] at p q eq ⊢ <;> omega
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

def width (n : Nat) := (1 <<< n) - 1
theorem live_width (i n : Nat) : holds i (width n) ↔ i<n := by
  simp [holds,width,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

def equiv (n : Nat) (a b : Batch) :=
  minus a.active b.active == 0 && a.active &&& mismatch n a.data b.data == 0
variable {n i u m t w yes : Nat} {A : Matrix} {a b : Batch} {cs : Tape} {S : Mask}

theorem Carries.transfer (g : Carries n A a i) (h : equiv n a b = true) :
    Carries n A b i := by
  simp only [equiv,Bool.and_eq_true,beq_iff_eq] at h
  constructor
  · apply Classical.byContradiction
    intro miss
    exact holds_empty h.1 ((holds_minus _ _ _).mpr ⟨g.live,miss⟩)
  · intro x hx y hy
    have c : ¬ holds i (mismatch n a.data b.data) := fun e =>
      holds_empty h.2 ((holds_and _ _ _).mpr ⟨g.live,e⟩)
    rw [← mismatch_eq c hx hy]
    exact g.same _ hx _ hy
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

def groupCheck (m depth w starts : Nat) (a : Batch) (cs : Tape) :=
  let u := width w
  let rs := stretch depth u starts
  let staged := follow rs a
  safe rs a.active && link m w (minus u starts >>> 1) staged (broadcast 12 u staged) cs

def stage (depth w starts : Nat) (a : Batch) :=
  let u := width w
  broadcast 12 u (follow (stretch depth u starts) a)
variable {n i u m t w yes starts depth : Nat} {A : Matrix} {a b : Batch} {cs : Tape} {S X : Mask}

def parcel (start len : Nat) (b : Batch) : Batch :=
  ⟨(b.active >>> start) &&& width len, fun x y => (b.data x y >>> start) &&& width len⟩

theorem Carries.parcel (g : Carries m A b i) {start len : Nat} (lo : start≤ i) (hi : i<start+len) :
    Carries m A (LaneCover.parcel start len b) (i-start) := by
  have l := (live_width (i-start) len).mpr (by omega)
  have e (x : Nat) : holds (i-start) (x >>> start) ↔ holds i x := by
    simp [holds,Nat.testBit_shiftRight,Nat.add_sub_of_le lo]
  constructor
  · exact (holds_and _ _ _).mpr ⟨(e _).mpr g.live,l⟩
  · intro x hx y hy
    simp only [LaneCover.parcel,digit_and,(holds_digit _ _).mp l]
    rw [← g.same _ hx _ hy,Nat.min_eq_left (digit_le _ _)]
    simp [digit,Nat.testBit_shiftRight,Nat.add_sub_of_le lo]
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover

def table (size : Nat) (xs : List Nat) : Batch :=
  ⟨width size, fun x y => if x=y then 0 else
    (xs[(max x y*(max x y-1))/2 + min x y]?).getD 0⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
open Finset
open scoped Classical

theorem mass_range (m : ℕ) (f : Mask) : mass m f = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [mass_zero]
  | succ k ih => rw [mass_step,ih,sum_range_succ]
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {m n : ℕ} {e : ℕ → V} {C : Mask} {U : Finset V}

def binary (f : ℕ → V) : Matrix := fun i j => if G.Adj (f i) (f j) then 1 else 0

def selected (f : ℕ → V) (m : ℕ) (C : Mask) :=
  ((range m).filter fun i => C i = 1).image f

structure Labels (m : ℕ) (U : Finset V) (e : ℕ → V) : Prop where
  inj : Set.InjOn e ↑(range m)
  img : (range m).image e = U
end
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {m n : ℕ} {e : ℕ → V} {C : Mask} {U : Finset V}

theorem Labels.mem (l : Labels m U e) {x : ℕ} (hx : x<m) : e x ∈ U := by
  rw [← l.img]
  exact mem_image.mpr ⟨x,mem_range.mpr hx,rfl⟩

theorem Labels.get (l : Labels m U e) {x : V} (hx : x∈U) : ∃ i<m, e i=x := by
  rw [← l.img,mem_image] at hx
  simpa only [mem_range] using hx

theorem Labels.degree (l : Labels m U e) (x : ℕ) : Degree m (binary G e) x = inside G U (e x) := by
  rw [Degree,mass_range,inside,← l.img,sum_image l.inj]
  rfl

theorem select_mem {i : ℕ} (h : i<m) (z : C i=1) : e i ∈ selected e m C :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr h,z⟩,rfl⟩

theorem select_get {x : V} (h : x ∈ selected e m C) : ∃ i<m, C i=1 ∧ e i=x := by
  obtain ⟨i,q,rfl⟩ := mem_image.mp h
  exact ⟨i,mem_range.mp (mem_filter.mp q).1,(mem_filter.mp q).2,rfl⟩

theorem Labels.select_sum (l : Labels m U e) (a : ∀ x<m, C x≤1) (f : V→ℕ) :
    mass m (fun i => C i * f (e i)) = ∑ x ∈ selected e m C, f x := by
  rw [mass_range,selected,sum_image (l.inj.mono (by exact_mod_cast filter_subset _ _)),
    sum_filter]
  apply sum_congr rfl
  intro x hx
  have := a x (mem_range.mp hx)
  split
  · rename_i q;rw [q,one_mul]
  · rw [show C x=0 by omega,zero_mul]

theorem Labels.volume (l : Labels m U e) (a : ∀ x<m, C x≤1) :
    mass m C = (selected e m C).card := by
  simpa using l.select_sum a (fun _ => 1)

theorem Labels.row (l : Labels m U e) (a : ∀ x<m, C x≤1) (x : ℕ) :
    insideRow m C (binary G e) x = inside G (selected e m C) (e x) :=
  l.select_sum a (fun y => if G.Adj (e x) y then 1 else 0)

theorem Labels.twice (l : Labels m U e) (a : ∀ x<m, C x≤1) :
    doubleMass m C (binary G e) = twice G (selected e m C) := by
  simp only [doubleMass,l.row G a]
  exact l.select_sum a _
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

/-- A single mathematical state. The surplus field includes an offset of 32. -/
structure State where
  a : Matrix
  hi : Mask
  b : Mask
  cap : Bool → ℕ
  loss : ℕ
  sur : ℕ
  prev : Bool
  rank : ℕ

/-- Parallel columns of a family of states. -/
structure Bank where
  active : ℕ
  a : Matrix
  hi : ℕ → Planes
  b : ℕ → Planes
  cap : Bool → Planes
  loss : Planes
  sur : Planes
  prev : ℕ
  rank : Planes

structure Represents (n i : ℕ) (s : State) (B : Bank) : Prop where
  live : holds i B.active
  a : ∀ x < n, ∀ y < n, digit i (B.a x y) = s.a x y
  hi : ∀ x < n, value i (B.hi x) = s.hi x
  b : ∀ x < n, value i (B.b x) = s.b x
  cap : ∀ p, value i (B.cap p) = s.cap p
  loss : value i B.loss = s.loss
  sur : value i B.sur = s.sur
  prev : B.prev.testBit i = s.prev
  rank : value i B.rank = s.rank

structure ValidBank (n : ℕ) (B : Bank) : Prop where
  hi : ∀ x < n, (B.hi x).length = 2
  b : ∀ x < n, (B.b x).length = 3
  cap : ∀ p, (B.cap p).length = 5
  loss : B.loss.length = 3
  sur : B.sur.length = 6
  rank : B.rank.length = 7
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit

def numeral (n : ℕ) (v : Mask) : ℕ := ∑ i ∈ range n, 2^i * v i

lemma numeral_next (n : ℕ) (v : Mask) :
    numeral (n+1) v = numeral n v + 2^n * v n :=
  sum_range_succ _ _

lemma numeral_lt (n : ℕ) (v : Mask) (h : ∀ i < n, v i ≤ 1) : numeral n v < 2^n := by
  induction n with
  | zero => simp [numeral]
  | succ n ih =>
    have z := ih (fun i hi => h _ (by omega))
    have b := Nat.mul_le_mul_left (2^n) (h n (by omega))
    rw [numeral_next,pow_succ]
    omega

structure Scene (A H K R : Finset V) (f : ℕ → V) (n τ : ℕ) (s : State) : Prop where
  front : Front G A H K R τ s.loss
  im : (range n).image f = K
  inj : Set.InjOn f ↑(range n)
  a : ∀ x < n, ∀ y < n, s.a x y = sees G (f x) (f y)
  hi : ∀ x < n, s.hi x + 5 = inside G H (f x)
  b : ∀ x < n, s.b x = inside G R (f x)
  cap : A.card ≤ s.cap (τ == 1)
  sur : s.sur + across G K H = 32 + 6*n
  prev : s.prev = true → ∀ z ∈ R, inside G R z ≤ 3 →
    numeral n (s.a (n-1)) ≤ numeral n (fun i => sees G (f i) z)
  minA : 11 ≤ A.card ∨ τ = 1
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit

def top (N p k t u h mf : ℕ) : ℕ :=
  let lo := 11
  if t≤p ∧ N<h ∧ lo≤h ∧ mf+N≤h+4 ∧ t+32≤u+1 ∧ (N+5<h ∨ t+p+32≤u+1) then h
  else if t≤p ∧ N≤h ∧ lo≤N ∧ mf≤4 ∧ t+p+32≤u+2 then N
  else if 1≤t ∧ t≤p+1 ∧ N≤h+1 ∧ lo+1≤N ∧ mf≤3 ∧ k≤2 ∧ t+p+32≤u+4 then N-1
  else if t=p+3 ∧ N≤h+2 ∧ lo+2≤N ∧ mf≤2 ∧ k≤1 ∧ t+p+32≤u+6 then N-2
  else if t=p+6 ∧ N≤h+3 ∧ lo+3≤N ∧ mf≤1 ∧ k=0 ∧ t+p+32=u+8 then N-3
  else 0

lemma topSafe {N p k t u h mf m r : ℕ}
    (lo : 11 ≤ m) (hi : m ≤ h) (order : r+N=m+3)
    (deps : Depth p t r) (k3 : k ≤ r) (fm : mf ≤ r+1)
    (early : N<m → t+32≤u+1)
    (near : N<m → m≤N+5 → t+p+32≤u+1)
    (late : m≤N → t+p+32+2*m≤u+2+2*N)
    (last : r=0 → t+p+32=u+8) :
    m ≤ top N p k t u h mf := by
  unfold Depth at deps
  unfold top
  dsimp only
  split
  · exact hi
  next f0 =>
    have q : m≤N := by
      by_contra! l
      apply f0
      refine ⟨by omega,by omega,by omega,by omega,early l,?_⟩
      by_cases j : N+5<h
      · exact Or.inl j
      exact Or.inr (near l (by omega))
    clear f0 early near
    have e := late q
    split
    · exact q
    next f1 =>
      have q1 : m+1≤N := by
        by_contra! l
        apply f1
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      clear f1
      split
      · omega
      next f2 =>
        have q2 : m+2≤N := by
          by_contra! l
          apply f2
          exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
        clear f2
        split
        · omega
        next f3 =>
          have q3 : m+3≤N := by
            by_contra! l
            apply f3
            exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
          clear f3
          split
          · omega
          next f4 =>
            exact (f4 ⟨by omega,by omega,by omega,by omega,by omega,last (by omega)⟩).elim
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V}
namespace Scene
variable {G}

lemma card (d : Scene G A H K R f n τ s) : K.card=n := by
  rw [← d.im, card_image_of_injOn d.inj, card_range]

lemma size (d : Scene G A H K R f n τ s) : R.card+n=A.card+3 := by
  rw [← d.card,d.front.order]

lemma mf (d : Scene G A H K R f n τ s) (i : ℕ) (hi : i<n) : s.b i ≤ R.card := by
  rw [d.b i hi]
  exact inside_card _ _ _

lemma edge (d : Scene G A H K R f n τ s) : twice G K + 14 + 2*s.sur = 6*n + 2*s.loss + 64 := by
  have := d.front.info
  have := d.sur
  have := d.card
  omega

lemma bound (d : Scene G A H K R f n τ s) {k mf h : ℕ} (upper : A.card≤h)
    (kr : k≤R.card) (fmax : mf≤R.card+1) :
    A.card ≤ top n τ k s.loss s.sur h mf := by
  have e := d.edge
  have c := d.card
  have := d.front.p.ac
  refine topSafe (by omega) upper d.size d.front.depth kr fmax ?_ ?_ ?_ ?_
  · intro l
    have := d.front.low
    have := d.front.p.n
    have := small_set_cap G d.front.p.eight d.front.p.bad K
      (by omega) (by rw [card_compl];omega)
    omega
  · intro l j
    have := d.front.p.strict (K:=K) (by omega) (by omega)
    omega
  · intro l
    have := d.size
    have := d.front.p.ae
    have := d.front.p.b.top (n-A.card) (by omega) K (by omega)
    omega
  intro l
  have q : K = H := eq_of_subset_of_card_le d.front.sub (by
    have := d.size
    have := d.front.s.size
    omega)
  have := d.front.s.edges
  have := d.front.p.ae
  have := d.size
  rw [q] at e
  omega
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}

structure Advice (n : ℕ) (s : State) (W : Mask) : Prop where
  bit : ∀ i<n, W i ≤ 1
  stay : ∀ i<n, W i = 1 → 4 ≤ s.b i + insideRow n W s.a i
  high : 10*mass n W + 14 < 4*n + 2*s.loss + doubleMass n W s.a +
    2*mass n (fun i => W i * s.b i)
namespace Scene
variable {G}

lemma labels (d : Scene G A H K R f n τ s) : Labels n K f := ⟨d.inj,d.im⟩

lemma row (d : Scene G A H K R f n τ s) (bits : ∀ i<n, W i ≤ 1) {i : ℕ} (hi : i<n) :
    insideRow n W s.a i = inside G (selected f n W) (f i) := by
  rw [← d.labels.row G bits i]
  apply mass_congr
  intro j hj
  rw [d.a i hi j hj]
  rfl

lemma double (d : Scene G A H K R f n τ s) (bits : ∀ i<n, W i ≤ 1) :
    doubleMass n W s.a = twice G (selected f n W) := by
  rw [← d.labels.twice G bits]
  apply mass_congr
  intro i hi
  rw [d.row bits hi,d.labels.row G bits]

lemma boundary (d : Scene G A H K R f n τ s) (bits : ∀ i<n, W i ≤ 1) :
    mass n (fun i => W i * s.b i) = across G (selected f n W) R := by
  rw [across,← d.labels.select_sum bits]
  apply mass_congr
  intro i hi
  rw [d.b i hi]

lemma subset (d : Scene G A H K R f n τ s) (W : Mask) : selected f n W ⊆ K := by
  intro y h
  obtain ⟨i,hi,_,rfl⟩ := select_get h
  exact d.labels.mem hi

lemma split (d : Scene G A H K R f n τ s) (W : Mask) : Disjoint (selected f n W) R := by
  rw [d.front.rest]
  exact disjoint_left.mpr fun _ hy h => (mem_sdiff.mp h).2 (d.subset W hy)

lemma weak (d : Scene G A H K R f n τ s) (q : Advice n s W) : Weak G (selected f n W ∪ R) := by
  have less := q.high
  rw [d.labels.volume q.bit,d.double q.bit,d.boundary q.bit] at less
  intro co
  have ord := d.size
  have c := card_le_card (d.subset W)
  rw [d.card] at c
  have sum := card_union_of_disjoint (d.split W)
  have h := Platform.headBound G d.front.p (by omega) co
  rw [twice_union G (d.split W)] at h
  have := d.front.mass
  omega

lemma contact (d : Scene G A H K R f n τ s) (q : Advice n s W) (live : R.Nonempty) :
    ∃ x ∈ R, inside G R x + inside G (selected f n W) x ≤ 3 := by
  obtain ⟨y,m,h⟩ := weak_point G (d.weak q) (Nonempty.mono subset_union_right live)
  rw [add30 G (d.split W)] at h
  rcases mem_union.mp m with a|b
  · obtain ⟨i,hi,w,rfl⟩ := select_get a
    have p := q.stay i hi w
    rw [d.b i hi,d.row q.bit hi] at p
    omega
  exact ⟨y,b,by omega⟩
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

structure Pick (n k d : ℕ) (s : State) (w t : Mask) : Prop where
  kb : k < 4
  db : 5 ≤ d
  de : d ≤ 8
  bin : ∀ x < n, t x ≤ 1
  cap : ∀ x < n, t x ≤ s.b x
  degree : mass n t + k = d
  mark : mass n (fun x => t x * w x) + k ≤ 3
  root : d = 5 → ∀ x < n, t x = 1 → s.hi x ≠ 0
  parent : d = 5 → ∀ x < n, t x = 1 → s.hi x = 1 →
    ∀ y < n, s.a x y = 1 → s.hi y ≠ 0
  light : d = 6 → mass n (fun x => if s.hi x = 0 then t x else 0) ≤ 1
  prev : s.prev = true → numeral n (s.a (n-1)) ≤ numeral n t
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}

def touch {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ → V) (x : V) : Mask := fun i => sees G (f i) x
namespace Scene
variable {G}

lemma sayRoot (d : Scene G A H K R f n τ s) {i : ℕ} (hi : i<n) (q : s.hi i=0) : f i ∈ roots G H :=
  mem_filter.mpr ⟨d.front.sub (d.labels.mem hi),by have := d.hi i hi; omega⟩

lemma xH (d : Scene G A H K R f n τ s) (xr : x ∈ R) : x ∈ H := by
  rw [d.front.rest] at xr
  exact (mem_sdiff.mp xr).1

lemma out (d : Scene G A H K R f n τ s) (xr : x ∈ R) : x ∉ K := by
  rw [d.front.rest] at xr
  exact (mem_sdiff.mp xr).2

lemma noRoot (d : Scene G A H K R f n τ s) (xr : x ∈ R) (dx : inside G H x = 5) {i : ℕ} (hi : i<n)
    (t : touch G f x i = 1) : s.hi i ≠ 0 := by
  intro a
  exact level_indep G d.front.p.b d.front.s (by decide) (d.sayRoot hi a)
    (mem_filter.mpr ⟨d.xH xr,dx⟩) ((sees_one G).mp t)

lemma noParent (d : Scene G A H K R f n τ s) (xr : x ∈ R) (dx : inside G H x = 5) {i : ℕ} (hi : i<n)
    (t : touch G f x i = 1) (di : s.hi i = 1)
    {j : ℕ} (hj : j<n) (e : s.a i j = 1) : s.hi j ≠ 0 := by
  intro a
  rw [d.a i hi j hj,sees_one] at e
  have q := leaf_unique G d.front.p.b d.front.s
    (mem_filter.mpr ⟨d.xH xr,dx⟩) (d.sayRoot hj a)
    (d.front.sub (d.labels.mem hi)) (by have := d.hi i hi;omega)
    ((sees_one G).mp t).symm e.symm
  exact d.out xr (q.symm ▸ d.labels.mem hj)

lemma atMost (d : Scene G A H K R f n τ s) (xr : x ∈ R) (dx : inside G H x = 6) :
    mass n (fun i => if s.hi i = 0 then touch G f x i else 0) ≤ 1 := by
  let T : Mask := fun i => if s.hi i = 0 then touch G f x i else 0
  have a : ∀ i<n, T i ≤ 1 := by
    intro i _
    dsimp [T,touch]
    split
    · exact sees_le _ _ _
    omega
  change mass n T ≤ 1
  rw [d.labels.volume a]
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨i,hi,p,rfl⟩ := select_get hy
  obtain ⟨j,hj,q,rfl⟩ := select_get hz
  simp [T,touch,ite_eq_iff,sees_one] at p q
  exact leaf_unique G d.front.p.b d.front.s (d.sayRoot hi p.1) (d.sayRoot hj q.1)
    (d.xH xr) dx p.2 q.2

lemma picked (d : Scene G A H K R f n τ s) (q : Advice n s W) (xr : x ∈ R)
    (l : inside G R x + inside G (selected f n W) x ≤ 3) :
    Pick n (inside G R x) (inside G H x) s W (touch G f x) := by
  refine ⟨by omega,Level.strong_deg G d.front.p.b d.front.s (by decide) x (d.xH xr),
    by have := inside_add G d.front.p.eight x H; omega,
    fun _ _ => sees_le _ _ _,?_,?_,?_,
    fun dx _ hi t => d.noRoot xr dx hi t, fun dx _ hi t di _ hj e => d.noParent xr dx hi t di hj e,
    d.atMost xr,fun h => d.prev h x xr (by omega)⟩
  · intro i hi
    rw [d.b i hi]
    have p := inside_erase G xr (f i)
    unfold touch sees
    simp only [G.adj_comm (f i) x]
    omega
  · rw [d.front.degree x,mass_range]
    conv => rhs; arg 2; rw [inside,← d.im,sum_image d.inj]
    simp only [touch,sees,G.adj_comm x,add_comm]
  have e := d.labels.select_sum q.bit (fun y => if G.Adj x y then 1 else 0)
  change _ = inside G (selected f n W) x at e
  rw [← e] at l
  simpa only [touch,sees,G.adj_comm x,mul_comm,add_comm] using l

lemma minimal (d : Scene G A H K R f n τ s) (q : Advice n s W) (live : R.Nonempty) :
    ∃ x ∈ R, inside G R x + inside G (selected f n W) x ≤ 3 ∧
      ∀ y ∈ R, inside G R y + inside G (selected f n W) y ≤ 3 →
        numeral n (touch G f x) ≤ numeral n (touch G f y) := by
  let T := R.filter (fun y => inside G R y + inside G (selected f n W) y ≤ 3)
  obtain ⟨x,m,h⟩ := d.contact q live
  obtain ⟨z,u,p⟩ := exists_min_image T (fun y => numeral n (touch G f y))
    ⟨x,mem_filter.mpr ⟨m,h⟩⟩
  exact ⟨z,(mem_filter.mp u).1,(mem_filter.mp u).2,fun y b l => p y (mem_filter.mpr ⟨b,l⟩)⟩
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}

def evolve (n k d : ℕ) (s : State) (t : Mask) (free : Bool) (h : Bool → ℕ) : State where
  a i j := if i=n then (if j=n then 0 else t j) else if j=n then t i else s.a i j
  hi i := if i=n then d-5 else s.hi i
  b i := if i=n then k else s.b i - t i
  cap := h
  loss := s.loss + (3-k)
  sur := s.sur + 6 - d
  prev := free
  rank := s.rank

def extendPoint {V : Type} (n : ℕ) (f : ℕ → V) (x : V) (i : ℕ) :=
  if i=n then x else f i

lemma extendLabels {V : Type} [LinearOrder V] {K : Finset V} {n : ℕ} {f : ℕ → V}
    {x : V} (l : Labels n K f) (out : x ∉ K) :
    Labels (n+1) (insert x K) (extendPoint n f x) := by
  have miss : ∀ i<n, f i ≠ x := fun i h q => out (q ▸ l.mem h)
  constructor
  · intro i hi j hj
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    by_cases u : i=n
    · subst i
      by_cases v : j=n
      · exact fun _ => v.symm
      simp [extendPoint,v,(miss j (by omega)).symm]
    by_cases v : j=n
    · subst j
      simp [extendPoint,u,miss i (by omega)]
    simp only [extendPoint,if_neg u,if_neg v]
    exact l.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
  rw [range_add_one,image_insert,← l.img]
  have e : (range n).image (extendPoint n f x) = (range n).image f := by
    apply image_congr
    intro i h
    simp [extendPoint,(mem_range.mp h).ne]
  simp [e,extendPoint]
namespace Scene
variable {G}

lemma surplus (d : Scene G A H K R f n τ s) : 24≤s.sur := by
  have h := d.front.p
  have := h.ac
  have := h.n
  have := d.front.low
  have := d.edge
  have := d.card
  by_cases a : n<A.card
  · have := small_set_cap G h.eight h.bad K (by omega) (by rw [card_compl];omega)
    omega
  have := d.size
  have := h.ae
  have := h.b.top (n-A.card) (by omega) K (by omega)
  omega

lemma least (d : Scene G A H K R f n τ s) (xr : x ∈ R)
    (l : ∀ y ∈ R, inside G R y ≤ 3 → numeral n (touch G f x) ≤ numeral n (touch G f y))
    {z : V} (h : z ∈ R.erase x) (q : inside G (R.erase x) z ≤ 3) :
    numeral n (touch G f x) ≤ numeral (n+1) (touch G (extendPoint n f x) z) := by
  have := d.out xr
  have e : numeral n (touch G (extendPoint n f x) z) = numeral n (touch G f z) := by
    apply sum_congr rfl
    intro i hi
    simp [touch,extendPoint,(mem_range.mp hi).ne]
  have zR := (mem_erase.mp h).2
  rw [numeral_next,e]
  by_cases a : G.Adj x z
  · have := numeral_lt n (touch G f x) (fun _ _ => sees_le _ _ _)
    simp [touch,extendPoint,sees,a] at *
    omega
  have g := inside_erase G xr z
  rw [if_neg a] at g
  have := l z zR (by omega)
  simp [touch,extendPoint,sees,a] at *
  omega

lemma next (d : Scene G A H K R f n τ s) (xr : x ∈ R) (kx : inside G R x ≤ 3) {free : Bool} {h : Bool → ℕ}
    (u : A.card ≤ h (τ==1))
    (l : free = true → ∀ y ∈ R, inside G R y ≤ 3 →
      numeral n (touch G f x) ≤ numeral n (touch G f y)) :
    Scene G A H (insert x K) (R.erase x) (extendPoint n f x) (n+1) τ
      (evolve n (inside G R x) (inside G H x) s (touch G f x) free h) := by
  have b := extendLabels d.labels (d.out xr)
  refine ⟨d.front.advance xr kx,b.img,b.inj,?_,?_,?_,u,?_,?_,d.minA⟩
  · intro i hi j hj
    by_cases r : i=n
    · subst i
      by_cases e : j=n
      · subst j; simp [evolve,extendPoint,sees]
      simp [evolve,extendPoint,touch,e,sees,G.adj_comm x]
    by_cases e : j=n
    · subst j; simp [evolve,extendPoint,touch,r]
    simp [evolve,extendPoint,r,e,d.a i (by omega) j (by omega)]
  · intro i hi
    by_cases r : i=n
    · subst i
      simp [evolve,extendPoint]
      have := Level.strong_deg G d.front.p.b d.front.s (by decide) x (d.xH xr)
      omega
    simpa [evolve,extendPoint,r] using d.hi i (by omega)
  · intro i hi
    by_cases r : i=n
    · subst i
      simpa [evolve,extendPoint] using inside_erase G xr x
    have e := inside_erase G xr (f i)
    simp only [evolve,extendPoint,r,if_false,touch,sees,d.b i (by omega),G.adj_comm (f i) x]
    omega
  · change s.sur + 6 - inside G H x + across G (insert x K) H = _
    rw [across,sum_insert (d.out xr)]
    have e := d.sur
    unfold across at e
    have := d.surplus
    have := inside_add G d.front.p.eight x H
    omega
  intro p z hz k
  have a := d.least xr (l p) hz k
  rw [Nat.add_sub_cancel]
  refine le_trans (le_of_eq ?_) a
  rw [numeral_next]
  simp only [evolve,if_true,mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  simp [(mem_range.mp hi).ne]
end Scene

def capAt (n : ℕ) (s : State) (k ds : ℕ) (p : Bool) : ℕ :=
  top (n+1) p.toNat k (s.loss+(3-k)) (s.sur+6-ds) (s.cap p) ((range n).sup s.b)

def limitAt (n : ℕ) (s : State) (k ds : ℕ) : ℕ :=
  max (capAt n s k ds false) (capAt n s k ds true)
namespace Scene
variable {G}

lemma atCap (d : Scene G A H K R f n τ s) (xr : x ∈ R) (kx : inside G R x ≤ 3) :
    A.card ≤ capAt n s (inside G R x) (inside G H x) (τ==1) := by
  have u := d.next xr kx (free:=false) d.cap (by simp)
  have e : (τ==1).toNat=τ := by
    have := d.front.p.tau
    rcases (show τ=0 ∨ τ=1 by omega) with rfl|rfl <;> rfl
  have c := (delete_data G xr).1
  rw [capAt,e]
  apply u.bound d.cap
  · have := deg30 G xr
    omega
  rw [c]
  apply Finset.sup_le
  exact fun i h => d.mf i (mem_range.mp h)

lemma allowed (d : Scene G A H K R f n τ s) (xr : x ∈ R) (kx : inside G R x ≤ 3) :
    A.card ≤ limitAt n s (inside G R x) (inside G H x) := by
  have a := d.atCap xr kx
  unfold limitAt
  cases e : (τ==1) <;> rw [e] at a
  · exact a.trans (le_max_left _ _)
  exact a.trans (le_max_right _ _)

lemma force (d : Scene G A H K R f n τ s) (xr : x ∈ R) (kx : inside G R x ≤ 3) (i : ℕ) (hi : i<n)
    (f0 : limitAt n s (inside G R x) (inside G H x) + 3 ≤ s.b i + n) :
    touch G f x i = 1 := by
  have := d.allowed xr kx
  have := d.size
  have e := inside_erase G xr (f i)
  have := inside_card G (R.erase x) (f i)
  have := (delete_data G xr).1
  rw [d.b i hi] at f0
  simp only [touch,sees,G.adj_comm (f i) x]
  split
  · rfl
  next a => rw [if_neg a] at e; omega
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot

structure Word (i k : ℕ) (a : Planes) (n : ℕ) : Prop where
  len : a.length = k
  val : value i a = n
variable {i k m n u a b : ℕ} {x y : Planes} {P Q : Prop}

def Test (i v : ℕ) (P : Prop) := holds i v ↔ P

lemma Test.both (h : Test i a P) (j : Test i b Q) : Test i (a &&& b) (P ∧ Q) :=
  (holds_and _ _ _).trans (and_congr h j)

lemma Test.either (h : Test i a P) (j : Test i b Q) : Test i (a ||| b) (P ∨ Q) :=
  (holds_or _ _ _).trans (or_congr h j)

lemma Test.flip (h : Test i a P) (l : holds i u) : Test i (inv u a) (¬ P) :=
  (holds_inv l a).trans (not_congr h)

lemma Test.as (h : Test i a P) (e : P ↔ Q) : Test i a Q := Iff.trans h e

lemma Test.truth (h : holds i u) (P : Prop) [Decidable P] : Test i (if P then u else 0) P := by
  split
  · exact iff_of_true h ‹P›
  simp [Test,holds, *]

lemma Word.lit (h : holds i u) (b : n < 2^k) : Word i k (literal k u n) n :=
  ⟨literal_length _ _ _,literal_value h _ _ b⟩

lemma Word.small (h : Word i k x m) : m<2^k := by
  rw [← h.val,← h.len]
  clear h
  induction x with
  | nil => simp [value]
  | cons a x ih =>
    rw [List.length_cons,pow_succ,value]
    have := digit_le i a
    omega

lemma Word.less (h : Word i k x m) (j : Word i k y n) : Test i (below x y) (m<n) := by
  rw [← h.val,← j.val]
  exact holds_below i (h.len.trans j.len.symm)

lemma Word.le (h : Word i k x m) (j : Word i k y n) (l : holds i u) :
    Test i (inv u (below y x)) (m≤n) :=
  ((j.less h).flip l).as Nat.not_lt

lemma Word.sel (h : Test i a P) [Decidable P] (b : Word i k x m) (c : Word i k y n) :
    Word i k (mux a x y) (if P then m else n) := by
  have e := b.len.trans c.len.symm
  refine ⟨(mux_length _ _ _ e).trans b.len,?_⟩
  rw [mux_value _ _ _ _ e,b.val,c.val]
  by_cases z : P
  · rw [if_pos z,if_pos (h.mpr z)]
  rw [if_neg z,if_neg (mt h.mp z)]

def bigger (x y : Planes) := mux (below x y) y x

lemma Word.bigger (h : Word i k x m) (j : Word i k y n) :
    Word i k (Pivot.bigger x y) (max m n) := by
  rw [show max m n = if m<n then n else m by split <;> omega]
  exact Word.sel (h.less j) j h

lemma Word.padded (h : Word i k x m) (a : ℕ) : Word i (k+a) (pad a x) m :=
  ⟨by simp [pad,emptyWord,h.len],(pad_value _ _ _).trans h.val⟩

lemma Word.add (h : Word i k x m) (j : Word i k y n) (e : m+n<2^k) :
    Word i k (adder x y 0) (m+n) := by
  have l := h.len.trans j.len.symm
  refine ⟨(adder_length _ _ _ l).trans h.len,?_⟩
  have b : value i x + value i y + digit i 0 < 2^x.length := by
    simpa [digit,h.val,j.val,h.len] using e
  rw [adder_value _ _ _ _ l b,h.val,j.val]
  simp [digit]
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
variable {i k d p n u m N mf : ℕ} {s : State} {b : Bank}

def maximum (b : Bank) : ℕ → Planes
  | 0 => emptyWord 3
  | n+1 => bigger (maximum b n) (b.b n)

lemma maxWord (h : ∀ j<n, Word i 3 (b.b j) (s.b j)) :
    Word i 3 (maximum b n) ((range n).sup s.b) := by
  induction n with
  | zero => exact ⟨by simp [maximum,emptyWord],by simp [maximum,empty_value]⟩
  | succ n ih =>
    rw [maximum,range_add_one,sup_insert,sup_comm]
    exact (ih (fun j hj => h j (by omega))).bigger (h n (by omega))

def exactW (u : ℕ) (x y : Planes) : ℕ := inv u (below x y ||| below y x)

lemma Word.same {x y : Planes} (h : Word i k x m) (j : Word i k y n) (l : holds i u) :
    Test i (exactW u x y) (m=n) :=
  (((h.less j).either (j.less h)).flip l).as (by omega)

def need (b : Bank) (k d p q : ℕ) :=
  adder (pad 3 b.loss) (literal 6 b.active (29+d+p-k-q)) 0

def enough (b : Bank) (k d p q : ℕ) :=
  inv b.active (below b.sur (need b k d p q))

structure TopArgs (n i k d : ℕ) (s : State) (b : Bank) : Prop where
  rep : Represents n i s b
  val : ValidBank n b
  kr : k≤3
  dl : 5≤d
  dh : d≤8
  nl : 7≤n
  nh : n≤18
  sl : 24≤s.sur
namespace TopArgs

lemma loss (e : TopArgs n i k d s b) : Word i 3 b.loss s.loss := ⟨e.val.loss,e.rep.loss⟩
lemma sur (e : TopArgs n i k d s b) : Word i 6 b.sur s.sur := ⟨e.val.sur,e.rep.sur⟩
lemma maxB (e : TopArgs n i k d s b) : Word i 3 (maximum b n) ((range n).sup s.b) :=
  maxWord fun j a => ⟨e.val.b j a,e.rep.b j a⟩
lemma cap (e : TopArgs n i k d s b) (P : Bool) : Word i 5 (b.cap P) (s.cap P) := ⟨e.val.cap P,e.rep.cap P⟩
lemma req (e : TopArgs n i k d s b) {q : ℕ} (hp : p≤1) (hq : q≤8) :
    Word i 6 (need b k d p q) (s.loss+(29+d+p-k-q)) := by
  have := e.loss.small
  have := e.dh
  exact (e.loss.padded 3).add (Word.lit e.rep.live (by omega)) (by omega)

lemma budget (e : TopArgs n i k d s b) {q : ℕ} (hp : p≤1) (hq : q≤8) :
    Test i (enough b k d p q) (s.loss+(3-k)+p+32≤s.sur+6-d+q) := by
  have := e.kr
  have := e.dh
  have := e.sl
  exact ((e.req hp hq).le e.sur e.rep.live).as (by omega)

lemma amount (e : TopArgs n i k d s b) : Word i 4 (adder (pad 1 b.loss) (literal 4 b.active (3-k)) 0) (s.loss+(3-k)) := by
  have := e.loss.small
  exact (e.loss.padded 1).add (Word.lit e.rep.live (by omega)) (by omega)
end TopArgs

def topW (n k d : ℕ) (b : Bank) (P : Bool) : Planes :=
  let u := b.active
  let h := b.cap P
  let p := P.toNat
  let N := n+1
  let lo := 11
  let L := literal 5 u
  let t := adder (pad 1 b.loss) (literal 4 u (3-k)) 0
  let mf := maximum b n
  let m := adder (pad 2 mf) (L (N-4)) 0
  let small := inv u (below (literal 4 u p) t)
  let good := enough b k d p
  let a := small &&& (below (L N) h &&& (inv u (below h (L lo)) &&&
    (inv u (below h m) &&& (enough b k d 0 1 &&& (below (L (N+5)) h ||| good 1)))))
  let c := small &&& (inv u (below h (L N)) &&& ((if lo≤N then u else 0) &&&
    (inv u (below (literal 3 u 4) mf) &&& good 2)))
  let f := inv u (below t (literal 4 u 1)) &&& (inv u (below (literal 4 u (p+1)) t) &&&
    (inv u (below h (L (N-1))) &&& ((if lo+1≤N then u else 0) &&&
    (inv u (below (literal 3 u 3) mf) &&& ((if k≤2 then u else 0) &&& good 4)))))
  let g := exactW u t (literal 4 u (p+3)) &&& (inv u (below h (L (N-2))) &&&
    ((if lo+2≤N then u else 0) &&& (inv u (below (literal 3 u 2) mf) &&&
    ((if k≤1 then u else 0) &&& good 6))))
  let j := exactW u t (literal 4 u (p+6)) &&& (inv u (below h (L (N-3))) &&&
    ((if lo+3≤N then u else 0) &&& (inv u (below (literal 3 u 1) mf) &&&
    ((if k=0 then u else 0) &&& exactW u (need b k d p 8) b.sur))))
  mux a h (mux c (L N) (mux f (L (N-1)) (mux g (L (N-2)) (mux j (L (N-3)) (L 0)))))

lemma TopArgs.correct (e : TopArgs n i k d s b) (P : Bool) :
    Word i 5 (topW n k d b P) (capAt n s k d P) := by
  have hp : P.toNat≤1 := by cases P <;> decide
  have := e.nl
  have := e.nh
  have := e.dh
  have := e.sl
  have := e.kr
  have r := e.rep.live
  have t := e.amount
  have c := e.cap P
  have f := e.maxB
  have := f.small
  have m := (f.padded 2).add (Word.lit r (show n+1-4<2^5 by omega))
    (by omega)
  have l := t.le (Word.lit r (show P.toNat<2^4 by omega)) r
  have a := e.budget (show 0≤1 by decide) (show 1≤8 by decide)
  rw [Nat.add_zero] at a
  unfold topW capAt top
  dsimp only
  apply Word.sel
  · refine l.both (((Word.lit r (by omega)).less c).both
      (((Word.lit r (by omega)).le c r).both (((m.le c r).as (by omega)).both
        (a.both (((Word.lit r (by omega)).less c).either (e.budget hp (by decide)))))))
  · exact c
  apply Word.sel
  · exact l.both (((Word.lit r (by omega)).le c r).both ((Test.truth r _).both
      ((f.le (Word.lit r (by decide)) r).both (e.budget hp (by decide)))))
  · exact Word.lit r (by omega)
  apply Word.sel
  · exact ((Word.lit r (by decide)).le t r).both
      ((t.le (Word.lit r (by omega)) r).both ((((Word.lit r (by omega)).le c r).as (by omega)).both
        ((Test.truth r _).both ((f.le (Word.lit r (by decide)) r).both
          ((Test.truth r _).both (e.budget hp (by decide)))))))
  · exact Word.lit r (by omega)
  apply Word.sel
  · exact (t.same (Word.lit r (by omega)) r).both ((((Word.lit r (by omega)).le c r).as (by omega)).both
      ((Test.truth r _).both ((f.le (Word.lit r (by decide)) r).both
        ((Test.truth r _).both (e.budget hp (by decide))))))
  · exact Word.lit r (by omega)
  apply Word.sel
  · exact (t.same (Word.lit r (by omega)) r).both ((((Word.lit r (by omega)).le c r).as (by omega)).both
      ((Test.truth r _).both ((f.le (Word.lit r (by decide)) r).both
        ((Test.truth r _).both (((e.req hp (by decide)).same e.sur r).as (by omega))))))
  · exact Word.lit r (by omega)
  exact Word.lit r (by decide)

def limitW (n : ℕ) (b : Bank) (k d : ℕ) := bigger (topW n k d b false) (topW n k d b true)
def allowW (n : ℕ) (b : Bank) (k d : ℕ) := below (emptyWord 5) (limitW n b k d)
def forceW (n : ℕ) (b : Bank) (k d x : ℕ) :=
  inv b.active (below (adder (pad 2 (b.b x)) (literal 5 b.active (n-3)) 0) (limitW n b k d))

lemma TopArgs.limit (e : TopArgs n i k d s b) :
    Word i 5 (limitW n b k d) (limitAt n s k d) :=
  (e.correct false).bigger (e.correct true)

lemma TopArgs.allow (e : TopArgs n i k d s b) :
    Test i (allowW n b k d) (0 < limitAt n s k d) :=
  Word.less (show Word i 5 (emptyWord 5) 0 from
    ⟨by simp [emptyWord],empty_value i 5⟩) e.limit

lemma TopArgs.force (e : TopArgs n i k d s b) {x : ℕ} (hx : x<n) :
    Test i (forceW n b k d x) (limitAt n s k d + 3 ≤ s.b x + n) := by
  have w : Word i 3 (b.b x) (s.b x) := ⟨e.val.b x hx,e.rep.b x hx⟩
  have := e.nh
  have := e.nl
  have := w.small
  exact (e.limit.le ((w.padded 2).add (Word.lit e.rep.live
    (show n-3<2^5 by omega)) (by omega)) e.rep.live).as (by omega)
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

def frame (n : ℕ) (b : Bank) (w : Mask) : Batch :=
  ⟨b.active, fun x y =>
    if x < n then
      if y < n then b.a x y
      else if y < n+2 then (b.hi x)[y-n]?.getD 0
      else if y < n+5 then (b.b x)[y-(n+2)]?.getD 0
      else w x
    else if x = n then
      if y < 5 then (b.cap false)[y]?.getD 0
      else if y < 10 then (b.cap true)[y-5]?.getD 0
      else if y = 10 then b.prev else 0
    else if x = n+1 then
      if y < 3 then b.loss[y]?.getD 0
      else b.sur[y-3]?.getD 0
    else if x = n+2 then b.rank[y]?.getD 0 else 0⟩

def field (f : Mask) (off k : ℕ) : Planes :=
  (List.range k).map fun j => f (off+j)

def unpack (n : ℕ) (D : Batch) : Bank where
  active := D.active
  a := D.data
  hi x := field (D.data x) n 2
  b x := field (D.data x) (n+2) 3
  cap p := field (D.data n) (if p then 5 else 0) 5
  loss := field (D.data (n+1)) 0 3
  sur := field (D.data (n+1)) 3 6
  prev := D.data n 10
  rank := field (D.data (n+2)) 0 7

def frameMarks (n : ℕ) (D : Batch) : Mask := fun x => D.data x (n+5)

theorem valid_unpack (n : ℕ) (D : Batch) : ValidBank n (unpack n D) := by
  constructor <;> simp [unpack, field]

theorem same_value {i j : ℕ} {u v : Planes} (l : u.length = v.length)
    (same : ∀ x < u.length, digit i (u[x]?.getD 0) = digit j (v[x]?.getD 0)) :
    value i u = value j v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [value]
  | cons a u ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      have e : digit i a = digit j b := same 0 (by simp)
      have e' := ih l (fun x hx => same (x+1) (by simp [hx]))
      rw [value,value,e,e']

theorem field_value {i j off k : ℕ} {f : Mask} {v : Planes} (l : v.length = k)
    (same : ∀ x < k, digit i (f (off+x)) = digit j (v[x]?.getD 0)) :
    value i (field f off k) = value j v := by
  apply same_value (by simp [field,l])
  intro x hx
  simp only [field,List.length_map,List.length_range] at hx
  simpa [field,List.getElem?_eq_getElem,hx] using same x hx
variable {n i j : ℕ} {s : State} {b : Bank} {w : Mask} {D : Batch}

def rowAt (D : Batch) (i : ℕ) : Matrix := fun x y => digit i (D.data x y)

theorem Represents.packed (r : Represents n i s b) (w : Mask) :
    Carries (n+6) (rowAt (frame n b w) i) (frame n b w) i :=
  ⟨r.live,fun _ _ _ _ => rfl⟩

theorem Represents.unpacked (r : Represents n i s b) (v : ValidBank n b) (hn : 5 ≤ n)
    (t : Carries (n+6) (rowAt (frame n b w) i) D j) :
    Represents n j s (unpack n D) ∧ ∀ x < n, digit j (frameMarks n D x) = digit i (w x) := by
  refine ⟨⟨t.live,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x hx y hy
    rw [← r.a x hx y hy]
    simpa [unpack,rowAt,frame,hx,hy] using t.same x (by omega) y (by omega)
  · intro x hx
    rw [← r.hi x hx]
    apply field_value (v.hi x hx)
    intro k hk
    rw [t.same x (by omega) _ (by omega)]
    simp [rowAt,frame,hx,show n+k<n+2 by omega]
  · intro x hx
    rw [← r.b x hx]
    apply field_value (v.b x hx)
    intro k hk
    rw [t.same x (by omega) _ (by omega)]
    simp [rowAt,frame,hx,show ¬ n+2+k<n by omega,show n+2+k<n+5 by omega]
  · intro p
    rw [← r.cap p]
    apply field_value (v.cap p)
    intro k hk
    cases p <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rw [t.same n (by omega) _ (by omega)]
      simp [rowAt,frame,hk]
    · rw [t.same n (by omega) _ (by omega)]
      simp [rowAt,frame,show 5+k<10 by omega]
  · rw [← r.loss]
    apply field_value v.loss
    intro k hk
    rw [t.same _ (by omega) _ (by omega)]
    simp [rowAt,frame,hk]
  · rw [← r.sur]
    apply field_value v.sur
    intro k hk
    rw [t.same _ (by omega) _ (by omega)]
    simp [rowAt,frame]
  · rw [← r.prev]
    have e := t.same n (by omega) 10 (by omega)
    simp [digit,rowAt,frame] at e
    change (D.data n 10).testBit j = b.prev.testBit i
    cases h : (D.data n 10).testBit j <;> cases u : b.prev.testBit i <;> simp_all only [Bool.toNat_true,Bool.toNat_false,Nat.zero_ne_one,Nat.one_ne_zero]
  · rw [← r.rank]
    apply field_value v.rank
    intro k hk
    rw [t.same _ (by omega) _ (by omega)]
    simp [rowAt,frame]
  · intro x hx
    simpa [frameMarks,rowAt,frame,hx] using t.same x (by omega) (n+5) (by omega)

theorem Represents.grouped (r : Represents n i s b) (v : ValidBank n b) (hn : 5 ≤ n)
    (assignment : ℕ → Bool) {depth size starts : ℕ} {cs : Tape}
    (links : groupCheck (n+6) depth size starts (frame n b w) cs = true) :
    let C := stage depth size starts (frame n b w)
    ∃ j, Represents n j s (unpack n C) ∧
      (∀ x < n, digit j (frameMarks n C x) = digit i (w x)) ∧ Meets assignment j cs := by
  simp only [groupCheck,Bool.and_eq_true] at links
  obtain ⟨j,r'⟩ := (r.packed w).follow links.1
  obtain ⟨k,p,q⟩ := r'.linked assignment links.2
  exact ⟨k,(r.unpacked v hn p).1,(r.unpacked v hn p).2,q⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

/-- The first four pivot variables select the two degrees. All later
variables correspond to individual incidences of the new vertex. -/
def tag (k d j : ℕ) : Bool :=
  if j < 2 then k.testBit j else (d-5).testBit (j-2)

def assign (n k d : ℕ) (t : Mask) (x : ℕ) : Bool :=
  if x < n then decide (t x = 1) else tag k d (x-n)

def options (n u : ℕ) (cs : Tape) (allow : Matrix) : Matrix :=
  fun k d => allow k d &&& allN u 4 fun j =>
    inv u (readCol (if tag k d j then Column.lo else Column.hi) (n+j) cs)

def clashes (n : ℕ) (f : Mask) :=
  anyN n fun x => f x &&& anyN x f

def forked (O : Matrix) :=
  clashes 4 (fun k => anyN 4 fun z => O k (5+z)) |||
  anyN 4 (fun k => clashes 4 fun z => O k (5+z))

def selectBits (O f : Matrix) :=
  anyN 4 fun k => anyN 4 fun z => O k (5+z) &&& f k (5+z)

def selectWord : Matrix → Matrix → ℕ → ℕ → Planes
  | _,_,_,0 => []
  | O,f,u,len+1 => (selectBits O fun k d => if f k d % 2 = 1 then u else 0) ::
    selectWord O (fun k d => f k d / 2) u len

structure Chosen (i k d : ℕ) (O : Matrix) : Prop where
  kb : k < 4
  db : 5 ≤ d
  de : d ≤ 8
  hit : holds i (O k d)
  only : ∀ x < 4, ∀ z < 4, holds i (O x (5+z)) → x = k ∧ 5+z = d
variable {i k d u n : ℕ} {t : Mask} {cs : Tape} {allow O : Matrix}

theorem option_hit (m : Meets (assign n k d t) i cs) (live : holds i u)
    (a : holds i (allow k d)) : holds i (options n u cs allow k d) := by
  rw [options,holds_and,holds_all live]
  refine ⟨a,fun j _ => ?_⟩
  have l := m.low (n+j)
  have h := m.high live (n+j)
  simp only [assign,Nat.not_lt.mpr (Nat.le_add_right n j),↓reduceIte,
    Nat.add_sub_cancel_left] at l h
  cases e : tag k d j
  · rw [holds_inv live,holds_digit]
    simp [e] at l
    simpa using (show digit i (readCol Column.hi (n+j) cs) ≠ 1 by omega)
  · simp [e] at h
    simp only [↓reduceIte,holds_digit]
    exact Nat.le_antisymm (digit_le _ _) h

theorem isolated {f : Mask} {x y : ℕ} (a : ¬holds i (clashes n f))
    (hx : x<n) (hy : y<n) (px : holds i (f x)) (py : holds i (f y)) : x=y := by
  apply le_antisymm <;> apply le_of_not_gt
  · exact fun h => a ((holds_any _ _ _).mpr ⟨x,hx,(holds_and _ _ _).mpr
      ⟨px,(holds_any _ _ _).mpr ⟨y,h,py⟩⟩⟩)
  · exact fun h => a ((holds_any _ _ _).mpr ⟨y,hy,(holds_and _ _ _).mpr
      ⟨py,(holds_any _ _ _).mpr ⟨x,h,px⟩⟩⟩)

theorem chosen_of (kb : k < 4) (db : 5 ≤ d) (de : d ≤ 8)
    (hit : holds i (O k d)) (single : ¬holds i (forked O)) : Chosen i k d O := by
  rw [forked,holds_or,not_or] at single
  have z0 : d-5<4 := by omega
  have hit' : holds i (O k (5+(d-5))) := by rwa [Nat.add_sub_of_le db]
  refine ⟨kb,db,de,hit,?_⟩
  intro x hx z hz p
  have eq := isolated single.1 hx kb ((holds_any _ _ _).mpr ⟨z,hz,p⟩)
    ((holds_any _ _ _).mpr ⟨d-5,z0,hit'⟩)
  subst x
  have b : ¬holds i (clashes 4 fun j => O k (5+j)) :=
    fun h => single.2 ((holds_any _ _ _).mpr ⟨k,kb,h⟩)
  have := isolated b hz z0 p hit'
  exact ⟨rfl,by omega⟩

theorem Chosen.eq (c : Chosen i k d O) (f : Matrix) :
    holds i (selectBits O f) ↔ holds i (f k d) := by
  simp only [selectBits,holds_any,holds_and]
  constructor
  · rintro ⟨x,hx,z,hz,m,p⟩
    obtain ⟨e,e'⟩ := c.only x hx z hz m
    rwa [e,e'] at p
  · intro h
    exact ⟨k,c.kb,d-5,by have := c.de; omega,by rw [Nat.add_sub_of_le c.db]; exact c.hit,
      by rwa [Nat.add_sub_of_le c.db]⟩

theorem Chosen.bit (c : Chosen i k d O) (f : Matrix) :
    digit i (selectBits O f) = digit i (f k d) := by
  have e := c.eq f
  rw [holds_digit,holds_digit] at e
  have := digit_le i (selectBits O f)
  have := digit_le i (f k d)
  omega

theorem selectWord_length (O f : Matrix) (u len : ℕ) :
    (selectWord O f u len).length = len := by
  induction len generalizing f <;> simp [selectWord, *]

theorem Chosen.word (c : Chosen i k d O) (f : Matrix) (live : holds i u)
    {len : ℕ} (lt : f k d < 2^len) :
    value i (selectWord O f u len) = f k d := by
  induction len generalizing f with
  | zero => simp [selectWord,value]; omega
  | succ len ih =>
    rw [Nat.pow_succ] at lt
    rw [selectWord,value,c.bit,ih _ (by omega)]
    have hu : u.testBit i = true := live
    split <;> simp only [digit,hu,Nat.zero_testBit,Bool.toNat_true,Bool.toNat_false] <;> omega
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

def pop5 (n : ℕ) (f : Mask) := counter 4 ((List.range n).map f)

theorem pop5_length (n : ℕ) (f : Mask) : (pop5 n f).length = 5 :=
  counter_length _ _

theorem pop5_value (i : ℕ) {n : ℕ} (lt : n < 32) (f : Mask) :
    value i (pop5 n f) = mass n ((fun j => digit i (f j))) := by
  have b := mass_le (n:=n) (f:=(fun j => digit i (f j))) (k:=1) (fun _ _ => digit_le _ _)
  have v : mass n ((fun j => digit i (f j))) < 32 := by omega
  unfold mass at v ⊢
  unfold pop5
  rw [counter_value]
  · simp [List.map_map,Function.comp_def]
  · simpa [List.map_map,Function.comp_def] using v

def quota (n : ℕ) (M : Mask) (p : Planes) (r : Row) : Row :=
  let free := below (pop5 n (fun x => r.lo x &&& M x)) p
  ⟨r.lo,fun x => minus (r.hi x) (minus (M x) (r.lo x ||| free))⟩

def fixTotal (n u : ℕ) (p : Planes) (r : Row) : Row :=
  let full := inv u (below p (pop5 n r.hi))
  let free := below (pop5 n r.lo) p
  ⟨fun x => r.lo x ||| (r.hi x &&& full),fun x => r.hi x &&& (r.lo x ||| free)⟩

def excess (n : ℕ) (M : Mask) (p : Planes) (r : Row) :=
  below p (pop5 n (fun x => r.lo x &&& M x))

def invalid (n : ℕ) (p : Planes) (r : Row) :=
  below (pop5 n r.hi) p ||| below p (pop5 n r.lo) |||
  anyN n (fun x => minus (r.lo x) (r.hi x))
variable {i n u : ℕ} {t M : Mask} {p : Planes} {r : Row}

def weight (n i : ℕ) (M t : Mask) :=
  mass n (fun x => t x * digit i (M x))

theorem weigh_le (c : Contains n i t r) (M : Mask) :
    ∀ x < n, digit i (r.lo x &&& M x) ≤ t x * digit i (M x) := by
  intro x hx
  have := c.low x hx
  rw [digit_and]
  rcases Nat.eq_zero_or_pos (digit i (M x)) with e|e
  · simp [e]
  · have := digit_le i (M x)
    rw [show digit i (M x) = 1 by omega,Nat.mul_one]
    omega

theorem quota_ok (c : Contains n i t r) (lt : n<32) (l : p.length=5)
    (bound : weight n i M t ≤ value i p) : Contains n i t (quota n M p r) := by
  refine ⟨c.low,?_⟩
  intro x hx
  by_cases z : t x = 0
  · simp [z]
  have h := c.high x hx
  have := digit_le i (r.hi x)
  have e : t x = 1 := by omega
  rw [e]
  apply le_of_eq
  symm
  rw [← holds_digit,quota,holds_minus]
  refine ⟨(holds_digit _ _).mpr (by omega),?_⟩
  rw [holds_minus,holds_or,holds_digit,holds_digit,holds_below _ ((pop5_length _ _).trans l.symm),
    pop5_value _ lt]
  rintro ⟨mt,bad⟩
  apply bad
  right
  apply lt_of_lt_of_le _ bound
  apply mass_strict (weigh_le c M) hx
  have lo := not_or.mp bad
  have := digit_le i (r.lo x)
  rw [digit_and,mt,e]
  omega

theorem quota_pass (c : Contains n i t r) (lt : n<32) (l : p.length=5)
    (bound : weight n i M t ≤ value i p) : ¬ holds i (excess n M p r) := by
  rw [excess,holds_below _ (l.trans (pop5_length _ _).symm),pop5_value _ lt]
  exact not_lt_of_ge ((mass_mono (weigh_le c M)).trans bound)

theorem total_ok (c : Contains n i t r) (live : holds i u)
    (lt : n<32) (l : p.length=5) (sum : mass n t = value i p) :
    Contains n i t (fixTotal n u p r) := by
  constructor
  · intro x hx
    simp only [fixTotal,digit_or,digit_and]
    refine Nat.max_le.mpr ⟨c.low _ hx,?_⟩
    by_cases h : holds i (inv u (below p (pop5 n r.hi)))
    · rw [holds_inv live,holds_below _ (l.trans (pop5_length _ _).symm),
        pop5_value _ lt] at h
      have e := mass_exact c.high ((le_of_not_gt h).trans sum.ge) hx
      omega
    · rw [holds_digit] at h
      have := digit_le i (inv u (below p (pop5 n r.hi)))
      omega
  · intro x hx
    simp only [fixTotal,digit_or,digit_and]
    refine Nat.le_min.mpr ⟨c.high _ hx,?_⟩
    by_cases h : holds i (below (pop5 n r.lo) p)
    · rw [holds_digit] at h
      have := Nat.le_trans (c.high _ hx) (digit_le _ _)
      omega
    · rw [holds_below _ ((pop5_length _ _).trans l.symm),pop5_value _ lt] at h
      have e := mass_exact c.low (sum.trans_le (le_of_not_gt h)) hx
      omega

theorem total_pass (c : Contains n i t r) (lt : n<32) (l : p.length=5)
    (sum : mass n t = value i p) : ¬ holds i (invalid n p r) := by
  simp only [invalid,holds_or,holds_any,holds_minus,not_or]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [holds_below _ ((pop5_length _ _).trans l.symm),pop5_value _ lt]
    exact not_lt_of_ge (sum.symm.trans_le (mass_mono c.high))
  · rw [holds_below _ (l.trans (pop5_length _ _).symm),pop5_value _ lt]
    exact not_lt_of_ge ((mass_mono c.low).trans sum.le)
  · rintro ⟨x,hx,e,f⟩
    have := c.hit hx e
    have := c.miss hx f
    omega
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

def knownRoot (b : Bank) (x : ℕ) :=
  below (b.hi x) (literal 2 b.active 1)

def underTwo (b : Bank) (x : ℕ) :=
  below (b.hi x) (literal 2 b.active 2)

def possible (b : Bank) (x : ℕ) :=
  below (literal 3 b.active 0) (b.b x)

def veto (n : ℕ) (b : Bank) (x : ℕ) :=
  knownRoot b x ||| (underTwo b x &&& anyN n (fun y => b.a x y &&& knownRoot b y))

def seed (n : ℕ) (b : Bank) (O : Matrix) (force : ℕ → Matrix) (cs : Tape) : Row :=
  let r := raw b.active cs
  let five := selectBits O (fun _ d => if d=5 then b.active else 0)
  ⟨fun x => r.lo x ||| selectBits O (fun k d => force k d x),
   fun x => minus (r.hi x &&& possible b x) (five &&& veto n b x)⟩

def countW (u : ℕ) (O : Matrix) := selectWord O (fun k _ => 3-k) u 5
def countR (u : ℕ) (O : Matrix) :=
  selectWord O (fun _ d => if d=6 then 1 else 31) u 5
def countT (u : ℕ) (O : Matrix) := selectWord O (fun k d => d-k) u 5
variable {n i k d : ℕ} {s : State} {b : Bank} {w t W : Mask} {cs : Tape}

  {O : Matrix} {force : ℕ → Matrix} {r : Row}

theorem Represents.rootBit (g : Represents n i s b) (v : ValidBank n b) {x : ℕ} (hx : x < n) :
    holds i (knownRoot b x) ↔ s.hi x = 0 := by
  rw [knownRoot,holds_below _ ((v.hi x hx).trans (literal_length _ _ _).symm),
    g.hi _ hx,literal_value g.live _ _ (by decide)]
  omega

theorem Pick.clear (p : Pick n k d s w t) (g : Represents n i s b)
    (v : ValidBank n b) (five : d = 5) {x : ℕ} (hx : x < n) (e : t x = 1) :
    ¬ holds i (veto n b x) := by
  simp only [veto,holds_or,holds_and,holds_any,not_or]
  have nz := p.root five x hx e
  refine ⟨fun h => nz ((g.rootBit v hx).mp h),?_⟩
  rintro ⟨h,y,hy,a,z⟩
  rw [underTwo,holds_below _ ((v.hi _ hx).trans (literal_length _ _ _).symm),
    g.hi _ hx,literal_value g.live _ _ (by decide)] at h
  rw [holds_digit,g.a _ hx _ hy] at a
  exact p.parent five x hx e (by omega) y hy a ((g.rootBit v hy).mp z)

theorem Pick.start (p : Pick n k d s w t) (g : Represents n i s b)
    (v : ValidBank n b) (c : Chosen i k d O) (m : Meets (assign n k d t) i cs)
    (forced : ∀ x < n, holds i (force k d x) → t x = 1) :
    Contains n i t (seed n b O force cs) := by
  have bin (x : ℕ) (hx : x<n) : (assign n k d t x).toNat = t x := by
    rw [assign,if_pos hx]
    have := p.bin x hx
    by_cases u : t x = 1
    · simp [u]
    · simp [show t x = 0 by omega]
  have h := raw_contains m g.live bin
  constructor
  · intro x hx
    rw [seed,digit_or,c.bit]
    refine Nat.max_le.mpr ⟨h.low _ hx,?_⟩
    have := forced x hx
    rw [holds_digit] at this
    have := digit_le i (force k d x)
    omega
  · intro x hx
    by_cases e : t x = 0
    · simp [e]
    have z := p.bin x hx
    have u := h.high x hx
    have := digit_le i ((raw b.active cs).hi x)
    have te : t x = 1 := by omega
    rw [te]
    apply le_of_eq
    symm
    rw [← holds_digit,seed,holds_minus,holds_and,holds_and,c.eq]
    refine ⟨⟨(holds_digit _ _).mpr (by omega),?_⟩,?_⟩
    · rw [possible,holds_below _ ((literal_length _ _ _).trans (v.b _ hx).symm),
        g.b _ hx,literal_value g.live _ _ (by decide)]
      have := p.cap x hx
      omega
    · rintro ⟨five,hit⟩
      by_cases q : d=5
      · exact p.clear g v q hx te hit
      · simp [q,holds] at five

theorem Pick.boundW (p : Pick n k d s w t) (g : Represents n i s b)
    (c : Chosen i k d O) (same : ∀ x<n, digit i (W x)=w x) :
    weight n i W t ≤ value i (countW b.active O) := by
  rw [countW,c.word _ g.live (by omega),weight,
    mass_congr (g:=fun x => t x * w x) (fun x hx => by rw [same x hx])]
  have := p.mark
  omega

theorem Pick.boundR (p : Pick n k d s w t) (g : Represents n i s b)
    (v : ValidBank n b) (c : Chosen i k d O) (lt : n < 32) :
    weight n i (knownRoot b) t ≤ value i (countR b.active O) := by
  rw [countR,c.word _ g.live (by split <;> decide),weight]
  split
  · rename_i q
    refine le_trans (mass_mono ?_) (p.light q)
    intro x hx
    have e := g.rootBit v hx
    rw [holds_digit] at e
    have := digit_le i (knownRoot b x)
    split
    · rw [show digit i (knownRoot b x) = 1 by omega,Nat.mul_one]
    · rw [show digit i (knownRoot b x) = 0 by omega,Nat.mul_zero]
  · refine le_trans (mass_le (k:=1) ?_) (by omega)
    intro x hx
    exact Nat.mul_le_mul (p.bin _ hx) (digit_le _ _)

theorem Pick.boundT (p : Pick n k d s w t) (g : Represents n i s b)
    (c : Chosen i k d O) : mass n t = value i (countT b.active O) := by
  have := p.de
  rw [countT,c.word _ g.live (by omega)]
  have := p.degree
  omega
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

def solveRow (n : ℕ) (b : Bank) (W : Mask) (O : Matrix) (force : ℕ → Matrix)
    (cs : Tape) : Row :=
  let r := seed n b O force cs
  let r := quota n W (countW b.active O) r
  let r := quota n (knownRoot b) (countR b.active O) r
  fixTotal n b.active (countT b.active O) r

def oldRow (n : ℕ) (b : Bank) (r : Row) :=
  b.prev &&& lexGate n r.hi (b.a (n-1)) 0

def denied (n : ℕ) (b : Bank) (W : Mask) (O : Matrix) (r : Row) :=
  excess n W (countW b.active O) r |||
  excess n (knownRoot b) (countR b.active O) r |||
  invalid n (countT b.active O) r ||| oldRow n b r

def running (b : Bank) (O : Matrix) :=
  b.active &&& anyN 4 (fun k => anyN 4 fun z => O k (5+z))

def accepted (n : ℕ) (b : Bank) (W : Mask) (O : Matrix) (r : Row) :=
  minus (running b O) (denied n b W O r)

def checked (n : ℕ) (b : Bank) (W : Mask) (O : Matrix) (r : Row) :=
  (b.active &&& forked O == 0) &&
  (accepted n b W O r &&& rowDone n r == 0)

theorem digits_eq_numeral (n : ℕ) (f : Mask) : digits n f = numeral n f := by
  induction n with
  | zero => simp [digits,numeral]
  | succ n ih => rw [digits,numeral_next,ih]
variable {n i k d : ℕ} {s : State} {b : Bank} {w t W : Mask} {cs : Tape}

  {O allow : Matrix} {force : ℕ → Matrix} {r : Row}

theorem Pick.order (p : Pick n k d s w t) (g : Represents n i s b)
    (hn : 0<n) (c : Contains n i t r) : ¬ holds i (oldRow n b r) := by
  rw [oldRow,holds_and]
  rintro ⟨h,q⟩
  have cmp := (lexGate_true _ _ _ _ _ q).resolve_right (fun a => holds_empty rfl a.2)
  have e : s.prev = true := g.prev.symm.trans h
  have l := p.prev e
  rw [← digits_eq_numeral,← digits_eq_numeral] at l
  have hi := digits_mono c.high
  have low : digits n (LaneCover.marks i (b.a (n-1))) ≤ digits n (s.a (n-1)) :=
    digits_mono (fun y hy => (g.a _ (by omega) _ hy).le)
  exact not_lt_of_ge (low.trans (l.trans hi)) cmp

theorem Pick.solve (p : Pick n k d s w t) (g : Represents n i s b)
    (v : ValidBank n b) (c : Chosen i k d O) (lt : n<32)
    (m : Meets (assign n k d t) i cs) (same : ∀ x<n, digit i (W x)=w x)
    (forced : ∀ x < n, holds i (force k d x) → t x = 1) :
    Contains n i t (solveRow n b W O force cs) := by
  have a := p.start g v c m forced
  have b' := quota_ok a lt (selectWord_length _ _ _ _) (p.boundW g c same)
  have c' := quota_ok b' lt (selectWord_length _ _ _ _) (p.boundR g v c lt)
  exact total_ok c' g.live lt (selectWord_length _ _ _ _) (p.boundT g c)

theorem Pick.pass (p : Pick n k d s w t) (g : Represents n i s b)
    (v : ValidBank n b) (c : Chosen i k d O) (hn : 0<n) (lt : n<32)
    (same : ∀ x<n, digit i (W x)=w x) (a : Contains n i t r) :
    holds i (accepted n b W O r) := by
  simp only [accepted,running,holds_minus,holds_and,holds_any,denied,holds_or,not_or]
  refine ⟨⟨g.live,k,p.kb,d-5,by have := p.de; omega,?_⟩,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [Nat.add_sub_of_le p.db]
    exact c.hit
  · exact quota_pass a lt (selectWord_length _ _ _ _) (p.boundW g c same)
  · exact quota_pass a lt (selectWord_length _ _ _ _) (p.boundR g v c lt)
  · exact total_pass a lt (selectWord_length _ _ _ _) (p.boundT g c)
  · exact p.order g hn a

theorem Pick.decode (p : Pick n k d s w t) (g : Represents n i s b)
    (v : ValidBank n b) (hn : 0<n) (lt : n<32)
    (m : Meets (assign n k d t) i cs) (same : ∀ x<n, digit i (W x)=w x)
    (a : holds i (allow k d)) (forced : ∀ x < n, holds i (force k d x) → t x = 1)
    (eo : O = options n b.active cs allow) (er : r = solveRow n b W O force cs)
    (ok : checked n b W O r = true) :
    Chosen i k d O ∧ holds i (accepted n b W O r) ∧ ∀ x<n, digit i (r.lo x) = t x := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at ok
  have hit : holds i (O k d) := by
    rw [eo]
    exact option_hit m g.live a
  have c := chosen_of p.kb p.db p.de hit
    (fun h => holds_empty ok.1 ((holds_and _ _ _).mpr ⟨g.live,h⟩))
  have z : Contains n i t r := by
    rw [er]
    exact p.solve g v c lt m same forced
  have live := p.pass g v c hn lt same z
  exact ⟨c,live,z.exactRow (fun h => holds_empty ok.2 ((holds_and _ _ _).mpr ⟨live,h⟩))⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

/-- Subtract one under a lane mask. -/
def borrow : Planes → ℕ → Planes
  | [],_ => []
  | a::as,m => (a ^^^ m) :: borrow as (minus m a)

theorem borrow_length (a : Planes) (m : ℕ) : (borrow a m).length = a.length := by
  induction a generalizing m <;> simp [borrow, *]

theorem borrow_value (i : ℕ) (a : Planes) (m : ℕ) (ok : digit i m ≤ value i a) :
    value i (borrow a m) = value i a - digit i m := by
  induction a generalizing m with
  | nil => simp [borrow,value]
  | cons x xs ih =>
    have eq : digit i (x ^^^ m) + digit i m = digit i x + 2 * digit i (minus m x) := by
      simp only [digit,minus,Nat.testBit_xor,Nat.testBit_and]
      cases x.testBit i <;> cases m.testBit i <;> decide
    rw [value] at ok
    have := digit_le i (x ^^^ m)
    have := digit_le i m
    have := digit_le i x
    have := digit_le i (minus m x)
    rw [borrow,value,value,ih _ (by omega)]
    omega

def changeSur (b : Bank) (O : Matrix) :=
  let lower := selectBits O fun _ d => if 7 ≤ d then b.active else 0
  let twice := selectBits O fun _ d => if d = 8 then b.active else 0
  let raise := selectBits O fun _ d => if d = 5 then b.active else 0
  adder (borrow (borrow b.sur lower) twice) (emptyWord 6) raise

def changeLoss (b : Bank) (O : Matrix) :=
  adder b.loss (selectWord O (fun k _ => 3-k) b.active 3) 0

def advance (n : ℕ) (b : Bank) (W : Mask) (O : Matrix) (T : Mask)
    (active : ℕ) (cap : Bool → Planes) : Bank where
  active := active
  a x y := if x=n then (if y=n then 0 else T y) else if y=n then T x else b.a x y
  hi x := if x=n then selectWord O (fun _ d => d-5) b.active 2 else b.hi x
  b x := if x=n then selectWord O (fun k _ => k) b.active 3 else borrow (b.b x) (T x)
  cap := cap
  loss := changeLoss b O
  sur := changeSur b O
  prev := minus b.active (anyN n W)
  rank := b.rank
variable {n i k d active : ℕ} {s : State} {b : Bank} {w t W T : Mask}

  {O : Matrix} {h : Bool → ℕ} {cap : Bool → Planes}

theorem valid_advance (v : ValidBank n b) (hc : ∀ p, (cap p).length=5) :
    ValidBank (n+1) (advance n b W O T active cap) := by
  refine ⟨?_,?_,hc,?_,?_,v.rank⟩
  · intro x hx
    simp only [advance]
    split
    · exact selectWord_length _ _ _ _
    · exact v.hi x (by omega)
  · intro x hx
    simp only [advance]
    split
    · exact selectWord_length _ _ _ _
    · rw [borrow_length,v.b x (by omega)]
  · simp only [advance,changeLoss]
    rw [adder_length _ _ _ (by rw [v.loss,selectWord_length]),v.loss]
  · simp only [advance,changeSur]
    rw [adder_length _ _ _ (by simp [borrow_length,v.sur,emptyWord]),borrow_length,
      borrow_length,v.sur]

theorem Represents.newLoss (g : Represents n i s b) (v : ValidBank n b)
    (c : Chosen i k d O) (ok : s.loss+(3-k)<8) :
    value i (changeLoss b O) = s.loss+(3-k) := by
  have w := c.word (fun k _ => 3-k) g.live (len:=3) (by omega)
  have a : digit i 0 = 0 := by simp [digit]
  rw [changeLoss,adder_value _ _ _ _ (by rw [v.loss,selectWord_length])
    (by rw [g.loss,w,a,v.loss]; omega),g.loss,w,a,Nat.add_zero]

theorem Represents.newSur (g : Represents n i s b) (v : ValidBank n b)
    (c : Chosen i k d O) (low : 24 ≤ s.sur) (ok : s.sur+6-d < 64) :
    value i (changeSur b O) = s.sur+6-d := by
  have q (f : ℕ → Bool) :
      digit i (selectBits O fun _ d => if f d then b.active else 0) = (f d).toNat := by
    rw [c.bit]
    have hi : b.active.testBit i = true := g.live
    cases f d <;> simp [digit,hi]
  have a := q (fun d => decide (7 ≤ d))
  have e := q (fun d => decide (d = 8))
  have r := q (fun d => decide (d = 5))
  simp only [decide_eq_true_eq] at a e r
  have db := c.db
  have de := c.de
  have lo1 : (decide (7 ≤ d)).toNat ≤ 1 := by cases decide (7 ≤ d) <;> decide
  have lo2 : (decide (d = 8)).toNat ≤ 1 := by cases decide (d = 8) <;> decide
  simp only [changeSur]
  rw [adder_value _ _ _ _ (by simp [borrow_length,v.sur,emptyWord])]
  all_goals
    rw [borrow_value _ _ _ (by rw [borrow_value _ _ _ (by rw [g.sur,a]; omega),e,g.sur,a]; omega),
      borrow_value _ _ _ (by rw [g.sur,a]; omega),g.sur,a,e,empty_value,r]
  · rcases (show d=5 ∨ d=6 ∨ d=7 ∨ d=8 by omega) with rfl|rfl|rfl|rfl <;> simp
    omega
  · rw [borrow_length,borrow_length,v.sur]
    rcases (show d=5 ∨ d=6 ∨ d=7 ∨ d=8 by omega) with rfl|rfl|rfl|rfl <;> simp <;> omega

def noMark (n : ℕ) (w : Mask) := !(List.range n).any fun x => w x == 1

theorem Represents.updated (g : Represents n i s b) (v : ValidBank n b)
    (p : Pick n k d s w t) (c : Chosen i k d O)
    (same : ∀ x<n, digit i (W x)=w x) (row : ∀ x<n, digit i (T x)=t x)
    (ok : s.loss+(3-k)<8) (low : 24≤s.sur) (hi : s.sur+6-d<64)
    (live : holds i active) (hc : ∀ q, value i (cap q)=h q) :
    Represents (n+1) i (evolve n k d s t (noMark n w) h) (advance n b W O T active cap) := by
  refine ⟨live,?_,?_,?_,hc,g.newLoss v c ok,g.newSur v c low hi,?_,g.rank⟩
  · intro x hx y hy
    simp only [advance,evolve]
    split
    · split
      · simp [digit]
      · exact row y (by omega)
    · split
      · exact row x (by omega)
      · exact g.a x (by omega) y (by omega)
  · intro x hx
    simp only [advance,evolve]
    split
    · exact c.word _ g.live (by have := p.de; omega)
    · exact g.hi x (by omega)
  · intro x hx
    simp only [advance,evolve]
    split
    · exact c.word _ g.live (by have := p.kb; omega)
    · have lt : x<n := by omega
      rw [borrow_value _ _ _ (by rw [g.b _ lt,row _ lt]; exact p.cap x lt),
        g.b _ lt,row _ lt]
  · apply Bool.eq_iff_iff.mpr
    change holds i (minus b.active (anyN n W)) ↔ noMark n w = true
    rw [holds_minus,and_iff_right g.live,holds_any]
    rw [noMark,Bool.not_eq_true',Bool.eq_false_iff,Ne,List.any_eq_true]
    simp only [List.mem_range,beq_iff_eq]
    simp only [holds_digit]
    constructor
    · rintro a ⟨x,hx,e⟩
      exact a ⟨x,hx,(same x hx).trans e⟩
    · rintro a ⟨x,hx,e⟩
      exact a ⟨x,hx,(same x hx).symm.trans e⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i k d : ℕ} {b : Bank} {O : Matrix} {cs : Tape}

def selectedCap (n : ℕ) (b : Bank) (O : Matrix) (P : Bool) : Planes :=
  field (fun j => selectBits O (fun k d => (topW n k d b P)[j]?.getD 0)) 0 5

lemma TopArgs.selected (e : TopArgs n i k d s b) (c : Chosen i k d O) (P : Bool) :
    value i (selectedCap n b O P) = capAt n s k d P := by
  rw [← (e.correct P).val]
  apply field_value (e.correct P).len
  intro j _
  rw [zero_add,c.bit]

def checkRow (n : ℕ) (b : Bank) (W : Mask) (cs : Tape) : Bool :=
  let O := options n b.active cs (allowW n b)
  let r := solveRow n b W O (forceW n b) cs
  checked n b W O r

def stream (n : ℕ) (b : Bank) (W : Mask) (cs : Tape) : Bank :=
  let O := options n b.active cs (allowW n b)
  let r := solveRow n b W O (forceW n b) cs
  advance n b W O r.lo (accepted n b W O r) (selectedCap n b O)

lemma stream_valid (v : ValidBank n b) (W : Mask) (cs : Tape) :
    ValidBank (n+1) (stream n b W cs) :=
  valid_advance v (fun _ => by simp [selectedCap,field])
namespace Scene
variable {G}

lemma upperSur (d0 : Scene G A H K R f n τ s) : s.sur ≤ 32+n := by
  have c : 5*K.card ≤ across G K H := by
    have h := sum_le_sum (s:=K) (f:=fun _ => 5) (g:=inside G H)
      (fun y hy => Level.strong_deg G d0.front.p.b d0.front.s (by decide) y (d0.front.sub hy))
    simpa [across,mul_comm] using h
  have := d0.sur
  have := d0.card
  omega
end Scene

lemma noMarks {V : Type} [LinearOrder V] {f : ℕ → V} (q : noMark n W = true) : selected f n W = ∅ := by
  have a : ∀ i<n, W i ≠ 1 := by simpa [noMark] using q
  apply eq_empty_of_forall_notMem
  intro y h
  obtain ⟨i,hi,p,_⟩ := select_get h
  exact a i hi p
namespace Scene
variable {G}

lemma output (d0 : Scene G A H K R f n τ s) (v : ValidBank n b) (g : Represents n i s b)
    (hn : n ≤ 18) {w : Mask} (q : Advice n s w)
    (xr : x ∈ R) (h : inside G R x + inside G (selected f n w) x ≤ 3)
    (l : ∀ y ∈ R, inside G R y + inside G (selected f n w) y ≤ 3 →
      numeral n (touch G f x) ≤ numeral n (touch G f y))
    (same : ∀ j<n, digit i (W j)=w j)
    (m : Meets (assign n (inside G R x) (inside G H x) (touch G f x)) i cs)
    (ok : checkRow n b W cs = true) :
    ∃ t : State, t.rank = s.rank ∧
      Scene G A H (insert x K) (R.erase x) (extendPoint n f x) (n+1) τ t ∧
      Represents (n+1) i t (stream n b W cs) := by
  have qk : inside G R x ≤ 3 := by omega
  have pk := d0.picked q xr h
  have nl : 7≤n := by rw [← d0.card]; exact d0.front.low
  have e : TopArgs n i (inside G R x) (inside G H x) s b :=
    ⟨g,v,qk,pk.db,pk.de,nl,hn,d0.surplus⟩
  have allow := e.allow.mpr (lt_of_lt_of_le (show 0<A.card by have := d0.front.p.ac; omega)
    (d0.allowed xr qk))
  have forc := fun j hj r => d0.force xr qk j hj ((e.force hj).mp r)
  obtain ⟨c,a,z⟩ := pk.decode g v (by omega) (by omega) m same allow forc rfl rfl ok
  have u := d0.next xr qk (free:=noMark n w) (d0.atCap xr qk) (by
    intro f0 y yr k
    apply l y yr
    rw [noMarks f0]
    simpa [inside] using k)
  refine ⟨_,?_,u,?_⟩
  · rfl
  exact g.updated v pk c same z
    (by
      have r := u.front.depth
      have := u.front.p.tau
      unfold Depth at r
      simp only [evolve] at r
      omega)
    d0.surplus (by have := d0.upperSur;omega) a (e.selected c)
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i j l a y z : ℕ} {b : Bank} {X Y I J : Mask}

def unique (n : ℕ) (X : Mask) := minus (anyN n X) (clashes n X)

structure Seat (n i : ℕ) (X : Mask) (x : ℕ) : Prop where
  lt : x<n
  test : ∀ j<n, holds i (X j) ↔ j=x

lemma unique_seat (a : holds i (unique n X)) : ∃ j, Seat n i X j := by
  rw [unique,holds_minus,holds_any] at a
  obtain ⟨⟨x,hx,px⟩,c⟩ := a
  refine ⟨x,hx,fun j hj => ⟨fun e => isolated c hj hx e px,?_⟩⟩
  rintro rfl
  exact px

def fetch (n : ℕ) (X F : Mask) := anyN n (fun j => X j &&& F j)

def neighbor (n : ℕ) (b : Bank) (X : Mask) (j : ℕ) :=
  fetch n X (fun l => b.a l j)

def light (b : Bank) (j : ℕ) := exactW b.active (b.hi j) (literal 2 b.active 1)

def common (n : ℕ) (b : Bank) (I J : Mask) (j : ℕ) :=
  neighbor n b I j &&& neighbor n b J j

def twins (n : ℕ) (b : Bank) (I J : Mask) :=
  let C := common n b I J
  unique n I &&& (unique n J &&& (fetch n J (neighbor n b I) &&&
    (fetch n I (light b) &&& (fetch n J (light b) &&&
    (anyN n (fun t => C t &&& knownRoot b t) ||| clashes n (fun t => C t &&& light b t))))))

lemma Seat.fetchAt (h : Seat n i X j) (F : Mask) :
    holds i (fetch n X F) ↔ holds i (F j) := by
  simp only [fetch,holds_any,holds_and]
  constructor
  · rintro ⟨l,hl,a,e⟩
    rwa [(h.test l hl).mp a] at e
  exact fun m => ⟨j,h.lt,(h.test j h.lt).mpr rfl,m⟩
namespace Scene
variable {G}

lemma mem (e : Scene G A H K R f n τ s) {x : ℕ} (h : x<n) : f x ∈ H := e.front.sub (e.labels.mem h)

lemma edgeAt (e : Scene G A H K R f n τ s) (r : Represents n i s b) (u : Seat n i X j) (h : l<n) :
    holds i (neighbor n b X l) ↔ G.Adj (f j) (f l) := by
  rw [neighbor,u.fetchAt,holds_digit,r.a j u.lt l h,e.a j u.lt l h,sees_one]

lemma lightAt (e : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (h : l<n) :
    holds i (light b l) ↔ inside G H (f l) = 6 := by
  have w : Word i 2 (b.hi l) (s.hi l) := ⟨v.hi l h,r.hi l h⟩
  have := e.hi l h
  exact (w.same (Word.lit r.live (show 1<2^2 by decide)) r.live).as (by omega)

lemma inject (e : Scene G A H K R f n τ s) {x y : ℕ} (hx : x<n) (hy : y<n) (u : f x=f y) : x=y :=
  e.inj (mem_range.mpr hx) (mem_range.mpr hy) u

lemma normal (e : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (I J : Mask) :
    ¬ holds i (twins n b I J) := by
  simp only [twins,holds_and,holds_or]
  rintro ⟨u,w,a,g,h,p⟩
  obtain ⟨j,m⟩ := unique_seat u
  obtain ⟨l,z⟩ := unique_seat w
  rw [z.fetchAt,e.edgeAt r m z.lt] at a
  rw [m.fetchAt,e.lightAt r v m.lt] at g
  rw [z.fetchAt,e.lightAt r v z.lt] at h
  have hj := e.mem m.lt
  have hl := e.mem z.lt
  rcases p with p|p
  · obtain ⟨t,ht,d⟩ := (holds_any _ _ _).mp p
    rw [holds_and,common,holds_and,e.edgeAt r m ht,e.edgeAt r z ht,r.rootBit v ht] at d
    have rt := e.sayRoot ht d.2
    exact level_indep G e.front.p.b (down_level G e.front.s rt) (by decide)
      (light_root G (e.mem ht) hj g d.1.1.symm) (light_root G (e.mem ht) hl h d.1.2.symm) a
  simp only [clashes,holds_any,holds_and,common] at p
  obtain ⟨t,ht,⟨⟨a1,a2⟩,a3⟩,y,hy,⟨b1,b2⟩,b3⟩ := p
  have hn := lt_trans hy ht
  have eq := e.front.p.noTwin e.front.s hj hl (e.mem ht) (e.mem hn) g h
    ((e.lightAt r v ht).mp a3) ((e.lightAt r v hn).mp b3)
    a ((e.edgeAt r m ht).mp a1) ((e.edgeAt r m hn).mp b1)
    ((e.edgeAt r z ht).mp a2) ((e.edgeAt r z hn).mp b2)
  exact hy.ne' (e.inject ht hn eq)
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i j l a y z : ℕ} {b : Bank} {X Y I J : Mask}

def afterOne (n : ℕ) (b : Bank) (Y : Mask) (j : ℕ) :=
  minus (exactW b.active (b.hi j) [neighbor n b Y j,0]) (Y j)

def couple (n : ℕ) (b : Bank) (Y X : Mask) :=
  unique n Y &&& (unique n X &&& (fetch n Y (knownRoot b) &&& fetch n X (afterOne n b Y)))

def reduced (n : ℕ) (b : Bank) (Y X : Mask) (j : ℕ) :=
  let v := neighbor n b Y j
  let w := neighbor n b X j
  minus (exactW b.active (b.hi j) [v ^^^ w,v &&& w]) (Y j ||| X j)

def gap (n : ℕ) (b : Bank) (Y X I J : Mask) :=
  let low := reduced n b Y X
  couple n b Y X &&& (unique n I &&& (unique n J &&&
    (fetch n J (neighbor n b I) &&& (fetch n I low &&& (fetch n J low &&&
      (inv b.active (fetch n I (possible b)) &&&
       inv b.active (anyN n (fun t => common n b I J t &&& low t))))))))

lemma pairValue (i v w : ℕ) :
    value i [v ^^^ w, v &&& w] = digit i v + digit i w := by
  simp only [value,digit,Nat.testBit_xor,Nat.testBit_and]
  cases v.testBit i <;> cases w.testBit i <;> decide
namespace Scene
variable {G}

lemma neigh (e : Scene G A H K R f n τ s) (r : Represents n i s b) (u : Seat n i X j) (h : l<n) :
    digit i (neighbor n b X l) = sees G (f j) (f l) := by
  have p := e.edgeAt r u h
  rw [holds_digit,← sees_one] at p
  have := digit_le i (neighbor n b X l)
  have := sees_le G (f j) (f l)
  omega

lemma distinct (e : Scene G A H K R f n τ s) {j l : ℕ} (hj : j<n) (hl : l<n) : f j ≠ f l ↔ j ≠ l :=
  ⟨fun a eq => a (congrArg f eq),fun a eq => a (e.inject hj hl eq)⟩

lemma lower (e : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b)
    (a : holds i (couple n b Y X)) :
    ∃ y x : ℕ, Seat n i Y y ∧ Seat n i X x ∧
      f y ∈ roots G H ∧ f x ∈ roots G (H.erase (f y)) := by
  simp only [couple,holds_and] at a
  obtain ⟨g,c,z,t⟩ := a
  obtain ⟨y,p⟩ := unique_seat g
  obtain ⟨x,q⟩ := unique_seat c
  rw [p.fetchAt,r.rootBit v p.lt] at z
  refine ⟨y,x,p,q,e.sayRoot p.lt z,?_⟩
  rw [q.fetchAt,afterOne,holds_minus,p.test x q.lt] at t
  have w : Word i 2 (b.hi x) (s.hi x) := ⟨v.hi x q.lt,r.hi x q.lt⟩
  have eq : Word i 2 [neighbor n b Y x,0] (sees G (f y) (f x)) := by
    refine ⟨rfl,?_⟩
    simp [value,e.neigh r p q.lt,show digit i 0=0 by simp [digit]]
  have l := (w.same eq r.live).mp t.1
  have := e.hi x q.lt
  have := inside_erase G (e.mem p.lt) (f x)
  unfold sees at l
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨(e.distinct q.lt p.lt).mpr t.2,e.mem q.lt⟩,by omega⟩

lemma low (e : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b)
    (p : Seat n i Y y) (q : Seat n i X z) (xj : f z ∈ H.erase (f y))
    (hj : j<n) : holds i (reduced n b Y X j) ↔
      f j ∈ roots G ((H.erase (f y)).erase (f z)) := by
  have w : Word i 2 (b.hi j) (s.hi j) := ⟨v.hi j hj,r.hi j hj⟩
  have u : Word i 2 [neighbor n b Y j ^^^ neighbor n b X j,
      neighbor n b Y j &&& neighbor n b X j] (sees G (f y) (f j) + sees G (f z) (f j)) :=
    ⟨rfl,by rw [pairValue,e.neigh r p hj,e.neigh r q hj]⟩
  simp only [reduced,holds_minus,holds_or,p.test _ hj,q.test _ hj,roots,
    mem_filter,mem_erase,e.distinct hj p.lt,e.distinct hj q.lt,e.mem hj,and_true]
  rw [show holds i (exactW _ _ _) ↔ _ from w.same u r.live]
  have a := inside_erase G (e.mem p.lt) (f j)
  have c := inside_erase G xj (f j)
  have := e.hi j hj
  unfold sees
  omega

lemma noGap (e : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (Y X I J : Mask) :
    ¬ holds i (gap n b Y X I J) := by
  simp only [gap,holds_and,holds_inv r.live]
  rintro ⟨c,ai,aj,m,a,bj,u,h⟩
  obtain ⟨y,z,p,q,ry,rx⟩ := e.lower r v c
  obtain ⟨j,g⟩ := unique_seat ai
  obtain ⟨l,o⟩ := unique_seat aj
  have xj := (mem_filter.mp rx).1
  rw [g.fetchAt,e.low r v p q xj g.lt] at a
  rw [o.fetchAt,e.low r v p q xj o.lt] at bj
  rw [o.fetchAt,e.edgeAt r g o.lt] at m
  rw [g.fetchAt,possible,holds_below _ (by rw [v.b j g.lt,literal_length]),
    literal_value r.live _ _ (by decide),r.b _ g.lt,e.b _ g.lt] at u
  obtain ⟨ja,jd⟩ := mem_filter.mp a
  obtain ⟨la,ld⟩ := mem_filter.mp bj
  have f0 := e.front.p
  have := f0.ac
  have := f0.n
  have s0 := down_level G (down_level G e.front.s ry) rx
  obtain ⟨w,wU,wd,jw,lw⟩ := low_triangle G f0.eight f0.bad
    (show Densest G A from f0.b.top 0 (by decide)) (by omega)
    (by rw [card_compl];omega) s0.size s0.edges (Level.strong_deg G f0.b s0 (by decide))
    ja la jd ld m
  have wk : w ∈ K := by
    by_contra bad
    apply u
    exact (inside_pos G).mpr ⟨w,by rw [e.front.rest]; exact mem_sdiff.mpr ⟨(mem_erase.mp (mem_erase.mp wU).2).2,bad⟩,jw⟩
  obtain ⟨t,ht,rfl⟩ := e.labels.get wk
  apply h
  refine (holds_any _ _ _).mpr ⟨t,ht,?_⟩
  rw [holds_and,common,holds_and,e.edgeAt r g ht,e.edgeAt r o ht,e.low r v p q xj ht]
  exact ⟨⟨jw,lw⟩,mem_filter.mpr ⟨wU,wd⟩⟩
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i j l a y z : ℕ} {b : Bank} {X Y I J : Mask}
variable {u m k : ℕ} {p : Planes} {F : ℕ → Planes}

lemma Word.masked (e : Word i k p m) (u : ℕ) :
    Word i k (hide u p) (digit i u * m) := by
  refine ⟨by simp [hide,e.len],?_⟩
  rw [hide_value,e.val]
  cases h : u.testBit i <;> simp [digit,holds,h]

def collect (n k : ℕ) (F : ℕ → Planes) :=
  addAll k ((List.range n).map F)

lemma wordCollect (h : ∀ j<n, Word i k (F j) (W j))
    (lim : mass n W < 2^k) : Word i k (collect n k F) (mass n W) := by
  have l : ∀ x ∈ (List.range n).map F, List.length x = k := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact (h j (List.mem_range.mp hj)).len
  have e : (((List.range n).map F).map (value i)).sum = mass n W := by
    rw [List.map_map]
    unfold mass
    congr 1
    exact List.map_congr_left (fun j hj => (h j (List.mem_range.mp hj)).val)
  exact ⟨addAll_length l,(addAll_value i l (e ▸ lim)).trans e⟩

def row5 (n : ℕ) (b : Bank) (W : Mask) (j : ℕ) := pop5 n (fun t => W t &&& b.a j t)
def double8 (n : ℕ) (b : Bank) (W : Mask) :=
  collect n 8 (fun j => pad 3 (hide (W j) (row5 n b W j)))
def border8 (n : ℕ) (b : Bank) (W : Mask) :=
  collect n 8 (fun j => pad 5 (hide (W j) (b.b j)))

def readMask (i : ℕ) (W : Mask) : Mask := fun j => digit i (W j)

lemma row5Word (r : Represents n i s b) (h : n<32) (W : Mask) (lj : j<n) :
    Word i 5 (row5 n b W j) (insideRow n (readMask i W) s.a j) := by
  refine ⟨pop5_length _ _,?_⟩
  rw [row5,pop5_value i h]
  apply mass_congr
  intro t ht
  rw [readMask,← r.a j lj t ht]
  simp only [digit,Nat.testBit_and]
  cases (W t).testBit i <;> cases (b.a j t).testBit i <;> decide

lemma borderWord (r : Represents n i s b) (v : ValidBank n b) (h : n≤19) (W : Mask) :
    Word i 8 (border8 n b W) (mass n (fun j => digit i (W j)*s.b j)) := by
  have a : ∀ j<n, Word i 3 (b.b j) (s.b j) := fun j hj => ⟨v.b j hj,r.b j hj⟩
  refine wordCollect (fun j hj => ((a j hj).masked (W j)).padded 5) ?_
  have c : ∀ j<n, digit i (W j)*s.b j ≤ 7 := by
    intro j hj
    have := (a j hj).small
    have u := Nat.mul_le_mul_right (s.b j) (digit_le i (W j))
    omega
  have := mass_le c
  omega

lemma readBits (i : ℕ) (W : Mask) : ∀ j<n, readMask i W j ≤ 1 := fun _ _ => digit_le _ _

lemma readCard (h : n<32) (i : ℕ) (W : Mask) :
    Word i 5 (pop5 n W) (mass n (readMask i W)) :=
  ⟨pop5_length _ _,pop5_value _ h _⟩

lemma Scene.degBound {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : Scene G A H K R f n τ s) (bits : ∀ j<n, W j≤1) (hj : j<n) :
    s.b j + insideRow n W s.a j ≤ 8 := by
  rw [e.b j hj,e.row bits hj]
  have := e.front.degree (f j)
  have := inside_mono G (e.subset W) (f j)
  have := inside_add G e.front.p.eight (f j) H
  omega

lemma Scene.doubleWord {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : Scene G A H K R f n τ s) (r : Represents n i s b) (h : n≤19) (W : Mask) :
    Word i 8 (double8 n b W) (doubleMass n (readMask i W) s.a) := by
  refine wordCollect (fun j hj => ((row5Word r (by omega) W hj).masked (W j)).padded 3) ?_
  have c : ∀ j<n, readMask i W j * insideRow n (readMask i W) s.a j ≤ 8 := by
    intro j hj
    have := e.degBound (readBits i W) hj
    have := Nat.mul_le_mul_right (insideRow n (readMask i W) s.a j)
      (readBits (n:=n) i W j hj)
    omega
  have := mass_le c
  omega
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i j l a y z : ℕ} {b : Bank} {X Y I J : Mask}
variable {u m k : ℕ} {p : Planes}

lemma Word.twice (e : Word i k p m) : Word i (k+1) (0::p) (2*m) :=
  ⟨by simp [e.len],by simp [value,e.val,digit]⟩

def ten (p : Planes) := adder (pad 4 (0::p)) (pad 2 (0::0::0::p)) 0

lemma tenWord (e : Word i 5 p m) : Word i 10 (ten p) (10*m) := by
  have := e.small
  have h := (e.twice.padded 4).add (e.twice.twice.twice.padded 2) (by omega)
  rw [show 2*m+2*(2*(2*m))=10*m by omega] at h
  exact h

def rowEnough (n : ℕ) (b : Bank) (W : Mask) (j : ℕ) :=
  inv b.active (below (adder (row5 n b W j) (pad 2 (b.b j)) 0) (literal 5 b.active 4))

def adviceMask (n : ℕ) (b : Bank) (W : Mask) :=
  let left := adder (ten (pop5 n W)) (literal 10 b.active 14) 0
  let x := adder (literal 10 b.active (4*n)) (pad 6 (0::b.loss)) 0
  let y := adder (pad 2 (double8 n b W)) (pad 1 (0::border8 n b W)) 0
  below left (adder x y 0) &&&
    (allN b.active n (fun j => inv b.active (W j) ||| rowEnough n b W j) &&&
      below b.loss (literal 3 b.active 6))
namespace Scene
variable {G}

lemma ready (e : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (h : n≤19) (W : Mask) (hj : j<n) :
    Test i (rowEnough n b W j) (4 ≤ s.b j + insideRow n (readMask i W) s.a j) := by
  have a : Word i 3 (b.b j) (s.b j) := ⟨v.b _ hj,r.b _ hj⟩
  have := e.degBound (readBits i W) hj
  have x := (row5Word r (by omega) W hj).add (a.padded 2) (by omega)
  exact ((Word.lit r.live (show 4<2^5 by decide)).le x r.live).as (by omega)

lemma advised (e : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (h : n≤19)
    (a : holds i (adviceMask n b W)) : Advice n s (readMask i W) ∧ R.Nonempty := by
  simp only [adviceMask,holds_and,holds_all r.live,holds_or,holds_inv r.live] at a
  have l : Word i 3 b.loss s.loss := ⟨v.loss,r.loss⟩
  refine ⟨⟨readBits _ _,?_,?_⟩,?_⟩
  · intro j hj m
    exact (e.ready r v h W hj).mp ((a.2.1 j hj).resolve_left
      (not_not.mpr ((holds_digit _ _).mpr m)))
  · have c := readCard (by omega : n<32) i W
    have := c.small
    have left := (tenWord c).add (Word.lit r.live (show 14<2^10 by decide)) (by omega)
    have := l.small
    have x := (Word.lit r.live (show 4*n<2^10 by omega)).add (l.twice.padded 6) (by omega)
    have d := e.doubleWord r h W
    have b0 := borderWord r v h W
    have := d.small
    have := b0.small
    have y := (d.padded 2).add (b0.twice.padded 1) (by omega)
    have lt := (left.less (x.add y (by omega))).mp a.1
    rw [← Nat.add_assoc] at lt
    exact lt
  · have := (l.less (Word.lit r.live (show 6<2^3 by decide))).mp a.2.2
    have d := e.front.depth
    unfold Depth at d
    exact card_pos.mp (by omega)
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i j l a y z : ℕ} {b : Bank} {X Y I J : Mask}

def isCore (n : ℕ) (b : Bank) (Q : Mask) :=
  anyN n Q &&& allN b.active n (fun j => inv b.active (Q j) |||
    inv b.active (below (row5 n b Q j) (literal 5 b.active 4)))

def coreTest (n : ℕ) (b : Bank) (Q : Mask) (C : Planes) (P : Bool) :=
  let x := adder (pad 3 (0::0::C)) (literal 10 b.active (14+2*P.toNat)) 0
  isCore n b Q &&& below (ten (pop5 n Q)) (adder x (pad 2 (double8 n b Q)) 0)
namespace Scene
variable {G}

lemma coreBound (e : Scene G A H K R f n τ s) (g : Represents n i s b) (h : n≤19) (a : holds i (isCore n b W)) :
    doubleMass n (readMask i W) s.a + 4*A.card + 10 + 2*τ ≤ 10*mass n (readMask i W) := by
  simp only [isCore,holds_and,holds_any,holds_all g.live,holds_or,holds_inv g.live] at a
  have co : Core G (selected f n (readMask i W)) := by
    obtain ⟨⟨j,hj,m⟩,low⟩ := a
    refine ⟨⟨f j,select_mem hj ((holds_digit _ _).mp m)⟩,?_⟩
    intro y hy
    obtain ⟨x,hx,w,rfl⟩ := select_get hy
    have u := (low x hx).resolve_left (not_not.mpr ((holds_digit _ _).mpr w))
    have c := row5Word g (by omega) W hx
    rw [← e.row (readBits i W) hx]
    exact le_of_not_gt (fun lt => u ((c.less (Word.lit g.live (show 4<2^5 by decide))).mpr lt))
  rw [e.double (readBits i W),e.labels.volume (readBits i W)]
  exact Orbit.Platform.headBound G e.front.p
    ((card_le_card (e.subset _)).trans ((card_le_card e.front.sub).trans e.front.s.size.le))
    ⟨_,Subset.rfl,co⟩

lemma coreTestBound (e : Scene G A H K R f n τ s) (g : Represents n i s b) (h : n≤19) {C : Planes} (len : C.length=5)
    (a : holds i (coreTest n b W C (τ==1))) : A.card ≤ value i C := by
  have tc : (τ==1).toNat = τ := by
    have := e.front.p.tau
    rcases (show τ=0 ∨ τ=1 by omega) with rfl|rfl <;> rfl
  have x : Word i 5 C (value i C) := ⟨len,rfl⟩
  have := x.small
  have := e.front.p.tau
  have y := (x.twice.twice.padded 3).add
    (Word.lit g.live (show 14+2*(τ==1).toNat<2^10 by omega)) (by omega)
  have d := e.doubleWord g h W
  have := d.small
  rw [coreTest,holds_and] at a
  have := ((tenWord (readCard (by omega : n<32) i W)).less
    (y.add (d.padded 2) (by omega))).mp a.2
  have := e.coreBound g h a.1
  omega
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot

/-- Dense input for one chunk. In order, the strict lower triangle,
five columns per known vertex, two caps, the comparison flag, loss,
surplus and rank. All declarations below accept arbitrary payloads. -/
def archive (n size : ℕ) (xs : List ℕ) : Batch :=
  let head := n*(n-1)/2
  let tail := head+5*n
  let get := fun (j : ℕ) => xs[j]?.getD 0
  ⟨width size, fun x y =>
    if x<n then
      if y<n then (table size xs).data x y
      else if y<n+5 then get (head+5*x+(y-n)) else 0
    else if x=n then (if y<11 then get (tail+y) else 0)
    else if x=n+1 then (if y<9 then get (tail+11+y) else 0)
    else if x=n+2 then (if y<7 then get (tail+20+y) else 0)
    else 0⟩

def package (n : ℕ) (b : Bank) := frame n b (fun _ => 0)

def portion (n start len : ℕ) (b : Bank) :=
  unpack n (parcel start len (package n b))

def compress (n depth w : ℕ) (b : Bank) :=
  unpack n (follow (compact depth 1 (width w) b.active) (package n b))
variable {n i j depth w : ℕ} {s : State} {b : Bank} {D : Batch}

theorem Represents.portion (r : Represents n i s b) (v : ValidBank n b) (hn : 5≤n)
    {start len : ℕ} (lo : start ≤ i) (hi : i < start+len) :
    Represents n (i-start) s (Pivot.portion n start len b) :=
  (r.unpacked v hn ((r.packed (fun _ => 0)).parcel lo hi)).1

theorem Represents.compress (r : Represents n i s b) (v : ValidBank n b) (hn : 5≤n)
    (ok : safe (compact depth 1 (width w) b.active) b.active = true) :
    ∃ j, Represents n j s (Pivot.compress n depth w b) := by
  obtain ⟨j,a⟩ := (r.packed (fun _ => 0)).follow ok
  exact ⟨j,(r.unpacked v hn a).1⟩

theorem Represents.relay (r : Represents n i s b) (v : ValidBank n b) (hn : 5≤n)
    (ok : equiv (n+6) (package n b) D = true) :
    Represents n i s (unpack n D) :=
  (r.unpacked v hn ((r.packed (fun _ => 0)).transfer ok)).1
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit

abbrev Shape := List ℕ × List ℕ

structure Display (H : Finset V) (l : List V) (s : Shape) : Prop where
  nodup : l.Nodup
  rows : s.1.length = l.length
  degrees : s.2.length = l.length
  bound : ∀ i, i < l.length → s.1[i]?.getD 0 < 2^l.length
  deg : ∀ i (hi : i < l.length), inside G H l[i] = s.2[i]?.getD 0
  adj : ∀ i (hi : i < l.length) j (hj : j < l.length),
    (s.1[i]?.getD 0).testBit j = true ↔ G.Adj l[i] l[j]

def Realized (A : Finset V) (τ : ℕ) (s : Shape) : Prop :=
  ∃ (H : Finset V) (l : List V), Hinge G A H l.toFinset τ ∧ Display G H l s
namespace Display
variable {G} {H A : Finset V} {l : List V} {s : Shape} {τ : ℕ}
section
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {l : List V} {s : Shape}

lemma card (d : Display G H l s) : l.toFinset.card = l.length := List.toFinset_card_of_nodup d.nodup
end

lemma length (d : Display G H l s) (g : Hinge G A H l.toFinset τ) : l.length = 7 :=
  d.card.symm.trans g.size
section
variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {l : List V} {s : Shape}

lemma inj (d : Display G H l s) (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < l.length) :
    l[i] = l[j] ↔ i = j := by
  constructor
  · intro e
    exact d.nodup.getElem_inj_iff |>.mp e
  · rintro rfl
    rfl
end
end Display
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit.Seven

def lit (n i : ℕ) := if n.testBit i then 1 else 0
def cnt (n : ℕ) := lit n 0 + lit n 1 + lit n 2 + lit n 3 + lit n 4 + lit n 5 + lit n 6
end Orbit.Seven
namespace Orbit.Seven
variable {A H : Finset V} {τ : ℕ} {s : Shape} {l : List V}

def row (s : Shape) (i : ℕ) := s.1[i]?.getD 0
def deg (s : Shape) (i : ℕ) := s.2[i]?.getD 0
def edge (s : Shape) (i j : ℕ) := (row s i).testBit j
def dual (s : Shape) : Shape :=
  (s.1,(List.range 7).map (fun i => 8 + cnt (row s i) - deg s i))

def sevenSet (m : ℕ) := (range 7).filter (fun i => m.testBit i)

lemma sevenMem {m i : ℕ} : i ∈ sevenSet m ↔ i < 7 ∧ m.testBit i = true := by
  simp [sevenSet]

lemma sevenCnt (n m : ℕ) :
    cnt (n &&& m) = ∑ j ∈ sevenSet m, if n.testBit j then 1 else 0 := by
  rw [sevenSet,sum_filter]
  have e : ∀ j : ℕ, lit (n &&& m) j =
      if m.testBit j then (if n.testBit j then 1 else 0) else 0 := by
    intro j
    simp only [lit,Nat.testBit_and,Bool.and_eq_true]
    split_ifs <;> tauto
  simp only [cnt,e,sum_range_succ,sum_range_zero,zero_add]

structure Shown (A H : Finset V) (l : List V) (τ : ℕ) (s : Shape) : Prop where
  g : Hinge G A H l.toFinset τ
  d : Display G H l s
namespace Shown
variable {G}

lemma len (a : Shown G A H l τ s) : l.length = 7 := a.d.length a.g

def atV (a : Shown G A H l τ s) (i : ℕ) : V := l[i]?.getD (l[0]'(by rw [a.len];decide))

lemma read (a : Shown G A H l τ s) (i : ℕ) (h : i < 7) : a.atV i = l[i]'(by rwa [a.len]) := by
  simp [atV,List.getElem?_eq_getElem (show i < l.length by rwa [a.len])]

lemma inject (a : Shown G A H l τ s) {i j : ℕ} (hi : i < 7) (hj : j < 7) : a.atV i = a.atV j ↔ i = j := by
  rw [a.read _ hi,a.read _ hj];exact a.d.inj _ _ _ _

lemma degree (a : Shown G A H l τ s) (i : ℕ) (hi : i < 7) : inside G H (a.atV i) = deg s i := by
  rw [a.read _ hi];exact a.d.deg _ _

lemma links (a : Shown G A H l τ s) {i j : ℕ} (hi : i < 7) (hj : j < 7) : edge s i j ↔ G.Adj (a.atV i) (a.atV j) := by
  rw [a.read _ hi,a.read _ hj];exact a.d.adj _ _ _ _

lemma count (a : Shown G A H l τ s) (m i : ℕ) (hi : i < 7) :
    inside G ((sevenSet m).image a.atV) (a.atV i) = cnt (row s i &&& m) := by
  have inj : Set.InjOn a.atV (sevenSet m) := fun _ hj _ hk =>
    (a.inject (sevenMem.mp hj).1 (sevenMem.mp hk).1).mp
  rw [inside,sum_image inj,sevenCnt]
  exact sum_congr rfl fun j hj => if_congr (a.links hi (sevenMem.mp hj).1).symm rfl rfl

lemma whole (a : Shown G A H l τ s) : (range 7).image a.atV = l.toFinset := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [a.read _ (mem_range.mp hi)]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have inj : Set.InjOn a.atV (range 7) :=
    fun _ hj _ hk => (a.inject (mem_range.mp hj) (mem_range.mp hk)).mp
  rw [card_image_of_injOn inj,card_range,a.g.size]

lemma dualDeg (a : Shown G A H l τ s) (i : ℕ) (hi : i < 7) :
    inside G (H \ l.toFinset)ᶜ (a.atV i) = 8 + cnt (row s i) - deg s i := by
  have b := a.count 127 i hi
  have e : sevenSet 127 = range 7 := by
    ext j
    rw [sevenMem,mem_range,show (127:ℕ) = 2^7-1 by decide,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,and_self]
  have k : row s i &&& 127 = row s i := by
    rw [show (127:ℕ) = 2^7-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by rw [← a.len];exact a.d.bound i (by rwa [a.len]))
  rw [e,a.whole,k] at b
  have := a.g.degree (a.atV i)
  have := a.degree i hi
  omega
end Shown
end Orbit.Seven
namespace Orbit.Seven
variable {A H : Finset V} {τ : ℕ} {s : Shape} {l : List V}

lemma duality (r : Realized G A τ s) : Realized G A τ (dual s) := by
  obtain ⟨H,l,h,d⟩ := r
  have a : Shown G A H l τ s := ⟨h,d⟩
  refine ⟨_,l,h.rev,d.nodup,d.rows,by simp [dual,a.len],d.bound,?_,d.adj⟩
  intro i hi
  have k : i < 7 := by rwa [← a.len]
  have e := a.dualDeg i k
  rw [a.read _ k] at e
  simpa [dual,List.getElem?_eq_getElem (show i < (List.range 7).length by simpa using k)] using e
end Orbit.Seven
namespace Orbit.Seven

def orient (s : Shape) (r : ℕ) := if r%2 = 1 then dual s else s
end Orbit.Seven
namespace Orbit.Seven

def book : List Shape :=
  [
    ([94, 125, 19, 51, 47, 90, 35],[7, 7, 5, 5, 7, 7, 5]),
    ([94, 125, 99, 19, 43, 22, 7],[7, 7, 6, 5, 6, 6, 5]),
    ([14, 93, 51, 115, 110, 28, 26],[6, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 35, 83, 43, 86, 42],[6, 7, 5, 6, 6, 7, 5]),
    ([94, 61, 35, 115, 43, 94, 41],[6, 7, 6, 7, 6, 5, 6]),
    ([94, 61, 19, 115, 47, 90, 41],[7, 6, 5, 6, 7, 7, 5]),
    ([30, 125, 83, 51, 47, 90, 38],[6, 7, 6, 5, 7, 7, 5]),
    ([30, 93, 51, 115, 47, 92, 42],[6, 7, 5, 6, 7, 7, 5]),
    ([94, 61, 99, 115, 43, 30, 13],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 93, 115, 115, 47, 28, 14],[6, 7, 6, 6, 7, 6, 5]),
    ([62, 125, 83, 115, 15, 11, 14],[7, 7, 6, 7, 5, 5, 6]),
    ([62, 125, 19, 115, 79, 11, 26],[7, 7, 6, 7, 5, 5, 6]),
    ([30, 125, 3, 83, 43, 18, 10],[6, 7, 5, 6, 6, 5, 5]),
    ([30, 125, 35, 115, 43, 94, 42],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 125, 99, 83, 43, 22, 14],[6, 7, 6, 6, 6, 5, 6]),
    ([62, 125, 99, 83, 43, 23, 14],[7, 7, 6, 6, 6, 5, 6]),
    ([30, 125, 99, 115, 43, 30, 14],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 125, 19, 115, 111, 26, 26],[6, 7, 5, 6, 8, 6, 5]),
    ([94, 125, 19, 115, 47, 26, 11],[7, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 83, 115, 47, 26, 14],[6, 7, 6, 6, 7, 6, 5]),
    ([94, 125, 35, 83, 43, 86, 43],[7, 7, 5, 6, 6, 7, 5]),
    ([94, 125, 19, 51, 47, 26, 3],[7, 7, 5, 5, 7, 6, 5]),
    ([30, 125, 83, 51, 47, 26, 6],[6, 7, 6, 5, 7, 6, 5]),
    ([94, 61, 19, 115, 47, 26, 9],[6, 7, 6, 7, 6, 5, 5]),
    ([30, 93, 51, 115, 47, 28, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 35, 115, 43, 30, 10],[6, 7, 6, 7, 6, 5, 5]),
    ([94, 125, 99, 51, 43, 30, 7],[7, 7, 6, 5, 6, 7, 5]),
    ([46, 125, 83, 51, 110, 27, 22],[6, 7, 6, 5, 7, 7, 5]),
    ([30, 125, 19, 115, 47, 90, 42],[6, 7, 5, 6, 7, 7, 5]),
    ([14, 125, 83, 51, 110, 26, 22],[6, 7, 6, 5, 7, 6, 5]),
    ([30, 125, 19, 115, 47, 26, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([30, 125, 35, 83, 43, 22, 10],[6, 7, 6, 6, 6, 5, 5]),
    ([94, 125, 35, 19, 43, 86, 35],[7, 7, 5, 5, 6, 7, 5]),
    ([14, 125, 83, 115, 46, 26, 14],[5, 7, 6, 7, 6, 5, 6]),
    ([14, 125, 19, 115, 46, 26, 10],[5, 7, 6, 7, 6, 5, 5]),
    ([46, 125, 19, 115, 46, 91, 42],[6, 7, 5, 6, 6, 8, 5]),
    ([30, 125, 51, 115, 79, 14, 26],[6, 7, 5, 6, 8, 6, 5]),
    ([46, 125, 83, 51, 46, 91, 38],[6, 7, 6, 5, 6, 8, 5]),
    ([94, 125, 35, 35, 35, 94, 35],[6, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 35, 19, 43, 87, 35],[7, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 19, 51, 79, 11, 19],[7, 7, 5, 5, 8, 6, 5]),
    ([62, 125, 19, 115, 15, 75, 42],[7, 7, 6, 7, 5, 5, 6]),
    ([126, 125, 19, 51, 15, 75, 35],[7, 7, 6, 7, 5, 5, 6]),
    ([94, 125, 35, 51, 43, 94, 35],[7, 7, 5, 5, 6, 8, 5]),
    ([94, 125, 51, 51, 15, 78, 35],[6, 7, 7, 7, 5, 5, 6]),
    ([62, 125, 83, 83, 15, 67, 46],[6, 7, 6, 6, 7, 6, 5]),
    ([46, 125, 19, 115, 110, 27, 26],[6, 7, 5, 6, 7, 7, 5]),
    ([126, 125, 99, 19, 43, 23, 7],[7, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 35, 83, 43, 23, 11],[7, 7, 6, 6, 6, 5, 6]),
    ([14, 125, 83, 115, 46, 90, 46],[5, 7, 6, 7, 6, 5, 7]),
    ([94, 125, 51, 115, 15, 14, 11],[7, 7, 5, 6, 7, 6, 5]),
    ([126, 125, 19, 83, 15, 67, 43],[7, 7, 6, 6, 5, 5, 7]),
    ([126, 125, 83, 51, 15, 11, 7],[7, 7, 6, 5, 7, 6, 5]),
    ([62, 125, 83, 51, 15, 75, 38],[7, 7, 6, 7, 5, 5, 6]),
    ([126, 125, 19, 19, 47, 83, 35],[7, 7, 6, 6, 6, 5, 6]),
    ([94, 125, 35, 115, 43, 30, 11],[6, 7, 6, 7, 6, 5, 6]),
    ([30, 125, 51, 115, 15, 78, 42],[6, 7, 7, 7, 5, 5, 6]),
    ([126, 125, 19, 115, 15, 11, 11],[7, 7, 6, 7, 5, 5, 6]),
    ([62, 125, 19, 83, 47, 83, 42],[6, 7, 5, 6, 7, 7, 5]),
    ([126, 125, 19, 19, 79, 3, 19],[7, 7, 6, 6, 5, 5, 6]),
    ([46, 125, 19, 83, 46, 83, 42],[6, 7, 6, 6, 6, 5, 6]),
    ([126, 125, 19, 19, 111, 19, 19],[7, 7, 5, 5, 8, 6, 5]),
    ([126, 125, 19, 51, 15, 11, 3],[7, 7, 6, 7, 5, 5, 5]),
    ([78, 125, 19, 19, 110, 18, 19],[5, 7, 6, 6, 6, 5, 6]),
    ([110, 125, 19, 51, 110, 27, 19],[7, 7, 5, 5, 7, 7, 5]),
    ([126, 125, 19, 83, 47, 19, 11],[7, 7, 5, 6, 7, 6, 5]),
    ([62, 125, 83, 83, 47, 19, 14],[6, 7, 6, 6, 7, 6, 5]),
    ([126, 125, 19, 19, 15, 67, 35],[7, 7, 6, 6, 5, 5, 6]),
    ([126, 125, 67, 19, 43, 19, 7],[7, 7, 6, 5, 6, 6, 5]),
    ([30, 125, 51, 115, 15, 14, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([78, 125, 19, 51, 110, 26, 19],[7, 7, 5, 5, 7, 6, 5]),
    ([30, 125, 115, 115, 15, 14, 14],[6, 7, 7, 7, 5, 5, 6]),
    ([94, 61, 51, 115, 15, 78, 41],[6, 7, 7, 7, 5, 5, 6]),
    ([14, 125, 83, 51, 46, 90, 38],[5, 7, 6, 7, 6, 5, 6]),
    ([126, 125, 35, 19, 11, 7, 3],[7, 7, 5, 5, 6, 6, 5]),
    ([126, 125, 19, 83, 15, 3, 11],[7, 7, 5, 6, 7, 5, 5]),
    ([126, 125, 3, 19, 11, 3, 3],[7, 7, 5, 6, 5, 5, 5]),
    ([14, 93, 115, 115, 110, 28, 30],[5, 6, 7, 7, 6, 5, 7]),
    ([46, 125, 83, 115, 46, 27, 14],[6, 7, 6, 7, 6, 5, 6]),
    ([46, 125, 83, 51, 46, 27, 6],[6, 7, 6, 7, 6, 5, 5]),
    ([46, 125, 83, 83, 46, 19, 14],[6, 7, 6, 6, 6, 5, 6]),
    ([14, 93, 51, 115, 46, 92, 42],[5, 6, 7, 7, 6, 5, 6]),
    ([62, 125, 19, 83, 15, 67, 42],[7, 7, 6, 6, 5, 5, 6]),
    ([62, 125, 19, 83, 47, 19, 10],[6, 7, 5, 6, 7, 6, 5]),
    ([62, 125, 83, 83, 15, 3, 14],[7, 7, 6, 6, 5, 5, 6]),
    ([126, 125, 19, 19, 15, 3, 3],[7, 7, 6, 6, 5, 5, 5]),
    ([126, 125, 3, 3, 3, 3, 3],[7, 7, 5, 5, 5, 5, 5]),
    ([14, 125, 19, 83, 46, 82, 42],[5, 7, 6, 6, 6, 5, 6]),
    ([46, 125, 19, 83, 46, 19, 10],[6, 7, 5, 6, 6, 6, 5]),
    ([110, 125, 19, 19, 110, 19, 19],[7, 7, 5, 5, 7, 6, 5]),
    ([14, 125, 19, 115, 110, 26, 26],[5, 7, 6, 7, 6, 5, 6]),
    ([126, 125, 19, 19, 47, 19, 3],[7, 7, 6, 6, 6, 5, 5]),
    ([126, 125, 3, 19, 43, 19, 3],[7, 7, 5, 5, 6, 6, 5]),
    ([126, 125, 3, 83, 43, 19, 11],[7, 7, 5, 6, 6, 5, 6])
  ]
end Orbit.Seven
namespace Orbit.Seven

def bareBook : List Shape :=
  [
    ([126, 125, 123, 7, 7, 7, 7],[7, 7, 7, 5, 5, 6, 6]),
    ([126, 125, 59, 7, 7, 71, 35],[7, 7, 7, 5, 5, 6, 6]),
    ([126, 125, 43, 23, 11, 71, 35],[7, 7, 6, 6, 5, 6, 6]),
    ([126, 61, 107, 23, 11, 71, 37],[7, 7, 6, 6, 5, 6, 6])
  ]
end Orbit.Seven
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
namespace Echo
open Orbit.Seven

def shapeOK (c : Shape) : Bool :=
  decide (c.1.length = 7 ∧ c.2.length = 7) &&
    (List.range 7).all (fun j => decide (row c j < 128 ∧ 5 ≤ deg c j ∧ deg c j ≤ 8)) &&
    decide (2*(∑ j ∈ range 7, deg c j) + 14 ≤ 70 + ∑ j ∈ range 7, cnt (row c j))
set_option maxHeartbeats 1000000 in

lemma bookOK : book.all (fun c => shapeOK c && shapeOK (dual c) && decide (dual (dual c) = c)) = true := by
  decide +kernel

def Earlier (A : Finset V) (τ r : ℕ) : Prop :=
  ∀ k < r, ∀ c, book[k]? = some c → ¬Realized G A τ c

structure MatchAt (n : ℕ) (s : State) (c : Shape) (q : ℕ → ℕ) : Prop where
  bound : ∀ j < 7, q j < n
  unique : ∀ j < 7, ∀ k < 7, q j = q k → j = k
  degree : ∀ j < 7, s.hi (q j) + 5 = deg c j
  adj : ∀ j < 7, ∀ k < 7, edge c j k = true ↔ s.a (q j) (q k) = 1
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {c : Shape} {q : ℕ → ℕ}

lemma realized (d : Scene G A H K R f n τ s) (m : MatchAt n s c q)
    (ok : shapeOK c) : Realized G A τ c := by
  let e := fun j => f (q j)
  let l := (List.range 7).map e
  have ll : l.length = 7 := by simp [l]
  have get (i : ℕ) (hi : i < l.length) : l[i] = e i := by simp [l]
  have inj : Set.InjOn e (range 7) := by
    intro j hj k hk eq
    have a := mem_range.mp hj
    have b := mem_range.mp hk
    exact m.unique _ a _ b (d.inj (mem_range.mpr (m.bound j a)) (mem_range.mpr (m.bound k b)) eq)
  have nd : l.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    rintro ⟨i,hi⟩ ⟨j,hj⟩ h
    apply Fin.ext
    change l[i] = l[j] at h
    rw [get,get] at h
    rw [ll] at hi hj
    exact inj (mem_range.mpr hi) (mem_range.mpr hj) h
  have im : l.toFinset = (range 7).image e := by
    ext x
    simp [l]
  have sub : l.toFinset ⊆ H := by
    rw [im]
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact d.front.sub (d.labels.mem (m.bound j (mem_range.mp hj)))
  have degree (j : ℕ) (hj : j < 7) : inside G H (e j) = deg c j :=
    (d.hi _ (m.bound _ hj)).symm.trans (m.degree _ hj)
  have adj (j : ℕ) (hj : j < 7) (k : ℕ) (hk : k < 7) :
      edge c j k = true ↔ G.Adj (e j) (e k) := by
    rw [m.adj j hj k hk,d.a _ (m.bound _ hj) _ (m.bound _ hk),sees_one]
  simp only [shapeOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  have subdeg (j : ℕ) (hj : j < 7) : inside G l.toFinset (e j) = cnt (row c j) := by
    have h : row c j &&& 127 = row c j := by
      rw [show (127:ℕ) = 2^7-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (ok.1.2 j hj).1
    have a : sevenSet 127 = range 7 := by
      ext i
      rw [sevenMem,mem_range,show (127:ℕ) = 2^7-1 by decide,
        Nat.testBit_two_pow_sub_one,decide_eq_true_eq,and_self]
    have t := sevenCnt (row c j) 127
    rw [h,a] at t
    rw [im,inside,sum_image inj,t]
    exact sum_congr rfl fun k hk => if_congr (adj j hj k (mem_range.mp hk)).symm rfl rfl
  have ac : across G l.toFinset H = ∑ j ∈ range 7, deg c j := by
    rw [im,across,sum_image inj]
    exact sum_congr rfl fun j hj => degree j (mem_range.mp hj)
  have ed : twice G l.toFinset = ∑ j ∈ range 7, cnt (row c j) := by
    change across G l.toFinset l.toFinset = _
    unfold across
    conv_lhs => arg 1; rw [im]
    rw [sum_image inj]
    exact sum_congr rfl fun j hj => subdeg j (mem_range.mp hj)
  have z : l.toFinset.card = 7 := (List.toFinset_card_of_nodup nd).trans ll
  refine ⟨H,l,d.front.p.seven d.front.s sub z (by rw [ac,ed];exact ok.2),nd,
    ok.1.1.1.trans ll.symm,ok.1.1.2.trans ll.symm,?_,?_,?_⟩
  · rw [ll]
    exact fun i hi => (ok.1.2 i hi).1
  · intro i hi
    rw [get];exact degree i (hi.trans_eq ll)
  · intro i hi j hj
    rw [get,get];exact adj i (hi.trans_eq ll) j (hj.trans_eq ll)
end Echo
end LaneCover.Pivot
namespace LaneCover.Pivot.Echo
open Orbit Orbit.Seven
variable {A H K R : Finset V} {n τ i : ℕ} {s : State} {f : ℕ → V} {c : Shape} {q : ℕ → ℕ}
variable {b : Bank} {P : Matrix}

def selected (n : ℕ) (b : Bank) (P : Matrix) :=
  (allN b.active 7 fun j => anyN n (P j) &&& inv b.active (clashes n (P j))) &&&
  inv b.active (anyN n fun x => clashes 7 (fun j => P j x))

def linked (n : ℕ) (b : Bank) (P : Matrix) (j k : ℕ) :=
  anyN n fun x => P j x &&& anyN n fun y => P k y &&& b.a x y

def proj (n : ℕ) (b : Bank) (P : Matrix) (j t : ℕ) :=
  anyN n fun x => P j x &&& ((b.hi x)[t]?.getD 0)

def highAt (n : ℕ) (b : Bank) (P : Matrix) (j h : ℕ) :=
  let w := fun t => proj n b P j t
  (if (h-5).testBit 0 then w 0 else inv b.active (w 0)) &&&
  (if (h-5).testBit 1 then w 1 else inv b.active (w 1))

def hit (n : ℕ) (b : Bank) (P : Matrix) (c : Shape) :=
  allN b.active 7 fun j => highAt n b P j (deg c j) &&&
    allN b.active 7 fun k =>
      if edge c j k then linked n b P j k else inv b.active (linked n b P j k)

structure Chosen7 (n i : ℕ) (P : Matrix) (q : ℕ → ℕ) : Prop where
  low : ∀ j < 7, q j < n
  mark : ∀ j < 7, holds i (P j (q j))
  unique : ∀ j < 7, ∀ x < n, holds i (P j x) → q j = x
  inj : ∀ j < 7, ∀ k < 7, q j = q k → j = k

lemma obtain7 (live : holds i b.active) (e : holds i (selected n b P)) :
    ∃ q, Chosen7 n i P q := by
  simp only [selected,holds_and,holds_all live,holds_inv live,holds_any] at e
  have ex : ∀ j, ∃ x, j < 7 → x < n ∧ holds i (P j x) := by
    intro j
    by_cases hj : j < 7
    · obtain ⟨x,hx,h⟩ := (e.1 j hj).1
      exact ⟨x,fun _ => ⟨hx,h⟩⟩
    exact ⟨0,fun h => False.elim (hj h)⟩
  choose q h using ex
  refine ⟨q,fun j hj => (h j hj).1,fun j hj => (h j hj).2,?_,?_⟩
  · intro j hj x hx w
    exact isolated (e.1 j hj).2 (h j hj).1 hx (h j hj).2 w
  intro j hj k hk eq
  have g : ¬holds i (clashes 7 (fun r => P r (q j))) :=
    fun a => e.2 ⟨q j,(h j hj).1,a⟩
  exact isolated g hj hk (h j hj).2 (by rw [eq];exact (h k hk).2)
namespace Chosen7

lemma link (p : Chosen7 n i P q) (r : Represents n i s b) (j k : ℕ) (hj : j < 7) (hk : k < 7) :
    holds i (linked n b P j k) ↔ s.a (q j) (q k) = 1 := by
  simp only [linked,holds_any,holds_and]
  rw [← r.a _ (p.low j hj) _ (p.low k hk),← holds_digit]
  constructor
  · rintro ⟨x,hx,xj,y,hy,yk,adj⟩
    rw [p.unique j hj x hx xj,p.unique k hk y hy yk]
    exact adj
  exact fun a => ⟨_,p.low j hj,p.mark j hj,_,p.low k hk,p.mark k hk,a⟩

lemma selectedHi (p : Chosen7 n i P q) (j : ℕ) (hj : j < 7) (t : ℕ) :
    holds i (proj n b P j t) ↔ holds i ((b.hi (q j))[t]?.getD 0) := by
  simp only [proj,holds_any,holds_and]
  constructor
  · rintro ⟨x,hx,h,w⟩
    rw [p.unique j hj x hx h]
    exact w
  exact fun h => ⟨_,p.low j hj,p.mark j hj,h⟩

lemma high (p : Chosen7 n i P q) (r : Represents n i s b) (v : ValidBank n b) (j h : ℕ) (hj : j < 7) (lo : 5 ≤ h) (hi : h ≤ 8)
    (e : holds i (highAt n b P j h)) : s.hi (q j) + 5 = h := by
  have len := v.hi (q j) (p.low j hj)
  have w := r.hi (q j) (p.low j hj)
  have bits := p.selectedHi (b:=b) j hj
  simp only [highAt,holds_and] at e
  obtain ⟨a,b',eq⟩ := List.length_eq_two.mp len
  rw [eq] at bits w
  simp only [value,digit] at w
  have p0 := bits 0
  have p1 := bits 1
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at p0 p1
  have t0 : ((h-5).testBit 0 = true) ↔ h = 6 ∨ h = 8 := by
    rcases show h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 by omega with rfl|rfl|rfl|rfl <;> decide
  have t1 : ((h-5).testBit 1 = true) ↔ h = 7 ∨ h = 8 := by
    rcases show h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 by omega with rfl|rfl|rfl|rfl <;> decide
  simp only [t0,t1] at e
  clear bits
  split_ifs at e <;> simp only [holds_inv r.live,p0,p1] at e <;> simp only [holds] at e <;>
    cases ea : a.testBit i <;> cases eb : b'.testBit i <;>
    simp [ea,eb] at w e <;> omega

lemma known (p : Chosen7 n i P q) (r : Represents n i s b) (v : ValidBank n b) (ok : shapeOK c) (e : holds i (hit n b P c)) :
    MatchAt n s c q := by
  simp only [shapeOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  simp only [hit,holds_all r.live,holds_and] at e
  refine ⟨p.low,p.inj,?_,?_⟩
  · intro j hj
    obtain ⟨_,lo,hi⟩ := ok.1.2 j hj
    exact p.high r v j _ hj lo hi (e j hj).1
  intro j hj k hk
  have a := (e j hj).2 k hk
  rw [← p.link r j k hj hk]
  split at a
  · exact iff_of_true (by assumption) a
  exact iff_of_false (by assumption) ((holds_inv r.live _).mp a)
end Chosen7
end LaneCover.Pivot.Echo
namespace LaneCover.Pivot.Echo
open Orbit Orbit.Seven
variable {A H K R : Finset V} {n τ i : ℕ} {s : State} {f : ℕ → V}
variable {b : Bank} {P : Matrix}

def prior (n : ℕ) (b : Bank) (P : Matrix) (x : ℕ) :=
  match book[x/2]? with
  | none => 0
  | some c => below (literal 7 b.active (x/2)) b.rank &&& hit n b P (orient c x)

def checks (n : ℕ) (b : Bank) (P : Matrix) : List ℕ → ℕ
  | [] => 0
  | x::xs => prior n b P x ||| checks n b P xs

def excludes (n : ℕ) (b : Bank) (P : Matrix) (codes : List ℕ) :=
  selected n b P &&& checks n b P codes

lemma exclude (d : Scene G A H K R f n τ s) (past : Earlier G A τ s.rank)
    (r : Represents n i s b) (v : ValidBank n b) (P : Matrix) (codes : List ℕ) :
    ¬ holds i (excludes n b P codes) := by
  intro veto
  obtain ⟨h,e⟩ := (holds_and _ _ _).mp veto
  obtain ⟨q,p⟩ := obtain7 r.live h
  have ex : ∃ x, holds i (prior n b P x) := by
    clear veto
    induction codes with
    | nil => simp [checks,holds] at e
    | cons x xs ih =>
      rw [checks,holds_or] at e
      exact e.elim (fun a => ⟨x,a⟩) ih
  obtain ⟨x,hx⟩ := ex
  unfold prior at hx
  split at hx
  · simp [holds] at hx
  rename_i c eq
  rw [holds_and] at hx
  have rng : x/2 < 2^7 := by
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp eq
    have sz : book.length = 94 := rfl
    omega
  have w : Word i 7 b.rank s.rank := ⟨v.rank,r.rank⟩
  have lt := ((Word.lit r.live rng).less w).mp hx.1
  have no := past _ lt _ eq
  have ok := List.all_eq_true.mp bookOK c (List.mem_of_getElem? eq)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have t := hx.2
  unfold orient at t
  split at t
  · have rev := duality G (realized G d (p.known r v ok.1.2 t) ok.1.2)
    exact no (ok.2 ▸ rev)
  exact no (realized G d (p.known r v ok.1.1 t) ok.1.1)
end LaneCover.Pivot.Echo
namespace LaneCover.Pivot.Echo

def matrix (a : List (List ℕ)) : Matrix := fun i j => ((a[i]?.getD [])[j]?).getD 0
end LaneCover.Pivot.Echo
namespace LaneCover.Pivot.Echo

def compact (u k : ℕ) (p : List (List ℕ)) : Matrix :=
  fun j x => allN u k fun t =>
    let z := matrix p j t
    if x.testBit t then z else inv u z

def applyCodes (n : ℕ) (b : Bank) (p : List (List ℕ)) (codes : List ℕ) :=
  excludes n b (compact b.active (if n ≤ 16 then 4 else 5) p) codes
end LaneCover.Pivot.Echo
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i j l a y z : ℕ} {b : Bank} {X Y I J : Mask}

def setLive (b : Bank) (m : ℕ) : Bank := {b with active := m}

lemma ValidBank.setLive (v : ValidBank n b) (m : ℕ) : ValidBank n (setLive b m) :=
  ⟨v.hi,v.b,v.cap,v.loss,v.sur,v.rank⟩

lemma Represents.setLive (g : Represents n i s b) (h : holds i a) :
    Represents n i s (setLive b a) :=
  ⟨h,g.a,g.hi,g.b,g.cap,g.loss,g.sur,g.prev,g.rank⟩

def readyBank (_n z : ℕ) (b : Bank) : Bool :=
  safe (compact z.log2.succ 1 (width z) b.active) b.active

def dense (n z : ℕ) (b : Bank) := compress n z.log2.succ z b

lemma validDense (n z : ℕ) (b : Bank) : ValidBank n (dense n z b) :=
  valid_unpack _ _

lemma Represents.dense (g : Represents n i s b) (v : ValidBank n b)
    (hn : 5≤n) (ok : readyBank n z b = true) :
    ∃ j, Represents n j s (dense n z b) :=
  g.compress v hn ok

structure Veto where
  width : ℕ
  pair : List (List ℕ)
  prior : ℕ
  positions : List (List ℕ)
  codes : List ℕ

def checkEcho (n : ℕ) (b : Bank) (a : Veto) : Bool :=
  if a.prior = 0 then true
  else
    let m := setLive b (b.active &&& a.prior)
    let c := dense n a.width m
    readyBank n a.width m && (minus c.active (Echo.applyCodes n c a.positions a.codes) == 0)

def sieveMask (n : ℕ) (b : Bank) (a : Veto) :=
  let h := Echo.compact b.active (if n ≤ 16 then 4 else 5) a.pair
  minus b.active (a.prior ||| twins n b (h 0) (h 1) ||| gap n b (h 2) (h 3) (h 0) (h 1))

def sieve (n : ℕ) (b : Bank) (a : Veto) :=
  dense n a.width (setLive b (sieveMask n b a))

def sieveOK (n : ℕ) (b : Bank) (a : Veto) :=
  readyBank n a.width (setLive b (sieveMask n b a)) && checkEcho n b a
namespace Scene
variable {G}

lemma earlier (e : Scene G A H K R f n τ s) (g : Represents n i s b) (v : ValidBank n b) (hn : 5≤n)
    (past : Echo.Earlier G A τ s.rank) {c : Veto} (ok : checkEcho n b c = true) :
    ¬ holds i c.prior := by
  intro u
  unfold checkEcho at ok
  split at ok
  · exact holds_empty (by assumption) u
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  have r := g.setLive ((holds_and _ _ _).mpr ⟨g.live,u⟩)
  obtain ⟨l,y⟩ := r.dense (v.setLive _) hn ok.1
  apply holds_empty ok.2
  rw [holds_minus]
  exact ⟨y.live,Echo.exclude G e past y (validDense _ _ _) _ _⟩

lemma sieved (e : Scene G A H K R f n τ s) (g : Represents n i s b) (v : ValidBank n b) (hn : 5≤n)
    (past : Echo.Earlier G A τ s.rank) {c : Veto} (ok : sieveOK n b c = true) :
    ∃ j, Represents n j s (sieve n b c) := by
  rw [sieveOK,Bool.and_eq_true] at ok
  have q : holds i (sieveMask n b c) := by
    simp only [sieveMask,holds_minus,holds_or,not_or]
    exact ⟨g.live,⟨e.earlier g v hn past ok.2,e.normal g v _ _⟩,e.noGap g v _ _ _ _⟩
  exact (g.setLive q).dense (v.setLive _) hn ok.1
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace Orbit
variable {A U T : Finset V} {x y z w : V}
variable {τ : ℕ} {H P Q R : Finset V}

lemma reverseFirst (m : Platform G A τ) (s : Level G A U 1) (t : Triad G U T) :
    Level G A (Uᶜ ∪ T) 1 ∧ Triad G (Uᶜ ∪ T) T := by
  have d : Disjoint Uᶜ T := disjoint_left.mpr fun _ h b => mem_compl.mp h (t.sub b)
  have e : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have f : z ∈ T → z ∈ U := fun a => t.sub a
    simp
    tauto
  have l : T ⊆ Uᶜ ∪ T := subset_union_right
  have low : T ⊆ roots G (Uᶜ ∪ T) := by
    intro z h
    refine mem_filter.mpr ⟨l h,?_⟩
    rw [inside_split G l z,e,t.deg h]
    have := inside_add G m.eight z U
    have := (mem_filter.mp (t.low h)).2
    omega
  have r : Triad G (Uᶜ ∪ T) T := ⟨low,t.size,t.edge⟩
  have := degree_count G m.eight U
  have q := degree_count G m.eight Uᶜ
  rw [cut_symm,card_compl] at q
  have p := twice_diff G l
  rw [e] at p
  have := r.total
  have := t.mass
  have := s.edges
  have := s.size
  have := t.size
  have := m.n
  have := m.ac
  exact ⟨⟨by rw [card_union_of_disjoint d,card_compl];omega, by omega⟩,r⟩

lemma expandByPeel (p : Platform G A τ) {K : Finset V} (r : Peel G Hᶜ R)
    (kh : K ⊆ H) (deg : ∀ v ∈ R, 5 ≤ inside G (Hᶜ ∪ K) v) :
    twice G H + 10*R.card ≤ twice G (H ∪ R) ∧
    twice G K + 4*R.card ≤ twice G (K ∪ R) := by
  have d : Disjoint H R := disjoint_left.mpr fun _ a b => mem_compl.mp (r.sub b) a
  have l : Disjoint Hᶜ K := disjoint_left.mpr fun _ a b => mem_compl.mp a (kh b)
  have bound : 5 * R.card ≤ across G R (Hᶜ ∪ K) := by
    calc
      _ = ∑ _v ∈ R, (5:ℕ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum deg
  rw [across_union G l] at bound
  have := r.cap
  have := twice_diff G r.sub
  have := across_compl G p.eight R H
  rw [twice_union G d,twice_union G (Disjoint.mono_left kh d),across_sym G H R,across_sym G K R]
  omega
section
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {P : Finset V}

lemma overlapBoundary {B M : Finset V} (mb : M ⊆ B) (pm : P ⊆ M) :
    twice G B + twice G (M \ P) =
    twice G M + twice G (B \ P) + 2 * across G P (B \ M) := by
  have := twice_diff G pm
  have := twice_diff G (pm.trans mb)
  have := across_diff G mb P
  omega
end

lemma enhancedCap (p : Platform G A τ)
    (enh : τ = 1 → ∀ S : Finset V, S.card + 5 ≥ A.card → S.card < A.card → twice G S + 14 ≤ 6*S.card)
    (lo : 5 ≤ P.card) (hi : P.card ≤ A.card) :
    twice G P + 12 + (if τ = 1 ∧ A.card ≤ P.card + 5 ∧ P.card < A.card then 2 else 0)
      ≤ 6*P.card + (if τ = 0 ∧ P.card = A.card then 2 else 0) := by
  have := p.n
  have := p.ae
  by_cases eq : P.card = A.card
  · have := p.b.top 0 (by decide) P (by omega)
    split_ifs <;> omega
  have := small_set_cap G p.eight p.bad P lo (by rw [card_compl];omega)
  rw [if_neg (show ¬ (τ = 0 ∧ P.card = A.card) by tauto)]
  split
  · rename_i e
    have := enh e.1 P e.2.1 e.2.2
    omega
  omega

lemma triadSurplus (p : Platform G A τ) (s : Level G A U 1)
    (xo : x ∉ U) (yo : y ∉ insert x U) (h : Level G A (insert y (insert x U)) 3)
    (t : Triad G U T) :
    4 ≤ inside G T x + inside G (insert x T) y := by
  have w := (reverseFirst G p s t).1
  have yU : y ∉ U := fun hy => yo (mem_insert_of_mem hy)
  have a := Level.strong_deg G p.b w (by decide) x (mem_union_left _ (mem_compl.mpr xo))
  have b := Level.strong_deg G p.b w (by decide) y (mem_union_left _ (mem_compl.mpr yU))
  have l : T ⊆ Uᶜ ∪ T := subset_union_right
  have c : (Uᶜ ∪ T) \ T = Uᶜ := by
    ext z
    have f : z ∈ T → z ∈ U := fun a => t.sub a
    simp
    tauto
  rw [inside_split G l x,c] at a
  rw [inside_split G l y,c] at b
  have := inside_add G p.eight x U
  have e := inside_add G p.eight y (insert x U)
  have f := inside_add G p.eight y U
  have := h.edges
  have := s.edges
  have := twice_insert G xo
  have := twice_insert G yo
  have xt : x ∉ T := fun z => xo (t.sub z)
  have k : inside G (insert x T) y + inside G U y =
      inside G (insert x U) y + inside G T y := by
    unfold inside
    rw [sum_insert xt,sum_insert xo]
    omega
  omega

lemma firstBoundary (p : Platform G A τ)
    (enh : τ = 1 → ∀ S : Finset V, S.card + 5 ≥ A.card → S.card < A.card → twice G S + 14 ≤ 6*S.card)
    (s : Level G A U 1) (xo : x ∉ U) (yo : y ∉ insert x U)
    (h : Level G A (insert y (insert x U)) 3)
    (t : Triad G U T) (sub : P ⊆ U \ T)
    (lo : 3 ≤ P.card) (hi : 2*P.card + 2 ≤ A.card) :
    P.card + 1 + (inside G T x + inside G (insert x T) y - 4) +
        (if τ = 1 ∧ A.card ≤ 2*P.card + 2 + 5 ∧ 2*P.card + 2 < A.card then 1 else 0)
      ≤ across G P (U \ (P ∪ T)) + (if τ = 0 ∧ 2*P.card + 2 = A.card then 1 else 0) := by
  let H := insert y (insert x U)
  let K := insert y (insert x T)
  have xt : x ∉ T := fun e => xo (t.sub e)
  have yt : y ∉ insert x T := fun e => yo (insert_subset_insert x t.sub e)
  have kh : K ⊆ H := insert_subset_insert y (insert_subset_insert x t.sub)
  have hs : H.card = A.card + 3 := h.size
  have uh : U ⊆ H := fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv)
  have pu : P ⊆ U := sub.trans sdiff_subset
  have pk : Disjoint P K := by
    intro L lp lk v hv
    have a := pu (lp hv)
    have g := (mem_sdiff.mp (sub (lp hv))).2
    have vx : v ≠ x := by rintro rfl;exact xo a
    have vy : v ≠ y := by rintro rfl;exact yo (mem_insert_of_mem a)
    simpa [K,vx,vy,g] using lk hv
  have w : Weak G Hᶜ := strong_weak G p.eight p.bad (level_core G p.b h (by decide))
  have := p.ac
  have := p.n
  obtain ⟨R,rc,r⟩ := peel_exists G w (P.card - 3) (by rw [card_compl];omega)
  have rev : Hᶜ ∪ K = Uᶜ ∪ T := by
    ext v
    have a : v = x → v ∉ U := by rintro rfl;exact xo
    have b : v = y → v ∉ U := by rintro rfl hv;exact yo (mem_insert_of_mem hv)
    clear * - a b
    simp [H,K]
    tauto
  obtain ⟨big,small⟩ := expandByPeel G p r kh (by
    intro v hv
    have g : v ∈ Hᶜ ∪ K := mem_union_left _ (r.sub hv)
    rw [rev] at g ⊢
    exact Level.strong_deg G p.b (reverseFirst G p s t).1 (by decide) _ g)
  let B := H ∪ R
  let M := P ∪ (K ∪ R)
  have hr : Disjoint H R := disjoint_left.mpr fun _ a b => mem_compl.mp (r.sub b) a
  have pm : P ⊆ M := subset_union_left
  have ph := pu.trans uh
  have mb : M ⊆ B := union_subset (ph.trans subset_union_left) (union_subset_union kh (Subset.refl _))
  have pb := pm.trans mb
  have pd : Disjoint P (K ∪ R) := disjoint_union_right.mpr ⟨pk,Disjoint.mono_left ph hr⟩
  have bc : B.card = A.card + P.card := by
    rw [show B = H ∪ R from rfl,card_union_of_disjoint hr];omega
  have mc : M.card = 2*P.card + 2 := by
    dsimp [M]
    rw [card_union_of_disjoint pd,card_union_of_disjoint (Disjoint.mono_left kh hr)]
    dsimp [K]
    rw [card_insert_of_notMem yt,card_insert_of_notMem xt,t.size]
    omega
  have mp : M \ P = K ∪ R := by
    ext v
    have e : v ∈ P → v ∉ K ∪ R := fun a => disjoint_left.mp pd a
    simp only [M,mem_sdiff,mem_union] at e ⊢
    clear * - e
    tauto
  have bm : B \ M = U \ (P ∪ T) := by
    ext v
    have e : v ∈ U → v ∉ R := fun a => disjoint_left.mp hr (uh a)
    have a : v = x → v ∉ U := by rintro rfl;exact xo
    have b : v = y → v ∉ U := by rintro rfl hv;exact yo (mem_insert_of_mem hv)
    clear * - a b e
    simp [B,M,H,K]
    tauto
  have identity := overlapBoundary G mb pm
  rw [mp,bm] at identity
  have cap := enhancedCap G p enh (P:=M) (by omega) (by omega)
  rw [mc] at cap
  have := p.b.top 0 (by decide) (B \ P) (by rw [card_sdiff_of_subset pb];omega)
  have he : twice G H = twice G A + 10*3 := h.edges
  have ke : twice G K = 6 + 2*inside G T x + 2*inside G (insert x T) y := by
    rw [show K = insert y (insert x T) from rfl,twice_insert G yt,twice_insert G xt,t.mass]
  have := triadSurplus G p s xo yo h t
  change twice G H + 10*R.card ≤ twice G B at big
  split_ifs at cap ⊢ <;> omega

lemma hingeBoundary (p : Platform G A τ)
    (enh : τ = 1 → ∀ S : Finset V, S.card + 5 ≥ A.card → S.card < A.card → twice G S + 14 ≤ 6*S.card)
    (h : Level G A H 3) (ry : y ∈ roots G H) (rx : x ∈ roots G (H.erase y))
    (eq : U = (H.erase y).erase x)
    (t : Triad G U T) (sub : P ⊆ U \ T)
    (lo : 3 ≤ P.card) (hi : 2*P.card + 2 ≤ A.card) :
    P.card + 1 + (inside G T x + inside G (insert x T) y - 4) +
        (if τ = 1 ∧ A.card ≤ 2*P.card + 2 + 5 ∧ 2*P.card + 2 < A.card then 1 else 0)
      ≤ across G P (U \ (P ∪ T)) + (if τ = 0 ∧ 2*P.card + 2 = A.card then 1 else 0) := by
  subst U
  have e := insert_erase (mem_filter.mp rx).1
  have f := insert_erase (mem_filter.mp ry).1
  exact firstBoundary G p enh (down_level G (down_level G h ry) rx)
    (notMem_erase _ _) (by rw [e]; exact notMem_erase _ _) (by rw [e,f]; exact h) t sub lo hi
end Orbit
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V}
variable {i j x y : ℕ} {b : Bank} {X Y T : Mask}

def rimBase (n : ℕ) (b : Bank) (Y X T : Mask) :=
  couple n b Y X &&& (exactW b.active (pop5 n T) (literal 5 b.active 3) &&&
   allN b.active n fun j => inv b.active (T j) |||
    (reduced n b Y X j &&& allN b.active n fun k =>
      if j = k then b.active else inv b.active (T k) ||| b.a j k))

def restRim (b : Bank) (Y X T : Mask) : Mask :=
  fun j => inv b.active (Y j ||| X j ||| T j)

def rimHits (n : ℕ) (b : Bank) (X T : Mask) :=
  pop5 n (fun j => T j &&& neighbor n b X j)

def rimLeft (n : ℕ) (b : Bank) (Y X T : Mask) :=
  adder (border8 n b (restRim b Y X T)) (literal 8 b.active 4) 0

def rimRight (n : ℕ) (b : Bank) (Y X T : Mask) :=
  adder (literal 8 b.active (n-5)) (adder (pad 3 (rimHits n b X T))
    (pad 3 (rimHits n b Y (fun j => X j ||| T j))) 0) 0

def boundary (n : ℕ) (b : Bank) (Y X T : Mask) (P : Bool) :=
  let l := rimLeft n b Y X T
  let r := rimRight n b Y X T
  rimBase n b Y X T &&& (if P then below l r else inv b.active (below r l))
namespace Scene
variable {G}

lemma rimMem (d : Scene G A H K R f n τ s) (hj : j<n) (W : Mask) :
    f j ∈ selected f n (readMask i W) ↔ holds i (W j) := by
  rw [holds_digit]
  constructor
  · intro h
    obtain ⟨k,hk,e,a⟩ := select_get h
    have eq := d.inject hk hj a
    subst k
    exact e
  exact fun h => select_mem hj h

lemma hitsWord (d : Scene G A H K R f n τ s) (r : Represents n i s b) (h : n ≤ 19) (q : Seat n i X x) (W : Mask) :
    Word i 5 (rimHits n b X W) (inside G (selected f n (readMask i W)) (f x)) := by
  refine ⟨pop5_length _ _,?_⟩
  rw [rimHits,pop5_value i (by omega),← d.labels.row G (readBits i W)]
  apply mass_congr
  intro j hj
  change digit i (W j &&& neighbor n b X j) = digit i (W j) * sees G (f x) (f j)
  rw [← d.neigh r q hj]
  simp only [digit,Nat.testBit_and]
  cases (W j).testBit i <;> cases (neighbor n b X j).testBit i <;> decide

lemma rimTri (d : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (h : n ≤ 19)
    (p : Seat n i Y y) (q : Seat n i X x) (xj : f x ∈ H.erase (f y))
    (base : holds i (rimBase n b Y X T)) :
    Triad G ((H.erase (f y)).erase (f x)) (selected f n (readMask i T)) := by
  simp only [rimBase,holds_and,holds_all r.live,holds_or,holds_inv r.live] at base
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,hj,e,rfl⟩ := select_get hu
    have hit := (holds_digit _ _).mpr e
    exact (d.low r v p q xj hj).mp (((base.2.2 j hj).resolve_left (not_not.mpr hit)).1)
  · rw [← d.labels.volume (readBits i T)]
    exact ((readCard (by omega : n<32) i T).same
      (Word.lit r.live (show 3<2^5 by decide)) r.live).mp base.2.1
  intro u hu w hw ne
  obtain ⟨j,hj,e,rfl⟩ := select_get hu
  obtain ⟨k,hk,a,rfl⟩ := select_get hw
  have hit := (holds_digit _ _).mpr e
  have t := ((base.2.2 j hj).resolve_left (not_not.mpr hit)).2 k hk
  rw [if_neg (show j ≠ k from fun eq => ne (congrArg f eq)),holds_or,holds_inv r.live] at t
  have e0 := t.resolve_left (not_not.mpr ((holds_digit _ _).mpr a))
  rw [holds_digit,r.a _ hj _ hk,d.a _ hj _ hk,sees_one] at e0
  exact e0
end Scene
end LaneCover.Pivot
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V}
variable {i j x y : ℕ} {b : Bank} {X Y T : Mask}
namespace Scene
variable {G}

lemma rimUnion (d : Scene G A H K R f n τ s) (q : Seat n i X x) (T : Mask) :
    selected f n (readMask i (fun j => X j ||| T j)) =
      insert (f x) (selected f n (readMask i T)) := by
  apply Subset.antisymm
  · intro u hu
    obtain ⟨j,hj,e,rfl⟩ := select_get hu
    have t := (holds_digit _ _).mpr e
    rw [holds_or,q.test j hj] at t
    exact mem_insert.mpr (t.imp (congrArg f) (d.rimMem hj T).mpr)
  intro u hu
  rcases mem_insert.mp hu with rfl|m
  · rw [d.rimMem q.lt,holds_or]
    exact Or.inl ((q.test _ q.lt).mpr rfl)
  obtain ⟨j,hj,e,rfl⟩ := select_get m
  rw [d.rimMem hj,holds_or]
  exact Or.inr ((holds_digit _ _).mpr e)

lemma rimRest (d : Scene G A H K R f n τ s) (r : Represents n i s b) (p : Seat n i Y y) (q : Seat n i X x) (T : Mask) :
    selected f n (readMask i (restRim b Y X T)) =
      K \ insert (f y) (insert (f x) (selected f n (readMask i T))) := by
  ext u
  by_cases hu : u ∈ K
  · obtain ⟨j,hj,rfl⟩ := d.labels.get hu
    rw [d.rimMem hj,restRim,holds_inv r.live,holds_or,holds_or,p.test j hj,q.test j hj,
      mem_sdiff,mem_insert,mem_insert,d.rimMem hj,show f j = f y ↔ j = y from ⟨d.inject hj p.lt,congrArg f⟩,
      show f j = f x ↔ j = x from ⟨d.inject hj q.lt,congrArg f⟩]
    tauto
  exact iff_of_false (fun e => hu (d.subset _ e)) (fun e => hu (mem_sdiff.mp e).1)

lemma rimValues (d : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (h : n ≤ 19)
    (p : Seat n i Y y) (q : Seat n i X x) (T : Mask) :
    Word i 8 (rimLeft n b Y X T)
      (across G (K \ insert (f y) (insert (f x) (selected f n (readMask i T)))) R + 4) ∧
    Word i 8 (rimRight n b Y X T)
      (n-5+(inside G (selected f n (readMask i T)) (f x) +
        inside G (insert (f x) (selected f n (readMask i T))) (f y))) := by
  have a := d.hitsWord r h q T
  have g := d.hitsWord r h p (fun j => X j ||| T j)
  rw [d.rimUnion q T] at g
  have := a.small
  have := g.small
  have right := (Word.lit r.live (show n-5 < 2^8 by omega)).add
    ((a.padded 3).add (g.padded 3) (by omega)) (by omega)
  refine ⟨?_,right⟩
  let W := restRim b Y X T
  have c : Word i 8 (border8 n b W) (across G (selected f n (readMask i W)) R) := by
    rw [← d.boundary (readBits i W)]
    exact borderWord r v h W
  have l : across G (selected f n (readMask i W)) R ≤ 8*n := by
    have g : ∀ j<n, readMask i W j * s.b j ≤ 8 := by
      intro j hj
      have := d.degBound (readBits i W) hj
      have := Nat.mul_le_mul_right (s.b j) (readBits (n:=n) i W j hj)
      omega
    rw [← d.boundary (readBits i W)]
    have := mass_le g
    omega
  have t := c.add (Word.lit r.live (show 4 < 2^8 by decide)) (by omega)
  rw [show selected f n (readMask i W) = _ from d.rimRest r p q T] at t
  exact t
end Scene
end LaneCover.Pivot
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V}
variable {i j x y : ℕ} {b : Bank} {X Y T : Mask}
namespace Scene
variable {G}

lemma rimCut (d : Scene G A H K R f n τ s) (p : Seat n i Y y) (q : Seat n i X x)
    (ry : f y ∈ roots G H) (rx : f x ∈ roots G (H.erase (f y)))
    {L : Finset V} (t : Triad G ((H.erase (f y)).erase (f x)) L)
    (lk : L ⊆ K) (lo : 8 ≤ n) (hi : 2*(n-5)+2 ≤ A.card) :
    n-5+1+(inside G L (f x)+inside G (insert (f x) L) (f y)-4)
    ≤ across G (K \ insert (f y) (insert (f x) L)) R +
      (if τ = 0 ∧ 2*(n-5)+2 = A.card then 1 else 0) := by
  let U := (H.erase (f y)).erase (f x)
  let C := insert (f y) (insert (f x) L)
  let D := K \ C
  have ck : C ⊆ K := insert_subset (d.labels.mem p.lt) (insert_subset (d.labels.mem q.lt) lk)
  have xy := (mem_erase.mp (mem_filter.mp rx).1).1
  have xt : f x ∉ L := fun h => notMem_erase _ _ (t.sub h)
  have yt : f y ∉ insert (f x) L := by
    intro h
    exact notMem_erase (f y) H ((mem_insert.mp h).elim
      (fun eq => False.elim (xy eq.symm)) (fun m => (mem_erase.mp (t.sub m)).2))
  have cc : C.card = 5 := by
    rw [show C = insert (f y) (insert (f x) L) from rfl,card_insert_of_notMem yt,card_insert_of_notMem xt,t.size]
  have size : D.card = n-5 := by
    exact (card_sdiff_of_subset ck).trans (by rw [cc,d.card])
  have ds : D ⊆ U \ L := by
    intro v hv
    obtain ⟨vk,vc⟩ := mem_sdiff.mp hv
    have a := d.front.sub vk
    simp only [C,mem_insert] at vc
    simp only [U,mem_sdiff,mem_erase]
    tauto
  have rest : U \ (D ∪ L) = R := by
    rw [d.front.rest]
    ext v
    have vx : v = f x → v ∈ K := fun e => e.symm ▸ d.labels.mem q.lt
    have vy : v = f y → v ∈ K := fun e => e.symm ▸ d.labels.mem p.lt
    have vt : v ∈ L → v ∈ K := fun e => lk e
    clear * - vx vy vt
    simp only [U,D,C,mem_sdiff,mem_erase,mem_insert,mem_union]
    tauto
  have enh : τ = 1 → ∀ S : Finset V, S.card + 5 ≥ A.card → S.card < A.card →
      twice G S + 14 ≤ 6*S.card := by
    intro e S l h
    have := d.front.p.strict l h
    omega
  have cut := hingeBoundary G d.front.p enh d.front.s ry rx (U:=U) rfl t ds
    (by omega) (by omega)
  rw [rest,size] at cut
  change n-5+1+(inside G L (f x)+inside G (insert (f x) L) (f y)-4)
    ≤ across G D R + _
  exact le_trans (Nat.le_add_right _ _) cut

lemma rimCap (d : Scene G A H K R f n τ s) (r : Represents n i s b) (v : ValidBank n b) (lo : 8 ≤ n) (hi : n ≤ 19)
    {P : Bool} (a : holds i (LaneCover.Pivot.boundary n b Y X T P)) :
    A.card ≤ 2*(n-5)+2 ∧ (P = true ∨ τ = 1 → A.card < 2*(n-5)+2) := by
  simp only [LaneCover.Pivot.boundary,holds_and] at a
  have g := (holds_and _ _ _).mp (show holds i (rimBase n b Y X T) from a.1)
  obtain ⟨y,x,p,q,ry,rx⟩ := d.lower r v g.1
  have tri := d.rimTri r v hi p q (mem_filter.mp rx).1 a.1
  obtain ⟨l,u⟩ := d.rimValues r v hi p q T
  by_cases h : 2*(n-5)+2 ≤ A.card
  · have cut := d.rimCut p q ry rx tri (d.subset _) lo h
    have w := a.2
    split at w
    · have lt := (l.less u).mp w
      split_ifs at cut <;> omega
    have le := (l.le u r.live).mp w
    rename_i pe
    simp [pe]
    split_ifs at cut <;> omega
  omega
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

def atLane (b : Bank) (j : ℕ) : State where
  a x y := digit j (b.a x y)
  hi x := value j (b.hi x)
  b x := value j (b.b x)
  cap p := value j (b.cap p)
  loss := value j b.loss
  sur := value j b.sur
  prev := b.prev.testBit j
  rank := value j b.rank

theorem atLane_represents {n j : ℕ} {b : Bank} (live : holds j b.active) :
    Represents n j (atLane b j) b :=
  ⟨live,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩

def initialCheck (s : State) (r : ℕ) : Bool :=
  (s.loss == 0) && !s.prev && (s.rank == r) && (s.cap false == 29) &&
  (s.cap true == 29) && (s.sur + mass 7 (fun x => s.hi x + 5) == 74) &&
  (List.range 7).all (fun x => s.b x + Degree 7 s.a x == s.hi x + 5)
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ} {s : State}

theorem initial_scene (p : Hinge G A H S τ) (lab : Labels 7 S f)
    (minA : 11 ≤ A.card ∨ τ = 1) (ok : initialCheck s j = true)
    (ga : ∀ x < 7, ∀ y < 7, s.a x y = sees G (f x) (f y))
    (hi : ∀ x < 7, s.hi x + 5 = inside G H (f x)) :
    Scene G A H S (H \ S) f 7 τ s ∧ s.rank = j := by
  simp only [initialCheck,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.all_eq_true,List.mem_range] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨loss,prev⟩,rank⟩,cf⟩,ct⟩,sur⟩,bd⟩
  refine ⟨⟨loss.symm ▸ p.start,lab.img,lab.inj,ga,hi,?_,?_,?_,?_,minA⟩,rank⟩
  · intro x hx
    have e : Degree 7 s.a x = inside G S (f x) :=
      (mass_congr (g:=binary G f x) (ga x hx)).trans (lab.degree G x)
    have := bd x hx
    have := p.start.degree (f x)
    have := hi x hx
    omega
  · cases (τ == 1) <;> simpa [cf,ct] using p.p.hi
  · have e : mass 7 (fun x => s.hi x + 5) = across G S H := by
      rw [mass_range,across,← lab.img,sum_image lab.inj]
      exact sum_congr rfl (fun x hx => hi _ (mem_range.mp hx))
    rw [← e]
    exact sur
  · simp [prev]
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

def openingBatch : Batch := archive 7 98 [pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3c00000000000000000000000],
pack [0x3f87c1dbe6ffdbfd1d7fffffb],
pack [0x3ffffffffffffffffffffffff],
pack [0xcfbfebefff7e773e79ee0ee5],
pack [0x33fbfffffffffffbfffffffff],
pack [0x3fb7ddc1f7e79e7a808008c00],
pack [0x3fffddffffffffffffefffd7b],
pack [0x3c00225a0018598d18711e39e],
pack [0x402e3e143b65f7e7fef2ff5],
pack [0x3f8be257b4c3c8effffff3ff],
pack [0x3fa601d5beadd9dc104b40133],
pack [0x1fffffeffffffffffff7ffecf],
pack [0x24011e2940032a0222c49c742],
pack [0x259f69a6178f621ed39fffbc],
pack [0x6002041a800411028020804],
pack [0x380860308156a3ee9101020f9],
pack [0x109c1a415807078fbcb73dc],
pack [0x3fa741c5b6a7d8f8104348c23],
pack [0x3f8681d5eeed9b5c020800114],
pack [0x797e2e111264a3fff7ffeef],
pack [0x0],
pack [0x220000000000000000020],
pack [0x3fffddfffffffffffffffffdf],
pack [0x1fffffefffffffffffe7ffc6b],
pack [0x2000001000000000001800394],
pack [0x0],
pack [0x30cb5c21cdafba6e6aec9ef52],
pack [0xc00221800100100000000000],
pack [0x27ce61138dbcd16d483803a94],
pack [0x1bfffffdffffbffeffefffd7b],
pack [0x0],
pack [0x329bd182e9c4de0d8d11ed2ac],
pack [0x402e38043a2160602812d10],
pack [0x8609269c874ddf87d6e02e5],
pack [0x3ffffff9effebb6c78291fd1a],
pack [0x0],
pack [0x3d83e610b0c389ff8693f11a],
pack [0x208086724146110796e02e5],
pack [0xc742da8c37c375000800400],
pack [0x3f3cbde773497e9ffff7ff3ff],
pack [0x0],
pack [0x3d308047620142938616e0206],
pack [0x1040048291c1000e9],
pack [0x537adf77bdf7ff397f7f93ef],
pack [0x3fffd3cffee1c693ffdfe5eef],
pack [0x0],
pack [0x3e49743889be196c20001ed10],
pack [0x2000000a000000000000],
pack [0x3fdfff7a8dbebb6c6c3f1fd10],
pack [0x3ffffffffffffdfffffefffff],
pack [0x0],
pack [0x3ffffffffffffffffffffffff],
pack [0x0],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x0],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3d1e06587a7ffffbc9c1faff1],
pack [0x3c040718727ffffb81c1fbff1],
pack [0x3c000618727ffffb81c1faff1],
pack [0x3c000618727ffffb81c1faff1],
pack [0x3c000618727ffffb81c1faff1],
pack [0x3fff9e78d8000047e3e0500e],
pack [0x2aaaaaaaaaaaaaaaaaaaaaaa],
pack [0x3cccccccccccccccccccccccc],
pack [0x3f0f0f0f0f0f0f0f0f0f0f0f0],
pack [0x3ff00ff00ff00ff00ff00ff00],
pack [0x3ffff0000ffff0000ffff0000],
pack [0xffffffff00000000],
pack [0x3ffffffff0000000000000000]]
def openingBank := unpack 7 openingBatch
def openingState (j : ℕ) := atLane openingBank j
set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in

theorem opening_check :
    (List.range 98).all (fun j => initialCheck (openingState j) (min j 94)) = true := by
  decide +kernel
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ}

theorem opening (p : Hinge G A H S τ) (lab : Labels 7 S f)
    (minA : 11 ≤ A.card ∨ τ = 1) (bound : j < 98)
    (ga : ∀ x < 7, ∀ y < 7, (openingState j).a x y = sees G (f x) (f y))
    (hi : ∀ x < 7, (openingState j).hi x + 5 = inside G H (f x)) :
    Scene G A H S (H \ S) f 7 τ (openingState j) ∧
    (openingState j).rank = min j 94 ∧ Represents 7 j (openingState j) openingBank := by
  have h := List.all_eq_true.mp opening_check j (List.mem_range.mpr bound)
  have e := initial_scene p lab minA h ga hi
  exact ⟨e.1,e.2,atLane_represents ((live_width _ _).mpr bound)⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

def catalogue := Seven.book ++ Seven.bareBook

def agrees (j : ℕ) (t : Shape) : Bool :=
  let s := openingState j
  (List.range 7).all fun x =>
    ((s.hi x + 5) == t.2[x]?.getD 0) &&
    (List.range 7).all fun y => s.a x y == (if (t.1[x]?.getD 0).testBit y then 1 else 0)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in

theorem catalogue_check :
    (List.range 98).all (fun j => agrees j (catalogue[j]?.getD ([],[]))) = true := by
  decide +kernel
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H S : Finset V} {f : ℕ → V} {τ j : ℕ}
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

structure SpreadInput where
  depth : ℕ
  size : ℕ
  starts : ℕ
  W : Mask
  cs : Tape
namespace SpreadInput

def staged (a : SpreadInput) (n : ℕ) (b : Bank) :=
  stage a.depth a.size a.starts (frame n b a.W)

def children (a : SpreadInput) (n : ℕ) (b : Bank) :=
  let D := a.staged n b
  stream n (unpack n D) (frameMarks n D) a.cs

def nextBank (a : SpreadInput) (n : ℕ) (b : Bank) :=
  compress (n+1) a.depth a.size (a.children n b)

def clears (a : SpreadInput) (n : ℕ) (b : Bank) :=
  let D := a.staged n b
  let c := a.children n b
  (minus b.active (adviceMask n b a.W) == 0) &&
  groupCheck (n+6) a.depth a.size a.starts (frame n b a.W) a.cs &&
  checkRow n (unpack n D) (frameMarks n D) a.cs &&
  safe (compact a.depth 1 (width a.size) c.active) c.active

theorem valid (a : SpreadInput) (n : ℕ) (b : Bank) : ValidBank (n+1) (a.nextBank n b) :=
  valid_unpack _ _
end SpreadInput
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A H K R : Finset V} {f : ℕ → V} {n τ i : ℕ} {b : Bank} {s : State} {a : SpreadInput}

theorem Scene.grow (z : Scene G A H K R f n τ s)
    (r : Represents n i s b) (v : ValidBank n b) (hn : n ≤ 18)
    (ok : a.clears n b = true) :
    ∃ (x : V) (t : State) (j : ℕ), t.rank = s.rank ∧
      Scene G A H (insert x K) (R.erase x) (extendPoint n f x) (n+1) τ t ∧
      Represents (n+1) j t (a.nextBank n b) := by
  simp only [SpreadInput.clears,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨w,links⟩,row⟩,safe⟩ := ok
  have high : holds i (adviceMask n b a.W) := by
    by_contra q
    exact holds_empty w ((holds_minus _ _ _).mpr ⟨r.live,q⟩)
  obtain ⟨ad,live⟩ := z.advised r v (by omega) high
  obtain ⟨x,xr,dx,least⟩ := z.minimal ad live
  have base : 7 ≤ n := by rw [← z.card]; exact z.front.low
  obtain ⟨j,rr,same,m⟩ := r.grouped v (by omega)
    (assign n (inside G R x) (inside G H x) (touch G f x)) links
  obtain ⟨t,rank,u,rt⟩ := z.output (valid_unpack _ _) rr hn ad xr dx least same m row
  obtain ⟨y,ry⟩ := rt.compress (stream_valid (valid_unpack _ _) _ _) (by omega) safe
  exact ⟨x,t,y,rank,u,ry⟩

def Occupied (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (τ n : ℕ) (b : Bank) :=
  ∃ (H K R : Finset V) (f : ℕ → V) (s : State) (i : ℕ),
    Scene G A H K R f n τ s ∧ Represents n i s b ∧ Echo.Earlier G A τ s.rank

theorem Occupied.grow (o : Occupied G A τ n b) (v : ValidBank n b) (hn : n ≤ 18)
    (ok : a.clears n b = true) : Occupied G A τ (n+1) (a.nextBank n b) := by
  obtain ⟨H,K,R,f,s,i,z,r,e⟩ := o
  obtain ⟨x,t,j,rank,u,rt⟩ := z.grow r v hn ok
  exact ⟨H,_,_,_,t,j,u,rt,rank.symm ▸ e⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A : Finset V} {τ n i : ℕ} {b : Bank} {D : Batch}

theorem Occupied.impossible (o : Occupied G A τ n b) (empty : b.active=0) : False := by
  obtain ⟨_,_,_,_,_,_,_,r,_⟩ := o
  exact holds_empty empty r.live

theorem Occupied.relay (o : Occupied G A τ n b) (v : ValidBank n b) (hn : 5≤n)
    (ok : equiv (n+6) (package n b) D = true) :
    Occupied G A τ n (unpack n D) := by
  obtain ⟨H,K,R,f,s,i,z,r,e⟩ := o
  exact ⟨H,K,R,f,s,i,z,r.relay v hn ok,e⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit
variable {A H K R : Finset V} {n τ : ℕ} {s : State} {f : ℕ → V} {x : V} {W : Mask}
variable {i j l a y z : ℕ} {b : Bank} 

structure Trim where
  size : ℕ
  caps : List Planes
  core : List ℕ
  pair : List Planes
  tri : List ℕ
namespace Trim

def cut (c : Trim) (p : Bool) := field (fun j => Echo.matrix c.caps p.toNat j) 0 5
def Q (c : Trim) : Mask := fun j => c.core[j]?.getD 0
def T (c : Trim) : Mask := fun j => c.tri[j]?.getD 0
def X (c : Trim) (n : ℕ) (b : Bank) := Echo.compact b.active (if n≤16 then 4 else 5) c.pair 0
def Y (c : Trim) (n : ℕ) (b : Bank) := Echo.compact b.active (if n≤16 then 4 else 5) c.pair 1

def admissible (c : Trim) (n : ℕ) (b : Bank) (p : Bool) :=
  let h := c.cut p
  let small := 2*(n-5)+2
  let hit := fun u => boundary n b (c.Y n b) (c.X n b) c.T u
  let bound := fun m => inv b.active (below h (literal 5 b.active m))
  inv b.active (below h (b.cap p)) ||| coreTest n b c.Q h p |||
    (hit false &&& bound (small-p.toNat)) ||| (hit true &&& bound (small-1))

def certified (c : Trim) (n : ℕ) (b : Bank) : Bool :=
  minus b.active (c.admissible n b false &&& c.admissible n b true) == 0

def enoughCap (c : Trim) (n : ℕ) (b : Bank) (P : Bool) :=
  inv b.active (below (c.cut P) (literal 5 b.active (max (11) (n-3))))

def apply (c : Trim) (n : ℕ) (b : Bank) : Bank :=
  {b with active := b.active &&& (c.enoughCap n b false ||| c.enoughCap n b true)
          cap := c.cut}

def check (c : Trim) (n : ℕ) (b : Bank) : Bool :=
  c.certified n b && readyBank n c.size (c.apply n b)

def result (c : Trim) (n : ℕ) (b : Bank) : Bank :=
  dense n c.size (c.apply n b)

lemma length (c : Trim) (P : Bool) : (c.cut P).length = 5 := by simp [cut,field]

lemma valid (c : Trim) (v : ValidBank n b) : ValidBank n (c.apply n b) :=
  ⟨v.hi,v.b,c.length,v.loss,v.sur,v.rank⟩
end Trim
namespace Scene
variable {G}

lemma shrink (e : Scene G A H K R f n τ s) (g : Represents n i s b) (v : ValidBank n b) (lo : 8≤n) (hi : n≤19)
    {c : Trim} (ok : c.certified n b=true) :
    A.card ≤ value i (c.cut (τ==1)) := by
  rw [Trim.certified,beq_iff_eq] at ok
  have a : holds i (c.admissible n b (τ==1)) := by
    have u : holds i (c.admissible n b false &&& c.admissible n b true) := by
      by_contra h
      exact holds_empty ok ((holds_minus _ _ _).mpr ⟨g.live,h⟩)
    cases (τ==1)
    · exact ((holds_and _ _ _).mp u).1
    exact ((holds_and _ _ _).mp u).2
  have w : Word i 5 (c.cut (τ==1)) (value i (c.cut (τ==1))) := ⟨c.length _,rfl⟩
  have r : Word i 5 (b.cap (τ==1)) (s.cap (τ==1)) := ⟨v.cap _,g.cap _⟩
  simp only [Trim.admissible,holds_or,holds_and] at a
  rcases a with ((q|q)|⟨t,q⟩)|⟨t,q⟩
  · exact e.cap.trans ((r.le w g.live).mp q)
  · exact e.coreTestBound g hi (c.length _) q
  · have l := e.rimCap g v lo hi t
    have := ((Word.lit g.live (show 2*(n-5)+2-(τ==1).toNat<2^5 by omega)).le w g.live).mp q
    have := e.front.p.tau
    rcases (show τ=0 ∨ τ=1 by omega) with rfl|rfl <;> simp at * <;> omega
  have l := (e.rimCap g v lo hi t).2 (Or.inl rfl)
  have := ((Word.lit g.live (show 2*(n-5)+2-1<2^5 by omega)).le w g.live).mp q
  omega

lemma trimmed (e : Scene G A H K R f n τ s) (g : Represents n i s b) (v : ValidBank n b) (lo : 8≤n) (hi : n≤19)
    {c : Trim} (ok : c.check n b=true) :
    ∃ (j : ℕ) (t : State), t.rank = s.rank ∧ Scene G A H K R f n τ t ∧ Represents n j t (c.result n b) := by
  rw [Trim.check,Bool.and_eq_true] at ok
  have a := e.shrink g v lo hi ok.1
  let t := {s with cap := fun p => value i (c.cut p)}
  have h : Scene G A H K R f n τ t :=
    ⟨e.front,e.im,e.inj,e.a,e.hi,e.b,a,e.sur,e.prev,e.minA⟩
  have k : holds i (c.enoughCap n b (τ==1)) := by
    have w : Word i 5 (c.cut (τ==1)) (value i (c.cut (τ==1))) := ⟨c.length _,rfl⟩
    apply ((Word.lit g.live (show max (11) (n-3)<2^5 by omega)).le w g.live).mpr
    have := e.size
    have := e.front.p.ac
    by_cases z : τ=1 <;> simp [z] at a ⊢ <;> omega
  have u : Represents n i t (c.apply n b) := by
    refine ⟨?_,g.a,g.hi,g.b,fun _ => rfl,g.loss,g.sur,g.prev,g.rank⟩
    simp only [Trim.apply,holds_and,holds_or]
    refine ⟨g.live,?_⟩
    cases eq : (τ==1) <;> rw [eq] at k <;> first | exact Or.inl k | exact Or.inr k
  obtain ⟨j,r⟩ := u.dense (c.valid v) (by omega) ok.2
  exact ⟨j,t,rfl,h,r⟩
end Scene
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

  {A : Finset V} {τ n : ℕ} {b : Bank} {c : Veto}

theorem Occupied.sieved (o : Occupied G A τ n b) (v : ValidBank n b) (hn : 5≤n)
    (ok : sieveOK n b c = true) : Occupied G A τ n (sieve n b c) := by
  obtain ⟨H,K,R,f,s,i,z,r,e⟩ := o
  obtain ⟨j,g⟩ := z.sieved r v hn e ok
  exact ⟨H,K,R,f,s,j,z,g,e⟩

theorem Occupied.feed (o : Occupied G A τ n b) (v : ValidBank n b)
    (lo : 5≤n) (hi : n≤18) {a : SpreadInput}
    (ok : (a.clears n b && sieveOK (n+1) (a.nextBank n b) c) = true) :
    Occupied G A τ (n+1) (sieve (n+1) (a.nextBank n b) c) := by
  rw [Bool.and_eq_true] at ok
  exact (o.grow v hi ok.1).sieved (a.valid n b) (by omega) ok.2
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical

def launchWindow (lo hi : ℕ) := portion 7 lo (hi-lo) openingBank

theorem valid_launchWindow (lo hi : ℕ) : ValidBank 7 (launchWindow lo hi) :=
  valid_unpack _ _

def Cleared (n : ℕ) (b : Bank) : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {τ : ℕ}, ¬ Occupied G A τ n b

theorem cleared_empty {b : Bank} {n : ℕ} (e : b.active = 0) : Cleared n b :=
  by intro _ _ _ _ _ _ _ o; exact o.impossible e
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit

structure Wave where
  spread : SpreadInput
  veto : Veto
  trim : Trim

def Wave.start (a : Wave) (n : ℕ) (b : Bank) :=
  sieve (n+1) (a.spread.nextBank n b) a.veto

def Wave.check (a : Wave) (n : ℕ) (b : Bank) :=
  (decide (7≤n ∧ n≤18)) && (a.spread.clears n b && sieveOK (n+1)
    (a.spread.nextBank n b) a.veto) && a.trim.check (n+1) (a.start n b)

def Wave.finish (a : Wave) (n : ℕ) (b : Bank) :=
  a.trim.result (n+1) (a.start n b)

def exhausted (n : ℕ) (b : Bank) : List Wave → Bool
  | [] => b.active == 0
  | w::ws => w.check n b && exhausted (n+1) (w.finish n b) ws
variable {G} {n τ : ℕ} {b : Bank} {A : Finset V}

lemma Occupied.wave (o : Occupied G A τ n b) (v : ValidBank n b) {w : Wave}
    (ok : w.check n b = true) : Occupied G A τ (n+1) (w.finish n b) := by
  rw [Wave.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lo,hi⟩,u⟩,q⟩ := ok
  obtain ⟨H,K,R,f,s,i,z,r,e⟩ := o.feed v (by omega) hi u
  obtain ⟨j,t,a,m,g⟩ := z.trimmed r (validDense _ _ _) (by omega) (by omega) q
  exact ⟨H,K,R,f,t,j,m,g,a.symm ▸ e⟩

lemma exhaust {ws : List Wave} (v : ValidBank n b) (a : exhausted n b ws = true) : Cleared n b := by
  induction ws generalizing n b with
  | nil => exact cleared_empty (beq_iff_eq.mp a)
  | cons w ws ih =>
    rw [exhausted,Bool.and_eq_true] at a
    intro V _ _ G _ A τ o
    exact ih (validDense _ _ _) a.2 G (o.wave v a.1)

def closed (lo hi : ℕ) (ws : List Wave) := exhausted 7 (launchWindow lo hi) ws

lemma byWindow {lo hi : ℕ} {ws : List Wave} (u : PLift (closed lo hi ws = true)) :
    Cleared 7 (launchWindow lo hi) :=
  exhaust (valid_launchWindow lo hi) u.down
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot
open Orbit

def checkedTo (m : ℕ) (D : Batch) (n : ℕ) (b : Bank) : List Wave → Bool
  | [] => decide (5≤n ∧ n=m) && equiv (n+6) (package n b) D
  | w::ws => w.check n b && checkedTo m D (n+1) (w.finish n b) ws

lemma joined {m n : ℕ} {D : Batch} {b : Bank} {ws : List Wave}
    (v : ValidBank n b) (ok : checkedTo m D n b ws=true)
    (c : Cleared m (unpack m D)) : Cleared n b := by
  induction ws generalizing n b with
  | nil =>
    rw [checkedTo,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨l,rfl⟩,q⟩ := ok
    intro V _ _ G _ A τ o
    exact c G (o.relay v l q)
  | cons w ws ih =>
    rw [checkedTo,Bool.and_eq_true] at ok
    intro V _ _ G _ A τ o
    exact ih (validDense _ _ _) ok.2 G (o.wave v ok.1)
end LaneCover.Pivot
end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Orbit Finset
open scoped Classical
def token (j : ℕ) := (0x516a53dd45a8cf750aa33bd42a1cef4528b9d850a0e76056839f91986b5c182939f05492a7c4562a97000a0c66016831f905a387e1924a9f905aa87e4692ae711593a7c06646df11993b7c8691ee7004a0c760928b1f850a0cf646626d710a9a5de42a4e77860a4f5c1924a77851a1e76416a31f86593a7e1928b9f8a0a4f7c4561397009a0d7e1c2939f9159aa7c416931f8a49aa7e4268b5f90a9a9de4664bf5915a8e7e426a65f861a1d7e816ab1f864a2dde8662ed7115a2ef645687bd8a496b7c1966e1f90a98dde342a3f5909a8d7e426aa5f870a4d7e456a3bd91598fc634666df074969de3526adf01982b5c4660ed7090a8ed60564ab586492b5e18656d70a49ab5e28656df091a1fd60664af586492b9e06649d786191b5e18283d7894aaed61964ed7864a2f5e1d25ad791993bd64568ebd91593ad64666af581492a564269a5f909a397e1964ee7919937d62926ae78a199b5e291a9d79199a7d62526ab586496b9c14687b58a0a8f5e >>> (30*j))*32+31
def grade (j x : ℕ) := 5 + (token j >>> (21+2*x))%4
def wire (j x y : ℕ) := (token j).testBit (x*(x-1)/2+y)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem token_check :
    (List.range 98).all (fun j =>
      let t := catalogue[j]?.getD ([],[])
      (List.range 7).all fun x => (grade j x == Seven.deg t x) &&
        (List.range x).all fun y => wire j x y == Seven.edge t x y) = true := by
  decide +kernel

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A H S : Finset V} {t j : ℕ} {s : Shape} {l : List V}
def Match7 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (j : ℕ) (H : Finset V) (f : ℕ → V) :=
  H.card=A.card+3 ∧ twice G H=twice G A+30 ∧ Set.InjOn f ↑(range 7) ∧
    ∀ x<7,f x∈H ∧ inside G H (f x)=grade j x ∧
    ∀ y<x, wire j x y=true ↔ G.Adj (f x) (f y)

lemma described (a : Seven.Shown G A H l t s) (b : j<98) (m : catalogue[j]?=some s) :
    Match7 G A j H a.atV := by
  have chk := List.all_eq_true.mp token_check j (List.mem_range.mpr b)
  simp only [m,Option.getD_some,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at chk
  refine ⟨a.g.s.size,a.g.s.edges,?_,?_⟩
  · intro x hx y hy
    exact (a.inject (mem_range.mp hx) (mem_range.mp hy)).mp
  intro x hx
  refine ⟨a.g.sub ?_,(a.degree x hx).trans (chk x hx).1.symm,?_⟩
  · rw [← a.whole]
    exact mem_image_of_mem _ (mem_range.mpr hx)
  intro y hy
  rw [(chk x hx).2 y hy]
  exact a.links hx (hy.trans hx)
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Finset Orbit
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Itinerary (R : Finset V) (f : ℕ → V) (n : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (l,h)::steps => n ≤ 8 ∧ ∃ x ∈ R, inside G R x ≤ 3 ∧
    (∀ y ∈ R, inside G R y ≤ 3 → numeral n (touch G f x) ≤ numeral n (touch G f y)) ∧
    l ≤ numeral n (touch G f x)+2^n*inside G R x ∧ numeral n (touch G f x)+2^n*inside G R x < h ∧
    Itinerary (R.erase x) (extendPoint n f x) (n+1) steps

def Scheduled (A : Finset V) (τ n : ℕ) (steps : List (ℕ × ℕ)) (b : Bank) : Prop :=
  ∃ (H K R : Finset V) (f : ℕ → V) (s : State) (i : ℕ),
    Scene G A H K R f n τ s ∧ Represents n i s b ∧ Echo.Earlier G A τ s.rank ∧
    Itinerary G R f n steps

variable {G} {A : Finset V} {τ n l h : ℕ} {steps : List (ℕ × ℕ)} {b : Bank} {w : Wave}
lemma Scheduled.forget (o : Scheduled G A τ n steps b) : Occupied G A τ n b := by
  obtain ⟨H,K,R,f,s,i,z,r,p,_⟩ := o
  exact ⟨H,K,R,f,s,i,z,r,p⟩

lemma Scheduled.next (o : Scheduled G A τ n ((l,h)::steps) b)
    (v : ValidBank n b) (ok : w.check n b=true) (u : anyN n w.spread.W = 0) :
    ∃ H K R f s i, Scene G A H K R f (n+1) τ s ∧ Represents (n+1) i s (w.finish n b) ∧
      l ≤ numeral n (s.a n)+2^n*s.b n ∧ numeral n (s.a n)+2^n*s.b n < h ∧ n ≤ 8 ∧
      (∀ {c : Bank} {j}, Represents (n+1) j s c → Scheduled G A τ (n+1) steps c) := by
  obtain ⟨H,K,R,f,s,i,z,r,p,plan⟩ := o
  rw [Itinerary] at plan
  obtain ⟨small,x,xr,xd,least,lb,ub,rest⟩ := plan
  rw [Wave.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨lo,hi⟩,a,e⟩,q⟩ := ok
  simp only [SpreadInput.clears,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨⟨⟨d,links⟩,row⟩,safe⟩ := a
  have high : holds i (adviceMask n b w.spread.W) := by
    by_contra g
    exact holds_empty d ((holds_minus _ _ _).mpr ⟨r.live,g⟩)
  obtain ⟨ad,_⟩ := z.advised r v (by omega) high
  have empty : selected f n (readMask i w.spread.W) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨j,hj,_⟩ := mem_image.mp hy
    obtain ⟨hj,bit⟩ := mem_filter.mp hj
    exact holds_empty u ((holds_any i _ _).mpr ⟨j,mem_range.mp hj,(holds_digit i _).mpr bit⟩)
  have dx : inside G R x + inside G (selected f n (readMask i w.spread.W)) x ≤ 3 := by
    simpa only [empty,inside,sum_empty,add_zero] using xd
  obtain ⟨j,rr,same,m⟩ := r.grouped v (by omega)
    (assign n (inside G R x) (inside G H x) (touch G f x)) links
  obtain ⟨t,rank,b1,rt⟩ := z.output (valid_unpack _ _) rr hi ad xr dx
    (fun y hy le => least y hy (by omega)) same m row
  obtain ⟨y,ry⟩ := rt.compress (stream_valid (valid_unpack _ _) _ _) (by omega) safe
  obtain ⟨k,g⟩ := b1.sieved ry (w.spread.valid n b) (by omega) (rank.symm ▸ p) e
  obtain ⟨j',t',rank',b2,rep⟩ := b1.trimmed g (validDense _ _ _) (by omega) (by omega) q
  have ca : numeral n (t'.a n) = numeral n (touch G f x) := by
    apply sum_congr rfl
    intro a' ha'
    rw [b2.a n (by omega) a' (by have := mem_range.mp ha';omega)]
    simp [extendPoint,touch,ne_of_lt (mem_range.mp ha'),sees,G.adj_comm x]
  have cb : t'.b n = inside G R x := by
    rw [b2.b n (by omega),inside_erase G xr x]
    simp [extendPoint]
  refine ⟨_,_,_,_,_,_,b2,rep,by rw [ca,cb];exact lb,by rw [ca,cb];exact ub,small,?_⟩
  intro c j'' r'
  exact ⟨_,_,_,_,_,_,b2,r',(rank'.trans rank).symm ▸ p,rest⟩
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Orbit Finset
open scoped Classical
def connect (j x y : ℕ) :=
  if x=y then 0 else if wire j (max x y) (min x y) then 1 else 0
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
lemma connections :
    (List.range 98).all (fun j => (List.range 7).all fun x =>
      ((openingState j).hi x + 5 == grade j x) &&
      (List.range 7).all fun y => (openingState j).a x y == connect j x y) = true := by
  decide +kernel

def vol (j : ℕ) := (List.range 7).map (grade j) |>.sum
def full (j : ℕ) := (List.range 7).map (fun x => ((List.range 7).map (connect j x)).sum) |>.sum
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
lemma volumes :
    (List.range 98).all (fun j => decide (2*vol j + 14 ≤ 70 + full j)) = true := by
  decide +kernel

lemma sum_seven (f : ℕ → ℕ) : ∑ i ∈ range 7,f i = ((List.range 7).map f).sum := by
  change ∑ i ∈ range 7,f i = ([0,1,2,3,4,5,6].map f).sum
  simp [sum_range_succ]
  omega

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
  {A H : Finset V} {t j : ℕ} {f : ℕ → V}
lemma Match7.edge (a : Match7 G A j H f) {x y : ℕ} (hx : x<7) (hy : y<7) :
    connect j x y = sees G (f x) (f y) := by
  rcases lt_trichotomy x y with h|rfl|h
  · simp [connect,sees,h.ne,max_eq_right h.le,min_eq_left h.le,(a.2.2.2 y hy).2.2 x h,G.adj_comm]
  · simp [connect,sees]
  simp [connect,sees,h.ne',max_eq_left h.le,min_eq_right h.le,(a.2.2.2 x hx).2.2 y h]

variable [Fintype V] [LinearOrder V]
lemma Match7.start (a : Match7 G A j H f) (p : Platform G A t) (b : j<98) :
    Scene G A H ((range 7).image f) (H \ (range 7).image f) f 7 t (openingState j) ∧
    (openingState j).rank = min j 94 ∧ Represents 7 j (openingState j) openingBank := by
  have chk := List.all_eq_true.mp connections j (List.mem_range.mpr b)
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at chk
  have sub : (range 7).image f ⊆ H := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (a.2.2.2 i (mem_range.mp hi)).1
  have size : ((range 7).image f).card=7 := by rw [card_image_of_injOn a.2.2.1,card_range]
  have e : across G ((range 7).image f) H = vol j := by
    rw [across,sum_image a.2.2.1,vol,← sum_seven]
    exact sum_congr rfl fun i hi => (a.2.2.2 i (mem_range.mp hi)).2.1
  have d : twice G ((range 7).image f) = full j := by
    rw [twice,sum_image a.2.2.1,full,← sum_seven]
    apply sum_congr rfl
    intro i hi
    rw [inside,sum_image a.2.2.1,← sum_seven]
    exact sum_congr rfl fun k hk => (a.edge (mem_range.mp hi) (mem_range.mp hk)).symm
  have h := p.seven (H:=H) ⟨a.1,a.2.1⟩ sub size (by
    rw [e,d]
    exact of_decide_eq_true (List.all_eq_true.mp volumes j (List.mem_range.mpr b)))
  exact opening h ⟨a.2.2.1,rfl⟩ (Or.inl p.ac) b
    (fun x hx y hy => ((chk x hx).2 y hy).trans (a.edge hx hy))
    (fun x hx => (chk x hx).1.trans (a.2.2.2 x hx).2.1.symm)
end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Orbit Finset
open scoped Classical
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
variable [LinearOrder V]
def rem (H : Finset V) (f : ℕ → V) (n : ℕ) := H \ (range n).image f
def mark (f : ℕ → V) (n : ℕ) (x : V) := ∑ i ∈ range n, if G.Adj (f i) x then 2^i else 0
def best (H : Finset V) (f : ℕ → V) (n : ℕ) (x : V) :=
  if inside G (rem H f n) x ≤ 3 then mark G f n x else 2^n
def trackTag (H : Finset V) (f : ℕ → V) (n : ℕ) :=
  mark G f n (f n) + 2^n*inside G (rem H f n) (f n)
def FitsSteps (a b : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | [(l,h)] => l≤a ∧ a<h
  | [(l,h),(u,v)] => l≤a ∧ a<h ∧ u≤b ∧ b<v
  | _ => False

variable {G} {A H : Finset V} {f g : ℕ → V} {n : ℕ}
lemma mark_eq {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {f g : ℕ → V} {n : ℕ} (same : ∀ i < n, g i=f i) (x : V) :
    mark G f n x = numeral n (touch G g x) := by
  apply sum_congr rfl
  intro i hi
  simp [touch,sees,same i (mem_range.mp hi),mul_ite]

lemma mark_lt {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (n : ℕ) (x : V) :
    mark G f n x < 2^n := by
  rw [mark_eq (g:=f) (fun _ _ => rfl)]
  exact numeral_lt _ _ fun _ _ => sees_le _ _ _

lemma tag_lt [Fintype V] (h : Eight G) (H : Finset V) (f : ℕ → V) (n : ℕ) (l : n=7 ∨ n=8) :
    trackTag G H f n < 16384 := by
  have d := (inside_mono G (subset_univ (rem H f n)) (f n)).trans (h _).le
  have m := mark_lt G f n (f n)
  unfold trackTag
  rcases l with rfl|rfl <;> omega

def Pref (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (f : ℕ → V) :=
  ∀ i,7 ≤ i → i < 9 → f i∈rem H f i ∧ ∀ y∈rem H f i,best G H f i (f i)≤best G H f i y

lemma beginStep (p : Pref G H f) (w : Weak G (rem H f 7)) (lo : 7≤n) (hi : n≤8)
    (same : ∀ i < n, g i=f i) {l r : ℕ} {steps : List (ℕ × ℕ)}
    (a : l ≤ trackTag G H f n) (b : trackTag G H f n < r)
    (next : Itinerary G (rem H f (n+1)) (extendPoint n g (f n)) (n+1) steps) :
    Itinerary G (rem H f n) g n ((l,r)::steps) := by
  obtain ⟨x,d⟩ := p n lo (by omega)
  have sub : rem H f n ⊆ rem H f 7 := by
    intro z hz
    have m := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨m.1,?_⟩
    intro v
    obtain ⟨i,hi,rfl⟩ := mem_image.mp v
    exact m.2 (mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le lo),rfl⟩)
  have y : Weak G (rem H f n) := by
    rintro ⟨U,u,c⟩
    exact w ⟨U,u.trans sub,c⟩
  obtain ⟨z,m,low⟩ := weak_point G y ⟨_,x⟩
  have e : inside G (rem H f n) (f n) ≤ 3 := by
    by_contra bad
    have u := d z m
    rw [best,if_neg bad,best,if_pos (show inside G (rem H f n) z ≤ 3 by omega)] at u
    exact (mark_lt G f n z).not_ge u
  have eq : (rem H f n).erase (f n) = rem H f (n+1) := by
    ext i
    simp [rem,range_add_one]
    tauto
  unfold trackTag at a b
  rw [Itinerary]
  refine ⟨hi,_,x,e,?_,by rw [← mark_eq same];exact a,by rw [← mark_eq same];exact b,by rw [eq];exact next⟩
  intro v hv k
  have u := d v hv
  rw [best,if_pos e,best,if_pos k] at u
  rwa [← mark_eq same,← mark_eq same]

lemma route (p : Pref G H f) (w : Weak G (rem H f 7)) {steps : List (ℕ × ℕ)}
    (fit : FitsSteps (trackTag G H f 7) (trackTag G H f 8) steps) :
    Itinerary G (rem H f 7) f 7 steps := by
  match steps with
  | [] => exact True.intro
  | [(l,h)] => exact beginStep p w le_rfl (by decide) (fun _ _ => rfl) fit.1 fit.2 True.intro
  | [(l,h),(u,v)] =>
    apply beginStep p w le_rfl (by decide) (fun _ _ => rfl) fit.1 fit.2.1
    exact beginStep p w (by decide) (by decide) (fun i _ => by simp [extendPoint];tauto)
      fit.2.2.1 fit.2.2.2 True.intro
  | _::_::_::_ => exact False.elim fit

end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
open Orbit Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A H : Finset V} {f : ℕ → V} {t j l r : ℕ} {steps : List (ℕ × ℕ)}

lemma enter (p : Platform G A t) (jk : j<98) (match7 : Match7 G A j H f)
    (pr : ∀ i < min j 94, ∀ K g, ¬Match7 G A i K g) (pref : Pref G H f)
    (window : l≤j ∧ j<r ∧ FitsSteps (trackTag G H f 7) (trackTag G H f 8) steps) :
    Scheduled G A t 7 steps (launchWindow l r) := by
  obtain ⟨z,rank,d⟩ := match7.start p jk
  have prev : Echo.Earlier G A t (openingState j).rank := by
    rw [rank]
    intro i v s hit h
    obtain ⟨K,u,m,q⟩ := h
    have a : Seven.Shown G A K u t s := ⟨m,q⟩
    have len : Seven.book.length = 94 := by decide +kernel
    have e : catalogue[i]? = some s := by
      rw [catalogue,List.getElem?_append_left (show i < Seven.book.length by omega),hit]
    exact pr i v K a.atV (described a (by omega) e)
  have d' : Represents 7 (j-l) (openingState j) (launchWindow l r) :=
    d.portion (valid_unpack _ _) (by decide) window.1 (by omega)
  exact ⟨_,_,_,_,_,_,z,d',prev,route pref z.front.weak window.2.2⟩

end OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover
/-- Decode raw bit planes of binary variable indices. -/
def pivots (u idx : Nat) : List Nat → Nat
  | [] => u
  | m :: ms =>
    let part := pivots u (idx >>> 1) ms
    part &&& (if idx % 2 = 1 then m else u ^^^ m)

def runLeft : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,w => w
  | k+1,d,m,w =>
    runLeft k (2*d) (m &&& (m >>> d)) (w ||| (m &&& (w >>> d)))

def expand : Nat → Nat → Nat → Nat → List Nat → List Nat → List (Column Nat)
  | _,_,_,_,_,[] => []
  | k,u,i,ends,code,x :: xs =>
    let p := pivots u i code
    let left := runLeft k 1 (u ^^^ ends) p
    let right := (((ends <<< 1) - (p <<< 1)) &&& (u ^^^ (ends <<< 1)))
    ⟨x,left,right⟩ :: expand k u (i+1) (ends ||| p) code xs

def groupPaths (depth u starts : Nat) (code order : List Nat) :=
  expand depth u 0 (inv u (minus u starts >>> 1)) code order
end LaneCover
namespace LaneCover.Pivot.Exterior
open Orbit
variable {A H K R U : Finset V} {n i τ : ℕ} {s : State} {b : Bank} {f : ℕ → V} {W : Mask}

lemma outside (d : Scene G A H K R f 14 τ s) (loss : s.loss = 6) :
    ∃ x ∉ K, mass 14 (touch G f x) = 5 := by
  have p := d.front.p
  have l := d.front.depth
  unfold Depth at l
  have := p.tau
  have r : R.card = 0 := by omega
  have kh : K = H := eq_of_subset_of_card_le d.front.sub (by
    have := d.front.order
    have := d.front.s.size
    omega)
  have non : Hᶜ.Nonempty := card_pos.mp (by
    have := card_compl H
    have := p.n
    have := p.ac
    have := d.front.s.size
    omega)
  obtain ⟨x,xh,u⟩ := weak_point G
    (strong_weak G p.eight p.bad (level_core G p.b d.front.s (by decide))) non
  refine ⟨x,kh.symm ▸ mem_compl.mp xh,?_⟩
  have c : inside G K x = 5 := by
    rw [kh]
    have weak := strong_weak G p.eight p.bad (level_core G p.b d.front.s (by decide))
    have := p.n
    have := p.ac
    have := p.ae
    have := d.front.s.size
    have := d.front.s.edges
    have := card_compl H
    have := degree_count G p.eight H
    have q := degree_count G p.eight Hᶜ
    rw [cut_symm] at q
    have := card_erase_of_mem xh
    have cap := weak_cap G (Hᶜ.erase x)
      (fun s => weak (strong_mono G s (erase_subset _ _))) (by omega)
    have t := twice_insert G (notMem_erase x Hᶜ)
    rw [insert_erase xh] at t
    have := inside_mono G (erase_subset x Hᶜ) x
    have := inside_add G p.eight x H
    omega
  rw [← c,mass_range,inside,← d.im,sum_image d.inj]
  apply sum_congr rfl
  intro j _
  simp [touch,sees,G.adj_comm (f j)]

def fails (b : Bank) (W : Mask) :=
  coreTest 15 b W (literal 5 b.active 10) false &&&
    below (pop5 15 W) (literal 5 b.active 15)

lemma cannot (p : Platform G A τ) (lab : Labels 15 U f) (a : holds i b.active)
    (rep : ∀ x<15, ∀ y<15, digit i (b.a x y) = sees G (f x) (f y)) :
    ¬ holds i (fails b W) := by
  intro h
  let S := selected f 15 (readMask i W)
  have bits := readBits (n:=15) i W
  have row (x : ℕ) (hx : x<15) : Word i 5 (row5 15 b W x) (inside G S (f x)) := by
    have q := row5Word (atLane_represents (n:=15) a) (by decide) W hx
    refine ⟨q.len,q.val.trans ?_⟩
    rw [← lab.row G bits]
    apply mass_congr
    intro y hy
    change readMask i W y * digit i (b.a x y) = _
    rw [rep x hx y hy]
    rfl
  have num := readCard (show 15<32 by decide) i W
  rw [lab.volume bits] at num
  rw [fails,coreTest,holds_and,holds_and] at h
  have bound : S.card < 15 := (num.less (Word.lit a (show 15<2^5 by decide))).mp h.2
  have co : Core G S := by
    have g := h.1.1
    simp only [isCore,holds_and,holds_any,holds_all a,holds_or,holds_inv a] at g
    obtain ⟨⟨j,hj,m⟩,low⟩ := g
    refine ⟨⟨f j,select_mem hj ((holds_digit _ _).mp m)⟩,?_⟩
    intro y hy
    obtain ⟨x,hx,w,rfl⟩ := select_get hy
    have u := (low x hx).resolve_left (not_not.mpr ((holds_digit _ _).mpr w))
    exact le_of_not_gt (fun lt => u (((row x hx).less (Word.lit a (show 4<2^5 by decide))).mpr lt))
  have := p.ac
  have cap := Platform.headBound G p (S:=S) (by omega) ⟨_,Subset.rfl,co⟩
  have dbl : Word i 8 (double8 15 b W) (twice G S) := by
    rw [show twice G S = mass 15 (fun x => readMask i W x * inside G S (f x)) from
      (lab.select_sum bits (fun y => inside G S y)).symm]
    exact wordCollect (fun j hj => ((row j hj).masked (W j)).padded 3) (by
      rw [lab.select_sum bits]
      change twice G S < 2^8
      omega)
  have v := (((Word.lit a (show 10<2^5 by decide)).twice.twice.padded 3).add
    (Word.lit a (show 14+2*false.toNat<2^10 by decide)) (by decide))
  have y := dbl.small
  have ft : false.toNat = 0 := rfl
  have eq : S.card = (selected f 15 (readMask i W)).card := rfl
  have := ((tenWord num).less (v.add (dbl.padded 2) (by omega))).mp h.1.2
  omega

end LaneCover.Pivot.Exterior
namespace LaneCover.Pivot.Exterior
open Orbit

def catBits (k l r : ℕ) := (l &&& width k) ||| (r <<< k)
lemma catLo {i k : ℕ} (l r : ℕ) (h : i<k) :
    digit i (catBits k l r) = digit i l := by
  have m := (live_width i k).mpr h
  simp [digit,catBits,Nat.testBit_shiftLeft,show (width k).testBit i = true from m,not_le.mpr h]
lemma catHi (i k l r : ℕ) :
    digit (k+i) (catBits k l r) = digit i r := by
  have m : ¬ holds (k+i) (width k) := by rw [live_width]; omega
  unfold holds at m
  simp [digit,catBits,Nat.testBit_shiftLeft,m]

def count (h : ℕ) : ℕ → ℕ → ℕ
  | 0,0 => h
  | 0,_+1 => 0
  | _+1,0 => h
  | n+1,r+1 => count h n (r+1) + count h n r

def tuples (h l x : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => x
  | n+1,0 => if l<n+1 then 0 else x
  | n+1,r+1 => catBits (count h n (r+1))
      (if l=n then tuples h l 0 n (r+1) else tuples h l x n (r+1))
      (if l=n then tuples h l (width h) n r else tuples h l x n r)

lemma complete {h n i : ℕ} {w : Mask} (hi : i<h) (bits : ∀ x<n, w x≤1) :
    ∃ j < count h n (mass n w), ∀ l x, digit j (tuples h l x n (mass n w)) =
      if l<n then w l else digit i x := by
  induction n with
  | zero => exact ⟨i,hi,fun l x => by simp [tuples]⟩
  | succ n ih =>
    obtain ⟨j,hj,m⟩ := ih (fun x hx => bits x (by omega))
    rw [mass_step]
    have := bits n (by omega)
    by_cases z : w n=0
    · rw [z,add_zero]
      cases q : mass n w with
      | zero =>
        refine ⟨i,hi,?_⟩
        intro l x
        by_cases hl : l<n+1
        · have eq : w l=0 := by
            symm
            apply mass_exact (n:=n+1) (f:=fun _ => 0) (g:=w)
              (fun _ _ => Nat.zero_le _) _ hl
            have b := mass_step n w
            omega
          simp [tuples,hl,eq,digit]
        simp [tuples,hl]
      | succ r =>
        rw [q] at hj m
        refine ⟨j,by rw [count];omega,?_⟩
        intro l x
        rw [tuples,catLo _ _ hj]
        by_cases u : l=n
        · subst l; simp [m,z]; simp [digit]
        simp only [if_neg u,m,show l<n+1 ↔ l<n by omega]
    · rw [show w n=1 by omega]
      refine ⟨count h n (mass n w+1)+j,by rw [count]; omega,?_⟩
      intro l x
      rw [tuples,catHi]
      by_cases u : l=n
      · subst l
        simp [m,show w n = 1 by omega,(holds_digit _ _).mp ((live_width i h).mpr hi)]
      simp only [if_neg u,m,show l<n+1 ↔ l<n by omega]

end LaneCover.Pivot.Exterior
namespace LaneCover.Pivot.Exterior
open Orbit
variable {n h i τ : ℕ} {b : Bank} {W : Mask}

def larger (h : ℕ) (b : Bank) : Bank :=
  {b with active := tuples h 14 b.active 14 5
          a := fun x y =>
            if x=14 then tuples h y 0 14 5
            else if y=14 then tuples h x 0 14 5
            else tuples h 14 (b.a x y) 14 5}

def check (h : ℕ) (b : Bank) (W : Mask) : Bool :=
  let c := larger h b
  (minus b.active (width h &&& exactW b.active b.loss (literal 3 b.active 6)) == 0) &&
  (minus c.active (fails c W) == 0)

lemma closed (v : ValidBank 14 b) (ok : check h b W = true) : Cleared 14 b := by
  intro V _ _ G _ A τ o
  obtain ⟨H,K,R,f,s,i,d,r,_⟩ := o
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  have both : holds i (width h &&& exactW b.active b.loss (literal 3 b.active 6)) := by
    by_contra u
    exact holds_empty ok.1 ((holds_minus _ _ _).mpr ⟨r.live,u⟩)
  rw [holds_and,live_width] at both
  have los : Word i 3 b.loss s.loss := ⟨v.loss,r.loss⟩
  have loss := (los.same (Word.lit r.live (show 6<2^3 by decide)) r.live).mp both.2
  obtain ⟨x,miss,eq⟩ := outside G d loss
  have z := complete (n:=14) (w:=touch G f x) both.1 (fun t _ => sees_le G (f t) x)
  rw [eq] at z
  obtain ⟨j,_,m⟩ := z
  have live : holds j (larger h b).active := by
    rw [holds_digit]
    change digit j (tuples h 14 b.active 14 5)=1
    rw [m,if_neg (by decide)]
    exact (holds_digit _ _).mp r.live
  have rep : ∀ u<15, ∀ t<15, digit j ((larger h b).a u t) =
      sees G (extendPoint 14 f x u) (extendPoint 14 f x t) := by
    intro u hu t ht
    by_cases l : u=14
    · subst u
      by_cases y : t=14
      · subst t; simp [larger,m,extendPoint,sees]; simp [digit]
      simp [larger,m,show t<14 by omega,extendPoint,y,touch,sees,G.adj_comm x]
    by_cases y : t=14
    · subst t; simp [larger,l,m,show u<14 by omega,extendPoint,touch]
    simp [larger,l,y,m,r.a u (by omega) t (by omega),d.a u (by omega) t (by omega),extendPoint]
  exact holds_empty ok.2 ((holds_minus _ _ _).mpr
    ⟨live,cannot G d.front.p (extendLabels d.labels miss) live rep⟩)

end LaneCover.Pivot.Exterior
namespace LaneCover.Pivot.Exterior

def endMask (b : Bank) := exactW b.active b.loss (literal 3 b.active 6)
def terminal (b : Bank) := setLive b (b.active &&& endMask b)
def pending (b : Bank) := setLive b (minus b.active (endMask b))
def normal (b : Bank) (size : ℕ) := dense 14 size (pending b)
def separated (b : Bank) (size h : ℕ) (W : Mask) : Bool :=
  readyBank 14 size (pending b) &&
    (readyBank 14 size (terminal b) && check h (dense 14 size (terminal b)) W)

lemma split {b : Bank} {size h : ℕ} {W : Mask} (v : ValidBank 14 b)
    (ok : separated b size h W = true)
    (rest : Cleared 14 (normal b size)) : Cleared 14 b := by
  intro V _ _ G _ A τ o
  obtain ⟨H,K,R,f,s,i,d,r,e⟩ := o
  simp only [separated,Bool.and_eq_true] at ok
  by_cases t : holds i (endMask b)
  · have u := r.setLive ((holds_and _ _ _).mpr ⟨r.live,t⟩)
    obtain ⟨j,m⟩ := u.dense (v.setLive _) (by decide) ok.2.1
    exact closed (validDense _ _ _) ok.2.2 G ⟨H,K,R,f,s,j,d,m,e⟩
  have u := r.setLive ((holds_minus _ _ _).mpr ⟨r.live,t⟩)
  obtain ⟨j,m⟩ := u.dense (v.setLive _) (by decide) ok.1
  exact rest G ⟨H,K,R,f,s,j,d,m,e⟩

end LaneCover.Pivot.Exterior
namespace LaneCover.Pivot.Shores
def inflate (size actual mask : ℕ) (a : Planes) : Planes :=
  let b := follow (stretch size.log2.succ (width size) mask)
    ⟨width actual,fun i _ => a[i]?.getD 0⟩
  field (fun i => b.data i 0) 0 a.length
end LaneCover.Pivot.Shores

namespace LaneCover.Pivot.Shores
def decodeSymbols (size count : ℕ) (tab indices : Planes) : Planes :=
  let u := width size
  field (fun j => anyN count (fun i =>
    if (tab[j]?.getD 0).testBit i then pivots u i indices else 0)) 0 tab.length

def mergePlanes (a b : Planes) := List.zipWith (fun x y => x ||| y) a b

def lookup2 (size first tailSize tailCount : ℕ)
    (tab tailTab indices tailIndices : Planes) : Planes :=
  let escaped := pivots (width size) (width indices.length) indices
  mergePlanes (decodeSymbols size first tab indices)
    (inflate size tailSize escaped (decodeSymbols tailSize tailCount tailTab tailIndices))
end LaneCover.Pivot.Shores
namespace LaneCover.Pivot.Shores

def tagged (n l h : ℕ) (b : Bank) : Bank :=
  let y := field (b.a n) 0 n ++ b.b n
  let g := pad (15-(n+3)) y
  setLive b (b.active &&& minus (below g (literal 15 b.active h)) (below g (literal 15 b.active l)))

def road (c : ℕ) (e : Mask) (steps : List (ℕ × ℕ)) (n : ℕ) (b : Bank) :
    List Wave → Bool
  | [] => b.active == 0
  | w::ws =>
    let a := w.finish n b
    let z := w.trim.size
    w.check n b && (match steps with
      | (l,h)::tail =>
        let t := tagged n l h a
        (decide (h < 2^15) && anyN n w.spread.W == 0) && readyBank (n+1) z t &&
          road c e tail (n+1) (dense (n+1) z t) ws
      | [] =>
        if n=13 ∧ 0<c then
          Exterior.separated a z c e && exhausted 14 (Exterior.normal a z) ws
        else road c e [] (n+1) a ws)
end LaneCover.Pivot.Shores
namespace LaneCover.Pivot.Shores
variable {b : Bank} {n l h i : ℕ} {s : State}

lemma withField (i : ℕ) (x y : Mask) (n : ℕ) (e : ∀ j<n, digit i (x j) = y j) (p : Planes) :
    value i (field x 0 n ++ p) = numeral n y + 2^n * value i p := by
  induction n generalizing p with
  | zero => simp [field,numeral]
  | succ n ih =>
    have q : field x 0 (n+1) = field x 0 n ++ [x n] := by
      simp [field,List.range_succ]
    rw [q,List.append_assoc]
    change value i (field x 0 n ++ x n :: p) = _
    rw [ih (fun j hj => e j (by omega)),value,e n (by omega),numeral_next,pow_succ]
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc]

lemma tagMember (v : ValidBank (n+1) b) (r : Represents (n+1) i s b)
    (short : n ≤ 8) (bound : h < 2^15)
    (lo : l ≤ numeral n (s.a n)+2^n*s.b n) (hi : numeral n (s.a n)+2^n*s.b n < h) :
    Represents (n+1) i s (tagged n l h b) := by
  have a : Word i 15 (pad (15-(n+3)) (field (b.a n) 0 n ++ b.b n))
      (numeral n (s.a n)+2^n*s.b n) := by
    refine ⟨?_,?_⟩
    · simp only [pad,List.length_append,field,List.length_map,List.length_range,
        v.b n (by omega),emptyWord,List.length_replicate]
      omega
    rw [pad_value,withField i _ (s.a n) n (fun j hj => r.a n (by omega) j (by omega)),
      r.b n (by omega)]
  refine r.setLive ((holds_and _ _ _).mpr ⟨r.live,(holds_minus _ _ _).mpr ⟨?_,?_⟩⟩)
  · exact (a.less (Word.lit r.live bound)).mpr hi
  · exact fun z => Nat.not_lt.mpr lo ((a.less (Word.lit r.live (show l<2^15 by omega))).mp z)
end LaneCover.Pivot.Shores
namespace LaneCover.Pivot.Shores
variable {G} {A : Finset V} {τ n c : ℕ} {e : Mask}
    {steps : List (ℕ × ℕ)} {b : Bank} {ws : List Wave}

lemma impossible (v : ValidBank n b) (ok : road c e steps n b ws = true)
    (o : Scheduled G A τ n steps b) : False := by
  induction ws generalizing n b steps with
  | nil =>
    rw [road,beq_iff_eq] at ok
    exact o.forget.impossible ok
  | cons w ws ih =>
    rw [road.eq_def,Bool.and_eq_true] at ok
    obtain ⟨a,rest⟩ := ok
    cases steps with
    | nil =>
      by_cases fin : n=13 ∧ 0<c
      · obtain ⟨rfl,lt⟩ := fin
        simp [lt] at rest
        exact Exterior.split (validDense _ _ _) rest.1
          (exhaust (validDense _ _ _) rest.2) G (o.forget.wave v a)
      simp only [if_neg fin] at rest
      obtain ⟨H,K,R,f,s,i,d,r,p⟩ := o.forget.wave v a
      exact ih (validDense _ _ _) rest ⟨H,K,R,f,s,i,d,r,p,trivial⟩
    | cons step steps =>
      obtain ⟨l,h⟩ := step
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at rest
      obtain ⟨⟨⟨bound,u⟩,safe⟩,cont⟩ := rest
      obtain ⟨H,K,R,f,s,i,_,r,lo,hi,small,next⟩ := o.next v a u
      have hit := tagMember (validDense _ _ _) r small bound lo hi
      obtain ⟨j,d⟩ := hit.dense ((validDense _ _ _).setLive _) (by
        rw [Wave.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
        have := a.1.1.1
        omega) safe
      exact ih (validDense _ _ _) cont (next d)

end LaneCover.Pivot.Shores

end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot.Shores

def route (m : ℕ) (D : Batch) (steps : List (ℕ × ℕ)) (n : ℕ) (b : Bank) :
    List Wave → Bool
  | [] => decide (5 ≤ n ∧ n=m) && equiv (n+6) (package n b) D
  | w::ws =>
    let a := w.finish n b
    let z := w.trim.size
    w.check n b && (match steps with
      | (l,h)::tail =>
        let t := tagged n l h a
        (decide (h < 2^15) && anyN n w.spread.W == 0) && readyBank (n+1) z t &&
          route m D tail (n+1) (dense (n+1) z t) ws
      | [] => route m D [] (n+1) a ws)

variable {G} {A : Finset V} {τ n m c : ℕ} {e : Mask} {D : Batch}
    {steps : List (ℕ × ℕ)} {b : Bank} {ws ys : List Wave}

lemma forced (v : ValidBank n b) (ok : route m D steps n b ws = true)
    (o : Scheduled G A τ n steps b) : Occupied G A τ m (unpack m D) := by
  induction ws generalizing n b steps with
  | nil =>
    rw [route,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨l,rfl⟩,q⟩ := ok
    exact o.forget.relay v l q
  | cons w ws ih =>
    rw [route.eq_def,Bool.and_eq_true] at ok
    obtain ⟨a,rest⟩ := ok
    cases steps with
    | nil =>
      obtain ⟨H,K,R,f,s,i,d,r,p⟩ := o.forget.wave v a
      exact ih (validDense _ _ _) (steps:=[]) rest ⟨H,K,R,f,s,i,d,r,p,trivial⟩
    | cons step steps =>
      obtain ⟨l,h⟩ := step
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at rest
      obtain ⟨⟨⟨bound,u⟩,safe⟩,cont⟩ := rest
      obtain ⟨H,K,R,f,s,i,_,r,lo,hi,small,next⟩ := o.next v a u
      have hit := tagMember (validDense _ _ _) r small bound lo hi
      obtain ⟨j,d⟩ := hit.dense ((validDense _ _ _).setLive _) (by
        rw [Wave.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
        have := a.1.1.1
        omega) safe
      exact ih (validDense _ _ _) cont (next d)

lemma prevent (v : ValidBank n b) (ok : route m D steps n b ws = true)
    (r : road c e [] m (unpack m D) ys = true) (o : Scheduled G A τ n steps b) : False := by
  obtain ⟨H,K,R,f,s,i,d,q,p⟩ := forced v ok o
  exact impossible (valid_unpack _ _) r ⟨H,K,R,f,s,i,d,q,p,trivial⟩

end LaneCover.Pivot.Shores
namespace LaneCover.Pivot.Shores

def strip (size len starts : ℕ) (cols : Planes) :=
  let u := width size
  (inflate size len starts cols).map (repeatRight size.log2.succ 1 (minus u starts))

def compactArchive (n size : ℕ) (xs : Planes) :=
  let b := unpack n (archive n size xs)
  let digits := fun j =>
    let d := adder (literal 3 b.active 5) (pad 1 (b.hi j)) 0
    let row := (pop5 n (b.a j)).take 3
    adder d (row.map (inv b.active)) b.active
  package n {b with b := digits}

end LaneCover.Pivot.Shores


end OMA.S_ban_linial_internal_partitions_eight_regular
namespace OMA.S_ban_linial_internal_partitions_eight_regular
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace LaneCover.Pivot.Shores.H7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x2fb6f9be6dbe6ab8e47552],
pack [0x39554f533553378a452198],
pack [0x3b5d6d5bb95bbb9a4d2592],
pack [0x24a290a440a44265b2da64]]; let ends := pivots (width 86) 15 baseCode; let startsPilot := (width 86) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 86 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 86) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x16000000065db2d86c]; let hi := pack [0x1b5556add8addd43379c0d]; Veto.mk 85 [(inflate 85 22 (lo) [ pack [0x3e9ff],
pack [0x2e84c],
pack [0x3ee84c],
pack [0x0]]),(inflate 85 22 (lo) [ pack [0x91ffd],
pack [0x3d1fff],
pack [0x117b3],
pack [0x0]]),(inflate 85 14 (hi &&& lo) [ pack [0x3c00],
pack [0x3ff],
pack [0x3d10],
pack [0x0]]),(inflate 85 14 (hi &&& lo) [ pack [0x3d12],
pack [0x3dde],
pack [0x3cce],
pack [0x0]])] (minus hi lo) [[0x241c0931,0x3f000ff0,0x1b0006c0,0x0],[0x1c7e3f1ee,0x0,0x11,0x0],[0x17f925ff9,0x1ffffffff,0xbf0daff1,0x0],[0x1f844fe16,0x1c0fff00e,0x1c0207020,0x0],[0x89002241,0x1ff007fc0,0x40ff900f,0x0],[0xff800f,0x3f,0x1ffffffce,0x0],[0x12ff8480,0x1ffffffff,0x124ffc93e,0x0]] [43, 44, 46, 48, 60, 71, 78, 91, 102, 115]) (Trim.mk 30 [[ pack [0x3fc783ff],
pack [0x3e0000],
pack [0x3fff83ff],
pack [0x3fc183ff],
pack [0x3fc183ff]],[ pack [0x3ff9f3ff],
pack [0x60c00],
pack [0x3fffffff],
pack [0x3fc183ff],
pack [0x3fc183ff]]] (inflate 30 10 (pack [0x3e7c00]) [ pack [0x3ff],
pack [0x3ff],
pack [0x37b],
pack [0x2f7],
pack [0x3ff],
pack [0x0],
pack [0x1ef],
pack [0x3ff]]) [[],[]] [])),
(let baseCode := [ pack [0x35334ce575354ed54ece575354ed54ece575354ed54ece555354cd54cce555354cd54cce555354cd54cca4b72acaea69db359b91a4b91a274b1391a34b1391a4882ad2c54b1b91a396ad2c54b1b91a226ca],
pack [0x2eddd7db8edbb573b57db8edbb573b57db8edbb573b57db8edbb573b57db8edbb573b57db8edbb573b57e3eadcb71db1b5dcf92ac892acb326a12acb26a12ac8eab949a926a12ac803949a926a12acb6b87],
pack [0x249186c924912661266c924912661266c924912661266c924912661266c924912661266c9249126612668ee64992492d1518c920809208272209208322092080cb38c88322092081078c883220920838f9e],
pack [0x3b6618b6db66d986d98b6db66d986d98b6db66d986d98b6db66d986d98b6db66d986d98b6db66d986d988099b66db6c16a610edf76edf722ddf6df72ddf6df768c27377cddf6df76da7377cddf6df720060]]; let ends := pivots (width 650) 15 baseCode; let startsPilot := (width 650) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 650 startsPilot (fun x => ([ pack [0x1010],
pack [0x1099],
pack [0x1000],
pack [0x89],
pack [0x10],
pack [0x1099],
pack [0x89],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 650) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x9b41b25cda000025da5cda000025dedb40004bb4b9b400004bb573680000977eda00025dfdfeae5f067550af530eefb6b83f5950bd7f7d72a1bfb944c4]; let hi := pack [0x92010ecc912402da87cc912402da87521201b50d99224805b50f3244900b6a1a90900da801feae5f06f400ae00318fe0500f5800a0476d7001bd984003]; Veto.mk 488 [(inflate 488 227 (lo) [ pack [0x1a000d0006800000000000000000f08000000404100001017c2d0c0],
pack [0x404100000000400000],
pack [0x6901a080d0405040682034101410000e7f9080000000cc60180212210],
pack [0x16e45f722fb92fb917dc8bee4beff000000707fb03ee039ee081c092f]]),(inflate 488 227 (lo) [ pack [0x1ee47f723fb93fb91fdc8fee4feff004066f6fc303ea039a6081c012e],
pack [0x7fe5fff2fff97ff97ffcbffe5ffff00e7fef6fc303ea039a6081c812e],
pack [0x16e45f722fb92fb917dc8bee4beff002000858c003800012000008126],
pack [0x1a000d0006800680034001a0000ff180108004fc11fc611f7e376d0]]),(inflate 488 114 (hi &&& lo) [ pack [0x3c78f1c78f1c039fe000000000000],
pack [0xabffffffffffff],
pack [0x3fffffffffffffffe000080010012],
pack [0x0]]),(inflate 488 114 (hi &&& lo) [ pack [0x1020410204198000002980010012],
pack [0x3870e3870e374600007d980de012],
pack [0x8102081020cc000007d180ce000],
pack [0x3c78f1c78f1c039ffaf0000000100]])] (minus hi lo) [[0x1060861207c0f87076,0x1c7fc7f3f8ff1f9f76,0x1c1fc1f1f83f078f60,0x1],[0xfff7fefe00000008c,0x0,0x73,0x0],[0x1200a0100400800005,0x380380c0700e0608d,0x1180981c0300606005,0xc7f47e3f8ff1f9f72],[0x80880419ff3fbf9a,0x1380b81c0700e06088,0x100000000004,0x0],[0x1406c070680d018361,0xc7f47e3f8ff1f9f00,0x380380c0700e060a9,0x0],[0x380380c0700e06061,0x16,0xfff7fefffffffff40,0x100080100000000088],[0x81901819032060c00,0xc7f47e3f8ff1f9ffb,0x1060861200c018109a,0x380380c0700e06004]] [4, 16, 46, 48, 56, 71, 91, 92]) (Trim.mk 192 [[ pack [0xfa3fd553faac7ab8ff554feab1eae3dfdff7fffffffffffe],
pack [0xa0001100004002800044000100000000000000000000],
pack [0xfa3ff543fba87ae8ffd50feea1eba3dfdff7fffffffffffe],
pack [0xffbf5ff3eefe7fbefd7fcfbbf9fefbdfdff7fffffffffffe],
pack [0xfa3f5543eaa87aa8fd550faaa1eaa3dfdff7fffffffffffe]],[ pack [0xfa7f5557eaacfab9fd555faab3eae7ffffffffffffffffff],
pack [0xa0081101004002802044040100000000000000000000],
pack [0xfa7ff54ffba9fae9ffd53feea7eba7ffffffffffffffffff],
pack [0xffff5ff7eefeffbffd7fdfbbfbfeffffffffffffffffffff],
pack [0xfa7f5547eaa8faa9fd551faaa3eaa7ffffffffffffffffff]]] (inflate 192 47 (pack [0x580aab81557055602aae0555c1558000000000000000000]) [ pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x6ffcd9bff366],
pack [0x5abff56affd5],
pack [0x7bfdfdeff7f7],
pack [0x77e7efdf9fbf],
pack [0x39797fe5e5ff],
pack [0x77e7efdf9fbf],
pack [0x7fffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xb71da76ae76ad46a353546db8ed36e3b4db8ed3ab72dc769d5b96e3b4a96d4545b71da6dc769b71da756e5b8ed3ab72dc7696dc769111b636db1b34ced8d9dab9b6db1b3b5736db63676ae6db6c6ced5cdb6d8d9dab9b6db1b7e769f9dadf9dad7da9d72b6df9da7e76b7e7697da9d729cd4ed5c69ab4d2fb6f8bed4eb95255496a73672a6cba71f6a75ca6cba71f6a75ca911166565f6a75cadb46cba71f6a75ca9eb73e76b7adcf9dadb2e9c7da9d72b6deb73e769eb73e76b7adcf9da69523497da9d72a6cba75f6a75ca7db7deb73e76b6cba71f6a75cadb7535e733babef32b7d6e75bbf3b5adf5b9d6efced7df4d2a4c334fadcf9da6911a699a554e6a,0x29aadab54db71da6dc7696dc769dab9dab6dc769dab9dab55abaaeaadb71da6dc769b71da756edb8ed3ab76dc7696dc769dab9dab55aad5d55b6e3b4db8ed36e3b4eaddb71da756edb8ed2adb55556dc769b71da6dc769d5bb6e3b4eaddb71da5b71da76ae76adb71da76ae76ad46a6a9aa36dc769b71da6dc769d5b96e3b4eadcb71da5],
pack [0x7df7ddf76df77cbe5f2fcbbefbeafbefabefbeb77d9f7df5bbecfbefaf8d7cfcf7df7d5f7df57df7d6efb3efbeb77d9f7df5df7df59997bddbdeebd7def777ddaebbdeeefbb5d77bdddf76baef7bbbeed75def777ddaebbdeedddf5777d9777d9355b7db549777d5ddf65ddf5355b7db57bbbeedbf77efa6aab29aadbeda373ed36d95db46676d8d56df6d6676d8d56df6d1ddb4d1ccd56df6d5276676d8d56df6d1b7d9ddf66df6777d999db6355b7db549b7d9ddf5b7d9ddf66df6777d75b4d9d355b7db46676d8d56df6d25149b7d9ddf66676d8d56df6d527f9b3d9ed754998ed6fb5beceefa3b5bed6fb3bbea93efbedb57a6df6777d75ddf7cdd73ebdd,0x3af9afafd77df7d5f7df5df7df77ddb7dddf7df77ddb7ddf2f97e5f977df7d5f7df57df7d6efb3efbeb77d9f7df5df7df77ddb7ddf2f97cbf2efbefabefbeafbefaddf67df7d6efb3efbebe35f3f3df7df57df7d5f7df5bbecfbefaddf67df7d77df7ddf76df777df7ddf76df77cbe5f97e5df7df57df7d5f7df5bbecfbefaddf67df7d7],
pack [0x10410044404451a8d46d1a88208220820882083110441041888220820a2551d1d10410441041104106220882083110441041441041333108488422154421011102a88420222055108404440aa21080888154421011102a88424904124101241011040100001241049040490411040100161008892c224922082088200800247491004100062100441004006210044100400199c4c3c44100400006621004410040019104904064412410188401104010000191049041910490406441241041019091040100062100441004001001191049040621004410040000593890482408332e3220c8824820b8c883220920810649286e120e4412410419924990474b08,0x22a0aa2d15104104410414410401110111441040111011146a368da3510410441041104106220882083110441041441040111011146a351b46a2082088208220820c441104106220882082895474744104110410441041888220820c441104105104100444044510410044404451a8da368d44104110410441041888220820c441104105],
pack [0xefbeefbb8fbb9048241104f7df73df7dcf7df72eefbbefb9777ddf7dca1a90101efbee7befb9efbee5ddf77df72eefbbefb97befb9111ef7af7bd2087bdebeee3d4f7bd7ddc7a9ef7afbb8f53def5f771ea7bdebeee3d4f7bd76fb9dbeeddbeedefbfeffbefdbee76fbb76fb9efbfeff99edf770cbdb8e3df7dcf7dff7fda4049effbeffb5deffbbeffbfe5deffbbeffbfed11033c37beffbfefbc5deffbbeffbfed6efb6fbb5bbedbeed77bfeefbfeffbef6efb6fb96efb6fbb5bbedbee79c66e9efbfeffb5deffbbeffbfeefbef6efb6fbb5deffbbeffbfefbe6176fb7dbb6d119cddf377db7dd27377cddf6df76db8e3091ebc5bbedbee7911c709e404cf6,0x2123521109efbee7befb97befbbeee3eee7befbbeee3eee4120882209efbee7befb9efbee5ddf77df72eefbbefb97befbbeee3eee4120904413df7dcf7df73df7dcbbbeefbee5ddf77df7286a40407befb9efbee7befb9777ddf7dcbbbeefbee5efbeefbb8fbb9efbeefbb8fbb90482208827befb9efbee7befb9777ddf7dcbbbeefbee5]]; let ends := pivots (width 3102) 15 baseCode; let startsPilot := (width 3102) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3102 startsPilot (fun x => ([ pack [0x1e4f05e0f04f05e0f05c8000600c80c1673f8],
pack [0x1e4f05e0f04f05e0f05c8000678e8021679fe],
pack [0x124901a0b04901a0b0448000600000c067a78],
pack [0x40604403046044030480000078e00e000b9e],
pack [0x600c80c123ba0],
pack [0x1e4f05e0f04f05e0f05c8000678e8021671e6],
pack [0x80604a0c00604a0c01000000782002040006],
pack [0x1e49014040090140401c80000182800000000],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 3102) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x3fffc84280541863800031dd1863800031ddfffff4214014028204214000a4618e0000c777ffffd08500500a08108500029fffe84280280504084280014830c7000063ba30c7000063bbffffe842802805040842800148c31c00018eefffffa10a00a01410210a00053fffd08500500a081085000290000700000780000000000000000000000000000000000000000b300130001c0c070013019418184a049468000dbfe0000062489600a800381558c12c01380079e00c0027c0d8c0074004c01800e0780070013c100ca80303904aa9d809304a0000380044e001c0e00070013f8600000007f9c20100ca10001c0bff7fc88806949ffe904d]; let hi := pack [0x421122220800000400020800000400000000bd09f08913ddbd09f7c488200000100000000287a242674f7687a7d9d200004211b95b2fb87397e6cb4410000008000410000008000000017a13e11227bb7a13ef891040000020000000050f4484ce9eed0f4fb3a40000842372b65f70e72fcd96318c06ef5b85bb8000efb7700037d6e000df5b8005f5b800beb74007a005e8023400044e803400501a002000010001fc01a000511f740dbc7aaaf22437c0002807d800cd83f0000c8a6c019a1a00005b00066c3609155806440000207b2480171b60033bb1340001b600066c0193730dff8062cf66935eb6d033400000744000020000780]; let ij := (mergePlanes (inflate 1998 580 (minus lo hi) (lookup2 580 3 127 5 [ pack [0x7],
pack [0x0],
pack [0x0],
pack [0x7],
pack [0x5],
pack [0x5],
pack [0x1],
pack [0x2]] [ pack [0x1e],
pack [0x1c],
pack [0x1c],
pack [0x3],
pack [0x9],
pack [0x1d],
pack [0x11],
pack [0x0]] [ pack [0xffff02a948a949ffffe0002a949efffe0003fffc000552915293ffffc00055293dfffc0007fff8000ffe039e66dc00881c681e0b9ef9823c7f39ef0038f8e3e3ffd9c724002028883],
pack [0xffc0000200001f83e00020ffc0004000000001ff80000400003f07c00041ff8000801fdef9f2253330c7062c1fd87ffdfbecfd023c6fefb9bffe67792ea2c0330c]] [ pack [0xffe000007ff00003f8f2390918071],
pack [0x7ffffe003fffff000000000000000000],
pack [0x1ffc00000ffe000000000000000]])) (inflate 1998 639 (minus hi lo) (lookup2 639 15 14 3 [ pack [0x1846],
pack [0x284],
pack [0x19f8],
pack [0x0],
pack [0x2ef7],
pack [0x2d18],
pack [0xd00],
pack [0x52e7]] [ pack [0x3],
pack [0x7],
pack [0x4],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x6]] [ pack [0x803e793fee7fc84110fe01f4337effdbffbc07cf200dc0780822000000826fdc03783761e0c3c1f9c1f30f98798798000178acfadf07fda61a1d95a140a88d62510307e9678235e3ffff9f4178f55be],
pack [0x79fc00100118007fd3e01fe0f937ee03fc1bbf80020023000ffa7c03fc1f26fdc07f83761e0c3c1f9c1f30f987987987ffe8753072003ea29fc20720123a91407f10cf817184c50001ce270bfa40c221],
pack [0x75fc10480118027008000620009fbe03fc0fbf82090023004e010000c40013f7c07f81f181c303806380cc066066066000178acfadf07fda41a1defa0c0508be7a0c3c60eb9822f801ce230888002ab7],
pack [0x203efa406e03d0024100000044000000000007df480dc07a004820000008800000000006030c060006003001801801e7dc9ffbe7a003e80200017a0180f8068051c0c00798001a001ce200012006a07]] [ pack [0xaa4],
pack [0x2000]]))); let yx := (inflate 1998 639 (minus hi lo) (decodeSymbols 639 16 [ pack [0x441],
pack [0xb9e2],
pack [0x2edd],
pack [0x4000],
pack [0x76e9],
pack [0x351c],
pack [0x1710],
pack [0xc8e1]] [ pack [0x204b0600e611b0220083820620070c7078c30960c01cc2360440107040c400e18e0f1860000000000000000000000007fffffffffff07ffaf463dfff3e3f99ffff9efff9fffce7fe31fffffbffccffff],
pack [0x61fe2483c73724f8422f1e5c8a16abe3f78affc49078e6e49f0845e3cb9142d57c7ef15816d56da6adad556aaaaaaaa80000000000003e8034000185380f80685f1c0380180001a001ce2208fa006800],
pack [0x1000c10018c84801804061a11000000c00200018200319090030080c342200000180040016d56da6adad556aaaaaaaae7dc9ffbe7a04be850b8437a5380f8069859e0c08798001a001ce203012046a47],
pack [0x122802020940240a08042280186100c418024500404128048141008450030c201883016d00000000000000000000000000000000f80053f9c2005e1c06601dae3038e00031801ce00023ce8370040]])); Veto.mk 1998 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x7,0x6,0x0,0x9],[0x4,0x0,0xb,0x0],[0xe,0x4,0x4,0xb],[0x2,0x0,0x4,0x0],[0x9,0x0,0x9,0x0],[0x9,0x6,0x0,0x0],[0x4,0xb,0x2,0x4]] [16, 46, 56]) (let caps := (lookup2 775 1 177 10 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x21],
pack [0x8],
pack [0x40],
pack [0x16b],
pack [0x0],
pack [0x3c5],
pack [0x358],
pack [0x304],
pack [0xff],
pack [0x4]] [ pack [0x19fffc00cfffe00000000cfffe00000000000000cfffe0067fff0000000067fff00000000000000702a44467ff0e228bff8bffe00000000040000000a4430000000000000000000000000000000000036000000000000000000001800377]] [ pack [0x1a564b8e157c074ac971c2af808ddc4578b4094060400],
pack [0x47c206d1306408f840da260cf004460014881f0fbff],
pack [0x700038001c000e000700038d80017000000063bf8],
pack [0x240008800000090400]]); let marked := pack [0x34000000000000000000001800370]; Trim.mk 775 [caps.take 5,caps.drop 5] (inflate 775 140 (pack [0x19ff9c00cffce00000000cffce00000000000000cffce0067fe70000000067fe700000000000000002a44467fe0e228bff0bfe000000000000000000a4400000000000000000000000000000000000002000000000000000000000000000]) [ pack [0xfffffffffffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffffffffffffffff],
pack [0xff7ffefff837fbfff7ffc1bfffffffffc1c],
pack [0xefffc3d7dfff7ffe1ebefffffffff0f7fff],
pack [0xfffffffffffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffff6ddd02eedbbf],
pack [0x1bb6fffdfff8ddb7ffefffff1bbffffffef],
pack [0xb77f6efeddfdbbfb77f6efc0b77b9bbaeff],
pack [0x6efeddfdbbfb77f6efeddffffffffffffe0],
pack [0xfffffffffffffffffffffffffffffffffff]]) [(inflate 775 10 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]),(inflate 775 10 (marked) [ pack [0x0],
pack [0x3ff],
pack [0x0],
pack [0x0]])] (inflate 775 10 (marked) [ pack [0x0],
pack [0x3ff],
pack [0x0],
pack [0x3ff],
pack [0x3ff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x916ed4b1c68b1c691aaea72b2b4a94aa75c68b4ab539645b5235494c292b448a289122892244c4a95558d16956a7529554a5294a9558d175394a556ad52a94a52952aa9552c8225d55553b556d5b3dda9638d1638d2355eed4b1c68b1c691aaf56aac68b351a5da9638d1638d2355d4ea552a65aeaaa94ebab5d5d4d52ed4b1c68b1c691aaea7da9638d1638d2355d4f5694a956baa55a9d2c8b6a46aa54ca942569448a289122892244c4aaad52b56a5aa5d51a468bd91a4895353c8d244a9a9d791248912b2249122556aa59645234891c4912a6a755a9528555d5d6aca9659148d22471244a9a9d4e94b54bab54a5294b54ad554b22d54b208aaa59095464,0x5b5cda6d0ad5cb6b9b4da55576a58e3458e348d57a88aa54894a94a88a953ad6491d2a491d395a8b51154a75c68b4ac68b4e56a2d495a93a7b52c71a2c71a46aba9c923a78d16958d169e3459296a4e9652599292474a9552a88a92474f1a2d3c68bd2b1a2ea74b51a94a9554a52a5252552aa4e62c9ab516c8a915294a52ab31694aa55555555552958d166a6345a95552aa4c88ab56ae54b1468b14691a2e255c58aa8d1628d2345b8b1551a2c51a468b5c58aa8d1628d2345aaa49552a54a912a4aaa4a54a52a52c68b524b2256ad54a56a5494d2ab1a2f56345d4ea52aa22a942a4a52a52a552d51a468b5aa348d16a578b1551a2c51a468b4a95556a95a,0x33aab14691a2daac4b1c68b1c691aadaac4b1c68b1c691aad5acdab96d66d36b369b69b699d5a6ac51a468b6ab12c71a2c71a46ab6ab12c71a2c71a46ab5556a66a95552d4cd55555aa5a99aaab52a954a95a5b572dae6d36d33ab4b69b4b69ab14691a2daac4b1c68b1c691aadaac4b1c68b1c691aad555ad9eb5554aaaa955ad6cf6b67aaa94ab550a155552aab5558d16a554b1a2d8d16aa852a9552a55555caabd6ad5d5d55556ae5b5cda6da988c651638d2355b53118ca2c71a46ab52d4c46328b1c691aad4a16a62319458e348d56b52a56ae5b5cda6da988c651638d2355a95ab96d7369b52d4c46328b1c691aad0a96a62319458e348d56956a96ae,0x555542aa952aaa154a95a6dacda5b59b5cdacda6da5b4b6d33aab14691a2daac4b1c68b1c691aadaac4b1c68b1c691aad5acdab96d66d36b369b69b699d5a6ac51a468b6ab12c71a2c71a46ab6ab12c71a2c71a46ab5556a66a95552d4cd55555aa5a99aaab52a954a95a5b572dae6d36d33ab4b69b4b69ab14691a2daac4b1c68b1c691aadaac4b1c68b1c691aad555ad9eb5554aaaa955ad6cf6b67aaa94ab550a155552aab5558d16a554b1a2d8d16aa852a9552a5a6dacda5b59b5cdacda6da5b4b6d],
pack [0xb6dac795d4f95d4f53b62579797af7ba5cd6ef5ebd2f7d77b4dbcbc56f395caa3a9f2ba9aa76c4b9d75addebd7a5d2f777bdef5ebdda9db12f7bdd7e75eef7bdebd7baf75efaf7dfff772b1c6b1aad58f2ba9f2ba9ea76cac795d4f95d4f53b677eed6ef3b6cb58f2ba9f2ba9ea76c4ba5d2e3ce38e2f4b9f9cfc7495eac795d4f95d4f53b62558f2ba9f2ba9ea76c4bf2f7af739faf5e95efaef69b7a5c7af567395caa3a9f2ba9aa76c4baefd7bf3a5fbcc753d4ed9b537ad9f12da9bd6cf8971b537ad9eb6a6f5b3d73bbcf2d56a6fb556d5b3e25dcebdeaddcfc77e7af3cb55a9bed55b56cf8974af79d79dbb7bdef7bf5efdd7bebbd7bebdeebdf57fd7f,0xb7d7bebb7bf3b6faf7d76f7fd63caea7caea7a9db2ddebd6ef7af7addeac2e731aad7b1aac2bdfb6dbbd7a5cd6ef5ed6ef4af7edb79ce92e2b1e5753e5753d4ed89635585addebdadde96b779797a4af7d6bdfec6ab5ebdd5a556c6ab0b5bbd2d4ed95b53b6257bb6df5ebdd7bd7af2f2b5eebcf7bdd77f6dfbdfbdef7bdefbbdef7bff777777775ebdadde7e6a768ac75eebcfbd7bddea479554f9554f533401d5caa3a9f2ba9aa76ab954753e575354ed15caa3a9f2ba9aa768ebcadd5ab7addebceebcbd7bdebded6ef5e7beacfbbd7af3a5cbc5ebb53b676a76c4ba5eeb77af56bcbdebdebdded75bd6ef5aeb7addeaf3bb5575bed75b56ef7af7773abdf,0x2ab7b5d6f5bbd6e5795d4f95d4f53b56e5795d4f95d4f53b5febbe76df5df6faefaefb75955beded75bd6ef5b95e5753e5753d4ed5b95e5753e5753d4ed7f76355af775ec6ab77775ebd8d56ee9d5af75ebdeb7cedbebdf6eb2ab7d6fb7d6fb7b5d6f5bbd6e5795d4f95d4f53b56e5795d4f95d4f53b5fdd8d56bddd7bbbaf75ec6ab6355bba756bdd7af7775eeebddda9dabdd7b53b5a9daeebd7af75ebdddddbbbb776edb2bff7779db7d7bebb6cae569f2ba9ea76ad95cad3e5753d4ed5eb6572b4f95d4f53b53af5b2b95a7caea7a9da9d7ab79db7d7bebb6cae569f2ba9ea76af7e76df5efaedeb6572b4f95d4f53b57af5b2b95a7caea7a9dabd7af79d,0x77775eeebd5bbaf75ebdebbebbeb7d77d7bebbebbeb7d6eb2ab7b5d6f5bbd6e5795d4f95d4f53b56e5795d4f95d4f53b5febbe76df5df6faefaefb75955beded75bd6ef5b95e5753e5753d4ed5b95e5753e5753d4ed7f76355af775ec6ab77775ebd8d56ee9d5af75ebdeb7cedbebdf6eb2ab7d6fb7d6fb7b5d6f5bbd6e5795d4f95d4f53b56e5795d4f95d4f53b5fdd8d56bddd7bbbaf75ec6ab6355bba756bdd7af7775eeebddda9dabdd7b53b5a9daeebd7af75ebdebbebbeb7d77d7bebbebbeb7d6eb],
pack [0x1c49aa4aa904aa92a4c149a1a1a3462490ab1268d24c51f201910d078c21325555209552549829212495624d1a4924c446318c68d115220a4c6312484988c6318d1a23446081a216464426aab0acc9354955209552549809aa4aa904aa92a4c04488ab1220481354955209552549829249248318a28b096323191496689aa4aa904aa92a4c149354955209552549829243463442123469268a3e403224906347842132555520955254982924891a24249231aaa4293016ad85664e5b56c2b3272c56ad856652d5b0acca42231cdaad5b06aab2acc9cb118d18f11191448634736ab56c1aaacab3272c974431830206318c62468911a28f918206888c102d56a4,0x92119089a2809242321134554d5255482554952603eacd1b1263463eacc24842ac49a2ac4a4d12227d598490ab1268ab129344889e10924826a92aa412aa4a930525589495624d15625255891a1a49345161298ab1268d1183624ab1292ac4a4a910182a4414982048c68d11831a343430608d08a49222444828d598c6318a2524842a44444444468d156244854884c24608d0828221c892a4a2904a292a4414913255552095525498264aaaa412aa4a9309325555209552549848c0c1183063624d088c0d1a318d18ab1268628ec43918342490d06122a440454882924988fab3478d0c18d18d118baac2b3297558566534366abaac1aaacab3263444424d12,0x4cc26aab0acc9192a4aa904aa92a4c1192a4aa904aa92a4c15099012484c86426422432826610c9aaac2b32464a92aa412aa4a930464a92aa412aa4a9305445589344468ab12444468c1562488d1834468d1092024908c86504cc212432124326aab0acc9192a4aa904aa92a4c1192a4aa904aa92a4c15115624d111a22230468ab125589223460d11a344446888d1115220c1182a441522088d1a30478f111112222440810295444404921190891a552b2095525498234aa56412aa4a930788d2a95904aa92a4c1a3446954ac8255495260d1a30404921190891a552b20955254983c50124846422788d2a95904aa92a4c1a3446954ac8255495260d1a30404,0x44446888d182234468d108909909213211909908909212504cc26aab0acc9192a4aa904aa92a4c1192a4aa904aa92a4c15099012484c86426422432826610c9aaac2b32464a92aa412aa4a930464a92aa412aa4a9305445589344468ab12444468c1562488d1834468d1092024908c86504cc212432124326aab0acc9192a4aa904aa92a4c1192a4aa904aa92a4c15115624d111a22230468ab125589223460d11a344446888d1115220c1182a441522088d1a30478f10890990921321190990890921250],
pack [0x23af7dff7fdff7fdff7befc3c3c38426f1fddc70e378400ac66d1e1e0863effbeffbfeffbfef7de334dfbb8e1c6f378444210870e11ffbdf78421370cd0884210e1c238478a25b1998447df7ddf771efbfeffbfeffbfef6f7dff7fdff7fdff7b4708fddc6c37defbfeffbfeffbfef7de6f378e086187cda1c10e0cdbf0f7dff7fdff7fdff7befefbfeffbfeffbfef7df878438463c3871bf080158cda6f1c3860c63effbeffbfeffbfef7de68e1c3866fc20fdff7fdeddf6efbb9b6efb77ddcdb43df6efbb9bbeddf77346220bb7dbedddf7ddf7736d108e10c110e0c70c382edf6fb777df77ddcdb4db8611e1e3c4210843870e11c20051e289688f145267d6,0x6a0e5075c2876d41ca0eb8557beffbfeffbfeffbdb330e1ddc43843330f378c7f771c3f7737e141d6661e6f1fddc70fddcdf850758319bf8fdf7fdff7fdff7fdefbfeee6ffbb8e1fbb9bfeee3c3c6ff8409df50fddc70e11e3bb8fddcdff7737ffdede3ff7befe2c36870e11e21c38787c788e1bd70fda83aa16a61084210c3eb8c63344444444470e1fbb8f0ffef6f34788e1a17a2028ffdffffdffffdfffbef1effbeffbfeffbfef3dff7dff7fdff7fdedeffbeffbfeffbfef68f1f11e3c43bb8e188f1e1c210e10fddc70c20134051e3866f1e1f9a3ff7b47fef7de6f08ccc3860e1f10e10e110edf77ddcddbeefbb9b86ddf6df777df77ddc43844466e14,0x777bdf7ddf771f7fdff7fdff7fdff79f7fdff7fdff7fdff7950650eda8328141941d40ae3bbd02f7df77ddc7dff7fdff7fdff7fde7dff7fdff7fdff7fde5447eee384470fddc444470f1fbb888e1e38470e106a1db5072815c777a0d40a0d40bdf7ddf771f7fdff7fdff7fdff79f7fdff7fdff7fdff79511fbb8e111c2223c470fddc7eee223878e11c384447088e111ffbcf11e3ff79ffbc88e1c3c460c11111c223878f1455544443b6a0e5075f7fbfdfbfeffbfef3eff7fbf7fdff7fde60fbfdfefdff7fdff79c387dfeff7effbfeffbce1c3c43b6a0e5075f7fbfdfbfeffbfef3050eda83941d60fbfdfefdff7fdff79c387dfeff7effbfeffbce1c3c43b,0x44447088e1e2238470e107506506a0ca0e506507506a0d5c777bdf7ddf771f7fdff7fdff7fdff79f7fdff7fdff7fdff7950650eda8328141941d40ae3bbd02f7df77ddc7dff7fdff7fdff7fde7dff7fdff7fdff7fde5447eee384470fddc444470f1fbb888e1e38470e106a1db5072815c777a0d40a0d40bdf7ddf771f7fdff7fdff7fdff79f7fdff7fdff7fdff79511fbb8e111c2223c470fddc7eee223878e11c384447088e111ffbcf11e3ff79ffbc88e1c3c460c107506506a0ca0e506507506a0d5c]]; let ends := pivots (width 7715) 15 baseCode; let startsPilot := (width 7715) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7715 startsPilot (fun x => ([ pack [0x7fffffc7ff1ffffffff8ffffffffffffffc7ff1ffffffff8fffffffffffffffff2dfbf6ffff7fffff57e3ffffffbfffffdfe846fbffe42a77f87f8ffe37f9fbfcfffc7c2aa0ffe6dfe078e9ee0fffff],
pack [0x7fffff87fd1fffffff78ffffffffffffff87fd1fffffff78fffffffffffffffff2dfbf6ffff7ffffff7ffffffffffffffffff47fdff5ffffbf97f3df5d7f7ffabfe1c7dbff9b5d655e23b3e6ffdb87f],
pack [0x3c7a3c22f0e60ef79f8cc7b8c27b718a3c22f0e60ef79f8cc7b8c27b71807e4901c920e53900ff7f77f2fbfbdfb81fffdfe807e181077b02111fb1f297f41e381dec7d9bb11f30dfc272cf8be0f3ff],
pack [0x1c585c4577199b3183a8718c7bbcb7285c4577199b3183a8718c7bbcb72838e920c50462a423e0000000d1cfce3cbe687e3ff01fe7efdbfdff8620e0f631ee6efe7e005e758e0ff18a003b56df71ff9],
pack [0x40020108100080080180002300004002010810008008018000230000000000000000077ddd6b6ffc7a12ce76d9c6e38430e93e7fbff1958b24be49dd7d5adf41dff195e3fcae27aefc3fff787],
pack [0x7fbfff87fd1ef7ecff78f7fe67ffdcffff87fd1ef7ecff78f7fe67ffdcfff61ff24bbf6ffff7f6bfff3fb6117fdfffffcfcff461ffffa44a4e925bffcb0eba957fe1c7850e9ffc987624952a61ffc07],
pack [0x602075c7d2119d528cd08ed3944948c775c7d2119d528cd08ed3944948c7c91242922925084240000a01c0000004140002017000664b9855cb0220d154332002a020801c458a1db108001102c000800],
pack [0x7fffab82ad0e668f772873247bd248f7ab82ad0e668f772873247bd248f7f61ff2dfbf49fff4bffabd525fe4f3e16b16b110745f1081ad4a9495d30a1d447fd83f8000055404a298a225bf5400a4400],
pack [0x7b34de05d816678c4e50b3746276c8c4de05d816678c4e50b3746276c8c4fffff0039e01def000000000000000000001004000000124000000000820a20090154001c7428a114044540200a807da004],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 7715) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x30000000000d8bc84922ac1af62fa35e5dec7077dbfc5f3f6bf78b590e067f03fff5e05baee2cb6efe0700000143200001e7e017c00000000011c3fffaf001e002000000001b79fbbb77bb7f8e0fbbfcbb05fbeb7e000004000000006dfeef8e0fbbfff5b6dae6fe07fa6df7fcdb6f77bfbdfaf81f800000000007485000000001818850000000073eb075b807002000000016fb76ff1ff78b6bf3bfff8007c008000000006d00e00400000005beeee7befd5dff2ed3bb7f8ef9fe000040000000b7d7d5dffec010c000000000000128000000137e0000000b0000000dc88004000003f6b577ef7de7a8000200000005bff97de413b69bdcfbdbef7ffbdffd7,0x42001fffffeffffffff8000000004081b8000000000005c00000001e5804343a14140160180021000e8686c802141900640300042001e0e0e020fffffc0000000000000000000000000000000000000000000000000000000000000000fffe0000000000000007fff800000000000000000000000000000000003fff83fffc1f547400800000000de0775c1bbdf00017fcca039805fb7fc016dfe383efe0ffb7f7f6df803c004000000006d70037c707dfc1ff1c1fbbff90fe71a40fb84b004e006ffc1f90e06abf81ff96ef77def7ba47bf77907dbbf7a011244097bc3773ce83f41a0003fbf7df8c00000000000137044c43000000000c00c000000000002,0x3c180182007fffffffffffbff8000000004081b8000000000005c00000001ffffffffff7fffe0000000010206e0000000000017000000007ac021c1407a08160180021000ffffff7fffffffc000000002040dc000000000002e00000000f2c021a1d0a0a00b00c00108007434364010a0c80320180021000ffffffffffff7ff00000000081037000000000000b800000003fffffffffeffffc000000002040dc000000000002e00000000f580438280f4102c0300]; let hi := pack [0xf0639e000001270033605538409c00401a013860020030000940060865099000000020c245018048000d801c000ac018002001ee0007df01c00001c00010cf00518380000002480004400448071f0000344fa001481f1e63be000000192000070d000000a490500000804100003040000400000074077df60001eb0b401c000850254540300085028010a0a46a0200600000041048100e008609004400073e01460e000830092ac0200c000000a4111000102a000d12c4480600601c423b800000148000a200105e100003fe1f7000ed70fb000ec81c0ee0014c0ec0032354c3a204004094a8010020016381d0603000a40068001ec486400000400000000028,0x3811c6000000000000007e3ea0001b87c4500201b0538f228080582818188404028608e060471c08e300809118c28623188c08e3811c615151e5f000003fefed8000000003fdfb60000000010ff7ed800000000843fdfb60000000042100001fefdb0000000008000043fdfb600000000210ff7ed8000000010840000400002008808260f049000020c00a3e0000635e80134bc040a000018e1201c34000000000009206600630e0000001820c0483868000000e1a000006f01845a700000c00180900000670d804002000000000000000800806a8240005de241aa00430800306003000dc400002052431c00000006c8bb139c4f880a3990f81c71f0000003c,0x2246245188000000000000007fbd00001be7a40404c0a803eea000305400000000000000001fee280006f9c11401b02014fb08a02c100a040c4206088020e060471c08e3000000000000003f1f50000dc3e2280100d829c79140402c140c0c42020143047030238e04718040488c6143118c460471c08e3000000000000000ff7a000037cf480809815007dd400060a800000000000000003fdc50000df3822803604029f611405820140818840c110041c0c08e]; let ij := (mergePlanes (inflate 5538 1973 (minus lo hi) (lookup2 1973 7 235 8 [ pack [0xc],
pack [0x63],
pack [0x0],
pack [0x7f],
pack [0x5b],
pack [0x5a],
pack [0x1a],
pack [0x25]] [ pack [0x25],
pack [0xf5],
pack [0x25],
pack [0xda],
pack [0xc],
pack [0xef],
pack [0xa2],
pack [0x0]] [ pack [0x7fff17c1ffeffdffff8bfff87fdfdfffffcf391cbe00ffbbffffffffff3c53f2497bf903fff8be0fff7feffffc5fffc3fefefffffe79c8e5f007fddffffffffff9e29f924bdfc800400000000000000000000078789e6981c0412a950d4048924815215401a881224921214a49e74e270009241024912d114d111a79ca260aace20100e1f94306fe3b8fe01ffb891f921260fff8054005022491431fe7fe9b0644e002055746a200213a8091493fe0058750541229229c54912483879314119d35587f1f9ef77bcc154000782a09f2a41d46078847044927fb800241d82843ca30703f0aaeb70f8788c0a4d0762c40f0a1eea1fa15],
pack [0xffff17c3ff8000003f8bfff87e0000f800c001003e20fc0001ffffe00300500049000007fff8be1ffc000001fc5fffc3f00007c006000801f107e0000fffff00180280024800002480000000000000000000000736d80de6fff25f2a315d813b6dea1c55ee2b5604edb6026f6c1833911aadb60036d990ce6ccce36df0c951131000de1f866db901f80c9ee00076e0636437c801b15bf14036d9ecc3b740dbffbbf1c3fde0b8adbe0032bb026db41bf5f65711604db3d90349b6cb2f9bc3ced9b081bfe1e16874314515e77b8ad3f3f6e158af8067696db2042bc07dd28a97cf7c7ffffaf917dfaf8c94f61b8e8f37db3610360560],
pack [0xffff17c3ffa4c9a67f8bfff87e4445fe99c001003e20fc888bfffffa6700500049000007fff8be1ffd264d33fc5fffc3f2222ff4ce000801f107e4445fffffd3380280024800000040000000000000000000007f0e262207003361bf3aa3c7a4933f22aa1f57af1e924f1f1093fc7db63972490cc9267dd891dd9c8230c951131001c622019243a8380c801fd889008084481c378aa60aa1c92611d8c83a2439cc71c00030bd5e6119c5478f1245260c0ea8aef1e24c2557d64928d86414d822408180ee7d0b04b6aaea108455320c09e2bb58469899124a1fd423c23d559430c000190207b0305853eb096400833124c8bac8af75]] [ pack [0x3e003ff4007c1ffd03f07c1f4e0f800ffd001f07ff40fc1f07d3800000],
pack [0x3e083ff4100010007e0f83e0b00f820ffd040004001f83e0f82c000000],
pack [0x8000010001000020000000e00020000040004000080000003ffffff]])) (inflate 5538 1339 (minus hi lo) (lookup2 1339 15 143 13 [ pack [0xf69],
pack [0xb0f],
pack [0x7c2a],
pack [0x0],
pack [0x4680],
pack [0x727f],
pack [0x1200],
pack [0xdff]] [ pack [0xba],
pack [0x1798],
pack [0x15ab],
pack [0x800],
pack [0x1ff8],
pack [0x961],
pack [0x18e0],
pack [0x61f]] [ pack [0x2490000842011100e7ce7e9d9f9c00449107e67e7a6f3e69588d2a5fbf7e94000042100888073e73f4ecfce00224883f33f3d379f34ac46952fdfbf4a0dffc60c1818678f3cfcffcfe061981e7fe7e7ffdf1e3b8946722094762c924f699d2ff34a07a7c2b3c6fb85dcdb026000180df8efe49ffff19e62c8000041f63f0cff338f56349f9fe47c1ce200c011de7ffb9fb1fb8ff3d7d9f9cfdb078183c30308c681824c0e05fffd],
pack [0x4920f80780e0e0c7183181626063dd3b3640000000000008100274a8e4817ac7c03c07070638c18c0b13031ee9d0a000000000000040800181472402c5defc1f000660030c300000007e199e799a0619b1f1e2589443e20947e3f924f690ff93f4a17a6c3ffc8f81800240080202021cf1cfc1ffff19e62c8000041fe3f0cfc338f56349f1fc07c04e302c831de7fff9ff1fbcff3e7d9994f80fe3eff1dc00000162e0e733bf9c9],
pack [0x2aa800084201110000084001100073c766c00048000a0001e98ecde1508366c00042100888000042000880039e3b360002400050000f4c766f0a841b36d8c260c1e00000c3308cf0080006001800600000100000946722004122c8003619d2ed3000483c2b3c0fe61a3837c0f8783c1f80ce413bc306862cbe3fc41723804c3bdfd57f40719c07c1ce200c011de7cce96003b8e321f3f9f4380fe3eff1ddc73181e3e33f3fbff41],
pack [0x2aa800000000000000000000000073824480000000000001e9048961508244800000000000000000000000039c12240000000000000f48244b0a841224d8c20000600000003000c0000006001800600000100001fe43e7c8e1e3f9047690ff91f4204a2c3ff3fb802000083f0787c3ec807e41bfd310c00000000709e04ccd4218ffe3c8308c07c04e302c831de7cca88400040b36519f9c47f01c100e2238ce7e1c0000e05c849]] [ pack [0x7f187d9edd782cf167f8400411205017003d],
pack [0x7f2622213080007b9cf04007eec3a8f60039],
pack [0xe7022122840300437830501120110d4c5e],
pack [0xc04200000000029401c00000001]]))); let yx := (inflate 5538 1339 (minus hi lo) (lookup2 1339 15 96 10 [ pack [0x84],
pack [0x7369],
pack [0x1d97],
pack [0x200],
pack [0x6b14],
pack [0x443f],
pack [0x4c0c],
pack [0x33a1]] [ pack [0x2e8],
pack [0x55],
pack [0x7b],
pack [0x380],
pack [0x1b3],
pack [0x1db],
pack [0x192],
pack [0x26c]] [ pack [0x2eaf00f80d1f0638e0ce0e9d879e7bc3f6ff07f07a7c3e71ed0fcff158c767f807c068f831c7067074ec3cf3de1fb7f83f83d3e1f38f687e7f8ac63b3fffffe3067ff9fcfc3fffc3f3e78667f867ff8608efedb604013800001c08000200020020064827c02c040000000700e060301000824169037f67efbe3ff81e1ff001c9e7301c00595bc7c00e0e0c601ddd37b9fbffbbfc3cae6060b803e388f191c73180a1a7db0f137be],
pack [0x5540ffc7bffceff818c18ffc67ff8c3888001e01ffe0fff60671101eaf781007fe3dffe77fc0c60c7fe33ffc61c44000f00fff07ffb0338880f57bc081fffe1f3fe679f80c3f00c3f279e7861878618793efffb6000018005e1c00000c00000000167823c0300b5e47f587c0f8783c080e02691000ef39d379f9f8601c0000001fc07f402081b800300e10601e18c35e1bfc43102090f0f4800f83e7c1cdc73181e3c0ff1fb06c2],
pack [0x1000c04d1c163f07f0769e1b9c00040100e60e3a631e681080200000008800060268e0b1f83f83b4f0dce0002008073071d318f34084010000000440defe03c660679b0ff300ff3c001e181f80607867e1f3b0040120005e0008000e6f02003bd9fdf7c03c0f5e47f580c018180c1b7f826979039f7e3cc7c7c07e03f001c9f8f063407fde7fea3fc1df1cffc5f7fffb1ff8fc3c3e9094b80c606f305c000001427fe410bf77e],
pack [0x7fe8e706320089000000080004027b82cc80000040002011ed059979fcc25487383190044800000040002013dc16640000020001008f682ccbcfe612a5fffe1f3fe679f80c3f00c3f279e7861878618790e1e1f801bc0037000006fbf16f006e1bc9cdf3c0200067de3ff0c018180c037f03ff402c0f20000607c08000337ebce00000379e6e403f81c1c31cfc0033181b1c0015e90e0003c00000000000000000001fc0001c63e]] [ pack [0xffff9fe67fe0000400700000],
pack [0xf308601987fffc007c700000],
pack [0xcf06019800000f800700007],
pack [0x10400000000]])); Veto.mk 5538 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 2226 3 241 9 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x55],
pack [0x39],
pack [0x10c],
pack [0x17f],
pack [0x0],
pack [0x10c],
pack [0x130],
pack [0xc],
pack [0x1fc],
pack [0x0]] [ pack [0x41c6dc7771db76fe4083f1901003f281001c6eedc71db76eee36e38edbb7f2003f9804081f9010407f2005f8c80021f940020e36e3bb8edbb7f2041f8c80801f940800e3776e38edbb7771b71c76ddaaf8c8280a21f8c4c13063bf28120908eefca1202447777f10601808eefe8140a023bbfa1402811dddddfff00311170116706000bffc0114c00f000021de8f0026138069e14ad43c1c7ff80048a27f10217ffc4080227f9140225ba1607971150e1fe081fe101bfe8408ba7ffc0114c00c87f89800206062a031f0083fc209c807fc84800347ffc0842003d7ff0004601fff810840045ff82021019fc0107c013e011fc013f8047f0000ce7fc800021885,0x36db6fe4007f3008103f202080fe400bf1900043f2800],
pack [0x601001000e00008040c00bb0318006c18a01000010e000000040047000040300203e8c18003a186040220405d98060036503008008007000040206005d818c00360c500800008700000002002380001506c92c4b2005decdb36040ad9229880102b5332440080154e238881103a550e420400e9c8aa1020022001e9373341c828441248003d317fba0a49495d0c0a49693c06b6b3aa00300800eb54eb341ba796006d8b622007d6aa37ff202500890044018b40152c001d58aa00007d317fba01006ff662d121200341c0f003799fac000a49a50000028c4bcc80801f4c5f74000518979908004bcb124403c1e0369016d00369005b4406492c0002f264a1d15,0x20080600407d1830007430c08044080bb300c006ca0]] [ pack [0x922489224892248e980598fa9ca7b1ee234bfb1863006886fd20c1b3002c],
pack [0xc1edfdf000000fe00000800000000f],
pack [0x1004010040100400000000000000000000046000000000000000000000000],
pack [0x4000000000]]); let marked := pack [0x4000800000000000000001d0000006030068210a80000000000000000000000000000000000000001ba000400000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001805,0x0]; Trim.mk 2226 [caps.take 5,caps.drop 5] (inflate 2226 1387 (pack [0xbe3923888e248981ff7c0eefeffc0f7effe3911238e2489111c91c71244c0fffc06ffbf7e07fefbfc0fffa0777ffde07bffdf1c91c4471244c0ffbe0777f7fe07bf7ff1c8891c71244888e48e3892255077ff7fdde07fb3ecf9c40f7fff6ff1103dedffff88881ffbfeff71101ffff5ffc4407ebffffe22222001ffdfee8feeb8f9fff4003ffeffff0ffffde2170ffd9fcff975eb52bc3e3800fffbfdd81ffde8007ff7fdd807fbfdda45e9f868efaf1e01f7e01efe401fbf7458007ffeffff37807ffffdf9f9f5fce1ff7c03df67ff8037b7ffcb8003f7bfffc2801fffbffe0007ef7fffba007ffdefe603fef83fec1fee03fec07fb80ffff31803ffffde77a,0x924981fff80dff7efc0ffdf7f81fff40eefffbc0f7ff]) [ pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fffeffffffffffffffffffffff7ffffffffffffffffffffffffdfffff65e7ffe6bffffffffffffffffffffffffffeff9ffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x4efffffffff7ffffeffffffffbffffffffffffd9fffc93fff21fc0bff02efffffffff7ffffeffffffffbffffffffffffd9fffc93fff21fc0bff02f3ffffef6fffffefffffbaffffd9227ffffefcfffffcfbffff03c3fffeadbbf803801fffc000000020f00000880782001fffe6b7db7fdffffd9affd15e40077ff07e05bfdefffe00008e007fc0102e1ffc1ffc003ff0001ffe0001fffc003ffc000de00fe07fe0e1dc3b8770e1861b070e1c44],
pack [0x2fffffffffffffffdfdbbf93fe7f2fe3e3177ffffff7fffffffffffe3e1fffffffffffffffdfdbbf93fe7f2fe3e3177ffffff7fffffffffffe3e1ebffdffffffffffff64bfc9ffbbffbfffdffffffc0fff0ffcfffeffffffffe3ffffffffbffffffffffbffff777fe7dffeffffffffffffffffffffffeffffebe3ffffffffffffdfffffffffffffef71ffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffb],
pack [0xfefbbadbee73f5b9fdbbf93fa7f2fc3ff07ffd9fff493ffb21ff83ffe0fefbbadbee73f5b9fdbbf93fa7f2fc3ff07ffd9fff493ffb21ff83ffe0e1e79dcecfffffeff64bf89fff992273fc7e3e7fc0fef0ffef03c3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7deffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x71dffe5f7dfcdef7fdfff2eff7cbdfbe94f8efff97ef7e5f7df42fc18df1dffe5f7dfcdef7fdfff2eff7cbdfbe94f8efff97ef7e5f7df42fc18df1fb7f7fbfc0e1c335fefeff6beffbfdc0f87c3883f0f0f1070fc3c0ffffffdfffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fefbbadbeef3f5bbfffffffffffffdc7f0fffffffffffffbfe3f87fffffefbbadbeef3f5bbfffffffffffffdc7f0fffffffffffffbfe3f87ffffe5e79dcedfffffffff7ffffffffdfff3fc7e3f7ffdfffffffff7fff073c6cd5fddff6071b8eeeff7bfbdf7f7fff96dffe318d8d9efdc71b8da63636ea3bfedb46e8dd861b5038dc77751c771bbdf7febfff5efbfffefffe08d8eee071b17411b1dd818e8ddfbff1da3b4768ed871d6c0e1dbfb],
pack [0x7f9b7777ffd8c2b779b75bffdf88d6bfffffcdb6dfbffc4d4dffffffffff9b7777ffd8c2b779b75bffdf88d6bfffffcdb6dfbffc4d4dffffffffffe1a6b35b261a35829b657604566dd877bfdffc3f7fbffa7bfdffecffffff6c57e7fffffffffffffdbcfffff7ffffffff0c6a6b45b35dfeffe1a9ad9fffffedfffebbffffbffffffffffffffffffdffcdb6f7fffd156f7fffbfffffffffffff7fff7ffffbfe6dbfffb6fffedbffffdfffff7ff],
pack [0x7f56ec5b45befffef56ee26cb5effdffffffab6f116b6f7bffffffffffff56ec5b45befffef56ee26cb5effdffffffab6f116b6f7bffffffffffffdf5d6eb7d5f7effd76daeffbaddbbfd5fdfeff7d5f1fbef9f57eff4a4adbffffffffaab55bbffffefffffffffcfdffbfffffffeb6eeab55b7fffffffffffffedbfffedb6f555aaddffaadab6fffffe2b6f4a8adfffffffffffffcaab6bdffffffffffffff55b7b77ffeddffffffffffffff1f],
pack [0x7feddfb6fb7f7dedfedddddf6ff77b7ffffff6deeedeffb6f7ffffffffffeddfb6fb7f7dedfedddddf6ff77b7ffffff6deeedeffb6f7ffffffffffebeff7ff6f7effd7bfefffaefeffff7f1f8fdfaff7f7ff5f7fdfff39e5b7ffdffdbf596cb77bdbdff77bdbefffffff7f56b6b6d8d9996cb6fadadbffdfb7ffdb7b6f9b6df2cb65bbff65b96defbfff96dea557beabbdfeb36b77e596d7bd66d6eff6b736fcb6f6eedddbbb77fbeef5b76efff],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2226 30 (marked) [ pack [0x10508024],
pack [0x15aae96c],
pack [0x24],
pack [0xfff7fc8]]),(inflate 2226 30 (marked) [ pack [0x0],
pack [0x3fffffff],
pack [0x1fffffcc],
pack [0x0]])] (inflate 2226 30 (marked) [ pack [0x0],
pack [0x20000013],
pack [0x0],
pack [0x13],
pack [0x20000013],
pack [0xffe1fcc],
pack [0x0],
pack [0x20016008],
pack [0x15fae960],
pack [0x1fafffec],
pack [0x1a5596a4]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 845 73 (pack [0x820000010000008420808100000084108081042101020000010000008420808100000084108081042101024000000000000004004000000004900008140002100090500800000000000411008800000000800080114000000040000400000040008000000000040027]) [pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1fffffff],
pack [0x1ffffffffffe0000000],
pack [0x1ffffffffffffffffff],
pack [0x1fffffff],
pack [0x1ffffffffffe0000000],
pack [0x1fffffff],
pack [0x1ffffe00003fff80000],
pack [0x180001ffffbfffffe00],
pack [0x7f001fc00400070000],
pack [0xfc003f04000701f8],
pack [0x1fe0ffff],
pack [0x1fffffffffc0000ffff],
pack [0x3e000fc00180007],
pack [0x1f3ce400008180],
pack [0x7cf380000400000166],
pack [0x19b6f66dbdbd0004000],
pack [0x1d75ef5d7bbae043810],
pack [0x1dbf345d],
pack [0x1628858a2136bdfeebb],
pack [0x1afbdebef7ae1520100],
pack [0x9d77a75dedf6e9deef],
pack [0x1fffffff],
pack [0x1ffffffffffe0000000],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffe0000000],
pack [0x1ffffffffffffffffff],
pack [0x1fffffff],
pack [0x1fffffff],
pack [0x1ffffffffffe0000000],
pack [0x1fffffffff81fffffff],
pack [0x400000000],
pack [0x60801820041fdffdff],
pack [0x19f7fe7dffbe0000000],
pack [0x1ffffffffffe0000000],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff],
pack [0x1ffffffffffffffffff]]; compactArchive 11 845 [rows[0]?.getD 0,
rows[1]?.getD 0,
rows[2]?.getD 0,
rows[3]?.getD 0,
rows[4]?.getD 0,
0,
rows[5]?.getD 0,
rows[6]?.getD 0,
rows[7]?.getD 0,
rows[8]?.getD 0,
rows[9]?.getD 0,
rows[10]?.getD 0,
0,
0,
rows[11]?.getD 0,
rows[12]?.getD 0,
rows[13]?.getD 0,
0,
rows[14]?.getD 0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
rows[18]?.getD 0,
rows[19]?.getD 0,
rows[20]?.getD 0,
rows[21]?.getD 0,
rows[22]?.getD 0,
rows[23]?.getD 0,
rows[24]?.getD 0,
rows[25]?.getD 0,
rows[26]?.getD 0,
rows[27]?.getD 0,
rows[28]?.getD 0,
rows[29]?.getD 0,
rows[30]?.getD 0,
rows[31]?.getD 0,
pack [0x7870000000000078700000f0e000000000000000000000000000000000000000000000000007fff000000003000007ffff80007fff000c00000000000003ffffff80007ffff80000020018],
pack [0x7870000000000078700000f0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff000000000007f8007fff8010000],
pack [0x1860ffffff7fffff80000000fffffff38c060ce3980c18ffffff7fffff80000000fffffff38c060ce3980c193ffffffffff00003fffffff00003f000040800000f0000000000000000000000c00000007fff800080020000000000000000000060000000000004008000],
pack [0x618fffffffffffff31c060c7fffff800000001c670306fffffffffffff31c060c7fffff800000001c670306bffffff8000fffe3fff8000fffe3fffffa00000100f00b8c000000000000000020400000000000007fc1000000000000000000001ffe0000000000007fe4],
pack [0x3fffe0000703bf8000ffffffffcfe3ff800000000000000303fffffffbfffec00000000018000000000000000],
pack [0xfe00007f0000000000007f00000000000000000000fe00007f0000000000007f000000000000000000003ff00007ff8fff1c003ffffffffc0fffffffffffffffff77ffffffffffffffffd83fffff7fff7ffffffbffffffff40001fffffffffff807ffffffbffffff],
pack [0x187ffffff7fffff8ce381837fffff8c73818300000001ffffff7fffff8ce381837fffff8c73818300000000400fffc7fc7ff8ffffc7ff8fff1ff00001000000800e06c000000ff80000008006000000000000000000fe00000000000000000000007f80000000000000],
pack [0x1fff01ff0080ff807fffffff80ff807fffffffffffffff01ff0080ff807fffffff80ff807ffffffffffffffffffffffffffffffffe07fc7ff8fc0ffff3e3fff1f0080dc3e0000007ffc0000cd7b7fe00fffefffe7fe4c1ffe000c0000bffc0000001007e07f807fc0018],
pack [0x1fff0000ff80007fffffffff80007fffffffffffffffff0000ff80007fffffffff80007fffffffffffffffffc000003803f007fc01f803f007fff0000cfc000e7ff7f3fc1ffff000003fff7329c801ff80018001801f40001ffffffff4003ffffffe8001f807ffffffe7],
pack [0xc470130200000000000402000007000000000000000000000001c000000070703007000],
pack [0x71c00000c00e00],
pack [0x10408106824083414a80404071e3f18300040ac00008148106824083414a80404071e3f18300040ac000081521887024224870021124224870020801000380200900000004008220e08c100b000405022010e00488402381f80e30018300b001a386708a28e8ec3c01e0],
pack [0x4144085413973b98018040a081309480a40401800020a4085413973b98018040a081309480a40401800020a91440e123804448108923804448047808194780900c00b000000000000000000000380c01c081f000000104106080f0000e00f0000000000000000000000],
pack [0x3f04000000000000000000000000000078000000000000000000000007c0000000000000000],
pack [0x10100000080000020402300800000200123000204800100000080000020402300800000200123000204800008227f81110222109c01380270000f7c53c3678dfdeff033970e2b16dc6b8bf00780000000007cf20004397895c42cf143de6cf100006e00000000000018],
pack [0xaaa3a773b040a8480030085040a8480600085015245803a773b040a8480030085040a84806000850152458045e14980882110485c00910122112073ec3c04624315c4cc4880f00801c03e40f978743a83bd008d044ec0044022c08f8c11808fc046800208080c0f8037],
pack [0x176e877b76c3795369020e7cc6796d49020b4a9204176e877b76c3795369020e7cc6796d49020b4a92041c3e0ff807800f00024004820904804482000170000080dc3006df1f81a037c0144176bf77b46d260e711feb62bbfd26cb20c126cbb325dedbed6daa86dab],
pack [0x1fffaf5facebd7ea7fffffffdbb7da7fffffffffffffffaf5facebd7ea7fffffffdbb7da7ffffffffffffffe3effa57fffffffffe3fffffffffff2a7ef7ecaf6aebfae2efe5b1ffdb7d6c5affe7edfadf6ffa9dfdaea8e2be150095a0dbbf9da76e9bbdf75bdb557db47],
pack [0x1fffdfbbdfdfbddfffedffffbf7dbffdbfffff6fffffffdfbbdfdfbddfffedffffbf7dbffdbfffff6ffffffffe1f92ffc7ff8fffffffc7ff8ffff99ffefdb9fff772fffdf9b7f4fb6ffdfffffbf9bc5e8dfd073d39ffc7dffefff7b7fc678737cd9f87b6db7b7fffb6ff],
rows[32]?.getD 0,
rows[33]?.getD 0,
0,
0,
0,
0,
rows[34]?.getD 0,
0,
0,
0,
rows[35]?.getD 0,
0,
0,
0,
0,
rows[36]?.getD 0,
0,
0,
0,
0,
0,
rows[37]?.getD 0,
0,
0,
0,
0,
rows[38]?.getD 0,
0,
0,
0,
rows[39]?.getD 0,
0,
0,
0,
0,
rows[40]?.getD 0,
rows[41]?.getD 0,
0,
0,
0,
rows[42]?.getD 0,
rows[43]?.getD 0,
0,
0,
0,
pack [0x1fff0000008000007fffffff8000007fffffffffffffff0000008000007fffffff8000007fffffffffffffffc0000000000000000000000000000fffffebfffffffe7c3ffffffffffffffffeffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffc],
pack [0xffffff7fffff800000007fffff8000000000000000ffffff7fffff800000007fffff80000000000000003ffffffffffffffffffffffffffff00000000000000003c00000000000000000000000000000000000004000000000000000000000000000000000000000],
0,
0,
0,
pack [0x1ffefdf8fc7efc7e7ffff7ef7efc7e7ffff7efffffefdefdf8fc7efc7e7ffff7ef7efc7e7ffff7efffffefdffe0f8037c36f86dbe1b7c36f86db6ffe0febffcfeeff63efdfff0f87fe3fc3eabf6ff9fcffc1fff9ff8e7dfe1ff0fffe0fff3ffe7ff8ff7df7f7f3f3ffdc],
pack [0x102070381038180000000810381800000000000000102070381038180000000810381800000000000000001e07f80380070001c00380070000001e014002001008c000000f07801c03c0140100402003c000400408201e00e0001800080018006008208080c0c0023],
0,
0,
0,
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebffffeffee91fffffffffffffffeeffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffe7],
pack [0x102070381038180000000810381800000000000000102070381038180000000810381800000000000000001e07f80380070001c00380070000001e0140020110116e00000f07801c03c1140100402003c000400400201e00e0001800080018006008208080c0c0038],
pack [0x1ffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffffe1f807fc7ff8fffe3ffc7ff8ffffffe1fffffdffeffffffffff0f87fe3fc3ffbfeffbfdffc3fffbffbffdfe1ff1fffe7fff7ffe7ff9ff7df7f7f3f3ffdf],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffffe1f807fc7ff8fffe3ffc7ff8ffffffe1febffdf0ef8091fffff0f87fe3fc00ebfeffbfdffc3fffbffbf3dfe1ff1fffe7fff7ffe7ff9ff7df7f7f3f3ffc4],
pack [0x1ffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffffe1f807fc7ff8fffe3ffc7ff8ffffffe1fffffdffeffffffffff0f87fe3fc3ffbfeffbfdffc3fffbffbffdfe1ff1fffe7fff7ffe7ff9ff7df7f7f3f3ffdf],
pack [0x10000008000000000000080000000000000000000010000008000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000],
pack [0x1ffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffffe1f807fc7ff8fffe3ffc7ff8ffffffe1fffffdffeffffffffff0f87fe3fc3ffbfeffbfdffc3fffbffbfbdfe1ff1fffe7fff7ffe7ff9ff7df7f7f3f3ffdf],
pack [0x1ffffdf8fcfefc7e7ffffffffefc7e7ffffffffffffffffdf8fcfefc7e7ffffffffefc7e7ffffffffffffffffe1f807fc7ff8fffe3ffc7ff8ffffffe1fffffdffeffffffffff0f87fe3fc3ffbfeffbfdffc3fffbffbffdfe1ff1fffe7fff7ffe7ff9ff7df7f7f3f3ffdf],
pack [0x1ffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffefdf8fc7efc7e7fffffff7efc7e7ffffffffffffffffe1f807fc7ff8fffe3ffc7ff8ffffffe1febffdf0ef8091fffff0f87fe3fc00ebfeffbfdffc3fffbffbf3dfe1ff1fffe7fff7ffe7ff9ff7df7f7f3f3ffc4],
pack [0xffffff7fffff800000007fffff8000000000000000ffffff7fffff800000007fffff80000000000000003fffffc7fc0ff803fe07fc0ff8000ffff003fff00000000007fffffffffffc000007ffff7ffe7ffe7fc03fffffff3fffe3ffffff9ffe7ffffffffbfc7fe0],
0,
0,
0,
pack [0x1ffffdf8fcfefc7e7ffff7effefc7e7ffff7efffffefdffdf8fcfefc7e7ffff7effefc7e7ffff7efffffefdffe0f8037c36f86dbe1b7c36f86db6ffe0fffffcfeefeefefdfff0f87fe3fc3ebbf6ff9fcffc1fff9ff8efdfe1ff0fffe0fff3ffe7ff8ff7df7f7f3f3ffdf],
pack [0x1ffffffffffffffffffff7effffffffffff7efffffefdffffffffffffffffff7effffffffffff7efffffefdfffefffb7fb6ff6dbfdb7fb6ff6db6fffefffffefeffeefefdfffffffffffffebff7ffdfefffdfffdffcefffffffeffff8fffbffffffeffffffffffffffff],
pack [0x1ffffffffffffffffffff7effffffffffff7efffffefdffffffffffffffffff7effffffffffff7efffffefdfffefffb7fb6ff6dbfdb7fb6ff6db6fffefffffefeffeefefdfffffffffffffebff7ffdfefffdfffdffcefffffffeffff8fffbffffffeffffffffffffffff],
pack [0x1ffffffffffffffffffff7effffffffffff7efffffefdffffffffffffffffff7effffffffffff7efffffefdfffefffb7fb6ff6dbfdb7fb6ff6db6fffefffffefeffeefefdfffffffffffffebff7ffdfefffdfffdffcefffffffeffff8fffbffffffeffffffffffffffff],
pack [0x1ffffffffffffffffffff7effffffffffff7efffffefdffffffffffffffffff7effffffffffff7efffffefdfffefffb7fb6ff6dbfdb7fb6ff6db6fffefffffefeffeefefdfffffffffffffebff7ffdfefffdfffdffcefffffffeffff8fffbffffffeffffffffffffffff],
pack [0x81000000000000810000010200000000000000000081000000000000810000010200010004804900924024804900924900010000010100110102000000000000014008002010002000200310000000100007000400000010000000000000000],
rows[44]?.getD 0,
rows[45]?.getD 0,
0,
rows[46]?.getD 0,
rows[47]?.getD 0,
rows[48]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 58 60) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x99ec9d8bb183bab2c7dd5963ed2d696de4ba4f75163cf64f5fa6b4733c6f9fdb4df739f51a22df739fa68db29b45b02b644485b22242cc04a64444042208a6924044845616c2b640885c6902086ca2712117715121d64b65b2ce9371ca72aac69362d8b5c8a3751a22fb1762ec51cd13bc8dc5f6d33d8bb183b17344ed23716db4cf62ec5d8a39826609c6a018a106b01036513b17630762e609c6a018a106609ac040d89096d946e4b6d4dd2f640885b4090e6a44a18a4539b4a863467148a6c68cfad3b94ad395eb259bb36ea347639dcadb5374bda9ba5ec2b68121da048731139a912862914e9d42439509c5229b62d8b6db098f59a4a14687ad98e1a665,0x8fb4b62d8b792e93ebf4d68e678dfee73fb2a71e2aa3128fb65b1562ac8890b3492022422b16c5b171a40821b1211739252944f715121e394451dd458e7b3514d8cf715121da091b2088d96cb62dec59d56dce93cfd99b8e53955e349d6a56f4b7c8a3b4bcfdb54dfaccfea3445f51a22fdb7faccfce937f54df667b16e5151f5a95be451e35237b1678f15518947ea94f51a22eab6fbd576f667bd8b3ba70d4abc9749d3db54dfaccfb17628eeacb1f75658fba8b1d696d7228edd458f3d93d7e9ad1ccf1be7f6d37dce7f667f739fda9479eabb7b33ed46685b6d4b65e7b7535d9cf65bc9749d8bb1775658fb4b62d8b792e93ebf4d68e678dfee73fb2a674,0xb4bbc9749ed2ec2ae01402b42cb54484872d46d4688b642a5436c5b4b65b0bcd5250c543a8d117470432371ca72ab4693cc66ea2c7b16c5b88a3b0bce0cda04879aa4a18a87b1ec790d8b69762da5b0b68081b42da92121da8d116d47821c543da5c6208d85b0b8c091cc284de546c7cf6cd57366c67bca8d8f5a692b7160d45c939fdb4df739f751639ea5d99d8b792e93ba8b1ed4a3a68db299ecd45363394b3d9a8a6c673a4d8bb17628ed2ce9375163be451deccfb2a69e99b17628ed2dd458e5895b6451deccfb2a71e2aa3128fe792e93b4b616c2da0486c9665279aa4a18a87cd5250c543eccec7289c543d85266526d96c5bc9749d96c5d8bb177565,0x71ef62ceecc567ee539dc5dd9e7bd8b3e7373971ee451dec59f39b9cb8f765b16749da5dd458f3a4cf64eb3656e96e557d6cd54dda9b46d3fd7e9ad1ccf1bf9fd99f96738d3b7f6de76dd99fdb4df739e7b271a246d8b8d1236d914771e2aa3128fad2e3c5546251e6448ee96749a7b6a9bf599f62ec5d8a775658fb16c5b1757594534765fa6b4733c6fee678cf37f3d576f667c6891b6c8a3b8f15518947d8b714dc538e51147b2ad27699dc8a39fdb4df739f9e3451b628ed914771e2aa3128fc624dc538e511479a92399123b8a71ca228f35247629b14cc891d8a6cb629b176ab7b16774e1a9562d8b6c8a3bd8b3deabb7b33db228ef62cecb8d1362da5,0x1bbb3cf7228e5b30d8d331bbd8b3e76958e5a3f7b6adb6f39b9cb8f6b3a5da4487dcd5cef1bbb3cf6cb4361f1686bb88a3bd8b3de8b1da2edbdcd5cef1bbb3cf79458fb94e77176b3a5dec59f73573bc6e99662caf2a965dc8a3b88a3bd8b3de8b1da2edbdcd5cef1bb914779458fb94e771769121dec59f73573bc6ed944c3bd8b3ee539dc5dd9e7b9147bd163b45f3b4ac72d1ef62cedbce6e72e3dd9e7b9147dca73b8bbb3cf7228f9cdce5c7bb3cf6f38ac7d9c5f7a2c768bbd8b3bd8b3b6f39b9cb8f7679ef62cf9cdce5c7b59d2ef62cf9cdce5c7a79a966fcb33dc8a3de8b1da2ef62cef62cedbce6e72e3dc8a3bd8b3e7373971ed2243bd8b3e73739,0x9666e4b7ee2f3dbf326a8f798bd49fb6f5a995f7bb3b696f28b1dec59db9ddd4f3dd3153b629bd8b3ba62a76e25a93ba62a7ad68afbf31dba5b88a3b88a3f7e64d51ef317b8a9cd45de546c75a44243b4884876db098d7114774c54f71539a8bbca8d8e9699e33c9ad0e933c376b67eb6ada35535b3d6db098d6e77753cf7b1676c53711477b167ef4c775a995b25bf7179ee98a9dfd97b6ee98a9fbf31dd6b656e96e228ef62cf9da955472d47dc54e6a2ef2a363adb6131ad22121adb6131af62cee98a9ee2a735177951b1d2d33c67935a1d26786e86b2e339a6d1b0b2e39d691090d79ddc53714dd9e7b9147711472d986c6998def458ed178edbdcd5cef,0x58edef4eeb67935a3a678df1a8c8dbf326a8f798bf3d8ea68ee5b4b64b64b62dc451e28d1177b4f9edef4eeb4d95e6b1b8ea5bd6ae5cbdb2dbf326a8f798bfdfb97bcf765b7bd3bad9e4d68e99e37e732ccdfb8bcf6fcc9aa3de62f72f79f5ad95f7bb3b696f69f3dec59dba9ee5ee98a9eb5a2bef4c76c96d8a6e228ee98a9db14dec59dd3153ba9e7b88a3f7e64d51ef317b8a9cd45da442435a44243b4884876db098d753cf74c54f71539a8bb48848686b2e339a6d1b0b2e39da99ba9ab8d1d4d4cd5b6c26354d1da5b92dc96c5b16e228f14688bb7bd3b8d66479ac6e3a96f5ab972f79458ef4b6fcc9aa3de62fb6ea4fdb76f7a771b39a6d36b2e73f39,0xb532bef7676d2de5163bd8b3b73bba9e7ba62a76c537b16774c54edc4b52774c54f5ad15f7e63b74b7114771147efcc9aa3de62f71539a8bbda9f9fb5896976b12d2edf65b5ee228ee98a9ee2a735177b53f3f2d33d67935a5da6796fd6cfd6f5b46aa6b67edf65b5edceeea79ef62ced8a6e228ef62cfde98eeb532b64b7ee2f3dd3153bfb2f6ddd3153f7e63bad6cadd2dc451dec59f3b52aa8e5a8fb8a9cd45ded4fcfdbecb6bdac4b4bdbecb6bdec59dd3153dc54e6a2ef6a7e7e5a67acf26b4bb4cf2df0d65d6734da76565cf3ed625a5ea68ee5b16d2da5b4b711478a3445ded3e7b4b6f7a775a6cae36734da6d65ce7b7e64d51ef31772fcf63bcb794,0xd51ef317e7b1d4d1dcb696c96c96c5b88a3c51a22ef69f3dbde9dd69b2bcd6371d4b7ad5cb97b65b7e64d51ef317fbf72f79eecb6f7a775b3c9ad1d33c6fce6599bf7179edf993547bcc5ee5ef3eb5b2bef7676d2ded3e7bd8b3b753dcbdd3153d6b457de98ed92db14dc451dd3153b629bd8b3ba62a7753cf71147efcc9aa3de62f71539a8bb589697b5896976b12d2edf65b5eea79ee98a9ee2a735176b12d2f0d65d6734da76565cf3f533753d71a3a9a99bb7d96d7a9a3b4b725b92d8b62dc451e28d1176f7a771acc8f358dc752deb572e5ef28b1de96df993547bcc5f6dd49fb6edef4ee36734da6d65ce7e732ccdc96fdc5e7b7e64d51ef317a93f6de,0xba9e7a6c6529b88a3b6c352db88a3bd8b3ba9e7a68e594dc451d3472ca6192990dec59d4d1dcb62da5b4b696e228f14688bbda7cf696def4eeb4d95c6ce69b4dacb9cf6fcc9aa3de62ee5f9ec7796f28b1dbde9dd6cf26b474cf1be35191b7e64],
pack [0xff5af76fedffe7677af3b3bd7bbf5dcf7effffdfbfffad7af36cfabd77baf3afabddef575bbbdddef5bccd6afe57e53bcecef5e7677afa57bc66568e338ebcdae8e6e75cdf9bbd6caed9c5b2aecefbf9b9d7d7737bf4efd7ebf95f249324ceb7ffdbf6fd35dd5753bb6edfdbfb7ffadeeb68bb477def6fedffedfeb7b8da2ec1df7bdbfb7f6fff5bfd6facf6dbbfdfad97677dfedfdbffdbfd6facf6dbbfdfd6feb65d9cdcf7f5b45767bb8bdbd6caedeecbdfd366d8d371ef5ef635f3da6e3cebe7b7b7dde7b7efba77f5fbf7f1ebf9ff339eee2f6f7717b79bbdd97bf765efeadef4d9b634dc7af673b1d9e769b8f3dbf6fd959b5e75a6b356af395ad8a573,0xf5eefdbf6fdfbfffde6d9f57aef75bbdebeefe754ed7b4fae57edddbb9d9debe6d747373ae5f97e5e716cabb39b9d7ebef3df7fd7737bcedeedff7efffdfbf9efeffd7737bf6cbbeacadf5fafdbf56f7d1dbfbdf7bb5f924992675bfffdf7faefd7dffeef7a9ababf3bbaaea776d75bbbf76ef3bbb7bdfcebabddddedf96b9ebf7dfebeffce7afd5bdf3aa76bda7d4ce7575bbbe8edde6eb5edddeadefe925f3aefdfffde9ababf3bbaedfdbff9d9debcecef5efdfff5dcf5f7fcf7efffeb5ebcdb3eaf5deebcebeaf77bd7fffddef5f7bfff375af6eef9d6fbdef7e6fbbdfbf9efefdd7efdffff6fedfcecef5eefdbf6fdfbfffde6d9f57aef75bbdebeeffde,0xeaeeb4db6babbabbad36dae2b8e0aa167204725d4eed37af6793b7eafd7e6f7b9969ee75ba9ddb3357757249324ce37ff7b7f9d77ae5f97e5499e6f7b6ff765eef732d3dceadea72bdf6fd5dcbf17e6fc6cbbe1bf14d35a8ba9dda472abbee757779d6abf37e6f395d7f96dff53a6b5fa3b8eb2f5b5dea74d6bb4b2b7d5f5f7ddb7f3afabddef5dfbfff7f7ffff6fdfbfffefdfffbdffbccd6aff7efe7bfbfdefefdfcf7f7fef7f6fedfdbffbbfbdfdfbffebeff9ffffeefef7dfedfdbffbbf7effef5dfe3eff9ffffeefe754ed7b4fabdfbfffe6fcdf9bf765ef9dfd7bef7b6f3deef7bdb79ef77fffef7befef77f2d7fd7bf95fb7efdffff5fb7f6feddcece,0xdf7ab7bf9b6edbdbedbabef35ddeadeffdeb7fdf79aeef56f7fef5bfefbcd7edfcaf75773aef5ef7fad7dedd7fbde499d46a9dabd8da769eabcdb3eaf5deeef56eeaf2f6f76fb6dbfdddb7f3afabddef7d6be71b7cf6f38dbe78fbfe6754ed7b4fadabcea9daf69f7daf77bdfdefbd35757e7775dbfb7f6ddcecef5edfb7ede721dedb7e6f36cfabd77baabaef5ddd7e6eb5eddd9c6df3c7dff33aa76bda7d76fddff77f3b7bb7fefbfffddff7dfff3afabddef7fce37f3dbff8fbfe6754ed7b4fa9dbff77f3b7bb7ff7bfff7bffeefe76f76ffef7ffdb7edffb5eef6dfafdbfedfdbfd5bdfd24be75dbf6fc7dffeadeff375af6eef1f7ffab7bfaf38dfdbf57,0xfde6bbbcd776b55d75ed5fdeadefbdce75ff3eebff5ffffef5bfefbd6bdef5af7bb7eedd5fde6bbb3a7b5d6dcf7ddefdffeadefb376badf7ffb7eedd5fde6bbbdfefff6fb6eafbd6bdef56f7edfbb757f674ebdadd9f7def35ddefdffeadefb376badf7ffb7eedd5fde6bbbdfefff6fb6eafbd6bdef56f7edfbb757f7bfefffeadefdbedbabef35dde6bbb66ed75bedee73aff9f7ab7bffffbd6ffbef35dde6bbbb7db757de6bbbcd777f7adff7de6bbb79b73abedbb6cddaeb7deadefeadeffffef5bfefbcd777ab7bff7adff7deb5ef7ab7bff7adff7dbcdced5f6eeef35ddb376badf7ab7bfab7bffffbd6ffbef35ddeadeffdeb7fdf7ad7bdeadeffdeb7f,0x6d7f9afcdb76dd6baf5b5edd7dbb6eede70d57ad6ab7ddf9f5def56f7f0dbf3aeef6dbefe3bfeadefedb7dfdbd376dedb7df384ebd6badbed7e75ddefdffad75eb6bdbafbeff6dfbef53a6b5777e6f7eefcdefd959b5dcebbbdb6fbfdfedbf7dea74d6abdebb577b3e97bd775d6355a348d6a76b1aadd959b5dc36fcebbbd5bdfc36fcebbbd5bdf5aeb6e70d57ed7e6dbb6fb6df7f3adeedfb6df7d6badb9c355fb5fbf7ffab7bef7cf9daffe7df7fb6fdf7a9d35abb2b36bba9d35abb2b36bbab7bfb6df7fbfdb7efbd4e9ad57bd76aef67d2f7aeebabdd7b57b3be97dd7baf5d4e9ad5cdbf36fddff35dde6bbbdfbff5aaebaf6afed9bb5d6fb77ffb7eedd5,0xef6b5baddeaef67d5faef76f73afd6baf5b5edd7ddeef7b6ffb7eefdefdefdbf7effebadddfcfaef6b5baddef75fbd95efbd35b5ddbb6f5bd6baf5b5edd7dbb776ddb7cd7ad6eb77abbd9f57ebbddbcadaff36ddb75aebd6d7b75f6edbb6e70d57ad6ab7ddf9f5def56f7f6f4ddb7b6df7ce13af5aeb6fb5f86df9d777b6df7f1dff56f7f6dbefe75ddefdffad75eb6bdbafbeff6dfbef53a6b5777e6f7eefcdefd959b5dcebbbdb6fbfdfedbf7dea74d6abdd7b57b3be97dd7baf58d568d23a9d5ac6ab76566d776dff77efbf7dfb7edfbf7ff5d6eefad6eb77bbd7ef657bef4d6d776edbcfaef7aef5aebd6d7b75f6edddb776f5add6ef57b3beafd7bdede5,0xe1aaf5ad56fbbf3ebbdeadefe1b7e75ddedb7dfc77fd5bdfdb6fbfb7a6edbdb6fbe709d7ad75b7dafcebbbdfbff5aebd6d7b75f7dfedbf7dea74d6aeefcdefddf9bdfb2b36bb9d777b6df7fbfdb7efbd4e9ad57bd76aef67d2f7aeebac6ab4691ad4ed6355bb2b36bb86df9d777ab7bf86df9d777ab7beb5d6dce1aafdafcdb76df6dbefe75bddbf6dbefad75b7386abf6bf7efff56f7def9f3b5ffcfbeff6dfbef53a6b576566d7753a6b576566d7756f7f6dbeff7fb6fdf7a9d35aaf7aed5decfa5ef5dd757baf6af677d2fbaf75eba9d35abb6ffb7edfbbf77eefdfbffaeb777f3ebbdeaf5add6ef7bafdeaf677d5faf7bdad75eb6bdbafbdf77bbdeafcfa,0xb6bdbafbbddef6dff6fddfbdfbdfb7efdffd75bbbf9f5ded6b75bbdeebf7b2bdf7a6b6bbb76deb7ad75eb6bdbafb76eedbb6f9af5add6ef577b3eafd77bb795b5fe6dbb6eb5d7adaf6ebeddb76dce1aaf5ad56fbbf3ebbdeadefede9bb6f6dbef9c275eb5d6df6bf0dbf3aeef6dbefe3bfeadefedb7dfcebbbdfbff5aebd6d7b75f7dfedbf7dea74d6aeefcdefddf9bdfb2b36bb9d777b6df7fbfdb7efbd4e9ad57baf6af677d2fbaf75eb1aad1a4753ab58d56ecacdaeedbfeefdf7efbf6fdbf7effebadddf5add6ef77afdecaf7de9adaeeddb79f5def5deb5d7adaf6ebeddbbb6eedeb5baddeaf677d5faf7bdbcadaff35f9b6edbad75eb6bdbafb76dddbc,0xe75dd9c55ea7e75dd9c6aea7efdffeadefe75ddbc2db57f3aeede16dabef34f57f56f7f6dff6fdbf77eefddfbf7ff5d6eefe7d77bd5eb5baddef75fbd5ecefabf5ef7b5aebd6d7b75f7beef77bd5f9f5ded6b75bbd5decfabf5deedee75fad75e],
pack [0x4c58444088448405084202842304983434d659192c662c23415120a89088c1220b4c231aac4cacc230d1766148c08401080a10840508634230a9982b5452304482b211118230519971ae366571b7449c84421be6e749c100806109df6cdb71210510441221449aa44c0881102222638992d566bba2544088448818e266b559bee895102204444c7131c4f14c6650aa4b2cdba2488110891031c4f14c6650ab1c492cb36f632a466ab8da26563519971a8996331d9b337d8e5c694cde8cbfb1cb7d195a292e4ce91964e0c766cb27bec73468689958d44cac6a305132c644cb198f89c766ccdf639743ad666e9afec72d104411b5373b86cf26bb1dc2ef735bae,0x108c1104410d3596682a241512111984610463859306d9188c08811021014218224159088882208838d995c6dc84428d7677cda1be6e770e4b63464b1b16593bb19a1be6e7479768b96b4020110454b37acb6389a1304efb66db89082912124c1269668c1a42c90b258993548981aac4cb32ca589863890490b4c4c882182a224484934b378f19152cdc2c9836c8c55091aac4cbd659044a5ac4c8a9668921b18869acb682c90b258988811112101421080a108c963498349a59b464b198b08d054482a2422304882d308c6c4ccc230832cd42252d6264154d8c8ce4dc7716593bb19b00869acb440881080a108c1104410d3596682a2415121119846104631c,0x88082088222022020822089a0698811211b4806a9130b08c088220881008c1822583188cd5226189b8dcddf6cdb71a105a2121050888220821448c1a1c244cb1b044b063118c2308e3441101104408c1359669b04d286c66d52261688dc6988c460e1b044608c1c2e8882c344490d8ca2a9a4a6dd8cc8921b190120011441b0cd96c1220b4c231192c6c326b134410d35968c96341966d176614c5964eec66fdd8b2c9dd8cd8e24408811112306389192c6934b36d89904634384881111230464b1b46849b4b36d8990463859306d918d0d35968c11823044cb1a3831f1304cf26331d826793198ed89b8dd12998e858e31f1230220869acb40220440881080a,0x4322a59a0a4a4a8349328c411448a96681aa6243208a2454b340d531219040883084440420a118e262c2688412383be6a2b3260b356c8b264d054482a24226112022c928068206cb5158b0c1220b4c23316138d18b441c68c5a6d2cdb859306d91880070b260db23210a123831c4d0592164b131102204449080a10882208838dae4ad8db415120a890889912024442844a5ac4ce3462d36966dc2c9836c8c44118d4635c392d8d03372d08946966c1220b4c233171a22d11126d2cdb859306d918e1154635c392d8d032a6852a68c6b8725b1a0654d11288d42142444a0111a882019152cd124363110441369668a96682252d6264da59a2a59a01c68110440,0x308228904513018611898308a966c0529189466293149240d53121902284408a1106889943082289a1118449a21088a9668a9668222328624906889943082289124b1a0d24ca3102284454b341a22650c3423088994610c411448a9668a9668222328624906889943082289124b1a0d24ca3102284454b341a22650c20a4a4a8a9668349328c41144822890444650c602948c4a322a59a490354c486411448228906926518822890451206a9890c82289a05248a628920888ca188a9668a9669240d531219045122a59a06a9890c8114222a59a06a9890cd02924591626411448222328622a59a2a59a490354c486411448a96681aa62432045088a96681aa62,0x2432081052525602448c189218882665b8d608c04c0118204142454b34c89410a24492c69b1a8a96689258d008210489258dc6904602400880821448a966c0489183124310aa49b0c4490d8cc6d4dce8da9b9d1b5373b04289124b1a154936188921b19d0c4889144834d890c4d5891595654980ac4b1b5373b322504289152cd322504289152cd8090038d608880829292a249634129a65a24963602400e358222022a59a2a59b0112260c488c85524d8622486c6636a6e762486c6636a6e762a59a2496342a926c311243633a189112289069b12189d08988944883668986331243633089422518d4114482289152cd80c308c4c1841111943102490688994,0xa130120068122890531211342582602448c189218c26135b1a208c114114110454b35556265020a1301200686104f04a8208150c44092450602448c189218905104c95040c04801a048a2414c4844f064864149495809123062486220992b8d608c04c0118204142454b3402084122496371a411809002202644a08512249634d8d454b34492c6821448a966c0489183124310aa49b0c4490d8cc6d4dce8da9b9d1b5373b04289124b1a154936188921b19d089889448836689863356245655526602b12c6d4dceeb634608b04582208822a59aaab132c04801a10c13c12a0820543110249020a122c1809123062486241441332d80900340944882c89846783,0x1ac11809802304082848a96699128214489258d3635152cd124b1a0104209124b1b8d208c0480110104289152cd8091230624862154936188921b198da9b9d1b5373a36a6e76085122496342a926c311243633a189112289069b12189ab122b2aca9301589636a6e76644a085122a59a644a085122a59b0120071ac111010525254492c682534cb4492c6c04801c6b04440454b3454b3602244c1891190aa49b0c4490d8cc6d4dcec490d8cc6d4dcec54b34492c685524d8622486c6743122245120d3624313a11311289106cd130c662486c675b1a20882304608c1152cd5558994082848818090034308268128910591308cc0489183124310030984881020,0x1831243184c26b63441182282282208a966aaac4ca04142602400d0c209e09504102a18881248a0c04891831243120a20992a08180900340914482989089e0c90c829292b0122460c490c44132571ac11809802304082848a96680410824492c6e34823012004404c89410a24492c69b1a8a96689258d04289152cd8091230624862154936188921b198da9b9d1b5373a36a6e76085122496342a926c311243633a11311289106cd130c66ac48acaaa4cc056258da9b9dd6c68c11608b044110454b3555626580900342182782541040a862204920414245830122460c490c482882665b0120068128910591308cf0648641020a4a4ac048918312431104ccb7,0x82144d168c1482144d1744148a9668a96682144f15490e410a278aa487345930a454b36b63441104608c11822a59aaab13281050910301200686104d0251220b2261198091230624862006130910204142602400d0245120a62422684b04c0489],
pack [0x8240c0180a98bb0e5c5d872e004c03c48092306030c120786bfdc47ee7586ddc4339cbdf7773b39cbe19b9188208a871761cb8bb0e5c0a061deef10ef3d61bb710dceb0020070e01c3f33819c3cb33373ae0000104c0100804281fbfeffbd82d90040135832fdff77b803006018c000991810de598c0180a980300026460437966300600c0318002000c1b08dab5264021e5998030153006000c1b08dab520009900879b9ce438c0e0e1881830e01c386018606edc006e38816b0016310dc71c2c63c1ed3811ec62600809934c00130c4003862060c3103060070c030c300c3000081bb7001b8e384d68093444371c70040104a0083c371c0cdc1e331806cc0,0xcb80100401120248f0d7fb88fdceb673970013c2fde06fc58208030062ec3970ddb886e7580200803cce0670f373ae00880022200001078381b84180c209a6004c6200001040000840104020100428086f244001c2c88fdff7fdec16ce0c2260131010801c6f76c45e665fbfeef7df7772c91de665c0011b6c433328022f0797830898808708110a021e17ef037e2fbdebdf7773792309b4213328501086d80c589012470f76c45e66580300c62ec3971761cb830184c03cc4043c180c30481e1aff711fb9d61b7710ce72d331b39cb8002104da1099942280628318030209a6004c61008901244018031761cb80100401120248f0d7fb88fdceb67397001200,0x8418d936d6106106364db599079b7dc9cdffedf7fddeee5bfe6e0084100801e1faf067e2effbbd65ce121fbfeffbd82d9c0222e0e5802008d832801c2044300c3c3f5e0cfc5b96e59840108300420801320109804cd60317effbbdde5e70e7e2c00f0dc6400801e330ca004a436c06281465b410263286d80c5c6df190bb80e2a4886ddc4339cb0603084c04cc4011202488301840010e19b918826980131880104d300263100040180300c600400106030988087a6630013840880300c6004180c38308988087a6630013c2fde06fc5e120248801002004300c20020003c371c0cdc1e1b8e066e0a662612cce6e08001200020820089012440200c018031761,0xb8a140423581a4a03605634683285010b0140db8a341942808580a06dc51a0802140c20c5c1cb0004120707a22003f7737ddfbc46fb7edf97e1aff711fb9d5cbddd73fdfd9fddd2440204c86ddc4339ca0903cc0e3c01e6071e62021fc2fde06fc5e30785fbc0df8b0c1ca002000e1eed88bcccb00600c0231761cb80200803cfb3836e1f86bfdc47ee75f6fddfbbae09b421332f3038f31010fe17ef037e2c010004001e0e06e10400911044101086ddc4339cac79818f00c662021fc2fde06fc5f0084001e0e06e140050c20508003c1c0dc2800a1008800618394022010008020010a0210db018b00401310108501084da109994c40421404201e60900420,0x8e8d0651a0cbc6fbe836f8e85010f1bde836f15492a492580a06dc51d0734741cd407702b8e8d065c3eefa327dcf68501085010c5dd0571a49407702b8e8d0650d80c280d8158d1d07342808501dc0ae3b87df7462f9cf3468328501085010c5dd0571a49407702b8e8d0650d80c280d8158d1d07342808501dc0ae3a3581a485010a0360563468328d0658bba0ae378def41b78a140424960281b71468328d065406c0ac68d0651a0cac05036e28d065c3edf449f66b177415c6850108501092580a06dc51a0ca14042c05036e28e839a14042c05036e2e1f7da22f99946832c5dd0571a14042140424960281b714683285010b0140db8a3a0e685010b0140d,0xda023411ac0d278dfbf7836fc6f6d5923cdb8cf1b7190023b839428084d0446c1943603098008501086c0611f64eda86c061e6fc678df8c8608d83285010f1bf7ef06df8d051b00e3436c0624128020825004104a00811b0650d80c20a3601c686d80c4e13f77eeff70927ee3a7eee3eefbbfef1f77104a008134111b0650a02134111b0650a021e37e33cdb8c8608d606921b01846d019221b01878df8cf36e321821404214043c6fdfbc1b7e2828d8071a1b6031209401021b603120940102140421b0184146c038d0db0189c27eefddfee124fdc74e17e77eff770897e71c90db01891044411000468328d0650a021e37df41b7c762ee82b8dda49407702b,0x1cbc6dc670fddfee24fdceb85e4478dfbf7836fc6b95ca6dc20080108108100428087efbbb91dc1cbc6dc6709e88c1ff7df66a7bbb76d42078dfbf7836fc6ed9edab491a0f1b719c3f77fb893f73ac1db4046b0349e37efde0dbf1bdb5693cdb8cf1b7190023b8394280847d93b6a1b01879bf19e37e321826822360ca1b0184c00428084360308d83285010f1bf7ef06df8d051b00e3436c0624128020825004104a00811b0650d80c20a3601c686d80c4e17e77eff770897e71c9fbb8fbbeffbbc7ddc41280204db840084042020080214043f7dddcf1b719c2f22307fdf7d9a9eeeddb51dc1ca101e37efde0dbf1bb67b6ac91e36e3387eff77117e73960e,0x9b719e36e3200477072850109a088d83286c06130010a0210d80c23ec9db50d80c3cdf8cf1bf190c11b0650a021e37efde0dbf1a0a3601c686d80c4825004104a00820940102360ca1b0184146c038d0db0189c27eefddfee124fdc74fddc7ddf77fde3eee209401026822360ca140426822360ca14043c6fc679b7190c11ac0d24360308da0324436030f1bf19e6dc6430428084280878dfbf7836fc5051b00e3436c0624128020436c062412802042808436030828d8071a1b6031384fddfbbfdc249fb8e9c2fcefdfeee112fce3921b603126dc200802004008010a021fbeeee477072841e36e3384f4470fdfeee22fce72f1bf7ef06df8dfbae5728411dc,0xef06df8d72b94db84010021021020085010fdf77723b83978db8ce13d1183fefbecd4f776eda840f1bf7ef06df8ddb3db5692341e36e3387eeff7127ee7583b6808d60693c6fdfbc1b7e37b6ad279b719e36e3200477072850108fb276d436030f37e33c6fc64304d0446c1943603098008501086c0611b0650a021e37efde0dbf1a0a3601c686d80c4825004104a00820940102360ca1b0184146c038d0db0189c2fcefdfeee112fce393f771f77dff778fbb882500409b7080108084040100428087efbbb9e36e3385e4460ffbefb353dddbb6a3b8394203c6fdfbc1b7e376cf6d5923c6dc670fdfeee22fce72c1db4046823581a4f1bf7ef06df8dedab247,0x8d832e1bf3188d832e19fb1885010850108d832c1fb68846c1960fdb44386fc8c428084db84010040080100214043f7dddc8ee0e5083c6dc6709e88e1fbfddc45f9ce5e37efde0dbf1bf75cae50823b83978db8ce1fbbfdc49fb9d70bc88f1bf7]]; let ends := pivots (width 19204) 15 baseCode; let startsPilot := (width 19204) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 19204 startsPilot (fun x => ([ pack [0x1ffffffbfffffdffce927876fffdffce4a7876b552f5edfffbfffffdffffff97affffdffffff97afffff2f5ffeffb7fffffffffffffffffffffff3f7effd6defefffffffde58d3f8fecffcff407e43a9bfdfcac38ff3ffbff7bec785d29878cb63fff7d920d8bcfd8fe7],
pack [0xa2cdbb3db5db9ddffff878f3d79bdffff878fffff2f1edbb3db5db9ddce9268563d79bdce4a6856b552f5adf4ffb7febf7d7efb7fbefffdfffbff7dfbfff7bffdfffff3b7fffffbfffffff0fff3bddef5fc7d3d7fec3bbfffcf387a2f6f8775cd3ef78e3ddcbf3ff1fd],
pack [0x7937ee975bf6cb6b57fbfb9cf94467cf7fbf73feff7eb7ee975bf6cb6b57fbfb9cf94467cf7fbf73feff7eade7787dbddb78ffdeedbddb78ffdf59243fc7fcfe4ffffffdfdb7fd99773eff19583dafd9ec61beb779dfc3d87b4c7f458bd4bd50c79e7d5151413c37e1f],
pack [0x19c7bf5aaee7c4227de7fbf7f7cce2b7f5bfb9e7bffdf5bf5aaee7c4227de7fbf7f7cce2b7f5bfb9e7bffdf56ebbb1edc7fbbb6ef76dc7fbbb77b06d3c7b8796ff3ff47ffb26a81268299bfffffc7f37e3f7f4f7e73f8f9ef8f7f8fbff5ef4fbf2c98026da234001805f],
pack [0x101264824a3442271e49322c384427097932203af0041264824a3442271e49322c384427097932203af00400a000001408281048041000200040fdef7bbfffb1fd8098f4f8ffffbdffe3f0fffbffef7dfffbffffcdfff25d57efffffff7ffbfbfcf76ffffefeffeffba],
pack [0x14fe01b3db00b9ddce9b44cd0079bdcf6a44cdfd526f9e01b3db00b9ddce9b44cd0079bdcf6a44cdfd526f9ff0cd92c4aa05540b7fbeffbdff6bffffbc2c987202100fcc68f1d4eb2394740e685da54ae929c30d98e246876a7bd70fa4a1bb0effb611fbeffffffeffe4],
pack [0x1f79e44824fa556b73fcff7afaa55b739fff7adaad9a73e44824fa556b73fcff7afaa55b739fff7adaad9a73ba0c363772cee59781f72a4e548e4c0c104292941c200900b02700226801c00e06400904600074306320009a28c13860214e046050008124d23350010040],
pack [0x1efed9b3db5cb9dd8a096cdd3c79bd89286cdd4850dabed9b3db5cb9dd8a096cdd3c79bd89286cdd4850dabe04f2253a3d787af01800304060900bb3cfff686ffff7f2b0b7ff2f1195ffcbf1bbabb4de95392d1d18ce07005c73ef9fddf3ffbebecf3273ff2fe156b600],
pack [0x15d2d9b3db5cb9ddbf6dfff93c79bdbdbdfff96efdfff2d9b3db5cb9ddbf6dfff93c79bdbdbdfff96efdfff3fa0d92c5c6878d0f7e05c44788940d9a540125011340000161a4ac8a6a28100c4005fe734bffb7febd7771be3f890785d36787348d36442ecae34eaaffb8],
pack [0x24482422442200000004428442000000040000000c24482422442200000004428442000000040000000c04f2253a397872f081fa3bb8776bf261a902da700000000e0c58932195d61402bfbe43a93e02cac2c21178204308387a2e9878ca33f1775925dcbbfc49e4],
pack [0xa2c0000000000000000000200000000000002000000000000000000000000000200000000000002000000000000000000000000000000000000000000100000000000800000000000000001004000000000000000000000000000000000000040008000000004010000]][x]?).getD 0) (groupPaths 7 (width 19204) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xff7ffffffc38428004754008008033e7ff6fffcff3fffeffbfffbffffffc308038a0000007ffffffffdffffff85fbbbfbfffffffffdffffffdfea7ffebfc37ffff80810803703c3ffefffff0feeddbfbffefbe9fffaff008053f6ff3f777f7ffffffff7dffff7fa9fffaff0dffffe03c10050802effffeffffbfbffffeff4effbb0dffffe1ffefbfdffff8f80300077f59f80aa0000f1c2d6ffff8218001dff779fbfffff0027efffe7efffffc005dff779fb7eaffde3ffff001fbfff9fabff78dfbffff001ffffffffffffefffff0dffffe10006000fbffffff0dff7ffffffe0ffdfdffffffdf7fffdfe97ff5e1dffffff860017ffffff5261e8d868cc6da30,0xffffffdffffffc3f7f3ffbfffc74785e8ffeffff1d1e0012a000fffffffffffeffffffffffff45b56fbfbeffefefbfffffffffc3000002180007faf6bffeefc310c0001182700000005201d7aae70fffeaf7fd59f7ffffff860001bfcbefeffffffffffc00000800088007fefff7fff7ffb63f7fffefc00ff07fffa755fffc1bffffc3fefff17bffb3ffff37ffff85c37ffff84fdfffbffefdfffffe209dfeff7ffffdfeffff881f7ffffff0edfff1ffffffffbfddffffff877ffffff0f812c03801bfcfffe7f76feffefbe9fffaff00805effffffe1fffefefceffbb0fe2ffcfc7c0025c0dc3dfffe3ff7ffff800ffffe0009fbdffd0188000b8e1cffbff7ff,0x93354c0000000000000000000000000000000000000000093354c00000000000000000000000000000000000012ccab000000000000000000000000000000000000000000000000966558000000000000000000000000000000000000000000012ccab0000000000000000000000000000000000000000000000000000000000000f9367ffffbf6ff77ff7ebc0bfffff0d7ffc000fbffffff08e008f000001f02c5edffffe1bfc27ee7fc57dcbfffffdffffffc34fbffffff04a8f9f3bffffff0ff76bffffffe7ffffe3fbffffff0017800015c0f015f33ffffff7ffffff0ffffffbfffc7ffffefffff082decdf,0xdee048002a50160effffffffe00042f53efffbffffffffffffff90e74fbffefe003fff800fffffbffffffffc3ffffffffffffffc07e485b39f8041031601d6d773ffe8b40fb463e1047ff0000007bffe01d400655b6842001e2277ffffffff018003dfff0096f56090002ac0205cbbffffffff80010bd4fbffeffffffff800fffe003fffffffffe439d3efffbffefffffffff0fffffffffffffff01fc214d9fe00840c58075b5fdcffa2d03e003fff800ffffefff885ea7fffffffffffffffbffe217a9fffbffffffffc3ffffffffffffffffc077605377b802802037702ddcdc02801ffc000000000000000093354c0000000000000cdce5b7000155ad6d680,0x3f242d9cfc020818b00eb6bb9fff45a07da31f0823ff8000003dfff00ea0032adb421000f113bffffffff80c001efff804b7ab048001560102e5dffffffffc00085ea7dfff7fffffffc007fff001ffffffffff21ce9f7ffdfff7ffffffff87ffffffffffffff80fe10a6cff0042062c03adafee7fd1681f001fffc007ffff7ffc42f53fffffffffffffffdfff10bd4fffdffffffffe1ffffffffffffffffe03bb029bbdc0140101bb816ee6e01400fa2e0f8417ff00000007009dfff00730009dd1e0810effffffffe0c000082c1dfff0092de7041000e30effffffffe0009987c209ffc0000001e3efff803b0019569b100809dffffffffc0600023dfff0092,0x301bf6ce033fd9fffe02bed9c056faa034fd5d1707c20bff80000003804efff80398004ee8f040877ffffffff0600004160efff80496f382080071877ffffffff0004cc3e104ffe0000000f1f7ffc01d800cab4d880404effffffffe0300011efff80496f70240015280b077ffffffff000217a9f7ffdffffffffffffffc873a7dfff7f001fffc007ffffdffffffffe1ffffffffffffffe0]; let hi := pack [0x5a1281a8a1547f520cc1800900000000000000000000000030557450aa3fc180000000020000007a0444040000000002000000201580014034800007510b2848fc3c00100000e011224040010416000500ff68ac0900c088808000000008200008056000500d200001cc00002f68d10000100004040000100b10044f200001c00104000000004e4ef1800a606b50000006012900003c2181e2008860400000fe581000181000003f9a200886048150021c00009ce040006054008720400009ce000000000000100000e200001cf799ef304000000f00000000001c002020000002080002016800a1e200000071ff280000010d9e37422333969c2,0x3040140000000c0c115845566000000000000000000000000b04810404100101040000000003cf1d80ce6dd18050840011018e71ccd661507f00000a9c0204518f000150000a60000000021fffc403410100000000001c76037e7076e4800000000000000c00000103fd00f000008200003e400003801000c8400480000c00000723c800007302000400000000001c462010080000201000071208000000b12000e000000000002000000588000000b07e13fc7d200100018089010010416000500ef68a1000000160001010210044801c0030003bc5a3e238000000000000063e00001ff0604000036400004300300400000,0x1703c3fffffffffdfb1fffffe82ff9fa2ccaa004fd5fafdfbc003fffffffffe3fffffb05faff9fa2ccaa004fd5fafdefc003ffffffffffbf3f4003f5fa13354823fffffe05ff03ffbffffff001fffffffffefd8ffffff41099aa40fd7fc0feafdffffffffff7efdeffeffe3fffffb05fa1335481faff81fd5fbfffffffffefdefdffdffbf7bf000ffffffabfdffffffabfd0689000004080000000103140000012000249104000000f21fe0063a0040fd3a1200001c001c810003882040000020000002c804000000f1140000000000000089400000008000000000000008f4035c0223c0ee20c00000008000000b000000000030000000000081c21020,0x211fb28455ac68c00000000015980d0800000000000000000000031800000000f540003b3000000000000002000000000000000317df7a4c60ffac04e062e9288c0007031009000e39800e3ea00000008e2b519aa497b9c0e18d0000000000680330000047690a9f6684553a59a300000000003660342000000000000003d50000ecc00000000000c600000000000000000004000000000000000c5fbdeb2603ff5013818ba4a023001c0c40f540003d50000000001a100000000000000000000006840000000000000080000000000000000317ebfac884ffc6058bebfd22327fc702001fafd7fd1fffffe822ccaa00003ffbfdfafd0231a4881fa0a5292800,0xbefbd26307fd6027031749446000381880480071cc0071f500000004715a8cd524bdce070c68000000000340198000023b4854fb3422a9d2cd180000000001b301a1000000000000001ea800076600000000000630000000000000000000200000000000000062fdef59301ffa809c0c5d25011800e06207aa0001ea8000000000d08000000000000000000000342000000000000004000000000000000018bf5fd64427fe302c5f5fe91193fe38104803038e000fbd000386340000478cc8f622e1f6c000000000019006634d180000476d218fb60471cc000000000199904081c72003ee2800e18000023c4d466a964ef60340000000002a00cc580000476d,0xd640901acc02000018d412031a90418cb020240181c70007de8001c31a000023c6647b1170fb600000000000c80331a68c000023b690c7db0238e60000000000ccc82040e39001f7140070c000011e26a3354b277b01a0000000001500662c000023b6908fd9422ad63460000000000acc068400000000000000000000018c000000007aa0001d980000000000000100000000000000018]; let ij := (mergePlanes (inflate 11454 6628 (minus lo hi) (lookup2 6628 7 933 5 [ pack [0x3e],
pack [0x6f],
pack [0x0],
pack [0x7f],
pack [0x7],
pack [0xa],
pack [0x2],
pack [0x7d]] [ pack [0x15],
pack [0x16],
pack [0x0],
pack [0x1f],
pack [0xf],
pack [0xf],
pack [0xb],
pack [0x0]] [ pack [0x75dfff7ffc0857f680800068000000027faff83f803e0a6ea3d9aaf77dddd8e3003fff8a70517876defbf6e00000001fc00eabd6f5e137fbecea00001dc000007ffffdfb5f7a77fff7cba7f6b6ffadf7fffbf4e5fffffebf400008000004003f8b10961ddfdbffefbcc2d90081fb7fbfff811049defbf6000002bffff800001fdce3aaf07b7ffdff7fe123cc2d90081fbfcba0401277befd800000fd08000108525b2010014ffffc00000fffff8002019481390d1d1bdfa1c68cffbfbf7561403f80600c71a33ffffd3aefffab0a01fff1e801000dfffc040ffe083fffff000003b100044040800000007feb640207fae8107ffffffc8001203b800003ffffff,0xb9801ab6edeedb6024c424c40000018ff37fbfaee9e000000001d3f60c000400000100000e9fb06001ab76eeedba009508009508000018fdb67e6c007ffffffffffffffffffffffffe6f81043ffffddfa0755b9f7db2db4f3dae5ff7da4000000021aa00218010a00000000e00000007ffffb7ffdf8a700a1701a5ff6df7ffffffffff1ce00218000000010e60000001fe0020000067f840010c00000000804fe00001fff99000005bf0000000000027fc2c40000019c35a2a00345400000000064000d9e4d9c0f6ca240000aaf4aaddf6bba0000384800000000c900000f9000022a4f69afbd0000ffffc400000fe0001fee800007fffffe000007f1468978a,0x4000004000003077b980000000006adbb7bb6d811c211c200000067ecdfefbbda7806fffffffffffffffffffffffffffffffffffffffffffff0c74fd8002000000000000080000060ef7300356ddbddb6c0498849880000031fe6ff7f5dd3c000000003a7ec18000800000200001d3f60c00356eddddb74012a10012a10000031fb6cfcd831fffffffffffffffffffffffffffffffffffffffffffcbffffffffffffffffffffffffffffffffffffffffffff0c779d800200000200000183bdcc000000000356ddbddb6c08e108e100000033f66ff7dded3c037ffffffffffffffffffffffffffffffffffffffffffff863a7ec00100000000000004000003077,0x6300c60000008010080063fffffffffffffffffffffffffffffffffffffffffff97fffffffffffffffffffffffffffffffffffffffffffe18ef3b000],
pack [0x7fdffffe11d976fff8e8006902441243a25187ffffe80a7fffbffef77ddddfff0011f3ff33fde89fef76fbe81220921ffc1beffdbff9ac76ff3482091dc000001efdff5b5f668eb277e65ff6b6ffadf478beeff1ffeb2e65e211f7e04885242e0b10961af92c83b0d463dd0081dfff9243b9d7ffbdedeff4d3ba80376fb49ed5ee66fbdc2fef7b7bf91ffd463dd00819ffc5e041ffef7b7bfd34eee54c4811ffde6ba0103fff52d7da4f68ffaba483119481fffffffffffee6bf81bfff7e25c02020604cb9aff07ffffffffff12e0183ffffcfe1cdffff976fffcebffffffaa3ebb180846040800000007fed740207fb78107ffea9aff291fcbc03da78800200,0x4ec01ab6edeedb60db3bdb3b000001f49b0054d11410000000006d2bb300bbf0002efc0003695d9801ab76eeedba0b6a740b6a7400001f5637ab8c007fffffffffffffffffffffffffd0010429a8cf7ae00ca47cca4db3f7fb7ff8fc65bd34ee0037fffcff8810e409104908824412404eba4c85b0ff31ffffc07272d37d1ce4b97d0087610218812209210fffe820914080200000491840810c40910490fff009209190a66410482ca07f4ef69ef8353bd38800e9c20be1113b422220880100a01fffff3fbf3f09257fffff6af5faddf7bbaaedec277c808000402e8488ded1111ddf29670c2f69e21eb7fd34eeebc9b69ee112043e8d8b3ed27b48fe69fe0a,0xbf0002bfc0008f1a4ec0000000006adbb7bb6d82e3dee3dc000007a56c01544650419cf22448026188c02008001004120081c6a00802000401b31b46c05df8000000000057f80011e349d80356ddbddb6c1b677b676000003e93600a9a2282000000000da57660177e0005df80006d2bb300356eddddb7416d4e816d4e800003eac6f57180f3e0981004940c7200000800c02009019ca400001001b6bc25008204c30388000400810208101cd20800040081b31a66c05df80015fe000478d276000000000356ddbddb6c171ef71ee000003d2b600aa232820ce7912240130c4601004000802090040e3500401000200d98da3602efc00000000002bfc0008f1a,0x39ec73dbff87ff1ffdffc1e7c13020092818e400001001804012033948000020036d784a0104098607100008010204102039a410000801036634cd80b],
pack [0x34dfffe1effc9b34fbfbffff7eddf6de2a0107ffffc80a0e03c182f77dddd8e30510087f31f5a0539ef0f47bf6efb6fffc038dc02018b048fc21befb77e12d84940001bb5f7a76b277c287f6b6ffadf7fba30005ffeb6a286af4002bdbbf6dbf8b10961100008000fecaf98d92f3ffd243ffffff1ce1e0ffffffc21b37ffffe02e60e34c09c7387837ffffecaf98d92fffe131cbffc738783fffffefbddbf7ffff0e31b27ff70083fffff7ff89edbf77bfff00060dac10e2e6ab01bfff7ff2665fefffdfb9aad07fdc387fffff9332fee1c3fffffffffffffffffffffffffffffff195bc65ff8124b604ffe1c6364ff84c72ffee0103f7bfddf803ffffffffff,0x1ab6edeedb60000000000000000000000000000000000000000000000000000000000000000001ab76eeedba000000000000000000000000000a800000000000000000000000004c8104375694d880515a9d0db2430f382e0ff7c03fffff09110ffa21fbfffdfb77db7fbeddf6dfa085b1a24eff31fffac095732c7effe9febfc65cef7ffbbf6efb6f08001aefb7ffffe16588fffc47bffddfb77db7affffbefb77ff99d77db5b0b87fffffff81102003bfffffee43f847fff08efbbff7fa9a0104000000009004b00016af51addf7bba9feffd403bfbfffd341adba00357762a42002080fffffef287fffff6dffff2bff76fddf6d7dffffff88fe69ba0a,0x6adbb7bb6d800000000000000000000000000000210448925596332f493242a49924950a0801124c90a9260000000000000000000000000000000000000356ddbddb6c000000000000000000000000000000000000000000000000000000000000000000356eddddb74000000000000000000000000001040325a4d16b5284922722691149a20a2009244e44d2084052b924ab2c6c524898a9264492a0a100524898a9260000000000000000000000000000000000000356ddbddb6c00000000000000000000000000000108224492acb1997a49921524c924a8504008926485493000000000000000000000000000000000,0x208064b49a2d6a509244e44d2229344144012489c89a41080a572495658d8a49131524c8925414200a49131524c000000000]] [ pack [0xac622b0ac622b0aa522a8ac622b0ac622b0aa522a8000000000007b870000ff17fa0514a11280003a0010008008c0cbec0055089481c90003fa070a6584104002e8038201ffd1b8003ff8ffeff00007240007ffbfff80017ff87fff3ff41040a7e83cc07872601dc9b38d3ea8fa00fffffffff814],
pack [0x11ff9fffe801fbff7fffff3ffff00000000f7ffe3ac04e00023f24023f8000006fcb7ffa12070b10002e010000000072002e47007c4fbf9effffff2dffefc4efebfffffeb80d373000000000000000000000000000000000001fc5251aa06014],
pack [0x8000000108001c500000000000000400000001000000000f8500000000000000000000000000000000000000000000000000000000000078000c00000000000403f80009fe2000000000000a00000000007eb]])) (inflate 11454 3012 (minus hi lo) (lookup2 3012 7 965 32 [ pack [0x16],
pack [0x27],
pack [0x55],
pack [0x8],
pack [0x3f],
pack [0x7f],
pack [0x40],
pack [0x3f]] [ pack [0xa408bc2a],
pack [0x134b9e0e],
pack [0xa64da454],
pack [0x900080],
pack [0xcbd73d61],
pack [0xebe48af7],
pack [0x8b800800],
pack [0x343ff7af]] [ pack [0xf3df45deffb47fc5e43b7d6fefdff8ffc1e427fe0f41ebd7ec7000002017d736ad5807f80207afd6fffefd57f0160b56fe00a387ebf7d5ffc8fc0f7f0461356adfe01670fd7efabff99f81f4dff060c00e000007dafae6fffffebf5bfffbf05fc41a080208028e1f57ff23f03fafd9faa9afe80e060c030c02ce1f57ff33f03fafd9faa9bff2dabff91c0fabff99c0ff0303e03ac441ffffffdefbffffffff163cbfffff64da968141356fffffffd75cff64dc252b8e340fffa058fffffc3fc800a1ffffffffffdf7ffdfff87f8ffffffd87ffffff83ffffff6403ffffbf7ffffffffdff9a3d6bac1ffffff8ffffffe0fdbfffb76f71df7fbf0f9ef1ff33ff9,0x3038f7ff1470063b6329f261307b1f0e08d383da3041c1fc9e4d0abf0603d768b9bdff8ffa3d076fadddb031c1fc3e18684fc180f3df45deffb47fc5e43b7d6fefdff8ffc1e427fe0f4170063b6329f261307b1f0e08d383da3041c1fc9e4d0abf0603d768b9bdff8ffa3d076fadddb031c1fc3e18684fc18],
pack [0x405801bffff0f80180a4f013fffee8f8018067c00c03972c12800000401c54760c10041000065f2fc7e1fd54000002129600a387ff1bd5e5c8fc0f400000354895401470ffe9babd591f81f4dfffffbff010a4b8278f9fe5f2f97cbf1f87f7f010647d7ff8028e5f579723f03ffc6f9fdff800b07ef97ef8028e5f57ab23f03ffd37aff7fff2dabcb91c0fabd591c0ff3cfef00a20bf7fffffdf070effffbf163cbfffff64da968040342ffffffff75cff64dc2529f5de0bff904fb7f6ffffc000e5ff003effffdf7b5cf9f07fff9e039f87f7807dfffc02d3bbff7f804fbffec02fbeffffff6bec1ffff3fffffffffffdbfffb7ff7ddf742ffffefdfffffff,0x3030222224f9000854020000005820000100079200410080000a02a00001010037bfff1f0030249e027930010080000850080000405801bffff0f80180a4f013fffee8f8018067c00c03f9000854020000005820000100079200410080000a02a00001010037bfff1f0030249e02793001008000085008000],
pack [0x404893fffff0f8018020f003ffffe8f8018027c00c4197fd9a8e70d85ffd7efe0d50055000065fff1019055c0f81e356fff6a387feecd5ffc00000c0e71db548955ed470ffc11abd580000008ff060801000000b37aacea05d397ffc406410500000080208028e1f57ff000003fbf4faa3a8080206080208028e1f57ab000003f924aa83bfd24817491c0e814091c0ff0002e00a00417fffdfde030efffe7f103c3e3b7f64d8048371f57fffffffd75cfd64dc24018414001fa058b676fc3fc000a1ff003effffdf7b5df9f47f8ffe639d867f987d81f0001320013f800f307e0003bcee1a116bac1ffffff8ffa3ffe0fdb47e376671dc742f0f88f1ff31ff8,0xfff7f7222439060ce4020b19204fa0a0c113019230610082c16d6620a0c113fa77bfff9f0231077e2dc930010082814c43282860404893fffff0f8018020f003ffffe8f8018027c00c4139060ce4020b19204fa0a0c113019230610082c16d6620a0c113fa77bfff9f0231077e2dc930010082814c4328286]] [ pack [0xfe2219001bfc889e405bff94007f7ffe2219000000889e40400394004040ffff3fe403fe39c4481ff1ce200ffffffc00338a200300338a2000033fe7f20437ffa3f4d3ff461861ef4ebffffcd9fff3ff5872307c3d4308f0180a14001e1f04f7803cbcc24c04c054473cfff3ccf781f03ebfffa15fc0739],
pack [0xc01dde424c4004441930400609e800001dde424c4004441930400609e80000000ea9bfc01d77e0120008b3cb0ff0aa3ffeefddff0ffe2cc0bf96cff9ff07a37bfff7fff6f066363eb7e8fd67859f0e36f5b70207bfdc004f118cf96dafbf6ff9fffd3e0000000885cc73cffc300c781e03e049200064f004],
pack [0x1ff0199a6d19bff3321063bfc4b6dbfbf0199a6d1800333210620004b6d80800ff02a9bdbfdd75db6dfeebaebe0000aa3002eb9d40c002eb9d407dc3f87fd85c807a300000fbbe70004003029800000009003fc2c7c3d4008fe4430005ae1e9ffc87503f0020004b02740000030cc30001000bffff15bc233c],
pack [0xaa221ab0400000048100012ac00040aa221ab0400000048100012ac00040cffc142403fe2880001fe000000c00c50c3fd1022bf03fc0000bf00300000d860808000b2c00bd84fdf4800e142d810f349e0391c3803dfcff0e4471820afbffffdff513e33fb3ff30777ef7b44e338881403e0480500240401],
pack [0x1e00000000a2000000a688002900000000000000a2000000a688002900000000000000000000000000000000000ff0000000000000000000000000000000005c008030e0000066302003030298100000400599c0c0400000001008400d500000000000000000000c808800000000000001000000000040f405]]))); let yx := (inflate 11454 3012 (minus hi lo) (lookup2 3012 15 517 17 [ pack [0x4980],
pack [0x5624],
pack [0x69df],
pack [0x0],
pack [0x21ee],
pack [0x7dbf],
pack [0x3150],
pack [0x4cac]] [ pack [0x21a],
pack [0x15eef],
pack [0xd17],
pack [0x1f208],
pack [0x1ba63],
pack [0xb14f],
pack [0x8040],
pack [0x17fbe]] [ pack [0x54448a1bffff3f00b0b84e291ffffebe00d0b06006008bf7cbe807d1cc6580043fdf1ddf194be5f2fc7e1fffc03f0fb7ffe32c428ff9bf5f5d9fcdf400701b7cff7c658851fe9babd5b3f9bf7fffd608c900f8388278f8faa553bfdfc00041d700bc1e8ca58cb9ebfffffc403c3fa64df93e800601608ca58cb9ebf7fbfc403c3f924af93ffd76d574e20f0954ae20f00fffefff53bff6007ff217c06f81ec1ea0f4ee7e19b6ffe7fbfdbfc0a600008a3029b23dffe7a61fbfc7ff8763efffff7ffdff9fdf8fc4038dc6ffffc61fc67ffff00c9ffff821feef7a0024cfefeb033feeffaf81002975c1c618c00b1e2c600024c004800def7bdc00001befffffff,0x32f3f722247b41fc5c7a018094486038f908c1b60ffb1e80603ef76038f5097777ffff1200c01010002931cd1a80c06854080e054448a1bffff3f00b0b84e291ffffebe00d0b060060087b41fc5c7a018094486038f908c1b60ffb1e80603ef76038f5097777ffff1200c01010002931cd1a80c06854080e0],
pack [0x3404821bffff0900404589161fffee8c0020486001044972c13800203401c7c7e0c1004104c0fffffc7f5fd54000806129609e39fff1bdfeff8fc3f400080754895413c73ffe9bbfdff1f87f4dff060801000404aa78f8fa050397cbf1f87f0500402080208278e3f579763f07ffd6d9f8be8080206080208278e3f57ab63f07ffdb5afa3fff2c8140a00108140a0011fd87affcf1b7b7ffbfffe030efffefefbff7fdc9effb7fbcffffdf3f59f765f7df7ffdce7ff8e31fbe4b5df81f07bfff66cfe8665863f9707295db80f9e73f9f802febe7e027def2ec09bfe7332e18fccf2ec061fe5ee68e3e39e7fff0c5c31ffcdbbe7b7990c030d8af87e0c30ee6d7,0x3030222224390038542a00005ac820080d00a99201c50a80000a8220080d010437bfff1202010b122c09300d0a800008d4080203404821bffff0900404589161fffee8c0020486001044390038542a00005ac820080d00a99201c50a80000a8220080d010437bfff1202010b122c09300d0a800008d408020],
pack [0x34000216387509804845891603874c8d80284c6c014467cf9ff800303c13dfffcf1e049e04c1dfafd181f01e400180e5f3c09e39f7c6c9f4fb00030400481678be7813c73ef8753e9f600060087c285027000607bff30781a0d17ebf77fffe29004221824002700627d3ee3f0fdf5ff302e0808120c5024002700627d3ee3f0fdf5ff302e0fb2c141460030140a600300d87bffc5df7be007ff2080f7f81fc1ee0fcee7c19b67fa4fbfd9fc0a6089a8210a9b00c7fe0bafffff35d83e37fffffe6cdff967b9fc28c81acdb9fc61fc67fb9f01c9fe7f801f3fdbe403ccb3eef032f3ffbbf80a1301441c618c0072e1ca00300c1800663d4f5fb507807d72fe6ff,0x3030222224090033b42a00005aa3a0080d00aa9001850a8000028020080d00042e870e1302110b122c19000d0a800000940802034000216387509804845891603874c8d80284c6c01446090033b42a00005aa3a0080d00aa9001850a8000028020080d00042e870e1302110b122c19000d0a8000009408020],
pack [0x142906100004480000003800c000444800000040000003c78be800100c01c7c7cf1e049e004180000c7e0f9e400100a5f3c00e38f7d1b000018fc1f400401278be7801c71efa9a000031f83f4d7c0000010000008018f8fcfa7d3e9f71f87e0100000080000018e3e7d3ee3f0fc04099f8be8000004000000018e3e7d3ee3f0fc0411afa3e02093e9f71c3f3e9f71c3e0fffffff5ffffe003ff21fcf7f81fc0efcfcfc4a09b2fff7fbfdbf0000089a8a30a9b23dfffffffffe77fff49b97bffffffde80ffc13c68f0cffffe0f807061fc6279887f827e0fffecdfffc07ff0cf81fffc4319ffff965be0000c07c35f0c1ffe4bffc8ffefbbeff5ffffcfbdeffd7,0x202020090630142a0201301020080913809031810a80804380a00805120c22000090000000700189003d0a8020101c08020142906100004480000003800c00044480000004000000090630142a0201301020080913809031810a80804380a00805120c22000090000000700189003d0a8020101c08020]] [ pack [0x1f1296492fc925ff894b2497e492ffff87fcfcff9f9fe7ff9fe19fe01ffffff7805e000f7d800001b1ca8000007c03c01ffffffc000f4000000000000230004949],
pack [0x312964922c92447894b249164922303018000c000006001800180001ffffff7f001fc001e07f5affffff7fdaf83fbee00000003e1eac7f9ffffbf5ff9302c0000],
pack [0xed69b6d036da0076b4db681b6d00006000000000001800000600061ffffff7805f2c0f7d87f5ae4e3577fdabfc03c01ffffffc012f0000000000000200004949],
pack [0x1c0000000d0001b8000000068000dc007803030060601800601e601fe000000000012c007d800001b1ca800004000000000000000125c7f9fe0000000030000000],
pack [0x8000000000000000000000000000000000000000000000000000000000000000000]])); Veto.mk 11454 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x28723850a8723850bf,0x3fffffffffffffffc0,0x1feff7efd78dc7af40,0x8623040bf],[0x379dcfbf4000000000,0x0,0x0,0x3f],[0x3fffffffffffffffff,0x379dcfbf779dcfbf40,0x862304088623040bf,0x379dcfbf779dcfbf40],[0x23000379fffbf40,0x862304088623040bf,0x408000004080,0x3f],[0x967f3e18967f3e1bf,0x379dcfbf779dcfbf7f,0x3f,0x0],[0x86230408862304080,0x862304088623040bf,0x379dcfbf7fffffffff,0x86230408000000000],[0x1688040e5688040e7f,0x379dcfbf779dcfbf7f,0x28723850a872385080,0x3f]] [4, 5, 71]) (let caps := (lookup2 1744 7 308 14 [ pack [0x38],
pack [0x27],
pack [0x8],
pack [0x3f],
pack [0x8],
pack [0xc],
pack [0x42],
pack [0x8],
pack [0x4e],
pack [0x8]] [ pack [0x1155],
pack [0x245],
pack [0x1260],
pack [0x17fd],
pack [0x2],
pack [0x85b],
pack [0x4f],
pack [0x124a],
pack [0x3bd7],
pack [0x0]] [ pack [0xbbdef6078000bed7fb000eefeeb001e0003f5fef000ffeeaf0773b9103dff87c0f0001ebfdf8007fdd7e0ee447707bff0fc41dcee3dffbf81e0002fb5fec003bbfbac0078000fd7fbc003ffbabc1dcee440f7fe1f03c0007aff7e001ff75f83b911dc1effc3f10773b8f7feffffffe71fbfffff8ff1ffd5dffffd7c6204ffffedf1880a500ebe7fffa065fff55f187feed5f184403115607dc80120d26cedafe00061a41397cb72ae59000028003f34dc92ce0110025b57a010030cb806f07f76a4be00422005bc001040810420400a01f976708080000054fff],
pack [0x89c630078000eddf7c800f5efec801e000337dfc800cf7ef48747a3fefa938200f00006fdfe4001efdf90e8fff45f527047fbd1e8fb136201e0003b77df2003d7bfb20078000cdf7f20033dfbd21d1e8ffbea4e0803c0001bf7f90007bf7e43a3ffd17d49c11fef47a3ec4d89560a78006a1508000000fff60aa783ffffe0aa9e0fffffffffe7e0a07fff849fe0ffe139fe0ffffffff16002200120048d284400003a0a2420f83febfb000010003f04046834010002ffec000700070068307f12015f8040200420000020008200402401f826070080006048a28],
pack [0x4500003a900066117a0c9562e8a48ea8001845e60c96368964f43a198269002075800108dcb064c6d12c9e8667404d2004661d0e82710e20ea40019845e832558ba2923aa0006117983258da2593d0e86609a40081d600042372c1931b44b27a199d0134801198743a09c4388110b671fc1108b8ff1ff7fc10a357febfc9088cdffafeb5fcc36108fffe044d41ffa910cc1ffad7f3ff3400018a56a800c080500c770000000c832aac00291a5110034dc00420716927bc2024000540040304076a60e00c6276072b09001812023f980cc01767800e33b8d83e38]] [ pack [0x2a54132a7760265477c1f700152a09953bb0132a3be0fb803381e87aa6679f58676ce5d1d0e0],
pack [0xa14430a08880714882808a8050a21850444038a44140455fd9fdbf66fff7cd9c53313201d10],
pack [0x264c152600142a4c0014005413260a93000a1526000a002b42061184488820860891685fd2ef],
pack [0x800000000000000000000000000000000000000000000000003e0040110000021e7ec95882d1a]]); let marked := pack [0x70381100000000000000000000000000000e044700000000441c0e0000000000000000000000000000000000000000000000000001c0e044000000000000000000000000000038111c000000011070380000000100200000000000000000000022000220000088000880050002000002000008000080008000084400000000000000000000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1744 [caps.take 5,caps.drop 5] (inflate 1744 1336 (pack [0x7739cff87fff5328bffff1b1797ffe1fffdca2f3fff30f95bf8fc7eefe7fc7dff0ffff943e9fffe1f28ff1fbb8ffcff8fbbbe3f1fe7fcfffe1fffd4ca2ffffc6c5e5fff87fff728bcfffcc3e56fe3f1fbbf9ff1f7fc3fffe50fa7fff87ca3fc7eee3ff3fe3eeef8fc7f9ff3fea9fdf8e055fafc700e007fe9fd5f83ddff9fd57e0f77ffaffd5f9fd05ffa7f7ea0f79fd7ea0f7bbfffffdffff7ffff7ffbd7ffffffbfffffff77dd5da6ffffffffc0fbfbfff9ffefffbcfbfffffffbffffdfc0edffe7fffdfffbffffefff7effdffffffe07d9ffffffffffbf7df]) [ pack [0xfedbfbe9f3cdee5fdef7fbe9ffabdcbef7effffffdff9ffdfa7d5f72fbdf7fffffeffcffffffeff7ffbfcbf5fbcd32ff7ff4cdedf79b973effffffbff3ffd3376fde6e5ff7fffffdff9ffffffdfeffdffdffffdbffdfffffffdfffffffffffff7ffff7ffffeffffffffffe19cfb857ff827befff275f9e0139ffff3da2f82af29ff7dbdbedd09ff81c4cc853943304fffdfefafeffefcf774ed35bcf3d2e01ffef7cf900e412f7],
pack [0xfffffdfe5fbfdfe9b7fbffb66f7fbfddb9f7fffffffffffe9dbbfeff76ffbfffffffffffffffffffff7d3e7bbdfbffdeff7f3ff77bf7fefdffffffffffffbfcfbbefdffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffff6fdfafffffffffdf7f7ffffffffffffffffffffffff7fffffff3fffdefff7ff7ffb7fffffbffffffffff],
pack [0x83ff269eadffbdf6ebdd255e9bff7be75fbbcf369ffffc9f73efe5bbefe5fe7ce07ed3be3c70fdffe4d3d5bff7bedd7ba4abd37fef7cebf779e6d3ffff93ee7dfcb77dfcbfcf9c0fda77c78e1fbffcbb47d6adfbffed28efffff0472fe27f1d1b5fe7ae8fbff883957f1dde6fff6024030007f40e7e381a800000000220008881ff4bbd9100001fcfd9be91dc3b0e6ff815d6cd4bb863e256273188781a5b5fc0ef62ffffffc00],
pack [0x17fe9647eff3fbbfffee97cff5fd6efbfebff73d4fda724b27dffdef9d7ddfebe6fffff71cf0fffed2c8fdfe7f77fffdd2f9febfaddf7fd7fee7a9fb4e4964fbffbdf3afbbfd7cdffffee39e1fffdbffbfbfffdfff7f04e5fa6d9277fff7e9effffddfc43975e4fbdfe9dd99cfb1fbffcfffefff37dffa07f93edf7ddff7fff7fffffffefffff7f8008cc647bc7304bffff5dfe5c2a9fdae494b0a647c9a4ffffd87f9331b1ef7],
pack [0x3fe06ceeefeb6ff7f5e04cef7fd6efffebfcf240ffaf80733ffe5bbffe5fe49e07fd7e43cf0ffffc0d9dddfd6dfefebc099deffaddfffd7f9e481ff5f00e67ffcb77ffcbfc93c0ffafc879e1ffff8ba1596addbff6d04e5f86d0472fc27e005b5fc9ac43975883957e1ddfffffffffffffffffffff7ffffffffffffffbefdfffffffffff3fdbfffffffffefffbfffffffffffffffffffffffffeffccefffdffffffffffffffff],
pack [0xfc01f9f95309c70190e1fbb14e238d0c81c030c0f0258ffcdc311e34321e01801f812c40c30f02013f3f2a6138e0321c3f7629c471a1903806181e04b1ff9b8623c68643c03003f025881861e04027dffe9f82b5525fffffffdf7ffffffffe7e09ffc13f3e423f3e67ffffffffffffffffffffffffffffffffffffffffffff7fffffffffbfffffffff7ffffbffffffffffffefffffffffffffbdffffff7ffbffffffffcce4f3ff],
pack [0x6bfe4ffffefeb6ff7f5e4cffffd7f77fffddcfef2ffff927fffebfddfffeee5ff97fffedffffffffc9ffffdfd6dfefebc99ffffafeeffffbb9fde5ffff24ffffd7fbbfffddcbff2ffffdbffffffff8fe15fffffffffff7f7f97ffdfbfcbffe05fffcbff7fdfffbfdfffffff8008559e7ffffe21f38fd7ffffffffef7d5fffc73ff0eb43cafffff9bffffffffbdefff3effa403a14039c08bfdefff7f77da6ffbfd01df331befff],
pack [0xfedbfbb9b3cded57c8f5fb799fabd9ae47eb7dfffdff9ff9ee7d5f66b91f5bffbfeffcfff7dfeff7ff773679bdbaf91ebf6f33f57b75c8fd6fbfffbff3ff3dcfabedd723eb7ff7fdff9ffefbfdfeff05fbe17f6fff82fff9ff82fffcffcfffff7ffff7ffffeffffffffffe17fffbaf9f826b9fffcf5f9e513fffffbe6b07df8d7eff6fff5c2761ffff77feebffff79fb777fdf7ffff9fffe9b1daed44edb5fdffbefba8fb81fff],
pack [0xfffffd775f23dba997ebfeb76e47b75cb9d7fffffffffff6ddb23edd72febfffffffffffffffffffffaeebe47b6532fd7fd6edc8f6ab973afffffffffffedbb647daae5fd7ffffffffffffffffffffff8effffb5f3fff1effbfff8f7fefffbfffffffff1fbfff1fbfffbffe7ff7ea4487fff9fffffdfffffffffffffdff7f7fff7ffdd66f3ffffffe2ac17e67e7fff0aeda2b2aa447fc053fe94e7b8ce7fb37ff7df75f847f3ff],
pack [0xffffcefffdff7dfeffbff5fffbfefbf7ff7fffffffdfffefffdffbefdffbfffffffefffffffffdfef9dfffbfefbfdff7febfff7fdf7effeffffffffbfffdfffbff7dfbff7fffffffdfffffffffbfdffffbffff6fffffffffffffffffffffffe3fffc7fffffffffffffffdc1ffffbff3ffff5fdffd927fffffff1ffffbef93d77eabb6ffff3fdbfe7ff6ffffbfffffffffefffd7fffdfd7fffffefffbbf7ffaaaed38d9cce4f3ff],
pack [0x69b7fffffee37bff4bbffffffdc6f7fa5f7fffffffd877ffffee3bdfe97bfffffffec3bffffffdfeffffffdc6f7fe977ffffffb8deff4beffffffffb0efffffdc77bfd2f7fffffffd877ffffffbfdfff8f7ffffc00fff10e007ff887003801e3fe003ff1c3bff1c3b80001ffff7ffd6afffffdfff8a07ffffffff1fffdbff7ff6577dbe7edeffe1ffff73ffe7fcffbd5bee3fcdebdfffffdbffff7ffb3fffe55f3fe26ffffffff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1744 70 (marked) [ pack [0x3f04203f04203fd7e7],
pack [0x3fffffffffffffffff],
pack [0x2997a7],
pack [0x144000]]),(inflate 1744 70 (marked) [ pack [0x3dd7a4],
pack [0x0],
pack [0x3ffffffffffffffffc],
pack [0x3]])] (inflate 1744 70 (marked) [ pack [0x3fffffffffffc22858],
pack [0x3fffffffffffc22858],
pack [0x0],
pack [0x420fc0420fc00808],
pack [0x0],
pack [0x701c00701c0000000],
pack [0x38bc3038bc30022050],
pack [0x144000],
pack [0x300],
pack [0x3dd4a7],
pack [0x3dd7a7],
pack [0x2997a7]]))),
(let baseCode := [ pack [0x4dddb775b7235b62ddb1f5abe59d0dc9bb645b62db2de534364dddb775b5235b62eb6ae6b662de5b4b6d8aa5bbef1b9d7309474c5f6d65bb76dacb796e986a55f1991b87dbc491b0fb4b696eddbadbd1addb1f5abe332370fb696f1246c3ed2da5bb76eb6b46badab9adacb76e3eb776c533d89a6355ef67b14d8a69d62b4e99151d3ac569d3ac569ed322a3a758ad3dd3756c16c1762dc8525a6866a42ae6a84c455342457957cc96d82db4e299a96d16ee6cd3a6b4bb4d6290c58398b70b70b78574ea84e52bd2ea17257f2bd8c4c4bfe39a9ab6da5eeedcd334dacd226744d614f3542622b8ea1325f95ec626256c64cabf68d35a6b14862c1e9d52c3954b,0xb2d66db6174585d17f3efbb45becb51a2bce68fcbb74e1a96d468adefcefaddb6ca2ba936e9c352ded5f37ceef6a345785b45a8d15f65d6b65b2d7976cb65ae2ed714d714da956db098ddb595665b255ab965bae59d4d71755c5d5bc5b797e75576e3eb6f29a1b26df9d55ec59edbdf9df5bbbb71f5b7babc76e7efceaaf16d0bf3aab68a2b8915d3153dd96cb5a5daf3bae29b2d96b8bb6255b6c26376d255996c956ae596eb96753579dd714d96cb5a5db2d96bcbb691090d64aede546c7592bb745b22d98b6d597066a36fbc6e76daa8e0ca8ddb76eddb7c5b62db6bcb76de5f7db9eedb76eddb6eddbb76edb2edd16e986a55f2ce86e4ddb62db2de53436,0x1389d2aadf7c6e7b59b6b98b6cb59b6d85d161745fcfbeed16fb2d468af39a3f2edd386a5b51a2b7bf3beb76db28aea4dba70d4b7b57cdf3bbda8d15e16d16a3457d975ad96cb5e5db2d96b8bb5c535c537a5dbecb6bf6f65dd96e97eee5b6eb977535c5d571756f16de5f9d55db8fadbca686c9b7e7557b167b6f7e77d6eeedc7d6deeaf1db9fbf3aabc5b42fceaada28ae24574c54f765b2d6976bceeb8a6cb65ae2edc976fb2dafdbc97765ba5fbb96dbae5dd4d5e775c5365b2d6976cb65af2edac4b4bdd2fb7b53f3f74beda5d169745dc5d5adeb8ee265ba8b6cb59b6b58dc5eb576fbe373dacdb6db28aea4d751752dac4e274aab7df1b9ed66dae62d,0x5e5b4b796cb65b4b65b4b69745a5d1771756b7ae3b8996ea2db2d66dad63717ad5dbef8dcf6b36db6ca2ba935d45d4b6b],
pack [0xffffffe3025a3efbf3dd6f6ecf39df9fffdb7efbf6bf6f777effffffe3025a3efbc604547dfbf57eaf38d1d4feb6bef5cae3ababb7fad7fffff5afd5f9eeb7b74632be3dfe99abe7beefddfffff3831d3f3dd6f6e8c657c7bfd5fa66af9efbbf77ffffce0c74f383353f5afcfbadedffb6fefeffff7fdeddedff6ff367727f36b8ee6c6e47e64ae0efe6d71dcd8dc8ff7f7ffadfadfdbf6ef7fbcf7cf3bcbccee57779f7fe7bf7e9fcf5bff984d3adf95fffca9eb4e6ff9a43198917f6fdefdefd77b78cee49ceef33ba7fbe7fca5656efcefb33fff77fffff9bf6fff9bbfdf7f5dede6772bbb3b3ba7ffbfe52b2b7694e9fbfcdd7fcd218cc48bf3094b10267,0x6bfdeafddfdf77f7cebbbfeb7ebafee9de5eceb5efcfbadeffba76b5aadf6b7ac51a7fa6f9f75bdf2c6eaf5bbbfdd3bd37eb7f74ef5d7f5fd7ebf95ffafd7f1bff8dbf9dff35dd959b5dfe35dcd7e774e76d359db37b7ddfdf77f7eb7eb5fdd3bcfbadef97b3ad7bff74ef3aeefd6b55bed6fe7dd6f7cae3ababb7fba77adfa6fee9dac51a7fa6f1ab9dff5fafe57ff1b7f3bfebf5fc6ffcd776566d77f8d7735f9dd39db4d676cdedf8dbf8dbf5fafe57febf5fcaffd4e9ad5ceeff53a6b573bbfdb7edbf7efd9f27dfcfffadafbd7f6fafbfbffffffffffd77ebbce31a9ffad7bce357fffffffffffffffffff6bff6df9eeb7b7679cefcfffefbf6bf6f777e,0x5ee6b5ddf5bafbdff7abe56fdaff7abf77f7ddfdf3aeeffadfaebfba7797b3ad7bf3eeb7bfee9dad6ab7dadeb1469fe9be7dd6f7cb1babd6eeff74ef4dfadfdd3bd75fd7f5fafe57febf5fc6ffe36fe77fcd776566d77f8d7735f9dd39db4d676cdedf77f7ddfdfadfad7f74ef3eeb7be5eceb5effdd3bcebbbf5ad56fb5bf9f75bdf2b8eaeaedfee9deb7e9bfba76b1469fe9bc6ae77fd7ebf95ffc6dfceffafd7f1bff35dd959b5dfe35dcd7e774e76d359db37b7e36fe36fd7ebf95ffafd7f2bff53a6b573bbfd4e9ad5ceeff77f7ddfdf3b7f36b5d6dfebbe76fdaff7abecaf735aeefadd7deffbd5eb1469fe9bcedfcdf657b9ad777d6ebef7fdeaf95bf,0x757eafd5fafd7eafd7eefddfdf77f7cedfcdad75b7faef9dbf6bfdeafb2bdcd6bbbeb75f7bfef57ac51a7fa6f3b7f37d9],
pack [0x18c89238db8188c040812118b2ce1b63191008c0460452986d18c89238db8188c071b7431120440881a2ec829892363306550a9893224091224481102040908c5adc36ccc8aac36998c11824489c6d60c40812118b5b86d9991022ab0da6630460912271b5831c6dd0c44810202421222258b04d4665da4c88d446bc7a5f9bc42e278f4bf37870bb247885c4f1e97e68562c230230300430a88d14139a07c170ba98cc8513f40ff623c6049e3f8cdba3024519a61d6919e3f7d37fcec41081081240d8370bb671719c2d88ddc4f7a9ab17b0b1dc12460c444a3663b062c13082490360b85d4c5c1c2d887627bd4d58b7b1645e1b8e0f1fbe9bfe77c7ffe6ffdd,0x606ccab1021440850428918808981a208825109221020242268823013004025c16c1120a604048441aa42d389934411140880d10444c085b00804d022010098044c894d8d46031b5373b889031c08e0ed124950494125102144085880890344110202422094424884d104410a24602600804b810121106550a989268822202281a208c16c1120a42c2a48c0201340899129b1a804026011180c6d4dcee2240c702383b4492541250494c894c8940201340880402681112436331c1c4490d8cc70711008804481072da153892248d8ce419542a624c922448910088068bc8532240d16d0a64922448924489122446044402040908c59670db18c8c0460452986d,0xa8020c044490d8c9b32a8301181b32ac40851021410a246202260688220944248840809089a208c04c01009705b044829810121106a90b4e264d10445022034411130216c0201340880402601132253635180c6d4dcee2240c702383b4492541250494408510216202240d104408090882510922134411042891809802012e040484419542a6249a2088808a06882305b0448290b0a92300804d022644a6c6a0100980446031b5373b889031c08e0ed1249504941253225322500804d02201009a044490d8cc707112436331c1c46085182140808130120048098101181b32a825401060222486c64d995705b044829020204c12a008301112436326ccaa0c04,0x4408811020100881008c1182146085020204c0480120260404606ccaa09500418088921b1936655c16c1120a408081304],
pack [0xc6c8923cddf1c83047789cd87df780f8d90e083041043dee03c6c8923cddf1c83079bba390d0420841c33f63186d018b1dbec4766b21a0912243410823bc4e6c3def01e2c877701c58010024489e6ef8e47789cd87bde03c590821ddc071600400912279bbe39e6ee8e43411df139b2201104c08b019a1328004003c1c0dc3c307978381b878bc1f947860f2f0703708081321821831045c1e6e1a239907f1bc1fcecd60cbff6fdf9bc3049e330c802082440479039f99e1b8e066e0801141141320fe3bc1ff3df9af07e6ffa9fdfdfddfb800ef92400c444801804e437021604c83f8de0fe77e2f07e6fd4fefefeefefdfb7e0001cf0dc7033707c66300d981,0x10420530820420811b0651860864119368fbfc4f9d1df139a464dbc6dc658d9f1bf1943d63be273477db10e6652326d0e08608c9b432082300804c82201009b044d044c00418104a00818868102080050eda6a3b6bed90820420818608682326d1df139a3eff13e748c9b46c19478db8cb1b38ef89cd1dbec4766a464da1821c11936f1bf1943d4770728c020132089a089800804026c110604128020621a0408200143b69a8edafb64d044d044020132088040264110db0189000c436c062400310e087043411edfd88f66a1b4062e476fb11d9ac92244890e087070cf46321a0e19e8c649224489244891224410443823bc4e6c3efbc07c6c83041043dee03,0xf7cd7bbb436c062908148ec10410814c2081082046c1946182190464da3eff13e7477c4e691936f1b7196367c6fc650f58ef89cd1df6c4399948c9b4382182326d0c8208c02013208804026c11341130010604128020621a0408200143b69a8edafb642081082061821a08c9b477c4e68fbfc4f9d2326d1b0651e36e32c6ce3be273476fb11d9a91936860870464dbc6fc650f51dc1ca300804c8226822600201009b04418104a00818868102080050eda6a3b6bed93411341100804c82201009904436c062400310db0189000c400810020476086bc6fc650f58ec104108148ffbe6bddda1b60314840a7c6fc650f51d821ac7fdf35eeed0db018a420523b04,0x4208410820100841008010020400811d821af1bf1943d63b0410420523fef9af77686d80c521029f1bf1943d476086b1f]]; let ends := pivots (width 6531) 15 baseCode; let startsPilot := (width 6531) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 6531 startsPilot (fun x => ([ pack [0x1fffefef7f7effb7fdffeffbff9ffdffeffffbbfefef7f7effb7fdffeffbff9ffdffeffffbbf6fff77fffffef7fdf7ffb7ff6ffddffee7fc0a013fcce51e7fcb1a],
pack [0x1fe1e94f540655b34dffef81378cbdffeffffba1e94f540655b34dffef81378cbdffeffffbbe6fff77fffffaf7f5f7ff97fd6ff5dffdafffbf217c97e51cd7cb02],
pack [0x9fe46e42b7eaf94b1ffab012788ad4feb35fa9e46e42b7eaf94b1ffab012788ad4feb35fa8f6fbb77e9fff6f5d4f27db77b6ee4dabaa7fd97014b88e01e31c01a],
pack [0x167e26a83b0651a24d5eeb7adf9351ffab5f49be26a83b0651a24d5eeb7adf9351ffab5f49b100e401ffe82a727d75da21c52d5d5dd56f5735213f48a416f80b1a],
pack [0x4008000201a001fe4100038025e7c11fe8804008000201a001fe4100038025e7c11fe8800000000000000000000000000000000368999f2147df65163ecb18],
pack [0x1fffafe77f7cfe17fd55affbfc1fd95d2ff5533fafe77f7cfe17fd55affbfc1fd95d2ff55321470e36deddd48509050337ff6ffddffec8eeaa2074d7450acfc800],
pack [0x1f81c90b4478aa25b1f545fac8176df545fff321c90b4478aa25b1f545fac8176df545fff33e2b515400028c02a882a792ae0398872d088a2d0030138008c10000],
pack [0x1cbfafe77f7cfe17fc442efbfc1fd4412e84533fafe77f7cfe17fc442efbfc1fd4412e84533f6cff6337377ef7fdf7fca41240290047e733b5217b132412aa4910],
pack [0x1fafe77f7afe97fc00007bfa9fd8000000001fafe77f7afe97fc00007bfa9fd8000000001d2f0637cfccdc7008f00037f2200840036013b2204057a10ce48a10],
pack [0x1e46a82b7cab24b0002cfacd1368002c80133e46a82b7cab24b0002cfacd1368002c80132347f941f1f32687dd07d7a00f4fed9fcc48001d2144c745021f0300],
pack [0x1fe029044402501241ba4701220895a6c71ba88029044402501241ba4701220895a6c71ba88228f8023e3fc217c417c011f123e447c30813aa0037c4c404f7c810],
pack [0x341c04b100005a10caa4080118420a2c08aa881c04b100005a10caa4080118420a2c08aa89c400774000038e031e03f860c4c1198380000000000100018080000]][x]?).getD 0) (groupPaths 6 (width 6531) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xfffffff8aff3ffeefe438c4839cfffbbf8cf8c503843fffff110710739fff77fe7ffddff0720411ca7f3ff9ffbff7ffffffffffff11c1c413fffcfffbbfe0e40988f3ffeefffffcffdffbff9fffffffffffbff7ff3ff9fffffff000040100f0010000404295950214a6a8000007808002000040000005001e10000010000200000028000000c00029566af00400400f01000010000002103c200000100000021000003001ffff0dfefc7fc0034dc6c3059071b6f163e7e182c838fbf8ffff5ffbfffeffff8ffffe2000bfd19d10003bb4df6f0dfffffb7fffc7dffff8e012401758ffeffb83fdbf6fdfffdffff1f7fffc6009800c05800f5b65ead86aed6dab0,0x3ffffc57f9fff77f21c6241ce7ffddfc67c6281c21fffff88838839cfffbbff3ffeeff8390208e53f9ffcffdffbffffffffffff88e0e209fffe7ffddff07204c479fff77ffffe7feffdffcfffffffffffdffbff9ffcf]; let hi := pack [0x3000c001000b033a682300040030033a702b0000006878cd0460008801800200078ce1681400c006004008000000000000681e334400030004400f19c2340c001000000300200400600000000000400800c0060000000f3e78fede07fe7bef8f8d6a483c6b58415aafc87f6f3c79ff9e5ffffedfe1efbcf9e3cffcf2fffff6ffffffb7ffd6a9100ff9e78f70fede7fe7bf7ffdfdc3df79ffe7bf7ffdfdffffddfe0000700001803ddd1239203a211649202c924014108b24900000800000000000400001df814046646fff884b2192020000040000000000001fcd2408a70010047c02409020000000000000001f361212ba0a1004980402011290102,0x180060008005819d341180020018019d3815800000343c668230004400c0010003c670b40a006003002004000000000000340f19a20001800220078ce11a0600080000018010020030000000000020040060030]; let ij := (mergePlanes (inflate 2734 1561 (minus lo hi) (lookup2 1561 7 221 10 [ pack [0x42],
pack [0x4a],
pack [0x35],
pack [0x7f],
pack [0x4d],
pack [0x27],
pack [0x1],
pack [0x7e]] [ pack [0x5c],
pack [0x36],
pack [0x181],
pack [0x3ff],
pack [0x2ad],
pack [0x2ac],
pack [0x22c],
pack [0x53]] [ pack [0xafbbe4000640172e003200902effb37d8e0112410204809c5c83bf77e4010007ff5fffffbc766e08124871d040901366eefc80201df81ffd7fff900403bf77fe0781e4000640172e003200902effb37d8e0112410204809c5c83bf77e4010007ff5fffffbc766e08124871d040901366eefc80201df81ffd7fff900403bf77fe0780fcffbfff5f4ffff7efcfffffffffe33580003290000213afbdfffebefccffff7ff790000f2fdff20201b77ebf9cdf2ffdffffffd8bffffffffffffff1000004000],
pack [0x1fffe1000003880000001c4400000000000000000000071000207dffbfbfefe02fff089600000000000000000000e20001f7f7fdffef80bffc225effbffdffbea02801000003880000001c4400000000000000000000071000207dffbfbfefe02fff089600000000000000000000e20001f7f7fdffef80bffc225effbffdffbea028103004000a0b0000810309618495ee335ffffc00ffffffd5ffdf7fbfffffdfffe5f7ffffffd2fff68323dbbf5e9c0e2b89fffffff8bffefefff7fbf7b3522a2d22a],
pack [0x157dc0bca4ec6387048320a80600177e2b05336d3120c82a500044088080a02007fa0000045aefc5a36da140241905666d1010140620001fe800020280c40880000000bca4ec6387048320a80600177e2b05336d3120c82a500044088080a02007fa0000045aefc5a36da140241905666d1010140620001fe800020280c408800000084ffbfe1414ffe1060c0000800001bff8000329000026baffff7fbfffffdfffe1f790000f20ffea2a99c885427bdffc89ffffffd8bffefefff7fbfffdadd5d6dd5]] [ pack [0x1637ebdebbffb80017f36f3fec28286c1789417854cc],
pack [0x1bd8007fbf0000601ffffef2013d60112e87280000000],
pack [0x4048100004004600000007101229d6e817896e8ea888],
pack [0x20000000800000000000000000003]])) (inflate 2734 819 (minus hi lo) (lookup2 819 15 113 25 [ pack [0x116e],
pack [0x2f8b],
pack [0x88d],
pack [0x5070],
pack [0x7820],
pack [0x7ba0],
pack [0x145f],
pack [0x6fff]] [ pack [0x12250a1],
pack [0x1a8708b],
pack [0x9c448a],
pack [0xa60],
pack [0x797a9b],
pack [0x7588e3],
pack [0x6e0c04],
pack [0x182f7fd]] [ pack [0x5ec2608067803c7912cfc03fedc06677b0982019e00f1e44b3f00ffb70199a40de757ff57980d7e7e4e9400024025ab623f120020094096ac08f8cb623f160c9ed97fd0000006b5bfffa00220035ac7ff96fffe2f87f494d70ebc1ff76fe9ff8ef203fe5a1f7e],
pack [0x3eb121e6c5403c46c30ee01f1241e78fac4879b1500f11b0c3b807c49079e18d0001849ff0842e78e00400023e027e81dd85000048f8099207760487dd9104360038b0000a40ffe0eec00005207a7077638fbb22ffff4ebff0f8c1cab2ffdffbe7003fffaff7e],
pack [0x2403c8068800380160c4000005e6600900f201a2000e00583100000179984212003800a908306582410800a66003ff823ebc005099800ffe08fb7fe23fd8302003942002800fffc11b40044007ffe08dbfc46fbe7ffffffa0f3cfca92ffcfe0e6803f27f3fff],
pack [0x42400284a4804042700e402100c1e7909000a1292010109c039008403079e67200000007f9c804002419000440001fce019500039100007f380645c8018178000000bc0010001f4700880038000fa38045100202ffff480d7f93c1ca003e8fe7e6003f3faff7e]] [ pack [0x2709dc11102affb6701417c4496f],
pack [0x2208802ee854e4b77fec34844690],
pack [0x45917c2aac7f0021700034bf7800],
pack [0x4591601110542490702be80082c1],
pack [0x44401c06980000000882c]]))); let yx := (inflate 2734 819 (minus hi lo) (lookup2 819 15 85 17 [ pack [0x1d48],
pack [0x70a0],
pack [0x1fdf],
pack [0x0],
pack [0x749c],
pack [0x7e8d],
pack [0x233a],
pack [0x5d62]] [ pack [0x832],
pack [0x17fbc],
pack [0x1a475],
pack [0x902],
pack [0x4c41],
pack [0x198d1],
pack [0x1927],
pack [0x1e7f6]] [ pack [0x42403e84e48043c2760e402109de6610900fa1392010f09d83900842779982d740650325694b12583fe9019624025a363e7f80ca98900968d8f9fe36227dfb080019fc0010007fbb1f380038003fdd8f9eec44fbfffffffffffffffffeffdfffeee03ffffffff],
pack [0x3c3fdc049876bf824810825e1b0e008f0ff701261dafe09204209786c380210121ee849804073838dbe487ba8a1ca031e26bc7dc0a287280c089b6303e6f873412494018807214f8f1f07100390a7c08fbe07fdffffebeb28f0b0e00bffb701f7fffc0f87daf9],
pack [0x1c024000000dbc0000e006de0001914700900000036f00003801b7800064500000640000129014991be2019000000000000100c82000000000000400000100020cab42066809940000040cc404ca00000000001bfffffffffffffffffffffffffffffffffffff],
pack [0x400000000100000000000000000000100000000040004a56066832a908314181bf0819a420265c81d8fc0cd0908099720763fc8018d830a00294200280094440ec40044004a22076110031bf87e0c000f0f30ffdfea20077bffc0382cad1]] [ pack [0x1003f0ffe80efdfa036],
pack [0x7f00000180fba1e6afff],
pack [0x1ff007fd1808491191009],
pack [0x111802001045e1f96c9],
pack [0x4000]])); Veto.mk 2734 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x7fe7,0x3fffff,0x61e7,0x3f8018],[0x3f9ff8,0x6007,0x0,0x3fffff],[0x3f8018,0x3f1e00,0x9e18,0x3f61e7],[0xe01f,0x9ff8,0x0,0x3fffff],[0x7fe7,0x7fe7,0x3f0000,0x3fffff],[0x3f0000,0x78018,0x3fffff,0x7fe7],[0x170000,0x3861e7,0xfe1ff,0x9e18]] [5, 37, 45, 69]) (Trim.mk 332 [[ pack [0x89048490424908444824248212484200000000000000000000000a686319860105902b02008944530a8],
pack [0x303918038c10318981c8c01c60818c556d5d7fd6af6abedb6edff7fffffdffeffd3df7fceffeffa3f3f],
pack [0x8b44a5b452cb4a545a252da2965a5280000000000000000000011c60841808100ac20001100000180c0],
pack [0xbb7dbdb7dedb7bdddbededbef6dbded56d5d7fd6af6abedb6edffffffffdfffffffffffffffffffbfff],
pack [0x89048490424908444824248212484200000000000000000000000000000000000000000000000000000]],[ pack [0x89048490424908444824248212484200028200200010004000000060003b002800058800cc00000512a],
pack [0x64a3524a2934a523251a925149a5293fd979e01df9cfe7b6dbb6418f39c1f3840138540022000003e3d],
pack [0x8b44a5b452cb4a545a252da2965a5280000000000000000000000060001800000200000000000000000],
pack [0xefe7f7fe7bffef777f3fbff3dfff7bbfdbfbe03df9dfe7f6dbb641ef39fbf3ac033ddc00ee000007f3f],
pack [0x89048490424908444824248212484200000000000000000000000000000000000000000000000000000]]] (inflate 332 262 (pack [0x74bb5a4bad34b5aba5dad25d69a5ad7ffffffffffffffffffffee39f7be7f7fff57fffffffffffeff7f]) [ pack [0x3f597dfff5fd5ff7d65ab627c0bfc1b4fced2e7fddaeed264],
pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffff0a782003a07e01829a7c9c0008c03000444be226f9be0000],
pack [0x3ffffffffffffffffcffeffffce06b81dffe54c17cbfbc9cff2d6fff72bd376949],
pack [0x3ffffffffffffffffc0a68a200a06a01829a549ffffffffff7fefbefffffffffff],
pack [0x3f583c0ab5f95fe7c01a37fab74ab7fffffffbffff7fddfff],
pack [0x3ffffffffffffffffc0e7ffffeffef7fa3ffdfbd83f403cd3f3fe69f7084216dff],
pack [0x210020007f1941f551f90fe7d65ab62ffc3fffe81ff2f7fd7ff357ffe],
pack [0x840080010000000000e6be0eae06f019e9e5c83ffff7ffcffff94557ab5ffffff],
pack [0x3ffffffffffffffffffbfc3fd7bfbbfee3fbf7ffffffffefc7fafaaff90a42dfff],
pack [0x3fffffffffffffffffffbfff3fffdfff7fefbf7fffffffdbfff9fdbccf77ddffff],
pack [0x3ffffffffffffffffff5d7dffd5ff4fffd75ebffff757f6bff999d54cf6bdadefa],
pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x596e2e97174b2dc5d2e2e97974bcba5e5d2f2e965b4ba5a5d2d2e96974b2dc5d2e2e965b8ba5c5d2f2e97974bcba5e5d2cb6974b4ba5a5d2d2e9a9367a93674d9caf777b14e32223d53d53d8a719111f54feaaea954691fff94687ed332f],
pack [0x75f9bfbcdfdebf37f79bfbd5fdeafef57f7abfbd7eafef57f7abfbd5fdebf37f79bfbd7e6fef37f7abfbd5fdeafef57f7afd5fdeafef57f7abfbdbcbbdbdbff6ffbdddfedbf6d79df7ff6ff6dfb6bcefdfff6debdddebbfffb9b2fe64d9f],
pack [0x40200410020804008200411020881044082204100881044082204110208040082004100801040082204110208810440820110208810440822041e2ec9e2fcdbf3636e6d8897885c4c35c25c44bc42e270d7f8677b9f776fffeff9dfbff77],
pack [0x402304118208046082304108208410420821041008410420821041082080460823041008c1046082104108208410420820108208410420821041e07e5e06e11b84033318047860f2c01c11c023c30797007f8660000600fff8cdc1e36607],
pack [0x402004100208040082004100208010400820041008010400820041002080400820041008010400820041002080104008201002080104008200410000100001000400001800400000c01c01c002000007007c0060000600fff80001e00007]]; let ends := pivots (width 751) 31 baseCode; let startsPilot := (width 751) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 751 startsPilot (fun x => ([ pack [0x3fffffffffffffe69321500088],
pack [0x3ffffffffffffff69321400008],
pack [0x3b1bf587637ebe69321100088],
pack [0x3c4eb8df89d71b708021500088],
pack [0x160300500080],
pack [0x3fffffffffffff969320400000],
pack [0x3dbe4727b7c8e4160300000000],
pack [0x3f1f8f87e3f1fe01001000000],
pack [0x3e4f47a7c9e8f4000000000000],
pack [0x100000400000],
pack [0x1efff7fbdffeff000000400000],
pack [0x3b7d7ebf6fafd7100000400000],
pack [0x25828944b05128000000000000]][x]?).getD 0) (groupPaths 5 (width 751) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x676867e8ed1bf4efbff14fffdff8feabf4cda1d9a1]; let hi := pack [0x14901490921384ea610f40002007000004bb5fb75f]; Veto.mk 168 [(inflate 168 109 (lo) [ pack [0x1bfb77d1e10001ffcbcefffef6df],
pack [0x4048800009084004bce00000820],
pack [0x1fff7fd1c16f79ffb431fffe5756],
pack [0x1bfbf7d1fffffffffffffffffefe]]),(inflate 168 109 (lo) [ pack [0x400882ebfffffe010100d33ffff],
pack [0x404082e1f6f7bfffffff0335656],
pack [0x1bfbf7f760908400000002b2a9a9],
pack [0x1fffffd1ffffffffffffff81ffff]]),(inflate 168 27 (hi &&& lo) [ pack [0x0],
pack [0x7ffc3ff],
pack [0x1014066],
pack [0x3c00]]),(inflate 168 27 (hi &&& lo) [ pack [0x7fbff66],
pack [0x1043c42],
pack [0x6fbff00],
pack [0x6ffc324]])] (minus hi lo) [[0xffff,0xffff,0xffffff,0x7fff0000],[0xc000000,0x7fffffff,0x0,0x7fffffff],[0x7fff0000,0x0,0xf0000,0x7fffffff],[0x73ffffff,0x7f00ffff,0xf00000,0x7fffffff],[0xff0000,0xff0000,0x7f00ffff,0x7fffffff],[0x7f00ffff,0x0,0x7f00ffff,0x7fffffff],[0xffffff,0x7fff0000,0x7fff0000,0xffff]] [13, 15, 67, 69, 99]) (Trim.mk 28 [[ pack [0x11de811],
pack [0x95d8a41],
pack [0xee27ffe],
pack [0xfffffff],
pack [0x0]],[ pack [0x400],
pack [0x400],
pack [0x0],
pack [0x400],
pack [0x0]]] (inflate 28 21 (pack [0x7bfd5af]) [ pack [0x1929c],
pack [0x1fffff],
pack [0x8200],
pack [0x1c48da],
pack [0x1fffff],
pack [0x1fffbf],
pack [0x1e6d7b],
pack [0x337e7],
pack [0x1fffff],
pack [0x1fffff],
pack [0x1fffff],
pack [0x1fffff],
pack [0x1913ff],
pack [0x1fffff]]) [[],[]] [])),
(let baseCode := [ pack [0x1a7f4ffdd53d3f3aa5f],
pack [0x1dfffffff6fffffaf7f],
pack [0x14bed7fcc25b5d9deef],
pack [0x123e07fcc1181d9800f],
pack [0x103e07fcc0181c1800f]]; let ends := pivots (width 73) 31 baseCode; let startsPilot := (width 73) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 73 startsPilot (fun x => ([ pack [0x8400a50],
pack [0x8402a50],
pack [0x8400a40],
pack [0x402250],
pack [0x2800],
pack [0x8002a10],
pack [0x2810],
pack [0x8400040],
pack [0x2000],
pack [0x2000],
pack [0x10],
pack [0x2010],
pack [0x2010],
pack [0x0]][x]?).getD 0) (groupPaths 4 (width 73) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x1e7fe7]; let hi := pack [0x24058]; Veto.mk 21 [(inflate 21 17 (lo) [ pack [0x3000],
pack [0x1dfff],
pack [0x1dfef],
pack [0x1efff]]),(inflate 21 17 (lo) [ pack [0x1cfe3],
pack [0x1d013],
pack [0x3ffb],
pack [0x1fff8]]),(inflate 21 3 (hi &&& lo) [ pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0]]),(inflate 21 3 (hi &&& lo) [ pack [0x1],
pack [0x5],
pack [0x5],
pack [0x4]])] (minus hi lo) [[0x0,0x0,0x0,0x3],[0x3,0x3,0x0,0x3],[0x3,0x0,0x0,0x3],[0x0,0x0,0x3,0x3],[0x3,0x0,0x3,0x3],[0x0,0x3,0x3,0x3],[0x0,0x3,0x0,0x3]] [67, 99]) (Trim.mk 2 [[ pack [0x3],
pack [0x0],
pack [0x3],
pack [0x3],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x0],
pack [0x3],
pack [0x0],
pack [0x2],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x1],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3]] [[],[]] [])),
(let baseCode := [ pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3]]; let ends := pivots (width 2) 31 baseCode; let startsPilot := (width 2) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 2 2 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 2) startsPilot baseCode [15, 16, 17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H7
namespace LaneCover.Pivot.Shores.H7
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 58 60) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H7

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 15569256448 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 16106127360 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 58 60) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H7.gone occ
