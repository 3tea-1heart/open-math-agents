import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
namespace LaneCover.Pivot.Shores.H19
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0xae391d554eb94e5d51d54ac],
pack [0xe291486724124491d4864cb],
pack [0xe69349652492649994966ce],
pack [0x996cb698db6d9b660b69930]]; let ends := pivots (width 92) 15 baseCode; let startsPilot := (width 92) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 92 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 92) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x43b04a6c000002041d8fcdb]; let hi := pack [0x3841b690258087262230124]; Veto.mk 91 [(inflate 91 32 (lo) [ pack [0xffffffff],
pack [0xff7bffff],
pack [0xff79ffff],
pack [0x0]]),(inflate 91 32 (lo) [ pack [0xffe31ff],
pack [0xd9e31cd],
pack [0x2e60032],
pack [0x0]]),(inflate 91 3 (hi &&& lo) [ pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0]]),(inflate 91 3 (hi &&& lo) [ pack [0x3],
pack [0x4],
pack [0x7],
pack [0x0]])] (minus hi lo) [[0x5ff5869,0x5ff404d,0x3001038,0x0],[0x77ff7ff,0x0,0x800000,0x0],[0x7ff825d,0x6c0ffb2,0x7ff405d,0x0],[0x2803db6,0x200bfb6,0x47f0045,0x0],[0x100400c,0x100400c,0xef82,0x0],[0xbfa2,0x6ffbff7,0x100ffae,0x0],[0x6ff0051,0x13fffeb,0x6ffbff3,0x0]] [1, 8, 10, 11, 12, 14, 16, 26, 32, 50, 53, 56, 60, 69, 83, 87, 99, 107, 110, 113, 116, 117, 121, 126]) (Trim.mk 32 [[ pack [0xfdf7fbfc],
pack [0x2bd2680],
pack [0xfffffffc],
pack [0xfc02d97c],
pack [0xfc02d97c]],[ pack [0xfe0add7d],
pack [0xb52282],
pack [0xffffffff],
pack [0xfc02d97d],
pack [0xfc02d97d]]] (inflate 32 14 (pack [0x3fd2682]) [ pack [0x3fff],
pack [0x3fff],
pack [0x3bff],
pack [0x2fff],
pack [0x3fff],
pack [0xb77],
pack [0x0],
pack [0x3fff]]) [[],[]] [])),
(let baseCode := [ pack [0x1a589c8d1628d23459c8d2958af26a264d486ab1468a4],
pack [0x193509564d556159989560e759263f6ac7fabe4a29237],
pack [0x1910490404104411109044c561a6fb8edf63fa20820a6],
pack [0x16efb6fbbbefbbeee36fbb3982590201204003df7dd24]]; let ends := pivots (width 177) 15 baseCode; let startsPilot := (width 177) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 177 startsPilot (fun x => ([ pack [0x9],
pack [0x3b],
pack [0x0],
pack [0x3b],
pack [0x3b],
pack [0x12],
pack [0x20],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 177) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x1fffe6d8863337ffbbf7ffffffffb4ef7]; let hi := pack [0x3d940da87333006440000100201b4efc]; Veto.mk 129 [(inflate 129 101 (lo) [ pack [0x11440cc00000000000004710],
pack [0x19440fc000000000008000e8],
pack [0x0],
pack [0x1c26b8003fcffffffbff7f8003]]),(inflate 129 101 (lo) [ pack [0x826b800050ff683ed0f3f80eb],
pack [0x822b800050cf4830d0d298049],
pack [0x241800000f1683ed0f3e80eb],
pack [0x3d947ffc03000000000007f14]]),(inflate 129 38 (hi &&& lo) [ pack [0x0],
pack [0x3fffffffff],
pack [0x11839e603b],
pack [0x0]]),(inflate 129 38 (hi &&& lo) [ pack [0x1dcfdfe681],
pack [0x3193be6941],
pack [0x3dddffafc0],
pack [0x3a]])] (minus hi lo) [[0x17,0x7,0x0,0x0],[0xf,0x0,0x0,0x0],[0x7,0x18,0x7,0x0],[0x18,0x18,0x7,0x0],[0x0,0x0,0x18,0x0],[0x0,0x7,0x0,0x18],[0x0,0x18,0x18,0x7]] [8, 10, 14, 16, 50]) (Trim.mk 23 [[ pack [0x7b7fdf],
pack [0x8000],
pack [0x7bff9f],
pack [0x7f7fff],
pack [0x7b7f9f]],[ pack [0x7b7fff],
pack [0x8020],
pack [0x7bffbf],
pack [0x7f7fdf],
pack [0x7b7f9f]]] (inflate 23 4 (pack [0x48060]) [ pack [0xf],
pack [0xf],
pack [0xb],
pack [0xf],
pack [0xb],
pack [0x3],
pack [0xe],
pack [0xf],
pack [0xf]]) [[],[]] [])),
(let baseCode := [ pack [0x1224d974e3ed4eb94ba729d72a9d729cba9f6a75cadf1cba5ca4ece53b394bed4eb94bed4eb94d38e534e39495d394eb9496a7367293a75ca69c72a69c7295d394eb94e5],
pack [0x1eadccedb1aadbeda76ddb7db1b7db76dc8d56df6c5676dcf6d6abb6aaeda9aadbeda9aadbedab6db6adb6dad3b6cdbedad36d95db596db6d5b6db65b6db5336cdb6daa4],
pack [0x18ecc42008820080010040100401004010041004010440104004820020800882008008820080080200200800908020080091004100130040040100040100108020080041],
pack [0x1012bbdff77dff7fdeffbfeffbfeffbfef3beffbfefbbfef7fe4fdff3f7fcf7dff7fcf7dff7fcffdff3ff7fc9f7fdff7fc9effbeff91ffbfe7feffb7feff9f7fdff7fdb6]]; let ends := pivots (width 541) 15 baseCode; let startsPilot := (width 541) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 541 startsPilot (fun x => ([ pack [0x40140],
pack [0x48150],
pack [0x40],
pack [0x48110],
pack [0x48150],
pack [0x8010],
pack [0x8010],
pack [0x40140],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 541) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0xdffbede4ba844971249207bffefdff79b7e4df26ffdf26fde937c9abf34d7bd35bda6bb9b5a26f3536ea7137b]; let hi := pack [0xaa4200a84497124920043494a200893204d027cd902752016c08b71055a4112c823b121a26f31246a7137f]; Veto.mk 356 [(inflate 356 224 (lo) [ pack [0xfff5dff038ffe5bf7ffd53797b37faafe2688b53f54bd758004b4e12],
pack [0x10a2103fe000048402a01013072489001054c24a04a8a0fe3481ed],
pack [0x2200000000400000050000200002000240000],
pack [0xffe55de0001fe5bb7bfd53696830da26e2688b11b54b4158004b0000]]),(inflate 356 224 (lo) [ pack [0x8f5fffbfffe15fffffef73f9fb3ffebfeffffb7ffefffea7f7b4fff7],
pack [0x1450da0000145b01b6d50e8e808da16e2688b11b443688096108125],
pack [0x8e4551a0000005bb60ad5ffffcf81b70f2788b103c4be880fe1081ed],
pack [0x509aa25fffe01a448412a000030724890d8774ee42b4177f01ef7e12]]),(inflate 356 122 (hi &&& lo) [ pack [0x800008],
pack [0x3ffffffffffffffffffffffff7ffff7],
pack [0x31e3f0684409021c58b1e90f6281e5],
pack [0x800008]]),(inflate 356 122 (hi &&& lo) [ pack [0x135f3fd7ffe7fdfdf7afdedef7fa9e5],
pack [0xb3eff2600009023441a38210001600],
pack [0x1b6ffff74000f86f763ef86f01d3e00],
pack [0xbfe7059081810690fe281ed]])] (minus hi lo) [[0xf,0xf,0x0,0x0],[0x7,0x0,0x8,0x0],[0xf,0x0,0x7,0x8],[0x8,0x0,0x7,0x0],[0x0,0x0,0x0,0x0],[0x0,0xf,0x0,0x0],[0xf,0x0,0x8,0x7]] [8, 11, 16, 50]) (Trim.mk 128 [[ pack [0xffddd7d75a5fffffffffffffffffffff],
pack [0x22828a58000000000000000000000],
pack [0x7fcec2c3005fffffffffffffffffffff],
pack [0xfffdffffffdfffffffffffffffffffff],
pack [0x7fccc2c3005fffffffffffffffffffff]],[ pack [0xffddd7d75a5fffffffffffffffffffff],
pack [0x22828a5a000000000000000000000],
pack [0x7fcec2c3005fffffffffffffffffffff],
pack [0xfffdffffffffffffffffffffffffffff],
pack [0x7fccc2c3005fffffffffffffffffffff]]] (inflate 128 24 (pack [0x80333d3cffa000000000000000000000]) [ pack [0xffffff],
pack [0xffffff],
pack [0xefffff],
pack [0xffffff],
pack [0xefffff],
pack [0xafffff],
pack [0xd52ab7],
pack [0x7fffff],
pack [0xafffdf],
pack [0xffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x91a2c5628d23458ac51a468b1ca9628d1628d23458e54b1468b14691a2c72a58a3458a348d16e54b1468b14691a2c52e54b1468b14691a2c4a954b952c51a2c51a468b12adcaa8b1ac51a516358a3458a358d16288aaa54b952c51a2c51a468b16e55458d628d28b1ac51a2c51ac68b10a94a9568b12c51a2c51a468b1a2c4b1468b14691a2c52a55a4ab4589628d1628d23458aa5caaa6a99aaaad16258a3458a348d162a952ad32aa954a952c4095628d2345ca55a5a5aab14691a2e534589628d1628d2345c4b4589628d1628d2345c4a952952ab53355a2c4b1468b14691a2e552aada2c6b1468b146b1a2dcb568b12c51a2c51a468b8952d4d552b482aa,0x6bacb49692115d4cd54d5d4cecad2469a5a485456921515916aab952c51a2c51a468b12adcaa8b1ac51a516358a3458a358d162dcaa8b1ac51a516358a3458a358d1634589628d1628d23458b5565162ca9628d28b12c51a2c51a468b12b22492b58a348d162b146],
pack [0xf533472aa9ea668e5553d4cd148f2aa9f2aa9ea668a479554f9554f5334523caaa7caaa7a99aa479554f9554f53345ea479554f9554f533456ad7a91e5553e5553d4cd15a548d995e5553b32bcaaa7caaa7a99a2556ebd7a91e5553e5553d4cd12a46ccaf2aa9d995e5553e5553d4cd13af7af7599565553e555354cd166559554f9554d53345ebdde27accab2aa9f2aa9aa668ebd48a258912eeeb32acaaa7caaa6a99a3af5eef29eead7af4eed34f2aa9ea66cbdcbcbceb9554f533672ccab2aa9f2aa9aa66c4accab2aa9f2aa9aa66c4af5e973bb12a5d66559554f9554d533675eee566559554f9554d533549c599565553e555354cd8972b497159180b8,0x7a9a7caef359bc6ab4691c4aa8dce2216bbcd766ef35d9bf55b7a91e5553e5553d4cd15a548d995e5553b32bcaaa7caaa7a99a2548d995e5553b32bcaaa7caaa7a99a2ccab2aa9f2aa9aa668add2b32a48f2aa9d995e555365553d4cd15bead55bcaaa7a99a39554],
pack [0xa4424945214884928a4291092549452094525488492a4a2904a292a4424952514825149522092a4a2904a292a4426892a4a2904a292a44260c1a24a928a4128a4a910982325444a928a408952514925149522136248c1824a928a4128a4a9109192a22549452044a928a4928a4a9109a306304444a928a4128a4a9109112a4a2904a292a44260c1108222254945209452548848c125548526088888952514825149522123060886088c18306880604945214880c11c1c1824a290a44042225494520945254882922254945209452548829306124222a4411112a4a2904a292a440460889112a4a2904a292a440831444a928a4128a4a9105243096458384b22,0x4218218504e212b122b2aa93310a8bb261413988504e6214718224a928a4128a4a910982325444a928a40895251492514952212325444a928a40895251492514952212225494520945254884c11188952549452044a928a4928a4a9109828ec31925148522124a29],
pack [0xdfffb7ffffbfff6fffff7ffedffbffffbffffbfff6ffdffffdffffdfffb7feffffeffffefffcffdffffdffffdfffb70ffdffffdffffdfffb78f1c3ff7ffff7ffff7ffede3effbfff7ffff7ffeffffeffffefffdbbb88f1e3ff7ffff7ffff7ffedf7fdfffbffffbfff7ffff7ffff7ffedc3c43c47fff7ffff7ffff7ffedfffdffffdffffdfffb78f1107a3fffbffffbffffbfff68f1ffbfeffbc888fffeffffeffffefffda3c78881e88f1e3c70b19f7ffffbfff6f10f0f08fffffdfffb47fffbffffbffffbfff7dffffbffffbffffbfff7dfc79bc623ff791fffdffffdffffdfffb478887fffdffffdffffdfffb6d0ffff7ffff7ffff7ffefbc7cdbc3e1e6de1,0x41e7a075c73fd7ddc7ddf7fddfeb0cdf9d71ceff5c73bfd00e7a3ff7ffff7ffff7ffede3effbfff7ffff7ffeffffeffffefffdbeffbfff7ffff7ffeffffeffffefffdbfffbffffbffffbfff6f11f7ffeffbffffbfff7ffff7ffff7ffede20138e5ffffefffdbffff]]; let ends := pivots (width 2879) 15 baseCode; let startsPilot := (width 2879) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2879 startsPilot (fun x => ([ pack [0x7f2360065010f367cfac1c1c3f],
pack [0xf9a360175e7cfb77ffbe9b5e9f],
pack [0x262040064e28c1000eac180804],
pack [0xdf8320111e7c1a77f03e8756bb],
pack [0x7f2360175e38e3678f3c9e5cbd],
pack [0xa68000110e6cd91376ae9b4a80],
pack [0xd883201100443a54f1128756bb],
pack [0xc9a1600650543a74f99205162f],
pack [0x81800000001408103002834280],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 2879) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xc1049800000000000000000830013000000000000000100130000000010061218209300000000000000000037f80411600000000c0000003000000b00000c0822c000000000100018000000004108e000000020030000000001810458000000000005008058000000000303c0822c0000000000000000100060c0c0006000000000870001800000000000000183604221045800000000000000c00000000730020110822c0000000000600010000000000c000000000e6000000e608002210a000050d050108218000020000000000000000000000400000000136004fc000001008234000000000d0a810104300000000041000010000000004fc8007dc4e7f,0x67fd77bfb1e07ff1c7fffddfffffbfffff7ffffeffc6001300000000000305]; let hi := pack [0x3003007c0838c107180003764c0601c00c600c600017e806000030000e0c9ed6600603de20830838c0001b84807c20c10000f218200038208001c208001f3001801041800036c030000180005b8100231c00050200018000b0e60030020e300006e18434100118000bafcc43001803e041c60838c0001a6610103308c100060001f60c0300e006300630000b804817dc00300208300007fe0180000c0003801bfa6e04082104180003d937430001cfe1182000c000390031b96100103fd00840003a323a3e22ca4044fdef0838c000000003ffe006300000000ec878b034000cc8505880040100a72371e44594800080227fef8018c00000003b001ff8201580,0xd00208400c00000e3800020000000000000000010019806000030000b87cc2]; let ij := (mergePlanes (inflate 2297 376 (minus lo hi) [ pack [0x401000800000000376d4200000358cccff7000000000000000000000000000000000000000000042e770020bb9e1ef],
pack [0xbfefff7ffffffffc00001fffff8000000007ffffffffffffffffffffffffffffffffffffffffffbd188fd9f4441e00],
pack [0x0],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x88ced96e0ffffbfeadbbddeeeceb7bbb7ffeffdf763f71e7fffffffffffffffffffffffffffc083d188125f0061410],
pack [0xced9020d0088e4000019aecceb7bbb0000c7db76336006fd9b6333618fb799f9fbf7eff7b4000000000000000000],
pack [0x88ced9660ffff9feadbbd9a0cceb7bbb7ffef8dc763f71e6fdfbf37f65f1bffe7dfbf7eff7bc000000012400060010],
pack [0x773126980000060152442651331484448001002089008a1902040c809a004000020408100843fffffffedbfff9ffef]]) (inflate 2297 578 (minus hi lo) [ pack [0xbf0861b3fffffc47fe78000064f330fc6200000007f818000791ff8c9f0d873e07e000f147fcf0404000000030000132024400c0003ff99fb80f3308000701a2f00fe7fbe0003710],
pack [0xbf047833e7e38c473998062804c0308c0afc3c6307f81e0ff7919181933d87fffc63c0fd46733100702031584dc3fe0c03c48000063ee9ffb80ff3887b37345d0fc0fff2c07b3818],
pack [0x218fa078f783fffa0c6670057e7ff30fff11818421e7f81c58df1ff8d9f3260c0e39ff402a18cced840d802a7bc800133000b7ffffc3eedffbb0f3f7c04cfc1eef020fff2c804f0ff],
pack [0x0],
pack [0x1a00de000000000180000062800000000010000000180783002000000000c1800000003f1180000403020311d8000000203c42e0e3a8002000000c0807b303c1107d00000007b0800],
pack [0x15ff39fbffffffffffffff9d7fffffffff69818421e7fe7fffdf1ff8d9f33fffffffff70effffff9fcfdfcea23ebc01f1fc3b50f186bffbffbbff3f7f9ffffdfff7dffffbef9ff7ff],
pack [0x10005e04000000018000006280000000008434294a1807830020e007260c0180000000b601800002030203118000100000180000003c002004c00c0807b303e110fd00004507b0800],
pack [0x2fffa1fbfffffffe7fffff9d7fffffffff7bcbd6b5e7f87cffdf1ff8d9f3fe7fffffff49fe7ffffdfcfdfcee7fffefffffe7ffffffc3ffdffb3ff3f7f84cfc1eef02ffffbaf84f7ff]])); let yx := (inflate 2297 578 (minus hi lo) (lookup2 578 7 44 6 [ pack [0x0],
pack [0x7f],
pack [0x64],
pack [0x0],
pack [0x68],
pack [0x36],
pack [0x2a],
pack [0x54]] [ pack [0x30],
pack [0xf],
pack [0x5],
pack [0x3a],
pack [0x3],
pack [0x21],
pack [0x0],
pack [0x3e]] [ pack [0x2400c1980fffffc07fff8f9a81830cffc6e58184200780605e1807f8d0f3007ffffe3c00c07fff0478f27cd5802bd00c2fc3081c04424456800f330838006002ef82f5a0007800808],
pack [0x2a00c6000e600fc042060c628000000000efc3c630180180f92000001003c04f0e383c0f10040c1463024315841c3fe3ec3c48100460004f780c0c0827b30343fffecbdf0067b0808],
pack [0x3000d98406000fc1b01f809a800000f0008c3c39ce000663a700e007260c01b011fe00b0c1e03f1600f20cd58023d00f20c30810041c00697cc00008000000a22f830a5f450000800]] [ pack [0xa00601fbe07],
pack [0x200600001f9],
pack [0x18000800]])); Veto.mk 2297 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x4f,0x7f,0x0,0x0],[0x47,0x0,0x30,0x8],[0x47,0x8,0x4f,0x0],[0x8,0x0,0x4f,0x30],[0x28,0x10,0x0,0x38],[0x10,0x6f,0x0,0x38],[0x30,0x7f,0x0,0x47]] [8, 50, 66, 69]) (let caps := (lookup2 1336 3 192 10 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x29],
pack [0x95],
pack [0x24],
pack [0xbf],
pack [0x0],
pack [0x3ec],
pack [0x10],
pack [0x264],
pack [0x3fc],
pack [0x200]] [ pack [0xefffffea100101dfffe820110000007fff0a048000007ffd4204013bfff88002010000effe0917ff12afff20cff2c0fffa2020283fffcc440e0fff461c2bff92089677ffe8020001db7fe800006ffffcb0990000003c7bbffe0200003fff84814000001b77fff44040107fff311218b6ffff610c09177f2057fff0102009dbfedbbffd40cabf821ffff920040107fff18864316dff9bfff9084c24effe420b05bfffc4211084e6],
pack [0x67dc001a52078200000aa25512020000013a4d84810000034a44a1420000884225040000009d14009eac0130c013c20006a1212820007d6c5e0801ce3fac001f1cf6800018921000000009040680000db9b9490900020400032b42b040006edb65a1400080000d4242504001f5b378a00000739c991600205500195a340b02c024100150ca804b18000fb4d53504000b8ce671400018000b1cce64c0015f2b95b0002631188508]] [ pack [0x71e77306000034a42126490d38a0200040438e1003008000],
pack [0x71c000080000000000000000000000118780000000000000],
pack [0xec000000000000000000000000000008183800000000000],
pack [0x800000000000000000000000000000000040000000000000]]); let marked := pack [0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000005000000000102c0000000000a80000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1336 [caps.take 5,caps.drop 5] (inflate 1336 743 (pack [0x77dc001deffffe20001fffefffffff8001fdfbffffff8003bdfbfec40007fffffeffff1001f6e800ed5000df300d3f0007ffdff7c00077bbf9f000f9e7d4007df7f988001ffdfffe248017ffff90000b6f67ffffffc3844003fdffffc0007f7effffffe488000fffbfef8001deede7490000def3f6e880dfa8001fefdff62401244002bf35407de0000ffffbfef8000ef79bce920064000ff7b3db1001fdf4fa40003bdeef7b19]) [ pack [0x5fffffffdbffffffeffbaffffffff77fffffafffffffbd55ffffffffeffffffdffffeffffffffffffffeffffffcbfffffefffdffffffedfffffffeedffffffeffffefffffbffffffffd73ffffffffffffdffffeffffffdffffffffffd5],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x5fcfff3889ffffefedeaaffff3f4e22fdd7d2fbdefffbd54d7bfffff8ffffbb9fff767fe1bffe1bfffbcc8ffbccbfffad8da65cfffde65ffff7ede653fefdfcffffeffd75abd7ffefed03ffffffffffffdffffefbffffd7fffffff7ed5],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffff7bbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffdffffffffffffffffffffffffffffffffffffffffffffff87fffffffffffffffffffffffffffffeffcbffffffffffefffffffffffffffffbffffffffffffffffffd6ffffffffffeffffffffffffffffbfffffffffffffffff],
pack [0x5fcdfdf8fbfffffffffffffffff7fbedfdf1effffffffffffbfef86dff5fffbfcfff7c2e1a1ce1bfffffffffffffffffffffffdefefe7dfffffffffe7afffdfe7ff79fffffbffefefcf13c31f8f2ff7fbfcfdf79fbffff6affffff7ef7],
pack [0x203222c776018018171dd0200c0b1dd2228ed4631180e3bbf6ddf7daf8c61c6e2218baddfd021d4301c777014776ae97b7f7baf31163ba04018163bbc630e371108b7773df7ff311476fdbefef8e38dc6e2228b7d7bbefbdefb911a36a],
pack [0x3fb3bbf7ff7dffdffffff63b4f6fdff3bbefff7ffdffffffbfe55ffffdffffff3bbefffbf7fffff7fffffffffffce7f5ffbffe33ddfbfec769edfbffeffffff9ddeff3beffd6d3ddf7fffffffffffffffffffffffffffffffffffffffd],
pack [0x7bfbfffdff555b55bab777bfeffffffbfffbfb56bd5b56efd5bfffffffbdffdffffffffffffffffeffffffffffffbabfb7f7fffffffffffffffffffffdefdedffffffd5756ffffffffffffff57a555aadbffffff528a2aca555fffffff],
pack [0x77ffdffffffeffffffffffdfffffffffdf7f7ffffeffffff2b6aabb5795ae5b74ceb5cd4ef6f6ee56e5bbff7dbbe45656f2ddff567addf69bab7addfcad72dba6735e2acadebb5679bbfe5df2b12cb65b74cd35ec95557a528a266cdbf],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1336 11 (marked) [ pack [0x768],
pack [0x90],
pack [0x760],
pack [0x9f]]),(inflate 1336 11 (marked) [ pack [0x0],
pack [0x7ff],
pack [0x7],
pack [0x0]])] (inflate 1336 11 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x88],
pack [0x10],
pack [0x0],
pack [0x7],
pack [0x7f8],
pack [0x7f7],
pack [0x76f]]))),
(let baseCode := [ pack [0x11159156859b95a9b16c5b16c5b8a6cb65b96e5a6699b92d725b6e3b4ed5ec55b4ab4ab65130d785d6156169c94cb9b1899dad0c18a14860d615ad0c18a14860da93a1532a3a05498a06916b43062852183574e53ae553ae539758dca569c72d574e53ae553ae539758dca569c72d58b6ca261ae4b5cab5c5dc5dd57156ea67ae2ecd652b3275628d2345d30d4cd04eaa658dad35e9057b5b2bb45371228cdb2a261b64bae9ca75caa75ca72eaec68a2ab14691a2eda5b88a3b25db11476d88a3b622b6632a11836d994261a972a5452192a1ab8d16d628d2345c6b14691a2e358a348d16d628d2345b4a70b6d56b55ad62714e9556bb72adbd667edca99b1ed,0x7644110b350950810766328460ed080240166a12a1020e0083b25574e53ae553ae53975de3451558a348d17ac5a71572abe24625d8c222a72995b28986b65130d8c222d4cdab14691a2ea66b2c617190478c923ae9ca75caa75ca72eb1b94ad38e5ab25596cb685ac5b65130d58a348d175941335158562662adb2a261b62db28987b25d394cda5b16c5b65130f6156156632a11836d994261ac9088ab14691a2e358a348d16c8ad14dc48a336ca8986d74e53ae553ae5397575ca569c72edb28987b88a3bca2c76c451db65130f6c451db115b319508c1b6cca130daba9a3452149a1b973cc36b14691a2e358a348d171987ac51a468b68da5385b92a1ce30,0x130e9ca66f28b1d394cdb289876c451d89566328460d66328460d6cca130e9f29a444dc911b3986ac51a468b261d628d2345d1d29c2d92a1b9c88cd916c2acc6508c1b72b537252e4a5c451ac2ac2ac2ac2d392997392996356271c495a554a939610d8558040b9ca9514325435496a4c854a04e555354cd2148ad0b39f29a444dc911ac5b2d85b5091b0b65b4b4c3498da166f779e67bca2c6b25bca2c7696c96f28b1de5163b12acc6508c1acc6508c1b9ca95143254358d63a5385ad820d0b33a729d2888b96464a4b6d9d94b6e9c352ad820d0b33a729d2888b8d46733da67b2ad27699da1004802a6951545062541e6a12a1020e59094979a5455141895,0x352c24aac90ccdc6e53aab54b2ee9c352d369a4a59b8dca7556a965de5163db94eb954eb94e5d6ea5738e5dd458ee969a99ba8b1dd458e9a532e6aa2852a1b5b4e284a70b7355142950d4e2d66b29664eea2c7ada71425385ae556ea3392ef25d277b2dfd537d99e9ad337f54df667d3ae53975b5b46aa297a9638d2348d574d6195b842751156e109d44553a956a28ab2a2e9dbd32c4abdaa52dcf6a72b66e53a5222e9954a79d4ab51455951771c352b3729d29117cea55a8a2aca8bb8e1a959b94e9488bdacdc451ac5b65130ec969ca66d2d8b62db2898761566328460d6cca130ed4245951ab14691a2e456ca261aba729d72a9d729cbad7295a71cbb65,0xa9c5ea8d2345ea8d2345c8d451a222f9c466f25d2768b8d1362dcaad48c4b60ab2122d6a668a149a1ce688cd85538b6a8d2345c8aa28d1116661426d944c3b2122ce2a210ee228ec55855854b2a579a53360ab0ac6d59c495cd52a4e5885641217355142950ec848aa716ce4549488ee01402eaaecd38a29aca714e2f391525223eaaecd38a29aca714e2edc4b527642459c54421db16c8242e6aa2852a1d90916b533450a4d0e5a2cb85735466d2aa716ce684f39132b5896972d4ada5b594261ae96f25d2774b696d2decbcfd4cdfd537d99ee455b8427511574e1a979d4ab514559516b9730d79f15aacdc6e53aab54b2ee96e45598b9caad5374e1a96e9c,0x45965430ca4b5c4b5272c5b955aa2ace71196342232e556b945392e5c451ad88a39ce232d4cd2b14691a2ca5496ca261ae29b88a35b11473db1ab62b9d46565430ca54971147ac6f3d45cc63e7933b729d72a9d729cbaf52b9c72ed2dc561589d192d8b792e93b0573b33284d630c37355142950ec848b2a36a8d2345c8b391525223b65130f9ea2e631f36a2d98c7b729d72a9d729cbaf52b9c72eea2c7b729d72a9d729cbadd4ae71cbbc9749f36a2d98c74ec996b69c5094e16e7666509ac6186d6d38a129c2e9e9a226d2236730d538b6a8d2345ea8d2345d451a222cce2a210eea2c7716e557455b459d134ec99e6aa2852a1eb69c5094e17cd119cf2a3,0x7d952d9b94e9488bb88a3592d74e53ae553ae53975b1a28aac51a468bb4b7114764b6c451db114766328460d66328460d6cca130e9ca9514325436345d628d2345958a348d174a70b5a55c106855d386a55b041a16674e53a511174eccca1358c30d66328460ec2dc050364b64b616c2d3b31a8596618ec2ac840882e6951545062541d910442c950d9a84a84083b420090054d2a2a8a0c4a83cd42542041fb935cd728b4c63964ab16ba729d72a9d729cbaaae52b4e39739ca656b896a4e7b651986b65130d71146aa6319a99a5952d6c9b2c9562d74e53ae553ae5397555ca569c72e5ae25a9398d048cd6b28cc396ca261ac956c451caa6319a99a5628d23,0x779f730d6548d4a989e691d38aa7450885ef779ee228e9e4cd36a2d98c76976e53ae553ae53975b28ad51a468ba7933b729d72a9d729cbad6515aa348d174da8b6631ea66ea698a13aad334c34b69c5094e16b594261d355142950d8d174e2db8a890ee01402b594261ee2a243b5896976976e53ae553ae53975ba95ce3974d5450a5435d2de4ba4ef65bd96d2da5bfaa6fb33da55b84275115cea55a8a2aca8bb8e1a95b2a5b3729d291176b12d2f6e53ae553ae53975aca2b54691a2e9aa8a14a86b955aca2a3445decb7f54df667a7ea66fea9beccfa75ca72eb6b68d5452f52c71a4691aaedc213a88ab7084ea22a9d4ab5145595174ede996255ed5296e,0x375],
pack [0x9d771ddc171e2567e5f97e5f97e297afd7e5f9785695e4bdc97b041064116149e2ee2eed696d5d175c5dc5ef6dafa3035535182a54d101595c5d182a54d101595669ad42a99a65014a6689460a953440565712449049c904912478b6d65b7db5712449049c904912478b6d65b7db572fdad2dab8ae714e717717732dac09992b8bb9ad6826ca72aa9ea66d6d54ad4ac66db54a929aa4a529252e273caa264f6b62dabcafe2489209392092248e454cd339554f5334f17e5499e57f0a9327854993c53bcd6b6136578cda238af5b3666a1db38a3a9daf2aa9ea66c79554f53363caaa7a99af2aa9ea66b92dcd789ce27389404044204e6d958131917825508c41,0xd3d0934abe06092dad3cd6b44d979ab466cd7c0c125b5a7ad69e57712449049c904912478aa6699caaa7a99ab97bddd24ceaa76b75393aebdb5f76b4b6aed696d5393aec4a9b9554f5336a56aa9cde7255d392aee2489209392092248f16dacb6fb6ae5775fafdb7b97ed696d5caaa7a99b5552b82083208a0a4f6b62dabcbf6b4b6be57dedaff17e5f97ed696d7c5dc5dcd6b6136578cda238b92494b9554f53363caaa7a99ac4b89cf2a8993dad8b6af12449049c90491247236d65b7db4f6b4b6be5499e6d273c2a4c9ed696d7c2a4c9e29de6b5b09b2bc66d11c539093266a14938906ddb579554f53363caaa7a99b1b6be5553d4cd665c96e6bdb38cce4,0x96d6f6d7f9b49cdedaff6b4b6bc2a4cf15dcd6b44d95cd6b44d95c66d11c6b5ad32a0d68c8adb6ae5553d4cd2daf2aa9ea66cce4b735db38af6ceff1df8bb9ad689b2bc4acfc97392e72a4cb8bb8bb8bb8bdedb5f5edb5f4632adb6a4163336491c52f1772a4caf6cd99a3b67177d59a4b52a64a4512c4892544b82e2b5ad32a0d68c8b97ebf17e0489e2fd7e2f2cb494f0dc79b7775de6d272e57e6d273c5f95f9b49cf36939e2bb9ad689b2b9ad689b2af6cd99a3b6714e539c96e6b8a74d6a3e826092dd69ac8a8d5759151aafa0934ab8a74d6a3e826092dd69cb353aef55bed9adbd56f3568cd9abdd98e66977674fc0c125b5a6b251aaef766399a5dd9,0x7cece089a538f893b6929b339e7a497cece216a9df1276d2536673cf36939c132412724126491c5d6defbef3aef795ef75fe75def3aef6f76bebc73357b3cab2db3572ded5e399abd9e55bb5cdeb56dd79d77b596d9ab96f6a499c7f7ffffbf7fffd6bf3aeaf7776f7ebfcebabddddc9049924711ad4ed35b8f2ba9ea7a9db7bf5f73aeaf7775cebabdddd5e9d9f335bfb3e6f53929aa9bd39ce5bbb2ded7c4c92df5e6f5dabef4ecf99adfd9f3d497cebe26496faf37a767ccd6fecf9ea4be75f1324b7d79f6bf2a4cb97ed696d795ef6d7f8bf2fcbf6b4b6bc5dcd6b44d95c66d11c781225d9cb9554f533625dad2dab89224824e482489238db596df6ded6,0xcb76e3a9ea76e3a9ea76e6dd553bb36f677fad36dbdef38dfdbc93386ed6fcaee4b9a9c254cd5693c8bdceff5756ed63a9ea76e6aeaa9dd9a7cd75fb5a5b5e4b9af892bae795267b775775756cd6ef76bfcaeeae9c4576a4946cd9a476ddcebbd5e399abd9e792e6b2ddaf8aa452667ad36da955a4b6cd35272de5bb7e2a914999955a4b6cd35272de5bb7b6a2cd3c9735f12575cf6df9d77abc73357b3cf25cd4e12a66ab49e471b8ef75ee77fabb2ddaf9aebce0aaee3556735badf57e2dab3cbbdfbf7fffdefddfbbf5af39babf3aeaf7777ad773aeaf7775d24be76f4ecf99adfd9f2efb6d5f77759af893b6929b339e7a5fad774aff59accfd24be77a49,0x669550ad494e36a2cd239792671bbf8bd9df4e13ae2499c6da76fb472a4cb8549917b3bec4a939554f53349529dad2dab8a5e549970a9322b6d6edbaf677d550ad49529ca9335b5cebab7bdd9d6af8264824e4824c923aeb6f7df7abc120c8328d6df6fd69b6de574e92eb4a936db55e399abd9e792e6bb3963a9ea76e6be2a914999ed696d675d5bdeece5d5cf7bb8264824e4824c923aeb6f7df79d77b8264824e4824c9238badbdf7deb4db6ce5d5cf7bb7aa5f565b66ae5bda9d25d69526db6aacb6cd5cb7b6f49551699995b6d596ed63a9ea76e3a9ea76dd553bb34f892bae79d77bdde499df7fef7f7df7aa5fbc73357b3cd65b66ae5bdb7b9dfb7b39,0xdfd9e5f1324b7d79e549972bf12449049c9049124715334ce5553d4cde2fca933cafc2a4cf0a933cd6b44d95cd6b44d95c66d11c6f6cd99a3b6716a76f2aa9ea669caaa7a99b92dcd737753a6b57412695714e9ad47d04c125bad33a4bad2a4db6d5cd6b44d979bf765efcafcafcdf9bce9e974b53db779bbace9aeabdd98e66977674f424d2aed9c5f030496d69e6ad19b357bb31ccd2eece9f81824b6b4d62ad18db52dbd51caee5f89224824e4824892381b6b2dbeda2f6d7dc6d459a456d6936aed696d5ca932e6dea98952554a8c156395dcbf12449049c90491247036d65b7db471b516691384ab88c6b49b51dad2dab95dc2a4c8e6dea9895272aa9ea,0xb777d69bd6d164ab6afd95c138924dbd6cf9b7779526675abce5d5cf7bbd5f04c9049c904992472b4dc753d4ed9d6af8264824e4824c9238569b8ea7a9db397573deee355a25d4d2aa39ae6b5565b66ae5bdae2dab3cde399abd9e5a9db5bb5e24ace7ad36dae2dab3cf892b39e355673d5f04c9049c90499247175b7befb78e66af67977bf7effffad7eb5fbbf77e75d5eeeef7773aeaf77757a767ccd6fecf9ea4be75fb3cbe26496faf3c6aace704c9049c904992470ad371d4f53b6f1ccd5ecf292670ef6eb777f5afcebabdddd9cdd5f9d757bbbb92093248e235a9da6b71e5753d4f53b79d757bbbae75d5eeeeaf4ecf99adfd9f37a9c94d54de9ce72d,0x3ce],
pack [0x2084401340d0000080200802008002010080200c832080010002db6d9b660000800800800000124091011030100030840009c251a104b2841101c251a104b28410002064080311b22310c4709468412ca104cdb36db636db66d98500000000024cdb36db636db66d985000000000240100000022014421440c40c01001440412206010029021494521488100190190490040136444d91384b0980050040014000000110099b76db6c6db6ddb31b2930444aa90a4c3440821448804c4289a62144d100100800481020200904308048884420444d52214945214882a4a290a441525548526149552149852102023428d0a041215a313281048568c4ca6922b633e,0x311286c62022486303100801204209215224404490c606218188004cdb36db636db66d985148820251485221200c001db311481489c2410c000040000008000001c2410a91024a290a440c8080e10385823c2c1199b66db6c6db6cdb30a0000000004800402010002008000001251485220406416db6cdb3100040000001104041410880602004408822080828211011010080048102020090420414224a290a4415255485261622001401000500000004cdbb6db636db6ed98d8100840043404141082144810509310a268082821310a268800804002408101004821c6d24c8844b2446da040024a290a4415251485220ac1092aa42930b129081012044170b,0x28230100204142602004041411310a2440100801204100801204101004823404248020140420800928a42910b04495521498624840812044301100440220201002408200001000a00140000220220220220602000602000690940400081080020d089440410a23001222084088400400281031292aa42930b2622681b4042480201404200804408214488100881065b224d0341251244800000880810509102202041424082848802010024082010024083001222084088401849081026921b19a09224862818c1331021826620422486c626921b19a09224862818980c122400101120900041242a448c102488830c08c404490c606304e204304092220c302,0x6c6692d180a6a080809099308622486c668b260514101012132610c400000b6edb6d8db6dbb66310088008420a12103040084142420a1304000c044412044300a0412102060222090221200100801204210509805020908103b663324904a1a6b2d16041242d3133048010490b4c4cb6db66d98caca93046254955214952618240041242d31310490b4c4c60902444192046340524880988584618921020404490ca06306604304812220c902311486c620224865031824091106481188a4363101124328188004000022080828222030100220441104041411101008012041010048220851102024aa90a4c311000000266ddb6db1b6db76cc6040210010808,0x84005552149855521498626a8a44c4300802082209101c6811076cc6b029108084288e3499104b2446c1100440480055521498623545226214042020000008428880109022000022044044060800304001080880d2284000822000834449082846022209022210a221000a002042022082208d8911281004121002082800810808d89112810041210020820000001085110021204400210508c0444120444214471a4c882592234d0684060880220210008084068280881012118200440820090423821a6b2d1c1182304581a130241242d31322c041242d3131124363304812220c902308010013131188a080809099308622022c0448144984c11243632248,0x8850194028290000001a00ed98c0006c020071a411bb6630000000340000260000d80400a910a4a290a44281050000002000800004c0001b0000800300801019402810500001820682022008d04096ddb6db1b6db76cc0804400422077db36dc6841441041104840684480020900106022209022210a220405552149862280081080880000034101100468901240116ddb6db1b6db76cc080440042105096ddb6db1b6db76cc6201100108208826890124011a0204601408242040d0890004120020c028104840834124010280841001080055521498555214986a8a44c428010902210509083b660800880c209a0204c0444120446014082420418220082040,0x4902210112432818800004404cdbb6db636db6ed98ca4c1112aa4293088104289101310a24c42890080120410080120410100482300122208408854884945214885255485261210204604490d8c4490d8c4d2436334124490c5031a11200082400410080120423042ca9518118118230684864126904223022283618c102488830c08c44a1b18902210112431818824854891820491106181188089218c0c600018400000000d00080266d9b6db1b6db36cc6c000000001b00001200000036000000080000010000090000552214040e3001a001004cdb36db636db66d98d800000000348000000dc69046e3000000d000000200130000690000552214945214,0x25121041004441981841b54919921c681c4125120000341026890124011102dbb6db636db6ed984c112aa42930d04096ddb6db1b6db76cc6982255485261a2404900455891492100815040110601408242040820090460222090221522120010042422082208820090440109088101211102dbb6db636db6ed98c402200218088824088470434d65a2c08b023046082485a62646041242d3131824091106481188a436312044202248650310202422dbb6db636db6ed98d3044aa90a4c30111048110ed98d7255589945810490b4c4cd098120921698996db6cdb3195952608c4a92aa4292a4c209216989882485a626304812220c90231a02924404c42c230c,0x204],
pack [0xf8cc383320f0d8fc88220882208c6a010088220febfa8f071e0fffffdfffb6368c18c18ff2fbb320f083083c6fc67cdbf8cfe3feffe2dff3b083e3feffe2dff3bfdefaff5f6ecbdf96cbb2f8ffbff8b7fcefffffffff7fffffffefbfe7bfeffbfffffffff7fffffffefbfe7bfeffbc411fe5f761c0c380c2042047eff633f3ce1023eff44f9cfffffbfff7fbbfd7fd77ff3fafbf2befc9726e48d0f1f75dbc7fb5f770c1fffeffffeffffefffdf7fde79ff7fdff7bc208d832860cdb065e6d832f0e871f7fb27cee3dfc4f37cdff7ff72dff37fffbdfffffbfff7fffffdfffbfffbfeffbdffeffbfef7dff9ee00180063beda21ccc98efb6887332666db018b7,0x8d0d603168d9b614f8d1f7f89f3a36d88d9ad1b36c29f1b27c68e0fffffffff7fffffffefbfff3effffefffde20f183ffbdbfe3eefe3f19f1f8cc7f97dd8ff2fbbe3f19ffdefffffdfffbfebf5f183c6e31e3718ffffffffeffffffffdf7fcf7fdff78e0c02011e0e208ff2fbbffffefffdfaff5ffffefffdb1b47fb5f770047b83cd860f8dc6420802008f7079b0830831f7fb27cee3dfc4f363b8397ffffdfffbfffbfeffbdd96343c7dd76f1fed7ddffff7ffff7ffff7ffefbee73befbbc7b83cd8d8328ee0e536c1978f7079b36c19787438fbfd93e771efe279be7dff7ff72dff37ffafeefffffdfffbfffffefffdfbcdffdff7fdeecbeffcf7dff37f8d,0x79bc6e323b83978dc647b83cd36c1943831f7f89f3b1f7f89f3b1efe279b87fff7cd7fbbb7afddfffff7ffeef37feffbfef5977fe7bdff37c6fc643821063eff13e761b1f91e0e3c1c7cbb61061061061078df8cf8df8cf1bfffbfcf6ff7efdef104420c6c197c7fdffc5bfe6feeff7bebd6cbffdff7fdee8d96641f87fff7cd7fbbb620804208d83284100841d51df94c83c240ca328fe5ed8608ee0e50821823b83947707287063eff13e763eff13e77c7fdffc5bfe6fdb72effcf666d80c5e86d9b6157c6f1ddfe39e3bbfc721b6031666d80c5e86d9b6157c687e3d1946350625b518d46db11b35f0ffb7ff0b3fe351b36c29f1bc73fc73c3fedffc2cff,0x3171b7e78c7836f7f6c64ce79a1b603170df9c6306defed8c99cf347f2f6ffdffffdffffdfffb6e737df745c1ca283c38c8b83945c1cbc3f19f1bff89ff37c77ff89ff9ef8dffc4ff9bff7b1f7f89f3a2e0e5e3bffc4ffcf7ff7b4c16db224049109046db10cccbc37191b6c43332fffff7ffedf77fde7bcfbfeffbfeffbde1b8cc6db10cccb1b6c43332f86ffbff84dff1b87eff77c657e739b65dff9ed1b36c25f1bc3bc73c37fdffc26ff8d0b603168d9b612f8de1bfeffe137fc685b018b46cdb097c680647cbb6008f7079a183c6e32104010047b83cd0831f7f89f3b1efe279a360cbffb7ff7fdff7acb1fe5f77fffbffffbffffbfff6fb9cefbee8f7,0xffef7effbfef7effbfef5977fff77fbc7e32364db50c1e609007fef6dc7dd1418b065f37effe2dff37f0fc6420ffdefeffbfef597bfffbbfdd121f23fcbee8b065a36c4f9a3e5da00c20c20f87e33c3f19141841e37fbfcf6fdfbf7bc02317072f8dffc4ff9a2c197ffbd837d9addda364db5eee3fdffe7afdffbff7a0df66b776eee3fdffe7afdffbff7a3fcdfbd160cb46d89f347822e0e5f1bff89ff345832f9bf7ff16ff9bcc078a0f87e32107ffbda243e70f7118ef89cde1c64208dfc4f36002240491001002004241c2cc446db10ccca120c6db10cccb0db018bc37fdffc26ff8dfddfbb2cacb65836f7f6c64ce79a182120c34102643390db018a1b6,0xff7ebffbbeb9bfcdfbde20ffdedf1b7f1f8cf9bf19fff7b7fcbfdfbc7cbb66f976fe3f19ffdefffffdfffbebd71fe5f7631a8f976cdf2edfc7898f07c7e33ebffbbebd71f2ede0270dccdef6e1b11ffbffffbffffbfff3739befba107effbfef60b64011b26da8a0f0ff7f9d7efbeef8dffc4ff9a2c197ff6feffbfef5960df66b7768ff2fbb86e66f7b70ee67bdedffbffffbffffbfff3739befba2e0e5ffbffffbffffbfff6dce6fbee8d936d70ee67bdedc3d88f8efff13ff3de1feff3afdf7ddf1dffe27fe7b87fbe6bf776f5fbbffdefeffbfef7effbfef77fff77fba36c4f9a2e0e5103ff796368608581c3d88f1bff89ff378efff13ff3de1f8cebff6,0x2eff9b46cdb097c68f976c307fff7ffff7ffff7ffedff79e7fdff7fde8411b0650c136c194db0651f7f89f3b1f7f89f3b1efe279bc7fdffc5bfe6ffef7ffffbfff7ffbfeffbddff9ec00c36c062c36c062ccdb018bd0db36c2af8dc3fdfe75fbefbb1f7f89f3a004501490410410020070f7bb8c9ef3da0061d701c5f0ffb7ff0b3fe343580c5eff9b46cdb0a7c68db62366be1ff6ffe167fc6a366d853e378f13e6ff9dfefef1c1883ffffffffbffffffff7dff3dff7fdfc7e3337f9bf7bf8ff2fdd8ff2fbb1f2edfff7f7ffbdfaf5f3789e383107ffffffff7fffffffefbfe7bfeffbcdfe6fdefe6fc67f37f97eef1fe5f7638337cbb7fff7f7ffbdfffffbf,0x40ca0fbeff3bb847c7504a36c66d8297c34240ca3e5db86c470ee67bded083ff7ffff7ffff7ffe779e7dff7fdee1b11ffbffffbffffbfff6ef3cfbfeffbdc3b99ef7b7eee3feffe75feffbfeef8efff13ff3d8dfc4f378dffc4ff9bffbdff7b0db139a364db58dfc4f3436c4e68ef89cd083ff7ffff7ffff7ffedb9cdf7dde37ff13fe6c0044809221208482004008db621999400c6db10cccbe1bfeffe137fc685b018bdff368d9b612f8d1df139bff7ffff7ffff7ffedde79f7fdff7bc6ffe27fcdffded9c1beeee42411b6c43332e1662236d886665ffffefffdbeeffbcf79f7fdff7fdff7a36d8866658db6219997c37fdffc26ff8dc3f7fbbe32bf39cdb,0x21b]]; let ends := pivots (width 16394) 15 baseCode; let startsPilot := (width 16394) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 16394 startsPilot (fun x => ([ pack [0xcebaa2e488cacd7fc7efffffad7cf4ef93cfeea7ae9713fbb3bd77efafb5fbfb753b44c94dff0f13f3ffc9ff85fc3f785cfdc7feffc3ff9fa7cc33ffe43ff0bf7f703fcbe369fe2ff839],
pack [0x13ebedefffeff3b7ec6dfffdfbf7decffe3f9febfbebff3ff73ff969fffde3e2fffc3bb377feffcfc0fffedfef5d3ffebdffbfffbfd7dc05f47dfb7ffa7bf5cb9ffbdff7fe5fcffef883f],
pack [0x420e5a86b4c244404425e758a06480af934368a3208503b3833de76faf01bed38c1802c85fce2c8ff07a68e000e8074899f78a63c281f99f27cc30704409201e7ff00c094040dc089821],
pack [0x1fcb0a47ffe7fff3d03f258a71b195c54f03e9e389638f26cf1def37858ffc7f47ff9fdfe3233ffffff8c2519752ff8f3d69ff5843ffe3fcde5d3978f23b69ca5cbfdf3ffa7bdfbe7601e],
pack [0xd01efc82fec3ee03c7fc2ffdae7cf8eff3fff80fb80fb327b397f7ffeffdfffe887a7fdf13f62fdff653eca7d0fc7f79dfffc81f7f83ffdfe7ddb65be780f41f7ff1fddfe7eddfc0783c],
pack [0x172065e9f3eb47e6cc0a1e3d8b221883ff37270bbb0a8c3fee3ffe770f34b9cd58e98bbfb7f48f0effc7ae8e8e17bc78a8bf6bb6392fdb99f25cf1070471d382f9ddd84244410d98d9807],
pack [0x1bcb02479423db33f035a18271f197c5060bc961c1e3ae00440428090506a470c73e3c4242011d3600f85051f7507f8b34608749c257e0640c013878fa3b7dca1800df3f6a7bd23e7e01f],
pack [0x1aeacfa79403d917f855f9423155dfcf12195a6940eb771d95060108714b6612bf3e3ff376cbdd33009a5855fb59798b345987ffde97e4652e212a5a4c0bfecb6e6ec5bfb23d5246ff023],
pack [0x1e004d80af41510028388ab47bf6d349a52ef5eb7beb770dbf2e975fabff7f9fd75bbc4c94dfd5333ffad6d5334afeddb9b272a6bc29e3f808012a7ada7aa4c90a90dfab480940580300e],
pack [0x1ebaa6f50aa8ef51443754b800000000000000080008800400021005400800028a403b123220a4c8005280a4c05192200048059410418049420d00524300a00a520d8400476923ea4830],
pack [0x24000000040000000000000000000000000c004000000000000000000000000000000000000000]][x]?).getD 0) (groupPaths 8 (width 16394) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x28cffffe0000e00800000000377f04f6006ffffffffffefffbfffffffffffffffffffffe7fffffffffc1fa240004000002000200000114000400001420040200000fbfff7fffffffe201ff0ff00000040020000029001fffe041ff424e40936c8fdfffffffff0ff7ffffffffc30002000400400007bffffffffe1840209500000000006ef025c0019020540000000001280010003fffffffffff36fe5bfffffe0410c00000000094400020000024a0000a33ffffffc00380400000002be7f8060be60002fffffffefffbfffffffffffffffffb2dfbfffb6fc1f0400400040000020002000001000100000400040000100201fff76fe5ecf7d3ffffffff,0xf7ffdfffffffffe0bfffee81ffc2db51efffec118bdf60aa03681fdfffffffff0c400008000100800004289f3f7ffffffffc3029ffc21f000209f9faacb00eedf80552aa9410fffff04f85adbb777b6e8641008404ffff9c93c00aac0a5d5fa80555fa9fffff3fffe7bff003ff001fffffcedcb77f36e042c00ab0296bf57bfffffffffc1ffff7e007f83fffffffefc00ff07fe0f8000984000000016eff00516ec0001fd0c308146c881fbffba1b98fffffffbffb000001042800000001effbffbf7ffb080412a0000000000dde04b8003f8394fffc0821800000940208600001887ffff75ffdffb1b71f47ffffffffffffffffffffffe000000000000000,0xfffe06c0e8bc91001f8be33bffd776843ffffffff7fffffffffe0c4010020003ffe001fffffffe01fffdc68001ffff87ffff2800054b0001c0000000000348208001fa98260d56ae096835ff7fdfa1a7defeaf075f777dba1a7fffbf53ef7f5783e0000684801ff2264c1a60eed0c00001e3bbef800e278af0000001c1a507fffffff85b76efb6dc007ad79bf0d0c0b8840058003071dde7bfffffffffc1ffff7e007f83dfffffffffe0ffffbf003fc1fffeebff7fe7fcf81ffffc21ffffffffffffe5c004516000001fffc000078000000000079e08f0007fff9b73ffe1661fff33a4f4ffffffffffffff856bebfab182002083000000041060000000840493,0x1f80000002401f7e8877ffffff87dffffff87ff9701c45800000b80e1fff4de70effff1c0207600000000036824c007fc001c0000000000690410003f6bdf9c406603bffffffc3efffffff0fbffffff006bdf9a30400840e20c0000e20c0000104180000b80b87f7f400f20f5f80660f7fffffe0deffeef877ff6dc0d31c51c00038a3800000a28e0002aed3f7c020fc101fa88221ffc8af7bfa4f41f7ff7f4e20c000000820c0000b1effffff703f0ffe0043fd5bf5effe10ff07afee3501807ffeffffffc3ff8940b80e1fff3839dffe2e7fe0000c04435839d7fe2e3be0001527ffdc0fc3ffffdffffff87ff22bdefe93d03000ffeffeff128163dadbd7,0x3fffff000580000000006bbf00a4d700003e3e5fc0b12bd61be19fffffffffdfffffffff0e4c002093000000924c0000025000a4f74b5fffebbff003ff057dffef78613c3f9a3fffc0afffffee120ffff9dbdeffe6de00b8b65c002c00183ffffbfffffffffc1bf003fc1e7d810f3a380fff80021c10000000000ad804a8001efff67dd1f9ff7f07ffffffe0100020021041781ffe000070000000000009200080001f746077e19073d7007fffff37d580000000010418000000000003ee8ff820054807bffb02340f820056c254007fff37d5f7ff600000410600000003ffffffffe6fa9f9f63ffdffed00400803ff91c69bce1dff700a1d8000000000de09b,0x3fffffdff8000ffc0fffdff69df9c3e041b000000001df038f3800077fd8018400000000fd81e49a00015ffee3383cffff09e7fe0003bffffffc3fffdffffffe1c98027ffffffffeee00180000000006b04500057fdff7e87f800c4fc87769015c5c3dbf7fdb6f01de5d2e0016000c1ffff80060000000001db0389300002bfeffbf43c0000741c600064c9dffe93a0508000bcff7fe003caf35d00000048407fffeffffffffff077fffffffffe0da5c02fc00f8]; let hi := pack [0x1ebd7300001f0381f0000000001c80002080010000000000100040000000000000000000000800000000002049a20e300007d187180003ecbfee3000060de720df6c0f00000000000000da20050094252fa11530000d08fe0000f1e008d918c2c82300000000000200000000000080fc832e1e903af58000000000000085428a002008053910012224e04182280402014f2d4012803c0000000000069082c000001116520227a694e20d8103e928fc103aaf5cc00000038306000000000d4000018c41800010000000100040000000000000000045204000490020e301a20e300007d107180003ef638c0001bfee300006ffd060002101a01082c00000000,0x23000000000000000f4000117e002524a60000022e74209f400c01e000000000008220c3e32ffe00000038c360c00000000000855e0018e0539f1606055343311207faad5569ab000007a052424488849141befd6a180000626d3fa55334a2a053faaa05600000800018400ff000f7e0000001234000c00c3d3ff54fc290080000000000030000081fe00780000000103ff00f801f000306000000000e8100022081000060233c662b116460000046463000000000000001e24b14088f9270000000000000010a85140040100a7220024449c03829000222ca4044f420803000001c00800008a002004240203000000000000000000000001107180003ff7b8c,0x1a92b17436effe03004000000887bc00000000000000000018200a6dffffc001ffe000000018f000219fffe00000800005ffffab4e38028703800001ca01452060560d132a9503494c80080205050210150c08088824505800040a81080a8600001f91a12200dd9b0650211080000021c441000019864038ce30006421800000001a48800480188e528600f240545631fa7ffcf822000000000000030000081fe0078000000000018000040ffc03e0001140080180307e00003de0000000000000201fb8c04180d60003fc700000070000038600600408000040000029020004c010b000000000000000a94100540154e006000007cfbcc0418087c601b08,0xcd200c70001d1420003580000000200000000400048863301c600a47f1e000021090000083bc0001c0ec00000801813000318000007000001140280408000204023918c000000020000000004000000008894006402bfd6231980e3001980e301c0301800f47f4780802a90940a06399d000000011010011040000123e2003a43c72474038e0470921e44d11200039d90000204600d600015000040002000000b1980e3005e0180c0074c10000008f00e001fd2c02000000006b00885001c0067f80000000002000562347f1e000c686200011801798f3dbbca686280011c4179862480023c03800000000000400005400010000c7ef00000000ac469c202420,0xc00000f8c000018000039440035a2020c040c0001f409408e41a60000000000000000000818006006000007f69808301fda97f5b08b4800014000ff000d2020010821ec3c065c0003f000000018df000062421001921ef4749228fd3fde78000000000000003040ffc03e08230708400f0000018030000000003f124011001e000008206020080180000001020e00038c60e01e00000600c000000000fc490044007a08198800603882087800000480a40838000f0830400038c621c74103006006890780000c58b306007892088078000480a000000003c20c10000e31c00000000090160208c00000006310e31c006a28042100000ef1003703b0201820060,0x2007ffd003e00000000204201b8000c1b00000200070038e008024400003000000020013010600a0011c80030000861000310840000003c0000000000103040d8000000001118c030c180000194028a40a00200814007ff3b0370886ffa3a3c240802490f621a29147e9fef3c00006300c3060000062400660b8c054010040bc0003f88e306639b3620010c528d00180300800000350882f738c8bfbf800000000000000c080000000001f25a3fd03ff07]; let ij := (mergePlanes (inflate 11678 5835 (minus lo hi) (lookup2 5835 7 1004 9 [ pack [0x5d],
pack [0x7f],
pack [0x0],
pack [0x7f],
pack [0xf],
pack [0x11],
pack [0x9],
pack [0x76]] [ pack [0x10f],
pack [0x198],
pack [0x0],
pack [0x1ff],
pack [0xfd],
pack [0x5c],
pack [0xf5],
pack [0x2]] [ pack [0x8000000001ffffffe06810c1e0001fffff800218fffffffffffc07ffffffffffff00003fe11701043090020c14800040187ffffa0807000003fffffffffc8408007fff1010000000080020020000003fff800000007fff00000000100080180080ffffe004087ffffffc3ffffffffffc0800305380000010387ffffffc000d14086ffffffffff00004087fffffcbe76e7fffe801000c0874087ffffbfffffffffffffffffffffffff5557fffffffff81ee01f87e971dde18d7e2020434009f101021a004efffffffffff02000c01a043ffdf02180cffffff800ffffffff4ea5b2a70200516c087fffffffd12f87ffffffffffffffd557ffe0b9e139ffffffff,0xffe0e000007fffffffe06200632eb78e3dffffffffffffffff8e00100370389c70000038300cb010000003800800800001c1c00001d43f3c1fff5c004062007f70000007ff000001fe4000007ffd81c7ffc2000001ffc00fff8fc003c002c7e003c003ff80007ff04000003ffae00203ff0003fc00de2cc002242bf02ffffdabfff89007fffffffffff21fe20002001ffffc4803fffff0c650608c400a001006f00303280100cf02105e0060635fff98da9fffc1fe04c7ffffffe7f80180dba071e0070005b70003001fffc02000b7e0006003fff88402043fffffc0001fa007ffffe0001fffc0020438eef7ffc000000100307ffffffffffe000000008,0x23e5a242240000ffffffe1070701fff8e0e05e1c35dcd2de4d3fffffffe003fffffffe0ffe000c0027310a001007fdffb5fe5fc00300ffe001800670e050008033b97fffff47bbfc0ef805fffc16fc000c007fffffffffffc0400810ffc7168e000fe10156fffff80007fffffffffe00007fffffffc84080bdc07c181ff003fbf1c370ffff900800001f8007fff0800800000000002b5effff00001ffffc132e75cfffffffc3dff00104e01ff7ffffff826104c003ffff18001fffe09ffff87fff01fffe09972ffffffc000fffffffe030807ffaffffffffe10],
pack [0x248900017fef9f954d0017001ab6d44a75600ab76eed6dd14806ab5b7f55bc0529001e000000000000000000000000000003e8ffc99e2c00000000018fcd58000010101800e1fe4c60072221244000238af7bf80004715455ee9f739e7ff7f244c9ff0b082c48993e4522649131375eec228264fe02fc78ffef5d00042ebf7874ba5ff8f80040bf7920b626effffdbffbfff5ebbffdbffb3ffc9fcdffbf909619093267324993ffff224c8167cffef55a23d7ef23fff7f39bf7efb6fc0cdfbf7db7e3c8870e7121cfdfff3fe5fbcbe1ffde5e25e7ffffff905b137ddabdf6bd7fffefbbffd9ffe6fe412d8484b08030ce601a7ffc00158409da73ff3fc9,0x134b10004e9ffdffffd77e760620a63269bbfdd9fe79df0ae77eb9e2e70d47370981c701fb578f77df092221227a24a8aa24a6bd3d2a54af8205ca800bf1138864480701f7df8007abab400420658c01ffaf8000f6269620017f001afce1bd1cfefe893d46c003d5f8001ec4d2c4005fc99e4003624017dce23f57690800fe8a987f00007fffd7dbb776db7460002001fffe59103ffff934500c640200000020000007001000800001fefe52ee33703400f985a4fffcdfee0c000000007f80d80dba130e74f223fff91179220001ff547fff626f2c40003fead534ffff780208055fb7fef800800000825dbc8eef5ff80044802afcebf7fef97fef8008001020,0x7bfdfec6a6a6adadd7ffe90717111588e0e06f7fd5dcd2de4d33fcf3be0082bdddb6e88000083f5753359764cac80702fe807fe09b01c264efeaee72e8bb265643b9fc54c76bfffe6ffdc80000fffec4de58d56b6ffeab7cc9ffb54d2f47168e104080b656dffbe002055bb776b6e884111610000018fcd5dffdbfe6e072000dfbefff4000100c13002004680001841d8984b14715ab5eff74f8001ab6a3acae75cbf797ef3fdbcf00e20107f7dfbcbc5900493c035768200017ef0a255da05fbcff7ef1e6572ba55d53eadffffadd6832a2781f6b9dfae787b],
pack [0x100001044f6017fef8000000000001ab6d40000000ab76eed6dd00006ab5b7f55bc4254c0000094e8006dedf3690049052000000208070400400000000000800807800035248152000020a91044444880000000000000000000003fcedd6ec07e5a356e9ffb671ffeadd3f55ab74d5b508a113dd7d9b01fc01810010dd3ffbc000838bba5ffbf9ffbf0083a0b625718d1fbffbfffa15ffff0083bffee1bdffbf9ffffdadbb77bb6ddb5557bb6efff7e81f1ffff80000201e6281569d38ada60ab4e9c56d316ad7af75b5c228c4c01ffffffe0fffa9dffffff800d7ffffffa9422945fb327fea6a5dfff7ffeed1f884b0ffbeef7fdf7ffff00a5a561c7bffbfed,0x201020000000000000577e711896080014000019fe79df0ae77eb9e50840a848a050000000000000008691149181824611120000000000002c0000000008204088900000000000000000001b4c881000000000010040204000000005010802a1010060823000000000002008040800000000000404800002150400000000000290000000000057dbb776db742001dffe000019100000003440000050000021564cac90718b85524a904000000000003400018250039c02e00c00000000bfa41a924740aa0070041b7222324400000200836e040640800000400000000178a472000017fef9da3a000000000000005ff8a9912000000017fef97fef9da3a00080,0x208000400406adfff8001a983072ff7000003163e8002000823ffffffffab7fffffffe8fffab775774049d64dacffaff4bfebfe99b53ffe4eeeae80208eb26d673b883bfb82c479e61bdcdfffdefdeccded9ffffffffffffc9bfbd5dff80000076dfe1b7217fffff6aeffffffffffe84117fffffffd8bcd5623dc3fefffef7f7fa2f8fffffb525332a7f846ffff3a4559995b347154000017400001ab6a00040000bf797ef000bc000090000005fbcbc2080a200035768000017ef14455da05fbc017ef000200ba55d500000000add10c44c80002b9dfae7880]] [ pack [0xdff1fffff800001fffffe3ffff800000007f7fff8000000f40000000000000000000000000000000001456807050610c42c5a01c100000000100fffffffffffff80000000000000000000000000000000000007a7ffffffe0000007ffc043ffffff00183fffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xda270a22a3db75bfffffefffffa4affe2fe080002b5b6adf40000ab4007ff0000055bffd5a003ff815b456807050610c42c5a01c16fab5bd5777fffffffffffff80000000000000000000556aad6eaba25fe1f7a000000000000000000000000000000000000000000000000000007b4f00000000000000000000000000],
pack [0xfffffffffffffe000001c00007fffffff9ffffffffffff00000054800000000002a4002a40000002a5456807050610c42c5a01c09054a42a8880000000000000000000000000000000002a955291545da01e000000000000000000000000000000000000000000000003f80003ffffff803d0000001f20000000000000],
pack [0x200000000000000000000000000000000000000000000000bffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008580000000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 11678 2699 (minus hi lo) (lookup2 2699 15 437 26 [ pack [0x6849],
pack [0x4ac3],
pack [0x280f],
pack [0x1020],
pack [0x6bff],
pack [0x11ff],
pack [0x700],
pack [0x78ff]] [ pack [0x70d6],
pack [0x3e241fa],
pack [0x3475054],
pack [0x108601],
pack [0x16126a1],
pack [0x30cf26a],
pack [0x190c2a1],
pack [0x26f3d5e]] [ pack [0x9fefe4fcbed4fe3fe7ffdf3f2dfebeb7f23c7182a7ffc6e9f2d4d28fff3cc54101d01f7e9f0fe307fff08e823e066721fe2843ffff1873e530dc5f59c401dafbb9bf07fbfcffe27fee8b41d0fdb8ffffb7830629d9cfdf02f08cfdf67effe39fa562d19a4015554ffff82b30666001ff210090003fb975ddc20264973f86fab6363b81c504604006f3e331fed3f99fa80304f69590e3febef1ffaae1bc50ae6f829119ee4b02b9e7fe1f7829de95d97edfb202725ce7f1f8401b808098000600000013002cb81b80c670ecce3fbdc25c06f83c7387fee3000381aa02620240660c07d12300000100324004c0100bc063ae999ff9f023e7f05c07ffe39c3efa9c,0x444b193fe3fe963f01887fcfcd77d83b3f3ae00000f9c849644ffd3ffffe0266c1c3f847ff9e01612fba20010cfb88dcedb5f9fd8fff66db40533bff3dfca2006dbc8c96450200930f9fb149c95e3e7ec53],
pack [0x60101f83612f01c0180020e0da01616bf230018227fffeb801d4d28c1f2cc541d59f3fd380006031c3108ce2800040210e20463ffffef00303dc5dee7fff7c4fb9b1d51aeeda3944778b56bf279c33f6c8687fd0277020fd0ff3021b810aa3fff5fedffeffdfffefffd69dbd67fd9fffe6dddf7c69fffabf530266822e067be8000581c40421dc890f0000e187f7ed7ffdfba7ffffeefee6f02fd5f2860c1ffff12ae791f6c70a082e61fc29ffb5f874da02027048b538ae20001806001820008019a0031340001c000017fe3fb98900e21f28400783c0300381aa43f0e22bffae2bf02000400c0080868800c826707aebff9fb9e124623e00e783c200300fdc,0x554b1931e23896287da81fcfcd77debfbffffe9a00fd58e9644ffd3ff78fd3fff53ac77f4fe7fdf0394620010c1b88042bf806f00622fffbf8f7ffff3dffe7007dd59c964502007df9f95ff73ff1c1813bc],
pack [0x9bef84a4a6d4f03c0795df292dfaa6b400300182269640a80000010c1f2cc55102101b528000700ffff08c82000040210e204212df08700100dc5a194000824a0011051a248a2044668b41c0a5b833f6bfeb7f28013020fd00830211810aa063f0bedffe97caafe1aabebfbd63bd9e18e19ddc70293edff7d302661738071c00c1c07e3effbe6370020c0e808bf99da80100fe959013ffbfefdfdd3fffafd8602deea61349fdff5ad2fe7f855e5fc7dfbe4be37f1ee730a800000000000000000000000000002000180004c9c7fb8000031809c00602c400000180026200000000041100000000000000000000024062aa996786e0a06230000003ce00031ab6,0x7f0b9831e23e963f001718c30c27debfbbfaf41200d148a160433c08ffffd3fff5f9ff7abc7f897f7dfbdffef304772738020002706766c64fad20033ecca004631683c627fdff1109991141095c2664453],
pack [0x410048061240000004020201a056168f000000007ffc4a800d4dd7000c0c55d02101b52803010080210808000000006000003ffff18700100dc5f594401fe4fa9a0f80713a41d801f8b57ffa7bb33f6b79786289900000000800018000ffc607a9d5ffe97caafe1aab96242a222600021221000293805d1e20264173f86faa400220007057260048240018083f99da80100f69f9003fee6e00ff732865c3860233aa611400008002e0178015e00c10e8e0202721cf736a800000001000020000000000010b8100080008cc807fdc4800318c8400602c4000007c043f202000073241100000000002000000008264062ab9907c0f0207a31800003c200010a9c,0x440b1ec01c009628001718c30c27d8301b3ae00000d1480160730ec8370e2e068a00c0c20006014e6903dffe00e000dcec044100082266c2400120033ccca0006114808604fdff93099d114f09f20010010]] [ pack [0x3cfffc0000e1ff80d0ef80e00038532fbbf37ff1f7373a00e6071ffc9efdff47c0000000000097f0de228200003e1dff780ff87f7fd7],
pack [0xf7cc003f227fe006c03e03f7f87ffd32fbbfffd91f9fff801e61700007e7dc013c000fff040052df01f1805c00081e20084e007808020],
pack [0x10bc00003fdf0000100c0c2701f9c00000003f8d8e18f7bdff01e8a003007dc08800faf000000005e01e007800fa3ffcffbceffffffff7],
pack [0x118000010dc03808018007fffffc0026e0608420200180003e08000dc00000ff4bffa41e01f3a82000001e30040ffff800007],
pack [0xc006000000000000000000800000000000000800000000000000b00009610c00065c000800000031000000000]]))); let yx := (inflate 11678 2699 (minus hi lo) (lookup2 2699 7 416 10 [ pack [0x0],
pack [0x7f],
pack [0x68],
pack [0x0],
pack [0x7a],
pack [0x3c],
pack [0x26],
pack [0x58]] [ pack [0xd0],
pack [0x3ff],
pack [0x29],
pack [0x3d4],
pack [0x21c],
pack [0x24b],
pack [0x0],
pack [0x3f7]] [ pack [0x400605818040e03e06a001600041800f03ff1f3bfffc4e9f2d4d10fff3cc5510250147e9f0ff30fffe082803e062700fc0803ffff1873e530dc5d40c40158fba9bf07fbf4fdc23bce8b40107db8ffff80004003d8cfdfbef08cfdf67effe063f0bedffe97caafefaa809d306a219e1fc81dd0c13fbf5fffd61eec3f7ffefab4c7ea0e395a440256f0cc3f0e18b08da80100ae10801041010e407f137b5eb8202bbfae3f09ffffdffcff4fff905fcfdfff7be37f1ef3f1f843dfe080bde38600000013002cb81b809870a80007ddc25c07f819c3823ec7000380bf98000240660c00c02300000100324004c0100b80012c0007c0f0a3e7f05c001fce1c07f808,0x7e1fb83fe3fe961700177fc30c27c00b3b2a006777d3efc3fdc33c08fff011f841c1f93abff8003f7ff9dffe33e017feec07f903f8ff22c24ffe08540cc0189de11ee7c6effdff830787b048c002181a810],
pack [0x68300240404c0180651060900640403f2338ff37fffc7a80cfef38c0324fd7103905f5280c010cfbfeffc8b41f858f90237fbffff1870190cfffd404401594bfdf1050bd8f620442effc01025f833f68000000698f67783b08f6777b3bfe3fc75dedffed7ffffffffc001306e6001e708001081a9b9a5d9cffffffffffffea4002271c1a0c801248040010000b08da80100a6108000401811b0775e02fd7a22a77aa6110942f9002c014c7b9000cd2fce071efafdfb30a90fc4652067e389ff1fe24cfc40ba3460800c8801ffdfc023031808406202ccc183f0bf98000a90660c80c424ff8ff2ff2d38733f0380078210007fc7f4786230230003c20301082a,0x75ff79306208f7c001c89fcffd7fe00b3f2a00657ffb6f7fffcfcd3f370000004102c00743800000a9002000cce468ddfc944100082222cf485218dc0fd0189be794e6bedc0200830185104800020614413],
pack [0x410048061200000004020201a056168003381f33800000000d4dd7c1fec041d021004000030700ffdfffc8b01f8583f0e3678001008000100dc5a190000a605a9b1fd1ff7fe3dc4718b57ef82bb00003797c62a99c657aeb00c656e32b01c03aa23c0020000000e0039ff72ea22e61fe937d081009d5ffff61eec3f79f8000401e20e3f5f36601482400f808b6910000000588f1013ffffffbf80208400086000040000497fff002e017fff905fcfdffe0be37f1ef3060003c4600125e3a93f1fe244bc50b8000080008cc8002444800000c0000400000183f7ffdbf20000667f24d1249f8ff2bf2518712f0ba4078011990040100018018000000000000200,0x7e1fbef1fe380028000007000000183b2010e06577022743fdf032c0c8fe3ffecb0038c80ffe017e54fa000033e017dc64064102780146000fff2857300cb89d800267c6ef000092081c010f09f20010000]] [ pack [0x5fd0381499fed3ef4f27803ea000000000020000000000ca0247fdffffe0e09ee75574bda000035e01d07b521d5bfffc01d50fff],
pack [0xa403814995243ffffa0000000200000005667bf9fc00335fdc000000013e1bff8abffead0002c6105ff84ade2a4000000200007],
pack [0x7fff8000001ff00000207d8007e00000000838000000130161000000000c3ffc00080000000003fffffff50fff],
pack [0x18000000000000000000000000000000000000000000000000000000000002000000000000000000000000]])); Veto.mk 11678 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1a7fe,0x1a7be,0x1,0x40],[0x1fe3f,0x0,0x0,0x1c0],[0x1a63f,0x59c1,0x1a7be,0x41],[0x59c1,0x5801,0x1a7fe,0x0],[0x1c0,0x40,0x5800,0x1c0],[0x5980,0x1ffbf,0x40,0x5980],[0x1a63f,0x1fffe,0x5801,0x1a63e]] [8, 14, 32, 50, 69, 117, 121]) (let caps := (lookup2 3127 7 426 15 [ pack [0xe],
pack [0x39],
pack [0x42],
pack [0x7f],
pack [0x2],
pack [0x22],
pack [0x10],
pack [0x2],
pack [0x32],
pack [0x2]] [ pack [0x3217],
pack [0x3a06],
pack [0xa00],
pack [0x7e57],
pack [0x20],
pack [0x7aa3],
pack [0x522e],
pack [0x7a20],
pack [0x3fbf],
pack [0x2000]] [ pack [0xff95021e583f7ffffc18658478a721edd90abf8200001000000044787d755000000101075fe05dfe9140082000641fee7ac0c08fa8bf7df651905bfcda40f7bfff0110206a29977d77577f99d4dbfff60e041a31a9bbff6c002abe0000000fffec0c431741ecb7dfffc1406018042000000011d71bf3a00001100000ff00ffea07f7ff7abfffffd20add4b03dffeb62528850104000002ffff911406880fff8080000fff874cbd7f8200400240003ffec078862ee59842204010081804000800000031fe001ffe3b51befbe880000000ffffe44649a183effffac49d9383fdf70100000000800810bfff91146a37c371517c001240002040000408000080000f,0x4dbffe82a1c1037bffff8d02c01c08049da2005603ffe28a20541006302fffa232c1522cdcfee357ff61a0024641fffc80cc6681f9abddeb00049040080001e0520cdeffffffd1c4338e307ffa6f1000800effffff52429aa8f83fdfbf6eff1004400000000a002de0d269e19ffc010081000000800000f27f9500bc83dfe99622f05000009b4f],
pack [0x5f321feffa30000e5ae587cee70101190a06820056312b5500fc44c0f010a455950be650f1c08e91008860107e3ecc228001fa2a013d861183834c0266c580009990216ec114e17743409b543a30360ee72231a838ff080a1abe00018d40302e6e4397f6c8a71f43434a625906235aa48314000270b502211488006f11afa106c7df662fc0807b5afd5fffdafeb13428c52ba6f22212a080197667bffcf0a0eb400000076fb477f21368a27db90000e0fc872ff510412a44bb88992c800b772116347e040000bbdf8ccb485010010028200656d9efff2c0002e6dfdfdff5d349fc8944289f0a14a000d3b47a7fef50010400b26f4ca545fb840bd180b75255,0x483000f2a1e8f35ac0009d12c2a3a00099820042040013ca2073700600200037b2c14ec08402e55053619ce046400c0ed6cf6fb6e90ac521002c9ac02c58a1e0000801f6000015e533cefffbea2d70c48000c0000057c6dbbbffff9f2c61f5b066410206b30a22a400700807ff980102c11acc0000828053005730bf5f1009b6a0100002319048],
pack [0x23000a83ff0000002000188bfff4f1eeee3f8000000000000444071f7400000000102d8e07e87ff40080000641ecea3fdc10fe0fdfb87ffd0134d5c000540000080000a3ffc71ddddc081ff1eb02000041ffffe3e7f8ff00efdc0000000302002008081ffe71fe1fc000018000000000011147f77000000100003ee00bfee06f7cff3bfc0802850201503fffff02f6a000000000005a080004261360ff880000000000023be7400004000400000000004010165ffde0000100000040008000000317e000000008decebbb80000003e8200010904c03fe000022424d83fffb0000000000000000000040a0100bc3ffff780000000000000000080000800005,0x68f00030000003ffc000000000000ffff803ffdc0000004000001ffdd83000018000023fff0203fcd2000003ffee0c0a06030101fffeefae00000040000001fb9e0dd1fe000000010040d07ffeb700000000e0000001044113783fffec71fd000000000000000006005e8e069ffa8000000000005400011e8002300303f00020bf5770000001d8]] [ pack [0x230024630e814ff9f0039fe0171fe060789088417241de8f19ab0a029b807718de1b283bfedee426ff80097c3da400feeef07f07903],
pack [0x200056000142bbc1045290017c2b008640eccf968e9ff5cf1c118a01106064d8c1329fa54b7ef7e610042000511fff65b5094009ecf],
pack [0x24e0a2470e205006088a0012108a0450454203ad703e0438634a800303c104201c14638414840441f0408070115b1f60ace200b162e],
pack [0x400a00400000c0000006000000000400000000001000000000800000000084000000002801888c000040d000000008800008000040]]); let marked := pack [0x40e00000000000000000000000000000000000000080000000000100000000000000000000000080000030200000000000000000000000000000003020000000000000010000000000000000000000000000000000000000480089000000000000c08000000000000000100020000000000000a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000000000080000000000282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000000000000000800000000000000000000000000000000000000000200005200000000000c08000000000000010000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 3127 [caps.take 5,caps.drop 5] (inflate 3127 2408 (pack [0x7dcfff4fc7f0000ffdfffe4ffbff5f3fffe7fdffffefffffffffc7b37feffffffefffeb81ffe8fefffffdffffffe9ba7fffefffffdff8fff7fb50b7dbf0cc000ff7ffffffffcf3ffffc07fbf36801ffffffffffe76e79fffdffffffffff0001ffdff7f7f7fed36e3febf9ffffbdfffffffff3cff4f5ffffeffffffa4ff36fff8fddff7ff000057afdfebfc2fffe9ffdf7afefbffffff00007fbd9ec9f3f87f7ffff0007fdcced07dfffffdffffc001fffbfefeffffffdfbffff7e7ffffffffffffff33ffe001ff72e9e6ffffffffffc0001fef6fb3fdfe0007ddbdb3fc0ff8feffffffff7ff7ef4000bf5feff7fdfffffbffedbfffdfbffffbfffffffffff5,0x7ae001cffffefcffc000ffffffe3fffff3dfffbdfc001fbffffbffffdff0007e7fffefffff01fefc81ffdffffffe0005f9fcfeffbffeaebefffb6ffff7fffe7fbffff08e00003ffeffbf3f87ffbfefff7ff1a00000fefbbeecffc07fecf09deffbbffffffff5ffd21f6f9e19e3fbfeff7effffff7fffff5d807dcffc7df01fdf7f5fffffff65f8]) [ pack [0xa3f8277981075fffffff87ffeeb39c12e7ffffff795efb8daf7149dbc952036ce78f3eba810ebcd5391c06c9fffeb35e7fa6efc314cfcffff76fe697fff76fdefeddf53c3dcb267ef5f7001fff1808aefe3d82ffb7d8f374267e0007ffefe7e10fc6f06fcc7e90afeb8ffff9fc7efeb7626868ffdf7f3fffffff6bbe7ffb7bed440c80ffff3fdb7f2ddfdffffe3321741008003f080eaa463fa014d01fc08f3b10037ffffdb37fff38feb98f57200fffffdfddc75ed963fed53fa02830dd407ffff3fdfbfb7bef495c7f8260c37506800836407efca770581b40103fffdeffb9ffffd89edf7b2401173e65d5fff3f1fcfff323a3bc1a637d2631d27d043f9003,0x3fff2c9b96afffe490eb5fc7d7fe824fff1b05779440bff7ffeffefafffbfffffffb8ffe7c7cffe56c39bbdf19],
pack [0x5c27dfbfffffffffffffffbfbffdebed7ffffffff7effffff79fbfffbfeffefffeffdffd7efff3fedffbfd7fffffffeffffffdfffff8ffffffffdbfffffffffffffffffffff5ffc7ffcfffff9fffff5f9ff3fffbffffffffffc7ffffe7ff5f7efa7fafffbfffeffff67fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedfffffe3ee5fcffeffff7fffcfffbfdbfe4dfffbfffff7fffffffffffffffffffffdfcf7bbafffffffffffffcffffbfffffefffdfffb6fffffffffffffffebeffffeeffbf7fdffffffffbbffffbfffffff7fffffffffff7fffffff7fffbf6fffffcdf9b6ffffffffffffffeffffffffffffffffbffffbffff,0xffffffff6fffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffcfe77fffde6730e6],
pack [0xbbfbbf7f8101adfffbf72012186fb2533fffffeffde584e35f014ef7d859cb1ce47e084645377fc58687d631fffcb3ce7fa6efc310e80ffff5657387fff565fa7e5ff43c3dfb074107410010001803a780f00081d018f7710740400401e069e147e37a3e050e1ced09bffff8341e57922000002b490907d4c7fa2200e7fa0181452e88ffff3fdfff69d35fc77f1b61745dbd02036c1eb359bb2e00e01fc2dfbb00037ffedfe1fc753c918b1bfe29005fffdfef3effda23fef9063f8e1098447fbfd3fd72cb39c77f5d04ce32c37510800204447eee43d0501900403ffb5e3eefffff7ef37bea2e011cde0103e5e3f1f4e7db2ae80534eb3dd635126914369103,0x3fff0c03c783ffe080791fc5dffe86efff0a0727905ebff0483faf8815a848ffb7e90fde7c7cffcc2c2b9acfbb],
pack [0xffffffffffffffffffffffeffffeffffffffffffbffbfffffbffff3dffffffff3bfff7fffff9dffffffffffffffffff3fffff7fceff7fffffffffdfffffffff7dfeffefff7feffbfffbeffefffffffff7fefff7fffffffffffbffffbfffbffffffbffff7fffffff03ffafffffffbfffffffffffdfefffebfff7fffff5f8ec5febbff77fffffffffffffffdfbbfefdffbbffffffffffd7fffffffff7ffffffffcffffffffffffffbfcf7ffffcffffffffffffffffbfefdffffff9dff7efffbbffffffffdffffff9bfeffb7ddfbffeefffffffffffffffffbffffffffffffffff7fffffffdfcfffffefffffeffffffffffffffdf7fffffffc6fffffffffbffeeff,0xfffffffff97fff1ffffeff7ffffffdffffffffffffa1fffffff4ffffeef7ffd6ddff7ffffffffffffff7ffffff],
pack [0xffffffffa9a7fffffffffffffcfffffbfffffffffeffffefffffefffff9fcb7fdffbb8dfffbffff9ff8fd6fffffffebffffbffffff7fffffffffbfffffffffbfffffffbf7ffbfbfffbfffcff77f7dfbbfffffcf7fffffffffbfffe3fdfffffe147f37b7fcffe9cfffdfffffffff77fffbfeeeffffffff9d6fffef77dffffffd3fff7fffffffffffffffffffffffbfebfffbdfffffe1ffb7fbf2f52eb1ff6dfffd337ffffffffffdff7ebffdfffef55bffffff7fffffb6bfffffefffeff7fffffffffffbffffffffff1fffff7fdffffddf7e65d7fef7ff87e5b73503ffffffdffffffff7fffffeecb5fffffffffffffcfdfffffffffff9fffffc7fdffffdfffff,0xfffffffcfff7ffffff9dfffffffffffffffffbbfff7fffffffdfffffffffff3fbfffffffffffffffffffffefff],
pack [0xbbffbfffd7ffffeabffde38e1ffff3773ff55ffbbde384f7ff8cde3dd87bff902077474e7771df8796e7ff37fff7ffcdfeffd7c00ce00fffdffdf377fd7ffdf3fbcffffff7fee701e7080700001af3ff0ee203085018f7f1e70041c021fe69fffffffff635afffff3fb3fdfffdfefff275797fcfecffcffdeffffff3dffe85bc033e18fffffffefff4d37fc33f0f59f0ddff2203fff7f7f9fbfee96cffcbffffefcb7cbffbe1fc3c0c118b38fe39bc5feaff6f3ebf8f97fbea819f878cbc147fdffffff7ffbbc13f0f607e1eb2f050ff421de6ffffcaffefefffeffffb7e1ae7fabffef1f8ea3f34befe120ffdfff7fcffdf0a5bcffdfb04d43d7bfbf335017f,0xffe8ff83c71bf11ff07ad745ffff84efdfffdf7ef3bffffff83fefd9f7e7f9ffffff7fdffdfcfffc2c23bcffff],
pack [0x4c075f807ff89cdf4f867e6de3006decc79fefcc139b7b3801ffb101a7e434ef3b8cf7bdbec8107e697829cc016fdfb36374a03ce317f005bfbf4cee061f864404200243c00418be18befbefffe7fc40710ffd7fafa7080e18bfbffbbffb941efa1ca587f2116730f64a030fc3c9804cced7d7b032f0f63b10019ccf0005fffeb8f177e061f0e9009b280038a0ec878ba6d7dffc93e94cbfe4dbff3fe03d7ffcffffe3c786fed3abcb7f76e421d6fbfd5f7d9ce11465dfbfd7795c7763e3bbf03e1f0e4c0484b8b8ee9b71dd0f8eef7fbffbbbdffbb40fa7e4bfbffabefde795f7de05cd8455d1fee101fefd070f0eb320acdd7673c776c2ebfbaf8ee8faeefe,0xc057fbff38760e1f0f66383a0800799061f0f4c12ca1c10f87a00067c81786c64004f821c383003393d6673066],
pack [0x440447b9ffff5fffffffdfffef914cacc3defeff735ef39ca57bb9db27e634efff8fffb9aaceb07e797829cfefff7f7ffffffdfffbdff25dfe7ece9fdfffffdffff17fc8bfc5fefedcf7ffffffff2c56fd1dffffbff7fafedeffbffffffdd77eba4ea4affeffe30ef24fe3effbfbacdfffd7d7f57ffefeff3e73bffeffa1fffffecdeffc7dfefb29bfeffc3ce4fcbf6f6242fffc0bea2ca640d1ff9ff77d2f3ffdfffbfeffffd3f7ffbf7ef7edffebffffffbefbf77effffffdf7fffffdbefffbfdfefdeedfdfffeff9fcdfbff6fbf22fffdffffffff8f91bc8cffffffffefdffffffffbefcdfbffebe5fffbe7efeff7e7fdffee1524efbfdbffb6491ff6ff83,0xc2dfe7ff3eefbfffffeffffffffffb1f7ffffdfffffff1eff7e75ceffabff7deedcd8e3dfbc76677f7dc611000],
pack [0xfe9dfffffff9adf7fbffbcf77b4ebfdfffffffffeffffffa5af77ff6fffdfffffdfffff7ddff6fffeffffffbeffffef7bfff7fffffffffffffffbfffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffbdffdffffffffbfbdf9ffffffff7fffffffffffffffffdefffffffffffffffffffefeffffffff7fffffffdffdfffff7f7ffffff3f7fd57ddffffaff7fffffffffffffb6f6d9e53eb69fe74e501d2fff6ffff73fdebfefe6dbfeeeaddff56efffffffffbffffc3ed7b3ffbfff7d5bbfbbffdbbfcdb3bc7fafe7ffbfedffffd97e12aaee61b7abbffffffffffbf6dedf8797bffddd4aa59cab548e6d439fc53b7c,0xffbdf7ecffd97dbffd9bf7ecffffff735a6dd93ef7fffdfbfecfffdf7fffff39ffffffbfffe7f7fffffdd4eadd],
pack [0xfffbfeffffff52aab55dc38cfcbf57bffca5555a8ca33f6bfebef76e5b3fdf7bdffbb8f3fbdfe53bfffefbfffab36e0dd6dbdfffff7bbfeacaddb374ad6addb3fbdfbffffffffbddfbdd5ff073e7ffe9f75ffdb7fffffffffbfffefddff5fffffdffdffffffffbcffdff56b56ef37fbbbffffdcfcdfff9c6fffef359ffffffffffd7bb4ad6abb6ff74dfffd7db77febddfff39cffff7ffebcb77fffdfffff4fde7ffffffff1f2ddef7eefdef93fff7e945149cc34435fd5b6a97e5bbdf2ddda5556abbb7fbff57c333f7b6effcb377ff71ffebab6f4bfffffffeefd28a94e791ffffd19ecd15d15de320edf5ffffff4fdf77f7bdfedb9dff2dceddb7ffcb7fff,0xfffffffcfbffffffff9feffff7fffffffffffbffffffffffffdfffbfffffff39ffffffffffffffdfffffdfefff],
pack [0xbffff87ffe7ea96572bb9cf3fbfffffffa52b2b7625cff9ffdffbffe77bffdf7dff7477fff7fefb3fffffefff948dcb22dbb7fffff3fffe525bb0cea5ae5bb9ffffffffffffff8fffafffff7fffafffbffff7f8ffbfff7f7f9bdfff83c0bfffff81ddff8cffefcffcdf52d72ddf67ff7f57ffbcfffb779c6fffe6fc9fffe7a2ffff3ff25ae5776fffbffffffda77fe8ffffff9fff5f7ffffef7ffffffffff004e5fc0cb9bb012c1df7f7ffbfffbfbfe4aaab633fe9bffcb6d57fe0397f67ff92cae577b7ffffffc87effb2edfdaffffff9efff96d8ffffffffffffc955abd17ead75d11e7fb7fffffffbfffe5975774cdf5377b7fedb73ff2bfbfdbeefdafffd,0x3f475bbc3876b6eb778deffff7ffffe5aeb77bbfdfde1675bbd4ffbdf7edbf39bffbf2ce9dfcffcdffffffff7f],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 3127 44 (marked) [ pack [0x7ffe7fff9ff],
pack [0x2fe07f839cf],
pack [0x503e001c000],
pack [0x60630]]),(inflate 3127 44 (marked) [ pack [0x0],
pack [0xfffffffffff],
pack [0x2fe07fe3fff],
pack [0x0]])] (inflate 3127 44 (marked) [ pack [0x2fc07f839c7],
pack [0xffdfff80008],
pack [0x0],
pack [0x501f8000000],
pack [0x18000000],
pack [0x8],
pack [0xd01e0000000],
pack [0xafc07f83ff7],
pack [0x20007f808],
pack [0x1c7],
pack [0x20007c630],
pack [0x20007c630]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 1019 47 (pack [0x2000001000000000000400000000000b000000000000020000000000000000010000018000000000004000000000000000000040100000c02e0c002900000040000000001c0000000000004010825180000000000006000000000080000000400000000110000000080000000000000000000020000000007]) [pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7ffffffff800],
pack [0x7ff],
pack [0x7ff],
pack [0x7fffffffffff],
pack [0x1fffff80600],
pack [0x1f0],
pack [0x1e00007e000],
pack [0x1fff8071800],
pack [0x7e1f07fcf9cf],
pack [0x7e00fffbf83f],
pack [0x1e007830630],
pack [0x7e1ff87cffcf],
pack [0x700000000128],
pack [0x404],
pack [0xc0000000000],
pack [0x4a0004408000],
pack [0x7fdef776dcd7],
pack [0x37b9caaf72d2],
pack [0x420110928],
pack [0x23739b8a23bb],
pack [0x5cef7dfdfe45],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7ffffffff800],
pack [0x7ff],
pack [0x7e00000007ff],
pack [0x1fffffff800],
pack [0x1ffffffffff],
pack [0x7e0000000000],
pack [0x7fffffffffff],
pack [0x7fffffffffff],
pack [0x7fffffffffff]]; compactArchive 12 1019 [rows[0]?.getD 0,
rows[1]?.getD 0,
rows[2]?.getD 0,
rows[3]?.getD 0,
rows[4]?.getD 0,
0,
rows[5]?.getD 0,
rows[6]?.getD 0,
rows[7]?.getD 0,
rows[8]?.getD 0,
0,
rows[9]?.getD 0,
rows[10]?.getD 0,
rows[11]?.getD 0,
0,
0,
rows[12]?.getD 0,
0,
rows[13]?.getD 0,
0,
0,
rows[14]?.getD 0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
0,
0,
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
rows[32]?.getD 0,
rows[33]?.getD 0,
rows[34]?.getD 0,
rows[35]?.getD 0,
pack [0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f206880000000000000000000000000007fffff87800000001f0ffffff00000000000000000000000000000001f8],
pack [0x7ffffffffffffffffffc400000000000],
pack [0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802c000000020001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x1fffffeffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301800000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x7ffffffffffff03fffffdffffffffffffffffffffffc89fffffffffffff7ffffffffffffffc038ffc007fffffffffffcbfffffffffffffffff007c03ff00bfe1f3ffc0fffffc1fffffffc00bfffffffffe00fc77e0007fffffffffff7dffffffffff800000787fffffffe0e800000fffffffffffffffffffffff9ffffffff05],
pack [0x7000000000000fc0000000000007ff0003ffffffff037cfe00000000000de00000000000003f26c03fff7c0000000003300000000000000000f003f200ffb0040c0060fffff3dff800003803fffffffe010883e07fa07ffffffffff8fdfffffffff0800000003fffffffe01000000c00000000000000000000027fffffffee5],
pack [0xfffffe00000002000000000000000000000000000e0f80000000000000200000000000000001f00000403fffff80000cfffffffc00000000000c01000008c1900c0000000000000000007c400000001800fc390000f0000000000007000000000087fffffe7c00000001f07fffff00000000000000000000001400000001fc],
pack [0x1fffffffc000000000000000e000000000001b0001ffffffffffc81ffffffffffffe3fff3f3ff000000007fffb400000003ffffffffeff7fd180c00300083c1f00000f8007800038300000000079f0500498008000000000078e00000000047fffff980000000018f7ffffffe000000000000000000000a000000001a],
pack [0x30000000001ffc000000000407fffffffffffffffffffffffffff1ffc13ffffbfffffffffffffffffffffffffffffdefbf2dffff7ffefffe3fffffff7fff7ffffffffffffffffff73f9f7fff80000000000483ffffffffff8000007fffffffffe7880000031fffffffffc0000000003fe0000000002],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffff000000000000360000000000000fc0ffc0c00f800000000004c000000000000000031fc0fe7f3fc0fff403ff000000e000ffffc7fc0000000006ffcc7b87fffffffffffffb7e000000000380000007c00000001f70000000f8000000003ffffffffffffffffffffff],
pack [0x3800fe000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038007e00000a008000000000000000000000000000000000000003f01fe00c00000000000000000000000000000001f00ff00607],
pack [0x1000000000000],
pack [0x4801f01c00780e9c00f85e007e00008000000000000001000000000000000000000000000000000000006a03f0070f8f2800fc0038003f8027aa020200c00390042a15e003800000800000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
0,
pack [0x140ffff803fc00eb41ff800ff800f0e0274c0006200000000000000000000000000000001000000020062000008000000000000000100000000000014254080027fc03ff001e049ff80ff00637f83e10700000000140ff0fc30e7fe03fe01bf80ff801e3a00000000090],
pack [0x7c1cf63e0770423e08401f041c00018e0780e1f842ba8d1807c3c3f09cb9807e0f07f08d0341f01001721e38f08ec6007e0e3c187e038700410847481000c1c0301031f80406000701c00807c061e00010fc0105e01e03c3e0fe1987dc078e0fc51f0731c87c0e181e01f060ce3909f01e381f97078f07f11cde0c0e0f8158],
pack [0x2008001c4f00001067200839f70f04f8070d9e720002086002233ce4540600108c78e415002060a340001048c00b7000101238001c367e141020cc7001702d10000000437afc3d0e1fea040387ddea520000000054180231cf9c4a0230049ce3140c08da180011fdde600000000000c01271c448048c78c8400038def7400],
pack [0x61d2e43030402230e1221874720ec129060e271ed00fa041c6180a2d00a21c70e4b66d2b04108181a87010a26a00000070e8bb54703814d084791fc0d364001c0c1801c38a583a241d317dc707023d7a87f93f5825f0631cd2c5b35a00c62121a8800000064b8ee623deff18a1b4f0831884c3204424346a50018c7398efec],
pack [0x79bab5b8daaadfd8ddfffc6eb4bedb214b16d14d5bfc53021359da59b3c3e134cd2295b162ffcb1d5dbd8fdd55fed2dbccdd556ef4db44abb8ef7f01efffff00fbfdffd3761f1b5f3daafffb4f6999bffff250ff7fff818d82b376bcff2b5749d7bccb6eb7fae68c199b3aa163d6f73cad5d2baec3373fb7ffc7e636056dbfc],
pack [0x1d7653f6b791b0f6bb49cb5daa5db7ef3eddb8aabfffbcbf4a9757d7fffd74aabb5fcfffffeff7f7f7f8febcfbfdb7bdfabb3cffeab6ef9fff30ccffda6dd5ffbd4effaaadf0f6f9ab65c84eaadd777e9e09cfab8910d56b685aae4b16829967bdf3a6ddefa9555b5777e174dfaffd7a0a65bf7fe2a92aad62fff5ad9253823],
pack [0x72cfff6d6dff7fed67bf76b3dff37ffffdab77f7ffffff7ea5aeedef7ffeea5977b5bb7fffdfffefeffffc67bf6b7dfff167efddd96ddbf77fffffffb7dfffff7fffe065dfffedffd6fffff595baeefffffffffffeff2ad6d7f5fffffe55afbf6fff91b77fffcb36aeeffffa357dfff956bed6dfdddfd5dbffffeb5b6fbffff],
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
0,
0,
0,
0,
rows[38]?.getD 0,
0,
0,
0,
0,
0,
rows[39]?.getD 0,
0,
0,
0,
rows[40]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[41]?.getD 0,
rows[42]?.getD 0,
0,
0,
0,
rows[43]?.getD 0,
rows[44]?.getD 0,
0,
0,
0,
rows[45]?.getD 0,
rows[46]?.getD 0,
0,
0,
0,
pack [0x7fffffffffffffdfffffffffffffffffffffffffffff05fffffffffffff9ffffffffffffffffc0fffff8ffffffffffff3fffffffffffffffffff3fcfffff3ffffffe1ffffffffffffffffffffffffffffff03f8f7fafffffffffffff83ffffffffff7ffffff83fffffffe0fffffffffffffffffffffffffffff81fffffffe03],
pack [0x200000000000000000000000000000f80000000000000600000000000000003f000007000000000000c0000000000000000000c030000080000001e000000000000000000000000000000fc07080000000000000007c000000000080000007c00000001f000000000000000000000000000007e00000001fc],
0,
0,
0,
pack [0x4ffe007fff8008bfff005fff8007f19f03fff00007fff9efffffc0000f37ffffff00000feffbfffdfc7fcbfc000ff00f2fff0001ffffc0003bedbf33fffb3fe2ffeb9efffc0f1fcfffe07dfbfff8000dffdfdfffde0bffffc00001f7fdffff00006ffffc01fffffe00009ff7ff002fe7fffc0001bfff00001fbfffff00007ff],
pack [0x1ff00007f060000ff20007ff00e00f8000ffff800021000003ffff0c8000000fffff01004000003802003ffe00ff00000fffc00003fff041200cc0004401d0000010003f0e030001f82040007fff200200000005400003ffffe08020000ffff900003fe000001ffff600000ffd0180003fffe4000ffffe0400000ffff800],
0,
0,
0,
pack [0x7fff3fffffffffffffdfffffe7ffeff6ffe7ea79effbfbeffffffefb9fffffffffeb769ffffbfffffcffffff4f9ffeefffffd3ebfffffdf9ffffff7ef1ffffeff7fffdfffeffffbfcfdffffff3f7bbdffbffffffaa5f9fbfea7bebfffebeffd8d27fffffd9fffffffbbdfffffffb3fbafbff6ba7ffffeaed3fffffffb3defff],
pack [0x10013f60007f16e000df600067f00f20f8000a79ef69fe0e00003efb9fde200000eb769ff6437f4100f72c034f880ee9c000d3e9c0003df93c33c47c8147d52d114de10002f0e039001fcbc40007bbde9a3fc1fb8bb700002a7bebfcfe0000d8d2718003d9afc001fbbdff7000fb353800036ba7c000eaed3fdfe000b3deffc],
pack [0x6ffec09fff80e91fff209fff980fe0d607e7e586109207f1ffffc1046021dfffff14896009bc80beff08d3fcb077f1163fff2c163fffc206c3cc3b8270b82ad2e6b21cfffd0f1f86cfc0343bf3f0442161c03e0e21e89fbfd584140780beff272d8e7ffc26503ffe044200dfff04ca82fbfc94583fff1512c0201fff4c21003],
pack [0x7fffffffffffffffffffffffffffeff6ffe7effffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef1fffffff7fffdffffffffbfcfdffffff3f7fffffbffffffabff9fbffffffffffebeffffffffffffffffffffffffffffffffffbafbfffffffffffffffffffffffffffff],
pack [0x6ffe009fff80e91fff009fff800ff0df07fff000009601e1ffffc0000021dfffff00000009b880befc08d3fc0017f0063fff00023fffc000c3cc3b037eb82ac2eeb21efffc0f1fc6ffe0343bfff8000165c03e047448ffffc000000301ffff00000e7ffc00503ffe0000008fff000ac7fffc00003fff000000201fff0000003],
pack [0x7ffe00ffff80f95fff009fff800ff1ff07fff00002b607efffffc0000f21ffffff00000fe9bb80fffc78d7fc001ff0063fff0003ffffc000d3cc3f037eb93ec2eff61efffc0f1fcfffe03dbbfff80009f5c03f8f75e8ffffc00001f781ffff00006f7ffc01f83ffe000000ffff002ee7fffc00013fff00001fb81fff0000403],
pack [0x1000006000001080000040000000112900181000076d020e000000000fd020000000000ff6434041007008000008000900000001c00000003c2104458f4355201948020000000049302049c00c08000e9e10018b5e136040000001fc814100000071000001a800000000e0700000356d04000001c00000001fd800000000600],
pack [0x7ffe009fff80f95fff009fff800ff0ff07fff000009607e1ffffc0000021dfffff00000009b880befc08d7fc0017f0063fff00023fffc000c3cc3b037eb82ac2eeb61efffc0f1fc6ffe0343bfff8000165c03e0e75e8ffffc000000781ffff00000e7ffc00503ffe000000dfff000ac7fffc00003fff000000201fff0000003],
pack [0x7ffe00ffff80f9dfff00dfff800ff1ff07fff00007ff07efffffc0000ff1ffffff00000ffffbc0fffc78dffc001ff00f3fff0003ffffc000ffed3f47fffb7fe2fffe1efffc0f1fcfffe07dfbfff8000fffd03f8f7ffbffffc00001ff81ffff00007f7ffc01f83ffe0000e0ffff003feffffc0001ffff00001ff81fff0000603],
pack [0x6ffe009fff80e95fff009fff800fe0d607e7e000009201e1ffffc0000021dfffff00000009b880befc08d7fc0017f0063fff00023fffc000c3cc3b0270b82ac2e6b61cfffc0f1f86cfc0343bf3f0000161c03e0420489fbfc000000300beff00000e7ffc00503ffe0000008fff000a82fbfc00003fff000000201fff0000003],
pack [0xffffffffffff03fffffcffffff8000003ffffffff00f801ffffffffffc21ffffffffffff0001800000703fffffffff88ffffffffffffffffc00400000008000000180fffff0000000000003fffffffe0007407000007ffffffffff87dfffffffff0ffffff87ffffffffff07fffff007ffffffffffffffffffc41fffffffffc],
pack [0x10000060000010e00000400000000120000000000769f80e000000000fd620000000000ff6437f4100770c0000080009c0000001c00000003c21c4748143d520114de00000000009000049c00000000e9a1fc1f18a130000000001f87c0000000071800001afc0000000ff200000352800000001c00000001fdfe00000007fc],
0,
0,
pack [0x4ffe007fff80089fff005fff8007f19f03fff00007ff03efffffc0000f31ffffff00000feffbc0fdfc78cbfc000ff00fefff0001ffffc0003bed7f03fffbffe2ffea7efffc0f1fcfffe07dfbfff8000dffd01f8f5e5bffffc00001f781ffff00006f7ffc01f83ffe000080f7ff002fe7fffc0001bfff00001fb81fff0000603],
pack [0x4fffff7fffff0ebfffff7ffffff7ff9ffbfffffffffffbfffffffffffffffffffffffffffffffffdffffebffffefffffeffffffdffffffff3fffffffffffffffffebffffffffffffffffffffffffffffffffdfffde5ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff],
pack [0x4fffff7fffff0ebfffff7ffffff7ff9ffbfffffffffffbfffffffffffffffffffffffffffffffffdffffebffffefffffeffffffdffffffff3fffffffffffffffffebffffffffffffffffffffffffffffffffdfffde5ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff],
pack [0x4fffff7fffff0ebfffff7ffffff7ff9ffbfffffffffffbfffffffffffffffffffffffffffffffffdffffebffffefffffeffffffdffffffff3fffffffffffffffffebffffffffffffffffffffffffffffffffdfffde5ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff],
pack [0x4fffff7fffff0ebfffff7ffffff7ff9ffbfffffffffffbfffffffffffffffffffffffffffffffffdffffebffffefffffeffffffdffffffff3fffffffffffffffffebffffffffffffffffffffffffffffffffdfffde5ffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffff],
pack [0x300000800000f140000080000008006004000000000004000000000000000000000000000000000200001400001000001000000200000000c000000000000000001400000000000000000000000000000000200021a000000000000000000000000000000000000000000008000000000000000000000000000000000000000],
rows[47]?.getD 0,
0,
rows[48]?.getD 0,
0,
0,
0,
rows[49]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 12 checkpoint [(0, 482)] 7 (launchWindow 69 70) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x7b30db16c5d2cbbb6b6559565b2dba5d6957a5acb62ac5bd8b37ee3b557ba54ea5ac2ad1689548d615d68af94ac0d65dc5e8b1ac51a2c51ac68b26342d628d4d96e5b2d32dc5d314db8eaecab2559856d54721951ada55a54208d6538934655520fa75ca72eafb5bab13f59dd143286a347d5b6cbbde1ba6ee5a74cdc5db8eae9dc6764ab30adaa8e432a35b30adec59ae228d74e46a57da9bed6eac4fdb3bca1b4acde969a68d1a2b795f46aa61b9fb5b2bb6e2ad6e2ead6caeb71756b8e26a9b58ad6a248d6c5d3ae53974395ca6b6e9c352ed456a948d4cb94686a34aae9ca6a56b4de9d729cbabb4d64ceb7d25bf2ca57756db68e6db752d5ab8e557556e,0xa569ae8476cb8912e346622aee386a9bb96f3badc755db8eaf194476e3abadc755d9856d54721951ad9856dab2e43351adec59b182845a75ca72e98e5729abb5dd5cb987aea353edfaa6fb5fb5ff59dfda6f66f4b4d3472956cab4ab0ab156db30dd16358a3458a358d164b8ba74dc5db1765b96cb72dc5d314db8eaecab2559856d54721951ada55a54a46a65c434351a0f54dfb5b5627aaf59dd143286a3474e9cc186d5a2cd96cb697a261ad2d96cb65b2dcb72dcb64ab25592ac5d69491450e7d589f450ca5a68b4ba5a5d2d8f6cc3d97b95ae56b97b97b71756b2ec56b15addd5cb83d751bb4bb4bb5dd5cb947aea35aff5de5cef7a4b7d1fdb97b72f6c,0xbc5b776e96d96e96d15b96e5b71d5b2da2ad1562d8b721495696d2da5e74c743562555c8a3f2d7d353362d34a66c2bda5b4b3aa68cf32cb6d2da5a5f69c4fe55555c8a3f4535a66d2d29a6bb71f5b4bed389fcaaaad2de4ba4ed96f7746f1e9fded5b8cffcd6b6d96f7746f1e97f7b56e33ff35ad55ea8d8ffd67722da5521a2d6bad35d29a6a43459d555ba5b8e1a956cbb96e5b71d5596c2ac2ac5b16d2da5b77572e0f5d46da5b4b6bbab9707aea3553b9a32e3fd77973b7a4afcb8fa6db4ba5a5b174dae228f6cab4ab509176d8ecc35987bb6b6452e4681a4a574e1a9559211168d16db2d85b0ba2d8bb153615b60102dda6a3b8a3342da4bb8a3342eeb,0xb29de7bcb7f67187ba6ead31aab96e5b4cf9a4ca94ab5a91240d4c8a35f1bc61db668e56d2b776dc75779c69eaab72d975a715969c56c96d2ebb38d0b559276c5ba5ba5a74c74356256ea2c7eaca77ac55ef9bfd4f5c7b2a698d568d2e5a74cdb8ead9758955a5592da5d7671a16ab24ead2d3533aece342d5649db16c5b88a1ae451feb155fd0d5c7d953bce34f555dd1b6cd1cadb8eada5b0adda5b2122ecc36d8b65b45d1696c2d872a3876cd1cad62ed85b45e66266cb62d6176c5db0ab90524ab51090d77923766912a42226912a4222d2b6e468692abce1a957322ee9c352b615720a4956a2121ae6b1559570ad2d97d6ebc5cf73bdd76ef6776b5bd57,0x5c451d8156db68d74d15454aadd296e9c352d8ab156e3aaa6d356ab62ae2ae5b961292ae55cab8a8494455b8eaac8a5a296614a5050ad54701951a5d31535a2968a534e435285ffaefd673d25997569a2a322b1d2adc7556ed2b2acab4ad16c55c55cb72d349b8aa75195a5b96dc75564ab30a5a14b255a55aa8e032a34ba62a6b4aa72995c8d03494b88a37aa6bf5df7cdface730da994bab4d1a54645a3452adc7556ed92ab4ab6c558ab88a34368d55c451adb695b6b71d55a592acab2ac2b68aae8b2556155d315358ab1571146a4a5d1a35571146acac726b88a356e3abde71a7aaaedad556b716cbcecc665a71597671a16ab24eda5b4b0f33a18b26fa,0xb88a1ad2a1399d0c59357cb5fdd3757778b716dc756e68f2db855c85255a2d7214957214954d519a7a8cd4dda5d13dcaaab53a63a1ab12aa63b52e872ca55f2d72d7fce69aacf626754d19e6596cea9a33ccb2da7a8cd4dda5d13dcaaab52fb4e27f2aaaa63b52e872ca55f2ab99a3e5b9fd6e56cfdad6cd75ab56dba7a72e86ae535aea713caaaa6db565cba1e5b29b4c76d5972e8796ca6aaf546c7fe776571c6dacbdaaaaadb8b5b8eaae386a9ab0ab5091585ad42456c5963532e0d0d46de534364db5154a46a65c1a1a8d55d386a5572ab63729cba1c51b948b55a5d72b5b4eb94e5d6f91a46fc51b948b5bba5ad3bcb9d0e5e4ddd16b46a65c1a1a8d5b,0xb71d5de71a7aaada69b37171a2fa345cba74c743562565a71597b39742d5b933b2ece342d5649db4b4d519a7a72e86ae535a74c743562569ee7435e4dda9bab29dff735ad31aad42b8b6e3ab668e565895ae2286969c5697b39742d5b933b5589d6ce5d0b54d644ceab62d3a63a1ab12b7a686c9b696b88a1a98ed4ba1cb2957fdcd6bbce34f555decb369b69a6cdc8d0d2579d329458c2915da46346cad9dc5b71d5bc5b2ac55c2ae4292ad15cd519b4a],
pack [0xbf6d5e5f97f7afe55fd775dd7ebf0975c5dc97bafcbb97e54997e410645bb52f8ff0bcf3c45d44f8def86f7f6dccdd7f37e66a1aaac9aaac2b3372a7372ba9ef5f97ebf8bf37f8def6e5dfaee5773677b355e2b3b6f1771766a28496e89143b372f92093248ef06b9065f4d5c23521476c7f3ffafeabae7df97dcabf37f6e5df7275fcaee6cef66abc5676de6cef2a4cb95265cdbc2737f1f7c1ae4197d1abd1ab2a65fafbefbf3e5fc677df96daa6529252ff9ae5dba5dddbbcedd2eeeabab9f773bddba5ddc77dec4912471d8930e79b7139f835ccce28c92e4a1476ecf1b72273b3fde4824c92393284e9ba7d77be013327cfffe667ffc238766abc4aceda,0x4a355edaffaf56672a732b4f7aaeb9f7e5faadf372eef6e5de7275fdb977f372eef3677b355e2b3b6f3677b1a4bc563b6f2a4ca724e5dbd892248e87624c39ce28c92e8a1476e5e77e7df06b06bf4d5fc32732fd7df7dfedbfaee6ee6ee5dfff6d5ccd435559355585666e6ed7def37f6dfd7e5fafcbf37f8def6e5dfaee5773677b355e2b3b6f1771767146497450a3b72fcfbf06b20cb76f4d5c23521476c748ccd232f3eeaf5fafddfeedababf5fafd7ebf2fcbf2fcaee5772bb978c222908d47c832f08d495ef9e2fef17f7f77fdb5f5de77b9dee5de5dedd2eeebf9dee77b328c92e50a3b7e2fe2fce28c92e4a1476ecff284e9ba7aef7ccbfefbfdf7fb,0xeb7ffffa5fb5fa5fb5de5f97edcbbebf7bbbdddbf6fdbbdfdd5fabf57bc65475e2b9de35ddd777feebfdbfeed7fabbf77eefeaeeeff77dffbbf77de24ff7d4fff9e7dfffdfefd7fbbff7bbe7dd6f7bc49fefa9fff3bbf7effffb5fa9daf9f770941beeba89bdefb5fa9daf9f7782506fbaea26f7b9e575f7bffdfd6bf777f7bbad546abff7bbfef77bcccde97ea4be75dafe5f97edcbb75f9bb9bb97e5f8bf17cca324b9428edf17e2f9c51925ca1476e7eccd3b39fca13a6e7aeefece7effe2fef17e5fdff15267faee2ee04897ff77db57b6be55fc273954e096678db89ce71291979f3ffebf17e2fe7f2fe54fc5dfca932ff36afe8e335af2afe8e335afd6,0x97b7db49dffbba3be5ab7fde9de5f97eab671abbcaf2b12b91d5e35dd9e6be8e9fd4e56f8bbfffb72efd77a6b777cbf5eb6ddbedb76fb5fabd69929ddccbedfb7e57e57fc65475e2b9f9d77be65edfc567d4edfe77e7beedfef4efbf797fdaff6e5df5eb55b75776bf57ad3253bb997dbbabfeebf5a64a77732fb7edfb7e55ceb9aeeff159dfe75e7bf76febbd35bbbff7ffa9cadf6e5df17eaeff17e4b9afdb57f6fd7ef7f7c5fabfdfb39dffa9cadf9bff77ef7bd2b7fafdbf9dff97feaee24c92bc2aace67ff77ffcddef7a77cddef7a778bbf954e259bc7badee7f76f9b7139bd5dc49925785559ccffcde75ddeef7b5f73beb7fadeb77ff5edd5def66eb,0xe2a4cf19c7ffe65f795567633f4a5f9b7139f6eedddb976fcf7cf9edbb9bb97e5f795f39772ee6ede275e76e5db94e7139cd9cf0c793b355c2b3b67129197139c4e78db8139c9fa34fd353ca4c87cfbee9915eecaf372ee7fcaebbaee2ef3db773772fcbfeafe6efd9df757e5fb72edcaee6ce719ce57717766ab85676ce25232e2efdb5f72a9c12cce54997e7db469ea76fa6a76d58c92be7df7ed322be7ccaf372ee7ff0bbc2f3f9772ee54995a79f3e2a4ccffe57ffcdcbb9ef1bbaeebb9bbcda7f9e3778de71291972ee5dca9329495f3e7cf8a9332abbb57c54999db977f5de9adddfee6eed7cdfaf3a7b5fb6ddbed3253bb997dbf57eafb9a63ad27bf9,0xe55cebabb78d31d693de75ddff2d5bffd6fcdfb72eface577ef776ef7f77b9dbbdfddbbdfd7b9dfbd36f9788391cd894d367e32a3af15cecd40648ea413b9d775777ff9ae33fbfbfd5dddfeefbffabbbbfddf7fbdbef9789399dfc9cf3e6f127fbea7ffccd4264cee493f9fefe5d3ad77f3afbbabb77bdf7474e9db7bd324cefe49e73abfdfdffecc10609923b4904f79a84182648ed2413dcf2bafbdffd35cf57debbdcf9f9fbe6e76e5dbaaeb9f6e6eedcbb7373b72edc77cca324b9428edf2d6712e7e0de671464972851db9e36e273924ce2a2489238d55126cc79fde24c7324126491cfbb2ecfd55126cc73fe3bee49931c524e7ff2c61464972851db9f,0xedcbbf5de9adddeebeefcdf53b56a777dfc65475e2b9eb6ddbad1924777313e6fda64a77732fb7eaf7b9dfbc3248ebc49c7fc65475e2b9f734c75a4f7f1f7997b7ffcd6ffde9ded5e6fdb977d4e56eb55b39573aadb76cad1924777313e6e4832846491dd3284ea9bcebbfe32a3af15cfceceb5efd5ce55ceb3501923a904ee7ff35bfebbd35bbbf57d5befbafbbf2a9c4b37f128e66a74dc7fd729f3a4eef37edcbbe77ebbb777bbb77bfbbdd7b9dfeae],
pack [0x900080200820100010040100804800900100020100200800007fb6d99838104049a06850201a24d034d01a010e21004005ddf77df777df77ddcd948409452340200804c04004c034000020080040002082800080040040071b56b60100ab000db76db6cdb317d85ed98f200e580b2b002b8112008500100200e1044004000038482100080004105000100080004000020000100000003cc00f617b663cc01cc030200c04104081009110a04220031384b0992041b004003000380200185040400c403044a23100601b6ed984236cb1a040484268837e35636c1916b08379840c908df03db6db36cc6ed6b1605fe887ff6c8de0449200a491105c11503912105,0x9c408731a201fbb994809491a14004008020009800034000038482100000980003400020828000800400020c1b0001800400003849020c036cdb31000db0c2e35616c1012b0036d019003d85d85f200fcc0b0060208204001200800800801249001bbbeefbeeefbeefbb9b00000340040010080201004004c034000020080040002082800080040040071ab0b608095801b72007d85db31017200e580b2b002b930164c08102040201001020020040201008040100401000800400200e358c096037f6cc796028104088104408240126084028006001802802802001802201880785636c08b5840880880e35636c1916b0837fed6b1605fd10fe258800900120,0x88092222023022023018020080000804406203104410c2a2310220440c0ba9848d4a332144c80fe080110608002203c608c1875309ae8a6230460f35f485bbc4cf36966e1609002306a3328101211e6be90b77899e30434d65a3022a60da33c57b688099d784623022a60da33cd5eda202675e118f3521b19fecd1604606a332c198810ea332d4665b4c4c8808a436311818020080000c022062062088220440e158db022d610440881c6ac6d8116b083e01304444fb5ac581fd11f911304488104408820898851220080082144624024004c110001100608910080cc202423c2c2a4428524804408810a4410a21101104288886c610aaa6c646010aaa6c6460,0x4840c19603f89cc9008106821080200800345026681f05c2ea6332144fe87f3271090082002222000020010210110040305000c1400220220604ed210b2450220840840c0ba9848d4a210509d921031a88a910fe9388904434108428200c000400004030600c40c40440c09da421648a062060801813b4842c91408822086152610a27c6a23fe9388982210008108088851212010400004008808c0084288c40044410088085002204ca040cb2120104d04440880c1d40201104d0220088808208822620242362042230408d08430408d08420022089002026202423c100e00000031010411044c4048468268340108182302432880a246130225a4c4c23044a,0x310a24401c4920128330998cc446020404844018030000183820408006006008038c01e00c01801e34823c00006000c00300019820de0828200800c240204003000cc0060006ffcc3fc807c0c05e0410200008040980003c6408020080081000c00c01006000801c0200c00802000030008000c00180040041050401001848040800c00004112201018000079007987d4887900f001903030208104000102040980003c44202601a20040080000414081300006892049260000f04202008020020000408404c03424020400801000008181810204c0001a02010260000d000018004084044402020500201a1201305000c09da421648a0440881c0d8c2658876,0x8615262078c6c6132c43f203f804082310100200002110080840c30a88c4070c2a230c2a2382200d05027a36d66043730d1e05d4c246a51f3edbb309f6c8fc80c80ff8084cc62c130ea6135d14c61d4c26ba298d0d827a37d6e1677b2d9f9afa42dde267f3efbb70dfeccfe8e82a42491410209099308c605b326c16c1ddb70d3b678e1d216b899f37dbb6ecc33fdb31e7df6edbb30cff6cc79a90d8cfd09822a108218a642460801c00006140040188182144c40e08513100e158db022d6104128849109a03f1ab1b6045ac20f3080908fdb3194db76cc22aa6d9318f838db18edb6d9b663fc4f13faaa6d9318f109470966c612cb1088471ab1b6045ac20f1,0x80000800408404408205002a440548000c0ba9848d4a305000c0ced9842ccc581813b4842c914088182200c0ddb3091b658c0ba9848d4a381b184cb10cc0164840fe042068210818801000010900830600e18549c14003c0ced9842ccc581f6cc6b3b6610ad6b13607880605d4c246a5105109221103861527cfb6ecc27db23ff8108100081080880104821020814112004070241288221248891081004404008000080080620c20618544620382200881],
pack [0xd9fbb8822082010a3900c0300804de0f1831e0e01106208f976fffffdfefebd4349907811d83194c83ccc1ec6ed9700c60fffffffff7fffffffefbfe7bfeffbc0220804d0460cd83c7cbb6018e0c7d0e3fffb77f7dc60c60f9f7ffffddefff7efffffffefffdffd7ffdeffbbffeefffefbf8512018ff37ef620f1c6460c7cbb7c7e331c18fa1c7fff6efefb8fa1c7cbb63e5db1ff6deefffbdff5fff7bff77ff77d7dbc341042850e90c06141bf76c9726e492361f1f6bb71e878fb5db8ff6dfbdc2871b61970e0f8fff7ffe2dffe7de3be273666c3ff37fdffdcdbfe7bf9bbee4e6ffd7fffffbfff7ffffdff7fde6ffbfe6fe14493dbe490c83c7eff6ccfcf3,0xe7f8e64c2201ffbdbfe5fefde3fcdfbd88231a9be5dbc7cbb7c7e331f2ed9be5dbc7d0e3fffb77f7dc7d0e3ffff6eff7dc7cbb7c7fd33f1ffffffddbfffbf7f37ffffdddffefbffdbfef7fd7fd7ffbbffedfede1a082158fd2018c18c1883249fbbffffffffeffffffffdf7ceefbc60c783008820110460cd83c7cbb6018e0c7d0e3fffb77f7dc60c60f9bffffeeefff7dfffdeffd7ffbdedffbbffeefffefbfffb7ffed850bd402011830bf7630402010080441104411c18e0c70620f37ff2ffbbfffef7ffbbeb0428410420827db25e6c038d0e3438838838fb5db806143850fc7fdffc6dff3d841841f37fdffdcdbfe7bffffffdff7fbcdfd978fdd9fbb3e,0x8609222182082182083882208f9768043061830040117079b08210420f1dffe27fe7b35832feeff871900787e32107c008010dbdc619e79a00400e37bb622f332f31010e0786e32004580c8ef89cdc6f76c45e665e00448092208217bc078b87eff77c657e739a08217bc078b8dfbfddf195f9ce6f32d80c5fc21090400c580cf0eff1cc580c8b0194333286085b018b041882208f976c021061060080210420f1ff7ff1b7fcf420841e6ffbff8dbfe7bf8fde1bf2fffff7fdfbcdfefcb0448410420802089b60ca2018c18d832e27da7eecbcd0a390d0e3ffdb7ddcddf139bc77072c081248042084102401001908311b065880019051403141c10514031478,0xfefef5ffbbf657e50b46e4792e882208c6b86c46641fc6f07f3b35832ffd7df9711fcbda3062223e5da1becd6eed10403c3f8cf0fe321821078f7ff8e7ff3fa008a08a0f1dffe27fe7a2e0e5fffbfbffdeffdefdcb7e500323c97408220f1c647cbb403c38cc20c30420f1efff1cffe7f61078719e3dffe39ffcfe802008b83962c197fff7bfdcb7e580190df66b776881123f97b47cbb4608418c608b065c7eec4010086081182104a3ff6a323f97b4c04420860f0fe3201004c8222088418d936d66df139be2c3a221b818e4ba1b818e4ba30623ffcdf766df139bd9ede3fe6f770831b26dacdbe2737b2603c031418208284c86081390cf222132339cc9b4,0x36c194343c493db2e088eeffe439823be2734418831f2edeb821428f0630620883cd89e20c418c1f37e33c7cbb63a1c6871f439bb0fe3fffb77f7dc7f2f6c6871a1cdff76f77fffebffeeff5fb7e1410b76befb759be5dbc675806018c1851e0c60c411078c48c1f1f8cc608823e5db1c18fa1c7438e0c60c7fff6efefb8fe5ed8c1f1f8cc7ffb6fbb8f976ffef7fd7ffef7fddffbbfb7d70a08506ed7d0a1759be5dbc447066c1e220c418f976f5c28537cbb7893ac926f976f04706018063061b1e428e0cd83c7f2f6c418831f2edebeb850a14df2edfd7edea6f976f1f2ed86fb35bbb440ddd8918201c3de23c3f8cf1efff1cffe7f420841e37ff13fe77f,0x8b8396107cdbff89ff3bffbbf85a37230c11823e5da3fcbee8a0c5c1e6c30717079b17079be1f8ce1ec47c3feff9afefbedf8efff13ff3df3efdffc5bfe6ffeefeeffa243fe413021b7b8c33cf3436f718679e6e16447c3eef788be79e5f1bddb1179997f3eddfbc1b7e2fe008f7f13cd06ddf6c64ce73403cf9f308f0effbc0dff1ee36d886665f36fdff7ff0b6ff8de7dbf7fdffc2dbfe37996c062fc1eefdfef71e679f9f9e8c1c7cbb63fcdfbd8418d832c20e360cb0e0f1ff7ff1b7fcf47dfe27ce9983f9bfeffe36ff9ef377c4e6fffbdbfffbfff17dfffddfefebfffbefffffdfffbfb2ecbffdfffddfef105678ffbff8b7fce88379bfeffe36ff9ef1,0x8f97686fb35bbb4079c1183ff79bfe3eef1dffe27fe7bc3f8cf1f7ffe39fff3fde3dffe39ffcfe841e1f8cf1efffc4fff3ef1dffe27fe7bc6ffe27fceffbdffefefe121e4792eb0e8c11f2ed1fcbdbc38ce2e0e5f0fe33f1f7ffe39fff3fdffef6fdfff8edfffddff787078efff13ff3d1bfc4f9d0838b8397cfbf7ff16ff9bff848790df66b77686ee279d01e7047ff9beef47f7dff19ff3e888c7cf1b7d4608f9768e080600c5062e0f36183e1f8c841]]; let ends := pivots (width 13704) 15 baseCode; let startsPilot := (width 13704) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 13704 startsPilot (fun x => ([ pack [0x7dec063eb800127672002f9980ff117007ff00617bfedd97d56810464f79776b41409651ff47ff8fb4700fc906aa11203f3281793bc8206b500eca5f24bfe723ac14a1d8d001cc0626034087ff8442b7fddd7b7fffbfd73d584155ef07925252d946c4c065f40fe04422777af04ddecf59410585cd41412dd4100ff04211d8],
pack [0x7ffec0ffff80f9ffff20dfff980ff1ff07e7f50613d6ffffffff41046ff7ffffff14096fffffffffff7fdffcb07ff11fffff2817ffffc206ffedfff7fffa7ff2ef7ffefffd0f1fcfffe07dfbfff8442fffdfaffffbfbffdcd58415fdfcfffb252dfbfffc07e7ff7e0442adffff04ffeeff6c1059ffab1412deffff5f44217bf],
pack [0x17fe00e3ff80b1437f0000f9800810170000110010c004087d02810464760750140408651f0038f8bb44007c0068701003f3001793fdc006984d7df5fa6bd460b8c04a1dfc0f1b4f2da05db8000844220180178f800ad9439184145ef039040421940c080218000004422077a704c560e41010404c840410cc4100300421000],
pack [0x6c00c01e008048ba9800dd068007f1ff07bae506053f57f79ee9c1000b81f9edcf14010ae0ffc71f5c3bdf80b037f11ffc0c28047e4b42026fed1353cff3ab82fdbebef2740f1fcfffe07dfbfff00005ec5678fb6ff077adc58011f5acc6fb250debf3f407e7fffe00028ef85804fa8e5bec1019bffb140213beffcf40017ff],
pack [0x1ffe40f7ff00b9e7fe204bff180ff1b806df550617fbbe00117fc0046147e137ff000961f3fffb3fff7d817ca06ff11f4fff2817f7ffc206beedfff7bdfbffb2fff9f6dff90f1fcf7d807df34c98442ebbdbdbbfbffb003fd004145ff4287f002d9cac7c06bca69204402bf7af04cf2821f80058447f0012c5cdf5b2442006f],
pack [0x7a3e00dd1f80f9fd1f20de0f980800e70305b10013c4132effabc1006f726fd95f04006ffecbc8ffff78df1c307f511ffc5f0817fd5bc206dbed7f77fffb83e2f0bebce07d0f030f8fe049fb8368002fffd23fcfa1a2dfc3818014f7a8bfc60501ef1f880378bf0c0002a8f9f3046762fe1c1001af870400ce321a3d0001626],
pack [0x6800801c008048988000dd068000f0ef07fae406053ffbf782fd40000ba1f8afeb10010ae8ffc787443bdf802015d00dfc8c00006cc340006bed9303cffa41d2ef2782e3040500c2f2603053fff00005ec5fec705e5126fc440001a10cc7fb210c6bf3f405e7fffe00028f8858003ace1fec0019b37b100213beffcf40017ff],
pack [0x71e2c0e8f480f05ce12097f09807314f05ffe40606fde9ffe39c40042ff7febee910092f6ffff7c7457fdee490580000b3f1200288b40000f500ec8062087c52275f7e2f85001cc0f2602408bff04409560de4d35e59ffff558405ea5cd79d252477d3b001db59fe0442870e7500b0c6def41049fbfd14105bffefef44217d1],
pack [0x726640cd1d00f977fe20d3b1180320c805ed240206c1a8ffeef781044eb41ecb3214084e9d003ce0a2065ef8b017a10ff32228110b248204470080f61001bff212a5c02c89000480c2400000b0904400000dff6880002e725404016300d6b8202073f7f803875972044085fedc003fea0af00041aefd000041cffbe94020605],
pack [0x6fdcc03fcb0049ad67200eff180fc1b003ba4504046b576cb5aac0006d42eb595700006dd01a082f2f675164806b51123d4f2815fd4bc2064ee5130025902a0047fb34f7f00f0f0f1d8079f3d528042ffbd233d47fa32a9c940411bdfc7d67210c1c19b001f8afa40040aa8b3700e604f59c0018515610129f301f5244207ff],
pack [0x1db880b2f600b0da9800cd4e000cc138065591001338f8834a550004028514a6a81009022321371090100f982014a00dcebc000266b60000b400ec261d3195b0d11cfeda790013083d8040436a40000e920fc830a1a191af8000149a7caade0021ecee4c043ff6c800002f05ca00110eab680041f32a10129ecff4b400001fc],
pack [0x1000000000000000000000020600000000000000000000000000000000000000000000000000000000000000000000080080000040000442000000000000000004280000000001800008005880000000000000000000000000000000000000000000000000200000000000000000003000000000002]][x]?).getD 0) (groupPaths 7 (width 13704) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xfee853effda53c0f7fffffffffc3f28a44244224009feffbfffefa032930040000000006fc340dff37fffffffffffff7fffffffffc3e4a00a540c10020100800400014a827ffff7ffffffb6fff6fc72180000007fffeeffc3ffd97fffff7ffffffff07ffbfffffffffe0fc0e040060483b04ec1f7fffffe69fc27ffe0080000075fbfffffbf7fffefe2fe190c0200000000bff82f9002ff7dffffffffffffff3fffffffffe0f904a80000280295020040201000effefeb75ff7ffbfffffffffffffffffe00002140000001ffdfffff95fffffffffffffffe7fffffbff07fffffffff7fffffffffc1ffffffffc80e008000140e0400502381017feff7ffffffff,0xcee2e00003ff90efff5bffbffeffffffe166effffffc3fc8e37c147001b87e3ff575dffbffffffbffffffc3feff77fffffe1ffffff9c0004c0efffffffffffff7fff2ffc13ffdfffff7ff7fffffffffffea1d7e875f83ffffffffff1ffffffffffffefdca97ffbffe056fff6bffffffffd7f7ff7b87fff43dfefdffdffe8bfc7c3fc4f3ffccf83dffffbffbfc7fffff8aa5ff89f0bfffffdffffffffff07ffffdffffffffffe0ffffffc5ff8fddf7fbbf1ffe3ffffffffffdffffffffc1fdfffffffff83c7ffe7f180e0000424c0ffffffffdfffffffffffffffffffffedfffffffff73dfeefc7c6837ff3b6037fffff7ffdff7ffbfffffffffffffffffffdff,0x28ed62080c84adfbfa4b41f7ffffafc004f025f00d3fffffb8203048975dd7efd25d41222bfefebff492f05cffff8f801e20fffffff0fffffbffffffff83ffff7eddfffffffff839af6a3902d7adffff126bd68001cbc011170000000001249c000007f50b6fdfa5b43f42acfdff2b307cfffbf9b7ef78ffffe43fffffff03fff00001ffffe046c0fee47fffe5593ffffffffffffe4dff1af08080003fff427ffff67fffffa34ff7ffbfd5fba7ffffffffffffffffffefff7ffffffc00008300000003fff07fffffffffffc0fffffa3fffffffffffffffffffffff07fffff4217ffff0efff5bffbbffffff0ffe8bf7e5b432382d800260fc7e1dffb2a3effff8,0xfba0fffbf07bffffff0efff7bffffff85bffff7f0efff7bffffff87bffffff045fbf2da1448e1f1ff7ffffd1a21fffbffefbffffffc3400f9fff636df00000ffdffffff87ffffffe4bff7feb2f07ffffdf801fe0f41005634fedaf1bf069b5a597fdffbac1d07e99001d9ffbfb767dffddfff7dffffffe1d7f3ef79864bf76feb2d07410b1f25d257f2f0407e1e1efffbf7ffffff860]; let hi := pack [0x118c100248c030000000000000014430c00c1838600000000105a016c4c0800013003900084200c80000000000000000000000000110a3500026418061820792a1e1104800008000000010001000c00118071800011003c0026800000000000000080000000000000103c1e0019ea1c40b102080000009201c8000454c00e902040000040800000150180c06000003003400010683100820000000000000040000000000106a1452014c28d40008300d3a40f10010008000000000000000000000000118a3d000874f2e000000006a0000000000000001800000400f8000000000000000000002000000003781c00000ebe1e001aec0200e80100800000000,0x11051f6e1c006f00002000000000000010990000000200300083e8002247810008880000000000000000020000000000001800000043072a0810000000000000800090004c0020000080080000000000815e28178a07c000000000060000000000005023568004001fa900094000000002008008440000bc00000000001740383c0390c003300420000000003000000715a00760040000020000000000f8000000000000000080000003a006020080400c001800000000000000000000200000000000040000180870000078da090000000020000000000000000000001200000000084201003030608000400880000080020000000000000000000000000000,0xd7101dc0301b5204051002080000503ffb0fda0ff2c0000047dfcf8168a228002d820005d4010140082400200000707fe1df0000000f000004000000007c000081220000000007c24000c421285200000d10206462343fee00000003b70ed323664638003490004840008553020090408300040648108780001bc00000001c000e7b9e000018b123011b800008a2c0000000000000920025000e1f87c000918000018000000410000000080458000000000000000000000000000002300760010e987c000180000000000007000000c00000000000000000000000f8000001ca8000070000200000000000c0001408180a8d04c04b5c890281e000044c000004,0x4000000098000000081000840000007a0000080800008400000070000000080a000c2108b0020800800002a5d60004001040000003c8010400000100060030020000006800000000400801040080000207fe01f08effa9cb01250e40f964a5a20020041022f8166ffe260040489800002000820000001e200c108640040880105008bef4e0da2da80d0fbf81e1e1000408000000794]; let ij := (mergePlanes (inflate 7344 5143 (minus lo hi) (lookup2 5143 15 308 7 [ pack [0x1449],
pack [0x184b],
pack [0x3b4],
pack [0x7fff],
pack [0x76ae],
pack [0x2035],
pack [0x7484],
pack [0xb7b]] [ pack [0x29],
pack [0x1c],
pack [0x42],
pack [0x7f],
pack [0x3e],
pack [0x3a],
pack [0x3c],
pack [0x1]] [ pack [0xffd520c174388dd5adfff55fd0e23755adfffaaff7bfff902852fa3259e40a1417abe196af2dbb57e5a2d2dbdabe80cc0740077ff00be1c2001ffffffbffff7fffff7af780bfd2a321b1ffd7dfdffdffeffaddbdfbffefffdffbf9082585db7df0200102b55f5bf76afb55b7f11d010006fd79adea59f26f7f09612405c4bcc82e15babf8bdffe590be0dfecff405e8be417e563bfcab5756e5abbe16abab73ed5d7d7f3cfc3976bffffdbbfdb40203417bfadbb0bd7fdfaa252cf90de81fffe48084bf980bc37b757f7832c0d5b52e80000000fc2ffc7c7001ff80066429190b627f33ff3aa5473afffff7dee901612cb20b1bbffbfedaebd7589aff8259611,0x61e2000a88000ec82a254415da3b04006163a8184010800484a2002400800180400010004010080000013c3f3f35ffffff82d161fe01e017e021ba0200707001f8002ab56ef6677ffdb828b003f5754fc2fd0def21160801c1c107d5b52ffdfca85ecfbffeffbf7e0befffbf7ffd83e0223fefd001fe00a3dfff477ffd5185bf300006007ffb2c20c0013a2a4ad060607bfbffe60677e6410c003807f9e1c320c80000013a3401867004220c003c03fa88bf1f9bf602124101858fffc8052a1d7001b3fffdffe4ebdfdf7f7fffd3bfba81ffffff7fffd7ffffffdffff5efa860ffc0fffcb800084001f087a3fb1711104408377f9da26ffdffddefa4c8859eff,0x332e0c0d960902000000000002f3715c56ed57e7dde63408240b000080c5c000001f0000000000000003f9f41bf0da8104432cd800009c40124401000200300000052400094012142000000000080955ba95cefd73c5420a127201248002bde77e6f56ea6b9dfae789c649e44e4044000020800f80b014b9f2800a5397c8408160000],
pack [0x24002ffff454a40015403fffd154a4000aa0108000002258f8c845f44b0fc14be18008c9c004608cac9c8022d33f99ffe1000be1fffe001f693d8800013ffff978000004008c84401fc1c15fbc0200107ffbc80023e75ff8f8fc2587fff3e0000000954148112a090000e01c00007c41f13deb5dfbef5f0961f6adedbeed6f550ab0b0101ffffde2300100e3ffffffffe563bfca00404c0023e02020263c011797f3cfff8003f323820a4140203000808000fa12a082a350efdf84842545ed5adbfdd5bea0a157f78000f44840e8104ab11f7c001808efff8088a23ffaa00202e11f80005000000003feff0810128d0085c800902c24912dfffff8000200,0x61e75b1a880f010125a5801024c4fbed3ab8d6ceb89c16bb74bcf1c35efefec630e18fd4b12c06800201c3ffffffffffff82ffe1fe01ee17e07ffb07fffff163f80005b157fff90004f83ff0fff5754452ffffef23fe1fffffc007d5b52ffdfcaffffc800274811e0b20008900040be0201d204163fe00a6400139000473f73fb02abe2341fac38c68c1ffeefbd0fdf5fa2bd3af3ee7f6fd9fabfcbfd49c389c1552e5adfffeb3def00fe31fabfe5fe51307e06c080212a5fe4000000c1081f888824c74e52213fabc4051000040004549ffb4f100004080107440001022a05fffdf392bf800087ffece395c6a21e26189301983e67fa012405450f8d3045f00,0x11feba6e6f5d4e4f5eefe6fe9fcff5dca6b36e87866799b975392c38c54efef6f6edf000f5f7bf9bfd3ffffb7deec24dcba9c9327f8005d04ec131b734ad77e1dfc8acbbe0530e46364f69fefe691326ec77af303bc39bde5e1700e406c30c0f98fb1bb1db5e6077866b020e3903266dcc060c7fffdff74b9f00e0053e7f19d8660000],
pack [0x27fb7e043880000000000010e2000000000000000000087df5fd05e3efbe040100000d5f1bb6af8311d1bb357c0ccc664000000000e000000000000000003fff31780080042dd05a000fc1c05fbc0000006ada800005e45ff8f8fffffeadb2802890020000000000002a48e01c00007dc0f115e10409af3fffffd2a8290225414a454070017f0407fd62d34bbc2175f209440082886af2de357a00c5796f25abc634f3cfc0800004fc5bbf9a00000960000004f322e2c44d21204f567f75efa55290045502800007f7bc92f00002e9fdffbf903c001808efe007ff823ffaa00200a10173ab5673a80003bef7395e5bcd6af5c000900c34d1adfef800000200,0x75f65b4fbc0f0edaba374d5ddb3bfffdfffffffff971840486e28027008001f9c2167bd040940e800001ff000c0020000000000000000003e000020000000e9c0000720c000000000080000000357540007c002f20000000003ef855b52ffc7c0058c8000000000000000008000074001dc0000e9c00001800000000008c08ff7fd541dc80071053973e00110411020a03500030c11fef03605403407be28763e2ad1a5200054c21000016a05401a012ecef081a86000b1a000000003a0a4000074c918009d22c0000008000000801bab60000000000000000000000004d002002e0a100000000000171c6a393de1d9876cc377f9da24ffdbf89ef27ecce3e00,0x333e5d1d9e2b1bfffffffffffff3f37dffffffffffff7468ac6f0853cbd5dfe0913f001ffffffffffffff9fc1bf0dba145636cdff800dcc2164f658cb728b01d6c0527be0d40161700001feb6008097ffffffffffff5420a13720164e002bde77e6fffffffffffffe9c669e45e705d233fbe800f8230897bf6816ea79fcc426980000],
pack [0x2000043880000000000010e20000000000000000000020526a3258a40a0403a00012a0240950042202404a8000000000000000001e3c000000000000003fff317800001bd22321bfc03c3c5fbcf9fbc04898800000005ff8f80bfffc89308fd76cfc0000000000000122e01c0000863f0eedeed9f26f40ffff2405c4bcc82e15babf801080a2f01f8d2cb403de8a09e14502a28a950d21ca86010a8690f654274f0e3c7c8000080024400438202080000000acd51d3ab2d6cf9a88fe8a1048084bf980bc3ffff800032c00000001fdff8f8000000007ffff87ff820290800200a1010c54a98c5000033ce642a1a43995098000900c4d326f88fff8000200,0xa08a00000000024404832a2000004006163a8184000094009010e18210101800d0803eb0e43f08000003c3f3f35fffff8002e8000000000005e4005ff8f80000000080029098000000017400035754b8002f22f22e817fe3e010055b52ffc7c0079f80000000000000000000000000002200000000000000000000000ae7a0006fff1fe3e002c200000c5d5b5019f9f80800019f98000bc33ffc7f80001400008000000c5c80679800bc033ffc3fc08001017817000004001800000000101e5700122000009c00000000000000006000000000000000000000000000000000002c02100000000000000000000000000000011038422001000004020c0058a00,0x6c00000000000019f999ffe3fc000000056ed57e7dde600000000342020001bd000000019f8c67ff87f80000000000002000000000000023901a000000000000000001000008f09883b0000000006c4d5ba95cefd73c00000000df09b03cd82e10e2356ea6b9dfae7808006f82185c4000001380f80b014847970915001c2209060000]] [ pack [0xfffffffffffffffff2a4054800000fffffffffffffffc00000000000000000000000000000000],
pack [0xfffffc01ffc00007caa4054800000000000000003a7001ffc0ffff7c0fdfffc00000000000000],
pack [0xd5bfab7ffffff8000000000058ffe0000000000000000000000000000000]])) (inflate 7344 1173 (minus hi lo) (lookup2 1173 15 241 27 [ pack [0x2a61],
pack [0xda3],
pack [0x224b],
pack [0x14],
pack [0x3190],
pack [0x1890],
pack [0x556f],
pack [0x6eff]] [ pack [0x1463cf6],
pack [0x67a3530],
pack [0x6b03436],
pack [0x1848ac9],
pack [0x372a91d],
pack [0x7a83f4e],
pack [0x1e50509],
pack [0x61efaf6]] [ pack [0x1211d69bc36e010eff0a9bdfff7f037373fe5efffe025a7ffe0bad62e6e007ff7ff7c7030440561f97f3d9fcb2e048783c1ba0083f07edfed80faec07fe447264461a9856db1556834d2bd3aee88cc5697efffff983020157f4ffeb56dffb77fcbf6b1ffe7f6fdfce18fbd3d9ec13490149c2000041c7fc0ce7bd9e17f8fe01640c71c0000f8001bd9c301a693c04f80f71dbf],
pack [0x20016ad37fe237eff4213ff3f7f03ffff7ffe2ffe23fafbde003057005c078010c1b9f67e005a6c02c067e3fd1fb7c83c1fffffebfe2e493fff53ed7a9b66fdff9ffffbedbcf865865af7bd7892085bd7ff79ff800000163d1fbf8f1fef8017f9f82e4081005fe801f192a25ec0108014802000200419c0c600d9e10787601754ca100000c00000e7c0002293ffc0000f153f],
pack [0x2ee16c90fffff7eff6757fe2360038c8c7ffe2801cda3ebdff66feafb63dffb10fd877314dff20ffaffd9fdbff56ecfffffbffe2b062c49198f52ed788c27244401080064800000000039302880085297ff79ff800000163d1d3e346ffefa1ff9f7f1ffe7f6fdf401f19aaa5ee000206040300008040100040009ff07e7e001140d0000020000000100000003c0500007f77d],
pack [0x20016ed336e010eff0a9b87ff7f0373730006fffe025b788009b2d71ddc07847fcbf9866e00561c6fcc61e0b00000783c1fa7ee3b063df9198f52effde807244401080076c2029249253970389208dbc9ef01f800000008010d3f3e707ef00fc8196fe1e780ffe401f1daf85ff00020604020020004010004842dff07f7f00000050002010000000108424947c058010775bd]] [ pack [0x1fff9f2fe0614fef8e11251fb97c6cc00034910060c33fe01ff0f80d90120],
pack [0x11c071a0df9f40128fd1a95f99ccedf03c0100802328801fee7d07880f101],
pack [0xf3fef8f206100127811804c0180817ffc3aeeffdf880006ce70000800100],
pack [0x1e0010002060000070000111000048bc3c151149200140000f42ffff7f74d],
pack [0x80c0000000080000000000000003e1808018147e01200d080000000]]))); let yx := (inflate 7344 1173 (minus hi lo) (lookup2 1173 7 185 11 [ pack [0x0],
pack [0x7f],
pack [0x68],
pack [0x0],
pack [0x64],
pack [0x70],
pack [0x3e],
pack [0x4a]] [ pack [0x600],
pack [0x74b],
pack [0x1f7],
pack [0x6b4],
pack [0x52e],
pack [0x3a9],
pack [0x0],
pack [0x6ff]] [ pack [0xe0036ed336e010c3e0889dfff7f0373737e5effffce5b7bde0de2da1dd3df847fcff8b072081efc6fcdc3e0bd0122fffffbe12ffbfe3ff91fff12c2fdff07244401080076c202924925397039b73bfbffef79ff800fc6dc3d1526367dfefc7fc9f169e1ef80e0250bb1daf85ff0002660423fe38984810f05842dff07f7f009bf1d00f3fb04f9840108724967c0580107f7fd],
pack [0x1efff6bffb6fdd0ef52fdfdd1c1fdf7373fe5807fe225a377ff01005000c008000409db67e97f28000423c666febfb80000080080701d400f800472bc0000026446108041243079a79a50052bfbfffbfffefffff983fe6ddff587d0a1da60d77cbe8060008001fc1ea0e41459fd12416001e3fe3ad9ce70f0dff2c017f967009bf180cf3fb3cf99f3f0b73cd643f8781ff8658],
pack [0xf003fa43490237fe1daba200000dc8c8c05a00001dda6800004503d003ff88000443bfe7e0809e00041ba610d152687c3e447f7c0f8120107f01004001f00c10318020a124202924925005011b733b961180000004fc7e281301d0a12040ef034081e0018001b831e7042c06754cb060003cfe3a180800f01842c0000101a89bf1823f3f907f98400087249643f8071000000]] [ pack [0x213fffeffc000440003002178053ffff80001efdff304],
pack [0x1e064dfdfffe001400029787fc0200774a200000000],
pack [0x421e3c00e020004400030020081fc0200084a210200cfb],
pack [0x39b00000000000000180780000000000000000000]])); Veto.mk 7344 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x0,0x3,0x7],[0x7,0x0,0x0,0x7],[0x7,0x3,0x7,0x0],[0x3,0x3,0x4,0x7],[0x0,0x7,0x0,0x7],[0x4,0x4,0x0,0x7],[0x0,0x7,0x3,0x0]] [17, 45]) (let caps := (lookup2 1025 7 204 15 [ pack [0x52],
pack [0x57],
pack [0x8],
pack [0x5f],
pack [0x20],
pack [0x60],
pack [0x54],
pack [0x20],
pack [0x74],
pack [0x0]] [ pack [0x424e],
pack [0x11],
pack [0xe4],
pack [0x22ef],
pack [0x4814],
pack [0x5c9d],
pack [0x1980],
pack [0x824],
pack [0x3fad],
pack [0x4014]] [ pack [0x1d89107c4e05fff5ca3ce027023a03e2f883f73c1cfcffb6476f017217801e3b8af6ddffa750b3b7ddf17b51c084f09ee069b0a8aa3d75a8674f1529b2b79067bcf3818e2fb107fd85d6e32afff8fe7dfff9969db4cbbf47e06830f3a2ff2f1cf013807f7c2fe3ffefddbfff901ebe009b6c9dfa7852bb745eda1b6f031400fb0],
pack [0x10bb75f4e403fbf5efbfe3e7847abf7bc3bffff83dff1fbff800006000001f7bab97dffc0000bbb10100004080affc0000ffc057a000111e7c4415391e9eb277a700010023bfd7fef5c0030200001c6d1fb9b6c800020100802000fc000003bd0000007804000000038db1d7959e080098001008205aa8400011a10e020000000],
pack [0x108510774003e1f7fa7cee25f1bb437ff8c3bf3bfeffebfe6000006000001bff7e16ddfc0000b3a0000000000080fa000073c000f00001514840050d5a9ed06df90001002c39c7fed0000102fff800010239dfc000000100000000f40000034e00000078000003ffe08491139e6f000080000008005200000000c00e020000000]] [ pack [0x2080fe50402c3c7c5f5884464c9045bc8a5dc3fc3d485447baf],
pack [0xe6fc2050c0885c7d620401312327e6048b585c73cf3243b8840],
pack [0x3c0e7b07a382e30218c64c90ce000110db83ce1a7fb8020],
pack [0x103020004e0400d80418488900011000000148000000000200]]); let marked := pack [0xe00000380300000380380020000000000000000008030000000000000000000000000000000000010000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000]; Trim.mk 1025 [caps.take 5,caps.drop 5] [ pack [0x80d000fe4200c0616f81da07f87fcfdc7fc7fc7ff170c7e47df879f54320128ce462e5c84a0167349b022e4286234859580a902c83500c393a4b007efaf706b00fd9a4003ff7dddfdc00bd70004ffffdffd267c349f5b383f22f565a4059b39d36a002fd0dd500007ffe3ffcddf727f686c3ad98f86f95406b53efedd7dbee0c],
pack [0xf7fffcfffde1effffff1ffbffc7fcffc7fc7fc7ff0f1ffffe7efa6dbbffe7fcf7ef3edf7fff5effffffffffd71f3f7ffe3effffffffffffffffffffffffffdee7cf7ffff3ffedfff3fff7ef0007ffffffffffcfefffb7fffeff7f7f7bfbefffffffffafeff7fc001fffffffffffdff5ffbfff7fffbffffffffefbdfe7ebeffff],
pack [0x800009b2000a40c00080080013082c030040210140c60dd8105c2ec52079499a21c98024b108d00c155418b6225d181a0a000cfb940c007a410003e3ff0672030810001c7c1c98a800c800004ffffdffeffb830c0e97e5e20607382f4827100000029100c000007ffc1dfe7aadd270860878bd79159305b52242f2d0600004],
pack [0xf7effcf9bfe1effffff17fbf3c7fc5b07b85bc5af1f1fffffbfffffffffe7fcffef3edfffff5effbfffffffff7f3fffffbefffff7defffffa5ffffcd010867fe7fffffff3fffdffffffffff0007ffffffffffffffffffffffffbf7fffffffffffffffabfffffc001fffffffffbdffffffffffffffbffffffffffdfffffffffff],
pack [0xf7fffcffffe1effff6f1ffbfec7fcffc7fc7fc7ff1f1ffffbfffffffdf7e7fcffef3edfffdf5e9fffffdd9dbf7f3ffffbbefeffffffffffffffddff3fffffffe7fffff6f3fff1f7ffffff7a0007fffffff7fffffffffb7e7fdddb7ffff597ffffffccaffbef5c001ffffffe7fffffffffffffdbdfbffffffb6ffff1ffff7f7ff],
pack [0xf3cf0029ff61ea7fbf80400c107b8f647fc37445d141c61dfa1ffc3ef5e8794bfe61cdf174f109f81cb7f4fcf7f35f0a3bed0ffcffad23f34061230fe7a9fffe6f2e7bd73dfc1e98fc62e890007fffffffeffbc30c7fdffde60217b82feebffecf73329343da4001fffeddfefa8fdef1864bfeff791f9725fd7fc2fbd17d978e],
pack [0xd6fffc8e0dc1a59c787025b0e40000900805880220a1b95267af83c33ade47804892a13fff45ee3fe2efafaf41f2e2bce0c27fff143bdeefafd7ffbc1c00fd087ce7cfff329bd9e44fff3ff0007fe6dffb9950fcba7048181ff8f685d0a7e84ef9dffaeeff3f8001fcdbff79c5409d0d7977824203e2e8bbcb893cfc3cbe79f3],
pack [0xf5f0fcd640e1e5fe7971bfb3fc044bd80c47847e30f1fbf664e823012bb6048e64f2e5ffdb05e737794a2fe70043a0e7c1effa6f8373ffeffffffffeded69cac7c1600b91b1ddff7ff9dff70007fffdfffbddfbfffafec7e5fffe7ffffffe56dc00ffae7fbaec001fffbfffbf77ff8ebfffd7f67939a6fffddbdf7f3bb694871],
pack [0x7720c0f3e06167dffd71fe3fc87fcf447fc7747df1d1ffff96d83738fffe7c4ffaf3edceaff58fcffffff73ff7e3fdfffbefffefebfffffff5fffffffffffefe73df96ff2b93dfe15d7f3ff0007fffffff7ffcbef7ab7fffffffe7f7bfbe77f1f2bffadaf77fc001fbddfba7affafad975e95bfff91f76f5fcbf3613616dcfff],
pack [0xf73ffcffffe1efffdff1ffbffc7fcffc7fc7fc7ff1f1ffffdff7ffeffffe7fcffe60c4fb714109edd7b7f1bd4653abe719ed8df926ef63f3d0f9ffc3e7fffffe5bbd79673fffd67f1bff07e00009a6d1bb9045db68f1a01a1aefd7ef6f7dfffbaf7802b7eaeac00018da3778851325a7bed78d0282eaad4a4bc6bd166e82bfff],
pack [0x6ff7cfeffa1ecff06b1ffbf3c7fcffc7fc7fc7ff1f1c78bbb77dcffdc487fcf1eb3edf69fb5ef5bff589f5ff1f3ffffe3aff79ffddfdd9effff2e7ffffffffe777affff3d64163ff7eee280002555bb776fff7dd79effefe591265ad0d3fff75ffffaed5d9fc001ffffffe77ffdeb5efbbcf7fffbedffde27fedb0ddfd7b7be],
pack [0xf1cfbcf1ffe1e87f0681fbbffc7fcbd87fc5887e00f1c78bfff7d9fffcde7c4f1ef3ecfffff5effffffffffeb7d3bffffbaffa99ffd7ef9efbffa67e9e969d2c5ff9eff93dffd637ffffffd00012cb76ef6fc7ffffffefffbffff67ffff7e96f3ffffafffeffc000ad6edde67b1fe7b7ffbfff7febfffffffffdffed9fdffff3],
pack [0xf7fffcffffe1effffff1ffbffc7fcffc7fc7fc7ff1f1fffffffffffffffe7fcffef3edfffff5effffffffffff7f3fffffbefffffffffffffffbefffffffffffe7fffffff3fffdffffffffff0007ffffffffffffffffffffffffff7fffffffffffffffaffffffc001fffffffffffffffffffffffffbffffffffffffffffffffff]] [(inflate 1025 22 (marked) [ pack [0x38fffb],
pack [0xf8f3],
pack [0x380708],
pack [0x4]]),(inflate 1025 22 (marked) [ pack [0x0],
pack [0x3fffff],
pack [0xf8f7],
pack [0x0]])] (inflate 1025 22 (marked) [ pack [0xf8f2],
pack [0x3ffff9],
pack [0x0],
pack [0x380708],
pack [0x0],
pack [0x1],
pack [0x3f0708],
pack [0x7f8f6],
pack [0x1],
pack [0x0],
pack [0x2],
pack [0x4],
pack [0x4]]))),
(let baseCode := [ pack [0x46c7b7adc3b4d9ff756f59deabb7b33db4e1a9677bca686c9b6d386a52e228f47ee97ffffbd8b3b317f6aa3832a3571147fbdcbe974ab62dd345a82cb51915b4e2352cba2a322ffdcbbb6ba5cba5efefffbdd977b16779c352d9ebffda96fb6451ddfe9fff7ff7efbffde92b74e1a96da70d4afffedd4f72fad4435899a23456bf954def2a2c6d74d1f6dbfdecb65b2d96d56d56ecb65b2eb422b716e2dac4ad2efffa3bfa3974f5624949aaddd3dffdfff22fbed3492c419342aa9d5ffffbd25bff7e5faacbd5fecdff65b16d56e24a3acb765bcb65b8b6c5a6955ac4ad2eb5622b4b4fcef44d1df679ba793454e414b27ff7b7fdffc8bdcba5bbdffeffbfff,0x16a5fbd55e59ef62cef386a5fbee848a5e78b14d66946754cf2c65b9d7a686c9b7a686c9afded3729d55e5965ef4ad5895531d34bda96e451db9c352cf8d9cd1b94aab2b2cbbbfed2dc8a3a652293b71d5b7386a59fb4b7228e9948a72adb2dea8d8f7d6e1da6f55b65b75],
pack [0xafbdfadf76efbdffdeeef7f375af6eefcdb89cf7fe5ace25cff36e273b9526733ff8fffffe5499e6dffd9aae5676dca933fff2efbc6ef9bef7dfc73ed4c8afcdbc139edee9915fff2fe55fef2feffffffffff5fcebbbcf75bdeef7fffd5f7f9aeeefff7fffffffffffffebbbcdb89cfe6dc4e77fff886b167deeb58aeb7f4dcfdff67ff8942327bdf3fffffffafd7ebf5fbdfbdfa6fd7ebf7b9b7cdf9bf6569b5efffefbff4b3ef215929d77fffbfffffff76fffa884c182a894637f3fffffd77bffe37be7aff3fe65ffd7edfbdfab5efbafd37e6fd7e6ff37f1d776569b5efb2ba6d7efdef9ef7df5131b7a898ef2d9777fffffffffddbf2fefffffffffffff,0x1d37fe6ed4b3f9d7779eeb7bfffbeffab5126aa61326cdf3a299d3139ceceb5efceceb5eeff41e24f73b4b2cbffd778ae71951fd7f75f9aeefcf75bdefb94267126762965973fffabf35ddbd6bafbefdfffbfefffdfeefdf7fef5eebfeff6bf575f7bd6fbb77dfdfed7fab],
pack [0xd8c9a4406618ffe14c4c082252d6264c202423e38251092213080908e0851389c427ffff821448803f045408908304289f9c01c108198078204c106f00004c0060006f020000ffc010001040104e7e7ff9cc03042890404846241ffcd03f990a278ffcfff3ff3c71ffcf44702024226101211fffe3680c91c6bdee53015e2217e008ce122040ce081f249fce010080402002002101008071ac110020041290081fff907fde48bfdbeece7014ccbcffcfff0079e1e6f76601e630f881ffff9e887ff300d020081fe01ff0080200214810601080801008013009820c12900819894c020bfa1f63c83fbccc5fde663fb6e0dfff393fcffc01c010499cffe7f9fff,0x1140f002038ce08512080908f9e10a2703cfdf7bbdd8b02e79e6bccc70510922105109221f83619b400838c384613235282ea6213c40210a24c404847fe2f7bccd8115f1870f1fe2042144c18c10f821449a90d8cff8c11a59b0670428ec604521b191220330c61d8c09a9],
pack [0xc06299bbe11c6ffe03033c84da109994ddf139be38fbfc4f9d377c4e6e360cb65c417ffff8d8328783f1fbfc67e7b1b065f9c41c11c19b078214dd87fbb5f4dff76f77f0b76beffc410a39044104e7e7ff9cc031b0651be2735959ffcc83f9ac1978ff8fff3ff3c71ffcef371df139a6ef89cdfffe3fcdfbde6fffffbbdffefdfec7ece3fb5edce085f249fce0100804023423423c1008079bf191823047fdb7bbffff6ffffdefffffeff7edcccfcffcfffedf9e3fffff777fefdfc85ffff9de6fff360f0a0185ffdbff008823423ed76e011e08c1008c13609bb0c7fdb7bb9bfeedeeffebfebfb7fffdf7fffefbfffeeffff393fcfffb7c410499cffe7f9fff,0x10e0f0dd8f7ce360ca37c4e6f9e2c197c7fdfffffffc7f9ffffe7fff71bfc4f9d1bfc4f9df87f7ffbe76f7df7460a9ff9e77ffa0bc3822c194dbe2737fc3fffbffcedfefbeef1fe1045832f0ff1cf8d832996c062ff80104043c3bc7200c1042d80c50ddf08e3601820996],
pack [0x8000000001fe0000008000000004000000063800000001000000020000301c407ffff800008003f000000000100001f9c00c1000800082040000100004000000001020000ffc010001040104e7e7ff9cc03000010000004041ffc00078000008fe0fff3ff3c71ffce003000000200000007ffe00000010000000000000001e000ce00000042081f249fce01008040200200200100804000010020040000000fff803f80000f0000001004cc3cffcfff0079e00000000000002081ffff9c003ff0001020081fe01ff008020020000020100080100801000800040000000800000000f80f00c01f00000780000e000007ff393fcffc01c010499cffe7f9fff,0x1000f0000000e00002000000f9e0000200000000000000000000000010000000100000000f8000000000000004602000000000203c002000040000000f0000000000000000031fe004000080000038000080000001f8010000200000200c00400000100000000601800800]]; let ends := pivots (width 2901) 31 baseCode; let startsPilot := (width 2901) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2901 startsPilot (fun x => ([ pack [0x400230021c0000402c30021d30000183041e2005e4100023c00040800800000096000c53c0c09c7e000011d440000011c000120080100ce6844089002600001a800202000],
pack [0x44c23c371c501cc1eeb80e9d3000018304bff007e410012bc008c0800802240096000c52c3c09fff000811d440100100c0001200f010075f845089000602009e900202000],
pack [0x40c23c071c101c41ce3800040000000104140005c4000023c008c0000800000090000853c0c09070000011d04000000080001200801000e0040081002600001a800202000],
pack [0x440003000501cc1eeb80e890000008000abf002001001090008c0800002240006000453c3000f8f0008019400100111c000000070000f1f8050090000020084100000000],
pack [0x40c23c171c101cc1e2880c9d3000018304bff007e410012ac008c0000802200096000c53c3c09ff800081150401001118000120000100ff8045088002602009e900202000],
pack [0x44c00c370c501c81ce38061d1000010100bff007c400012b8008c0800002240006000053c00010370000019400000000c0000000f01000bf8000010020000018000000000],
pack [0x44020300c4008c08eb80e8d2000008300abf002201001090008c000000224000600040003000f8f00080084001001114000000070000f1f8050090000020084100000000],
pack [0x4c23c351c4008c0aeb80e9d3000018304abf00760100023c00000800800040096000c0103c083cf000810c44010011140001200f0100be78410810026020086900202000],
pack [0x40c22c17041000c022880e983000010204140000a4000100400000800802240090000c0000000fc9000810404010010080001200f0000fe5841000002602009e900202000],
pack [0x4402102200400000200000800000000004bff0078400012bc008c0000802240096000c52c3c09c7e000010c4000000114000120040100cfe8040890020000018000002000],
pack [0x44803c3518501c81c0800c153000018300a0000760100008000000000000000000000852c1c097f3000801504010011140000000b0000759045088000602009e900200000],
pack [0x48218271010100128a008903000010204140000e410012040000000080224001000005003c09bb400000010401001110000020040100bba0400000026020086900202000],
pack [0x4004000000000000080000000000000000000000080000000008000000100000000000000040000000080001000300000000000000000000000000000000]][x]?).getD 0) (groupPaths 7 (width 2901) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x7ffffffbbfffffffffc0ffffff97fff6fffffffbfffffffffe0ffebfffdffffffff5fffeefdffffffffff7fffffffffffffffff7fffdfffffffffffffffffffffffffffffffffffffff1f7fffffff17affffffffffffffcffffffffff87fbfe7ffffbffffbffdfffffff8465032531003404ffffffdbe7fffffffffffffffffffffffff3608d20a348bc02017f]; let hi := pack [0x440000000002e000000780009000000040000000001f0014000200000000a0001102000000000080000000000000000080002000000000000000000000000000000000000000a000000000a0400000000000000100000000000000008000040000000000000004a000cd0c000087b0000002018000000000000000000000000009350035c0042800e80]; let ij := (mergePlanes (inflate 1127 977 (minus lo hi) (lookup2 977 7 230 13 [ pack [0x75],
pack [0x11],
pack [0x6e],
pack [0x7f],
pack [0x66],
pack [0x4f],
pack [0x60],
pack [0x1f]] [ pack [0xa3e],
pack [0x10c8],
pack [0x737],
pack [0x1fff],
pack [0x1fa8],
pack [0x1210],
pack [0x1c02],
pack [0x1ff]] [ pack [0x200035fc3cbc6bbde80a4c030418c000233dee400fd808457c1c30000c917f0701240080000629000c00081c60000c638209757f4c0c0618d8200600681f00c0efe8c10002c3031821ce100001801061e3bddaffff55fffffffdfdbff15fbdff9edb6d75f4fda4f6d09fffffc9b0ff775ed76600683dadb6dbf],
pack [0x1f800021c3f7d3f7fbd7be000000308000222c62000ac0079c8820200009e7220801dffe80000697ff880008184000093f77c1002f4808041090200400681700c0eff7fc000382021021dbd0000100106e9cf7ef67fffefbf8f8010189eefbdfe2efdfcdb7f07da4f6f1df7effb7a0ff75bfdfa4004829abaebaf],
pack [0x2000061fffcffefbfdb1a00000030001056ee73bffae7f79e8063000001e7a0188024400000040910000008180000002bda2182000000000000200000280500c086c8c00002800000214c900000001021e3a5dafffb55f377f8010189c153bd029eeb577dfcffffffde9f7eff0980df755ed720004809adb6dbf]] [ pack [0x149b1e0005a00fe5ffe805dc3fa9b8e9fcf1e0000277df6001f8e04000],
pack [0xb64e0000a5c2fe47fc31a3c0357ba040306180002f7de85ec050eadba],
pack [0x20000080005fc0098034e157c609f97a799be8000d800005ecf18fdb61],
pack [0x5a0101e00000000000002000000000000082000000000001e]])) (inflate 1127 75 (minus hi lo) [ pack [0x1f0000017c0d2f980e],
pack [0x51f00097f6f9f1b1b1e],
pack [0x51c00005d7d8ddf9b0e],
pack [0x2e0fff6a080602064f1],
pack [0x51343f9a7efbffb7fdf],
pack [0x240581060200030],
pack [0x7f3ffffa76f9fdb7fcf],
pack [0x7fcfdbe7dfdedfffbbe]])); let yx := (inflate 1127 75 (minus hi lo) [ pack [0x7020212000000],
pack [0x7fffff8fdfdedffffff],
pack [0x2efbfff22c273220030],
pack [0x7020212000000],
pack [0x7e3fff8f8d1e126e7f1],
pack [0x2f0bdbf220212080000],
pack [0x7fffff8f891e02ce7f1],
pack [0xf0247dad273268471]]); Veto.mk 1127 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x0,0x0,0x1],[0x1,0x0,0x1,0x1],[0x1,0x1,0x1,0x0],[0x0,0x0,0x1,0x1],[0x0,0x1,0x0,0x1],[0x1,0x1,0x0,0x1],[0x0,0x1,0x1,0x0]] [67]) (Trim.mk 74 [[ pack [0x11531060dbd411c31c7],
pack [0x25970030dbd400e39cf],
pack [0x1a68ffcf242bff1c630],
pack [0x3ffffffffffffffffff],
pack [0x1000000000000000000]],[ pack [0x3018400000000000000],
pack [0x1c400000000000000],
pack [0x1020000000000000000],
pack [0x303c400000000000000],
pack [0x1000000000000000000]]] [ pack [0x2b7c931ef21e7474dfd],
pack [0x2fffeffdffff8febfff],
pack [0xb74c032180000a5a0e],
pack [0x2cfffffffffffffffff],
pack [0x2fffdffffffeffbffff],
pack [0x2cfcff3e1801fcf7a0e],
pack [0x24a32fc91de98f4a400],
pack [0x2373fce7fffffbdf7f3],
pack [0x2ecbfcf5fffffbfffff],
pack [0x27f334ef7837554071],
pack [0xffcdef1a17e13a8fff],
pack [0xb7ffdff6effffbffbe],
pack [0xfcbffcfe7ffff5f7f5],
pack [0x2ffffffffffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x4b24b24afffa3bfcf7fffffd1a7bffff],
pack [0x76f79776fffefbf577ffffff7f7fffff],
pack [0x60de4821fff907f20ffffffc85f9ffff],
pack [0x787ffe39ffff6ffedfffffffb7f9ffff],
pack [0x40000000fff803f007fffffc0079ffff]]; let ends := pivots (width 127) 31 baseCode; let startsPilot := (width 127) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 127 startsPilot (fun x => ([ pack [0x20000000000200000],
pack [0x20010400000220000],
pack [0x20000000000000000],
pack [0x10400000220000],
pack [0x20000000000200000],
pack [0x10400000020000],
pack [0x10400000220000],
pack [0x20010400000220000],
pack [0x20010400000220000],
pack [0x200000],
pack [0x10400000020000],
pack [0x0],
pack [0x20010400000220000],
pack [0x20000000000000000]][x]?).getD 0) (groupPaths 5 (width 127) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0xfffffffffffff]; let hi := pack [0xd800008000000]; Veto.mk 52 [(inflate 52 52 (lo) [ pack [0x1ebb67e1c3fed],
pack [0xfd4008febd797],
pack [0xe3ffff1f7e86a],
pack [0x3ffffffffffff]]),(inflate 52 52 (lo) [ pack [0x23f7ff1f3e02a],
pack [0xf7b7f7e56afef],
pack [0xc948088a14000],
pack [0xfefffffffffff]]),(inflate 52 5 (hi &&& lo) [ pack [0x0],
pack [0x1f],
pack [0x7],
pack [0x0]]),(inflate 52 5 (hi &&& lo) [ pack [0x1b],
pack [0x4],
pack [0x1f],
pack [0x7]])] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 12 (unpack 12 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H19
namespace LaneCover.Pivot.Shores.H19
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [(0, 482)] (launchWindow 69 70) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H19

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 18522046464 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 18529943552 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [(0,482)] (launchWindow 69 70) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H19.gone occ
