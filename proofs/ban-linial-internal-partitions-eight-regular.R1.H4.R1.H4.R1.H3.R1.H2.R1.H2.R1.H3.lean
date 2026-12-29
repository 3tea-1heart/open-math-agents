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
namespace LaneCover.Pivot.Shores.H21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x15d329ac4e5ac60d54eb94e5d60d4c],
pack [0x1c4924857b6e1428f24124491c28db],
pack [0x1cc964a55f7e54a9d24926499b29fe],
pack [0x13369b5a8009ab560db6d9b6605600]]; let ends := pivots (width 117) 15 baseCode; let startsPilot := (width 117) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 117 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 117) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0xa920180201421420400000080424]; let hi := pack [0x36006d80e194010dde800cdaf7bd0]; Veto.mk 114 [(inflate 114 19 (lo) [ pack [0x7ffff],
pack [0x5c16f],
pack [0x5c167],
pack [0x0]]),(inflate 114 19 (lo) [ pack [0x23f7f],
pack [0x23a98],
pack [0x23fff],
pack [0x0]]),(inflate 114 9 (hi &&& lo) [ pack [0x1a],
pack [0x1f],
pack [0x1e0],
pack [0x0]]),(inflate 114 9 (hi &&& lo) [ pack [0x5e],
pack [0x15],
pack [0x5f],
pack [0x0]])] (minus hi lo) [[0x77ce8,0xe0000ef,0xaaab6bd,0x0],[0x7ff9faa3fc,0x0,0x6055c03,0x0],[0x5caf0e7447,0x7ffffbbf17,0xef7ff47,0x0],[0x235634df13,0x7ff1fdcb00,0x80e60bc,0x0],[0xf57fc77,0x15774f8,0x7fff51895f,0x0],[0x7ffea98b8f,0xeaeffef,0x7ff1f9ef00,0x0],[0x7ff0c100b8,0x7fffffff57,0x7ff50610ea,0x0]] [40, 64, 68, 73, 88, 89, 101, 112, 124, 127, 128, 135, 139]) (Trim.mk 56 [[ pack [0xffffe7fffb97f8],
pack [0x2fcf10],
pack [0xffffe7ffffdff8],
pack [0xffffe7ffd030a8],
pack [0xffffe7ffd010a8]],[ pack [0xfffffffffb97bf],
pack [0x2fcf10],
pack [0xffffffffffdfff],
pack [0xffffffffd030af],
pack [0xffffffffd010af]]] (inflate 56 14 (pack [0x2fef50]) [ pack [0x3ffd],
pack [0x3fff],
pack [0x2fc5],
pack [0x3f7f],
pack [0x3fff],
pack [0x355a],
pack [0x12fd],
pack [0x3fff]]) [[],[]] [])),
(let baseCode := [ pack [0x28aad145451a8863960d568a2a28d4431cb450d144a21912d144a21912d144a219129a6ad145451a8862c51a9094a934b1029549a5a2a54caa9c52a2c51a468b4a8a9c52a2c51a468b12a2a714a8b14691a2d2a290a90aa4d5569ab5ab54e2951628d2345a5455144891288538a5458a348d1625454e2951628d2345a5454e29504538a5414e2950756969c52a538a548c4a2c51a468b],
pack [0x2a794ce933a1d6aedaa7ca67499d0eb576d532cce875abf7cce875abf7cce875abf7cb394ce933a1d6af7df7d6d6b926d724bdc937998325ee4a84c9aaac2b33131e4a84c9aaac2b3304c792a1326aab0accc4c7f57f57e39c45deafeaf254264d5561599898f2a19562631c95099355585666098f254264d5561599898f254264649509912542647d5ce4a84cc95099aa9c9aaac2b33],
pack [0x2cf8c44311088427decfc622188844213ef674c442210953c442210953c4422109539a78c44311088426d55b9494a1b6b436b50db5889124ea48248082088222123a48248082088222448e92092020822088848ec7ec7e8e9067b8fd8fd24124041044111091d2090044423490490104110444891d24124041044111091d2412414c90490524124151fba48248490490a838082088222],
pack [0x30273bbceef77bd0030139dde777bbde801818bbbddef4a4bbbddef4a4bbbddef4a48c273bbceef77bd128a49898c2491849461249776eda33b7db777df77ddc6dc3b7db777df77ddc9b70edf6dddf7ddf771b7080080080e1981001001dbedbbbefbbeee36e1df6efbb8dc76fb6eefbeefbb936e1dbedbbbefbbeee36e1dbedba476fb6e9dbedba40003b7db776fb6ed7c777df77ddc]]; let ends := pivots (width 1202) 15 baseCode; let startsPilot := (width 1202) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1202 startsPilot (fun x => ([ pack [0x1bfa3f048],
pack [0x2b1bfa3f048],
pack [0x2318ea0f048],
pack [0x9031020000],
pack [0x11000],
pack [0x2a02802a008],
pack [0x2b197a14040],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 1202) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x14851ab04042464a174510109192f1180000000c0000266000026460000003cc91bb0000b07d8104108220fef8400b0000010440161b08da1080221f7e57bf1a2afa9fdfa807f8000028ee3fdc005001d14801700000832a0b8c08d800005546f801600802c00080781fe08f1039820871dd]; let hi := pack [0x3ffa5b396a8b73dbca5e5456bcf0660cf78f7c01e01188007859b80f1ef1db36eee37fd1062850410be208acc9865d086016d71cbaf2142128162dd11aa40f4506f68205788bb58c02fee45c7f7da01df790cb84300b7aae5d6e5621526d7eb210cb9b90d730577f702e654ae5db3c97fdf]; let ij := (mergePlanes (inflate 909 149 (minus lo hi) [ pack [0x40201ce3c00000000000000000000000000],
pack [0x40201ce3c00000000000000000000000000],
pack [0x40201ce3c00000000000000000000000000],
pack [0x1ffbfdfe31c3ffffffffffffffffffffffffff],
pack [0x1f0f88001031fffffffffffffffffffffffff],
pack [0x1f4fa81cf3f166405b7ea807556cc816d072c],
pack [0x1f4fa81cf3f1fffffffffffffffffffffffff],
pack [0x0]]) (inflate 909 310 (minus hi lo) [ pack [0x37170106df77e60798807ff7c3e87503abc000c002208012043b19bc00c020100006000090000f],
pack [0x3c80f8f88373ffffffffffec3fdfffffffc000c007f0801a0c3b19bc00c028334006401090000f],
pack [0x100600408800000000000000000000003fff3ffddf7fe5f3c4e643ff3fdfeffff9bfff6ffff0],
pack [0x0],
pack [0x3c4000380000e0000000004000015c0000210005080f754000000180401444002118870f050000],
pack [0x400000000000000000004000015c0000230007180f754020040602c01cc4002318870f050800],
pack [0x3c4000380000e0000000004000015c0000020002100f7040200407828008800002040003000800],
pack [0x3bfffc7ffff1fffffffffbffffea3ffffdcfff8e7f00aafdff8e0413fe33bffdce178f0faf7ff]])); let yx := (inflate 909 310 (minus hi lo) [ pack [0x684e01219800000000000000000000140846184510000908c0a00006000960c84050500040e0],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffffffe000000002200010000018840000301800000000180011],
pack [0x0],
pack [0x29de0127b80099800c0c00ccc0006d9e98d510c7fffabf5d90a00025023b3fd8c070d3bad5b5],
pack [0x284e012198000000000000000000248bd4bbe8a2effaf6d77860413be332df14a128a3fab77f],
pack [0x29de0127b80099800c0c00ccc0006d9fcc6ef86730805bcff8e0411ee139f8cc615870f873ff],
pack [0x3c4000380000e0000000000000000000002300071800050020071fbec01cc400231e870c050800]]); Veto.mk 909 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x68683e3f41c5f2002ff21e1fd3e0f5426d,0x17f0fe3ecfed5485e1f03d5d1bc000,0x68683d753f72d1655cc5e1f93dd52fc20c,0x10800800000000003d92],[0x97ffcc0000000002000000000002000000,0x68683c0000000000000000000000000000,0xc7a7f231fdfffffffffffdffc3ff,0x0],[0x3aac800000010011a12a0a000020801cb3,0xbfbfc00a00812013a23a1e06c202403df3,0x2828000a00802013a33a1e04c222c03df3,0x40403ff5ff7edfec5cc5e1f93ddd3fc20c],[0xed7b7ff7fffefffffeefffffffdf7ff3ed,0x9797c00a00812002a33a14040222403df3,0x1000000000a02c020000c12,0x800000],[0x3cfffff3ffcfb7ffffffebdbfffff,0x33d594dde001dd12e8bc1e0b6020c,0x9797c3cafebfeffe7337f5f6ff7f1fc061,0x1000000000000400000],[0x9797c0e0a63241fdc40ce1f03c5d49e914,0x3f5ff7edffd5cc5ebf93dddffff9e,0xfffffc11004c1e0080c802010080e0318c,0xa0081200223321406c222000061],[0x40403d1818088c0815910002c120020402,0x40402bfffffffffffbfff5ffffffffffff,0x40403ea4c10000880c0000080008140201,0xbfbfc0000000000000000a000000000000]] [2, 40, 52, 58, 59, 61, 64, 66, 68, 91, 111, 112, 124, 127, 139, 141]) (Trim.mk 314 [[ pack [0x3fffffffffffffffffffe3ff696bb3bffe2f924feaaaf19f9cbf78ebfe8f67675d3dffffff00000],
pack [0xf0eaa0001f3fd00039a220019ca818a0028244804d2000000000000],
pack [0x3fffffffffffffffffffe3fff9eaa0bfff3fd04ff9aa219f9ca878e3fe8766e74d21ffffff00000],
pack [0x3fffffffffffffffffffe3ff0f155fbfe0c02fcfc65ddd9e6357675bfd7dbb67b2ddffffff00000],
pack [0x3fffffffffffffffffffe3ff090000bfe000004fc008019e00006043fc0522670001ffffff00000]],[ pack [0x3fffffffffffffffffffffff696bb3bffe2f924feaaaf1ff9cbff8effe8f67e75d3ffffffffff3d],
pack [0xf0eaa0001f3fd00039a220419ca818a0028244004d200000000033c],
pack [0x3ffffffffffffffffffffffff9eaa0bfff3fd04ff9aa21ff9ca878e7fe8766e74d21fffffffff3c],
pack [0x3fffffffffffffffffffffff0f155fffe0c02fffc65ddfbe6357e75ffd7dbb7fb2dfffffffffcc3],
pack [0x3fffffffffffffffffffffff090000bfe000004fc00801be00006047fc0522670001ffffffffc00]]] (inflate 314 137 (pack [0xf6ffff401fffffb03ff7fe41ffff9fb803fadd98fffe000000003ff]) [ pack [0x1fffffffffffffffffffffffffff7ffffff],
pack [0x1ffffffffffffffffffffffffffffffffff],
pack [0x1fabffffc03cbe07e1fb7ffc7f835f07fc1],
pack [0x1dfeeffdbf7fe7ffbfefdffffffff6fffff],
pack [0x1ffffffffffffffffffffffffffffffffff],
pack [0x59eade59b5fc679bee6d7dadffde67bfff],
pack [0xb55db9156e77ffffd55bf97e2ff3fffcab],
pack [0xabbfcaeddfcadbfe3b77add5adfbdbc57],
pack [0x1ffffffffffffffffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xa71d72d69c4eca72d49c4e4a526a5a7169c4ecaa71cb5a713b29cb5a713b29cb4b6964d2223153289aa9a9a9662b51351315a89aa9a920920927530b90244a89443bb9bd5b8ed3b579bd2d44b3d39b6ee52e9ca75caa75ca72eaa6dbb959b4991a24813513914861d158994989949209209aa9a93d77a4739ab512cf4e6dbb94ba729d72a9d729cba8db772b36920920941ce6a72aad4739a9ce6a8951283bb9bd5b8ed3b579bd2d44f5cd191a248135139cd523bb9bd488e45218720967a736ddca5d394eb954eb94e5d46dbb959b490484eee6f532cf4e6dbb94a4c466452449ddcdea659e9cdb7729498cc8a484eee6f52cf4e6dbb94a4919149bd24d49dd,0x94ab4e27652d4b4e2d389d9512d4b4e2d389d9512d4b4e2d389d9512d3ddb96ebb492e502aa4d32736a5a7169c4eca896a5a7169c4eca89549c4e4a1a969c5a713b2a25a64bb49aae9ca75ca440aa4ab4e27652a9389c94208352d38b4e2765538e5a7254a7254ad389d94e5a9389c94a4eadcb71da6a5a7169c4eca6a58c58c1a974e53ae553ae539752c60d435328341820d4b4e2d389d954e396b4e2765396b4e276539696228a352d38b4e2765538e59a54932a49904c106a5a7169c4ecaa71cb52713929495271392949294285a969c5a713b2a9c72d24d220a90a15d],
pack [0xdfbeffcfb6dbedfbcfb6dbedfbe73ed8fb7dbedffbff36db6db76d36db6db76dedfdbeea6758f279338b33ea4f6ac37d57b561b38b33e9be9bb7d653f4aec61bd16ded6ebefbe6fbb96e7f5599b6caabb69db76df6c6df6ddb72a2aaed93399b48afa57d57b51b25f27dbd9bdbd9be9be9b38b33b755765ed77d5666db2aaeda76ddb7db1b7db76dc8555db2673e9be9bcb7b5ddf36b9ded757b5dd8c3796ded6ebefbe6fbb96e7f55dd595b48afa57d56f6bb32ded6eccced46c97e9b336d95576d3b6edbed8dbedbb6e42aaed9339f4dd6b7b5bb3a66db2aaedaa4d776d46e6d6f6b7674cdb6555db549aeda8dd6b7b5bb266db2aaedaa4ddb51bf7ffeffff,0xce67db6df6ece7db1f6fb7dbf7ce7db1f6fb7dbf7ce7db1f6fb7dbf7e9b3ecfb6fadbbeedee499739e73ed8fb7dbedfbe73ed8fb7dbedfbcfb6dbedd9cfb63edf6fb7efd36efbb7d9f67db7d5c926e67db6df6e9f6db7dba59739f6c7dbedf6ffdffedb6eedb6e9f6db7dbf79f6db7dbf7ddf67df7d673ed8fb7dbed673d63d7ae4edbb6fb636fb6edb91ebd715c96af57965ce7db1f6fb7dbff7fe7db6df6fde7db6df6fdfdf76db739f6c7dbedf6ffdffdd5c996e4cb57cb2e73ed8fb7dbedffbff3edb6fb7ef3edb6fb7efbddbb79cfb63edf6fb7fefffbeeae49b264f7],
pack [0x20924c201008020c201008020e108042010080920930804020083080402008302604c82aa044623120e218e4580cb31d2c065920e218d98d9251e32c6a7065913248248082088222448ec74888020820004010040100401004040208022203c49a63531d2c5392d46523039230398d98d920e212419ecc82431d222008208001004010040100401020410044418d98d9192090044423482412090e0cb23248248082088222448ec7490713c49a63531d24120a648248299b14e4b58d91100410400080200802008020081020802220c6ce4920920b2220082080041e66714e4c924124164440104100083cce29ce4920920a22008208004199c539a5b686ccc,0x9ce10080402c21008402010153c21008402010153c2100840201015383888220820920826e86d9273e108042010080a9e108042010080a9c201008058420108040202a70648209bc4411041050da64e1008040284020100a9a708402100804049049804008040084020100418402010041c44110410610804201008061081081020200802008020080200408120492cb65a69c210084020101241261008040106100804010606669a7084021008040490499050d9286c965d34e108042010080920930804020083080402008339d3a784201080402024824c0c8286994e9c1],
pack [0xedb6db7dfeff7edb7dfeff7edb5ef7fbdfeff7e6db6df7fbfdfb6df7fbfdfb6d6dadb4f333fb41a0dc31dd01b60f34a02b079a5c31dd02502524018c815419a50cbb7db777df77ddc9b7080af77fdf7dff7bfeffbfeffbfeffbdb7df7fddded036540aa02a02c4d2419c0fc5c0fc5025025c31dd38660477dba02bddff7df7fdeffbfeffbfeffbfef4fbeffbbbd02502505df6efbb8dc77db9df6e8334a0bb7db777df77ddc9b7080ae18e9036540aa02bbedd23b7db748880b1349025eeffbefbfef7fdff7fdff7fdff7a7df7fddde81284edf6dd23ddff7df7fdb684440b1449dbedba47bbfefbeffb6d08816284edf6dd3ddff7df7fdb69102c53924f4888,0x843eff7fbf4bdeff7bfdfefca4bdeff7bfdfefca4bdeff7bfdfefca4f1777ddf7dc93f74930926a105ef7fbdfeff7e525ef7fbdfeff7e527dfeff7e97bdfef7fbfdf949e24fdd24bbbeefbee6125943eff7fbf4fbfdfefd30c2f7bfdeff7fbf36db6ffbf6ffbf6fbfdfefdb6fbfdfefdb6bbbeefbee5ef7fbdfeff7e5ef7ef7efdbdff7fdff7fdff7fde7bf7edfb6b0582c30bdeff7bfdfefcdb6dbeff7fbf6dbeff7fbf6dada230c2f7bfdeff7fbf36db69e6126b0935826185ef7fbdfeff7e6db6df7fbfdfb6df7fbfdfb6d0860c17bdfef7fbfdf9b6db5b4f309658307e]]; let ends := pivots (width 3832) 15 baseCode; let startsPilot := (width 3832) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3832 startsPilot (fun x => ([ pack [0x5e07a00001f781ef20f1ebb89a76b85b5a89a240bff],
pack [0x185f87b300f1f7f1efe0fdfffebffeb8df5eebfaf9fff],
pack [0x181a049300f0f7b00ee07cea32af9e885d5c2aeae9713],
pack [0x45832300310671e7c0bd15c401e8308002c010100f8],
pack [0x4c0580000102000a20d01dcebde8b8df5eebdaf9fff],
pack [0x1811821000c104400c00e5b5d627e8308406e258b94e8],
pack [0x1803803300f0f1f1e1c00c56681016084a58012000905],
pack [0x81a832300f0f1f1e1c009ea3ebe108097046bdaf9e06],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 3832) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x18072010183c98000266fc000b8001a0005ba000be00026110719b20000000000037592890f971cffcdfce000009b5800015bfe29633ff37ff10f971cffcdfce000009b5800015b14b1cffcdffffbdfdfbf9800012db00002b658e7fe6fe7000004dac0000adfffffff8048a8aec4d92b3b7e45bc85ddbfdf806dfce0000c000000004605df8003008000000000000106010ef5a5f7fbf414849d212f6ff7e85dc3dfff8000137e00ad420000000a050002b50affedfeffe0080000b0000049c7c00c40000000462fdffbfff4beff7e0000001000046fc10189600000004020400625cefdbf800601800300007c0001806000c0001d000c00001800037ffffb6,0x3e51d0080a38e80080405133884080a0090002cbae4508502ddbe5174004020284d7108101401d0080a64800165d702dd914214f872010]; let hi := pack [0xc378cfe0c343431801990000000000430024430041c48d82230c008842c016160ec806c74f04860002203007e3660a03c008401d60cc00c800cf02803001203007e3660a03c0084eb063003200004202440603c00c240780109831801901803f1b30501e00420000000003fd1495b245524811a93192a402037f2031ff30013180c00b9d020634478230c0098c1e006f9f6f16a5a00000fea3a428e9090081192ac00001f9bec800153f0000003fb87800d4fc10b52010016f4001f4b7bb7b020000000000c0000002000000101008136ce60460fff900022768004204c60f6c989da71224079800a63747b3782600c00001d1ec54200018003a3d8a88000049,0x1e42d40500f16ab6fa286cc64b7450de474142401b8842742a41ef8b57a2db43b38cb42da1bc2d40500a01da0a00f42a6e2109078cfe0]; let ij := (mergePlanes (inflate 2486 870 (minus lo hi) (lookup2 870 7 59 3 [ pack [0x73],
pack [0x20],
pack [0x20],
pack [0x5f],
pack [0x16],
pack [0x2e],
pack [0x3e],
pack [0x1]] [ pack [0x5],
pack [0x1],
pack [0x1],
pack [0x6],
pack [0x3],
pack [0x4],
pack [0x7],
pack [0x0]] [ pack [0x11f8ff3f77fffbc31fe7e3f77feffc2000005518152a01ffdf406db6db47e6bb456db5bd01b6db6d1f9a8b6db6dd7a1b6db4d4d56db6da3f35d6eaf408007e01d8159580000000000000001ffdd4d4c0d6ef2018c7056560001f23401adee03fffca734d0b530000000361e00],
pack [0x3fe1f07c0873803fde0f81c38738f03dc38547fffdfbe8156bbfab6db6dbd594d8fb6dec6eadb6db6f5651db6db678d4db6db2b2bb6db6deaca7b3f1ab800000000000000004400401800000000000000ffffc00000000000000010201ffff83fffc00000000000000003ccfc0],
pack [0xe0700c080000002e0181c080000003c385400e640808156bbaac924927ebab248492139ab249249faea92492498735249275756492493f5d584c0e6b7f2015807c0000a61bab3338214eb200000003ed6ef158630e000000000cc95badee23fffe00c307000766ed3db40e1a]] [ pack [0x1241223ebe92],
pack [0x7ffc00000000000]])) (inflate 2486 765 (minus hi lo) (lookup2 765 7 186 23 [ pack [0x11],
pack [0x13],
pack [0x44],
pack [0x0],
pack [0x6f],
pack [0x60],
pack [0x0],
pack [0xf]] [ pack [0x3aa17],
pack [0x6c3db2],
pack [0x72c6e1],
pack [0x0],
pack [0x19e27],
pack [0x1ce00],
pack [0x44fc02],
pack [0x201fd]] [ pack [0x1fe27ff0177f05bf3ffffb3df009db816f84030ffe3c00fff3dcb03edd12100d9fff807801965f50ffffffecb200ff65fffffff2b7df07fdffff9fef03e00bf3f8ffaffff0681f8808020b1f007c3e063d3f7420230c00c7ffd83b6ec186c180],
pack [0x1bfc780060601810cffc383c003018060ff43307fe3c181e0c1000009864edf01ba8007801800f5000f0030010000000ffffffff7800fe5dff7f81e7fff3f43fff7ff9d3bf881f95e0fd7f1f007c3e8e3d3f743beffdefff71fff4e9fff7fff0],
pack [0x19806000004000100a7c383000001000060403053e30001800000000980000001ba0007801800f4000f0030010000000fffffff4a7ff4fffff801e1880000fc01ca7862c74fffff0000c0fffffffff17fffffff0230cc0ef8e383fb9c1ffc1ff]] [ pack [0x30000000203f500a00140048d7fcf8d9ffffff96ff3cb3f],
pack [0x28000a20c0f01e3fffffffbffffc03a529c00000b0800],
pack [0x1f00001c05fea001400b6e80304268000c10dff80033],
pack [0x30304000a0f5c0280000400302022529c18480cc30c],
pack [0x10000000000000100000501000000124000400]]))); let yx := (inflate 2486 765 (minus hi lo) (lookup2 765 7 138 14 [ pack [0x60],
pack [0x56],
pack [0x29],
pack [0x0],
pack [0x6e],
pack [0x34],
pack [0x78],
pack [0x2]] [ pack [0x302c],
pack [0x2355],
pack [0x21eb],
pack [0x1c00],
pack [0x1b23],
pack [0x1f04],
pack [0x1f04],
pack [0x20fb]] [ pack [0x1a7c1cf1e0373807c5f7180e33f00cbe09f1f1e2fa0c78063c150108f864fff0bbaa03f81802835407f030050818182807f0300487ff4de200819e1880603fc01c80062c64fffff2515c9effffffff17fffdfff45813d1688e383f99c1f9c07f],
pack [0x180000c18004200404f61800330000a0000101827a0c78063c150108f864fff0bbaa03f81802835407f030050818182807f033fb5820b61fff4981147270f03c025ff1023b00e3af7973d3671d9cce1ecd0e33ef7f7f3d9741073066398e398f],
pack [0x1a7c1c3060331803c5b1180e00f00c1e09f0f062da0c18060c0000009864edf01ba000780000034000f000000000000000f00000202006020037e0f33deff00fe12008d1b000e3abdff2f3671d9ccef6cd0c33e7f8ff1f8430c3f0061f8e1f8f]] [ pack [0x3ffffff55dfffff00003ec0000000000001],
pack [0xf3dfe3ffe00000dfc041200005070021e2],
pack [0xf3e01c00001833e42040200007087c001f],
pack [0xbf20000000003ec000000803de01]])); Veto.mk 2486 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x2605192fa3c,0x7fe6d45db,0x266aae545d9,0x200],[0x5f800000000,0x26000000000,0x787efffdf,0x0],[0x3e7feefefdf,0x7f801123a20,0x2600112ba24,0x7feed45db],[0x67fffff6ffb,0x5980112ba24,0x4,0x0],[0x7ffffbfe7,0x7881d45c,0x59ffe6fbddf,0x1100020],[0x59f866ebb8f,0x7feed45db,0x7f800804200,0x112b824],[0x7f82801d454,0x6fbf7ffff,0x50000002,0x7f904080000]] [2, 52, 58, 59, 64, 68, 127, 139]) (let caps := (lookup2 808 1 238 13 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x821],
pack [0x1024],
pack [0x10a0],
pack [0x8c7],
pack [0x0],
pack [0x4f9],
pack [0x15e4],
pack [0x1468],
pack [0xb9f],
pack [0x8]] [ pack [0x44c1318b000000000000000000000000000000003fdddbc007fffffc003fffffffffddb8e003ffffffffee7ee86e0007eff7eb7f300000801ffffffffdc00000000010001000020002]] [ pack [0x4bbfe40efba3689f9a90354903ca29400000120c21b400984222200000f],
pack [0x3ff7ff60c000800000001400183c104252956083e04002800758001b700f],
pack [0x3b4002d5cd10006094000000156020040000100000000006682000000040],
pack [0x4bc012000000080040000008800000000000c0018000009800000000030]]); let marked := pack [0x1100c000000000000000000000100800000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 808 [caps.take 5,caps.drop 5] (inflate 808 214 (pack [0x44c1318b00000000000000000000000000000000000cdb0007fffffc003fffffffffcdb00003ffffffffee7ee80e0007eff7eb7f300000001ffffffffdc00000000000000000000000]) [ pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3ffdff80fe05e000ffc00407ffffffffff8fff00fc703f8003ff07],
pack [0x3fff7f7efdffffbffffffeffbff7fffffffffffffffffdffffffff],
pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x4bb7f6edddfffbffffffeffbef7fffffdfffffffffffdffffffff],
pack [0x3ffc000d1bb2006d035bb3f8618dad6efb7fc66d3787ffffffffff],
pack [0x3ffdffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3fdb76eff76b76deefffebad6f7bbddb7ebb7dfbbf5ddddb7fb],
pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 808 6 (marked) [ pack [0x1b],
pack [0x3f],
pack [0x3c],
pack [0x0]]),(inflate 808 6 (marked) [ pack [0x0],
pack [0x3f],
pack [0x0],
pack [0x0]])] (inflate 808 6 (marked) [ pack [0x3c],
pack [0x27],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x3],
pack [0x0],
pack [0x24],
pack [0x18],
pack [0x18]]))),
(let baseCode := [ pack [0xc691aadc9c6ea56626b15682d2455c68b468cf1a29b4c4e4d1349145321564339642ac8445d55c68b1c691aad5ad4a52ad6b9ab1555c695589638d1638d2355c4b5d4d6b147122471244a989534a6694e6ac55571a556258e3458e348d5712a2c8eea2552790aaaaae6ac55571a556258e3458e348d5712b4cb2a52aad4b9ab1555c695589638d1638d2355c4b5c9c6ea6ca29696a4a8c8c8a2281294e6ac55571a556258e3458e348d5712a2c8ee46857512caaa8ab9ab1555c695589638d1638d2355c4ad2aa94a529573562aab8d2ab12c71a2c71a46ab8957271b21b2229696a4a8a28a2281299a539ab1555c695589638d1638d2355c4a8ae46857512ca,0x12b52ad6bab2dae42a2228452a6d31d56926aad24d5b4c7555a52ada3ad4d91bac8dd69236d1753d753d6948d96922ada3ad29452c953529643393219c9a489a9a09a52365d4753a8ea69228ad25155a4a2b698eaaa4ea4f2155695a0b491b75b3d5b354eca6d31393215723b0d69226a642aea3ab215723428d46e85a2e2c55468b14691a2c7162aa3458a348d1638b1551a2c51a468b148a455723b0d62dcb698beb8e9884852e5cb93e3b93e3b4a454b237591bad246da2ea7aea7ad24554a529c9c66cf525a644a90850850a90aa4b10428aa90b2cb9ab1555c695589638d1638d2355c4b9ab1555c695589638d1638d2355aa9cd58aaae34aac4b1c68b1,0x4c4a50ad4b5589638d1638d2355b96b5aa8b122c71469458d628d1628d6345b9656d6d25015a92942b52d16258a3458a348d16a4a52a22c48b1451a516258a3458a348d16a494b4a69aad694a529b4ca56d652d2b49115642d2455a488baad45ad6b5ad509509642552d6b5aa5ad52d51452855351d490aaa2c5a9d615555312acb90a8b6b4c51a855a9aa6254c4a4ad6bab2dae42a264aa942298a71044aa8912a54845554c4a92640a25a53144a116a4a98953129294a6a496990289922daeb2aa628d5a9ab1531292baad756ed5d6d7491544b4d6454c512b52562a62525314a6a5caaa5a6922294d312a8b16b5855555312acb90a8b6bacaa156a6a98953,0x55aa28b1451a2c51a468b0055556a5445891628a34a2c4b1468b14691a2c01695551162458a28d28b12c51a2c51a468b0062022a9b4da554bb5748e345806d351162458a28d28b12c51a2c51a468b0055620895584110822ad16258a3458a348d1634589628d1628d23458d16258a3458a348d162b56b5ad1638a3458a358d16e5a2c51468b14691a2e4ab5aac4b1c68b1c691aad56bd5aa2c51468b14691a2d49458a28d1628d2345c956b4589628d1628d2345aad3aa54a4d4253146a5055a9aa62894a02b52549a69c68b92ca6d3145151628a3458a348d171294284aaa952a5285d4b2145151628a3458a348d171284b52aaab52b56a5d4b215aca0ab535,0x29a68b1c51a2c51ac68b20d5556ad545891638a34a2c6b1468b146b1a2c836b5555162458e28d28b1ac51a2c51ac68b20ea42ad485555162458e28d28b1ac51a2c51ac68b82083aa8b1451a2c51a468b1aac4b1c68b1c691aad6aea502d2aae5542349b5aac4b1c68b1c691aad5aea5a5a52ab4f55aa369b5aa8b122c71469458d628d1628d634590694b95508e345806d355a921556104eab12c71a2c71a46ab5aac4b1c68b1c691aad6ab12c71a2c71a46ab55ab5ad6104d555162458e28d28b1ac51a2c51ac68b82083aa8b1451a2c51a468b1ab41b5d16258a3458a348d16352aaed5d2349b5ab6b6ba2c4b1468b14691a2c5a52ab4f],
pack [0xd4f53b5daadfaeef6398cf95de6dbd4ed54cab53359c50aaf3779b66be8cfd2aafd19faeadc71d4f95d4f53b54ef7bdeef7aab95471d4edcaf2ba9b2ba9ea76c4bdf5b3b1c753e5753d4ed8973c9339caae551c753b72bcaea6caea7a9db12e2556faabd25f55eeeeaae551c753b72bcaea6caea7a9db129cdb6bd2eef7aab95471d4edcaf2ba9b2ba9ea76c4bddaadfadde39397a4b8d8d8ab68139caae551c753b72bcaea6caea7a9db12e2556ed254fd55deeedbaab95471d4edcaf2ba9b2ba9ea76c4a73baf4bdef75572a8e3a9db95e575365753d4ed89776ab7eb77639397a4b8e38ab68124ce72ab95471d4edcaf2ba9b2ba9ea76c4b8eed254fd55de,0x53ad3e739d96566c06666ecf5be7156f6f259ede4b39c55bddbd6dceadf5bf56dfab6ef32df2fd6efd6eef4cb56f36dceaddeb66af8cbd657d2aabe9555bcc965e55bd32d5f556beaad6f36cdded9bdbdb3738ab7ba4ba4beabff93e577996f1aad1a2c4a8d67142abe8cf699a4ef32597d19faab7e8cf692a6712f9be5ae551d4f95d4d53b4572a8ea7caea6a9da2b954753e575354ed118ac77f699a4f6766fad7baab5ab6818d2abb5b57b5b577a6dabeadbf56dde65be5faddfaddde6dbce739daadb97d25e322795855855b95ba4bb6a9dbab0b6daab95471d4edcaf2ba9b2ba9ea76c4aab95471d4edcaf2ba9b2ba9ea76bb955caa38ea76e5795d4d95,0x7d4eb4eb4edcab2ba9f2ba9aa76fdfbd9b9956657554eccaf2aa9b2aa9ea66fdeb6b6b6b4dd69bad3ad3b72acaea7caea6a9dbf7ef66e655995d553b32bcaaa6caaa7a99bf7adadefbeef7bdbd5baddab6b6b6b7b799dcec1de673bcce7614cd6b5ad6b42142164a5d6b5ad6bd6b5eb77df78df777dc9d67a6cde9f637d75f53edbb099b5b7d55b8dd69bbea77d4edef7bdb6d6ec266edefbc6fbbbf726b9e9b37a7d8df5d7d4fb6ec266d6df556e375a6efa9df53b7bdef6db5bb099bb66d6f7bbbeaadd69bf9df53b7bfbf7b7beedeb7799ccdadef777d55bad37f3bea76f7f7ef6f7ddbd6ef339addf53e99339c8cf5d5f53e59b019959dece335a4efa9df,0xc29ef995d553e5553d4cda9f77776cdccab32baaa766579554d9554f5336a75bdd3732accaeaa9d995e555365553d4cda9ee559efadd6f7defbbddea76a6eb73732accaeaa9d995e555365553d4cda9f76e4d73cad275a4f9b72acaea7caea6a9dbadcab2ba9f2ba9aa76eb72acaea7caea6a9dbbbb39ce732baaa7caaa7a99bf7e655554f9554d533756ad6e5595d4f95d4d53b5d5bb09e657554f9554f5337efccaaaa9f2aa9aa66ead5adcab2ba9f2ba9aa76bab76135a6dc6df556eb4dd69bbeaadd69bad375befbd4eddfd6eb734d3732aaaa7caaa6a99b53ad38deeead5ad5a7b0760cd3732aaaa7caaa6a99b538dad3eeead6ad5a7b0760d6d69bad37,0x3bef995d553e5553d4cda9f77776cdccab32baaa766579554d9554f5336a75bdd3732accaeaa9d995e555365553d4cda9ee559dcab33732bccaeaa9d995e5553e5553d4cddaab7db9955553e555354cd56e5595d4f95d4d53b776f6f4eb7bbbeef6f5bad6e5595d4f95d4d53b756f6d6d6d6eadec29ef5bad9b9956657554eccaf2aa9b2aa9ea66d4fbdefbbdbea76a6eb7ddb93acf2b49db9565753e575354edd6e5595d4f95d4d53b75b9565753e575354edddd9ce72b49f33732bccaeaa9d995e5553e5553d4cddaab7db9955553e555354cd5dbd3adb72acaea7caea6a9dbbb7bbbeef775baddb5b5b6e5595d4f95d4d53b756d6eade],
pack [0xa92a4c1629ca3c758184c430a09e1291029332a4435179218728278868cc51888519881c1caaaa904aa92a4c268c63188c62664aaaaa90325495524955254983971479a2aaaa412aa4a93052430dab319992aaaaa40c9525549255495260e58b624a3a125b47c88889992aaaaa40c9525549255495260e5d1e38d2588c62664aaaaa90325495524955254983971629ca3ce863a3a4b22e1e1f6b6aa319992aaaaa40c9525549255495260e58b624b123451d0e888e22664aaaaa9032549552495525498397462309718c44cc9555552064a92aa492aa4a93072c58a728f3b863a3a4b22861f6b6ab6acc6664aaaaa903254955249552549839628b123451d0e8,0xa4c248c63030e0c0a2aab1558c545e44544988a893151791114270a8c88994648a324545cc8651c851c8549732d04f0a8c8a13884a0c22625188868c4435172630c3525ccb471068e20d04f10a0e21141c42a2f2224b64b68f954310c2a2e64ac48acca9310d45e4868cc588864545c98d198a38828cc5891a21324310c992aaa904aa92a4c34c955548255495261a64aaaa412aa4a930da6d34558886458316423220f237ef6ad4a96c48d2c48d2849e168c914648a8b990ca390a390a09e118c63629c8b5259011223e6ba6be23a24b24418e23cd78e2664aaaaa9032549552495525498396664aaaaa90325495524955254982233325555548192a4aa924a,0x829309309232549552095525498106318644a912aa29022549452494525488107070707096612cc24c248c9525548255495260418c61912a44aa8a408952514925149522041c1c18e388c631c183c1c307070706282664408a0991413220545108421084924924a491084210c10860845146d1474590d82228d192c7452460a48c3028a383828acd1612cc149829208c63030e0c0a28e08a368a3a2e434188a3464b1d1491829230c0a28e0e0a2b34584b305260a482318c0c383028a3828e0c00cc1456612c8260a482320c6060808706826451c18019828acc25904c149046418c0c1010e0d04c8c1e0a48a34631d149260a48c3028a38300334584b305260,0xa88644aa8a4128a4a91072c44440c322548955148112a4a2924a292a441cb83110c8952255452044a928a4928a4a91072c86088bc1e0c7182024ed4884b7070c8952255452044a928a4928a4a91072c44868311c25b84b638c9525548255495260a3254955209552549828c9525548255495260a206318c895514825149522041912aa2904a292a44060c1192a4aa904aa92a4c1183028912aa2904a292a4408322554520945254880c18232549552095525498230605184b66860a2b3096612cc1456612cc259a38e3a91004e0f07451448955148251495220a4c24d0888c18218490220451448955148251495220a4d0c24888c10c18490220460e12cc259,0x218644aa8a4128a4a91072c44440c322548955148112a4a2924a292a441cb83110c8952255452044a928a4928a4a91072c860890c110c8952255452044a928a4928a4a910b71db0244aa8a4128a4a9109192a4aa904aa92a4c140c0c97062208093783c1192a4aa904aa92a4c160c0e0e0e88c1c0a88b83c18644a912aa290225494524945254883963182024dd4884b7071121b0447096c64a92aa412aa4a9305192a4aa904aa92a4c1464a92aa412aa4a930510318c7096c70c8952255452044a928a4928a4a910b71db0244aa8a4128a4a91090325c18c9525548255495260a062208093b83c1038383192a4aa904aa92a4c160e88c1c],
pack [0x7fdff790162803440e7b340eb8e3d7fde7fdddfff9618fdc80ae38ff2033407774066a23c2fdf7fdff7fdff7b70842108843ddff7df7fdeffbfeffbfeffbfef6da1005c3f7dff7fdff7fdefbc61ecc10f77fdf7dff7bfeffbfeffbfeffbdb687bb8805d36d0028888f77fdf7dff7bfeffbfeffbfeffbdb6e0820e3688843ddff7df7fdeffbfeffbfeffbfef6da1016280288a1c1c6de18282d8c4f610f77fdf7dff7bfeffbfeffbfeffbdb687bb880dcb402e8888823ddff7df7fdeffbfeffbfeffbfef6db8223cda10847bbfefbeffbdff7fdff7fdff7fdedb44058a00a20a1c1c6de18a2d8c4f7b3043ddff7df7fdeffbfeffbfeffbfef6da1880dcb402e88,0xf7f378421e1878515b333de5ef5863b4587e68b0fcd618ed11731eb0768c501b680db58672814037403758d9cb5c71eb076b98ff7833631bc0777203bb9619f9903963672d00ef201de5c71feb83fd1707fac31da26da6da005540d03ac3395f771f777fdfe5863f7203340779b5867e640668077a033406e59ecd40d02f7fdf7fdff7fdff7a7bfefbfeffbfeffbd3dff7dff7fdff7fde9c4e24540779b40ce941cac31d95084f7b55a0372a0372ae6e3da036d01b6b0ce502806e806eb8e3d08421016274936f0eeda184dc4d821c26de83e682309a083ddff7df7fdeffbfeffbfeffbfef6dbddff7df7fdeffbfeffbfeffbfef221eeffbefbfef7fdff7fdff,0xe7dfcdfcdfeffbfeffbfeffbfef6da10fdfff7ffdfffdfffbffffbffffbfff6dbc3c3c3cdbf9b7f37f37fbfeffbfeffbfeffbdb6843f7ffdfff7fff7ffeffffeffffefffdb6f0f0820884210f1e0f063c3c3c3c22e3bbb516b8eed71dda8ab618c6318c75c75c7d7118c6318f18c78c430c1e0c182a127da30609b43833479f7861456c1e1e7df7e0f9b7f3efe7df18421e1878515b031860f060c1284be68c1826d0e0cd1e7de18515b07879f7df83e6dfcfbf9f7c61087861e1456c0c707879b7f3efbf9b79bf9f7c61c343c3f771bc2e3bb60f0f36fe7df7f36f37f3ef8c3868787eee3785c776f079f78c18210e0cd379f7861456c1e1e6df83e6dfcfbf9,0x1568bfff7fff7ffff7ffedb4444787efffbffefffefffdffffdffffdfffb6de111fbffefffbfffbfff7ffff7ffff7ffedb509f684f078410fddc937fef6dbc1fbffefffbfffbfff7ffff7ffff7ffedb445097cd0f36de6da0fbfeffbfeffbfeffbd3effbfeffbfeffbfef4fbfeffbfeffbfeffbd23c21087ffefffeffffefffdb6fffdfffdffffdfffb78f1f7fdff7fdff7fdff791e1456fffdfffdffffdfffb6dfffbfffbffffbfff6f1e3effbfeffbfeffbfef23c28ade6dbf0f9f7dfcdbf9b7f3efbf9b7f36fc0820ffdedb783c186187ffefffeffffefffdf7f37e1888f1e31e6f45a8b6187ffefffeffffefffdf7e1f37888f18f1e6f45a8b7879b7f36f,0x228bfff7fff7ffff7ffedb4444787efffbffefffefffdffffdffffdfffb6de111fbffefffbfffbfff7ffff7ffff7ffedb509f6a13edfbffefffbfffbfff7ffff7ffff7ffe6db6de3fff7fff7ffff7ffedf7fdff7fdff7fdff7a78784dbc223f77259e0f1f7fdff7fdff7fdff7a78787878708f0515685e0f0fdfff7ffdfffdfffbffffbffffbfff6da10fddc967fef6dbc111424fb43cdb7dff7fdff7fdff7fde9f7fdff7fdff7fdff7a7dff7fdff7fdff7fde91e10843cdb41fbffefffbfffbfff7ffff7ffff7ffe6db6de3fff7fff7ffff7ffede136f0fbfeffbfeffbfeffbd3c223f7724de0f1e1e1e1f7fdff7fdff7fdff7a78708f05]]; let ends := pivots (width 10174) 15 baseCode; let startsPilot := (width 10174) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 10174 startsPilot (fun x => ([ pack [0x7dda7f5ee5ff8febbdeb9f74fdfc7cdcdcfc70bfe1fffedfdb3ffffbf1ffc1cdfb7ff439bf6ffebfff7fffcdfb7ff17c55ff1fe2fff7b0711ffea28064ffd7ee37c13ea78da027d4f1b4],
pack [0x37dda7fdf1d678febbfec5f77d8fc7cdcdfffcefffbfffedfdbff3f7ffffffffffffffffffffffffffffffefffffffffffffffffffffff1fffffffffe6fffdfeef7fdfefffdffbfdfffbf],
pack [0x368d83ecff9be09a83f0f8571bdbc7cc0df1ffefffbff8e07dbe7e7dc7fe3fbb1c43c8dcfeffeff43a4fab7fffffffffc5e3ba2ffdd6971fb71ffabde6efc58eed785ccf7f5f6bc1afebf],
pack [0x15c24791ecfd8fe39ae7da376dc44c1c02e3fe00180070d800d9d9ab8e1c4e7e3fc7fb76108191fc5b85493004000e83aa46e53d2296800412200020016ec00000483208080105110010],
pack [0x15427b5eecf5042badeb8551bca420dcdcfc7086c1177e1fc300dfbbf07fc04dc370a009b86e143f0f7e1fcdc378a133ab98fefd1f7ff1ffeddffffe6fbfce60f73cc45dfdff9a0bbfbf],
pack [0x30080148110088bc11204402201185c000393807002a008c018df00b40204be0bc1b503c17836a00b7116e283c0b503d3aa66e53d269ed09ef3215d760b4ec98c407cfaf8785f9ddf0e1b],
pack [0x3691808d7fd9609a0836fda47e4c44c5c5f279e493bffd24d49ea6b4edfa97fb23ecb7ff647d96fe492c924323ecb7e8ff7e53f02dfe431f18f1ef68864911702b5b130078d2822c4f1a4],
pack [0x368d81600110b824118005a36417810808149aefffa48a49292f4b4452dd23ff6bc8a5ffed7914bc0008001763c825c6c55995ac20929612eecc15d7e0b911feef77dcefef5ffbbcfdfaf],
pack [0x37c1a61081142040a24805f065040200000000e001800000000000000000001b00404883600809152eca5d83805048e80019818c0301bc04f6cdf62366f038660000cc458605d9a0b0c0a],
pack [0x300000000000000000]][x]?).getD 0) (groupPaths 8 (width 10174) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xff3dffffeff49fefffff7feffdfe87ffe00000000000000000000000000000000003e97e701efffc00418bf6a753fbffffbfdffbffff7fbff7ff111146490f80002d7d5250050002400208000000000000960b820000000000007c413300000000005e797faeffa7d027dffff7e7bffffffdffffeffdffbff7e0038000000000000d63da360041000000000000b4d600000000000000078fd080208000000000005fee17f93000000e0000000000000000000006ba404cc80104000000000002d0eb8000fa40047200820000000000017fb82f10000038000000000000000000001ae013d200104000000000002c4eb8000f80047e840104000000000002fe5e,0xfefc00000f000000007fcd008005f800000000000000ffbebbfbffefffbff7e000007800000003fe6804002fc000000000000007fdf77ffffbdfef5efefefeff7fff7bfffbffeff89249408110249324cbffff9f4ed4bf9f5fcfc99dfcebbf3fdfff3bfdbfbefd5eb0ffff9f4ed4bf9f5fcfc99dfcebbf3fdfff3bfdbfbefd5eb0f9dfdfff6b7fdffffedfdf2ff670fdf7ffcefefffb5bfefffff6fef97fb387efbfffbfd5fedff9f59f9f933bfbff9fefff9dfedff7fbf57affffffefff8f7ffc7bfffefff802dafaffffeff7feffffdfeffbffffbffebfe2d8ff77fffff7fefff7fffffdffff7fefff7ffff7ffc7bfffefff8f93e95ffffd77fdc781c7ffdf,0x188018c0000000f6fffbff8c99cffc0000000000001bfd3c000c400000005dbffd720500980000000007df5c178bf5dbebfb906804c2000000000d797bf7f899cffc0000000fc2dd499cffc0000000000003fd7d72dfe0000000001f07dfae858177fe0fffbd6939ff8000000000000feff7ffeffe0800c20000000003004ca0000000062006300000003dbfe4000aa000000001bf00055000000001eddb204055000000000df7e4000aa000000001bf00055000000001eddb204055000000000df7e2db7f3fbcf7fbffefffbdeff7ffbfe5f97e0ffefbb6c28001800000001aff7f9fe77eaefd2b6c28001400000000efcfeffb76bdefd29dfdfff7ffdeff7,0x84ce7fe00000007e16ea4ce7fe0000000000001febeb96ff0000000000f832673ff00000000000006ff4f0003100000001640a0130000000000fbdbffafae0bc5fac83402610000000006bdbebfbcbdfbfc3efd75a673ff0000000000000fd1605bff83ffdfbfdff8200308000000000c01328000000]; let hi := pack [0xc00000100b6000000080100201f80014db0000001e9b60000007a6d000001c1c1c16c18fe0000188be740958ac0000004000000000800000002ee2f836f847f1d00005adeaf5fdba29b128400600380129247c588001b25e00012cc48102604cc9a1868001001800182006081800000000000010020040081fe00e03f0007000500001c0d2080a20060040034b018ff01f1c07000ff8002c6904051003002001a0114836c7f8e3e0380c7038003f0007000f7805b8b1140c200000180100052f0073ff05b88b84061000000c008002804550efe38e00e331c0e000fc001c003de01e2c0dc08230000180100051b0073ff0788b8160082300001801000500a1,0x3d5a9f0000000008032572bfa0603014180a02c1d0000440000000000001ead4f80000000040192b95fd030180a0c050160e800008000000000a00000000000008000000010076db6bf7eefda000014000000900b4000a01036220104400000004000000100a040000000900b4000a01036220104400000004000000100a0400220000004800000000000800109000000110000002400000000000400084800000040080000000a60206c4400000000002000000004028100000000001000008000000001380400000000000000000000000000000000180700800000000100000000000000001000000000000800000000136cb6a00000080030003800e0,0x2270440030000100000000306630000400080c06006402033180180c06000200000ddac024201300000800a12870000000006e961129009800005006000007403000000180103d02b603002040608000600400008020008400010000f800016a528800000000900600010180000180001000000001e7822000c00007b8e22300130000089c11000c000040001a03e0060000a80240d55001015054000000dfa028202a000000081a03e0060000a80240d55001015054000000dfa028202a000000081c2480000108000000000010000000180680e0000000301860300000000000000018805002d40300618300000000000000048940002d620000000000000,0x37a018000000c0081e815b018010203040003002000040100042000080006cd80c00010182000180190080cc600603018001bb580484026000010020000050943800374b0894804c00002800000003000003c00002400c00010180000180002a94a4000000004000079e08800300001ee3888c004c000]; let ij := (mergePlanes (inflate 7090 3206 (minus lo hi) (lookup2 3206 7 737 8 [ pack [0x45],
pack [0x30],
pack [0x0],
pack [0x7f],
pack [0x72],
pack [0x5e],
pack [0x5e],
pack [0x21]] [ pack [0xa4],
pack [0xcf],
pack [0x84],
pack [0x7b],
pack [0xb2],
pack [0xc],
pack [0xbe],
pack [0x1]] [ pack [0xfffefce7fc92e49725c97dffffdf9cc8888e9090c8912243bbbbf777eeef55d2eaa82087cff80640b3bff8ab71926e2d75a1f9e7b087cff80640b3bff8ab71926e2d75a1f9e7bff926ba5b24d9aeb47fe7fcdddcffc935d2d926cd75a3ff3fe6eee7fff7fc03202ceffc9371926e2d75b26fcf3fe8f35adf6949f4a4fb5bec89eff9fffff999ffffff219e6679f7fa1ea1267e7ffffe664fc1219e7ffffe6799cb99a5ccdadf6f82dffe44bbf7e2fdded6f77146fe5327c51bff026f5ed7ffadf6bfefff24f39ffff999ffffff99e7ff838c0f0f81d97df91cc70e3b9c1b5bddcfe53cccac3ff02557f0ffe3c01fc03fe0fc63e3e018700ffff03f1f000fe01f,0x92144932485124f0028324851247340c12612700c080041044864115009312428994c282646f992441032447324a490a248e693249030700c084112000864115490a24992428927801410093258512646090a0df324cc921040c911fc1fc739fe2afe0fe39cff156aafbeaab925c92faaae42e42ef3f7f9cfffe5495affe7257ff94e6497ef3249fe49724beab92e4bef],
pack [0xee0aaed24edb925db725d55dc155da4f7f7adf4fef4fbd3aaaa8d551aaa200d2eaa82005ca57847cabd13f77a24967de59c0df932005ca57847cabd13f77a24967de59c0df93289fff2c9c92cfcb3bdd7e2a5ddcc4fff964e4967e59deebf152eee67fa72bc23e2af44fffa24967de59c966fc9ababbdadf64240212035bec40c7a40535344400acac9441110477f11641210114fffd11200094412b9ffd1044204410221adf607f3ffe44bbd7a2fd56d6f770004108900003fffdaf004201ffff35c21092084ff5b44400ffae441000fcf3e1709e8101f91cc50a2b941b5bddcfd08220003fffd957e05541c007c02be0f80241e000700afbe0120f0003e01f,0x2db1d68fb6c75a0f953abb6c75b4f340ef1f507ddc480048e4a07051500939b63ad8fe3ab506fddb44061c3b9bb6b6d8eb69e68fb4103bfdec4839280009705156d8eb47db63ad07ca9d500931fc75b5072d8eadfbb6eeda101870ee7bffbef7f5eafdffdf7bfaf5657baaddedb724bab77b6b92ba10555da6ac7fedd3f9f6b7fac2b49240008931276dc92eadedb92eaa],
pack [0x7ff0011c000124800249e00ffe00200707f004f804e013ffffffffffffffffffffe0001c3ff863cfb7f3a673049669cf180dbd38001c3ff863cfb7f3a673049669cf180dbd38f9b6e781892cb9e33dd6fea7ffffcdb73c0c4965cf19eeb7f53fffd87067fc31e3edfcdb73049669cf18966de9fc0c01adf64240212035bed7eefe40ffff44400ffff9441110477f5ff4121013ffffd11200094413ffffd1044204410221adf607fbfffdffbffffffffd6f773fffd08900ffffffdaf00c7ffffff3fc7fe92084ffff44400ffff441000ffffffffffffffff7fefffffffff5bddcfd08220ffffffdbfff0ffe3c01fc03fe0fc63e3e018700ffff03f1f000fe01f,0xc0071003001c14080000300033e3f10e00e020439ffc71c20f03ff6071401800f0180010000003ff9f1c40000000600067c70038fc4020439c7083ff8f03ff0060038801800e0a04006071e0300010280600000000000ffe7c7107d5fd73fffbffeafeb9fffdff5438f1100002493c44000129303f80023ffc88019870100fffc861248728907e0000924f1000124f0]] [ pack [0x40001000000010000008520be09448affffff63e020000400008000100001008104db402010209b6804000080002442447cffffce19ffedffec91100003bdfeb48a1fd80fffe5ffffffff8002bdd22801fb07ffa513fb289fda44],
pack [0x1e0051801c81800010c0000e53ffff974eafffffffff9eefffdffe7bbfff7ff7f7fbfffdb6feff7fffb6ffddfffbfff8000000000000000000000000010000000000000000005bd800500281800000000000000000000000000000000],
pack [0x1e0011800c81800000c0000601f41f030600000009c19c2020000e70808000300000000002000000000003840400007ffffff800000000607fe07fffff0000000000fffeffff7ff807f83fc180000003fff81ff800000000000000000]])) (inflate 7090 1306 (minus hi lo) (lookup2 1306 15 198 26 [ pack [0x1e46],
pack [0x4f54],
pack [0x774a],
pack [0x0],
pack [0x32a0],
pack [0x217f],
pack [0x0],
pack [0x57df]] [ pack [0x29382e],
pack [0x3a9d325],
pack [0x296b18b],
pack [0x0],
pack [0x887bbd],
pack [0x2cc2d18],
pack [0x97514],
pack [0x3002e3]] [ pack [0x3fffa868ddc0c31cf3303041cc0c01b7390583133619c818639e7303003981803ffd4346ef620b9d83133619c8f9c8f1c81847ce478e40c3e0201498452610c008805c303806004402e181c3c618534ca80a3f27d47e4f80000bf3fe9ffff41e8dff8ff1fc7fd3ff3f0a276fffffdffffcbd67d14e641021d100fe07dfffc7ccc5e3efc7fdf53168ffe0ef00e3ef2befb96bfca3fee3bf07080703787866776ff07a99f],
pack [0x3f7bf1f1e9c3c750c3c0c0c1f27219a639060c38090001fbea18700007b842403ffd03064fffd31c001019110ffff0e1f02007ce070e0001ee393cddca3ff3ddbf3defc779868dc10f7823cbc1658001159fff3fdcfe4f98003ff3e16ecffb128fff7feffdf493fe0002266fffe449ff7c0545a0b1bbefdf6e5ffe04fff038b8825cefffe51a2095ff80f0001c10ac2c47ed02a01117bc071000008481e81f681005a07],
pack [0x3fe7a00000fcf8b00000007fc21201e00ffc001019110e1c16001c0c087e4e433f3f8c89076220060c38191108f8000000003ff180018101f1313cc580288cd19821c604417eecf9ee363a0e2124841014ee78e63ff1fc60787f8f1e01f33f0e8df3746e8dafd3ff3f0a27d9e7ffde691dfd65a03ea3a1db4a53fe03ddf0008c80e338001ff120289fe0e000006728fc0179fca3f003bf0700000338186017fff078807],
pack [0x3f63a00000c0c01000000041800001a0090400101011081802001000003000003f3d0000076200040010101108a800000000054000000001603e3ce78f316ce2e842f7088667174217b8443221c70415a76e78e61cf1cc67e7ff8f0df1fff0060e0f0fe1fe749000000006fe1fe449fd6144079000600001d0a040c1f7f000c8804338001ff02012fe00f8000018872e183f1e003869a007f800fcc4e67de1f8f000f7a]] [ pack [0x3b0050003a280003e7113122fe524bc0278bff6ff9efcfff],
pack [0x3f0803801e41c3ffe3210121229e3ffc0fc0887f205fc8be82],
pack [0xfbcc5e7fc1c43fe321312122800007c0277478d020205101],
pack [0x1c3be800000002d2c51f00030f017578903e006001],
pack [0x80008024807c000c6200000011248303e00000000000000]]))); let yx := (inflate 7090 1306 (minus hi lo) (lookup2 1306 15 137 11 [ pack [0xa38],
pack [0x6846],
pack [0x57b9],
pack [0x0],
pack [0x251c],
pack [0x48ee],
pack [0x948],
pack [0x76b2]] [ pack [0x705],
pack [0x3f],
pack [0x2],
pack [0x7f8],
pack [0x1b3],
pack [0x5e4],
pack [0x1e1],
pack [0x61e]] [ pack [0x3ffc2666cb0cdb13cf0a0f59c001e1aef3c020d010f53879e279f0a0f338003c3fe133365b4f877820d010f538f9c7efc507c7ce3f7e283fe0383cc58f3160c0a800f7000006054007b80003e7ff8415a7e678260cf04c00003f831e01fffc0e0e0bff7fefffc0013f0807761fffdfeda1fc27e27fffe7ffee7f40c3f7fe07f4c9ff3800fffb327ffe60ff0703ff87df3ebffe07fcfd8307e0381f381ff089fff0fdc22],
pack [0x3ffc0666cb0cdb03cf0f3f19c19fe7aef2c020d000e43079e079e0f3f33833fcffe033365b4d877820d000e430f8000002d847c0000016c3e0c030000c0000335000f00000019a800780000026180415a06670240ce04804043f0201fe4003f3fff4f49e93a4bffec0f7fa99e004681bdf47d9fff026183e7ffffffc880fffcb7f5cffffe714dfd7859f07ffff807839e7f901fc079f7cf8fffffcc7e01ff7f81f827ff],
pack [0x3fe4a0000000c01000000041c00001a001005314ff13c81802001000003800003f250000034200005314ff13c8f80000000047c000000003e03f3cffcf3ff0c0a863ff0cff0605431ff867fa3f5d2ebffd667f27ccfe4f8383bff3e1fec008028e04448893248000001226080004681b414549b4b1bbefde7e7f41fcf78038f9125c3f3f071a4497840700381c00283846b900a8011d0038f9c01cc4e79ce9f8110573a],
pack [0x81001124000005f02001fe060004005f14ef02c2860000005f04003fc0c0000408001000005f14ef02c107c7efc7ffc83e3f7e3ffe00c0c30030c0003f500400030001fa8020001801febaaebefae670240ce04804043f0201f0c008020e04f49e93a480000000061800044819c14401f271bfe7fe7e7f40c0f78e07f8495c3800e71a1257840007070380003926b90004049d0000f8381cc4e79ce9f8108573a]] [ pack [0xf41efdbdda928000df3c1700b5c2c0001],
pack [0x1ffead59102903f88200010fe083c003f8],
pack [0x19fff52a6e000dc00000002801000000000],
pack [0x6000000000000300000020000100040001]])); Veto.mk 7090 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1ca0,0x1f4c,0x1c0c,0x2353],[0x2003,0x2003,0x230f,0x1c00],[0xf43,0x3fc,0x33b0,0xc0f],[0x33fc,0x3a0,0xc03,0x3050],[0x3f0f,0xb0,0x3c0f,0xf0],[0x3faf,0x3c5f,0x300,0xa0],[0x10,0x3fff,0x40,0x3c03]] [24, 43, 45, 49, 58, 68, 127]) (let caps := (lookup2 2564 3 289 10 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x61],
pack [0xd],
pack [0x58],
pack [0xff],
pack [0x0],
pack [0x278],
pack [0x114],
pack [0x248],
pack [0x3fc],
pack [0x0]] [ pack [0x9000a0bffe400202bffc4490246054ff800000098f4800140d09009000282f850340640a803f02005000400dff88408047fc0080206ffe840a055fff8400060fff84003057fc106099f7ffe1000183ffe1000c15ff0418267c91003fffc0000401a0fffe40001007013f800400007e002000000001fc00200003f0010000000001eaaa90c51d48628e1291129148451fffffffffff7fff800000bf80002bff000b17bd7ffff6afbff8220000003f831000303f0006001bfffff000600760fff8080004005ff8018018fff8080004001ffffc10000000000dafffe00000000035c7fff80000000009ffff020800000001b3fff0000000001d707ffe0000000003,0xe9000281a12012000505f0a0680c81e424024000a0bffe400203ffe2248123105ff0000001350afc0400a000801803ff88408047fc0080206ffe840a054e42400],
pack [0xdc28e0000370a3000843ce966460000073009808086e051c019dc2dc0a380085174064a000010a43d21244a6004c44c240029084a06002d44e250000ff448e0001fe24700001f8fab9c0003fd12380007f891c00007e3eae7000018000fb0cc700060003e9325c0010c01e8720c00052b1149b90e600f4390600029588a4dc871ffef8800030400018000f000f0000bffeaff57ffd3ec00388008000873b80000bf8420ff0c00d40027bcc40cc80131228740100260289f6000d307dd08a0000ef2207992006c1f7400000ef220799000007df4c1a60c00020000004010200000400000100408002000083efb0401b3000000002400122080100000048002441,0xdc0a38033b85b81470010a2e80c9416770b7028e0000370a300421e74b32300000e6013010008041487a424894002004c44c240029084a06002d44e251167702]] [ pack [0x11a001a270080000344e018d000000004600118006c03600000d99200c110a07f6060ffff],
pack [0x60080000000c010000000000000000000001ff0e4c2376d993e005ff8009f0033],
pack [0x1c90ff3cd992e6c000200000600000],
pack [0x10000000000000400000000]]); let marked := pack [0x8400000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eaa800000000000000010001000012000000010000000000000000000000000000000000c00d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000400000000000000000000000000000000000000000000080000000000000001,0x42000000000000000000000008000000000000000000000000000000000000000000000000000]; Trim.mk 2564 [caps.take 5,caps.drop 5] (inflate 2564 1767 (pack [0xefff5f4003bffdfd4003fb6fdb9fab007ffffff670f7ffebf3feffefffd7d07afcbf9bf57fc0fdffafffbff20077bf7fb803ff7fdf90017bf5faa000fbfff9f001fbffcfa803ef9f6608003efffe7c007efff3ea00fbe7d9836effc000fffffbfe5f0003ffffeff8fec07ffbffff81ffdffffffffe03ffdffffc0ffefffffffffe15556f3ae2b79d71ed6eed6eb7bae060aff57e31bec07fffffc07fffd500fff4f8428ff009504007ffffffffc07dffffcfc0fff9ffedf6000ffffff89f0007ffffffffa007ffffe70007ffffffffe00007fffffffffff250001fffffffffca380007fffffffff60000fffffffffffe4c000fffffffffe28f8001fffffffffc,0x1efffd7e7fdffdfffafa0f5f97f37e1ffbffbfff5f4003bffdfc001fdb7edcefa00ffffffecaf503fbff5fff7fe7fc0077bf7fb803ff7fdf90017bf5fab1ffbff]) [ pack [0x7fffffffffffffffdfff6bd7fffffffffffffffffffffe9fffffff96bffffdcabebe8ffffdafffffdfffd96ffffffffffffffffbfffffe77ffffffcbfffffffffffffffefffb5eb7a3ffffb957d5ffffb5fffffbfffb2fffffffffffffffffefffffffffffffffffb939ffffffffeffffffffee7ffffdf9fffffeecf919fffff7e7fffffbb3e43027ffa7ff4fb1f63ffafffffffffffffdfff1afff83fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffeffffffffff],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffd7fffffffffff15ff2affff92bfffd57ffffffffefff7f3ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc723c3ffe01fe0f63fef0380d653c003ff801f76ffd7f803f0001fff00033800ffc001ff8003e003ff0003ffffdffffdd7fdbcfffe65efdbdfffe667e0001fff0003f000ffc0001fc003ff000],
pack [0x7ffffafffffffffffe2bfe57fffffffffbffffffffffffffffffffff7fc95fffeabfffffffffff7ffbf9ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeedffffffffbffffffeffffffffffffbcfff7ef377907fc4ffffffdffffffffde7ffffeffffffff79fffffffffffeffffdfffef3fffddffeef3ffd7dfffffecffff0fffd23fffec3fff48fff],
pack [0x7fb5fa7dff5fdafd012223c3effafed7e9ff5fd3fffffa1fffffffd615f95f4afe1e0fffffeffffffffffdffbfdaff5fa7fd7f4bfffff877ffffffebfdafd3effafed7e809111e0780bf2be95fc3fffffdffffffffffbfff67f1ffcfe3ffffeffd9fc7ff3f8fffffb931fffbfff9efffbfff9e27ffffffffdfd9fecff01fffffffff7f67fb3fc4027fdeffbdef1de3fdafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x4bfbefe62fa5fdf7fee9fe7d317d2fefbf2fbeffbfbfb7efffdff7bdfecf19fde3fffff9f9ffef3f9b38f3a4c5fd2fbefcbefbffbfbfb7bfffeffbd65fdf7f317d2fefbff74ff3ffffd9e33fbc7dff3f3ffde7f3671e755fdfbf57bf7fd7bf757f7efd5efdff5efdc6dfc0fc3e1ebc0fc3e1e7de0f87e1ed6beebf7efff83e1f87b5afbafdfbfffd9927b24fd5fabd9a7feefffffffffbffffffefffffffffffffcfff7ff3f7f47ffcffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffdfffeffbffdfffffffffffffffffffffffffbffefcfff],
pack [0x7fffffffffffffffffffffffffffffffffffff7ef7fdfff1c6ee3b7bfffffffffffff22e8ed7bffbfeffbffffffffffffffffdfef7fdffd8e3771dbffffffffffffffffffffffffffffffffffffe45d1daf7ff7fdff7ffbdfffeeffffeeffbfef7fffbbffffbbfefffff7ffffffff3beffbff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff30d63c0091d1dd49d1a5fff409a80238473ba811c9aeffffffffe38e1dd4c08e238774070eec02388e1ddc0038e1c70ee9224711c3ba3224711c3bbffffffbfffffeffff3fffffe3fffcfffff],
pack [0x8da2dc621a46d16fffffffc310d2368b721a2edbbeffffffffffffffeefbdedb7fffffdfdbfffffffaddb60c46d21a2dc868bbdbbeffffffffffffc46d16e310d2368b7ffffffffffddf7bdb6fdffbfb7fffffff5bb6ef7fffebffffdbfeffbdffffafffff6ffbffffeafbfefff5ffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffffffff7fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fffffbffffffffffffffffffffffffffefffffe55556dfcadb56eefffffffffffe3fffffff95ad577ffffdffffffffffbfffff655556fee56dab77ffffffdfffffffffffffffff8ffffffffffffffffff2b5aaefffff94ad8af50b15f5095552b62bd42c57d42557ffe5556d577f5556d577ffd555ab77ab4f757b77ff5556addead3dd5eddffffeefdddfb3ee7dee7dfb7edfbf7fef7fbfef5bfc7ffffffffffffffffffffffffffffbf55bb77d7fffffffff6ddbbffffffffffd5555baaddbbefffffffffffffffffffffaaaab755bb77dfffffffffffffffffffff],
pack [0x556ed7eb56eab76bffdfddbf5ab755bb5f56edbd2acadffa5b72ddffeb36e6b75dfdf4d73774b5caecd72efd6ab756ed7d5bb6fd2acadffd2db96efeab76bf5ab755bb5ffefeedff7f66dcd6ebbe9ae6ee96b95d9ae5dca5bb5e2b76bfab4ab296ed78addafead2affefcb2dcaeffcb2dcaefffab2b96ef56a2eb170efeacae5bbd5a8bac5c3bffffffffffffffffffffffffff7ffffefffefefffffffffeeedddbddfb76ead7ffefbaf7ecb76effffb7eddbbedbb77ffedfb76efcb2cb765bb77fffdbf6eddffffdbf6eddf96596ecb76effffb7eddbbffffedfb76ef],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2564 29 (marked) [ pack [0x480077f],
pack [0x4fffb50],
pack [0x4f27d50],
pack [0xd80af]]),(inflate 2564 29 (marked) [ pack [0x48db410],
pack [0xfef],
pack [0x1f8d8003],
pack [0x7271f0]])] (inflate 2564 29 (marked) [ pack [0x800],
pack [0xe00],
pack [0x18000000],
pack [0x3000000],
pack [0x600],
pack [0x3f0],
pack [0x90400],
pack [0x1b76f8af],
pack [0x48db17f],
pack [0x1fffc1c0],
pack [0x4f2701f]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 797 57 (pack [0x40000000000800080060000000000100000000002000200000040030000000000080000000000008000000000000900004000100010002016258908724a9252000000202028220000000900000002000000c00000000100000400000000200001]) [pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffff000000],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffff000000],
pack [0x1ffffffffffffff],
pack [0xffffff],
pack [0xffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffff000000],
pack [0x1ffffffff000000],
pack [0xffffff],
pack [0x1ffe00000ff0070],
pack [0x1fffe0ffffef],
pack [0x1f81ffe1ff0800c],
pack [0x7ffe1ff006010],
pack [0xcffff],
pack [0x1ffe00000001f7f],
pack [0x1fff030083],
pack [0x1c1100ffbfef],
pack [0x1e780001c000000],
pack [0x11e538cf3200000],
pack [0xd16b4ecb100600],
pack [0x8200000fb755a],
pack [0x18000094ebb5],
pack [0x1b5c6fba6010000],
pack [0x6aa5f77d6fffff],
pack [0x1ffffffff000000],
pack [0xffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffff000000],
pack [0x1ffffffff000000],
pack [0xffffff],
pack [0xffffff],
pack [0x1ffffffff000000],
pack [0x1ffffffffffff80],
pack [0x7f],
pack [0x1ffffdfffced8ff],
pack [0x312700],
pack [0x1ffffffff000000],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff],
pack [0x1ffffffffffffff]]; compactArchive 11 797 [rows[0]?.getD 0,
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
rows[12]?.getD 0,
rows[13]?.getD 0,
rows[14]?.getD 0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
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
pack [0x1f800003f8000000000000000000000000000fe0000000000001f800000000000000000007fff8000000007fff8000000000fffffffff0000000100390e484183e7ffffc00001fff8781fff00007ffffc001fff0003ffffe0000f80003ffffe0001f0000],
pack [0x1ffffffffffe0000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x7ffffffff7ffc7ff80000000000001ffff00001c00007f0003000fffc0000000800000000000000007fff80000600000000000000000b880f1b022018000003ff8000000040000ff80000000000000000000001000004000000000000000000],
pack [0x7f000007fff80000c0034005fff8000000101fffefffff3ffc0000002ffe0000000000000007fff80000000000000000050000000008000000047c6e034020c000000000000001f8000000000000000000000000000000000000000000000000000000],
pack [0x7ffff3ff8000000000000000000000ffffe3ff8000000000000000000000000000007fffe000000007fffe00000000007f80ff0000000002101c18808000000000000000000000400000001000fff800000000083fffc0000000010fffe],
pack [0x100000000000010000000000007f00fe36411041081c1f607fffffffe1ffe1900000003ffff3ffeffc0003ffff8ffff400003ffff9fffc80000],
pack [0x1ffefffffc000000000007bffe0007fffffffff000000000c007ffefffdfff0003fffffffffffffff7ffffffffffff7ffffbffffbffffffffffffed1e078ffce0000c000007fe0000020000007f800000000000000000000000000000000000000200001],
pack [0x1fffc000007ffffbffa00060007ffc0001000001ffffebff8001fffd0010003ffe0000fffffffeffffffffffffefffffbffffffffeffffffffdb340d000143e67f7ffffffe1f1f9fefffffffbfffefffefffffffffff7ffff7fffffffff7fffefffff],
pack [0x1ffffffffbfff80000c005fffbfff8003fffefeffff000014007ffffffeffffffc001ffff00000001800008000000180000c000040001000000003febfaffffbff99f9ffffffffee7ffffffffffc0001ffff003fffc0000fffffbffffc0000fffff7ffff],
pack [0x108e00038024007020002181006602300e000e008800e020000108e0086080330118070000060080038000006008003800f0003c00070f1e1e200010040000000001c380701dc80567f00e272000003800000e003f0000fc0123f007f0001f8044fc02],
0,
pack [0x240000000000000000400000000000f000007e0981f01e68f9c4fda7c2af897c6c00000000000007e0200007c270000000000000001c1c00001000180200008204408e00402000c0004b8e0000600e0018040800482000208000e001060008300],
pack [0x1e68f9c7a00003f04c1f003f68f855f12f8d88800000000000000000001000000000000007e0200007c270000000000000000000000000e0e00000040000300100180400000000120000020038381c018181002060007008418091060001c088181240c0],
pack [0x39e4ff87870300000000011f2000000000001e1c0c00000000039e4ff847d0000000000001039c0e0000001039c0e0000040f0243c090001000200e9ba600180000000000000000000000000000000000001c0000000000000000000000000000000000],
pack [0x10012130000e00082bc097c85004380bc04bf00038101057c0970012132214021c05e025f80e003818204c80e003818204c800f2003c801800300364150500018100011223449a1140028109024003802060000818380e00206000818380380406002030],
pack [0x10404a8176d9f8f163cfa00b7c7fbcc9c77505db66f1e2cbcf810404a902de3fde64e3baf1d95b656392a71d95b656392a0c88833bb449489291ed0000008400045000817824000008400c4f8060070401c0390074001c0101c08407000044201011008],
pack [0xffe1001fc01f26681124086003309204330e7f007c4cd021242ffe1000180198490219874db4b6d29b497cdb4b6d29b4978aeed2a22025244a49db02008ffe23401a0850aa121b1f01068a09010db6c157adb455ea66da3097a4425ea6db22156a80ab5],
pack [0x8c302590adb455dffebfdc402aa8097caa0242b6d1abbff6bfe8c3025a10155404be55012a1f807e55fff2a1f807e55fff7755fdd57ffefffdffc0bcef3085dfffffe7cff9ff76e0fff5ff3c9cfb6dfcad7b6f2b5d5db7f06d6fc1b595b6fe0adbf056d],
pack [0x17bffffefdb6f8b3ffc537fbff5dfe7ff5dffbf6dbf167ffc5377bfffffeffaeff3ffaeff966fedbfacfff966fedbfacffff1336c4cdb92932527ffffffffffffffffffffdffeeffffefb77f7fff6dbbffaf6dffebcbb6ffffaffffebcb6dffffbffffdf],
rows[33]?.getD 0,
rows[34]?.getD 0,
0,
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
pack [0x1fffffffffffffffffffff7ffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0ffffff7bf27ff3e0000001ffe07f9ffffffffffffffffffffffbfffffffffffffffffffffffffffff],
pack [0x3f000000000d800c1ffffffe001f8000000000000000000000000000000000000000000000000000000],
0,
0,
0,
pack [0x1c61f00387ffc7ff80ffe77e05ff87fc3ff01e1fff1fff01ffe5c61f003f80ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01cfffc7fff17f7efefc3fa8ea33198955cadfff87f1fef47e3ffefc7c6fff9ffffffffffbfffeffffefffffbfffeffffbffffd],
pack [0x39e0ff8780030007f001081f2007803c00fe1e000c000fe001239e0ff807d003c01e007f0003800e003fe0003800e003fe000020000800810103c0411040841200100000780e01000040000383800000000000000400000000000000000000000000000],
0,
0,
0,
pack [0x1ffffffffffffef7ffffff7ffffffffffffffffffffdeffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc9fffffffff207f0fffffffffffe7e5fffffffffffffffffffffffffffefffffbffffffffffffdffffe],
pack [0x39e0ff8780031087f001081f2007803c00fe1e000c210fe001239e0ff807d003c01e007f0003800e003fe0003800e003fe00002000080081010236411040000000000000780e00018180000383800000000000000000001000004000000000000200001],
pack [0x1c61f00787ffcfff80ffeffe0dff87fc3ff01e1fff3fff01ffefc61f007f82ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01ffffdffff7ff7efefdffbeefbfffffffffffff87f1ffffffdffffc7c7ffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1c61f00787ffcef780ffef7e0dff87fc3ff01e1fff3def01ffedc61f007f82ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01ffffdffff7ff7efefc00beefbf7be007e0ffff87f1fffe7e5ffffc7c7fffffffffffffffffffefffffbffffffffffffdffffe],
pack [0x1c61f00787ffcfff80ffeffe0dff87fc3ff01e1fff3fff01ffefc61f007f82ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01ffffdffff7ff7efefdffbeefbfffffffffffff87f1fffffffffffc7c7ffffffffffffffffffffffffffffffffffffffffffff],
pack [0xdf80f0000000000000000000000000000000000000000000000000000000000000000000],
pack [0x1c61f00787ffcfff80ffeffe0dff87fc3ff01e1fff3fff01ffefc61f007f82ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01ffffdffff7ff7efefdffbeefbffff207f0ffff87f1fffffffffffc7c7ffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1c61f00787ffcfff80ffeffe0dff87fc3ff01e1fff3fff01ffefc61f007f82ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01ffffdffff7ff7efefdffbeefbfffffffffffff87f1fffffffffffc7c7ffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1c61f00787ffcef780ffef7e0dff87fc3ff01e1fff3def01ffedc61f007f82ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01ffffdffff7ff7efefc00beefbf7be007e0ffff87f1fffe7e5ffffc7c7fffffffffffffffffffefffffbffffffffffffdffffe],
pack [0x1ffefffffbffffffff3ff83ff9ffffffffffefefffeffffe3ff9ffefffcffefffffffffff7ffffffe7fffe7ffffffe7fffe0ffffbfffe7ffffffe00000000000000001ffffffe0000000fffffff8fffe3ffeffcfffbffff0ffff03ffffffff1fffc0fffe],
pack [0x20000000000000000000000000000000000000000000000000000],
0,
0,
pack [0x1c61f00387ffc7ff80ffe7fe05ff87fc3ff01e1fff1fff01ffe7c61f003f80ffc3fe1ff80fffc7ff1ffc01fffc7ff1ffc01cfffc7fff17f7efefdffa8ea339d9b523a3fff87f1ff147e5ffefc7c1fff9ffffffffffffffeffffefffffbfffeffffbffffd],
pack [0x1ffffffbfffff7fffffff7fff7ffffffffffffffffdffffffff7ffffffbffdfffffffffffffffffffffffffffffffffffffcfffe7fff97fffffffffe9fa739d9b501a1fffffffff147e5ffeffff8fff9ffffffffffffffeffffefffffbfffeffffbffffd],
pack [0x1ffffffbfffff7fffffff7fff7ffffffffffffffffdffffffff7ffffffbffdfffffffffffffffffffffffffffffffffffffcfffe7fff97fffffffffe9fa739d9b501a1fffffffff147e5ffeffff8fff9ffffffffffffffeffffefffffbfffeffffbffffd],
pack [0x1ffffffbfffff7fffffff7fff7ffffffffffffffffdffffffff7ffffffbffdfffffffffffffffffffffffffffffffffffffcfffe7fff97fffffffffe9fa739d9b501a1fffffffff147e5ffeffff8fff9ffffffffffffffeffffefffffbfffeffffbffffd],
pack [0x1ffffffbfffff7fffffff7fff7ffffffffffffffffdffffffff7ffffffbffdfffffffffffffffffffffffffffffffffffffcfffe7fff97fffffffffe9fa739d9b501a1fffffffff147e5ffeffff8fff9ffffffffffffffeffffefffffbfffeffffbffffd],
pack [0x400000800000008000800000000000000002000000008000000400200000000000000000000000000000000000003000180006800000000016058c6264afe5e000000000eb81a0010000700060000000000000010000100000400010000400002],
rows[45]?.getD 0,
rows[46]?.getD 0,
rows[47]?.getD 0,
0,
0,
0,
rows[48]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 70 72) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xedf2f43cf86eb59098e771b6d71e70dec5b4bb4bb4b697de7a1d761af3126624cf73746cdc73ac2d85b654261ad048ac2ad8a1306dbd709e3ad9098ddc6db5c79c37b654261adeb84f1d6b2131c8eaf34dd39b79cb739739eb33508c1ad8a1306deaf5c65b9e79ed6921491a88a75734bd23676b27c4cf1bb33b22966e7b9ba366e39d64111b654261ad41232d048adeb84f1d6b2131cef0d4d570f3b06bb41236ca84c35a88090e4b53891545cb6451044196a4e0ca293dcdd1b371ceb654261ad8a1306dbd709e3ad9098d4453ab9a5e91b3b593e2678dd99dc8d2e5bcf73746cdc73ae82a5b654261ac2ad41232deb84f1d6b2131cee36dae3ce1bda08486,0x41236ca84c35855a82464b495b64263dbe5e879f0dd6b2131c8d252358b697697696d2fbcf43aec35ef9d1b8eb0b616d950986b4122b0ab6284c1bb936624edf2f43cf86ebb22acdbb8db6b8f386f6ca84c35f3a371d6b2131cbd1677e69d37cb9cf599a8460d6c5098373d5cd2f46cedc9f19e37bd9a438d0ebb57aab18cea41ea558c661ae5be746e3ac82236ca84c35a82465a0916e4d9d914b37b7cbd0f3e1bad642639de1a9aae1e760d76ca84c35a88090e4b53891545cb6451044191092285a26910912e986a55f3a371d6ca84c35b14260ddbe5e879f0dd764559b5114eae697a46ced64f899e3766f9d1b8eb41236ca84c35855a82464c49db90ce3,0x33c6f5ac84c73ad8db8e9b0f3b10a58634f73746cdc73ec67556e6e972d6f9b5bcad5cb97a76214b0c69d914b373dcdd1b371cf64c63a466c669ee6e8d9b8e7db88670b7957ab9a5e8d9dac9f133c6f4f73746cdc73edc43385b95a549d2336336deb9b44f1f6a4e246328acd235154e8a2217696d2cf74b7de5cbd8b62dd458ec5362da2c3da5b4bbbd1df1bda8b3d95bdb6b9dc6f75163ba8b1cee4da2c3da8b3dde8ef8dfecd21c6879ee6e8d9b8e7590446d950986b5048cb4122b25d6921491edf2f43cf86eb59098e5d458ed2da59ca046983055a29b45368b0f696d2ecb03342ab51472692534d2568b0f6a2cf77a3be37dd91566e7bcdd16e6f172eb,0x422508606cea38d4a52c4e9545452eda024032d90289329490a4455aa34650a570c4a2862285393d9a8a6c67602053d9a8a6c676824570140ae82a55caada9a328b154d11a72f16c2a7b1369560c515a04856824572ab5468ca18946888b93d89b0abd2da54562b443621ba8b1d80815a29b14dd458ed048ac56db5b9b1ee7b9bae6dae6cdc73b6ca95130d62b6248d842d8923b12058e1208228084b6451dbd322b44d6c8a3b6ca84c36ad34650a4d0d6ad34650a4d0d6c48175a011a5028d209134a503b45c5ed161ed459da2cf77a3be37e3b22966f633aab7374b96b7cdade56ae5cbd8f4d2a24c98c76aea6890a4d0dcb8d48451f957ab9a5e8d9dac9f1,0x894515132c2d859a64a144c31aa44646224571147601037114771147711476010360103601037951b1eb7951b1ece2b131d4a888b1de546c7b30c551410c79862a8a0863a35711468628485691090cb691090ccc0313154280831da44243330c551410c79862a8a0863a357114686284859c53118d52a22263cc315450431db289869a64a144c31bbcc7730062312a14040c79862a8a0863b65130d34c942898636710ce618aa28218ef32d7951b1ecc315450431e618aa28218ed0b2d0b98ab6c596c5ec556d8bd8aada173157bbd6d73be37ef5b5cee37dd54b1eeaa58fb5be53565d1a761addb2e3565d1a686bb52cb52e631ada97318d77ceb7371f63199,0x4c1439306cd63a8eb0b616f28b1da5b88a3b4b71147616ded4ead994261ad22121b3a351a1b1d1c8502c950cb05582ae228d9c56263a9511163cc0313154280831d8bb176456e29549b62d92ae4abca2c75859824bde53a9a64a144c31ac2ee5569d8a3445218a28d1116e5986e61504e618aa28218ee228d62ac8ad8ab8a5526d8b64ab92ae228d6166092d694ad34c942898635855caad3b14688a431451a222dcb30dcc2a09cc315450431dc451b30c551410c769769776e54b7accf5c53714db28986b17aab2cbad1768b8697138ac4b2d52aa6a67585b0b34c942898637599eb0ab0aba7220952232e29b8a6d944c358b951861960ab05434a89c522092,0x52049090adc4b5265c451ac958d050a28402872c95ad3468a149a1ad22121ac0206c956b3284c3989125628d2345944a451244892921442815a2f9dc49d2d4adad52bada9d7bd4eeb89549af2ee2ee1770bb7d576d61a2956193b5868a55864ecdcf73dad52bbdea77574e53ae553ae53975b11523b4b696c2d85b0b6f29d4b4e450a4e175b4c1439306cd63a8eb0b616f28b1da5b88a3b4b71147696def4eef9b46e3ef2a363f3e7f3e1b1d1d8f47cb51db45da2f9dc49d2d4adad52bada9d7bd4eeb89549ad2ac2ac1560ab79474d618281418335860a05060ccd46519ad52bbdea77574e53ae553ae53975b11523b4b696c2d85b0b6f29d4b4e450a4e175b,0xb25b7a9db4b711476175a54aac956cca130d691090d9e244958a348d164358a348d1748a24891240ac2da2ee08342ed2acb6f53b64b65b65b0b6156cca130d490b690a898760ad75451ad80296f28e9ed3050393065194a8c2de53af698287260d464c348900a182c00100ae27220954a52a4c2d53239429530c658002017bc9898280ec9819a930a54612042448050c10a04244ec011286881d800201582ad4882944cb31942306b21102202b7b28e9ef26260a03b2606519490248a13300c4c550a020c76dc451ac96e228ecb696d2d8040d92b5a68d14293435a442436345e2449891310ae4a5a559564aef9bae394b972c2b5a68d1429343585b66509868,0xf4d1f795b9b8f68bb055800201638a48c6e08342ed5896d4cebb1b46b17ba1306a13b7baaedefa6268a4bba62773ddb4759e9738ac4c752a222c768bb6ea79f64b7114765b4b696e228ed97adb46aa34da3ef2a363f1a2f1a2dc489a8f7656f2ecbb65f7cdd71da5cbb697adb46aa34da3ed2df368dc7e7986d8da76ea7b976ea79f6cbc692855460947b6cbd6da3551a6d1f7951b1f711476cbb79b46e3dc68b6b1c691aade6d628d2345b4d1ea3d1ed9764ab7d576b5625b533b9eac51a468b059b638961715449964ab25596c96c96cb60b60bad2953da60a1c9837b4c1439306cd58a348d16661504dc10685d74e53ae553ae5397505ca569c72c6b4b4a5,0xb0856df55dbda68a57a64ee7bbf3a5bca75ed3050e4c1b9e986b36094725c10685dc4ec453a96a55995ab6476872b61adb820d0bf7d3134525dd313b72e5df9d261959b04a3929d1a59bdc52352d913b255bca3a5a9105289958e348d564a32cdb1c4b0b8aa24cb25592acb64b64b65b05b05d694a9ed3050e4c1bda60a1c98366ac51a468b330a826ba769d72a9d72dcba92ed2f6e3b675a5a52d92dbd4eda5b88a3b4bad3a576cbbe6d1b8fbca8d8fcf1a2dac71a46ab61ac51a468bac51a468b68f6000805616f2ecb6f53b64b65b65b4b6977cda371],
pack [0xfad9ba5d6ebae339b5c7c6e3bb2ead77b7eefeefeefdde755d6f3df77ebbfd77f9daba5e775eb9bf37eb3a6babb65db9bbbde37def58d9ad5bb39b5df1b8eecbab5deb3a6babac6cd6adc6736b8da3766aeaf2eb59debdaf6eeae9bb6bbde37def38e36aeaadb2eada739abaada1c7666ea5cbad6b7f5daea3e673cd5fced5d2f3baf5d996beb3a6bab8d9763b65dbac6cd6adc6736b8fa7b9bbb376eddded977d674d75719c1b5c0e0955373c83d22a95349d8249d969e76ae979dd7aeb3a6babbde37def58d9ad5bb39b5d56d0e3b33752e5d6b5bfaed751f29c79535f9daba5e775eb93253eb3a6bab9bb8d9763ac6cd6adc6736b8f8dc7765d5aef62cdae,0x9957d674d7573771b2ec569dbece6d7f5b374badd75c6736b8dad2b676fddfddfddfbbceabade7beeface9aeae6fcdface9aeaed976e6eef78df7bebbfd77fad9ba5d6ebae6739abbe371dd9756bbd674d75759d35d5c6736b8e9957ceccea75af6b77574ddb5def1bef7671d99bab9755adebb5da74ce6a6b6822306354aad46c831ab235741eb3a6babb32d7d674d7571b2ec76cbb7aeff339e6afeb66e975baeb8ce6d71f4f737766eddbbbd674d75719c1b5c0e0955373c83d22a9534956d00c1912556d13a12695759d35d5d674d7577bc6fbdf5b374badd75cce735755b438eccdd4b975ad6febb5d47ace9aeae9957d674d7573771b2ec7aeff539d55,0xd76bb719cdae3393959cb2dbefb9f7eff79daba5e775ed5b51c7b5b4ed8d6aacdb6bba76dbdf73efdfef339e6afe76ae979dd7bad7b5aaf373af3b574bceebdf7dcefdf55b4e3b337572eb5adfd76bb79daba5e775efbee77efaacdba6d579b9d7ac6e9cd6afd824e56765afb2b071249b75b3ddfbbfada6b6dbb6f6fdbf3aef7b7fdbf77fff77eefe6eaedeef1deff777f5ddaebbbcebbde75def957f77fff1deff37576f773a673535bf3b574bceebd7665aface9aeae365d8ed976e77ada739abfad9ba5d6ebae339b5c73aef7bbf77f5b4d6db76d71bfe37fddfffddfbbf9babb7bae3bde3c4bde24bdddfffc77bfcdd5dbddf339cd5fcdab68d736cedae,0xb4592adaafa612c19c1aa4936334e78f6bdf63866b56624826491c08ea656938d65434f2b4c9d1e6d747373bdb2ede6d747373bd32addd97bb93253493388d32b475469d93a39dfbbbcddfd5dffdd77765edd32ad24ce1d4cad3a9d4eced1e6efeeee6bf575deee37fdbfe75def6cbb71b7edbf3aef7a655b97785b5bef4fced5dbc7d65e775ebd676335d5cbbda55f55af6957ed2adda5f1a7baed4e1aee9e6ad19b35c35dd3d674d754e9a6569a69d54e9a6569a69d57b4ab672633296ad8925b26296beeffffbbfff8ef7f77bfcdd5dbddce673cd5eada8e3dada76c6b5566db5dd3b6d59d99d4f5af6b4e436dd1a6ddc833b9ceebd5b4e3b337572eb5adf,0xb8dceca9f8bf17b6d6d24db6af6babcca74fd1957d1957d1957d1957d1957d1957d1957d1957d4e9ad7fd4e9ad7db7ea6ae4c8d6eaf53a6b5f6ba9924adabb5d4c9256d5fffca9338ca528fd4e9ad7fd4e9ad7db7ea6ae4c8d6eaf53a6b5f6ba9924adabb5d4c9256d5fffca9338ca528fb6faa55593235b55daea6492b6af6b4b6bb6d6d24db6aee455f6df54aab2646b6abb5d4c9256d5ed696d76dada49b6d5dc8abed7532495b5788bbc4a88c5daea6492b6aed7532495b5786e386ff26fc571c57f975f8aff2ebf0dfe4dfe6ebbb5dbddf9eeed75ddf3addef9d6ef7e2ab69cb694b33ce5f14c9cb694b2739e3b8e3bfcb5bf1dfe5adfd676335d7d6975,0x6a9a31acbb739e67e2fc5f9b49cf17e5499e2fca933cdeb4badfacfa6bafa9d35aedddeeed9cccdef77ef9d7e57f2bf95267b6fd4d5c991add5db7ea6ae4c8d6eaf2fe5fd37fb5c734fcbf2bf92fe6d273f17b155eb46b7b6d6d24db6af8be499e48aaa666b1aaaa9d99a49b6beca52bed7532495b5795267cbfa6ff2fed71cd3f2fcafe4bf95267c5ec557ad1adf6dada49b6d5f17c933c91554ccd6355553b334936d7d94a57daea6492b6af2a4cf6ba9924adabcdfcdfcfb3ba76babf14bc52f6b4b6be5ee6efadf95fcaf8d8f56d9eba8971b9d953f17e2f6dada49b6d5ed757e6fe6fe7d9dd3b5d5f8a5e297b5a5b5f2f7377d6fcafe57c6c7ab6cf5d44,0xf7dfbdf6fb7a6edbf3aeef95f3a6993b4d34eaf95f39a64ed34d3afa9d35afb72ef95fd59f4d757addff2ba9ea76fffed55bd6cfe9bbd77bbf1bafaaaf759adf5a6b6eb35bd69adbed4734fabfabfb5fdafad5b6f8c573752575e315cdd495d7b7bbeef5a6b6eb4d6df12449049c90491247caa4d5e2fc5f8bf17e2f5a35bd65b668c5b9bd66a9a31acbb739e67e2fc5f9b49cf17e5499e2fca933cdeb4badfacfa6bafa9d35aedddeeed9cccdef77ef9d7e57f2befaaaf759adf5a6b6eb35bd69adbed4734fabfabfb5fdafad5b6f8c573752575e315cdd495d7b7bbeef5a6b6eb4d6df12449049c90491247caa4d5e2fc5f8bf17e2f5a35bd65b668c5b9bd6,0xe57ad35be2fca933cdfb4badf95fd67d35d7d4e9ad76eb77fcaea7a9dbdbcaaa7a99bdaab7ad9fddf8bf2bfa9d35afabfaf5a6b7cafd7e57e6fcdfd67d35d74ddfddf19aebcaffdde75ff4ebf5ab6df59ae6eb5aebeefbf756b46b7acd53463597bbdb5d5b4d3ad7a9d35afaadf5649c7cd9a6fb3eaafa5b3edbbf53a6b5d6ad4d7372cad6af76dbdfbab7deeada69d6b6eed6addb7a2c9456af53a6b5f2bfb3d74f3a7eeb7a6edbeeb7a6edbad2b6df5ab535cdcb2b5abeefbb77d5ed76dfa9ab93235bab5f3aeef95f95267afc5f8bf6e5df2be734c9da69a75f53a6b5ea76eb77fa9db5df9aff57f5fcafd4ed5b6faefaf9be734c9da69a75f37eb3e9aebf,0x74ddfddf19aebcafe57f53a6b5feee7affa9d35afb3d74f3a7eeb7a6edbeeb7a6edbad2b6df5ab535cdcb2b5abeefbb77d5ed76dfa9ab93235babcafaf9d777cafca933d7e2fc5fb72ef95f39a64ed34d3afa9d35af53b75bbfd4edaefcd7fabfafe57ea76adb7d77d7cdf39a64ed34d3af9bf59f4d75ffbefdefb7dbd376df9d777caf9d34c9da69a757caf9cd32769a69d7d4e9ad7db977cafeacfa6babd6eff95d4f53b7fff6aadeb67f4ddebbddf8ddd2fad5b6fecf5d3ce9f77e5753d4edaf7fdeabc5e722af3d2fe97f5f95f95fafcafcafda35b6b354d18d65d66a9a31acbb7caaa7a99aeca52bf53a6b5f124c9049c90499247ab7d6df7df5f6afd17,0xe9d7eb56dbeb35cdd6b5d7ddf7eead68d6f59aa68c6b2f77b6bab69a75af53a6b5f55beac938f9b34df67d55f4b67db77ea74d6bad5a9ae6e595ad5eedb7bf756fbdd5b4d3ad6dddad5bb6f45928ad5e97d6adb7f67ae9e74fcaea7a9db5ddfbfef55e2f391579e97f4bfafcafcafd7e57e57ed1adb59aa68c6b2eb354d18d65dbe5553d4cd765295f89264824e4824c923d5beb6fbefafb57e8bf2bd69adf17e5499e6fda5d6fcafeb3e9aebea74d6bb75bbfe5753d4edede5553d4cded55bd6cfeefd4e9ad7c5fabfaf5a6b7cafd7e57e6fcdfd67d35d],
pack [0x624520d721899b7373bd0a28a26ba312208c08c08c118341904a904218f131e260c4a0db30c663046088a0d8663cbb63062b96d3544a9364d637373b428a289ae8c488a0d8662549b26b36e6e77e1528928236c724c24c6318848360c62b96d354154a4ba664969c1ce63c77dad8aa8948545a98990624625d86e76cdb062506d98633132c688a0d8666f2ede3cbb62549b26b36e6e77a0a1212265c83088f2ed1141b0ccdbab73be98902330c6d1120330c519243b8e58312836cc31988a0d8662b96d3544a9364d637373bed6c5544a42a2d4c4c8312312ec2b96d49560c4a0db30c661654a88a0d8663066f2ede2549b26b36e6e77a145144d746246a9b9d,0xb2cd1141b0cc60cde5dbe03808dcdcec48a41ae431336e6e77a18e09c411811811823068320952084222836198c118222836198f2ed8c18ae5b4d58f131e2624520d7218986e759b685145135d1891141b0cc4506c3336e6e778b2cd051282d26118c4241b06315cb69ab82aa25208b53264248c47469ccf465ef9ad55a3330ac9daad0bba23e88a0d8662658d1141b0ccde5dbc7976e3c4c373b66d8914835c86266dcdcef41424244cb906111141b0ccdbab73be98902330c6d1120330c5fded56a8920fdeaa250d8cc4506c331141b0cc572da6ac48a41ae43130dceb36fb5b1551290a8b531320c48c4ba22836198b2cd1141b0cc60cde5dbe3c4c57374d,0x89188cdb9b9dec25b53b7c398572da92ae0c4a0db30c67f78aaa092024a5466248188912470ae5b5255c373b66d8312836cc3199308c79b9089c18941b6618cc539ba32fb585544a4116a6264189188e0c4a0db30c6629cdd1966240923cdc844c254ad9b26a19246d4ee39836a2332438e0711823060902a2409244110420a12235104654a4608c18482a4224d966823140512a889082848414261424654a4d966c24152111a34e67a32c18941b6618cc4cb1a22836199bcbb78f2ed8e0c1ce63c7624520d721899b7373bc20a1230460c12054481244d1a9a3519529182306120a90889b2cdb041182411195293659b090548444373acdb049242559222498,0x111066061a2692888c882433330c6264cd32de64cd32dff7f9beebe55499824a8d2b590959324f82241590891659b82241590891659b0b2a561654af7cd6564cc14eab22e49e002207040910331638c4cb1b1659bdb31aa9330656a91330f8204881820440e3319a251128414245966cd12889420a122cb3620c651536335062508d114db30c661142a6c331060cb34635832cd0659b208452d06231990a2682485489332144d1141b0cf12c99835b232f12c99835b232c1966d84aa6de19e08a0c78de198ca89232a526cb34659b09054844786e76cdbfbc55504901252a331240c448923a0a2505a26118f1b5b3ab5b63b7dc3399c77b585544a4116a62641,0x24302060a20440800804100803189950ae13152cd152cd152cd152cd152cd152cd152cd152cd12436329124363282a8080818281804490d8ca0402041020102010208100e6d04288d14205112436329124363282a8080818281804490d8ca0402041020102010208100e6d04288d14205105540a06060a0680810081040804041410800804100802864120aa8140c0c140d010201020810080828210010082010050c8240804082040226051243632810081040804080408204026c1e6c14541340d340a010268140204d828a828480a254844a1828954448209424104a12820800480849104214148048084921089b069b0501504d8280a821142a6c3210440,0x11208442081843108811020414244082144881042891830120062220d8662486c660c4e272c26271bcd922318c0c6060851105501010305030082a808081828180400801000200000011044020808105084408200301000800804100802203b661b651498844554522621b6c104140404080408204020851100200040080000004411008202085111020800c040010010082010044076cc36ca2931088aa8a44c436d82082808081008104080410a220402041020118318302090ad189942250894041410882918218a303181d042a02080a18486040c144088100100820100631328c18c181048568c4ca112844a020a0844148c10c51818c0e82150104050c,0xb929e33d60104208c10a26303c4b264c1ad9196303c2c99306b64662486c662a59a30324441b0cb5624c955214983899aaac2b3276c6f8de6c7070500098000184001300006100048000002206206203101c04102e0a2414aa10b8289052a8428189625840013080024cdbb6db636db6ed98040a0888110220440881808006020882120406011208442081843108811020414244082144881042891830120062220d8662486c660c4e272c26271bcd922318c0c6070500098000184001300006100048000002206206203101c04102e0a2414aa10b8289052a8428189625840013080024cdbb6db636db6ed98040a08881102204408818080060208821204060,0x880c04008810428918201200630311106c331243633055893255485260e5255485261355585664f362046062486c662060180801101008808c118311106c33b63612553619181906690242403808205804482844216259713b01000c022410884189608737b6463a2486c6614040a082100081a08854209488210c490d8ce0222224161221851046cb89d929b9bdb231dd79bb9b82a888314184490d8cc60601014408288420d83188420d831c04820580888890584886162597cd737ae0aa0202060a06018410a26202085120110220454b346078593260d6c8cc490d8cd488558935625e36080c40c03181a9108082000163078593260d6c8cc6088883619c,0x3b636125536191818c0c490d8cc83298122486c6601014408288420d83188420d831c04820580888890584886162597cd737ae0aa0202060a0601181c20851310104289008811022a59a303c2c99306b64662486c66a442ac49ab12f1b0406206018c0d48840410000b183c2c99306b64663044441b0ce5c94f19eb0082104608513181e2593260d6c8cb181e164c9835b2331243633152cd18192220d865ab1264aa90a4c1c4cd55615993b637c6f36383000c04102804051020b1292aa429307737c67d1038d800d0008004022022020110110100800b008904221060112084420812554852614140404490d8cccdbb6db636db6ed9870100840042c001240,0x8480701040b00890508842c4b2e276020018044821108312c10e6f6c8c74490d8cc2808141042001034110a84129104218921b19c04444482c24430a208d9713b253737b6463baf37737055110628308006020814020288105255485260ec4b9be33e881c6c006800400201101101008808808040058044821108300890422104092aa42930a0a020266ddb6db1b6db76cc38080420021600092044060200440821448c1009003181888836198921b1982ac4992aa429307292aa429309aaac2b3279b12436331022060180801101008808c118311106c3],
pack [0x41badc20dc749880083411d75c1058ea0080180180100386ee31ef3db0002000433b5c20ce39200400875c0712000020021420288c35601a220800810475d704163a875c07121ab00d11310010683edfed71c91cfb39f39ca87b701e321420288c6fb5841d9a692f0700c70363137dfeb763a477e6e9fb9d7b0900122219dae10671c90c030875c071260001a000021ab00d113100106831ededc18378f6800010eb80e24c43008379b6fb88e37f0edf08e3306db006130ced708338e4875c07121420288c35601a22080081b189beff5bb1d23bf374fdcebd854082a6a433b5c20ce392280a4875c071200260001a1ab00d113100106823aeb820b1d4150040,0x40210eb80e24004c000378c0c8200208375b841b8e93100106c271104010030030020070ddc63de7b61d701c48010021d701c48000080085080a23000200041badc20dc748900244208ebae082c750eb80e243ae03893100106840211bfd710f9ce543db80f190a1014460df7fadc748ef9b9f73ab836011b18fddcdbefdddec336df7eccfdb7875c0712180610eb80e24c00034000040008480091106eb708371d2620020d063dbdb8306f1ed0eb80e24c43008379b6fb88e37f0edf08e33a109fbf76d8a10f61ac06243ae03890eb80e2428405118375b841b8e912004886c626fbfd6ec748efcdd3f73af61d701c4840210eb80e24004c0003400082800a2,0x7ee754c40041ae384a038f850a81054d4433b5c20ce396841f7df6d9db5a9dddb6f776edaa15020a9a8848009110ced708338e57ce72a426e748676b8419c7282c0058c6c61beff5b8e91df9ba7ee75433b5c20ce39416002c63ddb76d521373a41ab1200d1206db1280184a094d8cdb051f0d00200436cd4db76d4010045c1ca00100400a4c008010b711b9d4c010800903ae11675170728b83942a0400a4cc01085b88dcebc1b008d8c8676b8419c724300c21d701c498000680000800f0700c7041badc20dc74988008345c1ca0040086d9a9b6edacc009801002930020042dc46e7598021e1b030db03002933004216e2373ac48012221b6db1a86d9db48,0xceee11f1c8196d367377db0c8ce39a4b00c91a4b00c91bbeddf7736fbfeef3f53bfdefdfefdfad0ddb886e75080410ddb886e7508041140522280a47eee6fbf7789b7dfb3f5a3821021b810812a73cc300c108041ffbdb7fdde0fb7fddded0dc08408d0420733998110088b839420104c0880445c1ca100820046aca018bc19dae72ee820ce3920eb940389002000840008002100041433ba10f99ca9ac1978db62366935832f0eb80e279b7eef06df8b79b7eef06df8b400105c7140e7c4837580bce7c50016660052660084004216e2373af09001223420fbefb6cedad4eeedb7bbb76d5c37fae21f9ce579f6dc306db83efe0c02306c61beff5b8e91df9ba,0x5fcf9f9e610420c7f7e3afe7f6e664e150210a0210a0210a0210a0210a0210a0210a0210a0210db018990db0189a147f7f78757c7f436c062689fde3af9fd44fef1d7cfe9031b065e1fdc630db018990db0189a147f7f78757c7f436c062689fde3af9fd44fef1d7cfe9031b065e1fdc63428ff7fbe1d5f1fea27f78ebe7f47b83cdc7f7e3afe7f709a22851feff7c3abe3fd44fef1d7cfe8f7079b8fefc75fcfee1344513fbc75f3fa19030db0189a27f78ebe7f513fbc75f3fa601a6010081320f32082e8264105d04c0201020b775c2373a821d708b3a85d03942e81ca0df7f7b7f634ef3db06b37b7f634dcf69807980416a04c020b5020eb94038a0fbbf,0xfefc5bf9deb72ecb8410823b8394208d8328411b065003c6dc621ddc07121b60313ab25928b9594c120edf8a8204102360cb428fefef0eaf8fea147f7f78757c7f4418831d0e3edbef70043063418ee0e5c20c5e27c6f19c7f7e3afe7f6107ff7bfefffeff72fbfffbbfdffbcdd038be513fbc75f3fa360cb1063a1c418fb6fbdc010c18d06360cb0831789f1bc678fefc75fcfec20ffef7fdfffdfee5f7fff77fbff79ba0717ca27f78ebe7f46c19689fde3af9fd0010011df6d10e664c41110447b83cd8037e79e66081040e1fdffdf7d1e6bf9f3f3cc208418fefc75fcfedccc98008008efb6887332620888223dc1e6c01bf3cf3304082070feffefbe8f3,0x1692985023ec9db546c192081e6dfbf7836fc5a081e37efde0dbf121b603121404208133bb80e2dfbb97feffbfef562f7df77ddcbb704e0904003cfbc4fe3c67e6f19fc78cf9bc678f9bef61021021810c0f1bc31f1fdfa2dfce7c7f7e8b7f39eb64d93e6f19fcde33ffff7ffff7ffff7ffedb31b684108210420841e378cf8ff7f16ff3df8fefc5bf9deb72ecb8410823b8394208d8328411b065003c6dc621ddc07121b60313ab25928b9594c120edf8a8204103cfbc4fe3c67e6f19fc78cf9bc678f9bef61021021810c0f1bc31f1fdfa2dfce7c7f7e8b7f39eb64d93e6f19fcde33ffff7ffff7ffff7ffedb31b684108210420841e378cf8ff7f16ff3df8,0x860f1b8c8411b065003c6dc620810eee03890db0189d7eee5ffbfeffbd51ffbfeffbdefbeefbb94821041021b6031210201e37190c1008608010010eee0389db820d8a01c5040e199e8c47b05e37863e3fbf45bf9cd9342cafc6f19f1fdf8b7f3b64de6c85dbf16e1b603123ffbecf6fefbf7b63f7bfdc63f79ed436c06278dfdfdfa16dfc73edada1657693642edf8b70242e42a147770abc7436c06241023efa33e7987bdc078c87bdc078cf1b7863e37f7f7e85b7f1cd934520c820a851fdfde1d5f1fde46c192182360ca0108210428084103c6fdfbc1b7e2436c0627fef7eee5fbb9382341420401040ffdedf7dc7dda003c6fdfbc1b7e2400877701c4a,0x9db820d8a01c5040820436c06270cde4621b603123efa33e7987bdc078c87bdc078cf1b7863e37f7f7e85b7f1cd934520c820a851fdfde1d5f1fd040f2360c90c11b0650084108214042081e37efde0dbf121b60313ff7bf772fddc9c11a0a102008207fef6fbee3eed001e37efde0dbf120043bb80e250b494c2811f64edaa360c9040f36fdfbc1b7e2d040f1bf7ef06df890db01890a02104099ddc0716fddcbff7fdff7ab17befbbeee5db82704820011c1f1bc318fbe8cf9e6c9ffdff7fdedc813157083cfbc4f1c18e0c02182182010c10c1e378cfc7f7e2dfcef8fefc5bf9debffbfeffbdd038be436c0627fff7ffff7ffff7ffedbee73befbb78c1320,0x8f60bc6f0c7c7f7e8b7f39b268595f8de33e3fbf16fe76c9bcd90bb7e2dc36c06247ff7d9edfdf7ef6c7ef7fb8c7ef3da86d80c4f1bfbfbf42dbf8e7db5b42caed26c85dbf16e0485c85428eee1578e8e0f8de18c7df467cf3ffbfeffbdbb264098ab841e7de278e0c706010c10c100860860f1bc67e3fbf16fe77c7f7e2dfcef5ffdff7fdee81c5f3fffbffffbffffbfff6df739df7ddbc6099043078dc64208d832801e36e31040877701c486d80c4ebf772ffdff7fdea8ffdff7fdef7df77ddca410db018908210201e37190c1008608010010eee038]]; let ends := pivots (width 20156) 15 baseCode; let startsPilot := (width 20156) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 20156 startsPilot (fun x => ([ pack [0x186f71fd067fcbff89dfffdefeff89fdcff2f419ff37ff13dfff86f71ff7bf7fc4fee7f97fc906ff7ffc7ffc906ff7ffc7ff4dffcb7ffef6ededcfffebfaffefc1980e3ffdffeab7f2fa09bddedf83c5a7ffffc9ffbcffff6fffd7efffcfffed7ffbfbff],
pack [0x1fffffffbfffebffc9bffebfffff8fff7fe0ff7fffb7ff92bfffffffffdfffffc7ffbff07ffffeffffffffffffeffffffffffffffffffffffffffffffffffff9fffff9fffdfffddffffffffffffcffffffffffffffffffffffffffffffffffffffffffff],
pack [0x17bfcffbbf6c2bfac9ff134091ff065bf772b867ffb45f03f2fefd736fffff97c5ff6ff97ff6fed8ffe3fe29fd8ff9abd8fdfffffffff8f8ee3fb47efee67c3f8b7fa59429f5bffbfdfbf3f033571fffbdffdfce7ff97f5a7df7f1d7bff0ffef9fff7c7f],
pack [0xfd736fc18dbe02f81e0ffffff278bfedff2f7792093f593ed117bfcffa024fb832dfbb9581fd827983d8fd76fe00fd63fe682006080171f11f05b8b93bd83ce7481aa68d59ae00ca00069b4c483c16c127a1b651e8684a7826a6629c866123166ad8935],
pack [0xc6130050609c34c01dad7c61200096ac002f41827169803dad6c6130061850004b560017fc9c63f181001fc9c63f181001840ac082b0606cc0d8ff4010008403e67f7d7a9f5b7795d7ffffbbb7b7f3a5d6afbf61ce32c829d6a7c11ca34b033d68f0435],
pack [0x3968ecabbc02133c0202821a57b86943fb00b6f0082678020283968ec9868bdc34a1fd8043038c0e7cfb243038c0e7cfb24bb0476c111d113a23c9a8ea300187efffaeddcbb65eeafe57ef6fdbffc7fda970037e3c6d1ff929ebf7e7c6f47f2e9b7dfcf],
pack [0x1ef9fb17a9b6e8f2c9efd37f49ff863b73e0bf26dbb1e593efd1ef9fb16fd2ffc31db9f058fffa6db9f7d40fffa6db9f7d473673fff6fb6b76d6f12bfefff7bfb5005797a8051bb9577ecd3b0020f3887562fc5d98bf2e236d637ca18b99b82c16ce22b4],
pack [0x118ecffabffe099948052839fddc8485bcd20b7ff8233290052918ecff9e7eee4242de690326fc92de0be9b26fc92de0be9fffdbd59cfdadbb5b624fffff73afcbfe5d7a754ede4e0f85964f6fec2c93ea8524bae119d35cf695bbde359b4ddea957f7ca],
pack [0x1739fd26b5b7eaa7c9952ebb6c000f6aa0125b56dfb54f92952f739fd25eda0007b550092d7626d867ee7e57626d867ee7e39220248809f823f04000701cfff602ee1f8300600ef14001b64fffff6fb225296589e36b2e80f92983ee36b4b81f5250fbca],
pack [0x1850c9010049234c007ac14400a20d856a206401248698017ac1850c9021005106c2b51032890027801000289002780100006ddb9b76e607dc0fa001004084004810403c7c0f4006aa800000202090458a9482021414d17c92940011414b47d2a9000420],
pack [0x48002000000000000000000000000060000000001000000000000000000000001800000000000180000000000000000100405010850000000000000000000040000000000004000003000400000000008000000000000000000]][x]?).getD 0) (groupPaths 8 (width 20156) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xdafffef0c5887c5888ffffe9d274affdbc0b9c0003fffffffffffff890fffffffae7f8f057ffbf87fe0ffffffffe1fffff80003ffffffffff7fefafcbf7c37ffff83ffffee007e0fff7fffedfffffffffffffff0e03fffffefe00fffffc588b15f3d5ffb781739c1ffbffff0daffc0000ffff33ffff7fed7e5fbe1bffffc1ffffd000015ff4b6bfffbc39725c9cf77200f8b111ffffd7aae70000fffffffffff3f27c01fffffff7309dfd6e19c1ffbffff0daffc0000fcfef0dffffe0ffffff7fefffffffffb801f83fffffdffffb7fffffffffffffffffffff39eee402c57cf5eab9ce0ffdffff86d7fe00007e7f786fffff019ffffbff7fffffffa0007ffff,0x566ef024564000b3e9ecf000000dd3e006d5f0fffffefff003fc1ffc07e2e0b6036a1fff15c6fff9034aeb269400812757924e0173effffffc0040bb5a02406f6081f8fbc83631ac0241ff4afe1f05f000001096812021497ba4940db057140905d7bff045edc00017ffeccf000cb413bb837ffff80402fa57f00c17c0000277706fff0dffffe0005c06fffff02bdb00817467fc080db80000dffffe057b6007470ffffffffdf8524ff03f9ffa09e8ffffafef0ffe003fffdfdffdffdfff875ffbf86fffff07fffffbff7ffbffff0dffffe0ffffffc09df204222effa7cf0ffff7fdeffb77dffdfff87ff7ffff80cffffdffbeffbfefffff07ffff0062057fd2,0xdffdafffef0fffe07fffffff8fffffc001fc200007ffe69f7fffff9bffffebf5effed7ffef87fff82fffffffe3fffff0007f820000fffc007fffffffbf700007fffe7fffffffffb83fffafffff003ffffffff7ee0000ffffcffffffffff707fff5ffffe0072a00019320193207fffffffffe0001ffffe000007fffefffefffffffffff0000fffff000003ffff7fff60000001fbafffff00100000000fdd7ffff8008000fffffffc00000ff9ff47fcffa3fd1fe85f81f8000fffd7ff840fe00400ff9ff47fa3ffffffff7e18c3fc000000000000000094566ef000084a590000002cfbfbe0f5bfeee1e00000020252cdde0452c800159eb75e000000000001014,0xffbfffff83ffff7e1fffefffffffff87ffffff680457ffffffefffffffffc3fff7ffffffffc3ffffffffffffffe0180a01318000248080180003018419ffdefefb7fefdffbedffbf7fef7fffefffdbfff7efffffffc3f7ffffffe1f468fdffbfdffbe00126648000000007f8381fff7fffb7ffdf7ffffff87dffffffe19327ffffffffffffdffbedfffbffffffffff4421082000801ffffbdfdf6ffdfbff7dbff7effdeffffdfffb7ffefdfffffff87efffffffc3e8d1fbff7fbff7c0024cc9000000000ff0703ffeffff6fffbefffffff0fbffffffc3264fffffffffffffbff7dbfff7fffffffffe8842104001003ffffffc00000000d7f7dffff37ffffd7eb,0xffffe1ffffffda0115fffffffbfffffffff0fffdfffffffff0fffffffffffffff80602804c6000092020060000c061067f77afffddffbf68cffe000073f0fff9dfdeefff7ffbbfdfff75ffffbfe1f7ffffff86804c4000283fffca15eaf5000000001ffe05fc00fb7ffcdadfaffffffefffdffffffffffe0000a013000002814c00002010000000c7ffffffff5d6fd4de6ffffffffe020ffeff57a9ea06bfff7d7ffffbfe1ddbe7d7ffdebffff7fc37fcfffc07ffff1be059f93ffffdffffffffffe0e1f38f3fff01df3f9df801fe0ffffffb7f5e7fcefbebeffffbeb7ffffffb7fc1df2de50003dfffefffffffffffffdfffffffff0fffffe61000100104000,0x1afffdf5ffffeff8776f9f5fff7affffdff0dff3fff01ffffc6f8167e4fffff7ffffffffff8387ce3cfffc077cfe77e007f81debfff77fefd19ffc0000ecfc3ffe77f7bbffdffeeff7ffdd7fffeff87dffffffe1a01310000a02857abd4000000007ff817f003edfff36b7ebffffffbfff7ffffffffff80002804c00000a0530000080400000031fffffff5d6fd4de6ffffffffe020ffefffffffd5e8fabfffdbfaf3fe77df5f7fffdf5bffffffdbfe0ef96f28001fff7fffbfffffffffffff7ffffffffc3fffff984000400410003fefffffe0ffffdf87fffbffff]; let hi := pack [0xc3a7783a7770000162d8b500243e463fffc000000000000076f000000051807078000403000000000000000000006600000000000080105034083c800007c000011ff81f000800012000000000000000f1fc00000101ff000003a774ea0c2a00487c8c6220040000025001fc190000cc0000801281a041e400003e00003ffffea00200000003068da363088dff074eee0000285118ffff00000000000c0d83de00000008cf02029046220040000025001dc1903010f200001f00000080100000000047fe07c000002000048000000000000000000000c6111bfd3a830a14463110020000012800fe0c818087900000fe60000400800000007fff80000,0xa99101c3a900014c16130cfcdf10280f882807000001000ff003c001dffd1fc9ec0060006a0100043c951489013e1ec8a840903ffd387e843fdfbb0084b132108f40000413004a42253200b10000e80fd13eaf697e5806b684014032038820b29a280000b8023dc1e00010104983488c447c800007f33d05880873a03764fd888f9000f000000affa3f900000fd424fd4e8b880217b043b8bf000000aa849ff8b8f00000000207fff00f806005f61700005010f001ffc00020200000000060800403100000f000000400800000002200001f0000003f620dea8c91005830f000080210048800000006000800007f30000200410040100000f80000febffa8008,0x500010f0000080000000000000000003dffff8001960800000640000140a0000280010780000100000000000000000007dffff0003ff80000000408fff8000000000000000460000500000fc400000000811fff00000000000000008c0000a00001f88d5924a0404a040480000000001fffe00001fffff80001000100000000000ffff00000fffffc000080009ffffffe04500000fde9fffffff022800007ef4fff00000003fffff30650f983287d83ec1fa07e07fff00028007ff01fffff30650fb07c0000000081fffc03e7ee7beebf0920012ba9910001f385a69c00005304041f0a40111e0fedfdf400ad322038a930002a6148a1e1cf37f6fefa003,0x4000000000000000000000000000000000001561a8000000000000000000000000000000000000000000000000003580c80000c37e6000000ce40aa6000100040000000010000000008000100020000000000000100000000008008100000000001dbcd909126000000000440000800040000000000006000000001824480000000000002004100000000000000021def7ddb661c00000200080000000020000000010000200040000000000000200000000010010200000000003b79b21224c00000000088000100008000000000000c000000003048900000000000004008200000000000000043bdefbb6cc380000003ffffffff280820000c800002814,0x5586a000000000000000000000000000000000000000000000000000d6032000030df980000033902a98088400002004096000000038c0f0002200110008004400000000000401800000000617320130017c000300214000000000020000800000400032020400000000000000000000000003580c80000d76b213001f680000033800000000a0102321900000000148300000a55614f9000000000004008024182000000000080308030000380000e41fb606c000000000000000141e0c70c0000e20c06207fe01f000000480a1803104140000000080000004802820d21bfffc0000100000000000000000000000000000110040007cc01af,0x3e4000000000010020090608000000000200c200c0000e00003907ed81b0000000000000000507831c30000388301881ff807e210000080102c000000071303c000880044002001100000000000100600000000185cc804c005fc008500000000000800020000010000c808100000000000000000000000000d6032000035dac84c007da000000ce0000000a010232190000000014830000000000295705000024050c018820a0000000040000002401410690dfffe000000040000000000000000000000000000044010001f3006bc0100000000000000000000000]; let ij := (mergePlanes (inflate 11998 7902 (minus lo hi) (lookup2 7902 15 89 2 [ pack [0x1aed],
pack [0x39de],
pack [0x0],
pack [0x7fff],
pack [0x720e],
pack [0x6f68],
pack [0x7f28],
pack [0xd7]] [ pack [0x3],
pack [0x3],
pack [0x2],
pack [0x1],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x0]] [ pack [0x4e04940c5558000003ee000008000000077100000000000000000000009de29c000000000010002cc001c40000401000000111a40000047b49ecba7010049d623da4f6200050fe52000040003ff3e000000000000000800080000001f9f000010000212514a111085229412000000009de29b800000000400080074e20100a100040090000000152a00140000008923001014801488020900274e5d3808027e041ed27b100020fe5200004000000001ff9f0000000000800080000003f3e020002005220082400800000000000002778a000400080000074e20100a100040090000000000000050124601480148802090020207b49ecba701005d38800100000,0xa1d7fffffffedfff7febdffffe283f7fff5ffbe7ffffe0fbfc000e21abf7effffc4bdffff79b540aff7fffffebfffffde0003dc047f7dffff897adddeeada410be4f3dddec79e7ba90002000000600c00004f6ff7dc5ed8000386e00000000600c00004f6ff7dc5ed8000386e00ffff0010000000400008040c2808000800000020000402061404050e2d808a1c5b017bc000080000003ffc480033010400001ff4e01000455cbfff7f8dfed83dfbc17ffdfcc1e05fff7f1b061c7f8f880008000000015316002ae000498422a235eefb6fd6fe28c00001200009080e0f00001010007fffc930000090000240000000000120000048000000810000240000007,0xcff7c7c8044811f800007fffbdf507e00017877790be0010a01ffffbfffe44106bd4893d6d0164421bf521bd5a024917b4f22eeb9497ffdfdea9ffde02024910102d3a80003ffa4b6d37532244106ff4f52273d6820612c37a5884a8458819db74eda6990000bfffd4fdbdadb6eddffe76dd3be9a7f825c2b7fffe7edadbb77db6f60676dd3be9a740083ffe05ffff6fdb77ff3bff79ff6dbbbdfffffffc47fffffdfffdfbfdffdfffffffffffffb6eeffffff9ffffffffffdfff50757d0ebffffffff6fffbff5efffff141fbfffaffdf3fffff07dfe77fef3fedb777bfffffff88ffffffbfffbf7fbffbfffffffffffff6dddffffff3ffffffffffbffea0eaf,0x3220835ea449eb680b2210dfa90dead01248bda791775ca4bffefef54ffef0101248808169d5ac8820c926ab91402fc00008761fd13a88045db3ed60fea90fd57c0700100100ce00f3fdf1f20112047e00001fffef7d7da7817877790be0010a01ffffbfe0001ffe0001a4b6d37532244106ff4f52273d68207ff0961bd2c425422c40cedba76d34c80005fffea7eded6db76efff3b6e9df4d3fc12e15bffff3f6d6ddbbedb7b033b6e9df4d3a0041fff02ffffb7edbbffeb22083249aab9100bf000021d87f44ea201176cfb583faa43f55f3da781c004004033803],
pack [0xffddfff7fffe7bf800fe7be5f000000004be000019eb3800001ff8009de03fdf7de000000000001ff829ffff3bc0000000a4be00003f800001c0004ef1fdffc0000000001000258f479fff00000dfef3ef6800000000000003fffe00047f7a9e99c000000000000000000001ff8009de03bfff80000000001e98009fc3e000000000000000000000000000001fec45e7ded0000000000000000e0002778ff76e0000000000000258f479dfffffff80000256800000000003ffffffc000157adc0000000000001ffe000007fe002778000000001e98000009fc3e0000000000000000000001ffffd884ad000000000000076e800001c0004ef0000000000000,0x20810800110120017fe017fe01ffffbffe00000000007f0400003801d0080c1fffffe0000fffff004010400014820802080051a80008183fffffc0001ffffe001804100012208200640010101ffffff8080effffffffffd820ffffff0101ffffff8080effffffffffd820ffffffffff0df1bc00008000047cfc51e186f8de00004000023e7e28f0ffffffffffffffff8080000400000000027be00059f5f80000000fb69f7f7fbfff7f9ffff87fffe17ffdfcc3f85fff7f3f8603807000083000000001fec9ffdd1fffffffffffca113ff82800733effe3f9f7bff7f1f0f7f1ff3df780003fffffffffffc7f37bffffffffffffffffffffe3f3dbffffffffff8,0xeff82ffff449520025c280007fff00000017877fb0fe017fef9fff807fff42b176c153ec080a742e5db057ec080492a00005476f21e0000001520000140492a0a0387c000000011024950a489ba577b1b054fec000062fde7dffbbc03ffffefffffdfff000003f8012f4300820080007bfffff7ffc0000006800017a000000000001ffbfffff7ffc00000001f800001bf5dcc0f0fe1df700000efb800003b979e006ff3881000208084000220024000000000ff9ff00078006ff7102001040840008809000bff00bff00ffffdfff00000000003f8201e1fc3bee00001df700000772f3c00dfe7102000410108000440048000000001ff3fe000f000dfee20400,0x3a158bb60a9f604053a172ed82bf6040249500002a3b790f0000000a900000a024950501c3e00e85622450cdaa01403004c600fe0fc088b56ffffffc840018807e9758125129ef9ffbfe0bfffd1254800970a0001fffc000017877fb0fe017fef9fff80000001ffe000011024950a489ba577b1b054fec000000317ef3effdde01fffff7ffffefff800001fc0097a180410040003dfffffbffe000000340000bd000000000000ffdfffffbffe00000000fc00000dfaee6003a15889140cdaa0500c0131803f83f0222d5bffffff210006201f800025d604944a7be7f],
pack [0x22000807b3de2c11f7cef2de6cc0000040f236a614c7b49ec0074ebde83eb0ab1ed27b2000401ffe3bffffbfe800000000e4f236b700000080050001fffb80000040009f018878bc360bc00c1fe7ff7fdfd3ba710001100400000007b6fc61260a4a69422211a4d2824e9c0074ebde83fc087b49ec8001216000dfeff52000801200000002a54002804010688006db6c43f69512476b6500040028000ffaf40000020004f018878bc3fcfebf05e0060ffdfd3ba7100013b1e0000000e88420fda54491dad95021ed27b001d3af7a0e9c8001216200800dfeff5200080120000000000001cd71000b443f69512476b656bd00000080050000001000220083,0xa197fca87f949080000bc801422801d2055ffbe20041e0020c0011de0c10501d39bc29112fd27ff7c9b4d22209a69a4550000e6ff838a13a777864d4ffa4fffaa88c3199be618632ec003fffec91920ffff7ffff4f17ffefff380221fffec91920ffff7ffff4f17ffefff380221f00004b090000000000c2c5c10b08258480000000006162e0858504e0090a09c01210080000c03f00fc0038539806e2ac807e00000496080807fffffffffffffffffffffffffffffffffffffe00000100833da4f6e9dfe21f7c01fbc00000000000004900101843fffbc16fac0000000ffeeeacbea8000000000450914380c840026a68a1228542150001c0c242a10a800000,0x31003d7800008000000000000000e85ed3d841882f61fd6d4e80004180418402151488d125011840054520515202491000022081941223939489239202024910100502bda7800a494927537edd16114545220d12820002426808b000018ff40002001040000006824609850104a1480a8903009a611025c296159304d093266d24d3fd0000008401000812a5fcffff2c1a674249015c2a64a9af254922704c02040740548329b6192850216282b692a69244efa504fe087e0f40a10656d0cbfe543fca48400005e400a11400e902affdf10020f001069202b854c9535e4a9244e09804080e80a906536c3250a042c5056d254d2489df4a09fc10fc1e81420cad,0xc2010a8a446892808c2002a29028a901248800011040ca0911c9ca4491c9010124880802814a3080469322211402004a9040000018000402a0802880102002004208349249220200c400f5e0000200000000000000000003b841882f61fd6d4e80004185ed3c021ed3ca494927537edd16114545220d1282000001213404580000c7fa0001000820000003412304c2808250a4054481804d308812e14b0ac982684993369269fe800000420080040952fe7fff960d33a128c2011a4ca2211008012a410000006000100a8200a2004080080100000820d2492488080],
pack [0x220008000184000001840200000000004000002614c000000000000000002082000000000000000000000000000000000040000000000000000000000200000000000000000870380000000002010c10000000000000000000000003808461260800400000010080000000000000000040000000000000216000000000000000000000000000000000000000000218200004000002000000000000000008900000000000000087038020000000000005a00000000000000000000000e88420010000008000000000000000000000000000002160000000000000000000000000000000000000000b40004000002000009100000000000000000000000000,0x5e2af6fdaede4805fff42801fe000440d1a0041fffff801020003621780c2842c60a9b775709400a9d369b777734d36ee800713800085000049512220e0080054134c222138618457400101010040080080cf0fc20bde01820b84a0301010040080080cf0fc20bde01820b84a03f1c70df1bc0000c000047cfc51e186f8de00006000023e7e28f0c40e2480081c490041c000040000000001840000260a0000000000496080800000000000000000000000000000000000000000000000083000000000ac200002c0000000000035eec00015018c81001c060840000a06080e00c2080000000000000000380c84000000000000000000001c0c2400000000000,0xfc003fbb76fffffffffffc20a000000003800400002801063ff807fb802a100015200000a002c41005600000492a0000441010106aececb736ec8140492a0a00040000000011000850a6adbb501000054800000000020800070000007e000000200040020400039f6425249122000000000000007da3d000000fb252448824909f8000000000000000001fa00008000000027aca3d5924451007b6ea8029440110d870402082010197680c949491176dd5012aa01f101f10d0ef8a82f157b7ed76f2402fffa1400ff00022068d0020fffffc008104f5947ab2488a200f6dd50052880221b0e080410402032ed0192929222edbaa0255403e203e21a1df150,0x1508000a9000005001620802b0000024950000220808083576765b9b7640a02495050002000005420440442a01403a56e100e00f0177bb8802b0020000100002d87ca6da6d1bdf8003f000feeddbfffffffffff08280000003800400002801063ff80000001fde000011000850a6adbb50100005480000000000010400038000003f00000010002001020001cfb212924891000000000000003ed1e8000007d929224412484fc000000000000000000fd00004000000000015081100442a0500e95b8403803c05deee200ac0080000400008000361f29b69b46f7e]] [ pack [0x19801]])) (inflate 11998 2467 (minus hi lo) (lookup2 2467 15 401 33 [ pack [0x794a],
pack [0x4972],
pack [0x305c],
pack [0x400],
pack [0x1cff],
pack [0x66ff],
pack [0x800],
pack [0x767f]] [ pack [0x4506446a],
pack [0x1658bd530],
pack [0x933de47a],
pack [0x8000081],
pack [0x293712a6],
pack [0x1e8662d1f],
pack [0x16d461004],
pack [0x101967f1]] [ pack [0xfcfffffe7fffffffffffe7ffffefc27f7ffffe1849e9e03e0087f154630cfe9e03e0087f154630ce0e100e11fd011fc0003fa023f8000000ff1fc8ffe3f91ccfff070800000307080000030708001917e0e1000322fc00000001861ff827fffc087f3dfff942979bfcdf6f82f0f43004424b25e010e45980040602c0218008002dfff472710007fde2e7be6afb6f778dfff3d40283cc4d13c3fdeb918076ef2fad7c3c203fff800c006f932f060401e7eff4f8818ff01cffffd91476e5ef107fd78e4757413cb2140eff91fc7efffa0f7e7f79bf8c7c3f3fff7d2087100157fe737e30116c00006000c84400fffc00040020001fc63ffdfacc810007e803bc10,0x7f7e7fffb83ffffdc7bffffffe1c46fffffff871e18ffc7fffdfcffe3ddf84fefffffc3093ffffff0e237ffffffc38f0c7fe3fffe],
pack [0x7d83fffefe01fffff7f1cf3ffffe019e9e0e6005bffe603e81aff55c2d1d3fe603e81aff55c2d1d301cf01cfedffffef1dfdbffffce3bfffcf0e7f59e1cfe8000080e7ffffff80e7ffffff80e7ffffea101cfffffd43ffffffffffe000000004c504f3300b7ffd9bfcdf6f93f0fc3ffe7c4b25f0d8fcf080029603e1a99808000dfff849f17f7ffff3ffff6ffb7fffec3fb24000021c4d1ac37d2190001978013c3c3c00a300010c004e00070600086803f709b7f88f0013269cd0091a2f0c9e244f81dfc03cbb96080800704c4000007e400023847c3f3fcb9600071010f78000080001000000f000c804000000000400200011c23e59e08481010420138400,0x2bec1ffff7f00ffffff800136bc46e73f073870007ffd810fe39e7ffffc033d3c1cc00b7fc0009b5e23739f839c38003ffec0805],
pack [0xf87ffffefffffffff7dfaffafde3c3fffff5fe1dfff800298187fccdad333f980298187fccdef33e00000e11ed0017c4003da002f9000000c000001a023014830f000000054b070800054b80e72a580a10fde54b03fca90002a58601e7d80003328000300937df9bfcdf6f91f06c3004424b01e0c83c598006974bc799f9f8007ff27000710007e7f17fff1ffb6f77fefc104000001c040bc3fd2190119978017c3c3c0083007f0fffdf140706008e7dd3f3f8fde80fe30006003980003fe31f804619dfdfe41983983e06700000000001cfe600007c3f3fc1832067100063e18c0001fe83796fd979c9a3ef000008c408ffffc0003e5be5cc91021c17f18308,0x23c00687f4700ffffffc0d92c00440020040040007801bfebb31675fbc4874d3008c00b7fcfec9600220c707e6020f0fc00f08fe],
pack [0x7803fffe7e01ffffffd9873afdf2423e1e04600009e800280087f04421003e800280087f0442100200000001fd0017c0003fa002f8000000e000001c0000000000000000000300000000030000001802000000030040000000007fe00000000000000030090292005002600200e40fffffffffff37e7f6fffd6eb6f867860fffffff98099fdefffdc2a0b8621fd0c99efc1000000010000b0199000000006801a800000000000000006f100000000005c3ff0881880fe0000604e000003fe21fa04581777fe4198390000010000ffa0f01c0005c7bd0393875eb39990010ab8000f1effc000000b019480000fffc0000000000ee3deffdfacc800100001ff8f7,0x20401ffff3800fe3f7f8001ec00440020040040000800211fb30871fbe484783c08000013c000f60022001002002000040010804]] [ pack [0x1dff32611ff3664c7000007edc7b883f1dc38f2441524415ffffefafb7e00431aa29f72e6c40c106ff00180c024ff207ff0],
pack [0x7e0009e76e00013cf71a0e07edc7bddbf1dc38e522405224002001007801fe00e8be008ee000a3ef87fffffce0017f18bff3],
pack [0x1000180000c0031065e038080002040003c6084d9484d940df07fd7cbffa00a8b6217226c40cc8affffffcffc1ff1bffff],
pack [0x1201000082403765f1ff0bf8c2271e23a6d7224172241fdffffa8261b600600c008cc832a0e890f02400001800c03ff0],
pack [0x1001660400882cd0000000080000100002010091aa091aa020000787fe004312a09e04c832a307170fc000000080004000],
pack [0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]]))); let yx := (inflate 11998 2467 (minus hi lo) (lookup2 2467 15 335 20 [ pack [0x7208],
pack [0x52b6],
pack [0x2dc9],
pack [0x0],
pack [0x6e46],
pack [0x33fe],
pack [0x5810],
pack [0x27ea]] [ pack [0xde7d1],
pack [0x6ffa6],
pack [0x107b],
pack [0xbe300],
pack [0xe5e67],
pack [0xd7983],
pack [0x55901],
pack [0xaa6fe]] [ pack [0xb000071800010000040b800001e7ea4807e01e396de15287bfd700000000de15287bfd7000000017fff7ffe07fef7fbffc0ffdefeffffffe010371c0206e33000bffffffab7bffffffab73f18d5befac7e31ab7df5b56fffd5bfffff8271df8087808fffb0ab79bfcdf6f82f0e43fffffffffff37e7fffffd6eb6f86787fffffffffc09ffdeffffe2effe6bfffffffefc11d40280dc450bc3fdeb918076ef273d7c3c208ffded0fffcf932f060409efeffff9839f3ffce09e44f476e4fff26791c7c7ffffe419839eff91fc0230000001ff79c073fc3f3fc183391f10006bfe7381cffc6f7967f839c8c02300000004003ef7e039fe59e0cc810007ceffc0e7,0x385800038c000080001380101e3f818603c054e1408003ee0817000003cfd4900fc03c72c8e0080f1fc0c301e02a70a04001f707],
pack [0x7303ff01fe01e0000f093f30001e7eba9e7a61e39f3615007b7aefffbdff33615007b7aefffbdff37fff7ffffafef03bffff5fde06ffffff00fe37001fc6e33000bffffffab7bffffffab73f18d5a6f8c7e31ab4df1b56fffd5a01ffffff1dff3ef408c0067a600000002011000400023c000010a81449966121d8e7567001860585904010c6b80a119841170010c8e038182b3972104108300ada6fd1ed9ff77bc303beacfdff03ffb0e7a8c1c68f9a3c00f9cb988f1ff09e300de91a001d7e2c41dfdfc014198267f7f788423ffdf0d83fffbf8c03f9f875eadf788490a87fff782003900008096631a7effffff8e128c1081fc601a63fb3184b1831003f18,0x1b981ff80ff00f00006b801ede3bc1f553b07be1e75b7bffe127e60003cfd753cf4c3c73f4e00f6f1de0faa9d83df0f3adbdff03],
pack [0x7b03ff717e01f0000f499730000e7ebe9e0e61e39fee15287afff04421003ee15287afff0442100200000001fd0017c0003fa002f8000000e000371c0006e33000000000000000000000000000001eea00000003dd400000000079fff8effff8f9fbffcffb8fb8640320b07d0f1fcffa3c000010e81ce99663b1d9e7de79f18605859fbf90fff80a1d9841970010c8e13bf794c68df3fbfc0c08ce01beef9f2fb940c061dcffedf3ffce8b78383dfb8a2c00ffbfff7f1defffcfcef6e5c010fe73f9efdfc00ffffe06f79b8fbff0020f263f7bc0738039384b9619b86b7fbc7ef787de02effff70fe007f8f700000fdadf5ef72039c659e58076b7ebcee040e7,0x2bd81ffb8bf00f800078001ede3fc002004054e1408003ffe932e60001cfd7d3c1cc3c73fc000f6f1fe00100202a70a04001ff05],
pack [0xb00007180001b8f70c0b80a1cfe7ea4807e01e396ce1ffffefd7fbb9cff0ce1ffffefd7fbb9cff0fe30fe30070017d4e200e002fb1c4000e0fe371c1fc6e330007f180005487f18000548ffff2a5efadfffe54bdf58a90002a401e000c80000f180f300020a220050022011001c000002030110e81c409667b7dbe7de78018677f79000108087ee519879171910c8fefbb200000410491b019804001e8d3f2691400020ccfded03ff819b380004fb8fec00f38f380fe10320882a80003fe299a04c29dfdfccbb9790000a038d40000027c00200004000004b972020203ebf00840001fe800000097949b8f7000008c80f4000c000200025cc9203e800018000,0x385800038c0000dc7b9380111e3fbff753f07fe1e7db7bee181701439fcfd4900fc03c72c8e0088f1fdffba9f83ff0f3edbdf707]] [ pack [0x4000000e55d7f80000001cabafe00000001801e001ffbfffbffff5cafff8000000007fffeafc00fffff],
pack [0xc55d7f000000018abafe000400047ffff7dfe400040018a3d0307ffffffff80000a83ff000ff],
pack [0x1fffdfffdffe1f7de4000000018140a300000000007fffff8000000ff],
pack [0x400010030a000800020006140000006000780000001a000000018034784000000000000015012200000],
pack [0x8200400040000008002800000000000000000000000]])); Veto.mk 11998 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xee8c7fe3fe8ffffff3,0x8010016887fff60,0xee0849c256887fff6c,0xf7b63da177800080],[0x9c73801c23f800008c,0xff0000002000000080,0x48c25c00000070,0xf7b63da3ffffff80],[0xff0849c25d7fffff70,0xee39ffcff5f7d030ef,0x6cc0000008082fcf1f,0x8239ffcff7f7d030e0],[0xff0849c2777fffffef,0x11c6003028082fcf9f,0x3006002377d03090,0x11c6003000882fcf00],[0xf7feffc9f7ffff13,0xff9ffdf77800073,0x11f7b63d89f7800070,0x22087fff83],[0x11f006001a8000003c,0xffffffdfffffff7f,0xff0849fd8400000000,0xb7fffff1f],[0x6cffb73d9fffffff50,0xffffffffefffffffff,0x820000025000000080,0x7df7b63d8080000000]] [24, 43, 45, 49, 52, 59, 62, 66, 112, 121, 127, 139]) (let caps := (lookup2 1557 7 154 18 [ pack [0x74],
pack [0x2b],
pack [0x10],
pack [0x7f],
pack [0x10],
pack [0x58],
pack [0x2],
pack [0x10],
pack [0x5a],
pack [0x10]] [ pack [0x12f85],
pack [0x11b84],
pack [0x3d82],
pack [0x1be47],
pack [0x20],
pack [0x10f30],
pack [0x10b2c],
pack [0x33d20],
pack [0x3fe3d],
pack [0x0]] [ pack [0xbc98382000009b01000000145316ce0af6a80a000000004000022000a00a76c0024020007fe02fe040000000040000002000009b01000000145316ce0af6a80a000000004000022000a00af260e09db0009008001ff80bf8100000000100000002aaee0280042509561e7f040002aaee0280042509561e7f04000807ffd00fff83c03c777fdff13770000c6c0ffddff50f0ffff8a50f0ffffa75dfdf71ff1fffe7df1e3f8a7f9fdfa8fe31fffffe29fee31fef7776dea74c05fff1ee553a731ff18ff],
pack [0x8c069ea3620200409c1004443104c5efd8aa0006032a04a506006400a40a33a1140546206c70343400a0f191683c4011a3620200409c1004443104c5efd8aa0006032a04a506006400a40a301a7a8ce8450151881b1c0d0d00283c645a0f10046aaa42000081810047d912a4134aaa42000081810047d912a41340000600000c03b03b6eedbb6b677000006c0e02200510120010051022020075dfdf71d11e27e41f18340a2011d850e43081fffe28c0030c0001a0022040040000e9e102011000880],
pack [0x6040180000024001000ff8145316ce0f48800a00000000400002200080233500024020004240320040000000040000000000024001000ff8145316ce0f48800a0000000040000220008021810060cd400090080010900c8010000000010000000a2000007f04250956012400002a2000007f04250956012400002000040000080780786eedbb6a4ccff00cec0002200fef820018afef82020a8a2ef88d10d20bf421c1a44a0041c056a13001fff52840130400c0293350e0040009e9aa87031009880]] [ pack [0xff281fe5003cfe4a59600027d42bf7e106c98a],
pack [0x10c00206000c050413ffc1fb2f1fe906cbca],
pack [0x38800704000c0aaaafc03e03c1e21e8243ca],
pack [0x100002000000c0ffff00000030001e8012435],
pack [0x4100000200000]]); let marked := pack [0x800000000000000000000080000000000000000000000000000000000000000000000000000000000000000000800000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c00000000000010000000001c000000001e02000000000000000000000000000000000000000000]; Trim.mk 1557 [caps.take 5,caps.drop 5] [ pack [0x3e04040fdaa600e4fe0007fffffffffd6f07df6fb7daa63fc3a47fd0010002399ff6578a1333233f6fbbed9dea7fe4080fdaa600e4fe0007fffffffffd6f07df6fb7daa63fc3a47fd00100f81010008e67fd95e284ccc8cfdbeefb677a9ff9021c41dbff80fffffb7fd812a3e21c41dbff80fffffb7fd812a3e20637fa4c6ff4f3ff3f9124491017700fff7ffffffff50f6ffff8a50f5ffffa75d11f73ff3ffdefde3e7fbfffbe3ff9fefffe1fdefffe0fffe17e56deaf5ffbfff7fff57afffff7fff],
pack [0x1bfbffffdffffbfbfffd007fffffffeffff7fbfd5fffffffdf7ffffff7fdeffeeeffbf9fffffffffdfdfd7fefffdfbff7fdffffbfbfffd007fffffffeffff7fbfd5fffffffdf7ffffff7fdefeffffbffbbbfefe7fffffffff7f7f5ffbfff7effdffff76dd00fffffffffffffd7fdfff76dd00fffffffffffffd7fdffffffffffffbffbf99b66d9ff7700fff7dfffffff51f7ffffff51f7fffff75d71f73ff3ffdefde3e7fbfffbe3ff9fefffe1fdebfffe7ffff7ff6dea35ffffff3eff51af7fff3fff],
pack [0x1bfbfffffffffbfdf9df007ffffffffffff7fffffffffffffffffffff7fdefffffffffffffceffcffffffffffffffffffffffefbfffa7f007fffffefdfffb7febefebffefffffff7fde7986ceff9f33ffffebdfffeff757f7f7bffffedfdffbdb5fffffff80ffffffffe7ff5fdfdffe892780ffffffffbffffe9fdfffffffffffcbff3819b66d9ff0000e1e7d01f004451f73ffe60000001c0041071443d603080010007fbfff8006202010001308beffe1041e0f0480a34e1bff508e0002011000880],
pack [0x1b3bfe7ffffefbfffe7f007fffffefdfffb7febefebffefffffff7fde7984cfffffaf7fffbfdd5fdfdefffffb7f7fef6d7fffffbfdfddf007ffffffffffff7fffffffffffffffffffff7fdefeffffbfffffffffffff3bff3ffffffffffffffffffffe892780ffffffffbffffebfdfffffff80ffffffffe7ff5fffdffffffffffff384bf99b66d9ff77009207fffffe4751f7fff7bf51f73fbff10801f212610d5eccc36231f9fbe38788abe7e1fde7f7e0be7e17e501e0f5fffff55ffa07a5bfff5fff],
pack [0x7879bffec00fcffd007df7bdeef6ad10164ee5abf6c9fb4c976ce01000096e8da09c803287f2ad77657ea1915ab081bffec00fcffd007df7bdeef6ad10164ee5abf6c9fb4c976ce0100001e1e0025ba36827200ca1fcab5dd95fa86456ac2144001a800ffb7eddfff12a2bbd44001a800ffb7eddfff12a2bbc437fa486ff4f3b73b0000000017700fff7fcffffff51f7ffffff51f7fffff75d71f73ff3f79efde3e7fbfffbe3ff9fefffe1fdeffffefffff7ff6deaf5ffffff7dff57afffff7fff],
pack [0x1adb9797360d1bf1b81e007ffd5ffd5d7bf7efbb12360d3607bffcdb57fdeffeb576dfebffc5f8857fa89f831f7fed6fff360d1bf1bc1e007ffd5ffd5d7bf7efbb12360d3607bffcdb57fdeb6e5e5bffad5db7fafff17e215fea27e0c7dffb5bfe7fffe0780fe6dfff7a6ff5c0c87fffe0780fe6dfff7a6ff5c0c980807b0100f7a07a000360d85b770092073fffffc751f7fff7ff51f73fbff748619212610d5e7cc162b0ddf9e3ff89a2f7e1fde773e6af3e77ff6de8f1fffff7577a478feeff577f],
pack [0x1bfbffffd9fffbbfffff007bffffffebdff7f9ddfffdffffffffffbff76defc7fbdfeff7ffcebfcfd7dffeffffffbffd7fd9fffbbfffff007bffffffebdff7f9ddfffdffffffffffbff76defeffffbf1fef7fbfdfff3aff3f5f7ffbfffffefff5ff9fe5d700ffffffff7fffcf7fdf9fe5d700ffffffff7fffcf7fdfffffffffffabeabe99b66d9fe00001dd6cc00ddbb00000039df51f7fffff24510a10193e780fc22e0482002e0189fefffe05820841e7ffff70f25e00400000a3c9f51af7fff3fff],
pack [0x1bfb8787e60d1bf0719a002f7dff7ff5ab77cdbb9b660d3426936cdb17fdeffdb536db6bffff783f37b9b9834a6e6d4fffe60d1bf0759a002f7dff7ff5ab77cdbb9b660d3426936cdb17fdefee1e1bff6d4db6daffffde0fcdee6e60d29b9b53ff9fe3e7d80fffffffeffff3dffd9fe3e7d80fffffffeffff3dffdfffffffffffdbddbd99b66d9ff7700fff1fffffe7f51f7fff7ff51f7ffbff11d61973ff3ffde7de1e7fadff9e3ff9fe6ffe1fdef7bfeefbff7ff6deaf1ffffff737f578feeff777f],
pack [0x18d9fbfe99f3f9fbde67005beffbffebd6e7fb7556ddfbefddfefbb7f7fde7f96eadba9c003ecffaad756166e15853baa699f3f9fbda67005beffbffebd6e7fb7556ddfbefddfefbb7f7fde367eff9fe5bab6ea7000fb3feab5d5859b85614eea8667fffa80026d9b7780ff5fc40667fffa80026d9b7780ff5fc40ffffddffffb8bf8bf99b66d9ff7700fff13fffffff51f7ffefff51f7ff7ff75d71f73ff3ffdefde3e7fbdffbe3ff9feeffe1fdef7bfeefbff7756deaf1ffffff737f578feeff777f],
pack [0x3ebffb849f3ebffb667002555b56ef4a90016efadcb579dabc5b96ef0b5affecefb3f9dffff7ffedad6d2fcfdfcb3ff6849f3ebffb267002555b56ef4a90016efadcb579dabc5b96ef0b58faffeebffb3becfe77fffdfffb6b5b4bf3f7f2cffdb999ffff80555b56ee3f6df3fbd999ffff80555b56ee3f6df3fbdffffbfffff7fa4fa499b66d9ff7700fff13fffffff51f7ffdfff51f7fefff75d71f73ff3ffc6fde3e7fbdffbe3ff9feeffe1fdef7bfeefbff7ff6deaf1ffffff7165578feeff777f],
pack [0x1b3bbe7fefdffbfff7bf0012cb72ddebd6f7fff7ffddfbfffdfff9b7f7edcc47dbff6ff77bfdfdfdfeeffefdffffbfffffefdffbfff7bf0012cb72ddebd6f7fff7ffddfbfffdfff9b7f7edeceef9f311f6ffdbfddeff7f7f7fbbffbf7fffeffffffffffff802cb72dde7fedfffddfffffff802cb72dde7fedfffddbfff9f7fff3fa7fa799b66d9fe77006ef13fffffff50f6ffcfff50f5fe7ff75d71f73ff3ffdefde3e7fbdffbe3ff9feeffe0000f7bfeefbfe7ff6deaf1dfbfff7165578feeff777f],
pack [0x1bfbfffffffffbffffff007ffffffffffff7fffffffffffffffffffff7fdeffffffffffffffffffffffffffffffffffffffffffbffffff007ffffffffffff7fffffffffffffffffffff7fdefeffffbfffffffffffffffffffffffffffffffffffffffffff80ffffffffffffffffdfffffff80ffffffffffffffffdffffffffffffbffbf99b66d9ff7700fff7ffffffff51f7ffffff51f7fffff75d71f73ff3ffdefde3e7fbfffbe3ff9fefffe1fdeffffefffff7ff6deaf5ffffff7fff57afffff7fff]] [(inflate 1557 16 (marked) [ pack [0x9ef],
pack [0x6f0],
pack [0x0],
pack [0xf1f]]),(inflate 1557 16 (marked) [ pack [0xf10],
pack [0xfff],
pack [0xf000],
pack [0xf1f]])] (inflate 1557 16 (marked) [ pack [0xe0],
pack [0xe0],
pack [0xc000],
pack [0x3000],
pack [0x0],
pack [0xe00],
pack [0xe0],
pack [0xff1f],
pack [0x11f],
pack [0xf610],
pack [0x900],
pack [0xf]]))),
(let baseCode := [ pack [0x91477a686c9ab52c3b7162a9c549ea9954aaa5a961e557169a18cd464c9a5692121af1d5b29a6598cc8d326d921116d908886db91a1a4ab9120a9132b49090d7e74d2868c99524aed361a6c9088b6c9088b6d54c251ad11024195a48486bf3a6528b18522bb4c34d621bd16b14de8bb287650ec4819d273a4ed0b6c4b66e85bd296ce0676275a2ced33b3d89cf789da5b64263a25deae686edc99eef386a5d85568245568b090d3b0b6c84c744b3aab7172f9b55abbd95131eca898f6c95131db2131da6769f6bb8cff35add3df9d0ede4efb4c73b89f4c68cb0d531a32c35da639dc4fbcb7967b13b52ad242435e32361db65b4b3d89d92adac2636d6984b1d,0x1632458a6d8890421588a51972dbcab8ab8ab8ab71d55e5de56b99a2f96da5ef2cb4f6f2b4b2d27ddeab0b6d1db0b685ae219215126db776d88a51972dbcab8ab8ab8ab71d55a55a14b91a06929a5ef2cb4d2622432506cceab0b6d1db0b6052c4482109b1120842b08448104136dddb72dcb65b16d2da5b7fd5ae87bea5df55c8b6747da2b5cb72d96c5b4b696dff56ba1efa977d5722d9d1f60297ab70ed36b6aa706514b4ea61ca9768cd4b4e240c8876044434ea961caa5c4953a84872a171254ea61ca9734662969c52819143880a710806440e2029c481910e604410dc85255c450d5c8a3b],
pack [0x6bbbceceb5eee2bf68272a8f73a6a58aed676715fb2cc253b3ad74caf5ae794d35acfb4557b33ead7597d6bf5395b7f494a6afe5538966e28d062cd3ca69ad67fc4ab54f46c6b2dfefffdfa9cadbfa0ca5bfa46a69aba4a869a9e534d6b3fe2598ed2d9b4ffbffbf9bfe6dfcdbf36feabfd57fb4bbf2bfe57fa6fd6af6f937e695edeafdfbfe77bf76f7e6eff9b6ff37ece6d7b77f38ecebb55ebbf9eeb7bf3779b2ee79dd1bde5e6fd9cdaf6efe8e3dcedaaaed777f7736bfbb9b5fd9f736bf6736beedef720deeba26f7bee6d31dba4fbfe9ab5d7379a9d927e66a7649f9f4d5aeb9beafd5fcddfe6bba9a6b5749534d5eb7eefe6eff3bbb166d77a44cd2ad,0x1cba75aeff2a9c4b3f0eeccbcbd6afe6fe6fe6fedcbbf57f5dfe5d3eb5dfffb749ddfefbfda7faf75f9e6ffccfe6fcb7faa5d3955afffffff0eeccbcbd6afe6fe6fe6fedcbbf57f5dfe5d3eb5dfffb749ddfefbfda7faf75f9e6ffccfe6fcb7f974eb5dfe5538967ea974e556bffffffcbf2fd7e5f8bf17dd264c8e293337eefddf3333f2eff2fcbf5f97e2fc5f74993238a4ccdfbbf77ccccfcbbfd67dcabaffd67dcabaff988298257d8cd2b988298257d8cd2b9888698235cc9e6221a608d73279882982576c662573110d3046b993cc4434c11ae64f3105304aed8cc4af6ef7f72ae75e35dde],
pack [0x4289051092218a0786dc955400921c6603111c50341b2da9442323391261cd286c67e42a09448823227049842c2a4c4261511882a424918668d5624e6943633fd0b05292126a49446532ca369736236973622ab0da662ac6da6734a1b19fe058a5306324d1196594d1282026894101046208c41966c21184222c11180d216082501a79b0a113659a06618204609044608dcdcedeec1551089322482080908460cde5dbcdbab73be8c11b9b9dbdd855500248660311083e6e741f373a1bbe6e746e6e740cc3c5b480995e1187026c619cb18282b255153e7d97f9bf9f65fe6f41592a8a988110304088c06250d8cc5586d338a08c182044706354dcee2d69b66b,0x105484922c1521248450162500600080080080080000440c44282a42924581839602e5f496d887713c08812624881180a252a433262c9332450162500600080080080080000440c44282a42924581839602e5f496d887713c08812624881180a0a90924582a42490894a90cc98b24cc9004010088220440e249b330964c89e01e238989c62140100402208811038926ccc259322780788e2627188511101986291110198629e39237e320a9b19e39237e320a9b19e3b5a37ecc90b78ed68dfb3242de39237e32854de33c76b46fd99216f1dad1bf66485bc7246fc650a9bc6430a88c30a93321448],
pack [0xb0651bfc4f9d85060ffbfefbe76d7bdddeeed4283877fff6ff1c9fe7cf9d4cd60316e87dbeff771c9fcf3e7477072447b83cc88f7f13cc8db688d9a666b018b7c1ddedfd8d1de7b45128a21b018221b018221ddc07121d74071333580c5be8ee7bde14fe3d145144c088d8260446c100120024001085030a061010e41422808da82864215033004201010dc0c36c0c0082002080086fbfc74ef9f7637c4e6c004c00034c43008378010400410010fbef9db5dddeeed800010400008204000104100104020387fb7c65f9ce6f8dbff847fc76075c22cebe7c06dc3f9f01b70f03ae116758410821b8183021ac06243ae03898408010dc0c0020a802061ab00d11,0x11efe2799c7bf89e6c3c1d971078c18c18c18c18f976c2043018f7f44f33ebebffbbd16e4f7e6decac2841259484106061ef7f08f19c933243c1d971078c18c18c18c18f976c2043018f7f44f33ebebffbbd16e4f7e6decac2841259484106063dfc4f338f7f13cd87bdfc23c6724cc9104410080210420f37fdffc5bfe6ffdbd976565c180c411040200841083cdff7ff16ff9bff6f65d959706030eef8471990eef847199e36d06d8a0500c5e36d06d8a0500c5e37bd06de2a1478def41b78a851e36d06d8a828158bc6f7a0dbc5428f1bde836f150a3c6da0db150502b145c1e6c5c1cb358328]]; let ends := pivots (width 3901) 15 baseCode; let startsPilot := (width 3901) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3901 startsPilot (fun x => ([ pack [0xbf1d55a7fbafe3aab4ff6eb3e0593e059afaeb0547f0fff87c38020e7ef064e9a],
pack [0xbffd558febafffaab1fd6ebfe259fe259fffffffcff0fff87ffffbffffff77efa],
pack [0xffd55abdbaea380b4ff6ebfe259f2259f303ff8c8103ff85eb9c2cdfcfb704da],
pack [0xb11c05a7fbad7faab57a2ebf2259fe259fcfc02542907d483c0600ee7efe67a78],
pack [0xb20055a77bae400ab4ef6eb20001200010faebfacff0bff85ffffbffffff73c78],
pack [0xdfc50288001bf8a0510000de218de218aa5d7ffce70f73875c7f9f7d7ff176ea],
pack [0xabfd010ffbad7fa021ff6eb4624946249f571c3247f0ac081ff83bdcfdfc62c00],
pack [0xce154a800019c2a95000008825188251f0d34ffc99048c82b47f9339307156a2],
pack [0xb5fd010fc802bfa021f9600fe018fe01855000ca8d6082b0417e0131810713e7a],
pack [0xb28054ac3bae500a95876ebf0240f0240a0514df880050002001f802020114080],
pack [0xf7d0103e3adefa0207c0eb0c0010c001055140507e0c3f060000009490004282],
pack [0x1000000010020000000200000000000005000000000000000147b130000001830]][x]?).getD 0) (groupPaths 7 (width 3901) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xfffffffffafffffffffffffe3f21ff81fcfffffffffffffffffafffffffffffffe3f21ff81fcffffffffffffffffffffffcfffffffff8380297fff3ffffffffe0e00a5fffffffffffffffffa9fcfffa9fcfff7defeffdffdf7bfbff7ffb9fffffdfffdf7bfbff7ff7defeffdffee7fffff7fa234460006ab2d4ffc95ffe2f04a17afefebd7829fffe6bf0011c000000011000b033fffcc1e000080000000000028005819fffe60f0000400017fffbffffffeff7bfd8a7dc29f77bfbbfff7fdeffb27ffff1bfffff07ffffff7fefffffff8bffff8dfffff83fffffdfffffffe0fdfffffffe0c0079bfffc7f8ffffc7800fffbfefffffffffffffbfeffffffffff,0x1fff]; let hi := pack [0x40000000000000000de000e030000000000000000040000000000000000de000e0300000000000000000000001000000000046ec60000400000000011bb180000000000000004e56277ce56277cc8a5132f21322944cbc84e56277d7f5f322944cbc84c8a5132f2139589df5fd7990320ff0054c210032800080430e8400010004100001900f7ae27dbbb77aef7f4ecc00033e1ff7f7efdbedddbbdd7bfa76600019f0ffbfbf7b680004000000000000075821d608040440008021004100000c400000f8000000801000000010000062000007c0000000000000160000000001a3ff82400000030000007ff00040100000000000004010000000000,0x0]; let ij := (mergePlanes (inflate 2061 1428 (minus lo hi) (lookup2 1428 7 294 12 [ pack [0x32],
pack [0x2b],
pack [0x44],
pack [0x7f],
pack [0x35],
pack [0x56],
pack [0x10],
pack [0x6f]] [ pack [0x2a0],
pack [0x60],
pack [0x91b],
pack [0xfff],
pack [0xc03],
pack [0x656],
pack [0xe56],
pack [0xa9]] [ pack [0xf6fef6fe7bffdf838000080fffffffffff01ffff76ff7bdffefc1c0000407ffffffffff80ffff6fef6fefbb7fbee65fbf7c96adc4b997efdf25ab713fffffffffffff0800800ed0df87686fc20003b437e1da1bf0800fffac002940020204a001ffffe5037ffffeadfffffa982018203c00000001dc770000d07000000282043e9a3b94000344011804032a0810fa68ee43fff6fb001fc0da078c4de3ffffffdac36c6f00001be80003d3bc00006fa0000f4e],
pack [0xe000e0c1fdff818000080fffffffffe201ffe000e07e0feffc0c0000407fffffffff100fff00e000e0000703c7bffffffffed841efffffffffb613ffffffffffffffffffffffffffffffffffffffffffffffffffff001fbffffffffffffffff00001fffa00001fe800007e7c027c03ffc0000020380f0013fb00000037ffbc0000000000013bc0000000dffef000000003ff0000000000000000000ecfdb78200006f000018480002003c00006120000800],
pack [0xe000e0c1ffd97d7ffffff0df306f9800ffd04000e07e0ffecbebffffff86f9837cc007fe8200e000e0000703ff77ffffedfbfc6fddfffffb7eff1800000380000070800800ed0df87686fc203c3b437e1da1bf080f001d000bd50484216a82400001fff800001fe000007d02010203ffc00004a0380f000907001000ac646be9a7bb4010753bc100902ca2c35fa69eec3fff452000a8010050809404609215282486d000008000003d3b400002000000f4e]] [ pack [0x1b1ef800003ec07be00000fb6c21e78c1ee1e78c1ec01fd50000fea8000fffff09e007ffbd],
pack [0x2dff87ffffc37ffe1fffff0db7c1a6800401a6800436000000000000000fffff09e0000021],
pack [0x9be9252a97e42fa494aa5f92402083041020830410000007f540003faa00000000007ffbd],
pack [0x120000000000bc00000000024be0000408e0000408d2e02a80ab01540550000009e0000000]])) (inflate 2061 382 (minus hi lo) [ pack [0x1ffc7824ac95fd3f7b8c60fc7fe200400503fffffffffaffffbffffffffff7f6ccbfce3dd7ffe0007f9fd37fff6ffedf],
pack [0x1ffdfffd87b0b2cc63b18ee06ea20040000010000a07fa38006e03ffad2d37b3fe8f51cfc8ffa000102844826c485890],
pack [0x780783dafb500039c4e71fc1fe20040000010100a0000000000000000001093320351cfc800600010a055825327a640],
pack [0x2002000000004d3000000003800000000f07efeff5f805c7ff91fc0052d2c84c0170ae30370000006f17827d8090012f],
pack [0x2002000000004d3000000003e01817ae0a0400000018cd48000e00000d0d072601500000000068ff8017f2700002012f],
pack [0x2002003006004d33180c6000a01817ae00000000001800c8000600000d00032600300000000008ffff17f2700000012f],
pack [0x1ffdffcff9ffb2cce7f39ffc7fe7e851f0f9ffffffe0c80ff6dff8005fdfdff93243fdeffe00170000e80d8ffff87ed0],
pack [0x3fffffffffffffffffffffff9fe7e851fffffffffff805c7ffd1fc0052d2d8df3333ffffff0077007fffcfffffffffff]])); let yx := (inflate 2061 382 (minus hi lo) [ pack [0x2002000000004510004001fc1fe200400f0610100a000000090004000000189b3243621fe10060000c80000083b7876f],
pack [0xfc7fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffbfffffffffff],
pack [0x3fffffffffffffff7bfdef038000000000000000000000000040014952d2c044c5308c20164900007300427060084010],
pack [0x84021003800000000f06000000000000090004000000000000000210010000001000400000000000],
pack [0x780780000001040808202010a0200400001efeffde00007f6d1f80052d2d8d93201fde73e0000007f20458a7098613f],
pack [0xff9ff0000840210ff95e5e811fffffffff7e00007ffd1fc0052d2c8480003bffcff0017006fff8ffdbff87ed0],
pack [0x2002003006005d739c8e72fc7ffffffff0f810100a1ffff8002e03ffad2d3fbffffe600be0ffffff80c838058f679fef],
pack [0x2782783fffff4d33184c6103e01817ae0f07efeff5ffffffffffffffffffe766cdfd9ff41fffe8ffff17f272609fc010]]); Veto.mk 2061 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xeffbf20f7ff000000083dffc000000,0x7ff7ffeff8001ffdfffbfe000,0x5f05f000000017c17c0000000,0xfffffa0fa0fffffffe83e83fffffff],[0xfffffffffffffffffffffffff,0xfffff0000000000000000000000000,0x0,0xffffffffffffffffffffffffffffff],[0x7fdff0008007ffbf3c002001ffefcf,0x7fdff8008007ffbf3e002001ffefcf,0xfffff800800ffffffe002003ffffff,0x802007ff7ff80040c1ffdffe001030],[0x8020000000080040c0000002001030,0x902407ff7ff90040c1ffdffe401030,0xfffff800800ffffffe002003ffffff,0x6fdbfffffff6ffbf3ffffffdbfefcf],[0x7fdff5f05f06ff80017c17c1bfe000,0xeffbfdf0df0fffffff7c37c3ffffff,0x8020020f20f800000083c83e000000,0x7fdffffffff7fffffffffffdffffff],[0x800a0f0007ffe00283c001fff,0x20f20f0007ffc83c83c001fff,0x10040ffffff1000003fffffc400000,0xfffff5f05f0ffffffd7c17c3ffffff],[0x90240ffffff9000003fffffe400000,0xfffff800800ffffffe002003ffffff,0x6fdbf7ff7ff6fffffdffdffdbfffff,0x902408008009000002002002400000]] [65, 69, 76, 87, 126, 138, 141]) (let marked := pack [0x2000001800000000000000]; Trim.mk 131 [[ pack [0x40920905dfde70ce1c006003002aa400],
pack [0x7bf6c06019bca7f4fe0c96e4b7fccffff],
pack [0x11f8fc443400800400000000220000],
pack [0x7fffffffddffe7fcfe4c96e4b7feeffff],
pack [0x4441400801c00000000220000]],[ pack [0xb058556bdf0be1c00000000220000],
pack [0x50283bbc87f0fe3fff1ff85199b77],
pack [0x4441400800400000000220000],
pack [0xf0787ffddffbfe7fff1ff853b9b77],
pack [0x4443400801c00000000220000]]] [ pack [0x3f7f88c43bbcbff7fe3c090048fd13fff],
pack [0x7ffff3f9bbbca7f4fe3ffffffff1dffff],
pack [0x7fff7fff802027f00003f70000f187800],
pack [0x7fffffbf88941803003009e00f0c00022],
pack [0x1c39e0f03bbcbff7fe3ffffffffddedff],
pack [0x63c757abb8141c83903bffffbf0ddd2ff],
pack [0x7fffffffbb888004fe3c001ff8f058700],
pack [0x4081ffff83bcbb776e37ffffff0ccffff],
pack [0x7fff1f8fb33cbff7fe3d2fe97ffddffff],
pack [0x1ffffbbbcbff7fe3ffffffff1dffff],
pack [0x3f7fffffbbbcbff7fe3ffffffffc8bfff],
pack [0x7bf71f8f99bca704e003f6ffb70ddedff],
pack [0x7fffffffbbbcbff7fe3ffffffffddffff]] [(inflate 131 3 (marked) [ pack [0x1],
pack [0x7],
pack [0x0],
pack [0x7]]),(inflate 131 3 (marked) [ pack [0x0],
pack [0x0],
pack [0x7],
pack [0x7]])] (inflate 131 3 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x7],
pack [0x7],
pack [0x1],
pack [0x6],
pack [0x0]]))),
(let baseCode := [ pack [0x14d450ff55bb51a9b3d143a6a287faadda8d4d9e8a1dc4aee4576c8a3fb48ede52b7955c46b519beedc5895754a5bf31529dc544877a97ed2ec2f],
pack [0x1bb08d699be99be11ac235dd846b4cdf4cdf08d611af5eef8b77f35ddfdd75f2bbbcb3096bd36bbfa09caced2d6bbfe4d97f18cd6bcddff9bf9bf],
pack [0x1c5b623260366436c46d88e2db119301b321b6236c44301e180f32144f81104180706cb6884ca47e1b725020e2187e8a8d082a9b190403e306307],
pack [0x1e7df9bff6fbf2fbf377e6f3efcdffb7df97df9bbf346c1e360f35832f80c8477071dfffc73f9f7e3feff9dbdef77e0102c84500c51b83e006007],
pack [0x10100020002000200040008080010001000100020004000e000700000f800040003000000000003e0000000000003e0000080000010003e006007]]; let ends := pivots (width 465) 31 baseCode; let startsPilot := (width 465) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 465 startsPilot (fun x => ([ pack [0x1ffe000001828],
pack [0x1fff243421c28],
pack [0x1ffe042400828],
pack [0x1ffe040001828],
pack [0x1243420c28],
pack [0x1659243421c00],
pack [0xfbf241020c28],
pack [0x19e7243421c00],
pack [0x1659203420400],
pack [0x9a7203421400],
pack [0x2000000],
pack [0x79e000421028],
pack [0x1861201000428]][x]?).getD 0) (groupPaths 6 (width 465) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x1efffcffc7ffc7ffe7ff3dfff9ff8fff8fffcffe7ffffffffffffffffffffff]; let hi := pack [0x4804000400044022010090080008000880440200002000000000000000f80]; Veto.mk 249 [(inflate 249 223 (lo) [ pack [0x7dffdffbffdffeffdf7ff7fefff7ffbff7fffc7fdfd04b0404b0407f],
pack [0x30000040020000000c000010008000007fff8001ff04b8604b86bff],
pack [0x7affdffcffe7feffdebff7ff3ff9ffbff00005ffe00fb479fb479000],
pack [0x7dbfdffbffddfebfdf6ff7fefff77faff7fffffffffffffffffffbff]]),(inflate 249 223 (lo) [ pack [0x29417251928a01402a505c9464a28050080002800000000000000f80],
pack [0x5e09c9b74db844089782726dd36e110227fffb803fdfff7dfff7d07f],
pack [0x4440249b24da0b4171100926c93682d05800047fc000000000000f80],
pack [0x3bffff6cfb67ffffeeffffdb3ed9ffffffffffffffffffffffffffff]]),(inflate 249 24 (hi &&& lo) [ pack [0x229160],
pack [0x1f],
pack [0xffffe0],
pack [0x20]]),(inflate 249 24 (hi &&& lo) [ pack [0x984c00],
pack [0x28],
pack [0x984c1f],
pack [0xbadd77]])] (minus hi lo) [] []) (Trim.mk 26 [[ pack [0x240120],
pack [0x3dbfedf],
pack [0x0],
pack [0x3ffffff],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x1800c0],
pack [0x3f7ffbf],
pack [0x3eff775],
pack [0x2febfff],
pack [0x27c13e0],
pack [0x1c3ee1f],
pack [0x36ddb6e],
pack [0x3ff7ffb],
pack [0x183ec9f],
pack [0x2feb775],
pack [0x37d5bea],
pack [0x13e09f],
pack [0x3801c00],
pack [0x3ffffff]] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H21
namespace LaneCover.Pivot.Shores.H21
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 70 72) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H21

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 18790481920 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 19327352832 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 70 72) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H21.gone occ
