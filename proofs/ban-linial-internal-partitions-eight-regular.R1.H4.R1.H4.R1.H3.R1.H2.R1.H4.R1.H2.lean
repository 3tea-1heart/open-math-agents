import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
namespace LaneCover.Pivot.Shores.H28
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x2b153ae54],
pack [0x39549049e],
pack [0x3b5c92496],
pack [0x24a36db60]]; let ends := pivots (width 34) 15 baseCode; let startsPilot := (width 34) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 6 34 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 34) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x3c101c490]; let hi := pack [0x148c000]; Veto.mk 34 [(inflate 34 11 (lo) [ pack [0x7af],
pack [0x7a7],
pack [0x7f7],
pack [0x0]]),(inflate 34 11 (lo) [ pack [0x7d8],
pack [0x18],
pack [0x3f],
pack [0x0]]),(inflate 34 3 (hi &&& lo) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]),(inflate 34 3 (hi &&& lo) [ pack [0x7],
pack [0x4],
pack [0x5],
pack [0x0]])] (minus hi lo) [[0x3,0x0,0x3,0x0],[0x0,0x0,0x3,0x0],[0x2,0x3,0x0,0x0],[0x1,0x3,0x0,0x0],[0x3,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x3,0x3,0x3,0x0]] [5]) (Trim.mk 21 [[ pack [0x1ffffe],
pack [0x0],
pack [0x1ffffe],
pack [0x1ffffe],
pack [0x1ffffe]],[ pack [0x1fffff],
pack [0x0],
pack [0x1fffff],
pack [0x1fffff],
pack [0x1fffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x4562caea691821628d24b042c51a48889665292],
pack [0x57beb71dbd5b70d55676f6e1aaaceddab32f64b],
pack [0x676b92492d9924410434f2488208699cc7ed8fa],
pack [0x44946db6c116dbbefb842db77df708888011004]]; let ends := pivots (width 155) 15 baseCode; let startsPilot := (width 155) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 155 startsPilot (fun x => ([ pack [0x8],
pack [0x50f],
pack [0x11d],
pack [0x442],
pack [0x557],
pack [0x50],
pack [0x55f],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 155) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x7bcaf75fefddeafffded5bfffff]; let hi := pack [0x210af75f6fd5482ffde90a97ffb]; Veto.mk 107 [(inflate 107 87 (lo) [ pack [0x27f337f000397f8687fd9],
pack [0x22233340da006818680dfb],
pack [0xcc0000880002010000],
pack [0x5d80008025740005968004]]),(inflate 107 87 (lo) [ pack [0x7f800bd90445792110ad7f],
pack [0x6580ccf90447972110f207],
pack [0x658008c7257468e5968d07],
pack [0x7f3000da88001a690080]]),(inflate 107 65 (hi &&& lo) [ pack [0xcc00dc000ec000],
pack [0x0],
pack [0xcc00dc000ec000],
pack [0x0]]),(inflate 107 65 (hi &&& lo) [ pack [0x17f3081bc001dc043],
pack [0x4510009c000cc000],
pack [0x5f3001fc001fc040],
pack [0x80cf7e03ffe03fbc]])] (minus hi lo) [] []) (Trim.mk 20 [[ pack [0xfffff],
pack [0x0],
pack [0xfffff],
pack [0xfffff],
pack [0xfffff]],[ pack [0xfffff],
pack [0x0],
pack [0xfffff],
pack [0xfffff],
pack [0xfffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x134e5b8ed495472951ca13529d728574e6addb71da894d4a75ca4d4a75ca4d4a75ca571da513235174e53ae544a4a538e524a538e5094c8d45d394eb9512a8e50],
pack [0x1bff3efbeedfedf5fb7ddef9f6df77dff5df67df7dfbfbe7db7d5f66df6d5f66df6ddfb7ddbb77d8edbb6fb6fdefb36fb6afb36fb6ededdf63b6edbedbf7fdbee],
pack [0x13248820869c904124105924410417324c44110410a9e491041044100400441004005241053311042008020054e20802002208020029cc4410802008015392082],
pack [0x12db77df70876fb9dbee96dbbefba4cdb3bbeefbee525b6efbee7beffbfe7beffbfe9dbee912eefbdff7fdff293df7fdff3df7fdff484bbbef7fdff7fca4edf74]]; let ends := pivots (width 513) 15 baseCode; let startsPilot := (width 513) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 513 startsPilot (fun x => ([ pack [0x18c],
pack [0x8018c],
pack [0x180],
pack [0xa000c],
pack [0xa0000],
pack [0x20000],
pack [0xa018c],
pack [0xa018c],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 513) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x77f7ddbdfffe3bf8aff7f78abdea36b7fb63bfd8ef7efe3dabb8effeb71b5bff63bdfbf8f6affac776b7dc77]; let hi := pack [0x65579cb1feac2358ae23f78aacea36b751422a482a7efa050ba84ffeb70a1ba920a9fbe8142ffac75437d427]; Veto.mk 351 [(inflate 351 254 (lo) [ pack [0x1fe89ff97effc3f67c05bb89afffef3ffff9feb7fe39fff79ff85cf779f3ffad],
pack [0x201f760680000009839b679f000000000f40000221f000000007a00887e00000],
pack [0x10001a03c0000600060004014d0000601480006000a68000300000c0052],
pack [0xaa088c02a59407600048000acb56b2800b982a0000982b594005cc0001300a8]]),(inflate 351 254 (lo) [ pack [0xfbf7717aaa14c7ffffffffffb489cfe3fc7ffb74bf7a44e7c1fe3c82fef4ba8],
pack [0x1fa000397b077e96006080602808882e3081ffb5da01fc44171840f76803ffed],
pack [0xaa00006aa014c160060806028028b29f0b98ea00609814594f85cc0181303a8],
pack [0x205fffc004f88101ff807f8057f574d00f46004a21f602ba6807a30887ec0012]]),(inflate 351 182 (hi &&& lo) [ pack [0x4c00083c000c00306058073068016c0580730015e01a],
pack [0x0],
pack [0x4c00083c000c00306058073068016c0580730015e01a],
pack [0x0]]),(inflate 351 182 (hi &&& lo) [ pack [0x3fb3ffffffffffffff9fdbf8fffffedffdbf8fffebffff],
pack [0x81c00600018004c01c58003000004c0580030001e000],
pack [0x1b3c006000ff00fc01c5807f00221fc05807f221fe000],
pack [0x1e4c3ff9ffc00fc03fe3a7f80ffdde03fa7f80dde01fff]])] (minus hi lo) [] []) (Trim.mk 97 [[ pack [0x1ffffffffffffffffffffffff],
pack [0x0],
pack [0x1ffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffff]],[ pack [0x1ffffffffffffffffffffffff],
pack [0x0],
pack [0x1ffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x468b1489628d1628d23458a44b1468b14691a2c0108149489628d1628d2345a92a912c51a2c51a468b0056258e3458e348d562552a4ca5529354b4b4b496ad3d3baa912c51a2c51a468b12a45458d628d28b1ac51a2c51ac68b14a95aa9522a2c6b1469458d628d1628d6345aa54ab12c71a2c71a46ab56a5489628d1628d234589556258e3458e348d5641ab5ca556258e3458e348d56ab12c71a2c71a46ab20da8dadad255ada5a5a5a6ad3d2eaa448a8b12c51a516258a3458a348d162152a44b1468b14691a2c5a952258a3458a348d16255489628d1628d2345802ad32054956b6b6b6969ab4f4baa44b1468b14691a2c52258a3458a348d1600a40b4b4,0x158e348d56c51a468b56258e3458e348d56a914491225489628d1628d23458b4a44b1468b14691a2c52258a3458a348d162912c51a2c51a],
pack [0x54edddab2ba9f2ba9aa76eed595d4f95d4d53b6a75a75bdab2ba9f2ba9aa76ab7bb565753e575354eda9f2acaaa7caaa6a99aadd6add92f6b7d5b5b5b5b5ab7b057bb565753e575354edde6d4dcab2ba9db95657536575354edd3ab56eb72a66579554eccaf2aa9b2aa9ea66ead5bb565753e575354edd5adcab2aa9f2aa9aa66ab776acaea7caea6a9db53eadda4f6acaea7caea6a9dbbb565753e575354eda9ce9d6d6d6f56d6d6d6d6fab7b147adca9995e5553b32bcaaa6caaa7a99bab56ed595d4f95d4d53b756b72acaaa7caaa6a99aadddab2ba9f2ba9aa76d4fab76935bd5b5b5b5b5beadec51ed595d4f95d4d53b776acaea7caea6a9db539d3adad,0x1caea7a9dad553d4cd76acaea7caea6a9dbbb556f5b3ddab2ba9f2ba9aa76eaded595d4f95d4d53b776acaea7caea6a9dbbb565753e5753],
pack [0xa9305354955209552549829aa4aa904aa92a4c1cbe6ba3354955209552549834626a92aa412aa4a93072cd5255482554952613118d1a3e47471a3a3a3a38307055226a92aa412aa4a930599aa32549552064a92aa492aa4a9305a346088c95112a4a290225494524945254882f1a26a92aa412aa4a930583125494520945254884c44d525548255495260e58c1a2c4d525548255495260a6a92aa412aa4a93072e9ae0e0e8c60e0e0e0e0e30705422325444a928a4089525149251495220bc689aa4aa904aa92a4c160c4952514825149522131135495520955254983963068b1a3183838383838c1c1509aa4aa904aa92a4c14d525548255495260e5d35c1c1,0x1255485260aaa429304d525548255495260a6aab0acc935495520955254982c19aa4aa904aa92a4c14d525548255495260a6a92aa412aa4],
pack [0x7fde9efbfeffbfeffbfef4f7dff7fdff7fdff7b6d84dc1efbfeffbfeffbfef3823df7fdff7fdff7fdedb7beffbfeffbfeffbda110e080143811c1c1c1c1e3c142aa3df7fdff7fdff7fde9777deffbfeffbdff7fdff7fdff7fde9c38788fbfefffdffffdfffbffffbffffbfff4c1c3df7fdff7fdff7fde9e21ffbffffbffffbfff6847beffbfeffbfeffbdb68f08137beffbfeffbfeffbd3df7fdff7fdff7fdedb7137878704787878787823c142ba3effbfff7ffff7ffeffffeffffefffd3070f7dff7fdff7fdff7a7887feffffeffffefffda11efbfeffbfeffbfef6da3c204dc11e1e1e1e1e08f050aef7dff7fdff7fdff7a7beffbfeffbfeffbdb6e26f0f0,0x1ffbfeffbcfdff7fde7beffbfeffbfeffbd3df7ddf771efbfeffbfeffbfef4f0f7dff7fdff7fdff7a7beffbfeffbfeffbd3df7fdff7fdff]]; let ends := pivots (width 2489) 15 baseCode; let startsPilot := (width 2489) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2489 startsPilot (fun x => ([ pack [0x80020871610239ff0811fe7],
pack [0x8167eff1e5a739f12d39f07],
pack [0x8161f0f0ed303efe2c3c3e3],
pack [0x83463f79c5871d1f6987de7],
pack [0x365d788cdb71fee6dbfee3],
pack [0x340b7888c1006006086000],
pack [0x8367fff9edb73fff6dbffe7],
pack [0x227480928b5220145aa004],
pack [0x8200000010000000],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 2489) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x20540000995000000d00a8000000000130000000c0a80000000060d00a8000000000180a80000000010144000000040440000000c00008000000000009f7341620000001dc6000000000002798000000000000036abbaf7a1afdf5ddde954180a8800000006188100a8800000000000000023b855400c098400000000000000010e280c200000003a00c098000000000036001800000000b5756018400000000001308000000000009fbf773d7d0d7f7d7fbf7f8aa8018130800000000000000021c5018400000007401813000000000006c0030000000016ae73d0d7f7d7d7fbf7fd6018400000000001308000000000009fbf7]; let hi := pack [0x132800004620dc00e2cd10736e00002acaa00002351042e150058e28110606e00002c601041700002cc0820e0000b3080180005e38130604c00003bf9600c8081078000003980c10000000d80334c1980000002014044000600000200128be6010013000039c74c891479b03300010040958c43a8bc426460c4c4ce700009801630943200980001c5e626003000098002016824200000034808906420780001cd8088604c00003bf560000800003000020000007517884c8c189899ce00013002c612864013000038bcc4c00600013000402d04840000006901800300000020000000906420780001cd8088604c00003bf560000]; let ij := (mergePlanes (inflate 1950 401 (minus lo hi) [ pack [0x3ee0373878e1f81f71c6f0000036000c0c079ce003b7dc6381db8f6f0000030301e738c0edc71ede00000edf7],
pack [0x1fffffffffffc01fc0c7871e07e00e380fffffc0fff1f1f8631ffc00039c7e007080fffffc7c7e18c73f0038e101fffff0000],
pack [0x0],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1c61f0e189bc51fa8c7870c07c28c350061e0ad01ea6b38631fbc68a3187c346050a8807a9ace18c63e1a30c0a1517ef1a28],
pack [0x1c61f061889c51828c1820c07c28c05006060ad01ea6a386201bc68a0187c346050a8807a9a8e18803e1a30c0a15106f1a28],
pack [0x1c61f061889c51828c1820c07c28c05006060ad07ea6af86201bc68a0187c346050aa81fa9abe18803e1a30c0a15506f1a28],
pack [0x1e39e0f9e7763ae7d7387df3f83d73faff9e1f52f81595079dfe43975fe783cb9faf557e056541e77fc1e5cf3f5eaaf90e5d7]]) (inflate 1950 466 (minus hi lo) [ pack [0x3ff6ffff6fc6261fd96f4deb7b7e73fffecce1fe3c35075703bcf2bc1fffff3ffffadbfc01e6fbdff3f9d7c7c3f93f9ffadbfc01c2f9bdfc0f9c7],
pack [0x38000f3e0039d0e02600a0140001ff80000012000218b800cdff3ebff83fcf35fc0001000224000033e010283fcf35fc00010002240400033e010],
pack [0x67600c16080260419604c0b07007380004c0c01c20e40d003bcf2bc1003f9ff9c07d5c3fe196fd80ce6283003f9ff9c07d5c3fe1966fd80ce628],
pack [0x0],
pack [0xc0000c800000000000000000000000016c81c23a7b02c00000037740000003fd0f0c03dbd007c019c7b04000000009050c02d95f000c00000],
pack [0x3e7fcffffe3dffff3ffeffdff7f9ffe75f7e9f7ffdc7c4fd3ffffffc8f7ffffffffefacffde6bbfff3f9d7cf7ffffffffefacffde6b9bfff3f9d7],
pack [0xc01c00278000000000000c000000008003c00c01000c0000080c000000008003c00c011000c00000],
pack [0x3fff3ffff1fbffe4fff1fe3f8b87ff98a1ff729e3fed837a3ffffffc983ffffffc03f5c3fe3d6ff83fe638383ffffffc03f5c3fe3d66ff83fe638]])); let yx := (inflate 1950 466 (minus hi lo) [ pack [0x900009038c9e0009012008480000001330c01c1c240a83024017c103140007c0524039c1904200c0628103140007c0524039c19024200c0628],
pack [0x2080000000000000000000000000000020000000000002000000000000000020004000000000],
pack [0x900009038c9e0009012008480000001330c01c1c240a83024017c103140007c0524039c1904200c0628103140007c0524039c19024200c0628],
pack [0x2080000000000000000000000000000020000000000002000000000000000020004000000000],
pack [0x3e760fff600136043f60ec1f0301ff80017e121e3dc580500fdbfe80880c06d4000020c3fc242bf833e010080c06d4000020c3fc2420bf833e010],
pack [0x1bf6f7cf6fc6261fd96f4deb7f7e007ffecdede7cc367fd7c000000367c0000003fd2e3f9ddbd427cc1fefd7c0000003fd2e3f9ddbdb427cc1fef],
pack [0x3a760fff600136043f60ec1f0301ff80004c121e3c05805000580e80883d46d47c002003fc24002033e010083d46d47c002003fc240002033e010],
pack [0x589f0009ffec9fbc09f13e0fcfe007fffb3ede1c3fa7faff024017f77c2b92b83ffdffc03dbffdfcc1feff7c2b92b83ffdffc03dbfffdfcc1fef]]); Veto.mk 1950 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 1083 3 144 4 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x1],
pack [0x5],
pack [0x4],
pack [0x7],
pack [0x0],
pack [0xc],
pack [0x0],
pack [0x4],
pack [0xc],
pack [0x0]] [ pack [0x7f8223f08fff234489ff8089fe445157ffc234489ffe224915ffc52009ffea5027fff01000019ff454001fff0104895fff8082204fb3647ffaa44003ffcc21900000033ffc0002084081b3ff102811fff4412800fbffc84b0205ff40140afff804200061ac3ffe0001042040d9ff881408fffa2094007dffe42581026c8ffd00502bffe01080018],
pack [0x82200a9c00e7c58800c0880044d9c000767c588001226d9c0045204800ea5028001f1c8300001cd4d10001d956e9c000d8e638400001200aa44914001d639541208080008402aad1a38803312892000c712d9800002e4fdaa00048bd5a0004043ecc0200200042015568d1c40198944900063896cc00001727ed5080080122f568001010fb300]] [ pack [0x8044022080002054a4047002218160044301],
pack [0x4000000000080000080]]); let marked := pack [0x200000000000000000000000000000000000000000000000080000000000000000000]; Trim.mk 1083 [caps.take 5,caps.drop 5] (inflate 1083 635 (pack [0xfddc0f7000dcfb7600ff7601bbaea8007dcfb76001ddf6ea003adff60015afd8001feffffe600babffe001feff7ea000ff7fdfb04c9ba0055bbffc0037de7ffffffcc003ffffffbf7e4c00efd7ee000fbedfff040037b5fffa00bfebf50007fbffff9e53c001ffffffdfbf260077ebf70007df6fff82001bdafffd937002ffafd4001feffffe7]) [ pack [0x3fffefdf67ff3fad7fdf67f95bfda8f547fffdf9ff910fffcb6fffdff7f9ff910ffffdecf643fffd555d77ffdd1fff000ffc0007fcbbfff0000207fffaaabaefffba3ffe001ff800081ff2efffc0000],
pack [0x7f6fffffffffffffffffffffffb7effffffffffffffffffffffffffff7f9fffffffffffff647ffffffffffdfffffffffffffffff7fffffffffffffffffffffffbffffffffffffffffffdfffffffffff],
pack [0x7fffffffffffffffffffffffffffffcfc7ffffffffff1ffffffffffffffbf9ff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fe3ffffffffffff7ff8ffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff1fffffffffffffe3fffffffffdfffffffffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fbffe7f9fffffffefffffffffffff7fffffffdffeff7ffcff3fffffffdfffffffff7ffffdffffffff],
pack [0x7ff6fb7efbffff76ab7efff7edefdf4ef0187e1e1beff03c3c30f87c3a07d9ffe95dabfbfdfff7bbefe79898f3d7fefffafbfbfe63c6fbcffffdffef77dfcf3131e7affdfff5f7f7f7f98f1bef3ffff],
pack [0x776fffffffdbffffffffffffff36effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1adb67dffdffd2addfdff9295bffffffffffffffeddbb98b4b6bbfdffdffffdbbffffffffff7fffffffffdddfbf7bf7ff228dbbf776dfffffffffffffffffffbbbf7ef7effe451b77ffdddb7fffffff],
pack [0x7ffad92adab6ffffa92adffffffffffffab5ab77fffffffffffd55aaeffffffff94d2a9b4dbe4a55555d77ffffea55b77fffffffffff56b56efffc94aaaabaefffffd4ab6efffffffffffffd5ad5bbf],
pack [0x2dbdb695b96deddb9695badab6db77bbb96b96efd26efad5d5db2b95dffe266ef4b296773bfd39ecb2baef672ee52b6efd556ef99cbb2d72ddfffa73d96575dece5dca56ddfaaaddffe672ecb5cb77f],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1083 2 (marked) [ pack [0x3],
pack [0x3],
pack [0x3],
pack [0x0]]),(inflate 1083 2 (marked) [ pack [0x3],
pack [0x0],
pack [0x3],
pack [0x0]])] (inflate 1083 2 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x3],
pack [0x3]]))),
(let baseCode := [ pack [0x911dc769dabd1b6fb1db28986b0b62d8040db63b616d2123ec4c50b4c1b14691a2c900b154d53373145d94bb11524223b096c16d48892447616c255c769dabd112d92aca261ac9565b6c75642456859ec4c502d306628d234590262a9aa669489628d1628d234582c00100ad488924477041a17b21627556294bb820d0bb0004029a2257114749313233338a4728c4a895315318cb6d4eb9c9222692236b031424306b6d4eb9c9222692236b031424306aa63194484134805a40281554e2e9ca75ca5d394eb954eb94e5d4151ca39552a729c72c73a265ce491134911ac5592bda9d58ab1565130d61560a582976af52468a02aa8d1997269009989426e25526,0xa631be527f293d1eba7174ed3ae52e9da75caa75cb72ea4b8ed1dabd5b96e3b679f333e734a9be599f62ac95ed4eac558ab28986b4bb55ad56bb57ad23551355c68cebb3ca4ecedb33712a935a9112488ee08342ec00100b60244a888108760008053444ac96c2d84beda9db0b6a4449223aa9c5d394eb94ba729d72a9d729cbaaaa39472aa54e538e5cf6d4ebd898a16983582d82ae557228913468a1192249a24d0d0302a490502cc11409c6248890488ee228eaa7174e53ae52e9ca75caa75ca72eaac491a291a295489628d1628d2345ca744cbd898a169836b031424306b6d4ead4ca130e5a994261ca0958a348d1642a45124489205029826609b52224,0x2956c89a68d34bc0d1e9a45d1f39558a718922241223ba9e7ae9c5d3b4eb94ba769d72a9d72dcbabb1a46aa46aa5d6258e3458e348d5769f333f726a8de62fae0d5198c5edbd3bb7368dc7b6e6d1b8f6c6d638d2355b9eb14691a2da3d1e6099826d4889244771da76af46dbec76ca261ac2d8b601036d8ed85b4848fb13142d306c51a468b2402c55354cdcc517652ec4549088ec25b05b52224911da5b99771da76af444b64ab28986b25596db9ddd8b3da96fb93549bcc5d8a348d1651daab6ad9ed6258e3458e348d564b820d0bba9e7b59a9d3dddc723b46a754ad8ad8d6db7a77ce69537cb33f5c1aa3318bdb7a77ce69537cb33f5c1aa3318bd5b1ada,0x8a348d166aadab67e6adbb2b76a9cd45dd2da96e368d62ed625a5ae368d62ef6a7e7f756adced1bbda9f9fb5896969d592a66264aa9c5d394eb94ba729d72a9d729cbaab12468a468a552258a3458a348d1729d132e724889a488dac0c5090c1ac0206db53ab53284c396a6509872825628d23459468546a451244892e96aa7174e53ae52e9ca75caa75ca72eaaa8e51caa95394e39739d132e724889a488d74b6a5e7cccdd2dc6d1ac5da2da2aed5ed2551ac68a2aaea8d19d96a373da696d577157275c1aa3318bba5b0b612fb6a76c2da9112488eba7174ed3ae52e9da75caa75cb72eaeb8ed1dabd5b96e3b77dbd3bf726a8de62f68b68bb955c8e244d5a,0x69836b031424306b0081bb57d1ca1b39b5b9c9222692236b031424306a0958a348d1651a151a9144912248140b70a898769562ac95ce4cac558ab89549aaa7174e53ae52e9ca75caa75ca72ea0a8e51caa95394e3963db53af626285a60d6052c14b955b12345026449a268e4e986761526ca261b3338a4728c4a895315318ca744cbd898a169836b031424306b0081a744cbd898a169836b031424306aa6319d30dd30d46a24209316e3b4ed5e8896c95712a93592a62d82d8954e0cac848ad0b39c92209a488c8c3314691a2cc55354cd2912c51a2c51a468b05cb72dd4f3dc769dabd1b6f319b89549a7499d26e368d62e9e99b4b6d8b3e734a9be599db2d,0xaa7174e53ae52e9ca75caa75ca72eaaa8e51caa95394e3973db53aaa9c5d394eb94ba729d72a9d729cbaab12468a468a552258a3458a348d173d898a169836758a348d1651a1c51a468ba451244893b0a9369759375895d65130ee25527ac4ad85aa9c5d394eb94ba729d72a9d729cbaaaa39472aa54e538e5caa9c5d394eb94ba729d72a9d729cbaab12468a468a552258a3458a348d1735912ad606284860d9d628d234590e28d2345d22892244902cc4a137114765130f5b379a99e6a66c0206ed5f47286ce6d6f626285a60dac0c5090c1b385468605d8251483b88a3aa9c5d394eb94ba729d72a9d729cbaab12468a468a552258a3458a348d173d898a1,0xd3ae53975a63b96cb796ea79ef2de5cf3b2d96da9de72675895b628a61e70e28d2345e6a26f2e9ca75caa75ca72eb652a9c72f9c99d628861da5b6f4efdbd3bd706a8cc62f6e4d51bcc5f3ac71a46ab79f0e28d2345d1f3ab65372ab374e394e556106c5b2d85b0b60103616186d2eb12bcd12ca4ec2db6a75ce491134911b5912ab626285a60d9d1a1c51a468ba45124489205984a09b4bcc93a729d72a9d729cbad94aa71cbe72679c4aa4f9c99b28987616],
pack [0x8c8c820c82285acd65beb4b6be2fcbf2a4cd64b7c5f80913596a68a6b2f554f5335b34f144b12276943f547eaa105191e45f95fb65416323cdfb57c820c8228508f2bfad2dafa5fd7acb6fd32afc3735b6b6e6badbeaa9ea66b77ea8d6345bdab2ba9f2ba9aa76d7a9d35afb65416323d4e9ad7e74d42516a729ea74d6bea74d6bb66afcebbb3a6eaee8caaf55f5b97bb3ef3eb77acbadeb6d9d4fd5d5c6cada62adbacbadeb6d9d4fd5d5c6cada62adbe7deefddff7febeff5f7bbf324624992093c4932412524126491eafb7d6f9be7ddf6df5d6f56f5b6cea7eaeaf97f2beb35bf2fe5fd696d7cdfceff3bf20ca1b54ed66a3a9d15a4fd7dfb7375fb51cd3,0xeffbff5f7fafbddf9923124c9049e2499209292093248f57dbeb7cdf3eefb6faeb7ab7adb6753f5757cbf95f59adf97f2feb4b6be6fe77f9df90650daa76b351d4e8ad27ebefdb9bafda8e69f6ca82c647a9d35afa9d35afce9a84a2d4e53d4e9ad76cd5fa5f8bf22f5935be2fdb2a0b191e648c4932412789264824a4824c923d5f6fadf37cfbbedbebacbadeb6d6d35d6df2bf2be41952ba99274cd45b2a693b49a73377a69d757dac56a78ca6541146479d7779923124c9049e2499209292093248f556d53b553b1bdab2ba9f2ba9aa76badeadeb6d6d35d6dc6cada62adbacbadfae7d35d5f5cfa6babfffcaea7a9dbffed55bd6cfeef77b0aec2bed9505,0x3516ca9a4ed269ccdde9a75d5f6b15a9e32995045191e75dde648c4932412789264824a4824c923d55b54ed54ec6f6acaea7caea6a9daeb7ab7adb5b4d75b71b2b698ab6eb2eb7eb9f4d757d73e9aeaffff2ba9ea76fffb556f5b3fbbddec2bb0afb654163232083208a16b3596fad2daf8bf2fca933592df17e0244d65a9a29acbd553d4cd6cd3c512c489da50fd51faa8414647917e57ed95058c8f37ed5f2083208a1423cafeb4b6be97f5eb2dbf4cabf0dcd6dadb9aeb6faaa7a99addfaa358d16f6acaea7caea6a9db5ea74d6be75dd9d3757746557aafadcbdd9f79f5bbd65d6f5b6cea7eaeae3656d3156dd65d6f5b6cea7eaeae3656d3156df3ef77e,0xaaa7a99ae2896244ed287ea8fd5244b2f2bf15f96b44d97a9d35af96b44d97a9d35afdbb32c66cdea74d6bea74d6bb33579cdd5fe648c4932412789264824a4824c923d55b54ed54ec6f6acaea7caea6a9daeb7ab7adb6753f57571b2b698ab6fb72eeb2eb7eb9f4d757d73e9aeaffff2ba9ea76fbbffbbed55bd6cff95f9923124c9049e2499209292093248f57dbeb7cdf3eefb6faeb7ab7adb6753f5757c2fc57ad62df0bf2d689b2f1bf1be41949b475354ed1a8a3a9d115bddccd34ebabeccd0de3254d10565e97e2fc8bd64d6f8bf6ca82c6479923124c9049e2499209292093248f57dbeb7cdf3eefb6faeb2eb7adb5b4d75b7cafcaf90654aea649d3,0x5d6dc6cada62adbedcbb90657b7d39ef2eeb6d9d4fd5d5c6cada62adbfffcaea7a9dbeeffeefb556f5b3fbbddfdf19aebd5fcbfa5f5b2df97f2fed4734f9923124c9049e2499209292093248f57dbeb7cdf3eefb6faeb2eb7adb5b4d75b7d77f9df906515b276b4ed4d3b4d49dd7bedb4dfad2dae8caaf55f5b97bb3ef3eb77adeadeb6d6d35d6dc6cada62adbedcbbadeadeb6d6d35d6dc6cada62adbe7deefbaf7baf7bbeeffbf65e41064114284795fda8e69f2becbf5bf35f5b6dfa655f86e6b6d9dd3f5757ebdf554f5335d51ac68b7b565753e575354edaf2fcbf2a4cc820c82285acd65bed4734ec2bb0af96b44d96b45be2fc0489ada6541b46476d7,0x9923124c9049e2499209292093248f57dbeb7cdf3eefb6faeb2eb7e648c4932412789264824a4824c923d55b54ed54ec6f6acaea7caea6a9daeb6d6d35d6ddbcaea7a9dbeeedd553d4cded55bd6cff6da6fd5e32ae31538d696d7b51cd318a9f37e648c4932412789264824a4824c923d5f6fadf37cfbbedbebe648c4932412789264824a4824c923d55b54ed54ec6f6acaea7caea6a9dae30aa78d95b4c55b76f2ba9ea76f6eaa9ea66f6aadeb67f77db9bafcebbbd696d632aeb25bac96fb72ee4195edf4e7bcbbadb5b4d75b71b2b698ab6edffbbb6efb7cb336de75dde648c4932412789264824a4824c923d55b54ed54ec6f6acaea7caea6a9daeb6d6d3,0xc9049924755de5fafd5f9d777abf57b7febf5eb35bad96e3153ad34b5adb6eaa9ea66edb5fabe489209392092248eb6b3b7db6b65b8d3495af37acbadeb2eb78d95b4c55b75b6b69aeb6ede5753d4edf776eaa9ea66ddf6f376f24cebf24126491d57797ebf37e6fdb977cdffb7abc62a759a8e9a79bd65d6f5b6cea7eaeae30aa7adb5b4d75b76eeedd553d4cded55bd6cfeefb79bb7eaf5a579224824e48248923adacedf6dad96eb6a39a6b65beb4b6bcdf],
pack [0x40477db36dc6841608084141084110410a2608011026428980908241082aa90a4c28822aa90a4c28210822100081080882022020100410111822c0f7db36dc68e5440210504210100c12031a59b360f829182d2431555214985cd5d561599735495520955254983a2486c66010041011124363302041213261188921b198921b19c6e1304289a684097eac54a8401246488088421c1200741648592c4cf0b460db431c1200741648592c4cf0b460db4319100433242a6965b4b2de6cedb99b76db6c336edb6dadb6dbb661c24100222910041042e84c13a0b242c9626620440304004408810828211831a14685db31aca930ad55522661f52cb54562c2082208,0x921534b2da596f3676dccdbb6db619b76db6d6db6ddb30e12080111488020821742609d0592164b13310220182002204408414108c18d0a342ed98d6549856aaa91330fa965aa2b16104110440200820222486c662486c66040824264c23112436338dc26202204101820008810080208089db7336edb6d866ddb6db5b6db76cc3848200445220082085c120070523069218c604607be6895526499104c695b245926389cddb233cda24c260f149004aa0220851276dccdbb6db619b76db6d6db6ddb30e2b2a4c0a4c6235495520955254985d098270523069218f0b460db431c1200649106c32c9220d865913255485260e59aaac2b3279bcdc213084804010,0x4131a56c916498e27376c8cf368930983c524012a808821449db7336edb6d866ddb6db5b6db76cc38aca930293188d525548255495261742609c148c1a4863c2d1836d0c70480192441b0cb24883619644c955214983966aab0acc9e6f37084c212010041011df6cdb71a105820210504210441042898200440990a260242090420aaa42930a208aaa42930a084208840020420220808808040104044608b03df6cdb71a3951008414108404030480c6966cd83e0a460b490c55548526173575585665cd525548255495260e8921b1982144d34204bf562a54200923244044210e09003a0b242c9626785a306da18e09003a0b242c9626785a306da18c880219,0x554852615d56159950c7104620a49b0c44046022841b0622486c662841b0622486c66156649dc388921b198921b19c7f09d108119db7336edb6d866ddb6db5b6db76cc38aca930293188d525548255495261742609d0592164b133c2d1836d0c62a59b0480192441b0cb24883619644c95521498389cb899aaac2b32630276dccdbb6db619b76db6d6db6ddb30e12080111488020821742609d0592164b1331c1180d09824704508360c4704707b6616caaa4a930755555226661c4e26d919e6c1b8a8385a306da1888088104060800220402008202276dccdbb6db619b76db6d6db6ddb30e12080111488020821704801c148c1a4863181181ef9a255499264,0x9218f0b460db4318a966ed982410648048741648592c4cf0b460db431913255485260e272e266aab0acc9e6f360553619103102101a082220440820882276dccdbb6db619b76db6d6db6ddb30e12080111488020821704801c148c1a48631d0a342ef9acacc98559ab645933e9211416282105043eac54a8401246488088421d098270523069218f0b460db4318a966d098270523069218f0b460db4319100432423242389992153883bed9b6e3472a2010411044403104704603a1c2634b366c1f41648564b132d08aaa90a4c2baac2b32e6a92aa412aa4a930744110410a277db36dc6841688482088231c4c7122841b06343848c136966d0592164b131821,0x76dccdbb6db619b76db6d6db6ddb30e120801114880208217048019db7336edb6d866ddb6db5b6db76cc38aca930293188d52554825549526170523069218c1255485260e272aaa429309aaac2b3260b14110384038608e082822082209c3044609db7336edb6d866ddb6db5b6db76cc38482004452200820859db7336edb6d866ddb6db5b6db76cc38aca930293188d525548255495261786c11e168c1b6863049552149839555214984d55615993cda2b1610428908282384034504d14122a59bb6609041920121c148c1a4863c2d1836d0c60cb89cb9b02926a18821449db7336edb6d866ddb6db5b6db76cc38aca930293188d5255482554952617052306,0xb6db66d98000802011020851220440832804030400d04138608c0c14844195552149850082205b76db6c6db6ddb310804400434104e0c1684460c1200704801e168c1b6863829183490c6092aa429307139555214987368a62c1db3002dbed9b6e088a20804608c1152cd1832ca2070c11a241141230609003a0b242c9626786c11c148c1a486306272aaa429309aaac2b3279b453160881a1096ddb6db1b6db76cc420110010d041341044134104841411182],
pack [0xbbb7effbfef60b6780c8b83cd8810046c19787190826b065e37ff13fe77f7fdff7bf6d7f7fdff7a042c80190df66b7768d821823ef9aeeed0021207effbfef60b643062e0f3628300f0c3104041300de17ef40df8cfeffbfef720f6fbbeee5efbfeffbfeffbfef6e1b603123ef9aeeed0db01890dbbed8c99ce686d80c486d80c4811011b065c47b11b330fb7fb9ed9dbf7bf7bdaf0dc6387bb622f332785fbc0df8cf0dc6387bb622f332785fbc0df8cfef7b5edad4b7921bc90907dff7ffeffffefffdffffdffffdfffb6dbee7ddc6efbbefbb70b221c3ddb117999200c307c38cc0180317079b001000c003ffbdb77fdec1beffbbbdbef243008132364db5,0x6d6a5bc90de48483effbfff7ffff7ffeffffeffffefffdb6df73eee377ddf7ddb85910e1eed88bccc9006183e1c6600c018b83cd8008006001ffdedbbfef60df7fdddedf79218040991b26dac7df35ddda1b603121b603121b77db19339cd0db0189022021821046c1e1f8c8411f7cd7776fbfefffdffffdfffbffffbffffbfff6db7dcfbb8ddf77df76f0dc63c2fde06fc64104103f771feffbfeffe32dfedff6ff996520edf8920813219ce1fef9afddda360cbeffbfff7ffff7ffeffffeffffefffdb7ddff79ff7bcefbfeffbfeffbfef6e16443c2fde06fc6785fbc0df8cf0dc6266ee038b4cddc0716ea5ffbfeffbd50f7df77ddca412085021408fbe6b,0xf8cb7fb7fdbfe659483b7e248204c867387fbe6bf7768d832fbfefffdffffdfffbffffbffffbfff6df77fde7fdef3beffbfeffbfeffbdb85910f0bf781bf19e17ef037e33c371899bb80e2d337701c5ba97feffbfef543df7ddf7729048214085023ef9aeeedfbfeffbd82d9e0322e0f36204011b065e1c64209ac1978dffc4ff9dfdff7fdefdb5fdff7fde810b2006437d9addda3608608fbe6bbbb4008481fbfeffbd82d90c18b83cd8a0c03c30c410104c03785fbd037e33fbfeffbdc83dbeefbb97beffbfeffbfeffbdb86d80c48d832e23d88d9987dbfdcf6cedfbdfbded786e31c3ddb1179993c2fde06fc6786e31c3ddb1179993c2fde06fc67f7bdaf,0xfbfeffbdf6fbbeee40009001211b00e3430418217b80f1a1b6031217b80f1a1b603120a19b0038686d80c486d80c480080e0f622fbfefffdffffdfffbffffbffffbfff6df77fde7fdef3beffbfeffbfeffbdb85910e1eed88bccc9e17ef037e3214043c371899bb80e2d337701c5ba97feffbfef564a164f7df77ddca083effbfff7ffff7ffeffffeffffefffdb6df73eee377ddf7ddb85910e1eed88bccc9001060e164440042f701e34004003ff79b77dff7fde06fbeffbbbbcb25976fc4905000573c2fde06fc68608411b0787e321047df35dddbeffbfff7ffff7ffeffffeffffefffdb6df73eee377ddf7ddbc3718f0bf781bf19041040fddc7fbfeffbf,0x6fc6785fbc0df8c85010ffde5bee0b7db7387bb622f332785fbc0df8cea5ffbfeffbd5928593df7ddf7729048218a01c5081006283c344600c018d936d7effbfff7ffff7ffeffffeffffefffdb6df73eee377ddf7ddbc3718f0bf781bf190006001fddcdf77ef6237dbf6fcb7efccd001722e0f37330fb7fb9ed9dbf7bf7bdae16443c2fde06fc6785fbc0df8c85010e16443c2fde06fc6785fbc0df8cfef7b5df99df9964f6d6a5003f7fdff7b05b21831b26dac306004004181c204208082601b87bb688bccc9be67f7fdff7bedf77ddcbdf7fdff7fdff7fdedc010046c197effbfef60b670088d936d6000800217b80f1b840880131010e1eed88bcccb79b,0xeffbfff7ffff7ffeffffeffffefffdb6df73eee377ddf7ddbc3718fbfefffdffffdfffbffffbffffbfff6df77fde7fdef3beffbfeffbfeffbdbc2fde06fc675ffbfeffbd5928fdff7fdef7df77ddca800b9083c313c38cf17079a364db5e1c6400fbfefffdffffdfffbffffbffffbfff6db7dcfbb8ddf77df76fbfefffdffffdfffbffffbffffbfff6df77fde7fdef3beffbfeffbfeffbdbc3718f0bf781bf19d7feffbfef547effbfef7befbbeee5208040991b06517079bc3138688e1a2214043ff796fb82df6dcf0bf781bf19e17ef037e33aa164a241446c05c68d832fbfefffdffffdfffbffffbffffbfff6df77fde7fdef3beffbfeffbfeffbdbc2fde0,0xfffff7ffe63688201082360ca10420ea880403c38ce1a23c38cf1783f37547effbfef40172107feffffeffffefffdb739befbb8688f1783f3400f0dc63c3718f0bf781bf19e17ef037e33affdff7fdeac947effbfef482018139ffbc13ff7fdff7905200804008010a0210028a21078719c3b27b6a00786e31c3ddb1179993c3718f0bf781bf19d5928fdff7fdef7df77ddca4100c09c841c281ffbffffbffffbfff6dce6fbeee1a2386c9b6b86888b83cd003]]; let ends := pivots (width 13720) 15 baseCode; let startsPilot := (width 13720) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 13720 startsPilot (fun x => ([ pack [0x1683f147ead9203512ecc933c73d0380699d80a58002c1b511f0013c359ef07c30df84a67a55a11ff86967bc1f0c37e1299e9595a11ff8],
pack [0x2ffeb7f967dbff3df532ecc93fdf3fbb6e7ffffeb2238ff3fff5c823fdf59ff2f2bcfda8a6da3dbf1ffc0167fdbcaf3f6a29b6803dbf1ffc],
pack [0x7ffbb5da03f5fe3855230cc1cbdbbf3bc67f3fb81fe3a9a37ee7f3ac5eefd9fefebefbae373a7fff7fff7e27dfbf2e2fa37c3e9de7e7637e],
pack [0x3e9793f367fed92db5b3f4e9f7ffbfbbfd7ffffeede1b6f18bf7fbafbff81f7afcb09605f0fa67e7627eefd67ebfadb4c98dce97ffff7eff],
pack [0x77ed262b62bf2715c081f820dd3084903f16627e5ae33d5240064b8ec7cfc7bc920e3faf41c04edf772ffff1ef24838febd0701fcedf772f],
pack [0x7f09140a0005260dc0a11020cc288228ff1422084bc1b1e10ae632aec3ca410e8c020307513022406003969043a30080c1d44c0a62406003],
pack [0x7fffb7fb67ffff3df5b3fce9ffffbfbb7f7ffffef662bf32fff7cbafffffdffef2beecabd7ca7fff7ffffff7ffbcafbb2af5f29fffff7fff],
pack [0x66642221647e91102091fce9f27699939100ccc6fd821e52f511b901201240062e8e612bf7b0393808819090018ba3984afdec0a39380881],
pack [0x49e835482681261df5b210282cad22a8ea6bd1744d61b6b18f023baedb2d9ec84eb6daa6322a4a5e7557b367b213adb6a98c8a9e0a5e7557],
pack [0x101380920100482000000000000000801510220ab222090270d448012042401092082409c5c014810aa04890042482090271700194810aa0],
pack [0x20000000000000000000000000000000000400000000000000000040000000]][x]?).getD 0) (groupPaths 8 (width 13720) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x97fff8000310940101701f7bffffff87ff8600300900000000000000ab739fe00000255019cc000000001f7ff6befffb7c3f7ffffff87dffc5bf1bbfffd8804c2000004a80200000824f93e7ff038000009103af57de1fffebfaffffff7ffffff8604c0000000071800001ffffff7f83020005c70bfbeffed7feffffefffffffc38130000020408300001001009800000000003ffffffffffffffffffd07affe0dfb1a005f9df01e858000f7ffb67ffebfc3dffffffe1f7ffb67ffebfc3bffffffc340803c01590ac811258001c01800000000000000003f46c0007822000000effeeffffffc002debbd7fffbefffffffcf07fe7fff8f3cfe000dc010160f7ff,0xdfff6f87efffffff0fbff8b7e377fffb100984000009500400001049f27cffe0700000122075eafbc3fffd7f5fffffefffffff0c09800000000e3000003fffffeff0604000b8e17f7dffdaffdffffdfffffff870260000040810600002002013000000000007ffffff837ec68017e77c07a160003dffed9fffaff0f7ffffff87dffed9fffaff0efffffff0d0200f005642b204496000700600000000000000000fd1b0001e088000003bffbbffffff000b7aef5fffefbfffffff3c1ff9fffe3cf3f800370040583dfffffffffffffffffa0f5f91fd7eebffff098001c018000000000000000005a3600002088000006bb75d7dfff6f87fffaf052ebfffffff04,0x2900ebd5f7af4bd7ffafebfffffdffffffe181300000007c00000007ffffffffffffffffffffffffeffc49f3060003024000000000000033faa7780000127205530000000007dffd5bfffafe1fbffffffc3fffdffc5bf1bbfffd8402a2000008089300200007e1c00093018000000000000000005497000020240000035afaeb7fff5fc323faf7d7fffffffaf07ff5d7f5fff0ebaebf800031040510170577bffffff87f23fafdd7fffe130003803000000000000000000b46c0000411000000d76ebafbffedf0ffff5e0a5d7ffffffe092ffff0000621280202e03ef7ffffff0fff0c0060120000000000000156e73fc000004aa03398000000003effed7,0xfffc3100a8000009950000049800000000583dffdefa7a77fdeffbffcde07dff0dbe001dffffffe1f7ffffff862081170170ffe6000302c000000000000033faeff8000012720d770000000007efffffff0fdffffffe1fff3781f7fc36f80077ffffff87dffffffe18402a2000008411260040000104fff00b7adf5fffefbc38400960600000000000000000af3e0000a39000000effeeffffffc3ffffe7839fffffc49fff0006e0080b0bbff8413f2df046278000efff76efff6fc3dffffffe1fffefff6ddffedf877ffffff8623812d0968111000fc004000bb217f7dffd6ffaffdffffdfffffff870980000006600000014980000000000000021ffff8000,0x23ffffffc056bb56f5aeeadfefc4932a000007ce24c000000000002b01100035bd75ffbe3f6ffeefff75f7ffdbe1f7fffffe00402a00000204ca800000000000038008000188fffffff03faeeb5ff7e3f6b76adfffd7f0fbffdb77ffb7e00004ca8000024c000000100fe8e8712600000000000158088001adeba5eb877fd7bfc30000c03000000000000000055df00002274000003bffd900406000000000019fd77fc0000093906bb8000000007dffffffe188054000000132a000009300000002c2efe969aeeba6f383dfdff7e1800060140000000000000003e5b8000189600000040060180000000000019fd77fc0000093906bb8000000007dffefbfff,0x4980100006]; let hi := pack [0x6000048e40cc6a688e8fe080000000200058808e00803c0000000003548c00000000d8ac0603c0cc000060800901000482000000000482002a4024400027603200003fb10000003c71b06c1800e03000006480408821e0000000000000000000061300130007ff0c1c661e0000008060a0000018040410012000000000000000004c484c00d1be60b8c06fdac0243c09800007c0000000000000000002f850015204656ba06008e16278e30000088001401020000001e0000088001401040000003cb147c00ea015008e18600a3801800f60000000000140a1000004511c001f0000000000013fd200420000410000000200001800000c20180023f81e9f0800,0x20009040000000009040054804880004ec06400007f6200000078e360d83001c0600000c900811043c00000000000000000000c260026000ffe1838cc3c00000100c1400000300808200240000000000000000098909801a37cc17180dfb58048781300000f80000005481195ae8180238589e38c00002200050040800000078000022000500410000000f2c51f003a80540238618028e006003d80000000000502840000114470007c000000000004ff480108000104000000080000600000308060008fe07a7c2000000000000000005f0a06e0001100000c6320a3c019047a0c0000000037a509000151443200790488202000904000040c2d1400000000b,0x14c010220850b428000000000000000000187e04c1300001f67d80780000000000000000000000001003160c71e00c00200f0000000000cc05408000002d8d0220f033000018200284000500800000000200002002a4084400027a04400003a7a76c800000381a3e200c4018023c00080008301bab088000d8421800bc8504108000a010dc000820000000040c000a280a0000145100344484f3a282e8fa880000000400dc00022000018c64147803208f418000000006f4a120002a2886400f2091040400120800008185a28000000016c000091c8198d4d11d1fc1000000004000b1011c0100780000000006a91800000001b1580c0781980000c100120,0x20e81100000f4620dc01b44000001e2a7c200000000000000000030000200820180400000001000000000411a58a8f28e0011a00c00200f0000000000cc05000000002d0d0200f0370000180000000080000000010000c000080208060180000000200000000107a04400003a434ed100000078a3000ff48020800010434780060006007b00000000000b500000034008e000f00000000000200000100060000003400018011be0f4f440072ac0d008b9c078e30000081000902000000001000000001020012040000000041c00e5012804ee81e02e0000000c08082002900400000000000000000f2660980199e338c06b27c0d83c09800007de00003e00,0x8000000024a8440108011100102008c41b803801830004f80000001400a0c04042000001008000000000080020100000000113334400003c4a3106e00c7f000018742000022000000009000110000010084880200020040000040800481929ca3106e00ca2a80000e9f001120c180027c0000000a0050602021002044000000030d803000600f000000000018aa008000980218003c00004a0801060000000066028000000016868100781b80000800000001074088000074a8c41b803688000003d3d1000920110010440000000186c01800300780000000000c4184400044210c001f34080040e00000000066028000000016868100781b800008000000000,0x2644800008]; let ij := (mergePlanes (inflate 10279 4841 (minus lo hi) (lookup2 4841 7 401 5 [ pack [0x6d],
pack [0x5f],
pack [0x0],
pack [0x7f],
pack [0x7],
pack [0x41],
pack [0x1],
pack [0x7e]] [ pack [0x19],
pack [0x1a],
pack [0x0],
pack [0x1f],
pack [0x17],
pack [0x7],
pack [0xf],
pack [0x0]] [ pack [0xbfbb76827ffffc3fc410000010c08000060fe480ffffefff0e00842c47c60ad89898b5bf7dbf5eff6bf8c43fffff7d7b00820035b740000005baf7ad795b74000000375ef5af00086008000000004800200042603f8000007fe464040122042803fffff096100000961fc0f4581fff7f0e04100c800100607fd3dda823c03ec8233002eb7fd5fc48e5fc10fc07b5f44000803bf5efdafeedda09fffff0ff1040000043020000183f9203ffffbffc380210b11f182b626262d6fdf6fd7bfdafe310fffffff000009610961ffefaf60104006b6e8000000b75ef5af2b6e80000006ebdeb5e0010c010000000009000400084c07f000000ffc8c8080244085007ff,0xbdbbdfaf7ed7fe38004c96fd7ffeef70018a948aaffffffffbf5efdafc022643100d168268fffffffffbf5efdafc0062a522abfffffffefd7bf6bff000000010980fe0000400000000042004000ffc880488202485007ff000900aafa00000016ebdeb5e77faafa0000001baf7ad78010c3182f626248f85dbf7dbadffeaff88840000010c09040000c0fe600ffffefff0e00842c7ffffff800004b084b0b1effce8077e0bbdafa4000803bf5efdafc18ddbb053ffffffc200f45108064000803f4701fff781ff4f019b1b148ccd8cc00bf5efb5f03d1607ffdfc3810403200040181ff4f76a08f00fb208cc00badff57f12397f043f01ed7d1000200efd7bf6,0x1ffbc107ff4d1235ac59a439079a2474b3482245ffffa34b569ffffffffe380c1f001f26b52080413f9000a00dedde135e0d1c04003cd122001fffb60302209ffff48068b41347fffffffff1c0213beb5f7f837bb80d57efb201a2d04d1],
pack [0xbb75e98000003ffdf7ff8029113fffa60bd3deaf6f6db60e78000000091242200ab1800000000000000000001f7d7b3f8ebd75b74ed90dd0000000015b74ed90dd000000000fffff0fc0f3f86ffe43fd0080000011200000073f0f103b8f0118000000000f69e0000fe0f498003f7f0e0420016188a310005dffee7bf11ffe78343800000003efe6fc72bd1cb5f4b0c4518000000002edd7a6000000fff7dffe00a444fffe982f4f7abdbdb6d839e0000000244908802ac600000000000000000000000f69e00000000ffefaf67f1d7aeb6e9db21ba000000002b6e9db21ba000000001ffffe1f81e7f0dffc87fa01000000224000000e7e1e20771e023000,0x1e3877ffefbd6b74000effea948aaaf6f6db6000000003fffff3e12fff07ff35ededb6c000000003bffaa522aaadbfab7800000000ff0ffe002000000441f4763ddb371fb8ff800000e097ee007fe0250008aff3faafa71731dc0000000077faafa62e63b800000001fffc2224d088028025980000000000000003fff80251137dfffac0bd2feab6feade0e78000000000007b4f0000000031effcf097fc1fe5afa84b4078000000003bfddba7cc00001fc300f451100084b4078f4b0003f7c0017725ffdfdc1fffe0d1a0000000083d26000fdfc3810800586228c400177ffb9efc47ff9e0d0e00000000fbf9bf1caf472d7d2c311460000000,0x1fe7fff8016fa359f67dfc3fc79a46bafff5f2455b74dbffbfe7fef7fefe380e1fefe2ff3e45c7afbfa12fc1f000000000001c1f003cd23400157a7d73822095b747097ff83ff95ededb6cf1c3fffbf3ef7f240005cf57efbc25ffe0ffe],
pack [0x5cfffd41012c10003dd7568900154000361bda9daf6f7db68e07ffffc0840cb08ff3046bbe812b760548c4212c200200c000003ffff4010056fd7bf6bfffff4010055faf7ed7c0001f07c0f3786d9203c85c001fc055c1ff8001890912c8895400728b1ffff0000ffff00080180000000000000001080200000400024b91001248000355bfeaf8000000000000fffcb040508d7af76d73fff50404b04000f75d5a2400550000d86f6a76bdbdf6da381fffff021032c23fcc11aefa04add815231084b08b10000ffffffff00004018000007fffe80200adfaf7ed7ffffe80200abf5efdaf80003e0f81e6f0db240790b8003f80ab83ff00031212259112a800e5,0x56dd2bd7bb6b8000000000002b741500002000000af6f6db657af76d70000000000000000035ededb6cd7af76d700008000002adbfab795ebddb5c000000170007f01571f0763d9b361908d93ff00030912258492a800e5000000ffff9010085bf5efdaf800ffffa02010afd7bf6be000091032c23fe013046bbe816cb6144888400009001577d756bc1bda9dab6ffade8e07ffffc25845880007fffffff9000000000000007ffe8034038d7af76d70007ffe288096080000000000000048004080300000000001724204040111020000d7af7dae0200600000000000000004200800001000092e44004920000d56ffabe0000000000003fff2c1014235ebddb,0x1c3a77fe22a148522458000000000a042010015b7458202845f6f7b6c0000e1fe9c2000041030080200d00e2b6e9fdeff700000000000000157a0000800015b74109020024115ededb6c0000000000000001add002000008005100228]] [ pack [0x1297b51f40145294310b1450c42c218858b40382c2b0800b403802c29480fec294bc1862163a5294bfb0a52f0618858e94a52],
pack [0x13d4f40000000013d6b40fd3d6b7c1000003dad6b7f4f5adf0400000f6b5ad],
pack [0x3c1000003c00003f00000000000000000000000000000000000000000]])) (inflate 10279 1917 (minus hi lo) (lookup2 1917 15 221 22 [ pack [0x49db],
pack [0x90c],
pack [0x7a09],
pack [0x400],
pack [0xb7d],
pack [0x557f],
pack [0x10],
pack [0x7fad]] [ pack [0x217a0e],
pack [0x325060],
pack [0x9f370],
pack [0x40001],
pack [0x3f2d33],
pack [0x8bdd5],
pack [0x2508],
pack [0x275af7]] [ pack [0x180306266474fcd00562701ff406097e27e381f23a7ff33fee7f87cf004f07d89ff0010f807c61fe1f9e009e0fc4fffefd7f7d11f03f3c013ffff07efffffffff67ffeffff9fff79e3e02f3fe37fff3f6cf81f003f8000efffffff5c01833c4bf03f0f8017ff3fe0ffffffcf3fffcfafffffff00fffffee7c80412ce0000a001699bb61f5d584b100010a09fda0220092000004c7839ff418c1fc008c001870a000000000802000000828388042ffff0f001e5a726104b3e6182f005bfeeda7f77712cf8e042b27fff0bdced80000131e0e7fd06307f5c23fc061faf2ce1e7800da06801fe470a0e6017bfffc3f047d],
pack [0x18230602601474501de03c1ffc206d3e027cd1f00a3f3ff033c2d131ef03e1b808c82109e66315174263de07c3c046682eeed999b904c7bc07ddce19a335fffc6fb8934787ff7fe61c1fc1f7dcfe8cfff7f819e701fa781ffffc035c018313b45904e0f3c0e7ed1c35a392ffd9e679fa373f9f33df7ffeefc98412cf9860bc016ffbb69fdddc003e38000f0ff7c0df32400000dc0df9f34013009f003f4000f33879e0036ddb707f91c0039005ce20006d3df5e720707b380c268235a66ed87d75621043073c0dbf48e020000000037037e7cd004c0220dc0139e04b3b14187780370df80002306e1a5038803d84b79],
pack [0x182306266474f8901de27c1f3400093e266081f23a7e300c222285010049013898c80109806001161a02009603c4c66eb0269911b03404012255401123353bfcf04696a4848960090020280820008c3f6cf819000180000ffffffc5c01833c007034018014e52d00252393c026064184372361002048180101e12001fc741f129ffc0be0e0ef033f3e00ac07f7c0dff6c01ffff3ffffff4662e7bfc0ffb007e33879e003f03c007ffff2801801f1dff09ffe1bfc0184800190500c4a66702d8181ac0c441802801f48002312007fffcffffffd198b9ea30302c01c1be80000000240900001baca002000c77fc24fb82],
pack [0x18a000020000431f868025090000092802008040002000000002010000010120080801080060011002000006030040400026911180040000025540112021c4000000000000094b2000000000000008fff6f819000182001ffffc005c018313005004008000e5ed00252392c000064180372f810000481ae3c8192c00630d039e099802405048cc10c1df03f7da3a280920039fd00df9f3419f18c83f004ff81ec5061de005c17e00008e980e9027ffff912da5a72004800180100c48266009014121204000400e5f6808a024800e7f4037e7cd067c6320200106006b28000000001705c000020a0020009fffc244b69]] [ pack [0x74401747ec1761c7fe8003ffe6fff000083fd0ff0085fe87f8048],
pack [0x7c6bbc26880d6f000007e2bffe00400ffff69e405f002cf202f8019],
pack [0x646bcc36802d2f0001048003c058d00000312193a0ff880c9f07fd0],
pack [0x181430014fcc501e38031d403e184080003281830000080c1a00010],
pack [0x300000000000080000000000000000000092000400021000000001]]))); let yx := (inflate 10279 1917 (minus hi lo) (lookup2 1917 3 621 14 [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x7],
pack [0x5],
pack [0x6],
pack [0x1]] [ pack [0x3ad5],
pack [0x2640],
pack [0x1895],
pack [0x2640],
pack [0xd71],
pack [0x299],
pack [0x1010],
pack [0x2eef]] [ pack [0x1384000270460cfdc048267a0c8206d28261cf04230610ffc11e25530ef4be1a0980ae908666315115a61de97c304c0469eee51998934c3bd27ddce18a02100009ffe05e3037f5fef1c3fe9fffcfe004f89e010e7007a78179d43ffdc0e1c3fb42934e173d4c3291c1080013fffe0387e00107fffff3feffffe1ffffe638fe3ff6003f65f5f18ffd0c1fff3ffda3f20093fe39f0c7001fff99d1fc03fc00fff0ec7861ffc0fc3ff80000fffeffe2ffffff001e507f87ffff98e3f8ffd800fd97d7c63ff4307ffcfff68fc8024ff8e7c31c007ffe6747f00ff003ffc283b1e187ff03f0ffe00003fffbff8bfffffc0079],
pack [0x1ffdcf9ff9febc8b3e69fe6e0cbd997a9fe1cee4ff5e0000c00222d0010f91927f80fdff019808a10ba0021f2333fc0479002137786f40043e051019020210000904604a000094b29002038082000004f88e7f018c00787159d43feffffffef0026f4110c3cc0e9030000010927e0000600006fcc3e2f6bf2fe07f33e608663726003765f5f107bd00030f393da0720093fe39f0470018fb99d1fc008c001870a0280021c07c1f1800003e4696a27fff09001a507f81fccf982198dc9800dd97d7c41ef4000c3ce4f681c8024ff8e7c11c0063ee6747f002300061c28280a0008701f07c600000f91a5a89fffc240069]] [ pack [0x1f10003e0008008000200000803fc7ff022007f8007c414000000007d37b7f9733f8dbf63ca0e687f80001e002003ffff5f7c0000fcdedfe5ccfe36fd8f2839a1fe00007800801bffff5f7c0000f],
pack [0x1ffffffffffff7fffdfffff67ffc7ff020007f8007fbe3fffc0fa7fd00000000002064000000007f80001e00000000005f7c0000f00000000000819000000001fe00007800000000005f7c0000f],
pack [0x1e209cc07224221cc30730c007ffc000022007f800700000000002080000000000062600c15900000007fe001e677ffff00000000fc00000000018980305640000001ff800799dfffff00000000f],
pack [0x6000000803c200f3c8000007f002000061f8c4140002f05802000000000042000080024000004000002004000000000000000000000001080002000900000100000080040000000000000]])); Veto.mk 10279 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 3521 7 513 13 [ pack [0xe],
pack [0x39],
pack [0x4],
pack [0x7f],
pack [0x4],
pack [0x14],
pack [0x20],
pack [0x4],
pack [0x34],
pack [0x4]] [ pack [0x141d],
pack [0x1418],
pack [0x402],
pack [0x191f],
pack [0x20],
pack [0x116c],
pack [0x338],
pack [0x1120],
pack [0x1afd],
pack [0x1000]] [ pack [0x4d16c017a00693ab2fa0d1c04391005247b150034dc649b18377394e5f0809ef6d76b51ad9c13dbfff7ed7cf409d91f764480e07000003755db234cc7bd97efffa3dcf83ff7a000a000008d47b753376decbb7fedfd278fd61800330c26dcd6f6d4dae705fe7ffdfb5f2d00c80ef1760f0382006b98c537816ee7ce480d72555ea1ba081c80043d94a444e9fe41ed340030000010c867f9ccf973b2ed5f7b68fc9137fc10000046a3dba99bb6f65dbff6fe93c7eb0c001986136e6b7b6a6d7382ff3ffefdaf9680640778bb0781c10035cc629bc0b773e72406b92aaf50dd040e40021eca522274ff20f69a00180000086433fce67cb9d976afbdb47e489bfe0,0xdb95e140a0259800005db3dce3ffbf82a05a7066260686e3480fe007b8de4054228cd1ccb0a88c000000bb67b9c7ff7f0bc400001f5bb69d531cde21f9ffd1fd0000fffbb9b99900fe37ff8bb2abd004c48110dc290f27002d400000396c9f754d7b7883f7fb6fd400035e97fe5feaa00f97ffa8fd631f222de208e6200501828e238cd60013c0000f5f49b948e4cc03fafff4868810001ec2452059c12250381c2900000f93cb90f330ccecae7ff47f6f217fe9acfba0],
pack [0x4912000083fe93b000800400101000e412040ff34dd40400000038006fffffeb69742510c9fec0416d7ed7c740a08000000010003ffff9354db2104c39fe810ff23dce920e48000a7fffe85439341336cff4087eded27480210002ffffe8c86f494d2a7fa0186d5fb5f0d0100100002000001fe6b9a8080000007000ffd7260002000800020041001c912cefc416410000fffff9048264904c973fd02bf7b687a50000013ffff42a1c9a099b67fa043f6f693a401080017ffff46437a4a6953fd00c36afdaf868080080001000000ff35cd40400000038007feb930001000400010020800e489677e20b2080007ffffc82413248264b9fe815fbdb43d2800000,0x1fecb96c124800001fffe4db35cfe0fb6480458405040000001ffcfdfe3b8ec49022204000080c0002bfffc9b66b9fc1f6c9f4bffffeb59b69c531ccffe063f91cd3ffffffbb9b999ff01c75f89b2238002080100000910002a7d8fffffb96c9b344d3b3ffc08fb6a97ffff5e977a5deabff0286fa8bd621c2210000000000800035a13c4560013bfffff5f49b948e44ffc050d74068810082002442020002010400024fffff4924b9041304cff5187f47f4ea000002773a0],
pack [0xebb8000000020107af000400100000e4120400004047e9b0000000000f0808a12010040000fec041ffffffffddd80000000010000000000441200000001e810fffffdfa01ffe001e800000040004000480f4087ffffef807ff800730c22040050104003fa0187ffffffff76c0100000000000000880fd36000000000004200f5e0000800020001001c910ceff5d700000000000000000010001303d02bfffff5c803ffc14000000200020002407a043fffff7c03ffc00398611020028082001fd00c3ffffffffbb600800000000000004407e9b0000000000021007af0000400010000800e488677faeb80000000000000000008000981e815fffffae401ffe0,0x100f0496000000000412044020fff93a9ee001040000000480de000080f0274f5800000004000040000824088041fff2bd40000004824000000003e063fffff4000ca0a800801ff01c7fffffffdc0020800000000100004af50000000200010001100fc08fffffc000312024001083ff028ffffffffbe0010000000000800008ea007feee01c00005090088002007fc051ffffffff77003feee00200000004000010000001009800000000f5187ffffd7007ff8277fae]] [ pack [0x1bff01ff3ff067f408ff70008cfe801fed000250ffb0007df04040033bffd800000fb604240fdd00107ff9800007c4007df000fdd00107ff9800007c4007df000],
pack [0x80f060d40f020340800f042840680001d10505800709b87f0f235d4c8007a1f9d80f60e02f07d2082800f87e1b1333f07f41407d2082800f87e1b1333f07f414],
pack [0x40081808008080a12008c000101680012800025004c00060000680003e065000000c90005086280017c0c600000068006000086280017c0c6000000680060000],
pack [0x10001001000840080002048108000000410021c002200000400000c000008000000004000000000000000008003000000000000000000000008003000000000]]); let marked := pack [0x7080800000000000000000000000000000000000000000000000000000000000000000000000080000000020000000000000000000000000000000000000030c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000010000000000000000000000000000000000000018610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000,0x480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000]; Trim.mk 3521 [caps.take 5,caps.drop 5] [ pack [0x180100061407ffaf7f809e00701000fe5410000ffd45dbfe00783c50400001fffff00480047ffd0853fbf02024154d8380221b20000007ffffff0c02000664003fc03e61c801d4c000001ffffdb6fab6a87f2075f860437eb8008a00007fffff1f1c00a7bf42787efa95000bdaa7c2895680001ff80b801e06f078e080ff80a01d5fc235e07e8bff400003fbe3ce9a6bd0000007ffffe4b2dcb779fcc1ffc20fc010000e00000ffffedb7d5b543f903afc3021bf5c004500003fffff8f8e0053dfa13c3f7d4a8005ed53e144ab40000ffc05c00f03783c70407fc0500eafe11af03f45ffa00001fdf1e74d35e8000003fffff2596e5bbcfe60ffe107e0080007,0x1effcff185907c00001ffff55406d7830000dfb24b8840f00001ec01ff81640d1b12881e0c069a0140003fffeaa80daf06bb000001fffffdb60d8001db121fe000000fffe981801bfee350ffd24403f74970d81e080176200284000007ffffb3ce739907f40d5b0000003fffe7399ccb7fe80b5eea48811cca4c840f0400d000201600280001380000fffff98c06006fff2943d5c910000180141cad9d0238059002300000ffffffc348c020333303f80007bffee138c60],
pack [0xf877e147fc07ffebff72fef3fde677fffd7ef00ffde6dabffffffe7f400001ffffffffffff7bffbffe5effb7ffd3fffbfffb3eb3c00007ffffffbedf7bdfeeafc9dcf941cac9a1d180001f7ffffffffffeffffffbffffbfffff9ff000079fdefffffffffffffffdffffdff0eedfffffbffbfc01fffdff56a7efdfdeb80fffcfceb7ff617fd9ffffff37ed3ffeffff34bd3000007f7fffffffffffbfffffdffffdb3cffcec0000fbfffffffffff7fffffdffffdfffffcff80003cfef7ffffffffffffffeffffeff8776fffffdffdfe00fffeffab53f7efef5c07ffe7e75bffb0bfecffffff9bf69fff7fff9a5e9800003fbfffffffffffdfffffeffffed9e7fe7,0x1fbfdd593d8bfee0001ffffffe2ff9ba743febefdfbf5ffbf003de01ffedae629fffebff7c7fbf7500003ffffffc5ff374a2400001ffffffffffffe3fbbfe4ee70000ffffffffffefcf7ff557ef5655dfbf537ff7bb5ff7d5ae3000007ffffffffffff8ffffffffbc0003d7b7ffffeffdfbff7ebffdfafebffdf2bffb9daf6afe89efbfbc3fffc0000fdbdbfffffdffbf7fefd7ffbf71f65923fcbffbe7fef4fb57fb00000fffffffffffffeff77fcbbdc97ffffa5fffe3],
pack [0x9227fea5fc07ffefebfffdff5bbffaffd7f5e00fffeffbfffbfabff4d80001ffedffffd6efffff69ffffdffe3b17f3fff3bfbff7c00007fffdbffffebddff55ffe7f2e63ce7b5efd80001ffffffffffffefffd7ffffffbffffff8f00007fffffffffffffffffffffffffffefffffffffffffe01fffdff7f7f92bff3f80fffdfff7f2afff5bffffd9ffffdbffffffffffff000007fffffffffffffbffffffffffdbfffffec0000fff5ffffffb777ed77ffbf8f879d2feff80003ff5bffffeddfffbef3ffff3ffe773fffff9fdffdfe00fffe7fbfff9afbfaec07ffefe7ffffd9ef57fe5ffafebcdffff907ffda9000003fff5bffffffffdfbdeff9ff8ed8e3ff6,0x1fffdffdbffff9e0001ffffffe3efffb7fbffffffef7ffe5f003fe01fffdff6f84f77ffdbbfff5f140003ffffffc77fff6bb400001fffb7ffffdeee3ff73ff3fcc000fffffffffdfffffffffdfff3bfb7efcdfbfeffdff7d5ae7000007ffedfffff7bb8ffddffefd00003fffbffffffbfffbfffffbffe7dffbffe7dff7f6fd9faadeb85d1ffffc0000fff6ffffef77ffff79fffe7ffcee0180089fdfffcfdfdffdff300000ffffffffffd6feffab7fffe5f63bbeddffffd],
pack [0xfffffffffc07ffefffdfb75ffedfffffffbf500fffeffbff7edd7ffbd80001ffffffffffffffffffffffffffdfdfffffffffffffc00007ffffffffffffdfdfffffffff6ffffeff3d80001ffebffffff6eefdaefff7f1f0f3a5fdff00007feb7ffffdbbfff7de7fffe7ffcee7fffff3fbffbfc01fffcff7fff7df7fdd80fffdfcfffffb3deeffcbff5fd79bffff20fffb52000007ffeb7ffffffffbf7bdff3ff1db1c7fecc0000fffffffffffff7ffebffffffdffffffc780003ffffffffffffffffffffffffffff7fffffffffffff00fffeffbfbfed5ffdfc07ffefffbf957ffafffffecffffedffffffffffff800003fffffffffffffdffffffffffedffffff,0x1fffdffdbeffdfa0001ffffffe3dfffb7d89dfbfffc9ffbed003fe01fffcff6fdfffffe7dfffffcd40003ffffffc79fff6bb400001ffffffffffffe3f7fffffffc000ffffffffffffbdf7fffffffffffffdfffecdfffedb15ae7000007ffffffffffff8fffafffffc0003fffffffffffffffaffffffffffffdf7fff66ffffff9eadef3ffdffffc0000ffffffffffffffffffffffffffff7dffffffffffffffffffcfb00000fffffffffffffefffffffffff7fffffdfffff],
pack [0xfffefffffc07ffe7ebfffbffefffff9beffff00fffeffab9ffeffbbfd80001fffeffffffffffffffffffffffffdff7ffffffffffc00007ffffefffffffdeffffffefff6ffffffffd80001eff7fffb7ffdefaffff4fdff8f2e3fb7400007fffdfffefff5edffffffffd6affe7b7fbfff6ffffe01fbfdd757ffffff6f780fffd5ffe9dffeaffe876beffffdbfffcf1fff7bf000007ffffdfffebffe3efffaafff25bfffffec0000f7fbfffdbffef7d7fffa7effc7971fdba00003fffeffff7ffaf6ffffffffeb57ff3dbfdfffb7ffff00fdfeebabffffffb7bc07ffeafff4efff57ff43b5f7fffedfffe78fffbdf800003ffffeffff5fff1f7ffd57ff92dffffff,0x1fff5abdbf7ff7e0001ffffffe3ffefb7fbff47ffd7fbfdff003de01fbfddf6fdffdf7fbf7fffffd40003ffffffc7ffdf6bb400001ffffdfffffffe3fffffffffc000fbebffffffffffffffbbffffeeeffbffffbfffffffd5ae7000007fffeffffffff8fbfffe5ffc0003ffefffffffffeffffff37fffff777fffffdffffffffead8fbffdffffc0000ffff5fffffffffffffffefffffff7dffffff57fbffffffffffb00000fffffffffffffef7ffff4dbff67bbfddffbff],
pack [0xe7fcffb9fc07c3c480fae1fb0bbf7a0387e1e00fc3cda009cb87bbaed80001e3e03ffe7fe29f1f7bc8a71fd783ca32fc783defdfc00005b7edaffbfbfd0f1ddd8477880fff7e023d80001c3e07ff04ffc0b8ee81279df072a17f70000060e00fe1aff91fc7de8ac9c7ebefe625f87976fb7fe01faf9b77e3810f721580ff7ddfe2903dc80e8042081fc799703c300db73f000007c3e01ffd23ff82e7be083df01bdf7ffec0000e1f03ff827fe05c774093cef83950bfb80000307007f0d7fc8fe3ef4564e3f5f7f312fc3cbb7dbff00fd7cdbbf1c087b90ac07fbeeff1481ee4074021040fe3ccb81e1806db9f800003e1f00ffe91ffc173df041ef80defbfff,0x1ff8161c3e6d43e0001efaffe81de4707fbfc44bf8f1a58ff002fe01bffcff60c0f034a1fbfbf5f800003df5ffd03bc8e0a8400000b7db5fedeffe81d7774239ec000df6bf6ffed7c3deea531fdfb8087e1e14a1effeaddd5ae3000007cfe07ff13ff0073dd148eb800039f03fc0ff82f8fbf44a63faf7c041f2f250f3ff7fffaac0f3df9ff9fc0000f1f01ff33ff15f3f7aa94c7f5eff79edc1e843e1e38ffbffff8000004be5bffcb7ffde38eefc0e3bf010005dfdb9f],
pack [0xfffffffbfc07ffeffffffffffffefffffffff00fffeffbffffffffffd80001fffffffffffff8eef7ffddffffffdffffffffffdffc00007ffffffffffffddfbffffffff6e37fffff980001ffffffffffffee7dffffffffb8fdfffff00007ffffffffffffe7bbdfff77f7fffefffdfffffefffe01fffdff7ffffffffff80fffdffffffffffffffffffffffdbcffbfffffffd000007fffffffffffffb9b77ffffffdbefffdcc0000fffffffffffff73effffffffdc7efffff80003fffffffffffff3ddefffbbfbffff7ffeffffff7fff00fffeffbffffffffffc07ffeffffffffffffffffffffffede7fdfffffffe800003fffffffffffffdcdbbffffffedf7ffee,0x1fbfddbdbd5fffe0001ffffffe3bfffb77bf77ffbfff7ffff003de01fbfdde6fdffdefffffff7ffd40003ffffffc77fff6b3400001ffffffffffffe33eeffffffc000ffffffffffe3fbdffeffdfffffff7ffffffffffdffd5ac7000007ffffffffffff8cdbffffffc0003fffffffffffc777fffdffbfffffffbfffffffffefffe898fbe3dddffc0000fffffffffffff8eef7ffbff7ffff7c7fffffff7fffffff7fffb00000fffffffffffffeeeddfffffff7efffbde7fdf],
pack [0x3f8a1ffe80063ba77f8d1b0ce6598d986c9b100f7fef7bf034687891c00001fb7bfc67b1dde7ddcf77a3326cfc5ccd24cfe6d36c000007ffffffdf7fbfd2f77fffeb7f6ffffffdc580001f7fbfffdffffe9dffffb7bffbffffff71000078d8efd9ef7f79a77bafc8ce9b3f0e6d346d369b67e01effdef7e0680df10b80c774dfe3a235db1d937641b36ed0340fff410fff000007f7fbffdf7fdffa77fffd7dffdbfffffec0000fbfdfffefffff4effffdbdffdffffffb880003c6c77ecf7bfbcd3bdd7e4674d9f87369a369b4db3f00f7fef7bf03406f885c063ba6ff1d11aed8ec9bb20d9b7681a07ffa087ff800003fbfdffefbfeffd3bfffebeffedffffff,0x1c774afd8ff6b7000017dff7fe36fedb0f81fc36654e9a541003fe01fffdf50fdf3fd35a86ecda8d40002fbfeffc6dfdb6bb000001ffffffffffffe2addffffffc000ebbbbbbbbb9bf6b35bbb366fee6cdabfb5a94db72a002a4000003b7dfbbeffbff8ab62fa556c00037eff7bfdfff36ec0ff7366dd937366dddad4e6d9b7062defbffde273c0000ffffdfbddeeee6ddafd6e7cdbbf17dfffe3734dbbe79b4ca82300000fdfefff7dff7fed7bbfffdeff7fffffc1a07e],
pack [0xf8fb214ecc07b76dffdfb77fdeffff7ffbfff00bffeeebff7eddfffbd80001fb7b7f7f7dfb8513dfe4a32a5dc7caaa2c5c15e2dcc00005bdeffafbfdffc90effc996c90ffdb62b3c00000bddfdbeffbffe4b717e496e4bfd7f868f00007edeffdfdf6ee12c63bd28da9731e95a248cad14c00017ffddd7f7fdbbffbf80f6edbff776ee777bfffdffefffd8141cf16594af000005bedff6fbfefff92dcbf2cb724bfffff2000005eefedf7fdfff25b8bf24b725febfc34780003f6f7fefefb7709631de946d4b98f4ad1246568a60000bffeeebfbfeddffdfc07b76dffbbb773bbdfffefff7ffec0a0e78b2ca57800002df6ffb7dff7ffc96e5f965b925fffff9,0x1fffdf5c3fedaae0000effbffe2df9b87e3feaeddab797abf003fe0136ecaf60c0fa72e5785ba57c00001dff7ffc5bf370a8400000bddfebeffbffe253bfe4cb70000ffffffffff440d6ff556edde55dbb5736e573b6addd5ae3000007ffffffffffff896fffffffc0003d7b7dedf6ee899ff6aaeddabfeaadd23b72b9db76efeac6fbffc3f9fc0000fdbdbfffbfddd133defd5dbb571f7dffe3eaeaa473876ab77f9000006fb7fdbeffbffe4976fcb2dc97ffffa40a463],
pack [0xe7fffff9f807ffebbf776ef7bde6f72db96ef0056eef79f6fdbafff5c00001ffffffffffff4022b7fe5cedbbffdbfe5bbfdb64bbc000025655b5556ebdd0f15ff66b3f6e37fffffd80001566ba555b56ee858effb6b1fb8fdfffff00007fffffffffffd058a5ffb7396effedb65bbeff2ddfe00addcef3edfb57ff5f80fffd77feeddfeef7edfcb6e5bbc38ff3cffffcec00000255ab69556d5bba1335fd3dffdbeffffcc0000ab35d2aadab7742c77fdb58fdc7efffff80003fffffffffffe82c52ffdb9cb77ff6db2ddf7f96eff0056ee779f6fdabffafc07ffebbff76eff77bf6fe5b72dde1c7f9e7fffe760000012ad5b4aab6addd099afe9effedf7fffe,0xaddcff1babbdde000155b56ee32fe5b7bbf3ddcb77fff75f002fe00addcff6f5fefffe7fdb96ffd40002ab6addc65fcb6b340000156ab7555b56ee22c43fb3ecc000fffffffffe00d29ff2ee5bbfebb96effffebdfe5bad5ac70000055aadd556d5bb8849dffebd00003ffffffffffc01157fe5dcb77feffcb37ff3fdb72ddfeadeb85d1ffffc0000ffffffffffff800087fcbb96efff5c7fffe7f866fff3f86ebfb00000956ada555b56eec6897ffde7f7effffdc7f9f],
pack [0x9ffffefffc02ddebffff69bfaf7fff01a8cbb002dde6dbffff97ffefd80000adadd5add6ef402221fe5ccdba3b1fffdbb3ffedffc000012d4b72b2dd7bc90aafc994f96e35b7fffd80000ad5792cb72dde42517e494fcb8d5fffff00002b6b756b75bbd050847fb7216cceeffedff3ffefffe005bbdd77fffff2fffe805bbd7fffef53ffb57ffc67a0285b8fff3fffff7f0000012c16e4b2dcb7790841f2c20e19effff2c000056abc965b96ef2128bf24a7e5c6afffff800015b5bab5badde828423fdb90b66777ff6ff9fff7fff002ddeebbfffff97fff402ddebffff7a9ffdabffe33d0142dc7ff9fffffbf800000960b72596e5bbc8420f961070cf7fff9,0x5bbddfdbbffaf60000cb72dde29f9ab7fbf3ffc9bbfffbff001ec005bbddf6fdfefffffbff97fbd4000196e5bbc53f356ab400000ad96eacb72dde2008fe4cb7c000fedfededde00000ff046499e7ff9377fff7fffe8ddd5aa7000002b65bab2dcb7788022fa556c00037adf6b75bbc00040fe514255f3ffe2ddfffdfff2ff7eade7be3dddfe0000056d6ead6eb77800001fcba16ecee3c7ffffffd7fcffffb7fffb000004b05b92cb72dde0844fc021b83efffe1c7ffd],
pack [0xfffffffffc07ffeffffffffffffffffffffff00fffeffbffffffc7ff980001ffffffffffffffffffffffffffffdfffffffffffffc00007ffffffffffffdfffffffffff6ffffffffd80001ffffffffffffefffffffffffbffffffff00007fffffffffffffffffffffffffffefffffffffffffe01fffdff7ffffff8fff00fffdffffffffffffffffffffffdbffffffffffff000007fffffffffffffbffffffffffdbfffffec0000fffffffffffff7ffffffffffdffffffff80003ffffffffffffffffffffffffffff7fffffffffffff00fffeffbffffffc7ff807ffeffffffffffffffffffffffedffffffffffff800003fffffffffffffdffffffffffedffffff,0x1fffdfedbfffffe0001ffffffe3ffffb7fbffffffffffffff003fe01fffdfb6fdffffffffffffffd40003ffffffc7ffff6bb400001ffffffffffffe3fffffffffc000fffffffffffffffffffffffffffffffeffffffffffd5ae7000007ffffffffffff8fffffffffc0003fffffffffffffffffffffffffffffffffffffffffffcadefbffdffedc0000ffffffffffffffffffffffffffff7dfffffffffffdfffffffdb00000fffffffffffffefffffffffff7fffffdfffff]] [(inflate 3521 23 (marked) [ pack [0x57bf7e],
pack [0x0],
pack [0x2fc081],
pack [0x0]]),(inflate 3521 23 (marked) [ pack [0x284081],
pack [0x0],
pack [0x284081],
pack [0x0]])] (inflate 3521 23 (marked) [ pack [0x0],
pack [0x0],
pack [0x403f80],
pack [0x3fc07f],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3fffff],
pack [0x5fffff],
pack [0x200000],
pack [0x400000],
pack [0x0]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 1050 117 (pack [0xf8000000000fb000200007f500000000018600000000000000400000000000eb0c000000000000008000000000006e203800000000000bf000000000006b8000e0000ce00000000001c0000000000039800000000000c80000000000e0000cc0007b800000000001d800000000000c80000000000e0000cc0007b800000000001d]) [pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffff00000000000],
pack [0xfffffffffff],
pack [0xfffffc00000],
pack [0x1ffffffffffffffffff000003fffff],
pack [0x1ffffffffffffffffff00000000000],
pack [0xfffffffffff],
pack [0xfe0003f8000],
pack [0x1ffffffffffffff800000000000000],
pack [0x1fffff0000000007f00fffffc07f00],
pack [0xfffffffffffff01fc03fffff],
pack [0x3fc000ff],
pack [0x1ffffffffffffc000ff00000000000],
pack [0x7f0001fc0007f00],
pack [0x3f80fffe03fff80ff],
pack [0x18000000000000000000003c0000f0],
pack [0x70f000000000000],
pack [0x1ffe00ffffff03c0f0f000003c780f],
pack [0x701ff0000000000000f1e03c00000],
pack [0xe1c0038700],
pack [0x1c0000000003800000000000000],
pack [0x7fe3fffffe0ffffffffffffffffff],
pack [0xffc0ffc01fffc0f0ff1e03fc780f],
pack [0x18003f003ffffc3f0f00e1fc0387f0],
pack [0x5420080423010010006cb001b2c],
pack [0xa0c00000000000],
pack [0x1b0f83c18be3e0d2000002286f2],
pack [0x10e00000000000000008a1bc800000],
pack [0x61400185000],
pack [0x802010040210d8b30002004008010],
pack [0x1ed6ebe67357eb7cdfbdfb3ef7ecfb],
pack [0xd089f958fee5003420048c0012300],
pack [0x13bf445feaad45c1f8d71e635c798d],
pack [0xf7e7f2bd5f3beff377be7ddef9f77],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x17f9bcff3f9cc3e4ceffd933ff64cf],
pack [0x8064300c0633c1b310026cc009b30],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff]]; compactArchive 12 1050 [rows[0]?.getD 0,
rows[1]?.getD 0,
rows[2]?.getD 0,
rows[3]?.getD 0,
rows[4]?.getD 0,
0,
0,
rows[5]?.getD 0,
rows[6]?.getD 0,
rows[7]?.getD 0,
0,
0,
rows[8]?.getD 0,
rows[9]?.getD 0,
rows[10]?.getD 0,
0,
rows[11]?.getD 0,
rows[12]?.getD 0,
rows[13]?.getD 0,
rows[14]?.getD 0,
0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
rows[18]?.getD 0,
rows[19]?.getD 0,
rows[20]?.getD 0,
0,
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
rows[36]?.getD 0,
rows[37]?.getD 0,
rows[38]?.getD 0,
rows[39]?.getD 0,
rows[40]?.getD 0,
rows[41]?.getD 0,
rows[42]?.getD 0,
rows[43]?.getD 0,
rows[44]?.getD 0,
rows[45]?.getD 0,
rows[46]?.getD 0,
rows[47]?.getD 0,
pack [0x270007f000840000101f84cae000fe0010e9c0000fff0000103000fff80008000780001ffc000021e0007fe000000000060001ffe00000180000ff80001840f0701f04100007ff8000200007ff80001970001fc00010260003fc00001c1f88387e00700003f00000870001fc00010260003fc00001c1f88387e00700003f000008],
0,
pack [0x80000000000003f800f00ff000c8f00f007f80710007f001e03fc00191f00701ff007100001fc01f01fe07147f800e07c070780000000002fe007c07e0e5fe007807c070000000000000000000000000000000000000000000000000000fe0183f800e01fc0383fc0720000000000f8ff8030fc01c0],
pack [0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0183f800e01fc0383fc0720000000000f8ff8030fc01c00000000000000000000000000000000000000000000000000],
0,
pack [0x203f098e0040fc043c000000001201c0081f80802007000c0f0f802c0c00c0707c045d000e00183c3f00400c00c1e0fe0a35cc003800e1f1e040007001063802038ee0e1ce8001c003071c0001c00606380848010063c7e0048020063e3e0021c640471300004008e3e0078010063c7e0048020063e3e0021c640471300004008e3e007],
pack [0x3f38b86df838e36f00fc37f9c5c00dbf071c6de0db06fc8b88ce6db68bc8bc4e73ea81b60df9172338db6d0be4b91cf1ecc60fd837d8dd8dd68ae06fc8c526cc000006000031c1be63e6d2dbc1be45c526ce06c1f952271b98583f3731b96c000030000306e07f24931b306c1f952271b98583f3731b96c000030000306e07f24931b30],
pack [0x1cf6dc81c7269a828fe3acc432234038e4d3505200c0e24260215000423423a9cf5d800181c6c692a6a0b8831a349acd5580a00606261a4b3d941c0e24b0952ab87df01d2c00303198d1bfb43031213095253030c40914d4558618c9cd75da1d34003ef8381c38824ad4a9030c40914d4558618c9cd75da1d34003ef8381c38824ad4a9],
pack [0x12854481369555818b9b5ab7aee3c026d2aab03000309b21569cb05c21b21b173a3984006134004855600060d90e472fb780640181a10636fb94135991284b148763dfda9bee0c0d04382b350c0c90a84b12300c32048aac29818680824f9bbaabef71df8593264904ac5100c32048aac29818680824f9bbaabef71df8593264904ac51],
pack [0x96bdf5aaddf6fdff356fe2b5efd7b55bbedfbfff6ad5735f5fbfbfd15615684a5867fed5aaeadd7eff7fa56b062319a8a7fffb56d54b120886bcab5735bffff7ad8b1b6f79cab6ad28c454aab6b9afbfffffdabaebcfbffffb5556468a2a576df9eaca87b4ad5df3d7ffedabaebcfbffffb5556468a2a576df9eaca87b4ad5df3d7ffe],
pack [0x27dfffb65bebbfbfff2dff5efffff6cb7d77f7ffed5b2ddebb77f7fffedfedfbdfffffdab65b7beddbefffbd6fdfef77ffffffeadaeb6edf7fff2582feffff7ffdb77e6f7eff56d7ad7bfffc56d7ef5fff7ffb565fff7d7dffeaebdbd7dffecf7efddb7ff8258bf7fffdffb565fff7d7dffeaebdbd7dffecf7efddb7ff8258bf7fffdff],
0,
0,
0,
0,
0,
rows[48]?.getD 0,
0,
0,
0,
0,
0,
rows[49]?.getD 0,
0,
0,
0,
0,
rows[50]?.getD 0,
0,
0,
0,
rows[51]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[52]?.getD 0,
0,
0,
0,
rows[53]?.getD 0,
0,
0,
0,
0,
rows[54]?.getD 0,
0,
0,
0,
0,
rows[55]?.getD 0,
0,
0,
0,
0,
rows[56]?.getD 0,
rows[57]?.getD 0,
0,
0,
0,
pack [0x3fc0177fff80000ff7ffc7fe00bdeffff00001fcbfffff00000001f3fff0000000f9d97ffffe00000003e7fff80000007db5087fffe0000007d5fffff000007d7ff007fe00c3ffff800000ffffff8000007ecffffe000001fa7fffc000007ffe00c3f803ffffffc00001f6ffffe000001fa7fffc000007ffe00c3f803ffffffc00001f6],
pack [0x3fc880007fff8008003801fe4200000ffff002000000fffffff00c000fffffff0404000001ffffffe0180007ffffff8200e400001ffffff80000000fffff02800ff001fe0000007fffff0000007fffff01300001fffffc0580003fffff8001fe0007f80000003ffffc0900001fffffc0580003fffff8001fe0007f80000003ffffc09],
0,
0,
0,
pack [0x3ffdffffffb5dbffffb7cffff7fffffff6bb7ffdffffffeb5ffffffffff35f2feffffbfffffff7fbf6fffffff96ebfddfdfffffffff5b76fbffffffffda7ffffbffbbfffbdfe3dfdd6bdbffffffff5affffe77ffffdfbebffbe79eedeb6fffffb7fffdbfbfffffffde9fff7ffffdfbebffbe79eedeb6fffffb7fffdbfbfffffffde9fff],
pack [0x3ddc800035db8f8f000e01f6e3c00006bb71f0c00000eb5ffff1fc00035f2fefff81800001f7fbf6e3f800016ebfddfdc6ef800015b76fbf9e00000da7ff7eb80bb601bcbc000056bdbff4000075afff7e300001dfbebdf980002deb6ffa01b6bc05bb3800003fde9df900001dfbebdf980002deb6ffa01b6bc05bb3800003fde9df9],
pack [0x3fc2237fffca247070b7f1fe091c3ffff9448e0f3fffff14a0000e03fffca0d010007e7ffffe0804091c07fffe9140220239107fffea48904061fffff258008107f449fe43423dfda942400bffff8a50008147fffe20414206679ed2149005fe4943fa4487ffffc02162067fffe20414206679ed2149005fe4943fa4487ffffc0216206],
pack [0x3fffffffffffffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffe3dfdffffffffffffffffffff77ffffffffffffe79effffffffffffffffffbfffffffffffff7ffffffffffffe79effffffffffffffffffbfffffffffffff],
pack [0x3fc0237fff80007070ffc1fe011c3ffff0000e0d3fffff0000000e03fff0000000007a7ffffe0000001c07fff80000000039107fffe000000061fffff000008147f009fe0143ffff8000000bffff80000080cffffe000002027fffc0000005fe0143f804c7ffffc0000206ffffe000002027fffc0000005fe0143f804c7ffffc0000206],
pack [0x3fc0337fff80007f70ffc7fe019c3ffff0000fedffffff0000000fa3fff0000000e07bfffffe0000001f47fff8000000683f1a7fffe000000661fffff00000fd47f009fe01c3ffff800000cbffff800000eccffffe000003d27fffc0000065fe01c3f804c7ffffc00003f6ffffe000003d27fffc0000065fe01c3f804c7ffffc00003f6],
pack [0x18000000000f8048060000c00000000001f080000000000001fc0000000000f80100000000000003f800000000007c040c0000000000078000000000007c600000000081c202000000f000000000007e980000000001f89861000000780000800000600000000001f080000000001f89861000000780000800000600000000001f0],
pack [0x3fc0237fff80007070ffc1fe011c3ffff0000e0d7fffff0000000e03fff0000000007afffffe0000001c07fff8000000003b127fffe000000061fffff000008147f009fe0143ffff8000000bffff80000080cffffe000002027fffc0000005fe0143f804c7ffffc0000206ffffe000002027fffc0000005fe0143f804c7ffffc0000206],
pack [0x3fc03b7fff80007ff0ffc7fe01dc3ffff0000ffdffffff0000000ffffff0000000f87bfffffe0000001ffffff80000007c3f1e7fffe0000007e1fffff00000fd67f009fe01c3ffff800000fbffff800000fedffffe000003faffffc000007dfe01c3f804e7ffffc00003f6ffffe000003faffffc000007dfe01c3f804e7ffffc00003f6],
pack [0x3fc0237fff80007070b7c1fe011c3ffff0000e0d7fffff0000000e03fff0000000007afffffe0000001c07fff8000000003b127fffe000000061fffff000008107f009fe01423dfd8000000bffff8000008047fffe00000202679ec0000005fe0143f80487ffffc00002067fffe00000202679ec0000005fe0143f80487ffffc0000206],
pack [0x3ffff87fffffffff86ffffffffc0cffffffffff01ffffffffffffffffffffffffff9803ffffffffffffffffffffffffffd80007fffffffffff94fffffffffffc07ffffffffbdfffffffffff7fffffffffffe07fffffffffff87ffffffffffbffffbfffff07fffffffffff07fffffffffff87ffffffffffbffffbfffff07fffffffffff0],
pack [0x1c000000000f8700060000e1c000000001f0c0000000000001fc0000000000fb8180000000000003f800000000007dc60f8000000000079e00000000007c3800060000bc0000000000f400000000007e100000000001f880000000007a0000bc0003380000000001f000000000001f880000000007a0000bc0003380000000001f0],
0,
0,
pack [0x3fc0137fff80000ff0ffc7fe009c2ffff00001fcbfffff00000001f3fff0000000fa597ffffe00000003e7fff80000007c7509ffffe0000007cbfffff000007d67f001fe00ffffff800000fbffff8000007ecffffe000001fa7fffc000007dfe00fff800e7ffffc00001f6ffffe000001fa7fffc000007dfe00fff800e7ffffc00001f6],
pack [0x3fffdfffffffff8ffffffffffeffeffffffff1febffffffffffff1ffffffffffffffdd7fffffffffffe3fffffffffffffff5edffffffffffffdfffffffffff7ffffff7fffeffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffefffffbfffffffffffdffffffffffffdfffffffffffffffffefffffbfffffffffffdff],
pack [0x3fffdfffffffff8ffffffffffeffeffffffff1febffffffffffff1ffffffffffffffdd7fffffffffffe3fffffffffffffff5edffffffffffffdfffffffffff7ffffff7fffeffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffefffffbfffffffffffdffffffffffffdfffffffffffffffffefffffbfffffffffffdff],
pack [0x3fffdfffffffff8ffffffffffeffeffffffff1febffffffffffff1ffffffffffffffdd7fffffffffffe3fffffffffffffff5edffffffffffffdfffffffffff7ffffff7fffeffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffefffffbfffffffffffdffffffffffffdfffffffffffffffffefffffbfffffffffffdff],
pack [0x3fffdfffffffff8ffffffffffeffeffffffff1febffffffffffff1ffffffffffffffdd7fffffffffffe3fffffffffffffff5edffffffffffffdfffffffffff7ffffff7fffeffffffffffffffffffffffff7ffffffffffffdfffffffffffffffffefffffbfffffffffffdffffffffffffdfffffffffffffffffefffffbfffffffffffdff],
pack [0x200000000070000000000100100000000e014000000000000e00000000000000228000000000001c000000000000000a1200000000000020000000000080000008000100000000000000000000000080000000000002000000000000000001000004000000000002000000000000200000000000000000100000400000000000200],
rows[58]?.getD 0,
0,
rows[59]?.getD 0,
rows[60]?.getD 0,
0,
0,
rows[61]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 12 checkpoint [(409, 460)] 7 (launchWindow 77 78) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x4fdc544c7a3a346e8a46d6aa706515815ec59dd386a556258e3458e348d56d31b2aa9e699b2d6f662ad4706546ad455e5389b2aaae27134aaa86e244d494ad92ab5b098d592ab5b098d56b6131ab654ea9cba01b4ea85a5acaeae5c81b5d4352edfcadf95c8bb8ed3b57ee39555bfd1a3df7dbacf56e96e96d659b762fb33aa52ab6ac4d475362cd79576366def65774b0bbbbb65b25b25b16d4aadd589da5eaec59ae55d8d9b7becaedb64b6a3832a35cdb696f62ced1565f6676764d9564ab25598ab51571389a555585b2ac2ac1576af554cd4f2d255c5b128ccd604412088c9643532e0190d434ff917f6a2c004884fb0a5723468b452226c2ac4482109,0xbb65d7be373baf7c6e776ea9d5b9744b79d52b6b5d5d7cb94b7ba96b5dbfb7ff2b91771da76afdc76aafffa347befb7d9eedd2dd2dacb36ec5f66754a556d589a8ea6c59af2aec6cdbdecaee96177776cb64b64b62da955bab13b4bd5d8b35cabb1b36f7d95db6c96d4706546b9b6f2dfcfbde2ecbeccecec9b2ac9564ab3156a2ae27134aaab4b65da5dd2eed5eaad9a9edecbbabe6f3bbec8a96e333d2e86b65c4b31a96dff22fef4fc49d52df735ae468d168acd6d855c8d0d25b60b696d2dd386a57b33b589638d1638d2355b4c6caaa7b25592ad455a8ab51c1951ab5091b0ab0ab955c49989564ab5b098d6084084192c86a65c0321a869e44fe45f916,0x9d50b4a5dce553908eb8a52a5dbf55e56dc76aaf7e57b8ed3b57ff2347bef3d49cadec59d979a99ac4b1c68b1c691aada6365553d92ac95662acc55c4e269555616c2d9282215855855dabd54cd4eb255ad84c6b0420420c9643532e0190d434faac89d9b467ffee2a263c8d1ba345236bc5b91a85492eaac16f2de5bb71f5bf6676b12c71a2c71a46ab698d9554f64ab255a8ab5156a3832a357b16769769772aba9b312ed977be373ee149348ba5d0d6cb8966352dbeadfc8bf67d1dfbdb9b9f57468dd159ded74e2eaaf47bf9f7bb71f5bac4b1c68b1c691aada6365553cd3365adecc55a8e0ca8d5a8abca71365555c4e2695554dd4cdb96b7b65d7be373,0x8d56b6131abb57a551d54e5d00d551d54ccad3b7eabcadf7a77caf22fe4a37c8e8a61cad95b250442ed431961a686e7b0edc55a5e6a66764d9564ab255a8ab3156a3832a35616d4246c15655855855caad893312cb32ad5984b1d6084084190c632a9c08c18a529eabef4d88654a7ffdc6d138f91a345a2988cdc8d0d25371389a5557b6dcb65b25b25b52aa7565735aeaec59aeddec6cdbdecaedb72db2db2dcc567e6a654a55ed589a8ea6c59af6efb1b36f6caee97977776c954dd4cdb96b7ac4b1c68b1c691aada6365553cd3365aded455c4e269555662ad65c19a8d5a8e0ca8d585b5091b250442b2556b6131ab2556b6131aad6c26356ca9d53974036,0xd1638d2355b4c6caaa7b5154e519592ac956a3832a35616c2d9282215b46ad72d30d68d592ac2ac2a972ad5864b46ac452d8a6932d00da69069f913fe45fe4a37027d8537614dcd4a7232325297474530f45239d37b16774e1a955d8b3b64cb41a690d6b0c55ad32e0c351ab51c1951ab5091b250442b5cb4c35a35654c251ac954b956ac325a355ad84c6b1824225b14d265a01b4d20d2ed5f2ac97537b955c8bff251bc427a3a2987a291b9d3b685b4bb9d35d168d1b364a0885f3529c8c8c94a5a04042a50c646e15ddbd8b3ba70d4aaec59d762cf9ca32b89c4d2aab18a22b51c1951ab51c1951ab0b6a12364a088564ab5eaf561dbd1ab2552e55ab0c96,0x834d21a86ca713195554bbb57e55ee557917d955d95bb8cb19a374d3468a61dc5b71d5cdb8cb19a3755a346cda16d2da5ba70d4ae6a66b12c71a2c71a46ab698d9554f64ab25598a86288ad4706546ac2d85b250442860958558552c4a61051ab255af57ab0ede8d588a4318caa702306294a7d56227de9da33ffffb0a57614dcd4a7232325297464530f45230c37b16774e1a955d8b3e6ca344e64a552d32e0c351ab51c1951ab5091b250442a5cab56192d1aa5894c20a356b6131ab5b098d7b698749643532e0190d434bb57caba5ef4efd252e55722ff22fd191a298748f6186c2ec34d6c2da848c2dc658cd1ba2d1a366d8b696d2dd386a56b32b589638,0xb2d96e2dc5b2d3b0cdcb668e57e4fdab5e6536e2d85dcb72db8ead8b62da848dbcb6969a99d6656d2d6258e3458e348d56eacb5c769dabd394656d31d7b265a0d3486a1b29c4c655552eed5f957b955e45f6557656ee32c668dd34d1a3db8b6a12374e1a979e7d1ecb62d8b62d8b714d96cb696e5ea729e9a596cb65b0b616dec76c5b5091fd3ed52e109b616dc756e9c352b469815c5d869adcb72db8ead8b62da848d6258e3458e348d56ecd6ded2d6258e3458e348d56d31b2aa9eb12c71a2c71a46ab698d9554f696bb167ed31d4b0c55ec996],
pack [0xefff78cd6bef67cff9aafbc76dd33cfabf3aeef3eeb7bcd435159351585627129323896c953272bcdbfb55cacedfb37f496e4e1d9faadc9c767ec4a76ccbdbf2bfcce9ad6f2bfcce9ad6f99d35adad9644c923e6ae44d97e73947497668a8eeede77dfbf9dddf90419045e4126477fb3e7beeb14aaffa5fa5f9518d3cbd62b6f0bcec8a446579526679d7423454fd55fde2fffffd7e17e17e5f82f2b11488314f2a4cce75d08d153faabffcafdaae5676fdffd5f9d777adfd7ac56ed55f5fcafe97f36fecdfd56e4e3b3f37ebf9bfadf20ca146ac6a7b57f54ea79757d53ba79757cdca3a4be68a8eefffbbfd337f3efbdffeda9f67cf97cd569f9bfb56e6dbf,0xde57f99d35adf33a6b5b5b2c899247cd5c89b2fce728e92ecd151dddbcefbf7f3bbbf2083208bc824c8eff67cf7dd62955ff4bf4bf2a31a797ac56de179d91488caf2a4ccf3ae8468a9faabfbc5fffffafc2fc2fcbf05e5622910629e54999ceba11a2a7f557ff95fb55cacedfbffabf3aeef5bfaf58addaabebf95fd2fe6dfd9bfaadc9c767e6fd7f37f5be419428d58d4f6afea9d4f2eafaa774f2eaf9b947497cd151ddfff77fa66fe7df7bffdb53ecf9f2f9aad3f37f6adcdb7fc6fd5fabf3eeb7bd62b7350d4564d4561589c4a4c8e25e57f2bfb37f66fed572b3b7edcbbe6fe6f906554d58d7cafece9ad7da6b9b36f9b947497cd151ddfffffeeffbbe,0xc89b2fce29493eed55517b5dbceeefefdc920ccafe7790419045ff67cf7dd66555ff3aeef5eb25b9a86a2b26a2b0ac4e25264712f4bfa5fcdbf9b7f55b938ecfcdf9bf77e6f7f37f37c832946ac6be57f674d6bed35cd9b7cdca3a4be68a8eeff77fffeefbbffffbc66b5d9f3fe7cd57de37e777e33cfd5f8dfabf57e7dd6f7ac56e6a1a8ac9a8ac2b13894991c4bcafe57f66fecdfdaae5676fdb977cdfcdf20caa9ab1af95fd9d35afb4d7366df3728e92f9a2a3bbfffffddff77ddffef19ad7decf9ff355f78edba679f57e75dde7dd6f79a86a2b26a2b0ac4e25264712d92a64e579b7f6ab959dbf66fe92dc9c3b3f55b938ecfd894ed997b7e57f99d35a,0xd6f99d35ad90653654866491f354748668acbf9dddfdfbda3afcef77fc136fd9d9adaee763eefcdefdbfeb7a69ddddbf6ff37f57ac96ed55f5fd2fe57f66fe6dfdaae5676fcdfb72ef9dfd7f37f37c8328a9ab1a9e6bfb4d4d9b7da6b9b36f994a49f7d55517b5fddfb477e7bef7ffff7cb36dbb3e7d3e6b5abf2e9d6bbfd56e4e3b3f7ff2fd7e17e17e0bcac45120624f2a4cce75e8468a9faabffcbf2bf2bf4a535ac96de179591488caf2a4ccf3afa11a2a7aabfbc5fffff95fb886ab8b39d9a86a2b26a2b0ac4e25264712d92a64e57b37f55b938ecfcdbfb4972b1dbf6ab959dbf37edcbbeefcdefe57f99d35ade57f99d35adf33a6b5b5b2c899247cd5,0x64d4561589c4a4c8e25ecdfdb4dbf2bf95fdaae5676fcdf9bf77e6f7f635f79a9a9dcd6f2bf9bf9bf3848194c106b79b7fb6b25949f35725b5ffffffeeffc136f77ff6d5fdb57dbf7d9d55ebdafdecd6d7cd576efcebbbcfbadefe5499ed45272b25abc62b4f1b24b94a3b7ed572b3b7edcbbeefcdefde6a6a7735bd46a69af95f9c240ca60835be674d6b632aba7f6d64b293e6ae4b6be4196b7eff9df9065ddffe09b7deffe766b6be6abf6effdb7e6fed56ff3b9bb6bddf9bdff6fdf67557af6baedbdbcfd4aebbe3ffe75dde7dd6f7f2a4cf95266b69b7eab7271d9e329a7ed572b3b7ed572b3b7e6fdb977ddf9bdfcafde3246534d1ade57e7090329820,0xe564b57cc92dc950ecfff9065d6fe4197bbff547f54fefad2b76fdf7cf9adaf37edcbbb7efad2b76fcee6edaf6dfabf57e7dd6f7ac96e6a1a8ac9a8ac2b13894991c4bd2fe57f36fcca69fb55cacedf9bf37eefcdefcd6bf37f37e71435311ade57ef192329a68d6f36fe652927df55545ed7fbbfbff68ebddfffffeda9fdb57dbf7d9d55ebdafdecd6d7cd576dbcebbbcfbadefe5499ac52a72722d4f9b24b94a3b7ed572b3b7edcbbeefcdefce120653041adce286a6235bd9d35afcce9ad6d65d76fcdca3a4be68a8eef9065adfffb475febbe419777ff77ff7b3e6b6b55fedb79bfb55bf9bf6e5ddbf7d695bb7e77376d7b6fd5fabf3eeb7bc62a7350d45,0xebf5f9bf37ebe6069f2fd4e56ff7ff6efdabff9bf37f2fcbf6e5df2fcbf6e5dd6afc5fb25b8c54f8bcd43515935158562708a24820c822d6d36f59adbd6a2939592d5f324b72543b3ffe41975bf9065eeffd51fd53fbeb4addbf7df3e7be6fdb977ddf9bdffddddfafdbf6fdbf6fddff5fafcdfb7b3e4ffbef5fafd7e6fcdf7275f97edcbbffffb77ed5ffcdfb72ef9f75bdfbbfbbf37f6ab7f2fcbf6e5df2fcbf6e5dcd4351593515856272a93578bcd4351593515856271293238966a1a8ac9a8ac2b13894991c4bc5fca93359adbe62b4f5a8a4],
pack [0x9af82a9b190a0a1442d9a7010011043e6c10a24080908fbfefbeeefbeffbb9ac24d45631604d09110020a81121020804368021c042150043010f1bda33b63546066a43633c6066a43633cd486c67c169b376cc2c49b336171a6b1b60ac6d6183ed03b17f62e23efb66db8fbef9baff050a08306704321021022826091060c019a07c170ba98cc8513f62fbd8b23e088208811111008c08c0882681f06e176ce3990a27d8bef62c8fc110491010540890812491020851220300c1803082401100840440082010a8021808460806306383db31aab0291e2c0c3a42d71330e90ad7132e1358db02c6d6182ffc47edcdee5ae32f0b1a28a142216ccd62022ab0da65,0x78c0cd486c679a90d8cf82d366ed985893666c2e34d636c158dac307da0762fec5c47df6cdb71f7df375fe0a141060ce0864204204504c1220c1803340f82e17531990a27ec5f7b1647c11041102222201181181104d03e0dc2ed9c732144fb17dec591f8220922020a811210249220410a244060183006104802201080880104021500430108c100c60c707b6635560523c58187485ae2661d215ae265c26b1b6058dac305ff88fdb9bdcb5c65e163451428442d99ac4045561b4cb101102204080908e0c01effbefbbbefbfeee6b09351588804402080410082a0448408a9668c18c1ef9a3b6072b1818a436331530b68c5c26b1b6058dac305f12ff11fe6f,0x3666c2f357b6881533af08c7da0601d8bf7db371fd8befb66db8fe8a141068bb0a6410a24034504f7fdf7dddf7dff7735849a8ac4202101100220042a0086021182304490d8cc60c60f6cc2ab02918c0c521b198a985b462e1358db02c6d6182f00e25e27897ffc154d8ca28510a16cd38808cc90ee39f36202204408101211c1803dff7df777df7fddcd6126a2b110088041008201054089081152cd183183df3476c0e563031486c662a616d18b84d636c0b1b5860be25fe23fcdf35f055363214142885b34e020022087cd821448101211f7fdf7dddf7dff7735849a8ac62c09a122200415022420410086d004380842a0086021e37b4676c6a8c0cd486c6,0x33cd486c67ed9859ab69bb66162aab6993330b40c03b17ecc9fb1788fffcdfa282d047522a8921b198088420c503041194400440d1413082401080880410088010540890811822a59a30300c60c60f7cd676c0e578c062a61b4631530b68c5e2bdb440533af08c5c03d993d116117ff82926c31450a090b6332c1521248b0a8021808412401008c08c09a07d1b82dd8d3990a27d03f7b1647c1104900440440430a88d1413340f82e17531990a27e81fdec591c110411022222201a36b0266848f7fdf7dddf7dff7735849a8ac62c09a12208042a008602110020b6044c204150224204608a9668921b198c0cd486c678c0cd486c679a90d8cf82d366ed98589,0xbbbefbfeee6b09351588201a0a044402201054089081182304490d8ce0a078cd2c32933c606306307cdf76e1bfd99e310b054d2eb21624d2685fc4bff11fffcdfcd7858c21630a0810484c98462141682216cd06504289020242332144c0bac844d25070d021c0db023584082a0448408a9668921b19e334b0ca4cf1ab0da66303e6fbb70dfeccf3521b19fc7589960a9a5d642c49a4d0bb66240f2fa4fef9ae23fffe6ff1970a0b4110b669065104088102080850204051243633e8204121326118d995759a319180aa88821448101211990a24c851341408854010c043c541882a04484082a0448408c1152cd1243633181e35d9b86b66678c0f9beedc37fb,0x89a4a0f16d004ae02103ed98c81fbe6bc4782288221001044082082142d04400800008100104408204081014102204408101211d1413dff7df777df7fddcd6126a2b10808804400f150620a8112102304608921b19f1c4c60c60f9bb586fa678c0f1aecdc35b333c62178af6d1014cebc2317807497b327c4bffff0b1a21630a0810484c98462151682216cd97504289020242332144d1ad4810d90a1c0db023584082a0448408a9668921b19f37ddb86ff667f376b0df4cf1486c666a43633e092102e1358db02c6d6182ed98903cbd993fe48bbe6b88ffcdf85450b411b3632ea2040820220410a2648008220410a04080a001102204080908f0c11effbef,0x80402004008078d86401090083e8780008011200440c01004000044110410a260011034504e1822207bfefbeeefbeffbb9b70cb7db36dc68281182400605d642269283c5b4012b80840fb663207ef9af11e08a2088400411020820850a08010428912436338c4f360100401004010004020110200cc3b0c104020100881103858222082144fc1c00852289102000020404847898e6c0081040401004000044110410a27bfefbeeefbeffbb9902822207bfefbeeefbeffbb9ac24d4563dff7df777df7fddcd6126a2b1102642898240070d02181759],
pack [0x41f84500c50282044084251eff8cf399046c19477c4e67feffffeffffefffdb739befba1b99bded0f0637f8cfcf6360c7f7cd7bbb63ef9aeeedc1f6c476d6a410265b018b410265b018b4cb60316f0f7ffbfff4337ff8fcf99bfeffec337fc7b7fdbea5fd4d97fdff7fdeff7dddcbf4102cb3c3bc712282282364db500787199907f1bc1fcecd60cbfd4ff7efdbe007208411111008a08a0802641fc7783fe7b9ac197f53fdfbf6fc00e490c11bfc67e7b449082360ca18100f0e321604030c18a0c3c18d831f7cd7776c00802002001ffbdb7dc7dda12046db10ccc91b6d10ccc9f0dff7ff4337fc79ffb2ff6e0d921989f0007202041a0420261061ddc0713,0x68204cb60316996c062de1efff7ffe866fff1f9f337fdffd866ff8f6ffb7d4bfa9b2ffbfeffbdfefbbb97e82059678778e245045046c9b6a00f0e33320fe3783f9d9ac197fa9fefdfb7c00e41082222201141141004c83f8ef07fcf735832fea7fbf7edf801c9218237f8cfcf68921046c19430201e1c642c080618314187831b063ef9aeeed801004004003ff7b6fb8fbb42408db621999236da219993e1bfeffe866ff8f3ff65fedc1b243313e000e404083408404c20c3bb80e270c108210477c4e678719ffbffffbffffbfff6dce6fbee860c306360c6c18dfe33f3d85010800800fddc6db8db104085b01890bdd01e33e1bfeffe866ff8f3ec9fecbf906,0xfff1f9e37eff77d8cafce736ffb7dbf52feffbbd7f53fdff7fdefe02059670dc8c246c194038688ffdffffdffffdfffb6e737df745062830f061e0c7df35dddb00200436c0624004007fef37dc7dc82042d80c485ee80f19f0dff7ff4337fc79fedd93d9364fffc2280628081102042128608336c0184c82182104208ef89ccf0e33ff7ffff7ffff7ffedb9cdf7dd0c1860c6c18d831bfc67e7b0a021001001fbb8db71b620810b6031217ba03c67c37fdffd0cdff1e7d93fd97f20c83f08a018a05040881084a3dff19e73208d8328ef89ccffdffffdffffdfffb6e737df7437337bda1e0c6ff19f9ec6c18fef9af776c7df35dddb83ed88edad48204cb6031,0x8b4cb60316ffde6fdfffdfffa1b7dfffdddfe7f6fb7ea5f7e57ea765ff6e1780a08f342d9486d80c4a367bdc32f8f75144460c20e1a22160403141860c6c187831bfc67e7b00214042081004004007eee6db71b66830217b80f190bdd01e33c3f7fbbe8cafce733fb7efc9bccdccfff846c038d01021502180cc7bf89e671f7cd7776d92441008608609907e1de4fbdeb9ac197fdbfefdfb7c00e491043043045c1e6e1a23320fe3783f9d9ac197fedffbf7edc00e410822222183c3fdccfdef6ffdffffdffffdfffb6e737df7437337bda360c7df35dddb0f0637fe33f9ec6ff19f9ec008501086d80c48204cb603168204cb60316996c062de1efff7ffe866,0xfbffffbfff6dce6fbee8d83c3d88c3061831bfc67e7b00200436c06278423cd6f70578b4102002003cdbbf7836fc5a0c07c3bff7ffa19bff1f3fb27fecbff6e1720f80032000c836efb6326739a050479a0421d511b0651df139935832f1dffe33ff3ef87e33e37ff19ff3d8dfe33f3d8501086d80c4f35bdc15e2d0ddc0712081e6ddfbc1b7e2d32d80c5b85e610f877fefff4337fe3e7ff7bedd87727fddcd97ffb70bcc4f02823cd02109d5111a08410987c8101f3c10db0189e0dbbed8c99ce6840a4081887c7314888d8328ef89cc9ac194d60cb87b118fbe6bbbb787b118dfe33f3d8dfe33f3d8010a0210db0189040f36efde0dbf1682079b77ef06df,0xc67fe7de1fef9afdddbd7ffdefdbff773b2f801c80190dee33e7a0820408f34608f976eb0dee33e7a1407cf04682104208ef89cce1a23ff7ffff7ffff7ffedb9cdf7dd141860c3c1e1ec4637f8cfcf60040086d80c4e00040040079adee0af1682079b77ef06df8b4180f0fdfeefa32bf39ccff6ee4fdf95b27ffff00072000c836efb6326739a040479a04214411b0651df139935832e1fefe6bf7bdbe37ff19ff3d8dfe33f3d8501086d80c4f36efde0dbf16f35bdc15e2d0b6031265b018b786fc31f0dff7ff4337fc79ffdefb7a1efcafde67f77365ff20f8101023cd0862882104261f21046c195186f719f3d0203e7823c108210477c4e678719ffbfff,0x80402304608078fc64411fcbdbfd7807cb4d9230420c411047cbb4010046c1978c10838688f0e32107feffffeffffefffdbbcf3effbfef70f623e1f8cf8efff19ff9f787fbe6bf776f5fff7bf6ffddcecbe0072006437b8cf9e8208102c8c11b0650db0189cb248201104411044118d4020118220febfac104020100841083c6e32008d832ff5c036484c90823e5da3be273364c9046084c3e4411047cbb4010046c197feffffeffffefffdacc6da107feffffeffffefffdb739befbbff7ffff7ffff7ffedb9cdf7dd0826b065e1f8cf87e33e3bff]]; let ends := pivots (width 13992) 15 baseCode; let startsPilot := (width 13992) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 13992 startsPilot (fun x => ([ pack [0x50fb3000473b1db52fe00b051d3e0008e71406f7e0000000c7cbff0001010bbffc47ffe00040919e1ffe80040227c1f0e98ffe0001043ee05f6e00000ac3bd008ee01be0fff000000710dff8000009e48b3de004143dcc61fc004107e3e01487805c0da74402122768b3de004143dcc61fc004107e3e01487805c0da7440212276],
pack [0x2d423d4fe342045eb5fff7fe09d0d9d1e8408bdb52efe604a00008ecfc74a09010d3ffc4ffc608040901e9ff2a9040227d9f0cdcfe6848904767fdffe05000ed39a44e9403cf4f81214200f5ada980000058dab326204141c6ce2bd214107e3e49087a47c0fa6440216156ab326204141c6ce2bd214107e3e49087a47c0fa6440216156],
pack [0x3fc23f7fd7c2007fe7fdf6ee0865cd92f0408c7a1cd7ff04a0000f372ff0a09010bb9438effe0800091e6ecffa9000225fc11e653fe0080040eb9c7ff05800ad2a70067e40f001ff8040007e31ff825000aed7bffe204143fcefffd214107ffe49ffea46ffffffc02163f6f31fe2001435ae01fc000103ede40f23803371c7fc00162b6],
pack [0x1bc20c6db780046397fff7fe09f9ffd3f8408ffffe7fff14a0000ffffff4a09010fbfffdbffe0804091fffbffa9040227fff1fffffea489047fff7fff25800fd7fd449fe437f7fffa94200ff9fff8a5000ffdf11fe2001435ae01fc000103ede4072380137147fc00162b679ffe204143fcefffd214107ffe497fea44fff7ffc02163f6],
pack [0x37823e7474c2042d464f731809edae83180005a4be90991480000397c384a0001068803d4938080008171f60d09040202ae0117b11aa48804690fa09125800504474470a42017197a94200feb2880a5000611eaca0000000a289e09210107b0008c592433f7dff800143a0eaca0000000a289e09210107b0008c592433f7dff800143a0],
pack [0x1fc01270d48200634220a400000d2e1310400c6ebe90fd10a0000f93c3c4208000e8003980f80000001e3f03f210000047e0137f07c208000499da0d124800194470031a0040303e884000ceb236085000e7970cf80000023a61df00000021ca00b7a8003f059b800002b070cf80000023a61df00000021ca00b7a8003f059b800002b0],
pack [0x3fc23f3b67c2041cf7fff7fe09fdf740f840839fe6fd8314200002c97434809000537fedf3060804010592f41a804002337f1da7c82a409007757f9b321800717fa44ff443ff7e41a94200bdbf498a100079ddbe26204040e6afe0d214105ff449ffd247f9ffacc02061c6dbe26204040e6afe0d214105ff449ffd247f9ffacc02061c6],
pack [0x2300273630c0043d741f533209fc36c3580087b5ec3b19100000077fbfd0801010b9fffd7e3c0804091fd77cf00040222a7f1ffbf9ca409043fe23e0d20800d457d44dea43bf7ffea90200430ed68a400097430f5a2041033e6fff52140021ea49bfea46cea3834020215030f5a2041033e6fff52140021ea49bfea46cea38340202150],
pack [0x2c423b5ac142005e7064a548011cbb51a8400bcffaee6614a0000dead864208000c26bd194c20004000afd9b2a9000005dbe03def64a4890051fedf6e25000ed7f9409f4417d72fea90200cab3770a5000ef8db3dc204143dc6e7f52140065f4417fca047f6ddb802143a6db3dc204143dc6e7f52140065f4417fca047f6ddb802143a6],
pack [0x3680303756c2003de7a9c7d40199f6c2580087b7cc53a904200007372c9080101039ef98a7520800010e6c890a900000559f1e02c00a4090077437eaf01800f445a44e6a40f35e01290200b71ed68a5000b6531f5e2041437a8be09214005ace40f1d247c6b7abc00061d031f5e2041437a8be09214005ace40f1d247c6b7abc00061d0],
pack [0x18c20f49a700044293d200a608654910a040084812ac4210000008c85024008000421025582400040011927490004002204001a52d200000000bda1d020000193a600794038c2d6900000035ad29000000589caca0000000a0a5948000001b30098e300339da7400200266caca0000000a0a5948000001b30098e300339da7400200266],
pack [0x2000000000000000000000000000004000000000000000000000000002200000000000000000000000000000000000000000000000000008000000000001000000000000040000000000040000000000000000000000000000000000004000000000004000000000000000000000000]][x]?).getD 0) (groupPaths 7 (width 13992) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x7e41566e24000660240077fbbdfffefffffbff7fff5ffff1ffffc40c0005fffffff5ffff1ffffc20c200bfffffeff7d7b59f3fffdffffffffff3c1fdfdb87fffffffdffffffffffe0e3180f90ff7fffffffffffff5ed4c6081000000006f814a007fd6fff7fbffebc15ffcb87febfcff7ffffffffff83801f7e3ffffffffc71c083400000000dfc0eb0023fba2ff6faffffffffc27ed191fdffff7fbfffeffffffdffffffffff0efffffffffffc1f90559b8900019809001dfeef7fffbffffeffdfffd7fffc7ffff10300017ffffffd7fffc7ffff0830802ffffffbfdf5ed67cffff7fffffffffcf07f7f6e1ffffffff7ffffffffff838c603e43fdfffffffff,0xffffff9e0f7fedc3fffffffefffffffffff0703c07a86fffffffffffeffffffaffff8ffffe1c01005ffffdffbfffeffff8ffffe2c00002fffc277d0b1e00e20d0000000037f056c008ff58bfdbebffffffffffffff7fffdfeffffbffffff7fffffffffc3bfffffffffff07d50409a4006789a400077fbbdfffefebbae0310200000000fb045400ffadffeff7fffff5e0f5fe5c3fffffffbffffffffffc1c00dff1fffffffffffd7b531820400000001be052801ff5bffdfefffaf057ff2e1ffaff3fdffffffffffe0e007df8fffffffff1c7020d0000000037f03ac008fee8bfdbebffffffff09fb4647f7fffdfeffffbffffff7fffffffffc3bfffffffffff0,0xf87fffffffed5ffffdbfe17edfffffe1bffffffffffdffff7efffffffffff0798c114a018213c18228bf7ff1fc45f3fffffff5dd70188d000000007f822600577dfff7fffebf3fffffe2590c57bfeae0bfffffbffffffff87fffdffffffffffe0e6001401fdf801f06ffe2ffffdfffdffffffe1fbffee9efffafc1ffffffffedfffffe1bffffffff5ffffffff85ffffffbfffefdffffffffffe0f31822945e0c114030427eff1ffc8afffffebf000fc1ff9fffffffffff7ffbfff7ffdb7d7efffb5f9fffffffffffffffaffffffffc2ffff5ffffffff85fffffd707febffffffd875d7ffc000055040b06502c1defffe07ffff7e007f817ffd7755ebfffdffff,0x7fffeffefff1fbffff6ffebfad7f5ff0846000000ffe077bf8000d7ff37ff77ffffff87dffffffe1930000700001ffffcfffffffffffc0000fffff7ff7ff8fdfbfffffc01c144000000000f8180ff0303200000001fe09b801c06026000000005fc197003fffffdfff7dfff7dffffffe1f7ffffff864c0001c00007ffffe3f3fffffff5dd7018a9000000007f8226007fffd77dfff6ff7fffffe2391fec57bfeae0bfffbffffffff87fffdffffffffffe0e1801801fdf800f06ffe2ffffdffe9dfff77c1f7fffff]; let hi := pack [0x1868991c1e901881301800440000000000000000080000800003bc1980a000000080000000003de29804000000008004860c0002000000000083002004400000000200000000001f1c00306f0080000000000000012301d4078c00001100231a00029000804001030a001040014030000000000000487fe001c0000000038c3e003f1060000000110c4000459001010000000031802e00020000804000100000020000000001f00000000000000061a264707a406204c0600110000000000000000020000200000ef06602800000020000000000f78a60100000000200121830000800000000020c008011000000000800000000007c7000c1bc02000000000,0x41808002200000000100000000000f8c401857900000000000000000040000000001e2f8c020000000000000000400001d1f0c0500029802c401f71800fc001060000028302000a64004040000000000000080002010000400000080000000007c00000000000000221a061031987641e090004400000000441dc080f000c002040383080052001008000008180a00820000000000000000000243ff000e000000000000048c07501e30000044008c68000a40020100040c280041000500c000000000000121ff8007000000000e30f800fc4180000000443100011640040400000000c600b800080002010000400000080000000007c0000000000000,0x400000000002000020000800000000040000000000200008000000000000806000884300c8c30011440000803320000000000200c60007800000000014180000000000000404000001ca6600840000140000000000000000000000000000001001fc00780207fe0f8001500000000000000010000000010001022000000000000000004000000000000000000200000040001000000000000100c001109218008b001a1800080025500000140fff03e006000000000000000000000008081000420200000000000000000000000001000000000000002000002000014000000200a200038001a21860192c00600000080000081fa807a8000088a1400020000,0x400000080000000000009001800000000008407c002000400000000000400000000106c00318c00c60000000000000000371b400000000000200000000038e0001f800000000000000c4000e000000000040600318000f0000000000020c000000000000000000000000100000000041b000c23003080000100000000000200c60007800000000014180000000000000000000001cc66000084000014000000000000000000000000000008187180780207fd0f80019000000000200008220000000]; let ij := (mergePlanes (inflate 7739 5412 (minus lo hi) (lookup2 5412 7 1325 8 [ pack [0x3],
pack [0x47],
pack [0x38],
pack [0x7f],
pack [0x16],
pack [0x31],
pack [0x10],
pack [0x6f]] [ pack [0x5a],
pack [0x2a],
pack [0x5],
pack [0xff],
pack [0xbd],
pack [0xbc],
pack [0xb8],
pack [0x47]] [ pack [0x2a0a40695018c2f400000f73d38799297fa3fd336f85ffcbf82bef3015052034a80e8d00000177ee3de7b9ceb58927fff8000fffaa7e9f153f6f8400027ffffffffff905414810950504e37d03f022083e1fffefa026feff5000a007e1ffcf1e3f40860c000000ebce1f7ffffbc1fffbffe7fbc9fc1fffffc8541481d2a0fbfeb980077da7bdcf4e1e64a5fe8ff4cdbe17ff2fe0afbcc0541480d2a03a34000005dfb8f79ee73ad6249fffe0003ffea9fa7c54fdbe100009ffffffffffe4150520425414138df40fc08820f87fffbe809bfbfd4002801f87ff3c78fd021830000003af387dffffef07ffefff9fef27f07fffff215052074a83effae6001df69e,0x3f1f75f56ea7f807ffff7ff8288941ef4f0fb8fffffff7ffd7dcfceef6e73fffffeaffed3d1fed7e776e73ffef77ffbfef475ed3daa52454abfef9fb79c7ffdfff080004fffe7d5f73f3b8db9c7d50d6bed61e380efdffcff69bebbff7b4f57fa3fdffef124fff79f60000aff7b4f7ed6116aa16d47ede71fff7ffc200013491df56f550777d5470e8dab53bf7ffbffef4c9dfffffbc1ffedfff3e9fcfe0fffffe6a52000f5407dff3007b4f000017e1ffcc7c7f40860de1fffefa027ff7fe800500003ffe1fd3ef87bb58927fff8000fd7faa5f9f152fef8400027ffffffffff954a40011540523e07d03f0480839933c52bfd1fe99b6bdf0bcff7f05ffffe0,0xfde3dffbffffffdfebfa20ffe01f0fc7ffffffb27ffffffff8a401a80f1ff715ff7c787fcf08eda71eeddfa3ffffbf1ea9fed89123f3efc067ffffff85043ffffffff14803501e3fee19f4043ff7cc09d8d2bfc02f8a043eff0efdfff879dafb800f11fba9ff6fff8a948001d5006a6fdf021000047f8110010205201501e8e8000398f553fa8f73ff7fd00000400027fff3e80a8290025403ead0d4200004e80ffffffff],
pack [0xeb7b6f1b5b802108112c10b2028591080003ff102005dfc9e0000015f5bdb78dadc002822582963e3ee7bd4c57418ffff85c5eae5512a1aa8970d9fffcfffffffffff2781e13e720785fe3ff1ff3ccf3fe556bbb6ff6fbf3b7ffd311a5bfef1e3f9ffece005846ebca101f001bc4183bf007bbc9f44180005fd6f6dff6b7e20ea07ff8825842c80a164420000ffc4080177f2780000057d6f6de36b7000a08960a58f8fb9ef5315d063fffe1717ab9544a86aa25c367fff3ffffffffffc9e0784f9c81e17f8ffc7fcf33cff955aeedbfdbefcedfff4c4696ffbc78fe7ffb3801611baf28407c006f1060efc01eef27d10600017f5bdb7fdadf883a81ffe20961,0x321b51156ea00003acf84b082089012f400d28f9dadf200057dcfcee36e70bf8b8aa7a12c2963d7e77ee775afaf7b7fef0b8a12c2b252554dbfffb7ef5874efb69b3fff9aabfd35f73f3bbdb9cf6a87bfad7fffff0941148f68a2b5f384b0e7fd3cf56fa831aafd57c85c54f384b0dfb5014aa8496dfbd61dffedbecfffe7491dd56e55677755ffbf8d325425062ae71748901f001bc4182df803c9fcfa20c0002eb5b7fff56ff1040e584b0858471a5bfec7c7f9ffecfe556b7b6ff57df99bffe988039b51fe3efc6957418ffff85c5fa58d512a1aa8970d9fffcfffffffffff20109ffe601f87ff47f1ff393f3f91238120001ff8812a000b8ff3c0000002b,0xfde35eebfffffa586af200dfd79a07c3fa7effb775f9ddb9cab6feade71e17fdff7c7fee3ffceda51aaddfa1fff4b01ea9bcd01103e3efaf43f2b6d4ad752bf3bb73956dfd5bce3c2fef0bfc11c208018052000008aaf51eb900000f8069da7a5e8a10b1a1b60000aad6dffc55be02614205e04b0a394000200ebdb7f5ba171425844060543057b3ffffedfffd9fffcd6dbe9afadedbded6e7ddb8abc3cffc17ffa7b4f7e],
pack [0xeb7b6f1b5b8f3c000000003ffefc6af700201f7ee002c4b440028215f5bdb78dadc7f20000017de1dc5cf8bb9d1f67c000000159826fdf01368f0000007ffffffffff0000000000000201d05e3fc00003a5febbb6ff6fbfbb7ffdf11e1bfdde7d700863c000001ff7bf7ff01f4c5effff1fb94b6545effa75fd6f6dff6b7fdf7fe7ff8000000fffbf1abdc00807dfb800b12d1000a0857d6f6de36b71fc8000005f7877173e2ee747d9f000000056609bf7c04da3c000001ffffffffffc00000000000008074178ff00000e97faeedbfdbefeedfff7c4786ff779f5c0218f0000007fdefdffc07d317bfffc7ee52d9517bfe9d7f5bdb7fdadff7dff9ffe00000,0xcd64a2156ea000014487b4f7f776be2f40073f1e23f3c00057dcfcee36e7153747527800013bed7e776e735aea084801000000001e7ffaff8bfef97a58f8b10d96000000aabe515f73f3b8db9c0d57d6bd561e080f6beeb7097df7bdf00004efa77d56ea3ecaaf50a20000bff00005e9e7fff57ffc5e963e2c43658000001b6e33b99ae998cee074efacdabdaf9d51b07fbf7ff01f4c5effff8fdd64b2a2f7fd3aeb5b7fff56ffefbce58000000019e1bfdf97b700863da5feb7b6ff57df99bffef880074ae1ce9b9d69d1f67c000000edf7827f5f01368f0000007ffffffffff0000000000000002b85e3fc0000277ec5ed80100fbf73ff005b12880000002b,0xeda1c7bb77e8fdffb6f6fe4417ae797e9f76f7f7f5f9ddb9cab6feade0ffefffffffc7ff3ffcfdef7feffffdeffbffe356bd3beeeccc912f4efab6d4ad752bf3bb73956dfd5bc1ffdfef0007ee3dfbf67bad800010aaf51529fffff0004625045e9e7ffe57ffc000aad6dffc55be3fffffe5e80004efbfffdff6bdb7b5b8000000039f9fabcf8d1ca42a85ff7c0000056db28afadedbc6d6e06ad7d43fcef70008584b100]] [ pack [0xf6ffe15068fe00ee000d0000000ee00000098be15068fe003c0000ffe00fe004b17ff00ffc3f000ffffffff1f1fffffd31001fffc005c17fffffff83ff800000584b080000000000000000ff07c8dffff820281000a2f08a60003a007ffffffffff1fc7801ffc0f01ffc0001d0ffffffffffe3f8092fc9b6101408018ff07c8dffff801e03ff80003a1ffffffffffc7f0125f936c202810031fe0f91bffff0],
pack [0x1fed7bbe020c94f6c02150680000ee872d7fb5eef1101052698821506800000156aa0000001004b100000b0b40596838681700008681c2cec000003f7a3ec1c340b800000000005844f4000b77ee77fe0000000010000003dfd7eedba2108a000004005fb9f9df6e716c061000000d0000000020bf73f3bedce2ddb921c9b1efebf7400000010000000001a00000000417ee7e77db9c5bb72439363dfd7ee800000020000000],
pack [0x201f00009001eaf97001f11780280000001100f8006741eaf97001f00000000000000034e800004f43f0007c797e8f1f1797e3ece801fffff023ebe3cbf4783ff80000027a4f407e007e0000000000000000000005fc22e805d0f75800004001f21e19e48704c000000000000000000203e43c33c90e09806d036482fe117400000000000000000000000000407c87867921c1300da06c905fc22e800000000000000]])) (inflate 7739 913 (minus hi lo) (lookup2 913 15 123 20 [ pack [0x3957],
pack [0x4002],
pack [0x183],
pack [0xe08],
pack [0x2740],
pack [0x33c4],
pack [0x486b],
pack [0x5fbb]] [ pack [0x472ae],
pack [0x2d406],
pack [0xeee16],
pack [0x1a0],
pack [0xaa0df],
pack [0xf65c3],
pack [0x83001],
pack [0x7dffe]] [ pack [0x188370f03ff8ff9ec0ce1c11fb99438caeb5c1c39b289a00c4f004610384699cd081f42f0526107a9805ef3be6ffa71ce26c1200f8c7f39f5f4fcf93f13fede0e780110f9c6fdeff3ff18f8e5297dff709ccffc0ff01fc0fb7eff21f38dfb19c6b831f1ca5002be81399e781fe03f81e6fcf6],
pack [0x100010b001f0038000ca1410001fffc3fe35c8ef8cd8ba80c43ffa67ffffd1f8689b2dfbefe66f8ee61fbff807429784e40c00be98c0e109e0703e90c000000019129dcc0747e17e35cf8c0f188035f4b90f03a3628ec40fa077b3980e8fcefe7fff181e312fffef721e1f46c51d881f40ffe],
pack [0x4c380bd000700677000174e1cf95180be3dd693080fc730203820792000409847e522a1113e0d8281600e3ff888c874e00f81bef8c7129f40400f930fc1965f186d71cc0747e7793fff83814a17fff7b8c30fa37a8cf000807c73980e8fc2f06b9f070294006be971860746f519e00100e86],
pack [0xcb2c0000000000194a0001951b0be35e08308088a00003aa1e17c7bc098408125f1cba60d8280821ef80035800fe64f93be98c0e1095f400e90fec0121f186d700000000631ca718c0e109fdff7490c0f1c8573c80097ec7000000000618083181c21102be8921806390ae790012fc86]] [ pack [0xc8e78380acff7e73ee39cfb9c],
pack [0x37c145dc1f5dfe3fe7ba4000190000c],
pack [0x370000c81701a0131887fc19e1f0670],
pack [0x300011be9c04080004180007e0001f],
pack [0x400220020000000000000000]]))); let yx := (inflate 7739 913 (minus hi lo) (lookup2 913 7 153 10 [ pack [0x30],
pack [0x0],
pack [0x30],
pack [0x0],
pack [0xa],
pack [0x48],
pack [0x1b],
pack [0x75]] [ pack [0x1ad],
pack [0x80],
pack [0x16f],
pack [0xc2],
pack [0x397],
pack [0x5d],
pack [0x21],
pack [0x3de]] [ pack [0x1bbf73f2e948ff9ecffe7cb1fb80138cbff7e1c3fb289a4fdfc824617fffef9fd081f5ffcfa79dfb9887fffbe6ffa71319b06cff673ffff61fcfc16ff13fede0ff8010018020003600400f804280000041c000401800340fa04000030040006c00801f0085000000838000803000681f40800],
pack [0x133c03b2fff800000f3074a000000180af77e08368088a4f1b0000615c7bc68340812571cba1800380821efbe6ff871319906c4107380c601fc0006c30000000000012327898188200407ffef7e001f847fcf300180037ff7fc38c64f13031040080fffdefc003f08ff9e60030006ffeff871],
pack [0x108300b2fff80006400014a018800180af77e08008088a00003280615c7bc09840812571cba6000280821efbe0bd8714864c124060c7f3960049c113c109e4606280010c0447c04a35c00f804280140441c000807b00f7ff7fe78a18088f80946b801f008500280883800100f601effeffcf1]] [ pack [0x19c17f46be7800dc001003ffff0c140e260a071],
pack [0x6008346a187ff21af6f18ffef4008000004000],
pack [0x60083ffe100002250ace40000cc1c0e060e070],
pack [0x103e00000000000000000000000000000000000]])); Veto.mk 7739 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x7,0x0,0x7,0x0],[0x3,0x3,0x3,0x4],[0x5,0x7,0x0,0x0],[0x0,0x0,0x7,0x7],[0x4,0x4,0x4,0x3],[0x0,0x0,0x0,0x0],[0x7,0x7,0x0,0x7]] [5]) (let caps := (lookup2 1411 7 198 13 [ pack [0x66],
pack [0x6b],
pack [0x14],
pack [0x7f],
pack [0x4],
pack [0x44],
pack [0x68],
pack [0x4],
pack [0x6c],
pack [0x4]] [ pack [0x194],
pack [0x41],
pack [0x1038],
pack [0x11bd],
pack [0x442],
pack [0x1ccb],
pack [0x608],
pack [0x1422],
pack [0x1fab],
pack [0x1040]] [ pack [0x7022000f15a787ffeee74b5c5933c000043cba70070c001aaf83220368001d12f1c480b72ef7796ee506001aa5936205fdaa4fff767a217bafdefa41791d40006001b258b5205fdaa4fff773c03abefbefa42511742015bef03bff7cdc7600720ef07c1172117ffe59cf5bc36f7f8ad00e0aec0295762c87dc5eca20ab0abb21fd17b3fcfa673786bef7ff2741d801bcc09f0110778a20ab0abb21fd17b3fcfa673786bef7ff2741d801bcc09f0110778],
pack [0x177ff08008185ecacc00000000007ffc000000387f7ffd080000e1dffffc800010387eeacc000000117ffd080000e1efbbbbfe4780027e3dfbef000000000017ffd000080e1fdbbbbfe478000bbf1f5560000000000df79e87bddf00000007b0e00701160117ffe000000c3fb77c0000200effe840001856a1cebffa002006156873bfc00000187f6f7ef81000001ac009c0158700bffa002006156873bfc00000187f6f7ef81000001ac009c0158700],
pack [0x286600f8aa9982121ba800200088a00038c2058c07fc0031905c921e900028e40d188758fba802900b6600319048921f05880e0bb800e17a0801c40400020506600309058a21e25880e8bb800c22bc0298408a020000001417bbaf98000000620200e010c01153fe002084c2972540000200ec038c895286b413ea20e4a644a1ab04dbfc040089854e5526810000018800b80110100a20e4a644a1ab04dbfc040089854e5526810000018800b80110100]] [ pack [0x380887f29e1fc0828603ffcec00e01bfcefc0001bfcefc00],
pack [0x308990c721c31c01c82144039f596b280391f24b280391f24],
pack [0xc3760b18182c601828000c001c5eabd00013c00bd00013c00],
pack [0xc4060202400800400e010020000100002040000000204000]]); let marked := pack [0x200000000024020000000000000820800000000000000000000000004000000000000000000000000820800000000000000000000000004000000000000000000000000]; Trim.mk 1411 [caps.take 5,caps.drop 5] [ pack [0x10e000ffc281f3d181c44687812240003ffe850075c0003ffe14039380003ffe8500e4f041c444c3026e003ffc000351c0660900f185e170041002098269a0064003ffc1802d1e1e809000100c00a88000a004e1000034208031aa0200e10006cd0ae9531010f801fff00248e09f10b006f09801ffe000d1e00000007fe6003d586f0003ff00029181086829608880035f1274800240007fe6003d586f0003ff00029181086829608880035f127480024],
pack [0x66ae00bbfbbff3f3f5efcfebac5048003ffffff83fc80037bbddf3c248003fffffecb7f3f5ffdbf55eec0037bbddf36565ee4d3df85df15e2cd3ef176e9ebf86e0037bfdf72fb64884cbff7a6d06be5bfde7bf9fe6c3019697b3ef1df6bda404fe52a554bd6a8601fffffb6deccfefbf17b5d001fffffc977411d6007fbffbb7ed7bf003fdfffefeb9afbe5fbfec18097f39fc319a46007fbffbb7ed7bf003fdfffefeb9afbe5fbfec18097f39fc319a4],
pack [0x7e4e00fffffffffffffffbfffbfff8003effbffc67f8003ff7ffb19ff0003fffffdc67fd7ffbffdfff6e003bfdfff19ffde805dec7e6d97f8f5dddeef36fef5ee003bfdfff19ffde805dec7e6f7ebeeb83fddef7e6db35bae7b6fa67fb7dbb0601e8dfffdffcfe01dfffff73fcd73ff7ef7e1801dffffeeffc7386007fffffbfff77fc03fffffefff9afffffffffffeaf3ffffb7fff6007fefffb9ff146403ff7ffee7f9affe7beefcba73f4f7ffb08e2],
pack [0x7ee400fffffffffeffffffffdffff8003ffffffc7ff8003ffffff3fff8003ffffffcffffffffffffffee003ffffff3fffdee4ffffffff97fafdffffffffffffee003ffffff3fffdee4ffffffff7ebefbffffffffffff35bef73ffffffffffff6fffffffffbdefe01ffffff7ffcdfffffffffd801fffffefffdfff6007fefffb9ff1c6403ff7ffee7f9affe7beefcba77fcf7ffb08e26007fffffbfff7ffc03fffffefff9afffffffffffeefbffffb7fff],
pack [0x7eee005ebfffef3fff7fbd7e7fddb8003fd5fff45b38003defff737ff8002ed5fffcfb9fff7fbdffffee003dc7ff73fbbc8846ff7ffef97fabcffffbffff5ffee003c73fff3efbd6e47fffefff7ebefbffdf7ffeffff35be77bfffffff5efff633fdffecefeefe01e7ffff7f7cdfff7fffff5801ee7feeffddef76007ddfff3ef714fc03e3fff4fbf9abfffff7f7ff9fad6a55b7ffb6007ddfff3ef714fc03e3fff4fbf9abfffff7f7ff9fad6a55b7ffb],
pack [0x1e0e00d83fc1ee3c7e10f07c7afff8003cc1ff806b30003983fe03ae70003cc1ff80eb1dfe10f0beff64003983fe03ab398802c20622c957830dd9e211074f7ee003803fe03aa380e0242feffe7ebc20bb3c6316fffc0108673effe5891edaf000e545cccee69601c00fe17518c22c50e30c0001cc1fc0ed89ffe600701ff0324e007c0380ffc4ea71af9fd39ef77ffc80fd5336edb600701ff0324e007c0380ffc4ea71af9fd39ef77ffc80fd5336edb],
pack [0x76ee00fffffe7fffffffffffff55d8003ffffffc7ff8003ffffff1fff8003ffffffc7fffffffffffffee003ffffff1fffdee4ffffffff97fafdffffffffffffee003ffffff1fffdee4ffffffff7ebefbffffffffffff35bef78f7ffffffffff6fffffffffffefe01ffffff3ffcdffffffdffd801fffffe7ffdfff6007fffff9fff7ffc03fffffe7ff9affffeffffffffffffffb7fff6007fffff9fff7ffc03fffffe7ff9affffeffffffffffffffb7fff],
pack [0x1ee0007ebebdc331ff4e877615eba8003ffffffc5ff8003ffffff37ff8002ff5fd78d893ff4ea7bb8aee003ff7fbf37fb48e4e3ffffff1782883e75dfff755a64003ff3f9e365b1ee4fe1f819d78aaf07edbfbea192f34bc17bbffda7fc265f6ffbffa2be21478003fef9e4e8418d3cf5ec3d801bfff7edef5ef36006fbfffb7af7bfc007cffbc9c482791c7197b77fc42bd8a37fdf6006fbfffb7af7bfc007cffbc9c482791c7197b77fc42bd8a37fdf],
pack [0x6a0e00bbbbbba333f5edca6a7cbe60003ffffffc3ff80037bbddd2e248003ffffffcbffff5eddab57fe40037bbddd2e569ee4fe1f819e957afdff7b70c96bffee0037bfdff2ff6c8e4e3fffffe06bc1bfce6ab9ffff40106f7bfffbd84bfdff0fe12ffbfdbde140038efdd5e940048c4aa8a0001bddffabca9ffe0006ffeeeaf1a7ff8007ee3ba9d480140a55118c06afbffef87f590006ffeeeaf1a7ff8007ee3ba9d480140a55118c06afbffef87f59],
pack [0x784e00fffffe5eef3f3bb9fdfbfff80034db36ec46500031b4dbb11ed0003dff7ffc5f6fbf3bbffeee6e0031b4dbb11f25884fff8f7ed1782f5fdd5cfb7f5526e0031b4dbb09f25884fff8fbee06befb83e68e9ff6f43086178f77fcdcf665f6fffda557f7bc0601ffffff3ffc4feebcbdbfd8018dbb764eb5ff36006da6dd91ab7fcc03fffffe7ff8817fbef7d7cdf5f6ea55b7fbe6006da6dd91ab7fcc03fffffe7ff8817fbef7d7cdf5f6ea55b7fbe],
pack [0x6ce400fffffe3dded3ff7fbbcfbbb8002ab6addc27a8003ffffff0fdb8002ab6addc27d873ff7bddffe4003ffffff0fedcee4e1ffefbf94fafc1fef77d9afffe4003ffffff17edcee4e1fff7dd78a64bff5fff7b7d2f05bef78600efff7fbf7000f79efcbd6afe0155baf72378dfff7bfd7fc001fffffe377c11f0007fffff8ff704f802d756ee67b1affffeefefbf9fad67bf8007d0007fffff8ff704f802d756ee67b1affffeefefbf9fad67bf8007d],
pack [0x7eee00ededde1ccf533f7ffdffddf000196e5bbc1ff8001add6ef07db800196e5bbc1f6ff33f7ffefeee001add6ef09eddee4fff8fffd94fa8dfeeefffffefdee001add6ef11eddee4fff8ffff7ea6fbfdfdff77fffb35bef782008fffffff86ffff9eabbfeef800cb75ef33fcd8fffb5d7f5800d6edde275dff360036eb7789f57fcc01af2dde67f9af91feefff7ef7ff67aa37fff60036eb7789f57fcc01af2dde67f9af91feefff7ef7ff67aa37fff],
pack [0x7eee00fffffffffffffffffffffff8003ffffffc7ff8003ffffff3fff8003ffffffcffffffffff7ffd8e003ffffff3fffdee4fffffff397fafdffffffffffff8e003ffffff3fffdee4fffffff37ebefbffffffffffff35bef7bffffffffffff6fffffffffffefe01ffffff7ffcdfffffffffd801fffffefffdfff6007fffffbfff7ffc03fffffefff9afffffffffffffffffffb7fff6007fffffbfff7ffc03fffffefff9afffffffffffffffffffb7fff]] [(inflate 1411 12 (marked) [ pack [0x1ff],
pack [0x0],
pack [0xf00],
pack [0x0]]),(inflate 1411 12 (marked) [ pack [0xe00],
pack [0x0],
pack [0xe00],
pack [0x0]])] (inflate 1411 12 (marked) [ pack [0x0],
pack [0x0],
pack [0xf0],
pack [0xf0f],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0xfff],
pack [0xfff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x4babad1aa8d368eebc9ad1ccf1bfffffdab39d62fefba9e7b88a3b54afff74b753cf696e228ed2d92ec51186d92e1b323d7935a399e37db2a363de7f37fffed59ceb17d3f64aefb25bcb753cf796e228ec976288c36c972cd95e39a6d36cb9cfb6546c7bcfff0bffdab39d62fa7ef97df753cf711476ced3b6ced3b696d2eaeb46aa34da3babad1aa8d368efffffb5673ac5fdf753cf71147689571147a7fffec96d4bfb25bcb753cf796e228ec976288c36c972cd95e39a6d36cb9cfb6546c7bcfff0bffdab39d62fa7ed95df753cf711476ced3b6ced3b696d2eaeb46aa34da3babad1aa8d368efffffb5673ac5fdf753cf71147689571147a7fffec96c4af,0xb315d5d4d1b46aa4349b43b979a66b1ce795cdadccd8e38fbbbfffdddab39d62f6b12d2d8a7712a8e8d2a15eaed6ccea4b55f6ca35355c3a6b06bde795cdadccd8e38fb77bffbdbbb6974bcb753cf796d2dc451da5b52db66a77ad18354698c5db9c573bad18354698c5de7fff4bfee75676ace758bfbecad4b44ad2c457575346d1aa90d26d0ee5e699ac739e5736b733638e3eeeffff776ace758bda44243489dc4aa3a34a857a3f6ca35355c3a6b06bf794db6b8eb70dffdeeef7fdab39d62fb5673ac5ed52ad12bdd14ad5971d56857fbca6db5c75b86fb3199411833fb6651a9ab2e86a6b06bd0ffff74b6a57ff753cfa5d4f3dc451db3b4edb3b4eda5b,0x7b797697753cf753cf71147711476e72355172ce713b7f66a75a71c6d2b55659786cc8f5d23551cc74577f32dffec7fffeffdff7bf6f2de5bcb696d2da5b2b65d92b64bb65db2f1a50aa8c128f7ffffff73ab3b9d59dceacead17f6962f3796ea79ef2da5b88a3b4b0c2ec9764ac36647ef993547bcc5dc6942aa304a3de6fcfffffb9d59dab39d62ffde5bcb753cf696d2dc451fbcadb2ed97ecd4ebef993547bcc5db65fbe64d51ef3177cffffd3fee75676ace758bffefeffbdeff7bbb74ba5e5ba9e7bcb696e228ed2da96d8a230d86cc8f1a50aa8c128f71a50aa8c128f79fe6ffffb9d59dab39d62fefb2b42d12b4],
pack [0x2fded62c4c64b276684c194a251bfffff392952a7dfe8cabe8cabeceffffc6fd1957cdfa32af9bf0bb88922370bb321a6cd09832944a37d23129eeee5bffff9c94a953f7fcefffe37e6fd1957cdfa32af85dc44911b85d988d3664c4192a1286fa46253dddff2dfff392952a7effadfffd1957d19575841b75841b7c5f8bf7b58b13192c9dded62c4c64b277ffffe7252a54fbfd1957d1957d9dfd1957efffff8df96ffe37e6fd1957cdfa32af85dc44911b85d988d3664c4192a1286fa46253dddff2dfff392952a7effadfffd1957d19575841b75841b7c5f8bf7b58b13192c9dded62c4c64b277ffffe7252a54fbfd1957d1957d9dfd1957efffff8df96ff,0xe6deef6b6259b13a596595efbb7aae29ed26982755714d17fffffffff392952a7d959b5f57bd5e6ab9b66b3f9f795753adeeec53911194a921523fed26982755714d17fffffffffffcdfde6fd1957cdf9bf4655f37f8beec236dfea95263b551eeaa59adfea95263b551eeefff6dffb552fce4a54a9fffaff3eceff7937bbdad8966c4e9659657beedeab8a7b49a609d55c5345fffffffffce4a54a9f6566d7ddef579aae6d9acfe7ec53911194a921523ed278a329a6258ffffffffff392952a7e7252a54fb3bfb3bfb667c58e534e32e3f693c5194d312c7ee3326772fff6cc9f1b1e4b9d9c65c7f3ffffc6fd37fffd1957ef4655f4655d6106dd6106df17e,0x7fcdfcdfd1957d1957d1957d19575921589851a124906ac236eeca82189302886cc869a36158994a9963be54effe96fffffffffffff9bf37e6fcdf9bf37ebdd770bdc2ee5772bbbd62c4c64b27bffffffdaa97ed54bf6aa5f9f3ffb92a6bcdfa32af9bf37e8cabe6f98bb85dc2f66434dbc2852629151eef58b13192c9eef795ffffed54bf392952a7ff37e6fd1957cdf9bf4655d6af72bb95d5846ddbc2852629151ee576f0a1498a4547bddfffdaffb552fce4a54a9ffffffffffffffffc6fef37e8cabe6fcdfa32af9bfc5f7112446cc869bbd62c4c64b27bbd62c4c64b27bbbcb7fffed54bf392952a7ffebfcfb3bfd],
pack [0x81e7dbf7713edd1f07f762379ac7ffff844c229510785010871548200fff0810a0211021c5522046063e2f59c607c5c19e0feec46f358ccd44947d1e8ffffc226114a883f181c78c08010a0210021c5523031f17ace303c3608f8f7b6097cc7199a8928fa3ffd7ff844c2295107e2038f0a0210e2a983b60183b6011022079f6fddc4fb747e7dbf7713edd1fffff0898452a20f0a0210e2a906010e2a907fffe302381f8c08010a0210021c5523031f17ace303c3608f8f7b6097cc7199a8928fa3ffd7ff844c2295107e2038f0a0210e2a983b60183b6011022079f6fddc4fb747e7dbf7713edd1fffff0898452a20f0a0210e2a906010e2a907fffe302381f,0x8c43f3efbf6fddcecff6ec7ff44985e650f876d2132f34f1111fff88844c2295104a008120e0a115020914840f8dbb9ce63fc1bceaeae1c5d6bd48d0f876d2132f34f19339ff9c91110208010a02100220438aa4409a07c1d403c6f7eb8967aa7870ac47c6f7eb8967aa7d1fff97fc0829211308a5471e0080830082390fcfbefdbf773b3fdbb1ffd126179943e1db484cbcd3c4447ffe2211308a5441a892862382845408245210bc1bceaeae1c5d6bd4c0f9659c3159b63fce6673f844c229510898452a208020c0303f972e7862b9db8e07cb2ce18acdb189ced8ccd8be03b64c4c5b030531b3086ffff081140fff0a021042808438aa60ed8060ed804408,0x790031030a0210a0210e2a90e2a983dfeee38f7bdbed9c1d403d1f7d614eed369f1706783feee237ceb8fee93fff69fffe7fcff39f2004008011022044080700c607181880c407cdbf7713edd1ffffffe04149020a48105240853f029505002140420044087154881e306303181f8b833c6f7eb8967aa7f36fddc4fb747d1fa3ffff020a4844c22951fc008010a02110220438aa6001c40620383a807c6f7eb8967aa7880f1bdfae259ea9fa3fffe5fc0829211308a547fe7e7f98e7f31110810400850108011021c552204d03c7c5eb3f17067cdbf7713edd1fcdbf7713edd1f47d1ffff020a4844c22951c7802120c020],
pack [0x41e7dfbff8b7fcdf8efff19ff9f7ffff86f719f3d678f9768d8328fc1fff1c11f2ed082360ca1045062f07cdc50787b11f1dffe33ff3ecdbe2737f5faffffc37b8cf9e83f040c78608c11f2ed182360ca1831783e6e183e1f8cf0ff7f35fbded9b7c4e6febff47ff86f719f3d07e1818f1f2ed1b065e1ff19e1ff190821079f7effe2dff37e7dfbff8b7fcdfffff0dee33e7acf1f2ed1b0651d831b06507fffe1820c0f8608c11f2ed182360ca1831783e6e183e1f8cf0ff7f35fbded9b7c4e6febff47ff86f719f3d07e1818f1f2ed1b065e1ff19e1ff190821079f7effe2dff37e7dfbff8b7fcdfffff0dee33e7acf1f2ed1b0651d831b06507fffe1820c0f,0x8301f3edfbfeffec2dbfe37df026439e41ddefed8c9cf3cd111fff8886f719f3d1ff37bbede1f7eff1e7f3f42fcdddfec737d1ee7f7f7872ff8fe8c1ddefed8c9cf3cd9339ff9c91108208c11f2ed1821046c194209907f0fe33e6fdffc5bfe778bc1f37e6fdffc5bfe77f5fff47fc261f21bdc67cf71e01868ec1820c07cfb7effbffb0b6ff8df7c0990e790777bfb63273cf34447ffe221bdc67cf477c4e6d9787dfbfc79fcfd03d1ee7f7f7872ff8fed1dcfbef0cbf8fbfce6673f86f719f3d0dee33e7a3f063b0747bcfdfbe197fc7ee8ee7df7865fc7d87bdfc23c67e8f7f3fbfbff0f2ff8fe80ffff1c10e07ff1f2ed047cbb46c19787fc6787fc64208,0x791830831f2ed1f2ed1b0651b065e3fbfff1e7fff9ffdf0fe33e1feff3afdf7dde1ec47c7bfff19ffe7efffbbffee5fffe7fcff39f2304608c10821042080700c3070c1860c307cdfbff8b7fcdffffffe130f90987c84c3e42813f01f3c11823e5da304208d832841c2061830c1f0f623e6fdffc5bfe77f37effe2dff37f5febffff0987c86f719f3dfc608c11f2ed0821046c1978c1c306183e1fc67e6fdffc5bfe77860f9bf7ff16ff9dfebfffd1fc261f21bdc67cf7fe7e7f98e7f31111c104608f9768c1082360ca104c83c5e0f9be1ec47cdfbff8b7fcdfcdfbff8b7fcdfd7f5ffff0987c86f719f3dc78060a3b060],
pack [0x100000000000004000000000003ffff8000000010780000800008000fff001000010020000200400200000040020000080000000000040000000c0e03fffc0000000083f000c7800801000010020000200100000020010000040000000000008000000181ff01ff80000000107e0018f0000100001000001000001002004000000000000100000000000007ffff0000000020f000010000100010000107fffe002000f800801000010020000200100000020010000040000000000008000000181ff01ff80000000107e0018f0000100001000001000001002004000000000000100000000000007ffff0000000020f000010000100010000107fffe002000f,0x800080000000000000000000300000004000000000000001111fff88800000001000000100200000000000040e0000000000c00000000000000008c0000000000000019339ff9c91100208010000100200400004008000800001000000000000080000010000000000000c0fff01fc000020000000071e0080800082000200000000000000000000c00000010000000000000004447ffe22000000004000000400800000000000103c0000000000000000c00000000000003fce6673f800000001000000002000200030000000000000000e0000000000000180000000003e000000000000000000080ffff0010007ff00001040000400004000004000004008,0x7900300300001000010000100001000000000000000008000008000000000000080000200000000000003e000ffe00fffe7fcff39f2004008010020040080100400100080040020000000000003fffffe00001000008000040813f000001002000020040080000801000200100040000100000000000008000000000000c0781ffff00000800000001fc008010000100200400004000400200100000100000000000008004000000000000381fffc0fc00002000000007fe7e7f98e7f31110010400800008010020000200400040000008000020000000000002000000000000303c07fff00000800000001c78020200020]]; let ends := pivots (width 6027) 31 baseCode; let startsPilot := (width 6027) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 6027 startsPilot (fun x => ([ pack [0x11e4000400000404047be000001d023b600000600ffc000106000002900e0fb00000c85c3000722c000040c7f80020644e18002f8a005481c9430000000bf8000186000e98000060a23e801004001fc0000c280001847d002008003f8000185000030],
pack [0x91f4200400000404847fc000001d823f488000600ffc80010600020290078f844000c85c7000762c090041c77a0020644e18000f8a025481c9430001801b9800018e002692400040a23ea01004081fc0000c680001847d402008103f800018d000030],
pack [0xc2f8200400080404840fe00000000007e080000001fc000100008202902d81f04000085dd000642969004ec0f80020042ee800320a025480094300018001f00000800029e8400020a3ffa01006023fc0000c7c0001863d002004141f8000080000030],
pack [0x956c20040008040487ffe000001f83ffe88000607ffc800106008202902ffff44000c8fdf0007f2d69004ffffa0020647ef8003f8a025481e9430001801ff800018e003ffa400060a31e8010020a0fc0000400000187ff40200c047f800018f800030],
pack [0x461c000000080004038c2000000281c4a80000007100800000008000002a7074000000a58000090160000f38820000003ae0003000000000200000000015f000008c00116a00000000c12000000a2cc000047c000001824000001459800008f800000],
pack [0xc61820000008000083842000000201c4e080000070140000000082008029f170400000a5c0004d2169000f38a800000032e00030000200002000000180147000000800316840000001c18000020a23c0000054000003830000041447800000a800000],
pack [0xd7fc20040008040487ffc000001f83ff888000607fe88001060082021027fec44000c8f9f0003f0d69004fff5200206474f8001f8a025481e9420001801f8800018e003ff2400060a3ff2010060a3c00000c7c000187fe40200c1478000018f800030],
pack [0x578c00040000000407f0e000001f83f8a80000607ec8800106008000102a7e740000c0ada0001b0560004fff920020647af8003f82000481e9430000001e7800010e001e3a00006081e3a000060833c000087c000003c740000c1067800010f800000],
pack [0xd7b020000000000083f30000001f83fb488000607e348000060002028007ff844000c8f470007f2c0900013f6a0000605610000d88025001e0010001801e7000010e003fca40006023fca010060233c000087c000187f940200c0467800010f800030],
pack [0x42d800040008040482d5e0000017836ea08000405ac8800106008000102c37740000400980007b0960004e1bea00002004c0003d8a025001e1420000001f8800018e001f7a00006081f7a00006083c00000c7c000003ef40000c1078000018f800000],
pack [0x9564200000080400052b4000000800934880002025740001000002028001fe844000c8f0f0001f0d090000ff120020647838000f8a000481894300018007a8000180003692400040a2e92010040a3d00000c00000185d2402008147a0000180000030],
pack [0xd7fc20040008040487fe8000001f83fd880000607fa8800006000202902fc8c0400088597000640409004fe4500020442cf8003200025480080100018009c00000800029e0400020231e001002020e000004040001863c002004041c0000080800030],
pack [0x800000000000000000a000000020600000000000000050000000000000006000000000000000000200000000000000000000000000000000100000000000000000000000002000000]][x]?).getD 0) (groupPaths 7 (width 6027) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0xffef9ffffffff87fff7ffffffff0f2ffffdfdfffefffbf5ffffffff87f7ffffffff0f4fffffffff37ffffffffffffe06fd705f2fc007f07af5ffffffafafc007f06bf001fc1fffff7f7dfff7ebffffffff0ffffdffffffffc3d3ffffffffcdfffffffffffff81bf5c1bcbf001bc1e97e003f837e007f83ffffffefc00ff06fc00ff07fffffbff0001ff81ffffffeffeeffeff3ffffffff87affffeff0fbfffffffff7ffffffdfff75ffffdfe1fffffe9ffefffffffbffeebffff7fc3fffffd3ff7ff77ff7f9ffffffffc3f9ffffffffc3f7fffffffffffffff7ffffffdfff75ffffbfe1fffffe9ffbffbbffbfcffffffffe1fcffffffffe1fbffffffffffffff,0x2dffffbf877ffdf7ffffff87dfff7dffffffe18a2fffffffffffffbffffffff83bbffffff7ffdf7ffffffff0feffffffffe1e3dffffffb]; let hi := pack [0x100000000000000000000000080c000020200010004000000000000000000000040b00000000040000000000000009028fa0d03ff80f850200000010503ff80f940ffe03e0000080820008000000000000000000000000202c000000001000000000000000240a3e4340ffe43e1681ffc07c81ff007c000000103ff00f903ff00f800000400fffe007e00000010011001004000000000000000100a040000000008000000200080000020180000016001000000040010000008030000002c008008800802000000000002000000000008000000000000000800000020008000004018000001600400440040100000000000100000000000400000000000000,0x10000040408002000000004020008000000010451000000000000000000000000440000008002000000000000000000000081820000004]; let ij := (mergePlanes (inflate 2486 2083 (minus lo hi) (lookup2 2083 15 63 4 [ pack [0x7b5],
pack [0x6011],
pack [0x1fee],
pack [0x7fff],
pack [0x52f2],
pack [0x14e9],
pack [0x1180],
pack [0x6f7f]] [ pack [0xa],
pack [0x4],
pack [0x0],
pack [0xf],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x8]] [ pack [0x79dfa4d1dbafff79f4a22cb50cfffff09ff0a57421aa0d3ff401efffef6be9d536fad29122092431daf7007af3abfd9d3df6bef2a142092828ffea647dffff784e2074240b4a44882490c800007ef4692248910a92486508ba6e071ffea4f0bedfba6e095753a1e7ce53ed5f3daadf7e5428412506400003f7a34912448854924329400a007fbed08b5400001fd1da917ddbbd76e437bea000f3dbcf7957d43f24b488210041600000000ed2fbfcdffef0931802240001803b4beff37ffbc26320109000060079ede7bca90fdf925a6a43c4449096000000004003bef697dfe6fff784c6402120000c00f3dbcf79521fbf24b4d4878889212c0000000080077d,0xf38d423d],
pack [0x189ff4d1fbade862030813004803f00fff5f59fadcf4d28ee5ec01bd0c07e6afb0101bd9b30db60088f7f52a3127e7afb4b0bea94890849208870091000de8631f5fae9ad06f66cc36d80000007ed13248922442249231ff45d10adc89f94b0bb245d15ef80489e7ccc7f76bb4ac00037e3c61b780000003f689924491221124918ffffff08b532f75ff008060ae256e862542895bc8002004f3dbcf7e9f09dcc902ddcef799600000001064001cdbd0c5bcee794600001e819000736ba3179d7bc51800007a79ede7bf4e770e6481539df3b9265600000001400800032000e6d7462f3af78a300000f4f3dbcf7e9cee1cc902a73be7724cac00000002801000,0x2ff7fdf15],
pack [0x9eb15003a0021790095dc14a9600000f600f54f420a20d0111ec0042e227e8d5325a094891049202ad08ffaf3d6ffd9d7df7410d5ebdf6d7d48816e5000217105e20642408252244124803ffff810b96ddb76ef56db79a08386efb5ccca96b3edf786e5fa8b7aabcd457ed5b3daa00012a142092801ffffc085cb6edbb77ab6dbcd1400a0ffbbed08baf008040801a917ddbbd76e4344100057cedf3a64f041ca48318201042a000000011000000042e219118020200001fc40000001458862320100800007fbe76f9d325070e52418941c014906a000000010008410800000028b10c464020100000ff7cedf3a64a0e1ca4831283802920d400000002001082,0xf38d4257],
pack [0x9a800000000ab750000000015f00000000000a090305324550000156ea5011000da4000000000002a80000af35100040020800000000000000880000000ab75280841041a00000000000000000000000000000000000008382000cc332099b0100c2005fa80002bcd4a01084025400000000000000000000000000000000000000061ba0d084000401af00805f51c000000000000000000005ffffffe1a0fa23db7e22111824e000000010240000156ea2420084800000000090000056da8840802a00000000fffffff0d288f1edbf34a20c5b69ce0000000100080001200000adb51081005400000001ffffffe1a511e3db7e694418b6d39c00000002001000,0x5000020d7]] [ pack [0x7fff808000000000],
pack [0x7f8000000000]])) (inflate 2486 282 (minus hi lo) [ pack [0x3f1d0ffc6f1e92491f7fdf8048017c3a49323bfef8142bfff02a211b718352e16ff16ff],
pack [0x39d2f00fa010324123fabd20000e0000c9025ffffa0006000400051221000e8e479e479],
pack [0x39110c3c60101241237a9d000001400049025bfef800020000000112210102c07f907f9],
pack [0x6eaf3c388e94db6d805425ff7fea3e536cda00005fff9fffbfffaeddefced0e806e806],
pack [0x393a1044883033c30bfabd23c21203e4cf06178187ebd6000fd5dff6af43c389c009c00],
pack [0xa00082ec54c3cfc00005c3de0981171ebe87e7814200000000000000010211001100],
pack [0x3ff1fff3d82833c30af57223c20f40a08e04178183c10ffff7ab27c958bdefdfef9fef9],
pack [0x3ffffffff1fbfff7f3fffffff7ffe7efffdffffffffffffffffffffffffffffefffefff]])); let yx := (inflate 2486 282 (minus hi lo) [ pack [0xcaf00390c14c34f000005c35f0e34530c9e000042ad0000854d82486404c981808180],
pack [0x0],
pack [0xcaf00390c14c34f000005c35f0e34530c9e000043ef0000854d82486404c981808180],
pack [0xa0000100000003000000000004000000060000014200000000000000000100800080],
pack [0x3f370ffc7f2ea38a3ef572a3ca3ffc9a8e34778183d52ffff7ab27c958bfb371b861b86],
pack [0x60803c01008000010054200400e400000002000001429fff02a200950bd20100800080],
pack [0x3f350ffc6fffffffcfffffffffffbfffffff9fffffebdfffffffffffffffb369b069b06],
pack [0xcffc3fffd7dc7dfd0a8ddc3df1ff7f71fbe87e7c3ef0000854d836a7425cf77ff77ff]]); Veto.mk 2486 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let marked := pack [0x8000000000000000000000000]; Trim.mk 121 [[ pack [0x14221aef3a673a47e748c33aa18e863],
pack [0xcaa0a0d8330f6079ec0cf3337bcdef],
pack [0x1355f5f27ccf09f8613f104cc843210],
pack [0x1fffffffffffffffffffdf7ffffffff],
pack [0x8010040200800888002000]],[ pack [0x2440d894ea9117e222fc33aa18e863],
pack [0xeee0f8dc7b8f73e9ee7ef3337bcdef],
pack [0x3008010040200800088002000],
pack [0xeee0f3dcfb9f77ebeefef3bb7bedef],
pack [0x8008010040200800088002000]]] [ pack [0x5a14c01240484201004180074e1d38],
pack [0x1cffee7ff7fcbfb7c776fe606ffdbff],
pack [0x1ddfff66744eff11dfe23d777ffdfbf],
pack [0x1ffdff7ff7feffbfdff7ff777efdfff],
pack [0x1fffff1fe7fe7b9f9ff3ff771f3c7cf],
pack [0x1e1f641026244008088125770a18286],
pack [0x1ffebf7ff7feffbfdff7ff777ffdfff],
pack [0x1fe9df7fb7f62aafdfd5d2244909242],
pack [0x1e9f7f7bf7feffbe4577e17770c5c31],
pack [0x195fb17e777e19bfc337ff666ffdbff],
pack [0x17f4ff67f0ceefbfddf7ff511ffc7ff],
pack [0x1376bf7ff7feffbfdff7ff777ffdfff],
pack [0x1377f07a70ce1990433212566945a51],
pack [0x1fffff7fd7faffbfdff7ff777ffdfff]] [(inflate 121 1 (marked) [ pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0]]),(inflate 121 1 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]])] (inflate 121 1 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0xffffe3bfef669386acba724effbedcb8eb2eba5dffb61bab3cbffdb971d65d74bbff6c37573e5ffabee9c352fbb71f5bffbb71f5bff],
pack [0xfffff7ffffcb348b0c9a9552fffd898843268945ff6cb1a68a7ffb1310864d128bfed9634d8b3ffeffa0934abe824d2affe824d2aff],
pack [0xffffe19fc61dce7dd145ceb97f183667b45166b2fe0b6c15e79ff06ccf68a2cd65fc16d82be7cff81e1f64b5786d80c5ff86d80c5ff],
pack [0xffffe19fc61fdfdff8f3fe7f7f1a3efdfe3cfe7efe871f0bff9ff47dfbfc79fcfdfd0e3e17ffcff81e3be27378ff9bddff8ff9bddff],
pack [0xffffe19fc6000000000000007f18000000000000fe000000001ff0000000000001fc000000000ff81e00000038000000ff8000000ff]]; let ends := pivots (width 428) 31 baseCode; let startsPilot := (width 428) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 428 startsPilot (fun x => ([ pack [0x100a0102010201100000],
pack [0x140a0102010201100000],
pack [0x4080402000200020000],
pack [0x140a0502010201100100],
pack [0x400000000020100],
pack [0x4000400000000020100],
pack [0x140a0502010201120100],
pack [0x10020502010201120100],
pack [0x140a0100010000120100],
pack [0x14080502010201120100],
pack [0x40a0502010000120100],
pack [0x10020000000201000000],
pack [0x140a0402000200120100],
pack [0x1000000]][x]?).getD 0) (groupPaths 6 (width 428) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x3ffffffffffffffffffffffffffff]; let hi := pack [0x140ffe03e43e00681ff807c87c008]; Veto.mk 114 [(inflate 114 114 (lo) [ pack [0x340ac203408822281580068000001],
pack [0x2bf9effd388bf717f3dffa7e3fffc],
pack [0x1ffac3ff5b49ddbff587feb783ff7],
pack [0x2bf53dfcbff7ffd7ea7ff97ffffff]]),(inflate 114 114 (lo) [ pack [0x1012c402bc2ae8182588049bc008],
pack [0x209ed2478f7c8cc17da08f16c10b2],
pack [0xa4f2eba202200171e7d75487c00d],
pack [0x3ffffffffffffffefffffffffffff]]),(inflate 114 49 (hi &&& lo) [ pack [0x1808355c04300],
pack [0x0],
pack [0x1808355c04300],
pack [0x1800100c00100]]),(inflate 114 49 (hi &&& lo) [ pack [0x7ffeff3ffeff],
pack [0x1896182c4b1df],
pack [0x7ffeff3ffeff],
pack [0x1968f5dcb4f00]])] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 12 (unpack 12 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H28
namespace LaneCover.Pivot.Shores.H28
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [(409, 460)] (launchWindow 77 78) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H28

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 20676231168 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 20677066752 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [(409,460)] (launchWindow 77 78) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H28.gone occ
