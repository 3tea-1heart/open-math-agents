import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
namespace LaneCover.Pivot.Shores.H23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0xac54eb954eb94e5d51a3974],
pack [0xe552412724124491d531247],
pack [0xed7249252492649995b9266],
pack [0x928db6d8db6d9b660a46d98]]; let ends := pivots (width 92) 15 baseCode; let startsPilot := (width 92) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 92 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 92) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x6710eaf7002000103c70f7f]; let hi := pack [0x309ec201db211a90218f080]; Veto.mk 91 [(inflate 91 38 (lo) [ pack [0x3fffffffff],
pack [0x2e37e1ffff],
pack [0x2e3fe9ffff],
pack [0x0]]),(inflate 91 38 (lo) [ pack [0x1481c0000],
pack [0x3fdb5ffb4e],
pack [0x1fdfc05f5],
pack [0x0]]),(inflate 91 9 (hi &&& lo) [ pack [0x62],
pack [0x0],
pack [0x62],
pack [0x0]]),(inflate 91 9 (hi &&& lo) [ pack [0x141],
pack [0x1ff],
pack [0x163],
pack [0x0]])] (minus hi lo) [[0x9c005,0x22d4d9,0xd39cf,0x0],[0x7fffff,0x800,0x0,0x0],[0x439ca,0x502a61,0xd79cf,0x0],[0x596a65,0x5d73af,0x2bc454,0x0],[0x22edd0,0x2f85d6,0x56fbab,0x0],[0x76163b,0x26951a,0x7417fb,0x0],[0x728630,0x596a24,0x7b8634,0x0]] [4, 50, 58, 59, 69, 88, 92, 98, 100, 106, 113, 121, 126, 138, 141, 144]) (Trim.mk 30 [[ pack [0x3fc107fa],
pack [0x5041c],
pack [0x3fc507fe],
pack [0x3ffafae2],
pack [0x3fc002e2]],[ pack [0x3fc106fb],
pack [0x5041c],
pack [0x3fc507ff],
pack [0x3ffafae3],
pack [0x3fc002e3]]] (inflate 30 16 (pack [0x3ffd1c]) [ pack [0xffe0],
pack [0xffff],
pack [0xfff7],
pack [0xfffe],
pack [0xffff],
pack [0xefff],
pack [0xebf7],
pack [0xffff]]) [[],[]] [])),
(let baseCode := [ pack [0x1821628d1628d23458828d152aa95560858a3458a348d1620a34560858a3458a348d1620a3454228b94228b2a454560858a3460858a34608209260858a34],
pack [0x1b70d5564d55615999da5667667b33edc35559355585666769599edc35559355585666769599d64d93f6dd97cc899edc355596dc355596dc76db6dc35559],
pack [0x1924410404104411109304458fec7f6491041010411044424c1116491041010411044424c1115869f35869f6811116491041064910410649249264910410],
pack [0x16dbbefbbbefbbeee36cfbb90008005b6efbeeefbeefbb8db3eee5b6efbeeefbeefbb8db3eee60960c609608f0eee5b6efbee5b6efbee5b6db125b6efbee]]; let ends := pivots (width 493) 15 baseCode; let startsPilot := (width 493) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 493 startsPilot (fun x => ([ pack [0x46],
pack [0x19c6],
pack [0x1842],
pack [0x19c4],
pack [0x1880],
pack [0x180],
pack [0x106],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 493) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x1fcb9b411b0000fbdff7fffffe6cfb4fc680c0022ff7efdd3f4f68180083f7ffffffffffffdfffd3e9ea727bd0fffcfb4f]; let hi := pack [0x50108011b00000408004008006c09a2c6aac0022034202105006818008030400100008000000012e0425011d0f94c0982]; Veto.mk 389 [(inflate 389 257 (lo) [ pack [0x9150020020040010804800020008020008019a70cd5800000100102a601080],
pack [0x1ba70ffff800000800000000000],
pack [0x91500200200400f0a2ff81c2008a0fc30801dfffefff80000d44d13fc130a2],
pack [0x1af6e0ffdffdffbff0f5d007e3dff75f03cf7fe000000007ffff23b2ec01acf5d]]),(inflate 389 257 (lo) [ pack [0x2c00007000b612c0000000000000002000800820001000148080000022c2c000],
pack [0x1af620ffdb2ffdbfbc511007fd565d5303fd6cd77cfffff9cecda23a8fafbc511],
pack [0x2d6e00755fd7fefc0b5d00002cbe35f000b57ea83054187fd7e23a2e8882cb5d],
pack [0x5091f0020000000030a2ff8002000a0fc0080000000000000005c451050430a2]]),(inflate 389 72 (hi &&& lo) [ pack [0xc5006030208c710242],
pack [0x0],
pack [0xc5006030208c710242],
pack [0x0]]),(inflate 389 72 (hi &&& lo) [ pack [0x12b000c00300000001],
pack [0xbef3ff317c95f7165f],
pack [0xd7b060f0238c710243],
pack [0xc000e806208e9a0]])] (minus hi lo) [[0x6e,0xe2,0x73,0x0],[0xff,0x7f,0x0,0x0],[0x0,0x0,0x0,0x73],[0x73,0x0,0x8c,0x0],[0x9d,0x8d,0x7f,0x0],[0x62,0x0,0x62,0x8c],[0x8c,0x11,0x8c,0x0]] [4, 11, 40, 50, 61, 111, 144]) (Trim.mk 124 [[ pack [0xfeabfeff3fb4ff239fd5f45ebffffe0],
pack [0x290000300a44000014f72000000],
pack [0xfe0029103fb01f679f8014ffbffffe0],
pack [0xffffd6ff3fcff5bb9fffeb089ffffe0],
pack [0xfe0000103f8015239f8000089ffffe0]],[ pack [0xfeabfeffffb4ff27dfd5f45efffffff],
pack [0x290000300a40000014f72000000],
pack [0xfe0029103fb01f679f8014ffbffffff],
pack [0xffffd6ffffcff5bbffffeb08dffffff],
pack [0xfe0000103f8015239f8000089ffffff]]] (inflate 124 69 (pack [0x1ffffefc07feadc607ffff76000000]) [ pack [0x1ffd6ffffe02ffc002],
pack [0x1fffffffffffffffff],
pack [0x1ffffffffffbffffe2],
pack [0x1fffefffffdffffe1b],
pack [0x1fffffffffffffffff],
pack [0x1ffffffdffffffffbf],
pack [0x1ffffffcfffbffffff],
pack [0xabd6ffa4e5fabd6ff],
pack [0x1fffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x52355317495312b15291169a94c698a584c52c2492248419244a46aa646a2e9ca75ca5d394eb954eb94e5d71a8ac53ae53974a46aa646a2e9ca75ca5d394eb954eb94e5d71a8ac53ae539749a72dc76b646a1a8ac69a72dc76b646a1a8ac6c88c18721064913235174e53ae52e9ca75caa75ca72eb8d45629d729cba51516a55d264460c3889a94eb95a4c8d45d394eb95a44644646a2e9ca75cad44991a8ba729d72b488cc8d435158d24d38e56863191a86a2b1c],
pack [0x6e59b7b7793670eae732673387ab3dbfcdedfe6eb66dacab6cddcb36eefb1db76df6d3b6edbed8dbedbb6e73efbe36fb6edb9dcb36eefb1db76df6d3b6edbed8dbedbb6e73efbe36fb6edb9dff9f7df76efb3efbeedff9f7df76efb3efbeedaa5a976b2adb3777d8edbb6fb69db76df6c6df6ddb739f7df1b7db76dcf3f3f66ee76d52d4baabecdbedbb6ddf63b6edbedbad52d56efb1db76df6ddb6dbbec76ddb7db75aa5ddf67df7ddb6ffdffeef7bbbecfbefbd],
pack [0x489032c21b324480c2044412260212091c9048e4c6e625898dc912066220840100400080200802008020081082088020080209120662208401004000802008020080200810820880200802099244104162208820829924410416220882082a2e48b589626373110420080200040100401004010040841044010040104747408882517245acc88200800a4c441080200800b1726662208401004005249888210040100162e4c44110410524c92492b5ad8882208216],
pack [0x706fcb05e4cb837f3bc3bbdc19fddc36e2e1b71481141a75022e0df95ddf7bfeffbfef7fdff7fdff7fdff7a77df77fdff7fdee0df95ddf7bfeffbfef7fdff7fdff7fdff7a77df77fdff7fde96dbbefba5ddf77df7496dbbefba5ddf77df74811a749069d408aeefbdff7fdff7bfeffbfeffbfeffbd3befbbfeffbfef404078777a408d3a488f7dff7fd24bbbef7fdff7fd208d445ddf7bfeffbfe9c49777deffbfeffa411abbbeefbee924b6db64c631777ddf7dd8]]; let ends := pivots (width 1447) 15 baseCode; let startsPilot := (width 1447) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1447 startsPilot (fun x => ([ pack [0x5c8a903c3071c0],
pack [0x7ffa93bfb775dd],
pack [0xff003bfb734c1],
pack [0x7b5a90bc81415c],
pack [0x637a039b87455d],
pack [0x2300000000001d],
pack [0x34a0932736348d],
pack [0x5cfa9383b77590],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 1447) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x1effffbfffeffff7ffe45dbeffff7ff9bfe7befff7fff00c7033800800000000001fe02c7ffee7fdfff01027400000000001f0317eeeff000182000008018200002cf6dff00ce03ba00000000000001fe0bcfffeefffffdfffe12c0018c010102302e0088063070808118100500041088ffca0924]; let hi := pack [0x1000000001000000000a240000080064018480000000e039e0c078b180018c406201fc380031000000c66181888000040620fcc01310087b05de74674485dc927f80820060300040780180018c002001843000100000000001fc3f0060e466018011c173c1828f7330c16f8a013b2c0d0015dfd9]; let ij := (mergePlanes (inflate 929 401 (minus lo hi) [ pack [0x7fffc0007ffffff249f213fffffffc0000ffdfffffffc0003fbfffffdfffc11fffbffffffffc07e5999bfffff1fec75f],
pack [0x15b74000000000000000249f213e0000002b6e800000000000aba000000000000011000000000000000259998000004010800],
pack [0x15b74000026f00000000249f213e0000002b6e800000000000aba000000000000011000000000000000259998000004010800],
pack [0xa48bffffd90ffffffffdb60dec1ffffffd4917fffffffffff545fffffffffffffeefffffffffffffffda6667fffffbfef7ff],
pack [0x201c0000000000049204a40000000000000120200020a00004420040a00000000cc070000c8bfeca222400000000024f],
pack [0x1ffffeffd77fc0ac4604fffffffec6a1637ffffb1ffecfd38fffff77eb770ffe87ffb8ffff73f4f8ffffffffc9ecf3fbffeff],
pack [0x2003a01c0803e977ff7fffffffe878343c400747e03108ffe401df42cff7ecc0fff53fc07a423ffffffffffcfbc8f2f0524f],
pack [0x10028000140800800000001385c9c0000008000202000000008100080017000040000080800000000003003000000100]]) (inflate 929 233 (minus hi lo) [ pack [0x29f9b8781273738d2e3f9ad89fad5fc630037e00026379fc73cc7f6de7],
pack [0x104687819f270f1852e0e7ac396ac56a003c001f9c9e0f9fd3f810085e7],
pack [0x1ff9787e60d8f0e7ad1f1853c6953a97ffc3ffe063f9f0603cc7efffb9c],
pack [0x0],
pack [0x39f9fffffe73f7ffee7fffc7f7fcf7c7ffe3a80627e7fff4ff43ff67ff],
pack [0x41e60000018c08001180053800530298001c603038180003007c7ff800],
pack [0x680000027010002e0207d81e7d1e80000056f0202001b4030c200803],
pack [0x1be11fffffc03e7ffc07df807e180e167ffe3890fc7c7fe48fc838007fc]])); let yx := (inflate 929 233 (minus hi lo) [ pack [0x16006601fc00c161c0086503e850680103e0c00621c0e6002c81a0042c],
pack [0x0],
pack [0x16006601fc00c161c0086503e050600103e0800601c0e6002c8180042c],
pack [0x800080000005600200000000000200000],
pack [0x490e181e03fc38863f861ff81eff1c180c1c77f9d83819ff137c5ff853],
pack [0x1ba11c7e06c038678c071e0076900a967f0e3de0606078600c0038003d8],
pack [0x1e007e1ffc00e1e7c00c7803e88068010fe0d60601c0fe483c81800058],
pack [0x41ee000003fc18003f8207f8167f1698001c21f9f83801b7037c7ffc27]]); Veto.mk 929 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x7d3,0x2c0,0x2ed,0x412],[0x7ff,0x7ff,0x4,0x0],[0x6f8,0x0,0x410,0x2c7],[0x2ed,0x0,0x102,0x438],[0x53b,0x517,0x7ff,0x0],[0x7d6,0x0,0x2c4,0x100],[0x107,0x0,0x102,0x2d]] [6, 55, 59, 61, 64, 99, 111, 139]) (let marked := pack [0x5]; Trim.mk 284 [[ pack [0x747ff4495cdaffcff8491bb7b50ffffffffcfffe95242b7ffde0fffffff7ffffffffff8],
pack [0xcb001224a849000007b6e00000000000000200016adb808122000000000000000000000],
pack [0x747ff0001c49b507f8000000b50ffffffffcfffc000000852220fffffff7ffffffffff8],
pack [0xbfffeffff7b6ffcfffffffffffcffffffffeffffffffff7edde1fffffff7ffffffffff8],
pack [0x347fe0001400b507f8000000b50ffffffffcfffc000000040020fffffff7ffffffffff8]],[ pack [0x747ff4495cdbffdff8491bb7b51ffffffffcfffe95242b7ffdf2fffffffffffffffffff],
pack [0xcb001224a848002007b6e00000000000000300016adb8081220c0000000000000000005],
pack [0x747ff0001c49b507f8000000b50ffffffffcfffc000000852220ffffffffffffffffffa],
pack [0xbfffeffff7b6ffffffffffffffffffffffffffffffffff7eddfffffffffffffffffffff],
pack [0x347fe0001400b507f8000000b50ffffffffcfffc000000040020ffffffffffffffffffa]]] (inflate 284 125 (pack [0xcb801fffebff4af807ffffff4af0000000030003fffffffbffdf0000000000000000000]) [ pack [0x177fff80004fffc00003ffffe000001c],
pack [0x1fffffffffffffffffffffffffffffff],
pack [0x17ffffffeffffffffe0fffffffff6efe],
pack [0x1fffffffffffffffffffffffffdffeff],
pack [0x1fffffffffffffffffffffffffffffff],
pack [0x1f99b7bb7fffffffffffffffffdfffff],
pack [0x1f99b69b2fffffffffffffffffffffff],
pack [0x177fffffffffffffffffffffffffffff],
pack [0x1faedbedefff6df76ff75ab6eadf6eef],
pack [0x1fffffffffffffffffffffffffffffff]]) [(inflate 284 2 (marked) [ pack [0x3],
pack [0x1],
pack [0x1],
pack [0x2]]),(inflate 284 2 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]])] (inflate 284 2 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x2],
pack [0x3],
pack [0x1]]))),
(let baseCode := [ pack [0x258e34aac4b1c68b1c691aaf52258a3458a348d16a9694e912c51a2c51a468b5489628d1628d2345ad162aac4b1c695589638d1638d2355d4e155616a44892289122892244aad7490302643034b251564a2ac241452b4a6929ea2ba2ba1abd13413a9574ae411404911a192ba66a40c321a4f44ae420a8690da55d7554a70b4a753aa53ac88b54a08a85a53aead4eb248e9da9d5721055d2ea54a50aaab22454589628d28b12c51a2c51a468b50a152c2904572894a822a14822b48b2aa9b2aa9aa66aa968b1556258e34aac4b1c68b1c691aaea755e9750a94eb5ad7585a53d16258a3458a348d1753ad6a7a22154e16ba2c4b1468b14691a2ea794a548a24a,0x36a30d5a1813210543486e4a2ac945584828a563452a912c51a2c51a468b512468ad05a52485942256a16899045012446864ae28d2345aa451244895489628d1628d2345aa44b1468b14691a2d48912451224512448952244914489144912255725156926915942256411404911a192ba52485942256a1689489628d1628d2345aa44b1468b14691a2d48912451224512448952244914489144912255652d162aac4b1c695589638d1638d2355ec51a468b553a44b1468b14691a2d52258a3458a348d16a912c51a2c51a468b54a70aab22449144891449122554891245122451244895585968b1556],
pack [0xbcaea76e5795d4d95d4f53b776acaea7caea6a9dab76f4fb565753e575354ed5dab2ba9f2ba9aa76af76a6e5795d4edcaf2ba9b2ba9ea76d4eb776f7adcab2ba9f2ba9aa76aef7598b56ed756d76db6edb6dd645d4e75a69a5faa7e77e777f37cb7d9bb8df1aacd1c553aa37a32a62d1856afcdeed6566da55addf7dd7a75b5a7d3ebd3edbb6f5a952adbd3efab4fb8d569ce9f776b2b3b146f5ad5bbbb6e54ccaf2aa9d995e555365553d4cd55ab4ecec6ab76b939a54ab6355b5892389523892254aeb7bb5372bcaea76e5795d4d95d4f53b6a7ddd8a35ab4fbdef7dbdad3f76adaeb7daeb6addf53ef7a7e76b74eb7beed5b5d6fb5d6d5bbea7b7bfcaea7f,0x33a1abbebab76b2b36d2aedb6ddb6dbac8ba9cea66339565553e555354cd55354cdf23ad34d3ac546fa4f9bc6ab347154ea8deaa9ea66ae5553d4cd5dab2ba9f2ba9aa76aed595d4f95d4d53b55b9565753e575354ed56e5595d4f95d4d53b5776db6eb369b3ac546f1aacd1c553aa37ad34d3ac546fa4f9bdab2ba9f2ba9aa76aed595d4f95d4d53b55b9565753e575354ed56e5595d4f95d4d53b576d6f76a6e5795d4edcaf2ba9b2ba9ea76ed553d4cd5d3ed595d4f95d4d53b576acaea7caea6a9dabb565753e575354ed57a75bbb6e5595d4f95d4d53b575b9565753e575354ed5dbdb7bb5372],
pack [0x525548192a4aa924aa92a4c14d5255482554952612474966a92aa412aa4a930935495520955254984ccd5192a4aa903254955249552549839744474623254955209552549848c6e3d53251130428c70518e0b8eacc62a4b262c2630e30c21872192022210cac496aa8a4cc437ab6f54dca2161c8d12c2208c4f10c31184ba3e6b258c258a2e2463624d1c2586309635625ae9ac468961105434631e2223192a22549452044a928a4928a4a9109e3c68e8ab12689b18d893c55893354955209552549848c666a8c9525548192a4aa924aa92a4c1cb1182a1e3cd6318c31d1f35ccd535558355595664e58c64b0e3c4d7c6399aa6aab06aab2acc9cb45ed25548a,0x2a6dd1108992896110462518e0a31c171d598c5488c04a928a4128a4a9108a4a9108115259314198844c4392b125aaa293310d5521498492aa429309354955209552549849aa4aa904aa92a4c2464a92aa412aa4a9309192a4aa904aa92a4c2468c70545b271419884ac496aa8a4cc435259314198844c439354955209552549849aa4aa904aa92a4c2464a92aa412aa4a9309192a4aa904aa92a4c24718ccd5192a4aa90325495524955254982aaa429309259aa4aa904aa92a4c24d52554825549526126a92aa412aa4a9309a4be223192a4aa904aa92a4c24464a92aa412aa4a93091d1c666a8c9],
pack [0xeffbfef7fdff7fdff7fdff7a7beffbfeffbfeffbdb838dbdf7fdff7fdff7fdedefbfeffbfeffbfef6bbbef7fdff7fdeffbfeffbfeffbfef6db8443823effbfeffbfeffbfef6842827ecd40ecfba038f4071ea0bf339ac6df9b419901903da80a06ae1ddfe5f7719f7fff77f94cc49fb67fdda02840d3d9f73ac114511e6dc184d368f368811d443bb8e0f368a3cda1fbb93713442069ed42ba442182221f7fdfffbffffbfff7ffff7ffff7ffed8307070fddc2064e6eee307eee1efbfeffbfeffbfef6885ddf7bfeffbfef7fdff7fdff7fdff7b6d10a15d8309a108450e0c26bbbeefbeeefbeefbb9b68426d01b049b021777ddf7dddf7ddf7736d0211ffbfea,0x2c467ed0766a069ecfb9d4071e80e3d417e6737fff7dff7ffff7ffff7ffedff7ffe86d636fcd70eff4634057ddc67dfffddfe7effbfef6ffdff7fdedefbfeffbfeffbfef6f7dff7fdff7fdff7b7dff7fdff7fdff7fdedf7fdff7fdff7fdff7b42038f586df8d70eff5f7719f7fff77f9636fcd70eff463405efbfeffbfeffbfef6f7dff7fdff7fdff7b7dff7fdff7fdff7fdedf7fdff7fdff7fdff7b4210bbbef7fdff7fdeffbfeffbfeffbfef4fdff7fded36f7dff7fdff7fdff7b7beffbfeffbfeffbdbdf7fdff7fdff7fdedc6d8221f7fdff7fdff7fdff7b47dff7fdff7fdff7fded0e085ddf7bf]]; let ends := pivots (width 3910) 15 baseCode; let startsPilot := (width 3910) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3910 startsPilot (fun x => ([ pack [0x403c09b84229630f603f67cb47fd401c53979ea2],
pack [0x7efc0ff8723d731f7ffffffffffff67ddbb7dfeb],
pack [0x7c780f78700150197e3eff81f3fff0011b875ea3],
pack [0xe0c0e88723c731667eb606e1dcd391f43dd9f6a],
pack [0x3efc07f8301d321f3fcfd876bdefbf67dbf9cc23],
pack [0x2d002500220010001c0007a0c000f6280680149],
pack [0x72d80a584234410059f4ff9de212cf7a886e53c9],
pack [0x7ea405a0301d321f3f559fb5fb7fff7fdbfac1ea],
pack [0x3c000c00700052044e3a3780a202b00000071a00],
pack [0x400000000000]][x]?).getD 0) (groupPaths 8 (width 3910) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xbefffbfffffffe021c4000000004c0440000000e0081200000000980080000004edd80080000000000000180000012e011c2000000002c118000000000808000000050ae01c008090000000014400800000017c1dd8008000000000000201180000000003912c1180000000008080000000581022000000000057060880100000002f1a7abd67d9bffdfff7fff161b7f7fffc47f27efffff9e83dffbfbffcb073f7fffff2450040002e099622c04e80b913180078a0982febedb87fc046303800000000000000000aeb4e8e87bfd0add0f80060000000000e380020800000000002ff7f8003fc10ee09e00c01000000000011930e13afe00140000002778020f,0x319e7e993bffdfff7fff000000038dc0800000001861ff7ffc5be5febfffffff9f0f7fffffc0e0000048008000027014e000000000260200000000701508000000004c000000000277ffefffffaffff3e1effffffc5]; let hi := pack [0x1000000000001cd03078e000002043040000021f34683c00000066460800001900277275ee56a08000076600003cd02e030600038004020608003000d2c608008000011be3d70f03000000029bb30200000080622252754a56a00000040e060c000c003440522060c600000d28608000000722103220000000881831746040000010258543982640020000000e1e48080003b80d80000002060200404001488c0800000dfaffb07fc19629053fb167002ce73f84016550141243803c380e000fc6070181c070005000a15040002c0208063c03bc600000f006320c19100000000d008039fc03e701161e00030c000000efe66ce02c0018818800000d8066de0,0xc661806fe00000000000000007fc703070000f80079e0080030018000000000020808000003d18000037ef40000182681830001c001031820020010f8a341800000023330400000c880000000000000410100000030]; let ij := (mergePlanes (inflate 2732 883 (minus lo hi) (lookup2 883 7 140 7 [ pack [0x11],
pack [0x6a],
pack [0x0],
pack [0x7f],
pack [0x54],
pack [0x1e],
pack [0x16],
pack [0x61]] [ pack [0x4c],
pack [0x2b],
pack [0x28],
pack [0x57],
pack [0x1],
pack [0x7d],
pack [0x1f],
pack [0x0]] [ pack [0x181b0fb0fce001ff3fffe027df63fbe000144b40900727f37e4fff000001ddffa896809004fdfb5dde80007f3be62c38fc7e09e304c3fc3f381b03ffe87ffecbf38004ff80000bfdaeeef4f37fffddf0200a00003000038843021fad01ffe64787e7163c1c43fa00c078184063fc],
pack [0x1df25f24f043f1bffc7077ff967c19ffe043091268ff0efbffff9924fe07e06096c9126efaf75ddee7ffe0e75dd7c0c2440db3017d9e22247b00e01fdfff7493c10effd0101373aeeef50bcf8a3e042849133fc4011c000000005601ec440042d9983c10000c0020700c604114],
pack [0xcf24f200801f17ffc6028ff14bc640000022411002080060fff44920052f180002411051ef35dde900001086253c70381f63dfb3c1fc0c7f5ff1ff7dfff34802005ffa00fe37dfffffe4898313e200408808034011d88410216d3000c2245453a8a0c0442d6006000142022bc]] [ pack [0x7c0fc001f0003c00000150428000bb6effc],
pack [0x3f7800224828fff0000ffff801],
pack [0x84005db63400000000000000]])) (inflate 2732 632 (minus hi lo) [ pack [0xff7c01313006d07009bbc6e9c25175c7783f0821a5e8fe8fe800bbc641ba00e24f62efffffc606903f7d7f65f7fc003ff9fdfffdf48547ffa1703bc2801830001c560c18152a800fffc9dfff7cbcc3],
pack [0xf32bff313ff6affff9e73dd852455adce7ed39e70577e77c7f8fe73c3177fc26482a3bcdc7218f0e2ddbe224f3effff7f67d77ffffffcfff5fffffc3fcc70cfff8290381fb1effffff3e435943d0c3],
pack [0xcd401fff00fd0700fbbc6efeffbedffffffffffffa87e87e0703bc7cfb803fbfff7deff7ede79fffeee9dff0c1300080982c80004003600e10fc43d63ffffe0ffdeffffeef5400a50ffffffffffff],
pack [0x0],
pack [0x30000400000200000000000000003840000000000060000009ffe0018f027c200020380001187e61e1406220f3834411f02521ecf08571cc06b4b9fd600000000a00010090c3d245afc1bca63c2c00],
pack [0xcfd471fff0797e71cf9fffffbfffc73bfffff7ffff9ffffff6701ffffefd83dffedf47fffefff1ffdebf80de0c1400ae0fdac81104101600f940022d83fffffff5fffc7e0f3c400a50ffddffffffff],
pack [0x3043f00007f00e07c00000018010100000000000a0c000000e7080018e0200c00740600001187661c1006b40840001910025600cc49546cc193039c100000000100000001002c00faf000100000000],
pack [0xcf3c0ffff80ef1f83ffffff87fcfefc7ffff0fff1f3ffffff18f7ffe71fdfc3ff83f9ffffee7889e3e7f943f73fffe6effd89ff33b6aa933e6cfc612fc3fffffefff3fffe7fd3ff0500e6259c1d3ff]])); let yx := (inflate 2732 632 (minus hi lo) (lookup2 632 7 29 8 [ pack [0x34],
pack [0x0],
pack [0x34],
pack [0x0],
pack [0x48],
pack [0x33],
pack [0x54],
pack [0x29]] [ pack [0xa4],
pack [0xb],
pack [0xa0],
pack [0xf],
pack [0x99],
pack [0x18],
pack [0x18],
pack [0xe7]] [ pack [0xc3c0000000050000018c2202188ad039e12071e929f5ff7e07018c3ce8980183711d6bf7ede78f9d2261d13007b00080980de0004003623a10fc43fe038fc001fd63ff9e6f1400a00062301c143cf],
pack [0xc32c013f30000070098304c80241600061ed00e18597ff7fe0000304003180024f02c3fdfe0000060c199d0573ec0026f05817f134000733e1400203800703f8f89c0006010c40005000405940100f],
pack [0xc30400cec0082000060439101c06220001c000008880800810700439be440005870cc1008039f067c0119d0900000026b658401134003710414fc63d800003e71aa90387e1cd400a0008230140803e]] [ pack [0xe4508c3],
pack [0x450678],
pack [0x10000247]])); Veto.mk 2732 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x10,0x8,0x37,0x48],[0x7f,0x7f,0x3,0x0],[0x26,0x0,0x58,0x3],[0x3,0x74,0x0,0x7c],[0x6c,0x3,0x27,0x58],[0x5b,0x0,0x4b,0x10],[0x24,0x3,0x0,0x27]] [55, 62, 68, 139]) (let caps := (lookup2 1210 3 207 13 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x529],
pack [0x735],
pack [0x110],
pack [0x6bf],
pack [0x0],
pack [0x1278],
pack [0xc64],
pack [0x1010],
pack [0x1efc],
pack [0x0]] [ pack [0x3e00000fffffffffbfe0103f0081ffc8000047ff004045ff90800047fe000017bfffc100011ffd18800bff0130023fe198014ff8b236337f0203ffca08c007ffd843001ffc86822f7ff08222003ff219005bfe040203e7dfff0000043dffe100021ffc58804bffc0c0000886effe2dc025f7bf97975c27fff80084001223a22d1ff80400c7fff01800024415bfff84260447bfffadc221f],
pack [0x2f3187407fffffeab8011a800894000a20a44001607c44001080a44000003112ba80010a93e00598807c00013527c009980f803ebe7e7f4022c8000a28c8800018c722000fc7f32000028a3a44001319e64001241f27e7c000180e440000050523e005d8a47c0000c0047ff808002dd23f73f80bb7000800008087db36601038000005ecf90000180247ffc000000427ecc14801add23ef]] [ pack [0x5cf31f75819fc15110d1002310710e0a283301b8801e31c30030],
pack [0x2fffeffef8003f0000000000000000000000001f60000000000f],
pack [0x50c01041004040200000000008000000040080481dc10000800f],
pack [0x80000200000210000000004000000020c00000008000]]); let marked := pack [0x100000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000004000000000000000000080000000100000387000000000000000000002000000000000000000000000000000000000100000000000]; Trim.mk 1210 [caps.take 5,caps.drop 5] (inflate 1210 761 (pack [0x2ffffff07fffffeaf81fefc0ff7e003ffffff800ffbffe007ffffff801fffffafa803effffe003e77ffc00fecfffc01e67ffb02f5fcbcc80fdfc003df77ff80037bdffe00379fff0800f7ddfffc00de7ffe401fffdfd3a2000ffffffc2001effffe003a77ffc003f3ffffff91001d23ffe7bf86868a3d80007ff7ffffffc5dd2e007fbfff8000fe7ffffffea40007bd9fff84000523ffe0]) [ pack [0x1fffec0ffff00307fc1ff07fff000ffc003fff0003ff00082ff8000ff0007fc000fc003fdb5aff83ffc003ff000fe000fff0001fc000fff6dcdfffc001ff0003f8003ff0000017c001819b01fffe000000c18ff8001ffc000001bff8001e000],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffff7fffff7fffffdfffffdfeffffe0ffff07fffe0fff81fffdffffffffffffffffffffbfffffffffffbf5bffcdfffffbfffff83fff83ffffe000fffc1bdfffffffffffb77fefffffc1fffffc001fffffefffe0],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffefefeff],
pack [0x1ffffbfffffffeffffffffeffdfffffffff7fdfffffdfffffdfffff7ffffefffff7fffffffffffffffbffff4ffffffffffefffffffffffefe7fffa7fff3ffffdffffc7ffffffebffff7fe4fedff9ffffff3e7dffffffffffffffffffffeffff],
pack [0x1dfe7bfe3fef7efffbffffabf4fff9fbf7f7bdffffffffffd5a7fff18fffe77fff57fff1c7bdff7e7f3ffcfcfff3dfbfbdcfffffffff2de9e32a7e3fff38fffc67ffc08ffffffafffe7ee4fedf79ffffff3e7db7ffe063fffffe5fffffe7fff],
pack [0x1dc673be38e777ff1bbc6eebaefff9187775aefffe4e9ddffffffff9fffeffffff9fff70808563777bdffeef7ff043bbdefeffe0a3bb6dd939fe77bffffffffe7fff7ffffffffcfffa7c77feffffffffffbffffffffbfffffffe5ffffff7fff],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffefffffdeffffffff56ffffffffffffffffffffffffffffdb7fffaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x16addef555bddffab6eadbd55bb776f7ffeb5badddbbfffffb5ab77affffdaab77abffdfffffffffb5ffffffffffffffad5fffffffffffffffffffffffffffffffffffffffffffffffbfffffaad6adbb77fffb6d6efffffffffff5556efffff],
pack [0x1e5bbdf2cb7bbffdeff7bfeebfffffefffd6b7fffff7fffffeffffff7fffb57ffff7fff25b5aadbd4adbbeab6efdaddf52b2ddfb6ddfda76dcd5addbbed75bbf9dbbff7fefddff2ddfffffff65ae5b76effff6daddff9fededdfeaaaddf96ef],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1210 14 (marked) [ pack [0xfc],
pack [0x3f02],
pack [0x3fc],
pack [0x1]]),(inflate 1210 14 (marked) [ pack [0x301],
pack [0x0],
pack [0x300],
pack [0x1]])] (inflate 1210 14 (marked) [ pack [0x0],
pack [0x3cfc],
pack [0x0],
pack [0xfc],
pack [0xfc],
pack [0x3c00],
pack [0x3c01],
pack [0x1],
pack [0x302],
pack [0x302],
pack [0x303]]))),
(let baseCode := [ pack [0x508c1ed530947e7515c71b595b5562cbecc263c681080465a4e284a70bd85b0bb4848db56c263b23a911f6a01201d85d2d1150a5da000806d85c7288dd39112a447b55ee55ee2ee2ee2ca3ed2bd8af61791a86a2b06a2b0ac4dd890948a25b598ca62306dda9923e46a1a8ac1a8ac2b13748220982082208b7527e5461877649f041044115ce4b296d42470071a2423868a4a87b20bb7141449ba72225488f798ca62307de46a1a8ac1a8ac2b13748220982082208b71a8a0d13284513b6f6c64c7bc8d435158351585626ec484a4512de790906211379eaa38ca626546187ddaa12372a30c3bc1041104575999bc4225ca8c30ef1225b24f1092cc04d900d81,0x44912258001a4512448960030020b0000000036a44c4876e661506150430863030302ed4a2c2463285e96d2ed2ee3e66b2f64389c555da22121db6c59db6451db9147b6386a5b21ed2ed91476d8e1a96daa2121da64629da0910441db528b03285eaea68da35531a4da1ddb602d80b3250c6504443060ec16c2da9112488f68b250d4560d4561589d08488a25b0ca1183d85b0b6000806c2d85b0d8230ed0a08862003d81417300c6512844041839622525c608489108808843b528b03285edd3643cb11292da94581942ec2d859a8d80918c6c2d85e68b3605598ced10da21b3098ed0103201e304244884404421d800201a5b54c251ce9cb1b45352c58bd86,0x50b29c49cbda4121d6985636cc263b3098eac4e848d142088d08976403cc329448218735194248c30e6a328491861d3948d1454b29c4e5ec410932514852236248d14295488c450c450a76d4024038d08411b10424cb49c5094e17b4848c8070003201c0208822e6194a2410c3caad94d1ce4ea8d31927389ce37b955ca468a2a165389397b54c251f575346d1aa98d26d0eedb3098ec41093562742468a10446844bb6cca130f69091b6bbb138fb56c263b238c98c7f794d6ae35d86ed4a2c0ca176017742633509ed4a2c63285ed0081bc611008a22830c9491201091086d24924049211d800400619249240412423b48243b0b6001001b2240883b4020691,0x2892244b66a11a7288bda9458c650bcd46509230c3c6b1396e54cdba56b3599f6d2e3589cb72a66dd2b59accf9a8ca1246187250d4560d4561589c212228966a328491861dad84c7955b29a39c9d51a6324e7139c6f658cf2018001900c0208822c8cc3d12668a4cd46509230c3928a42911a8e51952a65319cd46509230c39a8ca12461875a5b65130f65130f688240c94521488d51ca32a54ca633b72ab948d14542ca71272f2d271425385e4a290a446c491a2852a91188a188a14ee6194a2410c3b5966dee36b358bed5b098ef794d6ae35d86e4a290a446a394654a994c6735194248c30e6a328491861d2e7266dcaae52345150b29c49cbdcaae523451,0x62dc4aa4f690486d175a4e284a70bd882126a4f201c24e6194a2410c3d6938a129c2e4a290a446a394654a994c6735194248c30e6a328491861d696d6228edc4aa4f69048697393375a4e284a70beb49c5094e17a5c89a22ce513b9667900e91188a188a14dcc3294482187ce491134911cd326c5ba5da16d16c410932514852236248d14295488c450c450a76d0b9667900e12691188a188a14dcc6504dcc54f6e55b7599fd699184991f9b8aca6d395b6a8b2f1c92049223b000800d9280022003616c5b48243b48243b0081b2240883b0081900e914491225800d805c344846c5b42ed17616c020619249240412423b42d244748a248912c0064489228912,0x21961091196938a129c2f690918001900e0104411730ca5120861d8004006c940011001b0b61619249240412423b48243b16c02076001001a45124489605800c44a128a4128a4291180000200000000619292240212210da492480924238894251482514852234000010000000030c924920209211da4121c44a128a4128a42911a00000800000001b2240883b40206000691449122580105800000001dc248d966a328491861c9435158351585627224959a64db4b955b29a39c9d51a6324e7139c6f474e71be599e6dd9739f201849a446228622853918c98c798f1d26e2d696e34a59667c694b2ccf8d52372ccf6a5b3452668a4d8821266a328491861d8b,0xb13a1091144bad271425385ec4109398652890430e7249c514a49c4e2e1888cd326c5b65da2d82c9435158351585627408240208822c822e52345150b29c49cbc3111a499632ccf98ca09b000800d92800220036080da4121da20903b0b616c890220ec002003b00020800186008c344846c2da2ed17616c020619249240412423b42ec52e9c352ec000440399286328c651284443060e1004473242018ca25088083076208499a8ca124618760b68b208b948d14542ca71272f690486c4366131d882126403cc32944821873924e28a524e2717250d4560d4561589c08240208822cd46509230c3a7291a28a965389cbd84292c822e52345150b29c49cbda41,0x10081d80481c45db299ec287614bb0a5e392656552672631f24ca249318f99286328c651284443060e008a104022449cc908063289422020c1ec000440362d8b62d8b0d296599ec5cb33d96c5d8b62da4121d8b2488e609334526c4109335194248c30ec5b28987b441206c164a1a8ac1a8ac2],
pack [0xe9bb6fb6d9baf9dfb3d5f7b9b9cfdbbdfab2d79c32ca6aeb75bb4d6dddf37e6fe2e5d9e3566d7377fbfbfdb51669f37de99ddabdf14e9ad4f37adeedf7fdfb7efefe77fb77fabfabfb7cbbf9eff3bfcdfcc912492724924499c8fbddeffef3d7dff66fde9f6f977f32449249c9249126722b679ddaab7ad9e7df7fddffdf7efbfb556f5b3ddbebeffb72ef576b6efb7acaf7eafeeeffdf75efbeffbf6fdfdfd7dff66fde9f32449249c9249126722b679ddaab7ad9e670af2dfb3a57df27aef65ed3e648924939249224ce47deef7ff79ad5dbd7b7f66b5bebdff6efddffde9f1b9767eeffefbed55bd6cf7dbfbbf6fedfbbffbef53b5f7df55f6db75fbb6fdd,0x56f5b3dd4eded55bd6cf75674d3ab58a358d17c656cdae4ecef7aef78db5977577756fb6bbee5676edef79bf9bfa2ce6aafce129d4c5f0951189e26559e26559e9957e21269536bf9bf8995678849a54f1ab36b98c14a3f146a95349edaefa76edce436cd3a76b3a6d3b493d2bf4af67d9bd6a96d6ed5785f8bf6ca82c647c6f9220920e092088328d6ae75cbedbd376df37e6fd4e9ad79bf37e8b26aaf8849a576babf7364f675bd62ca96abb55ac546ab8c2d4c6aa2a2a729edaefa76edd88aed7d62a355f6d77d3b76f9bf37b38b29d56979bf379cc92c8c4d4af856f0adeacb5f89957ab3c616a63551515394f53a6b5adedb66ebdbfeef7ae7f7bf5df6d,0xbd97b7ab7df7797b8c564d67ab2d7eacb5e419436a9da6a3a9d15a7df7dbef2d9edf5b6fb7acfbbeb6df6f59f77d6eebea9da6d97b75befb35d6792093248e2b6a9da4e3daa569e56993a7beebdf738d66ebecd759d6eb769adbbbe2655fbefa9dbefbea8d6345edf796cf6fada54bbddadbdbb5e7fb5b6f6db7bc6ab5f54ed37b2f6f56fbedb66ebe721b669d3b59d369da49eacb5fb35d6720ca1b54ed351d4e8ad3deff37dfc5cbb3db6f375fe3566d7377fdbfefedffe77672eef7b6bbe9dbb7d55fdd6f7376dfb6bbee76edf88cab39c9db198c8eb5abd99f53eb5ed7976b3e8cbb9df38d6acef576b3e8f5773beef2f7e6fce35ab3eb3e9aebe232afb5,0xba9aa76bcfb3ba76babf6d77dceddbdbedeb3eefadadb5fcfbbab97ef5eef577cbbd6dafe7ddd5cbf7af77abbb7dbd67ddf5b9220920e09208832b5ab9d72edf6f59f77d6f6acdaf4a977bb5b7b76bcff6b6dedb6f76feffefbd4edf7dea8d6345dddf7fbeeddd5dbedeb3eefadc904992477dbeae3e7bbdaedbedeb3eefadb7dbd67ddf5bd173d696d7d696d7def2fbe4824c9238fb7d5c7cf77b5d38d56bea9da6f65edeadf75badda6b6eef24126491c56d53b49c7b54ad3cad3274edf796cf6fadecd759fb6f7376df8d59b5cedffe77672eef724126491df6fab8f9eef6bb6fb7acfbbeb6df6f59f77d6deb5d7ce355afaa769bd97b7ab7de355afaa769,0xcbf6a39a7dde5ef8deb75bb4d6dddf66bacf9a7efbf59edf796cf6fadadd6ed35b77724126491df6fab8f9eef6bb6fb7acfbbeb6df6f59f77d6f45cf55264f6a39a7dde5eef5aebe6b75bb4d6dddd6eb769adbbbbd6ed3d1eb6cd3b3b3f7dfb54ad3cad3275dbef2d9edf5b5b6cea7eaeadb6af97e97f6df8dfb35d6792093248e2b6a9da4e3daa569e56993a786fb3b3f7dfacfb54ad3cad3275dbcddbf565afdf3ba7d757adaaacd6abf77ffbcded9b9df6ef6b59b46b3b3e71ad59f3ecea76babc5f97e6d273eef2f7e8cabeb3e9aebe8cabb34fb556f5b3dd59f557d654d6f97e4bf9dfcdfa32aef576b3e8f5773be1bd6767daab7ad9eeacedcab2ba9f2,0x7bad2caabadd6ed35b777c4cabd4edf7df546b1a2f6fbcb67b7d6f38d6acf9f6753b5d5e6fcdef576b3e8f5773beef2f7e5fa32afce35ab3ed55bd6cf6add59d30441241c12411065468b2ab146b1a2eb57b33ea7d6bdaf2ed67d19773ba608824838248220ca23459558a358d177abb59f47abb9df7797bd30441241c1241106511a2caac51ac68beb3e9aebe232af53b7b556f5b3da69d5ac51ac68bf7a5df5edf6f59f77d6e48824838248220ca99563b6d5f2ef4a977bb5b7b76bcff6b6dedb6f7bbb6dfdececf59fb5ed7efbeb3ed52b4f2b4c9dbbfdbfefb5e34afabf45cd66d1b3b3acda36767184a676767c3736eeaeddd5f66bacedf6f59f77d6f2f,0x651ad5ceb975badda6b6eefb35d67b7de5b3dbeb6d76b76b9edb7db76b26ddb6af97e57f3bf5be48824838248220ca19656a8d6345e355afaa769bd97b7ab7dd64dbedabbd7677b79bb7e71ad59f3ecea76babd2a4f36939f7bcbefe6fcdfacfa6baf9c6b567e75c69d5d5ac46dd654d6f8bf2bf9dfcdfa32aef576b3e8f5773be1bfb57e497cefa9d8cd6bb3ecdeb5bd62ca96d6ed573453176586eb7ac5952d576abd9aeb3b7dbd67ddf5bd6fc6f8d56bea9da6f65edeadf7dde5ef95bd596bf66bacfdf7dbef2d9edf5b6bb5bb5cf6dbedbb9220920e0920883299656a8d6345dbedeb3eefaddd7d53b4db2f6eb7df6b269e355afaa769bd97b7ab7df779,0x1dcbbf3addddd7f2ab7f8a9fc547e2a3d6b336b610526398f666d06b1cc7b3ecdeb5bd62ca96d6ed571c5488d519305d961badeb1654b55daafa9d8cd6bcbf2fcbf2f59b46cecf97d9d9f5f97f2fcbf36939f2facecedb576eeafb35d676fb7acfbbeb797eb4b6bef797dfadf2441241c12411],
pack [0x8360c23c9371dd1348a8420b35230618a3258ce35c95b1b04a0c1a50304608c19bcbb79bd4dcefede73750082104460e12666042cd243633460f17c6449353d9cdd8d0a2d0a3063062a566a3a14685183bbeefbef8fbefbbeebead8edaab6f34a52ad935747caed6efbbefbe3efbeefbaf9dbb2eb75da76edf32d73324b4dddeb6ebb4eddba3717b23e5db9dbc19219f1d6da728981915e6dde8926a7b39bb34a52ad93576efbbefbe3efbeefbaf9dbb2eb75da76edfcdd6d65577eb36fa6b6ab5aeddf77df7c7df7ddf75f56c76d55b7f336d9b6d5dfcc655252abb3324b574df2edf99925a6dbaed3b76fb6ae6edabbe664969bff7beef5fbbde2c248824c4,0xab0accabb569aaac2b32b32db646535558566536d55b9df5024102412524b513111324318886d4ee1cd0a3063062882d8650490b4c4ccc4048469b4b379b4b378d2cd9a90d8cfe763066d2cde6a43633cdea6e77c198104d220330c68c6220ee1cf1b5b364c98575b64737d160458181041002323020c21022040200820211417ddb7db1b7db76dc6643520928a106c184608c11243632304608a20d8626a4363318988562c28201008823260830c198810f1569220267561188c6220ee1cc2803cee0cc408463110770e630460c1220b4c23230460d054482a2422268d4d1a8c96326d2cd99678ab4910133ab08c4490d8cd28f24dc762498420cece0c38c50,0x26494034104492c6e364a8da3258c8c9633b663595260d55522661b32ca10449358431824209a608630484134c10c484952608a4940a0821a6b2d7df7cdf75959526092a3552b212b2649a094d32dc664946869acb60941834a0609b4b3665976ad9965d5615995082249ac218d8914a64a0a0c18e5492804a0e1ab1224a93044c928068208f24dc778dad9b264c2badb239be8c96321a6b2ddb31aca9306aaa91330d19926e3b37976f1e496e3a9bd4dcefedaa719d41258c44ea81c2318883b8731301108416c18a318882ee1ca6a966d612615377319a04a2441644c2320914482a48444129a65b4091448298908889258c8c104a6996888836189aa59a6a,0x5525498502090ad18994631105dc39609082698218f06a9220909b69cc6233331b078354910484db4e6311999c12104d304317ddb7db1b7db76dc190d4824b0484134c10c47a9b9db12294c94141831ca92500941c3d319b996bb56ccb5d5615997b78ef77b1302609082698218befbe6fba120802a9100842609082698218c12104d30431240d0828210828210525255f7df37dd624100552201084d56244952608992500d041825060d28182fbef9beeb2b2a4c12546aa5642564c935082249ac218869acb628416c18a6f5373bc1258c44ea81c2fbef9bee848200aa4402109824209a608630484134c10c691841355891254982264940341055891254982,0x104104411124b1a28304a0c1a5030434d65a4119966cb5082249ac218c128306940c2fbef9bee848200aa4402109824209a608630484134c10c49034885134104411124b1b48c209b04a0c1a503060941834a060d215248530a24d4808ccb26aa5642564c92a10449358431a0b242c962662c122084045822821a6b2d7df7cdf75959526092a3552b212b2649a6c14808ccb365a6aa5642564c92a298b0464b1b0490ad3132c1ccc9a4c76412a19089335061863422408480882534cb408242d18990822081050889258c8a966888836188a96688226aab0accaccb44c078324322082022811822a59b409144829890889b049011355585665665a3254955209,0xc6c1c94c6c128306940c136966bb56ccb2eab0acca841124d610c4129a65a0412168c4c8c11834091448298908889258c8822a59904a69969aaac2b32b9accb4edbb6fb636fb6edb82b324c6aab0accb40944882c8984641228905490889db76df6c6df6ddb71959926355585665a048a2414c48444492c64edbb6fb636fb6edb8cacc931aaac2b32888836189aa59aed5a6aab0accadb2329aaac2b3286cbb4030484134c10c5f76df6c6df6ddb70d1b2ac58246c1b12294c94141831ca92500941c38925030d2026cb54c233996d969aa9590959324f6aa719df3bc212104903689024808d12049011e6a19a9011360f898131302434d65b0484134c10c441,0xdb8cc86a4125825060d281821a6b2d4208926b0863099418235340a0c3c74662c12208804504705f76df6c6df6ddb71ae499d56159955891254982264940341078e8c9a4480911145316082534cb408242d1899041140828441494948c11822220d862094d32d02094b4c4cf0d4678324321044022811822a59b409144829890889b0428e6486c64248a9b1940820800100882323020c36eb13281144020110464c10610d3596c12104d304311c114156244952608992500d041124b1a235192c6434d65b32ca1044935843184ca0c11a9a050617ddb7db1b7db76dc2e499d5615996090826982189092a4c11492814104325255589125498226494034104492,0x1a966810944cc0844404244212210910a84480008125900428900104802140820800100882323020c2a9040a8c88124a0451008044119304184248a9b191044110441a2409202220a4044022044110408284441120231609898121a6b2d824209a6086220841410829292a382fbb6fb636fb6e],
pack [0x701e3603600c0e0cbf7fbdd0c2fcf1e660c061f36706dc3c37f781bf8ec008009800069828020d00988831f64edac0079bbbbc734cdb018bc00c0800436ca00622080061006002002148106000c003001777ddf7dddf7ddf7736521025148d235acc0689ec01000dddf77df777df77ddcdb6cc306db6cdb31ac90cecd349b2006db6d9b662800084200001003076d00c1792041864090a0020086d9400c441235acc0689edddf77df777df77ddcdb6cc306db6cdb31b8d797ba604bc88de448c083dbbbeefbeeefbeefbb9b2908128a46c26b200d221b09dbedacc40ecd349ecc0001a7669a4db6db66d98a6910d9a4429d9a6936a4429003ac0141204f6d4b2,0x7ddf773ed98f7df77ddcec91dbf17efbeefbb931298041bc1dbeddbedac348ecececd40e77712801c25ce002002177407131b6c433324dbe273798808698808682020996c062d10200262021a65b018b4c140106f0ef1cccddf08e37839ddc01c279f6ddbf7ef606dbf0bef09042410efbeff1c9cf9f3a2821047df35dddb081efbfeffbfeffbfef698c2db6c85ee03c6c008010db018a0040085dc071665b018ae6658081320dbeff771c99e7cef0eff1ce1fbfddf195f9ce6839ddc01c261712207877f8e41ceee00e120040086ddc4339ca00400e1aff711fb9d66004c0083018662021648f0fdfeef8cafce73436c062e380d803041b67bdc3031e3c642f,0xc9fefecfeec36030f318161e0c061830187ff7b6effbc1beffbbbdec91827bb0c273cd0dbdc619e79a1b7b8c33cf370f6ffbc71fefe7f76240491efbeefbb9beeffbcfd4efbfdfbfdfbf5e3680c91e6982b0890124786fef037f1d988085923db31648f6fbbeee413dd86139e6eee2f7bb7f7f7870af6dfdb7f1cfddc7b7fde393fdfd9fdd80d80303cfb6edfbf7b036df85f7830186240491ffbdb77fde0df7fdddef066c018130000d01b201819828020d00d78c60d0d873b8057c3a0e777007090c830f7ba03c660e777401c2665010f71fbca03bfc5c3f7fbb88bf39ca3eeff711f73ac6d0192387eeff7127ee7586c0618011b40648877701c5994043df,0xeffbfef71df6d10e664c1ceee80384c36f718679e6c1df6ddf6c64873399ccc904060efb6efb6324399cce66486dee30cf3cdefbfeffbfeffbfef2630b6db21b7b8c33cf34050041ddc5ef76fefef0e15edbfb6fe393cc61648ed98b2476fbbeee4046048020ce0436f718679e6f7df77ddc6df73d46ef77bd436f718679e686dee30cf3cd320f17079b17079b1ac0d27befbbeee6dbee7a8ddeef7affbb8f6ffbc727fbfb3fbbe1bfbc0dfc77df7ddf7737ddff79fa9df7fbf7fbf7ebc13dd86139e6890124217ba03c6660a008350d873b8057c3bdf7ddf771b7dcf51bbddef50dbdc619e79a1b7b8c33cf371a7a23feee3dbfef1c9fefecfeefeee3dbfef1,0x46c9b6b0d80c2103c37f781bf8ec480923b6b648d24413dd86139e6f0dfde06fe3bdf7ddf771b7dcf51bbddef50dbdc619e79a1b7b8c33cf34c83cd60cbc6c9b6b0d80c38d3d11fc37f781bf8ef86fef037f1de37aff624fd9aff775b247df7fbf7fbf7eb827bb0c273cdc3ddb11799941302008a0c202102240491efbeefbb9beeffbcfd4efbfdfbfdfbf5e601f775b246923df7fbf7fbf7eb80604e4180c11b6d10ccc9f037701b70286d1e6f760c2f9c79b87fb93f7758da0324477db10e665102008ee0e586c06185010877701c585010f6d7df7ddf773b244320e0eda02008d061030021404387eeff7127ee759807eeebefbeefbb9d923effbfeffbf,0x30f070370f0dfde06fe3b31010ed98b247b7ddf77209eec309cf346d019223bed88733280100387eeff7127ee7586c061802140431b40648f7df77ddce43b247dff7fdff7fdff7fde7ddc71df7ddf77387eff77117e73947ddfee23ee75fbfeffbfeffbfeffbdbeee38efbeefbb9c3f77fb893f73ac36030fdff7fdff7fdff7fdedf771c77df77ddc877701c5994043b663df7ddf773edf8bf7df77ddc800004021b7b8c33cf37beffbfeffbfeffbc2209482604101ddc5ef76fefef0e15edbfb6fe3965dbf8e7ddd5246f39c9648a48f7dfefdfefdfa80d78c608838502204c83f0ee4f775e1dc9eeebc6d11feeeb300d067020ce044809221b7b8c33cf3401,0xfded3185b6d9e1bfbc0dfc7624049104f76184e79a1eefef1c3cfe7f3b04804130200860c204007beffbfeffbfeffbdb38e36fbbeee7eee3dbfef1c9fefecfeee0900f7bf77eeeb00c09c8da0324477db10e665186a477072c6b03498010021ddc07163680c910db6843332c1a8060eda022043061030021404387eeff7127ee7598040005b603141b6500c5077df7fbeff771c9cf9f3a8bccca0ee9b7dfeee3933cf9d12024886dee30cf3cd001081fbb8f6ffbc727fbfb3fbb0d80c200106030c480922c91827bb0c273cd0f77f78e1e7f3f9defbfeffbfeffbfef338e36fbbeee436f718679e6e1edff78e3fdfcfeec4c0d27eee3dbfef1c9fefecfeec360,0x1501086d032b208303cc10320819040cb0ff7f7f66bfef7b7fefe6bf7bdb077df7fbeff771c9cf9f3bf6fb353b76eda83ba6df7fbb8e4cf3e741b6500c50040100401c3b93ddd600fbbac0200c0100477072c01fddd60981067022404910dbdc619e79a008b83cd8d60692003df7fdff7fdff7]]; let ends := pivots (width 15253) 15 baseCode; let startsPilot := (width 15253) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 15253 startsPilot (fun x => ([ pack [0x9e0b87c1c81903e0fe81f03f81f916cb1005210dc11be0090587e0be090a181ec71fe11607bf6f5d857dfff857f8bfbf95ffcf23d81016200b],
pack [0xffffffffeffdffffffffff7faff5b64bbffffffffffffffffffff7ff57df5ffffffdbfff5feb9bfe8dbff7eff7ffd5ffffffffffdbbb76f77f],
pack [0xc05c231e2f4438f837fe7f47afbda2caae3740f16f62cbd56d35e61a4c5d5f605363febf5bfff7af8de13dff07ffeff7ffbfff40d99972f77b],
pack [0x3fa3dfe9c9b9c7c5ff01f13f81f936cb1bcfbfcfd19ff42b97cfb1ff1b8e1e9fef9fe1560fbfecdd857eff98d3603bffc6f7edffcab7e42073],
pack [0x6ffc7bbe27e5feff3dfeaf6aafddb4c8affadef02ee01fd7f97ef75f5c5747e1b8ef7ffb5c7cf7f78dff7fb7e3fffffef81f1e29c99cc2f77f],
pack [0x27a5f86524a4d417052b08108404804115d9bf2eb49d356fb2680483438800912a9000da014a0022881bf7aef02a4006a813809c0226842034],
pack [0xf87fac57e6fcbd1fc7ff0e50ae048043b4b5e53ebe7d2bfd6eb817e257d9557e1e701eab534318228883916fb48f40003fc0f3de132ff4f737],
pack [0xf9da54bacb596b2ac8d4d76d2a693688ab6aded35be6deb2dad353651ed74beff5efff655cb4ffd905c508712495fe49736832f79bafb6d75f],
pack [0x53d28d09090008681251513002981002aff65af56f62dbd4ed77e4894ed7576e9c6edfa95ed5c862084c2003453520d947e078d48ab4d2d704],
pack [0x42572fee7fdf797e80eaf6f2d64b681100020ca901d20288288117511020a1041100104000024dd00920c14b2420b20000e012b5101200048],
pack [0x20000000000000000000000000000000000000000000000000000200000000000000000000001000002000400000940008000400000a000000]][x]?).getD 0) (groupPaths 8 (width 15253) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xfffffff004100000007d822a005beb93ffffe77ffffffffc00000f7ffff7dffffffffff07fffffdfe3dffffdfffffc8a7f7fa83aea7ffffbe86508c2b9ffff07bfffffffffe0ffffe027cf7ffffffe07feeffbdbf7fffffb7fc1d73caffcdf1efffffff0fffbffdfffffd814b8fe63fffff1ffffffe7dcffffffeadffd6ffffffd57000080000001e6e084400333dfa4fff020c00001feff81e1aee000380c000020780300000167bdb3dfff7bffffdff3ffffff99edd25e04848000000bf9fe0783798000bf7fffffffffc3f9adc4be0000340000000376f049600683f37c245b3fdffffe7fc1fffffe00003e00820000e0003800380000f00030701054ebff,0xf63cff98003ffe010400dfffffc40f7e9ff0a2e9c000f00009fefec13fdfd83bffffff8ffc480001fd7bffc007857bca000000b7b401aca07fe179febc41bffc5c001171060000000e87fffdf7efe1ffb7d80000fa0ffefff1e7fec001ffff21e9dbf4ff74d2700dfffffc101efd3fe145d38002ffffc2000ffffeffff6602815f801f011f2c8854ffffff23e5b44cfff3377780b33867fffc3ff00fffffffc3f8ff9efa01218223ffe4f74b7fff800000005c001e00000001400000bc080000027ff7f9b016c108040ffffffdfffffff4b8fffffffffffefff7ffffff9fbffdffffffbfffef8ffff7fffffffffffffc3fffffffffffff807fffe7ffbffda0ff,0x2efc451e04030000000103ff81b03efffffff0c16001080523784e3ffffffe07ffffffffdffbfffffffe0780420000503f73fccfc048447ffe1fcfbdf5c20df878000000050f80180040000000001001b01fffffffcffffe0effffffffff01277fffffffff827fbfb075018000000001e41c40027fbfb01c981a1fcef7dfbf869edf6000087f600fee0c000003f7fa7ff7e06b800000fe6c007a4000013ffff827ff7e02137ffffffff06000001e4db00425000019d0ffefff1e7fec001c2f7ed788304000febdbfe003c2a5e50000003800001ffffcffff3858015a0d7000001fcd800f48000027fbfb04fe6f4045ae619d0ffffff1f7fec001ba1ffdf,0x300000007fffffffe23bffffffffe1ffff17fffe02100002048760000000001ffe80ffe400001dffffffffc3fffe0c0000000003f0f01e07c00001dfffffffff0ffffc080400000007f3b03c49a40003fffff7ffe200f01080001041013c090000009fefec1d406000000000742809fe24687f3bdf7efe1a7b7d80000127003c1d3a07ff2e0180000000d38040c74023317fedc656f27182b070404f9eff6ff7f9fefec06387ff94efffffff0ffe08a0007bffffff0d7000001fcd800f48000027fbfb04fe6f404264f8b8a1ffe163306efffffff0fbffffffc30bee9ff0220e08083c084600000000000effffffe19fef81614ffc420007f7ebff001e54eb38,0x1fffefffffffff95fff810ff0c43bc02053ffffc00fbc1f8f7c5000003fffff85bf571fc1059fc0fffff80029fcdfeff3ffff80fffffff822000000001ac1140010bdff5e20ffc006fffff0cff4ff03ffff822000000001db0389b00001d0fff7ff1ebfec001f7fdf04a800081ffffffc01fffffffff104f74bfffcffddfff01fffffc991dfffffffff0f7ffffbffff9ffffe007de0c0200000ff3fdfd83f28e87ffbff8f5ff6000d5880397ff1000dffffe1b0400000000fd81fc9800027fbfb077ffffff0768e87ffbff8f5ff6000fffd3dee877ffffff87bffe2008b89]; let hi := pack [0x8c186202000820145a424146c0000188000000003fffff0800008200000000007800000201c20000200000375808057c515000004160a9325460000f800000000000400001cd83080000001f80110042008000004802828c0000320010000000f00040020000027eb47019c00000e00000018230000001520029000000080c2001000000c180060100c4c2043000c401000020100001e4013000773e007d387d004c00e9842400000000000000c000000261221a18000200000140600007c004c004000000000000002422341f8c000c000000c0900320801440c83c024402000018002000001f003c1f44130031c03c780c7c00f0c00cd8f01831000,0x8030043f00001cee96120000000108160011c1030010ffff601013ec02027c4000000f0000000020004000000008000c00180484a0e52008002860142220003a3802e8cc031807ff1600002081000004827df03018001000018001f8000000616040a0080040072000000002102c0023820600100001d71f00000000099fc22a07fc0fae09327ab0000005c124930000c0088414c40100003c00f000000001407006101c2de7cd4000b08a4800075c07000a30021d2140002b76d4143e73780050008064fec3fe7fbf00000000000000b4700000000000100080000006040020000004000102000000000000000000180000000000000038000180040025f00,0x6010039aa1d3e003030602fc007e4fc0000000043e9ffef7f8dc87b000000001f800000000200400000001f875800000ad408c03303f979a80002030420a081207875c00000ad07f47c781e00000002ffe4fe0000000300001f10000000000fad800000000002980404f88c050c1d000021002298180404fa1416580310820400161208f7e07808000118263818c080580081f90582c0001930005b7fb02c00007d80081f9c4800000000c00300041b040034032102608001000018001f8005081284641000101024000002458006000c047ffffe000000000c7a7fea5f2080c0020326000a6f740580404fb0190bf025102608000000008001f804100020,0xd8c8fff800000000d4000000000100000e80001e501c001836810808000002001400018ce0002000000003c000180404000001c0f0801f019c00200000000000000031080c00000380c4003a613e0040000080018010f4020000fac40c3f6378007601013e23e943af43000881346015b9600c42081000584823dfa3ed0e8c2c2c13000d1f65597d7012c552b088f9c4e001201890d80254c8f89a0610090080601013f9c78002900000000c001f757ff84000000f20b058000326000b6ff60580404fb0190bf389306475e00009c40900000000c00000000300411600f8811f137c3e78006060c07fff10000001e60107e9a80000000080014000000030003,0x10000000006200040f0003bc43fc22c00003ff043e07083263fffc000007840a8003e22601d000007f8160320100c00007f0000000440031010006500a0d2204200a119003ff8000000300b00fc000004002001000e0400060180c228000800014011b8008020fb50ae47e0000003fe0000000006a308a4000300200007e00000166a0000000000808000040000600001ff821f3c00ffff00c02027c0530400040000a000fc02a77fc6800efff200000e081842c000102000305c70180404f88000001e8911480040000a008bc300004210400000000400001c017476]; let ij := (mergePlanes (inflate 9969 5509 (minus lo hi) (lookup2 5509 7 793 11 [ pack [0x3d],
pack [0x5f],
pack [0x0],
pack [0x7f],
pack [0x12],
pack [0xd],
pack [0x4],
pack [0x7a]] [ pack [0x48b],
pack [0x5b5],
pack [0x4],
pack [0x7fb],
pack [0x468],
pack [0x77e],
pack [0x6fa],
pack [0x1]] [ pack [0x28003907fffff90000200700007ffffffffc2000065ffffffa1b7fffc0000301fa0fffffffff000020337ffd15fffc20283fffffc0fffffff87ffcfcc9bfffef7ffbdffdfdffff6ac30fbfffeebfdf5d9ce7bfffffb044b06eb6edbb77bb6dbdbbd60cde574042000250801a4c054aeb7fefaa53c1eeef7dd5adfff55fffffffaea7bbbde08960f1fefb7e01fc3f85ed5fe5d5adfff55ffffffc07fffffffd0cf067fcf2ffff3ffcbb1001812af81576ac10f7fffbbedfddddefeffffda230656002f805c04c8fc040465a9a6654044032900007d98feceaffdf8515825862bde6c043021f6abeb7eed5fb70ef3c3b7d8161f8f5ffdd7fdefff64192453bfff,0x40000008001040000000001efff3eff3bf7bfe00ffe5c000998003ffffffffff5fffffff9c381c829360837ebec0041fffffffffffffffff824a9f00341401d0c8bf0ff98080010802ffd00fff39fb77edbe0ffff1de0c27f4486810c007fffffffc0bfa1cff5fff0088503fe101cffffffff00404bffcdfffd3e100009200190000000000000008000001000208000001314703870e072382e6381cffffffc0000831c60c0039003e401832060038407fffffffffe003870390526c106c9f4801c450c6269003108460c003fffffe41122813d080a42029fffffffff98004010210e0007fc80107ffe840c0198000007900088008021081ffff4,0x1ffe70dff003fffef9ecde6c199e5320000fffff973dc07017ff80ddcc52e3b2f4114130000110704008701c122b10280000002818c4728c78000058ef0fde010a0670023a00023130e10141000601c03e41f807fffffffe0ccf29912e3a5d00503188e518f2c8006080507080e11d2efffffffc0503188e518f59b0002bf3ef79c0000808ef0fde00c03807c83f4cee80000e781e03f380ff8e7f7ffff00000180700f907e99dc000000bfffe00000360],
pack [0x2807290302200403b72f8607080050400000ae285ed000281359c00001830301fa0fffffe00000002022800177000020280002818000000377800303de4000108004bf7a0200009402004000133fffb99c604000004fbb4f91491244884492424bd60cffd7ff09ffff5a0247fa054aef80107257d61110822a52000aa00000007ff844421f769f71feffb401fe3f687b9ff22a52000aa0000002b0000000016612b0010500004000081dad7ed507eabf40000800040fa02222101000022230657ffc07f83feff02e00015b7d995804c836a804105810001500207b15bda782840600420210954148112a0480003a3e7a0140010a0020802100080300002bfe0,0x80b040cd0eac001f7cf00fe7e202000701ffefffebef1f4037fffe5c0b0c10646bf3ef79c005bf9f7799e3fdf83f3e0f3ffbc0324febf3ef79d5f9f5bcc83fe9e83f414a1d0cfc0100300bbb90bdac01078001604881240abf791de0c24004840d4adfdffff000028821c802000808f51e00101c57fffbfa00706bffcdfffd3e100009200190160818c40582198003ef9e01fc80000e1b7c71ba70e37638eee38ddf04400000088f3ec0f11f9b1fd72f7e00781f861f80282000011e3c7fbf07e7c1e7c9f6001c7d0c7e4c0031e047c032382200101ffebf390acb42b2dfffffff001000439021cc00f802ff9fc000847e0198fbe3879ee2e00087210f100000,0x26efffffc00beffeefffc19dfd3a000000007ffffffffffffffdfedf2e3beffffc13fd84dbbfffffc7bdfd22b7ff87ec28bfc1dd7f3dffdeee178ef0fdfffff067ff2bffffa3130e17fe1ff1f01c0be4bfff8000000060defe9d32e3fdffc78318fe51ffbffff71ff7f78f8ff1feffffffffc078318fe51ffdffdfffffffffffffe28f8ef0fdffce03807c83feffffffe1e781e43f780ffbe7ffffff000001c0700f907fdffec0cc2fffffffff887e0],
pack [0x7d0f8eefb0220021c48f07eb8f7005040000071d68100002810050000327cfc0005401fffe0000000e00600000c00002028000281bd044b07ff80030337dffff7bffdffff5effffbfbffbdffff50060bfffffdfffffdffffff75b76ddbbddb6ded008135e093fb5ffff59102222d88d578010515931f777beead6fffaafe08960aea7dddeffffffe02c1590001a0268128216ead6fffaaffffffd482589610899454a0515596c444bde1253bf5f7daff7f9ffbbfffda121eeeef7f7fffe8100989ffd07fa3feff02e84891d7599680a585368032ad81120f57feffe0c7fffc9db2380cb087bb55f5bf76afda7793e3b7f03e7411ab2ec88e77ffa4192453bfff,0x474ba712b11007e0830cf0181dfcec383e05c01020000300000ffc0074b2759b2bf3ef79c005bf9f7798000000c0403047c6d2cdc1ebf3ef79d5f9f5bcc800186000c0b582f900040000144470425c0100800d000000001500000001b980bffd33b8005ffff00001880000000000008b0000101f57fffbfa8e8b9ffffffffffe2003f2441e28e974e11a3a5d6600fc10619e031c6e30e0000604000000030100302f0440020980010d000620846040400040032081618028200000610000001808060840b10300032001c20600110032cdb82200086001c0d8152485493fffffff0000188470823c3400000070000084010067041c60611c103108e410f00008,0x1ffe61623ffc000b71917e6837be4d40000ffffc6d357f4feab2ff8d000002b257ffc13fc00010703ff00000000207f87e00002410c4708c6deee050000041ffff067ff019fff80010407fe1ff0500803601affffffffffc1ad726a0003a59fc183108e410faffff4000000000001d2cfffffffc0183108e410fd9b0003ffffffffffe08000000c1fc603807c82feceffffe0e0000000080558e0a7ffff000000c0700f905fd9de000000ffffffff80360]] [ pack [0x20448974000000000000000000001e8000000000000000000001ebb558000000000000000000001ffdf07f84979df4fde77a7fff79df4f79de9fffcfffffff7ffffff000000000fffffffe0000000ffffff80007fe9043ffde0288fff0000000000000],
pack [0x3effff7e26ac0060280415929451ff8000823005f8e31c008200000806024108d9101fffe0904220020a800010002018000000000000000000003fff00106fe00018123809320400038000bf1c638ffffffffffffff043ffde0288fff0000000000004],
pack [0x4489176262c00602804159294119e8000823002001c03808202144aa6004108d800000000104220020afffb68620b0218858fff8622b1862163c0000000090000000000e00020fffc7ffe400380700000000000016043ffde0288fff0000000000010],
pack [0x1ab36608008000000000000000406100000000080700e0000001ebb558020000011000000080001ffdf00000000000000000000000000000000000300000008000000dc716cddb0000000100e01c00000000000000000000000000000000000000000b]])) (inflate 9969 2297 (minus hi lo) (lookup2 2297 15 428 22 [ pack [0x931],
pack [0x22be],
pack [0x496d],
pack [0x400],
pack [0x3477],
pack [0x5fef],
pack [0x190],
pack [0x3e67]] [ pack [0xc12c4],
pack [0x1bea],
pack [0x2ebb4c],
pack [0x14411],
pack [0x6ca94],
pack [0x1324dd],
pack [0x20412],
pack [0x3cfbe9]] [ pack [0x18000002a07533cfc0078080000f8c27206f480800c7f82d00000040001000401037c304038007870fd1a0252707767df69f671f1f3ffffffffef7803ff5fba803efcadb9e00000fffff3ae67fdbe661f401d8fe5038e89c3d1fffae93264fffff9f8f0fffff988e07e404f21ffffe037d200001000148e7a3040009c08fcadb9e0001fce70e81f6beece003ff9fcf3ba25593800003743a91ff97e227e0000800f879f795f37000000a180c0f968e227944df34fbf64efb271110220a01dabf0322378180018909fa37dfffb8002635194efb0007f1c0007abbb2f7c48f067023bfffbffe8c8519f87f11ffc3efa837fc401e048348c88fc1819223ffff,0x1effefe4c0000030007ffdd7fa180e1e8756003ff9e0d89c5b03bfff55ff814],
pack [0x7c6783e6012818ff3c3c3278080000f8a28e66f4c3800ef7fc777fff67bcfbf1fffd03bfde7fe0000000201002523001218e28000010001e1558fb80780031683a003e000000200000020a30d620703e6007001983a5000e8800404900000000df78618084c03d0bd360437c70de99e60000800400100014ae7a7e3c00dc08000000200000fe3320636d6600000a4194119be002881001310c0963f82e65be1900800f809f792f37000008a3f0030960665b944dfb7ffff6fffb3ffeff1766effdffd23dffef3ff837ffe7fdfffb8032ed569fff83e67fdc0027a9bb3f7c4cf027fe3afad80eeecc41fffa310ffff97a03fffc01fe6e3c8c887ff809221ffff,0x1bffffb40e08c903847ffd9ffe18066e9b480007f8e010a358b9bffffe1fabc],
pack [0x70460384002800033cc00078080000f88202001c8c80087882e77fc167bcfaa1fb7103643e7de00200042011ae7a3c4725df78060998a7fffffffffff800314806003f002181a0000032ca338621f203e0670019838500f1f80cc04900000000fffe618094c03d1bdbe0477c71ff99e600028a008090001500423041043c09002181a0000f0a506002496602003fff94f1b8255938000037000903f97c02400000800f810e305000c30000a180001e7fc027dff2054fbea9ff54f011a334a019c3103223a01f36ffdcdfdb7ffffff0206110907003847f3c0027a9bb300048f02403c5fffc0ed1b3bf13022effb0387dfe6307fe6191c37377b01ff6ddfff9b,0x1ffffffc0e08ed03847fffdffe18040c02120007f8e01080f805bffe611fab6],
pack [0x60000002800033c1c0078080000f8a28e1ffccf8009708168803f9fdf060fb803ffa45fc2380200042010a25a3c0120003800081603636aa7847f7803cf47fe003f000000200000cd35f086200fffe06700198c7d007ff80c41b6f100c80b3ee7df7f8fc0e30de47fc3ffc000f7dde03580008090001400423003041c0900000020001b0a1020024966000035b994f1b8200008000031000903f82c001e0000800f80fe3007ffc30000a18000086040039448334fbea0ff50301e5fcb7fe9c1101ffda06fc918319fc7fdbbfb8000611090f780007fdc0007a9bb3f7c48f0245e1bd6d81fc080011305e00fb03878026304006000000000301800001ff9b,0x16cf0c6c0000ec0000688fa71a180c0c02000007c8e010a3f8bdbfae601cf5c]] [ pack [0xfffffffa1e801fef20fff008000ffe78f800205ff30fbe3fe0701003fdbe07b7e80181087a10207f01ff000b6fff707e19840800000],
pack [0x3501000010d0fdef506005d07bfd3f81000843407efe87326cffbf7fffe8032713b7902003c30301cb00ff0003fffff7bfebf],
pack [0x8037f9cd1d0018dd100002011035d187077f9fa00d4041be160fddb80241a7f8894703ef007fffc841fc01c06fff007e18840880000],
pack [0x80081002028000202f021d4f903a2e04000023c01944c1c108802ac4b581d84d76baa61fcd8881037ffd01ffff3b800218840080000],
pack [0x1e0000c00000106000000000001c000003000000700003000000000000000032000000000000000000028000000800000]]))); let yx := (inflate 9969 2297 (minus hi lo) (lookup2 2297 3 744 12 [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x7],
pack [0x0],
pack [0x5]] [ pack [0xbb9],
pack [0x5e0],
pack [0xa19],
pack [0x5e0],
pack [0xcce],
pack [0x629],
pack [0x15],
pack [0xfea]] [ pack [0x1fde00fee1b3fffafffc0f67c8f3068ffffffe00bff188bf87fcfffc07c20fcfe43ff20c3e03fc7fffffffffef1cffffefe71d7ffffe1f8028000801079a001f006623f03104046834830c02ffddf82019ff931098007fff1f7ffc0000d17fd9f0000060079c001fb9bc03e403fff80001ffff7fffffffffe71c7fffdff4c1903104042010439cffffedfd9fe620001941d9df88681b0d32ffffffff7fddfc07b0d868fff0eb6f000ff310be7f3fff8e8ddffb440097ffe326f197efffe37e6fb970ff21f27f83ff8b7ff87fc033b8371ffbffbe00fee7fc12367ffffe001dcfffcfe0003b0000684106078201983c90080a038001e2608000083e0100020000,0x110010183e38378f8c4002e8041881fd7ebe620707ffffffa7feb802cb004bc],
pack [0xe7e7873f7e5ea0f873cc33b8378cf9708e2fe6008cf677b7803caa63e5c20c44e008320c1e00e065e7e7ffffaf04b7ffe7e71d1fe7fe1f88280008010065c0170079dc1fcefbfd97cb730c023fc4782018679ceeff00503f1f1cffe000be9fa6f0000060079ff01fb89c03e400fe180001df7d39799f2f2f670433fc12703e7fcefbfddfee40841e83e4fc8cf9dc001fffffc2779f65f2de747a93ff17c03c19df27970870e307000c3cefcb9fcc1f868c03f944001fffe326f19747ffe37e6fb9700321f21f80f18b19f87fc033b8cbc67139be073f780cedcbfabbb20826ff0647e000123e000801000002019800e808020000000000000008000100020000,0x1100101bcfcf2473f7c002e805e7703c0e1f9df801e0d89ca3064002cbe04b5]] [ pack [0x800150400940104400040ff032004138401012007ebfd9f7ea30f7ddf8ffbcfeb1024200046020020018f8588601fc5fdbbffed20eb108394000089030fcb011f00000210ec00084c3000202058b0c10d40483fccceb01bf7f8e6095e8],
pack [0xc79e422201400003fff883f3920340104000000000000000014c0020000000001900680004002002b378f858860100002000012df0004a1d00ffff1438fca6e1441fe4186fffff0483100202010b0c10c9f97fffeec3ffff7fff6895e8],
pack [0x1304488001bc40004000c200001ae80109a74000001008000000000000003b13fc23004642006b379c0850e260010000802000003982041cf78f000035913fa0000679023eff07ce101080ef717206bfb7c00001000008000002287],
pack [0x883000040800020c00400400412861650000000000000000000000000000000000000000000000000000000000000000000000000000208000000000000000000000000000001000000000000014048000002c01800000000000]])); Veto.mk 9969 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xf,0x2,0xe,0x0],[0x3,0xf,0xc,0x0],[0xe,0x2,0x0,0x2],[0xe,0xc,0x1,0xc],[0x1,0xd,0x3,0x0],[0x3,0x1,0x2,0x1],[0x1,0xc,0x1,0xc]] [5, 61, 111]) (let caps := (lookup2 2159 7 312 15 [ pack [0x5c],
pack [0x33],
pack [0x4],
pack [0x7f],
pack [0x4],
pack [0x64],
pack [0x2],
pack [0x4],
pack [0x66],
pack [0x4]] [ pack [0x1246],
pack [0x1606],
pack [0x608],
pack [0x56cf],
pack [0x10],
pack [0x7714],
pack [0x7236],
pack [0x7610],
pack [0x1ff6],
pack [0x0]] [ pack [0x5886113e7fb7e27f903eae0a407fe0150806b3f0d24fcd48003a5e07224500202001bcffebc000200210cbfffde00009402197d7a0102008ccc822c14488bf63bf000b4c801aeeb0ae01227de51a1f6caf87c3be72301620ff4ff9efffdc0338723bd0c83208ee00d02400249037991e009820077fe7be7ff0806eb80600e9eaa002400df3f3bf01fe3c0805fa1ce42fff806005ff498780ff09fe7e10bef8002802f6e7de43ffe2fc390845bd4fff01fe1fff830bef81f07fffffacbf80104614c0c4330cc655789f000200045bfcdb4ce19800044800465f7fb00db00186ffe00000018d580044200432fffef7000004c0184bef0f7004000222c683000045,0x7fffcb820000440008f7be1eb000],
pack [0xd886113e7d682240103e400aa0607ff50806b3af3e482338003ac2072245ffe02001bcfc347ffe200210cac0801ffe094021962860102008ccc822ff4488bf93a0000b4c805601a0c3f922fdfbfdd003b407c3be727ff620ff4feef0405c0338720050c832769000d024002490379943ff9820077f58fe7c00806ebbf601e9d57ffe403df24c40808183f805fa1b3bd001ffe005ffb7f440c0888161f0b107ffe802f6e733be001e83870845bd4f878181de007f0b107f907ffff9b24500104614c0c4330cc6557a20ffc20004da4236341a77ffe448004e5b984ffdb0018100000000018c27ffc420043240000cfff004c018ca90e1ec04000222c683000044,0x7e0038040fffc40009f541a0cfff],
pack [0x6efd08b87d6c3240103ea18114606018b533f0bff6480b3800004020004100359d4efc3e77c0011de00bc3cc800000ffc9418778400c0000402000419c6af3ef20000240001b02b08000ef443fd81000f400022000301fe2e90feef640604220020080000008b00000000000002401160082512be35fbe6774004210008a88dfb000980c024c404080000cc1d01b3bd90180113c17ff8428c008806d101787c030c0f40733be9002ba37c001042e7f51801f180201787df07ffffbfcc79400058030000100100438000017540a43e312b10150001dfe48b61bb8000ffe4981fc000004000cc000577c22b05e4085000cffc26043b895fc100a00000008040004,0x7e007c00000026a814854041c000]] [ pack [0x49378b8bbcc048e207f11e08bc3a270078041808203341c176083c107a5a39f200767cffe1cfb7],
pack [0xc35714c80cce50e5e0721e490cc107078fc018ef204507079540c993a4a98603e091b907e1c38c],
pack [0x81880e84f03630060006008406d18000f8060202031c101d6a80a03b9466031f8604400000408],
pack [0x7400002280013000000000001001108004400418000000c000100080001a07ce00c00000060001]]); let marked := pack [0x4000000000002000002c000000002010000000000200010000000000000100200000000000000000000000000000000000000000000000000000004100000000000000000000008080000000000000008000000000101000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000008000000000001800000000000000000000010000000200000000000000200000000000000000000000200000010220e00000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004,0x0]; Trim.mk 2159 [caps.take 5,caps.drop 5] [ pack [0x3ffc001e712402401f01811b0220400ffdbbf0fe00480002e3e803c3a032001fff6efc3ff80001ffe000e205000001ffc00184802b939f8020170000ff6efd8bf0824350813992530207ef7d71000000041e07fbd2000fe0ff4f0ef6403f87ffc0047079008011f1de41f477dc400020007ff5bbb9f82f7f02e17c000fdee8600003f804020e4008800007e0ca1c384900007f7dd3c2000440088020001000001fe0ba87c385900080002e49e83e700080060000010000800c01847c406838025cce7e00e02bc00800003ff000422212f80000001ffe000390a0000ff801c1b01e3bc0d80bc0007ff80038128000000fffc0004040104307813918d1b0886303,0x7384be1840007fe000c46001f000],
pack [0x3fffffffffffdffff3d3bfff57ffc00ffffffffff5ffdef7ffff7ffffafe001fffffffffffc001ffffffffffffe001ffffffffffffffffffffffff80ffffffeffffdbfffffb3f67c2e07ff437fda3ffc7fe7fe3fffa00fffffffffffffbfff3ffffdffa7ff89fffff3ffffffffffff9c007fffffffffbfff7ffffffc0ffefeffb003fecfdfffff4ffe7c07fffffffffffe007fffffff8fafff3ffeff0fffffc01fffffffffffffe1fe7effffffffff5ffe3fff81fffffdefddc1fffdfaffffcfffffffffffffffdddf003fff7f77ffdbffe5d0001ffffff7bfff900fffefedfffefff7ffefd8007ffffffdfffff7000fffffff6fff9fffffffffdffffffffbfb,0x7ffbffe3b0007ffefeeffe5ff000],
pack [0x3ffffc9efde5dbdf9fd39f915fffc00fc7fbfcf9e5ffc44646c07ce00210001e91feff3f078001ffffeff7ffffe001ffffc18e879b0f900020300000ffffff6bf8c7f3f781bbfe7f2c07ff7fff1a3d6c77fb87fb9e200ffeff7feff67f83c7fbbe1e9c7f1c01de71fe3c3c7fd03ff83c007e9ffbfbe72e640ec772000efeb7dfb003ffcfcfffff6efe5c07fcde7ebfc9fe0078ffc7be0fbfff7ffe72005878001fffff9fffffffe0c408ec39c42e087ffe3fff80058781c00dc1e639f81c0041dc3e6410201a44098f003ffffb77ffdb49e090001fffffb7bfff800fffebedf7f2197573ebd8007ffffbfdfffff6000fffffe046c71a60fe7ff7c489080770a2,0x7bfffffa40007ffff6effe4ee000],
pack [0x3fff4fffff3fd7ffff13bfef5fffc00efffffff7d57bdef3fbff7ffffdfe001fffffffffffc001ffffbbffedffe001fffb7fffdfefffffffffffff80fffff7e7f7bb5ffcff3b9a733e07ff7effda3ffc7f9fffe5f3a00ffbfffffeffffbffffdf3ffffdfef89ffffffdfffffbfff77b4002fffffffdfbfffffbdfffc0ffeff7fb003ffcc3fffff7ffe7c07f7ebfffbfffe005fffbb7f8fbfff6efeff0ff7ffc01ffabafffbbf9fe1fe7effefffffff77fe1ec781f7fffdafddc1fffdfaffffbfffffdfefffffffdddf003fffff4fffdbbfe5d8001ffffff7ffffb00fff5ddfbbeffeeedddcd8007fffe7bbfbbe77000fffffff7fff9fffffefbbbffffffeef59,0x7ffffe1bf0007ffffedffe5ff000],
pack [0x3fefffffbfdfdfffffd20fcd1fffc007ffcfff7ff5ffdef77eff5fffff88000ff3f3ffdef7c0009f3f7fffdffce0013fffffff77fffff3ff93b9ff80ffffffefef7effffffbaec6f1e06ba7fced833fc7bfdffffffa00737fff3ff1fffbc7ffffffa7fffff809fffffffc477fc7fffbc005fff5ffeffb6fcfffffffc0d60ffbfb002274ffc7dff7ffe7c002ffde7fffffe002d8ffdbf8dbfff7ffeff0fffffc00937ff78ffffffe1fe7efbffffef8f7ffe3bff81fffffdefcdc1ff98fafffffbf7ffeffe13beffd9df001f7fff7fdddbabe5d8001ffffff7ffdfb00fffffffdfeffefffff4d8007feffffffffff7000fffffff7fff9effffffffe5bb7ffffff9,0x3b84ebf840004e5fbef9fe5ff000],
pack [0xfe7cff99f1fd7fff0122e6417ffc000b7c7bf01d17bdef5f9175c3c7fce00019f91ffcc8fc00019195fdcd2fce0003f7fffffffd5ec6fffdfefff80bdfbf767e7381fac7e1288201c02ba428ed833fc6b807a0421a00733e0b3fe1fbfa07b0431fbe3a1ff88ff8ed3ffcbb4ffffff8000035f4f7e0790fcfdbce3fc0120f73fa000060e3c423f5ffe6c0003e9e1787efe000586283d8cafff5ffecf0fe7ffc00010b27813868fe13e7edb8797ef8f5ffe182781fe7ffd2fddc1fffc7a97c7fdb331fbffdff7ffdddf00070f5e6c5dc087e5d8001dfdfdf7ebbfb00db65dfbabebfe0eddfc88004676e6bf583e75000c7fffff7fbf9ffebe2bb3f3efcf74ec58,0xd800a01b0000e1ebcd92e57f000],
pack [0x2efdfff9ffdbdffff0d23ff75fffc008f677ffb1f0ffdef59d057c385ffe00119d9dffef0fc00119d9dfdcf6ffe000ffffffffffd66c4c777fe6dd009c3bb76fbffdbfa77e93fe2c3c07ff42beda3ffc6be03a000da00fffe0bfff1bbfa07b021dff8320dd09fe0ee3ba0bb8e3b8ee880063daefff679fe7fddee35c0bbab7ffa001ffcffff3bf7ffe7c04dbddf8fc6efe005ffe2f7d8fbfff7ffeff0ffeffc011ddf77f1fc6efe1fe7eddb386bfff7ffe3dff81ffeffdefddc1fffd7a97c7fdbb3171ddffd36e9ddf0037efdf7c7ddbdfe5d8001dfdfdf7eb3fb00db6fbfaf7f1931d7bff980046767fff777ff7000c7fffff7faf9f70741f77ffeccc77fcba,0x4dfb0fe3b00037fffeff9e5ff000],
pack [0x3fffffe7feffddbfefd3bfff5fdf800fffffcffff5b7def7ffff7fffffee001ffffff3ffffc001ffffff3fffffe001fffffe7f7ffffff3ffdfffff80ffffe9eccf7ffdffffbb647f3e04ff3f65da3ffc7ffffdffffa00fbf9ffff5efffbffdfffff97fdfff89afff3ffff7efbfffffbc007fffffc5ffbf9bff7f9dec0dfe7eeab003bfcbfffdff777e3c07ff3fffd7bffe003ffbffca8fbbbf267eff0fffffc01fbfcffefd7bffe1fe7ef7fe7bf9ff7f7e3fdf81fffffdefddc1fbc9baffffffefffcfff9ffdbbdddf003fffff3fffdbffe5d8001ffffff5ffffb00ffffe7fffffffffffff98007fffffcffffff7000fffffff3fff9ffffbffffff7ffffffffb,0x7ffffffbf0007ffffe3ffe5f7000],
pack [0x19b76ee7deb7ddbfefd3bfff5ddf800efb7ecff7f5b7def3bfff7dbeddfe001ddedfb3ffdfc001cdedbb3fedffe001db5b7e7fdfeeffffffffffff80ffffefec5ffffcffffbbfe7f3e07ff3fffda3f7c7ffffdffffa00fff9ffff3ffff9ffcffffffffffff89fffb1effffdf7fdfffbc007fffffdfffbf9bffffbffc0ffe5fffb003ffcbffffff7f7e7c07ff37ffcffffe007ffbffff8fbfbf777eff0fffffc01fffcdfffcffffe1fe7efffefff9ff7f7e3fff81fffffdefddc1fffdfaf7effffbfbbbffffffffdddf0036ddbb07ffdbffe5d8000cdadbb5bfffb00ffffe3f6ffffdffb77fc000776f7ecfd67ff5000fffffff3fff84fd11da4ee9327ffd9ffb,0x567ffffbf0006dbb760ffe5e2000],
pack [0x3fffffe7feffddbfefd3bfff5fdf800fffffcfeef5b7def77eff7f7dfffe001ffffff3fdfbc001ffffff3ffbffe001fffffe7ffffdffffffffffff80176ee98c5fffe41bffbbfe7f3e077702beda1ffc7bfdfc45eda00fff16fff16dffbffcddefffaf96ef89efff2ddfffcb2fcb77bc005575bb81f82f9bf77b9de40eee175fb002ddc80fffff7f7e7c07ff27ffc7b7fe005bba2b7d87bfbf777eff0fffffc01fff49fffc7b7fe1fe7ef7fe7bf9ff7f7e3fff81fffffdefcdc1ffc5baffffbfefff9feffffdbbcddf003fffff3fffdbffe5d8001ffffff47f5fb00ffffe7edff5c7bf6ef7d8007fffffc7edfff7000ad6eb773fbf9ffffbfeccff7fffff9ffb,0x7fffddfbf0007ffffe7ffe5f1000],
pack [0x2eddbbe1fedbddbfefd3bfff5ddf800b3dbbc0ee05b7def7ffff7ffffdbe00176f6ef03cf8000176f6ef37fbffe000ededde7f7ffdffffffbf7fff80eedde1ec1ffffcbb7fbb7e7f3e00ef3d611a3ffc7bfffddfffa00eef00bff109bfbffcc7cdffffffe389efffedc3ffdb6fc006bc002eeb77c5df9f83ff3f9dfc01de48603001bbcbfff1bf777e7c07ff27ffc7b7fe003779d3c20fbbbf777eff0fffffc016ef499ffc7b7fe1fe7ef3fe7bf870777e3fff80f7fffdef8dc00045baffffbbe7ffbfeeff7dbbc4df001b76ef3fdfdbf7e5d800176f6ef47f5fb00ffffe3e4fffefffae3758005dbdbbc5edfff70005add6ef3fff9ffffffffd5ffffffffffb,0x447ffdfbf00036edde3f9e5f1000],
pack [0x3fffffffffffdfffffd3befe5fffc00ffffffffff5ffdef7ffff7ffffffe001fffffffffffc001ffffffffffffe001ffffffffffffffffffffffff80ffffffefffffffffffbbfe7f3e07ff7fffda3ffc7fffffffffa00fffffffffffffbfffffffffffffff89ffffffffffffffffffbc007fffffffffbffffffffffc0ffeffffb003ffcfffffff7ffe7c07fffffffffffe007fffffff8fbfff7ffeff0fffffc01fffffffffffffe1fe7effffffdfff7ffe3fff81fffffdefddc1fffdfaffffffffffffffffffffdddf003fffff7fffdbffe5d8001ffffff7ffffb00fffffffffffffffffffd8007ffffffffffff7000fffffff7fff9ffffffffffffffffffffb,0x7ffff7fbf0007ffffefffe5ff000]] [(inflate 2159 36 (marked) [ pack [0x80084039],
pack [0xba0f5bfc7],
pack [0x3470200c6],
pack [0x498286139]]),(inflate 2159 36 (marked) [ pack [0x7df2a61c6],
pack [0x418286138],
pack [0x3c70200c6],
pack [0x418286138]])] (inflate 2159 36 (marked) [ pack [0x0],
pack [0x867d79e00],
pack [0x47020000],
pack [0x0],
pack [0x0],
pack [0x820d59e00],
pack [0x8e7d79e38],
pack [0x418286100],
pack [0x2861ff],
pack [0x798202101],
pack [0x7980840c7],
pack [0x3000000fe]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 637 117 (pack [0x1e000002300000000d3310000015b0000000100000010000002c0000d59c000b212000007f3000004600600015001400091a1000085b8840b253eaf8000035cc00000000300000f0000006000000096f]) [pack [0x1fffffffffffffffffffffffffffff],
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
pack [0x3000000],
pack [0x1ffffffffffffffffffffffcfe0000],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1ffff],
pack [0x3ffffff],
pack [0x1ffe0007fffff0000000000081f000],
pack [0x1ffffffffffffffffffffffffff000],
pack [0x7ffff0fffffff8000000fff],
pack [0xf00000007ffc000000],
pack [0x1fff800000fffffffffff7e0fff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x700000f0000004000000000],
pack [0x16000000f80000fe00002000000800],
pack [0x1ffffff8f7fff0fdffe01ffaf80ffe],
pack [0x5f0fc00000000000000000107f000],
pack [0x20e03f80000000000000000000000],
pack [0x98dc30007e08001f81f9804f1f000],
pack [0x1fffffff0c1f7f0207ffe7fffff7ff],
pack [0x723cfffbffffffffffffff0e0fff],
pack [0x8412198820300810070047808101f],
pack [0xd24001800840e40c0200440619],
pack [0x400000500000a000303cdf4],
pack [0x1100000400000000070b00000],
pack [0x2010000400000000000],
pack [0x17fe0823645bb238130171c6000102],
pack [0xb2bbeeefff42ff7dae18128b3b2ca],
pack [0x1c95451fdf7dfeefbfb7ff9d6d78a5],
pack [0x1ffffff938afd11e6dfefeffdeff7f],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffc000000],
pack [0x3ffffff],
pack [0x1ffffff80000000000000003ffffff],
pack [0x7fffffffffffffffc000000],
pack [0x18010007fffffffffffffffffffffe],
pack [0x7fefff80000000000000000000000],
pack [0x17fefee7fffcfeffff9ff787ffefe0],
pack [0x8010118000301000060007800101f],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffff]]; compactArchive 12 637 [rows[0]?.getD 0,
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
rows[8]?.getD 0,
0,
rows[9]?.getD 0,
rows[10]?.getD 0,
0,
rows[11]?.getD 0,
rows[12]?.getD 0,
0,
0,
rows[13]?.getD 0,
0,
rows[14]?.getD 0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
rows[18]?.getD 0,
rows[19]?.getD 0,
0,
0,
rows[20]?.getD 0,
rows[21]?.getD 0,
rows[22]?.getD 0,
rows[23]?.getD 0,
rows[24]?.getD 0,
rows[25]?.getD 0,
rows[26]?.getD 0,
0,
rows[27]?.getD 0,
rows[28]?.getD 0,
rows[29]?.getD 0,
rows[30]?.getD 0,
rows[31]?.getD 0,
rows[32]?.getD 0,
rows[33]?.getD 0,
rows[34]?.getD 0,
0,
rows[35]?.getD 0,
rows[36]?.getD 0,
rows[37]?.getD 0,
rows[38]?.getD 0,
rows[39]?.getD 0,
rows[40]?.getD 0,
rows[41]?.getD 0,
rows[42]?.getD 0,
pack [0x15c00f841f003ff1c0080803c0000800fe000e007f89e00ffc42078020c20e00001c1fde1408018001041c0720e1f20300021e07e84000c0a001000701f86583800ffe046c0ff82e00ff81001ffe0dc1],
0,
pack [0x38084000e0380c240547823c281780c1f0c1c040001c0c03bd0470400501c0dbc31c2182b7c07092820384041101c2d64001840006200000009fc0e1041040780e0182030e0721c0c060f81c01d846],
pack [0x800000000000000000000000000000004800000000000004789e163d2e9c6d13cb85ec7dbe11bfe],
pack [0x70318e203838640383c200000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000],
pack [0x70673501c070a1400f0413382000000000000000000000000804e10000000000000004800216e000000001e00000000f980001820f8380000000010e7304000000000000000000000000000000000],
pack [0x1600e120d803a4e183b0243aef70640eaf6d900767530062391c77bdb490eda80010d39811461cddc6774072018df038a8204877ef1690060fcf67c00c12003404611cd1209135c023277406231c8010],
pack [0x2000000000000000000000000000000010000003000007b70000150020000000002000000000000500000080000680024011080000000000000000000000000000000000000000],
pack [0xdb6ddfe06db52df7d0efb759ad73b6d5cdb7db69effdb59b7e3eb2bcf7fdb7f6feaeb6feff9bb0b7de9fb69b35aafb57f1775ea56fd0ff7fffffc36dfdfefaf3376dbfff854aa2cda5ebc3180da403b],
pack [0x1b6db29fe5b6c9b6fbff1aed45fdfadb1a37fb6d95bfb6f56cec5affbdb3b6fa0065a6e2dc0556ffffdfd6dffc265b6ff8feb3593dc3fd6de02a0ad5baa9ffd2aad4b634e52259fa95158bad76b7ffec],
pack [0x1edb7ff7fb6dff7ffffff59efffff5b7e7fff6dbebff6dbedfffbdd7fffc7fefffff7dfffbfaefb7fe3f6dbf7ffff4dffbfffebffbfffbdbffd7ffeb677f7ffdddbb6fffffffffd76febff5aed6fffff],
0,
0,
0,
0,
0,
0,
rows[43]?.getD 0,
0,
0,
0,
rows[44]?.getD 0,
0,
0,
0,
0,
0,
rows[45]?.getD 0,
0,
0,
0,
rows[46]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[47]?.getD 0,
0,
0,
0,
0,
rows[48]?.getD 0,
rows[49]?.getD 0,
0,
0,
0,
rows[50]?.getD 0,
rows[51]?.getD 0,
0,
0,
0,
rows[52]?.getD 0,
rows[53]?.getD 0,
0,
0,
0,
rows[54]?.getD 0,
rows[55]?.getD 0,
0,
0,
0,
pack [0x3fff0078fffc001f3bd9ffc003a7fff0000ffff800efff0007ff800cf77f00ffddfe01fdffffe00fff87ff83bfe33fc1f9ffff8f7f64fffefccffd7fe004f37fff000079ff0005fff0007ffe000163f],
pack [0x14000ff050003ffe04006003ffc00000ffff00007ff1000fff8007ff30800fe002001fe0000001ff000700070401c003e06000070800b0000003000001ff30c0000ffff0600fffa000fff8001fffc9c0],
0,
0,
0,
pack [0x1ffffbffffffadefffbff7fbfd7f77fefff4ffffffffffff6bfdf76affdffdbffbffd3bfdff7fdf9fffffffffffdffffffffdff7ff777ffef6cf9fdfffbffffffffdb7fffff24fffff5dffffffd9ff7f],
pack [0x1c000bf650002defffae7003fd75b000fff4f0007fff000f6bfc076ab5980daa036013bff82001f9de0740073401fc03f8721007f84f38c0b6ff1fe001bf75c0000db7f7e0024fe0005dfc001fd9d97f],
pack [0x3fff409afff9210029187f8028ac7fe000b0fff8000fff09401f0954a4ff255f89fcc4027d7fc0621f8bff8cbfc0ffc078dcff00738c73e503e803ffe408a3ffff248081ffdb01fffa203ffe0262681],
pack [0x1fffffffffffbfffffbff7fbfffff7fefffffffffffffffffffdf7ffffdffffffbffdffffff7fdfffffffffffffdffffffffdff7ff7ffffef6ff9fffffffffffffffffffffffffffffffffffffffffff],
pack [0x3fff009afffc00000518ffc000a4fff00000fff8000fff00003f8004a67f015fc9fe00007dffe0021f8bff8cbfe03fc078deff807b0473f4900e01ffe008a3ffff000081ff0001fff0003ffe0002600],
pack [0x1bfff00dafffc0014ad18ffc003fcfff0000bfff8000fff00043f800ce6ff01dfcbfe01e27dffe00fdf8fff8ebfe3ffc1f8ffff8c7f847bfff3ee03ffe008f3ffff0000c1ff0001fff0003ffe0002601],
pack [0x1800000600004001fbe01804003528010000f000000f0000006208008538000a0560201fc0280200dc00400030023c0018123008f8c008c1bfce60000000650000000007e00000000000040000001841],
pack [0x3fff009afffc0000ad18ffc000fcfff00000fff8000fff00003f8004a6ff015fcbfe00027dffe0021f8bff8cbfe0ffc078deff807b8473f593ee03ffe008a3ffff000081ff0001fff0003ffe0002601],
pack [0x1bfff00fafffc001fbf19ffc003fefff0000ffff800ffff00063f800cf7ff01ffdffe01fe7fffe00fdf8fff8fbfe3ffc1f9ffff8fff84ffffffee03ffe00ef3ffff0000ffff0001fff0007ffe0003e41],
pack [0x3fff009afff8000001187f8000a47fe00000fff8000fff00001f0004a47f015f89fc00007d7fc0021f8bff8cbfc03fc078dcff00730473e4000801ffe008a3ffff000081ff0001fff0003ffe0002600],
pack [0x1fffffe0ffffffff8000ffffff01fffffffffffffffffffffffffff8000000000000000000fffffc200000000000000000000000007000000001fc7ffffe003ffffffffefffffcffffffdfffffff81a],
pack [0x800000600000001f92e1000003530000000f000000f0000007c00008510000a0160001fd8200000de0040003000300018121000f84708c0a6c01fc00000650000000007e0000040000004000000187e],
0,
0,
pack [0x13fff0078fffc001f3bd9ffc003a6fff0000ffff800efff00063f800cf77f00ffddfe01fc7fffe00fdf87ff83bfe33fc1f9ffff8f7f14fffefc2e017fe004f37fff000079ff0001fff0007ffe0001601],
pack [0x17fffff7dffffffff7bdfffffffa7ffffffffffffffffffffffffffffff7ffefffdfffffdfffffffffff7fff3ffff3fffffffffffff7ffffefc3ffd7ffff7ff7fffffff7ffffffffffffffffffffdfff],
pack [0x17fffff7dffffffff7bdfffffffa7ffffffffffffffffffffffffffffff7ffefffdfffffdfffffffffff7fff3ffff3fffffffffffff7ffffefc3ffd7ffff7ff7fffffff7ffffffffffffffffffffdfff],
pack [0x17fffff7dffffffff7bdfffffffa7ffffffffffffffffffffffffffffff7ffefffdfffffdfffffffffff7fff3ffff3fffffffffffff7ffffefc3ffd7ffff7ff7fffffff7ffffffffffffffffffffdfff],
pack [0x17fffff7dffffffff7bdfffffffa7ffffffffffffffffffffffffffffff7ffefffdfffffdfffffffffff7fff3ffff3fffffffffffff7ffffefc3ffd7ffff7ff7fffffff7ffffffffffffffffffffdfff],
pack [0x800000820000000084200000005800000000000000000000000000000080010002000002000000000008000c0000c000000000000080000103c00280000800800000008000000000000000000002000],
rows[56]?.getD 0,
0,
0,
rows[57]?.getD 0,
0,
0,
rows[58]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 12 checkpoint [] 7 (launchWindow 73 74) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x5292927b44bb156abae2a51eb956b1561560102b02ac56b52923a98e58b12a325838d7a49ee002f5996577fdc4a890f48ddd80db0ad691090f704444a111e1258555249956425624e904525caa518e2a54c6a948a890cabc421510839af2a52c977a49f6927b8e2a54bb1a14286eeb32caea24dfbac94a2216ad12ee8b1112a223da44243dc49475cabae24a3ad4491b9f109666aca292a22839d5a454486d5a9491d7244a4b624eea4a56f624eff6b52922d53658b12192c1db0ab0ab945dca2e98e58b12a325838d58ab15616c2d8040a0004b954a9a632654aff0017ce6ad4ba47fb21128841ec06d22121eb00815d7088f5225142d225142dc422581dd85,0xd928221d984c75888486f214ea38aac9c684e2d51564ab24ee1ed1c4956552a4e6912a8e0c3215151bac451bb1147b29769b9a1370bc822ea4a9d7138d1272c2ea55925594ed5888486fe41a1248c30f6403b16c5b1088ab2123d1690486c848f6248dbb8d928221fb64bad6c26375a655c661dbab1195532a6dec2da4121b250443b0bb3098eb11090dd461564245e46e2a263b488487d1a2d22c487eeec1207604400ec120760240d8081da4121d8b60103b010b6da513801dc4a890ecd5b712a9c650b9824cc0210901043b25b25ac2221ac95616c2ac4222ac442435c005fec289cdd2424568ac848ad1d94251ac4222d8251107695d68970cd458584959,0xb00b717616d10481d9120441eda5b1718248d3104cd85b21238d40424a908912762d85b0b4e911135111d9091fe200187c89a5ad84c756233a345b4b696ca5b29600074e38aab8a68cb335546a64d4cb2dd888487f614b3a162d84b64b348954706190a8a8dda5da5da8e232a36b0bb0bb56644b1eac442437f614b3b50c6586343691136c94110f690486c848e751c5564e342716a8ab2559277622121cd22551c18642a2a37588a3769b9a1370bdcaaea4a9d7138d1272c2ea55925594ed5888486fe849230c328cad8537715131da5c6192364b0e9c896271526a4a552aaec2d85b56612c7d888487fa444d162d92ec2d928221fb64a0887590917a2d2090,0xd85ac0080ac0080ac2d60102b00100560b590880881ab000402b1a040880802057ffa00eec0030c0046c8900022001b000004000618008d0c40220020400156000805585ac0205600405616b0081531c91220324815f0a0810dc80372481be2018da513801b2d96cb616c848d3a4444d4447617d1f4447c9072391697b4ba2c5ddd2d695eecadb25ad2d92eb2a56c975a5564e341655644eec44243e8fa93ec4a13488962ed84443592ac97616c2221aca261ec848f6c5db448b65a5564e341655644eef68e24ab2a9527348954706190a8a8dd944c3d31ca974a72ca58d52c8ca1061b969b9a12dc2f5888486f527dcaabdf5911fc8342646a4dddd9496d,0x644b1eedeaa246335945cb04890924073049b488892223b11090ec96b114756228d582d8040d801019045820989696091212480d5888486a98e45890c960d69277200df92c1df419c83766810a1ceb0ab6c8aed9284a0202210876c000200b608010822576c9564a0887ed92c3501092a422449c822c104c4b0c911121111c3501092a422449d859644ac32444484447622121d3645890c960ffe41e483e44d42b088869a04287360103340850e79614531b0ad8085b0b640220022000c300118628852201028821864a0000008800000d85b0081b000800d82d90880881b0004034ea520006a8007ffe41e4830040e82803a34218008d912000440036000008,0x3a03b0ab096d22224888ec96d2d6228ead2ab0b60103616c2ac4222b0aac4424359006ff62509a444db4a48248bb56],
pack [0xe33f3bfeeefe5dcef3b725dceddee5dcdddb976edbb9deedc977335092267260937567c7dcf9f6f313cde7ff7fb9bdfdbfffeefe7bdddf9bdfdb57edf3fbf3892e5547dd9d57573eeb9757092395a43365ab3cefc9bdeceb6bb936ef2ba63929de547da71f73a4336593cc67cde4e6279bce7ddfff3bf26f7b3bbbfb325fb7c7f7f77e6f7f6e97776ef3b74bbbb74bbab5dbd6caeb34e726cef49e77e4def676e4bb9d674aef73eee65edefc7dcfffcdc9776660922673049b9e6ee6eef77f7bbf350922672609375672ee5dd5fabf6e5dae5d612472d94274decffcfb7a4336592edfebbf79b77ff77bbf37bfcdcbb9aa3fba76affeef6affeeff6fedbbff77,0xf77e6f7f565afe674d6b76ada692a65c94edb773332f996dbfb57b7a63dcedd36db567abbade73f377f2a4cdea933e75fdd6ed36dddf7dda6da4825929d2df7626ccbd4cbdbde674d6b7ed7e7cfbbeb7fdf7e5f97e8ca5bc9957b3dde5efa655fda55fff5f77e6f7ffceff3566d7be75bacedb6da5b4fdfaddcaf9bf7797beefcdefe6feacb5fcce9ad6d32af972eeecfbee6d7ecacdaff3e7b2bcdaffff9d2afcd5659f9d2afd3a55f4cabf36939f2fd1957f4ddbffafdf8d3f57b9b5f9b7bdff36ceeddb6d5daa9ab3ccf2de57e573a529ab95dcdf9bba3296f33a6b59f3edffb6b7dff932ae79f2655cf3f4328b3a3296f7cb36dbcf79dddf5a499293ef7c,0xeaafd5fcdfb5a5b5f59f4d75ff37edeb59adee46abf37e995758951d31cc56a9bcbf37e6f9924ea6a2eaf4cabff92ebb7b97ef6acdaf4b69f67cfeafc5f9d7e75ff7f52492a612ece5d9dccca6af4d5977f674d6bfdb5dfe7cbf6afcaf6dab3d5dd6f39f9bbf17f17f6aba5676ee6fe6fed354d9b6fb3a6b5bfdb5dfeffade9aeeeeab4ffbbf37bfdde5efa655ed349532e4a76dbb99997ccb6dfd9d35adb6acf5775bce7e6efe5499bdd6ed36ddde355a6da4825929d2df7626ccbd4cbdbde674d6b7f9f3eefad7dbdf6d6fdf736bf57bdaebfcafda49ab2bdce9b9c6bb59df9bf37ed35366df674d6bfaad3f3cbf4bf9bf77e6f7ffddf9bdfe4cabbe7bbcbd,0x2eaf1738948cb8948cb9b9db976eb395ddcae744329a353ca74d6b270d12329a68d67ffa25ffd3575b956f9304ea745d5e589d4e9756f69af9fa2910d47a298d794e9ad67373b72edd4e56dcdce8cab66a1040ca608359fa433659e166608353f693ffafdf8d3ebf5fafcdfa655e6493a9a8babcdfeef2193a66f57b3cdfe2fe797ff4bf85effaabe973abf2bd65d6f95eb6d32e4a73ab32edbfb3a6b5f77e69fb9baf55a7cbff4a53572bb95fcdfa529abad2dafa655ff97fdcb56fb6d32e4a73ab32edbfabdbd31ee76e9b6dab3d5dd6f39f9bbf5a5b5e6a12247220133566f3d7d3bbadedd6ed35b777e674d6b7cd3a87669eaaeabdafd9ecfb3ffff556ff,0x54d9b6f7333d3a55ae6bf6a2329a91ab6dabe92753c5d5ece9ad7a5cea93279526673bf6e5df5395bc6ab68d576ced4465352355e674d6b335090329820d670d27c7d9f041a9fd7bdaffebb6f16bfc6f3f8dbcf3eefb3aab6bdaffa46a69abf1a20625827fa5dddf9bdfff6bf625474c7315aa6e355b46abb79924ea6a2eaf625474c7315aa6f37acaade6493a9a8babd9d35ae6090329820d7fe9bc137dcbec5e94a6aaedbc5afdb9775db78b5badb4a47e6efa6edeafc2910d4614c6ded35fbd12220ca3d1230ded04c51d31a515aa6f37edcbbeabae7df2bf44329a35ea74d6b984a09d4d11757ffe9bc1374d1af8e897e7c6b72adf2609d4e8babcb13a9d,0x3ee7e2eed5fa49d4f175795f8b9d5264f0bce6fdb977cdf9bba3296e6ef33a6b59e3ecffdcdd7aad3fedaee6ddfed3],
pack [0xdef2f6d8dc18831a1e2aeb378b43883183152cd8b063438fbaedfcfbfdfbaedffcefffbcb7f72dffff7fbff855f373a1e888db48c031b5373b16ed4f6f377cd7d5dbbcb7f0eadae5bffdefbfff76fffeff7fe6dabb73bf9ad6d76d9afe3ff75fbbfbcb7ef2dffffeff7fbbdcbb5ffffeff7fef7f99a48cd8cde37062efb53dbe6ec6d4dcec55acdc5a1e2ad66e3ed76fcdb6b33f9aebbaedb9aff36d5db9dfc7dd76f1fed7ddee5bfffbfbffef7fe26ab2cdbf9bfdfba6ffe778c18c18be0c5f07cfbfdfbaedffceffc4188318230454b37ff7b7ffeeefffeffbfffb96ffffeff7fdbf06d5b36cd46da36a6e766a966ff5e265cd520954d520954edabbe64c40,0x4490d8c464b193521b19a84619ed5927690a0c2cec91649a03c2a4102a322049306a91502189c848c0990a26842888c01128306d030558919a5b6daed225041999b241b24a033521b19bd1d0d9a60862332c882208e97366d2cd05124b1a34b320cb3491e4490d8c711c19bd4dcef36c915dc73ed566dfb648daa304492c68921b188c08c96326a4363368844de5dbd1437cdce8da9b9d850a36a5b9d4441659a099acb41659a1acb346966c08284441152cc9b63524d224d4a855f373a3006156649dc38c58261d4c26ba2988c0880e1854462031823063a5cd9a90d8cfee5bfc2c60a4cda59bc29b4b3785c7a5e6e3a5cd82926c311d0f1b83e1f77d7d4beb,0x8981081182020a0844441b0c4460883c348648ab024608d2cde37aa8153b30649104608c1e2fa42dde2646966feef36eb225047a9b9daacda0a148811023008c02ed58dbed596d51024443b319903324904521b19e163010d10458118183548a810c4e4246044044041504890818c08c08a989b4619290d8cde16301022108318183666a22486c63124b1a34b330cf6ac93b48506167648b24d011486c660d522a0431390918132144d128306d030558919a5b6daed225041999b241b24a033521b19bc366982181210858e21be6e7440d0c209181e1b754950024873180c442304608a986d184521b19fd99a85104202304490d8c71124363136966d0a24963,0xe26440e161526161526307152cd86d2b2b181c5adc36cce6921b19f8d66cdc35b333fffdf3446d8da12c120eda42d3c4c835485a7133432827a0daeb614cda54cd243633c60e2a59b1b4b9b1838a966f9f7dbb70dfeccff7bdcbb7ef2dffeccfc82924d224d4a804020118234b378be90b77899183e27da29db9bcd451838810a208c204d0344118840e20440609002303052c93b48612c91a02290d8cf13904c2b161b335104430a88c40620118218544610504234b362208811243052c93b48612c91a021520815191024983548a810c4e42460420a0879f6dd98c9f6c8fbf1921065066c128306940c13521b19b208d70117fd6265a3a0d5141a888822224,0x89b461d84dc490ceb398e0dd5c34ea718b0487d216bc4c8a4363210384289cc8513c50454b346d2e6ab12356020bc1bab869d4e33521b19fcfbeedc37fb33ee09fbcb7fff667e1d4a3a2302c2cc166c1e2240380802090991846222ab0da663575ab4892221031243631c44078deaa054ecc19255891ab0105e2fa42dde2678deaa054ecc192460c130078be90b778991486c679beedc37fb33ffe6ffcd912818861511c0b0b305152cd8161660141633988c18db1a8810daeb6156d2a686504d06eddb70a66ecb4f0dbaaa8151ccc1924608a96687535cb46045adc36cc8921b19e2bdb485baf133fffe6ffcdb66642b7cd0a134258241db485a789906a90b4,0x30ad8818b021f485af132302207085139a078c1152cd1823063a5cd8c19a90d8cfde5bfe158b0d99a88a530da308a9],
pack [0x39c9c908200803000e14c08384018030030a0218406001803000fcfb6eddcc1b6e0fbf7243ec91eccc301ff8280008200888a04828704a00810db280188838dee982f246f1b481921ed98db6cc605b4c987de62530083791ad660344f618c60601ef245dc90f5b4c986e773a749bd9986039003f999b6e062fe08021ddca0071104128020429020c200e1481060080070869203d91d75cc0744f731298041bc0180070888100d921d92101f3003fe2653821ff9b6eddc0db706801801840042003cfb6eddcc1b6e0fbc0180300200428087b6636d98c06b58b037ff648f5b4c986e02f0d62401a24502094010265010fdf9997fbedb69fbedb69c9a44290c420,0x436c062c180c332d80c5e0b43f7fbffbffc7f39f9ffcffe7f707dbecd4eddbb6a1df7eff1e673f3f3d9ac1978b06583830dfde03f8efeee3f7bffff7ffb3fba7ff7ff67ff7f732d80c5fc0101619e79a2c918020083018662021410d80c20808600084918436c062f10009828020d3136d8030b78a011009b62520043603086d80c580183018665b018bc64b4c0003404000020825004081020948040c44200421201244200420400841010c77072c010a0219db8724bd99ba4828000820d0e0a19b003868260436f718679e6820860e2e0f361830020060c061996c062fd923fc001c84cc4043c098808781c1c070e0c061846c038d0007040183beeeee8407,0x86411030023dc1e6c3bb80e2c40080306b40707dc44008202183edf66a76eddb500400801c3ddb11799941010ff799883419040500411402282048410820e08383b661ff7fbfffbfcfbbaf7eff7dfefbeec2d80c5e000f9010042410410efbf7f8f339f9f9ec20c20c6ff667e7b80180185eec0f1b996c062fe000f90d9ef70c7c7a101221b603170d80c2080861fbfdffdffe3f9cfcffe7ff3fb0b603143befdfe3cce7e7e7b35832f0dfde03f8efeee3f7bffff7ffb3fba7ff7ff67ff7f732d80c5fc058679e66dee80012000010420e13d1104183fefbfef9db5eef77bbb60040085ee03c6c2d80c5f84048100450600436c062f10db018b31010f021b018,0x999420e3b83963b83960070a0218d60693041c3def01e2e66d80c5fcdbf7ef06df8bfff9584476e1c2f2223dfdb10f3328efb621cccb84f447c3f77fb893f73accdb018bc00e140430d80c300385010f9f6fdfbc1b7e2ffdf6edc7dc91fb7e2fd0f544bd99ba48040201002080870f76c45e665003d97f775edc3210100384102008c504c83c40048a0e10430786e32083c3dffdffe1cdffc7f616c062ecbedac04099080900445c1e6c3061830022e0f362e0f3608086200880e983c3dffdffe1cdffc7f63edf66a76eddb50efbf7f8f339f9f9ec5c1e6f9f7effee5bfe6fff9adee0af17f0dfde06fe3b32d80c5fdb5feeedff799978021240424888801d24,0xec0f1bdc7ef36c277fc6f86fef037f1d04c08eed88733285b018a2838b065cd60cbc2042808436030fddc4fb8db3f0dfde06fe3b32d80c5fcfb77ef06df8bfdb5f7247fdbf17e010802220139f306601e21a87877ddf6c64e739a21ddc07162a5efdfe6da22830db018bc43060fb7d9a9dbb76d7eee27dc6d9c3ddb11799960fb7d9a9dbb76d400f0dc670f76c45e6650b603179b77ef06df8bfe70f6e1a0cb0e8b83cd804e7cc10a021009cf98d7001dfc8018edc38411f77fb88fb9d709e88e1fdeffbc49fde7ac1ff7df66a7bbb76d400850108da032441043def01e286d80c5c3f7fb622fcccbffe70f6e1dbf1412561020b85e4447bfb621e6651df6c43,0x301184184823bb621ccca082107160cb99078010a0210020060c061801996c062fb923fe0204c8404887bdc078d85e]]; let ends := pivots (width 10614) 15 baseCode; let startsPilot := (width 10614) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 10614 startsPilot (fun x => ([ pack [0x27ff007a97fc01033b4926c02baf76e000bf1ff800f1ff0043de8054f39f00ffdf3e001e9d3ba02fee8ebf8fb5e2dbc1d9de1f857fe4fffdfeefff9fe008a3c7770000b987000536f0007ce40023616],
pack [0x9fed40c2fffd211fbef9ffc02bffff7000beffb800dff90947ff895cf7ff25ffdffec5ffffffe06fff8fff8fbfe3ffc1f8ffff8ffffc7fff6fedffffe40ef3ffff2480ffffdb05fffa207ffe0263eff],
pack [0xbcff40faf2dc211cb7e997c0297f87f000b7e37800be7f0944078850102f219b414e0501559be067d68dc78fbea3ebc199ffa68fff94ffffffe783f1e40ef3ac7f0400ffce1905e3e0207cfc0263eff],
pack [0x27ff007a9ffd010b3b597fc02babfff000bf9ff800f9ff0947ff895cf7df24ffdfbec5febf7fe06fef8ebf8b3de2dfc1f156df8d7fe8ff7fb40ffebee400f37b872080c2f5c304fe7a2053820020411],
pack [0xb81640b8e875211cbff0ff402b5df8f0003dfc7800bfc70947c3895803282500005e454176ec6069f10152011b613200a163b18abd789e5effeffe40800652404f048016ad1b0423722070fa0260ef8],
pack [0x1f8100c23e0d0110005059c0080009000024408000c4010840278918f76525e2509ac4f1035d60225983b28215203e41f06258802908745c000000102000a0108120800030c200080a00139a0020000],
pack [0x9fa140c27f8d211784f8d9c008f00b300024619000c65100403f881cf7f525ffdef2c4ffebdd60221883e88687212c4178ab788288147498010001ff240ea0bfb92400edfed801fdc8001f9c0263eef],
pack [0xa05a40384120200f8da9a00002d7f490009bbe48003bae0107f8010cc7fa05048ffec5eeeca2804dff0d7f0dbbe3f780a9ffff8fc7fc9ffbffeaff6f440e51fffc24807f5bdb05ddba206f7e0243aff],
pack [0xa4ff007a92d8000837b1488002a64b3000082d900042da0001c10940000200190140410100e44048210049048a4104800989a10a907c808200007df7e40e31acfc040077528105375a002c640243eec],
pack [0x3b3640b8edf1201f8918ff0023f8ffc0008bdfe0006dbe0907f8000434d524ffdfa481febea2800de78e978b3c82cd417014cf0d77e401a3fd0f7c2e4400c2d75a2480bcad5a00deba20472e0203813],
pack [0x9b4840806d21201f84a1a6002357f4c0009bf268003f240107fc010cc4fa01048ee081bfea77804c3e0d6c0c8ac3f38089bda60fc0f0c3610101fcc9800e537ba62080ca534b04c9a0204b50000001f],
pack [0x8000000000800000000000000000000000000000000000000000000010000000000000000000000000000000008080000000100000000000000000100000000000000000000000]][x]?).getD 0) (groupPaths 8 (width 10614) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xffff83dffffff86fffffffc1dffefffffcfe0fffefffffff879ffffc0001ffffffefffe15fffefffdfffff9fdffff7ffffffffff1fffffffffffffffbffdf7ffffffffffffffe0ea1fffffeffe7fa7fffb87fff7fffffefbffffff873ffffffffffffffffffffbffffffff87fffffffffffffffffbffffffffff0fe021f000f97fffffffffc546fdc1f16fffff0102feef73865c015bfffffffdffffefffffe018181e011000780000f820c1fffffffffffffffffffffffffeceffdbd9fffcebfffffffffffffe07c10617ffffffdffffffffc1fffffcffffffffff81fffffffc20fffff3ce7c00fc5c002001807ffbffffffffff0fe07f7ff03fbff81fbf8fd,0xfffffffffffffe6bda8e2f377ef24d07fa31803bffeffffffffefffefbffffffffe19af6a3fffffffff25ebd7fe92f07e0640008000803bff7fddcd7ffffdf0fe05c140046ffffe13efff6fbdffffffffff83bfff83ffffffffffffdfffffffffe0fffbfffffff0787fffffffff09ffdbfffffc37dffffffe1ffffff00c11c06177fdfffffffffcbbffbbff9fe77fffffe1f5fffff7c3fff5813bffffffe3fdffffd507fefffbfffc3e7efbe0000bffffffff3fffeff907fffffffffffff7fffffffffff7ffffffe0ffffefffffffc1bffdfff9fc1fffdfffffff0f3ffff80003ffffffffe1fffefffdbef7fffffffff83ffff7fffff9ffeffffffffffefdfff,0x1ffffff49fe4c64f857ffff3df8de0fffffffffff31fbc0018ee0fbffffff09f4ffeeac9ffe6b23ffff743f7d9d0fbffffffc3bfffcc97beffd64e0e08000003ede027e7ffffffffb3ffff8017ffffff93bffffff0743f7d3a16fffff7e1effffffc3fdffef7ffffff09d59097f5bf696850c0077fbfffc000f63ff967b17fffffdfffbdffffffffe1effffffffe1ffffffffffe7ab223fafcbd58850c0008001ff47fefffbffffffffffffffffff]; let hi := pack [0x7c00000004100000003e20010000030180001000000000600001fc0000000010001ea0001000000000602000080000000000c000000000000000400208000000000000001e142000001001805800047800080000010400000078c00000000000000000000000000000200000000000000000000000000000001990080604000000000038b9023e009000008005010080700000a40000000200001000001fc0e661c0000787f88f07df36000000000000000000000000011100202200021400000000000001982019e80000000000000000200000100000000000600000000010000003000010303e0000e0300040000000000e0018080080040040040002,0x90003010c8810d2008058e3444001000000000000000000000001024000c00000000002142801000081f08c077f0101c4008002300000000c019a08b80b100001ec0000104000000000006040007c00000000000020000000001f00040000000f83800000000006000000000008000000018000000ff00e388088020000000003440044004010000000100000000010000a4804000000180000002ae001000400000181040ffc8400000000c0001006f8000000000000080000000000080000000f0000100000003e400200060300002000000000c00003f800000000001e00000000410000000000070000080000060010000000000102000,0x1e0000003200a19b07a80000420021f00000000000ce043fbe711f04000000f60b0001532000908c00008a0082228000000003040003008410020801137f6001c121fd010000000004c000000280000006c4000000f8a40824528000008080000000200000008000000f22224080a0082802206088000003fff09c0069040800000000002000000001e0000000001000000000000840084050242a002e060e5b020090010004000000000000000000]; let ij := (mergePlanes (inflate 5493 4287 (minus lo hi) (lookup2 4287 15 211 7 [ pack [0x3094],
pack [0x6c95],
pack [0x436a],
pack [0x3fff],
pack [0x231],
pack [0x686e],
pack [0x2840],
pack [0x17bd]] [ pack [0x16],
pack [0x18],
pack [0x40],
pack [0x7f],
pack [0x2a],
pack [0x3f],
pack [0x6f],
pack [0x0]] [ pack [0xfe407c1feff000000009bfe20080c000000000500000000020a400000eff7bffffffffffff00007f7f7f8284ffeb00041405ff881f07ffffffe0000000137fc8810080c000000000500000000020cb9007000273d5e6d0e09fe7c00001200cfbe00036c000830013ef1e020000fffc02009f800000003effc9f603dd4e00023700000d02001000018fba003d77fbfffe6ffa001bf7000044000bb8400000300011af0800000000013fc7c000004ffa8fb8080080240000003d276c74de400000003df9190000007ad4400502086484320000000aa00003e8000000ff97227fc801deb9f97e207fc80000000dff703ff8171ebe0000000001801800075008a040,0xff3fffaa33ed8f1043afcfbde709508df983cfd3dc000122ffdf37ff65000000471fb2fef3be33fe7d6fbfffffff83ffffffffffff1fce45e6e97fc00000007180000377cddfe3fe37f1fffffffffd0ffffffffffd7ffcf7fb038bf7b9beceffffd1601080002adafde7ffffffefcc78ee50739fbd8df677ffffbbe77dfeffd7ffb3f3116d5093c379c4de7b8b7ec0067bff5ffeb7bd00050d6ed7baff1ff1dbe39fdfdc56000000001bfe3fe3ef8fffc00000000000000a0007069949553b5f9f7bcc000419df7ea864bd7fff8efbe99d7bfffffff86ffd7ffaf7ff4abedf7df50023effffe5abc7ffc5bff7f23ffffffc7fa95e0040180304debfebfdf7617,0x5d3ffffff43f8220071fdbd7e9dc0200c26f3efe7dde7e7f],
pack [0x13bf83fbdff00000000bffedff581035550a8042e8d0008020aa0000100083f200374181e400005fdf717ff15c681004140200f7e0f8809803600000000090dd7eff7f1db5554aa4ceeeddb08020ed68017f78ac4b7bfb20ab57908001a01e54900008c2008380040041fb80000003fff7c0bff8000001006f1a03dfdee602b310000c0ffffb10018fba003ff80000040000015bf7001455e60bb9549122312495800057fffe0001fbaffc0040703ad1bddfffdffe0005013ffff6862081001004bd00000000337adcd981020842841a4004012abe93b0204040244102c02480160112102002248120b03fa60221012a483c3800000100042045402150082040,0x2efffff82dfd4cbef7e7dfb3ffffff6305d86efebffbfffffffc0031bfffffffffcffefca018b40620e1407003811eedfedbfd7fbf20db983f79effffffff01a3fffc400110000000014007e003c14c77ffffffded01cc1effa17c00000000000117fffffffa2ff067ffffffff0bb4012143808027200800080241ce603803c80fd1ddfffbffffd8339b0dc74813ff98400a00148429885394a97f2f21d51d24397f7dc57fdefffef57e3f97fd8fe000000000008a4488e49279506b6eadafcfbf67e10041d457ff704ffffffdbcf77e68400000007900280050801bd4161860acfdc7000bfb553e03fb65eff5c1fe0283c049ff00403fff7eef7fead3bbf48,0x7fc0081ffff7fffffaaee14ef5fffffff26f3df3efb3e081],
pack [0x6dbfbfe8101fb4ed3de0486dff7f2dba9a4d24cf76edb10020ea0000150994010000304013ffff808080428627bc20041c061f77eff901000c1f69da7bc490c97eff58203a9a0d004370e0010020c4680100871fba19130a0010010001202c04100009c400830019ffaa02007f0000020084fff80076a111266c03ddda00f60520000c02001420018fffcebd740800f800787a1bf7f5c144009bba6922443249198000000001ed3c000001e93b0000000008008024fb48f2bd276000001200240b3f81090000447ff5423bfefb460d36800902cfe00400048090582091e2124be8200c091025924adf4fc0500112c091a040008000120218418012c9ffff7ffd,0xb9d7ff9000125ccbef818214c100000c085ec9c022000120000002673f0000004dff7ff3da139ac01701b200640593fffefdffdef8ee03fc673fffc0060ca011a3fffd40455000020031200000800d4800ffffffc3a000301cf817f1b1a0cae1fbd16010800022d80007ffffffe46440905472098fff06d70f5ea43de801006c03502a1fec2e63c30afd7eb874813ff1a809f89e9c42e1070ffff85fffffffffffe02023fe00000000081c06802700003ed3b4f79148910a92472326b6ead903042980200418410014240000101bef7fff152006405fa027e27a3b81ff87ae2a4effdc180141a5439043a58080d2e830d43af7e2affffd8038541483c0208818,0x2f15eff041822001b5ca081420020030000a0c104c16e2],
pack [0x8201000000000086000000000000000400000000020a00000022048000008000000000000200a02800428000414000000000000410000000000137fc80000000000000000400000000020c00003000000000413000420400001200c89000036c0008300000000020000fffc020083bff800148ee090000000000000400000000cffeb00000044088289e400019005800000000000000000000000000000000057fffe000084682c004020055044d3ff5fca00050002d89a8a21800024030206e60000440521020024911979c4000900c540040004009019826c1dc936cc006026c1dec934e660006004cf4245c8e3c5800010021861c552e804b30497,0x4c00202410afcfade609508006203003800061baffdf0c03c000ffffe5ff7ff3c44044018090400000006eb76831ca9820003002183fef4001f35c8f5ffffc8832201c01c80e0000000002b000bebfff80000308007c63c846413100002e8000000055000005e97fef80008701ab846840000908000040000000000000000020000000000402010000001ff25016016023bc00050d6ed01aff1ff1dbe380080056000000001bfe3fe3ef8e00000000000000000a0007008149553b5f9f7bcc000418c37e8044bd7fff8fffffff224070038040580580441ffe181040804000000000080c000008010000082001c00880a00401803044088290800000,0x5d0000000000000000400420020002820d90cefe7dde6100]] [ pack [0x79000000002000000000000c00000001fffa0007fffffffffffff],
pack [0x6000000000000000000000ffffffffe00040007fffffff800000],
pack [0x7ffffc000c20000000000000000000000001fff80000000000000]])) (inflate 5493 674 (minus hi lo) [ pack [0x218011dfe2db4f400ac1287a18008838fa23c327f943e6c44c0b0400002e480002e00010025518a032f03f1401173870002500bfbc1f99e05f6207f33c05bf1817f65f53000037f60057e303001fbfad2b739f1c1],
pack [0x2ffee603d24f0be053e43903800c03005c8200040c4010037e00103e100021d8400718001aa675fff7fc03ffee5c78fffdaffe047e0661fa6fdf80cc3fa53f1980820f77ffffff7ffa7eb830001ffec0b7b9fe7f],
pack [0x3987fefe3b6c71be0a8129121800c8befa23c323d9c7fff43414fd03e211f94d851e719801d518a03affff160005b9ffdb7df1bfffe819f867e77ff33f0ff2a99fffff8cc00008080058188000144013200800e7e],
pack [0x1c000101c0930e41f040946dc7ff37c100141cdc2638183bc80b02fc1cee04a27ae18e67fe000000000000c00112000000000000001780001800000000000c0660000000000000000000047cffea0000d48460180],
pack [0x1440601e0000003ff06894309000f7e005c00cd84444103003e902000122040222210c67ec00808dc00fc0e83ef48780a000000003f7e00038057800000a233000001d5b88083fff875ff303001fbfadfb73df181],
pack [0x14c26f7fc1ff2ffff0689465eff377d605d00cdc068c182053e9cf270533cc9e2339fc7fee00e88ff21fc0a8fff2878cb058002003f780003e39f80c000a72438801bd244b4e0801e7700ce4f07e4041700c20faa],
pack [0x2b059081fedbdf400f816b82200c0809fa3ff3239b3befdf8c1434fcfec07be1dc06839011ff7f720de03f97c00978734fa7ffdffc081fffc1c207f3fff58d9e77fe42f3034637f66027e31b0f81bfec0ff39f055],
pack [0x37fdffde3f24f0bffffffffa980cfff9ffeffffffd77f7efefff32d8fbee3773fee70fe7ffff97fdffffff7f3ffffff3efa7ffffffffffffffffffffffffbeec7fffdf88bcb9c8099f8810180f8a0012d484601d4]])); let yx := (inflate 5493 674 (minus hi lo) (lookup2 674 3 226 12 [ pack [0x4],
pack [0x0],
pack [0x4],
pack [0x0],
pack [0x0],
pack [0x6],
pack [0x5],
pack [0x1]] [ pack [0xe2],
pack [0x40],
pack [0xfa2],
pack [0xf40],
pack [0xc99],
pack [0x6c5],
pack [0x32],
pack [0xfcf]] [ pack [0x3f85ffc1ffffffffffc1bd7a980cfff8fa33c327fb4ffff467ff2024e5ee20b19ee6819003ff95f009efffd60103f9f3efa7ff9fffff99f879c7fff33f0f9eea1fffc28880000808000810180f800012048000054],
pack [0x2b85ef41efffffc007c0d7f8980080b15ddd72fde37af9cfefeb10fc7fee13f1dae08210123f97f00de02fd7010b6e5064820fdf7c00060f804482f0c1f19ee67fcf8208800008080008100000000012048000040]] [ pack [0x1fe0c923841e494200900183fc7ccfffff801ee74000120093c037ff],
pack [0x1c174ff9fe00900dfd40027c0200001fbbbc10077f400400f0000000],
pack [0x11c07cffbfe0100800000e0801800c000004007208081180408810007],
pack [0x201800000010f7601320020000000040440018000000000090000000]])); Veto.mk 5493 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let marked := pack [0x4280000000000000001000000000400000000004000000e0000000060000000000004100000000000000000000000000000000000000000000000000000000000000]; Trim.mk 532 [[ pack [0xa912994261278400258022e2bc20006459e1826396a02a6010301d80122d69e0e0300141af0c499b64306c03a1f9d3bc5fe847e49df30984fddef7f0276fc456b0000],
pack [0xd3bef83fffffdffdf7f20ffffdffc64effffd83575ffc6f1fffedffe0fffe3fbffffdb37e82f9809b9f62ffde7fdbadf80126fffdfcfffd7f6de8067fefffe7bffff],
pack [0xe280000400000600000042000000008100000024a8000210e00002001d0001004000020c00600200004080000100244207fe180002000002801007f98010000840000],
pack [0xeb93ffc7fffffffffffe62fffffff8e5ffffffe7bffffe71ffffffff9ffffffffffffbefffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffff],
pack [0xa42800380000000000011c000000041800000020c000020e00000000600000004000041000000000000000000000000007e0000000000000800007800000000000000]],[ pack [0xe6b8007a58000600018b7df4000004d930000024c90003de60000000660000e140000450800048034c300000008000001fe08b4500000000c0035f81c480000000000],
pack [0x5bd70e83e40004001b30e1ea0000bbe3cc00001f1e405d707f8000000400022e3d8000a30000f800929700ff806f000038000efe00000001400c6001bf40000000000],
pack [0xa00000380000060000001c0000000018000000208000020080000000080000004000020400000000000000000000000007e0100000000000800007800000000000000],
pack [0xfbd70efbfc0006001bbafdfe0000bbfbfc00003f9fc05ff0ff8000000e0002ef7d8002e78001fc07feb701ff80ef00003fe09fff00000001c00f7f81ffc0000000000],
pack [0xa428000000000000000100000000040000000020c000020e00000000600000004000041000000000000000000000000007e0000000000000800007800000000000000]]] [ pack [0x4210000223a0c00007f082d85800700532c100040200014080468d001a880100003f5bee845fb444006f110001e0ff9ec01e51207fc3c9373cf80072783e1b0c70000],
pack [0x5bd7fec7fcfff9ffff8ee3fffffdfbe7ffffffdf3ffefdf1ffffffff9ff7dfdfbecffaefafddf667fffd9ffc7dfefffff81ffdf3ffebefff7ffff07fffbffffffffff],
pack [0x5bd7dc073360a114fe78c2c83825f88121c080063b02fd70e02407001878211d107cc3e204ff3f7ffdffdffc45e4e6fe781edde0ad6381077bf4e07ffc97040a40000],
pack [0x4bd5bb87fffff9ffb7fee3fffffffb67ffffffdd3ffff9d1ffdfffff9f8bffffaffffb2fffffffffefdffffbffff7dd3f81fffffd6ff7ffb57bf187ffbfefbfdfffff],
pack [0x5bd7fd47fffff8b3fdfee3fffffe09c5b7fece4a3bab15f0f9ffefe11fffefffb77ff9cfffbfcffebdbeffe7fffffe7fe818fb2dd4975adf79fff87ffff1c45ff7fff],
pack [0x10c2bbc4cc3f18ebb1062327a7fe03e6dd3fffdf2dff14b1ff985aff9d07ffe20b80200c7b9186ff8e00bfe3ff9b35d71019fb5f005f37fa079718798356f8f9cffff],
pack [0x10c2ffc4440709ed69066323a42f83e24921ffdf2ff7fcb1f7b1329e9d777fe2bf80028d7bf1fffd7fc0ff1fef41a7ee101f9efe2b7df5262fd5e87de7dfffeac8632],
pack [0x4bd5f7c7fffff9fffffee3fffffffbe7ffbfffd93efffdd1ffffffff9fffdfffbdfffbefffaefba2dbb3eefffffffffff81ffffffffeffff7f7ff87ffffffffffffff],
pack [0x4bd5ff87fffff9ffff86e3ffffff8367cfbfffd93fffe891ffbf76ff9fffffffbffffbcfffeefb9bffffeefffffff7ff781ffff78f7aa7fa695ff87ffff9c75ff2f7b],
pack [0x5bd7ef47fffff9ffddfee3ffffdffbe7ffffffdf3ffffdf1ffdadfff9ffdcfffbcfffbeffe624b9bffd1e2ffbf5fae6b8818ba2dfa945a87543ff879977df6fffffff],
pack [0x5bd701c7fddff9ff07f8e3fedfde7be7feff319f3c5f3df1fff9fbff9fabf93fa7f3bb2fafeefb80927fe0ffdf3f7d63f81f3edfffbcbecd7f7ff87faffbedfffffcd],
pack [0x5b97ef87fbfff15ede7e63f7ffd7fbe7cffffd9f3c5fe971ffffefff9dffff3dbf7ffb2d7e604b8001dee003973bffeff80f1edefffdfdfe7fd8e079877fffefff9ff],
pack [0x5bd7ffc7fffff9fffffee3fffffffbe7ffffffdf3ffffdf1ffffffff9fffffffbffffbefffffffffffffffffffffdbfdf81fffffffffffff7ffff87fffeffff7bffff]] [(inflate 532 13 (marked) [ pack [0x0],
pack [0x1efa],
pack [0x105],
pack [0x0]]),(inflate 532 13 (marked) [ pack [0x105],
pack [0x0],
pack [0x105],
pack [0x0]])] (inflate 532 13 (marked) [ pack [0x0],
pack [0x1fff],
pack [0x105],
pack [0x0],
pack [0x70],
pack [0x1efa],
pack [0x1f8f],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x164b48da966d11090e523db11090f688a39f69091b212368884867ffb0a074006f622121e3b212364246c4424391ffec171ec0206c178ffd829bd20b2c0207dfb400100cf8da01036010368002019a06e3f81e9c922269223b820d0bae98223c111ffbe7b47d9c71aa4d95aad557d392444d2447212426e08342f4fffffbff7befdf64bae9c8895223ad22121d6259b02205b02205d24467d237ffbffd8040ffc3fb5091da44243ad4c91eea389c5544ef36b57a911b1eeffbffbf7],
pack [0x1caf55fc5f7ece9ad7557fece9ad7f5499dff4cabe9957f674d6b7ffeeb2fd2cdfd9d35af7e9957d32afb3a6b5abfff95fbf9d77795fdfff2bdff8afba32affffa9d35aefffd1957d1957f53a6b5de4ffffabf3369d4d65d5e58d6b75fb58ddac6efffed5fcaf6de9d37735dacefe66d3a9acbabbacd9f9635adfdffffffffffffffcef3a48adbc6e7bb2b36bdcc74e8c2ace8c2ace898d3f6ffffffff6e5dbff7fedcbbf6566d7bb74bbba612c874d5e6e5ede90652bffffffffff],
pack [0x1181b34d03e6a43633ecd88a4363332144ff369668d2cd3521b19fff0b162165871486c6598d2cd1a59a290d8ce6ffe302ce0851230367fc6071cd81e2a59b8f9a486c67f24d52cd152cd3490d8cf02449fe6fc5f485bbc4c835125184135089a847f9d0a82541040490c8c06223f8be90b77899d658d60d449460fffff9fe31e78f1c1e3fff9eff7ee3fe6f771b0f8fb5db8fb5dbffefbf87a3ff9ffc54b37ff9f8f976c7fcdeee3ed76e3fffbeefefbfffbfbffdefcc47f1ff1e3],
pack [0x1041084c83e65b018bc21885b018b35832ff310108202132d80c5fff00092092070b603141820210404216c06290ffe0820e360ca08307fc1071cc41e140438f99b60317f44ca0210a021336c062f0d451f90f87bb622f3328ef89cde41efb6f7db7f9c1f6ffbefb3b6bb7bbdddbf0f76c45e6650921263be27360fffff9fe31e78f000e1b6500311060940103030f853043853043de663f8023ff9ffc28087fe1f8000041280206008006196d3603221d92101ed98f0c47f1ff1e3],
pack [0x10010040006000000040188000003000001f000008000100000007ff000020000700000041800010000200000080ffe0020e0000200307fc0011c0002000038f80000000f0400001000010000000100441f80e000000000008000001041000080007f9c000000000000000000003c0000000000100000600000060fffff9fe31e78f00020000000000200000010000800000800000c000038023ff9ffc00003fc1f800004000000200000200000000000400000800020c47f1ff1e3]]; let ends := pivots (width 1497) 31 baseCode; let startsPilot := (width 1497) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1497 startsPilot (fun x => ([ pack [0xeda1c0009e00420046423d82000000000000014445e0800002000f0c08044],
pack [0xeda1c00cde00668066423f827e0246a00001014447e9801002020fec08044],
pack [0xeca1c00c9e00460066421f02760206a00000014047e9001002000e0c08044],
pack [0xeda1c000de00628046423d825e024600000101044701801000020fe800000],
pack [0x101c00c5e00668066423f82760206a0000000044769801000000fe800000],
pack [0xeca1c000de002080040010026e0046800001000000008000000200e000000],
pack [0xeca1c00cde00248026421f006e0046a000010140048800000202000408044],
pack [0x100c00c0c00460062402f801e0240200001004403e9801002020fec08044],
pack [0xeda0400cc400248020022680760206a000010040036100100000050408044],
pack [0x10000004000208000002082280240a00000014447e8800002020f8c08044],
pack [0x800c0800460062400b001e0040000000010442e9801002000be800000],
pack [0x100000c4000248020000282680006a000000144448900100000008408044],
pack [0x4200440020001002000000010000000000000002006000000]][x]?).getD 0) (groupPaths 7 (width 1497) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x3fffffffffffffffffffffffffffffffffffeffffffff7ff7ff7ffffffffffffffffffffffffffbffffffe7dffffffffffffffdfffffff3fefffffffffffffffffffffffffffffffffffffffc107c7]; let hi := pack [0x8000000000000040000003200000200802000000022000000000100000000060948290081ff807c0000000300600000000000000000007a003000000000000000400200]; Veto.mk 630 [(inflate 630 605 (lo) [ pack [0x17df9f9cffff7f7ffecffe73ff73fffbbfff3bfebfffcc478af1abfedcffff96cffee7fffdb7b1132e88bffffffbbf703fe1889974459ebf8007fffffffe00040c0f1e7fffebb04b7427fdbf],
pack [0x17df9f9cffff7f7ffecffe500173fffbbfff3000bfffb0468ac1a30adcffff974002e7fffdb800132c08d0002000408fc01e009960469f3f5ff80007ffff9464c82051fffffbb04b6c260024],
pack [0x820606300008080013001abfe8c00044000cbff40004fb9753e58f423000069affd1800024fffecd3f72ddbdb7fbf7e3ff1ff669fb960c0a007fff800006b9b340fae0000044fb483d9fd1b],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffbffffeffffffffffffefffffffffff7ffffffff9f7fefffbf003fc1fffffffcfe7fffffffffffffffffffffffffffffffffffffffff]]),(inflate 630 605 (lo) [ pack [0x20210000000000100080008400004000c001400033b8750e58a4210000290001080000483024009063b7d480c5ffc1bf8120048361c0400008080000812b700ae380000eefb4c7dc0364],
pack [0x1fffffffffbebffffffffffbfffffefdfffffbffffff4ffe7dfffdf57ffffffeeffffffefaf7cfffff7f9d5be907ba003fc07ffffbfcfe7f8003c98ffffe010f3fd4be7fffe55fffa3fbfc1b],
pack [0x4600000000000042000003c000030041100000001108000000008000000006eec1ff878ffc23e0000000301800004347000000000000001800000000000000040],
pack [0x1ffffffffffffffffffffffd9ffffffffffffddffffff3ffffcffbeefffffffff77ffffffffdfefffdfff3b7f6fec7ffc1fff7ffeffffffffffc3f7ffffffffff82bf3fffffffffffffe03e7]]),(inflate 630 49 (hi &&& lo) [ pack [0x19e8000000001],
pack [0x0],
pack [0x19e8000000001],
pack [0x1988000000000]]),(inflate 630 49 (hi &&& lo) [ pack [0x1a6b920001ffe],
pack [0x1c1c6c7e3000c],
pack [0x2609381ce1f3],
pack [0x19eb0181cfffe]])] (minus hi lo) [] []) (Trim.mk 25 [[ pack [0x4ea48],
pack [0x174e2c8],
pack [0x9b1d37],
pack [0x1ffffff],
pack [0x0]],[ pack [0xcc000],
pack [0xcc000],
pack [0x0],
pack [0xcc000],
pack [0x0]]] [ pack [0x17dd895],
pack [0xffffff],
pack [0x17917fb],
pack [0x1ffe884],
pack [0x19de7ea],
pack [0x9a8000],
pack [0x9abf7f],
pack [0x1ffffff],
pack [0x9dffff],
pack [0x1ffcda6],
pack [0x1ffff7f],
pack [0x977f7f],
pack [0x1f77f7f],
pack [0x1ffffff]] [[],[]] [])),
(let baseCode := [ pack [0x37fe8fff],
pack [0x3fffbfff],
pack [0x33ffdbff],
pack [0x33fe43ff],
pack [0x33fe03ff]]; let ends := pivots (width 30) 31 baseCode; let startsPilot := (width 30) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 5 30 startsPilot (fun x => ([ pack [0x0],
pack [0x80400],
pack [0x400],
pack [0x80400],
pack [0x80400],
pack [0x80000],
pack [0x0],
pack [0x80400],
pack [0x400],
pack [0x80400],
pack [0x400],
pack [0x0],
pack [0x80400],
pack [0x80000]][x]?).getD 0) (groupPaths 4 (width 30) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x1]; let hi := pack [0x0]; Veto.mk 1 [(inflate 1 1 (lo) [ pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]]),(inflate 1 1 (lo) [ pack [0x0],
pack [0x1],
pack [0x1],
pack [0x0]]),[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 12 (unpack 12 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H23
namespace LaneCover.Pivot.Shores.H23
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 73 74) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H23

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 19595788288 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 19864223744 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 73 74) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H23.gone occ
