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
namespace LaneCover.Pivot.Shores.H26
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x5cba56b30d2a75ca72eaaa6918e5d2b],
pack [0x49231b8924b92092248e3325564918d],
pack [0x49339d9965a9249324cc3d2ddc499ce],
pack [0x76cc60669a46db6cdb30c0d221b6630]]; let ends := pivots (width 123) 15 baseCode; let startsPilot := (width 123) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 123 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 123) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0xcc00000000000800000]; let hi := pack [0x1f3ded3bbf7fffffc0fe0f9ffe]; Veto.mk 102 [(inflate 102 5 (lo) [ pack [0xf],
pack [0xb],
pack [0xb],
pack [0x0]]),(inflate 102 5 (lo) [ pack [0x1f],
pack [0xb],
pack [0x14],
pack [0x0]]),(inflate 102 2 (hi &&& lo) [ pack [0x0],
pack [0x3],
pack [0x0],
pack [0x0]]),(inflate 102 2 (hi &&& lo) [ pack [0x3],
pack [0x3],
pack [0x3],
pack [0x0]])] (minus hi lo) [[0xf01400ffe7d0403fb,0xa009f67d00037b,0x1e001c471000042,0x0],[0x7f0fe7ff003fffbfc1f,0x0,0x0,0x0],[0x50885ed6d334cb67fff,0x2f773fafafebf49e739,0x7ffffe79ffffffe1bff,0x0],[0x522199f8741109ef20,0x81fe0000001fc00,0x7fff60877cdf3fe64c6,0x0],[0x7fddff797cd82ff98c4,0x7fddff7960982ff9884,0x1d2281ff8320cd9ff39,0x0],[0x7affe1657a9ea7694e7,0x7bffe0fbf9fe7bf7bde,0x66ff7f066799ee784a5,0x0],[0x211808080a02002108,0x7cee7e067f1fcf646f7,0x31181f980e0309fb18,0x0]] [64, 68, 77, 79, 80, 86, 119, 124, 127, 135, 139, 140, 148, 150]) (Trim.mk 22 [[ pack [0x3fff80],
pack [0x0],
pack [0x3fff80],
pack [0x7df80],
pack [0x7df80]],[ pack [0x7dff1],
pack [0x0],
pack [0x3fffff],
pack [0x7dff1],
pack [0x7dff1]]] (inflate 22 7 (pack [0x38200e]) [ pack [0x7f],
pack [0x7f],
pack [0x0],
pack [0x7f],
pack [0x7f],
pack [0x0],
pack [0x0],
pack [0x7f]]) [[],[]] [])),
(let baseCode := [ pack [0x65662c51ac68b1a59518b14691a2c6155954acca2c6b1468b146b1a2e4acc34aa991a2d256a991a2d257214dc8537214dc84972125aa6468b495aa6468baa6468baa6468b9],
pack [0x73129aaac2b33497cc4a6aab0accd25f2cc662599a86aab06aab0accc662492f3caaccdb9f3caaccdb9feae7fab9feae7d82cf60b3cf2ab336e7cf2ab33cf2ab33cf2ab33b],
pack [0x71320820882224b5c4c82082208892d71c4e26488822082220822088b626596a3480888a1a3480888a1a8fdea3f7a8fde816ba05ae8d202222868d202228d202228d202228],
pack [0x4ecd77df77ddc3493b35df7ddf770d24e3b1d9a777ddf7dddf7ddf7701d9a693c35f7704e3c35f7704e20000800020000a29028a40f0d7ddc138f0d7ddcf0d7ddcf0d7ddcc]]; let ends := pivots (width 551) 15 baseCode; let startsPilot := (width 551) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 551 startsPilot (fun x => ([ pack [0x3e1],
pack [0x3e1],
pack [0x61],
pack [0x3e1],
pack [0x80],
pack [0x100],
pack [0x200],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 551) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0xfa3c7000e7d1e380071ffa01e779c61c198010000000130e8bb08411100000000180000060000028001]; let hi := pack [0xf83cf000dfc1e78006dff801e779c61e776000000000030e8bb6b59d700000000000000000000000001]; Veto.mk 332 [(inflate 332 92 (lo) [ pack [0xfbfe000007c03f848000000],
pack [0x0],
pack [0x700ffff81],
pack [0x401040100200001700007e]]),(inflate 332 92 (lo) [ pack [0x403040300200003f00037f],
pack [0x401040100200001700037f],
pack [0x800680068400000e800034b],
pack [0x7bf87bf87bdffff00fffc80]]),(inflate 332 77 (hi &&& lo) [ pack [0x20008000102401840],
pack [0x17e1df877bf0e1bfe7bf],
pack [0x81e2078840f1e401840],
pack [0x0]]),(inflate 332 77 (hi &&& lo) [ pack [0xa582960a52c5902c69f],
pack [0x93624d8949b36c13960],
pack [0x7ee1fb873f7efc3ffff],
pack [0x1001c0070800003c0000]])] (minus hi lo) [[0x242800,0x121400,0x363c00,0x4803ff],[0x71cd55,0x0,0x0,0x0],[0x8300,0x4840ff,0x49c3ff,0x363c00],[0x4e303f,0x10000,0x48c3ff,0x0],[0x3efeaa,0x36fc00,0x0,0x10000],[0x103c0,0x4903cf,0x363c30,0xc000],[0x10000,0x36fff0,0x49000f,0x0]] [68, 127, 140, 148]) (Trim.mk 217 [[ pack [0x1c79771e5dfffe70ffffff01ffff000fffff8000000000000000000],
pack [0x3f170fc5c13fe30000000000000000000000000000000000000000],
pack [0x1ff177fc5dfffe30ffffff01ffff000fffff8000000000000000000],
pack [0x1c0e8f03a3ec01c8ffffff01ffff2a2fffff8000000000000000000],
pack [0x1c00070001ec0000ffffff01ffff000fffff8000000000000000000]],[ pack [0x1c79771e5dfffe77ffffffffffffd69fffffff9fdfff77ffdf6fffb],
pack [0x3f170fc5c13fe30000000000000161000000060200088002090004],
pack [0x1ff177fc5dfffe37ffffffffffffd61ffffffffffffffffffffffff],
pack [0x1c0e8f03a3ec01cfffffffffffffe9efffffff9fdfff77ffdf6fffb],
pack [0x1c00070001ec0007ffffffffffffc00fffffff9fdfff77ffdf6fffb]]] (inflate 217 65 (pack [0x3fff8fffe13fff80000000000003ff000000060200088002090004]) [ pack [0x1ffffffffffffffff],
pack [0x1ffffffffffffffff],
pack [0x13f827f0493c7f9c0],
pack [0x1ff7ffeffffffb7ff],
pack [0x27744eefffff9fff],
pack [0x96ed2dda496e7e38],
pack [0x4ddc9bb924d9fe07],
pack [0x1ffffffffffffffff],
pack [0x1ffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x33dd9dab9bbb3b57377676ae6ebaa9d729cba8ceeced5cddd9dab9b2a99e491e491e95c92772e95ebaa9d729cba8c72e95dcba57aeaa75ca72ea31cba57924f49d26e5d2bd7553ae5397518e5d2beed372e959553ae5397518e5d2bb974acaa9d729cba8c72e95dcba56554eb94e5d463974aee5d2b2aa75ca72ea31cba5772e959553ae5397518e5d2bb974acaa9d729cba8c72e95e5529e5533caa679549e55279549e491e491e491f4b1e491e491e491f4b1f4b1caa9d729cbae739ef7bd7575d5d7575d59ccccf3ccccccebaf5d54eb94e5d67aeaebabaeaebab3d99d67debaa9d729cbacccccebecf5d5d7575d5d7567b3acf5d54eb94e5d7599999d759,0x4932a6654cc906548ca919d7553ae53975192132a4cca9333aea77675d5dda554eb94e5d7aeaa75ca72ea33aeaa75ca72ea33aeaa75ca72ea33aeaa75ca72ea33aeaa75ca72ea33aeaa75ca72ea33a9317a930bd498bc929e499e464e5e493b974af5d54eb94e5d463974aee5d2bd7553ae5397518e5d2bc88f24a79267924f223d4617a8c5dcba57aeaa75ca72ea31cba57911f5d53333],
pack [0x77f777ddafeeefbb5fdddf76bfae5b7db76dca5fbbbeed7f777ddafefb3edd7edd7fbffb6fdb739fae5b7db76dca5db739f6dce7eb96df6ddb72976dce7f6dfdff7fb6e73f5cb6fb6edb94bb6e73fbbfdb739ccb6fb6edb94bb6e73edb9ce65b7db76dca5db739f6dce732dbedbb6e52edb9cfb6e73996df6ddb72976dce7db739ccb6fb6edb94bb6e73edb9ce65b7db76dca5db739fdf73fdf67fbecff7dbfdf6ff7dbedd7edd7edd7edd7edd7edd7edd7edd7edd7e65b7db76dcef7bdef7f5cfd73f5cfd73ffffffffdfffdefbfd72dbedbb6e6feb9fae7eb9fae7fbffdff7fae5b7db76dcdfffdefbdfd73f5cfd73f5cff7fbffd72dbedbb6e7fbfffbdffb,0x7a96e52dca5f52dca5b94bf5cb6fb6edb94bea96e4a5b9297eb97dd7d73f7732dbedbb6e7eb96df6ddb7297eb96df6ddb7297eb96df6ddb7297eb96df6ddb7297eb96df6ddb7297eb96df6ddb7297bb967bb973ddcb3fb73fdb3fd2a49fdb7edb9cfd72dbedbb6e52edb9cfb6e73f5cb6fb6edb94bb6e73dabfedcff6cff6df6afdd2e7ba59f6dce7eb96df6ddb72976dce7b57fd737fff],
pack [0x116101112ac2022255840444ab0200100401024b08088956101112a8d9341534153436a32d004213020010040102400421401084c080040100409001085465a1a86a008426040020080204800842b0990042144002008020480084280210a2001004010240042140108510008020081200210a008428800401004090010850042144002008020480084280210a2001004010240042151b2351b26a364d46cb51b2d46cb4153415341534153415341534153415341536200100401042108421604581160458114a6665964666449258100080200822c08b022c08b02290cc9324b0200100401046664492458116045811604521926581000802008248ccc89248,0x639287250e4c7250e4a1c9604002008020498f9286e4a1b92c08584581161310008020082c0800401004092c0800401004092c0800401004092c0800401004092c0800401004092c0800401004092229252292291492a32351935120495196802109810008020081200210a008426040020080204800842829a8c8d464d465a0a6912452249401084c08004010040900108505358111999],
pack [0x999ebeee133d7ddc267afbb84cfdbfeffbfef1acf5f77099ebeee12004c502850284008091ffbde4fdbfeffbfef1affbde7fef793f6ffbfeffbc6bfef79012200803ff7bc9fb7fdff7fde35ff7bccf51ffbde3b7fdff7fde35ff7bcffdef1dbfeffbfef1affbde7fef78edff7fdff78d7fdef3ff7bc76ffbfeffbc6bfef79ffbde3b7fdff7fde35ff7bcffdef1dbfeffbfef1affbde4009c400988013100244009100245028502850285028502850285028502850285dbfeffbfef5294a5299fb67ed9fb67ed084446186444671c67edff7fdff7b33f6cfdb3f6cfda1488e238cfdbfeffbfef6444671c667ed9fb67ed9fb4291c467edff7fdff7b8c888ce38c,0x406b08d611a80d611ac2359fb7fdff7fde35006b091ac246b3f667a67ed9eaedff7fdff7b3f6ffbfeffbc6b3f6ffbfeffbc6b3f6ffbfeffbc6b3f6ffbfeffbc6b3f6ffbfeffbc6b3f6ffbfeffbc6ac06994069ca034c809c404c40d7b64048ffdef27edff7fdff78d7fdef3ff7bc9fb7fdff7fde35ff7bca142027101310122850a0d3941a67fef793f6ffbfeffbc6bfef7942867ed9111]]; let ends := pivots (width 3259) 15 baseCode; let startsPilot := (width 3259) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3259 startsPilot (fun x => ([ pack [0xfdc007f3fafc0f9c81fffdf87ffe87f7f87dff],
pack [0xfdc007f3fafc0f9c81fffdf87ffe87f7f87dff],
pack [0x6cc007023a8c060c0007fdf8008e825478298f],
pack [0xd3e2fc0f9c81fffdf87cf887a7c874f9],
pack [0x104010009080388c3867100630906512],
pack [0xb540056088200b0400c910402b2600c1205926],
pack [0xd98006a110400d080152208053460552300844],
pack [0xfdc003f3fafc009081a441001cf881a7c814f9],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 3259) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x6fdfbf7efde300000000009bfdfefc600000600002000000001800000000042000000002100000001080000002100000008400000027bc6c6c00240000001000000000200000000002000000004000000000121200000100000002000000400000000000000000000022000001000000000036363600000002100000000800000000008800000020000000000008800000200000000000040000000000000000004000000000000000010000000000000000800000000000000400000000000001000000000000000000000000080000002e00c0603036088088600000001c11088442d88110800000004106425090483b2050800000008104]; let hi := pack [0x1e00060000000031e0bc31e0fd8107c141ec7860f07830b9c21c1c185cc23060c2e61006005800300201308c3085841931311030000004e10003c005fc01e00000984003800bf0079644080c0c00004c200c005f007893045fd8001fec001fd8007000600603d801fd801c8c94942000000000f000301e0f6200000000e000c0707b12000000001800c060f63ec00000040f8503df87bd00000003c103df0f7a0000001c007bc3de8000000000000000000000700771ef4000001c01dc77a6660017760aaa0000e00ee11f93f87cfc9d77c779fc97c00c3e6f77aad2676ef6015f55cbef1b9af6f93c4ddaf4849dccf6afb]; let ij := (mergePlanes (inflate 1991 203 (minus lo hi) [ pack [0x7fffffffffffffffffffebccffffffffffffff0ffff0ffff87f],
pack [0x2bccc00000000000000000000000000],
pack [0x2bccc00000000000000000000000000],
pack [0x7fffffffffffffffffffd4333ffffffffffffffffffffffffff],
pack [0x2b554ad55755aaaaffffffffffffd6abfffffffffffffffffff],
pack [0x2b554ad55755aaaaffffffffffffd6abfffffffffffffffffff],
pack [0x4000000922124032afc8d5f54daf9d],
pack [0x54aab52aa8aa555500000000000029540000000000000000000]]) (inflate 1991 641 (minus hi lo) (lookup2 641 3 199 16 [ pack [0x6],
pack [0x6],
pack [0x5],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x7]] [ pack [0x69f2],
pack [0xf6f2],
pack [0x4fdd],
pack [0x0],
pack [0xe389],
pack [0x6049],
pack [0x20ca],
pack [0x9f34]] [ pack [0x7fffffc003fc3cff1cfe67ff8f37ff87fffffffffe3ffffdffffffffe1ffffc90000000000007e0000000000000000000000000003fe001ff78878fffdbe31bf78f18fff8948feff79f39ffcc191ffb],
pack [0x61fc3fc003000090009004820804f204020020400e0208013fffffffe1ffffc90000000000007e0000000000000000000000000003fe001e047fc7fffb71ce7867effffe76b7fff267dffff3be6ffff]] [ pack [0x60c03ffffc70861184c2613013000f0907de8f1de3ca42c82c],
pack [0x10c000038c861184c2613013fff200380aaa0f4435b531d1],
pack [0x7c000000000000000000002f6c60ab768e835bbb63a],
pack [0xc00000000000000000000230002168851082540944]]))); let yx := (inflate 1991 641 (minus hi lo) (lookup2 641 15 8 2 [ pack [0x904],
pack [0x768b],
pack [0x5d74],
pack [0x0],
pack [0x1f59],
pack [0x1a66],
pack [0x1ab7],
pack [0x6508]] [ pack [0x1],
pack [0x0],
pack [0x3],
pack [0x0],
pack [0x2],
pack [0x0],
pack [0x0],
pack [0x3]] [ pack [0x6670cf0278b3cccb76cb6a5b6ab55fd4dcefc6ddf113adbc54e04c1308984c258861886310444613c43891c47123271234c48d324d40e93477dd2dd09def77ab7e8d109c68848dc7068c109f47c8ce20],
pack [0x1e13c3340ff0c039103921c92190cfb04427c244f002a49c10e6ddb75a7add68b41807180e303ea05c00741c00e8e00e8c03a301d0000a8c2044e44f902512879e7eff7e678b9ebf266dde7f342632ae],
pack [0x1e03c021ccfc3c6f1c6e637d8733ff83fdffdfbff03df7fcc000000000000049000000000000000220008220010100102004080200000020a34e34f0036d29ce1e3cefe1e9e6bf0f9e3cefcf43dd3fd],
pack [0xf00fe1cc0000000000000000001200000000000000000001fb3ecf607b3dc90000000000001f0e6081866103131031640c590650008161588008001c8210018000088000084841810218808010121]] [ pack [0xf]])); Veto.mk 1991 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 1147 7 157 8 [ pack [0x9],
pack [0x0],
pack [0x1],
pack [0x2b],
pack [0x1],
pack [0x79],
pack [0x60],
pack [0x61],
pack [0x1f],
pack [0x1]] [ pack [0x23],
pack [0xaa],
pack [0x22],
pack [0x89],
pack [0x0],
pack [0x86],
pack [0x7a],
pack [0x66],
pack [0x9d],
pack [0x4]] [ pack [0x7e003fffffc3800ffe020003ff7f026528038c501ff7f803ff7e0001fc2448dffdb06724220007ffd703b884400092a226fffe0003fe0013f07ffe922188807fefc3ff01e0bbffb601cc905080bffeb80bc48520260dfffc0006ff201fffffc2a4c803ffffc3254807ffff0b16203ffff07fc7f80801ffff07e3c1fffe003f82a88811544780003c0000f00003c0040],
pack [0x253ea85c000fffaa7b028f41020500020c000743c0019c42e00185db34c0f0200700203cfb168200b0040f3ffcd9983c620000f0f3fffd53e28201080033887b48013d78ee8000c08003cddb760003040079bb5199cc0000c3e6fc39930204c0765555020540ee4cd8081607447a100e00f778bc3c22070385c0c60038f55555eeab2ff8fdbde3cefbc5d7de2f5],
pack [0x2012a000000fff57f4800800026528038c500403000010000001fdd27bc990a00400200f13988600800403c40393b8307e0000c03c43f20200922188800200000001fdb9221000000000f39c44200000002e765000fc00000139dd68870200c08b644702014117889c0806088040007fc7f88f42000007e3fbc07e0038095bbb16aef7c7e3fe1cf1f47a6be3d5a]] [ pack [0x1f00093f0b97630210000004fa7e3f10038e0000],
pack [0x8ffe802000000fe101860e0000001100001ffff],
pack [0x112100008000020010100000001100000001]]); Trim.mk 1147 [caps.take 5,caps.drop 5] (inflate 1147 780 (pack [0x7e003fffffdf800001ffff83ff7f026528038c501ff7f803ff7ee001fdff7fdffdb06724223fffffd703b8844ffffffbbefffe0003fefffc0f7ffe922188807feffbff01fdfbffb601cc90537f7ffeb80bc4855fdf5dfffc0006fedfefffffc2a4c8ffffffc32549ffffff0b162ffffff07fc7ffffffffff07e3fffffe003ffffffffffff87fffc3ffff0ffffc3ffff]) [ pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x93ffc0024ffc03ff01e3c7fc03fc02009ffffff87f3fe7ffc3f9ff3ff8000000000003bfe0eeff009f804ffff87e2fcfff87e2fce0000000007fff81e3efffc0f1f7ffc0f1f7ff81ff00fff03ff81f8780000003ffffe80007f0037c00fff0fff83],
pack [0xfffffffffffffffffffffffffffffffffff7ffffffffffffffffffdfb7fffffffffffffffffffffffc77fbffffffffffffffffff5fffffffffffffffffffffffffffffffffffff7ff8feffefff07dc777ffffffff66601f997ffe6ffffffffbfffe],
pack [0xfffffffffffffffffffff8e07bfffffffff2f0f68e43cf87b4721e7f97ff0f7a1e0f3f7ffffffffffffff9ffffffffffffffffff5fffffffffffffffffffffffffffffffffff0f7a381ee1ef7ff7fc777ffffffff222e1f89fffe4983d83c381e4e],
pack [0x48c3b1d5263a770eeb2c049b751ad5355c0fceefedfbb8000000003c7fe2eef7ddeefef1ddb046b5536ea7ceefb3d77000000000f5ddeeeb76f8eef6b7bc777b5bd800000004eef726dd9ddee6ef736ee6dee6ef0ff0dfe7fa69bfd7bb622a799bf],
pack [0x24334dac91b56ccdd6025a56ec95acab238f00000000036eff6fbbe3ff1dddefbbddfdcdbb0b256b2add970000000006ddfb3d6febbbddd6ede6ddee6f70000000036ef75bbaddee95bb5bbdd5deeaddd5bdd5dccf0fbf9ff9557faf77d9bfe4569],
pack [0xfffffffffffffebbbfffffffffffffffe4f1ffffffffffffffffffdfb9ffffffffffffeb77fffffffffff9ffffffffffffffffff7fffffffffc00000000addef377addef3779bbde4b77377bcbbde5bbcb7bcbbc30ff7e7ff8b2ff7fff7ffffffff],
pack [0xfd5dd6fff2dcbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xb69b4b5628d6345468b56a9634d28b1ac51a2c51ac68b326ab455ae34599355a6d156a6d363e9b3dacb555594ee5565ba96a31aea5a99dea2a93b914ae45375ada2ad68ab5c68b326ab56caad156b455ad2d359155594eea2a31aea2a6775152772564ad1145592b2564ad2dd358c58ab0831574d64555653ba8a8c6ba8a99dd4549dc95a228ab2564ac95a5ba6b18b1563162ae9ac8aaaca7751518d751533ba8a93ba228ab2564ac95a5ba6b0831563162ae9ac8aaaca7751518d751533ba8a93b9156a2ad455a8ab22aab29dd454635d454ceea2a4ee96d2da5b4b64555653ba8a8c6ba8a99dd4549dd2d8c58ab0831563162ac9592b254d6b592aa69534a,0x5a64d568ab593297222e44b4ad1568c95744bd455277a697a697a2e8b4a2caacaae345a64d565568ab5a2ad68b2652c555574b696d56368b1c691aad4a52a5aac6d1638d2355ad5ab5a5a94a54b558da2c71a46ab4ab54b2d55955a96ad4b5751559159155a5b4b5a956a56a96967d56368b1c691aadaac6d1638d2355ad65aaaaca772ab2dd4b518d7229ba96a677a8aa4ee452b914dac51ac68a8d16ad52c69a516358a3458a358d1664d568ab5955955a2ad69b4da6da5ab146b1a2a345ab54b1a69458d628d1628d634599355a2ad71a2cc9aad368ab536ab1b458e348d56b596aaab29dcaacb752d4635d4b533bd4552772295c8a6e8ab5955955a2ad69,0xc51a468b52a55ab54b1a69458d628d1628d6345ad4549dc052b45a5b8d1664d560295294b54b1a69458d628d1628d6345aa4d1628d2345a952ad5aa58d34a2c6b1468b146b1a2d6a2a4ee8ab5a2ea2ab4cd33ada2c6aab5152772d5580a56a5ab52d5d455696d3344eb48912aad4549de34599355a2d2da28d68a352952ad52d52c69a516358a3458a358d16b54b1a69458d628d1628d6345ad4549dc8a5693458a348d16a93458a348d16a959552ba25ea2a93b9552ba2ad192ae9459165565565565568ab5a2da8ba2d28b22b22b8d1699355a2ad74da5a4d1628d2345aa565555d12f51549dd1568c9572aaae45955955955a2ad68b4a2e8b6a2c8ac8ae34,0x32d5596aac452b52d5a96ad4b56a5aba9315574ed546b551ad546a95562296aaaaab11152d5ad64d15555a6b5ae0295a2d2da28d68a355a8a93b84a568b4b61295c68b326aa93458a348d16a5296a9634d28b1ac51a2c51ac68b549a2],
pack [0x6fb7d6f2aa9ea66d4cd66b92b49d995e5553e5553d4cd3a4e7ab69e3559d273edeada6ff6ddfaeddefbccb34a4fdcd33bb59eaceece6c9eea6693b53ced4e7ddbd5b4f56d3c6ab3a4e7ddfb9eada7ab69f5bfff4cb34a4ee99eacee99b2774cd27ecfd9d99d33f67ecfd9f5bb53851a671ab4ced4fd32cd293ba67ab3ba66c9dd3349fb3b33a67ecfd9fb3eb76a70a34ce35699da9fa659a52774cf56774cd93ba6693b33a67ecfd9fb3eb76a71ab4ce35699da9fa659a52774cf56774cd93ba6693f4cee99dd33ba67e9966949dd33d59dd3364ee99a4fadf5beb7d6fd32cd293ba67ab3ba66c9dd3349f5b851a671ab4ce35699fb3f67ecfdef7feefdf7efb,0x5a749cf56d3f7e7769ced335aeada551b7d33dd4cd276a776a7769da77a9fb9fb9e355a749cfdcf56d3d5b4fa7efceefccdfd6fadd72b4f95d4f53b57bdebdae569f2ba9ea76a75eadeb6f7bd7b5cad3e5753d4ed5ebd7bef33f73bb59dd9cf7533b53b53deb7d6cebd7bd5af7adbd72b4f95d4f53b5ae569f2ba9ea76af7de659a527ee699ddacf5676a73bb39b27ba99a4ed4f3b539e5553d4cda99acd725693b32bcaaa7caaa7a99a749cf56d3f73f73d5b4fb7dbebbeb79554f5336a66b35c95a4eccaf2aa9f2aa9ea669d273d5b4f1aace939f6f56d37eb95a7caea7a9dabdf79966949fb9a6776b3d59dd9cd93dd4cd276a79da9cf56d3f73f73d5b4fb,0x5553d4cd56ad5eb5c95a4eccaf2aa9f2aa9ea66add3349eada7d3eb78d56749cf56d3ef7b5c95a4eccaf2aa9f2aa9ea66ab49f2aa9ea66ab56af5ae4ad2766579554f9554f53356e99a4f56d3e9eea676ab3a9d3b54e7b74cd27ef33d5b4eed677673dd4cfadd2a54a74ed539edd3349e3559d273e9f5b94a4e52936b56af5ed725693b32bcaaa7caaa7a99ab5c95a4eccaf2aa9f2aa9ea66add3349fa526d27caaa7a99aad27caaa7a99aab5f735be99eea6693f735bd5b4aa36ef53f4fdcfdcfdcfdcf56d3e9d6a769dea76a76a78d569d273d5b4ede9db49f2aa9ea66aad7dccdf4cf753349eada551b7ee66fd3f73f73f73d5b4fa77a9da75a9da9da9e35,0x3ef33f799eeda776b3bb59dd9ceece7bbb51ced5ce5273949ce527396776b5a729cbbb53efd6b7dbbf337fef7bf56d3e9f5b94a4e5293dba6693d1b4fa7d6f46d3c6ab3a4e6d27caaa7a99abdef6b92b49d995e5553e5553d4cd5693e],
pack [0x243212494525488a91181d49592044a928a4928a4a9105c922926895892e4910ca49a228449422568a1840108451c4312208808488220888c22110518414620c94934524d12b125c9221ca38a49a292688499544401084488880848888224444228c518bd59114628c518849051549222a92444145110042112222021222208911108a317ab2228c518a310920a2a9244552488828a2200842244440424444112222117ab2228c518a310920a2a9244552488828a220084224444042444411222211444488891112222888021089111010911104488884424849092125110042112222021222208911108849549222a9244552488a314628c65294daab4d5a6a,0x94b924524d106a32088411184a49a2623211111844220a320a3208822a48a38a3895894b92451c524d149344220d4665445212424ba95904aa92a4c1e318d1752b20955254983468c1093c631a2ea56412aa4a93068d1828611471220891044461105105110921268d1a31830424aba95904aa92a4c1752b20955254983450c20084228e218910440420a312208822230884414610518928a4a911522303a92b24089525149251495220b924524d14714714934432190890924a292a445488c0ea4ac90225494524945254882e49149344ac49724886524d115d4ac8255495260d1430802108a388624411010910441111844220a30828c524d1471471493442,0x28a4a91090c2692ea4ac90225494524945254884911108a49a2110925624b924524d18c62ea4ac90225494524945254884d9209452548848613497525648112a4a2924a292a442488884524d10888c22b125c8a4419222444422861149344882244111184424a441922910648891110895892e4910884908244209108613498ba92b240895251492514952212ea4ac90225494524945254884911108a202364825149522136482514952213094711908888c22114711949344c4654914451c51c51c51c524d108a12208a1220a20a256252e491493441a8cd920945254884c251c4c8444461108a49a262328e265114714714714934422848822848828828958,0x286114308a09a244112208910448822082624414801220048801202183048420080282518910851995114b294a524d1088490824420911222211493442212524d12b125c923648251495221318c5d49592044a928a4928a4a9109b241],
pack [0xd40a0d7ffffbfff7ffefb6ffeffbfff7ffff7ffff7ffe67fda5c16beee33fed029705b283a641d270827b7ef7b4033cd41f67f7507d9f6b07d9ed42c750b1a1352e0b4b82d7ddc67fda028069705a5c168351503b7ef7b50767f750767da83b3da03406a660ed01a0340683542d7ae1daf5c3b50b40edfbded41d9fdd41d9f6a0ecf680d4cc1da0340680d06a85af5c3b5eb876a1681dbf7bda83b3fba83b3ed41d9ed4cc1da0340680d06a85af5c3b5eb876a1681dbf7bda83b3fba83b3ed41d9ed03b5076a0ed41da076fdef6a0ecfeea0ecfb50767b41a83506a0d40edfbded41d9fdd41d9f6a0ecf68357ae1daf5c3b5eb87680d01a0346318933269934c,0xe6cffb4b82d4058a86750cde69705bbfca0cd60fb3da858a858a86a1ac66806806beee6cffb4034b82d2e0b41a80b15577620d41aedfefdff7fdff798210e1dbfdfbfeffbfef3870f106b0421c3b7fbf7fdff7fde70e1e209ed00d41f6a0fb583ed42d42d106a0d70e1c21e3c41a4edfefdff7fdff79dbfdfbfeffbfef38413dbf7bda019e6a0fb3fba858d41f67dac1f67b50b1d42c6fffff7ffefffdf6dffdff7ffeffffeffffefffccffb4b82d00d00d2e0b40a0507506bffffdfffbfff7db7ff7fdfffbffffbffffbfff33fed2e0b5f7719ff6814b82d976ff7effbfeffbce104f6fdef680679a83ecfeea0fb3ed60fb3da858ea1634b82d00d00d2e0b41,0xffff7ffed8f371bb7ff7fdfffbffffbffffbfff6a0ecf69705a0d06afbb8cffb4b82d0843b7ff7fdfffbffffbffffbfff6effbffffbfff6c79b8ddbffbfefffdffffdffffdfffb50767b4b82d06b07daddc676bf78fda283b3da09ed2e0b507da83ed60fb41abf78fdafde3f68a0ecf6beee33fed068356f1b5bc6d8c79b8d0edffdff7ffeffffeffffefffdbb7ff7fdfffbffffbffffbfff6a0ecf681bdbbfeffffefffdbbfeffffefffdbcd00ce5066b07d9ed00ce52e0b77f958cd034034034034034b82d06b99a86b99a85a85afbb9b3fed2e0b50162effbffffbfff6f340332833583ecf69705bbfca019940d00d00d00d2e0b41ae66a1ae66a16a16bee,0x209ed04f69705a83ed41f6a0fb507daf5c3fb50ab78dade36b78dbdefab8c63bcef25c2d0e18c40555dd8a318c4b82d068356f1b5bc6d141d9ed2e0b41a0d4b82d7ddc67fdbbfeffffefffda10876ffeffbfff7ffff7ffff7ffeddff7]]; let ends := pivots (width 6882) 15 baseCode; let startsPilot := (width 6882) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 6882 startsPilot (fun x => ([ pack [0x7ffffffffffee77fcefffffff33fffff7fffffffffff7bfdffffe7fdfefdfffdffffffffffffffffffffffffffff],
pack [0x7ffffffffffee77fcefffffff33fffff7fffffffffff7bfdffffe7fdfefdfffdffffffffffffffffffffffffffff],
pack [0xffbce7eefda075c0eb73fffe22c01fd580fef7e237f03c1cffee4fc1e6d3e1cdf3e216e07dc1f70fbbbbbb87355],
pack [0x107df79813246022c04c430610133e1b26f0d898dd98389c5181c14df8bc47e97846de81ba42e907480000070ccc],
pack [0x6000c04c00001013cee32777189f1d00301800010001e09001e12000ce01ba42e907480000070ccc],
pack [0x738639e77cda837f0eb3ddf8e32cf1247b0c2b6163e74965f6f667740e6dda0c83db31f6ecafb2bc35ddddd9b53a],
pack [0x6c000067acfe875d06bbaef9633e818558892561a2674be4bb7aa7981241ec14dded31fb553506d996eeeeeadaa3],
pack [0x6f000067f324e423c840f00791137e5a27f2d69edc9872392c0d02a1e490b1f126b1ce1c41b954eaa7777774e333],
pack [0x7fffff99ccd86058c0b3bcd8120c3d1818e8c060d26730583ff103fcde2cfedc58ff19ffbe7ef9f7cfffffc7ffff],
pack [0x2000000000000600000000000000000000000000]][x]?).getD 0) (groupPaths 8 (width 6882) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x37fe000000000000000000000000000000003e00000000000000000006fdfbf7f7fefdeffc0000000800000000000000000000000000de1bc3786f0de1dfe1bc378000000000000000c0600000000000000000070100000000000000000000000000180c00000000000000000e02000048018100000c00000000000001bc3786f0de1dfe1bc3780000000000000000000000000180c00000000000000000e020000480180800006120de1bc3786f0eff0de1bc00000000026001c0400000000019d86c361b0040200400840086c361b0d8040200400840086c361b0d808040080108010d86c361b04ca52d86c361b000d86c361b010010800840040db6ffffff,0x37ef40e37efdfbd0038c8020c8429000010001010040224e8ddb640e3fe4190852582071ff1035804e7200000000000000100000000000000000000000000000010000000000002c1038ffb009b54206801000000000000000000000000000000010000000000002c1030feff0c08e830139161bd038dfbfbfff860374180dc8b05001fa51ff20c8429000000040000000000000020000000000000b09100000000000000000000000001303fbfc118080a0000000000000000000000100030000002400000000000000981fdfe040500008c0000000000000000200060000002412524020600007f7f84a04a000000010001c000000000001213a]; let hi := pack [0x8001efdb003800000810f7ed80300000108401021efdb006000002108000000000000000021082103fbf6c01c000007bf6c01800001021c4388710b01c001c4380700000000000001e3f0d9807f701fc007d8078fec30f008676a700000000000003c7e1b301fb01f800fb00f1fd842e210e7ed041b3f7ed80300000204388700e21c001c03887061e010cd5700000000000003c7e1b301fb01f800fb00f1fd842d210e7f6820b981001c0388710e000e21c439061706169061e3fb40836105dc6070381c0e1085e0221722170381c0e071085e0221722170381c0e07210bc0442e442e070381c0e00000070381c0e00070381c0e08c2e4617230b8000000000,0x2c080000000884706f4c112847777cb27a64a688c021200002c1800986252807160e0029c83c318cb04f8e03800684ce890c81c020028c93c6038006862c78ea90c8380801438b070007864aa53904cea0864070040028c93c6038006862c78ea90c838080143820f00005297154a6c601c00b0300000000396c8ae5b2300e27e205ae004c35296087163b3a821901c01000b9d1219038040050e079a078e038006cd03c603000d8a09800038430074024e37c08042f8e37c0c5f0a45cff843ddbe611e3018006c504c0001c01a80a221808085f1c6f818be148b9ff843edbc1c1e2801e02c0000704a114040c5f0a62e3ff821ec21f46de84]; let ij := (mergePlanes (inflate 4054 822 (minus lo hi) (lookup2 822 3 52 5 [ pack [0x0],
pack [0x7],
pack [0x0],
pack [0x7],
pack [0x7],
pack [0x6],
pack [0x4],
pack [0x1]] [ pack [0xf],
pack [0x12],
pack [0x2],
pack [0x1d],
pack [0xb],
pack [0xb],
pack [0x1],
pack [0x14]] [ pack [0x134c6cb2cb3ca200e4d43e04443e0498343e0981343e3800009b1baefff80c0c1438f022681f1c00e0f8e007007c7003c60000130acb2381040009856116470208ceceb09856591c08233ac09856591c0822705aaafd6aabf5aaafd6aabfd6aa96aabf6a0a0606],
pack [0x8000e4001ff00a1ff0668a1ff6580a3d471a35400000ffffc282ab07ff80141ea38018f51c00c07a8e00372000004400080c5100002204401018a231314c022000406288c5300220004062898a0000000000000000000000000000000000a06050]] [ pack [0x67f00000],
pack [0xe000040800000],
pack [0x1800000000000]])) (inflate 4054 1317 (minus hi lo) (lookup2 1317 7 193 11 [ pack [0x73],
pack [0x6b],
pack [0x3d],
pack [0x0],
pack [0x20],
pack [0x1f],
pack [0x40],
pack [0x3f]] [ pack [0x555],
pack [0x357],
pack [0x6ad],
pack [0x0],
pack [0x7b8],
pack [0x9a],
pack [0x1c],
pack [0x763]] [ pack [0x1bfe080000f84381095c408199070ee67330008227087101225733999fc4133bd3f308c77808410d000a0457375309b9bdf921c5900a7f043efbdebeb815397ff27f4fe41ef7afae0527bffcc60f3fdc249397bfce0fc0e998004fc0e203f039980273eff807e0603ec00248df9f666060060010408290467e069cffc7efcecfc0ccfce0278b8490e623ffc7c2dc09228e3c7fd787b8ffaf0c61ff5fb8dffe0703fe0fb86],
pack [0x1e47f7ffffffdfdfed7a3ab1200ffe301c403008280400e9207980e207fc415075040100107930264e62128e30780404875073ffd930a58902abc9aaca8702b1ef3ff4b103f16a7261c03ebdcc0001e18180322cd01fc00ff8000fcc0e20f003f8003fe00081e001b38061e00f3989e00060000f0020e0041e606ff1007f9c73cc03ccce1e38d9c00e0ce2047c8ec78028e4f802891d70050208e00a3d11c01c71c0023d08],
pack [0x47e800000fa01802000058319070f84433cf882c6b2000300dc22198004143000431cc4400861090020100737e2b3e100c121c59cfa58f03efcdebeb8703fbff2014b102737afae1c0767ff0000c7dc3c03fb67ce3c00ffe01cfc00040f003fe01a722c0f1e000038001e00f39e9f80187830fe074e00e7e0009c100479c73c00000001e0041c004602207c7d207803c44c0028f8400051f08000a2411c00380001f0408]] [ pack [0x1f8feab39c0604000000680000000ffffc03be0181f600a5f],
pack [0x6030000000000000000000000000c7f8f2c41ffe409fcfc0],
pack [0x1f8f176f8000080400001008001800000320000064000c240],
pack [0x700000000000000000000000000000000000c0000600038]]))); let yx := (inflate 4054 1317 (minus hi lo) (lookup2 1317 7 304 10 [ pack [0x0],
pack [0x72],
pack [0xd],
pack [0x0],
pack [0x29],
pack [0x47],
pack [0x5c],
pack [0x22]] [ pack [0x26],
pack [0x349],
pack [0xfe],
pack [0x200],
pack [0x31d],
pack [0x1f2],
pack [0x113],
pack [0x2ec]] [ pack [0x1667f7ff7fdfdedfad7ebfb9b99c7efc56730008286002adb0dde2b39e7c41635916ff9fe55dfcbf9e729e9f737c201f159d539fd900a7a9ffefedebeb8743b3ef39f495befb7afae1d07f7dc45f43fdc3c83b3f711ff0cff8181ff0cc0afc33f81837a41a83f86183e0f9e42fac1de0600004cf0124e8451f866de3684fd69bf0c30f0f9e42e9c84d0aa6d44c9f4790aad6a96ad926d2d5b24ca5ab66994b54b54b42468c],
pack [0x9bfffffffafff7b57fed4a1891ffe265f433f882266a35182d132fa1e7c4123591f1e1fa5a1f8bf1600a3df700126a11591e3ff813f03b2fc0dbcc3630053460039e076fcef30d8c012694014607fe180093469500c3cfe019f9030fc8f0f3f819f98ec1b921e79b3ecfe04bde61606786667f005cc09698187e6376ccef38c30f30f0fe043a809698eeedccb3d4012d39b3b6c7862f6d8f0c6edb1e28ddb7db7db60c286],
pack [0x1e07f77fffffdbdfed6b3be1811ffe207c43fc08207e04ed80f103e21fe04103f024de1f867df8bf1e701e9a70003e001f0263ff81fc00c6bc0d8cc363000342ee3f8018bde330d8c000685de81f896180003428511c000e000180000c0000038001bff52cc80007ff8060000d20100007fe00000044000800006ffbb2669080000ffc0000008800080ef766631c40001080fdb11820fb623040f6c460806d9ed9ed804080]] [ pack [0xa87a5ef8fa38e3f9d43dc1c617a0be8fc27ffeeea8081c5d2e8de700fe80ba00090000000000],
pack [0x57f631f7e7fbd00c3bf82121ef5ffdfda0007d91d707d3b28d6300240000a0002b0000000000],
pack [0xfc00007c0000300c7e0c61e218a04203e20103bfff0017ffafec0018016145049491d9d3bccf],
pack [0x18000000000000000000000000000000000000000000000000000000000202040110]])); Veto.mk 4054 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x1,0xe,0x1],[0x0,0x0,0x0,0xf],[0xf,0xf,0x0,0x0],[0x1,0xe,0x0,0xf],[0xf,0x1,0x1,0xe],[0x4,0xa,0x7,0x0],[0xe,0xf,0xe,0x0]] [62, 66]) (let caps := (lookup2 1911 7 276 14 [ pack [0x25],
pack [0xa],
pack [0x1],
pack [0x7f],
pack [0x1],
pack [0x21],
pack [0x8],
pack [0x1],
pack [0x69],
pack [0x1]] [ pack [0x2c60],
pack [0xc70],
pack [0xc00],
pack [0x2270],
pack [0x0],
pack [0x79c],
pack [0x164a],
pack [0x1788],
pack [0x21d7],
pack [0x100]] [ pack [0x37a837bef3b2d8857fdef753380003e7df00030f9fbef800df8ee80000ffe98dd270300030ecf6edf001f7e1e00001ffdc63c670c65df1258198000007ffd0c19a01ffee1838b000f5ebe007fe2aa07af97ffc0bf8e902c3008e803ffa1603d9bffde5f8e902c3008eb613bffaf796586018ec74f81e1f77df000076ff8ee80000006beff878001ec0000041c3d7f5f03fff85541eb5403a0e8f1d1cf03e7ffddff83bc3bd51866199d0aad607bfff37fe0ec010ec1fffd42c0dac3bc3b68b05c173aa16b40f7fff4ffc1d8021da82ee8761d8030ec3b55700d800055601b0000aa806c0002aadb6aaaaaa8000007f],
pack [0x47d4473cfb8404107f9ce75bb8001c10201000f06041000020311080000016722370b2000f1301020000080e11000000239c24152851c6c585d910000000262c64000010e3c4b0050a0400000145403a797ffc83702920c90e048000016901d9bffce1f02920c90e08b613bffa73861961d04844f820e0e0301040a120311080882050900384404004402240342d0280040468a81eb6a645f141008000158e9ff6fa33e33d60481e0029152803fbf2dcaa8ac398ac081022d20dae33e336908238805069480dfee5f2590d8730da82eec570d8738ae1b7f70ed87077de1db0e0eef876c383aaadb6aaaafe8707077f],
pack [0x61f8760c3b8000007f8421533800200800060000000000010040000880000000027030c000000810000200100011000000000461ce5873658198011800000912000000010400b002001000000090027af07ffc8b80c922ca8e0a8000048013d0bffde580c922ca8e06b641bffaf7965911c0a834f80100681006002820400008030044800400041ec005004008050880040412005eb419800031e263002bf17e29c00bc0bd4e31806606400005c4cdeb5404e3904c081009002dac0bc0b6e478060c0580000e8d1abda411c7211a92ee82611c7304c237f48e147473dd1c28e8e6fc70a3a38aadb6aaaafec747470f]] [ pack [0xcf021f088fc10825488126481144e880047ffe2907fa1bc27ec37847bfe6ac00000e0],
pack [0x10a203088dc04c0a12a91114580302c8c440403af81fe40b01fc9e4841e6ac15400e0],
pack [0x203f77dbf00c00000c00001580000007fbe01f801e0c0003c00000000000000000],
pack [0x1c000c9043000000000000014000000380000001800000180000002000001540000]]); let marked := pack [0x80000500000000000000000000000000000000000000000000000000000000000000000000000000000000000500005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1911 [caps.take 5,caps.drop 5] (inflate 1911 1307 (pack [0x77fc77befbb6dc9507def70bb8003fffff1603fffffff801fffff88880fffffff370b2c03ffffffff003fffff11101ffffffe675ee0df7e085d9111807fffffffe01fffffffcb007ffffe007ffffe27af97ffc8bf8e922cb8e8e803fffff13d9bffde5f8e922cb8e8eb653bffaf7965971d8ec74803fff9fef1640dfdffff8888b203f7ffffc445ec4452241fffaff703bfbfffc5eb7fffffffefffff03ffffffffa3be3bd7ffffffffffffe07fffffffe8ee398ec17effffe2dae3be3b6fffffffffffffc0ffffffffd1dc731da92eec771dc738ee3b7f78edc7477df1db8e8eefc76e3a3aaadb6aaaafec747477f]) [ pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7f00000260623c03f7fefe7fffeffffffe0003ff80001dffffeefdffff8000ffe00007f87c00007ffe00000fff00000ffff6bffc001efeff9fff000e7fe000f77fcfffe001c07fe80001c3ce3fff9f9ffff80001fffe00006027fff7b3fff000181ffffffff1d9c7fffff77f7dfd8775ed79b800003fff80000e81d7ff8000c1dfd8beafa9f7000007fff00001d03a183d741f5d307f800c1fc0060fc00460444080078],
pack [0x7ffffffffffffffffffffff3ffffff1ffbfffffcffffffe7ffffffc7f7fffffcffffffffffffffbfe3ffffffcffffffffffffff7fffffbeffffffffffdfffffdf7ffffffffffdf7ffffffffffffffffcffefffff3fdfffffffdfffffffffdffffffffffcfe3ffffeffffffffef8dfffffe7f17fffffffefffff5febff7fffffef8dfffffcfe1fffffffefffffe7fcfffeb9ff2e7fffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffdf3ffffff1fe3fffefcffffffe7ffffffc7c7ffff7cfffff8007fffffafe3fffff7cfffffffffff7fc7ffe1000c218083f071ffff08061010107e0f80628000fc007ffffffcffefffff3fdfffffffdfffffffffdffffffff3fffe3ffefeffff8ffc6d8dfff9f7ff17fffff3f8fffff5febff7fffffed8dfff37ffe1fffff9f8fffffe7fcfffeb9ff2e7fffffffffffffffffffffffffffffff],
pack [0xc03fff8f8d03fff0e1c3ce0c1c30f3fffff3ffffffc01c1c1e1c3c3870f0830e31e6ff82e1fc7ffff7eff83070c3c070e1efffdfdefddbe07a7b0f8e1c3c07ecb01f46e1ac76df7ffc83fd3038787367dffffad061f8781533070f0edfbfdfc4580b82e16b85adc0707e13db7b463fcff3fff7fffdffffbfffc1fc187c3c25b7b44158560efc3dee0707e13da875849fea0ffa8c413e13009f0900f00a18223078064],
pack [0x1f3b7ffffffcbffc001c3bad03938ee81c3ba10326375dda0391c3bafffffcfffffff587bd1dfa501c8e1ddfffffffe00e1dd03877400fb56bf62f0b7ff7fef6dbffaecf61f36dbf7fde436f8e07476b10371dd0cdbffffe8aa8c0e8ed206c77432714751cd4735b380e71cbb6f6b08a1a866f1ddecc0738e5db436beff7fe136f6a37cff3fff7ffffbfffbffff83f4256fe0dbf8320a1f090f008c09f0906110c07852],
pack [0x7ffffffffffffffffffffff3ffffffffffffffffffffffe7ffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffff3fffffffffdffffffffffffffffff3fffffffeffffffffffed8ffff9f7fffffffffffffffff5febffffffffed8ffff37fffffffffffffffffe7fcfffeb9ff2e7c0e1e0107050f83050f8818883007b1],
pack [0x3f5ffff8fffc7ffffffffff3ffffffffffffffffffffffe7ffffffffffffffffffffffffffffffbffffffffffffffffefbf7fffeddfffffffefffdfffff6efffffffffffbffffffffffffffffffffffcffffffff3fffffffffdfafbfbffffaddfdfaabdaf77bddefd5fbff7fff9f9f75ed7bbab77bffffd5bf7fffffffd6effff9fdbeafabf756ef7ffffab7effffffffffff7ffffffffffffffffffffffaafffffffff],
pack [0x7ffffff87fbffffff37efffffffffffb7effffffffffddfffdfefdfefbf7fffffffff7ddffb5ffffffb76efffff7ddefffffffffffffffb57fffffffffffffffecbfffffffffffe8ffffffffdedfdfffb6ff7ffff5effbfffffbffffffffffffffef75fd7ef5fbdf7bbff7fffffffabadeb77f7fffdddffbffffffffffffffffffff575bd6effdfffebf7fefffffff3ffffffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1911 8 (marked) [ pack [0xff],
pack [0x0],
pack [0xff],
pack [0x0]]),(inflate 1911 8 (marked) [ pack [0x0],
pack [0xff],
pack [0x0],
pack [0x0]])] (inflate 1911 8 (marked) [ pack [0xff],
pack [0xff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0xff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 617 33 (pack [0x2104408000000000000200000000001004080000000180000000000000200000000001c0000000440000000400000a000600000000000000000800000000000e0000001000400100040404001]) [pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1fffffff],
pack [0x1fffffff],
pack [0x1e0000000],
pack [0x1ffff0000],
pack [0x1e000ffc0],
pack [0x1e0000000],
pack [0x1e0000000],
pack [0x1e0000000],
pack [0x1e0000000],
pack [0x1f71ee3e],
pack [0xbefffffd],
pack [0x5dcdd9bb],
pack [0x1babb577],
pack [0x179772ef],
pack [0x1efffffdf],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffc0],
pack [0x1e0000000],
pack [0x13f81f03f],
pack [0xdfffffff],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff]]; compactArchive 11 617 [rows[0]?.getD 0,
rows[1]?.getD 0,
rows[2]?.getD 0,
rows[3]?.getD 0,
rows[4]?.getD 0,
0,
rows[5]?.getD 0,
rows[6]?.getD 0,
0,
rows[7]?.getD 0,
rows[8]?.getD 0,
rows[9]?.getD 0,
0,
0,
0,
rows[10]?.getD 0,
rows[11]?.getD 0,
0,
0,
0,
0,
rows[12]?.getD 0,
rows[13]?.getD 0,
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
0,
0,
pack [0x1010822041fffff000000107ff8000000c02079ffffffeffe00083ff0000000083f800003f1fffff23fff80003f00001ffffff0003ffffe0000000001fe0000001f7ffffe7801e0078022223fff],
pack [0xf08600601fff00ffff00007007fff800071e01ff00000ffffff03f0ffe01fff0387ff00f81ff000c3ffc7ffe38fffc7ff01fffffbfffe1fffff07ffde1fffff01efffc01ffffffffffffffffff],
pack [0x600000000000c0000000000600270e0000c00007fffff4000c01e1fff400600f038800f00c0000000000000020001ffffe0000018000087ff0018000081c400201040010004003c3d000],
pack [0x8411102000000fff83fcf7ffffffffe100005c03fe00001ff820003f01ffff3bf9ffff805c00f0100007ff1ffffff9c0e000ff00000007fff07fffbff7fffffc03c01e003c00f0fffd1110f00],
pack [0x4208881ffffffffffffc08007ffc1fe08000238001fe7fffff1fff3ffffff80401f80f4023800f0bfffffffc0ffe38381dfffff7fffff7fffffff80007fff07a003c01e003ffff03c088880f0],
pack [0x1fffffffffff8ffffc7ffff8ffffe3ffffffffe07fffff7fffffff8ff8fffffffc7fc7ff3fe07ffffffe3ff8fc7ff1fe07ffffffefffe1efff0fffff61efff0fffd803ffffffc00f003c444400f],
pack [0x1ffffffffe007ff003ffffffff801fffffffffffffffff800007fc7fc7ffe007fffe3ffffffffffffc01f807fff00ffffffe0000fc001ff800fff807fff800fffffffffffffffffffffffffffff],
0,
0,
pack [0x104002180480e0003000c80700018010000000201006018003648000118002e40000800004088020124300248600000010086010011041e80443011041e80403620310400100040022223000],
pack [0x80040419c000400000882e040000044120d9f000900810000004000001000004000008000800800051882248104490724028c449a87001a18080224c01a1808072c02001a622988a623ffff888],
pack [0x40000418a4022010240425220081202124d1a9240804190040440008008040440040040e08004008400000000000004000000001e40000100040000e001000400380100091124449113c3c2444],
pack [0x62088840380180c100200010060001088000280040300c03008c04240083800020240405320044089c01021002600080804e200227c88080402130a8909e40a40110088008002084011110200],
pack [0x12bdb73000060040300011000e018800840200410038080380e00022028040609911100203490022305c00b00001042010102e161617c4505e20908004404020120088044000a10000808888020],
pack [0x1fffff878735012ca8260a300d654130527df9802434254b52d24100d04413524006822010802200c43410504820a096024a1a0a4e0cc0082602805260082602809800a01840000200084444002],
pack [0x7affeffefbfffdfdfffbdfffefed962fffffefdeb6edbfbfff3fffeebfbff9ffffff7fffff3beffffffffffff9fffff1f9e1fabfe7f5ff7fcf1fe7f5ff7fc3ffdfe7bfdeff7bfc0000fff],
pack [0x1ffffffffedbfff75ffffffff7baffffffffffffffdffffdff7ffffffffffdffffffffffffffffffffe3ffcfffff9ffffffdf7fffdf97fffebffffffffffebfff9fffffffffffffffffffffffff],
0,
rows[27]?.getD 0,
0,
0,
0,
0,
rows[28]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[29]?.getD 0,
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
0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[30]?.getD 0,
rows[31]?.getD 0,
0,
0,
0,
rows[32]?.getD 0,
rows[33]?.getD 0,
0,
0,
0,
pack [0x1fdefbb87e000000000001f8000000000f8307e0000000fffffffc0000001ffffc000000ffe0000038000000000000040003fffffc000000000007ffe000000007f80000080020008003c3c2000],
pack [0x601fffffffffffc07ffffffffe070e01ffffffe7fffff03ffffffffff03ffffff381fffffc3fffffffffffffbfffdffffe3ffffffffffffff1ffffffff9c7fffff7ffdfff7ffc3c3dfff],
0,
0,
0,
pack [0x1edefbb871ff6feffb6ff98eff7fdb7fcdc2847b6ffdfcffdff6bb6eb6dddff6b775b6eef67b6eeebbe1b7c6db6f8db3b6dbf0f8c3f81ddfe0eef7c61ddfe0eef787bbbdd77b9dee77b83c3deee],
pack [0x2104418e0000000000027000000000120d1b800000010000004400000000004800000001800000041c00300000600400000e061e07c0001e000030e0001e0000380000080020008003c3c2000],
0,
0,
0,
pack [0x1ffffc3d7fffffffffffffffffffffffffebd7ffffffffffffffffffffffffffffffffffffffffffc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1c00300000600000000e060207c0001e00003000001e00000000000000000000000000000],
pack [0x1ffffc3d7fffffffffffffffffffffffffebd7ffffffffffffffffffffffffffffffffffffffffffc3e3ffcfffff9ffffffff1f9fdf83fffe1ffffcfffffe1fffffffffffffffffffffffffffff],
pack [0x1ffffc3d7fffffffffffffffffffffffffebd7ffffffffffffffffffffffffffffffffffffffffffc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffffc3d7fffffffffffffffffffffffffebd7ffffffffffffffffffffffffffffffffffffffffffc3e3ffcfffff9ffffffff1f9fdf83fffe1ffffcfffffe1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3ffcfffff9ffffffff1f9fdf83fffe1ffffcfffffe1fffffffffffffffffffffffffffff],
pack [0x7c0001e00000000001e00000000000000000000000000000],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3ffcfffff9ffffffff1f9fdf83fffe1ffffcfffffe1fffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3ffcfffff9ffffffff1f9fdffffffffffffcffffffffffffffffffffffffffffffffffff],
pack [0x1fffffbd7fffffffffffffffffffffffffebd7fffffffffffffffffffffffffffffffffffffffffffbe3ffcfffff9ffffffff1f9fdf83fffe1ffffcfffffe1fffffffffffffffffffffffffffff],
pack [0x1ff8ffffc03fc00ffffe01fe000000003fffe7ffff8000000001ff8000000000000000003fe07f8000ff0000001ffff03ffe007ff0007f80007ff00000000000000000000000000000],
pack [0x3c28000000000000000000000000014280000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000000000000000000],
0,
0,
pack [0x11ffc000fff6feffb6ff876ff7fdb7fc241839b6ffdfcffdff6b89149223ff6b48a4911f664911143e1b7c6db6f8db7b6dbf0f8c007e2201f110fc602201f110f8044422084421108440000111],
pack [0x1ffc000fff6feffb6ff876ff7fdb7fc241839b6ffdfc7fdff6000000001ff6000000003000000003fdb7f6db6fedb7b6d9fefec207c0001e0007f600001e00018000000000000000000000000],
pack [0x1ffc000fff6feffb6ff876ff7fdb7fc241839b6ffdfc7fdff6000000001ff6000000003000000003fdb7f6db6fedb7b6d9fefec207c0001e0007f600001e00018000000000000000000000000],
pack [0x1ffc000fff6feffb6ff876ff7fdb7fc241839b6ffdfc7fdff6000000001ff6000000003000000003fdb7f6db6fedb7b6d9fefec207c0001e0007f600001e00018000000000000000000000000],
pack [0x1ffc000fff6feffb6ff876ff7fdb7fc241839b6ffdfc7fdff6000000001ff6000000003000000003fdb7f6db6fedb7b6d9fefec207c0001e0007f600001e00018000000000000000000000000],
pack [0x1fe003fff000901004900789008024803dbe7c64900203802009ffffffffe009ffffffffcffffffffc02480924901248492601013df83fffe1fff809ffffe1fffe7ffffffffffffffffffffffff],
0,
0,
rows[34]?.getD 0,
rows[35]?.getD 0,
0,
0,
rows[36]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 76 77) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x17b8d2352b44f32929489e6b6e663ecc8cd4b9c6a74a517b54a3daa7569799494a44f35aaedd99f3719b94eaaa965ed528f32929489f6b539b8bd8919a17b8d52ea568af32caa5233cd6dccc7d9919a9738d4e94a2f694a1ed51aad2799494a44f35aaedd99f334635946a955264f694a1e65252913cd6dccc7d9919a97b8d52ea568af32caa5233cd6dccc7d9919a97b8d2352b44f6953b0a1d852ec297695527b0240762492ec4925dedced2a7695bb4addedced2a7695bb4adda5549ed2aa4f32929489f6b539b8bd88434e88b99a31aca354aa932799494a44f35b7331f6638d3aaae6e33729d5552cbccb2a948cf35b7331f6638d3aaae6e32c4eaaa94b,0xee7554ba95b8af798e34f555ee354ba95a2bccb2a95633cf6db5dbdce7ccccb329b9b8cdca7556a597b6a59e79a9b94eaaeb2cbee7554ba95b8af798e34f555ee354ba95a2bdd51eeaced163b62cf36e663ed2ad27b6d5b6f6abb4ab49e79a8d651aa5759327b948cd45ee7554ba95b8afb8d52ea568af3cd4dca75575965f73aaa5d4adc57b9c8cd65ee354ba95a2bec9551385f776d5cdf1becc8cda5ee354ba95a2bdb6adb79e6a35946a95d64c9ee5233517b9d552ea56e2bee354ba95a2bcf353729d55d6597dceaa9752b715ee7233597b8d52ea568af6abb54a3daa7569799494a44f35aaedd99f37196275554a5ed528f32929489f6b539b8bd8919a,0x39bec5ee5233517b9d552ea56e2bccca2cca573dcf7b8d52ea568af3cd46b28d52bac993de210d3d117b9d552ea56e2bee354ba95a2bcc98aa2ac31e7b66d3abdcb2f3328b3295ccd18d651aa56a4c9eda9679e6a35946a95d64c9ef10869e88bdceaa9752b715f71aa5d4ad15d36b37accf68b1eeec6f8dddc5ced8b3b7b6ae6e3768b1db1679b7331f694b0f6abb6a59eda9d5b2f3cd46b28d52bac993cf353729d55d65979b8cdca7556a597b6a756cbcf351aca354aeb264f3cd4dca75575965e6e33729d55a965ed2961ed573cd4dca75575965e65954ab19f9d5b736e8fdceaa9752b715ee72335973332cca6e7b9ef71aa5d4ad15e79a9b94eaaeb2cb,0x2c76c59e6dccc7bd976ddb1679b6bb7673d8a6c5368b1dd458fb6ae6e3768b0eee2e7db57371bb458ed8b3cdb998f75163b62cfb6ae6e3777173b62cfb6ae6e37badb77b3e7b458edcd8dd8b9ed9bdce7b62ceadb9b6bb7673d36b37accf68b1dd458f77637c6ed8b3b7b6ae6e3768b0ed8b3ed4e6e2f6a963daaeda967576d4ead979938952b52a4fcdad576fd667cf351aca354aeb264f3cd4dca75575965e664d2d9d596e495ef7bdcdc66e53aab52cbdb51aad93cf351aca354aeb264f3cd4dca75575965e6e33729d55a965eda8d56c9e79a8d651aa57593279e6a6e53aabacb2f3719b94eaad4b2f6a963daae79a8d651aa575932799315455863fb9b5,0x43991559ec9551217992ab3b0498f64aa890bcc9c4a95a9527d8248e72caa5233ec9551385f7ad576f667ecc8cda5ee354ba95a2bcf351aca354aeb264f72919a8bdceaa9752b715f71aa5d4ad15e79a9b94eaaeb2cbee7554ba95b8af73919acbdc6a9752b457b55dd52583060c4decf9768b1cf6caf72cbe75635a3db16756dccda75765977b3e5da2c799b4eaecb2ef67cbb62cf3369d5d965cf6caf72cbb458ef25d27ceac6b47b62ceded4e6e2ed163bc9749e66d3abb2cbb458ed8b3cdb998f792e93b62cf3369d5d965decf9ed163cdb5dbb39ef67cf6c59e6daedd9cf3db37b9cf68b1fb9b1bb177b2edbb62cedcdb998f68b0ef65db79b6bb7673da,0x421a7a22f73aaa5d4adc57dc6a9752b4576166495a952768b1d85d86cc855863b10d82a5b048e65448768b1d824736552919e9d5d5297b55cdc79a9b94eaaeb2cbee39d552ea56e2bcf353729d55d6597a752b45ed52c79912cce72caa5233db53ab65e79a8d651aa57593279e6a6e53aabacb2f3719b94eaad4b2f6abb9497624a9760923d92aa242f324b33b12324f64aa890bcc98aa2ac31e6244939cb2a948cf32caa558cfbb6a73717998e34eaab9d16b131d4a9458f3cd4dca75575965f73aaa5d4adc57bcc71a7aaaf71aa5d4ad15eea8f754768b1d824736552919f71ceaa9752b715f71ceaa9752b715f73aaa5d4adc57b55dba9d627a752b45ec12,0x52aeb2cb9915633cf6cdee73ecc36968baea353b88b3977989eaab3313aaae66e53aab52cbdaaeea8ec5369693b458ec2cc855863b0b3099915633b048e6caa5233b0b324ad4a93b458ec4360a06c2ec3664558cec1239b2a948ced163b048e6caa5233d3abaa52f6abb753ac4f371e6a6e53aabacb2fb8e7554ba95b8af68b9aa52d54d5745ed2ad27b0491ce59549231ed2961e644b339cb2a92463db51aad93cf351aca354aeb264f3cd4dca75575965e6e33729d55a965ed577292ec0940ec1247b2554485ec08c039912ccf64aa890bccb2a95633cc24489cd262a8a431e64c5515618fbb6dcdc7ccc3469d52b9e5b967534a39e79a8d651aa5759327bc,0x989d52b98d651aa56a4c9cc26c2cc92b52a4ed163b0b3215618ec4360a96c123995121da2c3b04c7331545218ed163b048e6caa5233b4587b62ce6627555aaf3a955db8d4e57322ac67ddd8df1bdcea2b715dce1acbb30da5ed52ea568af6ab9e6a35946a95d64c9e79a9b94eaaeb2cbb14e79a8d651aa5759327dceaa9752b715d8a76924b097614b0973cd4dca75575965d8a6c53b6959f1cf695b8e79938952b52a4ed2d27604936cb6df756b73dd5adcda2c730544e6caa5233b458730566e662a8a431da2c7604939b2a948ced2d27b65b6e79a92bac993990ab0c79ed95ee5977889e88bb637661b4b45d751a9dc459cb9989d52b98d651aa56a4c9cf3,0xea56e2bee7554ba95b8af6a51c47b4a988f3ad5d673ad5d6732caa558ced163b048db167629b4b49da2c7309b0b3215618ec2cc8ab19d824736552919da2c768b1e6caa5233b6a5b2e6495a95279ed9bdce79989d52b55e752abb71a9cae79a9575965ccc4eaab99b94eaad4b2e6136166495a952768b1d886c140d859915633b048e6caa5233b458ec121cd954a46768b1d824736552919da2c7b62ce662754ad579d4aaedc6a72b990ab0c7ddd8df1bb94351773a8adc57b30da5ed52ea568af6ab9d4aeb399315455863b45876091b62cf3a95d66696cced163cd954a4676d4b64e6495a95279ed95ee5973cd495d64c9cd133313aaad579d4aaedc6a72b9,0xcd29b5762492eda967acc2d0ab9d4859949734a6d5cd336ae646959a26c2cd13344cd13696c536c59da5b4b6960c183139e6a6e53aabacb2fb9d552],
pack [0xf76af5596d3d7694ca674fd6d6fdefa5adf3bf57925bcf3eadddf1925673b4a6533a7eb5d6bf777e25ceda4a6e73cfab777694ca674ed6edbd7df5b5bef76af6b72da7b76967299d9fadadfbdf4b5be77eaf24b79e7d6ddef8cacacebb4a6533a7eb5d6bf777e5976f5ab2adcedd7d6ddeed2994ce9fadadfbdf4b5be776af6b72da7b76967299d9fadadfbdf4b5be776af5596d3d7c54febb7f5d9faecfc644d3eb6ef7d4dccfa9b99f5dbfbeffdf77efbbf5dbfbeffdf77efbbf5b3b6fad9db7694ca674ed6edbd7df5aeb5fbbbf2cbb7ad5956e76ebb4a6533a7eb6b7ef7d292d7e66fc4b9db494dce79da59ca6767eb6b7ef7d292d7e66fc4b9aa4a6e739,0xdb5cdadcb6afb7dca4b5fccddabdadcb69edda59ca73d9fbbafad7f7bdda5937a73f12e76d25379cf3ebef7fdce4eda4a6f9e79db5cdadcb6afb7dca4b5fccddabdadcb69edf77ffbbbfabbdeb7bfed6fdefad9edbeb77edfdb7eb67b6fdd65bd6acab7d76ebeddadf7ddb5cdadcb6afb76af6b72da7b7ee7276d2537cf3cedae6d6e5b57dbed5adf5ddabdadcb69edda5b95af6edddeededfdda5ade9ddabdadcb69edf5bbf6ff7596f5ab2adf5dbafb76b7df76d736b72dabeddabdadcb69edfb9c9db494df3cf3b6b9b5b96d5f6fb56b7d776af6b72da7b7db7eadddf1925673b4a6533a7eb5d6bf777e25cd5253739cfab777694ca674ed6edbd7df5b5be,0xdbd4befb76b7df76d736b72dabedda5ccde9e7fbfef6af6b72da7b7eeb2deb5655bebb75f76bad7f7776d736b72dabeddabdadcb69edda7572cebeafdeddedb7fbef7697337a79f965dbd6acab79dbafafbdff7596f5ab2adf5dbafbb5d6bfbbbb6b9b5b96d5f6ed5ed6e5b4f6de76afbbbbd5dedbbaf6fef76fbfadefff6f76f5fbd5def5bdff6b7ef7d6def7db7ebef7f8e4959e7eeb2deb5655bebb75fb9c9db494df3cf3f12e76d25379cf3e3925679fbacb7ad5956faedd7ee7276d2537cf3cfc4b9db494de73cfadbdefb6fee7276d2537cf3ced2ce539ecef676b7b8fbb6b9b5b96d5f6fb56b7d776964de9cff7fded5ed6e5b4f6fdce4eda4a6f9e79,0x77bd6f7fdadfbdeedfdbf5bdff5f5afddef6dfb6fd5def7efff6f76f5fbd5ef7bb7dfb7bb7afdeaef7adeffb5bf7bdfbffeb7bf6f76f5fbddbefeb7bf6f76f5fbeef6fcebbdeaef6b6b5f57df7757f7bdeb7bf5fff5f5afddede76afbbbbd5def7effeddd7b7f7adefff6f76f5fbd5ef7adefdbb6f5f7d5bbdf6dfafbdfafc724acf3f4ed6493cd9a779daeb5d9dddfbacb7ad5956faedd7ee7276d2537cf3cfd2a64d3f34cce49def7bf8973b6929bce79f2cacad75fbacb7ad5956faedd7ee7276d2537cf3cfc4b9db494de73cf965656bafdd65bd6acab7d76ebf7393b6929be79e7e25ceda4a6f39e7d5bbdf6dfdd65bd6acab7d76ebb4eae59d7d5d6d6e,0x7bb4e5d7d9db959dbb4cb9feadd6ecedcacedfa76b249e6cd3b56e6ec767299d9da5b95af6fddaeb5fdddda5ade9ddabdadcb69edfbacb7ad5956faedd7dbb5befbb6b9b5b96d5f6ed5ed6e5b4f6fdce4eda4a6f9e79db5cdadcb6afb7dab5bebbb57b5b96d3dbedbf6599efdfbebf5af7bd5defbdadfefbdbd9d7f3ef5bdfafffbbdb6fdf7bd6bdef577bf77b6dfbef7ad7bdeb7bfeef6dbf7defbdadfefbdeaef7bf7fff7b3afe7deb7bffdbb6f5f7abbdefdffffddedb7efbdeaef7adeffb5bf7bdfbfffeb7bfeef6dbf7def3aef7abbdfafad7eef79d77bd6f7fd7d6bf77beeeafef7bd5ded6d6beafbddbfb7eb7bfffb5bf7bd5ef7bb7f6ff5f5afddef5,0xd75afeeeedae6d6e5b57dbb57b5b96d3dbd5fd249e6cd3d5def57b55da59d7d5edbf5799eae6fd25673d5def57376b394cecef759ce73edbf897ce4eda4a6f9e79dabd736b72dabedfb9c9db494df3cf3bddb87cf89273f4aaebec767299d9f1c92b3cfdd65bd6acab7d76ebf7393b6929be79e7e25ceda4a6f39e7db7ef667d4de67d5b9bb3b72b3b7e92b9fea6792ecedcacedda7572cebeafd4ce4bb1d9ca6767696729cf67eeddb7efbf4a4b5f99bb667eaeae5cd3f57ee7276d2537cf3cedae6d6e5b57dbee525afe66ed5ed6e5b4f6fbb77ddbbd5def57376b394ceced5eb9b5b96d5f6ed5eb9b5b96d5f6edae6d6e5b57dbedbd6ed45ebbddb87cfab7,0xca6f9e79b4a73d9fbbabfbdeda57a7652eb9799af336dbdcabf99be957e66fd3b6929bce79f6dfbb7794bc4669eaef7abda59d7d5eafeafb4a73d9eae6ed67299d9eafe924f3669eaef7b6fd5ef7abdaaed29cf67ab9bb59ca6767abbdeae6ed67299d9deeb39ce7db7adda8bd7e25f393b6929be79e76af5cdadcb6afb74ed5396b5969c476f8c8cd3eadcdf8eda4599cf8c95afd2abaff1db48b339f2cacad75fbacb7ad5956faedd7ee7276d2537cf3cfc4b9db494de73cfb6fdeccfadbdefab737676e5676fad9edbf4aaebecedcacedda59ca73d9facce55da7d5cb33eaed3ab9675f57eddadf7dfa5596bf35bb49ecb39669ecfdd65bd6acab7d76ebee,0x4abf35bf5bd6acab79dbafabfabfa493cd9a7abbdeaf69675f57b6fd5e67ab9bf4959cf57bdeaeb76eae599f57abbdeae6ed67299d9eaf7beb7bfd2afccdd5bae56deaf65bdb694e7b3b775edfdb6b96d5f6f6abebb695e9ddb6b72da7b7db7f7596f5ab2adf5dbafdce4eda4a6f9e79edbfdd65bd6acab7d76ebb6b9b5b96d5f6f6dfd3733a67d767a67ee7276d2537cf3cf6dfb6febbb6eabfdf7755ff4ed6493cd9a7a9edbd4e4bd6fdbeddad5fb76b57f577b6af7eed67299d9eaf7b6af5cedd5cb33eaf577bd4e4bb59ca6767a9edbeb7edfdd655bebb75b4b3afabf7b5bfdf7bddabfbbb6aaed2bd3b2975cbccd799b6df4abf35bf5bd6acab79dbafb9,0x72dabeddb5cdadcb6afb7d6eeebbebb7d77eeb5f5feeb5f5f696729cf67abbdeae6f5bdfca5e2334f577beafeaf69675f57abda539ecf57376b394cecf1273d5deed67299d9e3959e7d249e6cd3f7757f7bdf4abf35bab75cadbd5ecb7b7dce537cf3cfa55f99bf4eda4a6f39e7d5fd5fd249e6cd3d5def6dfabdef57b4a73d9eae6ed67299d9eaef7abbddace533b3d5def57376b394cecf577beb7bfd2afcd6eadd72b6f57b2dedb4b3afabb775edfdedd7df6dae5b57db695e9ddb6b72da7b7db7f77af9fb4eae59d7d5eaf7bd5cdeb7bfeef5f3ec46767abbddace533b3cb2b5d7d249e6cd3f7b5bfdf7beeb2adf5dbafb5fe957e66eadd72b6f57b2dedf,0xfb73bcfd4dccfafbdfba5cd867b7d29bd3a7edcef3fb6779ed5ed3f6bfabfb5fed7fb5fddfb6fd6f7f77eefddfbf7efaff7393b6929be79e76d736b],
pack [0x320a9110650c20808221041254d46424a9b190549219431089448082121104041108289094b71328250202426610c42251208082210412493518849536320a90840ca182080408840824a9a8c849536320a924328621094440408242104041108289094b713281140402208cc20c210944410104420824a9a8c849536320a90840ca182080408840824a9a8c849536320a9110650c200010910848842442000001084a22109444212888488434621a310d188488434621a310d188422824211412080822104124935188484a5b899408a0201104661061040411082092a6a32121296e26504a040484cc2188201022102092a6a32121296e26504a0824266118,0x830442103281820c84a5ac4c82a4210328608201022040a1882296b08c824926a314128101213384310acb350c2020242658218830442103281820c84a5ac4c82a42103286080334019a22848a59a054d4642112090a66e5a01108448250c2010088232c10610c4a9b0c830442103281820a90840ca18286101012132c10c418221081940c10c4a9b0c82a4210328608202048104184889a830824a9a8c82a421032860853372d43080402208cb04184312a6c320c110840ca06082a421032860a184040484cb043106088420650304312a6c320a90840ca182011089448082121104041108289094b7132825041213308c42251208082210412493518849536,0x93670c4312a6c320c110840ca060824889a8c290a420a90840ca182861008044119608308321296b1320c110840ca06082a4210328608200408408050c408926b0862092226a30a045010088233841842b2cd43080402208cb0418419094b5899060884206503041521081943068b22cd89911424308d418464b1a2966920444d4611142452cd02a6a321094220110acb340208482286100804411960830a184040484cb043141281012133843100821208a184020110465820c286101012132c10c504a040484ce10c421284402286101012132c10c410081102050692a6cb1906088420650304312a6c3209249a8c5214841521081943050c2020242658218,0x50914b340a9a8c869acb452cd40452dc46444a2251142464b1a0444d461114223258d02226a3088a1229668153519192c68a59a0444d461192c68a59a0444d4610072d0228488a130711a618c3116b08c8a59b14940452dc4668b22cd8991142464b1a1846a0c22966920444d4611142229668124d4621128480442b2cd8a010424114400401080082a2c84a5aec4ca184020110465820c286101012132c10c51204493710c4a0884210a0940809099c218804082410a184020110465820c286101012132c10c504a040484ce10c40204120850c2010088232c106143080809099608628250202426708621128480450c2010088232c106104008108100a0e24,0x904408081020484104410108942408102420a200200840041044a2404040884082020481020c84a5ac4c824a9a8c82a421032860a184020110465820c218953619060884206503041521081943050c202024265821883044210328182189536190548420650c100880088c993249408a11114261889ac218c1a46946452cd8a4a01124dc4310228444509402249b8862045088a59a804493710c61889ac21888a121a6b2d8348d28c8a59a48124d4622284869acb5008926e21888a12296681535190d35968a59a804493710c408a122284a02296e2320450914b350114b71198622d6119114260e234c310d35968a59a48153519114221a6b2d40452dc4644,0x4252d626418221081940c10548420650c11031008400411142440840421081008894450888a24021211114244512002044205402ec231008a094c202024265821882ac110840ca060a184040484cb0431400c98c40000144082040404088408041090450c2010088232c106143080809099608628250202426708620110222210942211289020409082882081084482408102420820040840805108a09010102210208040881010c4926c314484a5b8990444808081850c0286101012132c10c418221081940c1064252d62641521081943040112008911424451200204420415608842065030415608842065030418221081940c1008a0065861400c98c4225,0x4265821884220406188b58464246a3220c0860900228010c8b58998916e26500809099c218804401120010000088a122042108100881884842204088a240040884088188042002088a122251142220420210881022289001022102228488a2400408840a805d8462011400cb0c28253080809099608620ab0442103281829106488c60325988400000108944a08020480440000051020814100409008804082410a184020110465820c286101012132c10c504a040484ce10c402204444212844225120408121042112094408204081024208201022040a208a04804010210804100204204010c4a9b0ca24114b7119049208206286050c2010088232c106106,0x48b71194010088233841862122062010800822284881084204022251142222890084844450888a120008108402228488a240040884088a108a59b122dc4cc918210ca80420c108440808611a8308608650304623619091a8c810840ca18201143080402208cb041850c202024265821888950c2010088232c10610608842065030444a02511222122122286101012132c10c444a22503292a29a1a3114d44004010800822120910a0914dcb41405010501404450908a0840040884088a1108a0840010210804450910a09001022102212088a6e5b0c21196083084210200c3113584310c8b58990a02123519106043048011400c48b711940100882338418618,0x40ca0608304421032818204a248909109128a30b028a30b020804088102228488a2452cd00080000445098848810842040220421102044512002044204000111424004088408084823100840040c3116b08cc48b711992304219500841830c2132c10c6245b89940202426708631091031008400411142444a2284440842204088a240040884088a12228480081108111424451200204420445088a59b122dc46648c108654021060842102008611a8308c46c321821940c1091a8c810840ca18201145185810400810810088a1111448a59a8a30b0200000222848008110810109043100840040c31135843186108cb041863098916e26648c108654021060c,0xa3231c21094442b2cd22488d2106631351c28c8c70a32638414c50c6122063098c2630918222514b34608c1183264c92543080809099608620c1108],
pack [0x8a850eee12e3a86f719cf50d280b141a500c54286d84b8d05032876d89cd437b8ce7a06b6840cca0da3dfdb191cf34140ca86f719cf50d3602c6834a018a850f7bc25c7a86fbc673ea1a50162834a018a850db0971a0b03343b77139d437b8ce7a06b6840cca0ee8fbfddc7239f3a0b03350dee339ea1a50162834a018a850f7bc25c7a86fbc673ea1a50162834a018a850eee12e3a1a39040c8206410321b9bbd05819a0b033416066820640012000900048206400120009000482c46d416236a86f719cf50d3602c6835b42066507747dfeee391cf9d437b8ce7a8694058a0d6d0819941b47bfb63239e6a1bef19cfa8694058a0d6d0819941b477db191ce6,0xa0fb3def097c7a135b421332a143def0971ea1bef19f3e8275dd084e72a1a6c058d06d1efed8c873cd04008413dbdfdb19279e6a0fb3def097c7a135b421332a143def0971e8008400421072840428280b141625b5048012200905896d413dbeff771c93cf9d03a500e2a0fb3def097c7a850f7bc25c7a09edefed8c93cf3507d9ef784be3d03a500e2a143def0971ea1bde27cf507a770178ea1a50162a143def0971e824009104f6fbfddc724f3e740e94038a83ecf7bc25f1ea143def0971e827b7bfb6324f3cd41f67bde12f8f40e94038a850f7bc25c7a00905032876d89cd437b8ce7a06b6840cca0da3bed8c8e734140ca86f719cf50d3602c6834a01,0x603be340e94038a83ecf7bc25f1ea1a770163a14852850f7bc25c7a09edf7fbb8e49e7ce84d6d084cca83ecf7bc25f1ea143def0971ea1bfbc73e7f413af76184e79a869dc058e83ba3eff771c873e741002104f6fbfddc724f3e7426b684266541f67bde12f8f50a1ef784b8f70cd116665083960f40bc74180c210109283b80b1d083942021414058a0b039a0090400843db6279a09edf7fbb8e49e7ce827b7bfb6324f3cd06d1efed8c873cd0f6d89e6827b7dfeee39279f3a09edefed8c93cf341b47bfb6321cf3416073401209edefed8c93cf350df78cf9f5c1e94077c541f67bde12f8f40e94038a869b01634290a50a1ef784b8f413dbdfdb19279e6,0xe5080850501628901244202103ba10339402201108394180c283b80b1d0839a0c06141dc058e841ca1010a0a02c5060308404283b80b1d060308404283b80b1d000911d072841cbc1e81bc684e884e7284042a4903ba1033970cd11666508394180c307a05e3a10109283b80b1d0839a1010a0d80b1a0a072802410021521edb13cd037fb9ed7bf7ac335b4237332827b7dfeee39279f3a09edefed8c93cf340d7bb0c0cf371b6a52948368f7f6c6439e687b7713ce827b7dfeee39279f3a09edefed8c93cf341b47bfb6321cf343dbb89e7413dbeff771c93cf9d04f6f7f6c649e79a0da3dfdb190e79a0a072802413dbeff771c93cf9d437f78e7cfeb83d3,0xe543387ca23de273d4330f905039511ef139e81bfdcf6bdfbd42819518fbc673ea1bde27cf6135b421332a1a50162a143def0971e827b7dfeee39279f3a074a01c541f67bde12f8f50a1ef784b8f413dbdfdb19279e6a0fb3def097c7a074a01c54287bde12e3d0048186681020444741cd083942746139e6f07a06f14202152481eec3033cd1d073420e503dd860679a3a0e68404207bb0c0cf342746139e6841ca240491e0f40de2840424a0d80b1a107289012440f761819e6841ca1010a0a02c51202488404207bb0c0cf34741ca107281dd0819ca3a0e5080840ee840ce509d109ce50839783d0378d120248840424a0a02c50839a24049103ba1033942,0xada10999507d9ef784be3d4287bde12e3d0820cf6bdfbd0839420c22618e7cfe804420e6841950d89cd0839420ca87de339f5803739cd00483693dbdfdb19279e6a143ecf7bc25f1e827b7bfb6324f3cd70077e34365ed03745e518fbc673e87b6c4f3413dbeff771c93cf9d04f6f7f6c649e79a0da3dfdb190e79a0090019a0b039a0a065447bc4e7a06d17905896d511ef139ea1bfbc73e7f40b11b5463ef19cfa86fbc67cfb03a6c038d035b42066543b87f7f7872e3fa09edefed8c93cf3507d9ef784be3d09ada1099950a1ef784b8f400ca00650839420ca87de339f50a1f67bde12f8f50a1f67bde12f8f507d9ef784be3d004b803bf1d70077e34140,0xb19279e6c319f3ec2744273961a058bbc3f61e6fdddffd13442665068819940f7f6c6439e6802400ca23519bde841ca10618e7cfe841040c319f3e841950fbc673e841067b5efde841ca0110839a1061130c67cfa106543ef19cfa1072841950fbc673eb006e739a00970077e3a0da4f6f7f6c649e79a850fb3def097c7afde3f6f7be1fbfef43737bd05032831fd9a77b4372f740dd179063fb34ef687b7713ce827b7dfeee39279f3a09edefed8c93cf341b47bfb6321cf3401200334160734140ca88f789cf41625b503745e511ef139ea1bef19f3e81711baa38fef1ce7f50dfde39f3fb03a500e281aee840ce54361f7de1971f413dbeff771c93cf9d09,0x3440ce503eff771c873e7410210419ed7bf7a10728418639f3fa0110839a1065436273420e6841ca87f78e73fa1072841950fbc673e841cd840420d10332ae27d8f257dbff3d8633e7dc1e8178ec1f612f8f41d01c5868162a0f7bc25c7a00904f6fbfddc724f3e7413dbdfdb19279e6804413dbeff771c93cf9d41f67bde12f8f40220c0cd19a081919a09edefed8c93cf3402201104069314200098a1037fb9ed7bf7a125b5091b508024503c2f940f0be420e5841e750fbc673e841cd841e750fef1ce7f420e5091b543ef19cfa125b584012213d8e49e7cec31cf9fd84e8c273cd1344266585130d02c5de1fb0f37eeeffe83440ce503eff771c873e7427,0xbc25f1ea0fb3def097c7a0819465040c8ca01c84f201c84f286fbc67cfa107284194202111a8cdef420e50408418639f3fa10618cf9f420ca87de339f465ed083950fbc673e8f6279a0cf6bdfbd84e884e7283440ce55c4fb1e4afb7fe7a13d8c93cf341a2066503dfdb190e79a0810820cf6bdfbd083940221073420c319f3e841950fbc673e841ca1072a1f78ce7d0839420ca87de339f420e5840420d103395713ec792bedff9ec31cf9fdc1e8178e83a038b07d84be3d868162a0f7bc25c7a00900e4279437f78e7cfe841cd08328404201c84f319befa1072a1f78ce7d1ec4f3a0cf6bdfbd84e8c273cd09ec724f3e7408106881995713ec792bedff9e8,0x809c0320b03341002141a707d9403de02c7a02700c80980650a02c810210408102040810020110808400801002040811104f6f7f6c649e79a83ecf7]]; let ends := pivots (width 18908) 15 baseCode; let startsPilot := (width 18908) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 18908 startsPilot (fun x => ([ pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7fffdfbfffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffc79ffff7afffffcaf76f7ffffe527dff9ffdbcf5ffffffe7a0faf41fffc587e7a0f8ea7a00ffeffffffffffffffffff7fffccbc01b3e0e87ffe01b3e0e87fc03a01b732dccb733ffffccc],
pack [0xf28645f9e5fb005fffcfef3002fffe7f2fdf87fd138b19ef7ff6d00f9ba77ff5487cdd5ffffbb77c56c92cce92699d7fffcd67ffc03c01beb3a9bffe01beb5aafc9dfcefa7fe9ffa7fddddcccc],
pack [0x15f7bfb862200bf800077d1cbfc0003bed8238e906ff7e010040bc5f054fe100be781a7f0775a7ff3ae77ddb7efbb6f8dbff73bb6578ffe5e7f7fddb3fe5e7f7fed3fdffe59dd67759dc03fc777],
pack [0x38653149fc89233d289fe16919ed8a296022772e4342d2bdff1f45e35abf78fa2f1775abff0000000000000000000000000133ffe4dff178001fe4dff17e03fedfe48cd23348cfc000333],
pack [0x8624ce79fc7fe733efc030f4c7de294167fd7947c01cffbbcadd393d08a1e7feedf33aaf8a25408cd6092f4ebddf76f0743b7ce1dd8267814008647576f34af53fc20211fe3ff8f3332eeef8ff],
pack [0x1a9dd346e1bc050ee00282f0f19615601b75c782afc601ec5b12e26ce6759880c1268450c0c84480f68f6d3b14226896200a4080e8e8198f20cf6430e8980000843e00301ffe0cc0fe0f3733f83],
pack [0x7978cafed357d9f5cff29a9ecfad82067fdbcbda34ad2d1aff2fbbeca53bf97ddf2f1fddff3b8bef2797dd4f29fcb5a57591b33ff6d9fd7bac9ff6d9fd7f27ff5fe0003338cce03803338],
pack [0x1fdffbbeffd3fbf5dfff7ff8b7abfd7bfff7c7e02ed76f39b56d5b93f98a75a05027cc5500804488c56092cce82698960001b77f1dd9667beb309bf8e89beb50a83e20311ffff33fcccc3c03333],
pack [0x5002000002c040a20008007485402840000201fd12890c64a92004c04758a5f2ad813aaff15bb77028f6d3317d96769fffc4080e022998414cf6407176414af51c1dfcee0000cc033300000ccc],
pack [0x12ff9f8100000000000000000000000000081800000000800000a4200200000085002000c06a000038000000000000000002000000000000000000000000000000000000000000000003c3fc000]][x]?).getD 0) (groupPaths 7 (width 18908) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x1000000f9c001c000234004c000019e0f800132b0000000000000000f3c821c001c08700070000008438003810e000e00000f670007000808000000000264005800010100000000009c001c026400580000000101000000000404000003e7000700990016000000000000000007f9f38003800046800980000270007009900160000000000000000000000000000f9c001c000234004c0000138003804c800b00000001c000000000000030000000000000000000000000000c000000000000030000000000000000000000000000c0000000000000300000000000000000000000000000000000000000f000000000000000000000000000000000000000000,0x133002c023c004c000000000c475e0623b70000000000000000480c00000000000000000000000138003800846800980000270007009900160000000000021c70c1cb380000000000000000000271c00003072ce0000000000000000000000000000000000000009c700061c9b80000000000000000000000000000000000000000000000000000000000000e000c3937010e3800000006783e0000046a600000000000003cf00001008000000000438003810e000e00402000000000000020870007021c001c00000210e000e0438003800003d9c001c002020000000000008d00130040400000000027000700008d00130000004040000000010,0x258103801c000000000000004cac00000000001bf003f06fc00fc1bf003f06fc00fc1bf003f00004c0e0fff07ec1f80000000000000000000004e380000000000004a4a810cc850c00000000000271c0000000000254083c418c00000000000000001261a493000004b00034926000000000313ba818aeb41bf003f06fc00fc00c053b00001382c00000000000000421c001c08700070000000000000000012018000000000000000000000009c001c000234004c000004b000912600000000000313b9827200700df801f80080000018ae5c0000000008438003810e000e00000000000000000240300000000000000000000000138003804c800b00,0x3e63c00000000637e007e0df801f837e007e0ff07ec1f960587fe009693012600000000000000000000498201900b00000871c000000002425800024c000000000000000004b0207003800000000000000008d4c00000000307e58161ffe0fc0000000000000000021c702524c08034026000000000001212c00126000000000000]; let hi := pack [0xefd4708003e7c333f0cbe6b29fffe01f0703acd4fffba1ffffffc7f7043f0e33ee1838cfb067ffffe1c67dc30719f60cffff040f9f0cc97f6ef7fd0ffc01bf32547d2fedd0000ffff03e7c3301bf3274fdffffafefdffffffebfbf51c2000f9f0cc06fcc9d3f7ffffffffff57e802007cf8767e197cd453fffc0f9f0ec06fcc953f7ffffffffffffffffffff24c4003e7c3b3f0cbe6a29fffe07cf876037e64a9fbfffd1a7fbbbdfd9dfb89feeefdfa67ef69feeefdfa67ef61a7fbbbdfd9dfb89feeefdfa67ef69feeefdfa67ef61a7fbbbdfd9dfb89feeefdfa67ef69feeefdfa67ef6ff00ffff7bdef09feeefdfa677ee9feeefdfa677ee9feeefdfa677ee,0xfbffffffffeccffd2fdc3ffa3e1ffcdfd309884084c60077ffbfffffefbff87e2cfffd9bfffffefbffffe498807cf8767e187cd453fffc0f9f0ec067cc953f7fffffeede38f0e34c01d001ffffbbffffbbffd8e3fbbfc38d300743f5f5dffffdd7740f0feeffffeeffffeefff638fee8636441fdd0fd7d77ffff75dd03c3fbbffc1dffffddffffdd7740f0feeffffeefff1fdd0c6c882f1c7ba003ff807c1c0effb959ee87ffffff1fdc1000f96fe7bdff13ff01c67d830719f60c5bf9e80000000fffffc38cfb060e33ee19fffff8719f60c1c67dc33fffc103e7c3325fdbbdff43ff07c32f9a8a4bfb740003fffc0f9f0ccfc32f9aca7fffebfbf7ffffffaf,0xaffffffda7e687e03bbf9a4fccf7ffc0352a3e1f2af9a800efc07003bf01c00efc07003f702c00efc0700033f1f0007811e07f7f3fffefe7fff5ffffff81c664fccf7ffa3eb5b57eb3302f3ff9e3d359f300e3327e67bffd1abf743a073fff9be1e9acf99ffed9e5b6cf5fffb4fffcb6d9ebfffffffc24070213108000ffc07803ff02ff3fec6efffec7d3ffafffeffffffff0c33ec1838cfb867ffffafffeffffffc5f467ffe3beff7f37dfffff7ffd0367c333f0cbe6b29ffffb4fff6ed9febefbfffffc2407018dff8df007fe05c3fcfbf66131801dffbffffe1c67dc30619f60cfffff5fffffffbff8be8cfffc77dfefe6fbffffefffa06cf866037e64e9,0x7c19c3ffffffff9c019f00c007cc05001f3014007811e069fa7801ff696cfed9ebffc3fffbe5e79efff4b67cce6874b7f8838c183d359f31bda7fffdb3d7fff87fff5ffffffb4fd60fc07dbfc49f99efff87c32a283e55f350781a7e9e000f03bf9fffdf2f3cf7ffa0e3065adb3e57c83d17f341e9acf98ded3ffed9febfdefc3fff]; let ij := (mergePlanes (inflate 7183 1054 (minus lo hi) (lookup2 1054 1 348 5 [ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x1]] [ pack [0x17],
pack [0xf],
pack [0x0],
pack [0x1f],
pack [0xf],
pack [0x6],
pack [0x2],
pack [0x19]] [ pack [0x3fff7bd5ddcdedff74affffe000000000000005d7fffab8000000000002f7abde9bd76f6ef7affffae5b000188000c40000007ffffb7aededfffe00000000007fe317777fe000000003031ffffe0000000000000000000007000000000ffc000c0000000006030003c000000003fc0000000006030003c0000ff0000000000000000cccc]] [ pack [0xe01a40a0301f800000000000024090280c024000000000210a0a03006b40842802800a028000ccc00cc0000],
pack [0xed9800000000000000000000000000000000000000007e00000000000000000000000000000033300330000],
pack [0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 7183 4652 (minus hi lo) (lookup2 4652 7 1588 28 [ pack [0x2a],
pack [0x69],
pack [0xf],
pack [0x10],
pack [0x7f],
pack [0x7f],
pack [0x0],
pack [0x7f]] [ pack [0x6815516],
pack [0x6b59256],
pack [0x8c3df58],
pack [0x10820a1],
pack [0x36a2970],
pack [0x358d88d],
pack [0x2882882],
pack [0xc37d77d]] [ pack [0xffc007fffffe003ffffffff1dffffffffffffe3bfffff3e0fb37ffffffdffffa28bf5fff573fff7ffffff819f8e768cffffff814d933fffffc0326ccfffffffffffffffd267ffffffffffff8931ffff4ac39c01c054c969fffff1263fffeffc283fcc774517ebffffefe067c5bffff7f019756e6027073bc74fa5227f408c3f788001203f87efa561ce00e02a64b420102447f0fdfffbaeffffffffff499fffe2000240fe1fbe713833f03e09c4e0b3fffffd267fff90082913f87eff023e0f20039abfffffffc08a814c003c08f83c800e6affffffff567ffffffff023e0f2003022a053000d59ffffffffffffffffff9abfffffffc08a814e003567fffffff,0xcc000000068ff067e003f001fff800654001fcecac14fe8803ffe827ffd324824000847ff9327ff8327e003fffffffffffffff54fef341ffffca7f3b8e00001233007f46010f0d8060c00008fff306993d458fd7649ffff5fffffff37fffe09f986324ffffff039b267fffff34c7ffc12443fec0e1fe683033dafffff8931fffe00000347f9ff058effffd7f8367881915ffeffbfffffff033fafff8ef30c7c77ffc887fd81c3fcd06063b52020488fe1fbf05827ffffff0ff7e492e3f6ffeffffde77e3bc12443fe60381fe71382ffffffd267fff88081227f0fdebff9f27ff800ffe003ff800fffffffffffffffffffffffffffffecdfffb36001fbffe78f7,0x76993e401828024121ffc0403c0d8183001e003ffcffff1997fbb73f3e601f823fc306993d327e003fffffffffeffffffffffcffff820200537800fff3fffdfc8601fec007],
pack [0xffc007cffffe003e5c77f971dfe7ffff8efffe3bebfffffb9ffefffac28263ba28bf5faffffffffffc067019c7defffffc06701cbfffff019c073fffc804e2e771e9eea402601187ef0003f00010fdf5fcf9c01c0532ade4027e00221fbeffc2835cc774517ebffe039c065fffff80e7019fffe4027073bc74fa40257008c3f780000003f87efafe7ce00e029956f20100047f0fdfffba8ffff0009280010fde0000000961fbe79b932b00e091122dc8067e40243f790082013f87ef3fffdfddfff6768010000eaea0040000ffff7f77ffd9da0040003fffbf7cfff3fffdfddfffaba8010000fffefdf3ffffe666666676768013000eaea004c003fffbf7f7ff,0xbbfc0fd87f3ff067f66fffffff9800444101fce88c14ac0800824824824124827ffe007ffefffffeffffffffff29fcee387c00091b000668800a7f3b8e00091300067f4401fffe7ff3fffff7ff0f9f7ffd7fffd6fff83675de637bf36effffff9863fff780ce0397ffffc77f30c63bc12443fedfe7d661b12efd8013f00110fdffec00f9ff9ff05ffffe7fff8367801d15ffeffffef80e6032fffff8ef30c7c77824887fdbfcfacc3625dfb0020008fe1fbf05fffc1fafe0fd78000a3d6ffcfe3bde77e3bffe443fe69b89fe4448bf2019900243f780080026b0fdf35fffdffcfff97fffffffff000fffbf3c7bffe003e7ffff0012fffffffffe001fbffe78f7,0xd8166c00061c0000000007ffffffe7fcfffffffebffff7bfe6fbd48df35dfe07dffff9f66fecdfffffff3000242103f9a486a94810003ffe0ffffffaffffdeff3ff9bef5436],
pack [0xffc004f80ffe003ffc77fff1de7c055f8ef57e3bd59c4ffbfffe01354003e3bfffffff57031de0fe1e067819f8e7e3dffe06781cf9f7ff019c072e7dc400c0423008014000681187ef1003f60090fdfe071fffffffcdd600007ec0121fbc024002acc77fffffffff039e067c7bff80e701971ee20060211804000002b408c3f78800c013f87eff038fffffffe6eb000018027f0fdfffe7f970f1009f80010fde2010000fe1fbfc656fd4ff5ffeefda00025400043f780040002a87eff023ffff8ef022a053000c08a814c003c08ffffe3bc08a814c00302340a3000f023ffff8ef022a053000c08d028c003ffffffffff022a053800c08a814e00302340a3800,0xde3400000009f065e003f001dbf800254001a464ac147e8802002002000000000000007ff8327ff8327e003fff29b46e387c000008000068c00a6d1b8e00000000007f46010f001e00c00000f90006193fc58f7bbfe8163fde637bffeef9fffffeffffffc0cf039ffff3c77ff9fe3b803fffffa0b9bffe7ef35a9013f60190fde00000004f9ffff8efdfffff8163881d1effeffffffc0e7033fffe78eff9ffc77007fffff41737ffcfde2b5202300cfe1fbfff827a1fefd0ff78000a34a7fcfe3bfe7fe3bbefffffff67f6fffbbf6f3019700243f7980c0025f0fde2acffde27ffffffffeaffff0009ff89e843ffe0027c07ff001fffffd5fffe001389fe5087,0x7699000000080000000040403fc00003001e001fd47efffe6f7f40df3ef1a0003e4006003c007e003b7f00015200348a2a6794a9000202005378007f51fbfff3ff9bdfd037]] [ pack [0x3cf00fffe4d3787f97780f000f00fffaf91b01fe5de03c0f281ffe3cfffc03fe8c01ff4df3c07e1d0000400100001ff07f7a00003fe03c0367e0740018fbb01df77e0e2f311623fdefffe7fffe6f00d9f81d74ef08087fbc4ebaa00e9e03c056d7fdc00080003fc06001f7019f00a006fe01fcffc06fe12c198037800000120003fc00000f00033fffff3007fff00d96e001c0007e0017faca000cffe001ffffffddcbff870fffff4e5feb2f4eb58003c0070015d680080003f0c30fc30c3f0c3c0c0840f0f0f],
pack [0xfcf33cde00007e7f8881bf030f33cde000031bfe2206fc0fd71faffc0000ce5800672c01f3f3f800000000000001e80900018d9fd8198004800000e9d800301800000025311000090000600fd80f01f99800000707f7bfbc44a8800a07ffc077078500001ffccac0f06e5b03e5e7f60f000c0372cff979fdbfc07fffcf601edfcd94ffe7f0001ff13ca503f90a0c6016d8dec3ff8bd3aa580bd3bc01e00242940005ca007b00002800f96a2800b7b0068003ffffd40001ffff3ffffcfffff3fff0c0c1cfcfcfc],
pack [0x30cc0001b2c8780600640fcf0cc000506e7fe01801903f0d701afc300033001739800b20030061b80204001101c17f0781601c027e03c037e6041001800301bffff003b211623cb0ffff00fe00f00df9830000f0fffffbcfaa0800809ffc05e2f87c0029fff003f0ff208c0209f5ff0fffffc107f0827d7c24004ff3ff01ffff00300780f00030000a5cc06c0500d96e0003c0040001407ca000f01e001b283ffddcbff80f0010000501f2800020c034004fff47e8009ffc0000000000000000cfcf5f000000],
pack [0x60000000000000000000003000000000000ffe1fe0000000000000000010033861900004001000003f00012019fc7f9bc03666000e9d8fb80000000000000000000000067f006600000000074e807f7bfbc00123fc49000000000001ffc00000af060925bfda59cb90600120072f069672e5bffb780399ff3200197007fff0010213800cc00005002692000ffff81d39457b5d38ffe000200000022340003fffe074e0154d74e400c043ff80000297ff60000000000000000000303035000000],
pack [0x17780000f0000000000000005de0000028005000ffcc0000000000010c0c000000000000203be80900818c201800000000008a0007044000088101c41000000011108800180000000042800000000043041a200696000000007820016003000f0f600000000346f0ffedfc00000000d18000000006600cc03000fe000000130000a503f90a0c627fd8c000000a0000003e000000000240145127be2880000028000000f800bdc004800300000100060000000000000000000c0c0c0000000]]))); let yx := (inflate 7183 4652 (minus hi lo) (lookup2 4652 15 352 12 [ pack [0x2440],
pack [0x181f],
pack [0x7fe0],
pack [0x0],
pack [0x6aa9],
pack [0x7f6e],
pack [0x41d3],
pack [0x3e0c]] [ pack [0x570],
pack [0x6ee],
pack [0x9d9],
pack [0x620],
pack [0xfde],
pack [0x27b],
pack [0x1a],
pack [0xfe5]] [ pack [0xffc004fbdffe003e5b88ffe00265ef5f711ffc00619f63e09001ed384f825c42288001870b5ffe7fbd1ef019c1cc04209d1ef01402082747bc0710023a3de2e7ffdff61c3ef1b55810c8e5f81e2b02142c39c01c050c941d1ebf03e56043da4d03ff800ffffffe4e8ebc06018413a3ef018821180461a57fe7c783cff8fb80006011c3d5f0161f33cfffffffccf23c02387abe02c3ffa28a8d1c8ea260f2b02180430797c0002613033a02c0984a0b3a3eb1c3eac086010c1e5f000036ffdbddb7f677dfbcbcdceef5ef27b4dbff6f72cdd9df7ef2f37333b4789a4f6ffdbdc8273bbd7bf0fbccced1ec2cbfee6666667677dfbf63bceef5efc827333b47b209,0xc8000007864fe1abe193f311fff800654003fdffff7dffd8758ec8258ec3ec8271ee007ffcc47ff8007e623ffffbfcfffffc86227e03b87da37e7f7fffc6227603b87fe4010f0c0064cc4004ff0326623d4847d65015e144239c8010711fd00298628009a3de0380801f988730c4c447644202c0e1d66030258468f5f81f2b020003c0327f011ffbfff0104087eff01f9fafefe3b83a3ee0300003f001f9fd831827fffffd9fbffedffc3b5c0670fd7c058705310d7f9f70ff7fe1ff7f7a5d54c40ea2c0079a4420260381fe612820e8fa8c3eac086018c3ebe00003fc9f27fc800ffe003ff8000049ffff3538ffe99265efff4c92fc0075f0000013edffe851,0x6e19000b800000743b7becec3c0c0193311e622bfdff7b1897b98f1f354640013fc326623cc47e623ff30122431e3f9fddfafdd5b9030660537988fff7fffdf48601fec00f],
pack [0x1fecd8321fe166da5c770691dc010d568ee2823bc10c43e00ffe2410428023ba28800101020fe2febc0670184082e3df7c06701cb0d6df019c032c35880422a5f048f4041a800087ef2013f00d30d1c43879c01c010e1c04027e01a61a3848305cf04774510003fe039c065c7bff806701971ee0000184782446018bc02143f7900801a5f868e2182ce00e00850600000030bf0d1c84451371f20112906b0fde40308356a1fbda7e7cd2fe9f6af9f3c8045441ac3f7800400c4587efc3ddfffd9fc2ddb77f95f0f76ddfe5fc0f77fff63b0b76ddf01241898334069c3ddfffd8ec3ddb77f07b06260cdc1efffffe7ddc42ddb77f2090f76ddfc8241898337000,0xda37ff9ff970f3fc11dff0c80067e6bbb40e211463155698348248248241ec827066007a983200023bfe193fff00103e7b7c002200003868800a0c4f9ed97f89c07fff4401fff26004c327f3f00026193d422752d3302040220080101110f3bd986399bf80ce03969ac1c77f30c62306644200838396603021210003f00c30d1dfcfffcb879ff05001ce7dff828d901d9479845846f80e6032fbfc38ef30c5c4600488401070754c060424600200697e1a38fa8ef81faf50fe7ae0c764a7a1aa3bf2dc23bb89bbdfd97e7e7dabe7cf00011018c3f7900c01a950fde0f07fde687ff68dffc537ffffb0ff9a129c6ff66c010ff6b372dbffd50fffff6189fc359e,0x671dc009800000341a00239ffff260130c9e190a503e7bfe6f3d40df34d1bffcfc0026003c007e192b33fcdcee81800619e2818100011ce0fff8645140baf3f08601d6800f],
pack [0xc0000033d00c000000006fe00001ea00001fd80020032c1b04c9ec083fdc00000000018054221e81a2e10b8438218b1082e10b8a60c420b842e488b13dce3eb5cfc7f61d3e9fac2000f738089f240000b8600000004e1a9ee70113e48003d80d03fb0000000002017142e12020005c90b840481ae50f8c67e3c793cfcff710007b9d13e6020000582000000025054d72a278c040017bc513fdff73c074fa4001ee7ba7dfc8003a7f7dfafedfeafbf3fdcf21d3e90006b96c9e7f2000c3dcbf3f9fcaddf7ffddf1f77dfff7fc0f72fcfe3b2b77dff1324588a3544e9c3dcbf3f8ec7ddf7ff4fb16228d5d3eff3ffc1ddc0addf7fcbcd1f77dff2f34588a3549c4,0x5e34002786c6e9abe99038ef7df8106542825bbfff69ffda76f36f36f353eef3706684000309fa9900071dc000fc6a91c703ff7ffffbffd6dcb512e471c622763bb802b6e4000d1fffe3b80806ffff84c0223085d3326044218080007106d322000099085c21704c988da0000401007fc00000434240080011a17738089f24000013c03637410000003090c0a68c7b86c18000000005c117090101b4000402200f30000008684f810002346ee544f1808000ff8eec9f8ff4ff7fe9fd5bd8f7b90079ddd0079bfffffb7dff03ebefe0f73c8d3e90007b96d3cfe4000ff80001d8264fe0993f8264000000761c7b00000001e800000001322064c800006401a850,0x27f9dffff9e3b92753a84239c000d1fff8ee11de02881008100803000a0f1a00201bfff84c309871dc480020200600f55d5887dd148211ce8008477f8a2471e0b79da39da3d],
pack [0xe00007ce301e003ff800f96003ff1dff00157c005ff09c1bfb3613f7f05fc0000000017e0112010060000001804660cc8000000890122000000024048000c14ac0201de0006053000020120001000010040000000400800000400000000027f2de0c800000000240010000041090000000010424027073e0103e402030088000100800220000080610000002024802010004400000003aee0312019f9008000040208049400025018305016094060800025e000000010082012a0000f2febb3d97f3ffb77f97fcbfeddfe57fcbfaecf209cffeddfc1ef067c0b301232febb3c8272ffb77c049c19f02c0003fffffdffff3ffb77c209cbfeddf0827067c0b0000,0x8000007f939f0edf04ff827db9800044001a470cf142c0800824824824124827066007ffa09fffa09ff04c00029a5504303795d89c047c0800a691410d95d89c0478204000ff2ff93e09800f9fc9f04fc201042485028c4200084007109ecda0001428000000012435380080000000000000200203c000000020012000100000003ffc9cf010000001112408204100580a0000401000000002486700000020000c80000400402800000000002000880000305001a1fefc0fd7ae00f10075c54000e23c0006644202601808250182020197002000000080024a000020fe0d807d9b97f66eafd9b000f0001f84bf00003ff180f001ffecddffb36001e120270b7,0x880000000000060cc3ff2fe4f827f04df8450c766686740e02a4000003e7c9f1dfe3bff04fb7f0001520074ae3be794ab06830660537c132e11410c03799a095034]] [ pack [0xfffc30c3ac3007006187fffe1e0180000000000002d296df3cffa30b2b4a7f9e7cb4a4518400000f3cfd185c],
pack [0xfc000000000fc7ff80001fe000007ffffff80102049ad4954d4d0410026b7aa6bc26b402080ffff54d402080],
pack [0x3ffc30c30c3007006187fffe1801800000000000012d6920410054d4d4b58020804b5baa6bcfeff04102a6a0],
pack [0xc0000f00a00038000000000007fe000000000102040000000000000000000000000000000000000000000000]])); Veto.mk 7183 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x19013,0x66fff,0x13,0x7ffec],[0x13,0x0,0x0,0x7ffff],[0x59180,0x3fe6c,0x5b393,0x0],[0x66fec,0x1d4ff,0x0,0x7ffff],[0x7ffff,0x7bb13,0x0,0x7ffec],[0x6efec,0x77fec,0x6efa4,0x13],[0x34273,0x4bd9f,0x35fec,0x13]] [60, 61, 69, 121]) (let caps := (lookup2 1458 7 330 13 [ pack [0x28],
pack [0x43],
pack [0x8],
pack [0x6b],
pack [0x8],
pack [0x2d],
pack [0x12],
pack [0x8],
pack [0x3f],
pack [0x8]] [ pack [0x1572],
pack [0x1522],
pack [0x20],
pack [0x1df6],
pack [0x1],
pack [0x1625],
pack [0x1725],
pack [0x625],
pack [0x15b9],
pack [0x0]] [ pack [0x22c58a7746f2ba4f8e0774afd1bd3e3803a379e574c7022e95fa379ec70222207f906e9e37b1e3813c6f8ec703b7dbef7e1181f4d8fc23811beff36fbe0611f4d8fc2303fcdbedf7e9bf4fc0e1181847bfe1faeffe2a84b557ef1562dbeaa33d77fa3f7ffc2c7e80b1d8eedf9b6f6e83c2a0f07c77405e3ba5e5e0e85ae9f0741dfaf0a160e8383f1dd0163be9b9b83c2aba7c1e0c18541e160ee9f0683c1c1dfa3fa3fe8ffe8fe8ffa3ffa3fa3fe8fffffa3fe8ffa3f],
pack [0x20408051611fd861c3c517f0d845870f04b08c3fb0e1e2a2fe1b08c2e1e111103f9092c308be70f18611f2e1e2bbdde0c5e17128e4bbc1715de1bf7785c5e128e4bbc2e06fddeef051d7feb85e171782c17ffab05faadeb5582fd56fdbeab7bd582fff82bebfe810b0d868fffffffe814220905c3404561a3fffe04840fe9044160afaa1204828270d01161a8ffff814203fa41208d8440a1204ff1048241411a13212c84b284c84b212ca13212c84b2abe12c84b212c],
pack [0x3c78f019270fd860420183f0c9c5810804938c1fb02100307e1938c2210000017ffc90c138be10818271f2210013c9e000010000d0b0010009e1d32784000000d0b0020074c9e4f001b74e8000100000407ff0101e0024a0080f0032d1400b38080ffe803d1fe06cbedf60fffffffe3bde8ef76fb03a57d83fffceebd0e9c775da00f42f4eebb3bbec0e97da0ffff3bde83a71deed0bd1def4eee9d763bdd9dc803c02f00be00f00bc02f803c02f00bffc002f00bc02f]] [ pack [0x69d3e9a703eee3165224591318cecfff3f063fff00078db6800077a1c3c0003bd0e003802492492049],
pack [0x1a341a68541133565a2559139cc0c001035f00004cf872495a718854941b39842a4ad89b2492492049],
pack [0x75ebf5d700ddefb0571ec10f7b01c000c0a0c000003872490000084000000004200000000000000000],
pack [0x3881008205700000000000000000f00000018000011000000008200016000420000b003400000000000]]); let marked := pack [0x11000000400201000000050008008008000001002000000082010000003f0000800080008100000201000000000001000000a00100000180000400000000a002006000000000140080001000000000000000000000000000000140000000000000000020002010000000000000400010080000140000000008008000040000002000080002000004020000000400200002000800020000801000040000802002800a200800a0028802002800a2a8002800a0028]; Trim.mk 1458 [caps.take 5,caps.drop 5] [ pack [0x3fffffaebfefffbe7dfaebffeffaf9f7ff5ff7dfff3efddd7ffdff7d3effffffc0fffd7dff7f9f7efbfffd3efd5fefffbbfefedfff57fefeeffe5fbffbfbfedfff57fdff97eff7ffbfebff7fbfefeffd3aeff54bbfd57feaa5dfeabff4155ffaa75bfe757fcfd7ffdfeff70f03ffff7fbfdfefe7fbffebfdffffdff7ff7feffbf9b5ff5fdff7f7f9fefffbfd7ffff7fbffdffbfdffe7fbfdfdff7feff7fbfbfe5fddfd77f5d7f77f5dfd75fddfd77f5d541fd77f5dfd7],
pack [0x3fffffaebfefffbe7dfaebffeffaf9f7ff5ff7dfff3efddd7ffdff7d3effffffc0fffd7dff7f9f7efbfffd3efd5fefffbbfefedfff57fefeeffe5fbffbfbfedfff57fdff97eff7ffbfebff7fbfefeffd7efff55fbfd57feaafdfeabff4155ffaafdffefd7fdfd7ffdfeff7ffffffff7fbfdfefe7fbffebfdffffdff7ff7feffbfbf5ff5fdff7f7f9fefffbfd7ffff7fbffdffbfdffe7fbfdfdff7feff7fbfbfe5fddfd77f5d7f77f5dfd75fddfd77f5d541fd77f5dfd7],
pack [0x3d00018ebfeb9c3e7df8030f000000001f5ff7d7383efc0061e000000003ffc3c090017c0f401b7ef81e0136fc1fe71cbbfefe40f007fe006ff85f9c7bfbfe40f007fc02000000003e08887f000fe0001a4d55001e007102800f003880001c400349aafc17d357ffdfeff70ce222237fbfdfefe7f831000026665ff0007feff803f05f5fdff7f7f9fe0c4000095957f8041ffbfc0307f001fc00110fe003f8005fdc00000017f700000005fdc0000001000017005c017],
pack [0x3efdfa2a3ee3140e2df8a8d0afb838b7e71f71c62816fdd51a15f71c0efffffd006cfd1df73f877e3beffc0efd5feff5bbfefedfff57fefeeff25fbffbfbfedfff57fdfe17eff7ffbfea7f7fbfefeffd7efff4579bd57fe22bddeabff0155ff82fdffebd3fdfc7ff5e8f47ffffffbb7ebe8e8707a3ffa3d1ffc55fb7df73e741c2f5ff5f5fa383a1e8ffebd07ff197ebefdcf9d0e1e7dbf5f5fb4fe703a1c1d05fddfd77f5d7f77f5dfd75fddfd77f5d541fd77f5dfd7],
pack [0x1c3870283fe1040e2df888502ff838b7e71ff1c20816fdd10a05ff1c0efc0001006cfd1dff3f877e3bfffc0efd4100400000001fff500000e08000010000001fff500000000040203fe83900000000017ebff0178bc57fe02bd5e2bff0015ff82fd7febc3fdfc7fe4e0707d0980000381c0e070383fea1c1c0000e038f336701c2f5ff0e0e038380e0ffa9c070000381c3ccd9c0e1e381c0e0e00ee70381c1c05fddfd77f5d7f77f5dfd75fddfd77f5d541fd77f5dfd7],
pack [0x7fff80000c63800002e1f3effaf9f7e040f7dfff2efcdd7ffc0f7d36ffc3fc00fffc7dff7f9f7e0001fc00014caff39bfe00c0ff07fefe0006000003f8009f005001fd97eff31f81e3ff7fbfe00ffc002bf00bafd02a488fc7e89524140a928fc77e747fcec0491fe000a7577f7f7f805fe007fbffebfdc7ffdff7ff7feffbf800f41fc007f000000293fd07bfb003f8012001fde7fbfc01ff7feff7f803fe0001fd700000007f5c000401c017005c401fd70000000],
pack [0x3ffffe2e81efffbe5dfaebffe07af977ff000018c70001dc3e7dff7d3efc3c3fc0fffc00003f8000fbfffd3efc00000f2000fe9f005000fee63e5fbff803fec0ff07fdff97e637ff81e3ff00bfefeffd7ef7f55fbfd57fea25dfea3ff4155ffaa01afe017d0dd024800ff07f2fefee003f800fe0000a4bfc3dfdc007f0048003f9b5ff401ff007f9fefffbfd7ffff7fbffdffbfdffe00bfdfdff7fe017fbfbfe00000007f5d007005dfd70001fd77f001000007f5dfc0],
pack [0x3fffffaebee7ffbe7dfaeaffefbaf9f7fb5f77cfff3efddd5ffdf77d3effffffc06f6d7df77f9f7efbeffd3efd5fefffbbfefedf7f57fefeeffe5fbffbfbfedf7f57fdff97eff7ffbee9ff7fbfefeffd7efff15fbfc57fe8afdfe2bff4015ffaafdffefd7fdfd7ffdf6fb7ffffbbfe391d5f6fe7dbffebedfd7fce43af3fefbbfbf5ff0e8e57f7d9f6fffbed799ff391d3cffbedffe3a1c8e8e43feff7dbfbee5fddfd77f5c7f07f01fd71fc1fc07f5c041fc07f01fd7],
pack [0x3fffffaebfed67be7dfaeb5f2ffaf9f7ff5ff7dacf3efddd6be5ff7d3effffffc0fffd7dff7f9f7efbfffd3efd5fefffbbfefedfff47fefeeffe5fbffbfbfedfff47fdff97eff7ffbfebff7fbfefeffd7efff55fbfd57feaafdfeabff4155ffaafdf3efd7fde57ff5fef97aff7fbfb7fbddfefa7fbffabe5ff7f5ff7bf7feffbebf5ff5edff7d7f9feffebe57fdfd7fbdfdffbfdf7e7bbfdedff7fefb7fbebfe5fddfd77f5d7f77f5dfd75fddfd77f5d541fd77f5dfd7],
pack [0x3fffffaebfefffbe7dfaebffeffaf9f7ff5ff7dfff3efddd7ffdff7d3effffffc06ffd7dff6f9f7efbff7d3efd5fefffbbfefedf2f57fefeeffe0cbffbfbfedf2f57fdff832ff7ffbe48b97fbfefeffd7ef5f55fbfd57feaafdfea9f34155dcaafdffefd7fddd7ffdf2ff77fefbfbf7ebfdf6fe7cbffebfdffffdfb7ff16afbbfbf5ff5fdfb7f7d9f2fffbfd7ffff7ebffc5abedffe7fbf5fdfb172ff7dbfbee5fddfd77f5d7f77f5dfd75fddfd77f5d541fd77f5dfd7],
pack [0x3fffffaebfec63be7c02eb0f0ffaf9f01f5ff7d8c73e011d61e1ff7d3e03ffffc06ffd7dff6f9f00fbff7d3e014c261fbbfefedf0f47fefe861e5f987bfbfedf0f47fdff97e6130fbe08007fbfefeffd7efbf55fbe15000aafdf0a8004154002afdefefd7c1fd7fe5f2f97ff7fffff7ebddf6fa7cbfeabe5ffffdfb7bf000fbbebf5f05edfb7d7d9f2ffabe57ffff7ebdfc003edf607bbf5edfb000fb7dbebee5fc1fd07f417f07f41fd05fc1fd07f41541fd07f41fd0],
pack [0x3fffffaebfefffbe7dfaebffeffaf9f7ff5ff7dfff3efddd7ffdff7d3effffffc0fffd7dff7f9f7efbfffd3efd5fefffbbfefedfff57fefeeffe5fbffbfbfedfff57fdff97eff7ffbfebff7fbfefeffd7efea55fb5d57feaafdaeabff4155ffaafdfd4fd6bdf97ffdfeff7fbfddddd7fbfdfefe7fbffebfdfbbb9ff7ff7feffbfbf5af5fdff7f7f9fefffbfd7eeee7fbffdffbfdffe7fbfdfdff7feff7fbfbfe5fddfd77f5d7f77f5dfd75fddfd77f5d541fd77f5dfd7]] [(inflate 1458 97 (marked) [ pack [0x45eb7ea6eab7df912fc3effb],
pack [0x1febca5ff9f4fbbfedfff3fef],
pack [0x1bb557b5975f8646ffffdd415],
pack [0x44aa84a68a079b900002282a]]),(inflate 1458 97 (marked) [ pack [0x1e3e80041d003a3a430c3c00],
pack [0x1e1c3ffe382ffc5c5bcf3c03f],
pack [0x1e3c001c7d003a3a43cf3fc0],
pack [0x2a0000000000000000000]])] (inflate 1458 97 (marked) [ pack [0x150000030000000000000],
pack [0x150000030000000000000],
pack [0x0],
pack [0x2a0000000000000000000],
pack [0x200000000000000],
pack [0x8004008004018000000020],
pack [0x442950a608339a1000002008],
pack [0x280000000000000020802],
pack [0x30d04444440000000],
pack [0x1fffcaffcf2cbbbbbbfffffff],
pack [0x1fffe0fffffcfffffffffffff],
pack [0x1bb542b5975c8646ffffdd7d5]]))),
(let baseCode := [ pack [0xd5673b951e7ad6ae56f6a559b9eb5abcb6f7aaabcb768d65ddddddddd9c34bdba6d9d3a6ac746adeda55a7768d4ee9baaaab8d2abbb51e58cd0aa31554bb48354e3b63763a8c7556ed62d57ae653529dd32a8a951a2bb46ac76ceb2a746aaed1ab5dda8f3539accb9924691918924b9a9cd55ec830c586241b990ca64b990ca4b9914a2c64457329d4cb7329d4b73533595764549cd4cd55d94aa4e6425315cc84a4b9914a2c6445732954ca732954a73533595764a939a99aabb29549cca6a66b994d4b7652a93994d4cc7329a94ee375760923b54b3daa51ed74bb552ed55bb554ec9527321298ae642525d91527329a99ae65352dd91527329a998e653529,0x9b6ae73556a565eeaa5dd54ba59a1a63457b7c6d7b97329a94e93d2caa2a5468aee936d1daceb2a746aaee936d5ba2cec9bb2dbb76ee36a31c6d6636c5db9b6cb76eeb5635b62db2db2eb5735b4b8dacc6d2edcdb4b76ee35a31b4b6cb6971a998ed4a3b48eed4a3b48eda5b4b696d2da5b65b65ba2cec9bb2dbb76ecec9b62db2ddbbb951dbbbb26dabb61ad5ef72b7597dee56edcbdd56a777777777777776d4d5ad9db35b0d34c6aaabbaad676dd64d746a5772a3cf5295ca5ed02b177a22bc973d4a57965ed1ac3bbbbbbbbb28695a74db1830558e854bdb4ab4eed1a99d37511571a456764da5b4b76eee54796b3635ab155a5db53ab65e9ab4b558d15d,0x5945173513b259d09991442384f362136167b09a79cea155c95b8434177128ac8473a139b626d2db75d713eea9b01e6c406ca9649cd15256491273513b0b3a933214208e03cd880d85b79deb15dd979ed277128ac847718692cea4f6a51da4776a51da4776a947691d992542449d3ed1d117e4a536166689cd15256491276889c88b3213a7da7b2afcb5aec2e66c99a4a55945176989caab3293b25b0bbad5577552ec9513baad676b75935d1a95d92a276b2c1a46a573dcb2de757b716bd7b46a674b7511571a456c2eeb555dd5673b46a77b655a26f7552e96ad2d5634577559cec9513a59a1a634573dce779e5ccc74ebda353ba5baaaab8d2abba4db4774,0x1ec9676266d89b4b09e6c4269bcee8baf2b6d2968b9a4a5],
pack [0x4d6afef6efdeb5aed3fd9970ff7ad6b9a3fde66b99fdbdc3fffffffff55b6cd7bc9cc992aab9327da9d69ffdbdd5ef3399ab5664fed6eef49deeb2ae59fedbb79ef9d235aaca9963fb2cde39ed4e5a7fdeb8fadcaccfedef5f5aa2eb52b13fb7bd3f6b7764eca81ff4d54ea8ca5967b27654fda6aea6ab1757b57eb41fb57eb5ff4c73353171f6a79681f6a7969f64e9509fd3967d93a54ff4a4b3ed5f5a27dabeb5ff4c73353171f6a79681f6a7969f64e9509fd32cfb274a9fe94967da9cb40fb53969fd292cfb539681f6a72d3f9d2efdfbffeadddf56eefb69fede7fb78fede3fa659f6afad13ed5f5aff4e59f6a72d03ed4e5a7f4e59f6a72d03ed4e5a7,0xbbb9fd7cd79cbcfbb9df773bbd43cb1599f6b7f5b13f6a72d3fb7deae3eb72b33fbb7777d6aa2eb52b13fbb7773edbfbafeebffffffce0da79c1d4fdb7b557daffffc625a3edbf6bf6bc622a3eaf383a9fabdaabeeffffce23a7eafdafdde71353faddddd75faddddd75f57eafd5fbbf77eb7eb7edbfbafeebfffffffbafedbf6bffffef6efffeaead1fe5aa8fd95ed54bfb2bdaa89ff4d61ffffffffffffffc7254dcfce23adb54a9cb1fe9acbf5945d552b19fdeddfbdef5daffb7ae3fdeeeb9bfef7bd734ffb7b8fffffffffebb6dbbf793bb76d5572e5fb53ad3ffb7bafde677756acd9fdd7f57eefffffbdbbbc2739ca2ae4cff1c92b3cef38795c5667f,0xdb1c7364d7e97f76fb4a61c9d1bb5b47d5fdf6fddc9e3b6c9f7ecd7cf6d865b43cbeedfb33af8be623c5d5247b7ab7676af86563af98cab6c74eb64d7eafee5f69661e5756eced5f57cdc8e2b648f5f7cbed865b43cbd8af8efb97fd6eeeebafd6eeeebafd5bbbbaebf49251a34ee49bdd754def7d5ed6ebf98cab6c74ebcdabdbbb6ad7dc933aa6a99ce7abed6abf3194db1c73ccabd99b6a57e97eafeef337ddcefa658fe9acbf5a517554ac67f4cb1f5a8bab2b19fefbef5ce3f6afadbfedeebf7a677756acd9fabfbbccdf4d6afedeeaf6fd69eb7ddceef4e1e571599fd35abfa658fbd43cb1599fef7bd734ffbbd7bff6f757bd3399ab5664feeddddfdd,0x1fa5ed5aecd6be2fa376b68f709e8e96279f865639f3194],
pack [0x442c102225161185c861082c1458461798616261782198f088888888844a26417174409217ef1e0828c2822198d8545d8985fbe710022545642215f3ce108922c41515908857cf3842248b1041460a08a0cb1865f7710cc782832c6197ddc4331e08011204200e61440892004620a1021004082045082149210518176105181410409441129220a302ec20a3028204201c6211020810804084041041460b98828c1410409441129220a302ec20a3028204201c62110410210081080820828c1731051828210104105182e620a30504000021128908944844a2402e100f8403e100f84220820a305cc41460a08440820a305cc41460a08440820a305cc41460a0,0xb1d85164c384cc4018c80319424c413eee20a0c0acc20a3050416a132c6197ddc43963b0a132c6197ddc43963b084063848e049122479b41cf37c39100850118122471b81888046046071ba18881e6f8722042808c122471ac188811811838dd0c409448110409448110440881102304608a08a084063848e049122463848804604891022249108204c10000608102012430204026618442c2222222222222201040640a858801017c79c10884c282584097dce20444a2c230b90c210582162617828b08c2f30c331e11111111108944c82e2e881242fde3c105185044331b0a8bb130bf7ce31c24408c122440889505900405f3c708041090450498824fbb88,0xcf24b10400880c2048423250c92a01251031604e1564c3356308d46d321aa1954d18e08820020070589810ab0819254024a12128863a4233d1261040088184090843450324a8049440e1564c335630c58121aa1954d11a8da66382204a24088204a240882112890220c4023811078be88133bc2311021400e3a4233d12611c8b78990a00f17d10267784622061400c7284cf24b11c8b78990a0088088100713200c64220c10884c284961025f73884418284b0817dce28b0860bd820a305010cc6c2a4bb130bf7ce220401c4c8442c10cc6c20cc286c200c6509262093eee2110b04220c1424c413eee28b08c2f30828c280866361525d8985fbe710e58ec21c,0x1e202000208008019254024b8164308a58820a1248c7284],
pack [0x321f90019409ce433e60e61f9027390e7e609990e720403c8888888883a41fb941ebb76d1fdefdca16217220403e586e6646ff9f90219583fb9d0fffbf9074c1fb960fee743ffefe41d307ee50b185c8b877c43bfff90201f2e1df10efffe40807c810ca8b9f17f903bffdf3b5f7dd45cf8bca1dfbff1cfcfd42c70bf942c70b943beff8cfcfa858e17f2858e1728b9e2ff20ce1ca2e78bc837b0e50b185fca1630b943beff8cfcfa858e17f2858e1728b9e2ff20cc3945cf17906f61ca1630bf942c61720dec3942c617f2858c2e4365da0a0650503282819401f9003e400f9003e419872858c2fe50b185c833872858c2fe50b185c833872858c2fe50b185c,0x40e640832073f340062800c5733f30ffff285e385ff2858c2e408b99df10efffe40481ccb99df10efffe40481cc8b0404081049122471bb18e362310e0c289041224799f1c870410410799d1c841c6c462106144801224799f1c841041003cce8e4103280c84103280c8420841082004008408408b04040810491224404087041048910019491079c3f90f71fca2f9e2ff345f3c5ff98321f222222222222221eda3fbcb0ff7bee3fff7f90643f2e3bf38effff200328139c867cc1cc3f209990e7204e721cfcc080791111111107483f7283d76eda3fbdfb942c42e440807cb0dccc8dff3f20204208012244006561fef7b1fffbfc87b6c4f35c77e63bfffc8,0x24f3cd8b8986085c0c319f3eae15f0b908209c0f0bfbf09bf8e83a038b07d84be3d0181c5f123078ff7f8edfe7d5c2be1723d89e7427b1c93cf9d8b898410b818639f3fab857c2e420f0bfbf09bf8e8270307d84be3d074071406060819406420819406420a0650190833daf7ef70f7778caf39cd0830bc4c27b1c93cf9d134426658589e1eeef195e739a1070bc484f6324f3cd134426658589860841000cca00314198790643f2e6efce3bfffc8330f2e67e70ffff204e79873f2858c2f30201f2c6dccc8dff3f2104003328321f90201f2802171fa00315cddf98effff20c87e419879733f30ffff204e721cfca1621798100f9636e6646ff9f9012073202,0x1e1831f1317c48c15c2be173c7fbfc6dfe7a3d89e684f63]]; let ends := pivots (width 6329) 15 baseCode; let startsPilot := (width 6329) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 6329 startsPilot (fun x => ([ pack [0x7ffffffffffefbffffffffffffffffffffffffffffebffffddfffffff6ffffffffffffffffff],
pack [0x7c7f1d3f4ff62a7fffffffffeffefffbfffff7fbff6bf05fd545fdfef6517ffffadfefffffff],
pack [0x4828e414b7e62a766d39b0fa83a3afeeb7ff61d3ff00f0009177a9fc245deafdf1fa7d36efff],
pack [0x37d5fbeaf80af3cd9efe7fdfdf95d9d767018fcdb7ab6ff34dbf3ed9d2efcf07effd7eb61edb],
pack [0x3a0e2d0b008d18da6fe9fe7d00100040000080400eb6faf4cbafe03d2aebf53452010000000],
pack [0x438a0d2b4ff411bb418deb687d5c403bfdfcf7f88b01937a800003afa4f3518c3e2593ff711b],
pack [0x7c7712d507f8c83efbc304812efefff10afffe2f5cc29cd599cd4444600000a09507eec9a2e4],
pack [0x3fdfffeff81efbc01800601c306b360cd802183660e80fac5cfaf33316bebc7a0ada8149dd24],
pack [0x43a8e2d4b7f8d182400100043f03800402f097fbff21f330c033107c300cc48215201001e000],
pack [0x3c571d2b48062a701100401403f07babec0f698407cafcc01dcc138106f304060adfeffe01ff],
pack [0x18860c43010c18da6fe9fe7c4f07801e0000278f0010fff00ffdc7ac03ff77be52010001e00],
pack [0x7c771d3b48062a73ff77ff3bf80f87fe1f0ffc0700ea000f5d00ef82d6c03b7deadfeffe1fff]][x]?).getD 0) (groupPaths 6 (width 6329) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xc000000ffff0381c00108000000000080000000000000000000000200000fff81c0fc010000000000000d0000600000000000c00000000468000010000040012a0000040000000100001004a80008000000101fe02340132000180004b02e093047000000008281000000010c020039c0780a0010e01e2800000012000400400002800084c806060408000fe006100800039c0780a10e01e002800000012000400400002800086020504000fc040a08001f810011802007e002300400ff101012001800480060101000480060101000101000101000900180101000101000101000101000ffb7b7b7000000101000101000101000,0x100201988292c0721600021c700000126101e04001050560e22c00046a6004029581c22c0080662000871c0000049840781014158388b0004132b0000fff960516f0056000804e3800028b7802b00040271c0000007e00000006000000001]; let hi := pack [0xdbfffffffffffdfffff4fffc3fffbf0000fc7e29fff87fff7fffff75fffffffffffefffffa7ffe1fffd0007e3f03feebffffffffffffa7ffe1fffdff4fffc3fffbff9b0393ffaefffdb7e6c0e5fff3bb2cfffcdfffaefb41bff77767ffe6e00fd80f8c83efa377fa4d11d2c4b87f855ff57ff0fffdff3efd3dff843a07b5dba709e0d755ff9fef1ffbdfffe7fda7ff7321e9abff87ffe01cfbf4f7fefc43a07b5e709e06ed755ff9fef1ffbdfffe7fda7ff71adff4bffe035bfe97ffc07fe7ef97dff01cfdf2fbfe00cfcfa9ff47bfa7fd1ecfcfbfa7fd1ecfcfbfcfcfbfcfcfbf67fc5ecfcfbfcfcfbfcfcfbfcfcfbfffffffff79e79ecfcfbfcfcfbfcfcfbf,0x7f7ecfedfe677c0d2f84e023b5c30f79dfad9efe1fbfeef03a970cc0276b851ef3f80a6e34c2237f99dfed70c3de77eb67bf87efe0ea5c33009bbccc4bddb00069f8290dea0c467f3186f76c1486f506233f98c37bb7ff81fffa7ffe1fffdfffe]; let ij := (mergePlanes (inflate 2819 429 (minus lo hi) [ pack [0x7ee0001c0001f800000000000000000000000000000000000000000000000000],
pack [0x7ee0001c0001f800000000000000000000000000000000000000000000000000],
pack [0x1fffffffffffffffffffffffffffffffffffffffffff811fffe3fffe07ffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x140801ffc29003fc80087ff08801ffe1fe010ff0087ffffffffffffffc30e1f80060001e00601f8780c00c03fffffffffcffffffffff],
pack [0x1ffffffffffffffffffffffffffffe1fffffffffffff810a28c2a28a07ffff87ff9ffffffffffff9fffffffff3ffffffffffffffffff],
pack [0xa28c0a28a00000000000000060060018000c00c00300003afac0000000000],
pack [0xbf7fffffd6ffffb7ff7ffff77fefffffffef7fff7bffff5d73f5d75ffffffffffffffe1ff9fe07e7f3ff3fc0c000000033fcf03c000]]) (inflate 2819 1894 (minus hi lo) (lookup2 1894 15 412 26 [ pack [0x6bd9],
pack [0x1ca9],
pack [0x3e25],
pack [0x4152],
pack [0x40],
pack [0x7940],
pack [0x42bf],
pack [0x3f7f]] [ pack [0x102414b],
pack [0x118293e],
pack [0x2e46547],
pack [0x2039280],
pack [0x3f77354],
pack [0x1b5e6a8],
pack [0x3829802],
pack [0x5c6ffd]] [ pack [0x9acdbdcdee3d887303fc18ee777f7f9f9c750cde3daf73788731c2018ee777f3f100ea7000f1eb9a2338f1e8802338ffc0d7da7d398814bfcb987ffffffffffcbeff3f706dffffa7d1cceb0297fd798fffffffffff960e478423ffe0a69980ffffb7ff7279389fe390c810ff22485c421710a5e86e4de86e4f3f139e86e4f43727fffeffd30b77bbeaeffeeff938175aae6357ffbffffffffffff9f81ffc7fe1c3f777e9eeb54e601abb9b9ebbbfcf9ff8cfc0cfc3fc0ffffecbbfdfd81c39048083209001b220000810007d748320022810db153efa619007dfcc6e8b047033efe67f000bd59208a04756c8],
pack [0x3fffffcfde78fbc8707c23e71598a40e1ddc007ff2fbf377988707c23e71598bc3b9000077fff7fce4003bf7fce4003bffffd67010000febb05821e701e075f4fcbeff3f707e0007010000ebfd760b023ce03c0ebe9f97dfe7f724001eb9fe2bcf23a17c7219001ffb93c9d4ffffffff7fffdfbb5ff13dfff13fffdfecbf13f5f89ffffa31d35f53abffffd42289000200000373ffbdfffffffdffe8001ffc7fe1bca11228040000001b9ffdfefeffffefff4000ffe3ff0dfefec1ffffd94018040007209013fba0001d80001343b000026877fddec9a1d80007f7fbfdeee4d0effbfdff000a6f4fcde9ffffff],
pack [0x3e9a8d8ddc663d80731ffc1804103f7f9f800508d039aff77c0701ffc00ee777c3b7dcea0000e1eb1a0038e1eb1a2338ffffd67590067febb17867e709e075f4fcbeff3ff3edffe7590233ebfd760f467ce03c0ebe9f960e478c3bffdeb9fe7fc320e9fc7018077fe380c03bffffffff7fefdfba1ff13d1f9137efdff3fff78fcfbbfdda20875e433397f0051006c002a0009e43ffffedf81ffe7ff6001ffc7fe7c228881605401098121b999f2b80cf83f83fc0cfc3fc318041343008269c180405632090ad2060000000006c3c03200d87809231365e219000080448181b0f0000007ffff590b03216000000],
pack [0x129a8dbccde039b78c9ffc00ee777b761da3fa88dc3da3b31f78f9ffc1804102f3f6df15880021ab1bffc421ab1bdcc4ffd1d67010000a20b068046300e075f4fcbe8f07707e0007010000eb44170d400c611c0ebe9f97d1e477240000e09800c320a17c7018001d7b83c1d4ebf1bcfccf3f33a7fceecdbceecf3f338c8e08d47047fafeff830e6323c3e0040000000200000243faacfff8060c00e1f81ffc7fe1bc20000004000000121feeeaffc03070078000ffe3ff010000006020014018040007209011203802207008ec340c011d87809010361a06008ec3c04a091b2d1365e27f00ab909032120642c0]] [ pack [0xffba8080780680bb01b6b0000037de00000fd07607fff0a00404000a05f7efaffddffff1fb05da81403172f9e3fff5d7c6aff80],
pack [0xba817b00069d40340000004ff7de781081007fffffff12bffb7fe5fdf0ffc02fff3371fa3dc00c000000001fc00000390007f],
pack [0xff4569fb7b7960bb35a905ffb03ffff810812bf607fff0a000fb7f8a06ef1051c008008e04f8000c0000000000030000280ff81],
pack [0xba963f8486823fffffb237bfc82180108f0477f90430ed7f04c01a001080002006fc8001c0000d400000018003c0000000000],
pack [0x6a000340020000000008400000000000f0080000000280fc000004e7002fd0080051fa0000000002850060000a28005007f]]))); let yx := (inflate 2819 1894 (minus hi lo) (lookup2 1894 15 225 13 [ pack [0x3300],
pack [0x4c1b],
pack [0x7be4],
pack [0x0],
pack [0x2c4c],
pack [0x7e36],
pack [0x3eb],
pack [0x7d91]] [ pack [0x538],
pack [0x8fe],
pack [0x1f3b],
pack [0x0],
pack [0xfe1],
pack [0x1e69],
pack [0xc57],
pack [0x13ba]] [ pack [0x2c00003819c008898f8137f66413285019bf8e8cd218afa7fc18f8137fe641320222171d880c118b9a03440002000344b5ae978a6d39c5d40fa39c18fe1fefefe4b0000002adef78a7d3cc00ba81f479831fc3fdfdfc000000000bffe006018034fd5e8702713aa00000000100000b43f2d0fca14b7ffdab71fad0fd8df7ffffb8fee2e2f70153fa0054ffeacd733d755aae73fb70021757e001800aa56001800a03d77fe9fabf5f60010b8200ba80000c0054000004001e7fbeda00400a33e178baa0000005be3fffee7e3dfff5cfdff94620df1ffffbffeffca3106f8ffffdffffee000001df9ffbf3ff7edc],
pack [0x403829cfcef78f8137fe641328d1fbc1ff88ddde9c1c63e02613410600303e6234eaf9fb098b7ffe831802e5ffc4b580bf8fefffb01f4ff7ff98fe1fefefe7f100c08d01ffe0592e1114000904c000000000000068201800cbffc1000000080248848d96c000047c3e01000c0840c21030fde86ecfe86ec8d0cd9e06e0d03706e2e7ff79a242dc68a03bfffdfa9dffffee43700217780003801d5a800280144008881a0140b08fedcb8201b97f001c00d53f001c00d00200418fd7da1c06834018df6f45203ff3b1ffceec363f211b7e38df1ffffbff908dbf1c6f8fffffff61f1805555ffdffffffec3e3],
pack [0x16572f6c7b808c802613419fbefc85019fe017ff218ffb3fc98ee137ffffffe022a17177600179f9a02471616800203000096000004200b017067800000000004b000008181bde00100220001610e467000000000000000000813dede19ee7f0c0349fc021107600010082a000c0040001000f9406e0fe0600a1031ec86ecf430663a3b317da3fedc684fd02289856805010bdf70421707e001800f7d6001800f8281122c100a01156ceb8201b83f000c006beb000c006c7ebff58fd7fcb7c0783f780f07ebf7ff833bf1cafdfefe395b3e5ffffffffff91c259f2fffffffffffeff780aa01dfbffbf7ff56eb],
pack [0x9a8dfecff0fbf78efc03f66413200008e38a88d0fbffb3ff78efc03f6641320118031589f301897fdec701897fdec700009605900637eb017067800000000004b000008381ad605900334bfd610e46700000000000960004083bdee006018073fcfe8700703aa0180381d5000c0800c200311a3f9ff01f91f2003063f9ff0fc8f8d8c0c6820a472382c0011005c000a0008e42004200280001800f58000080060208801e01400098121002010140000c007ac00004003203005a40600b50210080a4201015283f8335f039a40e3e073481c6df1fdbe7ff039a40e36f8fedf3fd2071800aaaff7fdfeffac9e7]] [ pack [0x181ff003f9ffc03fbb081dc0003e177f60118046049c023f049c023f],
pack [0x1e7e00ffc06000003ff30002aa841e88081158867049c433014dc5370],
pack [0x3bbc0000000061763742058a0a102c500b142c500],
pack [0x1c3fdc00c0000000000000010400000410000004101040]])); Veto.mk 2819 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x2b1eb56fbfffffff,0x7f1ff7efbfffffff,0x0,0x7ffffffffc000000],[0x7fffffffffffffff,0xe0081040000000,0x0,0x7fffffffffffffff],[0xc18168630000000,0x73e7e979cc000000,0x5d1f56afbfffffff,0xe0081040000000],[0x54014a8000000000,0x7ffff7ffffffffff,0xe0081040000000,0x7f1ff7efbfffffff],[0x3ffffff,0x3ffffff,0x7ffffffffc000000,0x7fffffffffffffff],[0x1000000000,0xe0080040000000,0x81003ffffff,0x7f1ff7efbfffffff],[0x13e001684003f03f,0x6c1ffe97bffc0fff,0x3be0b5684003ffff,0x0]] [51, 69, 121, 127]) (Trim.mk 433 [[ pack [0x7cd0007cd007cd00073430734307343010821210421090800000b400a441846200106222008200831880041000000000000000015400],
pack [0x1fcff5bfcff5fcff5bf3ff6f3ff6f3ff6800000000000002dd56d255d29b64463fd042223e820e821188f410451451a674eda76daab6d],
pack [0x180000180001800006000060000600000000000000000000000090008441880000000040000000000010000000000000000000015400],
pack [0x1fcff5bfcff5fcff5bf3ff6f3ff6f3ff690821210421090add56db55dadf7cc63fd146263e8a2e8a3189f451451451a674eda76dbff6d],
pack [0x600c0c0180606000000090008441a00002080100104010400040820820820000000000015400]],[ pack [0x18022c1a0629802286818a6028a6028a7b2f2f65e4fdfdc62a32fe8af4c3ac620228a3621448514518d0a24820820532a52529255492],
pack [0xa3fdd2a1f9d23fdd687e558fd558fd55e85d0d0ba164643915c925712b0c3ffe038d3ffe19659c69fff0cb2efbefbacd5adad6daab6d],
pack [0x18000018000180000600006000060000680d0d01a0646400000090008441a00002080100104010400040820820820000000000015400],
pack [0xbbfffebbfffbbfffeeffdfeffdfeffdff7fefeffdffbfbff3ffbfffbffcfbffe03fffffe1fffdffffff0ffffffffffffffffffffffff],
pack [0x90008441800000000000000000000000000000000000000000015400]]] [ pack [0x1e7ffffe7fffe7ffff9ffff9ffff9ffff9ff3f3fe7f9f9fbdfdef6fff7bbe5ffffdf7feffefbfefbfffbf7df7df7dfffffffffffeabff],
pack [0x1e7ffffe7fffe7ffff9ffff9ffff9ffff9ff3f3fe7f9f9fffffff6fff7bbe5ffffdf7feffefbfefbfffbf7df7df7dfffffffffffeabff],
pack [0x1e4f279e008064f2798023012bc692bc69193b2327780007f3c0400c4038e18013d147ee00ab3c8a3f830559000000fe0007003800000],
pack [0x1c389a5c28424389a18a1280d6390d6391f33e3e67c9f9fe2f31760070030477a01f710110fb82fb884087dc7df75dffffffffffe01ff],
pack [0x1e309a5e00026309a18003800038000380410808210020242ea160a865030400001c700000e382e38000071c75d75df99f3ff9ffe81ff],
pack [0x1e00407e5f3f877fde1dfc79fcff801301fd2304c08199f80c3fb6f792b8e1fe6e9f7eaefe9a6250d0f9f2866df6df01fc38e1c002bc0],
pack [0x77fda077fde0040797cff801301fcff826043fa471f99bd15e9253b78304cffd4a1a47fe50dcfbf7bbf4d37db7dbe01ff80e07eaa3f],
pack [0x67fffe67fffe7fffe1ffff9ffff9ffff9ff3f3fe7f9f9fdfeefe4ffe7bbe57fffdc7febeee3fee3fffa771f75d7df0ee1c7ffffeabff],
pack [0x1e7dda5e7dda67dda19f7791f7791f7791ff3f3fe7f9f9fc2ea166e86738e1ffe39f7fef7efbfcfbffdbf7df7df7dff99f3ff9ffeabff],
pack [0x1e7ffffe7fffe7ffff9ffff9ffff9ffff93f2727e4f9999ff3ffb6ffb78305ffff5b5f6ffedae2dafbfbf6d76db6dbffffffffffeabff],
pack [0x1e7ffffe7fffe7ffff9ffff9ffff9ffff8060000c0180007fffff6fff7bbe5fffcc20beff6105e105ffbb082082082bff7edbf6da016d],
pack [0x4f25a05f3d84f25e17cc79fcc79fcc7800000000000003dd5ed257d2bbe4801fc000a4aa105e00052950820820820ee1c00e000aa00],
pack [0x1e7ffffe7fffe7ffff9ffff9ffff9ffff9ff3f3fe7f9f9fffffff6fff7bbe5ffffdf7feffefbfefbfffbf7df7df7dfffffffffffeabff]] [[],[]] [])),
(let baseCode := [ pack [0x76f65b5e351d9165456ff79c352e3c4710a244aff674594eb25c71364a9bf79c352ebc4f18a64cbff674594e3491d11544a53fdbd96d78d24f655516b5ffb5453b9b5da823b4a9daa29dcdaed495da54ed411da54ed495da54d9765d9765b2d96cbe79767552cf5fdad9dad7f3cad9d5167afb553b54ed6ced6bfe795b3aaacf5daaddaa76b476b576b4ed69dae76a9dab76ad],
pack [0x7c7559cfe3bd5d3cef3ffddd7defeeef5dbeefbffcf75bdf673d5d5ae7b7fddd7def6ee755bae7affcf75bdfeedbdd77edef7ff1d5673fbb6754dfb39cffed34febb3f6dafefbbf69a7f5d9fb653f7ddfb6d7f7ddfb653f7ddf5fd7f5fd7ebf5fafacb54dd8b5e7ff6cff6cfd65b53765af3feddfeddfb6bfb67facb6a6ec35e7f6ebf6efdbdfdbcfdbdfb7bf6dfdbff6efdbb],
pack [0x7020484702c86114b107f1486c670ab2619ab187f02048470589810ab081f1486c670ab2619ab187f02048478be88133bc231fc081211e2fa204cef08c7f001c10910804e10d18800e0848840270868c40270868c40270868c40300c0300804020141027fbc7a58f80008043a0819fef3d2c7008100c40004021f41033fde7a58804080620082008201c403880420188062018],
pack [0x71de27378ff7f8dbfcf7f0b6031785fdf84dfc77f1de27378ff7f8edfe7df0b6031785fdf84dfc77f1de27370f7778caf39cdfc7789cdc3ddde32bce737f00fb9040c803d90004807dc8206401ec8002401ec8002401ec800240300c0300804020171c3bffffe5cf807c8033b8e0efffff2e70079002403e4019f71c1dffffe5c803c801201720172002400480320048012004],
pack [0x70000004000000000007f0000004000000000007f0000004000000000001f0000004000000000007f00000040000000000001fc00000100000000000007f00001000080001000080000800040000800040000800040000800040300c03008040201000000000040f800080038000000000207000100040004001f0000000000408000800200020002000400080020008002000]]; let ends := pivots (width 1175) 31 baseCode; let startsPilot := (width 1175) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1175 startsPilot (fun x => ([ pack [0x303030c0c0c0fffabf0ccf0fff],
pack [0xfffabf0ccf0fff],
pack [0x3000c0000033f03c0ccf0f07],
pack [0x303030c0c0c055528304c50d3f],
pack [0x303030c0c0c0fff00100400400],
pack [0x3000000000c08f2abf0c0c0cf8],
pack [0x3000c000f88abf00c303f1],
pack [0x303030c0c0c0000800080a02ce],
pack [0x303030c0c0c000003e0c8f0bf0],
pack [0xa8000000000],
pack [0xfff0000000000f],
pack [0xfffabf0ccf0fff],
pack [0xaaaabf0ccf0ff0]][x]?).getD 0) (groupPaths 6 (width 1175) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0xffffefffffffc1ffffdfffffffd3ffffbfffffff07ffff7fffffff4ffffefffffffd9ffffdfffffffb3deffffbff7bfffeffdeffffbf]; let hi := pack [0x100000003e0000200000007c000040000000f8000080000001f0000100000003e0000200000007cc0101fa1302203e84c0880fa1]; Veto.mk 432 [(inflate 432 395 (lo) [ pack [0x7fff9c3f9ce1ffffcf87cf30e7fff987e7cc3ffffcf87cf30e7fff909ffc0fcffff213ff81f9bfffc2bbfffff476ffff88e],
pack [0x9c3f9ce1c0004f87cf30f8000987e7cc3c0004f87cf30f8000909ffc0ff0001213ff81fe40003e3c0220057904406af],
pack [0x7fff63c0631e3fffb07830cf07fff6781833c3fffb07830cf07fff6f6003f00fffedec007e019fdfc243bffffc877ffff90],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff7ddfc3fefbbf87f]]),(inflate 432 395 (lo) [ pack [0x7fff2140210a3fff902810451ffff228081143fff902810451ffff252001503fffe4a4002a07f9ffffc771ffcf8ee3ff9f1],
pack [0x7fffffffffffffffffffffffe7fffffffffffffffffffffffe7fffffffffffcffffffffffff99fdfc07fbddff0ff7bbfe1f],
pack [0x1800000000000000000000000180000000000030000000000007f83fff83723fcf06e47f9e0],
pack [0x5ffffffffffffdfffffffffffdffffffffffffdfffffffffffdffffffffffffbfffffffffffe66203ffccc203ff998407ff]]),(inflate 432 41 (hi &&& lo) [ pack [0x502000],
pack [0x15ffd889b17],
pack [0xa0027766ec],
pack [0x0]]),(inflate 432 41 (hi &&& lo) [ pack [0x62042f05e8],
pack [0x188c3946284],
pack [0x1ff3e6bdd7b],
pack [0xc1fbbf77]])] (minus hi lo) [[0x0,0x0,0xfffffff,0xfffffff],[0xfffffff,0xfffffff,0x0,0xfffffff],[0xfffffff,0x0,0xfffffff,0xfffffff],[0xfffffff,0x0,0x0,0xfffffff],[0x0,0xfffffff,0x0,0xfffffff],[0x3ff00,0xffc00ff,0xfffff00,0x0],[0x3c00f0,0xfc3ff0f,0x3c0fff,0x0]] [49]) (Trim.mk 9 [[ pack [0x0],
pack [0x16d],
pack [0x0],
pack [0x16d],
pack [0x0]],[ pack [0x0],
pack [0x1ff],
pack [0x0],
pack [0x1ff],
pack [0x0]]] [ pack [0x16d],
pack [0x1ff],
pack [0x1c0],
pack [0x1b6],
pack [0x1b6],
pack [0x39],
pack [0x4f],
pack [0x1ff],
pack [0x1b6],
pack [0x1ff],
pack [0x1ff],
pack [0x49],
pack [0x0],
pack [0x1ff]] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H26
namespace LaneCover.Pivot.Shores.H26
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 76 77) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H26

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 20401094656 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 20669530112 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 76 77) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H26.gone occ
