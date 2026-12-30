import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
namespace LaneCover.Pivot.Shores.H35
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
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 92) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x780638b6000000801f80ff7]; let hi := pack [0xfc0009801d2d04007000]; Veto.mk 91 [(inflate 91 32 (lo) [ pack [0xffffffff],
pack [0xf3fdffff],
pack [0xf3fdffff],
pack [0x0]]),(inflate 91 32 (lo) [ pack [0xf503fa50],
pack [0xcaa0124],
pack [0xefe05af],
pack [0x0]]),(inflate 91 3 (hi &&& lo) [ pack [0x7],
pack [0x0],
pack [0x7],
pack [0x0]]),(inflate 91 3 (hi &&& lo) [ pack [0x4],
pack [0x7],
pack [0x7],
pack [0x0]])] (minus hi lo) [[0x39882,0x325c,0x3cabf,0x0],[0xff3f,0xcf3f,0x300c0,0x0],[0x247fd,0x30080,0xca77,0x0],[0x1cf7f,0x38d8a,0xbd0a,0x0],[0x3b8f2,0x7171,0x777d,0x0],[0x674d,0x7265,0x473d,0x0],[0x33080,0x38c82,0x3bd82,0x0]] [5, 69, 121, 126, 138, 141, 145, 146, 154, 158]) (Trim.mk 41 [[ pack [0x1fff9143be0],
pack [0x93475c0],
pack [0x1fff9347fe0],
pack [0x1fff6cb8a20],
pack [0x1fff0000a20]],[ pack [0x1fff9143be1],
pack [0x93475d1],
pack [0x1fff9347ff1],
pack [0x1fff6cb8a2e],
pack [0x1fff0000a20]]] (inflate 41 25 (pack [0xffff5df]) [ pack [0x1fff01e],
pack [0x1ffffff],
pack [0x1fffeff],
pack [0x1ffffff],
pack [0x1ffffff],
pack [0x1fbffef],
pack [0xd977ef],
pack [0x1ffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x14c11458d628d28b1ac51a2c51ac68b412412c51ac68a],
pack [0x1d5b93350d556666a1aaac1aaac2b335b8ed1aaac2b33],
pack [0x1cc931104410422208820888208822249249882088222],
pack [0x1336ceefbbefb9ddf77df777df77ddc36db677df77ddc]]; let ends := pivots (width 177) 15 baseCode; let startsPilot := (width 177) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 177 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 177) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0xddec3f8697780a6021560200a0407fe5f87fe7c9bf]; let hi := pack [0x349de1830516ea6177d71348a04440124706181044]; Veto.mk 168 [(inflate 168 84 (lo) [ pack [0x70c08593c00000c0000],
pack [0x0],
pack [0xa0092933e30008000004],
pack [0xd58f2d68000fff7f3fffb]]),(inflate 168 84 (lo) [ pack [0xdf840000000ffff412800],
pack [0x1dc10908000007f184522],
pack [0x1dcb2d68000007fbad7fb],
pack [0x2030d297fff0000040004]]),(inflate 168 31 (hi &&& lo) [ pack [0x4c4041f6],
pack [0x0],
pack [0x4c4041f6],
pack [0x0]]),(inflate 168 31 (hi &&& lo) [ pack [0x3bfbe01],
pack [0x46fcf773],
pack [0x46fcfff3],
pack [0x3800000c]])] (minus hi lo) [[0x75ec502b,0x2c93600,0x79ad5e3c,0x40],[0x1a638e3c,0x9dbf9fbf,0x60006040,0x0],[0xc813efd4,0x60104040,0x19b52c3c,0x0],[0x28012c14,0x60004040,0x6481003,0x91b683a8],[0x75a4506b,0xc048017,0x8c178397,0x2482c00],[0x821aa380,0x2402800,0x80128f80,0xc011017],[0x87dc11c3,0x912201e8,0x97ea91eb,0x60004000]] [5, 15, 69, 121, 126, 138, 141, 145, 146, 154, 158]) (Trim.mk 52 [[ pack [0xffc8acfebeb60],
pack [0xda1e24e000],
pack [0xffcda1f65e000],
pack [0xfff25e1db1fe0],
pack [0xffc0001410000]],[ pack [0xffc8acfebeb6d],
pack [0xda1e24e00c],
pack [0xffcda1f65e00c],
pack [0xfff25e1db1ff3],
pack [0xffc0001410000]]] (inflate 52 39 (pack [0x3fffebeffff]) [ pack [0x7ffcbd5ffb],
pack [0x7fffffffff],
pack [0x7ffffdffff],
pack [0x77ffffffff],
pack [0x7fffffffff],
pack [0x75bf6fbff7],
pack [0x64b967ab75],
pack [0x85cbd5feb],
pack [0x7fffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xc8d45d394eb94ba729d72a9d729cbac35158a75ca72e98af49a95d39ab76dc76b56edb8ed5b8edbb5794eb956e3b6ed5b4e5b8ed4],
pack [0xddf63b6edbeda76ddb7db1b7db76dce7df7c6df6ddb73db7789bf7fd77d9f7df6efb3efbe3efbe6fbbdff7fcfbef9beefff3efbee],
pack [0xc4410802008001004010040100401061041100401004161a1b99cc9311044104222088208882088222d2492620822088b24882086],
pack [0xbbbef7fdff7fdeffbfeffbfeffbfef0efbeeffbfeffbd825e465336ceefbbefb9ddf77df777df77ddc0db6d9df7ddf772db77df70]]; let ends := pivots (width 420) 15 baseCode; let startsPilot := (width 420) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 420 startsPilot (fun x => ([ pack [0x0],
pack [0x4],
pack [0x0],
pack [0x4],
pack [0x4],
pack [0x4],
pack [0x4],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 420) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x3fe1943fd0ca0de00800063efff199cef7f9fbf27be7f9479c6e9031c40064010fffeffa3ff3bbfe51f77]; let hi := pack [0x2aadb40c55da0de0090006354a4da632103115094146e843c56e9871c61164018c029371d2788d5410f17]; Veto.mk 338 [(inflate 338 193 (lo) [ pack [0xfe1cf08a1fffe7f7febb7dfbff7ffddfbffbfffffdfff7ff],
pack [0x101c00e0120001800014482118038c181a0103010705003c0],
pack [0x3311fac000000880000000308130504000000202000808],
pack [0xaa0ce0000b6b67f77cbb7dea454600001febc8ed8daab430]]),(inflate 338 193 (lo) [ pack [0x1ebf39fffff6b790c8bffffffba39ffffbffff112705ba3ca],
pack [0xee00e0001feb61c70e8b7c6a45c60000402bceed8daffc37],
pack [0x1be0ce0002bebe7f77c8b7c6a45460000002bceed8daaf430],
pack [0x1f31fffc014180880000005ba39ffff80043112724003c8]]),(inflate 338 102 (hi &&& lo) [ pack [0x80170000204808bf270c130],
pack [0x0],
pack [0x80170000204808bf270c130],
pack [0x0]]),(inflate 338 102 (hi &&& lo) [ pack [0x3ff7fe8ffffdff7f741def7fcf],
pack [0x2feefb00e0218c39fe2108038],
pack [0x3fffff01e021bc3ffe213a0f8],
pack [0x3c00000fe1fc0400001c605f07]])] (minus hi lo) [[0xd8d83a7b,0x50481300,0x7c6edb1c,0x2000080],[0x25ff,0xffffffff,0x0,0x0],[0x2727c504,0x0,0x80079df,0x40480000],[0x2f27dd1c,0x2626e0e3,0xf6fee2e3,0x9011c18],[0xd8d8dbb8,0x88900c04,0x8b910c04,0x3426e163],[0xb7b726c7,0x0,0x1010500,0xa6b6e2e7],[0xd9d93ae3,0x1010018,0x919136fb,0x40480000]] [67, 69, 99, 121, 126, 138, 146, 157, 158, 160]) (Trim.mk 113 [[ pack [0x1ff4c131532a047ffbf648c1200ff],
pack [0x62708a89580000109c2b84f800],
pack [0x1ff401000000047ff1004080000ff],
pack [0x1ffbfeffffff867ffeffbf7fff8ff],
pack [0x1ff000000000047ff0000000000ff]],[ pack [0x1ff4c131532a047ffbf648c1200ff],
pack [0x62708a895b8800109c2b84ff00],
pack [0x1ff401000000047ff1004080000ff],
pack [0x1ffbfefffffffffffeffbf7ffffff],
pack [0x1ff000000000047ff0000000000ff]]] (inflate 113 84 (pack [0xffffffffffb800ffffffffff00]) [ pack [0xffffffffffffffcb7d6ff],
pack [0xfffffffffffffffffffff],
pack [0xffffffffffffffff7ffff],
pack [0xbffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0x2ee7bffbff9effbffffff],
pack [0x26619e9b5b9effbefbfff],
pack [0xfffffffffff12dcb7d6ff],
pack [0xfb6acbadfbfadbb6badff],
pack [0xfffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xc4a84ca91247122471244a92471244a8ac51ac68a8d16a9522a2c6b1469458d628d1628d6345a48e2458a358d15a1a9a14da329d5368ca754d24d229942325349b49ad735638d235546aa5e8b1556258e34aac4b1c68b1c691aae258a3458e348d54b55335c5646558a358d151a2d52a45458d628d28b1ac51a2c51ac68b091c48b146b1a2ab146b1a2a345aaad162a2c6b1469458d628d1628d6345ca2c6b1468b146b1a2b8af29cd650c8d4e2bca73558a358d151a2d52a45458d628d28b1ac51a2c51ac68b091c48b146b1a2b49a69662a44b1468b14691a2c68b12c51a2c51a468b98ad162aac4b1c695589638d1638d2355c4b15489628d1628d23458d4,0x5628d6345468b54a91516358a34a2c6b1468b146b1a2d247122c51ac68a],
pack [0xd4ec6db9565753e575354ed6575354ede5553d4cca99acb72a66579554eccaf2aa9b2aa9ea66acaea6caaa7a99be777e5dee5cb76fb972ddbd66d367ac5546f5934c9f2ef2ba9ea7654ed6fbb5372bcaea76e5795d4d95d4f53b6adaeb6caea7a9dafdfaefedb71bcaea6a9d953b1be6d4dcab2ba9db95657536575354ed5b556d95d4d53b7b5d6d5bbab773fe776aeed5b5d6fddab6badb6badab77eeed5b5d6db5d6d5bbfdb7bcbbeb1155bf6def2efcaea6a9d953b1be6d4dcab2ba9db95657536575354ed5b556d95d4d53b75936cdf6ed595d4f95d4d53b57bb56d75bed75b56efddbf76a6e5795d4edcaf2ba9b2ba9ea76d4fb7dab2ba9f2ba9aa76aed,0x72aa9ea6654cd65b95332bcaaa766579554d9554f53356575365553d4cd],
pack [0xa9318864a92aa412aa4a93012aa4a930928a4a911522300c95112a4a290225494524945254886255492514952210c230c4889841062261041a8b64e34199886a2d938866495525498a9318a66a8c9525548192a4aa924aa92a4c3e35559255495261e1366730cac9255495262a4c6299aa32549552064a92aa492aa4a930c6aab24aa92a4c26aab2accd599cd9ccd599aa6aab13354d5564d5565599699aa6aab26aab2acca61a5b99d06666198696e67255495262a4c6299aa32549552064a92aa492aa4a930c6aab24aa92a4c2a2db3cd89aa4aa904aa92a4c3666a9aaac1aaacab32d63ccd5192a4aa90325495524955254987dec73549552095525498681,0x494525488a9118064a889525148112a4a2924a292a44312aa4928a4a910],
pack [0xffdef3dff7fdff7fdff7fde7fdff7fdefffff7ffefffdf7bfefffdffffdfffbffffbffffbfff4ffbfeffffefffd03d903ab067fef2c19ffbcb0dbf1970eeff2c36fc68197feffbfef7fdef1ddf7bfeffbfef7fdff7fdff7fdff794efbeeffbfeffbd20c991413d35ffbfeffbdff7bc777deffbfeffbdff7fdff7fdff7fde9df7ddff7fdff7bdf7ddf773eee7073bbe777ddf7dceefbbefbbbefbbeee0777ddf7dddf7ddf772825e4645c3bbbca0979191ffbfeffbdff7bc777deffbfeffbdff7fdff7fdff7fde9df7ddff7fdff7ac36dc260f7dff7fdff7fdff7a5ddf77df777df77ddc180bbbef7fdff7fdeffbfeffbfeffbfef29301efbfeffbfeffbfef4f0,0x7ffffbfff7ffefbdff7ffeffffefffdffffdffffdfffa7fdff7ffff7ffe]]; let ends := pivots (width 2283) 15 baseCode; let startsPilot := (width 2283) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2283 startsPilot (fun x => ([ pack [0x3d00801],
pack [0x3ec9d95],
pack [0x3f00901],
pack [0x3d9d95],
pack [0x1fd9c94],
pack [0x2d9594],
pack [0x22d9594],
pack [0x3d10800],
pack [0x3c59495],
pack [0x0]][x]?).getD 0) (groupPaths 9 (width 2283) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xc00c981000000000000008636e4c0fe7f0000004c00308000000004d368c3b0000000000000c024c180000000000004637c983fdfe220127e5c24f8f7bfffffbfffff7ffffa00000000000000093001043801020000000001000024db684ba5e2b80128ede00000000000008c20030400000000000003f9bc862b05d8000000000000184c08012000000000008000003ff26db44b8a496846b7b1efffffa337aa000000000012004180000000000faf08b83ffbffff40601800000000004c0400000000000201800180000000000000002020800000000a]; let hi := pack [0x1f3f834603066f060c0600179c9033f0180000007b285ca004c00003b2c952840000000000007201a30009bc00003000b1c804600201ddfc711838e2608000000000000000007e000000000000036cc737e0709e6e07c0000038007db2c97f87d1f85fed1126400000000000071dd98e1cd9bc003000004064349d4fa2000000000000007b3f737f01f31200000800000c00d964baef5fff98948a600000044c8a4000000000004743828380200001040c745000000008f8cc60cde00002fb2dfc0120000003c7e1370604d07800006001bc7c8600e000054]; let ij := (mergePlanes (inflate 1779 394 (minus lo hi) [ pack [0x200000080000001000000140000776d81bdb6cdadb604000000400040000020000000001a66656008200000baabec0000],
pack [0x3fdffffff7ffffffeffffffebffff800000424800000003ffffffbfffbfffffdfffffffffc000001ff7dfffff454003ffff],
pack [0x0],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x321fc80607fffffa4ff481c0008042adb7e0001b35b6dfbc7fe00bff83ff4001f7ffff0ffc000001ff65fd1224540039f99],
pack [0x339fce07c7fffffb8fd70178b73d9aadb7e4241b35b6dfbffffffa7df00f7fb87801fff9fb5ddde93e301de9c415c13fffe],
pack [0x3f9ffeffc7ffffff8fdf3f78bf7fbaadb7e4249b35b6dfbffffffa7df00f7fb87801fff9fb5ddde93e301de9c415c13fffe],
pack [0x600100380000007020c08740804552481bdb64ca492040000004000c0080460000000004a22216018e02163baa3ec0001]]) (inflate 1779 455 (minus hi lo) [ pack [0x7ff8f03f3ff7f3fa11bf8bc60cbedbffbf705f07f03cfbfbc43fa6803e19e07867c09f3f067c41c9f420003b6e7e7e181ffc1cffc7c4fffedf],
pack [0x1f8300f0a07f002100008000000177f72efa0ffc7f834047efc597e41e21e07981f78f0ffe3feb7cfffff80000001e78003ff003f3f300000],
pack [0x7cf30c0080c07fe507c3fcf41e000000000003804c00001020000301d8060072087000000014000000027cd1d80181804000000c3c001d9],
pack [0x0],
pack [0x400000002b0003000158020000d0087e850fb900000007a70000fdfe00000007801079000000ff80001fff8000000000006400408000048000],
pack [0x4dffffffe11fff37ff48febfffd1ff81fff05efff7fffb79feffa681fffbfff87fcf86ffffff007fffe0007f7ffefffffffbffffffffffffff],
pack [0x3c00000000f000f000478180004e0000000026000000040c80005b000000000060000600000000400000000000400600001800004000000200],
pack [0x3ffffffde0ffc0ffeb07c7fff21f77f72ef81fffffff0827ffe0001fffffff81fff81ffffff013fffe0007bfebf01fff807ff003ffff000f9]])); let yx := (inflate 1779 455 (minus hi lo) [ pack [0x19e00cfc0047406f0003c303300002000000000c8033000050400018804019860300004ae0000080560005493e180006002bc000300300120],
pack [0x0],
pack [0x19e00cfc0047406f0003c303300002000000000c8033000050400018804019860300004ae0000080560005493e180006002bc000300300120],
pack [0x0],
pack [0x61ff30000b88073e00780fcc01f75f72ef80ff37fcc0007afa000077fbfe601fcf80fbf9ff0037fbc0002b6c1e01ff9803e3003cffc000d9],
pack [0x7e1fc3f3fff87ff9cfffc7feffffe8808d107f98fcc7ffff8f47ffff8e7c67ffe0f7ff0f561fffc83ebfffdfbfe3fe79fffd5fffdbd8ffffff],
pack [0x1ffffffc00ffc01ce00443fff01f77f72e000fff7fff0007efe00018ff87ff800cf800f561f00083ea0005b3ea201fff8015f003ffff000f9],
pack [0x7e0000003ff003fe31ffbbc000fe08808d107f0008000fff8101fffe00040007e0307f00a800ffc0015fff848141fe0007fea0ffc0000fff06]]); Veto.mk 1779 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3edc314460,0x200000000,0x363ce3b9f,0x8000],[0x3c9c31dc60,0x3fffffffff,0x0,0x0],[0x123ce3b9f,0x0,0x16d4379feb,0x0],[0x123ce3b9f,0x3fffffe7ff,0x3dbfffe7ff,0x240000000],[0x363c28381,0x3c480c781e,0x40001800,0x3dbfff67ff],[0x3c000c201e,0x1b7f39fe1,0x0,0x3dbfffffff],[0x3edc31c460,0x0,0x3c9c31c460,0x200000000]] [67, 69, 99, 120, 146, 157]) (let caps := (lookup2 892 7 141 10 [ pack [0x36],
pack [0x29],
pack [0x4],
pack [0x7f],
pack [0x4],
pack [0x14],
pack [0x28],
pack [0x4],
pack [0x3c],
pack [0x4]] [ pack [0x231],
pack [0x79],
pack [0x260],
pack [0x25d],
pack [0x0],
pack [0x3c9],
pack [0x103],
pack [0x240],
pack [0x3cf],
pack [0x0]] [ pack [0x864523a48ed6802e6f71f3edf10000009dfeefffc4562aa9ace70007fffff5effffffd3c332cc8d100840002cffe7ddfbffffa10582a52ef6c01bf56db6ddfe799e66688442000c537e75beeffffbec5c5d90ac5001fbffffffffe0040a4d80074910444800090052b264e60030c090],
pack [0x1882400000003fee6e71d3a9620000ff9dfeeeebdea1508142003fff699d71c6b9fffd40c00004089900fffacfee7ddcb9dff0020100240013fdbd56d369c600000000448047fec537e75bcef77fbfa8280164423ff6bb327369ffff804011ff80012044bffe000212040adff004012],
pack [0x1882400000000037b3be3c76e2000000e6053117dea1508142000006f67bde7dcffefec0c000040899000007739fcf33666ff00201002400100242fb6fb77e00000000448040017bccfce67999bdffa828016442001fc7edecdffb0000401000000120448000000212040a400004010]] [ pack [0x383f00bffb30000e6128000eced2d7f084],
pack [0x14734011bc648a3d0199a018812012d50000],
pack [0x78000648000010000000123c0050f7b],
pack [0x400000000000010000400000000001084]]); let marked := pack [0x220000000000000000000000000000000800000000000000000000000000000000000000000000000000000042000000000000000000000000200000000000000000080000000000000400000000]; Trim.mk 892 [caps.take 5,caps.drop 5] [ pack [0xffffffeffbbd803fffffcf997ffff400fffffeeb7ffffeefdbbd0007ffff391221c99affffffffd76ebc0007fffdbefefdcc6fffffffcd108003ff86da6ddfffffffffbb7fa001ffffdbffd7f72313fffffedbbc001fffb6f6e955007f9b76007fffdf544001fff8c6ddbb200ffedd0],
pack [0xffffffffffffc03fffffffffffffff00ffffffffffdfffffffffc007fffffffffffddfffffffffffffff0007ffffffffffff7fffeff73fffa403ff7ffffffffffffdfdffffe001ffffffffffffb35bbfff3bfffe401f9ffffefef5007f7ffe005fefffff4001ffffffffff200e7fffd],
pack [0xffffffffffffc03fffffffffffffff00ffffffffffffffffffffc007fffffffffffddfffffffffffffff0007ffffffffffff7ffffffffffffc03fffffffffffffffffffffff801fffffffffffffbdfffbffdffbfc01ff7fffffff9007ffffe007fffffff4001ffffffffff200fd7ffd],
pack [0xffffffffffffc03fffffffffffffff00ffffffffffffff7ffffd8007ffffffffeffddeffffffffffffff0007ffffffffffff7ffffffffffffc03fffffffffffffffffffffff801fffffffffffffbdfffffffffffc01ffffffffffd007ffffe007fffffff4001ffdfffffff200fffffd],
pack [0xfff9ffffffafc03ffffffffdffffbf00fffffffffffdffffffafc007fefffdffffeddfffffffffffffff0007ffffffffffff7ffffffffffffc03fffffffffffffffffffffff801fffffffffffffbdfffdfffffffc01ffffffffffd007ffffe007ffdffff4001ffffffffff200ffff7d],
pack [0xf1f8fc7bf5ef400c6f63f7effdffff007bffdffff1fcff7bfdefc0073b9cff7ffeb9917f3ffffbdff7ff0005fdeff7fdfbea3fffeff7bffffc03fd7ff5faf7ffffffbefffdf801fffffffffffffbdfbfbf3dfdcfc012b15f3f3eb8007d7ebc007fffffff0001fdd7bfaf5e0008c7e7d],
pack [0x3188c47215ce400c676070eefc667b0038ddc777b18ec7773ddec007bffef7effffddd2f3cff3bbef77b0005fdfaf7dfbfff3ffdeef73bffec03ff7ffdfeef79e779ddf7bbd801edf7ef7bfefffbddb7b73bbdcec01b9ddbbbbebc007f77ba0059e779ff4001ffffffffff00047777d],
pack [0xef7dbfeffbbd803ffeffefddffffff00ffffffffaf7dbeefdbbd4007ecffbdbb77cddfdbefdbf7776eff0002effdbeffffff7086d36ecd1080000686da6ddedf7edfbbbb7fb800d7bfdbfff7fffb9cdb5bf6dbbdc01ffffffffffd00069b76002f7fdfff40000668c6ddbb200fffffd],
pack [0xef7fbfdfff7bc03fffffffffeaddaf0095b6addfab5baddfb77bc007fffffffffffc5fa514b52aaad563000555da555bb77f1ffdbeddfbfffc03ffffffffff28a5295556a358016956e54b6addf8dcd6d6eeb77bc01ffffffffffc007ffffe0053adebff4001ffffffffff200fffffd],
pack [0x46371b9d6e73c015bbadbb77a5bbdf004b6e5bbc800201152452c006b77ad6eddf75df92cb42d5652adf0002cbb92cb76eff75693499d2ef7c01bbab6eb77a965a96aa295cb800d72dd2d6e5bbdbdcc040c60231c01fefededdfed003badde002e5b96ef40016bbd6b76ef200fbdbbd],
pack [0xffffffffffffc03fffffffffffffff00ffffffffffffffffffffc007fffffffffffddfffffffffffffff0007ffffffffffff7ffffffffffffc03fffffffffffffffffffffff801fffffffffffffbdfffffffffffc01ffffffffffd007ffffe007fffffff4001ffffffffff200fffffd]] [(inflate 892 8 (marked) [ pack [0x3f],
pack [0xff],
pack [0xff],
pack [0x0]]),(inflate 892 8 (marked) [ pack [0xc0],
pack [0x0],
pack [0xc0],
pack [0x0]])] (inflate 892 8 (marked) [ pack [0x0],
pack [0x0],
pack [0x3f],
pack [0xc0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0xff],
pack [0xff]]))),
(let baseCode := [ pack [0x954eb94e5d550082104508220820e76ccd8926892a92e53949c885984a09d38e53955c2a4de5163aa9ca71caa71ca72aa5484494526c2d8040d92ac956cca130d691090d6358e43cf999de65ac96d2ed2ed4baa9c5d394eb94ba729d72a9d729cbaaaa39472aa54e538e5cd6938a129c2d5538ba729d72974e53ae553ae53975540208411420882083964b6456d59d09636c95c68284a15521804a1e5b1e4291601431ed1abb3ce69537cb33ee228f5a4e284a70b7392444d2446ed99b124d125525ca7293960103aca957b13142d306aa9c5d394eb94ba729d72a9d729cbaab12468a468a552258a3458a348d1739c92226922348548a24891266194a2410c3,0x1a468b36b13ab4bdac4ead2f6a451524911bce4914549da911bdb335271272b345cacd14d596ef9cd5bf54bca673ce9c9162589d55fb55296e34189162589d55b25529734fa5555a554bee34d98a91a95fdac4d88a356348715dbca66654d1372999ad34b312208a4512448931a295489628d1628d234598d14aa44b1468b14691a2ca05452289224494d2446c68a552258a3458a348d1652389225422542654892389123892254989509952248e2448e2489525a84958a358d151a2d52a45458d628d28b1ac51a2c51ac68b2d22b45835159f4a22aa9a68b39c99b25d394eb954eb94e5d688a91d92d92d8175952ac71251449128a3554e2e9ca75ca5d394eb,0x9667c8541a455a1558a358d151a2d52a45458d628d28b1ac51a2c51ac68b2e5397472e95ed2254486b974ad74e53ae553ae53975b955569d729cba397b66b9d38e5b95472ab496aa7154ed38e52a9da71caa71cb72aa4d45615899589aa9da71caa71cb72a86a2b3b46a3b350821a7288bb52ab2da9552dd8dcaa74ab16dd162a74aa2d8d1455628d2345d8d545d638d2355c8716dca5b2d589696c68a2ab14691a2f12208a45124489b3284c363452b4589628d1628d2345d8d1455628d2345f9b46e3e3552f5589638d1638d2355d2389225422542654892389123892254e2542654892389123892254f9fceeeffab9f9f39a6d5b57eeffeae73fda9f9fac5,0xcba56aa7174e53ae52e9ca75caa75ca72eaaa8e539553955a71caa75ca72e94e3973ce892ed496d48a2a49223718c6666562697ac9d1955b1a5cb639c9d535abc311b386df3e534cab2ade33df5318ee3551758e348d56e228d8d148aac51a468b8db8ef2a8d8ed145628d2345e228f8d54bac4b1c68b1c691aadc6aa5d6258e3458e348d56e2441148a24891263452a912c51a2c51a468b31a295489628d1628d234596654261b2436e5397472e95f9f36dfab3baad3c68252adc55332d51b39da9ab39caadab3a7d2aaad2aa5d7228d63454a2d52ae98d12db71a6cc548d4a765626d6a3496a28ac51a468bc48822914491224a489451b1a28aac51a468bef,0xad90e2f1a2d5a2c6b1468b146b1a2dac51ac68a468b568b1ac51a2c51ac68b6d5a2b7f3ebac71a46ab76a5f5a9caf589697c451f1aa97589638d1638d2355b8d54bac4b1c68b1c691aada6925819342acd1342ad628d6345468b54a91516358a34a2c6b1468b146b1a2da8f671a2be3552eb12c71a2c71a46ab6c108ad410516f592a1555ce5d6453938a29550aab9c1691204415cba574e53ae553ae53975b2aaab94e5d1cbb974ae9ca75caa75ca72eb65555729cba39772e95ae9ca75caa75ca72eae252d3ae539748f2ce9a3673d3ae5b97472eb5ae9c5d3b4eb94ba769d72a9d72dcbabae3b4ed5ced5e9d72a9d72dcba5b8edddc6d539ac5f4eb94e5d1,0x69ca9527692524f9ad9aaea67ef5f3d5d6cdda351cb354a8c99cf8c8e24568a568a7556c62a952f97453b38aa97528c99c57c68a2ab14691a2f1aa8bac71a46ab6ad14b52fb65e8a2b14691a2e4a70bb38d15ec18914eb146b1a2a345aa548a8b1ac51a516358a3458a358d16dca72e8e5d2bda99da84eca1a4d3b46a9dac4f9aa631b5d231da543ba2c466a2d61d2cd1342b58ea3ac51a468b771b54e6b17dc1119a176d3aa2d4aacd397ae8a7671552ea55d738afa7d2aaad2aa7bb57e4d1651ace294eaa717516d395de75ce329d5deb610d18a91a95752c4ef5e4eab5735f38df70446685cb354a8c99cf8c9c91b94dca7556ce56597c6aa2eb1c691a],
pack [0x2524126491c8aa35468bc58d628d4ea76aadb4f4c7bab6eda69aefb79bb7c904992476bbef7797be648924939249224cebef77bffbf9bf6e5df3bf9dfdeff37dfddf9bdfffdeef75bd5bf5d7f95f9bf9bf9afe648c4932412789264824a4824c92391f6fadf37cfbbedbe9add6ed35b777cc9189264824f124c904949049924722a8d51a2f16358a353cefcf7fb5579b57f9df9c36cd3a76b3a6d3b49bdef7bbe9b775dbba5df5b6cea7eaeaf9d776b75bb4d6dddd6db3a9fababd4ed55b69e98f756ddb4d3db977d975bd6dada6badbe648c4932412789264824a4824c923915b54ed54ec6f6acaea7caea6a9da6b6d9d4fd5d5defdaab7ad9eedf796cf6fad,0x53d4ed7d4ec66b5f53b19ad7df3ae34faeaf5b6ceb8d36caeafa9dab755b5b5a7b6d69e32c61d54964c99bd6d1a75bd6da9da723234d92d4bc6152da9da723230492d4a75af2a35364bf59aead6d6658c8acb3775ddfbdf72ef3d6d9ad6a9e8cb66b69a7575b3ceed55bd6cf753b1bdab2ba9f2ba9aa76ba9d8ded595d4f95d4d53b5aef776aadeb67b9fababd4ec6f6acaea7caea6a9daf6aadab67ab673bcdab6aadf6aadab67bad9cef36adaab7daab6ad9ec9f3bcaea6a9d953b1be6d4dcab2ba9db95657536575354ed64b9eeef13cf4de9d9e6934e56b65bed7c912412724124491c5526af2bf2bf6dfb2eb7ed5b1da9f54f35f324624992093c493241,0xd191ad678973c9cfcaea6a9d953b1be6d4dcab2ba9db95657536575354ed6491247248c6fbbfdcdef92463712449049c904912476db96648248923edbe329fc9249126624cc7f1992332449249e648924929249224cebbefbfeeebeeee648924929249224cfdf7dfe329feefb7da92e767e39a7ff1cd3ff3deff6dc67cff3bbf6dc679fadde7f6badeb77fad9e776aadeb67f72efeff37dfefcdefd6cf3bb556f5b3f5b3ceed55bd6cffbfcdf7eb773fddab6badf6badab77fa99a672aa9ea66ddde279eb673bcdab6aadf6aadab67f6aadab67ab673bcdab6aadf6aadab67eb673bcdab6aadf6aadab67eb5e546a6c97eb7adb53b4e46469b25a97a74d6be57,0x9239b9923124c9049e2499209292093248e47dbeef9b6f9b9249292093248efb6fa75bd66b657fbe75c69f5d5fb7edcf7f2acffd96ebd6e953fd6f5b7b76f9dde72aa6ef7d6f7b6b76dcaf676d96f5bea769bcaea7a9dadd777addecfed75bd6efafefbedddf7bd9a66aa9ea66f72efa9d8ded595d4f95d4d53b5d4ec6f6acaea7caea6a9daeb679ddaab7ad9eea7637b565753e575354ed753b1bdab2ba9f2ba9aa76bf7fe6fbf6f7e491247248c6eb58854c8fe56afad59ac6a9cee75ad226ff14a6fb254566fad7951a9b25fecb5a9aa76acb1b1b34a9cb7acd756b6b32c645659bb96a75bb34cd553d4cdd6cf3bb556f5b3dcfaa79af5334ce5553d4cd86,0xb5baeef5335966579554f9554f5335e5553d4cd54cd65995e5553e5553d4cd6539997deede5753d4ed763cf6cb7b7355673ee5df53b1bdab2ba9f2ba9aa76ba9d8ded595d4f95d4d53b5aed67d19773acf5773af2aa9ea6654cd65b95332bcaaa766579554d9554f5335aef6b53adea7637b565753e575354ed6d34ead5349d2eb2cd54a89bfad696f6cdb1b92951375bd9f4d75c9231b2449049c904912471b72c924491f6d924636489209392092248e36e59248923edb24cc7e648924939249224ceb7d6c92491267df5975a54dfc90499246248e6e648c4932412789264824a4824c92391f6fbbe6dbe6e4924a4824c923bedbe9f6dee59bb6f241264918,0x6b5a991fc88563e32552946df3a4ead28fb9f2b57d659aa95137fdaaea61ccd1ccc2517e2a8f1a7ad696f6cdb1b92951375bd4cd339554f533753b4de5753d4ed6399ab1e7b3cecd33554f533652dcdb5a9d6ee5a9d6f9554f5332a66b2dca9995e5553b32bcaaa6caaa7a99ac92248e4918df6bff68df8e9a5dfe56aff6d5eb2a6b1a29677f3557eb3ec66badf5decf5773b5eeabed55bd6cf7db7b966edbf53b19ad7b86ed355265d6f75ad2ded9b637252a26eb7adda62ad329fc6ab55db2d53db365bb2d9b91ab45284e89bd4b769c6282b54da2c94204b54eb75bb79b32a6eefd4ec66b5d659aa95137f5abd98eda76c2515a4d3cd3d4ed3795d4f53],
pack [0xdadb6dbb663e75582b32b350d5563ddab656492054650a02927f1b453160b6fb66db810414492c69db76df6c6df6ddb718921a4824a30454b3470638319926e3b1b5373bc6f1b8da1304c4c0e2023063063019db7336edb6d866ddb6db5b6db76cc7c48200445220082087c128306940c33b6e66ddb6db0cdbb6db6b6db6ed98f9d560accacd435558f1c11d0e3e65b78ee383e35b364c98775b6473fe378df6f6d8ef8371501a0b242c962660851304a0c1a5030e82c90b25899bb56cac9240a8ca140524f152cd02400e0a460d24319db7336edb6d866ddb6db5b6db76cc7caca930293188d525548255495261f41648592c4cf1b355585665d082249ac218,0xa42930e12454d8c84915363204904a5a6266a0b241296b3626676ad8caac852490149249492d3ab79b7268614c9ea1296648926a6eb66e339b9bad6648926a6eff6e339ea14e6e2d9b8683491230cc93b3330e32144e84ea59ba61449ca5242a5127d6c8ceacc931aaac2b32ea4c6235495520955254987526311aa4aa904aa92a4c3d9b98d55615997b25899a93188d525548255495261cd55655991599cd3354d5560d55655997566734cd535558355595665f64d7255495262a4c6299aa32549552064a92aa492aa4a930fbc779926e3bf297377d6d91cf4104880b6edb6d8db6dbb6632050444044045820480190aca60b2ad14ccedb99b76db6c336edb6,0x2c4cf399378ef73b255495262a4c6299aa32549552064a92aa492aa4a930fb6ed98db338436af9b9dedb9c8edbb6fb636fb6edb8124619b7db76dc1250ec70b6fb6edb9db7394e76dcedbb6fb61db76df6d6df6ddb71a4924893309331db76df6d6df6ddb71249250ec710926aaf3d9cdd0f71e187b8f1873992ff9de3d8776aff9de7b566498d55615997566498d55615996a59b9926e3bda9b9dab324c6aab0accaacc931aaac2b32e649b8ed599cd3354d5560d55655997566498d55615997324dc75599cd3354d5560d55655994d55655991599cd3354d5560d55655995599cd3354d5560d55655995429cdc5b370d4252cc9124d4dd6cdc673921b1992a,0x6cce076dccdbb6db619b76db6d6db6ddb31f1208022202226df6d6db6ddb3020821ea132c59b0c092094b4c4cc429cdd09d5d0e02487488ea43a0c94141863116eccd81c3a84a5992249ab6eb66e339d49822255485261c85135665d31aaac2b32ff619e48db19e608955214986a59b526311aa4aa904aa92a4c3a93188d525548255495261d59926355585665d498c46a92aa412aa4a930ea4c6235495520955254987cc96dc77dcefb6ed98db338542658b3610cc61733485457221e800cd808631814589898150a73716cdc301c952549871c627447523c341a489186649d999871e2548e1cc112aa42930ab324c6aab0accbd9568a66acc931aaac2b32d9,0xc390a26a4460112a4a2904a292a443928a4a91029118044a928a4128a4a910e40808f427112aa42930f2447084083101211d4b36a4c6235495520955254987526311aa4aa904aa92a4c3922890549089e989089c94525488a9118064a889525148112a4a2924a292a443d9bd2a470d498c46a92aa412aa4a930fad919f2d9231d0480c33160341108281084206662c0c1c441b0cf6cce0dbb6db636db6ed98c40416dbb66010ed99c1b76db6c6db6ddb3188082db76cc021db7391db76df6c6df6ddb71aa6336fb6edb8aa824319b01b6db6ed99db3381db7336edb6d866ddb6db5b6db76cc7c482008880889b7db5b6db76cc082087850849360c6db6dbb667,0x542126820410105050206b002a6a448d620786630a09018662c062055492510251121308d59126341108281084206662c0c1a910404a290a442a4c1112aa42930e4a20922390473044aa90a4c321020e95238789523864a292a445488c0325444a928a4089525149251495221f6ddb31b667080488054422512410cc60804c5c19215157110868e1088854d86441426989089b1b669aaac2b32e142124d83184915363222020842192480e8221050210840ccc58183508626164d832b12c24490a4a04020850220425a8d6b3160184107b1a651a1088833b9b0c3d04a0c2226cd818612454d8ca09018662c06a04a242001012132cb30431a930444aa90a4],
pack [0xfdffffdfffb6dbee7ddc6efbbefbb76cc4fbbfd9a9defdbf6d69c100c09cffdff7fde61b6436030fbfeffbfeffbfeffbd36c61b6db200428084002001066c018104a0081304c261c2c88432021820020020c0fbfefffdffffdfffbffffbffffbfff6db7dcfbb8ddf77df76f0dfde06fe39f7fdfffbffffbfff7ffff7ffff7ffedb6fb9f771bbeefbeed001000203b800e02000f36ddbf7ef406dbf0b698260803b6e0aa000af9c3ddb1179992360cbc37f781bf8e70f76c45e664ed989f77fb353bdfb7edad0a021e1b8c785fbc0df8cfbfefffdffffdfffbffffbffffbfff6df77fde7fdef3beffbfeffbfeffbdb87bb622f3324c1efbeefbb9413dd86139e6,0xff7fdea0db28062836ca018a1b6db4219992c3ddb6d08df9992db313bdf77edfedfb7fb6b0d26dfefd9ff69fb35ac2f7b9b66d9410dbf18c4b1af7b9b66d9410dbf18c5ac2b11036fc62e0b7efde33601ddfe19d8324725404149fb357dbfb11ecd51b7e2bf771c77df77ddcbff7bcefbfeffbfeffbfef5ffbde77dff7fdff7fdff7a841e3befbbeee545e664ffdef3beffbfeffbfeffbd7befbbeee3eee70eefbbefbbbefbbeee5fbb9c3bbeefbeeefbeefbb941a25ffbfeffbdff7bc777deffbfeffbdff7fdff7fdff7fdea070266c018105788821b6fc2b8688860ffdffffdffffdfffb598db4304304203c3718e1f77bc45f3cf27dff7ffeffffefffdfff,0xf3329cee00e04081ffbfeffbdff7bc777deffbfeffbdff7fdff7fdff7fdebff7ffefffdf409400040ffdef3dff7fdff7fdff7fde6d9863feffbfef6d90000cffdff7fdeffbde3deffbdff7fdff7bfeffbfeffbfeffbd1b6db36cc36cc7bfeffbfeffbfeffbcdb6d90000906d945000622100001880000880c66c0000180808940000101fbb8e3befbbeee1fbb8e3befbbeee5404266c0181250040fddc71df7ddf773f771c77df77ddc99b00607eee70eefbbefbbbefbbeee1fbb8e3befbbeee4cd80307eee70eefbbefbbbefbbeee7befbbeee3eee70eefbbefbbbefbbeee7eee70eefbbefbbbefbbeee58562206df8c585ef736cdb2821b7e31896d80c4ffd,0xfff7deffbfff7ffff7ffeffffeffffefffdb6df77ddc7ddcffbfeffffefffddf7ddac2c906fcc436db6843332585622036fe3c2e1b700777ff0b836fefef1cee00777fc38b0bdee6d9b65010dbf18c47fef3cffbfeffbd760c9fbb91c77df77ddc541c45b600c47bcf3effbfef54041ffbde77dff7fdff7fdff7affdef3beffbfeffbfeffbd7eee38efbeefbb97fef79df7fdff7fdff7fdebff7bcefbfeffbfeffbfef5336003010203ff7ffefffdf585920df9902019426b5a87edd9ae3077fc818079026606796158881b7e317076ffbfef1e7bc03bbff879705bf7ef19b00eeff0c8dbfe3cf79e7dff7fdefddc71df7ddf772a2f9e793f771c77df77ddca2,0x7aec193fffbefffdffffdffffdfffafffff7ffe7ffefbfff7ffff7ffff7ffebaf776a393e7fdff7fdea9f32b7fe79ef89cca8083ff7bcefbfeffbfeffbfef5ffbde77dff7fdff7fdff7afddfee23ee75527ee757ffffbfff7ffefbdff7ffeffffefffdffffdffffdfffa8410dff1e7fef79df7fdff7fdff7fdea36fc54b6ff8d5c37e21dfff170effdffe7bde13bffe3cbbb80e27fff7dff7ffff7ffff7ffedbb8e7fdfffbeefffefbfeffffeffffefffdb771cffbfff7ddffbde7bfeffbfeffbfeffbd14847fdff7fde52e1b80eff8fffff7ffefffdf7bfefffdffffdfffbffffbffffbfff6db7ddf771f773feffbffffbfff77df7682f73601e33ffffdfffb,0x5841ff721b68ee5c3f9c3fff2c47b307fde68100cb86fc43bffe2c3fbfefbfefbfed8cb7fe7cf9970effdffe7bde13bffe3cfffe7dffffdfffbff79e7fdff7fdebf7fc4f994f33de79f7fdff7a9ff9e86ff8f236ff8f3ffffdfffbfff7deffbfff7ffff7ffeffffeffffefffd7fefffdfffbe8034803a41d20fb90201c80325076d6a1feeec800390777280717b839527ee750c210f7df77ddca0bdcd8078c836ca018ac1fde7a1fffbfcae1dffbffcf7bc277ffc796179991bfe717ddc9fbbffff7ffbff7bffde3d67ffffdfff67fef6b99bfeffe77709dffe3b5c37f79dc077fc720db28062b86fc43bffe2c3f7fbdfdefed8cb7fcf3ccffde79ff7fdff]]; let ends := pivots (width 12275) 15 baseCode; let startsPilot := (width 12275) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 12275 startsPilot (fun x => ([ pack [0x1e839e6ef7c004dbe286020c33032af01200020082d1a25fb3d7fe4e4],
pack [0x5c039ffeff881cdae2a70a05bf872bf3823b3e7882fde75ffbd7bffed],
pack [0x7b9b9dde2d61b8dbe23f580ca7932bf39003dfc8a0f4731fd017deeed],
pack [0x47998376dbe8bc1b02af1a0d7f972af1923966b8a2f9b657efc7ef9e8],
pack [0x679a0fba7ee9b8c3e23b5009e8940bf3923bf9f8206c5552fd94f7705],
pack [0x611801000821a80100395801c4140000803bfdb8201814000c0041b08],
pack [0x7c001180ca890c1000b14a05dd052352803bff78a23dc51a8e4001ba9],
pack [0x3e8a1ebcf7e994c3e2925208f80029a3120089c00245c14977d4f6405],
pack [0x39139efeb528b4d8e03d50095a960373923bf3f0a0adf75fffd7bbfed],
pack [0x43999d4028412898028e0a04279308800000049002c03204000308040],
pack [0x0]][x]?).getD 0) (groupPaths 9 (width 12275) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x400001f4981000d0000000010140000000000000fa4c084200e0e8002000020000000030bee97ac20e00180fbfe90e38000000000000381001965f5bb4d7ffdbf810102000000000001fe2d0001e114000034419b74be12c0bc001c20700000005100200182001000000000ad8095001ffffffffffff000f7ffd886407f530c003000000000000000000002b06000010400000015feffdf61901010000000000003fc5a0003c22800007f8058ffd14bd67cff7496702c00000000b87defffffff0fffebfdffbec3efffffff0d1066dd2f84b02f0003fff5ffddffffffe190102400000000001bbfa7fc0000097415d3a000000007dffffffe180930000000100,0xffffffffffffffffa4b4000120000007154021040100015204708db68024c8000004daa01260800000920000000893004800000000001fed00f99000001550000001f49a10400000010003ff9b52a5000003e9302010200000000000003e93020102000000007bffc3ffffbf7ffffff003ffff8313e1600e0c0001ffffffff5f9fdffff07ffc33081ffffe6feffa61601043cc7f106fc8002fbffffffc41ffff83efffffff003ffff07f7ff87fffdf7ffffff483fffe0ed00081fa700006066f3c049803000040000093401c1a0000000020000049a00e0d0000000019404980300006b0820000049a00e0d000000001ffe6f42cf000007d2604003400000000,0xa4dffff93f7fffffff03ffff87e2b80210e010000092d0000090000000100a80037804dc0000000000024d08701000008000000001268438080000400026d50049820080000000093405c020400000000000049a02e01020000000248004057f9bc00007dff1fffbffd9ff8ffeff7bfffad7bf8ff7bffc3fffeebef7eff4836fb81befffffa41b7fe0e4e01fd026e0800066f2c049802000059a07ff503e64080007b007d184140000000000000fa4c084200e0a800200002000000003cff9dc00003ffffe00000c710008000000000fea007ffae9814007ff800000000000030c000804c000000000000003ebafe80000007fcc75c42664b9e00001ffdefcff,0xc4e0ffbfc000010803c4e0e0000000010154080383000049371067fa5a0000049a00e0e0000000010000024d00707000000000e33400010300000000000000449a100789c1e2000000080000000073800000012680383800000000400604018c07dffe1ffffdfbffffff801ffffc19970a000001c700200000000017d003aefc1400400000c6001000000006f8018ef91400800000470800040000000001e019c71d311407bfebfffb0000000000000c006019000000000000003bcff00620000c6fb01cbe4f0020036fae0000000000000060218013040000000000000097dfd500400018ebb412efd9e40000bdff9fffb5f9fdffe3fffddffcbfffbbffffff,0x3bdfffd67eff8fff59ff9bfeffff7ff87fffdb37bffff802eff077ffffff883fffc1ff3f03c4e04000781fc0803810000537211df8137020002dc039c01810100000000000000449a100789c0e2000000080000000073ff9b80000518375ffffc08dc20cd12ffff1400000004980300005bebffffe4f7f9fc3f5efffffff107ffff07dffe1ffffd8504bffbfffffef80e00103202ffff1000bf7ffffff801ffffc1fdffff07ffc3ffffefff0ffffbefffffff807fffc1f07f81007060000d000004200f13838000000007]; let hi := pack [0x8000000b62ee983e69800006f64000000000000005b3b7b8f61e3eff7cdf0601c02014c84010853111c3c0300006f0070007e000000084090461a08449080024066288014c00000000600d200000ec7f00049226483002d0d0768227f8a0000002280dffe5ba84080000005520368002000000000000fff00000371bf802cf0660e000cc7c00000000000e54e94000652158001e001002010628800a6000000000c01a400001d8fe000807fa70002a42183008820005338f0c01f470200000000400000020040200000000042489922c00b4741da0c00080000000000106208000c0000000064401000000016818020601f000008000000008476c0000003fff,0x7ffc81b7f000003debc03eee010007bffffff64b801b3c00000b25e02d9bc240077ff80000366cedfd2a48000000e01280066e09800bbfc000000367eee95e600100040064ab5f80000016cddd7b7fd20000080000016cddd7afcd2000008000280000000000000f98000050ec148e61c0000600000000a06000001300010466200001801003fffdd000338027907ed01000000007cc00005000000000db8000000080078000200000000fc000010126da06f610f0f01990c00b626098018000016c1cc387cdf00000c00000b60e61c3e6f800006080b650800019422400000b64d01e300f8100a600190a5300000002d8bba60ffa600001,0x7cc00005000000000f980000a01f8501f81c38007ff6f3c0c9b800001fa3fe5e9c84032387c00f000001b2fc0e1e07c1c003800000d97e070f03e0e001d92d40b66609801c000016c9cc387cdf00000e00000b64e61c3e6f800007ddbd3a3a80603f8000000c0000002200f00100000001280070084003c000110108100fe08046201000007ea4001219190020181c3e00190d00b62609801a646000a0018b82600046602e63a4000000000000005b3b7b8f61e3eff7cdf0601c02014c300603fc000000000000038af800070000000015400005167808000000000000000000f2fe2ea1198100000000000414501e80000000338a3dd98f6614000000210300,0x231f004000000077e03a183c0e03e006f60807107800019088c490012400000365f8183c0f838006000001b2fc0c1e07c1c0035f046de40d000000000000013b64efe0743c73c4b9be9f0380f8018864000000d971078c13e90001b8d01b8c60180001400000000000007cc000028668a400000e28f800fc000000282e005103c18000000329e00780000019070071068300000003b8fe4108000000003e800e38e3fa20080018000000000000000032f01e0040780060000001c4301c76000033904ff001a08c200c90500000000000000797307c00663e00000000000768203de0000067144ff880241580014000c0000a0600002800000002800000000000,0x980007000a200e4010000800780002448400019f1100600000000ff80003800c0003a18380007e0007e060e001ac8c6a2000c8c1f001223063323e91000000000000013b64efe0743c73c4b9be9f0380f8018c00607f8002597b0000033724df30e90000c99bec1aa367800001a4140000110818a380200000001f300000a00000c00000308b4000000000fe7f9cc0c5fd0001bb844000000007e8000000000001c0002000001000f00004000000019b0000080f8000fc0c1c0032000001df80e860f0380e0018]; let ij := (mergePlanes (inflate 9810 3442 (minus lo hi) (decodeSymbols 3442 16 [ pack [0x55db],
pack [0x4fe7],
pack [0x0],
pack [0xffff],
pack [0x834d],
pack [0xba8b],
pack [0xfa0b],
pack [0x4f4]] [ pack [0xfffeab5b7ff7577cfff8e387878001e1e03e8755fb778000402009fffff9400001d7f97afecbfffebfffef97283fa57c387000002006010008003f007e4790798281000073ffc1400800000f20ffe083ffffffffffffffffffe000000003012008000700401d55f6dbbe6ab5b7ff6dbbe1078008000000000480008000018ac595401040155adbffadbbe4aa52000492011d7f97afeafb6ededb776010000001e03c00000780000700020010007e0388000d5ea39241bfa85f93d80f86203fc1e000003f07fdabbffffaaf5080218ec1e78bc100b040000000673e032009ab6feade040ebcf1f92adbfab7800c40000034c95ededb6c62172e09b9156dfd5bc0,0x3ffffe00080200181404003fdfbdffe4880a304aff3d4aa0f75500701cee3c9b0e0e1cf0041c21f11feeff94bfb57400b200000db67de8098304044501fffdffffd0000740038243f01209428404448240c1025000001fefdefff458c4000a50039c7810700e003841c278ce02001e03c00083878781842481114020260c1011140000e8c03f26180f8000003fffffff3cb76831efa8fbe6a10c8035fc1d57adde115b5feaf7fffbffdffffffffff],
pack [0x9201d5adfff8adff00000000000000000221faebf6dfc007361dc4884482afb77002001000401051042800408400100084081608001100800400008883f5dfbe010480040c000300810000816a7fe0a20003fffeed3efffffc0000000000000000000000000babfdb6ffdd5adfff5b6ff6d06ff7ff69ea8cea4d0a5d1800903a6a8011ff4ead6fff9b6ff25529000249008020010007f6bd7bd6edf04b02e0c0180320c100600010f001800c00018464046bbdc005a092a84c92cc0483b00ee1f800003f07fdfffffff75fbf7fd8003a38f47cc0483dfffff29ce3fcfff775bff57ffbf3a38f47dd6ffd5fec03b87f1dd000fd7bf6bf3a10f1c8c7eeb7feaff0,0x8c99eabf6b9d9e6a3b2000021824284884300488042141008207e0fc2118244018160000bc2220fcdef801ce3bd7c0d49aef7e2488a0d0db364866564407d24cf8d6fa86df40dfc1e8904a1420222413e34858d40000010c12146fbdc800f560863062f0de1fe86bc3106313190018032817860006c66b6a99959b436cd92199593d0122200c186007800001090224007009410305724818420020c0543afdb7fd46b53a8a74007012b012850404],
pack [0x6dfc00000006000080000000000000000021ac0000003ff849623b77bb7cb0488dd5fd6aff401051042ffdbb7bfeef80000401040000004100800040835f957b8080000003ffc1400000000120800083fffc000112c100000000000000000000000000000000000000000000000080000eb83ff5f096122a05b2e1a29000903a6aa011ffa000000040000daad6fffdb6ff5d5fd6aff000000020000fed8050600c01b06180300000a800c0070000c01206300000000092a84c92c80482200ec1e0000001001dffe0000000020000002a38d470804825e000b29ce31ce3f6000000007bf2a38d47000000000803b0791dd000000000003210f188c78000000000,0x1ddbbf2e195e26094c4dffdefbefcbf488430048bff5fbefbedffe03c10041408000e2000bc12205bfefff9cffbd7c0a457ed3d2098a32f24c9b799a9aeaff6ddfe96fa86df41dfc1f76fb5ebdfdddbe814b7832bfffef7df7e5f904237ff0a9f44085ef0be17e81bc2d8531904e01402bc17850005a59495666a64bc9326de66a6bb80800002106007000002f6fddbf060090103054a6e0a0008004041800000011500c425080000000fed7afbfb],
pack [0xbe622a520001520000000000000000000200511409200000000001abdf98000000230a38082000000000000000000000840816081f91f0b0847c008800a04a846174ffc40effb23c813fe0804a001e297ff0003fffff00000000000007e0f09f07fe00f83e045402490022a52000249000404002000000800000000007fc0000001e0000115290002490000000000000000230a380880942840912000202a08010020080004ffc1057c13e08f80114658044420000000000000000000000000000000000000000000008a0400000000000000000000000000000000000008a400a800000000000229002a0000000000000010284094000000000001148015000,0x2aedde02101800000000000025826280000100000040100008007e0fc2118244018160000bc2000a40000000000000040800242248821afbcf9f5ddf99557db6ef80078001f0041800000000000000000000000000000012c131455ce77feaf9f023022f05e0fe06bc100230319000801001782000242d6dd777e66bef3e7d777e6040122200c0000000000035baefcc0000000000000001042002080144502480040b5beae7ddb8b6955f79f3e8d]])) (inflate 9810 2321 (minus hi lo) (lookup2 2321 15 215 26 [ pack [0x22be],
pack [0x44b],
pack [0x414c],
pack [0x1000],
pack [0x3fcf],
pack [0x1bff],
pack [0x10],
pack [0x7b4f]] [ pack [0x2811596],
pack [0x218f121],
pack [0x27b8626],
pack [0x848],
pack [0x26b063],
pack [0x3f74f0c],
pack [0x20815],
pack [0x2d8e5ca]] [ pack [0xeffffb59de0ffe7eff03f19f9fe1ff3fbb1697f3f9c1fcffffff77bfcbfc1ce03e7f3fb3dd7cc8c960030460e32211864422e3ffef8febe10f7c7dfe26d98e0ffa3bca09fa03fdf8ff4fc7ff8fbc219f9f8e0fe7fbfff4f21f900007e4303fd7dee0e3c8066131040080ce380707ffd010380300001800f001c7ffffff3cf0cc03070782ca1c0fffff944fff73f8e40ea27e607c7fffea9fffffe210383000c0e3c31c77fbf06e800410004101f92fcf20061f3807c00001f0180ffe4efca000600183006018f038001c0180000c00781fff880008851880700033c7004032b2661b94a2004e7300003e8601e201c000b1f7ceeecff78cf4e807d1fec06f9c00,0x183ffde7273000fff3ed488c37f41f97f839c07cfe781c7ffbf6a4df699ff7f00ffdf],
pack [0x2c008263fe70018e006c0f800001813c3f76fff2063e3c818f8f703fc8001c003e013ff3dd7cc8cf79bd081ffcf1f87fae1fe10fa780f81ef2c3bc01df300f8fc239460df2ddc3073603807325a91fed8071f3601c7cc4900880e0fa20383e81cc47ff03fcf6ceb8db4ff000000980ae43f87c0307e01f019fffc00380fc30cdc3ff0682f800008000a336ff324004021186401c19c0777f1671ff23f8c0c70fe2c31ceef67072bc26607f400ffa3ffb81f998000000703e001c0f8040c0acfc1e4f8c0383f8b038e3fc3e0183f00f80ffff8f9fffffc109b231c000009e3389861804199a3dec0387c888262426c8c76eac802640fd980408099e90ffa407ff,0x1810fde72c2018000c6008ff31d01f900038007c0279fffffbf0a4c16991ca17e8f18],
pack [0xc0002007e70000e00600f800000000c7b9edcfe00383f80000f783ff802061001800c7ee683f9fff9bf1fe3030e279871e4ff81fff83f06c3c37f00571f81807e07fe046fdc01013f0781fba39ee41ff011c3fc0400fefe1ff020e7fc0801f9eef800c8046ac24328320e3e07c98086443c0c10c0e01c0e6007c003803c0000000700004808038000a33003be7cfc0f19ffc00079c0777f0000232238c0c700e000000000101fc01e20404000000ad100207f3e07f01039fc04007fff3ff3f3e2418c0380180000081e060860700e073f98786388853dc1700133e78041ffcdfe03dc9dd84c63c0063f8705e705c004a0a78377f3fd14fcf80675ffde5ffc00,0x1c10ffc18000000000601f8080101ff0040c2003001e007bfbf8a06035f1c217e0f00],
pack [0x180084c5df80000100900060601e00c0439990020000008006038049cc03e71fd980c002e6b30f0982012063e322319e642603804c080306018061004111818c5a114e056a0000010f01004aa104259210100084043024920c902003240818d08a20e000066331072082c0000007ffd017f80310c01800ff81c7fffffffcc001c0ff01007800000c3c80000202000402000040000fffe21f08003e11f83000cfe10000800010128424101f4104012ac5a0fe780000001000000406007000f3039c0f830063f84000ebfc0188600c007fdf98780008850000300000000000328006000400000c2000000880002000c00020a400024035000408001090c0040400,0x1bc0fdf954efe7000012b08c581bf39807ce3fb301801c017f11fb008210400810728]] [ pack [0x1fe5150117c1f176004000073864ccf8f0bca3d1cd81dfffec0e7c],
pack [0x1fa4190197ffe1cf60000007c79b320703032fd6321ae807b0ffa3],
pack [0x603ef94f900befff900000003c0001003c786c06cf8a14075f8180],
pack [0x2b06800200060400000000001000c404c090001bc07ec01ff],
pack [0x4100008034103010400000000000000000200800640000030e00]]))); let yx := (inflate 9810 2321 (minus hi lo) (lookup2 2321 7 98 6 [ pack [0x68],
pack [0x0],
pack [0x68],
pack [0x0],
pack [0x77],
pack [0x4b],
pack [0xe],
pack [0x61]] [ pack [0x1d],
pack [0x2c],
pack [0x11],
pack [0x2c],
pack [0x24],
pack [0x1a],
pack [0x1],
pack [0x3e]] [ pack [0xf20efc7fde818ff1c7fffe71f8fe7ff2c4e968003e07c00e067087c0071fe311d9fff00022b307068874e81cfcf1d8678e1b007e0007c0783c0080078820101c001000310000061ec0f87e0450411be001e03c0060330101e003c31800c0d8061107fc34bff1359f67cdf1c1f8367f79bc00033fc018e3fe1ff83ffc7f00cfc20000017e07f7fc0e3f1ef1dc418303f0f7803fff863f8ce009f0001e003fc0f0013f03000083803bc013a01d78017ac42f07e0c1f803e1c600e0760030005f0f803003e07c004e070c00019fe00c71ff0000779c7ffac21aaffecc0837be013b81fc237bbfb18c0f99c8386a206abffb4e0c548a4c37030103780a80218407ff,0x1cdfc384fffff1c7f9ff07f5a2fe00e3fc623b3ffe1ff8404075f9fca0e0801b300f],
pack [0xf3fffddda17ffe70ff63fe1f9fedfff38310db01f9f9c07ffff007c003fcdcee3e7ff3c1dd7c06071ffc8803e020301e2406007e0007d0e7ccbf00fe71c06fef81f807cf90fffcf9c04846042c2005800f9fcc03ffff0000000c3ce0033f3e061000e100046af3472082c00000082000040400d0c0071cfe01c030001000c0000000010002140c021314410041800000a200206000100880098000000000000001000021d1ac70001c0c40608068abde10206800000c1e38031f8f8030c073f380000000000040000802006860038e7f0001fe0388810125300100104810003200000022020e30306608c0943c94c00431f46c8a4c3ff8060c819490de2407ad,0x3ef002637fac7fff38d600c7fe58007f9b9dc7cffe01c000007131e820e75efef0ff],
pack [0x2200401000000000c0638e10180071320310d80000000000000004000300040000713000c400000708748803000020182004000e0000c0060080000041000180000006040000000100000000200004000010000004000000000020000008000000000203400e086098020000000000064007fc00bfe000000000000000033bfc3f00fe9f80a15071c06bbefc0001014055800a9c00001560f67fc1e607c5ff001ed7fc5e2e4010001fe000c2039604204020480000001000000400000000620003c07c1f8007b1f81003fe005ff0000020665e0008810000300000000010010981782359ba0c2000000880002000c00020a400024035000408001090c00407ad,0x600080000e260000404044c9148004001a0006]] [ pack [0x7731e7f],
pack [0x1cfe380],
pack [0x7c00001c00]])); Veto.mk 9810 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1f8c0000381fde402f47c6b6824ffe88d3441e15417fff8bffef,0x26a0514756454000000000000000016a8000000000014c69887500,0x26a0514756454001ffc0f839407ff7fff72c9be1ea9ffffff7ffff,0x200000200000080000],[0x7ffffffffffffffe003f07c6bf80080008dff41e17e00000000000,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x80000],[0x7fe073ffffc7e021bfd0b839497db001772c9be1ea9e80007c0010,0x0,0x208ac44010791bde402f47c6b6824ebdbffffdefffefffbe03feff,0x80000],[0x7fe073ffffc7e021ffd0f839497ff69df72c9be1ea9fffbef7eeff,0x5d7fbfbfeffafffffffffffffffffe9dfff36ffffd7fffbeffeeff,0x21f8c00003c1fdfbfefbffff6fdb9437ff36ffffd7e8041740110,0x5d6033bfefc2e020401040000902469c8000000000017fbe83eeef],[0x1f8c0000380401ffc0f839407ff7fff7202bf1e83fffff7fffff,0x585fae38a9f8a4204010400009024684400c921002902396ff82ef,0x7fe073ffff87e0204010400009024684000c9000028023960b82ef,0x1f8c0000781fdfbfefbffff6fdb8017ff34ffffd5e8000f40010],[0x7fe073ffff87fbffbfffbffffffdb9637fffffeffffe8041801110,0x229fcc40103d1bdfbfefbffff6fdb9633ffffdefffee8041741110,0x5d6033bfefc2e02000100000090000000000000000000000000000,0x229fcc40103d1fdfbfefbffff6fdb9637ffffffffffe8041741110],[0x1f8c0000381fde402f47c6b6824ffe88d3641e15617fff8bffef,0x10000800002000000000000000000100000000000001000000800,0x595faeb8a9babffe003f07c6bf80097a88d3641e15615c69887d00,0x0]] [46, 67, 69, 74, 99, 121, 138, 146, 157, 158]) (let caps := (lookup2 3832 7 781 15 [ pack [0x72],
pack [0x4d],
pack [0x20],
pack [0x7f],
pack [0x20],
pack [0x38],
pack [0x4],
pack [0x20],
pack [0x3c],
pack [0x20]] [ pack [0x101c],
pack [0x100c],
pack [0x1940],
pack [0x2b5d],
pack [0x400],
pack [0x6446],
pack [0x646c],
pack [0x6500],
pack [0x7fe],
pack [0x0]] [ pack [0x4d08c8ae080d2cc3373ec6950f6bd400a07e496487ffccf429fff14db37ddc15ba6e771dc03b8007ff7aa3faf3fc7e77ff88bf4b3ebc3dec22351b548af0ed2805c18802da21200f5b0ec00e0f4a3da242019b05805f931c4880c32b689480941b00bfd306ca072fffd3a8fb74bcc11900200f12fcea524303daa6db091072eca02b0302a8dec7bd01610ed6fca8557dc1d28b6894881206c02ef7d8d2a1ed7a80280fdb5da02800abfffc0103103df7c5fff8021123181ffffe1d38f96e3ff8282d83ff28140101745a3fffffc4404851105107ffbfffef6deffff00018818c0ffdff0f9dbdf084be129f3c7e5ffff8411410620fffffff32884ae8c4816075,0x7fc3e835dadc76fdc408530009b7d677f84f3280073913d1883fff96ca0810780cf7db3fff982ba9cbcf40f36feed6101e42800f7bb5cfd362b524c0492300bf763881e03b32f91a88374f906404dbe93bfc27994007bd1bc94805dfe7000b7e59000014ff4994953ffd36cdf760450e8289ffe7ebb5b81010d8003ffc161f47d3faeac9fbe9d404d800fffbfcff71f8fedff987f008097ce53a8077000fffdb47f4f1f8ff77fd45f810b899be7cd419891f8007bc8818e1a21fdd8e003a07aa6db09083f0650780c402fb91c20607f40db6120072eca0c0fffabfc3311031],
pack [0x4c0defef007dfcc9b20a0280050200038024000007ffc000000007ffbf7ffc5ffb5000000218040000febffeffffffffff88bfefbff83fecfff03bd7ffc0ef2fc701ebe3c8010538001200081f6e380000410000001000006ebec7af0004070008003fda02000ff3fff3fffbffffc01b4480affaf8000008038006000808002000008400000a0420c2000001f80001ffffd2af0004020002000641405000a040006009000000282e100000804c3148771e0d88e1921a19bf021f1d20e7fe2100a665e6080453148c067fc00000024135104d3b39e408ffeffef83b10e1910d1cdf810fcf93fff00042479833fe5c0d9ff6fd4dccffe8051fbb8e4beac3068000,0x5fdf81f7df02ffffe03f532401955014800800001c080280003ffffdff80200800ffdb4fffdf7ffffffc05fb7e4800080200000e60001ff766b7c010800000b0400040200002600000a600006c00ca280a400400000c080200000052000610000008e1e1ff6800000007fefdffe2fd600000007fefbff83f5810210000f7fffffffbffe94028001100020007ffff77fffffff98ffdfdfd20020004300040003bfffefffffffffd45ff7dfebfffffc01febff07ffbfff7f81f21c0800094200004000021020000601f7e38000044002000c001025002000fbfffaafdff000fd],
pack [0xb00ad019000a0309320a0280050200038024000007ffc00001fff94df3eddfb48450000002180407ff6be3dbd3ec7a77ffff7312483821fb0030076c00c01dd83903941cc8010538001200080c91c80000410000001000005941f8530004070008003ff60200071fffdf803c703c001cc4805f0538000008038006000808002000008400000a0420c2000001f8000124c1ed530004020002000641405000a040006009000000382e17fffc804c317868c9fff8e1921a19bf021ce2d8e1613ff8a66d9bff0453148d0592bfffffc24135104d3b3fe408ff9d69effff0e1910d1cdf810e306fbce00042b02e302903fffff6fd4dccffe8051f76f1f45c23068000,0xe7e20028200174104008ac2401955014800800001c080280003fff96cb80200800f1e7ffffb88381c3c00af4824800080200000e600008dbf9480010800000f0400040200002600000a600007200ca280a400400000c080200000052000610000008e1e1ffd800003ffd37cff77d42800001ffe7fbf5bfd0a010213fff1e1f47d3fe6a9d402800110002fffbfcfff9b8dedffff3320a092002000430004fffdf47b5f1e8ff77fefb989209d9be7cc0f8941f0007e40078818de40800094200004000021020000606c81c8000044002000c001025002000c3ffff7fe3000022]] [ pack [0x177cc0007ffd387f17f9ffa060f20060000ef188c98512ac905d3f3862684a96bfa9210c55a8c9fe55f7bf9e3fe0d03ffff77ec001fff20927024432a2a7ff2bcbf5f7039e0779c5ff7ffd0000c1380002c07c0313847e0140200f80ec2807f002bc],
pack [0xcbcc0000002e582e84310600181000000121deefe6fbbf27f7fd1f05f7fefdfda01e1af7ffffe301ea630c0f0603000001c9ec000000b5df0c36d7ffff8180f0f1c73018c090cba29c023000005000001bff81d4f7e7c1fc033ff03fe00ffc00fc0],
pack [0x40314306801380238451018220c001a30000040330221100002d800041204081e76000202112033a0a6393e0100401e0004011451a00000c2200004504018d0d0228c00010210d6280020c00002c068a0000001308186003fcc000061f300000007],
pack [0x143000028100080800000070001a3001021100104400808002002080102000280050800000024008c4000c00000000000014500004a2080092800000012000800000020080020200000000003868a08ff8001f1c78000023ff000000ffc0003c]]); let marked := pack [0xd880000000000000000000000210000000208000000000000000000000000000000000000000000003b100000000000000000000000000000000000000d9000000000000000000000000000000000,0x110000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 3832 [caps.take 5,caps.drop 5] [ pack [0x80081b00604320263732469709040000bb48004001703fffc4000fffff554291f2ffffffffe7f60000ffffff6d936407c1ff80ffec003db744081a790000c8bb40010d808a60828fdf6c000000580c261801db2c000ab10800d00402288200d5500037bd84ca0f637d5c38ffff90335fff40836018600181b00404db043073888000860d06d200408240f00018040180d000026882181a108006e640d0c02080002ed000000000410c0003fffc7745780e0007ffd23a3bbfe41fe20635f00007fea2b800ffff990053f0c000003ffff73cf739906d20f5f800c0000fffd11d1ddff00ff0037d004003e0799e7800000ffff4d0c02efe885216ef9221220049a0,0xc7f801786103b020f000e00041b4d236f8c87112277b7200080b8001a400106da0600781d0a40101066c08558f0a001e7a83841ba900df7ba968e053c163f8f8542081a8c002601c1037fa001980ca681bfc70b8c917ff60004800dbe7206b7e091000108807fef00007fffd55141e1ef6a0007ffd881786c7fef00003fffffe20660703fffbdecf71000007ffffb582c00e5ff4836403ffffffddcd0000003fffff6d9360060efc11f601fc2177a0d31e0007b6dd1053000f050c84202b380061b34087f28400000580a9b08003600108b6080077c080001e0788300f8083],
pack [0xf7bfdcb3fca397043fffffb74fffe060febfdfc006ff7fbbfc000fffaffd57b1fefbfffb7ffffe4000ffbff7ffff6e47fffffffffe2f3fffff8fb23fec39eff5f8e7dedcf3f1dfbdfe7fde8730e5cfb71d61f227b71ffb9f73e5ff63eec758e11f76373dffdf9ce37f7fbce66010334ec6fbef977fffffffdfffffdf9edff6fdf9abcf97afffdfffffff7fdffffe7cc1e5ffc3eec74c1e07dc87fffff6e9fffe0c3f2ffff48138239c0003feffffcff73e0007fdffffffffffff7fe179eb8007f5e3b800f7feffbcfffac000003b7ffffffffff9ffffffff7ee8000fff7fffffffffffbff3fffefcffeef97dfb90000ffffffffffffffffffffffefff7cffbff,0xdffffeffffec7ffffeff7d2d6dbff7fffbf9fdffefffffdfddfdfa4d3fbbbeffff7fffcfffffafffffffffeffffffffffffffffcdbbdffffdbfdffffffff7ffffffffffffffd9bbd7fbfffbb7fcd5ff9fffdf8fefff7ffff8fddfcfffffffffffbfffffffffff76fc007fefffffffdffebfe007ffffffff9fff7fb8003fffffffbe67fdfbfffff7fffff0007fffffffffffff7ffffdfffffdafebffddff0003b7ffffdffffff9fbf3f3fffffffffff7efdfbddcbf6edfff7f7effffffffffffff5ff6fdebba775cfee5cfffbffffbfffdebf3dffb6f4f9bfefefcbb20f3b7f],
pack [0xffcfff7dbffffffffff23ffffb7c3ffffdffe7fffffffffffe000ffffffffffffffffdfff3fffff800fffbffffffffffbff77ffbffffffffffffffffffffffffffffffffffddfffffd97ffeffffffffffffffffffffffffffffffffff7f7fffe7fffbfffe7ffe793f7ffefffff983ffff9bcffefbff8d5ffbfff8fffef7e7bfffeb4fff8d2937802fffeab79ff8fd3befffc7ffff7ff9f9fffeffe4fffff6f87fffffff9ffff3d7e5c0003ffffffcfff3e0007ffffffffffe7dfff27ffffc007fff7fc00ff7bfffeefafc000003ff7bffffffff9ffdfffd7fef8000ffffffffffff3efff93ffff7b53efe1fbe790000fee3fffddffff8d5fbfebdbe29bfeff1a,0xdffffffffffffffffffffffffffffdffff7e7fd7ffffbffffffffeedffffffffff7fffcfffffffffffffffffffffffffffffffffffffffffffffbffffedfffffffffffffffffffffbffffffffffffffffff7bfbfebfffabfffffffffbfaff6dfffff7fffffffffffc007fffffffffffffffe007fffffffffffffffc003ffffffffffffffffffffffffff0007ffffffffffffffffffffffffffffe7fffff0003ff7fffffffffdfffbffdfffd3fff6ffffffffffff7ffff4fffffffffffffffffffffff7efffffffffffffffffffffffffffffdefdfbfffeffffffeffffbffff],
pack [0xffffffffffffffffffffdfffffcfcffffffffdfffffffffffe000ffffffffffffffffffffffffff800ffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffefffeffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffbfffffffffff7bfffffff7ffffffffffffdfffff7ffffffdfffffdfffffbfffffffffffffffffffffffffffbfffff5fbfffffff77ffffffffc0003efffffcf7f2e0007fffffffffffdffffe7ffff4007fff7fc00fffffffef7ffc000003feffffffffff9ffeafffffef8000ffffffffffffe3f7ff3bde7bcffcff9fffffc000ffffffffffffffaffffffffffffffffef,0xdfffffffffffffff7ffffffedbfbfff10fdfff7ffffcfffffbfffeedfdff5e7fff7fbfcffeffff7de303effff3ffffdf9fffffeffffe1effffd7f5bffff495ffff3df9fcfff3ffe7ffff47fffffffdfffc0ffffffffffdffffffe4c469f7ffa37fbf9bebffffffffc007fffffffffffffffe007fffffffffffffffc003ffffffffffffffffffffffffe70007fffffffeffffdfffbfffdffffffffffffff0003ffffffffffffffffffffffffd3fffffffffffffffffffffffffffffcf7dffbffa7ffbffffffffdffffffffffdefbfffffefffffffffffffafffffefffffffff],
pack [0xdefdf7efd7fefdfbfedffffbffffffffe7ffffffffddfffdfe000fffffffffffbffffffffffffff800ffffffffffffffffffffffffffff7bffffffefffefffdeefbff777fffffffffffffffdffbf7fffffffffdffffdffffff7faffffffffffffffffffffffffff3fffffffffffffdbffffffcffe79fffff6ffbffffffffffffffffffffffbfffffffffffffe7ffffff3ffffffffffffffffffb9bffff7ffffffff1fffffffffffffc0003fddfffceef340000ffffffffff7fffffe7ff9fc005fff7dc00fefffefeffff8000003fffdfffeffff9fbfffe3ffef80001ffffffffff9ffffff3ffffffffaff8ff9ffc000dffffeffffdffffffffffffffffffffff,0x9bb17d0fbefbffdf8fffbff7ffffdcfffd7ffefdff8f1ff3fefebeecd3ddffffdf6b75cffdeb7b937b93fffefffdfff11f7cfbcfefd7f19feeff9fffffbf87ffeffffff73fffeffffffffeffbbfeffef7bfebfff7eff8f1ffbfefffbffffffffeff8efeffdfffdffc007ffffffffeffffff6007fffbff7bfdfffbfc003ffffffffffffffffbffdff76ff0007fdfff7fffffbbefd7fbdfefffffffffffff0003ffffffffffffff7fffffffffffffffffff7fffa7defffffdffdbefbfffff6e7ffffffffffffffff7dfbf7de7ffffcdebffffffffffffffffffbbfeffff5effe],
pack [0x7bf7fffe1fbfffc9fe1f97f9ffcbdfbfe4be797ffa0fbea23a000ff7bdeeff7e4dfbfd7340fe89f800adbadddf6fdbff35b66bb0d3dec2dcbb77edf6ffff37efbffefbffef9ffd7bf9976fffffeffefbeffff5feddffdffffffffbff95fff78ebdebea4307a1e510f59ac200607ffca600bf7fffff8f7af36bfaf7b1ef50487e1efffffaf81ef7bd25f3aef7ffffffffffffffddffebf3effbff93faff3ffd7bf7f12fdf5ffffffe700003cc1ff88e87340000d03dc7fc5e3bf27de0f204c006f775e400b75bf6fe4c0500000029e40ffb03ff4171df10475cf80001d03ee3fe2f1ff93ff185e7bffe0f803984fc0008601e23ffdff2f7a8f918ffbe1fffff5f,0x1837fe8f9ef447cf0f661edbfff0fc390f7e1ee411089070f7907ca4cffffb77df77f84bfdb0fffffb03d13a73f5fff09d7cf9e3f6f73080769717b0fe1c871fa7bd99c43f7bf4e7b148034fffbfe87e1c07bf0f7208088070b7a7e439cc1403f6fffc6bfffffe4f0007cabff03d199ff47c007ceffcae4677ee5fc003efeffbf7ddedffff93fe8ffcbe0004df0afc6bfe48be776366bbffdaffc1ff73c0002bf0affe2bff45ffbbe1469803ffc23d01c3dde7ff7bfe207a50f7f1ef44b087ef7f1cf6200e78fffffffffe3def94d7fdef63dec0087f1efb41f06ffff9fd08],
pack [0x73b7debbfcbbd71daf3df73ddefbffaffebe5f67eeaf3f0b78000fffafebd52d6cd1f87a1efc2dc000eebfd6dfebfaf57712eea69a1ed1dcf75a83b3cd7b8ee7bae7dbdcc3a35d3918761c173ee5cc3b35c794743b3f6ab7fbbdff7708cd678998466e52da011513dd2bd7006077fee206eb6fd57deffefffbdefe111acdc460116b4b9aa97cf7ffe7f3fef7bdfefefffdeff708cd6373661095f7bee7bbdf7ff5ff2fdfddfbfabff00003feffbfcff73e0007fdffdfdfe09bff5de05140c007e1e3b000c3f0fe3cde68c000003b7fbfdfeffff9d5bffff5daf8000fff3ffbffe06ffdaff3a7ffbffe4f9029d0ec000ffeffeffff792f7bfef1ee7be5dcffbdf,0x47ff6f3dd6479ee7e7f5c7ffe30e3380ef19def19c4f00c777578ec1fbff3f7ff7ff8477bb8fcfffffd90cb71b76ffbfdbf7ff0966f306016975b3cf2dcff2db3dfdfcfdf7c946370c80146ff9f08709c07684ef78840e004337fe439df908296efffffffffe36f0007febfaf29dd9f0d7a006feff7ee7b6fc1ef4003e6ff7fdfddfabf17d7ebffafff0006ffff7ffffffd736effffff8bdafc39f873c0003b7faedfebfef7bb977b24982fffca691c49bbdd8772cdea73d2e3b57beff9fdefe11cae380708edcfee5c77ab7ff7f7fddc2235b7046111fae5e067fa0ff96d],
pack [0xce48e365f35c6cffc4d26cdbb9343bd30349a6db7dd4f8eed600057dff7feade5bbfcff7ffe7fff800fffffffffffffaeeeddffffff5cdb366eddb6d9a846d9a4519a5233d7ebfe6d7edfbf8cd1a33d5fbdc5beff7e8b568cc5a06acff7aff77f7ffffff3dfffff1cfdfb9ff9ffff35fffd40c6a8250848c342509eef5fbbfdfffd4b66d57f32842da4cd129420583861a102cf77afeecfdfff08a45995622857a40d020a25fcffffc000071dc7744683e000023923a3bbf641ee207bf9fc007bff7ec00fffffffebfffc0000016fbf7beffbff8ab60fe2ab6d0000023911d1ddf900ff0027e194343e178de1ffc000f5ffdddddfc6d085f24ef9b63e936c4a0,0xc7f9496d339bb699e999b3f7ff6e9be6fdeffbdcfffb7f6f6eeea6edf3c46d89006847cf576f538146fe7cf4ce48942c6249911f6ddeffffed6ecce34933eaf24c62663324c76fdefef7fefd89f2b7cff3fef7fdee7fff7fffeeff9bf7be7b7f6dd867b5b94f1ddac005f7fdffd6eb78fee4007f77bbb1b6d73fffc002ffffffffbbffe2ee3b1ddf77380007edfef7bbddd2ec95f52d22f7bfe7ffcffff0003ffffffffffffb756efffffffee57f97dbb706ba36cd9b5f8dad1c4a949b6662549eebdff7f6ffda30d1a389569468680bb3ddebefffdfff57bb1f047dffe6f6],
pack [0x1cfdb6cf47fed9fb49edf96ef6ffffff7ff7ffbfffa9e75dee000beffbfffdffb71532ccbf9977b8007af7fafbfefffdda5bb74f2dfbfb6addfa77cb77efdb56efbf737756ef7ff52afab77dffb7756ef7feaed96ef56ef7bf37addd5bbdefbbeaddcedafa347bf3dae7ff99ffefccb17feff8ddc5bfff7aec5bfa357befcd23677ffdfffd2dffffffbfffff85fbff7d262ffd1bbdf7f7fa27797dbf2fffdfffffdffffffffefffff00003ffffffcbff3c0007fffffffff1ffffbfe7cfff8005fff7dc005efffffeffffc000003ffffffffffff99efffffffee8000ffffffffff8ffffdff3fffeffff6e99e7fffc000ffffffffffd1fffffffff7ffff7ffbfff,0xdfd7dbff77beefbbdbff73ad244f2fcff3b7efffeef7efffddfde64d7be2af8a735ccfcf2f5faffefdfeffaddc5ab52fe2dbb77c5bbdefccdbfdefffbfff7fe2dde77e3fe4cd1b9def91fdb944613797e7f9dff7bff7f7ffffddda3fdefffffdfbffffff3b6cebbdc007bfefffebf6e60d62006369b7663b4cc1ac4001269b66ddddfa3c1194c9b024e700006c6d31b4dbb9126c3fbcdc8a6f997f32ef70001feff6fbfefffee2d5def96e2d3bc96abf6aff7d6dab77afdffabab77bffd5ddbbab57bf7d4ddbbf7dbb7756ef7bdddeb7756af7bfcd2b77eff4b8efd7f40ffd],
pack [0xbdff6ddfafedbbffc9e5b96ef2ddefff5dd3ffbffb7bd0a212000555b56eea5e49aa8d234046897800adaadd556d5bba24a449b0d3f7c6e5bbf7edd6ffdf372dd77ceeeb2ddefd52e5916ffbff6eb2ddeffa65badde2ddebeeee53bcb77bff6ee5bbfffe797efaf38ae7ffff9fefcff9ffdfbcbac377af3cdc25796ef7efbf97efdffcf77fe5bbdffe9f55af4373af5f2e13bcb73bf7edf96f792cb72dde12bdffd7f026ab7ecfeffc0002ab6addcb7f0a0007ffffffffe0ddfd9fe7cfff4002b775e400b55b56ee0c05c000002b55b9556d5bb9949fffd5caf8000ffffffffff06efecff2ffffffffeff9e7ff7c000ffffffffff0057affe9772ddfff7f96ef,0x5dcebfb6ef7fdb77f7eeeffe924b2dcb7796ef7ffa77edbfbbdbdea5efffe796ff17f84e2b5ffcfebdfdb7cb3cb76befe5b76ef4966be7e417bbfb5fb6cf7f25bbdf7e5fdbbc967be7c8b966e67f2416c5b34b67bff872e436335b2d9efff4dc966ffdffdefa154ac00556d5bbd6e971fbde007ffffff9fdba373b80009556d5bba27fc2ac6e377bdfff0007fffffffffff7e59bfcdbfe551046a68ddef0002b55b9556d5bb9152a3f1fffd2e4ffdf6efdfefadb96effdbff7596ef5dfcffa5596ef7fdebbb772fbf6eb2ddebdfbb94af2ddefffbb96ef7def5fadcff25fbb],
pack [0xefffedf7fffdfefdc9e5f96ef0b5ffff5f81bebffef6c355ae0002cb72ddfdf7b7140284af0156b8005a65bab2dcb778ca49974f2de33fe7ddba7fdb77ffff75fffffeff34fefff4a6f9f7fffffff34cfffe6fdb6ef76ef7ffaf7ddcff3bff7fe7fdf3affdfff8f38021477f9fe7ffffff7fffbfffffffffdffff9eef7ffbfdffffffdf7ffeddfffffbf7fdffffffffffffffcf77bffedfdfff97cbf2fff5fbfffdff6fffffffffffc000196e5bbcbf73a0007edfededde099fd1de78f9fc0016ef7dc004cb72ddeb7ff80000016cb74b2dcb7788a60fe2ab6d0000eedf76f6ef06e3e4ff27e1fffedafe1e3e7ec000ff6ff6f6ef00072bfe914249dffffbf5f,0xdc4eb7f2cd63f966f7ffcffffe482b8a76b7cffff8f7ec2e27771eed7ffffff7ff5fbfce024f547e3cfdafdfbdb76bdffdb76effad4adfffad6afb5fb7effdedbbdfffdfdbbfeffffffffeffffff3597e5bbdff7bffbf7ffffefff3bd6fffffdad5ff7f5ceb86ab5c0032dcb77eb76e1739e0035baddf9ddb92e57c0004b2dcb7799adfc004422718bdf0002b6b75add6ef5610ad8dbfc0027015e02ad700016cb74b2dcb77a6044ccf96feee0c9eaff7efc67ff9b76fffffffbb77bffddfdbf9ae7ffffdddfbfffffff77ef7fffbdf673ddefffff9fffff5effec4dfeffff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffe000ffffffffffffffffffffffffff800fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffff7bffffffffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfc0003ffffffcfff3e0007ffffffffffffffffe7ffffc007fff7fc00fffffffeffffc000003ffffffffffff9fffffffffef8000ffffffffffffffffff3ffffffffeff9fffffc000fffffffffffffffffffffffffffffffff,0xdffffffffffffffffffffffffffffffffffffffffffffffffffffeedfe7fffffff7fffcfffffffffffffffffffffffffffffffffffffffffffffffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbefffffffffdfffffffffc007fffffffffffffffe007fffffffffffffffc003ffffffffffffffffffffffffff0007fffffffffffffffffffffffffffffffffff0003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffefffffffff]] [(inflate 3832 23 (marked) [ pack [0xfafff],
pack [0x700000],
pack [0x707800],
pack [0x0]]),(inflate 3832 23 (marked) [ pack [0x705000],
pack [0x0],
pack [0x705000],
pack [0x0]])] (inflate 3832 23 (marked) [ pack [0x0],
pack [0x0],
pack [0xfffff],
pack [0x700000],
pack [0xf87ff],
pack [0x0],
pack [0x0],
pack [0xfffff],
pack [0x0],
pack [0x7800],
pack [0x700000],
pack [0x700000]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 705 105 (pack [0x167dbb40b5f121580000002000000100000000100000000000010000000000000e8a954bb3e8000000080000000000044942d2b009745e10000001e0000000240000400001f00000000000048000000020740000000000021]) [pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1fffffffc0000000000001fffff],
pack [0x1fffffffc000000000000000000],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x1fffffffc000000000000000000],
pack [0x3fffe00000000000000],
pack [0x1ffffffe3fffffffffe001ffff0],
pack [0x1ff00001c0001ff8001ffff800f],
pack [0xfc00000000007ff000006000],
pack [0x3fffc000000000800001ff0],
pack [0xfc0013fffe007fffffe0700f],
pack [0x1ff03ffec0001ff8007ffff8fff],
pack [0x7010f800070000180280000800],
pack [0x3817007c000000],
pack [0x3c4e1a64ccf739c560c],
pack [0x14cebe71f209c0062b0000065c0],
pack [0x2a009680000000000000000000],
pack [0x4482121500004b400011],
pack [0xffde443c51494b8021a6fb000b],
pack [0x197852be0a8267fa15e1122b1b0],
pack [0x17e19e23ffe80fff08cf5eb77],
pack [0x1ff3dfffd5fffff9fffffef9eff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffe00000],
pack [0x1fffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x180e3001bf801c0600d001fffee],
pack [0x7f1cffe407fe3f9ff2ffe00011],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffff]]; compactArchive 12 705 [rows[0]?.getD 0,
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
0,
rows[12]?.getD 0,
0,
rows[13]?.getD 0,
rows[14]?.getD 0,
0,
rows[15]?.getD 0,
0,
rows[16]?.getD 0,
0,
0,
0,
rows[17]?.getD 0,
rows[18]?.getD 0,
rows[19]?.getD 0,
rows[20]?.getD 0,
0,
rows[21]?.getD 0,
rows[22]?.getD 0,
0,
rows[23]?.getD 0,
rows[24]?.getD 0,
rows[25]?.getD 0,
0,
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
pack [0x1c0004000008200400ff001007fc008003fc0029000fffe00002d0007ff00000120008008804003fc006801ffe000008002241ed8000200e000c0038007c00120078200f808e00007c0001006000f800000b000fff8000410],
pack [0x380303f15701c01ffc034000020003400010000000000000000000000000000000000000000000000000000000000000000000],
pack [0x8f80700ffc00600000a02000000000040c0381e03e200010280b781b08c0000000070003c08c000018087041f00043f000c01c0007808304f00f807f003c8],
pack [0x400f6f6924c1800000000000000007e0303f194f80f801fe00c00000000000000004800000000000000000000000000002040000000000000000000000000000000000000000000000000000000000000800000000000000],
pack [0x2008000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x100006d080000f200c0fe080603f000000000060400601c1f8120400c0f83fc0c000081e000000000000000000000000000000009020001c00bc0c0c06238800000000000300e00238fc0238380c47880500c086070f8200],
pack [0xeffefe3e7bf73f9f038e1e7c1e38dc1f0e38c7403881e0318606c3e438873c3fdf7af7c57b07c0e38eb0bd2711e39cfb6ffde3002fdde303f03222438112645f866d7c66d0181f8124e309910702246560083841c4ce71ae],
pack [0xaf6000077f74319ce269da6311a6f3188186b0ac36411d0e77f803900640e3b03edf7d677f87389a6cc03000c9187a37fc9b5f8fbefd6b038e7f320271fffe1c7148621188001c70929a814004e3fffe0204262132b9eb6f],
pack [0x1ad09005ce1ad452d955b51beddfbed6fdf77ff30f36dafdedf7325ab5369b6dd5b127e0d6f4b6555b3e6a96a4d755eed9f1e8005b07b5da6d099129ec8956336cb6db4c70c6d3684155d6ccb3d91357fe229f14a9675cf5],
pack [0x135b393f2913fffabbdf76ed6cb556dadeb6dffaaed2cb6ab5bbead7bef2dd6dfabef50b9adaaef7df7b50edde6beedddb4683ffef44e5fb55be7fc955a44b3cadfec15ffdfb5aadfdfbfbffa6ab48ab2dfd1550a5814bc13],
pack [0x1ffffffffffffffe576baffadb6ebfc6356dbeff5d3db6f56bf7f5cad5bdb6dfbffffffffffd95daebffbd76b7b6dbffffffffffd7fffff6cb7df7ffebfffffe5bbffafbbff6b65bfef6fffffdd7ffdffffffebfffffbffff],
0,
0,
0,
0,
0,
rows[40]?.getD 0,
0,
0,
0,
0,
0,
rows[41]?.getD 0,
0,
0,
0,
0,
rows[42]?.getD 0,
0,
0,
0,
rows[43]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[44]?.getD 0,
0,
0,
0,
0,
rows[45]?.getD 0,
0,
0,
0,
0,
rows[46]?.getD 0,
rows[47]?.getD 0,
0,
0,
0,
rows[48]?.getD 0,
0,
0,
0,
0,
rows[49]?.getD 0,
rows[50]?.getD 0,
0,
0,
0,
pack [0x17ffffb8fffede0fff00003ff80001fffc0001cffff00000000cffff8000000061ffffff3fffffc0001fffe000000033fffdfe1e3effbfeffff003dfff8000ffff80fff0017fffff800001feffff0000fbfffff00000007ff],
pack [0x8000067000121f000ffffc007fffec003fffe3e000ffffffff3e0007fffffff9e000000c000003fffe7001fffffffcc000201e9c1004010000ff020007fff00007e000ffc8000007ffff8010000ffff0400000fffffff800],
0,
0,
0,
pack [0x1fff3f7effffffdfffb5d9bffdb35dfffffbe9fffffedb7af5ffffffeb5f7bb7f9ffffffffffffed74dffffb6bdd7dffffffffbf7fffffffffffbfff277dc7fdefdddf7dffffffffdf7dbffefc4efba7fffff267bfafdffff],
pack [0xfff2f66ffffffd800b5d9a005b35dc003fbe9fe000edb7af5ffe0006b5f7bb7f9fffffefff8002d74df001b6bdd7dffffffffb97ffffff0000fb320007dc7e4005cc00dfd8000005f7db9fc8000fba7e7e00007bfafdffff],
pack [0x1000101900000027ff4a265ffa4ca23ffc041601fff124850a001fff94a08448060000010007ffd28b20ffe494228200000000468000000ffff04cdf27023819efa31f72027fffffa08246037c4e0458181ff268405020000],
pack [0x1fff3f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff277ffffdefffdf7ffffffffffffffffffc4efffffffff26ffffffffff],
pack [0x1000d09800000007ff00001ff800003ffc000001fff0000000001fff80000000000000010007ffc00000ffe000000000000000060000000ffff00cdfff80001bff813ff0027fffff800006027fff0000181ffff0000000000],
pack [0x1c00f8dfc880008fff8cc6fffd552b3fff7916c1fff745e952561fffa8ca95cda8e002016007ffe55358ffe94a6aead110000117d080220ffff00fdfff8000ffff81fff0037fffff800007eaffff0000da5ffff00000006a0],
pack [0xff0e8c7ec8000d800bddfe005f77f0003fbfff0000fdffbf7ff00006bdffffff9f98300fea0002d77d8001b6bffffffffc1b1b1f8c0320000000300d88000e61000e08001000000000001fc83b10000e3c00d900000007e0],
pack [0x1000d09800000027ff42201ffa08803ffc040001fff0200408001fff94200000060000010007ffd28820ffe494000000000000460000000ffff00cdfff80001bff813ff0027fffff800006027fff0000181ffff0000000000],
pack [0x1ff0f8dfec8000ffffffffffffffff3ffffffff1ffffffffffff1ffffffffffffff98301fea7fffffff8ffffffffffffffc1b1f7f8c0320ffff00fdfff8000ffff81fff0037fffff800007feffff0000fbdffff00000007e0],
pack [0x1000101800000007ff00001ff800003ffc000001fff0000000001fff80000000000000010007ffc00000ffe000000000000000060000000ffff00cdf27000019ef811f70027fffff800006027c4e0000181ff260000000000],
pack [0x3d300007f7f0007fffffffffffffffffffffffffffffffffffffffffffffffff9f9fff81e9ffffffffffffffffffffffffffe0000fffc0fffffff1fffffffe3ffffffffff0ffffffffffffc7fffffffe003fffffffffffff],
pack [0x7ff2f00ffffff580000002000000100000001f000000000000f00000000000079fffffe3ff80000001800000000003ffffffeb03ffffff000000300000000e40000c00001000000000001fc80000000e3e000000000007ff],
0,
0,
pack [0xbff0f477ffedef800ffffc007fffe0003fffe30000ffffffff300007fffffff9ffffffedff8003fffe0001fffffffcffffdfff1c6ffbfeffff003dfff8000ffff80fff0017fffff800001feffff0000fbdffff00000007e0],
pack [0xbff0f677ffffff800ffffc007fffec003fffe3e000ffffffff3e0007fffffff9ffffffedff8003fffe7001fffffffcffffffff9c7fffffffffff3fffffffffffffefffffdfffffffffff9fffffffffffffffffffffffffff],
pack [0xbff0f677ffffff800ffffc007fffec003fffe3e000ffffffff3e0007fffffff9ffffffedff8003fffe7001fffffffcffffffff9c7fffffffffff3fffffffffffffefffffdfffffffffff9fffffffffffffffffffffffffff],
pack [0xbff0f677ffffff800ffffc007fffec003fffe3e000ffffffff3e0007fffffff9ffffffedff8003fffe7001fffffffcffffffff9c7fffffffffff3fffffffffffffefffffdfffffffffff9fffffffffffffffffffffffffff],
pack [0xbff0f677ffffff800ffffc007fffec003fffe3e000ffffffff3e0007fffffff9ffffffedff8003fffe7001fffffffcffffffff9c7fffffffffff3fffffffffffffefffffdfffffffffff9fffffffffffffffffffffffffff],
pack [0x1400f09880000007ff00003ff800013ffc0001c1fff00000000c1fff80000000600000012007ffc00018ffe000000030000000063800000000000c00000000000001000002000000000006000000000000000000000000000],
rows[51]?.getD 0,
0,
0,
0,
rows[52]?.getD 0,
0,
rows[53]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 12 checkpoint [(405, 406), (856, 918)] 7 (launchWindow 81 82) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xd4ab655b2ad2d39336a3832a35616c2d9282215956314b18a585590915ab30258e592ac956c534996806d34834b4ca130d913f22fc89c85f6149da8632c31a1ba3468d1ba291b25044291342c96d1564aa5ca66c45596c0b60ab26ab02350e595585564ab5ecf9a1dbe1ac68b7395779397482e395de555cea5592afe725bc44db6db36ccd93916be8d148d6b6c2634eb4cab0cc3a7d1b48e848ac94110ae9c352ad4706546ae228ee9c352ad59812c731d38ca35946912935193253252a96994261bb666d38ca9aca348949aa67325cc94ac9690486c94110ac9aac08d4395909156424564ab4ca130d5888486a8929f45fe44c85fc2ff4a4248c7463a5856d,0xfa5a43ba5bbbadbbbbbbbbb261ac6dde3c1dddb517fbfb557e7f6eb769c8d1635d2ab74ae39636cb552d774aa7548c25eedd0ddd71da438edd4ddb4cad39ce2aaad625769b2d96e2d96cb616cb665599562d96c95ce4cda5a6ca344e64a55697f9c96f6a4ec34d7468b0b617696d1564ab4b622ac2d82ac9aac08d4395855615db3354e4a92ad3284c376ccda7195359469129354ce64b9929592b255fce4b78892164e45afa3452225d386a55a8e0ca8d68ac5b2d85b22da2d392124b6a1236169c866c9088da848f2bf392ec52e8d1616d169c866cab0ab22b5336a2890528a455a52412455855bdab55076d42e92bfec0522d21246f17616cbb92da5ba70,0x8ea38b29a6534cb0c739464c9a6c448a561231954e5391c2300a294a1772e8ae9d729cbada812276c9a710519fd34e394e556fcaa2b0ac4ef248a7409faa4612d6368495b2bbada4d26eeee3af3b6f317e3dd0dc1dd764a70b6eed0d65f49d777776de62f6d32ad25dcdaec297682a2ed4248ed5cbb46a5da8d58bb6359774e466a5da352ed1aabb91a46692ee9c8cd4bc53e68f2dcd1cafc90a4bd34e394e5574d38e53955e5933a182c9ba749fb8ac5d814569d20152182b69128a1048445bca69966c9bb46abb5910b68d42da8aa95ba49c928b255255b91a9049524ba848bb974574eb94e5d7a7245a556438afd34e394e557c922b2002fe5351585627fa,0xdc5a45656d49a955628d6345468b568b1516358a34a2c6b1468b146b1a2e3729cba3974ace5d2b58a3458a358d154eb94e5d56d49a956d1aaf6ab56dbcead5b6e75b6eb5368eb5774ad5b754eadcba562dae96753aa56edaeaebe5cb1b74b3a6a96b5f5d3ae53975bb8bab7fbdfeaddf72a8a69c729caaddae3b4ed5efec9676d52efea9184bad51fed1a9558a358d151a2d5a2c5458d628d28b1ac51a2c51ac68b8e28d2345a345ac51a2c51ac68a58a355a729350c95b30d356d9869ab5628d6345468b568b1516358a34a2c6b1468b146b1a2e3729cba3974ace5d2b58a3458a358d154eb94e5d56c44808842da9089b0891226c224489c68050c6226a58b,0xd1a1695358aeb4685a54d62b8d051b1352ae3714d2696cf94cb2d69ca4d53956d3949a864af3651a1a34f4c94ab096538e34c14aaab8a5fcb59a3957c90a4af4d38e53955b4d38e53955bb974ae9ca75caa75ca72eb6976e3757614bd6a95358aeb6f8da54d62bad38b5cacacbc9cba672b2ccb72676cb6e2d22b2bce526e992b6d4e5d1656329d516db5ae5c658c9aa35714bd74eb94e5d6eba3aadae9d729cbadf2a164b6946f72e95d394eb954eb94e5d6d0f4522892244d162441da83b41517682a2ec2976b447b547b63597b63597b63597b4a9ee9c8cd4bff72e8ae9d729cbabfd34e394e55760b26f29a8ac2b137a749dc1fbce69b6fcbbf3974c9596,0x6d4d4bd2777777592183dce15576a976a0ec8525d076a617498383bb314b5ed22a729c8c8c8a52b72352092a49f55256aa4612eb6eea6fbba73b9c2aafe7f76eedb597692ebb0e814948221add0dcdaed4248f18aa9962ba],
pack [0x6f7e5772bb8bf6cb7daae5676dcdf9bf77e6f7f5fcadee56f737f4cabf69aa6cdb72bf95fdb592ca4e9ab92daeee7d35d7ffbf76fddddeffdb57f7fd6f4d7777efcf9f3fe6abeefcdefbbbcfb5fadfc2ede255f93775fb6fcefea232a691ab75fe37bcafde364ed34d3adb9758d34a13924727547284e8a9bd9e2bdfd2773d6ef6aadeb67b4d3bd3f9f355f9ab66d7b7ceb759db6dbf3f55f9ddfbbf37bf9f75bdfb55cacedb9d7779f75bdfb4d5366dbb4925290a74e4b4dcc8956954b65dcfa6baf53b549252c853a725a6e7259576552d95dde5efbbf37bfa88ca9a46ade4cabbd32afcafee7d35d7e674d6b7bfe5ffffeeedeffdbffdaf6efefcf7efb7ff,0x6d7baf7feffffe7fffffffff6fbfffffddddfff93cf55f4e935aa7f9fd52e9e9d2ab5fcd9aaed6b45339b6aad77935559ffff3ffefbfaf7dfff3ff92a7f7ba5951e4dd2fe5ebf5f9bf5fafcdfafc57715dcbf5f85d5b2df17ec52a72722d4dc5ff49dcfdabfb55bfcf9e6fcdfd5fadfc2ee2fc9bb9bf3bfa88ca9a46ade37bcdfa9dabebaefb7b9f4d75ea76a924a590a74e4b4dce4b2aecaa5b2bc57bfa4ee7add7bd34ef4fe7cd569f3eeb7bf6ab959db797b7ebf37e3bf3beeb39aefdb977cdfb6b6fa9cadf6e5df7fe93bfb57f9f3ddf9dfb6b6fafe6fe7beedddeaadcf7af77f6d7736eff37ee6c999cd366ffbffffbedefd7b77fadfcdfafe6bf57e7dd,0x5a69297b3af667d56ad2caf5af79aeb1e738a524fbbece955b6c5ed767248e364824c9239febff7b5ef6eaeedf9b24126491cf9241064114f6ddf75ddfc9aaacfbdf9df7eeffebeff7fffff7df7f6badbddff3fddfefed6dddfff8652ffc5efffffe53597e4a9e4d3f357f9abfdbae7fb7a5dfb49fe3297f0e50afe394bfcdbaa273f194bf8ca4fe553aa259f9b7544e7f7fece577e9cadfd9caef9b24126491e6c90499247e932638a49cfefc5fe76b7f3b5ffb7afb7fa9bfdb57ff76f9fdfe5aceda25cfe329fed48bfc652ff1e69bfe6db5dddde3373fe777edb8cf3ffefff92471b24126491fed7736effb977f9b24126491fdb77fb9f7fc982083208bfe,0xb76aeb2f7b34b8f4d55615992b329e66a4cd43555999a86aab06aab0accd42489239246344918d3555835558566724124491e7b34b8f79daffda91ef2aea47bcd759ece134eaa4647399ad9644c923e54b349a5691365ce73947497eb7a4d4db1ddd9e6c904992473febff7eeded3b9f248e364824c92399241064114fee9776d9bcff26aab3eb5dffaeb5f355585664acca799a93350d556666a1aaac1aaac2b3352aa9ea66aa669aaac1aaac2b33caaa79eda697d45de6d563cf36ab1e4d55615992b329e66a4cd43555999a86aab06aab0accd42489239246344918d3555835558566724124491e7b56fb9b6ff6c93de55d48f7957523d9c269d548c8cf33,0x9539a8c90aef654e6a3242bb3849ca4467cd62559ecda652c5d676b69a56909cf6d34bea2ed62953d3525945a9b9c496fb526d87673efdd5ddd395b7d9caeee6c9049924726c904992473924636489209392092248e7afdbd2efcd5fed68c90aef654e6a3242bb596ed4965ed698923cd8d34a6274dcf65bb57597b5b4d2b28bb5a4491e51a53489a59ce6497d6956c76e7dfb9b24126491cf2394d9364824c9239e6394ee6a6cf248c6c912412724124491cf5f94d45655898b5589df6cfedd73fdbae7f9abfdb25fed5fe7b5bfe7b5bfe7b5bfe6affbbfdcdefff24ce3e4924c933bf9b24126491f69a77e6c904992477efcdfddfe5ecefab5efd6b5945dec,0x78652ff17fffffb90565fce53176b57da3f8e52ff17dac3fcfbbbbfe2949dfb2a6ddb654458731bd67de9d2aebf5575ec9aaacfafffafeffef7f9ca62fdddfffffb5576aaf7f2eabe9d26b54ff3f357fb7a5dfb5a6482bbd],
pack [0x211880c4062068209054089083182304490d8cc031c438e21c60c6966c54c6da31c60630382a697591b126934389106c33c4ff89ff37f1be163081108418c0c10a1428510b668921b19e6e1a202203181e35822280c022c11818dd5c6dea71c03360f181e3599306b6467ed98d6cb5aced98ec2aad6b133607f3607fed88ff9bcd55615997b6c63fc285b34deaedcefe6d923bb8e7f851b3437b62486c6604048460a81121060851204048462a636d18ec36fad6b5a91c5243b66c86ca51f1220d866ed5b36fad35ad48e2921cd86c81b2947f124b1a2486c6637571b7a9c736966f1a59b18189106c333521b19e609ff8bff9bf1bff5fe0d8c92b215904eb24,0xd6c6d8d10d1110d111111111dc778d88a2a2888ee3bb372476c67c43612952248664c612454108418c860f9931f282082c44868882c8d8d6448688ef1d824fb7377b08ca3a80402004020110201180c60310402303a082440d1ad4810d90a3103fb623e010408202142881103102203181881140630460637571b7a9c7360f18376ad890854de2441b0cddab66df5a6b5a91c52439b0d9036528fe6c0ffdb11ff37c6edb18ff0a16ccd4080908c15022420c2200804408c0440704c2511042891034141216152410a2681f6c44088428510220341412018c18c07b66055561895098c52986d18c60f0b366e1ad999f447fc258986c6496203102018204408101,0xa19ed4944128910d196f391261c31a6c3dcd5eda20082474cfb7c231ffdb30c1b6db36cc791a89f9221e46a27fe4dbed9b6e3fe5bed9b6e3fda31fb37f941041684c37b0e611090d86c444490491d2431808868a28823a5030c44398d0e1a8222223a48623bc77b8e848842442044184084a2403610cc688718f510c634212454d8c866344331b10aac54da64248a9b19801d30a88d61527a61511e4dbed9b6e3936fb66db8f6cd9c35b631021af0cc6886630d425962cf74606a904a5a71330a53124da310cc6100f7c61d8f1871c7430d34a63324ee8e30cc91b53b8e790a27edb864dbed9b6e3d2986d18f52cdfe4dbed9b6e3f68c7d72dff67df7cdf75f0,0x4081bc90c082060fbefbbeeefddce1ddfbbbeefbee777ddf7dfdf7ddf773edb76cc6d99c1b6670efbefefbeefbb8db6dbb663c082060c3318601ea3871a7a8e18d343b1ad9199bb99c7f4169b376cc58b1c3b199eccd87b1a6b1b608421d8eedc307ff836db66d98f91a89fa27e4c8ffdb70c9b7db36dc7e5bed9b6e3fd5acdfb667fe50410509b37c22123efbeefbbbf7738777eeefbbefb9ddf77df7f7df77ddcf95521498149877df7f7df77ddc25548f5050427b23082098384104c1fbefbbeeefddce1ddfbbbeefbee777ddf7dfdf7ddf773edb76cc6d99c1b6670efbefefbeefbb8db6dbb663c2ab1536998077470e34f51c38d3d47635b233377370fe,0x2a4607b6b5180a9181edad46c6b221b9b87a8daa2112012f32090d414109ee63a828213d91a8d6a4248127b2146e6b68008136f011f003c203a4020fa61511f936fb66db8f936fb66db8fed99c1b76db6c6db6ddb31c0200000212210007b6b5180a9181edad468281037921a0676cc3070437998b03a0a040de486a0a084f64681bb6618e08cf66587631b600823b7083e007e0db6d9b663ecc0307c1b6db36cc7d9c2b11f593fdb33836edb6d8db6dbb663827ebbffbbefe643efe280310220c2044184244201de300e30c63430c63430c63430d18c248a9b19ffdb70c9b7db36dc7fe4dbed9b6e3d6d8c7b3efbe6fbaf021a8a2f02510209221a8427b2341,0x408011802222220cca108dab133d83201442109084a003820101451084243c0950000100206008611102486618fcc8c394104142444244910491b5626744922444ec33d864119766e48ed8cf88680004084a24421db6d460],
pack [0x9cc860c3061070d111bfc67e7b00200436c06240107018380c004101042f74078cc102081e1dffbffd0cdff8f986ee0389b27f65fc83cc1e000c86cf7b863e3d02040811021086d80c4906021821810c1f36e321e0c0210104086fef407f1cc01300d040f36efde0dbf16ffdedbf7fff7ffec3b7dfffdddff6f3106ff7e6fcc1fbefbbeee5dbf1afc081084c148020da626da00616d81108404021b603123be273237f8cfcf6360ca3be273217ba03c6707fdfefffdfd9edaf7dfbdfbdedb0ddc0713b6627fdfefffefecf6d7bf7fbdfef7b7b0d80c21b603121bfbd01fc7331010d0404104086ee038932d80c5bdb5bf61fe41cc1fc0fe08606c82041048124,0x430861101111011111111110302608894948888183082db60315c4060f7bf9b611e320dfbfcf7b863f1ee478cfc6d96cc448088b208861044808881c08288088820f63220804023040201082010e0c38300402183c344420e1fefe6bf7bdb083fdf9be00e4261f20408410830821810c18410f060041021bfbd01fc73300d001db3136f4291a1bb80e276cc4ffbfdfffdfd9edaf7eff7bfdef6f6620dfefcdf9833076fc6bf0204202477c4e646ff19f9ec1a208042087043078f70bcd1b06508387a223b83946c197edfbf34206408108218387a22008008303ff79befb836fb6e43dee03c640078dfbf7836fc4ef33fc12066430366181082008d04208ef8,0xc3f7fbeff7dfeee8e5bfe7cf9cc0c01f1d8dfbfddf77db632dff39cdbffffcfbffffbfff7ed064f4f9cfb4193ff9ff7fdff7bff9f7fdff7bf078cf083fe36cb647240400901105008044445165110df8cb68808948b221bf8e4440c03ce00b2222221bf1a207020608206410321a876436819400f90201c81c03f90300f20db280628100e40807907772807141b6500c5e35fdc1e6fb8397fb83cdf9ff7fdff7be7fdff7fdefbf7ef06df8d0200f0201c8100c585e4837fce21df6db421ccc907bdcd8078d02019003c620001880c00f103cf7b8cd801e190336c4a00613ec193ffde79ff7fdff7bbdee03c66a020ff9ff7fdff7bc1e330c90ff8efbeefbb9f0,0xfe70fffcc36d1dcfffffffff7ffffbfff7fffffffeffffffffdffffffffbeffbfff7ffef9fffbeffffeffffffffdffffdfffbc36d1dcc08062007f181c01fc60600f1b9b6fc51ddffe6f70f7ffbfff3f7efb0cefffe3f3b99bfeffe7bdd8677ff8f6fff7ffff7ffefed064f193d3e67fffbcf3feffbfef7f9f7fdff7bfa9020e0f13ff8db2d905083c190f1ffffffffdffffefffdffffffffbffffffff7fffffffefbeffbfef3fef7ffff7fffffffeffbfef61eda3fef307987f383cc3f9fffffffff7ffffbfff7fffffffeffffffffdffffffffbeffbfff7ffef9fffbeffffeffffffffdffffdfffbc1ddca01c4803ce303803f8c0e00fe3736df8a3bbffcde,0x1ff3c3ffff9b87fcf0ffffe6e6df91dffe7b0ff7fbfdcebfefbeed87b68ffdf3b0f6d1ff79b0ff7f7f66bfef7b6c6ff7df66bfeeedfc6befbbff2f6ffb83cdfe7fdff7fdefe7fdff7fdeffffefbfeffffeffffefffdc321f65da08197183ffff9b87fcf0ffffe6e1fce1fff9b8fbfff7fbe39fffe7fbb87f387ffe6c3db47fde6e3dfffbf7c67fff3f7736ffef719ffe7bf8d7fdffffdfffbfff2fb7fbffffbfff7fef07cde3cbffffdf7fdffffdffffdfffb847f3feffbfef683fef480690d43b21a8764103200f3100310300f10300f10300f1000441b6500c4ffffbcf3feffbfef5ff9ff7fdff7b1b7e33c77df77ddcb0200894f0fbfddc4f9cb083fef370,0x43d8f986a22222ca7fce8a1ccc9078a00e41c87c82201f721d6d2910721f3c3feffbfef9dbdef760eef9b611c6723e39e36cb64144414511051143999232a22444838907159146105b6c062b880868e4368195841ffdfe6e]]; let ends := pivots (width 10943) 15 baseCode; let startsPilot := (width 10943) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 10943 startsPilot (fun x => ([ pack [0x19e9890aa7dd7ae000202fd800a002fc00044047f000000a01035d000000480c36b72937faffc008284de000020015dfd59a1206d6dc71ff504fc7fa8238edfd83d7f00121dfff808246ff9eff0448fbf4aff04050202af],
pack [0x5bce9895eeeff3acf42002efa08a017bc0004e0c77020800a030759842000080aecf72737feffc28028cfe01400001b7fdb9ef687ddfef1f9a04ed5f58238afffa3fff20325bfcb208247f7dfd70448ebd6df5840502077f],
pack [0x13f7f09077ffe779fb4a203ff208a11fdc0004a1ebe004800203107f84a000481ffff77f3ffa73928828f3e41402801fffff9eb487f6ffb03f5003defa8038f3e520f7f20327cfffa00247bffbff0048f8fbaff04050206bf],
pack [0x17ff89097dfbff5ffe0a2027b808a111fc00046187f024800a03177f00a000481ffff77f3fffffc28838efe01402801fffff9ef687ffdf7ffff04f17bf8238edffa34ff2015c7df78080447d8e7f04487be6fbf84050203ef],
pack [0x16eff9997fd5bb65374a2011ea00811d600004e1ec90240008021426848000401ddb427e2d25eed28838ba841402800ddff79a6001bb3b9e06f0411a9f0218529fa2b892025fe83ca00241a8fb3a0408126b79a84010205d0],
pack [0x16e61010755901053f0a00102008011800000001a84004800002142680a0000013894052000100108010b00404008002202804c48429639e06f0011a1f80007002000800005e60368000040c283d000038ab71f00000001c1],
pack [0x15ac10185c4888060f4200183a08201e0c000080ac702080020317418420000802885002284fa7d08018f424040080137b6884c6850961cfc0a00cd94580003e8f812830027e36032080074665850000a99f5458000000551],
pack [0x10979990a05bc6631482019ca00800e740004e16c90240008000306848000401c1202290d27cc5208305ce41002001c84971a020492384fc7504fdfda8218fe38a3f142037bda3ca08243ebffbb0408bbffadb8405020698],
pack [0x1752e999233e763fd64a203f6a00011ff00000e1ef9024000802147a04a0004815ffe55f3a95bed28818bbc41402800ddb668276836f85aff9a04ecd6502289fffa3fff2037bb7c9208203d3f5c20448c35dd60800400077e],
pack [0x17f7709077fe425fcd40003ed208a107bc0004e1432024800a011779842000080b65b7753ffd51100010b7040000800224b91cb202ff9e66ff700706aa0030c34201be200226a7cb2002079671c00040c004eaa84050203ee],
pack [0x2ff09017ff77e59fa0a2027b008a119c8000000abe000800203033f0080004019fff77e17fa7b8288284fe01402001fffdf9eb483fdffe9388008c96500201de5204742010959f4808040798668004043795648000000577],
pack [0x90000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000]][x]?).getD 0) (groupPaths 9 (width 10943) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x20781020000f99ffffefe19011fdffefe7fffffffffffe1b0f03f0cffeb26c9fffdfd60113ffadebfebfffff7c3fe0001fffffffffc58f7ef4417d7cd86fffff6c1bffffbdffff82ffabfe0000fffe02022801003fffffffffffc9b3041ffffeb6ebfffffe0000fffd6dd7f1a055d73848a003fffffdfffffffff0c3fffffc8fffb5ffadeaf79fff5fff56febffffffbffffffffffc1fffff8001fffff9f32b95fe5ffde2c7efdffe6bfdbffdb70bfc3fffffffffff87fffffc0001ffff0101498020000400801ff7feffb7ffffffffffffffffffffffffa279ffdf68f9c0fffff6c1bffffbdffff82ffabfe0000ffff3e7dffefffffffffffffe0a457fff7b3,0xf81e00640000b2403be7c08e032000040e002000059800f03f0fedffc00000000000001c0e000d2c000000000000000004befbc000400076bf0ffac0f7f800003f5ff1ffbdbf7fff8000000000011001cc00000000000fbffffe000008000021e7f737bf800000000fffffffffffdfffc3fffffdf97efffff4039bbf077effbffffffc00ffffe0fff67c0f00260000aa40a808e026000080038400008010781f83bffffffffeeef7f8643fc47bdfe1ffffd7f7fc313ffffffffffffffffffffffffffffffffffffe8800108011c04000020470100000fd56142080ffffffffbff8fffed7fe7dffaffffffffffffffffff6667808004c0002518008e026000100,0xc99fffa0fff7f2ffbbfffeff1fff57f8fdf7bffc7fffef2ffff03bbe1d7fc7ffefbfe3fff7dfffe07ffc3effff81fff0fd041021800470100000404701000004000008e3c0080000000002eeefffd7f8fdf57fc7ffefbfffc0fff87dff1fff7dff1fffb2ffff03dde1f7fffc0fff87d03c0008000186001e00040000c102000000471e0004000000000f000020000022100c1feb69b7fffffffffffffff31140200010000004700100000800000008000000f847ffff7bffff5ff1ffbdbef8000000000001080e90c0000000000006ffffbfc00001000007bf3fc87dfb800000000ffffffff99bf7fefffe1fffffefcbff7fff841e77783f7ffffff801ffffc1,0x1fffffbff871ffffffd9fe2047fffffffffffffe1b0f03f0fffd9f7e6]; let hi := pack [0xc007ec000000660000101e28600200101a000000000001c400000f30004591600020297eec0002000000000002001800e0000000003a70810b228081241000009224000002000005001403b9010001800d170003c00000000000304c780000000910000001fd410000122006402a3ac0bf400000000000000000003c00000150004a000200084000a000a90140000000000000000020000007fc60000060cd4000000021d38102000000240024004020000000000000000000322a00000c006b62609801bca01e008010048000000000000000000000000458601009708430000092a4000042000005005403b9e10000c18200100000000000001c5a2800000c,0x1f00000034d91c410007140000018017f0e001a60700000f00200000000000000006261f800001f800000000000000b01043e0000000940d0053c0003000000000800404080000000000000024c0003000000000010400001ff000000001e1808c0007f000000000000000000200034000002060100000ce0644040810000000002b000000000090000f8000001550754071400000140fc60e00161e800007840000000000008058a001800201000002008028ec000000000000000000000000000000000000177ffef780e2a140000038f20000002a9a9d74000000000000000002801820050000000000000000009988017c2100001be7c0715080000ff,0x1660005700080d00000000008000200402004002800010c0000e044102002000000010000000001c0002000000600000021b08d846038a000000a038f200000a0000071c3e903f800260051000002004020200200000000038000400008000000080000c0000e022100000030000002003e0000006611801fa100003308c30000038a1fa11fc2140003081ff0000005c6fe000149648000000000000001fa220790420000e038e420000fcb8301ffe00000705800000000000000800404100000000000002670000300000000000010000403fe00000000040c03780007f00000000000000066408010000e0000010300080007c018884000000000740000000,0xe0000002600c18000000000000001c400000f000220019]; let ij := (mergePlanes (inflate 6369 3659 (minus lo hi) (lookup2 3659 15 126 7 [ pack [0x1a8c],
pack [0x198e],
pack [0x4471],
pack [0x7fff],
pack [0x164b],
pack [0x3a75],
pack [0x3a11],
pack [0x45ee]] [ pack [0x21],
pack [0x6],
pack [0x48],
pack [0x7f],
pack [0x1a],
pack [0x36],
pack [0x76],
pack [0x1]] [ pack [0xb4aa52000aa90128100100020180001a1ffc728701b9f8ffefe10f9b77f9400000817fbff003ff2480bfffbcffff000000001c001e0020040100200081220017ffff400003f768fa0404008f001ffffffcfffffff0fffffe0970a6105f9e01fc4ffb201206b0180d4118e4fe063ffdc187240087ab3daf4aaedbbbfed2befef7eff7ffffff9f00000000f800ffe000e00200008000000004001220124000fffdfff42146a2982e2178fbca177a1784e46ee42728020ffdc3ffaac0bff00be7a85b1048a54d56b5cab5d5bbdd54ab5eddfa82ffb7eff5efffeffdbffc30b8be1d006048801080558ed7a5576dddff695f7fbdde01821d7ffab1dbbfffdffb50cb,0x422d1fff97fbfef100020025c2ffffffcc20fffc9de1fffbfffffc36cf9e05512400000ffff7fffd5008000323225140401000ebbfcb7fca900290140000000e0224800001fdfed7fffffffff0258c4aebf6dfe8008801dbd6ff5bff0482801e87fc21fffffff013a0845801ea81577b6ff409806b11867022010460402223ffffffc209d7bdb6feeeef7fa000008e003dbeafadffdadf782f8404143d902220000220100000010009482001e202f3a0d0040500100c4156183bf1200ffffebfffffaa000400c003c8],
pack [0xf6fef6800afd41a8050200040800158014782685009888dfbdfef78b77fdffbdae7e20000807ddf15f000fbc0000fb4f0a105c86a1eefcfcebb2a5da581a4037bfbde428b7f768fa0148210f40b0a003e07c002820fdda7df69f5d90489a11f40ffbfff66d0b00b306f43801f907b03ebacd5f3a40004f6f3b1eecd31aefbb98300001e8e84087f5fdff0301001dffd7b901ee4925efdffb246cca6d9f6a41820ffbf72061bfc0217f5f7f9fffbfa7e77fed3ffd67bc0197f015204f6c37105eb482b042b27bde0fde1ecc6678fde3660d050040100a30003006c003ff474162ff9f80004501a01027b79d8f76698d77dce020b6ddea90240004c00060000705,0x7bded1fffd7fffef4bcffefda7d0000007b20fffc9de9fffb800a08368b96040100800093db51991d704043572904184eec52eaa3100861efb403d414082080280020104013f798fdb433c13e37ba47b4a90418580220bbec7b01ec1809040025fffd6bdfddfdd867fb77b802000405420c22100085a709a88006a88080cc9cde7400005f3e1c925044443b605d020c977ec3f0f60c6f61b0100028084000585ee814a400050000665145004006cef3a138c008d00812ba140203b12113db6a8ccc8fae682140c6d7e8],
pack [0x74aa520008a90127f53f040679cad58000078878fe5ffc704a8007fffefefe800aad7f800b3422b6ae800fbc000000001a105cbf80007cec01002000d932fdf04042efddeff768fa3d5ca18fc0b020961ac200282f0000000010045abfce53ff800c80046af218fe47c9c5bc027005c000080000afef8000002000000000000005540000004086e5d55a020000155a02b200ee89246d9d86245aa85b536a0001f00408469f602e0f80a080417a57dcfcee36e7009843fe63e06883a0003c47010610ef87e8800030002000008300000000006137e3e00000000018000000169c00000881540157e7c000001000000000000dde000000000afcf80000091b5040,0x2d9b5ffbfbfef0348200004000000048b5fdff7e3e0104000a08004489faaedbb93eddadb6eeed29cfa76cfcccaec0401001144014804a90029010c82083e1fddb7f77da0947129fcdfacff840300114092058faa3bb8000000018f27803cffc016a2022422ffffbf7f803effbf884900dfefff8053ee0e3fdd1e0ff7beac000003d01124a491111109361ddfaacf7780000000c000037e00c503001ca848000fe0cf50703ff33c8092041e3def3a4e0c7f5501fce79421a384edeedadb637777724ece6fd0eec71],
pack [0x4901097ff502be5005427b848e101fa5fbbffebafb6174aff640079900b83bc25072dffff003ff21517ff043ffff04b0ea187c86de111d3a004842241086000fffff402010089705c149213f7eafdffdfcbe00282000000000101d903fd653ffc008000000000000000000000000000238015f3800000000000000000000000000000000001f010000a4f800ffe0a43400000000000242080024402480000002000056000007c00f800005897a57dcfcee36e71565b00017e00100400c000016a0021040100000000000000000000000010500000000000000000003c000016200000000000000100000000000000000000020025de02f400000000000000002,0x2d121e93fbfff848021000400000007b20fffcade94100000a0816cf1ef3f47e00000e36ef77f280005010defeefa01321155ceff79e104bfc2beb2c30c036de8fc00001bedeef2bfe3bf1c000000156ebe78000200800000000000904002b780001fdff3ff00009308003e0040aadf3c0000000a209008002a880008c940000003f0628e36da3bbbbc00004000001000000000000000010002808400058411010c000440000661280020008e50c51008008d40010b2280203f0000e36dd7bbbf850000100201026]] [ pack [0x21e07fe0001ffffffff],
pack [0x2007ffffc000000007fe000000000000],
pack [0x1004000001740a000000000000000000]])) (inflate 6369 971 (minus hi lo) (lookup2 971 15 136 32 [ pack [0xf3b],
pack [0x4445],
pack [0x48a5],
pack [0x1100],
pack [0x4a08],
pack [0x4212],
pack [0x3567],
pack [0x7ded]] [ pack [0x62eb206e],
pack [0x1b9d0e10],
pack [0xcf88cfa6],
pack [0x2000f189],
pack [0x1a55471d],
pack [0x6ed8f82f],
pack [0xa020c052],
pack [0x835e3ded]] [ pack [0x3f53e8abe43f1a07c7ffff9ffc038e2010bff1fe7ffe38e07fffffffc103fe783ff9d3fee07ff8703e8045ffeffffffffff8e07c1f8e26d8e3f6e3fc1c123efbfffffefc68498000191f1f9c9c128460001f20eff20578fa40fffffdb9000000bee66ce38f0630007c80f35ef6e900f18070720000220201031],
pack [0x6dedf50166bdee01c631e398e03c0ebf9088f18e63c6380071fe83e678e08e4f903e7f375f861f86fef35a3ca68fc7197e38fc7f838f2290003603efd6e23efa3c7c6efe4f04ff8006e3039fbeb1c460ffe31e6ffd25fafa2078043b49cb327f0c27b77cfbc3df7ee0bcf6512d2e30307e1070000633fc0d021],
pack [0x6d41e0017c3c0206000001605fc3f22010bfd0fe214038e030c80082000004080010020ea071f870be8045f4a2013fe93e00e024000e10d0e006e3e631f2334c002f897ce25d800000000178d95ca4609900115eb50d7afbba7ffd3fffffffffcd3e000008198c47ecfdfeffffff803e7f91fdfffefffe2dfef],
pack [0x6d4bfdffe43c02040000016043c072200028000380000ee390c8008239e3040c2e17800000000006fe631203c80001069f00000000001040e000e3e4111002480023887ec0148000000303fcdd5084600003006ff07d78fe0578043b490000000c2624608b021000e0a4f6512d284f30001e7200012201cd021]] [ pack [0xfd480dbffec8014b6d1f004969bc0d0585],
pack [0x17400e003fe8016a12f1f06df789f27a64],
pack [0xb73039afc0683eec92e0f0ef4050000199],
pack [0x16c031d000f00071ed0000f4a151c091a6],
pack [0xf84800100000010102111f87c20000a89a]]))); let yx := (inflate 6369 971 (minus hi lo) (lookup2 971 7 46 6 [ pack [0x38],
pack [0x0],
pack [0x38],
pack [0x0],
pack [0x66],
pack [0x14],
pack [0x1f],
pack [0x29]] [ pack [0x31],
pack [0x0],
pack [0x3d],
pack [0xc],
pack [0x26],
pack [0x2b],
pack [0x10],
pack [0x2f]] [ pack [0x1a5970103c0e5f838000000033c01ffffc0de8e2141f91c20000000061c0183c0002e071f801f8fc1fff834320107093807ffa7e07fd9b71c0f1c03c3cff000000c006337a69b8ee6e0e00020a141031de0de000586816020d0043b480000100c07931c78e1cffce3be365d0d283030000070000022401f021],
pack [0x84440100000002000000001f0380201097d0ffa1403e03b0000000061c0183c0002a0ea071f870be8045f422013fe92400e024000e10900006000001223000000c0010744de4710000000382001a9ce20000000896061425d7fd3ff8cb326f8c06000008000002eca4365fdfef00307e0070000733bfcd021],
pack [0x1ac2454003c00040000006003c0720000200000000000e0000000003efc0187c00628000000000000000200000000000200000000001040e000e3e00110000000038008b4597fffe6e0e06363e15fffffe0de003dee840820000038000000000c03931c78e1cff80000325c00004f30000e200000000000021]] [ pack [0x280003fa726e],
pack [0x7ff9f],
pack [0x16000c880000]])); Veto.mk 6369 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3f983,0x0,0x6ff,0x100],[0x3f800,0x3ffff,0x0,0x100],[0x67c,0x100,0x3faff,0x0],[0x77c,0x3ff7c,0x3feff,0x183],[0x7f3,0x183,0x18f,0x3fe7c],[0xc,0xc,0x3fe70,0x3fe7c],[0x3f883,0x0,0x3f900,0x100]] [49, 67, 69, 99, 146]) (let caps := (lookup2 1721 15 31 11 [ pack [0x616a],
pack [0x42f],
pack [0x4ac0],
pack [0x6fef],
pack [0x40],
pack [0x34e0],
pack [0xbc],
pack [0x4240],
pack [0x76fc],
pack [0x40]] [ pack [0x245],
pack [0x2],
pack [0x5],
pack [0x1e5],
pack [0x212],
pack [0x713],
pack [0x500],
pack [0x111],
pack [0x4d9],
pack [0x202]] [ pack [0x80000421484281618407f628980fc6d1000001fd4ca144226104c28201fb81a9101f8ec40d800001fd8c1d08fc01fff5fc40dff0c0e07d0c0df214f81e509208582ff027cd080657afb74ffbfc003ea085e3fc4f6903a0b03fc034980ff00c2078c8f8000082005ac0a79800002d3f5d8bcfb1fb78004801b1b5f121150f48fbce400393fcbbffef000fa84274793fdc40e05407f8422f03fc21301e22a6000000001f451301f8da21a0002fc00300f800602f02aa01000099fe400e8e67e93b20da94a7f165bc931598a7c2177a59c002a0dff0894],
pack [0x14883c4c586804e004000000c000000000040000000a622c807858002000038180000020000004000000003ff52c98840beffffa0000000200418000032000000000000fffbfcd25fff251400015ffe3fc7bffb0ea17000800008033ff7e01000000000000000000001ffffd3ffb37c7fdf248400b7fe4fdbff200000000000fffdfeffcc8033000057ff8ff7e3fec3a03c02afbff00010000004000200000000020000018000017e203fffff801000000200000000027e80107e879b000100c5a02eb0be4bcde5af79c3f8c010000080da317d4],
pack [0xb75c3b7af90fb0000000000000000000000000000079fd33b8fa00000000c00000007c0000000000000003feb1fa97c047d000400000000000000000fe000000000000fffaf9f755b582d3fffea00040384007f1fe80000000040fe008000000000000000000000001ffffe106d6e3536cc847ff4800002403e00000000000fffdfe9bcfa92cffffa80010081c01fc7fc207f0400000000000000000000000000000000000000681d027800000000000000000000002290011018664000000e28026004195d411ab6780170000000000bf90880],
pack [0x33e02940230000004000000c002020a0204000400001f417e83b1802020001180100001702104000020000000c8c6040000e080000000021841c0000c1c180000000000806aa58f8b058280b3fa05980011003403cc00080000800000014100000007c4c000000000000000d00aa60b04c13390c7a19b0420018600000000040076d837456c0228fb91460044000c012480002000000100006040002000002000200000180040001400038000010000c0280000000209080005fef45000100d98026b1100003a59001fceac010200080e73ca94]] [ pack [0x4d30cce],
pack [0x8c29035],
pack [0x1a307],
pack [0x8004008]]); let marked := pack [0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000000018000000000000000008000000]; Trim.mk 1721 [caps.take 5,caps.drop 5] [ pack [0x401802fefd5a755406401f580841c6020a2000039c000042207840401e758057a18a046083e868100ff4004f801ff831b44ffe9b46600f0c001d0073600c1d7f7eae400000007ffffb0000002c03ef6005f7a00048c4100bd24c2702c0f301544f00040feffefd9c0200000003ffffff380000003805f010ff401bfffff3430040007fffc000002b00ffd801ff69808eff77c23c5fccf7203da07417c0010200001903eb010938e0003f11f2ff63907f60e80f5c0010801de808c6df7dd0200004c711808e000ba001811c30040902680006759810],
pack [0x26473fbfbffd07fdeffff2124bcdbf6afcfffffffffdfbffff7ffffeebb7ffcfffeb7ff7b2bff1fabd2be1af25ff801feeff9eeafff4ef63e7eed7bd6dfb744d7fffcffffffff0007ffffffffefff7ffffbfef7ffffffdeffff7fdf3ff7ddf7cffffffff73fff5ebbfffffffe00002ffffffffffffef9ffebfff7fffdfef57fffffff0007ffefff7fff7fffebfff5ffffffffeb9ffffeb37fd0b579b61f2abdcfc992439f9bf731d1fa6113ff3f3fb039e3fecf78fc3c49e7ec871ca2dfdfbe72f9df5d1941fdfc0013ee5cbbfffb8cacb796df6fff6ff],
pack [0x1ffffffe7ffffffffffffffeffffefffffffffffffffffffffffffffffffffffffffdfffffffffff77bdfff7ffeffc01fffffffffddfffdfffffffffefffedffdfffffffffffff0007fffffffffffffffffffffffffffbffffffffffffdffffffffffffffffffffdf57ffffffe00003fbffffffffffffa7ffcfffdfffd7fffafffffff0007ffffffffffcffffe7fff7fffff77fdffffffffffbffffffffbffffffffff2ffffffdfffffffffd1fffffffcffefffffffffedefff9dfffeffbffffffff247f7fd9f7dffabbec5cafd3fdfffffc7ba47ffffef],
pack [0x1fb6f7e9a7ffffff7fffc7fffffffffffdfffbf7fdbefffeef3fffffffffff7ffffffffffffffffffffffffffffffc01ffffffffffffffffffffff5bfffffff6dffffffff57fff0007fffffffffffff9ffffcfffff7fffdff7f9fff7ffffffffffffefffff7ffffffffff4fffe00003ffffffbfffffffbe77fcffff7fdffffffffffff0007fffffffffffffffffffffffffeffdffffffffffffffffffffffff7dfeedbffffffffffffbffee7ffffffffffffffffffffffedeffddbffefffffffaf9fff7f7fd9fffffebbfe5cbdeffefffefbbfff7fffffd],
pack [0x1dfbfffffff37ffffbeffdffdff7f7fdff3efefdeeffbe7dbffebb87ffdde69bedfbfeeffeffeffeffeffffffdffec01ffffeffffb3ffffbfbdbf3fffffffbfbdfff9bffffffff0006ffbdfffffffdffffefffefffffffffbe7fd3fffdff27fdbf3c7eccffffffff5ffffffffe00003dffffbfffffffdbfffffefbfffdffffffffffff0007dfffffefffffffffffbffffffff7bfffddff5ffeeffeafffffffffffffeffefceefeefbeefdffffefbfafff7fd5ffffffffff7fffddfff6fbfa8ffffffff7f7fd9ff7ffeabfe5cbffdffffffdfffff37bffff],
pack [0x1fff8c147fc2004404013edfffcf3d8f5b933fe47901f20fc8effffc7ffffd087fe807c83fb03ff7703c41607fe01400addcf41b40d6498ddded1fffadbf4cff1bffff44afff8c0007c0207fff21028f3ff4787cabfe63ffffffa03fe409ffcff9de870f78c0ffffe400bff79800003f804c1ffffd20021cfc388c2ff01feea007fb8800078183ffe000838ffc1c1b00ff91230421e507f4003febfe6fb1c3de3017fffd63758bfe6f71fffd0fc1d58bce3eb17c0fd2abfe1830007f61018810bdffff7b0ec1f79bfe03fe0005befebf6fd97fff001032c],
pack [0x2ddca97ffff806406793f23e1385b8a1f873f4f7be1ff0fdefffffc26b27bfcffbea79f3b087f370852f8206210b401fcf8d4f107ce43c47cec0dff84770c1d1ffe7fffefffbe0007ffffffffffebef6f5f7bfffbfef2ffdfff7e1f2f2fdf87c3cbffff6ca8ff92bfbabff7bc00002fffdeffffdfff79dce3b9f7aff9bf84f607f31800037d83ec1fe0738bc39c73e0fb31fbc213e3e6a10fd1f370860c221f2a5376d58f370b71c370e13c0f07b50878f7a10c068221bb9524867ce04e5d88f3fbdf5f19c1fdff84135e5c23fffbbcedb556df7c6113e],
pack [0x1dbbbd6fdf937fffa14ff9dfdfe7f68ddc3430a842dc306810fc3207ff0d44e32151fe50b86e49f8eee7c4ff75ddfc01fffffebbde2efbbde3e3b2847ffbfffbdb17d3ebaf829400063cf871f0f879ce18ee71cf6b8aa7ef282e9db8e87e276c3a1430887bd7e2ff5fdfffab5a00003dffff7fdfeffbfbbb9f77fbfdb5f7fffff7ffbd0007ffffffffdef7b67fbdfffeffbabff7ffdf975dddefca8ee9ffffeaf5beecbf7cfcfed1bb8e808beeee38eef6c51dd3ff7fff777adddfe20fbfa8ffc823207a7419fff7feabf418bfc0157211c6e0a07fbdb97],
pack [0xf6473fba4717feaffaa85bedb32677df77ece5daeffaef5bf162b8457c0a29bcdbbfa3fe6ddefe6dd6fffadcdbbec01dfffeff5b7b9b77bfb9b73ffbf6cdbbb04ce1b1dd4777b0006fbdff7bfdffdb0e64d87e9b66ddebf8210d3e6ddff2cf9b7287eccffff1cb35ef770eef600003d5efbebdf7fdffbe357c7fb556de98edeecf77b00077fbbdddffdfd7997ebfaedbb77d4bffe9afc4bb2cf7e25deeeb565fffdeffefee64cefbeeddffef4f7e25df7fd4bbdf78b57f7fffddfffefff7fffffffff7f7fd9fb6ffebbfe5cbfffffffffffffff7feffff],
pack [0x1fffca965bbfd07fd8ffff0176acdaffeaddd5bbd7ff55bb77f3f57feaffdf76a35695ff5fbbd489bbdebf5abf7fd80136effbeeef756ef23756ec6056dab744d631f4fbbbeef70007bef6fdfdfeff7fd1bbffd76ddbbf52ffff6fd93b96d3f44ef7b93b973f834cb16eefddee00002fb7dff6fbfefff87fa8fff4badc46752ddb6ef70007ffffffffff4ef46a77f55b56efbfe9877d7ab37f90bd59b01f2abfcfcd91ed6355bbdf6d53bffd0be9d5abce3ab5722f56abff7addd9dfeffe7fffaf9fff7a0681b793fe931e54a7ffffebfb6d5fff59effd5],
pack [0x1fffbd7e246cbfdbffb6c2febe5bad77e5fbcb57bd7ecff6ef29edfbd9ffbf7f96ef49efcff7b6c977bd7fd79fef1400addcf41b58d2d98dcd2d9fbe6db96cff1e286cb77afdef0007fffffffffffe77c113bfb2dcf77a31dff76ecb3789dbb2cdebdb778ca800a34ad550aa520000154aab69556d5bbba31747bb5525e11b5bf8ddef0007ffffffffffbd7015ebecbf2dde8c7ffc9eb94ef16f5ca779f6dde2f5bffdfaffcb75aefcbf7ee6f4feca77b7d94ef3fb2ddffe951c9fbfe04e19237ffdff7f7fd9fb6dfebbf65cbfefffdffedbbfff58e247e],
pack [0x128bffefdc2cc7d3d8f5fedffecfbd7fe3dbcf5f9fffcfb7ffea29fc51c0a1ffdcad783fc6d7bfc8ddefff9f9dbf6c005bbf6f44fff1b47bff1ffffe7ff8fbffda0808045031490002eb5bd6b75bbc10800085a094654e218000bfe6d6f9fffbfdebfff7fbd70100a12a8b55ac00000b2596e4b2dcb7785ca0b9b4aad92011015808c60005eedf76f6ef08400042641b04cd88680027f9feef3ffdff79ffdfff2a7e3fda1fc9f72ffcfb7ffef13fcff709fafee3ff7ffe09e7e5d9ff4fbe0823fd7ffb5d7fd8f96c3cbb1e5cbfc0157f5fdbeffb58e247f],
pack [0x1ffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffc01fffffffffffffffffffffffffbffffffdfffffffffffff0007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00003ffffffffffffffbfffffffffffdffffffffffff0007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddfffefffffffffffff7f7fd9fffffebbfe5cbfffffffffffffff7ffffff]] [(inflate 1721 7 (marked) [ pack [0x47],
pack [0x1],
pack [0x39],
pack [0x0]]),(inflate 1721 7 (marked) [ pack [0x38],
pack [0x0],
pack [0x38],
pack [0x0]])] (inflate 1721 7 (marked) [ pack [0x0],
pack [0x0],
pack [0x5f],
pack [0x20],
pack [0x6],
pack [0x0],
pack [0x20],
pack [0x5e],
pack [0x20],
pack [0x58],
pack [0x0],
pack [0x1],
pack [0x1]]))),
(let baseCode := [ pack [0xdb11465b4895121b6912a2436d1158489c191a092e5e58b14d669596e534baa33a6a679632dce78ea65969e64b293c6b11a4a9a295345354cb7992ca65333b955aa28d10d18a434628d5255c4ecaba96343272ed24b0a4d0c9a159c24655590595967ef4e5358954750d6fad0af5a8de24518fd12e92446864b8fb94cceb43263c84e29fd205ab2c673921cfa9218fffffd3880a3fffff7fdef7fffdffd7fdfbff77fffbddddff7fdff7174b589696eeffb25f44449dffc44da4424351a8889346d2fb4b616ded334c98a03b69819fa0407fee2edc5da2569db4adb2f61a6ba6d2e4b932ad2d115894abdd4c6658cd46ef219c7889dfdfc44da844994457bbed,0x698a1a628d52574d28c8c99d589d451621a8d122b21a3544ec34e597654245672ed6ba8d926ad2af1aca68dca6e53a9565e56597cf1228c6a37ecb7c94f1fdb2e7b1933fa61be522c73e49c2e758ac4d11a71a845131fffffa751347ffffefffdff7ddf7ff7ffffffb95665bcb5d4b6b13ab4b6c45196c8a4b6912a2436d4cbb2499764932ed5393b59ca72771d5678eb8bbb5144eca1c934cec2a0870c605709195564165659fbd751b2df5a75c2594d1b94dca752a82cacb2d9fbd394d62551d435beb42bd7e28a37ff9dff15f6cb9dfa64e7f51bfa05ea196339921cfffed9712a8e8d2a15ea7a0e99951a28e32fffdd56977fffffdb729d5b2edac4ead2,0xfc84e2cfffdffeefffeffffe522c73fff7ff77ffff7ffffed445b522d82916c1445b0522d8526da149db0a16c0240bff085e8102fa74ffeef77bffffda97f7eeffb2292effffffb6e53ab65db589d5a5b64525b4895121b6912a2436d91da6abc395b0d6ee1aab3a3a7173b69d516c9559a733b69c5946b38a4eaa717542d2ab34e13ab9f3528d],
pack [0xde5b52decaf736bbd95ee6d7788a83222828c14466b5306aa613274c4c9923c26e59d14ca989d35a62eb394dd15b5ac6aac562cbac59567859d37456ab175fdfdc75563d4ab3f52aca9e14ffdbecefdaef517b7a13071161544a34e7143b31b6c33b39cc4a58af355e1b5b3359e6fbceb8f7d68a65b8eab357356ead5d5ef5575e3855afd14cba994e9b6b97b2cb57fffff7b8939fffffffffffffffffeffffffffffffffffffffffffcdfdecacdaeffffe57f56d4ffffd6ef6566d755aada9fcfbbfeefcdf73651952b34e9b2addfaedbfff9bff37f6777bfe2f70bbdaadfefef134eaf76f2aeaf5bddf6f7b3e956ebff6bcefaddffffd6ef11184c2a33ffff,0x2a2b3a8aca9e14d9b455545afefeeeb0d5ac565f596aca785bf7dbfd9f6dceb2fb73851db15b3373738a531893c496f0cedb0cb0f675c7bebef345336596afb65d36aab5fa299c1c2969ed494d3771ab66aceabeeb57afffffef71273fffffffffffffffffefffffffe5b52de5dd4dbd95ee6d7796d4b79dadbd95ee6d77b419e14833c29067b54b5e4d4a96bd087250a8a99eda2d791a8a89a7a10e4a1515339c50ecc6db0cece70a3b62b666e6e714a63127892de19db61961ece7312962bcd5786d6ccd679beb1ef3faacfaaced974b4caacbf559faacee94ca74b6b97fffb5b5e6ab9b66b3f9be6fbab3b66abeb7fff3b5b7fffffff624f7365cf657b9b5,0xfe385597fffffffffffffffc1c2969ffffffffffffffffffb4aded16f1a8b78d4ade3516f354cf8d539e6ab7a3a55bff6ddeeaa6fefdffffffffffffdbdfffffffe76b6fffffffec49ee6cb9ecaf736bbced6decaf736bbd95ee6d7788a83222828c14467a2c392c2a9535acc89a589b345269ad4834ab0933a449264784b3668a4a9134d63556],
pack [0x30a42d303508494606a10928c37f6cd5c6c7b6ba9d03cfdf7bbdd8f333eecc7581bf3cf35e663ea1990484bf3ce4f51df77b977472eea88e242fcf391cc8f6f9addefbe7af5c9ebd75238a36ff7fccfd49ec9fc1fdd8ce3a2f358fb9ab808cdbf8cfec63bdee508a83a0edf8a43f843d4e087e349c6db7dd99cfe07223c49e89fd4e087feeb3c5e6b1fc947fdf74ffffff8145644ffffe3f8c63fff8ff83f8f1fe23fff18888fe3f8ff00208250041c67f880fa90b1cfff9bc1a8928ea75216216007801183859ee7bf5cd96cf5a7fd9957fe004400c180c1c881c606041010471ad9191ff1b7731cc7f83388883331847d67b3f37cfcff9bc6ea623918f11e4,0xdd75c75d75238a27ef3a3b27b6cc6bcfbef77ba5e49f748ea06eff6fdbf29bc91fd8dac20cedf89fdcd7bde66c33681c236fe30e1fea7043e10f1a4f36e1ff8183f0744ffdd67be7569ff2f6b3f8df7dbb771fc5bca8ffffff028ac89ffffc7ff8fe388e3f83ffffff0200d3020032604a00020c290b4c2212606a10928c03a70ca74e194e9c02e4f0a225c9e0f6898d1654700793c2c465e67c1ed131a2ca8ee6ae02336fe33fb1b58419dbf13fb9af7bccd866d03846dfc61c3fb18ef7b9422a0e83b7e290ffd4c10ff843f843e060f893d13ffaa7fd53f16f358fc947fffc020a11502091484010940c4841150043ff80004e3fffff819b00018381280008,0xfd4e087fff8ffc47ffc7fffbe7569fffe3fe23fffe3ffffc03d300e986474c323d30c8e9848b38d22cf0914c1c4aa7ff823f5f59f0207fc46231fffff633e3c47f08849c7fffff03360003070250001061109303508494606a10928c37f6cd5c6c7b6ba9c1f744c745ca8f4136658667ef3d9f40f7ef7ddedc7b37db98eb0cfde7b5eccfa8eefb],
pack [0xb0721f30efb627361df6c4e6c3dffefef673ff9fddc7fdfffffffdfffdffff73fcffffff3fffbec3f7df74fffbfcf61ffff7fffeffffdfeefbbffeff7fbef7ddcdffffbffffefffffbfbbdbffffeffff7ffbdfc3bffdf7b99ff3efb1bf776cfff7cfee6efffffbf7fb9e7fff9fbfddbfeebb7f7ddf7ffffdffeffdfefbf7ffbdffeebb7fc79bb3fe7dfa737f9bf2ffffff8165bf2ffffe3f8c63fff8ffb3f8f1fe23fff18888fe3f8ff18208ff9bddc67f860f1c9ddcffcc1c77c4e6d96393ba063078c1003c6ffbfeffe85b7fc73f840a7fe304460c760c1c841c306130f90479b6fd19bf9bbbfd8e6f87de77708fc747313c3983cfcfcc1c7df6d7776f11e4,0xbfffeffffbfbbdbffefefef7bfef6ffbfffffff7ffefffee7f77fffffffeefffdfdccff9ec7fff9fd8dfffdffefff7dddbffdf7ddfff75dbf76fbeefbfedffefbbfdfdeff8f37f770e5fe9fe7bf6fbfffbbfdfb6ff9effffff02cb7e5ffffc7ff8fe388e3fb3ffffff0f63f30fb8fe61ff7cdeec1c87cc190e61df6c4e6c01e70623ce0c479c01fcf079a3f9e1bfdeeccfcf700f73c1f363fe7c37fbdd99f9eec6fdddb3ffdf3fb99ff3d8ffff3fb1bfffbffdffefbbb7ffbefbbfb9bbffffefdfee79fffe7efffed76ffddbfddbfbeefefff7bff197f8cbedbff3efa737fffc3ddf7eff1e7f3f4350440b3f3d6ff7bbff8763ce3fffff87ffbe6fbb87fdf37b,0xffeebb7fff8ffc47ffc7ffff770e5fffe3fe23fffe3ffffc01f300798303cc181f306079820738c81cf040cc368197ffc6be6fcdf0207fc46231ffffc189e3c47f06439c7fffff0fff7cdf770ffbe6f760c8730efb627361df6c4e6c3dffefef673ff9fdc37fef7733f9ef70fff3f63fffff9f71fefffffffefffbfffee7e7fffff3ffefb0ffff],
pack [0x1000001000000002000000004000000000000000040000000000000000000000000000000000020000000000000010000000000000000000000000000000100000000000000000000000000000000000000000400000000000000080000000000000200000000000000000000000800c000006000400000000006000004000001c00000fc000800000180007800007ffff8100000ffffe3f8c63fff8ff83f8f1fe23fff18888fe3f8ff00208000000c67f800f00001cffc00c0000004020000206007801002000000000000000001f80007fe004400c00041c80040020000104400000000400000000018000000000004700083801cfcfc00c000000000311e4,0x80000000000000000000000000000000000000000040000000000000400000000000000000000000006000002003000300000f8000300001f80018000001e000003000000000008000000fffff0200001ffffc7ff8fe388e3f83ffffff00000100000020000000040000040000200000000400010000020000040000100000002000000000001000004000000004000000000002000000000000008000000000000080000000000000000000000000800000000000000000000003c00003f800f800e00008000003f001f800e000000080007ffc00000000000000401004080000000003ff8000063fffff800000000080000000,0xfc000007ff8ffc47ffc7fff8000001ffe3fe23fffe3ffffc0001000080000400001000008000080000100004000003ff001e0000f0207fc46231ffffc001e3c47f00000c7fffff00000000010000000020000100000000200000000400000000000000004000000000000100000000000000010000000000000000000000000000000000800000]]; let ends := pivots (width 5176) 31 baseCode; let startsPilot := (width 5176) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 5176 startsPilot (fun x => ([ pack [0x8030008000800000000100001ff0004600b4000080c0a000001fd808005160000300000000048810000000ffb5000000413000b8000000003e2800034400002000040200010080101800270204004011000bc0c100227fb22000403],
pack [0x8000030008000800800000100000df0044601b4000088c0a000005efd8850516000030000200204c810000004fcff100130413000f800400000be7d24834400000000000a000000001018002f0204005011200bd1c100625b832410561],
pack [0x8008030008000800806000100001ff004460194000088c080000063e4a850514000030000200204c8100000039ffa0021304120005000400000e7f16c830400006000040a800100810018002d02040640012009d0c1004277b22410403],
pack [0x8008030008000800806000100001ff0044601b4000088c02000001ff92810516000030000200204c810000006fff5102110413000b8014000003fac68834400006000040a800100811018002f0204015011000bc1c100766db12000563],
pack [0x8008000000000800806000000001f30044401a000000880200000793da850106000000000000000c000000007434f1020300030006801000000d3dd6c814400006000040a800100811010000e000407500120029140007637b30410162],
pack [0x80000000000000008060000000000400402010000000800000000602428500000000100002002004000000007004a0021300000004001400000c1d06c80040000600000088000000100000008000007000000004001005425b10000162],
pack [0x80000000000000008000000000000f004020004000088408000007ced80500100000100002002040810000005e07f100130011000e801400000f87d248044000000000000000000000010002000000710112002d141005408010410160],
pack [0x80000000008000000000000012800000003400008040a000007d1d88401060000000000000000000000003638f102020403000e801000000db9d080140000020000400800100811000002302000750102003510100763fb20410002],
pack [0x8008030008000000806000100001f30044400b000000880a000003f39a010406000020000000000c000000007ffd5102110411000b8014000007dcd4c824400004000040280010081101800070204071011200b91c000345a032410561],
pack [0x30008000800006000100000df004460134000088c0a0000066d5a8405120000200002002044810000007bcba102120412000d001400000ee7564030000004000000a000000000008000c00000150010008518100105a022410563],
pack [0x8008030008000800806000100001240000201800000000080000063e4a05051000003000020020488100000027fe5102000403000b8010000001fac488340000060000408800100811018002b02040600112009818000766c312000561],
pack [0x8030008000000806000100001f80000401b4000080c02000001fe82010510000030000000204c8100000059f7a0001300100005000400000e7b048830000006000000a800100811018002f0204075010200a90c0002277322410403],
pack [0x20000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000400810000000]][x]?).getD 0) (groupPaths 8 (width 5176) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0xf76ffffffe007fdfe0fdffffffc00ffffc1df87ffffffffff0000000f0fffffffe0000ffdfff0ffffeffdffffffe007ffff83ffff6da018352512e604001d86000341d60df7ff8bbd7ffffffffff7defeffffffffdfdffffffbffe1ffffdffbffe1ffffdffbffffffc00ffffe0ffbffffffc00ffffe0ffa518801c029403802982ffff0fffc0fffffffffffffff7ffffff003ffff072fff0f35fddbffffff801fdff83bf83ffffffffff8000000787fffffffc0001fdffdfefff87ffff7fefffffff003ffffc1fdffef30008b9800138102f84f91228c0309fbffc5fabfffffffff07fffefffffffffffffe0fffffffffff7ffffeff2bffffff5ffff3a3fffff,0xfffc7ffffcbfffffffffffffffffffffffff220805ffeffffffffffffaf57ff7cbffc3e73]; let hi := pack [0x80000001fc002018000000003c000002000400000000000ff056c00000000001954000000040000000000000018200000000000125c00ca1a8519187d0040000cbc0012080034420000000000082101000000002020000000000000000000000000000000000000300000000000000000300000000005ae17d20056bd400561d00000000360000000000000000000000f00000080c000c0ca00200000007f0020060006000000000007f952c0000000000034a8002002000001000000000000000c40000000020000c1f44000002c46f00030685873801604002a04400000000088000000000000000001000000000000000000008400000020000c5c00000,0x38000034000000000000000000000000001f50200000000000000050a800830003018c]; let ij := (mergePlanes (inflate 2340 1732 (minus lo hi) (lookup2 1732 15 145 6 [ pack [0x7e31],
pack [0x171],
pack [0x7e8e],
pack [0x7fff],
pack [0xd0d],
pack [0x4a26],
pack [0x2a00],
pack [0x75ff]] [ pack [0x25],
pack [0x20],
pack [0x1c],
pack [0x3f],
pack [0x35],
pack [0x3f],
pack [0x3b],
pack [0x4]] [ pack [0x1f8000dfffffffffffc2a4014002ede82d9e000000008801fe1037e847f36fddb49a0edbb7ffffffe3fffdd6abfb5add6f85f6dbb6f43b7e01ecc19cac620000a50056a022c540a1188d0929ffddffe9900045a0580001efd85bfe3defe80f4e04f254014901a6fbdd4000f9c13c82a520005481280103200300200408026400007fffffffffc7fffbe4a3f5b7ed34ed06bbdb6dd5d6ed7af70ef6ddddb85f42ddfd01e9c09e415290002920354a0248991202a70928ffffda7ffffffff7ffbb6edeffb6dfffe8400bf59edb36662011d604c001c01010],
pack [0x280f800053fff80203004026017cd54448082c00000003f7fdfbf8d58c44426fd3b79a0afbb7ffffffe3fffd295404a522900209244900525401488196fdee4000f56055787061208f83c50929fe22557ff8006fbcbbfd7cefd18e01825ab7aaf9ffdb7e19ed41adae73bffaaf3fe6c3ef680a7ea1a22fc9b7808c5570080ffe0000000fffffffeffffedf522a777b74ed24fbda92aaa9128508a9c922224708547b56f55f3ffb61f7b4053da8342faf1fc3f90e73292a53f1da000003ff18924491210249200008400a01149224459feff4f0bff8ffe7ea],
pack [0x281a7edfd2fdfedd6cdbfffdff832afff7dbfdffffc000000094122317b8bdfff1f8ffbb9ffd78fc7feaf8f80403c010984fb1049324fa20001800018dae73bff6af9ffb6b7bf7c75dd7efdffad2225576680005004001000097be01825ab7aaf9ff800018000185ae73bffaaf3fe00000000a0000023e4da7808c557bf7fd9a0000000fffffffefffff0800d080000000200000480104c870e7a42499993e18f5fb56f55f3ff4000000050000317daf73d27b1af7292a00d1da025c2fffe000280a14ec0014ffe000002400001002a001d2044001001010],
pack [0xb81207ef9fffdfcffbbc0000002fde4aff300003ffffffffdfdeaffe7ff800c040044400578fc7ff6f8fa80003200000048e00000018481e6133e6000000009000001fcf46b38bfafd5292d2c007ffff8002a1ce00000000e700000000000000000000000000000000000000000000000000000001b87300000000ffff7fe00007ffafffc0fc7f0f17ff3ffc0a4000006000201808000000008c000000007e3800000000000000000000000003f0e3f8bf016630928acffff800003ff1892048100024900000000040a6124c999d111d98b3ffec00805]] [ pack [0x13ffe200000000000001ffffffff01fdfc007],
pack [0x13df7fc00000001f81ff038e0270ff0500000],
pack [0x800002b6400cc004000000000000000fc00f]])) (inflate 2340 267 (minus hi lo) [ pack [0x5be3e575c67804000f8abe5fee3e00b92bf3e5df837e1e83e06017e17e3edf419e9],
pack [0x1df577c6fffffff0101000018271e2030080007c81e17ffffe50e007800204616],
pack [0x203dfd77c6fbfc0c1a101000104279fe0306812ffc81e11fe06016e006402286c10],
pack [0x4000288390403f3e46541a0c19d860050c01a0780401ce01f9fc81ea1810038380],
pack [0x5f1fe7fffffffffffdebbfe3e9a387e36ff91ed37dc5fdfffffff9ff7fbbdd45f06],
pack [0xe00000000000000010001c070200020408e007023a020000000000010402044e9],
pack [0x4ddf7fffffffffffe6551bcc69df7f8d7ca7b0e7efbfffffffffefea6850038396],
pack [0x7f3fffffffffffffffffffe3f9fffffffbf79ff9fdc5fdfffffffffffffbfffff16]])); let yx := (inflate 2340 267 (minus hi lo) [ pack [0x241c1a88390403f3e07101a010c1fe06c40e1b29800000000001a81e014120be590],
pack [0x0],
pack [0x241c1a88390403f3e07101a010c1fe06c40e1b29800000000001a81e014120be590],
pack [0x840a0108000000000000000000000000000],
pack [0x7be3fd77c6fbfc0c1f9efe5fff7e79ffbbf5e4f67ffffffffffe57e1fffeffc7eff],
pack [0x1c0080390403f3ec000080c09c000084ca190980401ce01f9e680620800038306],
pack [0x7fe3ffffffffffffffffffffffffffff7bf5fef7fffffffffffffffffffffffffff],
pack [0x7bfe180000000000039eee5f3f62781fbc3fe5f8033e020000000701d97effc7cf9]]); Veto.mk 2340 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let marked := pack [0x4]; Trim.mk 341 [[ pack [0x40d01403f80010a4c0003f3d6e40eee8f400000a00180340d0c00f017c00080b60001f20773e8fb73a380],
pack [0xc1160740001e84c000323d2f40efe8f400201e807803c0f3c81c1160000f0360001ba0777e8f923a1c0],
pack [0x7f330a00b800017b2301cdc2d0bf1017021860018007fc3f0c0803309c0000fc9180e45f8881706dc1e3f],
pack [0x7ff31e07f8001fffe301fffffffffffff618601f807fffffffc81f31fc000ffff180fffffffffffffbffb],
pack [0x4]],[ pack [0x1b0010e3b201803fb6284780000000000025a64449c200000000cec10d00802fdd1585c000000000000085],
pack [0x1b00cfdff07effddffefe7000000000000bbddbba63d800000033fccfc3fffdf7ff6f580000000000041c5],
pack [0x40130200b800002001018800000000000000200180040000000803301c0000080080a4000000000000028],
pack [0x1f01fffffbffffffffffff800000000000bfffffffffc0000003fffffdffffffffffffc0000000000041e9],
pack [0x4]]] [ pack [0x1f00006cf8360018811353f95cc80e0010bf43f7e6042ff6002211dffbbf02f563c200037230b55c020012],
pack [0x15a7dfffffffffebefddff2ffefecfffbbeffa7efffff77ebf7dffffff97fffff77ff9ffddfffeff23fd1b],
pack [0x1fffffffffffffffffffffffffdfff3fff7fffbfffffffffffffffefffffffbf7ffffffdffefffbffffddb],
pack [0x1ffbffffffffff7ffffffffffffbffddfedefffffeffdfffdffffbfffffffffffeffffffffdfffffff8ff2],
pack [0xbffffffffdf7ffffefffff7ffff7afedfffbdfff9fbf9fdffdffffdfffffffbffffffffafffebfffffffb],
pack [0x147fff84776bedf77bae80821b27f5e76f50fd811fffd803fdfef7e0046c3c0a188deff487c80a8ffd6fe0],
pack [0x14ddffbe7effefef7f87c9de1d778fff6f48fe509fff9603ffbcfffb5dce344e88494c77cef83e4ff17ebb],
pack [0xfffb5fffb972496909314f17fef5ce255ff13ffe9116ffd404bf9fffb7fbff5ffc3e2bb677795fe5e33fb],
pack [0xa4bfff32c4adb4b6e7fffffef93321c82ff8ffff828b08bff87bff9d9eaf561c5fc5f7efeff616edcdffb],
pack [0x11a79dbffbb5b6a327f93e0cbe7dfdfba1e3fe2a2fffeffc22fdccbffe15cb91f73fffc95907f8b7effffb],
pack [0x1f7f7aaa9ffcffffffe4e9de855ceb3fff3f03fff8007ffdd043aa77abf3fffffff2b2feb5dfd7f25e8ffa],
pack [0xffa72618fc8d95ffc7cfff7e58af30dfe00fe001fffd743fffc862727d1ca9ffe3ebfc5b98bdfb3b7be2b],
pack [0x1ff530618380001692381efd7faff5e37da1860018007ff7fdc0861305c0000e891c0f47fab83f4ffd7e39],
pack [0x1ffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffb]] [(inflate 341 1 (marked) [ pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0]]),(inflate 341 1 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]])] (inflate 341 1 (marked) [ pack [0x0],
pack [0x0],
pack [0x1],
pack [0x0],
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
(let baseCode := [ pack [0x7bfff7edfdffe91ffffc4446fc967ff7fffffffffbf7ffffffedfdf7fffa8ffffea267ffffffffdf7525bfffd9e55b],
pack [0x7ffffffffffff9dfffffeef7e9a6fffffffffffffffffffffffffffffffe77fffff7bbfffffffffff4d37ffff339ef],
pack [0x71ffe3c7f8ffc27ffffa2b1c6349ffe3fffffffff1e3ffffffc7f8e3fff01ffffd14cfffffffff8e3bacffffc68c3f],
pack [0x71ffe3c7f8ffc17ffffb2fdc77ddffe3fffffffff1e3ffffffc7f8e3fff0dffffd97efffffffff8e31e6ffffc1e41f],
pack [0x71ffe3c1f8ffc01ffff8000460007fe3fffffffff1e3ffffffc1f8e3fff007fffc0003ffffffff8e30003fffc00003]]; let ends := pivots (width 375) 31 baseCode; let startsPilot := (width 375) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 375 startsPilot (fun x => ([ pack [0x8000800080003000000000000440000004120000000000000000840004],
pack [0x8048820080003001000000000400000004100008000400000000940004],
pack [0x8048820080001401000000000440000004120008000400000000940004],
pack [0x8048820080003401000000000440000004120008000000000000940000],
pack [0x8040820080003401000000000040000004120008000400000000900004],
pack [0x8820000000401000000000440000004000008000400000000100000],
pack [0x48820000000001000000000400000000000008000400000000100000],
pack [0x40000080003000000000000040000004120000000000000000800004],
pack [0x8040820000002401000000000040000000020008000400000000140004],
pack [0x8048000080003400000000000400000004100000000400000000840004],
pack [0x8020080000401000000000040000000120008000000000000840000],
pack [0x48020080001401000000000400000000120008000000000000940004],
pack [0x8000000080003000000000000000000000000008000400000000100004],
pack [0x8800000000000000000000440000004020000000000000000000000]][x]?).getD 0) (groupPaths 5 (width 375) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x3ffbffffffffbffffffff]; let hi := pack [0xb00000240b0000210000]; Veto.mk 82 [(inflate 82 80 (lo) [ pack [0x65eff47409bdfea77bbb],
pack [0xc3307f88186627d88166],
pack [0x98cf81e7f219d81e7e99],
pack [0xf3ffffedfe7fffdeffff]]),(inflate 82 80 (lo) [ pack [0x965a8bbc73a948a34444],
pack [0xd0eff1e5fa1dfe1e7fbb],
pack [0x20000180040000180400],
pack [0xfffffe7fffffffe7fbff]]),(inflate 82 10 (hi &&& lo) [ pack [0x120],
pack [0x210],
pack [0x330],
pack [0x210]]),(inflate 82 10 (hi &&& lo) [ pack [0x0],
pack [0x3ff],
pack [0x1ef],
pack [0x3ff]])] (minus hi lo) [] []) (Trim.mk 2 [[ pack [0x3],
pack [0x3],
pack [0x0],
pack [0x3],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x0],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x0],
pack [0x2],
pack [0x1],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x0],
pack [0x0],
pack [0x3]] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 12 (unpack 12 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H35
namespace LaneCover.Pivot.Shores.H35
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [(405, 406), (856, 918)] (launchWindow 81 82) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H35

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 21749908312 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 21749908374 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [(405,406),(856,918)] (launchWindow 81 82) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H35.gone occ
