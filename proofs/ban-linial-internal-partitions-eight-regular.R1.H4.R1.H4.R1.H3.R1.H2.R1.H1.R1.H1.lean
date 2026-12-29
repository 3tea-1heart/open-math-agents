import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
namespace LaneCover.Pivot.Shores.H15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0xae391d5512ac60d512],
pack [0xe291486600e1428e00],
pack [0xe693496553e54a9d53],
pack [0x996cb698a49ab560a4]]; let ends := pivots (width 72) 15 baseCode; let startsPilot := (width 72) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 72 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 72) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x3edf619e300052020]; let hi := pack [0xcfcfe601e700052265]; Veto.mk 72 [(inflate 72 26 (lo) [ pack [0x27fcdf],
pack [0x204c00],
pack [0x204c00],
pack [0x0]]),(inflate 72 26 (lo) [ pack [0x1fbfd4f],
pack [0xf9fc3f],
pack [0x3dfb3f6],
pack [0x0]]),(inflate 72 22 (hi &&& lo) [ pack [0x0],
pack [0x3fffff],
pack [0xc3000],
pack [0x0]]),(inflate 72 22 (hi &&& lo) [ pack [0x3cf3fd],
pack [0x3fffff],
pack [0x33cffb],
pack [0x0]])] (minus hi lo) [[0x40,0x0,0xa,0x0],[0x3bf,0x0,0x0,0x0],[0x290,0x3ef,0x9f,0x0],[0x1ef,0x3ff,0x10,0x0],[0x10,0x90,0x3e5,0x0],[0x36f,0x3ef,0x37f,0x0],[0x10,0x37f,0x3f0,0x0]] [95, 100, 102, 104, 115, 127]) (Trim.mk 36 [[ pack [0xffefffffc],
pack [0x0],
pack [0xffefffffc],
pack [0xffefffffc],
pack [0xffefffffc]],[ pack [0xfffffffff],
pack [0x0],
pack [0xfffffffff],
pack [0xfffffffff],
pack [0xfffffffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x5c8d25c8d26963723472e962723452421855a58a9637234a71cb56962a58dc8d151a468b1521551a538a541514414e2951494e2951494e295108512aa9c49c72a538e5cc538a541514414e2951494e295113356996956ad231286],
pack [0x495644956464d425590064d425590073937293524d4255900001ca4d4935095656acab3367eaf6acc9509912a1912542640125426401254265cd198e44a84a84c80000ed49509912a19125426401254265dbbd5db58e7abaaa727],
pack [0x49040490406441241020e441241020e732719106441241092093c6441910490416080222458fd60849049052090524124083241240832412419e733e24824824849049ce490490520905241240832412419331fbc7bde3f6a0e0e],
pack [0x76fbb76fbb5bbedbeedb5bbedbeedb421c4e6ef9bbedbee6db6d39bbe6efb6fb99f77ddc390019f776fb6e9df6e9dbedbb6ddbedbb6ddbedb9081109db7db7db736db68876fb6e9df6e9dbedbb6ddbedb9122001004040035f1d4]]; let ends := pivots (width 723) 15 baseCode; let startsPilot := (width 723) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 723 startsPilot (fun x => ([ pack [0xe20520f5],
pack [0xe207b0fd],
pack [0x1b07d],
pack [0x22060080],
pack [0xc0029008],
pack [0xc007b0fd],
pack [0x22000000],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 723) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x9950d02a07d56543ffab2a1ffb1ebeb970f7d9ca2614000025fd73f9e6c37bdefff576af7faa00477f33fcd5c5dab9cfdac7b8f77ef21b52acdffffbff]; let hi := pack [0x9800d0000155600365ab001a0056b6b800e518c200000000015523ddf0c37bfefff576af7faa00477e305cd5c5dabbfe8ac4fcf77ff21b52ac5e3bfbff]; Veto.mk 488 [(inflate 488 291 (lo) [ pack [0x7782f8002c002f815e3001000006007e40000000000c001e021010219d3c0084000000],
pack [0x600098002c000080560000000006007e40000000000c0000000010219d3c0084000000],
pack [0x71c606198186c000040d604005ac0000000000fcc4000004801f90c2e5e62c3ff5b1d403d],
pack [0xe3881c020703f4103c004bfaa508180000000000000013a0000002c18000000020e20000]]),(inflate 488 291 (lo) [ pack [0x7ffe87d9a1f6ff4107cd64ffafd7819f013bc0c3ff07c13fe1187fac38601218730fbf023],
pack [0x5eb983f460fc3fc30ff816ff5553819f813bc0c3ff07c13fe1187fac38603218730fbf023],
pack [0x31c7063fc18feb820cbff6d8fa84818087e400000000013fc000002c18007280020fbc000],
pack [0x78001e00003cf000090000287e6078003f3c00f83ec01ee78053c7860c278cf040fdc]]),(inflate 488 221 (hi &&& lo) [ pack [0x5000000000000000000000001020000000000],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x2004010800a00000001c0000000001700000000000c10006500000],
pack [0x0]]),(inflate 488 221 (hi &&& lo) [ pack [0x2004010800a0635c050007060018057f421801eb41020306dfcd54],
pack [0x3c0781ef00a063fc0f0007e7801f07ff7b9e01fbc30613c6ffcfdc],
pack [0x1c0380e7000060fc0f0000e1800703f039860039c30610c67003cc],
pack [0x1fc3f87e10ff5f9c03f0fff8187fe0f8008461fe043cf9ec39003023]])] (minus hi lo) [[0x104,0x1c7,0xe3,0x0],[0x238,0x0,0x7,0x0],[0x0,0x38,0x38,0x3c7],[0x3ff,0x238,0x0,0x0],[0x1c7,0x3c7,0x3df,0x0],[0x41,0x3c7,0x0,0x38],[0x82,0x1ff,0x304,0x0]] [68, 102, 127]) (Trim.mk 187 [[ pack [0x7ffffffffffffffefffffdbfe61ffffffffbfffffffffde],
pack [0x180400000000000000000000000],
pack [0x7ffffffffffffffefffffdbfe61ffffffffbfffffffffde],
pack [0x7ffffffffffffffeffffe7fbe61ffffffffbfffffffffde],
pack [0x7ffffffffffffffeffffe5bbe61ffffffffbfffffffffde]],[ pack [0x7fffffffffffffffffffe7fbeffffffffffffffffffffff],
pack [0x1a4410000000000000000000000],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fffffffffffffffffffe5bbeffffffffffffffffffffff],
pack [0x7fffffffffffffffffffe5bbeffffffffffffffffffffff]]] (inflate 187 6 (pack [0x1a4410000000000000000000000]) [ pack [0x3f],
pack [0x3f],
pack [0x3d],
pack [0x3f],
pack [0x3f],
pack [0x2f],
pack [0x1e],
pack [0x0],
pack [0x3f]]) [[],[]] [])),
(let baseCode := [ pack [0xeaa634b94d62a75ca72eaa634b94d629729ac522e5358a445ca6b14a52e5358a64a53a90a89cd55cd5db772a49967a736ddca52446a67672a5a9cd9ca5277addeb76ddcadb59e9cdb772892d4e6ce51277737adb59e9cdb77294e992b12e9ca75caa75ca72ea95894edbb95b6edbb95b6edbb95b6842cf4e6dbb94491118b3d39b6ee536db6cb3d39b6ee53531a99a93444b3d39b6ee5293b6ee54edbb95b6eeeef5f7eeeef5f78bbb9bd6dbbb9bd4eee6f5b6b3d39b6ee536db6c8318721ab493bb9bd4c59e9cdb772949119149ce6a96a73672949021ddcdeb6d82cf4e6dbb94db6db167a736ddca248eee6f5b6b3d39b6ee53229352644b3d39b6ee52922a,0x222fb53ae54fced6fced6bed4eb95b6fced3f3b5bf3b4bed4eb94b94d62a75ca72eaa63488c2fb53ae54e2fb53ae56dafb53ae56dafb53ae56dafb53ae54bed4eb95b6bed4eb94d2552e5358a9d729cbaa98d3f3b5bf3b5afb53ae56da3c7d6efced7dfd6efced7df65d3afb53ae53edbef5bbf3b5adfd6efced34fced6bed4eb95b6870f5b9f3b5b6f5b9f3b5b6d974e3ed4eb94db6dbd6e7ced4b6f5b9f3b4d270bed4eb95b6f5bbf3b5f7d974ebed4eb94fb6fbd6e7ced6db65d38fb53ae536db6e1b6f1e16df4d2afb53ae54f5bbf3b5b4fadcf9da9a223468c892649331552e5358a9d729cbaca634a832a0cb94d62a75ca72],
pack [0x723d5992dbd56df6ddb723d5992dbd5125b7aa3a4b6f5477496dea8f7a4b6f547dce7ff57ef7bbf7bb555db46dd336d95576d00777acd5db44db6576d006dd9b7655576d524cdb6555db4026db2bb6805bdadd524cdb6555db525b44ea9db76df6c6df6ddb7227539aaaedaa4aaaedaa4aaaedaa4e7266db2aaeda01999c99b6caabb6928a4e99b6caabb6bd65eb3eb7f7699b6caabb6802aabb68aaaedaa4b7b5baa4b7b5baa4e2ded6ea92ded6e8b7b5baa499b6caabb6928a4dd18e375eaddaded6e8d4cdb6555db401ddb51b7b5d136d95db401a316f6b7549a266db2aaeda4a2935336d95576d00cb7b5baa499b6caabb6b6a37d6ef699b6caabb6803bd,0x3ba6ab6fb68bbbecbbbec9aadbedaa4bbbeaeefb2eefa9aadbeda92dbd56df6ddb723d59ee9a6ab6fb68da6ab6fb6a926ab6fb6a926ab6fb6a926ab6fb689aadbedaa49aadbedaebde64b6f55b7db76dc8f566eefb2eefb26ab6fb6a939b36fb3bbea936fb3bbea9333b6c6ab6fb6928a4dbeceefa3936fb3bbebabbbec9aadbedaa4e6cdbeceefaa4dbeceefaa4ccedb1aadbeda4a2936fb3bbe8e4dbeceefaeb6c9aadbedaa4dbeceefaa4ccedb1aadbeda4a2936fb3bbea9333b6c6ab6fb6928a4d8e498d9c93efbe6ab6fb68dbeceefa3a6df6777d1d3bbe7c6cf32f99671e64b6f55b7db76dc83d59fb57ed592dbd56df6ddb],
pack [0x4030109201000040100403010920100124020032480400664900800a5248040051846ac7ecd6115611041000499110041040020e663c410004401040020c901240410400004440104100106200820020c9049020c4401041001240248004010040100401004024070820800008208000082080000ce62200820800833339888020820008008c888020820031e38f18f36648880208200106082000820800009209204192092041ca48248106482482920920418880208200080089073ce418fc92482482e444010410008399c539209051004100083c6324124083c62200820800200239110041040041992092041888020820038a731e764888020820010738,0x332208020009208092080882008000092082482024820882008009201000040100403010cc92208020009220802000022080200002208020000220802000882008000088200800831c2480400010040100c042482024820220802000033272209208107220920810710802208020008008c8824820a07220920820920808820080000cc9c882482041c882482041c420088200800200232209208281c882482082498820080000c882482041c4200882008002002322092081071080220802000800893813393026492a20802000c8824820a0e4412410507324c9c9c32619241c24804000100401003010a2128849201000040100],
pack [0xbccfeeedfefeffbfeffbccfeeedfefeddbfdfda3b7fbfb4476ff7f6c63b7fbfb40738c800899ed99edfbeffb491eeffbefbfedb444037effb7bfefbfedb76eddbb7efbfefbfbbfefbeffadbdff7dff5b76fb6edb7bbfefbeff9dbfdb7f7bfeffbfeffbfeffbcdbf8efdf7fdf7fdf7fdf7fdf7fdf7843ddff7df7fd6d1110f77fdf7dff77df78f77fdf7dff201900d00a444f77fdf7dff6dbf7dff6fdf7fdf7edf6ddb6edf6ddb687b7db76dbb7db74edf6ddb6f77fdf7dff77df7ee1083b900293b7db7487bbfefbeffb6d1102c5df6e9effbeffb6d0a5dbedbb6d0bddff7df7fddf7de1eeffbefbfeb68edf6ddb6f77fdf7dff2058a01444f77fdf7dff6da26,0x223df7fdff6edf76edf76f7dff7fdf7edf73b7ddbb7dcf7dff7fcedfefeffbfeffbccfee88e3df7fdff6e3df7fdff7dfdf7fdff7dfdf7fdff7dfdf7fdff6f7dff7fdf7f7dff7fcf203bb7fbfbfeffbfef33fbbb7ddbb7ddbdf7fdff7de1c2ddf6df76daddf6df76daef7fddf7fdff77df7b77db7dd2daddf6df73cedf76f7dff7fdf7870b77db7ddb6b77db7ddb6bbdff77dff7fddf7deddf6df74b6b77db7dcf270f7dff7fdf7b77db7ddb6bbdff77dff7fddf7deddf6df76daef7fddf7fdff77df7e0b6d0e16db8e33df7fdff6b77db7dd3c5bbedbee9e2238704884d426b863bb7fbfbfeffbfef6cfeec1eb07aedfefeffbfeff]]; let ends := pivots (width 4006) 15 baseCode; let startsPilot := (width 4006) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 4006 startsPilot (fun x => ([ pack [0x1803a0618430b83fc3ff616df4ee000debf801f0600452],
pack [0x1803a0618530983fc9ff616df4ee000debf821fd7354fa],
pack [0x400500a01bca78600c84620001ebc800951154e8],
pack [0xa0608510b8260b990161608c000c00302168620012],
pack [0x1803204181302020cba6616c940c000040b0209d7354fa],
pack [0x1803000100200009c1e6616c94ee000dab78216d7350ba],
pack [0xa0208410983e000900016000000040800090000440],
pack [0x18038021002000000007000110e2000dab48000d1350a8],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 4006) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0xe4b624dfcf9bf0100ceff104fe062b3bf9f7ffc8002e236800392d8937f3e6fc04033bfc413fff802e022d800b92d8c9dfcf9bf800b92d893bf9f37ffedbe3ffffc0062580806b1fc201ac7fffffefdec7012c0000000000256cefde0214000000002540c5000000007a04000400040008028100247bf72c70a540000084200007800000800000000001800009c0b000000000000584025082800000000000005100000000000004c00004ea058000080000024d0804a25f040092000012800000130000000000004cf0000000004028000009800000093c01e54a900500100502001e0000000100080000134000000226c0b00000000b0804a4b8100092060,0x1fb180405c0a070303c04dc065062e1281271d500000000fbedac300bf804b802368038096cdfcfbf00182766fcfbf0227f46062800000000f41316818acefe7dfff2000b88da00]; let hi := pack [0x1099a0000440f6191100c0000000000000000373780cc166800426680001103d864440300000070000082668004263400004406680042668000088001241800000800001c4000a03100028000001000081892012600049058900000800010490001000800000000080192058200c0090404000088000092000a3d982f6794c1b87d9a7cf4d3f8000000441826260b3066e65ec01261380124461c017980ee0caee3e983df8c182301800b15307803b6698c1db2c07018a0e39441be37205c60c18cf9860f7e6002300f9860f7fc8185cc0046668e3076c32810156f30a16c68db86e1e6b3e36de7f798008cb1a38c1dd9200f30500814427011470a3661b80,0x1c00010000800002000000000000000000000000200004102c006e0000c41600002120000001c22880800040400001920820580001500c0600000000000000dcde033059a]; let ij := (mergePlanes (inflate 2617 784 (minus lo hi) (lookup2 784 3 350 4 [ pack [0x6],
pack [0x0],
pack [0x0],
pack [0x7],
pack [0x5],
pack [0x5],
pack [0x1],
pack [0x2]] [ pack [0xd],
pack [0x1],
pack [0x1],
pack [0xe],
pack [0xf],
pack [0x4],
pack [0xf],
pack [0x0]] [ pack [0xaf299275335befaebf9f64fceb6375a7f46eb5fddd63cdd8dd6db27e75ac6ead9fd6fc6ec6eb6d93f3ad63756cfeb7eef9d675db1badb3adb1bab77fe3faac27cfde7ef861fb2cf969aaab17580dffcabff078ffc0fe1ffffc00e030ffff887c7fff],
pack [0x50d7e195cd643ffd487f7bff6b7b75b9776eb65dfffffddedd6bbdffb5af6ead6bd55deef6eb5deffdad7b756b5eaaeeffd7f5dbdbadbfadbdbab77fe3faba7fffdffee9b9f4d306d6d554e8a7fe55b75da0000fc00000ebe00000003fba0000077d]] [ pack [0x3fd6c12a0aaa9aa8b81415549506ab51882aa92a0d56a315700055550155692a90e001705cbffe0000000000],
pack [0x7fd020800080023ff100001040001022000020800020440e38000070000020100ffc0f0381fdffffffffff]])) (inflate 2617 674 (minus hi lo) (lookup2 674 15 54 14 [ pack [0x75f0],
pack [0x3110],
pack [0x2ca],
pack [0x0],
pack [0x60bf],
pack [0x6d8c],
pack [0x3d80],
pack [0x273]] [ pack [0x1572],
pack [0x2038],
pack [0x124b],
pack [0x0],
pack [0x23ab],
pack [0x200],
pack [0xfe1],
pack [0x201e]] [ pack [0x21fcd6ed7fffe8f941cb93ece02bc38795e3b9730e1eb6cd40087fa6738f9fe1b4c7f41f23f89c3f0061021e01ffbf7ffe784e86d1c1b0d4f9fff9f885c0088400001da3ebc000674c1e83f918007686671670ce9],
pack [0x21807827e301bf01fe1c3cbf603fc38797e3c3870e1bf9cd00003e82438c03110f800500ba380633474000001138c7fe1fe048453fa4288fe0787e0ffe3e0fff038f167f28e03440ff01e005dc7459fe21756481f],
pack [0x21807827e100bcf9e1cb93fc803c01021783b972040cf6863ff5bc1ac7306000403e3e3364006073801a05e1e000c18803e0f901080e2020060007fffff80cc40c00061012c0c018041e871b38001840b8f9e0300],
pack [0x3fc387f95c8083061e3c7c8b60c3c78f916fc78f1e3f39cec00e7d677b4000c0007e3e3364000073800000000000000000780f000001a000000006033a3800000000000010c00000041e871b38000000009060000]] [ pack [0x31fe39f4c0060],
pack [0x26071f003f9a],
pack [0x402104ffc65],
pack [0x626da0400005]]))); let yx := (inflate 2617 674 (minus hi lo) (lookup2 674 3 171 11 [ pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x5],
pack [0x6],
pack [0x2],
pack [0x1]] [ pack [0x681],
pack [0x4ff],
pack [0x3a],
pack [0x300],
pack [0x55b],
pack [0x5d8],
pack [0x5d0],
pack [0x227]] [ pack [0x3c1801e07e4cf861c383cc9f0c387079903870e1c406323ff1bc18c4307c067001f4cf20c3798f181f7dffe640f98863e3f819c80e23300781807cc4c07cc43c306790c007c19f00e698f901819e40be79a13e0],
pack [0x3c1801e07e4cc06102038c980c204071902040810404223871bc18c433e0eac04034432104e00320ba9f27e887c18983fcfea3085ff5601e06018cc5018cc4cc408e1007d8ca3d040680b91a0a3841f87bfa7a0]] [ pack [0x7e03fffffffe000101dcf6350000518018039c00a0],
pack [0x781fccf1cf1f700f11e2306f0002c000000fc605800],
pack [0x140000c00c00fffefe0036350000578018fc0000af],
pack [0x64090a000000000000e40000]])); Veto.mk 2617 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0xf,0xf,0x0],[0x0,0x0,0x3,0x0],[0xf,0x0,0x0,0xf],[0xf,0x0,0x0,0x0],[0xf,0xf,0xf,0x0],[0x5,0xf,0x0,0x0],[0xa,0xf,0x0,0x0]] [68]) (let caps := (lookup2 1155 1 114 12 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x44c],
pack [0xc08],
pack [0x408],
pack [0x865],
pack [0x0],
pack [0x553],
pack [0xd99],
pack [0x49b],
pack [0xb66],
pack [0x2]] [ pack [0x52914887000000000000000000000d38a44380000000000000000000000000000000000000000000000000000013c00aaa4b48f8002d6aa447f00084c267f8000010020000001cff80000000000020000000000000000004548c8b0c000000000000000000000000000000000000000000000000000000000000000000000000000000001f]] [ pack [0x988484a8183008777c2f4ffd827f],
pack [0xb88f8588780f780093c040018640],
pack [0x1c00e4000d80008eec060000040],
pack [0x3000000060111090000000]]); let marked := pack [0x400000000000000000000000000000004000000002000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1155 [caps.take 5,caps.drop 5] (inflate 1155 84 (pack [0x52914887000000000000000000000d38a44380000000000000000000000000000000000000000000000000000013800aaa4b48d8002d6aa446800084c2670000000000000000180000000000000000000000000000000004548c8b080000000000000000000000000000000000000000000000000000000000000000000000000000000000]) [ pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xf84fc27ff047f06f03870],
pack [0xdffeffdffffffff9effff],
pack [0xfffffffffffffffffffff],
pack [0xadffffffffeffffffffff],
pack [0x5b92dcc8bbbffff12d196],
pack [0xffffff800018000ffcfff],
pack [0x7b77ff77fffc000],
pack [0xfffffffffffffffffffff]]) [(inflate 1155 4 (marked) [ pack [0x6],
pack [0x0],
pack [0x0],
pack [0xf]]),(inflate 1155 4 (marked) [ pack [0x0],
pack [0xf],
pack [0x0],
pack [0x0]])] (inflate 1155 4 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0xf],
pack [0xf],
pack [0x0],
pack [0x0],
pack [0x6],
pack [0x9]]))),
(let baseCode := [ pack [0xb5975a5374b25bada954aaad659624d1628d2345c9292cb1268b14691a2e7316ba9a5eea5294aaa9321a5f73d64a4a4a72d49292949d2c86c86d55c68b1c691aaea78a389123892254c4b4da49228a65893458a348d1712d34925496b4c9a69349932748a5aa54aaa52a4d64352a4a4d2949492522548964155555295312ae54b1468b14691a2e2552a525312a546aae3458e348d5753d75a4929294a52694a4e96437536b8a389123892254c4a9a6d2d291465893458a348d1712a42a52749495254a4b4ca548acb1268b14691a2e4a9296a92a494a42cad2949ca9299624d1628d2345c954a97534b4a4a46a52a4aa682a9525249252249525255232114a49,0x4a8b53a53929294a492949d2c86d4949294949548e9b22b22b20ac86c86c845294aab5a94a5294a4a69254a52d1c98a389123892254c9494aad7147122471244a992942d7455249494a535571a2c71a46aba9ebad2694a4e9645745498a389123892254c9525298a389123892254c4a50b5694a4f147122471244a992a952e8a9254956969a952296a92a6b2854a4ed291465893458a348d1712a69a4a4a92a5a4a925a952522a9a0aa54948925494949255232114a52a97ba95526454949494e5a92fb9eb2525293a59159154d2345aa691a2d6aae3458e348d575394a5aca59634d1628d6345d4f5d6daab8d1638d2355d4f5571a2c71a46aba9d29cb2d2d6,0x31638d2355aa55a8c5aaa555549652b295b46db4765b475a564564452a66a5096a518c58e348d56a5294a12b56aa955462d6a549555524a52951152caaaa924a66a99a951152a22a59559552a54cd4aaa54a54454b2aa4a99aa92952a5248eb5a8b654708d4a5294a88a9518b254aa954b26c88b255792a55525692a52555aa54a52a4d64552a4a525252692522548964152aaaa95312aa62549c58aa8d1628d2345c4aa54a546aae3458e348d57a52aaad55c68b1c691aaf4ad4f5d2b26e9a52952aaaa5ab53a5d374d4925272a58a3458a348d17b6a535571a2c71a46aba9da9da9d2494a4e96454a4a4a525249494894a912aa538b1551a2c51a468bdb529,0x5a8d524a56dd2b51aaaab6a7494a6d646b5b539595e4a492949d3a9292d48d4ad2536ed2991ad52a52954a4a94a529494ae5c9db32d495aebb3b9db53d5ab5752ed5cd5a8b6d5719352b6a76d4f5796596bd59596a66ada9cb5eacaea65ada9db53d5e4924a752525a91ab6a7253a929a916e494a52eaaa5ab56a5dab9a95aaa5595b51a5ab54a94a52d5b53d5ac9b6ad52a5294b52d4b52b22daad26a9a4d25a8b4b49ab68eb52b285b68db280ab68ecab128862c51a468b89494a94a4a66a5255526a518c58e348d56ad52a316594aca56a2d942da82aca02ac88b4b68eb4ac8ac88b528c62c71a46ab562a28d44328b1ac51a2c51ac68b94455295115a946,0xed4f1a2d2ad4f1a2c949596b4a54a5292474a9552b2aa952a54a74a76ea56a5294a9554a5294a54a4a52a5594ad45b68ecb68eb2b644529152915294a5294aa9552a3a52b52955552d4cdda88a5276a58e3458e348d57a5aa52a5a99bb556b4a6aaa952ada9cad45b5055c9445292b5a5274db53a5952a57525256a0ab12266a71a2c94d4154a5294a952a52aa56569296dd2a5294a94949552ad2aca5656da3b2d4156d1d656c88a454a454a529552ab31694ad4a5294aaaada9dad46a97294ada9cacaead52d46a9252b6e95a8d5555b53a5ad76b275ada9cacaf2d2cb4a6ebd59596a66a5696bb7795c9d6a95294aa5654a5294acad52e5295b539595d5aa,0x552d4cdda9293b52c71a2c71a46abd4a94a952252952a54aa7592474ab539595596b52a54aa75c68b4ab53a595b2d6a549495a5276d4],
pack [0x9cf3cbd257beb7eb6f178eef3db6a6df6badab77cf39edb536fb5d6d5bbe7717beb7dbcbdef7bbaf3eb7cde2f3cbcbce669cf2f2f495efadfadc71d4f95d4f53b6258e3a9f2ba9ea76c4bc5e79e38e6da9b7daeb6addf12f179e7497bc78e2f178f1e3c5e4e3d7bbbdebcf7d6debcbcf397979e5bbd78f7d33c71def4600ea479554f9554f533401c0e5e4600bdc638ea7caea7a9db12f3cbcf2f39ce5e797a4af7d6fd6f98e3a9f2ba9ea76c4b9e2f2f2f1c6da9b7daeb6addf12ac2bd257979d257bcbcdbd78edb536fb5d6d5bbe7af2f7b9ee79cac2d8f2f497af39b6a6df6badab77cf74af7d6fbcbcbc7bdebcee797af5e5e79e5bbcf5e5e75e3ebaffff,0x7b89c2bd2f2f39cbcf2f495efadf7979ef7979d78fb7e67e67e99fadfadfaebef7bbbdef7bdef7bcf39e77bdeeacf8e3a9f2ba9ea76cf79ceef31c753e5753d4ed9e9c2f7d4de7979ce731c753e5753d4ed8979e5e797a4af7ccfd4f98e3a9f2ba9ea76cf5e7398e3a9f2ba9ea76c4a70bc797a4b1c753e5753d4ed9ee95efa9f3d79d7979ef5e2f7b9ee793857a4af2f1c6da9b7daeb6addf12e78bcbce92bde7af3def5e5e3b9e5ebd796ef3d797979e75e3ebafbdeef6f2f75e7ccf97979ccd39e6f179e5e5e92bdf33f336deb77ab6f5bbd638ea7caea7a9db12f7bce7bdb6a6df6badab77c4bdf5b8e3a9f2ba9ea76c4b1c753e5753d4ed895e979e5e73,0xaf2ba9ea76baf56af7bbab777fffd67eb3bd5bad54bad5beefdefdebe955bdef49c5abcaea7a9da9def7bdead5bebdf55b55ab7fffdde7bdef5bbdefb9eef3c955a55605bbdeb77bdf73f73fbd2ab03e9c7bd2ab7bee7fa556ef2717bd8d56adfb6f3ab65b97def7a556bd5ef3d38ef77bedfbd7eeeff77f74ef5ffefff74e3d7bdebcf7ccdebce5e5e5e79e5bbd78f7d33ee38ef4600e8c01795caa3a9f2ba9aa7680381cbdc638ea7caea7a9db3deeeec71d4f95d4f53b67a70bdf77edfb7def5eeeebdebd2bdf6fdb79e5e523caaa7caaa7a99aa4e731c753e5753d4ed894e15e95e797a4af7ccfbcbce5e5e79796ef7af1eee72b954753e575354ed52739,0xddb6ce7af2b95bb6debaae2579ce2b7d36d712bcbcdcbcf2f4971d979eed36de5e715c979f4dbd5bdef75e56f7bdebcbcefdb95666979ce7722f15712fdfbf3f3beecfdfb6fbbb75ae5ae255c4bf373cf38fcbcf769b6b8979c7e5e7edb6b895712fcdcf3ce3f2f3dda6dae25e71f979fb6dfcf7bdedddbdfbf7e77dd9f9ddbbddf77b6cbdbb7af7bdefcac0fcefaef6edebdef7bf2b03f3bebbedce3df9c46be37d738f75ab7c777ab77ab77a9675aa97a0e295e5553d4cd007938f7bc95581e71de49c5abcaea7a9da2b17abde7f59facfedbbd5bfb59dea59fbd7df5ab7ddfbdfbd64e2d5e5753d4ed441662f14ad995e5553e5553d4cd16ef4ef4aad2716,0xa70b5bbd7af4b5bbcbcbdf36fbd3bdec6ab5ebdd5bef6f4ebd3857a55c9d5bdef5ebdd7bdef7af5e5e4ebddf59fdb75aa975ab7eefdebefbdefbdef7bdef7bef6d9d5bdeadef7775ec6ab92dde5e563caea7caea7a9db3ddbdebd8d5727739ce3baebd7ab895efdb7f6b3b96ef2f39cbd25c5712bcbd7af3b2f2f7ed66088c4e35bbcbcfdacfbdef5ebd7af3bab7ddf2f2b95bdef5ebcbcaddeef7efacfddd6aa5fdaceb56fddfbd7ef7bef7bdef7defbbdef7ab7bdef7baeab8956edb6f6ef7ab895e5e76edeedb673d795caddb6f5d5712bce715be9b6b895e5e6e5e797a4b8ecbcf769b6f2f38ae4bcfa6deadef7baf2b7bdef5e5e75eddef5712bcbceddb,0x75ec6ab9272f2b1e5753e5753d4ed93af7af5bbdef4e9d7b85cc6ab5e9c2bdf7bf36debd7ba5cd6ef5ebd2bdf77e6dbd3979cbd255c4],
pack [0x31c71d259828f28f3458288c316d5b60d55655992c638b6adb06aab2acc958ae28f3120c18c6223068f30904c31d1d18c831c70749660a3ca3caaaa904aa92a4c14955552095525498293068e38a28db56d8355595664e5c5838c96631e38f4783c78e1c8e931a22318d1c51e68d0d0c23a3a38ec49a2c51b124918c68e5892a4a2904a292a4414924868e8e5c11555548255495260a4c30d1c746318e0e3a4b3051e51e615555209552549829218347474515b56d8355595664e5f35d2598383259831d1e31a28b6adb06aab2acc96347062388e31f35e1c7096634636d5b60d55655992c497051e631c1c16318c188c32306060618ec49c60e0c60a0706a48,0x822d24c24c74631c1c749660a3cc61818c6383182a328628628d8a3ca3c81c18c62231886210c631eb38c6210c49d555520955254980c61088c2aaaa412aa4a93018d24c5146861a10842aaaa412aa4a930526186061a493050c51461555520955254980c6842155552095525498293493061a492aaaa412aa4a930189260a28c31a11a3a38c68b062388e1a498493474515b56d8355595664e58e2c1c192cc18630318c60e0a230c8c181b12718383838c60a07063188c483046050c61a1a1080218482618606924c1431431b615994db0acca555548255495260a4c6318e316d5b60d5565599397147955552095525498292aaaa412aa4a93052612638e8c6,0x409552549823460d4922304454951628b151894198141910c41441418d8931925d2ad0255495260d18c6324c1828d1468418306d551106318c7d598a3888820d89362527d598fab31471471a31b12928d2631b12628e36362488349a315624c122249125010210c63624d1a9221a4884428c82828c4d463446b58dab52446931a318d0c50c68d08e8e8e8e38ec49a2c51b189248c60a48c149a332555520955254983964b1c11555548255495260318888aaaa904aa92a4c06349314628ca3368c68888c18d24c146519a18684952514825149522000842aaaa412aa4a930526926926061a493050c630d08e8e8e3a3b1263458884264aaaa412aa4a93020c63,0x10246863430182048924c149e318b051b260a4d0d091f1c70964503a3880646878c5803a346c918318c468e0c6318d1d18b12104041a10840048260a491224242080891222410240440c149829242471c6291d1c4032305263148e8c871305260a49091c718a4747100c8c1498c523a321c4b1c6318901312244841011211023114720481020634631891c25918a3e40818d18c62470964628f908a8b8d5166112212a2e28322262a312a312a3222833022a9528128a4a9105241a4c630d8949849105d2ad0255495261309a35245458a2c488951892208a8c8882821a8322188288282e956812aa4a9304d51154a94044a928a4928a4a9101f5668c6c4974ab,0x3492ac49a3492ac48d0d1432631a318ab1268d11828e3c68d1a49a4980d18318c68d11a318c634686868d1145891128330283228e41418d598d598c6318c628c41489218c18844468ab1203eac684d525548255495260310318f1562404421082248d1a3052689112441121f5634210c249060a4f0d1a3420343448822ac48082ac48d091046318c68d1a34223051cc3c3018318c68d0d0c1188868a2c51ca0cc09104506451c82835663566318c518a252486306218c62493052608123448c630526868408188123431a180c102449260a4f18c5828d93052686848f8e384b2281d1c4032343c62c01d1a3648c18c6234706318c68e8c68918c60a4d0d08103,0x478ab120343426a92aa412aa4a9301a346346c498c68d1e2490ab1268d24d147143268f1a2490ab1268d24d1472864f1a1a10c249829],
pack [0x10820e36fe200a00b83e188861dbedbbbefbbeee48210edf6dddf7ddf7726134200a1c6f1084223c200a1e37860e0e0870d083c38dbf8802802fdf7fdff7fdff7beffbeffbfeffbfef7de1f041061876fb6eefbeefbb9b683e104dbc20408381e0810202871a1c22210e0840170e1e1861c1c107771c18404d34d10871b68ffdffffdffffdfffbef378f071b6f10fefbfeffbfeffbdf7861e083821087841c6dfc40140143fbeffbfeffbfef7de30f8383830f6fb6eefbeefbb9b6c26e36fe1e136fe20e0821c18edf6dddf7ddf7724383c42108410c268283cdbc3821dbedbbbefbbeee484dbc401420f0f0c210f08840a3c78f8c30777087878478688f4b6c,0xe21e37f37838210f0838dbf8802843e30841e11e180a09a09a026802802a23d08422210c431884208c1044318b709fbeffbfeffbfef684318887f7dff7fdff7fded0e37840b70c3c318c7f7dff7fdff7fdefbc30f8c3c6ffc41340b43fbeffbfeffbfef6870c63fbeffbfeffbfef7df8de1c3c6fff7dff7fdff7fded09bf8816861c31c1c108707c4210843c6fe6ff83830f6fb6eefbeefbb9b6841f0f09b7f10c3c61087878621028f1e3ddc21e1e1e10478688f42108871bc478c1343c3c31f1e30f1bc30f8f1bff104d04ddbbeee6eddf7737efbfeffbfeffbdf784208421dbedbbbefbbeee6da1005fbeffbfeffbfef7dff7dff7fdff7fdefbf9bc107042,0xfbfeffbfef23878fae223c4466d409a04d60f570efd70ed0350b50bd0eee215c76ff7effbfeffbce10842b8f1e30e187f79e3c4995118c21086661080688c71eee3bb9be6610ccc2100d00d221ddcdf0e3421ddc4201a43bb88c78dc21fbb8f141d5edc3fefb18843bb8e1f5c71c68c46202a17a033101a44739e9339b4471a1c210e1841370e187070704107771c18404d09a68879f78f3efc1effbeffbfeffbfef6da6d0f10fefbfeffbfeffbda10888fdf7fdff7fdff7b438de101a0280a70870888f10e37f101405c30f0ffeffffeffffefffdf78c7f7dff7fdff7fdefbf1bf1bf8c3c6ffc413421e18707041c1ddc4383088c7dff7dff7fdff7fdedb421,0x161b70c387cde2c369a6f3ef81087c404d79f7e1e1e0c083cdbc3e1c10b19b70e043e6dc101351e21084707884210e0e08c1c3fbb8fc318f9bf9bf9f7e1c38787f771e141d5edc3ffbef3efe7df87820821e0e0858cdbcfbc10f070508ebcfbf9f7e1e082087838216336f3ef043c1c1423ac084210eee21c3870feee3c31e221100ac37de3c4384210e0f36e0880178f10e1084383cdb82200506b0c6961b9d19a0ac31ae1da31ac1eac1eac1fdae1dfa3f7fff7ffff7ffefbe3c68421eee6f0cd18f6ff7effbfeffbdbcdc3eb8d026813507560f541f6b07f6a17a02e1da06a16a17bb7fbf7fdff7fde7befffbfffbfff7ffff7ffff7ffed9987087771dbfd,0xf8dff771c38dff771e1e104d421c210fddc70e11e201b070e1c6fc6fe6e1e210870e11c210843870f0f0e11026a0eae1dfae1da0150bd0a610a610842108430871f6e310f10c44470fddcdf330f0fbeffbfeffbfeffbda1e210c1fbb9bc46318e268e1c3cfbf0a0ea83edc399878631f37f1f9f7c1e1c387c7878507dbf77378ff771e1a0fb4210870e1c38623c4028707cde210870e1e1f1108808813402b877ea0fb5c3b402a17a98429842108610c3eb8c43c431084269bcfbf8b0db870843cfbf0f0f8f10b0db861c3e6f161b4d379f7c0843e2026bcfbf0f0f06041e6de1f0e0858cdb87021f36e0809a8f10842383c421087070470e10879f7e1e1f1e2,0x460fddcdf8787df7fdff7fdff7fdedc3843877710870e1826f1fddc70e37e100d04d70c1c26f1fddc70e37e100a09ac1c3c31f37fe7d]]; let ends := pivots (width 10671) 15 baseCode; let startsPilot := (width 10671) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 10671 startsPilot (fun x => ([ pack [0x7dfffffffffffffffffffffffffffeffffffffffffffffffffffffffe5ffffda7fffff2689ff3fef9f3ffffff88977ffffffffef87fffff7feffff3dffffff7ffffffffffffffffffffff9e17feef7beffffe0304ffc7fff9fcf971ffc39046002c20fffbbf1ffbfedc05c01fb3ffe0b99fe3dfc7dfff9ff1fe7458fff0f3fbbfe7dffff1fff],
pack [0x71fffffff9ffffffffffff7ffffffcdfdfaddfaa777fdbfe7efbfdec9a27fcffbe7cfff97ffff69fffffefffeffffc44bffffc7ffefbffd7feffff3dfff6ff7fffefe3f6fffffbffffffffffbf5ff7befffffdbff7cf7fffee76fffbfdfbff7fdef7ffbfebefefff1ffffff1fb3ffffbbffffffcc5afffffef5fdfbfffbd7debfffdfdffff1f],
pack [0x7e0f81ff81f028e0e5d001750043eff1f7f787f18fa1d01751f0fa7f771edd8e1c3e9fddc7b763870ffff1dbf8ede03fd707b07837e40ef3ff01fdf3f003fce401800401afc73a067b04040ee78e743fe1b900077e72a3c11f60b879c77a86e3873bebfabfcee2d0ed402323aaf13b14c750cdba9c44201cdbb1f5bd5ec0ebe4ef3fc3ef],
pack [0x5dff015066401e3bff3f1efafedffaf41c8a10883879f1ff75c9f3ff9fbf14a589bbe7e7efc529626ef971806e3c371e0bc1fffaffafce23f09c3f1c4f7dff7f1f73de6bfbfe5419fffb9cfbdbf100208b449c0fbbf8039f7fbfe1fd75022817181738ec50f77cf6fd7f13f198345d8885ef38fc30e5c3bbd7e3000a2e023e3bb039d6f9ddf7],
pack [0x5c1c18020693b580054b66971c712e74605e60f7e98476259fc71e177fd843b5c1e3addff610ed7078eb520e97f68bfb4dce17bdfbdcc065722ee12471ed172cb3943fffec7a8deb1a45fe3ee3f1118000001d8fbc7b180079b968e709c2ff1fde37fefe78ffff78fe3fa3f0000001f02661c200f8f65e20fbf89fb100bf5ef8f984979efee0],
pack [0x64fcaafffb9ff6c547ffef3f7d9336b9a377ef77fe8e7ee6bfffbe0b64c0ab7b7675fed9302adedd9d7f9c7b17e7cbf3ff7a78fdcfdc91d5d66fe329b3ee3b3ce39fff9ff5bdb2f77e45fcfffff353b2affffc9ffffd3bbffffff3fd75cafb7fde75f1c5591f50fffd7f37f1fb3dff9b9def79fcb95de3bfffe74dbeff93237316fd7ae1fff7],
pack [0x7da3c5f8fe64480ff8101ae8aa8efa0e9c8a98080003001f40a841ec81279cc02a08032049e7300a8200f98068083404100100420423feb2a8900c10001fcc530b7bde6bfabe540081fa0349f8aef69c51e955b25e936ce4002c2c0a80b13d054a925e4aba2007010283e890400e916222109f2444233d49dcbcde8f4a2f65992d0c800e2018],
pack [0x294fffa51d29fffe97cff107d768c4bbf775af7dfffeff58af74ae1365d8eb4a77f7f8d9763ad29dfdfe0000077683bb4400001041077b520c5d543d9e1040404468201403416b3cc58da796041da43efe922924e12e4549dc52de97cdfbd268d4e4e195830dc0010c000000eb09220000600000385446d6201b923491b0416257d139c02008],
pack [0x20000000000000000040000800804004000000000c041a0000a580400106800029601000ef7f98814c40bfffafad3ad000015002800000800228a080000004000020000040200240000000000000000000000000000000000400004001000000001013acde211012447bbe9be688850820200240000100000040008000001400],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 10671) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xebbd06d686beff7efe6c0c05b5ba3bfb20f8e05ee9dfbffc460000005000000300010000001bc9090004000003e8000008000000006d0000200000002dfbf93d5a5dffe3dfef647901800000000108801800000001e83016e6c5b8702f78efea1e9dfbffc4a0000400000002d800040000000b7bc5e6b800040000000b7bddd7fedfbfeff7edff000f599574d7a1afbf5afb383bf6fc07e202f8008001100000000004fdc05bbe000008000000006d1f7779eaddd77ff928700001000000001b5f78b8bfbe000020000000036837dfeeeefffe820b7bf005020000000073bb97ef806d2f7fe7b8200700000001affccac3deb2f7ffebd0d7df3d06d6bfdfbf92,0x282000012e0a90a048c000085a4940a91901aa968c00c18005052236127fffffc00075e55d35ebf5a1afbece0efdbf803e80be026e080000900000000005fbbe5800000000000024000021800000000205d023b9ef6ed77fe49de7b00000040000000026780000800000000da0df7eeebbffc93df6b79deb8377e07800000400000000587bbe06fdfcf5ddd77ff897becbdfef236fd2b7e2004488000120016000000000000241638008600000000207a3bcf65c00004000000006d1f7775dffe468b00020000000073db80000800000000da0da5dff0010e000000035ff927bc5c416ef72fde3837eff8bfbe000020000000036bef7777fff25ef96b0f7fff5,0xfe7efef656dfff7b5fcfdff7fafd9db7eb7b6deebbf66f3bf9fbfbdd7f79cfefeefacfcff87fd5f9dfcfdfdecadbffef6bf9fbfeff5fb3b6fd6f6dbddcf7c83f7cd2bfffb7fabbf2e1e3a85fff3bfdbfdfd99fd593feafc7f50fe77fb7fbfb33fab27fd5f8fea1ddb6db0deaf661fbb7d5fedbced37bdfebdb79da6f7bfd7fbfff7fff7e2cf77ffff7feffdfffbff9000000000000009208241000124820b00000000009030c00f7fbfdfeffbff7ffdffbafffbf7e01884000000000006042100000000000000000280082000c4200000000140240043feff7f6dfeffffbfffbf7e89002001c220000000000841249222202407fc014108a0800085000025282,0x5abe0dfbf7aa7038800000003f76ddd706cefdeeffb383eeff95cddf7bdffc707ddff2b9fbdfbf16dfef7f7fc707ddff1c1fbafd9db3ac1fbbda377bef7fdffbf7b6deef7b6def777df7fbfdfffdfd1efd2010222289241264bb7ff07ef03bdf7abd400000001f7b665f810f8fd5f5de7fd3eff7f03d8f56dfff3bcbebbbfbddbf7c83ffcf07edfedb6bdae9962fefeedbdeeb7ddfaff7fff7feff6fd0080822910210b6959f9ff5ddfb379dfcfdfdeebfbce7f7f77d67e7fc3feafce]; let hi := pack [0x42e1201800000001808228080580005506112014000001100070000003000000004000000400e070032040041635c060e000000082020006000000420006c025a0000c00000000e030e301b002e300c310100c621608a018080708900600014140000011008000c00000082446038c0600108038004780038c06001080220001200000000200c68004280b000600008000c7000801e8000d0734fa0c1c0000003feb0201a40035c060e0000000820008860122280002d40f7b8cf8e03800608007030001fc6d9f1c07000c144800110000007474800422f908007b20000468007892d00000008b780084c2340001340c014000000003000042e12000000000,0xd5840b005081474b11399f3405169606e6fe540073dd006302c080c0c40000002e34000a02c0000806000031c002000f4003400d90cf8d061c0000003fea0400036001ec00000143e41b000c000430288a2fcc46009128000b62000de7a2f870000000d881bc061c000000305120011000000600094800147c000987797578e0000001a1844189000000220000014000000000dc002d00183fba21ffce8ffe1be03ef80e0014380063700f180c3028885c4300a0ce030e00000008200088a0000b9647858f612800000047bdc67c701c00305125a00033c50600886480002c003828e9008d000044800030001fc6d9f1c07000c1000880000050006803000000,0x1a1200000a000000001026040040080004400004000000020808000000105301003800a0200000000342400001400000000204c080080100000002540032940000001440d161c57a0004000002000202a2c00400802f00800000400040545800801005e224124f205018600482a0024312c8000040486259000008000000000818308800000000000000002b085a1041800026d3610050161b4dc0de0c03018048802210800000000000000200450000001dc70038c3b0e03bd1d01e0381861c30c3900a3d5fb7c7f23bc38c330ea6bed9cfb80100008200000000000001769fdffc2987926c992f55b6db6085d3dbe800e6a0835604f37a5f600ad58,0x21416200005508c65e2b200000090028f8110001004c2c00002a32200020038680000d46000000e12000000038680000e1a00100620452600005c88000000000084800008400000082080000000002e102dfef80dd145bc50b4480090106002004020f0490000080080002f0700a0a00800c0000060070a12000402014000000008330003068000024140506688000010000040020500000000000902ef7c38506a882000a6020022200002000000010404000000082980801c005010]; let ij := (mergePlanes (inflate 7651 3679 (minus lo hi) (lookup2 3679 7 725 4 [ pack [0x5],
pack [0x78],
pack [0x0],
pack [0x7f],
pack [0x6e],
pack [0x66],
pack [0x26],
pack [0x19]] [ pack [0x6],
pack [0xa],
pack [0x2],
pack [0xd],
pack [0xf],
pack [0x0],
pack [0xf],
pack [0x0]] [ pack [0x8fe1fefcc40ea877e6207543f7bcddbffeeffbfbe40520071ef77fff1d76012a9425500e2a9ffffd4030000014d804a83beeed6ff800c0000007fbfdbefffdbcb3ee1fffa3a10433e38c1be00fc40ac9200d11a1ff0ff9fff24cffe7ffd5493fc84c92248107481111e0b24e7ff909924424643ffffffff03c3fe7fd487f9099fff3fd57249ff0c9230a43e082b24979fea41ff781924404863f1878df00242ab4108ef3fe687b90990107e0eaac93cfe42667e7c0ff842688343de7fee42642aa83f05507fc080109f9f00f9cf8e3e006c3f102b0981118686a43fe7ff9099e7520fbcff55213fef0325908823e08af249cfff0cc1201231f8f803f1b048557,0x50f5bc800f6e521c3fbdf887c5b8d9fe9ef31f24f365b79cf5efdf6f1f24b1f800ae5160bbff73b792dfd9a084b40402e4ffabfffffffdf9edfc2a3ad124887caf27f720804e9c421df13c95e3ede6483d2013ff19fe43ea810435fffd04417013fefbbaaf7d8194fa81a753dee76f2c1ef9ffe5ffffe069d82a3dbc307782bc7d27c3c3ff93c6a0965041bdcede583df3ffcbffffc0d3b0547b7860ef0578fa4f8787ff278d412ca083dff9dfff7f6f6861e2f77f6fede1ee184dff7cdbfb7f6f0f70c26ffbe6dffb3c342f],
pack [0xff6ddfefdff6af7f7effb57bf7bcddbffeeffbfbf5a529171ef77fff7ff6813ff76ffc6e2e9ffffdc03cc46534d804a93beeed6ffa00c300700fffffffffffffffffffffb3a3c411a200000004d03009200c0181ff5b14031922185000282498652209c074e6678eef9e0925030ca4413c1393c560aa01f87d7850028030ca441e280283924e2a209ceb3f5c7009240401400c3054413c0279c0006300001000359cfe080187b84a4419aff5940249a07291101037ffef3e8fc3dc100e129100007c1180fb0aa1f8f40403f0046880000001340c0098001860140185030ca4400a0000200a0949860a8854f069f5c786924a0e2a2409e09ce000002c60020007,0x10dfbe70edee19983fbdfcdfe5bed8c64162d8b26825b7448bcdbd6ed9b2ed8c80ee5d79bbff69b74b9adca3a2741d92f35cfddeefbd9ab737611abff79cafffefa7e7a8f9ecdf742ffc886bc2fbc5ec1fb2bbfd16636b3ab76c3d75fd1dd163fe8ffffff7ffffeb0ff13793cfe7deea0ff9bffd75fffc4dfa321f7b283fbd785fbf72c2ead287af9651d39fcfbdd41ff37ffaebfff89bf4643ef6507f7af0bf7ee585d5a50f5f2ca3a7ffd475fbf34ebfdffd7bafde69df7e17cf7a74af3ef34efbf0be7bd3a579aefbebfb],
pack [0xcff3fefc20cdacf7e1066d67f7bcddbffeff5d7bfbfadf171ef77fffffe9e1356bdaac6e357eabfeb03fffffe8a784d7fbeef7bff7c0ffffff0bd49e4f601e43ff11f62fb392c82241ce3ff00b200ff0020300400004804080006400808000040000603f88198001004000000080000c0240403a9f55fe000004000800080000e100080000010006031400800000008004000208000c0338043f9c1cff80403fca6301000000040000e000004100000000000000000000c1700002000100003c10010020008000000000000f989073f00fe2c803fc009004104000400080000e20004400200000410001a00f900800000000010003e012021fcfc0139f8807f8,0x6f75bc0ff76fe0640fb3f8bae5bb7f210462e4c061fe7704a1d79d6ee5c0ae4c9f522ff97be361b702aed853642a1b92e0a3df6bb6d6f75ffffcef7ade07df7cb7403b2081b71dbffdce0801c2e9d5b41dd3fd3d1603bf157efbe975aa9bb2f0137efbbd5f7d81fff501c76f2ec74eca0ea9f3d975afe071c42dfd3ba83640385dc7fa22eaeebd516e29b05d8e9d941d53e7b2eb5fc0e3885bfa77506c8070bb8ff445d5dd7aa2dc5360dc5055fb76ced452b3ffff4ed9d16c148ffa70b53a76ce8b60a47fd385a8550cdf1f]] [ pack [0x1008102040383002000321c001003fffffb2cb371d7e665c14b25f3b6cefef7997f0b243e665e5f98977997f0b243e665e5f9896ff9ad6fff35b6fcce6b6df99c49f491491e00000272fbc000000000003fe000000f8000003e3c0],
pack [0x1f7f712a4abff40aaa83f7d15126ffffff4d34ca108199a4000020c493108c8669700000819a1a780088669700000819a1a7800910e5395fcce49f0019c93e00fbfebfebffea82502f2fbd022240000013fe801491fa02ffffffd2]])) (inflate 7651 1696 (minus hi lo) (lookup2 1696 15 235 24 [ pack [0x343f],
pack [0x34e9],
pack [0x51be],
pack [0x0],
pack [0x7810],
pack [0x4bcb],
pack [0x0],
pack [0x37ff]] [ pack [0xe61e],
pack [0xf232d7],
pack [0x581be8],
pack [0x0],
pack [0xc4bd9],
pack [0x9c49a],
pack [0x39831e],
pack [0x61c61]] [ pack [0xbe7a8ffee814e27d4124a829b4fc8993dc0bff18fe042007201c2bbf064da70bf84b8e57f84b8e57ff30c95e343e343ffc5ffffff8d4004c8181c0180ff002c0e0151580760102b8147834b419b012ff83316fc43acd3eb37c41fc251c104204cffe04800c33f84e300b3a4b7fffe79800121800c673bfe3f8bc50033fbafe1e7b618df2dfadafbf4000000803000672819a29c0f22100001e4f8e027a0ff57f8f965f73fe16027f45500394b9f09cf383e1f7080023fe780445d25f8399e7baa0673c44200021feaff1fe176241effed2f3922f],
pack [0xc79278d7f48bb04bb820f11754a78d9be484ef3ffffe21ff201c17af166c87af9d7ffdb79d7ffdb47730091a183a081f104bdfb7eeeeefdfc1bfe5180e3c03e0f4081fc0072a6d3c2058081c06736cfff5dffb09ff3352c107e442db5e5956d35080000ca634984ffaedfd6b7c3e77dc018d18c932111c0210f900a115ffc3a28ff0866f36f57eebf00000c603034240008c0140ec00000edc0b8e037acc00000e97fbf3f217023f410003848000881283e1c79c00c20068af7beb5f839df7b2002119800001c1800001da1b4241ee6e80f39bfd],
pack [0xa345702f8000c23541042001bfdf8d9bca6171270e052007200c03f7166d235b9acb081f9acb081c7f1049165436441f1449cff3f9c517ecbfc1c299ce3c03e0ec021fc00f26f978085804541033cdffec0e903bfe01938dffe5fd99be596bfb60ff08010478987ff56e7edff0300c28000298300462afc028bef85e2be20041004f0b9e1b651b2b300000ce0303447fc71628801f31800edf67022172c01f800115fe7f93f9027f47f8e618000010100fff080c00e400135777f6af801bef5ff1c625e63001e003f000040b29004f0e7a618b7f],
pack [0x8201000004019003f80060019d848993c000610007fc21ff3e0801a3064c000b987f7917987f79147f1009161436143d0048ce1384ccc85f81bfc0000e300000e00000000600003800000414103000e300000000000000807c41fc011c10420040fe00000400086a300b004b7ff1e7900002000000400edc0fba28002007dde1fb80022200253c297cf83fcf9cf3c069400400001ddee3fffd200223e3cfeaff8e1701131399027f4328021839f09ce38259090fcfc7fe630454025ffc79e7a6500409bbdc7fc1fd5ff1f81f09000ffe28019b00]] [ pack [0x5f9203fffa65fe5b60fcefccfb7ffac00e7ea00000002308c0760000adc],
pack [0x5a00c2b4025de5960bb8bc4000300000240337c3fc3fe9ffffeb1bef22],
pack [0x5a00cd140004e006f0008001b67082808043983c00381e42088ce413df],
pack [0x2000000230004800104744088480053a13c14800000022203f8000000dd],
pack [0x48080000000000000000a00000000014000000000622]]))); let yx := (inflate 7651 1696 (minus hi lo) (lookup2 1696 15 120 12 [ pack [0x3420],
pack [0x7fff],
pack [0x2e46],
pack [0x0],
pack [0x4b12],
pack [0x7b2d],
pack [0x5208],
pack [0x24f7]] [ pack [0xf0e],
pack [0x17e],
pack [0x2],
pack [0xef1],
pack [0xde7],
pack [0x921],
pack [0xda1],
pack [0x25e]] [ pack [0x1d3affd7e3710de206fbc000e0a73933d662eefff803fe02c1f0000e64c883ffffc50703ffc5070000fffffbbbfbbbe00bb6bc0f00303780044019e6f282dc1600c2e02b004000018b858452d01c2063615d6b000132404003be00fc63efdcd7d000f7fefb8007e24ff4c7f483c19c6c399de7fff81fc03fd741e7fdd5f93e1e74fe8441f23fca7f80e7380070cc38073ee1081c003e1f801cf8fdfc7e00e61c7080a28e0c74fe0ab9e7fe0758cc034c7e0734f9bc24d98efbaa3fa07c671853cf81c207c3f0201cc38e03e3defff80f9d9e00d1],
pack [0x1d3fffd6c4801200f90407e08ba77f7fd7faeefff9fb27fa0003fc4cfdfaffff9ff170eb9ff170e83e20091c5c3c5c28004adc170418c813003e067903cd3fe9073dffd4f1f36f8277fa7ba92fd35e7fe7bfffcdfecdbf3ffb09bcbc00824008407e080da2440063e008384003c1840838120000c061003fff001f02d5b53e1ff0c1744cdfef8bbf00e7380810c00020f900009c100f9f80100401dc5600e19c716002000c80fc4a801f181018cc104000083061bc00d9930441c2007c6100103e060001f3f0001c338e05e2d7ffd90802006001],
pack [0x1c3a8fd6c804200800002ee81fa74e5fd77aee18f80320021e0feaac997adffc8fc180548fc18057800009100810080ff40183e0f830300004400198c7cd23e907371fd4f1b36b825c7a73f12980200c0040000019324040030000fc60005c005f00000ca233f0470f88b9f480ce1c6fc7fd80f9f3839023d041e0fcd5b1221e04de744df6ffcaff8300c730003003870608df63e0300070006003fc16300603807c5eeeec72038101e0e7e0863360200fa7f298033c0603f849cfa04f871853c1b81006000e3e00c07001e0dec7de001801e6af],
pack [0x1007000000000000000000000870913c26060270003200200000000044800ff9fc100039fc1000000200918083808200bb4ac0b003037800440199ef282c2d600c215ab00000001885d8452d01f7e7fe76e9fcdffff7e73030000fc60005c005000000ca28007e2c008384000ce040800101800c0010023d00000000001221e00c00000d02d883f0c1807018f3080000000000000c0607120030000810300638000a2000c00001500000000213004b100003002430126000041c2004f810010000000180c0e00600c7020040000009000600051]] [ pack [0xcb8705ad8d987ff3f0000fff496000],
pack [0xcb8640604042800c0c3ff7ef496fc1],
pack [0xcb87e7d7f7e7800004800810000044],
pack [0x280818400c0b40000000003a]])); Veto.mk 7651 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x5,0xa,0xa,0x0],[0x0,0x0,0x3,0x0],[0x0,0xf,0x5,0xa],[0xf,0x5,0x0,0x0],[0xf,0xf,0xf,0x0],[0xa,0xf,0x0,0x5],[0x0,0xf,0x0,0x0]] [64, 68]) (let caps := (lookup2 2272 3 252 15 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x20cc],
pack [0x2216],
pack [0xa],
pack [0x36df],
pack [0x0],
pack [0x536a],
pack [0x7010],
pack [0x512a],
pack [0x2ffa],
pack [0x20]] [ pack [0xcc6140642000c6140642000904543150c8003ffffec0010886d6b83dfe843003bbc7fff392887ff4c28968824087b11a04fe7a56011d0eda5e8e0a5efc2f8a8b6b50df1edbfee952c0ddde7ff826000817fffc006840dfffe2007006d13fe000a6007ff80009801c8c83fe09800207931847dd3bfe01081beff901006cfff80009801e1fe0090819f801801cfe10040645364fc60000d22a8589db53351fff000fff000ffff800200355ff00001fff80009801ffffc000200243ebfe20011bfe20201db6335347ffff80004007ffe0040049ffe20000506eaab107aefff8002980173fff00013003c4df80180193f18000392bfc088013193f8040419495813f,0x7c16222808100800000007955887809888a28238181021801c952f8],
pack [0x6884048480008840484800020aa846a11e3337c001f7b1b880280110039c37304423f80fbbc8000fefddfdc740007b9b40fe837f818ab8035c214258450eec408ff228885bf800000280210007bfd98b40000fb06d5018002ba07ac024003e98bfdd4007a60ff743001601eff662d4420187d52801c1aa00000581ac020007a60ff740001c8daa0006c1f74201520ea000410037dc1a004020090000880400c1a000a1600002203cc8000039024000fa60ff7400002840bcc80000016c4300012d60820020808100005081799000120799000013cc09000020001401000fa62ff7408001f4c1fee800006c1f74000df7068400032b9230240044e9440100083f,0x40356e67deb3216625302c7dd5c0074db99f441b0209925041cd4ef8]] [ pack [0x3fc02d7f603a001500000008003ff36ffd780100110fff0000e0063000037],
pack [0x4e3049c34310af198f17973dc78b00000c026082210010006048202a0400140],
pack [0x40000080006f0007c000000760000000c2800000000280000000000000017],
pack [0x500018000000008000080002800080000280000020020000008]]); let marked := pack [0x800000000008025c000258400c8800035000005ab80000008000000000000000000000000018000000000000000000000040000000000000020000000004020002d5280000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000020000400000000000000000000000000000000000000000000000000000000000000000000000028,0x39550000000000000200010200014942d8]; Trim.mk 2272 [caps.take 5,caps.drop 5] (inflate 2272 1468 (pack [0x3b9ebf9fdfffb9ebf9fdfff6fbabceaf37fff7c001fffff7792947d2037bfffc443bf80eed77800fbf76f77dbf786eeffb7f87b9ffeaf125a171f5a107d275749caf20e1254116ad3f22218007fffff7e8000fffffbf20003dfffff92ec03fff7fff8007ffffffe3737c01fffffdf86ce7bd22c401fff7e41006ffff930007ffffffe1e01ffff7e607ffffe301effff9bac9b03fffff2dd57a7624accae400fff000fff00007fffffcaa00ffffe000fffffffe00003ffffffdbc1401fffee401ffdfe249ccacb900007ffffff8001fffffb6001fffffaf91554ef851000fffdfffe8c001fffffffc3b207ffffe6c0fffffc6d403ffffece6c07fffbe6b6a7ec0,0xf83fbfdd7fffff7fffffffc6aaf787feff75d7dd7e7efde7feb6ad27]) [ pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafffffffffcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffeffffffffffffffffffffffffffffffffffffffbffffffefef],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xfff56dfe0c3800e0f670e1f7ff56d7f8f9071930bc0670c2184ce70c2184ce7c0f47a00070ffff7fe7feffc000103ffb3fffefefd3ffc0041ffecf01f3fffeffb0709ffedcfc00ff81fff2dbffff80053fffe0003fff800037ff801ff01eb9dbfdb7dff002ffff00005ff2dbfffc001fff005f8f80fe0143171a2ff07f07ff8003f03f07fff8000fffc00069edfefe03f09a65fffc000ffc001f80fe077fdeefffe00027fff800033ff0007e03f813fd5bf7cff80f91878],
pack [0xffdffe07ffffffdf3b8f1dfff9ffe9ff7ffff7cf67efbf7feffb1bf7feffb1ffffffffffbffffffffffdfffffffffffffffffffffffffffb7fcff7ffffffdf37fffff7ff9fffffffffffdffebff67fffdffffffffffeffffdaafffffffeb4677f7fd7ecffffffdffffffeffe9ff7fffff4ffaf7ffffbfebcfdffffdffbffbcfffffff9ffffefffffde7ffffffef7dbffaff7fffde7ffffe7fff3fff3f9bffcffffffffffffefffffffdfffffffeffffffddcb7f7fe6e7e7],
pack [0xffffffe7ffffffffffcffffffffffdffffffffeffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xfffffff7f9ffff7ffd6ffffffffffdffffffffefffffeffffffffefffffffffffcfe7ffffffffffffdfdfffffff7fbfffffffffffffffffffffffb7f3ffffffffeffffffffffffffffffffffffffffffffffffffffffffffffefffffffffefffffffffffffffffffffffffffffffffffffffff7fffffffbfefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffefbf],
pack [0xde3659d384efff0fff5c1839e36e0534f8feffd3aeb7f967bffb7f967bff82c763bfff9a18c5c6da837fbffdffd36fe4ab55bdffe6f7f8604977feac0501304dffe281ec038ee37638ee376bdfeffc6038dc7741c771dd2d5071dc6eb5ffac386eebf7fe038ee3bba73e3760387745dfbff0d00e1ddffdefe2d0ee8ee8474777c38ee81c771dd063b1dd97039db6fdfefe8a063b1dd038776c0e1dded4276038dc77481c771ddcc0e1dd8038774c738e7b59ddf7fffaf],
pack [0xffffffeabfffffbbffdfffeffffffffbcffffbfffffddfbffffffdfbfffffffffbbddfff85863335bbef224cee6ae496c944a25abc091bfff5b7f6b3dfdaf74fd38365fff3ffffffff6ffbffcf7fdffbffffffffffffffffffbfffffffffdfffffffbffffdfffffffffffffffffffffffffffffffffffffffbffffffeddffffffebfffffffffffffffffffffdb7b7db6dfefffffffffffffffffffffffefff9ffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xb9056dffffffff6ffffffefe5256d7ff7fdfefffff7bbeffedf7fbeffedf7fdf77dbe399ff55aeab7d7d99ebdff5d24de4a251316fe4d6fffc93b95fffffffffffffef7f7fd55b56ded5b56df4adb7bff555aaddeaadab77fffaab6adbffffff6edbf5bbdfd55b56effaf56dfb6eddfaafdffffedbb77ffffefdfdbbfffffffffd7ffffaaadab77ffffffffeffffefffff7dfffffffffffffffffffffffbfbf555aaddfaaadab77fedbb77fb6eddff255b37feaefbfffdf],
pack [0xff72dbfefdff77fffffffffdcf2dbf7ffffb7fffffffffffffffffffffffffffffffffffffaf7f7fffff77dfffffefffdbdfefffffdffffffffffffffd7fdfddf7dfffffffacb72dbe0b72dbea5b8d7ff2cb65bbd65b96effff596e5b7fffffcddb7eb76bfacb72ddfe152dbf6ddbbf55b35fffdb76efffffffff377b77ddbdbbffdf77965b96ef5add6efff6dcef6dd77fffe5add6ef6ddbbfdb76efffffff2cb65bbf965b96effdb76eff6ddbbff9cb7effd59b5bffff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2272 71 (marked) [ pack [0x64fdbb39f1d7b48047],
pack [0x1f7ffffffefe6816fe],
pack [0x608c3b398011e0007e],
pack [0x1b0244c60f281fff81]]),(inflate 2272 71 (marked) [ pack [0x3019f8901],
pack [0x1f73c7ffffffffffff],
pack [0x771c60073ff8024c2],
pack [0x608c38000000000000]])] (inflate 2272 71 (marked) [ pack [0x7006400020],
pack [0x7006400038],
pack [0x0],
pack [0x0],
pack [0x18],
pack [0x120c380003001f8901],
pack [0x0],
pack [0x698244c67c2e407688],
pack [0x1f73c7ff8ff9bc96f7],
pack [0x7fffffff8ef9ab7fc6],
pack [0x64fdbb3981d1b7e947]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 806 74 (pack [0x3010088d00295959296000000000000800000000040100400800201c000b80820400010000000002000000500105001000000020001000000048002410100800000000000040000000100000002020100000000000202081000080002000010008004821]) [pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffe000000000],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x1fffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffe000000000],
pack [0x1fffffffff],
pack [0x3fff003ff9ffffff801],
pack [0x3fe0f03ff9ffff807ff],
pack [0x1800000600],
pack [0xf8000600000180],
pack [0x381fffc0061fc07ffff],
pack [0x7ffffc006003f7f87c],
pack [0x4000000080002],
pack [0xce40015838787e3],
pack [0x1c09c000000067800],
pack [0x2400000706040400010],
pack [0x13833026e0020000000],
pack [0x77aa53ddff1329f549],
pack [0x3ad552bbbfffef94fbf],
pack [0x1070008142004],
pack [0x3defffcff2afdfa9afe],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffe000000000],
pack [0x3ffffffffffffffffff],
pack [0x3ffffffffe000000000],
pack [0x1fffffffff],
pack [0x3fffffc001ffffffffe],
pack [0x37dffff805ffbffffff],
pack [0x7f2000000000],
pack [0x3ffffffffe000000000],
pack [0x3ffffffffffffffffff]]; compactArchive 11 806 [rows[0]?.getD 0,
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
rows[11]?.getD 0,
rows[12]?.getD 0,
rows[13]?.getD 0,
rows[14]?.getD 0,
0,
rows[15]?.getD 0,
rows[16]?.getD 0,
0,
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
pack [0x3806800000000000000000000000000000000000000000006003c00000000000000000002c00c28f00000000000000000000278013000000000000000000000000000f8000001f9c0ffffffff0001f9e60fffc7fffdff800c006003780],
pack [0x3800d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffff8003fffffffe00000000000000000000000000000000000000000000000000000],
pack [0x3000642201c8486296ffffffe000007fffffff803f880300400180000078001000000ffffc00001000000000020488fff000000000ffe000000400000080000000000060000000000007ff8000002000000000800000010000000000004000001000010],
pack [0x8e800039e034340002ffff801800007fffffffff807600c03fc040ffe0040000000000000300000ffc000000010066000000010000000000000000008060000000000000000000000100000000041800000000000004000000000002000000000000008],
pack [0x3ff797fd3551c0c8cd18d80007e17fff87ffc00007f3fe5f2bebc3d3c3c1e63f5cc03fff0000000000003fff13ff0120f000f8000ffff001ff001e3fcee7e1c0000000000000000000000000000000000ffffe0007ffc01100000380001803fe3ff8000c40],
pack [0x3ffe5ff978ede73733e717fff71ffffc78003ffffffff9bcd7d43fafb03fdffebffffffffffffffffffffffffffffff66fffe7fffffffffffffff9fffdffdffffffff80007fffffffffffe7fffffff7ff00001ffffffff6fffffffffffe7fffffffffffbff],
pack [0xe001001a20000000100000007fe3f80000000004070200000000000010000020000000000ffff000000080000811100007ff8000000000ffc0002000002000000000018000000000000007ff8000400000000000200008000000000000010000ffc004],
pack [0x3ffd37fea0e7fa2220840ffffffffffffffffffffffffd01803000607c002939989c3ffeffff8fffecffbffc03fc00599ffedfff7fffcffdfcff803f80ce3407ff8007fffd7fffff800019c0040078e10000000000001cac47fff87fff27f3f83ff0ff8302],
pack [0x3f802df3ffddddf7be00008fe801ff8000000000c02fffffffffffffffbc7e77fc001000070001f004003fc03ffaff0013800e000300203007fc07f31fbf8007ffffffaffc0007fffe7bffbffe7beffffffffffffe3f3bf00078000d80c07c00f007cff],
pack [0x38000000000000000000038000000000000000000000000000380000000000000000000000000000003803804000800000000700000006000300000003843f94fc8000],
pack [0x6000000000000000000000000000000000000000000000000000000000000000],
pack [0x10300431320080000003e00049060c0040e200f06703051c23a226240010605f6200702e0000f805280b800c0440fe8880007028e00080100e140041004081f0070078001983c007c000004047110023f8001c000e022bb88e00878000400402000c34800],
pack [0x388086248e1c0000040020000000188242091808c1430f000000000002200020000000001801004048000402000080000404b082418024088211154240010100e00e00780006030003c00d021009241000780038001c10000000000600920c229022210000],
pack [0x20005fc50000000000037e4b80000000000000000020000001b80000000000000780000000000000380007020000fe471de808000000200000000000000000000000000000000000000000700000000001c00000001c0000000000000],
pack [0x244e551000c1c000000001c32209545007e5ce026522a800010051013040865000d776f9d7e03c3e04e773f10e7b5006600000001d7e800000000000000884800000044788003afd623e1000000002490c47c4000000084065dbe6f5fa2000000000000008],
pack [0x7e069f8ce023dddd829602260000201210081001000f800000000000d102802010000c6071d403103068388703424b1107508080071139a080822012bb230201c01c0047601c0e20031c0c1d00408a040063800e803810010031801c44820110e691026e3],
pack [0x142d300a00e7200007528118e84481c810df84dff0fc05aa7c8d081c2008118002000030bcda936da0550260012800599f6a06ed104c0240600418702c1ffffedb6dbb336555a098198dbff7bf6ffffff331b3b6d6db40008000c04130218701c900083035],
pack [0xbfc8ffffdd89ffff8ad5a95efffaffff8bf80bff2fd7afffffffffffffffdffffeeedaf6ab7fadbffbbed5ff886fff44edffddfebabfd7fdfbfe7eff3f0083db7db72aad2ab5757d76b402f6ade80027aad696dadb6bffffbb6bdaeafdf7eff04efbfcfff],
pack [0x3bfffafdfffffffffffffe6f9fffff3fff727b710f9fd7ffffffffffdffffffffffddb5f016f6586df08dcbfffdffffff1bdfb36f69770bbbf637f9fdffff7cb6eb6edddbffecd2eacd6ffd8f5b37ffd95dadedb7b6dffffff6d7f9a5dfef9fef3ff477fff],
0,
rows[32]?.getD 0,
0,
0,
0,
0,
rows[33]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[34]?.getD 0,
0,
0,
0,
0,
0,
rows[35]?.getD 0,
0,
0,
0,
rows[36]?.getD 0,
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
rows[39]?.getD 0,
rows[40]?.getD 0,
0,
0,
0,
pack [0x3ffc0fff73c01ffffffff0000000000000000000000000ffbff7fffffffffcfffdfffffffffffffffdffffffbffffbf00fffffffffffffffffffffffffefffe7ffffffffffffffffffffffffffffffffcfffffffffffffff7fffffffffffffffffffffffde],
pack [0x3f000003fe00000000fffffffffffffffffffffffff0000000000000003000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
0,
0,
0,
pack [0x3e03ff87513fb5ddde295fff8eddff1b77f03ff0078fc7fbbfb73b7f7f39bbf7f5fffffdfffe6fff9dff7ffbbbfafb0ddff9bffcffff3ff3fbfe77ff7bafbfb7fe7fe7fff7fffffe7fffddffe7fe7efbeffff9ffefffbbfb7ffff7fffcffeff7bfcffe6ede],
pack [0x1ec00788ec0080000002000600000c0000f800ff07038004008000000000400020000020001000042008000400404f00004000200000008000100000010000800000000000000000000000010010000100000000000000080000800000000000020010021],
0,
0,
0,
pack [0x3ffc1fff73c59ffffffffffffffffffffffffffffffbff7e0fc3bc9ff3bdc1bffdffffffffffcfffffffbffff7fdefa22fffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffffffbfffffffffffffffbf7fffffffffffffffffffffffc0],
pack [0x1e3e0788e3a680000002000600000c0000f800ff0743881f03c03600c003e4002000002000120004000c000080610fdd004000200000008000100000018000000000000000000000000000010010040000000000000004080000800000000000020010020],
pack [0x3e1fff87fdfff7ffffffdfff9fffff3ffff07ff00f8fc7ffffffbfffffbdfffffffffffdfffeefffbfff7ffffffbff5ffffbfffdfffffff7fffeffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffff7ffffffffffffdffeffe0],
pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffbfffffbdffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0],
pack [0x3e100f87710417ffffffdfff9fffff3ffff07ff00f8bc77e0fc3bc9fc3bdc03ffdfffffdfffecfffbfff3ffff7f9ef022ffbfffdfffffff7fffeffffffe7ffffffffffffffffffffffffffffeffeffbfffffffffffffffbf7ffff7ffffffffffffdffeffc0],
pack [0x3e1fff87fdfff7ffffffdfff9fffff3ffff07ff00f8fc7fffffffffffffffffffffffffdfffeffffbfff7ffffffbff5ffffbfffdfffffff7fffeffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffff7ffffffffffffdffeffff],
pack [0xa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x3e1fff87fdfff7ffffffdfff9fffff3ffff07ff00f8fc7fffffffffffffffffffffffffdfffeffffbfff7ffffffbff5ffffbfffdfffffff7fffeffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffff7ffffffffffffdffeffff],
pack [0x3e1fff87fdfff7ffffffdfff9fffff3ffff07ff00f8fc7fffffffffffffffffffffffffdfffeffffbfff7ffffffbfffffffbfffdfffffff7fffeffffffffffffffffffffffffffffffffffffeffefffffffffffffffffffffffff7ffffffffffffdffeffff],
pack [0x3e100f87710417ffffffdfff9fffff3ffff07ff00f8bc77e0fc3bc9fc3ffc03ffdfffffdfffecfffbfff3ffff7f9ef022ffbfffdfffffff7fffeffffffe7ffffffffffffffffffffffffffffeffeffbfffffffffffffffbf7ffff7ffffffffffffdffeffd7],
pack [0x3fe007f800000000000007fff0007fe007fffffffff3f800000000000000000000003ffeffff8fffe0ffbffc03fc00000ffe07ff0fffcffdfcff803f80000007fffffffff87fffffffffe03ffbff80000ffffffff7ffc00000fff87fff07f3f83ff0ff8000],
pack [0x40000042000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f],
0,
0,
pack [0x3e0fff87ddffb5ddde294fff8eddff1b77f03ff0078fc7fbffbf3b7f7f39b9f7f7fffffdfffe6fff9fff7ffbfbfafffddff9bffcffff3ff3fbfe77ff7bbfbfaffe7fe7fff7fffffe7fffddffe7fe7efbdffff9ffefffbbfbfffff7fffcffeff7bfcffe6ee0],
pack [0x3fefffffdfffbdddde296fffeeddffdb77ffbffff7fffffbffbf3b7f7f39b9f7f7ffffffffff6fffdffffffbfbfefffddffdbffeffff3ffbfbff77ff7bbfbfaffe7fe7fff7fffffe7fffddfff7ff7efbdffff9ffefffbbfbfffffffffcffeff7bfefff6ee0],
pack [0x3fefffffdfffbdddde296fffeeddffdb77ffbffff7fffffbffbf3b7f7f39b9f7f7ffffffffff6fffdffffffbfbfefffddffdbffeffff3ffbfbff77ff7bbfbfaffe7fe7fff7fffffe7fffddfff7ff7efbdffff9ffefffbbfbfffffffffcffeff7bfefff6ee0],
pack [0x3fefffffdfffbdddde296fffeeddffdb77ffbffff7fffffbffbf3b7f7f39b9f7f7ffffffffff6fffdffffffbfbfefffddffdbffeffff3ffbfbff77ff7bbfbfaffe7fe7fff7fffffe7fffddfff7ff7efbdffff9ffefffbbfbfffffffffcffeff7bfefff6ee0],
pack [0x3fefffffdfffbdddde296fffeeddffdb77ffbffff7fffffbffbf3b7f7f39b9f7f7ffffffffff6fffdffffffbfbfefffddffdbffeffff3ffbfbff77ff7bbfbfaffe7fe7fff7fffffe7fffddfff7ff7efbdffff9ffefffbbfbfffffffffcffeff7bfefff6ee0],
pack [0x1000002000422221d690001122002488004000080000040040c48080c6460808000000000090002000000404010002200240010000c00404008800844040500180180008000001800022000800810420000600100044040000000003001008401000911f],
rows[41]?.getD 0,
0,
0,
0,
0,
0,
rows[42]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 64 66) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x911ac5b16e451ec2d85b1562b4e538e5538e539555510462892244cb594261d98c6cc12b10dd458f68081962cd27da767ba5bef2e5f62dd458f62ed379a66c5b16d161f77a3be37eca9edb5cee37ba8b1e772762dd458f3b939ca0469830559048562d8baba8a68eecb03342aeca4c6415982560ab16c5b45879d8852c31ad0242db88670b76554642f68b8bda048564aa68829662210c98422da5b0b616624ee4db0baf4d10a4d0f6dc43385c85d8b276e219c2f68b8bda0485b710ce173126624d85b0b617569a2149a1a9d88a58ce81762c99d88a58ced04243661231881676229633bb8bcf69c352bb8d597469a1aed386a55bd709e3a3544448303060c1,0xcf45476c8110a764db2dd458ed130fb6d73b8deec59d85b6b098d75163da261bdb6b9dc6f6cab16ea2c7b25661a2998a4a693345b18e764e6da9bad34f9ee9bdce7d886d2eea2c7ba8b1e693b45c5d696da261b68b0fb737bbd1df1bf77a3be37eca50fb6d73b8de644a68a132924a9c61354a5585590485641216d35b44c375a89877646b65819a156cb03342aeca4c6415b6c516b69ada261bad44c3b31253b10a58634ec452c66b0ab4090ad0242dc9adb88670b6dc43385bb2aa32174d14295d458ed161f6dae771bde5db9b7d3e7b0b7ce8dc75f4f9ede52d96ee3565d1a686bb712d2d7ce8dc74712912c43316c96d4b621ba8b1ed01032c2d85bda225,0x2f69bad44c3bd953b29439a2d8c73b273dd37b9cf9ee9bdce7d886d2eea2c7ba8b1f68b8bd5d46e3b68986da2c3edcdeef477c6fdde8ef8dfb29439a9335266a4cd49f7a261dd6a261d9aaa6aa9a79da9ad9cf651c976a3a5ef4decd52e692fb752ee57b2cd27da767ba5bef2e5f621ba8b1ecbb4de699b16c5b4587dde8ef8dfb2943edb5cee379a4cd2d99d3d99cdb5375a69f3dd37b9cfb10da5dd458f75163ed36696cce9699b68986da2c3d3699eef477c6fdde8ef8dfdb6b9dc6f72d8b621d94a1dca2a3cee4e624da59a2d8c7349b4b617726ecd10c682e624eb310a306885d8b26624da5da2e2f69b31266a88a2a29cc49b0b6171a884286902ec593,0x37ba8b1e7727716c2da5d91b3226d2ead15069a455b2c0cd0ac85d8d23b2c0cd0ace50234c182ac8242b16c5b4587d96066855d9498c82b641216d1717991332267184d5296c2d92da5d5a2a0d348aa805d8d2338c26a94bb2c0cd0ad34414b3110864c2116ea2c79dc9d90485b45c5ec1562d8baba8a68ecec429618d681216dc43385bb2aa3217304ac9538c26a94b682121b30918c40b77179ed386a55bd709e3bb8db6b8f386f6d6131a64c4ac2cec9b65ba8b1da261f6dae771bdd8b3b4e1a9574ab16ea2c7ba8b1ed130dedb5cee37b45662a899a24a6933499a2d8c762d8b621da6ed3768b8bf7a261deca9d94a1cd2668b631cd26c5b10d8bb4dda2e,0xa8a3b364d34d4a5700a01c88c9b10d8a6ea2c7b16c824362d98c6d8081534cf34ccf74b7de5cbeea2c7b169a679a66c5b16d161f77a3be37f6dae771bdd458f6a28ed3514a53292a69a94a9a3652b0102d8903621b14dd458f70140d8b68121b166c66d80816c481ba8b1ed451da68d94ac040a9a2a5298c953514a54d152967746b3b93578ead8103b1206d1477a2cec040ec481b4123716c2da59a4cd16c63d91b322765819a15f6281a605485d8d233226c43b2943b16ea2c79dc9cc89991338c26a94b616d2ed3768b8bb25e6283622a805d8d233226c8242c6a2a3b62cd27da767ba5bef2e5f62dd458f62ed379a66c5b16d161f77a3be37eca9edb5cee,0x3db365b2c4ac62e12118bd645758c24c6c8a3dd8b3cdb9947828f645090db8e1a95382a229116cd53a5222e0a3dace96da451e6dcca3ce9368b6cec5bb59daceb6c6a34d8fadb1a8d363d85ba8b1da2c3edb5cee37bcbb736fa7cf6f296cb5f4f9ede52d96be746e3bb8db6b8f386f79a363a31491592d88662da4b621ba8b1ed01032c5b10dd458f68081962d8b7228f616c2de9915a26b0b616c558ad538e3954e394e55554811912489132d950987363366095cb72de5b16d2f666906693b4db4b3499a2d8c7b736764eef477c6fcdb4deb33ec7eceb99d9362c19a4ed36764cec99ee9bdce7b4b62d8b69769bb45c5db2f3b51b51fd27eceb99d9375163d,0xcca3d9142436e386a54e0a88a445b354e9488bba5b4b7717399499d934d9a95eacb2e72a328f6d4f37356d66ea79ec8a3b0b696c8a39d26764cec99ea9bd9cf382a2291176da25adb7356d66d2cf54dece7b1672a328f3794b53ce0a88a445da2da58c5f0d4731a555ed2ce54651ed4f362d9147616582a4b62cc495d4f3d36b29cd576eccf322631718b18b8868918bac54acb05496e4b312531256b12d2d6c41a164dc58956a94b669627556529718b8868918bb6ec96d62a55725ba9e7a6d6539aaedd99e2ccf6b12d2d6c41a164dc58956a94b6696275565297753cf691479aaedd99f5b536cf6dd92da6d6533716255aa52e5624955ace96da451f6dcde,0x9bee73f1e2aa3128f3fb69bee73f3d576f667c78aa8c4a3f1e2aa3128f9fdb4df739f7aaedeccf3fb69bee73f1e2aa3128f3fb69bee73f3d576f667c78aa8c4a3f1e2aa3128fb94547d7746aa398e8afd6eacb9ca715f7aaedeccf9eabb7b33cfbbf6d3b7b9e7ef55dbd99f9eeeb39ef55dbd99f3d576f6679f73eda36771cedeabb7b33f3cdd672b9db766d33b96e228d62d8b621b228ed2cc936451ec2d81029888421dbb55331256d4f72f644c3cd576eccf753cf4daca7355dbb33dac4b4b4b4481830553716255aa52d9a589d5594a5d8865624955a5a6cd4af56597621b228f64b49dee2f3ce54651e6e6dcca3cb223174b6a53db7378f6451eec59e6d,0xba5ba5b955f5b355376a6d1b4fec59fdb4df739fcfee678cf37f667db79eabb7b33d6256c53699de773224764b64b6299becdca55b5965ae969d79d4b7dd72e5f74b8d6d536ab33f9fdccf19e6faa3edbba8b1ed625a5b18919c9271d02a514510516cf9b4eafacb2e58ac973924ce4935962b25d6256c537166448e78c495d54a93b424564b629d644c7ad498ed2cf64d9fdb4df739f7aaedeccf3fb6],
pack [0xcccbb7edf9aeebabf57edddbb04c9049c90499247015a6e3a9ea768e2dab3ccce72795eedff3aef5c6cbb1dbfbbef77fd6d35b6ddb5dbf3aef5dbfbbef77fb7edfbbfffcdd5dbdd7bbffaeed75dde75debcabdcbf3aef5e55ef5b4d6db76d73aef5dbf6f391db6fcf9babb7bafaeed75ddf2bdcaeedfb7eeffff7dcfbf7fbbb2f6f7dcefdf7df7cef7fddffff765edceebccaaf7c6e3acbcdaef37e6fcdfd77faefe6f3a6db9a6ddd7bee77efdedf5b7fdf73bf7fddffff765edefb9dfbfebbfd77f37e6fcde74db734dbbaf7dcf7efef77d6dff7dcf7effb166d77c72b3ddb7df73dfbfe6ddb7c497cebe272da52c9ce7892f9d758d9ad5b630d6cefbfdfbf7,0x7aef7e7ad95dbcd7f5bf3aef7bbbffebbb5d77796f7f37ec59b5dcebbd7777fbf5ddaebbbcaee5f9d77ae777cbb77f5d7bddfeefffffcd7bcab5739e7af575777bd76ffabb9d77ae75debddfeeffff5dcf777fbddfffeabde6eaedeebcdd5dbdd7befffebbb5d777cd7bcab5739e7af575777bd75773aef5cebbd7bbdeeeff671ddfe7d57bcdd5dbdd79babb7bafaeed75ddbcd557bddef777fb38eeff3ebbdefb9f7eff7bee7bf7ee6eeecbdbbb2f6f5def7dcefdf7bee77efbefbe77bf79b6af73aef7bbfffd776baeef57f55fcebbde6fd674d7573aef78b6acf2f89cb694b2739e2aace5d674d756daa5b3b7fedf95f8afdbfe75deb8d9763abf57e55514,0xffddf38eeff3f77fefbfff77ffffe6bdeaeaeef7af575777bd76ffabb9d77ae75debddfff9c8efff3dddfef77fffaaf79babb7baf37576f75efbfff5dfebbfd77faefbd777f99c777f9f3b73ceebef7dcf7efdd6caeddd97b7aef7adb9d6ebdefb9dfbeebfbbef77fd6d35b6ddb5dbfe75debafeefbddfedfb7eeffff37576f75efbfffaeed75ddf77fbbfffdeb5f7956ae73cf5eaeaeef7aedff5773aef5cebbd7bbfddfffef5df3dddfef77ffdef5f79babb7baf37576f75f5ddaebbbcbf6fdbff7dfff2d73d7957bd77f77f77ffffeefe6fcdfd77fadb9d6ebfd77cebb9abdeaedf5b7fd77f77f77fffddfebbfcedcf3baffaefe6fcde76dcd6ee9eefadbf,0xdde75debcabdd5fabf77f55fe6bfbbce955aeda7d5e6eaedeeef5f6dafe6eaedeefada6b6dbb6b9d77aedfb7eeffff37576f75f5ddaebbbcebbd7bbffff35fe6bfd5d5ddef7abf5bf779d2ab5db4faadb5f6dafeaeaeef7be6eaedeede6557be371d65e6d779d77af2af73aef5eeffff95ddbf6f391db6fcfbee7dfbfddd97b7bee77efbefbe77bfeb7b9ddeaeaeef7bd8b36bbe3959eedbcdbb6f892f9d758d9ad5be371dd9756bbd8b36bbd197babf9afeb7e75def777ffd776baeef2defe24be75d2eedf9d77ae75debbbbfdfaeed75dded77cebd7f757bddfeeff77ffffdbf6fdbff77fbbfddfffbd777f9fbbff7dfffbbfddfffffbbfb7edff6feeff77f,0x1dff3ed7de4b2bdd69b6d933afedff6df9d77aedf9d77bdbcce72735dd5eefdeeffada6b6dbb6b9d77aedef77ef77fb7edfbbfffcdd5dbdd7d776baeef3aef5c77fcded9abde65ebc9657af32d5ee6bbaf5bbbdbfedbf3aef5dd97bf2fdd97be5f373a76cbb7b4bbe75deb8eff9bccb57bb65daf36d5ef5af5ed9abd79b6af7fd57bfebbdd2e6f6bbbeb777bbdfd32afb65dfb4bbed977d5fabf77f77fbbfffff55fe6bfcdd5dbddbcad5e6ed6f5f6dafe6bfb7fefbffedf9d77af2af79aff35feaeaeef7bd5fbbfbbfddfffeb7bcad7f3eadb5f6dafe6bf9d77a9c77bf3dbfbbef77fd6d35b6ddb5dbf3aef5dbfbbef77fb7edfbbfffcdd5dbdd7bbffaeed75,0xedead5f7b6fd7bd5755ef9d55e72974b7b5dd76deffb5bfbdef7bcaa2ce4ea4be75eb5d56faf2f9c92df5e7bded62b55f1efffdadfdefbdfdaf5aa957edff6fce4e77149e73939dc5279f57e75def77fffaeed75ddeafeabf9d77bc5b567973aef78b6acf2eb3a6babe371dd9756bbd4d35ab69a5b74bf6ffdbf12fdbfe75deb86bba3b7edff3aef5c35dd1dbf6fcd775cdf9bf3568cd9ae6fcdf9772ecc90492724924499c06d9db537ad9e3ace9aeb9b9d3d6f76fdbf57edfabdbbddffddfeefeefeeff77ffffeabfcd7f9babb7bb795abceeeb7afb6d7f35fdbf7f77fbbfcd7f9aff575777bdeafdbf6fddfddfeeffff5bde56bf9f56dafb6d7f35fcebbd7,0xdfdef2a8b393a92f9d7ad755bebcbe724b7d79ed7eafddbeff7aff75f38f75ba7bef7ddd7f7bffbbffeeefdf9d777b5ddeafddfbdfff7bfdd7fbaff3757b77beb5d56faf3fff5cbfffeeefdfbbf9babdbbdedfddd7f7bff7bf9efad755bebcf6bf77af79ababe5dfe77bbfbbafef7fbbfdbf6bbbd5ef2595fdbf92f73aeede36affaeb5fbbbefbebde5ef5ef295d55effab2fde4b2bfaafe4bde4bdc6aace5c6ebef47893553667397ccd52536ce735ef295d55efaca955fd597dd57e75ddbc6d5ff5d6bf777bbbbc6aace5c6ebef47893553667397ccd52536ce73cebbbc7bfff5d6bf77672eb6bb5952abbc6d5fe24d54d99ce6b14aac562b55f1efffdadfd,0x57bbdea754ed7b4fbe75f57bbdebe6eb5eddd9d53b5ed3ea754ed7b4faf3afabddef7cdd6bdbbbe75f57bbdea754ed7b4fbe75f57bbdebe6eb5eddd9d53b5ed3ea754ed7b4fae5ae7afc6d4ed5eacf3afcb3adaf36e77cdd6bdbbbf375af6eefaecebe97aeebd79bad7b777f74d6bf79bad7b777e6eb5edddf5d9d7d2f5dd7af375af6eefee9ad7eff776dfaade5f95265dbf6fdbfed777abfb5fdaeebabf6bbaf35575cffeb6fe4bddba6edbdeffffaeb5fbbbcebbb78dabfebad7eeef1aab395e6dd5e7775e24d54d99ce5f335494db39cf6feb14aac7779c7badd3df7bdbfed775deffff3b76dfbbafef7ffdadfdedef77ff383d4ff6b7f7bdaeebb6f7fda,0xef7ef7926751aa76af6369da7abb7f3afabddef77aabaef5ddd7fffb6ff375af6eefdb7fb7fddff36fed7bbd6fd6fdbff1aa76d4d9cf3cbbdef4777a6b56eddb5def386aeae8eeeef5575debbbafbfdb7e75deb8d559ca75d7f14be74a4e99adb49f2faf7b6df7bef6f53abde297f8a5e7bd4eaf7db7fb7fd5fdaf77d3aa494b3669e9735d6fdbf9deeffbbddffbbfad7ff3afabddef7cdd6bdbbbe75f],
pack [0x40422088210a2220440881102dbb6db636db6ed98da6089552149868200904440106108889420a1135966f10631346130481512049110420a1110631306022088232a53090548444118a028954448414230a1110420a118508c1205448124420a1110441c6d95b1b6120a9088a02895444c211181882208ca94c2b96d49562658dc539ba32d0999bccb1951244cb1b1c1d17214d0a6929b6c664608c11831e263c48c1c4b6735b63ae29cdd1971b431e314e6e8cb1951244cb1b8a7374658f131e24608c1183896ce6b6c75c339db19b4ad0c78c339db19a354dcec0b6a738730ce76c668494950486c628012021248422090d8c44a9364d7832c31c92593264,0x84cb8da332e370c2450420a1232d2a80a25511214b34608d5373b08284465a5540512a889181882105088e0c170e0838071898c650ab0c2312c165a298c1416308c444a202105088414231898ca894983465a55195298a118482a42230905484440cb2a80a2551130c2312c165a298c1416308c440420a110828463128cb4abcd9695b1423090548446120a9088a02895444d1790a7189465a55e6cb4ad8f138572da92ae19ced8cd8c18996362658dc789c539ba32e29cdd19684ccde65827810c20a1232a550144aa22440c509082848c11141b0cc20a120802410a00480849210882024211141b0cd1060462258823022811128414226b2cde20440804010,0x4b189e6cb4ad4231032cac63285586118282c6118c1416308c444a2021050884142319512e36c946d196954654a62846120a9088c24152111032cac7898f131e263c4d265a56f365a56c5ce7771cdc339db19b19971b132c6e3c4e36737b1cb8a737465806313461304815120491112841422018c4c180882208ca94c24152111032caa02895444c626333136830462582cb45318282c6118889440420a1108284631319989b4984d196954654a60c006120a9088c2415211140512a8891044111281965430544614231e2460c6328558c48c11831e2636737b1cb1e278d737d35f1b431e31e2460c6544b1898f131739ddc7363c48c11838739af1de95a18f1,0x448414230a1110220460c509861230712660d6c8c98482a422611428a18482a42260902a24092210508882208ca94c2415211140512a88908284632a24c309861305058c23220450460e24cc1ad9192411428a18282c61198482a42268b90a6853494db633210508c284420a118ca89230310441c6d95b1b615cb6a4ab132c6e29cdd19684ccde658e263838282c61191aa6e7605b539c3909292a090d8c44a9364d685145135d1891aa6e77198262061848a084142465a550144aa224296682436311008821050884142232d2aa028954448c0406180860031898c4c63285510441112c62631319512d265a56a11881965631318ca156312208894418c4c654,0xd966d8c26893051041104fcd04889444a105088821050910440104214468c268c260902a24092210508883060306022088232a530905484450144aa22420a113659b60e20418608d1260a345cc298428881289112889420a110b2a5441132c6883908945966c19668414226cb36d1730a62cb3704f021c784e0e2041827810c31c2618f1310a2442890251232cd1659a2cb3419668f2ed10220460c62631942ac509861309054844d0c854a24611428a18612225032ca88210508c2846184c3098282c6119102306313195128a0c0b06c462411428a1861210508e365c6d10631346130481512049110420a1110631306022088232a53090548444118a028954,0x668c429a2426a49a20a92e18238305912214446966815350c8a1908024208a436310a0806503081490ca0622866132084d4b340a9a86638918183302100880470b5aa6b69dc2d6a9ada7440841424654aa028954448818a12105090401208420a12080241088a0d86685145135d1891286c6603000c40444b10410111284142264289a20889420a1132144d10441085111823041242a4498c118220c41bb6fbed8dbedbb6e3eb3266ad85665e2283619c844b1c4c4110440882206c4988b1898c48c18c4c6328558a130c26120a9089a250b1626308a1450c3091064c6263130c26184c1416308c881104411831898ca89450605836231208a1450c309082844,0x9a8642009082290d8c428201940c2052432818880881192c68500c709a2c2133608621886a1925091284c7020851221448811822966c7131c26384c3216b1190a0806503124a04249284c702306190b588c8821886a191350226428201940c460460d491d10a8a81892304310d43250911044289103448829006104410a278b21ca04a5b8990a03524a81a9252880a92a010268910522018411841102024213643633609101326118508412132c231a9252880a92c1300850081110082144f164394094b7133389902024213643633609101326118508412132c23104289352cd4094b71338442b09826010f16439824404c984630980426132084d4b340a9a8,0x1698463859306d91982441698462844a5ac4ce164c1b6463859306d918c1220b4c2320894b589982441698463859306d91982441698462844a5ac4ce164c1b6463859306d918860a8890aa93054551489124b12a4a2920894b589942252d626626248836e618cc11296b132c39520cc11296b132844a5ac4cc4c49106dcc31982252d6265872a41994562c200080200001104411128851220420110a22204428882012044902218411010420914a4aa04a5b89904289e2c87281296e26408090868708549111824404c984614210484cb08c444b098042460d161099b04311128851114dcb4325254310d432240a9a8668a5925a4b82902a6a1910a2234b340a,0x8e08e0ef9a8acc982cd5b22c99220c1220b4c233089912024446c4db2d42252d6265121223508942250850914114111ac0821004c8c10c2383c2a4102a32204911c1e2b242dd626611322404888cc6d9684142204048438688c101384c93220cd9230a082249a608634648518202608084d192145121223510210a130200080800208851114111ae14b4d41969a3062c24c1220b4c2320894b58998244],
pack [0xbbb6008022c19610420803007ff7ffff7ffff7ffefbbcf3effbfef78dfc4f37bdedc28180445c1cb32010d00400380221b66a6dbb6b0045c1cb004003c032008020052616e2373ac00481d708b3a8b839615030045c1cb0a8186d9a9b6edac5c1cb00401e7c06dc3c2dc46e7581d708b3a85030408020080149854082a6a21806082c0058c406600232002ccc300c1000e19d1841196d0413194008010020004000801e6db806db83416002c64c1000120b001632002ccc300c105800b190002000400801003cdb700db70684c004c62a44000484c004c620a8020510940470a130013188b03491b603160dedfd8d373da36c062c35601a220cd202811102040,0xe600e1e1c038212042045c1ca00692075c22cea280840082a008117072c00d2703ae116750408022e0e580050011cc4622001008ab5212061d788e79e586b88ce72c0221062e0e58b8396001001664c03c00d270029305030b711b9d616e2373ac10092075c22cea12061d788e79e586b88ce72c20c5c1cb17072c003801a4f8c0349e0a0616e2373ac2dc46e7581d708b3ae18e8c2001c00d27c601a4f00010a81054d442600263080086018218060800082c0058c416002c6203300119e38f1c45c1ca005240eb8459d4208281170728010eb80e245c1ca37f13cd837b7f634dcf68df139b0eb80e260f988a0110020821410088b839664021a104208fbe6b,0x32001c601a4f00090402480455a909030d7119ce586b88ce72c0221062e0e58b8396002ccf3e02b0f00349c00a4c140c2dc46e7585b88dceb04024800100020004000e300d27e300d278670019c7084c004c610e01c10c030400041b800dc7105800b1880400380221b66a6dbb6b0088b839601000f00c802008014985b88dceb0402481d708b3a8004004cc70c88c3af11cf3cb0d7119ce5804420c5c1cb17072c0020026638c08f00349c00a4f838cc2dc46e7585b88dceb03ae11675004010088201245e0f2c2a0600040080455a900080100200041b800dc720007068046889c100012000400800b32001000219c00671c4000801003c1c031c0b4880009,0x3a8b8396150308210400828109020079bbbc1b7e2f0b711b9d5cb010590b711b9d436cd4db76d62e0e5802008014985b88dceb03ae1167517072c00599848109021ae2339ca10420400f3777836fc5fb6b010590d7119ce50b711b9d70ce8c208cb682098ca2e0e58540c5c1cb00166608100401e7c06dc3c2a04153510c030416002c620330011900020010d7119ce50540102884a0238516069236c062c35601a2208ebae082c750540102066021042408408b839400d240eb8459d450108db018b0c18022e0e58b83960069381d708b3a820d1107cc1e2600100080455a9004010088004002002cce300d27800482012400201156a400200804401000800b,0xc010f02070fcc631b26daeee0080440222e0e58022e0e5007bdedc5832f0047004436cd4db76d62e0e5803c033c032008020052616e2373ac0eb8459d45c1cb30043f83fc730981e1f98c78672308b0658206500880445c1cb140524010c0308026e74c2010400108b839660087e19c8c210083c71e388040783fc73e38f1c520202900010c1943065040ca00210804210084001080001082104008004022ad48281090216e2373ae17623d9adcb010590902011040248022e0e58540c24084810d7119ce5082004002002cc840f15e03f17b6b0105909022e0e5f30070f00400380221b66a6dbb6b0045c1cb004003c032008020052616e2373ac00481d708b,0x1707a31c1847d70fd8f5cf0e33c5e0fca1832c1010a0a02e2c5c517d939b85b018b85f7e12f8da236c25f1b171799d8e4c80850501714001041e1de3900480278dad40db41e36b5036d04208b839400a481d708b3a84105022e0e51bf89e6c5c1ca37f13cd875c071208ebae082c750d603138cf8c43040220046c10088b83966b065e0080445c1cb35832f00401160cb0020046db11b3480100200400f7fdf7fdff7fdff7b6dc38df6efbb9a1d701c5373a60004010042080210777005200100080100080455a9050212042dc46e75c3ac479996e58082c848100408004002120424086b88ce72841004010020010016642078af01f8bdb58082c848117072c,0x17145f64e6e16c062e17df84be3688db097c686084106030c2c48081c33d8c59e79b07605c526e5920300f2360ca183284100210108002020404084d884ce585f7e12f8d24df364920300f200426c4267280307605c592aedf9617df84be3410400fae27ec47f767ea0060ec0b8a6e59004306508387f6311042c0c6c1960cd1081b4206658513eb8f41f5c7ff78f5cc3ec470fec621c10b030b031df139b31b018bc36ef8c99ce6c13bed8c939cdf5c7ff78f5cf1df8e61f6230e08d832c19a21036840cca06651df139b31b018bc36ef8c99ce6c13bed8c939cd1b06532021036840ccbc7b0de5e3bf1cc19a210dbbe326739bccfc73f99d8e4c808505017,0x8867397c2fde06fc50dbb886739609b421332f0bf781bf17c2fde06fc586ddc4339ca1368426650dbb8867397c2fde06fc50dbb886739609b421332f0bf781bf17c2fde06fc58bc1e5e1d7fde23fbcf5a1cf5e11fd9ea13684266504da10999419db770819c72426d084ccb047ad10426d084cca09b421332833b6ee10338e484da10999608f5a20900813231a8823e5db00401008860ca1061890c1961043065c5f89f34904190b031ec9db5081a481b4206651b06583344206d08199477c4e6f09f623eceb0dbbe326739b04efb6324e734023ccfc73c00e19ec62cf3cd008860cb0802444c0d260ec0b8b250501717040e99c6c63141405c50c1960808505,0x800800fddcdf77ef11bedfb7e5e0086ddc4339cae5f6fddfbbad33149104da1099960c220011044411860e5081081000877defe3273cf3600307dbecd4eddbb6b001c3ddb1179995cbedfbbf775b70a488b83963be2737c30c86f03c37fdffc26ff8d833dd8619e79b83f4630de043781ce0fd18e0c220010830c1ca1dfcf6f7efde860cb081000f081a1600342004120486ddc4339ca1368426650dbb]]; let ends := pivots (width 17640) 15 baseCode; let startsPilot := (width 17640) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 17640 startsPilot (fun x => ([ pack [0x3fffffffffffe3fcbf7f7fffffffffffffffffffffffffffffffffffffffffa81e5ef7f7fffffffffebe9ebf107f7d70f3a90a74bff7d02031025acffdf17347ffffffffffffffffffffff47fc7fbaeb7fffff6789ffebf35dc7c2f1f0b1c57bfffbfffedf],
pack [0x3cfff7fffffffcbbffebffffff49fedd27efffefff77bda9fd3d5177fc43bffffbfffff7ffffbfffedbffffffffffffffffeffff7fffffffffffbfffcedfcffc93493223c7fff8f8592d1fbffbffff5ff55b9e9f7f4dfffdffffdffffffffffeffffffb57f],
pack [0x40cf01551f7e0989f0021ffe2099bb7f9919e10f1cd4f0381301127ffffd87a099ffef41995a46fac3f47ff8fbbdbf7765ef0fd75ffe77eff1ea5fbafebf7f8ff8ff87ff867cb7f83e7ff23bb8eeffdf07bfe3fff1ffd4457dfd3d7ffb3f7bf1bff3cb7c8],
pack [0x3f771ddb6061fffff8f7900001b6656dbdf6e7f72ebef85613d6ffeb81dfff85f6400003660a5b90970133e1f0086fa999210704a05c0ae060e658387d34383a00500382079820b87c19004c447250a27b8501c000a022bba0000c017001cb01ed80ce7ab7],
pack [0xbe8683b40a63dddd8212a0ba8bf81b7f89b891b40dd5ff7fffeffacbffc5857e5b54ef0856845261787e141eff4c2df0c7ff78fd45c2fffcefffd783f2ebcbb6eb6edde3fe00f2fa6d2e0f8679245b48aa561f9ffb2340ea7fbdddf5f6e7e85c084047ba0],
pack [0x1bb9eaeedf9e1ffffffffe3cddf60ba7fadbb1fd92d957ffeeebeed8fffe602fff6889076e1fdbd1fb19bfeef18cafa99df73fbbeaa97fdfeffdefb7fff77b7fdd7bd7bc779ff5d2fdf9e9dfddfdfdb6ffbe3bfcf4ffd7bfba241d2aa5dfbb7f7f7ffbfff7],
pack [0x3c171782ae6de22220dec5d017f6744c066444c62d22a05c13d7fffbc001afd004b77ff090e2200845b478117f63745ee288c8421f06902110031a4c00088c8522a42c4388601e0d130e16b02201024b0441c4030b4008424dffc2fc1a6c44c0c08005000b],
pack [0x23c2efe7ff1a07dfd8b59fe77e49fe5b672c7a28df26a2a87d0d11150220967ffbeff107fbfdffff7eaacc1f0ed7d0066ff7fffbeba3fd9f9ff9ef87ded17347fdfffffcffab5747e6f2e058659205b48efe7f79f1ffdffdfb381fae8fde38fe767ff3fd7c],
pack [0x3410001020001c040739de0a11b641209e4049400d028702000000080220002878111b56856a452692be9ebe0008800001a9023496d740803140651782cfc7c36eb6cddd3fd4afafaed6ffffdffdff5d855a9e9e764dd41d046d5a5b5d36b17a3b7c404740],
pack [0x3e00f6c0008036367c601f5e6093ed241bfb6bff2f9785402c2ee8021de401785aaa4a07a959ad96801214003f400000e56f5cb4928af5fcebd80e0312688a491491221c01ff0d0592d0f279a6dba0a4ba5e1e686b20ba25a928124a28106850403bb8880],
pack [0x860009fa23800000860000840800800000000000400a9fc3d003650013800024000010000000001000000f0002ff000000800000010000000120040100018000000000000000000000080000000003000000008002000a0000400004808008000000037]][x]?).getD 0) (groupPaths 7 (width 17640) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xf7ffc7ffdfbddb6003fffffffddbf800ffbbffec3f2553d3d1bf4ffb0dffe1eeffaf2dc7ffbfffefcbf7c37ff8000dfa7fd86fff0f77ff7edffbffc7efcbf7c37ff800037fffbdfb7ff7ff8fdfa7f786fff0f77ff7e5fbe1bffc0003bfffdbb6c007efdfffffffe7cc0803ffffff4aaf7ffffffffffffffffffffffffff80078000001ffe00f3fc000fffc0006ff7fffffffc9c17967fd83bd69dfdfdfd7ef8000ffbfbffbfb9ff60efffcffff1ebf7c0006feffffeff3fbc1dafdf0001bfc7ffff67ffe37003f0117df93aff9ffffffe0d7ef8041bffc37f8ffefff09fb7e72ff9ffffffe0e7f78041bffc3fffee007e0dffe1fffff80007fffffe875effbc,0xfbe0003fefec8ba75bf7fcfffffff06bf7c020dffe13fec1dffbfafdf0001ff7f8e7edfa7fd8397fcfffffff06106fff0dffe167ffe37003f07fdfdffdfe3fffff9fffe3e7f783b5fbe00037f7ffdffe1ffff7003f07ffffe7cc0003fffa4d7fdfbddb6003ffffffff76edfc007ff61f92a9cde9f85d6b797e3bffc784f4fc6f3ebcbf1bddffe3c27e27edffe1bffc1ffff5f8f7bff8fffff5fb7ff86fff0dfb7edfb7ef7ff8ff7ff8fdffe1bffc3fff5fb7ff86fff09c17967fd83b5a77f7f7f5fbe00027a7a3dff73fec37ff87f77fd796e3bfef7ffff7fd5fbe1bffc0007ffbfbdf9b3f1bc449d27d70dfbbffffc30037e6afc6f4fd37b437e72efffff0c0,0x782c76b0f371fe400007ffe2417ebea80000000adb33fe0011a3e52ef703dfbdffe87bf7bfff0feedb001fbf7ffffffff9f31000fffe955ff7fffffffffffffffffffffffffffffffff80078000001ffe009ffc000fffc0006ff6811570770bcb4dde9f84eb7e4f9e1dffffe1801bf7e9e5a9fb7e9df20e837797e0bbffffc30037efffffe3bfffdff000077ffe001fffbbfaefecffb077bbfaefeffbfafdf0001fffffddfffed1ab3fff8b3fff8ffffddfffff000ffffffffffbbfffdfffeeffff69559fffc59fffc20010001e01e044dde9f84eb7e4f9e1dffffe1801bf7ffbfb9fb7e9df20edde5f82efffff0c00dfbffbffe3e705e59ff60ef5a77f7f7f5,0x7e1effffffe1fbffffff87fff9ffffffe1ee07e0b81f86fffffffc0c7ffdcb81f86fffffffc0c7ffddc3f208cfe94f7ffd6ee800287ffffc001802fca000487bffffc344fe1e00000f04d749fdffff84ffffff5fea00000f7fe2097e550143fcfb4007ffe5f54afd7d5000003cbffefc9d77ffff0efff09508506ffe6fe002748d2bd70dffffe095418000fbffc1bffc2054000dffffe03e0a87df1bdd0000dffe1a84080c6fb800a11002f04006fda41a74835bdda412e636cc1f00001420427ffe681fc3c00001a41ad6ad2051df72543e20037500000909fff9a27f0f00000089ff04145a921477dc63b66fffff0015b62815b667fd405055756151a41dfb,0x1ffebc0bfffff0dfffc000f7ffff8417b80001e0f02e03e1281552a0886fffffffc1edfffcff87d7fffbfe105ee00007a8f83ffffffdbec8d7bfffffffffc1b81f87bfffb4697a3dfffdca0012a10e380000d354410027f9bffffc37ffff87bffffff0dffffe0b81f87bffffff87effffffe1efffff0dffffe1effffffc37ffff82e0]; let hi := pack [0xf000000002042209ffc000000022407ff00440013c0daac2c2e40b004f2001c110050d2380040001034083c8007fff20580279000e0880000200000001034083c8007fffc800040008000000020580879000e0880081a041e4003fffc400024413ff810200000001833fffc000000b55000000000000000000000000000066404000002000071c070000002aa380000000000363e0618027c429600000028107fff00404004046009f100010000014083fff9010000000c043e25020fffe0020000098001c8ef40f6e8206c50020000000928107fbe4003c004001000f604818d00200000003180877be0001000011df01e2001c000007fff800000178a10043,0x41fffc010137458a408010000000894083fdf2001ec013e200005020fffe00004181205802746801000000019ef800082001e98001c8ef40f002020000100000020000018087c4a041fffc808002001c00008ef80f000001833fffc0005b2802042209ffc00000000891203ff8009e06d56300607a2948681c000007b0b0380414340e42000003d81d8100010000220000a0700000000000a0480079000f00000000000000000000002001c40038000a0480079000f63e0618027c4a58000000a041fffd840100000c013c000400880284010000080000000a041e4003fff8004040004c0e01bb62d828f000400003cffc00150390b02c84b8008d00000023f,0x8605221749a001bbfff8001d3a810147bfffff55248c01fbee441850004244c609304898c126001104ffe04080000000060cffff00016aa0000000000000000000000000000000000007240400000200007e00700000034a380017eea8f80f434a221607b1400b061e00000107fe000161a560400620dd17888681f40000010ffc00000001c4000200b40e88001ff000040010003004f88400100000005020fffe000002200012e548000748000700002200000ff8000000000044000200011000096aa40003a40003dffeffe000001ba200607b1400b061e200001e7fe0000040460400620dd0221a07d00000043ff000000000018f8186009f10a58000000a,0x81e100000016040000005800060000001e11f81f47e07800000003918002347e0780000000391800221c0df7300290800211147fd3800001fda4fd025ffda50400003c1b01402ffff0bb083600000023000000001192fff0801d7680aafebc0304bff8001a0ab00280ac7fffc140000022080000f0000c6af6af9001901bf58a325428f000001a6abe7fdf00003a00039fabb77200001e417440200420fb970001c57ac2730042bf4eedfd0dbaf0005b648b6c84204b0d19883120ffbfc9df39800197e0383dff7e5b64214258860005ab41ddfc88fef7f4e600065d80e0f7fdfe6600ffe085242180019c0880000037ea49d6aa481802aa8daa089a245b6200,0x1031400000120002591000000736845ff701f0fd1e41cd600055e20100000003c100003003028000401a5a017bdc05007c000000241372840000000003e47c07840004b9685420002358d4456f1c7bdf0048a8e5f58000000030800007040000007200001d47a078400000058100000016000000c200001c10000001c80000751e]; let ij := (mergePlanes (inflate 9233 5952 (minus lo hi) (lookup2 5952 7 1124 9 [ pack [0x75],
pack [0x7e],
pack [0x0],
pack [0x7f],
pack [0x52],
pack [0x44],
pack [0x40],
pack [0x3f]] [ pack [0xe6],
pack [0x16c],
pack [0x20],
pack [0x1df],
pack [0x1ff],
pack [0xf],
pack [0x1fb],
pack [0x0]] [ pack [0xe8aaeffda57ffff26dffe7ffe7ffffcd8b1dffff475ff333ffffa3a04200000103fd30007b1fffc003936fe0ccf63fffa9ed7ffe001c9b7fffffff80cf3001e7ac0e63ffe033180079ae9838cfffffdffffdb3fffffffe0a7ff07fffff7b1fe001c9b78333d8ffea7b5fe001c9b7f800726de0cdffd3d8b1dfe001c9b1c619fff4db163bfc003a3af066ff000e8e870c6609debcc87a76601da7ba77f03bd40e346003400003d043803fd388648e000002e346003021000000207fa60019800e60020000ff4c648f000003ffffb60000000e6acdffe44142c05103e9b2065918007a3ae6acdd1d00000fa64819246a15e8e800042ae8eb30000ed3dd3be0800,0xe0000000100002008413bd79ba766e9c03d4f7fb81d40e346003571a3001bd04380000401fe9c83247000000000002fe001fe007ffffffad10000ff0002fe01ffffffebcc621c3b03300001f410cc08810000060440ffd3000cc621c26633f9b032660c410d640007d0435cc621c39833410c70c67f0cc64c3180017f000ff003ffffffd77300101fe000bf807ffffffaf333133810800000103fd3000cc0040000fa62219246925e4d922a5ff4d24b3735000048a0fa62219247e4db936e44142ccc00737357fffd31923c0000000007ffc9b00008559bb4f00f53dfffffed9ffffffffc00a7fffffc3f00e1f80ffffef019f5e033d830c015ffffc9b5ff980,0xfffa6b57adab2c77df7f7fffc41cd9fb4ed3defbfffddbefffffafffffffff6de0e35836cd986db3ffe1b0cfffc3ef9f0002036fd34eef4d3b99fdfb7df7dfbbff60d986d9b1fdfb7dfd34eef4d3b99fdfb7df7dfbbff60d986d9b1fdfb7dfffe8ef2ae0e56091f769a7dc7f7f891f769a7dc7f7fc13c10fc7fb6dfffffffffffffffb243fff06fecfffffffaf8fffffffffffffffffab387fffffabfffffddddfffff8f507ff5ddd77f0debddddf5ddd77edfefbbffbffe990a41999b219ffec05ffff000cda30001e0083fffe0007fe200000200000080e03ff8043f9fffc001fefffc541080ff],
pack [0x36fd5effdaa85a9000018001801b7f7c90a1dffff475ff34cffffa3af7f6eadfdffe37b6d849ffffffc000ff60108bfffbf887fffb6c0007ffffc328200cf9e01280c430ca200c5c7000490308f77fbdffffe5658ff0ac36ffffb7ffff0849fffffc9b7d80422ffeffb5ffb6c0007fffff26df601ffff90a19ffb6c00018411ffffd21433ff5eba3afb00ffd7a0000608469bdebcc87a7005bda78000303bd00e3440023dfaf705c57bfc2633c93baf4000e3440027bfb756ffbffc6f6db9800800036eadf09bc93fb6d003fff0ef5eadaf5e6a01ff1bbe8c1faefc1204fc826d7ac000040cdd1d6eae5fcc91f248f4e900002b08c1e8e800961ed3c00000800,0x7ffffffffe8537bd79ba700000b7d4f03b81d00e344002471a2001305c57bf5ebdfe1313e49dd7a001cfdd679807e29b7deff6fc011d07614e39798137fbf7700cc421c32023fedfff410f7feffb756fbff7ff837b6d00421824423012020440800001bfff80000000421831023410c608460088408211fffcc03f14dbefdfdbe0173001ec29c72e604dfefddc03322123bdfdbab7fdffe37b6dcc007ff5dfcc4cf049f6dbe4dadd5be0dedb7302076b6b345fcccc7248f00000001bbe8c10000407357ffc26f24febd5b5ea007ffc9b056118203b4f2df53c0fffff2b2c44b0ffed6ffffffc3cc8b5e645b7f7f09400212809020d02a16a4000254020,0x4148067cf4049e87d84c3c44d3ffffb4ed3de26affa34957fe57c3ff8fff19613c4902489104923ffe1208d1ec2cf1ffffff80000000f4d3b91d9fa59f7dfb9db40910491a1d9fa59c00000f4d3b91d9fa59f7dfb9db40910491a1d9fa59fffffffffffffffee000000000a747ee000000000a742b0fefafffc92524ffc089ffffffcdbfe03f92130fffe0078fffff0087f80fffe00fecffffffffffffffb6628f68076af8c8f6268a0f2d636628f626883391b4544507ed90eeb999b219fffc040000befcda30001e0080000136f0002000003102a0d80e02000143f88080000000508fd9f8080],
pack [0xde7ffeff107e5a9000018001801b7f7c00815fff8001fc03ffffc0006feb55663e603a5b27b7b7dd6a8000fed00f76df7bd886f766d20007ffffc33fd033060000008010cfdc03a38807800200777fbdffffdba58ff0ac2df7ff6ffffff7b628b5400013403dddfef624286d20000a2d500004d01fffb00818286d200010001fffec0103030b9400026800c2e50002400076400000000000ac0000007c0000be00000007fe5482fbcffc038ddb6d0548000000000037f5aab0c7cc074b64000080002b55600e3f6de5b2003ff0074ad5656a04201fff77dfffc57181cfb7f7daab54000040000001d5df0736ffdb7abd70003ffffff000007fff0000003e0000,0x1fffff801000020002c8000000000001580007c0000be00000000000000002fbcffca97fe01c6ddb682a4001f3ea9999f9428485eff6fc0002f9d141c7d99ef7fbf7700000215200031161000104f99f35aab07ccf9803a5b200021920003f8000200000003ec20400000f00021920003010640007f000040001aaeccfca14242fdfdbe00000013a2838f667bdfefddc000001029bfad55863e603a5b2000070ab6073f77fb6ab6500016aac00e96c800201d5d5ebf07377fdb7b0000000f77dfff0000400217fc038fdb795aacad4007fe0007fffffe00000560001fffffedd2c44b0ffdadf7fffffd8c754c63ab7f7cf6a061ed400000cfdf96a400075401f,0x41f3fffffbfbef7ffff7fffffffdf00000000fbfffddbefffffafffff822ffffcfbc00000000003ffe0000fffc2ce1f555bbc00000000000001d9f85937dd9bff0000000181d9f859c000000000001d9f85937dd9bff0000000181d9f859ffffffffffefffffe000000018a747fe000000018a7455f010780036dfff003fff81012032403ff06fecf8901ffaf8c021fff897f8285ffab387fff862af7f6fddddfffff8f507ff5ddd77f0debddddf5ddd77edfefbbffbfffbffb55fffffffffeffe0000410ffffffffffffc0000c90801ffffffeefd5f2ffffe007efffe8083ffe01050b5670ff80]] [ pack [0xc05800001fd97fbfc13d07ff2000000680840ff01a000d01081fe03407fe201080a95000000000000000000000000000000000a00000010000f801c33fffffffffffff808900007fffffffffffffd2080000801fffffff802400007fffffffffffffffffffffffffff4a8400a119224ffffffffffffffffffffff20000000101901c6c8071b20029040000070],
pack [0x7ff7ffffe4aea2d2bec27eade8601e0000000010000000000000200007dcffef3f02047be23f007fdff980000fffffffffffffffffffffffffffffffe160383250894c000000004290586250894c0000000000087af70000240000028216004b280028210e8eb37474028400a119224b98001e7a408b375ee084120000000101901c6c8071b20000000000000],
pack [0x71f44023ed982e9a8001a7ff2d194167b2d6ab559ecacf65ad56ab3d9022023091ab53841dc0ff87dfffabf5e0f00000000000a00008010000f801c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x2000540a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 9233 2513 (minus hi lo) (lookup2 2513 31 99 18 [ pack [0x12762d05],
pack [0x5b3d3b07],
pack [0x39d60646],
pack [0xc038],
pack [0x2f07d4df],
pack [0x1c085ff7],
pack [0x2020c800],
pack [0x53df37ff]] [ pack [0x8879],
pack [0x709b],
pack [0x1cbce],
pack [0x0],
pack [0x93c],
pack [0x30e74],
pack [0x3e818],
pack [0x762]] [ pack [0xf157bb377f45c7b8b62010838c90c400034c0808000978000033801b7f7b7fae010050002dfeddde5ff777df0068201fdbfb7ffe7feeefbfe7deb0d8fabda3f3804001fd6cddcbd1dc7bda00ffce8ec0003cc0831753dac90348540008f100e1ffe404807f1eef30000c00004bdb3dc007fdc40c40800023c0607f360912d80000030003cb395f77f80040007ffc33ffc15006184e188ffebff7ebb3bdffe0002fdc0000400042000009108448c600000030000000918400000c88efdd1421fff80ffbff80016ff8000004100840000000042000583088718620000048000ff878638000000c000f0004000cc270c40150065f42fbdfdfff0fe7ffaffdd2a800,0x18007180fed2f81df3e00ee0ffeaefeddeeae05dbf02a800dc0f02b3fe078159ff022b8004b0004b3fffff7cc6887395c941f9a5c563f9ecd83d],
pack [0x40000804421c0434b7ffffe0dc98c1fff80693edcb7f8be3f1fc141cc77cf9ae3319fc06738723dffb7ff7df19fee47fe7b97ffffbffe7bfffdff7dbac12e6f3de799e2d6099cbffc07398c38dc936c0003cd087ffffff49043600000600800000000040038010ca004000017ca4e260be521fb3ffc80218010260c80080204000100003c89f00040184a0640c02e04016f956184c188efd52c516578000101480200000020000000000000d4084040001000003b80000052c0c88600490000d0924000000a4804000ee00000000523b920a103b003088610668000078b08fefa7bc81000040000f308a064cc260c416f9575f5809d800fd70276f54e82d55e3,0xdff7fe23012c240017eaff010002e0237e6fe420cbb598fe6100046e0080023700de09b7fdb37fdb07fc0084c40073800000b400014286609879],
pack [0xbf7fd023eea003097e2010404f6f2a0000020016048024040e007f87fc078611cce6021e7ffffe01e4c804a1e601b4643d608b01e4b0014218a22d00054a45f3a186602900008028000005ff0471efc00018c597f753da4000818000060085000000004000c1088c00800001ffb93c70dfdc4506544802182f2300c800922000000000004bb901370184a0640c02337069f9d8984c18803d52c5021bc00002003ffc000000e0c0160e410004d8840000000000380088000000048860dc14000d0804000010007fff03016702000000ca5b0a10325f31a86106200000303aaffefff680000000000030ca0640c260c429f9db5f6009d840fd00276f5480284210,0x124180000000290020407c0000003742dd3ff8432fff79f0032b0bab3ff585d59ff0219c0042400420003ff7a76fe0817d82f61afce9db1c005c2],
pack [0x280410040437fe601fbf9ff7ea422004949a84a0ac049e441004801cf8100000000073872201e3e004a100002064e7a28b018240094218a2219a52ac00f380c001f90088800000308843044f8a7000000002193c2940388194000876440a001f00af809ff7400300000f7ca5de27be529ab9ab140021ee910000014d0000060000005c194e84b80800000c052c4582a0d800800000241300001780003e001000018000000000000000044084000060000000030800000001408b02c0000015f0000070019000000018020000000005000000040010000003e0000000042820208000180000000100000004000002a0dbfe4abdde9bfe903f6904800005e4,0x198d7a210122b00060e7ce0000140bedd08a0010340a6801530f02b2018781590002098005b0001b0003ff7802fe61925000d18a480131e09801],
pack [0x80443440430362010404d28000003d240040000700000306e604400000001005001a104000044c800000068a0000002000064b008000000942456af440052b000000088002800308a800008aa4000240510093c29cfc40000000600840a001b0060033fef0600c8000e44e6400f2273000204a000002e2100000052004000120000eb3d0137000000000c01b3702ba050800000002412200017800022000000000000000000000000044084040001200000000900000c0a00000080000005200000100100000000000200000000010000000400000000038000480a20187863810000480000004000000000002ba0575e6809d800fcd0276904800005ee,0x124100000000c4c006002c0000016602372ea80d0bf02af01d0000c6e0000063700023bc0046c000687fc00014c00046021416a10302188609844]] [ pack [0x79ff8038742fa3e1e0000fc0f],
pack [0x79ff1fc840d05c1e01804fc40],
pack [0xffc87b019801f6600fc00],
pack [0x7e00000fc007ba0001e040040],
pack [0x4000000080000000]]))); let yx := (inflate 9233 2513 (minus hi lo) (lookup2 2513 15 267 18 [ pack [0x4a00],
pack [0x7fff],
pack [0x6451],
pack [0x0],
pack [0x30f4],
pack [0x7adf],
pack [0x3808],
pack [0x4737]] [ pack [0x1d3b1],
pack [0x353ff],
pack [0x232],
pack [0x2fc4c],
pack [0x32d77],
pack [0x34c51],
pack [0x12440],
pack [0x2dbbf]] [ pack [0xe880ccc00163c7401000f2124001100010822003b04541e9147819803e001fecc6603fe000001fe0000ffff66001f9f001dfffe0001f7ffe7fe20030403fffffe06602b93aa340423b4af3c047047c38819fdd7f6c3d6f0036c7ffccef995fffff8fff07f4110f9fc0c388e8b5aa3d747bd7ff7ff4bf33bff471fffffe0fffff8030e2048c25e5ffff4e3ecffff41fa40fd51ff4e3ecfffffffffe87dffd2f6bffffe0046ffc21fffc9108ff8c67fff8030e23ffc99843da3f48ceffd1dfffffe0ffbff97b4ffffffffe0120843dafffb0e31ff7fffe8718ffb871033fbafe7879dffffe00c3880fece3ecffa71f640fd52410040f97fffafc3fffffffffa11,0x5c00054c1f8810001e003d1bf37d15608f004008014d4f456e00a7a2b70023ffbfff03fff0400000800177802a37d0065a38204473ba04],
pack [0xf177fc27febe0739fffff0c3dffffbfffff6f3fffffffffff5cf8004c41cf840fe7fade073872201ffff8c817f96ebe4e7a40001ffff1102188367fdad5be7f3a14ffff9108800d7a0308a00047e9fc38818f8c7ffffffc00400001006809000011fffffa3999ffe100c38817bdeffe0bdef5fb7ff48421a012600d9ffff604020030e204885102c41c4e1ec80477eca6bfd519c4e1ec13f53e5f75782e212e210200800440442084189108668c604020030e20444998438804488640499fe0d9ff605c417109040101084120843880e330e30f60438c87187b0071031f18fffffff8100800c388038ce1ec0e270f66bfd52412841616403b0bd9fd491edd5ec,0x13c18705c000d6fff88f10e1e0002e43372ea9bdfbf428e4b52404d6fff2026b7ffffffc806b4806b40000087fd227feda97ffe75b7ff86709fff],
pack [0x71f7dbffadedfffa0092001d2400048881904d01004b57e5f4ffffe338830611ffffffff8c78dc20181704a1ffff5f8418408000190e014200a3fa66fff7ffffa1bffe2b8fee34fb9fbcefff7671703800241002120000fffb6c7fecceffc4000118fff02347707003cc00008843839044213ff3ffb7b33bfed10011ffe0404006130000fcc25fc4f988c0000047c0ca00e850988a00012613e0e10840e23e003fdc0180400042000009108008420400613000000399840003bb4ceffb45fe009e0201c47001ffb80000181208400000050c20007c301050800070004880042200018100184c0000314c0000c4500000e857e1004c411f03e081998491c0821d,0x8000000044c1d8001000000011fe37115008d00084901cf0f046fff878237ffde3b80010000103fffff7b38778c67bfee023fbffe3beffdbe],
pack [0x40800bdc0005fcf17e4de00137672e777db0d8f2c4b9d4049047800338830611cce601e00c78dc20181704a1e6010b8418408000190e014200a22864ad53ffffa106602b8fee34d19fbcef3c767040080000c082128004c000000000060080000038fbf05f011070000800000842838004219abbaf00000000020003f760b840000200000000000000002064000d400594a2708004188c2c77371ee00f1dd214900000000200c01600410000088404000020000000890005200000000011de00360d9e3b90a4900000000002000052000102103b04000021066810000030842300098100000800000042064c0020c414a2700092b2068006a0000b1d843f780c,0xc3e78fa3fff44ffd840831e1ffc0002370001fad40b518ff6000046e0000023700023b8000000000380000010877846237c0021a3962006ff83c]] [ pack [0x7e928fb6c03cf3df93ffffe3fc00000f8006007f1c01e3f7bfe42000807f2400010],
pack [0x797ffffffffcf3df8400001c01e007f00fd800000c01e3f7b0001ff000000000f8f],
pack [0x680000009030c206c01fe03c21ff80ff02610000e01e3f7b0001ff000000004f8f],
pack [0x7c0fe000000040007fe000000000000000190000fe810000000010200000864800],
pack [0x100000000000000000004000000000000000000000000010000]])); Veto.mk 9233 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x7fffffed,0x7fc04012,0x7fffd2,0x40000000],[0x7f8000,0x0,0x7,0x7fffffc0],[0x7fffd2,0x7fbfbfff,0x3fffffed,0x12],[0x7fc07fdb,0x40402d,0x0,0x7fffffc0],[0x4000403f,0x3fbfbfff,0x4000003f,0x3fffffc0],[0x3fbfbfff,0x3fffffff,0x40000000,0x3fbfbfed],[0x3f800024,0x7fffffff,0x3f800000,0x40404000]] [64, 68, 69, 111, 126]) (let caps := (lookup2 737 7 141 16 [ pack [0x38],
pack [0xf],
pack [0x10],
pack [0x3f],
pack [0x10],
pack [0x34],
pack [0x41],
pack [0x10],
pack [0x75],
pack [0x10]] [ pack [0xa395],
pack [0xa81c],
pack [0xad8],
pack [0xbfdd],
pack [0x20],
pack [0x9a32],
pack [0x9034],
pack [0xbab8],
pack [0xebbe],
pack [0x0]] [ pack [0xfc23fe6fd727fffc74dbe6090488a871180639ce1fdbe574fe17701aa84406431209c2e919f335ad00df15ce603fffffff024ff5c5910fbd50e44442ec8a290888d29b4d3992aa9928ca1952e388b4d3c07ffffffe085fea5268908c],
pack [0xc46383ffbfa52deff6fde0582c008871900e380e14d26d44ae17eb1c582d4582d38fa9f419f9816c14b6de10c03dc7bbb101c58111080b800006eee88840000102e01e0004200000c04048008220e001807f7b8764380b000070000e],
pack [0x10421036fbf042ded74dbe0080411c071901c282a3d42a8470e07691858254582928da2ec19f9056d149e94c65fc045803102408381a07000071e6664cd00021000c09a08288a001103402804cb00a083bf8b0080640841009460000c]] [ pack [0x3d4c078eec000106dff6a6bf800f3e1200f],
pack [0xd7fa02aac20a95221670438f3e8f0181da0],
pack [0x1008021a21f5281f00024020b8000213c00],
pack [0x8040104b0800002000058030600000c180]]); let marked := pack [0x40000000000005110002008040200000007600000000000000000001000000000800000400000000000000000000000000000000000000000000200000000000000000000008000800000000000000000000000]; Trim.mk 737 [caps.take 5,caps.drop 5] [ pack [0xfbffbf957cbf3ff3bb2e3fffffeea8aee7efded7db0dff88bff89ffcfffbffbdeffe7f7eeffffef7ff79ebffa03ffffffefffa58781e0fd7f843bb33ccf3fdeffeffddfff53700fffcff5fe300ff7ffe407fffffeffff5ff7bfffe0e],
pack [0xffffff957cfffff3bb2e3fffffeebfaeefefdfd7dbfdfff8fff89ffffffbfffdeffe7f7feffffef7ff79ebffa03ffffff7fffffdbfcf8ffff8e3bbbafefffdeffbfffd7dfff7ffff3cced9faf7ff7fff407fffffffffffff7bffffff],
pack [0xdffa3b85007a3c3180000f0984cc80aeefe3c050030d8e7010401ffcdd6bfde9effe7f7de70c000000080bffa03807f834e1aef5ffc98f7f80c38383fe4c30c10fe121a69fe4ff44f0ffd993f7206209407ff00069f41dec207601f1],
pack [0xfbfc7f957cf8feb33b26205e2f00bf0081ef5f87c2fd6fc8ffe09f9ffff94ffda39c3406ebfffef7d571aa21203ffffffffe7548380e0bbff8c222200070fdce30ffdc79e01700ff3c0c01e000731ffe407fffffffcfe09f7bfeea0e],
pack [0xffffff957cfffcb3bb2e3fffffeebfaeefefdfd7c3fdeff8fff89b7ffbfb7fddaffe7f7feffffef2f579abffa03ffffffffffffdffdf8ffff8e333bb32fffdeef5fffdfffff7fffffcffdffbf7ff5fff407ffffffbfffebf7bffffff],
pack [0xffdff7953cbff3f39a2e30ae5722bf2eefefdfd7db01ffb8ff589b7c73e9ff9deffe6f7feffbfe70df79ebffa03fffffcffffffc7e5f8ffff8e3bbbb32fffdeffffffdffead7fffffcfd9ffb34ff3fff407fffff9fffffff7bffffff],
pack [0x439d007c470fc039001ff7fbeea800000f5e87d8fc7f88be189203aac802140000000000427af7ff71e00020078787b21ddbfd97df8ef878e0383afeffcc2efd1c7d145521ff220cc25e7ae3ff5964400f0f0f623bb7f30b81ffff],
pack [0xffffef957cbdf3e39b2e340e07003faeefec9fd7dbfdf9f8fdf80dffffb3fffdeffe7f7feffffef7ff79e1ff803ffffffffff545f99e0fd7f863bbbbccf3fde7f2efddfbfe57ccfffc7d8ff934df1ffe007fffffffffea8f79ff7f3f],
pack [0xffbffb957cfffc33bb2e3bffffee9f8eefefdfd7d8f07fb8eff89ffffffbfffdeffe7f7feffffef7ff79ebffa03fffffcfff75386e578dc6e8e3bbb932bfd5effffffcffe3f733ffd43fc7ebd7ff7fff407fffff9fefea757bffffff],
pack [0xffffe7957cfdd3f3bb2e3fffffeebfaeefefdfd7c3fdfff8f3f89ffff7fbfffdeffe7f7feffdfef7ff79ebffa03fffffcffefffdffdf8bbbb823bbbbfefffdeffffffdfffff7fffffcf7debbf7ff6fbf407fffff9fdfffff7bffffff],
pack [0xfbbfdc157cffcf53bb2e1ff7fbeebf8eefefdf57dbfdf7f8e3f88de35533f9e8ecf67f3fe60fdef7ff00ebff803dbdbbcffe7fadefd787eff8a3bbbbfebffdefff1fe1fffff7fffffcffdffbf7df7fff007b7b779fcfff5f7b8ffff1],
pack [0xffffff957cfffff3bb2e3fffffeebfaeefefdfd7dbfdfff8fff89ffffffbfffdeffe7f7feffffef7ff79ebffa03ffffffffffffdffdf8ffff8e3bbbbfefffdeffffffdfffff7fffffcffdffbf7ff7fff407fffffffffffff7bffffff]] [(inflate 737 20 (marked) [ pack [0xffff0],
pack [0xfffff],
pack [0xf000f],
pack [0xf800]]),(inflate 737 20 (marked) [ pack [0x0],
pack [0x7ffff],
pack [0x67f0],
pack [0x80000]])] (inflate 737 20 (marked) [ pack [0x3c],
pack [0x3f],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x0],
pack [0x0],
pack [0xf839],
pack [0x6],
pack [0xfffc0],
pack [0xfffc0],
pack [0xf07c0]]))),
(let baseCode := [ pack [0xa48e6448f4476ec5ecc573177716f16e8aa6351a98a5525ddb3b96f6cb6b64dd96aedc5bb8bb7737b8bbda5b8b3ccb961cb29d7b28fb16ec59f68cda59a29b7616e2dc5b8b79ddbea7f9ee2da5b176c21b4b696d2e9b5574daab750b25baa128d69088aca82215c4a05112b22ad9541322ad2904915fe20d6664caa924953f944a8e46d16d16c5b16c43f617da35a76bda3767d7b46b4ed7b46ecfad368972974c686ca5a7a51cd1e9b486347616c2dc8525ce89daa13117b4e2cb749db90a4bdcd0b59277b35a339965b9b0b616d50988b750b25b4a088571280a1115d50946b484456455aca826455a920922bd20d6c64c95512494ffd222a391b90a4b9d13,0x176e3eb7f9fefba64547b2aa4e9ac755769d53b4fb4eb15a7bb4c8a8f35247efb992d27b2aa4e9d62b4f6c4a992d279955274c8a8f32],
pack [0xeefedeeffd7ef97739773edfcedfadfa6e8c0151b68c717fdea357ffaf38308d538ff37e76ffebde5efff77eefeb1325b7c4f1fff7bedf9aeefd7577beedeebd5fabf57eafcdbee5d6d77abf77edff9b7eefddfbbf3767f9bb3fd9de7fe33bcf9cddefbbbe6f775cf9d7bee7bbb3673677bb6dcdbbdfd4d874ce9f8d6ebf3fdf7a66afbdfbdfb7edfb7ffddff19cb33ff15d6b7fe339667fe2bad6fe645560739942f81dcd16988d7361cc62fddfbbf6ef7ffbeff33b95dfedfbdfffbfeddefff6ddfdbefffe7bbfbbefffeefddf99dcaefd9de7fe7badedd1ee6abbb719de7ce6ef7dd777398eb4f773b3ad7bbe8e8694e9dc5575dcffdbba99cdeddefff7df,0x1cfbadedef5b6dcdee7fefbfff34f667ff30eb23bf992b83bff9bdcff6f77fb6df7bfffefbfff3257077faaef7bffff7dfff9bdcff6f],
pack [0xcb9b14b9a1cc2300a300b8830202202200c149ac00424808e8cd0a6201a4b9640a4c400810193524a819c608810a6dd8329b363ea1988210a2402120880820110220440881089708856122046088221128c1182305c23c2e11e10e15888dc2b27161526250d8cc3342ac498c062cb86d8c62961b463fef37fbb1647ed148ffe897139a20220220882225f1014084110144c43902810822028988720787013b11e170deccf1cc37e33c7b9bf9d10220430a88610445c2ea62824c92a148861510c3612b452298ac267453148811022e175310e158882024210a802180846e15938b0a93100416309310414424883f325e730641cc8241ffc80880c4861510c208,0x10202421e11820f14bcd03365bc345d923c642f891e1c2ec911e2979a865cd820c5372d03365bc385d922200c5372d419b2de2979a8a],
pack [0x143081420a020e060e070031d821821c1f3eefffc73cc08f07e8c6201c6cffb8c7c4608ec193eb8f419c0084185feff097f8fb85c58022c1950d89e6c079c50821042084110478f61bca104008022208801002005c03b2e01d91783e68ef07971b83961ac06246db11b3483021f5e03e321eb80f19ff385e77cfb39bcf67f9662ca4218218200802011f083067b0ef9023a06f20cf61df204740de78bf89fcde2bc07e2f0f30678bc1c031c10821045c1e6c2c0c6f07f3a07b70c5cf68b83cd85b8c6f3da10d718cf3cd08410823783f9d1783e68df139b1f7cd7776c7783cb8dc1cb0e0c6ffc4fcec6ff13e77df97fefdfbbfbefbbfff775f6b28b83cd8581,0x11df139bdcbebaf081a1040123c7a1bca3c7b0de51e2f07e511e10342800a1eba820091040123c5e0fca21c1820091020091e1034284]]; let ends := pivots (width 2477) 15 baseCode; let startsPilot := (width 2477) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2477 startsPilot (fun x => ([ pack [0x97ffdfff57ebbba72fffff9f02c0ff0299fffb020000],
pack [0x87ffdfbf97ebbba60affffff02c0ff0fffc2ffe2c01f],
pack [0x707d9cfc06ba3a52fa3fcf702003b0faf7cfbe20006],
pack [0x97f8de7f13801327227f1f0000c0860078820000c011],
pack [0x96031840c108a0852ff2ec700200010d663d0ce2c01f],
pack [0x969d1db0d70a18832f8ce0ef02c0ff07f9ff37e2c01f],
pack [0x81f8c67f17e11802027f1778000045085601cf000008],
pack [0x96661fb0c7e3ab2405511b9f00c0f80f87bf1ce0c01f],
pack [0x6801a00100018820d80002d0240e70781ffe5a2401e],
pack [0x90000000c40a0321220000d200801e080642fa408001],
pack [0x1080067000e3ba2720731cef00c0f807877df7e0c01e],
pack [0x40d7e9a1800000000000000008008000000001]][x]?).getD 0) (groupPaths 6 (width 2477) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x1fffffffeddfefffe2f7fff158fbf80fffff0c7e93363e7e038b7267ef7f410ea21ffe9f3f3f4024822c1203bdf74c244b2e12047a41ae7dffffe0fc6c58b40f04e05fffffffffffffffc3cbd3fbfffffffffffffffffffffe020600040009e3ffffff800000079efff0f07cfe1e77ffc3c79e787fdfdff001ff7ff86dffe1bfffffffffffffffffffffffe02060004000b63ffbfb]; let hi := pack [0x4f26f2146439122618b2490a9e4de08016ce2c9242c76cffd69b7000ff4a001604040bfdb7d9bedec020833dbb4d9edbb85b6518200001e03fda54bd0eb5ffc000400070000025672567000000000000000000000018039ed1bda36100000007ffffffcb35268979324929b19925963910020200ffe0080079000104000000000000000000000000c039dd1bba349000404]; let ij := (mergePlanes (inflate 1189 660 (minus lo hi) (lookup2 660 7 109 12 [ pack [0x24],
pack [0x2e],
pack [0x51],
pack [0x7f],
pack [0xd],
pack [0x11],
pack [0x0],
pack [0x7f]] [ pack [0xe41],
pack [0xc1],
pack [0x1e],
pack [0xfff],
pack [0x7fe],
pack [0x3cd],
pack [0x7f4],
pack [0x803]] [ pack [0xffff8d881d31d31fe206c06b00207ff80081830001201ccc07ffffff8004042dfb7800000007ffffc5c5ffff162dffe2c5f5ff8083c00000000000cffffe646c9ffffffffffff8b1fffc5c56fff162faccfff],
pack [0xffffed881d31d31fe206c06b00201c71f8d1f75b64ffffcd7800000035e5e43fffffc003e00000003fbf0000ffef001ffcb5000080800000000003fffefffffffffffff8000007ff0003fbf7800ffe5abf802],
pack [0xf69eff881d31d37ff21fc1ff80fc1c77fffffffffeffffffffd51f407ffe1fc902403ffc00066e8e80000000000fe9c0021e6e80828000000000000002fe0000039363fe60000000e8e80007f4e0010f00002]] [ pack [0x3f80800a836fffd0f9320067e],
pack [0x21fc813d7e4807d000fe01fc0],
pack [0x37ec00127f82000fe01fc0],
pack [0x780d80000030000001]])) (inflate 1189 286 (minus hi lo) [ pack [0x380fc1bef0db20fbfb82722f7d1ffbbd9d0802a0b04a0790000000040903fff013e4bb70],
pack [0x1f01e2000cc00010000700d7400c7719af10151004a0501f7efdfa5793e7ffff3e4b250],
pack [0x1f01e40002883418034f022506087619ef101f700420101f7efdfbbf03c000fec8d068c],
pack [0x3e0fe19fff337cbe7fcb0fd08b9f388e610efe0ef8052290081020400001800000124923],
pack [0x3fcb9fc000735ee0846800e000c0000802f4088f01ad76b8000000020080000bc0325920],
pack [0x3ffb9fa0007b00a00002000c001c000e62f0008701ad76b97f78204370bd800bc0325923],
pack [0x4605fff8702bf5ba17d1dff43fff99c03f57efe1a8d468082021c8f427ff43f6db6dc],
pack [0x3fffffbfffdcfd5fffdffff3ffbffff7fffffff1fe57abd7fffffffdff7ffffffc9f4faf]])); let yx := (inflate 1189 286 (minus hi lo) [ pack [0x107c00a44a02c000800cc004540a1800420100000000005015800000840203],
pack [0x3ffbbe610ffffffffffffffffffffffffef7fffffffffffffffffffbf6fdffffffffffff],
pack [0xe0000200ddc7c04a44b7ff1ff80cffaed5864b848010080000000000000477000020100],
pack [0x4419ef00000000000000000000000010c0a0000000000000000040902000000000000],
pack [0x604401efc0c001f5b817d11ff1fb326e803f578d8000000808202148d43c77430000003],
pack [0x604601fff7c7c1f7fc97fd1ff9fbfe7f90fff7efe1289468897fffc8f43fffffc0d068f],
pack [0x39fbbfe1002383e08036802e0060100912f3f587fffffffe0810204b72bc38800ffffffc],
pack [0x39ffdffef3dffffbfffe82ef2dff6cde67fc0af901ed76b9776ddda779bfc77bd3f2f973]]); Veto.mk 1189 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1defeffe000f80ffef7ffab77fbdfef,0xfffdfc7f100377ff8007fbdfef,0xfefe0000000ffc80002b77fbdfef,0x1ff01001fff87f0037807d488042010],[0x1ffffffff7ffffff7f807ffffffff,0x1fe000000008000000007f800000000,0x8000000000000,0x1ffffffffffffffffffffffffffffff],[0xff01000ffc87ffffc8005488042010,0xfe0101effcffeffefff80008042010,0x1ff0101fffff9ffffcfffd488042010,0x100fefe10030600003007ab77fbdfef],[0x1200000120306100108002800000000,0x100fefff003781ffd8ff80377fbdfef,0x1ff01001fff87e00270005488042010,0xdfffffedfcf9ffffffffffffffffff],[0x1fefefffdfcff1ffd877ffb77fbdfef,0xdfffffeffffffffd8f782fffffffff,0x1000000100006100100800000000000,0xffffffeffff9effeffffffffffffff],[0x300e00038078000000000,0x10100000300e0024007d488042010,0x20feffe200780ffcb77fab77ffdfff,0x1fefeffffffffffffcff82b77fbdfef],[0x1ff01001fff81e00277f85488042010,0x121fffe12000000003fffffffffffff,0xde00000dff87f0037f78000003c00f,0x1210101f2007e1ffd80805488042010]] [3, 49, 51, 53, 58, 59, 65, 67, 68, 69, 76, 87, 99, 106, 120, 126]) (Trim.mk 122 [[ pack [0x10412100060200f9c609c9a0f9c60],
pack [0x3fff87fec3e66f6dfffffffffffffff],
pack [0x20408184460200000000000000000],
pack [0x3fffc7ffc7e66f6dfffffffffffffff],
pack [0x0]],[ pack [0x5620ac07822d000001412100000],
pack [0x1dce293c539835d2000007777600000],
pack [0x400084060200000000000000000],
pack [0x1dce7f3cff9fb7ff000007777700000],
pack [0x0]]] [ pack [0x3fde3f7e7bb99dffdcf78dede064f78],
pack [0x3fdfbf7e7bb9fdfffffffffffffffff],
pack [0x3fc834002000103f42bddf0f0f84bdd],
pack [0x1fab7e28017dd2004200000000420],
pack [0x3fd9bf787bb9e9bfa3ffffffffdbfff],
pack [0x3c85bf2053b9e9bfffdefadabfffdef],
pack [0x1e097e08000dc0bffff1f1ff7ffff],
pack [0x7d3bf067bb9fcc0fd212ffff0fb212],
pack [0x3fd7bf7e7bb9e4ff31f83ffff030f80],
pack [0x3fdfbf7e7bb9f9ffef07ffffffef07f],
pack [0x3fde3f7e53b8fdffffce7fffffffce7],
pack [0x3fd9807853b8153ffffffdeffffffff],
pack [0x3fdfbf7e7bb9fdfffffffffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0xaa72247aeaf53d92aa4f493b556f2dd2dd8b3fffffff],
pack [0xedff77feb5ffff7fbfffdff7dffabf4bf35ddfffffff],
pack [0x84ba5cd811796853365a19610da2044042144fffffff],
pack [0x82340a186a608824012204810021043045832fffffff],
pack [0x8030001800600800000200010020040040000fffffff]]; let ends := pivots (width 176) 31 baseCode; let startsPilot := (width 176) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 176 startsPilot (fun x => ([ pack [0x157f0000000],
pack [0x157e0000000],
pack [0x14010000000],
pack [0x57e0000000],
pack [0x30000000],
pack [0x117f0000000],
pack [0x57e0000000],
pack [0x117f0000000],
pack [0x10000000],
pack [0x0],
pack [0x1780000000],
pack [0x17e0000000],
pack [0x0]][x]?).getD 0) (groupPaths 5 (width 176) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x1fdfff]; let hi := pack [0x15000]; Veto.mk 21 [(inflate 21 20 (lo) [ pack [0xf4bfe],
pack [0xbfe],
pack [0xf4401],
pack [0xfffff]]),(inflate 21 20 (lo) [ pack [0xfb000],
pack [0xf4fff],
pack [0xb000],
pack [0xfffff]]),(inflate 21 3 (hi &&& lo) [ pack [0x0],
pack [0x7],
pack [0x5],
pack [0x0]]),(inflate 21 3 (hi &&& lo) [ pack [0x7],
pack [0x7],
pack [0x0],
pack [0x3]])] (minus hi lo) [] []) (Trim.mk 1 [[ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0]],[ pack [0x0],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0]]] [ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1]] [[],[]] [])),
(let baseCode := [ pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1]]; let ends := pivots (width 1) 31 baseCode; let startsPilot := (width 1) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 1 1 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 1) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H15
namespace LaneCover.Pivot.Shores.H15
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 64 66) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H15

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 17179869184 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 17716740096 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 64 66) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H15.gone occ
