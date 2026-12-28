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
namespace LaneCover.Pivot.Shores.H16
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x15d394eb9512],
pack [0x1c4912412600],
pack [0x1cc932492553],
pack [0x1336cdb6d8a4]]; let ends := pivots (width 45) 15 baseCode; let startsPilot := (width 45) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 6 45 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 45) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0xfedfb2dbe7]; let hi := pack [0x1948db300369]; Veto.mk 45 [(inflate 45 30 (lo) [ pack [0x2d9fffbf],
pack [0x2d849f00],
pack [0x2d849f26],
pack [0x0]]),(inflate 45 30 (lo) [ pack [0x12fbe3d9],
pack [0x16ffff59],
pack [0x127b60d9],
pack [0x0]]),(inflate 45 15 (hi &&& lo) [ pack [0x10],
pack [0x7fff],
pack [0x7fff],
pack [0x0]]),(inflate 45 15 (hi &&& lo) [ pack [0x2180],
pack [0x7fef],
pack [0x0],
pack [0x0]])] (minus hi lo) [[0x1,0x0,0x0,0x0],[0xe,0x0,0x1,0x0],[0xb,0xf,0x0,0x0],[0x4,0xf,0x0,0x0],[0x0,0x0,0xe,0x0],[0xf,0xf,0xf,0x0],[0x1,0xe,0xf,0x0]] [21, 90, 123]) (Trim.mk 11 [[ pack [0x7ff],
pack [0x0],
pack [0x7ff],
pack [0x7ff],
pack [0x7ff]],[ pack [0x7ff],
pack [0x0],
pack [0x7ff],
pack [0x7ff],
pack [0x7ff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x5628d24a5d16258a345268b12c51a2928686ad162a2c6b14694e396ad162a2c6b14694e396ad162a2c6b1468c5654a],
pack [0x4d55646c0ccd43555900666a1aaac803e3e394cd499a86aab20000394cd499a86aab20000394cd499a86aab28c0987],
pack [0x441040481c4411041020e22088208106cecf8c441888220821241278c441888220821241278c44188822082090491e],
pack [0x7befbb4b6bbbeefbeedb5ddf77df76db030273bbe777ddf7dcdb6da73bbe777ddf7dcdb6da73bbe777ddf7dce1b6e0]]; let ends := pivots (width 375) 15 baseCode; let startsPilot := (width 375) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 375 startsPilot (fun x => ([ pack [0x30],
pack [0x131],
pack [0x301],
pack [0x301],
pack [0x230],
pack [0x30],
pack [0x301],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 375) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x95543bbffeafaaa871df795543fff3eff5d7543ff3eff5eab87fede44998fff]; let hi := pack [0x381910ae0000508b50000340086ab540003b492ab54000768c600000250]; Veto.mk 254 [(inflate 254 167 (lo) [ pack [0x1fe0030054000160000bc00b7802f402de180000],
pack [0x1e60030000000120000010021800040086000000],
pack [0x1e60000054000360000000065800000196000000],
pack [0x7f000ee0ff028bf81ffc542fe005950bf80067fdaf]]),(inflate 254 167 (lo) [ pack [0x73e60604700883b2aa44402e319910079c665f80f],
pack [0x7f200660ff0283f81ffc142fe405850bf90027c000],
pack [0xfe600040000803288040020318100010c664f80f],
pack [0x1911f00a974048003abd018a26af40629980250]]),(inflate 254 62 (hi &&& lo) [ pack [0x0],
pack [0x7fffefff9fff9ff],
pack [0x7fffefff9fff9ff],
pack [0x3800010006000600]]),(inflate 254 62 (hi &&& lo) [ pack [0x388021422402042a],
pack [0x17fffffffdfffdff],
pack [0x3800010004000400],
pack [0x0]])] (minus hi lo) [[0x0,0x0,0x0,0x0],[0x3,0x0,0x0,0x0],[0x3,0x3,0x0,0x0],[0x0,0x3,0x0,0x0],[0x0,0x0,0x3,0x0],[0x0,0x0,0x0,0x3],[0x0,0x3,0x3,0x0]] [90]) (Trim.mk 85 [[ pack [0x1fff7fffdffffffffffffc],
pack [0x0],
pack [0x1fff7fffdffffffffffffc],
pack [0x1fff7fffdffffffffffffc],
pack [0x1fff7fffdffffffffffffc]],[ pack [0x1ffffffffffffffffffffd],
pack [0x0],
pack [0x1fffffffffffffffffffff],
pack [0x1ffffffffffffffffffffd],
pack [0x1ffffffffffffffffffffd]]] (inflate 85 1 (pack [0x2]) [ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x1]]) [[],[]] [])),
(let baseCode := [ pack [0xd5d394eb95b6ae9ca75cadb574e53ae536db6842aa729c729b6db421a974e2e9ca75ca526a5d38ba729d729b6db69a6295894a921952432b6e3b5a83ab72dc76b6dd5b96e3b5b6d4ba7174e53ae536db6eadcb71dadb756e5b8ed6db52e9c5d394eb94db6dbab72dc76a5b756e5b8ed34ae9ca75cadb756edb8ed7dfab72dc76b6da974e2e9ca75ca6db6dddb96ebb5df7de36f56e6addb71daefbef6f56e6addb71daefbef728adeadcd5bb6e3b5b6b6f8615d394eb95b6eaddb71dafbf56e5b8ed6db52e9c5d394eb94db6dadeadcd5bb6e3b5df7dee51574e53ae577df78dbd5b9ab76dc76b6d6df4d2ba729d72a4eadcb71da9a287060e8d191555536c6a,0x28a1436e3b5b6e3b5aba729d72b6db71dadb71dad5d394eb95b6db8ed36e3b5b6e3b4ae9ca75ca6d8d5554],
pack [0x93b6edbedaa49db76df6d524edb36fb6928a4c6276d9b7db494526319cedb1db76df6d00673b6c76ddb7db494527df4627539fb7abf6f57efbefb3e377d9f7df549bbecfbefaa4ce76d8edbb6fb6928a4ddf67df7d526efb3efbea9339db63b6edbeda4a29377d9f7df4726efb3efbeba9db76df6d526efb3efbea9377d9f7df5499cedb1db76df6d25149b3ecfb6fa4a2931daefb5df67df7d25149daefb5df67df7d25149ffc3b5df6bbecfbefa00e49f7d3b6edbedaa4ddf67df7d526efb3efbea9339db63b6edbeda4a293b5df6bbecfbefa4a293ff86cfb3edbe928a4c76bbed77d9f7df401c93efa76ddb7db46ddf67df7d1d3e3e7c7cf8d9cfcfafbdd,0x3ef9f2fbefb2fbefb276ddb7db5497df7d97df7d93b6edbedaa4befbeafbefb2fbefa9db76df6d5f7bbcf8],
pack [0x108020080000840100400004200802000800894a10040100040044a58420084010040020e1080210040100040044924824070a1b0943612a208202cb1104410408388822082041c210042008020008008c4411041020e22088208107084010802008002002311044104140e220882082084010040000622088208107110441040838420084010040010011888220821241267c6220c4411041092093c6220c4411041092093249b8c4418882208215381324908020080000c4411041020e2208820810708401080200800200238c44188822082124126493622088208490499f18883110441042a70264921004010004c44110410506ce4c9c993931d1d22108,0x2cb162208202208202100401000011041011041010802008000088208220820220820840100400442111d0],
pack [0xff7fdff7fdf7fbfeffbfefbfdff7fdff77df78c7effbfeffbbefbc637bdff7bfeffbfedb5ef7fdeffbfeffbbefbf1c70dbf8ec24f5849eb3df7ddb06eefbbefbb6d777ddf7ddb6bdeffbdff7fdff77df7bbbeefbeedb5ddf77df76daf7bfef7fdff7fddf7deeefbbefba5b5ddf77df73cfbfeffbfefbdddf77df76daeefbbefbb6d7bdff7bfeffbfeefbef777ddf7dcdb6da139ddf3bbeefbee6db6d39ddf3bbeefbee6db6ddb0673bbe777ddf7dca4b6dc71f7fdff7fdf7bbbeefbeedb5ddf77df76daf7bfef7fdff7fddf7de73bbe777ddf7dcdb6dbb60dddf77df736db684e777ceefbbefb9496db8e3effbfeffb4bbbeefbee9e30387070e09101013def6,0x30c387df7ddbdf7ddbeffbfeffbefefbeedefbeedf7fdff7fdf7f7df73df7ddbdf7dcfbfeffbfe7bded016]]; let ends := pivots (width 2390) 15 baseCode; let startsPilot := (width 2390) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2390 startsPilot (fun x => ([ pack [0xe0001b3740504b82b8ff0],
pack [0xe0031b3f40404b82ba7fe],
pack [0x3033f00500200ba8fe],
pack [0x318080050438022b3e],
pack [0xe0001b374010088208d40],
pack [0xe0001b3740004982987c0],
pack [0x3000800404200a201e],
pack [0xe00100084000000000400],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 2390) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x3ffcba6051cc063c60137935c0a31c0c63c04dc3194662e494449dfbf541c38004c79e866f8109300008cbffe04498000465ffe85418304a1081ce0236ff9ad2f6ffdff8c62bf6312e988db407312fc93efe7cdfcac49ae236b018e4bea4f7f3e6fc3418ceff1127f0b860116c02e625b20b9897c49f7f3e6fe46201310636fcd589009b5c418da600173915edffe4680458ce5fffe062e022d801ae4b6406b92f893efe7cdfa8001ee457b7ffc8c402620c6df0b4020d672ffff03062588506359ffffffffff4ded]; let hi := pack [0x30000880011000000060001100022000000000020000000000000002000002a2000009064c000dbf734001930006dfb9a001422a548012e680000c900012808000000000409ccc0033049a0004026800002203533000cc1468001011a00001103c8211100c0000c0000049334000a4cd0002033400001102399cc06f9c9042a66e660019e3248d9a0006212000393d9a511a000180000092668001499a000406680000220136680018848004733980df3920349ecd098d00000000003788000400000000000000]; let ij := (mergePlanes (inflate 1602 786 (minus lo hi) (lookup2 786 7 100 3 [ pack [0x6b],
pack [0x8],
pack [0x8],
pack [0x77],
pack [0x3d],
pack [0x27],
pack [0x3c],
pack [0x40]] [ pack [0x7],
pack [0x0],
pack [0x2],
pack [0x5],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0]] [ pack [0x2a96c181803c0c1801860441efc390e200418007f60015c1f22097ff4d5357356f637f1b65a128a67e1bb8da1a128a762e54abcd7cd7e6d2d09452c37473be1baf8dae00f38bc8e9cebcebe769684a29f4ed7007fee8b38bc8a19ff3e92dc10d07fc9],
pack [0x1121004e4a8100e4d418519f27c00e0014419ff1067fc60f81744fff0000101e0c83748fcc636dec609ba17e4636def87ef96c07c07e03f631b6f6c377c3009ba817f93fbc1fdd9603e03f01fb18db7b483fc9fd86efbc1fdd9600806d42323d07cab],
pack [0x112106424d413084ea18699f6c3c9133ea43e0090f80270f93aadfff455154220c82e4931210929060972198a10929387549d248248324c9084948c2e80308974c9980003e1d2a304c04c126648424a44ccc000185d03c9d2a301fc3d3c3030bffcab]] [ pack [0xda8000dc6e3718d8dd8c6d00],
pack [0x1e00000000000000000000]])) (inflate 1602 340 (minus hi lo) [ pack [0x35440000003e78c47010000600001e04203807a80001f06107ff3d1f787e1bc7e84107de0ff3e87ffb10],
pack [0xd754407cf183e78c7f0100018042018042000c04041000e1c000c00010801e0c0404100420070e001b000],
pack [0x2050006000006000038200000000000000300000004182000000000000000044800],
pack [0x0],
pack [0xfffc6fd7bffebdffffdfef7fdfffffdffffffc7effffffbfbfffeffffffffffe7efffffffffdfdfffff1f],
pack [0x28a80054b182a58c000000004000004000008200000000a180002000000000820000000000050c0000800],
pack [0x28aab054b182a58c000040004000004000008080000000a1800020c0020000908000000080050c0000940],
pack [0xd7554fab4e7d5a73ffdfafffbfffffbfffff7d7fffffff5e7fffdf3ffdffff6d7fffffff7ffaf3ffff6bf]])); let yx := (inflate 1602 340 (minus hi lo) [ pack [0x28abb0000000000000205080000000000000038100000000000000c0020000138100000080000000001e0],
pack [0xd7544fffffffffffffdfaf7ffffffffffffffc7effffffffffffff3ffdffffec7effffff7fffffffffe1f],
pack [0xd7544fffffffffffffdfaf7ffffffffffffffc7effffffffffffff3ffdffffec7effffff7fffffffffe1f],
pack [0x28abb0000000000000205080000000000000038100000000000000c0020000138100000080000000001e0],
pack [0xfca9987cf183e78d002814b1e252106000189fa5249318e1c418300080319883a120822000070e11808e4],
pack [0xd7544f830e7c1873c0dfaf7f9fffff9ffffc7e7effffff1e3fffcf3ffdffb86e7effffff7ff8f1ffb861f],
pack [0x28a99000000000000020108000000000000003810000000000000000000000038100000000000000000e0],
pack [0x2207cf183e78c3f0040006000006000038000000000e1c0003000000047800000000000070e0047800]]); Veto.mk 1602 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x0,0x0,0x0],[0x7,0x0,0x0,0x0],[0x7,0x7,0x0,0x0],[0x0,0x7,0x0,0x0],[0x0,0x0,0x7,0x0],[0x7,0x0,0x0,0x7],[0x0,0x7,0x7,0x0]] [90]) (let marked := pack [0xc000080000000000000000050000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 473 [[ pack [0x1ffffffffdffffffffbffffffff93ffff7fffffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0],
pack [0x0],
pack [0x1ffffffffdffffffffbffffffff93ffff7fffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0],
pack [0x1ffffffffdffffffffbffffffff93ffff7fffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0],
pack [0x1ffffffffdffffffffbffffffff93ffff7fffffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0]],[ pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xc000080000000000000000070000000000000000000000000000000000000000000000000000000000000000000],
pack [0x1fffffffffffffffffffffffffff3ffff7fffffffffffffffffafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffff3ffff7fffffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]] (inflate 473 1 (pack [0x20000000000000000000000000000000000000000000000000000000000000000000]) [ pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x1]]) [(inflate 473 5 (marked) [ pack [0x0],
pack [0x1f],
pack [0x0],
pack [0x0]]),(inflate 473 5 (marked) [ pack [0x0],
pack [0x1f],
pack [0x1f],
pack [0x0]])] (inflate 473 5 (marked) [ pack [0x0],
pack [0x1f],
pack [0x0],
pack [0x1f],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x1f],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x329b5a934b6ab12c71a2c71a46abdaac4b1c68b1c691aaf42d4252ddbeab12c71a2c71a46aba9eab12c71a2c71a46aba9dcaa9b6aa9da93ad75d9dcf5589638d1638d2355d4f56ad5d4b76b5a92daac4b1c68b1c691aaea7aac4b1c68b1c691aaea7ab72aae170baf565616ab12c71a2c71a46aba9eadcaa984c269d494b5a926b5589638d1638d2355d4e134ea4a6a496d56258e3458e348d575385c2edaaa70984ea74e13d4c26d62054d58a348d1753ac51a468ba9d748a24891312a4512448989534d34a4deab12c71a2c71a46abdaac4b1c68b1c691aaf4ad4a52ddbd25262c5896a589ab56a5a96a56aad5590ad5aa9312d4b1352d4b52b524d52a96b4,0xa169904536ed098829a56a5296d553a532b524d4acadb554e4114e26949d3a9296b524d4ac8229a6dda53524b4aa4a4a84a94952a9212125252ab5d767aac4b1c68b1c691aaea7aac4b1c68b1c691aaea772aa6daaa74a4ee7aac4b1c68b1c691aaea78b162e25bb5ac4a6d56258e3458e348d5753d56258e3458e348d5753c5aee555cae578b0b2b5589638d1638d2355d4f169b95532994e2425ad4935aac4b1c68b1c691aaea74ca7121310535638d2355d4eb1c691aaea75d628d2345c4ab14691a2e254d34d2937aac4b1c68b1c691aaea7aac4b1c68b1c691aaea72ba954adaaa74d3a69dad49a5b5589638d1638d2355d4e572bb6aa9ca65329e274f1,0x2a9554d2aab5a69ad69a6a753d5553d494b527ab521554d34d36d553d494b527a96ab1c691aaea758e348d5753d16358a3458a358d179554e9ac51a468bcaaa74d628d2345e5553a3468eab12c71a2c71a46abdb6ab12c71a2c71a46abcaaa75274db55553ac51a468ba9d628d2345d4f4589628d1628d2345e5553a69ac51a468bcaaa7468d1d16258a3458a348d17b6d16258a3458a348d179554ea4e9b6aaaa75529294a29454a52a52a51a925b524d2a9da93a65493a65493b6aa9d49ea4a5a93d44a35695a55524a975589638d1638d2355d4e16175589638d1638d2355d4e565756a950b4a6a5296d55385a926a1616949d36d55390453a9d484b5a926,0x254ebaac4b1c68b1c691aaea7208ac822b208a85208a9c2c4a6a53aeab12c71a2c71a46aba9c822b208ae244a16244a70b129ab4a4e4115b6aa9d293a527aac4b1c68b1c691aaea7208a9e244a16244a76ed096b129adaac4b1c68b1c691aaea7208ac822b2a7592474a92474e56a4b6ab12c71a2c71a46aba9c822b208ad29d71a2d2b1a2d395a92d208ada93b5275a527aac4b1c68b1c691aaea7248e9e345a56345a76ed296b525ad4a94822a14292474a9552a9641153c4894e491d3c68b4f1a2f4aa54a142952aa952428484952929],
pack [0x178adfb6f6db95e5753e5753d4ed96e5795d4f95d4f53b65e75e72b925b95e5753e5753d4ed895b95e5753e5753d4ed897fff8ae2895e92e73b9178adcaf2ba9f2ba9ea76c4bf7efcfcae4adfbdb6e5795d4f95d4f53b6256e5795d4f95d4f53b625f9fffe2f178e3f2f2f5b95e5753e5753d4ed897e7fff8bc5e38fcbcadda5b6dcaf2ba9f2ba9ea76c4af1c7e5e7ededb72bcaea7caea7a9db12bc5e2b8a2578bc7e1c2f0fc5e2b7edbbbcaea7a9db12e5753d4ed8971daab7ad9f12ed55bd6cf8971c717a495b95e5753e5753d4ed96e5795d4f95d4f53b65e75e72b927e7e7efdf9581f9fbf7e5607e776efddf7dedfbf3f2b03f3f2b03f3bb4b6ffff5af,0x6f38d6ef15c979fb776f3a5795c512e717bb4b6de5e57144b5bbc7e2f4971d9795bb4b6de6b778e2b92f3f6f6d6fcfcebcebcad7bf2f2f2f2f3b9cee456e5795d4f95d4f53b6256e5795d4f95d4f53b625fffe2b8a257a4bc56e5795d4f95d4f53b625fbf7e7e57256fdddb72bcaea7caea7a9db12b72bcaea7caea7a9db12fce3fffc5e2f1f9797adcaf2ba9f2ba9ea76c4bf38ffff178bc7e5e56ed2db6e5795d4f95d4f53b625c5e3f2f3f6eef2ba9ea76c4b95d4f53b625c76aadeb67c4bb556f5b3e25c71c5e9256e5795d4f95d4f53b6256e5795d4f95d4f53b62578e974ab8a25c70e3856fdb7b6dcaf2ba9f2ba9ea76c4af178ae2895e2f1787e1c3f,0x5af77ff77f9ce38e738e385c2fddc2fcbcbd25fbf7acfc71c715c512fcbcbd25f95b95d4f53b625caea7a9db12b32bcaaa7caaa7a99a9144b8e5553d4cd48a25c72aa9ea66a4512e1c385b9565753e575354ed525b9565753e575354ed48a25c05c5714512e5753d4ed8972ba9ea76c4accaf2aa9f2aa9ea66a4512e38e5553d4cd48a25c3870b72acaea7caea6a9daa4b72acaea7caea6a9da9144b80b8ae28a25dd5979ce39c75673af3ab1fb7b7b4b65e15e92e2b002e2b002ae2897017e5e5e92fc563f7bbeef7e7bf2dcaf2ba9f2ba9ea76c4af2f2dcaf2ba9f2ba9ea76c4af2f3b76bd79ce3a5795c512bdda5b6f2f2f49715c512d6ef1f8ecbcadda5b,0x2b0b96e5795d4f95d4f53b625adde6b7798d56bd8d5615efdddbd2e5b95e5753e5753d4ed896b779adde6b77af6b77a57bf77797a4b5bbcae2894e02bd256e5795d4f95d4f53b6258d5616b77af6b77a55c9795bf776b6e5795d4f95d4f53b625adde6b779585cc6ab5ec6ab0af7ef6db95e5753e5753d4ed896b779adde5e9735bbd7b5bbd2bdfbdbadde4e02bd25cbd256e5795d4f95d4f53b6258d5616b77af6b77a55c9795bf7b6bfbf6355af5ec6ab5ebdd5bf31aac2d6ef4b1aac2d6ef4b53b656bdfaf5ebd7baf7e5ebcbcbd7979],
pack [0x7a3c121b62464a92aa412aa4a9301192a4aa904aa92a4c068c68c7004c64a92aa412aa4a93052464a92aa412aa4a9305249230c14526924842002412325495520955254982924489090c00c12189192a4aa904aa92a4c149192a4aa904aa92a4c14921248cb45a28a47474464a92aa412aa4a930524849232d168a291d1c1009223254955209552549829345148e8c86c48c9525548255495260a4d168b05159a2d148d1b4691e8f0486d19255485260a492aa429305245355585664e59aaac2b3272c51c784b6464a92aa412aa4a9301192a4aa904aa92a4c068c68c7004d85848912184921224486124844089110288122c647096464709646201245aad8c4,0x3422bb565803a321a33424ba3828ac8c5a20124686860a2b2ed5948b0964503a3820124685dab28b00746436260b1b18d18d1c1a2c7474747462108009192a4aa904aa92a4c149192a4aa904aa92a4c149248c305149a49209192a4aa904aa92a4c149224484860060908c8c9525548255495260a48c9525548255495260a4908a491968b4523a3a23254955209552549829242292465a2d148e8e080491192a4aa904aa92a4c149168a474643464955214982924aa90a4c14914d55615993966aab0acc9cb1471e12d9192a4aa904aa92a4c149192a4aa904aa92a4c149a292c97051591c68e36090db123254955209552549829345a2c145668b45a348d1a4,0x830454862a1082084208249249112490d0d2492243045041041828a490d0d24921824aa90a4c149255485260a48895251482514952204a292092aa429303515914955214981a8ac89122464a92aa412aa4a93020c64a92aa412aa4a93035159259160a2aa492aa429305249552149829222549452094525488128a482292aa4293035159122448c9525548255495260418c95255482554952606a2b24b22c1455491181a118a31460c634630521b12012409269248b09648b0964c145649648e8e92c9160a44310c450c2c2325495520955254982934342325495520955254982934342040d1a118a4ba3828acd100923434309645828acbb5652281d1c10092,0x30921192a4aa904aa92a4c14976ac5dab15624d15625268908cc248464a92aa412aa4a930525dab176ac558934558949a2423218492ed58c14526924d249192a4aa904aa92a4c14956252558934558949801a18242331192a4aa904aa92a4c14976ac5dab18490ab1268ab129344862464a92aa412aa4a930525dab176ac61242ac49a2ac4a4d1218976ac6924d2490c249192a4aa904aa92a4c14956252558934558949801a1824313162c55893468ab1268d1182c2ac4a4ab1292ac4a4ab1292a44060c163468d1a2305868d0d0d1a1a1],
pack [0x1c0f14249d7dff7fdff7fdff7fdedf7fdff7fdff7fdff7b7047043cdb7dff7fdff7fdff7fdefbfdff7fdff7fdff7fdefbf6cc3f3efff1bf8c7cdfcdfeffbfeffbfeffbfef7df870e1e1f37f14275f7fdff7fdff7fdff7beff7fdff7fdff7fdff7befc3db30783c187838387dff7fdff7fdff7fdefbf0f6cc1e0f061e0e0f1636dbeffbfeffbfeffbfef7df830f0705093afbfeffbfeffbfeffbdf7e0f07cfbefc1e0f030781e0703c5092e5ffbfeffbdf7ffdff7fdefbc3efbeefbb9b6f7df77ddcdb43041e6dbfdff7fdff7fdff7fdedf7fdff7fdff7fdff7b7047043cdb60e0f0e1c3e6fc3c3870f9bf0c788e11456f1c30383cdb8383cdb822c6db6331ef6,0xb861ed983e6dc1425cb866dc1e7df7843c2c6db70f0f9f7dfb660f07cdbc3e1c1e2c6db70f6cc187cdb82849d78c0c08e08e0f1c30383838382231f37ff7fdff7fdff7fdff7beff7fdff7fdff7fdff7befdb30fcfbffc6fe6ff7fdff7fdff7fdff7befc3870f0f9bf8a172fbfeffbfeffbfeffbdf7fbfeffbfeffbfeffbdf7e187b660f0783c1c1c3effbfeffbfeffbfef7df861ed983c1e0f07078b1b6df7fdff7fdff7fdff7bef0f07838284b97feffbfef7dfff7fdff7bef0fbefbbeee6dbdf7ddf7736d0c1079b6ff7fdff7fdff7fdff7beff7fdff7fdff7fdff7befc19b4dbcfbef041820f8a124ebeffbfeffbfeffbfef7df83c1f3efbf0783c0f03078,0xe3c46681aa318e38c638e6f37e1137e1e1e37fc284fb51c71c7e7dffe1e1e37fc3e3ff7fdff7befffbfeffbdf7fffeffffeffffefffdff7fe3ffdff7fdeefbef0ffeffbfef77df7870e1fdff7fdff7fdff7fdedb7dff7fdff7fdff7fdeefbef36f0f9f7dffffdff7fdefbffeffbfef7dffffbffffbffffbfff7fdff8e1ffdff7fdeefbef0e1c3fbfeffbfeffbfeffbdb6fbfeffbfeffbfeffbddf7de6de1f3efbff11e3c308610c78423823c3424eac6dbe9bf1bf87cdbf87cdbff3efbcdbf07071b7e0f87840d034586307effbfeffbfeffbfef7df8787effbfeffbfeffbfef7df8787c78e1c30866dc1e7df7e1636db8787cdbc3e7df7ed983c1f0e0f1636d,0x3cde3f7fdff7fdff7fdff7befdb30f6cc3fbb8e1fbb9bf0a172f378fdff7fdff7fdff7fdefbf6cc3db30feee387eee6fc285ca3e6ffb661f3efff1bfe37ff7fdff7fdff7fdff7beffbb9bfeee387eee6fe6fc3e285cbdf7fdff7fdff7fdff7befdb30f6cc3e6f1fddc70fddcdf8509d7dff7fdff7fdff7fdefbf6cc3db30f9bc7f771c3f7737e14275db30f1bfe37f1f37ff7fdff7fdff7fdff7beffbb9bfeee387eee6fe6fc3e284ebd8307eee3870fddc70e11e307f7737fddcdff7737fddcdfff7b78f183870e1c23c60f0e1e1e1c3c3]]; let ends := pivots (width 7818) 15 baseCode; let startsPilot := (width 7818) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7818 startsPilot (fun x => ([ pack [0xdff7fe1eb7fdff9bd7fffffffff1544995205ce17387ffcfff0e067f3fefbf9ff7df9ff25e4a43fdf078ff8ffc793de4c43fdf1ff83c7fdebe7fff],
pack [0xdff7ffdff7fdfffbfffffffffffffffffff15ce373fffcbffdfed9fefcdfff7b6ffffff3dfc7f5285239ffb9fc99fdfc7f628573f91c9fffffffff],
pack [0x10151fc7f7bfe0f8f8f0ffe1fffcff0548203f9fff3fffc1f1d0b627ff3fbe5e381418190cc8001e7be5c58fdfc8e47cf10513cf82fff97d7],
pack [0xc7f1fddff00000002a71b3b371dfe1b0721100e15276736cc2f0c6f7f9fba894b1274cf1dfcc663d7278f90828f884183118d07d380059f1773ac7],
pack [0x9f2767dbd771d6eb7bec7e54b671764fbff15c23709a8355270edfc9e73454ee9c387593838ff7f5a2791437a0e1c838ff7f5a6ec13ce67385edff],
pack [0x5af7fe4ea6adffb9d5b654fffef1fe4fbde15c43710f8c9a3d0ed9a2f69dc36f4edabfe29e4ff7f1f2490ab7f4a171e4ff7f1f6fe924a7de9eedb9],
pack [0x1c1500000602a000000000e89b2425000a002e01030c8f000140842281021050041c18000080000e1080818e4180000801010001821401206],
pack [0xdfd6ba94a7fdabd295ffe97cff2eabb4688108c2237d7fef52f2d9ead49dd7694efaff000005b2d5a25116b754e000003b1d5a6da928e600004028],
pack [0x18040408001544995205401500280002502060103200084901810725e4a452050200800a0013de4c4620502401007dee9ed78],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 7818) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x174a00004a0e4c000137ffe2ffc4e9703000000000197862c94000000008fe7d2c9f9ffffe1ffafc387482000000017f9fdfe77bf9fdfcffbfff776ffc4e870b5000000001618315a00000000d6bfcec1d4f8610000000026d19384100000000befe0ff6b7fdffe695ffcc387100000006ff577ef7e1cbd5faf5000000001de3070e200000006ff77f07f3fbdfd5c70f1e200000006ff77f07f3fbdfd5c9fd72e5e40000000aff3dfd45c3a7082000000017f9fdfe77bf9fdfefffcff776ffc70300000cbcc1400008fbc0ba5000025072600009bfff17fe0713a5a800000000b0c18ad000000006b5fe77ddeaf7b7ef57bdbf76fddff7ddef7fbdeff6ffffff,0x4402c00000000034d7bff0020000239bffffe320704b0000000002d300e830000000001ad7ffdfefff99ef5fffb7f57be55efff6fdff7fbffbfdfffdef7fffabbffbdeffd2e2f57abd40000000077f3f71eaf57a800000000efe7efef7b38fe97dfcfff5fe7eeadbffe77bdf81fdfef75fe7fbf03fdfedff9e97dfcff8ffaff3f7f3bdefc0fef56dfff7baff3bf03ffeff6ff67bbf7ef7ddeef779a5793e1d0c2000000004da386482000000017dfc1fed6ff7fff9c60e20000000dfeaefdefc397ebd5ea000000003bc70c1c40000000dfeef7f07f3fbfab8f1c3c40000000dfeef7f07f3fbfab93fae5cbc800000015f7f3fa8b8e060000197982800011f78,0xd7bf83bc1ece0fbf0ffaf16ff0f0f410800000000ef7e077c3f1c1f7f07fdbff16defc0fef3dfdffeff9787038800000003dffe0ff8e0fbf83ff7fbb7fe1e97018000000001af7f07783937fd9c1f7e1ff5e1e87810800000000ef7e077c38b7ff1c1f7f07fdbf7e07f7ffdfff16de1c5e0e200000000f7ff83fe383efe0ffdfeedfff73ac1fb9d60fddefbfe0fffc1fffc1fff83f3dc1fdf77bbddf7def77bddefdffffff7fffbcbfff37fabbffb7fdff7ffde7bfabbffdc3a00000025e602000046c3d100b0000000000d35ef30010000018e3bf0020000239bffffe320704b0000000002d300e830000000001ad7ffdfefff8e800000097980800011b0f,0x137f9707a0c0000000]; let hi := pack [0xc015c003b5c033000ec8001c00380001800e0000000406000400c00000040002d360200001e00003000000600000020000000804000002004000808003a1501480e10a40289c58080310a80522940113000020c1c0010601028000003000000201019000480000194a0020008060000000002881001e300000081c0010602010001006000000000880c80000202a10000006000000100880c80000202a3602000000c0000004000200ba30000006000000200000008040000010002008080000187000034004380007043e00ae001dae019800764000e001d0085a40708021544e04540188042a914a0088200500080028004009020008200000000001000000,0x30c3800000000cb28400631c0005c64000018c087940e0802199d2ce0038e380000006528002000002610a000480a801aa10009000080000400000000800054000401002d0c000002070000000800000c0000040e000000100000000800701680010002000014240008042030000000a00004060000000001680010070010000004021018000a1200000500040600000000098040000002000006528600004183883000020500000060000004020340009000000400100c0000000005102003c6000001038830000402000200c0000000011080d000000542000000c0000002011080d000000546c0400000180000008080001740030e00006800870000e087,0x4060410130b00000000e100c0000060e00000000080c08200e1a0000000000e12101800040000000060000c61c0000000000000070d0000000000400180000c00e00000000080c0820688026160000000180000060e00000000080c082070800e1a00000000080c000000000e12180003187000000000000001c34000000000100000c5260022930000000000000000000000000c21a000080000002000000000000000080004100008005400048020080001840540002200c380005a0021c000390000c30e0000000032ca108e38e0001e71c40631c0005c64000018c087940e0802199d2ce0038e380000006528002000000030e00016800870000e400,0x688060000600700000]; let ij := (mergePlanes (inflate 6215 3180 (minus lo hi) (lookup2 3180 7 830 6 [ pack [0x13],
pack [0x28],
pack [0x0],
pack [0x7f],
pack [0x5e],
pack [0x2e],
pack [0x56],
pack [0x1]] [ pack [0x22],
pack [0x1f],
pack [0x22],
pack [0x1d],
pack [0x1e],
pack [0x8],
pack [0x1a],
pack [0x5]] [ pack [0x1e81ffff6ff3c44020b21e47f7de8b84ffffe04920010000201e3a020fca4e0e1ffefbed9ce207df6ce7105fe661fc1f6dfff106b80d3b9f87ebf9ff00fc30bff0cfe0fb6c3ffe20d3b9f87ed7017f3fe3f00617fe1fffff967f9f3a99fffbbfccffde064965cff8cffdfccf7efb673fe33e0ffdc207e3b48cf83ff7081f9feccc0c0e1fcfddf307ff600fc1ab7ffddff331f0fb683f83ffffcce1034ee7081c1fe03f9fffffffffffffffffbbfccffde0624b3532e7fc67fefe67befdb39ff19f7fee1003f1ba467dffb8400fcff66606700fe7fcce1034ee7081fe0383f9ffffbbe60ffec01f8356ffffffffffffffff83fffe0f33ffe4fffc9ffc9fffffff,0x823ffc8ec1e7f2200ffd00ffe43f141f9f2413fc2a1f8f110000924fff106003f3e493c127fffff23b079823f91007ffff90fc50500fcf9209fff800024902a1ffe20c007e7c927824ffffff33fe67839800a490c005249fc013fcf94bfe4fc8027f038703870010384fca0fffc381c5110fc9279eaf03c0911e71fcc3d03fffedfe7888041643eaf03c0911fe6],
pack [0xc004038ffc79aa545420a647041eaba4dfdff79259d14b3a297f5d72bf90bf581ff60bac2d24105d616f30d7e2820c1e4e7f92095a1c5da78c3ab3f9633cffed1fd060f2705ffe61c5da78832b435e7fecf31ffffbfed0c796531f0f9b1ffdcfed187e96926cd3fad6863f9b0aeb0b4feb431187c60860b4ad0c461f18213bf3ffef3e6d7feefb89c060100103a3fee3fbb200f2700205ff9fede307176f183c2030473fbf1ffa7fb43d23ffdcfed187e96c935f3669fd6fe39fcf82f585a7f5b18c322046603a56c630c881199df9fff7933ff9fed22071769103830486328aa3dc771000002002070ffe9fff0f4da687807f9e09333be4943c833c93faf7ff,0xd451fe50c4ea7c0453ee911fea4f2427ec492154f567bfaab24b24b8ffab0a2cfd892ffe0aafc7f94313ad45ff122bfe3fa93c90e91fff2499be7b925c92cf563ff56d45fff925ffe1dffb6701fe67a2c28b492ed45e497ffd6698f992980fc9449ffc48444845327c9f9099bfcc261faabf925f7f57b3c24a2f7a0ed80080ffffff354a8a8414351b0424a2076],
pack [0xc10407fffffdbb5c5d24e7fb0c3ffdef27f7f60051756e2eaddf99dae680a7d1fffbec3e4eea0f61f2714077c682001e4efff5001c2e99dc902ef1ff42e4babffc5000f2704ff280e99dc9420385d63f2b921755a79f61c3fc6f860afdf8f9b9ccc05f270066ee7cefc53c8ffb0f93b9f3a22c044804c7cfce88b01120131efd1e4e225fc1ee3b880000100103bf1eee7b9200f2700205eef3cc2403a67120045820a308ebf1fb9ffc3d3f1f9b9ccc05f2700315fb767e73421e45fb17c9d9f9c1602e500833cfe70580b940208f7e8f277226a79cce503a677280020b8871ffffddf71380c020020778fee7ed0f4edfe7d61a1f51fe3eff1b3eb03ea3ff3bff,0xfc5f1f7605abfe6d77fc62f8f1b9501f9e00d3fca1dcafcceb6e00af8fceeebbf7c02beb07fffe3dd816afc53e26b9f7e3c6e5404623c60060ebcadb70028a1de3f9d1d71eb0057d4075fdbff3cf83ef7bae802b1d70015fef437c31077e4301d817fc0088008ad998068060eac8442fcce680534351b47f6e2ffe0ed8208071ff8fb76b8ba49df57b7ff6e2076]] [ pack [0x1841020822080800021220104410100000208254e9951cc064fa603278019800c7c80dfdfb893963fcf021e04e58fcfc0878100837dfd78ff8e63ffe3cde05e979bcf0c9f032df901930426ffb78fdfc731fff1e6f02f49b7e803cde4c1098e1c523a3104000],
pack [0xe551bd742a8aea80ea2a3bae8515d501e289afaebffebfd000d860a06c300000800147c0e02045143600104220850d8020109020e8681fc70a01a3a9a0683c1841e404c800a143200041900029fc70a000d1d4c8341e0c20f18001020264000a7ebd123e9405c8a],
pack [0x210800000810401030490000010080206082210000001400fef279f1793cf815b3eacb83f000002220983003d04088263000f4100000080000400401000100007a008401021100000600420404400004020200800080003d0000180142008101101022001297a330]])) (inflate 6215 904 (minus hi lo) (lookup2 904 15 61 10 [ pack [0x67e1],
pack [0x2cfd],
pack [0x6740],
pack [0x0],
pack [0x5c28],
pack [0x16f],
pack [0x28],
pack [0x7fd7]] [ pack [0x2b],
pack [0x8a],
pack [0x389],
pack [0x0],
pack [0x11b],
pack [0x3a1],
pack [0x59],
pack [0x26]] [ pack [0x42002108008409408900790401e40f9408c8218f81d05a99eb367ddfbf77ff13c0ffe6fdbf7efffffffff1bc0fff7ffc08127029122378e217fc7c2ff800c430100041082841082c99bf7efffd86045dfc1d00c0081008600310ff01000401820c10801b7dfbffffffff80c00810087261],
pack [0x4100d904037406bf7080780201e08f8a0176021fe7f9da99eb3605c38473901200302e0412320a74cfb90e81c0019024000269d6f020904009c87007f9c7c47fffffff1ff8fcefec99810206318400227417fe9f87cf87a71f11c843823d23831cc08017a4c88102000480800000003e6b],
pack [0xb10002c8009b88c09880780401e48f8c0980029180f0256614e9832040ca0008000019027fffffffc80001a00303f0678003a079122c974209c8740001c7c4743033d21830c4101366408100024420a274330080000000271f11ff43023d23831c4180377fff83060c678080000000226b],
pack [0x4300250c008409e0898021260084041e08c927efe7d981020020010000420004230008000081001004a0004230008003cc03e9a9123198431918063e4000c43418005108284e180102000000000624e6443581e0783078600310c841800501820ce1803382040000000008e23912387275]] [ pack [0x1e8ec00d4a836ed0],
pack [0x100b0f74279a440],
pack [0x71801088881010],
pack [0x800040000]]))); let yx := (inflate 6215 904 (minus hi lo) (lookup2 904 3 222 9 [ pack [0x0],
pack [0x7],
pack [0x7],
pack [0x0],
pack [0x4],
pack [0x3],
pack [0x0],
pack [0x6]] [ pack [0x180],
pack [0x7f],
pack [0x13],
pack [0x1ec],
pack [0xf5],
pack [0xb1],
pack [0xb4],
pack [0x14a]] [ pack [0xf30023cc008f8ffc8180790601e40f9e087fff8f81d07fffffff87e3c4fb9c1bc0363fe67fffffffcfb901a00303f067fff7e007f22d9f4019d8703ff800c43f01cc7d01e804f87ffff1f327b3c624e670347fffffffffc71f11ff42823d230318c18036ffff83060c678fe3f9f3ffdfff],
pack [0xdc0003700e1f780006e0001b800037f7dc7c985601020020000000000ce5ff0600e00081001000000e43f0000003f7f78606f0319843191806160000c43bd7cc6c0fe072f7c102307021800020e640317f3ff7eff7871f11c00fe23c22e317a178358204000000000f23f1e3f79d9f]] [ pack [0xfffb00001ff600def8400000001e47c7e79ff800800087fffffc00],
pack [0x200007e007e003837bc78020458069c0000000001d01239800000000],
pack [0x2001000200b5804000400017000000000000802000000003f4],
pack [0x1]])); Veto.mk 6215 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 2131 3 333 4 [ pack [0x6],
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
pack [0xc],
pack [0xc],
pack [0x8]] [ pack [0x42088bc04d70cffc0310445a122ffffc022108b88ab7fffc8110845e053583ff8022188b4245222842108000f1ff8045ff8111fffe8002008bfc000ff0223ff80040bffc002008affc022ffc088ffff40010045fe0447ff000817ff8004011584ffc0310845cff8042188b86258145c46128a00fffc0400027fffc0c0402317ff06221137fc068022fffe062211323ff818884493fe06221139ff008bfe044f822f844bfffe0110045ffff8010289f7fff81008047187fe11a135ff110482fff8000204ffff8100c0462fff04231137fc0011a2fffe042311323ff8108c4493fe04231139fff81008047187fe0117fc089f045f0897fc2131abfe22420500c0,0x7fffc042088b8856ffff9],
pack [0xa6a9a8a04df604003d39cc47312a8000fb62d88a40ef40007d354d450277d02007a629cce6255a22c5314800000006cc50055100007db62d88a03f0080aa2001e7078b007b62d88a003662802a880003edb16c4501544003ce0f1600f6c5b11480807d39cc47000fa629cce0a040005400100a058007c62602000028c26120800047ab116407c7e623800147ab116800051eac45c00147ab116000d88e015458632855480007db16c450000ed52a89160005184c24000403b9b33400912488000fa6030400005184c24108004623d56407d311f380014623d5680005188f55c0014623d5600005184c24000401b11c02a8b0c650aa90077339a80122425122db,0x4000fb62d88a40dec000f]] [ pack [0xe803a00e807401d002c00001c06100703081d1b000c881c102040001c2801400c410b02040800008400],
pack [0x80028008002000800400000000000000000002200000000000000000220000000000000010000002]]); let marked := pack [0x400000000000000008000000000000000400000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000080,0x80000]; Trim.mk 2131 [caps.take 5,caps.drop 5] (inflate 2131 1275 (pack [0xffdff743fb28f3003ffeffba5edd0000fffdff74775480007ffeffba1faca7c007ffdff74bdbaddd7bdef7fff0e007fba007eee0007fffdff7403fff00fddc01fffbf4007ffdff75003fdd003f770003fffeffba01fbb803fff7e800fffbfeea7b007ffeffba300fffdff7479da7eba3b9ed75ff0007fffffd80003f7fbfdce800fbddeec807ff7fdd0001fbddeecdc007ef77bb6c01fbddeec600ff7401fbb07dd07bb40007ffeffba0000ffeff76080007eff7fb8e7803ef5eca00eefb7d000ffffffb00007eff7fb9d000fbddeec807ffefdd0001fbddeecdc007ef77bb6c01fbddeec60007eff7fb8e7801fee803f760fba0f76807decf5401ddbdfaff3f,0xfffdff7477a90000f]) [ pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffff7fffffffffffffffffffffffffffdbf5edfaf4c3ffffffffffffbffffffffffffffffff9ffffff7fffffffffffffffdffffffffffffffffffff7fffffffffffffffffffffeffffffffffffffffffe7fffffdfffffffffffff7ffffffffff7fffffffffff6],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7ffff7ffffffffbffffffffff7ffffffffbfffcffffdfffd7fffff1b5dafcffbd9ae0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffbffffffc6ddffffdfef633fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffdffffffffeffffdfffffbffffff1b7fffe1bffe36ffffc6dffff1b7ffffffffffdffbeff7fffedfff07f3c],
pack [0x7fdffffff3feffffff5fffc6ffebb5ffbffffffffdffffffffff7ffffffefbdffef1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1bffbffbfffffbfdeffffdcffdfffffeffffffe37fdff0ffefc6ffbff8dff7fe37fdfff7fefbfdfffbfffffffffffffffffffeff7f3f1ffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffb3e7],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fffffff3fbfdfeff0a9ffffffffebfffffffcfeff7fbfc2a7ffffffff57ffafaf5ffffdfffddffffffffffffdfffffffffffffdfffddfffffffff7fffffffffffffffffffefffffff5ef7ff7bffebffbfef7fe7e7bffffffffffffffffff9ffffff7fffffffffffffffdfffffffffffffff9f9eb7ffffffffffffdfbdff9f9effffffffffffffffffe7fffffdffffffff9f9eb7ffffffffff7fffffffffff6],
pack [0x1c6e366f40e371b37d601c6e36bf6071b8d9bd038dc6cdf580e371b5fbffbdbdffff1c6d8da38e371b71dd8da5efef071b8d9c6d8da38e371b63697bfbc1c6e3632071b8db038dc6df73f7b9fbffc0c5c76823a3b502346d030e360468d9e08d1b382346df1b6361b0da071b8d818d8d808e8eddeaef7ffbea038ec5a08e8ed408d1b40e361811a36782346ce08d1b608e8eddfc6d8d86c36abbefff7ab76d],
pack [0x5f7fbff1cfffffffcffffffffffcff7dfeffc73fffffff3fffffffffe7fdbcfcffffff7fe6b76fbfdffcdba6b735b5b7dfefff7fe6b76fbfdff9adcd6d6df7fbffcdffffffdffffffeedce96e74ffffffffffff7f6fffefdbffffffffdfb77ffbf6effefdadff9adffeb77dfeffcc6a6b7ffdfdb697fff92d5ffffffffffdfdbfffbf6fffffffff7eddffefdbbffbf6bffdfdb697fe6b7ffaddfffe4aafffff],
pack [0x2aad56dffd556ab6ffffeaad56dffeaab55b7ff555aadbffff556ab6fff37ffffffffeadbffe9556ab6ab77ffeab6b7aab55b6adbffe9556ab6fffaadadeaad56dfeaab55b7555aadbbffbfffdfbfd5aeaddffffffcfffffe56b56dfffffcffffff9ffffff2b6fffb6ffeaab55b7fffffffffffffea214fffff555baf7ffffff3fffff9556d77fffff3fffffe7fffffdfffffffeadbffedbffa8a23ffffccdb],
pack [0x165b2dbfdcb2d96dfebfd65b2db75e596cb6ff72cb65b7fafeb2d96dbafff77777fffe5b6b6e4b2d96d96eeb6e58d8c596cb6e5b6b6e4b2d96dadb96363165b2dbfe596cb6f2cb65b7fffffffffffcb5e5bbacdcddfecd9b72d72db59b36feb366dfacd9b796dadb6db6e596cb6d6b6b6eb37377fe55abadebf2cb75eeb37377fb366dcb2daed66cdbfacd9b7eb366deb37377fe5b6b6db6db9555eb5dfffff],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2131 12 (marked) [ pack [0x1dd],
pack [0xfff],
pack [0x1],
pack [0x0]]),(inflate 2131 12 (marked) [ pack [0x0],
pack [0xfff],
pack [0xfff],
pack [0x0]])] (inflate 2131 12 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0xfff],
pack [0xfff],
pack [0xfff]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 856 147 (pack [0x80000e700001cf4000fc00003cc00003cf0003fff700080100004040200100080040080002010008007c003000dff7fe0004000060000c0040000600018000c0040081020000100001700003e0004001000200003800030010000180006000300003e0020040810002000f]) [pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7fffffffffffc000000000000000000000000],
pack [0x7ffffffffffffffffffffff00000000000000],
pack [0x3ffff800000fffffff8000000],
pack [0x3ffff80000000000007fffff8],
pack [0x7fffffffffffc00007fffffffffffffffffff],
pack [0x7fffffffffffffffffff],
pack [0x7],
pack [0x380007c0000ff800007fc0006],
pack [0xfc780007e3c007],
pack [0x7ffffc00000007f0003fe0000078000003e00],
pack [0x3ffffc0000fc0001ff00007fe00001e0],
pack [0x7ff803ffc03ffffffffe1f003e7fff81f3ff9],
pack [0x7e07fff03fffc7fff821f0f001ffc1800c1f8],
pack [0x300000300000000000018000018],
pack [0x1fffc0fffcff8000fdfefffff803e7fffe07],
pack [0x70e20311880056731802b198],
pack [0x307e2d8182df8],
pack [0x4104030c202e0001070806480000007054005],
pack [0x30c30082101980c004c681070a80000800005],
pack [0x2f4002f403efde801e0f6818000640c002],
pack [0x6dfdcaefdcb561b2dbde0f09fe181e1ff1e60],
pack [0x820284102805020800040204000800200000],
pack [0x7fb5bbfb9bb2ed1a7aac55242055c94100950],
pack [0x165a5534e54f9a451573badbdfabf6beff6af],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7df7fbefbfbfffffffffdfefffffbdffffdfd],
pack [0x7ffffffffffffffffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffffffffffffffffff]]; compactArchive 11 856 [rows[0]?.getD 0,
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
0,
rows[12]?.getD 0,
rows[13]?.getD 0,
rows[14]?.getD 0,
0,
0,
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
rows[32]?.getD 0,
rows[33]?.getD 0,
rows[34]?.getD 0,
rows[35]?.getD 0,
rows[36]?.getD 0,
rows[37]?.getD 0,
rows[38]?.getD 0,
pack [0x3c3c5e08e0400000000001e2f047020000000000000000000000000000000000000000000000000064c8000000000000000000000000000000000000000000000000000000000000000000326400000000],
0,
pack [0x780103af002074380877c004003c004000f8200b800000000000000000000007c13e17e010000e20f107820e08101001c003c0041c0303043c0181c03070300000000001e0020f80200f0020101c3018f801e0020780c0e10f8060780c1c0c0e00203f89f10d1af8f1e0e5],
pack [0x7808000f0100007c4003e020743e020740711d660f827c2fc02000001c41e20000000000000000000047101c40004043e003c0203c0c0e203e0603c0c0e0c3f13e21a341f0100701050e0102f938f1607001e01007030188078180703038301e0100000000000048c1895],
pack [0x4000000000000000000000000000000000c3f10000000000000000061f8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0xc660434ccf8a0026224b31810eb39f1400c4892d5be796393308a32331a219173cb1c99845198d10c8b248892200200bb9db33c79222a691331151222a492a38cb19000198c08c4c082cde3c1c0a688ce6ed99e3cc48a9944c6454448a924a8d9e3c1c658c8000c44b1450],
pack [0x805de5f00e7cbf003f5401779bc01cf9bf00fd53e00438230083c0406001007821c118041e03000803d40fd03f7ddef601b0033f003ff01f801ffa03ff81ff409c13870e00bbc00bbcd019f96041004200d8019f880ffc07e007fe80ffe07fd019f9604e09c38702200227],
pack [0x357a3012a9046a11a13aade8c02a5208e93284e0b093499f2a6c7bdbfd7fc58c9a4cf95362dfebfe2c4120448104204a24008cb169997c4088ccbc99972497a624cfd1fe563463377f22258a0b64d6ff90006458bb265f4023132f3265c925e2458a131267e8ffb316cffa],
pack [0xabb7fef975ffdfcd5fadcadffddd2bffdfa97ebc1e5afd549d5fd6d68affb7fad7eaa4eafeb457fdbffbfffffffffffd57766a68057417ffe6ba0b77419241557ea4ffa3656ffaa2c6f99345e2bfc5205dbb5334029d05ffface82edd06490593345eabf527fd129fea102],
pack [0xd88feff712fdfffadffc563fbfc4e5fbff5f7fffff2dfaef44b7cdede61f6af96fd77a25bf6f30fb57fc97f25ffffffecafdd5dffecffd2fdd67feccffffffcbfd7faf5eabdfd5ddfdf76efbf5fffbff2b7eaeeffdf3ff2bf5b9ff9b3ffffff6eefbe5febfd7af5fff7fff],
rows[39]?.getD 0,
0,
0,
0,
0,
0,
rows[40]?.getD 0,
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
0,
0,
0,
0,
rows[47]?.getD 0,
0,
0,
0,
0,
pack [0x7ffe040fffc0813ff003fff8103fff8102ffc0000affc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc23fc1ff069cab1ffe3fff81ffc03f83ffe03ffc0ffc07fe3fc78f1fffc0fffc08fffc15fe03fe0fff1fffc07ff00fe0fff80fff03ff01fffc15ff1fe3c78ff01ff00],
pack [0x8001e3f0003c7e000f7c00078fc00078fd003dfff00038030003c040600f007801c018001e03007803d403c00f14344e001000070003f4078001f8003f003f001c03870e0003c0003c700038201fc01e000800038800fd01e0007e000fc00fc00038200e01c38700fe00f7],
0,
0,
0,
pack [0xffffffdffffffbbffffbffffffbffffffbffffefffffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffffffffffffffffffefffffdfffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffd],
pack [0x8001e3f0003c7e000f7c00078fc00078fd003dfff00038030003c040600f007801c018001e03007803d403c00f14344e001000070003f4078001f8003f003f001c03870e0003c0003c700038201fc01e000800038800fd01e0007e000fc00fc00038200e01c38700fe00f7],
pack [0x7ffe1c2fffc385bff087fff8707fff8706ffc2100fffc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc2bfc3ff0ebdbb5ffeffff8fffc0bf87ffe07ffc0ffc0ffe3fc78f1fffc3fffc39fffc7ffe03fe1fff7fffc77ff02fe1fff81fff03ff03fffc7fff1fe3c78ff01ff0a],
pack [0xffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7ffe1c0fffc381bff083fff8703fff8702ffc2000fffc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc2bfc3ff0ebcbb1ffeffff8fffc0bf87ffe07ffc0ffc0ffe3fc78f1fffc3fffc38fffc7dfe03fe1fff7fffc77ff02fe1fff81fff03ff03fffc7dff1fe3c78ff01ff08],
pack [0x7ffe1c2fffc385fff087fff8707fff8706ffc2100fffc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc2bfc3ff0ebdbb5ffeffff8fffc0bf87ffe07ffc0ffc0ffe3fc78f1fffc3fffc39fffc7ffe03fe1fff7fffc77ff02fe1fff81fff03ff03fffc7fff1fe3c78ff01ff0a],
0,
pack [0x7ffe1c2fffc385fff087fff8707fff8706ffc2100fffc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc2bfc3ff0ebdbb5ffeffff8fffc0bf87ffe07ffc0ffc0ffe3fc78f1fffc3fffc39fffc7ffe03fe1fff7fffc77ff02fe1fff81fff03ff03fffc7fff1fe3c78ff01ff0a],
pack [0x7ffe1c2fffc385fff087fff8707fff8706ffc2100fffc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc2bfc3ff0ebdbb5ffeffff8fffc0bf87ffe07ffc0ffc0ffe3fc78f1fffc3fffc39fffc7ffe03fe1fff7fffc77ff02fe1fff81fff03ff03fffc7fff1fe3c78ff01ff0a],
pack [0x7ffe1c0fffc381fff083fff8703fff8702ffc2000fffc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc2bfc3ff0ebcbb1ffeffff8fffc0bf87ffe07ffc0ffc0ffe3fc78f1fffc3fffc38fffc7dfe03fe1fff7fffc77ff02fe1fff81fff03ff03fffc7dff1fe3c78ff01ff08],
pack [0x7ffff80fffff003fff83ffffe03ffffe00fffe0000ffffffffffffffffffffffffffffffffffffffffc3ffefff800001ffffffffdffffbfffffffdffff7fffbfffffffffffffffffff0ffffe1fffffffffffffffe7fffeffffffff7fffdfffeffffe1ffffffffffffffff8],
pack [0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
0,
0,
pack [0x7ffe042fffc0853ff007fff8107fff8106ffc0100affc7fcfffc3fbf9ff0ff87fe3fe7ffe1fcff87fc23fc1ff069dab5ffe3fff81ffc03f83ffe03ffc0ffc07fe3fc78f1fffc0fffc09fffc17fe03fe0fff1fffc07ff00fe0fff80fff03ff01fffc17ff1fe3c78ff01ff02],
pack [0xffffe7fffffcff3fff7fffff9ffffff9fffffdfffafffffffffffffffffffffffffffffffffffffffff7ffdfff7dfefffff3ffff1ffff7ffbffffbffffffff7fffffffffffffcffffcfffff97ffffffefff9ffff8ffffdffeffffeffffffffdffff97ffffffffffffffff7],
pack [0xffffe7fffffcff3fff7fffff9ffffff9fffffdfffafffffffffffffffffffffffffffffffffffffffff7ffdfff7dfefffff3ffff1ffff7ffbffffbffffffff7fffffffffffffcffffcfffff97ffffffefff9ffff8ffffdffeffffeffffffffdffff97ffffffffffffffff7],
pack [0xffffe7fffffcff3fff7fffff9ffffff9fffffdfffafffffffffffffffffffffffffffffffffffffffff7ffdfff7dfefffff3ffff1ffff7ffbffffbffffffff7fffffffffffffcffffcfffff97ffffffefff9ffff8ffffdffeffffeffffffffdffff97ffffffffffffffff7],
pack [0xffffe7fffffcff3fff7fffff9ffffff9fffffdfffafffffffffffffffffffffffffffffffffffffffff7ffdfff7dfefffff3ffff1ffff7ffbffffbffffffff7fffffffffffffcffffcfffff97ffffffefff9ffff8ffffdffeffffeffffffffdffff97ffffffffffffffff7],
pack [0x1800000300c000800000600000060000020005000000000000000000000000000000000000000008002000820100000c0000e0000800400004000000008000000000000030000300000680000001000600007000020010000100000000200006800000000000000008],
0,
rows[48]?.getD 0,
0,
0,
0,
0,
rows[49]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 66 67) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xb323d6c748d5474c7457e3250aa8c128f929d6a342eba9638d1a355d77dd4e6b17beea7358bc6095250aa9641297f5bbb9ad5c693b0ddb5b33a96d4edb3ba5ab2b62ef16d2e56cbb7ad7d8734ad59667d8b610ef89947ed9667d1e547b65da2da5cad9771c68a6ac54a76d4adb62d843b62651db62a53b22c146b62ec21d2e44cab0e5111128968e2512e443362ec21d2e44cab8e2442222424c8b128960211b4b7a5b7ef4eff7eecef86ce69b4dacb9cfb16d2dbfcc9aa3de62fd9667b2ccfdb7ac4b1c691a46abe8d1f47696dfbd3bea446638d0aa9b26225094f86a323b16e8a2a3dc451dec59ebd8c1aa34c62fd8a94f8a3445f6aebbe477dd4e6b176d2d,0xcfddb956deb33f62ed0916f2b2c7de5658fb4b0d6647ad9e4d68e99e37e3250aa8c128fc51a22dacb9cfc8b63ec7b8e3a9557ddf7539ac5e304a928554b2094bf5a5b0d66a3fbff99354cf798b76e3518d2a6da8b33db610ef2b2c7de5658fb4b0d6647efcc9aa3de62de3250aa8c128fc51a22dacb9cfc8b63e8db8e3a9557db6b66752da9db11476edcab6f599fbb72adbd667ee147795963ee2ca3ee228f5b3c9ad1d33c6fc64a15518251f6599eb2e73f4763ea342db8e3a9557ddfdaaedeb33db5b33a96d4ef57b6a6f3db5d4de7761b2a3ebe34532a342dadd14ca8ed71328dd86b323bb57ac71a46aa17a9638d1a355bbec6d3358beefb1b4cd62fb86,0x9b4dacb9cfac4b1c691a46abaefba9cd62f7dd4e6b176d5bcf6ded6f9faf6aedd5bcfd2e56cbb8e695ab2ccfba29951dae2651bb6fde9d78d9cd369b59739feffe64d533de62ddb5d8da66b16deb4d95eb63a46aa3a63a2bf192855460947f9fb2ccfd4b1c68d1aaebbeea7358bdfdaaedeb33eb5aa78aaa2e8d429a1574b6c451db5eedbaefbff99354cf798b76e3518d2a6da8b33db70a3ba29951dae2651bb6975a6cafdf993547bcc5bc64a15518251f6599f56263a31d2bda3a8ed1b71c752aafbaee7565ce94e2beb0d923a76cceedcab6f599fb17795963ed2eb67935a3a678df59739fb1f63d267efba9cd62e1b2476c451d86b351f1b39a6d6dacb9,0xf8cb18292296daafaf8d54db8d2b6b75537a7b5d4de776d57b62651db5c4ca3765a6caee556b1c691aa95756271a38d2b77d8da66b17ddf63699ac5f72d36578d8e34aa9b58b4d3f192855460947dc695d60a35d589c68e34aebbeea7358bdf7539ac5e304a928554b2094bfadddcd6ae349d86edad99d4b6a76d9d92d5cb696f4b6fde9dfcff999f2d9e4d68e99e37da5b7f993547bcc5fb3cdfcf9fa9c5de7d6258e348d2355f4772dd54f4fb4b6fde9df562731948d54720c6508af96932bb88a3bd8b3d7b18354698c5fb1d2bf4f14688bed5d77efba9cd62ecbb6bf5baedbd5ee5dd5bcfebd56ab5c6ca8f7c4ca3f6dfbd3af1acc8ebb1b4cd62dbc6ce6,0x9fa9c5e99e37ec54a6db8ad4b53eefdd673ae2f6d6ccea5b53b2b72ef96d2ed6cbb7ed7d9735add9e6fdcb699efa9bcfed9e6ff3ed4fb65db2da5dad9775c6aa6ec74af6dcadb72da67b6a6f3db63a57ba6c94eb72ed33d2e54cab2e7151538b79ea716e547372ed33d2e54cabae34522a342ce9b538b60a31b9772b7ab6fa9bcfed95bc5b6abdeb5f6f2b2c7da5b88a3dbde9d78d66472d9e4d68e99e37fbff99354cf798b76ed4fb63ea717b715a96a7dc7adaa9677dd4e6b1765db2dbd5b75537a7b6e56db176abdb1328edb4b71147b7bd3af1b1c695536b169a7cb4995eaeb18354cd318b76f4f60a35b1529b20c6508aebad9d4dcefba9cd62f1cda998,0x4a15518251fcfd3da9c5f56263a31d2bda36dc56a5a9f71db6aabb6a9669f1b977b5be7e5aa574ed99ddc75675c5fb4b8d9cd369b59739fe7e99e37ec7a8dbefba9cd62ee5da9a6ded6f9fbdadf3f2d52bb6228ecb4daafad9e4d6b3a678dfbb8eaceb8bf6965a6caf5b9c9d51a738df8c942aa304a3f4df3f8a3445b4cf1bf63db8ad4b53eefba9cd62f18254942aa5904a5fb4cf7b5be7ef6b7cfd696cb4daafeffe64d533de62ddbad4706a99d238bdb6965a6cafdf993547bcc5bc64a15518251fa6f9fc51a22da678dfa36dc56a5a9f6dad99d4b6a774e7bdadf3f756f3f6c451dbb8eaceb8bf771d59d717ee228f1b39a6d36b2e73f192855460947f3f,0x63250aa8c128fb1f8c942aa304a3fad366ce6dc755761edad99d4b6a7488ce3250aa8c128fb6b66752da9c8db664b54baf75aad75b6abdf5379fdb2edaf56ebb6d57b1771651f6fde9d7ad36575d8da66b16deb67935a3a678df589638d2348d575df7539ac5efba9cd62e976b65dd735add9e6fdd54de9ed75379ddb62ca3b6f2b2c7d6b576e2ca3edfbd3af5b3c9ad1d33c6ff7ff326a99ef316edaec6d3358b6f1acc8f1b1c695536b169a7e3250aa8c128fb3cdfb1fab138d1c695d77dd4e6b17bf759ceb8be35d338ad14eaaa2952a5dd39eeaa6f4f6ba9bceedb1147697f36cbbeffe64d533de62ddbad4706a99d238bdb6971acc8fdf993547bcc5bc6,0x8b4c487bdb1bb1f2172543b6eaf757b5b3eeaf6d7ab6ed4ede7d45699951ef6d894ca396f3f2a3b6c5b4bb4bb4bb1562ad2b6158c1428a840286e28d117e546c0a45b55ef5afb795963ec2b615b4aade56cb1bb0575750c18aa98a4306e3b6c7d8dc85c950edd7b18354698c5fb7ad366ce6dc755761f9f699ee5dd5bcfcb54aed97771d59d717ed2c36734da6d65ce7f9fa678dfca8da8dbefdd673ae2f8c942aa304a3e1b2477a5ddb956deb33f610ec5dc5947da596cf26b474cf1beb2e73f63f2a36933f7eeb39d717c64a15518251f8c942aa304a3fcfe3250aa8c128fa64e7ad366ce6dc755761edad99d4b6a78c942aa304a3edad99d4b6a7236d9d2d,0xb76dd5eca6c485b4aade56cb1bb9772ef2ef57bf6beded6f9fb856f58b4d697bdb1bf3fa57654bb6e555d26dd5eeaf757b0ad8579f515a66547bdca8edbabdd5ed6cfbabdb5eadbb53b79f515a66547bdb625328e5bcfca8edb96f2ef2ef2ec558ab4ada563250aaa304a3b8e3455f951b46b36f57bf6beded6f9fb0ad856d2ab795b2c6ed15d5d6306aaa6698c5b8edf3f6376372d47b6cb6eaf757bab6d6cfb4bb6bd5baedbd6becae714ca9c5b77c4ca3f79f538bbca8f6cbdd5eeadb5b3eeaf6976d7ab75db72aaec68a6628d116edd5d68a65346ede7e28d1175d3ae53975b76b5cb76dd5eca6c485b4aade56cb1bb1762ed2ed57bd6bede5658fb056f4,0xf9fb176abde5af762ef2b2c7da5969b2bc6b323be98a9df7ff326a99ef316edc6ce69b4dacb9cff3f63f564e71ce6eea36fad9d4dcfdf67539f7ac5e3250aa8c128f825826096c7d9b3444478c942aa304a3e56c978d923b65e3548e4116b1cd26b5b6f564cf19e6fd843b8a7795963ec596cf26b474cf1bf564cf19e6fd8f828da4cfdbdceb39d9ae2f08b4c12cb3444479c3cfe7ef474e9d5d6306a99a6316eddfbace75c5f56c60d51a6316fadb3b73abb1ecb6eaf757bab6d6cfbcbb6bf5baedbf6becae754db9cdb77d4de7f79f739bbda9f6cbdd5eeadb5b3eeaf7976d7eb75db72aaec6aa6e38d156edd5d6aa6db4eede7e38d1575d3ae53975b76b5c,0x3c96deaf7d6bddcbbdadf3f62e1b2a3dc53bcacb1f6961acc8f5a6caefa62a77dffcc9aa67bcc5bb75b3c9ad1d33c6ff3f63f52ce71a76ee933f1eb6ad67efb3a9cfbd62f192855460947c9725be7ecd9aa6a795c64a15518251fadd6f1ab2e8d43686ba26e37b4cf79def6b7cfd92f5aa576cbd6995c822d639a4d6b6deac99e33cdfb161b39a6d36b2e73fcfeac99e33cdf828da8dbe9edb55db6d599e537b92d866a9a9ee5da6796daaf7b5be7ec5d8bb55ef5afb795963ed2df114765a6caf1acc8f1b39a6d36b2e73fdffcc9aa67bcc5bb7cfd8f828db715a96a7dd6cea6e7efb3a9cfbd62f192855460947c22c2308b63e8d9a2223b972db55ef3bded6,0x2536e5deaf7ed7dbdadf3f62ec21c36547bcacb1f696f88a3b0d6647ad3657ad9e4d68e99e37fbff99354cf798b76f9fb1f051b71c752aafb8f5b56b3f7d9d4e7deb178c942aa304a3e5394df3f46cd535],
pack [0xdebefd567a9dabf5679d4e69d3b5db4fab4f476a7b63772ba9eea76c7db7b6fefbedbdb7f7d9cda669d3b4e9b4ed3b736fceecf2deded7122ab55c4ab222d56ebbdbfadcdebecfa3d59d1bd67d8ebbbaf6fddffa753ba8ebbbafffe7b3d7f1b9bd7d9f47f54ed475673a78a383dbf77fe1d4ee83ab39d3beda7a3dbfbbfdeb7cfa37af9f1d7ef7ffafdef7773dbfbbfdeb7cfa3fab67a3ab73cefbd7ef69bb1eefd77ae5badabd7bafabd5ecefabf5ef7aedfbbd72ebd6d7b75f56bbbaf7fff76ee5795d4f53d4edbfeedffddeb96eb6a499d2ba9d3b57b2b69da7abdcebeedf8ed73d77efff56f7c60ab56d7255f56ace75aeb777d4cd35b7fdb7b6fefbfbbf,0x7af3eeecbdeeebdbf9edf79f677af3ecef5eef7bbd7d7abbd9f57ebbdd4e69d3b5db4fad75bbbdf5ef7aefbbd7ffffabcff9d9f6dedbfbece6d334e9da74da769d7737bbd3ed715d7ada9edd7d20ce05a9dd4ba2eee83ddff9f677af3ecef5eef7bbd7d5aebd6d7b75f54e69d3b5db4fad75bbbdf5ef7aefbbd7fdffabcff9d9ae24556ab8971fbfe79f7765ef775e7ddd97bddd7bdffcfb3bd79d9dd7bf7fef577b3eafd77ba9cd3a76bb69f5effffd7bdebffbd7eb7bdffabcff9d9f3add6bdeeed7122ab55c4ba9de1d4ee83d3a9dd46f5d3ef72a76a76a7b48f1da9cf4f4ea7751bddebeefbb65753d4ed5b772ba9eea76ae3bdea7f7d478ef7a9fdf51bd,0xefabf5ef7ae5795d4f53d4ed8fb6f6dfdf7db7b6fefbc3b3ba0f3ecef5eace8f3b3badebecfa37acfb1d7775e3b539e9e9d4eea35cb75b57abd9df57ebdef55c575eb6a7b75f483c77bd4fefa8fef75f7eab3d4ed5fab3cea734e9daeda7d6f5d7775bb95d4f753b63edbdb7f7df3add6bdeeefe1925239334a5f4d9c737bc7eff9bd7bb3e8d715d7ada9edd7d20ce05a9dd4ba2eee83deffe3b539e9e9d4eea3ddff7bafab5d7adaf6ebea9cd3a76bb69f5efffedabab3d59ce9ffcf4ffbff579ff3b3f8d59d6d7e6dceff7bfbffcd6fb9f7765ef775edfcfb3bd7bbdeaef67d5faef75ebdef5debfffcdb7b6f6dfdf6f7f7fc7eff9bdde9f6f57b3becbf5ef,0x9fdff6d6bebd74fbdca9da9da9ed23c76a73d3d3a9dd47a9de1d4ee83d3a9dd46f7bafbbeed95d4f53b56ef2bb53da9ed5c77bd4fefa8f1def53fbea37bdd7dfaaea73b57eae79ea734e9daeda7d6d4f6c6d3d1bcaed4f6a7b63edbdb7f7df6dedbfbece6d334e9da74da769db9b7e776796f6f6b89155aae2559116ab76fddfaef5cb75b57aef5f57abbd9f57ebbdd777ae5d7adaf6ebead7775ff76fbffedb72bcaea7a9ea76dffdbf1dae7aeef5cb75b524ce95a7a9dabae569dd3abde6beefdffeadef8c156adae4abead59ceb7f5d6eefa99a6b7b6f6dfdf7aeae2bb3641ea77b773b3baf72ecd91bd74fbd3a9dd46b96eb6af77afb8ef7a9fdf51bd5ec,0xf5fbfffebbdd7d77befeafe7f9ecf9b6db5dddb5c48aad5712ebbdbfadcdebecfa3d59d1bd67d8ebbbaf6fddffa753ba8ebbbafffe7b3d7f1b9bd7d9f47f54ed475673a78a383dbf77fe1d4ee83ab39d3beda7a3dbfbbfdeb7cfa37af9f1d7ef7ffafdef7773dbfbbfdeb7cfa3fab67a3ab73cefbd7ef69bb1edfdbbd4e7a753ba8f5deb73d4ef567479f677af77efdffd6b75b5fbbd7d7abbd9f57ebbdd5715d7ada9edd7d20fe7b3bd7effffd5fcff3d9fd7bbcddfdb7b6fefbd7f1b9ea73c76a73d3c51c1edfd4ef0ea7741eefdfbffad6eb6bf55d4e76afd5cf3d5ef35f460156ada9c957d20e7a6d3d1f5defbae569dd3a3faedf7bfb6f6dfdf7f77cf5f,0xd3a76bb69f5ff9e9fbffedabab3d59ce9ff7f57f3fcf67f1ab3b5afcddcf7fedfcfb3bd6f7f7ff9adf73bdecbbbb5eef7abd9df57ebdef5bd7ebbdd7fff3b77b6f6dfdf7b7f3dbef3ecef5e7d9deb7bfbfe3f7fcdef74fb7abbd9f65faef75e77bd97776bddef7bafab5b7b76bdb6fed39a74ed76d3eb7ddebaeb777bf5deebfffeafe7f9ecfb6f6dfdf673699a74ed3a6d3b4eeffcfb3bd79f677af5dcdef74fb5c575eb6a7b75f4833816d4f52d8b7683ddef7bafab5d7adaf6ebea9cd3a76bb69f5beef5d75bbbdfaef75ff7f57f3fcf66b89155aae25deffe7d9debceceebc7eff9e77bd97776bcef7b2eeed7bf7fef57b3beafd7bdea734e9daeda7d7fe,0x4e69d3b5db4fadeb39a74ed76d3eb39b46abcace4665b6b89155aae2595584e69d3b5db4faae24556ab895dd645aad7bdcbb3646f5d3ef4ea7751ebab8aecd907a9deddceceeb5cb75b57bdd7dc77bd4fefa8deaef67d5faef75caf2ba9ea7a9db1f6dedbfbefb6f6dfdf6f5f67d1bd67d8ebbbaf1da9cf4f4ea7751e1d9dd079f677af567479d9dd6b96eb6af577b3eafd77baae2baf5b53dbafa41e3bdea7f7d47f77afbf55d4e76afd5cf3d4e69d3b5db4fad7775deb795da9ed4f6c7db7b6fefbe6db6d7776fe19292399a4a6f4dce3cf7bff8ed4e7a7a753ba8f1fbfe6f5decfa35c575eb6a7b75f4833816d4f52d8b7683ddff77afab5d7adaf6ebea9c,0x5649672919c9debbd7f679a793bc9deb2d793b5c5354dc441bd666c91d9ca47854489900dd7b39a7b7eaeeaeeaee5dcbb8b9cdd39a64ed0d34ea6ba9ddb76725daacea77ab3a3cfb3bd793bc9de238f36a89c9e676300aa56d89182ada01077ace4dedef9d698c156adae4abeabf39b46abcace4665b6ebddffb773b3badefeffaddcef7b2eeed7bbdeaf677d5faf7bd6f5faef75fefdf3b779b6db5dddb39a74ed76d3eaf7f7fd7773eeecbdeeebddffb773b3baf77bd5decfabf5deebd7bdebbd7fbf7e6dbcdb6daeeed9cd3a76bb69f539a74ed76d3eb7ace69d3b5db4facaac339b46abcace4665b6b89155aae2539a74ed76d3eab89155aae25775916ab,0xd20f277ae7acb5e238f36a89c9edfdbfabba9deace8f3ecef5ea77a35649672919c9debbd7f679a6499c8bcf27793bc9de4ef276f599b24767291ece69e4ef277acb5e4ed714d5371106f599b24767291e15122640375ece69edfabbabbabb9772ee2e7374e6993b434d3a9aea776dd9c976ab3a9deace8f3ecef5e4ef27788e3cdaa272799d8c02a95b62460ab68041deb3937b7be75a7ae793bc9de4e7acb5eaeae2bb3641eace8d62dda9db7ea3d3a9dd46ebb6fd9fcf67aef277939eb2d793bd5d5c5766c8324ce454ed4eba9dda419c84ed4da7a41baeba9ddb1c90499247823677d20f277ae7acb5e238f36a89c9edfdbfabba9deace8f3ecef5ea77a3,0xef5eddd4ef1b3a3dbb9f677af77bdeebebddebee36df78ae2baf5b53dbafa41bd5ecefabf5ef7adebbd6f2f6dedbf67ceddfaedf7beb555edbaacbece69d3b5db4fab5cb5ed737af79ebafbb39a74ed76d3eab3bdf7bfbfeb75eeefb5bbd95d9ecfb1d6daf5debbbaf77fe6ddcfb3bd7b7bd5decfabf5deeadaf5debbbaef5b6fdf9b6de9ab6dadd4ddb6fbbdae5febafbbfff75ffddffbbf8c02ad5b5392afa41f36db6bbbb63055ab6b92afab39aaeb7332f7ae793bc9de4e7acb5eaeae2bb3641eace8d62dda9db7ea3d3a9dd46ebb6fd9fcf67aef277939eb2d793bd5d5c5766c8324ce454ed4eba9dda419c84ed4da7a41baeba9ddb1c90499247823677,0xedae753bc6ce8f6ee7d9debdbaf5d3ef36ee7d9debddef77afaf7bafb8db7de2b8aebd6d4f6ebe906f577b3eafd77badebbd6ee5edeedf67e6dbf5eef7df5aaaf6dd565f6734e9daeda7d5af6b9bd7bcf5d7ddac9cd3a76bb69f5f8caa4e5b4a5f5e739f7bdddeeffcdbb9f677af7bef7f7fd6ebdedf6b77b2bb3d9f63adb5ebbd7775edef57b3beafd7bdeb7adb5ebbd7775b6fdf3b76f4d5bad76a7776df77b5cbfd75f77b7f77fbd74fbcfb3bd7b7f6fea77ab3a3cfb3bd7bbf5fbfe6f7bafaf77afaf57b3beafd7bdeab8aebd6d4f6ebe9077aef5b6fdfd5fcff3d9fd76fbdf5aaaf6dd565f6734e9daeda7d5bedbf6fbbd7fdf5d7ddedd7ae9f79b773ec,0x2df7b7f53bd59d1e7d9debdbfbbfdeba7de7d9debddfafdff37bbd7d7bdd7d7abbd9f57ebbdd5715d7ada9edd7d20ef5deb6dfbff579ff3b3faf77befad557b6eab2fb39a74ed76d3eadfb7ddebfefaebe],
pack [0x8608902a95260a62a8a470b264c1ad918d912a548c152495520d4982a12524d831092926c18e16c9b264c1d6d91ca0664b1889c4903860a4ccc082b304cc8218051024836108004d24026d089008480844108924222893448086248885004d06c210009a42930842a848a6906d1042249888a26d154245c56c8951021126109205da1264a6912b12d225498cd1021126109205d2159954d58cb7156912b6c6e8c1260c012004d230824d0251220b226118882306009123062486244808a989b32c92a4aa90a4a93031621cd1830048013be68955264c16695b22c98d09608882130544454b3454b3712d1a306b68624550915558994d545538a12524d8312304,0x18408240b462611022462a0405084080a108c1a10c11a048a2414c484470b264c1ad918aaac4caa261187158438c921510624284949360c70b64d93260eb6c8e5260da10c0860a122461189218db79aad2488b756266d08920405084080a108c1a10c11809123062486270b264c1ad918aaac4caa261187158439a9215106242c14999810564d52cda041205a313081048168c4c2088902028420814422a59b40914482989088e164c9835b2315313289846189842d58ca9215106242812894b462660a4ccc082b22009888a26d2111449b4040840149844548c354261151148445126d08608820212aa4a930622495520d49849210846c18b2484211b062cd0,0x220b22611892a4aa90a4a9305424a49b06212524d831310289b4080a10920134102886108004da112010901084c22a229088a24d8024009a04a2441644c2318284891846248636d242108d831648610448154a930531545238593260d6c8c61089010924aa906a4c15092926c18812894b462648294904944424612849185354b36d230809360a122461189218db79aad2488b756266d044484c22a229088a24d1824308230122460c490c4e164c9835b231531323151540aa522c4d11735242a20c485215925894c945249a1308b05462041205a313088102028423068122890531211144c230c21c6594a424a49b06342611354b36d08604340944880b2261,0x5269436209d01021005261115230d5098454452111449a2009888a26d2111449b43082208084aa92a4c18c4952a4152709242108d8316490842360c59a184112055494c164568a638593260d6c8c4a9182b644a9254a90549c15092926c1884949360c70b64d93260eb6c8e5033258c44e2481c3052666041598266410c411824c18024009a443049a048a2414c4844460c0122460c490c4890118b10b48964a495255485254981cd104260a888c18024009df344ac95260a752b22e48d0ca088a9668a966e25a3460d6d0c48aa1238aaab1329aa8aa424a49b06200c142001b68802204102884008006ad010212111449b0048013421822484211b062cd0251,0x10b4892c48442ab8cd485488226140a45254449829333020ac8051024836108004d24026d089008480844108924222893448086248885004d06c210009a42930842a848a6906d1042249888a26d154245c56c8951021126109205da1264a6912b12d225498cd1021126109205d2159954d58cb7156912b6c6e881105100a4222893402920d10049009a0405084608a9666024009210c11a048a2414c484460a122461189218db48885842d22490a91044c2916b092c212524d831004d06880509845445348368811004c4451368c1152ccc04801240aa92982c8ad14c68650471b5a34611ada18db688b644aaae335752b22e49522a8608424a49b0624191302,0x64c9835b23189a22b48923151540aa522e6a42a441130a42ca4c52c92c532488102028434321160a8c409040a88908c1a04a2441644c231842c484438ca596424a49b06220448c54080a108101421a19089aa59b6861021a048a24053121108120815112118343082301414183128181c2c99306b64638ac215558995624221c64854882261424a49b06385b26c993075b647284490202842040508498368610218284891846248636de6aa69222bd5126d1834308230122460c490c4e164c9835b231c5610aaac4cab12110e6a42a441130b0526660415904448101421040a21354b3681208151121024102a22422a59b40944882c8984638593260d6c8c626,0xf0b264c1ad918c21c2c99306b6462c2d9b32da9dbbb87305266604159263370b264c1ad918c14999810567b609904385002001ab40408484451268030508006da200881040a218024009a18411242108d831668122890531211125495521495260a84949360c424a49b0630840026d08900848084261151148445126988144da04050849009a081443004801340914482989088c142448c2312431b69210846c18b242182240aa92982c8ad14c70b264c1ad91889010c2124a9520a9382a12524d8310291495112482a4904a22426212c24c411121308a88a42228934d52cdb4886024d8284891846248636de6aa69222bd5126d1824218230122460c490c4e1,0x9121126800c2184240880a0010008000200182840802bb6c209816222259a622b144fb4024444a20880880880883106205183c2c99305ad919555226048897379a88024804d02028422851428905408114248d0b8dad1a305635b431bedb0861271a922312e25a3460d6d0c4d2c2d9b32da9dbbb87201089220410288686422281024102a22423068128910591308c610b12110931aa59640a45254449c2c99306b646342611160408240b46261089220410288460d0245120a6242228984618424c6aca52052292a224e164c9835b231c2c99306b64630870b264c1ad9189319ac2d9b32da9dbbb87305266604159c2c99306b646305266604159ed826410,0xdb400200a0000800140000000881102202200920134080a10880241009121126800c2184240880bb66360340020010008a1450b0826058888966911128004002000080060a10200aedb0826058888966988ac513ed009111288220220220220c41881460f0b264c16b646555489812225cde6a200920134080a108a1450a241502045092342e36b468c158d6d0c6fb6c21849c6a488c4a00a001000800a0000880c142001b69201361106111408592111449a01281049110a0040020028000200110182840036ddb31b293089552261b6e369308ac89b6805552260ab6db66d986d80000db400200a0000800140000000881102202200920134080a10880241,0xa10881100490059102040508460d0c208d086089249636c142448c2312431b6d0251220b226118c21842492500a0c12965922a8608501994934cb0c70b264c1ad918d8ad8b62b08735010909c2c99306b64630a281a13088a0684c22ed584aa25120054312240488842248449020284220d0245120a6242223122404888610db1ab294a82b2292ae3449b1596c56901090996500c4c98993ae36b468c235b431b68148a4a88938968d1835b4312c2ccaa6ddc3200a001000800a0000880c142001b69201361106111408592111449a01281049110a0040020028000200110182840036ddb31b293089552261b6e369308ac89b6805552260ab6db66d986d8000,0x26c54401240164408101421103404084224810142118342182343082249258db050912308c490c6db40914482989088c21842492500d0412ca5245ac20c280cca49a658638593260d6c8c6c5b158439a808484c2e164c9835b231204820240424602108a3044484490892040508450343211140d0c845dab09544a2400a8624480911088340944882c8984630846244809110db1aa596541651296b1b13362b2d8ad2021212204224d0102102028422044088024804d0202842304952cdb43082342182340944882c898463050912308c490c6db08610db1a90a91044c29154304280cca49a658638593260d6c8c6c56c5b158439a808484881a020421124080,0x362a20440124026810142110211268081081014211824a966da10c11a18411a048a2414c484460a122461189218db610c21b635242a20c48522d610614066524d32c31c2c99306b646362d8ac21cd40424],
pack [0x7911e1fdeffbc49fde7af8dfbf7836fc5efcbfbfe7bfdbfeffb3fef7e0d8d8078d06c6c03c6f1b7edfbf781b6fc26c19b0e7701b6f8779f77778e7dfc777638807006603f9b7667f32c3fe1feed3f775c0110466db865fff775d8f7e5f00cc07f36eccff87fdee9fdef5e6587f0044119b6e197ffef7af71f7e5f006208f9b6466fc3db909ecc6c73d98f6e17006208f9b6466fc3eee613ee71dc79ecc7b70b801300f36dc67e34f447e1fbfddc45f9ce58020079b7efde0dbf1bff775de662c91ffdff7fdff7fdeec59721003cdb719ff771feffbf788dfedfb7e5e179118023de0f2c28084280879b7efde0dbf1bffbdebfbeeee7bbaea6e20d8d8078d2004,0xe5c77db64399970063838e3bb0e5c7761cb801c2f223c3f77fb893f73af8dfbf7836fc5fdf7773df9ce5dc772e61edfefd9faf8363601e378dbf6fdfbc0db7e13300fc2f291f9f6fdfbdc36fc6fff1bf7fb6e45f9997f10463bb0e5c7761cb801c2f223e37efde0dbf1bf8dfbf7836fc5fdf7773df9ce5dc772e43edfefd9faff3eeeef1cfbcca021e3bedb21cccb8efb6c87332e30631dd872e36c32e1404387eeff7127ee75f1bf7ef06df8bbccc77e73976372f3ee73edfefd9faf86d3684399979f77778e7de1439b6e197f36dc32ff87a91f9bfef71bfe7bfc7bdc3cbcdb70cbfe17911fddc7fdff7fde3cdbfeffb3fef799ef7703c6fe67bddc0f1bfe1,0xddc45f9ce5ffdff7fdff7fdefc1b1b00f1a0d8d8078d36d865fc7761cb9961fc6d865f9b7667fc3fdda7eeeb8f7b87979b6e197fe6db8cfc3f7fbb88bf39cbe7dbf7ef70dbf1bff33deee078dff09e88f0fef7fde24fef3d7c6fdfbc1b7e2dcbfeeebedff7fd9ff7bf06c6c03c686d3684399950f6fedf6ffb1a9ff73ede7328087e34f591ff9f6fdfbdc36fc6fff1bf7fb6e45f9997f18318f7b87979b6e197f00384f447c6fdfbc1b7e37f1bf7ef06df8bbccc7efefef7f7bd7b1bcbc87dbfdfb3f5f43ae7af093fb3d71c2c11c1a8063bedb21cccb8031dd872e0070fddfee24fdcebbf39cbb9730e7a4c1b1b00f1b85823328087e17948f87eff77645f9c,0x3c71849d10e1ea47e6ffbdc6ff9eff1ef70f2f36dc32fe1439b6e197f36dc32ff84f447f771ff7fdff78f1bfedff6ff9ef33deee078dfccf7bb81e37fc27a23c3fbfef788bf9e797c6fdfbc1b7e2f7fcf7fbf2feffb7fdbfe7bf06c6c03c68363601e378dbf6fdfbc0db7e1360cd873b80db7c3bcfbbbbc73efe3bbb1c401002601e6db8cfc6bc88fc3f77fb893f73ac00f36fdfbc1b7e37feeeb62cbcf665a4ffeffbfeffbfef7210047bc1e5801e6db8cffbb8ff7effbc4dbfdfb3f5e13d118501085010f36fdfbc1b7e37ff7bd6e3f7dddcf775d4c1b1b00f1a01f3edd99ff850e00c6d865f9b7667fe1ea4736dc32ffcdb719f85e44667bddc0f1bfe1fbf,0xcbcf6673f73af7ce71f7fb7edf97c359ac23b35e7dddde39f7807006603f9b7667f32c3fe1feed3f775c0110466db865fff775d8f7e5f00cc07f36eccff87fdee9fdef5e6587f0044119b6e197ffef7af71f7e5f006208f9b6466fc3db909ecc6c73d98f6e17006208f9b6466fc3eee613ee71dc79ecc7b70b8030070a1e6db865fc03980f0a1ccb0fe3bb0e5c0085010f8db8cfc2f223c3f77fb893f73af9f6fdfbdc36fc6fff7e5f72f3d99eff6fdbf2fa08417f320d8d8078d00cc07850f1ef70f2f32c3f8030a1cdb70cbf8010a021f1b719f87f7fdef117f3cf2f09e88f9f6fdfbdc36fc6ffde5fbf2fdf39c7dbfdfb3f5f41109f641b1b00f1b866fc8c,0xbf7ef06df8b63797cf667efefef7f7bd790fbfdbf6fcbe8774f7a117f33cb88031dd872f84c2383500c76fb64766b801c3f7fbb88bf39cb72f3f73ae61de48c1b1b00f1a00c7071c7761cb8eec397c2611994043f09ea47c3f77fbb24fdceb8edf6c8ecd700384f447c6fefef06dfc77e37efde0dbf16e3b97fbeeee79fb9d730f7fb7edf97c1b1b00f1bc6dfb7efde06dbf0988231dd872e3bb0e5cc03f09ea47e7dbf7ef70dbf1bffc6fdbfdb927ecd7f00384f447c6fdfbc1b7e37f1bf7ef06df8b71dcbfdf7773cfdceb90fbfdbf6fcbfcfbbbbc73ef18318eec3971b61973280878edf6c8ecd71dbed91d9ae1404387eff77117e7397c6fdfbc1b7e2d8d,0x78dfbf7836fc5b97e37efde0dbf16e36eddc2501dddf0bcfbbbbc73efdb85f8dfbf7836fc5f3eeeef1cfbc078eec71e7e6dd99ff87a91cdb70cbf807cfb7667fe1438031b6197e6db8cfc27a2333deee078dff0fddfee24fdcebffbfeffbfeffbdf8363601e341b1b00f1bcdbb33fe1feed3f775c7bdc3cbcdb70cbf9b6c32fe3bb0e5ccb0fe36c32fcdb719f87eeff7127ee75f3edfbf7b86df8dff99ef7703c6ff85e44787f7fdef117f3cf2f8dfbf7836fc5feeebb97dff6ffb7fcf7e0d8d8078d0d66b08ecd50f7f6df7fdb195ff39f3460c63dee1e5e6db865fcca021f8d79647fe7dbf7ef70dbf1bffc6fdbfdb927ecd7f00385e447c6fdfbc1b7e37f1,0xfbfc9cdfffb7b9772fbfe6fe2871438d9ae287e7dbb667dfff37ef7b8df96fe6dbdc32dffafbf2be00841841841801002103001e37efde836fc4feffbbdf7e4c8241850e6587f1dd872e0030018483c776c3938007cfb7efdefb86df8df7fee5dc9cc1edf8aff36fdfbc1b7e37e2e36eddc2501dddf0bd7104600c6d865f098461031dbed91d9ae0070fdfeee22fce72dcbcfdcebedc3de48c359ac23b35e37efde0dbf1785823080c77db6439997104600c6d865c00e1fbbfdc49fb9d77e739772fb70f3d261acd611d9af1bf7ef06df8be37efde0dbf16e5f8dfbf7836fc5edc2ee36eddc2501dddf0bcfbbbbc73efe37efde0dbf17cfbbbbc73ef01e3bb1c,0xeffc50e01e366b8d87c7f7d7b78030061061439961fc7761cb850e6efbfc9cdfffb7b9772fbfe6ffff7be13c50e287143800c007cdfbdee37e5bfefcaf8a1c50e366b8a1f9f6ed99f7ffcdfbdee37e5bf9b6f70cb7febefcaf80210610610600400840c0078dfbf7a0dbf13fbfeef7df93209061439961fc7761cb800c006120f1ddb0e4e001f3edfbf7bee1b7e37dffb97727307b7e2be01e2871438a1e366b841f3edd99ff9961ff9bfbdc6fe77f36dc32ffd7dfcefefcbe01c50e2878d9ae287083e7dbb33ffffbdf7fdee3effbbdfff3efdee37e5fff5feffbbdffffff7ffeffbb3eeffc50e01e366b8d87c7f7d7b78030061061439961fc7761cb850e6e,0x1cb8030a1ccd87f0063bb0e5c00e13d11e1791199b0187f3edfbf7b86df8dffe1fbfddc45f9ce5b9772fbfdbfb7f3bf792341109f65c6ee360777e378dfbf7836fc5ee3ee3b8ee5c878ec2e5e37efde0dbf17ce103c2c11840f0b047b661ff7fbfddba9efdfbbf775c41188231dd872e00e1fbbfdc49fb9d7efdfbbf775dcbedc3cf49b0f5cd6133fb35dc74771f18ec2e5451ebb1a363460f3edfbf7b86df8dff86b3584766bcdbf7ef06df8dee377140eef8a01e2871438a1e366b841f3edd99ff9961ff9bfbdc6fe77f36dc32ffd7dfcefefcbe01c50e2878d9ae287083e7dbb33ffffbdf7fdee3effbbdfff3efdee37e5fff5feffbbdffffff7ffeffbb3e,0x9771c2873361fc018eec39700787a91c4118eec39700385e44784f44666c061fcfb7efdee1b7e37ff87eeff7127ee75b9772fb7fbfb3fbbf3d2682105f32e3771b03bbf1bc6fdfbc1b7e2f71dc772e43c76172f3f1bf7ef06df8b43b7dbdbfb1a9fdcf6c4fb3a882310463bb0e5c20784c23081e1308f6cc3feff7fbb753dfbf77eeeb80387eff77117e7396e5fdfbf77eeebedc3de48d87ba6d08dfcccbb8e8ee3e31d85ca00c411e1ea471dd872e00c01850e6587f1dd872e004ca021f84f44785e44787eff77117e7397cfb7efdee1b7e37fee5dcbedc3eff6fdbf2fa0884fb2e3771b03bbf1bc6fdfbc1b7e2f71f71dc772e43c76172803c3d48e208c776,0x3b8e00c28732c3f8eec397006208f0f5238eec39700265010fc2f223c27a23c3f77fb893f73af9f6fdfbdc36fc6ffdcbb97db87dbfdfb3f5f41082f9971bb8d81ddf8de37efde0dbf17b8ee3b9721e3b0b]]; let ends := pivots (width 23174) 15 baseCode; let startsPilot := (width 23174) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 23174 startsPilot (fun x => ([ pack [0xad9df7f9d67effcadf5eea77dff72cfdff597d73f1d29d1d295943c3a1ff1fbe94e8e94aca1d0ff8fddd22d4877fffffe8b391bf389ffd4f9c47fa33698043759ed39b37d53beb63be3fb9f9fafbb75ea7589cdf9967ff4be139fee0da6010dbf9f9facf69cd9baff8faf7],
pack [0xff7b7fffefafff77e7ffbfebfffbff3ffffeafffffffffff7fffdffffffffffffffffbfffffffffffffeddfb7bffdff7ffb3ffbf5ffbfef0b3b94becbfffbfffbff7ddbbffbfeffbfefff8f97fffff3effd9ffdfaffefff42ee652df2fffeffff8f97fdffbeeddfffff9f7],
pack [0x6eeec40bbdd89c7a2003fcb7fc3fb27ffa7dff47fb823c27f028dedf1c61c803ec1e81fee94f1df8ef879b1f7effffc1ffc3fcac2eca0b343fe763fce8f4cc8410823461fed947ed720f757eee3cfe545ae177cdf7f3f1ef47ddfd7bbf3f3d0eedfff77defaf5f71f9f5f],
pack [0xf8735fff0da3ff383bff41bdb0ac17db0a5088099b07d83d03fdd2121e3be1ddc11e13f8156b8e30642b8ede2a7ffbff515ec2f9bfbf3f1dfd17dfeafbf9f37eefbdf5ebe8f67f8f69d70eefff6cfced78ffe1e6658b88a55f86e5f8fcbc5c3e1767e4208411a3eb73e74a],
pack [0xd7eeef16fbdde3bffffbf5bdbe3ed7dbe3ffffeff0f7ff7f7caedff76ffdff7fbffbfbe577bb7feffbdf6fddbf6eab6bb55f6a4db766d7dfffdfffdfff68ff3fffffffffbac6dcdc5dec4f7f955eeaffd6af5b25ded9e5dfff7fffbfffd33fc58f7f9fffffffff56df57fd],
pack [0x399db4bbf676fdd9ddbcce76d17f6cedfe3b76f2a5fd6fef6cf75cfdee5de66feb7f7b67bbef72ef335df77eddfa8f22eea3fd3e6d555beeaeeaaad55576fd8734e6debc671b63b1b6dbf1d101d51352bb51fe9f3ab556fbabdbaaab554fbf6f71e1039a736f5e1aa46aa5],
pack [0x526208462981083520a115882088d30208a6828c1f0b40941324000a900240805a04a09920548012042a90234083719c574c6ec0c7e820204120052c829f00ca612c20402ae4149e410166066f244ca159a76360679a08201480015c20bcc03626066530961020f1078508],
pack [0xef9dd7ed567a97ee5e47fa775fd5acf517cd791f4e6cb6e257db9f3cdfb3bbf365b712bedde6fd9ddfa6df3b7cf88e208aed354ed24683bf6ffeb7d7547ffc915b3ceec705499cfcd728d757809b2be12a77a8a764c1a0bfdfdfadafd51fff2d176788ad9e776308e97708],
pack [0x56eea806bbdd00c2800355bca02cd7da0050000fe0bd63e27ea6cded77c44c0deb1f13f5376bbe22604722c587040041eaa195b7789bed4fdc45b5c8b677beaae44b235cfad6730529d60eae9544509baf50acdbb166fb4bf1393d17278fefa0ce9e95722591ae56060cba],
pack [0x291110894422103d7da0aa424113282410aff68004d29d10295912120860b77694e8814ac8904305bb81fd2ef8902409354eca71ad315af032b90833210003359ad35cb9d539ab63aa0fb9a81abb351ad4a65738d23c56f40ae61260c24000cbf9981acd69ae5cade8b8b0],
pack [0x2000008000000000000010000200000000000000000000000000000000000000000001000000001509600000000000004000000000000800040000000000000000000f0000060000000000000000800010000000000002000100000600000000000000007]][x]?).getD 0) (groupPaths 7 (width 23174) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xfc3dffffffffc37206b9006306fa14ffcf2000effff6bfffff7bffff7fffffbfffbf9fff74bffffdc1ffffff7fffffbffe5c37dfffff85f7dfc001fffffffffffffff7ffddffffffffc3dffffffffc38082d1024ae78400025ffffffbffffffffffffc1f7fe007fe0f5bfffff7bfeffffdfffefd8bffebffffff3fffffd1ffffffffdc02431012ff7ec5ffedff3fffffd1ffffffffffffee01218808bdf8bbfebfcfdffdf4784f411ea04ffe2dff6ff3f7ff7d1e13a827980ffdff9fffdbefffefeffffffffe07ff9fffffffff0f738b9c04719d2d4000000bd2a7ff9fffdb3a0dfffffff8b7ff7c001f7ffdffffffffcfffffffff87b885c714000082cfff8b,0xfffffffc3fffffffffdfff77ffffffff0f7ffffffff0c1ba01573c200012ffffff7fe007fe015dffffeffffdffcffffffffff877fdffffffffff0fffffffffbfffffffbffeeffffffffe1fbffffffff86e40a2e7e0000d18c366de1100056fc0f86b9ffcdbfb7fffff7b7fffff5fffffdffc2fdc1bb757d0bfff3ffdeffffeffff7cfffffffffe1ffffffbf9f77ffffffffff7ffd5fffffdffc3dffffffffc3c78200b5c80b28b8cdbc22000affff7ffffffffffff83eff7bfffdfcffffffffff877fdffffffffff0feaffffffffffefffbbffffffff87effffffffe1e3c1005be6059651b36f088002beb7ffffef7f7ffffffffffffffefddffdfff57ffffdb,0xffffffffff0ff131011b90136e480002371fbfff3fffff7e7dbff73ffee97ffffb83fffffeffffffffdfffffefffefefff970df7ffffe16fbff0007ffffffffffffffdfff77ffffffff0f7ffffffff0d10258082acf51000097fffffefffffffffffff07dff801ff83d6fffffdeffbffff1fff7fe7fff6f7fff7f7ffffffff0ff3ffffffffe1ee71d2de6033a8e16a00000058fffffffe7fff6ce837ffffffe2fbfdf0007dfff7fff9fffffffff0f710b38e28000805ffff6fffddffffffe97fe9ff9ffe7bfffffefffdbdfff7fffff7f7ffffffff08eb3e18400000137fffffdffffbffffffffff8affedf79fffffe8fffffdffffff7ffefeffffffffe1efff,0x8002bfffdffffffffffffe0eafffffffffbfdeffff7f3fffffffffe1dff7fffffffffc3fffbffeeffffffffe1fbffffffff86597ce04016fc8146cde622000afadfffffbdf7eeffefffdfffffffffffffffd5fffff5ff0f7ffffffff0c60de01b7001bd853f9fc8003bfffdafffffdefffffbf62fffaffffffcffffff47ffffffff70090c404bfdfb17ffb7fcffffff47ffffffffffffb804862022f7e2effaff3f7ff7d1e13d047a813ff8b7fdbfcfdffdf4784ea09e603fe73ffefffffffbf7ffffffffffffffefffbf7ffddffffffffc39ffffffffff0ff880944bc01375880002571fbffffbf7fffffffffff9cfffdffffffffefffbf7ffffffff0efffb9,0xfffffffc3f6bfffff7bef7fffb154bff4ffcfff3dffffffdbfff77fffffffbfff6f7ffdfffffdfdffffffffc33e8e8610000004dfffff8affedf79fffffe8fffffdfffffeffffdfffffffffffdfffbfbffffffff87bffffffffff0ffffffffff7ffddffffffffc3dffffffffc374030567a880004bfffffdff801ff83fffffff7fffff7ffff7fffeffe7fffffffffc3bfeffffffffff87fffdfff77ffffffff0fdffffffffc318d78051fae000061b379888002b7e07c34f6fffff3ff9b7f6fffffffafffffeffe1dafec1babd85ffdfcfbbfffffffff3ffdeffffeffff7cfffffffffe1ffffffffbffeeffffffffe1f7ffffffff0ca2f9c0802db802e337988,0xffffff8fe0f00800114b800000325ddc06fefbff77fff7ffdfdbfefdffffefff7fffffffffffe8d12170c0053eefffffffdffffdeff17dffff3dc6fffffffff0400005ffffffffffb7fffffefff0fc12c00493004127efffff7ffbffffffffedffaffffe7fffffffffff0ffe202201c800af3fffffffff0f77dfffff801ffff8017ffcffe7ffffffffabffffebfe1dadc00bf51af617fff7ffffffff87cffe7ffffffeffff57ffffdbfc2b900bb7ea35f42fffefffffffff0fdffffffffe1c5f7ffffffff86bb097bfffff003ffff07adfffffbdff7ffffffff87ed7ffffef7deffff7efffffffff0e2fbffffffffc3f7ffffe007fffe0f5bfffff7bebb097bf,0xfc3997ccba5fea306b5ad4f9bfffffffffe1ffffff3fffffffff0ff7ffc0fffc3fffefbffffffeffff7ffffffefffffff1fffffff0a8008c002bfbefffffffffeffff5fe0306fffff3ffdc00fff7ffffffc7f078040008a5c00000192eee037f7dffbbfffbffefedff7efffff7ffbffffffffffff46890b86002800010867ddf77dfffffcb7ffff97e3dc00021f77ffffffeffffef7f8beffff9ee37ffffffff8200002ffffffffffdbffffff7ff87e09600249802093f7ffffbffdfffffffff6ffd7ffff3fffffffffff87ff101100e40057fffdf7ffffffdfffefffffffdffffffe3ffffffe15001180057f7dfffffffffdfffebfc060dffffe7ffb801ffef,0xd7c0b71fe67ff01bf87bffffffffc3ca398edfb5eea09bdffffffffe1effc00ffc1ff83bffffffff7ffbfff7ffb7837fffffff85ffffc001fbffffffff84647eb80001b611af4133ff80bfc3997ccba5fea0e9f3ffcfffff9d7ffffffffffffffbffff7ffddfff77ffffffff0e7fffffffffc3fc689b0052f5880001571f99ffc06fe1efffffffff0f00b30e63dbed7ba83ae7ff9dfffff3afffffffffffffff7ffddfff77fffebfffffffffc3ffbffffffff84684a7d440000d7a0b71fe67ff01bf87bffffffffc3c02ca398edfb5eea3dffffffffe1937ffdffefffdffede0dfffffffe17ffff000777fffffbffffffff822e7e0000d1b611af8133ff80d,0x300bffffffffffff3a7cfff3fffffffbffff7ffddfff77ffffffff0e7fffffffffc3fc48db00535e880001571f99ffc06fe1efffffffff0f30e63dbed7ba8c02ffffffffffffceb9ffe77fffffff7ffddfff77fffebfffffffffc3ffbffffffff8428cacf8400]; let hi := pack [0x3400000000010804900519cb905eb0020993010000900000084000080000040004060008a400002300000008000000000a2c82000000a08202f9e0000000000000008002000000000202000000001c370d0e61b40079d431a00000040000000000002e0801ff001f0a000000840000000000102700010000000800000200000000000e1bc4e0d008138001000800000200000000000000070de270742070401002020020a07b032e143b001c200800808008281ec14d860f00200200004000000000000000198002000000000208c7463e10a42d288561d44091000600024c182000000004800834ac0000000000000100000000010055228a154fa41300074,0x200080000000008000000000042401c6a003cea18d000000801ff801fe220000000000001000000000000800000000000000000000004000000040011000000001e0000000000210095c001f7072e62c98016cc982903f07940000240480000084800000a000002003d00100482804400080001000000000000000000001000000040608800000000008002a000002003400000000010000000480684d5453002d9930500000000000000000101008000000100000000000080000000000000015000000000010004400000000780000000000800000024014268a64c00b664c14140000010808000000000000001022002000a8000024,0x806e0e4026c012564a188e0400000000081000000c001148000046000000100000000200000100010000028b20800000290400bcf8000000000000002000800000000080800000000b0e61a370d5008e7618680000010000000000000d82007fc007c28000002100000006000800800010000000000000000c0040000000004118e09219f08521694c390aa220000000180009306080000000104020d950000000002000000000200aa4c5142a9f48200001000020000001480140040010400000000004000000000080000000000800000e30008300c0000002000040000000000710010084000001000000200000000000000000000180000,0x6981400000000000000000815000000000402000000040000000000020000000000000000040011000000001e000000000041a2800000090050a93010d9a6050500000042081100100020000000000000002a00000a00d00000000008397201240146427ac04026980400024000002100000409c0004000000200000080000000000386f138340204e00040020000008000000000000001c3789c1d081c100400808008281ec0cb850ec0070802002020020a07b0536183c018c001000000040800000000000000100040800200000000020200000000000003706a04026c0826698188e04000040800000000000630002000000001000400000000008100042,0x2c09000000841000000e2a400a00200082000000040000800000000000100000000002000000000020000038c83000030000007100100840000010000002000001000020000000000000000000000000060000000000000000000000080020000000002000000000020038c9280473b0c34000002007fe007c0000000800000800000000000080000000000040000000000000000020008800000000f000000000020e62804ae0407b9c1a4c04366981481f83cb09000000000480900000005000001001e2500100140220020304400000000080001000000000000000000001000000000400100000000014000000000083550000001201a114c0436,0x1f01c7002ea07e00000da20301010400880008002024010200001000800000000000172ece893a3ac110000000000000100e020000c201000000000fb6e1fa000000000040000001000601e50ccb2c2e9a5810000080040000000012005000008000000000000001dfddfc372750c000000000d080000000014000000080000000000000005400001401c010051008050088000000000000000000000000010000a80000240390051000100a0110000000000000002000000000e2208000000003944868400000df80000e85000000420080000000038120000010820000001000000000b1104000000002c0800001bf00001d0a0000008414486840,0x3c608304500140004210802000000000000000000c000000000d000000a000000001040000000000000000000000000000000000f473173ba5404100000000000000201e0010000000020010000000000000f80e38017503f000006d101808082004400040010120081000008004000000000000b9767449d1d7f006f4982208820000030800006800236e1de088000000000000080701000061008000000007db70fd000000000020000000800300f2866596174d2c08000040020000000009002800004000000000000000efeefe1b93a80002080000000000000000000000000000000001e8e62e774a808200000000000000403c0020000000040020000,0x3080400e009800fa40704000000001c1046102040114b442000000000e0003f4002c007440000000000000000000820800000000a00002e000000000000430b8001ae0000c010284c007d403c608304500143160800200000628000000000000004000000000000000000000080800000000000020400008c0034600280e026003e901c1000000000b07144118404100451c510004200000c5000000000000000000000000800004000000000000000000000041021400315003080400e009800fa40704000000002c1a510461020401148200000000166880000000000000208200000000280000b800880000000000000045c000d7000c00c010284c007d2,0x714000000000000c582000800000004000000000000000000000080800000000000020400008c0034600280e026003e901c10000000007041184041004511a500000000000031440010800000000000000008000040000000000000000000000410214003150]; let ij := (mergePlanes (inflate 17202 13060 (minus lo hi) (lookup2 13060 15 772 4 [ pack [0x37b9],
pack [0x36de],
pack [0x1000],
pack [0x6fff],
pack [0x7df4],
pack [0x8f8],
pack [0x79e0],
pack [0x607]] [ pack [0xd],
pack [0xb],
pack [0x4],
pack [0xb],
pack [0x2],
pack [0x1],
pack [0x2],
pack [0x1]] [ pack [0x52449224891092483ffbf1d7e52d32311b698625529000d5016420c0002037f1df6d3231b69a9244884923c76e1c6e8eb0a22211e10dc72e9cf80009007c2930087ee093859209121904fcf958fe04644484844423e1fbc0b11795e3ecffefdffd8ff380082f41e73ff7dffff1877ec7fb6d43d188001019fdfefff18fe8fa4912212489bbd1bffce92249124488492410000030a22211e1fffffc5ff45aff38b9cc57ff63ff7af3f1f2fdef4005fe301bfd87fc2001341000007bcf5efff6fffffffffffc00a4010dfe07f8f8600537dffb9908723ffff87ffbffd12912b24a4fff7e8fdf709effdc79fdff11fbfe1f1fe6fe00002e512850824a03ee3b3e76,0x212490400000c288884787fffff702abeffdc900f22fff187e8ffd12912b24a487771fe1f7b000013dffb873fbf8e1f791be1f64c3a512850824a00278e3e67ffef8fc1b79bffb8fcbfd8fcd4fffffcdaeefe7cfefb7bde3d717c8fbfffffede7de00212f33823ff39d9efa6e500082f41e73ffff1b73de2d718a24890829241e7ed07c708343ffc63fa3e924488492279d1bffca93ffea78010cb5af2ce697d99d8db6c312a948006a80b01000105e83ce7f1068b7d99ddb6d4922442491f3e8b5dd1d7fd8ffbf9adfce7fff326dedbec0a706f796b780003fefc00867fbefdaf7bc53de21f687dbf4d283000080dff7fb7b886e092491221248f1df1c9d1d1,0xfe7e35794b4c8c46da618954148032a059b7c6bb69918db4d492244249143c6c037f358511108f08c00900406e39702740004807f13c1fcc904890c8261860fbcf2322242422211f08bfe8b53e717398a630c51ee5e7e3e5805e800a7c6010c304784002482000000096bdefedb057c1f83cf8014002081000700003fcc08970a1e2aadf667315fe7db17ffff32898fff18ee8f908b16b12458b2d8fe5ffcf9f4200000000100091f207c0800407fff8ffffe37fddf64e5285080494001cf7467e67cfe248117cbffcd3af63362bce0020bd079cfbc1b11797e3ec7d3bffff78cdffafedb50f4620004063ebdfffff1ffee92448849225f7f2fff2e489244912,0x8f0a209121904a2422211f088448c8922442490c44912212487fa1e22fff0f0a22211e152441224320944844423e110891b6bdc7807cc5e6a7ffffbe3f06de6fffff26873fd73fbcdee21f405fe0effffffe7ce7008690140020bd079cbf9f780084bcce08ffffc4dce21b40628922420a49079fb41f1d2999ffffc7ffba491221248817f2fff2a5fffff8200020bd079c00431aaf96734beccec6db618954148032a059fe5332df66776db52489109244387f077f35fffaf224d9fbbcd6fc13bfbefa3d1df32e0adec000bc24008000200f9dc00863f5ebcaf710d3c121f687db6faf76fb11ba35124891092451e3604fe68a92249124488492418010000407,0xe16029fb4009fdf213c09539000005b664b5213cf613e1820300100502000801fccf923689b302015a6731518b7ff8240a1fb9effeca4912bec649385812375b4e0c55f56d9b59b9cfd5e9a56d39e7ebe5f6f2540000001d5b6654843fff27dfc90452201240078230403c284fc14221927fe753298af87bffb2d918ec2cdf154e4000016d992d484f3d84f86080c00401c18802007f3fe7fda3ecce805e99cc57e3dffe090287ee7bffb29264afb1924e173c9cd5ab4db57f3bcffffeffeef3cfddd5f0277f7fc8f07f3970f3fb1e7d1244884921ffbfdfd39fff3f6fdc0a70bfdaf3f81e7d1244884921449122124842248910924205ff0f117ff87851110,0x1248412e012070ff3effe08117d42001bdeffc63cffe8fbffffe3ffdcff073fcf6ffbc1006aeefda7520041f37d99cc57f9f7ff77fb7d3b944cb77bc157048458b58922c59b3b83f985dc368922442490fcc500bff434ebc80107bf7d0a541ff7fde7d3b9504bdbd65285084c942bedde7835c13ee0ec7e985dc368922442490ecc1a03ff449122124867ff1432fac50437bdff8c79ffd1f787f9f6fff18fe8ffd16e7d1ef7fbe2601fff01211a50a10992855fffd3942843250feeddf776375b4e0c55d56d9b59b9cfd5e9a56d39e7ebe5c0f254000000155b665484071f20dfc90452201240008230403c284fc14221927fc653298a885bffb2d918ec2c891,0x2df667315fe7dffffdc80107ff77fbffdf102837784150048458b58922c5973c03ff85dc3689224424908020055b8fbe852a0ffbff3ffbf20041deffdf1200bdbd65285084c942bcdde0134016f00e0fff85dc3689224424908005015bc449122],
pack [0xad22491244884924295a229625ed32311b698712280800a2807564dad034b122996d3231b69a4820402413c56e1c2e8ca0911109e1bdffbfbdff7d6bf6ff7b7f5e7fe99787c97dfa54befcf958fe456defcd8ccca7e302d6c1e7dde3eecb0ccf320d43ffcfb00103ad6116ff30449a459bed43d1dfb41f1d2a98fff18fe8f92489109248bbd1a003bf9120882040248210000020911109e18089a3a00ba779594610aee7957d9f0c02053fe01756d082dfbec7fd901cbe88041b7ba4a3080937f41fe3e1802ac4426ffe37fff861fae976ca86f78c5aff3c0ef8402ef6ad45b5978f1e89092f6b9610e7ffd78143ff22f29089fef7d5aa942841250fce0ae9c4,0x92084000008244442786022680fd74bb6546ff0c4aff008e0c02ef6ad45b59001307e0420ff7bed764214fff784287d1c5c4103d5aa942841250c0382e9c566ad8f3fe84c6ab0effff7fc7dcab6acffefed28faeffffe3ffdfe8fa0005481041eff3fb731d396021dfde47ffbfcfb00103aa0801fffbc17fdcfb4e9ca2da71f20004073eddbffc63fa3e49224424927dd1a003ffbfeea6afffedad73473ffb95a8ffdc38954a40055403bff7f9f600207297dbbffb95affdd2491221249f3e8b55d197dd9ed1e9057cc7a96906465ba40030277021180003ac657fff4552c5fff7c33ff7400040957fff3ebd0f2c4aa63ff845e8f9248910924f15f1c9d196,0x960855097b4c8c46da61c48a004028501d810a8b69918db4d241020120943c2c017f250488884f0cda9b7af5effdf92f7beb5fb7fb7c3fee4befd2a5f61860fbdf2b6f7e6c66653f1f40174e32b28c215401281b2e18040a04402eac21059845847b20395d1008360041460012204001c00000558084cc10607e0000013e57297a1d5d2099842a00825e8b6cd5ff6e6e7001a01ef74e942dba34278fe4fffa701557cbff1ec80e5809ab257dab55b222fffbe1ffdc4101294284124a1b1af701085d3bbff4de387ffc00232008210fff3ec0040e02d7c1e7dfe3ee3400dbfcf8026f866fb50f477ed07c708547ffff1ffee49224424925d7f2800fbe44822081,0x4f0917dfa54bee6c66653f198cc9c4491221249622081009044080000000020911109e15222fbf4a97dcd8ccca7e3319939215871a7dbde3ee759ab63cffa132adab2fa77b4a3eb9ffe31fd1ffe1e800152400871841147eff3ec0040e0c107bfcfedcc74ea90005ffe105d1f3ed3a728b69c7c800101dfeffffffc7ffb9248910924857f2800fffffbffffeff3ec0040ebfffad579a39ffdcad47fee1c4aa0a4029501cc7fdfffee56bff749244884924387f057f25f7fc68044170b482bc03959eea280dd1060046c00014ef5cbaf43c8a8457fff042a84fff08b3d1f400040b02151ff7095ebb892448849251e1604fe4b56912489224424921a8935a0692,0xf3ebbe204bffe7a7d7ffb3d84ddbaeedbb6dbedc74fbbffb103dc0ec0f9dff7fe0388f029f95ec5fe8d98c4a0718007dbf1e266500137b66d4f29b6d72319d8a4b5f3aa6fb6e5af4631aebe7ab7cf18141a3f04f6fbfb75dfedbb6fb77af4f7f57f62a911c9276740808582c7b03a3d6427006d6cc62573ac004c00a50390770f61376ebbb6edb6fb71d3eeffec40f703b0bf7ffdff80ee3f7a7fd7bf7fab66312b9d6001f6fc789994004dedbb53ca6db5c9fe77be7cf36f8d1580edd57716828b859168072b3fa8a03ea830e05b00008922442491ed1ecdb31ea82b2fbc00306fd860580000892244249122489109249110408048220414000000001048888,0x924ded75274bf00e18147ef6829fbdb2bd73c027db804eb739e0d705ee0f36d095144141700080058dfebc6c8266312806097ae0e43429ffb7ffbde2ffdf7ba74a56dd320f1fc8217a23c844912212496fc1a0179000a987f9f120598a5320141003429fdef28012f69d38cdb4eb3feff8fff71ff27c0c07aafea4491221248efc1a01482248910924d02bfffd057fff717ae7804fb7401df8070c6e7009a00fc0fe6c212a14e2e22a20012556d3a719b69d58548a4a1422928fcc99e667d8a4b5f3aa4fb6e5af4631aebe7ab7cf18141a0904f6fbfb75d7edbb6fb74214f0f57f62a911c9276040808582c7b03a3d6427004c6cc625038c004c00a50390210,0x120998c4a018260976b7faf17ae0e4b5cd7dd37fb886f47f7ba74a56dd32331d18277a23c8449122124918050018802cc529900a0a32eb61fe7c00b5cd7e6b28012f69d38cdb4eb1fee31fd1f6746688d67aafea4491221248980500002224891],
pack [0x52000000000000000100020005a91a71cb69e10000000600000046120080280201691a71b69800000000003c010001fd32000001cc02002a636900c6000016c930c21f6c7d8050a1e02802040701fb9858bb3bbbddce0081ac061ff9f2000098cd62ff3ff7d00c0808083d88cfbf45ffff7ff9fdc800c0580201d18fff5ff800000000060c3fdffca900000000000000009502b2000001cceeeffbf0845b1bffedff72104e0d92dbfffb82380006158ecc61b23f819824801c1304239b777b902b20e01e7822c0426608303f0001fd2776defdad7ba81883c41c0feedbf7bdb6e80081fb31f01b96b3a08c306fd546c2200001fffd0600000004001411cc2a44,0x2540ac800000733bbbfe9fea3bb6f7daafbb818f7457c7eedbf7bdb6ef89ce23ecf4fffe0376567c1180fddaa3f846081112000000040017d8732a5f4ffbfc813022d7efd00f18bf162e7fff103ceaffbfc20843f80341ffdffe548350180081108c4880a87002090053ff7d00c08392d4c20041e003bf7fffff9fffd9200301677cbf463ffd7fe0000000001003fdffca97ffbfe000004a509316d4cfbde5b6f080000003000000007fefa0181008ef97b4cfbddb6c0000000000081fc203fa7ffe26e44035a332082b0d5f06b5f4bec0d4ae585488100000000400081087d882a4001000000158480200a00806087be97900000000000f008043fa1,0x808040816a469c72da784000000180000148084b48d38db4c0000000000a0782e011e99000000e6321f6c980100157dbc806300216c3e05c02850f0141471e0430dcc2c5d9dddeee77e108b6f7ffdbfeedee9efb35b7fff77ff0000dab1dbffb6fff033069003826ff4f36fef76ffe7fc7fff0458884dffc6ffff0c022fff9b7a55faac0db7fdc01c2316b6dded6f7400f74171dadbb7bfb6deefa723ffcca900007efffdfc0cc0009815c198015b2a668c63f28fe08100000007000336208b909c548c00001cf11572c127ff59ffcffdf4030200080ac061df9f2a2c476230ffd18fffdffe7f72003016414234631fd47e0000000001e011f7ff2a400000000,0xe60050a1e0285d9dddeee777bbf60000000001a0000000000297d5bbaaaef2000001cc0200a143c050bb3bbbddceef77ec7ff7ee5fac7f8b11d3feff204c08b9fffd45fbaf7eff2821efe2e547ef7ff9521aa1c67ba4b94ffdf4030200540600204423122e59532801ee82e6fdfffffe7fff64800c058d666d18c7f51f80000000007811f7ff2a4ffea9800ffdf40302000002550498b6a67def2db784000000180000041acced33ef76db00000000002c711f811e9ff6183b2d72f6201af79d1741c95d03ba97ab821524110f652008038620000040a041810f7d8af2400100290509408f7b1750000000000283c1e223d0a90000000000000000cca401000,0xf7e7a2004812df9fd73eb1504cc800edbb6dbedbcf7bbe5b003dc04c3362083fe02bf9fe6ef32fa41bfb7f5cebd808025fbf6a750090259b3bfae033377f3fcb45effdd57b6efbfedfff6be7bf7cf37fff7498454fbd90015edbb6fb5071f70dfcf608001c0066040a0c5a86bfdbb7e21325a447dafae01cc025ad9b5eeb8a91541332003b6edb6fb6f3deef96c00f701304c8020ff80a3e489ba4cb09067edfd702e6020097efda9d40240964cefeb80ccdcc4f5be7cf76f9f3037effc774e48397b2346f3a2e8125f406d4f1fa08140000000000026e40508cc8482f8035f4f28229fa5814000000000000000000000f00000000000a549eaddd5577900000,0xa00cac8b0600c1001810902a0460600047bef10174c20023d802700f8e8300d9070710511fa7fec00c13b036dfd700709ffc9eea3fd014820021d0026d6ddbdddb6f754e0326701142400000000019004a0831ccfe5000004a0110054000005ea3fd0400b239252850804942888000f2009a00c8299e008c2200000000000000000920000000000b0000002050008180008f7de206e18300609400efb17082e91d2e027108082c00348011250a1009281445482000000000622441111fcb45effdd77b6efbfedfff6be7bf7cf37fff77f8454fbd9001dedbb6fb53fff77dfcf608001c0066740a0c5a86bfdbb7e21325a657dafae71ec025ad9b5eeb8ff1,0xec0db7f5c01c23e09f300305ffc9ee227982aca007790b86d6ddbdddb6f764e2e2610114240000000001e62d04bce008802a00000101384000015e22798284b2392528508049428a801cf22e188b896188008c220000000000660800ed6000000],
pack [0xff000000000000007af80cbc2b12c58ef6977e008161378812e49bac26e9260cb0d2c58e697601830700c20310cb600393800001ef95ff2967ec00cf001a07e438411b9e03c059b3f02cc00000e2c7fdbf7fbfffffef02d27df7801a1c24ebd8cfeaff8038600d0b1a96dd80c1c3e4c3ff7ffbfd8800d05800904000000008000000000986007fff56800601830700183fffffd3800001ef7f765c0009a206c700330218fc8f96000e08021013442fbe0843703601982c001c100460020000102000e00000008000040800380000025ac9356000018d18c4751bb01100000a4820706006e68bd669ef3c822890bd473f8000160108fbe000000400103035d7b2,0x1c0060ffffff4e000007bdfdd976011d649ab000018d1818f48f81100000a48207681801b8b00857ac9bde790480a37a51ff00000efe00000040010340dd7a3eddf7f01a028d77fe245b2036ac7eddbb509eb7fffe68420128dc2006fffab64f7de00a127bd8a31fbfc431f51f0038600d0b1ff7fd68c623a8dfa6f9f3dbb7cde200341700141000000002000000000204007fff568010018010c9087e7658860c77b4bbf00000003c00170100070c01e167700286860c734bb0000000001000063c007020124162514b1f6864dd645432e184348294027ffc92dc0086001384908c06ea378001c08f0902eb00384980242840c3087800000000080c04a00077,0x7e019f0ac4b163bd35df80208b0de104b9303386962c726bb00c1838061580611b001c9c00000f78d03f21c4aff94b3f600678020ee4702e02cd9f816600000b313fedfbfdffffff780013440d8e00660431f91f2c001c10042026885f7c1086e06c03305800382008c0040000204001c000000100000810007000000101245f5c004500900cc001824e06932c0000d1818f48f8000000e000601200020035e813402400c100cc080924fdf82f034dde200402800c0000000000700030260047763af400000080c00093af633fabfe00e180342c02d27df7801a1c693b760380cf982ffdffeff6200341600141000000002000000000233001fffd5a0018060c,0xf78059b3f02cffdffffff7fffffe000000000120060c1c030d60ebdd555f13800001efaf00b367e059ffbfffffefffffff6bbff122d901b560fb77dfc0680a1fb76ed227adffff9a1010491f0011bffeadc7eff10c7d47c00e180342c93df7802849ef6287efff5a3031e91fe9be7cf6edf378800d05c0090400000000800000000084001fffd5a0040002000e1803c2c00430807f3b2c43063bd35df80000001e000b9bc0121a1831c9aec000000000460000f001c080464dd6120b128a58fb5150dc262155085011fff3c240bac00e1091dc0086000b84908186e91f8001c0a60051d0c18e49fc0000000005403010003bff800000000000003937584dd26,0x747474000009fff1dfc45d1d84000e9ba6d3e13ffe3bf98003140401ebdf7400018ff21fb9fe87ff9500ca01f38000000407e6d0004240000e3a4811830c10a47400085fa6e5af003186be7ab7cf00140009047400080017e9bb6f86050ff03fff000001400200dfcfbfc1d0000480fe6e805ca816500f9c00012647104320e747610003a6e9b4f84fff8efe6000c501007af7dd000063fc87ee7fa1ffe54032807ce000000101f9b400109000038e920460c375be7cf36f8c0e4f122b88f88e8905895b1f6a28770181ba8080447fbc00000000032416256c7da8ea2862e180f81500427fbc000000000300000000009003060e01875ea275eeaaaf89c0000,0xdff95354f600e181400100280044a638c061bb468fe68c60328dd910c111ffaef81411aee0122980182000240328006080000006913000068c623a8dc00000070001824044dd8fffffe00000000010300a02867245bb00708e0db7ff8c01c17f69130610f07bb5be7cf7edf3f1a3180ca37491311729ff73dc00000000019304a0ab70000000000f828002005000894c7180c3768d1fdb0070cd1818648f811d8213fddef028235dc0007b37cf9efdbe7f9ab42000002000fcc99e66610a47400085fa6e5af003186be7ab7cf00140009047400080017e9bb6f86050ff03fff000001400200dfcfbfc1d0000480fe6e805ca816500f9c00012647104320e,0x900ca001820048a6006080000006a13000068c0c7a47c00000070001828011dd8fffffe000000000118050143106dbffc600e09c916ec01c27f6a130310f07bb5be7cf7edf3f1a3030c91f504709729ff73dc00000000019825055bf000000]] [ pack [0xf9ffff000fcffff807ffff3ffffb1fe43000007f6c106000219ffffd8ff2183fb608300010fffc00000000002ed2f004430bc3fffe0000000000000000000000df007fffc000012fbb004430f43fffe0000000000000fb007fffc00000000000],
pack [0x300090601840be0000000000000048300c205f0000000000ffffc000000000000000000000000000e01c00000000000000000e0000000000000000000000000000003807000000000e0000000000]])) (inflate 17202 2280 (minus hi lo) (lookup2 2280 15 347 17 [ pack [0x6c93],
pack [0x46bf],
pack [0x6802],
pack [0x1100],
pack [0x50e7],
pack [0x1fe7],
pack [0x4084],
pack [0x3f7b]] [ pack [0xf7],
pack [0x1a07c],
pack [0x1a0f3],
pack [0xd00],
pack [0x13fcf],
pack [0x1a892],
pack [0x1c80],
pack [0x637f]] [ pack [0x82017ff0d9cc7b950402f040000c3d010401fd1a56affe0e1194861121f16afffc73afc80483041612264630a00e8d54927e7ef6edbae3fdde8712fe1baabdf410584883eff28b462a5291e9beffebe802e03036da600406098400008ffff7fe44ddb67e7e0988ffeb10f0ffefebecf87fce8a38d6fefeef9f8ebfdfdabffd795fffff8faabfe000013ec14933000000000f536679f2401e006002bc240f867de066003f3f04dbb03b8180f1ff1ea024701990bb4efffddb9a4fcfc1313fff88787ddcd9d0c98004109c00b78cd9d7a3eaf79b3b540015d16e67f70dc2010783fe64fcfc1376c3c555d95ffe54c0a8022265e488f7ff6debfdbf5f33bff3217e,0xffdbce6f7ee1fbffef6731efdc3f7f8076f0070c3ffffffffc2f39bdca],
pack [0x82057fb0d9cc5b85040af04000041c0104d9ad07fff923ffffffffffffffffe127ffffffffffbfffffff4f3ffdbff7ffffa59116e001e34dde70cd02142a8046ffffffe52cfff6c5caadb6862e200b9802e410fffff101821bdd1c8032007307bbdc4e180d0fdfffd79000000004770000097217340000179f7600000b480288100002f3ffe375ffe573ffffdd2ffffeefef6c820029a01eaa20029a1b808001e099530c0607c331e28000804018000056e0102cb660fffb9fc301a1fbcbff880007e00008ee070072be00a3f00007f3e87c00017f00017f00005f1fc2000782b3fc30181f24c70554115ffe5413eb6cc2ffffeec7400100803000002b402071,0xfff8ce6b5ce1dbffff67316b9c3b7f8076f0010430ae7c87f42539adc2],
pack [0x87fbffbfd8405bb70ff7f0f0060c3d2b9f21fd000000000000000000010000402010814f34614792d1a14232b120682249a1801bb244ff4ef7082003f07fc24d1e5b4e9ffffacffdbf89fe96513febf802e430c967b505861fff5fe0b200500000dd0000010fdeffe39000008107ff007d0f02f834081043ff8601020b0ffc09100443c000010a001b813436ccd9a1b7701f4024002b9f1f54479fbdc07f867de000ac000007cbb51b8080d0c91ca024701980a802003ddb82400021fbcbff880005e00008ee0000129d80a3900003afe874000174001151000078edc2010780026400001f66d73ffe37ffffff3ffffddfffffffb7ff6de1b83a5f33bff30171,0x47d38e6b2e600fd1ef610165cc01fa0076c0070c3f55901ff7ce39addb],
pack [0xfa05fff0d9cc5b85f40bff40000c3d0104d9ffe522200100488441885f048040201081480401441210204230a000080000200ee4400200b1088712fe0b8080451058488108c28002205200803f200b9802e7ff0167befe7ffbdde01fc296730644dcb6180d0fdeffcb9000001014773800c98ed0f401012fff0e00202eb801791000038000010a001b80000000d00001102f5366002bc0deaa679fbbe4008001ef66530c06fcc33e3b808080c01de0207000102cb660f2239d8301a1fbcbbf880002e02028ee070073a380a0702027dfe80c0405db00112f000070f2020007bd4d98301bf324f8000010a001b80000000d00001174c00101803af01038002041,0x47fbce6b0c7e2fd1ff6731618fc5fa7876c0030c34041367fc2f39adc2]] [ pack [0x400200e03203e0387f02583fd52c7b8700007e1fffb6b07c392c194180398671fbbffbe4581a8600e7eeffe],
pack [0x7f00333f8dfaa945ff005acfcaff545c87ff801fe02b5fffc030104000201c6e3fe01f016010800080ff800],
pack [0x5c00c07dc9497d005c00303ed22bd3b80000e0001ef001193ff9507e307c600fe014647fda81f4a03f800],
pack [0x7c00007c000c00001f00000f80cf80000e0000848810010000182cf839e300014002000060758c0600],
pack [0x1]]))); let yx := (inflate 17202 2280 (minus hi lo) (lookup2 2280 3 532 14 [ pack [0x0],
pack [0x7],
pack [0x7],
pack [0x0],
pack [0x5],
pack [0x7],
pack [0x0],
pack [0x1]] [ pack [0x3ee0],
pack [0x7ff],
pack [0x13],
pack [0x3fec],
pack [0x39f4],
pack [0x2b41],
pack [0x19c0],
pack [0x263f]] [ pack [0x80011800e633ffff0002500ff9f3c2fffe067ef00002cc00000000000100005e7800000730604380c181f2f2b360682249d9e0000db80000000000020000bdf00e030607cbcacd81a089276fae997697fdbfdfc9ffffff821fff1c80bd699cf8003f01e7f3fffeffe0ffffff6eec77c7e73903f83bf6eec7ff87fedddb0e5c0ffffbbfcc001d8a001b8d3012eed98097700fc01fffff803c01f862fc000ffffff00000f3f906fff126ff7fff7ffa1fdfd91fffe003000007e030303fffc3b07f878023060ffe78fb9ec1ffc813060f8c1d0460c170fffb01919878e03ffffffc00030303fbeffc00001000001013436cc09a1b664c7ffff4ba70afefecbfffcd,0xe719ffffe0cc00398cfffffc1a87fffcff8f3c1aef8180039c67fff],
pack [0xf8019800c0007bfff0035f000000006bbe067ee8000410000000000001000040a0000000000000000000f2f0a24008000002000000000000000000020000804100000003cbc28900200000002f5fe2f658a41001fff0047bffffe01fc0001000001d0000010fdef8209000008107ff007d0f02e830081047e08601020a0ffc091004438000010000010004240000212000034006002b80dc00679fbdc00f867fef00000000fdcffe22fe36de49f95e47d91ff0f34a9f0003a00cce61fbf7bfc878783cd9d8ef80ce1281e7941cd9df8ffa879b3b50cb95816e67f0003e19ff800000cce4177fc0c001d8a001b8c000022d000011447f6dfefff50f23ecbfe1cb,0xa400f7fe008c0030001effc01280076c004000bfff8180029003dff]] [ pack [0xd620bdc419fc211ad017ba030211f0e000f0007c1c1c00080018000e2001c218801564d92000002027fffffffffff68000e1001c0230801a0000202dfffffffffffd9],
pack [0x3620f1c419fc2106d01e3a030210100000000000101325964b285bb21b600178480c63d8e00000733800000000000985bb22b60004f110300000753e0000000000024],
pack [0x800048000e00007000090001c007ffffff7fff801c1e000c0018000230018378c01d6280e000000008000000000009800023001806f1803a0000000e0000000000027],
pack [0x600034000600000c00068000c000000000800040000000000000244c04804000080005211e000000000000000000000244c0480400001000000000000000000000001]])); Veto.mk 17202 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 1862 7 169 13 [ pack [0x6a],
pack [0x1d],
pack [0x40],
pack [0x7f],
pack [0x40],
pack [0x70],
pack [0x4],
pack [0x40],
pack [0x74],
pack [0x40]] [ pack [0x4d2],
pack [0x5d0],
pack [0x1c1],
pack [0xf57],
pack [0x0],
pack [0xc60],
pack [0xc58],
pack [0x940],
pack [0x177a],
pack [0x0]] [ pack [0x80390051561f207800087286d0c1e40f3d83e04431c042861802005c0185b07c081e0020bc1e83078103c07c0181e02890c3070007f0d3400e08014000034ef8000ff001486d008000d3400e08014000034ef800290da010001ff0ac887708040eb4400186180d0650016360261c8390b6358048088d815048c914001934410a80009002a7d303b80361c750c54031500b4170c012d1828380b22284852d7f75ae5bd50c1a71360df701ff085232800d82c130e41c94a9d40120446c04a1232450092a48109400090117ca603d806c385b35fdd734f75462a018a805a0b80c1b9b082df702ff205],
pack [0x1596b90051040f20782ad972841041e40f3dafee4cb100408618565a5c0184203c081eab64bc1081078103c5fdc991802810c30701fff1c001ee046f4003f34ee900fff2030050000681c001ee046f4003f34ee900600a0000d05ff0aee84600f708b00b01ac1a192c5000400007283f0c162417b5c008004168c07adc08000102078f6b808000008271010105c4007100180300d682c08083adb00080873c337800080fa502010003d16101004662800000803941f87409105ed700400085a301e9c10000101078f6b8100000042720200870cde000203ee20038800c01802508000803d16201004],
pack [0x610000000407c058002600001000f80b7f85e1f300000002170184000000201f0016009800008003e002e0bc376000000042e00107fcf000ea3b800003f040ce80f17c00e020000100f000ea3b800003f040ce801c040000201fff828000011400000491ff3e3c82b8004000005581d000240008000800414001240000000002002010000000008300000104f0003c000e01c0e100000081c2000000820f73b40008070e70010002578b80004115c000008002ac0e800110002000400085000494000000001002010000000004300000087dced000201c78001e000700e00e70000802578b80004]] [ pack [0x2c5ba0858b047d00101fe36a0ea249e835074f4a06],
pack [0x1a347a6b46835100000222d25fe0123194aff18c029],
pack [0xc18441183009e005807dd2400e0000000007000000],
pack [0x102000420402800000000c00100001003008080006]]); let marked := pack [0x40000000000000000800020000000000000000000000000000010000000000000000200000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1862 [caps.take 5,caps.drop 5] [ pack [0x2ff6fdde752d10b8fa5fff6ba9aa06371f49f7bfff330e0559fe8fdbf6f9d8b882eb3e9ffdadc6d018dd67d1f7ff761702c73fd1ffefbff97bf1ebddef7c00ffefd660fd907902d88a6c397bf1ebddef7c00ffefd66f205b114d84ffffdce24c70ec4aa34b9d57d2b7fcca7e3ec569fffb8ce6f7fff9b1b61f6c6860839bb9c9c0fbe9ffff8af966665e94284e8938324e0c82104df91f68e83bf726c9c8509ffedc6ddedfdd9df286de7b5b782eefe693fb3c2b4fffdcccbbbfffed8da85fb1a18239f7b1380bfe9fffcd75acd635e285266a7ffb339fbb649c192706410827db6f439ade7b6b781e],
pack [0x3bffffffffffffbfabf7fffffffffff7f575ffbfffffffffbe74fffffffffffffefeeaffffffffffffdfdd5ef7fffffffffbce9fffefbffffdf1ffffffffc0fffffff0ffffffff6ffffbfffdf1ffffffffc0ffffffffffedffff7efffedfffffbefffffdff7d7fcedfffffffffffffffffffffffffffffdff5efffbd7ffcffb7ffcfffffff7fbefdfbdffffff7bfffcffff3fdffbfffffffffffffffffffd4ffffffffffdfffffffffdffffeffffffffffffffffffffffffffeffffffeffebbffef5fe7f7efffe7fffffbfff5fefddffffffbbffffffffff7fffe7fff9feffdfffffffffdffffeffff],
pack [0x3fceff9a370721bffbff9fef383c0c37ff7df7bfff7f1ff6dffefcfdfde6fedefafaa859bffbf5dfdfdf550af7fff6f7fac90e89fc8d3ffffef1feeed6ffc0fffff9f0ffdaf22fff3fff7e98f1ebfcdd7e00fffefc7ff793960d30ffffdfe67ffeef7a808fbd61c8bfc7701feecc7f8b7c7f7bff6b4654fdffecefe91c785f90dfff06d6870be01bbfd1941dffbedfffb7ffc6f95e7fecad3fbfffa6f9605bf7ffbf4fff51e2e87e141ec2e7d737fffff9ffd433ffdbf9ffda2fff0dffec603de0f783f7f9fc8c0ffff87eff7f63000dfdc603befdfda3ab7fff27ffc9febfd7f4fdfe129ffda7d77f],
pack [0x2b3f7bf5fdffdebea1566ff7effbf7f7d425ffbfffb3efbd28744f3be7d9d93916fffefe7f8fcae0b0dfffdff7ff7f1fdfb7ffdff36fbffe98f1ebfdfd7e00fffefe70fff7fffc9cf069bffff1feeff6ffc0fffffbfe4dffefffeeffffdcfbc808fccffff05c5fd6dfffefea3ff7ffffffbffe97fff9bffe508f783de39fbdefe284fffffbf7bffce10e6fee423ffe4fff93fd7faffd3f7ae17cfbf94effdfefbf6df2d6dff2bfc3ff9ffd97bdfffe381ebb3feffc7fe77ffffdadf2a7f7ffb3bfa47c6b3e1bfff06d6f8d4783bffdf283bffbdffea7fffd5f6fffdbffe37ca9e6870bff1ec2d7bdaf],
pack [0x3fffffffffffffbffbfffffffffffff7ff7dffbffffffffffffefffffffffffffefffeffffffffffffdfffdff7ffffffffffffdfffefbfffffb1fffffffbc0ffffbfb0ffffffffffffffffffb1fffffffbc0ffffbfbffffffffffcffffdfffef7effffbbfffd7fdeffffffefeffffffffff7fffffffffffffbafff7dfffff7fffffffffffbff67dfffdfffffdfbffffffffffffffffeffffffffffdfffffdfffbff79fffdfffffffffdfffffffffffffffbfdffffffffff7fffffffffffff6bffdf7ffffefffffffffffffcefb7ffdfffffefbfeffceffff7fffffffffffffffffffffffdfffffffff],
pack [0x3cfffffffffddebbf0afff6bbfbfdf572b49fe3dfbf2ef2ffdfa23fffffffffeeaeffc3ffdadfefefd5caad1c7bfeee7b2ffbf453fef9cbfffb0f77edfdf80ffeff5a0ffed7dd26ecefeffffb0f77fffdf80ffeff5afba4dd9dfdefffcdcd8fec4eb1bf624fc69dcfdfa7fdf7fff6ef7d0bdfffffbdbffb79f6f7ef5fdbfeefefcfb71f7b7fddfa73ec67be37f8ff9b3fe6cfb9efffaffff7ebfff5ffedfd4fbfabebfffdf7f7fffeeddbffd6fdefbd3fefffefb77be81fdffffef0ffdbb5fbdfbd7c3fddfdf6bf71f787fbbf4dafc0f7c57fbefea5fffff67fcd9ff367dcf7f7ffff7f9ddbffd6ff6],
pack [0xbff17f3bc33b3b6ab97e2ffe15e7df6d575f79f1b7e11f4aa74fffc5fcef0cd9ed2aaff8bff8573f7da555ef3e36f08df994e9fff00844e9cc1eaa8107740fc3c6e70f3d3923f0533018e9cc1eaa8107740fc3c6e7247e0a66036110fdfef79befdefcdff695e8e9e5fe038b8cefdb83fefd99c003e7c5c60cceda91fe0fd91d304fe007c1fba78d19f9c3ca33edf4fb7d3cdf9bf15bcf191fe2fb1e331dfee47ef6267d07230021117e38095733efc19e33177edc1ffef4e6000f3e2f4a133b6a47c1f3a3b940fe00783f74fa589f387ab13b91fb5e1cf5f6fa7dbe9e6fcd874c1080417e380956b],
pack [0x17f6fddf47efffb95a79ffffffebf7f77e19f9bbfffffedf5fee9fdbf6fd1fbffee55687ffffffdf5fddff85377fffff6fe7fdd2ffef3ffa43f1ff77ffeec0f7ffdbf0fffffffdfff5fffa43f1ff77ffeec0f7ffdbffffbffebffafffacbbdffc257bffe14fc69dcfbe71fc7e7fdf2c7fc516f7ffb4747ffffe7bfcdfc76d33e7fff07f686db619fbfd1d1d7ffba43ffff2fcbff5afeee8f7fffdf4ffd86dbf3bfb61fff5fefefffffdc8eefff3ff73be69fcfef963fe351bdffed1a3fffff9eff37c75a67cffff07f686b46b3fbfd1a3afffbcefe0efffd7d21ffff97e5ffafefbfffffdc8edffdbf],
pack [0x3fc9efbeffd82dbffbff9d9f7ec4aeb7ff7dd838ffffffffdfeaff27affbff6166fffefe765ffb253adfffdf071ffffffff7fd5e70efbfffffb1beeff699c0bfffb990df2c6247ff4ffe7fffb1beeff699c0bfffb99c48ffe9ffcefffbdfffe77effff3bffbd7fd6f3e4dff5d5b9f1cfebc0e463fffda303ffef9f7ca3cfb36b3ffffffff9f666cfffcf6bd3ffbffcbe90fff6f8ffea7ffec675fbdd1effdfae9d419810de7f70ac8b4ff7f80ac0e727f756ebcf8e7f5ec0a19ffffd180fffbe7df2bfb6e565fffffffff6ccd97ffcfd7a5ffaba75c810237ffe5f487ffb7c7e7fc2456d4ff7f80ac0],
pack [0x343ffbfdcffedebf52687ff7fff3f7d7ea4dffb9e4cff24ffffef0fffdf73ff6fafdd481fffbff9fdf5fba93f73c99f927ffffdfffefbfd96351fddfefb9c056efd7e0bfffbfff23ffffd96351fddfefb9c056efd7e7ffe47ffffeffffcb94fffe529ffffbfd77deeebfbfebcb77df7fe7f7f4a1fffffb23ab27ffd5ffff6effbd5bf9ffffecdfe7465ffffb8c8923f248fcbb96f9ffdf4ffff3f7fe9fff5f964cd1fd08dbdddffdffde7f7a7ae85dffef2dd7befbff3ff6e297ffffd91b969fff57ffeddff772ff9ffffdb9fcdc35ffff786a5933fa1c136491f9247e5dcb7bdb7effffde7f7a7ad8],
pack [0x3ff9effffffabf87fbfffd9fffd6fff0ff7c0fb8e4cff1ffffdeffe7bfffffe5fe1ffefff67fff37ffc3ffdff71c99f8fffffbdfffef8039ef70f557ffe7c02ddebfd07d3ffdfdfbfffff9ef70f557ffe7c02ddebfdfbfbf7ffffe0007dffff7feffff7fffe17e1ef5dcfff9d93beeb7e7fffdafffffff6feaefdffdffffecffff57fffffffd9fffd5dfffffa9b9effe7bffbff7f9efffffd7f3dfffffb7cf9a44ffff6b9fddffedffdc0d6ffffbeae7ff64f3df75bf3fffe6fffffffb7fb5bf7ff7fffddbfff6bfffffffbb7ffdadfffff95a6913fffcde7cf7ff3dffdffbffdbfeff7fdc0d5ffffb],
pack [0x3ffffe6ffbffff3ffbfffffcdffffbe7ff7dffbffffdfffbf7befffffb3feffffcfffefffff67fffef9fffdff7fffffffd7ef7dfcfefbffffff1ffffffffc0fffffff0fffffffffffffffffff1ffffffffc0fffffffffffffffffeffff1f7fbffefff5fffffd7fdeffffffffffffbfffffffbfffffffffffffeff7fdffffffffffffffffffffffffffdfffffffbffffffffffffffffff3ffffdffcffffff9fffffffffffdfffffffffdffffffffffffffffffffdffffffbfffffffffffffffbfdff7fffffffffffffffffffffffffdfffffffbffffffffff7fffffffffffffffffffffffdfffffffff]] [(inflate 1862 7 (marked) [ pack [0x1e],
pack [0x7c],
pack [0x0],
pack [0x3]]),(inflate 1862 7 (marked) [ pack [0x0],
pack [0x7f],
pack [0x7c],
pack [0x3]])] (inflate 1862 7 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x6e],
pack [0x11],
pack [0x7c],
pack [0x7f]]))),
(let baseCode := [ pack [0x25795beb1576965ab76d15aa9152ab351ab954b5ee555dd9d5dc8b5e534364df57534aaaec6a525aa574769a6a9498d6562576c164d5adb2ea454abe6af9a98aa4abcd1b5caf9a971b5d525795beb1576965ab77ad25959498eeeda2f132df6ddde5eda2f52abcf7797dbacf1ba932ebacf1ba932eb71bb39d0b275c6ece742c9d6fb72fddced178995cedcbb8dab55c59cd1ceb53972efb6eb3c6ea4cbadb3d678dd49975e5baf2dd6de6eedb72f5bbb6dcbbbcbfac556d62abd671b5272d6d9f6fbe373fe6fb72fddced17a955cedcbbadab95571cd0dd357267bedb8dd9ce8593adb3c6ece742c9d7188ad8c457ace36a4e5ade5baf2dd6df7edf7c6e7fcd,0x6fdf776de7bbcdfdf31dfbd6f3befdf76de7bbcdf7df31dfbd6f3bd9152470c96459b3a1c12c9dff2ef593779fef9ff6df7db9f76f3bf6d4f76de7bbcdfde31da9c6e29f6d4f6de7bbcdf7de31da9c6e29c3259166ce8704b277f9775c9bd63f63ef3dde6fbbb714eeeede5d5b5ad2caeab5e7347e5df575b4aaaec6a525ab57476bb6ab498d6d62d76c965d5adb2ea454abe6af9a98aa4abcd1b5caf9a971b5d5],
pack [0x967bfbf159e2a4ee27f8d733cd7b3ed7abce5fd9e499c9ff8c1ffa72f675af76721a78ae42b37713364720ab4cedc567e2b9e2da4f713febcf35ece9cba2bc62f2cea9c84ada2bcdd04bb967bfbf159e2a4ee27ffb7b5fb04dffff7bff7ffddbeedb7f7bff7fdb7bb6dfff96aebbd6bff96aebbd6bfff2eaf5dd6dffcbabd775b7fffef7ffffbdffbffbffbdf7a9b3096bd9d7bd36bd7bbfffe5abaef5affeffcb575deb5faeebd775ffbfffffef67fffffbde5ae7e5772f2bbbecebd65b67feebfadd7debffffef7ffffbdffbffbffbdf7a9abcc25d9d77d357aeeffff9757aeeb6ffeffcbabd775b7fcaee5e5777d9d7acb6cffaeebd775ffdd7f5bafbd7ff,0x7fb7fffedbddb76b5adbf6ff9b7ffb7ffedbddb77eb5adbf6ff9b7f4ddb33b9a4e93a63b5b49f77a7ba6bdd6f5fef5ddbef76f7ff9b7fffb7ffedbddb76b5adbf6ff9b7fffb7fedbddb77eb5adbf6ff9b7ee693a4e98ed6d27ddebdd69ee9bd7bd76deedbbfffcdbffffadb5b2ffbdafffa72f675af76721a78ae42b37713364720ab4cedc567e2b9e2da4f713febcf35ece9cba2bc62f2cea9c84ada2bcdd04bb],
pack [0xdbf407c6a20dcb015e2620de620de420f661806ffb663788e37e25c1288491038dac8511b7df8da4d998db2593236fbc8d4a0decb10ae48039883790104f66141b7912358104f6602d800dbf407c6a20dcb015e3a1b104eb6ba4446024268ccb6a4924602432c95a92489232620d8981232620d89812466630689c091998c1a27027ec63c88230121371bb189a066cb6a4a21188ce449819248c988362604e69193106c4c09006480324d2444ec63c9113b188c8173a98d9d4c581c7009290262122486c63b27ec63c88230121971bb189a0664b2daa21118cc8920649233318344e04e691998c1a27027531b3a98b038e01252049006480324c424490d8c764,0x669222264ad491301400d252112e6922264ad4912301400d252112c401911c2cb32cd8c32d963039881e440e10c610ccb6d323222112e26922264ad491301400d252112e2692264ad4912301400d252112f0b2ccb3630cb658c0e440e6207843843256a489111089644424908e0a1882625c1288491038dac8511b7df8da4d998db2593236fbc8d4a0decb10ae48039883790104f66141b7912358104f6602d800],
pack [0xffff6ffff7bfffddfe26b0fe6b0fe6b0fe6dcd7ffff7bf8cf3fd97c7dfe27cefcfb7ef99ffffcfbfeffeff96ff9bffff7fe7bff7fcefe48079ac3f9b787fe6de1ff9bfbfd7b7fe6fbfd76ffff6ffff7bfffddfe3c24e888db024441068588b2451a6a410684cb49469a8940d1d127f7940d1d127f7928191c897f3ca0647225fcf27831bc8e608342c4c20c69c3fdfffdf7f8e57f9f3e779250347449fde490a068e893fbcfdde7eef24e2444831b891120c68340fdfcefefe77b030e36dff259721b60317c27831bc8e60834264c20c69c3fdf7fff7f8ea7fbe7dde4940c8e44bf9e490a0647225fcf3bf9dfdfcef6061c6dbfe4fdde7eef24b2e436c062f84,0x644a2225a4a34ebc6f8c8962208e44a225a4a34ea3c6f8c8962208c3834cde37fdff7ff0b6ff8ef7e77df3bdcbc5cbb2450c9ca22208e244a225a4a34ebc6f8c8962208e244a25a4a34ea3c6f8c8962208f8dff7fdffc2dbfe3bdf3bdf9df72f72ed251a7511110464441a687dcc2744597c7dfe27cefcfb7ef99ffffcfbfeffeff96ff9bffff7fe7bff7fcefe48079ac3f9b787fe6de1ff9bfbfd7b7fe6fbfd76]]; let ends := pivots (width 3335) 15 baseCode; let startsPilot := (width 3335) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3335 startsPilot (fun x => ([ pack [0x39dcee717391ddc7e75dc51bb6a06c00976d40d3a293f80a5b5ffd7437cc052daf7ff3],
pack [0x173c59f70472bfcaff403dffbfe46f829f7fc8d35d6cd80f82aa9d75338c07c1572a63],
pack [0x2fe8bfa720008f426d4dfdf81be46f829f4fc8d3f17f888563dd62ff074045fddb4011],
pack [0x103440d157f3728d9a50010fa6040782903408011ec0708bfbb01f8a344442b1ec75d0],
pack [0x2fe8bfa777e3728d9a5df9d7bd4463820f7a88c2faf36883fbf7f3cf36cc41fdfb7fb3],
pack [0x38d4ff7777b1cd4ff75ded77b9e068000f73c0d2afbfb00e997ffc7101c8074cbc1ff2],
pack [0x620118604622208180038eb03e00f829607c011554c00852080028a00004290400000],
pack [0x3fdce65173d3fdc7655dd5ac2ea42e80985d48515ffff885f97de2ff074042fcbc77d0],
pack [0x2fe8bfa62003728d9a1000d49944418209328882e293b00c78ef7f8b348c063c775da3],
pack [0x1010404177e08d02645df82996a02b02132d4050bd6c008b82078d34318c45c1031e63],
pack [0x2fc8bf2057e37c8df20df9e63d4444000c7a8880efbfb08efbfa8fbf04c4477dfc4a31],
pack [0x20008600000200080000100000000080000003000048000000704002080000002182]][x]?).getD 0) (groupPaths 7 (width 3335) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xfe78e55fffbffffffffffffc1e1b03fffffe180f8a7f86bff5e38cfc47f879ffcf1cabdffffffffffffe0f0386fffffe1c07ffbfde3fffff1fffffd7fffe6fffffffffffe1ffffc8104b88108bfff7ff7fffffffffffffffffffffffff88c005040085ffb7fff7fffffffdc000101ecfc7ffffe3fffffaffffcdfffffffffffc3ffff902097102117ffeffeffffffffffffffffffffffffff11800a08010bbff7fe1ffefffffff7fffef83ffdbe0fff6f87ffdbe1fff7d9fff7fff7bffffffffffff83ef87ffdfdf0fff80f05d65d3e5d3ffe00238e097c1ffe53ffff9bfb3ffefffef7ffffffffffff07df0fffbfbe1fff600238e097c1ffe03c17553ffff9b,0x78b3fc35ffaf1c67c53fc3cf]; let hi := pack [0x10702a00040000000000001e1842c000001e3f075807900081c1303b807840020e05420000000000001702c61000001e1f8004021c000006000000800009000000000000000003788b437807400080080000000000000000000000000773e0afbe07a00480008000000023f006f20303800000c000001000012000000000000000006f11686f00e800100100000000000000000000000000ee7c15f7c0f4400801c00000000000000107c00241f000907c00241f0008220008000840000000000007c107c002020f8005b06a0182c182c000f81c704683e0018c000060044001000108000000000000f820f8004041f0008f81c704683e0016c1a808c000060,0x74c03c80040e0983ac03c20]; let ij := (mergePlanes (inflate 2143 1588 (minus lo hi) (lookup2 1588 15 166 7 [ pack [0x23d2],
pack [0x557],
pack [0x5828],
pack [0x7fff],
pack [0x6d8e],
pack [0x5d90],
pack [0x2d80],
pack [0x27f]] [ pack [0x40],
pack [0x50],
pack [0x66],
pack [0x3f],
pack [0x7b],
pack [0x2c],
pack [0x5b],
pack [0x24]] [ pack [0xffffffffbfffffffff7fff00000000000000cc1f437ffffffffff7ffffffffef8000000000000060cf837fff7d5d03da7ad5b7e5de0c00000002f90006f061e1e3013d02f55b227900bfeebd6c117a081fe5c420000040ee1e2fc03da7ad5b7e5de0c00000002f90006f061e1e3013d02f55b227900bfeebd6c117a081fe2aaffe0a057fe0a02ffe8455908ab21156422adfe0a057fcd2c5949da296f7422adf422ac667ffffc623e1d76dfb4f6ff8280bff34b7165268d2ddd08ab7d08ab11f0ebb199bf69ed],
pack [0xbffddff9ff7ff7fffbffff4494250a109250dc673f801bc03bff37f700ffff6fa24a12850849286ac3bf800393730425850a48fa5953aa499336f64936ea9ffed0e53d02314b48590483ca9c61016a0a48a6fcc96ba6aa4ffddb90425850a48fa5953aa499336f64936ea99f8d0e53d02314b48590483ca9c61016a0a48a7bde4a0a056c20a02ec3fb7b7f6f6be14d7c29a500a054880020416258010dfdbdb3fdbdaf9ffc873dfffeded784b0f940280b22c008e185962c235f0a6cdf0a699ff6f6be6f0961f],
pack [0x6002214740c009d19e9c0066dd374e94db74dd3f7fffe63fc428e80cff3a33d3b36e9ba74a6dba69dfbffffe6eb20000010a48e258021324488af0248ee016e740e56d06755b4e79859feebd6191fa0f4fe68cde31c8015f3ccdc0000010a48e258021324488af0248ee016e740e56d06755b4e79859feebd6191fa0f4fe5577b60a955bc0a92dbd03a82075040ea081d41ac0a957ff2d1a2a0005680481d40381d40241033884efc0ea4c800026b02a4bffcb4068a8012d01207500e075077e0752091900008],
pack [0x3000e5edce600193d39c2100000000000000dd27030003001cbdb9c600327a738000000000000069d383000312be0000027093fcfbfcecdbb777ffdb77ffe7f66c0931614c348261305c7c23901170080724f701ce37be4edd19c0000027093fcfbfcecdbb777ffdb77ffe7f66c0931614c348261305c7c23901170080725556020200100020010107ada0f5b41eb683d6c5202003ff2c18200005600783d6cf83d6c524e44102efc1eb65000079480800ffcb006080012c01e0f5b3e0f5b77e0f5b148a0000f]] [ pack [0x3fffa97fffa9500000000f56000000007e58f92c7c],
pack [0x2d40002d40000ce000a9000067000fdf87efc3],
pack [0x2a1292000f5450949000018000c000]])) (inflate 2143 406 (minus hi lo) [ pack [0x3f8f8fe3e019f80e6ec397b007bc0c7bef21017dea18c02135efbca56afbc0018bb76fbf14bef2a3e39bfdabffefbffdbdb7eb],
pack [0x2be2eafbb808d695d1757ddc02ab4d7aef085ffffa9affffc5ebbc217fffea6b82040823ff28a9dfe3ffe387ffca2bffe393a7],
pack [0x186de61b7819b68c36f30dbc079b407bef00003ce000400021efbc0000f3800000000003040822a38399b08cc1020b99b0854c],
pack [0x410110407e6096208088203f844b28410f7a000056500001a1043de8000159479f3e79c009654001c000c70002594000c6810],
pack [0x71071c41fe43fe3a808e603f05cb1000029440000820739040000a51000020870000000000829221000108000020800109244],
pack [0x70611c1fe006a018308a0ff0035101002945410a9a8718040400a515042a6a7850a080008a2920006400c40022886400d244],
pack [0x3c8f9f23e406497e47cf91f20864bffeffdee43ce5e747181ffbff7b90f3979d860c1863ff618dafff9be313ffd8639be31b53],
pack [0x3b9f8ee7e3fbf01defc777f1ffb80efffff7bbffff7df8e7fbffffdeeffffdf7fffffffffffff6ddeffffffbffffffffffedbb]])); let yx := (inflate 2143 406 (minus hi lo) [ pack [0x146073181c003fea30398c0e001ff0000000000000000000000000000000000000000000000000021000000000000000000000],
pack [0x3fff8fffe3fa781fffc7fff1f9bc0fffffffffffffffffffdffffffffffffffffffffffffffffddffffffffbfffffffffffbbb],
pack [0x2b928ce4c3ffc015c9467261ffe00ffffffffffffffffffffffffffffffffffffffffffffffffffdefffffffffffffffffffff],
pack [0x146d731b3c05bfea36b98d9e065ff0000000000000000000200000000000000000000000000002221000000400000000000444],
pack [0x28000c000004001410060801f840000008000000000000001a10435a800015940c180000ebc300001c000044ebc20b99a08914],
pack [0x28928c24c3e3c01449461261fe200efeffd6a03ce56540003bfbff5a80f39595fffffffffffff6adff9beff7ffffff9befed57],
pack [0x30070c01c1807e18038600e0183f10100295fc31a9abfffc40400a57f0c6a6a00000000000009501064100c000000641012ac],
pack [0x3f6fffdbfc1dbfffb7ffedfe07dffd0100295fc31a9abfffe40400a57f0c6a6bf1a3471cab145b7e60665f282ac514665f36e8]]); Veto.mk 2143 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xc,0x3f,0x0,0x0],[0x0,0x0,0x3f,0x3f],[0x0,0x3f,0x3f,0x0],[0x3f,0x0,0x0,0x3f],[0x0,0x3f,0x0,0x3f],[0x0,0x0,0x0,0x3f],[0x3f,0x3f,0x0,0x3f]] [69]) (Trim.mk 143 [[ pack [0x447e88fc002c018968001600c02e2101085c],
pack [0x3bff77fffdffdff9fffeffefffffffeffffd],
pack [0x4c8199020200200600010010000000100002],
pack [0x7fffffffffffffffffffffffffffffffffff],
pack [0x0]],[ pack [0x1000000000080000000000000000],
pack [0x22404480ac00000000560000000000000000],
pack [0x0],
pack [0x22404480bc000000005e0000000000000000],
pack [0x0]]] [ pack [0x445288950000dcc16880006e6029f98bcc51],
pack [0x777eeefdfffffffffdffffffffffffffffff],
pack [0x667c88f4dfff0f7a4200291fbaa9ce7a40ff],
pack [0x555eeeed2052fffdbfffffe7fd7fc81fff53],
pack [0x777eeefdfffffbff9ffffffdff7e7ff3fffe],
pack [0x7728ee48fd8d28c7fdfec69460d67ff7ffae],
pack [0x447eaafc027bcf78f2013de7bfff8e7c73ff],
pack [0x7726ee39ffe43f2e07fff21f97927ff7ff26],
pack [0x667cccedffffe1ffdafffff0ffc42115088a],
pack [0x5522aa19823ffc8fbfc11ffe472fb1898c5d],
pack [0x775eeef4ffac33f76d7fd619f8fff7ffbfff],
pack [0x777eccfd7ffff7bfffbffffbdfffffffffff],
pack [0x777eeefdffffffffffffffffffffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x5d5b6deeadb6ffeadb6f7529b3ba94d9ffa94d9fbfbeafecfdffbfd],
pack [0x7edd977f6ecbbff6ecbbfb765dfdbb2effdbb2eeefffbbf77ffffff],
pack [0x4f17d9278bec9ff8bec93c5f649e2fb27fe2fb26279e67f13cff9fc],
pack [0x4f06fca7837e5ff837e53c1bf29e0df97fe0df95979e67ecbcff9fc],
pack [0x4800002400001fc000012000009000007f000004079e23e03cff9fc]]; let ends := pivots (width 219) 31 baseCode; let startsPilot := (width 219) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 219 startsPilot (fun x => ([ pack [0x1e07c0800000081],
pack [0x1e07c0c46110081],
pack [0x140140846110001],
pack [0xa0680406000080],
pack [0x140280446110081],
pack [0xe05c0c40110081],
pack [0x46010000],
pack [0x1a0740c06100000],
pack [0x442110000],
pack [0x4000081],
pack [0x440110081],
pack [0x140280446110081],
pack [0x140280000000000]][x]?).getD 0) (groupPaths 5 (width 219) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x66da19b6866da19b6866da19b68fff]; let hi := pack [0x912424490912424490912424490000]; Veto.mk 120 [(inflate 120 66 (lo) [ pack [0x3fffffffffffff00f],
pack [0x0],
pack [0x3fffffffffffffffa],
pack [0x3ffffffffffffffff]]),(inflate 120 66 (lo) [ pack [0xc1800018300085f],
pack [0xc000001800005af],
pack [0x3fffffffffffff00f],
pack [0x3f3e7fffe7cfffff0]]),[],[]] (minus hi lo) [[0x21084210,0x0,0x0,0x3fffffff],[0x0,0x3fffffff,0x0,0x3fffffff],[0x1ef7bdef,0x0,0x0,0x3fffffff],[0x3fffffff,0x1ef7bdef,0x21084210,0x3fffffff],[0x21084210,0x21084210,0x1ef7bdef,0x3fffffff],[0x1ef7bdef,0x21084210,0x3fffffff,0x1ef7bdef],[0x0,0x1ef7bdef,0x3fffffff,0x21084210]] [69, 126]) (Trim.mk 24 [[ pack [0x127127],
pack [0x127127],
pack [0xed8ed8],
pack [0xffffff],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x888888],
pack [0xffffff],
pack [0xfff444],
pack [0x444fff],
pack [0xffffff],
pack [0x222222],
pack [0x777777],
pack [0x999999],
pack [0xffbffb],
pack [0xffffff],
pack [0xffffff],
pack [0xffffff],
pack [0xedcedc],
pack [0xffffff]] [[],[]] [])),
(let baseCode := [ pack [0xffffff],
pack [0xffffff],
pack [0xffffff],
pack [0xffffff],
pack [0xffffff]]; let ends := pivots (width 24) 31 baseCode; let startsPilot := (width 24) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 5 24 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 24) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H16
namespace LaneCover.Pivot.Shores.H16
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 66 67) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H16

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 17716740096 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 17985175552 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 66 67) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H16.gone occ
