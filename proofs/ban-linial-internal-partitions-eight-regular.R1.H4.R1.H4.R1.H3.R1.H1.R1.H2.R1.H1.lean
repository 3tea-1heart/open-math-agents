import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
namespace LaneCover.Pivot.Shores.H3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x574ca6b295d329ac52b8e47554],
pack [0x712894271c492485638a452198],
pack [0x732994a6dcc964a55b9a4d2596],
pack [0x4cd66b5813369b5a8265b2da60]]; let ends := pivots (width 103) 15 baseCode; let startsPilot := (width 103) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 103 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 103) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x1feff6e602dd6f29a558777eb]; let hi := pack [0x3d7ebc0600bc5e01a5105b48b]; Veto.mk 102 [(inflate 102 61 (lo) [ pack [0x29fff68ffbfffff],
pack [0x2829f28a387a9f8],
pack [0x2828f28a382a8d8],
pack [0x0]]),(inflate 102 61 (lo) [ pack [0x1cfcf91f7cffbefd],
pack [0xe6e763fffe99e38],
pack [0x1dfdf9d75c7f77e7],
pack [0x0]]),(inflate 102 38 (hi &&& lo) [ pack [0x2fbd800000],
pack [0x3fff801fff],
pack [0x10427fe080],
pack [0x0]]),(inflate 102 38 (hi &&& lo) [ pack [0x2eb9aa9fdf],
pack [0x35d7f775b7],
pack [0x2fbd889f7f],
pack [0x0]])] (minus hi lo) [[0x1c,0x19,0x18,0x0],[0x2b,0x0,0x0,0x0],[0x3f,0x20,0x3f,0x0],[0x6,0x3e,0x18,0x0],[0x11,0x27,0x26,0x0],[0x26,0x3f,0x7,0x0],[0x19,0x19,0x27,0x0]] [58, 59, 100, 102]) (Trim.mk 35 [[ pack [0x7f7ffefff],
pack [0x0],
pack [0x7f7ffefff],
pack [0x7f7ffefff],
pack [0x7f7ffefff]],[ pack [0x7ffffffff],
pack [0x0],
pack [0x7ffffffff],
pack [0x7ffffffff],
pack [0x7ffffffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x171546245c551715455a38a8e3715489658a91a2d4ac54a8862a218d4ca8862a218d146a218b451a886345128860d144a218a50852a991a2cc554ca8a20d2c4e46834b1391a24aad2c54b1b91a44a11891a589c8d11134a],
pack [0x12a995594aa652a997299526542a990075572accd9eab99d6aa75aabb69d6aa75aacce875ab333a1d6ab33a1d6accce875aab5cb5a64aaccc57325950c8c9a84ab2326a12acb63949a926a12ac8035d52593509565db5c7],
pack [0x120904104824120907189062412090a9e506008891a830884222108924884222108c4422108b1108842311088422c4422108a59a5224808885512490482c8824820b220920824f8c883220920854f99041910490419c7de],
pack [0x1df6e7ee77db9df6e4e76f9dbedf6e5246f9df770e37cef7bd3def4ed8f7bd3def4bbbddef52eef77bd2eef77bd4bbbddef4c60c63db5f771a9edaefb74b77db7dd2ddf6df72427377cddf6df729211fb96efb6fb910020]]; let ends := pivots (width 697) 15 baseCode; let startsPilot := (width 697) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 697 startsPilot (fun x => ([ pack [0x2003c012],
pack [0x2003c1b3],
pack [0x20024080],
pack [0x8133],
pack [0x200001b3],
pack [0x101a1],
pack [0x3c000],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 697) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0xead02b7d5a0d5a03cfcebd0cfd515036d523181f8f09b67bd98c05dfbf1e35bf4f7bddfbf1e377e9ef7ffc48022612756dfff57ddc2afffdfceafcf770dfd5be7fdf]; let hi := pack [0xa000017400040009ddde000cc80150308000000e0309b610900001bf980637fe42129bf980637fc8425000000224005545fdd5688828f6547caadce200de15be3441]; Veto.mk 528 [(inflate 528 323 (lo) [ pack [0xf408007c0290f900386048806fd83ffd22200306002440000000e41052401140005f9048005200],
pack [0x500f40800020010f900386000000018300000000306000000000000e41052409950000090007fda20],
pack [0x1fc8a0000000012280000000245000380000000000801000000000000020],
pack [0x2ff0bf7e081f86f06ffc780375f9027c002dd5204f8005babffc74300882da426ac08206f038025de]]),(inflate 528 323 (lo) [ pack [0x218e870c8205e690491818387531004c0021d4200980043abae4143e4883da436ac4860ef678e35de],
pack [0x1e743872083e026026fc79fb75f9027c002dd5204f8005babffc7204c4801bc22acf8200db684215a],
pack [0x718e870c8225fe904900000845000040002114000800042298a00e3ffc07c18340ef040e2ff8e349f],
pack [0x1408175c0010f900386048a06fd83ffd22adfb07ffa45400381c00378243c951079f100000ca20]]),(inflate 528 175 (hi &&& lo) [ pack [0x603dff000fc40000010000002e000000000000000000],
pack [0x7ffffffe000000000000000001ffffffffffffffffff],
pack [0x1fc200fffffffffffffffffffe0e45002b0084007fec],
pack [0x0]]),(inflate 528 175 (hi &&& lo) [ pack [0x8400c300cccc1931998326e0007063be08690406f],
pack [0x3d6a0ffc03ff33feffe67fdfe7005e06b30f540406d],
pack [0x1ce00c30040cc0110198022e7002e67bf073d0006f],
pack [0x7c211f000fc0000000000000018ff819840f082fbf90]])] (minus hi lo) [[0xb,0x8,0x8,0x60],[0xb4,0x0,0x0,0x0],[0x7f,0x0,0x7f,0x80],[0x17,0xff,0x60,0x0],[0x48,0x97,0x97,0x0],[0x80,0xe0,0x0,0x1f],[0x60,0x60,0x9f,0x0]] [4, 58, 100, 102]) (Trim.mk 197 [[ pack [0x1ffffffffffbfdd81ffffffffffffffffffb6f807fffffffff],
pack [0x10000000000000000000000202000000000000],
pack [0x1ffffffffffbfdd81ffffffffffffffffffb6f807fffffffff],
pack [0x1ffffffffffbeff81ffffffffffffffffffdfd807fffffffff],
pack [0x1ffffffffffbedd81ffffffffffffffffff96d807fffffffff]],[ pack [0x1fffffffffffeffffffffffffffffffffffdfdffffffffffff],
pack [0x12200000000000000000000692400000000000],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffeddffffffffffffffffffff96dbfffffffffff],
pack [0x1fffffffffffeddffffffffffffffffffff96dbfffffffffff]]] (inflate 197 9 (pack [0x12200000000000000000000692400000000000]) [ pack [0x1ff],
pack [0x1ff],
pack [0x1fd],
pack [0x1ff],
pack [0x1ff],
pack [0x1ef],
pack [0xff],
pack [0x0],
pack [0x1ff]]) [[],[]] [])),
(let baseCode := [ pack [0x52254842b4e2765492b4e27652a4c924a28ad389d94ad389d94a28842b4e27654a52b4e27654db8ed34d594e4a95a713b295a713b2a4218666a5a7569c4eca54d32b4e276528a38d4b4ead389d94ab4e27652b4e27654843044d4b4e2d389d94a926569c4eca51471a969c5a713b28549948a9952644a912a54995264ac60d4ac60d4958c1a92b18352a9511b7672a7672a7672a69c7296a736729497da9d72a5f6a75ca97da9d72a4b539b394a48d974e3ed4eb94a4d974e3ed4eb94891669d729d9ca6cba71f6a75ca17da9d7297da9d72a6cba75f6a75ca72e25e3b2e9c7da9d72949b2e9c7da9d7284d1870f522434d38e50d38e509365d38fb53ae50d38,0x1ddca9269c72997a73772a61914534e394d38e524bd39bb952f4e6ee54bd39bb95265e9cddca97a7377299ab2f4e6ee54bd39bb953c99e5e9cddca66a97a73772a6a7a75e9cddca72ea7a71e9cddca5268c663c70cd5d35d32b153ae53975562a4514d5354d534c624ba65624212e99589ae9958b6da945108614a569c4eca92b4e276],
pack [0x6ae4db5a7dbedf6eda7dbedf6ae65db6bae9f6fb7da9f6fb7dabaeb5a7dbedf6eb5a7dbedf6ebefbebab2bdbedd3edf6fb53edf6fb75adb33673ed8fb7dbed5c9967dbedf6aebb6ce7db1f6fb7db27dbedf6a7dbedf6eb5b666ce7db1f6fb7dab932cfb7dbed5d76d9cfb63edf6fb65ccb7a64b732dc9b726dccb732e9ebd729ebd72d3d7ae5a7af5caef7776d5db655db655db65b6db536d95db549355b7db64d56df6d9355b7db669b6caedaa4eccedb1aadbedaa4ccedb1aadbedaef5cdb7db5576d6676d8d56df6d1355b7db5355b7db66676d8d56df6d526e4d999db6355b7db54999db6355b7db46e8e6c6ebbd5db6db68b6db68db33b6c6ab6fb68eb6,0x1576d9b5b7db5d36dd5db67ddf6b6dbedab6fb6b69b6eaedb26dbabb6c9b6eaedb374db7576d936dd5db5dee66dbabb6c9b6eaedb36ddb4db7576d77bb36dd5db66736d8db7576d526736d8db7576d5274637363eef577cb6ceab6fb6edb91d5cfdadf77ddf76dbd5696d9d57bda5b6755e5b6757ffed75d6b6d6b4fb7dbedda7dbedf],
pack [0x284ca52100804009210080402864924b2c8402010084020100b2ca5210080400a52100804008820820829008010804020108040200529266610804201008050d9210080402cb24c210084020100a1008040210080400a524ccc210084020100a1b24201008059649842010804020150c960249432509942650c9432484081084081090810212102042ad55524100041000410004010011004100083104010004410040011040100048802080041cc42008820080041c420088200800cc7c4010010400621004410040051040100110401000621004410040020c81938840110401000838840110401001483cc9c8331fc802002802002931080220802002824,0x104001240100191004100049944320080080200248802080022008200088020800264401040011004100198e220082000880208002499244010400663910041000611004401040020e11004401040020c1ce664e4cc7f34804800020080201018510cc731cc72010049009005292402401a4024036da96594a494a4201008012100804],
pack [0xf30b2c63eff7fbf693eff7fbf309a924c30fbfdfefcfbfdfefcc30c63eff7fbf6c63eff7fbf6f7df73cc55ff7edf7fbfdf9f7fbfdfb631c225ef7fbdfeff7e6126beff7fbf30c38bdeff7bfdfefd3eff7fbf3eff7fbf6c63844bdeff7bfdfefcc24d7dfeff7e618717bdfef7fbfdfa613583db584d6165859613584d4fbf7ecfbf7ec9f7efd93efdfb331999b7effb7effb7effb7feff9effbeffb6defbfeffb7beffbfedefbfeffb4f7fdf7fdb68bbdff77dff7fdb6bbdff77dff7fc88037feff9fbfe5deffbbeffbfe9efbfeff9efbfeffb5deffbbeffbfedb736e177bfeefbfeffb6d77bfeefbfeffa4f08707722002ffdff4ffdff492ef7fddf7fdff4f38,0x1fbfed27feff91effbeffb71183cbff7fcffdff24f7fdf7fdbdff7dff6f7fdf7fda47bfefbfedeffbeff9101bdff7dff6f7fdf7fdb891c7bfefbfe4405effbeffb5eeffbbfefbfedb5eeffbbfefbfedb7842438388800a77fb7f7fdff7fde6fe760f280a0280bfefe4eff6fe6313bfdbf93bfdbfa49318618c718c7dfeff7ed3eff7fb]]; let ends := pivots (width 3093) 15 baseCode; let startsPilot := (width 3093) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3093 startsPilot (fun x => ([ pack [0x6b98ccf63fef5d7ffaedfcf663eb8faeff2bf8053003f9b],
pack [0x6b98ccf63fef5d7ffaedfcf663eb8faeff2bf8053033f9b],
pack [0x918ccf60ee7457c180d5006606801a0a70a98000001002],
pack [0x6280000031081800e2e0203063808e02182078053032f9b],
pack [0x6b9848f63fef5d380000000060008002000018012013f9b],
pack [0x6280840011081843228dfcc000eb03ac6b2ba0041020000],
pack [0x1884d20a65456ffaedfcf603eb8faeff2be0041032499],
pack [0x900482404820017d8608cf603030c0cd40140012000900],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 3093) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x130001f8e00c74027fde970000e00625d300000e60031ec026c64026244ba712e98020073009fffe244fef0b98046001730089800b98045907ffffeffc96a00000000002db9bf7efde2001205048192d401ffffffe988076e0d7f46201fb346bffe8c0511114ffd18007e8880600192f0400172790188c403fffe23746bd180a7fc04c4502e4f203118807fffc46e8d7a3014ff80988a1bfbfefdfbf7ef210044011004407ff9980003001b009800001008b264b800018300198e01300600178027008b0888974b86249892084e2580d3609418b008c8001327c0100013fe00316011600831f04e25fff9fdfe000000000060418b12c7f]; let hi := pack [0xdbe0002d2000000000049b004d9800c001b0180048000002080090a1008c00020c080000000010a1000c0000019e80c00366f406001a6f80000100249001261244901240000000099e88002008492926000000104000006000810000403000004228288a0000000c81040c8938010e387e8c860c1020000001c4030408450003ca2285d190c182040000003880608108a000794450a4000100000800d0d08280880a280006024db013401340c6d981364d884000de0c00241000046816e866c00034c374201459124449c721025d249821804000378f6c401067bf2c018dc080069e334a0d115a000602009349bc3137982c6481280]; let ij := (mergePlanes (inflate 1973 766 (minus lo hi) (lookup2 766 7 28 3 [ pack [0x37],
pack [0x0],
pack [0x0],
pack [0x7f],
pack [0x3a],
pack [0x7c],
pack [0x1a],
pack [0x1]] [ pack [0x6],
pack [0x6],
pack [0x6],
pack [0x1],
pack [0x3],
pack [0x4],
pack [0x3],
pack [0x0]] [ pack [0x3fe21620000071e1b8b4440f1bfd7d0ea0d86e1bfebf8eaa83c102aaaa2306aa241f45840017c40809220903d2c00070583fe080884b200e0b07fc101109644440c4001144ab180ffbbfffff7fbdd8898c3c3f8fbffffffddfc8fbfc7570f87f],
pack [0x7f8c70ab78d8c6c333801b0c3fc7e0c061b0ec3be3fcc00342ca80100dc68005afe11a01547d000128412a984c1ee811dffe40020b781d023bffc800416f010b111554411542280633800606701c000000000003001ff81c000f3f86000007f],
pack [0x420854000000000001a0004d2502d5924912401282d5540000000000000023cf14c4c6818253c093ac902520e1070e1e011a7de7e6e0e1c3c0234fbcfcdc440c4001144ab18000000d983000c0837f3cf4d81c8cc340e04c302816a891ff5]] [ pack [0xa880a95],
pack [0x1f000]])) (inflate 1973 468 (minus hi lo) [ pack [0x7bff8004a1dc7e2c0031400707c8019cce0c003ffd9f8cfe7f66230387fffe7fff901e6626c3c0409cf850a339fffcfce18480b347000000138],
pack [0xffffffe08cb63f8100080c7ffffffec19c087f93fff21880081c86200207cf93ffff9f1e6626c3c040befff0f3ffc00c800004803fa7e1f47a1fc],
pack [0x1f7359c200d006b0800000053e63f7f3fe000de07f0783781fc1e0306d8000000019d904102842062010060003731e032080e0400000004],
pack [0x0],
pack [0xadb3ef1544b1de7ea3f53f9fff7d9dfdffffce33edffffeffffffffbfff87ffffffff67e7776d983c1be7fa7f3fffffefe383e83ffe6dff1f87fc],
pack [0xad852975c80e2181800c0ca000802226000042722d8000100000000400010001a7cc90931150202412010008080000020218424c0018009a4d803],
pack [0xadb7fff5c80621a1ad0d4fe00085a224000042102d80000000000000000100007fff969ff170a1ac568180088f01b00e0ef9c65c301e21fe7f903],
pack [0x5248000a37f1de5e52f2b01fff7a5dd9ffffbd8dd27fffeffffffffbfffefffe000069600e8f5e53a97e7ff770fe4ff1f10639a3cfe1de01806fc]])); let yx := (inflate 1973 468 (minus hi lo) [ pack [0x410fffb5fe3bffdfff3a3c086e73e6331f3fe0002606301809818c061000180000000000000000000000000000000000000000000000402000],
pack [0xffffef7fffffffffffffffbffffffffe00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffdffbfdfff],
pack [0xfffbef0004a01c4002000c1c3f7fd8c3ffffffffffffffeffffffffbffffffffffff9f1e000003c2013449d560e80c00000020038f4781f0784e8],
pack [0x10800000000000000040000000000000000000000010000000040000000000000000000000000000000000000000000000000000200402000],
pack [0xffffef7ffb5e23b9fdcfcffc3ffff7fc8873f7ffff818a1753806285d4e01da67fff9f9fffffe7fe7fcbfbfdff17fecf8fffe7ff30bf61fa7ddff],
pack [0x481d0460230305fff7819d914ff8800007d979fefff65e7fbfefefe00006060000018038100498760000d307000380340003e01806e8],
pack [0x11c21e00f0305fff7815d888318401c000081311800204c4600d820000606006065801800a7ba3701643f0f000188040a07e01802fc],
pack [0xfffffffffb6e2da1fd0fcfa00087e226630073fe3f8260600000981800010001ffff9f9ff9f9a7fc7ef584588fe9b00f0fffc77cbf5f81fe7f903]]); Veto.mk 1973 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 739 1 34 8 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0xa2],
pack [0x80],
pack [0x88],
pack [0x3e],
pack [0x0],
pack [0x2d],
pack [0x8c],
pack [0x85],
pack [0x7b],
pack [0x1]] [ pack [0x40000000000000000000aad5a43f0000003f80000000000000000000036000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000]] [ pack [0x10ce300e6],
pack [0x1f31000f8],
pack [0x100168013]]); let marked := pack [0x34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 739 [caps.take 5,caps.drop 5] (inflate 739 22 (pack [0xaad5a42f0000000000000000000000000000002000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000]) [ pack [0x3fffff],
pack [0x3fffff],
pack [0x3fffde],
pack [0x3ffeff],
pack [0x3fffff],
pack [0x3ffef4],
pack [0x5df5f],
pack [0x1b3],
pack [0x1bbfef],
pack [0x3fffff]]) [(inflate 739 3 (marked) [ pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0]]),(inflate 739 3 (marked) [ pack [0x0],
pack [0x0],
pack [0x7],
pack [0x0]])] (inflate 739 3 (marked) [ pack [0x7],
pack [0x7],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0xd2345c4a9ca9628d1628d2345c4a952a52a94a295252952928f2ab16d4b1c695589638d1638d2355c4a9294aa52494bb52c71a2c71a46ab4a94aab934d556aaaab952c51a2c51a468b12a952a54aa935334a4aa4c892ad5cbb6667aa54b222aaad4e54b1468b14691a2e25a9c9494a95294a54b222ca4bb52c71a2c71a46ab5da9638d1638d2355aac491c4891c4912a652575656aad7952f2ab1ed4b1c695589638d5638d2355d4e5932ab53ed4b1c68b1c691aad7252494d4a951c9e5562da9638d2ab12c71a2c71a46ab8972a55292496331954ab529eb1a2cc892ac51a468b14515554a4ab4a5628d23458a2aaa9694a94a54b552a54a93935334aa4c822,0x2345caaad4cd6a455162425294aad54a952942c492a54a2125255a52e50b1a2c63458956aad756b1a2c4a904529295569d56a2884a296ab5d5a8a2128a56a491d18b6c598d54a9442514a2c55aad756aa491c452d56bab555589121524a84294c82ac51a468b955ca9628d1628d2345c4a10b952c51a2c51a468b9ca9628d1628d2345c4a94b292aab52a49529642aaaab4a529085296a54a5a92a44a5292c80ab54691a2d4aa4a952ed4b1c68b1c691aad4a94a5492ca556a8d2345ad51a468b5ca9628d1628d2345c4bb52c71a2c71a46ab54bb52c71a2c71a46ab76a58e3458e348d56aa52e4a555494d4cd4a9294a94a52a594aad51a468b5ca9628d1628,0x2ab1a8862c51ac68b12955aaad1451a886516358a3458a358d162d9e884a212ea90dd2ab52b52942b67a212b67b5af16ce5295a884a31694ad9ea96b222ad686d18b482294a54aaac68b92ad6345a5d5a8c5a212956aad528b1225284a425556345c884ad6345a58925442510952ab550b53350b1a2c4822ad555aead4822a41154aaaad756a922a552884ad56a4114aaab55462d6a4114aaad555aaaaaaaaaad7566a94a2c51468b14691a2e51628a3458a348d172d51628a3458a348d1712aaa2c51468b14691a2e5556a66b522a8b121294a556aa54a94a1624952a5109696ad6972858d1631a2c4ab556bab58d16254822b4b5aab5ebb555458a28d1628d,0x2aab58d1615a5294a52aab558aaa94a52ab5b3d2b4c56476244a5ad62ea4a52a8aaaaa856aa955555a8555555294ad5ab50a142d6ad2175255552952ad56ad42ab50b5b3d285494aad6cf4ad312250b5b3d2d6a1752554ad35b3d2aeac55c68b1c691aad5aa5aab5aa50a142d5552d2aa4215294aaaa5200050b5b3d285d497525d496a52a7a52aabd241142c48942c4894b50a1755942850ac8eaa56a94a5a95cabd3be6e2c55222c4894b5ac5d4968115c9295aa95895a9d55f5a53c56aa7ac2ea95894a9514f4a52c56aa5a426b2a4b55a17525d496d32961412b10944322ea4ba92a],
pack [0x9ea66c4b948f2aa9f2aa9ea66c4b9d2e5ee956274e5e973958d5b952c795d4edcaf2ba9b2ba9ea76c4a72f7ba5e797ab1e5753e5753d4ed7af7bbb73cbdd5bbbba91e5553e5553d4cd15af4ebd7baf31aac9cebcfab5eedbaacce6ebd7bef5eeeeca479554f9554f533625d9b9397af5e97bd7bef5fad6b1e5753e5753d4ed558f2ba9f2ba9ea76aac795d4f95d4f53b64e73b2b38e7374ed5b952c795d4edcaf2ba9b2ba9ea76c4bdf5679d2ac795d4f95d4f53b56e4e79cece971b9ab72a58f2ba9db95e575365753d4ed896ebdd2f3cf6f379d7bbb39bb53b4fab5e5553d4cd1c71dddce56ace72aa9ea668e3bbb9597b9cbd7bb5ebd7af3731aacebcfaf5,0xea66eeeec6ab6e73376ecef6b4faf756ad6ad3dcce6b5a146567565edd3b53b56a76a9d5bab6ca753b54e92672b39dd59b0a6e851aeb5badb29ba356bad7b1aad1ab6d59a737af428d753b55d6eb6ca7b1aad5d6b75b653ddd044614e569c2acf95e5553d4cd9dd48f2aa9f2aa9ea66c4a70a91e5553e5553d4cd948f2aa9f2aa9ea66c4af4be29eead29cf5e97c9eeeeace739385595a5ce56929c565e92fa57b1d4f53b556e7a74eac795d4f95d4f53b53a77bd39efacf63a9ea76ac753d4ed548f2aa9f2aa9ea66c4ab1e5753e5753d4ed53ab1e5753e5753d4ed563caea7caea7a9daebdedcbdddcacc6ab4a72f7af4bdebdf59ec753d4ed548f2aa9f2aa,0x3ba0e295e5553d4cd1ef756e8b3160e295b32bcaaa7caaa7a99a2556af7abdefbad5feeadeadef4e955abde955bdef56dd3ef56af7aadaf7a556ef7bef5ff3bff0a34933b5a7deeed4edd5ab6355a7b29851a146ad5bab5ebb1aad39decef776a76e851ab6355a7b99cc28d0a356eadd3b1aad3b53b54933ab7756d94c933a499d5bbbab6ca6f6ebd4e851ab53a499deeeadd428d3a499debab7756ebbbbbbbab6cadbbde657554f9554f5337732baaa7caaa7a99bab732baaa7caaa7a99b53eee657554f9554f53377776355b7399bb7677b5a7d7bab56b569ee6735ad0a32b3ab2f6e9da9dab53b54eadd5b653a9daa74933959ceeacd853ddccaeaa9f2aa9,0x3bbbd044614e5e9565eeeaddfbbaf4ab3bb1aad29cfd2ab6b77a5ef7efb57d5b8eeeeebd5baf777756bdddddd59cef4e9d7af5ef7a72f7dabd75e973af53af5eebd7b1aad2bdcaceec6ab4a735bbd7b1aad2f7af7dabd7a731aad2eae571d4f95d4f53b54ebdeebdebd7af5ef775ef5ee561739ceeee731aad7b1aad2bdf6afdabf6afbd2e6e73bbb72499c2d6ef5ed6ef4bd7af7d94debd7a556ebd5b97a5d9d9bb72acce2fddf76d6ef4bdefdf6afbbb76af4deaf5f9ce971cdcbd2fd7ba5e5e7af5f9ce971cdcbd2fd7ba5e5e7b5a97d3eafdabf6ae718aef52e75ef54af5fb57ed5e],
pack [0x25488292125494520945254882923258e892e0b46861246382cc64a9aa4aa9032549552495525498397470624b8e3826a92aa412aa4a93063062224619118222224a928a4128a4a910983068c182306ac49d18c1a3b088122080848c1820a08888092a4a2904a292a441490121a1830612631820a0a2c26a92aa412aa4a9309354955209552549849aa4aa904aa92a4c06846070628c6468cc64a9aa4aa9032549552495525498397147623259aa4aa904aa92a4c248686118192c52398c953549552064a92aa492aa4a93072c8c125c71c48241182206322a441a3b0928a42910924911118e0c18c945214884922223838231c182060c1830646ac498c181a0,0x54880888ab1248611448684309234460c10c2490863043524e0c60d891a2a44254884d1823040a2a44268bb567063118302a28d492884221028a3524a21a2ac49a924490a11a2c6a49464425108840a22ac4a5108442051111562526860d24c0a10928a4291011125494520945254882934924a928a4128a4a9101254945209452548829349282088c24d0c6925088888c18c63a498184918e12cd160e12ca3422aa90a4c2608634689aa4aa904aa92a4c1a34631a18a2c4555214984aaa42930925494520945254882926a92aa412aa4a9309a26a92aa412aa4a9304d525548255495260931890c1110c0ab12934306309318c14588aaa42930925494520945,0x222a9528128a4a9109084608988aaa95280895251492514952213624d493524a3844d08c10c10868d893524d89318a249810860d4934208436248862060adad6da925dab18490888a9101830558949028d493524c1823068a2ac4a4d086844454880d4930558949210c6a49a92608c11a2ac49a2a4425dab3044608145dab2ed5982223040a2c28d268d49309a2ed58888c126a49a2ed5892304460922222223040a4210912aa2904a292a440489551482514952203048955148251495220a488912aa2904a292a440444558924308a2434218491a23060861248431821a92706306c48d152212a44268c11820515221345dab383188c1815111225545209452,0x222315625268612606088c1122230930222ac4a4d091b125589498c48a342182488888d18230444460d1111118108c68d1a3468c6343451a12461242349a3468931a2ac4a4d10c088ab129342ac49a2ac4a4c63451a11e342ac4a48992aaa904aa92a4c268c189318c1a3468c446084886124210888842ac49a2ac4a4d146851a14686c248484222242ed5a4ab1268ab12931a34519068d1a36248c18218490110224208084910404ab129318914684102410606934921192c5191d2591a24b8e8e34921192c5191d2591a24b8e8e28302110851a1468545c8546462a9269460a3428d09],
pack [0xfbfff7de3ffbffffbffffbfff7de1368709b787870f9bc21e1bbdff77dff7fdeffbfeffbfeffbfef6db83c426d041e3df7fdff7fdff7fde43c4223820511e22223ff7ffff7ffff7ffede3c70f1e23c3f770e08f0804e8f1c3f77370f1e285e888f1ffdffffdffffdfffbefe3c3c3e3c79bc21e285e813bdf7fdff7fdff7fdedefbfeffbfeffbfef6f7dff7fdff7fdff7b70c3c3c21843870bbdff77dff7fdeffbfeffbfeffbfef6da1009a136f7dff7fdff7fdff7b70f0c30f09b43c177bfeefbfeffbdff7fdff7fdff7fdedb70f136820871b8d1e23c21c3ff78804efffff7ffed34d1110878f087ffffbfff69a2221e1e210f1e3c78f1e3c383f7708f0a25e,0xbfff6888fddc509ed870f0c7cde38478f18f37a179bc63eb87847860e1c3ff7b7fef6e1e23c515bff7b70ed983c2111e1455b0fae30c6231456c3eb8c31c3f771f5c5ae35edc307d7187f7b6188c515a3f773618c4628ad111fbb9bf0f8e37f182efffff7ffed11ffbffffbffffbfff7df8dfff7ffff7ffff7ffedffbffffbffffbfff7df8de0de88f37e1871bc168888f08421c6fe3e6f0879b7e0f879b780ba3f7fdff7b788c3870f7dff7fdff7fdff79c38421c3081347effbfef6fdff7fdedffbffffbffffbfff7dfdf7fdff7fdff7fdedc3df7fdff7fdff7fde7beffbfeffbfeffbc9a10e1f1111f1fddcdf87c43cde10f10268fdff7fdedffbffffbfff,0xa23f7fff7ffff7ffed8c4788f7ffdf7fff7ffeffffeffffefffdbbb8fae3eb88073a988f18f18c70eee3eb8eee2109b867d8c78fae3fbcc63bb88c4289ea9ce49f5c76cc3e6f1888ffdede3c7eee6f456fae3eb8f1e23c70c3f7737e18f0c447fef6fae3c7eee6f42f37d71f5c788f11c3f771c3ff7b76cc3c4478a2b76cc3b661e2223c515b070e370fae3cdc3b661888f137d71c3b6619a3c44789a2222223c5156231fffdfffdffffdfffb7ffefffeffffefffdbc7ffefffeffffefffdf788fffdfffdffffdfffb4447eee284f6c387863e6f1c23c78c79bd0bcde31f5c3c23c3070e1ffbdbff7b70f11e28adffbdb876cc1e1088f0a2ad11fffbfffbffff,0x22221fbb9bf0f9bf8f888f11c223cdfc623f7737e1e1ddc7eee6f087080bb1e2688888e1e23c444478e111111e318870e1c3870843878405d3479bc638dc38709a1c3f7737e11f188fddcdf87f771c3f77378438405d18387f77378f7fdf7fdff7fdff7b70f109a10f1c3870844788288f9bc6318888c7f771c3f7737e1017405d0174f378f0c622387b6637fddc70fddcde1c38406f70e1c3bb88f1e23e6fe31e2387f7737e1fbb8fddcde10e10175edc3ff9f71b8dc309b430e0e36e1c26d070438dc309b430e0e36e1c26d07042e1fa0d07405d01758677583f9af5c3ff9e80ba02e9]]; let ends := pivots (width 7966) 15 baseCode; let startsPilot := (width 7966) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7966 startsPilot (fun x => ([ pack [0x1ffffffffffffffffffffffffbfffffffffffffffffff3f2ffffffbeffffffffffffffffffffffffffffffff96fffffffffffb7bc03f6fbfffffffffebb00380f7fcbbe42697190ff77f1ffee7ff8f71916f197df87e27c9f27f],
pack [0x1fffffffffffff3fc77f6b5edbf5efdfefeffbb3ffffbfffcfcfffbeffffffe5fffefbeeebfd9fffffffffff96def00fdbeffbfffffffffffc7ffffffff69ffffffefbd8277eff2fef7e7deeff9ffb6fe0ff7ab5f7feffdffff8],
pack [0xb8367ad0b65b078e87b479dbbf8fc1f2f2f091e3e35067419d3cc0e99c5e5fe6edfef0a58f15cfc1b7bfefe12e8ffb71ff7eba3fedc7fdf8f8f87fbe0a001000658c000044ca426cb292c00da64f14e60700838c0ac01004fa7],
pack [0x709852d0984f871786b862014f73e0d0d076edc1caf9abe6ac303064321b9b90275ff1f76f7c1df3e09b3f84370ffb7be0f0dc3fedef83f7f05de5ff569e7ff9a63bfc27f3ff013c7f7fbc5dfb7e3ff18f7bc5ffd6fedfbfdf],
pack [0xeffffffdffff1e0f9c1ffff383b12ff7ffb7effed7c4c1d307ffdbefff7dffe4c074f0050655c1cd86b981e103006a359e0e0c01a8d6783838204e8edb217f7f7fee0fc03fffe285d07627efffeff7ff1f073e839fe3fcfffff],
pack [0x145cd052b49a6e8717eeb062c1cffda0d0d4f7ed81cbfdeff7b432b066ba3adb91f880bf8c9aa3e286a76de186cbf044a41f1b2fc112907c583dea1614469c7f280a40180568e72f8a397d8c5a60700e609068d8ce80c8166de7],
pack [0x198b67812f67b2582e7a4791fa402c1f2f2f81023e05b362cd82c78e9b4d6424a7f9b7ffbffeffff24d4354196dff95fe7dffb7fe57f9f7ffffdfbf7fb569badfbe41b2424930105b44807fe259b0e30110f1b154752fedfb018],
pack [0x1fa52ead71884ffffa95beaf6ab783edd754aff000300c1c307f6b0210088001fb5a7855a70aa3636d9d67c080250ff8a41b00943fe2906c204230081ff48eda5db6fbf8233d5a2a77565052a490041191b561483800d3100000],
pack [0x200804e0a251020c001000c00300012082b08017fbe62918a418c080800c0044c20004a000000030000000106cea000c0001b3a8003000050502a0400000000000020c40280180000060200000f8b61804a12a5377a24491210],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 7966) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x774f0008000dc004000b73bf8000000fcc3c04200000000dacc1821c000000028421c0000003f977f2edf1e0dbdddaf7fb79f0010002ce000108000000006d779dfc0000007fed717fb7ebf7f7f76f00031f0388000000000000000dbdddaff6f306216000000017b5fdfe57181045a00000000013f7debf7d7c78077fbeff93ed10056fdefe93b0008200000002db7ef5ddbbf7fb796fbf38dc0c0000000002b160a000000001800704300000000015c4e4efffaa0111c400000000007d3fec1820800000017efafbc9f6ffdc011c1c40000000000002dd3bff6c0603db93f93d83eff000100000003fff71bc0000800003ff3777f46bf6bf7ad7e8f07fbeff,0xa850f7ee5be20dbdff3f2c40fa1efe1fdfa85c047bfb3e80ee61003c1fbfbdfbc1be188ff7bfededefa016a6f87df7ed026f87ee2fefdffbbd7fe98058000000000d416000000003930040000037fe5054000000003cd877f77cfe2b79762ce67efd0d5010f7eece61001840fbd7bdf9840fb783887fdf7fff282a000000001e6c3bfbbe7f15bcbb16733f7e86a8087bf76730800c207debdefcc207dbc1c43fefbff400c004d000c00460640008ae80180006048000600208c200bddc0bf7de0000400037300008400000000368368210e0000000dcefe0000003fefab7db7baefc3babfe06fdfdffedb7bddeffdfb80000002937da7b31608600000000557b,0x58c200bdc5bf711cafde2b7efe3c1b7bf4e0fe0ff6edfa200fffc6e23fcdf78390ff69ef5d9eddfafee2dbf8b6b17bf77f07fbc87c7836f7e383efe0ff6edfe9fbff83f87181c400000001bdbabf6f7bdcbfbf0005f1fffe6501d3c1bf6ff7f7c5b7fdfefb900df1c1f7f07fbb937ef7560fb978ada187dd102f950ff07fb76fc01bc8b657dfedbfde56f85ffab4afbfdb7fbcadf0bff56225bffdfeffbfffbffba0dfefbfdf800300000000000000000002c18000000000000000000801002006f0c00045000100088128360004495800000084000b0fffed03c1c5b7f96206cfbf87e95ea0]; let hi := pack [0x80b0dc700002061800040440000000103340019f00000000033e3ca3c70c432539c031864300028005100c00040225000482018a000021821c70000000011280020000000000128e00400000000880f38cc01c607070007c701c00304022500904b9501e3150a0280a020080060830420e300005e800000002030018000100680200b80001006840230c0000000524000022000004829040c020701f8e038000408301e30180007fc86000e0862181e03a1a100044f22201880190100082c010600078000000000000340900036200600c3000e30180042280009389140068064050100c83ec0001ef4000800241f60000f40000800080080004201600000000,0x54830000041800400080d19d052001000054a2798004c001018006c1000002041041073000400200005fc04104020012fc104011c00020000000103e0060000b00703c010002c018286020000008010f8020a85401c10208000001c48609c018810002a9e70001018006e0010020020600100820738000800087c010542a00e08104000000e24304e00c40800154f3800080c0037000801001030008041039c00040022033c00c6133f2948a5f760044070028c0460209e077000d40211400206beb800040cc20e3000000000c1449302104618000201000000004000008000050024440018900000000480200002040e1800016882000c68f00f1c310c02004,0x3a3000f4038400e630001c48001800080031a0180011200d6f000001cc000007c6b000000a0002000011c2406000e000080000035830001001c3400000010001000000006006e30e000e0000045401000014000fd7a0e00009056000040000808384800000048120e1a000000442c800029a0000712566002009028a00c0040901ea426000020124000010180054800402480000203000a9d5a400000000000000018200040203ff810f520fb00005ce6d7f03400780c000600f6000092428851010f37f5a04e74661738c6815779000630f801719840b00012fc103848068ce800000016a15f]; let ij := (mergePlanes (inflate 5938 2683 (minus lo hi) (lookup2 2683 7 342 8 [ pack [0x5],
pack [0x78],
pack [0x0],
pack [0x7f],
pack [0x76],
pack [0x26],
pack [0x66],
pack [0x19]] [ pack [0xb2],
pack [0xa5],
pack [0xa0],
pack [0x5f],
pack [0x2e],
pack [0xd5],
pack [0x2a],
pack [0x0]] [ pack [0xf613a8a9ebbc3c7613a8a9ebbc3c001f1000abbdbfed6eeffffce3570800300adf56751c399c24ff6f249fdd711ce1ea7093fd8c9e2fc7f1264ffb28464fffddcd69a1d39ab43af4e42c95806c581c003f1e3fb188ebf1209ff2e43d1fc8793ff90b10c8ffc0fc78fec623afc4827fcb90f47f21e4ffe42c4323ffb2c247a241420c13fc6aa0e2492486d35a44991082f19269ab45484a982002830a1d00d3449248ed131a3900c8849ad27492730d0d4a4924b53e104ba6491043cd693a1393fc9c03eb3712039878268c850f287147fd2750d2139e49c9fd1c1d069c22200015601927dd20853a86939aa78700630178284102143121061f9dc93f152323ff,0x405006108d1af189ad38a492714e009a3004d000814db0e8dbd751f47d2612182c4d69e7c24938a71d2924b936a6939dd9d27800e0198c0ca4a5aea3a47535e7d249f4deec5c98eaea4ba6493914ffe],
pack [0x23ed003e41229c23ed003e41229c7c1fbdadabbdbfed6eefffffffff1a54352adf560a040046927f6e9a67d2b0ec20291a49fd8a6e28c07087055b2807055fd2c510a0084a940412101240786858155fffe6ccbe874040004fb2d3bf00481c11490b00e0517fff9b32fa1d0100013ecb4efc01207045242c038145b2c247a27f425c7f03141099249253d4aa1246ce7070492a55412527ffe1be9f1edd2f2e324927e28f06249f2003a550024968f8e28524920a014039a124003fd2a8014b4ffa73fc00c008408048ea8a0ffcffb7fd52da0f7d001124e443fbfeff9c65e07c2faaa49e8fd878d003ef5044538fecfebbd7b10214210104209e44091ea28174,0x6fd0ae3e68d070ba5512b2497ffd009a2004c331df4db6e9de20a00a0c96c94815d2a8e0d924b9fe8d14923f4a804b4dd92986117e19b55d5bfff941f80fd0e0d924f4feecd267411fb123249deb2a9],
pack [0x4200002881c01e4200002881c01e7c00ffffabbd5b56b553ffff7fabffffffbabfbc2009e6040006b0041fb830084f34100066841e1fc7d8000aae28400aafb8c6c4a0800d14104002883f807ff7fa0030193ff0c00186c00343207d9f88602eb10e1000ae80c064ffc300061b000d0c81f67e2180bac4384002baffffffffb9450c2c83c01f100000010e0a20083100700007014280056700fa9ff47d178c200007f8cff7c0f000037051c801e030f804000020100031a000003fb828e40f0f000883fcff80431830de800af329c803ad1c00518e6000f0fee7ff3f1fc200003bd0401f0d1c0100028fe07803c01301c47ff3262a3206181f1d803617c002ab,0x3e5106019e007037051f6001f2b311953118a0207d4f63e8a58200232a1d800811b828dcb000f9584d10003ee29d0f0ee8807800801f7a0bff5a5401a02500dcb000ec2774a818014a31fa001f3ff74]] [ pack [0x3df3561e18dc7803e180c61b367fe007fff8637800000000000000808008080000fff9e07f1e7bc003e7fe],
pack [0x155042020814200000000000002de00028280105e024295484d00c82b4c82b40d256ae3fa5e9a43ffc1981],
pack [0x2a000400810000000000000000c603b036c00018180181800000000000000090002a02a]])) (inflate 5938 1249 (minus hi lo) (lookup2 1249 15 255 25 [ pack [0x5c53],
pack [0x7d5d],
pack [0x62ea],
pack [0x0],
pack [0x2e10],
pack [0x8cf],
pack [0xc00],
pack [0x73ff]] [ pack [0x9e4a45],
pack [0x19bb01e],
pack [0x1b2574d],
pack [0x0],
pack [0x743617],
pack [0x122dfb0],
pack [0xdfe690],
pack [0x86f]] [ pack [0x1def7f7db8b9d083249570c0c7a38475b61f4f81fbbfff02d3ef29e5668f60bd7ca40267c3ff9296c0fff800fb61fefcfe037bd43f8b7bdff7ff200bf47f81ddf7dfd3b477767fff7fffc0bb477767fff7fffc0b86101fd0437fe3ffff763d03f9b2c4ff80101870308000120106070004c1c618282a243f8f7f07fc3010c016ce0cfee44147c381f9878fc003fb0f3ce0007df8fedfe3fffffc61ff4],
pack [0x10033ffb3be00c001c8f01bfcc60645407e3447f7bbef9ffffff33e6007c20000000627b3f306e96f0df07eeb9fece04fe61ffd42bb9ff6a7735200a7c3f861c77cff6b3f6f67cd77d630cab3f6f67cd77d630ca01e00bf04048809023ffe3fc07fd7d0bf19f187c7ff8c2f60f8787c7c4f15dff1ba0af7ff8ff001ffe10f1fedf8cee27187ff80004007bc0e2e03f9c3e067e780ff0e2483227fe4b7],
pack [0x1d4f7ffb83e19c80249f4189cc606475361f4c13f83ef90fd3ff2be5008e648000a41fe4000c929fcfdf000eb9600d04fe7f87dfebbf876a493f21fa7c3f8eb2792e08c878484fd4affbcfec878484fd4affbcfe381704704078fcfac7fffbce8000418d8e700000318f3d36030180060001ed98fc7f7cbf98ff001f3000001f31f3f922a6dfc00000000fc003e4cf1c2005fc780fd090483bb3ff66c],
pack [0x2b3bf7f00e6637cc7ef4fc8cc6044dece03f791f83ee703806f29e5190dbb42005be2600000039ffffc0800c3010c0ffe1f83d001cb8200373f217e7c7f8d2e0ee1da3006764b037ffbc3e3006764b037ffbc3e4218140000fae1151a0627317883c679f19c000031f8c2f60f0080010001df1bdff5fd7ff8ff001e380000172072e8e15977d80004007bc002e00f9c22027e780edf8048366860d24]] [ pack [0x4914219f220614a1dff800607f9800ef677b5bb4060bf9ff1f0032bf7ff0078],
pack [0x7bfe72208a2959c004c06077e100fff6fed050793f060721678d7fe031802],
pack [0x7b6a866622d73c3598004401f807800009105a310040bf9ff010008007ff83fc],
pack [0x210bf08c0421a001121f80604920b804a300040000000060b73f0001878],
pack [0x1000100003a940400300000018000000000408000000001e8000408008400]]))); let yx := (inflate 5938 1249 (minus hi lo) (lookup2 1249 15 189 18 [ pack [0x6d10],
pack [0x725f],
pack [0x1fa5],
pack [0x0],
pack [0x560c],
pack [0x73f3],
pack [0x7048],
pack [0xd37]] [ pack [0x2103b],
pack [0x3e2be],
pack [0xde6],
pack [0xd001],
pack [0xbf78],
pack [0x3582],
pack [0x3908],
pack [0x3c277]] [ pack [0x100000803b380c0300007000339f830000030000efc1180cd3900a016604043070007d83330002a93f03001fbc60cf04b7fc01ffffb400bfffc0fff9b3adfa6f8ef1ffffffff80fff8063ffffffff80fff8063ffffeff07fff8f1feffff9dfcff93281ff001c9e70318000f98f66670126c08e18380a2c3c7807c0fc3ffcfffece0cfef64147fc703e61ffc003c00ed663e4721c3fdfebd0cffe99ff0],
pack [0x100000807fe000001c00c037b01c3f0001e3006fefc018ffff90fe1f800c240d0c007f83c3f303e93f03f13fbc60fff4ffe07dfffff07dffc1c0fe0ff3bff251f11e2587f1c1b4fc28063cb87f1c1b4fc28063cbc7e8fbffff8f038023714000077c39030003ffffce000009f0ff7ffeffff80e4000002038738ff01c7fffff8df8c0e1e0009e7ffc3fe003ffc1b337b9dfc0de7c1206ff7c2279e4b0],
pack [0x1dec4087bb39dc83201f71c07f9f8371b61f0f80ffc31f0cd3f50aa166f764bdffa47ffffffffea93f23fedffffffffcb7fc01fbd5b400b5bfc0fff9b3adfa6f8ef1ff7c0f7f80abf8063ff7c0f7f80abf8063ffffeff07fff8f1f800371400000000101000001800000000070001800010000000000000387383f0006633ff8118008040000238fc19e0007001b012980180de3c00001f7c22106497],
pack [0x100000803b380c0300007000339f830000030000efc1180cd3900a016674243dff007f9bfff36ea93f03f6dfbcfefff44803fff42bfbff6a413f200e7e524790710e2483f0c1ffd407ffc0283f0c1ffd407ffc0247f8ffffccffe38003f9c0cc00000101001000003000000000000000000000180000000c000700e036603ff8000008040006200038018000000004044000101830c001d0c22000497]] [ pack [0xfdf8438c0ffff9ff3f13d8b00d80014234134df800000e3],
pack [0x7dfe47cc0f0078001c0340bf3fb468804925b001fff861c],
pack [0x10cf8803ffa800100e3fce8300274e9825537900000011fe],
pack [0xbf3dc0803d8ac925f800011ff],
pack [0x80000000000000000000000000000000000000040004000]])); Veto.mk 5938 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 2006 3 242 15 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x149],
pack [0x4185],
pack [0x210c],
pack [0x62cf],
pack [0x0],
pack [0x2cbc],
pack [0x6800],
pack [0x83c],
pack [0x76fc],
pack [0x20]] [ pack [0x1f00a4140966148760028900c87f00018810170c09f0204189c282f75ab5abeffffc000006b7fffd48002200001f1e3c69aae321f7b8f06e3b09c07741281020bdd86005e181fffd400060ff6000a0bfc00e00ff8805018a3be1bc1f21f220ff100a031477c3783e43e440e39ae32239c7f04ffc34df84cfc0827ffe48010141effd10a8564808963b3b08ff008357f25021a78004fe80464808967ff0020283bc2067fc414a0823fa011fff920040507c90112c90ffc000000080027e11422dfff001014188821da97ff8840008051ffc02000fff808001fff80100083fe000018003ffe10002050fff80000020006df11ff0003b7fc00272d081],
pack [0x218c3304ac00224e050981c18800f4c1cc4b408207806ddbe2007720200203f3800f71b001000007cf183e06000080c0219110c2bfc30020de03e0ff300b144741c7dc229103e005708d60006845a040008f00004805000c3feb40e079079d00900a00187fd681c0f20f3b011e10105802058f0410f0c20026d24003ed354d41000734ef587c9cf699200300d982080f5e21004da500c9487c9cf6801a6a9a8206b57604d36b260c03252000fb4d535040f939ed02003f7a60d8b00081115a5000094141413509a1840004c6111828e00362c000005a9400001e71e00000002011a000001184460a100011081224001e40000fc0200026d201251b]] [ pack [0x389cf955edc3c7fc97f100361c361e31033a224c6000652490e9300813080],
pack [0x6211bbc00edbecd01000036803681f69c400000d00000000000000000031],
pack [0x1be01304000008000004000420820000000200000000000000000000],
pack [0x24800100000008000000000000040000000400200000000000000000]]); let marked := pack [0x80000040000000080000000000000000100000180000000000000008000000000000000000000000000000001800000158000001a0180630000100000000000000080000000000000000000000000000000000033600000000000000000000066c00000000000001a00001802000d0010d0000000004000000000000000000000000000102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000001]; Trim.mk 2006 [caps.take 5,caps.drop 5] (inflate 2006 1283 (pack [0x21ff7beff699eb789ffdf6ff3f80fffff7efe8f3f68ffffe763d7d28a54a57f3000ffffff9480007bffffdffffe0e1c396551cdeaa470f91c4f67f9cbed7efdf4327dffa1f7f2007bfff9f00dfff5f403ff1ff0077fafe75c41e43e0ff0fdf00eff5fceb883c87c1fe1fbf1c651cddc6380fb207cb20fb303ffd8003fffeffbe1003ef5fa9f7f7f9ccc4f700ff7ca80dafde587ffb017fb9f7f7f9801ffdff7c47dfb807bef5f7dc05fee000ffffbfef83efeff36f003fffffff7ffd81eebdd2000ffeffbe777de25680077bfffffae003fdfff0007f7ffe001ffefff7c01ffffe7ffc001efffffaf0007fffffdfff920ee00fffc4803ffd8d2f7e]) [ pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefef7ffffffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbb],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7ffffeffffffffbfffbffff8dd7dfff7fff97ffffffdffffffffffffffffffffffff7fbfd3f1f8ffefe7f79f9dde1fffffffffffffffdfffffbd9c4243cfffffbd9c4243cf1ffffa07c7fbf7fffffff7bffe1bfff86fee7ff7ffdcffff7ff7fff0dffffbdfff3ff9b3f3ffbfffffdeffff0d67ffffbfffbabfe73ffff3c23f74ffff79931fffbafffbb7fffee7ff79ffe65ffef32fffef3fff325affffffff0be],
pack [0x7f31fb57ef6efcfefdffffeffaca9f9fc9069fc5ffffaffff771ffdeefff6ccf279e7e653dfde6ff8e5e3fdffbdf9fffffffffff7ffffffffe7e7fff73fffffe7e7fff73ffdfffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffbfffdffffffcf17dffffffff7fffffffffffffffffffffffffffffffffffffffffff7dffffffff360],
pack [0x7fbdfffffffffefffdffffffffffffbfffa7dffffffffffffffdffffffffffffe7dfff7d3ff1f0ffcf56379fd9df1ff67f1fb5f471ff1fabe83d5c4343efabe83d5c4343efdffffa67f7fbffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffd7ffefffffffbffffffffffffffffffffffffffffffffffffffffffffdfffffffffdff],
pack [0x7f53fb575f6cfdfefdffffffffcbffdfc916bfc5fdefaffffffbffffffffffff3abe7e67fc1e1f00f1bfd8606631ebfbf7f7efbf8e01efffbfc3effdfc3fffbfc3effdfc37f070ffffbffff0ee5feff7f0ce1a1c386bff7f7fdfffff8778743870cff7fbf8cf2339b7f3c3b97fbfdfc3870cefffffffffff86673d7ffbfabf7dfff3f9f71fffffffffffffffffffffffffdfe7f3edffffffffff7efffffc3a23e],
pack [0x40ee07beb9d3830306001c70dd7ff0607efb607b863cd30b8eee5dfff7f7fff1fd6191bff3fffffffffffffc7ffffbfffff7ffff7ffffffffffffffdfdfffffffffffdfdfffffffffff8178ed1c71b8dcb7bfd03875011f1ba2f7f9c76c76a070ea38dc6e37dedefec0e3b471c6e372070eb980071c061dd7ddedfd9fefdf0df911d8eece061dd030ee97beffbc08e043ba23b1dd30031c061ddbde3bae3b5fe1],
pack [0x1efffcf9f4fffffffffffffffff76fffefdffffffff270c66ddf0831908cdbb6dfe7efdeeffbfbff9e7fdc63ffefef7fdfe8dadbfffff27577fe6fefee327577fe6fefee38e78f0df07bcfffffffffffffbdf7fffffffedffd7eff7fffffdffffffffffffffffef77ffffefffffffffffffffffffffffffffffdfffffffffeeffffbfdffffffffdaeddcd6dbdebffffffffff7fbffffffffdfffff9b75ffffff7],
pack [0x2ff77beff7bf7fbffbfeaaddb7bfffe7fffff7beeb59fabd5bbfa6ad7a7ab77fffffffffffffffdffffdf7fffffff4adbaffffffffffffffffdffbffffffffffdffbfffff7fffffffffdfd5bb4aab55b7fffffffffffffab6fd5bbeaddfffffffff55aadbdb6ffffdeffffd2aad56dfffffffd5aab76db77ffffeab6adbfef9b7ffffffdf6db77fffffaadb7bd7ffffffffffffff67fffffffffa756ef56effff],
pack [0x5ffeffffffffbf7d7fbd65bb6fff77ffb7fffffe7ffff5feffff5d7bf5fdfffffffff1fbffefffbf7ffbefffffffea5b85f56e2ffeeef5dedffff7bfbff5dedffff7bfbfffffbdf7f7fbfcb772596cb6f352ef6ddbbbff96dfa867e5bb9bbedbb76cb65b7b514d4afdfcddc965b2dbedbb77fab596edb6efdbbbe56e5b7fdfffa66eb77fedb6ef6db779630d7fffb7daddecdd6effeed6edb6efff2ddf2ddffdf],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2006 55 (marked) [ pack [0x3f46a620854037],
pack [0x46bbd7d75fbfc7],
pack [0x37028600050001],
pack [0x48cd787ffae238]]),(inflate 2006 55 (marked) [ pack [0x39cc787fffe200],
pack [0x79ff800000c03f],
pack [0x40fff9ffffffc7],
pack [0x6000600000000]])] (inflate 2006 55 (marked) [ pack [0x1000080001dc0],
pack [0x1000080001dc6],
pack [0x60000c000],
pack [0x80001dc0],
pack [0x8000000000038],
pack [0x6cc0000000006],
pack [0x787ff82200],
pack [0x41010000020000],
pack [0x78fff177dfe237],
pack [0x76bbdf5f7fa209],
pack [0x3e76af28a54039]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 723 71 (pack [0xd944440102280402040000000000006801d00011508030d0000000008004210021000842004201014001002040000000000029200000040000000000005000000004002005000090200010000000000002000000020200080041]) [pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffc00000],
pack [0x7fffffffffffffffff],
pack [0x3fffff],
pack [0x7fffff8000003fffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffff800000000000],
pack [0x7fffffffffff],
pack [0x7fffffc00000],
pack [0x7ffc7fffff07fffff8],
pack [0x7ffc7fffc0ffffff07],
pack [0x780380703ff8000006],
pack [0x60000083ce03e0006],
pack [0x1e38000000001f8f8],
pack [0x1f800603180000f9],
pack [0x1c000000701],
pack [0x3000000d039c6e7],
pack [0x280003a000000d8],
pack [0x47d87e0d3087840400],
pack [0x20003142a10e402200],
pack [0x7fbded80000137b937],
pack [0x55705ba014a4eb512c],
pack [0x6ffcf7bc00888],
pack [0x3aefbfffcf7fdeff53],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffc00000],
pack [0x7fffffffffff],
pack [0x7fffff8000003fffff],
pack [0x7fffff8000003fffff],
pack [0x7fffffc00000],
pack [0x7fff807ffff83fffff],
pack [0x77fbc06fbff83fffff],
pack [0x3f800007c00000],
pack [0x7fffffc00000],
pack [0x7fffffffffff],
pack [0x7fffff800000000000],
pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff]]; compactArchive 11 723 [rows[0]?.getD 0,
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
rows[11]?.getD 0,
rows[12]?.getD 0,
0,
rows[13]?.getD 0,
rows[14]?.getD 0,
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
rows[32]?.getD 0,
pack [0x1c000000000000000000000000000000000000000000000000000003e003c00000000000000000000000006c00000000000000000000ffffffffe001ffc000040000000000000000001fffe0001fdffe7ff3c],
pack [0x3e0000000000000000000000000000000000000000000001f001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000],
pack [0xc02020080000000007ffe000000000600cff8083c60184000000000000300c0010006018003f0f0fe00fe003fc00000000000000000000000000000000000000000000000800000100000000000000000000000000000000000],
pack [0x11c0000004001800000000100000000c01fe780000000007ff000bfe0ffe0017fc0080801f80100000000000000001ffc0003ffffc000000000000000000000020000000fffc0000000000000000000000000000000],
pack [0x7f7f9ffffffe7effffffffdfffffff825ff0f07f030000000000000000000000000000000000000000000001ffffffffffffffffffffffffff03ffffffffffc000003ffffffffffffffffffffffff000ffffffdfffffbfffffffb],
pack [0x7f0f3f1ff00fbd01c383ffb7fffff87faf030ff870300003ffffff800000ae000000015c0000004040004009f003ffff00000192003000000003fff80003003fffc01ffe0017fffbfc00020000000ffe0000003fffc01ff8000c6],
pack [0x8000800700030020400007ffff87fc00800004fcffffffffffff7fffffdff7ffffffbfeffffffff3fffffe00000000fffe0000000fff8000000007fffc000000000000000000000000010000000ffe000000000020000000000],
pack [0x7ff3fb9fffe18030003ffffffffffffd804f000243f7fcf3fff800fff800c003e000018007c000202c002005fffbfffc0001f993fffffffe00fffff7f003003fffffdffe0017fffb020000fffc000001ffe0000000186005ffe30],
pack [0xbcc46000dfffcffff8006800007fffffffffffbf08030d0007ffffffff7ffc1ffffefff83ffffffffffffe0c040003fffffe6c00000041fffc00080ffcffc0003fe001ffe80004ffffff0003fff001ffffffffffe7e003801cf],
pack [0x1f000000000000000000000000000000001e0000000000000],
pack [0xc00000000000000000000],
pack [0x9f0408008d9b100007800404401000800003080000e026044006042008000c0840100010080e0000010802002280604609c1281c61c2a200888822e130022420850407004298e00ee013804003307c00a1c095000000002],
pack [0x42025660a0e42120204300006006400008000040000000000000000000000008000000001000000070000e000000000000000000000412000001c0444410000000000070830000000000001c00700e000c0380003800000000000],
pack [0x384000000f1a1ac0000efc865fc300040030008080880300003807207007300c00100e601800280401000000e7c5fe117c59a6e40000000000d000000000002ff17a40000006fe28701f880000000df000000000000b1fc67f100],
pack [0x343c40580021d1000000c21918202003844308202805186f1c01809c71826b42110304d68422043000903106c339c18043ff78103803881e3b7c3e03f3bc1d8e0c17980077b8e18049186402000800000000789000001801e0ac0],
pack [0x80a000620001400038200006100220000c44037c30f000db957273cd718ff1ceeae31fe39dc100002e0ca0008830782014f80005804102073c39e020480381838f800c0a80107402041d01d007418803e0678007a066281862d],
pack [0xbc208600a16ecb76c01970018e111162b222154230c823174aef8b22ef40118cc5de80231980d2980d501a02610d089b2e1001b6cf6799b509a4261f7cdac968810661edc08d10bec351d9ab6efb6eab5b164db6ffe199860c1],
pack [0x6f6bfff5ff568034a97d976cb57efffffffffffff5ffbffeaef9d98690589ec77bb0b13d8ef77ffffffbfbffbdfeabffb6820fdf6ffefff76c0757fffec7b4145f80b5de503d4bf701b6b3b77ed5a6df56b6cd2b6d20157f55fbf],
pack [0x5fd7ffebf9ffffffdfbf6ffbeaf9fffeffddffff9fdf7fff61fe3f7dffbff7fef77f7feffdeefffff7f7f7ff7c1e56ff4dfffbfedbb1bf6edbfecbf9f1bf6ff2b7ffebbfbffb36ffff69ee6ef5bbd037fdedbbf6dbdfeafeabf7f],
0,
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
rows[41]?.getD 0,
rows[42]?.getD 0,
0,
0,
0,
pack [0x7f7fbfbfffde7f3ffff8000000000003ffcffffefcf7fffeffffffffffffffffffffffffffffffefefffeffdfffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe],
pack [0x800000000180000007fffffffffffc00000000030000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
0,
0,
0,
pack [0x7efe963fcfdffa2dbb6fff7ffff87773feefee76ffa5e34dffc7f8ff87f8dd87dffff1bb0fbffceeef9f6f9deff7ffc3ff81845dfe2fe07dfcc3ff0f0fc2fe3ffc383ff9f83fff86e3fff3ffe3ff8ffdff9fff3fff3e7ff7ffdee],
pack [0x60c0202001c000100000000600000010000100181822003807007007224800000e44900000101000100200080038007e7a0001801f02033c00e0f03c0180038780040780007018000c0010004002006000800081000800201],
0,
0,
0,
pack [0x7f7fbfbfffeffffffff7fffffffffffbfff3ff78fff7fffeffffffffffffffcfffffffff9ffffe8fffdf8fd1fffbfffffffffd3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffe],
pack [0x8060c0201001000000000000060000000c000700181820003807007007226800000e44d00000700000700e000c0038007e7a4001801f02033c00e0f03c0180038780040780007018000c0010004002006000800099000800201],
pack [0x7fffdf7fdffffefffff7fffffff9fffbffffff7fffefe7dfffc7f8ff8ff8dda7fffff1bb4ffffeffffdfffdffff7ffc7ff81877ffe7fe0fdfcc3ff1f0fc3fe7ffc787ffbf87fff8fe7fff3ffefffbffdff9fff7fff7efff7ffdff],
pack [0x7ffffffffffffffffff7fffffffffffbffffff7fffffffffffffffffffffffefffffffffdffffeffffdfffdfffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7f7f9f3fdfee7efffff7fffffff9fffa7ff0ff78c0e7e7dcffc7f8ff8ff8d007fffff1a00ffffe8ff3df8fd1fff3ffc7ff81853ffe7fe0fdfcc3ff1f0fc3fe7ffc787ffbf87fff8fe7fff3ffefffbffdff9fff7fff66fff7ffdfe],
pack [0x7fffdf7fdffffefffffffffffff9ffffffffffffffefe7dfffc7f8ff8ff8ddb7fffff1bb6ffffffffffffffffff7ffc7ff8187fffe7fe0fdfcc3ff1f0fc3fe7ffc787ffbf87fff8fe7fff3ffefffbffdff9fff7fff7efff7ffdff],
pack [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x7fffdf7fdffffefffffffffffff9ffffffffffffffefe7deffc7f8ff8ff8ddb7fffff1bb6ffffffffffffffffff7ffc7ff8187fffe7fe0fdfcc3ff1f0fc3fe7ffc787ffbf87fff8fe7fff3ffefffbffdff9fff7fff7efff7ffdff],
pack [0x7fffdf7fdffffefffffffffffff9ffffffffffffffefe7dfffc7f8ff8ff8ddb7fffff1bb6ffffffffffffffffff7ffc7ff8187fffe7fe0fdfcc3ff1f0fc3fe7ffc787ffbf87fff8fe7fff3ffefffbffdff9fff7fff7efff7ffdff],
pack [0x7f7f9f3fdfee7efffff7fffffff9fffe7ff0fff8c0e7e7dcffc7f8ff8ff8d007fffff1a00fffff8ff3df8fd1fff3ffc7ff8185bffe7fe0fdfcc3ff1f0fc3fe7ffc787ffbf87fff8fe7fff3ffefffbffdff9fff7fff66fff7ffdfe],
pack [0x1ff00000000003ff87ffff80000000000000000000ffffff7fffff0000000ffe00000000000000000003fbfffcfffff801ffcfffbffffffff7fffcffffffffdfffffc7fff800fffcfffffffffeffffffdfffc01ff87fe00],
pack [0x800000000000400000080000000000000000000000010000000002000010000200020000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000],
0,
0,
pack [0x7efed67fcffffaedbb57ff7ffff87773fedfee77ffade34fffc7f8ff87f8dd87dffff1bb0fbffcfeff9f7f9feff7ffc3ff81825dfe2fe07dfcc3ff0f0fc2fe3ffc383ff9f83fff86e3fff3ffe3ff8ffdff9fff3fff3e7ff7ffdef],
pack [0x7efef6ffeffffbedbb57ff7ffffe7773fedfee77ffbdfb6ffffffffff7ffffcfdfffffff9fbffcfeff9f7f9feffffffbfffffa5dffafff7fffffffeffffeffbfffbfbffdffbffff6fbfffffff3ffcfffffffffbfffbf7ffffffef],
pack [0x7efef6ffeffffbedbb57ff7ffffe7773fedfee77ffbdfb6ffffffffff7ffffcfdfffffff9fbffcfeff9f7f9feffffffbfffffa5dffafff7fffffffeffffeffbfffbfbffdffbffff6fbfffffff3ffcfffffffffbfffbf7ffffffef],
pack [0x7efef6ffeffffbedbb57ff7ffffe7773fedfee77ffbdfb6ffffffffff7ffffcfdfffffff9fbffcfeff9f7f9feffffffbfffffa5dffafff7fffffffeffffeffbfffbfbffdffbffff6fbfffffff3ffcfffffffffbfffbf7ffffffef],
pack [0x7efef6ffeffffbedbb57ff7ffffe7773fedfee77ffbdfb6ffffffffff7ffffcfdfffffff9fbffcfeff9f7f9feffffffbfffffa5dffafff7fffffffeffffeffbfffbfbffdffbffff6fbfffffff3ffcfffffffffbfffbf7ffffffef],
pack [0x10109001000041244a800800001888c0120118800420490000000000800003020000000604003010060806010000004000005a20050008000000010000100400040400200400009040000000c003000000000400040800000010],
rows[43]?.getD 0,
rows[44]?.getD 0,
rows[45]?.getD 0,
0,
rows[46]?.getD 0,
rows[47]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 50 53) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xe79fe9f7e7f796f69f3dd4f3da5dd458f75163cfb499fdb4df739f9d6c6a95f54c996d3bb3695f6b2cbcf64cfeda6fb9cf3fb69bee73f9f9edaedece7b92af25d279ec96edaa6f599dc6adaa6d5667b6cabb1b46b16bca8d8eb22bcea3194859518319b6550986ccd92d5a6d1b3550d26d0ea7dcfb68d9dc73a9ce36e7dd65369caceb165d996e4b7b2db7296cbe75b1aa57d53265f3e6e3729d55aa59774e1a96d54e0ca2acb65b2d96e5b974eb94e5d69241da5f731474c36a8d1965a676cb6229630c5021832e5b96cb65b2d974eb94e5d6a312fb98a3a61ad175468cb2d16c452c618a043065d386a5cdc6e53aab54b2ee9c352dd386a5ba2c4551699989,0x11172c2b5a986285218394a931216b0a566e9c352dcc359454c4d9d38aa7450885d9aca5993ba5bb6a9bd667e7c566e2b453aab54a9774e1a96d625a5ac9571146b88a353c99dd458f75163e7932dd458f75163eb3468a4251a0b3ada715094e16eb2a558d16d38b6d625a5ad16f2de5ba9e7b4bb4bba8b1ef25d279ec99ec99fdb4df739f9fb6a9bf599ef9f9db7677aaedeccf796ea79ef2da5dd458f697792e93cf64cfeda6fb9cf3d938d5b54daaccf7cfcedbb3bd576f667b2d96c2acb65b9557a8ce4bba5ba5b4b8c684268a22b1572573f6d537eb33da7766d2bed6597bda9f9fbda9f9fb56535a976db56b65f3764e7ad6daaa76eb4e9f3eefdb4ede,0xda6fb9cfe7d8f679edaedece7bda7cf62dd2eadb3551a6d1ee7374e2e9b3b3b2e344f3f533ceb6354afaa64cbc6b6a9b5599ecb9974e2e9b3a6d1edb94b65b371b94eaad52cbb2dc5b8b5a5bcd945a8c31b6c8a3b68bcf51a12dd953699dc451ac5b4be7933b16d2d8b629ba8b1ec15ada715094e16d8db1e45b2a6c5d5d6514d1db45b1b51a12d914a70b7654ded3e7ba5dd2ed2da5d5d6cd5469b47b76368d62d615615ad39950a4e16ead368d9aa869368754e71b73eeb29b4e56758b2ef16d169fb33ceb6354afaa64cbc78aa8c4a3da5ccbb351a12e9b3cecdd9b88a3b3594b3277114764b64b6ca261eb46a5952ae76265616c2ac2ae556a68d142a28d,0xaf517318ed2da29b16f25d27b056b69c5425385b3db2896631ac6ea1831b22ce65525231de51635b228ed96ea2c762e344da2d85a5d932b5b4e284a70b6345142050dcea716a750c18e455146888bb9b516cc63da2d38b750c18d915451a222e3b59b1739954948c70918ec5dacd98ca0460cbca2c6b6451dcd42542041dcb72da672d4aef4b75aca2861db4b7c8a3bcf546eca9ba9e7deabb7b33de5b4b4fd4cf3f6669dd9b4afb5965da5e7b6a9bf599f9dce6f9ea8ecf3b6ecded3e7b16c5b175e514e2f4e2f65b16e2f3c9975e514e2f6c8a3b4e2e72f4e2f62ebca29c5e9c5b4e2f2294e16ded3e7b45362dd458f6967b267da4dd2f3bb3695f6b2cbcfe,0xb4b6f2a363dc10685b4b696ece1acb9c56263a9511163b820d0b6f71db98e1a65b6986a5b820d0b6f71db98e1a65b6986a5b6654330eb2a6c99aed966f599ee08685ee48d4b689e5a27312659044b18b8c0a23175a22b654d9335db2cdeb33c822c2310549045ee53a5b62e18890cc4428218e18624a8a2549ee4dbcef5d66e9eca9b266bb659bd667b821a17b92352da279696e08685b798efb5a60f2d1bace985a3a6eef21516c89f7246a5b44ed162131844442634446c2da092ec88620d704342eb5a61a697b92352da279697646d9631718b65bca2c6b1762ef25d27dc5448779458d6c8a3b65b96e2d589c9b16d944c354e2d62dc451ac5ba5f3c99dca,0xad6b4e450a4e176b42558c511140a26cd538ba8d6171a8928a4e5b88a36b4e450a4e177b4c1439306d618285060dabb725435c372f3e51122c944f5c68a22450289cb538b9a39a31cc494a113b255a25293585b00819694adcf944459289ed684ab5860a14183668563ae08342da2e6bca8d8eb88a3d6cc70d332d1dc451eb6638699968f1e6f2d9b6aeb72d2dbca8d8f7041a16d2da5bb386b2e715898ea544458ee08342dbdc76e6386996da61a96e08342dbdc76e6386996da61a96db952ecbec956894a4d616c02065a52b73e511164a27b5a12ad618285060d9a158eb820d0b68b9af2a363ae228f5b31c34ccb4771147ad98e1a665a3c79bcb66dabadc,0xc5ce2288a445ca2e51592517d8ed6775375d15b67db2d843ad00a41b625a5ae986a59c4511488bcc53a5222ed1032055d30d4b388a22911798a74a445c1117663108c1da20640a9c4511488bcc53a5222edb28b6d9f6cac5b3f7636f2a363ac96e228f5b31c34ccb71147ad98e1a665bcef5d66e9eedca9bd667637155714d596aaa4d4cec9698edb565b7041a17b8a46a5b2277041a16d2da5f6bb4e0f2ec7661d1bb8a46a5b2277951b1ef2a363e3cde5b36d5d6fb5da7079763b7de39b1e7a3b2c9625964b12dcb72d92a624ae25526b0b690486c2f7cdd1c9430712b5ef29d6b4e450a4e1773944459289b354e2ea34c495a25293585b0b562647250c1c4,0xef8dedd3cfbb36e228f72ce7717be9f3efa7cfdcb39dc5ef5d4dfa7dbef5bf9ff6f86b6aba7eec9aee96fa7cfbe9f3f72ce7717bd352368e6f9d46e3bdb61a9aae1ebb06bb25eba62c54e96b562e9d9298c7b4cee5b88a3b96e5bcb796f2dd3cf70e2a6a25897b6e61324865c925b0b663108c1af2de5b8ab625a5ad2d98c42307696d2de96d2eecddd9b0f329ba59cf6881902adecc4ed556711445222edeced9cc53a5222ecc621183b440c815ae98b1155317d8a74b6c5db12d2d74c352ce2288a445e629d291176c4b4b5d30d4b647b2524b23e629d291170445d98c4230686175a1584c921972496e228ecc621183b440c8158d1663451898d17d8a74b6,0x2f28b1ae5dcbbe9f3ecc6508c1acc6508c1bb6c34996a1b39834ee5b4cec4ab488486b12ac618a10c1ae228fb9673dc5edb3a5b4d1929a5b28987cf1d4eb7f5cb97b88a3b31942306edb0d265a86ce60d3c158694921b88a3b4bb4bb4b697575b4751a6d1edb28987ab6d1d469b47a9c5fbc6ab8f761aedd3cf6f2de977f3d1ef8ded22121ad22121ac2dc451dba79eda442435b9a363db0875a0148366328460d66328460d79161f1dc69a9bb169a77b6c34996a1b39834f7f3d1],
pack [0xbaf54ea6babd5f9f5def3aeef57f3aef7cebbdfb7aff3afabddef7746b5b5bb1ebd7ace9aef5bb3efbdfad7f9d7d5eef7be75f57bbdeef7f37d6bdbbdeabbbf7ffff5af78d5d5e77759c0d5d5d1ddd3caeeeb7a6edaea74d6ae53bba3a95a8b51d6ae9eb3b1aeafab5e9d3699aa769d369dabd7675f4bd775eb2dbbafd97de6f6cdededdef2dfaafd6bf1db5679dd1ad6d6ec7af5eeefc49db494d99cf3d24be77b1249d96bafd7ebf5f97e5f24126491c2b1af17ada9a66b562a9d1a755bc2fc539caaa682565397e5fafd7ebf5f24126491c3b5bd6d4d335ab9df154e8d38df8a739554d04aca7492f9df893b6929b339e7a497cef492f9de91aa54d2f532f,0xdd9a3aba30155354857512ad2d37766b9dfa497cef5a6f5a55b55f4138924dbd6cf37ad5b75ef7e357579ddddddd7c48e66929b338f3d24be778d559cb95dca932e54994eb57f3aef7cebbddd6aef3aef7cebbdf62d4cd4b953cd3596d9b2e5bdaf6cd6da9dad6ed78d559cbb5fabf57e75ddeafeafe75defbf7ffff5aff5aff3afabddef6f535757e7774ef7f776dfcdd6bdbbbd5f9d777abf57f3aef7d5fdfbffffad7f9d7d5eef7beb5f381ababa3bba77bfbbb6fe6eb5edddebf5fabbafd792675fdffffef7ef7eef386aeae8eeeb75d575ea6aeafceee99d35deb767df7bea74d6aea74d6ae996a34ea7acec6babead7bd398d4ed2f4e74f5ebb3afa5eb,0x7d5eef7bbdef7dff37d6bdbbde7d77bdbf7bce9aa76bb69f76dfbdbf6dafefebcef7ee6eafba35adadd8f5ebd9c3575747777afd7bdbf6dafb69f78edab3cbe24eda4a6cce79ebf77eefd573b95ab8ebaebc35dd3def77353ab5f76fd56f2a4cbb7eaf9d6afedfabf6fdb7e75def95d596d9b2e5bdace5def35eedfb79c856b69e9ef79cb353ab5cd72ded7ddbf3ebbdef7f7bfbbf779c86a9daeda7d3dd6f4ddb5cddcdd5b6d5b1cdbbace9b4cd53b4e9b4ed596ddd7ecbef37b66f6f6ef7bdfbdef76bfba35adadd8f5ebd9d53b5ed3ef77ebdef353ab6daffbfdb7e5499e6f5ab6ebca933cafcafdad2dad695ab66b69c555dd5fabbaba499c25a99aaeaa9,0x1aeadef77abf1b7edfad36dbe57565b66cb96f6be55b45339ca72e356aeb9af8b691499cf3693970d774f5f9d77bdbcef7f7bf77bd54beab2db3572ded4e299ab49e5772ddadf1ab577357554eecda72eae7bddf7bd6ed71ab575cd5d553bb363ed7edfe2da452673c4ce7b7f6bf35ad04d94e6d272e1aee9f81824b6b4f2fcbf55b5badfaae630ad655e9eafd35dd377e7afbb7e75ddf375af6eef57eaf39babdeed7e74d77add9f7def77bd35757e7776eedbf777cf7bfeeedbf3ebbdedfb7edeb56bdbf7dbf7d7edfbbeeb576b56bdbf7c35dd37bbedf7dbf7dbd6ad7b7eeb76bdbf79ae5bdaf3ebbde36fdbf3aef7ddfd6bfdbd7f7bce9aef5bb3efbdf9d,0x53bfadd7def5bafbdeefddfaaabebbb7fd5d5cb95afd5eb75f7b5ad5be94abe5de24af9deb75f7b5ad5be94abe5de24af9ded5ba76dae994e74f9eed5ef777adafbddbd565aa7ad29eb64ae71ad4f1ab0d4ea357736afd329ce9f3ddabdeeec933a0b4d329267fbc92df3e672653dab2cb5f5672b924c79b34d92be6de71d6cf7a6539d3e7bb57bdddeb6bef76f5596a9eb4a77adafbd9ccabde192af8ccb3864a9b19a4d95acb557aedeab2d53d7b5e3561a7546aee5d5fabf15ccd96555d7d6d7dec6092b92776f5596a9eb4a76cb5f5e3561afd7e6d272edfdbfad36dbf125673cda4e5c35dd3d7e5fbbc832afe5fb5a5b565bb5dbf2a4cbb7e57ceb57c11,0x35d65be6ad5bdbc6254f194daa4a9d3b7b6fdf77d5e30d58a9a49e75ddd65be6ad5bdbd66b9ab5aeb8c5735495d73915f6ebd7924d6b4dab4dd3a598c29b5692a7493b6fdbddddd5dba652ce9e97f351a69f57e75ddad5adf5ad36a9ba74b8c4a9e315cd52575dbffbdfadd7def6bffeb75f7beadef8c4a55c92ef7f56f7c6252ae4977bf77a64d3b39a6694efeb75f7bd6ebef7bbf77eaaafaeedff57572e56bf57add7ded6b56fa52af977892be77add7ded6b56fa52af977892be77b56e9db6ba5fcd469a7d5f9d776b56b7d6b4daa6e9d2e312a78c5735495d76ffef7eb75f7bdafffadd7defab7be31295724bbdfd5bdf1894ab925defdde9934ece699a,0xbcfb5b55bebccaac5454a557f76fdfdebe75579558abf36f3975b5de5559cba52f9df6b6ab7d79f9c92df5e797abaed74a5f3bed6d56faf3f3925bebcf7af3cdeaadbaf2f575daf6b6ab7d79f9c92df5e6718a9e5562a294aafdcbfadd7defadfab7be31295724bbd5bdf1894ab925de6de71d6cf79f7757bdddeeffb3daa654cb9f3b3a7ade4bef39d5fd6ebef76feab2d55ebd6ebef7bbf779c9acaada6b576df7f6feab2d55ebd6ebef7add7deeef4c9a76734cce4d6556d35abf77ab35b59ab38d2a79c6953f6fdbf4bed55fb51cd3eafcfaef7abea76eb7daaedecd75ab5bd65be6ad5bdbd6d36a9ba74ededbf7dddaabf351a69f57eaf20caadf6abb7b,0xf6f77f6bbbeebf9d777cdb6baede75def9d77bf36daebb7a65a8d3a9eb3b1aeafd97dcddd9bbbb77795f9d77be75defcdb6baede996a34ea7acec6babf65f737766eeeddde57cea5aab24b4e45e6b54abdbdeab797e5499edfb7eafd5fabf6bbbdaeebcd55d73eedeb152aeb52abeafcdeaadbababf57eaee5559cbabf37aab6ebddfbbf5dfbbfbaff75f796f57cf77bcbd5d76b8aa95e7337dadaadf5e7ffb6f7f9c92df5e79bd55b75e5eaebb53a96aab5d2f3f3925bebcf2aace5d297cefb5b55bebcfce496faf3caab3974a5f3b2ab1514a955fce496faf3debcf37aab6eabdde73d7ac54abad4aaf952679bd55b75e5eaebb5044601115550447f3925be,0x39b49cbb7f6fe75def9bd6adbab9bd6adbabe596d75b2abab76d7b7eab7aaee355672eabb95d4d5abab9d777e6db5ebb671ad4f5954abe76f5f7bfaf7b66b6eb76de75dde6f5ab6eaf965b5d6caaeaddb5d2d9c534a7e75ddeefeefeefdde721a756bb69f4f6f5f7b3a69d5aeda7ddb7efebdddb7ddf7786bba7abf5dfcdeeaf6f778d559cb8d559cbabf3aeef0d774f1aab39716d7de9e6de72eb6bbcdeb56dd5cdeb56dd5dfbffff1d4eb57d5cf3d7e596d75b2abab76d7cdeea],
pack [0x8633d19b86510204142410a2440420a110828462604c1220b4c23242b28c132ad0a31684c841329821862c2609105a6119824416984661142114b588c88021a6b2cc584a16485ab132f356485bac4cd18188420d8318921b198c852154661526aa144688a0b61963b09e25b26cc983adb23971312441b730c664a06151250c84499b9830c46822012604040120890aca304cab428c62504040484c98431124363233243b8e601008040200802db6d9b66340a4400c042001005452221400130110850450829210a00802010080402db6d9b66340a46021000802002a29110a602210a08a10524214490d8ca080809099308622486c64490d8c88880cc31c7304,0x2621a2038d268412ca10d03644b240210022486c64410400cc0c304919921c681c4020048108e0859216ac4cc4c4504128890993093112436320404842001000008000068204420a110828490409420a1108284404a910890a4505805020242040408001522148002040484230220440821448808808414221a6b2cc584c584c1220b4c23348592164b1336114562c20894b58991020851220440420a111010d359662c2609105a61198b09e6ac90b75899b08a2b161044a5ac4c804022020100ed988c924128e08e08c1e2b242dd626311100690b242c96266d09908265304308921b198921b198a5856d19a2282d8658ec2715a565306dd68d338989220db9,0x105a611984611cd42114b588c81050910470712cc9835b2325021a0436c6e6807080484c09215946099568518f159216eb13201a11a0436c6db232020090428202024264c21880400801240d2260255044532144d10101aa44c2822100040000220880d040888220441112841422101805020242040400c2311044200e36982b226880801aa44c2c46102020884082848e0470230460e36b3260d6c8cd10841b063183183828260b1a061712d93664c1d6d91cb25030a892864224cdcc186220220342609215946099568518e164c1b646460d08c5aa44c36c6a298b080000804009021000010010010000006080304000d01011102202203b66349522095452,0xd08088022204d128820822088406014080908101804004100420055a144588a0008108044000004c851340210509107080440440d20409300a0412102070322099221021000caad0a2311aa291310344809200844048002ad0a22c46a8a44c415000802800204201184022008004020052042800000990a268089218c0c40100400182002481b8d305684688122144d0188941108214482252d626440881a1302684c13426420994c10c460d0592164b13204a043131139a8ac58408284802208830182a041a041008020048204b0182a04132144d8005001a041006030540824001a04188c20404082849a2510420a1118316131302470684c8413298218609,0x51922486c64490d8c8c118222236190550101030503008921b19809008a52368c9a48d8c8921b19809008a52368c9a48d8c8cc90ee398084410204245a3132248d8c8344418a1842861040345c429a925592152543209010882040848b46265dab15586103b5683490c50634420a40108204034408042100104100844b824551202110408109168c4c89236320d110628610a32248d8cd0c8268292299449a2248938884410843141841a220c50c2303524ac942a4a84c122041144402110411246c671a9235a320d110628610a32000403524a8100800000881102082208802121100000132144d008020076cc008020000004200100400002208406820477c,0x260208821204070a821c286022d0408128103111038d020500368214460208821204060112084420e0a2412a841c6c04008808db61086044120826e350c088b4106d28104c42c4a810410820800440040044082144c04001842180824104e15043828904aa1040c98422486c6460648921b188a966e15291ad4673454b370a948d6a339a430449321886214648921b191243632304608888d86415404040c140c022486c66024022948da3269236322486c66024022948da32692363233243b8e600110010011020851301000610860209041385410e0a2412a8410326108921b19181922486c622a59b854a46b519cd152cdc2a5235a8ce690c1124c862188,0xc420a018c0c6c49666016254247031c138608d892c04225c2215848404842250d8c841403181881490c6062130aa2444a1b190828063031029218c0c430310080240842615448841403181881490c606345c853624b3302c4b1c122486c622822a59b854a46b519152cdc2a5235a8c844b82455120412168c4c482501008410c2060818228369b45a42912436320aa220c5061124363230460d048922992113257320aa220c506112436322486c6486089264310c68244914c90892430a2530889a2e214d1710a4411040020002000000881020a122054880010084008098080060208821204060218082410204a040c440004400400440881db31004021002,0xb2112442898e120851208a4aa248414221050882292a89229615b46688a0b61951250909132f20c223021050884142208a4aa248a5856d19a2282d865449424244cbc83088c0b0c8b012433798630601098c8002008000088220881102204428910a22080481104430980430601088100802408220440880840484220402009021182304582306384c709a18616931190985512208285a313210500c60624a147081490c60620100481084c2a891c322c032e431029218c0c42024211286c6420a018c0c40a486303108090844a1b19b125998058940a48630310c0c402009020d0838508c26010c18042000020100481084c2a89156251599a005625029218c,0x200000220440841422010024082010024082810044020898810422080022008101210880208a10490820851284525689345c829826010940414116081242a22812482144804009020a0401100822620410e44d121014821448c08c08c11838dac99835b2334041411c4b2660d6c8c9408282091259042264289a20458304482b21120404842040484220410a24c851340809084d286c66844b8442b090080120410080120410b2a5242a92c168ad14ca8100440208988104304482],
pack [0x71c93c4e7130823b83946c19420c5c1cb17072c19c086ddc4339cb87ddf78c5f3e7cdf0f77b8c5e79e6c120436ee219ce50dbb8867395cb04ee84267287062404918240e3bb621cccbe37bb622f332f04087bdc078c86d80c48203c3efbbd8c9f7cfb3875d01c4c0480f36dfb77ef036df85a0cedbb840ce393b7f1cc0d8f37bb060678f341021c131047bf89e6e1f77de317cf9f35941b7bfb632673cd0db018a0cdb0061201008040220883ffffdfffb71f7460f1ffcbfeeffffbfdc6353410e031fbff44fce620882010080403ffffdfffb71f778ffe5ff76383fffdfee6821c063f7fe89f9cc36c062836f7f6c64ce79a1b6031436c0628777c238c80cc0,0xbbfde107cdfbff8b7fcefd7bf2e8d890ff21b603143efbfc23e39436c66d8297c347dfe27ce8008eed887332b2b2c1b7dff6c64ce7cd0db018a3be27363831f2ed8f976f0d88c5c1cb17072e1b11c5c1cb17072f8f7ffee4fff3efe3bffd93ff3df87e33ffbdffdee3be2736082104208d8328418418b83962404918240824086ddc4339cb8deed88bcccbdcb008132136842665082360ca10420c5c1cb083120248c120436ee219ce50481c6f76c45e665ee580409909b421332804021060100ffded305b6c800800801c3ddb1179996cb0e0f1bddb1179997e1eef718bcf3cd86d80c486d80c487af603c4e1d740713012020e7bbbde1039e3c90676ddc206,0xee219ce572dcb2104ee8426728ee0e50040079b77ef06df8bbf9d7f3bb709080786270b311c3eefbc62f9f3e6e1eed88bccca017cd7f3bb70edf8a3dfc4f360dbdfdb19339e6804608c1320fc3bccfbefb735832f0c1ebdff77b801918d47cbb600841e1b11802104010088b8396283e3bffd93ff3dfdbb96cb003220f3eef0df97860fb7dff77bb2dff9ee006477072800c00600400f3eddfbc1b7e2f0f7b80f19001001e1fdbd067f1cf9b6fdbbf781b6fc2ddbf8e606c79bdd83033c79a18218385911c3eefbc62f9f3e6f0bf781bf1400be6b1dff77bb7080604c8f9768fbfc4f9d1f2ed1c11c11fe5f778627c3f19e1ee23082106107ff7b7efffc5bfff,0xe37337bda104c08802364db58a0f8efff64ffcf70fbf9aef7b7edfefdfb765837f66b77b47f2f6cd60cbc022e0e5007862430420e37b11fc77ff89ff9ef8dffc4ff9bebffbda3f7efdacbdfffddfef87733def6c307fdeff7efdbb2f7fff77fbf00c8820dfd9added1bbda2080647dfe89f398fe5ed9ac197a366d853e3441104635e1c66641fcdde1bf3784135832feb7e5c00c8d83284da10999420841c2cc470b22387bbdc62f3cf3400e1eed88bcccbd77f3acafca420102647707288200803c6f07f3b7f3b008823070d88fc6f07f3b35832fe307fbb7f3b1078de0fe77fef77f3b65bff3dc7707298110045c1cb00209020ce040070f77b8c5e79e6c36,0xac521b6031436c0628010021dd01c5428fefef0eaf8fe86d80c5e368c87bd01e299b406286d80c5e368c87bd01e299b40628336c01848f633cf63bda21ccca1b4062a03bb855c76571d8b13867a31f5c7afd1eb984d111ec679ec77b44399976cc3fefbec6d98a036c2af1b87d8c63ec75f3fb87f67b7ef7ef62c48823c7a1bca3d8cf3d8ef688733286d018a80eee1571d958a1b4062e134470f6d127b35c3db464f67b62f7b0abc7501ddc2ae3a083eb8f7ea3d730b222104683363d8af3b0da03179b6d06d8a80eee1571d958b1e2403eb8f41008fe5ed803006364db586d89cd1fcbdb35832f00882307fef048823fcbeefff7b1047cbb6008a0f0d88fee,0xfbf8ff7f16ff3df8de33e3fbf1b7f3debdfceecb083cdfbb7f7bf8d832f8ff7f16ff3df8fefc5bf9df1fdf8b7f3be7dfbf657e6fff9bfbf736fe7bff37f7ee6dfcf7fdfcefb2fb2fa27b8d79e8e0c7e6fdec208d832f1bc67e6fefc6dfcf7f1bc67c7f7e2dfcef5a372e1b60314105186d80c585010f1bde836f1484280878def41b78a42847bb0c5e679b2b1486d80c50db018a00400877407150a3fbfbc3abe3fa1b603178da321ef4078a66d018a1b603178da321ef4078a66d018a0cdb006123831f9bf7b082360cbc6f19f9bfbf1b7f3dfc6f19f1fdf8b7f3bd68dcb86d80c5041461b6031614043c6f7a0dbc5210a021e37bd06de290a11eec31799e6c,0xe361f5f853e37771bbbf1bb90180f20303c38ceee3704411e3d86f28be27361ac062c3ebf0a7c6a236c29f1a2cc459ac3580c587d7e14f8d446d853e364f8d1f7f13e745988b35c3ebf0a7c6a236c29f1b867463bb8ddde377203021b6031610214043c6f7a0dbc50a021e37bd06de28823c7a1bca3bed887332d0da7eff7b8f35f9e7e7a103b43867a310db018a851ddc2af1d0db018a00400e1f77d127dcead2486851ddc2af1d0db018a1b6031508f7618bccf370fbbe893ee7528475c24f675c33d18e19e8c4010047071e263e6fbd8411dc1ca107fef6fefc5bfb7efe378cf8ff7f16ff3df8fefc6dfcf7af7f3bb2e3c4c7e6fdec20841ffbdbfbf16fed,0xdcea430650102360ca1358459a8b83962e0e584d61166a1ebd80f13875d01c4c0d8f6f6e0c0de3da0822e0e58b83961358459a87af603c4e1d7407130363dbdb830378f6820b87f5fcdb0b9ff1bc3f1c8628c6a208f9768020084108210430650c19717e27cd0033ccfc73c3f1c8411f7f13e76104208418be27361047dfc4f9d0020042020040408081c2f9887cce516622cd637d621cccb0fafc29f1a48080ca236c29f1a3efe27ce8b31166be1fd7f0b3f8d446d853e345f139b0d603161f5f853e3511b614f8d17c4e6c3580c5ddc6eefc6ee511b614f8d93e347dfc4f9de103c68cf33f1cf0fc723e5da3efe27ce8b31166bfbb9beeeff8fbb9446d853,0x23f97b600c018b83963eff13e763eff13e760eefbbfdc7477cfba008c6a1c18ef89cd87063f7fe27e76360ca09ac2166b867631e3bf1c9c7b83cd033ed8d4dd6eda8d8328fbfc4f9d83bbeeff71d1df3eebf2e1fef188d832801801801003cfb7eef06df8bc7b83cde6dfbbc1b7e2efe760cf6e186f3da6b065e1042021bb710dcea3be27363be27361046c194d60cbc77c4e6ccd603178823c7b0de51f7f89f3b1f7f89f3b140527877fd7887f3cf2e0eefbbfdc7477cfba1bb71]]; let ends := pivots (width 17878) 15 baseCode; let startsPilot := (width 17878) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 17878 startsPilot (fun x => ([ pack [0x7fffffffffffffff03fffffffffffffffffffffffffffffffffffffffffffffdfabf7f601f3ffffffffffffec6997c997dfff816fb83bf3ffbfd8e07ffbc9cae7d3299fe7f97ffffca9ff46ef5bbdffff0165c13fffa7e1d9eaef],
pack [0x78fffcff6fff9bc1fe3ffff75fc71a31f37f0007ff38f37fffffff7fffbfb00f8ffffffffbd560f3fc2e7eafffbfffffffffffffffffffefdffffbfdfcdff7fff7ffff7ddbeffff875eff7912a44affebfedf3fe528f9fbffefd3],
pack [0x177fd73ff1f7f67264ec40187babfbbe8ff77ffffc3fff7f1fd9fbbff9fbdfd7fff3f7bfafffe7f150ffcffed4011c897d9698063ec4430e1d5de065745c16cdf5dbc7789b80dfbd020df11c00700fc80c0380002a2860200042c],
pack [0x288020814e0a098d9b38bfe784589fed6188f798bfd7cf83f33756c04354fffffff6a9ffffffff0d0ff1f1fb2baeeb76b66b6fe9003bedd126233fbbbbef69130a953f8f7cfaab77ff7207e3ff8ff07ff3fc7fffc7dfff9ffebff],
pack [0x67bc0380b0e5e50cf9e18339a03cffffbd8ffffe7c37fc731f81f09e01d8cfd3dfe3b19fa7bfc70110fdcbfbd83b01ee83a6599badcc5ad7777e7dfeef7bebd18ecfe697afffffff8ff077dfdaff6fcf4ffbefe9bdf4e03980efe],
pack [0x48d36ce74fde0affbf7f3dc6c7df9fed51c8f799c3e803aca06a0d63be25102c023c4a205804782faf0624053fa69f6ffed69fefd7fd77e9cc8bf1fd3ccff77df3fd6769d8e81f75376d83fdfff7f000bfffa7cf6f2de1a67e53f],
pack [0x177fff7fdcfff4f244be589c79a778028f77086283cf0f80f56f9defbfbeb02e311f7d605c623fffeff1b3742737ef11860926745a33a439a88186031ba41c3a683019ea643f2082f9f2022225089037f0041836d25b1f9ffebc3],
pack [0x7f009f78bf5e763efdcbe66fbe7066727e308865bcc033dce8b57bf4dddbfff4623bb7ffe8c478def30a5c8bfd9cf2f77df9e7fded7e98e6dbf65bd8c493e7e6976ef8979b7f608acb1da6ffdffff69656bfefd3ede4ffa260513],
pack [0x137f130ab1a07fbf5e8668934a89818e1c80886000c77cd05bde261966272022844c4e404508980c43060400429954884975d00ad3813f3ef3fc8e06c3306b538ecd6ab7a643b44bfc8ff46ef5bb5921a949f3fc90df8ab5aacf0],
pack [0x6c2c081406000801a341970cb57664410000779840208000a4228400024400017dc4880002fb870020f18b71b922836682004191247ec0d126227dfa0b63982c792094406614491434f255910a442fb84ff25c0d3d321501d40cc],
pack [0xe040000001400010006000000010627400070008002c000000000000400800000080100000f29008700e000000000000000000000000000000000000000000000000000000000000000000000001000000200000000000001]][x]?).getD 0) (groupPaths 7 (width 17878) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xfdffb7dffffbfffffff0edffffeff87effe104143ffffffbbef7fefbdf7a7d6ff2fff7f0efffffff87c407fdfdf7ffbef5fe5ffefe1bfddfffffff0f840eefc154067c2701555f94fffc3f8647ffdfffffff0fefffffff0ffffffffffffffffff5ffb7ffffffe0dfffffff810507efefffffdf7fffdfe57febe1dffffffe1f7ffffff87bfcbffdfc37ffff842002fbfff7fedfeffbffffffe1fffffffffffffd7ffffbfe1fffffdffbdffffffffffff07bfffffff00e300df801f83fffff7bf3d7bffddf0800003ffffffffffff3808003f321fb5ffedf8c0040003ffffffffffff803c001f870b5ffedf8fe0002001fffffffffff80007fffffffffffffd2ba,0xfffff0ffbffffff87d26084c0007fffa7fefc7002ffdffb4ffef8fffffef100127fe7c611e32c0f06feebfdf7fa7d6ff7f7ffffff86bffdfc2214000fffffcffffffff869312600111fdfdefff6bfffeff87bffffff870c98004400e17ff70000dbfffebfffe3fffff8700200bffe3df7feffebeffefffffffc382103d5fffff1fe6f8fe00e581e0fffffffffff9ffffffffc3ffffffd37fffabf0feffffffffffff047180afc00f81cef7ffb5ffff7fc3effffffe1f832160000200ffffffffffc5fffe46a04f7f3efffbfffffc783ff7ffe3cf7f8001fffdffffffffc3b00500586dfffffffffeffe0007fe07ffffedeb00001ffffffffffffffffaffdbf7f,0xff08ffffbffffff845b81f87f87fffffffffffaf9c0003ffffdffeffffffffffffefff7fffffffffffffffffffe200000001018deb1a41afaad20953ffffff9b00ebffe4bf005c00541872c17b9861c2e0000001ffffffffffffc4800000030005077fffe1cffffc149bea60000037a41aefad209500e82900112002fc6004000011a3a41ac17afffefdfffffffff8941afff8003ffffb9efbff78003f93603f5fefffffbfffffff0ebffdfc0170240180003fffffffffffbfbfffbffeedeffeef87bffffffc3e498e118022820870001affff8fc3f3e00e5e38fe0001ff8000fffffffffffffebf0017c0dfdffbffff7ffffe3fffffe20009eff7ffbdffef7f,0xb563ffff7e007f83f4916bdedffffbf003fc1ffffffe4ffff5be161bf003fc1fffffffffb81f83bffffff01701b0f7fff7dfffd03fa75fffee03ea881ffbe2be800fdfff68bfdf43e0f7ffffff862380c13afffffaa207fdf8af6003a37f7d0f85dfff7dffffffe188e030f8abf71f16ffff67fffcfe1fbffffff0fdffffff87ef7fffffe0f7f7fffffff87feffffffff0fe0001c8e46b81b82dfffffff43bda2ffdff8f83f7ffdf7ffffff86003fffcffffffffff7ffffff08ffffbffffff845b81f87f87fffffffffffaf9c0003ffffdffeffffffffffffefff7fffffffffffffadfffffff43bda2ffdff8f83f7ffdf7ffffff86003fffcffffffffff7ffff,0xeffffffff0d182b81e17fffff5ffefe1ffffffffffffff7fffffffffffffffd5db51fffffffffff9ffffffe1efc00ff02fff7f0157a7dfffffffffffff7e007f83f7dfffffffffffff7e007f83ff7fffe007fff0287d4fc955e1ff77fd6ee8002b000d747fffffc003ff87ffff83e4bd2759ffff83ffffffafd7d500000003ffffff63fef7edd017001507ff3db22fd7d5000007ff3db26003fed6d40000003ffffe27dff0002000b6c00ffffffe60009975ee99405c00541bffffc01400bad8281029296bb6506721f7fffeffe2017eaea800003ff8905fafaa0000007fffffebf5f54000018cd719419756ca0020ffffffffff7ffffff4ffff7ffffff4ffa5,0xbd7fff7efffffffffbf003fc03fffffffffffffffff5c06c3dfffd73b6e0ffeb81b87fffffff7e007f80940d6f9bffffffffffe7ffffffff0ffff]; let hi := pack [0x200482000040000000f100000100401001e380bc000000441080104208582900d00080f00000000203bf802020800410a01a00101e40200000000407bf1103c000180d8d8aaa0630003c0111800000000004010000000f000000000000000000a00480000001f200000007efaf810100000208000201a80141e0000000180000000060403400203c800007bdffd04000000201000000000000000000000000280000401e00000200400000000000000840000000fd1cd3207fc07c00000840c00400220c07fffc000000000000c40000004c004200120020fb001c00000000000062000000380420012000107d800e000000000007fff800000000000000540,0xc004000000782c137b3f9f80005001000e71000000a001000000000ee72d001801ee10d2f08901140208058290080000000061400203ddea7ff000001000000000968cd1bb40c020200001000010060400000078c304ec03b3028008ffff240001000000000007871d804001c20000001410000000000207debc0a0000000190701800a5e110000000000020000000000000000288000540400000000000000028e69503be07a3108004800008030000000018074d89b1db03f0000000000180001a957a080800000000003000008000020806002000000000000000f001fa6920000000001003ffe801f000000214dfffe000000000000000040004080,0x210000000000010a47e078078000000000001063fffc000000000000000000000000000000000000000000001dbbfffffed6620445b650442596ac00000064ff140013407fa3ffabe7811e84679e291dffff549a088f0000003af7fffffdeffaf800000c000001cb64551ef7de7a5b641442596aff17d6ffeefd8d03998bdb7bae565b653285000000000000000628040007f60000044000000300000c1200a00000000000000081400203fe8d830015ffc000000000004040000000101001104000000002013001e062117c718622e00000003c0c1800a18700000e007fff0000000000000140ef683d20000000000000000000001dee1610000002001000,0x4208000081fe0078092294212000040fd803c000000180000a4088c40ef803c00000000047c0740000000428fe4f0800082000200058a00001901555a00401416dd0000000400090090800000079dc7f3ec500000555680200509b7400800240220000020000001e771fcf071408e00900000000010080000000040000000020000000000108000000000400000000000801be0e2713947e47d200000008c421c002007004000000000000061e9c000100000000000000000210000000000010a47e078078000000000001063fffc000000000000000000000000000000000000005200000008c421c002007004000000000000061e9c0001000000000000000,0xe6146c1c800000a00101e00000000000000800000000000003f0020220000000000060000001e103ff00fd00080fea8582000000000000081ff807c082000000000000081ff807c0080001ff8000fd792b036aa1e00880211145ec49ff28b8000003ffc007800007c1b42d8a0000028000000002008c7fffffc000000040108102468ffeaf800c24d80280ac7fff800c24d9ffc01292bffffffc000018a709fff5dff493ff00000019bbf660a01662fa3ffabe0000031ebff050787afd6d62551ad9a129c090f001d7a811147bfffc0074ea04051efffff80000014080a3dfffe622086b660a031afdf0000000000000000060000000000067e08,0x14280008100000000040ed803c000000000000000000a3d93c200028c491700147e478000000081fb007b227290640000000000080000000000000]; let ij := (mergePlanes (inflate 10709 7418 (minus lo hi) (lookup2 7418 15 89 2 [ pack [0x6af3],
pack [0x39fe],
pack [0x0],
pack [0x7fff],
pack [0x775a],
pack [0x2fc0],
pack [0x5750],
pack [0xaf]] [ pack [0x2],
pack [0x2],
pack [0x2],
pack [0x1],
pack [0x3],
pack [0x0],
pack [0x3],
pack [0x0]] [ pack [0xc0000821102a28488249a9f40080000001df5e08001522b8007f9de0f223bbc9000a4418448355ac0002e4c2e7a47529537f257fff800000000000118cb77f00014ce349e66854c1f1a44e6b4408800000037d4ffbf66a6fff67b7ed5bff57f5ff5a5b39a89bfb3dbff6d2a400a80249cf3fe4bf7ffdfcbded5bff57f404402100ffff800042d8900203cd8225960880000000703ae000014ce348ad3dbe50cfc43c0220008000163a7fe9a774ebef00002042548015010158aa0000000020000200000000166cb301c46d96000000002a9108016fffbe0230041fffffffff9d1bbbdffde5f73fc20104b09d1bbddfee3faf84000000e41c000000000000006f,0x200000000000000040000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb88fe3400020851e01fbc0e9c001485831cd00c0c00300c3041eb1f3f0900020010ff7409e00000063f63fc81220490fe3af9a40b5a12109245fd1f0000e9c200174f2f4b517f78d5b2a56dffebd510b932fb122bf11e832dff57efff0003ce1fc8d00018c3f0800400720d4a855f700d99b240005188046158f9fc800a0ee03b9ffe7dc94080000821102a45200a801eeff3cf4001020684002f13a7005217f4b300c030c107a2a882485b41220074e00f703f7780ec3fdc5692c1fbb312ef3ffbb80ec7ff72da12f,0xffffffc0c7f1ffffffffc7e06e67ffffffffffffffffffffffffffff80866398000001dfc88841223bf9510824494577fff7ff81db2bfe9e7c52f69e03fef726eb7452000000000ffffffe7ffefc2208c220801f0008b8e75892819dccf5fdf997df9af9efc007ffeebfffc6afefc8884228202503fedfefdd7fefebffff5d7ef75f91408450ec6b4955514d5f7ead7ed254102a5035377ffe003fffffb5f9fdbe9512b528104517f7ffe00003af911082445d7ca8841227afffa000029a380fca400000000000200000000000000040000000003e003fffffb5f9fdbe9512b528104517f7ffe00003af911082445d7ca8841227afffa000029a380fca400000,0x3b88febc0000e69e6446ff05ffefc000007effac08825245fbf9e000f69e7446fffe00000f703f77ee0c3fdc5d39fee0c7fb9dcaadfd1fbe5dfffffe0000400015af200000200008b142545dabbf7b07381708d48b3c2bec344e34000000000d4a205138d000000000352880448101088ff02e1ff600fffdffdff7c0007fff07ddef3fffc0037ffffffffff001ffdfffff800f7ffff800f787c79a0083fffbf],
pack [0x8cbec862386e68d986d910040084b0a00620a00c0cdd7ef7ffffe7230fdccc3fffdedd7bedafea53da780010084a8ac0003f217b4f200418bfffa758228d6606c5b8e749e66ad4c5f3ac5eeb4479400007fcf69e5c2d969fb72042a94900520207606239a0100a0226f6f7ec01f80016216425ffffa9f65d0949005200eecd0bba0000000000000f49da12000000007dda69f707c54003fdb8e7480c000c50cfe43e776695dd7ff4454de9a770efff026466e6fd807f077e00000001fbc878654797a5edffecda6e1031db4d7eed34fb800007e00801444201055ed3df769f7878e27b61868790260100007afce67653e97dcc02096109e3f69ef69e00000000,0x6f6ffe60003da7aededffcc0000000003ff80004e2068004ffe00039c9c0d801fec47ddffffff00003691491c4507d7f9b833fcd20f8690f7eb07e9c60027fffaf511630bddf685d7bffe67ff7e7deecfd9349d86e9c60877000bb6085abedc289aa1a3662db3000505c982122461249801100961e9c60870a0dd7b9a403bddd6bad900042a3afb22823aeff57ffa2480520000e9cbc3daa7d06c59bba1821d6e64e80000009ffe6f34c24273bff4fec904ab74e453220464918036bb60322862286fdf601f83c110247b6ff10f8fcc10ed0858ef77dbefcdc9f9f7bb3f5c333c9392024c1574efffdfff9c8810c907a0001fe8102c06c920c88109241c00005,0x2001ffc00240007f5754020000017fffffdfbffff9fb3e4003ffffcf808000000000fe601b98c3664c0373186ccfff8cb0cddcfe24d429618bad2961fff708d91c8bad0000000009db7001d61100661906619fe0ffffdf16af6d6911084a420d12081240100002301d50001354009b99def8606f08011000101007f443e01120444833c18cf030f5b62aa2094820092086fc3046f06840142e0010a00005ff91ecb733bd7830cf155c77400004d0373186cca681b98c36655b00400001e5c7fffdfed3d76f6ffe60003da7aededffcc0000000002e0010a00005ff91ecb733bd7830cf155c77400004d0373186cca681b98c36655b00400001e5c7fffdfed3d7,0x10f7eb07096130001000408480004104b088000019862dba84040001200000000200001fffdfff9c8f10c907a80248f10920f800e052e00e2480000000003d002410e0000260083bffe25444001ffb9fbefffc00005cda13510e7401417a5ec0001fc439d00505e97b00007ecd830319800011fef9ff924807ffffffff9000f810ee99163ffc0007ecf9000fff928a2d407ff007ecffff00034007ffffeff80],
pack [0xc0001bfffffe0000000057f0007fff800220a1fbfb2add47800074bf4fdaed3c0071bbe79b7c0a5000011f3d185baadebc807b00000000003ff80037dc547f8020a80019fe7877c0040001004409800000038180062003f801bbeba000000001781a3200001ffedf6e00000000000200013d24bf7fe9f440000000000110001400000000000000000003ff8000000000000000503dc00000a8001ffefedd5cefd73c88000a00001dfddc00000500000000fdc00000000000af540000001bfff8ffc00000001cdb6efffbdb6d000000003c6ef000001fffdfdfffc0000000000686975b4bdcae44001f8000068697535bad4dc000ffff1be3000000000000007f,0xffe0000000000001ffc0000000000000000031fe038cb000000060807830008000000000000000749969c020c3d7e00100000047e03d8000cc00000001e01af40ffef62b6a7df6b001dc00cff3c3be0ffeff740000000011e00000000005e89ea00000000001ca0b007213c0000001fc05ffff00000000b0f0cf30001c779be0780000e655bd0000573bfb9ef800000001800014bbba90080217b7a0000001401810081ef00159fffffdae77eb9e7ff7fc8001babffe76d962200011011bffeffe00000000222fffc800037f7f80000d705898ada9ec2b373fcf0ef800000000121800200000000000d2fffbadb609ed20065ee1946db6efffbdb6dba5ede,0x3f3a4e005555543a1f9198000000153bc001531e00000055c7fff99c64000001bfc0000000078800000007ff88000800003fff056183ad0d6100019fdb1a8bad0000000000015979de131c0000c000000000177710f76d6000002f400800000000100005ee21edd9c17c00800000000000002f8000006106fe43e00000000000000000381efe3fe000000000000000000000004422000000423fb406986c00000000000006bcf00000037f8000000043c400000002502ae0000175c4001dc00000000ffe0000000000001ffc0000000000000000423fb406986c00000000000006bcf00000037f8000000043c400000002502ae0000175c4001dc00000,0x3d8000ccffff19619bb9107e0000007fff8500d700003ffe243fe00009618bb91dfe0000000000d2d1fbadb602c76d1fbdb6c23596701f51b280000000003c000361000000000003efffffe2544000b8c7a8f92b74c3d61fe000000000000012b5c0000000000000004ad7000000000001402e1ff600ffffffdff7c0006fff07fffd66e9c003fffd5f7efff001ff7fffff800ffd5f7800fffcbffdff7c000c0],
pack [0x375f64010001000000000000007fff8000000000002add4000000000000000000071bbe79b7c0000000004000000200800008084b080040fc00400402208007bde12041ffffffffe000010003bb6400007fe0861a090484048038116b6ffadfdc00100801541001c0800000000001aa010991a0000420120f6b6ffadfc00002000ffff80007ffff00200087fffffff8000000070b8800234120400801c11ffffffff000010010480381000000404107fff02300000400604080000010a440007003805040480000001c00000400000002800005ff7fe08201000212c2089608000000000000000001fffff80000000000000003fffff00000000000000000000,0xb7a00000000000356f4000000000000000000007fde6b8cf0000003fc1c75b01f6c47dc0000000000420820cc65c00019b933d80240668008141000000852000000100101ab7b000100002200cff3d7be2000008300000867000052006d5f68000000000020010005046d89483671b6dc0000ffff000008600002cf75bfdc77bbe506fffb80d5bddd7dd73bfb9e05db7fadf180000000404f07bde008080219b616e54a855c400024823ff0ae77fb9f00e04780000000380000e016052edee401000100000003c11f020037f880806010c0080046adec0004833fcf5ef8be9bbedbc9436e150000a0a0000000e04001c08000000014010000000e00000690008,0x200000000000002a0200000000010000000a840000a8204000002a080000000000008050000000004a00000000000004b0c5dc8000002c0008002400000203020200000000000009da203008000c0001c00010000008880e080016eef7400002edf7edbe003ffa100c10002a0010200000000080040000280c10090000016edfbbb7800000008661014019d6b7dfb6df700000280015111401ffd0a0004af90381400000000100096000a00004a000000000a500000000010b000000009000000000001ab7a00000000000356f4000000000000001ffd0a0004af90381400000000100096000a00004a000000000a500000000010b000000009000000000001a,0x81410ffff20000000007f7fef9fffffa8040000004000800000012000000002000010a0a000000e004001c80000e0000039000085000e040ffffe000040002010c00002000830101fffe40000834738570600001c08000ba041ffff80504000012e8107fffe0141000004000000000000000000000000005ff7c0001000000002191600000002a08100000000800000000002a0800000034005ff7ce0000]] [ pack [0xf80000000000007ffffffe]])) (inflate 10709 2320 (minus hi lo) (lookup2 2320 31 144 20 [ pack [0x3b2dc1a],
pack [0x453bf61d],
pack [0xfe14913],
pack [0x300400e0],
pack [0x63dd157f],
pack [0x7490c3df],
pack [0x60941000],
pack [0xf6befff]] [ pack [0x340c2],
pack [0x7469],
pack [0xeb053],
pack [0x300],
pack [0x9a0cc],
pack [0xeaab7],
pack [0xb6f68],
pack [0x1096]] [ pack [0x5ff03fb21ce8ffff7edc089e7b700100199e738ff4eefff977fce75e2bd2a2def1be58a4841c9e4701cf6f4721ce7d1d85b121404201df1bcfff9bfeb84c07a6d32cc010018050042040000ccd8021e6803fbaa80842000015becaffebb08000056fb2bffaeedff6f71a4f01a8ffff76f8b81428af5f77b0024bfedeeeffffcfffedcef0050dff9ab13ffffcfffffc06ffc0000484f0000000402a002002126442ae1dc01204c0012000000000000da5e21dc6208813217613badf35308a3f6f7548103fe8ffffc822020fa002a7d03ba1fc2e625810808e0fffe0020ecf8080fffe79dbe6e40618beeee29e0844888ea01847ffff80af0a1a7c658c0022c087,0xab7fcbdc6bfb3bdffec863fff9f019bbbccbff9ddfe777d3ffcf0fffcb46957bff7f],
pack [0xfffc2f3f1effffbffffd4f9f7ff993549f9f7be15ffd15500807f9e1f6add3bf75fffbfca70b6000f0e29000d0a31000420ba9d4664b0fec0fc000464623f8fffcc000000009a0000d0204306c001e19404f9af3843c526453b88988000f149914ee22620003f2c0842df445a8ff1872c0f834176e1f77b00234581084a2b14520823104451da7756eeb41430000011707c016abd8403fff0431112fa00a1d9b32de5007defc4821a10d4069002a15b7dac1dffc88037d7e035d36cedb044000022004278817f34bae604780014001f4297c2e275810e5700003adfac1bebebe1bfe7fdb65effefb8e36f3f5ebdb7ffea1bb40fbcc81ab020580078c003ac087,0x57d34ccd94d4d4f26ca103d2bd811f677eebcff3b3fceffbffffd0f015fb6aa057bf],
pack [0x4040fc1008a53fbffe59789e7b719144989650eebb1328201ffefabf00000f75ffd4d4e77a9c9e5f01cf0b5f008a5d7d00a39efba64bf0130476fe0291dc040003cd2040861da00bcd4284306f005fbdc2cfdff000302dbab2000500144c0b6eac80014005140c195a5850dc7e00e7843b064ae8ae1ffff0024b832b5b53c1f0c0fc826ddfdfeff77ef4be07d4dd8f71864090080110200300406f33de0e28000a0300049ce839580280bc06fc0005ed8401c00114b09e7410a700001c044080021014178811000bccc63e600140073429aad3db00009b718003b204202ec1021be1c076783b84108e27ee801000112ffe5040ef09862000058003ffe3d81117,0xfc003273ff3b3b0802696380487efb67641e8fb3b3ecefdbff9e2fcffe3d72e36d3c],
pack [0xe0403c121ce8400000840808621001001908633c0000000fe000e00008502000700000000178000000c2000021c63000851100441bb5101334561000462404592c3e4804606ba0003e002303110001fffc0f9aa462fc52045dc13900001f148117704e40000000090875ab22290000890307cbd77eaa4610038001211101400000823132252fef9230201e0400000488fe58191884e800000000000036001000878ebde7dce80c84838dfc6ffc2a1fff841dc002000006000000c8003f8440af02b8002788ddc24bc04006008c0000f021382e3a000067700f0fb2040e26c100e0e1a02dfe400410beefffe01003912fa01046c8000620000580058c00280007,0xff537a7a00bb3bda6a5683d2c8400244440ab5a32d68c8000041ffffc142003bff3f],
pack [0xe040001008ba400001a4080866980f307800421d4eed15500803e881d8757100744101080178400000c2000021c63000c71dc0542649c00004608a03904800000001d8300010660c0c81800082306019410ffaa8193dad9bb4000400000f6b66ed000100000002c98c500b002800008007b64ec000000009a78059319101400000800030050fc88230001e040000040087c00910805820000040a000200818000702a02000000486800000000000063780000002001c00001c820800130a3f0075e010338811000000020e200fe7d1ffa9a8024300000000000020000000a00000004052e66044108e34f3e00003000ea01040ef098020000580078c00380007,0x5400004000d010000000200008301923240a8f9193e46400006100c001c20820541c]] [ pack [0xf8f0dfc0002400e007dfb9f8478e72ff24fc],
pack [0x7ff000000d8018000403fcfe079f69bffff],
pack [0xfff001c00024009ff86040001f81f600c203],
pack [0x20003cda00e00067c0005f8180002406],
pack [0x10006000000000009010000]]))); let yx := (inflate 10709 2320 (minus hi lo) (lookup2 2320 31 69 12 [ pack [0x2a0d66c0],
pack [0x772b5be7],
pack [0x6ddcbc5d],
pack [0x10200000],
pack [0x2ff82eb3],
pack [0x2f57f37d],
pack [0xbc10182],
pack [0x702eee75]] [ pack [0x7b9],
pack [0x8fb],
pack [0x104],
pack [0xeb8],
pack [0xa6f],
pack [0xaa2],
pack [0x822],
pack [0x7dd]] [ pack [0xe0432cc0e11a7ffffda680f6969f739b90f6948c1a0100068807e881d12753fff7ffffffff9841a00ed264a00e9292827a4ffffffffbffff8b9e746767b46cfffc00382003841600c1c1001c20b0060003ff9ff7848f806112ffffdf1ee3e01844bffff7c7ba03c98c5a446781ff18f2c7b74ec00115b9e9a78079319503f9c43a93312ffae258effec81f272000759f803ff958a25fe003ffffb9efa1f9d800808c12382fff7f7bdc72039003d5e21a45222001fffffffffffd08000b7180108aa7fbf01716f374f359861ff15829f47f112c3ba7ef9970700032053028e1431b0bffffffffc1044d301d741423112ffe04b8f7cdfef4fde857ff53ff3d2e6f,0x41809010000596bc003b8000001dffc5810160400c0071f0f001c34824577f],
pack [0x1fb303225440bfbffc0280b610077cabe1be33c2a112282697f9137e2a50a2bf03bffffffe849fe7050d0be7254c6f9d95b23fabd9b63fffbffefe66f7fc6cffff1227cfffef99f3d33e7fff7ccf9e003ef00553f70200601abecfdf1ee0801806afb3f7c7bfffd6f78a546781fffffff8f9b52891f5b9e6585ffadeeef2b94dfa7fbfcffaff906dcfdfe163f7fff99f0018febb59001fff0431553fc804259b385140000cf8f179800000000000022598c019dd1ca3f87c035d20cac0000000028014100020000304a471c00000000000c050c60000000180f00df8c1101e3c001e1f80018038e30000e281e39c665801e30100000120000854790000080000,0x3534a9d800b2bda6d96bc52b388192339f54f9193e46408001000000a0550440000],
pack [0x1fb3af325ce5bfbffe5be8be7967fcefe9be73c2b112282697fd137efa75f8408a01050b588047f604c203f625c63fd8d718162b99b3f0f74997759b4fb7ffdf7cedd8300010660c2cc18000833061ffc10ffaaf8cfdfffff7d13e32fdff7ffffdf44f8cbf79f2efad75ab987edce79d3ffeffffee4a4619a7b45df5f1ad46bbc5fa7db005026f9231235edc0b2f8e608018f918805820000040a800200818000500a02000000c02800000000000020804000000001c06001ca00000080000000280103000100003c0e477c0014001f42100001f00008000000032040000e1000001e07ffe6040000c300c001000000fa00000c40107200008547f0000380007,0x353782bff0000d2693ffc52820efb6761154fb3b3ecefdbff9ef0001e3d72c40120],
pack [0xe044acd7bfff404003fd6b49eff883541b49ef0c1a0100068807e8810dda2940fc412b18011b60107a30f4107b75a042ad57c0543ffdf0133dd61003462404592c121feffc6b8ff312ff7fe35c7f9800010f9aa1840d804118900e1208a3601046240384822802c08418500000dc008004b1040010a0000fff8058108103c1c000823120001fc8e77ec01e07000004008018f81c010000030431553fc80422644f23a0000cf8f179a000000000000201a20006211ca3f87c035d1735000000400280141be8210c830ca471c000000600002ed3865810008e00f0400200c10080040a1f80018006188200c08a084408880018410832012b021a7c792000cad190,0x353786a7f9010d26cbfe052b98efb677cfbca32b28caff7ffeff0f015fa2aa057ff],
pack [0xc6cddaba0004000001f49e00000000e41cc001000c28680050400d5af56ff81bfd1eca6036008faf2f408dab390226a48298059b220e449a1ef9a99dbfb8653c000000000000000000000000000003c0000067380006012c13820f540001804b04e083d55fc3f7bc840fe57dc0090034f7ac0005531a0007f87ef3bfe87730514cec6602200654fd7e0dbdff203f90018f8180100000000004410480420008d8db00020008000cc0000000000020180000000000000000000080000000000028014100024c26304a471d88000000029387ea6a32b000000f000000000000000000000000000000000c080000400080000012709d1346d68547900000d0c48,0xacb5220004c4259016a02d040904988211404c401310240000f0002000850001e0]] [ pack [0x103c003b83049fffc],
pack [0x1e30072afefc9e000],
pack [0x1010009100fb6bc03],
pack [0xe0c084c810000000]])); Veto.mk 10709 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x44000011204f3,0xffffffffdfb7f,0x4400001100001,0xbbf0ffeeffffe],[0xfc00007f00000,0x0,0x0,0xffffffffffffe],[0xb9f0ff2ebc70d,0xbb6fb8eeffcf3,0x9f47c02070c,0xfd60b83f9c0f3],[0xbbffffc043b0d,0x469047ffffff6,0xb960b800000f2,0x469f47d163f0c],[0xfff0ffaedfbfe,0xb80f003f20489,0xfc00002e00001,0x3ffffc0dfbfe],[0x45ffffc0df8f2,0x45ffff00dfb0d,0x3f0ffd1ffffe,0xb80f002e00000],[0xfdffffd1207ff,0xffffffd1207ff,0x20f002edfbfe,0x4400001120400]] [17, 19, 24, 45, 51, 62, 69, 73]) (let caps := (lookup2 919 7 196 15 [ pack [0x74],
pack [0x1b],
pack [0x40],
pack [0x7f],
pack [0x40],
pack [0x68],
pack [0x2],
pack [0x40],
pack [0x6a],
pack [0x40]] [ pack [0x4534],
pack [0x4930],
pack [0xc28],
pack [0x5dfc],
pack [0x200],
pack [0x1231],
pack [0x1332],
pack [0x5e20],
pack [0x6fb7],
pack [0x0]] [ pack [0x7fb83de1efb9cf7fbf7b9effaffffbdbb77f87f9ff3ff89ddfe27dfebef773ddc40bd61e79d2f5879e77dd7fffecff5fbffbc2414061f9c0002ee00000203840641d703c0705c0e031c003c000038005ce000f77c3f60002a90bffde0079700ee000ee3b6bde1f002018f7004002c00f70020b],
pack [0x7fb900e1ee07297da12b7cb88fad6b3c49f38ef9ff3ffcd6df535df306844400042a64b6dbea992db6fa913f6df62d6bc1fbf2433e6be5833220a14da2fc844a7e38039a96003400098021a204b20191a206807343e390163518fe48616812401f812d50048d1ecfe019c201c0fec01c201a0a],
pack [0x77b003c1ecc761fd8123d818aea52359b76307d3ea7ffd99fff66ffe87b2240004289c3555da270d5576950b6c861f45a1fbffc33e798e000491a80000208040641800382802814006808380100640029200008f835a00460f084000086c00045f9cd000003e1d0fe1ba080040ffdc0080020c]] [ pack [0x100922fea8848f64260e13873abd58ab7fc94c01e8069c7dd],
pack [0x106602103001010520301c047f7fb004900a4dfe7fe6c33ff],
pack [0x4082bf0000000824dee7b9f707830000002023e200360022],
pack [0x100a8500340142930000802080804004162bb000000024401]]); let marked := pack [0x10181000000000000000000008000008000d0000d00060000000000000001000000004000000000000180008000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000008000000000000000000000000]; Trim.mk 919 [caps.take 5,caps.drop 5] [ pack [0x79ff7f79dfe9defc7e67be1f77f7fffbfeffff63fedb7bdf2feff2ff99fefbffdfdfffdffef77f37ffbfff6ff7fdfefe7ff64fe9c1f57ba6e5ffbd631efe7de7ffbefc7d7e9f278bffc7fffbdffff7dfbfb73fccf3fbbbba7bffff7bf7e7de3fe07ffc7ffff397e03fffffffff03fffffffff7],
pack [0x7bffffffdff9defe7effbfff77fffffffeffff7fffdb7bff2fef72fff9ffebffffddfcdffef7fff7ffbffffff7fdfefe7ff64ffdc1f7fbfbbeffdffffffd7f5a7e7fffffffeffdf43ff9fffe7ffffdbfff4fdfffdffff6fbfb38ceafad77b7dfe07fffff7ffef7f03ffffffffb03ffffffffe7],
pack [0x7bfdff190d51defa7cffbff97609060000ffc763fc493b142f8c52f879c0034ce4120919640482465900200bf7004c980fe04ffdc1e6e1a3a4e3178f00c07f424018507ac60d0080773007f0002fd40d1d000e423ff922021b10861180670d9fe0009fefff49f7d033fbef01fa03fe3df01fa6],
pack [0x79b838dfdf8106401e033a171701276dec6fbe7fffdb7bef2fefb2fff9fffbfffbdfffdffe27fff7ff8affff369dce407fe44fddc1f7bbdfdffffbfeffbf7fbfbfffdfd06fffffffb7cffd8fffd7efffdffdfffd93ecfdf9fbff7dfe5ff7ffeee07f6c3b73f696a03ffeffffbf03ffeffffdf1],
pack [0x7bffffffdff9defa7efbbfff47f9276d80ef8663fc49004c080130807800037fffc7c1d04001f0741000262b2601cc881fe44ffdc1f7fbffffdffefffdfb7ffffdffffffbf7ffbfffffefffdfffffe7f7ffbffffffffeffbfbffffd9fff76dffe07ffffffffff7f03fffffffff03fffffffff7],
pack [0x79ba39dfdfb916e41e073a171707fffffe007f7fcfdb7bfb2befe2bf81fff0911fd93e5ffef64f97ffbfffd240e9fef67ff64f3dc1f3dbdb9cff5ffed3057f10025ff87fefefddf476798ffe70cfbdafdd49def7bffdf4c3fb0006be0c77ffdba05cdfafeb5ff7503ffbffcdfe03fc0dfc5de0],
pack [0x345863800419efe00fc09e870ffffd27e7fff7fffdb7bff2feff2fff9fffbffffdfffdffef7fff7ffbffffff5fdfefe7ff60edc00f53384579ff380bcbe00afbbbe07907eb2271b8d87f103ff1243d3a2f7e1c8506e1b79e3ff7f4773f493a4407f2c1010a086203c3cd2fc1d03c3ce2fa1d7],
pack [0x7bffffe7dff8c0be7eff97ff77fed8bf92ffff7fffdb7bff2fcc92f4192f1bfcd297cb9b6cf5f2e6db3fdbfdf7fc3efe01f64fc9c177fbffeffca97f7fff7fffffffffffbffffffffffffffffffffffffffe7fffeff3ffbbc3ffffe7fbf76a7fa07ff2fffb7f77f023baef33bb03ffbff3bfb7],
pack [0x7bfeffe7dff9def27edfbfff77fffffffefff74ff9db7b242f2ff2fbf9d1fbcfe9583e5ffef60f97ffbffffff7e9fefe7ff64fe141f57a7eede3ec734fff1df7fffffc7d795c6a2ffffffffddffdee765ffdffbfefee4f7a63fffdfedff7f67be07fffaffffe76103fffbdef7603fffbdbf737],
pack [0x7bffffffdff9defe7efbbfff77fffffffeffff7fffdb79fb27e7e27ff9fffbfffbcfffdffe13fff7ff87fffff7fdfefe7ff64bfdc173dbfdff9ffeb1fd5b7bfdddfdff97bff7dbfffffef95dbf7dfe7fffbe3fffffdfeffb9be7bbffbef5fdffe05c1fffeffff5f03fff7fdeef03fff7f7eef5],
pack [0x347fe3e1ff8deb27edf97f767fed8927efc784e09db7b27272c9275f9fffbffffd7fbd7def5fef5f7bfd9ddb7fdf0767e1247f5c0f5227c7ffd5fffff477abd83c3fff7f9fffffffe7fdf7ffbedfbee7cfbffb87c5dffebf9e7b9ffff87fdbba03ff3ffffe1e5f02ddf3dfe0502ddf3dfe057],
pack [0x7bffffffdff9defe7effbfff77fffffffeffff7dff9b7bff2feff2fff9fffbffffdfffdffef7fff7ffbffffff7fdfefe7ff64ffdc1f7fbfffb7fffffffff7ffffffffffffffffffffbfffffffffffffffffffffffffffffbfbfffffffff3ffffe07ffffffffff7f03fffffffff03fffffffff7]] [(inflate 919 21 (marked) [ pack [0x1aff07],
pack [0x1f5bff],
pack [0x0],
pack [0x1eff80]]),(inflate 919 21 (marked) [ pack [0xcff80],
pack [0x1e0007],
pack [0x1fffff],
pack [0x0]])] (inflate 919 21 (marked) [ pack [0x1007e],
pack [0x1007f],
pack [0x0],
pack [0x10078],
pack [0x0],
pack [0x1],
pack [0xff80],
pack [0x120004],
pack [0xc0003],
pack [0x1e5b80],
pack [0x1aff00],
pack [0x4a480]]))),
(let baseCode := [ pack [0x7de373d3a754a7a59daaadd458e2523092b37486d16e5b08769e6771f6e9c352dddaed3a3391ce45a848e9a34585da848db76ac39d8fee6b4ab37ba34585da848db76ac39d8fee6b4ab37ba345a848db76ac39d8ff7352a38c98a956c2f68551da3ed98b617b42a8ed1f6cc5bceefbc6e7b4b74c352d74c352ed976dc757b696d33f63e6f17b717dfa63b61aa23d7671a16ab24ee1b69c4d6555eaca77abee9bab4c6aad8beef6dc7576fdfbeded9efdd9d98ad4aad54c251b22adccd1f2ddb2d996d9697a8c9e74c74356255c799d0c5937fb99a3e5b7b2dc5b85d68c5552e3aaab71d55e56f6aadfaadeb5a2aa971d555b8eaab2da5b4bb1d8d4db7536fb4b,0x29e19cad3803207765cddab],
pack [0xd6d7dedea472bfefbce66f4d7fb5cbf38221d29fbdfb7e6dff30d6477fadd7defffefe62a7b39ecf3aeefbefdf57f3aeee6238aa48ebfba6539d3fefdf57f3aeee6238aa48ebfba6539d3fefdf3aeee6238aa48ebef6fd9ed54b9ecfabfdb7f7fef7f5afd5fedbfbff7bfad7e6dfadafbdeefd6d7def9257ceff5ffb72effd5faade8dff9dffcdeb575b6770dafad3253bb997dbf720f7344bbbe65edf77f96adff7a77b6fffffb72effffeddaff7ffff7f36eed37864ab1cb9a3f2e9d6bbfebf5dfbdef5befdbd65677f2bdd9dd39ded3fffe5d3ad77debf37e378c2b4e79b9773cdcbb94fcf4cd94cd9ce13af3cdcbb9e6e5dcebf77eef469a8fb2a3ecfe6f,0x33453dbe61d6477fd7fb5df],
pack [0x1286c668c9b0530db462644c0a20c09a4b58c05230220844a3c345d9222486c64889478e1941650410a2410a1440c10a270593095620c1041104110a1440c10a270593095620c1041104110a1410a270593095620c20200801020202203180734e6a44811018c039a7352240844a248d8c8c11246c64d246c644022000011002000f30e20011003084801bc5418c09da421648a03c5b4012b80859210100c02041a0842000c47200001278e48aa7367cf3400080020a90924388e41521248880468228348d826c1bab869d4e2e16ce1b6c61f82a42491280400840e35023cc0001e60000fb03f93079307f1a411e60000f30000780400801987d600f5803f8c1,0x3c70ca2f8c85f1230081081],
pack [0xd6031707fcc6301439994320c1f311c6dff3c620820088223c7a1bca21b60314889c78d194565146c1941020420c6c1978fefc5bf9dc27b8cf3d1020420c6c1978fefc5bf9dc27b8cf3d102046c1978fefc5bf9dd28dbf7f8f5f9fa107060c8490e434108383064248721a088221b40628010da0314cda031440323e5db118231affaf23831183cdbf19f87b11f1efff1cffe7f787fbe6bf776fffbfbedc2d1b91e4ba3c1c4723e5db278db6524867cc847c1b1fa3dfc4f3765e47bf89e688043021038d6447f0dfde06fe3bf0bf781bf1bf8f7f13cd3804608e0f37e33cdf2ede6f976ffdbfffb7ffb7f9bf19e6f976f37cbb7804608c1fd7ffdefff7bf801,0x3c38ca0f8f61bca300a0879]]; let ends := pivots (width 2138) 15 baseCode; let startsPilot := (width 2138) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2138 startsPilot (fun x => ([ pack [0x6deffffffdbedfbbf03ff3207e60f0742f67e0978ceec2],
pack [0x6debfffffdbedfb03bffff23feecf1742b7fe0ff8cfec2],
pack [0xc4859ffddaed7bb5b57f020504080702b676028801200],
pack [0x60e7a707b81c0e0bebefbf03aeec71742c78e0d70cecc2],
pack [0x6ce73917dd8ec7ab5b53b7235404a140076fe02c809200],
pack [0x61efa6f804221010808c8d23aaccd174297800fb0cfe02],
pack [0xd005e68381c0e12a2adcf01eaac5024241080d70cecc2],
pack [0x14cc18069b6dbbbfbf7e802bee861540e05203f807cc2],
pack [0x8841e875b8dda0101503205420f040051a40e9843640],
pack [0x6700002c261418a8a04c03aecc0100067f8092084880],
pack [0x18ec05810180a00a0a22603d08c91140b6fe02c009002],
pack [0x12180b000000002121040000020202020000040000000]][x]?).getD 0) (groupPaths 6 (width 2138) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x1dfeddcfdbfb00ffffbafbf77fff7f80042a207ffff71f77efffff6ba77fb7dbffffffffefffffff0ffffffbffffffc3fffffbffffffc3cbf0037c1ffffff3ffffffff9ffffffffffffffffeffffffe14affafffdfefffbf7ffffff87efffffff0c470d7e3fffffff9ffdfffffbfffff9ffffeffe27ffeff7ffffff87efffffff0fffffbffff7ffdfffffffffe04640864087efffbfffffffffffff02300c300c3]; let hi := pack [0x42222f4adbfff00004104080000807ffbd59f80000beabafc000094511088440000000000000000400000000000001000000000000010140ffc83e000020c000000106000000000000000000000001a840010000010004000000004010000000f380128100000000600200000400000600001001c80000000000006000000000c000004000000000000000001809b009b008000000000000000000c04f004f004]; let ij := (mergePlanes (inflate 1286 1011 (minus lo hi) (lookup2 1011 15 51 5 [ pack [0x2c8c],
pack [0x209f],
pack [0x5360],
pack [0x7fff],
pack [0x6559],
pack [0x7074],
pack [0x6410],
pack [0xbef]] [ pack [0x5],
pack [0x4],
pack [0x18],
pack [0x1f],
pack [0x1f],
pack [0x13],
pack [0xf],
pack [0x0]] [ pack [0x10177fffffffffff8100fffe01fe0000860000050bf656a14086282393390a04114014402540862866e7e01fc0002807f0000a000000000020007ffe433ffaf69dfdd7eeb150f68feedbfeb7ffe7442c3e7b20bf3e1123ed3d80001efda412af6a83f14bfef6fb7800010ffb3afbdbfff2021db993b5bdbfff2021c7e0ee6],
pack [0x7ff800000000001000ff07e9be0000000ef7df6863888035e0c33c544401af0619e1008035e0c73c70101ebfc001d7aff00075fc0000000030000001bcc0effffff6f877ffffffffb7b407e8605cb8d83e7b6bbf3feedded3c80000076dba8000c10820bdda8fad00000203a70808c0023000800270208c00230009000000],
pack [0x7ffffc00015256d07f00081ffffe00000efffff96b8396800000001c3d3800002002e98000000400455ac14082080050208201fc0000000000000001b4c0ea5284f4d06681501681269006a07f4000082a516b820000000000ffffeff7dbef2ffbeff9ebdca1fa57ffffa0006080880020000111260208800200001000444],
pack [0x1010800000ada9307e00f008400000003f08209e9781e9000000001c0ec4000000001fff8000040063bd201fc20c0007f083000000000000000000000000075be6e00045cfff1ff10000040040d8ba0a3e7db5ffbc06dc000000001e817fba7f6a83f55408002400000010018fee00000000002238fee0000000000800088]] [ pack [0x7c000d84389e1],
pack [0x7802f07b80181],
pack [0x1e]])) (inflate 1286 148 (minus hi lo) [ pack [0x7e3ffa1064131fcc10810020001cfaca324c7],
pack [0x3ff807ec400340108107e49c7887f18dfde],
pack [0x223ff8206604800217e587e41c2c787b9dfde],
pack [0xddc007d811bb7cbde81a781b6383000462021],
pack [0xa3c000d8000880300000781b6094680042021],
pack [0x80000015000080308083781b608c684000021],
pack [0x5dfffd1ffdf37fcf7f7cffe49f73efb7ffbff],
pack [0xfe3fffe0ffff7fffffff87ffffef97ffbdfde]])); let yx := (inflate 1286 148 (minus hi lo) [ pack [0xffd002ef030c800287e7f8000000000000000],
pack [0xfffffffffffc000080e387fffff7ffbffffff],
pack [0x2fffd0fcfbffff7f1c783be34b87c000000],
pack [0x80e380000008004000000],
pack [0x802e00008950648c87e787e41c2387f7bdbde],
pack [0x3fffc0fcf96ff37f1c003be34780339c000],
pack [0xa3d0003f0304800c00007e441cb0783ffffff],
pack [0x7fee02ff8a5e900287e7f99be3dcffc842421]]); Veto.mk 1286 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1fffc003c,0x1c003fffc,0x1fffc003c,0x3],[0x1ffffffc4,0x3b,0x0,0x1ffffffff],[0x3fffffc0,0x3fffffc3,0x3fffffc3,0x1c000003c],[0x3b,0x1ffffffc7,0x0,0x1ffffffff],[0x1ffffffff,0x1fffffffc,0x0,0x1ffffffff],[0x3,0x0,0x1ffffffff,0x1fffffffc],[0x3c,0x1c0000000,0x1c000003f,0x3fffffc3]] [49, 67, 69, 99]) (Trim.mk 94 [[ pack [0x48444284a140fe50c3fa860],
pack [0x3e7777bf3fe1bbffffefffff],
pack [0x20888800800a400000000000],
pack [0x3effffbfffffffffffffffff],
pack [0x0]],[ pack [0x12000004004040000100000],
pack [0xa0777413001b00000000000],
pack [0x0],
pack [0xb2777417005b40000100000],
pack [0x0]]] [ pack [0x1f7fff43ee0ffe1f3e747cf9],
pack [0x1f7ffffcfffffdfffffbffff],
pack [0x1e0ccc900d8c080000200000],
pack [0x10fffbff3fa4fffffffffff],
pack [0x500003bffffffffffffffff],
pack [0x17fff77ffef6fe081283bf7],
pack [0x1e7fffdcf3dbf3985087c60c],
pack [0x1f7aeaefe83fe867efff8102],
pack [0x1d7d9dc7ac3f7f1fec367fe0],
pack [0x1f7ffffbf26bfef51ffde87f],
pack [0x1e7fff6c9fd6d7ffffdfffff],
pack [0x1a7bbbff9feadbefffefbfff],
pack [0x1f7fffffffffffffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x2af7ffffffff],
pack [0x3bffffffffff],
pack [0x2063ffffffff],
pack [0x2063ffffffff],
pack [0x2063ffffffff]]; let ends := pivots (width 46) 31 baseCode; let startsPilot := (width 46) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 6 46 startsPilot (fun x => ([ pack [0x1400000000],
pack [0x1400000000],
pack [0x400000000],
pack [0x1400000000],
pack [0x1400000000],
pack [0x1000000000],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 3 (width 46) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x6]; let hi := pack [0x0]; Veto.mk 3 [(inflate 3 2 (lo) [ pack [0x3],
pack [0x0],
pack [0x3],
pack [0x3]]),(inflate 3 2 (lo) [ pack [0x0],
pack [0x3],
pack [0x0],
pack [0x3]]),[],[]] (minus hi lo) [] []) (Trim.mk 1 [[ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [] [[],[]] [])),
(let baseCode := [ pack [0xd],
pack [0xf],
pack [0x8],
pack [0x8],
pack [0x8]]; let ends := pivots (width 4) 31 baseCode; let startsPilot := (width 4) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 3 4 startsPilot (fun x => ([ pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 3 (width 4) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x1]; let hi := pack [0x0]; Veto.mk 1 [(inflate 1 1 (lo) [ pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]]),(inflate 1 1 (lo) [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1]]),[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H3
namespace LaneCover.Pivot.Shores.H3
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 50 53) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H3

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 13421772800 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 14227079168 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 50 53) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H3.gone occ
