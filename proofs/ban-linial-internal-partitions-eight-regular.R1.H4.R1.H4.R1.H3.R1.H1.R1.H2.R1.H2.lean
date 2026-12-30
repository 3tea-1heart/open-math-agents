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
namespace LaneCover.Pivot.Shores.H4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0xae9ca75ca89574ca6b14],
pack [0xe2489209352712492158],
pack [0xe64992492fbf32592956],
pack [0x99b66db6c004cda6d6a0]]; let ends := pivots (width 80) 15 baseCode; let startsPilot := (width 80) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 80 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 80) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x50167f000083caef2]; let hi := pack [0x6dfa7e82478ef5a9e22f]; Veto.mk 79 [(inflate 79 27 (lo) [ pack [0x7eddffb],
pack [0x7edd4da],
pack [0x7fff4fe],
pack [0x0]]),(inflate 79 27 (lo) [ pack [0x122b25],
pack [0x29b7fff],
pack [0x7ffbbaf],
pack [0x0]]),(inflate 79 9 (hi &&& lo) [ pack [0x1ca],
pack [0x0],
pack [0x1ff],
pack [0x0]]),(inflate 79 9 (hi &&& lo) [ pack [0x0],
pack [0x1ff],
pack [0x1ca],
pack [0x0]])] (minus hi lo) [[0x786003f7,0x1b7680482,0x40fe695,0x0],[0x1e03f9be1d,0x0,0x0,0x0],[0x5b76a8882,0x1fffffff7d,0x1ffff80a97,0x0],[0x9bc17fd68,0x1e489019e8,0x7e402,0x0],[0x64082,0x215,0x1ffff81968,0x0],[0x1ffff81d68,0x7e482,0x1ffffffffd,0x0],[0x1b4a97f37f,0x1ffffffb7f,0x1ed9b7f7ff,0x0]] [4, 20, 22, 26, 30, 35, 42, 44, 58, 59, 66, 68, 78, 81, 82, 93, 94, 96, 105]) (Trim.mk 15 [[ pack [0x7f3f],
pack [0x0],
pack [0x7f3f],
pack [0x7f3f],
pack [0x7f3f]],[ pack [0x7fff],
pack [0x0],
pack [0x7fff],
pack [0x7fff],
pack [0x7fff]]] [] [[],[]] [])),
(let baseCode := [ pack [0xd4d3458d628d1cba2c4b1468a49568b1516358a34a71cb594e468b4e56aabaaaca72b29cd144a2192855a28a8a3510cdb608209caaa650],
pack [0xbb7b3350d55676d99a86aab3b6dca66a4cd4355596db6d34a4ab33249ce22339a5266949cce875ab367299d26743ad5526dc76db71db6c],
pack [0x925b110441043ef888220821f79c6220c44110410ffbff10840222049483332884222108c4422109a4f188862211084fbe492499249249],
pack [0xed82eefbbefb801777ddf7dc00939ddf3bbeefbee00001ef7b7ddc7b670ccccf7bdbdef6bbbddef4384e7779ddeef7a005b6db16db6c70]]; let ends := pivots (width 440) 15 baseCode; let startsPilot := (width 440) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 440 startsPilot (fun x => ([ pack [0x911],
pack [0x911],
pack [0x900],
pack [0x11],
pack [0x11],
pack [0x0],
pack [0x900],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 440) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x9b7802f9f3cfee017cf9e7ff0f1ef7bfefc7bd81997bfffeffdefbfee3d9ea77d3d9e7e9e79bfa67df]; let hi := pack [0x893bb9b0410291dcd82081401b3642058003188199014802218a310df3482854135960a16f9b1a2240]; Veto.mk 328 [(inflate 328 226 (lo) [ pack [0xb0003f00000f82c000ff0000000008002000004405076205307525],
pack [0x1f00000f8000007f000000000000000000000f000000cc000f],
pack [0x2ae01109f00884f8011047f333f0520090ca64200468f0002a030752f],
pack [0x1514eef40a777a0512efa00ccc0fadff6f359bc82b940109d50038ad0]]),(inflate 328 226 (lo) [ pack [0x2404080a0204054022a02a0000004a20001028000000000000006000],
pack [0x3fe44cc5f22662fd12ee27f0880106aa4e2113882b94f109d5003fadf],
pack [0x1514e6740a733a011267a00ccc0fa9552534994020941108550001ad1],
pack [0xb110a05888502ed10580333f0500090ca6437d46b0ef62afcc0520]]),(inflate 328 95 (hi &&& lo) [ pack [0x7ffffffffffffe00c04b0cc0],
pack [0x4200000000000],
pack [0x7fffffffffffffffffffffff],
pack [0x0]]),(inflate 328 95 (hi &&& lo) [ pack [0x5288a80401100445],
pack [0x78f13cfffffffbfeeffcc7],
pack [0x1fffffffffbde04c15b0cc5],
pack [0x7e0000000000000000000338]])] (minus hi lo) [[0x183c3,0xdadb8,0x3039,0x4],[0xff009,0x0,0x0,0x0],[0x4,0x25243,0x24245,0xdadb8],[0x5df2,0x24246,0x1000,0x0],[0x4,0x1,0xfeffa,0x0],[0xfeffa,0x1004,0xfffff,0x0],[0x80800,0xdadb8,0x48484,0x25243]] [4, 26, 30, 35, 44, 68, 82, 93]) (Trim.mk 82 [[ pack [0x3ffffffefd7f07fffffff],
pack [0x400000000000],
pack [0x3ffffffefd7f07fffffff],
pack [0x3ffffffefbff07fffffff],
pack [0x3ffffffef97f07fffffff]],[ pack [0x3ffffffffbfffffffffff],
pack [0x680000000000],
pack [0x3ffffffffffffffffffff],
pack [0x3ffffffff97ffffffffff],
pack [0x3ffffffff97ffffffffff]]] (inflate 82 3 (pack [0x680000000000]) [ pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x3],
pack [0x0],
pack [0x7]]) [[],[]] [])),
(let baseCode := [ pack [0x729f6df4d4ba7574e53ae53edbe9a974eae9ca75ca7db7d5d394eb95b6ae9ca75cadb46a5d38ba729d729b6db4d4ba7174e53ae536db69a974e2e9ca75ca6db6d5d394eb95b6d4ba7574e53ae53edbed4ba7574e53ae53edbed4ba7174e53ae536db6d4ba7174e53ae536db6bb5b7d26a1574ca6b2a75ca72eb29ac99cae994d654eb94e5d54d64ce6ae6ae6d8da4d4562574ca6b29b636936c6d27554e17aba653596ae994d65ab4e27656ad389d95ab4e27656a1a969c5a713b2b6d424d4b4e2d389d95b6a926569c4ecada969d5a713b2befa969d5a713b2befa752d38b4e27656dbab72dc76a50dca3268d49a6646a1a8ac4c8d435158924eadcb71da924,0x36e3b5b6db8ed6db6e3b5b6db8ed6daba729d72b6d5d394eb95b6ae9ca75cadb4ea5d3aba729d],
pack [0xdb7befbece76d8edbb6fb6f7df7d9cedb1db76df6defbef3b6edbedbf79db76df6dfbe673b6c76ddb7db7befbece76d8edbb6fb6f7df7d9cedb1db76df6defbef3b6edbedbf7ce76d8edbb6fb6f7df7ce76d8edbb6fb6f7df7ce76d8edbb6fb6f7df7ce76d8edbb6fb6f7df7efbb6fb5edced76bd96df6ddb739af66c99daed7b2dbedbb6e4d7b364d94d94def775f7df74ed76bd9d7bdddaf7bbb671a4e7676bb5ecd9daed7b367dbedf6e9f6fb7dba7dbedf6ed99cfb63edf6fb76db36ce7db1f6fb7dbb6b932cfb7dbedd9cfb63edf6fb76d9cfb63edf6fb76dd339f6c7dbedf6edb77d9f7df66c77d1b745c932eefb3efbecddf67df7d9b6ddf67df7d9b6,0x2fbefbf7befbefdefbefbf7befbefde76ddb7db7ef3b6edbedbf79db76df6dfbe673b6c76ddb7],
pack [0x36aadcc21004200802006d55b984200840100400daab708020080153840100400a9ce108021004010036aadcc21004200802006d55b984200840100400daab708020080153c21004200802006d55bc21004200802006d55bc21004200802006d55bc21004200802006d55b8209b72489420100800040100418020408840201000080200800102044144144421344104342010080d1084d22109a44184452100804048402010121008040284020100a10080402938420108040202a7264c21008402010153a1b24201008058420108040202a78420108040202a70708402100804054f11044104349c107241d0db26220882086c44110410d24c44110410d24,0x220821538820854e20821538820854e100401002a708020080153840100400a9ce10802100401],
pack [0xff894524bdeffbdff7fdff128a497bdff7bfeffbfe25149f7fdff7fca4fbfeffbfe5245ef7fdeffbfeff894524bdeffbdff7fdff128a497bdff7bfeffbfe25149f7fdff7fca4bdeffbdff7fdff128a4bdeffbdff7fdff128a4bdeffbdff7fdff128a4bdeffbdff7fdff128a4fdd24926867dfeff7effbfeffbc3fdfbf6fbfdfefdff7fdff79fefdfb62b62b7bde87befb87dfeff7e1ef7a13def425867b39beff7fbf6fbfdfefdbeff7fbf4fbfdfefd3eff7fbf4e17bdfef7fbfdf949c24bdeff7bfdfefca4c24d7dfeff7e97bdfef7fbfdf9497bdfef7fbfdf949e2f7bfdeff7fbf292eefbbefb8707ee12786124d5ddf77df70bbbeefbee124bbbeefbee124,0x3df7dca4f7df7293df7dca4f7df7293effbfeff949f7fdff7fca4fbfeffbfe5245ef7fdeffbfe]]; let ends := pivots (width 2354) 15 baseCode; let startsPilot := (width 2354) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2354 startsPilot (fun x => ([ pack [0xa8a81f30ba8ba07e77],
pack [0xa8a81f30ba8ba27e77],
pack [0x88881f30ba81a21e65],
pack [0x20200e30aa8a026c77],
pack [0x28281e30aa8a826c60],
pack [0x1001017],
pack [0xa8a801001001a01212],
pack [0x80800100100a204200],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 2354) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x18a2c53a10e77186de07afcee1b878cf7ffe0e7f7f83ff3efe1206e371f187bdf87f0cfaff463f9f3ffff073fbfc1ff9f7f090371b8f8c3defc3f867d7fa31fcf9ff458b8dade01ffc5cfb7fec0f17fe7cffe01ffc5cfb7fd03c5ff9f3ff3eedbffc991962000000003fbdfbea8a3380000001ddf7fbfdf8020000000880080041bc6ddccb17664ef8b8f10806018000c69006bf0018c00c2f8028034b19000d300807984034000019000d27fc00640034b0809a0d1e7df7fc0007c000003a001c0020347]; let hi := pack [0x6182ac18c108441209050211846060000000180000000c0001de1188c0c180203800304203800608800000c000000060000ef08c46060c0101c00182101c00304400000600007e00003040403f00001822007e0000304080fc000060880c002400060601c0060180700020411450c008140ba020800000220e55fe0070243921c41822300e0181107000c76306863c608403000bc073c60d0761318348600600e37a063b183df3f063c60d802f018f1834c6861a2e18008038e303c7798858ee260c60b8]; let ij := (mergePlanes (inflate 1571 749 (minus lo hi) (lookup2 749 7 187 7 [ pack [0x59],
pack [0x48],
pack [0x48],
pack [0x37],
pack [0x62],
pack [0x6f],
pack [0x3],
pack [0x10]] [ pack [0x1f],
pack [0x30],
pack [0x30],
pack [0x4f],
pack [0xc],
pack [0x7d],
pack [0x5a],
pack [0x0]] [ pack [0x120640907f77bc9aaafccd3aae7f5673c99aa2f354fd67faabf334eab9fd59cf266a8bcd53f59feff9bad57f3334deab9ef9aafe64d6f55cff942b5be933c3cf254639c808091f96b34a6b870670ef8ee1f1dc063ffe3c02d1ffffbc0d],
pack [0x2c0981600377bcefffd837d55c05d673ceefdfa0af02c00fff60df55701759cf3bbf7e82bc0b003ff9df7ff60ddf2d57012effec1b796ab802d455e3e935c3cf354639c808091f96b30a6ba706103f81e0311c0623462003d10e87bc0d],
pack [0x1513c4720cd7f7bc31005810f7fc12def7c331002003afc154016043dff04b7bdf0cc400800ebf055ff94400360443bdff0594006c090deff8295c7e23fb73dfdf6feffbdd5d5d1fbef75eef8f06112fc0e2311c0623462002d90e87bf8f]] [ pack [0x711db40fb681fb7dddde81e88980fa80c0c0c21041cc00c],
pack [0x20e20c70418e0be71313da00720704412f002110512d00c],
pack [0xe30038e3803]])) (inflate 1571 399 (minus hi lo) [ pack [0xe07e39f9e4001c00007e7f2000068000145101e3c0000018fe7fcc06f1638b9ff6f3ffffe783f10351e01fa07d0e8],
pack [0xfe001f8000000fc00000000000006000000000000000030183e73c801f1618a0009fcc401e200f1042060e00180000],
pack [0x7fffff01f8006061bc003030d8180c060307fffffffffffffffcfe7c18c37060c0261e00f0c000618030c07f5801fa07d0fa],
pack [0x0],
pack [0x1d8e76fffffffffffffffffffffffffffffffffffffd41c3a94ffffffffffffff9fffffffffffffffffffffffbffcffe7fff],
pack [0x7fffff00000000000000000000000000000000000003f4207ff00000000000000000200000000000000000084201fa07d012],
pack [0x48222000000000000000000000000000000000000001420000000038730800c1010a0000c0c4018200c100002003801c000],
pack [0xfffffffffffffffffffffffffffffffffffffc0bdf800ffffc78cf7ff3efef5ffff3f3bfe7dff3eff7bdfe05f82fed]])); let yx := (inflate 1571 399 (minus hi lo) [ pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffff018033010c0060643000001818000c008400e00180012],
pack [0x145101e3c0000000000000000000000000000000000000000000000000000],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x0],
pack [0x7fffff00000000000000000000000000000295228a23fe7cffe44a13e73c818f1658800c0f0c461e20cf11884407fa17d33a],
pack [0x1f86060e3bc303071d8783c1e0f07fffebaec01c3800cfe7c18c37e70e9a75ff3f0f3b9e1df30ee30b9fe05f82ced],
pack [0xfffffffffffffffffffffffffffffffffebaec01c3800ffff0780f3193c64e064f0300078780c3c180040e00180328],
pack [0x7fffff00000000000000000000000000000000014513fe3c7ff000038730800c1010a0000c0c4018200c104f4201fa07d012]]); Veto.mk 1571 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x240,0x3ff,0x0],[0x38c,0x0,0x0,0x0],[0x36a,0x1bf,0x0,0x240],[0x1ff,0x0,0x1bf,0x0],[0x33,0x0,0x240,0x0],[0x240,0x1bf,0x3ff,0x0],[0x1bf,0x240,0x0,0x1bf]] [44, 93]) (Trim.mk 413 [[ pack [0x1ffffffffffffffffffffffffffffbffffffffedfffffdffddbb1ffffffdfff800ffffffffffffffffffffffffffffffffffffff],
pack [0x40c000000000000000000000000000000000000000000000000000],
pack [0x1ffffffffffffffffffffffffffffbffffffffe955b5bdffddbb07fffffdfff800ffffffffffffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffffffbfffffffffffffffdffffffdffffffdfff800ffffffffffffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffffffbffffffffe955b5bdffddbb07fffffdfff800ffffffffffffffffffffffffffffffffffffff]],[ pack [0x1ffffffffffffffffffffffffffffffffffffffb55b5bfffddbb3ffffffffffbffffffffffffffffffffffffffffffffffffffff],
pack [0x12000000000040c000000000040000000000000000000000000000000000000000],
pack [0x1ffffffffffffffffffffffffffffffffffffffb55b5bfffddbb27ffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffedfffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffe955b5bfffddbb27fffffffffbffffffffffffffffffffffffffffffffffffffff]]] (inflate 413 20 (pack [0x16aa4a40002244d800000000040000000000000000000000000000000000000000]) [ pack [0xfffff],
pack [0xfffff],
pack [0xffffd],
pack [0xffffb],
pack [0xfffff],
pack [0xffe5f],
pack [0xffe5e],
pack [0x1fe],
pack [0x5fffe],
pack [0xfffff]]) [[],[]] [])),
(let baseCode := [ pack [0xa2c6b1468b146b1a2ea74b6a75555ab2b8d169d56a42aead51628a3458a348d16a8b1451a2c51a468b5daab6ad9fa575656175ad4458d1628a34a2c4b146ab14691a2ea72abaed51628a3458a348d16a8b1451a2c51a468b5abab51163458a28d28b12c51aac51a468ba9d2ee555ead4458d1628a34a2c4b146ab14691a2ea753aaa2c51468b14691a2d6acaeaea5a952613a94a552aad56258e3458e348d57b5589638d1638d2355eaac4a529494ca91247122471244a952a4491c4891c4912a54a91247122471244a955554a529292a4491c4891c4912a54a91247122471244a955554a52529aac4b1c68b1c691aad6ab12c71a2c71a46ab55554a4a529494,0x8ca2c71a46ab895a952925164a536d32aaeaeb49aa57575b4caab53118ca2c71a46ab94cb56b53366a66caa54a952ab56ad5ad4c4b54854b56a56b56a55525293533625554a2c945a9528b2516d72ecaf5ad5aa42a42945a535aa56a529ab52945b54a96a6a5ada951628a3458a348d16a552c2ca952a554af56a8b1451a2c51a468b5458a28d1628d2345aa5a5aa8b122c71469458d628d1628d6345d4e8b1451a2c51a468b52aaaad585a5b539558d169cae345a755a90aa8b1451a2c51a468b555162458e28d28b1ac51a2c51ac68ba9c2d545891638a34a2c6b1468b146b1a2ea76a54b5284a9556a654ae345a729208a694a52a55572aad545891638a34,0x55b555a99b9554e53d5d5b53b6a74c4a9894a6b4a6e94d5a9a752af5dd4a6aead4cdcab2ba9cabd77529aed52af5dd53a5353372aa9ca7abaadaaad4cdcaaa729eaeada9db53a6254c4a534a5274a4ad493a947aaea534746a66e559554e51eaba94d368947aaeb53372aa9d6d2ac4898aa74e94c68baaa7a9ae2ad252eaa6952d6a66e5553d4cdcaaa7575552af5dd6a66e5553aed55a55ebbad4cdcaaa7a99b9554e8e8a251eabad4cdcaaa74da294a3d5754babba6491d124415297533646354555a4eaeb49aa5693abada6555d5d5312952248e2448e24895312ab43150c66229458d628d1628d6345c4a411625a988c651638d2355c4a90a94928b35311,0x53154e98aa7208a15a42b248e93b52729d56258e3458e348d579554e98aa74856daaa76a4ed49d215a62a9e345a4e536a4ed49ca6d49db554eab6a76d4e9895312d56258e3458e348d579554ed4a7abaa74a6a66e555394f57],
pack [0x66579554f9554f5336a7bb5a7dddddb5ba9da9f76e759d94f32baaa7caaa7a99ab995d553e5553d4cd558e358d57ab7b2b273ce4dccab32baaa766579554d9554f5336255bb614f32baaa7caaa7a99ab995d553e5553d4cd5dbd93732accaeaa9d995e555365553d4cd896e7beecf64dccab32baaa766579554d9554f533625d2eee657554f9554f533576d6f6f65696e673d95a5d2eeb72bcaea7caea7a9dbadcaf2ba9f2ba9ea76eeefce73979c5b95e5753e5753d4ed56e5795d4f95d4f53b55b95e5753e5753d4ed5dddce72f396e5795d4f95d4f53b55b95e5753e5753d4ed5dddce5e7396e5795d4f95d4f53b55b95e5753e5753d4ed5dddcbce73979c,0xad3e5753d4eda9de9f6f69dad6f6ef3a39d94779a3ceca3bce8e6d95cad3e5753d4edd7ebd7b5bbf6b77eebd3af5eebd3af5eb7d4ed3a77ad3a77ad7a7ddef6f75bbea7df53b5a76bbd4ed69dab7ee79fde733bd3bd3a76ab6d6bd7a75b6bd3a76ad7afdbdbf6f77732baaa7caaa7a99aab6eced6ad5ab756eca7995d553e5553d4cd5ccaeaa9f2aa9ea66adddd9b995e657554eccaf2aa9f2aa9ea66d4f995d553e5553d4cd55baeeed9dddad3adda9da9d6ea76a7ddb9d67995d553e5553d4cd53732bccaeaa9d995e5553e5553d4cda9cecdccaf32baaa766579554f9554f5336a75a5cad29ce977766b56ea76a7598d566b4ab3a5dddf76cdccaf32baaa7,0x3dfdf7addfb556eb7b28df53bea77d4efa9d6f97a4ef49ce937d59ec28d6f9f9d6efdab6aadd67b0a35be7f359ec28f7ef75bbf6aadd6f651efefbd6efdaab75bd946fa9df53bea77d4eb7cbd277a4e749beacf6146b7cfceb77ed5b556eb3d851adf3f9acf61475bbf6aadf7f7bd6efaab7dfbdd6efaab7dbece3b5e9ce3dae99eb77ed55bd6efdaab7cfcf359ec28eb77ed55be7f3ceb3d851d6efdaab7addfb556f9f9e6b3d851d6efdaab7cfe79d67b0a3c7605171aad46b12745f5bbf42b47473edd94779a3cfb7651de7473b28df53b72bcaea7caea7a9db539ac95b2572a4eccaf2aa9f2aa9ea66d4e499ea76cae569f2ba9ea76d4ef4fb7b4ed6d95c,0x5f556efaab78d56979d2f8d569b9d375bb72bcaea7caea7a9dbb556efaab73a5efaab73a6eb4dce97beaadea76a6eb75a6e74dd6eb4ddf556fabea77d4efa9df53b72bcaea7caea7a9dbb556ef56f651efdeeb77ed55badeca],
pack [0x112a4a2924a292a441cb2384b1111038352212c44860881448955148251495221244aa8a4128a4a9109355585664b0607074718c322548955148112a4a2924a292a441cb82205448955148251495221244aa8a4128a4a910903030c8952255452044a928a4928a4a91072c8e0809c0c322548955148112a4a2924a292a441cb2588912aa2904a292a44240e0c0c0e12c8f470384b25888c9525548255495260a32549552095525498288918c63831c64a92aa412aa4a930d192a4aa904aa92a4c3464a92aa412aa4a930d11118c7063192a4aa904aa92a4c3464a92aa412aa4a930d11118e0c63192a4aa904aa92a4c3464a92aa412aa4a930d1111d18c63831,0x56412aa4a930fbe9bc707220e0c6545c488142a2c4c40a151712234aa56412aa4a930de6d1a2ed5b5dab68d1a34688d1a34689e7de1a6fa21a6fa21a6f1e0c706ed5bef1c6441c88231910722084841890c112d37d37c8830610c1a6f830d37c88218314d4c53524489551482514952213048e8e0c1830460c0a244aa8a4128a4a91092255452094525488491918644a912aa2902254945249452548839644aa8a4128a4a91098248881d191c25c1152212e0d4884b112182244aa8a4128a4a91090c8952255452044a928a4928a4a91072e8c322548955148112a4a2924a292a441cb84b1c25d192c440f060d4884b835624f097064b110404c322548955148,0x1171c776ad6e3b70702868e5d1cba397472e0e384b7096e9bfb183c0a860e363bb56b72dd76e0f02a1838dc783c0a8458c6ed5adc76e0e0508b8e3bb56b71db838143472e8e5d1cba397071c25b84b74dfd8c1e0543071b1ddab5b96ebb7078150c1c6e3c1e0542ed5adc76c5c63ab1271db1631ab1271db03888200c0883004095dab5b8edbb56b71db1b1c783c0a85dab5b8ed8dc71f078150bb56b71db76ad6e3b63638f078150bb56b71db1b8e3e0f02a11e0550cac4b2b2a4983ced5b295898910c8142a2c4c432050a8b89102879f78c9525548255495261f78624a892a9490225494524945254887deed5bef1a552b20955254987df4de383910634aa,0x79f3b7cf9db5625bbd3775625bdd37b838c95255482554952616e3b7471dba6ef471dba6f7096e9bbd1c76d4884b70784b74dee0f096e8e3b64d1cba397472e8e58c95255482554952616e3b7460e0508b18ddab5b8edc1c0a],
pack [0xfffdffffdffffdfffb6dc1e6d1111e1e1ffbdb44509f6a2b7ffefffeffffefffdbfff7fff7ffff7ffedefbeefbb93c3c3c381087efffbffefffefffdffffdffffdfffb6de228ab7ffefffeffffefffdbfff7fff7ffff7ffede1e1fbffefffbfffbfff7ffff7ffff7ffedb703f770787efffbffefffefffdffffdffffdfffb6d3688fffdfffdffffdfffb7878787879b70381e1e6d3688fbfeffbfeffbfeffbd3effbfeffbfeffbfef488e08421e107dff7fdff7fdff7fde9f7fdff7fdff7fdff7a7dff7fdff7fdff7fde91110843c21f7fdff7fdff7fdff7a7dff7fdff7fdff7fde91110878421f7fdff7fdff7fdff7a7dff7fdff7fdff7fde91110e08421e10,0xfbf7fdff7fde5271243c3fbc78435867f6a2bac37f3515d619fdbeff7fbf7fdff7fde180e1c3b66076cc08e1c38708e1c3870d82931c49c31c49c31c4907843c3b66149047f78fef211fde3fbcc50be6a13edce24e24fef3c318f1c49e18e24fef31e3d6e6f5b9b87ffefffeffffefffdbc707078f1e3c478515bfff7fff7ffff7ffedfffbfffbffffbfff6e0e0fdfff7ffdfffdfffbffffbffffbfff6dbfff7fff7ffff7ffede2688f0e0e0f36f11ffbdb787fef6d11427dbfff7fff7ffff7ffedfbffefffbfffbfff7ffff7ffff7ffedb707efffbffefffefffdffffdffffdfffb6de6d0f36e09b44783c787fef6de1fbb83cdbc26d11fbb87efffbffefffe,0xd09041db30db6dbc145771b6e36dc6db8db7821e6dbcdb7124d1e051577820a0ed986d9b6db781455de08241e0515742843b661b6db7828ae84820ed986db6de0a2bb8db71b6e36dc6dbc10f36de6db89268f028abbc105076cc36cdb6dbc0a2aef04120f028abbb661b6db42420fddcdb6d0a10fddcdb6de08b0dff3eb0cffbee76cc36db6ed986db6d05041e0515776cc36db6824103c0a2aeed986db6ddb30db6da0a083c0a2aeed986db6d04820781455d028aae5f7727ddffefa5b6607fefefed02a2bac37f340a8aeb0cfed45760a4fbfeffbfeffbfeffbca4fdfff7ffdfffdfffbffffbffffbfff293b66149f7fbfdfbfeffbfef2938921e1fde3eff7,0x60a6db0536dfbb92ce259fbb926e24de0fbfeffbfeffbfeffbcdb6db8db6dc4b38db6dc49bcdb712ce36db7fef6dbc1e6db893783cdb71b6da6e36dc6db8db71b6fbfeffbfeffbfeffbcdb6db87828ae850876cc36db6f0515]]; let ends := pivots (width 6855) 15 baseCode; let startsPilot := (width 6855) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 6855 startsPilot (fun x => ([ pack [0x1fdffffdfffffe34c79e7bfbefffffe79ffffff2f7ffbffffffffffffffffb7f33ebe43ffffafe63b73772ff97e27c9f27f],
pack [0x1fdffffd3cf3dfdf7fffffc698ffffffff3cfdb2f7fd3fffffffff9ffffffbf833debcbfaffbebc1f71775ef9fe3fcff3ff],
pack [0x1c73f81fb0c27fbbf6184ff7727ecf967cbede077fd980fd3ee3fb3ffdbf27f03e7fc2bfdf1ffe3b73177cf98e3bcef387],
pack [0x659fb00c3ec29ebf87d853d7f7a705be2dfcfa0f3f701f05e5af3cfedfed98f30fff881da3b3fa2472637319fe3fcff3ff],
pack [0x500207dc71ffdefb8e3ffbdf7aaa35d7aebffe073bf9e31d22b33e261fffb77336de82afedb3ea3b33757ea8023fcff000],
pack [0x181440fc0413dc0400827b808088830418201252840aa6842481006c122520800190109701600100400060171fc000003ff],
pack [0x1a9fcdfd3cf3c214479e784288d53fa69d341252840abfffadf5cc7c9604208001d41cbf8171c1c0400070578b0080721e9],
pack [0x1fca9600fbec33bbff7d86777f551cbae5d7e9120060214a2914cc1108108bfe321b44943682d462d704023003015000010],
pack [0x38e00050471c000a08775ce3871c04a0421501085214cc90408a590130280400400ae841203705a80422248925c],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 6855) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xc1feca83020000000598e000070a00000000000000036e74e3bff800000000001f8b6f8b6e7ffefd7effe0ff5df0f16df7ff3e83989000312000000000000016fbdf97bebff83fdbfe30038c0000000017200c500000000600000000057d7d7cfff02011e00000000000fd6ff1001c6800000001b8006240000000befae0062418900000000000000b7cf87fb80a018f00000000000016fff000c4800000017efafdf5c56fbbfdc56ffc0c001c6000000000c20031400000000ffdfff787f00000400000000007c80000000000000070000200000001ffff9bc7980000800000000064000100000001fff9bfc08001c6800000000000018900000001ff9bff7f,0xbfc1bfffdfe0dffefdfbfffc13bffbf81bffffd7f7ff7f06bffffd7f7ffff8277ff7f037ffffafeffefe0d7ffffafefffbffd3e837fffffffcdb83fbfffffffbffdfffff7ffbfffdff0a5d212000000000002974422181800000000000000014b00038810c0000000014b0180e00710218000000002960301c00e19feffff7ffbffff7ffbfffe0404d20000000000122452401240090048904802448d19f059582aa409f8170140033ff0014a0fe00194192a9582705a5060aca04f84815941944ff27ffdc340700000000002ebecfa7dd75ef7f0501c0800000001b8906040000000bee5e3bff800000000001fe200e1400000001baffefcfdeff5e3c1b7dff,0x7bcff7bcff9f41bff7f9f41bff7ff7b0381f81000000003f3ffef7ffbffdefff7ff7ff7ffdefef1e0dffdfefff7ffdfefffbdef06a5f61fd4bec3e33810000001bfd5f7ffffc13bffafdfffffe06dffd7effd65f68fea5f61faf8725ee4bd1dfefdfebffffc13bf7ffdfdffebfffbfbffffff04effebf7fffff81b7ff5fbff597da3fa97d87ebe1c97b92f477fbf7fafffff04efdfff7f7ffafffefeffdfe0ebfff]; let hi := pack [0x134600183018000070781f0c0006070180007000c1003184000108080040020609060100000000000000002080c020000c164070f0600000c180c000c0021040040000006002401c8e000fc001c0000d180078006000038e3800078000000000f190010840600200102100e07c3070200e030060c003000300001051fc1c3000c060c060c06001083048007843000820c07000c0021000c1800600060000000020a00104000001000723a0290000000010d1c0a0000000070000000600df07d9007000003e03381f0000000001e0ec1e0000000020000002063c1f6402600001e1ac1e000000002000000271bc030002008031e60c0600000000200600000,0x1020400000c000000200000000800000100000000800000180000004000000010000002000000010004000c000000000001242c04000000000000000000000002000520cccdf680000000168399cc7c3000c08030200f830a4503433601802008030a48a35098060cc300401006149146a1300060000000000000000000000f3f3280492649d76eddb8da7cda7f6fdb76fb7edbb7002040402040ba606a8d6360040066031a00cc06346d56a608c058d01520c100370263441b00d80023c1c001c0e038000001000000080080f87c3070380e000070c00306030000002184000108080040020183e1830000e000000000002000a180008000,0x10080100600000000600000000000e0700600000000000400000000000000000000000000010c000000000000000000000010781a00e003401c088300000006400008000000c000002000000090000010001a007001a00e000705a00b42aa0002000000000c188000020000000004000000030000008000000240000040006801c0068038001c16802d0aa8000800000000306200000800000000100000004000]; let ij := (mergePlanes (inflate 5387 2531 (minus lo hi) (lookup2 2531 15 113 5 [ pack [0x18c9],
pack [0x7e12],
pack [0x1800],
pack [0x67ff],
pack [0x734c],
pack [0x7dee],
pack [0x200e],
pack [0x211]] [ pack [0x9],
pack [0x1c],
pack [0x18],
pack [0x7],
pack [0x0],
pack [0x1b],
pack [0xf],
pack [0x0]] [ pack [0x1d2fe3ff12a5ff9005c266e1a4ae8c9fb4951002e1370e9747e784bc3a510c8801fe1d2fe3ff12a5ff9005c266e1a4ae8c9fb49511b51e1fb7a7802de0c1f0410dc2770f217002e4ae8108787f725446e13b8790b801725740843c3fb92a21555d72ac8327fcd68a81013a3ffeffe01ff80001ffac0b03ed0ed5876adad1010ffbbffc7fe0000018000003dbfe3b786defc1be00eff7dbc7fb1d87e2ff1d3fa4ca7e1f4387e24a9243f5c43e23a499dd5a29240180bea012549254150143f63452498102ad0a17e1e07493fb8a490ab1ff3c47fc11f076b0b1fd1c3ef8781dfdf9f80a070fdc7df01c07e0143ffefefffbe0e19190308872200601ffc40c3f00,0x267c267c57feebd5ca2046aa97e3f05dfa6bc51b8010973af8bbf5dde1a8960030d449a288834401fe1d5d9ba8602e1370e9747e784bc3a510c8801fe],
pack [0x180ae37d02a1000fd38dddc7a301b0bfb4a097ddc6ee3060dff78dbc42897c8c03bb180ae37d02a1000fd38dddc7a301b0bfb4a09649de7fc8378f720dc6f7fffb8dee36dce3f70301b61a78ff82825dc6f71b6e71fb8180db0d3c7fc1412c00408413fc9f0828e07cfcc00084488000422221ff80a02b00000000000008fcc02129104084a221000000007ce1c7ffbff23e41fffe083cb8009867fd0c1e23a08a41e0fc2ffed9b6dc0e1ddfc7eda003fa5b6df82f01f8f6cdb6be2fc75df874b6da0c05fd3ae87e0afdb5fc16db700e03c0047021f082a00e03e15f1f82bf7ffe02baf85fe0be3abe0ff575c060ed39e1ff1e6080100f8c0200110004403808,0x1aa91aa94854ca9214b29688482ea52752ca92752ca5b552564eae035fa7b5e935d5dba93baf4603bb180510081ddc6ee3060dff78dbc42897c8c03bb],
pack [0x4a0180299a4fa5bfe7b333da65dc29ef48a19ff3d99e0cee764e42702219264304404a0180299a4fa5bfe7b333da65dc29ef48a189b93dd1264e7d6991c0847f67b19e9499efd065dc0c84e7a0228633d8cf4a4cf7e832ee064273d011432aae28540fcdf1d0a95023eca008effe000422221ffed7b5f2d72d4b96a4a2e3ef027bffc4094a221e7fffffc7ce1c7ffbfe23e401ffe083cb8001867e0009c01a23a3a010047e0000000100000038006241a000006404204000000401020000134000040020d000080307003a000000550040220820000180f401c0600200c1c01a02400018d0000441c068800008100400c000088821108731041000e66022c80,0x4efd4efd20fe6bca1e92d2a528e9f49cf86bcb4ea4b4023afd39f024adac02c934d40185a22432304405e0cc27bff3d99e0cee764e427022192643044],
pack [0x18101c0c0ca2fa0021b000d9a00180413440f024d806c200c09b725b890f1374ba1918101c0c0ca2fa0021b000d9a00180413440f1fc0d827e83609fa0d819fff9b026c6606c0920018be4b7049103c4d813633036049000c5f25b824881e0004188b3fcbf02fdeafdfdf015c000008ae555d9ff92a4ab12812a40952559fdc570000015ca55d800000001811a38004010c21bff00c5c0437198e77d800f01a00a3bf11e037800000c304000e18000141a000038070608400000401040000034000004020d000c8f203003a08000001e04c00080300094000e1c640023c80e01a22800190d0400400e068000008011c60a1f1ee190308ffe2006000e440c2d00,0x3902b9029801002621482a92d8900a7005002780520a008000e0001401a000144ad20053c454ba3a1919496a90224d806c200c09b725b890f1374ba19]] [ pack [0xda354354000006000a816d296975],
pack [0x1823823fff801e0000000296945],
pack [0x1a05400840402]])) (inflate 5387 918 (minus hi lo) (lookup2 918 15 97 17 [ pack [0x7ae6],
pack [0x376d],
pack [0x683a],
pack [0x0],
pack [0x3440],
pack [0x8bf],
pack [0x4840],
pack [0x37bf]] [ pack [0x3165],
pack [0x12d81],
pack [0xdffd],
pack [0x0],
pack [0x176d4],
pack [0x1751e],
pack [0x16504],
pack [0x8ae3]] [ pack [0x1001bc0048c4001247692000248ed2470008421181c802e64f3000ff43fe5fc1ff20ad11c021020080404a03812902f6ffc9ffffc0007ff3dff3fc381f83f818c2218fc7dc61807e00210df7e701807ffffffff8e5ffffe7f8f33ffc7f87bffffe67fe3dcea23ffc80f903d27ff903df8fe598],
pack [0x118e25ad01d1bb40ce7c7b76819cf8f35d7f0e9701d83ce67f34a1ff53ff9ff7ff03500e129ce1284a4000017ed6f3c6ffd1e0f07a24c1261073200010028000018a0a07b0003c5031cc59a5207819e63c7e73c79fefba25800017f07e071efdf802e3e679e3ffffc7ff8fe198078fe0701e64],
pack [0x1001bc0024c0900946e83920128dd077145802007e48011800c000c040c62048632085118000000000400a01002802ae39c40e0741d05d2a374021c0f01fc0e30d467f3fe18633f80fca3de7246607fe000000009fe38a3f8fccfff1fe1f3e3c199fe00201c1c303471e8cf3e7ff8cf18ffe04],
pack [0x100027db6cc096dbb988192db7ffd0731459c61dc1c86300000003c053c66049e308200000210a0280e00a43802902fefffc00007bddc13a704ce0001003c00000000f07d000007800000fe720000066000000008400022780001000000100000002e0000080030080f903c0180103c0000400]] [ pack [0x7ff501c97fede102ae00bc00],
pack [0x14003c7fd402de10008e097ff],
pack [0x18004fe3ebfd261c00f009401],
pack [0x138270000002480c017f74401],
pack [0x800000000000000000000]]))); let yx := (inflate 5387 918 (minus hi lo) (lookup2 918 7 189 14 [ pack [0x2d],
pack [0x8],
pack [0x7f],
pack [0x0],
pack [0x60],
pack [0x3e],
pack [0x65],
pack [0x18]] [ pack [0x1b8b],
pack [0x201d],
pack [0x146b],
pack [0x2b94],
pack [0x3d2c],
pack [0xd86],
pack [0xc04],
pack [0x327b]] [ pack [0x100027db6cc496dbb989192db77312331459fe1dc7c8631e48f003ff53fe7fc9ff1c7aee4639cfe3f8f8c473e311c2defffdf1f8c00de3fbf8fffc381f80f818c22183c7dc61801e00210df1e3018067fff1ff38e59e6fc1f033170c618799e39e62fe3dcebe3cfca80130122679101f80059b],
pack [0x100027db6cc496dbb989192db77312371459fe1df9c86300000003c053c66049e13cffffc639cfe3f8f8ce73e339c2fefffc1f0fc00dfffbffccc3c7ec7cc7e73cdc733bd39e4f99fe16ecc83c9e7e3e000e00c7e46196198fccf8f39e78661c619f01fc3e8000009001400c418160007fe47b],
pack [0x100027db6cc496dbb989192db773123314583a000600001e48f000ff403e1fc01e145aee4618c5e17858c4316310c2c00001f1f8c00063e398f300000c03c000018a0f03f0003c7831cc5ec6207819a6000e00c7fe411627800010c018000410600201fe3fdde3c3efffbfe198079fe0761e7f]] [ pack [0x1c003a0006a0006eaffc00000010101fffffffffffef0100],
pack [0x36ec376d2b76d28af00000000000007eddba0000000fe0f],
pack [0x91028928a89288b000000000000000000041801db0fff0],
pack [0xc00034000375000000000000000000020100010010f]])); Veto.mk 5387 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x0,0x3f,0x0],[0x38,0x0,0x0,0x0],[0x2d,0x3f,0x0,0x0],[0x3f,0x0,0x3f,0x0],[0x7,0x0,0x0,0x0],[0x0,0x3f,0x3f,0x0],[0x0,0x3f,0x0,0x3f]] [44]) (let caps := (lookup2 1932 3 220 10 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x1e9],
pack [0x155],
pack [0x4c],
pack [0x1bf],
pack [0x0],
pack [0x23c],
pack [0x100],
pack [0x20c],
pack [0x3bc],
pack [0x200]] [ pack [0x796967ff834050117b0cd03fffe90d0cd77d7dddd30297d7dddd3029264c9064d26064d267fffdfe88248932ff8000100020017c3ff80601017771ffc010180bbb8effcaa187e43edcdd5783c738e6ecddbbb37ff8600883aa8fe300840fff600880989803102303fc500288b2410bff600080ffff020a00500088362600c000c0ac82851ffff408400400001697ff0000007ffc000003ffc000557fe0000000003fc000015fff8400445fff810800800008fff00000000007ffe100111574efffc00080000fff00200000ffe00000017fff000401037ff80100811bff00000013ffc0201008dffe00000047fff42800880],
pack [0x27474000f3cc73195203c005500f8f8ed37170aa820017170aa8200078f1e38f07838f078be9e001bcf4bd32007b0c7018e0010000078f27010802003c703c8840107c2bf9e7ca3d0f0e002c0a4149000c40030006681880145013e1c600007c18a004ff07d0638002590289cd0ebc007c18a00001524b02590288013fc1f418e0006f0080000418c88c2244007800180003800040002c0038002000000dc0000780210091e0000c22c5e000031911912200000001b8000078000308b178820002b61886000000a1208000003f0038010001f2cc330300c50904810400e6013010062230180820012100845000c4691188a]] [ pack [0x7a000004404407fc6a00109aa023ffc735128ae8a97fffc2800089],
pack [0xc00000000005de7800060000000000030061860],
pack [0xfbc00001a000000000060000000000000000000],
pack [0x5000018000000000000000000000000]]); let marked := pack [0x80380c0c0000000000000c0003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000c0000000000000000000060000000000000000000000c00000000]; Trim.mk 1932 [caps.take 5,caps.drop 5] (inflate 1932 1245 (pack [0x86969800ffffbfee84f32fc00016f2f3298382222cfd78382222cfd6f9f3ef9f2f9f9f2f9be9e201f7db76cd007fffefffdffe83c007fdfefe888e003feff7f444717c3dde785bc52322a87c38c7191322444c8007dff77c55701ffffbf000bfff7f67effdfffcfc03efff774dbefc00bfff7f0001fffdffefff77c9fbff7fff3f537f7ae0000bffffffffffe97800ffffff8003fffffc003fffaa801fffffffffc03fffffe0007fffffe0007ffffffffff7000ffffffffff8001ffffffa8b10003fff7ffff000ffdfffff003ffffffe8001fffbfefc8007feff7ee400ffffffec003fdfeff72001fffffff8000bf7ff7ff]) [ pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffff7fffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffffffffffffd],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffff9ffffffffffffffffffe7ffffffffffffff3ffffffebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fa7fffefff3a77ffffffffffffffff0ffffffffffeffffffffffffffffffffffffffffff9be9e7fffffef7ff0ff0ffffff47ffdfffff7ffffffbbf7fffffbb0f087fffffffffffffffffffffffffff21e7fffffffffffe1fffd98fffb54fff8fe923ffc883fffec1fffc887ffffffffffffa48fff910fffe442efffffecc7fffed52ffffffffffffffeffffffeffffffffffffff7ffffec1fffd442],
pack [0x1afffdffffee7cfffffffffffffffe1fffffffffffbffffffffffffffffffffe6fffa7fffffff9ffffff7efe1f8bffffffffffffffffffffffffffffefffffffbffffffffffffffffffffffffffffbfffdffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffe1e3fe1e3c210c430e2187f7ffffffbfbffdbff6fdffffffba7ffeffe9fffffcffe5210ffffecfe357ff7fd7f9fe56ffcf39fcbff67f0b087f9fe5ff7f67fecfe3bff3de7f2a2017affb3facff821fecff8fdaff4fffee1f23a4ff87ff6ff1facff857fd9fd9ff024fc8f48ff0fd67fc27fffffffffffeff72fffeffbbfdfcfe6fbf5f5cfffbfef77f9f9e7fffbfd1ffcfdda],
pack [0x1ddfe3fdfeffdfcf7bb61e3b61e3c210c430e2187f57fffffbfbefdbbf6b5fefdbda77bf6f69d7fcff4edbd35a7dff7ff7eff1fbefc7efbfb03f0fef7fbfffff7ffc7efbefdf7ff7fff7ec0fc3fbdfffffff94fd4ff78fffbfffffbfffffffbfdfffe7f7fffeff7ef4ff7effca7ea7ef1ffffff9fffffa7fbf7fbff7f3ffffdfaffffffffffffffffffffffffffffffffffffffffffbf9fefa7d7f7d],
pack [0x1ff8e38dc6ddfb810a366ffb66ffc3ffc430e2187f56ef7effffffffffffffffffff7ffffffdf78c994ed9d3ff7dff5fbfeff0386ec0e1bb900708e177bdfbff7fec0e1babdf5ff7bf7fe401c2385d7fbfff9cddcf74effbfffffffffffffffffffffff7fffeff6ebcf74eefce6ee6e9dffffffffffffe7ba777bffffffffffffffff7ffffffd7beff7fffffffb38ddc76988e8edffbddeebe677775],
pack [0x77fffffffffffffffedf7c6df7c6f7bfedb7f6d80f894a9542698b662d6a018b4b5d862d2d76feb7770b7edeff6fbffffdbffffffffff7ffffffffffffffffffffffff7ffffffffffffdfffffffffdfffffdedfef7effffefffffc6ddbb9b77bffffffffffffffffef7efffef6ff6fdffffffffffffff7bf7fffb7dfefff862d36ef936d9b76df7fbff0c5a5b7fffffffffffffbfffffffff76ffff],
pack [0x1bba555aadbfbfffffdbfdfdbfdfffffbfffdffff72e4a54ae95566d59bdff566e6ffd59b9bffaa122bf6ffffffff55badffab6edbfffffefffffffffd4add6feffffffff4aaada95badffffffffffffff9fffffffffffdf55bb77ffffff56ef7fffffffffd5addbffffffffffffffffffdffffffffffffffffdd4aaad5bbfffffffd4adb56ed2aab55dfffffff95b6addfffffffa56b75bffffffff],
pack [0x17792cb65b7f7ff6b5b7fbfb7fbfbdef7befbdf7effdbdfbfd6fbdfef7fffebdfdfffaf7f7ffffffffffffbffffff2b75bff96ddb79b76dff6dbbb76bca5badfdf79b76dea595b94b75bfdb6eeddaffdffe56b6eb5bb77fecb76ef6b76ef2ddfff6dddbb77cb5bb7eb5bb77ab5b75b76effb5b76b76ef5addbbff2595cb77ab575bbf25b72ddc96572bb56aeaef4b6e5bbab3737792d6eb7e59babbf],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1932 20 (marked) [ pack [0x5500],
pack [0xfaaff],
pack [0xf003c],
pack [0xff00]]),(inflate 1932 20 (marked) [ pack [0xfff3c],
pack [0xff00],
pack [0xfffff],
pack [0x0]])] (inflate 1932 20 (marked) [ pack [0xf0000],
pack [0xf00ff],
pack [0xc03c],
pack [0x3000],
pack [0x0],
pack [0x0],
pack [0xfc3],
pack [0xf003f],
pack [0xffc0],
pack [0xaa00],
pack [0x5500]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def first : Batch := (let rows := strip 689 42 (pack [0x4000043000000108400b08400b044890000000000000000000000200020009000080280280000200000000004800000000011000004000000000001000000000000400000800000100000000000400000040000001]) [pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x1fff],
pack [0x3ffffffe000],
pack [0x3ffffffe000],
pack [0x3ffffffffff],
pack [0x1fff],
pack [0x3ffffffffff],
pack [0x3ff003ffff8],
pack [0x3c0f83fff07],
pack [0x3fffc00006],
pack [0x3fffc01ff8],
pack [0x3c000000001],
pack [0x6],
pack [0x7c000f9],
pack [0xc7001ce7],
pack [0x3804c00098],
pack [0x3b6b2bf8200],
pack [0x36d697e7b77],
pack [0x94008],
pack [0x4a000],
pack [0x2c73823f54c],
pack [0x1dbdfdfefb3],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffe000],
pack [0x1fff],
pack [0x3ffffffe000],
pack [0x3ffffffffff],
pack [0x3ffffc01fff],
pack [0x3fffff01fff],
pack [0xfe000],
pack [0x1fff],
pack [0x3ffffffe000],
pack [0x3ffffffffff],
pack [0x3ffffffffff],
pack [0x3ffffffffff]]; compactArchive 11 689 [rows[0]?.getD 0,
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
rows[15]?.getD 0,
0,
0,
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
pack [0x3fc50007600000000000000000000000000000000000000000000000000000000007fffffffff080000000000000000000000000000003fff807fffffffffffffffff3ffffff3fffffff],
pack [0x3fc500000003b000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffe000fffffe000000000000000000000000000000000000000000000],
pack [0x1fc3ffff20f80000007f82107f821f0387ffffffffffffffff80000017fffff06ffe07f07e07ffff1fffffff0002000000000084ffffe0000000001c00000001fff800000078000000000000000000000000000000000],
pack [0x1c3ffffcdf8780000f80716f80716cfc78ffffffffffc000007fffff0ffffe0fdf81ff0e71e7fffeffffffc0fffffffc000000ffffffffffffff001bffffffffffffffffff7ffffffffffffffffffffffffffffffffff],
pack [0x7fffc000000000000000000f000000003fffe07fffc0e7ff80000000000000000000000000000000000000000000000010000000ffc000000000000000000000000000000000000000000000000000000],
pack [0xffff0000000018000030000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000],
pack [0x13fc0003ffff80003ffc03affc03a3c489c00000fff83fff17fffe2ff80061ce307df0ef8fd80000c0000000fffd8003ffffc073000004000000ffc0000000000007ffc000878000000ffe000000000000000c0000000],
pack [0xfffffffff667fffff7b6faf7b6fa020403fffffffffffffffffffffe7ff403180020811803ffffdfff0003ffff98003ffffbfe3000003ffe0000037ffff80000000000000007ffe000001ffff8000fff80003ffc0000],
pack [0x19fffff0849cd0849cdfdfbf0000000007c000ef8001dff800bffffffffffffff80003200fffff00067ffc00007f1cfffffc001fff002fff007fffffffffffffff8001fff00000007fffc007fffc003ffff],
0,
pack [0x300000001c00700000000000000000000000000000000000000000],
pack [0x903c0420007e0f00c60700c60700a12243ce1e0e0463808807c10001670f9300c00148000060040180c0128f0804013c0082800f00043801c00fc00c0f87c003000e03e00007e03f01e01c004700438070043e03f806],
pack [0x81238208078508e0a53800a53800892243a991c98252784004309000d4cf409ca0400004100000000000034000000033f043400cf8050000000e3800000000000000000000071f18f0df1bf026f8237c6f8231f307c5],
pack [0x493040080000000000000000000000000000001c0710423818f08e23818008f4f120070407003800004380403800e001c01c007000000000a00878047002804700000000],
pack [0x3b804101c000849b0840cd0840cd004898000000270004e04009c08802a00840041000808003822a200700004550700004200cc000e140e007000380702007001c0038038f0000a00900000000000000000000080027],
pack [0x89fbf8080037ffd0000780000782800000524a510014201a22403443ff0000302288158438070001e00f9f830000f838301f000c0188010008000000c1600c003000300600018008418038710c31c618c3fcd84c61a],
pack [0x3230a84bb8e254631b30631b30549122001ff00f0031e51183ca218010021011042412095b698118f6cc2623076cca6210200336d236cdb6f9b52b6301b6bbdaedb4db56ecd6c66f0662668833fc180331c0603190],
pack [0x1ffc96ffffee8d12ffff6fffff6ffaa4c9f72fff2ffbcaffef95ffdff8ff1fffffffffffffff6dffff7ada01dfffada255ffc1ffaada8edbf6d656ed6dafd6d56b55b6ab6ad52a57552b5f55dfdae8ad7dae8ab5ead69],
pack [0x1ffc4dfffffff3fffffffcfffffcf57fffdffe25ff9ffdf3ffefe7ffff97efdef7fffffeffeadbf7eef5b7ff3dffdb7dcbdfffff55b7fdb7adbd2dffdb5fadbed6fb6dd6dfbb96bebbf6becbbfb5df5afb5df56bd5aff],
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
rows[34]?.getD 0,
0,
0,
0,
0,
rows[35]?.getD 0,
rows[36]?.getD 0,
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
0,
rows[38]?.getD 0,
0,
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
pack [0x1ffffffffffffffffffffffffffffffffff00000000000000000000018001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffe7ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
0,
0,
0,
pack [0x223ff8010d57f002086db5086db5a96ad8efe00ff87bff0df7fe1bec780fdbdff73ceddedbfff83bfcffe30ff077fe3fff070deffff9fff9ffcffffffff7ffdfff7ffbffef77ffdffeffdfff87ff8fff7ff8fffffff8],
pack [0x998007a8c2a80ffde71248e71248000003001ff0070000e00001c00187f000000000000000000700020018f00f00018000f0f00000040000000000000000000000000000000000200100200078007000800700000007],
0,
0,
0,
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff63fffffbefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7ffffffffffff3ffffff3fffffff9f],
pack [0x998007a8c2a80ffde71248e71248000000001ff0070000e00001c00187f9c0000000000000000700020018f00f00018000f0f00000040000000000000000000000000000000002a001002000780c700080c700000067],
pack [0x1667ff8573d57f00218edb718edb7ffffffffe00ff8ffff1ffffe3ffe780fffffffbefffffffff8fffdffe70ff0fffe7fff0f0ffffffbffffffffffffffffffffffffffffffffffdffeffdfff87ff8fff7ff8fffffff8],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1667ff8573d57f00218edb718edb7ffffffffe00ff8ffff1ffffe3ffe78063ce7ffbeffe7fe7ff8fffdffe70ff0fffe7fff0f0ffffffbfffffffffffffffffffffffffffffffffd5ffeffdfff87f38fff7f38ffffff98],
pack [0x1667ff8573d57f00218edb718edb7ffffffffe00ff8ffff1ffffe3ffe780ffffffffffffffffff8fffdffe70ff0fffe7fff0f0ffffffbffffffffffffffffffffffffffffffffffdffeffdfff87ff8fff7ff8fffffff8],
pack [0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x1667ff8573d57f00218edb718edb7ffffffffe00ff8ffff1ffffe3ffe780ffffffffffffffffff8fffdffe70ff0fffe7fff0f0ffffffbffffffffffffffffffffffffffffffffffdffeffdfff87ff8fff7ff8fffffff8],
pack [0x1667ff8573d57f00218edb718edb7ffffffffe00ff8ffff1ffffe3ffff80ffffffffffffffffff8fffdffe70ff0fffe7fff0f0ffffffbffffffffffffffffffffffffffffffffffdffeffdfff87ff8fff7ff8fffffff8],
pack [0x1667ff8573d57f00218edb718edb7ffffffffe00ff8ffff1ffffe3ffe78063ce7ffffffe7fe7ff8fffdffe70ff0fffe7fff0f0ffffffbfffffffffffffffffffffffffffffffffd5ffeffdfff87f38fff7f38ffffff98],
pack [0x3fffc00007fffc0000000000000000000fffffff83fff007ffe0007ff0000000000000007fffc1ffffffffff87fffffffbf00ffffe3ffffffffc3ffffffffffffffffff007fffffffffffffffff3ffffff3fffffff],
pack [0x4100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
0,
0,
pack [0x223ff8010d57f002086db5086db5a96ad7efe00ff87bff0df7fe1bedf80fdbdff73ceddedbfff83bfcffe30ff077fe3fff070deffff9fff9ffcffffffff7ffdfff7ffbffef77ffdffeffdfff87ff8fff7ff8fffffff8],
pack [0xbbbfffa9cfffffffef7ffdef7ffda96ad3efffffff7bffedf7ffdbedffffdbdff73ceddedbffff3bfefffbffff77ffbffff7fdeffffdfff9ffcffffffff7ffdfff7ffbffef77ffffffffffffffffffffffffffffffff],
pack [0xbbbfffa9cfffffffef7ffdef7ffda96ad3efffffff7bffedf7ffdbedffffdbdff73ceddedbffff3bfefffbffff77ffbffff7fdeffffdfff9ffcffffffff7ffdfff7ffbffef77ffffffffffffffffffffffffffffffff],
pack [0xbbbfffa9cfffffffef7ffdef7ffda96ad3efffffff7bffedf7ffdbedffffdbdff73ceddedbffff3bfefffbffff77ffbffff7fdeffffdfff9ffcffffffff7ffdfff7ffbffef77ffffffffffffffffffffffffffffffff],
pack [0xbbbfffa9cfffffffef7ffdef7ffda96ad3efffffff7bffedf7ffdbedffffdbdff73ceddedbffff3bfefffbffff77ffbffff7fdeffffdfff9ffcffffffff7ffdfff7ffbffef77ffffffffffffffffffffffffffffffff],
pack [0x1444000563000000010800210800256952c10000000840012080024120000242008c31221240000c401000400008800400008021000020006003000000008002000800400108800000000000000000000000000000000],
rows[42]?.getD 0,
rows[43]?.getD 0,
rows[44]?.getD 0,
0,
rows[45]?.getD 0,
rows[46]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 first [] 7 (launchWindow 53 55) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def through : List Wave := [(let baseCode := [ pack [0x2d8040da16d2da2ee42a0d22f5ad22541a6916e7c489c51a22db215b4921510c90ad96cb717616c2d96cb55394e3954e394e556c484a4512da5e7624541cb1178a3445b65d38e53955a8c4b717616d2090d96aa729c72a9c729caad890948a25b42da5b45dc8541a45e34840a830422de7c489c51a22db215b4921510c90ada5b4b7ccbbe65ddb9537accfb4b696c5b16ba729d72a9d729cbad8d1455628d2345dc451f3b52aa8e5a8fb4b5d394eb954eb94e5d6c68a2ab14691a2ef99776e54deb33ef32ee6695379667d3e734a9bf9667da5d738a2a717696ba729d72a9d729cbad8d1455628d2345db1147711477a5546d1f4ed4aaa396a3f12279667c489,0x444954914949bad0c14283076d2d9a25949dc451d85b220886c02075a34450a4682d969c8a149c2fda0a5462a0bb45d82ac8440880ac890220b300c4c550a020c7692acc6508c1ad22121b300c4c550a020c7ad2dc96ba729d72a9d729cbaf7295a71cbbccbc6b323bb72a6f599f65db8ed3b57f8edb696f4b711476969da955472d47e28d117d96d2de65ddb9537accfbccbb16d2dc451da5b88a3bd8b3de546c7d8a94f65b2dc5d96cb616c2d54e538e5538e53955a0002000036979d8915072c45e28d116d8b62d90e2ecb616c2d85b0b601037114768bb45dd160d45dc10685e7c489b1e8f65d38e53955a080371765aa9ca71caa71ca72ab4000400006c,0x2c274ce299d338a674c866c85d5d4d11429343b6e25a93b48243ad391429385fb85546585d338a674e51a45149649c4e2f72ab1c5312b8e23444954914949bad0c14283076d2d9a25949dc451d85b220886c02075a34450a4682dd69c8a149c2fdc2aa32c2f5a52aeb4688a148d05bad0c142830775b555b6ac5b6a67dd2ecd652cc9ed625a5ee1764a2164476202c27ad2354688a69691a45dd6a0d0c14d2d06476e6418d8aa950498f5a52aeb4688a148d05bad391429385ee55718e2ac4b71a48ac46889b2a52453293b8d02a2889aa40a53b6e9766b29664f6b12d2f70bb2a42c93b101613cc831b1552a0931d338a674e51a45149649c4e2f0d42478e23,0x220acc6508c1b300c4c550a020c7712a93dc4aa4fadaaadb562db533e5a52bd69c8a149c2fad29575a34450a4682d9a64a144c31ed977951b1f7951b1f68bb820d0bb820d0bd6d1a2354532a68d12ecb69c4ec5654d38afcfdc52352d913b086c90bdd160d45e3509171a848f1c4e44954a52a4f725b4b71147616c2d8040db04c7ef4c14393077b0b2cf6094620e1a848f1c4e44954a52a4f8c4247725b88a3b4b616c0206c2db04c7ad0c14283077b0b2cf6094620ecb65b2de977a5de97b71da76aef1db6c5b16f62cf68bb85dc2ef997d68d114291a0b65a72285270bf3e4aca226ad9294fdc68151444d520529db792ed625a5ed625a5ee176202c27620,0x5b0baba9a228526876cb33e63504e36936e9765b65b4b65b45b0bad29575a34450a4682dd6860a14183bcf6599f31a826e97aba9a228526877cfd9667b369b47ad338a676a091b0baba9a228526876d944c3b482436175a72285270bea4f0e41161cc315450431da4121bca8d8fba2c1a8bce2b131d4a888b1dd2ecb7a5b4b65b242236175a52aeb4688a148d05bad0c142830779e62285371cd5551364bb25dc5dab16da99f6165a52bd694aec2eb42baba9a228526876f2a363ee08342ed17ada713b159534e2bf9f987a3ecf9c56263a9511163bca8d8fba5eaea688a149a1df3f311429b67acb9cfda2ac890220b300c4c550a020c7691090d690486c890,0xb52cec6dcdb679edc451bb94e771772eb72b6c8a3971146ee539dc5d8bad4ada165d1623515ba2c46a2b6c8a3b564b4bb6a4848735b5455a454d516ee2a74b762ee8b06a2ae9c8d4ac822924828652411577153a5bb179762e9b54a535d160d455d391a9592476491054a4923aee2a74b762f2ec5db6554b56d9e7b4964ca57729cee2ed8b77235d86dcd345ae228d7b459bdca73b8bb175a4556c8a396b62cb57729cee2ee228d7b459bdca73b8bb62cde8d775b736d9572eb68aac97712a93dc96d2dc451d85b0b601032d295eb4a55969c8a149c2faba9a2285268773c3a37b0b1539862a8a0863b0b7951b1f69048730c551410c7690486c5ba5db2da2d8,0x90a461696cc368d331b6e8b06a2dd391a95945dac28c2a522b1ac29574bb72c457b8aa5d4b762bb6451dab25a5db52424392d986d1a6636f7153a5bb177d96de77b59d2f68adbcb3addcd53198d8d92deb572e5dcb711477b459bbd163b45dba37b94e77176d9e7b4964ca57729cee2ed2ae8b11a8add160d455d391a95d6d51569153545bb8a9d2dd8bb64b2d15a7a666ddcd53198d8d92deb572e5dcb714ad22435c451ded166ef458ed17568dee539dc5db228e5ad8b2d5dca73b8bb4aba2c46a2b7458351574e46a575b5455a454d516ee2a74b762ee228d7b459bdca73b8bcb96cb796d2ca2ed28563634a55ad6dd3daa3ca8d4c9ae5b92dc8a3b65b72d,0xbdd160d4569a375722ee8b152ea5bac5774583515a68dd5c8bba2c54ba96eb15dd160d456dc4b527a68dd5d68a29a3b6e25a93d346eaeb4514d1dba2c1a8ad45768abb014dba2c1a8af6a5161554ba8b5d615ae8b06a2b7257b90a8945aa5b9512ee56f7458a9752dd62bb053dd162a5d4b758afba2c54ba96eb15d9a25949bdd162a5d4b758aed5a2c2ea56d9a25949bdd162a5d4b758aed5a2c2ea56f7458a9752dd62bb344b2937ba2c54ba96eb15da945819429b344b2937ba2c54ba96eb15da945819429da354bb656ec57725b914772dace97b4890ddca73b8bb16e2ec871761560102b8a28dba2c46a2b6dc5db02b46dc96e2e5a34c95a32bd854b461,0x5f71539da2ef28b1b0b4bee2a73b45d589d2dcbbaaf755ec55915b22b695b456d15bb57b76c6d235554cf558da335edc76db4f5a68e38a3445cad2678f69b69edee2a73b45d2771539da2fb06da6f28b1b4ba5ee2a73b45f72db4eaeb4514d1dd5d68a29a3b4d1babad14534769a37575a28a68ed346eaeb4514d1da68dbcbb6d6ecbed95130db4acb4e955fbfcc9aad33de62f7bad6306a94cd318b96e345b9fcfbceb0b473463476d18baac6d19af95b456d346eae45dd162a5d4b758aee8b06a2b4d1bab9177458a9752dd62bba2c1a8adb896a4f4d1babad1453476dc4b527a68dd5d68a29a3b74583515a8aef35f712db74583515ed5a2c2ba97557baca,0x769b76737b8a9ced1779458dcfa],
pack [0xbf3aeef15fbbf6bfa73b5f3ee70d3a76bb69f4ffd6efd75bbbde69decd39db1d9daf5fafd5fd5fabf5fafc4932412724126491c46a5ac71af77bdf3e76bff9f7aeb777bd7c904992470ac6bd5fd5f9f5def5f89264824e4824c92388d4b58e35e2bf77ed7f4e76be7dce1a74ed76d3e9ffd6efd75bbbde69decd39db1d9daf57eafd7afebd7f3eeeaf7bbbeafd5fb7edf89264824e4824c9238a9da6f2ba9ea76f7effdef9f3b5ffcfbeafc4932412724126491c54ed3795d4f53b7af5fcfbbabdeeefaebf974eeaf5ddddeb7a7757eddddf57ad6ed76dfbd5f89264824e4824c9238a9da6f2ba9ea76f0ebbbdfbffd39daf9f77be7ced7ff3ef5bbfbfffd6ef,0x76a49c5d3534b182b9aa4aea7abf53d35b6f3aeef57e3b5cf79d777b2a766ad54f35acb7cd5ab7b7b3cd65533cded7f2bbbade9bb6bacfa6bab6dfa9ab93235babc6bbbade9bb6ba9d35ab6dfa9ab93235babdabf35f89264824e4824c923adf5b7df7debaffddebfe7ddd5ef777d7c1241906556bb7d5faafcebbbddef7cf9daffe7debadddff5fabf5d7f3eeeaf7bbbebafedfabf3aeef57efdffeadeff5bafbdfaef7fd7ebf57f5fafd5fabf124c9049c9049924711a96b1c6bddef7cf9daffe7debadddef2fcbf3aeefafd5fabf57eafcebbbdfbffdafed7f5df5f7df5bafbdffd6effffffd7c904992470ac6bd5fd7e2499209392093248e2352d638d7a,0x9ad5b9bb57ee6ed5fb955fa579c849d9aad2793dbd376de7d77b596f9ab56f6f6f6e556f6ee6ed5fbad53e69ab2eb75bb7df76b76aedbbaaa76a49c5d3534b182b9aa4aea7abf53d35b6f3aeef57e3b5cf79d777b2a766ad54f35acb7cd5ab7b7b7b72ab7b7b56b6f654ecd5aa9e6b182b9aa4aea7b469b3d96b05992f2bbbade9bb6ba9d35ab95ddd6f4ddb5d4e9ad5daaa654ecd459553a698c12a2b9a8a095aa0edbf53572646b757b56b6f654ecd5aa9e6b596f9ab56f6fbeece5bb4bb67762e9554ed5092b174ca693182a4a6d5120a9a90795ddd6f4ddb5d4e9ad5caeeb3e9aeaea74d6adb7ea6ae4c8d6eaee6ed5fbad53e69ab2eb75bb73b395fbaaa,0x6babbade9bb6b6dfa9ab93235babda8e69f6a39a7dab6ddecf5d3ce9eb56b7acb7cd5ab7b7dab5b7b2a766ad54f35b6ded65dbeafb5fd6ebef7d6ebef7dafeb75f7beb75f7bed553aa766b6daa9f36d6ab75be6edb56fb7b7b7f5596aaf5eeffbbaff5df5f7deece5767672be755bea49c7cd9a7cd7eafcebbbd5fabf3aeef2aeb75a6b9ab5aea76eab7edd6555d67672be755bea49c7cd9a73a395fcd7e75ddeafd5f9d777abf2aeb7182b9aa4aea76eab7edd6555d7afd7ebf5dfd77f5df8248320caad76fb7edfab7bfdafe5772bb975deca9d9ab553cd6b2df356adedd6ae969b544cba6a518c152536a89054d483c6bba9d35aba9d35ab95dd4e9ad5d4e,0x7eaf39093b355a4f275dddede56bc62567a5fd7ed7eafd7ed7eafdab5b7b2a766ad54f358c15cd52575377aeeef6f2b5fa5f39093b355a4f277bebbbbef6da7daee6ed5fc15cdeaf39093b355a4f27b7afbde7d77bd5eb2df356adedddb7ff1aaf7dbeae596beaf3ebbdeb75f7bebbebefbdbfeaeae5cad7eaf4bfafcd7eafd7e3573bd5fb56b6f654ecd5aa9e6b182b9aa4aea6ef2b4e9d7774973cfd2fe97f57f67ae9e74fd5eb56b7ad5adfabd6ab739093b355a4f27add7defadd7defb5f5aadd6f9bb6d5bedf77f7bfffbfb7fd5d5cb95afd5eb75f7be97ce424ecd5693c9def95a74ebdff5ef7bf2bbacfa6bab6dfa9ab93235babd4e9ad5cfaef7acfa,0xe2b9dbeabf0d774f7efff6fb6eafbdbce6afc35dd3dfbffdbedbabef6f39abf15cf5df77df7ebbeefbefc2499e0d2b393c1a5672673474732d6d1f3fab925bf3e7aefafbefa49df3be355a8e24ea8b1aadfd5c92df9f3df3e6f34795ff5df5f7df493be77c6ab51ac49d16355bfab925bf3e7be7cde7472bfc35dd33a2ba9dedf6dd5f786e6cdafb7aabde77fbf7ffd5ef7fb7db757dede7355fc35dd33a35a9dedf6dd5f7bf7ffd5ef7fb7db757de1b9b36bedeaaf79dfdbce6abfa5fda8e69f35fabf3aeef57eafcebbb5ab5bf6ad6dacb7cd5ab7b739093b355a4f26dffdd76ea99fb7d5cb2d7d5eafd6ebef7cfaef76fab965afabcfaef797e97f6bf6bf5,0xcad8bdbad575dded5fdfaefafbef493be77a76af64f64e996def64fbb8dfffe7df6aed6e5aa3ede124cf06959c9e0d2b3935aaebbbdabfbfd5c92df9f3d35cf36feb5ef7defce76afb2abdf54aef759adaeeddb493dfbffd5ef7f66ed75befffff6fb6eafbc35dd33a2ba9dedf6dd5f7bbfaefbbefbf5df5f7df493be779cd1d1ccb5b47cfeae496fcf9e9ae7bdf9cdd5fb2abdf54aef759adaeeddb493cdbfad7bdf7efff57bdfd9bb5d6fbffffdbedbabef0d774ce8d6a77b7db757deefebbeefbefd77d7df7d24ef9de73474732d6d1f3fab925bf3e7bf7ffd5ef7fb7db757dd7afafd5fabd3b574e9d7bdd3eeb7fd9efb3dfeffb57f97e4bf2499e17e2b9,0xd75df5f7de9397379bdaefb6b72d537dbd77d7df7a4e5cde6f6bbedadcb54df6f5df5f7dfb6a2cd3a4e59c84cd29393db51669d272ce4266949c9ebbebefbf7dfcabbe55dfebbebefbedb5df765adc9a29bb6baefafbefc97769ced9a6b2d519f37adeed77db5b96a9bedeb7bb5df6d6e5aa6fb76bbedadcb54df6f5351534bb5df6d6e5aa6fb7b6bbe9dbb5f5351534bb5df6d6e5aa6fb7b6bbe9dbb5ed77db5b96a9bedea6a2a6976bbedadcb54df6f6d77d3b76bea6a2a6976bbedadcb54df6f6d77d3b76bf6f77f6fd547dbc97e4933cbf5af7beb5ef7b7db757de5fabf9d777d5fcebbbeff7ffebbeefbefffddffbbffff25fabeb45d656c5edf57d68ba,0xfedfedbadf7bfdfffffffdbfdb75bec8328bf6fedbfdb7fb7f6dfedbfddfef7fbdf9267922569ea76d6d75cad3ba764924da7b5b4f6baeb777dad8dbaedfab7dddbfdb75beeeedfedbadf76faadfbfdfffffffdbfdb75beedf55bce4266949c99c84cd2939349cb39099a527269396721334a4e4d272ce4266949c9a4e5eafedeefbdfb7bbef7eefd6b776fd6aebd6ddb7b75f5b3182ad5b56dc957d24ea76bffbbbbabffbbbbabffeffabae569dd3bb5ed7fd272e6f37b5df6d6e5aa6fb7aefafbef49cb9bcded77db5b96a9bedebbebefbf6d459a749cb39099a52727b6a2cd3a4e59c84cd29393d77d7df7efbf9577cabbfd77d7df7db6bbeecb5b9345376,0x6dfabbed76ff6dd6fbdfeffffff],
pack [0x410a24d02304606294c1b4678d64c9835b233e5ab12aaac4cb8e438d34a61bba39c02011031022040201336edb6d8db6dbb6632b091a8ac460c044898312233555899700b6db66d98d02911031020414240266ddb6db1b6db76cc65612351589a04608c0c5298368cf1ac99306b6467c5ab12aaac4cb8e438d34a61bba39c40881118188c0c08242d18998811022088266ddb6db1b6db76cc652608895521498454b3602244c189119881336edb6d8db6dbb6632930444aa90a4c2230302090b4626626060a9242d2c4ce80a4921642c4cc40c08304502110266ddb6db1b6db76cc6526088955214984c4289152cd14a60da338089130624466ac4b4c4dab12,0x9800822a02105c6512095421a2042482282410a244084c1512085120149882129142c04110424081049181144508c0c6062108360c62220d8660aa0202060a060112062108360c62486c660aa0202060a0601000410266ddb6db1b6db76cc40402100108981908609810485a313300b6fb66db884105102481042891830112260c488cd556264c022044c0c08242d1899898188220410a24408a9668a966c490d8cd5719b0080440c0201102204cdbb6db636db6ed98cac246a2b11830112260c488cd556265c0100410a26011022044088104289152cd1818c0c4441b0cc490d8ce5ab12e379b00b6db66d98d02911030099b76db6c6db6ddb3195848d45622,0x3633200804480201120412040e369262096488d00821048105098082208481020208110104802011210a488020924020810404010041521449800822a02105c6512095421a2042482282410a244084c1512085120149882129142c0411042408101040880820100140293104252285c6512095421a01040d0080a204146062108360c62486c6630310841b06312436330094929310ac24a4686e35515121596a861f415404040c140c020100140293104252285808220848102080848082105a41150a89302a10c8a82420dc6b434302b16d060fa30310841b0631243633181888836198921b1982a8080818281804802011210a48802092402081a010112144,0xd8662108360c60aa0202060a06010000004000001008206804051020b01000c0411042408100800a0149882129142800804100802303124363312436331818921b198921b19804a4949885612523436024120882c2481828105511062830844a2100c4441b0cc80404b4020234280800821000810408810428910220410a2408a1184112084421a0a080408411043402023428080082100081a11011040821448811020851220408a11c6512095421a0a0804084110420100804583160c5836df6cdb710820a208822a59b1818c0c6063303805262084a450b010441090206109090c0ac124182ee35a1a18158b68307d12062486c662486c663031243633124,0x881c6d24c412c911a240441404071801a001008808810088088100800a0149882129142e328904aa10d01120220a0202001c6d24c412c911b0944808e6f6c8c7480201131144881c6d24c412c911a020a0881050910301044109020441192ac4b2810081040804082848921b198888361982a808081828180400201040881008585491020100140293104252285c6512095421a02959124a42080081000800440c02028810510301000c040022060201c6d24c412c911a2486c662486c66303809048220b092060b12c10e6b9b0550101030503008921b1980071b493104b2446c254ac8925cda2611944062220d8660aa0202060a06011243633020a122220,0x9a0782c284c4513c54b360d24ca311070a1131144f152cd8349328c441c2844d03c44436c3388886d867300009840908f3081211f85898940cb623182a9218a0622220d866248db19d589655493300ac4bc15490c50310a0634589829c4441b0cc491b633ab12caca92601589782a9218a062140c68b8905331144fa6b1853c1a499462601e08030502868a0e2a59b156b37069265188838582331144fa6b8853c1a4994622a59b156b370692651898078200c140a1a2831070b046001000000410220410a24408810428980800402002c04110424081c6d24c412c911a064c4a0a0a21020102081008811243633020a1204020410201020a120080044044044,0x211041c06184d89830e2220d864491b633c8802092093206042090221092488ce0aa10818a060980004c2048479840908f80c309b13061c15490c50313103c2258114231a1e862098280f9f2542138a86220493ff152cd156b370444650c49e6e0d24ca3131144fa6b1853c1a4994623062221b619c4441b0cc491b633e162625032d88c60aa48628189881e343d08c138280f9f2542138a86220493ff089604508c54b3455acdc11119431339b8349328c4c4513e9ae214f069265188c188886d86711106c331246d8cf85898940cb623182a9218a0622a59b156b3706926518a14201102206440193246086408c326a24d44931b263600800400009809a07,0xc4441b0cf240b1389822210840c500c111106c33c902c4e260888421031403044441b0ce0000000c902e369101240d0000000648171b4880920688883619f0cd19868cc3488883619c18c4430c21038a807062220d867000a0a530a28c0c522342243411108420628060890d0444210818a0182088842103140304240020050444210818a0182318883b873c240020050444210818a0182318883b873c1110842062806084800400a08884210314030463110770e784800400a08884210314030463110770e78663060cc140c10008000100408a118114230692651880220608513103042898ab59b88886d86724c4c9899cdc00220700860108820c40e010c,0xb415493286224963795d682a92650c76cc604418885110a20c44288851838d0e343ef9a7d92b254983b54ea5645c91f7df6c88ed911d555899377d4afc1b0a0cb82a92650c65c154932862090282249637d6eb82a92650c41205071b48809206e369101240d9205c6d2202481b240b8da4404903648171b48809206c9028008082a08a020a8228c1e024303610912306d624862ddc6b468c3b5ada18ff548859588d89d9588d89dccb737d752b22e496e8c0e6481627130444210818a01822220d867920589c4c1110842062806088883619c00000019205c6d2202481a0000000c902e369101240d11106c33e19a330d1986911106c3383188861842071500e,0x41b0a020a0aa499431124b1bcae],
pack [0x46c194c820041021ef780f13cdbf7ef06df8b50fddcfdf7772810083cf7bc00784402010810821040201fffdffffdffffdfffb7dce77df7400f1bf7ef06df89fbeeee500fffff7ffedc7dd0810823b839403fffbffffbffffbfff6fb9cefbee99040082043def01e279b7efde0dbf16b0fddcfdf7772810083cf7bc007844208410e408720477db10e66484108200803fffbffffbffffbfff6ffbcf3feffbfef4280878dfbf7836fc4841fffdffffdffffdfffb7fde79ff7fdff7a1c811df6c43999219023dfdb10f33270fdfed88bf332420f1fde1bf9d083fffbffffbffffbfff6ffbcf3feffbfef4db0650a0210f7bc0789e37efde0dbf13f772f330fddc,0xefcf6ff7efef7e6fefc5bf9de1047f64f6d46c194208f783ca360cbc7feff16ffcfbf1fefe2dfe7b473ef8aff3e82041021ef701e321ddc0712851fdfde1d5f1fd0d021ef701e321b60312851fdfde1d5f1fde304683fffbffffbffffbfff6fb9cefbee8640e179108efb621ccc900ffdff7fded86d90826411b065003c6fdfbc1b7e27efbbb9402104320477db10e66486408021046c194208501085010436c0626f9ce1008042040201082107fff7ffff7ffff7ffedf739df7dd003c6fdfbc1b7e27efbbb94411046c19201082104208411b0650a02104082043bb80e2436c06250fddc9824100fffff7ffedc7dd08100fffeffffeffffefffdbee73befba1,0x189c3f788f0fde23c3a223a0f3effbfc5bfe6f1f64eda8ee0e5e3fdfc5bfcf68cf78afcf70fde23c3fff7f3d7fdfeff7bfbb8fef1b67c3ffefcf6ff7efef7e6fefc5bf9de1047f64f6d46c194208f783ca360cbc7feff16ffcfbf1fefe2dfe7b467bc57e7bc6f19f8ffdfe2dff9f7e6fefc5bf9dfc6f0c71f7d19f3cc1021ef701e321b603120810f7b80f190db0189e37feffdfec2dbff1f3f36fefefd85b7f1dbd0a3fbfbc3abe3fbc6f19f8ffdfe2dff9f7e3fdfc5bfcf7f771b7f786d8f87fbf7ffdfb1ed3fdf9fde7e6dfdfdfb0db7f1ede0810f7b80f190db0189040877701c486d80c4a147f7f78757c7f70fde23c3fff7f3d7fdfeff7bc3ee23c3ff,0x7121ef701e32851fdfde1d5f1fd1f37dec7cdf7be378638fbe8cf9e7c6f19f1fefe2dfe7be378cfc7feff16ffcfbc7f7e3afe7f60810db01890db018904086d80c486d80c4f1bff7feff616dff8f9f8dfeff7f42dbfc79eb428eee1578e88221ec143bb80e270fb88f87dc4787ff7cf6fefbf7b1a08411b0650821046c194741cbe6fefc5bf9de8117e513b8af3b87dc4787ff7cf6fefbf7bc3ee231a08d832841082360ca104741cbe6fefc5bf9de8117e513b8af3a01008042010804201ffbfeffbdb0db2008021404104082041020c80f1ffbfc5bff3efc7fbf8b7f9ef9b7f7f7ec36dfc7b7f36fefefd86dbf8f6f0d021b603121b603120810db01890db,0x841e7dff7f8b7fcdffbbad038be79b89e3830086084100860841e378cfc7feff16ffcfbf37f7e2dfcefebfddd681c5f2383e7dff7f8b7fcdee4ff77590bb7e2df0fde2336832841e7dff7f8b7fcde3dc1e68ee0e5083c7fbf8b7f9efb6b47f7728a27f78ebe7f47707286d80c4877701c4a147f7f78757c7f4706011a0841008ee0e5083c6f19f8ffdfe2dff9f7e6fefc5bf9dfd7fefdfae84f63f791c18e0c2047df467cf3083c6f19f1bc661078d19e7dff7f8b7fcde1b603121b60312081e37fbfdfd0b6ff1e6c9bcd90641428fefef0eaf8fe86d80c48e0f9f7fdfe2dff37b93ff7efd720df9ce4c3021ddc0712851fdfde1d5f1fd0db01891dc1ca1ddc,0x9906a00564da0cb42808280d8158d0078d1936832d0a020a0360563401e3464c8343bb80388877700711379769bbc4e6d37789cdbc6fefefc2dbf8ca146d855f1a1ddc07121b600c47eee4fbffddf1f77250a36c2af8d95f1b86fe63043bb80e2436c0188fddc9f77ffbe3eee4a146d855f1b2be370cfec6136832dc4de462501b02b1a6c1b171140c5670c02140410a0081406c0ac6803c6e3136832dc4cf462501b02b1a140410a0081406c0ac69b06c5c4503159c3010078dc623831f37dec6821046c194208411b065e378cf8de33f1fefe2dfe7be7dff7f8b7fcdfad1b2e8117f944fef1d7cfe8410db01891dc1ca89fde3af9fd1dc1ca208e0c3043042,0xf16ff3cf1befa036f8e21ddc071436c0188fef3dffdffdfe17bdffdddfe93b7e22851ef7855f1e9bcbb4dde27369bbc4e6de37df406df1c50a36c2af8d268344108e8399000709d10c54460a7fbdea353dddbb6b6d0a0210a00818bba0ae34890280d8158d36832dc4de462501b02b1a0021ddc01c443bb80e2436c0188f1bfbfbf0b6fe32851b6157c69341a000e17220c54460a7fbdea353dddbb6b6d10423a0e64280842802062ee82b8d1240a03605634da0cb7133d189406c0ac68008777007110eee03890db00623c6fefefc2dbf8ca146d855f1a140410a0081406c0ac6b97201082107f79efdfa0f7bf777927794ef2edc1db82208f0479769a09906,0xe43bb80e23ff6ec964a1ddcf7bc2afe3d0eee0388ffdbb259287773def0abf8f43bb80e223fcdfbdffdbf3effe5ff6f1fe6fdeffedf9f7ff2ffb7877701c44e2304018200c877701c45073bb8f3def0557f0f21ddc07111e0e87bde7df7c2aff8fa101d0eee7bde157f1e840743bb9ef7855fc7a87773def0abf8f47fe6fef743bb9ef7855fc7a0e7770070847fe6fef743bb9ef7855fc7a0e7770070850eee7bde157f1e8ffcdfdee87773def0abf8f41ceee00e108ffcdfdee87773def0abf8f41ceee00e108100e28022be3d1e08f2ed104741cc8e8399406c0ac6882102360c90811b06485004087770071124b249649204782103c7fbf8b7f9e42078ff7,0xd0a360571a1b01814301a146c0ae37fef6040086030c0600430186030008002000fddcefbfdfbfef6d89b7fbf67ebbefbf7e5befcb7fbeeee6de7a4550015ca2a146c0ae35150a360571a84c5721b01810180a146c0ae35098ae79f7ff2ffb7f3effe5ff6fffb7e7dffcbfedfff6fcfbff97fdbffedf9f7ff2ffb7ffdb8c18f741e663dd079980078db830f9b7efdeb60dbf1b6fe6dfbf7ad836fc6dbffef74365765743657657215c857dbfdfb3f4db82027fedd92c943bb9ef7855fc7a1ddc0711ffb764b250eee7bde157f1e877701c447f9bf7bffb7e7dffcbfede3fcdfbdffdbf3effe5ff6f0eee03889c460803040190eee0388a0e7771e7bde0aafe1,0x50015f3ae851b02b8d0d80c0a18]]; let ends := pivots (width 18539) 15 baseCode; let startsPilot := (width 18539) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 18539 startsPilot (fun x => ([ pack [0x1ffdffffffffff7fcd5bf30ef7ffffffadfffffffffffffffffffffffffffffffffffffffffaffffffffffffff5f2ffa3f345dffff9bddbbedeffde3dfeff6ffffffbffb5f7fef7fdfffeffff9dbfdffbdefdfdeebf7a],
pack [0x1ffdfffffffff37ffae7fff94bf30a96ff3ffdfffcf7fffff1ffffe3bfffffffcf9c77fbfbffedf55e7ff3fffddafd3fffcffff3e7fc7e76b3b5fddcfff87fb87ff8fff7fdebef7fffdfefffe5dbfdffbdefdffeeff7a],
pack [0x16fc3fbdff005f0ff39c0df39c0df5eddbc39e1f1fb9c7773fabefffe98f06cff3edf96ffff8ffbfe7d3fe537f5f8fe0bff7d2ff0fffbc3fe1ffc1fbdf0b86ffcfff3fc37ffbc17e8fedefbff9cbf9f7bcef9f1ee0778],
pack [0x17edc7577f002f71b5ac0ef5ac0ef76ddbc566e367dadd7bffb8f67ff2b30bf635ffb7ff9edd120bb1aa4d8f8297f2ddc2fbef0c387fa7cd5e5a3dff24f7fb47a907d33ca2d42e0f78f20e60fd907dc83907dce0cf83a],
pack [0xf800ff8c007ffdbffffdbff7eddbd0fb6c7bff50001f82003f58972c007ffff80584183f8aa1c05e10f71507e0bf70104c2f0fa40fe07fc03b07ebf47fe17783b23fd0412a001fe7ff785bb9ff9deb9c0000262],
pack [0x80120ea80ff80364e73f00e73f00812243801008007608081c401030754fd398f8e3c904127c0d1186e81bf5082781f45897f10d07043f01f803dc4f81c0b801a00740dc0052e75ff6000000400c400000c43fe6fd58],
pack [0xd55ffefe7fff37fce73f00e73f00812243ffdb580676bdfe1ddbfc3a77cffffcf8e3ffa7be7c8f55e5ff27378cafd27e5cff2b3d0f67bf2bfa52c04fb1c0f905ed87ccfc82faa79f7a060cf8c83cc3fa5ac033ea7d60],
pack [0x1bb8d80018007d5a818e4f718e4f716ddbfe02daff0fbeacce77599c5c68fd087e71c68465076d67ee3db3ec8dcff93f581eedffdc92dd9b5edf7cc96dc7e49656d92dfa4a3faa11fbef89101558c000004cc0e00c262],
pack [0x17fd6d057f00726d32a400a2a400afffffc9fc25d01025733068e660a7004000306180040402927cdfb52decaf5d52d5cafbaae3f7895fe5ad28ad3692f7f96fb5afcb74b5eac5282016acebec8134dab0434deacf212],
pack [0x920000000c00051a4f551a4f5e92240603da2fe89a8c0e17181c40eb02c60000016a1ac5370a21824d088280a6d23424090c2b6da24c5252d01b24f07b69a926d23db7546f4554194134715a34e505a34ed42bd1a],
pack [0x30000080000080000020000000000000400000801800000000124a1020200000000000000000000000000000000008000000002400000000000000000080000000000000000000000000000000000]][x]?).getD 0) (groupPaths 8 (width 18539) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xffffffffffffffffffffff9840ffffffffe00710000003ffc183801fb7ff7fff6fc3e002000fffffffffffffffffffffffffffffffff99001041e008200053021fffc000e200000005ffc183801ffffffffffffffefffffffffc3e040e001000ffffffffffffffff8003c000000fff060e007edffdfffdbf0e6004003c0024000a6043ffffffff4000f00000005ffc183801fffffffffefffffffffc3c820c800800fffffffffffffffffffffffc100f0000003fffe044fff8000fffefffffffff87fc43801200000005effe04f7cd8000ffffffffffffb5fffffaffc3ffaf7fdee3fc0811e0000000bfffc089fff0001fffffffffff7ffffffffc3824148241,0xffffffffffffffffffffbffbbff9bedfe7ffffffff0f7e6fcebffff7fc3b81e1dffddffffffc3e1fffcf879ffffffe1fbffffffe1ffbf7ffffffffffefffffff0fbffffffc3b81f0efffbaffffdff0fdfffffff0fefffdffffffeffdffffffd7fafffffdffffffffffe0fdfffffffffff83f4000efffbaffffdff0fbffffffc37c2fffff3e1f3fffffffdffc1fdfffffffffff83ffe7fcffffffffffffffe8001dffddffffffc77ffde7ffffff87efffffff87fefdfffffffffffbffffffc3efffffff0ee0785f7f5febffff0000fdff9fffff80006bff10e081000000016ff02ca007fefffdfffff800200029810fffffffffbffffffffe1e006000ffffffff,0xffffffc30a8b008001fffffffffff80003bddff7e7ff7ffdd7fffeff87dfffffff0f8ae1005b1f7fbdffbff7e26bffafdfff7f7fdf3ffffffff87ffffffffffefffffffffff0749200003ffffbbf57fffffffe1f17fe00e92dc19bfffc0003fffffffffff7fe700001cbfffbfff7fffff5fff7affffff70fbffeebffff7fc3dfffff87ffffffffffffffffffffefffffffffff07efffffffffff076fc00f81fffffcfffbefffbcffffffb0dffffffffffefbfbffffffe1f63eb81619fff79ffffff61f7ffdbffffffffffdf7f7ffffffc3ec7cb80d82afffff8001000066043fffffffffffffffbffffffc3efffffff0fdfffffffffff83ff7ffffffffffe0fd,0xf3c1afc005500b0fffc007bc38e986fdfbc6f7ac0011211204c893018a2e2113f73f609ffcc480002b1ec9ffcc180002b1ec9fbfffffffffffc2409ffff73fffed8fffffdffcd06bf001541ffffffffc58055f7ff7f57a065f800aa05540a377e71ffffffffc58055ef7fff57a055f800aa05540a3bbe713ffd813fec70013f34da028e0187ffe0003eeef27ffb027fd8e000487ffe0027e69b4051c07ddde3dfff37ffffffffff7ffdf7ffdf7ffffff87efffffffff0fa8563e001ffffffffc007ff2ff7bbffcffffffffe1f1a080adebfff7ffddff7ffdd7fffeff87dfffffff0f8b020ffeaffffffffc3e3f1f9fff80fdffd5ffffe7ffffffff0f7efffffb,0x77fffffffffffbfff8000fff03fffcb5bff003ff00f6dff801ff807b6ffc00ffc1bff003ff01fefdff801ff83fffff3fdfbff003ff07fffffbff003ff01fefdff801ff83fffff3fdfbff003ff07fffffffe0ff028b89fffff800003017143017142d81fffffe00000002031dffffffe18c77ffffff875ffffffd87ffffffffee1fffffffff87fffde0000000000bf003e00902bfffed7fffdd7ffffff61d7e002a817f84bff8e5dffd4fae7ffffffffe1bc580d929ffd6c000000afff412ffa5800fffffffffffffffd8ffffffffcf06bf001540bfc5a77ff56ebafffffffff87e897ff160364a7ff5b0000002bffd04bfe96003fffffffffffffff63fffffff,0x6e3fc12fc0fb0ffea97e06d87ff4cbf01ec3800086fffffdbffffffffffff7e036ffffffeff87dbffc0006ff810f7021e1c710037b840f5c7c22fc0df0117e03f82e37dffd92fc07f05c3f9c5ffffff0fe4ffffff8f4942f1bfffffc79260f93fffffe3d250bc6ffffff1e4982fdffbf7fefdf5ffff7f7ffffffffffe1ffdfffffffffff87ff0206e673373399ed3da7b81c08001b3fffdb460dff801ff83ffff6d1837fe007fe0fffffffe9285e37fffff8ffffe9285e37fffff8fffffceffffffffffff7fff0001ffe07fffeda306ffc00ffc1ffffb68c1bff003ff07fffffff4942f1bfffffc7ffff4942f1bfffffc7ffffe]; let hi := pack [0x46030000000019880800000000007c40004000800090001a0c007000000000000000000000000000000000660025961ec000002c70000031e3018000000200007c400000000000000000000000000001c001d0600300000000000000006620100000000001f10001000200024001883001c3d80000058e0000000000871806000000200007c40000000000000000000000034003506003000000000000000000000002888000040000000038000401800000000000001003b06001800000021000030830700000000000000042000005000000008021000286200000300040000070000803000000000000000000000007800b1000,0x40044006412008000000000001001000000801847e1e200220000007c1200010484000000100000000000004080000000000000000004000000001047e0f1000450000200f00000000000100020000001002000000280500000000000000001c0000000000000000ffff1000450000200f00000000108250000041208000000020038000000000000000001803000000000000001fffe200220000007800001000000040000000000001020000000000000000001000000000411f87a080a0140000ffff03006000007fff9400e306306000000090005350000000000000041f000016260000000000000000000041a8100300000000,0x10c560015ffe000000000007fffc42200818000000200001006000000000007400c024e080420040080c8000000000000000400000000000000000000000000000000a0b4dffffc0000440200000000000e8018016d012640003fffc00000000000c018ffffe3400040008000008000000000000c04001140000803c0000006000000000000000000000000000000000a0000000000000a0103ff07c00000200000000000000004c200000000001040000000004098147e9e4000000000009800000400000000002080000000008130347f27d50000060fc00001898000000000000000040000003c10000000f00000000000000000000000000000002,0x404503ffaaff4f0003ff8014516510204010852ef4e9ae9bb266c8214508eac08c09f60033b7fff0021160033e7fff00211604000000000001da3600008c000101000002001011407feabe000000003a77aa080080a8579a07ff55faabf5c88106000000003a77aa108000a857aa07ff55faabf5c44106c0027ec0138ffec0cb25fd61fe78001ffc13919d8004fd80271fffb78001ffd81964bfac3827233c2000c80000000000000000000000000006000000000000054a9c1ffe000000003ff800d0084400100000000000e047f421000080022000000200001006000000000007025f000400000000001c08060000702002a000008000000000081000000,0x80000000000040007fff000f8000142400ffc00ff092007fe007f849003ff003e400ffc00fa0102007fe007c000004020400ffc00f800000400ffc00fa0102007fe007c000004020400ffc00f800000001f00f11426000007ffffcfe8ebcfe8ebd27e000001dfefeff5bce00000000c738000000030800000021000000000114000000000000002155dafb7e8700ffc1e760100001200002280000009e281ffd57c807b40071a2002b0508000000000043a7f26d600293efffff4000bed005a7ff0000000000000000100000000101140ffeabe403a58800a914100000000000176800e9fc9b5800a4f7ffffd0002fb40169ffc000000000000000040000000,0x118022503f04f0015281f127800b140fa13c0007190000024000000000000000c8000000100002000000190060100c020000000484601023821503f20f0a81fc07d1c820022d03e80fa3c041a000000100b0000000000050640000000000302c0000000000141900000000000d0200408010208000000000000000000000000000000000000060091188c88c4602c0580701800024c0000001f2007fe007c00000007c801ff801f00000000000a0c800000000000000a0c800000000000210000000000008000fffe001f00000000f9003ff003e00000003e400ffc00f800000000005064000000000000005064000000000001]; let ij := (mergePlanes (inflate 12187 8493 (minus lo hi) (lookup2 8493 15 707 12 [ pack [0x7d9],
pack [0x277e],
pack [0x0],
pack [0x7fff],
pack [0x4ab4],
pack [0x7fa8],
pack [0x2aa8],
pack [0x157]] [ pack [0x7ea],
pack [0xeb6],
pack [0x606],
pack [0x9f9],
pack [0xcc0],
pack [0xfdf],
pack [0x2b],
pack [0x0]] [ pack [0xf860218c03ef5ffefe40b008fe016e94a0a081325059fe4f00003fa9d500007ffffffffffbbfdc4047c0b692810c50cff7c003fbfe003fffffffffeaa1fd57fc1fc0a3da7bf93c00003fe03a069a13adef0000f42ff7c543fbff7eefefdfe040000207d0128a8401100b8a00103dc8271a9444008220c1845b025d100020bfca3fbc111511ffffffff7fffaf400f6e500248601104007e05449491220924444fffffffb904bf3d88801044183047602ba007b3008872801242003f02a24a489104922227ffffffdf9efff001817e7b3171bfc71b3e71b7edff4daa43000740747f7fef9f89117b191a3674933befd3f6879bfe79a4000007ffffff1e20ffc59c,0x7e7f7dbe6fc0000aba6dbbbedb7adb72b4211400001e9ded3d2784041ffffe0141686e58c1771d1effff6afffef0001003fffffc0003fefffc0003ffffffffffffffeaeaa17feacffb00000117bc116200012007ff950abe44277b6dfbddbf7e544002000100040800215200a2a4eaaa4a0411419f9d7c430018a28a043c1ffea07feff7fdfff550feab6b6f6fbf6db7b92941410364a0b8dffff000095ffff0000fffffffa74220077f006fca2b473bfdcb56ffffffffffefaffefc808f816d250218a19fef8007f7fc007ffffffff0c043180577bfffdabfffbd250218a19ffffe01417f41d00003f81400007ffffffffffff94505021322859fffff7bfffe,0x20801fe3c8002821000010202368e825ed40fa743e49f74664444fef218801ffe3e41003fc7900050420000200f8e730091861446000faa40c060000800000200035ffefcbffbf580083000830001822001840000000c12f18c1ba8d8002000002000050578dfc1d46c200018000434c270010001420000434627018400100002f046fe1022f800fffffff7ffffffffffb6dbbbedb7f6ffa00004dcf4ec1b8bd88091fc003f3dff02ee0f00fbfff5aaff7ae4a043143244ba6dbbbedb7ab40db6effffffc088011fc003f3c331f5e7f77cffe0000000acb88b80f1607ffffab37fbd7250218a191a42ff38005f2fb3ffd5eedc02220147f000f8cf0c6587fabe,0x634468b1e2c688d1b872007fdfffffffed3661b6303f7fffffffb4d986d8c079b589b588ac9e615adbb7bb6db6eba5285081b64a01dd5615616e052ca9077ff13a5708107fe3562e0220fffff69b30db1bffffda6cc36c6f69e03fbbfeef2d5d2ebfaefb2b6ffc4e95c2041ff8d58b80883ffffda6cc36c6fffff69b30db1bda780feeffbbcb574bafebbecadafaffffbe056aebe2d6aeabdbbb5ea2d6ae0081035ea056ae001102af6eed7a8b5ab802040d7a815ab800440086aba9f77eedddd83ffe3e77ffff7ff6ffffeffed98c424c20801fe3cc421837838508630082fffbe7ffbe766310930840f49f766d8d1cddabe04ef8463322227f7918400fff1f,0x11ad82080c7811058f0627bf6c0b3f6c0b0bf2403110001c9fd4a002057cdc5c1ae2a25031a1],
pack [0x6fda91fb5514a11b453d07f32b7a044a505041a9283dfe4d0000212bd5000077e6dffe3fc442e53f987d0449408a28efe680022710002587e670e850118a1367b0a7100000293400003964b3b6da24533124c416216fd54bf449d3be9277aa57d49848044f2a910952400480005e9d28c225e3f4f0a3bf15560abee45041379280fee202201057fef9ffefdaa9400af1fa781ce2020004f5644a489104922ee0408960c2a14042747e8e1077e220c11454a004e798550fc18100027810252448824915502044b06021fff526128894e8f99ce7802013b76ceb4d95ab9e7fae717fffefc1126204a48009017b7bffd2f50f19cc7002000007fffc48911092215a,0xf3fbeb73fbc0000ebaedbbbedb7bdb73b42384000010000001269effd106c5fe7e67ffdbe77f5d510794f339dc2fb49f6bf8840400021180040002470f0fcd270d4450501164504204efb4f4e8c7efffbfccbe849f952fc4d4b126d7efbafaff733fdcbfcc9e81f74f795001f6200401250208a03fd58000000000000007b8403ef8355f86ac2808c502d6bebefd5b5f6894a0a08152506bbffff0000ffffff0000efcdbf378fd1f3839920748605f3bbdca65df9b7ff8ff14508f4a7f30fa0892811451dfcd00044e20004b0fcce1dfb523f6a46441e53cce770892811451d106c5fe7e7f4990000214e2000048e1e1f9a4e1a4a282811a9143d10794f37bdc,0x5fffe004116eeef5da53fffd372821a4ad4002f40270003886ee40001ffe417fe7ebfffc00822ddddebb4a7fff010b33fbfffffff7fffffffffffffcbfffff2ffffffffffffffffffffffffff81818220019402000ffffef1fc1ba8d9002060002007ffff78dfc1d46c20201803fffcc27ff9003fff7fffffc6273fffff9007fd4ffd7e54bd135291ac910f8951f59a32cb6eefb6deb530000005dc8003f7cdf47ce8e6491db0167cfe0f80c41e53cce7709250228a3b5dbaedbbbedb7bb40db6edf98003f47ce8e6491d34711af3fbee7effd380000bcb8c0a0fc00620f29e673b8492811451dfe390a9ffe051b9fbebbbde7ffd1f7a39b24708404c003d773,0x420040b1e04400807870000aa957496be0400000002aa55d25af8100000000fb779b759b67f8fa35af5eff7b6bfe92942843bd250f5d46b4690eccdab9ef7ff97e7ffb5f7ffffffff7be0181f0200000000607c080000000000e8164048225452ebfaef57aaffe5f9ffed7dffffffffdef80607c080000000181f0200000000003a059012089514bafebbd5eabe5a2acfe656aefe2d6aeabfbbfffe2c6acfbb5fbffe666acfbbdfaafeeffff8b1ab3eed7efff999ab3eef7e086aba8088006240757fe7ebc4420c88a888409106fffe7ff5fffe004156f7ef7efd7bdebafffc0041800003bfff9ffd7ffffe08af6f69cb7fc1f5f87ddc4377200867ff20bff3f,0x11ad8b0a2c78b1458f162fe0dbffa04bef8204befc8d5b7edf15f5ab21fabe9ed3f6e0088100],
pack [0x1000000002eb54c4ba40000004000a00000000000000009040001ed42a80003ffffffffff82000400000020000000000000001d000001ffffdffd000000000000f4844000002410000022006090603adef0020fde877c28fffb76eef7ddc2da6c126140b9dd57c06efbffa00102222d0000030061958005980ac02ebafde17a500bd0ee8effff7fef97fef80ace00a2404821c0620007e00000000000000022fffffffc45a40800600c32a8007300b80567004e03101202410003d000000000000000117dfffffe040fff0900881000c0c0030c0c1844810009205a0c088808b7f7fef9e8000000000000168041028012024008240000007fff8000000000042,0x7e7f65be6a4000028a24888249084110015c6b800000000000905a000ef13a01010291801888828ef069040000100000000000000001e800000001fffffffafffe8000000000000004000001008c11620022e0541f8a3d7e38e9ab6dfbddbe81aa05ce0012c02c000058a101514203b800000001a062b0010010a20004141fe06077cff779f8000080036b6f6fbf6db7b80000000140002b3ffff0000ebffff0000fffffff8001818000db01210000800022a9ffffffffffebaa60b4800000040000000000000003a000003ffffbffa00000000a8bbc1a41000004000000000ef13a01010096240001e90880003fffffff5fffd00000000000000ef069000000,0xdbffe01c3146eef4da57bfe2efbf3406bfff07ffc3f608b982aa0010de77c17ffffb7ffc038628ddde9b4af7ff071803f2e79ebb97ff07d80c060003400000d00035ffefcbffbf500083000830c5dde06c1effdfff00c112f82e7d73effff9ffffff80504973f2feb9fffdffffc04373df0001fc14280004379dfc1840001f80160447eaef5f8fbd5eecef77d79fddf33a6dbbbedb7bc00000006230000102006070c03ed845081020000203bc1a41000004000000000848a24888249089404922fffc00006060e036dc4828ce15e7f57ce4000000004347180000001de0d200000020000000006485004801a4c80800d5eac000181c380fb71730f31a780abe,0xdcbb974efd3977213b06036a8957496bed3661b6302a255d25afb4d986d8c0084f684f6b4361df5adbb7bbfdb6eb80000005fc0015434ef4ef1efc9bfb07d52ff5b88c002a5fe9f103000181f69b30db180607da6cc36c60000f8166059af020fbfc5fa470854bfd6e23000a97fa7c40c000607da6cc36c60181f69b30db180003e0598166bc083eff17e91c2300a020e99a971e9de9717fe7ee041fe97100c0020419e971001801ff9fb8107fa5c40300081067a5c400600f795cf60881122227d7ffffb84020880b080411012673bdb3dbffe01c312e06f66fd2b5e8adfd8004180041899cef6cf6ffffe08bf6f698b7fc1fff87fdcc15500086e7be0bffff,0xe52f7f7d3bf6efb77fdd8609013609013740d81b6c7ed83f83fdeffb3cbb73777bbfdaf4e5e],
pack [0xa00001000410a11b05bfffffdbfff400000001200019fd22800021020000007ffffffffffc42e5bffffffc00000800cfd960022cee0035e7f77ce0000100149810b7b80000248a0000249fc8f061fc5010ffdf001680283000000000000050092ed9e0002000000000000000000000002d5a89f964857ea225512000000057885e00710711f817fef800001500000a88f934a179c0007ffaba0000000000088fe0000011041e3c193f3c952fd8ceb4678000010b4656c7dbe00002ffff000000000006602fffffcf1efffb6f743468120263083e1e6800831020604c0f707f047f7fef817fff842000080000800002f2c0c2330da0000007fff8000000000084,0x7e7f4dbe608000083049333c92718261948290000010000000492404000684004015044526026001071299c723e0001003ff7bfc0002177ffc000357cfcfedb7cd0000000140004dfb000006ff722010dfdd1fa96060c001830000000000000005ba10dfed1fd11008060e000c9c000000000000000843bcffe75d75fbc8000000000000000000000000000000000000000000000000000040000000000000000007ffffffd8b64e7fc724fe16dfa844521412fffffffffff0508f0b7ffffff8000010019fb2c00459dc006bcfeef9c0000200011041c4a671c8f80000100180068400407f2848000216f700006af9f9fdb6f9a00000001200018007128c8523,0xc480001c36b9392a25ae503fffbf37debfff07ffc3f608819911b010d001ff7ffff890000386d7272544b5ca0007180004000000080002800c060000000000000035ffefcbffbf5000830008373a3a3d93f940200000c1021f10380190020600020000504101f11c00c202018000434007006e0014200004340070184006e0000800181410a070455ea80000579fd5f30000000000003cc00000100000004540938731c1278801600f00fc0841c4a671c8f8000020031003049333c9271000924cfffc0000939f11c92384942015e7f77cc80000000090002060fff0400e255d8e47c000010018827a0a300001004452d5ee804024e2c47048e04b0ca5860abe,0x61442800a282885e3c89fc800000000000000000000000000000000000000000860086009007860000000bf0002800000005f80014001421426c196cf0062ac7bb950c10558bf4ea03200000000000000000000000000000000180440110f56422f90e057aaab1eee543041562fd3a80c800000000000000000000000000000000601100443d5908be43815eaadffd73bc60020bc0c0202f93835e83d42200c1035e867422001900be4e0d7a0f508803040d7a19d0880064000008a00881122220d7ffffb84020880b0804110100001c00c480001c3293e13e13a8427452808004180041800007003140ffe08bf6f6fbb7fc1fff87fc0cc88d8086800ffbffff,0xa002010800102040060d81a60d81a0a0d81b120126098ffe1024ff0f8f89fc7e258b0b1]] [ pack [0x540e2492779636a7290539482f9fd07fe907feb80007ffffffffffff0000f8000000003f81ffcfbff9f40e43e61fe70000000000001fffffffffffffffe0000000000001ffffffffe00000001fffc000000fc00000000ffff],
pack [0x5f1e6eb78869cd5856fac2b7d661af8616f86140000002705fffffff0000e8000000003a61ffcfbffffb8cc007e71fe3c480000039bffffffffffc00000e6b9ae6bf8f8e000000000e6bf8f8e0000000000ffffff24c40000],
pack [0x5f1e6eb7f000040c26bc6135ef99ebf76abf76b80007fffff7a0c0000000ffffffc0003fe0000000060f8ec3e7ffffe3c480000046400000000000000011946519407070000000001194070700000000000000000db3b0000],
pack [0x20e191480ffffbf3d9439eca106614089540894000000000085f3fff00000000000000001e0030400000713c1800001c3b7000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 12187 2231 (minus hi lo) (lookup2 2231 15 535 29 [ pack [0x859],
pack [0x549e],
pack [0x4d4d],
pack [0x2220],
pack [0x439f],
pack [0x797f],
pack [0x4040],
pack [0x1fbf]] [ pack [0x1a3dc48c],
pack [0x18bcec8b],
pack [0xbde50c6],
pack [0x4000310],
pack [0x7e95e3c],
pack [0x1f277bf2],
pack [0xf202d00],
pack [0x10df822f]] [ pack [0xfda3dbb5195dc4abf45b526176a32bb8957e8b6a4c0fd9d80c88802444f4753c9d0d674f4753c9d0d67400080067d751dfd3fedfefffec607464a3bfcfba0452fffff7fe33ac9e6ff9c57f800fffc50effefff8600ccdca10bfd0019d30a1dffdffcd143b6fbe691b7b674dee0ffe800fffd001fe3ef1dab7bfffddffb56779fffcff52bdf6aced1fd47ffb001e703feb4007f9d1000ce800f181c3edbfb000003abc1ea9e0bffe1ca0000001f51ffa5cbf200067f7f7c1047021ffbd656d8dc6800046800000000defeb0912fdba0007af7b1810f599f08c087f450a78e0411c08630e44102ccca6c18e77fc7f306dd8f7e7fffc7effcfff78f39c4f41fc7f1,0x6d39687168692eedbd3dfa7be9ea5a04297fff296feb7],
pack [0x61030aa5195544abf4bbb7ff54a32aa8957e9776ffced9dff7fffff7feb4756c9d99676b4756c9d99677ff08006fd755d755f79fefefce6bebf4afbfff24b9d2bf800082ff5c07fe28457d952c490006001107ae03fffca109fd2a5892000c00220fe2a5a6fb269122a07400003ff800e717001f02000502600008409a5ec7bf0a0005080f6b5e84a0410000006310055ca964810000ff952318803e87f3000193b841ee02087fe4ce00003112c01025abf00006050f3810471a9fe7c62ed8deefdcdaefee374540fffe15912fc9ae44f8f7e9810f7c8f48c6a7f5d0afce0411c6a6432099833f779fe7e1ffc7cff9e27df3fcffc7dfe783f78f0040001fc70f,0x7ffbfffffffff2e81b11dfa7be9efffffffffff296aeb5],
pack [0x6b7f3ea7197554abff5b1a61d4e32eaa957feb634c2ef9dff6ceffbe7698316e9dd9e7698316e9dd9e76004c006fdfd7d755f7bf3f2f5cf46060000140414273bffff7ff330c02462840a1000c49050effefffd64cc44ff38026001ebe8a1dffdff01143e00018cb0049f4634077f0002efe000732351dab7a002840fb56779fe8300f583f6acef3ffbb020000e30382a0005de3c8004a0007381fef82e00000039841e602087fe08c0001c230c0107d9bb0708e050f381047021f908006f8dc26c8cc6ee433050006fe14000fc082449004e18102004708c087f050adce0411c084002019800c620c00f96fffc308c00c81801fffd023003000004000004001,0x7fbffafbfafbff1242ddba3ae8e6bdab5afffffffbffd],
pack [0x69031aa57b5547ba9f7fb67b54af6aa8f753eff6cf745f7ff6ceffb67691b9acff607dc91b9acff607dd0ce40077f779f729929f2e2d49ea6a60003c4120002ebf800081ff5c042e284155800ce98006000107ae03fcdca101ed0019d3000c00020cc0002000008100004abc80bfe80037fd00075fc99dbbfa7fa95efb7777df080ff52bdf6eeefbe1053a2001630006b4005e9d1000ce800b18002f03e0000000a8402a42087fe0ca0000003048107d9bf0000e050b3810470206008884185c2680006e8001454006fe10000fc080001107a18102004708c087f050a78e0411c084002019800c420c00f96fffc300c00c00001fffc020003000004000004001,0x7e12965656d6cd6000115a21ae8e118508c4ca5ffeaeb5]] [ pack [0x14025ef7f20288042ff6a20ebfda8bfefdc3c25ff097c08601c1013f9fe7e00361e201c0018031c404c2c2800006d90738506ffff01ffffe8101f81ffe8e6bfff0ffe1],
pack [0x141b5efffe02f6afffed520affb5482bfdef837fe0dfffffbeffffc080018001079f40c007f001c40402c38387d307f986c7b0001b60008181800420037194630f1818],
pack [0x35921080c02f6aed9bff20666ffcbdf6ffc413f104fc0800000000000199e80861d405cdfc749d7ff36d7fcffa86800482cc3ffe4800000000003dffd00019c0067c0],
pack [0x6be4a1000002880436495208d9254821002f813ae04e8080000000006bf99ffe8000bf4c09b8b628b0c9287f005048f808035d00700bf08081000020027f95ffff7fff],
pack [0x68a4aaf5500076abc012a0f5004a80100210400010000000010000031400000080000010003001c4a402c2830057b701f6f820001fe00081fffe07c0020e6a00f08026]]))); let yx := (inflate 12187 2231 (minus hi lo) (lookup2 2231 15 153 8 [ pack [0x2a37],
pack [0x6454],
pack [0x1bbf],
pack [0x6440],
pack [0x5730],
pack [0x4bbd],
pack [0x5203],
pack [0x2df4]] [ pack [0x5b],
pack [0x5b],
pack [0xe6],
pack [0x19],
pack [0xf1],
pack [0x29],
pack [0x21],
pack [0xde]] [ pack [0xffffff92007c9003ffe4ed9ff2400f92007ffc9db3e92007fb777fdbba48011200448004801120044801ff5c0010288a288a8860909037fffff00e0038cdb9f7e8000003fff09997f9c083152f5f4006001007f84ff32ff382062a5ebe800c00200322a5f904d96edd5ff52120300000260000079413001081807481027984edf5f00e50204f30aebeb9c790006713f948a97ce3c800311523389ffe72b7fffe6c4c7e1321fc03fabbfffe0cce660f878f1f8f73818ac7efb8e56010a103c6a3f6b233f6994dffff003f5a264fe471321408867ef28263f7395fee2649b1fbee395dff3fbffdf3bdf3ff23a4003cff2ff1525404000ce4920c70de7f1ff0783f,0x7e021e565e565ffffffe0c04301095e54a57ffffffffff],
pack [0x4800126d9d876ceed664b65a4db3b0ed9ddacc96cb6ed9d836cec1b67792336d9ddb67792336d9ddb6770c1bff8000000000000000000400000b50400012461000000802000f6000063a006ad0a0baf100000407b000000c7400d5a14175e20000000c19a904d96cd95ab5201f0007ff0000ffe010017fef3e7fab7e7fd47f17e00ff5afcffa4fd1fc003a6ffe18ef800356801d37ff006ad0c77c007017fffe6c4c3e1121fc037a31fffe0cce260f828c0f8f73818ac7efb8e560002103d7b3d6fbfbd6fdfebabf003f4a6edfe473ff8408867ef08223f7395fee7ff9b1fbee3959ff3fa67df3b492a00000000c312201525400000cc4820c70de3f1ff0383f,0x79fde1f9e1f9e5400001f3fbcfef7a1fbdeeeb7ad82224],
pack [0x69231aed9dd76cefff4010415db3baed9dffe802082a90c7c0003e000092236c8cd963292236c8cd9632005c006fd755d755f79f2f2f4cea6a60003d41324672a8000003ff50066e284175800c490006000007a803fcdca101ed001892000c00000cc001a904d9edd95af5fec0fff8003fff000773ed00004000200080020000e8000400100080001d07020001e30386b4005f810000ce800f181c2e56a4cef9dc487e1201f800f48b9de9fbcc400f85ab1a7ef20000fcf7df9ee014802ae6a0614ee861673be7e32120112e50002f76900c0fcf7224403be7b805a6483f3df7e7bc3f279f8cf0a00000212400000800000000040000200002001e47144c4031,0x7fbffafbfafbfe00011fbfbefef6bdab5affffffe9eb5],
pack [0x48001a8000540003ff64a61b50000a80007fec94c36ed9d836cec1b67700116d9ddb67700116d9ddb677dd5c00102008200800000000058080900000000488f400000003000001900000001520000000001006000003200000002a4000000000200322a5a904d96cd95ab520000000000000000014011dbbba0020007b7df465e00004000f6f7e8cbc0002000000138148a900010000311520009c018773000193b841ec02087ce4ce0001f33280107db9f0708e04053810471a9f840028311407951407eeb6a2a32100054080008ecd8007498100240408c6a011d9be4e0411c6a03f27860cfceb6d5ffbeffff3cecdfc81801fffd0231032001e47144c4031,0x7804085048505fe000100000000010450847fffff82224]] [ pack [0x3ffffffff00001b7f808001fff],
pack [0x7fc00000e0eeefb7fbffffc000],
pack [0x1c00000603000400000000ffffe4bf800001fff]])); Veto.mk 12187 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x33,0xffed,0x12,0xffe1],[0xc,0x12,0x12,0xffc0],[0xb5bf,0xffcc,0x4a61,0xb58c],[0x4a52,0xfff3,0xb580,0x4a52],[0xffe1,0x12,0xc,0xffc0],[0xffcc,0xffe1,0xffff,0x0],[0xffc0,0x1e,0xffed,0x12]] [4, 5, 45, 62, 88]) (let caps := (lookup2 1447 7 219 18 [ pack [0x5a],
pack [0x27],
pack [0x10],
pack [0x7f],
pack [0x10],
pack [0x54],
pack [0x20],
pack [0x10],
pack [0x74],
pack [0x10]] [ pack [0x3a4e4],
pack [0x3c0e0],
pack [0x1e482],
pack [0x266fe],
pack [0x1],
pack [0x32aa1],
pack [0x303e1],
pack [0x36681],
pack [0x27ded],
pack [0x0]] [ pack [0x47c0ff7fffc6c4c4c84445223c46483241920c9310a000027c9165a483241565a4832415033bffddd00da73fd03fd00cf841b3f5eab6100ffe787e90acad69a22a8064c2d13a0faf0991d7f4cc556280026fe069a6502a35575a17263756b99c07138957a13800657f601348a87110d1cfd00a20001cf540615bd071843619fa430f80270071161e0fd00a2000101a17741c42c360fd2187c043801c6ee1c3f2c2504e01aa9573b4a0683e1c5eb870bdb5240600b0],
pack [0x4140877ffffb0404000441000d9a08d0468234116b4000027c9061a08d046461a08d046409c0001d6c0fdf01cf01cf00f0019ff7ef71f77fff539701d36471ad78801b40d12f730e09990b38e6f4f7800208fed34f5333bdcfade33b6b77bb9c03010901aec2002027970148a8710010c2d7f5c00010f5402041ec708002105abcb200030071001601d7f5c0001008107b1c4001401d5e590001801c40204072fdad8e00a0944034ff93fe1c4808101dbedb7c0090],
pack [0x417f87bf3fc68000000000000c4400200100080110800000400000000a005400000a0057f786db81d005e7bdd9bdd5307801fbf7efb7911ffd5bc6804880e80b200049c003b57b9f000ddbb2b6f6d7ff820062ebaff80a3d55e9d7027557b9ffe200090185f9fe200372000801ff0010c0c18d200000007fa000dbfe80021018639c000001ff001600c18d20001fe80036ffc001400c31ce000000ffc0000030c27cfffc00040030b3fa6fffc000000c35af300000]] [ pack [0x6f3c0203ff006b58a5ebbe7eee7d84b350e60f187078c382620024],
pack [0x1003e7b2fffbd6998cfd6f2ee1e7ffffa801000400002000006e03],
pack [0x30f00780fffb295a3100c10006180000001b80cc0c066061e1c01f],
pack [0x7008c12020012dec7de021051100000005000000000000000000000],
pack [0x10000000000000080000000000000000000000000000000]]); let marked := pack [0x800000000000000000000400000000000000000000000000000000000000000000000100000000050701c001c00000001000023000000000000000000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000007000000000000000000040000000700000000000000000007000000000000000100000001c0000000000000000001c0000000000000e00000000000000201c000000000000000000]; Trim.mk 1447 [caps.take 5,caps.drop 5] [ pack [0x77c07f7f30fdfcfcfffbbf2efaecff67fb3fd9ffffff9fbffc91f7efff7ffdf7cffe7ffc0afbfffffffaf87e3f7e3fcffd7ead2a55cfbffbdfffffd7ffcf7bffcffcfff5f57cff6fba3bfffdeffdff807fffffffff56f7ff33fffeffffffee001ffffffffffe01fffffffde87601ffffffffffdfff9f07807ffffc01fffffffffffbcdfbc801ffffffffffdfff401fffff007ffffffffffde6fde2007ffffffeffefc003ffffffffffffde007fffffffbffbff37a6],
pack [0x7fc07f7ffffffffffffffffffbffffffffffffffffffffffffffffdffefffffffffffffd0afbfffffffaf87e3f7e3fcffffead6ad5cffffbdfffffbafffd7dff73ffffdedd6fffef4fc3bffd8ffdcf807fffffbeff53ff7fcffbddf6ddcff3801ffffffffffe01ffffffff7ffc01fffffffffffff7ffff807ffffc01ffffffffffffffff7e01fffffffffffffbe01fffff007fffffffffffffffdf007fffffffffffc003ffffffffffffde007fffffffffffffffff],
pack [0x7fc07f7ffffb7f87f83c41ff3bbb69db4ff37f9b6333e0707fff6db69de6f76db69de6f50aebff9f4a42787e3b7e000b6688ad6a91c9df8a44a60f6f3777771e4f34b62bf500c428fbe2044dee9df4807fe07dd75852ffe10011c0ffebfc22001fffeddfef8601ff03e4e9f4ee01fff9dde7f1d03b10f0007ffefc01ffff3bbcfc023d03f001ffff1ee7f1d037001fffbf007ffff1ee7e011e81f8007ffc0038fdc10003fff5bbfaff07c0007fff000f3ad045f784],
pack [0x7fc07f7fffff87ffcfc7fff3fbffdffefedef6f77bffe7fe7ffffffdffbdeffffdffbded0adbfffffdb2f87e047e3f4ffbd4ad48d5cffcf8d3fffffffbfb5ffffffffbff3d7ffeeffffbfee5effdff807fffffffff57ffffffffffffffffff801ffffffe7ffe01ffffff7e9ffe01ffffff3fffefffffff807ffffc01ffffffe7fffffefcbe01ffffff3fffefffe01fffff007ffffff3ffffff7e3f007fffffcfffffc003ffffffcfffffde007ffffff3ffffffffff],
pack [0x6fc07f7feffb77f7ffb75dfbb913cc9e64f3279affcfffc1bf7f4d34c9a6474d34c9a6450a8bff9f4b72607e107e100fe2a2a96ad5845c89cc05136f137637f64d3c133ff400a044fbe03805ecdd76806bf77dfff44227d10081c027fffa220017b7db77befa016ddb8705540401e83fe0ee38dfbb93f7807fc13801f207fc1dc70a7ddbb801e13fe0ee38dfb7401ff04e007823fe0ee3853ebdba007c3c087e3e25800380f6797783fe40007e1f921f9b8970d1a2],
pack [0x67c07f3e20f970f0ffb31c2ab800c4062031018bffe39f858401040c406205040c4062040839ffdf4b7a20340034008b802e812040801c818ff8e990ffc91841f0fbffd4097f1fe3041bfffc01f00f807e1e9a28a317e05ffffffff0140bff801fc87fe9df7e01f2f4f6ffdffe019fdfffdfbfeff7ef0f8073bfe001cffffffba7fdf2ff3e019fdfffdfbfeffbe01f8ff80067fffffdd3fef97f9f007c03ffbd3f99c003e70ffcbd7cf99e007e40ffef4ff67fee7f],
pack [0x57c0763e301cb8b8fffbba2678443221910c886794bf9fbf8080924b22591c924b22591c087bfffffffa90742f742fccfd7e852040423ff39ff868b8fc9d0c01f253fc8ec97f0fa145dbc7fd091908807f7ffa28a157ea0bfc5e3fec14417f801efeffffdb7e01fffffefbfffe01ffdffffffffcbbeeae007c3df401ffffdfffff85bbeffe011e1e1ec7b3ec7ba01f0f380047c3e1ec523efd63dd0043c387b9fdd3c0001f0f87b98ce89e0041f0e1ee7e74fbee7d],
pack [0x4fc07f7ffffffffffffffffffbfffffffffffffffb79757f7ffffffffffffffffffffffd02300060b7f8880a3f0a3fc79ffe206ad40ff37bdffffffffbff7ffffffffbfdfd7fffeffe79d7b5edf9898077fff7f8bf57ff8ff87e3eff16f1ff001effffba7bfe01feeefffaabfe0111d1ddc7b3e3776d598063bae0018c763bb8a47df6377601ffdffffffff3b7e018eefd007fff7fffffc2dbdfff007ffbffffffffc00318ee777788fc800077bffffcff6ff2d97b],
pack [0x7fc06f7cfbb7efefa56ef7fffbffffffffffffff6ff6eafeffffffff37f9bfffff37f9bd0afbfffffc82f87e3f7e3fcf7fdcad6ad5cffffbdf7fffd7ffcb7bff9feff7fb3d70fceffff9fdfd0b3d7f805fffee2fff55ddfebfffffdfffafd78006369b779a7a006ddb8f17770001ffffff3d6e3eeeffae807f77bc01ffeff767ffffcfecce01ffffff3d6e3beee01efdef007fbfdfb3ffffe7de67007fffffc7eb7e4003deff7ecf5bffc0007fefffb3efdfff3fff],
pack [0x7fc05f7df76fdfdfdaddeffffbfd73eb9f5cfae4ffcc7fc9bb7fbed7febfffbed7febffd0afbffe2bffaf87e3f7e3fcffff2ad6ad5cffff39cafffff2ffb7ffff7df6ff73d3fffefbe23fccceff5ff802b7779ffff571dfefff7ff0dfdbfcc801ffffffe75bc01ffff79feab5201ffffff3adffdddff5b807fffdc01ffffffe75bffcffcce01ffffff3adff7dde01ffff7007ffffff3adffe7fe67007fffffcfd6ffc003ffffffcff77f5e007ffffff3f5bf8f3fef],
pack [0x3e803f3c3004fbfbfffbbefff3ffffffffffffff94bfffff83effffffffffbfffffffff902fbffe0b7f8787e3f7e3fcc7ffead6ad5cfe3739faff8ffecbf0efe9fefecbfed7ffce1f7fbfccd6b29b90016efe7d75855dde2fff63dddeabc4c800b5badde658400b77f79fff7fe0176f6ef384e3fccffff802ddedc00b5badde75bfffffffe0176f6ef384e3fcce00b77b7005add6ef3adffffffff006eddbbc7c23e40016b75bbcaf7075e0056b76ef0f52f8fffff],
pack [0x79407f7fffffff7f7fffffddcbfffffffffffffffffffffffffffffffffffffffffffffd0afbfffffffaf87e3f7e3fcffffead6ad5cffffbdfffffffffff7ffffffffffffd7fffeffffbfff9effdff807fffffffff57ffffffffffffffffff801ffffffffffe01fffffffffffe01ffffffffffffffffff807ffffc01fffffffffffffffffe01ffffffffffffffe01fffff007fffffffffffffffff007fffffffffffc003ffffffffffffde007fffffffffffffffff]] [(inflate 1447 45 (marked) [ pack [0x910000000],
pack [0x27f9fffffff],
pack [0x1f0060fffc00],
pack [0xff98000000]]),(inflate 1447 45 (marked) [ pack [0x1ffff8fffc00],
pack [0xff98000000],
pack [0x1f0dffffffff],
pack [0xf200000000]])] (inflate 1447 45 (marked) [ pack [0x1d0060000000],
pack [0x1d0067ffffff],
pack [0xd000fffc00],
pack [0x2200000000],
pack [0x0],
pack [0x0],
pack [0x1d00670003ff],
pack [0xffffff],
pack [0x27f9f000000],
pack [0xff98000000],
pack [0x28910000000],
pack [0x20488000000]]))),
(let baseCode := [ pack [0x64844592fd36cb582ac1565b0b60bad49155090c99504064555928221592fa5a632656fb6e547b52d64ab2da5b25d6a48aaa494110aac94110acabe81b2348df65b22ad8a84c45634222ae485255c90a4ab25592b25fa6d96b25592acb696c971a0222a52952aa0a4a85564a0885655f0b1c54a9bedb951eeab8a68cf532cb54d386a555d386a55616d4246d42479ca8ca9a70d4aaba70d4ab5252afffacb595c5adc755616d4246d4246d455d898e86b12aa72a3353ae53974395ca6b574e1a955d4ba1aa5aba70d4abcc457fb6a123755c53467a9965aa7ca335b729c4ecaab574e1a95585b5091b5091a72a334a5aa57434d52aae9c352ad494abffd65b6d,0xb2a6872ca55b569672e56994e5cb05a45396e2d5da356bd5369a2d36aca535c5afb062c7286db65b6cad4b565b2f6f29a65dca699752ed339b8b4bb2a6872ca5ae5db974b976dcd8ba58bb2a6b914768bbba6ac5d2e5d374d1bd1bcd454c8e58c6268a9b7a36c2e8b22f1f3515323963189a2a6d88aefb616ea2f728aef4bba95bd2ef4bbab2e6ded2ee98a9b7b167b2aff4d2ea2f595928221e90b250443f65ee2ecb616c2de977a5d39519e9d729cba1cae535eba70d4af4fd3c7295fecbde977a5ded65e6def4bb4bdec59ef62cfcaffa6dd391f685ac1565b0b60b8d01115492822155928221525fcad91a46fb6cb6455b150988ab05582b5a9155648445,0xdddb2d96cb6caa995572aa471244a98e972d7d589da5b8828ca35465caad3ae5569da68bb76de534cbcadddddc68b58ec51a272c49ac6adb76db6eb4d2edb65268772b5c71354dae389aa6d71c4d536b8e26a9b5c5a4d953439652db6e2df68aa63],
pack [0xd4e56ddeff7fae71bb8ddd7eefd6f3869d79bc49d31d5a4f79e3eeb7b9deffd94a74fcfffff7fe1b9c6eebf77eb79c34ebcf1f75bdcf1f75bdcdfbd3f3fe7f9fd7e3bb8a8e45674e13af3ace577759caeee3771bbbdfeff5ce3771bbafddfade70d3af37899b23ab4cee78fbadee6fdffb4966cf3ffffdffa612ece753575dde3eeb7b9e3eeb7b9ddfbf7ffbf7fef7cefbc7dd6f73c7dd6f7336f7efffe77cef373b72edddfbf7ffbf7ffa7770aca8eb15cebdf3be5ec4992475f8938e78fbadee72723ad3b3c7dd6f73e5777ffdfbffd3097673a9abaeebd6dbe7624f735977678fbadee777efdffefdffbdf3be6f1336475699dcf1f75bdccdbdfbfff3bfff,0x488e201339dd3cd75adaaa14fd6b6aa853f9b9fb7adad6faf75beeb1796ff373f6f5b5adf5eeb7dd7172dfd7ebfff7bbfffdeefffe701a7be6f9c0488e20133f17fedfdedfddbf6fef6feedfc4933daf6515fb7f7b7f7f69ebeebdbfcdbab6baaedf9b7fdd7abfbebbf7f6ff36eadaeabb7e6df4eefffddf9dbfcb6ef9afe35de6bf9afe8e9ab6fabf8d5cebcebbba7effdf79dbfcef3eeb7bf9de7dd6f7fd779bfafddfbbf35fcd7def9df6f624c923afc49c77c7dd6f77fffff24e77faef35fcd7f41d34b6f9afeaef3aeef9d777dfffefffffffc3738ddd7eefd6f3869d79e3eeb7b9e3eeb7b9bde9f9ff3fcfffafc777151c8acee3771ba709d79d4e56d,0xfffebf5fafc2f3c5e78bc9a8acab135050467c8329efe75776dd9bb4933c92499e49efbfffffef77ffdafffffab333525553a325693ab3fffffffda6d5fffed36afcef755d5cfbbaaeae7ddd57573eeeabab9f7737ce0244710099fff9b9fdafcd4],
pack [0x90083a1f82201c20610300881181c6b208fc6966c612cb10f3080908fa1fcb6bd8b23f92498d8607081804408c0e3590479840484798404847a07ee2f89e27f00840635301a88f1a411e110080c220101840c20743f04403840c206011023038d6411f8d26ccc259323cc202423d03f96b79934fe492636196d51010cc82433080908f3080908f10208512085130110066101211e6101211ecd091fff01202400e000031020851208512280c35753096a51c04401e01b6ed984236cb1cc202423c1acc24c8e6101211ffa98ff1042890cb6a8808664121d01409c19b40107011cc202423c408214482144c04401f1a4d9984b264798404847b34247ff809124,0xdb3301b6c0f00000282404c630a0901318c20073024608414241048221809c00e6048c10828482090621013008072694c497a53125f9b6194801e6db3301b6c098088820882088441044104426000118105006208220833b225e258082015002008024013c4a204288024e020805400802009004501471102040305016080850282020808541182220216152504288dc57e08204020240809084048101210f00a00201102204101040602200b00db76cc211b658a6101211b03e49db38be014101040436823822080881410a2208511b13f044c91530c0e10300881181c6b208f3080908f3080908f43f717c4f13f9201080c6a603511840c2078d208f090083,0x8888040201301e603cc07f7df77ddcfb0db3ff6cc704823513c4f89f7cd3efff7bff04291224d29892b748888fddcef928a440929247de493249275b63a493adb1d000c28202006141010030a08080185040400c00f36d9980db60492007f181f3e],
pack [0x1fcbdbf5f82201c706383008410c1e6df8cfe6ffbff8b7fcef377c4e6ff5fa3ff7efdbf9276e08f071c180420860f36fc679bbe27379bbe2737fb7fd4f65d97f008f063ffcbfdef9bf19e3fcbeec7f97dd8e0c707ebf044038e0c70601082183cdbf19fcdff7ff16ff9bcddf139bfdbf47fefdfafe49db823fffbfcebfbefbb377c4e6f377c4e6f082360ca360cbc6fc666ef89cde6ef89cdffbdedfff0ea1d460e3e5db082360ca360ca1e0c7fbffc4ff3df1bf19f8fff7ffe2dffe7dcddf139bc7dff13e6e6ef89cdfdfceff11b0651fffdfe75fdf7dde1fb11c7ffbe6beeedcddf139bc208d8328d832f1bf19f9bfeffe2dff379bbe2737fef7b7ff875124,0xffffcdffeef81fb8ae13c77ffcb84f1dfff2307144fbc6bcfb86070dfe630460e289f78d79f70c0e19fec610080725ef73617bdcd879bf1948c1e6ffffcdffee9a088020802006401040100326f2ed0418ae22008200833df97d97a36ffefff1fd7f9ffd3b2e104087068e8dbffbffc7f5fe7ff43c1c710823b071ec1e3418e838d063418fb276d61063b83971b065fa9fe0823b061d477c4e6c3a8ef89cdf00e306010821046831a0f8df8cfc7ffbfff16fff3ee6ef89cdfd7d1eff9efe01c6831a0c7f64f6d6341841c6c196360cbea7f044b6ca51e0e383008410c1e6df8cf377c4e6f377c4e6febfea7b2ecbf92011e0c7ff97fbd8e0c707cdf8cf1fcbdb,0x8888040201341e683cd07fffff7ffefb8fbbfffef7048da0c9b2764feee77fb661b704091224bdee6c6dc8888ffdeffbffff6dffdff7fe493249246db8249236dc11a1c7fb6fdee3fdb7ef71fedbf7b8ff6dfbdc60f37fffe6fff7492307f040f3e]]; let ends := pivots (width 4876) 15 baseCode; let startsPilot := (width 4876) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 4876 startsPilot (fun x => ([ pack [0x7fc03effffcfffffc3fffe7fffffd4b36730ff8078ffd187fa03ff8b0ffd0ffe861fff161fe87ff861fff800fffc40f7f801f],
pack [0x7fc03effffdffffc43fffe7fffffc4b3a63aff83f8dfd187fa0fff8b0ffd0ffe861fff161fe87ff861fff800fffc40fff801f],
pack [0x5fc0389bf8dce6f382a43a3807efd4a3c73007002839c18038033f030f900c7e041e7e061e0063f041eff0000ffc40c7f0003],
pack [0x2e000465fb135a0382c724581e6fd011e10aff83d0a79187fa0dec880ffd03dc861bd9101fe81ee861b24800e9e040ba6801f],
pack [0x1c0060007dffe0783e31800801fd401c3200080382801800200c7000dfc0f8e001f8e000fe07c7001e188000200404088007],
pack [0x31c03e860c00430c4198c007f9900492000aff03c0c7c007f80e108b000100008200211600080008201c7000f1fc00bc70019],
pack [0x7fc03efeffcffffc419ce667fff004a2a43aa803a8585001800f1383001d042a8005fe1610687fb0604fb0003e1c005fb0001],
pack [0x7000027903c18dffc17bde7fe01000b26418bd81f85e5103da05ff0b02600ff60600270603802158001db800d614006d9801d],
pack [0x4e4028fff01631f00204261800001031c732ea0278fe5006420c69890ded05b28418d3120de82d984196d800d79440e59801e],
pack [0x6801001001800fbc078c079066c1031670a5083d0f79187fa0b92820fed0bf4861f25041de85fa861f92800fde840bb6801e],
pack [0x790038fefbcfbc03808f786006681492a130ff0350a18185a00eec800f900a48801fd9001e00524801f24800e9e840ba4801e],
pack [0x6000010430842739e0100040000020a00008000000000000000000000000000000000000000000000000000000000000]][x]?).getD 0) (groupPaths 7 (width 4876) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x77480025412a087ea621eb7f692d0dffffdffffeffdfffffc7fe0001fffff80002fffffffffffffffffffffffffc10f7fffffffffffffffffffff7fff7dfffffffff0ffffff76017ffffffffffffffffff87bffffffffffdfffeffffffffffffc08d5abffffffffff7ffdffffffff87ffffffff7fffbfbfffffffff0ffffffee80e802ff7e3ffffffffbfffdffffffffffff8119b37fffffbffeffffffffffffc3ffffffffbfffdfefffffffffc3ffffffb281e00bfdf8ffffffffffffffffffffffff7fff7fffffffffffc7fffffffffffffff7fff7dfffffffff0fffffffffffffffffcfffffffdaffdbfffffffffffffffefffefdfffffffff87ffffff8fb,0x1fdffbff780e001fdf83f00014f6ddfc0d9efe06cee1be6fbfe037bfffff1ffe003fffffffd3fffe8dbffdefff7bffdefff7a85f5ffe4d61ea427e5fdd2ca0e9503dc3fffbdc3fff9680092524dde90b400492927]; let hi := pack [0x88a3ff48ba45c180000614800200020000200001002000000001fffe000007fffd00000000000000000000000000a108000000000000000000000000000000000000400000089c080000000000000000002840000000000000000000000000003010204000000000000000000000048000000000000000000000000000000011630001008000000000000000000000000000602040800000000000000000000024000000000000000000000000000000004d0c0004020000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000030000000210020000000000000000000000000000000000000000704,0x2004008000000000040000e109200012600009301801900000c8000000000000400000003c0001f24002100084002100084080a0003080140d81a000400116afc23c000423c000697ff4528a221474bffa29450]; let ij := (mergePlanes (inflate 2721 2193 (minus lo hi) (lookup2 2193 15 170 14 [ pack [0x5a4],
pack [0x1535],
pack [0x3a4a],
pack [0x6fff],
pack [0x6d03],
pack [0x5e2a],
pack [0x4c08],
pack [0x23f7]] [ pack [0x7c9],
pack [0x398],
pack [0x230e],
pack [0x3cf7],
pack [0x2d11],
pack [0x3ffb],
pack [0x109d],
pack [0x0]] [ pack [0xeb6ea87f8bf4c5fa3f0397039703970392e7f2e70ef3f1664306650c199433ffffcffffc47e6fe7cb9dffffbff7ffe7fff6dd7979ffb3d374fbfc27a01ffe3017140206ba0000040000085007b3d81258abffffdffce200419f17e7ffffb06bffe7a7a78090000c003326202000004000022647ffffe7b484e73ebe7a7a42fcf63b212738dff973bdaec20041cef6c0d0000c00599290100000200001130ffff909ce7d7cf4f481ec05f9ec76424e72dff9b37db6c20041cef2c0d0000200000400003e000001dfeb8400000800004003582001fffffe243cb37cf9cedd220041c0010440083b8004000022654f5cc4008384003121e56beddbb6fb610020e82,0x1345d37579ffc7f54dbd1b7e6abf5fd83ddf6],
pack [0xedb7fa2ffffffffff34b234b234b234b25f8ed18f17cee99bf06650c19940fff1b3ffe2fb8f91dbb46082491207f000083927fd7d780208004193fc5ec001fdffffd3d28000010400000beb044803ffdff77efdfedfb000411ff810000007fc06100407dadf6000004bdb5440000800000040791325f006d6f7816100405f1200c1b5b7bd2ffecefa59e000418f97feff60000065edaa2000040000002032264dadef02c200817c00be2401836b6f7b2ffe6efa4de000418f97fef0000400008000000c0000011b7a480001000000403fedf001ffffffffbfeffffffffef000419ffffe00083380040003fbfef7f76000833e003ffdff94fbf7f936f00020c82,0x8b22c0044ee377556cf2d9e2d4fe12d3efff],
pack [0x76d9ad7bffffffffbc4a144a144a144a10fe0f9e0cfc0e187cf9faf3e7ebf006ecc00df3b9193d834690000300087e6082fb37dfd07fddaf77b8024412000da17142e2bfbe00105e0000c500503d9105a90140028032200418112008007b0690207a7a11090900ff060fdfabffff440082955408007e7b484e711607a7a4240f63b2127391f868c6251c20041c935c0d0900ff0307f7d5ffffa200414aa81000909ce22c0f4f4a1ec8481ec76424e711f864ca249c20041c931c0dffffbffff440082b3ffe002449597fffe8801053fc3582001fffffc20388897063922e20041d7fffc4008388007fffc226477b744008384002001c48c12245904e10020e7e,0x102410100003ddf6fbfdf1fefc03a3b209],
pack [0xeb6ef8579bfdcdfec04820482048204820e6028600700000000060000180000608000c2040001c00002000050088800082697068680000900c193fc0000c035fffc020681e80107e0000beb06f802fdfde41704580cb4004103f850808007fc2e3004076ff00f6c0ea4242000000080001226608085e00129080282000040ac00004a48408f89210124040000086441000f6c0ed39290000000400009130327425210050400017800817800009490828fb93359260400000ee6410ffff000000800013e00000064898000001000023fc0000000fffffc2040001400000004000017fef88000018003fffc240047440800000000000201420c18248302000007f,0x408008a820008354dbf1b7e4aafd59c7dc36]] [ pack [0x259d68000e038000003000008600076ffffffffffff],
pack [0x1a439ce0004017ffffc0000000000760201fffff881],
pack [0x3ece711f020080000027fff0000007f020000000000],
pack [0x98c000dc37000002000000000009000000000000]])) (inflate 2721 261 (minus hi lo) [ pack [0x3ccd2ffa0009300000005efc020fdffffefb9e540efffd7abb0920200969d070],
pack [0x1ffbbbf1fe000200000000a003fff4007ffddfffe83d00008000fffb9faf3fdfdf],
pack [0x8001fbfe600e0012081efc0203df80408b8e038efffd7abb29e8962929dfff],
pack [0x4440e00019df1fffdf741000008200002200014400002054400046050c02000],
pack [0x1f38030001fe0c1077f00000000000000001100028400000054420086010c02000],
pack [0xe4440fffff9ff1f7f000c0000018000002200000700000054524286810d02000],
pack [0x3b8ee0201f8cf881fff3fffffe7fffffc47ffc3cffffffabbfbff13ee27dfff],
pack [0x1ffbbbf005fe673e7fefffffffffffffffffffffffbffffffffedfd7ffffffffff]])); let yx := (inflate 2721 261 (minus hi lo) [ pack [0x3b8ee03fffdffffffff7fffffeffffffeefffc3cc00000000292b95ef2ed000],
pack [0x1f80005300000005efc000bdf8002200000000000000000000000000000],
pack [0x1ffffffe07ffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffc4711fc0002000000008000001000000110003c300000000100000000000000],
pack [0x600010040020060000001efc0003df8002200014b31fbd8a9bc00311a0000180],
pack [0x100000600e7fffff1ffc0203ff8043338e3f8fffffffff190713ee27dfff],
pack [0x3b8fe03fffdffffffff6103ffec207ffccfffc3cc000000012d2bfdfffef180],
pack [0x1ffc470fffff9ff1800000defc001bdf8003b8003c731fbd8a9af6f8ec11d82000]]); Veto.mk 2721 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3,0x0,0x0,0x3],[0x0,0x0,0x3,0x3],[0x3,0x3,0x3,0x0],[0x3,0x3,0x0,0x3],[0x0,0x0,0x0,0x3],[0x0,0x3,0x0,0x3],[0x0,0x3,0x0,0x0]] [55]) (Trim.mk 265 [[ pack [0x3c3fe3ffe1840e13f00800f092926c0003c0482e2fe0103ec11fc0607d4200a13],
pack [0x407e3ffdf7fbefff8bf8bffdbdb93c62fffff9ffbffdddfbef7fffbbfbdfd7fe],
pack [0x3bf81c00000000000000000090900398000000400000220000000004000002000],
pack [0x3fffffffffffbefff8bf8bffdbdbffde2ffffffffffffffffffffffffffffffff],
pack [0x1fc0000000000041000740700000000001c00000000000000000000000000000000]],[ pack [0x1fc000000000004100074470889191001dc2200028040045200008008a400001801],
pack [0x1e0000000011ff87b87f7222200381fdc0098000000c0000000018000146ae],
pack [0x1fc0000000000041000740700090900001c00000000000000000000000000000000],
pack [0x1fc001e0000000411fff7ff7ffb7b7003ddffc00b8040045e00008008bc00015eaf],
pack [0x0]]] [ pack [0x3ffddfb83efbbe67f8bf8fff6f6f007e3ffc77f7fe1fffb55d9c3fff6adb3fffb],
pack [0x3fffffffffffbefbf8bf8fff6f6ffc7e3fffbfffddffffffff7bffbffffefffff],
pack [0x3fffe047ffff3edff8bf8fff6f4d487c3ffef6693b9a331dfcd734663bf983388],
pack [0x3ffffffffffebefff8bf8fff4d6fb47e3ffffffff7ffffffffeffffffffffffff],
pack [0x3ffffc47fffc009c00b60b8c4949fc5c2e32803b838a109da8c714613ba180d89],
pack [0x3ff9dc0000000000000000804949fc1802017a157c65cee38378cb9dc706c1c14],
pack [0x3879dfb800038020000900426f6ffc1a0189cdfdeff023fbf7f0cb9c8784ffe76],
pack [0x3ffffffffffdbefff8008431222200221047e5ffe865fe438a7fe067f77fffdff],
pack [0x3fffbb77fffc3efff8bf8fff6f6f007e3fff5fffcf1cefff7fbe39dffeff7ffff],
pack [0x3fff76efffffbefff8bf8fff6f6ffc7e3fff89d69ef3ddb455bde7bb685b7e5eb],
pack [0x3ffeeddfc107aed3f8bf8fff22229c7c3ffffe4a37ff33feb7effe67fd3fc221f],
pack [0x3bbe3fffdf7f9efff8bf8fff2222f07e3ffd7bce7beffe5eaa37dffcbda47e3f6],
pack [0x3fffffffffffbefff8bf8fff6f6ffc7e3ffffffffffffffffffffffffffffffff]] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def last : Batch := (let rows := strip 122 32 (pack [0x4007e0021036840ab85861615]) [pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffff],
pack [0xffff0000],
pack [0xffff0000],
pack [0xffffffff],
pack [0xffff],
pack [0xffffffff],
pack [0xfffff000],
pack [0xfeff0fff],
pack [0x1000ffc],
pack [0x100f000],
pack [0xfe000003],
pack [0xffc],
pack [0xf003],
pack [0x8fff],
pack [0x1007000],
pack [0xffff0000],
pack [0xffff8fff],
pack [0x7000],
pack [0xfcff80],
pack [0xfe03007f],
pack [0x7fff],
pack [0x8000],
pack [0xfff30000],
pack [0xffcf7fff],
pack [0x28000],
pack [0x13d8c00],
pack [0xfefc7060],
pack [0x7f039f],
pack [0xf0c36212],
pack [0xf0c3ffff],
pack [0xe001180],
pack [0xf13c800d],
pack [0xfbc8c60],
pack [0xfff7fff],
pack [0x2009000],
pack [0xa000000],
pack [0x6b4],
pack [0x1000b000],
pack [0x7000067f],
pack [0x7286fb0],
pack [0xfdff79cf],
pack [0xfdff8840],
pack [0xfed7f7bf],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffff0000],
pack [0xffff],
pack [0xffff0000],
pack [0xffffffff],
pack [0xff00ffff],
pack [0xffffffff],
pack [0xff80ffff],
pack [0x7f0000],
pack [0xff7fffff],
pack [0x800000],
pack [0xa3ff494b],
pack [0x5c00b6b4],
pack [0xffff],
pack [0xffff0000],
pack [0xffffffff],
pack [0xffffffff],
pack [0xffffffff]]; compactArchive 13 122 [rows[0]?.getD 0,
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
rows[15]?.getD 0,
0,
0,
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
0,
rows[29]?.getD 0,
rows[30]?.getD 0,
rows[31]?.getD 0,
rows[32]?.getD 0,
rows[33]?.getD 0,
rows[34]?.getD 0,
rows[35]?.getD 0,
0,
rows[36]?.getD 0,
rows[37]?.getD 0,
rows[38]?.getD 0,
0,
0,
rows[39]?.getD 0,
rows[40]?.getD 0,
0,
0,
rows[41]?.getD 0,
rows[42]?.getD 0,
rows[43]?.getD 0,
rows[44]?.getD 0,
0,
0,
rows[45]?.getD 0,
rows[46]?.getD 0,
rows[47]?.getD 0,
rows[48]?.getD 0,
rows[49]?.getD 0,
rows[50]?.getD 0,
rows[51]?.getD 0,
rows[52]?.getD 0,
rows[53]?.getD 0,
0,
0,
pack [0xc000001c000417475d1d0],
pack [0x400000038000000000000],
pack [0x8000000000000000000],
pack [0x387f07b87a207001000040000000000],
pack [0x770f7c777200e109f8c3188084303d],
pack [0x9cec0060000df0f0e0e1f],
pack [0x24ceef76ef3adb8c406b27ee2eb8baf],
pack [0x12addeeddf36375ffffffa4dd537540],
pack [0x99bbddbbfeffffba056dab3fbcfef7],
pack [0x3f777fffffeffef7e4bdfffffffffff],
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
rows[56]?.getD 0,
0,
0,
0,
0,
rows[57]?.getD 0,
rows[58]?.getD 0,
0,
0,
0,
rows[59]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[60]?.getD 0,
0,
0,
0,
0,
rows[61]?.getD 0,
0,
0,
0,
0,
rows[62]?.getD 0,
0,
0,
0,
0,
rows[63]?.getD 0,
rows[64]?.getD 0,
0,
0,
0,
rows[65]?.getD 0,
rows[66]?.getD 0,
0,
0,
0,
rows[67]?.getD 0,
rows[68]?.getD 0,
0,
0,
0,
pack [0x3f80043f81d001dffffffe77b79ede0],
pack [0x7fffc07e2efe0000000188486121f],
0,
0,
0,
pack [0x787fc7ffeefe11ff807effd7ffdf7],
pack [0x80fc7ffeefe11fff07effd7ffdf7],
pack [0x77f038000000001b7c01002800208],
pack [0x7fffffffeefe11fffc7ffffffffff],
pack [0x3f800000001101ee000380000000000],
pack [0x3f800000001101ef1b0fc0800000000],
pack [0x3c00001fe31e48c78800000005],
pack [0x3f800000001101ee1b0380000000000],
pack [0x3f8003c00011ffffff8ff8800000005],
0,
pack [0x3fffffffff200000000000000000000],
pack [0x7ffffe0fe11e48c7ef7f7dfdf5],
pack [0x3200000000000000000000],
0,
pack [0x3f8004007c1001dffffff8004041010],
pack [0x3ffffbff83feffdfffffffffbfbefef],
pack [0x3ffffffffffeffdffffffffffffffff],
pack [0x3ffffffffffeffdffffffffffffffff],
pack [0x3ffffffffffeffdffffffffffffffff],
pack [0x10020000000000000000],
rows[69]?.getD 0,
rows[70]?.getD 0,
rows[71]?.getD 0,
0,
rows[72]?.getD 0,
rows[73]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def linked : PLift (checkedTo 13 last 11 (unpack 11 first) through = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x1716c5b175b258464d159f7c9423a60b3ad128460c146aa769c72a9c72dcaad3ae2e9da330cc23fd8963212c6d258ff6dfffed8a7f5a68d154e96b5745ffdd36da61a96e4a1a4aec091a96c89ed91477228eda61a94fb2dc5d96c2ecb56cbbb6c8a3b91476d30d4bffffbffffff],
pack [0x1c5f97e5f389838aa2634ce161c549665deac38bd2cea76d9b7db5b7db36dcb6c08441ce9b96f5f832d5965ab2cb57fffffffe297fb5b1666db8f1bb93ffb0afe6b89cf9538966fa35538e6a5fe4933c9267e6b89cefebf57f5fabfefdfeffff2499e4933f35c4e7fffffffffff],
pack [0x1182208838deece17998fe37ba70bc91fc6f74e17923feffbfeffbfeffbfef7fdb31b6b1f47d1ffedc3fdb87fb70fff24fffe6003dc6ddbb800039dde07f80026000002084008181422400142660001000026000003f80440c022066102611130000800013000001ffff9ffffff],
pack [0x118220883cdffeedffbeff37ff76ffbdfe6ffeedff7bfffffffffbffffffff7fdf3bbef5fd7f5ffffdbfffb7fff6fff24fffe6c6bdc7ffffdff3bfffef7fc7126ff37ba3ff37dda3efff3bfdf66f2ed1e5da6ff37bbf80420c0210661026111379768f2ed37f9bddffff9ffffff],
pack [0x100200802000000000000800000000001000000000002000000000000000000000000080100401f800010000200007f24fffe0003c00000000000000007f80020000002000000080000000000600001000020000000f80400c020060102011100000800010000001ffff9ffffff]]; let ends := pivots (width 873) 31 baseCode; let startsPilot := (width 873) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 873 startsPilot (fun x => ([ pack [0x3f707038001101ee1b7f80002000000],
pack [0x3f707038001101ee1b7f80002000000],
pack [0x3f707038000101e6033d80000000000],
pack [0x3f707038000101e6183d80002000000],
pack [0x7038001101ee1b3f80002000000],
pack [0x7000001100ee007f80000000000],
pack [0x3f707038001100ee007f80002000000],
pack [0x1008e1b7f80000000000],
pack [0x1b30100800010062001480002000000],
pack [0x2d50201000000080000000002000000],
pack [0x36604020000001641b2900000000000],
pack [0x38000038000001001b0000002000000],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 873) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x77ffffff8ff7ffffff8ff7ffffff8fff803fe00000001fbf0f01fdfdfd871fb0e3f61c7fdf8fbfffff8e3ffff46fdbfffffffffffefffffffffffffffffffffffff]; let hi := pack [0x1f80000000000000000000605051801a30034600681d080000008e00000425480000000103fe00f8800000000200200000000]; Veto.mk 523 [(inflate 523 413 (lo) [ pack [0x4237709ce412f705d6409f703d799ffabffcfff5bcb39772ffbffffffdffffff780000010bfe9cffe67fee7fff79679ffb9fffe],
pack [0x4237709ce412f705d6409f703d60600a8000e2cf83f47e8fc71000000000000002000001080021000a002e7fff6866800b9fffd],
pack [0x1bdc88f631bed08fa29bf608fc2981ff57ffc18301c0380703ffffffffefffffdd5fffffef77f00ff057fd1800095995ff460002],
pack [0x1fffffffffffffffffffffffffffffffffffffffffcbf97f2f8affffffd3ffff77ffffffffffefffffffffffffffffffffffffff]]),(inflate 523 413 (lo) [ pack [0x918814605ffff9ffec952015404554a3012c58b17e2fc5f8a45acd7ebbebd658affffffef7771cff40001080000288200420001],
pack [0x918804602949005203ffff8ffebd5490f89c3870fd5fabf56c373f08781c3ec47dfffffef5f6c253b73fffffdfbfffefffffffe],
pack [0x1aaa403883050a0000000013e004081bc0120fd000000000011c0040c80000000000120000000],
pack [0x1ffffffffffffffffffffffffffe7ffffc77fffffffffffffff5ffbf7e7ffedfaafffffffffffffffffb7ffffffffffedfffffff]]),(inflate 523 60 (hi &&& lo) [ pack [0xffffffffc7d1c47],
pack [0x580003],
pack [0xfffffffffffffff],
pack [0x39cfd386e3bc]]),(inflate 523 60 (hi &&& lo) [ pack [0xfffce72405fffff],
pack [0x1f7a7fffc],
pack [0xfffc6302c791c43],
pack [0xfffffffdbdee3bf]])] (minus hi lo) [] []) (Trim.mk 110 [[ pack [0x333001fa137b30fe3a3a3a3980bc],
pack [0x60004f0f0023a3a3800b0],
pack [0x3ffc01fdffffce0ffdc5c5c3804c],
pack [0x3ffc01fffffffefffffffffb80fc],
pack [0x3fe0000000100000000044002]],[ pack [0xccc000000000001c000000120c0],
pack [0xccc000000000001c00000007ff1],
pack [0x111000000000000e00000003c004],
pack [0x1ddc00000000000fc0000003fff5],
pack [0x0]]] [ pack [0x3ffc01fffffffeee3f9797918f7d],
pack [0x3ffc01fffffffefffffffffbb7fd],
pack [0x3ffc01fffffffefff868686b3fb9],
pack [0x3ffc01fffffffefffffffffbbffd],
pack [0x2eec01fffffffeffc46c6c6b3888],
pack [0x2eec01ffffffc0ee040404010008],
pack [0x333001fc00ffc0e03f979790804c],
pack [0x3ffc01fffffffefffffffffbbffd],
pack [0x3ccc01fffffffedfe7fff84bbffd],
pack [0xffc01fffffffebfdff84ffbbffd],
pack [0x3ffc01fffffffe7ff84ffffba7fd],
pack [0x3ffc01555b56ee0ff9e9e9ebbff5],
pack [0x333000acb72dde1ffff7f7f3800c],
pack [0x3ffc01fffffffefffffffffbbffd]] [[],[]] [])),
(let baseCode := [ pack [0x6fbef56ad5ab56ad5c68b58abae395755a76345abfdc72aab4effffb2abbd9155fb2effd5fb6fb6ffffffead7a7774e4dfee985],
pack [0x7ffffdfbf7efdfbf7d4edca9edbedb9b96dea76afff7db772dbffffdf5efefaf7965abfb7fffffffffffff6efeeec5aebfff8b3],
pack [0x679e7020408102040d6ceda87df7fdddeffe24421ffeffbbdffffffdb87fedc3fdb87ff00f927927fffffe04304202100fe4000],
pack [0x679e7020408102040d6cedab7ffffdffeffeb6721fffffbfdffffffffb7fffdbfffb7ff40f927927ffffff8730531ffc4fe436e],
pack [0x679e7020408102040a91025000000000000548841fc00000000ffff000038000100003f00f927927fffffc00304200000fe4000]]; let ends := pivots (width 411) 31 baseCode; let startsPilot := (width 411) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 411 startsPilot (fun x => ([ pack [0x444ff01000130438e000001703],
pack [0x444ff01000130438e000001703],
pack [0x444ff01000130438e000001703],
pack [0x444ff01000130438e000001002],
pack [0x4440101000130000e000001303],
pack [0x4440100000130000e000000001],
pack [0x444ff01000130438e000000401],
pack [0x1010001300000000001700],
pack [0x449f010000304186000000701],
pack [0x404e600000100428a000000002],
pack [0x4407800000000030c000001702],
pack [0xaa000000004380000000603],
pack [0x54000000000000000000003],
pack [0x1100]][x]?).getD 0) (groupPaths 7 (width 411) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x7fffffffbf83c3efbfe000fff8007007fc01ffe1e3ec3c7d878fbffc7deffff]; let hi := pack [0x2a00000000030000000000c800007000000190e0020c0041800815504001003]; Veto.mk 251 [(inflate 251 167 (lo) [ pack [0x7fffff80b000004a80002540500ac14151089003],
pack [0x2b8000007f4fffffda71ffed3fd7fa3f5eaff77ffe],
pack [0x55ffffffff3ffffe25f1ff12cf29e53cb557ffeffc],
pack [0x55fffffffffffffe6fffff37bf7feffdff56ffffff]]),(inflate 251 167 (lo) [ pack [0x5678787865ead6950c874a866a6500a661583f2465],
pack [0x7c7878782cea529293f14949a99d33a001f6c8f7ff],
pack [0x18787879315ad48007ea400540280501e07f75b8a],
pack [0x7fffffffffffffffff8ffffffffffffffff93fb477]]),(inflate 251 33 (hi &&& lo) [ pack [0x36d87],
pack [0x1fffc9279],
pack [0x1ffffffff],
pack [0x1fffc93f8]]),(inflate 251 33 (hi &&& lo) [ pack [0x1338c81c8],
pack [0x1876d89],
pack [0x30436c07],
pack [0x1ffffffff]])] (minus hi lo) [] []) (Trim.mk 84 [[ pack [0x3c83fc0008f3f03030306],
pack [0x3cf00c00ff0c310303020],
pack [0x7f7ff380ffffcffffffe7],
pack [0x7fffff80fffffffffffe7],
pack [0x8000007f0000000000018]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] (inflate 84 55 (pack [0x438fff80f0f3fefcfcfc7]) [ pack [0x47f83ffc1d75d7],
pack [0x7fffffffffffff],
pack [0x7fe7ffc3e28a2c],
pack [0x7fffffffffffff],
pack [0x7fe7ffc3e28a2c],
pack [0x7e03ff0000006],
pack [0x783bfc1d75d7],
pack [0x7fffffffffffff],
pack [0x7fe7fc03ff8a2f],
pack [0x7fffffffe2fffe],
pack [0x7ffffffffffff8],
pack [0x75ddf6aef6db6f],
pack [0x7bbbed5defbeff],
pack [0x181ffc1f7df1],
pack [0x7fffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xae2bc538ae244a4753372beeefffab56ad5775d95a75ca72eae6a7fc68b76dfd3914569d7fdff6ffb7fdab55f],
pack [0xe55bab356ea76e5712a523ffffffefdfbf5fd7f1d92093248e4635fd4ed7fffb6eaaa5b7ffffffffffffefd7f],
pack [0x808790b21eb676d75b3b6bc447ff8102044310c018208220884224fc488624fffdf7dbff3fcfe27f13f88110f],
pack [0x8bb7f6bedeb676d75b3b6bc447ff8102044310c019249224cc42a6fd6ce624fffff7fbff3fcfe27f13f88110f],
pack [0x800180500548812aa44095c447ff81020481204c36db6cdb31b148fa910a24f8000000013fcfe27f13f881207]]; let ends := pivots (width 356) 31 baseCode; let startsPilot := (width 356) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 356 startsPilot (fun x => ([ pack [0x5e6001f8042010303038],
pack [0x5e6001f8042010303038],
pack [0x5e6001f8042010303038],
pack [0x1e6001f8042010303028],
pack [0x5e600038040000000018],
pack [0x5e400038000000000008],
pack [0x5e4001f8000010303028],
pack [0x6000038002000000018],
pack [0x586001f8042000103030],
pack [0x40001c0002010201020],
pack [0x2000000002010302018],
pack [0x486001c8042010303030],
pack [0x502000d0042000000000],
pack [0x58600120040010303038],
pack [0x6000000000000000000]][x]?).getD 0) (groupPaths 6 (width 356) startsPilot baseCode [15, 16, 17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) (let lo := pack [0xff7f07ffbf83ffbffff80e001df87000f0dfffdff]; let hi := pack [0x4800049800024c000000000000000000e000c8120]; Veto.mk 164 [(inflate 164 109 (lo) [ pack [0x1cffd23ffa5792493c7fc7f928e7],
pack [0x107ff28ffe41ffffffffc7ff6afc],
pack [0x7ffc97ff92fffffffffc7f897ff],
pack [0x1fffdffffbfffffffffffff9bfdf]]),(inflate 164 109 (lo) [ pack [0x44944a96cf549b242801aa43316],
pack [0x44b27a92094db693e7fc6aa4f56],
pack [0x8a4c0149803b6dffdfffd5801e9],
pack [0x1fffffffffffffffdf8e3fffffff]]),(inflate 164 18 (hi &&& lo) [ pack [0x3ffff],
pack [0x3fffd],
pack [0x3ffff],
pack [0x3fffd]]),(inflate 164 18 (hi &&& lo) [ pack [0x377c5],
pack [0x311c3],
pack [0x6622],
pack [0x3ffff]])] (minus hi lo) [] []) (Trim.mk 55 [[ pack [0x1e78007803800e],
pack [0x410400f8fffff1],
pack [0x7ffc00f8ffffff],
pack [0x7ffc00f8ffffff],
pack [0x3ff07000000]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] (inflate 55 35 (pack [0x7ff800f8fc7fce]) [ pack [0x7eeee7],
pack [0x7ffffffff],
pack [0x7fffff118],
pack [0x7ffffffff],
pack [0x7fffff118],
pack [0x7ce000],
pack [0x4eee7],
pack [0x7ffffffff],
pack [0x7df7ff11e],
pack [0x7fefffffd],
pack [0x7bffffffb],
pack [0x7ffffddd8],
pack [0x7ffffbbbf],
pack [0x4107f777f],
pack [0x5f7bb1fff],
pack [0x7ffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xfffbbbfeaaef65577b2abaf95c96a5a9efdaaaefd55db2abbfb6ffff],
pack [0xffffff53364a09b2504d92ab1ef2fd3f4fd3364a66c904d93fffffff],
pack [0xfff1111220480102400812891482a1284fd2204a440900813f927fff],
pack [0xfff1119b2c4c4962624b12d956a2e93a4fdb2c4b658924b13f927fff],
pack [0xfff11124c1b9b60dcdb06f04a50d82e0bfe4c1bc9837db06ff927fff]]; let ends := pivots (width 224) 31 baseCode; let startsPilot := (width 224) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 224 startsPilot (fun x => ([ pack [0x3f707038000],
pack [0x3f707038000],
pack [0x3f707038000],
pack [0x3f707038000],
pack [0x3f007038000],
pack [0x7007000000],
pack [0x3f707038000],
pack [0x7007038000],
pack [0x3f707038000],
pack [0x7707000000],
pack [0x0],
pack [0x1b301008000],
pack [0x2c502010000],
pack [0x30604020000],
pack [0x38000038000],
pack [0x0]][x]?).getD 0) (groupPaths 5 (width 224) startsPilot baseCode [16, 17, 18, 19, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])) (let lo := pack [0xffe3fffc7fff8fc3c07f7f7f61c7ec38fd871ff]; let hi := pack [0x4000200008000018141460068c00d1801a0]; Veto.mk 156 [(inflate 156 110 (lo) [ pack [0x16ce16d49b628060014801801000],
pack [0x1fff7ffdfffbe07c58b81702c058],
pack [0x1fff7ffdfffbe01cf9f41682f058],
pack [0x1fffffffffffe07cf9fc7f8ff1f8],
pack [0x2000000000001f83060380700e07]]),(inflate 156 110 (lo) [ pack [0x3b77a00336dbaa74e9d03a0740eb],
pack [0x1fff0491092119f3e7cf91f23e47],
pack [0x2488fffefffef7efbf7feffdffbf],
pack [0x3fffffffffffefffffffffffffff],
pack [0x0]]),(inflate 156 24 (hi &&& lo) [ pack [0x1fe318],
pack [0x0],
pack [0x1fe318],
pack [0x0],
pack [0xe01ce7]]),(inflate 156 24 (hi &&& lo) [ pack [0x6018c6],
pack [0x6018c6],
pack [0x800421],
pack [0xe01ce7],
pack [0x1fe318]])] (minus hi lo) [] []) (Trim.mk 46 [[ pack [0x36c038b8b8b8],
pack [0x3ffe38ffffff],
pack [0x3ffe38ffffff],
pack [0x3ffe38ffffff],
pack [0x1c7000000]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x36ddc7f6f6f6],
pack [0x3fffffffffff],
pack [0x2dbff8090909],
pack [0x3fffffffffff],
pack [0x2dbff80d0d0d],
pack [0x249dc0808080],
pack [0x125c07f2f2f2],
pack [0x3fffffffffff],
pack [0x2dbfff090909],
pack [0x3ffffffbfbfb],
pack [0x3fffffffffff],
pack [0x3dbbfcffff09],
pack [0x2ff7fbff09ff],
pack [0x3fefff09ffff],
pack [0x3fe1ff3d3d3d],
pack [0x1243fffefefe],
pack [0x3fffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x3fff6df6dffffff],
pack [0x3ffffffffffffff],
pack [0x3fff24f24ffffff],
pack [0x3fff24f24ffffff],
pack [0x3fff24f24ffffff]]; let ends := pivots (width 58) 31 baseCode; let startsPilot := (width 58) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 6 58 startsPilot (fun x => ([ pack [0x1c7000000],
pack [0x1c7000000],
pack [0x1c7000000],
pack [0x1c7000000],
pack [0x7000000],
pack [0x7000000],
pack [0x1c7000000],
pack [0x0],
pack [0x1c7000000],
pack [0x1c7000000],
pack [0x0],
pack [0xc3000000],
pack [0x145000000],
pack [0x186000000],
pack [0x1c0000000],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 2 (width 58) startsPilot baseCode [17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])) (let lo := pack [0x3f]; let hi := pack [0x15]; Veto.mk 6 [(inflate 6 6 (lo) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x15],
pack [0x2a]]),(inflate 6 6 (lo) [ pack [0x14],
pack [0x2a],
pack [0x3f],
pack [0x3f],
pack [0x0]]),(inflate 6 3 (hi &&& lo) [ pack [0x7],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x7]]),(inflate 6 3 (hi &&& lo) [ pack [0x3],
pack [0x3],
pack [0x4],
pack [0x7],
pack [0x0]])] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 13 (unpack 13 last) itinerary = true) := ⟨by decide +kernel⟩
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 53 55) := by
  intro occ
  have co : Cleared 13 (unpack 13 last) := by
    intro V _ _ G _ A τ o
    obtain ⟨H,K,R,f,s,i,d,q,p⟩ := o
    exact impossible (valid_unpack _ _) passed.down ⟨H,K,R,f,s,i,d,q,p,trivial⟩
  exact joined (valid_unpack _ _) linked.down co G
    (forced (valid_launchWindow _ _) reached.down occ)
end LaneCover.Pivot.Shores.H4

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 14227079168 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 14763950080 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 53 55) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H4.gone occ
