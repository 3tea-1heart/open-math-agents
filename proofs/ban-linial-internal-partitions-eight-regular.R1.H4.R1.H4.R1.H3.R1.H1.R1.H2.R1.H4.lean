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
namespace LaneCover.Pivot.Shores.H6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0xae994d62db574ca6b12],
pack [0xe249242b5271249215c],
pack [0xe64b252afbf32592956],
pack [0x99b4dad4004cda6d6a0]]; let ends := pivots (width 76) 15 baseCode; let startsPilot := (width 76) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 76 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 76) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x1b3d9c878ca93318d8]; let hi := pack [0x2d7bbd8079f60c790a8]; Veto.mk 74 [(inflate 74 34 (lo) [ pack [0x10ff37ff7],
pack [0x104302f16],
pack [0x104302f1e],
pack [0x0]]),(inflate 74 34 (lo) [ pack [0x2fbcfd068],
pack [0x3ffffd1ff],
pack [0x2fbcfd1ff],
pack [0x0]]),(inflate 74 22 (hi &&& lo) [ pack [0x1b],
pack [0x0],
pack [0x3fffff],
pack [0x0]]),(inflate 74 22 (hi &&& lo) [ pack [0x21011],
pack [0x3defdb],
pack [0x2101b],
pack [0x0]])] (minus hi lo) [[0x1819,0x11,0x11,0x0],[0xe7ff,0x19,0x0,0x0],[0x40a4,0xffef,0x4109,0x0],[0xfe52,0xfee6,0x119,0x0],[0x111,0x100,0xfee6,0x0],[0xfeee,0x118,0xfefe,0x0],[0xbfef,0xffe6,0xbfff,0x0]] [2, 58, 73, 81, 82, 84, 88, 101, 104, 105, 106]) (Trim.mk 24 [[ pack [0xffeffe],
pack [0x0],
pack [0xffeffe],
pack [0xffeffe],
pack [0xffeffe]],[ pack [0xffffff],
pack [0x0],
pack [0xffffff],
pack [0xffffff],
pack [0xffffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x544315443168a3510ca9e8a2510c8951568a2a28d44332aa9c252a991a2cc5526955328d3044124120e8a2510c98208268a2510c9259d152a62c51a468b2a631549a5a2a54c],
pack [0x4eb574eb5766743ad5db66743ad5db59ca67499d0eb55b6db5b5a64aaccc57724dcc96a756e5b8edaa66743ad5db71db66743ad5db6cccc1929aaac2b3319215dc937998325],
pack [0x442114421162211084a9e2211084a9d3c6221888442136aadd252248088855436d4492cf324c92492ce2211084d9249262211084d249c448920820882220929550db5889124],
pack [0x7bdea7bdea5ddeef7a525ddeef7a526139dde777bbde894526263db5f771a984927b6b04cdb36db6305ddeef7a16db6c5ddeef7a1270bbb76d77df77ddc76d6a61249776eda]]; let ends := pivots (width 555) 15 baseCode; let startsPilot := (width 555) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 555 startsPilot (fun x => ([ pack [0xba03a],
pack [0xbaa3a],
pack [0x9a83a],
pack [0x20200],
pack [0x18],
pack [0x10a00],
pack [0xaaa22],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 555) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x198f1a6001cf18f1fef18f1febd78cf8f7ff1000894ecfbb8f8e45422fdd4fecf7b5f54f6fdf8adfb400865d81d6db15bf6]; let hi := pack [0x80f1a00004f00f1b2f00f1a4bd78078e50c0000890a8f1fb9ce4d081c5d0dccc7b5150dcf4f071f2c00b65d85b836ae3e5]; Veto.mk 393 [(inflate 393 222 (lo) [ pack [0x13f9fcffe03db01f1eef3016f3e1fc63cd9e7f8cd3d793cbfdd0a4f2],
pack [0x13f980f6603db0001e6b3016f3800061cd9e6684d3d793cb3c50a4f2],
pack [0x180026000b800002b01c000001c022040190a08000020c3800008],
pack [0x2c06030000c00400e000ce290c0c039c1221807124286c14002f5b05]]),(inflate 393 222 (lo) [ pack [0x33800c40031040038406800938008000000000000c2000000002000],
pack [0x2c07830260c0bc00e02bfe3900001c041220191124ea041400056105],
pack [0x33980c66031b400386b7810938004041220011124ea041400056105],
pack [0x10c07c399f0e43ff079401c66073e063edde668edb1593ebffd084fa]]),(inflate 393 148 (hi &&& lo) [ pack [0x400003c003900c6180c400280e00a],
pack [0x0],
pack [0xfffffffffffffffffffffffffffffffffffff],
pack [0x0]]),(inflate 393 148 (hi &&& lo) [ pack [0x981980cc463307fb030010808008605035814],
pack [0xe05f02f9c0dbe903900c6180c400381f80e],
pack [0x981980cc463307fb03901ce180cc60783f81e],
pack [0x67062031000c2004f00e00006400080000000]])] (minus hi lo) [[0x38ffff,0xb0eb,0x28f1ff,0x470000],[0x55ffe7,0x7fffff,0x0,0x0],[0x6a0600,0x7e0600,0x7e0600,0xf1ff],[0x6bfbff,0x0,0x150e00,0x0],[0x50000,0x9a21,0x9a21,0x0],[0x9021,0x10000,0x6bf1ff,0x100e00],[0x5665de,0x4114,0x57ffff,0x280000]] [2, 52, 58, 59, 61, 64, 66, 68]) (Trim.mk 148 [[ pack [0xffffffffffffff7ff6fc1ffefffffff6bfbb0],
pack [0x602000000000001208000],
pack [0xffffffffffffff7ff6fc1ffefffffff6bfbb0],
pack [0xffffffffffffff7f9fdc1ffeffffffedf7ff0],
pack [0xffffffffffffff7f96dc1ffeffffffe4b7bb0]],[ pack [0xffffffffffffffff9fdfffffffffffedf7fff],
pack [0x692200000000001b48440],
pack [0xfffffffffffffffffffffffffffffffffffff],
pack [0xffffffffffffffff96ddffffffffffe4b7bbf],
pack [0xffffffffffffffff96ddffffffffffe4b7bbf]]] (inflate 148 14 (pack [0x692200000000001b48440]) [ pack [0x3fff],
pack [0x3fff],
pack [0x3dff],
pack [0x3fff],
pack [0x3fff],
pack [0x2fff],
pack [0x1f5b],
pack [0x0],
pack [0x3fff]]) [[],[]] [])),
(let baseCode := [ pack [0x53929cb0c3a969d5a713b2adc76d2cd29c952b4e2765396a4e2725292a4e272529208352d38b4e2765538e5a49a569c4eca72d49d4e4a72ea5a7569c4ecab71db5271392949a969c5a713b2a9c72ea4b83060d259a4549958c1aa9d729cbaa1a9912a44a912a53549958c1aa9d729cba86a64ac60d4ab18352958c1a96d8d956306a5a930b88c5113391a86a2b132350d45624cd74e53ae526712ec3102a9591a86a2b120a0b52d38b4e27656daa4e272549352d38b4e27656da20a9041249452105a2a4e27254934441534e4643214351585626321428a124aa910a4d566ab2a18312646432149a96316306a9a6325430624950c189d5b2d8da4a9091083436,0x29c9529c95210ad389d94e5a7254db8ed2b4e27652b183553ae539750d4cad389d94e5ad389d94e5842b4e27653964a52b4e27653966952654994e4a94e4a95a713b29cb52753929cb527],
pack [0xb6fb76d6599cfb63edf6fb7befbfb6ebb7dba7dbedf6fde7db6df6eda7db6df6edacb339f6c7dbedf6f7df7f6dd4fb7dbedfbcfb6dbeddb673ed8fb7dbedefbef3edb6fb76d9cfb63edf6fb7befbf76db162c7b6dd5dccb3d7ae5b7db76dceae4b726dc9b726f5dccb3d7ae5b7db76dcab92e9ebd73a7af5ced3d7ae75ef774f5eb9db9973bd737799bbecfbefbb77d9f7df7667dff7fdffb337b7e97249b7bbecfbefbaaeaf39f6c7dbedf6fde7db6df6edb39f6c7dbedf6fdee49b555b5f6df557d67db6df6edbadc937a6ef67bdd7df7cdf767bdcbaeb3389b328db0ad8567ad5cb6ef67bddd9cf58f5eb9d7b5d4f5ab96d3d6ae5bbd9ef776fdebdaead6d,0x3b7dbbb7dbad69f6fb7dbf7edf6ebefbea7dbedf6a7af5cb6fb6edb957259f6fb7dbf79f6fb7dbf7b5a7dbedf6fdf6b5a7dbedf6fdf75732dccbdbedddbedd3edf6fb7ef3edb6fb76d3ed],
pack [0x40200834d384201080402024824c0c82010021008040106100804010610080401069a70840210080404904981904201008020c201008020e10804201008092093080402008384201080402024824c013274e9c0990550c9081020010040102024942650994264550c90810200100401000924840810a102042908102144211420408521922a8115533888220821b1104410434cf324c924926649bb3436995888220821acecf08402100804054e100804029308402100804054e86996592441041670610080402920d0d320e221108410411044410850aac21999429c82a415210204262211084d8420420408d108442040849081021888442134924884225a4,0x20100201002948402010041804008820821008040210204002008020012484020100418402010041a5210080401064a5210080401064143250c9008010080108040200830804020083080],
pack [0xbfdfb6d8617bdfef7fbfdf9b6db5b4f3fefdbeff7fbf6dbeff7fbf6dbeff7fbf6db0c2f7bfdeff7fbf36db6b69e7dfeff7edb7dfeff7edb5ef7fbdfeff7e6db6df7fbfdfb6d7bdfef7fbfdf9b6db7b6dc18305b69e66135f7efdbfeffbfef4fdb58596165859426135f7efdbfeffbfef3f6d4fbf7ed3efdfb49f7efda7bdea7dfbf694269ccfed9911777ddf7dc2eefbbefb8444cdb36db6223924c1849659777ddf7dc30302f7bfdeff7fbf293eff7fbf492f7bfdeff7fbf293096586127befb981e3eff7fbf493c612cbc5ddeef7aefbeefbb8ef7af5305e6658562c5562abefdfb25ddeef7a17bdfbdfbf61ef7a7dfbf649f7efd9777bbde84ed8f7bd3636,0x3fefdbfefdb18fbfdfefdb6ffbf6f7df73eff7fbf3efdfb7fdff7fde7edafbfdfefdb6fbfdfefdb6c63eff7fbf6da4c63eff7fbf6da7984d6135ff7edff7edf7fbfdfb6df7fbfdfb6df7f]]; let ends := pivots (width 2642) 15 baseCode; let startsPilot := (width 2642) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2642 startsPilot (fun x => ([ pack [0xc06f78370dc1ff7d2361b306997c6024b],
pack [0xc06f78370dc1ff7d2379bf66fb7de864f],
pack [0xf780701c11d0c021131001934e064b],
pack [0xc06060330cc06e712168be66fb79e864f],
pack [0x2005014114000001b00219346024b],
pack [0x400601809a5121380c64620188404],
pack [0xc06f18300c00e37d23788f66e24988404],
pack [0xc06f18300c00612c02490360e24908004],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 2642) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x1c200b8401fa6002de00f002c41cd90000001d238400026d308002b7eb9ffbf1567feffe7000ee0036b9ffbf001c2026d00c2056fc35cffcdffffc006d73ff7e0038404da01840adf86b9ff9bfffe650004b601940ad875cffcdfc032815b0d73ff37e3b6fffffff5a310000000000038b8efdfbcaf48480000011a48000400040000008000bc43fe51c0002006400000102010ccf32423800000104498001a5b00018c20000d2c8468048ff600035bfdfcac0010040000041efb1050f637fbfdfa00404010040088002201040200040004034f]; let hi := pack [0x18012000048c08c00405858380c001f8d982007801080000000a018010010036000000060040ff000d982f80002102c0300320000000000c0081fe001b305f000042058060064000000f00309f0000425803003203e000084b00c00c818090000000a4007800040380a4606000003d2062004242c8184605060a2000b5e4c17c00001f62ca3eee9047bbbbdd6f0336cdffc3b9fddcf39401ec0a4c78c13d18f60d273813a10018018000201f3eaff0c51480539ceffc129c0000001a08eab7fea83f1b259420204357bcb71b430]; let ij := (mergePlanes (inflate 1689 606 (minus lo hi) (lookup2 606 7 28 3 [ pack [0x7a],
pack [0x2],
pack [0x2],
pack [0x7d],
pack [0x1],
pack [0x4f],
pack [0x47],
pack [0x10]] [ pack [0x5],
pack [0x4],
pack [0x4],
pack [0x3],
pack [0x1],
pack [0x7],
pack [0x1],
pack [0x0]] [ pack [0x38c54020814ce576b59249249249cf5f72492795dad192484c39f72492795dad192484c39fd7f59924927f532490955e1b81ce99a2aaaa48a7d941fc03f403081952326448ffdd5000059490],
pack [0x3bc5456a83ffeab415492486492427ae292493aad05549252284e292493aad05549252284f83e05492493e0a924a4aae0b54269ba6aaaa48a7db400c0200c0c600080e502000000555526b4a],
pack [0x422b8117ffb180c0a0000180000008200000060302800000000200000060302800000000380e00000000e000000080e07000364595555b75824a1ff03f7e3cf1fc03e4000ffffffffffffff]] [ pack [0x2c0],
pack [0x500]])) (inflate 1689 471 (minus hi lo) [ pack [0x7a4083fc3fff87ff0fffff80000035fffff801a17ee7ff21fff25ff19fffbffe2180003907fa23f9b0033c4fffcb1ffd9d7fac19fff7b8258e64fc],
pack [0x7a4083ffffffff00f0006b80780035fc00d001ac3ee7ff21dfe257fd93c39e1fc27f3ff9ffc7ff79cf3efcf2410318f19d79a81838e7b0010e6003],
pack [0x5bf7c03c0007800f0000000780000000000000cc11800de201da8000c3c21e0000000000038008630c1030dbef8070c000614a1c7104beef19ffc],
pack [0x0],
pack [0x7a7ffffebfe757ffafffffffd7fffffffffffffb1fffc3fffff25f8ff3cbde5dffffc7ffffc7ffffffe7ffe245f7f8f3fff9ff9e38fffc3f8e6003],
pack [0x40000028018d000a00000005000000000000008a0003c00000c00720c3c21e00000c100003000000000000dbe08060c00060021870002402084ac],
pack [0x584002e2be7dd500a0004a805000259c009001283804be00976055fc003801c0000f07000030dc00000000001c08020c000600008600000000040b],
pack [0x23bffd1d41822aff5fffb57fafffda63ff6ffed747fb41ff6893aa01f3c3de1ffff038ffffcf23fffffffff241f7f9f3fff9ffde78fffdbf9f6350]])); let yx := (inflate 1689 471 (minus hi lo) [ pack [0x5b41800c008180030000000180000000000000c81180cde000da0007040460009a0010798c0001e00c00f0000305324001210a0d20143ca759f50],
pack [0xd20005a000000000000000000000000000000000000000030400020000c2000180511f50],
pack [0x7ff49bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffff],
pack [0xb640000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000],
pack [0x7fc1a3ffffe77f07f030eb83f81875fc61d0c3ac3fffc32ddfeff78e6c3c61e2082ffe000038dc200308500dbe0caf1e7a8e4367cf0a87d07b9fff],
pack [0xb6400000000f80fcf147c07e78a039e2f3c534118000c201008007040460009a0000100c0001e00c00f00003cb8327a9853c61809c41a060000],
pack [0x220be51c018202070030a103801850606140c28007fb412d488202007040460009a0380100c0003e03c85f00003cb8327a9853c6180bc41a0e0000],
pack [0x5df41ae3fe7dfd00f0004a807800259c0090012cb804bed2976df5fe0c3c21e2165fc7069838dc000000000dbe00470c00060021c70003c0719fff]]); Veto.mk 1689 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xbafefff,0x647b,0x1a1e7ff,0xe4e0000],[0xe406c7b,0xfffffff,0x0,0x0],[0xfea6c7f,0x1aa0800,0xfba0800,0x45f7ff],[0x5ffefff,0x100000,0x101800,0xe000000],[0x1000,0xe40281b,0xe40281b,0x101000],[0x50381b,0x0,0x1efe7ff,0x100800],[0x1bfd7e0,0x0,0xe5e7c7b,0x1a18384]] [6, 59, 61, 64, 68, 69, 107]) (let caps := (lookup2 584 1 64 12 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x464],
pack [0x4c0],
pack [0x448],
pack [0xbd],
pack [0x0],
pack [0xe2b],
pack [0xec9],
pack [0x643],
pack [0x9be],
pack [0x2]] [ pack [0x263160000000000000000000000000000000000000000000000002d5a4493f0020c378000000008003f84000000000000000c1800005a2b490b800000000000001]] [ pack [0x2000e78ffff0007],
pack [0x3892b092001f1cf7],
pack [0x1880017d0000000e],
pack [0x300000200000001]]); let marked := pack [0x4000000000000000c18000000000000000000000000001]; Trim.mk 584 [caps.take 5,caps.drop 5] (inflate 584 44 (pack [0x263160000000000000000000000000000000000000000000000002d5a449070020c34000000000000000000000000000000000000005a2b490b800000000000000]) [ pack [0xfffffffffff],
pack [0xfffffffffff],
pack [0xe3ffffc7fff],
pack [0xfffffffffff],
pack [0xf7ffffc7fff],
pack [0x2d36b4afffb],
pack [0xfffff7fdf7b],
pack [0xff000bf8007],
pack [0x5bfffaeff],
pack [0xfffffffffff]]) [(inflate 584 6 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]),(inflate 584 6 (marked) [ pack [0x0],
pack [0x0],
pack [0x3f],
pack [0x0]])] (inflate 584 6 (marked) [ pack [0x0],
pack [0x0],
pack [0x3f],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x20],
pack [0x1f],
pack [0x3f]]))),
(let baseCode := [ pack [0x555294a71a2d272a94e16a74a5550850850aaaaa10ac2b1044a856a424000855555a91090a94aab101156a13418d14ad16258a3458a348d1658a348d15a244412244a51108c22471244a992888461123892254cc48944412244a2209122552088441122892244ab4589628d1628d2345cd16258a3458a348d17294822110448a248912ac20894b4a6c414a58ab508aad40008d6baa5552a92a920004554a2c945b5882955531148d16d422a0c40a2c51a468b1555018818814a2c4b1468b14691a2c540620620528b12c51a2c51a468b6b1045510942a80c40c40a516258a3458a348d1622aa904512d640aaa4aa4a5548a2489122885552088441122892244a,0x8b14691a2c41881458a348d162156b5418818c14a2c6b1468b146b1a2c831096212d1528d522965160c6b21756b49156922d1756ab54a96a952945a516988a468b541881458a348d1695a8b52d4510962d6b5aad756a14510962a44a94a2d109729552aa6b10962d54a2c1d6ab5d5aead6aa5a35a9458314a35aad756a346a54aa9522449144891449122468b12c51a2c51a468b94a5522449144891449122452aa5568b12c51a2c51a468b94a42a552b5ac71a46abda2c4b1468b14691a2e55696b5a55628d2345aaa95ad30994a531a2d2729c68b49d445891628a34a2c4b1468b14691a2e2555882255445891628a34a2c4b1468b14691a2e25096a56a955,0x6bab1096d7124a8545ac425d4855550916a28a2aaaa6255458a28d1628d2345cc44515aa6250909555aa8b1451a2c51a468b96b111424ad555312a8b16a70aacb922a6250909162d3146a155ad7565b5c914242a2e2b54c4a1212aab551628a3458a348d172d62228495aaaa625512254a114932054c4a1212244a628942294a6a4969902848444e262458b52232ab1531292b4cb5d5bb575b5d24554c4a9896245b58556b5d5a88b1a2c514694589628d5628d2345b96d71122a6250a95d312a6258912d2114a5352a22c48b1451a516258a3458a348d16a4b4c408a98942253272116504b1116108b12256244ac492b124ad245a0b2169b288d6922aa83102,0x4514500021425554a952942ea590a28b1225284aaab52b56a5d4b214245c4894d5312942b52a65ad71a2e595b594a15a95628d2345caaa2c51468b14691a2e4ab555ad55294adacab5590b49156922ead54b5ad6a96b54b5509091458b0b0aaaa98956212e24950909162e244a6a154c4a124ad],
pack [0x77569d6f53b5375ab4e37a75a7dd3a73a71bbbba74bd6f726b9adf6c6c832a7dddddb0a34eb4fbb72acf7b77cbaddcff76adaeb7daeb6addedaeb6addfe6e569ea76ad95cad3e5753d4edd6cae569f2ba9ea76ed6ef6569ea76b2b4f53b5d6caa569f2ba9aa76bbddab6badf6badab77ef76adaeb7daeb6addfaf5b2a95a7caea6a9daece8a72fcdddc9397573d3aeeb4832ab5b613df7af7bb641957753b5a76adb9273dd95a7a9dab56bb25693e5553d4cd5dd364aa4ad2766579554d9554f53354d92a92b49d995e555365553d4cd5b7233d129569b25525693b32bcaaa6caaa7a99aa6eec6ab56b6c27bbdebdbdddaab7ad9ebaaddd6caa569f2ba9aa76b,0xf9554f533564ad27caaa7a99aa777b364ae4ad2766579554f9554f5336a71ab6356f5d5ab5eaf69da9ddf64eca779dcef39f4eca7ad7af5af5ea76a9dacad3d4ed764ad27caaa7a99aad6bedeb5d0a36eb5ad6eb6ca675d1ab6ebd5af53b51ab7efcde8d5b0a36eb753b53b5badb29d94debdead6a76a7756ad6eb6ca6eddeb7efbd6e5595d4f95d4d53b57bb56d75bed75b56efddef76e5595d4f95d4d53b577bef77bb56d75bed75b56efddbd3ef779ced55bd6cf9eed5b5d6fb5d6d5bbf772b39cef76aadeb67bbbbdef75badef753b5375bd4ed4dcdccab32baaa766579554d9554f5336a7ddb935ccdccab32baaa766579554d9554f5336a71b5a75aadd,0x7bdb0a36b773399dddec28ddceb3dd3b77aebaeebabea7dccaeaa9f2aa9ea66edd33756bea73b3bddddb995d553e5553d4cdd5b74cced6f5d5f53eb973a539e59b09bea73b3b72e5f554e73ce73b2cacd84cece6e6ead7d4e7677bbbb732baaa7caaa7a99bab6e999dadebabea7d72e74a73cb36137d4e7676e5cbeaa9ce79ce765959b099d9cdceeeeddbbdf77bbf9df53b7b7efdedefbb7adde7737d4efa9eedcac9cf39cec9b9956657554eccaf2aa9b2aa9ea66edab37299bea739acdf53bea7bb72b273ce73b26e655995d553b32bcaaa6caaa7a99bb6acdca66fa9ce6b363604eb4a774ce7267735cee6b9dcce77339de73ea764fb75954ef3b9ec95a4,0x5d75d8d569cef7756ad6ad3d93b26ebb1aad39deeead6ad5a7b2764ceddc6ab4ddf53ad3ad3bf7ef753b77adadb569d69f2ba9ea76eeee657554f9554f533756adddef75eb56d6d6addb2779dcef39d94f5ad6b5af5ad7add3b3b75dbb3b3bebafa9f6146ee6733b3b76ee355a6e777d4e76def],
pack [0x44612e0ea4425b83097464b84b11a6fa6fa222234ddf8e43418b0c0e8ddab6b111103a92d70962243044423219566734cd5355583555956643555956650e52b21498234aa56412aa4a930d1a552b20955254986ab1252b2149829590a4c111a552b2095525498233354d5560d55655996ccd535558355595665b046954ac82554952608a9ac31e18c90d18c0611a68885dab68420511c6306386ed5b446441c882121a31114ac85260879a292b24128a4a910d110d25525648112a4a2924a292a4434349549592044a928a4928a4a9104243111a92588692a92b24089525149251495221a888ab12d0840a23c18c1c11355585665a6b1111a552b20955254982,0x4a292a442525648251495221344630d25525648112a4a2924a292a441cba927524c91848613472212d4a0440a2826450488440a22183043060c883220a56429304525648251495220c10aa68851a9268842108840a3451a9268c24306441a92402468d493a926884644258422102881448d19210c884b4612108840a2a54b188e31192a4aa904aa92a4c3666a9aaac1aaacab32d18c7192a4aa904aa92a4c34638c4666a9aaac1aaacab32d1d378c46319aaac2b32d99aa6aab06aab2accb447c6318c4d5561599222318c783c18c6a4425b83a91096c322548955148112a4a2924a292a441cb1121a0c4322548955148112a4a2924a292a441cba384b84c12,0x6303a927064218d1518ea4990c1111a14628a28924c1491225545209452548809011460c149a1a11110244aa8a4128a4a9101824046860c9260a48a3464ba28c3028c149a1a1468e0a2b34518c6061c18146868a8e8c182934342222048955148251495220304808d0c1924c1491468c9745186051829343428d1c145668a318c0c383028d0d151c84851a304040c8260a482380318182021c1a099182930524851c1d14631818644a912aa29022549452494525488107064308c149a2c1e0a4c1492147074518c6061912a44aa8a408952514925149522041c190c2305268b070e0545092240454422420c48418908624218a091122044328264504c88a4ac9,0x51451562526844460c10c248110228a2ac4a4d0888c10c1849022046851ab129660a4c24c24c018c6a4401c1c18612612495521498088912aa2904a292a44060c1118c460860e0e0c11022826450488144421084304218211a1a1451a3a3a292305247524c8431a1a1468d5894b34582934208c],
pack [0x4479b783ff7b6de3cdb826de6d11c49c49c2222389660284be6c1787076cc4d1111e1f5c9bcda2284fb441ca05fbb9c3bbeefbeeefbeefbb8efbeefbb9017fdfbfef3eff7fbf7fdff7fde1f7fbfdfbfeffbfef0fddc7fdfbfef3fefdff791f7fbfdfbfeffbfef22eefbbefbbbefbbeee0bbbeefbeeefbeefbb83c7dfeff7effbfeffbc8b137cd2072a12e63f9d1c488c76cc4c628ad0423c20c3b662447f78fef31425cd11ff7effbcc6123ffdff7ffff7ffe911fbffbffbfefffdffffdffffdfffa7effeffeffbfff7ffff7ffff7ffe6284ed1f5c60fdffdffdff7ffeffffeffffefffd3088fddc98c515a0f08f0f11efbeefbb924c111f7fbfdfbfeffbfef2,0xdffffdfffb7ffbfeffffefffdb8421fbffbffbfefffdffffdffffdfffb6df5c3eb84d1e6c79b83fbdb66a8b515ae3bb5c7683515a31e3c63c78fef3fbcffbf7fde47ffbfeffffefffcf18cb70c61f5c30c63188c515b861f5c30f363c7f79f5c58db70fae1f5c30c47f7b6c6231456a2b68e09b18fef6d879b188c515b366bde8211f7fdff7fdff7fdff7a5ddf77df777df77ddc10841f7fdff7fdff7fdff7a4208445ddf77df777df77ddc10e24844210f7df77ddc1777ddf7dddf7ddf7704430210847befbbeee22210841e0f0843ff7b6de0ffdedb7efffbffefffefffdffffdffffdfffb6d11425f37efffbffefffefffdffffdffffdfffb6dc1e6de6f13,0x21e1f5c3c285e6e0e087d70a13ed11c38230c309a6f3ef1fffbfffbffffbfff6a1ed878f3efc3c3111e3fff7fff7ffff7ffede287b70f84d379f78c1826dc1861456f3efc3c383079f7df830843c30f0a2b70f07030f1e7df8786223c7ffefffeffffefffdbc50f6e1f09a6f3ef18304db830c28ade7df8787060f3efbf061087861e1456e1e0e070f0e0c1fbb9b79bf9f7c61e6d0f0fddc6f0b8eede7dfcfbf0e0f0e0c210f0fdfff7ffdfffdfffbffffbffffbfff6dbc284f6f3efc1f079f7f3efc383c3830843c3f7ffdfff7fff7ffeffffeffffefffdb6f0a13dbcfbf07c1828ab5cdda87b587da85f350be6a179a85e6b8ed19a8b40ae3bb5c7768fff7f,0x61861fbb9bf0c4478f18f37a2d45b0c3f7737e1888f18f1e6f45a8b70e0fddcdbf9f7f37f37f36843ff7b6f0f0c79bf9bffeffbfef688fffdfffdffffdfffb78f11084478c787878f1145ae3bb5c76a2b46318c63c631e311c3c3860c1c1c19a3cfbc3eb850bcdc3c38307eee6df83e7df87184]]; let ends := pivots (width 7067) 15 baseCode; let startsPilot := (width 7067) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7067 startsPilot (fun x => ([ pack [0xffffffffffdbffffffffffffffffffdffbffffffff928fff3ffbfffff5a9bfbffffe77ffffff5fffffffffffffff274dfcdae17b9ffde3ca7ff500959dcc7e23307ef2c],
pack [0xfffffffff9dbfe7bf1ffdd7dee2fff8e4a3ffcffeffefffffffffff9bfbff5a9fffa77ffcfff5fff8ffbebbfffffe77dfcfedfabbfdffffffffd0297ffffffbb3efffbd],
pack [0x5fc37e3cfdb9ffffff01c01650723864a7cbc2de1929f2f0b78075f90ab90abc0fc01f5ffff5b47f0f43ffbdfaf665d78fc67fb35f8e7c315c502940ddd1da02ccef0c],
pack [0xf203880c7e0065950e23e39e3ff85c59f9c303cb167e70c0f2c538f66f166f162f1c360e321f0db8f73ffff567d0c771d4debefb8a377bfefe790217f6b7ffbb3eb5bbd],
pack [0xd805c38ec301f73ff01c01050003860a7c842141829f210850061f90ab90aa40cc0075bee3134770951df0dbab675dfcdee1791eb923c2144502900ddc1c20201410c],
pack [0x1e00e81670187c06024c7ee7b8d083d3f1b8c73a18fc6e31ce86cee3cf1dcf1c33f6779add6c46a80bee400e2015802000201e822347dc3581880002622381980ecbe91],
pack [0xeb27fffcb349eab9d4afa3fedbfffc5db3837bd6ff6ce0def5bff1a47f347f35bf2276ab63900dffff4bf7fdaff88134e4ba5c83bbc7fd7debfc0287fb7be39b1eeb4b1],
pack [0xffff5a393592f348e91febfadafffc59b1c77bd6be6c71def5af30002a162a17dc5a5140840052100c008002104682200824bfd0a42a1ebdea390003f222e39b12310bd],
pack [0xe0030008000000000003801824245c08480300c9061200c03241fdb8658065802f00200200000428050040002050e569104000008000000e7c280001d4a2662b32a5090],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 7067) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x202400000000003e2a00300000038fb80c040080000000044bffff0001000004080100000000603208000007fffc43aff1e0db7dffe0ffa637ff000000000007f185000070a00000000000000036e7f7e2dd7ff7fdffe0ffeb16defffdfcc4cc4f9fff98972121f7ced83e5ee006fdfe00800000041000000000153984f1f8000000000100000002000000000000000000000000000000000b0000100000000400000000000000000000000002000000000c49f98d1000c800580000000600030004a0c014a000c0000180000000004000600000000000000120894000000000019d20412000c00000000000000603001600000050200000000400510e000003,0x37cefcefcfdf7dc017e0000001fb7f3fbd67e7fda97bc9e77e7efb79cefefdf57ae7f7ecefcefcfdf7dc017e0000001fb7f3fbd67e7fda97bc9e77e7efb79cefefdf57ae7f7ef7c7b7215fffdbfbfdfece1fbefffe77fb7fbe77cfbe90d017e000000000001fdbfeaff3fdfe77fb7fbe77cfbe90d017e000000000001fdbfeaff3fde82dffbfdffdfeff7fbf77fffafffbfffbff9c4000000000002720000000000026109900000000000000000000126006005241210204000fd7effdffff7fff7f5248a44812009001048000184024000000000bf503400e414098340038150180320954000200700004a8100056000025c0a813fffe330000100000000c0,0x6dbe20dfdfcefd5dfad6df106fefd76bdefd6bdf7c41b7fbdfeffdffbf97e0ffbeaf7fefc001e0003fe8005f800000007f7d7ff97bfbfbf77bfffbfefc924c9321c7efb6e1efafe7fe85fc3efb7d41b7f7f9df9f7ff7a1edff7ef40f9f6dab3f3f605f80000]; let hi := pack [0xd6fe0000000001c0c08e000000047045d2dfd6000000003b14000030000003f3af80000000039fc1f600000000039c000c0004800000001008000400000100000e60781f0c1806000180007000c10000180000000000000000c0200000031b31b000006368de9600000001a018890001fb600000fbff6800000036f67ffe03afd00019aff7d0000260074fbd0003003cda0a4fa00031e8003cbb5fb82600001fdebfb40000000fb3da000003d0e3a08000f1b60617ff5f1245a3fff5fe78cc5c661b1a3fa3041a01cc0e300007831c2c030c013000000783008c3600b10088397442592c980618026000000f0600e00169bebfd703189a000772db2664091228,0x811010000000022e010402c1800800042980800568036080000008211000202810000111010000000022e010402c18008000429808005680360800000082110002028100001000040802000000000002120000000800000418800006822e01041010402c180040040000200800000418800006822e01041010402c1800400400002178000000000010000408800050000000000639800f300130000cd26730013001007066f04d800cc0060002600699109108db080895a80b02810000000000000adb75bb7ed3f69fca30111e72bdb3122699fb400002211a0180003184702fa73052001e009100f6c014307f58903600a1803040001c4366f0600000012e,0x418000003100a0052820c00000289400029400830008000000000000680e0000500000353e00000012bfa060280b070000800280000000800000010368000056000001060050080148000000820008000200000000520000010bb0000014c040038040058]; let ij := (mergePlanes (inflate 4907 1930 (minus lo hi) (lookup2 1930 7 549 8 [ pack [0x51],
pack [0x64],
pack [0x40],
pack [0x3f],
pack [0x16],
pack [0x7a],
pack [0x5a],
pack [0x5]] [ pack [0x91],
pack [0xce],
pack [0x80],
pack [0x7f],
pack [0x8],
pack [0xbd],
pack [0xd],
pack [0x2]] [ pack [0x2befecb8fb5bbefbbf3e3a64ffe7f75f7dfb7c977f05ff736df25dffc2fee6797df237937766ecaaffff72afb10382d7ff8df4a3c658f612454bfe3f4e75407050e7c62c7384221b4bf9ce03825862163dc365b1e3084bbe3e31639c2110da5fce701c12c310b1ee1b2d8f18425df1fc77af347b8c2dc40d2fffe58f71c39d18851ba5f9e3c73c58f71c39d18851ba5f9e3c73cf7f6f3f6b7feb7fd6befbffbbbfbbbffffffffe3f57ef77ddffc0ffffffec2e4eec4e773bd911de79438a27444447b40043f3fbaba3924984c90f9dac649dcce43a39249eeb0c990e00624904f218c2685649ff438006af925f9266ed0c0],
pack [0x1737ecbbfbdbbdcd1b28e4006fe59a1df9db7015f53fd761edc057dd3feec271fde03703fffffffffff1725c3103cebec383900ec5d3940edb873e2ef94aa079cffdbde9ca036dfe86657f03ceb862f4e500fd2762db84ae2def4e501b6ff4332bf81e75c317a72807e93b16dc25717c8b57eddf384f2dfa1ffffd3be705f291bbfe439f4e25ffd3be705f291bbfe439f4e25fff9e973f54bfd4bffffefdffbbbfbbbce767affd37ffef77ffffc0fffff3dcd5f15fbfafffbe89de79c3ca27c0040746400171ff01a10000808001ff060008e0001a10000e4100000000720800568c403a00003fff8007ffffffffffffffc],
pack [0x2bed5c6088497efb5b2821126fe1f6a96a8922496005810824892580c2c2103774e9d34f7766ecaafffef0aff0f3add7fb85ff5ec5f7b40efd27fe0f4e155c75b0efc5fbd2837e1aa7f801e3ad5fe17ded417f6f62df278e0e2fde941bf0d53fc00f1d6aff0bef6a0bfb7b16f93c707fbbafefdb3bdd3f8a9fffff7b677d9317f51a53fe0cc003f7b677d9317f51a53fe0cc002b7d6f3f2b7feb7fd2ba03c0888111039c9c50021f574a20ddf4003fffffe42e4eec4e773bd9104479038a274008070d800171fb54814924d2a4a19d54124ac2128814924e550244a00060000057e8413f81243f438006af925f9266ed0c0]] [ pack [0x420218b3a9a82d0b45809244b955d17fd242bb4edf82d622013482d6220134a014a4cce1426e8a13748b78282a0e07ff82d0fffffc000000dbff1c50050310bf800000000],
pack [0x21858832c0981b06c300ffffffff80c080000401b1032c000000032c000000a418cf7f7180718c038e70000005e00000012e0000000e000370e4e3b7ffddeb807ffffffff],
pack [0x1860061803e0000000000000000007f007cc001f0000001e0c31f0001e0c31ff8000000000c000060000ffffff8000000000000000000000320000002c200eb0072c024f23]])) (inflate 4907 1119 (minus hi lo) (lookup2 1119 15 194 19 [ pack [0x3614],
pack [0x13cd],
pack [0x6eda],
pack [0x0],
pack [0x1940],
pack [0x63f],
pack [0x1500],
pack [0x6aff]] [ pack [0x32a0e],
pack [0x258c9],
pack [0x1b89e],
pack [0x0],
pack [0x7fcc2],
pack [0x5e2b4],
pack [0x7080],
pack [0x20f4b]] [ pack [0x6ffffff3fffddd9fef7ecb76e7af7fb3febbffffd9ff5dffff3ffdbbffff6efffbfc0000e07600d000003c381cfff9c990c9ffa3e66fc8a1106fdfe03e87182898606078005c4740e03e7003a79f62c03f81c78000079181833c00d300829000a400240dfa74ef025d1e2060e187af00143f80876303805e3b596bff3efde6b5afefc3f79c3c6430f0ffff7f],
pack [0x7e77c577df757b90d177ee3467f807ca37ff8fc7e51bfe4723bdfe7a3773928d8fcc0000f00e03f860807ffb84fffded9acddff2b6080ee11073ff003fc6fefcd101e180347c9807083e80d5e87fe840078007c30c37b18194c01fecb3a3e03ffb47fb57efbf400d80602fe92fa8d30cf83f80938c4bc05e83fc0fff3e3c6600000800f19c0d7fbdcfb7af94],
pack [0x7457457f1e527be011d7febd7ff8874c07ff0f87a603ff87c3c5f274077c9d018f8b1c70f00dccfe1fe4c7e7e799ef3f6fb7905cbd90375fe0f23019f7fbffffe8606078005c0300003e7003a79f654c0798078000079181833c001300029000a40024087a74ef025d1e0000c007ae00123f83876303804047fe9ff0cff3994a501807ce600c1d8cfdfffa00],
pack [0x4807e7793e9c9888311e523c6708070004338fc7800218472347f03003f00000830c000000070c000364b83c6400ea100403a8010067002310c040413c37ffc31e01e000007f4440e03e0001a01f6040078007bcf3cfdf81eb8001c000a3f000fc007c1fffffe00fc10020e0238cfbf311ff80ef6f37804039fd6ff00e3000058665b8c004069d8ccffffaa0]] [ pack [0xfba7faddfbbbea5fee0f801b73877f80019a2a9221140000],
pack [0xfb87a2dd28a0aae0306180048c23fffb8001956d80680fff],
pack [0x58025f28a0aae03070607b0004807b819a2b13fd97f000],
pack [0x4101001c031800a79001801b74792a803e64142c02ebc000],
pack [0x3800b8000000000000000000000]]))); let yx := (inflate 4907 1119 (minus hi lo) (lookup2 1119 15 38 6 [ pack [0x27ac],
pack [0x4304],
pack [0x3fff],
pack [0x4000],
pack [0x1d18],
pack [0x4f5],
pack [0xc90],
pack [0x732d]] [ pack [0x28],
pack [0x3],
pack [0x4],
pack [0x3b],
pack [0x3],
pack [0x31],
pack [0x31],
pack [0xe]] [ pack [0x4ffcffc7f655879ffffecb62e7bf78bbfaf8f47c5dfd7c7a3f390ddbfc4376ff7e00000c4c000360608007029b6610cefb7dd7a27a1ffff000002f0003010030c9981f803f80fc475cf9ddffdd60fffff9fffe430c37b1ff9461582c8a5c0ffc00fe00e0000019f022f3dc1f5871000cfc017c1090c87fe1b9496b03010261278e65840983c5064300000020],
pack [0x43ac3ac0f803847fe187efe7ffffffb7ffff7fbfdbffffbfdf3ffdbfffff6ffff2871c0c3c7ac31e600038f90499e9010080280d05e7000c10325f58c8c5fecc18660052b000405743307fc380600280f807c00000079018038019c082a0700c1c021c1f91c3a001c1002ce02b8c19003c0080046f00001e38a5650f300c66240e6000319d0479bc0f005000],
pack [0xc50c5070ffe03e01fffae8519f88f0c0fef8bc38607f7c5e006f0640fbc19038c0bfff34384f0679c9b07028400e80c0a05b00d31e0066c2f01a05ed70b0030e800002d700043efe0305dc387e062803981c60000000000003ffe13ff1c05cf030b830000000f701c1fdf00dc030400060000800000000038496b00c0c19824086003066000040030000000],
pack [0x1a800000fafae0401f809000bec0a008005f605000400100d0004030170000c0c700300600000001b6610c2f17847a24a1ff991e04d80a0340b00002866007fc00003b8a3007f0207800000c0060000000780180033e0004c1c05c000080000000009700013d00050010000280003800000001e4602910f300c66d8779a4031993860300000055f]] [ pack [0xc7145f81],
pack [0x104304147e],
pack [0x2c00000180]])); Veto.mk 4907 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3c7d5,0xc701,0x3c753,0x20000c],[0x20c780,0x7ffffe,0x0,0x1],[0x81,0x20c780,0x5c3880,0x23c775],[0x7bc7d1,0x58000f,0x5800a0,0x4380e],[0x543808,0x2007a1,0x200781,0x5c382a],[0x200723,0x5c3880,0x23c75d,0x5c3882],[0x5cf82e,0x30051,0x7cffae,0x30051]] [59, 61, 62, 64, 68, 69, 107]) (let caps := (lookup2 1835 3 273 14 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x449],
pack [0x825],
pack [0x1c],
pack [0x1c7f],
pack [0x0],
pack [0x25bc],
pack [0x810],
pack [0x208c],
pack [0x3ffc],
pack [0x80]] [ pack [0x18430841421e0843844e4403aabd116c82644a1ff6e8819fe89488830a867fa252220c2a2e14456bf8204a8000065afe0812a00001bfffff000100fff000001dffff108005000100f1e3dddba3c3d103c908bb6e3b376e3a89fb83e3f066adfd5f37ff0080408ffe02098267ffe282819fc0002008b7ffd089ff88422111ff0226a081f81004801003fff820a000a001106580542eb0b86a0003ffffffffe1043f80100043e000021f1fc40878043e0002043f1090488fc040885f8000879c55c78cf1977ff000003fffe00000000007fe000000032fffc0000000000ef83afff102b7f031b],
pack [0x6c0d813033810e64566fe78ffbf0c1446004c300f7f8f80838b78f00030020e2de3c000c44003c000134ff820a7000004d3fe0829c17e0019a0d00003b0d98020001f8cc07180d00001002006dd819906d0afc30053ca10031f8010185b7008d1db8008482408fffe799e667802282818039a62988a0001889004c62311000aa24000808983cc05098000524b204b205100240210e0f02ff76b27f93c9f20d8400d870304011104201181c080084118c0e0401f391c88824c188000000850000000019d0400420056000042401080001011a044080600008482a1000030410f00b02963031b]] [ pack [0x190f933001c1e0eb190efcc07e17f0c200000000000000d01c42945400200206b8481],
pack [0x1fe6800000008007400500ffcff0dc00000200000000083bd6b801100000bf4780],
pack [0x200000000001e800200210308007ff00000000000001cfbc400000020280000],
pack [0x940070000300800000000000000000200000200000010000000]]); let marked := pack [0x3aaa000400000400000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800013400000198000080260080193000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000400000000020c0100e00000000000000000000000080000000010000000000000000000000000000000000000000000400000000000000000000000000000000020000000000000000010d000001620000]; Trim.mk 1835 [caps.take 5,caps.drop 5] (inflate 1835 1176 (pack [0x6fbdf7bebde1f7fc7bb3fffc5552ee937d9fb5e0091ffe68176bff7cf779a05daffdf3ddd1ebba9407dffd7ffff9a501f7ff5ffffe57e001fffeff003fffffe20001fffffefffeff0e1c22247dfc2efc36ffe491c4c891c576647c1c0f99520aa4c800ff7fbf7001fdf67d98001d7d7e603fffdff748002f760077bddeee00fdd95f7e07effb7feffc0007ffdfffdffeef9a7fabd14f47fffffc7392c9121ffbc0ffefffbc1ffffde0e03bf787fbc1fffdfbc1ef6fb7703fbf77a07fff7d63aa38730e68800fffffe0001ffffffffff801fffffffcd0003ffffffffff107c5200efd480fce5]) [ pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7fffffffbffffffdafff7d8fffffb7fcffffffffffffe3f3ffc7ffffffffffffffffffffffffbfffffffffffffffffffffed9ffbbffdf0fffffffffffffbdaffffff4a5fffffffffffffe7fffe6],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffbfdfccffe0ff800611ffffcdff003dfc00ffcfdfc00ffcffb1ff991fff11ffe647ffc47fffffffffffffffffffffffffffd924ff1fc03f4ff3fff415c3fffffffffffff5ffffffffffffffffffffeffff493fff8cfffffffffffffffff6fffffffffffffffffffffffffffffffffbffffffffffffffffffeffffefff7ffff53fffffffffffffffffe7ffed7fffd7fd7d6f3e],
pack [0xfffffffffffffffffffffdfffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffbfdfccffefffff0e11fdffe97ff83dfff0ffcfdfff0ffcfff1e4f91e47f1f93e4791fc7fff6dfb3f7ffdbfdfedbfb6fd97d924fffffe3f6ff3f4f45dcbbf5f5dfffffc71c6fffffffbfffffffefff6101e93d27f87f7fecffd9fc6507ffeffffffffffefdf7f6eddff3cfbfdbbcfb7dbeddffffffffff9bafbbb9f0f7ff6bf3efed7fdafc9f53ea797efed7fdafcfe7d78fe],
pack [0xc0e06037fe1e5ef7ffec62403ebabfe2f77f21322f77f213005e3b7eefbefe0edfbbefbf929ffff7c7e1c3c77bffdffffbf867cff8f73fd7f41c1fffef3ffffffffffffffffdffffffffffffffffffefffe5f0bfb8ffdf7ffefffeffffcf07bfffffffffbfffffffffffffffffffffffffffffffffffffffffef7feffefefff5bfffffbffd770fd5fb67fffd7bffd77dffef3f],
pack [0xbfcfbfffbffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbfffffffffffffffffffffffffffffffffcfbffffffffbfffffffb7bdfbfdf7d38e371b63622346dc6dfffedfdbfaefbdf7bfef7effdffe987b8eef6dbbf1daffffffa88ebb77ff63b7fffffaffefd9269b7ffff7ffff2fffffffffffffffff72fcdf9ffffffffffff7fefffff],
pack [0x5f7fffff7ffffffffbff3ffff7d7ffff6bfffffff6bfffffffffffddb7ffbffff76dffefe944da2ec4da3760309b4a6d176dbeff5febefb8f1fffb1bfedcc5a5b6defdffffffffffffffedffefdb35bffffffffffffffffffffffffbfff7ffc000000004db64d2d1b666d36ecb6db6cc365b61152b49556e4556c470ffc31b5ac30368c6d6bffffffff830368c6d6b8396d7ff],
pack [0x2fd7fbffd577a73bffff9fafefcfffddffffdedddffffdeddfefdffffffffff7fffffffff4eab75deab76efaad56e55baefffdfb9368eaf7ffffffffffffffffff2952abffff9556ab6ffffffffffffdfffffffffffcaa95b52b75bffffefbfffffffffab6f2a9bb6fffffdda6dffdeb6d36f4cb96ffbedfffadffffffbfffffffffffffffffffffffffffffffffffffffffff],
pack [0xdfeff7fbcaef50877fffffdffffc3bfe9477ffffe9477ffffffffb66e9b8effed9ba6e3bffddfeffddfefff57bbfdeff7fffffffefffffffffef2feffdfd6aeaee94a957aebb4b2d96dcdb4cd9b75b7beffb6f6dd77a594b7296eb7fefffffeb77bf6efdffedf7f7ffffffffdfffffdefeffebbf7ffffffffffffffff5f5adeff5b5bd6b7bfefafb5eff5b5bd6b7bfbfabbfd9],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1835 52 (marked) [ pack [0xaad0400020],
pack [0xfff7d7ff7c0c7],
pack [0xc92285057c086],
pack [0x361d7a8a00061]]),(inflate 1835 52 (marked) [ pack [0x363fff8f7c0e7],
pack [0x18780000061],
pack [0x36dffffffffff],
pack [0xc920000000000]])] (inflate 1835 52 (marked) [ pack [0x7000000],
pack [0x717c080],
pack [0x18180083f18],
pack [0x17c080],
pack [0x0],
pack [0x0],
pack [0x2400600000061],
pack [0xdb2502fa7c080],
pack [0x36ffff8f03c67],
pack [0xffd7d78e8335f],
pack [0xc9eaad0480f3e]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 659 54 (pack [0x28800808202800200198006602000a000a00000000000000000800a0004000a0000a00020000000000002002000000020010004000009c02000000000000000000000030c0100400000000180000094002001]) [pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffff800000],
pack [0x3fffffffffffff],
pack [0x7fffff],
pack [0x3fffffffffffff],
pack [0x3fffffff800000],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x7fffff],
pack [0x3ffe00fff00000],
pack [0x3fc1e0ff8fffff],
pack [0x1f007f0000],
pack [0x3e3fff000fffff],
pack [0x708000],
pack [0x1ffff00006000],
pack [0x19c000c5fe0],
pack [0x381300600000],
pack [0x398660be1b7f1c],
pack [0x35f54af9e2a4d3],
pack [0x2510008a],
pack [0x12881227],
pack [0x2f6aa5cfc5897d],
pack [0x1edfff7fb7e7ff],
pack [0x7fffff],
pack [0x3fffffff800000],
pack [0x3fffffffffffff],
pack [0x3fffffff800000],
pack [0x7fffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffff007fe000],
pack [0x3dffffc07ff800],
pack [0x3f8007ff],
pack [0x3fffffff800000],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff],
pack [0x3fffffffffffff]]; compactArchive 11 659 [rows[0]?.getD 0,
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
0,
rows[15]?.getD 0,
0,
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
pack [0x1a0000018004000000000000000000000000000000000000000000000000000001ffff00010000003ffffc0ff000003fffffffff0000000008200fe3ff80000007fffe063ffd800],
pack [0x68000001800400000000000000000000000000000000000000000000000000000000000000fffe000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x7e0005c79f18001800960025f040024003fffffffffffffc0000007fe03fc07ff805ff81ffffffffe0001fffffff0000fffe00000003ff0ffffffffff80000fffffff017dff01f007ffffff40001fd2003400],
pack [0x100023f1cd00000008800238800060007fffffff0000003ff07ff9e1e3c381f07e3e079fff800001fffe0000000fffe8009ffc00000400000003e0007fffffe00000fe01e000000000000000000000000000],
pack [0x7c000000040004000100000020002000000000080000020087e00000000000000000000007ffffc0001ffc000000007fe0000000000001ffffc00007e00001ffffe01000000000400000000000000000000],
pack [0x83f9b0400bffe3ff00ffc0441ff81ff87fff0007ffffc1f8781f800100040004100004000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000],
pack [0x7fffff6c83e0001fff77ffdc3ffff9fff98000ff8ffffc3fc7ffff81fdc3ff80fbde1ff60000000000000002000000010016003fffffb08e000001fe001fe0ffffe01fefe1e01cff9ffff00bfffffbdffefff],
pack [0x7ffffedbff87fff00054001401000100007fffffffffffffffffffe0028002600028000b0007fffffffffffc000000018017fffffffb307000003fffffffffffffffffe0001fe00000000fe8000000c0003ff],
pack [0x1f8607fffefffabffebfefffefffe000000700003fc3ff8007ffffffffffffffffefff800003fffe003fffffffe7fe9ffc00004cfffffffc001f8001f00001ffffffffffffffffffffffffffffffffff],
pack [0x1c2000000000000000000000000000000000000000e02600f01c0e18200000807000818c3c008003413f800000000000810e108c04100018001c000e0f8000043c11338],
pack [0x1c200000000000000000000000000000000000000000000000000000000001f00c0000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x77f800602fbfe79f01e7c040231823186000c04f80022000867be100220270800400001c15808e338996120000604c00017b43f0400779307c39e5c75f5c74c98c4b9a080dd7fc73f859d67f0bc433df2a6],
pack [0x400000000000000067c100000000000000000000800000000017049800005898f8a5c2a70400000000000008c63811120000000a54a200000000000000000000000000000000],
pack [0x54004002f278380858aa162b6040ba40ba1c04302003191000000600801100004000000002380000004fe0000000000000004f8008f42da400002286081061460000002104000200220400104080000000021],
pack [0xc21b40008470024000900400040004103800c000080012041e19052c000082229134a000000000000000000000000000c22800422c00200000000000000000000001001010082410200102040200000000],
pack [0xca1768040224c01200048002003000305b76aa01624802842557020004218101022a21d98a8e254a356a7c0c7fa3ff0ef0903383000000431b564a9eecb3ab52f5f660409be06108c10521182193cb28c55],
pack [0xa90ed8000152a36f00dbc1be9acc9acc006c010818388812100048094095c40490870501f86d12e132c10463671b16ede005aa621000003fffca26486269160fe0e1202040a01880308080061000809c04a],
pack [0x7ff7fe07fff4c97ee1ffb87e0375c375c3b6dd57f4d5fffffffaebfffffffffffffffdfeb743dbffc4e02fff5ad11681db3e001d5ffffc8eead6e69e3df9e74e3fe3f0effff66c5784afb2e995f77bce66ddf],
pack [0x7f94ffffffffbffd9fff67ffffef3fef3fedbbfffbafe7ffffffbcbffffffebfffffffff6efc37ffffdff0feb5bfedffb7ffffc4bdffffffd5addd79f3a79eb9f03f1fdfffffffafff5fff7eebfeff75fffbf],
rows[31]?.getD 0,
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
0,
0,
0,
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
pack [0x7ffffe07dfdffffffffffffffdffffffff800000000000000000007fffbffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000001fffffffffffffffeffffffffffffff],
pack [0x1f8000000000000000000000000007fffffffffffffffffff800000000000000000000000000000000000000000000000000000000000003fffffffffffffffffe000000000000000000000000000000],
0,
0,
0,
pack [0x547b81fe9257c00fe0abf82b247fc27fc37ff8ff6fffe3bbb6f79c79dbb3b77ce7bf9c6fffc7ff003ff01fc3fff0ff81ff1df03fff06eaefc0003df9f79f9ef9f01f1fdf7dde1effffff8feffff1f7ffe3fc0],
pack [0x847e0060283fe01f0007c0420038003800040000001800000063800040008000000300003800ffc00fe03c000f007e00e00f8000f005003fffc206086061060fe0e0200001e00000000010000000001c03f],
0,
0,
0,
pack [0x7ffffe4fdbdffffffffffffffffffffffffffffffffffffffffffffdfc3bfefef3c7df91fff800ffdffffffffffffffffffffffffffffdfecf78ffffffefffbffffffffffffffdffffffeffbfffdfbdfff3ff],
pack [0x8479b060283fe01f0007c04000380038000400000018000000638003c001000438036e003800ffe00fe03c000f007e00e00f8000f0070130870206087061460fe0e0200001e20000000004000004201cc3f],
pack [0x7f7b87ffbbf7c01fe0fff83fbfffc7ffc7fffbffffffe7ffffff9c7dfffbfffef7ffdcffffc7ff003ff01fc3fff0ff81ff1ff07fff0ffafffffffdf9f79f9ef9f01f1fdffffe1fffffffeffffffdffffe3fc0],
pack [0x7ffffffffbfffffffffffffffffffffffffffffffffffffffffffffdfffbfffef7ffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffdfffffffff],
pack [0x7f7b80079bd7c01fe0fff83fbdffc7ffc7fffbffffffe7ffffff9c1dfc3bfe1ef3c7dc91ffc000001ff01fc3fff0ff81ff1ff07fff0ff8fecf78fdf9f78f9eb9f01f1fdffffe1dffffffeffbfffdfb1fe2380],
pack [0x7f7b87ffbff7c01fe0fff83fbfffc7ffc7fffbffffffe7ffffff9c7ffffffffffffffcffffc7ff003ff01fc3fff0ff81ff1ff07fff0ffafffffffdf9f79f9ef9f01f1fdffffe1fffffffffffffffffffe3fc0],
pack [0x7ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x7f7b87ffbff7c01fe0fff83fbfffc7ffc7fffbffffffe7ffffff9c7ffffffffffffffcffffc000003ff01fc3fff0ff81ff1ff07fff0ffafffffffdf9f79f9ef9f01f1fdffffe1fffffffffffffffffffe3fc0],
pack [0x7f7b87ffbff7c01fe0fff83fbfffc7ffc7fffbffffffe7ffffff9c7ffffffffffffffcffffc7ff003ff01fc3fff0ff81ff1ff07fff0ffafffffffdf9f79f9ef9f01f1fdffffe1fffffffffffffffffffe3fc0],
pack [0x7f7b80079fd7c01fe0fff83fbdffc7ffc7fffbffffffe7ffffff9c1ffc3ffe1ffbc7dc91ffc000001ff01fc3fff0ff81ff1ff07fff0ff8fecf78fdf9f78f9eb9f01f1fdffffe1dfffffffffbfffffb1fe2380],
pack [0x7ff8000003ffe3ff00ffc0001ff81ff87fffff87fffc000007ff800000000000000000ffffffffdffffffdfffffffe7fe1fffffff80001ffffffffffffffffffffefe0000fe0ff9fffffe3fffe001ffc3ff],
pack [0x400000000000000000000000000000000000000000000020004000108002000000000000000000000000000000000000000000000000000000000000000000000000000000010000002000000000],
0,
0,
pack [0x547b87feb277c00fe0abf82b267fc27fc2fff8ff6fffe3bbb6f79c79dbf3b6fce7bf9c6fffc7ff003ff01fc3fff0ff81ff1df03fff06eaee3ffffdf9f79f9ef9f01f1fcf7dde1effffff8ffffff1f7ffe3fc0],
pack [0x54fffffef27fffefffabffeb667ffa7ffa7ffcff6ffffbbbb6f7fff9dbf3b6fce7bf9f6ffffffffffffffffffffffffffffdffbffff6efee3fffffffffffffffffffffef7ddffeffffff8ffffff1f7fffffff],
pack [0x54fffffef27fffefffabffeb667ffa7ffa7ffcff6ffffbbbb6f7fff9dbf3b6fce7bf9f6ffffffffffffffffffffffffffffdffbffff6efee3fffffffffffffffffffffef7ddffeffffff8ffffff1f7fffffff],
pack [0x54fffffef27fffefffabffeb667ffa7ffa7ffcff6ffffbbbb6f7fff9dbf3b6fce7bf9f6ffffffffffffffffffffffffffffdffbffff6efee3fffffffffffffffffffffef7ddffeffffff8ffffff1f7fffffff],
pack [0x54fffffef27fffefffabffeb667ffa7ffa7ffcff6ffffbbbb6f7fff9dbf3b6fce7bf9f6ffffffffffffffffffffffffffffdffbffff6efee3fffffffffffffffffffffef7ddffeffffff8ffffff1f7fffffff],
pack [0x2b0000010d8000100054001499800580058003009000044449080006240c4903184060900000000000000000000000000002004000091011c000000000000000000000108220010000007000000e080000000],
rows[41]?.getD 0,
0,
0,
rows[42]?.getD 0,
rows[43]?.getD 0,
rows[44]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 56 58) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x1a60f2982ec31254512a4e6445089e30c495144a93dcdd8282882c60a5552ec90221d69451052507ad28a20a4a0ed016e0ab4a49d911444d6824564451135d3244a911d91011069310ccb2408853049d8cc64142224a864127289d488d0620c0c4a92955050a252aa549cb49090ec880883648110a6108850213ec14aa86982f309494504270084f5a8323682466221410c76440441b240885984a4a28213bb3cfb6da131b6db42636d42475a6310a4c35b165842b8ab15482cb48242e7110644368040cb4542c8854909ad488292198d100840832d0b2d008190c4420810048104089083b19890289d688405220c94521488c20d1210682896d0422244c0e25,0xd902011006c88088376953ad510a50e6b54429439ac621430bd6a94852a1f6044a1a40ed4a290ca15964692ac88a226988850431da48487d811286903b528a0ca156aa64328ac000921111089480015da8aa745ad85d536a9629a5536b64b527ad4aee6e5165e2344cc452345db64b5265c8a36b55290a54396c96a4f9994a24a430ed02436a091968245ad88661cc88a113c68624a8a2549cb05b4ad6a2b688240da2090361892a2895265a09163431254512a4e5d4645544ec880883ad920690cb24088572ab430620a432497b9bb05051058c14aaa5dcaad0c8602885310643114e2e6b46190a46176440441b240885ad28a20a4a0fb052aa1a60bec12a,0x5ca72eb55cba3da87645274eb94e5d79df4eb94e5d6cd4fa71ca72ab8aba71ca72ab4625b4b71147696cb62da5b88a3ae9ca75caa75ca72eba98dcaaa7aa9ca71caa71ca72ab521125149b0081b0bad3468a149a1dcaacdb16cb68121b62e9d729cbae972ed474b716c040dd14351572ed4729caac44b6a3a5953aa3954e396e55630b5146b616e8a1a8ab62da16e2dc28e711d38e53955c2a4d8586404911a6404806c80900da0486a4d861012488d85b42da0486da04874e394e5570a9368121b0b6440441a936d2ac5b4b601036cca130d72ea4db64a29392a1ae228d62dc451d85b6650986b64a2936a5141942ac4021020da04861924080412423300010,0x7ded3e7e345e9dc695f6a7dc451ac5b88a3b2d85b0b64ab528a1286b6650986c68bc489a8d891351c4374588d456f0b65b16cb696f28b1da5b4b8d178913051da2ec890220ad4a2c0ca15ed994aaa5d45ad615da9145289b6a4514a26da4424358002016b49c4e454149382da36411481645099806262a8501063b0ab115b0ab5228a5136c2cb4a57ad295d85b0baba9a228526876d22121ac00100ac15ad27139150524e0b68da3605916601898aa140418ed22121ad2090e618aa28218ed2090da4121bb1b46b17ce2b131d4a888b1da02f3adc4aa4f9ed22121ad48a2944dba72225488d8d10a98c51caa8c4a134215318ed41090eda44243591204416ba7,0x21a176d30d4b7790a8b644f5a16ee48d4b689d85b52f6364eb22b65d6c8ad94b2ac158d0046596c2d82d85b055884408416b52448814920c85891310b4eb94e5d5d2e5da5d38e53955c2a4da5aa9ca71caa71ca72aa5484494526c2d8040d92d92db3284c35a442436345c38a3445b14688b6244d628d2345d628d2345d22892244d22892244e4a86b820d0bb441205644110ac0205ce4488819220ac00100b5a922440a490658040d82ac00100a1428548a248912522892244910a914491224d3ae5397579ded2acb696cb616d994261b14688b5628d2345d22892244c8ad17a75ca72ebf3be9d729cbaf66a7b2db35dcb74bbdb4ecbf65dfcbef2ef2eeaa7a,0x5ccc5514431ddb2cb7accf5c10d0bb6986a5bbc8545b227ee48d4b689d8b4d497293b2da2db151a76162130a24a8c89ca4ee5b6886e5d6e57617726f62c9c907654b64cebb659bd667dc10d0bee48d4b689d80819893d894641c4262161904431098c2222131a223694935a4487998aa28863810c7654b64cebb659bd667c000904141480013dca74b6c5da824652492e662a8a218f790a8b644e9a2a53c6cd5abde63b79debacdd3eca96c99d704342f790a8b644fdc91a96d13cb44eca96c99d76cb37accfb821a17dc91a96d13cb44ec22dc10d0bb6986a5bbc8545b227ee48d4b689c4263088884da2d34514ddb2cb7accf5b2d80819893d894641e483b8,0xe20aa8998d424534c942898634d3250a2618d8d24522344412a1245129321a529139104a84a51526592ac15a99b315289998312a2820c769299854139a2a218e692b4a49ad2da5b4890ec2d85b008065a4aee4d948c42861736443107598a89ccc5514431d8b6949358b69121d85988850431da091884c2892a3227293ccc5514431da524d69121e662a8a218ef2ed2ad2926b8bb2a5b267585b0bb937726ca4621430b9696ed966f599f704342ed674c1e3a3b7790a8b644edee48d4b689d952d933aed966f599f1098c114884fb92352da27654b64cebb659bd667eb6a2a8a9a8bf729d2db17714d804036824b998aa28863b01033127b128c83b5048ca492,0x68ccbbb04a310771146b88a34350916388d112552452526871391255294a93596cb672935243718ea51a332eb88a36618aa28218ee228d9906362aa541263b88a376094620ee228d7114686a122c711a224aa48a4a4d0e27224aa529526b2d96ce526a486e31d4a34665d71146cc315450431dc451b300c4c550a020c771146b65130d9862a8a0863b76e54deb33d8dc555c53565aaa93533cc315450431cd3250a2618d1aa239862a8a0863cc315450431dac4b4baeab896ea676350914d3250a2618d34c9428986363491588d112ca94914ca4e8694ac4e44b2a5294d49d74bb85ea66ed7ca67660c4a8a0831de4b6618aa28218f30c551410c7691090cba8,0x2d944c36618aa28218ee228d9862a8a0863bb72a6f599ec6e2aae29ab2d5549a99e618aa28218e8ec5b16dc4b526b2d5318d616c2ec6714725189515262a631aa98c6a486a31a118d246c58d24634918d246c5b16c59826d944c36618aa28218ef62cf6f79676d944c36618aa28218e010c776e54deb33d8dc555c53565aaa93533cc315450431dc451bbcb3b71146a6b92b59828c71c468892a92292934389c892a94a549ac2edb72936a4d0c0a05c63463a94],
pack [0x5b3a684eb795c9263cd9a6d329674ce572498f3669a76ae4c4e4b6b93e6e37a0a6959cc61c9531d3398c392a63a7bddfb6fe2334f4ca73a7c5737d329ce9f3d9a9daeaf59d35d6748ab9e829a57612b894a36a699512e34ceda54c832a92b5657266849363479b1d93349ea69ad7ace9aebd0534aecca64919a9dad8dc944eb76b426491353426a6301213c1226d5124adabd674d75e829a57b5a132489a9e6bbbecaf36bfd95e6d7fb72ee736359a6d7f5dcf77feefedfd3b9eef2f7bdd9e7777c6e5d9e77ffeeef4ddb386cf29bb33a5d5cf7ba782e788cab35a56b2eb72db34f79f5bb1294d5a999ccc74d33ac400441018a4f77fde83897d4436345d5e35,0xb6f3aba33b37ace9aebfcd5f381cab1e4ce072ac79358b1185cd9ccc74d33aed68b251357b6bbb9dbb7acaa55fa6539d3b54492b6af534d6bb5a2c944d5edaee9dbb7d892e765bc832a305948a7290657f6f8924dbcecc6ac3064e946afeba6edb39abd3b49dbefbfabe569ea76feba6edaf35ddce198e9a6753d74ddb7775b255736d79d77bc15cd3c573738e573cda652ce99d2b924c79b349eb7e2f9c3afdef2fbf7bcbefcae4931e6cd2f15cdce95c9263cd9a4f3aba33b37ace9aeb18414c4a9e829a5724cef5ab92ef5f7db4ed5c989c96d727cdc6e355aa5cb24e46ae52e5ea5bb4d6ab2e9cabbbd674d75e829a57398c392a63a76b6372513adfac12,0x49324ce74933bf6bfced7f24926499ddff24926499ced6f9249324ceeff9249324ce76b7eefdfbffddfafcbf37edcbbe648924939249224cea9cdcaea7e648924939249224cefbddeffefedcbbe6f39b66ef34dbbc933afe5fafcebbdfcbe4924c933bdfff9d77bd5f9aeef5dd7df7fffc824c923946bcebbdc492412724126491c34b51c6bd5faeebefbfdbf5dfbbf7bfffdfc924992677bfff57bd74ddddbd74ddb7ae9bb6f3aef7fffbc9d3aeeef57e6bf3aef7f3aef724126491daefbcc939e2fd674d75efbfbbf97e6fdb977deff37dfffffffffdffdfdfbbfbf7ffcbf6e5df37ef7f9befffdffdfdb5dd3b76f97573deef3aef6f5764e8f5773b66ad31,0xb77797b6b77eff56e7bbbb77efff97edcbbebf37e6fcefedaef36efef7f9befd6efd6efeffa9db5dd77d77ddf7dfa2fd7e5fafcdfbbcbdf37e6faddfa9db4ddf2bfacfa6bafb6bbe9dbb7dbdffb2d6e4d15bb6f67ae9e74fd9eba79d3f53a6b5f53a6b5d6ab65be6e5956eb7ddf1aadbbeaf6bb6fd4d5c991add5eafecdfeafecf5d3ce9f8bd68d6f5a35bf17e2f39093334524e27a9d35afa9d35af95f5aad96f9b9655badf77996efabedbf53572646b757a9d35af9b49ced7532495b579b49cf36939eeb7a6edbdb7ea6ae4c8d6eaf7bbeeaf6a39a76fa9d35afb3d74f3a7e7d9d4ed757bbdf9b7a956dc9ab2b6f5b36f5782a88c4f53a6b5f59f4d75cf92,0x6bef7c495f3a6cad65aabd7def7dbd565aa7af37e0bed553ce3afd79ccebf5debfb5f3a9d5cf5f8bf2bf37e57f4c769a75ce1a64ed34d3a9ffa9db5df24926499d7bfff77c904992476bbef37e648924939249224cebef77bffbf9bf6e5df3bf3bf7bfcdf7f77e6f7eb77ffaeb777f5d6eefea76f6aadeb67f6aadeb67f6aadeb67f6aadeb67f7eefea74d6bedebef7c76b9ef9d7777be6ced3df3afa9d35ae70d32769a69d4f6e5df2bfa9d35affffffdaab7ad9ef6aadeb67b5dfb556f5b3dc924992675dffbbfafcdfafcdfbdfe6fbf5d6eeff6aadeb67f6aadeb67ddf95f9249324cebbfe4924c933a76b7ebf3b7f6fceeebde5f75d774eeb9bb9bbacf2b,0xbdbab9653eaf3ddbaf7bbbf5b5f7be24af9d3656b2d55ebdbd565aa7af6f7a74db6debf5bf959d3bd5e35653924c6e769a797fecf7b79cd5fd5ec95edaa7a4ebd33a73a7e7bb57bdddf5b5f7bdbd565aa7af35ddb257b56553ac6ac35e715d4f1ab0d3aa35772eafc4669f5af7bb7572ca7d5a4fabd33a73a7e7bb57bddde355a8d2752c6ab7f7925be7cf05736b4a55edd5cb29f56cad65aabd6f3b95fdd9d4e7732afcdbce3ad9efa674e74fd6d7deecad65aabd7b7aacb54f5a53d7a674e74fcf76af7bbbeb6bef7b7aacb54f5a53d7b6bf5b5f7be24af9d3656b2d55ebdbd565aa7ac6ac34ea8d5f6bde7757f3ddbaf7bbbf0bf35ddb257b56553ad275eb,0xbd86766bbb395f6dbdacbb7d5db6f6b2edf57bb174aaa76b092b174ca696763e556fac24ac7cccd2f2bb95d8d576b4b66bb7aab2cb5eabc6bbb795afb7ca9f56c57e2334fabf57eb5ef7abf57eb5ef6b52dd92bad172b4bda6cb2aaebfb72a7dbab9653eaf2fc4669f6fd6bdef57b56596beaf15cd8d594e4931b9da69dbab9653eaf119a7d6bdeedd5cb29f57abf8bf88cd3eafe99d39d3f57eaf64aec95d68b95a5ed3ddf9eed5ef777d6d7dee743255b19aa6cad65aabd7fdbd565aa7af4ce9ce9f9eed5ef7770a3052d2851f6f5596a9ebd33a73a7e7bb57bdddce638e5ad8f9fde496f9f3cdbf5af7bc5733b7572ca7d5e6bbb64af6acaa75e0ae6d694a,0x4ea8df6eb2aaebcebbbe75ddcece57eeaa9da927174d4d39d56fa9271f3669f5fafdeb6dda7be96e3553aa37e75ddedf572cb5f579d777b6fd4d5c991add5e75ddedd6555d79d777cebbb9d9cafdd553b524e2e9a9a73aadf524e3e6cd3ebf5fbd6dbb4f7d2dc6aa7546fcebbbdbeae596beaf3aeef6dfa9ab93235babcebbbedebef7b7d5cb2d7d5fcfbbabdeeefbbfecf6a99532e7cece9dbeae596beadb6f6b2edf57726afb7d5cb2d7d5dbeae596beaf53a6b579d6f619d9aeece57db6f6b2edf576dbdacbb7d5eec5d2aa9dac24ac5d329a59d8f955beb092b1f3334bcaee576355dad2d9aedeaacb2d7aaf1aeedf572cb5f576fab965afabd4e9ad5e75,0x3b7afbdedf572cb5f579d777b7d5cb2d7d5e7ddd5ef777ddff67b54ca9973e7674edf572cb5f57bfb7edfb7a6edbebf3ef77d5fabc28d555f6b56733ede6deaf9f7bbb4f792d92db975f97b975ee5d7b975f97e5f97b2afb7afbdedf572cb5f57ab7bf3dced5fb7afbdedf572cb5f569afabcfbbabdeeefbbfecf6a99532e7cece9dbeae596beaf3aeeee76afcebbbbfe6be31564b77554ed4938ba6a69ceab7d4938f9b34f9be76eb6dddb7beef77a5b25b8d5],
pack [0xc50621418220402108008201084106881008420020c880292921810a408842248d8ce1492432d231c2924865a4620a822018000040422083045130108820c0848b462644446c334cc82789236330500d4910b090843050a8084305dab649581810021080d0a1008408107892363222236191246c6608421850608342103141820d0841850c10a1838c4489045120084102011111b0c8923633068420c2860822898dab6e771b56dcee3e5db85ad535b4ecc83c225801803350789258dc0664898d354b37880e5931bb637c6b3256c6fa684122011e681e6a966f612b0c2024868a2044211a92228042e15291ad465f7df37dd1114c90aa745624eb51599735ca,0xc40908a8892222361921a31c62425223f18909488f810842820e15291ad4641a220c50c231889bb873c13208602110418021040804491b1906888314308c6223b87319926ee39ddab66aad86c303b56f07d9921c541c6a4956a9282a4b8084209c284644120004c53152b2149848084209c1144f1aa5235a8cf01084124002010100420450931144f04513c02110440210820d3408042100107800801e04110525254149495102010840041c1144e9a04021080083c0908a88922223619c649194678923633db3020408612009019100525243021481108558961250c92108489280c2083e030c23130611111b0c8923633c2924865a4620d0840c506083490,0xf6cdb70c36dc680621d8e2dbed9b6e088adbed9b6e143956df6cdb704456df6cdb70a1ca8c1152cd18201104608a9669db76df6c6df6ddb707696b71da9db76df6c6df6ddb702486920928a9668c1c2d9b326b6c776cc0080201022849005b7db36dc0820a0450910208a244446c3320a76db36cc029102284b36fb6d8db6dbb6615123a2b110222236199104c821041115262b6fb66db81041440d0108404d0108412021082408a12414d12421202440820408a12408a12dbed9b6e04105022848811111b0c9052306208c1152cd19926e3b20a414932412524c762a59b10454b34608cc9371d932412518c44770e621048804408a134091922989089044465,0x6c492c6d589715ab1964c6c54b36208a966804608c11c18e7326f1d8cc9371dab12ab12f1b5625e378d1110db0ce4810088201182249634608c156255625b6346062220d866318883b87383325861081c5407040202881050080a20414490d8cc490d8ce024120882c248182c4aac4be6b9bd70550101030503008818842881804051020a2060200180800440881c6d24c412c911a2486c662486c66303809048220b092060b12c4b9ae6c15404040c140c022486c66041424080408204020414240828488420d83182a80808182818041506274000001022486c66010144082810485a313320a440202a0102020c02048040261024234490d8cc4441b0cf26d,0x236333491b19e084218a0c33e328344418a18400980400107041100e1504403806203a64813c02204404608c0c5298368cf1ac99306b6467cb5625e36dbed9b6e31041460b6fb66db810414609db76df6c6df6ddb718921a4824a30454b347047046649b8ec6d4dced589655558996aab132d5894d55615994d55615994d55615994d55615994931d8921b1980828230982a260851380891306244662486c678d64c9835b233c54b346062486c672e5cb355585665cd55615997e366aab0accbb6fb66db8c88a30601182011823324dc76aab132cd55615994d55615997b63036df6cdb719115b7db36dc6a1ca80451944114198a4a4af00cd41e3063063325c,0x800204108040848ad18994491b199a48d8cf04210c50618344418a18441a0908504804004caa2491035248480421401082009351220e1423102080408208421010a20828109168c4cc491b198344418a1841144820100411086a49503458c29a92564a15254260900000408a11000408210084201010a20828109168c4cd58945649902b12b069218a0c4c45130920840010208402084218a0c304c8219098461432090897048aa26021441051246c66084218a0c30688831430850c20214410502122d189989236330688831430850c22204491b199a48d8cf04210c50618344418a186a49592854946060990840848ad18994c04114482010041108421089,0x855112520101100100820100400402080401208a8544980a10c8a82420b41082a0202843210204146063035625c6e51250240c0820501120505010104808402000800002204408114222044081142301004100c221085041a01088211020208002041080401000004410228444080210408041144d49212010850042080020410804000010228440010208402206002000008818085104144088104020806110842820d18204245a31331246c674c924534889e084218a0c248344418a1840428820a04245a3133a925645054960d11062861010a20828109168c4cf0a492196918c1a4862831089408a110451100040821008228904020082210988a261241,0x91310204208821042888214468040448512600208a80840d0a020020840020402018a5046c884a2558a44c408214440804082040208511055010103050300821444084110420851104288d0080890a24c00411501081a140400410800408040314a08d910944ab14898810428881008104080410a220aa0202060a060104288808282102010208100902090b4626520940402104308182060810081040804004020804014260902010208100810081040804490d8ca0482154449480404400402080401001008201004822a151260284322a09082d0420a8080a10c84081051818c0d58971b94494090302081404481408040820402040204102011243632812,0x2020a084080408204020851102010208100810485a3132904a02010821840c10304080408204039a20882010420880488021102206a48a28400040888010080244010d910d44d44a161200a16128584a161200802008202020a084080408204022a59ba50c412020a084080408204021020102090b462652094040210430818206081008104080410a228620904288c0820382455124289300104540420685010010420010200520a5044411962311289a89562],
pack [0x2af1b2bc7a3fb3dbf7bf7b1ec6bcf70fecf6fdefdefef3dfdfd85ef7f777fa1b4062f1befb0b6f8de37df616df1a35021c08cdef47b19e791a0c91ec679e477b44399943ba038b89344686d01898ac4fae3fdfef63cdbfd7b7fcf76cc4ffefefecfdef6fbf7ef7fbf7ef686d018a1dd01c50da031317bd86af1ea03def0abc7a80f7b86ae3d95c7bcda1651a0cb1f63af9fd0ee80e286d0189407bdc3571e8d0648250010104a0020200003c6d6a06da0490344108c0881220686c060f1bb836e132808686050edc1db85e6ddc1b70dc4fa67ddeda641a65010d83fdf7d3db3df7ddfbdedf5c7f71acf1bde836f17befbbeee20a7b6b53defba7bdebeee4876c,0xe3476f44766a1dd01c520009e6fb16f9b79bec5be6de3f62df9ef1bde836f1501ddc2ae3a0e77400708f1dd8e23d8cf3cc7d8ebe7f43680c5407770ab8e839dd00709066d0018476cc4dff6fb7cc6d98940066d82abc37d71ebdfd63d708f49db5e3467f79f8f7771dc7fdfbfef48f49db54683279b7bd06de2d1e93b6a83fdcebeefba3a0e536832d1a0c9e3d8af363d8d79ee27f67b7ef7ef68e08c0f1f191ac0d246b03491fd9edfbdfbd46832713fb3dbf7bf7b476f44766a1dd01c5e6b682b1686d0189ffbcdfbf616dfb6fdfde7bfbfb0bdefeeeff7eee4ffbf7fd8f5b7fdfb3ff7b78df7d06df1d0ee80e286d0189e37df616df1a80f7bc2af1ea036c,0xbfeffbc83fef4801200013ff7fdff79053ff7fdff7986d9ffbfeffbc829ffbfeffbcc36c8010a021002010040085010fbfeffbfeffbfeffbcdb186db6cfbfeffbfeffbfeffbcdb186db6c85010801e36eddc0db707fef04882011d0729107feffbfef30db23a0e5082341943ba0389db27fffbfff23dd1d072fffdfffdffffdfff9e9cef7dd0821dd01c4900490220460c63b8ffdff7fde61b6420e1e93bbae1e93b6a3d276d4741cbb64e1fa4fddd4208d04741ca4741cbff7fdff7986d91d0728410ee80e2ed92002008010a021066c0181db3b6492db6d9db702140410042808400833600c092db6d9073ba00e123e99f77b4741cb87eefd127ee758bba0a,0x4360307eee5c67dce3b70428082008501080400801000839dc01c0833600c0fddcfddc9c1fbb9384e10eee00e2264100802010021b018400801fbb9fbb9db841021ddc07120e77700708a0cd879ef782abf0f47df467cf31f7d19f3cc36c062436c06278dfeff7f42dbfc79b27f7729064105428fefef0eaf8fe84087018408fbe8cf9e61078de33e378cc20841e7dff7f8b7fcde1b603121b60312081e37fbfdfd0b6ff1e6c9b2e419050a3fbfbc3abe3fa1b603123b839513fbc75f3fa3b83947707287bdc078ca147f7f78757c7f46a0595c7cdf7bd61b603123efa33e798efb621ccc94359ffdfdffef1fdd3fdf3ffbfa6ef139bc36c06243bb80e27cff,0xd018933680c5b17bd855e392989a03bb855c74609b050e2e78f1900f1bc6402802181c4f6234021043040082043def01e279b7efde0dbf16a1fbb9383ff7fdff7a61b6400ffdff7fde61b6400fbfeffbfeffbfeffbd36c61b6db20042808400400419b006041280207eee51fbeeee3f7dddc7eee7befbbeee7befbbeee7befbbeee7befbbeee76dc086d80c48f707991ef0792360c9e37efde0dbf121b60313cdbf7ef06df8b4280841021b60312850a1efbeefbb97befbbeee5383df7ddf772ffdff7fde905200201002010020cd80303f7dddc7befbbeee7befbbeee402081ffbfeffbd20a7feffbfef4c36c80460c40108093581a4900488120020021dc07,0xca1fde3ae7f477b510e664c3680c499b4062d8bdec2af1ca03bb855c7401c3e93eda804704ff7bf5083eb8ff67b7fbdff7a2093bca00f1a310831625045ccb9d1ed19e798ef688733243680c4a03bb855c746832c58943b8ae77d71e8386f231f5c7bf51eb98591119bdec741cd43fbc75cfecb9fd1ed19e798ef68873327eee6fbfeec7ddcd406d855e34da0cbcdd8e50fef1d73fb17bd855e3bc77638a060b9984d1110478f437923da33cf30da031317bd855e39407770ab8ecae3a3da33cf31ded10e66486d0189407770ab8ecae3a1d043680c499b4062d8bdec2af1ca03bb855c77d71efd47ae41078ee8e477b510e664cd046832c58943b8ae765ce86,0xf688ecd3c3ee238fefc75fcfee3fbf1d7f3fbc3fdfbffefd1ed3fdf9fde787f7dffdf47b4fef9fbcc102081fbb9305ecd344ff7c75f3fd0d0340e2f9407173fb1898cdef6104208e839a104208e839bc6c662c4f37ec5bf3df1ec579d341c5ca1fde3ae7f44119bdec011d073420c7d8ebe7f46832fae3fd9edfef7fdea1fde3ae7f466f7b1d07350fef1d73fa102306337bd8408f68cf3cc208418b1316279bf62df9ef0023bda21ccc90da031389eda24f675b17bd855e3a4a03bb855c747b4679e63bda21ccc9f5c7bfac7ae280eee1571d1ed19e798ef688733278df7d85b7c6501b61578d1044741cd1a0cd43fbc75cfe8d0658b1287715ce9b41979bb1,0xfddfee89dc579d1b0658d832f0fb88f0fffbf3dbfdfbfbde1ffdf3dbfbefdec020163edaf7e5f797efff77fb8d832d13fbc75f3fa360cb428fefef0eaf8fe8d832d13b8af3a360cb1b065e1f711e1fff7e7b7fbf7f7bc3ffbe7b7f7dfbd80402c7db5efcbef2fdffeeff71b065a27f78ebe7f46c196851fdfde1d5f1fd1b0658f7079b44fef1d7cfe91df6c4399934369fbfdee3cd7e79f9ea27f78ebe7f63fbf1d7f3fb8591144fef1d7cfea27f78ebe7f436c06263b7da23b34f0fb88e3fbf1d7f3fb8fefc75fcfef0ff7efffbf47b4ff7e7f79e1fdf7ff7d1ed3fbe7ef30408207eee4c17b34d13fdf1d7cff4340d13fbc75f3fa89fde3af9fd0db01898ed,0x23dc1e6d13fbc75f3fa360cb44fef1d7cfe8efb621ccc9a1b4fdfef71e6bf3cfcf513fbc75f3fa42008023ec9db5807f7bdb082107d71fffbf3fbbff7f7ff7f7fbdedefcbef2ef2c282220c28230a08c28222088220c5123dc1e6d13fbc75f3fa14041c613a223dc1e6d13fbc75f3fb2f9fd1df6c4399934369fbfdee3cd7e79f9ea27f78ebe7f46c19709d111b065f38d07c7a1bcb87ffdf9edfefdfdef0ffef9edfdf7ef6307db3edafb6b4596cbde5de5fbf]]; let ends := pivots (width 17818) 15 baseCode; let startsPilot := (width 17818) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 17818 startsPilot (fun x => ([ pack [0x7ffffffffffaeffef7ff5feffffede63dfffffffffffffffffffffffffffffffffffffff9fc8bf3063f047e672f77f87ff3e73cbff7ff09ec079ce7abdefbf3af1af53f3cfb7a5a16bfff1e03cfffbc3eec8a],
pack [0x79effffffcff37fd7fbfbdffce63dffedfffffffbf7e588ff767ffe00bdcf9e1053aaa2fffeabf707ffe4fe65ff3fe96ff31fbffffff3ffcc3f9df72afefbfbbe3becfbfbe7fbffefffcffffff9fccfbdffaa],
pack [0x79eb3a3ffcfa47fc77ff1dff8dccd5ccd59fff3eb07efc4fff7dd79e7c1c7e8f3fdbfffed3ea3f705ffe4de47fd7df93f72ffbfd8fbec0e6c3e1ce1a3ca8ab8b333b956df7a7acfb89f7f5ebeefebbddfed8a],
pack [0x69cfdc0830ffce39f40e7d073bd11bd104000814983affe08fb28fff7e3c77ffbfd7df7bd6aaf306eb24a6672f5b3951f3e00a27045ff9ac398536a9b6735b3d2b5deff69ffbf5ff6bfbf3d136177eefffaa],
pack [0x833a38000a47f0270409c0400040004002780a007ce44c2e78519e7400768f3bd97fff99c2ad306fb00f2662671317db3e308bf502c00ac2d04c78b5ef9eb833a3d6cee3b7a1f189fbf1e13869b3c9aec8a],
pack [0x16f807c88355980fc8abf22a32738a738a3004e14fc31b3e84a72e6182a3e370c12e082062200040104e00001d80ec000001c9345ad40fec0129910002000001401c090d146c3e5c9620aef6c7960c34113aa],
pack [0x7f35ecd77ff5fb3fedfffb7ffdffcfffcfedab55fe99b7fd79daa8ffffff4c7ffee5f5db6660354035de05805fc0fe00f311ebfe7efd3ffcc3f9db322b432d13e39ec9bd9e7c3f1ef600aefec7964c36573aa],
pack [0x6f56d1277ff2ed4e90fba43fbded11ed11ffd7fef7e543b1f7e4d701897fb990c5168a24fe001240104c00c01d90ec813f2f9a5581affffec0001548978d96a890011ed279c81be77fcf5a1ff969f73f61e20],
pack [0x71cc0079f8532811a404691bfbe1fbe1fcdaba8092aa443481d9001803f0c10c40400016daabf407f3e4ac625260116a407fb64a183bb720129992002000811c01c09125f8b93af7f5f5f17eb68f73db9320],
pack [0x7863000000019813e814fa040013cc13cc325457f6d55b3081824f1e7400000f3ac175d091aa880008224f006a7713974808001b4e78401002d0065abdefb7aa33a3dee080001800100008081496080200220],
pack [0x5c0602c000000000000420002000200000000000080120000000bc0938004388205000000000000000200000000001000000000080000000000000000000000000020500000000000100000000000000]][x]?).getD 0) (groupPaths 7 (width 17818) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x1540418dc03019882d171ff80007fb057140af6c0156c24069fd87e288510287fc156c2406cb11fffc00800003ff90c02ea55824540009c17efefe17bf78000050784ed66f01484ec00007577bedd87fffffecd79ff63c1b801f817001507c00057b600150201ac13e7e7e139f38000081050a515a4281429c7e90e03803fffe01ffffffffff000007ff5aae83ffffbc3ffdb0000300fa5ffab610ff0900000c487fffffebf3f4c1b801f800000001001f8f7507ffffff0000ffffffffff101f3fbf3eff279fda78407fff77ffffe0fba3ff81000000000866c060662fe7e0e7e73ff9a397d4780543aed50a15cfa470180000010002040008d0900001040,0xffffffffffe000008000e60463fffc000000008000000000c4001000000040080000004001030080216000000000010e002000008100000000000b60090000a0005e64f04800000001ffe0000000001000080f01fffc0000000000000400804300000000c810d0007fff78003f80000200000018407c0000051658310ffc0000000003c87fe000040000006100807ffff0000000e23fffc0000000000002000200012011fffe000003ffffe000001ae00100005f9ba607e30fffe011bc0c0602378180f5efdec20031b00c00000fffffffc377e84463cc410000001fffffffffe60009c76ec26a60002fc0002a8024012267704802eca16898674c0a93081650,0xfffffffffff40000900000120000020000480000000480000020410000020410000012003ffffd7e79f3fffe6ffefff6df87fffffefffffffffc3fffffffffea810060000a0401800020810060000800500001005757fffe10020000600400010608400001f0001a0000310000900013021ddfe7437d5e59fffffffff004000000011fffffffffffffffffffffc010041000410007fffffffffffff800002002003fffffffffffeffd0007fe02ff3effdfffffffffffadffffffedff0770f80b790000105efffffff89adfebf7ffdfff9ffffffffc3ffffffffffff7ffffffffff83a1c80000fffffffc007ffffeffce00007fcbffdfffffffffffff84007fff,0x9513bfbcc343fff890677f7b854b9ea6000000fffffffe003bee6e8040003ffffffec7fcfff1e0570015016f3f0007ea1e2002bfc12fca003fffff3d726bffea973d4c000006ef6e1f0224000a87ef1edb00044807fffe095003ffffffe24000004058800d20d38df71a41aeeed20973fda0000ffffffff4005df7ebdda8157001504ff812f54006fffff028efce20500001ffffffffff10097354c000000fffffff8900000020084fffcd267a98000034835d55a407ca3bee7fffff3e403000000909fff9a5cf530000000009f829542a2ba5bf5b65fb7ffffffffffffdfffffffff870081000020000f420f840200001f241f0c10098000000015fc04b801f,0xffd449a7f60003ffff7e007f80007ffe935ffffbbecbeee1dffffffe1f7ffffff87f2604111c7238238100bf00065c07c3fffffffdffef3ffffffc3efffffff0ffe181e2a38900bf0005fffc007ffe0001fffae03e1fffffffefff79ffffffe1f7ffffff87ff0c0f151c4805f8002fffe003fff0000fffdfd800fffff7e007f80002fffff097000000fffffffffefff6bffffc37ffff877ffffffffff83f7ffffffffff83fffe6383e66002fb000003fffffffffbffdafffff0dffffe1dffffffffffe0fdffffffffffe0ffff98e0f99800bed0fc001c5fff918fd9e77fd4ebbffffe1e9f4c0000007fbeebfec3fe87ff1ffb000000ff7c003ff8900ffff02f4,0x3fd001fff800ffffdf801fe00002fffe000fffa87efffc79ffc00023803c34714719412e4b928905e9fd800f]; let hi := pack [0x8776ab1be323c4866ffd7e9e003fbf804fa8ebf5093eaa0382196001807fffffd7802aa038219b4ee00039f7f4c3c006529d15aa013a89b763481010008408557ea0085b129800eb7000340d88884122100000000086000c0c47fe07e8ffeaf83fffa849f5e8f8ce534c181800c60c557e95a30158e241c1a0c63810706fffc0001fe0000000000affd7800a5516400004000024dda7c9105a005400f00f03c2a33b7800000140c0b3e47fe07ffffffcee620008870000000ffff00000000002629c840c90fd860258337800080000001041c003ecd1e9a3e3799349198d018031818c006144829074aa4510a946220490286f7000048253b02d42f683573ca3,0x78c70001c7fb800003f3ef0001ee38c70001f7c15fef0001ee0f8e0003ef83ffffffdfbfdf37000003f783ff001b75fde000000054f037e0077fff6d9fffbff0e3818e0013fc71c0003ed43ff0fe000350fd8c0001bc0ff70f8430004303302f1067800083f64076e96fe380007de801bfff8a69a47b5001d0d3fff7841f801ffefbc7000096a17f80000743ffff1dc000350ba1f6f801fff87fffffffee0001dbe00400001ebffda7dffffbe1a06459e87dd0001c6e0250198dc04a0300102011cfce4fb21ffff00000003c8817bb80331cffffffe00000000019fff6389135958dffd03fffd57fdbfedc988f1775114611651832a4088729a8,0xe001bf8c0077f5a00ed007dbc60000fdbd68000f5b7e0000f5b7e8000eff400000281860c00018401000920000000000000000000000000000015f24d800037c9360000de9a618000370c00001e61e8a800017f5800fe9eb00007a9bf0000780f04000003c41c0000002c70022018bc82a086000000000e001e7d87dc0000000000000000000000380077007f3007f800000000000007000bc00dec0000000000001003fdf001f500c100200000000000020000001200208c003486ffffefa100000003202000000000002000000000000000000000000000000000105437ffff00000003ff8000018031ffff803400000000000000007fff8000,0x2804404200bc00034a888084221461504f7df500000001ffc411915fbfffc00000000803000604a8ffeafe90c0ffe811e15ffd002ec015ffc00000420490001428c2a09ffff81090a0f95a477548100124edbab39270cfb62ffc0000001d3bffffb7a576e2db24600845b64110259488025ffff00000000bf7a208142255ea8ffeafb007ec08bff8000003570020d5ab79549a0c47c000ebd68caa3dfffff000000074efffff9fe7300032d98547bff7cb6c82284b2830c000800000c1bbcefb77f4e600065a30a8f3d7ffdfd607c08855d45a40a48a0400000000000000000000000009800fc0000003c40102b40000000500062dde20000000020000b40000,0x2bb65809fffc000081df807bff80016ca000000014100a20000001e08000000780c04b2aa28dc7dc7e6f406671a3e83c00000000000080000002010000000f00100e014c263f4026720003ff8001fffe00051f41e00000000000040000001008000000780080700a6131fa013390001ffc000ffff0002027ff0000081ff807fffd00000f68ffffff00000000010009400003c800007800000000000600800000000007c00018000189ffd04fffffc0000000004002500000f200001e00000000000180200000000001f000060000627ff412f03ff2220006e7026188021000000000020811fffff804114013c0148000004ec3fff0083ffc0076ff00006d0a,0x402ffe0007ff00002077801effe50001fb80005481000006003c6fd865c04986986400802008000a16027ff0]; let ij := (mergePlanes (inflate 10591 5044 (minus lo hi) (lookup2 5044 7 1363 14 [ pack [0x6d],
pack [0x77],
pack [0x0],
pack [0x7f],
pack [0x3],
pack [0x44],
pack [0x0],
pack [0x3f]] [ pack [0x265b],
pack [0xf99],
pack [0x600],
pack [0x39ff],
pack [0x10e],
pack [0x3fef],
pack [0x3ef],
pack [0x0]] [ pack [0x101fffff0961144b0612eadfffeff7ffffffffffdbfdffffa7ffffff6a00ffbfb9ffdffffcff1f267f924f7fffffffe00fffffffeffffbfffffd087ff163279ffffffffffffffe3fc7bfffffffffffff83fffffff00000000000000000000000000f83c10f7810bc083e0083ac10fbc108a714f78a6423fffffffd96fff100007fffffc7c0e0001844024c41ecf8539000ff0800144dfc01ffd1341000fff0e48911c18288617b8c5a67599561000ffe1004010a8008008c4e185231884020207ffffff82002001ffd08e0780138017c3c11b8184003ffac0842affed9000fffffffffffff7fffffffffffffc00000104ffe827fffffffffff1d79c082000f70,0xffffffffffffe0224b2db0224fffe987bffffffffffbafbc15a01fffffffffffffffffe0224b2db0224fffe987bf80f12fffe95becd6efef7cb812f81ee008778b7097c0560a10f04ffff7fffc00000530050bfff863f38285fffcadd7a57f8201fde007ff7fefd5fe000029837b70e45f0dfbfc3fff00000400000000005fe3fff00001000000301ffc040000000003ffffffc001fff80000ffff8000000000007ffffff83fffe000fe0003eb3eff7697ffff7ab2b5b76efb6dde1fdfffaffffffffffffffffffffff8a75bfff97f955a15fffffdadbb77db6f7ffffffffff776ee08107ffff57b7ff0cf9fffca90b1d2e3a92c7a5fffbd5904b0fffffffdef,0xdb7bfe00000000506008200a36c00005e318108600c3fff3e2836e63736fffffffffff0000f7ffebff02cb71135c6b4003bffffff7ff4114240dfc1b60596e225fc7b8c37ffffffffffffffffdffd04509037f06d8165b8897f1ee30dfffffffffff146000000000ad0017ffffffffbafbc15a01fffff],
pack [0xe9dff91b0961144b0612ead7fedffeffffffffffeffffffffff7ffff6a0000a0bdffdabdd8024e047f048f04f0ca58600abe7e7f6dbe6bfffffd080b11636fa5fc10fffff8ff363fc79ffff7ffff84b083fffc000ffffffffffffffffffffffffff0fd3ef087ef43f7c9ff7fffff853ef08010338a6022fffc7e3d9607e1000000001fdfd2e0001a45426d61ec0040900000ffc92400039c0010041000800fffffbbe5cadd733b8c4a61599561000001f995f30a8009248d6ebadb7588402961000000002002000003fdea7a09ba933c3c10b8004000007ecfc2a80ed10000000000000001000000003c37ef2c894b2002e80000000000000f3dfdc8c2000f70,0xfffffffffffff182612db9824fffe887cdfffff84b0feffdd5b2012d84fffffffffffff182612db9824fffe887cde5f12fe7fedbeff6efef7d471207e11037887488903c560a110f901030000000001acf050800079c0c8284000352285ac00d02062004037fefd2020000d67c848f1ba0f20003c14200002733faf37033e0001420001de7201c3000040544451000380000001afe0a10000200007e7e6e1800005ffbf40200001acf0040432a9029377c2fffffff9093267924ca1f957f6dbeffffffffffffffbfffd023582e2cffd55f54dfffec849933c9273ffffbfffde666ce7ebeff10003fdc0a2345e7fff8b100000020184bdfffff84b097ffff7f70,0x28a58e12c317725972083bf036fe2401e31fffffb987fff04793fe7bfbffffc9fffff21001fb7ffdff884b7c13286a4003377ffff7ff63163ffdfffff1096f825fc798433ffffffffffddffffdffd8c58fff7ffffc425be097f1e610cfffffffffff55225452b74ead90ffffff84b0feffdd5b2012d84],
pack [0x1000071bf69e144b0612ead56c8ad4bfffffffffcbe9eadda7a55881ffff00e0fbfffabddb032f267f924ffffffffffffabe7e7f7dbe6fe0000508000e9d27800810000008ad242d4440083000008000000003fff00000000000000000000000000f83c10f7810bc083e0083ac10fbc1008010338a6022fffc7e3d9607e1000000001fc7c0e0001844024c41ec004090000008000400000000100410008000e48911c18288613b8c4a615995610000001004010a8008008c4e1852318840202000000000200200000108e0780138013c3c10b8004000002c0842a80ed10000000000000001000000003c37ef0000000002e80000000000000f1d79c082000f70,0x7fffffffffffffddb4d27fddbfffe987cd8000180007fffdd5b00000007fffffffffffffddb4d27fddbfffe987cda0fffffffffffcdffffffeb8fff87fefebf7fb77ffc3fffffef07fffffffffffffe530fffffffffffffffffffcbdd7a57fffffffffffffffffffffffff29837b70f7dfedf800014200002733f8f37033e0001420001de7001c30000404000000003800000000000a100002000000066e1800005ffbf402000000000040433c01009c10003f7ab24a48910492241fffffbfffffffffffffffffbff7c0815800007f9552145ffbe252448824908003fbff7c3332ff88107f07f13b01e0830007ca974ec2c2082c58401fbd597b4f7fffff7d8f,0xfb7ffe12c31772f061fff3fa36fc0005e31ffffe81c3fff3e683fe7bfbf000fe3e7ff01001fb7ffdfffd349eedfc6b4003bff8006810fffff7fdffdb7fa693ddbfc7b8c371f3c0031f3ffe001a043ffffdff7ff6dfe9a4f76ff1ee30dc7cf000c7cf54625452b74ead80f8000180007fffdd5b0000000]] [ pack [0x1c55569affffd6ad515aec096e137fbff2076fe89a955a2b5fc81dbfa26a5568ad6ac001562c03200b2c024040dd4000ab16019005960120206ea3ff7effcffffffffffff003060001ff9f7efe45ffffffffffffffffffffffff842827fffffffffffff9c07c81fffb4f6fae00006bd7f69ebed3d00c7481e24a010291631a773ea61822a63a210d768000000000000000000000000000000000000000000000000000000000000000000],
pack [0x3f9955ca8001e952aca51200000012200d776bd76672a5d4a035ddaf5d99ca9752faf028d73fc7ff85bfc1bfbf7ab8146b9fe3ffc2dfe0dfdfbd510000a10a4088400000000001effe006080f645dfefffc1e81ed3c0001f80000428200007a0001fffffffffffffffff8010000014280961412c28000b400074014fffa31fb7bffffffdffcda1728178000007ffffc00000000000000000000000000000000000000000000ffff000000],
pack [0x44021000002952a94a2400000024880800000000014aa9402000000000052aa50020000000000000000000000010000000000000000000000003ff7effcfffffffffffffffffefffffff9efd01f0f80001f81fffe0000000000380000007e000000000000000007fff801100000000000000000080000000000007fd9c000040fffffcffc040000007ff8407ffffc0197fff800001e0400d00000c00802a7fdfee7fc3960ffffffffff],
pack [0x2040010c9f693edc915a288042898841002168a2010a262104008000fd703fffffffbfffe40408547eb81fffffffdffff202042a00000000000000000000ffcf80001ff9f00000000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 10591 3509 (minus hi lo) (lookup2 3509 15 686 33 [ pack [0x401a],
pack [0x619],
pack [0x5a0e],
pack [0x160],
pack [0xaff],
pack [0x77bf],
pack [0x0],
pack [0x1fff]] [ pack [0x84da7032],
pack [0x8be33265],
pack [0x16eaf5033],
pack [0x8408],
pack [0x5f10b295],
pack [0xddfc852a],
pack [0x9b80a00e],
pack [0x207b5bf1]] [ pack [0xe78f0c7c771fffae318399ffc3a2fe07038e3c6832003b5e43c77f005fdf87e7fccf7fafc0e0432dfc93e3dfffefcf78b8100f80e0ffdb1f261ff2cf8cee27ffdedb9f1ee77c3fdb9fb7bfcaf1fd0fc0d0026f2cdfffcd8ec0233e82af81a0044c3801c6813233bdbffd2cffff33da59adddde1fa567fdb7eeeffffa319a4705c3e904084601c723effc6a9754c47dff800131000007fb3f7b1ac904153fffffffffffc4df102407ddefff7ba7fffffa07ffff003fb0a1ee31f79dfd7fb808884e7fd538d4fdffba7fee9fff9fdbbff74e656bddb6dbfd68222303f400000187512a1c6a3f7b5ffb7e65cc391fec3e7fefe7c7fcffe619156af633e53a737a5e,0x1636001ffd7fc7ffd6be00001420004b1ec0021efd1fdffde57df3f66f47ebcf3c003c086cde8fd79e780078100295c7b85223e40029642363f1df20014b211b1f8ef9e007ffffeffff30525e0000007e77fff02b9cb0f7ff7fdfff29ed200101ffffefe9d8c001ff2fca7bfffffebbfcb704768079f522c5addfeefee0001040ed03ed97b11e00187eed78419a4f3ebd00fbebf821e72914e5ddfeff22a56b407994bfca728d5fff39fb17f70f600320f3c3cc1],
pack [0xe78f007c771fea6c300399f433a2fe07038e3c6802003b5e43c77f005fdf87a06c833f470f1fbf2da89100000000000cffff0f80e030821f260c208f8cc2260786da9208a274309993b79540204d0fc0d000492cdfffcd8fce23c082af81a0018a21a5c69536300927fd2c767f13ca59addd5e1ba567fdb00a8fe9203a12846df80504584190c7000003c496a8c40000133910021387dd2b3d20080400180d77f04c3800103febbf6e32288cfa0487fffffa04ffbf9231d1009870e028f1004000202ac72bf6add5fff3e821c70aad1e0e27b36ed603b56123bf90ef0810008647ffe395ed9deff5c13676b95f3bf9effe5cc020ffffffffff7dccffcdecf5f1,0x4778ef637fff04280785fbddfe4771004773b1efff809dc031fbf9a97eefffe03dc7ec7fffc7bfffc07b8fd8ffff8f723bdc7bfffdffffffffbde40bfffffffffdef205fffe16fe01fc60000f3afdfc770007ffe83302a1030b0408c106d21a0400001f80019a14f9710040f486be8a833fce7ebbbddcbdb3bfa8a5bbbddff611dcfffceffeff7fbf9fff07ba57cde13fb677b97b677bffff80fed9bbbffdffaa696fffe07fff6cdfeffff39f817f70f600020f3c3c01],
pack [0xb84f00280261ea2e3000001dbc7d00387df1180bffffcffffc78e0f027a07fffeeb3bf87ce039f2da9d500000010308fb810f57f5fdf7deadc17d24504bd49fa7b67fdfffd7c1f5b8d90abfbf7bffefffffdd92f2ffffffe31ff3e820001f930082001d0013233a927ffff762144661640080860c8890ecfe46fe9203012040583ed045840f0dfd80003d79602ff800013391206038fd9ebb9308822003fe1c1ed91ffc0df102007ffff7b3b87fff7fa07ffff003f92313f11f38400000000000020009833f4ad99ffee1fbd900000000e00020017fffd61222000000000008ee9204c19ad194ff5c02445f6ffffefb839bfc7fcffffe6e814ca7ffaf39f0aef,0x1800001636001000000007909e18001df8000b1ec006f8dc015f98bd8fd1766e03c8df0c003c086cdc0791be18007810c295c7b85200000029000240b1df0001480012058ef8000601fc300003c00000000007e76833b2e736fb8439e74fd61af2001007800ffa15fd001fcdb5868000030000023bbddcbdf3bfa8a544fa228fe0003ffef3fed97bbff00003e7ffcde77bbe77b97b677b9fff8deef9b4468f7faa696fffe6f7bf7cdfee7d339f8fff700670c4307fff3e],
pack [0xc000001ffce01800002702000000000000002000b5e40406000000000006c8f7fcfce1fbf2dadd4000000000c4cffff0f80e030821f260c208f8cc22605849812000200308012271400004ffec0fc4e6f2c0fffcd8e002300828001f935ce39a1d01536301db80fd39b83339a5820048005a566f130020ffffa0b98c70d80039e29e06018d800004296023b8000000110000007992d790518008a3c0141e0003c02203febbfdde3281b87fff5fdffffffffbf80210000900000030100c04e0080dfffe4b79fffee1fbdb00000600e00020016dbfd602220000008100009b9206fff81512ff1442544b05ffbe9b8381cc020ffffe6e814484cfac18c00e1,0x18000016360010800080a790be1800f018004b1ec00008dee13f988005c0766ebbc84e34003c086cdd77909c68004000c295c7b852000000290002dcb1df0001480004e08ef0001e01fc30000fc0000000e3bfffe833b2a102fb0400c106db7b09dfefff80009b768a8ee040b6dee104d70000837005480593127b0000b80287e001040cc03ed97b518000fba257840120b263900b263b821e00804810068d727fc024078043bc2408c47d3398310000000030000000c0]] [ pack [0x620862f8011338ea1338ebca97e1fcffc7c80020600007008002b93ac1e7041c51f97e517bf8fffb2fffe0012800e801edffbbbf7f6df9ffffee7ef6441fb21fa3d00675fffe00253e380000c479c09008638001f4],
pack [0x3f8007fc000102202002202008900002003fc7ff800f034f00000146f87218fb93a9c6b1afe3bdffe08ff7e030bff0e8cfe87f4440bcf267453d1da4c89bd87217a3cfbfd5ff01fe000e3bfe00c44806000ffd7bfff0],
pack [0x3fd86fbefffe6ef601eef601c897fffdffd80fffa06ffff0fcbf94003781e0000c5e0000097848d87ba0d804023ffe0001ee3f444080920600011180088000720000004275ff0000240000000704780090187ff801ef],
pack [0x400840001f6cc0220cc022356800000000000000600000008007fff2b3ffff8ffe3fcff7f84dd87ba0d81fce4000e93012004440bcf267453c1da5c9a0384de80010460000fe0181300001ff3001c000181ef801eb],
pack [0x23006300019328e9f328e83ff81e030027f8003800000f0200000008440000200800000f043700045000040217ff160601c00000000000000000000000000000000fb02000000024300000000031c6900002800000],
pack [0x40000]]))); let yx := (inflate 10591 3509 (minus hi lo) (lookup2 3509 15 244 11 [ pack [0x78b8],
pack [0xa0],
pack [0x7fff],
pack [0x0],
pack [0x3d62],
pack [0x1bbe],
pack [0x950],
pack [0x76aa]] [ pack [0x3e9],
pack [0x2ef],
pack [0x19],
pack [0x7e6],
pack [0x783],
pack [0x5a0],
pack [0x80],
pack [0x77f]] [ pack [0xaac010001fffe3f8060167020008000000100320003024106160f179100006cc33f84cf039f2da957039e3bcc423cb8100f80e031821f260c608f8ce22715c49816000200318012271c00104ffec0fc4c6d2c0fffcd8f0e23e282802bfbf1ce31a5d01536302db21fdb1b03339a5820040001a566f134622fedb00b98c66db8af9e79e0f019fb6cefee96023bed9d933920021387bf6d7f3fd0009f24120806b33c0220102005bbffffffdffff80007ffff000002103f11ffed18544800804a6bbf9833efb7f9ffff7ffff8c012890c00da337ed94c0101bc901b00000009bff5cc19c1958c04813676a05ffbe9b8381cc020ff99e6ea958bfffaf79f8fef,0x4778ef637fff00280f8ff2d7fe4771424777b1efffa19dee37fb7371e3f9fbebb94f1fbffe073bf7d7729e3f7ffc0e7212dc7bfaddc1bffd69bdc9c0e22dffeb4dee4e0711616ff67fc3ac25f3ad81c770007ffef90b2a100fb4d00c106d21a0400001fc2509a14797100403486a1c5ff5441b7cbbddcbdb3bfd3a566fb329e11ddfffefffeff7feffffefbf6d44de01bb677b97b6773ffe7806ed9b666967fd5a96ff9e037b76cdf2e3d339ff13004000a30802828c0],
pack [0xa58ffc2bb29615b03f80601643006dc5018a1bac300000000106160f179107a5c18d601801000000ad441c2000103cc000000000008b590001e2d770332c9158580085062147cb476c486a0699300900000226d0500000014e00e27064d4000c75da5c0ac2c1c036dc2000adaca011a095cac98610000004612016de11ea7b6038a82002000020037cefbc0000006f9d9339200a1387bf6d7fdfd0caff00120806b30001002fdbf8000cd7e478000800000000640004402e136fed1ad7cc0181fe00bf00c4efb7f20011e04268c452f91008da3370000202419c901f0020204116d7806241d58c00053f76000000000000000000000000028183b30036138f0e,0x7ffffe9c9ffcffd7f0700421fe7ffebc7ffb4ed3ffdeea11c8ac04060001fbd44230003ffdfffbf7a88460007ffbfff3ffabd57ff23ffffffe42363ffffffffff211b1fffff1fe0980fc438803efffffffff8003fdc005efd04c9f7ffffaf6bf7dfffe0388eff7775ffffbf7fdedfff7dfffffdcbf99cba72bdd7e5ff07fd761ffefbf73fcc3f6f2effff7cefb849fedf4e56b97465687de1ff7ff9bff9728dd5b96ff87fbc47fcdf3f9ff007f07f7f578f31cb3c3cc0],
pack [0x1a00000441680000000098e98c9e923a00740443c1b7f85cbbff7fe57abbf51a033cc05b01000000adc41c2000103cc00000cfb8f874869f7e5d20afaec226a584985a001e00b4801227140800cff938fd6e93fed0f4d6a1ce4cdc72efd5f93c31ca5ddec3d3d3924c2fd3a4be938bfdbdcfcbdf3566f13383c0124e106239603b46ba73a1f038db7cefbc00aa3bef9d9339300a1387ae013effd8ceff181f7ff6ff0003202fdbfa661cd7e478000800000000643f8671ff136ffdfafffd0141b4003f00c4eb05e20011e0426fc67fff120efa3bf802b363639c901f08302048aed7806240c483f5c51b321000001061e0400020006600028141b30016118f06,0x1b887109c800200280f8f8bdfe1b880ffb8884ed0007f9dee24aafaf99fff66cb85caffc001f8c6cd970b95ff8003f18dc42bd5000dc0000001bdc9c0002000000dee4e000100900000c500000c05a3b881c40002fb3b2c637f0c908c306860a2c00001c00019a14fb00000df586a145fd5441f7f1b10800521228006643301fee223bff3fcc3b6ffff001f8f7bb84677e0a420000242862198df868166019022a40000666fcac3408c45d30000c0000a060c234000300],
pack [0xa58ffc2bb29615b03f80601643006dc5018a1bac300000000106160f179107a5ac42004303039c00a9c7039e3bcc423838103007078b596001e2d770333dd95a7b62a50ea177cb5fedd8eb77bf300907009226d1500000107000227064fe02cc75da580ac2c1c036dff02cedace071a295cac9a658810ec4612016de31ea7b0000a800000000c7200310000004c40062000110000007c8d7f81fd8209f1ad3c9efb30300d70004024400000000000202000000003f90210000000000000100c04a6b809833f05f898011604268c012890200da337802b160220000000810008750004c19ae2a53f1420088148004060001a307dc0066000281c3a20036138f0e,0x18000016360020fa80f8f8bdfe18000438004b1ec00219dee24aafaf99fff66cb85caffc0020006cd970b95ff8004000c005c7b800dc0000001bdc9c0002000000dee4e00010e64166000bc770c100005200000028334d00020b7f080000d29e0820000047710a9c82200000b4a781457d5441b5f4076b459f507b1a6643301fe1498004000fddfb1082a4f8f693b20120b3eb468bbeb7001800804e56601b007fc6900600400c2728c45d3007f07f7f578f31cb3c3cc0]] [ pack [0xda493fd00003ffffff800fff081ff07c000048ffe000001f800004080000],
pack [0xf3fb6c1affffffefff0000000000000000000370000000000000000000000],
pack [0x3e0001f00000010000000000080000000fffbf8000000000000004080000],
pack [0xf00000000000000000000380102a000400000004000000000000000000000]])); Veto.mk 10591 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x29941800a7937f81fe0e37807f8c7e041,0xd66be0000001ff81fe06370078007e1ff,0xa7907f81fe0e37007f8380e41,0xffffff570001800000000000000c7e1be],[0x7570003ff81fe063780780000040,0x7ffffffffffffffffffffffffe40,0x0,0xfffff80000008000000000000000001bf],[0xbddf1f57a790ff81fe063780780000161,0xffffff57a7907f81fe0637807800001fe,0x299418a8fffc007e01f1c8ff80700109e,0x944b07570000ff81fe0e37007f8000161],[0x4220e7ffffff7f81fe0e37807f8f8f0df,0xfffff8a8586c800000000000000ff1fbf,0xa8586f000000000080000000120,0x6bb4f8000000007e01f1c87f807fffe9e],[0xd66be0a85869007e01f1c8078073f0fbe,0x29941f5700027f81ae0037ffe87c0fe01,0x75700027f81ae003780680000001,0xd66be0a8586c007e01f1c87f807ffffbe],[0xd66be7ff586e7fffaff1fff8680001fbf,0xd66be0a8586f007e01f1c8ff8073801be,0xffffff57a791ff81fe0e37007f8c7e1ff,0xa8586e007e01f1c8ff807381e00],[0x299418a8fffc807e51ffc87f97fffffff,0x29941800a790000000080000078000001,0xd66be7ff586ffffffff7fffff87fffffe,0x29941800a790000000080000078000001]] [24, 45, 52, 58, 59, 61, 62, 64, 68, 69]) (let caps := (lookup2 1906 7 348 17 [ pack [0x1c],
pack [0x2b],
pack [0x50],
pack [0x7f],
pack [0x10],
pack [0x30],
pack [0x2],
pack [0x10],
pack [0x32],
pack [0x10]] [ pack [0xcc6a],
pack [0x5069],
pack [0xd441],
pack [0xbf6b],
pack [0x80],
pack [0x92f2],
pack [0x2ec],
pack [0x96c1],
pack [0x1bcff],
pack [0x0]] [ pack [0x3c8f7c80feeefff1f8000ab90000ab900009e00f003b7ffc3ed8ffbfffeffbfdfe018e7ffaebaeffbffff6fbffd7bd7880000326cff0001262fc00209224c707ff0802400200000000000000020000400001ef000006880000d840000c0a3c40000000400000019093c0024167e88002810080400000000e7a04d7fca3ffffffe0809ffc81cf80404e0c81cffc7182c0fffe0426131c1fffe22c0104c6fd0854083e8185008a07fba3f04c6f9ffa03ff82637d04100000800cfebfebfe7df9ffb71c00005fe9ffd9ff3f8effe9fc061fffffff3f4fffefffff383e087ffefaffbf40001ffdf8ffffe4897c8020048],
pack [0x388f1c90cecc9fe1b9422eff05c2eff05c2fa45d220f07ed00780787ec604aec6871b87e3a8c54132c8b161e9a17b70190fffbb7efbfff16eed3fca8b62ddffd00682a4002108020c80059c40b90027388000093c286bb8036dcfc000e0f3066457cc06f88000191b2800343ee4982d2831588cc2004000c3b15c462a3febbf5e88583fc8bda0442c00c8bda7c719ad8013e56371bbef00222e80125dee12854484801d5118aef43a7f25dec02e2001f92efe1469a2c408a4c84a82a8005092fb6040144540180f980000fe4ab8006000011e421581cee13d608de080003025eb801830047f83edfe4cff2d4b514c],
pack [0x3c0378006eeedff6a0000af80000af80000b801c008b05e0015e8785ef694eec7002087e3aa8e47bbd9b363b9a57bd0000fff8912fbfff048cf3fc0824091b075a00000000000000000000000000000000010800000008000018403fe205300000000000003ffc0022bffd0087580000000000000000001d780ec63c01ffbff5e80503f8020a740283f8020a78000000033e421108a410483ecbff2118e00fc00089ff000100077783f2118c49e81a1f908c6000000000000e87bbfbbf45fdaff7000000d59590dd909062e5c9ab86160001b4a8481fef9b76801f8830020edff0c000d507f82eff8047700000000]] [ pack [0x66a56cf3dedecde009c8202001005ffcc3f8ff00813003e103fffc81c837bbebcd0c1c820411fdc69f1e07],
pack [0x7e10e51441293717a67dd51e70c8412940172000817002c007fb5381382f994b24fab1786fed1fa1c3d5f9],
pack [0xe05e5582081b3aa5ff7020a4082248e1282a018fc0000008000a362002801cd547e31a11d738e019c58a806],
pack [0x18c00c669be0600e001a00010001000007c0020fc0000000000001000000210000000e300c0001c200603f0],
pack [0x200000]]); let marked := pack [0x80400004004040860488c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000200010000000840000001000000000200000000004000100000000000000000000480080004080010000000400000c000000000000000000001800000106803000000000002020000000000040020000000000000000]; Trim.mk 1906 [caps.take 5,caps.drop 5] [ pack [0x3f6fff9af3ffea79dfbf7ffde7e7f7be6e7ef7f1fc57fbfdf6b9fbfbe79fb3716f15fb3ffffffe1df7fddfa7ffb67b071e0007ffffe000fffffc03ffffbdfbf7f5db4faadd36c7b0ffa11d2839ffc3baf02108e3ff011f783e1ff8401fffff8691b683b6f00003dfbf8003fdd6ae5cfeff99ecaf7bc63c8e05848e3afe01c45f1ffdd807f76d8fffee07f76d87ff8476ec81fffffbf7dff701fc00fffeff803fa01480ee5761fa71b40fffefb6bb06e07ffffeed35bf003f0c687be5e8298374af4d73d9150b3f3b7d2713adcaa805a1fd7e7d5c540b1198e77fde779ef4b0a23f7860107bffd2c07fc7fbff7f35f],
pack [0x3ffffffff3ffea79feffff7bfeffffdfffff3f9fbf77fbfffeb9fbfbf79fb373fffdffbffffffffdf7fdffe7fffe7bff7f0007fffff000fffffc03ffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffc01fffff7f7fffffffcfc003ffffc003ffffefffdbf9eff7f29ffffbeefff5fdfdfe01c45f1ffffc07ffff8ffffe07ffff87ffffffffc1fffffffdffffe1fc00fffffff03fff7e80ffffffbff9fc0fffff9fafe3a07fff7f9ffefeffeafdfa7fe7fefbf3ffafffffe73febff3bbf7f9ffffffc7ffffffe7f7ffbef97fcff7dfe7ffffdf9efbf5fdf3ffbf7dff07fffff7ffffff],
pack [0x3eef7f8af3ffea79dfff03ffe2603ffe2603f6bfb572eb47fe91696a870782000ffdbf3535f7fc1d871019e21c0413ffff0007fffff000fffffc03fef7ffffefaffffffff6efffffffffffffffffffff7fdef79fecfffffff9f307c01ffffefdfffbffff7fc003ffffc003ffffefffff7fffffffffffffeef7e5fffbfe01c45f1ffffc07ffff8ffefc07ffff87ffffffffc1fff7ffffbfbce1fc00fffffff03fff7e80ffffffeff9e80fffffbfbfe7e07fffffffff6bfffdfdfa7f87befbf3efaf0557fd3febff13ff7f9d3ff4fc7ffffffe4b7fa7ef97fcdb7f307efffdf9eb3a79323ffbf91fe07c7feffcffffd],
pack [0x3d9fe375d3ddaa71bfedffffbfdffffbfdfffdffef77fbbffeb9fbfb579eb373dfedfdbeffbc5ff5f6e9ff467ffe7bffff0007fffff000fffffc03ffffffffffffefef3bcdbefffeffbcdfabbdfffbbfff3bfffff3f7ffffbfbfffc01ffffdb3cdfe3bbfff0003ffffc003ffffefbeffeefdfffff4f7fecefff5fffffe01c45f1ffffc07ffff8ffffe07ffff87ffffffffc1ffffffffffffe1fc00fffffee03fff7e00fffffff7f9fc0fffffbfbfe7e07ffffffbbbfde0ffedfa7fe7fefbf3ffaefffffe3febff3bff7f9ff77ffc7ffffffe7f7fffef97fcff7ffe7ffffdf9e6bf7fff3ffbffdff07fffff9ffffff],
pack [0x3cebe200d3bbaa7187e123f600023f600023979cbc506805f6006828070682000efd743435b47c15860019421c0413070f0007ffff7000deeee002aeb7addee70066e19980aa13c6ad9c5dabbd5b3a3b570800ffbef637efbf2efd001fefe495c57ab82f770003fcae8003d3bd61b62ae768b613e5711e8c0680021bfe01c45f0bfdc805cefb85fee405cedb05b68c7f6d81def7fbbd9a9200f8007ddfd1c03fe05c00f257e0eb718407ddfa14afc2a03eef52bf1df7a0fdac682900802b83648d0825fd3d831d131f0f0181c22805a1fd7e404210000008425bd8779ef471a0356062117a35908063feb71cc7317],
pack [0x177e37500ee0a09e61cfe40fd9fe40fd9fe0f507a77fbf900b9fbfbf7803373f560408fffefe7e050fdf6e5fffe78f8f80007ffbe9000fffdbc03fffdff7bffff999e773bd9fe3fdb6bbe7657b655fcccffff1eed2ede6641f307c01faf337b3bb765f6ccc003fcf24003f5e78ad9df71b75bfc0abfe9eefbf5f1fdfe01c45f1fafbc07d7cd0fd7de07d7cd07fbf7d4f6c1fffb7df7fffde1ec00fffdfd703f3f2680cfefdfb6b9f80fffdfbf30e5e07ffefd47ce6adfaa5dfa044256f872eb22b68de20269cd01cd779c477ffc7ff7fffe0325ffe486649971000eaef5f96fbd179d2efbf94ff07c7fefffe7ffd],
pack [0x3f5efcfff3f5ea79fff3ff6d5fbff6d5fbff7bfbdf77fbbffeb9fbfb771fb373ff9dffbefbb85ffdf58dff07fbee682ed50007f7efd000ffbdbc037ffdff7b5eff9ddfffbbd9f57ff7ffba557fef7df48affedffdffec8457ffff7c01f0f337b3bc775f8cec003f0f24003e1e78afddff1fbfdfe8eefbbeeff75f1fdfa01c05f1f87bc07c3cd0fc3de07c3cd0471c3d4f6c1effbfdf77ffda1ec00ff7dfdd03e1e24808f879eb639fc0ff7dfbd37a7e07fbeffd77cfeffe2ddfa046256f870fb22ffffa60229cd29cf7f9efffffc7ffffffe3733ffe48664bd71fe0feffdf96fbf1f9d04ebfb4ff07ffffffb7eefb],
pack [0x3fbdfffff35fea78bdabffffdffffffdffffecff670713fefe381393f79fb153fe15fabbfe5febfdf7fdffa7fffe68f8fa0007bbbab000f7ffec03ffffffffbfffdb96777fff6e999b63b77ec336c7eefdffff006d0fd77ec0d102c01efffffffbb7cff6f9c0038eef40031dd7aed9ff7db6db6d7ddf776efff5ffff800000001c7774063bb68e3bba063bb6824d3bab9b40631d8ee8656fe1d400e3ba2eb031dd5a00bdfdff5dc86c0e3ba58b85600071dd2fbaebd5bfd5b01073e73e12f01f8dfff85b39c02238a2009ffa3f54024802807f6bfbef939cf70ee6094108080f8f2fef2b92c7ddf07fff7c07a1de6],
pack [0x3f9c9dfff355ea71faf7ffdbbefffdbbeffefdf7ef32fb9ffe91fbfb109fb3739e8dffbffffffffdf7fdffe7fffe7bffb70001b76fd000bfffdc017dff7ffd5cffb77deeff77ddf776ffeaddfeedfdd5bbf5bffd53ffa899ffefffc006ddffeefeaddfd5bbc003ffffc003dbbd65a723ff6eb753dbbaedee0d75dfc7ee01845d1ffffc01b76d8ffffe01b76d87fbf7f7fec1ffff7fffffffe1fc00bfffdf700dbb36806b6b7bbeb1f80bfffbb63ae5e05fffdd6dd70b5fbf7d7a7fe7fefbf3ffaffeafff3febff3bff7f9fffefbc7ffffffe7f7f7def97fcff7ffe7ffffdf9efb566ff3ffbdfdff07ffffdfffffff],
pack [0x3ffcfefff3ffea79f81cd6497fbd6497fbd67b73db77fbfefeb9fbfbf79fb373fbfdcfbffffbdffc77fdffe5ffee7bffef0007ffff700056eee002aab6addea7006ef3dde6ef3bcf2dde65bbe65bbe4b77cfff6c337fe5bbcfe5bbc01fffecdde65bbe4b77c0015bbf8003fffeef6f269ecf67f3f779dfaefaf4bffcfe01c45f0addc805eefb856ee405eefb85b6eeef6d8156b75bbd9a9261fc00f7feff903fff7e80ffffff5df9b40f7fefbfbf07e07bfffffe7df7bfddbdfa7fe7fefbf3ffaffffa1b3febff3bff7f9c3ff4fc7ffffffe7f7fa7ef97fcff3ffe7ffffdf9efbf7efd3ffacedff056ee70a328cea],
pack [0x3fc1feff2eeea49dfffd1cffb7d1cffb7d27bb3dd77fb9efeb9fbfb109fb1739be98fbbc24bebfdf7fde6e1e3fa7bffef0002ddff60002ddfdc01596e5bbd1cffff7feeff77ffff76ffe7fffeedffcffff6f7ffbefff7ffffeefd000b77efcebec9ffd9b7c000b77fc0016efeefffff9fdbecffffcff760f685ffc7be00c45f1dfffc06ffff8efffe06ffff87ffffefffc0ef7fbfff7fffe0f8002ddfd3f016ef7e80b5b9af4dc9fc02ddfa3fbfe7e016ef53bdf3ddfff7fdfa7f85e8fb83db2ffffebf3febff3b7d7f8d3a34547ffffffe7e5da7ef97fcbc7e207efffdf9efba7fff3feacedfe02ddf7feb7aefb],
pack [0x3ffffffff3ffea79ffffffffffffffffffffffffff77fbfffeb9fbfbf79fb373fffdffbffffffffdf7fdffe7fffe7bffff0007fffff000fffffc03fffffffffffffffffffffffffffffffffffffffffffffffffffff9ffffffffffc01fffffffffffffffffc003ffffc003ffffeffffdffffffffffffffeefff5ffff7e01c45f1ffffc07ffff8ffffe07ffff87ffffffffc1ffffffffffffe1fc00fffffff03fff7e80fffffffff9dc0fffffbfbfe7e07fffffffffffff7ffdfa7fe7fefbf3ffaffbffff3febff3bff7f9ffffffc7ffffffe7f7fffef97fcff7ffe7ffffdf9efbf7fff3ffbffdff07ffffffffffff]] [(inflate 1906 43 (marked) [ pack [0x7f04100abf1],
pack [0x7fffe2f7d60],
pack [0xa03f2f4000],
pack [0x75fc0d0bff1]]),(inflate 1906 43 (marked) [ pack [0x7fffefffff1],
pack [0x1a8000bff1],
pack [0x7fd7fffffff],
pack [0x280000000]])] (inflate 1906 43 (marked) [ pack [0x0],
pack [0x3f2f400c],
pack [0xd00002],
pack [0x3f2f400c],
pack [0x0],
pack [0x0],
pack [0x281000000],
pack [0x7407e2f400c],
pack [0x1f8000bff1],
pack [0x7ffc0003d60],
pack [0x7f040d0abf3],
pack [0xad00d09693]]))),
(let baseCode := [ pack [0xf6c5d9091b620849b65141322ac5b8b68b616e48525b5091bbe7b51f6db76d048d80819890509824955688486a6241426092555a2121ab220886d24243b928692d8841086c52bb4c8ec52b6fa9a1eea56a55bd3bd579b9548e65692121ab41256362246315a5b6e3b58f5b4d2358ab240885582d8c6410c3ba478e64c55a860ca2ab11102105b240886de71c41d9c1f5d346ad920443440d920443f5dfa5c4faef60a55434c17648110dbce3883b383d1036173050306301454d5aa98328aad048dd30d4b644110da848e52c2b760b636e2431958040acc04ae4280202836f3180ecc1d90e90e3008c3008d85b0081a45124489c2a4fd49d488e708696830c39,0x5badc755de975e57b12fae56bf4dbcbbb6db6a57b11281082d6c2e8b22f43bed576abb55dad778de5dc6e5b16b14691a2f45caaecb74b6975b4569b97475cad6deba3faaf5ba577365b96e68f2dbb8dca5aecb74b72dc5bce8f96dcd1e5b797afdb8b65b921496ee27292bba395b4b616f2a164b724292da5ebf6f3a3e5b62da5bca686c9bffac51a468ba312da2da2d85b4a48248b89777ba93db8e395555f7b9ca56e2d8b68cadcb5b955ed8b62eca5b16c5b8a6f16e2dcd1e5b6e3ab77ceb157ddb72da2d9091b08525b25d6a57eca5b67145b2aecb64b64b745b322ca6998c51698a5b7d4eff2dfea9962dcbb6e2d8b68b616e48525b5091bc4be7139495,0x4d0ce4534ce65176ea15b0bd16f35af35adb6d85581742c2102089e86dd85b02d0080b2088d910442c768a0c7402023418127633bd3520d8cf1a0c0931a28470c161999487602e1b559c6d96c22bdc98ed2db2794920cd129d85edcbb6cb79dd85b4b696c5b6c77b65bbbba77777f2deefae56bf57dcaaee557d72b5f8dca5af4d34dceeeeeeed23bb44691dcaaee557c622e4a3d37897777764915221372abece565585e9c729caaea44780ae38e55554e96d1ac68190db6c0acb65b96cb78ba6e5d1d72b5de2ee5de5f72abe3f1b94b5eab1a43692b596cb65b2dcb745dd1772ee5d2e5d1d955cb74aff1b94b5f5596d2d96e5ae5ba2ed8e8ec55de2ef3a3e,0x6a4dd6271c749406ac4e38e9280da699d94bb892c495353391],
pack [0xff97f5cbbfcbacfbe4e475a7bf97eefcefcdface577edcbbfffe99bffffff924cf2499b45a9d4b1753f8656736d16a752c5d4fe1959cde6b89cfa9a6b5e54e259f2a712cec4b3b058ec4b3b8ce3ab33bee6ee6aff3e7448f69cf94d35ade2b99c60499466717dc3af4e67061ca733c829a56f2bf4432546aff3718228de1ab8471ceb3dcabafe829a5773187254c74e71874ff414d2b629f414d2b1ab0c2728d5ed6c6e4a275bd0534aee630e4a98e9d8a7c5f69325cd524ecdb759ee55d7f0244f35c4e7cd7139f6e5ded79bffceed694efab3e6e5ddd9b5ffcfb7ab7ffb998e9a675d9cfb2c6469e6469f17e8cab9a8acab130a08fc11c832cf28fbfff2cbb,0xfff3f7fef4dfe77b95bfe49cffdfe6efffffcbdfeb3ee55d7ef8bf9e3bfc7ffb7fdbfedff6ffd3dcff5eefede6aab2accc74933fafc6fcde7375ef12677c939f7333b6cfe7335ff7d7edfaeef7fffac9373fafc6fdbf77e9cef3ff5ddeffddfbffeefd7ebbbdfffeb24dcfe3b3fe6fddfa73bcffd777bff77efffa73bcffcbf37edaee6ddfff9aaacab333b5bf7bf3bf37edaee6ddfadffffefbf904926467fffdffdfbbf6fcedff6f79267ff6fdbfaafedfb7eeffbdfbbf5ddeffdfbffffff95dffffdbf3bf5cbbe4e577e379c35ffaafe4e475a7bfafc6fc6fd77e7badeff0ad1d78ae7dcc6bfe7ffee9bdbf6fffbbf6fdefddfaeef7fefdfffd6fff5926e7,0x9869ece629ed54ff9ddfeaff3fcfbdcfbdffff37f6dfd7a75db9fbfafff57edbfdeade35cef3dd6f79c51f69ff7ab7b73df763561a19b68d5fdb9efbb737b5fbadf754f2dfd6be7525093f5fb6bfb794a96a9e5bea749dd7bf57ff6fffafcdbf77eefddf97dc75ffd7ffffffffffe7ffffe49cffffc933e499ff24e7fac9373fdf7dfffffffffd77ff56ebbc933e499fe2b3c137f7fadfffffedbbf6f7724cfd649b9fffe4824c923e4197ade41249919dfbffffffbbbdfffddfafd7edfafdefbc499df24e7f7bfb7f77f24cfcff5926e7fbffef7c9ef75fafd7ebf6fd77f5dfdbfb7e7099d927eee66bff5926e7fdf5f9bf5fb7f37ebbf8acee577f7bfa73bc,0x5db7f2bdf7bdf777e57bef7beeefcc53f567fb97dcbe61a7b3],
pack [0xe200c00009100200833984988600801101102130a888214499c3664e2492208a241144822c21028920cc21211e08b0840a248330848478102422248d8c8290924414849239461d24ab9461c134c254c8d0a70a110134d762053cd246c6782288f1b70731fc00e04110038da6398fe6923633c6045290cd187d13a310533040220878888198638923633852490cb48c7869831c491b19b254491b19a925549054941a10818a0c11246c670a492196918ec95103048c8100521200c4440cc31988a2408121102048447cbb51a3063141f9ab921cf354b37c100650b2101245c2a5235a8ce42419686c2686c24408a966befbe6fba50e57dcaddab7291412459654,0x11988513c703340fea473b671e0888191249184288880cc314220428802131c00200100080421c8b086450803df7ddf771836cc6011811038582306db8476ce384dc2b32785c222900802130a8899576c9c601181004408670ac44261511103c788010084c2a22655db2718c0c088110219c2b11098544440f1e219c2b11104408a530da31fff7df77ddc40a44404404408a530da31523339905cefbed9bb8e35292fa0040110204018ed98c401004000802008002202204261511042893384ea638890040040000890080840e0c23c00083398498860108108110081024230356610b528e15847d88fa209004011200401101102130a88821449a91c2aed938,0xe186507806500c2204008818126908690849240044021211811420c244c4088068404851524081210d16c6053a10132688423524ada6a0549793442114218132082418301302054020c70402220306a53062868d1cb9640a5c40e44112010894408c118200e08221009111022223588c463b671d13f6cc7b6639db38f576c9c6082088444444468911a9344f6cc7b6639d4c7ec982252222223b463d8cfdb31abb64e3cbdb7db36dc7be6bf37befb66ee3c127378de6e3492736010080201101c1b6e11db38c40620c40fdb31f2eaed938c2e378d1a21c02010080401180c60310620f9b6e17d93f0b847eaed938e140220402009808c063570ba98c40619c2b,0x4411c9500104402092a002088041f00c8021121690b7861941],
pack [0xe220c797691f37de8fdfe27e72208c10c10823dc1e68d83299f3bf2e24922341946832c7f7f8f5fcfe4dd89cdb1fdfe3d7f3f937627368ef139a1b40628f7c4f347be279a2b1d0da522b1de3fbf16fe658d78d19453899fdc634cda03168d06679bbf639bc60f1f19bdbcddfb1cde66d018b41043dec23c738cbc3ec6337bf19e7787778471986d018bc6fbec2dbe37c77e38c3680c50d243680c5f5c7afec7ae501ef7855e3d0da03178df7d85b7c6c3490838ff7f8febfcffec3bbc238c9b41947789cd1de273400004020023081613f6d10d328086e2e224125cceba9e37bd06de2cb941470b0470b0442085010f7df77ddc61b67f6cf6cc6242413a94518,0xcc9b60cb4381320dff77dff3ce088409124907018777c238cf2104087060b1c03201900c80320e07c8303c883ffffdfff9e3fef6011c1183c6e33c7fde1bfe7bc7ef0df97c6e3229008823dc1e699fbfeef6011c1104208fbc1f347b83cd083e788c1008f7079a67effbbd8f1f68c10823ef07cd1ee0f3420f9e23ef07cd0042087bdc078dfffffff7ffe71f743043042087bdc078dfbb339ed9cfdf7fdddee3ad6c02304411c7b441cffdec44110411c882208c6a1821047b83cd1b06533e77f3b88910470479768fcbee8e0f1e33c11c8fdfe27e72011c11c10e08ef139bc7fbf8b7f9ef1bc67be6f19351044112304410c10823dc1e68d8329fddf3f7fdde,0xe3c65178c6508b223b4384185271ce71ce492460c3820a3ef8cf9ec144c208704733a8e83947789cde1bf9c611cceac9f73dbeb8f7ff5c7ae364fb9ed85e621c30386fcc611d0583d8fee4021d05407bde1571ee36cffb8c6c20e401120110442080100220f1e3290091116a22223e6444dff3c8c9ffef7ff7beff9e7fbfeef208208e4444444465111ca32ffef7ff7befe777e5822fba222220f19062bffbdfdff779a1ffeffbfef7f773983f7dff777ac124826090984924820100882010c0f1ff786ff9e4302004207ffbdb87f7fdde40982610780c020100804410e043810020079bf786fcb78dc63ff7fdde6040230402209a087023fbc1fce43023ef07,0x7b6bffefbedfbedbffdf7dbf7db7f18c82191428a1478f1945]]; let ends := pivots (width 6343) 15 baseCode; let startsPilot := (width 6343) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 6343 startsPilot (fun x => ([ pack [0x4f7ffebfffbbfeffd3fffaff8097cff81b1f10067e7df85f77e15fe925bff85f3f5f6fe47dbf22e00380861f9ffe99ff1ff11ffe19b6f067987f760726c7f6fda81530046],
pack [0x563f25fffbbfeff53bfffff809ffff81b7f1406fffff85effe17ffd27bdea7f3f5f6fe47dbf23e00794861f9ffe99ff17f11ffe19bffa67dfffffff2ed7f6ffbbf5f005f],
pack [0x563f28d87bbec83d26fefdf809ded70136f1406ffbfe85ff9e13e7d27bff87b3f5f6f64599f23e00594061f97de99b71f31013c1995fa46d7b8f3ff22d570678b55f0057],
pack [0x4f1c0efff800527c81d6387f8093dfd8183614067f60f85f07e141fc26bf124e075269e46dab23200694861798bc194908f11ede182b7a614fe7fffe0ed2f6ffbbf5f005f],
pack [0x563f28dd40a6000d067f86b0092ce50123014047578505106215389249ff84c16586da471bd23800604040d93b419df1ff017f419b7d247dacaf07f26d7f62d081530046],
pack [0x4a5c3c602800023603920500800830a80949000280820808d84020140200022129010000040000000110821000028000001000020008082007b2fbfe0cd5307213f5f005f],
pack [0x4f3cccf257b1bec991d9c782800c36f809790402f4971808f8603e1c079d6a793d5d4f24551922c0011486159fd6812b17500e56002a5a200ffffff80ed7b4dabbf5f005f],
pack [0x4f1f0cb203bbbcff422c279c800d31a8094f00008a87a80ef9c02e740323927e00060be0682f03600680000f1cfc01fc08c11fbc01bff007dae50f872e0042f9b8a000008],
pack [0x4f20065fffb1da4090081ff6800fb7d812761404ffdfa80f8e00739503019233290702401c120060019080020e4a88261330080a00882820155d8c012e0284da13e0f0059],
pack [0xa1c0860280bac8d02001529008a7a2003790404816a504177a15de925be782412080480303401800704000f9ffe91fe1fe11ffe19bffa47d90000000000428320a040018],
pack [0x403c0ce4afb840b2d22e3aff0097cd50120600007ffdf057af806de924bce85f3e5f6fe46daf23e006948408012018d10c8111e011158247c41d490320000400800080001],
pack [0x21b5002167f4060000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000048808128000334000000]][x]?).getD 0) (groupPaths 6 (width 6343) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x4030803ff9000000d3fffffffc03ffe020000007ffffffff8200ffff000080000604108fffff8000001040000000802007ffff00000fffffffffe04001ffffffff80a1fffefffffffdbff7f9f0463a03ffff0fffffffff0000080000ffffffffff87fffffff80000e3f7ffff83fffffbffffc1ffffffffffffffffffffc3fff87bffffffc3effbfeec31ffffc7fffffddcc7ffff8fffdffbf263ffffc7efffeffffff1fff7fffffffffffffffffbfffffff8767fff9fffff8fffe5c0ffffbf83b801f83ffffbfffffff87f84efffffc1ffffffdffffffffffffff7ffb98ffffc7ffffd7fbbfc7e1effffffe1fc53cf99cf99fffe80800f421004c000fe80d6,0xf37dffecdf7ffbfafb7ef77fb6eff6fefe84fef7fb3196633f047731f88fc47ffff8df671ffff0d20d7d3aed20ffe12d98630dcac1fe8ff0780100049025825fffffffffffff7fc7f80400040200040020012ffffe1002100240008072c1ffff84c088130014180980004040496100980007ffffffffb6ffeef8ffffc0a0000014003ffffffffff7fffffc7effec0034007fffffffffffffffffffe0021f9fffffffffdfffffffffc800400001801000004c8380e0000c23]; let hi := pack [0xdb87bf758007ffde002c00000003bc001fff7801a00000000077ff0000fc7d000038d83f7000006e1ba1ef7fbc001afffc080000ee3810000000001f7f6200000000675c000100000002180846040dc47c0000f000000000ee1dffdc0000000000007800000007df70180800007c00000400003e000000000000000000003c0007800000001000000001ce00003800000222180000300000000f8c000018100010000000000000000000000000000000000001c08000200000200018230000004447fe07c0000000000001c02b000000380000002000000000000000004670000380000280400380a00000000601842064206400001300100c03001a00001528,0xc020013008004991c8101088821112646210108044e689cc0db88ce07703b800006001840000f2db202450259001ed2608c10350601700f87b7f7fb6fd37da0000002012000800007000f100ee43eb88006800001c001c501b98b000400000071006fc4002aa5e2000015000297df20001800000000410011000000380067d70000c00000000000000000000003ce0001800000000000000000001ff10040000000000000000000360f00001e38e07ffdb33bff3ff11fdc]; let ij := (mergePlanes (inflate 3520 2187 (minus lo hi) (lookup2 2187 7 479 15 [ pack [0xc],
pack [0x1d],
pack [0x62],
pack [0x7f],
pack [0x4b],
pack [0x26],
pack [0x0],
pack [0x7f]] [ pack [0x71a8],
pack [0x3320],
pack [0x1057],
pack [0x6fff],
pack [0x2484],
pack [0x7ee6],
pack [0x6ee4],
pack [0x109]] [ pack [0xfeffc0002fffff001fffffe003fff8718a00fffffffe8885fffff822fabc15ae5d82773eafbffffffd87ff7fffbc0686efbe8fffb9ffedfdeffdfeb9077ffffffa0013e8261ffc19be1bf001effffb8000356fffffd5bff56fffffeadffeae87ffabbf0fe1c3e0ffe003fbfebfefdffffffffffffffffffff807fe0ffe0000009a3fff9f07ff001c3da4f62000200000040004000020007a774e03fe021208224000884008a020200009f88811040248900821104dfffbfffff7f784000010000000810261040908882087ffffffff85048283ffffff442081210fc00000000000037f800000001ffff7402a010100040000001110824400dfffffffffffffea,0x4d5e4beaf25fffffffffffffcc2fe81037f],
pack [0xd7fb80002ffaf79419bea19283ffffff8a0ff7e001e8ccd7ffedd87fe4bf95aad303553aaebfffffff7b8fb63fbd0fc117bdfc84ce6ef26f99b3e661819327dbb3001bec36dffc19be1bff43ffc8bbbfffca97f9522a5f0a907ca9152f89517c0254570001c1e0000000040140103fffc00000000000000006881e00000034017fffffef01000003fda4f6300037b49ec60006000020007a774e0102035b0c736720dc6c0cf03030000d58cc1986fb4cd20c319866820ffffff70606000018000003fffb71860d8ccc31c9020048104786c3c61510206e30c1b1907fb48f68000001c08000000002004ff23f01818006ffffffdb98c366647ad6b4020165e235,0x33efb7df7dbe47ff9c59c5904dfff7efff7],
pack [0xfefbfffffffbff6bffffffed7ffff871fff0ffe0001e0005ff6dd83fe7fc7fff737efffffffffffff57b8ff63c1c07c117f28084e36edb68abb4e4300193a7dbb00003e0061ffc19be1bf0bfefc8803fffca97f9522a5f0a907ca9152f89517c025457f55ffdff2a5ffc000000001fffffe208a253354fd249701ff2a5ffcbfe1a3fff8ff952ffe000000000000000000000000000000000000003fe000000000000000000000000000000000000f80000000000008000000037f780000000000003fff80000000040000102007fffc0000003ffffff000000000fc000000000000040000000000200574000000000008040000000000000fad6b4020165e235,0x37ffffdf7dbe47ff9c59c5918dffffffff7]] [ pack [0x148a5aaa8a2e581be36ffddbfe7effffc319f200df8440003ffffef800001e80000000200003effbdfff37c3ff0f8001fffc3ffff000000000000000],
pack [0x1bcde55575d620a410080000000000004302f248ef95a5d37f1f15f85440613001e8fe201f7c17ffffff37c3ff0f80000000000000200b7d8f000000],
pack [0x201001501d419441000000000000000000b02005f8460003fefeaf000001f800000000000001552a000000000000001ea7807a9e07fffffffffffff],
pack [0x18cc600000001fe00c080000000000004304fc078000100000101005021f8100000001d01f7ff8040000000000000000158438561000000000000000]])) (inflate 3520 721 (minus hi lo) (lookup2 721 7 218 29 [ pack [0x39],
pack [0x4d],
pack [0x61],
pack [0x12],
pack [0x0],
pack [0x0],
pack [0x7f],
pack [0x7f]] [ pack [0x8a79ab8],
pack [0x4c1202],
pack [0x545989f],
pack [0x8a26420],
pack [0x69ab616],
pack [0x1ec761b8],
pack [0x8880249],
pack [0x777fd77]] [ pack [0x1ffffeddbffffe37f911a7c0f3ffffffffbd71f10c3c1801070000b0e602087f0f863047fff3c2f5ffffdf5ab6ae3e35f7c50d7dfffffffffb440e06aa219408f03ff879b03580001641efbe604993f2e00e95d1ee49fe1fffffe],
pack [0x677dbf7fffffff7b911a5fffbc03b9bfb0951bf0c3c1b81060386b0f7e0c87f0f863047fff000611cec1f5aa0043c000002803822381ac8000405c01e35a000312ca0798f003c63c040efbb33ff9effbe40400357fffebfffffe],
pack [0x1ff7dffffffffe3fbb31a5c0f3c03efffb49dfaf08100b81060000b0e60000480402007ffffc3d0b008c30e7c95500000800003a00381ac80004040008824000010ca0680f000063c040efbd5449f3f2e1be95ddfe49ffffffffe]] [ pack [0x3e6bff800874e40bfff47e600001c2aa5cd943d8006051f03a24fef],
pack [0xc000018700074000b8181ffc1f7ffdffefcde0005c2403a65fef],
pack [0x6803fffff0e37007f40221ffc4000000001804007c82700fbeff3],
pack [0x6c00000074e472e80be9de003ac80824010012000de408259a018],
pack [0x2000000180b0004000402000006000000010302001842001041004]]))); let yx := (inflate 3520 721 (minus hi lo) (lookup2 721 15 37 13 [ pack [0x7a61],
pack [0x5020],
pack [0x7fff],
pack [0x0],
pack [0x4c52],
pack [0x59d1],
pack [0x675],
pack [0x7b26]] [ pack [0x101b],
pack [0x1003],
pack [0xa7d],
pack [0x1fc2],
pack [0xf29],
pack [0xfb2],
pack [0x1380],
pack [0x1c7f]] [ pack [0x1ff7dffffc00c2387cce5bc0947fde9a05f7ae605162b02f5e2aaff5fe69d510a8650cc7dff10081228e8042a60cc2ab05f2aaf954bc9ccbb8fdfdd57fd4204001aea0210b002872c188800442367cef104e95d1e5b6fca000011],
pack [0x198ff52a5fffbc0ffccffbc06fbfff9a0efeaeef08301b82000107401980c0580c670cc0200202044000500030000004900101040000621001087a0097c03008403208290410800113807fffffffec1d3ffeddd6b3fffabffffef],
pack [0x1987d52a400083f87ffe5e00947fc465f4b5714e00000380000100000180000000610cffdffe3f6f4cac67ffd9550c049801013e003878d8010002808822d048519ca8600f10a873d208efb8044813c0c1bc95dc0848fde000010],
pack [0x67e7bf7fc00c0083b3005ff08001b9bf142df2000000000000000000000000000610cc000000000000000000000000000000000000000000000008000000cf603c000600b8c3cfee05e7ffbb9c80322ce0cddd35448f8a000000]] [ pack [0xbe001ff80],
pack [0xdf0fd0000],
pack [0x81f020900],
pack [0x1600030000]])); Veto.mk 3520 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3e380f0ffa7f7,0x1ffef0ffa7f7,0x1f8000ffa7f0,0x3e07ffc000007],[0x1fff8cffa7f6,0x3e0007ffffff9,0x0,0x3fffff0000007],[0x1e03e00000000,0x1e03f80000000,0x3e07f7ffffff8,0x21fc0fcffa7f7],[0x200400fffa7f0,0x21fc003000000,0x3e07f83000007,0x1ffbff000580f],[0x1ffbe73005801,0x3ffff0cffa3fe,0x200400cffa3f0,0x1ffbff300580f],[0x17cffa3f7,0x1f0000007,0x1f80ffffffff,0x3ffff03005808],[0x21fc1f3005c08,0x3e07e80000007,0x1ffbfffffffff,0x2004000000000]] [19, 49, 61, 65, 67, 68, 69, 76, 87]) (let caps := (lookup2 562 3 150 20 [ pack [0x1],
pack [0x3],
pack [0x4],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]] [ pack [0x5c559],
pack [0x80347],
pack [0x658c],
pack [0x1e7df],
pack [0xc0c00],
pack [0xecfc0],
pack [0xe3],
pack [0x6d00],
pack [0x3ffe3],
pack [0xc0400]] [ pack [0x3ffff7bfffff10d0bb1c06c303c4d2c3e40687f04fdbc43b026e3c59006c5d03fa4ffe0083fd7df75b6f4fff6c11fa4a1191ff0afebed33a1bdffffdfffdefbd5fc26fc70000b],
pack [0xdbf97b7ffff04050080640020180004182010000800000010003e0080483d004003ff64cbfd7df4000007bfbcdefc000000004002bee040001c9577d21f9c185fffefc810080]] [ pack [0x2b27fe20a86160060142180fe67c7cebc67ff0],
pack [0x35c0000080698ffe00302bffa4b92310007fc3],
pack [0xc73066b7af900200001800a0890000000033],
pack [0xc0039a142100000000200004300784000030],
pack [0x200000400000000000000000002010000000]]); let marked := pack [0x1000400000000000000000000]; Trim.mk 562 [caps.take 5,caps.drop 5] [ pack [0x363f9ff33df72d2bb7c1c14bff6f2483f46e9fb8ef81c7a6b82355977c356ad2b4801beeb63f2bfc9f9f9c0ffdfc36ebc1181d83d018ba6e077afcfb0471381f07e7fbf70b5b],
pack [0x3363ffff33fffffffffffffffffffffbffffbffeffffffffffffffffdffffffffff401fdfedff3fdfffffb40fffffffffffef7bffdf9f7fbff89efcfbdfffffff07ffffffffef],
pack [0x3001ffcf33e1fffffffff7fbffffffffffffffcffdeffffdfcfffffffd7efffffff801fffffcf143ffff2bc0ffffffffcbffcdfffdf9fefffffe6c0ebdfeffc2a073eff8ff7bc],
pack [0x3363ee68237fbfffffdb3e94fd7fffeffffffebfffbedffbebaabbffb6e93dcbc0fc01ffffffe3fe781fdbc0fffffffefdd73bff99e9ff7f0fffefcfbdfffdfdf07fffcfffbdf],
pack [0x188482260ad2c4c820a04cc236623d1db2c8c550e40902888aaa6a3ab46068260006d9e9f02fc39772b00bffabc8088820123a4002c9cebb7cc0e20021180f04ff34686bc8],
pack [0x3627fbf001dd6d721f9f7fb13c90bdc36285773aef1bb47d777ff10cc74a9fbfdfc019eab60f103f68ad180ffd3f135777dfecc58f9d56b144820000db8fffea073ecf8994bc],
pack [0x33038e5833fffef721fce77bd3d90ffcb768777beff3fb47f777ff94ce75a9fbbdfc01ff8be8f183f69ed380ffd3f5b5f77dfeed78f8f5fb5d4803c10421bffff07ffff999cff],
pack [0x3063f1ff10dfc685bbbfd7fb3a9ddb9c3eaed7f72e79bf7fd7777e59e97ec7f77ffc01f0f457e27c6f6df840fc3d6f6bbfba7f9eddf97b37b3bfc3c3bdffe03f507fffcffffe3],
pack [0x33638e4033f7f7def7fffdefb577b97ffdddaa2edb9776ac7fffff7bfddeff76d7f4018eeb63f00fdeebd9c0fffffaff777fffd44191974b1477efcfbdfffe7ff07fffffffff7],
pack [0x3639fff33fead2d4c83ebffeebb6e37dbfb3dcc756e43d09ccdeaa6bbbffe2c2b0c006dde9f03fdb9f72b40bffebc9448eefffbfdf9ebe6ffffefcfbdfffc7fd07ffeedddee7],
pack [0x3363fff710d47b7bde6478357d6ef5effcb7dab7b29dbdbffbbb25ef77837fddd69c017fffbc13f3cff9fbc0fefffffbffffff77a579ecddefffefcfbddfbfff707ffddbbbdff],
pack [0x336071b710c07ffffffff9effffefdffdb77f9fbf1efffffffdde7ffff97eafd3fb401f7fffff3ffa7f4f3802dde877ffeedfefffd71bff5ffbf870314077fffa07fec3f7f7ff],
pack [0x3363ffff33fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc01fffffff3fffffffbc0fffffffffffffffffdf9ffffffffefcfbdfffffff07ffffffffff]] [(inflate 562 2 (marked) [ pack [0x0],
pack [0x2],
pack [0x3],
pack [0x1]]),(inflate 562 2 (marked) [ pack [0x3],
pack [0x1],
pack [0x3],
pack [0x0]])] (inflate 562 2 (marked) [ pack [0x0],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x2],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x1b56aecad27ecb65b8b697bf7eef7fe5bbffbf6ffe23bbf7f7fffff22ffd2a77f7ffffffab572ccead5949e32a293a4c3a54776af1aa3465d28fff5fefffab3275d5ffffb712d49eead585596674987566947bed628d2345fefdc9efffff7ec5fb85d6c4afe56f91ffecab315b32b64b317ffe29294949dda0681ca4fd22897a45124489c4bd1a3fbeffdf],
pack [0x1fdfbfebcaffafd7eafddfffffffffcffffffffffeb7fffffffffff77ffe7b7fffffffffefde999fbf7adbffbf5b7ee5bef9fdf77b7559b9f7bfff7fffffef977dffffffe25bcdbffbf7ddd4ccfdcb7dbfbdffbcd5565599ffffefffffffff97fe97fdd6ffe77ffffffafe19ce1bbd2f65fffca6849483ffaaeabb1afc955279a8acab13ab3f3e7fffffff],
pack [0x11020440413e01008811831f3e673fb119ff9f27ff4911f3f3fffffcdffda7f3f3ffffff8101e6620407247185e4881a480e1fbb98dbeece4043ff8fc7ff896a9144ffff8da032446040e02f33103490420219c7befbbeee7e7890e7ffff3e00f8c0e158472927c4ffe0188438c07101003ffecfbdcdda88d9b66ff77df6df3befbe6fbafdd850bf9e7fcf],
pack [0x11020450713e01008410031f3e673f7cc9ff9f27fee511f3f3fffff20ffb95f3f3ffffff811bfefa046fef79b7fde8bee8bedffbdafffeff45dbffcfc7ff84f9d0327fff8ff37ef46040f1bff7d17dd0ea2ed9e7ffffbfff7e78fae7ffff3e20f860f1bc665ca7b2ffe008f4387070c1883fff1def6f6c8884210ea47fbefbbf7df77ddced98103f9e7fcf],
pack [0x11020440403e01008010031f3e673f0009ff9f27fe0111f3f3fffff00ff80073f3ffffff81000002040000400000080008001000000000004003ff0fc7ff800010007fff80000004604080000010001002001984000000007e7880e7ffff3e00f800800006002780ffe0080008003001003ffc0000000088802008007c000038000000008018103f9e7fcf]]; let ends := pivots (width 1109) 31 baseCode; let startsPilot := (width 1109) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1109 startsPilot (fun x => ([ pack [0x3f0f421483004300708200000800820000007fc0104002000376a04640000841620012001e003022010],
pack [0x3f0f421483004300708200000804820000007fc010400600037ea04640000842220076003f003022010],
pack [0x3f01421483004300708200000804820000007bc010400600036aa04640000843620054001e003022010],
pack [0xf421483004300708200000804820000001dc010400600017ea04640000843620076003f003022010],
pack [0x3f00020002004000600000000000020000006500104000000314804400000841420044001e003022010],
pack [0x70f4000000000001000000000040000000002c000000600000a200200000003400064003f003022010],
pack [0x28000200000040005000000000040000000003c010000600000e204200000843420066003f003022010],
pack [0x100e001483000300108200000800800000007d400040020003720004400008402200320021000000000],
pack [0x2001421481004300708200000800820000001ec000000600026a200240000003600032003f003022010],
pack [0x200000000000000000400000000660000000400021c800000000800220020002b001000000],
pack [0x200f421483004300708200000804820000007b0010400000036aa046400000420000100035002000000],
pack [0x200f4214830043006082000008008200000079401040060001748044400008022200560021000022010],
pack [0x620000000000000]][x]?).getD 0) (groupPaths 6 (width 1109) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0xfbb7fffebfffff47f48fffb019e7de00ffeffffffe3f70fddff8ff1f60000ee7f7ffbf5fffffffffcfe3fff8c780063cf3c000440fff]; let hi := pack [0x32000001c000002a00001a009c1400000e00000023e3001c018ff1f40000ec0000000600400000800e0000087800404f38000440800]; Veto.mk 432 [(inflate 432 299 (lo) [ pack [0x7cb00bffbff9fb5dff8afaf005f8bff6218fa5ede26b724665b4009280003feaf7befbbeffe],
pack [0x11b00000a000300005e000bff0080005e9e2610a4665bbffbb8bff800af78104797e0],
pack [0x7cac360e0ffffffff04ffbfa11ff400fa99fba19e26935b99a44004474007ff5087efbbe81f],
pack [0x7ffffffe3ffffd5fffbc3effffffffffd7ffcff41d9affffffffffffffffff1fffd17c457ff]]),(inflate 432 299 (lo) [ pack [0x35409f78c0660a000510505ee00400bde711fffffffe4a88a483f297ffd801df8410475705],
pack [0x7cbbcfee50000616000ce21a1017fff820112a12000407fffff001d6800060f70fee838e8e5],
pack [0x35bcfe983d99be9f030cc200fe8bff47feee00dfff3d000000c0000000208000001044101a],
pack [0x7fe43017fffffdffffff3fffffff400fdfffdfffffffffffffffffffffffe81fffc1047d7ff]]),(inflate 432 76 (hi &&& lo) [ pack [0x43efe7b796d83101442],
pack [0x67400300000101442],
pack [0xfffffffffffffffffff],
pack [0x208020000000000000]]),(inflate 432 76 (hi &&& lo) [ pack [0x4577f8df693fdffffff],
pack [0xe100b5b0d6d87c00000],
pack [0x76ff7b7f6d8fefebbd],
pack [0x46ff4a4f292783fffff]])] (minus hi lo) [[0x0,0x0,0x1,0x1],[0x1,0x1,0x0,0x1],[0x1,0x0,0x0,0x1],[0x1,0x0,0x1,0x1],[0x0,0x1,0x0,0x1],[0x1,0x1,0x1,0x0],[0x0,0x0,0x0,0x1]] [19]) (Trim.mk 132 [[ pack [0x308e39c33c8c6e5ff6e7e41bc83de7fc9],
pack [0x378fe1833f1e267ff6e4c01bc83de7e09],
pack [0xcf71de7cc3e3d980091b3fe437c2181f6],
pack [0xfffffffffffffffffffffffffffffffff],
pack [0x0]],[ pack [0x400000000000000000080000000000000],
pack [0x600000000000000000080000000000000],
pack [0x0],
pack [0x600000000000000000080000000000000],
pack [0x0]]] [ pack [0xf8bc1e76ecf5b77eefdbffffb7cc381ce],
pack [0xf8ea3fdffc99eeffbefffffffffffffff],
pack [0xd8fe3ffff8fddfffff3ffff847ffc39f8],
pack [0xf0fe3ffffcfdfffffffcff7ffffefdfff],
pack [0xc84223cd14c8328112f8d81c700e381f6],
pack [0x10bc047208bccd7ee10403e048f1c7e39],
pack [0xf0fe006f00fcdd7fe187ff9bce3dfff89],
pack [0xf8203d9ef411a2fc1e7fff1fff0f3e7cf],
pack [0xf8141e70ecbd4969dd23fffdfffffffff],
pack [0xe8423bcd14c8788190ff9353eea9bf7ad],
pack [0xe8fe3ffff8fddfeb7f3f6fafdf577efdb],
pack [0xb8fe3ffff8e5ff96efdb24e5b9f2dde77],
pack [0x78f81e70ece5ffde6fdf3fe7bff3c7ff7],
pack [0xf8fe3ffffcfdfffffffffffffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x7f9faaa8ffcca8db4d52d51ffdffff555b3dfad9fbdffffffddef7fffffffff6e57f],
pack [0x7fbf9bfbffee665fb66eff7fffffff37eedfff76ffffffffffffffffffffffffd27f],
pack [0x7e4465843fd1d9a8dbf17087f8fff8cb1d27f8e939cffffff88e73fffffffff27dbf],
pack [0x7ed6edddbffbfbeefff77bb7f8fffddbbf77fdfbb9cffffff88e73fffffffff2753f],
pack [0x7e0400803fc0000800001007f8fff8010001f80039cffffff88e73fffffffff2403f]]; let ends := pivots (width 271) 31 baseCode; let startsPilot := (width 271) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 271 startsPilot (fun x => ([ pack [0x180601000c1240000000000000000000],
pack [0x140701000412400000324000000001c0],
pack [0xc070100081240000030000000000180],
pack [0x1c0301000c02400000324000000001c0],
pack [0x180000000c0000000000000000000000],
pack [0x40700000012000000324000000001c0],
pack [0x40700000412000000324000000001c0],
pack [0x1c030100080240000002400000000040],
pack [0x1c0701000812400000324000000001c0],
pack [0x1c0500000c10000000124000000000c0],
pack [0x8040100080240000022400000000140],
pack [0xc0301000c10400000324000000001c0],
pack [0x401000412400000300000000001c0],
pack [0x0]][x]?).getD 0) (groupPaths 5 (width 271) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x13fffff0ffdfc3]; let hi := pack [0x1200000081d000]; Veto.mk 53 [(inflate 53 42 (lo) [ pack [0x2600001a085],
pack [0x31ffffc4a7a],
pack [0x1fffffbfcff],
pack [0x2fffffff2ff]]),(inflate 53 42 (lo) [ pack [0x1fda70577f],
pack [0x8000061905],
pack [0x37f6c9deafa],
pack [0x3ffffffffff]]),(inflate 53 7 (hi &&& lo) [ pack [0x6e],
pack [0x46],
pack [0x7f],
pack [0x0]]),(inflate 53 7 (hi &&& lo) [ pack [0x8],
pack [0x6f],
pack [0x6f],
pack [0x67]])] (minus hi lo) [] []) (Trim.mk 11 [[ pack [0x61c],
pack [0x0],
pack [0x7ff],
pack [0x7ff],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x5f3],
pack [0x3ff],
pack [0x7ff],
pack [0x7ff],
pack [0x3e3],
pack [0x41f],
pack [0x61f],
pack [0x10],
pack [0x45f],
pack [0x3e2],
pack [0x7fd],
pack [0x7ec],
pack [0x7ff],
pack [0x7ff],
pack [0x7ff]] [[],[]] [])),
(let baseCode := [ pack [0x7ff],
pack [0x7ff],
pack [0x7ff],
pack [0x7ff],
pack [0x7ff]]; let ends := pivots (width 11) 31 baseCode; let startsPilot := (width 11) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 4 11 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 11) startsPilot baseCode [15, 16, 17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) (let lo := pack [0x3]; let hi := pack [0x0]; Veto.mk 2 [(inflate 2 2 (lo) [ pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3]]),(inflate 2 2 (lo) [ pack [0x3],
pack [0x0],
pack [0x0],
pack [0x3]]),[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H6
namespace LaneCover.Pivot.Shores.H6
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 56 58) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H6

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 15032385536 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 15569256448 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 56 58) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H6.gone occ
