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
namespace LaneCover.Pivot.Shores.H17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x15d329ac54eb94e5d54d62634],
pack [0x1c492485724124491d242a2a7],
pack [0x1cc964a55249264999252b2b6],
pack [0x13369b5a8db6d9b660dad4d48]]; let ends := pivots (width 97) 15 baseCode; let startsPilot := (width 97) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 97 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 97) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x16eb79e00048120c919f3f]; let hi := pack [0x10dc6e006f2febf8c2660c0]; Veto.mk 91 [(inflate 91 38 (lo) [ pack [0x29ffe67fff],
pack [0x29a7e07fff],
pack [0x29a7e1ffff],
pack [0x0]]),(inflate 91 38 (lo) [ pack [0x1e785fa108],
pack [0x3fffffffff],
pack [0x175cbf9295],
pack [0x0]]),(inflate 91 12 (hi &&& lo) [ pack [0x3],
pack [0x0],
pack [0xfff],
pack [0x0]]),(inflate 91 12 (hi &&& lo) [ pack [0x494],
pack [0xfff],
pack [0x3],
pack [0x0]])] (minus hi lo) [[0x1e05c20e,0x1e02aa8a,0x1e00208a,0x0],[0x27f81ff3,0x0,0x0,0x0],[0x2b16fbd0,0x3fffffff,0x20aaaa95,0x0],[0x3e53e57a,0x21541070,0x1eb9456f,0x0],[0x182820a8,0xa94565,0x215fff90,0x0],[0x21f7df15,0x1ea9450f,0x3ff7ffff,0x0],[0x1ee1805,0x2156baf0,0x1fed556f,0x0]] [2, 52, 58, 73, 81, 91, 95, 96, 102, 104, 112, 118]) (Trim.mk 23 [[ pack [0x7fbae8],
pack [0x4500],
pack [0x7fffe8],
pack [0x7f82f8],
pack [0x7f82e8]],[ pack [0x7fc7ef],
pack [0x0],
pack [0x7fffef],
pack [0x7f82fb],
pack [0x7f82eb]]] (inflate 23 8 (pack [0x7d14]) [ pack [0xff],
pack [0xff],
pack [0xcf],
pack [0xaf],
pack [0xef],
pack [0x12],
pack [0x12],
pack [0xff]]) [[],[]] [])),
(let baseCode := [ pack [0x1510c8d1618aa2191a2c3154432345862a886468b0c5a28d4431628d63459443462d144a218b14691a2ca21831549a54914c5a28d4431a289443125554c8d166256a219510c],
pack [0x13ad55666aae75aaaccd55ceb55599aab9d6aab3355799d0eb54d55615998eb52abcce875aa6aab0accc75a955dc937799a5799d0eb5599d0eb55b6732556662b9e75ab3ad5],
pack [0x1108404440aa21080888154421011102a884202220558884421041044111042142ac4422108208220888210a1550db561dc55888442118884421124612404442a1a21091084],
pack [0x1ef7afbb8f53def5f771ea7bdebeee3d4f7bd7ddc7a9777bbdebbefbbeee3bdebd4bbbddef5df7ddf771def5ea612498223a9777bbde9777bbde9278edafbb8d4e3def5ef7a]]; let ends := pivots (width 553) 15 baseCode; let startsPilot := (width 553) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 553 startsPilot (fun x => ([ pack [0x198],
pack [0x198],
pack [0x110],
pack [0x0],
pack [0x0],
pack [0x88],
pack [0x198],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 553) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x239cc088f3e39cc088f3e7bdc199f79ce6088f3d77f9e730618502239ef7ffddfe79cc18614088e7bdffffffbffffb9cffdce7808d80ccece7bdcf7b]; let hi := pack [0x808880000080888020014199000004088800efb00024f3cd0223618e003bec00093cf34088d8638004000003d800bec005800000cc8ce0014002]; Veto.mk 478 [(inflate 478 282 (lo) [ pack [0x801f0000000dec00fc41180000000000000004000007b0080004000200400],
pack [0x0],
pack [0x5c000b80805f8001700000020380000000002038000004000000002000241f3e01402],
pack [0x3fa3fff47f7fa07ffe8ff213fd003ee7ff213fd003ee7ffbfffff84fd04fd3e0c1febfd]]),(inflate 478 282 (lo) [ pack [0x3001060020e80090c004201180010c064201180010c065fdada680180018440003a074],
pack [0x3fa3fff47f7fa07ffe8ff213fd003ee7ff213fd003ee7ffffffff84fd04fd7e0c1febfd],
pack [0x4a0a8941519a01a9282a01125001224ea01125001224ead56486042504254a040668cd],
pack [0x5c000b80805f8001700dec02ffc11800dec02ffc118000000007b02fb0281f3e01402]]),(inflate 478 95 (hi &&& lo) [ pack [0x7fa0f80c1e00307801819ff5],
pack [0x0],
pack [0x7fffffffffffffffffffffff],
pack [0x0]]),(inflate 478 95 (hi &&& lo) [ pack [0x30190e046438112120a40],
pack [0x7fffffefdfffbf7ffdfdffff],
pack [0x7fa0f81c3e0070f803839ff5],
pack [0x0]])] (minus hi lo) [[0x402e4,0x150150,0x10010,0xc0bc0b],[0xfff000,0x0,0x0,0x0],[0x621621,0xeafeaf,0x4004,0x150150],[0xcabdfb,0x200200,0xcafcaf,0x0],[0x10c1b,0xa40a4,0x3f03f0,0x0],[0x340340,0xc0bc0b,0xf5bf5b,0xa40a4],[0x104104,0x150150,0xcafcaf,0x200200]] [2, 52, 58, 73, 91, 112]) (Trim.mk 172 [[ pack [0xffdfe7feff3f2aff4d9fdffbfff7fefffff6ffdf800],
pack [0x4100020100000009002808000a02000000c000000],
pack [0xffdfc7fef73f0aff0d9ffffbdbfffef6fff6ffdf800],
pack [0xffbee7fdfe3ffefff69fd7f7fff5fdffffff3fff800],
pack [0xff9ec7fcf63f0aff049fd7f3dbf5fcf6fff63fdf800]],[ pack [0xff9ffffcffff2bff4ddff7f3fffdfcfffffeffdfeff],
pack [0x4100020100000009000808000202000008c000000],
pack [0xffdfdffef7ff0aff0d9ffffbdbfffef6fffeffdfeff],
pack [0xffbefffdfefffffff6ffd7f7fff5fdfffff73ffffff],
pack [0xff9edffcf6ff0aff049fd7f3dbf5fcf6fff63fdfeff]]] (inflate 172 41 (pack [0x6120030900f500fb60280c240a03090009c020100]) [ pack [0x1ffffffffff],
pack [0x1ffffffffff],
pack [0x1fdefcffffb],
pack [0x1bfdf3ffff7],
pack [0x1bdffffffff],
pack [0xeffea871ff],
pack [0xef7ffc71ff],
pack [0x176fbfdb6c0],
pack [0x1ffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xd729cba93b2a595219aaa6495a713b295a713b2936e3b492a949523292a466aab3555924949523292a46448a6aab2a4335559269a569c4ecaa75ca72ea4eca9654d0ca4aa9191145314d94a9a19aaea6569c4eca569c4eca569c4eca569c4eca569c4eca6dc76926a5a7569c4ecada969d5a713b2b4925490ca48a9191045314594a9219aaaa6569c4eca569c4eca569c4eca569c4eca569c4eca6dc76926a5a7169c4eca9a969c5a713b2a49270a21a969d5a713b2b5352d3ab4e27656a21a969c5a713b2a5352d38b4e27654e1b6366d8d9a930bd22a64e5ea4c5f563eac74d56d4d58c1aa9d729cba86a656306aa75ca72ea1a995ad594dab36a539aa535e,0x1521949523292a46448a62b2952195a713b2a9d729cba93b2a592569c4eca569c4eca4936e3b4aa548652548ca4a91912295a713b2a9],
pack [0x7db76dcb6fb76b73abbaf2ed3edf6fb53edf6fb5afbefadaef7b3996f6732f6dd7b6ebb6d7b3996f6732dcd6f6dd6e757b6ebb75d4fb7dbed6df6ddb72dbeddadc9d5bcd9ccb726b7755cdb93abbaaf2cfb7dbed4fb7dbed4fb7dbed4fb7dbed4fb7dbed5f7df5b673ed8fb7dbed99cfb63edf6fb66db5c9d5bcd9ccb726b7755cdb93abbaaf2cfb7dbed4fb7dbed4fb7dbed4fb7dbed4fb7dbed5f7df5b673ed8fb7dbed99cfb63edf6fb66db7cbad9cfb63edf6fb65b39f6c7dbedf6cbad9cfb63edf6fb65b39f6c7dbedf6cf97bdd5ef75b9973de992a49ee659ecafd95fd7cd7d73d7ae5b7db76dcab92cf5eb96df6ddb72ae4bd7b2bd7656fbdf7dbdfbb,0x173ab7b3996f6732dcd6eeb9b73ab3edf6fb5b7db76dcb6fb76bb4fb7dbed4fb7dbed6dafbefabbdceadece65bd9ccb735b3edf6fb5b],
pack [0x10040100020409430920c249080402010804020122082092ad601112c0222401120089249601112c02225086401128612008924104201008000401004000810250d84b0e0889434324190ca1b0920cc24201008042010080420100804201008042010080441041261080420100805842010804020149250d84b0e0889434324190ca1b0920cc24201008042010080420100804201008042010080441041261080420100805842010804020149259b298420108040201530840210080402b298420108040201530840210080402b310844421121922980920494864940a6814d1505515081020010040100092420408004010040024916829150522b5a50b5a12,0x14309601112c02225086482194309080402000100401000204092420100804201008049220820ab50c2580444b008894219080402000],
pack [0xeffbfef3fdfbf584f5c33d49f7fbfdf9f7fbfdf93df7dc933183eeeb07ddd78eebc77524983eeeb07ddd617978eeb09ebc775279e7dfeff7effbfeffbcff7efd6127ac11f77584bcb866f2c24f5c333d7dfeff7e7dfeff7e7dfeff7e7dfeff7e7dfeff7e7befb925ef7fbdfeff7e97bdfef7fbfdfa4926127ac11f77584bcb866f2c24f5c333d7dfeff7e7dfeff7e7dfeff7e7dfeff7e7dfeff7e7befb925ef7fbdfeff7e97bdfef7fbfdfa49260c317bdfef7fbfdfa62f7bfdeff7fbf4c317bdfef7fbfdfa62f7bfdeff7fbf4c1ef7a7bde94269ca0f6d7b6509a65150a2a1091a909f7efdbfeffbfef3f6d7dfbf6ffbfeffbcfdb508c55098ab2c639ec63dc,0x184f583eeeb07ddd617970de584f5f7fbfdfbfeffbfef3fdfbf527dfeff7e7dfeff7e493df7dccc613d60fbbac1f77585e5f7fbfdfbf]]; let ends := pivots (width 2477) 15 baseCode; let startsPilot := (width 2477) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2477 startsPilot (fun x => ([ pack [0x7ecefde5fffffbf033ff033fad4ff3fff],
pack [0x7ecefde5fffffbf033ff033fad4ff3fff],
pack [0x4282a1c1c6639a3020e3020c210bd1f13],
pack [0xc0c0404066698c0030c0030840183632],
pack [0x662980000000000000181633],
pack [0x344c58a1b998615013d5013f0846329cc],
pack [0x7ecefde5f99d63f033ff033fad4e729ed],
pack [0x7ac2fd64799d63a0303a0301ad0c600cc],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 2477) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x6ffbffeffeffbffdfa6634000000cffffc420308818000c7f7fdfff7ff7e9c4680000019ffffeffbff1080c220600301fefffbffefffdff877ffdffdffbffeffdffc889f87c230000000003fffffbbffbfffbffbfffdffdfffde0f00c2100c22030840611030030004203000881800037ff7fff7ff7fffbffbfffbc1e0184201844061080c22060060008406001103000040f8094060c044860f8094060c0448604000805bc77f1bc6f1bc100841000000021b22100000010d84a12b3ffffff]; let hi := pack [0x1000000001000000000180000018000002a118140c0c24080800000000000030000003000000100000a8460413009038000000000000000000000000000000000000006060318300e0380c00000044000000400000020000002180c6050c60501814230209809037ea1182fd44c17bec80000008000000400000043018c0a18c0a0302846041301206fd42305fa8982f7d8307d403053e8230507d403053e8230506dd1684180004180200c504220180c071000020000038001004000000000]; let ij := (mergePlanes (inflate 1531 732 (minus lo hi) (lookup2 732 7 104 5 [ pack [0xf],
pack [0x0],
pack [0x0],
pack [0x7f],
pack [0x34],
pack [0x77],
pack [0x22],
pack [0x8]] [ pack [0xf],
pack [0xb],
pack [0xb],
pack [0x14],
pack [0x5],
pack [0x1f],
pack [0x1c],
pack [0x0]] [ pack [0x5383008a82bb7d4d7ec78fccf42941804554dbec78fc15dde67820e10e1fffffff07087053fffea7ffff62163e1832a9483000aedbf015dbbf11ccccf3354a41800576df80aeddf88e666799e2b4f15a7eac38afffc9497fe07f07b],
pack [0xdda31fff7fe7f375e4c1f3910feed1cc44545e4c1f381515c88028e74e6667199d473a7351d6efbbaddc60e81e01cdeeda31fff9bf801512b90e1111044f76d18fffcdfc00a895c8708888226acd9566c9b53bbaaa9090806fc741a],
pack [0x6fefffffc010241800003000002fdc002240033ffffe0074000000444111000000000fffe01fffc40001400000000007fffffffffffff0000000000000003fffffffffffff80000000040000000000000000000000006e4297]] [ pack [0xffe000000b6f6dc7fc00ff8008],
pack [0x1e3c03fb6f6df80001000036],
pack [0x49092000000000000]])) (inflate 1531 283 (minus hi lo) [ pack [0x4160021f305998e2cc703983ff3fd32d6cc703982070050041f87fcc00030640e09bec0],
pack [0x2086421c305f9fe3fc832182040070843fc8321820400708400780f01e03c0000000000],
pack [0x5f79bde3cfa0601c037cde7c03c00c528037cde7c03c00c5280180300600c3fffffffff],
pack [0x0],
pack [0x3eff89f7fd9ffffdffffffe9ffffff395ffffffe9ffffff397fffffffffffe730b1fffe],
pack [0x20001c10038000018000001c0000001098000001c000000108000000000001bf1460003],
pack [0x200000100000000180000000000000001800000000000000000180300600c0000000000],
pack [0x5fffe3effc7ffffe7fffffe3ffffffef67fffffe3ffffffef7fe7fcff9ff3e40eb9fffc]])); let yx := (inflate 1531 283 (minus hi lo) [ pack [0x3e19bdf0cfa0601d830cc67c18c08c529830cc67c18c08c528080100200401bf1f6413f],
pack [0x1b51420003],
pack [0x7ffffbffff7ffffffffffffbffffffef7fffffffbffffffef7fffffffffffffffffffff],
pack [0x400008000000000000400000010800000004000000108000000000000000000000],
pack [0xa67c0113e787e03cb3089ca10530d683cb3089ca10530d68578a715e29c1ff0868e87],
pack [0x5ffd87efec98781e43feff67dffecf39e43feff67dffecf39fec7d8fb1f63e40eb9fffc],
pack [0x1e1bc5e0dcc7e7fc3f0dc6e438c1bc9483f0dc6e438c1bc9481a0340680d00000b043bc],
pack [0x200038100320000180000018000000421800000180000004200180300600c1bf1460003]]); Veto.mk 1531 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let marked := pack [0x1ffafb000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000]; Trim.mk 516 [[ pack [0xbff7797947fffffff7feef2f28fffffffe00504ffdedfbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffff42453ff24c9807ff3171602cb0],
pack [0x88e86a0000000000110d1d4000000000000000c000008000000000000000000000000000000000000000000000000000000000000004932700000282900410],
pack [0xaff5585007fffffff3feaa0b00ffffffffffaffffdec78f7fffffffffffffffffffffffffffffffffffffffffffffffffffffff42453fe0000007fc0000002cb0],
pack [0xfffff7ffe7fffffffffffffefcfffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff42453fffffff07fffffff028a0],
pack [0xaff5505007fffffff3feaa0a00fffffffe00004ff1ec78f7fffffffffffffffffffffffffffffffffffffffffffffffffffffff42453fe0000007fc00000028a0]],[ pack [0xfff779794ffffffffffeef2f29fffffffffffffff1fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffde4ffff24c9847ff31716cecb1],
pack [0x40088e86b0000000080110d1d600000001ffafb00c12040800000000000000000000000000000000000000000000000000000009caa800493279800028290051a],
pack [0xeff558500ffffffffbfeaa0b01fffffffe00004ffdfe7cf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffd64fffe0000007fc0000002cb1],
pack [0xbffff7fffffffffff7fffffefffffffffffffffff3edfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff6bf57ffffffffffffffffffbef],
pack [0xaff550500ffffffff3feaa0a01fffffffe00004ff1ec78f7fffffffffffffffffffffffffffffffffffffffffffffffffffffff42457fe0000007fc00000028a1]]] (inflate 516 127 (pack [0x500aafaff00000000c0155f5fe000000000050000e1387080000000000000000000000000000000000000000000000000000000b5ba801ffffff803ffffffd75e]) [ pack [0x7fffffffffffffffffffffffffffffff],
pack [0x7fffffffffffffffffffffffffffffff],
pack [0x7fffffffbfdffffbffffffffffffff65],
pack [0x7effffffffbfffdffffffffffffffe37],
pack [0x7effffffbfffffdbffffffffffffff35],
pack [0x35d75b5d75e4df3e7b7eff711d1cc0ef],
pack [0x1ffff9ffffe4ddbd1b6edf7ddfdff7ff],
pack [0x7ffffffffff3b47cd6ddbeeab6b7afff],
pack [0x7efbffefbfeb6fffffffffffffffffff],
pack [0x7fffffffffffffffffffffffffffffff]]) [(inflate 516 19 (marked) [ pack [0x0],
pack [0x7ffff],
pack [0x0],
pack [0x0]]),(inflate 516 19 (marked) [ pack [0x0],
pack [0x0],
pack [0x7ffff],
pack [0x0]])] (inflate 516 19 (marked) [ pack [0x1999e],
pack [0x1999e],
pack [0x0],
pack [0x7ffff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x66661],
pack [0x66661]]))),
(let baseCode := [ pack [0x516358a3458a358d16a16b0b5ad5abd76aa753a54aa55458e28d1628d6345aaaa2c51468b14691a2d554ad5a915552ab54ad555abab54aaab54ad55ab5756b14ac554aaaad5d5a8a562a5556ad5d5aaa555aab56aa6b67aa494a494aad4eab555162458e28d28b1ac51a2c51ac68b509484a56ad4eab552a9549ea753d5dd2aa75956a75c4894ea557aed4a955c68b4ea75a955ebb52aa54956a54c4894aa553aad4a954c68b4aa54a954eab55276a4e949f577552b5aaa54b5a48e5a989256a455a48e5b59ad21642aead62121822b124aead6316180ab522aead5690b2156244ac424314562495a90ab18b0c155a915756ab49d3621218a2b69ab6316182aa,0xb1c51a516358a3458a358d16a155552aaaa8b122c71469458d628d1628d6345a884a212a95556b67ad48aa290455545891638a34a2c6b1468b146b1a2d42aac68b6345ad48aaaaaa955a95575752a54a952a54a952a56ab552a50ad5a12622a55ab62cc156a5a9685a1696ca232b288cac51a468b58a348d16b14691a2d628d2345aaab551638a3458a358d16aaad5458a28d1628d2345ad56258e3458e348d56b5589638d1638d2355ad48a93b5a9d4ea8b1c51a2c51ac68b555458a28d1628d2345aaa95ab522aaa556a95aaab5756a95556a95aab56aead62958aa95555abab514ac54aaad5abab554aab556ad55d6cf5596b596b55abd76aaa2c48b1c51a,0x5559442a594465651195a9268b248e24846a569b288caaaa8b122c71469458d628d1628d6345aaa8b122c71469458d628d1628d6345aaa9554aa955545891638a34a2c6b1468b146b1a2d462d18b556a66ac492a5555208aaa8b122c71469458d628d1628d6345aac4896244ac492aaeaeaaa55556a55611149625322c8228911a195944657554a9651195a6ca232aaaa2c48b1c51a516358a3458a358d16aaa2c48],
pack [0xb32bcaaa7caaa7a99aab3959ceedd9b0a7a5d2e74ba5dccaeaa9f2aa9ea66aeee657554f9554f53357756edb9ccf56bb756dddddb6535aebb756ddddbb6ca7756ddd5aeeeedb29bab6ead7776edb29ebd75ebbb76e6355ae59ce59ceeecd8533732bccaeaa9d995e5553e5553d4cd559cace776ecd853d2e9749763b1b02b5ba5cad5a5cd6ef4bab73614d6adcd4ed4ba5ceadcd8535ba5cad5a5cd6ef4bab73614d6adcd4ed4ba5ceadcd853d257a4af496c0af4e9d6ebd7adbc2db6fb99cee733bc2db7d77de8f399d94e1460a5a77339d94e1460a9677399d94f6f479ccee6b9c6ac3474ee673b9d671ab0d473b9cceca7b799ee3561a3a779cee3561a8e7,0x95d553b32bcaaa7caaa7a99aaf7775fae9b995e657554eccaf2aa9f2aa9ea66a851a146eb7776355adce66e92674dccaf32baaa766579554f9554f53354eeec6ab6355adce67bbbaf756add6cadebd7af5ebd7af5ebd5aad5ebd3ab594635a6756b28c5acfb3ecfb3ecfadd655375954dd553d4cd5aaa7a99ab554f53356aa9ea66aeead732baaa7caaa7a99abbab5ccaeaa9f2aa9ea66ab72bcaea7caea7a9daadcaf2ba9f2ba9ea76adce6693ce974bb995d553e5553d4cd5ddccaeaa9f2aa9ea66aeeaddb7399ead76eadbbbbb6ca6b5d76eadbbbb76d94eeadbbab5ddddb653756dd5aeeeddb653d7aebd776edcc6ab5cb39cb39ddd9b0a66e657995d553,0x7759c6a73acaa6eb2a9bb9edd78d568d554e6fb75954de9b995e657554eccaf2aa9f2aa9ea66a9b995e657554eccaf2aa9f2aa9ea66aeebdd7eeb74dccaf32baaa766579554f9554f5335428d0a3776355adcce6775d24ce9b995e657554eccaf2aa9f2aa9ea66aec6ab6355adcce7ad95eebdddd5ab767153cee76f5e355a3553a9bacaa6f75e9ceb2a9bedd65537a6e657995d553b32bcaaa7caaa7a99aa6e6579],
pack [0x8952514925149522130638318810302a24b258c964b12255452094525488488912aa2904a292a442446081218446122460911102051848a246091102040a24609118488881028a3048c24440810288d2469220408d58948c318c31888181510c8952255452044a928a4928a4a9109831c18c408181512592c96c0e0702a9824b1c184b1ab1296304605460c11a910964b18c118151824b1c184b1ab1296304605460c11a910964b18c11815125ba4b7496c0aa468d108f1e21715493d210c4861171549213298421088145524ac8a242188145524ab222430881444c2108448418aa4958944843121822a9255891218440a22a2a65524ac4a2a2d25524ab122,0x4aa8a4089525149251495221344445a488644a912aa290225494524945254884d493524884445589490c228bb564322548955148112a4a2924a292a4426888ab125589490c222223c460c1240a78f183078f183078f184c278f1a30912420a346122485044210842108424a0994282650a8a429109514852212a290a44254521488488c24895514825149522122309225545209452548848c9525548255495261232549552095525498490c2211192c96244aa8a4128a4a9109112255452094525488488c10243088c2448c12222040a3091448c122204081448c1223091110205146091848881020511a48d2440811ab12918631863110302a21912a44aa8a4,0x44951742141328504ca1218082562456629284328265088644a912aa2902254945249452548848644a912aa29022549452494525488488d11688844322548955148112a4a2924a292a4426a49a92445589490863445176ac8644a912aa2902254945249452548848ab125589490862481488f11118304545a184840609589158a4ca141328441908504ca10ca0994221912a44aa8a408952514925149522121912a4],
pack [0x7ffeffffeffffefffdbc21e108f1e1455a6d3684da6d1fffbfffbffffbfff688fffdfffdffffdfffb4478f1427b479a3878e111e28ade68c3878e11e3c515b878e11e6888f1456c3c70f34478f14568e3471a3c7887eee68610861088f0a2adfbffefffbfffbfff7ffff7ffff7ffede10f08478f0a2ad369b4db783c14555e26d0f1e6d0fddcda3c428ab78f10ffdeda6d08f10a2ade26d0f1e6d0fddcda3c428ab78f10ffdeda6d08f10a2ad36dc6db8db5155470e188c183141fb6b142f3509ed41fb6a0caa0fdef6a2b5eb8f7f5a85e6a2b5eb8f5fda84f6a2b4507ef7b50be6bd71efeb50bcd427daf5c7afed427b515a2c3795eb8f7f5ac33d5eb8f5fda,0xff7fff7ffeffffeffffefffdb84446268fdfff7ffdfffdfffbffffbffffbfff6fae3eb88c4447eee6a13db0ed987efffbffefffefffdffffdffffdfffb7088fddc7eee6a13da22230478f1351560c1e3c60c1e3c60c1e6f360c1c3cd6b8df5b879ad71afb41d0741d0741ab8eefae3bbeffff7ffedfffefffdbfffdfffb7fffbfff688f37ffefffeffffefffda23cdfffbfffbffffbfff6fbfeffbfeffbfeffbdbeffbfeffbfeffbfef6a13d9ed09b4da3fff7fff7ffff7ffed11fffbfffbffffbfff688f1e284f68f3470f1c223c515bcd1870f1c23c78a2b70f1c23cd111e28ad878e1e688f1e28ad1c68e3478f10fddcd0c210c2111e1455bf7ffdfff7fff,0x44d619fdd71ddf5c777d427f7afbb8fbbffdf40ae3bbe8fdfff7ffdfffdfffbffffbffffbfff6fdfff7ffdfffdfffbffffbffffbfff688e11888c47efffbffefffefffdffffdffffdfffb7d71f5c447eee6a179b8461db30fdfff7ffdfffdfffbffffbffffbfff68fddc7eee6a179a6a2a88c1111e3c4586fe750bf9ebeee3efff77d71ddf5867f75c777d02b8eefa3f7ffdfff7fff7ffeffffeffffefffdbf7ffdf]]; let ends := pivots (width 5391) 15 baseCode; let startsPilot := (width 5391) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 5391 startsPilot (fun x => ([ pack [0x1ff9ff7feffffff3fbffbffffffffff8771f6eff1fc7f1f8f9ff0f8fdb7effbf7fdffffffbfffebf3fbff7ffffffffffff],
pack [0x1cf9ff7feffffd73fbffbfffffffffe0771f6dfbfefdff7fffffefffdbbfc7f1fc7e3e7fc3e3f7fefff5f9ffffffffffff],
pack [0x7f060684063c3e0d0fe1f07cccc5cf807122f8fe7fafebf1e8fe3f48be3f9febfafc7a3f8fd39cfffce7ffc4c442783c6],
pack [0xb31871e8fc4dee3030900b34ccceb1870054374f93f0fc76670ec7950dd3e4fc3f1d99c3b1e5fffe3ffff1c5449bc9c59],
pack [0x350000c000006a0000c00000ccc481811000304e13a0e870680e07000c1384e83a1c1a0381c7deff3ef7f9c0040248040],
pack [0x1c29fd13af9f3153f8b2bf7cb33303e0661f6cfb1ac5f078f95b0f8fdb3ec6b17c1e3e56c3e386301c3180e3a3bfc96dbf],
pack [0x1ca9bf7fefbfb951fbffbffeb333b7e0771f6cfb1ec5f178f9ff058fdb3ec7b17c5e3e7fc16382100c108063bfbfdbffbf],
pack [0x17d87a61607b7eb32b41a0f97333b578221802040502018081240a02008101408060204902800b5fcfdafe7c3bb2527220],
pack [0x899512c9140910e0b319440000028044016ddbeefdbf5fae5be5f05b76fbbf6fd7eb96f97c70000000000062406d76e0],
pack [0xd800001]][x]?).getD 0) (groupPaths 7 (width 5391) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x1000000000040000001780c9c9f00180000000007f0030000000000fcaefe00fde0eeaef007dde0ef95dfde0ef803d5dfb07600fcaefa03a03e5608017c0ff03eaf7d14410000000000000a01e01fcaf7e969464e4f800c0000000003f80180000000007e577f007ef077577803eef077caefef077c01eaefd83b007e577d01d01f2b0400be07f81f57be8a208000000000000500f00fe57bf4b4a003dfefdffd601fe000f2405fbefd7ef8202c03fdf7eb00ff00079202fdf7ebf7c101601fefbe003fc9de93955c0050034155286ff7e82b005dffefd004fa9dfefd004be9dfa5ddffefd0011cd1bfdfa0022e637fbf29176906b9754a5b4835f2a,0x33efffff7fffeffffdfe3e807dfffffff7ff8c26500e20000000000000001284022000000000000498278e0e60b0a03840000000000000002c008032016f83e5004a2080000000000005e01805beb2b40e0b211effffdfe3e807fffefff7fffdffffdfffffefff194c201c40000000000000002508044000000000000c124fc830ac080e10000000000000000b00200f07900b7e500451040000000000002c1f806016f4103b21acae08208104104204194ca5020c2950139c2950139fffffffe7efd7ffe070000000180000000e000000030000000008080000000001010]; let hi := pack [0x401001f10c0000007c40000000e87b2626083e00800180078087c010003000f000101cf000001410e7800000068200000073c28200001cf0341003c03c1a0f300027009c14082a29c4105802c010001ce1ce03408129299313041f004000c003c043e0080018007800080e7800000a0873c00000034100000039e14100000e781a0801e01e0d07980013804e0a041514e2082c016008000e70e701a04094945f8201000000fe01e7f0000a0010001000051fc0008007f00f3f800050008000800028fe000403fb3b6676c4aa231a8c4008ad780000044b4a00010088305620100883416205a0000000c60e326400018c1c19c804002e012c90608158096480c5,0x40100000800000000200c001800000000000331183e10300e60030000e00095239020b004002001000401131990c0f860c039800c00038004220440480102c0820a10e2082c0100080000f02404008423044c2210000200c001800000008000000000000000000660317c20601800073001c00128572041000b0040020200001cc0393e18300c00039800e001088110098240080820a0a71041000b0040001603c09010088c4c20240000000000000000000000011000b2841000b2840000000001000001f801c003fe00c003ff0038007fc018007f874702004007f0e8e0]; let ij := (mergePlanes (inflate 3829 1455 (minus lo hi) (lookup2 1455 7 278 10 [ pack [0x9],
pack [0x76],
pack [0x0],
pack [0x7f],
pack [0x15],
pack [0x53],
pack [0x13],
pack [0x2c]] [ pack [0x334],
pack [0x121],
pack [0x120],
pack [0x2df],
pack [0xa7],
pack [0x3ff],
pack [0x20a],
pack [0x0]] [ pack [0x7fffffddffffffffffbeffedfbffff71ffbffc019c60044940001e417fffffff3c1e47f7bfbfe6ff3ffffffffee7bf7fef0dc000082501410843de1ffc002c2e03f03ffdff2fee3ffdfffe380c282018f0810b1e140b1e00408f01408994000004022800a01007f8e030a08063c2042c78502c7801023c0502265000001008a002804018181555ffbffdffff7fffbffffefff7fffdfffefffffffc5fea7be0100ea81b00aa9f63044030201008e9c8caa00001006038],
pack [0x7fffff22003fffffff618e1b81fb6f7d81e77c0de260247d850400c67ffffffec3e1b802404066ff3ffffff6def983cbfffc260009fc2141298001e7ffc3cc3c03f03f0a00d811800a0bfe201014201830400f060a030600203300a0398a00000200a000500007f88040508060c1003c18280c180080cc0280e6280000080280014000000000007e5e72f00cbcfe5e01f979cbc032f3f9781ffe03a015959ffffd57e6ff55fcbffbffffdfffffdffff55fffffffffff],
pack [0x7e77f91138f5bbefffa28e2d85f8013fe3effc0f806cfc5f0f9f014073ff8fff45e2d80a2631e6ff3addf7f0027fc7dfffce06033f7623e7c8003e1ffcc3dc3d000000f8d80360000a3ffe201040f818310e8b06207706008763020759804000083df00101e807f8804103e060c43a2c1881dc18021d8c081d6601000020f7c00407a000000aaa8021890f50410121ea0086243d41040487a000041fffffe03c3c03e2ac00fc2b00f0facf9acacfcac00019b90066b8]] [ pack [0x3db5ffffe04807fcdf00000020056dffffffcdf3807fe00ff14a017f8a500800000000],
pack [0x7ffeb6edff8000000000b6bc04a9216dd80000c000000000294000014a00000000000],
pack [0x5b5e0000048000000c00fffdff96dc00000000000400000014b51000a5a8800000000],
pack [0x49100000000000010000000000922000000000000000000ac0000056000000000]])) (inflate 3829 852 (minus hi lo) (lookup2 852 15 98 15 [ pack [0xacb],
pack [0x6cd7],
pack [0x50a9],
pack [0x0],
pack [0x4cc4],
pack [0x137f],
pack [0x4044],
pack [0x2fbb]] [ pack [0x3c32],
pack [0x2f1b],
pack [0x3ffd],
pack [0x4000],
pack [0x6364],
pack [0x7d05],
pack [0x1900],
pack [0x2fb]] [ pack [0x7fc60e0fa66343db3f1f7f1d98d0e1243981cc754d23f19fe3bf7ea69c87e6ffff679672679672e5ba44aaffa093707025900300649923023597394c484f1b60107025900300649923022586394c480e1801cbfffffffa3fc6ee38e618ef30cc37d7fffc007ffb8253929],
pack [0xf000c80380407cd833187fe010006138201900700804f019e03ff0040e06e6fffe98698d98698dba455e677f03480fbf7dfbfbfe7fdff3022deeb00807be98080fbf7dfbfbfe7fdff3022deeb00807be9810041fc6ee341fc6ee300000ef103c07d4e67c00c007801400b],
pack [0x3030c98392514003300703029450ff37e61930724a2c01980380b1251286e7c081679672679672e4aaffff1f5e600830dbec03007b5ed3ff2180b44a0c1098000830dbec03007b5ed3ff2180b44a0c1098000a3fc6ea3a3fc6ea380000d7df07c62b80f3ffe007f244123],
pack [0x7000c80380405800200001c00000ee2c2019007008080010000310000c06c7c080441442441442e422e4221f1c336cb265949024048120ff1177000007df03736cb265949024048120ff1177000007df036fcffffffffffffffffffe78d6503c0001006000e0078004003]] [ pack [0x300b011f3c0001ff5dff5d846],
pack [0x4e00fcc3e104b620b621d83],
pack [0x28bb8e1f03e083014101402a1],
pack [0x49a249a3a21]]))); let yx := (inflate 3829 852 (minus hi lo) (lookup2 852 7 102 11 [ pack [0x70],
pack [0x0],
pack [0x7f],
pack [0x0],
pack [0x4c],
pack [0x37],
pack [0x28],
pack [0x51]] [ pack [0x7a8],
pack [0x44e],
pack [0x619],
pack [0x1e6],
pack [0x29f],
pack [0x6a3],
pack [0x283],
pack [0x57c]] [ pack [0x6fff37ffffbfc3e7cfe7841fefe7ee231f80fc77472bc18783bc0fa39007c7bf0d238230238230a198a198c0fff3f07083840100200801ff10111f77c8410bf3f07083840100200801ff10111f77c8410beff1c03bf1d1c03bf1d7fffff77fffffdb1dfbc77ffb9ffbd31],
pack [0x1c36018f94124018001879030498feefe7e63ffbb3d83e607c4051d9e1fedf847a000000000000a110a110207fe410708384040180200cffc60045827000640410708384040180200cffc600458270006400001002a0101002a0100007dedffff02de367ff7e3bf240bec],
pack [0x1000080002414003300703009058efe400010000482801980380302410c6ff8409238230238230a088a0881f1f60000000040601c0300effe180604808007000000000040601c0300effe180604808007000300fc6a0100fc6a0100007d7557d5c0b01f3c37e1b8a40520]] [ pack [0x1d9ae551eef74006400160607f],
pack [0x327502a19148aa81f02160203f],
pack [0x3c30daaf8040003e0000000000],
pack [0x15400020004040]])); Veto.mk 3829 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x10,0x11,0x0,0xee],[0xff,0xff,0xff,0x0],[0xec,0xee,0x11,0x0],[0xca,0x26,0x0,0xdd],[0x23,0xdd,0x0,0x22],[0x11,0x22,0xcc,0x33],[0x4,0xd9,0x22,0xdd]] [3, 28, 31, 62, 69]) (let caps := (lookup2 1514 3 278 18 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0xc208],
pack [0x411a],
pack [0x3],
pack [0x3c31f],
pack [0x0],
pack [0x23763],
pack [0x27091],
pack [0x21062],
pack [0x1eff3],
pack [0x20]] [ pack [0x3efffffc080001000401ffe2000801803fdf7ff8210007010883c7c7c338fffc800200300638ff7edfffffe041000000200fff1100000c01efffffc107010800441e3e3785c7ffe4400001803471fedfffffffffffffffffff7dfbeffff100fe201fe003fc0077f800003bfc00003ff010201ffc00001fffe800400fff40020055d91b3b46d3b9e0d3ff90000018034ffffd000801ffe800400abb236768da773c1a7ff20000030069fedf02fc15be05f82fedb3ffffbfbff7fdfff7fdf],
pack [0x2f7d8000a900950885000007405d05880014000463110f192a8012223c004000e84b84b900806c51afac0005550888042800003ba0a02c40083800230f1918895400910478020007709425c80100d03bffffffffffffffffff7e7bf3a80520006400228004300003020b0001820b000312240000c1040c003b0a540001d852a0010e01e19064021200001d09425c800d8007614a80003b0a540021c03c320c8042400003a1284b9001cd8085001b010a0039004bdfdd870770ec3bf3fcf]] [ pack [0x38193d6f9ef0527e6fcfe00000000000400002002010ff27f7e4fefbf7cf681a53c6c6],
pack [0x1ff3fc79005fe1fe3c11084210842104420821188ffcfe4e1fc9c408406000421313],
pack [0x3580002810d5000014010000000000040000200180f0001b0003604083097e5ee0a0a],
pack [0x4a800000002b00000000000000000004000020000030000000000000040f002101515],
pack [0x810000002020]]); let marked := pack [0x2c000000000000000000000000000000001400000000000000000002000000000000000000006c508000000000000000000000000000000008380000000000000000000400000000000000000000d01a00000000000000000000700380000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000d80000000000000000000000000000000000000000000000001cc8000001100000029000383808000600001c0300]; Trim.mk 1514 [caps.take 5,caps.drop 5] (inflate 1514 869 (pack [0x37d8003fffffffffbfe001ffffffe7fc0208007fefffcfff77c38383cc70003ffffffcff9c700812fac001fffffffffdff000fffffff3fe1000003ffcfff7ffbbe1c1c87a38001ffffffe7fcb8e0120210842108420884104920490280eff01dfe01ffc03ff8807ffffc403ffffc00fefdfe003ffffe0003fffbff001fffdffaa26e4c4b92c461f2c007fffffe7fcb00007fff7fe003fffbff544dc98972588c3e5800ffffffcff960120fd03ea41fa07d0124c5c5d474718ee3a3bcef]) [ pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x16afffffffd7bf9ffffe1ef8fffffffe45703f7fffffa7fe3fdfcfffffffffffffffffdffcfffffffffffff07fffffffffe3d999d1fffffffffffffffffff9e1fff997ff3c7ffffffffffffbbecf6fcffffa7fe3bffffffffffffbbecf6fcffffa7fe39fdf3fbef77fffffff82],
pack [0xfeffffffffffffffdffffffdffffffffffff87fffffffffe3cd6ffffaffffbf9ff87ffefbffffc8fffae07f7ffd3ffffc7fd9998bffffffffffffff3c3ffffffe7fffcffffffffffffffffdbeef6fbfe9fffffffffffffffffffdbeef6fbfe9ffffffdf99bf33feffffffc17f],
pack [0x687ff57ff57fe97e1fe1ff0f79e99fa47e1787dfa7fa7fe37cd07ffeaff57fe97f87e1ff0ef3f48f4cfc2f87bfd3f4ffc77d999da7eafcdfa7f2f8ffc3e3fe1ffff77fffb7fdffebfefff52ba6b6fe7e9fa7fe3bfdffebfefff52ba6b6fe7e9fa7fe38f911f22fffffffffd7a],
pack [0x1f7c01f801f861e81e01e10f3e77f79fdf3fdfa207807843dc3efc003f01f861e80781e10f3cf3fbbfbe7fbfc403c0f0879c26667ffdffbf87b0f470c3d1c61ecfbefc71c781f0c3c0f861ef55bc9ef81e07843c41f0c3c0f861ef55bc9ef81e07843c707ee0fdc983fe080e9d],
pack [0x1fffdffffbfffffc5fd1fdefef7f7fddfbffc7df17f47f7bffffffdf7ffffffffc47f5fdefdefbbffbf7ff8fbe23fafef7ffe6667f8dd1bbf7fefa7efbe9f7df49a6ee7df7f7fffffbffffff6db5f07c5fd7f7bff7fffffbffffff6db5f07c5fd7f7bffffffffffbbbffffdfbf],
pack [0x1ffffffffffffffffffffffffffffffffffe3ffffffffffffffffffffffffffffffffffffffffffffffffc7fffffffffffffe6667ffbfd777feddfffbf7ffdfbb75ddbaebecc6db76636dbbfffffff9fffffffffcc6db76636dbbfffffff9fffffffffffffffff09840175ffff],
pack [0x1df95aadaaadd77efffbfffffef7f7bedd7ffffffffffffffffbf95555baadd77eeffffffffdf7dbbfbaffffffffffffffffffffffd77efedddfffff7efffbf7fefbbfdf7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1bffffffffdfbfffffff7effe9696e45badfffff7dbddb9dfff7fffffbffffbffffdfffeffd2c8b74b75bffffeeedfb73bffffffedffffffffffffffffffffffffff7ffffbd6b75deb5baefffffff7fdf6fdb9dfd6b75deb5baefffffff7fdf6fdb9dff7efefdfffdbffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1514 61 (marked) [ pack [0x1bfe48e019eac005],
pack [0x1b5fd7bf801f3ffa],
pack [0x85040a00070fff0],
pack [0x4a028407f80000f]]),(inflate 1514 61 (marked) [ pack [0x90082000103fff],
pack [0xc6060c07f80000f],
pack [0x138f9f1f807fffff],
pack [0xc7060e07f800000]])] (inflate 1514 61 (marked) [ pack [0x1f806ffff0],
pack [0x1f806ffff0],
pack [0xc7000005500000c],
pack [0x60ffaa800003],
pack [0x0],
pack [0xf0000],
pack [0x60c000],
pack [0x4a028407f903ff0],
pack [0x1bffdfe01980000f],
pack [0x1f4ff7806610000a],
pack [0x139f9f2000100005]]))),
(let baseCode := [ pack [0xd625a5ed5d317556da438b61914921b6228e5a91090e5d9c8d656da61a96592ad22121ad553065164b21524b2d262b68a2183222eb4c3186068a1526184d64ab488486b554c1945968040cb76459cbb15bb15b19d3459b29bb3cf711477228ee228eecf3d374ca6db565b7228f6ace5da73396294cf69b78ded59eb4bb65cf1a15b2a7b4dbc6f6ab6e5d954d5b267bb65aaedeb33ee0919a17b8e48d4b689ec8a4a5113ddc6d673ae2fb8246685ee392352da2772dccf655356c99eed96abb7accfd6d45553a5ab68bee394e96d8bd91494a227bb8dace75c5fada8aaa74b56d17dc729d2db17733dd77ae9b7a728b945a50aa69dd57ae9b5a728b945a50aa69,0xcb58aedd160d45d6d389d8a2a69c57ee291a96c89e5913d5d4d11429343bada713b1454d38aeece1acbef2aa5d4b6b15e5ac57aba9a228526876f2b753cfb5f393547dce2f6d2b71147a5f39a54dfcb33dd8a9b52ed8b6a2e69d444dd160d45591204415ab136a67b5626d4cf6a445289ed488a513dd8da358bb459a989b28a8a62c768b710c344bada713b1454d38af6d30d4b53ac5f38ac4c752a222c776723595b33108c2f795ab9dd8df690aa8d585eaeb68d555334da3b8eded36d52eb68adceaf4765aa2ba68b365286452486da9e7b6ac4b4bb77737db7b6d8fadb74bb589697b574c5d55b2c85492cb698ada38862e8abad30d6181a295698653dd2e,0xb5f393547dce2f6d2b71147a5f39a54dfcb33dddb9b52ed8b6a2e69d444dd561f4dd9521649dab136a67b5626d4cf6a445289ed488a513dd8da358bb459a989b28a8a62c768b710c344bada713b1454d38af6d30d4b53ac5f38ac4c752a222c777737db7b3b1acd3f7b5bbbfd9df6b0baaf595ec54f795ab9dd8df690aa8d585da2db1764ada2529371a091b2da959a6ca554cb1cd126e2edc76bb8be7caa26d94cef3b62ec95b44a526e3412365a52b34c942898639824d85db04c7617cf944459289da375d594d6591949757535452b4d2edba2c1a8bada713b1454d38afdc52352d913cb227aba9aa295a69775b4e27628a9a715dd9c3597de554ba96d62b,0x163dc451b71147f7e64d51ef317ad8c1aa34c62f5b8d23551a71a2b65b9c9d51a738df4eb94e5d5d58e348d5452eb12c71a4691aaeeedcf7b5bbbfd9df6b0baaf595da2db1764ada2529371a091b2da959a6ca554cb1cd126e2edc76bb8be7caa26d94cef3b62ec95b44a526e3412365a52b34c942898639824d85db04c7617cf944459289da375d594d6591949757535452b4d2edba2c1a8bada713b1454d38afdc52352d913cb227aba9aa295a69775b4e27628a9a715dd9c3597de554ba96d62bcb58aedd160d45d6d389d8a2a69c57ee291a96c89e5913d5d4d11429343bada713b1454d38aeece1acbef2aa5d4b6b15e5ac57aba9a228526876f2b753cf,0x96a57ad1451a16cb12bd6995b72fad4aeb52b2e28a717ad4abad4ab2e28a717d394eb954eb94e5d5d45158a348d176e5e5a95d68a28d0b962565a95eb4514685b2c4af4e53ae553ae5397575145628d2345db97b3472b6e3ababad32b74e53ae553ae5397575145628d2345db44a526dc4aa4fed3452f4c9eb0d14ac327ad1aa295a3496cb4ec52b4e57d5d4d514ad34bb648446d42475752656e9ca75caa75ca72eaea28ac51a468bb6894a4db89549fda60a1c983d618285060f5a34450a4682d969c8a149c2faba9a228526876db4ecbde56f2ed944c3da56d2e5a74af5b8d23551a71a2b65b9c9d51a738df5a9b2b76e3b7d38e5ef69f3eea79dba9e7de5,0x71147864a6437dc5cfb55eb4dad3bec6e5b6596c9596895ed35b65b7d9db799ded35b4587288c300471a1056d965ce2b2c215d6c495b65d6a6571a891ed35b65d6ae571aa91ed35b45d6a4571a011c68415b65d6b4571a411d6c495b654b64acb44af69aeec6ed4cdd68d53a39771a344a8a4dea2f5156a5ce54ab5d8b0e511ecae39aab72cb9c57b6baf6eadb2eb532ac6a245da6bbb1bb533eb46a9d1cbb8d1a254526ee5571a286a9d6ea2188e5e9a2d8bab48af657757a3354fdc41b64dd45b05cb22701a68b72eada2bdb5dd5eced53f7926d937716e172c89d17aeaca56acc69dbd75652b56634f5b2d8b7175a9575a9565c514e2fef33b6e5ecb716c5,0xdd160d459698aeb69c4ec51534e2beb14830b429276f3e8d987acfde554ba96d62bb5626d4cf76e54deb33dd160d45ee291a96c89e5913bd2efb2da2f695b26d2090c3059a64a144c31ee8b06a2db4c352f7148d4b644ed589b533d2e511164a276edca9bd667ef2aa5d4b6b15e5ac576ac4da99ed63ab6ac4da99f1c4e44954a52a4faba9a228526876edca9bd6679698aec668ae28e26ca58aad152995532c72d315d6c430d312d488d44710d055132d28888a14533b6d30d4b53a8b33b8dc555c53565aaa93533860921cd3250a2618e1c4e44954a52a4fadce4ea8d39c6eda61a97bcaa9752dac5772db53cf7bcad5ceec6eda9e7bde56ae776372c8d497,0xdac57b5deb4dbd3bac6e5b16ea79f2c8d4976c451def2b573bb1bb6228ef795ab9dd8dcb22b25bee2e7b65bd8b59eb69c4ec554ba96adce2bee3caa9752dac5762dcbb8bb31cb6d589b533d85d85d2e511164a276edca9bd667d698acb69c4ec51534e2bb4b7670d65cb14830b429277aab2cbf79552ea5b58ae1cb529a659cf6b1d5b5626d4cfcf944459289dd5d4d11429343b76e54deb33fb1483078521b2da713b1454d38ae5b10c34c4b2da713b1454d38af6d30d4b59e9ce37ef2aa5d4b6b15dcbba9e7df7173db53cf7bcad5ceec6ec5da6ae6ddc53b94b3daaf5a6d69b65bd8b59b8b3449d98e5b6ac4da99e6093d694af9f2888b2513b76e54deb33,0xd61d2cd127ada95f3e55136ca676c2cc12764112da9114a27bb8ea3ae2f745835165a62bada713b1454d38afac520c2d0a49de76d1e61eb3f79552ea5b58aed488a513ddc751d717ba2c1a8bdc52352d913cb2276a5dbcb68bda56c9964b34d94aa9963dd160d45b6986a5ee291a96c89c31490e972a89b6533b6a445289eee3a8eb8bf79552ea5b58af2d62bd713b12752d4ab3eaea6a8a569a5db5222944f6a091b5222944f771d475c5e5a62bb9ba2b4c8a3b28635622b4ca54d639698aeb621869896ac4ea2314886a889d21118a122b3b6d30d4b53a471775b2aac9c6a4ea564559cd3652aa658e5c4ec49d4b52acfadce4ea8d39c6eda61a97bcaa9752,0x2d96f76f676bbd69b7a7ada713b1552ea5ab738afb8f2aa5d4b6b15dcbb8bb8ba5caa26d94ced85d9044b6a445289eee3a8eb8beb4c565b4e27628a9a715da5bb386b2e58a4185a1493bcad86bf79552ea5b58af9f2a89b6533baba9aa295a69761cb128a258cf6a091b5222944f771d475c5f98a1189e24a565b4e27628a9a715cb6218698965b4e27628a9a715eda61a979b74e71bf79552ea5b58aee5da6959ef3bdca59d8bb88a3df7173db11477bcad5ceec6ed96f76f66],
pack [0xb2b36bb8c494ecb471195627153ca7e232ac71959b5c75158d5578829a5473bbb2b36bb8c494ecb44e35394f5a5ab7d9252a7656c624a89595cd341256d5ceeecacdaee31253b2d1c46558e0104481e547e54784de6635afe6bbbdfbffcd777bf7ff9aeede67abef39d5fcd777c6beb7aa5fadea97edfaafef8d7ce1da09be70ed04df6fd57f7db6f97f4ca6539d3e7bb5d6bdeeefadb5bef76afd565aa7afa65329ce9f3bbadb5dddbeb6d6fbddabf5596a9ebcbf2b7d32994e74f9eed75af7bbb9cc71cc92d330f9fabf24b7cf9f4ca6539d3e7775b6bbbb7398e39925a661f3f57e496f9f3cadf36f38ea63f4ed276a9d388ff36f38ea63f4ed276a9d388f,0xa56fb7f5df5f7dad56eb7cd6dab7dbdbfaacb557ad2af59c849d9aad27935aadd6f9adb56fb7aaabebbdbfed6e5aadf6d2b7db39093b355a4f27abbcebbbbd5b7a7abf6dda7abbcebbbbd5bd3babf6eee9f2a7ecbfbafc6bedf956bf59f4d75759f4d75767aa79d3ecf54f3a7d9ea9e74fb3d53ce9f77bd7f7ded7b3b7b7b5caedfabdafd2957cbb5aadd6f9adb56fb7c495f3beffbef6ffabab972b5fabd4563555ea2b1aaaeddfcd98eeeeddfcd98eeece424c99b12149389041d89419ece4cd044887150338dbccc6b5e9c54f29f88cab1c6566d71d4563555e20a6951ceeecacdaee31253b2d138d4e53d696adf6494a9d95b1892a2565734d0495b573bb,0xbd5b7a7abf6dda7abbcebbbbd5bd3babf6eee9f2a7ecbfbafc6bedf956bf59f4d75759f4d75767aa79d3ecf54f3a7d9ea9e74fb3d53ce9f77bd7f7ded7b3b7b7b5caedfabdafd2957cbb5aadd6f9adb56fb7c495f3beffbef6ffabab972b5fabd4563555ea2b1aaaeddfcd98eeeeddfcd98eeef953eddfcd98eeeeddfcd98eeef0b9e5fd2ef351a6967095735ab5bb6ded65dbead9aafabf9575beafad69b54dd3a4eebcbfa5de6a34d2ce12ae6b56b76dbdacbb7d5b355f57f2aeb7d5f5ad36a9ba749dd7b6e9aeeb2a9aae7212766ab49e4febbebefb5aadd6f9adb56fb7b7f5596aaf5a55eb39093b355a4f26b55badf35b6adf6f5557d77b7fdadcb55bed,0xbbdf3aeebcebbbad75eb6bdbafb18ab56d7255f7b5a9ea76bdb53ed6b5b7b76bdb6fef24126491c8caea7a9da6b795e5753d4f53b4f953eddfcd98eeeeddfcd98eeef0b9e5fd2ef351a6967095735ab5bb6ded65dbead9aafabf9575beafad69b54dd3a4eebcbfa5de6a34d2ce12ae6b56b76dbdacbb7d5b355f57f2aeb7d5f5ad36a9ba749dd7b6e9aeeb2a9aae7212766ab49e4febbebefb5aadd6f9adb56fb7b7f5596aaf5a55eb39093b355a4f26b55badf35b6adf6f5557d77b7fdadcb55beda56fb7f5df5f7dad56eb7cd6dab7dbdbfaacb557ad2af59c849d9aad27935aadd6f9adb56fb7aaabebbdbfed6e5aadf6d2b7db39093b355a4f27abbcebbb,0xacd6fd99a5539ad62b78c1533df7d9adf66b75b34addbd9adbd9adb5b34addbc912412724124491c86699aaa7a99a7beeb35beccd2a9cdac56eb35bf666954e6b58adf2449049c90491247219a66aa9ea669efbe3573bcebbb390d2ae72449049c90491247219a66aa9ea669e6a34d2f6a39a759ae6ad6bac62b9aa4aebd953b356aa79ad65be6ad5bdb9c849d9aad2793c6ae779d776721a55ce489209392092248e4334cd553d4cd3cd469a5ed4734eb35cd5ad758c5735495d7b2a766ad54f35acb7cd5ab7b739093b355a4f27b7afbdf577abfb7afbdf577abeb5badfb5a9ea76bdb53ed6b5b7b76bdb6fee304aa66fbefbbefbef9f5def9d775e75ddf3e,0xcebbbbcd3d5fdb6fbfedbce7531f6775d3e17ad55bad55bdbf7e17ad55bad55bdbf7e379d3abce9d5f77f75f8de74eaf3a757ddfdd7e179c0d5e70357dbf7e179c0d5e70357dbf7e379c355e70d57ddfdd7e379c355e70d57ddfdd7e1756aadd6aadedfbd77f78ab59c29e98b6d670a7a62db5f3b5ddfad6dff7dd6f6f3a757dbbeee92fdbce9d5f6efbba4bf0bce06ae9c0d5db7ef5dfde2adce14f4c5b6b3853d316dae499d5bbd4f6cd7ab5e2db6f3bf6f3a6abeddf4653aa56bb2baaabf3b7eb7a55eb67bcefdbce9aafb77d194ea95aecaeaaafcedfade957ad9fdb74dd77454fdfedba6ebba2a7fbebf2fd5fb35b7b35b6b6695bb75a2b67befafd5f97,0xf5df5f7dad6add6ab75be6b6d5bedce8e555371cd27eef75fffdb7b7fdadcb55bedecf54f3a7cfbbabdeeef5df5f7ddbfaacb557ad2af5ecbfaebf6bedf555f9f5dece37b6ded65dbeafaefafbef1257ceedfd565aabd7b3d53ce9d6b4daa6e9d279f7757bddddbfed6e5aadf6d2b7dbd9ea9e74f82b9bd9ea9e74e755bea49c7cd9a739093b355a4f279f7757bdddad6adc28d99eaabeded7572733bb6736fab5ad5bad4a55ed2ec1118c17529d4daa99382ca9914e93c495f3befa2eeebbbfecf6a99532e7cece9acacabdb6f6b2edf56755bea49c7cd9a75adbdbb5edb7f7892be776ffb5b96ab7dbdbf0ebba76ffeedd77f7875dd3b7ff76ebbfb5955aaf,0xab7dbedbce7531f6775d3edf9d7775955aafc3aee9dbffbb75dfde1d774edffddbaefede74eafedb7dfe173b7aefd6ab75be6dadcb5549beddabffb5b96ab7dbdbf2feafe95e67b3d53ce9f57f57d6b4daa6e9d279f7757bdddad6add6ab75be6b6d5bedeefd555f5dce8e555371cd26e7efbdedff6b72d56fb6b59db536cf67c15cdecf54f3a75ad36a9ba7499c849d9aad2793cfbbabdeeece4d6556d35ab5aadd6f9adb56fb6b52957b4bb5aadd6f9adb56fb7c495f3bb6f6dbfbdbfed6e5aadf6f6fe75ddf6dbeff0ebba76ffeedd77f7b7f7bbddbf36fefdeff6de73a98fe173b7aefeaf66abf4af33d9ea9e74ecd57ad5adeb5a6d5374e93cfbbabdeee,0x9f5ded9aaf5ab5bd6b4daa6e9d27abd9aafd2bccf67aa79d3e77bd5dddbd77d7df6b5ab75aadd6f9adb56fb73a39554dc7349dd7eeffff6dedff6b72d56fb7b3d53ce9f3bdeaeeedebbebefbb7f5596aaf5a55ebd97f5afdafb7d5579c6f6dbdacbb7d5f5df5f7de24af9ddbfaacb557ad65655eb5a6d5374e93d9ea9e74f9def57776edff6b72d56fb695bed9d56fa9271f3669ce424ecd5693c9ecf54f3a7c15cdecf54f3a7cef7abbbb6b5ab70a3667dbaaafb5d592e67db3cdbd5ad6add6a52af6976088c60b53a94ed5492705a998a693c495f3befb16ed777fd9a76b2a4bcf3b34db6f6b2edf56755bea49c7cd9a75adbdbb5edb7f7892be776ffb5b96,0x385cedebbfdb79cea63f5aadd6f9b6b72d5526fb76affed6e5aadf6f2feafeafad69b54dd3a4f57f4af33d9ea9e74f9def57776d6b56eb55badf35b6adf6f77eaaafaee7472aa9b8e69379f7ddedff6b72d56fb6b5a6d5374e9339093b355a4f26b59db536cf67c15cdecf54f3a7cef7abbbb67272aaba9d6b6b55badf35b6adf6d6a52af6976b55badf35b6adf6f892be7776fb6dfdedff6b72d56fb7b7f7bbb6f9b7f7ef7f6fe75ddf6dbeff0ebba76ffeedd77f785cedebbf],
pack [0x36a6e766cc91dc73cd52cdf45a18149aa59bcdb5373bc4445b0ca6923633c70636a6e766cc91dc73e8ba10298092011a6948ee8e70b546a8a89072daa1c31c18da9b9d9b324771cf354b379aaeb37f0a310a313378ff551c82289152cd045122a59a08a268a985345a4290451230050513814144e04130a184600b9a91b685cd48db4209850c201220080404110410109094b46264249536320ab44418a18402020882080908525444909254d8c82ad1106286100400201010441040424252d1899614924490cdd31882ad2431418804041104101210a4a8892c292489219ba631055a48628310008022c101ac29104881264b308022c101ac29104881264b30,0x85018244441b0cc0482411061240c082a8883141842830e369262096488d809048220c2481822223618824a10818a0304280c1c6d24c412c911a20504288d2052490a61449a20504288d2052490b2162668510880230136041b014044441b0cc4441b0cc0202204080404408100808810201011020442106c188c082020201828060118114a46d19809048220c2481813491b19c6e0c20aa0202060a060111116c328888b619412511328184125113281871b593260ed6b6466fbe8361621b0b32a9b758cc2c470f1feaa39d16860526a966f36d4dcef11116c329a48d8cf1c18da9b9d9b324771cfa2e840a602480469a523ba39c2d51aa2a241cb6a870c706,0xd2052490a61449a20504288d2052490b2162668510880230136041b014044441b0cc4441b0cc0202204080404408100808810201011020442106c188c082020201828060118114a46d19809048220c2481813491b19c6e0c20aa0202060a060111116c328888b6194125113281841251132818428841251132818412511328184c068010014400400b8d208d80800800804100804100220204508880c210c0412083625002002880080171a411b01001001008201008200440408a11101842180824106c4a008a00304ca0438da4988259223488883619809048220c2481810551106283085061c6d24c412c911b01209044184903044446c310494210314060,0x284410a2504288c048918312431c2d1a306b686201525498312a470b01414183128182db6d9b66362554952608c44a92aa4292a4c3428841251132818412511328184c068010014400400b8d208d80800800804100804100220204508880c210c0412083625002002880080171a411b01001001008201008200440408a11101842180824106c4a008a00304ca0438da4988259223488883619809048220c2481810551106283085061c6d24c412c911b01209044184903044446c31049421031406085018244441b0cc0482411061240c082a8883141842830e369262096488d809048220c2481822223618824a10818a0304280c1c6d24c412c911a20504288,0xc000102200a42160400e3208d00100004000180401001000050000580401000b6cdb6d8db6d9b6636882051485221a0030000811005210c08030000408802908581002db36db636db66d98da20814521488680085854904289c6d6411adb36db636db66d98da2081452148868800801400000180448211087051209542100a4c410948a1602088212040e369262096488d0b0a92085138dac8235b66db6c6db6cdb31b441028a42910d100100280000030089042210e0a2412a8420149882129142c04110424081c6d24c412c911a020a08440a202020a08440a20301200201525498312a470b014141831281838d6c11a200208800820414220851282144408,0x4288d164c29124b19008b080d61040040980c0600c06008360980c0600c060083609a0d090268481241020268342409a1204904080980f35433cd50c8360980f35433cd50c83609a0e358238d6089040809a0e358238d608904080980e03006030041b0540c26002f352415504bcd4905541284406643189898118441a120481048410110684812041210404c079aa19f3543306c15030980079a920aa825e6a482aa095ff78acca92485475a95493040441c4b04408299854c09102080a040808808506144c10110712c11020a66153024408202810202202141851200450c045a90a9002286022d4840804010020000a0000b0080200184401a0020100200,0x44441b0cc048060241208830920606844611268842262312c94c95049421031406080404408102090b462644441b0c82a8883141842830880226046041b05020414268a08008041008022220d864d246c641544418a0c201011020610860209041a0412168c4c824a10818a0304280c100808810262289008088103428080082100081c6d24c412c911a0412168c4cc04806a4844545080804060488a0048060180900c05291894677cd62aaa5268602186556d05a860d3491b19c6f5626520940402104308182060c1301040040208040342808008210008180a0a0c18940c2692363209284206280c1104c4289a092889940c262144d049444ca0618266041,0x280c1008b080d61040040882085118266041310a26824a22650309885134125113281868b921489258c980d05080a0241208842103265606082a9284206280c11040088081142201011020440440610860209041a0412168c4cc048060241208830920608c11111b0c6844611268842291821841250840c5018302060105010131144804044081842180824106e369262096488d02090b462668244914c9089809048220c248183014a462519809048220c2481813491b1992a4a060824a10818a030440821444492c64c4289a092889940c22083334cb42250d96680458406b0980d050808810400408a110080881020800c0400308430104820d02090b4626,0x41424100180800610860209041a204100102284402022040812085444911106c3301201809048220c248181a1118449a2108c4a6232532541250840c5018201011020409042a224888836190551106283085061100448118106c140d1410010082010044441b0c9a48d8c82a88831418609808308430104820d00808810204821511241250840c5018214060d0a02002084002071b493104b24468040440813114480404408102410a889301201a9211101514201010291100320100c0480602948c4a33be6b155a15293010874aad05d420d3491b19c6faa24a414808402084302081040040208040342808008210008180a0a0c18940c2692363209284206,0x26034142020116101ac28090482210840c99581820aa4a10818a030400880880c210c0412083440408a110080881020482151126024030120904418490304608888d863422308934421164410841250840c5018308430104820dc6d24c412c911b0206010501013114480404408102410a8893412488b24c233012090441849030602948c4a330120904418490302692363332d2503041250840c5018220833292a11286cb3440821444492c64c4289a092889940c2603414202],
pack [0x94010263368030b4ca021b86fe7189940434c4a008343ba80e2666d018b4002094010263368030b70cfee31e36d19079ef401e178dbfb7f7f7e0b6dfc39000825004098cda00c2d3280869948086d00090009086088ea108d0650a0211a0ca14042341970de463867a311a0ca3065c01df970077e50015c7460cb1b21ff658d90ffb2800ae3a00d22087b7b8cf3d0ef6b684399941b4a018a8503bb855c743dbdc679e876f5ac23b3506d28062a140eee1571d10446a1edee33cf43bdada10e66571befb36c2eefc6a140db0abc687b7b8cf3d0edeb584766ae37df66d85ddf8d4281b61578d11a8412e3d1df2fde7ef1fbf7fc8412e3d1df2fde7ef1fbf7fc,0xcafc7a43bb80e2f1bfdfefe16dfe3da147770abc76578ef3effbfc5bfe6fe37fbfdfc2dbfc7a1dd01c5a1b1ef7855f8f657e3de7dff7f8b7fcde1071b065e37edfec49fb35e1071b065e37eff6c45f9997800c87060c1310500e2be43bb80e243bb80e247df19f3d8fbe33e7b1f7c67cf63ef8cf9ec3dee03c6820c5fdfdf8757f1fd0410f7a03c5e37fbfdfc2dbfc7b33680c5309e36851fdfde1d5f1fd0eea0389877501c4d0d8ee057c750d8ee057c779f6fdfbdb60dbf17df7a002bf8b8ddc503bbe2657f1ec111d420e1bf9c6265010d3128020d0eea038999b4062d000825004098cda00c2dc33fb8c78db4641e7bd00785e36fedfdfdf82db7f0e4002,0xe37edfec49fb35e1071b065e37eff6c45f9997800c87060c1310500e2be43bb80e243bb80e247df19f3d8fbe33e7b1f7c67cf63ef8cf9ec3dee03c6820c5fdfdf8757f1fd0410f7a03c5e37fbfdfc2dbfc7b33680c5309e36851fdfde1d5f1fd0eea0389877501c4d0d8ee057c750d8ee057c7400650d8ee057c750d8ee057c74d078831c1c7e6fdefcdf8cfe378cc7f7e3afe7f62f121063a0e5841f37f7e36fe7bd971063838fcdfbdf9bf19fc6f198fefc75fcfec5e2420c741cb083e6fefc6dfcf7b2fc777c73c777c73cfbfeff16ff9bc877701c5e37fbfdfc2dbfc7b428eee1578ecaf1de7dff7f8b7fcdfc6ff7fbf85b7f8f43ba038b4363def0abf1e,0x72c6c1971b065f1bf7ef06df8de37efde0dbf1bc6ffbfef06dff1efc6fefef06dfc77ffffdfffbeffbfeffbcf79ff7fdff7fdff7bc00650d8ee057c750d8ee057c74d078831c1c7e6fdefcdf8cfe378cc7f7e3afe7f62f121063a0e5841f37f7e36fe7bd971063838fcdfbdf9bf19fc6f198fefc75fcfec5e2420c741cb083e6fefc6dfcf7b2fc777c73c777c73cfbfeff16ff9bc877701c5e37fbfdfc2dbfc7b428eee1578ecaf1de7dff7f8b7fcdfc6ff7fbf85b7f8f43ba038b4363def0abf1ecafc7a43bb80e2f1bfdfefe16dfe3da147770abc76578ef3effbfc5bfe6fe37fbfdfc2dbfc7a1dd01c5a1b1ef7855f8f657e3de7dff7f8b7fcde1071b065,0xf1e33e3fcbff7df8f19f378cffbbe3c678f19e3f97fbde3c67e3c67e3f97fbdfffffffdffffffffbeff3efffefffdff77c78cf1fe5ffbef1e33c78cf8ff2ffdf7e3c67fffffff7fffffffefbfcfbfffbfff7fdd8ee0e51b065e7dbf19ffffffff7fffffffefbfcfbfffbfff78fcdfbdc7cdf7be3fbf16fe778fefc5bf9de3ff7f8b7fe7df8ff7f16ff3df3effbfc5bfe6f1dc1ca360cbcfb7e33fffffffeffffffffdf7f9f7fff7ffef1f9bf7b8f9bef7c7f7e2dfcef1fdf8b7f3bc7feff16ffcfbf1fefe2dfe7be7dff7f8b7fcde3dc1e6c20e1063dc1e6c20e107c6dc67c6ffbfef06dff1efc6fefef06dfc77cdb719fdf7ddf7df763b8396360cb8d832c77,0x1b065e1bf2310d80c3004b8e8ef98be2649a0f1b8cf1b8ca0009a0f1b8cf1b8ca000980e1ec470f62286bd8260387b11c3d88a1af609a0e37a238de88a0009a0e37a238de88a000980f36e33cdb8ca1af60980f36e33cdb8ca1af609a0f8dc678dc650006be3a6c6be37fb27edaf8dfec9fb6bbf79bb9def036eeef401c3d88a00509ec10070f622801427b04d071bd11e37a234001af8e9b1af1bfd93f6d7c6ff64fdb5db661f773fdb1a9def5fb6bc70401e6dc65002fde6778dd45e715e4760860caf1d88f1c10079b719400bf799de375179c5791d821832bc7622e3bbe23bbffcb171ddf11ddffe5c80441183c78cfc78cfc7f2ff7be6f19ff760118220,0x43bb80e2f1b4678dfeff7f0b6ff1ef0fbbe8c9f73da596cbb49b494363def0abf1e8fbe33e7b1df6c4399943bb80e2a147770abc76578e87061904105008af23b83970c0c7f7e3afe7f61ddc0714cda03150a3bb855e3a3ef8cf9ef9bfbf1b7f3de3bed887332a1b1ef7855f8f657e3d1f7c67cf66d0651f7c67cf787ff7cf6fefbf7be7dff7f8b7fcde3bed887332f1b467d71ffbfff7f7e3f9dbff5fdbff9fde368cf1bde836f17eee6ffdfffbfbf1e6dffb7f6ff9ef33680c530df99974369fbfdee3cd7e79f9ef1df1ce3fbf1d7f3fb87ff7cf6fefbf7be37f7f7836fe3a66d018a86c7bde157e3d004db065e86c7702be3a6d832f4363b815f1de3bbc73,0x57e3d004b8e8ef98be264802360cbe3bbc7336c197a1b1dc0af8e9b60cbd0d8ee057c770cfd1886c0619a0f4017cb8dfeff7f3def0bbbff1ea146c7bde157e3d004418418e839a3ef8cf9ec20c20f9bfbf1b7f3de3bed887332f1b4678dfeff7f0b6ff1e8010ee80e2f0fbbe8c9f73db7e79e6d0d8f7bc2afc7bc7fbf8dbfcfb368328fbe33e7be6fefc6dfcf7f3effbfc5bfe6f1df6c4399970fbbe893ee75e37fbfdfc2dbfc7bc6f7a0dbc5e37fbfdfc2dbfc7b33680c5693b7f1da1b1ef7855f8f4018d832c36030cdb065e86c7702be3a0084403244411000108025c7477c9a0f4017c8418bc4c741cd1f7c67cf71789f1bc67cdfdf8dbf9ef1df6c43999,0x3b83962f13e378cf9bfbf1b7f3de1062f131d07347df19f3d8edf623b350eee038bc6d19e37fbfdfc2dbfc7bc3eefa327dcf6b2e596d26d250d8f7bc2afc7a3ef8cf9ec76fb11d9a877701c5428eee1578ecaf1d0e0c3410414022bce1818fefc75fcfec3bb80e299b4062a147770abc778ef8e7cdfdf8dbf9ef1f7c67cf63b7d88ecd50d8f7bc2afc7b2bf1ee1ffdf3dbfbefdef9f7fdfe2dff378fbe33e7b368328fbe33e7b1dbec4766bc6d19f5c7fefefffdf8feed7fefecffefef1b4678def41b78bf7737fefefffdf8f6dbff7f67fdef33680c530cfd9ae86b3f7bfdc7b4fde7ef63fbf1d7f3fb87ff7cf6fefbf7be37f7f7836fe3a66d018a86c7bde1,0x2683d005f200971d1df2e37fbfdfcf7bc2eeffc7a851b1ef7855f8f441841841f37f7e36fe7bc20c741cd1f7c67cf63b7d88ecd78da33c6ff7fbf85b7f8f4008774071787ddf464fb9ed9fbcf6d0d8f7bc2afc7bcdfdf8dbf9efe7dff7f8b7fcdfc7fbf8dbfcfb368328fbe33e7b1dbec4766b87df7445f39cbc6ff7fbf85b7f8f78def41b78bc6ff7fbf85b7f8f666d018ac91dbf8ed0d8f7bc2afc7a008440692208800084018d832c36030cdb065e86c7702be3a683d005f2]]; let ends := pivots (width 19918) 15 baseCode; let startsPilot := (width 19918) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 19918 startsPilot (fun x => ([ pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4a6f624b46f6deffb3fdfffdffdb9c270dbf3e9f3ff6ff6fbffffffe582d9fffddb7f7fffffffffffff],
pack [0x79f95bcaefb6fc5d867bc34ff7b2dd9eeadb575bffb96e19b685bfdf6eb3bbbbffffbffffffdbf6ffacad848afb5f7f53feffb7fb7dfffffff2c16cffffbffb7384e1b7e7d3e7f7f7ffddbfab77e0199ff],
pack [0x71ffcf7b5fb1ff7fff73cfff9cefef0efa37f96f43bcf39deb0ad9b977cce3c47bce35e30fdbffffefefcfcccdc7c7f07f9fca4ffefbdff9cfcffff3f949ffdf7bff39f9fffea27ff27ff73998c7e1f8f],
pack [0x3ee1e70ffb2be0e84e6fcd0b65fdaa6f1f7cbdfd47c7b1ffef7e7fe3fecd57e047f963f430ffff6b5c3cfcfce3f99b8f38fa07fb4a77ffef627f3fff40ff694efffdec4fe7ffe0ff7eff7e76e289e679b9],
pack [0x26d1e54f910940e04e670d4b40cc22f4cf297c8440138139ce34ad01904dde2003b9e35400fdbf6fdebefcfce3fc7c0e003bcce4ce77fdff802c178c799c99ceffbff00582f18a7f7f7f7f000380661989],
pack [0x592e13f0cfd4371eb182f3f0dab1551b309f866bfacc7ac605cfc37529b221dfb8021c23cf024090000000002c2585b03f04b81b81984210ffa3c0809703703308421ff4781015ed8bed8b8d7c7799fff6],
pack [0x592e1b78cf54bf1fb7fb73f4feb3510b30cfc62bfbec7edfb7cfd3ed69323ccfbc461c89cf07c1f4a2c200002f25e7f11bc4331b3199c270fff3e8f086636633384e1ffe7d1e15899289928ffc77fffff6],
pack [0x67d6acb530ffcba37ffdbeb49f4fffedd574a9fc0d7695fffb7b527effcfe157f847fcabff07c1f0247624b44548aadb2d57cfe4fe27bdef25dfe93ff9fc9fc4f7bde4bbfd27e090909090054ffb99e640],
pack [0x65142084ae177bff9843eb52d4d22644a02427282defbe6497b54aa914c0000000000000002409b7a48d8488a91536436a0737f37ce3f8f6cdfff7c0e6fe6f9c7f1ed9bffef8a0224022475480399e640],
pack [0x20aebcb7340a88400008400a02000883b5f4b98505210400108028040401dddc4445e2aa30000000dcbcfcfcccd999be1b333483480000005a0016036690690000000b4002c06a166c166c728388660000],
pack [0x100000000000000001080000000841800000000000000002000001002800000000000000080200f00000000000000000000000000600000000000000000000c0000000000000180808080083004000009]][x]?).getD 0) (groupPaths 8 (width 19918) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x20ffe855fdffead20ffb9b93f81fffffffeffedf75bffb7dd66dcdf5fffdfeb83fffeb7efeffedfb077fff90900007ffffffffc7e1af08dc35e04252d5bfbfd25a0492fb8ff18dde0198e07fe0100003effffedffef7fffdcad89dffff7fffffffff7ffff7dfffbffffdffffffffffffff81ffffffffefff7f7ffff6fff7bfffee56c4effffbfffffffffbffffbefffdffffeffffffffffffffc0fffffffff7ffbdfffeded77bdb121830c077d901ef67007b9ffbee7fee1f8003fffffff7afdb7f82b020ffffff1200041fffffe0c000813fffffd8ffdfc00761e05c00541fffffec7bffe00338f02e002a040ffffff65067a65cafb81fdfbfeca0cf4cb95f7,0x3ffffdffffffffff835f800b6056c0427ef7ff24e0feffffffffff07fffdf801fe0ffc0427ef7ff24e0ffe855ffbfed620ffe855fdffead20ffb9b93f81fffffffeffedf75bffb7dd66dcdf5fffdfeb83fffeb7efeffedfb077fff90900007ffffffffc7e1af08dc35e1fefe1ff0dfc3fe0001ffffff915b43ccec5fffee0bb415ffffcbff7feae0e03ffffff22b68799d8bfffdc17682bffff97feffd5c1c073ffff61ffffa427ef7ff24e0efffff7fffffffffe0d7e002d815b0109fbdffc9383fbfffffffffc1ffff7e007f83ff03ffffdffffffffff835f800b6056c0427ef7ff24e0feffffffffff07fffdf801fe0ffc0427ef7ff24e0ffe855ffbfed6,0x38000e0000007ffffecff3ddf00cff3ddf015fffbfe61d7ffeff9868dffcffe4907710e210579f0e03000000000000070001c000000fffffd9fe7bbe019fe7bbe02bfff7fcc3afffdff30d1bff9ffc920e4c43f2621fd7ffd75fffff7ff30ebffffeffe6185ffe3840000100001310ff2621fecfffffbff8067ffffdffc057ffffdffcc3afffffbff98701000376fffffff800edfb7f24000000ffefe1ff0dfc3fe0001ffffff915b43ccec5fffee0bb415ffffcbff7feae0e03ffffff22b68799d8bfffdc17682bffff97feffd5c1c073ffff61ffffa427ef7ff24e0efffff7fffffffffe0d7e002d815b0109fbdffc9383fbfffffffffc1ffff7e007f83ff,0xeffedc413dffdeffedc40bdffdeffedc40bdffdeffedc413ffffdeef784013ffffdeef78400bf7ffdebf78400bf7ffdebf7840087bffdf7ffbb8bfc02c4ffffffffffffffffffdac0eee0000376000ff3ff7ef62ff3ff7ef62007fffff7abeec20af00807ffffffffef76feaff756d05bbe900715afa8021f7fbffedbbfdbec5f69b25b10256c5e43eff7ffdb77fb7d8bed364b6204ad8bdcfffc3fdff79afffe1ffffbae00aff5d7baebf7e6309f8f001802bfd75fbf31d7bac27e3c0063f31d9879f057faebdd75fbf318404000001a7f004f240003c0063f30f3e0c7657faebf7e63af758404000001a7f004f240003c0038871082bcf8701800000000000,0x1885eddff64b0dffffaf3fb7cc3bfffffffffc14bdef6f41dffffffffff83dfffc16720afc00f81142e2d7fffdf81fe02a443fffffffffe25a302a80d1fffc2a83dfff64ffbff570bffffffff85bd3bffffffffff07dffffffc2a9000bf003e0fffffffffffebf0016c0ad83fff255c16dfff1e1e3f8407fffe7fffafc005b07fff00f96bc0007ffffbf003fc1ff83fff8441ffff3ffffff8321edd7f69285ffffe6ce743fffffffef0ffff5c0001091877ffffff0d00fabff6ff6fe17d5e5300005dfffe401002bf003e003dba95fdfae187f1bf800757dfbfdbec27fffefc00ff07f3ffcf7e07f84ffff85815a187ff7a7c05dfabffffffffffe5d3c13dffd,0xefffb27fdffab8598154068ffffffffffff0b7a77fffffffffe0fbffffff86926897e007c1fffffffffffd7e002d815b07ffe2ab82db1e1e3f8407fffe7fffafc005b001edd4807cb5e0003ffffffffbf003fc1ff833ffffff8321edd7f69285ffff0883fffffffe6ce743fffffffef0ffff5c0001091877ffffff0d00fabfbff6efe177ab5300005dfffe400802bf003e05fdfae187f1bf800757dfbfdbec27fffefc00ff07ffffffcba7bffc3ffbd33ffcf7e07f84fffb85815a002f7d5fffffffb3f7bffffff003ffff06fc00ff05cc1068fffffe104ffdff670dffffcf9ceffffffffff001ffffbffffff848c815f801f013febfa3841107fff00f9abc00,0x7ffecfdfffffffeffffffc00ffffc1bf003fc0dfe104ffdff670d08347fffffffcddceffffffffff001ffffbffffff8446815f801f0007cd5e000c42f6effb258693febfa3841107fffffffaf3ef79c3bfffffffffc14bdef6f41dffffffffff83dfffc12f20afc00f8054842285c5afffbbf03fc37ee25affe1541]; let hi := pack [0x810010aa020014081004646c07e00000001001208a4004822992320a00020147c0000081010012002000006f6ffff8000000002d3b5295a76a520d852a404000801b6d0070067221fe671f801e977b1e10000120010800023d2762000080000000008000080000000002000000000000007a000000001000808000090008400011e93b1000040000000004000040000000001000000000000003d00000000080042000121288424ede7cf318820c6108020046004118010e070833a3db059d1ed824541fd000000eddfffe000001f3bfffd40000001000012788a04a3ffabe00000008000093c450251ffd5f524d1a119ab98a1a3510249a3423357314346a20,0xf800000000000000010a07dd49da93e0d810800500100000000000020000207ec01e003e0d80080058010010aa0040120810010aa020014081004646c07e00000001001208a4004822992320a00020147c0000081010012002000006f6ffff8000000002d3b5295a76a520003d00a007a014fde00000002a00c3313a00011f44bea0000300080150109c0000000540186627400023e897d400006001002a02138c00000c000000d8108005001000000000000000004281bf5276a4f83600200160040000000000008000081df007800f800000000000000010a07dd49da93e0d810800500100000000000020000207ec01e003e0d80080058010010aa0040120,0xfc103f0038007800001300c220ff300c220fe800040188200010062000003001b0088cd1981a06011fc00030000000ff8207e007000f0000026018441fe6018441fd0000803104000200c40000060036011b3bc0d9de0200020800000800c01000001001806200045b00076c001a043004086013000004007f9800002003fa00000200300400000400600c00000890000000000100400c000000100003d00a007a014fde00000002a00c3313a00011f44bea0000300080150109c0000000540186627400023e897d400006001002a02138c00000c000000d8108005001000000000000000004281bf5276a4f83600200160040000000000008000081df007800,0x1001030402002100103040200210010304020021001030233884e710958c233884e710958c233a04e740958c233a04e740958c410400208004060034800ad1202a1d56890150e840d000f6b4488ef6e8c00ffc18e8c00ffc1810e7504d9d4133df50d111671202a0f338901507932192443d807c210fc05f5d5da17ffd4fe3fd9f64fa4af9a93e1bebabb42fffa9fc7fb3ec9f495f3527c20000080200060000040000001df400820040000010820108067f500200000082004208041019c0ce2618202200410220000008720080000018003b08380043019c0c30404389a00400000104088710080000018003b0438004301c668cc0d03008fe000180000007,0x60a1020019002000000c008010000000000008142109008000000000001000003298df503ff07eebd1d200020068014d5797e5a64258314a4ce554f2e0002554c00001900400a804000000000a404000000000002000000003112d7900fdc1600000000000140ffe93f527c00048a3e92000c1a1c07ac800018000503fea4f8000e704901f018000040ffc03e007c0003a920000800000060061028014002000000100a400000001000000a3781e14a08000000020010540080090008200a0d800200001bf020540ff81fe42452a02051e2800400708882040241010000103fe00fa28003081a007200047a7ca5e78008583fa20540003e9c68442282402002,0xc802005402672aa7970000000000001480800000000000400000000612c87201df81c00000000000281ffd27ea4f80009147d24c1a1c07ac800018000503fea4ff212297382480f80c0000000040ffc03e007c80000006006102801400200007524000000000100a400000001000000a37c0e14a08000000020010540400810008040a0cc00200001bd820540ff81fa02051e2800400708882040241010000103fe00ffd38d0884505103c0042c8003081a007200047a7ca5ffd082a0000a1408004000000ed80000f103f600f231ef97000001ef9002009802000030630000000000027e00000000000637160807ee0b6401405c22ea48000e704541f0,0x2850201f2d321210000003b600003c40ef803d001ef9002009802f7cb8000000032230000000000027e0000000000063b8608077e0773822a0f80305081000c8016401405c22ea48000000000c0080100000000000081421090080000000000010000032d0df503ff07daaf1dd7a3a4000400d00198314a40012aa6]; let ij := (mergePlanes (inflate 13275 8278 (minus lo hi) (lookup2 8278 7 1796 9 [ pack [0x6b],
pack [0x7f],
pack [0x0],
pack [0x7f],
pack [0x45],
pack [0x4a],
pack [0x42],
pack [0x3d]] [ pack [0x3b],
pack [0x87],
pack [0x0],
pack [0x1ff],
pack [0x56],
pack [0x1f7],
pack [0x1f4],
pack [0x8]] [ pack [0x6e01ffffc60fffd3f7f7c11006f83b9bb66399c4371dc03e99c4c01abe7e7f56f9808826e01f4cee9f9f47b47c00010959561a006af9f9fd5be608209b807d33ba7d7e1e99f00004856559b807d33bc111c0d03bc11601d038056000400040075d39a75d39aad7ffbe9bd7fd3b7e7cbcff980001c0000000027d3ed99f5b79ad0ac00002acf90fe79f7897e6c0d43786ae7ffffe7e61f9fffffffff9930e61e1f39261f5cfffffccfbc7c87f3cfbc4bf3606a1bc3573fffff3f30fcfffffffffcc98730f0f9c930fae7ffffe67de27e1e0ffff800040801832860ca1fe0000001e0002000000800000200e51953900000401ccd0b92000006633380000cc6670,0x3bfffee7ebfeffffe003f5f5ffffffffd7f9ffbfff7fcdedffdfd9faffbffff800fd7d7ffffffff5fe7fefffdff37b7ff7f7f1fc6fffde7af5f93fefffffbff8fffdff87f86baf5f4bffffffffff9ebd7e4ffbffffeffe756fb7edff5b5bfefffffffffc07ffff183fff4fdfdf04401be0ee6e01ffffc60fffd3f7f7c11006f83b9bb66399c4371dc03e99c4c01abe7e7f56f9808826e01f4cee9f9f47b47c00010959561a006af9f9fd5be608209b807d33ba7d7e1e99f00004856559b807d33bc111c0d03bc11601d038056000400040075d39a75d39aad7ffbe9bd7fd3b7e7cbcff980001c0000000027d3efffffffffc07ffff183fff4fdfdf04401be0ee,0x1ffeff840086fbffffffc02eff8042fd5eec7c09c0c08004801ffabe7e7f76f9d1810260240100000200120000208044102200e3cdc480000000040001f130100202b2ac008580429fc0be14701c8181003ffbfc3ff07a6dfc35fc44209109e1fe0fca6f0eb000028047103c349ff0fb5c71cae0000101580000202b0021a3df67301c22010b5ddf7d88931127f04480891fe284c509ff1426284fc000005100200820041410020b8888c4447fff6100808201016f6deffffffffff000000bc8800001000000000007ffd6f78fbc7ffd6f78fbf440f99eaad881f31eaefffffffdfbf3fefbfefffff7b1fefffffffffffffdfbf3bfffefffffffbfefffff7b,0xeb70adffffff78042effffffff5fffffff80428a041281fdffffff7fffffeffffff8042efffffffffff5fffffffffffff57cfcfeedf380001ffbfff840086efff00b9007eaf763e04e06ff804204002400ffd5f3f3fbb7ce8c08130064008000010009000010402208138f37120000000013883e260000040080acab27f02f851c07206008580420400ffeff0f7ff01b7fc17f11082442787eff029bf0ac0000a010f0d27fc3ed71c72b8000040566bbbef8079dcc00010158010d1e388804200fffa7afabdce7d62eb7ff008415bfffffeeffffffffff5fffff80428a041281ff7fffffff8042ffff7fffffeefffffffffffff5fffffffffff57cfcfeedf380,0x3ffffffa7afabdec7d62],
pack [0x6fffffffd0b52fb275f3ffffffff2bdbc198003bfefffd22f9e4c01fffffffffffe0800ffe917cf2119140900cfffe0800011a007fffffffffff88003ffa45f3c84546020833fff8800005ffa45f3ffff73d5ffffff1ef5ffc0deff04000400f5df9bf5df9b5003f7d83c402c5b1e3a0ac1ffffe7ffffffffc4020fff1fffffef530000153fb5fefbf7aa6a4d0d61083aefffffefeebfbc80000000bb75eebebf7b6ebf5dfffffddfbd7daff7dfbd5352686b0841d77fffff7f75fde400000005dbaf75f5fbdb75faefffffeefdeafc9ea000066604480e00000000001ffffffe0ff80003fe0000ff8000e51913901ff0001ccd039201fbb8000003f77000000,0x1b1e3e7e6d1e00ffe0039f1e7e6451dc7e371ea2b108cdf6e3efdf9b47803ff800e7c79f9914771f8dc7a8ac42337db8fbf0701c200ecd8f1e36c7a028508018004c0780787cf9f1fcfa3264523b63c78db1e80a14200632b0da368eacac3e005428542bffffff42d4bec9d7cffffffffcaf6fffffffd0b52fb275f3ffffffff2bdbc198003bfefffd22f9e4c01fffffffffffe0800ffe917cf2119140900cfffe0800011a007fffffffffff88003ffa45f3c84546020833fff8800005ffa45f3ffff73d5ffffff1ef5ffc0deff04000400f5df9bf5df9b5003f7d83c402c5b1e3a0ac1ffffe7ffffffffc4020005428542bffffff42d4bec9d7cffffffffcaf,0x210184008604000d777fc0a7ffff9ffffefc01c0e20004c0000fffffffffffffffffffe4203fff8000120000003fe0100200ff81a4c01ffff040fffff07c0000000002ffff7fffbf80be16f00081c400153becbf10760dec3103bbdf6efbe5f80fe86f0ebffffc904704b8041fe0fc000c0003fffe0801ffffc0003fffc0010047c403ffff5dd096000000000c00180020e284c50907142628483fffff8effdfeffffff7fffff8000000000000e00080800101109213bdda77bb4ffffff0277ffffeffffe0000037ffd6defeff7ffd6defefc3bde663fc177bccc3f8ee7773758a32266a7678e3d4902626a5446e7773758a31b1e3e26a234aa7678e3d49,0x8030a9f0070378042100054508e800080200428a0412801200f83e70004067c038300421000ef2b7508e800080204400157cfcfeedf3800000240018400861000ff01004fffff7e00e07a7ffff10003400007ffffffffffffffffffe64401fffc000090000001ff00803fe069a007fffc403827e0fffff0000000000afe02f85bc00207ffff7fff100054efb2eff10037ec040eef7dbbef97ffc021bf0afffff2410e0107f83f00c00000ffff88006bba12ff80411fffe0001fffe00080ffff00000842c7020201030003f0084153e00e0610005250808e0010200428a04128010807c03830042f83e70004061000edcbb50808e0010204400157cfcfeedf380,0xd7748474282200104],
pack [0x601ffffc00003a02020c11002ff03c1819800003615fd00e0c4c01abe7e7f56f980800afe807060101140000000000800011a006af9f9fd5be608002bfa01c18045400000000000800004bfa01c1bc3f73d1fdbc3f1ef1fd8056000400040071939a71939a500175d0280000011a30080080000400000000040204660db46acf530000153fdaff7428551ea28d43686ff7fffff7f75fdc5b730000ddbaf75f5fbdb75ffefffffea142fed7fba142a8f5146a1b437fbfffffbfbafee2db980006edd7bafafdedbafff7fffff50a1501615ffff8000000007cd79f35eaa0000000000000000000000000000410000000000000840000000000000000000000000,0xcc04077fbe0700fffffc9b0a025c280c78160663c0b037ff80f0ffef81c03fffff26c280970a031e058198f02c0dffe03c387e1f96c2658f1e16c1963c785b07240e07f87f94d9b0b4052e5c2d0163c785b0658f1e16c19bf8fe3f82fefe07fdfd6dfd6c07ffff00000e80808304400bfc0f0601ffffc00003a02020c11002ff03c1819800003615fd00e0c4c01abe7e7f56f980800afe807060101140000000000800011a006af9f9fd5be608002bfa01c18045400000000000800004bfa01c1bc3f73d1fdbc3f1ef1fd8056000400040071939a71939a500175d0280000011a3008008000040000000004020fdfd6dfd6c07ffff00000e80808304400bfc0f,0xffe87ff7ffffff7f53ffffc000a780429d5eec7c01c0c20004c0000abe7e7f76f9d1810260242000000000120000002040100200e38184c0000000400001f0300000000002008500429f803e0470008184000011e0bf007409e0200000000009e5f80fa06f0c30000090470038041fe0f8000c000000000800000000000021800000000002010b5dd082776ceedbefbb7f76ffffffffffffffffffffe200400000002820041410020877773bbba0a2fefffffdffff9ffffffffffffff000000020000000000000000037ffd608706b7ffd6087068002e662ae1005ccc2a884132132040e0704132040c84e0700000004132132040cc040700000004132040c84,0x803fffffdfffffffffbff020b8b8fc65c5fffffffffffedffbfc3ffff1fff7c03837ffffbff230100b8b8fc65c5844001fffffffffffffffe47ff7fffffff7f530001004eaf763e00e06a78042100034000055f3f3fbb7ce8c08130064400000000009000000102008038e061a0000000403803e0600000000000000a7e00f811c00206008500421000004782ebf00025e000000000002797dfc001bf00c00002410e0107f83e00c00000000008006bba10000000000000000010c000008042ff74c042c5020000030003ffffffffffbffffbff080b8f8bc6cc5fffffffffffedffb7c03837ffffc3ffff1ffffbff20c080b8f8bc6cc5844001fffffffffffff,0x3fdd3fffc0454282000004]] [ pack [0x1e0fb00496fb3800005a514114a006ffb7d800fffffeffd2c27ebffff7b80407e7c01f878fffbc0000438000496fb4000075a514114a00001b87fd8007fffff7fe9620010040000000382003e060000000001000c63c2040518050a0000005fdf80000000000f4001fb8efd00000000000000183000cc60c1c80000000f83ec0000000000070fffffffff70f3ffffffff00100000181bae80003a800000001f07d800000000000e1ffffffffee1e7fffffffe0020000030375d00007500003fffbfffffffffffffffffffffffffff8fffefffffffffffffffffffffffffffe5],
pack [0xffc1f04e330104c704b00a514134a7f852200000530c10a60000000000000000000000000000000000001c7c1330104b04c700a514134a7fffe002910002986085300000000000000000000000000000000000000000001f81840c2000000001f9f9ffffffffff0bffe047102c2fff811c40bff870ffc021c2027fffffff07c13ffffe0f82708e14c3045308e00a618229847047f9fe7000000000003ffffffe0f827ffffc1f04e11c298608a611c014c3045308e08ff3fce000000000007ff3fff1efffffffcffffffffffffffffff8fffc7bfffffff3fffffffffffffffffe0],
pack [0xffc1f04e330104c704b00a514134a7f9fff826467fffffffe0398100000847d80000000040700043fffc1c7c1330104b04c700a514134a7fffe46fffc133ffffffff01980801b0108e00000000101c00021fffe00000001f81840c2f5fe3d7f802060000000000000000000000000000000000000000000000001ff80000000000000000000f003fffffffe0001ffffffff000000000040514514007fff00000000000000000001e007fffffffc0003fffffffe000000000080a28a2800f800000000000000000000000000000000000000000000000000000000000000000000],
pack [0x5aebecb580000000000000000000000000000000000000000000000000000000000000000000000005aebecb5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 13275 2861 (minus hi lo) (lookup2 2861 31 76 8 [ pack [0x96980d],
pack [0x1415bfa9],
pack [0x5c0a8465],
pack [0x22604012],
pack [0x2da44bef],
pack [0x53efd1ff],
pack [0x2064100],
pack [0x3d99beff]] [ pack [0xba],
pack [0x6e],
pack [0xff],
pack [0x0],
pack [0xcd],
pack [0x71],
pack [0x64],
pack [0x9a]] [ pack [0x13b26582160080c52030022e48720400f9a97be4800601efeef1e5ffbde60000d724c91a2ca64234fd9fffbe7dfefe27c4fefffbffffffc71fffffdffe3e700002007f808000144bfc8c417e977d0e8006fcca61bf0fc82290e83e546cc4478c000ffbfc2b01f2a366223c60007fdfe159136263eac74e884007ffe17e6b54083fd48128a41fea409453842f58344246b7d8ded06884857dd1c8c3f0d43c00007f003f33b68c7ff7f0028107fa90251483fd48128a7085eb068848d6fb1bda0d1090afba39187e1a8780000fe007e676d188ec3b23e1f7dffffeb677fd7efc078526c02ffffe5f7ffffffff83ffb46bbf6cdc001e0f8400eb97ac000280001,0x103229948001003f99e1d4c809004c008473feaff0400ffc054bffc2003c37f9d3d8c4ed91b14fe9e0045c90e7cc0400dfdae2417c0601ffeef1e57f300001fe49938462a2aaa54fd0327dd523f9000fe6787fb660fbc09004dcffa7fc8000c6cfcddff86fe1],
pack [0x1ef27a5969ff7fbedfd1a381b78db7b74e56a10483fffef3eef7fd7f73ff4780fedf36ffd9f9e00b0360c1c0800101d83b0101f4901c9030c00000200ffff0057cdf7273802be6b39217211f9100800001fa613d801000884760000400000004010004780100002000000020080023c009772ff3ead32603400001e17e6b4100002b49c020023dfcfffe6101bfdbde227f35612f97bca4a62a8cc3f0fc21f8007ffffefff6ffb89620002000056938040047bf9fffcc2037fb7bc44fe6ac25f2f79494c551987e1f843f000fffffdffedff0000103a1f4000000a67fc7bf90042930000fffeff7ffc00300000c84b95699f6222e9f4784537ecdc029380149,0x1fcd9848e001c0041fffd40009004000047ff3dc00400ffc05c3e00a003cb7ff73fdf633eecf78362347036f1a080401ee34b2417ffffee3eef7fd7f728f01fdf66ec01ff99f5eb03fcda22f3801c00107fff48000020090041ffcfb00800006c7fff0014005],
pack [0xa85334480060c95c8ed4de16b090044c4843ca701dab780eb846300087df04fbea2829cada59f9fdc00050a102040001883907617c10108000000fdfa005f9fffa8109f215ffd4094c01eba15f9543f20007feeb7c20103f984f0000067ce4678c0110047fe180002366223c60088023ff0c00500d5500000cc00801ff8b6b48043ba74e00001dd3a7800182080042462290c8f000848c412191c447f12de6001f94f9d500547bb8962001008774e9c00003ba74f0003041000848c452191e0010918824323888fe25bcc003f29f3aa00a8f70000143a1f4200000a272cd6cf3fc84063fab9feda7b220020007fff062ed6609e22e9af7445d85b6ffc279fe13,0x3267b200071ffff00033d8010001c5ff86ac000fbfff9ad8a1200200032009929000cc13391dc9a80561200a08000051ca7000a3780eb842000080ce8700f85b96bb98091f5e0010327dd283ff142ffc000f3660f9c994ac01ab0003fffedee7f220004019],
pack [0xa852344d82160184cc201a162090044849b4352af92800012402000080cfe6b86a29db37e5d5f9e00b027020408106419a0340607c000400001800007001c180000200048000001100252001de95c103000ef8ca6020e0004520100007f3fffc7c000000780100002f1efee3e0000003c0091bf263eac3063c400001e142001fffc450b6ffdde2284374426421185266666b3642c0c4cc84da6c8cc0b02de4001f80000000000000000d6bfff88a16dffbbc45086e884c84230a4ccccd66c8581899909b4d91981605bc8003f000000000000712c51c3e180000014182cac16000fedf007009ada48220004030327b46a974cd4001650880025a09c000380001,0xd4d904e6006c00466000000010005040802000000000cee18a92282003f37f91298c4218289d820200441200bffb3b7a635a001dc000124020000004200002bb66cc03d593f5eb02d4dda6f9bfed42119800b0460b9c914a8408000000002d86973b5786ff9],
pack [0x1010480060c85823d4d0022e4873b3b6024294000000013402018500011d0000ab00010004a0400b0240000000060012324600700004000000000000000000000229049900001048248801281121020000000001800000000060000400000000000000000000003081010000000000000193237aaac3064380000000406b4100000006c02200001b6bbc60064024100000012c1028200000024000a0283c07e041000033800038962d6820000000d8044000036d778c00c8048200000025820504000000480014050780fc0820000670000712c51fbffc000001e1b0052c900c52c900d809bdac8200000037d37062ed6609a0060d25c00cc293c000380001,0x46230a141fc46001e310914a84c17380008c00000ceed8a922b350802008149000cc113007c9b42c5c90e608484810421c9400000134020185808d70d52e00008020002a04b020000002c0040001180070008204001000400023000002186973b5064001]] [ pack [0x43f301d7ec38600e00a],
pack [0x8312f0262bc76c0000f],
pack [0xa00001807909f1c0]]))); let yx := (inflate 13275 2861 (minus hi lo) (lookup2 2861 7 595 19 [ pack [0xc],
pack [0x10],
pack [0x6f],
pack [0x10],
pack [0x76],
pack [0x2f],
pack [0x40],
pack [0x1e]] [ pack [0x73fe2],
pack [0x187ac],
pack [0x53d3],
pack [0x7ac2c],
pack [0x2f1f8],
pack [0x2bf1b],
pack [0xb012],
pack [0x74fed]] [ pack [0xfff66ddddb1732a5ff293a5cc02689fbfeb021befb7f781f34130a020001fffbff010001c06e06000b02ffff837f0ec3a5f4befffb7ffffe2f381ffff001c18f84397bfb3ffc00095c48dbabe105f4816f7f02ab5c3bfdc0cd67146207f3fffc7b2fccbf000023103f9fffe3d97e65f80000ecd118001c007fbfe7fc00407ffefffffbf83fdffff9fc1fefe5213e9abc64231322ed55788458464c974101f97fff80fbc0444173fba6efffdfffff7f07fbffff3f83fdfca427d3578c8462645daaaf108b08c992e8203f2ffff01f7808882e7f74dc44800ebc052072d2c8406ff88406ffa39ffdffbeffffc0b03ffbdfaff5ff6b79f7fad6f37fed3ff3e1fe1f,0x1dcdd66d0a121fff000e2b34904a89c57b860033ffbffffcc003e6f950bf17fb26b9f623e4caf632776b004d13fffbfe86119c95dff8ff340202180001ffd4820003fff80a20a1fffdcdda6f47fa3fffc0008b4dffbdff6ffb23804cf80001e517f3bdffbffa],
pack [0x13300d9b1631a47a282402b006080400f9a9d10483780fdc6431850710004380bf24c9006406000b02efdfc3860e83bff7fe9ff77ffffe08201fff8001c18ffa83298d977fd4194c6cdbaa1f9017f26f71fe613d9b1dff984f6462000c0003872fdcbf7fe1a3100060001c397ee5fbff0d132267ffc306007feffdffcf7fe1003ba74fc0201dd3a7e011e2091e5a3c22b7dbb2ccd478417dd74440b02c0738005ff9df33d6ffdba6effc200774e9f80403ba74fc023c4123cb478456fb76599a8f082fbae888160580e7000bff3be67adffb74dd5fa01e9c05207242c2b703f02b703f039bfdffbedfff80b037fb5faff4ff6739f7face737fedffc259fe12,0x1d7ffffae005c03bfe81fffc090044008406fcafe0400cee59ebe6c2000020099218f621e2c8f4304805600c10000400cf99d24023780fdc643185071087017e4991c0200a20a0b03d7ffffab805c00effa07fff004200900441bf27f880025aeff3bd804001],
pack [0x57b7699dfff7faf9f6fde048cefefe0401fffff106d63019dc753a0287de00439515ffff3fffffe00000efdf837e0f83e5b8b71f80101c902f2010200005f9ff857d7bfb3ffc0a295c48dba001000080000106211c00100888470000000c000380000000042000000060001c000000002100640000001c0000000000004c7fe000000c0100000002008001810f7ebcb820ffffbefd797001ffff441340000178001e331f4417ee7fe7fffc00000180200000004010003021efd797041ffff7dfaf2e003fffe8826800002f0003c663e882fdcffcfe5f800fdffffe7ad2c0360ff00360ff039ffdffbedfff80f82d8bbd4693f6ef7ffaff5effbdfe3ff3c1fe1e,0x10b26fb080010000988e3ffc080048008406fc33fffffffc4143e7c80000000ba23bffeff5f2e5fbc3431dfdfc000401ffffd24022b0f9dc64321887de8f00d3ffffffe7fb3fff4fd0b27dd224012bd026208fff1d4236eb5723bf4cf880016797f3bf819002]] [ pack [0x5fbf019c00011007d25e8000bf01fb380002200fa4e8fc0019bfff040f82fe82feeffffb5a00001000083f659d680000400020fd967f01cfffe00000427ff2e00001fc207f401fffff],
pack [0x412803ffda0000020042da8900d00fdfb40000040085b09430fd98630e7cffdc5fdc5900004a5c00810000c0000029700204000300000010070001e000000000cc00000000000000fffff],
pack [0x1c0001200415e6000000000038000240082be100f000000000007f3b7f3b10000000c0001000080000000300004000200000210070000c9029ff8000346b1b811d2026cfffff],
pack [0x802000000004282800000080004000000008500140f0000000000003ff83ff80000400000810000c0000000000204000300000010070000d6fd6000072080400543b5547500000],
pack [0x204000000000000000100080400200000000000000008000000000000000000000000000000000000000000000000000000000000000000e0012000000000000000000000000000000]])); Veto.mk 13275 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x11ff9ffff4a3fffffffffdffdffbff44000003cd7cd7ffdffff7dffffbffb7fbfff7ff6ff7ebbbffffffffdffc81084,0x291ffe8ff94a3ff411ff1021021042084001003cd7cd440210008ffffc40af99e7f8815f33cebbb5ddf8800204f7ff7f,0x11ff88ff80a3fe011ff0000001042080000003cd7cd4000000000007c00adbbeff8015b77debbb5dd80000003001c07,0x16e0017006b5c00bee00efdefdefbdf7bffeffc32832bbfdefff700003ff52441007fea488200000001f7ffdfc3fe3f8],[0x3ffff80001ffffe00000000000000003ffffffffffffc0000000000000000000000000000001e4450010000003c00000,0x3000000,0x0,0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebbb5dde7ffffffffffff],[0x2f6617b36b5ffebefffef8ef8ff5febbff800032832bbf8effe000040415788608082af10c13db9ed9f7ff8702cdfff,0x17fff1fff8b7ffea7fffefdefdefbdf7bffefffffffffbfdefff70003fbff97fbf7f7ff2ff7fffffff9f7ffdff3fe3f8,0x2800060007500015c000102102fffffc400100000000040210008fffa04006b3cf40800d679e00000060800203c80c83,0x3f669fb300fecc03f660000000000000000003fffffc000000000005fbff94c30bf7ff298601990cc8000000024d214],[0x99686c80df7f43fff10f10f11e23c000a03820020040f1003ffffff7c06b3cffef80d679fe6ff37f8800ffc133f7f,0x16fbf97dfebdf7ebefbfefdefdefbdf7bffeffc3bc3bfbfdefff700043bff97fbc877ff2ff78bbb5dde77ffdf8fff3fc,0x22a45400000003bc3bc0000000000003bff94c30077ff29861444a2278000000000000,0x3d0d9686cfe21b3f90d9deadeadd5bab7f1dfc7c43c437dadfc68ffffc4006b3cff8800d679ea2251106e7ea77db3def],[0x3ee0077dfe07c8003fff0020020040080005fc4128128002000082002083fdffff4107fbfffe1bb0dd8800020737effb,0x3fe40ff207ffc81ffe40ffffffffffffffffffff6bf6bfffffffffffffff56c453fffead88a7444a2267fffffcc81c87,0x2e001700005c0002e00000000dd5ba80000003f6bf68000000000005fff56c450bffead88a1444a2200000000001004,0x1bf80df81837e041bf21521522a45480e2038094094825203970002000a93baf400152775ebbb5dd8118158b37ef7b],[0x800001800004000215215efbdf480e203bed7ed482520397fffdffeaec450bffd5d88a1444a226118158837f37c,0x2afbff7df95df7f46fbf31731732e65cc0e30381bc1bcc273039ffffa0c3ffffff4187fffffffffffff998178b37ef7b,0x1504008206a2080b9040ce8ce8cd19a33f1cfc7e43e433d8cfc600005f7c020000bef80400000000001e67e8743ff3fc,0x2afbff7df95df7f46fbf31731732e65cc0e30381bc1bcc273039ffffa083fdffff4107fbffffffffffe198178bc00c03],[0x3d00068007e2001f9000de2de2feffdf7f15fc7dffdff7d2dfc480003ffff97fbf7ffff2ff7e00000066e7e207c80c83,0x3d04068207e2081f9040deadeadd5bab7f1dfc7e43e437dadfc68fffdf7c06a248bef80d449000000006e7ea77c81c87,0x2fbf97df81df7e06fbf21521522a45480e20381bc1bc825203970002083f97fbf4107f2ff7fffffff9918158f37ef7b,0x3d04068207e2081f9040deadeadd5bab7f1dfc7e43e437dadfc68fffdf7c068040bef80d008000000066e7ea70c81084]] [3, 6, 24, 27, 28, 31, 45, 51, 52, 58, 59, 60, 62, 66, 67, 68, 69, 70, 121]) (let caps := (lookup2 1754 15 64 10 [ pack [0x7968],
pack [0x5827],
pack [0x4208],
pack [0x7b6f],
pack [0x408],
pack [0x54cc],
pack [0x5c11],
pack [0x4408],
pack [0x7cdd],
pack [0x8]] [ pack [0xe8],
pack [0xed],
pack [0x85],
pack [0x37d],
pack [0x0],
pack [0x149],
pack [0x108],
pack [0x16d],
pack [0x7f],
pack [0x0]] [ pack [0x36c2136188048205590c306703652ed42780d3680408802bb431891feb00001fdbe0088a30ad8426c205880482b21860e01eeca5a84fc069a00281102ed0c6247fac00007f6ef00448cbd3d3d3d3ddeef77bb947a3f94649c7e4fec91b49f7dfee16fffe1adffe1d83f1fbfffc30011ff8782fc7effff0c0027f01effffff75ffe880406440c001effffff75ffe880406440c0a10cffbffef810210ffffe10c0000001117c43fc43b7806000020301e0100001e0781c199117c43fc43b7806000020301e0100001e0781c199f820f040633ecfbfe6080004073d9e],
pack [0x23f9000131439f82f7408209f87c2dbd8184c0a48a072bd7bc4418e1e00e000200360875614bf2000242f1439fae8104130ffb85bb030260d22970e57af11063878038000800cb043a854404040404e271389c100b0194692062612c91d9bf7d23a7a004a6f400a6307fe00000401c44029905ff80000100711005effffc00000020007092af7e5effffc00000020007092af7e5ce90000000870d8cfe000000371dc5d7774007400374798384980c1d1ec1c25aa6a943ff7774007400374798384980c1d1ec1c25aa6a943ffdfbdf052c63ffffe67c83f847f3d9e],
pack [0x376820018c80232104d043087f110200c1266543a24051883643033011000002002f88df3feed04003210c802309a08613e1a02041828332ae88880a30d90c0cc0440000080087c45fff0686868686c361b0d86a8cc1fc0363a3913fff26d38eba701d077083c0718e0003877000805581c6e0000e1dc00201360a0000016045a030200062a80ca0000016045a030200062a80cb9c2e00380070e39c01dc0000301c041980400040000007982439bcc009cc120421088399980400040000007982439bcc009cc120421088399d8597f92003ccf37e7bf277e2f3d9e],
pack [0x200800090083880249800209b8010223000441002007181248f30480004000020264800d2340100012024083881300041306822046000220808120e30123cc120001000008098240068d3b3b3b3b3b1d8ec7639c76d600649c5cdfe40fb5245108109801101300108200fc40003c801000422003f10000f2002000e60000008a000760406007000e60000008a000760406007000002004001000000000001ef0000000110000000000000003c00000000001e0020080431110000000000000003c00000000001e00200804311c061f064843aeeb7e7800300063d1e]] [ pack [0xee6b9c000085c0e7],
pack [0xe86a01fff8424000],
pack [0x806000000c60108],
pack [0x120000000000]]); let marked := pack [0x200800010003800200000209a800000000044000000700100000000000000002000000050040100002020003800000041106800000000220000100e000000000000000000800000002010000000000000000000000000000000000000001200000008000001000000000e000000000000000000380000000000000e000000000000000000007000e000000000000000000007000000000000000000000000000000000000000000000000003800000000001c0000000020000000000000000003800000000001c00000000200000100008400200041800300000000]; Trim.mk 1754 [caps.take 5,caps.drop 5] (inflate 1754 1361 (pack [0x1ff7fffeeffc7ffdefff7df647daff73ffdbbfdbdff8efef7fffe7fe1ffffffdffef7ffadebfeffffdfdeffc7fdffefbecf9375fe7ff7ddfef7eff1dfdffff9ff87ffffff7ffb7bffd7ac4c4c4c4c4e271389c738b29fffb63e3613ff1fed7df7f6e4aff6fc93f6fedc003ffffbf7ffe7dbedf000ffffefdfff9ff170003ffffffffdffffff8bff170003ffffffffdffffff8bffff51ffc7ff7effff01ffffffffffffeee8fff8fffc8ffbfc7fffdfe3fffe3fe7f9fefceeee8fff8fffc8ffbfc7fffdfe3fffe3fe7f9fefcee3fbe8fff39c711c7987ffcfff9feff]) [ pack [0x1ff7dd93fffffffff7ffefff37f743fffffffffffd33ffffbffffd94ffffffffefdb27fffffffff7ffdfffcdf695fffffffffffa67ffff7ffffe29fffffffffffffffffffffffffffffffffff67ffecfff7fffff78ffb3ff7fffffde7fecffff3fff3fbcfffffffffff9fff9fde7ffffffffff428853beffffffef5fc7f1fdfff5afad7fffffffffffffffffbfbfffffb6bdb5effffffffffffffffff7f7fffffffcfffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffdffffdfff7fffffffffeffffefffbffffffffffff7feffffffffffffffffffffdbffdfffffffffffffffffffffffffffffff7ffbffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x180da3e77fffdfcfc8223fbec828ff1dfbffffb8d2cc3291f87f6e6fe7faa778ff47ffffe2f9e810443ffc7e91ebc87ebffebd5fb8793ffafddfdffffd1f9ff7ffeeffffffff7fffff5ce10d5dad0b7d44bfdaadf7f1ef548fee67bbfc775ffff3f1eff3bfff77f84affeb7fb37e3c2893e738ffffcfff18c011fff1ffefe3fb7ffffe8fccf9ee7e7a233c9bf7de47ff6fffffd1f99f3dcfcf4467937efbc8ffffff817fff2a92560e140],
pack [0x1e7fdffff17cfff4179ddff1ff57ff92ff5ff5fe6fffbd7ff77fefeffffd27f41bbfcefcffffbfef3bfee3b26fffaff7fcfff5a5d866e3e4fdd9dff3fede9fbffeffffffffffffffff5fffffffffffffffffffffffffffffffffffffffffa95ffd6ff66fc7859a7fffff9f8f7f9dfffffffffffe7fffcfffff7fffefbfffefdfffdbffe8cbf66dfdfffeff7fdff7bffbfffb7ffd197ecdbfbfffdfeffbfef7ffffffffefff0bc97cd40e1],
pack [0x180f83f661fcdfc400003fbcfd00fe1bf87ff1b84bdc301bf17f6f6fe47c27701f07ecfcc3f9a800007ef73e01ff0df0fcfe3517b86037e2fddddff23e1e8db6eeeffbfffff7bfffff4c60041f8403f4003f808fe7f0fd000fe023f9fc3f09fffc0107e03f8512784fffe0083f01fc2893def5be77cffffbd011ffe1bfefef911fd8fe80c06068303030181bdfde07f223fb1fd0180c0d06060603037bfbc0ffffff816fff0a805406060],
pack [0x1ff27c1b8882202bffffe7ff27ff03fe84200845bd23cbe0008091901847ffffe4f83702110457ffffdf7fc9fe11ff4842010afa4797c0010226200c23ffedfeefff38cd7ea0813649ffffffe67ffccbfd407f07000432fd701fc1c0008cf6f803fe0b9c387b7407b7c01ff05ce1c3dfe03fff418830003bdfe0e70180601cfc802401773ff117fffdcffd440809ffff9004802ee7fe22ffffb9ffa881013ffc003cfe02afd524a921f1f],
pack [0x1ff7fd9bffeb3fb77fffefff37ff43ecffffae77f913ffffbffffd903fffffffeffb37fbffd66effffdfffcdfe95f67ffbf5cff227ffff7ffffe207ffffffdffeffffaffffffb3bf6dfffffbb67bf6cffff87ff758eeb3fffe1ffdd63bac56ffdfffffbffffffd8fb7fefffffdffffffec7ffd418833fffffffeef5fc771ddfff5afad773ffffffffdcfffffbfbffffffeb5f5aee7ffffffffb9fffff7f7fffc047ffffffffffffffbfbf],
pack [0x1dffffeffffffffffffffffffafffffffffffffff6fffff5fefffe7fffbbff77ffffdfffffffffffffffebffffffffffffffffedffffebfdfff9ffffdffeeffefffffffffffffbff7ffffff57daf89b57abffffaffffeff7cfffffbfff7befc73b1dff7bf7efcbff7e39d8effbdfbf7e5fef8abff7ffaebe2fff5aff7fdffbfe7ff3fffff9fffcfcfffe7fffffffffffcffe7fffff3fff9f9fffcffffffffffffffffff800fffffffffff],
pack [0x1ffffffff37ffff53fffdffdcfffbffffffffffffeffffffffffffffffffffffffffffffe6ffea7fffbfff73ff7bfffffffffffdfffffffffffffffffffffffffffffffffdfffffffff39d0fcbf57f7fc7fffffdfffbdd5abffffe7ffff7bf35f4fbfef7efdcbffdf9afa7dff7bf7ee5fff17fffffffdf45ffffbdfeffbff7ffffdffefffffffffffffffffffffffffffffbffdffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x17fdffefffffffffffffff43fa5ffffdffdffffe6effbdfffffffeffefbfffeffbffdffffffffffffffd88febfeffeffbffffd5dff7bfffffffbfff7dffffb6d1111e73fffaf7dfffff39efefddeff7ebffffffaffffefaffffffe7ffff7fffffffffdfffffeefffffffffffeffffff77fd8c7bdf7bfffe73fff18fe7f9fffb7fffffffffffffffffffffffff7f7f816fffffffffffffffffffffffffefeff03ffe313fff0fffffffffff],
pack [0x78dfffc7fffdffbfffff00ecfffbc6d3bdfffbfbc23ffffbffffffb27bc180f1bfff8ffffffb7ffffe01fb3ff7e36b7bffff6f847ffff7ffffff633de0072491110c700000f780000a31f7adbeafbbadffbf778fffbdeb7fefdde3fff7bff5add6ef42fc786effffad6eb77a17e3c377fe8c6ffffffffe73eef18fe7f9ff303ffffffffff0fff8787ffc3fff7f7f8007fffffffffe1fff0f0fff87ffefeff03ffdffedf70fffffffe1e1],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1754 89 (marked) [ pack [0x3c23c0f04f0ffffff0e00a],
pack [0x141fc3d07f0f800007fffff],
pack [0x17c3bcdf26f27ffff8001e0],
pack [0x83c4320d90c0000001020f]]),(inflate 1754 89 (marked) [ pack [0x1c3dc3f0fb0e000000103ef],
pack [0x83e0320dc0c0000001020f],
pack [0x17c1fcdf23f3ffffffefdff],
pack [0x83e0320dc0c00000010200]])] (inflate 1754 89 (marked) [ pack [0x3c03c0f00f07fffffefcc0],
pack [0x3c03c0f00f07fffffefcc0],
pack [0xc0020000000000000000],
pack [0x8000000180000000000010],
pack [0x0],
pack [0x7efc00],
pack [0x3c03c0f00f07ffff800000],
pack [0x3c0300d80c000000103c0],
pack [0x14134350650c0000001023f],
pack [0x83ec3a0df0f8000001021f],
pack [0x1c2180f0a2038000000012a],
pack [0x1403c0d0270380000000125]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 539 118 (pack [0x680006b00790000087e80005b0072000018784210842108200388000e44010040000000400000004100000010400000040080007129cf32223e2539e64447022a0407af]) [pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffc00000fff],
pack [0x3ffffffffffffc00000003ffffcfff],
pack [0x3ffff000000003fffffffffffff000],
pack [0xffffc0003fffffffffffff000],
pack [0x3fc000000000000000000],
pack [0x3fc0000000000003000],
pack [0xfffe0000],
pack [0x3ffcfffe000000000],
pack [0x207fcffffbbbbbffeff01aff01bffe],
pack [0x3fffb81fe77777ffde0f95e0f97ffd],
pack [0x4070101c30300000006c0006fd03],
pack [0x38000e000c0c0001ce001ce000c0],
pack [0x3fc7fff1feeeec003e31ffe31fcf3f],
pack [0x1fbff7effddddc0031ffff1ffffcff],
pack [0x10000],
pack [0x1000000000],
pack [0x3f440f9d9b3330fc292d4a92d4abf6],
pack [0x3cf33f70433330f314d2a54d2a67ed],
pack [0x33800ce003030000f0000300000244],
pack [0xc0c2ca80000000000000],
pack [0xa2ea24b70ccc1354fffe0fffe0c18],
pack [0xfb9d3eeaccccfaff2881f2881d003],
pack [0x35dffdb7ffffff5fff77fff77fffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffffff000],
pack [0x3f800fe003c3c3fff0000300000e00],
pack [0x7ff01ffc3c3c000ffffcfffffdff],
pack [0x7fb01ff83c33000ffffcffffedbb],
pack [0x3f800fe003c3c0fff0000300000244],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff],
pack [0x3fffffffffffffffffffffffffffff]]; compactArchive 12 539 [rows[0]?.getD 0,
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
0,
rows[11]?.getD 0,
rows[12]?.getD 0,
0,
0,
0,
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
rows[33]?.getD 0,
rows[34]?.getD 0,
rows[35]?.getD 0,
rows[36]?.getD 0,
0,
0,
pack [0x27e0030c017fc000702700020c08180000837bc007bc007dfc07fe004000000000000000000000000000000003fffffc01c400000e0020000001c004000000007fbf386],
pack [0x201c00430880300001a0fc00c301e7e000707bc007bc007dfc07fe002000000000000000000000000ffffff000000000003a0000f0080000001e0100000000019fbf385],
pack [0x800000008000000000800000008000000000000000000006000300c0000000c0000000c0000000000000000000000000008200000000104000000000000280],
pack [0x1003800002000e00021003800002001c00008000000000000000000003c000038000000f8000000c00000000000000000000000001804100000030082000001e0000000],
pack [0x610780ff00801ff0204c0780ff00403fe00801ef001ef00000000001c7c3f0c78000000780000000ffffff003fffffc39ff8000800410001c1000820003801e0000000],
pack [0xf7780e0003de084030374e0e0181bc104001ef001ef00000000000023fffc47fffffffffffffff000000ffc000003f7f97ffc01fbaeffe2003f75dffc4ffe000007b],
pack [0x59e08c7ffff7ffdfffd83c8f1ffffbffbfff84210fffff8203fffffffffff8fffffffffc47fffffff000000ffc000003eff8fffffe77dfffffffcefbffffffe1e07fc7b],
pack [0x7ffffff01fffc23ffffffffff01fe7e47ffffffff84210fffff801ffffdfc7f3bffffff3bffffff3ffffffffffffffffde07ffff7fffffffffefffffffffff9fffc0ffc],
0,
0,
pack [0x300800000000000000000000004042270000110001100005001ad4000000000000000000000000000000000000000002000000000000160000000002c001b0000000],
pack [0x80211700003002000000000000002080020800028015aa00000000000000000000000000000000000000001000000000000160000000002c000164000000],
pack [0x21000000128020d20044000000144041a2000010800108000180000000000000403f0000403f00000003c1000000f04000000000000000000000000000000000000000],
pack [0x5824e83fb510d160185904e91fb52862c018042000420002216008018ffe2f897b038fd17b038fd00f803bf003e00efc3801c0ff010451001de0208a2003b1600244c00],
pack [0x5810a83054800ca00a5c00a910540019408884400044000213e004061da85a17d0e07e0fd0e07e0c307c03800c1f00e03bffb8e36c04510229ed808a204530e00040c00],
pack [0x7a00000007680000000f4000000e340000008200082000c0be080001fe5470cc89a498bba9a499b2c63a67ccb18e99f1091269800630cccc0000c6199980c60a102450],
pack [0x795df8bfebf7fddbf5ff29f93febfbfbb7f76f7bdfffffebb49fffff801c3953ba552554c8552546931b557aa4c6d55eae489557fffbaeffe7ffff75dffcff9ffbffc7b],
pack [0x27ef17c53e8d76660a23ff16e53e1eaccc88fbdef6b5ad7dfc06ee31ffc3f0fc053c92fc053c92fffad6c88ffeb5b223c7fe4f2cdbdefba01c1b7bdf74038badffb73ff],
pack [0x7effffffff7bffffffffdffffffffdffff7fdef7bdef7bdf7ffddeffe4ffffffffefffffffeffffdf5adfff77d6b7ffdfffffbffb63df77ffff6c7beeffff7e217effaf],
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
rows[43]?.getD 0,
rows[44]?.getD 0,
0,
0,
0,
rows[45]?.getD 0,
rows[46]?.getD 0,
0,
0,
0,
pack [0x37ffff4ff3fffffffdb7fffecff3ffffffff7bdef7bdef7dfc07fe001fbfcff3fffffff3fffffff3fffffffffffffffffe07fffcfff7dffffe1ffefbffffcf81ffbf17f],
pack [0x800000002000000000800000000800000000000000000006040300c0000000c0000000c000000000000000001f8000000082000000001040000001e0000280],
0,
0,
0,
pack [0x5ef408fe2d7fdde5203bf402fe2bbfbbcd0ca5294a529493204cdce725775deaffc001eaffc001fbfffc02eeffff00b87fe7f00ff738efbb41fee71df768f9ff32607b],
pack [0x5a10a83015280221285c40a910154404422804210842108201f800318da80a015003ffc15003ffc000003fd000000ff4380180ff0004510449e0008a208930600040c00],
0,
0,
0,
pack [0x7e37fcbffff8dffffe7dc7fd3fffec7ffffc88421084210c3c608e0f9ffeffbfffe07fffffe07ffc7ffffff11ffffffc7ffffffcfffc7f1ffe1fff8fe3ffc1e2a387c78],
pack [0x7a35bce53f38d661bffd45bf253f6c6cc33f88421084210c3c608e0f8dec7b1dd8007fddd8007fdc30003ff00c000ffc3bf980ff000c71066fe0018e20cdfffe1fbf7ff],
pack [0x4c02447ac6c0099ec7c882471ac680133dc7f7bdef7bdef3c39f71f0121284a227e3802227e380204fffc00113fff00044067f03fff00e1993fffe01c3327e5cbc38bff],
pack [0x7e37fcfffff8dffffffdc7ff3fffec7fffffffffffffffffffffffff9ffeffbfffe3ffffffe3fffc7ffffff11ffffffc7ffffffffffc7f1fffffff8fe3fffffebfbffff],
pack [0x5ca431ac0c7299e4002ba40dac093933cc000000000000000000000721384e227fc002227fc0023cfffc00ff3fff003c4067f00fff38ef9901ffe71df320001e040800],
pack [0x6dca57fec6d7a99ed7eaba57fbc6b3d33dd78842108421042c000a0e7217c5f2affc0032affc0033cfffc02ff3fff00bc6067f00fff38ef9921ffe71df324141fcf9fff],
pack [0x69ed17a52617f440966b3d15e5263be8811488421084210c3c608e0fed854150881c0010881c0013b000003eec00000f82000000000380e2260000701c44c1e34244478],
pack [0x6dca57fac6c7299ec7eaba57fac693933dc780000000000000000000721384e227fc002227fc0023cfffc00ff3fff003c4067f03fff38ef993fffe71df327e5dfdfbfff],
pack [0x6def57ffe6d7fdded7ebbf57ffe6bbfbbdd788421084210c3c608e0fff97c5f2affc0032affc0033ffffc03ffffff00fc6067f03fff38efbb7fffe71df76fffffffffff],
pack [0x402401ac0c0099e400082401ac080133cc000000000000000000000121284a227e0002227e000204fffc00113fff00044067f00fff00e19901ffe01c3320000a000800],
pack [0x300c07fffffc07fffffc0ffffff003fffffc01f800000000000000000000000000000000000],
pack [0x202510852810d4401021051025282868801008421084210c3c608e0f84c4711c8800001c8800001c300000300c00000c03f800000008200224000104004481a20387400],
0,
0,
pack [0x4def403feed7fdde524bbf411feebbfbbcd0ce739ce739cb31fccc31edd745d2affc0012affc0013bfffc02eeffff00b86067f03ff7baefbb5ffef75df76bfffec99000],
pack [0x5fffe83fffffffff7a5fffe91ffffffffef8ce739ce739cb31fccc31edff7fdfffffffdfffffffdfbffffffeefffffffbfffffffff7ffffffdffefffffffbfffe000000],
pack [0x5fffe83fffffffff7a5fffe91ffffffffef8ce739ce739cb31fccc31edff7fdfffffffdfffffffdfbffffffeefffffffbfffffffff7ffffffdffefffffffbfffe000000],
pack [0x5fffe83fffffffff7a5fffe91ffffffffef8ce739ce739cb31fccc31edff7fdfffffffdfffffffdfbffffffeefffffffbfffffffff7ffffffdffefffffffbfffe000000],
pack [0x5fffe83fffffffff7a5fffe91ffffffffef8ce739ce739cb31fccc31edff7fdfffffffdfffffffdfbffffffeefffffffbfffffffff7ffffffdffefffffffbfffe000000],
pack [0x200017c00000000085a00016e00000000107318c6318c634ce0333ce1200802000000020000000204000000110000000400000000080000002001000000040001ffffff],
rows[47]?.getD 0,
rows[48]?.getD 0,
0,
0,
0,
0,
rows[49]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 12 checkpoint [] 7 (launchWindow 67 68) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xa8bdb15b69cb5b1d5b63ab5a89696f75b1d5b63ab5a89696fbad048da091ad042437ad048da091ad0424376cbbd8b3f6d977b167ccd4548ae28e1631454aa6f62257723352df2dd2db2d92d8bb2ec5d695d9762eb4aed45ed8adb4e5ad8eadb1d5ad44b4b7bad8eadb1d5ad44b4b7dd68246d048d682121bd68246d048d682121bb65dec59fb6cbbd8b3e66a2a4571470b18a2a5537b112bb919a96d96c96bda2cdbda2cdaf2af7363df59b6a8ed8ad4ed8bad3995c60c48d4ef2d96d2d974c71aa8aad3b695d3b695e95156d2bd8dbceb59dd72f75cbea76af9aebab9a998f5db6bb6d766eaec62d2a5d68a93aa57277299b525c692b2d55693b37576baed55,0xc68a95372d38ae71470c68a953738a3863454a9bb32ad732567adabae64acf5cc959ed5d4d156350965395319554aa5b28d2a73252a342594e54c65552bffd2b3d6c756b512d2d56a25a5bd397458d6aa2ab585ac95564af34b744d688d31d68d15671470c68a95372d38ae71470c68a953738a3863454a9bb32ad732567adabae64acf5cc959ed5d4d156350965395319554aa5b28d2a73252a342594e54c65552bffd2b3d68246b41090d5682121bd395448c68a28beb657eb767b73db7765edf5d992b3deb7565566e34369d5933bba424c8d484d7dcddd1bb8df5bab2ab371a26d3ab2676af62cebca8d8eabca8d8effbe5ba5b1765d8bad2bb2ec5d695d,0x8d6d8fbbbbbddde7e79e9ba73fde5f7693fde5f7693d3a74eedd2dd2f5a6189b569557dbb51552ed0b685da848fa5c975a559d6ea6ba2d7724292fa5c975a579d6ea6ba2d61b29c4c6555f52b0d94e2632aafe956e3ab86ca713195576fd5ae87bea5b62449034bc9cba52d5b933badaf56ba53df52c6b1a2d822108d56228d42594e54c65552b36ab6bbcb9deffe71c69aaab5674d6b4d94689cc94abd4ad3651a273252afd2acd1cab4d94689cc94ab4d952e872ca5bad89cba516a6b118d5ae68b717a63952e94e594b1ac68b7288e2b74b651a54e64a546ac451bcab67d77973bdffcd0d1a65295aa8e4d5b5c5ae95574af3db754d7cafb5d68d15671470,0x4982b65dc5dd2fa99b8b5b1d5ad44b4b7abd5ad048e6cbbb2d9775a08486ef9b46e3deadc3b4dd74511545bee466a5be95f50cee466a5a68bb8a958bdc54ac5d976b3cb3b78eb54c74c72cc496cb16b38e9098b61698e58890c960d5682121bb1198202140411d88f1b1312638d29493499d1f2d2a4698e5e6d36796d9762a762947b54c276cb745fb645f29168b68ad7b5a4c15b2ec97d48ad8eae7616b41235a08486f452365dd96cbbad44b4b77cda371ef56e1da6eba288aa2df723352d85de4af8847723352eeaef66f7577b376d979de725bcef392de779c86f3bce4377774ddddd377774ddddd379779ce9df6557715f2ae4b3a74dbb9c99dab4e3625,0x2cbb59e59dbd74da6bae949ab71698e59892d962d56a25a5bf95d31cb112192c1accc1412a8248fe578d898931d692548a59c3e5a548d31ddb9daef3ed7319dcb45a4cf2db2d96e8be562c8be6d16d15af6b],
pack [0x6efb7f6aab5fe15cde2b9be1d56737fe15cde2b9be1d56737ff0ae6f15cdf0eab39bf0ae6f15cdf0eab39bdafeadefffb5fd5bdffd9ccf99eaabbd55ccfe6dfeb5e7deb7cef2bf2bf2bf2bf2febf97f85ef5fcbfc2f7b77dbfb555aff0ae6f15cdf0eab39bff0ae6f15cdf0eab39bff857378ae6f87559cdf857378ae6f87559cded7f56f7ffdafeadeffece67ccf555deaae67f36ff5af3ef5be7795f95fc04224e04224f09512118834481a6784e52784f3923579c91abd27abf5fabf5f9a86b133ce6d53be6d53bfa266de6fb7d57fcd7f75f7dd7df9afbef69d777dfb7aff55feabfda5dfb2cdc73dce6692b8b9fd9b3b8f3dcce69958bcfed2efdb5fb6b,0xab99f36f596eded555dab99f36f6aaaed5ccf9b7e2ae5d2a535b96f3a54a6b74a94d69c849d5d599c496e4950ececef14a9c93916a7567125b92543b3b3ffb36df85737c3aace6787559cde6267355324ce7e57f25e792f76f955dbfc6fadeca9db6d555dab99f36f596eded555dab99f36f6aaaed5ccf9b7e2ae5d2a535b96f3a54a6b74a94d69c849d5d599c496e4950ececef14a9c93916a7567125b92543b3b3ffb36df85737c3aace6787559cde6267355324ce7fcd7bdaddbfedffd355e7b74d579edd6b32f32e4a77b6ccbf6fe919195f23d5db7b76bf6feeb5997997253af6d997edef2b7bfcb75f7b3cb75f7b7fe57e57e5fd7f2ff0bdebf97f85ef,0xa9ff7bffffefffdafbefbfefdb2db6cb6db2db6cb6df7efdfff3bf3be31257aa22263fdfedf5d7ff7bfbdf6e5dfef4dfe179b72aedfe7efd672bbfef4dfe17bb72aedfe7ef324b72543b3fb379925b92a1d9fd9bdb977cc92dc950ecfba64c8e293333c8a44655698923935313a6f37719323914999ab2e5d6253471679526667125b92543b3b2d5da6509d374ffedf6a4e7675354bf7d8a54e4e45a9becdf6295393916a6fb37a9cadbd8a54e4e45a9b982448e201333d8a892391a92158a9cbb34addbcd42448e440266acb9759b4dbcdbde295392722d4eaf2a4cdad95bca13a6e9ffd9e9a934b53a8ca4bbfe57f25e792f76f955dbfc6fadeca9db6d555d,0x7bdafd7f57f4bfdabeafe15cdf0eab39befcdf0ae6efaffebf5ffe1d56737aefafbef5df76efbf933ab73cdfbd6f9dea5ef755fbd6f9dbcefefdbefdf7edf7ef5eba69e6ef388729f9a8019154807337390e53bd5f3500322a900e6787559cde8db49a56593caf46e7066454fb7309ce874bbf5beaaa23eb7f554d3fb5fdedfddbbb5c91cafafd77ffd77f6bbdafdaedff73ded7ebfa5fed5f0ae6efd5fc2b9be1d56737df9bd7ff5fafff0eab39bd77d7df7aefbb77dfc99d5b9e6fdeb7cef57f52f7baafdeb7cefbf6fbf7dfb7dfb79df3fcf63f9fe7b1fcff3d8fe7f9ec7ffffdfffff7ffffdfffff7f33f3dfbfa09b255ba4dec77efdfd5b5fb7edb6a2bc,0x3af5d34f3779c6194f390e53bd5f3500322a900e6787559cde8de6a006455201ccdda4d2b2c9e57a37383322a7db9c267434bbeb7d55447f7b7f76eed72472bd6feaa9a7f6bf5faefed77aefffb5fb5dbfee],
pack [0x60106300a42131144822893081211a331144822893081211b1988a2411449840908d988a2411449840908d1808a966d2301152cda4122244545030052219003ca0c21aa6c6460460460460400802004c03401002601a300831805210988a2411449840908d1988a2411449840908d8cc451208a24c204846cc451208a24c2048468c0454b3691808a966d20911222a281802910c801e50610d536323023026ab59b8ab59b9a48ed6c67db32ad9a321eda321e3f50cf1fa866da2040220402e7d81ddc7b801c0b801c0c3bb80781058504600800020000c00205c02711093318680010002000042248a2090c22103450211931460908621814581000020184030,0x4408018080020a2800044080105140002204008441b0440806000e088100c110201e3692223efc6b60180ac0037c26b1230068841ef1ad80602b000dffe00204c45126102423cc204846b8db81011e77213409a03cd01a0940100352684805200a0a280004408018080020a2800044080105140002204008441b0440806000e088100c110201e3692223efc6b60180ac0037c26b1230068841ef1ad80602b000dffe00204c45126102423cc204846b8db81011e7721e6c0d00940920490989510c2625443e02c92c93b48604b246808eaeae1bd4e314141836818301649649da44c09648d019aa59a6921b19e6921b19bf8c08c0801004009806802004c034,0x523b191111188881410411020a54129504a541295048102044400400585aa181badb81a90c30c87b19d8cc0000304201300f00800010243088040304201300d0080001024385b0002b0006003c2d80015800300100000e16c000ac001c499330124c0d1301a88e0636cc600ccc180f8da64cc6092607dfb6634802823cc0003f1ad80602b000de0c05dad62c0bffc000000001080112183589001a2105800e0d6240068841600212010583589001a2105e6d9b301b6c0d03536cc6206d6a352360401000f3ed9b31836d81f7ed98c000000d84d624600d1083d980006906c0b5ac5817ff82120008420851091093409a03cd01a0940100352684805200a0a280,0x6080900c404403009881311449840908d0b44988a2420118040233081211a2220d864444066184d110330c6c354d8c92036404c354d8cd1410212810810940840201861803e39b073e7db6e613ed91e1a2c40a7103cfb6dcc27db23cc204846ca4824c84148a065278dbb9831a02c782630136836132cc504409b0c230214420928900e670201100491004021181181931430404806201804988a243102622893081211a1689008c020119840908d11106c322220330c268881986361aa6c64404901b20261aa6c64084a0420425021a282c8b28916459448b22ca24591651222220888882222208888822ce2ca4089b60dca09b0512902070542340f0254d4f,0x20100c30c01f1e6839a2c40a7103cfb6dcc27db23cc204846ca4f9f6db984fb64784126420a4503293c6ddcc18d01b1c131012d06c265988510824a240399c0a088136184604022008042200923023032628],
pack [0x1c1418f15ff9368328d06537789cde3368328d06537789cdf19b419468329bbc4e6f9b419468329bbc4e6f04185010c20830a021862ffdffbfff0feaffc7ff715e3a01403141041041041044180620cd83c031066c1e0e0a0c78affc9b419468329bbc4e6f19b419468329bbc4e6f8cda0ca34194dde2737cda0ca34194dde2737820c28086104185010c317feffdfff87f57fe3ffb8af1d00a018a08208265004085004099b6b6031570814842080402081c24e88e127444021040210402e7dd1ffe7b823f6b823f6c3ffd8781400ae460c803ba00eec34205007eeec800c40823904720cbb41d307dca13d9ec4fef20e4c0f9ca1799e62fe79065da00e401c,0xfdffbffbe3fc671fff9fdffbffb8fffcfeffdffd8f61f1f6beee3a1e3ed7ddc7dafbbf3effb33ffe6fffddeffdfbff37fffbbdffdfdff9bfff77bff7efffec7bacda0ca6ef139bcdde2737b8fdeef8ddff9d3209983ccc1e84fe2ff239472f1ff8cf1fff9fdffbffbe3fc671fff9fdffbffb8fffcfeffdffd8f61f1f6beee3a1e3ed7ddc7dafbbf3effb33ffe6fffddeffdfbff37fffbbdffdfdff9bfff77bff7efffec7bacda0ca6ef139bcdde2737b8fdeef8ddff9de620f6367593ac91eec3cdc7bb0f37f8dffdffdffe1db7ff1fd87f7f780fe3b0fefef01fc77c6ffeffefff63b6ffe3fb99404266d80c5e66d80c5ff82082088300c419b0780620cd83c,0xffa0c511111888b5d5541102acfb6b3edacfb6b3eda81020444704705c6dfc71ddfff3b103883e60c5062c7cbb704783360f45fc7f90a731fe5f7704783360f45fc7f90a73c7ffe7bff7eec7be3fff3dffbf763d1f2edf1fff9effdfbe6ffffcdffeef1fcbfdef8fffff77bfff7fdfcfbffff76fff77ffff7b7e5fdfbcde5dbf9bfff77bff7effafb7ffffbfefffd1bfcf7efdbee7d39e3fffcf7ff7f7b1ef8ffff3dffdfdec7a3f97b7e3fffcf7ff7f7e6ffffcdffeefe3fffff77dffff7ffbe3f97fbdf3effffddbffddffffdedf97f7efe6ffff77bffbfbf9bcbb7fb7f5ffff7fdfffa3bff3dfefedfbcfdc93209983ccc1e84fe2ff239472f1ff8cf1fff9,0x9f71100c20c307635841368329bbc4e6f02329b4195201180402337789cde1ddc07143bbe11c6cceef08e37c0280629983e87ac028062e1810ce07ce86703e740303ffbfc3c37cc63e7dff7f8b7fcde9c3fb8c7083cfbfeff16ff9bcdde2737972c7f7e3afe7f4b97cdddfe39c05fe79fcf0c6e011ddfe5c338efff2082003212065817f3c2010e0d10e0d8dd041041a3184fb88806183b1a9b419530826d06537789cde0465008c020119bbc4e6f0eee038a1ddf08e3667778471be014031420ccc1f43d601403143381f3a19c0f9dc302c8b28d16459468b22ca34591651a22220888882222208888822ce2ca408dff6fef6dfb51a90204eaff8fe9edbffe3,0x20181ffdfe1e19f631c3fb8c7083cfbfeff16ff9bcdde2737972f9f7fdfe2dff37a63fbf1d7f3fa5cbe6eeff1ce027fbcfef0cdc023bbfc800c84819605fcf0b8671dffe4104021c1b1ba1c1a20820834630]]; let ends := pivots (width 8846) 15 baseCode; let startsPilot := (width 8846) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 8846 startsPilot (fun x => ([ pack [0x6def57ffeed7fdded7ebbf57ffeebbfbbdd7fffffffffffffffffffff6d7b5fa2f7f8036af7f8037d7bfc03ff5eff00fc76e5f03fe7baefbb7fb7f75df747ffffdfbfff],
pack [0x6def47f52ed7fdded7ebbf47f52ebbfbbdd7fffffffffffdffffffff94d7e1eeafbf803a2fbf803bedefc03ffb7bf00fc7b66f03dbfbaefba3ffcf75df76fffffdbbfff],
pack [0x296d54eae415f01e95803f45efeea3fb9dc7a117fb193fa203fb0001b6d7f5feafff803eafff803dbffdc037fe94800bc7da7f01bfb98efb96b7f731df72d7806059463],
pack [0x1e347afcad7cdcec7ab2d572ac03ae03d17211fbb19f9a203fb0001d2c0541480d0800c80d0800ffa52000f6fff7005c6fc7f0265f3a679b74cbe74cf36e781805941b],
pack [0x29e944ebc0d7ed52c42a3d472ec0b3faa5c42117bb1939a203fb000196d5555489f8001c89f4001fba7e002fee9f800bc0de34007ff38ee0020ffe71dc0047800040003],
pack [0x4cc8533400c761dec64a9851d10093a3bdc4dee844e6c65dfc84fffe60010042272f0022272f00238003c01fe000f007c5200703da7baefba3fb4f75df747ffffda2ffc],
pack [0x44ce13352e077c96d6439a11d52e1bb92d54dfe844fec65dfc84fffff4d7a1ea2f2f00322f2f0033c583c03ff160f00fc7200703927baeeab7f24f75dd56ffff5da2ffc],
pack [0x6c46105aeec1501e11e98a121aee88a03c937ee847e6c67ffe07fffff292b4fa2645803481758004d7bd401335ef5004c56e5900ff908231141ff21046228381fdfbb84],
pack [0x402030ac000100400008200cac00800080000000000000003600001e243e4ac81ba800a268a80396dec80045b7b200102966a000188200014003104000280000000384],
pack [0x212714cfee109dc811a127162fee285b901300000108420203e1000000145516aec7003eaecb003c3ffdc0300fff700c00de3000a421044aa014842089540400005947b],
pack [0x212410012894800013a12410042822400093a10842108420016200000646f1bc88c0000c88c0000c7a5200201e94800801f878006d800000140db0000002801fe019050],
pack [0x4c0144f406400dc0424881473106801b8040842108421080001800001480000000000000000000000000000000000000020000030000001101e0000002203060a00082b]][x]?).getD 0) (groupPaths 7 (width 8846) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xd1786fdf004413fffee7fffd98fde21d87708093fb9fd81fe3e62fbfcf0c7cc5eff5e0b8fe3c137fffd37fffffff46927c16c5effff75e0dcb3b7fe93c2f2d6bffa2f0dfbe008827fffdcffffb31fbc43b0ee14fefbf8307fffffffffcdfc7f1ff7b7f00ffffffffc2783e0fedb93c10100413ffff73ffff7f754efffffffffffbc5ffbbfffffffffbfffffffffbfffffffff7fffffffffffdfffb7fffffffffe07f87ffffeea9dfffffffffff78bff77fffffffff7fffffffff7ffffffffeffffffffffffbfff6ffffffffffc0ff0fffff7efcffffffffffffff80000033676336761fe42742629d80c8301a099e071054bffb5bbffffff7e1feffdf87fbfff,0xffeffbfffffe25ccfffefdfffbdffffffffffdfbfffffffffffffffffffffffffbffeffea746dd1b746dd1b7fff4ad84b45f50dc4f07fe093900007ffff2f05e01c0380afffdfffc5fffffdfbfffffffff04fd83afff827ec1d7dffffffe1f7fdffffffc3efffff7fffffe1913ff7ae9c3ffdfffffff87216fddee93705bc0005f86a03afff7dfffffffe1fc4af000002ae0387e3fafbffffffc3effbffffff87dffffeffffffc3227fef5d387dfffffff87fe42dfbbdd26e0b78000bf0d40777fffffff87f7ff646bc00000ab80e1f8fea049fdcfec0ff1f317dfe7863e62f7faf05c7f1e09bfffe9bfffffffa3493e0b62f7fffbaf06e59dbff49e1796b5ff,0x37e0a5b6ac3eae1f223d6afe9250b9fffe7f8213d6efe92d07cbf1f1c3f081fffff37f807b87fff7ffe7a1ee7fff00ffeffff7fffe25ccffffeffbfffffffffefffddfbffffffffffffffffffffffffbffeffea737e0a56ea213d6efe92d07d87d5c3e447ad5fd24a173fffcff0bf1f1c3f081fffff37f807b87fff7b9fffc03fff3d0]; let hi := pack [0x2e8010209ba808000110000267021ffa780fdd2c046027e01c19d04030f3833a100a1f4701c3ec80002c80000000016c006938100008a01230c48016c010c294005d0020413750100002200004ce043ff4f01fb010004c98000000000020300c00000000000000000587c1f00044800067d02c00008c00009ffff10000000000043e0044000000000400000000040000000008000000000000000080000000001f80780003fffe20000000000087c0088000000000800000000080000000010000000000000000100000000003f00f000008103000000000000007fffffcc989cc989e000d80c84227f37cfe5f22078e3ab4004a4400000081e0100207804000,0x1004000001da33000102000420000000000204000000000000000000000000040000000809002400900240000052380020af23803801f6c4fdfd00000d0fa1fe3fc7f000020003e00000204000000000fb027c40007d813e2020000001e00020000003c1000008000001e02c00050000000000000040069000110000a40003a01010000008000000000003150f8000551fc781004040000003c0004000000782000010000003c058000a00000000000040000d2000220001480007402020000000000000000091943e0001547f1e04010e96023013f00e0ce8201879c19d08050fa380e1f64000164000000000b600349c08000450091862400b6008614a00,0x480f5a49514110a005c285012c8044000180706c281002c008340e0e3c0f7e00000c807f8478000800185e11c000ff001000080001da330000100400000000010002204000000000000000000000000400000008480f5a91506c281002c008228221400b850a02590088000300f40e0e3c0f7e00000c807f84780008470003fc000c2f]; let ij := (mergePlanes (inflate 5144 3663 (minus lo hi) (lookup2 3663 7 951 13 [ pack [0x1],
pack [0x23],
pack [0x5c],
pack [0x7f],
pack [0x52],
pack [0x1d],
pack [0x4],
pack [0x7b]] [ pack [0xd3a],
pack [0xc1b],
pack [0xac4],
pack [0x17ff],
pack [0x12b3],
pack [0x1ef1],
pack [0x1e31],
pack [0x10e]] [ pack [0x7fb9f85ef9dfdcfeeeffef3bfb9ffc3fd7eff8ffe3fe02b8fffbf8cefedceffee7fc021787ff3f4806018000380400070081c087e0c27e0a10000c3be9c06f84f2e0dd271706d92c0300083000837ffffc0300c0001c0200038040e043f0613f050800061df4e037c279706e938b836c96018004180041bffffe03000000000000000000078000000000000001f8000020c001062ff7f7fbfafcf0b5c02f7ffff3805effffe700bdffffdc02f7ffff42dd0b7fffffffffffffffff97fbfbfdfd7e785ae017bffff9c02f7ffff3805effffee017bffffa16e85bfffffffffffffffffd8184cf7ff7ffd7fffc00000cc599bff61c10400003c3ff17dbff17dbc00,0x23fffffb06ff8ffc0000195db0636bd9db2aba057fe7ccebfffc93e62f900c10480013ede85a07a4feffffa7a804fbbe1f6ed0dfffffffbfffffbfd85be7fea3fff5db0636bfec1bfe3ff0000067d9db2baa057fe7cceb9f317fffe4904806080013ec85a02804f49fdffff4ffbbe1f6e98dfffffffbfffffbffd85be7feb8b8bbbb804ac35bfe7ff82829800000213fffffffffffffffffffff03053240c1ddb7fd6fc1f76dfeb7eef7ff6dbfd6ffe1febf00fe6ffd3ff5c7ffdfc677e021ad6dffeb7fde1ffafb3be7],
pack [0x7fb9f85ef9dfdcfeefffef3bfb9fffbfd7dffcfffbff9abfffbbe3fffedceffae7f80216fdff3f6c000180b939c5172738a1f8c7e0c27e0a10000c3be9c26f84f2e4dd271726d92c1b80000000837ffffe0000c05c9ce28b939c50fc63f0613f050800061df4e137c279726e938b936c960dc000000041bffffe03001e000000001af1e3f7d78f69ef69efef7ff7e400000001062d10128809132fdaffc10020edff820041dbff040083affc10020ebf8efe3feeeed34fee0001ff96880944048997ed7fe0801076ffc10020edff820041d7fe0801075fc77f1ff77769a7f70000ffefe78010016d056000000000bb599bff61fd047ffffffff0393ff0393fff,0x7ffffffb7cfffdf000003f5db7636ffffffefeef7ff833147ffffc19d07fdfffdfc01bfd57a7fd3fe20041982885fb3fffe7fff80000088000818037f9f80efffff5db7636ffedf3fff7c00000ffffffffeeef7ff8331460ce83ffffffdfefffc013fd7a7fa885a7fc4008330fb3fffe7fff8000008800081802b7f9f80ebbbbbbbb924ac35bffffffe82face7ff21244c7a672e70d1fdff800000153240c54d200d40c0114802a0001ffd2900540bfdfebecdfb4937b6d5fffddf1fef4000254803aa068df7f000bbe7],
pack [0x7fb9f85ef9dfdcfeec006f3bfb9f8040286ff8ffe3fe004001c478cefedceffee7fc021386033f5806018046c63ae8d8c75e073fe0c27e0a10001ffffa3d9f7bf61b3cdf30d9d6ede500083000831786000300c023631d746c63af039ff0613f0508000ffffd1ecfbdfb0d9e6f986ceb76f280041800418bc30003000000000000050e1c08287000000000108018100020c001066d1012880911259afbc10020edf7820041dbef040083afbc10020eb782de0feeeed34fee0001ffb6880944048892cd7de0801076fbc10020edf7820041d7de0801075bc16f07f77769a7f70000ffefc78010016d0560003fffffbbdffbe0ff837fffffc3ffe0283fe0280000,0x23ffffe302ff072c000019dff8ffe9c083299914ffe7cceb800093e62fe07e4070001ffd56a17439020041806f7e082570e009000000088000818037f9680fa3fffdff8ffebf8c0bfc1cb0000065c083299914ffe7cceb9f317c0004e0703f20001ffd6a176f7e87204008300082570e04100000008800081802b7f9680fcccccfcfedfe3fdb827ff83bee5ffffffff76eff77bf7ef1fdffffff030d3240c3ddb7fd6fc1f76dfeb7eee0036dbfd6fc02014300fe6ffd3fe2000e23c677e021ad6dffeb7fd6180afb7be7]] [ pack [0x40fff001009bc02383ef7fd3ffffc000782600000000000137fdfffff1e000463049f8240c46f03f00ffffff9ffbfc007f3d2000000000000000000000000000000f7000000000000001ff48e2603fc38001ff48e2603f80803fffe5ca9520ffffffffffffffe5ca9520fffffffffffd3b8600ede800],
pack [0x7fffffffffffffffffff7f882c001c3ffffffffffffffffffeffd218000e1ffff7cffe00000000000100ffffff9ffbfc3fff3d200000000000000000000000000000000000000000000001ff48e2603fc77001ff48e2603fc770000040810200000000000000004081020000000000000000ffff3fffff],
pack [0x40fff000e003c02b837f8badeffc00403800fff001e015c0ffd2fbdcfe00cd88000000240c42103e010000000000000000000ba01e0c268070002d00e01f6927b60005740270500013fe00b71d9fc04303fe00b71d9fc04300000f4081020000000000ffc00f4081020000000000ffc00000003fffff],
pack [0x8000020003c00000000000000000010000040001e0000837ff1fdbf3b90fc0000000000000000000000000000000000000000000000000000f70000000000000000000000000008000000000000000800000000000000000000000000000000000000000000000000000000000]])) (inflate 5144 1023 (minus hi lo) (lookup2 1023 15 220 31 [ pack [0xd9c],
pack [0x3e2c],
pack [0x8a6],
pack [0x4151],
pack [0x2940],
pack [0x7d40],
pack [0x23bf],
pack [0x5eff]] [ pack [0x6d09b311],
pack [0x6360392c],
pack [0x7ab4d1aa],
pack [0x49f4051],
pack [0xd6669b2],
pack [0x38a5b87b],
pack [0x2425c640],
pack [0x5bda3fbf]] [ pack [0x57a2050408717ffd2138e20108c2fffa15e8714814102fff484e38811808bdfe8004001f7f7b67ff9595ff7bffb7ff63084d03ff3f7fffffefa682df3fdfffffb7fbddfbddefdffe200002202427e011c047f6ff7bbf7bbdfbffc40000440484fc023808d243908cffb4993fffc993ffff83608d1c0e0564480200c61fff010],
pack [0x45fb2050460cb2fe039bfe0010ffcfedd13c4713731338bf80e65f801fc0fbfaf8006001f7ffdffe015806f7fffe7bfbdf7b3ffc7bfe020deeb8080e1ff90007bbfe42e00221161febea37ffa0177a410040f77fc81800000283fd7c02bfd000ee4820081fb6bcad6f7bfe83d867e83d867a3708d9c4e056ef9e200d7e1b3fff],
pack [0x5491dcc4c80412fe03987601109dc01595244cb0010100bf80e61d801588f00667fffdffe7f7860006a6a2febfff7febdd70503873f602092eb8282e33fd01073b7fbcd1bcd07d1fe1000022024262010040676ff7de37de2fe3fc214444644a4c4020080d2020000c3b49901c749901c71a3708d9c4e05effbffffd7fce0000],
pack [0x481dcc4c80fb2fc02100600108de00da162ccb3f35320bf0084a1801180f002e0004001f577a601f8015bf7bf037c125d70103c73f6020deeb8082c33fd0107bb0002e002e17e1ff20a2223225272b9627b7760005c005c2fc3fe414444644a4f572c4f6d2021008ebb4befc004befc007a3708d180c0564480200c602ac000]] [ pack [0x97f8758ff1c97dfc058e60ff4a03ff8007f92001fe48c03056d4002],
pack [0xbff375d007dd820b079e2900a20000007bbe201eef8bc006a92aebf],
pack [0xa803f15fe7f77ffc01a6c0001df80052844004a11000e9400003ffb],
pack [0x47ff0a2ffe000204058e060015f800400000c00000330036fdbc000],
pack [0x90088b801037f207040810001007004000003000000f00000240005]]))); let yx := (inflate 5144 1023 (minus hi lo) (lookup2 1023 15 38 12 [ pack [0x23c],
pack [0x5020],
pack [0x2fdf],
pack [0x7820],
pack [0x34c4],
pack [0x2f6d],
pack [0x409a],
pack [0x7f36]] [ pack [0xf9c],
pack [0x9b2],
pack [0xd49],
pack [0x2f6],
pack [0xc6d],
pack [0x82c],
pack [0x388],
pack [0xff7]] [ pack [0x3800fcd4a9cfa7fdfd9af1feff00000e8e000fa7f352a7ff7f66bc7fe0378003a2a9c19efd5fc9c1002022ffb903640f8004503fc0059ef7c002282fe004cf78c00002f002f17f00100a222322507eb96e3f1800005e005e2fe002014444644a0fd72dc7ec002108cefb03ffc4103ffc4162011f3a0d0791af5f7ef3bfc60000],
pack [0x5695233b31f34c033ffef7feff9df01b3500030480409f004fe6bc7ffff7fc25d5524fe1f4884dc1068002ff00f803e07ff4c0178000e1103ffa600bc0007088c07fbd1fbd1e81e00000000000045e839100180bf7a3f7a3d03c0000000000008bd022000000c13ec2c00093efb8093efbe000172ffd0791bb7e8103bfcc0bc0],
pack [0x7a95237b5037580200668600009c00083e000710814118000000a0001fc0002092a9a19e74a847fffe981d09060418100000500833f31ce80000280413f98e773b2000100010011ff30000000002283bef7f6760000200020023fe600000000045072dcfe120c13ec0c000100c300100c30000172ffd07c6c0815efdc1cccbc0],
pack [0x510a004000040100c0100001009c2de814428400010000403004000015880b5885020de07d5ff5bef9797d0100f803ef8000101c00000007c000080e00000000805e00000000000010000000000072810000100bc000000000000200000000000e502000000000000200006fc00006fc0065c8f72a0d07909020810181fcc000]] [ pack [0xff60901f],
pack [0x1400e06c1f],
pack [0x3fd0600000],
pack [0x809070]])); Veto.mk 5144 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x108ffeffe,0x100ffffff,0xf7ffffff,0x7ff000000],[0x6f7ffeffe,0x0,0x108001001,0x7ffffffff],[0x400001001,0x700000000,0x100ffffff,0xffffeffe],[0x1ff01f01f,0xffbdebde,0x6ff000000,0x700421421],[0x0,0x7ff421421,0x0,0x7ffbdfbdf],[0x6ff001001,0x6ffbdfbdf,0x421421,0x7ffbdebde],[0x107001001,0xff421421,0x700bdebde,0x421421]] [24, 45, 62, 67, 69, 133]) (let marked := pack [0x10000000000004000000000000001c001c0000000000000003800380000000000000001c0000000238000000040000000010000000]; Trim.mk 423 [[ pack [0x480100041a00820040c0000020bc024a225d4066be003a280049444ba80cd7c005c500006d0000a000da0001401000718c23400200],
pack [0x5b15f0b7fe16fec57de666663ffffe5cfe5f8065bf9f7bffffcb9fcbf00cb7f7cdffff1e7ffff9a03cfffff343e007c18ff37fc240],
pack [0x400200081a01000080d99999c01c00a100200018404084000014200400030808120000200000005240000000a418f8387000838581],
pack [0x4b17f0bffe17fac5fdffffffffe3e2ffe27fc07fffdffffffc5ffc4ff80fffffdfffff227ffff9f244fffff3e7f8fff9ffe3ffc7c1],
pack [0x10e00f0000e004380200000000001c001c003f80002000000380038007f000002000009c0000040d38000008181000300010000002]],[ pack [0x57ea0f081ae105fa82c0000000001d52fcde7f802660000003aa5f9bcff004c8200000bdf404245f7be80848bc1101f38cf0c3d5eb],
pack [0x2007f87fc10ff801fe0000000000004c215d8000bfaf00000009842bb00017f3e000006067b9c3ecc0cf7387d80606458f2fc02e37],
pack [0x40e00f001ae0003802c00000000000a000203f80406000000014000407f00808200000800000041d000000083810f8307000038182],
pack [0x67efff7fdbeff9fbfec00000000001fee1ffff80ffef0000003fdc3ffff01ffbe00000e1f7bde7fdc3ef7bcff817fff7ffefc3ffff],
pack [0x10000000000004000000000000001c001c0000000000000003800380000000000000001c0000000238000000041000300010000000]]] (inflate 423 309 (pack [0x2f1ff0ffe51ffbc7fd2666663f7fe35fe3dfc07fbf9f7bfffc6bfc7bf80ff7f7cdffff63fffffbe0c7fffff7c3ef07cf8feffc7e7d]) [ pack [0x1effffefffeffbfffff177efafff3c6fbf5bffbffffcfffefd6ff0fc07ffc3f01f87ffffff0fff],
pack [0x1ffffffffffffffffffeffffffffffff7ebddffebffff1bdfaffff83fffffe0fffffffffffffff],
pack [0x1feff9dfdffe75417c8bab7e578acbf2e1e6adf95e2b2fe3279b9f7ffb69fffffc7a60462cffff],
pack [0x1fe77ff7ceffffebff87fffffffffffffffffffffffffffffffa7fffff3e7dffef7dffbfddffff],
pack [0x190601940c9065417a830801100ac3faebe42004402b0ff3af821ffff9087fffe47878078cffff],
pack [0x1010040c2001021e00fc54e489e8000f3e09539227a0003cf82400000090000002847f07820091],
pack [0x1818862c31818abe87fcf6ffedfd340f3e1bdbffb7f4d03cf875e28004d78a001387fffff305db],
pack [0x1ffffffffffffebecffdffdffff7fc6db152afd9cfdfffe2057ffd7c0ffff5f03faf97f97ff000],
pack [0x18bfffffff8bfffffb0eabf673f7fff244bfff7fffdff19d72dfff83fffffe0fffffeffeffffff],
pack [0xffffffbffffffffff8fffbffffffffffffffeffffffffffffffffffffffffffffffffffffffff],
pack [0xffffffbffffff5f7c035f99ff73fbf5d5f57e67fdcfefcf57cc6ffffbf1bfffefff06784fffff],
pack [0x7ffffe3ff7ff9fff9ffd499ecf7ffffdfef5267b3dfffffdfbffd7ffffff5fffffc02787f0fff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 423 23 (marked) [ pack [0x7fffdd],
pack [0x22],
pack [0x7fffdd],
pack [0x22]]),(inflate 423 23 (marked) [ pack [0x22],
pack [0x22],
pack [0x7fffdd],
pack [0x22]])] (inflate 423 23 (marked) [ pack [0x7fffdd],
pack [0x7fffdd],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x7fffdd],
pack [0x22],
pack [0x0],
pack [0x22],
pack [0x0],
pack [0x0],
pack [0x22]]))),
(let baseCode := [ pack [0x2cb695b8b6b1d5b544b4b33da9ab64ced412368246d41090ccecb65b2dac756d8eadaa25a599da56c2da8246d41090ccf624a5113b2d977777777777777da5b114769c352fa748f695688a396a709a96cf4fb4b69712102a0c108b696d2e2a840a84608458da228cff48fe91dda9477eab7b4b6228ed386a5f4e91ed2ed11476d4e1352d9e9f696d2ead32761a6996d2da5d5d4c9d8cd34cb5b4451bfe91fd23bb528ef2adfb62f3b16d2ad2ff6b1d5f3eaadda9ab64cf6a6ad933b556da170d8b695697fb5048f0f446ec494a227b1252889da236d62fada5a5a5df56e656b71dadb8bbef9373df4b4bbeadccad6e3b5edd8b3f7b55dabb4d7cf556fb1b7b],
pack [0x3afc5deaff15cdf8eab39b7f74ca73a7e2b9bc5737e3aace6dfafd7ebfc57378ae6fc7559cdbf177abfc5737e3aace6dfdd329ce9ebf5fffffffffffffff17ea933db7139fef29fc5df5499df6de89cfefdfe2fc5fb962c4c64b27c5f8bf7b58b1383259357d5266ff29ff8cbf4933fdda7e2fd5267b6e273fde53f8bfea933fedbd139fdfbfc5f8bffbd7ab8edecf8bf17ffef5eaf476f66efaa4cffe53ff197e9267eb65ffabf7e5f8bb8bfff15cdf7fa6bf74ca73a7dd329ce9dd35fd5fbf2fc5dc5fff8ae6fbfd35fba6539d3ee994e74ee9afbdbfebebefefaeefbdba7df7df6efeb757dedfdfdf5ddf7b74fbefbfeadeffffb7f6ffb5fb7cedf6faaf],
pack [0x201003881311449840908e182082208262289045126102423860100804c451208a24c2048470c00e204c451261024238608208820804022222222222223c008000100000030600f00330000f300300037e0f801003cdbb77036dc10020079f6eddce1b6e0fcc0003fe00fc000800013c05f8010000200000060c01e00260001a60060006fc1f0020071264cc04930200400e3699331824981b980005fc01f800100002641bf9a052802006003f31144d2c2208208220820820882081104d029401003001f988a26961104104110410410441040882300309090d0daa22049010410c60089226c63e1a1b5444092020821e6a966e318080118038200060b0a1],
pack [0x201183841368329bbc4e6e984f719e7a6d0651a0ca6ef139ba60100804da0ca34194dde27374c60e104da0ca6ef139ba613dc679e804022222222222223c608f2ed1fe6f7706d2f18337976f37fbb7bbfe0f8c1183cdffff9bffdd1823079f7fffeedffeefcde5dbfed2fc3b0832ed3fb7f8c11e5da3fcdeee0da5e3066f2ede6ff76f77fc1f1823079bffff37ffba30460f3effffddbffddf9bcbb7fda5f8761065da7edff99048882306307f36832c8c19084f719e7a13dc679e80c84c824441183183f9b4196460c8427b8cf3d09ee33cf406420f070505010151ddf36cefbeec1c186db0317e0202a3bbe6d9df7dde65010e31808011a83ea1d8680159],
pack [0x2010018010000080000002180000000200001000020000000860100804000020000400000010c0060040000200000008600000000804022222222222223c008000100000030600f001000001000000000e0f80100200000000000100200400000000000000400000fe00fc000800013c0078010000200000060c01e002000002000000001c1f00200400000000000200400800000000000000800001fc01f8001000026001f80040802002003f00000c0c00080000000200000000800040020401001001f8000060600040000000100000000400020003010101010000000000000c00080000001e02020000000000001e00000e3000801000382000600001]]; let ends := pivots (width 2038) 31 baseCode; let startsPilot := (width 2038) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 2038 startsPilot (fun x => ([ pack [0xdefbfaf7fffaea390fe041c4751c87f020c83e0aff82befb1c4b9a],
pack [0xdefbfaf7fffaea390fe04184751c87f020e83e0aff82befb1c4b98],
pack [0x147832f7fffaea390fe041c4751c87f020e806000f82be7b1c498a],
pack [0x5eb378a0fffa2208026041401104013020a03e0af18002bb1c498a],
pack [0x5c7072e0fffaea390fe041c0751c87f020e03e0a9f82a40000418a],
pack [0xdcf3f2e7fffaea380fe04184751c07f020c83e0aff82bcfb044398],
pack [0xdefbfaf7ff6ae2390fe04184711c87f020c83e0aff82bec81c4b98],
pack [0x9638b8b0fffa200800000044751c86d020c00200408012db0c0b9a],
pack [0x46981a34556aea390da04180100400000028040021000a2b140888],
pack [0x20808100000000002400044000001200028000000000000000002],
pack [0xa32007aa900801048000400400824000200e00638018f1180900],
pack [0x928b889700008821090000444410848000280000600018f0180000],
pack [0x400002000000000000000000000000000000000000000202000000]][x]?).getD 0) (groupPaths 6 (width 2038) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffc3ff7fffffffffe1ffffffffffffffffffffffffffffffffff7ffffffff0ffdffffffffff87ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfb]; let hi := pack [0x8000000008800000000410000000008040000000040080000000004000000000000400000000000180000000001020000000002000000000100000000000010000000000006000000000040800000000200c0100000401802000000000000000000000000000020000800003d1]; Veto.mk 882 [(inflate 882 859 (lo) [ pack [0x7ee7ff9ff7cecffdcfffef79ffb9fffdef7bffcffbe77f3ffaffbe7c7bef1cff87c0fbffffffff03d4ffffe9fff233ef5ffe002ffaffbe7c73ef1cff87c0faffffffff03d8ffffe9fffa23ef5ffe00cffb367fdff9fe66cffbffffffffffffff00fffffffffcffdcd9ffe3e],
pack [0x1eb0039fffee4005cfffef0800b9fffdef5801cffff77f5006ffff81d810dcffdff68700000000483400001c00061010c03dea4006ffff81d010dcffdff68600000000483800001c000e0010c03de6401b32000008036640000007ffffffff40ccfffffffff4000419c7dc1],
pack [0x614ffc600011affa300010f5ff46000210a7fe30000880bff900007e2fef2300200979ffffffffb7c7ffffe3fff1ffef3fc215aff900007e27ef2300200978ffffffffb7cbffffe3fff9efef3fc219fff4cffffffffe99fffffff800000000bf33000000000ffffae63823e],
pack [0x7feffffffffeffffffffff7fffffffffeff7ffffffff7feffffffffff7fffffffffffefffffffffffbffffffffffeffffffffffffffffffffffffffffffffffffffffffff7fffffffff7ffffffffffbfe7fdfffff7fcffbffffffffffffffffffffffffffffbfffffffffd7]]),(inflate 882 859 (lo) [ pack [0x4fbc200011000210000081004200001025de100008802870004140260e210070391148110924148d481100924894000000086874004159a61ee1007039574c19a9265ebd4c19bc926e9571c641fc5004fac0000a009f5000038800000000b1bb0000000005000022001e9],
pack [0x1ffffffff7deeffffffbf71dffffff7eeffffffffbef7faffbffff6677ef3ffff7f9b1d9f31b6cb587d9f303b6c1dc8029be09efffffff7ff7fffffff7f9f7ddfbbb6effb7ddfbbfb6e7ddf1effffd722cfbc427ee459f7884ffffffffffffffbbfffffffff7043effff800],
pack [0x6000400000011080000000e2100000001000200000008012000041240880000050300823c44491004823c4404918228e190208520400413d8890c00050304e27cce4934a7827ccfc493e23ffdf43fc8ff0343fdc11fe0687fb80400000000008880000000008ffd100003ff],
pack [0x7ffbbffffffff77ffffffffeeffffffffffddffffffffffdffffbedbff7fffffafcffffe3ffffffffffe3fffffffff7ff6fdf7bdfbffbec27f6f3fffafcfb9fa375ffdb5cffa3743ffd9fe0e30bc03fddfcfbbfbffbbf9f77f7fbffffffffff777fffffffffffbeffffffff]]),(inflate 882 38 (hi &&& lo) [ pack [0x1f7af5ddf9],
pack [0x0],
pack [0x3fffffffff],
pack [0xa3af5ddc0]]),(inflate 882 38 (hi &&& lo) [ pack [0x2a8000667b],
pack [0x1f7fffddff],
pack [0x35c0002239],
pack [0x2abaf5ffc0]])] (minus hi lo) [] []) (Trim.mk 23 [[ pack [0x695a52],
pack [0x2d6b58],
pack [0x5294a3],
pack [0x7ffffb],
pack [0x4]],[ pack [0x184614],
pack [0x3d6f5c],
pack [0x8027],
pack [0x3def7f],
pack [0x0]]] [ pack [0x5ef7bb],
pack [0x7ffffb],
pack [0x25294a],
pack [0x7f7fdb],
pack [0x210842],
pack [0x509423],
pack [0x4ad2b3],
pack [0x7ffff8],
pack [0x7ffffb],
pack [0x6ffbfb],
pack [0x7ffffb],
pack [0x7ffffb],
pack [0x521483],
pack [0x7ffffb]] [[],[]] [])),
(let baseCode := [ pack [0x1ffffa69a8b57],
pack [0x1ffffbdfaef6f],
pack [0x1ffff31b0ee73],
pack [0x1ffff3000cd73],
pack [0x1ffff40011083]]; let ends := pivots (width 49) 31 baseCode; let startsPilot := (width 49) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 6 49 startsPilot (fun x => ([ pack [0x4],
pack [0x0],
pack [0x4],
pack [0x4],
pack [0x4],
pack [0x0],
pack [0x0],
pack [0x4],
pack [0x0],
pack [0x4],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 5 (width 49) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x398773a]; let hi := pack [0x15c2ad4]; Veto.mk 26 [(inflate 26 15 (lo) [ pack [0x2404],
pack [0x7fff],
pack [0x52db],
pack [0x73ff]]),(inflate 26 15 (lo) [ pack [0x0],
pack [0x2d24],
pack [0x7fff],
pack [0x7fff]]),(inflate 26 6 (hi &&& lo) [ pack [0x0],
pack [0x21],
pack [0x1e],
pack [0x21]]),(inflate 26 6 (hi &&& lo) [ pack [0x1a],
pack [0x1e],
pack [0x18],
pack [0x21]])] (minus hi lo) [[0x0,0x3f,0x3f,0x0],[0x3f,0x3f,0x0,0x3f],[0x3f,0x0,0x3f,0x0],[0x0,0x0,0x3f,0x3f],[0x3f,0x0,0x3f,0x3f],[0x0,0x3f,0x3f,0x3f],[0x0,0x3f,0x0,0x3f]] [69]) (Trim.mk 5 [[ pack [0x0],
pack [0x11],
pack [0x11],
pack [0x11],
pack [0x0]],[ pack [0x1d],
pack [0xc],
pack [0x13],
pack [0x1f],
pack [0x0]]] [ pack [0x1d],
pack [0x1f],
pack [0x1b],
pack [0x17],
pack [0x13],
pack [0x1d],
pack [0x1f],
pack [0x0],
pack [0x1f],
pack [0x13],
pack [0x1f],
pack [0x1f],
pack [0x1f],
pack [0x11],
pack [0x1f]] [[],[]] [])),
(let baseCode := [ pack [0x3d],
pack [0x3f],
pack [0x38],
pack [0x38],
pack [0x38]]; let ends := pivots (width 6) 31 baseCode; let startsPilot := (width 6) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 3 6 startsPilot (fun x => ([ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1]][x]?).getD 0) (groupPaths 3 (width 6) startsPilot baseCode [15, 16, 17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 12 (unpack 12 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H17
namespace LaneCover.Pivot.Shores.H17
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 67 68) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H17

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 17985175552 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 18253611008 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 67 68) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H17.gone occ
