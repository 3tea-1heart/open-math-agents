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
namespace LaneCover.Pivot.Shores.H18
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x574ca6b2a75ca72eb29ac99c],
pack [0x7128942792092248e2509937],
pack [0x732994a69249324cda529d3e],
pack [0x4cd66b586db6cdb301ad62c0]]; let ends := pivots (width 95) 15 baseCode; let startsPilot := (width 95) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 95 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 95) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x1f9fcce002108400c613a76]; let hi := pack [0x13cfe780c2eb7adc0f16c588]; Veto.mk 94 [(inflate 94 36 (lo) [ pack [0x19ffcdfff],
pack [0x1833c0fff],
pack [0x1833c0fff],
pack [0x0]]),(inflate 94 36 (lo) [ pack [0x62c43c000],
pack [0x76edbf999],
pack [0xefde7f666],
pack [0x0]]),(inflate 94 16 (hi &&& lo) [ pack [0xdeeb],
pack [0xffff],
pack [0x2114],
pack [0x0]]),(inflate 94 16 (hi &&& lo) [ pack [0x9483],
pack [0xbdd7],
pack [0xdeeb],
pack [0x0]])] (minus hi lo) [[0x3c0b003f,0x14108009,0x3c04203f,0x0],[0xcfe0ffc7,0x0,0x0,0x0],[0x6814a276,0x6a77b8f6,0xfdffff7f,0x0],[0xa2940330,0xd7884749,0x95eb5b89,0x0],[0x92e73d88,0xc3dce5c0,0x6a739ef6,0x0],[0x697bde76,0xfdbfffff,0x83ef7980,0x0],[0x15ef7c89,0xbf6b5b3f,0x6a94a4f6,0x0]] [40, 50, 52, 58, 61, 94, 95, 96, 97, 101, 104, 105, 111, 112, 115, 131, 134]) (Trim.mk 26 [[ pack [0x3feedb8],
pack [0x112a0],
pack [0x3ffffb8],
pack [0x3f86d58],
pack [0x3f86d18]],[ pack [0x3f97fbd],
pack [0xa0],
pack [0x3ffffbf],
pack [0x3f86d5d],
pack [0x3f86d1d]]] (inflate 26 10 (pack [0x792e2]) [ pack [0x3ff],
pack [0x3ff],
pack [0x20e],
pack [0x1bc],
pack [0x1ff],
pack [0xf7],
pack [0x20e],
pack [0x3ff]]) [[],[]] [])),
(let baseCode := [ pack [0xb8aa468b54ae2a91a2d52b8aa468b54b2952d55753575715468e37154da38dc55368e271549a389c55268c5562a468b5256e2a962a468b],
pack [0x954cab3319e5532accc67954cab3319fed979c447bd5f2a9966542a9919950aa6466542a9919950aa644ce6755cab33679e553355cab33],
pack [0x9048022211a41200888469048022211b8fd69066771fd2090624120905890482416241209058904824149cc64180222461a41214180222],
pack [0xefb77ddc6e3beddf771b8efb77ddc6e20028e19982001df6e5dbedf6e976fb7dba5dbedf6e976fb7dba70878be77ddc38e3beddbe77ddc]]; let ends := pivots (width 440) 15 baseCode; let startsPilot := (width 440) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 440 startsPilot (fun x => ([ pack [0x1c18],
pack [0x1c18],
pack [0xc18],
pack [0x0],
pack [0x1000],
pack [0x1408],
pack [0x810],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 440) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x22b8000035d15dc8051bf15c80003bfdffefffffff15c0e6d5c17b55d579b5705ed57558e025400018017c92e8000]; let hi := pack [0x1480500000000000000000000010000007ec0015f40155fb00057d00550c00000000000000000000]; Veto.mk 370 [(inflate 370 175 (lo) [ pack [0x100003fffffbfc0fc1be030200000100020],
pack [0x100001accc7bf0004000000200000000020],
pack [0x17800100003fffffffc0000000c0000006000020],
pack [0x7fffe87ffeffffc00000003f03e41f081f20f84fffdf]]),(inflate 370 175 (lo) [ pack [0x311a90a4446400000000000000000000465],
pack [0x38738016702cfdc000000039038c1c181c60e0b33e18],
pack [0x478c68698fd3ab3fffffffc64079033203c819fcc5e7],
pack [0x17800000000000000000bc02e0c5e01706000000]]),(inflate 370 42 (hi &&& lo) [ pack [0x3e7b7fbdbff],
pack [0x3ffffffffff],
pack [0x1848042400],
pack [0x0]]),(inflate 370 42 (hi &&& lo) [ pack [0x1000000000],
pack [0x3f9c9e4e4f0],
pack [0x3f383e1c1f0],
pack [0x4341a1a0f]])] (minus hi lo) [[0x24,0x0,0x24,0x1b],[0x38,0x0,0x0,0x0],[0x0,0x0,0x1b,0x24],[0x4,0x1b,0x1b,0x0],[0x3,0x0,0x24,0x0],[0x24,0x3f,0x0,0x0],[0x1b,0x3f,0x24,0x0]] [58, 61]) (Trim.mk 189 [[ pack [0x1fff3fa8ffaef7ffbdfbffffffffffffedffdffc00000000],
pack [0x31800000a800109400000000000000500840000000000],
pack [0x1fff3f88ffaef7ffadf9ffffffffffffedffdffc00000000],
pack [0x1ffce7f8fff577fef6bbfffffffffffffaff7bfc00000000],
pack [0x1ffc2788ffa477fea4b9ffffffffffffe8ff5bfc00000000]],[ pack [0x1fff3faaffae7fffbdbffffffffffffffdffdfffdffff7b7],
pack [0x31802000a800109400000000000001500840150002128],
pack [0x1fff3f8affaeffffadfdfffffffffffffdffdfffdffff5bf],
pack [0x1ffce7fdfff57ffef6bfffffffffffffeaff7bfeafffded7],
pack [0x1ffc2788ffa47ffea4bdffffffffffffe8ff5bfe8fffd497]]] (inflate 189 44 (pack [0x3d877005b80015b420000000000001700a40170002b68]) [ pack [0xfffffffffff],
pack [0xfffffffffff],
pack [0xffffbf7fffe],
pack [0xf34c78fb771],
pack [0xfffffeffffd],
pack [0x3dfadfeddbf],
pack [0xab9fbf7fffe],
pack [0x57f5cbc0017],
pack [0xfffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xae53975dbb95b4d55a9aacd566aad34bd39bb95af4e6ee56bd39bb95b32f4e6ee56bd39bb95b3db7c634bd39bb95af4e6ee56d334cbd39bb94d54bd39bb95b4ea7a75e9cddcafbea7a75e9cddcafbccd39a9e9d7a737729aea5e9cddcad8ebbbdcf5f7d4f4ebd39bb95f7d2753d3af4e6ee535d4bd39bb95b46a7a71e9cddcadb6a7a71e9cddcadb4cd19a9e9c7a737729aaa5e9cddcad8ebb9dcf5b6d4f4e3d39bb95b6d2353d38f4e6ee53554c1edbe554a68a45d32b12e99589c9518faaa85e28a4f14527d58beac5eaaa6acba6562a75ca72eaac54d52e9958a9d729cbaab15228a4514d59ab354d52e9958a9d729cbaab15376ccd635b6379ddd6dcd6dc,0x193499349aab531654c5953556a6ab3556a6ab31654d318619a7550bc9a4c9a4a54af4e6ee553ae53975dbb95b4d55b2f4e6ee553ae539756ee56d24bd39bb95bdcf5af4e6ee56f73d6eac5e64d264d26aad4bd39bb954eb94e5d76ee56d2f4e6ee553],
pack [0xfb6edb98aedb399c733ec9f64f6de669b6eaedb26dbabb6c9b6eaedb3ba6dbabb6c9b6eaedb3f724f7a69b6eaedb26dbabb6c9ba6e9b6eaedaf799b6eaedb266736d8db7576d526736d8db7576d526e99d9cdb636dd5db5ebccdb7576d9eddecf7baa4ce6db1b6eaedaa49b339b6c6dbabb6bd799b6eaedb266736d8db7576d526736d8db7576d526e99d9cdb636dd5db5ebccdb7576d9eddecf7baa4ce6db1b6eaedaa49b339b6c6dbabb6bd79f9b927ff7bcd6e4b6ceaa5b6755f934af38f39fed6dff6b6ff733fb99ce3cfb996d9d56df6ddb723ab9f765b6755b7db76dc8eae7ed6fdadf73ee7ddf765b6755b7db76dc8eae7ffff9fe7ffff3ff9ff99ff9,0x1f12bf12b38e67f76dfddb671ccfb2671ccfb27f76d9bdf7dd37de73f895f895efde6dbabb6b6fb6edb98aedb39dd7266dbabb6b6fb6edb92bb6ce769b6eaedb2f7bb26dbabb6cbdeecfb99ffc4afc4ace3999b6eaedadbedbb6e62bb6ce66dbabb6b6],
pack [0x20080200080220906218c8c64401824880208002200820008802080033220082000880208003a409e724880208002200820009324c88020800c708802080024e11004401040020e11004401040020cc93984401100410018f8440104001cc482412041c2200880208004192708802200820031f08802080024e11004401040020e11004401040020cc93984401100410018f8440104001cc482412041c2200880208004192708802200820031f093204ec65ee864c8048024024016130aa20e1148865a4432d4712a38948386389009000040100402030c7240240001004010080c2886510cc718e31cc7240240001004010080c336ee94a5b4b20cc96d096d0,0x1c129c12920c42440c910324188632241886322440c9392499251c22e094e0948d1a2008200002008020008022090622200820000200802002008824880208002412022008200090480a3897704a704a48310880208000080200800200882200820000],
pack [0xdff7fdedf7fddee19dd03681b78e7b8f7fdf7fdbdff7dff6f7fdf7fda23dff7dff6f7fdf7fda39b68438f7fdf7fdbdff7dff6e2388f7fdf7fc80ef7fdf7fdb85eeffbbfefbfedb5eeffbbfefbfedb48e117bbfeeffbeff90077bfefbfed0bb7dbeddb6bddff77fdf7fdb6e22f77fddff7dff200ef7fdf7fdb85eeffbbfefbfedb5eeffbbfefbfedb48e117bbfeeffbeff90077bfefbfed0bb7dbeddb6bddff77fdf7fdb6e22f77fddff7dff200ee1cdb51821179477fb7f3bfdbf902cb52c31ce50792283c9100cc806670c7406eff6feffbfeffbcdfce80bbfdbfbfeffbfef37f3b07960f280d01a0280bbfdbfbfeffbfef37f3a2488e7392723c88e49ee49e,0x106d506d5c33bb83f2e0fcb867740db867740db83f2e21c711c4039c836a836a8103dff7dff7fdff7fdedf7fddee19dbdff7dff7fdff7fde7dff77a4f7fdf7fdbbeddbdff7dff6efb768066441b541b570ceef7fdf7fdff7fdff7b7dff77bdff7dff7f]]; let ends := pivots (width 2837) 15 baseCode; let startsPilot := (width 2837) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2837 startsPilot (fun x => ([ pack [0x1fffff587cf8cf9ea7a9a9ea6f9febf7fffff],
pack [0x1fffff587cf8cf9ea7a9a9ea6f9febf7fffff],
pack [0x4f4735844f8c49ea7a1a9e86a89e8f72efff],
pack [0x309800000100000000000000006030011411],
pack [0x1b0b8c0038100b000408010205160b31d1826],
pack [0x1b5bcd487860cb0a028800a20517abf7d7346],
pack [0x4a4335844880494a521a9486a88e04628ef9],
pack [0x1cf67e103ce8cb9ea3a9a8ea68194080ee188],
pack [0x80000000000]][x]?).getD 0) (groupPaths 7 (width 2837) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x6ff7feffff7fffbfffbffbfefffbfeffc184285c6ff7fff8f8c900000003bfffffdff14ee0000027fff00690006000a000802e3dfeffdffe4f8c90000000173ffffcffe7c0000001ffffffeffeff7feffe21a2012348011a001a14008a0079927ff26c200074202fff8a65b868405fe004d84000001d08055ff842996f0d080b8018000001d08057f842996f0d080bfc009b08000003a100abff08532de1a10170030000003a100aff08532df8a92a025580a00501bc7bfc6f1bc6f1bc4324a1400000000115028000000008a92a54e940a00000012a6bffffff7b69261]; let hi := pack [0x8000000000000000004000000000000000000000000000030000030000000002000000001000000026006000c3c020031d14000000000000300000180000000000000000060000000001001000000001000c010244401744082d20169000d800800180203410000110a040682001cd00030477680d048a00794629000d640668387ff680d64880784429080d040039a000608eed01a091400f28c52001ac80cd070ffed01ac9100f088520202d4cda87c0620300080018040010a42809818000c0024808020180005c002461000001006000c8011900000008496d9e]; let ij := (mergePlanes (inflate 1771 779 (minus lo hi) (lookup2 779 7 130 5 [ pack [0x5b],
pack [0x0],
pack [0x40],
pack [0x3f],
pack [0x14],
pack [0x1],
pack [0x76],
pack [0x8]] [ pack [0xd],
pack [0x5],
pack [0x5],
pack [0x1a],
pack [0xb],
pack [0x1e],
pack [0xb],
pack [0x0]] [ pack [0x587fa1087fffffff6de7ac421dee97195c5c03f3b7c4beefff5f92f7317d717084233bfd25efc76dbb1bbbe4b7d7beef7cb29eddfd213c8dc35c88413c87075c4444860ae22104f21c1d711112182b880042d8840aabe79fd9640decfb47e7b8bf2],
pack [0x487fdef7ffffffffa42053bde82e96004c4c7ff23d848476c51f1223006531317bdf21e42423e5ffef9fffdbfc2907fff430884dfd5f04343d1c03bf0438fb1c01c43af8e00efc10e3ec700710ebe380fc00497beaaa1860000000000bbfd8bb500],
pack [0x7feb7b7fffffff121ffd5ec00a9006800003e0642401424128500a00600001adee04e20431c56dab1bbbc0b7fc02ef74718849f8680043d02344d000474023a20041011d1340011d008e8801040474000801ade001ffe00000000063d7c6378cd]] [ pack [0x601c601fffffd7953528884880000f],
pack [0x269b629b6782ffd38000000000000050],
pack [0x3d90481048000000000000000000001a0]])) (inflate 1771 330 (minus hi lo) [ pack [0x808003a7f3ef661ffff8ffbffffe7c23bee7ff7c0000f23ff9000003907d3f38c90047f800003a7b],
pack [0x20480c0002400908120100400400480020001000040100100120008000400010f0e4d0047f800d50811],
pack [0x1ff7f7fffdbff7fe0dfef03003c8b7fc1dc40fc1fbc0c00f22dff077103f07e000636ffb807ffffffff],
pack [0x0],
pack [0x3fffffffffd9eb180c532bb0b885eb3ad986e38b9caec2e217aceb661b8e2e60f5e7fdffff7ff7fc7bb],
pack [0x2020a140080820015200004604000100203010000801181000040080c040002a0078000000000000208],
pack [0x30b1f3f80c2e3463f388c44f473211c13bbd1c344b113d1cc84704eef470d12f0a7801b080000004648],
pack [0xf4e0c07f3d1cb9c0c773bb0b8cdee3ec442e3cbb4eec2e337b8fb110b8f2ed0f587fe4f7ffffffb9b7]])); let yx := (inflate 1771 330 (minus hi lo) [ pack [0x2ff7f7fff9b7d77bffc8e7ff7fbb11f9fffdffb6439ffdfeec47e7fff7fed90f0a7b6e7b807fffff3ff],
pack [0x3ffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffdffffffffffffffffffff],
pack [0x1008080006482884003718008044ee0600020049b460020113b81800080126d0f58491b4ff800004d80],
pack [0x800000000000000000000200000000000000000000],
pack [0x31f3e0002e34e7f3acd44f477214c53ffd1c746b513d1dc85314fff471d1bf0a7936418e33b2e83c8],
pack [0xf0e0807c3c0c8000c0109b09804401ac00261880426c26011006b0009862000e587be4f7ffff2e8804],
pack [0xf460407f191c3180c4023b038890038c000e382088ec0e22400e300038e082000037e4b0e7ffffb1b7],
pack [0x30b1f3f80c2e34e7f3bed44f4772bfc53ffd1c75f3513d1dcaff14fff471d7df1a7801b080000004648]]); Veto.mk 1771 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 662 1 215 14 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x411],
pack [0x414],
pack [0x418],
pack [0x100f],
pack [0x0],
pack [0x13b9],
pack [0x3f1c],
pack [0x3690],
pack [0x9ef],
pack [0x80]] [ pack [0x3ff5bad7c017bfe2ae03ff8abc000100001038005eff8ab617bfd2af00000000000000000002000000000001000000000000000000000200000000000000020001d6f95801fff3fefc03fff7fddbb7807fefef]] [ pack [0x3eedb0093404041fe03480c1aa09c3ed2900a4bb13624252c1a73b],
pack [0x3eedb00401c7c003c880388401c1cc524092134480090508820005],
pack [0x80040000e00200c01403cdb0c00000fc080025fd8000cf],
pack [0x124f0001000003200020000000224f0000000000000207400000]]); let marked := pack [0x1f75bad700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000]; Trim.mk 662 [caps.take 5,caps.drop 5] (inflate 662 184 (pack [0x20800000c017bfe2ac03ff8abc000000000038005eff8ab217bfd2af00000000000000000000000000000000000000000000000000000000000000000000000001d6f95801fff3fefc03fff7fddbb5807fefee]) [ pack [0xffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffffbfffc1bfffbfffffe7fc5fffd6feffff77fe0ffc07],
pack [0xff8071e031ff8071f80717d3fffffffff803c101ff0304],
pack [0xfffffffffffffbffff87d7fbffffffffffffffd5ffffff],
pack [0xaddfffffffffffffffffffbfcfffffffffffffd7ffffff],
pack [0xf336bfffffb336be336fff7e0036d6c231b7763f9ffedf],
pack [0x5fffffffffdffffffffff87d35adaded2d6eee7e712db9],
pack [0xfddbbffdffbddbbfddbfffffffffffffffffffffffffff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 662 22 (marked) [ pack [0xa050],
pack [0x1],
pack [0x3f5faf],
pack [0xa050]]),(inflate 662 22 (marked) [ pack [0x3fffff],
pack [0x3fffff],
pack [0x0],
pack [0x0]])] (inflate 662 22 (marked) [ pack [0x191f81],
pack [0x191f81],
pack [0x1],
pack [0x0],
pack [0xa050],
pack [0x3ffffe],
pack [0x0],
pack [0x0],
pack [0x26e07e],
pack [0x26402e]]))),
(let baseCode := [ pack [0xaea55b458b2b58a34a2c6b1468b146b1a2ea70b0b4d293a69a5294e9c4892135335270baa4baab2eaacb5aa169a9534d2135335276aa50b10895a84849019942d2a950bab6a7552b52a56d4e16b4a4e9a6dda12daaa7aa542d352a688a5b554e954a162112a56a12135a726989eae9caa94f4ceae552246b1a2d45558d16ad1451a886516358a3458a358d16eab16b1a2d4555ac5b8b48b6a6aeab2c42510c8b08116d4d5c8a44a05537ab6a9a1a62b54d0d3158a25685d565d54ac5d565d4ad91cc949752aabaa8de4d15d5b10944322c512baa958b4ac62c32316d35957adc9728b14565884a2191697568e4d15d5b18b432316445d54ac5a5693222ac8896,0x6244a76d162cad628d28b1ac51a2c51ac68bd6d4e1558d16da6b2aaa22baa22b52036aaea565acac4894e406d6aae068a95313d5d31034cad29d6baa54aaeb8912858d169c2ead62eab2c512b56aae345b50b1a2d3aa451c4891c4912a52a162895a850b5208ad42daad50b5ad5b458b2b58a34a2c6b1468b146b1a2ea755aea55b458b2b58a34a2c6b1468b146b1a2ea70b0b5d29baebad6b5ebc4896175335370bae4baeb2ebacb5aa16ba9d75d6175335376aa70b11895a8585901b942d2a950bab6a7552b52a56d4e16b4a6ebaedde16daab7aa542d753ae88adb556e954e162312a56a16175ac2daad50b5ad5b458b2b58a34a2c6b1468b146b1a2ea755,0x6b1469458d628d1628d6345d4ed16ea4baacb656a76a76e956d4e96b445688ad5575ab23a75d4aea56d4a9d29d5b53aae4ec6b4973bc4894e28d28a785052bd556ec5944ae5944ae5d55a561414ac282954b6d162cad628d28b1ac51a2c51ac68ba9db53ad6da2c595ac51a516358a3458a358d1753b68b1656b1469458d628d1628d6345d4eda9db53eab24ee72763585052bd5bcb0a0a55aa95adb458b2b58a34a2c6b1468b146b1a2ea74aaa955556284adb458b2b58a34a2c6b1468b146b1a2ea7445688ad55575d52035b458b2b58a34a2c6b1468b146b1a2ea768b755975595115954456b5ab68b1656b1469458d628d1628d6345d4f555a2dd4aca965,0x16a74a74a74ad4e942b53e453115154a72b81a2a5a94e97212ca645aa95a9f516a9a62d8a2546dc9d8d692e77208a9911a494faab5cbaaadd8baab5cb8d17a3478d1585052b0a0a55b458b2b58a34a2c6b1468b146b1a2ea76d4ebadb458b2b58a34a2c6b1468b146b1a2ea76d162cad628d28b1ac51a2c51ac68ba9db53b6a79d4d614a6c2829585052ba9aea6b49556ac8eed55b56cfd6e85d550bab52d115a22b555d6da2c595ac51a516358a3458a358d17ac8eb68b165],
pack [0xefb4caccad23caaa766579554f9554f5336257979c5e92e38e739cb8d6ef2f35bbd257beb57eb29faca7deaf38e971cf2f35bbd257ba57bf6d73ebcbc9559f5e56ab579eae25dd5bb5cb5c4af397a4b8e2b92f2b8a25ead5e71d2e2bde57144ab74af7edae6b7af2f3de6639f8fabdffef79bafab4f3e7fa088c7ddd04468b3160e295b32bcaaa7caaa7a99afbeafa088c7dddef7bef7d7383dfb29d7bd52bd7792ce707bfde6b949c97eeebde0a5a75ef052d3fb5cfabf6539c63abf653f69caac5452fda7bbee65fc4d3f775ef54af5fdae738c757ddd5b4aeaaeb2d2f76b9772ab15153af7aa57afbfddffc4d3f7756d0aeaafdeb9c63abeefb7ef5efbd77,0x6b77a52b32b48f2aa9d995e5553e5553d4cd95c4ab75a9dad65a5eeaf79eaf79d2ab3aefb4fde4ed6ef4a556f3aef56d34f3f1f57bf6dbae5e97393a74eeb9addebd044615efb9d5fb29fdae7f3ae4111bd7a088c2ae571d4f95d4f53b53af7ed73ebd7bd8952f5e5eaf579def4accad23caaa766579554f9554f533625ddefb4caccad23caaa766579554f9554f5336257979c5e92e38e739cb8d6ef2f35bbd257beb57eb29faca7deaf38e971cf2f35bbd257ba57bf6d73ebcbc9559f5e56ab579eae25dd5bb5cb5c4af397a4b8e2b92f2b8a25ead5e71d2e2bde57144ab74af7edae6b7af2f3de5e5eaf579def4accad23caaa766579554f9554f533625dd,0x79554eccaf2aa9f2aa9ea66c4addefb57eca7fd3857a55cad5c4af795ef2bde7775ce95585df69fb4ff5615e975712eefc6727786d5d6ef4eaa9ecd5bd49e59c72bab9c62539c6253edbc6ef5279dea4f3792b32b48f2aa9d995e5553e5553d4cd895712e725665691e5553b32bcaaa7caaa7a99b1295995a479554eccaf2aa9f2aa9ea66c4ab895712fb29a4ffe3393bd49e5f69677a93cdeab5e4accad23caaa766579554f9554f5336257aeaf5d777edde4accad23caaa766579554f9554f5336255ef2bde77775ced2ab4accad23caaa766579554f9554f5336256ef7d94fd94d7bc9d5ef3bde95995a479554eccaf2aa9f2aa9ea66c4bdd5bbdf69faf27,0x13857a57a51a70af5e9c2fef1ad3fd7a53bd5b4d3ef4af7bdeeb5ebfa34e1644623355ffb5cffff8ce4ef0dab8d560c553d1abbae4a738e5757bae4a7a9db2a75a99bbd49e77a93ccaccad23caaa766579554f9554f5336255c4bae4accad23caaa766579554f9554f5336252b32b48f2aa9d995e5553e5553d4cd895712ae25ff64ef53ddea4f3bd49e7ec9fb27dbdd7a556ac71ac6ab95cbdf7b7beede57bcaf79ddd725665691e5553b32bcaaa7caaa7a99b255695995a4],
pack [0x8a344622549525148112a4a2924a292a44149a1a11612c8a28c63122ab12746ed5a59a28f428f20a3c8369342292c51c746ed5a59a24ba2438318d1d1d893c6861309a18c14911820181829342184b228b00747051598c26845258bdace0a2b304974487063063474718c0e323a3fb58cbdd19a3f4468d62ac4a51115624988aaa9528089525149251495220a38062ac4a51118c9292582a4b8a320aa49a5182a244549715ac418924928e5dacac8a2ed656451220c42146411072014641468ac49666051a2228e24b0451472a92694609106220e40218a8414740504e04403032b125998154934a304351cab0451472a109474040c11072010c432060881832,0x558949188952549452044a928a4928a4a910182930495220a09c088f6b18f6b11b12248a3471868ab1293624c248a24920464747f6437198612421234688215624d15625268a3100a320910634248558931a2ac4a4992aaa904aa92a4c1a34488318d1a315220c6869349a118c4622549525148112a4a2924a292a44149118a344622549525148112a4a2924a292a44149a1a11612c8a28c63122ab12746ed5a59a28f428f20a3c8369342292c51c746ed5a59a24ba2438318d1d1d893c6861309a18c14911820181829342184b228b00747051598c26845258bdace0a2b304974487063063474718e869349a118c4622549525148112a4a2924a292a4414911,0xa4a29022549452494525488293624a3428c8371a49a4980c18293061ed63dac444108d89491468a346c612612460a488b02122e2a512b12954527109519261106820151744151744100308546498a8c931e1188952549452044a928a4928a4a9105260a48423112a4a928a4089525149251495220a48c44a92a4a2902254945249452548829305260a4a32084758109151926146102a324c6930984622549525148112a4a2924a292a44149849309244488c84622549525148112a4a2924a292a44149ed63dac44441081b124622549525148112a4a2924a292a44149b12519051907b58d1ed623188c44a92a4a29022549452494525488293126c49468e3c34,0x1a4984984983493468d24ad6105151849a2892481b09344524908c1a30692462432280d220c56d604245c54a256252a8a4e21220c88220d040220c882522014995221519262a324c4622549525148112a4a2924a292a441498292084622549525148112a4a2924a292a44149188952549452044a928a4928a4a9105260a4c149d4645464ca8c9315192628c8a3221911a36249aaac2b32180d1471a28e787b58f6b1110423112a4a928a408952514925149522036248c44a92],
pack [0x80b7dfffbfeffffefffdffffdffffdfffbefc3c30f9b786184210e1fddc383b6636fc200ba00de8037a71b8619b4308383b6636fc26dc2847cd0e0e0eee1070f9bcdc30f3ef11e2c67de7df863e6de187cdb83cfbef0f370c3368763079f7dfc4db8508f9bc438382107821c08001230422e4800b430643f7736111fbb8f7ffdf7fff7ffeffffeffffefffc807f43f77361110ae25c27ac6c680debd70ffe7ac3fb58d8d230be6ffb6a015630f7f5ab187bfad41f341d01bd619dfd01bd016b771bbbf405a22019a81bad00af5c3ff9ea0f9ac33bfa06bf79f9ff5c73f458cf8addc6eefd7ae1ffcf40402c81bad00afdedf9ff513d619dfd0340a89e8a278a,0x7eee6ff7ffeffbffffbfff7ffff7ffff7ffede7dfc4dffbcb8e7e88d8c30d8c31ddc66880b410f0fddcdfbb886689b86df43810002848e48f9bc63c38708e3fbb8e1fbb9bf080efe80dea0f9a4668feee21c3f7737f7fdf7fdff7fdff79c38507cd0e1c21ffbc870f1b8dc31087dfffbfeffffefffdffffdffffdfffbef11080b7dfffbfeffffefffdffffdffffdfffbefc3c30f9b786184210e1fddc383b6636fc200ba00de8037a71b8619b4308383b6636fc26dc2847cd0e0e0eee1070f9bcdc30f3ef11e2c67de7df863e6de187cdb83cfbef0f370c3368763079f7dfc4db8508f9bc4383821070f1b8dc31087dfffbfeffffefffdffffdffffdfffbef11,0xdffffdfffbffffbffffbfff7dfbb880ba037a41c6fc6fe6f1e7dfc43b187630c44718eee6f101680b4879bf9bc79f78881deda83dab7ddcdbfff9fef60ff9b619fdfd619fbd619fbd71cff583fe6b07fcd83f7ffeffbffffbfff7ffff7ffff7ffefbf9f78c7efffdff7ffff7ffeffffeffffefffdf7fbfff7fdffffdfffbffffbffffbfff7dfcfbf9f780de7b440ef6d60ff9b01efac1ff371bcd0fdfffbfeffffefffdffffdffffdfffbefe69bcd34450728fdfffbfeffffefffdffffdffffdfffbefb187630c44471f1ddc7dfffbfeffffefffdffffdffffdfffbefddc406f406f6c61e1b186210fbfff7fdffffdfffbffffbffffbfff7de13777101683078,0x1c6fe6fe6fe38df870e379186fad91e6fc26e1b7d3cdf85eb87ff3d23c71bdbb8dddfe941f364903bdb507b56fbb9b7fff3fdec33f7ac33fbfac33f7affbdbfeefffd60ff9ac1ff37dfffbfeffffefffdffffdffffdfffbefe7de38fdfffbfeffffefffdffffdffffdfffbeff7ffeffbffffbfff7ffff7ffff7ffefbf9f7f3ef101b583f2b07fcd60ff9a03680da0511c3bb8f7df77ddcde6e100dc20160ec61d8c3111c7efffdff7ffff7ffeffffeffffefffdbbb8fbfff7f]]; let ends := pivots (width 7621) 15 baseCode; let startsPilot := (width 7621) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7621 startsPilot (fun x => ([ pack [0x3ffffffffee7ffefff5ffffffffffb9ffdfeffbfeff7ffffffffffffbfffdef7f7fbdfbfffffeffd59807fffeffef6427fbfefffff7fffffffffffff],
pack [0x3ffffffffee7bfefff5ffffffffbdb9f5dfeffbfeff7ffffffeeafdebd6cc03ffff7ff7b213fdff7ffbdefeff7bf7fffffdffaffff7fffffffffffff],
pack [0x26438fcc78e68fea8f5efe7fffc3c39c5dfa3fbaef27f5f6fd07cb46a4edde03e1f0cc937f45c1ccdbbc07c3e19926fe8b8399eb3777f28ffd3fb3ff],
pack [0x191c70308e86720800003c010f8c7218a9e401000417c06130f834b91b5218fc1a0f2767bfbf7dfb2431f8341e4ecf7f7efbf600c808081000cd499a],
pack [0x19bc707e8e01fe65305b0187e02c7003b1e4c1258f91cf79323834b91f9f1edc1f3fbfecdea83e7fbe3db83e7f7fd9bd507cff17c809cd78e6cd4d9a],
pack [0x19bf707f5621fec5f51747adf4bdb987e402dabde3d01bbddafb75eb1f93c6fdbeedf3fcc0fab637e78dfb7ddbe7f981f56c6f97e829ddf5a7c0de9a],
pack [0x26408fc570e6018acf0ee87801538b9c18ba3e1a856560422507cb54a02c0003e5f29c03214549c0180007cbe53806428a93806b377632eebd37b065],
pack [0x26e38f8ba641fd277a4993d6fa77b987e41efe9f68e23f9ec85fdfefbff3deefeacd63fcdedab63fe7bddfd59ac7f9bdb56c7f80d756270b5a322665],
pack [0x108802706101800f050078002240034400250060800008028482020000c00241004008000000000180048200801000000000140e4e00171a720c64],
pack [0x804300000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000400000100000002001]][x]?).getD 0) (groupPaths 8 (width 7621) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x4373e700006ffffff8600e2015f92ddfdf98f3fc03eee2016c057d7d7ba61b9c0063cf086ffad021b9dc0037fe00712d7463cff00ff8084d80afafb1bdd973800c79db0911100000000000037e8438c060000000000000000000086e7ce0000dffffff0c01c402bf25bbfbf31e7f807ddc402d80afafaf74c373800c79e10dff5a04373b8006ffc00e25ae8c79fe01ff0109b015f5f637bb2404619508091e95b098210177c8034a240000000000b821017782002527f7ee2073bae368525f20560000940018628000283a3bf26ffbfff7e9b0a0373c9b001bf003000c6e0effbfff91031174a53a12832832f26d206b5a825f7e080005b8b0ad7bfff82d400,0x467600c01200ffe004e202604a23386ff20fd5fa837ffffefffdffffeffff7fffbfffdffffbfffdffe02479830820000000000000000013604d11239822100000000000000004d12000000000000005813405be1efff7ffff7ff7fff2994c1201e400000000000f94cca6425005ebaa857a80000000000000002bd8024019e3ed40eeaf50000000000378c01c2b0010200bb091220000000000005ab46026f00828016c9b01000000000000285b5b980a56a4c0001005003a6020a005b8007402739eb9bfc001bffbbbff0c03a70dfafdfbfe0fe43ba706c3184300000000efafdeed58139c0063ced848888000000000001bf421c6030000000000000000000,0x94a94994b81297030a4c409761497080d8ea4a81a40d6b5c2052665065e35dfeeffefffbe40dfffffbffdfffefffefff1ee0ffffffffeffff7ff85e60c208000000000000000014b852c442e6088400000000000000052c4800000000000000e14b00fdffefffdffff7ffeffdfff0000400008000000c25c2500c01200ffe06302a29800000000000000028024510000000000019c6026efe04c095014]; let hi := pack [0xb48000ff3f900000030670902a02d22020030001fc001902939a8082801940001e0c00019001205e40239fc800cf8012880c0007f00201b20310104e40020063c1802040c80020003000000c8178003e9c1000e000007e0000001690001fe7f200000060ce1205405a44040060003f800320527350105003280003c180003200240bc80473f90019f00251018000fe00403640620209c8004bff9bffd7b6e96a4f04da3000331434d0c059c5a40a04da30006dbfc0180000008804080700a04ca1b7ae29c0079923801745040d9000000016474bc8c224e7e009e8c61311e10000002e30e68a08c46d78460c0480009004708001357800434c52800003020ff,0x89cf060420000a010de09c148040900d702804000000010000000010000800000000000000000001ad80078f10403800001f800000068819222c0079c230300001e0000001a281b0410006000003206c82a41e10000000000080008603081b0008001800000604322180509600051700003800001f80000005020c0840404022a0040020006000000072de29418414210040c8042000300000085439689057081001244d82d4000d9280000a400252009590610a108484089c20c0047e981fdbc7ffe003f9e4000400060cc108200020400f0120050893460801843600100102000a0e0031e0c01020640010001800000640bc001f4e08007000003f000000,0x402008044000bb689c00087e2700100400100083810080001008200110000000180000000400200010001000610d00000000000000006001e3d2100e000007f8000000a402908b001e758c0c00007e00000029206e104001c00000d00a40d020000000000000000000006fdf8fe9f30003b710a10aaf060420001888fd4c64300084fc43108dfd2f03242100038000002396d9100c13828deb]; let ij := (mergePlanes (inflate 5352 2094 (minus lo hi) (lookup2 2094 7 516 9 [ pack [0x21],
pack [0x5e],
pack [0x0],
pack [0x7f],
pack [0x64],
pack [0x2],
pack [0x70],
pack [0xd]] [ pack [0x1b2],
pack [0x18],
pack [0x110],
pack [0xef],
pack [0x1f],
pack [0x6e],
pack [0x19f],
pack [0x0]] [ pack [0x24fffff1f0003f7fffcff3bba7f7c23e4816de7db6fa1fcf903638be28ad3f0ffffe3fdffaafebff8df1456904809f78ffdffc204be0337f0f9f7ffdfbfffeffffffffffffe7ff1b76f960580c9fffffbffb15a7f0ffff8feffe2fffcffef1037ff7febfffffff3ffffffff8effff03b847dcdabd0fe74f3fbd5e7bfffc8013e198ad80c7f221985b0037dda9b20904581e1fac6203f8334d80e3cc34214d306ffb4b9049605bfa18819581a109a60dfeed7904822c0f0fd63101fc19a6c071e61a10a69837fda5c824b02dfd0c40cac0d084d306ff76b7f80c739000e77fd47fffffffd80416a9fffffc40070008ff9d50003e700000003368123f9140003e8,0x3fffdfffdbfc],
pack [0x5fcc9760331eaafffcff3c6d8183ff6d8360425b6fffc71f67ff028200d311ffff27f9ffdcf9c8e0141006904809fe73870f0ff9d3ef387f4e1c3c63d3ffb0c6fc34cbfbde7ff08129360d80c9bbdeee91e01a712fffc8fcffe37ffcffef40dcd9ffe3ffffe212db6e845bb256ddca1a8fffdc7e7ffffff8be3efa55d001b6006dc0f2c7b227acd8381f737b8a0528da3020840007000dc0fbe3cc142157303f66dc502b68fe080000e020a10ae607ef9be502946d18104200038006e07df1e60a10ab981fb36e2815b47f040000701050857303f7cdf80fb28c2bf518ffd44c9b80000798e157ff57b907783f730062ab63c18ffff331cc97ecc06ebb63c17,0x3fffffc004fc],
pack [0xdffcc97fffffeaafffcff30718003cff6fdfff7ffef89c113ff4f038200d20fbefe1efbbf810000001c1006904809f87397ff3a03be7ff3f0f85fffdfbfff80c2f415eb7ffe7ff1ffffc9f249c9ffffe000001a60f7ff877dff9c7ffcffefaf00597ff7ffffe31fffff97ffcbffff3e5d37dcf93c8fe74ff8fc9f7e55dc82c9e0032c3f380228c318c40000044201531801fc206204f8000c3f1c300421603000002010086005c2188015802108060000000100a98c00fe1031027c00061f8e180210b01800001008043002e10c400ac0108403000000080051e7e63fcf7feb800000ffa4630c03fffffeb880f084000805bdfe0e067cce000001020f05bdfe0,0x3fffffcfa4ff]] [ pack [0x3fffffffdd2808f8f6d3f048004000081ffffffffffdd771f1089211091122102040fb91240000000000a8e69739d9ff367ff7e7fe40000000000003d688],
pack [0x7f907041fff822d7a9f80937f0ba52d2a5167fd0cf020002388000376dc2c0005f39f2e5046edb537fc63ffe00000000901e1407f0003e40000000000003d688],
pack [0x7ffff8000000000000000000000000000007fe00e0edfffac36ee80c60d1affffff0000318001571968c62600c98008180180000000000003d688],
pack [0x2977]])) (inflate 5352 1272 (minus hi lo) (lookup2 1272 15 255 20 [ pack [0x1ca7],
pack [0x27e1],
pack [0x1ebe],
pack [0x0],
pack [0x828],
pack [0x3d5],
pack [0x410a],
pack [0x3ef5]] [ pack [0x71c99],
pack [0x67fd0],
pack [0x221fe],
pack [0x80000],
pack [0xe662c],
pack [0xdc1a8],
pack [0xfd039],
pack [0x2e46]] [ pack [0x5801f6aaf8aa427a4027fe7ba87f643ffaff07bf7bed7807cf62784fa16c767dfef9ff07f77d33339a1003ff35d0fd81fffbf583ff6400081a059fc45a32caf6c321ffdc47fcedf5975fff877f36083f35ab0e0e84016ff7e06fef3ebd3c6fbdffff9ffbfbfe7ad587074200b6fb1016f7985a8a37defff8ceddc5d93ffefb737f5df88261961f1bbe8f40000200001ff6848efb3001c021aefeefbea97d7f],
pack [0xdbc7e006784ade1e5fe6be1cb19a36abfbfc29ffffed7b4cd7a798fa32295253ffffbf02f7bc33b3851fe03f0a63005437fa944823631f85b8109fd8808048f0a331fbbc007d00f0aff748fcb4e877ce4ae8200147f097a9dfc2674f8a6c0fbdfd7ffff977fe9d741000a3f84bd4efe133a7c53607defebffffcbbff4c1de7f3fedfe73473d6fcf9900b400842c399e7e4c966fb7f195edb6ffecbbea64c6f],
pack [0x7bc7e9527db5221bee3e9418c81a2c692e7c41a752ac6b44c462184a0034d64038a07d00f943306302f71c8a041008a28c8dfca5fec0fc71a04d909a8e42c8dddfafd79c207692dacffdfd7c1f2077ce85399400bb8e4ef7cf4e23beb93c0dd6effe8edffddf1a9cca005dc7277be7a711df5c9e06eb77ff476ffeef8ffffff3ffdfc00081b61819900bc06020c7d9e8340007f34f7ea105100ecbb950eee3],
pack [0xfc19f6affc79f1983000941b706222092f74418710acec80cb0060022028101238280d02fd83fcaf6418000a09e0c01004899c0023da0006420000a3000001d80000101c23772dd59cfdfd041f21883f8af8003104009efbd0d273dfca6c6fd6effe8edff9df1d7c001882004f7de86939efe53637eb77ff476ffcef8c1d87e0aef7c0006000181a3e9740000138260fa48007fb8081e1003ef137b9f15df7]] [ pack [0x4f08c1a06d10790ffffe12007dcac0443dff8cb8105edeffffb14ac818040003],
pack [0x7ef8000412e00601297ffffc066c00c07f00001092e3bf80097b4ac9e39c7b8f],
pack [0x21f7ffbe7d1ff9c800800c0c06e000045800000012026c0008394aec1c63980c],
pack [0x5f080041828000f0008202001bb44004400500080326600288ad00001fef8470],
pack [0x18000400280400100200400800000000003]]))); let yx := (inflate 5352 1272 (minus hi lo) (lookup2 1272 7 179 16 [ pack [0x53],
pack [0x7f],
pack [0x2c],
pack [0x0],
pack [0x48],
pack [0x35],
pack [0x12],
pack [0x4d]] [ pack [0x2de1],
pack [0x167f],
pack [0x55],
pack [0xfb8a],
pack [0xdb39],
pack [0x2a70],
pack [0x5b30],
pack [0xa4cf]] [ pack [0xf266162e8ec00e0641e6018787f895a00008b860c612003c3cbffff85e834bd0018630f8c00200000100e002c38fc24c00089e5823c1038007b2f0c2218d7c08205003a3bb422414b100007c90e879fd40b461c0407000000f0043808087ffc44000608c0012805a30e020380000078021c04043ffe220003046000943e4000c0118077d3fd9e0ee7ded3f97dcc7d9effd7b76fc4f7abfdf5ffeec4077ff74],
pack [0xfa67c9d60c3bfe0030000000780002000d08f860c624000c23e607f87e0c0fc2018e7002fcc300b00018000200700010083b1c00afc000001503ffc2020df80d8fa7c79020439b1bc208fdfc3f0071cec0b801c0040008720f00079000879fc643a0608f8813905c00e002000439078003c80043cfe321d03047c409cbe46013511800657609e00e7f834108d8c7d9e865f926f44f7bffc630000001f0cef8],
pack [0xf18009d60fe780018e180180060089400808b860c61203700018000000928002000000f8f003007000e71c02c00c022a003f1e3423c0fc71b0e80fdaa54004099fefc003b8421b1bc30000843000060e40b4d0003b8e00000000078000079fc44000008c0412905a68001dc70000000003c00003cfe22000004602094be4601f5118000dbfafe00fffe1beffacc7d9e86c0216f44f7ea1051000004070ee78]] [ pack [0x318007fffffdfc3ffefe1fff028000180880100191089],
pack [0x7ff4805fd66fd5eb37eaf5ffc8040100000c0006f10],
pack [0x4e000081a01424008212004101c804197ffe1c7ff7f99],
pack [0x7f800e23e2c00000000000007dc000200000038000006]])); Veto.mk 5352 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1ffd1,0x6780,0x1ffd1,0x2e],[0x7f,0x7f,0x7f,0x1ff80],[0x19850,0x67af,0x0,0x1ffff],[0x1c900,0x18800,0x1ffbf,0x40],[0x36ae,0x1000,0x1ffee,0x11],[0x1efef,0x1d950,0x0,0x36bf],[0x77bf,0x1beff,0x0,0x1c940]] [6, 24, 28, 62]) (let caps := (lookup2 1969 3 476 22 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x2da024],
pack [0x398015],
pack [0x9a009],
pack [0x36213f],
pack [0x0],
pack [0x3372e9],
pack [0x2b4618],
pack [0xb7081],
pack [0x343ff9],
pack [0x1000]] [ pack [0x1ffffffffdfdff3ffffffffffffefeffffc0000000220801effff0110811cc6007ffc000290801efff8f0823bbb8f8ff8100013a601ffc00018c8008ddbf71f1f87bbffbffefffe00000010441003dffff808840e398c00fffc000548400f7fb5ff80042a42086dfffff00001090421011e3e3f9f800018c8009f1ef19fff00004c640066b7e0ff8663718cdfb1ff1ef1f1d6f82bd708708ffc291300056d1fff80002632003ffffc82000020882006ae1c1adc206f6af7ab39ad77a0b68fffc0001319001ffffe41000010441003570e0d6e1037b57bd59cd6bbd05ae28f0006a01b88fffffffffdfff7ffeffdffbffbffffffefffff],
pack [0x1ffffffffdffff7ffffffffffffe7cf0001aaa4940224a2010000a95291bdfecc00000047d5e6407be100a271102424055dc613a6000000103eee220003c048482201f69f7c0000d5524a104494402a00054a948f7bfd9800000047eaf3207b0a0000047f579919e6800b4c618904231100109d0000207eee22080884c00002207f771122041200266779ffff29f8088408c084039081201002bdd3ca8600800001103fbb88800003fbcd30698a6000400001c00b4090f0403c49782000400000881fddc4400001fde69834c53000200000e005a04878201e24bc10681c00008fb11000e7ffdf91f43ef0fbedac3b9ff0fffff761f7ae]] [ pack [0xffffffffffdfefff1fd7ff8fe6e45e42a205022488089234e90d45d60bec29aa4a95008a489853e810053e81000a280065350280a1a400880250404],
pack [0xd9b37ddf7b1b2dbb10ff76887c0021bd40080ddb0000000816f280280a1036a58d6bf80648272c110082c1100854000763f0381c0230887007f20ea],
pack [0x10f780087bfff800001f030000601bec0000003000a0320e00801000ec8000000000000000000100381d7f7f1efd70bc0018ef4e],
pack [0x60c000000c0c0410fa80187d8000000000030000600400000000000000320400001000c8000000000000000000000bc60e80c0c002090307e510a0],
pack [0x1000000802000000000000000000010000000000000000000000000000000000000000000000204086000000000000008020000]]); let marked := pack [0x1002001dea000ef48000000000000000000000000000000000000000000000000000700000002110000000000000000000000000000000038000000201e600000000000000000000000a000000000000000000000000000000700000000000000009e6800000000000000000000c0000000000000800808000000000000022040000000000000e21d8008000c08003800020000000000004000000000000000000000000000000000000000000c0000000e000380870200000000000000000000000000000000000000000006000000070001c0438100800000000001000c1c0030110000000408000819001c000000082]; Trim.mk 1969 [caps.take 5,caps.drop 5] (inflate 1969 1176 (pack [0x4081044124220c40a21511110b77df0003ffffffffdfffe10000fffffeeb3bff8003fffdefffe10be70f7fd444707007efffee5dfe003fffef3fff722448e0e0784410df7d0001fffffffffbfffc200007fffff5d677ff0003fffef7fff08b4a007ffff7bfff9200000fffffffffdfffe1c1c1607fffef3fff60e10e6000fffff79fff99481f007bbcdef3214e20e10e0e2907d438f78f7003dfecfffa92e0007ffffbcfffc00003fffffffff7fff951e3e523df90951854c652885f4970003ffffde7ffe00001fffffffffbfffca8f1f291efc84a8c2a6329442fa51d70fffb7fe477263fdc90e63ee8fbbd2e3b5e64fe3ff771f72c]) [ pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x66ffe13ffffffffffeff7fffffffe926effffc34776e0ff03fffffffddbffffe14777f7f0dfe7fffffff7dfeffffffffc926effffc1a3bb5bfffc0d1ddfffffffbeff7fffd7fff828eeffcffff814777fffff18a7ff8ff2ffffffffffefbfffe051ddfffffff7dfeffffffff9f7f7fcfbfffe051ddfffffff7dfeffffffff9f7f7fcfffffc4eff1fff7bfffff7ffeffffc7bf8],
pack [0x9bb01ff001ffefbd7ffbd54fea949fd911f6c7fb8881ff0f3dbfd4e4fed7f6f3fbccbe6df1011fff7debfff7aa9fd5293fd911f6c7fdc4437edd7fee223ffefbcfffef32b5fdbcff7997f7fbbcffbccbe0f6dfb503efe0d867ef03c1116feef3fef32ffffffbffffee847afc61009836feef3fef32ffffffbffffee847afc6100983bdfdb7b99ef007fffffffe00072003e000],
pack [0x9bb09fffffffffff7ffffd5fdff59fffd1fee7eff8bffffffc9fffe4fff5fef3fffcafc0ffdf7ffffffffffffffffffffffffffff7f7ff5ffffdffbfef7ffffbdffffff7b1fffeffffd5f3fffffffffeffffff7fff87fffffffff3fd4fefffffffffffffffffffffffcf7ef97efff7fefffffffffffffffffffffffcf7ef97efff7fbfffb7ff9ff027fffffffffffff023ffff],
pack [0x9b80ffffffffffffffffffffffffffffffffffefffffffffef9fffffffffffffffffe7b8ffffffffffffff7fbffefdfffefdffffffe7dffffffeffbffffffffffffffffff3fffffffffd33fffffffffeffffff7ffc47bfffffffffffefefffffffffffffffffffffffeffefffeff77fefffffffffffffffffffffffeffefffeff77fffffffffefe03ffbfffffffff8303fffff],
pack [0x66ffe02efe0038e39c6e3ba54ef7fdf7fe093834776feffbb36abbdfddfe091c1477797fbcf6e001c71c38dc774a9defddf7fe09381a3bb6412380d1ddc0071c70e371dd6f8247028eeecf04470147779d00218a7bfbffe78885bdfefe9c111c051dd001c71c38dc777f8587b35eabf9c111c051dd001c71c38dc777f8587b35eabfc3c2484effdffc480000f4d3e7dffe7fff],
pack [0x647fe1ffffffffffffffffffffffffffffffffffffffffffdcfffffffffdffffffffffc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeffffffffff3fffffffffff7ffffffffc7f1fffffffffffff7ffffffffffffffffffffffffffffefffffff7ffffffffffffffffffffffffffffefffffffe23ffffff1dff807b3db0bb7fffffd8eef],
pack [0xfffffffdff2a9556ead56efab56b6926efffff7efffffabbfff555efffffffffffffffffffdf7954aab755aaddf56ad6c926effffdbf7ffdbffeedfbfffffefbdfdeef77fdfffffffffffdffffffffffffffffffffffffefff7adeaffff7fffffffff954aab755aaddffff7fffffffff7fffffffff954aab755aaddffff7ffffffff7ffffffffffdffffffffffffffffffffff],
pack [0xff6c183befffefbdf7bbddf56ad6f6dddfffdfdfbbfff5ffffeaab1b016bff6f6dbbdfffffbfffff7defef77bbead5adf6dddfffdfefddfffffdff7eefd2c965bb2d96efffffdbedb77bfffddbb6dbbdefb6d2b5dbffeffbfff5355ffffff76edb6ef4b2596ecb65bbfbffffffffffffff76edb6ef4b2596ecb65bbfbfffffffffff7fffded77fffff86ff7fdffefffbeffbff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1969 123 (marked) [ pack [0x63101007c7df8400a00400040],
pack [0x400fff9cefd2d47bf243f71fb9c77a3],
pack [0x3ff0079ce1d52c7bd23bff5ffa3881c],
pack [0x631e2ad3842d8400a004000c0]]),(inflate 1969 123 (marked) [ pack [0x3ff007fcefc7fabbe03fff7ffa388dc],
pack [0x7ffffffffffffffc3ffffffffffffff],
pack [0x400ff8031000000004c0000001c77e3],
pack [0x380547db0000800400000]])] (inflate 1969 123 (marked) [ pack [0x7fffff9ce1c00038002bff5ffbff73f],
pack [0x7fffff9ce1c00038002bff5ffbff73f],
pack [0x79ce1c000380003f71fb800000],
pack [0x0],
pack [0xe02d000200000000000000],
pack [0x3ff0004100380547db00008006388dc],
pack [0x2808404000000],
pack [0x400ff822102803840dc400a005c7723],
pack [0x631e17ffc7ff9400a004008c0],
pack [0xe3ffc40325000000000880],
pack [0x6310052a83c4d400200000040]]))),
(let baseCode := [ pack [0x5329ee5a1e3adb5673f1a46f12bcaad18916aae54b1517b9558ea6589d8d3ae3b5ab34d760a4ed47ab45a967b9687babd31d7565a5afb30d650af6149c62ab154c56088beb42d59db13ab4bed2254487db4b12a8e8d9a15f6cb0aa3a3650af46ca15ed89d5a5f6912a243eda58954746cd0afb658551d1b2857610edb322b32cd843b092070e4db6659db13ab4bf1b48c626e53aab9654b2fae98b153a5ad58bee314e96d8bb087388a2a74a445ee54a3eba2233ad0b610eca50fb902b34f745b73c6a37895e5568c48b5572a58a8bdcaac7532c4ec69d71dad59a6bb533bd52cf6c446685dd323352e711454e9488bce314e9488bb176ab7ae9ab5ab6c5d9a9,0x16d2090edd9be50d9d86bdb228e59282215b4c46a596c8910441b6aa98865165b49090ec7dfcf47be37d8b62de4587b6451d696de4587c795298f6ecdf286cec35d8b6c536e8b3b62d8b79163df45cfdfcf47be37df5173b616ddd09c7431115a848ad6d2131cb5a5b4b6929bb766f9436761af6c8a398c414828ca285020a16b6c2ad509196b69098e5b0b616d990986b49090f61252a2277774d4d89154468c46d4dcca71a4644489231ef947b8bf1a44270a2971c3729d558aa597be51ee37df28f717d8cdb10c512ad3144b2a5d3929caad8ca2ab545191c68ab9c4511488b81821d843bb3662221043df28f71bf1a44270a2971c3729d558aa597b51c39,0xb8eaed7d35b5db5a5b4b6929bb766f9436761af6d9e7b8c415828ca295220a57b6e2ed71d5b6be9adaedb8b716db92d97b592d2f65356e267b766f9436761af690486d9147616d10481dbb37ca1b3b0d7bf3acef17f5cd0b01a9a093d7392a16a724ee1bb29a3cad5632b2cbed22121ea446ea5ca576fa2e7dd183516d2db228f72376d5839a376ecdf286cec35eda61a96c81c8e61f7abdcb7177c5b7177176f2b5b2fb6650987b4bbe8b9f7e759de2fda5ba306a2dc96d2dd1835170e288ee46edd9be50d9d86bcb9c950b53927730fed46acba36686bdbb37ca1b3b0d7964ae4976d311a965b455a4bb9a6ac0e9a1ab6988d4b2d912208836d55310ca2cb6,0xa724ee1bb29a3cad5632b2cbed22121ea446ea5ca576fa2e7dd183516d2db228f72376d5839a376ecdf286cec35eda61a96c81c8e61f7abdcb7177c5b7177176f2b5b2fb6650987b4bbe8b9f7e759de2fda5ba306a2dc96d2dd1835170e288ee46edd9be50d9d86bcb9c950b53927730fed46acba36686bdbb37ca1b3b0d7964ae4976db1beb6dbc5de4bb9b6ac4f9a9bb6d8df5b6d95224c93ed5d31aeaadb616d2090edd9be50d9d86bdb679ed9a8b29db6c6fadb6ca912649f6ae98d7556db592d2ec7dfcf47be37d8b62de4587b6451d696de4587c795298f6ecdf286cec35d8b6c536e8b3b62d8b79163df45cfdfcf47be37dfdbf7f716dfd2dd7c3311d,0xe451f5a233ad0b891371250c489c6ac27ae888ceb42c712309514b72c80e41594a901f6cca130f74e1a97da8d59746cd0d793435da4121b88a3c90571bb29a3cad5632b2cbed994261ee9c352fb51ab2e8d9a1aed2db177e2f6e97da6b669ec5591b8b7f65edbc30a10db228ec10595aa2b71bb29a3cad5632b2cbedf6713b555db4c352dcd4a74a445de5f5a56b46592eee8d6d63ab6e2dc975d1243544bac5a29e21a85a15ed2db33a22c5828d288bd62d14f10d42d0af716e5b4b6971c2283108b696d2e3ca5418ca33716e451da2b53412661d1ee4687b766f9436761af690486d9147616d10481dbb37ca1b3b0d7bf3acef17f5cd0b01a9a093d7392a16,0x79205b795ad97da44243e376534794ab195965fb5154746cd0ae18210df9d6778bfcfb215072c84dc6d04c4e22aaeac4ee2d14a9c68993a462d14245676dd47115513d488dd4b94aedf9d6778bf8f29506328cda5d5d6915069a45bb91bb13e7659579a519d4676584cb73db4c352d90391c32c67f6a2a8e8d9a15f5a233ad0b8c1445b0b7d6f9f870910db228ec25452dac756dbcad6cbe5aa2b8dd94d1e52ac656597b6986a5b8f68dca7556354b2fdcc281e9817cabcad94d37ca3535a32760cd8d7ad2eda581cd0ada5d5b48a834d22edab07346edd9be50d9d86bdf1bea49a13457346da32760cd8d790d8773ef8df474d22e68db17575a453476dd1676,0x2bb712d49f60863902db896a4f6a51e385869ca8a5860b62f65a6384472dc451fb9673dc5f2e2f7d5ef57b61d2ee2ede56b65fef4c98a1da60ddf5153b7e759de2fd116c88c9772371bb29a3ca558cacb2f0cb19f8f68dca7556354b2ede56b65f691090f208bc5a28ae49045f6a2a8e8d9a15e4d0aede56b65f691090f8dd94d1e52ac656597ed4551d1b342bc9a15c32921dc451fb9673dc5efce8ef17fbff98ea67bcc5bb6ac4ee2d14a9c68993a462d14245676da44243df9d6778bfb91b203e7659579a519d4676584cb73c87238658cfed4551d1b342beecedce5c5ede56b65f751c45544f8dd94d1e52ac656597ed4551d1b342bc9a15c30821a6308a,0x9b88a3f72ce7b8beeeb796a8578e488f1c511c376534795aac656597dd47115513df45cfbf3acef17ed2da597342c06a6824edf6713b555cb9c950b53927768f864391e477b51ab2e8d9a1ae9d6e75adf6bcb97f5cd0b01a9a09386d04c4e22aae1bb29a3cad5632b2cbed22121ea446b2952244bb7e759de2feda581cd0adc8a3d5d6915069a45bb6ac1cd1b0dd94d1e52ac656597b6986a5b21c8fb5154746cd0aec5bc8b0f7d173ee29d5d6914d1db7459dda967688240d8b79161ed977e759de2fd2e724427d288b61b4131388aab86eca68f2b558cacb2fb488487be8b9f7e759de2fd3c450731176d5839a361bb29a3ca558cacb2f20723ed4551d1b34,0x64c63fb5154746cd0ae96c652976c8a3bdcb39ee2f4b6d32976e8b3b8f36bb76b39ec5b629b6451db7459deb66e75b1ef62cf8dd94d1e56ab195965f6cca130f74e1a97da8d59746cd0d793435e376534795aac656597db3284c3dd386a5f6a3565d1b3435e4d0d7696d8bb616dba5f69ad9a6e2db228edec59fb9b5cf71bdfb8bcfb7459dee6d73dc6f72db2db16db96f76edcdcb62f65a78dd94d1e53729d55cbcacb2f8dc7b46e53aab1aa5977d6f9fbeaf7177177176f2b5b2fba8e22aa27be8b9f7e759de2fc318477236d2cb9a1603534127b91b0dd94d1e52ac65659797392a16a724ee19633f1ed1b94eaac6a965d8b79161efa2e7eda59ec97d875d,0x685bb6ac1cd1b0dd94d1e52ac656597b6986a5b21c8fb5154746cd0aec5bc8b0f7d173fb9b5cf71bdb14db228edba2cee3cdaeddace7b16e5b16c5bfb2f6decbddef7dcb65f0d546c5b2f0d496c5beb7cfdbcad6cbed22121f1bb29a3ca558cacb2fda8aa3a3668579342bb795ad97da44243e376534794ab195965fb5154746cd0af268574fce67bb9bc6d4613952971b8989d2aae376534794ab195965f7f3d1ef8df7228e32631ec7b2191befdc74cfb717f79f642a0e5909b8da0989c4555dcaadcad10d14f132a6b4442d0468aedb488487b52c2b13b5c68ea62b7d312ca18ca15edb6451db08342ddc8dd89c5828a728a1a8160a102af6d30d4b64391c,0x86bb0875988a30f190082077234385ace7d2b63e991289e376534794dca75572f2b2cbe371ed1b94eaac6a965deaf7d5ee2ee2ede56b65f4f949a22ce513daf71d33edc5ddb4bb91b7114397342c06a6824f72361bb29a3ca558cacb2f2e72542d4e49dc64c63f1ed1b94eaac6a965d8b79161efa2e7f72ce7b8bd843b2943b8a76d2cf4fceb3eeeb7c724478e288e1bb29a3cad5632b2cbed994261ed7b8e99f6e2eeda597342c06a6824edf6713b555cb9c950b53927763e00c8723c8ef6a3565d1b3435fbf71d33edc5fd86e48c27254a5c3682627115570dd94d1e56ab195965f691090f6a5856276b8d1d4c56fa6259431942bdbb69607342b6c8a3b610,0x2c586891ecae39b5d0f6b39ee59738ae6d7b892b8af752aced33d5a76369ae66cbaaad88b55532a2ec21d78c51430fc62104081e3409083610eac628a187d9487babd8352e3a661aed33d7a76369af8c6895149f1a15444e9a2d8bab44ae3579171374b1d4b34f696e5d5b457b5781e4aca3ddbaa62a6b1d345dcb699ead3b1b4d73365d556c45aaa99517ab2bb4cf569d8da6be31a254527c70aa89e66e2baaad98916aad52b1517c70ab9527733d6b1d359d1c571a92c5279ba9567a6964ec21d58c51430fc62104081e381241b0875631450c3eca43dd5ec1a971d330d7b8bf1c098503d94d0f757f3286a5c774eb1],
pack [0xd477fbdfffefbbbddee7296e45b93395559acac912dd9b9267062552952d72410722b4b7d6b3fb7f183d125fef7ff911b9ad23d8c977ebe574e67dd67fce6baf3fdfbd79ce7e997f2a92b3978d525673f132a9954a5c9ccfc5366552974e67d2e9ccf954959cbc6a92b39f89954caa52e4e67e29b32a94ba733ddfeb2a5aaa4bf77fedbef77abb768f7f2a92b396f199b553b6929b48f39e73a96aac92d39179fab724b7d79eeffed6d5925bebcfafdefceaf6b7397bddffbefffed76b93fdffbaf9ccb722dc99caaacd6564896ecdc9338312a94a96b92083915a5bedefebf7bfc5ed6fbdf4a6b7cefdadab24b7d79fab724b7d79edfdbaf3a96a722fb7f7bf,0x5f9f5def8ceab6a5ccf397132ac74126957109069503a46a95349c62520ecb40ecb9b5e72f37babdbdd76fdbf7efffe2ef7f5dcf7effffdd9e5fbc6755b52e679cf6fc77fc5def1dbf6fdfbfff2eeb6f37babdbdd7261299cdfa8b9aab5eddf76e5db8cb836b81d7737a6faf3e33aada9733ce5c4cab139d26a4e5334d4e93b2bf9bb8dcbb1c65c1b5c0e6fcdfbdf9beeecb9b5fcb673aeaffd5ef7ad5a9aa2d6b2578babef4cdaa2d399cf97abd76af2deaf9eef7f19db494dd79cf3e5eaf5ddf2f57aedaf78e52b6aa6f65ebfb3cc924c9338abd3b7717575d4eedf6b6ab7d79ddf5cf77feebfd5d55eb9f2f57aeeaf2deaf9eef7f19db494dd79cf3edfde6,0x6e5db8cb836b81d7737a6faf3e33aada9733ce5c4cab139d26a4e5334d4e93b2bf9bb8dcbb1c65c1b5c0e6fcdfbdf9beeecb9b5fcb673aeafe33aada9733ce5cfaef78bbdfd5fb7afbdf19d56d4b99e72e6ed976ed674f6badb9efbb9c148ca6c29a4af1d6b396d937579e7978d559ca499c377bdee39775b75dd7df7bbf177bfdabfc492bc997c6755b52e679cb894be747bde6b3cbd4ef6fd5fd573d5dd5dc5b659e5e3b6acf2eeee5dd6dcddb2eddaf77ebbafbef5dfbbf5dd7df77b5affb57f8ceab6a5ccf394e0a4653614d259e5f89396d2972739f19d56d4b99e729c62529dc4241a540e5772efec82492ec94ae2120d2a0748d52a6938c4a41d9681d,0xc29a4af1d6b396d937579e7978d559ca499c377bdee39775b75dd7df7bbf177bfdabfc492bc997c6755b52e679cb894be747bde6b3cbd4ef6fd5fd573d5dd5dc5b659e5e3b6acf2eeee5dd6dcddb2eddaf77ebbafbef5dfbbf5dd7df77b5affb57f8ceab6a5ccf394e0a4653614d259e5f89396d2972739f19d56d4b99e729c62529dc4241a540e5772efec82492ec94ae2120d2a0748d52a6938c4a41d9681d5f9f5def8ceab6a5ccf397132ac74126957109069503a46a95349c62520ecb40ecb9b5e72f37babdbdd76fdbf7efffe2ef7f5dcf7effffdd9e5fbc6755b52e679cf6fc77fc5def1dbf6fdfbfff2eeb6f37babdbdd7261299cdfa8b9aab5eddf7,0xbeffe72eb7397badde753dad6effdeeef3abdadce5efdbbfedf77bcbcaac544a64955bc76d59e5d24be75f1272da52e4e73d939cf3ebbdeadefed776f1d6b396d937579e7978edab3cba497cebe24e5b4a5c9ce78bf1ddcdbbc65df139727f975d7eafceb7bb7565b55f1f7fcf7bdac5cb62f1d6b396d937579e7978d52579ccd71297ce8f89925bebcf57672d4e5e71bfabcf384b9a3abf5deb62a97b8bb381989554ac19ccbbbf1b7af781a4e4abde9c0cc4aaa560ce65d5fb7eefdde753ad774fbddfbbd6dbd6bddbfbddfaef7dbbb73df776df7fbefffe33aada9733ce5cfaef78bbdfd5fb7afbdf19d56d4b99e72e6ed976ed674f6badb9efbb9c148ca6,0xfdaede2db2cf2f1aab395e3ad672da9babcf3cbe24caa52e4e66f2557f376cbb76b5abad5af6ebe9bc64a95f4e66a088c20c538954d52924a0c53314d20f33daa6ce9493386ef7bdc7376cbb76b5b6f5af76fef779c869d5aeda7d3ed5f2ab23acf15b36ac96a3acf759d971297ce8f7bcd6d67b2fc49954a5c9cce72eb7397bf9b6b3eafcecef5bd4f57f1f7fcfb7ddef09734716d96796b5cb778eb59cb6a6eaf3cf2e252f9d1f95276d25375f39e6f4dad5f9bb6bde48eb59d56d1c94b5733d5ce72e3bf9bdd5edeef779d34ead76d3ef89257932f8ceab6a5ccf39edeeab5dbd7777932cb5733d5ce72defffadf6f75df6d3ef265ede721bedb7e78bbde3,0x99e75bddbfcdb6bd76f3adeedfdef7feb7d6befbbdbcefdbfddffedd7fbf3aeebe6db5ebb7b5dbca77a9de75defabb8b6cb3cb5a6bd4d5b35d571bbef1cddb2eddad7bceeafffdabef1d6b396d4dd5e79e5b59ecbf95276d25375f39e78b6cb3cbc6aace524ce418a625292677c49954a5c9ccf64e678b6cb3cbc6aace578eb59cb6a6eaf3cf2f8932a94b9399ec9ccde4eaf73aeebe6db5ebb79bb576ed5715d6ad4f6ebe906088c20c538954d52924a0c53314d20f1aab397376cbb76bed5f2ab23acf15b36ac96a3acf759d96f79adacf65f8932a94b9399fbb6ebf6bb78b6cb3cbccf6a9b3a578eb59cb6a6eaf3cf2f8932a94b9399ec9ccde4eafbc36ab,0x7e75dd7cdb6bd76fb53d9ced5f7b7afef6b5f5e3ad672db26eaf3cf2f33daa6ce972eeb6e6ed976ed7bbf779d3daeb6e7beef8d52579ccd4e0a4653614d25f75df7bcd735fe24e5b4a5c9ce6f47bdb1ad5db76d674f6badb9efbbbc64a95f4e66af1d6b396d937579e7978d559ca499c15dd8ead71cddb2eddaf9bdd5edeef5def9c869d5aeda7d3e2495e4cb78eb59cb6a6eaf3cf2e252f9d1bde6be24caa52e4e67b7efdfffcbbadbbbf9c86fb6df9e2ef78f7bdfdbd7def6fdfbfffaddcddb2eddadea7a76afdbbba6f192a57d399abc75ace5b64dd5e79e5e355672e5dd6dcddb2eddadee75aff9f7c492bc996f1d6b396d4dd5e79e5ef79af8932a94b93,0xae7397e24caa52e4e667055ea75c7dff3f36daf5db7a69eaf5c5def1fadf5afbeef7b7e3bfe3eff9e2ef78ce5d6e72f7ab7bd78eb59cb6c9babcf3cbc76d59e5d24be75f1272da52e4e73d939cde3ad672db26eaf3cf2f1db56797492f9d7c49cb694b939cf64e73c5f8eee2dcf1977c4e5c9fabf1f7fcf56f7be6eed7aeef36ddb6e2ef78f9bbb5ebbbdbf1bf1dcf15c7cbaebf6fdbfddff78eb59cb69db494da49e79e5f896a93b6929baf9cf3cecef5e53bd5fd5fd5dc5b659e5e67b54d9d2e5dd6dcddb2eddad6bd6fdabfbbce9ed75b73df77ed5f78eb59cb6a6eaf3cf29c148ca6c29a4b6b3d97f2a4eda4a6ebe73cf6fdfbfff9775b7aef6fb5ef7b77,0xfbd3e2495e4cb78eb59cb6a6eaf3cf2e252f9d1bde6be24caa52e4e67b7efdfffcbbadbe6eed7aeef1dff1f7fcf177bc7eb7d6befbbdedf97edfb7e75bddbbaf56d6b76fd7b7b5ffb7ebb7b56fb7e7677af16d967978d559caf1d6b396d4dd5e79e5f126552972733d9399e2db2cf2f1aab395e3ad672da9babcf3cbe24caa52e4e67b273379b57ded5ebcf7757bdef6f1552bce66de3ad672da9babcf3cbcdeeaf6f75d77bf5739cb7afbdcdf7a9b5a97e6ed46b575ab5edd7d378c952be9ccd4933848c529c4aaa19294160cc166641e3556729249926711d4ead44eb5958d3cad3a741e2ef7f16d7de9f6af93381a4e254cd4ab0693ba4e5c4a5f3a37bcd6,0xd5deefe35759af635759af7df7fff6fbbd98e5efb7abffde3ad672da76d25369279e797e25aa4eda4a6ebe73cf53bca77abfabb8b6cb3cb5ad3d354db4e95ea6d6a5f9bb51eefed5fdbbef9d3daeb6e7beefdabef1d6b396d4dd5e79e53829194d853496ae7397f2a4eda4a6ebe73cf6fdfbfff9775b7cdb6bd76f77fefbffe6dfd77b779b53efb53dbdbd7f7b5afaf1d6b396d937579e7978edab3caf536b52fcdda8f779d3daeb6e7beef8d52579ccd4e0a4653614d25bd6edef79ae6bfc49cb694b939cdea6d6a5f9bb51bceceeafaf7bdde3254afa733578eb59cb6c9babcf3cbc6aace5249324ce23a9d5a89d6b2b1a795a74e83e6f757b7bbc5defe2da,0x3b7bd35ffbbfe777fffbeef7b79d3abfddfebbafd6d2cd9a79b79d254b696fd6dbb3392cd6552bb37bbf8c2b6b2af68cadacabdc65db2bbddfc615b5957bf7dff91196aeb6d9535779b79d254b696d3822dd0dbe70ddc2de30bf6f182a9fedffbce6b7ffe6ee7bc5fb79d355fedfd5adbebbfcae6de6deade77f6fcdbce92a5b4b7eb6dd99c966b2a95d9bceede6de74952da5b4e08b7436f9c6ee5bfd6f5bb339d559acad932dd9b9c6ef036fdb79ca5d2df65eb6723bc36fc966cd31425d7bbf8c2b6b2af68cadacabdc6bb6ddeefe30adacabdfbeffc88cb575b6ca9abbd76e35db197bf7dfff2235af55d6db22b2c],
pack [0x8990a08e548cb10c4658304b9896cc1a022302766c26216f9a55496126296fb6dbcc593212104022c4a8dd82823955cd25c8bb06f6228aa434222142090a610305021818b0a46e08201090840402121141120090424c84450524241093422312684441008484202010908a0890048212642228292120849a111089504c084c304225012822a31963330820109085412214008090999330862c322c0490cde61882a52431818844a082809218c0c42d966b0c62a6de1908940cb2a8d1219051c91a160825cc4b660d0111813b361310b7cd2aa4b09314b7db6de62c9900810b659a34c54d8c84a2a6c6410501243181882a524318188020182c3221bcc2008118,0x204142604208024c41084d659bc490d8ccd28ad8cfa2220330c5366515dc73e8db373a00c1120ac8444411042ca949acb3498342ca94910260230210401262084441363535966d10441132c642ca94c1120ac84442caa551822ab369ae8784c7cbb66db56e77d260da4b314d8108200931042135966fc2e49c926441cb72471d23066f976f36dab73be8c1182333371d8db373a0d767666d31fc4c1830500e2c0e3e298734110802048046130ad123430c2d2623241040484c81843184c2b444c2615a24d4908a51402640ac0204c76fb36dc2d184c6caba0aa93308414031818c4a0442258e1200804408c2615a223430c2d2623241040484c818431008a84,0x7cbb66db56e77d260da4b314d8108200931042135966fc2e49c926441cb72471d23066f976f36dab73be8c1182333371d8db373a0d767666d81082009310421020a126b2cd102020a08c084100498821082481522434243209348210d090c824d2084340884490013209821820404843be6b266984da1654a44506c32304d659b1a130490ac893021040126208426943633608623041100441101240d10110104004820808024108c085952904902a44846088a0d8645823044506c31a21826342604208024c410868486412690421820a0809010932108c0841004988210d174405134a2b633e8c0c6c18c92486bc8c99a515b19f444406618a6cca2bb8e7d1,0xd2084340884490013209821820404843be6b266984da1654a44506c32304d659b1a130490ac893021040126208426943633608623041100441101240d10110104004820808024108c085952904902a44846088a0d8645823044506c31a21826342604208024c410868486412690421820a0809010932108c0841004988210d174405134a2b633e8c0c6c18c92486bc8c99a515b19f444406618a6cca2bb8e7d10204142604208024c41084d659bc490d8ccd28ad8cfa2220330c5366515dc73e8db373a00c1120ac8444411042ca949acb3498342ca94910260230210401262084441363535966d10441132c642ca94c1120ac84442caa551822ab369ae8784c,0x2cb3584aa6de195624aa4e02b1290c462c318a9b78651309483119006c49668c80589101004821124363141012021264211990844082848a966cd1134088449001320982182020090422486c62820240424c8422004001040102014008320a010d088104a6996609c084d659b430cc21801b40884490013209821820412168c4c4d286c668089218c0c4405844378345063fa4e64289a204583044b063119e2a8d24049ea8442304d12f6b2ac9241dacf154692024f54221102208c1183864b06b9191823060a09831a0611822cb34809690423257362cb9581082009310421020a126b2cd102020a08c084100498821082481522434243209348210d090c824,0x19a2482002410408090868110892009904c10c282048212642234490a41240a91218424660c490c6d049285a16263be6b156a1526902210e956a0ba841b401002202077cd64cd309b41240a9121828260c6818460e36b2660d6c8cd8d09b1211102a1440208491100620404d286c66c10c4488080504090424c844584aa6de19212010881080a10d1930a4d659b520c464c851341001208301801a044224802641304309a50d8cd20101012132030863414c8532893dac25442241000490609100242109306089056422460e2593306b646609215912604208024c4108e4222624809113912460910024210c2695a572111cdb64672248838daccad8da6b2cda,0x8882534cb508a4ad124129a65a0cb3482114b4188cd14110508e288c132410a22845256893344908022008414222020800904180112104208424932c6d04902a4487b5842859b1a134088449004c82608612202012010101213203086208009041020242176ac2ad434403b56504090424c844664222080090410202421a04422480264130430a081208499088cc844689214410a228452568920921522460a123308c490c6dbbe6b156a1526902210e956a0ba841b408090841240a91218d09b1211102a14402084911006204061188910100a081208499088a3946866892080090410040088081a04422480264130430a081208499088cc844689214f15287,0x82144508a4ad1263410d0c811a21823443046811089200264130430401002202042ca94824815224230460d090c824d208420412168c4c68486412690421310cb08c43112820240424c8423c2a0900a8c4812434243209348210d049285a1626340884490013209821820404843be6b599b57166d04902a448608905642245966e36b2660d6c8cd824856449a044224802641304309a50d8cd846228204821264222208595290b2a5231ae36b32b6369acb36832cd0105044410b2a5228104902a448690a4942c85899b4124a1685898d0221124004c8260860810121085952904902a448608960c62330490ac8934088449004c826086182188a0812084990,0x12008282048212642234968c14935966d42292b449a4b2614935966d208452d06232209b1a9acb369acb36b0954dbc322a599a0442248009904c10c101004821124363141012021264211990846811089200264130430404012084490d8c504048084990846642110020009a03408050020c82204d659b454b32842895a2241494949acb36a10a256889104d04d034d0350086844110508e2a04422480040484cc96608612094080809099018431080a10840110110110104004820802004404085952904902a4486030031a1230684864126904218d09a04422480264130430d090c824d20842440402402020242640610c4410b2a521654a40cb2a20085224,0xd8cd824856449a044224802641304309a50d8cd846228204821264222208595290b2a52842895a224d8d4d659b4d659b482114b4188c802008822082534cb2013242a441002a022220802a02222084050841001208204048434088449004c826086141024109321119908882002410408090868110892009904c10c2820482126422332111e094318d08d0414168c23341050b462668110892009904c10c304482b21111659a09004308984c49a4299114ca249b0848cc189218da09250b42c4c7fef6256a52692040920eab542aa22368101210fdfe6fbacaa9330892a34ad642564c9369acb34d286c66c684fcd2ac934991049dab245c92134a1b19b08c44,0xe88844b8221542382215423165caa4188ce37866030042a81108920010121332598218482502020242640610c44010802202202080090418021240410820690a64453289268c18d09132c6d090c824d208431a134088449004c8260861a1219049a41084120082402020242640610c4410b2a521654a508a4ad124225032ca844a06595e0941863410d10c11a218234088449001320982182020090434853222994493460d090c824d208420412168c4c68486412690421842416118862250404808499084690a6445328926d051282d1308c6824942d0b131a0442248009904c10c10202421fbfcdf7595526611254695ac84ac9926d8224159089359669a50,0x220d0504a1048560f2b0623220d0902408280101824200082112e24982b22404894cc211181244c42112e25182b420e1460ad08b0912b110897128c15a11419555cd2544c4958ba22112e24982b221e2b29bacb5c499aa5b040441c4b044802b588aa0d4c9629900220e2582280289020802ca09001008068a0c410897124c159120244a661088c09226218020844b89260ac8878aca6eb2d704cc4b404a094cc12022302664c2621704cddb2d112e0c1644841413c3336b2d8100041c71842112e25182b420e1460ad08b022488844b89460ad08a0caaae692a2624ac5d11d1258112d61141972ab9a146289892bb2c2],
pack [0xfec8001250040f3395c5e81fe57ef2ffbfdf13fffbbfd7ddc7bfebdfbd08dfffcff6fca090e4012e6c0eff2000496ee0670dcf73fda041a0b9da021ca1190fce60327c6b8d077c85f6c4e6c3bed89cd06edf76fb1a373b41ac9dbec68b9da0d173b42fb627361df6c4e68376fbb7d8d1b9da0d64edf6345ced1045c77e477fe441106079ac1e481fcc85f6c4e6d86ffebef7f6c64ffce79ae1fd7f36c2e7fc6a148db0a7c6882287d7e6d853e3410010b879940e7c510441009202cd06e402605971740ff2bf797fdfef89fffddfebeee3dff5efde846fffe7fb7e50079040042333280628359403150fafcdb0a7c6a148db0a7c68820072e1f91cff2208204,0x823b83943bdf7f1a3bcf6cc8043436c0624cd6c062de1ddf08e33319ad8030b78240083ed86edc4373ac0100450149990084c03c50149e0ff98c61defbf8d1de7b401300132010f004010c030c5014986edc4373ac51052300215401447080840000262460106f300fc6dc18f0ef7dfc68ef3db32010de33fe7fdbff82d9ff0ce200260000d3123008378010020cc00c0824008210880191120000627cfafc153e1983644387ff7cd7f77b42cc42cd785f310f99ca867bfb6327e73cd0b310b3a8598859afae37ffebf193ff3edff37fdfbfef37e6778bfcfdf7fddec3ebf0a7c6b2df3441101031f7e2be68598859d785f310f99ca867bfb6327e73cd004b09,0x262460106f300fc6dc18f0ef7dfc68ef3db32010de33fe7fdbff82d9ff0ce200260000d3123008378010020cc00c082400821088019110ef7dfc68ef3db1dc1ca640210823dc1e6877befe34779ed8db6c8d9af87bddc64f79ede1ef77193de7b7877fff6fecc9fe79e6e3be2737f77358066b1e280a4c3ae038a004c804205021b6c4366a1defbf8d1de7b666b018bde6d96f370a1c01083320f0830831bfb279b8f7f13cd8018a02931b6d91b35c00875c07142020043ae038bc1e4440a043bdf7f1a3bcf6f0f7bb8c9ef3db79b836f6fec68dcf6877befe34779ede19fbc63335b018b78204101036db610363499ad80c5bc3bbe11c666335b00616f0,0x3de7b7877fff6fecc9fe79e6e3be2737f77358066b1e280a4c3ae038a004c804205021b6c4366a1defbf8d1de7b666b018bde6d96f370a1c01083320f0830831bfb279b8f7f13cd8018a02931b6d91b35c00875c07142020043ae038bc1e4440a043bdf7f1a3bcf6f0f7bb8c9ef3db79b836f6fec68dcf6877befe34779ede19fbc63335b018b78204101036db610363499ad80c5bc3bbe11c666335b00616f0823b83943bdf7f1a3bcf6cc8043436c0624cd6c062de1ddf08e33319ad8030b78240083ed86edc4373ac0100450149990084c03c50149e0ff98c61defbf8d1de7b401300132010f004010c030c5014986edc4373ac5105230021540144708084,0x10085c7140e7c5fbb8dff3c7ddca00392e1e65039f160c1187cce5107771bbf7fa6ee71efe279b0db018b06dedfd8d1b9ed06e7b4770728501082ceb877fff6fecc9fe79e6e3dfc4f361b603160dbdbfb1a373da3047831b071d8306f60dc82e82c8411b40648f8e78e4c8043e4e2f36719f877fff6fecc9fe79e6e3bed887332ccd60317a366d853e3420dc7239f38604000026b065e104203c3f5e0cfc5c3f77fbe353f73b6004c08d8c3f7fdb1631e1fbbfdf1a9fb9db08200801003c3f5e0cfc500200787f6f067f1d002100877759ef3dad2484100490ef7dfc68ef3db1dc1ca640210823dc1e6877befe34779ed8db6c8d9af87bddc64f79ede1ef7719,0x3059a8dfd93cdc77c4e6f0efffedfc64ff3cf360dbb7d8d1b9db87e8c46db646cd7e6dfbbc1b7e37e1bfd621f9997f7737fbfeffbffb9edb7fbfecffbdfc7eff19f9efeee6b00cd63c6db646cd7e1fdbc19fc7400f3edfbbc1b7e2f0281ddc7effdfefff1f6b7effd9ffbeccd60317bcdb2f7fe7dc1b76fb1a373b5c7140e7c54243ec8411761cbe0fc8c4c8043e1f3394d60cbc6fec9e6fc6719c3bfffb7f193fcf3cd99ac062f43edefed8c9fce79b87b7624f66b630ffbfffbefe7b6bdfeef7fbded9804376e21b9d400f36fdde0dbf1436d886cd43bdf7f1a3bcf69b9d7dfb77eeea6cd7dfeef7fbdedb9549524dceb21dbf14d9a803cfb7036e1e64021e,0x768da03244135842cd46d01922000850cee843e672e181004001307222046c19609ac2166a0b35150e1438b839610637f64f37e3feffe2dff3bccc030f1b6d91b35ec61bd42220503877fff6fe327f9e79bdff9f743edefed8c9fce79a37f64f371df139bdb30ff7fdfbc6d98c1b76fb1a373b41b9da37f64f371df139bc3bfffb7f193fcf3cd836edf6346e768373b70fd18c6c19609ac2166a36d88d9af9f6fddee1b7e37fff7737fbfeffbffb9edb7fbfecffbdfc77c4e6c6db646cd70281ddc7effdfefff1f6b7effd9ffbedcb65effcfb836edf6346e768048164166a37f64f371fbfc67e7bc3bfffb7f193fcf3cd836edf6346e768373b70fd18c1ed44,0xc8d832c135842cd40a83e13623c1e44783c88f0efffedfd993fcf3cdc7eff19f9ec501498db6c8d9ae00400e1ef77193de7b63bed887332f0f7bb8c9ef3db2cba2e5b2ecb20dbdbfb1a373db07df6db53bb6edaf87bddc64f79ede1bfd621f9997877fff6fecc9fe79e6e3be2737f7736e02f9db8f1b6d91b35c376e21b9d42010f3edfbbc1b7e2f0db621b35c3bfffb7f193fcf3cd99ac062f72d960dbb7d8d1b9da008a0293140526000f3edc0db87990087800211ee0f34011405261031b6d91b35f1bdfeb117e665f86ff5887e665e1dfffdbfb327f9e79b8ef89cd8a02931b6d91b35f87ebc19f8a1b6c4366b877fff6fe327f9e79b79b65836edf6346e,0xfdef6e0dbb7d8d1b9db8dbf318f32010f04d610b35c6df918f32010f433ba10f99ca009800990087990087b8e281cf8a14043c3bfffb7f664ff3cf371efe279b0db018b06dedfd8d1b9ed06e7b70efffedfd993fcf3cdc7bf89e6c36c062c1b7b7f6346e7b41b9ed1823c19983c760c1bd8372104c8043c2808609d70859d46b03499900878275c21675004c04c83cc83c174164010040012c3bfffb7f7bfb6327ff9e79b4369f6f7f6c64fe73cd1761cb8a870830830831bfb279b8fdfe33f3d8a02931b6d91b35f8ce3205020070f7bb8c9ef3db0281c3bfffb7f193fcf3cde1ef77193de7b7bff3ee87dbdfdb193f9cf3401140526280a4c1009218380c1b,0x62f0db621b35c3bfffb7f193fcf3cd99ac062f72d960dbb7d8d1b9da008a029314052609d70859d4c004c8043cc8043d0cee843e67288220802008da0324601edad4c0100ec03d200806c03d2008bb0e5c6fec9e6e3be2737877fff6fe327f9e79b06ddbec68dced06e768dfd93cdc77c4e6f0efffedfc64ff3cf360dbb7d8d1b9da0dced836a030281e1beb88739cb86fac4399970efffedfc64ff3cf361bb710dceb08043fef7b6e5972b29c6f6edc93d9affcdbf77836fc6fc37fac43f332f6cc6ffbfffbfdf776d7bfdfbbfdddbf8ef89cdefb77ddcdf7fddeefd4eff7bf7fbf7ebf990084cd603178140eee3f7fdfeffe356fdff67fdb33580c5ee5b2f,0x3f68823c7d86f9bc7d86f9a08024c3e672f39f15fcf1acb0efffedfdefed8c9ffe79e6d0da7dbdfdb193f9cf34287150e10610637f64f37e3feffe36ff9ef1bdbb724f66bf80102810c030e1ef77193de7b60503877fff6fe327f9e79bc3deee327bcf6ffdef6e87dbdfdb193f9cf3401140526280a4c135842cd441104024882208049836a81c0a83e0f223c1e447877fff6fecc9fe79e6e3dfc4f378deddb927b35fc00e1ef77193de7b63bed887332f0f7bb8c9ef3db72fb65cb65d9641b7b7f6346e7b71bdbb724f66bfe1bfd710fce72f0dfeb10fcccbc3bfffb7f664ff3cf371df139bdf6efbb9beffbbddfa9dfef7eff7efd7f0ddb886e753201099ac,0x200e1e8880050880892f99ca00e1ec450020dec1797dfbf7a208f37ef0df9508257ef3dfef8bf77fa208f37ef0df9bf1fbc37e6b8e60dcd10479bf786fcd020096ee39fb7866ecfda208f37ef0df97c3dd02f24587203d23c70401e6dc650024613d4118bf99e518200f36e320026e37f70c8ff7ff7ff7f70c080110479bf786fca8412bf79eff7c5fbbfd7f9e8823cdfbc37e5f0f740bc9161901a45081e57ef2ffbfdf13fffbbfd61900fc91008f1783f2c383cb85c03c911efdfbde3ff3a208f37ef0df9bf1fbc37e6b8cc1668823cdfbc37e681004b771cfdbc33767ed2cd5c660efcd020092ddc6f9bf6f0cdddfb]]; let ends := pivots (width 24450) 15 baseCode; let startsPilot := (width 24450) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 24450 startsPilot (fun x => ([ pack [0x3fffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffe2bbbdcf9eda1fe7f7ffdffbffffffffffffffffffffff],
pack [0x3fffffffffffffffffffe3bfb7ff9daddfbffbdffad7efffffff7e52d3fff9b2fb7ff976dbb7bfffb6dffdf6da7afbbfc7d6ebffed57f7ffffb56505e7ffffff65377b9735b43fcfefffbff7fffdffffbfbffffffffe7ffffff7f7bfbfff3087cef7d1f],
pack [0x2a403fc380f42001ffff403fa7fa3dbf17bffbd6d2d68dfcbfad7ef7fffff807fb7fe3f7fd2fbfffc7dd4de0ea5adfffd655b7ffa455fd7ff93feffde7e393f5fff5ffc07edfc5f5dfdffeeafeffaffe03f6fe2faefefff757f6267f287f37bf8ffc7ff],
pack [0x5abc03c5b0bfffd0000fdca4c01ca04e3623cf40d287496321bff4a1397a778a4c01c6808d3627a38a2e20f458502002928cb90fff96006ffc45407ff9e4dfc440ae23f87e03a8acdafc5f6ff205711fc3f01d4566d7e2fb7f919c0c780e8427dc3bec],
pack [0x10abc03c7f0bfffd00807dccd801ea3afffc1c2927fe76e3ffe09ffffe0186786c801c28f4f7fc583ceff20f9ddfe0adaffe49d5fbfefbc7afcfffbe7e9f7faede8efeffc7fbbffff13a41dfa3f477f7fe3fddffff89d20efd1959f2d3c3effa3dcbbec],
pack [0x15ffc03c2fefdffe0080fef0f99ef39b78eccd697fffbb2bcee78fffeef8e7df0f99cf8f36f8ec98df6d12fb3ffffdf7fe7f7c7753ba1f9926ffbffe5f5d300a9adf1eebf83fffb7b0323b4b21d6f8f75fc1fffdbd8191da5909efd757c3fff87d0fae4],
pack [0x2a143fc384b40003ffff423327fc15051327bb16d2d7001db23f7c0011139887327fa3b78b2b27ff67154df0e07adfc1d6d5b599a5156032f900004084b9d64565756316398473cfcfcfaef5fa2bab18b1cc239e7e7e7d77afd6a228287f17bf8ef8513],
pack [0x3f543fc3f4502003ff7f9f455a6766b2bd5556abafffdb41d57893fffd6d5fedd5a7f6d9676c5505cd37bffd37fffddb7fff362b1eaa8ee8107ffffbdb41b893bbec8568ca4bc1313250500a04df642b46525e09899282805021dc0dfc7fc845f23451b],
pack [0x810000200009b84947ba8bb049a43d00d28fffe01808108000006b068465820f5069a43c358020dc585020c3829d62e12ae9ffd0040104218028133817109b5c6db84302670c0880d0b884dae36dc218133860440685f78c000e845b338013],
pack [0x1554000078f020000080247b6b845704e041842920010000084440b5ace8414f97b827df0ac8418438a2a0123a0004720000014000414000800baab8200c0e481a88d44a3924184018893f2091d446a251c920c200c449f904882003140007b800046e0],
pack [0x2000c0000000000000000000000000002400000000012000000000000000600000000000000001000002020008182000068000000069000010060200000000000000040000020001100000000000002000001000088068004000000024000408]][x]?).getD 0) (groupPaths 8 (width 24450) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x989fe6bdfffffff82fff7f7fffffffffffffc063f7ffbfffffffffffffffeff2f5d5755c101f31cfffbfe8017800fbffff877003f02bdb05ff6150f77bf70dbb7400010280005bf8002745a0000006fffff07d500c015870000fd007dffffc3b801f83fe67fefff87806a3003ffdfd7c08e7adff93bb9b49d56fb8440ea69b5bb4901f8bfefffffedbeff6ee75ffbd9e91b40605cc059e5deffe2815fb800ce0000003ff89057fe003380000051df0aeb95c3f06e87fff7fffe007fff031fffb800e67415c00541bffc00ff00c165fd1bde5bf0ff028440c0c00fffbebf0359e6ffe776d5b46cb79e22039555b5de480213fff120bf5c00d50040013d09c52ae,0xdffe3fd7ef87fffe77ffffffe0f7fffffffffbf7dffffe0be7edf5f9ffbffffffff8ff4c4ff35efffffffc17ffbfbfffffffffffffe031fbffdfffffffffffffffdfffffff81dcdffef773bfffffff07ffff5fffffde1d7fffff787dffffffffffe0fffffe0419fc3b01bffffffbffaff2bff6f0dfffffff83ffffe2c30adb9ff3f3f5b6febdf7d7fc30fffffffffffffffbff93e96ffffbbe0afffffef0e1000037ffffffe0f7ffff77ffffbfffa7ffff5fc1bff7fdbfffffffffffffff9f773bfffffff05ffeffffffbffffdffffffffffffffffffffc37ffff87bf7bffc7fafdf0ffffcefffffffc1effffffffff7efbffffc17cfdbebf3ff7ffffffff1fe,0xffffffffffe0ef0607d71420004fffd00017bff81f0003cc1ba80070003dffffffffffe0fffff3fffcd7e006a8026c737bd8ff54e6ffffff67ffff6e1f7fffffffffc1dfefc1fffffdfc1effffffffff83ffff6ffdfedc3ff6ffffefc3fffce272020a546fffffffc0ee6fff7bb9dfffffff83ffffafffffef0ebfffffbc3efffffffffff07fffff020cfe1d80dffffffdffd7f95ffb786fffffffc1fffff161856dcff9f9fadb7f5efbebfe187ffffffffffffffdffc9f4b7fffddf057fffff787080001bfffffff07bffffbbffffdfffd3ffffafe0dffbfedfffffffffffffffcfbb9dfffffff82fff7fffffdffffeffffffffffffffffffffe1bffffc3dfb,0x5500002fc007f0250994c3fffffffff7fffffffff817e00338167061fce00dfac56c3ffff3cb8beffffffffff02fc0067063ffeffffed7eff7df5e17dffffffe1c101f5bbffabddf857e256400006fffff00005010000fffffbffffff00853ff7d26a169b570f5ffff7ffc2febff00005fffeca82a20097e003382c7c97bd205403fffc3fce07983ff008003ffff52ae9effffffffff04ffff3df801fe0b37ffbdf0383cbfffffd508fffc8000011bffffc041aff5a6941bffffc37ffffffe0f809b9c0003e0235cf0000047ff0103000f80088afe928b9ffcc492c7a37bcb860175f7ba7020a58fa05ad094ff0fc007ffedfddc05e440f9a8040001c41e403d,0x2978050ede39c0063ffe3fc01dffffffffffe0efef2c0000d01300001ffffa9f767010adffbecb21aa7dd9c3bfffffffffc1bfffd8205f800ce01fdfff1115ff648daffd407b40e1307f00c77bffaf7c331fff7fe82efffffffffff077df5c3007f03dffffff854ffb3877fffffffff800817e003f83ffae03e1ffc1b81f863fffdf2a28e205c04c14c0f0ffcb50c7ffffdffffffffc3cffe83f81486bf9209f5dfffffffffe0a0000bf003e0ffffcf9a941807addffd95e025f800ce059c1ffff9e5c5f7fffffffff817e003381670637b81b15701700281eafffffffff876e000faddfffdebfc2bf522a0000b67bcb83f029f550f173fffffc2be2e7000055,0xbb5fbfdf7d785f7ffffff862007cb77bffbdee115dea500005b3de5d000004aefddee0002f4a6a000000b60605ffff69b430356fff7fff036adfc0001bfffdc51570002fc00670217dfdcd3ff98300102177fdcb3ff9ee07e00427ffb9ffecc7aa6b487107bffffffffffc1de140fd65040003dffffffffffe0ef0607d7142000047e7f68017a7ff30900000909ffcc005c093f73f60bbffdfeffffffc00ffffc1bf003fc1fff821fe1001ffffffff800fffffbff9368affffff70d36bbfffffffffc1dffffffe1f44015f801f00fefffa04ee55c05c03040efffbc3f3843f1877ffffffffff83ffff800fffffe57fffffb87ffffdffffffe192010000010aff,0x7fffe0df801fe0ffc300808ffffcbeffcf7938496fbf6d9c1df4da348efffffff0d36bbfffffffffc1dffffffe1d70005f801f01fffffae0761dfffb8618187e7087e70efffffffffff07787025befdb670748efffffff0fffffbffffffc3808020100000000ae158000198fff9ff0163ffe7fc05dffffffffffe0efbebb000012befddec0016f6964000001b54fbb380181bfffea9f7670effffffffff06ffff60817e003380fffffc000215ffed7ffbb81f807ff00004460e00460d01fffffffe7cd4bdfffffffffe05f800ce059c1ffff9e5c5f7fffffffff817e003381670002005fad4db9386a6bc5c3bfffffffffc0b7fddc3fd73c3ffe2abefddab85,0xff3fe7ff627ff86f5eebefb119fc3afffdfe7fff3bffbfe0073ff0777ff43bdd6b81fffbfbfe19701ffffffffffffffffbfeaf4fff757f5f43ddd2d81ff7fdffe18f01d0f5fefffc881a4c0df809bff5ff040203027e08793d7ffd7ebfff9dffeff1159ff8dd930ebb0eaf26e05db7eaff04383fcbbc5a21a8420e162d888043801c0fefbfb800014000eff031ff1bfb0def35e05dbded7f04383dffdffffffdbff7fb7e9f1fff74f7d421c00edebd16817340838b05e28007fffff828001c0007f819fe925d510f7fffffe0]; let hi := pack [0x360004000000006500080800000000000003f9c080040000000000000001008aaaaaaa8bd60ca20004014a68785000000500fdc0b5424fa009e88088408024483cb94802001a40000d0921d459aa800000d02af93dca78fe1302ca8000002007ee05bf19803ffe3872557f23e97e283ffe752a47ffb3058288046dc6f5c20260db2297fd76b549dfff53ffffa81ffdf7e4ff07a3350ac28c001d7aa0477b21efffffc0076ea801dec87bfffd86201110153c07915800000001ea800090200040d108000a3ffabe0003fd00d22a0201f420400e007dfbf2b7fdcfc9f940fff9d9321ffecc16124869b313eb2c0aab6c1dcc000edd40a3fc28f7fffa52f632d41,0x2000c02810580000800000001808000000000408200001f418120a060040000000030081b0002000000003280040400000000000001fce04002000000000000000200000007e232001008c40000000f800000000002080000000830000000000001000000030060080804000000400500d40090f200000007c0000093cf524600c0c0a490142082803cf0000000000000000002c1690000441f0000001061effffc80000001f0800008800004000580000a03e40080240000000000000002088c40000000fa001000000400002000000000000000000002080000704084001805020b00001000000003010000000000810400003e83024140c00800000000601,0x1010f9d8286bffffb0002fffe84006a0ffac326457cb8fcbc000000000001000000c0003281df957d8938e84260ffffd00000098000091e080000000002e20103e0000020340000000000000000090020122c0080000103000031d8c2460a1100000003f1190008046200000007c000000000010400000004180000000000008000000180300404020000002002806a00487900000003e0000049e7a92300606052480a1041401e7800000000000000000160b48000220f8000000830f7fffe40000000f84000044000020002c0000501f200401200000000000000010446200000007d00080000020000100000000000000000000104000038204,0xaaffc3d03ff80fda342b3c00000000000000000004281ffcc7e98f9e031f52050a93c000043414000000000008503ff98f980000000008000800800800000001030020a4000542000201ca003c01900000000f8a4440f0000000000004c1a800804000964a8a0a00008000101400af9c20001117c5ce1681fbcc7d387e843dfabf4000040205844c00e77c7c00000550200000000000820000c207fc01f4c800420fc203400000280700023bc14c200000390e100a08412400003c00000001a07f6443fe1c1fdc820fef07b000fed46e907f417100080040031924082a8408294c00080084d450205784254a00ef3ba8001200235a1bbb0647fffffe3b619fc0,0xd6874a1100c4289840014024400000000000101010d0003f0a604301e0000560898f0150004030405582263c000000000020000027dfa07ff31f60200040e8000900400291049f1e4180ec18800040000c2000801210000000000008002021cd980ec000000022b004c7800000000004137e81ffc07c0051fc1e000a0780518ffaea155514ba3fb3eb3d070034af3800000000000001030014c076b59402d760a0000000000101f38700fec1e000030446be7f85220026a1fda07ff31fa63e000060a1a000000000004281ffcc7e98f9c847442a8d6ce7d7e050000000000091b31052200021400140add11f404904243c0ed60aae0e8c000000141d18effc2a,0x442040208282200000000411808348800042100e001400c0024420a230800b5002010003c0150138000048f14a0000964b830a800080000c1500336e0400023ae803c3d03fd98f8280001280067cffef82800014800611f01f701000440013387f90bf8ef8000000000002021ebb028afffffc000000000001010f9d8286bfffffb818097fe85800cf6effff6f60033ff82e2c08c09f077aea10000003f400003c40ffc03c0007de01effe000000007ff000000002c950000000042c9400000000002000000000c0b9c2807fa0d30100017910aa3fb3e4fa700000040c1840e18000000000004000007ff0000008000000020000000000000c6dfefffffeb500,0xa00001e207e801e003cff7f70000301003086c03290409260220b254250000000062c9400000000002000000000c003c3807ee0b60000051f89e0000049e4e081830818300000000000080078eca41024980895000000006000000000000187e285feffffff9f41ca6f80e61000600d00400180340000000000001000414479300d400201000680160a7128004ab044c7bc4000001560898f000000000008000009f7e81ffcc7f000003ffb80800120004078077800fee11b9a1dbb9a2da00000000832a4000000000010a07ff31fa63e000021a2a000000000004281ffcc7e98fd7dfba052b246c795943a3c00000000002d480223c028c3c001c5410225402,0xd8c09fbc18ee06f4a117de0c7701f5cec221b4feffb2fd1fff3a4fff67e48002410b5884251e90791f3cec421aafeffb2fd1efefa4ff7ebe48002480d58902a1e907a1efafd76cdbd7f7fdf60467f5db56f3fdff7d8117d6dbeba2a96d7fffea7f0fff9e47ffacfdf9204492436648150796fe7ffffd031c57ff0fe1c0fcc16fcd3ff5da6d7fffedbbf9f0078e281df920219062e642128796fd7efae918da7ffffa9fc3dfdf91fefb3cb7cb5fffff40ce0deaeff0d833d5fae9ae7db6fbbffff806c629142280008000001f]; let ij := (mergePlanes (inflate 15968 9530 (minus lo hi) (lookup2 9530 7 2194 11 [ pack [0x75],
pack [0x6f],
pack [0x0],
pack [0x7f],
pack [0x3],
pack [0x4],
pack [0x40],
pack [0x3b]] [ pack [0x667],
pack [0x361],
pack [0x200],
pack [0x5ff],
pack [0x27e],
pack [0x5ad],
pack [0x27e],
pack [0x1]] [ pack [0xa013f2e7669aaeec000116bbf7fe88d10033f01217dda69f730041815ffffffdfbef0c9ff7ffffdc77f7ffff756e2c803c8db190362f7eed34fb819e061f45fdfffe1040c1050548e0000008c000d01f0007dda69f77effa0041924e89e0000008c000d01f7d8f7da4f6f9bf0be05022de677dda69f74403043bffff7fda4f6dfffbe6e3a8c01a07d020002fbb4d3eefdff6cdb1b60d98d9b6146444600d03ec007d8f7ffffffc0040080019f7f5f9000008411440c50400000080e08800000a7dfd7e400f4775fffffff9fefffffaffff77ee2401ffc98b7ffe4c35c18300001ffc42006000ba40f27310a3a288ffddf08302fffbbc00000003fff9531e8000,0xffffffffffff80407ffff02075dd8fc5dffe0885042cfc1ec037e0bbe07edb00f0cfc1ec037e0bfe819148d3c8418492cff1c003feed34fb86f0bc007dda69f77fefc440010088808a013f2e7669aaeec000116bbf7fe88d10033f01217dda69f730041815ffffffdfbef0c9ff7ffffdc77f7ffff756e2c803c8db190362f7eed34fb819e061f45fdfffe1040c1050548e0000008c000d01f0007dda69f77effa0041924e89e0000008c000d01f7d8f7da4f6f9bf0be05022de677dda69f74403043bffff7fda4f6dfffbe6e3a8c01a07d020002fbb4d3eefdff6cdb1b60d98d9b6146444600d03ec007d8f7eed34fb86f0bc007dda69f77fefc440010088808,0xfffdffffff33fcffe079dba3dcff51fbfdfbfff7bfef6c0030003fffffffffffffffffffffff7f55767964575fc22f1babffff0a4008003021400ffffe088800105c00681004000910ffffffffffffe879dabfffee1ffeffffcf6002afffe03fb61f37ffffffe00002000003800e000080000487ffff044400082e00340806fbffffe30000400efd6ff57f214100905ea007800003ffffa004030a0002079d400001623002c5ffffe82041af761fff80022c09ffffe7c400082e0037ffff82000000000802118088508080102800001007074004b80d00000000000018087fffc6bdd80000003ebfc299fd7ffdf8000007ffffffffffff000481ff7c00022c23,0xfffffbd3ffe000ffffffff0844100039002c2001ffffc21100400e800d04008800900220214600c2810000000000000c803c0ffdbeffdffbf5bfd5ff0330000c76103e30680001c003e7ffffcf800003fc00e57ffffa803018001fffe18001fffe001fffffff80007ffffffffffff0008fffffffffffff000881ffbffff87fffeffffffe2c8aebf8585e6e75ffffffffffcc7bfffffd3fcec6c7d8fe76e0c62fd47eebf7ed7f4efeffffffbffe5fbef00800ffffffffffffe63dfffffdb1b1f63fbbff75fbf6bfc003820060000003ffffffffffffd7f80ffffe073fe23fffe073b706317ea3fffffe7bbffffffc7fffffefff7e914fe17e245708ffffffffff,0x510ce22306537cffffffd9bffeffffbedfffffec7fff7ffff7f04ffc07dbafff5d78001bffffbffefc87ff00037fffbbbff6dbf7ffdf947fe5d104400ec00093000ffffffffa753fdffefffffdce0ebf7ed7f9dba318ff51fbafdfb5fc1ff7ffffffffffffcc02009ffffffffffff86fdfffff3afdfb5fefffdd7efdafe01fc000c02000601fffffffffffff7ff7c63ffd1fff81ce7ffffc0e76e8c63fd47fffffcff7fffffdff],
pack [0xee87f7ad469bfaec0001654c3020f9d0302c1be997dda69f7200410b14ff00799bedf8dff5ffffffdf4a0041aab7ae7f38edde6ed9f3c00000003114041a69f9bf80d13e8d002940600000088000d017031000000006ffea004180a480c0000008800090166c6b7da4f6c1ae3be0400d24080000000041020433010c5fda4f6dffa2fb1480801a05d020c0000000000dffd489212409109124140200400902cd326c6b7ffffffc46f32ab016080a052a3208435f72c7b4232160aae28841e2cd8202814ab5f9bbdfff77864160000affff77fffc00000dbbf0446db7c18306d7c08b679966dcba4af27310f7a68e000011871c000000300800000001fb3e8000,0x9ffffe05ffc120400000003075ddf1a99fc01f6e5428a814802540b7ec549200a08a814802540bfda16ecb53aa5f7cbec0ccd1ebfeed34fbbfe3bc207dda69f7002013d3837027b76ee87f7ad469bfaec0001654c3020f9d0302c1be997dda69f7200410b14ff00799bedf8dff5ffffffdf4a0041aab7ae7f38edde6ed9f3c00000003114041a69f9bf80d13e8d002940600000088000d017031000000006ffea004180a480c0000008800090166c6b7da4f6c1ae3be0400d24080000000041020433010c5fda4f6dffa2fb1480801a05d020c0000000000dffd489212409109124140200400902cd326c6b7eed34fbbfe3bc207dda69f7002013d3837027b76,0xfff7fbf7ffffffffffffef7efffebf7cfbb6a46d6a55bbc3f4003e7b7f37edbfffffffffffff7efffffdefdfffd7efdbb803042a7f8e2fb8e15048050448ec5cf75cae681415fce910feffffffffffd7fffffffffffffbffff7fffffffffffffff9f77ff80400ce11b1f39d3ab8e1104fbb62814028224762e7bae57340a3904005042d9704c0d02900a809f79bfbc5bbe8333847c0282be7c2f083b8206ff7df3ff7e36fbc500000fa151af77e0806dd882ba01417ff62e7bae5734000042560c5c0c1bc7dff78afec0cf9328770019f76763fcb98d45f197e202231388600026bddf1dc0e1fffffffffe800207a18f173ffffc0bff82f424be0280006c813f,0xfffffc2c9137df0000030428763e73b9572c220900a08a1d8bdcee95cd0482ac1bf237e469ffcec3dd01c081a7c21108a03c0f4a410120340a40aa0af3fcef8c7edc3cb071ce01ee03d800837fe7bbe3fc3ce5400417fc321990180001870180010b20218043000073ffffc0dff84f428f3ffffc0bff82f428be03400000000010301801bfffffbb7fff7f7fffffffffffb3847ffff6e2ff7938670ffb1f3dd32b8bffffffffb521227fff5111ffffffffffffffffffffffd9c23ffff25e4e19c34480ffffffffffffffffbfffffffffffffffffff290ffffffffffa1dc101ffffd8f9ee995c5fffff85444fffb3883ffffb5fffffffffffffffffffffffffff,0x3bff7fddffbfeffbfdf7d77600ffffffffef7bedb8c07fffff7fdffff7fdfffff5d7dc0040003ffffffffffb20080007ffff6dbfffffffffffffd9ffdfedb7d9bbadffffffff7cbf838a101c07fffffffffffffec7ee770ae4fffffffffec09fffff803ffffffffffffffffffffffff9420380fffffffffd1803fffffffffe7fffffffffffffffffffffffffcb03a39c03ae01ffffffffffffffb1fb9dc2b93fffff0c8ffffffff],
pack [0xee880810997c011bffff9abbf82188ca1077f87a902259608cffff559400002190c40c908400805c77b40000756eae873cadefdefffc4112cb047e61f9f36cbd287e5146c5092dc97fffffff3fff7fe5fce82259608cfbc5fffea2ed8adfffffff3fffbfe6ddaf025b0901241b9fa750019082259608a81cfff400037025b094607984eb573feff96fdf3fd044b2c119f789324e49f26726498aa54b9ffbfcd0005daf3ffffffc0040080010000001000008415440c50400000080e088000008000000400f4777a000887ffffffffaffff77fe2400000dbbf0446db7c1830000008862006000ba42f27310a3a28a0000118704000000300800000001531e8000,0x9ffffe05ffc120400000002075ddf12dda3e08af041303e13fc81fe7c38124ff0f303e13fc81fc078191c8d368519c96cfb5d1ebc112cb0446c1bbce82259608803033c3877067a7eee880810997c011bffff9abbf82188ca1077f87a902259608cffff559400002190c40c908400805c77b40000756eae873cadefdefffc4112cb047e61f9f36cbd287e5146c5092dc97fffffff3fff7fe5fce82259608cfbc5fffea2ed8adfffffff3fffbfe6ddaf025b0901241b9fa750019082259608a81cfff400037025b094607984eb573feff96fdf3fd044b2c119f789324e49f26726498aa54b9ffbfcd0005daf0112cb0446c1bbce82259608803033c3877067a7e,0xfb6dffffef33fcfff1fbdfa3dcff51fbffffffffffef6c0030003e7b7f37edbfffffffffffff7e75f6f9e4575fc22f1ba803040a7f880fb8e150480504088c00105c00681414000910feffffffffffd7f9dffffffffffaffff5ffe03fffff3ffb61f77ff804008e103080013800e1104800608140282044600082e00340a0000005042c0704c0c000000009f613fbc5bbe832384000282b01c0708038206bf7c807f7e347bc5000008a151af7600800000000a014167c600082e0034000002000c1c0c0bc211878a50c0c191280700183727603cb88d0410902000011008600006bdd80000003effc29ffe8002000180173ffffc0bff82002480028000040023,0x180433d3ffe000000003040846100039002c220900a0821180400e800d04828802900620294600c28100000000000008803c0f4a010120300000800af3300f8c7e1c3c30600001c003c800835fe003e3fc0ce540041280321800180001800180000000218043000073ffffc0dff840028f3ffffc0bff820028800340000000000030183e3c8aebf8585e6e740a142a01416fff80505d7fdfbefffffaf7e8c63fd47f140812805ffedfc003bffe63c3200800cfffff02ffe0b7ffc0282fefbffffeffff8a040940400383a3fe0004033ffffc0bff82dff8000a0b1f7de3ffffb1f7bf4631fea3f000007ffbf8006c7ff0000ffb7ed14fe17e245708f3fffff7ff,0x510ce3ffffffffffffffd9bff00001bedffffffffff88000f7f04fff7fdfffff5d7dc0040003ffffffffff000000003bbff6dbf7ffdf947fe5d184400ec000930000dbc0386e77ffffdefffff5df714083282bdfa318ff51fc5020ca081ff6088117ff3f3d8c020099ffffe07ffc306bdffffe45020ca0bfffe2810650401fc000c02000601cfffff03ffe1b7ff5c63ffd1ffec7de8008363ef7e8c63fd47e00208fff04408802]] [ pack [0xd037fffffe0000003034a4558a9b2c06050389eab3ead766ab4bd0fc3ead766ab54980e00a07380e801128260906643138636c000501ad80e00000300280000000041abcb625b3ffe00c18ffdf7d5aefaafffefab5df55fe038063ffedbffff800fabddb6d56aad4b4ff3ccc00b5aa92d7fffcd540edab6f9f3db7cbfffd8014af2692d7226490afadf3bddb7cf24b779b85595ab651b5c3003ad7e301c921802e080002201000e0048458000900000d7b48000000080048000008006000988000000000000000fb8e0000014631ff00000000091e0000000000003ee3800000518c7fc00000000247800000000000200004000fffffe0001800300001000000,0x4edfdfbdffc08082003ff001e000000d7b7f],
pack [0x180000001b777fa074948958b652c060a0589eab3ead766ab4be0ee3ead766ab64980e0140b3801302e801192111bc2441c93e03002505f17d39dca9d5f4e77ea7be14349924dfb600c00b15f7d5aedaaef4efab5db55d6038001ffe93ffff800fab4da4d56aa5424ff3ccc00a1a29297fffc2abf12549060c2483400025e8050d14928d99a0050520c4224830d24886442a6a54900481480c528000034007e11360701006fff1800000000000ffff00001bdf4e776a7b5f4e776a79ffe070000000000000000044000008000040000000000000000000000000001100000200001000000000000000000000012a2d0b0c207c0000003800003c601808c0001,0xffffffff00000001fc00ffe1ffffff00000],
pack [0xd1b400000fb777fa377decea75fed0000f1e69f34bead77aabb43f13bead77aabbb600001e3cc701303128379b00040360060000350018000000000001000000000400000000000000001842987d5aecaac0a0fab5d955a00000620012400007fefab4dc9557552b48000001214a45252800008000000000000000000000000000000000d9c490e800000000000000000000000000000000000007e2018921003800000320100040048458000900000d7b480000000000480000000060000702000000008bfc070440000080000400007ff000700000f00022ff01c110000020000100001ffc001c00003c0fff12a2d0b0c3ffc0000003800003c601808c0001,0x3f12020420fffffffffc0780fe000007d7b7f],
pack [0x16040415288154000000415288154000000000000000000000000000000000000000000000001fffffcffc7fffff3ff00028200102048000000c2082a512551011054a24aa08000000000480000001054b2122a800809000000000140800400000000009024b16352580000900000a040084002000070963359258c002630b00000824012482000080010040008006080000000000a000000000000000000003fffffffbff07fffffbff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]])) (inflate 15968 3975 (minus hi lo) (lookup2 3975 31 182 18 [ pack [0x2b209822],
pack [0x3c718227],
pack [0x6f3c38e1],
pack [0x824518],
pack [0x426a51ef],
pack [0x1518f67f],
pack [0x208a4a80],
pack [0x5f65b17f]] [ pack [0xaee7],
pack [0x2272b],
pack [0x23ac],
pack [0x4000],
pack [0x38381],
pack [0x3f8a0],
pack [0x25ad2],
pack [0x1852d]] [ pack [0x1eef8e00383c085001c1e8c071d212ddff5fd72f007ef61bdb07db83fe02001ac0005c2708732901e015c2c436781d59e00d5b7a0eaf0fee777b2c77f90e911754c0007f7b9c05f7c58280d00801d00208030e0123f87ef8b7f0c9838418600000021002188000000216000350168dc300080689ff54009411c376be7ffcf40b3fdeebbc16024f7ff3c7e039e6dfcdff32affce2077ffe100ccfff9e8167fbdd7782c049effe78fc073cdbf9bfe655ff9c40efffc2019fcdb3b2ebc000feffdb8eeffffbe73822a117fb000ffa8851f9fdfefecf0173ce3c0830839fd4008330831fa80107a81a4007c00003d9aff7baf528c478e5ee7f6040003d9c0001f7f7,0x796f916011147f07fffc024ca0a9e000800403c0000000ffff321c44b1ce75bbfaef77adf2bfc002ffc000b24dd4572cacb2bc6f4000003fc102b6bffff83f87e09360cfffb5c2ffff13f6fcf1c087fffffe5543fffffffffddbff7bde110c1000bffd60f9b526d48a002e1384580378be7f9dfcc803200ffc03fffffa3b7e63f8f7fe0155c5f9f5ddfe6773b7202c1b60073fbff986002100002021880009db802cf7f8001b1800812080000187581051fafefc07c0647bc410eed7bc5aa3df9e38109ef8b33a413b5f7fdb7ffdef7c003004adffefffc4ffffff76f080004003f98781713030013ffd353f03f019a1e7],
pack [0xf8f7fe861a2d0c7470d168fffe3cff77fc5bdf3f47fdb5dfda061b83fe8628b77ffda7daf0f416fdffca7dde06ba7efef07cc1d000af0ffaafdb0c4b9df14b7ff7de58808423faa0ba000820f010207c0000c0037f07800f481e4983861c60002a231982188000f000060228a9568dd3180a16cdef12007591c808450f520d9d028003bc069bf1c008575ec610d361f482bc43c68fff311eeca1ea41b3a050007780d37e38010aebd8c21a6c3e90578878d1ffe623dd93cd8d7f167f6d000004700100000430eae354a2000ffa8840283a07417f840c414ffd052020017d2480804080ca0f20c05ff83ffffc0010088c560020000211809e0d28001000018008,0x7cff857f11147fffbed38277ffffffd2c657027f000000d4d7cc000000018ab87aefd8f4f3ffff8001ffe3ac00b81fffffffff784e21e20d88124969b6034257be084840f621e02ff603e6d8f00006c3e7bcfffe36fed0f80004540b5e421900001fd14071ffe7fffffed3ed7ff7fc8749007ac337fcdfe003ff4db00401c5de0ffb0630303e8005dde988ccffffdfffeecf68c10ba7043100017801000000230008f7f8009b98008120ce21fde1f481566f131287ff9bcbc03037a41fffe3db1f0000638fcccfe1dfa78000b1502d7c0870797fc00158ffa7942402f01080021f5ffffe9edfbfe7ec7acac083ffffb13f],
pack [0xe95277fdcde7ffdfaeef3b3ffe1c1b7d84a0e8d1f054a020e0c01b60efffdf535c370308f0741673c3601018c987e3def4920001812d8efba3d00002024e9ee8880050f3f06287e7ff808030880030420803ce037ffefef6ffe8c0c0a637a1186a27f922370461f3c004022bfb796804d8eefc456f29fe0a51c000000f381b3d40000b3a59bfc1401037c1c20113419e0a837f837770f2510081e70367a80001674b37f8280206f83840226833c1506ff06eee1e4a2013ed4d7ec34092b852ffc7fffe8fdfbaeafb57f20920040011d1c4f88e877a8070841075209f153c2081813e286004d092400fce8143dffff76b6f082478e4ce4d420d68bd9c00c20d24,0x26b156000000ff807f07f800000a3d246537fc0000040f600001c04b08e00bb800000010bd07ffd01ffe3edb2bbb75b538000854000003b7970ffd1ac23603761f6239fad155055ac1bd6f6d4273923267aa7cdc1dda01150060003dbefe7e0000206dfd6001e00bf1bc1c4fdf0de0e050c11a80000001dc0008d6ff8c6823fd8e6849382004009ddd99c2ca00a0913608f48008f7c447f08c3700370061023bc090a10007e38002260800001875b97006a0301c740640c7bdfe2c2845aabdeda84e702888ded1e3b471101e8000f6fff9f800dfcf1f9f567de0006df7f7fbdfca287ca1c576ffebc500000639019ff1c],
pack [0x708000a321900005110c43fee2ded2803a520c20fa901e520c01b60f08a2825bec2aedef7ffffffec2aed253f7d9fa6136ce1d180af8ffb2fd6d38a0fbf85975dc0508c0bdc0040800000c00001c00000000003fcf90001000440c1eedc7725af2b1b66dcdc96fc2dae600ff956efeb180a11b37f7dc08011c010800f900654828003be4f264e08606741000013c1d40283fcc80660fe1ef381f200ca90500077c9e4c9c10c0ce8200002783a80507f9900cc1fc3de73ed7ed2e90092b850200112b30418b2c8b9175009200488000001003103840c13c0004a5e40aa835c4ffea1d73efd5fad8010307cbc06400130a000000001103083bed78053b12d8008,0x370001f0000050006dc020800001c000000003f00007fd428000000000010b8000021003d400c8001ccbf4fb22fb74141000082400000327162001648648627e165831339b9d290094b96fcf820013c58435541c10120015072540bde041c1800e02821184a41294b61172fde5300a95c9f8528c8032015c000b2440b3d7e63d70c816d383ec005ddf890e448c1e2e4808fc0400220cdb1b92d744d05896207c2da00000080c0005c80400001860b065190323147c000280020cc553c002adb1e04009c70321a412040000601502d7810600680ffee1ec401002402f02080020004ff70aaefd01917ac140463f01980c0],
pack [0xe85276800824085400c12400000000038400c001002ca000c00000000e02008000340101084000010340102400080686110c00000000006a2352003660002e288021a75210000001c48000000000000000010203fc00229081814080841020184002100210006103c004000002300800c0ecf8816fc4010011c000000690101480000807ff64308010008000003343840780c38c0ee0303ee180d2020290000100ffec8610020010000006687080f0187181dc0607dc33cd0c40000000000000000001000000c8000000000001888000000001070000508402008100402003708000004004088000000e0040002c00000328e000003002a04000001000c27adb,0x7b001f0000050006d002000000bc000000013f00003fdd00320440114065ff000006080010400001c0000200041f8800cd421061de1dc4b7ed0028122480004001d46072bd42ea5343a6f6dc073ec0c185554000224009507200008000041800e82fbe3980a002000a00808408501c26e00840000000000003409408000220001102410000400000162031172a05081137b7bff2a2002100c2202188061bdbbc0cd94800e58000910021de1fb8a77eae05120000038ba800001d37a5a562dedb80e76106613800c4a091076800020400107fd2c010b9c4414a0004000000000000800a04005e7ac42800000020fba11c]] [ pack [0x33f0fe0200263cfe00efffffe01ec150e34ea381308344],
pack [0xfe0f1fc001df7c8001c54001ffff9501fbbdc00204363],
pack [0xe0200220b5e008c540001c002a01ebd6c76ffb340],
pack [0xc0f09e0000003200003ab0001c007ff0306a0041a8342],
pack [0x3010000000000000000000000000000000000008000c80]]))); let yx := (inflate 15968 3975 (minus hi lo) (lookup2 3975 7 849 25 [ pack [0xf],
pack [0x7f],
pack [0x70],
pack [0x0],
pack [0x21],
pack [0x7d],
pack [0x6],
pack [0x39]] [ pack [0x7cfde9],
pack [0xb75eff],
pack [0x6124c],
pack [0x1e9ed32],
pack [0x1a9db8f],
pack [0x81f7c0],
pack [0x1a8c280],
pack [0x573d7f]] [ pack [0x11a5897bc7c3f38bde3e1fffee0d008078fa37ecb8001c3a3efe3fffe1fbdf493ec2a0d9fff802ffcc2a2de00905800009000405f07dfefb23dddffff6b12ea88921f7a1e040850ea37df73f8fee3fc3fffefdfda007ffff3efdb67c7fc01ffffff80f7fc47ffff83de9fffca6b97a2cffffe0c480efff1e7fffef608ff902608021177be9664000042f410008ec1e1e4540c098000030aeed11ff204c100422ef7d2cc8000085e820011d83c3c8a8181300000615ddac3340131490fb43ad320910011438f715fffc04fff87f77ff2f3affccfb8172bdfaffcffcdc3b97fffffdb8773ffe7f25a3b271ffbc26469c410af7ffc79aefce7c4d6bc2734ed276d7,0x5204ffe0effbc53fb893fe44a0a943ff7ffbfc80ffffff0900ffebffef7feffcb7bc8e5bc82fbf824a3ee043be07f737ff32bce9d000000036edf6c00004a02f21f7a39c30ef5fc001ff8fd3de3f78004001554400000000027000877a45011fffe1fea18e7f59fd5e71506c7f738a8363e06217377cddda1ffc000bf00600160000004000000603ffcfb41d48c1c2e491bfd77ef000ff80fffff7fc07fffffc03d30007ff0067ff7edf10001da0036ea80002017f43ec2000000c1de4003efa7ac7ef000020181e0000002600021deaf38b8680c00018c44100008bd02000001bfbff3082cfce7ac40000007f90fbce23],
pack [0x602010420701008ff8f0d0080000008104800000001000000008608493fc9a0d9ff8802fc1c8a2dfa00826001011000220000007ea3dddffff4f16040033fffa1e423ff16bb6eff36fb76377eeff6fceda007dc6f7e7f890248e3963def0cebc4e358f7f82fb8033002a00010fbe7e0448023c07ff3cb6e7d00ea0982814200000099800008101ec6110c6c2a8810c0a9f00f314fed201d41305028400000133000010203d8c2218d85510218153e01e629fdafccc00d14bfff47afcdfffc4dfffb8f15e37c0d7ffffe0040f8fe0742798172bdfbfffffc632fdfffbefcc65f9ffea7779ffdb1ffbfdfd16ac71800103c7e21833c412b3dcf46d273f3,0x7e80576061fbc5ffb9b3fc47bceb43d347db7c8071ff8022d7feb807e0bfefb8faffdefdc0003f82caffe051ff43f7135332bded0e21e200081049400007c0501fffab9c008c6000014000020dc7b8000001aebe3e001fe0a47c291001fae3fffff5fea18e7f59fd74f4d06c7ba7ac836360621737fcdffa3ffc00000400819c20007850000118000007e81d48c5c2e49fffd77e745989ceb1ef5c4e758f79fc02f00007ff0007ff101f0e21fde0008100000302803ffc77bfcf00118600200040b8f700012cdda000180a4690a440010c0406a0000018ffd92019100fdf7ffdfffbf83482cf818444008080800fff9000],
pack [0xe010708202000004501000ffefcf008000000000080242000101db00e08208493ef4f1f108f0008dcf5f3fe00000000101011a2a0e2d0efe73f0207ff4b13e28a121f7a1e0008516a36ef7368b663742eff6fceda0017eff3efd80000600001840200002000061f40210600cab790a2cd8eee3ba80e7c11e400b6e7a7f94e062bd5ee33be966403783876039e72c0e353d2cc3a9700f306fed4ff29c0c57abdc677d2cc806f070ec073ce581c6a7a598752e01e60dfdac0140131490fb47adc98fdc4d7f3abf14e3540d2fb7b700c0283e07427b8173bdfafff5ac402935a4808c80504b0eaf3783b4bffffdc74528c11a20f0041e21833dffbf1c5bf7fe73f3,0x2a6010001004353841b3fe304315400080047c801011802bd7feb847e1ffeffcfaffdefdc0003f82fefee053ff47f7135332bced61de1dc036ed0000019c998721f7b7bc30ad42c0014386d2ddc7b800400155423e001fe6adf9ab735bb8e2f800f42ea18e4a59294a6a38b8025351c5c0006217377cddda3ffc0000000000022000784045c139f1ddcee31748dbd3e491bfd77ef000040000c2002000061058402324a0000060007ec021de0398036ea800cecc07406477bfcf0c15a40022da5ab8f7000020180000186ede16adcd69040406a0c00018c4d921db72dfcf7ffde0bbff3bc788ce7a84036b7b0390198018]] [ pack [0x3e0c0f000000000000201e00000000008c02015c079c06000fff0000000001ffffffd7efffc780e0081e80fffff807e3c8fffffc3ffb667fff800000000000000000010025f87ffe00000c3f00e1f804fff97f7fc54e507ed92abadcf683fc0f603ffffe3fecee0ffff],
pack [0x6000fe0cc411e503ef31000002e300001000402a0006239208820ffffffffff0180303f00003c070037e100101000041c6000e400c003667a000010000000000000077f0962000001f83ff3c9001e48030007ff7ff54daea9ff55e5e01eff95f07fc22041ffeceffe5ff],
pack [0x1ff00000000000000000200000000000008ffbfd5fff9dc0000000000000000000000000000000f0ffcdbee0e0000000004880c000c00366000000000000000000000601002400000000000c3600e1b007000100803ffdafa8d9950a0057ff97f0ffc0204000131ffe400],
pack [0x6000000000001af800ca0006a000f3200900402a00062393cf82000000000010180303f000004070037e101f01000041448802400c003e6fa0000100000000000000701202c00000000000009000048007da800800ab0005600c81a1ce1002202803e408000131000000],
pack [0x1fe0c003200000000000320000000000010000000000006000000000000000000000000100000080000000000000000000000c00000000000000000000000000000008000000000000000000000000003800000000000000126008040000000000000000000000000000]])); Veto.mk 15968 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x78f4fcebe0007371c8c9fefffc07e0000f9dcf3d8d9ff7ffc07fdfffffbf7ff7ffff75fa3dbf7fff9a380003ffe07f7ffffff7fffffb7ffc7fff00b9c007ffff3e03f777efc0fff7bf1e7010002000001ffbffffb73f5d7f01800449042480000,0x1cebe10073fbdfdb011000000100000088310119ffffc00020057840ff0800d3fbf7fb7fffc07ffffffd95dfc081000008000002218808c5ff463ff8000f1fa7f08fefc39027c0000ffed7fdb7ffe004000022120830027fffb6ffdb7ffff,0x78f4fcebe0007353d8dbfeeffc07e0000f9f670cfc87f6ffc07e00107800ff0000d353f63b7f7bc01a38000195de7f7ef01f8000173d9867e43800b9c00324f0e1800e001ffffff07f1e7002000000001fc0003bd9c9e68ffd800080000000002,0x70b03141fff8c242024011003f81ffff06090c2026009003f81ffea87ff00ffff2c24080480843fe5c7fffe6a2000810fe07fffe8c246101306ff463ffcdb001e7e21fc4000000780e18fdd6a3adefee03fffc4242411400273f75b476debf9d],[0x7fffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000001fff8000003000bffffffffffffffffe00000000000000003800000000000002,0x1800000000300000000000000000000000000000000000000000000000000002,0x0,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fffffffffffffffffffffffffffffffffffffffffffffffff],[0x30b031400018c50c0c0000003f801003063e3007c0000000040203080004000032c50c0301f00007ffb8e026a20bf000fe0080028c78803e00cffffde3cdb00de26288c5ffcfff800618fcd281a48000004004478c0e280fe73f349032480001,0x7fffffffffffffffffff000003fffffffffff3c27e600fffff9ffffaffffbfffffffffffffe0ffffe5c471ffffffc0000fffffffffffce13f30eff46000000009ffe29fc503f6fd9ffffffffffffffffe7fffffffce4f3c0ff8ffffffffffffff,0x10000a8070001fffc00000000000c3d819e00003fa00005004000080000a801c000003f800001fe6a2180fff0000000000031ec0cf1000021c7ffff7e01d603afc0800780000ff1bde76ffff8000000031b0c3f007ffc6dbcb6ffffd,0x7ffffffffeffff54e0e4fe000007fefffffd53c20e61f000005fdffaffbf5ff7ffff54c8349f00007ffb8e0000003f00001ff7fffff94e10730a01ffde3800000058017000007ff83ffff00c0018000007fbffff9424514003800300030000000],[0x60102041af10003181b000003f81afe20000c3d819e00003fffbf857efcffdfe240ebb7cb60ffffc08471fd95c040ffffffeffe0006b1ef8cfdfe0021c324f03e59d7fffffcc89040c10002420090001ff73f006bdbaebffc7c0eb6fedb7fffd,0x3be1effdf1778fffe0bc400000000000c3d819ff0bc7fc0000507bfc0f7ffbf177e3fff003ffffb8ffe6a3fff0000000000000031ec0cf100000004db0fe001d003afc0c89fc0000fc76a0ad80000000000031b0c3c0073f1db416d80000,0x7bfe2041af100000000000003f81efffbfc51c20e6000003f81dffa86bc00d7e20000000000003fc08001fc000000000fe077fffff94e107302ffffde3800001e58017000007ff600f7f00000000000003bffff9424514003800000000000000,0x78401c41e10020eb9f1bfffffc07e1000403ae3df19fffffc07e20057840ff080040ebb7cb7fffc0080c7003fffffffff01f88000006b1ef8cfd000021c7ffffe1a7fe8fffff8001ff08003af7f5bfffffc400006bdbaebffc7c0ebefedbfffff],[0x10a0110040e8c8c2724011000000401d06230c2726009000020407f8103a0201dbf9f7fffe084002547fe00001f808100001001fffdfffffff301463ff8000fdf800803bfc3b76400208000000000001808c0ffdfffffff03fff192414900003,0x1f55ffffaceca72400e438000000000000000001ff43bfa000007fff7fffff6cec89c49fffffffffffffffffc07ef000000000000000000000b9c00324f0e0000e00103c2749c0000039bdf76ffff800000000000003fd8c0e6dbeb6ffffd,0x7f4b0110040e8c8c2724ff1003fffffff463b2c272600900005fffea810300201d2c8c09c48084002547fe00001e3f810fffffffe8c6c613930eff463ffcdb0f007e21fc40007ff83fe980000000000007ffffc46ce4b3c002000000000000000,0xb4e0aa0000531358db00effc0000000b9c4d3d8d9e06ffc02000150000a000009313763b607bc01230000195c1c07ef0000000173939ec6cf100b9c00324f0ff81de03bfff800040167fe7dfcff1011800003b931b4c3ffdfff9f7f9ff14063],[0x7ef5e0aa050e53ac2724ffefffffffffef9fb2c272600e43bfdfffca014300281c93ac09c480fbffb777fffd95dffffeffffffffd73ec613930effffffffffffe07e2ffc503c7ff9bfdf7fe7dfcff7ffe7ffffbbece4b3c0fc73f9f7f9ff7fffd,0x7ffffffffffffffffffffffffffffeffffff7fffffffffffffffdfffffffffffffffffffffffffffdabfffffffe03ffffffff7fffffdfffffffbfeb9fffffff0dfd9df73bfffd8bfbffffffffffffffffffbffffdffffffffc7fffffffffffffe,0x1e45fbf120608000000000000100000080000001f0bc400020007efc5fdfe2406080001f0000488800026a21800000000800000200000004000000000000c026288c500000018000000e6218980000040000200000000070039a434980001,0x1bee1ba040edf9f7fff01f43bf80401dbfe7dfffffe0f43bfa0407f8103a0201dbf9f7fffe0ffffb777fffd95de40ffffe01001fffdfffffff3fffffffb24ff3f81d603afffb7604036fff19de767fff808c0ffdfffffffff8ffc65bcb67fffe],[0x7dfefc41fbf020021012fffffc07ffffdffc5dff8ffff0bc403ffffffefc9fdfe0400204025f0000488801fe6a3ffffff01ffffffff97ffc7ff3ffffffffffffe1fdd7fbae037ff67fbef038b5f52fffffffffff973f5d7fff8c0e2cbe92ffffe,0x7ffffffffffffffffffffffffffffffffffff7cefee7fffffffffffaffffffffffffffffffffffffbf7ffe03fffe3fffffffffffffffde77f73e01ffffffffff21fe2ffc5e3fb7667ffffffffffffffffffffffffdedf7cfff8ffffffffffffff,0x1ba040edf1778ff0000000000000000083101180f43800000050103a0201dbf177e3fe0ffc03777fe0195c04000000000000000218808c10000000000003e01d003a1fc800840000ffddffff7ffe000000002120830fc7fff77ffff7ffff,0x7e411e45fbf120e88700fe0bc7fffbfe2403a2007001f0bc7fdfbf807efc5fdfe240e881c01f003fc88801fe6a3fbf000fffeffe00068003800cfe000004db0fc07e29fc50004891bfc900022000080007f73f0068c0a28000000088000080000]] [3, 6, 24, 27, 28, 31, 33, 39, 45, 51, 54, 58, 59, 61, 62, 66, 67, 68, 69, 70, 74, 93, 98, 121, 133, 134]) (let caps := (lookup2 1692 15 153 13 [ pack [0x5398],
pack [0x1687],
pack [0x2410],
pack [0x779f],
pack [0x810],
pack [0xe5c],
pack [0x1a21],
pack [0xc10],
pack [0x5e7d],
pack [0x10]] [ pack [0x1349],
pack [0x114b],
pack [0x1303],
pack [0x2df],
pack [0x0],
pack [0x4c1],
pack [0x14c1],
pack [0x1ecb],
pack [0xa6f],
pack [0x0]] [ pack [0xee7723e7eed87cfd34bb61f63fbe027cd5c8fb6151fdf1ce331c12824f4ffe9800f7836eec00b56fa7ff7f03001130fdc48f8cd569bd0880ffc0000103ffffe03824113074201ff0909626a4c23950f4bf49a10bd5341c0237c07f43507f0dedd1af3d612deaddea61d956de63aa78b01f40057b86a092730201fe8000007f2502be137003fe2f30484fd00327894fffdaba0d6a207f0636560262a441a2044fc90960fa8149ed10610960fa8149ed1066042090fe000ffff64110045e422204c1c35596bf0c61818034b2020a94260f39b98c6],
pack [0x33e0961c1c234381c7708d09fc7ffffa682584ffffe3ff95d143c2000f800b0021fcd1bc0b00bd7fe782ec00057feefdb7f0d773e79f00904018004103b45d8000377fec68176010101dbde3c744c0f8056c5087f1dc12033fe05a8093fccfefcdbf2d092fffffe1fe91167f0115f7e0100003fb81e411e00241000800004aa20df8e3f1620316560062c032c631c0000079cdcfdc1005ff8041e1a003000400a801f02a06012d11c001f02a06012d11c600201e00120d83a20019792e403ff4bffc95ffe6a10d67cff342f9ef71c5ffe63fc14],
pack [0xddf7c4fc1ef51f80f3fbd47827f846fefdf13ce3713fc9dffdbdc00608000c237b800c0c1e41870c3b9bec00000011e1cce0ecd02049208f440000017db77d8000004813e807001e9e9e640003b82080061a0ce608047d07861f9b8000212109d22faba1656a99607899945601a819c0f000047a03a11005023d1800001f8ba0000208706202d1298073c80988c44000003a3122fb1e071e980004180380040086116f2a0010210c26116f2a0010210c262060190001f183a200902096c03018713fe0223d8c62e0ce37f80220843389ff020ca],
pack [0x887e65e7efcd3cfe083f34f7e4387afa47997b7d7f21c9941fa0000000000808e70604010040040824186cf3000021c18f80a450200020000000000102031d9e3800482203a7001111147c0006c040004468839c1000010084004023407c200fe23f3f01046ac865e09196469d0010e00080013e3880100000020100000040650038181e60020a180040e80a064c0000257c31c71890045681000080010000b08000600680810c122000600680810c122410001000000c002bb99020160022e81f002026a4000403803008004501d0f92082000]] [ pack [0x1fffffffe000dc426a3d0001a03008fed020103],
pack [0x927e5e7230440003184cf8f09818011cd83ba4],
pack [0x1fe803080b7c007e1181c8000216a904024c123],
pack [0x1c00f800000000000000000812010000080]]); let marked := pack [0x800000400000000040824000000000020c10080001020000000000000010200000000000020000000001010040000004000044000001000000004004000007c000c000b2d00000ac00000810600010000200000010000801000000000000000400000380000000002100040000206000000000000400000000000000080010000000000000000010c100000000000010c100000001000000c000000000000002200000000048400000180300000000000000000000]; Trim.mk 1692 [caps.take 5,caps.drop 5] (inflate 1692 1322 (pack [0x77e9de1c1d37c383fff4df081fc7c587ba7784e2a0fe3e7bfdfffffbfffff7d4e7f9f7f3effef9f7c3e7fffcffffdf3e787f7bafdfbffff0fffffffe81fcffffc7ffffde7fdffff1e1ebc3fff9bf9ffffb857297e7ff9ffbfbe03ffcbf83fff03fc4427fbff53ffe1f6ef9fffeffefdf1ffffeffff7eeffbffc3ffffffe03ffaffc7effffdff35ee7faffffdf1f7ffffff87fe38fcfffbb9f7fffb67feffffff79eff0ff7feed3e3d9eff0ff7feed3e3dbdfbfeefffe03fffffeffff6f7fdd1ff1fffffb7bfff9fc7fcfffffbafe3f8fffffff7]) [ pack [0x3fffffffff7dfffffffbfffffffef7fff7b6bfbffffffd1491fffffffffee7ff23ffffe3fdf7ffffbffdfffffffff73fffd9ffe38ffffffffffff9fed1ffff22ffffffffbff7fffffbbffffffcffeeffcdffffffdffffdedffddfbf7ff5ffffffff7ffff19d07fffffffdffffff3effffffffffffffff7fdfff3bfcfffffffefbfff7fffffdbfffef7ffffefffffefeffffffffffffffffffbfffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3fea9a7ffffffffffff7ba663c0d9feff7b7bfbffffffd1495fffffffdbee7ff0067dbe1d9f7ffffffffffffffeff73fffc8376301e0ffefcf87e1fed1dfff22ffffffff3df1b1e6dbffff86f4ff2effddfff4ffdfff11dd3f4ffffeff7fffffdef01cc518141fffffffff83b07ffd85dddefbffbbec3e67ffb3ae085fffffe5bd0fbfffffcb7a1f4ffbffffffffafe7ff41c6f7ffffffffbc86b567fffdfcb983ffffffe6e],
pack [0x271fff800f7c100000006ffffffaf0000efe707ee9e003effba3c00066ff99f5ffd8141efe0831d50ef44ffbbc35fcc7c8ffeb3d71dd7750306807c1ef3e00ffff9c0001c32f5e05269a00700709fbe0ff783f6ef7dbdfdfc1f049a1ebd1fed071ac337df63fe02002b8c0f75e20805922150c020073c180007ff1ffffd0095e7c803fa012bcf90007f7be2090407cd8cdb18dd7c000000061fffbb8012200015c000000000],
pack [0x3f9fff996fff1ca781ad7ffffffbfb7efffff778ed603beffbbfcc677bff9ff5ffd9dfdffe0835fd4c762ffbadfcdcffecb7ea7d791dfff8001fbfddfffe0efffffc339fdfef5eefffdb4c7ac7f9fbf8fff83ffdf7dbffffd1f01fe9dbe9fedfe7fffb7ff7fff3fd7c38e0e75e30a05bffffff9ffdff007cbf7feff3fff1f3ff7f8f3fe3e7feff1e3effbe3091fbdcdfedb5f7d7d082360065ff33bdffffaedffd208cc0167],
pack [0x3fdfffbdfedf9ee7cdeffffffffffb7effffff744e9d7bffefdf7f6f7bf9ffffffffffdfefd82dffed77affbafffcffffff7fefdfe8bfdff701fbffdffe79effffffb7bfffffffffffff6f7ffbffffbe23d02ffdf7dbeea3fbf23ffd9fedfedfffeffffae7ebfeff7c5af2fffffebfffffbff7ffff90c87fbf7ffff7fefdffdffbfffdfbffbff7fffefffebcd3ffdffffffffffffec33fa4f6f67ffdffffbfdfebb08ee22f7],
pack [0x3ce0007fff3deffffff39000000004dff1000f8ffe7ffc101448bfff9536600a0007e3e1d9f7ce22b008100443abb300374807828ffe008ffff7f83e11d9ff000003fffa209021f09005ff8ffcfe04dfdd87c000082431fc3e0fe0160402012e9803c08709c41f47fdff1f1823df7fa419ccf3ff83fffff7ffc00e08003fdc018ff0c07fb8031fe1f9e07f6f6f87aba1324ff7ffeffdffff9e000047fc0c41a002fffffffff],
pack [0x3fefbf7ff7fbffffffffbef73e3dfffffffffffbbfebffffffffedffffcfffffffffffff7e2ffffffffffffffffe7fffffbfffffff77dff88fffffffffe17ffffefffffffffffffffffffffffbf3ff3f63d7efffffffee63efffffffbffffffffffffffaffebfeffffcfffffffffffffffbfffffff903ffffffffffffffffffff5ffffffffffebfffa1f81ffff7f777edffe78083ffffdff8bfffffa03ffffffffff7fffffb],
pack [0x3fffffffffffffffffffffffffffeb7ffffffff11f897fffefd77fffffc9fffffffffffffffffbddffffffffffff6fffffffffffffffffffffffffffffe61ffffefefff7fffffffffffffffff9fffbf1ffffffffffffeffffffffffffffffffffffc3ffeffffffffffc7ffeffffffffffffffffffffffffffffffe97eefffff9f3ffddfffff3e7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffff],
pack [0x24fffffff0c3effbfe3feff8dffffb7ffefff8fffaffc6fb7ffff398ffc9fffffffe3fff27ffcffffffffffffffc4fffdbb7fffffe23ffffffffe7e3ef79f1ddffffcc7fff7fff1ffffb98f98fffff3f23ffffffffffe223fffffffffffffffbe7fffffefffffffbffc7ffffffefdedfffffb7fc5feffffbffffffffffe373feffffffc6e7fdffffffffffdfffffd57fdfbf8ffffffffffff7ffffffffffffffffff7ffffff],
pack [0x1fe07f80c22fdbffffef87dfffefdf0efff8fff17fc6fb6fbff398fbc99ff5fffe3e3ffffffbfff7fffffffddc4cffc8b7fd828ffe777fffffdfe3ee3ff1ddffffcc5fdf6fff1ff7fb98f98f07fb91fe7ff8ffdfffe03ffeffbffeff7ffff7e7fffffe09ffa3fffbc7ffffffdf7ff7ffe007ffdf8fff9ffdbfffffffe2f3fffff7ffc5e7ffffefc3fff1dffdbbd45fcdbe0ffc37edfeffbffffd9bffff7ffffffb7fffffb],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1692 85 (marked) [ pack [0x1bdddc00000052],
pack [0x19dfffdbfffffff7fddfbf],
pack [0x8c064139c0005fbe77600],
pack [0x73b9aec63fdda04188053]]),(inflate 1692 85 (marked) [ pack [0xffbfeffe7fddfffeff653],
pack [0x1ffffffffffffbffffffff],
pack [0x10040100000220001009bf],
pack [0x6381aec78000404000000]])] (inflate 1692 85 (marked) [ pack [0xc06413840001fbe7760c],
pack [0xc06413840001fbe7760c],
pack [0xc06413840001f3e55600],
pack [0x0],
pack [0x3ddd800000000],
pack [0x43012c820000008022000],
pack [0x0],
pack [0x2080aec6000000408800c],
pack [0x111f99005821de041880d3],
pack [0xf3b9aec7bfe2204100933],
pack [0x1e24012403dffc000009f2],
pack [0x19078100182226001889e1]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 475 101 (pack [0x600080020040004008000848001000000105f400000002220d8d80100000003006800238383e0000008840040651af803f9c01fcd90003180fc9203]) [pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1ffffffffffffffffff001ffff],
pack [0x1fffffffffffffffc00ffdffff],
pack [0x1ff0000000000000fffffe0000],
pack [0x3c0f020000],
pack [0xffff80000000003f0fe0000],
pack [0x7fffffffffffffe0000],
pack [0xcf00000],
pack [0x33c0000000],
pack [0x198f7fc7fffffff08c330dcffe],
pack [0x4607e00007ff008000001f3f0],
pack [0x186061fff87f0ff7080201fb8d],
pack [0x17ffdff807c0fffff7fdffff7f],
pack [0x38080380000000f0000003003],
pack [0xfffbfffffbffffffffffff4ff],
pack [0x30c0000],
pack [0xc30000000],
pack [0xa0819860430ec0e2388e3b40a],
pack [0x145e0005e70002004240900a10],
pack [0x141180039ba8910950040128d0],
pack [0x147fd7777cd648c4ed2b48db7d],
pack [0xb040428520400a08000020401],
pack [0xb8faedeff9b377398d63644a6],
pack [0x1ff3fbf9a9efffff77fdffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffff0000000000],
pack [0xfffffe0000],
pack [0x1e0f8007ff800000bffffdfc00],
pack [0x1e07ff8007fffff000001f3ff],
pack [0x1401ff8003effefbffffdf2ef],
pack [0x1e1f8007ff8000004000020c10],
pack [0x1fffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffff]]; compactArchive 12 475 [rows[0]?.getD 0,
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
rows[10]?.getD 0,
rows[11]?.getD 0,
rows[12]?.getD 0,
rows[13]?.getD 0,
0,
0,
0,
rows[14]?.getD 0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
rows[18]?.getD 0,
rows[19]?.getD 0,
0,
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
pack [0x7e01f83f8040000007c7fc0ffc0000000ffc0000000000007fcffc000000007f80160781fc0000063c0000009870040380203080000786001e0],
pack [0x7e03000033002000000f002000001dc0002800000000000020040081002000000f00000000040800c0400600000008001c0000],
pack [0x1f8000000000003f001fc806000e01ffc0000b01ffff00000000600803ffe00001f83807885403ff800802000200230fe2707f13867ffe6000a0000],
pack [0x7f800000000040ffe03021c0f1c0003cf380000000c021e7641c3780001f9fc0040400000100007c8001fbf83f0040000200000000000000b8e00],
pack [0x7f80000007d0000000000200000000003e000010000000000040018006104028000003818004000004000588002c400000007a0001e],
pack [0x1fe07c07f8000000fe038f0380039eb40800000c003d3c403a07bfff8383c0321c0000083ff8007c302040818affa757fd38800010780079e1],
pack [0x7f807e01ffffffffffffffd8073007ffc71cfc7fffffffffffbb8050040007e7e200da3ffffe7fffff7fffffffffff1ffbc8ffde7ffffff87f47fff],
pack [0x7ffffffff83f81ff001ff83fffcffffffffff7ffffff3ffe3cfffffffffffffffffffff9fffffc007ff87cfdfff7e7f015bf80adffffffffffff61f],
0,
0,
pack [0x420c01b806806d0410c106992430953802050ce587800198011812482786004008058270600c838400c00020003a001e8030f4018960c0186a0801a],
pack [0x2000080020000000001a8000000400360000031406700c000021001d8000000001d030070cd044000202140400000160108b0084420000200001000],
pack [0x206b042410420a00cea0202000200000000000000000020000000003000000000200000002a13400038000000001c28000040000000000008818022],
pack [0x1b800012000100770017c000000000008000000000040140080300001000c000040000000000000100018e000000180020000100000004000040001],
pack [0x4100000000348002000001dedfc3b48fd244058071ff680080186dc07477e0c080038620602880778d313c1c30081211e5888f2c719cfffe0000180],
pack [0x2ee01b82f800000004d40000e000040000300000200140800000000000686c004040000110000680000b1a9e700000b70005b860230805104414],
pack [0x6055814ffffffffffffffafa4d51fe653ae7f86f6d6fffffffb8a4d8ff6dad451e9bc7ef99763f6afc7fc3fbffffec1c5e60e2f31e5bafed8547fff],
pack [0x1ffffffe05c45f80bde237c7fbfe4bdbfdfbf7dadad9fecdc347ffa78adb7fbffdf879da778eeadfd7fe3c4d5298e7ebe59f5f2cf9b55b17feff961],
pack [0x77bfdeff7bdbb6ef7b6ddfffffffffffffffffbfbfbfd623fffcfffffdbffbfbffffff7ffffbddbfbf9efffeff873ff7fecfbff677effefbbfbbeee],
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
rows[41]?.getD 0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
rows[42]?.getD 0,
rows[43]?.getD 0,
0,
0,
0,
rows[44]?.getD 0,
rows[45]?.getD 0,
0,
0,
0,
rows[46]?.getD 0,
rows[47]?.getD 0,
0,
0,
0,
pack [0x1f807e01f83ffe7f07ffc837ffcffffffffb3ffffffffffff7f6ffffffffffffe3fffe0fdfffffffff7ffffffe3ffffffbffffdffeffffe7fd67fff],
pack [0x180000037c0003000000000c0000000000000000000000000000000001000000000008000000000000004000020000000000280000],
0,
0,
0,
pack [0x137fcdff37fbffe6fffdff27fbfb23c0f0c3f87bf807f3dd8b21ff96d3f8e7879fd6715f1f577bf9fcffaaf9f337fdef3f7779fbacff0747ff5fdff],
pack [0x6000000000040000000200d80404943f0204078407f80c0000180049240700400001862060a884060300140400880210c08886045300f8b80000000],
0,
0,
0,
pack [0x38f8e3e38c38f8718e1f7fffdffffb9df653ffff7cf7ffec9397fdffff7e8e0dfdff65767bffff78ff3fd3c3833defff4b7ffa59ffcff70894f023],
pack [0x38f8e3e38fffe071fffc7da4d76de39dffff78607cf4e23ff9aa4c9bc07e8effdd9f7ff70ba84078f925c3ffdcf0710e48087243300fe37f9afffe],
pack [0x7c7071c1c73c71b8e71e302db0892386059ef87bf03031ff36abdb1643f0002f334671bd37077bf00061e103c5fcddef103f7881edfc01d771e6fdd],
pack [0x7fffffffffffffbffffff7fffdffffbfdffffffff7ff7fffffbbffdffff7e8efffdff7ff77bffff78ff3fd3ffdffdffff4bfffa5fffcfff7f9effff],
pack [0x25b28921c020000879f800b1dc00655b3643f81710022608008f457bf8706da3c00230f8ef1b7778db8cff01480650001],
pack [0x18f8a3e28f870031f1c012fb3896bc0ed1c387bf807b3fe3cef7fb64bf8ff383fee7995af577bf9f87de3d20774fcef3b7779db8dff055f77fefdf],
pack [0x38f8e3e38c00007180007ca4b424a40fd4531020807c222894c24a09808ffb09df87817a8520009fc1e4ef8320024002b40015a010306188f1f022],
pack [0x3fffc007fff82db2896bc02dbef87bf800b1ff7eefdb364bf81f3f7f6e79fdbf577bf8706de3c3cffffdef1b7778dbadff015f77fefdd],
pack [0x38f8e3e38ffffc71fffffeffbcb6bc0fdfff97bf807f3ffffefffb6dbf8ffbffffe79ffbf577bf9fc7feffbfffffdef3b7779dbadff075ffffffff],
pack [0x25b089218000000879f00031dc00215b1643f000000206000007057bf00061a1000030d8ef103778818cfc01400040001],
pack [0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x38f8e3e38c38e4718e1cfc249724800d861010000074200c90024809800e880cc980042001000018c920c383803000024000120000006008809022],
0,
0,
pack [0x73004c01300401a60002372ffbcb23c0f0c7f87bf807f3dd8328ff96d3f8e78783d670bf3f477bf9fc7faaf9f2f8fdef3b7779dbadff07500000200],
pack [0x73004c01300401a6000237ffffffb7fff2c7ffffffffffdd8338ffdff7ffe7c783d7f63f7fefffffffffbefdf2b8fffffffffffffffffff00000000],
pack [0x73004c01300401a6000237ffffffb7fff2c7ffffffffffdd8338ffdff7ffe7c783d7f63f7fefffffffffbefdf2b8fffffffffffffffffff00000000],
pack [0x73004c01300401a6000237ffffffb7fff2c7ffffffffffdd8338ffdff7ffe7c783d7f63f7fefffffffffbefdf2b8fffffffffffffffffff00000000],
pack [0x73004c01300401a6000237ffffffb7fff2c7ffffffffffdd8338ffdff7ffe7c783d7f63f7fefffffffffbefdf2b8fffffffffffffffffff00000000],
pack [0xcffb3fecffbfe59fffdc800000048000d380000000000227cc70020080018387c2809c080100000000041020d470000000000000000000ffffffff],
0,
0,
rows[48]?.getD 0,
0,
0,
0,
rows[49]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 12 checkpoint [] 7 (launchWindow 68 69) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xd928221da44243ef4bbd2ed7d96a9f762ed6ec323d613fd2f12db16dc5b317716e5ae55b250443b250443b488487de977a5dafb2d53eec5dadd8647ac27fa5e25b62db8b662ee2dcb5cab4ee5acb6ed58d972d37b2fbfa9ef6a3671134430b22255be51dc5edfab587dea6f766df28ee2fbb2661bd64cf6f459dbf28f78ffd59b4b6d2f729bdad674c68daa2ae9cba36a8abc489cb5625139556248951313c3a6346d51578d1796ed5aaf6aac691aaaeafc489a75ca97497469c71468a8ab2ae3da9699ccb62bb2aec491d850ec491da0923688ddac5adcbdd649d6dda7772ad2772ac938ea6c5132ed59ed59e9b46e8abbb567b6f1bb3ae9df12ab4d27a76a9,0xc76232c3ab9147ee923b8736cc99da9a936922ec6b24c76c85da5eaba70d4be3ab6734db73d93ae5deed5e9767b8b636cb14c6f6c4bb88a3dd386a5fbdae3acbde977e3849b248e3a9b1228ba4a0b368bb96e228f717dbcc5efed8d6f7755fb68dde4b711476aa706517a6b6bcd4f66ec6acfb88a3ed4addc5d9897b4adaa9c1945edd5f3f9d67cdd8d59f6976975e6a9b1dab4b696f346c7d7a2cdfabaad2d7228eb841a15e9e2f6e2d974bc97745f6cb697623352edacb2bca6835cd6466de7342b21b17654dc8a3b841a177577b55b16b8a6b9147eee93766951ed2ee54a3b9147ba947696d42da5dcab13a47749b6eaf696d2ed2da5bcbd350628d928221,0x68a5619957868aac1929a63b11961dba48ee1ccdb335c39b664cdb2e97619db2d96d25d9897be2fddb55edc5ad2fb5538328be6ec6acfb625df9d6778bf6bfb5db73b4befb4badaddcddf9d1de2fdee55cd0dedc99ef5e6b9b1dbfd1f64ddd34f9daae451f6dd31737634cff9dab96f2ed2eca50ee5bcbb4bb34a8f5c53ba4dd94a1ecd2a3da4ddaad72eed576351b217db46f654ec52ec52de4b6f2fa6dcb598bd16e5acc5e8bb1a8d917b250443f7f595ecddc6d96298deed4d0ae3d3b3acea7354d8e55afb2d53eec5daddcdde68d8fdd8647ac27d31db172a72d878d7d3575db119a176a40b6d2d31d913039642aae106857de1a2ab064a7654ed4a3b8b4,0x376c947a23371daa96e721a688d8a3150715129d3a1d3a74fb2afc575c76aeaf92ce9e2bf2ae6a732acaba74e9d1d3cf3fbae9ba73e7bb49e9d3bacf6de37675ce8dc56e67a8add456ea77759ed67a6e4ab4d279ea775963b733a6e4bb49ce1c6ee3dd34e386c6074e9d8a1da874d80250c0c3a4303741bb143b6e252c70fb929a1d843aa1dd06ea876c21a6c03181df15d76599674da4486eda376f2fa6dcb598bddcb598bddb25f2d564bb61f7f5aaf66f71b64a8637b532198f1b658a637b5342b8f6c4bb5fdaedb9da5f7da5d6d6f72ae686f6e4cf7af35cd8edfa3ec9bbd73aea63b226072c855e0bb5205b8],
pack [0xf3eeb7bf1aab397aeeebbb7816342d85db2789955e4e6bf78ab8edff77e95fddfb73b77e7dd6f7e7dd6f7e355672f5ddd776f02c685b0bb64f132abc9cd7ef1571dbfeefd2bfbbf6e76ef9840280441145020193ebce0f53fc9bfda5994ad9f4bc7e5eaebb7754d96d753dbdd7f2f575dbe272daee4f5dfaef7eeaf5dd7bff7feeffbbfda5ff6fdf9822dcc46f3010b7311bab3301208a452565585626645d7cc116e623756660241148a4acab0ac4cc8bab33004010210216baaa293311206ebf6f9b7f9975feedfbdfff5dbfbdfff7fbffbbfbf499b0a7f6534970a9ffd7ecefd7ed77fbeeef75ef9dbf9dbf7296f55bfe76fdca5bd56f7045bbd936fefdbb,0xa84f649f3cfbfeffa7f7bceed137f77bcfbb9f5fba4f9efbb7f5779e7dd6f6fe8eaf677d5eeb6faf77f76deedbeae4e080729c7c72ee75dd73eeb7b7e75def56edeedfeddbb89bfefbba6e3be9c7afdafedf9d775cddfe3b7473b7ba9a3cfbe26f73afcebbbc76dd33cdbc25db57a7c6724fbe75dd7735bf57f755eeeef1db74cf37aa77e6ea7df8ce49f7dddddde5b43ef64eefddfadafbd7977be7efefbbf977bfcb6bef6fbeeffabf5fdefdfd973fafddfceb7cef8a5d235ace9ce52f2e777b7bbbdedfdddf5defeb6bef7fdffedfedfceffcfbfefffbefdbbeefbbfafdefebbdfefbdfddfb6bf77f5fb77edefdf7d53bddfbbfbbf77eaee69eccff3eeb7b,0xcdbd69337fbc59ad2267cd427b24f9fe9fdef7fda67fde77689bf6bb384d3febf5fa977755eebbbff12778ab2ce5e3b6e99e6fc6724fbe3977376cbb76bbc12e83dd056b12f772cf6af7376aeddaf2af1d9d7755ebbbe5b53ef65feebaf75f7df74df2ef7ff8c95fe3392fbf74dedfabbbbfbefffb7eaeeefeddf77e77ffefbf7dfffb77ddeefbf6ff9bffb7fdf77eedff137bddffbdffbdff3afd6bbebf6f75aff5fb73a577afefbbf5dfe7dd6f7bd39e5795f9c100e538ff764e65bde2d4f8f2da1f7b26f02c685b0bb64f6af75b5f7af132abc9cd66a106250e483d527f7dfcbe75bef7bb5dafbbe6a106257241ecf2dafbdbfef166b4899fddffbdffeef9,0x3ff927debfd0483125ef67efaff33fd0522624bf7ebf7efdf2069c374820cc8bb3dfbe1be06ee8060481befdfbf7f7df7e96fbfef7eff0dbfbf7eedfb94b7aadfb2deb7b6fed6bf6b5faefddbfb6fdc8eef936fbfaefc38f7db7dc8ef0dbfffff95dff7dffff9af7dfbf7bff6ff9abb6e75effe9d7afdf7ef7fcd5db73af7effbfff77feffbf7dfbfefbbfcd5d66bdffaddf4993efff3eefef89bdd6bbebf6f75afff6e74aeff1977693d6fff79c18d09c8fe70413b4e7ddb7bb6e7040394e3dd93996fc72ede09741ee82b5897bb9679578ecebbaaf5ddf2da9f7b2fdd75eebf7fe5cd420c4ae483d9f3bddaed7b],
pack [0x4080908408090862c08b03cd73a32bdc49be1ad856d2a3824806882460890318220e20c810121081012108101210c58116079ae74657b8937c35b0ada54704900d1048c1120630441c419e3f6deda7661cffb67180692e0a7081210a929418614c884c2a893863560cb8cc31c242615449869b0226d12422cb370c61ae19f8508c123071a0940702e2b097f725c6dc25fdc97ddc6ddb3199c13feefbb9b98a971584bfb92fbb8dbb66333827fddf7737317fde6df6ddb8db94b7ff7dffdcfb654804c008082010844094484884094481128902208489148146410834902216c56216c5b1232c431664109410958304b9891042560c12e625c565337db2d02018,0x7df65fe6e6b2cd443e6150ac66f08631a103460503bcec220044040810121048541289104644e093046064220a881f9bedb0737010082144408090828204821264221c88cb137848cb11e2d90ff1851818820851100089200b2a22105d92038204408104289010011040f15c480e1f02120618214460110c40440008c1c0400441022803822830e04240c318118134a3363378c1182250d8c4d659b70a8a304d659a694363341a2722040208981100a2011820aa6c6606249521108463111207590898488208c459668943632215300c8826c6a6b2cd444342032c4a3042d9668b2cd032cd18224046085b1310cc21a1140118230230460880f868bb24080908,0x48c32cf035049864de0f3efb2ff3710f9854298d9e0a85633784603cdf0c880402200440008801cc1002080242080800882070212061808041240a9121e6ae36d02d927ae111b7c68441242a448c192aa211332248134a236336fe219103820d1089acb352049038109063d1088822023040cb2a208808c1019625363510d08196540658940d08064d04403216308801c102208c42884288408112010ac40c48085620624042b0b1844018101210d25e98a7b8f37db60e6c6064220af8650639a519b19bf9ae74657b8937c68444a1b18c35b0ada5479f7dbb8cdfeccfbf82150905536330344823079f7dbb86ff6679a50d8cd4d412619378208c419668c1e,0x2237d92dc98df6cdd8528903726ec98ded99bb08102810206fb25a9336db373146a40d49bb26dedfb3ed90204082814a2d22411022a5dacb4081084ac1825cc48209412225082084104242109402570cccddb2d9424213c61112f0ccdacb452ab5888820554b54220408212804ac1104b584650d61021210425608825ac228b32e542250e5084843942112e0885508cd0492411365d46cb95e081112010ac40c4808c40c4808c0804021141132d25e8c53dd3cdf6d839b8190882bcdf6d839b8190882b0100f3571b6816c93d7088dbe0c95510899912409a511b19b7c43220742284f3efb770dfeccfa4981a2415],
pack [0xc77c4e6c77c4e6e10184078deddb927b35fc376e21b9d7826707802400868300200e00c8ef89cd8ef89cd8ef89cdc203080f1bdbb724f66bf86edc4373af04ce0f0048010d0600401c019e33fe7fdbff82d9ff0d8071b18c617030ff6fff869fe3e8b31166bc3fafc2cfe3602045988b350dedf1d1bcfba10087879833c5f81480120060581000f2e3dd077f95c7ef41dfe57fde7efffdfef8bbfffffddfead71ee83bfcaffbcfdfffbfdf177fffffbbfd7ddc7fbfefdefde847dfffddfedf956803ffca261f90024103282064103286a065019083660f7901bcf60f7f220803920803c940103ccf9420442045c5e81fe510811717a07f9587ba406fc9102004,0x7db81b70e64021c4390161103fcc81807900f18601f27021e0c20c28ef89cdd0fb7dfeee393f9e7cec401b9d84841f1b7fcc63f1ec18d832c77c4e6e0dbb7d8d1b9dbd07240fe650040f99e50e7c41041002360cb183899e0fec19ec67efcf0dc0c7411b0651eff8cf3bc1fbb6c87c1deda078d832e06a0c20c3f83801c7bfe33cee150e0dd50383bdb40f003003335b818bf8010021ac062cc8043f0202004c804266b018bc1197210402086030e0e20100211403143dfbfefffc7b1efcfdee86e75728020024201086b018a2043000802600264021c440020c03320041001084021000210021b04008200c902020010a8700200600400841f8f4379477c4e6,0x1a721ffcf361a643ff9cf3edc0db8710e40584607f9cb0881fe64107cdb8c8804021e0c3f838707cc6d0e37d939b8f7fc679dc1deda078f60c6db646cd7c6fddfefbfcd4fdcedff8140c6db11b35877df7f8e8ef9f77335b818bffd977cef8208c9699008423b6820ef6c078c968021060041009200841801060199300110008201241806640008004c044002000c878386e060024006400647410d0704801c34182400e1a0c13000643838ef89cde3675cc7f8e36ff98c7c401b9d84e0daa0799adc0c5ff1bdbb724f66bf8140c3580c586edc4373af9f6fddee1b7e2fff82041508a018a00b3420079f6fdde0dbf1799ac062f0d86990ffe7200240010801e,0x2226fcb9656fbfeeff528d02594de56fbffddfe8104810204df973cabfffbbfd44a409e51f9517f9fb7e50204080812289f9411028910f2440810022e2f40ff2a1d03ca011079083c841020044011617100fc91441021cf01008e1700f24648826e6882041226f9a04084088022e3ed83bf3510efcc2081081171f6c1df9a0440124411012082040482208f1f61be688f2a2b62c510450149c37030d0704801c3418801c3418c760d8fd081128e3676e63fc38dbfe631f006e76138dbfe631f006e76131ec1e37eeff7dfe6a7ee76ffc3befbfc7477cfbb99adc0c5ffb2ef9df05a0af3edfbbc1b7e2f1e50059a16]]; let ends := pivots (width 8050) 15 baseCode; let startsPilot := (width 8050) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 8050 startsPilot (fun x => ([ pack [0x7fffffffffffffffffffffeffbfb6bc6fdfff97bf837f3ffffefffb6dbf8ffbffffe79ffbf577bf9fcffeffbfffffdef3f6718f3edff07dffffffff],
pack [0x7fff7ffdffffffffffffffe9237b6bc6fdfff97bf837f3ffffef9236dbf8ffbfffbe61ffb7177bf9fc7fcff3fffffde31e7f79fb2d7f05dffdfffff],
pack [0x1ffb80060000023ffffffb67f9fa49c6e8a63111f837c377ffe77fb699f8ff9b5bd838798c4363f9fc87efcbdffbfde33d0719e80cff07d805fe001],
pack [0x40007fffffffffc0000004c00011204035ffc820080182cdcfc400205128d73ffc2601e0001400f9747dc3f3fbef1c0c26786133e0a30607fa41fff],
pack [0x4fffbfffffdc0000004cffa936a40fd5dc17a4807f2880048ffb6d8889fadbc1e41e035145b69fc48edfb73ce18ec3f7f61fbe1930397fa40fff],
pack [0x6004fff9fffffdc0000004aefbe26bc6594d697bf83372bc2408ef80cbf82da5a5fa798e3f507bf8dc8060797004e4ef051f7828e1ff03d7fb06ffe],
pack [0x3fff80000000023ffffffb600139694428a63031a82183fffb670026cba81f1b5a5a387f8e47639874f7c3c3ddfb81e21a6710d30d7b004805ff000],
pack [0x7ffb00060000023ffffffb0fdac94bc68c10987bf83573ca10abfd948a50690103fc581fbf47780094fa2c485410e5cf250e79286d4c048806b9001],
pack [0x2ff9ea0182c000091090100000006f7fb6009050981be038018401409100802c08000000e31017188080a4060002b8000],
pack [0x6004800600000000000004a0023002861559386b30367132348080001370e024a42441863b421921880783322430600d29386949c04c05500006800],
pack [0x480060000020000000346d8c24800d841c140400621fe34836d809a40ac84801800100014224048fb2c392624d80c26706133889003000445601],
pack [0x4000000b0923092200051cf00a0000100000289212400000203e0641b1b3131800003c0000021c38001348009a4d0000d80403e00]][x]?).getD 0) (groupPaths 7 (width 8050) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x7a81fffff67e2400ad84afc004f04f16a1a07df0009ffff2877fde5e17dbd9fffffffc05fffb8d7fef7dffffffffffebfcbff35b5dffffedffefffcbffdfdfbfffffffffefcb3ff7fffffffffe07f857fffffffef7fffffffffffffcffb5f771ffffffffffffffff89fffffe7e0fd3ffaf877fffffffffffffffffffff89fffffe7e0fd3ffaf877fffff665dcbbccbf6cfb8062b7cd56b7ffffffe03efdfffffffe0d7e33bffffc1fffbffff878fbd1cb008d02e1f0023001e0fb3afc0218201c877800484396022a1c581d67df800305c5f17f00098583c53ff5f80000861c795dc00087f40bbffffffffefc3fdfff87820402ce223120d771dd8964f89278a,0xe7bc3d55d5c6f1b8e6ce0f056d0a58ce587fada35b090a3da19c3d5b6ac6774884771b5807872443923ff7f23c01c0f065481fffff62670040fffffb133807e02bfc4a5bfd82101368bd5fd2f04ffdfe4c4093a7213b7faf92507fc2d83dc3fffbdc3fff884eff928f390f63ffbd8ffe00215e93efffdffffffffaffdfbdf9fefffffffffffff07febfc2c77ffffffe0fffffff980ffefffc92ffdffffefffbffcfa7fc0f0e48f0e48ffcfa7810001c0f065a07ffffc14ce01efffdefffff6e02fe01d8001359abfff10e3a38109dbd57f925025feffeb60088adfeba4942e7fff9af70fffeffe4457f49439ffdd67bd8ffe360a683ffe7b301bf003fc14ee00,0x49432805dee004938a19c03cbde0040049432805d7e0019e0a0dc00defe00800f1b8e65e0fd570dd84851ed0387e0aae0971]; let hi := pack [0x857e000009808a5a1213503b6b8f30e95f5f820fc700000538802181c82026000000035a00043280108200000000001403400ca4a20000120010003400202040000000001034c0080000000001f007200000000108000000000000030052aba000000000000000007200000180102c00507880000000000000000000007200000180102c00507880000023a6b4d3344274d159c4830a9480000001f410000000000e281cc400003e00000000387ffdc361ee30a1e71eab06d6104cd138218dfd731500064586c3ec601ea22992276631a3e86a2c88d5c803ae90a2000017d61aec880006001f5400000000103c020007879429c311dc014208822061b006d801,0x842c20820010e40193010fa1215a011a480525ca4f6f5c25e63c2008401ee64020f24a7f878dabc6d40000cc39e3c0e1ab7e000009d98ffbf000004ecc7f81cd403b404027d006c9742a02d0fb00201b3bf6c5806c400500080802527c23c000423c00041b000240046f09c004270015f06810c10002000000005002042060000000000000000001403d3880000001f000000067f00100036d00200001000400305803f0f1b50f1b50030487cce9e3c0e1a5f800003eb31fe1000210000091cd01e227c06ca654000ef1c5c7836202a002880da0100149fc175001449201180006508f00010000ba009204400229bc27001cdf597c19004c4e00f2c022b11ff,0x9204d818290cdc00762638d3520cdcff9204d818290ccd00763238f2980db8ff0e4019a0102a8f227b7ae12fc781f4503680]; let ij := (mergePlanes (inflate 4496 2679 (minus lo hi) (lookup2 2679 7 590 15 [ pack [0x44],
pack [0x45],
pack [0x3a],
pack [0x7f],
pack [0x43],
pack [0x1e],
pack [0x0],
pack [0x6f]] [ pack [0x68d8],
pack [0x2809],
pack [0x1826],
pack [0x77ff],
pack [0x1db2],
pack [0x7680],
pack [0x1db4],
pack [0x4b]] [ pack [0xf47000003000000300001f7800000000568000d837fe00000000000b06c0009bf5800002092ef97f8be0b0d86ff16bf32b687dfffffffeffefec9831bf7ff8efbc7fbfd859fffb8ffff000001f92bffe347fc0007cf95fe22fd7bf22ff816f0fbc05ffff9447ffc0207dffbffffc02abd2b0000000000340000008093880021137e1f05df7ff9b78289bf00020c010600000000000000056fc0000025c008463fffc8000efc12e14000080001009fbff7fe771fbec2ffff04b850000200004027effdff9dc7efb0bffffffffffe6fffc00000001f0000000001ff800001df8000000fffffffffffffffffffffffffffee7ffe07ffffc0e400053ffffffffffff,0x79fff3fffff3ffffffffdfffffffffffffffffffffff9dfdfff7fffffeffffffffbfe7fbeb0c3fc15ffccad15f7feb687dff80cd7edbe6c3fef800000a26f1ffff53f3f22fcfc95fd8ffef9f17cf95],
pack [0xe80ef7fefc0000033bb767ee67f83d807fb7e0fd97fff769a7dc600f07e0006209bbb007fec1761fffef0f97cbffebffc2480108ffffffffffff01ce00000000c001e07c01fc9c079affffff1f92bffe383bffff8cf95e01fdd7bf228f7c4f022df4ffbf8007f79021edffbffffda2abd2b7bb6ebbbaeb4000000bef389dddeec01e0f800000608702bbf18020e0f2d80fdeed3b4fde007efd00020adc608677ffff8321efd12e1c0000800012266003c61fa0024dfffff44b870000200004899800f187e800937ffffffffffffefffffaea8feadb59830e667fffb49eddfb581988d1f71c000d03de42201790ef00cbe97ffff80fffaed00053401fffffffff,0x6eead20000ddd5f80001ffe03ffffffbb810004e01007ffc00000000feffffefa0001ffcb0fbe03ffffff0904059024801643f0015fe7f008297ffffe80300e1038043f22fcfc95f6010711f17cf95],
pack [0xe380000030000003400803604550290056a540d91fec00000000400b06c400460bc00007fe9174800a1050b8580154331db7a63ffffffeffefec6600c3c10710bfc1b85bfe03ebff6d300000fffffe01d7cc400073fffe1e2faf5add3f83b6f2ce0fd4787ffff79021edffbffffe02abd2b10000400a000000000bef476005c088160aa208004485d60f210020c0f6d00fdeed3b4fde00c5900001c820408437ffe3832190112e1c000080001fd447afc4378f6c1c2ffff44b870000200007f511ebf10de3db070bfffc319ce19efdfffaea8fe842110204441fd000000792101104fff7dce39ffdefbddfebfff6ff37e901ff800ff80a0ff5f3401d5b6df9e1,0x11153f008c222a7e04180140036f68000010004e01000022000800000dddc000004007faa7082fc15f8cc76fa39ffdb7967fc032eada067f290000001ffaffe1c37fffffffffffff5f9c6effffffff]] [ pack [0x980001ffe5703c00008e0000000f0000017467ff265e000ffffffffffffc0000000001200113fe50990965255afbf6fff02008880024008880025eff7f5fffe46391c47ff00186ff9de],
pack [0x64807e001abc5c3930ff0000000f000001446600279079f181e7e1fefffee00000000b6a81543fd0990865255af4e9600ffff16010bdff16010bc1000020001b9c6e3b800ffe7900621],
pack [0x3937f80ffe5400000000000000000000003cffe00fe3000045010000000000000000000000000403f67f69edfbff0e060007ff1655099ff1655099efe808000046391c47f00000000000],
pack [0x3037f8000000023f6f00000000000000000000000000001ee7e181e010000000000001fffffdfc0409808612040000000004006000000006000000000000000000000000000000000000]])) (inflate 4496 1190 (minus hi lo) (lookup2 1190 31 92 25 [ pack [0x30f8622a],
pack [0x300d45a8],
pack [0x5a1fb964],
pack [0x47e00213],
pack [0x6b2bc014],
pack [0x48a5c2d0],
pack [0x4690adaf],
pack [0x396f7f7b]] [ pack [0xa581c2],
pack [0x181515d],
pack [0x8178f2],
pack [0x18ae20],
pack [0x1889c0a],
pack [0x199abb1],
pack [0x7ea440],
pack [0x187598f]] [ pack [0x2dfaa7facac27bf56ffdd5fbfe77bf0211040a1ffffbffff77bd73dd7f95e6bfffbbe040050ab79a114f34e1a61944be8d0268f9dd4922008010d341e47f417ff661fefbbfcafcbe420221013040000400f1000a467a0fd2386105400c107680fa110022ba4081020cc87a67272536ded3964e847b423dfef38137f9f87ffd20e019e00817a41fefc57f3afafa81effff0e073e661],
pack [0x81000002dc010020c4000cf8001021003fffe603fffff8843fffffb05e3d3b4a8bffffd0a323a10447b7ffefbffff7feffc39494103008015f3ff7ffffffff2313a4a87ffb4be4e1a810adef3842eedf2e5ef019a93d0386102b40fff8881fa11ffffffe081021ceffe67b9fac9380844017ff8bffddca17fc00627f41c000000a008129ac070038009f7f96c080000e07c1ffe],
pack [0x481000002dc090020c4000fe37bf0210000a007fc7c001fffe8c208896c2d3b4ec84c499ce785b8cf0bfe1a69a66c18debb04063000395801af0c995407dde3c2f3b4eda35174171e75ff7f14e7bd99b0f8c12bc300400eae505480bc801fefb8cef9d41a00005ebd8887f6520800be1100109048483ffd28508c4a50aa4100100a0381281026fc17208f2f8100bfff0e073e660],
pack [0x481000002dc0102200405bcdc001fffffc35ff0ffffffffffc00020bd33ca15813e000012b97ba430f7001871c44800d6a229add0822008010d3b104407d5e3dce05813bfc5bfb4c18a114010c7351120c081743d29802eae500100fc78801fa42e380000081021cd801985cd8000adee98000000001dcc0802538a00080100100bffff2810060010009060150188000fff0199f],
pack [0x4081000002dc0102200405bcc4841021107c0070cc7c00180000000081b201394e4a000012b101a56203480010400008000024241000300800070008000005e3601394e5e03b0be4ef98101200000000001000705b097003861054008180200fa570c3d43a0000008d80000020536c920038680074003dda8000800200200de1fe0a038129bc07003800803003c08000fe07c0001]] [ pack [0x8000426fe87bff85dc40b76],
pack [0xf80035b4086c01f9e3c4fb6],
pack [0x5f8079c95fea060464c0900],
pack [0x7f8f806e0003a1840044d80],
pack [0x80008000100000007f19200]]))); let yx := (inflate 4496 1190 (minus hi lo) (lookup2 1190 3 480 29 [ pack [0x5],
pack [0x7],
pack [0x2],
pack [0x0],
pack [0x0],
pack [0x2],
pack [0x5],
pack [0x1]] [ pack [0x40fa33a],
pack [0x41ef7f7],
pack [0x5764c85],
pack [0x1be91868],
pack [0x9e46551],
pack [0xf406afb],
pack [0x11897006],
pack [0x1e7f9ffd]] [ pack [0x3bfffff83fffbfffddf3bfa4fdb7bf9bfe3bf5fe9ffffffffffd73df7bb01c2c4b13400007dccfefb99fd0000001003e0078493dbfffff6fffea6fb0603f3c61fdc0c4b13bfc1000f30020600000088400f01208400b20ff357bfd5bffc7fd7fffb9e79ff9fffffff7c8738018d8001c1bd5f80478023c22238013f9d87ffb21e01fc0001f643fc03c0fff0c07c3ec0ff0e072399e],
pack [0x3bffefffffd237fffdf03ffffdf7bffffffff5ff1ffbffff7ffd33de7ff01c2c4b134000050887ba110f70000001001e006800189d082302800a67b0602f3c403dc0c4b13bfc100042047f800000000400700000f8064002306105500fc7fc01fa11e79df1e0870a1fc873801cd8000adff9c80438021cee77801379d85fdb21e0189fc7f2643fcffc7ff9040143fff480fff3f99f]] [ pack [0xe27ffc40001ff800181ced4c6c1a83040ed572b755def33020d06018492ec00776618040aa387ff8623d365c17ff44601be89920001fbbefdf830355],
pack [0xa2401fbfe01039fffe7cef6d6c3f87000000ffffff704000201000e00c31007840071a40382780077fc000a0e00001e01a00605e00ffe4183e7cffff],
pack [0xbfbf1fbff88fffffe1800000001a803000000000000000001f0f8007b6d000078000642151e00740003d35a3160100601e00b868001fe39b1f740355],
pack [0xa200fc000000000007e3109290257cfa1dbb8508aa2170002010000008e60000700101402dc8000062000257018012001fe0b86e0000439301740000],
pack [0x400000189006001800000003c00301e0000000000040000000000004100007000001001400000000000000000100600580401600001864c00000aa]])); Veto.mk 4496 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x9d3bc38000006bc0000000000000,0x61fbc40207ff803fffffff043468,0x9d38e7fdf8006bc0000000000001,0x62c7384200001400013820fbeff7],[0xfffc23fffffffffffffffffffffe,0x3dc0000000000000000000001,0x0,0xffffffffffffffffffffffffffff],[0x22403bfff8000000013820184886,0x2bfc3fbfffff943ffd7cffffffff,0xd4071bc207ffebfff978ff1c7cef,0x284be00000007fc0068700000000],[0x2051c0000000000000000000001,0x7dfbdffff8003fbfb60fbcb97,0x205200200003680000000000000,0xfdf81fffffffc97ffec7dfffffff],[0x58aae479ffff943ffe8700e38886,0x99afdc79ffff803ffe871fe7bcef,0x66d2244400005d400040c0184310,0xbd78c3bfffffa2bfffffffffdb9e],[0x24500002000049400040c0184310,0x451184200006bc00040c0184310,0xfbeddbb9ffff943fffbf3fe7bcee,0xdfbee7ffffffb6bfffffffffffff],[0xfc0023c6000036bffec7df043469,0xfffee3fc00007ffffffffffffffe,0x1fadc3a0000003ffffffffffffe,0x2051fc5ffffc940000000000001]] [6, 24, 59, 60, 62, 66, 67, 69, 99, 120, 121]) (let marked := pack [0x82000000000000004208000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 515 [[ pack [0x1119ca80c2154d48508001110000889800401480e0006080204d0076020010008190f0c00387012903d4010024000004804402040000020000048100222004000],
pack [0x1f639fbfb3da5befeefe3c9f7e3c4fff32ce17e2fbff6fbcb61b387b13bc5dfedff0f1c63babffffc3eff1fe2fff803f7fbbe3fb81fffde0003efeffb333e678f],
pack [0x608420400c20a010010001208000900800010800040e10b9480404000040021c238012481ac400006c00200c103800000000400800000c0000010000154028000],
pack [0x7ffffffffffffffffffe3dbffe3cdff7324d1fe2ffff7fbdfe1d347f13fc5ffefff0f3ce3befffffeffff1fe3fff803fffffe3ff81ffffe0003fffffb773ee78f],
pack [0x82001c0000000000460800e003800000080000000400000000000000000000000000000000000000000000400000000]],[ pack [0x406c008036008086fdfc040012819e7ed951e2438a0025fcbb7ee2c400739c11201cc4b822308400402c01924e15dc309ae4532024032],
pack [0x3ba32037b19004d38be81ffc0fc43298822fa0ffc37e1f894e68904798ea50fca5fe32f07ddcf7bb83fc3fe6da1e803cee4186abf97fcc],
pack [0x1c0000008000040000e0038000018c1040028400000000200c103800000000400800000c0000010000554028000],
pack [0x3fa7e03fb3f00cd3cfffdffc0fec3bfbcf3ffefffbfe1fdfbffffe6fd8ef79fdb7fffffbffffffff87fefffffeffffffffffc7fffbfffe],
pack [0x82000000000000004608000000000000000000000400000000000000000000000000000000000000000000000000000]]] [ pack [0x7ffbffffffff7ffffffffeffffff7fbfbf79fe83ffe1ff07e9b1e7fa1ffc7fe3fc67e7bfe553ffa93fffdff3ffc7ffffffffbff7fffff3ffffffffffaeffdffff],
pack [0x7ffbffffffff7ffffffffeffffff7fffff7dffe3fff1ff47ffb9f7ff1ffc7fe3fc77efbfe57bff7fbfffdff3ffc7ffffffffbff7fffff3ffffffffffaeffdffff],
pack [0x61a3a0c28fff7f5ffffff8ff80803080c041be80841059416801c6fa02401200b007e609055381ad3fee19f3ffc7dffffffb33f7c1ff53ffff3ffffc2effde6fe],
pack [0x7ffbfffff820601041000001ffff7f4c2f6d43e06180a50257b93505001808c148704bbfe17b9fff8031000000000000000000000000000000000000000000000],
pack [0x7ffbfffffc3278b861804661ffff7f7cd07d57e37be1ff47f60935551fbc65e3fc70efbfe17a1fff80b7c100300002040400820000000010000508000cc018000],
pack [0x7ffbfffffe7b7ffcf1c04673ffff7ffbf87dd563fff1ff47d739f75d1fbc7fe3fc57afade57b7e52bff5c790fc80220f04448f203e60a013bacf89c7aee01d933],
pack [0x2080a0408fff7fdffffff8fe800000278f00288004101101098082a2004002002007e0000100e0002f481ee31f47fffbffff3dd7fffff3eddffff6ffa67fcffff],
pack [0x73ebffe6cfff7ffffffffeffc08039f7f77dfd63fff1ff47feb9f7ff1ffc7fe3fc37ef9be47b63ffbfcfdff3ffc7fdfffbbfbff7fffff3fe67fbff3b8effdffcd],
pack [0x7ffbffffffff7ffffffffeffffff7fd37051fd63fff1ff47de0945511ffc77e2bc13a689e57b7e52bff7dff3ffc7ffffffffbff7ffedb3fbffffedffaeffdffff],
pack [0x7ffbffffffff7fffffffbabfff7f5fd87f7dffe3fff1fe47ffb9f7ff1ffc7fe3fc70efbfe57bffffbfffdff3ffc7ffffffffbff7fffff3ffffffffffaeffdffff],
pack [0x7ff93f1d3fff2b438ffffcffffff7ff7cf7dffe3fff1fe47ffb9f7ff1ffc7fe3fc70efbfe57b9fffafffd9f3ffc7ddfffbbb3cd7fffff3eddffff6ffaeffcffff],
pack [0x7e000ffd3fc0017f8e3fbebe3f7f5ff7bf3dbe83fff1fe47e9b836fa1ffc7fe3fc700bbe0440ffad2c0cde631747ddf87bbbb3f3c1df51ec4739f638267fde6cc],
pack [0x7ffbffffffff7ffffffffeffffff7fffff7dffe3fff1ff47ffb9f7ff1ffc7fe3fc77efbfe57bffffbfffdff3ffc7ffffffffbff7fffff3ffffffffffaeffdffff]] [(inflate 515 5 (marked) [ pack [0x4],
pack [0x1f],
pack [0x1b],
pack [0x4]]),(inflate 515 5 (marked) [ pack [0x1f],
pack [0x1f],
pack [0x0],
pack [0x0]])] (inflate 515 5 (marked) [ pack [0x1b],
pack [0x1b],
pack [0x1b],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x4],
pack [0x4],
pack [0x0],
pack [0x4]]))),
(let baseCode := [ pack [0x1bbeefbf7bbdef7efbf4d77da8c77da536ebb892769b6cfbdf1bf9a4cdc8a3b6106853f8b65354d8a33db2d96ad977b1f642f615695b7344d8f67f3e99bd167b7344d8e9eda5cd266d841a14f8b56a9b14677487695da6a2e9d4aa9f71147ddd399a97aceaead9772bb79affe9da6f77fb567e31a368aed6275697d3dab3e31a368af1a8dc57b567e31a368af18d1b4578c68955149f4fad5babd3db8dd5d3db8dd5d3db8dd5d3],
pack [0x1ffffffffffffffffff937fff77fff77bf5defcaddf7befdedeeff2eff5deffadafbdbfbbf7fdffdffbfebfdfbfdffdebddbfddddddfadb1f7bb7fe5dfebbdefadb1f7b5ff77f977feb6bef6fbbdfbffbff7fdffd67f5adbf363333fcebbaff3ef2dedf77bfbf5fccffd6baff8c92ffffe76ff608b686f84125633f7f3b7f608b686ff32deb7e76ff608b686fb045b437fab2ddfadbfdfd8cbcce7f12dcdf7f12dcdf7f12dcdf7],
pack [0x111c471e3118c63c71dd9238dd923c60f344816ccc31b7fd64227c2c6459669a50d8cfe893350d4d66f8804c204c23c2110031031839a519b19bff858c8b2cc9a519b197a460e16326943633e89021a9acde21551008484c7c79c1cf042888c0802420d1204040300111001fe3b8e623f0425b8ac25d240d421251818212b8ac25d2582094130425b8ac25d25c5612e92e2b299bacb606e041ee79810944818109448181094481],
pack [0x111c471e3118c63c718fca389bca3c00f33b7dfe238dfffa1b9d705004201099ac062fc65301004c10f8804c204c23b970f0708300399adc0c5ffe0a008402199adc0c5f84008280266b018bc6502009821e20090d08243e7c3fe9cf1b0658c77d939b8ca0404031a110d87fe0061623f0811b8f7417943bed89cd818408b8f741795c5d03cb0811b8f741795c7ba0bcac3dd202f24606e330fff986d0328186d0328186d03281],
pack [0x111c471e3118c63c7180023880023c0030000000000000f80000700004000080000003c0100100400038804020402380100030010018000000007e0000800008000000018400800020000000c010200800062001000800006000000f000008c000000080204040300110000fe0000623f0001800000004000000018180008000000040000003000180000000400000002000000000060600000001800000818000008180000081]]; let ends := pivots (width 1333) 31 baseCode; let startsPilot := (width 1333) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1333 startsPilot (fun x => ([ pack [0x333ad572cee84e3cfcda0ef7bd1bee0482d75d5b6],
pack [0x333ad572cee84e3cfcda0ef7bd18ee0502d75d1b6],
pack [0x323ac5620ee8463cfcda06d7bc1be0018050011b6],
pack [0x3038d470c0e8063cfc0a0656a100c20582d75d5b6],
pack [0x3138d172c8e80e2cdc0a0e76ad00c20582d75c5b6],
pack [0x3138d172c0c84e2c9cc20ef7ad1b0e0402d75c5b6],
pack [0x331ac16006e8063cfc5a0657bd1bee000050011b6],
pack [0x323ac5600ec84e2cdcd00ef7b1032e05800000400],
pack [0x3038c162080842248c9a0294b01b00000040005b6],
pack [0x1200500008040000090008000000e01805001030],
pack [0x100040208600c0810400c011c002001800001186],
pack [0x100040208204800409808e31400e201801001000],
pack [0x4040002009000000000000000]][x]?).getD 0) (groupPaths 6 (width 1333) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0xd346d13344fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed35ff1bc7fffda6bfe378d7f9d8b4f7fc7f1eff8fe35fbe3af1a4af73afffffffff]; let hi := pack [0x481220490000000000001f428000000080001840004000000000b1400000001285000000000000000ce10198000000000000000005200010000000a2000200c488809421005404200a8306803a0017aa8d4000000000]; Veto.mk 700 [(inflate 700 603 (lo) [ pack [0x7fb2db9fff84bf907fdfff73fffbfcf73dee59ff0973fe7f93dfae7fdfe3efff9ff7cfb9e624093f4433ebd79bf69f1fdfac3fe3ffbfffff97fef96eba6eff5eeff59cbe1fdbfbffffff000],
pack [0x6c4d099fff84ff937ffe8573fffbf4173dc219ff0973fe7f9342ae7fdfe3ed0b9fffefb9f624092002000bd79bf69f3e48ae601c0041ffff680106114180020000206341e00400ffffff163],
pack [0x12b2f6600060006c80017a8c00040ae8c21d6600f68c01806cbd5180201c12f460001046082409268430d400641080c1a0519ffbfffe0000f7fff97ffbeeff5eeff59cbe1feefb000000e9c],
pack [0x7ff7cdffffffffffffc17affffffffffffefffff7ffffffffe9d7fffffffdaf5ffffffffffdbf6df7dffefffffef7fffffffffe7ffbfffff9ffeffeebe7ffdffffdf9cbe1fd3fffffffffff]]),(inflate 700 603 (lo) [ pack [0x1f7c020003b0024803e8584000000084010a200f40400802562d0800008254a2000100209fffff9b9cf30280019e00017025fdc0440000018100691441120a1120a70f67efbfffff000fff],
pack [0x7eb2cdffffe7bffcffc13afffefdfefffec7ffff7ffffffffe9d7fffebfdda75fff7dfffefdbf6c605f4cfd7ffe73fde6dfdbfd91b77ffff146cd9aeb9e8d95e8d9593b79ec28b000fff000],
pack [0x14d3200001b0000003ec500000001000038000080000000016280000000258a0000000001fffff939cf20280019e00197000026c4000000eb110651461720a1720a6f49e13d74000000000],
pack [0x7fffffffffe4fffffffea5ffffffffffffefffffffffffffff52fffffffffd4bfffffffffe00001fc633ffd7ffe61fffe8ffffdf3bffffff7cefffbff9f8dfff8dfff0f67eff8ffffffffff]]),(inflate 700 83 (hi &&& lo) [ pack [0x4fc05480fbf74ffff9b3f],
pack [0x7e7fbffffffffffffffff],
pack [0x31bfcb7f0408b8939e4c8],
pack [0x1806000a280000000000]]),(inflate 700 83 (hi &&& lo) [ pack [0x3e007c805d7f48ecf9b3d],
pack [0x47c77fe38830009e4f0],
pack [0x527838801c77cfff61b36],
pack [0x3fb87c80ffffc8fffffcd]])] (minus hi lo) [[0x0,0x7f,0x0,0x0],[0x0,0x7f,0x0,0x7f],[0x0,0x7f,0x7f,0x0],[0x7f,0x7f,0x0,0x7f],[0x0,0x0,0x7f,0x7f],[0x7f,0x0,0x7f,0x7f],[0x7f,0x0,0x0,0x7f]] [69]) (Trim.mk 90 [[ pack [0x12bf7f247923d1ca3c741e0],
pack [0x123f3f8c3c61f1e23c7c1e0],
pack [0x2dc0c0b845c2222c0008209],
pack [0x3fffffbc7de3f3ee3c7c3e9],
pack [0x10]],[ pack [0x62731389d932639f9],
pack [0x43ba1dcdd1fbf3dff],
pack [0x304182020c0000210],
pack [0x73fb9fcfddfbf3fff],
pack [0x0]]] (inflate 90 71 (pack [0x127fbf57babddfd7fff7fef]) [ pack [0x7fffffffffffffffff],
pack [0x7fffffffffffffffff],
pack [0x3ea03fdfffdfffffff],
pack [0x200c00000000000000],
pack [0x503fc0200420000304],
pack [0x59dfe673263326538f],
pack [0x4740399cdfdfffee7b],
pack [0x2ff3fffffffcd9bdf0],
pack [0x1ffffffffbffffffff],
pack [0x674effffffffffffff],
pack [0x7fffffffffdfffee7f],
pack [0x7fffb9bffbfff9bdff],
pack [0x7ebd7fdcdbfcdffdf9],
pack [0x7fffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x7fbffbffabd3f57d3fd5e9fabe9fecabffabd3fffd5ffed356b7],
pack [0x7fffffff9bf7f37f7fcdfbf9bfbffedbff9bf7fffcdfff89529f],
pack [0x7f1ff1fe8981d1381f44c0e89c0fbec9fe8981fff44ffc010383],
pack [0x7f1ff1fc65818cb81e32c0c65c0f37e5fc6581ffe32ffc368f73],
pack [0x7f1ff1fc018180381e00c0c01c0f0001fc0181ffe00ffc000003]]; let ends := pivots (width 207) 31 baseCode; let startsPilot := (width 207) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 207 startsPilot (fun x => ([ pack [0x2d8040a9152205001004],
pack [0x2d8040a9152205001004],
pack [0x2d8040a9152005001004],
pack [0x250040a9152205001000],
pack [0x2d8040a9152205001004],
pack [0x88040a9152205001004],
pack [0x2c8000a9152005001004],
pack [0x1804000000000000004],
pack [0x8040a0140005001000],
pack [0x2d0000a9152005001000],
pack [0x2d804009012005001000],
pack [0xa9000000000004],
pack [0x2d804000152000000004],
pack [0x0]][x]?).getD 0) (groupPaths 5 (width 207) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x7fffff8ffff]; let hi := pack [0x17]; Veto.mk 43 [(inflate 43 40 (lo) [ pack [0xbfc000824],
pack [0x1ebff0008],
pack [0xfe17ffffe8],
pack [0xffffffffff]]),(inflate 43 40 (lo) [ pack [0x16daf7c4],
pack [0xf5fe49f7c0],
pack [0xa01b6083f],
pack [0xffffffffe4]]),(inflate 43 4 (hi &&& lo) [ pack [0xf],
pack [0xf],
pack [0x0],
pack [0x0]]),(inflate 43 4 (hi &&& lo) [ pack [0x0],
pack [0xf],
pack [0xf],
pack [0xf]])] (minus hi lo) [] []) (Trim.mk 3 [[ pack [0x0],
pack [0x0],
pack [0x7],
pack [0x7],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x7],
pack [0x7],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x6],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x6],
pack [0x7]] [[],[]] [])),
(let baseCode := [ pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7],
pack [0x7]]; let ends := pivots (width 3) 31 baseCode; let startsPilot := (width 3) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 2 3 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 3) startsPilot baseCode [15, 16, 17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 12 (unpack 12 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H18
namespace LaneCover.Pivot.Shores.H18
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 68 69) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H18

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 18253611008 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 18522046464 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 68 69) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H18.gone occ
