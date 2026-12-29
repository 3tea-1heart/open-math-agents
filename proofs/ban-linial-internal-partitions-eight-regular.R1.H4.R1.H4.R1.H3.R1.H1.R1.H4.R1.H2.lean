import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
namespace LaneCover.Pivot.Shores.H12
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x574ca6b153ae5397594d62634ac60d512],
pack [0x71249215c904912471242a2a7e1428e00],
pack [0x73259295492499266d252b2b6e54a9d53],
pack [0x4cda6d6a36db66d980dad4d489ab560a4]]; let ends := pivots (width 131) 15 baseCode; let startsPilot := (width 131) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 131 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 131) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x1972c002008006d04807bf61e3]; let hi := pack [0x3d7ef802e1785c6c4b6cfbf63e7]; Veto.mk 106 [(inflate 106 36 (lo) [ pack [0x4fa3c0fcd],
pack [0x4481c0000],
pack [0x4499c0000],
pack [0x0]]),(inflate 106 36 (lo) [ pack [0xbb7e3ffff],
pack [0xfffffffff],
pack [0xbb7e0f3c0],
pack [0x0]]),(inflate 106 30 (hi &&& lo) [ pack [0x300000],
pack [0x3ffff],
pack [0x3ffc0000],
pack [0x0]]),(inflate 106 30 (hi &&& lo) [ pack [0x3cf3f],
pack [0x3fffffff],
pack [0x9333cff],
pack [0x0]])] (minus hi lo) [[0xb078140,0x48000a0,0xd8001e0,0x0],[0xf1f87e7f,0x0,0x0,0x0],[0x2da2a9e5,0xffdc47ff,0x2dbff9fa,0x0],[0xfe49178b,0xf240061f,0x3ff805,0x0],[0x3bb801,0xdbff9e0,0xf258061f,0x0],[0xf27ffe1e,0x3ff81e,0xffe7ffff,0x0],[0xd6d446b0,0xfb63bf5f,0xdfffffe0,0x0]] [0, 64, 68, 79, 80, 81, 82, 84, 85, 89, 105, 109, 114, 119]) (Trim.mk 38 [[ pack [0x3bef7bc1fe],
pack [0x51ad60000],
pack [0x3fffffc1fe],
pack [0x388529c1fe],
pack [0x388529c1fe]],[ pack [0x3c95ade3ff],
pack [0x10a521000],
pack [0x3fffffffff],
pack [0x388529c3ff],
pack [0x388529c3ff]]] (inflate 38 17 (pack [0x77ad63c00]) [ pack [0x1ffff],
pack [0x1ffff],
pack [0x1c6dc],
pack [0x17fff],
pack [0x1effe],
pack [0x5ff5],
pack [0x0],
pack [0x1ffff]]) [[],[]] [])),
(let baseCode := [ pack [0xaa6468b31549a510295531a2b54cdcbdb6d152a64e5ada455a2aa2b54cdb5554c8d166256a991a2f2a4ca929c72a3969c52a292aa71271ca8aa9c49c72a2aa71271ca8aa310c6a516358a3458a358d1618d45554],
pack [0x992ab3315dc937724bcc959983259b635cccc192cdb1ae672998998325526732556662b9e64aacce4c893224a84c8024a84c803912a12a132e44a84a84cb912a12a132e4aa2a9cccd4355583555856665538e3f9],
pack [0x89202221550db5436b4491889124d92956c448926c94ab4f1889889124fbc612404442a1a248088a480920248248106482481078920920920e24824824838920920920e2a0a8384441104111041104445071c770],
pack [0xf6d7ddc6a6124984947b69776eda16d6a0bbb76d0b6b5044e776776eda0078edafbb8d4e3db5f773b76eddbb7db76dbb7db76da76df6df6dc9db7db7db7276df6df6dc9d5f57c73bbeefbeeefbeefbb8af8e384e]]; let ends := pivots (width 672) 15 baseCode; let startsPilot := (width 672) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 672 startsPilot (fun x => ([ pack [0xc1000],
pack [0xc1000],
pack [0x80000],
pack [0x41000],
pack [0x0],
pack [0x41000],
pack [0x80000],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 672) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0xb4155bffdf902e82dafdd05b5f2f76198100777b803aa0000007aa005fea005e75eac01d7a8c19c818b58800aaa82aaa000003fe0]; let hi := pack [0x1015516800002e02dafdc05b5f2f72198000777b003aa0000001aa004cea0049356a00556a8018c004a50000aaa82aaa000005dc0]; Veto.mk 422 [(inflate 422 180 (lo) [ pack [0x48007be2800007aa00001fff02c0f017060600fe0e],
pack [0x181302c000000000000000],
pack [0x2f94000001d001d0020fff7f81302c000000000000000],
pack [0xd0697ff8400040000410008000000210d08c9c9800111]]),(inflate 422 180 (lo) [ pack [0x502d555000d000d000000001c3f87e10f18edc9800199],
pack [0xd07d7ff841d041d00410008042c85210f18edc0000088],
pack [0x502d5550004000400000000181302e10d08c9c9800111],
pack [0x2f828007be2fbe2ffbefff7e3c0781ef0e712367ffe66]]),(inflate 422 130 (hi &&& lo) [ pack [0x158006400c8001b77a80000000000e1c0],
pack [0x2a00010002000048857ffffffffffffff],
pack [0x3fffffffffffffffff800000000000000],
pack [0x0]]),(inflate 422 130 (hi &&& lo) [ pack [0x2a821004200880d98d202088005081012],
pack [0x3ffde8bbd1777fffffbc3cff775ffffdb],
pack [0x3f831806300cc1ffff9c1c77770f7efc9],
pack [0x7400e8000000043c30088a000024]])] (minus hi lo) [[0x0,0x0,0x0,0x0],[0xf,0x0,0x0,0x0],[0xf,0xf,0x0,0x0],[0x0,0xf,0xf,0x0],[0x0,0x0,0xf,0x0],[0x0,0x0,0x0,0xf],[0x0,0xf,0x0,0x0]] [80]) (Trim.mk 238 [[ pack [0x3fde7fffffffffbfffe000fffbffffffffffffffffffffaf76dedbf7ff00],
pack [0x200000000003010000000000000000000000000000050992324611000],
pack [0x3fd67fffffffffbfffe000fffbfffffffffffffffffffffffffffff7ff00],
pack [0x3ffcffffffffff8fefe000fffbffffffffffffffffffffa966dcdb9eef00],
pack [0x3fd47fffffffff8fefe000fffbffffffffffffffffffffa966dcdb96ef00]],[ pack [0x3fdf7fffffffffcfeffebdfffffffffffffffffffffffff9effdff9eef3f],
pack [0x200000000003010015200000000000000000000000000100200691000],
pack [0x3fd77fffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3ffdffffffffffcfeffeadffffffffffffffffffffffffa966dcdb96ef3f],
pack [0x3fd57fffffffffcfeffeadffffffffffffffffffffffffa966dcdb96ef3f]]] (inflate 238 31 (pack [0x2a800000000030100152000000000000000000000000569923246910c0]) [ pack [0x7fffffff],
pack [0x7fffffff],
pack [0x6fe86678],
pack [0x7ff45574],
pack [0x6fffffff],
pack [0x37b2bbde],
pack [0x780dccbd],
pack [0x78700000],
pack [0x7fffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x72a71db772a76ddca9e76ddca9db772b6ddb7729a6562a75ca72ea532b153ae5397529deb77addb772b6dddddeb77777adc7bbbbd6eeeef5bcf7777adddddebefdddde9a6daab71db76ae5aef5bb6ee56dbbb9bd4eee6f53877737a9ddcdea78eee6f53bb9bd6dbbb9bd34db156e3b4ed5ca5db772a77777adc7bb9bd4e12deee6eeef488b7bb9bbbbd384476ddca9ddddeb79eee6f53c444b7bb9bbbbd3c6676ddca9ddddeb69eee6f53444664d1958a9d729cba94db556e3b6ed5cb5b6aadc76ddab96b6c55b8ed3b57296d8ab71da76ae5290ad5aa93595899589532b132b136d5236d5336d536d529b6291b6299b629b62948862221998a5555555553b57,0x44a95dcbaa9d729cbaaea66acd5937cecaee5d4aee5d49342bb975684252bb9752a4caee5d5b52eeaee5d5f78425352eeaee5d4a9a66f9db4f57dbe765772eada9771772eadb42129a9771772ea549337ceda3abe5f3b305772eada9775772eafbea5dc5dcbab6de461266aec6dcb2b454dcb372cd4985e254cf12a675aad568aa9d729cba9532b4554eb94e5d4a995a2aa75ca72ea54cd59ab3763dab4555a2adbbd3bd3b6ee54ef4ef4edbb953bd3bd6ef4edbb94a9dab954ed5cb2b153ae5397529576ddca9db7],
pack [0xdb46d555db455576d1b55576d1555db549555db5d49d56df6ddb72e64eab6fb6edb973b766dd9555db5496f6b745bdadd1b2ded6e8b7b5ba365bdadd16f6b75496f6b75d575d7df7cdf76e7dbb2aabb6a92ded6e8b7b5ba365bdadd16f6b746cb7b5ba2ded6ea92ded6ebaaebafbef9beedcf555db45bdadd1b2ded6e8d9bb37b37b5baeeecdecded6eb67755576d16f6b746cb7b5ba36776ecdecded6eb67755576d16f6b7474b7b5ba3a77776e92755b7db76dcb9aebafbef9beedcf5d75f7df37ddb9ebaebefbe6fbb73d75d7df7cdf76e7f57f57da4f27552755ea4eaa4eaabaebabaebabaeabaeb55d75d5d75d5d755d75aee73bb9ddcd7befbefbeefbb,0x5c9b3d7ae5b7db76dcab92d95b2baf7ba9ebd729ebd72dada7af5ceb5b5a7af5cae659ebd73b39eb1ebd73b6b5b5b39eb1ebd72b932def7766ef67bdd4f5eb9d9cf58f5eb9db5adad9cf58f5eb95c996f7bbb377b3deebe4f5eb9d9cf58f5eb9db673d63d7ae76dba2db558155bb6a7332bb6aedadccb9ee4d9f726cfd7ebce665b7db76dc8c967332dbedbb6e464b39996df6ddb72325b2b656def7e73333999b76eb6eaaabb68dbadbaaaaeda36eb6ecdbaaaaedaf77ddbfbbeede4eab6fb6edb973ed5576d1555],
pack [0x490410004104001241040010410000104100104900004010040c248000200802061240490104100001241241490490526482482920920a4c9049052412408324124105438104110444ce920208200002482482920920a4c90490524124149920920a482481064824820a8702082208899d0410004904905264824829338920920920cce24824824824e6410400124124149920920a4e64e24824824824e6410400124124141920920a0e66648324000100401030a8702082208899d50e04104411133aa1c082088222675438104110444cec7ec7e809d24012401c248024802a1c32a1c32a1c2a1c2150e1950e1950e150e10cce7333999871c71c71c0222,0x5099081020010040100092414829221088408108408109252102042a5252102042864840810b084084081153a52530840840810a1b2442114e221108442040858420420408a9d2929842042040850d922108a7110884224c2040858420420408a9e1081081022a708e9244154c89221110892224890c91484c9a4264d168b42220010040100492111000802008024908880040100401248290525294a11110888924824820820009209208208002482480920820800e01113700889a48000200802061c4104001041],
pack [0xffb71fbeffb7efbfedc7efbfedfbeffbeffbeff9e76feffbfeffbc3bb7f7fdff7fde1ddbb76edfbeffbefdbedba76fb6e9c3b7db74edf6dd3876fb6e9dbedbb6ddbedb9e6bc6efbeefbb830eddbf7dff7dfb7db74edf6dd3876fb6e9dbedba70edf6dd3b7db76dbb7db73cd78ddf7ddf77061fbeffb76fb6e9c3b7db74e1276df6df6dc889db7db7db738447efbfeddbedba70edf6dd384449db7db7db738447efbfeddbedba78edf6dd3c44444f1dbfbfeffbfef0ed78ddf7ddf77061af1bbefbbeee0c35e377df77ddc186bc6efbeefbb830800800e361dbf9dbf933b7f3b7f35e3235e3235e335e339af191af191af19af19c8842221110e4d34d34d37ddc,0x6165f7efdbfeffbfef3f6d62ac553def4fbf7ecfbf7ec9363efdfb4c6263efdfb309afbf7ed2f7bf7bf7eca4c6262f7bf7bf7ecc24d7bdea45ddeef7a7dfbf697bdfbdfbf652631317bdfbdfbf66126bdef522eef77bd387dfbf697bdfbdfbf6525ef7ef7efd949f4312662aa6f6d3eeecf6d3db4a134e50b2628593108847dddbfeffbfef3b6beeedff7fdff79db5f776ffbfeffbcedac558ab6318beeedf776dbb73b73f7dff6edcedcfdf7fdbb73b76edcfdf7fc9beee04df7703b7f7fdff7fde1d37efbfedfbe]]; let ends := pivots (width 3651) 15 baseCode; let startsPilot := (width 3651) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3651 startsPilot (fun x => ([ pack [0x5c7bd3d47aa3f87c7f3000091000009106dc3dc3f8380029ffc0],
pack [0x5c7bd3d47aa3f87c7f3000091012200012dc9dc9f8381480ffc0],
pack [0x1830d0d01a00f8407a300001100220110000a5ca7818048923c0],
pack [0x5c5b030460a3383c7530000810102081161c000b982810a11c40],
pack [0x18100000000278007a300009101220911444a84aa00014a96480],
pack [0x4409010420a1003c050000000000000000cc18c1e0000000ed80],
pack [0x62d2d45a80c0540a0000090012009016d0bd0000301428d200],
pack [0x446bd3d07a018068050000000000000000000000000000000000],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 3651) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0xc00000001800000006200400000163636008000000000210000000004200000000413210040180300b001030060160200a02e0a0271000020000a8000000052c0009ac002fe02c0260b017f000276de7df804fe01100000000010140000000100b402b77cfbf4018270182fe20064d0065fc0403b27fdf103f8880000000402b77cfbf4018270182fe20064d0065fc0403b27fdf103f88800000006a001001410fe02821ff240902b2f20502a1fff05404000a43f801487ff842210afff8004b0100b1fc20163fffff84a0000000088100000000024880000000440800000000124400000003bf7ef084108421004409204804012409204804012a8c2108000,0x6f32842000000032f3bf784223204250843cc0000f2a11180000003000007909422000000864980000003000007909422000000864a98000000]; let hi := pack [0x831e06fbf063c0dfc38979201e5e68c0c0c04000f2348f9080072291f200008081e00c549b0ec0000000000000000000000000000000000000000000000000090623000000006908c000000031a88000000000016c2020862192e00000000000db00000000000bba6c8980001d76992300003d9b44d8020c000104c6000038000000000bba6c8980001d76992300003d9b44d8020c000104c600003800000cc005019800a011be6f94c01f8fc5a000000003300140660028001bcde650000000018800a0310014000000000000000072e7b6d08557d904c600003b973db6842abec826300001c00000400200142009944c926bba29944c926bba280000000000,0x408008040d00084001ac10d50c2018003c00000084003c0b7e0f781b80b018835c7bd338003c0b7e0f781b80b018835c7bd33800600009f]; let ij := (mergePlanes (inflate 2507 635 (minus lo hi) (lookup2 635 3 272 4 [ pack [0x7],
pack [0x2],
pack [0x2],
pack [0x5],
pack [0x6],
pack [0x4],
pack [0x6],
pack [0x1]] [ pack [0xa],
pack [0x0],
pack [0x0],
pack [0xf],
pack [0x7],
pack [0xc],
pack [0x7],
pack [0x0]] [ pack [0x558640000c41748fa203e8803f9555fa600003815c70fe387f2ffffe1fc7bfffff1c3f8e1fcbfffe1e1fffff8e1fc70fe5ffff0f003f8ff00980bf301fc7f380bf300fe1fccffefdfb55557fffffff0],
pack [0x57df5aaafffb748fa203e8803f9555fa60000381fc4118208c23daec4bfd536d761046082308fd7c4be9b6bb08230411847ebe25ffdbf6facdd6b7bfedfb77d6b7bff5febddebefdfb55557fffffff0]] [ pack [0xfffffffffffff8fc90003c000920000002480000064000060000083fffffffffffff],
pack [0xfffffffffffffa0125554155524aaad55492aaa84191a1188d08f200000000000000]])) (inflate 2507 633 (minus hi lo) (lookup2 633 7 158 12 [ pack [0x5b],
pack [0x40],
pack [0xa],
pack [0x0],
pack [0x7f],
pack [0x38],
pack [0x48],
pack [0x7]] [ pack [0xf06],
pack [0xb94],
pack [0xeeb],
pack [0x0],
pack [0xcdd],
pack [0x468],
pack [0x40],
pack [0xb97]] [ pack [0x1fffffffcc01e600fffa79803cc01fff4fc066000cc1e3ffffffffffffffffdadfffffffffff09f009f00be000089f8c9fccbf8c040239833e61bc08f61bc130e227f00011c44ff9013f10870a739f3],
pack [0x1fffcd2fff01fe91fffa7fffffffffffff001e8ff3fe77f9efff08841213ffbffcbd7dfc01ff01a001e003e000077a737e337e73fb01c66031902807090380c0e00000000ffbb006feff108709ce7ce],
pack [0x1fffcd2fff01fe91fffa7fe03fd23fff4f001e8803d267f9efff08841213ffbff0182ca800158008c08cc158c048008c08cc158c048e381012080a38f0c1273800000c809000001901319ce0ce73833]] [ pack [0x3fc00007ca9001f2a401ffff0000513ffff649],
pack [0x3c01870ff9e1c3fe7e2333000002fc00008db],
pack [0x1c4787873569e1cd5a19ccc80000000000016d],
pack [0x6000000009100000000]]))); let yx := (inflate 2507 633 (minus hi lo) [ pack [0x18dc0000000000036521000000006ca42000000000000b8e78a00000000e000040e9830388c0080085000c00180080085000c0018000081040008000410c000407860030080f0c0063510820842082],
pack [0x1e6207b0c000000049a848000000093509000000000000618c050cc61b1b10001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe081070c064300200020082000000200020082000000000000208000020800002004100000400820003310810842042],
pack [0x0],
pack [0x1e6fc7bc3f199e93bffabfe333d277ff57061e88c3d206f9ef070dce1f3b3abdfcbd7dfc01ffe1ace1ecf3fce86e1ace1ecf3fce86cf3d1a3bcf3f3cfcf3f7bcfa27fed0d9f44ffda1bfdef7ef7bdfb],
pack [0x1ff03ff300e6616c0005001ccc2d8000a0f9e1773c2df806107ffffffffff5ca4000000000007607360334073fb7607360334073fb71c76ed9d755c70d3458c71ffff37f6e3fffe6fec06318318c60c],
pack [0x1fe007bf0c1fe6028000a183fcc0500014078600f0c06200000f0ffe1ffbfa98c0000000000016031603040317916031603040317930c366d85154c30514484307fff12f260fffe25e71318818c6206],
pack [0xfc000f30018917ffa5e6003122fff4b001888031205f9ef800000000000253fffffffffff89f8c9fccbf8c0489f8c9fccbf8c048e38912628aa38f2cba738e0000c8091c00019010e8c67c6319f1]]); Veto.mk 2507 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x6,0x6,0x0],[0x7,0x6,0x6,0x0],[0x1,0x1,0x0,0x6],[0x2,0x1,0x1,0x0],[0x0,0x6,0x1,0x0],[0x1,0x0,0x6,0x1],[0x6,0x1,0x0,0x6]] [59, 80]) (let caps := (lookup2 1236 1 239 14 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x438],
pack [0x488],
pack [0xc08],
pack [0x8b6],
pack [0x0],
pack [0x3c53],
pack [0x2dca],
pack [0x54b],
pack [0x3ab5],
pack [0x1]] [ pack [0x8000e7e7fbe00000000010000000000000040000000000013000020000000000001f5006aa68c072aa9801dfbfbfff80000000800000010000000034880a4400a522910f000000000000000000003b9cb940054a45221c000000000000000491488000000000000000922910000040000000000010000000000080000000084c267e6a6a8093099cd4d501261338000000000000000003fffffff]] [ pack [0x82207807feffa0822ec00ffffc3fffffe3fff0000ff801ff0000000000],
pack [0x6a8e217bf800000f8e23000001b430cc89238700db8f07abe0f540006910],
pack [0x15f3e602baec5d90f3e24000000001001000204124002054040a80006910],
pack [0x4067800020020000cc00000038000001c000002000100002000000000]]); let marked := pack [0x4000000000001300000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1236 [caps.take 5,caps.drop 5] (inflate 1236 185 (pack [0x8000e7e7f8e00000000000000000000000000000000000000000000000000000001f5006aa688072aa8801dfbf9f0000000000000000000000000034880a4400a522910e000000000000000000003b9cb940054a45221c000000000000000491488000000000000000922910000000000000000000000000000000000000084c26706a6a8093099cd4d5012613380000000000000000000006910]) [ pack [0x1ffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffefefffffffffffdf77c27fe0fc24e9de067a38cf471e],
pack [0x1fffffffffffffffffeee397e1ee392d5b1c57526aea4dd],
pack [0x1ffefefffffffffffdfffffffffffffffffffffffffffff],
pack [0x71db81ffffe0e3a6ddd6fdffffffffffffbffff7ffffb],
pack [0x1d6dad64bb801adb77bbadcab772dc972e25cdc4b9b8977],
pack [0xfffff1a002ef5b6ee7ffff96effffffffff803ff007fef],
pack [0x17beffffffffffffff0000000000000001ffbbfff77ffe0],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1236 5 (marked) [ pack [0x1e],
pack [0x1],
pack [0x1e],
pack [0x0]]),(inflate 1236 5 (marked) [ pack [0x0],
pack [0x0],
pack [0x1f],
pack [0x0]])] (inflate 1236 5 (marked) [ pack [0x1e],
pack [0x1e],
pack [0x0],
pack [0x1e],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1]]))),
(let baseCode := [ pack [0x94e5ca55296a52d64b72e52a94b5296b21b5571a2c71a46ab6aae3458e348d5694b5aab8d1638d2355b5571a2c71a46ab4a5a94a5ddd4aabd7ad6b5afabb5d3744b7af5a94a55ad4badbd7ad4a52ad6a5d4daab8d1638d2355b5571a2c71a46ab6b5294a5d554b5ad7d5dad5aab55d36a52ad5ab5294b5a9575b6ad5a94a5ad4aba9b26c8ae9ba2ba574d92294a55d6a5294a52955ad6b5ad5d55534d2e9a5aad6a52d74ac96eb6c954a5ad5554a5a94a5ad6974d2d56b5296ba5643753642a52d6aaaa52d4a52d6aaaab5ad6b5564d2956b5aaba696aa96ab5ae95296b5aad74dad4a55ad4b555ad6a5aad6a52ad6a5aaad6b52d55554d249369a4d26d24da4,0x2d6b5ad6aab5294aa691a2d294a9a468b54a54a593554a5ea52d4cdd4a5296a94a52955348d16ad6ad6ba697294aab5b3f5ad6b5ab5a94a5ad6aaa574d4ad6345e95d2a5296b5a955aac9ba6d2e9ba696a5294b5ad56b529e4d915d37456d2ba6e9b245296a5294a5296b5ad6b5ab5a952b52ba572e52f5eb5ab56ba552b58d17a574aaa5296a66ea52af5296a94aad4b5ad9fad6b94a55ab5aa952d4ad4a5ad56d2ba6c96eb6c954a5ad6ad6a5a94a52d6b52e5ca5ebd6b56ad74aa56b1a2f4ae9554a52d4cdd4a55ea52d52955a96b5b3f5ad7294ab56b552a5a95a94b5aada574d90dd4d90a94b5ad5ad4b5294a5ad6a555294bbba972e5294a5d554b26c8,0x2da13ab5c5a55528206123892254aaa2211a516358a3458a358d16aa888469458d628d1628d6345aa962d6a962dd5a58d534b4d6252b1295a5b4271695756aa888469458d628d1628d6345aaa2211a516358a3458a358d16aa58b5aa58b7569631090d15894ac4a56252b21b525590ac8552aa2211a516358a3458a358d16aab214b50d11a444aa66a52a22a54a592aa99a94a912952964d52a66a52d4cdd4a912952a44a5294cd4a556476ad6ba553352955a2dab5ae9a52956b67eb568b6ad5a2dad6a22a52b23b5aa95a954a95ab58d17a55294b5aaa5294b5ad4aa5592ba56a54b5294a5ad6aac9ba6c952d4a5296b5a96457456d2b25648a52d4a5294a5,0xb4a75ae94a5ad6baed555294b54b52d55694f5b158da2c71a46abd5a54a7aa9bd52ed75b56ef52eb2c49a2c51a468b59624d1628d2345a8a28a285a54a955a9642b2c49a2c51a468b50b4a54a694a4ad6baad555294b54952d55694f5b158da2c71a46abd5a54a7aa93d52ed55b56cf526a949f2ab5658a58d34a2c6b1468b146b1a2ea7a8bcaad556ad08bdaef6be7aad756b5255d5ad6ab56bada9ebac2f422a92c72c49a516258a3558a348d17ad4eaa5922ad5ae96a5a6909d08aa4b14b12694589628d1628d2345cb52aa9640aa74e9eaed2b4225294aa888469458d628d1628d6345a8a2a962d8b6a4aa96b56a94b08cda4e6c4a5688a4a6b1295894ad,0xe244a34d1561152bab589b2b136569b756b52b56922ad2455d5aa555658a58d34a2c6b1468b146b1a2d559629634d28b1ac51a2c51ac68b55555a92a31aeaaaa854b55658a58d34a2c6b1468b146b1a2d5115445555462d756aacb14b1a69458d628d1628d6345a8a212aa8c5a316b525554b21a94eb5a555558912800a3169d44254b525590aab56a002d52d5420daeb2c49a2c51a468b59624d1628d2345a8a28a285a54a955a9642b2c49a2c51a468b50],
pack [0xafddbbddef7bdef7d6eeddeef7bdef7beb71c753e5753d4ed638ea7caea7a9daf7bd8e3a9f2ba9ea76b1c753e5753d4ed7bdef7bdb777bbb76ef7bdedddbdf6fd57eeddef7bddef7beb776ef7bdeef7bdf5b8e3a9f2ba9ea76b1c753e5753d4ed7bdef7bdbbb7bdef6eedeeddbbddf6f6e5deddbdef7bdef77d6f6edef7bdef7bbeb7edf99fb7ea7eefdbf75f7bdf77bdef7bdeeedef7bdeeedb6dfff7fb7deef7bdef7ddfadfadfaefbdef6db7bdef7bdef7bfdbef77bdef7beefd6fd6fd77def7b6dbdef7bdef7bbbbbdef7bdb7dbef77bdedbedf7b6f7bbdefbbef7bdeef7dbef7bddef7bdddef7bdeef7bdeef7bdeeef7bdef77777ffffffffffffffffff,0xef7bdef7b6adef7eb6f5bbdef7adbd6ef77bd3bdf6f77bdbbdec6ab93bdef76f7bdef75b7addeef7a77bedf6ef7bbb1aae4ef7bddbdef7bdef7bbab7db3a76a76cadf77def7bdeaddeefb7edf7fb7edf7bdef7bdef77bb77fdbf33f6fd4eb77edfb7eebef7bdef7bdef7bdef7bdeadef4e9d5beeeeddeddbbddbb7beece9da9db2b7dde9def6355c9deeddef76f7ba77bd8d57277b77bdddbdeeadef56f7bdef76b77edfadfadfaefbdef7ab7bdef7bdef7bdeddbbdbb77bb76f7dd9d3b53b656fbbd3bdec6ab93bddbbdeedef74ef7b1aae4ef6ef7bbb7bdd5bdeadef7bdeed6efdbf5bf5bf5df7bdef56f7bdef7bdef7bdddef7b6eef6eddef7bdbbb7bedf9,0x5beb7653b69b3d68b16f2ba9ea76a9a0b059b32bcaaa7caaa7a99aa682c166ccaf2aa9f2aa9ea66aef5b53af5b5b29dbc6ac334ee4e77273eb7d6eda6ceca6682c166ccaf2aa9f2aa9ea66a9a0b059b32bcaaa7caaa7a99abbd6d4ebd6d6ca76f5ef2cf3b939dc9cee4e7ef77333f79fbcde9a0b059b32bcaaa7caaa7a99abbbef3b77b777ddfe933bde955bd3bdf77addef7addef5ef7dbdeb77bdec6ab93addef5eb77bdef2677bdd2ab7a77beedbbdef75bbdebdefb7def76355c9d6ef7af5bbdef7955bde955bdeeaddbb3af4ebda9db2b5ef7bdeebdef7bdef56bddf77eef6efbdef7bdef7b6fb7edfbbef7bdef7bdef7ccfd4eb77eefdd7def7bdef7bd,0xb7a5ce6f5aceb5b614f75eb5ad79d6b776f4ed95cad3e5753d4edddbd7a76e93b5eac51ac68b5e5b25693e5553d4cd592b49f2aa9ea66abaebae9dbd7af5d6b6ca725693e5553d4cd53b7a5ce6f5aceb5b614f75eb5ad79d6b776f4ed95cad3e5753d4edddbd7a76e93b5eac51ac68b5e5b978dddb364ae4ad2766579554f9554f5336a76bb776f777edddb776ddde76eb6ca77333b29b5aad5b65695964e77769b25525693b32bcaaa6caaa7a99b2b4bbadb0a6b56d95a565939ddda6c95495a4eccaf2aa9b2aa9ea66cad2eeb6c29e3c58d814bb7765ef7a682c166ccaf2aa9f2aa9ea66abaeef5b56d6e666f5ad3af7b79bbbcdddc9ce35619a77273b939f,0xeb77ab49dce714e7653b9ae7733cfb6eca773acef3b9de773b29bdd364ae4ad2766579554f9554f53354d92b92b49d995e5553e5553d4cd5ddddb999eacdbeeebd7ad364ae4ad2766579554f9554f533546ad1ab777428d6ca66c95c95a4eccaf2aa9f2aa9ea66aba146ee851a146b7333d7bef6b4fbdbdd75dadde8d5a1469f428d7b7333f79b9d3a356b5eb746ad6bb25693e5553d4cd592b49f2aa9ea66abaebae9dbd7af5d6b6ca725693e5553d4cd53],
pack [0x869123118c6318c51e489188c6318c628f2aaaa412aa4a930555548255495260c631555520955254982aaaa412aa4a9306318c6312466222448c63189013146514348918c63118c628f2448c63188c631479555520955254982aaaa412aa4a9306318c6312026318c4809881023114640c08810318c6318c451e40818c6318c6228f28ca18a328a28c519060c631c66318c6318c098c6318c09041b486a33188c6318c518a3ca3c81c6318c4106318c6318c435198c46318c628c51e51e40e318c6208318c6318c62222318c63105198c46318828cc620c62318a318c63188c5198c63118c631118c63188c63188c631888c6318c44446d36db6da6d36db4da4,0x8c6318c620c10848db0acc98c636c2b324631a3146446312318ab121a318c40c6318c46d856648c634628cc48c6222ac4868c6310318c6318c62230519a3454880c146318c6318c1188a328c86a328cc6318c6318c4620635194314651450628ca320c18c6318c6318c6318c6318c18868d1828c4891891231020628c68d15220305188d18c55890d188918c40c6234631562434624631103188c18c60c6318c450628ca3ca3c81c6318c6306318c6318c63109123122462040c518d1a2a44060a311a318ab121a3112318818c468c62ac4868c48c622063118318c18c63188a0c519479479038c6318c60c6318c6318c621118c6248cc48918c631202628ca1,0x490920510809111d5aa09552549868755aa8089525149251495221a1d56aa022549452494525488688441a68441028caaa49514484624231092124202440a21d56aa02254945249452548868755aa8089525149251495221a211069a11040a32aa9254512118908c484620524311028814688755aa8089525149251495221a2205195a95525548dab318d8931a3146236acc63624c68c51918dab318ab121a3624c68d89318db566311b12634628c6d598c46c498d18a3318c455890d1b126346c498c6d89318d893188c1031a3468d152203060c63188c18c6318c60c114628c40c6318c6318c620a328c8318c6318c6318850c51450620c418318c6318c631,0x384b18f04218842054446084218310844749634aa56412aa4a93051c1a4b092d8609aaac2b3260c292b24128a4a9109495920945254884a28a28d1c1830910840a292b24128a4a9109a384b18f04218842054446084218310844749634aa56412aa4a93051c1a4b092d8609aaac2b3260c238384130d25525648112a4a2924a292a441cb0a2104c444884121048412b08840a24311028984c2430e12c30e8e1048692a92b24089525149251495220b09622102a3090c384b0c3a384121a4aa4ac90225494524945254882c2588840a88f1c3815462104e88421d56aa0225494524945254886a288844110486234421a6842a299514c908c5524a8a2423121188,0x958915926454586205121062420c42240a24304504c8a0991028d110d25525648112a4a2924a292a4434349549592044a928a4928a4a910d111121888084a888d18210d25525648112a4a2924a292a4436a49a924446a4b40a21a4aa4ac90225494524945254886a352488d493525a431118205309631f114515624d493525ac6a49824311028ad1a3524860846a490a292b24128a4a9109495920945254884a28a28d1c1830910840a292b24128a4a9109a],
pack [0x74e1c211084210840170e1088421084200bf7dff7fdff7fde7efbfeffbfeffbc8421fbeffbfeffbfef3f7dff7fdff7fde42108421d98422387084210eee210140ba70e1084211084200b8708421088421005fbeffbfeffbfef3f7dff7fdff7fde42108421ddc4210877710f1e221101583eef1e210842108440178f1084210842200a0282680a05a0340541e842118421084210b71084210b71c71268080a108842108406802802a234210871c421084210840405084421084203401401511a108438e210842108422222108421c4050844210e202843884221080d08421088405084211084211108421088421088421088842108444449a49249349a4926936,0x842108438f18c68eddf7710843b77ddc4421c210144421c210fddcdc210878842108476efbb888438420287084223f773708421e2108421084223c405c387fef6f101a1084210f110880a028080a0284210842108442c1840504d0140b5c1a0280a83d084210842108421084210f10c70e1e20370e10e1c21e3c420370e1ffbdbc4068e1087eee6e108e1087884238421fbb9b84384211e2108f1087884210845c1a02802802a234210843c42108421084218e1c21c3843c788406e1c3ff7b7880d1c210fddcdc211c210f108470843f773708708423c4211e210f10842108b834050050054468421087884210842108431110843b30870e108421ddc420282,0x3506a8ad6f36d1f7efdbfeffbfef4fdfeff77ffeffffeffffefffd3f7fbfddfffbffffbffffbfff48c779c4c7794562cbd71eeb50b9a85cd06a0d5bcdb515bf7fbfddfffbffffbffffbfff4fdfeff77ffeffffeffffefffd231de7131de5158b2f5c7bad42e6a17350b9a8aa84ed456a2b70fdfeff77ffeffffeffffefffd2228ac59cd99b6668ecc210eee21c2101a3b30843bb8870840510ecc210fddcdc3bb8870eee2109d984211ddc4384203766108477710e1080a10847eee6e1ddc4387771084eee210eee2108f160dc3870e1ffbdbc78842108f1084210878f1101a03583421084210843880a02a0d08421084210c41340b5c1a83507a10842108421,0x1e6d083c6308c628ab4478c631e118c4438dbeff7fbf7fdff7fde90f1c6d89b6c78f7df77ddc7863ffdff7ffff7ffedffeffbffffbfff6c30c30e0f1e3cd18c515bffdff7ffff7ffedc1e6d083c6308c628ab4478c631e118c4438dbeff7fbf7fdff7fde90f1c6d89b6c78f7df77ddc78621e0fae1fbffbffbfefffdffffdffffdfffb6d8c3eb844470fae3eb8fae4d88c515a84ed456de6f361879b618703eb8fdffdffdff7ffeffffeffffefffd3cda231455bcd861e6d861c0fae3f7ff7ff7fdfffbffffbffffbfff4f3688c515681060a2ab23eb870c63f7fbfddfffbffffbffffbfff4c308c779de509db8631c4c62c36561b2a1735eb8f75a85cd42e68,0xbeee3effbb586f9a8ad42f9a85f341d515a84fb5c776b8eed456e11fbffbffbfefffdffffdffffdfffa7effeffeffbfff7ffff7ffff7ffe9111142767f76c888e1e31fbffbffbfefffdffffdffffdfffa7d71f5c4447d72515bf7ff7ff7fdfffbffffbffffbfff4c3eb888fae3eb9284ed1e28abcda10c11861fbb8fae3eb9347d71e284ed456ce1c3eb8c78c47d718c3ffdff7ffff7ffedffeffbffffbfff6c30c30e0f1e3cd18c515bffdff7ffff7ffedc]]; let ends := pivots (width 9616) 15 baseCode; let startsPilot := (width 9616) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 9616 startsPilot (fun x => ([ pack [0x7ffcfffbfbffffffffcffb7f8fbfbfb3dd0fffbfeeafbfffff952fdfffbfffffc7fff3fffeffffffffffffffffffffffffffffffffffffffff77fffffdfffffffffffffffffffffff925fff6ffbbffffffffeda439fce7f33f705ffffffff207f8c7fffff981fe3fffffc90ffffffffffffffee80f703fffffffffff18f07387fffffff],
pack [0x7f9cfffbfbffffffedcf743ffeffbab3fedfe3efefefbffffbf7fe54ffbfffffc7fff3fff2dfffffffffffffffffffffffffffffffffffffff67bf7f75eeffbb7fedffedbffdf7df86da439fce7f33f705ff925fff6ffbbffffffffffffe3ffe414bffff8fff305ffffc7ff92fffffffc0f703ffffffeebeedeffebce70f8c78fffffff],
pack [0x13f03e18f8fb064fdfc07f077ffe15b01fc1dfff856c27bfffc7ff1f798fbe0783f0f1f83c74c800000000fc7e3ff1f9f3c7ed0f687bc80ffe00010105f87fe3fbc7f7a1f9f901ffb8fef009378fdcfb3e878fef009378fdcfb3e8780000048090420ffff1de3a607fff8df1b3e101fef79b3c8f79b3c8dbf1fb7cff1bf78dfb6c36d9f],
pack [0x7d7cc5fb2b07e9ba3e8f8f68f165bfb3e3da3c596fefb94f64f3d3cff7b777f9c77f33bfeeab347e3f0ff80000000e3e7cf8f471a38dc3f03f07f83fc002009c75b8da0e2e487e02d7196df1c044eb35c438f196df1c044eb35c438e0fffe37c680c00000220441f83af616c2c207e076a25cc32a25cc32c1e15a300608a3045b58b473],
pack [0x5170040b6842010a1e807424727405b01d091c9d016ca9b77fc53f1470070021837431ba0c24cb61657a7e62a4f4fd80451b23480c965c71c61049e1c813b0e4811b1032428b8e38fffffcfb73ddcd6ffadbffffcfb73ddcd6ffadba7075fffff98c741d7ffffe639c2bfffff5278619ff8ffffff8ffffc112100143ffffffff1ffffff],
pack [0x646c41f00201f9aa2b03fb7e83b1baa0fedfa0ec6eab10400032c0cb87b047d8440b0206ee2b59abfff3fb2bffe7f6c29fff63dafffefdf7cf737ecefcdde77f883f7dffd7bffffd81240336ccbb37effbff9240336ccbb37effbfffd3d87fcff9cfdcf61ff3fe7ef4f0ff9fff7d9c71ddf703fddf703fc66d68da9dce5ce72e1ffffff],
pack [0x2a8cfac0d1fcfe75c04c80598c0baa0320166302ea800604992524948a18d8ce448dd04952d52797cbfc8f97cbf9100780001aa4d52736aa90749ff03927f8000640005002c684126ec39ede3b78001605526c39ede3b78001605527fc07b8370181ff01ed0da00000001202459e6181804ef30004ef303182860562b5215a90dad1aa4],
pack [0x2e84fbe3fbfc7ef5f5cf8b5b8dce0513e2d6e373814416008062c18b8828a9370092c24590dab7fcd4b537fd95ca6ffd2f3f9fff1ed03f5d6177e6defdfd8f7ffeffaffffd37fbed7925bf66fdb3ffc8fbed125bf66fdb3ffc8fbed000000dc1b9ce00000670ce7000003686d0008000000001540000154000000000c60c6306036c348],
pack [0x1f90be0882880605000f040070012003c1001c004800bffbe6901a407038805e440bc205d0d33000000000000000000000000000000000000000010100020080000000000000000006da00090044000000006da00090044000000001ffffd23a4001f3fff88f100fff5fc8790adffffe3ff8feebff8fee87ffffffff18f18c780000000],
pack [0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]][x]?).getD 0) (groupPaths 7 (width 9616) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x766737bb7ff076f6dedb6db6997bf7ff83fbbdb6dadf400006f6ff7cde008082177bd7ef77bddef75fbf7ff83fbbb3b7fe0f6f7db7b6b3b7fe0f6f7b6fb6b3b5bdb6df7dbf7ef0100845ef77bddef75fbf7ff83fbbb3b7fe0f6f7db7b6b3b7fe0f6f7b6fb6b3b5bdb6df7dbf7ef0100845ed9e1bb6f6d9e197fb6f72d967b6f72d964ca8c0000000000d528000000004b4c02d4000000000c0ad000000004b6db61bedbdb67865fedbda6e59edbda6e5804cb500000000001ab4000000012db6d86db6c37b6fabfdb7b4da6bdb7b4da69bdbd6de0809020902097e00bdfbf7a4924000002f7efde924900001918c8cdb01990891221242244884903fffffff,0x2011400c00000000000000588030400134b3f2011400c00000000000000589f93480044600000000000000000006c080400090044a4aa47bc000040dfbc24a202460000000000000600000000000000000000040000000000000000000000000300001037ef08809253000000000000000000000200000000000000000000000000018000081bf7ef00b652500800000000000000000000547a3ed706d5c1bbdbd706d5c1bbdbeae0dabe0fdd706eeb836dd836d706ef6dd836d706ef6f6daf83f75c1bbae0db760d9d836f7bf7df7d3dc1fdf6db7dedb6defdf7bd82116f7b0422dfbfdfbde0888888992d580000db50c0003b339edeedff076f6dedb6c1580,0x9f409fffdef7fff7fbfdf86fd67efffefffefe003240800c00000000000000000440006000000000000000000680ac1871101001800000000000000000000000000018000018000000000000006800000000c4a000ff01490c03a00027e8309552ea0d43020607000000000000006040000000000f6db3b0c01a26040000000000f38007fd821f13a12d4018084c0a080c0002000002c013924d5000000002837000000000000006040000000000f6db3b0c01a26040000000000f38007fd821f13a12d4018084c0a080c0002000002c013924d5000000002833f20000c0800000000000000000026b0008064090000304000030400134b3f]; let hi := pack [0xe089840000009080800008040668000002400400001003925f90900012074343040000800800200082000000240044c000120800000004c000120800000004c020000000040810f82c21000800200082000000240044c000120800000004c000120800000004c020000000040810f82c2100261e40901261e6800908d26980908d269b35621bf98150072a905f305401b4b3852938db900a7305218b74029b48249e4024049879a00242591a60242591a78334a4e100dba98654862016ea6d2092790493c80905400484b25940484b25964242920f3c2bce2bce280f14204080a28bd773c508102028a2f5dc22e3171007e22f76add6db5dab75b6c00000000,0xdfe0836107180e10186638a7600fbf00cb400dfe0836107180e10186638a7606cb6f1801fbc0000fc00c000f66280d3934c76e38001401801e00f3d20014149a901ee4c03e08031e1fbc00007f401c1007d98d3b0007802001d98ad8c11f630fc7803cf4010513920a0fde00003fa00e0803ecc69ec0007c008001ecc56c608fb187e3c01e7200810de00000c27d80003f0030003d98a0680000028f80a3e000028f80a3e0000051f014160028f80147c0227c028f8000227c028f8000000505800a3e0051f0089f0227c0000000000c21a00000000000000000000684000006108204000020e0360360052a07e0020211c70044c21000000908080000810a38,0x60006000010000080402070029000000000100190d8f0360001f8803c1007198d38c1b0007800600063315c9f90900600ec7e06c0001f8803c1007198df007002c45878f06c000f000c000c6628440ee3116224e7f00fe16529c59c4581483680015920c243800fc019f800380069e000f000c000002004e062559e000f000c0000063f8027d00ac02d20e81c1b1d7e25210430089ed0e2c0db0233dee00011c0fc019f800380069e000f000c000002004e062559e000f000c0000063f8027d00ac02d20e81c1b1d7e25210430089ed0e2c0db0233dee00011c13fee3c3c78000007800600060011946c71f9bf29cc7cfb71a00fbf00cb400]; let ij := (mergePlanes (inflate 6085 2158 (minus lo hi) (lookup2 2158 7 356 6 [ pack [0x1c],
pack [0x73],
pack [0x10],
pack [0x6f],
pack [0x79],
pack [0x28],
pack [0x78],
pack [0x7]] [ pack [0x11],
pack [0x2],
pack [0x0],
pack [0x3f],
pack [0xd],
pack [0x3a],
pack [0xd],
pack [0x0]] [ pack [0xdffffe8df7fbf0082868e7d76fc5540039800011f7400003efc5540039800011f7400003ecc12000208800082200079d000055aaa81fb55503daaaa9008a5182c17ab98cd73b643cfbe6be4330b05ea3a735ce43e7df35f21944a2dd6f7bda1fdd44ee821def0000aabd24841146cee559ad74c8f9eaa1615cd69627f3d542c2aaf4d3233a98a2969eba3879e44a300600a014d3233a99d4f9ed16858e67cf6864ac72d8449c3cf3cf600c014029a6467533a9f3da2d0b1ccf9ed0c958e5b0893879e79fd71eeebe34377f186efe31fbf7bdfbeae5fbbaf8d0ddf8e1bbf1c7bf7d5c75c75dfc8bbf8c577f18a4905000a85145000a28a0000000000015000000,0x37efbfff3fe15ffffd5d1bfbf5bb],
pack [0xffec1000e0ca0ff023a0018007dd55c3377ff8e0001c277c07dd55c3377ff8e0001c277c03dd61bf2f88efcbe23bf61d000055aaa81fb55503daaaa9008a521c17f140301fc403c17f80f83c0e45fc501807f13c0bfc07c1e0b059fafffff88fff337e79fffe555e0000106844193000000020c351e20d4c0000061aa3c41a980004d3233a9818627eba38780001b0b616a4ecd3233a980051e1763530028f0b63a9800b339c3cf3c0616c2d49d9a646753000a3c2ec6a60051e16c7530016673879e780063edc3cbbb6fb7b6df6f60408020400639b70f2eedbfb6db7f6d840800cb0cb5edb6bdfbd97bf7b020d07fe0504107fa0820fed6aab924900ffffff,0x40f2607fffc03fffc0100003fff],
pack [0xc06ef68df7fbf0002020018007c55400310000000000000007c55400310000000000000000c12000208800082200061d000055aaa81fb55503daaaa9008a52101171610085160401db84204108445c50842145020edc2102088041daee7b989fd900ca001dc9555eaabd34ec555ffe80000241b04753038000010d848ea60700000cf3ef3ebe00038145ef87e221eccd99d53cf3ef3ebe2147518d0e010a3a8cd070080c0077c30c3fd99b33aa79e7de7d7c428ea31a1c02147519a0e0101800ef86187e5125fe828fefe000dfc001c7883b34028617fa0a3fbf80037f0007668050c50cefc3fdf8003bf000020d07fe0504107fa0820fed6aab924900000000,0x27cf3fff3fe15ffffd5d19986533]] [ pack [0xffb6f0505ffffffffffffffffffffffffffff8404202018320f0300000d0000340000000d0000000000000000],
pack [0x7ff0000000000000000000000000242521297effbf53000ffff03fffc0000ffff000000000000000],
pack [0xfffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 6085 1805 (minus hi lo) (lookup2 1805 7 552 25 [ pack [0x35],
pack [0x3e],
pack [0x4d],
pack [0x0],
pack [0x20],
pack [0x5f],
pack [0x20],
pack [0x5f]] [ pack [0x1432d6f],
pack [0x17131fa],
pack [0xdfc9cf],
pack [0x0],
pack [0x16e49f1],
pack [0x16bc603],
pack [0x1280103],
pack [0x943efc]] [ pack [0x1ffff9e78e000ee0300ffff8f801c0e1cee73c0300cc27fffffe8da71fb79fffe3ff99f8ff3ff3203dffdc1c4f87e33397ffe3ff99f8ff3ff3203dffdc1c4f87e3339671cf0c3ecfffe14f1ffce7f7ff07ed87f139fdffc1fb61fc7ccf3f0f003d83c0fe66da01fffc79f87e7cfee700ff7ffd336d0033060001de7803f1fcf7fffffbe3c00fc89523e48c7cf942150e98e9d2942e3ffffff04ffd8d7dd1eb3ba1bfcf034d37f3f034d37f3f71aebcffcfff41040f8841ff55d38fde71fa0d6564ca4cbcae0c7ae1887171673ff3ffb6e37abd577ab7dbbd5beaba5399f013e7c04f],
pack [0xffe0078118f00c00c3ffb0c0c1c2f80cc100c00c0901fffecffbc0bdff60181f807fff00fffffffb706fe3ff7ffffff8181f807fff00fffffffb706fe3ff7ffffffe1f4000067fefe0747fffbff7ff67ede7ffeffdffd9fb79fffff20000030d98c040000a0007839180727cf0000c3f2edd0005000c09ce7e000030fcbb74003fc00000c3c0850fbc3cf7ef02143ef9efde142e7fffffe007dd3d7dd7ebf320be4f0f7df7c3f0f7df7c3f61bcad99599640000e80010e55c30edc610a0de56ccaccbcae0c7ae18871716f7ff7feb6e37abd477aa6d3bd536acb1bba1437e850df],
pack [0x1fff87f80e00e3c0ccffff83fc01e19c27f0fc0cccf7ffffefc8e7fbd4ff8181f8079ff00fff3e3fffc0c004f87e33390181f8079ff00fff3e3fffc0c004f87e3339611c3c33e4ffcf1cf1ffce7f73f67e067ff39fdcfd9f819fff91303c0c33c00c3e0003a821f83f81e01800e308cfcff3d001d0503c03001c30433f3fcf4007fc83030cff481d2074c4081b246c9189122050e3fffffefb0054b82590a3540ee79034d37ccf034d37ccfe98c2c994996e2f80ec7810e50000ec0010fcc71e7fe7ffe80427e084fd05063265264f3f3389c4b7aae65bd573608a08813d0204f40]] [ pack [0x9ffe3fdfe007fc4af8403278fcc12be10eebe3ffc5bb9a0dfff4600038ff60fffcff55297b6be1f4ee6e559683f19189092244912465280400a20840014085441130b30a00],
pack [0x8060d0f0e000184fbfe3be9f333d7eff80d87cc0344261f3a00b7fffc7007f0003ffcff781de078ffffff48280377d88bfe21ff104410914c6220852914000440110910800],
pack [0x7fa17ffb7fffe40546bc4407000f951af1101c003e027bf200007f0001007f000109f000160059fc00000ffffff8808f0003c001e025280400802940040297651171f71e00],
pack [0xffa07fe1b6d864400017ca87033c40005f2a1c0cf1c00000000b00ffc40b00ffc40ff521074a198c0000400000099170093c049e110a500000495280028528000000000000],
pack [0x8014400003b04100011830028104000460c00a04600040008000020080000200000c6831a6000000000000000000000000000020000000010000000000000000000000]]))); let yx := (inflate 6085 1805 (minus hi lo) (lookup2 1805 31 21 5 [ pack [0x74733300],
pack [0x2c6ef6e1],
pack [0x64d109ff],
pack [0x13000000],
pack [0x43d87c89],
pack [0x6a2f2db6],
pack [0x4b602d98],
pack [0x3497d265]] [ pack [0x1a],
pack [0x7],
pack [0x2],
pack [0x1d],
pack [0x13],
pack [0x18],
pack [0x10],
pack [0xf]] [ pack [0x9c261870e0011fccf23e17c7fffffe3dd9c3fccf3a58e007c2899850b7071f03e609f8cc31d3203831e00033798f003f1f03e609f8cc31d3203831e00033798f003f8030f30301e31080820002d4c7861d846000b531e187611804ceccf3cfcc278f5d9965fe678f97e7fddfc15bbf38ae1dffb66fccf9b2602d9cfce2b87cce9ff4dcf3f2366cd9b363b66c47b11edfedd8040e13c3112fb7da757df78a132c164f00b7f603f00b7f603f0010010010014de471ae4ef051c000cc000017ac388b888dbebc5be7884080b9c45c455c2609efff83c40fc1e207fffdfe1c3c3870f0],
pack [0x11c387e00e00e3f0cfe7e583ff03fffc27f0ff0cfce7e7ffff0043f104bff0700660000cc0e2003d7cd80000c866388070700660000cc0e2003d7cd80000c866388000083c33801b0118b82004000010201800010000040806000033f0fc3cff1a78ffc0070fa780fe87e0ffffe73bfc7d1fd333c6503c03261cf1cff1344fcced0f8f0f3fe76eddbb76ff6edb806e0000003f9101202000fb7df7e3800540ddbc5b181f8093c881f8093c8acf587117116b2fb8e57b10fafffff3fffffe800070070324f43a47877bfc090bc4bc5e3dbf710ba7c7ffd3e3ffc30e2000303000c0c],
pack [0x1e5fe1800e17c0cf33f03f9000f0231e000130f33f0001e0010c8800bf4b60f8e39989f833301223d23002400300108840f8e39989f833301223d23002400300108840600c0cc082400000830000000001800020000000006000084b32300c33cda48c4266827987f39000022030844f3b2edb0045603006099810633ce0b867311f03030cf1bf6cfdb3f3b66cb802e0000001fbfe00000038f45a7700007f3cdbe1b1d2b01fbc0d2b01fbc0530008e00e000000000000011810f1421ef7fb8c5f89f883f1ff879ff7ffffffffffffee842977fcf1e24e78f125f7fd778f2fde3cbf],
pack [0x20000108300000002110000000000000000000000060000000000d0300001c00600000c00000100000000000000000001c00600000c000001000000000000000000e000000300ce030700318033800600010c600ce00180004000e0c030c05bf8c48004048628c00600e63f043301324c0332400000044060c18c04c1308cc9530c0c3003f6cfdb3f3b66cfdb3f6c76cd972e02dfdffdff45a7645a6e1222cb24fd2b2c1837d2b2c1837df718bf13f11bffff17ffef8a62f0031e00ffb0c5789788130bc0187807f7f463ba3ba0d1cc663048519b2428cd98617558b0bd62c2f],
pack [0x5fe001800000000001bfb0000000000001000000000160010c0000bd030000000000000000000010000c00400000338000000000000000000010000c004000003380114000004e00004483fca5000000000381294000000000e0480200000005a4cc400002480280000002203000001324d900050000000000000000401064001500000001c08102040c408102040818810204003fffffc703850838510021000649034d2000f034d2000f20940d00500640e00e86010641c00e8c010004a06802803c0e0078600800000a400400b2e33098037a3ff1bd1ffa4908aa14342850d0]] [ pack [0x306de],
pack [0x1b0000],
pack [0x1]])); Veto.mk 6085 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x5c,0xa0,0xa0,0x5f],[0xff,0xff,0xff,0x0],[0xa0,0x5f,0x53,0xa8],[0x23,0x5c,0x0,0x7],[0x0,0xf3,0x0,0x5c],[0x10,0xc,0xaf,0x0],[0x0,0xa3,0x5c,0xa3]] [24, 45, 59, 62, 113]) (let caps := (lookup2 2114 3 340 17 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x180c],
pack [0x9a],
pack [0x46],
pack [0x58df],
pack [0x0],
pack [0x1b2e6],
pack [0x18450],
pack [0x12026],
pack [0xfff6],
pack [0x20]] [ pack [0x7ffe8000000000fff67ffed0480020010783c3f8ffff40000000002e3c71dd60e0db19c37fff000001fff800000c5b9fff000001db3767bf9408087b5df01167ffc000007ffe00000316e7ffc0000076cdd9efe502021ed77c04598ffffe0000000000034731df7eeffc00100000ef7eeffc00100000e6afffa000000001293b57ff7fffdfffc000007ffd0402080807fe00000000dc79c5fffdffffe8801100403ff800000000371e717ffffff7ffd001000401ffff820880082200210000e92e4ad295de013c042410f0209040200206117c2a2084842400fc95510424212007e4a5fc08113e08223e10121f10240bf842407c44801deef1fa47e9c01ff,0x1ffff7fff48000000],
pack [0x4200003c48622182003400000d34a49a923005009020001e5a50294280011008a9010db1b076003cdbb40000e499202202001c93240200348505ead2c608ff3196000f36ed00003926480880800724c900800d21417ab4b1823fcc65920000144840210200008ca0000000093bc40836000000093bc4083610000faea15a84016c087ff8fbb6700d384c0000564924a4800018c40442100a61a3eee74002ac3118c4000065940a50840298a0fba7fc80070c3010c401fffdab8e96ae3a57feb03edbe6fdbdfe1098215279208a49e4afc0b5619ffeafcf487a420fcdf57e7a43d2107e6ff839a9301a93301b9328096b61f06e6520256d87fbbb0afc2bfc39ff,0xfbf8c0006a485121]] [ pack [0x1487433800c04f81c027c0e36738fa3c03f4781036203bffdafff7e71018c00078000f1ffe3f00000000],
pack [0x68004207ff038fffe1c7fff80109f83001f0480000cc0700000008131046000b0001601ffe3f00000fff],
pack [0xfab0001280040003e00001f080001593c02b2781f891023ff0000000000a0000400008000000000210000],
pack [0xd7c0000080040000000000000014ba6c4014d900b74cc0f11000000000000000000000000000000000000],
pack [0x8400000000000000000000000000000000000000000000000000000000]]); let marked := pack [0x340000000000000000000000000000000000000000000880000db1903600000000000000000000000000000000003401000000000040000200000000000000000000000000000000000d004000000000100000800000000000000000000000000000000000000600000000000000060000000000000000000063000000100000000000000000000000000000000000000000010000000000000000000000000000000000022000000000000000808820800082000200000e92e4ad29540000000000000000000000004116c000000000000b494000000000005a4a000000000000000000000000000000000000000000000000001c01ff,0x400000000000]; Trim.mk 2114 [caps.take 5,caps.drop 5] (inflate 2114 1418 (pack [0xfff8003ffffffffff00098001bffffffffef87c3c070001ffffffffffd1c38e229f1f24e63c8003fffffe000ffffff3a46001fffffe24c898407ff7f784a20fee9800ffffff8003fffffce918007fffff893226101ffdfde12883fba6700001fffffffffffcb8ce20811003ffffffff10811003ffffffff195000fffffffffed6c4a9cf8fbb6400ffffff8007fffffffff801ffffffff23863a3eee44003fffffffffc007ffffffffc8e18e8fba5dc8007ffffffffe06007df7fff7dfffdfffff16d1b52d6aa1fec3fbffff0fdffffffffffbee93ffffffffffff4b6bfffffffffffa5b5f83f7eec1f7ddc1efede0efdbff07bdbf83bb7fffbbbeaffabe3fe00,0x2fbf88000ffffffff]) [ pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3feffffffffffffffffffffbf5bffffffffffffe3fffffffffff8effffddfffffffffffffefffffbfcffffffbffffffffffffffffefffffbfcffffffbffffffffffffffffc5ff923ffca7fe48fff29fffffffffff833ffff9fffffefffffffebcffffff7fad3ff9fffffffe7afffffff7f9cbfffffffffff3fbfffffc6380c6063838e3c0fbfefbfdff8780320e078f826107f6e0711871841fdb81c461c7ffffdfdb7fff7feaf87ff03ff021f834e69dd2],
pack [0x3fffffffffffffffffffffffffffffffffffffe1fffffffffffffffffffdffffffffffffffffffffffffffffdfdeffffffffffffffffffffffffffffdfdeffffffffffffebfffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffff77ffffffffbffffffffffffff77ffffffffdffffffc6380fffff318187269a387ffb8f007efdfecd01de7c711a840e3fb6a74c6a1038feda9d3436ff7fffde3f8f1f8fffeffd5fd1c76add5b69],
pack [0x3feffffdfbf7efd7bf3cfcf3f5fdf7b67ed9e3e17efef3fbcfd7dfffffddfffffdfbfff9fef7fff3eeffffffbffefffffdfbfff9fef7fff3eeffffffbffeff7f79fde7fca85e4f23e57e793c8f95f9fffff7ffdfd83fffff9bf3f9efefb2fecbcffe7fe7f253ff9fbef1fbc7afff9ffe7f14bfffffffcfff3fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x38fdffeeffbf7f7ffb9fefde7facfdd3f79ffbffffff7fff7bff40f6231f870f0f870f611f0e1e3360f3e258d91f870f0f870f611f0e1e3360f3e258d9ffffffbfffcfdbfffff67effffffd9fbff8ffffffffffffc07ffffffffff77fbcfef7ffffffff77fffff5ffb3feeffffffffff77c0080fffdfff7fdfdbfffdbfffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffbff7ff],
pack [0x3d9607031d8c70a8c0c7631c2bebedeff7bf7f7fc3031d8c70ac713e09fe1c70ee8c70ee9718e1dd5f3bdfbf7fff1c70ee8c70ee9718e1dd5f3bdfbf7fffa1818ec6387777a1b6fddfbf86dbf77efeb0c31d8c72b7cf8768e70ec755f7dfef7ff211d11cafbc0260e18ec639530c7631caeb7d57e1863b18e572940b2940bf87fffcb5495ee1ff00f8ff807fcfff9f364ae7a11d08fff2ab9e847423ffca91b6dadadb5fbffff72577fffeffe5bd97b2ea7],
pack [0x3f97b7fffffffff8f6f7fbdfbfeb7f7fbdfffc1fc3dbdfef7effffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7feffffffdffbfff030da63696fec780464cd36b0986d31b4b18dacda5dafb475df7fbdfff0c3698da5fbfb37f061b4c6d2f5ffff5ffff5fffffffffffdd775fffbb6fffd7fffabfffffffffffffffffffffffffffffffefffe15b6ffff22affbfffc953ff36ff0fe1ff],
pack [0x37ef92b6b75addfaffffffffffffadedd7b77fffffffffffffffffbfffffaaddbbffffffbfffffffffcd6d5ff5b7aaddbbffffffbfffffffffcd6d5ff5b71ffffffffffffffffffffffffffffffffffffffffffffffff7fff7bfefff77dbef6fffffffffffffffff5f7bbdeffffffffffffffffff5ffffffffffffbffffbfffffffffffffbbeefb7df6fdbeffffffffffabfef6f7b7fffeaffbdbdedffff8168b7ffff4cabffff05156ffffc00078bf17ff],
pack [0x2ffffdffeeffbfff7ffbbfefffc25b5bad6efdffd56d6eb5bbffffdfffff65bb77b5bb77ff6b76efffa314adeb6f65bb77b5bb77ff6b76efffa314adeb6feab6b75addbbffffb6dd9bb5fedb766ed7755d6eb5bffffeddffedff7ff5beff7bfffffffffffffefff5efbfdeffff7dfef7ffffefffffffdfff7fcffffffffffffbfffffffff77ddffffedffffff7fffffffffbffffffffffffeffffffffffffedb6f6f6ebd5f5f5ffaabfd6bfffffffffffff],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2114 105 (marked) [ pack [0xa80000014a80002053bc78fff],
pack [0x1f552e493ebf8071cfbfffff000],
pack [0xa80002053bc78fff],
pack [0xffffffc3c57fffdfac4387000]]),(inflate 2114 105 (marked) [ pack [0x9e3c0000c1192483040102fff],
pack [0x61c3ffc3ceffffdfac4387fff],
pack [0x1fffffffffff849250a04081fff],
pack [0x2053bc78000]])] (inflate 2114 105 (marked) [ pack [0x3c30000000000000000],
pack [0x3c30000000000000000],
pack [0x4103c0000000000000000],
pack [0x9e3c000000000000000000000],
pack [0x0],
pack [0x57f00a93bc78000],
pack [0x3c11000000000000000],
pack [0x61c3ffc024280ff56c4387000],
pack [0x1ffd2e0803cf8071cfac4387fff],
pack [0x1f57ffffc28ffffffffffffffff],
pack [0x1faad1b6c14aff8e3053bc78fff]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 696 69 (pack [0x30200000002000000c80542200000002000040800008008000000080001020000200300000008000000400000110000a2a0000000000001000000000004000000288fc1040200840810200020002000249fff]) [pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffff80000000],
pack [0x7fffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x7fffffff],
pack [0x1ffff007fffff80000],
pack [0x1ffe0f87fffff40000],
pack [0x3ffff80000030000],
pack [0x1ce780380008000],
pack [0x31c0007f8fffff],
pack [0x3800007fffff],
pack [0x1ffffff80000000000],
pack [0x93000000061c0],
pack [0x120280000005038],
pack [0x1fa094c77fe0400924],
pack [0x1f7fef1eff98220492],
pack [0xcd00005e27f7fbe07],
pack [0x3c800039956e38fff],
pack [0xa0452c7d784018249],
pack [0x15ffffffaca99c71ff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffff80000000],
pack [0x1fffffffff80000000],
pack [0x7fffffff],
pack [0x7fffffff],
pack [0x7fffffff],
pack [0x1fc00000007fff8000],
pack [0x3ffff80000000000],
pack [0x103dffff807c63fe00],
pack [0xfc00007ff800001ff],
pack [0x7fffffff],
pack [0x1fffffffff80000000],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff],
pack [0x1fffffffffffffffff]]; compactArchive 11 696 [rows[0]?.getD 0,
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
0,
rows[15]?.getD 0,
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
pack [0x7fff0e000001c00000000000000003f0000000000000000000000000000000000000000000000000000000000000f1fffffffffffe07000],
pack [0x1fffc38000007000000000000000000000000000000007fc000000000000000000000000000000000000000000000000000000000000000007801fffffffffffe38000],
pack [0xffffffffe1f1ffffff81ffffe04400301ffffffc00003067fff80ff7ffffff00000c19fffe03fdfffffe0003f80000fe000cfff879fe07ffffffffc0f03fffffff03e1fffe1f702490c000010040800000000000124924],
pack [0xffffffffdecffffff07ffffc1fbff3cffffffffbffffbf9f8007600ffffffeffffefe7e001d802fffffdfffff7fffffdfffffffffe1ffffffffff03fffffffffc0ffdffffde7f8124831f0008020400000000000092492],
pack [0x3e0000003e00000000400000100000c1e0000000000000000000000000000000000000000000000000018000000000000000000400010400000008300800000020c001c003c0000003fffffe70000000000000001c0000],
pack [0x1fffffffe0000000000000000620301e00000000000000000008000000000000000000000200000000000000000000000000000000003f800000000000000000000383fffc007fffeadffffffffe000000000001fffff],
pack [0x10800000020000008018c0800000003800000107ff40ff0000000e00000041ffd03fd000000400007ff0001ffc2000205808007ffc007cf07bffffffffc040000188809250a0ffc0810200000000000049249],
pack [0xf9fff8003837ffff0f9e0003e787fc3e1ffe000460007c7c7ffb9fffff800118001f1f1ffee7ff80000337000800c0020031000102607fffffffffff007ffe001f3c0200000007ffff560003ffffffe01fe01fe01ffe00],
pack [0x60007ffc7fe0000fffffffffff87ff7e001ffffffffcfeb800ff008007ffffffff3fae003fc027ffffef8fffffffffffffffffffffff800003fffffffc001fffffffffffffff8071cfe0001fbf7e01fe01fe01fe00fff],
pack [0x390000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0xe400000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x35e0070021a9f0048801f002004180001c01800018000007608a000700600006000001d8228000f80002000000e000003808e00041f017870030080081380180200221300218062490c000750040808080809efef24000],
pack [0x19f04f81e01cf8400d18f803c0a43c7e0000000000000005c400d20000000000000001710034867c001f800000000000000df0490010b76f82e006008b7c1780180182f81c0019248300e80802040405efee080892000],
pack [0x8004000000460008004102022000038070040700480000000000e01c0101c0120000000000003800080008100002040000808000000804010000000020040000380040000000000000000000000000000000000000],
pack [0x400234000022446400209100128100700e0000e0040803f060701c03800038010200fc181c0007018ce38008b8e0022000448809a000020084184a401002106028002304857f02ac0002778f1030305050505ff000],
pack [0x801820c100040c1022000c1000100824000801c2401c22403020a000020070900708900c0828000600e02000000400000101182103047840c1084204000608412811020c10304049250bd00008103efee0202020249000],
pack [0x284612308003230800006308003d0c383b65edbbbedb93f7aa1d109ed97b6eefb6e4fdea87442799b6de52df76df77ddb7d606122440042030842902278184308408848308222a80ff57bdefce7ced0ded0ded0de00fff],
pack [0xdf35f9afc1febafbffbf5affeffdff5a96df5b77f5b77d3adff7fbfdb7d6ddfd6ddf4eb7fdfeff556db807baedbfeebb6fffb5fb7ffefabdafd3f7fff7ed7eafdfffc7dafc7ffff8e3017bde250a0beb0beb0beb000fff],
pack [0xfeebff5ffffe55fffffeb5fffffef5ffedbeb6ed6b6efffd85fff7fb6fadbb5adbbfff617ffdffaadb77ff75db62dd76d8bf6bfffebffddb5fffffffffdaffdffffffff5ffeffffffffef7bffffff7f7f7f7f7f7ffffff],
0,
rows[31]?.getD 0,
0,
0,
0,
0,
rows[32]?.getD 0,
0,
0,
0,
rows[33]?.getD 0,
0,
0,
0,
0,
0,
rows[34]?.getD 0,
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
rows[39]?.getD 0,
0,
0,
0,
rows[40]?.getD 0,
rows[41]?.getD 0,
0,
0,
0,
pack [0xc000000001ffffffffffffffffe7fffe1ffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7ffff80000000000ffc000000003fe00001ff838e301fffe04081fffffffffffe001ff],
pack [0x3ffffffffe0000000000000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffff003ffffffffc01ffffc000071cfe0001fbf7e000000000001ffe00],
0,
0,
0,
pack [0xbdfff7ffb5affff8ee7dfffb9f6fffff9ffdffe77ffe7f7fff0fdf8fff7ff9dfff9fdfffc3f7e3fffff3f6f3cffefcf3ffbffff77ffddfffffbfef3eedfffdffbcfb97bffb1ee8071cffef79eb76ff1f1f1f1f1f1fffff],
pack [0x60000000000100000000000000000000000f0207000000000000000003c081c0000000800000000000000000080002000000000000200000000002800002007f8e3001086040800e0e0e0e0e0e00000],
0,
0,
0,
pack [0xfbfffffffe5fffffff7fffffdfb7ffff9fffffffffffffffdffff07ffffffffffffffff7fffc1effffffffffffff3fffffcffffffe1fe7ffffffffbffe7ffffffefff9ffff8000000205fffe670e1fffffffffffffffff],
pack [0x400000001a000060000000000400000400000000000000020f0207000000000000000083c081c00000000000000c0000030000001e00000000000000000000000000600002007fffdfa108598f1e0e0e0e0e0e0e00000],
pack [0xfffffffffffffff9ff7fffffdff7ffffdfffffffffffffffff0fdf8fffffffffffffffffc3f7e3ffffffffffffffffffffffffffffffe7ffffffffbffe7ffffffeffffffffa007ffffffef7bffffff1f1f1f1f1f1fffff],
pack [0xffffffffffffffffff7fffffdff7ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffbffe7ffffffeffffffffa007ffffffffffffffffffffffffffffffff],
pack [0xfbfffffffe5ffff9ff7fffffdfb7f0061fffffffffffff8fdf0fc007ffffffffffffe3f7c3f000ffffffffffffff3fffffcffffffe1fe7ffffffffbffe7ffffffefff9ffff8000000001ef7800001f1f1f1f1f1f1ff000],
pack [0xfffffffffffffff9ffffffffffffffffffffffffffffffffff0fdf8fffffffffffffffffc3f7e3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7bffffff1f1f1f1f1f1fffff],
pack [0xf8000000000000000000003e1000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000],
pack [0xfffffffffffffff9ffffffffffffffffffffffffffffffffff0fd00fffffffffffffffffc3f402ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffef7bffffff1f1f1f1f1f1fffff],
pack [0xfffffffffffffff9ffffffffffffffffffffffffffffffffff0fdf8fffffffffffffffffc3f7e3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef7bffffff1f1f1f1f1f1fffff],
pack [0xfbfffffffe5ffff9ffffffffffb7f0061fffffffffffff8fdf0fc007ffffffffffffe3f7c3f000ffffffffffffff3fffffcffffffe1ff7ffffffffffff7ffffffffff9ffffc770000001ef7800001f1f1f1f1f1f1ff000],
pack [0x1ffffffc001ffff0001fffc000000001ffffff81fff80007ff00ff7fffffe07ffe0001ffc03fc7ffffc000007ff0001ffc0fff8000003fffffff000003fffffc000003ffc0000000001fffc00001fffffffffffe00000],
pack [0x8000002008000020000000000000000000000000000000000000000000000000000000000000000000000000001800000000400180000001000000005ff800000000000000000000000000000000],
0,
0,
pack [0x7dfff7ffb5affff8ee7dfffb9f77ffff9ffdffe77ffe7f7fff0fdf8fff7ff9dfff9fdfffc3f7e3fffff3fef3cffefcf3ffbffff7fe0227ffffbfef3e123ffdffbcf869bffb0117ffffffef7bef7eff1f1f1f1f1f1fffff],
pack [0x3dfff7ffb5affffeee7dfffb9f77ffff9ffdffe77ffe7f7fffffffffff7ff9dfff9fdffffffffffffff3fef3cffefcf3ffbffff7fe0027ffffbfef3e023ffdffbcf829bffb0007ffffffffffef7effffffffffffffffff],
pack [0x3dfff7ffb5affffeee7dfffb9f77ffff9ffdffe77ffe7f7fffffffffff7ff9dfff9fdffffffffffffff3fef3cffefcf3ffbffff7fe0027ffffbfef3e023ffdffbcf829bffb0007ffffffffffef7effffffffffffffffff],
pack [0x3dfff7ffb5affffeee7dfffb9f77ffff9ffdffe77ffe7f7fffffffffff7ff9dfff9fdffffffffffffff3fef3cffefcf3ffbffff7fe0027ffffbfef3e023ffdffbcf829bffb0007ffffffffffef7effffffffffffffffff],
pack [0x3dfff7ffb5affffeee7dfffb9f77ffff9ffdffe77ffe7f7fffffffffff7ff9dfff9fdffffffffffffff3fef3cffefcf3ffbffff7fe0027ffffbfef3e023ffdffbcf829bffb0007ffffffffffef7effffffffffffffffff],
pack [0xc20008004a5000011182000460880000600200188001808000000000008006200060200000000000000c010c3001030c0040000801ffd800004010c1fdc002004307d64004fff800000000001081000000000000000000],
rows[42]?.getD 0,
rows[43]?.getD 0,
rows[44]?.getD 0,
rows[45]?.getD 0,
rows[46]?.getD 0,
rows[47]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 61 63) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x693b4dda6eb44c3a688b9a4ed3769b8d151d3445cd26693349c68a8e9a22ec53716c2d8a75a28f5a947696c53629d68a3da9477e7ded8eadb1d5b14d8a75a28f6a51de8b3b412368246693b736764eef477c6fcdb4deb33fe6f63b8bda6edcd9b6a6eb4d3edcdd73a39717e9f54a754a7349db9b3b93bbd1df1bf36d37accff9bdc5de7da6edcd9b3a5bd5c9cbedcdc76a34a3ee5e9863973cd26764cee4cf74dee73fb9d1db8bf667b33edb9a4cec99b3a5bd5c9cbcec9c76a34a3ea4e9863ab6ee5b16c5b96c5b16e5b16c5d6e58d38fad821a6175b4c34d2eba61dd1bac905644eb552b52f5d106a85d6400a2075a885287adcb1a71f5b0434c2eb69869a5,0xe6a74a28bb4a93daa5d27da2190bdc9bb44320f688641ef963b8bb821a1717a8a8b2a55d2f7a2a2da27da46a5b44eecf3dc10d0b35151451774c352e6a74a28b8145dc8a3b88a3b821a166a2a28a2ee986a5cd4e94517b55356d33e6a2aa74a28bcd4554e945179c6a74a28bb4cf725287610e0030a284a5a8664a071098d14ad2d472a5137679f0ccc8736e631f2ab51445cd52a97dc9bb443217b937688641cd10a218e6cb18c79a0862166a2a28a2e6a2a28a2f353a5145da67610eca50e21eb4a8c6aa5a7b99e01cba22e01041cb08c88e02295b99dceec43629b14dccec43629b99d886c5373bb14d8a6e77629b14d8a6c53733b9dd886c53629b14d8a6,0x5145cd4545145d8b7679fbe58ee2ee4b5277114736266c4ed778db33b5deb6dcedad3d8d47b15b4f6cada2bda8e003050c9239a8aa9d28a2edb116c0a2e043bcb62d8b64717616c2d8081b88a39a4da59aa6a9cf616c2ee4ddc9bb4432173658c63dc10d0b74c352cd4545145e6a74a28bb4a93daa5d2bed10c85ed10c83da2190bdf2c771bb821a177a2a2da2bc5ea2a2ca9574bed52ea5b4577679ee08685ba61a966a2a28a2f353a5145c0a2ee451dc451dc10d0b74c352cd4545145e6a74a28bdb5a7b1a8f62b69ed95b44f6a39a8aa9d28a2e59112c0a2e043c4264a38a466936966a9aa67dc9bb936c2d85da219073658c63dc10d0b35151451774c352,0x59278d0aa89aa4294edee97939a31b1552a24c76ef365dcbfb9376e219c2f6e219c2e19a247a11ccad5a272a199582cb33eb469892d191ee96e16e1718554492149fba5e4d950592769a16536c2da0486d02438d5114289dec593d955190bb055a201202b220220b1a14512140509cbd82d27306262a850418edce6c33877726edc43385edc43385c31448b4239958b44654132b019666d68c31052303592d82d82e30a28820283760b49b220220ad2408865d9e7c333219b2c631e6cb18c7b4a93b4a93b54da67dc9bb443217b937688641cd10a218eee59bd6679a086217423268a9cb49250b2ce7b1993454cb59252f299e355714d596aaa6a67610cd454,0x217691090f1828a60c028ab0081a68894dcbbd5b76de7e9769599cb4776bcaeed5e6da5b4b72aae368d638a3688ab76977f3b1df1bf2fb158da4691aafb9f73bcef8cd2b18347ddf2db7accfdbb1676f9b1b8fbf9d8ef8ddcfb96e5b96e5bd8b36dc769dabd4625b4d9b12e30636100c6bd8b35c5da5a4f69693ef56dbaadba67ee4ddb88670bdc9aecd10c682d9d8852c31f773777cb37accfbcb1b1f68bc71a922362c513b821a17bb4def343545b344be32a2a8a0a8bd488d88d3455365a6222a14533b7b15b4f72516a96d12ed8eaec5b08676229633989368246c5b4090ed0647b2aa3217616d024368121c6a88a144ef62c9ecaa8c85dc2ed302d11d95,0xd5b76de7e9769599cb4776bcaeed5e6da5b4b72aae368d638a3688ab76977f3b1df1bf2fb158da4691aafb9f73bcef8cd2b18347ddf2db7accfdbb1676f9b1b8fbf9d8ef8ddcfb96e5b96e5bf9f7edd769dbbf66a7b6dbf53e30736520d7b16c5b4b49ec5b16f22c7616c2cec429618e76229633b5048e6caa5119da5da5a4f696f22c3bc8b1ee4d9d8852c31edc43385ee4dd9a218d05edc43385eb4c428c1dec593d8a5464177cd8dc7d85c6a210a1f62c9db88670bb5048da5da5a4f696f22c7791639893b710ce17acc428c1ee4d9d88a58ce76229633d69885183bd8b273655288cef9b1b8f9d88a58cd6a0919692121a968894ab6098e3510850fb2aa3,0x8685ce53a5145d8b659b1396d63ab6d2dc5baa6e99ed44243b796363f5b30d454cc4f711478ca618296c21d6c8a61d843ad914c3b88a3c6530c14b71147304da2121d843b91a1f65343823b16c5b4b49ec5b16f22c7616c2cec429618e76229633b5048e6caa5119da5da5a4f696f22c3bc8b1ee4d9d8852c31edc43385ee4dd9a218d05edc43385eb4c428c1dec593d8a5464177cd8dc7d85c6a210a1f62c9db88670bb5048da5da5a4f696f22c7791639893b710ce17acc428c1ee4d9d88a58ce76229633d69885183bd8b273655288cef9b1b8f9da9ad9cf6b1d5b6b25a5e96a894bb6098e3510850fb2aa32176b12d2f182ca62c82abb21c5a6a894dcbb,0x3aa2a8b2a8ba75455165517ce53a5145dcb62eca9b0876528772db679ee737318f6d9e7b9cdcc63d34594d36d329bd8b3da5b4b49da59a93baa6e99ec2d85dc9b312676214b0c777cb37accf8e352446c58a26e986a5e75455165517b63f72a5d4b68aee9768b68bd8ada6ea9ba67ba286a2dd9c3597b952ea5b457968aec5860b68bb44b45efe763be377450d45ee54ba96d15dcaad46e4bb4b49cd49dd5374cf754dd33ee4ddb88670b98938d71256552a4f5a621460eef966f599ee08685d08e66b4b5396999361659cee5569469a1a92b4a266343277b92352da27754dd33ddf2cdeb33dc10d0b9ca74a28b8145d8433b114b19eb4c428c1f3b4ac72d1ee,0x79d51554e9735a2f38e53a5145dcbbb3cfbd8b3d3aced3f39b98c7b4b69693b8bbaa6e99f726ee4db0b61676214b0c777cb37accf0e352446c58a269d515459545dd30d4bce53a5145dcaad453445d35536a99eea9ba67dc9bb710ce17312676214b0c7ad310a30777cb37accf704342d],
pack [0xddfeeff77ceeeffb6eeff77fbbfddf3bbdfdb777fbbfddfeef9ddefedbbbfb7fd5fabf6fe777ff77bffddfb7fdbf9ddfff7bffd32afa655f6cbbedff6fe777ffdefff4cabe9957db2efddfeabfcd7f9babb7bb795abceeedbbbbdffff77faaff2ad5ce79efaaf9cad5c6edcf6673b77bfeeff55fe55fe6eaedeede56af3bbb6eefffedbf77faaff2ad3599b5b6faaf9cad7d3ecdb6df7fc6dfbbfcd7f957fababbbdede56af376dbbbfffbb7f77f9aff2ad3599b5b6f9af9cad7d3ecdb6df7f8edfb7edfb7edfb7edfb7edfb79cb6c52e7396d8a5ce72db14b9ceab4d56b3aad355aced39ad5e755a6ab59d569aad6769cd6af396d8a5ce72db14b9ce5b62973,0xfd925be79e2269b1954ebb1954edb257632a9d6c6553ad96d757deb6bef6da6665ad9eee36c9996a9ebb6ab2d53d79aeef5b5f7becccb7cf3d257cefd925be79ef3cf35ddefdffeb6bef7d9996f9e7a4af9dfb24b7cf3e32994ce9fd999925be79fb33324b7cf3f57925be79eeffcdb77bddfe35619a553328c0e9af1ab0cd2a99946134d7cd77779babfed6fef64ce09366f8cae73b257632a9db64aec6553ad8cb29f57db6bfbdf6dafef7d9996f9e7d9996f9e7ec92df3cf77fddffb6ef75eee667ab2b39f7b775da76bb663bdda7a6fae661949edff6dfb7fdb7edff6ffb7fdbfedff6ffb7fdb7edbf6ffb6fdb7edff6ffb7fdbfedbf6ffb6fdbfedff6ff,0xdf3cfb332df3cf6fcd77765b5d5f79a6edbdfbffedbfdb7fb6f3ba6fedbcee9bfb2cff7ddf6f553edfaa9edf6fe356ad183aff6666496f9e6f3b57f79e7b39eafcbf2fcd777d5fabf35ddefdffb15f17b194a767d5fabd92bb257632a9dbedb5fdef5b5f7bd257cefb332df3cfd925be79e2269b1954edd8caa76d8caa75b1954edb2daeafdeb6bef6c9996a9edb699996b67bb8ddb6b72d53dbcd777adafbde92be77d9996f9e7ec92df3cf79e79aeef7efff5b5f7bd257cefb332df3cfd925be79f659fefbbedeaa7dbf553d7dbff6666496f9e6f3b57f79e7b39c6ad5a3135ec57c5ec6529d3b25764afabf57b1954ebedb5fdef5b5f7becccb7cf3d257ce,0xd35d51829265120a6a41d9544fb5ea6ae4c89babdb5dd3b76b64aecb9557b6cb9557b672995d1ab45e6539192c8bcf559d94625164a096ab95f95f95e73187254c74b65513f59d35d5c414d2a3abf3aef79d77b184ca4a749db54fb5b954ede5776ad36daeb3a6baa30524ca2414d483b2a89f6bd4d5c9913757b6bba76ed6c95d972aaf6d972aaf6ce532ba3568bcca723259179eab3b28c4a2c9412d572bf2bf2bce630e4a98e96caa27eb3a6bab8829a54735ddde6eaff6dafef7db6bfbde2269e2269e3299d3b257632a9db64aec6553ad8cb29f579db57bdddf6dafef63560e665665874ed67b31ab0b332a658b4eda74eeb3daa654ca79d9d3ddffb332,0x9dbd959b5e7361929d365ae8cabbcce57f6feb7bcddddef5ce75bfe7d67aaee088d7f77eef24ceab4e9d7aeb4eeed7ddecdeebadfdef795cad3d4f53b7f7eafe6df399cebb67df3ddbaf7bbbf15bde7aeebefb66f75d6fefbf65fb7edf97e8cab440044101c1411f055a08ce6c6b34daee5499757f119a7c4669d935de99d39d3d92bb2e555edb256d89caa4f35b56596beaecaafcf76af7bbbeb6bef7daf9d3af6b767df7beb6bef7652bd927272d527cdce638e5ad8f9c111882d274cb53260b29914e9276f553ede69acb54f378ae6fb7eefed394b3d9b257c5737b7e75ded8ad376b72a9dbd5f9d77bcebbd8c265253a4edaa7dadcaa76f2bbb569b6d759,0xb7bcddddef5ce75bfe7d67aaee088d7f77eef24ceab4e9d7aeb4eeed7ddecdeebadfdef795cad3d4f53b7f7eafe6df399cebb67df3ddbaf7bbbf15bde7aeebefb66f75d6fefbf65fb7edf97e8cab440044101c1411f055a08ce6c6b34daee5f97e2334fb7edf9d77bd5fabdab2cb5f56d394b3d9e0ae6ed67294ecf17f119a7d5fad7bde75ded92bb56596bead972aaf6d92bb139549e6d972aaf6c60b2a4ba9db54fb4d65539bd775f7df579c39563cedaa7b2e555ede0ae6f17f119a7d5f9d77bcebbdb25765caabdb18b2a4bad92bb4e52cf66d394b3d98c16549753b6a9f6b394a767aeebefbb4c424e65c04891d4d35aaf4ce57ae55d6ce1cab1e76b72a,0xdafbdfbc92df3cf6fd7f6df4f82b9a7abf57e994e74f832b393d6d7dee312cb2d24bd7d5bdf3992bb677bbf8cb595ef77f196b2bdeadef9cc95db3bd5bdf655f1959cf77f66b5eedb6bdedde5f97e2334fb7edf9d77bd5fabdab2cb5f56d394b3d9e0ae6ed67294ecf17f119a7d5fad7bde75ded92bb56596bead972aaf6d92bb139549e6d972aaf6c60b2a4ba9db54fb4d65539bd775f7df579c39563cedaa7b2e555ede0ae6f17f119a7d5f9d77bcebbdb25765caabdb18b2a4bad92bb4e52cf66d394b3d98c16549753b6a9f6b394a767aeebefbb4c424e65c04891d4d35aaf4ce57ae55d6ce1cab1e76b72a9dbd959b5e7361929d365ae8cabbcce57f6fe,0xee38e5bf8f9bdc71cb7f1f3fbc92df3cf6fdbfbb7eeffdb77bdbf0d774fdeb7f7bc35dd3f7adfdede7757de69eafeadeff17e2334f17b257e994e74fabf57b25764aed5965afabcf76af7bbb3a75ed6ecfbef7a4af9dbdc71cb7f1f3fffeded6e5aa7b7a5fdafdafb7aa9fa6539d3ebbafbef5557d776f6b72d53db4a7b7b79c6f4ed272a76d9bdd75bfbd775f7ddbdadcb54f6c933826bede2334d92bf4ca73a7d329ce9d92bb2e555edb257395c9263cd9a63059525d79eed5ef777adafbd8d5a2ea79caccb8bb3dacf66088c116939655a48b2590aea76f5596a9ebd329ce9f3ddabdeeef5b5f7bf7925be79ef3cf77f69ca59ecc60b2a4badee73aff9f7a,0x6f71c7324b5dc3e7eafc92df3cf6fe6bbbeadefde3af9efef5bfbde2fc4669eafe994e74ec95d92beafd5ed5965afabcf76af7bbb3a75ed6ecfbef6f71c72dfc7cf495f3bfbc92df3cc9338252766d64ca6a74fa6539d3b25765caabdb64aed5965afab182ca92ebcf76af7bbbd6d7ded],
pack [0x1898c4c6278cb4adb132c626313189c32e36d89963131898c4e1971b6c4ca23510220446b8659a832cd18223511ae1966832cd1659a2cb34797688d446b8659a0cb3459668b2cd1e5db1898a130c26120a9089a250b1626480984d12c626284c4b05968a66284f0c856a24d12a849b8cd8c4c50985098482a42268942c589920268964ac626284c4c8152a82926284e0b06e46541368aaea563130c2614260a0b184668642a5124809626996c626184c4c8152a82926184e0b06e46541368aad65a2088220882208822088220e16d9ad9dc2db35b3b85fe6b7770c61ae19c3186b8670e735e3b8630d70ce18c35c338739af1dc2db35b3b85b66b6770bfcd6ee,0x409218a188000080844218084420820101088420211084124651889236322022218480884208886286102220c50c208a24491b190444314311246c6409218a18850c411448a9668923632088862862248d8c812431431010104420c08889218a188111124314310549218a18844a0425110895524a8a26430573284aa92545132182b8d42504513a29852054ca33b31800884042211820101088410402021108404208402092328c8248ca320888628620888628620490c50c4225089404a22444862202030832d1244810883488088122422348808889444a22511288d444a22511a889444a235112889446a22511288d446a235112889444a22511a88d446b,0xc50c41110c50c4410451304919462084209152cd04020804022c11a1008b046841041858c20b05041982860804552448aeca10222248628634590a42862108881004010451310220411448a966800400808421031022041008201010884104919464491b191246c641110c50c409218a18800008084420c042210404221080844208248ca30892363208886286088088861202210810840c50c104512248d8c89236320888628620490c50c4286208a2454b34491b191246c641110c50c409218a18820830b184160a0833050c20110222248628634590a42862108aa48915cd4200100202108418201040220440808442104919464491b190444314311246c6,0x46c33c6b0c22b16c183e82c1410680808182860118c44770e704020084408200844083430813a9222418484105448062040f0a8a2196a186302302303852490cb48c60b05044446c333491b19e20408a1204509c68422c10681041002044208c0c4446c318888d8678d6184562d8307d0582820d010103050c0231888ee1ce080401088104010881068610275244483090820a8900c4081e1514432d430c6046046070a492196918c160a08888d8666923633c1144e8a6148248ca32092328c80000800008108841820101088410402021108404208402049168c4c8248ca3352492221060c94088181a9245110860c54084304801008410c21840c108941110,0x8411b5373b85a6923ada398a966c13208441890d04544b085292b128cba4817be6824608c1db31159324655591330b182084232830c234aa564292a4c1e36a6844bc2a5235a8cc0848ad18994d52cde222361904211941871b00220882008a966df7df37dd6a1ca9b636e570b5aa6b69d8f976c40c000010000041106808510414100802110208201412422914280210408020a0302122d18998923633181d08c222651843189236330500c149490c548d0f0a492196918f7cd655649845430d55b05a860fa0b05041a8a3031434208a2620844a008420408201045122081142408912004088411020450902284e342116083408208010221046062223618c44,0x90d04544b085292b128cba4817be6824608c1db31159324655591330b182084232830c234aa564292a4c1e36a6844bc2a5235a8cc0848ad18994d52cde222361904211941871b00220882008a966df7df37dd6a1ca9b636e570b5aa6b69d80200800002208820450910220401082040200842040988a240040842040040000110204508811424100802104080401088104100824845228401088107191095086810410118110a11111b0cc40e0484a444082080211020988a24004000011020450902284820100422041c1109508410080210810200842040e32212a10d02082002042102222361980210810331144f1246c6709320858114270242522200408,0x48d8c83490c50c4010082010262289e2044080844106610908d1246c67854510cb50c3152cdc29235a32112e1115844225c222b088a966e1491ad19152cd04040848442250224440248884480200800002208820450910220401082040200842040988a240040842040040000110204508811424100802104080401088104100824845228401088107191095086810410118110a11111b0cc40e0484a444082080211020988a24004000011020450902284820100422041c1109508410080210810200842040e32212a10d02082002042102222361980210810331144f1246c67093208581142702425222004088411b5373b85a6923ada398a966c132084418,0x2492184918c0492430923183490c50c441104110844a02511104c4513c1aa651931144f06a994660990868b26148a966c0080000400820180844106204408201040200841020102122d1899a118444ca30862248d8cc049243092319c6c1a10818a18220318118105828202110418888d8644446c320d0840c50c10a18220d14191049048841084650611111b0c8342103143076cc600000800004100c04220830108820c100802110208201a2040210800838c884a84204245a3132248d8cd49113090420c144a0110303be6b4ab24a2118e55a859461e0d110628610108820c0848b46264491b19069218a18850c422500421020719109508602948c4a322,0x5012491243264c620ab490c50c441822898a966e0488a260d5328c8010000088180844106080410088110200841020102122d1899a118444ca30863012490c248c4491b1983490c50c76cc6024888608420c10602110418201004220410402008410201c6442542102122d18991246c66],
pack [0x10008007001a4edddc8004002001e003876eee4002001000f001c3b7772001082104003c0042c0021002001000f001080021080421008400008004003c00420008420108402100002001050212042dc46e75c3ac47999777572acc8004140875e239e794140e17623d9abcbdef5ce7100082810a810b711b9d70eb11e665ddd5665a4800414087766a776f6d4140f15e03f17b6bb5d4bd2400212042a0435c4673970bb11ecd7775998e48800424087766a776f6d4240f15e03f17b6bb5d4f9220080200802008020080200f19203641e32406c83c6000d807879833c5e1e60cf1783806383c3cc19e2f0f30678bc1c031c1e32406c83c6480d9078c001b00,0x506d855c68cddec762b9cc762b9ec5898ec573b1d8ae762da0ac686d018bbcddd85b7777fb17761571d41ddc2ae3a341943680c58bbb0ab8d0da031506d855c6cae3468328501086d018b17761571a1b4062a0db0ab8d0edee339e517766d855c6a2eecdb0ab8d4286d855c688221ac0cd1045eb8f75bbfcc7bfd772f5c7baddfe63dfebb91a0c9c36462828158bfbdb2eff63b15ccc5898ec573d8b131d8ae763b1d73fb16d0562c5b4158b17761571b17761571a836c2ae3441110441819a33509d9fdc4f728eca32c9847b8f6f6c919611b8f6f68044022011008800402201100080440220010088044002011008800400200100880440220110008004002,0x2ae362eec2ae34011a0c98b682b1a349db50a0218b131624012e01d9004b807640c3880032808ae5004571e8025eb870f7f5945dd9b61571b8668c6571b2e6841104411a0c9082104683285010c62460c7635cf90821062c4c5898ec573d8b682b143680c50da03162eec2ae3506d855c68cddec762b9e63b15cf63b15cec762b9ec5b4158e86d018b17761571eef377616ddddfea0f7bc2ae3d1a0ca1b406286d018b17761571a836c2ae36571a34194280843680c50da03162eec2ae3506d855c681871000650115ca008ae3a00945dd9b61571b8668c6571b2e6bd70e1efeb31891831d8d73cc5898b1210420c762b9d8b682b143680c58bbb0ab8d0da031,0xa0389e6df7db0db7c7b7a022b9407f7f787571fd073ba00e118b131f62be7b1f62be7b84f621f5c7fbeff63edaff7d9ffbe78df7d85b7c72082082083c6fbec2dbe32808ae43ba038933680c5a104741ca3a0e5e6fb1b7cf7a08b943de2b9e82043ba038c87740713cdbefb61b6f8f6f40457280fefef0eae3fa0e77401c2316263ec57cf63ec57cf709ec43eb8ff7dfec7db5fefb3ff7cf1befb0b6f8e41041041078df7d85b7c650115c8774071266d018b4683270d918c5b4158b16d05628cdde8cdde8ec673cc5898ec573d8b131d8ae763b1d73fa3b6887332c5b4158beb8fddd8f9b7ebb7fe7df5c7eeec79b7ebb7fcf507eff7b8f35e73f3d10462eec,0x73d04a0083c6db6d036d8485010f1dd8e40084071a8327cdbdeb06de2de641bf7700400801ffbdbefdfa0fbefddded00317bd0578eb99ff7fbf7fdff7a983508821e37bd06de2477b510e664cca021a1dd01c58bde82bc74c18820080220850107befbbeee0c36c9db83b678dad40db4080000420466f7b19bdee2c238f68cf3ce2c4c7d8af9ec589e3fb15fcfbc7d8ebe7f715111ded10e66486d0189040e1f7dd18be73cc86d01898ac462fefec2afe3e78df7d85b7c67eee6ffbfefb63cdbfedf6ff9ede808ae501f7df0ab8fa341920088231f635f3ec5891a0ca008e8396342ca87bc573d0823a0e51d072f37d8dbe7bd045ca1ef15cf41021dd01c643b,0x4071a8327cdbdeb06de2de641bf7700400801ffbdbefdfa0fbefddded00317bd0578eb99ff7fbf7fdff7a983508821e37bd06de2477b510e664cca021a1dd01c58bde82bc74c18820080220850107befbbeee0c36c9db83b678dad40db40882208cdef6008023a0e50821063ec75f3fb1f635f3e9b41950fbc6b9f460c66f7b0823a0e68e83962c4c7d8ebe7f63ec57cf62c4c7f62bf9f63ec57cf79bec5be77a08b943ef8ae7d0ee80e2420f1f62df35045cc7d8af9e9b419460c66f7b0823a0e51d072c5898fb15f3de3ec5be762c4c7d8d7cfb1f635f3ef37d8b7cef4117287de35cfa1dd01c4c7d8d7cf936832d0da0313cddd8e68e83978fb16f9a87bc5,0xb4062a036c2ae344100c589926d065a104208f633cf26ec4e6f0da0313c6fbec2dbe390a021e36d06d8a208f1e86f34411e3d0de685010f1b6836c50a0218a247627344118d0b350c166cb2882208cdef6008023a0e50821063ec75f3fb1f635f3e9b41950fbc6b9f460c66f7b0823a0e68e83962c4c7d8ebe7f63ec57cf62c4c7f62bf9f63ec57cf79bec5be77a08b943ef8ae7d0ee80e2420f1f62df35045cc7d8af9e9b419460c66f7b0823a0e51d072c5898fb15f3de3ec5be762c4c7d8d7cfb1f635f3ef37d8b7cef4117287de35cfa1dd01c4c7d8d7cf936832d0da0313cddd8e68e83978fb16f9a87bc573d04a0083c6db6d036d8485010f1dd8e4008,0x8df7d85b7c6f1befb0b6f8ca036c2ae340100400c88220c0cd004da0cb50140ac536832d40502b178ee8e70df918850104608cdef460c5888f633cf210420c5898b131f63af9fd1ded10e665c3efba317ce79a1b4062f1befb0b6f8c930501ef7855c7a1810410414045723d8cf3c877407143ba038a80f7bc2ae3d95c7a00e181fde7ec7ef62f7a0af1d0ee80e2a03def0ab8f7fef6cbf7e8cdef62c447b19e791ec679e62c4c7d8af9ec589c3fb3dbf7bf7bcdf62df3a3bda21ccca1b4062fae3fdfefb1f36ff5f6ffcfbf7737fdff7d8e5bfedf6ff9da80eee1571d1ec679e477b44399943680c5406d855c6cae344118fb1af9f79bec5be778def41b78a1,0x5c6fbecdb0bbbf1a85036c2ae34008d0648501078f4379280a05628c119bde8408f633cf316262c48410831f63af9fd1ded10e665c3efba317ce79bc6fbec2dbe343680c4a036c2ae37fef6cbfeff78fb1b7cf23d8cf3cc5898fb15f3d8b131f63af9fde6fb16f9d1ded10e6650da0317]]; let ends := pivots (width 17283) 15 baseCode; let startsPilot := (width 17283) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 17283 startsPilot (fun x => ([ pack [0xffffffffffffffffffffffffffffffffff9fff77ffeeffbfdfff9f6fdd292a092ccf1fb7be58cbffffffffff776944fe3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffd8effffffffffffff8e3f],
pack [0x2ddf46fa3fedefa600f9cfbc9f6f7ff7ff74a4a824b33c7eded9632fe7ffddfffbbfeff7f7e7dbf7ee9bfa13f8ffffddda54df74b9e1a7fffc3f28300a7fe1fd20c03ebfe3facfffffffffffff7b1efefefefefefc7fc7],
pack [0xca1f38fbde5a0f9b77de0ea4ffba7fffe3fe7fffe7ffcff89f75ff68ff9ffff9fff3fe27dd7fda07ededffffff3fffffcff31f47ae0f7b78ffcff7ff7f87fe7fdffdd84ffde771db6f3ef78fffbf6a7b0a7b21010db6db],
pack [0xfe60ff07e1fe307bffbf707fe3d5bc3818eb5bdfdb5df3e7dfffff6e3ad6f7f6d77cf9f7ffffdb983ffe07eeafdffbabf7ff20fb6ffedc8d07d1ffdff5e83e87ff7fe7f07e1dbe6db7cf11bfffcf9504a1010a7b36db6d],
pack [0xc65e3ccbc0120e1977970cace5955c3a28640bfbe07317f805747f6a1902fef81cc5fe015d1fda9785ee1feea72bfba9caf31e43860e7bf0fbdef7cf7787defbdf3dc07f3c0770000001ffbd8af5f1b171d171d163f1f8],
pack [0xffe4bf05c1fff05c8821b1536a95ec3a3e8fd0053b0cfd3fde0f830fa3f4014ec33f4ff783e0c3e81832401048d64412359fe0bb57f0dc0704e009e385f82b002b97c7f05c183a80fd5200400070efcfcfafafafa00000],
pack [0x31a3c33e3ea5d1e48840f3ef956ff3c7df15a4203ca21807408b0007c569080f288601d022c000e85b13b01150a044542818e79cf87125fa30240830f879d5bed42a3b0383e0cfb6daf42843fd0a01011504d504db6db6],
pack [0x11b9c1fe3fa1ffe7ffeeffff9d6af3c7c59bff77dfeeeb8101a6ff6166ffddf7fbbae04069bfd86a5b31c575dbf69d76fdacf9ac519f8207cb3bd60c8a16014020c23d8c83ff857f00a9ef7800810afb0afb2afb200000],
pack [0xf84a00503e13d5fc8840b5537a9200000d70a4880b5de2c700b804435c292202d778b1c02e0110fff6cfffef37493bcdd24bebbf56115ddb54e409f38d9aab402bd6390583e000000000c63002f5f504f504d504dff000],
pack [0x7b5fba5c0402a03778e4a000001800032eb5bded4910042db02e804bad6f7b5244010b6c0ba0015a4cc008aac9da2ab27601440280e0224ab1bf60c702554bfd429c05a7c05b800000108400274fefefefedefec00000],
pack [0xc000000300000002000040000000000000408000010000000000000010200000400000000280000000000000400008000a00000000000024000000000068000224000000000018800000000000000000000]][x]?).getD 0) (groupPaths 7 (width 17283) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x12a0949500000000000204902480000955400001e025550000000000002255500000007fcb800a809d0015000007b48356800035d450348356800035ca50000080000000000000000949504a4a805000000000002555012aa80000001ff80019800003300aa8000000aaa3bdbdbcdff1580037b7b79bfe286006f6f6f37fc0ac0000034220003420d08dedfb7edffe1dffffc3c01837b7edffe1bf77ffff08e060dedfb7edffe1dffffc2383037b7edffe1bf77ffff08c0041bdbf6fdbffc3bffff8470606f6fdbffc37eeffffe106008155557727f20ee4fe41dc9fc839dfff073afbe0e3cf3c1cefff839d7df071e79e0ee4ffc1dc9fd83b93f90,0xeb86fff0cfffba87fdfef877cee0000f7fffffff837bdfdfffffffe0c2ffffffff233ffdfffff878000097affff7ffffffffc1fc02000ffff0754fae1bffc33ffeea1ff7fbe1df3b80003dfffffffe0def7f7fffffff830bffffffffc07cc6fff0dffe01ffe94bd04a5e80f81fff83000e87ff43ff50000743ffa1ffa80002801c1bffc1bffc1e9d543ff21bf6fc0ffffc1fffffe0815000d20035e8bbf003f028ad4ff07e1c000070000000000004a4a0000000000004aaa000000000025412a000000000004aaa02049024800000003c0004aaa00000000004004aaa00000fc102a0037e007e051529fe0fc1a4006ba9400000009494000000000002555000,0xdffffffe1affe8caff705fee1ffc003fff77bfe7e5fee1bffc17e4fa61bffc3bffffe1e0001ffdfdffffc20dffe1ffffdddccff5fa6f687bffff0a74bfdc37ff877ffffc3c0003ffa7d70bff7ffffcc7fff8ccfbffff84007bfffffffd1fff67fff3cafe62ffffdbf81f1230000020fa8812db97e0b24ba001bcb77ad000a040601000000547fbffffffc3fffffffffffffbffffc03601fffc01000f4200002007bffffffc3fffe6bfe0685fffa74bfdc00e205e003bfff0c063fffffff8b3ffdff90ffff4ba4b9ea60f7ffffffe0fe1ffffffffc3fffff00007e000007aff700b16cc8e620008cfff7ffffe1e000025ebfffdfffffffff07f008003fffc1d53,0x3796007fffbc30e87fffe687ffa60000201cafbf27c0e5609000035c00541ffffff9e78b7003f07f817b9800d3c121d5ef7b7a029c2dc00fc1f94a8abff7fffffffffffffff7fffffff07fffbffffc7ffffffffffffffffff7ffff8ffe3f7ffffcb80017ff4657fb82ff70ffe001fffbbdff3f2ff70dffe0bf27d30dffe1dfffff0f0000ffefeffffe106fff0ffffeeee67fafd37b43dffff853a5fee1bffc3bffffe1e0001ffd3eb85ffbffffe63fffc667dffffc2003dfffffffe8fffb3fff9e57f317fffedfc0f89180000107d44096dcbf05925d000de5bbd680050203008000002a3fdffffffe1fffffffffffffdffffe01b00fffe008007a100001003,0x3dffff801fffc1b801f801472fbfffe3dc0fc3e000ffebd255f00ffd07fffe7ffdff41dfffffff83ffdc00f06000080600049f8ce07ff5e91a986fe86700016fea21fffef3c7bfffffff077fffffff83b801e0fe7fff9c0ac27ff3dc0fc39fcf004bfa9ffc807c0c0ffe0c061bfa3ff41ffff9fff7fd07fffeffffffff06200003fbc007ff3a4240008018c1802de5a0808b0202e40041c000102007e0007ffffe952f730080cffffc1]; let hi := pack [0x7ffffffffed5e216afffffffffda5eb685b7bbfc2aa0c6dcc0d02a89bf7fffffffef02a89bf7fff80343b753d60ede8f7fff80b6c8166f38a2aac8b6c8166f38a34acbfff3b710000c8cc7ffff6b6afb5b57829dfffffffffc2881851018db98c707effe66cf77ccd400000000000000000430008a7530000086001178e6000010c001750dc33901dc7f901dc07721204810001800000383fc7c84810001840800000e61f9f2120481000180000039c7cf884810001840800000e63ff8242409020003000000738f9f109020003081000001cd9ff04000011d89c023b13804762700a6c66014d8cc02cb1c805363300a6c6601658e4023b138047627008ec4e0,0x1479000f2000054862010028310bf270800000007c842000000000063f00000000dc8000000000077fff68500000000000000003dffff0000f8ab051e4003c80001521880400a0c42fc9c200000001f210800000000018fc00000000318108000200005e0016b42fb5a17801c0006cff2148008000a9fa78a400400054fd3c77e1c0000c0000c162abc00de00000b4da0d69b4181d7e8ffe2dbe4a154007fc03d75ab00f80e3ffff8fffccfcda6d7b5b50f19bffc9a3e14406fffffffffdabed5fffffffffb415506ddb60db777f8db981a7e15446ffffffffde7e15446ffff03afd1ffc00ff807aead601f01c5b7c9452a67e6d376b6ab878cdffe4d028819f,0xa5001735008fa011e003ffc0008840181a011e4003a81b059e4003800000001fffe00200000011f2001c00002223300a041092000000458b4023c8007800000003fffc005828f4008000033800073300000033ff8000000001600090000c35018d00002400606dce381a7e045525246801489432264348852efd7f139218846feab800000000000000000000000400003b09fe000126003c4c1edc260800000001400019401f97a00058b4023ff1dfa1ffc0000c3f9c000000074800200660000b45146150400000000060000000000000000001e0001ebefa85008f54c1330109fff7200000000001dfffda140000000000000000f7fffc0003e2ac,0xc4868c000000346148000190000593e4f90234040d0021a19018004a3ffabe000000218348ffc0f807e8467e3283200221084844960d23ff03e8f855540080000000000000000000000020000000005000400070010001c00000000b001800000f95254a800b9a8047d008f001ffe00044200c0d008f2001d40d82cf2001c00000000ffff00100000008f9000e00001111980502084900000022c5a011e4003c00000001fffe002c147a004000019c00039980000019ffc000000000b0004800061a80c6800012003036e71c0d3f022a92923400a44a191321a442977ebf89c90c4237f55c00000000000000000000000200001d84ff000093001e260f6e1304,0x2000076e0003c47ee07beb8d040001c0350281fff00142daa068000600001000200a800000000180003f70b0001f1f06639607305800a16e567901018d63010154000000c180000000030000000001847fe1f44000c503505000c2350386030ffb40560037f82633000d21800000001800004000802a000000000000030dffffc043ff800c19dbbffffe61e5cd20a5c7f74fdfd59fffe0003e3c4881bfd8000016ad08cf5750000018]; let ij := (mergePlanes (inflate 9546 5057 (minus lo hi) (lookup2 5057 7 383 5 [ pack [0x67],
pack [0x7e],
pack [0x0],
pack [0x7f],
pack [0x54],
pack [0x42],
pack [0x40],
pack [0x3f]] [ pack [0x13],
pack [0x15],
pack [0x0],
pack [0x1f],
pack [0x1e],
pack [0xf],
pack [0x1e],
pack [0x0]] [ pack [0xff59e9082048434b54922011b5490480c2101df8008a009026d74e452080449024f69e68000007ffff7a1e06f41310406443f2f984103211f4e20002400450048136ba72290402248127b4f34000003ffffbd0f037a0988203221f97cc2081908fa7100010002aab555000787c2a0000dd11da3dc91d9312aab55506780055aa0000003f370aaa805555ffffffffffffffc0f555402aab9b87fffffffffffff8067e7866adc3366e1fffffffc1feaabfaaab73cfeaa9dce7f554ee708448f5ffff7f5bfb7bfdffb207d704050008f5fffbff5bfb7bfbffb207d7010240c5d7ffeffd7bf6efefff48c75c040903fffffffffffffffffffffffffffffffffff,0x1effa1fff2000200000888202440ffd300907fa4090009024080440240ffe00001f8227cefeffa3f600e0cdff84ba3aff47e8ea4804413a77490211e8e8803b01e00ffe6220220ffcd00012402208003ffdff400001102008204208904012407ff22040203f8c11f8a5c4c0268671cd7800262106447f527b10009d3bea8fa0ffffe890809206089f3bfbfe8fd8038337fe12e8ebfd1fa3a9201104e9dd240847a3a200ec07803ff98880883ff340004900882000fff7fd00000440802081082241004901ffc8810080fe3047e29713009a19c735e00098841911fd49ec400274efaa3e83ffffa24202481ffc28034000fc01680000060000000371c1700,0x423080102101fcfbef7bd5fffff77fffffdffffbffede79e6f3ffffa00007fff6afff9ff7ffbffedbcf3cde7ffffffffffd000000000000008008000000000030c200002e382e04002afbef5be800000007800000000000006c039c1e120000010de47016e4530e078c30000000008000000c42000000020],
pack [0xa609082048434b54922011b5490481fffcc017008a009023ff4e452080449024f69e9ffe0005984ef5fdfdebd3104064430d4984103211f4e2000238045004811ffa72290402248127b4f4fff0002cc277afefef5e98820322186a4c2081908fa71000103fd554aaa8000783cf7fffaefebdcaf7ebecfd554aaa8185fdaa5588220003fff5557faaaa00000000000000000aaabfd555fff800000000000000018187ffdffffdffe000300001ffffe055548c30155623180aab118f7bb70a7f92815bfb7802005ff9d7040503f70a7f96015bfb7804005ff9d70102433a29fe58057bf6e01000ff3f5c04090c00000000000000000000000000000000000,0xffe1e210bffff2000200000888202440201300904024090fe90243ff440240203f000018238f30d20bc62001fcc01ff7a3a00b8e8ea4804413a70490211e8e8803b281804019a20220033a80012402208000004214000011020e82042089040124004022040203f8c11f8a7ff7fd9f9be3287f8262106447f527b10009d3bea8fa00000089080920608e3cc3482f188007f3007fde8e802e3a3a9201104e9c1240847a3a200eca060100668808800cea00049008820000010850000044083a0810822410049001008810080fe3047e29ffdff67e6f8ca1fe098841911fd49ec400274efaa3e8000002242024800000000400003fe8f800001fffc0001ffffff0,0x1bfff7fefdffffffffffc2affff08bfc220202e3c2e12586190cffe05fffffff0957fffc0840402124b0c3219fffffffff0200003f8001ffff7ff7e0020c007830ffdfffffffffffffeafbef5be901e003fffffdfff800000013fddfefe3fdfffffafbffedfbabfff85fc3f800fffffffffffffbfdfffffff],
pack [0x18000484102422a6aa4910096aa48254c2110208cc45004816d00022904022481200006001d1d4fff2701c04e00888201220f2f442080908000100014662280240b680011482011240900003000e8ea7ff9380e02700444100910797a2104048400008000bc000000007ff80001a80008c109808c1098010000000780202000077ddffc3370000000000000000000000003f00000000019b8000000000000007f80000668dc3346e000030003ffffff5000120ca80009062a00024337bb55f7fdf79fffffff55fdf7800a20287f53effbbcfffffffeabfdf7800a08127aafbfeef3fffffffaafeef380282049fff000000000000000000000000000000000,0x855fe100400001000100000444101220ffc880483f920480048120802a01212020400207dc0c20c206014eee000fd8400007e00000124022080072081080000400045e667e60110110334874749201105d380020080000088100510212548202921841110279980420804100000000000000005111081220000000800400000000000000548414919f7030830818053bb8003f6100001f8000004900882001c8204200001000117999f980440440cd21d1d248044174e0008020000022040144084952080a4861044409e660108201040000000000000001444420488000000200100000000000000152105246003ebbb3f3e3000603e87560000000371c1700,0x192f37e61d9d603041087ff00007880ffdffffffffff7ffeff7d001ffffff800795031f7ffbfffffefffdfefb57df7adf4ffffffe77fff0ab66e309fffffff9fffc220202e3c2e04003ffffffffffffffee7ec5bbfffffffff90a5bc8e0e12020128e8732ce8270e606c0c07ff01008485554ed613a6669a2]] [ pack [0xc05ef7af70000bbdf5d800000000000000000000000000000000000000000000000000a0bf9f0505fcf8283bf3c],
pack [0xc0ffffffc00014420a20000000000000000000000000000000000000000000000000075940603aca0301d6440c0],
pack [0x1f8060000c03000060180003]])) (inflate 9546 3058 (minus hi lo) (lookup2 3058 15 497 28 [ pack [0x1a03],
pack [0x2e96],
pack [0x7827],
pack [0x148],
pack [0x473f],
pack [0x52ff],
pack [0x0],
pack [0x3fff]] [ pack [0xf788e29],
pack [0xd4486e3],
pack [0x31d2ef0],
pack [0x25100],
pack [0x6f70d8d],
pack [0x7b6f37c],
pack [0x6041121],
pack [0x8498ede]] [ pack [0xe0dd3cbbe73ec7775eb7f800e6bfffc73ffdfbef048017cc4f2001bbb8b3943f78003cff0fb8cddb3b9b41d080e7b2844bad001add3021ec2402d380c0777ad001add3021ec2402d380c07749c00000180006f009fe5bc003c0129f801002cc16000123f1ffff7397fff9a8000208a051e48cffffbc0006f0eec337c14f067ed7c400297c018d7f980a5f00601ec01dbe131fefeff7fffe002afaefffcbfffffffef0000de1dd866f8c86792025c81ff8bedfdeff37fe2fb7f000003f860bcacd01adcfffc7f7fc50043e7ffee000000c0f0cfd608be01929cfc32303f5e80c70f0427fffffff9e50001850007e5ff798677fff2f008c340ffffffffffffffff,0x377fbffff9fbbfff0128cef7fdccfffc00001816ac0003ff7607ffe00627066e84081c001b0102bd763d20c43c01a05212a884000c0350bf80b01c39c2869c619b9ff300ffd1f67e1eff90b9e7ce3bffe7af3bdfc77c1ba7977ce7d8eeebd6ff001cd7fff8e7ffbf7de09002f989e40037771672dcf3e71dfff3d79defe3b],
pack [0x5fff308018c5000be6b7ffffdfc3003fe4024400fb7820000248034cdffd77e4cc0124990c08005b398181db0419900003ad001add302128284d7d9d3de7fad001add302128284d7d9d3de7c93c018000000169c61800000005029f83ca23b9feffffffffffff7397ffffa000bf5dfe0e1b737fb7bc0c00f0eec117c03d023a40400e2fc3fe77ffff81f0ff9c00111241feff9440d7ffe60028104500019233fedef03001e1dd822f8e823dbba00000a0b9233bfff8280648c87f0c0000b263bbfe5eb224383a1cf21ff87ffcfb036c000f0cfd608ba30002cfd36fc4ff87ff0d3c25ff803f1c7f06dffc55bf9f0a097a608c4f8704bd344d3fffe7fffffffff,0x3899b067f9fbbfff0128c2c13dc0ffef40131896837fffff05fffffffff6569ed8dc0d461b5debfd767d692a7dc1397f87dee4026c19505a4e461009ec839c7606360c50ff51c018eee610f90030007f01bc04ff988bffe6100318a0017cd6fffffbf86007fc8048801f6f0400004900699bffaefc8018003f80de027fcc4],
pack [0x600fefa4e7377ff75e97e0003e83003fe400001000080803024a02fffffff824480025995c081027e000460000e7b5000070000de8302128200ad380fd32070000de8302128200ad380fd323f000000007ffef029bc2258ec0507ffa000024603241ffff3fffffffffff9a80002aaa000648cfc920c00009582144038082890000000280c919dfffc0003246500001241feff92301fffe60020155500000001f2483000012b0428807828900000000000a1202bfff800004809008080404bca450080c91402033ffffc3e66d27b006c000cfba09f745ce528db0295d0b5900c8233987c0038001e00001800001e0a0118001ccf07fbcc07bffe7dfffffffffff,0xf047ff845feb0121f3c13dccffef4003188563fffc4e89fac04006270f0f80080c001b0102b742300000000120521388a4006c5b5fbf80b65049c0829fc80017f350ff7f0000e4f980bfe7cfffd8e610c000264c01fdf49ce6effeebd2fc0007d06007fc800002000101006049405fffffff5ff3e7ffec73086000132],
pack [0x400120800004000bc7dfe00027c3003fe40070000008070002487afffffff3e2c40024990c08085fbb9b01db8401950003fd001bfd3021282000518000677fd001bfd302128200051800067493c00000066786000180000000507ffdc17360203000123f155597396000028000208a050648c844a0000009082022001480450000401280c018d7f984a030062e0b9b000121f801018000000281045000b92321128000001210404400804500005080004b8031aff30012e00c680734039b676010000800400021c5007c02250000000000c08a08114000000eb36912cb5e80c70c042ff803f1c1e00001980007e05f799877ff3070080c40ffe7dfffffffffff,0x3019b067f9801fdd0129e2c13540b6ac800019054000004f0402c05ff9d70f0fdc18df999bdb37b7423000c4023be6efa47f46000f215f1a00001c39ee879ff6467600a0ff7fc91914e18079000000180000000018880024100000800178fbfc0004f86007fc800e00000100e000490f5ffffffe3c8000000c000000000c4]] [ pack [0x1fb77ff3ffffc6018389005808016d05803f986eeff8031002eea17ff3dfffd00f020f8003fff0000718c1f40038c6000003039ef819e9783bdf9f9179daf],
pack [0x1f9bc79070003b90000010effc3eff810effc3eff80001fc3f7f0fc03f87ffff08001001000000800e00003147ffffff7effdeeefffffef7],
pack [0x200000c008003ff8580bbfbfc47fc007a3ea17fc007a3ea17ff1c03c200f0a0f887c000ffff99ad003c00cc6e0003ff4792678d1470a5177977856b],
pack [0x1070110000039e00038f8a603f90d260020600c0000020600c000000220000800020c7800ffe007f91ad1f43fc8d6e077c0ff9ed99ecfd00080000000000],
pack [0x611bfc607000006c00000000000000000000000000000200008000000000300100006e520000037290000000001000128b80ad1701700568]]))); let yx := (inflate 9546 3058 (minus hi lo) (lookup2 3058 15 377 25 [ pack [0x5070],
pack [0x4708],
pack [0x7fff],
pack [0x0],
pack [0x37c2],
pack [0x7e7f],
pack [0x3294],
pack [0x4d6a]] [ pack [0xe9ed22],
pack [0x125ffff],
pack [0x180442],
pack [0x1e70001],
pack [0x19b8d1f],
pack [0x1e27b1e],
pack [0x4a08],
pack [0x1ffb5e7]] [ pack [0x9ffc0c3fef7ce13cbd4805ff23c0000000003000e97007000200780080300bc68f7fc00000010a5f9b9ae1dbcd082012278db37335f066000848000100e5f8db37335f066000848000100e5c93f7f4010aaaef03f180108240007f45c9776024313412208bffffeffffff800016bbe05066eef8d80f3a040001022801600440140e51000c4dcf7d984a03137384bbf02012100660dffff7bd804822800b9333e3613ce8080a222cd0712cc25e459de00018131a0000002e04c796f80201befe0100408334033338a31fffddaffbceec0813555f6aabfe03bf6037b6cca5ffff5d3ea5ff7fe6fbfffffffffffffffffffffffffffffffffffffffffffffffffff,0x3099b063e0ffffabfcc1e2c13fffffed72ff1008300003ff8c02c05ffff01f03dfffd3f980dffff68802c0e7c23bfffddef6d1ff880236bf81f01c31efb5fd76467666000055c919fef10fc0e7df09e7e7affffff9b3ff8187fdef9c2797a900bfe4780000000006001d2e00e000400f001006016073ef84f3f3d7fffffcd],
pack [0xc4f1e3dfef7cf9b47891f0648033803fe480792004880788004802fff77fe822437fe5995c4b1a205b9be62bff09b533b472bfec02f1ef28284000810080872bfec02f1ef28284000810080be037f77f5777a901da427d0cab5efffac92aa0200020000015559739600042ef61619e0510040044a433b9d959316683968acd13e25a1282008057f984a0802006495113400004672c00019bda85d77808a098811280ceb3b2106045009045258458a0014a0988eff30052826268473cb7df676000060033003b1275de3c0225000ce833a2caaa0955400f443db1a013ed1ffff5d3ea5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x32ddfb745f044054fdea1bed80000012b0740b85488003f98c02c0400007104cdddd5d409b5debf14230c0e7c001b942212937cee77949a081d64c78efe7fabf373c04f0ff6ae4dcde848f3f09dfcdb8085ffff279b89e3c7bfdef9f368f123e0c90067007fc900f24009100f10009005ffeeffd1f84efe6dc042ffff93cd],
pack [0x5f200c24084226402149edff7800003fe4003000e978070000487bfff77fec3b70013cff0fb8cdd8221b81d0c90992844b8d22521d3021ec2c4000010047f8d22521d3021ec2c4000010047c8c001b7fcaaa80026a407482575fffd53dd1602407ffedc0e1559fefe00062ef61aaab050efff876fb00d9ff0eec337c17f867ff5e400295dfffefffc0a577ffffee8f6ebece03660c0001000286000404bb7761dbfc0333febfdaeeffeaefdbfa5c940acbb777904c82b2eddd93f8f56ba0342000040033003302001000000000003033e1051000a201f0803efe72021d1ffff5d3ea5ff7fe6fbf9fffffe7ffffffffffffffffffffffffffffffffffffffffff,0x5a204884007e000010004124000000280100980040001d9fe0000000007102085cd9ed91b87dec1763d20c43e3bffc2212926026739400000460c38c2869820cad204f080c0db3bde929f30e611321fe7b0c42da64be40184810844c804293dbfef000007fc8006001d2f00e000090f7ffeeffd987308990ff3d86216d32],
pack [0x200120800004000000900000000307000a7840de00060877f82780000000080000000000000102000000000b4de605000070224000c0460313b28202ff98070224000c0460313b28202ff98080000b7e4eefc0022a406482430eff6834a62ce5459e0000d5559fffe000206f60ebbf0000b3300000005990001000800108001202a50000166637d980000599960135241ede01670c0000000001867800000000c97c01332cafbaabff6aaada7a015e0a4012023fbf8290048093b8f4038baeacc008c4b30023024f21bc7bb7f9b016f321f5dffebbfff03bc401207e4c1fffffffffffffffffff9fffffe7ffffffffffffffffffffffffffffffffffffffffff,0xb044597c4054002802c1023f0001428b000d700003f98c0000000000000cdb3b0120005923388802c023c0012040580000310002290500200000ecb1dab60625f3007f6ac018dc880f09000000200000000218840024100000800000120000000060e0014f081bc000c10eff04f0000000010480000010000000010c4]] [ pack [0x100000000640001ffefffffff800013fffffffc86fa637afff7eaffdfe3420fdcb630c10104e21b00aa802802802a80],
pack [0xc000000067f80000000000003f1fe3fffff00315d55af8906069bfdf8a5f69c3f734c5ffbce1fbfa0575175175056a],
pack [0x1000000001ff8000000000000000003fffffff807fc73872f9f9740207c1de63b48033e8ef31da401502a4084085014],
pack [0x800000000000000000000003f1fe02460000068008400400001000061a0161e00cbf18107ef1b04aaa0a82a82aa81],
pack [0x1ca0000487e000200000000000000000000000480020000000000000000000000000000000000000000000000000000]])); Veto.mk 9546 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3238001940be081090b0ffffffffffffffff,0x5cffe068340f7ef6f7f0000000000000000,0x940001a8140f78000007fffffffffffffff,0x36bfffe542a0007fffff8000000000000000],[0x1403fffffe1f08000007ff8000000000000,0x1400003c1e0108000000000000000000000,0x3c1e0000000000000000000000000,0x3ffffffc020010ffffffffffffffffffffff],[0x5f7fffe8341ffc252d87fffffffffffffff,0x3f4ffffd7ebee77fffbfffffffffffffffff,0x31f4020542a1081090f0ffffffffffffffff,0x60bfdfa8140f7c242080000000000000000],[0x88ffffc3f5e17ad2d470007ffffffffffff,0x3ebffffd7ebe10ffffff8000000000000000,0x1188000000000000000000000,0x31f402040200003dbdf7ffffffffffffffff],[0xfcfc00140a1086f6f7f0000000000000000,0x323001fbc1e1ef109080ffffffffffffffff,0x3c1e000000000000000000000000,0xfcffffd42a010ef6f7f7fffffffffffffff],[0xe8bfde03cbf08006f707fffffffffffffff,0xfc40204020118ef6f7f7fffffffffffffff,0x303fffe6bf5ee77fff8f8000000000000000,0x94000180001188000007fffffffffffffff],[0x31700002bd5ef79090b0878007e001f801f0,0x38b40206bf5f081090c0ffffffffffffffff,0x7cbfdf940a1ffef6f7f0078001e0007800f,0x38300002bd5e001090808000000000000000]] [6, 19, 24, 45, 49, 51, 59, 61, 62, 68, 69, 82, 89, 111, 113, 116, 121]) (let caps := (lookup2 1289 15 71 14 [ pack [0x70b8],
pack [0x3287],
pack [0x2620],
pack [0x76bf],
pack [0x820],
pack [0x292c],
pack [0x3841],
pack [0x2a20],
pack [0x7b6d],
pack [0x20]] [ pack [0x2c71],
pack [0x2c68],
pack [0x1c19],
pack [0x31fb],
pack [0x0],
pack [0x387a],
pack [0x1a62],
pack [0x2a3b],
pack [0x317d],
pack [0x2000]] [ pack [0x85c23abffc108f0fb2eef0231e9dcaba281ffe94b31c323203f9a00000b082e7409080803510132ff8fee208d095bf06064a07ffe1006a20265ff1fdc411a12b7e0c0c940fffc93747f80011fc20816006208160066111cf7e0fc191154001982f0f458d18446086bf9000660bc3d18d64446182357ca00200d007207ffc00f38d8d1b042fd555557ffa95d4dd4be1d9dc61861906191fff3cf3aeb9ebae7cf3c],
pack [0x1c18103d80a895024e79ffd1e4b81a3dff10c04c94001b79e2bc06050420748ad400883c014c0001207c09020880000029ffbc6504000298000240f812041100000053ff78ca0800376810083671810a817b810a817b88003f002005eee1fb920420cf6e8fb402e758fe3e97010833da8fc682d19d47f1ed6ae4d726978060810e8e8eff8e702aaaaae065402a02a06bd3dde79e781e78000b2cb2aaa9aaaa6cb2c],
pack [0x188580233f2b400f088288f1a2cfe980a31f1f8dc02200032f93864004008c023202440c05200083087bf91e00af6a402006098d04000a40010610f7f23c015ed480400c131a08001f601000250a01029f0201029f02780187000000e0014593140d0e21a8803826c481109b45034389a80238009b24088c64e42721b57f6700d1a9a9fb8e7000000060600a00200461f1fe28a28ae28afff820820820820820820],
pack [0x2e00002008040000e0200dfb858680080000040c0001802029000000400b000220000c0010000000787001e0000000021f9b5880000020000000f0e003c0000000043f36b1000002f2010001c320000810200008102000003000001e001400000200a456910007e049110000008029169440041f8244890811808c0290000000169691b35afd555557ff00000000075dddd04104010401ff820820820820820820]] [ pack [0x7547f3efbf40040000],
pack [0x3e7a87104030040000],
pack [0x435880820085512000],
pack [0x1a2080000c0000000]]); let marked := pack [0x800002008000000e020000001000000000004000001802000000000000b00022000000000000000000000000000000000000000000000000000000000000000000000000000000200000001030000000000000000000000000000100000000002008450110004004110000000802110144004100204800000000002000000001010100000000000000000000000000000000000000001ff000000000000000000]; Trim.mk 1289 [caps.take 5,caps.drop 5] [ pack [0x1f7a3dfdc07fff72f17dff1fdd697638bff6e03fffdde7fdfbfc7fffffff4ffeddffff77ffdffffdf07f0dfffdefefeffe0fffffffffffbffffbe0fe1bfffbdedddffc1ffffb3f7edff97fff6ec7ffffffffff771f079ffe7ffbff7efffebffee7d2f73afeefffbf7beeffffb9f4bdcefebbffbefddfb7fffffffffedf80fbff2efefefffff02aaaaa800ff07f87f81e2623fffffe5ffe4007df7df7df7df7df7df],
pack [0x1f7a7ffdc07ffff2f17dff1fdde9767ffff7e03fffdde7fdfffc7fffffff4fffddffff7fffdffffdf07f0fffffff7efffe0ffffd9fbfffbffffbe0fe1ffffffffffffc1fffffffffdfffffffeec7ff771f07ffffffff9ffe7ffffffefffebffeefd2f7bafeefffbf7beeffffbbf4bdeefebbffbefddfb7fffffffffedf80fbff2efefefffff02aaaaa800fffffffff9e2623ffffffffffe007df7df7df7df7df7df],
pack [0x1b7a4fddc03efaf2317d771fdde8607fde20003e7fdd673dbfbc75f87ffd02351837e3786a81ad7dd07f0bfff297f9f4d40fffff27f8d5035afba0fe17ffe52ff3e9a81ffffe4ff7d42fffffee831bfffff91bfffff91aee7e7ffffee880a7c0efd237b04ecbbabf62e0200fbbf48dec4e3b3aaefd97011ce76ffb7e9e807afe2e4e4ef12e70208208000c646347a6180001b7fb7e1cf2e007c209f1047c411f082],
pack [0x1f7a7ff9c07ffff2f17dee1fdcc9767ffb37e03fffdde7fdcdf05ffff9df4fffd5fd3f7fffdffffdf07f0ffffefffffdfa0fbdff7f5fffbffffbe0fe1ffffdfffffbf41f7bfefebfdad7fff7eec7ffffffffffffffff9ffe7dbfd7faf77ebfbeefd2f5baf4effd3f790edfff3bf4bd6ef4bbfd3efdc8b6fffffefff6df80f9ff2ef4f4eff7b00820820003e17a3631060001fedcf2fb7e00009f0447c211f0827c1],
pack [0x1b786fd980029af2b17d661fdd20066fda2000011adde73dafb005e279dd013710353f786a80ad6df07e0bfffa7ffffcd40fff9227f8d5015adbe0fc17fff4fffff9a81fff244fffc006fff7eec13bffdf613bffdf611aee785fdbfae000a780acc035a04483b83f4000000f2b300d68442a380efd00001ce77efbf69e80029e2e4444e326302aaaaa800fffffffff9e2623ffffffffffe007df7df7df7df7df7df],
pack [0x25fe14045af72717d880a4009565f63f7e033aed4677dcdb07ffd7ddf4ffcddfc1f77f95fff0020740022096fcf8e2e09b46dfb47f2bffe0040e8004412df9f1c5c1368dbf68fdfd16ff76ec5ff771d04ff771d0480007dbbd77af77e1fd6e7d2f03ae0efbd3f780ecebfb9f4bc0ee0bbbd3efdc0b660009804c0150099ff2ee0e0e7de202aaaaa800fffffffff9e2623b6db6d5b6d4007df7df7df7df7df7df],
pack [0x1f78003dc07b45000000ff1fdde930003ff7e03dc1000080324c02008622044ac18bf00717de42fdf07f0dfffdc42c6bfe0ffffddcbe2fbc85fbe0fe1bfffb8858d7fc1ffffbb9701ff800082e07c5023f9fc5023f9f9ffe07fff0041ffe9ffeefd2f7bafeefffbf7beef9f0000001c0be004780001f07cfff7fc738df80f35500befefebbd0020820800f5a9f89f8800601cf3fedffede000417c105f0417c105f],
pack [0x1f7a3dfdc07f6ff2f004ff1fdde97608bfd7e03febdde0c5726c7fbfffff4fffddfffb7ffedffffdf07f0ffffffdbfffd40ffffffffffdbffffbe0fe1ffffffb7fffa81ffffffff7dfdfefffeec7fffffdfcfffffdfc8ffe07802ffe1ffe203e00000700be00478003e0ffffbbf4bdeefebbffbefddfb7ff78e73bfedf80eb2b00febefec5f02aaaaa800fbffdffdf9e2623b7fb7f1b7f0007df7df7df7df7df7df],
pack [0x1f7a7ffdc06ffff2f17dff1fdde9707767f7e03fffdde7fdfdfc7fffffff4fffddffff7fffc3fffdf06f0fdffffb76fffe0fffdfd6bfff87fffbe0de1fbffff6edfffc1fffbfad7ed9ffffffeac6ffffe2ffffffe2ff9ffe7ffffffefffebffeefd2f4baf2efffbf7b6eefffbbf4bd2ef2bbffbefddbb77ffffffffedf80fbff2efefefefff02aaaaa800cf7e7fe7f9e2623fedfedffede007df7df7df7df7df7df],
pack [0x1f7a7fe5407dfff2f17d99041cc8667ffff7e02e7f4de7fdfdfc7ffffbff4fffddffff7fffdffffdd05f0ffff7909133fa0fffbfedffffbffffba0be1fffef212267f41fff7fdbffd8ffffffe0c7fffe62fffffe62ff9ffe7cfffffefffebffe6fd2f7bafeefc7997beeffff9bf4bdeefe9bc7be65dfb7fffff7ffbede80f9ff2ef2f2e6fbd02aaaaa8003fd9fd9fb9e26237df7dff7dfe007df7df7df7df7df7df],
pack [0x1c027fe4003cfaf2f17d990001e9767767d1e01e7fdde7fdf04c7fbffbff4fff1dffe70ffedffffdd03f0fdff7fad79fde0fff97fffffdbffffba07e1fbfeff5af3fbc1fff2fffffd8ffefffc006fefde0fcfefde0fc8ffe7cfffffe1ffeb9feefd2f4bab2efc7807b6eeff3bbf4bd2eb2bbc7be01dbb76f78e70738c00078fe2eb2b202fbd02aaaaa800fbffdffdf9e26237df7dfb7dfa007df7df7df7df7df7df],
pack [0x1f7a7ffdc07ffff2f17dff1fdde9767ffdf7e03fffdde7fdfffc7fffffff4fffddffff7fffdffffdf07f0ffffffffffffe0ffffaffffffbffffbe0fe1ffffffffffffc1ffff5ffffdfffffffeec7ffffffffffffffff9ffe7ffffffefffebffeefd2f7bafeefffbf7beeffffbbf4bdeefebbffbefddfb7fffffffffedf80fbff2efefefffff02aaaaa800fffffffff9e2623ffffffffffe007df7df7df7df7df7df]] [(inflate 1289 58 (marked) [ pack [0x3040309ab7fbfff],
pack [0x3fffffffffffe00],
pack [0x3b382825065bbff],
pack [0xc6509ab1a0400]]),(inflate 1289 58 (marked) [ pack [0xc658b715f01ff],
pack [0x30002008a20bfff],
pack [0x3ffffffffffffff],
pack [0x0]])] (inflate 1289 58 (marked) [ pack [0xf3986404804000],
pack [0xf3986404804000],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x44196920804000],
pack [0xb381848f1a0400],
pack [0x30c640b715f1e00],
pack [0x866108a20a1ff],
pack [0x304039bfb7fbfff],
pack [0x30866925065bbff]]))),
(let baseCode := [ pack [0x476b65d2db4b74b860b65011433127b2463945da942d8ed17769bdb45b0b68b704342da2dc451d36a529b88a3b5b2a96ed5beb6f32cd1334664b2d9a332596cd13344c94acd13252b6b41aa3579a6ab6ea83d51b640443d8c6587286eed37bbb4deeed3769c755a74f4f4c128d322a3a68b4e9c755a609469a2d3a71d5698251a68b4e9d3d3d322a3a68b4e9d3d3d322a3a68b4e9a28f3528e9a2d3a71d569d3d3d304a34c8a8e9a2d3a68a3cd4a3a68b4e9a28f3528e9a28f3528e9a28f354a39a28e9a28f6a51d3451d3451ed4a3a68a3b3ebb3e3f7e3b96c5b16e5b16c5b96c5b16f62cee228ee228eecf3d91c5b63ab7228ec040da091bd8b3b88a3b88a3,0xee18cb0e686da2fb6e76ef3de65dbbcf765ec305d1645b32f616cebbbb53a33b1b62d917b64b696d2cd68ce6596da5b4b4bae27caaaab451fdb2dd70d4b654110d68848768bbb52bb2c7b91d0a927bb4dda45b2a0887726ef117bcb32084771a3774b2779772dcb72de77ff5eeda5b4b7df1b9f7c66370feeee96febddfdffbfebedb75ffebfb71dbeeea7ba9eee346ec144ef2ee5b96e5bceffebddb4b696fbe373ef8cc6e1fdddd2dfd7bb59ab37d7db4e9bbd374e396ddc4b712d8d0447bb116d2d85b0080ec843101f6f2db2dd4352d90110f7c6ed776bb696e970c16d20248b31273332c628dda946763b45b45dda6f6d16e08685b45b88a3a6d6a53711,0x5e65c70236c5b42f769b3b1335a339965b35a339965b4d466a75744dcaaab52eb89f2aaaa63aba1cb29579d6d58d71b912841a489127dc31961cd0dda9a1b1b2a0886b44243],
pack [0xdf3a30ca7e2fd2f9c6fc9b5a7764afe9aa9cf3ae4f4b6fb5eca57fed7eafdafd6d7def6bf56f7ce21ca7eadef9d18653faeadefaebd8d763321d67b1990eb3d8d763245a9d8c916a79c32876e7b529f9876d23f7ced6f7b5bd6aa9edd94aff652bfd94aff3779fcdae3b9bbcfe6d71dcdde7f3779fcdde7f3779fcdde7f3779fcdde7f36b8ee6d71dcdde3f36b8ee6d71dcdde3f377ff6f7ff3778fcdde7f36b8ee6ef3f9b5c773779fcddffdbdffcdde3f377ff6f7ff377ff6f7ff377ff6fdffb77ff377ffdeffe6effe6efffbdffcddffddcfddcfddcfedfb7edfb7edfb7edfb7edf952679526795267a655f4cabed977d32afa655f6cbbe5499e5499e5499,0xdbb7ad555edf6bfeedfd6eef5d7f5bbbd57fce37f7d77eabeddaabfff5cafa6ededbf5dffd2fc5f8bd94e662eb3f17e2f9c2b9287673c24cfbebf3dd6f7cf75bdf865673dafeacb3afabebbddbbef652bf6d7e7badeec95fb75ee6f6bdb7ec93afcaa9fd5fdbf6fdbf36ff23fff77eefd6ebef7d18d7c7bffffbfe47ffaad55a47ff822d045b004017fc11f047d9275f9553fabfb7edfb7e6dfe47ffeefddfadd7defa31af8f7ffff7fc8fff55aab48fff045a08b600802ff823e08fb91d5ffeb5fabf57e35ced832a872efabf6bf3b5bdf3b5bdfdb7fb6fdb7c5fa5f38df876b1ef64afe9db539e7ae4f4ddbed7ed7b295ffb5fadafbded7eadef9c4394fd5b,0x75d79c6afdb7edbeca5769d7653998bacf653998bacf5936cac4472484d26670ae4a1d9ccd42238804ce7b8c0968e7115aedd8d9f3efb76f5aaabdbae57b6de7badefc32b39],
pack [0xcda6b6414801101d1410684991040200808410804130263020a0188c08811811246c6460454b368acc148a966d35b20a4042422260400100012080800090404001000221040008841c6003003f00001c3108b84102121100100208204140310500c414023c4564f10b89e22b27885c4f1979bc4564f11593c65e6f11593c4564f1979bc42e27885c4f1979bc42e27885c4f1979bc659a8659bc65e6f11593c42e2788ac9e21713c65e6f1966a1966f1979bc659a8659bc659a8659bc659a8d966c659bc659a0cb378cb378cb341966f1966c4f9c4f1c4f1882208822088220882208823e5da3e5da3e5da2cb3459668f2ed1659a2cb3479768f9768f9768f976,0x810200410204607044204a244c081289100c68a0851008804140201110080980488044031101002004210011040400801c6c0016001e6000708040812110204844c212111818042102018888198630500c4408102422080623028418516920a4021618310310441104225fb9464608c1124363316b46d99c4443657288d9bb3772e4db9bb7377db7cc45ca972a4148042c3062062088220844bf728c8c11822486c662d68db3388886cae511b3766ee5c9b7376e6efb6f988b952e54a1ac1318902204408515241508a94422046040848440848460804022011002203a28219096210402004010820804130098c08c0828062302248d8c8c08a966d159829152,0x44c0d120910088060a0100010840044101084004410182003c199803630c1f1b00058007f3eccc06db03f0e36e06346cac00863408830204008204080408048102422610908],
pack [0x21c4cfb188c10c0e1811f627cd8b12877c6bcec0bcfe16083158988208410410da0314104280870df31885010e267d8c41b139a19063898e7dfbfec73efdff63898e7bf7f639efdfde6e77efbf43c79e3ec6df3d1d89cd43eff1d79f62b1318ac4c62b123c20f2f0c1e5e10797860f2f001c3c20f2f083cbc0070f083cbc20f2f001c3c30797860f2f001c3c30797860f2f001c3c004280043c0070f083cbc30797841e5e183cbc0070f0010a0010f001c3c004280043c004280043c004280010c0043c00420008780087800840010f0010b2f1b2f9b2f9802008020080200802008020000200002000021008420108000108042100840000800008000080000,0xa27dfe3af9f4107003208194320820650e0470c0810e0870503c5f911817e7fc2870438310c11823063fcfbfdff4608c1e6ff3dfefde6cbb748047789cd1de2734dd89cd0418fb1cf9fc8777847198ac443a08ef139b16261c830818e85cb17f120107308100401004411fdc444008010db01890f7a03c4c444045b888841083b8e4edc1db83efbee4476c9db262fe24020e610200802008823fb8888010021b603121ef40789888808b711108210771c9db83b707df7dc88ed93b64c2f22318682104208e83963ec57cf521041047627347627371624012009182181c3023ec4f9d8b1287bf8d79ec0bcff85820820c562620821b406282085010e1be6310a0,0x4320e1d110e0870715898f898ff3eff7fd8ff3eff7fde3e33f1ffe7bffbfdf9bfcf7fbf7f3efff37ffbbf4f377c7387ff7cf6fefbf7b44fbfc75f3ec0be7c28ef139a6ec4e6]]; let ends := pivots (width 4651) 15 baseCode; let startsPilot := (width 4651) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 4651 startsPilot (fun x => ([ pack [0x3dfe77e7fffbfe7efdc7c37bdf9e6bbe1a5e18305affdffbbfffb7ffff3edffffffffffb555f8e3f],
pack [0x3dfe77e7981bfe7efdf7c34bc3060a3e1bdefcf35ae3ddb2b55b35aaff3edfffffffffdf555c7fc7],
pack [0xd0027e6eff9007e7cf7c37bdf9e6bbe1bdefcf352ffc27bbee7b7f6011edcedb7cfffff540db6db],
pack [0x31fe53e7f7e2fe4eed37c37bdf9e6bbe1bdefcf3587f1fdb9fbdb2fdfe224b36dbf3fffe0156db6d],
pack [0x10227e06fe9c26e6c33c3021f9e6b9e1810fcf3503c535bbff5b7fe010ed800000000244443f1f8],
pack [0x20fe40879002fe140007c17bc3006a3e0bde180358039c9100090201fe2001407e54400155400000],
pack [0x3c1e37c100111e3cd9c0000000000000000000000280d420143f855f8f3ccfdb6dbdbfda001b6db6],
pack [0x3ce677c17ffbfe5cd9c0c3321f9e6a061990fcf3501ccbf82bc200a1f11e16bf802a002555400000],
pack [0x1d641540000024184830c302158a21861810ac510adcc00320002601371c040000000024001ff000],
pack [0xf84026fffa6862b1350079ca1441a803ce50a20ac303f88abf91547e2090000000000111000000],
pack [0x10985206e7e2900084960039cc180ab001ce60c0527d02482164840a482094000000002400000000],
pack [0x2d0020211019002235a00000000001000000000008a211a3955a32aa800248000000000044400000]][x]?).getD 0) (groupPaths 6 (width 4651) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x1c672000c007cfbffa7cf06b44fffcf83dffe7fffffffffffffffffffd7f9fffff5fbe0880e9fefffffff0047fffffe0b9fffc08001000208000021061067fbffffffc011ffffff82e7fff0200040008200000841841dfebfff7ff86fffffffd2bff003180020140050000004aa07f0042000001800031800201400500000954070fe008400000301e1292609304a49824c0042000c000000002000a002812a4a8713c38ba1c4f0e2e8713c3b9e1dcf0ee7877fc39be1c4f0eee877743b9e1dff0e6f8713c7c3d00e27877fc3bfe1cdf0e6f8713c7dfd00e278fc7f03ffffffbfa01c7e3fefff8ffbfae974bafb9fb9fb9c330cc33ffffffffffffffffffffff,0x263107cf8ad2bd70438e1effefdffffe180f568203213bbfa4b41f00032063f9978005c004c0930025e1cfffd710570ffc]; let hi := pack [0xa308cf7f3fe8304005830f94b90003004200180000000000000000000280600000a04017fff6000000000dc10000000b40000371f6e1edc38f000e60a60980000000037040000002d00000dc7db87b70e3c00398298220140008007900000002d400bfcc3dbdaeafdadfffefb55f80d7bffbaffffdbfcc3dbdaeafdadffff6ab78f01af7ff75ffffa02d6d9f6cfb5b67db3f1ad8033fcffffc11bba1dfc3ad5b5726d0135409b404d5026d0086004300218016c80b6405b2021101088086005a602d3016c84ddc7e2d9016c80b4c05b202d3016c84ddc002d909fbdfe7ef7f5bb801fcfdd6ef3f75bbc120904ffffffffffffffffc0000000000000000000000,0x29cae810752d428fbc71e10010200001e530a1700c06c440510020d3fcdc9c062877f03bfb1d6cff520c300028ffecf803]; let ij := (mergePlanes (inflate 2439 1046 (minus lo hi) (lookup2 1046 7 194 9 [ pack [0x30],
pack [0x32],
pack [0x4d],
pack [0x7f],
pack [0x47],
pack [0x59],
pack [0x40],
pack [0x3f]] [ pack [0x1c4],
pack [0x45],
pack [0x2a],
pack [0x1ff],
pack [0x174],
pack [0x152],
pack [0x170],
pack [0x8d]] [ pack [0x3e52a10001ffffffffffc0016c18da5feffdffbc0007f003c0297e000142004054027ffffffffefff8bfffffc185ffff7f2453fa10001fffffffbf3cf114fe840007ffffffefcf3c7f6ffffffffffffffc001ffffffffffffc000000fff80700700000000000000000000000001c01c01c009c03c38fef780000000000000000000000],
pack [0x3e52b16469add4d77dcf19806dd0c3fffffffffc0007f87bfc001c90c94202405442c000000002000400000020000000e704004800001782e2ff9f00f10012000005e0b8bfe7c03c7fede6e8e800000003801ffffffffffffc000000fff9c71c71c7a3d1e800003d1e8f4000009c71c71c709c23c38fffffffffffffffffffffffffff],
pack [0x3fffb16469fffffffffff9cdedd8dfbff9e23f57fff98f83c4d69c90c96b02407642800000000300074000003e7a0000e7d3affa10001fffffb87fc300ebfe840007ffffee1ff0c0565de6e8e800000000001f0000fc00004000000f8001c71c71c000000000000000000000001c71c71c701c0000016b580000000000000000000000]] [ pack [0x3e180000007ffffffbf000080000000001f9000ffffffffff],
pack [0x1a4488187f8043db0bfff000040000200ffff00000001ff],
pack [0x7ffffff800000000000000000000000090000007fffe00],
pack [0x400000000000000000000000000000]])) (inflate 2439 802 (minus hi lo) [ pack [0x1de800000004160141dedfcdf7fffe400bffffe84209207000007ffebc0000305821890000000000400edf08100400000017772bcfe736ff74b8dcbd27a4b45ffdefff3efffff00000000603342a3f89b9377ffffff00aa0f30f30ff87807fc7f5490f3cf],
pack [0x2060bc5fc04ebf2900100320822a2000400000c911cec0bc7ffbdd0033e4e0381c000cf9380e0700031203fa72b49e92d0889d43028bf0fecfe9cad27a4b4227610c0a2fc3fb35f2f86be5f0a50007040c0000041300aaf2ff2ff007fff80001fffc30c3],
pack [0x95e046a07840200422efc8c70ffee400386fec4d31d6be478007ff207ffffcfa7de76fffff3e9f79db7e026372f49e92df77efbfdee89d08898dcbd27a4b7dfbdeff7ba2742202351e046a3c0031b8dbe377fffbef0000f0cf0cf00787f80000ab6c30c3],
pack [0x34a1f010007b140d2dd00341870011bff87901332ce213100000000df8000000000100000000000040081fc048d0b616d2e000000211402013012342d85b4b800000084500804c808019010035ace40201088000000ff550d00d00ff80007fffe00000000],
pack [0x29589010007b10010800208c700001bff3a0000441048d8006ed820204efb3cca65e763becf329979d80200010539612c1a07000001046080400414e584b068001c0004118201c8080190100152cc00406378000000000002c02c0e078007007e00000a28],
pack [0x2d709b94a87bf24398b020cc7720a3bff3e00016ede61b9b8112331000d1b1cc261e76346c7309879d8836d1b8d39612d2f7700b001040000346e34e584b4bdc01ec004100000fdcae1fb95c3f7ce404073780000000000003f03fe007fff007ec7fc3aeb],
pack [0x1287646a0784020c6e0fdd3388df6c400406fecd131d6b0478007dedfb000030582189c0000c16086277c908470429ed2ce88724cfe736ff74211c10a7b4b3a1ca133f9cdbfdd02351e046a3c1831bfbf8c8fffffffff550d00d001f80000ff803803c514],
pack [0x3ffffffffffffdfff7dfffffffffdffffffffffbfefbf4ffffffccffff3e4e33d9e189cf938cf678627fffffffffffffff1fffffffefb9f7fbfffffffffffc7fffffffbee7dfeffffffffffffeffffffffff7fffffffffffffffffffffffffffffffff5d7]])); let yx := (inflate 2439 802 (minus hi lo) (lookup2 802 15 113 20 [ pack [0x6e01],
pack [0x6970],
pack [0x77ef],
pack [0x0],
pack [0x24e8],
pack [0x36e4],
pack [0x5b5b],
pack [0x6db3]] [ pack [0xd361],
pack [0xaf3bc],
pack [0x70c73],
pack [0xc8500],
pack [0x9087],
pack [0x7fff],
pack [0x8020b],
pack [0xffdf0]] [ pack [0x295e0fcffd80ebf29021dc8c706f8e000b1b69fbc49def8fdfff8ecebf000030180100c0000c06004007c9d9f053b7f7ede885240201362f7767c14edddfb78148000804d8bdd37f7fe6fcfeca521838786436df7dfff555d45d455fa82aaffa4b927e515],
pack [0x34bff070067b000c662fdd41878c49fff81d77a93a77de806000402dfb000030582189c0000c160862793f084f8409e93e5ff72fcde630d760213f52fd7f6901c8033798c35d8c83819905020087dbbbfa494733ff7ff555d45d455f282aafba4b927e515],
pack [0x221e943a03ff00004221dc32087d8e000c1bfbf304858c843800400cbb000000000100c0000000004006dfc0400000e1251ff42f0201002013010142db5f04210a10080400804ca1d0f943a1c087d87a7ac93fdf3cfffffafbafba9fd7d54ffc97edbcfbe],
pack [0x36be000000040000082021738f1200000c998121286f39e000000cdcbb000000000100c00000000040081f0048d0b6b6f7bff42f0000000003012342dadbdafd0bfc080400804001008042a1c102006406d39c473c7ff555d45d457f282abfbb6b927f555]] [ pack [0x10006749d1f8001f87157dbd6a35c],
pack [0x1fc077760000000000ffc36d694ff],
pack [0x3016036e06800607fc0000ffff00],
pack [0xc7ef7400000000000003c9297700],
pack [0x10800889000000000000000000000]])); Veto.mk 2439 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x78f6fffffffffffffffffe00ff820003ff7f7fff7fffffffffff,0x781f9980003fff8181f879ffc41ff80401888008800000000fff,0x780007fffffffff81fffffe00c0400403fe007f807ffffffff000,0xff81f80000000007e000001ff3ffffffc01ff807f800000000fff],[0xfff1f8003ffc7ff807fffffffc01fffffff80ff80ffffffffffff,0x7ffc0038007f800000003fe00000007f007f000000000000,0x0,0xff81fffffffffffffffffffffffffffffffffffffffffffffffff],[0x7800affe00000003e000000ff1badfbffffb7ffb7fffffffff000,0x87fff80000000003e000000ff1badfbfbff377fb77ffffffff000,0x7801f80000000007e000001ff2bb43bffffd7ffd7ffffffffffff,0x878007fffffffffc1ffffff00f45bc40000680068000000000fff],[0x7e9001c00380041800001003459c00400e88068800000000000,0xf87ff8003ffc7ffc07fffff00c0020407fe80ff80fffffffff000,0x7e000001ff3bbdfbf801770077000000000000,0x7f81fffffffffffbffffffeffcfe63fffff9fff9fffffffffffff],[0x7ffffffffffffffffffffffffc07fefffffffffffffff000,0x7fffffffffbffffffeffffdffffffeffffffffffffffffff,0x87fff80000000004000000100345bc40400e88068800000000000,0xff81fffffffffffbffffffeffcba43bfbff177f977fffffffffff],[0xfffe000000000000000000000046207f800080008000000000fff,0xff80000000000000000000000002003f801000000000000000fff,0x7e07fffffffff81fffffe00c4420403fe087f887fffffffffff,0x1ffffffffffffffffffffffbbdfbfffff7fff7fffffffff000],[0x7f81507880f101e7e0007f9ff2bf43ff80157005700070381cfff,0x7801fffffffffffc1ffffff00e050040000400040007ffffff000,0x87fff806400c801bf800006ffdfaffbfc01bf803f8000c0603fff,0x787e000000000004000000100345bc407fee8ffe8ff8000000000]] [3, 51, 53, 58, 59, 65, 67, 68, 69, 76, 82, 87, 89, 99, 106, 111, 120, 121]) (let marked := pack [0x30000020c0000000000000000000000000000000000000001800818c00000000000000000000000000000000000000]; Trim.mk 379 [[ pack [0x4cbe80848c0835d385e31011e00070bc62023c0000058002ca060018c0000000000000000000001c0000000e00200d5],
pack [0x43bb0efbd19a1efbfdfff07fffff7fbffe0fffffd296c94b6bdfffe31fffffffffffffffffffffe3fffffff03fd8f15],
pack [0x4c000104000020d402000f800000804001f00000000480024800000002108421084210842108421e1084210e04301ea],
pack [0x4cbf8ffdd19a3fffffffffffffffffffffffffffd297e94bfa5ff7e31ffffffffffffffffffffffffffffffe3ff8fff],
pack [0xf0070060c4020000000000000000000000000000008000401800818c00000000000000000000000000000000000000]],[ pack [0x4f20f1067ce02dd0000000000000000000000000228c91464b8008d8fc000000000000000000000c000000063817000],
pack [0x307b07f8831dc6180000000000010000000000000d7006b8063ff32700e739ce739ce739ce739ce0e739ce71c1c8e00],
pack [0x4c007004004020d0000000000000000000000000000c80064800000000000000000000000000000c000000060010000],
pack [0x7c7ff7fcf3fdefd80000000000010000000000002ffdb7fede3ff3e73ce739ce739ce739ce739cece739ce77f9dfe00],
pack [0xf0000060c0020000000000000000000000000000000000001800818c00000000000000000000000000000000000000]]] (inflate 379 296 (pack [0x30ff8ff9f3bfdf2bfdfff07fffff7fbffe0ffffffff37ff9b67ff7e73def7bdef7bdef7bdef7bde1ef7bdef1fbcfe15]) [ pack [0x7efffffffbdc07ffffc107c3e94fe4003fffffffffffffffffffffffffffffffffffffffff],
pack [0xfffffffffffffe94fe7ef9fc7fffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xeb3df5eccf9bf96bdffef9ab96bdffef987e61fbffecffff000f00f00f00f000ff000d0187],
pack [0xbffffffebfe3fb7bd1bffe3fb7bd1bfff7fbdfeeffffff00ff00f00f00f00f0000ff0a8147],
pack [0xa120c4408f83fb7b11fef82bb7b11fef906a41a8413ccfffffffffffffffffffffffffffff],
pack [0x495ceaf7f46c04a5e38106d44a5e38107ffffffcf3f7fff2f2fffffff2212211f2f2ffc638],
pack [0x14820001f07c0484fe4107d4484fe4107fff00010802000000f00f00f00f00ff0000f67cc7],
pack [0xfec31b7b3b7ffffffdffffffffffdfffc000ffff0401001f1f1111111fffffff1f1f1ffff8],
pack [0xaa3fff7fffd7c3e09f6bad403e09f6baffffffffffeffffffffffffffffffffffffffffff8],
pack [0xfffffffe0ff83c1f7ed75fbfc1f7ed75c57f15ffffffffffffffffffffffffffffffffffff],
pack [0xffffffffffffffff2dfffffffff2dffffff0ffc3fffffffffffffffffffffffffffffffe3f],
pack [0xfedff4877a3fffff2ffffffffff2ffffef80be03fffcf0fffffffffffffffffffffff03e3f],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 379 12 (marked) [ pack [0x89],
pack [0xef9],
pack [0xf76],
pack [0x18f]]),(inflate 379 12 (marked) [ pack [0xb9f],
pack [0x0],
pack [0xfff],
pack [0x0]])] (inflate 379 12 (marked) [ pack [0xe70],
pack [0xe70],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0xe70],
pack [0x0],
pack [0x18f],
pack [0x18f],
pack [0x106],
pack [0x89]]))),
(let baseCode := [ pack [0x2f16d12d96f8eadb70d4b3fb4db451db70d4a6764b6c5ee20b125b905b8a176c97b2d976a9bf72ffdb72edfdfb97fedb976ff1c2d96c2e385b2d85bc5dc112911ad4352ced516c417641442ec82885b20b59d7750d5354d6750d5359d4354d7754d535dd5354d3a93a28ea9acebba86a9aa69d49d14754d3ed0a503aa69d3bbb],
pack [0x3adfb7bf5fae5dfd5c4e7bf62be24cfd5c4e76fdefdb7fbeeb36febb7e9edfd9dfebf5fdb7ff047fff047ffff823fff823ffe71bf5fabce37ebf57eb7f05b6373be3139ef8edf8edfddd4d7fbba9afe76fdff6fdff6fdff7fdff7fdff7fdff6fdbf7fdbf6fdffffbff7ffbfeffb7effb7effffdffbffdffffbdeff7effffffff],
pack [0x22020c040200004c00001ff00080004c00001c3101100c10408c08080844031603804020109fdb3fc9db24fcfed9fe4ed927f4504022068a080440880c6a018886600007e220222020082304010460810109425094250d42509435094250d42509435094250d66b26e59a1a84a1284a1286b359372cd0d66a36cb3a86b366999],
pack [0x21823b04023cbb4df9bddff8c48cbb4df9bddd30c10e0c27b1fbc8f608fb830f838040200c9ffbbfc9fba4fcffddfe4fdd27f8604021070c080420860c7f3dfbf66e6f77e3d823d820f63ee41ec7dc8ec1044110441100411044010441100411044010441100408008042008220882208802040040210040807009c802040999],
pack [0x2002000402000040000003f0008000400000043001000c00000008000800030003804020009f003fc90024fcf801fe480127e00040200400080400800c00000002000000e00020002000000400000080010040100401004010040100401004010040100401004080080020080200802008020400400100408000000802040999]]; let ends := pivots (width 1022) 31 baseCode; let startsPilot := (width 1022) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 1022 startsPilot (fun x => ([ pack [0xf83dba78006c1000183fb3fffffffffea],
pack [0xf83db878000c1000d83fb3fffffffffea],
pack [0x398278006c1000d80920076dbf3ffc2],
pack [0xd83c3a08006c1000d83693f9b6dfcfcc8],
pack [0x8380208006c1000d809100000000002a],
pack [0xb81c0008000c10001836900a03f150b2a],
pack [0xf819b870000000000015b3fedb6ef74e0],
pack [0xf81dba78006c1000d82ab3f5fc00a8300],
pack [0x480db80800241000483633e0000000000],
pack [0x20050200004800009000200000000002a],
pack [0x50303a7000600000c00903e000000032a],
pack [0xf0250278006c1000d83fa08000000032a],
pack [0x2000b8000000000000360360000000000]][x]?).getD 0) (groupPaths 6 (width 1022) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x7ffffffffffffffffffffff0fe1ff87f0feff7fffffffffb2b2b3337ffaab7fffffb7fffffffffffff]; let hi := pack [0x72000000a5000000c018bc07801e03c0060300000000407fffffff8007ff8007fff800007ff87fff8]; Veto.mk 327 [(inflate 327 285 (lo) [ pack [0x1e3067ffe7fdcfffbdf91d1e388f1c77fff339ffcd57fe07ff81ffe0007ffff800780007],
pack [0x1ffe7ffe401cfffbc012e0200010008080339ffc9100000000000000000000000000000],
pack [0x1e0018001bfe300043feb3eddff6efefeffcc60036e80007ff81ffe0007ffff800780007],
pack [0x1e37fffffd6bfffffcffdd1e3f8f1ff7f7fffffffbffffffffffffffffffffffffffffff]]),(inflate 327 285 (lo) [ pack [0xc808000bbe10000306baf1e078f0101000020016affff8007e001fff800007ff87ffff],
pack [0x107ffffd6bffefdcffd4efdf77efefef8ffffffbffffffffffffe001fffff800780007],
pack [0x1ec8000003bc0000030033102088101010700000040000000000001ffe000007ff87ffff],
pack [0x1ffffffffed7fffffff7ef1e3f8f1f9999ffffffffbffffffffffffffffffffffffffff8]]),(inflate 327 98 (hi &&& lo) [ pack [0x9dddc4a0618514945252d2],
pack [0x3e022234ffffffffffffffff],
pack [0x3ffffffff5514508242092009],
pack [0x0]]),(inflate 327 98 (hi &&& lo) [ pack [0x2ff3dddcafffffc4ff13f0d00],
pack [0x3ff6000150000007fc1ff1fc0],
pack [0x13e9dddcaffffffb03ec0f2ff],
pack [0x2c1bffffeffffff8ffe3fe03f]])] (minus hi lo) [[0x0,0x0,0xffffff,0xffffff],[0x0,0xffffff,0x0,0xffffff],[0xffffff,0x0,0xffffff,0xffffff],[0x3fff,0x0,0x0,0xffffff],[0xffffff,0xffffff,0x0,0xffffff],[0xffc000,0x0,0x0,0xffffff],[0xffffff,0x3300ff,0xffffff,0x0]] [120]) (Trim.mk 18 [[ pack [0x3fffc],
pack [0x3ffff],
pack [0x0],
pack [0x3ffff],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x223fc],
pack [0x3fe23],
pack [0x3ffff],
pack [0x1dddf],
pack [0x1dddf],
pack [0x22220],
pack [0x22222],
pack [0x1dddd],
pack [0x33333],
pack [0x2eeef],
pack [0x1dddf],
pack [0x1e1e0],
pack [0x21e1c],
pack [0x3ffff]] [[],[]] [])),
(let baseCode := [ pack [0xffff],
pack [0xffff],
pack [0xffff],
pack [0xffff],
pack [0xffff]]; let ends := pivots (width 16) 31 baseCode; let startsPilot := (width 16) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 5 16 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 16) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H12
namespace LaneCover.Pivot.Shores.H12
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 61 63) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H12

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 16374562816 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 16911433728 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 61 63) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H12.gone occ
