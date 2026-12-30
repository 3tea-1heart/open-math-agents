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
namespace LaneCover.Pivot.Shores.H13
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x2e5d2b58a9d72a9d729cbaa3472e8e5d2b],
pack [0x24918dcaa4824e48248923aa6248e4918d],
pack [0x2499cedae4924a4924c9332b724cc499ce],
pack [0x3b6630251b6db1b6db36cc148db31b6630]]; let ends := pivots (width 134) 15 baseCode; let startsPilot := (width 134) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 134 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 134) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x6fe024da000000003ff9b7600000]; let hi := pack [0x56c13101b5001b50019b00004480ad82e]; Veto.mk 132 [(inflate 132 36 (lo) [ pack [0xfffffffff],
pack [0xfffffffff],
pack [0xfffffffff],
pack [0x0]]),(inflate 132 36 (lo) [ pack [0x430018400],
pack [0xff80ffc00],
pack [0x20ff043ff],
pack [0x0]]),[],[]] (minus hi lo) [[0x12461021204,0x1ff7d52bea4,0x5b96fdedfb,0x0],[0x1ffffffffff,0x0,0x0,0x0],[0xd68c1d18,0xd6ad5d5b,0x15055715ee3,0x0],[0x3f843f1,0x83fd43fb,0xaf7ffabff4,0x0],[0xb98c35646b,0x1ffffffffff,0xa8820d401b,0x0],[0x1d72803a006,0x1ff2807e00f,0x1572806a00c,0x0],[0x1ff3842a884,0xd7f81ff0,0x1ffe982b304,0x0]] [65, 69, 70, 72, 74, 75, 76, 87, 90, 120, 121]) (Trim.mk 55 [[ pack [0x233fff76ffe000],
pack [0x7ff800a9210000],
pack [0x7fffffffffe000],
pack [0x7ff56dee000],
pack [0x7ff56dee000]],[ pack [0x591fff76fffd91],
pack [0x27f800a921127f],
pack [0x7fffffffffffff],
pack [0x7ff56dee800],
pack [0x7ff56dee800]]] (inflate 55 30 (pack [0x7ff800a92117ff]) [ pack [0x3fffffff],
pack [0x3fffffff],
pack [0x3bdfbf7b],
pack [0x37bf7ef7],
pack [0x3fffffff],
pack [0x0],
pack [0x1dfdfbbf],
pack [0x3fffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x31a295821628d1628d23458828d151a295c68a560858a3458a348d1620a345468a57294a5749a294ad628d2345a3455628d2345a3456a669952e575354ed54ece575354ed54ecc55354cd233154d53348ca49],
pack [0x2acca7b70d5564d55615999da5666acca7ab329edc35559355585666769599ab329f652d4fdb7a5a9cd55655999599cd55655999599ddbbafcbdb8edbb573b57db8edbb573b57fcedbb5775ff3b6ed5dd7e3b],
pack [0x2088c692441040410441110930444088c682231a491041010411044424c11102231a8deb7a61b3d6f4410401110111441040111011149230d1ac924912661266c924912661266d649126639b59244998e68ec],
pack [0x3f77386dbbefbbbefbbeee36cfbb9f7738fddce1b6efbeeefbeefbb8db3eee7ddce2021082824c2107befbbeee3eee7befbbeee3eee76cc3104b6db66d986d98b6db66d986d98a9b66d98462a6d9b66118808]]; let ends := pivots (width 658) 15 baseCode; let startsPilot := (width 658) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 658 startsPilot (fun x => ([ pack [0x2],
pack [0xc43],
pack [0xc43],
pack [0x1],
pack [0xc41],
pack [0x400],
pack [0x842],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 658) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0xfe3aebc10538009fff5ff00160800003f8ebaf0510e0207ffd7fc05085ffcfbffe13cfbc00079df9f79e0003cfe9b41b1ab26800102ed59a40008877f268001f1f9a4000f90f]; let hi := pack [0x40020810538009000000001608000001020020510e020400000005084402c000110e38c0000c22871c600006111b41b0fb2692016fefd9a4900bef603688001b01b40800d89]; Veto.mk 581 [(inflate 581 262 (lo) [ pack [0xf081e10000000000],
pack [0x0],
pack [0x10116d80000020880aec00000100000000884000211000000000000001e183c38],
pack [0x3efee807ffffe1f77f403fffff0dfe7fffb319dfac6677780200000003e1e7c3c6]]),(inflate 581 262 (lo) [ pack [0xc088800384440604c4001c62e0d7e58778060004008000184066a04c0cc298842],
pack [0x3f988807fcdc41fc4c403fe62e0fffffffc4622051888887fd0ffe1fffffffffff],
pack [0x2eee8000767e0177740003bf3041a340eb31bdfac66f77843016402c42200440e],
pack [0x117f800001e0080bfc00000f00000000884000211000000f001e00000000000]]),(inflate 581 107 (hi &&& lo) [ pack [0x27f08ffeb7b5fff0f7e1efffff],
pack [0x0],
pack [0x27f08ffeb7b5fff0f7e1efffff],
pack [0x0]]),(inflate 581 107 (hi &&& lo) [ pack [0x277f0effc40080006000c000001],
pack [0x3eff7dffd484a000d001a000001],
pack [0x13ff2bffc080200030006000001],
pack [0x400080002b7b5fff0ffe1fffffe]])] (minus hi lo) [[0x200201000,0x303ffff00,0x3ffdfefff,0x0],[0x1ffffffff,0x0,0x0,0x200000000],[0x2fc0000ff,0x0,0x3fc0000ff,0x33f9f00],[0x21c00000f,0x2fc0000ff,0x3ffff00,0x100000000],[0x3fd46a3ff,0x1ffffffff,0xfc0000ff,0x0],[0x0,0x0,0x200000000,0xfcc060ff],[0x2d96c00,0x1033f9f00,0xe07000,0x0]] [4, 14, 48, 75, 120, 121]) (Trim.mk 285 [[ pack [0xa80adffef7fef00000544177ff77ffac000003dc293dc923e09fe888ff1487ec6dfc5b4],
pack [0x1ef53a0090841080000f6b9c804882050000000186001806000007800033000680018400],
pack [0x1ef53affffffff00000f6b9cfffffffbc000003d8603d8063c09ff800ff3007e829f8494],
pack [0x10ac5ff6f7bef80000094637fb77dfec000023e79fbe7f9bfe9f87f8fccfc797fde7bf4],
pack [0xff6f7bef00000000007fb77dfac000003c0003c0003c09f8000fc00078029e0094]],[ pack [0x280adffef7fefe2816144177ff77ffef140b1bdc293dc923e09fe88cff14a7ec6dfc5b5],
pack [0x1ef53a009084101ef7df6b9c804882010f7ee98186001806000007806033030680018403],
pack [0x1ef53affffffff7ef7df6b9cfffffffbff7ee9bd8603d8063c09ff806ff3037e829f8497],
pack [0x10ac5ff6f7befe1082094637fb77dfef081167e79ffe7f9fffff87f9fccfcf97ffe7bfc],
pack [0xff6f7bef60000000007fb77dfaf000003c0003c0003c09f8000fc00078029e0094]]] (inflate 285 189 (pack [0x1fffff009084109fffffffff804882050fffffc3fffc3fffc3f607fff03fff87fd61ff6b]) [ pack [0x1fdfedf7fbedffdeefbfeedffeffffefffdffbeff7fffffc],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1ffaffdfff3fff82edbfc2dfffffffc1f7ffffe3d7fffe3d],
pack [0x1f87adb7f0edfafffbff3ffffc3dffffefcddbffff3bffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x12ad70c251612ad70c215709b769b76db2bb45768b68d6b],
pack [0xaddedf55becaddeef95eecf56ef56efbc977b2ef6efebfc],
pack [0x12ad70c251612ad70c2157fbfffbfffff7ff6ffedffdfff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x20c187a48a1861fd3b583c9111e124952a4f24447f4ed60e86519b71da76ae76ad495536e3b4ed5ced5a92ba729d72a9d729cbaa9d729cba519b71da76ae76ad4369cb71dab71da76ae729dab646a2e9ca75ca5d394eb954eb94e5d46a2b14eb94e5d3d3b5991a8ba729d72974e53ae553ae539751a8ac53ae53974a2d396e3b56e3b4ed5ce53b56a2d396e3b56e3b4ed5ce53b56f4ed64fb46554aa94651946554a329aadab54d554cdb8ed3b573b56ab56dbab76dc76adc76ddabadc76ddab57556db8ed3b573b56ab55abaeaddb71dab71db76aeb71db76ad56a4a9b1315b4265aa4a9b4e5b8ed34e5b8ed292a6c4c56d0996a92a6d396e3b4d396e3b4a6a,0x19083061e92286187e4faa2792223f27d513c9111e92286187432aa6dc769dab9dab52574e53ae553ae5397553ae53974aa9b71da76ae76ad49466dc769dab9dab50da72dc76adc769dab9ca76ad91a8ba729d72974e53ae553ae539751a8ac53ae53974e4faa646a2e9ca75ca5d394eb954eb94e5d46a2b14eb94e5d28b4e5b8ed5b8ed3b57394ed5b93ea945a72dc76adc769dab9ca76ad3ce4],
pack [0x655a97edee4b25f72e6abdb373fb7793665f6cdcfdcb9aafaaf4b7df7ddf76df77dbd36fbefbbeedbeefb676ddb7db5b7db76dc9b7db76dcf4b7df7ddf76df77cdffe7df7d7df7cdf76ffb7ddeefb1db76df6d3b6edbed8dbedbb6e4fbef8dbedbb6e772e6bbbec76ddb7db4edbb6fb636fb6edb93efbe36fb6edb9e7ffcfbefafbef9beedff6fbbe7ffcfbefafbef9beedff6fbbdcb9adefd2f4de9bd2f4bd2f4de97af9afafd7c325befbeefbb6fbbe5f1af77d9f7df5f7df37dd9f7df37ddf2fcbbefbeefbb6fbbe5f2f97ddf67df7d7df7cdf767df7cdf77cbedfafb7f35f6fd7edfafff3efbebff3efbebb7ebedfcd7dbf5fb7ebffcfbefaffcfbefae37,0x1b5956a5fb7b92c97dcb36afb66e7ee59b57db373fb7b92c97d57a6df7df77ddb7ddf6cedbb6fb6b6fb6edb936fb6edb9e9b7df7ddf76df77dbd2df7df77ddb7ddf37ff9f7df5f7df37ddbfedf77bbec76ddb7db4edbb6fb636fb6edb93efbe36fb6edb9dcb36eefb1db76df6d3b6edbed8dbedbb6e4fbef8dbedbb6e79fff3efbebefbe6fbb7fdbeef72cdbcfff9f7df5f7df37ddbfedf777bed],
pack [0x2c48b530c2c92d444c09aa37374c21b326da8dcdd113026a22449104100444044519132208200888088a32100401000010040100010040104491041004440445196491041010411044424c11162208401004000802008020080200802082200802008244c09888210040100020080200802008020082088020080208ec92208202082208884982228ec9220820208220888498222913026491244c899124491244c8922a0aa2d15112488208022202228d44ab1104410404104411104104411146d1a88208022202228d46a36c441104101041104441041104451ab0cebc1595584f6b0ceb2488208324882082c33af05655613dac33ac9220820c92208208e6,0x144b122d4c30b24b5112066d46e6e8890336a37374c30b24b5112264410401110111464200802000020080200020080208991041004440445191244104011101114659244104041044111093044588821004010002008020080200802008208802008020912066220840100400080200802008020080208220080200823b2488208082088222126088a448191d924410404104411109304459251],
pack [0xd3a749413d34d25833f4480888505e4c99220222160cfd121d435efbeefbb8fbb9050cbdf7ddf771f7720beffbfeffbfeffbfef3feffbfef435efbeefbb8fbb9065b6efbeeefbeefbb8db3eee5ddf7bfeffbfef7fdff7fdff7fdff79df7ddff7fdff7b833f5777deffbfeffbdff7fdff7fdff7fde77df77fdff7fde80b6ddf7dddf7ddf771b67ddc80b6ddf7dddf7ddf771b67ddce0cfd4710d4328650d4350d43286a1235211090edaf7df77ddc7ddc824352eefbbefbbbefbbeee3befbbeee41104f7df77ddc7ddc8241208bbbeefbeeefbeefbb8efbeefbb904c131206a6a60b08c1312db77df72db77df7304c481a9a982c2304c4b6ddf7dcb6ddf7dc818,0x1034e9d2504f4d34960df91101110b06fc8880888504f4d3490ea197befbbeee3eee417dff7fdff7fdff7fde7fdff7fde865efbeefbb8fbb9050d7befbbeee3eee4196dbbefbbbefbbeee36cfbb9777deffbfeffbdff7fdff7fdff7fde77df77fdff7fdee0df95ddf7bfeffbfef7fdff7fdff7fdff79df7ddff7fdff7a02db77df777df77ddc6d9f773837e5016dbbefbbbefbbeee36cfbb91c40]]; let ends := pivots (width 3281) 15 baseCode; let startsPilot := (width 3281) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3281 startsPilot (fun x => ([ pack [0x28004ac91002554000000001],
pack [0xffab4adffdaa55fffedbbe79],
pack [0xd7234257bd2a55e7648b3248],
pack [0x3caa0ad8e1a0149888108411],
pack [0xffab089ffda841fffedbbe78],
pack [0x428900024488003ffedbbe78],
pack [0xa988488d1c0a415112410821],
pack [0xd7234256e9a214aefcdabe78],
pack [0x2000001]][x]?).getD 0) (groupPaths 8 (width 3281) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0xa000000063fbf574c104280002155190842800085547c84280000001ff0aaf98a0438a000000000000001fffba1fd7d5d2cf5f4008a00000000001ff61f5d5d1e014000003f15529d71e014000003f155ddbfc3bfff0f7ffe1bfc3bffc37f877ffc14c1042800021551902085000042aa30038a000000061eafdf4c421400042aa3e42140000000ff8557cc10a1c5000000000000000fffdd0fabfae967d7a004500000000000ffb0eafae8f00a000001f8aa8f00a000001f8aa94f5eef9dfffccffffffd90821800010cdffc8250c0000000b9cc976ffe10430000219bf11f210960000000f3990cfff7ffdffefff7ffc0007000efffbffdffefff8000e0001,0x6ff0efffc3dfffc6ff0efff8dfe1dffe0530410a0000855460a18]; let hi := pack [0x4411100a1e050a0b2288100005088c0842000004223837a12e85428000f540675fa074f7787b8428a402800045e028282830a0bf870f4750228028009e0a202e1f89c285000ea88628e1488028000088822403c4000708001e401c0000080788007eb220a100005088a0bd17a2014bd15ce3e74420088a1e14028b221000002111c1a1e983aa014007a2833e85e3a7e373dc2080515400022f050051418285c7b863ba8001154004f1005170a44014000044470e748d40280745430a11066000330000003720c20000611000369e1040010809ef379800061040000c2200ee0da0780201008b9e6f120000000000000001e8e874d1000000000000031dd0cdbe,0x100f00000020007900f1000f201600001acfbe8442817aa39fd07]; let ij := (mergePlanes (inflate 2259 899 (minus lo hi) (lookup2 899 7 54 4 [ pack [0x7f],
pack [0x40],
pack [0x40],
pack [0x3f],
pack [0x9],
pack [0x6d],
pack [0x31],
pack [0x2]] [ pack [0x1],
pack [0x1],
pack [0x1],
pack [0xe],
pack [0xb],
pack [0xf],
pack [0x2],
pack [0x0]] [ pack [0x6fdc7ff5249f7caa4fbe73ff00000000000000001c03c03c0007f80000000180fc0000c1c0003070777fe3fffffffbe307bdf3fff90000000002a04001c03c03d0007fc00a8094180fc0500c1c060e0487ff6ffff7fffff7fffffffffffffffffffffc7f61f61fe7f77c7f61f61fe7f77],
pack [0x5e93fc4ffffcc0fffe604fc42000015000800000303f80f203ffc454000a830fe0a0018f80a063e01ef59fe2ffffe604fc4303fff90000000002a0400303f80f103ffc400a809430fe005018f80c7c0481c89084484000000000000000000000000013f0df89f09f0cd3f0df89f09f0cc],
pack [0x8030ffffe32ffff192030800264a3ce000a000c00400c70003aa8f9c108c01f473840404210105c0040187ffff1920308cbfffc001400b2f1470000c00400c70003af951c088c01fca3840402020115c00000000000080000000000000000000008080004084083280800040840832]] [ pack [0x11d1d52a4eac9d],
pack [0x2e2e2422422484]])) (inflate 2259 638 (minus hi lo) (lookup2 638 7 83 12 [ pack [0x53],
pack [0x16],
pack [0x49],
pack [0x0],
pack [0x2f],
pack [0x0],
pack [0x0],
pack [0x7f]] [ pack [0x604],
pack [0x282],
pack [0x59],
pack [0x0],
pack [0x3bc],
pack [0xff9],
pack [0x2e8],
pack [0x6]] [ pack [0x11e8f0142000008b870b00080418700790dc633c83c05068f4fc70310c60201ff4000000240078f7fb3bfbffb605fffffffebf79bf3fffcdbffffffffc7fc7ffffb4e8c03c03e00047fbffa030699cb2],
pack [0x3ffffbffbc77effbbffbc02803ff8fff77ddef3c7fced2dffff3fff0ff9fe50e7c000f980001c080008a39309000420004c687198f087044131d9c1c2439c1100202e8003f9ffe0047c078163a601834],
pack [0x3ffffbb420000a0000010028041870078000000080400060000c10010c60201fffffffbfda01c080008000000801428c04e000000020100018000304007fc5118203ff003c03e000ffc0780030701834]] [ pack [0x7ffe000070000782a02ff],
pack [0x440442402107d5fdff],
pack [0x4e0ec84065282a0200],
pack [0x100003000000010000]]))); let yx := (inflate 2259 638 (minus hi lo) (lookup2 638 3 199 6 [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x4],
pack [0x7],
pack [0x2],
pack [0x0]] [ pack [0x2b],
pack [0x0],
pack [0x2b],
pack [0x0],
pack [0x17],
pack [0x1],
pack [0xd],
pack [0x32]] [ pack [0x1008f0483cf06473ff13444805fbfe1f871e0c3fffc090e7737ff0d97df8e19ff1000027a42440ff0321fff03a017eff87e03f803ffff00c38fc7ffc1e7fe5f7e38449c48dbd621144df9826f2e1f8f0],
pack [0x11e80b5fa777954cbfecc82a6f3e7ff7e1e583f0ffce62759acfffa3df7fa43ff50000b824ca419700a30bf0029b66cf86e0c901cc3ff01259a4d3fc10ffcdb5e348e999525ddd204503b01139621934]] [ pack [0x743208c0200c0004018173f618824040060004073a417fefff],
pack [0x7032022040cc02641442007018811020c60264100120980000],
pack [0x180018002000000000000018001800200000071e00]])); Veto.mk 2259 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3ffa020,0x13e3e,0x3fe5fdf,0x8000],[0x3ffffff,0x3fec1c1,0x3fec1c1,0x0],[0x3ff7fff,0x8000,0x41c1,0x33e3e],[0x3120041,0x41c1,0x13e3e,0x3fc8000],[0x1c8606,0x3ffbe3e,0x0,0x41c1],[0x41c1,0x0,0x0,0x41c1],[0xec9818,0x13e3e,0x1a020,0x3fe0000]] [5, 59, 62, 69, 120]) (let caps := (lookup2 696 3 194 9 [ pack [0x5],
pack [0x2],
pack [0x4],
pack [0x7],
pack [0x4],
pack [0x5],
pack [0x2],
pack [0x4],
pack [0x7],
pack [0x4]] [ pack [0x10],
pack [0x90],
pack [0xb0],
pack [0x21],
pack [0x0],
pack [0x74],
pack [0x1f2],
pack [0x1d0],
pack [0x2f],
pack [0x0]] [ pack [0xfde0ea5034a6d100074eff6005d3df04ebbb0fbcfe9edd032d2abae39df681dadddfde000ed9fec1d32066d942005fd1f036beb0fbce7bf5d062d572ae076b777c6bbbd001f877c06dabb2b001f787c036d72e7c002800],
pack [0xfffea81f04a001ffe5023ffff8911ff4cb09f104440807f90920807e9587ff48400fffffca407ffd413e000943ff8911ff34b21f404420207fa0910207fd21003faa83fffd4807ff6d2b303ffd4087ff26d6067dffefff]] [ pack [0x721b1bc3a000c10042121bc363c000c1040047600a3c80a0],
pack [0x1f9080ce14020008083f90ce101202000878084a000228000],
pack [0x1880e00000080400248280001c0008040200240388800e880],
pack [0x40000000000000000040000000000000000000004000040]]); let marked := pack [0x20000000000000000000000000000000000100000000000000800000000000000000000000000040000000000000000000000010000000000000000000001000000000000010000000000000000200000000]; Trim.mk 696 [caps.take 5,caps.drop 5] (inflate 696 524 (pack [0xfde1fff0ffdfff001fffff6007ffff0fffff0ffffffffc07ffffffe3fffe01ffffffde003ffffec3ffe1ffffbe007ffff0fffff0ffffffffc07ffffffe07fffffc7fffc003ffffc0ffffeff003ffffc0fffffdfe003800]) [ pack [0xfffffff6ffffffffffffffff6f7ffffffffffffffffff9effffffffffffffffffffb7fffffffdb7ffffffffffffffffffffffffff1fffffb7f7ffbffffff6dffeff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xfaffffffffffffbfdffeffffffffffffffffffffffffffffdffffffffffffff1fff803ff07bfffffffffffffffffffffffffffc7f1ffffffffffffff83df00ff0fe],
pack [0xfffe7bf03fc7ffffffc3ddfffffffffffffffffffff739effffffebfefff7ffffffffffbffffffffffffffffffffffff7ffffffffffc3dd87c3cf3fffffffffffef],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x4bbffffffffdffde77ff7a28baefbbbf7fd12051d64a5d24a77412f7ff79dffffffffdffde2a3aafeef7f7f8488e159253ba114eaeffefdefefffdffdfbbfbff80],
pack [0xffedee66db7e6ddeffffff1b6f7ffffffffffffffffffffffffffff9b77bf6df336b7fffffd8db7fffffffffffffffffffffffffffbffff31b5bdb7fffe66d6dedb],
pack [0xcadffffffd5bbdcd6ef7f7dffeb8ba96df7b6fbffdeffadeffdc356ef725b7ffffff5bbdf7f7feee296f57beddfbfd6f7fef7dfffffffffffffffffffffffffbf],
pack [0xfcfffff7ffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffbffffffffffffffffffffffffffffffffffffff2ddef9adcd7a5bbdfb37376ff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 696 8 (marked) [ pack [0xe2],
pack [0xff],
pack [0x0],
pack [0x0]]),(inflate 696 8 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]])] (inflate 696 8 (marked) [ pack [0x0],
pack [0xff],
pack [0x0],
pack [0x0],
pack [0xff],
pack [0x0],
pack [0xff],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x958001111108414ac9455d6cf356d546acae254cb96c2659cdc489589a369b494e36fa74d5c489451a22ab099673753355468cd6ac71a46aa8d54bd162aac4b1c695589638d1638d23559628d1638d2355680ab59b572d55628d2345a3456b9b4dacda6da6da67569b699d55d638d2355a3556adb56db4eceada76755638d2355ed2dab96d7369b699d555628d2345a34569b69b4b69b699d5af36bcdb4eceaa691c4912a512a369d9d548e248953ad52a54a99ad162aac4b1c695589638d1638d2355a950a968b1556258e34aac4b1c68b1c691aad41154a142844a168b1556258e34aac4b1c68b1c691aad4a85a2c55589638d2ab12c71a2c71a46ab50a08a,0xac822881184205564a2aea6692baa347656929c6dc489589a369ab1c691aaa3552f458aab12c71a556258e3458e348d5658a3458e348d55a8aae254cb96c2659cde4f32b494e36ea66aa8d19adc489451a22ab088295a6da5b59aaac51a468b468ad736b9b59b4b69b696da675611052b5cdae6c6aa5eab12c71a2c71a46ab2c71a46aac6aa5eab12c71a2c71a46ab2c71a46aad595ab2b699d95b4cecaa45124489696d5cb6b9b4db4cead2da6d2d55628d2345a34569b0996736132ce6ac71a46aa8d54bd162aac4b1c695589638d1638d23559628d1638d2355753355468cd6c24952cac24952cae244823510c518bad9e6adaa8d595a02aca513258492a5,0xca205569b69b63552f5589638d1638d23559638d235563552f5589638d1638d23559638d235568d5a356d33b2b699d9548e248952d36d66d2dacdae6d66aab14691a2d1a2b4db4db4b6d33ab288155acdab96d66d36b369b69b699d555628d2345a34569b494e36d2538dab1c691aaa3552f458aab12c71a556258e3458e348d5658a3458e348d55c489589a369b49134356922686ae3458a34510d18ba99a4aea8d1d95a8aac860696922686],
pack [0xf3d4ed595b4cd279db6dbc6ab346b154e8df6dfe76df6efd7bd4ed5adb34f7dbdf5dee5ebbd4ed575b3bb7dbbf5ef53b55d6ce9de5753d4eca9dadf76a6e5795d4edcaf2ba9b2ba9ea76b6badb2ba9ea76faa7bd77cedb7f6badeb77ab77faf7dbebbebbedd6556fb75955b776aadeb67ab67f977cbbac8aadd64556f6aadeb67cf5be76df5efb75955b7f6badeb77ab77faefb7d6fb75955be5ef97bac8aadbbb556f5b3d5b3f59155bdaab7ad9f2756edda8caf76a6e5795d4edcaf2ba9b2ba9ea76aad5bb7bb5372bcaea76e5795d4d95d4f53b552a53bb76a32ab7bb5372bcaea76e5795d4d95d4f53b556edeed4dcaf2ba9db95e575365753d4ed55a952,0x9ea76ab95a6749cedb6de3559a38aa7546fb7bebbd4ed5adb34f795d4f53b2a76b7dda9b95e5753b72bcaea6caea7a9dadaeb6caea7a9dbea9ef6dfe76df6efd7bdcbaf7dbdf5dea76abad9d3bd4ed575b3bb779a4f3ebbeb7d76fed75bd6ef56eff5efaf7d77d6faefadd6556ef349e7d7bebdd4ed6db95e5753e5753d4ed65753d4edd4ed6db95e5753e5753d4ed65753d4edf4f3e9e759551bacaa8de5753d4ed7adf3b6faf7dbacaadf5bedf5b7f6badeb77ab77fb7dbbf5efb77ebde5753d4eca9dadf76a6e5795d4edcaf2ba9b2ba9ea76b6badb2ba9ea76f53b55d6ce9df6ebda79f6ebda79c111881c52b15578d5668d62a9d1bea9edaf56ebedd7b4,0xde749cfaefaeea76b6dcaf2ba9f2ba9ea76b2ba9ea76ea76b6dcaf2ba9f2ba9ea76b2ba9ea76fa73e9ceb2aa3759551bcaea7a9daf5df5df5bebbebdf5dbfb5d6f5bbd5bbfd77d77d6eb2ab779d273ebbe76df5df6faefaefb75955b7f6badeb77ab77fb7dbdf5df6f7d7795d4f53b2a76b7dda9b95e5753b72bcaea6caea7a9dadaeb6caea7a9dbd4ed5adb34f7dbd769cfb7aed39c1118811c52b5578d5668e2a9d51bea9edaeadafb7aed3],
pack [0x313b5634ad936498a31c12b125ab2a29310b832512498533193b56356cd93261a4c48899112b122aacccc2614cc64ed58eab372492aa4a931526314cd5192a4aa90325495524955254980d55649552549842622132024998d556159915994232190990890ca09984328266198d556159915994312189413330a099984d5561599284901248464328266198d5561599159942243212432826610c64319413330cc6aab0acc8acca826661355585664b478b163eacccd5192a4aa90325495524955254984c1a2c666a8c9525548192a4aa924aa92a4c26c49a2c58fab3c666a8c9525548192a4aa924aa92a4c260b199aa32549552064a92aa492aa4a9309a3624,0x89dab1d4ac9b924518e095892d551499884c349893b56356cd9324aa92a4c5498c5335464a92aa40c9525549255495260355592554952610988b8325124985331911246261a4c49dab1d566e492b122aacccc2a2c93108909213331aaac2b322b32846423213212422424a0998545926211908ca9318864a92aa412aa4a93012aa4a930a9318864a92aa412aa4a93012aa4a9308431086282662141331092aa429304248092423219413308490c84998d55615991599432614cc64c2998c92aa4a931526314cd5192a4aa90325495524955254980d5564955254984ed58eab37249844c6189844c61895892d52a519a025624b5654526210988a23306130898c,0xa8b9244224225498c4325495520955254980955254985498c4325495520955254980955254984211084504cc4282662125548526084484c84909908c84ccc6aab0acc8acca11211212504cc2a2e491099012484c864264224328266198d5561599159943261a4c498693124aa92a4c5498c5335464a92aa40c9525549255495260355592554952613b56356cd93261891844c31230895892d592a51a025624b5545266210988a226084c31230],
pack [0xcd6d986ff6fdbfe680e3d7ddc67ddfffdfe80edaedaa0bcce56d986fb76fca827b3ab067ed7ddc7df7777a82f3395b661b7dd9faffdff7fdeffbde3bbef7fdff7fdeffbfeffbfeffbfef3befbbfeffbfef419a20ca1db5e3befbbeee3eee41ca0506507502b8eef40ae3bbde3befbbeee3eee40ea07571dddeb8eeef7befbbeee48350eda83940ae3bbde3befbbeee3eee41d40a0d40ae3bbd03940e571dddef1df7ddf771f772e3bbbdefbeefbb93860c183330bbbef7fdff7fdeffbfeffbfeffbfef6f1c305ddf7bfeffbfef7fdff7fdff7fdff7b7771c3060ccc305ddf7bfeffbfef7fdff7fdff7fdff7b78c1777deffbfeffbdff7fdff7fdff7fdedc3bb8,0x6b6cc36ff7ecffb4071ebeee33efffeeff504f6756d986fb76fcbff7fdff7bfef78eefbdff7fdff7bfeffbfeffbfeffbcefbeeffbfeffbd066880edaedaa0bcce560df9a827b3ab6cc36fbb3f57ddc7df7777ac37fcd07506a0cbc77df77ddc7ddc83941ca0ca0d41d41ab8eef586ff9a0e5072ffdef3dff7fdff7fdff7fde7fdff7fdeffdef3dff7fdff7fdff7fde7fdff7fde83cd079ae3bbfd71ddfeffdff7fde41a876d41ca0571dde83502835e3befbbeee3eee40a82f339505e672ffdff7fdeffbde3bbef7fdff7fdeffbfeffbfeffbfef3befbbfeffbfef5b661b7dd9faa0bf39e6a0bf39e6beee33efffeeffafbb8cfbbfffbfd066881ccf9d417e73,0xb0cffb41d41d7fef79effbfeffbfeffbfef3feffbfef7fef79effbfeffbfeffbfef3feffbfef41ed07b5c777fae3bbfdffbfeffbc83a832835065072832f1df7ddf771f7720ea0ea0d5c777ac33fed0650eda8328141941d40ae3bbde3befbbeee3eee40a827b3aa09ecebff7fdff7bfef78eefbdff7fdff7bfeffbfeffbfeffbcefbeeffbfeffbd6d986fb76fca827ee7b504fdcf6beee33eefffeffafbb8cfbfffbbfd066881d9f7504fdcf]]; let ends := pivots (width 5476) 15 baseCode; let startsPilot := (width 5476) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 5476 startsPilot (fun x => ([ pack [0x18008040342120004060800d084100a30412800000],
pack [0xe7bf7ffddfffbffdff9eff77ffffbdfef7dfebeefdb],
pack [0xe7a87c5dce3d01d83c069f44718eb0bef4df2aea813],
pack [0x1970aed11c6b665c79e3a738f3309de31cbe80cf99],
pack [0xe7bf77f9ddffbffdfb9ef7777fffbdf6f79febeefdb],
pack [0xe63f77f9dc99adfdfb98f777267badf4c79ec1c634a],
pack [0x19d1ba413e2ba8c6c06cd04f8d4bc4a36452b204c0],
pack [0xe62a7559ce3d0d35d39872738f6905b4c39ac3eefdb],
pack [0x663763b0ccb52f19b998e5332d6d2d60c714c0c2308],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 5476) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x800000000995974000000920000001244bbfffc377b50976c000003fff9186eebe27c000100000021f7fffbffc00000000001c084c0000000000007ff84cacba480ffa4bf7ffff7fff480d36ccf1280ca64bb7f37ffdfffd803fee31437fe50194c976fbfffbffd100ffe59777fff7ffa201ff22efbffd100ffe5cb00000000003802480000000001ff89225dfc33e00100000002507fe2fff455dff47d580000040007023fffa2beec42eae00200008ffff45d5c000080000000affc5fd15f6fffa2afec0000010001c08d097b8008000083ba007000000000000000083b800000000000000008001dd0020e0000000000000001dc000000000000000010400,0x823cbbff800001098000000009959740000081200000012549bfffc377b50b36c000003ff23fff800040000001bff16166d04e9a7fff23ff130ddd0000200000043effff7ff80000000000382130000000000003ff84cacba480ffa95f7ffff7fff480d26d9f1280cb259b7f37ffdfffd803fee18a37fe501964b36fbffd203ff2cb80000000001c10240000000000ffc49526fe77fff7fff7fff7ffa201ff972c8807fca9b82796bff98002000000260ffc5ffff097682e993ff00000109]; let hi := pack [0x40000c00f64268800006328000400ed0b44000248848948923000040006e491001d80044300023baf000000000000000000002e3901c7980000c000007b353442100053400000000002102c9330e410351b4480080000000240011ceb0800820683689000000000800001a6800000800100000d5100000a30001a34000000000005cc814ec00010000076d5a200dc007d8000003ff0000f0008822008a2200fe1b40007ffb0004511118c911c12001f700008a0200c0ec00007e1e001e02288800045111103f86d0001ffee32447048007a4c00908391839100000005c4c01c8707210000000052434004853063306320000000b800c31c186200000000a9921,0x1c3040000000e42400c0000f66a40800007228020000edaa040002488489489230000400dc0000106c0000f878007928100b1410000dc00ec9220008860004775e000000000000000000005cc407b0c00600000007b353442100056800000000002102d9260e41034da4480080000000240011e75080082069b4090000084000d34000000000002e640f260040000003b6ad100000000000800000010000068d0400003544018614006e076000003fe0001e000090880514280000001872]; let ij := (mergePlanes (inflate 3572 1361 (minus lo hi) (lookup2 1361 7 140 6 [ pack [0x0],
pack [0x7f],
pack [0x0],
pack [0x7f],
pack [0xb],
pack [0x1e],
pack [0x52],
pack [0x21]] [ pack [0x3b],
pack [0x3],
pack [0x3],
pack [0x3c],
pack [0x2a],
pack [0x3f],
pack [0xc],
pack [0x0]] [ pack [0x1df400bfe7df71047f0fe703ef83e003f861f07df03fba1f021e02b0f1fce863e87e110f845df8393cefcf543e110f8608164f3a1e021c7d5838fbbe81c00207fff87810f1e41c6ec7a2f8007c5ffe00000fcffb7e000f71fcef880f7ff7c00800101383c73fe38f800800020000c0fef3be004008000600205fbce40e40100071ce1e17fff070f802061e2fac1c6fdf001f03ffbffff8007fdffc003fefc1f7fff000fdfffb252200208],
pack [0x70000000000010400701803ef8be00000e1f17df000027f027e060ff00017e009fe113f847fe3c6c30fdf44fe117f861821b0c27e05fc00c3f8003fbfca7e17fff9f817f000fc003802f8007c5f0038000000000020800e030f880001f7d3f813f0307fc0005f8027f844fe11ff1f198c3f7d13f845fe186086630dfe53f02ff0027e17fff3f0027e05fe0061fc001f001f03e003e00000000000003e0001f7c00000000003272649e98],
pack [0x1afc00000000000000701803ef83e0000083f07df0000100c10181000e00001c0401c080702203c0830f800201c08078472020c1018003802007003e00010187fff406000e020380d7e0f8007c1f0020800000000000000e030f800001f7c806080c08003800007010070201c0801f010c3e0008070201e11c80430000080c000e010187fff80e01018001c01003801f003f07ffbffff8007fdffc007fefc3f7fff000fdfff890d1a4147]] [ pack [0x3ff200ffffffffffffffc0000000],
pack [0x3ff200e00000007c881fffffffff],
pack [0x8a40000000002248000000000]])) (inflate 3572 737 (minus hi lo) (lookup2 737 7 138 17 [ pack [0x55],
pack [0x1b],
pack [0x1c],
pack [0x0],
pack [0x0],
pack [0x5f],
pack [0x0],
pack [0x7f]] [ pack [0x12496],
pack [0x1ac3e],
pack [0x330f],
pack [0x0],
pack [0x3c7a],
pack [0x5fc7],
pack [0xe40],
pack [0x1e039]] [ pack [0x4d3ddc53b71c71bf001309fff3fff65838686e928cd9b990fff6b7ff6ffff83fffffffcfc090100a046186ff3ffffb16010f0d064d889ff3d936ffff882daa47dffffff1000002288ffc00022220000111ce28a07a1430380000003e],
pack [0x4ac233ac4ce28bb70000c9bdcfff704008006853ef6ff980c9b68279655ff83f87600030d900f2d03c924edcefffb81001000d0a77e9ff301936e0ff882daa47dfc0013dbe07e3aeefff000233bf03f1ddff9659f58b37bb4d368d3e],
pack [0x241002841965ff001300fef0009044c81079128c482980c90bca209402383001e004c00090100a046597ff3600483079002f2245888530192160e0f8a8054203c001337fffff7dfffc00026f7fffffbfce41067060c87820c060f9]] [ pack [0x321fd4000804383ffe015bfd582f00fdfc0],
pack [0x321feb042dd3c63f8008100027ff472f000],
pack [0x3e00004802c3800000900807f2dff2dfff],
pack [0x32001484402c06002908808280020002000],
pack [0x400000000000000000000]]))); let yx := (inflate 3572 737 (minus hi lo) (lookup2 737 7 51 4 [ pack [0x60],
pack [0x0],
pack [0x60],
pack [0x0],
pack [0xa],
pack [0x37],
pack [0x4c],
pack [0x30]] [ pack [0x7],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0xb],
pack [0x1],
pack [0x1],
pack [0xe]] [ pack [0x3cbdd34bb4da690810130746f587a552f0664640e4d0700c364431be7aa7c103fff3e6efcaf0304e0c61802376c3d2b57e0cea6006b8fe03063e9c87718b9f827ff1f9baf1ff1dd7508c04024d40fc0ea231a4908912320104120406],
pack [0x39580c95032596c0706447000080079bf06f82a01ec03e1ff04c148a382041c09a0e191347600e34038e3b00004003c79e0fd05409d807c3fe09870101429380240f06464ff8fd5530013c0ccd47fc7ea6104b2f82e5fa40e3f1e3c7],
pack [0x3c1003841d746810130042308090403800683004c02980580a82200c021830008204c002f0100e046db1a31040481007000d06009805300b016060882800c20101013101f81a289e8c04022220fc0d13de4106f060ca7820d060f9]] [ pack [0xc02100aaaaaf],
pack [0x55555f]])); Veto.mk 3572 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x11c811d,0xe000e0,0xfffffce078e0,0x31f871f],[0xffffffff,0xff1fff1f,0xff1fff1f,0xffff00000000],[0xfffffe037e02,0x1fc81fd,0xfffffc007800,0x3ff87ff],[0xf00000007f1f,0xffffff1fff1f,0xe0700e000e0,0x0],[0xecf678e07000,0x130986e30ee2,0x0,0xffffff1fff1f],[0x1309871f8f1f,0xecf678007000,0x31f871f,0xfffffc007800],[0xe0,0xe000e0,0x31f871f,0x0]] [69, 117, 120]) (let caps := (lookup2 1426 7 226 12 [ pack [0x5a],
pack [0x45],
pack [0x2],
pack [0x5f],
pack [0x2],
pack [0x52],
pack [0x64],
pack [0x2],
pack [0x76],
pack [0x2]] [ pack [0xb44],
pack [0x9e4],
pack [0xb21],
pack [0x2ef],
pack [0x0],
pack [0x7b1],
pack [0x151],
pack [0x320],
pack [0x6f3],
pack [0x0]] [ pack [0x3fc2e97fe010103f9c0efe400507b7fe3081ffe000fffffc1ff8003f0e92928f973bff400e0a083719ffffce3fde7180f511f1f77fc1007808f9783783fc2ffe000fffff08bdff801040fe6783f905001edff8c2f0bfe000fc3a4a4a3e5ceffe003a0820dc67ffff38ff7af0678338c140f8f877ffe080007c7c4fff0003fff03f8041bbfe049e27ff8001ffd81fc020dff024ab9fff8028ecc1fa7ffc1913f831f79d73bffc01430ecfcfffc648998fc7b73],
pack [0x3cc2e9601bdefdeb9c0e01fbff7adbfe30810035fb49bd181007aed28e92928f973a004d9f3e3f40e51d1cc1c4700e00f511f1f7401f1e7f789903c03cf020035bf49bd308bd806eff77ae678007ffddeb6ff8c260801fab523a4a4a3e5ce802367e3cfd039474730711c207803c070140f8f877e01d8fee7c4c4001e9fcc6c000e4ffccfe048c2000f7ce666000727fe7f0240810000028ecc1e000001913f831f01102000001430ecf00000648998fc7802],
pack [0x3d0220000cbb1bbc900001e47787b7fe3080002a8df9fddc000153be48000004100000fa6fcfcb900e1c1de018570080800001100031f1ff8fbf041041f40002ac9f9fdc080400331aeef2400007f7221edff8c2700004f4f920000010400003e9bfcf2e4038707780615e0830418040008000044012f8f1ffdc00011e1be7f0009b49bbfe048e00008cf1f7d8004da4dff024000000000860c04000000000f800f00000000000430602000000000007c7800]] [ pack [0x3f0c30018783dffcfdf3f0f61860021effe7f7c87b0113e80804c0098],
pack [0x3ef800f106380fcf800020fdf001f1c07e6e0010001c0000ffffffff],
pack [0x38f3f0007f3c00fcc001cfe1e7e001e007e60007c7006e98000000000],
pack [0x400000000c0200002002018000000010000080000000000000400080]]); let marked := pack [0x3c0000000000000000000000000090000000000000003c0000000000000000000000000000000000000000000000000000000000000000000000000000f00000000003c000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000088000000000000000440000000400000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1426 [caps.take 5,caps.drop 5] (inflate 1426 1027 (pack [0x1ffffe01fffffffffff01ffffff6c01cfff003ffff9c1dff007fffefffffffffffe00ffffffffd8ef1d1d31dc778effffffffffc03fffffffa787d87d07f003ffff9c1fffff807ffffffffffc07fffffdb0073f7fc01ffffbfffffffffff803ffffffff63bc7474c771df0fb87dc77fffffffffe01fffffffd3f001ffffe77fc0ffff7701ff6ff800fffff3bfe07fffb80ffb5c70007ff79f3fa58003ffff4fff88738e4003ffbcf9fd30003ffffffa7c48e]) [ pack [0x7eff7ffffffff7fbfffffffffdb7ffffffebfffffffffffc3a317fe8ba3bbfe00fa4fffffffc7822fff81fc1ffffeefffffffddfffffffffeefffffffffffbebfffffffffffc3a317fe88ebbbfe00fa4fffffffffffe3e207ffff800edfffffdffff7fffeffafffffbffffdfffdffbffb4a63fffc874877dffed298ffff2241de],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fffbffffffffffdfffffffffffbffbfaebeffdffffffffffff37fffffffffffefbeffffffffffe3ffffffffdfffffffffeffffc4fffeeffeec07ff001f7c1eaff07bfffffcffffffffffffffffe1fe5ffffff77e0003e20703ff800ffffffeffffffffffffa7fe0f2fa7e1e9e1dffdf7fa73fff3ff68fffe11fe987db7fff9d0],
pack [0x7fc5f7f7ff7ff60b3c0fe0fbe0ffffffffe9f0f77fffffcffffffffffffffffe1fe5fee01f80782270781fc1fffffdfefffbffefffffffffff7ffffffffffebdfdfffffffffffe7f7fffffffffffefbedffffffffffffe3fffffffffe9f87bdd69f87bcf0e7ffffffffffffffffffce4f4fe0fedfe7ff47fdffd3fcfffcfb47ff],
pack [0x7fffefffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffedfffffffff7fbffffdbffffffff],
pack [0x3f7feffbfbf6fbff77ff5fd5bffdfffff1ffffffc838387bc3de8610c3c3c05ff05b011c387b87bd48461c3c00003f7ffffc7efbfffdf7edf7dfefafffab7fffffffc838387bc3de8610f0c3c05ff05b0000008e1c3dc3dec423861e7efffffbfeffffb7ffdfbfffffdfbfffefff9f1e4f7bf09e3f8ffbcf1fb3def9278fffe2f],
pack [0x62bb4a2e8eef9dfeffffffee5da71ddefffffffff44747743a3105c8ba3bbfe1ffffffffe7ffffffffffffffffffeac777bfc553b4475ddf3bbfffffffdcbbfffffff44747743a3105c88ebbbfe1fffffffffff9fffffffffffffffff7effffcf7c7767cedfdfbfff93df1ddf9da63ffffffffd3d8fcefb0ffffffffbcf6673ff],
pack [0x5f77bfffffff5bfdffffffffffd8dbbdfff66ddeefffffffffffffffffffffdff7ffbfffffffffffffffffff1ffff536ef7fbeef7ffffffeb77ffffffffffff56ddeefffffffffffffffffffffdff7ff9fdfdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffbffffffffffffffffd6addeffdeaddffbfbf5ab77bff7ab77f7f7bfffffffffffffffffdffffffffffffffffff],
pack [0x4d44b6f7b77b08f4ff7eef7fbf7d6ef7f7dfb77bfddbdb8eddefdefbdeddfffffffffffde3bfbbdffbfefddff7efdf5bbdfd9aac4ddbeef6112fff7ddeff7fdfb77bfddbdb8eddefbefbb7ddfffffffff7f7fff8fddfddeffdffbeefbe5bbdffbe5bbffff7ef96ef7fef96efffeffffbfbddff6df67b77fffefef77edb7ddb9df],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1426 26 (marked) [ pack [0x3000c0],
pack [0x3000c0],
pack [0x3ffffc0],
pack [0x3f]]),(inflate 1426 26 (marked) [ pack [0x3ffffff],
pack [0x0],
pack [0x3ffffff],
pack [0x0]])] (inflate 1426 26 (marked) [ pack [0x0],
pack [0x3cfff00],
pack [0x3cf0000],
pack [0xff00],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3cfff3f],
pack [0x3000c0],
pack [0x3000ff],
pack [0x3000ff]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 511 84 (pack [0x40000800038010003212000c0008c4511100050842000642000040001c00900060004622888422000a0003301c048000f0180e2000070000118c0000c000031]) [pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xffff0000],
pack [0xfffffffffffff0000ffff],
pack [0xffffffc000000ff00ff00],
pack [0x3ffffff00ff00ff],
pack [0xffffffff],
pack [0xfffffffffffffffffffff],
pack [0x7ff8001ffe00000000000],
pack [0xe0e00000],
pack [0x7c07ff3e01ff81f00fff0],
pack [0x83c7f8c1f1fe7001ff0ff],
pack [0x63be06dd8f81e00000000],
pack [0x7fb9e11dfe781ffffffff],
pack [0x8079dfe20e77fe0e00f0f],
pack [0x9c463fe2718ff1f1fffff],
pack [0x800000200000000008888],
pack [0x10100000],
pack [0x400213b49654c9884444],
pack [0xd36594801008124652222],
pack [0x61021101408189450000],
pack [0xa8db4a66a6d2a02021111],
pack [0x7dafffcdfbfffffffffff],
pack [0xfffeffffffbff77bbffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffff00000000],
pack [0xffffffff],
pack [0x8000002000000ffff0000],
pack [0x7fffffdffffff0000ffff],
pack [0x7bffdedfeff7efefeffff],
pack [0x840021201008101010000],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff],
pack [0xfffffffffffffffffffff]]; compactArchive 11 511 [rows[0]?.getD 0,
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
rows[8]?.getD 0,
0,
0,
rows[9]?.getD 0,
rows[10]?.getD 0,
rows[11]?.getD 0,
0,
0,
rows[12]?.getD 0,
0,
rows[13]?.getD 0,
rows[14]?.getD 0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
rows[18]?.getD 0,
0,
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
0,
rows[31]?.getD 0,
rows[32]?.getD 0,
rows[33]?.getD 0,
rows[34]?.getD 0,
pack [0x2010440080880808400000000000000000000000010082200404211010000000000000000000001180000c000084300003000008],
pack [0x8030000000806000000000000000000000000000],
pack [0x203c040f00000f824001e091008202008440400035004275c1e0787ff3838f07cc040300203000c1f100212000007e0f87b1c80601c0300700a4e0380f00000],
pack [0x69c238b8ffe70704113a11cf8c04060040030f86000f82800211c0478000008e4820210100400082080fc3e07b0e4810840000681c1300f000000182600e0e00],
pack [0x84000000000000000100000000000000000000000000000420000000000800000000000000000000000000000000000000000000000000000000],
pack [0x126008e00000000606000021f009004008f800000000c00093004700003000010f804802000011f0000060000180000000004021f80087e410043f0010fc4],
pack [0x593bffa649a477c3be16202441df04002000620032cc77c2d1dffe324d23b901220ef82001001800c40e39407709c70e5077138011c030874c2008380480e992],
pack [0xb49515255a6a377ec0cdbf89a2100a0222512528136fd809a4a9292ad3566dfc8d108050129448a259b4bf40e53cdd2f40ca0149aa8a66aa002535526cd540],
pack [0x3eec4bcf12f9d9aecbffeb72ff61fbfffffdf0fffdfad97fef625cf897cecf5b97fb0fdffffffff7e1f56fedafd2f2bbfbafa5fea765f55d97ffd2ecbd5bb2ff],
pack [0x7f5ffffbffffbf59ffeff6dff6ffffffffffbffbdfe5bffdf6ffffdffffdffb6ff77fffffffdefff7fe2dfff9ffff967ff9ffffffeffffbbffffffdfffb77fff],
0,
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
0,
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
pack [0x73fc00ff003ff8ffc7bcbff1ffe073baeeeff02f7b9ff8f79fe007f801ffc5ff8fff039dd777bddfe05ffc7bfdffafff1ffdff7dffe03fff80ef7ffc07fff01e],
pack [0x803ff00ffc007003842400e001f040000000f8000400708401ff807fe003a007000f820000000001f00038402005000e0020080001f80007e000003f0000fc0],
0,
0,
0,
pack [0xfffff7fffc007fff9c3dffe7ffffffcffffffcffc7fff387ffffbfffe003efff3ffffffe7ffffffff9fff9cfe0077ffe4fe00ffffffffffffffffffffffffff],
pack [0x7003ff00ffd80700385c400e001f040000000f800380070b801ff807fec03a007000f820000000001f00038502c05000e3028080001f80007e000003f0000fc0],
pack [0x7ffc007f001ff8ffc19f9ff07fe0fbfffffff07ffffff833ffe003f800ffc4ff83ff07dfffffffffe0fffc19fcffa7ff07fcff7fffe07fff81fffffc0ffff03f],
pack [0x7fffff7fffdffffff9dfdffe7fffffffffffffffffffff3bfffffbfffefffefff3ffffffffffffffffffff9dfefff7ffe7feffffffffffffffffffffffffffff],
pack [0x7fc007f000000ffc1819ff07fe0fbfcfffff04ffc3ff8303fe003f8000004ff83ff07dfe7ffffffe09ffc18fc0027ff04fc007fffe07fff81fffffc0ffff03f],
pack [0x7fff6effdebff8ffffbfbffffffffffffffffffffffffff7fffb77fef5ffc5fffffffffffffffffffffffffbffffafffffffff7fffe07fff81fffffc0ffff03f],
pack [0x3ff80ffe7f8003e60600f801f040300000fb0000007cc001ffc07ff3fc3007c00f820180000001f6003e6033f9800f8037f00000000000000000000000000],
pack [0x7ffc007f001800ffc19f9ff07fe0fbfcfffff04ffffff833ffe003f800c004ff83ff07dfe7ffffffe09ffc19fcc027ff07fc807fffe07fff81fffffc0ffff03f],
pack [0x7ffffffffffff8ffffffffffffffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffbfffffffff7fffe07fff81fffffc0ffff03f],
pack [0x7fc007f000000ffc1819ff07fe0fbfcfffff04ffc3ff8303fe003f8000004ff83ff07dfe7ffffffe09ffc18fc0027ff04fc007fffe07fff81fffffc0ffff03f],
pack [0x3ffffffffe7fffffe001fffbfff8000000fffc0001fffc01fffffffff3ff8fffdfffc000000001fff9fffe0ff3fc7fff8ff7f81ffffcfffff003ffffbffffe0],
pack [0x8000200000062020018000000000000000000000c400000400010001000c00000000000000000000620100080018010000000000000000000000000000],
0,
0,
pack [0xc03ff00ffc7f8003843400e001f8c4611100fe084600708601ff807fe3fc2007000fc62308842201fc00384023f9000e0027f7dffe03fff80ef7ffc07fff01e],
pack [0x803ff00ffc7ff003842400e001f040200000fa000400708401ff807fe3ffa007000f820100000001f400384023fd000e0027ffdffffbffffeef7ffff7ffffde],
pack [0x803ff00ffc7ff003842400e001f040200000fa000400708401ff807fe3ffa007000f820100000001f400384023fd000e0027ffdffffbffffeef7ffff7ffffde],
pack [0x803ff00ffc7ff003842400e001f040200000fa000400708401ff807fe3ffa007000f820100000001f400384023fd000e0027ffdffffbffffeef7ffff7ffffde],
pack [0x803ff00ffc7ff003842400e001f040200000fa000400708401ff807fe3ffa007000f820100000001f400384023fd000e0027ffdffffbffffeef7ffff7ffffde],
pack [0x77fc00ff003800ffc7bdbff1ffe0fbfdfffff05fffbff8f7bfe007f801c005ff8fff07dfefffffffe0bffc7bfdc02fff1ffd8002000040000110800008000021],
rows[46]?.getD 0,
rows[47]?.getD 0,
rows[48]?.getD 0,
rows[49]?.getD 0,
rows[50]?.getD 0,
rows[51]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [(0, 482)] 7 (launchWindow 63 64) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x4c251cb639c9d50c9ce1beb532309323ac51a468b641175279198791f6ca35355c3b36835db161a2423692fb03569becb7d96f65d3acccf68d5a69ad99dec59df368dc7d6c7393aa1939c37b54c251d3a8ae38da2b6aac597b10424e3926512498c7b6650987ad5a615a3c682d8910ccf5b1ce4ea864e70df5a99184991d22892244b23544f0003201c8f794d6ae35d86ef8b74c54eedca9bd667e7515c71b456d558b2fad5a615a3c642ab356266cdbe7515c71b456d558b2f0c08d8821266a328491861ed994261c11624c896d5309472d8e72754327386fad4c8c24c8e9144912258001900e4661e479b8aca6d395b6a8b2e5a715df169aa6337b2fb8b569,0x6959da5676953b4a9dc54a3da8ed59daa77353b9a984328a20a3b4514d1d1d1ef9a9eb56ae5eb69ab7572ed476b0ee6d3b9b4ee6c7736389504d23892254e2f5b65dbab96a4464d96e550f299c95521498f2483bc592aa42931e490778b48e248953dbcb6d7ceede5b4970f3691ed1ab4dec59df368dc7b5966de39a6d36cb9cfd6c7393aa1939c37b54c251db315b23b41d95b06bdb3284c3d6ad30ad1e3416c488667ad8e72754327386fad4c8c24c8eb14691a2d9045d49e4630791ef29ad5c6bb0ddb165a715dd3153bb8ea3ae2f6b2cdb9b8da5756597f662b647683b2b60d7d6ad30ad1f321598cc45967f662b647683b2b60d7b6650987045893225b5,0x3ed58954e35a17be6d6e6e3ed212476ad95131ed532a251f6ac4aa71ad0bddb9555dbd667e38a389c4a95b8aa549ed532a251f6ae535ab8d761bdf3ae76a995128f8d050942aa6dc7113343f5a9a36aae9fb798b5dfaced4a5dedb59bb534ad5c71b4aeaacb2e26285a60ebb84e3aa6128e9a571a46aa1aaab8d199d7db8b5685da17344576b3b54e76959da5676953b4a9dc54a3dab3b54ec2a761534ce514414768a29a3a3a3df373c64a1556e713347a8e8fad5ab976b3b5977b79dede77b73b9b9c6aa2eb1c691aaf9fada6add5cbd6d156eae5ab139365b9d53ce6f355585667d9a9ef966aab0accf9241de2d638d2355fc64a1556e713347a8e8f6b967,0x77eb3a726654516ed532a251f1a8a231a559aae6e2d958cfb2295e727546ce378da358b898a16983aa6128e9a571a46aa1aaab8d199d7d946ad0bdf36b7371f8e499595499c98c7b54ca8947dab12a9c6b42f176c2c54e9545fda799354aa71bbf585ed104246320bda470425235157213cc94319463289422218307b4410918c82fda3e99a6cc52523515dfdac27da470425235157213b42e68415dae9c589627556aa52f6c2c54e9545f5b3ed5b551ab29ce65ab56d54755b2b1fda470425235157213c34894a722a7228a9124184a45223fb47d334d98a4a46a2bbfb584f6923448c648bda470425235157213ddb9555dbd667db6a59ed956e6c7daa6544a,0x82246a5b913ddb9555dbd667f3edb7fd59df6dbaced2a776af7b8ed7ab9bb4edb974defefcc9aaa73efd62fad6306aa9ceae58bfbdd9bdfacdc4b527712d49f7f2ccf4634a9b5166784351e228f114788a3baab8d19d7d667df36b7371fced4aaadcf3768fd6b183554e7572c5ee6a7cd6773769df3ae7ced4ee6ed30879458ea3c451f28b1e228f114772d4792855460947baab8d19d771fad4d1b5752f5ad156aea5b9240a488d8b685d38e53955a98ecb62da2c94521488d0838913000348a248913c6928555b9c4cd1ea3a3d9299da54ee2a51ed2a76a33b9a9daa76abb9a9cc51d30f14da28a68e8e8f6ed6efb6dd676a56ef6db59eb5262d55d3f6dd8d,0x7b48e084a46a2ae427bb8eab39d717f38e3a9d4eb7baae5cbed532a251f6ae535ab8d761bdb1ae7ad4d1b5774ed532a251f1a0a128554db8e226687fb69835dfaced0a5da4959bb114ad5b23b4395b0d793546f3175dc271d5309474d2b8d23550d555c68ccebec81ab42ed0b9a22bbb8eab39d717da4248ed112a243daa6544a3ed58954e35a17be6d6e6e3ed212476ad95131ed532a251f6ac4aa71ad0bdae37576f4d98a35576564f6fe6cec8cd9dacb6b8eaf71c112352dc89ed676a9ced2b3b519da54ed53b4a9dc54a3da54ed2a699e628e98768a29a3a3a3dbb73e76a5556e79bb47a8e8f6b8dd5e341528a75662697c68b5338e34ecb5556d71d5ee3,0xf14da28a68e8e8f6a56ede7573d6a6cdabba76852ed24a49fb6ec6bbf59c396b55493376a995128fad4311c1aa5ace3d55970bec8a579c9d51b38de4d51bcc5c328460ea984a3a695c691aa86aaae346675f651ab42f7cdadcdc7e39a6d6d76ef2e73ed532a251f6ac4aa71ad0b85da09112a1107f69e64d52a9c6efd617b4410918c82f691c10948d455c84f3350d651aca354aca64c9ed104246320bf68fa669b314948d4577f6b09f691c10948d455c84ed4b9b18d76b4a762551d1a5a15ed0488950883ea66d2baa3476531d9554aea8eaa765637b48e084a46a2ae427a691a94ec54ec51d2a6834968b457f68fa669b314948d4577f6b09ed2468918c91,0x554e7572c5fdeecdefd66ea7b97a67f3ea79eca261df738bd1c1aa3a4717c451e228eeaae34675d717dcdcef9b5b9b8fe76a5556e79bb47eb58c1aaa73ab962fcc6373769db1ae7ce546e6ed34cfb4f9fe7d4f3f28b1e228f114772d4792855460947baab8d19d771fad4d1b5752f5a9116aea5b92c1a68adcb6c5d3ae53975a98ecb62da2c95521498d0838d17040748e248953b5cb3b4aced653b4a9daa76a3b4a9dc54a3da54ed2a7344bca4e10da28a68e8e8f6a54f9da9555b9e6ed1ea3a3daa12478d050a2951889a1f5a2d29e32c752da36d5091ee382246a5b913e34942aadce2668f51d1ec94ced653b0a9daa76953b8a947b4a9daaec2a7344bca4,0x1b54248ede993144a2ccac1edfcd9d919b3b596d5091ee382246a5b913dedceee3aace75c5feef3bdf5cede7573bb57bdc76bd5cdda76dcba6f7f7e64d5539f7eb17d6b183],
pack [0xb66ebd6f5b7b769d6dbbdc6315598957ed55bd6cf753b7df7bbbefbbddffee6eecd9ef6eef5deb6efb7dabf6ed4b7ebafd75fb57d6edededdd2de72757f56f7f5df5f7dadeb6f6ed3adb77bedb66ebcefd9eafbd3739fb77becd759d6bb3ea7daf6bef7f9bef18cdb32d7adb6adbf5b9eb7adbdbb4eb6ddee318aacc4abf6aadeb67b777f7fa9dbefbddedffe77672eef7aefdb6fbf9f7757bddd9dfb3d5f7a6e73f6ef718cdb32d7ad5e75adf75db979dfb3d5f7a6e73f6ef75b6df66bacedf6f59f77d6fbdfe6fbd2a5eb6d67b6d9baf5bd6dedda75b6ef718c5566255fb556f5b3dd4edf7deeefbeef77ffbcded9b9df6ef6b2ddbf5deb6efb7dabf6ed4b7,0xdf7ff7dffdf7fefbff7fdfff6ffb7ff6ffdf7fefbff7f6ef6dbfb77b6dffffffa6b7c63444bc604da0225fb7fda7f9abfe6aff9abfcd5fad9e776aadeb67dde302ad0112e499d5f5faf9e57ef64824c92385635e77c904992470ac6bcefdaab7ad9f75af393abfad7ed5f5b77dbdbba5bf56f7f5df5f7decd759d6bb3ea7daf6badeb6f6ed3adb77bedb66ebcefb3eeafa6cf3edddf7bfcdf78c66d996bd6db56dfadcf5bd6dedda75b6ef718c5566255fb556f5b3dd4edf7deeefdfbbdbffceece5ddef5deb2ddbf6dbefe77bd5dddbd9aeb3b7dbd67ddf5b9df67dd5f4d9e7dbbb8c66d996bd6bb36d5f6b6cb9df67dd5f4d9e7dbbbef7f9bef4a97adb59ed,0x7db7ff9b672dbbebbed6fbef8bd2efc6af736bfb6dee6ebedbffcdb396ddf3eeebad7bdddd6af6f779663539dba6fb6dee6ebedbfff9dd9cbbbdf5ebbfdb6f7375f386d9a74edcace466476e7093948c8fd65d6d4aacbf86aff6b37b7e6b5df3d5f7adf9fbef7b5b4d75b7b6cdd7edb375edb4753d4ed3a8e3a9d155bb3ed4b6ef05f6765fdbfeddffdf7ff7dffdf7fefbff7fdfff6ffedffbeffdf7fefeddedb7f6ef6dbffffff4d6f9cd3a76d6e6647dfffff18d112fdbfed3fcd5ff357fcd5fe6afd6cf3bb556f5b3eef18136808978c0ab4044b926757d7ebe795fbd92093248e158d79df24126491c2b1af3bf6aadeb67d9cd3a76d6e6647dfffffdbbff,0x2ab2fadebad69adfb6dee6ebe70af0b53bb71d65c88276bbe76bbededdafdbfbdbd376ded6d35d6dedb375edb4753d4ed3a8e3a9d155bb3ee96ddf5df6b7df75aecfaf8d369af6bedb7b9bafb6fff36ce5b775fc51ab049534eb75d7adbcdb395596efb56ee5676dbb6576ee955934a5b5d9f66f5adeb1654b6b76abed5bb959db6eb6acd735ea6e955934aa8cb6bb6576ee955934a5b5e1becd637f1db7354d5253679ce7c51ab049534f1aacd1ac553a354b46ab46b15219a32d7b6576ee955934a5b5d6caf66dd56dd4548c1452c733919d6d59ae6bd4dd2ab26955196d7d9559caced5bb6576ee955934a5b5f3eeebad7bdddf13a55f8cec66b5f6dbdcdd,0xb76ab2d52f5f3eeebad7bddddebb75a677f5dbb7bfaedf20ca1efbedddb906419247b775aebd6ddb75565f7182ad5b76dc4497dd6b57aaacbf7a6edbffbfffefdbbbb16a775745dddf7feedd777fbfffdfff8e3a9d55bbdddf5df6b7df77be7cedadddd8fb8c156adbb6e224bef9adf7bbd5dd8ff5ebbf7be7abbb1fefefaef7ddbaeeffdffff7fffbffffe7db4e9daeda7df8e3a9d55bdf718247a2205e3042d4440beb3e9aeeef6fcd7c924992670dafafcbf3be0920c8328293addf8d57caea7a9db9c34e9db5b9991f7fffff7efff7dffbfefffbeffdbbfefbff6ffdbfefbfef7bfbffdfdbbdb6ffffffc5ddfaeddbdfc355fb59bd7ce13569191facb55d,0x76caeddd2ab2694b6be77bd6daeeedd6af6f779663539dba6fb6dee6ebedbfff9dd9cbbbdf5ebbf3849ca4647fb6dee6ebe70db34e9db959c8cc8edd65d6d4aacbf86aff6b37b7e6b5df3eeafadf3efbbdada6badbdb66ebf6d9baf6da3a9ea769d471d4e8aadd9f6a5b7782fb3b2fe77bd6daeeedf13a55f8cec66b5f6dbdcdd7db7ff9b672dbbebbed6fbef8bd2efc6af736bfb6dee6ebedbffcdb396ddf04b7375a6bd4d5955465d75ac58a9add550bbc12e6ed5dbb5596a97afb7fdbbffbeffeddff7dffb7fefbff7fdfff7dffbeffdff7bdfdff6ef6dbffffff176fbdf3e76d6eeec7dfffffc12dcdce1274cd254c88f39c0312924b5c807337825cddab,0xfdfdbbdb6ffffffc5ddfadb6ef9c26ad2323fc355fb59bd7d65aae95597d6f5edd53aefdb6f7375f386b85b53db1b6591826d6f9daefb7b76bf6fef6b69aeb6f6f4ddb7b6cdd7b6d1d4f53b4ea38ea74556ecfba5b77d77dadf7dd6bb3ebe34da6bdafb6dee6ebedbffcdb396ddd7f146ac1254d3add75eb6f36ce5565bbed5bb959db6ed95dbba5564d296d767d9bd6b7ac5952daddaafb56ee5676dbadab35cd7a9ba5564d2aa32daed95dbba5564d296d786fb358dfc736dd532a94b39ccf8a356092a69e3559a38aa7546a951b568e2a4335465af6caeddd2ab2694b6bad95ecdbaadba8a91828a58e67233adab35cd7a9ba5564d2aa32dafb2ab3959dab,0xdbb6e224beeb5abd5565fbd376df7feedd777ff7ffefdb76c5b53d5b16edfeffff7ffe38ea7556eeedf35bfaefb5befbbdf3e76d6eeec7dc60ab56ddb71125f77bbd5dd8ff5ebbf7be7abbb1fefefaef7ddbaeeffdffff7fffbffffe7db4e9daeda7df8e3a9d55bdf718247a2205e3042d4440beb3e9aeeef6fcd7c924992670dafafcbf3be0920c8328293addf8d57caea7a9dbeddffefbffb77fefbff6ffdbfefbff7fdfff7dffbeffb7efefffdfdbbdb6ffffffc5dbef7cf9db5bbbb1f7fffff04b7373849d334953223ce700c89494d6601997825cddabb76ab2d52f5ce1a74edadccc8fbfffffbf7ffb77fefbff6ffdf7feffbffefbff6ffbeffb7efeff,0x1e096e6eb4d7a9ab2aa8cbaeb58b1535baaa177825cddabb76ab2d52f5f5dbf9def5b6bbbb77b6dae99bfadb6ef90650f7df6eedc8320c923dbbad75eb6edbaab2fb8c156a],
pack [0x24dc760c9414183a4a07071bd9936d8e9aaac2b32aed5b32cf6f1cf6905284848995821844403c1921916020982a0898113022c078db4641b8a8345204454b344441b0cc1928283074940e08f24dc7689a45421066a460c30869acb684c882ca61188cc9371dc6e926a8ed0dba9e5b9bb064a0a0c1d2503838decc9b6c74d55615995edccd976ad9967b41258c44ea81c2201124b1a0412168c4cd1348a8420cd48c1861c6e926a8ef0eb252faecc9b6d1348a8420cd48c1861a1c2434d65b0484134c10c23324dc76c48b2420a3c9371d832505060e9281c1c6f664db63a6aab0accabb56ccb3dbc73da412a19089335061863050004403c1921916020982a0,0x1a30868c21a310d188559668044030806212310918a25b3256c6d992b63737344010b083770b0b6b1bbb8402201a434610d18434621231566498d556159973585b18dddc3be6824021264a912df7df37dd6e3ee8a0befbe6fbad4395101355585664c481a290222408b01e2ed8c837150454b344441b0c869acb684c882ca6118c1928283074940e08f24dc76894885420cac8830846649b8ee37493547686dd4f2dcdd832505060e9281c1c6f664db63a6aab0accabb56ccb3db934f6824b1889d50384403050004492c681208544490d3596c12104d30430d12910a84195910610e37493547786d94976d925ad12910a841959106108cc9371db122c90828f,0xe83eab324ea871088854d8646f65da37abe6e743c97cdc741f55992754388082412968c4cb8548201242aae4409243c97cdc741f4963113aa0708421821e4be6e3ac6b66c9930da9dbbb98e58d64437730a092183333046d1c85963710c63848a84209a46086348c1a4863e49b8ef926e3b6caaa4a93075555522666106982a1c4d028010201100a421a30868c21a310d18855966806100c42462123144b664ad8db3256c6e6e6880216164c9854dbb98cd9b9ac20ddc201100d21a30868c21a310918ab324c6aab0accb9ac2dac6eee1616c637770ef9a090084992a44b7df7cdf75b8fba282fbef9beeb50e54404d556159936164c9854dbb98cd9b9a014c2,0xcccc171bab8f76443c97cdc75cdd6d5a4913494dbfedb1990ec70d05060da061a106c18d23069218f926e3b6caaa4a93075555522666106dc543884442a6c32a132202296b661190f25f371d07d56649d50e3023488124330c506922461992766661c433246d4ee3906d5246311072a070a0410400080441191810610cc91b53b8e506482208908631107333130e106d5246311072a0709b05042a080401100412132184623488124330c4ac496aca8a4c42738885ab2a2da6c4c2506d5246311072a070b8254100400041040492ae2100888a0c904411210c6220e666261c21b110da9dc3906d5246311072a0708082412968c4c8dacb346a454d8c8792f9b8,0x922220c50308082412968c4ca89962c9b084cb11842442db318820811136dbb6ed982428091230926999862c6b468c249b77618a02631333041042092534cb6c85899ab49216eac4ca25a24851352cda966e5555226618c4c84442a6c328089130a9a66319635a346124dbbb0c40042810426630842182808884cc6144a20a134490a2649636a59b52cdc488cd93260d6c8ce555522661c32c6b631bb9858d64437730844811202441040b6fb66db8d05201004005b7db36dc68295625562525548526163593261536ee63366e685448868c42acb34346201510918806201909189592652b8d6cc95b1b9b9a348c426588c2368c42cb130b1ad8c6ee61412638,0x20daa48c6220e540e101208292a224b8548201242aae4409243c97cdc741f4963113aa070842182c6b221bb9843c97cdc758d6cd93261b53b77731ca092183333046d1c85963710c63848854209488211a460d2431f24dc77c9371db6555254983aaaaa913330834c150e26814008101208292a2248dacb346a454d8c8792f9b8e83eab324ea871088854d8646f65da37abe6e743c97cdc741f55992754388c4251280112101049898428089130a9a66319310a241549111062818402201484346100a8868c40310d18855966868c43462894ac93295b3256c6e6e68d221404489854d3318cd9b9a310944b1a49910213733117355a4904a5bedb1326214482a,0xb8d6cc95b1b9b9a348c424a221635b18ddcc2368c42cb130a0931c66660b8bdaf8ef6621e4be6e3ae6f56a9a4894a4d7feda3243b1c3414183681869183490c6841b063e49b8edb2aa92a4c1d555548999841b7150e21110a9b0ca84c8808a5ad984643c97cdc741f5599275438c08d220490cc3141a489186649d9998710cc91b53b8e41b54918c441ca81c2810410002011046460418433246d4ee394192088224218c441cccc4c3841b54918c441ca81c26c1410a820110040120849084446910248661895892d551499884e6230b5545b4d98984a0daa48c6220e540e1704a82008000820809255c42011114192088224218c441cccc4c38436221b53b87,0x6124dbbb0c50131899982082104a25a248512525256985126a9a4857aa24d4b36a59b955548998622480084222153619404489854d3318cb1ad1a30926ddd862810426630842182808884cc6144a20a134490a2649636a59b52cdc488cd93260d6c8ce555522661c32c6b631bb9858d64437730844811202441040b6fb66db8d05201004005b7db36dc68295625562525548526100a610d18402b10d1880620110d18855966868c43462594c965a896cc95b1b9b9a348850112261534cc63366e68c42512c692644084dccc45cd54d241495fb68926214482a922220c5030b1ac9930a9b77319b37342a24402b1091880621a310ab2cd0d1880642462594c965,0x11884a2500224202093130850112261534cc6326214482a922220c50308488404820a4a8892a32517268424a2216d98c41040889b6ddb76cc12140489184934ccc31635a34],
pack [0xd80307836fefef01b7f0ef986ee036e0f7df77ddcfb662c91808c180a1ac7b7b70627dc7b4383076d01090684615c86410c82120e03480500057383d88c280843bb80e2f06dfdfde036fe1d80d80307065fbfdee185f9e3cd89012470f7771179ce5833600c1e616c0560e16c500ac443c1b7f7f780dbf877cc37701b707befbbeee7013223db31648c050d873b8057c3a1c10d80c23bed887332e0cbf7fbdc30bf3c79be616c0560c1b4da101932648e0cbf7fbdc30bf3c79bc20444809221b7b8c33cf360cd803077714d85b203600c1e0dbfbfbc06dfc3be61bb80db83df7ddf773ed98b246023060286d1e6f760c2f9c79bc3f8cc383076d01090684615c,0xc8003200090004828010802400c801208090404c11ddc1b70eee0db8484846d0cb8c3bbcb8db01ddde401200c400190006400120809fbb8e3befbbeee485c6dc0eeef3f77024023db81ecc7befbbeee48148840f7df77ddc986d90c1efbeefbb94341c1ec461a08483819200a000ae4280843bb80e289012470f7771179ce5f06dfdfde036fe1d80d8030706bf7bfdc313f78f6c19b0060f30b602b070b628056221e0dbfbfbc06dfc3be61bb80db83df7ddf773ed98b2460268980a1b0e7700af874383c3f8cc360308edf623b3512024886dee30cf3cde0d7ef7fb8627ef1edf30b602b060d66b081a69a4e0d7ef7fb8627ef1ed833600c1ddc53616c80,0xa0050cd80570d0777280714600002305000104036000305002866c02b86877db6d087332a0fb7dbed8d4fdbb76d403600030500361cee015f0e83907201b000182e6dbb7efde2501dddfe15cdbf23bbfcb86fc61ddfe460008248089030067f7fbdc61f9e79abf781bf1a1b006086c0183b77dff7fde06fbeffbbbbd404615c34c820ee82009007b2000c80032000900048280108019002410120809823bb836e1ddc1b7090908da1971bf7ef281ddfe284242e30eef20090062000c8003200090404fddc71df7ddf77242e36c07777971b703bbbcfddc09008f6e07b31efbeefbb920522103df7ddf77261b64307befbbeee571bf7ef281ddfe28424200f32,0x777f94044409e9a40360003058d797eff6ccb682337fcc650000cbfbfbc07f1d5ee03c6afde06fc686c0183b77dff7fde06fbeffbbbbd40002b8683bb94038ac3dddddd08df9ce500d8000c1400a19b00ae1a823377cdb08e35c16fdfbc66c03bbfc340cdb12801854128db1ceee095f0e83befbfdf7fbb8e4e7cf9d0336c4a00615c1b7fdff7ff1ceee09ddffe1d4128db1ceee095f0e98041ad4087bfeefbbed8c9e739a3377cdb08e35f7719f77fff7fb9cff467ddfffff7ffb94128db1ceee095f0ea0ffbeffbeffbefb3b6bfddeef776b836ffbfeffe39ddc13bbffc3a04eee25003854128db1ceee095f0e877db6d0873328c4008465b28062806c0006,0x6d9ddc2af8e877db6d087332b064837fcc83240e641032ffbdb7df76ee07fdff7ffedbae37efde6c0eeff1ae6dfbf79b03bbfc6b8db81ddfe7ec9db5da0324517e665fdfed88bf332c1119760caa02150108fbeffbbbd733283bb94038ae37efde503bbfc5736fdfbcd81ddfe343432e2f23bbfc839072e37e4777f9823dc1ca32ec195b01854042a0211b7e2efdfbc1b7e28fbeffbbbd38ae6db81ddfe5cdbf23bbfc8ff727ddd4011a0ffdff7fded8da01104707feffbfef6c6dfbb9fbb9ffbfeffbd736fdfbca0777f8a10908203480024140084001200e9040480120010404fae09e920077706dc24242320241920732300241240ccb9b6e0777f970db80,0xa8251b639ddc12be1d0edf6d611d9aa0fb7dbed8d4fdbb76d403600030500361cee015f0e839072e6df91ddfe4036000305cdb76fdfbc4a03bbbfc2b86fc61ddfe460008248089030067f7bfdc63f79ed5fbc0df8d0d803043600c1dbbeffbfef037df7fddddea0230ae1a641077410edf6d611d9a8c4008465b28062806c00060a0050cd80570d0777280714600002305000104036000305002866c02b868db40cae3feffeee2efff3ae37efde503bbfc536c1950a36ceee157c7401200f6400190074800240090004828010800240013047d704f49ddc1b7090908c81971bf7ef281ddfe28424236d032b9bfeffed8bbffcd637eff6db4237fccca6d832a14,0x20077706dc24242320241a41d9736dc0eeff2300241240ccb86dc03bbfca042100bc99201b000182c69ebf6ff66b582667fd8d400032fefef01fc757ef037e357b80f1a1b0060eddf7fdff781befbfeeeef50000ae1a0eee500e2b0f777774237e7394036000305002866c02b86a08cddf36c238d705bf7ef19b00eeff0d0336c4a0061504a36c73bb8257c3a0efbeff7dfeee3939f3e740cdb1280185706dff7fdffc73bb82777ff87504a36c73bb8257c3a60106b5021eeffbeedf634f73b466ef9b611c6beee33efffeeff73bfc8cfbffffeefff728251b639ddc12be1d41ff7dff7dff7df676d7fbbddeeed706dff7fdffc73bb82777ff87409ddc4a0070,0xbcd81ddfe35c6dc0eeff3f64edac1119760cbac0d2527ecd7f6ff624fd9aa808540423efbfeeef5d9a868641ddca01c571bf7ef281ddfe2b9b7efde6c0eeff1ae2f23bbfc839072e37e4777f9823dc1ca32ec195b01854042a0211b7e2efdfbc1b7e28fbeffbbbd38ae6db81ddfe5cdbf23bbfc8ff727ddd4011a0ffdff7fded8da01104707feffbfef6c6dfbb9fbb9ffbfeffbd007990006401c9000480120090004828010800240013ee8179230477706dc2424232065c6fdfbca0777f8a10908db40cae6ffbffb62efff358dfb7fb6b099ff66a6d832a146d9ddc2af8eb9b7efde503bbfc508484101a401c9040480120009050021000480041013ee81792,0x11b68195c7fdffddc5dffe75c6fdfbca0777f8a6d832a146d9ddc2af8e820643b7db584766ac0d219ff641a41d97fdedbefbb7703feffbfff6dd71bf7ef360777f8d736fdf]]; let ends := pivots (width 16933) 15 baseCode; let startsPilot := (width 16933) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 16933 startsPilot (fun x => ([ pack [0x343d27088e5a607bfe607fdf9aef9bde7737d7e7bda7ffcc01e9388472d303fefcb77cdef3bbde6fafc7ffe7bdd29beffbbda5221f63d8db8f10ce6d9ad171f1],
pack [0x7bbbfffdffff70ffbfbfbfefd9df676768d74fb633dff7f7fbdfffeffffb85ff7eaefb3b3b4319ae9f7ffbd9fddaa7fef7fdb57fffe7ffff9ffffffdbffff3ff],
pack [0x7dfc3fbf0fff705fdffff7f7eef7dfddd7bbfbdffcaffbdc23e1fbffffd387fffe3dbfcff1b8fe7fefeffdeffddabbffffbda17b9fe3fcff8fb1bdfd3e4ff3df],
pack [0x163dc77ffffa70fbeee1efffd3bbf9fe373ff7f1fff5fdfffdee3fb87ffb8777bfd7defeeebfff7df7b7ffffbdd0bfef7bfdb507fbe6fb4f9efefe7d9ff1f1fb],
pack [0x7fe7d9f7f1ff70bcffffee7fff39beffff6cfcfdeffb9fffff37cf7f8ffb871ffff9adf7fffef6d3f9fcbfffcdd83e5fffcdb00761a483649251a1b4306e9245],
pack [0x4bc2d8f771a40084019e80207d406600c8cd600e72580033de16c77b8d20040103ea033006473996c01800184008241004401059e080262000ae3190052c000a],
pack [0x27ffffc8b65b603fff617fdbbfef9bffffe69def8d33ffec3ffffcc5b2db03feddff7cdfffffc7cb3bd1def78dd218f7bf8da47e4d278ff29b5fc725b3f65365],
pack [0x4b4a6aea5aa510cc833eb260e4546665c8d92a1a525c9067d65a56d2d52885930742c3332e4529b4542e6f6efd1abf2bd8fd357eb645759d15ffdac8ad9ba2bf],
pack [0x1d7b4b7ed2620f174c05c9d26befd9897eabf49cc0f2e981cbda73f693102ace955f7ecc4bce7d97e9a90105008055404501059fac26eb209ae3dd90fb4412a],
pack [0x36000040000550a600010920011000210810081001ba400022000040002a80490008800108400020103d2000600a8698006015240405110d14414200a00ba294],
pack [0x200000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000]][x]?).getD 0) (groupPaths 8 (width 16933) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xbb41e2416d604803fffe01cb60a0effffffe1effffffffffc183c2ac0287f80000000f800c10017e006c1f81220a64ffff7e87c47001effffffffffc1807c70c03bffffff87bffffffffff06f0a1007c020077683c112adc022041ec1c0c03fc00000007c0060800bf002e0ff1fc67fae0a6fffffc7f18b829809407fffffffbffffffffff06fb507892d8582400bf6bfefff3c3ffff00e5b05077ffffff0f7fffffffffe0c1e1560143fc0000000207c00600bf00360fdc47ffff7fffffffffe0c03fc1801dffffffc3dffffffffff838720fd0f88e002f221007c02007da83c1522dc022041edc06003fc00000007c0060800bf002e002441ff1fc67fae0a6,0xfffffffbf003fc1fffe1804fffffffefc00ff07fffebfffc0ffbc3fff05800120fffffe47ff6dd3fc00e322b8247e7045d77bff87fff0407ffffa4c4d6b69680a90007fd14c932ec04114c800005c3e008900fffffcec6cffff8affff00080000940800ff9fff7fffff03fffe167fbdffffffffffffff81181000020001feffe3fffefbff8ffffa00000ffe00000018803e00000018803f0000200007bfffff81ffff0d3ffffff3d1b3ffbf0dfffe00010000028201ff3ffef7fffdffc7fffdfffffffffff81181000020001feffe3fffe800003ff80000006200f80000006200fc000080001f81280ffff8fe3170537ffffff7ed7fdffe787effffffffffc1b,0xfcfffeffe3fff6a2a46060549bb030035000205d80100208a640003f316fc19f9d317dc19f9dffe2000000000010000006400001000100000000062dfbff80667f0e2ffcf9ffcb5fff867f800800000010087dcffffe101ff91ef415f15effe1fffd0f81fc07ffd1ffd5bddf00329b307ff4988a935bd2d80000ffa299665d008a29800000b87c1ffffaffff03fef0ffff7e007f813fffffd7fffb7b003fbbb07fffff5ff80005dc00f9ebf0028a07ffffff7fffffffffc0007ffffe057fe0001770022407fffff3fffff45807d7ff5cfff000003a2dfa70abb720effc0007fe061ffcf89801ff4003effffffffff0001fffff81ffffeffc0007fe07fff86013,0xfffffffff8000fffffc0fffff7fe0003ff03ffff5fffe07fde1fff82c000907fe47e7045d77ffe47ff69dbfc00e232b83dffc3fff8203ffffd2626b5b4b40548003fe8a659936022826400002e1f004480ffff0c027fffffff7e007f83fffc3009fffffffdf801fe00341efffffe0ffffc3efffffe47fffc206837fe007fe07ffffff8c3b7ff2d7f800400002602007dcfffbfffff81ffff0b2c0507efffffffffffff7baf7ffff6dbff80a08359015683fffff3f8ffff9ffeb04009556c00062b1dc7340077fffff03fff8416fddfc060f61effe3fff5522a4216001194a01003460a07d8280228a600003ffffffdfffffc0ffff840b7eefe0181ec2f9fc7ff,0xe62df833f3a62fb833f3bffc400000000002000000c8000020002000000003ffffffc60f5ffc6dfe00400000018101ef3ffefffffe07fffc3470141fbdbffffe7ffffdeebfbfff9db7fe02822960855a0316fdffc0333f870ffffff8a3e7ff1b3fc00400000008043de7ffff23de82be2a101fff7ff0fffe87c0fe03ffe8ffeadbdf801926d83ffa4c4d6f4b600a90007fd14cb32e804514c000005c3e0ffffd7fff81ff787fffbf003fc09fffffebfedffd801dfdd83fffffaffc0002ee007cf5f8014503ffffffbfffffffffe0003fffff02bff0000bb8011203fffff9fffffa2c03ebfae7fff800001d17d3855bdb9077fe0003ff030ffe7c4c00ffa001f7,0x1a0f7fffff07fffe1f7fffff0bfffe10341bff003ff03fffff9fc7fffcfff608012aad8000c762b8e6800efffffe07fff082ddbff8019ec3dffc7ffeaa4d18280a90c280044ca80200fb05004514c00007efffffefffffe07fffc205bb7ff000cf61f3f8ffff9fffdffc7ffed4548c0c0a93da12022a000509b002004504c80007]; let hi := pack [0x442a1dbe929fa68400018c348a4100000001c0000000000020443d51b40000e03800700010ac8081fa13c072ddd59b000081683b8fb2100000000003e63038a30400000007000000000000810f1c6883f8d1088643eed523fd10a213e2d30000701c00380008564040fd11e00e0398051f5900000380e747d6756be8000000040000000000f8048a876d27a7d3a1409001000c100000c61a452080000000e0000000000010221ea8da0000701c003d9000084040fd09e023b8000080000000001f31803c5820000000380000000000040485302d0771f650d9c6883f8d1024643eadd23fd10a2123e9b0000701c00380008564040fd11ee5bba00e0398051f59,0x40ffc03e0000e39b0000000103ff00f8000100001000400000fa7fdedf0000000800922c03800ccc00008181a0000000600003b9800005b3b29094821567fe802eb34cd10330e3018180a3c1f044c50000019280000020000003ff7ea1fd7d2800600000000000000000800000000000000003ffd81ff0da000200000800000000200000000800018000007ce0018000007ce001fe0920003800000000000000400000052a00004040000007efef43afd75000c0000000000008000000000000003ffd81ff0da00020000080000000200006000001f38006000001f38007f8248000e06ad7d0000701ce8fac8000000812002001820100000000003e0,0x10000000000000d590c89ab200644ec803fd7a26fc021875900c040c690066060c68206606000150010001c01a9100010000002c602e27d000038d20400019980004001260010000020807efef4003ff27c00300000eea000210868000000140000107e01c80002002a4220e0056000000b677564a4252087fd005d6699a20661c60303014783e000040000100100000081fb0078c0000020000484b980444a000000a007fffa23fd0614077d74f000000000000000002f8f00000162801fffe88fc0931000000c00000381882800a30003e0b505d2058f5048181003fff801f920030721ec00ba5000000000000fe7c000005800001003fff801f8000396ac,0x7fe6000003400000801fffc00fc0000800008002000007d3fef6f80008181a00000000800962403800ccc000000300001dcc00002d9d9484a410ab3ff401759a668819c6180cc0051e0f82262000072d58000000081ff807c0001c7360000000207fe01f2c801000001f80003c1000001f80003cf91c001db001680000002064800400001ffdfc0fe7e4c003000000000000000004072067090201fe2663d9c508007f96c0f1e405ca35ca91400000400000020010c00f68a920501c0e238804080000009800022290220029f080000080002acd59dc007ee6b4fc604086448019121875900c04000000000000040000031481100167e1010200000,0x18d200cc0c18d040cc0c0002a0020003803522000200000058c05c4fa000040000001054a0010001ffdfa0039fcf3000c0000000000000000101c819c240807f8998f67140401fe2d83c7901568bb2a45c69020000ccc0002000000204980040403ff7f2001ff93e0018000004210d0000eea000000c0000083f00e4000100152420700258000005b3b29094821567fe802eb34cd10338c3019800a3c1f000020000080080000040ff003c600000100120023f0202260000005003fffd11fe830a03beba7800000000000000000fb9800000d1400ffff447e04988000006000001c0c41405180001f0b482e82c7a84240c0801fffc00fc90018390f6005d2800,0x16400800000fc0001e0800000fc0001e7c8e000ed8007400000200000010001801ed5424a00389c07104010000001c00008452240011e6100000200005590219135673801fbb353f8810038443ac3218008100000000000080000018a4480023f30800400000020000000000001ab2191356400e11d9007faf44fb8043ac3218008]; let ij := (mergePlanes (inflate 11275 6079 (minus lo hi) (lookup2 6079 7 1439 15 [ pack [0x7e],
pack [0x3f],
pack [0x0],
pack [0x7f],
pack [0x47],
pack [0x7c],
pack [0x64],
pack [0xb]] [ pack [0x62f5],
pack [0x7b1b],
pack [0x6000],
pack [0x1fff],
pack [0x4889],
pack [0x7dcd],
pack [0x51c],
pack [0x222]] [ pack [0xde03f0003bff80021fffd17ffa07c79927b48e000000222101f820103737ffffffffffffffffff00356ddbbeeeedfeaeeeffffffffffffd5b7bbbb6adbddddbfffffab6eddf7776fffffffffffffffffffe006aeeef56deeeedfffffffffffeadbddddbfffffff7e00077ffffffffbedfffbfe6bef3e7d6de63f9ffdd7ffeffd5b7fadeafbcf9f5b7987fdffffffffdffffefbf6cffe3fe1dfc0ffd73bfb9ecffe3fe1dfc0fcf7f3ffb8ffbfffffffc0e807ffff8067fff6fffffffafbcf9f5b798fe0ff30ac0ff8fe5fffbff56dfeb7abef3e7d6de61ff070dfffffffffe7ffff80ffc0602bf1ff8f67ffff80ffc098a1c9f9efe7ff71ff071bffedfe0000ff,0x881b5fedff400000004713ef7f40000000471347edffdcfcaf3bf7efe67eba4e74cffffffff5b37fb7fc00449122088883e101000800840000027c9bfffb0001b02ff800020012250a10912073c8bc689224903ba0cfa6520fafffe4491220888839e45e33ab7117affa2489221ed6d2a30607e0101800803023bbf010440042fff566fffffeeff801ffc00be7c6768ed23ce7c00100fb3ea7f8000023081f830041b3fd7fe07f63ff0001650c0000013a4e019806bce7df7bfb0fba65ef3ee80494250a10222241fdfddb42fbc0000007a9fd179787e03824e74cc003f6008deba7e93f9665e470000179d33edffc00000005943fd7f400000005943edff203,0x23b6ffee7e579dbbf7f33f5d21f8e6bfffbae11fe2ff8000020244a14212240e53978d12449207f4e41a3511f2fffe44912208888394e5e37562e2f5ff44912443dab8d448c0fc020300100607ffff5dfffffac77fb7fe00224891044441f080800400404002011e4808220020fbfffff58eff6ffc00ffef9f1a003a674d1c30600087fda7dffc000318400fc00c08b5f7bff7ffbfff80008e260000009d0138c1835e1fdfeffdffdd72f0fef4024a128508111120f7feffbf7fe000000055888fca06003c121f8e7ffffbffc6f49274ffcb23f238000087e39f6fff7feffff8001dffee7c780010ffd7cbffce93d347800000311080fc00],
pack [0x20000000040000001c142e8200183833dc6f7800000f9ddef1c7dfefc8c36ffc37ad77fdffb7f700356ddbbeeeec96aeeeffffffffffffd5b7bbbb6adbddddbfffffab6eddf77764adff8afabb7fbff77f6006aeeef56deeeedfffffffffffeadbddddbfffffff000004000000000341f003006bef3e7d6de6251f69c40008055b7fadeafbcf9f5b798401e394007fc00000d384cffe3fe1dfc0bfd73bfb9ecffe3fe1dfc080c2526398803c72000000e80007e0006720060000001afbcf9f5b798a40da3000000000100020156dfeb7abef3e7d6de61000000001f8000067ffff80ffc0402bf1ff8f67ffff80ffc00000010181a41f31000000000c06000000,0x77e4a5120000000000b8ec108040000000b8ecffffffffffffffffffffffffefbffffb7fffdfceeb6fec00d5bb777bbbd5310104000084400003a3ebfff943ec93eff9fffdfffeadbb7bb7760c7fc7cab76dbb445f3059adffafffed5bb777bbbd371badc154aeea6ffaaddb6f41292d5cf9fbe0101800803023bbf01a6ec0e95f7fbb6bfffb77e8000000001838c9f93fe4c780000084c3c01000ff9cf71c7cffbe4c02800000800000029af000000625b1fe67f8223820041400fd3111c11afdb6edbb7beeeeec020a1081000000007f567fff7bfbffffca38bb00003800391f5cf7fe69dfdbc000028e2ec120080000000a6bc028040000000a6bc1200000,0x7fbfffffffffffbffffffffff7dffebfff9ffff6feffbffffdffd5b76f76eec3ec78f956edb7680b1be5caeff2fffed5bb777bbbd36b9adc2a9d5d4dff55bb6de825472bb73f7c020300100607ffff5cdffff7f9b5dbf6006addbbbdddea988082000040440201c1f00d37607529bfffeff5b5bbf400000060e000679cf3f020400007c2d86c08007ee7bf8e3ff3f74a084007c04e00000171d800000312fec73e7c117020180a787ed88b010d7edb76ddbdf7777608051a5e820000003c299ff3bc367fdfe570759ffe1cff9c8eafeb9f34feede00001581d6090067e10fe000002000f83800000e0aa34081bee3ebc800007eeef78e3ff],
pack [0x1fe000000000000ff80003800e0000400000100000060000ff80000000e97fb8a8152fcff22f200356ddbbeeeec96aeeec00000000000d5b7bbbb6adbdddd800001ab6eddf7776492ff71502a5f9fe45e4006aeeef56deeeec000000000006adbdddd800000040001ffc000000003e9fe03e06bef3e7d6de6003c010f021ffd5b7fadeafbcf9f5b798e01fffc0001000000fbe6cffe3fe1dfc1ffd73bfb9ecffe3fe1dfc1eff0078021c03fff80003ff8000000007ff0080000001afbcf9f5b79800f0043e9fe03e03c087ff56dfeb7abef3e7d6de63807fff00000000067ffff80ffc0ffebf1ff8f67ffff80ffc0fbef9bdfe00f0043807fff001007ff0000,0x70000c000000000000000c0000000000047edffdcfcaf3bf7efe67eba5e74cd420fffc0000001e000d5bb777bbbd0210100080084000802208bfff8bc124c2ff800000002adbb7bb7760000000ab76dbb00000000000fafffed5bb777bbbd00000000ab1111affaaddb6f400000000003e010180080301c47f01a6ec0e80e400003fff003c000004003800010000007ffc0007fc000180000006000ff800000000000cff01fe00000000000000070000000006920008010feb8e341201afdb6edbb7beeeeec0108743c0400000007007c070383e0380120083fffb1ff834300e03f0001c0000000090200000c000000000000000c000000000000000cff,0x23f6ffee7e579dfbf7f33f5d29f8e6bfff8ae11262ff8000000055b76f76eec000000156edb7600000000001f2fffed5bb777bbbd000000015622235ff55bb6de800000000007c02030010060388fea207ffe0000000f0006addbbbddde810808004004040020120400d376074040fffc0000001e000000e00020008000003ffe0003fe0000c00000300007fc0000000000067f80ff000000000000000380000000034900008087f5c71a4100d7edb76ddbdf7777600843a1e020000000383e00381cf801c0090041fffd8ffc1a1c0601f8000e000000020810000067f80ff000000000e00000007fc0001c002000000800000300007fc00]] [ pack [0x3ff6ff9ffffbf7f3f5f7ffff003ffffffff0000ffe007f800001fffffff00fffffc000000001fffe0000000000000000000001dfdbfe7ffdf7efe7eeee00dbbffe000000007ffff000007ff003fc0001e005dd800001fffe000000000000000fc0ddf7ffffffffffffffffffffffffffffffff00fc0ddf7fffffffffffffff0000000000000000000000000000001fffffffe01fffffffffffff8000000000000000000000000000000000000000000000000000],
pack [0xffff003ffffffffffffffffffffc000005bbfff00f02ddc000000001fffe0000000000000000000000000000000000000000003ffffffe01ffffffffffffffffffffffffe001e1ffff800001fffe0000000000000ff03f220800000000000000000000000000000000ff03f2208000000000000000000be9cef538097f8fbe9cef5380001fffffffe01fffffffffffff800000be9cef53897f8fbe9cef539f1e5fa3c97f8fbe3cbf4780],
pack [0x400900600004080c0808ffff003ff00001f0000000000003f07ffa44000fb0fd2200000010f4000140ffd000c00fff0000000a002401800200101810103f244001fbffffff80000f8000000000001ffe01fa220001f800018670ceed7fa0100000000155adedb656dbaaedb755db6eab5bdb6c0000000015b6eabb6dd576db0000000000000000000000000000000f8f2fd1e0097f8fbe3cbf4780000000000000000000000000003fffffffdfffffffffffff80],
pack [0x5f700000000000000000000000000000001fa44000000fd2200000000000000000000000000000000000000000000000000000eee3f24400000000000000000000000000000000001fa2200000000000000000000000fffff22ca00000001800000000000000000000003fffff22ca000000000000000000416310ac0168070416310ac00001070d02e0016807041c340b8000000416310ac168070416310ac20e1a05c16807041c340b800]])) (inflate 11275 2768 (minus hi lo) (lookup2 2768 15 481 31 [ pack [0x5193],
pack [0x5236],
pack [0x12d5],
pack [0x2c08],
pack [0xb7f],
pack [0x6d7f],
pack [0x0],
pack [0x73ff]] [ pack [0x6c0f8448],
pack [0x488b0dcd],
pack [0x6e1bd100],
pack [0x2032],
pack [0x2859a2fc],
pack [0x4777d3d3],
pack [0x980b0d2],
pack [0x76080f2d]] [ pack [0x2f967c00e10b090b753be6f7eeef2000ff82710080110018039d6fbf99797ff43e3af2fedebf0937fffffff56d7ad29effe3f1bbff75f2ffdff1fcfeff26ffb9bfc1bc3f0780809937fa7fc7fff30883f9ffff873447bffbcffffffe13062200f8c2c018cc04b2e0f380fa020b00702162c17e86d3ed94fdf8e0d8f61830030226222dd2fff6708ffc8f8c79b7fbb8800b3ffcdc443007c00600e73bf32008284700000f306001f3f0013889c00003983000e644ffdc3fbf1fc09843d0c3200fcdd0e730000fc1822791d7fa8051800000308000d10e7efdc3fe200c89f8fe20c4003f0c3e00fcf50e7017f91d0040007fa8051f00000384000d18e73007fee1,0xaf2fedebcc9b2b3f46df76bcbdffdffc7e77a4bbddd3d06e0f8124008525d967967ffcc220ffffffffffd43dbd64cf7e7ffce2cd11effdfbffffff84e201803e11b0073b6a39283cf83f90dfc01e0870b07ba1b7dbe53f7c7136],
pack [0x33927ffbff644064201bc2d4eeffdffe250ef340025018f830843fffd1795695141ffff7fff8f7f80002bdffffffbdffff8381ba8625e0410400703ef7269711bfdfbbf7fc0efff934f81f81fffffff3f9f7f078cfffff7de4018000130620008000c004a9a000e08364f5c3f707faec10cda1177f826801071904f851ffeffb890186007ff27695a4c506f135cbb77fff8943bcd00094063e0c210ff3dff78007000009306001f38ffec001800002983000e000e0dc3fbf0000000280fc00000d10e7c0900ec1837d01845d13f2108c4e8000fcdd0e7f0d4bc1b84001f80000001fa80fc00000c50e7017d0186fb060d2d13f2010c4e8000fcdd0e7c09706a5,0xffffdfffb37feb2346a192b81dc1040c121fe4a6e4d3f7effffff71fff253e07e07ffffffcff00000eeffff27fdfbffe7dff1d33ffff7f7900600004e20100200030011968003820d92bf0fdc1febb04334545dfe09a00438c41],
pack [0xffefbf34f55fbfddabdfffffffef2000ad027120003300190ff7b6fff7b7969ed5df05092fef9d0020414237c29f773350820180002402cb1c01c0c63028001183418830040080014000000066efff7d301e700000001f7ff4018cdc1306240180c4c2639afb4de08304f1829f0678aa8dc9a107619043030c0637f9b6fcd3d358dd562d7ffff9e5a7b577f77dcff0001b89409c48000c00061339cdbf20087fff0303ff30600fff8000077780c0fe983007e601af085fbf18002017d0c320003f30e730080fc3937f9183a28051800201708003f30e7afd4740208c8bf8c02104bfbc0c3000ffdf0e7017f8196ff0e48028051800201700003f30e7300d06a3,0xf05012fea158221f005e76041c4104080004281b1dc050620c0104000140c1601619bbffdf50078f00037c024f8f158c07cce2cc00077fff6de20004e241006030321ef7bffff83ce137e067c19e2afbf26d41d87f15ffc272bd],
pack [0x2392fc00e100020274bbc2d4eeef0000778271008030001800cce6fff1fbfffc7efa00000ea800c80000003d501a101273820180822400400400400e2120111183c18801040080090098018066e308013018000000001f7de4018000130620018000c006abb045e08360f4437f00782000c16a86cd820001000020f053f0038200080d54fffa7efffe9fbef135cbb0001b9de09c40200c0006003359b300000007fcfc09fffff1f380000001bf3f02fffff8e600a0dc3fbf18000003c0c3000000000030000fc1837f818002805180000030000000000a0dc341b84c01f8c000001fbc0c30000000000017f8186ff060802805180000030000000000300506e1,0xa00000ea801ce203002092001c4004080008600624c0706200410400030026006019b8c2006900000003d4100d04050c0600000000077f7900600004e201006000300199ec04f820d82b90dfc01e08003053a1b3608000400008]] [ pack [0x993fefdedeffd8f9b763fcffcfbfff9ee0c08348fff3fe2f90cc1c000402407c106000f013fc0038110178c088201ffe8116a06001e00fdfa03c1fbf],
pack [0x130ffeddefaf93001b7c38c87cd9daf9e00000308c03bdea0dc3703f7f9edaf82bbc38e0fedda7fc53cf50004077f008d771757a00000002050000040],
pack [0xcffe1fc1e0068ffb88bf00000d9d801e073f7757c00c00c067d1ffec7c1e007c47bd80006dd803c0c006073f7f5f0080a110a14001e00fd0203c1fa0],
pack [0x12101f23f1ffe20da089c0078023d800084c18020000c219890c4081b87f1ffec449c00f07bd803a0410cc4c584dc008c881688807e0010204fc08040],
pack [0x88c010212500880002c070500d00101c0004041f38010060441114080212500010c070a000008000900300000020e07ffeeffe800000002040000040]]))); let yx := (inflate 11275 2768 (minus hi lo) (lookup2 2768 7 566 10 [ pack [0x20],
pack [0x40],
pack [0x20],
pack [0x40],
pack [0x6e],
pack [0x37],
pack [0x38],
pack [0x44]] [ pack [0xfb],
pack [0x3a0],
pack [0x5b],
pack [0x3a0],
pack [0x131],
pack [0x18d],
pack [0x2],
pack [0x3fd]] [ pack [0xffef03ff1ffffdffdf652faab9312d9f8d0eeee50ee107e0ffbb5f1a1f350687ab27fffff9fffe10024d3bc38007db7f4c87f1fb7c37f00004007030c63eee19fd0a31463c03f3f1f7607e07db50008e0218803cfc7f60511d258a9077d00465003c0e7ddc4fba38fb8dfb968807c2efff1edfb99e7e7ffe0fffdfffbc001003fff7fbfb8687f181a1eac947eaae51d9e82140989943b801f87feeb3c423cfa778e3e3f7913f8e0c01e7c77e40c0fd8810071f896009403f3807239fd5df26603f2400fffc113258a781ae5f8ff3807e3ff044fff67186f29cc0228c0206c01d02a03c5df06603ce400ea07e5800408452f8fff80fe3ff38c03f6000f00b004e,0x3fffff8fffeb22ff3edf5e7f4380240b919023b9d7cfcf9c500f04fc7d1dd8ff9ff6d631e38600838efc182271cd7f808610e3cf1fd840574963241dd94019400e019f7713fb08bce377e5623ff1ffffc7beee679b857f8071f7],
pack [0xf3fbfc04e174f7f6feffcfdeffef208677827360827000383ceeeffffffffffffffa08080eafebd800403bfd501a93deff82819a8624e0410400501ef12297119fcbb8310c00907914f87f87e6e3080d301ef0000c477f7df5258a90130624018000c067bbff4de00265fd47ff07bace9dcffa9fdfe2152308e33ff9f7f01383d9dfdf7dfffffffffffffff5fdeff0887b9de09cd8209c000e0f3bdbf70049877f0303ff30600ff78021c66fc0c0ff983007e601e0dc7f8018002017c0cf00003f30e7f00c1fc3920781845f81f3800607f00003f30e7e0dcfc1b8cc0200c00100bfbc0cf00003cf0e782078186ff0e4d2f81f3800607f00003f30e7f00f06e7,0xa08020eafebfe22306a192381dc10408101c60a6e4c3f2ee0c4304041f053e67e679b8c2037b00008cdfd4100d45ef4c07dc000311df7f7d49632404e2410060003019ddffc6f800997bd1ffc1eeb38f73f7a7f7f88548c071cf],
pack [0x3ff7c000010fef0ffdf1cafdffa10000850260000020000003ddef1a31fbc68c7ef3fffff8fffe103e7c7bc1800397ffc08271857874128a1c01c0c00021683981000000040080010b0260065b5430fec9f980043c47e0d30c93844c1328481300c3019eef14f725f7e3ffcfe8004021fbc3ff8ffe0e00fe0002e8ffdf0000023fba3ff7c68a7ef1a29fbc753fdff00008214098000008000000f77bc400498f781f1ff75ea07e040021c6ee47c7fdaf503f06776ffce0401800e077c0c3001fff73ff300cb10e355f9b95fa805180020170a303f30e760dc6dff9ccee00c02305a07c0c3001ffdf3ff975f9b910438d5fa8051800201706303f30e7300b06e3,0x3fffff8fffe8221f015e3604a00a1c08606020590dc04000000104000102c1600616d50c3f8207cf8ddc180001c7fff27e30020f11f8c0d324e09304c48a04c011c067bbc63dc97df8fff3fa0010087ef0ffe3ff83803f8000bc]] [ pack [0x187fe0023ee000e00001180897a853e46fea53ce8324404187f8003860023ee0001180197a853e0efea508083cf032400000e000000e0e9c03f9181e073fee93807f007e073f9d],
pack [0x2000000280029400010737f05ff21f961dabce80e47c7c0080009300000280001073ef077f21f9517a8f8fbcf00e5602abfd60355fc7000000c01e000077000000c01e00000e],
pack [0x6002029ff0007fc118000000010000000000830000000007fc0060020287fc11800000001000000000000010303fffffffffffffc00000d00000000d0000001a0000000d00],
pack [0x5580000000010a0000000000000c0000000000001800000558004480000000000000000000c00000000000000001800000000000000000000000000000000000000000000000]])); Veto.mk 11275 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xefffffffe000efffffdfff0003a0201d01,0x1000020010001000002000801c5fc0e2fe,0x1f100000001f3f1000000000fffc5fdfe2fe,0x60effffdffe0c0efffffdfff0003a0201d01],[0x600000000000c0000000000007ffffffffff,0x7e3a03f1d01,0x7e3a03f1d01,0x7ffffffffffffffffffffffff80000000000],[0x3f000005f9ef3f00000000007fffffffffff,0x60effffdffe0c0efffffdfff001fffe0ffff,0x5feffff8060fbfefffff80707fe0001f0000,0x1fffe0ffff],[0x5f37e0fa061000100000a0708000001f1d01,0x7feffffdffefffefffffdfff7fe3a03f1d01,0x20000005f9ef400000005f8f781c5fc0e2fe,0xd81f0a061000de07f0a070800000000000],[0x1fd81f08061f3f00000000007ffc5fdf0000,0x60fffffffff0c0ffffffffff801c5fc0e2fe,0x20000000000002000000000000000,0x7f27e0f5f9efff21f80f5f8f7fe3a03f1d01],[0x7f27e0f5f9ffff21f80f5f8fffe3a03f1d01,0x7f37e0f7f9ffff31f80f7f8fffe0001f0000,0x3a0201d01,0x7f37e0f7f9ffff31f80f7f8fffe0001f0000],[0xd81f02000000de07f0200000000000e2fe,0xd81f0a061000de07f0a070801c5fc0e2fe,0x3a0201d01,0xd81f0a061000de07f0a070800000000000]] [3, 28, 31, 69, 117, 120, 121]) (let caps := (lookup2 2285 15 100 14 [ pack [0x2fc0],
pack [0x987],
pack [0x420],
pack [0x6fe7],
pack [0x400],
pack [0x54c],
pack [0x912],
pack [0x400],
pack [0x7d5e],
pack [0x400]] [ pack [0x2c22],
pack [0x826],
pack [0x2724],
pack [0x2f4e],
pack [0x1],
pack [0x3ae5],
pack [0x12f1],
pack [0x2df7],
pack [0x3f07],
pack [0x0]] [ pack [0x9fffd9a479ffffd3f02010002000adebc6b6a7e2eae5bfcbc56f5e35b801a1c4909b6ae2d06c004591e43b7fd1859815206b7d19016084eb70ce2b30c007d144f5bfdbc65f6b5bc5d5cb7ff83f3caa197b0d76c8128af2b222393b01bbffa5cab40149411c9029fffd9a479ffffd3f02010002000a5e27d9f1a7c001ae2484bb2b968360022c8f21d7fe8c2c60a9035bd128c890ed00b386713b06003e8bec63f3bb78a00f64be89fff3dffe5fa2dfff67e16fc00104fc5f631f9ea800f64be9fff3dffe5fa2dfff67e16fc0010041283d04f0820c09710ffc450790906212bc2012223c03ff1025207c11e0841812fc43f8879085a83108de0809111e01ff88,0x1eb7ff83f0fcac17b07b6abd204a2b423892e80fbffadeab4014a41c4882],
pack [0x159802000ce81f02010002000abe08189079ae6e9fc0b355f080c45e23cf8708a9d0e0f93ff8470ea0b40407b9822e05f4107f05f8464beb0e0cf3ff840ffeddf57c105141b35cdd3f873cf3cfae6fecd8f080d6ecb8800003bf9a4e73db38c02b40000102000159802000ce81f02010002000859afd040682de237c38434f4307c9ffc238750560203dc611702fa3fc83f9062f82ded8704f9ffc207e810544366e00f9b4888017300020e822001234117c00100f37f4084a16800f9b488017300020e822001234117c001053e7f42abdf600000700ec42ee8657e05ebf7d800001c03b10bcf9e834fbf400000bc0388686574df02f5fbf400000e01d885,0x1dbbe73cf0ffa3efec74f3b22035b8800002ff8e4e735938c02b40000082],
pack [0xdfffd9980dfffee0702010002000b13038495803f6f48034078981c2463e14008f63d0e00087f93a1810c6879e007fe01f0882e11e187b2d820e004078ff9e00edb062788094a407ede900000fc37020c012000821520440000004224000440444043000000ccdfffd9980dfffee07020100020009a034e40e18343e10047b1e8380003fc9d0c0862c3cf003ff00f8440017086f2b8f0c087004031ffcf273880c4480d0009b4045fff8fffe1fb00fff63e807c0010300539c4061450009b405fff8fffe1fb00fff63e807c00100012c0083cbe00000700ec7c78020600312f37800001c03b1f0258001078fc00000bc038f804061f00188f9bc00000e01d8f8,0x1db60000ff07008c0180048020854400000102300004404440430000014c],
pack [0x20000027a200011d800000000000ab6480000000e3e7c034015b280001c46a1bf44fd0f0c00590001e11ca8020f05ac868ca8001e4c7917d850f0a0050882088e7b156c024000001c7cf8003cfc32f0042f20000000802022239451e40002002000001411cafd20000027a200011d8000000000009a00dd240000bc460dfa27e83c600328000f08e4c010782ea43465422000f857bf260307830020c4106e804400000003f804932000700004007000004038000010000374024001203f8049200070000400700000403800001040aab4000f0820c09010338616800067ba6bc2012222000ce1955068001e0841812c04070e80013233dd2de0809111000670c,0x1cf6203cff04f0042f80020000002042389509f0000200200000241c4b7d]] [ pack [0x185c8d9c31846cbac3554a529],
pack [0xec0476046ec3b00846118c631],
pack [0x300107e00008607e00c6318],
pack [0xde8070000c03bd0000000000]]); let marked := pack [0x21000000000000000000010800000000000000000000000000000000000000000000000000000000000000000000000000000010420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000110000000000000000000000000000000000000000000000000000c0000000000000000000000000300000000000000000000001800000000000000000000000001800000000000000,0x200000000000000000000000000000000000000000000000000000000]; Trim.mk 2285 [caps.take 5,caps.drop 5] [ pack [0x2003ffdbf201feafa020903920000860002007020f1f33be044300010018e2079b3f00101004005e8681c0002f0525042d1c05f00bc0eaf80101010040002f001e6510c000401a041e3e57743ed30f39c93b74c8cd60f0302240c527dae709e8344ab440247ff2003ffdbf201feafa020903920001f0219000020218e03cd9f80040802002f4340e00017829142168e0002f80eaf805e010080802000178c800010340802cfb013201ff20033fa72001f3e397c00000e0464000081202cfb01201ff20033fa72001f3e397c00000f1902060101c0080431cc785040c019e150407010010c731e0327840c02038010030c78f040c0ba0cf0b02038080086398f0,0x3cd2743ef40fc9c93db483d23358302090d0a7dae709e8342ab4400c7ff],
pack [0x6003fffff601ffbfffffffffffffdcffffffffff1f1f3ffffee7fffffe3ff7e79ffffffffffffffffffffff86f8fffffbfffffff1ff8fffffbfffffffff86f771e6fb9fffffffffe3e3e7ffc3fffffffff3fffffffffffffffffffe7fffffffffffffffffffff6003fffff601ffbfffffffffffffffff3bffffff63fff3cffffffffffffffffffffffc37c7ffffdffffddfff8ffff8fffdfffffffffc379dffffffffffff3fffffe01ff2003fffff001ffffff3fffffffceffffffffff3ffffe01ff2003fffff001ffffff3ffffbf5fcbfff3ffffff1ffffffdf97fff9ff5fcffffffc7ffffff6bff97ffe7fffffe3ffffff97ffeffcffafe7fffffe3ffffffb,0x3cdffc3fffffffff3fffffffffffffffffffe7fffffffffffffffffffff],
pack [0x6003ffffb601ffbfffe3b97fe38fdcebd4324e011b1b33b802e75ea1923bf7079fafbf53880f9cdfe6913fd86f8ffff7adffddfe1bf8fe7ec3f93880fd886f221e6f91ff2e0718083e3e7ff82fd84fe0353cf4ffdfe0b0b4c3c04107904265cef4423271e030e6003fc03c201f80e7e0ae33e03881c02192052e863ffc3cffffc2cce07e91d8b74619037c7795bdffcd1cbff0eaf405e016490f01e00179cbf4e0730171bfffcfdc01ff2003bffff001fbfffffc7f1980464a20ba14d1efc34001e60003dfffd001e1e391f07013f1b036683b9ffffffdfce79f86cd01ee170f67ffffff7f39e6bf802000103f0f3eeea54f17ffe6800c0b00007060071094f8,0x2c92743cfeffffdf1fdf7f22f06f4f27fff3e3f6e777974c782fc3fffde],
pack [0x6003fc03c201f80e7e0ae3be03f808e5ff0383061f1f3fa60443a157683ff7e79ffff0bd771df33b17eac1a06f8ee5bfbff9a7fe0bc0eaf201c925700f002f75164539d45f629606363657743cffffffdf1fdf0bc1bfcf4f27ffffe3eee77fb74c789fc3fffff6003ffffb601ffbffff7bdffffffd3013bdfa93563bfb3cfd7dbd7b1cf3eeff3c99fec37c7ffffd6ffec96ff0fe7e8dfe1fc9e087bc4378c9441720c08d5efc356201e60003dfffd001e1e391f070f0608e5fa703ff3ffffcfe01ff2003bffff001fbfffffffffb05fc0904045f879f3a97978417ffe018150010e0c00ea125f636785ed86fbfffff3fffaf06ad0bf0f70b87bbffffffff9af3,0x3cdff82fc62f383536f482dff7f8b2c0f04886c8426deef422b170782af],
pack [0x6003fffff601ffbfffff7fd7ffffdcfffffffaff1f1f3ffdfee7fffffe3ff7e71ffefffffffbffbb7f7efff86f8fffff9ff3faef1ff8fff7fbffffffbff86f771e6bb9fffffff5fe3e3e7fac3fbeffdf7f3fffffbfdfbfffdfbf7bc7ff5aff7ffff7fbbfdfbff6003fffff601ffbfffff7fd7fffffbff3bffffff63fff38fff7ffffffdffddbfbf7ffc37c7ffffcff9fddd778fff78fffdffffffdffc379dfffffffbffffffffffe01ff2003fffff001ffffffffffff7fcefffffffffffffffe01ff2003fffff001fffffffffffb05fc9fdf3fe3fffffeffffdf93fbf9fd5fcffcffffffbffff6bf813fbe7fc7ffffffbfff93fbeefcfeafe7fe7fffffdffffb,0x3ccfac3faffff77f3ffffeffeff7ffdfef6fc7ff5aff7ffff7fbbff7bff],
pack [0x6003bbb76601ffbfdfff7fc6ffffd4bfffdffaff02023fddfea5fffefe0501e004c24dffeffaefa01ffffff86f8bdaea9292fa010420152178bffedfaff06f00040ba97fffbff5fe04047fac3dbef0df7f3fdf37329f0fcfdfbf3ac7ef5af617cbb54bbfdfbff6003bbb76601ffbfdfff7fc6ffffebff2affffdf0050f00261277ff7fdd7d00ffffffc37c5eeb549497c0100815210213c5fff5fdf7837957fffeffbffff31ffffe01bd2003f77df001dfbeee3fffff7fcabffff7ffff31fffe01bd2003f77df001dfbeee3ffffb057c979f2ff3fffffeffffdf92f3f9e55bcbfcffffffbffff6af811f3e5fe7ffffffbfff92f3ecfcf2ade5fe7fffffdffffb,0x80fac3daff0f77f3fdf7c2dcca7cfdfef2f47f75af617cbd54bbff7bff],
pack [0x2003c3dbf60136aff1fddef9fc7748742aecbffa1f1f3ffffc472ff81c18e2071b3e2a5230e00effee55fd782f05275d3fe77ae91ff8fffffb07d72fd2f86f571e6f90eaa1d97ff43e3e7f241f379f1fea2b24c8ad5af6f1380effe57fff8968b7fffc8c075f32003c3dbf60136aff1fddef9fc777ffe3927fc0e218e038d9f12951870077ff72aff3c178291ee9ff3bd5d748ffff8fffd83eda7e4fc379deabf99ffe9efde3ba3601df20023ba720017fffefcf8eefff4ef55fcc83efde3bb601df20023ba720017fffefcf8ee8f190bfff10207060f76ccfd9011099ff5fc48f1d3ffddff3e032797ffe2040e0c13d5b9f81108f2cffafe2478e9ffeeff9f3,0x3cdf241f3d9fc7ea2d24ebd22b56f1380effe5bfff8968b7fffc8c075f3],
pack [0x6003bbb76601ffbfffffffe6ffefd4bfffffffff13133fcbfea5fffffe3fd7e78fe7ffffeffffdfeffbf0ff86f8fffefb7dffff71fb87f3ffbfffefffdf86f77060fa97ffffffffe26267ffc3f6dffffff05df3ff2bf4f4fffffffe0affff6974ffd4fffffe316003bbb76601ffbfffffffe6ffffe5ff2affffff63fdf3c7f5fffff7fffeff7fdf87fc37c7fff7dbeffddffb87f3f8fdfdffff7ffbfc379dd9ffffffffffffffffe01ff2003fffff001ffffffffffdfffceecfffffffffffffe01ff2003fffff001fffffffffffbf5ecbfff3fffffffffffffdf97fff9ff5ecffffffffffffff6bdf97ffe7fffffffffffff97ffeffcffaee7fffffffffffffb,0xc1ffc3f5bffffff03df7d2ffcaf4fffffffe077fff6974ffd4fffffe31],
pack [0x6003fffff601ffbfaff7bd7fffdfdcffd9fffdff1f1f3ffffee7fecffe3ff7e79fffffbffffffffffffffdf86f8fe7ffbfffffff1ff8fffffbf7fffffff86f771e6fb9d9ffffeffe3e3e7fdc3fffffffdf3ffbf77fffffffffffbee7ffbdfffffbbffffffffff6003fffff601ffbfaff7bdffffffffff3bff67ff63fff3cfffffefffffffffffffffbc37c7f9ffdffffddfff8ffff8fffdfbfffffffc37957fffffffffbab56effe01bd2001b77df000dbbeffbfffbfffcabfffffffbeb56efe01bd2001b77df000dbbeffbffffbf5fcbfbf3fffdfbffeffffdf97f7f9ff5fcfffbf7ffffffff6bff97f7e7fffbf7fffbfff97f7effcffafe7ffdfbffffffffb,0x3cdfdc3fffffffdf3ffbfffddfffffffffb767ffbdfffffbdffffffffff],
pack [0x6003ffffb601ffbdffff7fcfffbfdcffff57fdff0f1f0c43fee7fffabe3ff7e39bfff7bdff7f737fefef3c786e8ea53fb7e77ffe1ff8effffb77dfbff2786e771e6eb9fffeafeffe1e3e28d82f4847e07724fbff7eff7fffddf7ffe43fbdfeffffbfefbefbe316003ffffb601ffbdffff7fcfffffe4ff3bfffd5f63fff1cdfffdeeffbef9bff7f79e3c3747515fdbf3bddfff0fbff8fffdbbefbfe5bc371dfffeafcfff7f72ddffe01ff2003fffff001ffffff7fff7f9fceffff57ff7f72ddfe01ff2003fffff001ffffff7ffffbf5c4bfff3fedfb76fdedffde97fff8185c4ffbeedddf7b7ff6b8f97ffe7fdbf6ed7f7bff97ffe6dc0c2e27fdf76eefbdbffb,0x3cddd82f4227387722fbfdffdfbfffdf77ffe43fbdfeffffdfdfbfbbe31],
pack [0x6002ddffb601ffbdffffffffffff5c7ffffffdff1f1f0043fee3fffffe3b77e71b3e2f5ffffa6fdfe36f3c586000251925e65dfe1af8eaf27bf9ffffaf7060771e6038ffffffeffe3e3e00dc1f259d1fe2202bfffffffffffdffc10411bdfffffffffffffbe316002ddffb601ffbdffffffffffff64ff1bffffff63b7f38d9f17d7fffcd7eff1b79e2c3000114c92f32ddeff0eaf40d7fdfcffffdf38300dffffffcffffff64bfdc00ff2002ddffd0016effeffffeff9fc6fffffffffff64bfe00ff2002ddffd0016effeffffefbf5c4bfff3ffffffffdfffc1e97fff9ff5c4fffffffff7fff06b8f97ffe7ffffffffffff817ffebdcffae27ffffffffffff83,0x3cc0dc1f199dc7e2202bffffffffffff7fc88409bdfffffffffffffbe10],
pack [0x6003fffff601ffbfdfffffffffffdcfffffffffd1f1f3ffffae7fffffe3ff7e79fffffeffffffffffdfffff86f8fffffbfffffff1ff8fffffbfefffffff86f771e6fb9fffffffffa3e3e7ffc3fffffffff3fffffffffffffffffffe7fffffffffffffffffffff6003fffff601ffbfdffffffffffffffd3bffffff63fff3cffffffbfffffffffefffffc37c7ffffdffffddfff8ffff8fffdff7ffffffc379dfffffffff7ffffffffe01ff2003fffff001fffffeffffffff8efffffffffffffffe01ff2003fffff001fffffefffffbf5fcbfff3ffffffffffb7bdf97fff9ff5fcffffffffffedef6bff97ffe7fffffffdffef797ffeffcffafe7ffffffffff6f7b,0x3cdffc3fffffffff3fffffffffffffffffffe7fffffffffffffffffffff]] [(inflate 2285 22 (marked) [ pack [0x3ffff0],
pack [0x2100ff],
pack [0x210000],
pack [0x1eff00]]),(inflate 2285 22 (marked) [ pack [0x3fff00],
pack [0x0],
pack [0x3fff00],
pack [0x0]])] (inflate 2285 22 (marked) [ pack [0x0],
pack [0xff],
pack [0x0],
pack [0x0],
pack [0xff],
pack [0x0],
pack [0xff],
pack [0xf00],
pack [0x3ff000],
pack [0x0],
pack [0x3fff00],
pack [0x3fff00]]))),
(let baseCode := [ pack [0x67e9ba6eefc7efa97ed227ddddd589fb489f355585667e9ba4db79cdf76953b4a9e91ddaa7a513d5a69bbbb062427ab401dddddddd488fd36777777c13ddddf45f2811eea447ca04792aa42931f4dd3777c2f7d09f2811eeeeea447ca04792aa42931f4dd26dbca67697691090ec44243dd1691090e972ad5864b47b8954e3285da44243ad6c263db6dddbb697b4884876bd5dac3b763ee25538ca17696c2e9a2d22121dad84c7ba2d22121d6b6131edb6eeddb4bb48848772a363ee8b4884874b956ac325a3dc4aa71942ed22121d6b6131eedb6eddb4884874be5dac59f337b8954e3285d85d3696c2e9a2d22121dad84c7ba2d22121d6b6131edb6eeddb4b,0xdcdc7c451b114777a77a4f5bdddd3919a975e55b9b1fbbbbddd3919a975e55b9b1fbbbbd5d5ba2a4adddddddddf7a911bdb33fd34d53ba248005b8928a4f7577125149d5a911b9032514852237e495d3084cdb666776953b4a9e91ddaa7a5a3ad2b74ed4bac29759149d3bb4add852e9d3b8daa7358bd699536e330fd3b263187ad9594746dd1d5fbbbce8dd88513e7259457337359d90d2b36fa8a4fab5d123d88513d44877aed4b3d64248ec8a6ed772a271eb4ca9b71987edb1c61f2adf4ed4bad2975a349d3bad2974e83ddde746ed2a76953d23bb54f4a2774d377768c695f5756907bbbbbbbab13fa6ceeeeef92fbbbbf8fed227dd589fb489f3555856,0x61099b6ccced53da54ed2a7a4774bcf75a8491dc523b8a47471ba6e923b5a848ec52e8dd11bba5556b53bb54f6953b4a9e91dd2f3dab75a56eb66b3a775852e9da56ed2b74e9d8651288c1eb4ca9b71987ee99318c3d6cade7b77e8e87ddde746ed4aa9f38c15151aead9169d90d2b36fa8a4fab5d123da9553d468f7b56eb4add68d674eec8a6ed772a271eb4ca9b71987ec90c61e22574eb0a5d3a0f7779d1bac8491d64248e98e5bb5675551556b9f9d6ee776fcf734b76bb6cedbe959e6ddbe72139d76ee776fb5b8eaeca8d4ba776a9ed2a76953d23ba5a3badc6eaef6d5dedababadd375d5dadc75776d746eaadd951a974ee46919a4bb4aaed2b77cda,0xd31cb56aca8a22a8d7351acdce6df9e6496cd3659cb7d233cd9b7ce4273a6cdce6df6b5091dd2aab5a9ddc8d2334976955da56ef9b5b9b8f88a36228eef4ef49e93bbba723352ebcab7363f7777bba723352ebcab7363f7777a3a3757cb5bbbbbbbbbef56277be6ffa69aa77459202b7335159eeaee24a293ab5627728e4aa90a4c6fc92ba],
pack [0x8e7bfefffd5b7d4eeb8aceffffc933fe2b3b92093248e7bfedffebf7bfdf7fefbffbfbf6ffef5ff3efbffff54b7dfe72b7fffffffc933ff7efffffeaeeffffa9b5c5677e499ff159dc904992473dff7ffeadbea775c5677fffe499ff159dc904992473dff6fff5fbdc5fddf9bdfb3a6b5ff3ddf9bdf78d9aacd36afeff9b6776ef77e6f7f3566d7ffffffffc5feefcdefbc6c356698d5fbfe6d9ddbbddf9bfbe7bbf37bf6acdaffe7bbf37bf9ab36bffffffffe2feefcdefd9d35aff9eefcdefbc6cd5669b57f7fcdb3bb77bbf37bf9ab36bffffffffeefcdefbc5c356748eafeff9b6776ef37f7ddf9bfbe7bbf37bf6acdaffe7bbf37bf9ab36bffffffffe2f,0xadf7dfeffbfbffc95ffeffd7fff7fffbfffe5bb5bef7ffffff7fffbfffe5bb5bef7fffff7f7fefefefffffffffeb92673addfff7df77fe6c5335f188208ef27e582483c992673cd78248320ca7c441f728ddffeeeffdf7fefbffbfbf6ffeffff1aafdfb57f1aafe2b57f7fefbbf355fbf7edbdcb376df9d6ee5676dbf7f6d736d6af7bed7cbf5f7ffff9f9ff2554fbdbfdad59dd9aff35d6775b35acb366e72bf2554fecb2fff274abf97a5df9dadfb6dee6ebfceb772b3b6dfdad4db59d8fdfb57f0aafe1957f7ff1abfdfb5fffcfcffbeffdf7ff7f7edffdebffdf7fffea96fbfcfce56ffffffff9267fefdfffffd5ddffff536b8acefc933fe2b3b9209324,0xe51bbffdddfb7ff7dffbeffefefdffffe12dcdf7d9befb37d2d7efbb9afe12e6fbd9f9ff4d7e9ccd65cffedffdf7fefbffbfbf7fff6afe355fc56afeffe355fbf7ddf9aafdfbf6dee59bb6fceb772b3b6dffbb6b9b6b57bdf6be5fafbffffcfcff92aa7d6dd4ccc4ab16b4e7f35d6775b35acb366e72bf2554fecb2ffed5fc2abf8655fdff9dadfb6dee6ebfceb772b3b6dfdad4db59d8fdfc6aff7ed7fff3f3ff274abf97a5df3500304525662273337b94c45e2b9a735954b264bcaf8544478a8f61b3764c45e2afe12e6fa665659ffdbffbeffdf7ff7f7efffff096e6fbecdf7d9be96bf7ddcd7f09737decfcffa6bf4ccacb3fb76ffbf7fefbdfbeefd77d,0xe6a00608a4acc44e666f72988bc5734e6b2a964c9795f0a888f151ec366ec988bc55fc25cdf4e66b2e7ff6edff7effdf7bf7ddfaefb5befbfdff7f7ff92bffdffafffeffff7fffcb76b7deffffffeffff7fffcb76b7defffffefeffdfdfdfffffffffd724ce75bbffefbeeffcd8a66be310411de4fcb049079324ce79af049064194f8883e],
pack [0x75c1104446e6c6b95cf7358888f7cd7bdcd77df7cdf75c1106493489621a310d18c33080630df5850411111eb58ab0adca8888888f7cd78232222235958888de6e7b9ac7be6bdee6bbefbe6fbae088222373635cae7b9ac4447be6bdee6bbefbe6fbae0883249a44b1011b5373a290d8c4851b5373b8d6ecc9adb1d0ab324ee1c46d4dce9bd4dce892488911018da9b9de6f7564dfd4d42acc93b87118230410a36a6e747a9b9c90a36a6e74dea6e7449244488808da9b9d1486c62428da9b9dc6b7664d6d8e855992770e236a6e74dea6e7444924488da9b9de6ef594efd66d0ab324ee1c4608318230410a36a6e747a9b9c90a36a6e74dea6e744924448880,0xa9b0cd4b3752cdad8d30d61288849153632349153633111188491536323491536331111858510b51188888888894ef9af5625f8208191029b4531d3edbe52da386db6c94ef9af9456df6cdb71ff1b682426449332221a310d18c33080630d451b462040311b462366308110d18868c40810a10926c188db246d4ee39811dce71c7abee982928285711164288630c1404901c26662308738e1e92038d2040836a8630c18121a31b59668decbb43b1c43c97cdc746d9236a771cc7631c7148aa040311a462344308111b4720408888b214434621a31866100c61bea20822223d6b1561615b951111111ef9af046444446b2b1111bcdcf7358f7cd7bdcd77df7cdf,0x484c8926644031868c434630cc21a8a2310944828890511214410202881310a24288408844108c4c22c1100c61a310d18c33086a28062368c46cc61022368c40868c43462040850849360c46d9236a771cc40ee738e3d5f74c1494142b888b214431860b8c4c444c87ab8c208738e1e92038d2040836a8630c18121a300c469188d10c20443b1c43c97cdc746d9236a771cc7631c7148aa046d1c81022222c8511b59668decbb5cfb6dd98213fbb91e05100b305810049841820520a0426f33160028a10040b305801310a24222422822018c34621a3186610d4511884a241444828890a20810144098851214420442208444845042ab1536990d18434621110,0xb9f6dbb30427f7723c0a201660b020093083040a414084de662c0051420081660b00262144846261160885562a6d321a30868c4222153619a966ea59b5b1a61ac25110922a6c646922a6c66222310922a6c646922a6c6622230b0a216a2311111111129df35eac4bf041032205368a63a7db7ca5b470db6d929df35f28adbed9b6e3fe36d0],
pack [0xb941104444304474893d988888feee7cf663efbeefbb941106492f662200090004c080801301a1810411111bdee5302f6c8888888feee7823222222348888887049ecc47f773e7b31f7df77ddca088222218223a449ecc44447f773e7b31f7df77ddca08832497b3108304a008216c062c8104a0083cdb377036dc1050cd801c341280209828020892488910838250041c699eb8127a24143360070d00200410209401040500419020940104c140104492444884182500410b60316408250041e6d9bb81b6e082866c00e1a0940104c14010444924488250041c6b1ee8097911050cd801c34008300200410209401040500419020940104c1401044924448841,0x500e2a8086a02136e130060888836ca018a336ca018b11118836ca018a336ca018b111181811023cd888888888b6fddcffbb9f82085910b3eeeb1e77df752da3effbfeb6fddcffa9ffbfeffbdffbbe82d366493332200090004c080801301b11801204009180123100c81100048002408105ee6c03c68c4db12801858110200c2050084646c80807111640881883971b6fc23bbbffc80801906df842dfbf7894818839b0dc231880108c0000400024036000304626d89400c2c4188308b65204009190123320c811180020426888b204400120009810100260342208222237bdca60605ed91111111fddcf04644444469111110e093d988feee7cf663efbeefb,0x5a6cc92666400980024001302020362236d03280065000ca0f21020064136c1940064288321073321f391002600090004c08080d88012300246201902230024080024001204082f73601e34626d89400c2c40810061028042323640403888b20440c41ca03b3b3b344ff73dc80801906df842dfbf7894818839b0dc23002464048cc83204400024036000304626d89400c2c4188308b6520460008109a222c8111880108c00005cfbfeffed8bbffcdec0ce37ff3fd639eefef1dbfe7f43bfffcff328f5c03b7ff3fc136c1941d9a1f722004c00120009810101b111b68194003280065079081003209b60ca003214419083b343ee41ddca01c50006400120eee,0xb9f7fdffdb177ff9bd819c6ffe7fac73ddfde3b7fcfe877fff9fe651eb8076ffe7f826d832839990f9c883bb94038a000c800241ddca01c55010d40426dc2600c111106d94031466d9403162223106d94031466d9403162223030220479b1111111116dfbb9ff773f0410b22167ddd63cefbeea5b47dff7fd6dfbb9ff53ff7fdff7bff77d0]]; let ends := pivots (width 7208) 15 baseCode; let startsPilot := (width 7208) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7208 startsPilot (fun x => ([ pack [0x1d39c8466681f680380000000b78006dffaef8dee9feff7dd36f000ce4253340fb401c000000076ffaef8dfe9f7ffdf6f7d5241389a01634805576dbea482713402c6900aaefcd17ddcd1df8d3eddcd1],
pack [0x3fffebef77affe803bc410338b7fffedfffefcffadfefbffff6ffffff5f7bbd7ff401de20819c76fffefcffadf7feff6ffd7241b9fe09e7f8277f6dfee48373fc13cff04effffff7ffffffffffefffff],
pack [0x3f9feb6e76affe803bc410338b6fff6dabd6ec61cd5efd8dd76f7d3fe5f7bbd1ef401d020010076cfea749fe8f7ffff6ffd7fc1bffe09fff8277f6dbe0782703400f8f00eaefcf17ddcf08ff4eefffbf],
pack [0x1d7fcbef77a3de803a0400200b7be9edfe6ab49ee9fefff7f96dffeff5b73b57ff401de20819c76bad6ec61cdf7af636f7d03c1381a007c7807576dfeff837ffc13fff04ef47f4f5fffbfdf8f3eddcf1],
pack [0x22ee63e9312e088003c410338957ffa57ffae4bfedf2fefe2f2afff731f29897044001e20819c167ffae4bfed97ffbd659c3fc0bfe608fcf8236964ce7f817fcc11f9f046dbaf2f2f7f2f75f2d0f7f2f],
pack [0x22c623a91100000000801013800416803ffae003a5faf80e2c0082d311d28880000000400809c003ffae003a5d7fe0000802d808764089cb0222800405b010ec8113960445ba4072574077480d057407],
pack [0x79c8e7778cf480394000000b7be9edffbef8ffe1f2c678076f7d3ce475bbc67a401ca00000076ffbef8fee116f99f6b1c5e403fe201e3480147688ebc807fc403c690028fdfbe7a8f4ffbfbf8a8f4e],
pack [0x3f86aa60302f6e001bc41033894416250a56bc61045ec183f92882c355301817b7000de20819c1602d67c60047628600dfd7fc1be9e097bc825780dfeff837d3c12f7904afbafff277fff75ffd677fff],
pack [0x83121cf6781b2802880001380300000c0001000400004008206000890e7b3c0d94014400009c00c00010004000010160a02d808764089cb0222960505b010ec8113960445459405089408b142808940],
pack [0x1d77aa00002ffe0033c410338203e98800641c6004040181d6407d3bd5000017ff0019e20819c2000641c600420006200c16d81877c099fb0263a0160db030ef8133f604c7bd3b95f73b97a7b2ef73b9],
pack [0x1528200f07aa088001c400338023e900a0140463cd0c058152047d24100783d5044000e20019c0088140462cc60816009f97241889a016348057809fce483113402c6900af002fe0202fe006fc6202fe],
pack [0x40018040000000000000000000008000000804280000100400001000c02000000000000000000000008052800000400000000000000000000000000000000000000000001000000200020000002000]][x]?).getD 0) (groupPaths 7 (width 7208) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xa0220ffffffffd05ffffc850b155fffffffffffff80001fffffffffffffffffffffffff80000000000e3e0900000001040008000008020000000000903f13027fffffffe22ffff7fffffffffffffffffffff3ffffcdedff07ddbfedfffe9ffffffc08ffffbfc5fff7fffffffffffffffeffffffefffb07fffffffffa0fc000407f0000c7fffe7c6000080010000000007ffff3e3c00010002000000000e3fffffffff88fc000407f0000c7fffe7c6000080010000000007ffff3e3c00010002000000000e3ffffffff9ffffffff87ffffffffe7fcffffffffc22fffffffffffffffe7fffffff9ffffffff87ffffffffe7e7fffffffe128bfffffffffffffff9f,0x1094b7efc0911341f71fe1bf03fc37fde1d3e6ff000a0220fffffffffffffc0000fffffffffffffffffffffffffc000000000071f0480000000820004000004010000000000481f89813ffffffff417ffff2142c557fffffffe23dffffffdffffffffffffffffff3fffff5fff83ffdff7fff97ffffff00bfffeff1efffffffffffffffffffbffec1fdfff7ff9094b7efc0911341f71fe1bf03fc37fde1d3e6ff000]; let hi := pack [0x41dde00000000122000013224eaa00000000000007edc200000000000000000000000000000007000100000e0000000e0000000006441c0e000007060400000000000000310000800000000000000000000048000321200f02240120001f0000003ff0000403a0008000000000000000100000010004e90000000002403fffc08000010000080000001fc07fe09200038000400000003f80ffc1240007000000000000c03fffc08000010000080000001fc07fe09200038000400000003f80ffc12400070000000000000000000000000000018000000000001d00000000000000018000000000000000000000000001800000000000d7400000000000000060,0x36b40100100640208e01e40fc03c8021e2c1900fbe41dde00000000000003f6e1000000000000000000000000000000038000800007000000070000000003220e0700000383020000000000000048800004c893aa8000000003020000002000000000000000000480000a0007c0020080007c000000ffc000100e1000000000000000000040013a42000800036b40100100640208e01e40fc03c8021e2c1900fbe]; let ij := (mergePlanes (inflate 3339 2106 (minus lo hi) (lookup2 2106 7 385 16 [ pack [0x30],
pack [0x31],
pack [0x4e],
pack [0x7f],
pack [0x2b],
pack [0x16],
pack [0x40],
pack [0x3f]] [ pack [0xb900],
pack [0x27e0],
pack [0x1f],
pack [0xffff],
pack [0x7423],
pack [0xfe77],
pack [0xe071],
pack [0x188]] [ pack [0x203ff751dde5c7ff0002341ff800001000060000040001fcfff41fb00bf8001fbbfdf7f80bf8001f0c820016ffc00a4000000000006fffbfffffffff80000000002ffefe70a220014400000000001bffe7dffefff7c7fffcf472000203ff751dc05fc000fddfefbfd3da7ff0001541ff800001000060000040001fcfff41fb5fc00001fbff8641000800a4000000000006fff97ffffefdf80000000002ffefe7bffdffc4000000000010a220016fff9efe00000ffffe79fd198f3f30f7efe00000ffffe79fd198f3f30f7c000001dbfdbbfb6e000010000c6dfebdfdaf1000002000010000c000001dbfdbbfb6e000010000f6ff5bfeafe20000040000200018,0x37c7fffcf472000],
pack [0xdfe9fffffffffc00002fffe9780000000000000000000040062bf3480bf8000c0507edf80bf8000a4fe00030803fce000000600001bbffbfffffffff00000000002ffeffe4fe00030000000000006200fb1800c011beec6dfffffffdfe9fffffc05fc00060283f6fffffc00002fffea780000000000000000000040062bf34dfc00000620027f0001bfce000000c00001bbffb7ffffffff00000000002ffeffe30018000000000000064fe00030803eefe0000050001f982e1ff00ccf82fe0000030001f982e1ff00ccf80000001e3feddedb4000000000871ffe7b6f890000020000000008000001e3feddedb4000000000b8ffff1bf8320000040000000010,0x11beec6dfffffff],
pack [0xdfe9fffffde5c7ffffd2141ff800001800060000060001c3062bd34a0ffa0008c50fffd20ffa000918030003810030600000000000344237e91fff109248092244010855f18030004600000000000e0403780bc059beec6ffffa0b8dfe9fffffd07fd00026287ffe93da7ffffd0541ff800001800060000060001c3062bd34ffd000404e048c0180000306000000000003442061d5c2ed09248092244010855ef01780c600000000001180300038100ffe80020100007f80078fc003f03fe80020100007f80078fc003f030000158ff811e006000018000f47fc21b009600002a000018000f0000158ff811e006000018000e3fe1318088c000054000030001e,0x19beec6ffffa0b8]] [ pack [0x3167fa02f800000fff8007f899e8ffa03c462cffd85f7fe016001840ff0000000243fe0001ffff0007018efc87010203],
pack [0x3167fec4fb0003f0000058000607000002862cff409f000000001fbf0010000000bfffffffff00ffb80170023801fcfd],
pack [0x600000fd07f8007fb001000428100000000c01fe0000007a0ff6367302903fc01fffe00ff40ff010140ff0100],
pack [0x10098001f00000c2000000000000000000020130003e000000000184000000000000001fe0000ff000001000100010001]])) (inflate 3339 458 (minus hi lo) [ pack [0x1c00000000000c3b70ff000002f8daff5680bebc4000000000000093c1a10ffc0300eef9e3e12f2bff9fefdfff62fffff9fec5fff62fffde0bc],
pack [0x1400000000000c3ff003c0300c181fb123858306a0000000000061ffb03f003c0300c1961ae1a0f0037b0380001c000037b0380001c00041542],
pack [0x32024fff24c9156f0ff3fcff00515a0eafa7f42190127ff92648ab78a2b0ff3fcff00961ebe5f74037b2000001c000037b2000001c0001f1fe],
pack [0x281fdb000ddf72000c00000002e0c04e147a40f940fed8006efb90004180c00000002e69e11e500fc0848000790003cc0848000790003ca0a01],
pack [0x2c0ddb000dd37c20030300000318803400623ff7666ed8006ffbe5003540c03000002199e1184fff00003020000000000002000000000061e03],
pack [0x28cddb000dff72800f0030000302a004084a7cb1466ed8006ffb94000540f00300003009e10a5f0b00005060068300300005060068300341402],
pack [0x233f24fff200815ff0fc0fcff0e55fcbf7bdc04919f927ff90040affcabf0fc0fcff0e661ef7b004ffff8f9ff8fdffc7fff8f9ff8fdffc1e1fc],
pack [0x1f32ffffffd3ff7ff0fffffffefddffbf7c7bfbef997fffffe9ffbfffbbf0fffffffefffffe9effbffffaf9ff97cffcffffaf9ff97cffcfffff]])); let yx := (inflate 3339 458 (minus hi lo) [ pack [0x20ffffffeffff0c00003300001e3e0680187c20907ffffff7fff860047c0003300001ef9e361f020c39f8000790003cc39f8000790003ca0a01],
pack [0x140000000000000000000000000000000000000000014000000000000000000000000000000000000000000000],
pack [0x28ffffffeffff2c00303300002a3e0680187c20947ffffff7fff960047c0303300002af9e361f020c39fb020798103cc39fb020798103ca0a01],
pack [0x800000000000200030000000340000000000000400000000000100000003000000034000000000000003020008100000003020008100000000],
pack [0x32ffffef97e240033001cb80a1404af77d3c481997fffffcbf1affcabf330000000a7bebcf2000b169081c005ce000109000000000001716c],
pack [0xb32ffffff97e35ff0fc0fcff2e55fcbf5253cf85997fffffcbf1affcabf0fc0fcff2e7fff512f0fbc603fbf80fdfc03c603fbf80fdfc05f4be],
pack [0x34ffff0c8ffffce00c0ffe347d3ba0740bdfc3b7a7fff8647fffe7007740c0ffe347d3a9e5eff0fb0c0047c387221c38c0047c387221c3e0f41],
pack [0x3ccd00f360200ea00f03f0300fdae03c0800030fe668079b0100750035c0f03f0300fdd0020000f0c39ff0607f8303fc39ff0607f8303fb2a25]]); Veto.mk 3339 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x8914040,0x8913f3f,0x3fffbfbf,0x70e4040],[0xf9fffff,0xc0c0,0xc0c0,0x3fff0000],[0x3fff8080,0x70e0000,0x3fffffff,0x7f7f],[0x270e00c0,0x3fffc0c0,0x10203f3f,0xf9f0000],[0x3060bf80,0x70e3f3f,0x0,0x3fffc0c0],[0x4040,0x0,0x38f1c0c0,0x3fff8080],[0xf9f003f,0x8913f3f,0x70e4040,0x8910000]] [17, 56, 69, 120]) (let caps := (lookup2 745 3 100 15 [ pack [0x1],
pack [0x3],
pack [0x4],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]] [ pack [0x4c54],
pack [0x4c9],
pack [0x2a38],
pack [0x7efd],
pack [0x800],
pack [0x6bc8],
pack [0x643],
pack [0x2828],
pack [0x6feb],
pack [0x800]] [ pack [0x1fffffff1c81006e00c7f8208103e09020000000000966f907bfdff79fffffffbfe390200dc018ff0410207c120400000000012cdf20f7f7abfe00018004cc26037f98020cc26037f9b7fe00018004cc26037f98020cc26037f9b7df7df],
pack [0x1ffffffe0274408001000fc00eec5f001b20410243100040500003f07ffffffe07e04e8810002001f801dd8be003640820486200080a0000701080806a8000c1c01006a800301c0020001080806a8000c1c00006a800301c002007df7df]] [ pack [0xff00d9705ff806cb962084210],
pack [0xf01c14ce3780e0a60dcd84210],
pack [0x1cde619000e6f3641200000],
pack [0xc48090280624048a1284210]]); Trim.mk 745 [caps.take 5,caps.drop 5] (inflate 745 579 (pack [0x1ffeebbfd8bbf7ffefff83ff113e0ffe4dfbefdbcefffffa7bfdcf781ffeebbb9ffb177efffdfff07fe227c1ffc9bf7dfb79dfffff4f7f7abff7f7d957fff3e3ffff957ffcfe3ffffb7ff7f7d957fff3e3ffff957ffcfe3ffffbbefbef]) [ pack [0x77fffc0b80df03935bfb9dfd0087b7f93e3fc8947a77fffe3c0b80df03935bfb9dfd0087b7f93e3fc892200c0a0e000400402380010002082018141c0008008047000200041042108],
pack [0x7ffffffffffffffffffffffffffffffffffffffeff7fffff7fffffffffffffffffffffffffffffffffff7487f7ffffe4fffffffff93ffffff10fefffffc9fffffffff27ffffffffff],
pack [0x79c6ee4fe4dfb7f37bffbdffe49fbffdbf7fc897efffffba9e4af8d7e3d1df828dc5f8971f8de419c0876bbedb8f745ffc49fbeb0fff127e745f161f823e60a06fe14219e0586309f],
pack [0x7fffb92af8d7e3d1df828dc5f8971f8de419c0853f79c6eff52fe4dfb7f77bffbdffe49fbffdbf7fddbfb66f8b0fc11f307037f0b10cfc2c2ffdb75eecbffef3f7d63ffe3cfd17d4c],
pack [0x3fffbbff7f39fcefbc7fefc7fff8488fc3dff76fbfbfffbbdfff7f39fcefbc7fefc7fff8488fc3dff76fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdef7],
pack [0x3f47f20fc6fb47cea06ff78480ec1dff76b85800001c3f47f20fc6fb47cea06ff78480ec1dff76ddff3f5f1fffbffbfdc7ffefffdf7dfe7ebe3fff7ff7fb8fffdfffbef8ca32],
pack [0x7ffffc9bc7ef1fbf187bde39c7eef8fe3bbffffefaffffff7c9bc7ef1fbf187bde39c7eef8fe3bbffffafd5c7efe3aa40f8eeb8e47c3039bfab8fdfc75481f1dd71c8f860737f87e1],
pack [0x4804cff6ffe6ff7fffffffffffffff7fdfffffffcfc804cfe7f6ffe6ff7fffffffffffffff7fdfffffffcbfffffffffffffff7fffffffffb8fffffffffffffffeffffffffff7fffff],
pack [0x7fffffffb6dffff77bffbdffb6dff7f9bf7fddb978fffffcbfffb6dffff77bffbdffb6dff7f9bf7fddb8fffbfda5f77bff6dd96fdeffdb76fff7fb4beef7fedbb2dfbdffbeedfffff],
pack [0x7fffffef6d3ab46eefff77ff6dbdbff7fff6ff7bfdfffffdffef6d3ab46eefff77ff6dbdbff7fff6ff7ddff2d1f97efbfffffe7bbeffffffdfe5a3f2fdf7fffffcf77dfffffffffff],
pack [0x77fffbdd3f39fcece7bc72fe3f7be772dde63ffffff7fffbffbd3f39fcece7bc72fe3f7be772dde63fffbf77f7fbdddffcb376bf6fff25dbfeefeff7bbbff966ed7efffe5bb7fffff],
pack [0x26dd3ff5ffe7fffcc784523aff7ffff6fda03f7fbfa6dd3fdff5ffe7fffcc784523aff7ffff6fda03f7fbf7ffff7ffffff8fcdfffffffc75feffffefffffff5f9bfffffff8ebada76],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x36a8491da8491dadb2a2632d5091f463a749d1a47a6fdeeef7bfeffefdddddffddddddeceeeeeffeef67bfeff7fde480afd9f3ffdefa464c7f7bbb5c6eaedc6eaed7d9d5b596b8eafab5d3a4e8fabd37eaedafefdeeef7bfeffefdddddffddddddeceeeeeffeef67bfeff7fde4002fd9f3ffdefddeffbfeeeaaac667f77ffb5556333fb725ffeee6aac2b3fbbff66aac2b3fede3fffbfeffbb8aa9098fddffec55484c7edc13ffbb92a908c7eeffd92a908c7fb70bffed1a53da34a7b4694f68d29],
pack [0x3f12dcdf12dcdfc6a92b39be25cdfd3917cdf3f37effffffefffdfffffffffffffbfffddfffffffffeefffdfffffe299afbbf7ffffff37672fffff896e6f896e6fe354959cdf12e6fe9c8be6f9f9bf7fe6ece5ffffffefffdfffffffffffffbfffddfffffffffeefffdfffffe299afbbf7fffffffffffffff9049c8e7fffffc824e473febbbffff3049cc73fffff3049cc73ffadbfffffffffe4127239ffffff209391cffaeeffffcc12731cfffffcc12731cffeb6fffbbaeff775dfeeebbfddd77],
pack [0x23109448109448c2010908e62144e108020081d130478c44739fe7fe788888ff88c888e6444447fc47239fe7e3f8eda29fccf1ff8c7d1329463111884a24084a24610084847310a27084010040e89823a26528c78c44739fe7fe788888ff88c888e6444447fc47239fe7e3f8eda29fccf1ff8c788e7f9fc46efbe775e33ff977df3baf93657fc46efbe3baf19ff2efbe3bafe4f37ff9fe7f11bbef9dd78cffe5df7ceebe4d95ff11bbef8eebc67fcbbef8eebf93cdffc371c186e3830dc7061b8e0],
pack [0x236d03286d0328ddf6c4e6e6d832e0e66a1a858cb0478c44739fe7fe788888ff88c888e6444447fc47339fe7e3f8ff775fccf9ff8c78ca9cf63111b681943681946efb6273736c197073350d42c6582319539ec78c44739fe7fe788888ff88c888e6444447fc47339fe7e3f8ff775fccf9ff8c788e7f9fc477df73b9633ff9befb9dcb92d23fc47ddf775cb19ff3ddf775cbe4983ff9fe7f11df7dcee58cffe6fbee772e4b48ff11f77ddd72c67fcf77ddd72f9260ffc000398000730000e60001c],
pack [0x2000000800000800000000200000e0000200818030478c44639fc7fe788888ff888888c4444447fc46239fc7e3f8e0000f88f1ff8c780200063110000004000004000000001000007000010040c01823004000c78c44639fc7fe788888ff888888c4444447fc46239fc7e3f8e0000f88f1ff8c788e7f9fc460000000633ff90000000392003fc460000000319ff200000003e4803ff9fe7f11800000018cffe40000000e4800ff1180000000c67fc80000000f9200ffc0000180000300000600000]]; let ends := pivots (width 1546) 31 baseCode; let startsPilot := (width 1546) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1546 startsPilot (fun x => ([ pack [0x18c010000004040230100000008000000210ec6040400000101008c0400000020000000878020ca0019004a00610060083280064012801840155],
pack [0x3ceb170800047c0371f00c100081200002fdfe75f45c200011f00dc7c03040020480000bfa020ea8019c06a8061c068083aa006701aa01870155],
pack [0x3ceb170800047c0371f00c100081200002fd8c615044000011700dc6401000020400000bfa020ea8019c06a8061c060083280064010800050155],
pack [0x18c2110000045c03719004000081000002f4fe75f45c200011f00dc7c03040020480000bc8020ca0019004200014068083aa006701aa01870155],
pack [0x3ceb070800047c0141f00c100001200000ed7e75b41c200011f00507c030400004800003b2020228000c0228000c0080808a0003008a00030000],
pack [0x3ce907080000040100100c100001200000891e74a41c200000100400403040000480000202000208000c0208000c008000820003008200030000],
pack [0x18c001000004240130700400008100000294ec6050040000109004c1c01000020400000a78020020000400a00600020080080001002801800055],
pack [0x3ceb170800007c0371f00c100081200002e91e75a45c200001f00dc7c03040020480000b82020ea8019806a80618048083aa006601aa01860100],
pack [0x8c216080004240230900810008020000200046100582000109008c2402040020080000802000208000c0208000c008000820003008200030055],
pack [0x17080000580351600c100081200002f48000505c200001600d45803040020480000bca000e88019c0688061c068003a2006701a201870155],
pack [0x100206080004780261e0081000002000007488015018200011e009878020400000800001ca020ea8019806a80618068083aa006601aa01860100],
pack [0x216080004580041600810000020000070800140582000116001058020400000800001ca020e08011c0608041c068083820047018201070155],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 1546) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0xffffffffff7dcbfffb0fc47103c48fc09ffdfffffffffffbee5fffd87ff7f88e207891f813f7dff03df7fc0ffefbfe07beff81ffefbfe07beff81ffdf7fc0f7dff03ff]; let hi := pack [0x10000000003c880000040000000000000001c08000000001e44000002007000000000000000f5a9023d6a40801db4a0476d281001eb52047ad481003b69408eda50200]; Veto.mk 536 [(inflate 536 388 (lo) [ pack [0xcffee7fffbc57fffcffffff07a79ffdcffff70affff80f4ffffffff9fffe7f901f3fffcff207f3fffcff203e7fff9fe40],
pack [0x4002e7fffbc0ffff016e80000168005cffff781fffe000216e800d060181800f00c0303001e20c0303001e0180606003c],
pack [0xaffd180004170000ee917ffffc95ffa3000082e0001dff9e917ff2175845d670e4ed093b4e1c2eb08bace1c9da12769c3],
pack [0xffffffffffa5ffffeffffffffbfffffffffff4bffffdff7fffffff19fdc67f7fe53fb94feffe33fb8cfeffca7f729fdff]]),(inflate 536 388 (lo) [ pack [0x410800001380006651040ffd80082100000370001fffb6110000febc7ba91f3fde86f4a001fd787752007fbd0de9400],
pack [0xeefffffefdc9ff7ff77f9c3ffafddfffffdfb93fefffff577f9c3d115bc050ffe42d78085ffa22b780a1ffc85af010bff],
pack [0x1140000000370000488463c004022800000006e0000800888463c3eea43faf001bd28ff7a3e7dd487f5e0037a51fef47c],
pack [0xfebffffffff2ffff2fbbbbbfffffd7fffffffe5fffe5ffffbbbbbefffdbfff60ffffb7ffec1dfffb7ffec1ffff6fffd83]]),(inflate 536 102 (hi &&& lo) [ pack [0x2be57c1384e1384e1384e1384e],
pack [0x0],
pack [0x2bfd7f1384e1384e1384e1384e],
pack [0x281d0300000000000000000000]]),(inflate 536 102 (hi &&& lo) [ pack [0x3bffff8c631cc7310040100401],
pack [0x2d3da7ec3b0ec3b0ec3b0ec3b0],
pack [0x13e27c60581204816058120481],
pack [0x3adf5b13c4f13c4f13c4f13c4f]])] (minus hi lo) [[0x0,0xff,0xff,0x0],[0xff,0x0,0x0,0x0],[0xff,0x0,0xff,0xff],[0x0,0x0,0xff,0x0],[0xf0,0xff,0x0,0x0],[0x0,0x0,0x0,0x0],[0xf,0xff,0x0,0x0]] [120]) (Trim.mk 140 [[ pack [0x19edbfdedfc67db7fbdbf9f3e7cf9f3e7cf],
pack [0x912dbfdedfa445b7fbdbfffffffffffffff],
pack [0xaed24021206bba480424000000000000000],
pack [0xbfffffffffeffffffffffffffffffffffff],
pack [0x0]],[ pack [0x60000000001800000000000000000000000],
pack [0x70000000001c00000000000000000000000],
pack [0x8000000000200000000000000000000000],
pack [0x78000000001e00000000000000000000000],
pack [0x0]]] [ pack [0x7fc01a08095ff8034101260c183060c1830],
pack [0x7fffffffffdfffffffffff1e3c78f1e3c78],
pack [0x6ee4beca5b4efc93484906eddbb7c5898b1],
pack [0x3be49a42485bbedfdd6f6c5898b16eddbb7],
pack [0x3bffe5f7f6cefffcbefedffffffffffffff],
pack [0xbfe5f7f6c02ffcbefed9f3e7cf9f3e7cf],
pack [0x7fffdb7feddffffb6ffdb7af776e7af776e],
pack [0x4cffffffffd33ffffffffffffffffffffff],
pack [0x7fd27ea93b5ffa4fd5276efdffffefdffff],
pack [0x7ffff7ffffdffffefffff3e7cb973e7cb97],
pack [0x7fdb6dbdb7dffb6db7b6f972e7cf972e7cf],
pack [0x7fd765abffdffaecb57ff1b9c0ef1b9c0ef],
pack [0x7ffafffd371ff75fffa6ece37781ce37781],
pack [0x7fffffffffdffffffffffffffffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x291fbf77fffffffdcaccbe7fabf7eedeaecbf7ffffffffffffffffff],
pack [0x3cdffffffffffffca9a6632f9bffffca9a6632ffffffffffffffffff],
pack [0x344f1e23fffffffd2368d54689e3c452368d547fffffffffffffffff],
pack [0x232f1e23ffffffffd7ddfef465e3c47d7ddfef7fffffffffffffffff],
pack [0x200f1e23fffffffc0000000401e3c4400000007fffffffffffffffff]]; let ends := pivots (width 222) 31 baseCode; let startsPilot := (width 222) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 222 startsPilot (fun x => ([ pack [0x400800000000000000000],
pack [0x8cd2402120633a48042400000000000],
pack [0x8cd2402120000a48042400000000000],
pack [0x12402120633248042400000000000],
pack [0x8cd2402120633a48042400000000000],
pack [0x8cd2402120233248042400000000000],
pack [0x12402120400a48042400000000000],
pack [0x8cd2402120233248042400000000000],
pack [0x400800000000000000000],
pack [0x12402120400a48042400000000000],
pack [0x400800000000000000000],
pack [0x2000120400840002400000000000],
pack [0x10402000400a08040000000000000],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 222) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0xfff6fff6]; let hi := pack [0x6e006e]; Veto.mk 32 [(inflate 32 28 (lo) [ pack [0xfc6ff1b],
pack [0xf003c],
pack [0xfffffff],
pack [0xff93fe4]]),(inflate 32 28 (lo) [ pack [0xff1ffe7],
pack [0xfff3ffc],
pack [0x6c01b],
pack [0xff7ffdf]]),(inflate 32 8 (hi &&& lo) [ pack [0x0],
pack [0x0],
pack [0x33],
pack [0x33]]),(inflate 32 8 (hi &&& lo) [ pack [0x3f],
pack [0xff],
pack [0x0],
pack [0x33]])] (minus hi lo) [[0x1,0x3,0x0,0x0],[0x0,0x3,0x3,0x3],[0x0,0x0,0x3,0x0],[0x3,0x0,0x3,0x3],[0x3,0x3,0x3,0x0],[0x3,0x0,0x3,0x0],[0x0,0x0,0x3,0x3]] [50]) (Trim.mk 2 [[ pack [0x3],
pack [0x3],
pack [0x0],
pack [0x3],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x3]] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H13
namespace LaneCover.Pivot.Shores.H13
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [(0, 482)] (launchWindow 63 64) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H13

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 16911433728 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 16919330816 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [(0,482)] (launchWindow 63 64) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H13.gone occ
