import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
namespace LaneCover.Pivot.Shores.H31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x574e53ae553ae5397553ae53974],
pack [0x712449049c90491247490491247],
pack [0x7324c9249492499266492499266],
pack [0x4cdb36db636db66d9836db66d98]]; let ends := pivots (width 107) 15 baseCode; let startsPilot := (width 107) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 107 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 107) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x9d4267c000004112eafc7b]; let hi := pack [0x7021dc40418006993050384]; Veto.mk 91 [(inflate 91 35 (lo) [ pack [0x7ffffffff],
pack [0x7f5e1ffff],
pack [0x7f7e5ffff],
pack [0x0]]),(inflate 91 35 (lo) [ pack [0xa1c0000],
pack [0x29b5f4aa9],
pack [0xebe0016],
pack [0x0]]),(inflate 91 6 (hi &&& lo) [ pack [0x25],
pack [0x1a],
pack [0x3f],
pack [0x0]]),(inflate 91 6 (hi &&& lo) [ pack [0x1],
pack [0x3f],
pack [0x25],
pack [0x0]])] (minus hi lo) [[0x102,0x40488,0x3aaff2,0x0],[0x3fffff,0x0,0x0,0x0],[0x11a46,0x3ae4b3,0x51b4e,0x0],[0x3ae5b1,0x3bfff5,0x582,0x0],[0x41208,0x4130a,0x15285,0x0],[0x3fecfd,0x5094e,0x3ffdff,0x0],[0x3ee039,0x3bfa75,0x3ffe7d,0x0]] [55, 69, 71, 75, 93, 121, 126, 129, 138, 141, 146, 155, 156]) (Trim.mk 34 [[ pack [0x3ff6fdffe],
pack [0x69d2310],
pack [0x3fffffffe],
pack [0x3f922dcae],
pack [0x3f922dcae]],[ pack [0x3f9b2fcaf],
pack [0x60d0310],
pack [0x3ffffffff],
pack [0x3f922dcae],
pack [0x3f922dcae]]] (inflate 34 14 (pack [0x6dd2351]) [ pack [0x3ffb],
pack [0x3fff],
pack [0x31da],
pack [0x3fff],
pack [0x3bff],
pack [0x3fff],
pack [0x0],
pack [0x3fff]]) [[],[]] [])),
(let baseCode := [ pack [0x68b2594e2c51a468b2ca7272a114a659772b296568b2594e2c51a468b2ca7272a10099652cad164b29c68b2594e208298220920b55a2ca8b3594e6934592ca71a2c965388298220920b4],
pack [0x666834a49aaac2b331a52124fb6e62f30a1e6009e66834a49aaac2b331a52124f75553cc013ccd06949666834a4badbab72dc76e7299a266834a4cdb3341a52599a0d292dbab72dc76e6],
pack [0x622110840820882220842424ac346ed42a7a0249622110840820882220842424a4199340492c4422108622110842c9399264924b718886221108469311088421888442109399264924b4],
pack [0x5ddeef7b77df77ddc77bdbdb304b911855838db65ddeef7b77df77ddc77bdbdb38666c71b6cbbbddef65ddeef7b30e266d9b6db04e7779ddeef7b092eef77bd9777bbdece266d9b6db04]]; let ends := pivots (width 591) 15 baseCode; let startsPilot := (width 591) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 591 startsPilot (fun x => ([ pack [0x16225],
pack [0x76665],
pack [0x32061],
pack [0x76665],
pack [0x60440],
pack [0x44604],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 591) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x3feb3e8178823fcfbfffffffffff9dffa00fa0d9e7ffffffffffbef097d613f95b7f7bb8e7678c671beecaf]; let hi := pack [0xf02228178823030200800040080105c200fa0d8181004000201b4601684035d5a7f5bb06f4684460aeed2f]; Veto.mk 346 [(inflate 346 244 (lo) [ pack [0x2801e00203103e0000002202c801018cc9000000020173f0f44000813de],
pack [0xffffe0000000000000001ccc90010180048080000098008800],
pack [0x2801e00203103e0008042e3ff80107bfff200000020203440c942d92615],
pack [0xc3d7001ffdf00001bff7fbd1c007fef80000dfe1662d94040203025264020]]),(inflate 346 244 (lo) [ pack [0x105000028108000d15a89014000280840006a20000000024000100000014],
pack [0x81d500142d51800ed15aa9914006acaf7bbe6aa0640d14066002104044036],
pack [0x107000028b08000d17bd941c0002a58c441ef60020080036001101020016],
pack [0x3c28ffe0020000000000042e3ff801000000001e99d26bf89dfcedad9bdc9]]),(inflate 346 105 (hi &&& lo) [ pack [0x161605a3045fddfb96dcdfe7e6a],
pack [0x9e9fa5cfba0220469232018195],
pack [0x1ffffffffffffffffffffffffff],
pack [0x0]]),(inflate 346 105 (hi &&& lo) [ pack [0x8893018c300000000000000000],
pack [0x19f9fa7cffa926a50167a0dd0a1],
pack [0x1e9f3038c74f9ceb805482c7060],
pack [0x6c000000116]])] (minus hi lo) [[0x2,0x7d,0x5,0x0],[0x7a,0x7,0x0,0x0],[0x5,0x0,0x7a,0x0],[0x5,0x5,0x5,0x0],[0x7a,0x78,0x3,0x0],[0x5,0x0,0x5,0x7a],[0x7a,0x2,0x7a,0x5]] [5, 91, 155]) (Trim.mk 95 [[ pack [0x7fffff7ffffdffffffffffff],
pack [0x0],
pack [0x7fbbb67f7b69ffffffffffff],
pack [0x7fffff7ffffdffffffffffff],
pack [0x7fbbb67f7b69ffffffffffff]],[ pack [0x7fffffffffffffffffffffff],
pack [0x0],
pack [0x7fbbb6ff7b6bffffffffffff],
pack [0x7fffffffffffffffffffffff],
pack [0x7fbbb6ff7b6bffffffffffff]]] (inflate 95 10 (pack [0x4449008494000000000000]) [ pack [0x3ff],
pack [0x3ff],
pack [0x3ff],
pack [0x3ff],
pack [0x3ff],
pack [0x3ff],
pack [0x3ff],
pack [0x3ff],
pack [0x3ff]]) [[],[]] [])),
(let baseCode := [ pack [0x18a2ca42039665259aaab395d72bbc95d72bbc9351584aeb95de4aeb95de4906a5d7175caef2646a1a8ac32350d4561248424caa9cb5a8cc5165352eb8bae57793abe5f3b32350d45613abe5f3b3abe5f3b24eaf97cecc8d43515869c7292424c6930c72d5464d4bae2eb95de5a0c69352eb8bae577931aaaa7272354d456191a86a2b1a66752eb8bae57796a90cca90d557539c624986aaa9c838c6a5d7175caef2d26a5d7175caef26aaa9c9c8d435158d335d394eb94],
pack [0x1fbbe6eeaacccc093388e933b5daf653b5daf657df7d69daed7b29daed7b2db673b58ed76bd96efb3efbeb77d9f7df5b6df6e789b599625fddf3739dac76bb5ecb77b3deeb77d9f7df5b77b3deeb77b3deeb6ddecf7baddf67df7d7feffdb77694dbe9566312ece76b1daed7b3b694db39dac76bb5eca5388d27377d9f7df5bbecfbefbb33339dac76bb5ecefde66fde9c4469354b6df4e2349eaa9673b58ed76bd9db673b58ed76bd94e2349cddf67df7dd99f7fdff7fe],
pack [0x120c8648320c4049120cc110804020108040201104104840201008402010092610804201008062208820831104410412495841999618264906433084021008040311088423110441041311088423110884224c4422108c4411041064924925a48492485861324c210084020100a484930840210080402120cc227110441041888220820a6670840210080402924cc9249066611652492483308b2ca61080420100805261080420100804833089c44110410533cc9324924],
pack [0x1c337970cdf371b6dc333edf7fbfdf9f7fbfdf9efbee4fbfdfefcfbfdfefc9c5ef7fbdfeff7e5ddf77df72eefbbefb924e60be665827d9ae19bcaf7bfdeff7fbf2eef77bd2eefbbefb92eef77bd2eef77bd24bbbddef4bbbeefbee5b6db12624e7138e609ecd4bdeff7bfdfefd38e712f7bfdeff7fbf39c333da2eefbbefb9777ddf7dd2222f7bfdeff7fbf4ed844ed8e1999ed86249c70ccf6c30c5ef7fbdfeff7e925ef7fbdfeff7e70ccf68bbbeefbee911336cdb6d8]]; let ends := pivots (width 1465) 15 baseCode; let startsPilot := (width 1465) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1465 startsPilot (fun x => ([ pack [0x1e023c800cfc7b18d3e1a6],
pack [0x1e263f898fff7b9dfffdb6],
pack [0x62419018d773b8cddadb2],
pack [0x1c2636890ecc6291265406],
pack [0x10240389838b00952e5c14],
pack [0x1802068002884011225004],
pack [0x22429088d33198cd9a9b2],
pack [0xe023f0983777b0cddbdb0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 1465) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0xf7fffffffffc8ffefe739df9cf7be6d9f8e7bbe73dfdfbf53daf7a6bbf5cd3cffffe8dfff7fff7e7fa9fd79fe78e5fb7f9e3dcf79ee7971fe7b9e9ecd7df2322e5fff1fbc60bf7fe36bbf7f779b6d1e26ff3fff1fbc78bd8ffae7460a8fdffe0fde3c5f79daef73bc388bffeab5]; let hi := pack [0x20004001114f26015c9815b2249e0c0ab86056d1b94052b4821b76441c020000245000016239a039099c5cc4993782318b098c59019c5a920cc5148200006f73163c00a05f826123df66122d1826ff3ff31e3c18ac0ff07d00081a0e380b1e0c5f61984bd3bc608bffe220]; Veto.mk 876 [(inflate 876 622 (lo) [ pack [0x3ffff0000dfffee18f431e437419e433c91c1bec8df086f800003effffff1d19f3718a159cc7194e328e628db24dc1fd7cc4ffc7f5feffff9ec0ffffe987fe73feffed0ff34ff3fb7effc6efff77],
pack [0x1000000001e401c801c8800100002c0e4021208590027f00000000080e40086408a420080000011902241b21002740b3cc17419074061230001a8007860761d024710b3c3f8191d21000088],
pack [0x89782001140000001002980110020a002180043404f00000014000060030e0035602b40e6a0cd400d540c20a000000000200041402805003fea061e0180000010800c000c04c1405e3fda00],
pack [0x3ffff6687dffeea18f431e435419e433c91c19e48db086b0d80ffeebffff1d18f1718a159487194e328e6289b24d4dfd08c4c31e81a6b8809ac0c0000181861300e2ed38e34c300326a200c00057]]),(inflate 876 622 (lo) [ pack [0x44030000002115e79fcf3fcdf873f0e7ee7e73ff3aff9b6000001144403e6e79f9e7ffa77b987f30ff39ffa7ff36202f73b3cc16e59403f653f27fbbe7e79ecf50012871cb3cfecd940793fffa8],
pack [0x35777cdfc0220001b9e372e3567f2efe5d0419248da086b18801c0037f7704189111bf1194817fe2ffc26fc9b24d66208804c030002000281c00e7ee4001801308401890204c00002000c0efda04],
pack [0x440322038572e200fc01ec05401ec03d80401e481e080b04000000844030500f1100e14148101c203820388324143488000030c800210a804003dee4000060008021180000030000202c02bda00],
pack [0x8088100068811de401c811ca980110022e3e61b720f794e040001948088e2e70e8e40ea6b788011003190324db28096773b3cc37eddef57e3ff0011be7e79ecf7bd26075cb3cffdddfd391025fb]]),(inflate 876 320 (hi &&& lo) [ pack [0x97bfbeccfefff72e9720cfe27bfa20fefeefd5c77ffffdbbd35fc215ef87fffdfbfffff9df72a12c],
pack [0x68404133010008d168df301d8405df0101102a38000002442ca03dea1078000200000006208d5ed3],
pack [0xfffffffffffffffffffffffffffffffffffffffd7ffffffffffffdffffffffffebffffffffffdfff],
pack [0x28000000000000200000000001400000000002000]]),(inflate 876 320 (hi &&& lo) [ pack [0x87c7734f6f608d168dc101d87c5d87e7e1f2a3c8000000028203dee4000001004000000018d5ed0],
pack [0x78404923010818f348d3711fa405970181100e30018002400501000011f866020000180600008002],
pack [0x9e4249e808099cf7c8f0519fa407b00080101e3077cc00a80357c001a18666000b89980140028000],
pack [0x3c3614f6f60000200c000003c0487e7e0f200e8000000428a03fee4000001014000000218d7ed1]])] (minus hi lo) [[0x0,0x7f7,0x281,0x0],[0x57e,0x281,0x0,0x0],[0x281,0x8,0x576,0x0],[0x9,0x9,0x1,0x280],[0x576,0x576,0x209,0x0],[0x7ff,0x0,0x289,0x576],[0x7ff,0x0,0x576,0x289]] [5, 93, 155]) (let marked := pack [0x80000000000000880000000040000177000000400000001b440000000002]; Trim.mk 243 [[ pack [0x37fffffffffffff75ffffffffbffffe88ffffffbfffffffe4bbfffffffffd],
pack [0x4000000000000000200000000000000000000000000000000000000000000],
pack [0x3fffffffffffffffdffffffffffffffbbfffffffffffffffdbfffffffffff],
pack [0x7ffffffffffffffffffffffffffffffbbfffffffffffffffdbfffffffffff],
pack [0x37fffffffffffff75ffffffffbffffe88ffffffbfffffffe4bbfffffffffd]],[ pack [0x3fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffff],
pack [0x4800000000000008a0000000040000177000000400000001b440000000002],
pack [0x37fffffffffffff75ffffffffbffffe88ffffffbfffffffe4bbfffffffffd],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x37fffffffffffff75ffffffffbffffe88ffffffbfffffffe4bbfffffffffd]]] (inflate 243 2 (pack [0x4000000000000000200000000000000000000000000000000000000000000]) [ pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3]]) [(inflate 243 19 (marked) [ pack [0x0],
pack [0x0],
pack [0x61e00],
pack [0x0]]),(inflate 243 19 (marked) [ pack [0x7ffff],
pack [0x0],
pack [0x7ffff],
pack [0x0]])] (inflate 243 19 (marked) [ pack [0x0],
pack [0x618f],
pack [0x0],
pack [0x7ffff],
pack [0x618f],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x79e70],
pack [0x79e70]]))),
(let baseCode := [ pack [0xd62858aa9552e95b156c563695589638d1638d2355ac54a955a1239656b5b158da2c71a46ab56ba56c55b158da556258e3458e348d56aa15542a5a0955a2c4b1468b14691a2d5555eb5552e52cba165796b68552552f5aaaa969555a5aa59650002c2858824aaa5a850aa951152a4491c4891c4912a752952348e2448e258953f785a5a5ae54892389123892254ead6b5aeb854a74a7537a8c44d6a4450a16942a56b5aeabaa5d70b8814955222c2c2d2eaaad594a5cba5757adad54bd6d6aacb2800169555a5aa54b0a162092a15115a8554a954de924574a75ad6b5c2a53d16258a3458a348d17ab0b4ba2c4b1468b14691a2f52d56258e3458e348d57f7a5,0xd2445b43025590245d2c76268b146b1a2d6ad56aad2c54b1d89a516358a3458a358d16b2b50aaa00056b5b158da2c71a46ab555554a91247122471244a958a162aaaa5aab4b152c76269458d628d1628d6345ac554a952aa5550002c48952eaaad5955542a54b412aaaa972aa9aa66aaad0c09a48a96848ab2048b54a9554000b1225d555ab2ad6c56368b1c691aad4280015aaaac51a468b55552aa],
pack [0xb7ebdfbaf75edad9536572b4edcaf2ba9b2ba9ea76afd7af75e776b4d5ad954ad3e575354ed53b6b654d95cad3b72bcaea6caea7a9dabab775ebde5bddeed5b5d6fb5d6d5bbd775db98cdecc0a6ef676b32e533e75edcc67a76f5ddbd68d34d8d56debdfb739ebd6dd7ba344a56e5795d4f95d4f53b75eb72acaea7caea6a9dbb6acbcbceedcaf2ba9f2ba9ea76eef7bdefbbd7a75a7d27e5d2db7f7f57af6f5ebd5bd6d8519cf379fb6e73df765e5ed6ce23b34fbd9914df6e4dbd7b726dee9a6d4ed6f5ddbd68d3b7af7edce7b44a56bdd1af749f8eef75a7def7bddebd3f76adaeb7daeb6addfbb5979eed5b5d6fb5d6d5bbf5ef36adaab7daab6ad9fb6bc,0xde6777d756f5f5f2db2572a4f9554f53354e9d3a6b256c95ca93b32bcaaa7caaa7a99aa6ad5bbb1aad5ad95cad3e5753d4ed5dddd5b95e5753e5753d4ed5faf7eeeebd69ac95b2572a4eccaf2aa9f2aa9ea66afdd7af5eebddd8d56d6ef4ece23b34f775ebd5bcb7bbbaf76aadeb67bbaf5d5bbceecf9ddebebe5bd3af776a76b5bbd9c47669eb6572b4f95d4f53b556d4ed56eeac71ac6ab7775eee],
pack [0x848d12230460c634a8d2a9590325495524955254986918304d0c22c518234aa56412aa4a930da318d2a34aa5640c9525549255495261a3c4468c10c91199aa6aab06aab2accb44d121846080482b4744c302311346090c223470911c10c10415624e8d121a188c1091a2306841192a4aa904aa92a4c1608c952554825549526153c1c1c1863254955209552549828c631861d184ba4b37b0c4e4864919a347068c243108150d1c7a321b4310404e8e8f888330104c1210c54486c9182436488a28bb5670911c10d1a3a34486862c6a490d11a304dec3844384b18c630e8c25ccd535558355595664a3a38399aa6aab06aab2acc960ccd53555835559566553c1,0xa0999211324d02a1c892a94904a292a4434891a21892a24aa524089525149251495221a0c18222ac498234aa56412aa4a930d1113464a92aa412aa4a930d23448888c108624a892a9490225494524945254886911830608c1115624ab1268883301044468c1a2192222306dd769dbb226844c94133043089a054391a30445dab2ac49106602088d2a95904aa92a4c368bb5660889aaac2b324446088],
pack [0xc70e1c23c478bdeff7bfdfefdeffbfeffbfeffbfef4e1e3c4903db061e3eff7fbf7fdff7fde9c2f7bfdeff7fbf7bfeffbfeffbfeffbd2304470f103511777ddf7dddf7ddf7724491427b78b1b7b3838504fdcedb878a13da383cd10f18f1c71fbb870e1425e68f18e1c23c7f79f7fdff7fdff7fdff7a78fbfeffbfeffbfeffbca4f0f0f08beffbfeffbfeffbfef4842108a2e1e6dc6d24d03b1ac3b661c383c70f36118a2aee041c1424bcdfbb8707060b0ccfef6f142f364509351e2849a88c30ed983cd10f18e1c1c3850979b07d718e11c3c493407b45e6d08421170f36bbbeefbeeefbeefbb921c1e1777ddf7dddf7ddf77278bbbeefbeeefbeefbb8a4f0,0xb8eeea0ecd49455c2fffdfffdffffdfffa70e1c3f7ffdfff7fff7ffeffffeffffefffd38f1e223f771e3eff7fbf7fdff7fde911127dff7fdff7fdff7fde9c3870888f18fdfff7ffdfffdfffbffffbffffbfff4e11e3c788f111fbb8fddc70b0ccfef44470f1c206a2223c5b6db36cc22483b3571ddf40f6928ab851c3c4476cc3f7716199fde8fbfdfefdff7fdff7a70ed987888f7df77ddc4447888]]; let ends := pivots (width 3296) 15 baseCode; let startsPilot := (width 3296) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3296 startsPilot (fun x => ([ pack [0x16cbce5cb2fef5eca7610e3eba51f19f71fff7eb8fe8ffbe77f0fbceaff55],
pack [0x1cefef7fbfffffefdff7dfffbfd7fdffffffffebdbbf2c7ffffffffffdd75],
pack [0x1eeda70f9f635eeff331d7c79fd4bce5ec3e1cebd1be2f80e7be1c1bf8d75],
pack [0x120e6873ae9cb9692cc75a7eb8c3611a5347eb2b9e73d7ff3847a3f48fb75],
pack [0xa2429732d89bf237cd6dbe925877d74dff0ed89de77fbfbbc4ffdff57335],
pack [0x120248732e98010124c6083eb800011251e16b898e41f83f3041f0e687215],
pack [0xce5a70c11674ecedb31d58107569cedae081040519c0040cfb8060178c40],
pack [0xcebcf2c9177e7cedbb6ddd10797ddefaedff76245ccd3fbcfbf6ffd72620],
pack [0x8c9865c31634282933085a923848c00800602005b8704004006002035c40],
pack [0x40000000000000]][x]?).getD 0) (groupPaths 7 (width 3296) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x1280010060000000000180580000001ec1c030004c00300c000000000000003873060180128260000a0056080000600000000017dfffe8837f8001801509800a0200300000000015000000000000c0003d8398060b006000c000000000000003b980094300600030000000000410030000000000000801580002240600000000004eb0dfbee225ea22827427007f6147b741f3affa0bb91500c1085000000002800016000000816a0a021c0410c00000000041c40680982e79aa0c600e79d8a030484fffb7ff3283dee4276ac37e85a8a0b51f6b83803fb0a34f9d7faa0b914279b2204c1c41a026083086000000001b5010310a0000000050000580000040a0,0x1effff241bfc000c03000000000410020101800000000000180000]; let hi := pack [0xec6b0aa380460063f6dc4104118000e0021f80ccb3780c600078c6600060314380083e4fec69061afdfda830ff7b93b7000036bc00000fb4005fd64fe294187df5a1c0118018fae29c2fe0c0007d27fcc004007834c19b0603c60c000c6003140005af2ce198d18b0000018f582a18110000460062b0fea0ff6c83012000301fbfb10020401dd295dc058bd0e7809e80489008000074404a9b0804210810001d1b198a008088fe84747ce29165251450089fbe39d9716451b67db30e3000270c4db7a0000000cd7c001bd29400817a57014ae0942073c04f40a040005534040db67cd8b3e3be5c59924a2910044527e423c8820420008103a3a2628040447f47,0x7da002fe8318b0000018e9a74d600c004232000018a70ebf]; let ij := (mergePlanes (inflate 2261 526 (minus lo hi) [ pack [0xe667c00000000000000000007333e000000000000000000000007c0001ff8601c0070c00000203f3ffa0670e7fc0000007c0000000700ffc37000c00fbfe7020000],
pack [0x319983fffffffffffffffffff8ccc1fffffffffffffffffffffff83fffe0079fe3ff8e3fffffdfc0c005f98f1803ffffff83fffffff8ff003c8fff3ff04018fdffff],
pack [0x100000000000000000000000000000000000000000000000000000000000000],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff],
pack [0x318182ca30d6ce63c1bffb67f80cc145f59dcc7e0dfc999d60c0000026c0070a20200011000803c04000088d100040000400030000b85400380080110000089c8000],
pack [0x319982ea32c9d7bdf9ddfcebf8ccc155ebbaf7bf3eec1bace000180000000000828b01a060001c008001f10200032ebb9980000000000200000a2c42000010600600],
pack [0x318182cafde0e621c79df873f80cc145e1d8c43e0cec198c642280000100009500000046000000000000000000000000000170000000000000000000000000000000],
pack [0xe667d15001608420022030407333eaa14050840011080111bd567e0feffff6a7d74fe199fffe3ff7ffe0efdfffcd144667e0f55dfbf55fffbf5d21dbfffef9ff9ff]]) (inflate 2261 791 (minus hi lo) (lookup2 791 3 362 28 [ pack [0x3],
pack [0x7],
pack [0x2],
pack [0x0],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x7]] [ pack [0xda4e826],
pack [0x244f10a],
pack [0x9b6c5b4],
pack [0x0],
pack [0xa3868b],
pack [0x48709d5],
pack [0xcc70000],
pack [0x38ff7e]] [ pack [0x71e1f9a01266cfffe777dffff73807007981e06309dcff305dfffb18f8f0f84bbfdfbffcbf0ffe0706c0ccc3031ecf348b1e1e0aff99ff89783e247ffffbfc31fffffffc17fabff7c07380effffbcfffe0d1224ffffbff801fdfa1c35d5ffe91ffffff],
pack [0x71e1f9a01c1809ffff9a61fffff807f87ff9e0630fe1ff31ddfffff8f8f1f87c3fe4c3ffcffffe0706fcfcff0312cf34d0a01e3affffff8d789e34ffcffbffffc741b488e98544c2018002eff3fbfeb9e251a34fff3fff810008a60ea2a4e5ffc78362]] [ pack [0x24241800060490000e0fffff7cc0dbbfd47797fd1807f91ffeadbbffa400c811d2c1e486a20fbf890180455f7b],
pack [0x38f3f180052041600ec38360003716341c1fe000067e24f981e69a40024fc3d51d6c55fffdc0840693eaff75b7f],
pack [0x3930060060400c0cf00c8080fffff4041c19df7f0679a00041effe03f5bc3801000005ffea1b80e76f100051a08],
pack [0x100085001060021300600000018001400000d000580600100003fdbcc42a1b7f0e4ffc2480f96f25088e1d7],
pack [0x3c00000020410300000060080000000000200001801b060001240000000801404040000200000000100321404]]))); let yx := (inflate 2261 791 (minus hi lo) (lookup2 791 7 91 5 [ pack [0x47],
pack [0x38],
pack [0x7f],
pack [0x0],
pack [0x20],
pack [0x5c],
pack [0x42],
pack [0x2c]] [ pack [0x14],
pack [0xb],
pack [0x13],
pack [0xc],
pack [0x19],
pack [0x1],
pack [0x1],
pack [0x1e]] [ pack [0x1179cfa0191100301c8000200ec0009e061e601f072000f1d91efbf04ffe18140003001973fefff8380c000f1decc93483007e38807620fb01406f3ffe13fffe05ee0403ebd57802018005427fd3c1cfff400000fff92f3fff5b0641b7bb0a7e18dc95],
pack [0x3161f9a00008c1ffe01267fffaf807187879e0630000e030581ffb7858b0f80001c4cffc0f3ffe0706ccc0ff0102cf3400261e080f77ff010140007fc85b565fe3bea220042004e3006005ee73fa094e05400002ff232f82808ca1800804d07fe1fd48],
pack [0x71600180120ec8c00b843e0009c0001861f9e00002fc0001d80003e0f8b0001f80187c61c0bc000000cc0cff03100030883e1838006e00010160000037e3564e22be02209e7ff82101e0050d8c01c77e05c0000f00d82f0280840781fff8106e217c08]] [ pack [0xe00000701fffcf8f9ff],
pack [0x1000e0400070e0003070600],
pack [0x20000020000000000000000]])); Veto.mk 2261 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0xf7a6f8,0x4103,0x420630],[0xffffff,0x4a5e33,0x1803,0x0],[0x210,0x85907,0xb7a0c8,0x84630],[0x84734,0x104,0x84000,0x421803],[0xf7b8cb,0xb5a0c8,0x604,0x4a5803],[0x420734,0xb5b8cb,0x4a0734,0xb5b8cb],[0xbde4e8,0x1907,0xf5b8cb,0x84734]] [7, 58, 59, 67, 93, 99, 155]) (let caps := (lookup2 920 3 164 8 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x51],
pack [0x45],
pack [0x16],
pack [0x5f],
pack [0x0],
pack [0x36],
pack [0xe2],
pack [0x14],
pack [0xf6],
pack [0x0]] [ pack [0xfffe00020055fff0000001003b4dfe00801fffa096035dbfffa00011810256ea71bb77f044ffea71ff00200537fc815a6bbbfff812040030256fb7fe0400005ffe010000000f6fff890919fbf5a0f63ffe8505023ff807a015ff004043f6e2ad27ff8b08dfb7fc10b002fff6948001ffc500e2],
pack [0xbc0052b340d8000312488d8040000012c03801a09610020000f2da15a14208008020010044ebc0800024b008010081400040000e96865a342086c00056815880000980c923140c00891918fbf205fdd20085050a3ff807a014c091494300900127ff241fbc042252b4028406948005ffc500e2]] [ pack [0x68001d81b41eb0006db1003fee0006f610000ff8e],
pack [0x9b301db04d1e89c0020960200e1818011c180800e],
pack [0x88000000440000000416804000600042e02010001]]); let marked := pack [0x80000000050000000000000000000000018000000000000000000000000000000200100000080000000000001000000000000000000000000008000000000000000000000040c00000000020000e412000000002000000014c000000000000024000008980420000002840000000100000002]; Trim.mk 920 [caps.take 5,caps.drop 5] (inflate 920 516 (pack [0x8401fffdffaa000ffffffeffc4b201ff7fe0005f69fca24000fffffefffda9158e44880fbb08558e00ffdffac8037ea59444000fffffffdfda904801fbffffa001fefffffff0900076f6e6040a5f19c0017afafdd007ff5fea00ffbfbc091d52d80074f7244803ef4ffd00096b7ffe803afffd]) [ pack [0xfffbfbff77fbfff9fffeffdfff7fffffffffbfd2efffb5ffffffffbdfffff7efcd7fffde53fffdfaf2affff59e3ffffffffffffffffe33d9abffea7ff4907fa00],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffbfff],
pack [0xfffffffffffffffffdfffffff7f9ffffddfbfeffeffffffffffbff9dfedffffdff7fffffffffffffffffffdffa3fff19fffff7fffefffffe4ffffeffeff0ffffe],
pack [0xfffffffffffffffffffeff587c3fffffffffffbffddbfffeff5feb7efffffffffffffffffffffffffff9c66fdffffffef41f1bffffffff7fffffffdfffff0c78f],
pack [0xff79ff5b7fefbcff5ffffffffffbf7fdffcffaffbfffeffeffdffffffffdfffffffffdfffedfcffffffff7fde1e9cf1c4f18f7ef7e5ffd1e5ffffffffffffffff],
pack [0x6ff9f9df77ebfcf9d1bef9d9fc53f7fdbfcf9802bddd857ef9c3ef68fdfcf7efcc3bfcfe76dfcdfbf3a9c7f591a9fff6ff1fefefff5e111d2bffef3fd4ff7ff8f],
pack [0xf18e8ea48814470eae410eafd7fe1802c470e7fd5fff7a810ebdffff0607181473cc4763ad2072051d5f7dda7e7f7ddbfff7fdbbf7e7eee6d5bbbffb6ffdfbfff],
pack [0xfdefeff7ffffffffffffffffffee1edbf77efff7f6b7effffffeb6f737b79edf7fdf77fbfffffffffffffffffffffff7ffffefffffffffffffffffbfdffffffff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedcabf1fffffed5d7fffffffffff],
pack [0x96b737ffbb7ddbb7fff7b7f7abfeab6f59bb7ffffb6effb7b7ff5dff5adbab79bff59badffedbedf6ff6bbbfffd6b2efbbeffd3395bffffffd2a3de4bb6ff7dff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 920 38 (marked) [ pack [0x2040000000],
pack [0x21e94c696c],
pack [0x3e40000000],
pack [0x738393]]),(inflate 920 38 (marked) [ pack [0x1e16801400],
pack [0x21e97febff],
pack [0x3fffffffff],
pack [0x0]])] (inflate 920 38 (marked) [ pack [0x101042000],
pack [0x109801c00],
pack [0x0],
pack [0x1e16801400],
pack [0x8801c48],
pack [0x0],
pack [0x0],
pack [0x1097febff],
pack [0x20e04c010c],
pack [0x3ef673e3f3],
pack [0x3ef63bc2b7]]))),
(let baseCode := [ pack [0x2285ed5091a5a224a6d80020198926c02069a224a6d42471831b08063b0081dd39164a911f6a44243b6a5160650bb522121db3097c63123b0b74e444a911ed2e6a2b0ac4da312da2d85b31942307d9667d16258a3458a348d17d927008e30411daa8e3284951861f4e4a6772abe28d23450c5146888bf691090f79458f5d394eb954eb94e5d7f7295a71cbf79458f6a1234e4a6778c3142183f8c1428a100a1f182851420143d628d2345fd5d628d2345fcaaa6a99be8b12c51a2c51a468be931f18046edcab6f599fccd435558355585667f9042c1041eea56f28b1e6a2b0ac4f8200e3088dd3153dd8dae6b17eb14691a2ff6df92092248fe3208190c104b,0x15060845d39619dcaaf8e24895071471222a7dc10685e32102a0c108ba471244a9f9e91c4912a7ac51a468be54892389123892254f4d1f8c0236b0e97255485263c100718446e94c6fa33d949c97b32a8eb9897c64a92aa412aa4a931fc100c40047745691c4912a7f3f104100447e304480948217c64023b8b92aa42931649076485f18308ee4b696cc2a06302f696e84c1a84e6533952248e2448e248953d8f041d85d8040ed4a2c0ca176a44243b742633509ed4884876d85b0bbae5ce41ab82f7773b97790b5dc2bd344494eeb973906ae0bb494110dce5b26760103711478c8870c112d1f3935edc451e3221c3044b47cd0d1a7295892e304508a0ad214,0x9114779458edf6363dd8bf2ccfbb9c86b85f39696958725a1edb6131f5a9b46d1ac349b43dbc8b0ef9b1b8bdb3213078d284236a123cea7321354c30eea388aa89f39696958725a1edb6131ec98c7cd46dc60c3d8040dc10685dd160d45d2d030229b488487bc96de4b6e228f6176176e25a93da2ed4246b12db488487b522121de72233cf4e8da7051b239171a0a14508050edc451e3221c3044b47cc6bdb0081b88a3c64438608968f9ca2cd2b125b542469688929b6000807182284505690a01142f3124dc451e3221c3044b601034d112536b0e97553b4e3954e396e557f561335159f6b0e970c184768d11580c8d049ee228e9cb0cef1825030c0bf1908,0xf9a8db8c187d91a31d3ae539756106c5b4b71147696cb6173a69a3d828cd2d030229b7b1676cbb25ec1b5cdb4b6db098f9cb4b4ac392d0fed46b571d70defe763be377b167a72ccf9d6e6cafab965f9d6e6cafab965f74e3ae553ae53975bc95ae39779163be6c6e3e9c9336cc84c1d39266d990983d574e5d38eb94ba729d72a9d729cbadb1346923452b4b1589a2c51a468bba8e22aa278dcb99e9b1b0e5c73dbdd9d8d87b7617818658cf9a8db8c187e72d2d2b0e4b43f39696958725a1edb6131f351b71830f68040e714668bb0090379161dd39112a4476db098f9a8db8c187b7bcef9da563968fb72c6c7b69774e3ae553ae53975bc95ae39779161e36,0xaa995965dbf999ac8bbe62781a4a94bce2a74a245f3b292b48b2ca2f9d9495a459651774e1a979c54e9448bdfcec77c6ef62cf0c06921eef9f3b0ebe1b8672ccb748d072c73f39652ca4ad2164b285daa9c1945e6912a9d1412176d9e5bb0081959109096d22121ee84c1a84ed22121f6468c760a332b221212db16cbb71da76aec20d85b5091b0b6169a6931b402073515123d80481c3b0090368040e3712c34ea52f5d56ac86356aaa6f536dda5b8645290f7dcbbc8b7715c333cb46e4aa995965f9cb296525690b25942ed54e0ca2f348954e8a090bbd9f3ed8b77f3b1df1bb4bbd8b3fbebc761f5786bbbb8db4bb1edb3cf77f3b1df1bb319423076db098,0x651768bba70d4bd6b4d135691534d176cd42139445e7652569165945dd386a5d94679c54e9448bba1306a1374e1a979c54e9448bb6cf3ddfcec77c6ecc2a06302dd386a5e7153a5122ef67cfb62ddfcec77c6ef62cfefaf1d87d5e1aeeee36d2ec7bc96de4b71a42054182116da61d13b45dc451ee228ee08342ed820d0b6c2ec2f9c88cf3e79095a746d1e8dba5da2f695ba6ea2dd386a5e7652569165945fb8aa5d4b74577b167ba71d72a9d729cbade4ad71cbbc8b1db725b2f4e499b664260e9c9336cc84c1eaba72e9c75ca5d394eb954eb94e5d6d89a3491a295a58ac4d1628d2345d39667ceb73657d5cb2fceb73657d5cb2f66a109ca22e333cb46e4,0xc3b0090368040e3d66552b4cfcf5b42a1a435d5568da6d2ee9c75caa75ca72eb792b5c72ef22c3c6d2228edfd3be72b496ca5ed592d2edac3a5b79ac97e64fca67696f22c3ddce435c2ef22c3b6e4b64f6cc84c1e34a108da848f3ab1c8595618f9d9495a459],
pack [0x368ecf80489bd33b2bcf53a6b5f5cbfa32aef33b2bfb72ee736359a6d7e75ddf7fdfedfbfbfc6566d73db5df4eddbe32b36b9efbdfadfbb7e6fdff7edfbfbf9bf24126491d6bbef3bf37efbfe6fdffb7f7f76adaeb7daeb6addffbef4ddce49d776faf7fddf77ff7f7b7f7f24ceabadab779d55d6ecef7ddf9bdfdde5efcc912492724924499eafbddeffef7dde5efdb9777b7f7ff6ebde6def739b66ef34dbbe736cdde69b77f6aadeb67fddf6aadeb67fdaab7ad9ffbb56d75bed75b56efe9bbe7275fbbede25cecde2489209392092248f144a4a4712b999fbbcbdf24126491d2b1ace4ebf3693973defc27cefb556f5b3fb34bcaaa7a99b4e4d9b3c526e6,0x9daeda7ddeff5fc933aaea7a9daf5d753bbb5f5bafbdce69d3b5db4fbe5753d4edfbf95d4f53b7ac71ac6abedcaf2ba9f2ba9ea76f6d7f39aafcfaef78248320ca958d67275fbadec6edaf32c9a6e75bdc33b35d30441241c124110658a252523895cd9f95d4f53b7b5b58a358d174e6d1aacd36ae9c9aaeeafc1241906556bb7ddd7eb5badfaefddf9def57776fddfbbdebfbef6dfbb72bcaea7caea7a9dbfbf6d7f37f6e5dfb6bbe9dbb7c6566d73ddef77f7df8cacdae7f57e2f64b17b2512eb6ca592e5ec9a2976dde67657d92c5ec944bade20934af980294ddb977d195739a124d34ad5e6b37bf4655ce684934d2b5799561a73a5dcace6d19a3a39935,0xc9473dde5eeb552d3956df6fef66d74c6eedefcdce74fbf3b7b2b36be70da669d3a74da769ea4ad7b569b6df6ad36db38c66d7d19571a75ad66cdbeb7bf7fcefefdefcdce74fbf3b7b2b36bfdbfeffb7cacf7b6f3aeef5bafbdf59f4d75d698b56abecacdafebdcf5ee7bf7ffddfddfdf75efbf3bfb72efa7b9eefcdefe3bf37b9bdbbbffffffdb74ddb77bb670db3779a6ddcf4655ce684934d2b57996f7e75dde8cab9cd09269a56af35c4cdb3b95e01226f4cecaf3d4e9ad67368cd1d1cc9a9b4767eb97f56f7ce694976d3bd1957799d95fcfaef7c4932412724126491eadf5b7df7d7cfaef75add6fd9f757d6f9f7ddfab7bef7faffe5ba7abaddae734e,0xff6f959ef6df5db77c124190654527b7eefd5bdfddfafd5f7fedaff36bfd698b56ab3d5bdfcafe77d9ba2bf2efd959b5ef7e6e73a7df9dbdb7f3bb38aded9bdd75bfbd5bdfbdfafe74ebdadd9f7dee74ebdadd9f7def1241049c9049124716596bedbcc939eb3a6baef6ebfdab4db6dedd7fb569b6db31244492412789264824a4824c923895a64eaa7636d954ad3e575354edefdff3bfbf7b5ecbcee97daf75ed6b5556b4f2d5bbbbeefefff6f959ef6dbdf9b9ce9f7e76defcdce74fbf3b7b2b36bfedf2b3dedbc3aeefd5d6fbbede977d6bdef7fdfb7efefd959b5ff6f959ef6dad2adef731d3dcebe29a6b53c5f1241049c9049124716596bedbd495ace0,0x9bcbcf3cd6b1716a5b6c5ebddf5ef7bfab925bf3cdef8f8e65bfe3e6f7c7c732dff1f3d24be77f5724b7e79b37baeb7f7ab7bf5914cabd96cdee9c5bbdad56659e649956759deff1be3e399377f8ecf62493b2dfd95e24936f9b3591557edcbb9d11aba9fb2b36bfbbdebfbefb2b36bfd76ddfcdaff3a2357539edfaf92093248e8a4f37edcbbe6fcdffb69bbe372efedf7377f3addddfede977c3aeefe75beb5eedee711d9a5d5948e65ecf595157acd1a55ec972f65aa5f6d6975a63b28bcb4f34ef7f8df1f1cc9bbfc767b1249d96fecaf1249b7cd9e75def86e6cdeebadfdeefeadefcea7b5d6dcf7dd366ebeaffff86bba6cdeebadfdefbfe6fdfd959b5,0xf1f3dafe925f3b9c349d274cb5b49f279f7757bdddbdf1f1ccb7fc7cf492f9dfb7f7f5724b7e79eef7afefbd24be77f5724b7e79e1aee9b37baeb7f79def57776f492f9dfd5c92df9e79d77be1b9b37baeb7f7ab7bf3a9ed75b73df74d9bafabfffebdcf5ee670d3a76bb69f4f6f5f7be77f7efffab7bfadd7def8b75f7a7bbfbbef7cefffefb4f5fffef7fbde97f6bedf551fa6bf492f9dbdf1f1ccb7fc7cf6aed6e5aa3dbd5bdf8920824e482489238b2cb5f6de649cf1d959e77be5fe5d2b5d6f7cbfcba56bad889262482093c4912412724124491c4a93a655335964ae549f2aa9ea66defd7f3a75ed6ecfbef73a75ed6ecfbef7cfbbabdeeede975a73b2,0xdfe75bbbc6e5dfef7fdf3beff5997299b695564d5ab9f8be248209392092248e2cb2d7db7a92b59c1928e6b58b7bd8e657e3cf834ace4f3ebbdad16a56c5d7dbf7d5fad7bdb17b2a97b7a92b5e5d2b5d7cba56bace24be6f12e6c69ad659335f56f7c7c732df],
pack [0xdb11c662144c24cc0434490d8c828022a59b04cc0423e5db85ad535b4e82144449352f6737536d4dcef18c441dc399b6a6e7789681d0a7098c1124d4f67376306fbef9beeb3153470460894a4d934d4c4dccd535558355595664f77bb6b70b688c195494974cc92d3809203db311556559932aaab1332b1b5373b124b1b3b6edbed8dbedbb6e1c248692092b124b1b1f2ed809203155564da9abc2d9b326b6c7785b3664d6d8ecd55615993b6cd55615993b75da76ece66a9aaac1aaacab3276d6785a22249ab7b39bbddf77df7c7df7ddf75f3b4b5b8ed62642249636fbef9beeb50e570b0445b2d6c4a526d93566aab0acc9eef7b75da76edf0b6edd9adb5d,0x260d6c8ce02400f6cc455495260caaaa44cc2c490d8cf0b264c1ad91992aa429307164aa90a4c19aaac2b326325495520955254983b633c2c11020a136df6cdb71a05238482221086d831c149495812086a8892cedbb6fb636fb6edb8f95848d456310424aa90a4c1e37355585665f0b66cc9adb1de16c11881b6fb66db8c4105108070120062c118204821511231822108360c650218c9525548255495260f1bb63460454b32318883b87336d4dcef108416c18a6da9b9de4408810408100c501820a050204038a80e0e09980841020403140609a486c648092003152cd152cdc2c621ad867348d60a454b370b1886b619cd218452d68ca8670b626c4c4a072,0x22a89124b1b018c462618e989b042119418602525291c4947236a6e778d6c9b2648eb6c8e78114222223618c4446c31c65494d152cda118444ca3086226929d99b602525291c4947236a6e77a719d83eda9ca8e410a24490d8cc4441b0cf9bd5321c8da9b9d9a83cd41e2a59b10310304a6996c4063e5da6d078da9b9d9b6a6e77c04c01cbd79bebb637edf6f8d6cd9935b63bc54b370b1886b619cd02c14821448a966e16310d6c339a06889b6150c9885130933010d124363385b13626250396d88e30500454b370b1886b619152cd8266021020a13336edb6d8db6dbb661c040210010b020a138090030442a104a4410862a59b012006229490a944978593,0xb07db53951c855110b6fb66db8d052208c1152cd182011032eb6c686c6479bd5321cf152cd1818e08370a846c11b5373b01292948e24a3983ec62272a384108465061152cdc04807423088994610c7423088994610c6cdbedb636db6ed98c10210021022848888d867012011111b0c60240222236188ecdbb36fb6d866ddb6db5b6db76cc64ac9921498c434aa56412aa4a93089a4a7666da12624922366930c6602626311c49871e6b5319b07db53951cc04a4a5238928e602525291c4947236a6e760fb6a72a39310a241554d990ab2cd02284449353d9cdd1b5373b07db53951cc04807014a4625199a48d8cf102cdbedb636db6ed98c1021002102284719,0x9884c10c602222301848861c4a2611982a9218a0c60212128184846301090940c242311243633055243141882108ca0c22a59b8265010c142842395070c04812048182480c0e024248484a0709211c46648771cc1b566487150718264218a966d35dd105236a6e762108360c636a6e761544421b191a6bba20a7882017df7cdf75b1b4608f9768c1183aeb6d69aa59a0fbe6ee810944a90ab2cd310a2482508a5a646441980830100cd10401826021d16260a608102018a03068092090809884c10c701212424250384908e233243b8e60dab32438a838811426601e0842328308c18a966e99118449a2108f0400881e3662289e084232830894a4d9351b5373,0x42311818921b19e35926499032d9231e0412168c4cc042425030908c4490d8cf40c3055243141888420d83112436330552431418988a2782108ca0c20482151124490d8cc15490c506204509980782108ca0c22a59ba6446112688423c10022078d9a83cd41f8d64c9835b233c041411800c54b362a59a2486c666921b19e2062070110072e5d913ebcdf379b880c6041b05022604490d8cc042425030908c60aa10818a0c1152cd66db6db1b6db36cc600000000800004040482380800808090430100101012084666dd9b6db6c336cdb6dadb6d9b6632524c80a44601255292094525488602403a118444ca30863a118444ca3086302090b46266809209080,0xa9021289354b348bb4e676d9a618118882310623060820059b6db6c6db6cdb3180000000200000e320110301001c01281084466102423c08284c0230108843a043102045088010088082000008080904301012087184242410a26040601028040301090940c2],
pack [0x6dfc326d832f3777c73c36c062c571214043c777c7200003c6d6a06da08d832c36ca40188833128020d073bb803849894010686902e158108010db28018882003df7ddf77240a440040086b5806896f330bbbeefbeeefbeefbb94801db078db0c476fb6b083b34d25e36c31ffbdbefbbeee07df7ddddcd04a00810d80c1f7fdff7fdff7fdff7b6db186db6cd0d80c100001e36c3123aeb80744de36eddc0db703c6ddbb81b6e07befbbeee5407befbbeee56db6cdb315ddf77df777df77ddcbb60bc6c321b65000c440bbbeefbeeefbeefbb8a6d8c36db6219021b0183df7ddf77261b678dc6424020435ac80688bdf7ddf77290016db6cdb3078db366036d80,0xfbc1b7e278db8c7fef6fbfeffbc1f7dff777b436c06278dfbf7836fc4ffdff7fdeac3ff7fdff7af7df77ddcbeffbfeffbfeffbfef5db85e37191dc1c9ffbfeffbd38fbbc7e321ef70078c46b03488edf68476697dff7fdff7fdff7fde53ee73befb90f03ff7fdff7a981efbeefbb878dbb77036dc0f1b718840ffdff7fde986d90f60bc6dc621010023b7d88ecd50021ef701e33bf9cfbfeffbfeffbfeffbd4c1db8400c280860e777007093128020d0f7ba03c666250041a4208418bf7efc2afc7b15fafdfbf0557e1e78eef8e62fdfbf0abf1e99b60314e36de310a0210a021e37bd836f14850080c4280878def60dbc521423ba10872d7178dbfb7f7f7e0b,0xd0de50d80c3c6f7a0dbc65e6618bde82bc778dbdbde81b6f0a0940103cdb7edfbf40db7e168e839a1dd01c643ba038de6a82a10a021c3efba317ce79a196d0064478dbdbde81b6f0a094010278c60a00250156146c19436c06243bb80e26127ecd10825004091034881a140410810811b406484302000024206825004098940106f1b718a1024281db850080bcdb76ee06db834280878def60dbc521600188d83285010f1bdec1b78a42c077001dae29b60cbcdddf1cf0db018bc6dfdbfbfbf05b6fe198ae24280878def60dbc50a021e3bbe391dc1c9fffdffffdffffdfffb6fb9cefbeed1dc1c9e36e311fbdfee31fbcf6a14043c6dc624f6fec47b35bc6fd,0x14004a02ac28220ecffdff7fde98da008010a02100201082883b708001a6127ecd10d0a021040800a00156410104a0083c6dedef40db784a0039dc0558762f7a0af1d0a020f1b46387df7462f9cf3387df7462f9cf33fff7fff7ffff7ffede9cef7dd1d07287740713c6d190ee80e378da321dd01c6fdfff7ffdfffdfffbffffbffffbfff6ff7efd3fef79eff7fbf7fdff7fde865b401911c2f9df7dd0897ce3978dbdbde81b6f0c90cbcc614004a02ac2f1b7b7bd036de178dbdbde81b6f0a0940102800940558536c1950a280450500211d073436ca00622104a00814004a02ac2f1b463c6f7a0dbc499b4062d083fff7fff7ffff7ffede9cef7dd1d07379b,0x657f3cf378dfdfdf85b7f1cb2df9ce4a146d855e378dfdfdf85b7f1bc6fefefc2dbf8d0db0189428db0abc6c5ef415e3a14041e3bbf1c62bd7bd02af0ef1bfeffbf86dbfe3e78dbfb7f7f7e0b6dfc3419b600c2504a19b60aaf0de3ba3885010e2667ec6209401021ef701e3209401020883b200069c4ccfd8c680201efbeefbb920a40080000801002083b60994042800000086d032b105002136c1950da7742193958667f78fee333ffbf9e3be38e1bf98c317efdf855f8f70feffef7c657f3cf33c6dfdbfbfbf05b6fe1a0cdb006128250cdb0557868e83926c1b17bd0578e80085010713eefa327dcf6d8bc48409826d065b17bd0578e86b58068904a008,0xbf8d04086d80c4f36ffbfeff0b6ff8da3bed887332f1bfbfbf0b6fe3436c0624fe39428db0abc687bdc078d0db0189428db0abc69b4196c5ef415e3a3b7d88ecd436c06250a36c2af1a3a0e49b06c5ef415e3a14041c4fbbe8c9f73db62f121026091034881bcdbf7ef06df8b47b83cc8e0428082140421b6031266d80c5a102103c6fc62850efca8121482428604105008af2190436c062f1bfbfbf0b6fe32851ef7855e3d0a021fffffffbffffffff6fcf7fbfe8f97b47be2799e378c8f7c4f3bc6f191ef89e77ffffbffffffeffffffffdffffffffb7fff7f9fffbefffbfffbffffbfff78da31c3efba317ce799c3efba317ce7991df6c4399970feffef7c,0xb10da06532808504431801062827ee767dce89fef9f72307ffffffeffffffffdbf3dfeffa3e5eef37e5fdbc6f18f1fdf8b7f326ef139b477072f1fdf8b7f397f390823a0e6c7efc57e7a3e5ee8f7c4f391ef89e779bb0b946c1978ffbf8edff3fbc6fefefc2d]]; let ends := pivots (width 13104) 15 baseCode; let startsPilot := (width 13104) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 13104 startsPilot (fun x => ([ pack [0x2c2af1e9ff7fffcffe3583a5fffeb5ef2438c8e7feff63f7fecfdeffba503f1ffbff3beea3b05de2fd3ffdeffce571bdf83171],
pack [0x3f7fffd6439fbfb9f5c97bde171d7ddfffc7f796df39bbf7e1f3dfffe56f7efffffff1b7233d59bef7e5ffffffbe3bf8f23a75],
pack [0x1b51fbfdfde7fcfe3dbc7a1bfafffdf7b6b9fdf7efb7e0f1bffe53fbdfbf9f670c1ff1ff832d19bcff5f2107fffe33f8f83271],
pack [0x243f853fff7ee7fffffcd3f7fff38dfd4bffdf67fcfffba77e9f8f75bed3f7fff3e3cb6fa3b15ceecffadefc4def6bbdda3b45],
pack [0x137f1fbface04572cffdf87fe8e2cd7ddbff3f73f5c6d8005fad0d815fffe1fbefbffa7f83ac1c784dff1ffff2f96bf54a3945],
pack [0x242c01adae7a4142ca75d223ede284fc497e4a61fcce63a23e0d88719a10311ce3bbfa6ea3a05c4240a59cef7c0149b5da3145],
pack [0x1b556e5612891abd100029d8001d7002b602a290030018558172d21e61afcea01c540091001d011c3701631283b61048200a30],
pack [0x3f66fe42539dbf9577c9a9ec170d7c42fdc73794c3799b56c170dd8e65eeeaeb1c460bc9a0b545d6ba1a6314835b5a4d9a0b54],
pack [0x124afae9fdf7faefaa35a9edfaebe8b8a4bd7df53ac6db56de7d15eadf9fd5d404400a9020984196b2e0a010031a1a45220924],
pack [0x511841240000100018852120100010108408002003120a12082430424402800180001b4200d0568085a030000556060620230],
pack [0x220000000000000000400000041410004700000001080000000000000020000000091000000000000084c00150000000000000]][x]?).getD 0) (groupPaths 8 (width 13104) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xa1fffffffffffffffffffffffffffbfffffff06ffffffffffc073ffff77ffffffe0fffffdffbfffffffffff79b12fffffffffffde6e070fc3dffffffffffffff81dffe63ffffdfffffa55fffb3ffff7fffbffffff87fffffffffffffffffffffffe69b6bedffffbf8028000181001f8b7ca84e10044704300000000000b287bfffb3dbc5a1f7306103fb7fcfde1be51b0001fffffa5c700004ca00000008016e009600825c7fff43ee6004b01fbffffffffe1f7ffffffffc30410a0000010428000000000000010084708500000000000001effeffffff0401a0000001fee0914007f4b8e00d00036143efff56ffdfc820858001002041240000f7ffffffffc3,0xf83fffd2fc00f83f0d589001e9981fffff3f39f3fba7ffff14fff0207ffff9f6f13efffec00400c020000386efdc61a07fffffffffffbcd897ffffffffffef370387e17ff98fffff7fffffeffffffffffffffc0d2affffbffffff87ffd9ffffa971c00009940000001002dc012c0104b8f6edd8f6f17ffd1db98082c07efffffffff87476e60c2079ffdbbfc728b760007fffffdfffffffff0c1042800000410a0000000000000044700821400000000000007bffa971c01a0006c287dffeffffff5bff7f2000740000003efc106800fe082160004008104900003dfffffffff0fdfffdbf802800018101a6ddbb01f8b7caffffe49844700410c000000000064,0x8000ffc06d64c69bbd6c003ff8234ae0280d36bfe810c0d266a9805a89ffff7e007f83fc00200008004ffe403e00001fe01f7ffb8fffffa0005ffffeffffffffffc1800026ef5b0fff868a049efda7a0d27be29e03e000380000000000710410007ffffff3671f6613307fea09080000000000007f7f1fa00000cf80f630000000007ffffbfffffffffc00dbe1ebf805816b8800b00060f7fffffffff83dfffffffffe0ffffbf003fc0a886361087fffffffffefc00ff001c2035ffeff7a19f0e069800380000000000e20820007e81e21825481bebf82c145f9ba61effffffffff07fff23dff4bd6f692d01bf4e70bda00a480ffc7ef6dd20927277ffffffff,0xf44fce7cc076f1bbe0340ffff8a7ffffffff97be53ba7f7fff6200c0000400ff1000bffffdffffffffff830000fffc000700000000000e2082000ffffffe6ce3ecc3460ffd260080000000000003fb7ff10000064f7e018000000003868a049efda7a0d27be29e03ffffeffffffffff00067e5ff8196057c2002c00183dfffffffffe0f7fffffffff83fffefc00ff026ef5b0ffe0007702bfd33753001b0b0bdc0c203effffffffffffff81fffffbff0001ff8007af5380606bc0fffffffffffffffffff00ff7fdc6000200008010ffe23e00000a286560887acd8f7e4784ed0f74017fa9000e9814e79fab9800f0c3d5618101f7fffffffffffffc0fffffdff,0x7ac78f7e1784bd0df44c000e0000000000388208001fa078860803a035fdffbfa198ed0ca9032ffc65829fffd67eb983f49e8b76009a00ffc7ebdcea0fbfffffffffc010fffe4575ed6ffe935a0649c9dfffffffffe0ffff4bf003e0ffffffffbf003fc02181a4cd53019513fffefc00ff036b2634ddeb61ffc11a57014069b5f]; let hi := pack [0x1200000000000000000000000000040000000f900000000003f8c0000080000001f00000200400040000007be4ed00010000001ef91f8f01c2000000000000005e20018c0000000000488800000000000000000002800000000000000000000000092414100000402210001c140fc0340355a0aff928b14c70025149f5082800000420224608c78cc404801020240a44868e000005a38303033801004018fc91024800fda380008c118df94f6000000000008000000000010fa2040001e2c914088ffe1100001eff630722c700460d1f1c8e0000000000a10040000006c100c880080b4708020004888000002900203459628111f1ee28900007000000000008,0x280002d03bd0780f2a76c7f9666200000c0c60c04580000eb0006d7800002090ac000003eb8f421d34f8c7910231849800020000003df27680008000000f7c8fc781a80063000000000001000000000000002f244400000000004800000000168e060e067002008031f922049001fb47081221080880022246373d3d800000000004088918f198820024400052488d11800000000000000083e0a100007892c50223eb9e000007b387f258b1870c0447b9238000168e0104000911000000000000a40080cc0208000000d900191001011658a0447c7c6a240001c00000000004000000402210001c140a4902447c03083500001342ab8bf1653147140227d11,0x7bf7003e928b19644293dfc0055c34178432c940176d1b2d99567ba152000081de807800992000fa0bb000d540a63e2014f280043000005ffe8000000000000000147fffd910a4f00009143a6102585429841d61d01c0e070e0001c0038a024a088000000018209828c1000514800c40021010008080a040000030630981f8e038cc0000000000000002d1241e1403e80a9056bb4bff8b000000000002800000000000a000040ef403cd301487f18000000000103fd00f62358c80010084420d059660e05000003800714049011005215841ab624140340aba06459e10000000000f8000042009428010400600118d425e75a11000010120482d090000000000,0xbb0318331890e44198a300007580000000028412c4580000018e621faf1c700effb000000000000000048ffff000381c0e1c0003800714049411000000011041304a82000d10800c2101000800404800a000001b0818c0fc719c06009143a6102585429841d61d0000000000000000747981a007c202a02d6ed3dfe4c0000000000120000000000048000103f500f5910a4f001aff88d5402cc8acfebcf4f423f31240000000000000006400000400ffea007dc850a463ff94310000000000000000000978880218a892000fa0af000e4127c62dc0128df484b21081506a523a8ae68052d7f166ab18605467f5cf3c2a9e66920000000000000001600000200,0x4b81081506a523a8ab30381400000e001c501240440148561063858c80200404426105356c4d003081560002981467801615489e7649100001403008040000000003eeb00000a0a128001008008a6140000000000120000b40fd41e0000000040fdc03cda365b32acf62a64000103f500f49458cb22149e002ae1a0bc21964a0]; let ij := (mergePlanes (inflate 9219 4962 (minus lo hi) (lookup2 4962 7 735 5 [ pack [0x5e],
pack [0x7b],
pack [0x0],
pack [0x7f],
pack [0xb],
pack [0x58],
pack [0x8],
pack [0x67]] [ pack [0xf],
pack [0x17],
pack [0x0],
pack [0x1f],
pack [0x18],
pack [0x18],
pack [0x1c],
pack [0x1]] [ pack [0x73ffa6420490ffffd12102483fff4a08888108000022488911108249107fffa2420490090911041d3fff74abfbca7ffcff61124488249067ff08e33ee1e780000112448824907f83d1221d3be44840258083da1e39d9bdff4491220924089210fffda9ade5b75cd4f079c03eed3e20000400000040000803faea8febfebebaa3fea44411febaa3fa20000fffffe99081243ffff44840920fffd124448888412488128222204200001f121222087ff448409200000000400009f769f1000026dd377cd4fffde36fa1e689210f94f3fefe6c47d23f000001d3fff74fffe7ec2248910492089224412483fd0e8910096021cbcdeba77c89083da1e7fa2489104920,0x31fe47fb3d791b15e5b260cd11818aa9197baf2d00ff80067791b3b498def736f40007fbf9366001d37e3efffeedb6f498def7a6de800007ffefffec1500000aff7c00000ffff01940b88417e0befffffffedd28ffbfffeed36f498def7a6de800007ffefed104d98001fb0c00511def0001ffbfff2a44ff0c440ffe017fffeadedef75b7a13660019ebc8d8af2d9ffe000001a37fe6fb2dc1fc73e3d0656881478d0c6bfda96807fc37801ce19da6f4c7bd37a0003ff7cbf007fff8000ffdfdc9c6526090fff68fdff92d3bcef7de98f7a6f40005efb8febf1f7afe800bbfff054de98f7a6f40003ffe07d1500000000007c2fde4fffbff7c7bb2add53c707c,0x1bdffffffffda3f6e46e2a30487ebcb48000c7defbd7f2005dfffb498def736f60002f8dff7778152637bdcdbd0000fffefff8000ff7f44777c0007fbfb4413660007ec30010000007f8e5fbc81ffeffdf17ecf855baa7805ffffab7b7bdd6de9fffffc000003167f9cf63b0],
pack [0x63ffc89cf9277e24244e7c93a02a9ff7333e73ffffcc933266673c9267fc08489cf9277ffe66799d3fff74ebfbf3000cff42449933892667fe00e1dba0bb17fef844993389267f83e44c9d32c91315db0f002581736b02ff91264ce2499224c4000a4a500a48db3b0000014112c1cffff904b6139ffff200051570140141455c015999e601455c05cfffeffffff2273e49df8909139f24e80aa6499933339e4933e7fdcccf9cfffffffffcccf30809139f24e504b6139ffff208960e7fffcd2e88fb3b000014900001224c4fe6f3fcffb8035c162ffdf1d3fff74001e7e84893267124c224c99c4933fd0f226576c3c39d5813a6592262025817fc893267124c,0xfe01fb3800c08000000000800007e007e1ffef808b498def736f780067791b38000401541ab001f15c2c5ffaeebffc006779e367000005e0655e206a000002c44000000000001940ffff96073cfffffe7a1f08ae95feeee1bf810777dc3770000044ac5cd0106ac0002027005014840001011401ffff000c4400000188006adedef75b7a41ab0019c0060400001ffe000001f3f2e6e6a5c1f033c0c00004838007201ffe1f7c045a6f4c7bd37bc37801ce19c00020228b0003c480000a08afefffdff1f4fff7cfdfffefab8cbbef0039c3380001dfc032461a72e4800b9e3c0186f0039c338000200405d6a00000000007c01004401bff7c4082add5186034,0xeb9ffffffffdf3f7f7ffeff8fa7fffbe80004754d395a2005c79e381067791b3a0000702df90b0060019de46ce00008012c480000902a405210000401534041ab0000809c01000000368c020080402ffdf1020f855baa30060101ab7b7bdd6de8003ffc0000039f1b9c3b1b0],
pack [0x83ffa6420490fe2411210248202adff8888108000022488911108249107c08224204907ff911041d3fff74fffff3000fffc112448824907ffe77fddbaebb00000112448824907fffd1221d32c44845db0f03da1e736b3dff4491220924089210860b5e563a6ffb3b0f86003eed3e20000400000040000903faea8febfebebaa3fe844411febaa3fa20001fffffe99081243f8904484092080a912444888841248837fe22204200001ffff22208080448409200000000400009f769f1000025aecbfb3b860a5cd85e1889210fe6fffcffbbbb5dd6000001d3fff74001fff82248910492089224412483fffe891176c3c39d59eba65889083da1e7fa2489104920,0xcee3b9c0c086c48218419f32ee7e7556e6e5decebf007ff98c6e4c4b672148c90800000406c9900121d9c5126082e94b672148592100000100101c006a000003c04000000000001940677ba218e7fffffe70121f8c5158082c94b772148592100000008100001b26400200330080e2100000004000f5bb000c4400000188006adedef75b7a6c99000604362410c21c640000005cf218e6b1ffc39f9c0f9a97feb872f397fa5675f803cc7fe31e62594b3842c840000008110003c0800002020e27398d91e4e327c801f6ce8f350ba9670859080001de4700401a72e5e00bdc3c7ab296708590800040000006a00000000000000000400bff7c4402add5018f81,0x316fffffff8c9f2071399c5c8f2077b3a00007e30d395af005e71e0b772148c90a00007721c8081ead9c852324200010003c080000108003888000000400006c99000800cc0200003f8030000000402ffdf18000055baa00060101ab7b7bdd6de80038c8000000e99a613b53f]] [ pack [0x403ef80000000000000003fffcab4ab6ddead800000001f87783e000420107e0fd5b6ef56fffffffffeffffffffffffffffffffeab440010404000000000000000000000000000004002020a204fffa001f80000000000000000000],
pack [0x3fffffffffffffffffffeab7ab6ddeadffffffffe07887b8040b9eef81ee55b6ef56c00000000100000000000000003fffcab40840c20a00000080e800000e000000000007f154040041020000000000000000000000000000],
pack [0x15485492215200000000000000400000000000102a4910a900000000000000000000000000000015480000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 9219 2229 (minus hi lo) (lookup2 2229 15 260 26 [ pack [0x885],
pack [0xd0f],
pack [0x18a9],
pack [0x4010],
pack [0x33ff],
pack [0x76ff],
pack [0x2000],
pack [0x4dff]] [ pack [0x454043],
pack [0x1353882],
pack [0x3d102ea],
pack [0x80500],
pack [0x148252f],
pack [0x24de3d9],
pack [0x7108],
pack [0x1b706f7]] [ pack [0xb336ffffffed4c0bffdfeefffe00084c08015ecb132dfecfbfffc7e3dbfa7fffffffffe1fbbf9efdd8c0feb7d6e0a537fee7073e6ff8f0386860d463104f008000204100001ed2a1ac0721f37f00f1310acd6b02fff7fff77fff6dffffa552292e42358106ff24fffffec3f77f3dc703852fe179f79fe07f6da607d547ab05029c337514400247c01503e28800ffffe6001fffffe8148a1a50f3000a200003c4e020113038955dfd4061b300c52255ec204000400208803ccc05f837a062f404255775df6305df78ab1ff51cbd0317a05ffffbffccafff40ab07a19f49cf0ca00505cc4002202077000320342020000f3c0078cf8650028083aeb4992e0067ec,0x90043e00a81f1000905200fffc0fffffff8d8170e50d6],
pack [0x93223005c2a10df4c15400263bfe074cc8010ac1010a5e4dfff010e808988018000000e7446461410719b98844208437ae80f071dee70fc7965e116317f0f8a08701380eb4b32c898b389b8eefff0ecee3a00a7d30562a00131d4c609b9f78280000000145f767ffffaece88c8e3bf5faf67f2966a631f838a18ceecb0b1078280807c1475035fc01503e68fcfcbbff19fb3fae000f40ae5bf8cfff820000140e0200f30fab5ffdd7f67fb100d60ddfe351c9840020803ff4c0007c01e600060055325d763019f73debe0abc00f3000309befbf9c5ab377fab2ffbc0b3c0fc01e0311e40022001ff880730762a9c8cfffc0007387e00f01803aeb4992e0067ec,0x1fff56e00a81b1d40c553f3305fd9fcf07f7c7201210d4],
pack [0xb126304dcf884000c15400263a01f0b337ffab35e9d981c2000fc7e3d9fa8d3983c707e1402410d10000acc27db02107aee787304cf8f83c6a1e8503585007ffffdfbeff7ffffa218b07b9826bc0f93d4961610030562a00131d4c609bdfa803dfbfebfffcc0e20007aec2804821bf1f8f67f2966a631f83880004e638f582803f7fbc10400247c01503e28803cb3fe00013fae00060007b5082000ddffffd7b9f7fe0cf3f5dab57ff99100000000000000004000000042480000020000270000000259640019e340000000000001380011cbf5ffaeddbbffcc0042000000001e0002000000000240060010000000303200100080000f0000aba8023a001766f,0x1ffd13e00a81f1000905200f2cc09fcf07f0c0000c0004],
pack [0x937fe1dc22e10dff8b0e08fcde00000000015e0b132980400001f81d6568840880c00021402410c10000a88000008435f81808a04c06004090401063584000a01000000000332801acc045026030020282800a7fe2c2ff047e6fffc3b845d0282000000144c0200005f84280482187e07595a21022030000080004c4000005028000741440fae2c63d5ffbe8000a0fe00401fae000140ac4b080000a020403c582640000181600357f055810c842880000000000000000248004002000000000288cf5bec805debb750000000000000002000a00c0b001bfa8005e6000000000000020000000012c886411420000000320010008000000000afbc267a041767e,0x198c01631eaff903ebafa00028200fcf07f0c0000210d4]] [ pack [0x8000b7ff5fe7cff3f07ff800000007b803fd7001edfbfd6fc347f000011ff0000],
pack [0x108003f2018303407b80770dfe03f7c03fdf7fbeffbfe007f680c1021a030702],
pack [0xb6e6003f1e1ffc3007fc3a0f00dffc3bfc0007800000fc000314fc102053c0702],
pack [0x7fff000021e0001ff83bc480000000b8000288067f7c02002080fc102e03c0702],
pack [0x4800800003c00000020020000880000000000000009043fc000003f000000]]))); let yx := (inflate 9219 2229 (minus hi lo) (lookup2 2229 7 369 9 [ pack [0xf],
pack [0x70],
pack [0x7f],
pack [0x0],
pack [0x58],
pack [0x7c],
pack [0x46],
pack [0x18]] [ pack [0x1e4],
pack [0xbb],
pack [0x117],
pack [0xe8],
pack [0x18a],
pack [0x34],
pack [0x0],
pack [0x1ff]] [ pack [0x9736f1dd757b1c0bcb5e08fee6001f6d08515ecb97a9dfeffff1c00141fcc70ce0ff0031402410d13420145a299aec77fe8070304ca007830165b0e35e5ff7df78de86f94f58d7fffc0001826d000400139a4e02f2d4ff0cff736de3bacaf53ae0300a6104e7f63f7ffef280482187000507ee1422031c00984120222854d75393cef69dca0247381282801823cb102860520000167d4e4010818fff47bfafef87fe60893fc5bfeabfb2a78fc52255ec207da440f75df7d8def5ff3ffef7ff8fa557754967b54d6cab5ff7dffff7bffc7f3cf57ff22d12ff55b804370c3003ebffcaf2967d9afe0047f847804142530022bf80c801f5ffe7fc108023f12f980b,0xc731780080141000910301f2d409020afe0649fdfb1dd],
pack [0xfbb6f1dfed65ee0bcbfe08fee601809226295f2b5329f75fb3bfc7e3dbfa9cf987c0ffe1403410ed00024265fff597bffbe087304df808246afe5f7358420080f7397dc77ff52c09af00b9827bc0090d4eedfb82f2fcff047f736de3bfdadaefee7237e104efae3f7ffbc2806821ff1f8f6ff2b3ea6703ff680011125fffadaecf7ffd7640064701d022800810cb7020001200000116bb6b5081000a9a4453d59a6580463d4d8968000804efc212220148026293f1b6f000b3f48824219c8787a224748e54f452282141b143210ce43c375db51ff26d12c0005004370c3002be15c2e129f957b80077e089099401300023fd00c8015f0ae2e89a8923a1bd106a,0x1a8e0780e8114100190020432ec0900000004000225ef6],
pack [0x97491001c7bb1df4405000023800102100500000848057afb3b038fc2e9c9158040718d0000000152020eee6effaec720698089000e60040937fb1e0000200a0e7397fcb7febfe2800c044800b3002029bdb6f7d10160000011c9220038f753bce723fe14027d63f7a06a000000000e3f0ba6a24e0041c0fa84105f66dffd753977ff69c40faa5c63d5f7be803c130284413fae0167d4e84a00100000080a020009000892543896fff955c9f0840880000212400f555f42412f0880c6097ff8f888880208cb000875441b1436304bffc351cbf5f321d12fffc905a570c3003ebffc2c000799af92ccf8410420002530302bc00c001f5ffe3e0414244016c0011,0x15ff16e31eafb903eaafa00f04e09fcf0010e088cfb1dd]] [ pack [0x1ff3f173c010003fdf1e77f913e60e7ffc20000fefc8c39fe7a2e0000000000057fffe0208b95ffff80000000000],
pack [0x18001ff8fc1efff13ff02f407fc6e01f807dffe04fffffe00079ff800000000000000000007fe0000000000000000],
pack [0x1ff0e00003e0000fc00e10c000c11f000040001ff000001fc3840000000000000280001fdc000a000000000000000],
pack [0x30000000000000000000]])); Veto.mk 9219 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1c00001c00,0x2fe02e33f1e000f1e000,0xd03f00200000000001ff,0xfffe00fffe00],[0xffc0fe1301e3ff01e3ff,0x102010200e1fc60e1fc6,0x1c60001c6,0xc01fc1ccfffe00fffe00],[0xc023c02cfffe00fffe00,0x1c01c0ffffffffffff,0xefc3ee1f000200000200,0x10001000fffc00fffc00],[0x101f11ccfffc39fffc39,0xfffe39fffe39,0x10001000fffc00fffc00,0xc03fc1ec0003c60003c6],[0xffc7fe5ffe0206fe0206,0xffdfffdf0001c00001c0,0x200000000039000000,0x101c11c0ffffc6ffffc6],[0x6ff96fb70001ff0001ff,0xefdfefdfffffc6ffffc6,0x201020fffe39fffe39,0xefdfefdf0001c60001c6],[0xbfe2be3b000039000039,0xc03fc1ecffffffffffff,0x2fdc2fd30001c60001c6,0xd023d02c000039000039]] [5, 11, 15, 56, 58, 60, 67, 93, 99, 144, 155]) (let caps := (lookup2 1948 7 367 15 [ pack [0x5c],
pack [0x2b],
pack [0x10],
pack [0x7f],
pack [0x10],
pack [0x70],
pack [0x2],
pack [0x10],
pack [0x72],
pack [0x10]] [ pack [0x388],
pack [0x28c],
pack [0x4205],
pack [0x53cd],
pack [0x10],
pack [0x1638],
pack [0x1a9a],
pack [0x5e14],
pack [0x63be],
pack [0x0]] [ pack [0xffe000608204010f7fd1dc7d3d3eb2c3ba1ffe72dbbfcff8fd400032000400872341f5e71e9f810861161d1d820107fdbdac7fc99fe0e45cdfffd18fffa4ebef007fffff4dfffe3feefffeb92fbe401e83fe40008010e4683ebce3d6e04458430e8ec11003fedbb6cff0744ffff1f8f000608204010f7fd1d55e1ffe5a61ddd30cd400007f296ffffb21089f83ffdfafe9e3ffb4d00004000023500000400000001ff4ce7c7ffd47d3bc1fff400004080005fffc9bbfe9001000000038b4efff6a6fe40040004000fe9e3ffffffb31308783ffebf6b200008000148a00000800000003ffe29ebde0fffffd3b1f080000808002d],
pack [0xddc00072820433d8c0012066a140152340182145f2268d00000010250004c08723740a0e181f814c61961d1de7b9d0424350721410008ab812a341cbffa4eb0f0175cbdd011a3434089bfeb92c3e40146390a0009810e46e8141c306e04658630e8ef3dde42134480800433db72196800072820433d8c001292018210991a10f8ec2018001cfe7fffb21889fdac20f8e21e3000cd5e10e0bc0635560a57fe4c0007ff4cf43fffd47d3bf1640c130040b8006fffc9ba861095b79300016f3e7ff6a6c04296f30f280fe1e3007fffb3130c7d7406381b2be25c578358ae0cd2fe61e503fffe29ebdf8d047fd3b70f8a60082f412e],
pack [0xffffff8000000108c07dff62fb5155bb45d821c7f7eead0623000027fffc00010040ea96d9ffff0000000c01820101d263537415e201eefa6bcbcdf3ff80639e007fffff26bd3db41fbbfe180e7e0064fba0bfff800020081d52db3fffc000000600c11000e93468f100f77dffed87efff8000000108c07dff31d821a9bda31feff40003434dd7ffe000008082ce5f9caea3ca38000000000000100000400000003ff00052fffc04420017c8000000000002bfe408ad67001000000012e9e7f9202d3c00400040007e6a3c87ffe00100008343ef570000000000000200000800000007ffc2022100de47fc0014a000000000026]] [ pack [0x1d5f3ffef3e008bf37800fab391bf800ffe7c022eafeddffc0001e7d70010000cc00ed8801e5ee0003d80000c005],
pack [0x3b2120028a00788067f8c88070087f8c831401e0209848d0fffceb03c010004cffc7a1ff8dec7fff9c30002c007],
pack [0x232c40119bfc7a44c80000304a4000001937f1e80c9aa05100002444c0000040c000640003d0800004b00020003],
pack [0x2380000010000040c10002104760000025000001040000002000010b000000003000002000002000003400003000]]); let marked := pack [0x10010000000000000008000000000000000000000000000001f810000000000000000000000000000000000000040020000000800000001000004000000000000240000000000000000000000000006e04000000000000000000000000000000000000000000000000000000100000008000000000000000000400000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000020000000000000000000020000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1948 [caps.take 5,caps.drop 5] (inflate 1948 1553 (pack [0x7fe0007fffffffffffd3fcffbcfeafe6fa3fdf7ffbbf5ef9fdffffff0007fffeffffffef3e8000fffffff3fffffffffffffcefff9ffefffddfffb34d007f9ce4ffbaf7feddfffa7beefc01e7f393bf9fe77fe000ffffdffffffde7d0003ffffff9ffffffffffffffcfff7ffeebf3fef0007fffffffffffd3fcfe3fdf57f37dff96dffffcffffa8001fffff7ffd7ff46fd97cfffb2ffffbffffdcbfffffffffffffe00fffbf8003ffbdffebffbffffbf7ffffe01bf7d799ffffffffffffd79806dff3e7ffffffffffd197cff8001ffefffffcffdbff4dffff7fffeb77fffffffffffffc003dfdfeff3ff803ffeff7ffff7f7ffff]) [ pack [0x1ffffc9bff3bbf2bf9d1fde79befffefffbffffbd1f6ddfe7fff7b7ed77bffffdffffcffbfff7ffbdfff1fe7f77e381bf7fde403fffefff4d6df9ffb1b51416fffffffc1f77d269ffffc4f43fffea7bffff9778700fffff3fffff180fb394744fbfe105781af2b851437ffffffffdffffffdece7ffeff695e8ffbf77ff6cbfdb0f7fe9f6febfdb49d3fd29bd2a7afff5fd7ffbeffd90058ff00a772ffe830e16d3e1fffe00080700811fe83c7e070fb91c3ff26c380ffeddfdfc3f81c3cff8fc7fe00],
pack [0x1fffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffff9ffffffffff7f5fffffffffffffffff7fffffffffffffffffbfffffffffffffff9fffffefffffffffffffffefffffffffdffffffffffffffffffffd7fffffffefffffefdffffffffffb3bffeefffdefffe9b7fbeffdfffffff9dfffffffffdf5fffbfdfeefbde5fff3effffff7fffbdf5fdfffdffffbffbffffffffffffecffdfb3fff7fff7e1ffdfffff1fff7ff3dfffffffff23ffdff],
pack [0xfe7fffffffe7ffdf7fffefe64670ff2ffdeab24bec9307ffffffffffbfdffffff7beffff5aefffd7ffffdffc03fffffdbffff9ebefafffbf55fdfffffef61fff7ffffffffffbfdfff7fff7dffd7f5dfe7eff7ff00f9fffffffffffff3ffefbeed1feb23e9f0cffa447f17fadfdff363500af71fffffefffdfcbfeee0ffff26cfff7f7ffffffffb7effbfedff792efff77e0fffe26efff0ff7def98ff89f4c77bcbfffeeb7f87e041ffff837ffc78ffbc63ff26c19bfffffffe9fff75feffcfb7fcb2],
pack [0x1ffffffffff7fffffffffffffffffffdfeffffff6ff7effffffff6fffffffffffffffbeafb7ffff7eefffffffffee9bff786fae3fffff78ffffeffe05a7ddeffffffffff6fffffffffffffff7d6dffffdffd7ff7ffffffffffffffffbffffffffffffffff7ff3b95bffffffffeaffdfcfff7efe07ffeffdff9fff7f7ffffffd763f83e3807e0dffffbff3fffafedff7fbd7fff7ffdb5ffffdffdd7ff7ffffb8dff7fff57fffff9ffe1ffbffbfe3ffeffffffffffe640e1c3bffff879e3bfeffffbfdd],
pack [0x1ff7fffe301f6728edfaf2f92efdff50dfdfdf352edda2fffffc1ff7f2edfe27fffa1fffeffdfffff7fffdffc8bfffffbfefbbfffffff1cbffffffdfe4afbfffffe7ffffffefffffdffffffffffffffffffeffffffffff5fffe4dffffdff7ffbfffffffffffff6ffffca1ff803fc3aa3f02b1f7817fbad7fdf8bececfffffefdf387be1fbf7fefbeeffbf6fff7c7e1db77efffffeffffffffff7dffffffffbff7f7ffffffffffffffffffffbfffdffffffffffffeffdffbefedff7febf3fefdffbfff],
pack [0x1f7ffc19fc1f972aedd0e9f99bfcff70d6f9df3b47f6c0fe0dfc1eb67022fe27c2fe1febef5dfff3c4ff13ffc030081bb78ff883ffefc080cefefbe35849804fffe0dfc1eb67022fc2fc4fc3fd7debbfdff84ff700dff743bfe0cfe0fcb95769fafed4dfe1af329515821ff7b373bebfbfffeee037fbbd5ff98becd4fffffed942ffbe2abff1dffffbfb377faf6ff5bbcd6fffffed100583eaabd73fffbff29fff7ffdb9ecef87ffe15feff87e3f0fb3fcfffeffe845f15fffffeff9e39fedecfbfcd],
pack [0x7c607e1c3c800d5020d00046402008ff81c00ceb8093f03f0c3c9010dd401c03c21e41d9482000c3900e001fffd9ffc5b7f5ffc3cf82cffe0001f7ffff77f90003f0c3c9010dd403c03843c839390402007800fffe1f82c303f0e1e4006a810040123201fd0cd7aeb7ff7c7d3d3269b5cdef59f8215522827755ba90002412ebc7769e770dffb490504c20254bfddaaf39000aa12efff7f6eabb840a8554d7fbcbff1e9f4cda6d55e08574621f2f56e010041041fbe1f3b76d3c7769c4412200d13f],
pack [0x7cfdffffffbffff93ff9fe7ffffffeffdbfffcaf12e5fe3fefbfb4d5f7f11fa3fbdfcdfbdf36ced7ff21fe1fffffffff875477e7cf9fffffffdbc5de7bfbfff2e3fefbfb4d5fff23fa3f7bf9bf7be6db72eff8ffff3fffe7effffffdffffc9ffffffffffffedc6eebffffffff7fffff9fdffffffedfbbfb7f7f59dbfedbffffffffffffffffffffffffffffffffffffcfbfadbfff7ffff3fffffefbbffdf7ffffffffbfffffffff7ffb6fefedfefd36fbfeffb7fffffffffffffffffffffffffffff],
pack [0x1fcffffffff7ffffffffffffffffffffffffffffdffbfffffffff7fffffffffffffffbf77bfffffffffffffffffffffffffffdfffff9fffffffffffffdffffffffffffff7fffffffffffffff7eef7fffffffffffffffffffffffffffbffffffffffffffffffff7fbffffffffffffdffffefdf4dfc80550a026341b3b500005ba9f6ee9f76ebf39491404c9a0587f5b6e8adf5f557f7ffff15dfd2ff555faf7ff7cfffffffff7fffdfea057c481f8714eeb4005829ffedfb6c657f6eebc5013168037f],
pack [0x1f4caab76ef67ffffeffffffdfffffffffffffffffffff555baef6fefbbffffffffffbe2737ffff7eefffffe3fffe3ffffffbfffc3e9ff1fffffffffbfd3fefff555baef6fefbbffffffffff7c4c7fffdffffff8fffe1bffe555bb77b3ffffffffffffffffffffeffffcfcad6eafcddca7f77bfff92ef7e4fefcb77ff1252ff7ffffd7ffffff34b77c9ffde1fbfffff5ffb520a2dbdbf9fffff7fad28b65bff9cfdf2b575bf7f9ebffe4bbdf93fdf2ddffc12fdbf7ffffffcb2dffff7df27fdf86eff],
pack [0x184a596eddf3fffffffafffffbfdff7f07e3ffffffffdf2cb75df6fffdfb76deedcefbe2737ffff3d7fffffe3fc3e3e14dbbbfffc3095f1f1fffe1afbffebf6ff2cb75df6fffdffeededb9df7c4c7fffdffffff8ff1e07f3d2cb76ef9ffffffffbfefffffe17ffffffcfea5add5fd3636ffb1b7ffffeefffdffdf7eff7fffffffdbbd7ddbb6f24b6fffffffffffaaef57eff7655ffffcefeb7d66ff657e2bffac3c096aeb7f07e1bffffb83fffc7f6fd1fdfffffffbb6eddc92c1bbf7fffffffffedf],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1948 31 (marked) [ pack [0xcc000],
pack [0xfe03f00],
pack [0x20000000],
pack [0xcc01b]]),(inflate 1948 31 (marked) [ pack [0x701300e4],
pack [0xfecff1b],
pack [0x7fffffff],
pack [0x0]])] (inflate 1948 31 (marked) [ pack [0xfe00000],
pack [0x7ff33fe4],
pack [0x20000064],
pack [0x50130080],
pack [0x50133fa4],
pack [0x0],
pack [0x20000040],
pack [0xfe03f1b],
pack [0xcc000],
pack [0x0],
pack [0xcc01b],
pack [0xcc01b]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 566 46 (pack [0x3000000040072c0000000000000006624000013e470000048000000000000001200000010022520000000000001000000000001500000480000280000000000004000000000005]) [pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffe0000fc0],
pack [0x3ffffffff820],
pack [0x7df],
pack [0x820],
pack [0x1ffff03f],
pack [0x7df],
pack [0x3fffffffffff],
pack [0xff01ffe0780],
pack [0x50],
pack [0xfefc7f9f000],
pack [0x3c1f3f07c870],
pack [0x339ee0e5b00f],
pack [0x61e01a7000],
pack [0x60c0183faf],
pack [0x3f9f3fe7cfff],
pack [0x14922048],
pack [0x404],
pack [0xa1802450202],
pack [0x3f5dbb6fdd25],
pack [0x20a260000090],
pack [0x200010000000],
pack [0x40100050],
pack [0x5e785a8fbfb],
pack [0x3fffffffffaf],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3ffffffff000],
pack [0xfff],
pack [0x300018000fff],
pack [0xfffe7fff000],
pack [0xfffe7ffffff],
pack [0x200010000000],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff],
pack [0x3fffffffffff]]; compactArchive 12 566 [rows[0]?.getD 0,
rows[1]?.getD 0,
rows[2]?.getD 0,
rows[3]?.getD 0,
rows[4]?.getD 0,
0,
0,
rows[5]?.getD 0,
rows[6]?.getD 0,
rows[7]?.getD 0,
rows[8]?.getD 0,
rows[9]?.getD 0,
0,
rows[10]?.getD 0,
rows[11]?.getD 0,
0,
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
pack [0x200001000200000078000000000000001f000000f0000000000000000000000000000000000003e000007ff000000007ffffffffe0001c],
pack [0xffff000000040000000000000000000000000000000001ffff0],
pack [0x300083ffffc00000000001a01ffff005a0ffff8007ffff8000000000000000000c0001fffffff8001f00000000000000ffffc01ffff8000fffffffc7c0000000000000],
pack [0x2fffffe02f007ffffffffffffffc000000000fd01c00007407fffffffffffff0c0fffffc0bc1f000000007e01ef000000000007000003c60000670000000003fbc00000000001c],
pack [0x1f00fa0000000000000003c000000000000000000c00000000000000000000000000000e000000071ffff0000ffffffff000003000000000000000000000000000000000],
pack [0x50000000000000000000000000000010000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000],
pack [0x1000000000000000003000000000005e0000000840000000000000600000000000000000001e00000000000000f00000000000200000000000000000000000003c000000000008],
pack [0x1fffff9ec8800000000f00000003fa01c000090a10000047f800001e0000000e1efffff3020181fffffff8dfe10fffffffffff9fffffc81ffffd8ffffffffff043ffffffffffe7],
pack [0x3fffff7ddffffffffffeffffffffbffffffffefffffffffbf7fffffdfffffffffdffffeff7fffffffffff8b0000000000000000f00003fe00007880fffffffe800000000000003],
pack [0x300000e3f77ffc000001fffffffc7ffffffff7ffefffffbf88000003ffffffffe300001ffdfe7e000000076fffffffffffffffffffffc79ffffbf7f00000001fffffffffffffff],
pack [0x100000000000000000000000000000001c1c00038000000287e02001c007800000f807a0015400000000000000000000000000000000007e1f98700fe03fe1c673807f005e1f39],
pack [0xf01fc0100000000000000000000000000007860f8200000],
pack [0x4000000008001c000400000000000000000000800000020007000000000000020000000000000408000000000000000000000000000200000000008000000000000],
pack [0x10000000000160000000000000000015d39bb1080df0f987800000000000000000000000000b81fe07e02f40394f8f18f9c3e1d1f0f0b471dc52f01c1fbe1151c647d8c771f8f4],
pack [0xfc03d00050003f0100078003c00038b40000008008cc40000000000000000000000000000000181f7de3f0007387cf087231ce48eeef000000000000000000000000000000000],
pack [0x10383b94b280000e0f01070123c068000000000810000000081c1e021c044f0a140707720c80000000000000000000000000000000000000000000000000000000000000000000],
pack [0x43742010830001eca00e0dfbe84c000000060c400000050003d940383bef1620086e810402c400639882b30040bc040bada0f009d0b001365859010319c49000436b68116c3],
pack [0xe03800a40600381c1b4401d30711c600277fb244043bfd427038369007641c72ac07001c0000e31899552d6c4a00000000000000000038000002b630c4d4ab428000000000000],
pack [0x29b7407dd8fe8e6dac7eb6da8b6fbfbee94f6ef7b22a7779f4db58fcbb692dbffd36e80ff63fd40c6002c1b1cff366b63655b7ff6d7fc90daffd98e0c300262efdb30d6deccdbf],
pack [0x356aefa72f5bfd5b7bd32db6469cc27fe4a2d7de6f152abf9ab6f7a656d89a70c7ad5df4bbdeff6b5d7ff82fba52d1652c0c6e3f5b4b57ab6aab87dabaebffcb952a831b8aa34f],
pack [0x22dddfffffbffcb6f7ffdb6ffdfffdc63ffdfff1ffffdffc796defffedbff7ffff5bbbff7fe7f096baeffffffffdbffbdbffffffb7b7fc76f5fffff565d6fffffeddfffff77fff],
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
0,
rows[41]?.getD 0,
0,
0,
0,
rows[42]?.getD 0,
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
rows[47]?.getD 0,
rows[48]?.getD 0,
0,
0,
0,
pack [0x2ffffffffffffffffffffffffffffbfffffffed7fffffffbfffffffffffffffedfffffffffffffffffffffffe00fffffffffff8ffffffffffffffffffffffff803ffffffffffe3],
pack [0x10000000000000000000000000000000000001080000000400000000000000000000000000000000000000001ff0000000000070000000000000000000000007fc00000000001c],
0,
0,
0,
pack [0x2fffc0fdffffffffe03ffffe0007b33fbfe03fd73fff01ff77ffc07ffff8001cddfff81ffffff9fff80037dc7ffff01ffe0001f0ff00fe7fe01e7e3fffc001b7ffff80007fe03c],
pack [0x10003f02000000001fc00001fff84cc0401fc028c000fe0088003f800007ffe3220007e00000040007ffc82380000fe001fffe0f00ff01001fe181c0003ffe4800007fff801fc3],
0,
0,
0,
pack [0xfffffffb7ff7ffffdffc0fdfe7fffdfe00e7f43df0067fffffffbff23f7f9ff5ffffffefdfff60007f7fbfefff007f0007d7fff00dbdda01affbf70003f7ffffc002f7be00fff],
pack [0x3f06010820001dd20001fe7cc8c67fee7740c4ff67bc98003ba40007f9f2460007e0104685fffff7ffb2fff007f0007d7fffffdbf17ffaf9f97fffff7feffc002f7be00fff],
pack [0x3fffc0f9b6f75fffe22dc0fc01833719bff18cbb1bff986b67ffc45b23f0060db9fff81eedb973fff80804dd000ff80fff828000ff242cdfe5064e8fffc0803003ffd0841ff000],
pack [0x3fffffffb7ff7fffffffc0fdffffffdffffffffbdfffffffffffffff23f7fffffffffffefdfff7fffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff],
pack [0xfffc0f9fef7dfffe02dfffe00033739800008073b00004367ffc05bfff8000d19fff81fefb97a000000004c000000000000000000000e80000606000000001000000000000000],
pack [0xfffc0f9ffffffffe02dfffe0003b73ba0003e473f0001fb77ffc05bfff8000d59fff81ffffd7a00000033dc60000010000001800000dea0001e3e30000001b000000000600020],
pack [0x1044908a00000123f020004802620003644240001b810000024dc080010440000211246880000003b9060000010000001850000d2200018b830000001e000000000600021],
pack [0x1fffc0f9fef7dfffe02dfffe00033739bfe00c0f3bff006b67ffc05bfff8000d19fff81fefb97bfff80004dc0000000000000000ff002edfe0064e0fffc0003000000000000000],
pack [0x1fffc1fdffffffffe03ffffe0007b73fbfe03e4f3fff01fb77ffc07ffff8001d5dfff83ffffffbfff8003fdc6000001000000185ff00feffe01efe3fffc001f000000000600021],
pack [0xfffc0f9b6f75fffe02dc0fc00033719800008031b00004367ffc05b23f0000d19fff81eedb972000000004c000000000000000000000c80000606000000001000000000000000],
pack [0xfffff00000003ffffc0fffffffc00001ffff00000ffff8007ffff81fffffff000ffffe0000001fffffff8001fffffffffffffd0ffffc01ffff8000fffffffc7fffffffffffff4],
pack [0x10401082000001200000004800600003340040001941000002400000010440000201046800000003b007ff00010000001f50000d0200018b030000001c7fc00000060003d],
0,
0,
pack [0x3fffc0fdffffffffe03ffffe0007b73fbfe03eff3fff01fb77ffc07ffff8001dfdfff81ffffff9fff80037dc600ff01ffe000180ff00fe7fe01e7e3fffc001b003ff80007fe020],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffff],
pack [0x20000000000000000000000000000000080000000000000000000000000000000],
rows[49]?.getD 0,
rows[50]?.getD 0,
rows[51]?.getD 0,
rows[52]?.getD 0,
0,
0,
rows[53]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 12 checkpoint [] 7 (launchWindow 79 80) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xe08696e4bef3dc2d916448d228912289624492a4c1192aa429316c8b70b610704ee169c983b22f92aa429317c7f4d2c2e8b4b64a088760bcc0a04d85d1725b92d909624f725b25952248e2448e2489524ab124a6a2b0ac4db25a76246587e6a2b0ac4de57f4d2c2d928221e9da848f4696176db098f691090f98fe08692d5335ba95c6091952248e2448e24895359042c1041ee55b956d62734e9557b4b64b64b6ab65ae244b55ca72e9cd455ca89afca91247122471244a9ad58925351585627ffcdbffd3160875761760103cf6c6dbd5df9fddca6a2b0ac4fdddacf6d517ed8ff5627fbfee557fdb8ed3b57ffd3042a60847eeee9da50fa8fb955ffd0b6a7d,0xbe7f99ced2ad2ad2da5c75c5a33d4cb2d58b62da848de458ec5b16e2286b9147fb6a1237228eb9147711477b167b25db6c263d6ccb0cc3b992c696b6b5091b88a3ad424698e595655d0725945564a088664a1a5295c451d916c16aa44d48b0b6c9748d897b5530947ad22121bb05e605026d1a35ba2b716c8b645b95b26b8912d472dcaa7555472a62bf8c8232246914489144b1226b040310011dc56e2b68e29a68a9e448d2289122896244d6a4c1192aa42931fff2dffa48c10e7b5091e8d2d2ec020769774e1a977041a17a97e086a5639ede7b6cc88027e7b6505fc5f776ac4fff43192aa42931f777e7fe7ddca25ff8dfddab13eac4fff7e6aab0accfff,0x55c0f6ea1aab49090ffeb69931886fc6d96d2eb36db45ba70d4bda96d97796363fb4bb05b22ed5489a916158c55ac8bd96e5d6cf66d96e98a9ec5b4b62d92ddabbff777bd3f4d165b0ba2d03a368196e2ee976b25a5fae2bb175b57656b55df1b7ced5d9e77cf3368e772d9a395da5b8bad9ecdb2d8b64b76aefdf37faafd34596d2e8b2db1855ac8bdb2da5d66db65bc55e2ae5b96f4796ac5b16d4246d2da5a762743962555c8a3f495ec9769c933616846c94110dd4e0d51aa7c8ce3c75c5a33d4cb2d57228ec2d8040d928221b25b73909c3b7babaae07b750db25b73909c3b5eeaeab81edd4355692121ffd4db23310df8d92db6c263eccb40e8db4b697,0x5032d96d2ad2ad2da5c75c5a33d4cb2d58b62da848de458ec5b16e2286b9147fb6a1237228eb9147716e2f7cf7939d90e2db8eaed4246c8716b5091a63965595741c9651559282219928694a5696d1774e1a975d1645516ee592aca72c8716bb3cef9e6e51ceb8af5b57656b55df1b7ced723434975c106857622f65bc55e2ae5b96f4796ac5b16d4246d2da5a762743962555c8a3f495ec9769c933616846c94110d7228eea706a8d5c969f2338f1d7168cf532cb5616c0206c94110d92db9c84e1dbdd5d5703dba86d92db9c84e1daf757],
pack [0xeeafbfcd37ed76bf35f2354d4564d4565589b841945c1241906579afdafd3579efb5f7232b68efc124190657cffdf7bbfbeefcfbadefcaff9ab73f77f7db7edbf55d73efdb7e77ccd435559355585666e12471b24126491de77dcc8e5337f24126491de77fdf79bf77e6f7e577efffdfbcdfddf9bdfddf9bdfbdfeeaf9fb77f7eef79c9d7ccd435559355585666e54e6e5753fb77eddfb6aff6f9fdfe6fcefcefcefcfbd599c249224cecc82493233ae66a1aaac9aaac2b33709238d92093248effcfbfff7beeaf77cdfdb977fffdfffddfaedff9b24126491dfffa67e49ce64e6324ceed7e4195fc104190458ff7757b32f6efffedfa9ddaed90657ff5fe72f,0xf8c5551f8bb8bb8bf17ad0953994c5d6772fcbf6e5df324e797e5f89232e4933ffdb977c9267c4933db977d1957e77f6566d7f9ab69db6dbdfaefcebedcbbedcbbf232af3508240991ca0826b9ddf9bdef73ab98ef6e5df35f95eebd5d78faff9df5df3dded5b9b6ff3bf37bde57fcd5b9fb3ef7eeefd5f9afcd7eb7e6ef56670824c923b524824cc8eb39aaf91aa6a2b26a2b2ac4dc8d4b58e35f6dfb6fd9eafb79fbf2354d4564d4565589b841945c124190657ff3dffedddd5efefdfffbf7bbf9d777ddfd6ebef7d6ebef7ef7eeafafeffffefffee2ce75eff696d7dd7ffe088dffd65c124190657ffebb6abf992cd36b51ff92676088dfdae20022080e3f,0x31754847b73c34ace7ff2b4e9ddecfffb5fbbfef57ed7e925f3bf65f95fd4d35afe6fe57e6bfdd7abaf1f5f3f5cb9aff5fb7bb77d5f5fa9cadf97e6fcbf1bc933bf53b699bfdf3d7e6fe7d77e7fdddfabfa5fc6959cff1bdede3022594667adfd37bbe35ddb799dcebfdbf1ab9df37eaf76efabebf2fc6f24cef8d5768eff7cf5fbbfbebfebb5cb9aff6bf77fdeafd7e7773bb97e5fa72bbb97e5fb72ef8bf17fc2a471c2b1de2499f5ddf95fff6ebfcdedafbbf37bf4ebb73f6fc75f3dbd09739d4d5d777892679bf6e5df77e6f7e57e98e9a75cc5191cb9a0a3bbe57e98e9a75ce146472e6828eee794d35affeaadd9f7b9fff3bf6566d7f9afeef9fe6fcdf,0x577bf5f8bb8bb8bf17ad0953994c5d6772fcbf6e5df324e797e5f89232e4933ffdb977c9267c4933d5fabff1854a3f3aeef12e6fb72ef9d777c25cdcd40098244749009ce73eeb7bdf8f2c733ddfb5fd24be77e4cd2dcf37ffcebe7279d777c6bbb6f3bb1d7fc6f63022594667adfd37bbd3357cf7e5bafbdbd6bbd7e7773bb97e5fa72bbb97e5fb72ef8bf17fc2a471c2b1de2499f5ddfa5fff7cbfd5ff379f75bdf89267a75db9fb735ff1d7cf6f425ce753575ddd5f9d7779f75bdf4bf0e6563ce608e8c5d5211edf4bf0e6563ce7023a],
pack [0xc0041264ae7ac404102eeffbefbbbefbfeee7db6e1936fb66db8e081101098544620384dc2b327b6fb66db8fe5e08220428c102024211818360a0440851608b043a9ae5b1608a0bfbfeffeeeffeffbf9f6fba6cfbef9beeb8a0e1774adcdefbef9beebfdbe082304490d8c7ac10a221411831b5373b1b5373bf3ad1143a0c9108990e1688bfbfeffeeeffeffbf9f3b4b5b8ed62d08b420d5215a71328c11411411a11487eee6df6ddb715b7df6cddc75fdff7ff777ff7fdfcfb7dd367df7cdf75ffb96bf8155116db183152cdcb26249b6cd9b88ecfbef9beeb888dda3b735fb9dfdf35faffff7bffffff7ffeff8288aced8d5c445a8d72bd9bffdeff8293adc,0x1d1630a620620620440d0b6a404332090c4110410a2408a12208821454982289f9042890451262289152cd152cd8e0c6d4dcecd9923b8e7e249c252a821448a9669aa59bcfbedbb6e619fed98f124363389460a52454b34702303d8cd91a22a2383bb46838eed379d9b6a6e778c0c1b05020881088211020810408908221fbb9b6db76cc54df6db3731dc2c11777fdf7dddf7dff773e561235158c44222104540a2420aeeffbefbbbefbfeee7db6e1936fb66db8ffe88bf008800c58214442823060851318312436331243633e32c0042d31964c592499a123a514704f44e223be6bfe03936fb66db8e22366f668d4e24fd8cf88ef9afbe6bff5efbef9beebff,0x86042cb081e6102423fe959124c23f9230230766558c08921b19c6023031246c678c18c08e047b19b23445464c3e381c0220ef9ac2402369736208c11046077cd7eed5b6e6e085008c10a6cd0a34482206203020484798078838dbb8731ff2830210931144f826670431042c2a4c20881df358480401081df35f5625b3278204023042804888c3e381c60460eccab00800c00600802080406208820851220440c0d59842d4a331144fa23e30230120118329a2486c6423022841c091144d0b6a404332090cc451230454b34490d8c8c08a52368ce16c6c70316d8608c08a52368ce35b1b1c0c5b6183cd246c67fdd562e5c67f247046d4dcee381a24088c1183,0x6cd040200600600400c0b68400322080c010040000400002008021004180001f90000100002600011022063826010c10a2410a26000020851262144f3edb6ed99847db643c080908c21100941182303124363334440cc31f8906084220851262289f04cc6086601f8dbb8731ff2830210915586d333490d8cf120700800c00600802080406008020000200400c0d49800d42330000f203e2023010011032120404844c000211811420c103024451342da9010cc824310208512040484440412812447096361810b2c204404128124471a58d],
pack [0xdb34125a46604304683fffbffffbffffbfff6dff79e7fdff7fdea3410c11ee0f32183c7ef0df93ffdff7fdebb0e08210408011df139b041a0115e4208108084046d01921080840fbfeffbfeffbfeffbdb7ddc71df7ddf772840f1bb836e0fdf7ddf772d01e08200436c062e046c19604100104a008104a0081881ca24023b6a08640f1b0cfbfeffbfeffbfeffbdb6d8c36db6210084023beda21ccc98010810810010907fef6fbfeffbd83efbfeeef5fdff7fdff7fdff7fdedbeee38efbeefbb97f6487f86a4a25010010a021a12724940484088f1df7ddf77288880220e88a0415fbb9603fb662fb6db66d9857825131db5a94444088e92842ed98bf849240c,0x1e1bc8c210610610420e1ffdf3afefbeec010046c194741ca008023a0e58d065f91b0651a0ca6d0650a0210a02080041280204c66d006168db40dad48d83285010994043cfb7fdff7f85b7fc6f0db018a36f137bd42808408208207220e5dd22001004102833600c098940106820d008af23f7a087810823411a08408d41ffbdbfffbfff62fbfffbbfd7e3719fffdffffdffffdfffb6fb9cefbee43021811fbfd19f9e7fffbffffbffffbfff6dff79e7fdff7fdebfde67f0f6b66b08d832c082002360cb0010db01890db0189989db341139424b09273f7bda9119edaa32a223f772fe1be7fdff7fdea222102108a3d9a5062a88fddcbf772fc07df7ddf7715f,0xffe3b7fe7de6ef139bfffefdfab9bfa2082002102982086d80c4c1820810da0313800820810440e441cbba41a836040c0200fddc824021b018200801004307eee5fb663b706081008010242102232821021811de27339b06803cdddf639bc578e5ef536832de3bbbc7100477072440841fbb904804411c1fbb97fbb9df938214020040804876836040c1040042053008e0c706208823e5f7600802360ca10420f1fefe2dfe7b36832f79be0823c6d190025421b603147df19f3df1e86f2e1ffdf3afefbeecda0ca0042808436c06282087bd01e2f1bfbfbf0db7f1e82087bd01e2f36fefefc36dfc7bccda0317ff6fbb39317f44004128020604119428801001,0x421040230630630460f1ffff3efffbfec411047cbb47cbda208823e5ed8f2edf91f2ed1e5da6f2ed0821023e3bf1c46c1946c1923e5da360ca6d832f3efff7fffe36fff3bc77c4e6adfccfefd0020810db018933bbc238da36f137bda360ca6d065bc777f8e26c1bcdddf639bc578e5ef50eee0389336c062d0d05008e0c706208823e5f76208823e5da30460f1fffe6ffefb37976ffbbe1823c6f190825ca3be2734de5da3ef8cf9ec683c7a1bcb87ff7cebfbefbb082360ca3be27343047df89f378ffdfff8edff9f43047df89f379bff7]]; let ends := pivots (width 7823) 15 baseCode; let startsPilot := (width 7823) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7823 startsPilot (fun x => ([ pack [0x364481610f1bfbf06200f9260187833f83e0bfe011d709bd241fc47ebff8061d1cf7f81ffffffbcb10082f993dfcd017cc0200e58504ba8160068e921f800031a527800009e004],
pack [0x3fffc1fdfef7efffe23ffffe0183b73fb7e0bfff3ff609fb77ffc47ffff8061dfdfff83feffffbbf70082fd40fbfe014fe0200f5df04f6ff611afa8eef808176ffa790005de03d],
pack [0x38ab016c4ff97e03a03fd7fe0083b439a5e0bffc1d3709ff7407407fbff8020dec55702df3d9fb37600027dd0b7ff017fe0200f55b00feeb601efe8acf800132f7bf90005fe03d],
pack [0xff7c19df9fffbfdc23e3ed80107b72eb6e0b7073fd709bd77fb847cdb60041d1dfef833fe77b0cb7008099d37f4f017ce0200e58f04481e210c9e96f2808067ffbc90004f2039],
pack [0xfbfc0fcfffd1c0fe23f87fe0184341eb6c0b61f2f7309f753e0c40164980600e188802c339f1a7f000000dd3867c0047c00001151000ef42114fc1e308081657b3c90005b2039],
pack [0x7c5c0684d5a93f1e00eb8da0105332032a0970722d108bc27e3c01ce368041c08f8b80db3402a4b0008089138e0400404000001010402802100889212808061ad200000080000],
pack [0x39bb40fdfef6cc6e2035e72600839739010008ff3a20004270dc406b3c980205fd37681fefb8d1b470002644060bb003ba000010de00f47f401a620ced000116029b800016e004],
pack [0x315c41f1b616edfe2201e9260186831795801efb2eb400f353fc440364980610f12b883e2dafd1ce70082f093fdb7017360200f4df04fc7f611e749cf3808147ddbb10005ec03d],
pack [0x64881812309319e420149240084000136a0910005d5088e033c84034490021001c9103018c021f010082e4c348c9003c8020000df04f47f611a661c3c0081550a1c9000132000],
pack [0xabb811cf0a406b7c23e56d80003b5071340280110e20142756f847d9b60000d1c5770234c2741b470082fd407bf3013f20200f48404b87401147a0ced0081767a9f100057c03d],
pack [0x1d7641908168334980302ed8000402398560210e04270107069300605b60001010aec832d058ab7d600021093b7b6014360000f45a00ca8b401c149adf000103f5a300005cc03d],
pack [0x1000000100014400000000000000240620000828090000480000000000000009210000000006400000000000000000000000000000000000000000000000000000000000000000]][x]?).getD 0) (groupPaths 8 (width 7823) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x87fffffffffd5bbffffffffffffbd7fc14ffd2ff947839e7f9fffe279e7f0047f5bfa8007140000000137e0034007fffff802780000073ffe004f3f8000e03f71e4fffffff84b8ffe9270b3bff80203c0186bf0000ffc73ffc1a02018098000300000b8ffdeff9f0000c6000000069ffe00269f8000f7dffffffeffffff182085000000fffffffef5ffffffffffcf8000c6000000069ffe00269f8000f7ddfffffe30410a000001ffffff7ffff0971fe0a7ffafbd40818a000000009f7008a003fffffd2ff947839e7f9fffe279e7f0047c013c0000039fff00279fc000701fb8f27ff3b89f006b87c0003f8e7ff83404822030080200001b8f17ceff00407fd,0xfffffff83fffffffe1ffffffffffffffdbffffffffefffffbffe63fffff8fff87ffffffffffffbed6d7efdffebefff7dc3fffa06fbffbfc7ffffbffb7d7ff17f9e3dffffffe1fffffffffbfffffffffc1ffffeffffffffffe0ffffff72300181e17fffffffffffffe53ffe02063fffbff8020000000083bffffffffffffcc7fffff1fff0ffffffffdfffff7fffbf01031f00400000001077ffe53ff17ffb5b5fbf7ffafbffdf70fffe82beffeff1ffffb7d78bfcf1efffffff0f7fffffffffff7fffffffff83ffffdffffffffffc1fffffe1ce00283dffffffeffff6d7ffff4ffffefd0ffffff7fffffffffffffffffebfffdfffe1ffffffffffffe0ffffffff,0x7ed7ffff4ffffefd0ffffff7fffffffeffff7f7fff87fffff]; let hi := pack [0x7800000000008040000000000004780589002d006a80061806000008618000c0004040080a00000000e88000880080000002080000008c0000410c0000001c0001300000004b00000698c484000000c008410000010020c002040c000368e0000001f0000210020c08220000000096000079140000008200000000000000791420000e3000000011e01000000001070022000000009600007d040000008200000000fa0840001c600000080000560000c48000042100050000000074080204004000002d006a80061806000018218000c0100400000046000021820000000e00009800c0660021040000040418004081b0000de00000003e0008821000001802,0x1e000000000000003c0000000010000040010c000003000780000000000004129281020010100082100005f900000028000040048280008061820000001e00000000040000000003e000000000000000000000008d8b60261e800000000000001ac000000800004000920f3003a58c4000000000000218000006000f000000002000008000400004001241e0c066b188001ac00e8004a4a04080040400208400017d400000060000482804030c10000000f080000000000080000000007c00000000000000000000001c316604c2000000000001280000a000010280000008000000000000000003c00020000c0000000000000000000000,0x1280000a0000102800000080000000000000080003000000]; let ij := (mergePlanes (inflate 4291 2872 (minus lo hi) (lookup2 2872 7 282 8 [ pack [0x6],
pack [0x7],
pack [0x78],
pack [0x7f],
pack [0x1d],
pack [0x5a],
pack [0x10],
pack [0x6f]] [ pack [0x8c],
pack [0x48],
pack [0x33],
pack [0xff],
pack [0x81],
pack [0x82],
pack [0xa0],
pack [0x4d]] [ pack [0xc51fb2141409d7dda00815896d000a1100fe014202088822080000040020444427435a08028410107ec02e7260071f198f5f79c9617600001e29f3040a803400c0000002264494141024a022644a505040494088000fc508a00fb0901047f886e3d2be957fbc10010028040000052424205ff88a491244412490800009111082e4f769dc4000040000bffffdffa00f5dfbfbfa6efdabbf6f7fffdee7775dffb77d5ddf5ffdffa898577f82f351b3ef815e444ff07bffbdddeddc2ffb7b02a44524fca0041ffffffbffdbd83fdeeef6ee12a44524fc400830affea2617ffdfb7bfffef73b9007aefdfdfd377ed5d77feddf5777ffeaf645b3fc0af1293ffc14fe,0xfd1fe21b8f4afa55fef0400400f61102157fe2292449110492420000244442001000001490908020010222210404111044100000000008000110173930038f8cc7afbce590be0000030078abcf98205401a0000004388494141024a043884a505040494088000f],
pack [0xc421fa01415dd80003090b0e700e80010081540404111044100000080040888842656017a000161287e5c18350051f1d8eef7dcdf99f00000fb0fb37ed247b6a7bc0000226492828204940226494a0a080928110000fc4080008312020f8076be3f3bef54043def20002880000080000006ffd14922488824921000000000003e70000423da78800013fffff715ff1e71e1e25bb8f54c498a222fb9fc9e7225dcafbb00000000b2079a90494ae64090282cd90f85d7feffffff79fdffdec4886487e00040fffff5d7effef7ff7fffffbcc4886487e00081000002c81dc4684c54117dcfe6ff8f38f0f12ddc7aa79c89772beec000f18ba64481413664a48251f,0x3e01daf8fcefbd5010f7bc80006220401bff45248922209248400000000000a20000020000000400204444208082220882000007b4f10000202e0c1a8028f8ec777bee7dccf800009ef3ecfc7d9bf6923db40000438892828204940438894a0a080928110000f],
pack [0xf4217fe0000bf00000080a7690000000008200000000000000000000000c000000bca0140000001085fa100c8ff9e0e270088336fe8f80000592fff4080030027fc0000ffff00000000000ffff00000000000000000ff43f0008700000000178fc2cc10a80005ff0000000000000000000048000000000000000000000000002fc00006000000000003ffff80800078eededd8777683bb679d982540878eddbbb4044e0000000bb8574e0017ffe40e001ecdddf0047f6b77db740785c5000004007e00040fffff043c2e283fb5bbedba000004007e00081000002ee0021d7b3cbcc12a040003c776f6ec3bbb41e3b76eed0113800af0ffe47000f367707005fe,0x40005e3f0b3042a00017fc0000e0000000c0000000000000000000000000000000000000000000000600000000000000000000000000000000d080647fcf0713804419bef4dc00009ff164bd7ffa040018000000ffff00000000000ffff00000000000000000f]] [ pack [0x3fffa277ffffc105039dfbfff90041000000009238440860f0000000311021e0000222e],
pack [0x500000000000000ffffe000f23c440860f0fffff8311021e18003a2f],
pack [0x3fbc2000000000051c000400007f8000000000000000000000c00000000000018000000]])) (inflate 4291 491 (minus hi lo) [ pack [0x307edc00105c01bfe08717c001c6df001313200082e01bbf043801e025ff3c1c040005d7f001017e7c7f8fc3138ff1f862b6020fe6638017fc1047e01],
pack [0x7527e0e9ff3ffeda401f18b7800000e80000126ff9ffeda440f8c7a9cf87ffffffebdbf7d7f83860001fffffffa3fffffff4bff5efffffefdfff8600040],
pack [0xae7e00800d85d210003e1481008280801cc000000c2e01000640801cfc2000f7c8693b455382800000200301800400c0608e84b5001fbdfb16768181fe],
pack [0x181f1400000000bfe006004e81d7173a134d000000000bbf00300030380000000000002000000000000000001c0000000100000000000000000000000],
pack [0x753f9917d802832407e0830071082917c420a10ec01412407f041ba87f400000001024080807d6fe818000000040000000084008100000102000efb81be],
pack [0x1798162725012407e0834871082817c420a191392812403f0418002f6000c083796c4a0807c79e89e1804024f03002019e41bcb0180430680079b89bf],
pack [0xad066e800d87cdff81f7cb7cef7d6e83bdf5f6006c3edbf80fbe457a09fff3f7c8693b5f7f829017e7e7fbfdb0fcffdfe63be414fe7fbcf97ff1047e41],
pack [0x7feffffdfffffffbffffffff8ef7d7ff3bdf5effffffffffffffffffdfbfffffffebdbf7f7f83861761fffffffbffffffff5bff5efffffefdfff8647640]])); let yx := (inflate 4291 491 (minus hi lo) [ pack [0xa87beea00d875f44013027fb3883eebce20fef006c3bf4400e010548fcfff3f7892b7bdcfffef9ffffe7fbfdb47cffdfe6a7e495fe7fb5fb7ff79fffff],
pack [0x75704015ff278a0bbfecfd804c77c01431df010ff93c40bbff1fefab603000c087694842300010600001804024b83002019581b4a01804a048008600000],
pack [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x801000000000000000000000001000000000000000000000000001000000000040000000000000000000000000000000000020000000000000000000],
pack [0x140000000b000c18800c77c01431df0000000000b00018c4000000000000040000000000000000000000000000000000020000000000000000000],
pack [0xac8793c00d00c0bffec7c800077c13f01df0000068060bfbf1be4579018000c180400002000000000000000000c0000000100020000630000000000000],
pack [0x7fb7a63fffff872f401f9bc873fff83cc5ffb39fffbeb2f4401cdffce04a00fffbfbfffb088ffffef9e7bff3fce43002019e77bcb01867307964ffb89bf],
pack [0x75381903ff278324000083487d082903f420a19ff93c124040041ba8706000c0877d6c4a1807d7fe89e1804024f03002019ec1beb01804b06800ffb89bf]]); Veto.mk 4291 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x39c,0x39c,0x3cc03,0x30f9c],[0x30fff,0x42,0x42,0x3ff9c],[0x30f9c,0x3ffff,0x30f9c,0x0],[0x3fc21,0x30c21,0x39c,0x3ffde],[0x0,0x3fc42,0x20,0x3ffde],[0x21,0x39c,0xf3ff,0x3fc42],[0x0,0x3ffde,0x3fc63,0x3bd]] [5, 17, 67, 93, 99]) (let caps := (lookup2 910 7 96 10 [ pack [0x62],
pack [0x3b],
pack [0x4c],
pack [0x7f],
pack [0x0],
pack [0x0],
pack [0x30],
pack [0x0],
pack [0x30],
pack [0x0]] [ pack [0x194],
pack [0x206],
pack [0x89],
pack [0x19f],
pack [0x2c0],
pack [0x2de],
pack [0x2c],
pack [0xc1],
pack [0xff],
pack [0x280]] [ pack [0x4eb056faa17f1f2a4be1b53f8f9525f13c35bea440edff88d1fbfff98524d520fccfff00e23647f346f0602cf000610779aad713e72c00c3fff831505540fe46c35c089dfffc105456a0ff3620f60486e1f7fff313452a41f8f7113afff0101f647f274f0002883bcd56e84afe60420b660],
pack [0x206921732007fe7400000413ff3a0000040a5cc80042cff70c1affffc4a532ae0f883fffe1dc807c10000005100009c000640080008c00003ffff4a0daa80f842e0200800ffffadaa8140fc163100000001fffff88caa55c1f026e1385fffefc0807c0100000560003200101401000014080],
pack [0x1d7f5d6be0000470000000140238000000075af800bbfee00fff20000020102a0fffe00801c0007ffff000000000000000000000000000000000500050000ffffdc000800000285000000ffffee00000000e4000004020541fffc01ffe008e000007ffff0000000000000000000000000000]] [ pack [0x9904639b71043ce059641687],
pack [0x860898905e02261c66880f44],
pack [0xe6c01cfb0100000000640000],
pack [0x100400000000000300000000]]); let marked := pack [0x100000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 910 [caps.take 5,caps.drop 5] (inflate 910 721 (pack [0x3fbeff9ffff80b9bfffffbec05cdfffffbffe7fffffdf4cfffff60007fdfefd7f07fe007fe3fff8ffffffffaeffff63fff9bff7fff73ffffc0002fffaffffdfffffdfffff00017affffffbffffefffffffecc000ffbfdfafe0ffdffffe0071fffff8ffffffffa9fffcdffefebfeffffebf7f]) [ pack [0x7ff86efefffff787a429a42acad412362ff8bff7fffeebffd9efeffe7ffffff61422c3599f5fd42e6b7bed7b1ee7edf9baf75f77fd90fff0001a35a0270ffc1e4efffd5dd5f8023007f00041f603d2fdffe9cdf9ee437f913f9e],
pack [0x1ffffffffff59cc7cfff7dfdfffffffffffffefffffe7fdfff7ffffffffbfbffffffdfdfffdffffffbfff7fe6fbbfffff6fdfffebb7ffdffbffff7efffdfdbbffbb9bfff7efbfffbfffffffffefffec67f5fffffebdfff87eefef],
pack [0x1fa47890383ffffbfbf3ffff7f7ff192587e53c2be4fffefedeb7fb6eef59efffebdfbfbfefffffdffdfe53f6efff7ee7fdeee7f9f3ffffeff71eef677dcf99de6ffffbfb7cfbe271e6ddbf7a7fbfdbf7bffff77ffcfdbd1dbfbe],
pack [0x1ffffffffffbe7bf750f9e4be5a0fffffffffffdfdfffff2dbf7f1ffdd3effb087cffe35f7ff83ebe63cffe1f7fffdfffdfffbcffffce7dfffffdffdfd7ffe7f1fffcb7fefbe7fdefffbff4d7fc6a3ffbfe1efae7cfe7c7f7fc79],
pack [0x1fd331d9b56be7bff5bfffff5752afffffe7ff02060bf57ff7ef1fc0783c7c18febcfbfbeffa7fbf9f48df3ddef007f07a6a1e29df87ff6de7fffd7fbfaffeee5ffffffaffffffffffbeffffffffdbffe7ff77aa7dbbfefefd479],
pack [0x1cb803fe5fbe7b8700f9e4b0500007fe3e1298f629f9d3a1ff782413d3e6d8887cec835f77e46ea862c5ff5d7d20e38fa6356e9ff9586e320c7a31ba773fee81d7e6874ff3c4c797097054c5b26236fbdf1998a1c7636ff36419],
pack [0x1c047f80123418c78ff361b4faffff80141c16f7f72e0f0f2c9cde3807fbf1dff97337cb9b867e7759ffe7ca298f870f7779ddf808777c70f87bbbceef9043bbf9b83cbc3273efbfb900e1fefc7f7e566e1f99ddc3dfdd06e5be6],
pack [0x1c3fffe64ab59c46ceff79f4dedfffcc8d1cfffffbffffffffffefffffffffefffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdffffffffffbfffffffffffffff7ffffffffff],
pack [0x1ffffffffffffffffdbfffffffedffffffffffffffbfeeffff9effff77fffdff797325a599a47d425cb7bedbb9bdfdffe5ddbb9eb36ef5dfdfff5eeddcdf9b37bbffbffbfefbfffffdfefdffff7fded6e69f1589d1bbff6eed351],
pack [0x1fffc87ffdee29ad87fee292b8bf90fffbfff8fdddfc62d2db16f1ffffcbab77197353ee7cadfddd7dd720376eef6edd9bab55f568d10f6df6eebd5bafab46ea7b318b4b6eba7fdeeffffffbeaddc6d1f2bf7775f70bcad1dabb7],
pack [0x13fffffffffefbfbbbffefbf7b7ffffffff3fffabbf7fffffe696fffffc596effebddfde6e5bbebdbbcb592edeffffff8f96eff7e4bbfffffffc6cb77fef25dfe4dffffff9c5bfe5dffffff3a5bbfdb9d96efa77af65a1b992fef],
pack [0x12d247e6d7dfff7ffff1ffffffff8f4db7b38c7881fab57576690ffbbbc18247fefdffda065383bffbfffbcab935b9778594ab9ff7aef9975bbc4ca55cffbd57f62ad5d5d94583c4c3f7eef2a0997d381940eeffebffed2eeffee],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 910 2 (marked) [ pack [0x0],
pack [0x3],
pack [0x0],
pack [0x0]]),(inflate 910 2 (marked) [ pack [0x0],
pack [0x3],
pack [0x3],
pack [0x0]])] (inflate 910 2 (marked) [ pack [0x2],
pack [0x3],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x75b24476cb095ae89f9d3690876a6421eb8b48e2489535fff3f625dd13fffa682351bfffbdefefbbbffbbdfeffefe7fbfab50d890ac484ab48152055715290124956a6210d53210d5d2d2ce2a444926505a451244893ffa54c89bffdea3ffbff5715182114956a71445aa7288b5436242b1212ad20548152c74b3898312299416914491224f634ca4effffd4b7fefffeae8abd5ab56ad717ab56ae244aa93e711948c182dd954a3a51db1a157fcfff58a348d175fd37951ef4d3468a8e8bf4d8ffde6dffa232918305bab527f3a7d288bb539445e94749877ce72c84ed8d0ab4a3ac51a468bafeaf951eea4fffffd3445a96fffbdeeffeef7fef77fecfff7bf7,0x1f6a18cb0cd0dda2fbae1a96dae1a95ff5ef56ad96ad5abf6ff4d37ffea7f68baf7ab56cb56ad5fb7fa69bfff2bfeeb86a5b6b86a57ffda8632c3343764bd0aba2ad2ffbe5bfd5ead5ab571225549eb8248640886ecaab56ad717ae2d716d9612bfd23892254d7fcfff3bd8977a6ad5e2c469fa092190221bae2d3305be],
pack [0xe568acdbeb5beef3db39a525cdbb7173bb9b255495262effe7a44d6c337ffefa77dbffffffffffffffffffffffffab1ffefd2f8a5bc52eefcab72addfbdad966dddfb74b9ddb8b9ddc6eebcead2b34f4259a8acab13bff8d6d19bffffb7fffffdfbd9cb65dddfb7a6e7bb78dcf74be296f14bbbf2adcab7297baf39a6acb3d0966a2b2ac4ef4b6d2cefffff6ffffffffbfbeff7efdfbf7beefdfbd599c926ef5bce26ccbb7dfcabe5def9b5fbfdeff351595626efdbb065b7df7cf9aeedffcdafffe7dffeb79c4d9976eb9f76736a4dceddbc6e7b957caeedbc69955b7cdafdcab9a8acab1377ced065b62cefffff7d6fedffffffffffffffffffffe647fffff,0x1fceb7ad56bdbf7bfe7badefe7badeeffdbfdfbfdfbf7efbbffdf7fffeb7fdefedfefdfefdfbf7ddffefbffff3bff9eeb7bf9eeb7bbfff6fd6f4d6eefceff3efefad6fffe7bff7fbf7efdeacce4936fa7653162cdbefefdfbf7beee6f7777d6b7dfc95525498bbfdeff7d9135befbf7eecefbfe9d94c58b36ee6f356d6d],
pack [0x34b3d53e6928f8a88f8d16f2a3e22ca8e2a9effeefbf9ffff2ff74ff59fff04122111fff18e7c7111ff11cfe7fe7e6f9f81044c18660c381010c04303cfa7dba3f0222e54711654715a70470967dd73f53f7df77ddcfffb4ffacfff8c23ff9ff03cfb7fbb3f022d7d5ce2d7ab9c3535699ab4e04553154c5edc11c35bf77cff6fdffddf7f3ff6fff7bffff85a3fe7ffe04081c0810204553810207eee66d9f3353ddd3b67cc31768b379b6b3ffebffffffefffdfff5fffb7e082142d9aabf1b59f8dcb5f86a7bba76cf8d72df9addfab9f16bd5ce2ed1595fc6d6fae7cdb59f176fffff7ffefffb7ffb7ff7bffff820d50b47ff18c47fc473fe733ffdbfe31f3,0x1e04020042040c60781024226102423ff0cb0204c204081dcbe0833fffcdf18186581026102040ee5f0419fff49fe0409089840908fff85508418c1831c186810224a3f1d117c0e0408103f77336ce9921cec99a3e618102045538aa4513cd251fffbffbbefe7ffebff2ffdd3f04285a24441f84873b2668f8aa42304fe],
pack [0x32dff3ae64e6b81e67ccdbfe7ae19f9e6065ffbfeffbdbffd87bf2bbccfff043da0d1fff18e7c7111ff11cfe7fe790a9f810d4d7b66bdb81176c5db03cf96ff9b70219fcf30cfcf3039786785bffcf9fdbfffff7ffefff72bbe67ff8c1bff9ff03cf86df8b70210f332610e664c1130e59872e040cb032c061e19e06dff1e7d4fff7fdff7bf30bb921ffff8223fe7ffe04281c08102040c9810207fef67ddc26a7bbb76d6cc301080839818affa1ffefbeefbb9bfc0fdb85e08204084053f00c5f8b243f8d4f776edad80c90f1917e665708733260210349be61b7e35cc0c57010f7df77ddcdfa03db85d921ffff821a90447ff18c47fc473fe733fe02be31f3,0x1e1b7dfe39f3ec1038ef139a6ef139bff0610204c204081ee1e0833ffe60f04083081026102040f70f0419ffee4fe3bc4e69bbc4e6fff828f7b863c7b00080810a139bf1bccfc0e0408103ff7b3eef13dbfdfbf7b6618102040c981940c9cc9cd7fffeffbfef6ffa1fe87efcaf04081191b41f8f6ff7efded81944edadf],
pack [0x200000800020000000020000020010000000000ffc0200008007ff04002011fff18e7c7111ff11cfe7fe78009f810040002000081000400102000000001020000010000010004004000000004018000000003ff0008003ff8c03ff9ff02000000001020000002000000401000080002040010004001001000000001006000000000f0008000ffff8023fe7ffe04081c081020400081020400000008000000000004010008000800003f80ff0000000000fc030000608204080003f0001f88001f80000000000800004000000001000000200100001000000004000010008000000000780100004000ffff820010047ff18c47fc473fe733fe003e31f3,0x1e00000000000c00380000020000000ff00102040204081801e0833ffe00f00080081020102040c00f0419ffe00fe00000080000003ff8000000000030008081020003f18007c0e040810200000004000000000002008102040008004000400001fc0000000003f80fe018000304081000041f800000000008004000008]]; let ends := pivots (width 3049) 31 baseCode; let startsPilot := (width 3049) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3049 startsPilot (fun x => ([ pack [0x1807c0d0008ef46800800017c14267fa000815f06dc00e0078005210806000023038cf800c008000031ff020000400000203de0000147041003e0800004002c012010804004],
pack [0x2980fe8d0008ff4680081801781427ffe000815f077c00a007800521380640802307fff800c00a00403fff830000c02000e7ffe040015f00183f6140003c00ac032012804284],
pack [0x2980fe8d0000ff46800018017c1027fde000815f077400c006800521380640800307f77800c00a00403dff830000c02000e77fe040015f04103b6180003400ac032010804284],
pack [0x980de8d0008ef46800818006414265fe000814f02fc00e0058005210806000023000ff000c00a00401e07030000c0200027e5e040014f04181ee1c0002c00a0030002804284],
pack [0x2800d68c00083a0600081800041023d0e000014e03c4004000800020380440800307f470008008000013c7830000400000e7e7a040015f04182ee1c0003c00a0030002804284],
pack [0x180ce8900086744800818006014004000000144008000600000002008040000210000300000080000000300000040000000040000014200180080c000000020010002800004],
pack [0x298030040000980200001801180005b3600000120578000003000000300040800205ff8800000200403ef8800000802000c4db6000001100003d40000018000c002010004000],
pack [0x298070040000b802000018011c0401ee4000805105a800e007000521380240802107fba800400200402ffa810000802000c39e4040005804083581c0003800ac022012800284],
pack [0xea8100087540800800007c042633a000801a06dc0020038000000000000022067ba800400200402f3a810000802000e4e3a040001504082ee040001c0000000002004000],
pack [0x298092040008c90200081801780427bfa000801b076c00a0078005013006408000039cc8008008000013cc820000400000e7fba040001d0008376140003c008c032010000280],
pack [0x2000ae8900005744800000011c1027adc000811d07b400c006800521380640802107f35800c00a00402dfd830000c02000e77ac040011e04103ba180003400ac032012800284],
pack [0x28006c090008b60480080001641401ce40000155052800a0070005213802408023006bf000400200400e37010000802000039c4000015a0418350140003800ac022012804284],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 3049) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x3fffffffffff8ffe047ffff1ffc08fffffffffffffffcfe23c1af0c909f85fffffffe0003400001200a01ffffe048fbfff87ffffefffe1fffc0003c00006078181fffffd7fff7ffffff6fffc2ffffffbdefffc38d0098c00031187fedfff85ffffff7ffffef7bfff0e3402630000c461fffe23c1af0d10f985ffffff90040a00000802807ffff9f027dfffc3fff8fbfff87fffe0001e0000303c0c0fffffafff]; let hi := pack [0x30013080000600261000000000000000201d42800422f000200000001e00000003edd201e00000c37000001000000000000003c000000079200e26000002800000000001000010000000000000002c064000040e4000200002000000000000000000000b0190000103900001d42800422f00020000006f00000001f748078000040618000000000700000100001e00000003c900713000005000]; let ij := (mergePlanes (inflate 1278 804 (minus lo hi) (lookup2 804 7 174 8 [ pack [0x51],
pack [0x51],
pack [0x2e],
pack [0x7f],
pack [0x16],
pack [0xb],
pack [0x0],
pack [0x7f]] [ pack [0xef],
pack [0x10],
pack [0x6f],
pack [0xff],
pack [0x53],
pack [0x62],
pack [0x44],
pack [0xbf]] [ pack [0x30041bf6cfebffed9fd7f000030041bd0cc7f7e7fd1bb01831cc00003929244307094a423f6f3c6c03bffafbe309396db6787ffb3b7ffbb1f93b5b6d9e1ffed7c6123b7ffbb1f93b3b3efcffa360c1876000018c954823f69292443073cf1b00bffaf],
pack [0x200412e69c2bfdcd3857f0000200413d00c1fff5fe928bd02dccb040225250a2051295053f6f3c400307ffcdf4f4ba824985fffb7f22464dfd84a092617ffedbe9e97f22464dfd8408bffebfd25e8167658201892aa053f625250a2053cf100007fff],
pack [0x412e40c2be5c81857c0000000410003c9f3e5fc00000001cc000024848b1000a420b8800fbe434787f84ff6fcaba6dbac7e00117ffefdfd84e9b6eb1f801fedf9117ffefdfd84c03e7cbf800000076000019a401788004848b1000bef90d187f87]] [ pack [0x11044413d6f7febbcc0fa0001c0f801f5bfdfebbb02],
pack [0xe63b98e0cc0815884c0fda80035f800330025188302],
pack [0x30924245e12c00a2273f02060080060084b002c224ff]])) (inflate 1278 162 (minus hi lo) [ pack [0x1e7bc1fff8102fffb03406a03783f9fc206fffb03],
pack [0x3fffffe2cffbfc37fdffefffff9ff59ffbfc37],
pack [0x29050000003801c00000001a690000c8],
pack [0x1e783e00000c804031402001007c0000190040314],
pack [0x3ffffffff9cfbfffbdf7a6bd37fffffc9f7fffbdf],
pack [0x2184000005e300004e887943c8000602c600004e8],
pack [0x1e7bfffff81cbfffb17786bc37fff9fc197fffb17],
pack [0x1e7bfffffeacfffff37ffffffffffbff59fffff37]])); let yx := (inflate 1278 162 (minus hi lo) [ pack [0x2187c1fffbd37fbf8cb786bc3783fffda6ffbf8cb],
pack [0x1e783e00042c804073487943c87c0002590040734],
pack [0x3ffffffffffffffffffffffffffffffffffffffff],
pack [0x21040000000000000000001208000000],
pack [0x3ffc000007f340004e887943c8000603e680004e8],
pack [0x1e783000001080000040000000600000210000004],
pack [0x3ffe017bc5e3103c4e8bf9c3c8000602c62c004e8],
pack [0x21840e0007ff40407f887943c81c0603fe80407f8]]); Veto.mk 1278 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (Trim.mk 312 [[ pack [0x2cb8e59a0d0737006ea88243df21e8e5e1071ddc96370838eee43966d401dcc02dd072407e3c3d],
pack [0xaebcc61e081ff700f0a8820fff21ede3e1079ddc9f1f083ceee531878407fdc03e107041fe7c3d],
pack [0xd3473be1f7e008ff1f577df000de161c1ef8622361e0f7c3111bcef87bf8023fc3ef8fbe0183c2],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x65abdd7aaafa77f3e7fcabafbf3b497ffdd89d9ef011ff3cf04e085ff847fe4c05fe1fe1ff8307],
pack [0x7dfbfdeffff7efffebfffff9fffffbffe7bffffffeff3cffeffeff7aff7cdf9ffd7bff7f367fff],
pack [0x555a31bd7dbfdfefec3fd77fe7e6fbc4bfefff6cbca5ff5dea648c6fdbffff7efdba3bebfecf2f],
pack [0x69a3fdfffedffeb08fc9ffbfffd923ffffff5fff7efffffbfffaff7fefe7fbe311d5ddfffff8d4],
pack [0x79d8217cbfdf978c0e1fc7ffc3c6ba813fe7fe05ceffefe6fdfef75fadffbff3fcfffdd7fffdf9],
pack [0x69a0845ea0ddb080021d00bc88c22ab3ab37cf15729d59bc78ca21170c4762c0007e0581999105],
pack [0x1c7b78a35f252b7f61e2ff42513df05fc407e1eb84fe203f0f3cde28f7b84cbfec01fa7e4226fe],
pack [0x5d7bfdfff7fffdffefff7dfffefffbfffffffffffefffffffffeff7f7ffff7fffdffefbffdffff],
pack [0x7dfbddf3cf7a777fefe2ebcf3b3dd3ffe7bf7fff7eff3cfbeffaf77cf79f9dfffdc5fe75e776fa],
pack [0x3cf3fdcbedf26effefffbae9bf3fd03fd4d89193c2fea6e69d9eff72dedc9bbff9fff75d367ffa],
pack [0x145bfdb5552add7fee2155556ee07bfc9af8b370bee4d7c59a84ff6d53bbb57ffdc02aaaaddc0f],
pack [0x75d021fcb3e599cf0fff3cf0dcffdbec7b786efe7e63dbc377f2087f3979665cc1ffe79e19bffb],
pack [0x79ebfdcbffe52aff6fdefff2d1dfba147fff6eefe0a3ffdb777eff72fff84abfedffdffe5ba3f7],
pack [0x7dfbfdffffffffffeffffffffffffbfffffffffffefffffffffeff7ffffffffffdffffffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x37fbfefef910ddfff77fffffa46dddffffeffffffc90fffffffffffe487fffffffffbfbe44377f77fffffff48dbbbfff7fffffff],
pack [0x3ffffffffb4abffffffffffff35ffffffffffffffd8afffffffffffec57ffffffffffffed2affffffffffffe6bffffffffffffff],
pack [0x23f1fc7c783178fff33fffff8cb888ffffe7fffffc317fffffffffff3abfffffffff1f1f2d5e3f33fffffff197111fff3fffffff],
pack [0x23f1fc7c7ef778fff33fffffddb888ffffe7ffffff777ffffffffffe99bfffffffff1f1e9cde3f33fffffffbb7111fff3fffffff],
pack [0x23f1fc7c780018fff33fffff800888ffffe7fffffc007ffffffffffe003fffffffff1f1e00063f33fffffff001111fff3fffffff]]; let ends := pivots (width 414) 31 baseCode; let startsPilot := (width 414) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 9 414 startsPilot (fun x => ([ pack [0x820420800a00000780001000000000000000002000000000845040000000000000000000],
pack [0x820002800a00000780001000000800000000002000000000005050000000780040000000],
pack [0x820422800800000500000000000800000000002000000000845040000000500000000000],
pack [0x820420000a00000280001000000000000000000000000000840050000000280040000000],
pack [0x820422800800000000000000000800000000000000000000841050000000780040000000],
pack [0x820000000a00000280001000000000000000000000000000000050000000280040000000],
pack [0x2000000000500000000000800000000002000000000004000000000500000000000],
pack [0x820422800a00000780001000000800000000002000000000845050000000780040000000],
pack [0x422800200000580001000000800000000002000000000845010000000580040000000],
pack [0x2800a00000780001000000800000000002000000000005050000000780040000000],
pack [0x820422800000000700000000000800000000002000000000845000000000700000000000],
pack [0x820422800a00000780001000000800000000002000000000845050000000780040000000],
pack [0x420000a00000080001000000000000000000000000000840050000000080040000000],
pack [0x0]][x]?).getD 0) (groupPaths 4 (width 414) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x3ffff]; let hi := pack [0x0]; Veto.mk 18 [(inflate 18 18 (lo) [ pack [0x176bb],
pack [0x4623],
pack [0x3b9dc],
pack [0x3ffff]]),(inflate 18 18 (lo) [ pack [0x28944],
pack [0xce67],
pack [0x13098],
pack [0x3ffff]]),[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 12 (unpack 12 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H31
namespace LaneCover.Pivot.Shores.H31
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 79 80) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H31

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 21206401024 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 21474836480 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 79 80) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H31.gone occ
