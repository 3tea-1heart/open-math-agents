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
namespace LaneCover.Pivot.Shores.H32
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x574e53ae553ae53975729d729cba5],
pack [0x712449049c90491247da48248923e],
pack [0x7324c9249492499266fa4924c9337],
pack [0x4cdb36db636db66d9801b6db36cc0]]; let ends := pivots (width 115) 15 baseCode; let startsPilot := (width 115) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 115 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 115) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0xffd01eed004000041dffbffddbf7]; let hi := pack [0x64006cc00ed4009241c0000002400]; Veto.mk 115 [(inflate 115 62 (lo) [ pack [0x3ffffff3fffffff8],
pack [0x2ffcfe0fffffffff],
pack [0x2ffcfe0fffffffff],
pack [0x0]]),(inflate 115 62 (lo) [ pack [0x10a305942802020a],
pack [0x15a355fd68122a7f],
pack [0x1007ebf0000075a0],
pack [0x0]]),(inflate 115 8 (hi &&& lo) [ pack [0xff],
pack [0x6],
pack [0xff],
pack [0x0]]),(inflate 115 8 (hi &&& lo) [ pack [0x2],
pack [0x6],
pack [0x48],
pack [0x0]])] (minus hi lo) [[0x14598,0x1d7dc,0x2823,0x0],[0x1ffff,0x0,0x0,0x0],[0x2022,0x2823,0x187c0,0x0],[0x821,0x2823,0x503c,0x0],[0x92c4,0x1d7dc,0x280,0x0],[0x1ff7f,0x1d7dc,0x1fd7f,0x0],[0x1ffdf,0x2823,0x1ffdf,0x0]] [67, 99, 120, 129, 143, 157]) (Trim.mk 36 [[ pack [0xffe927508],
pack [0x3f64180],
pack [0xffff67588],
pack [0xffc09be78],
pack [0xffc003408]],[ pack [0xffe92750f],
pack [0x3f64186],
pack [0xffff6758f],
pack [0xffc09be79],
pack [0xffc003409]]] (inflate 36 21 (pack [0x3ffcbf6]) [ pack [0x1fffdf],
pack [0x1fffff],
pack [0x1fdfff],
pack [0x1effff],
pack [0x1dffff],
pack [0x56fdd],
pack [0x12ddbe],
pack [0x1fffff]]) [[],[]] [])),
(let baseCode := [ pack [0x68b12c51a2c51a468b89628d23452c5654ab4589628d1628d2345c4b14691a295092a84b97d325c51352d5574ad16258a348968b12c51a44b4589628d225a2c4b146912d16258a34897555d52e8b2594e2c51a468b],
pack [0x666a1aaac9aaac2b33f8d5561599f8c098773350d5564d5561599fc6aab0accffcbff97eb265169c44679c4473ccd435559fbe66a1aaacfdf3350d5567ef99a86aab3f7ccd435559fbe711199e66834a49aaac2b33],
pack [0x622088208082088222a841044111390491ef1104410404104411154208220889c5b38b4ec36175906646906662c44110410a9e2208820854f110441042a788822082153c44110410a9c41999762211084082088222],
pack [0x5ddf77df777df77ddc53befbbeee4e1b6e02eefbbefbbbefbbeee29df7ddf77248449093049e88e199b8e1999cbbbeefbee525ddf77df7292eefbbefb949777ddf7dca4bbbeefbee5258666605ddeef7b77df77ddc]]; let ends := pivots (width 679) 15 baseCode; let startsPilot := (width 679) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 679 startsPilot (fun x => ([ pack [0xd82],
pack [0x2382],
pack [0x2682],
pack [0x2900],
pack [0xe00],
pack [0xc00],
pack [0x2382],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 679) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x3ffeae38c0000800014ffffff7bb7dfffffcdffff8830c10663dffffbffffffffffffffffffffffffdebd0ccf7d43d8bf33decdee74327781d8bfffbff97fff208204532]; let hi := pack [0x10000000000800000000000000000000000830c0830c10660000000000000000010000100004000981c00847001c09301ce0d2870024601c0a100f0002084208204532]; Veto.mk 542 [(inflate 542 369 (lo) [ pack [0x6063500000000118230410000cdb4776c90000080e5101c400011cc201400000843],
pack [0x1800000007000000041863fff000000003ffffff10000ddbf776df80e3f80e7f1dcfc71f1cf201c004109ff],
pack [0x800380000000700000000000000f000000003ffffff00000cdbf736df0001b0002c0001a006803000000000000],
pack [0x1ff7ffc7fffffff8fffffffbe79c000ffffffffc000000effff2240889204f1c01f180e23018e0630dfe3ffbef600]]),(inflate 542 369 (lo) [ pack [0x144020800810051901005810190003001901078400ef5b824f1000376de4011101004020080820016a6c2c003400],
pack [0x1544521820812ed790105d83659000f06590fffbffffffb824fddbf776df4311b0702c220180860036aeeec36b400],
pack [0x4edc000015d28b017800b820c0000000130040801003000c3040cc121020c00418000300060030a50c00a84200],
pack [0x8002000000000000000041863ff000000000000000000000000000000b0e24e0e531dce67199cc0000004109ff]]),(inflate 542 77 (hi &&& lo) [ pack [0x1fffffffffffffffffff],
pack [0x4000],
pack [0x1fffffffffffffffffff],
pack [0x0]]),(inflate 542 77 (hi &&& lo) [ pack [0x15],
pack [0x4015],
pack [0x1f8e0e0480810003f],
pack [0x0]])] (minus hi lo) [[0x0,0x1,0x0,0x0],[0x1,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x1,0x0],[0x1,0x1,0x0,0x0],[0x0,0x0,0x0,0x1],[0x1,0x0,0x1,0x0]] [99]) (Trim.mk 172 [[ pack [0xffea9246855f0fc3b883f7fffffffffffffc0000000],
pack [0x1fd7538440003ff86680000000000000000000000],
pack [0xffffd753844707fff86697fffffffffffffc0000000],
pack [0xffe028ac7bbf0fc0079977fffffffffffffc0000000],
pack [0xffe00000000707c0000017fffffffffffffc0000000]],[ pack [0xffea9246855f7fc3b883f7ffffffffffffffc35a20b],
pack [0x1fd7538440003ff86680000000000000003f7a1aa],
pack [0xffffd753844717fff86697ffffffffffffffff7a1aa],
pack [0xffe028ac7bbfffc007997fffffffffffffffc085e55],
pack [0xffe00000000717c0000017ffffffffffffffc000000]]] (inflate 172 90 (pack [0x1ffffffff8e83fffffe8000000000000003ffffff]) [ pack [0x3ffffdfffffffe65ffffe55],
pack [0x3ffffffffffffffffffffff],
pack [0x3ff55fff7ffeffffffdffff],
pack [0x3d5fdff7ffeffffffbfffff],
pack [0x37ffffffff9ddfefe7bdfdf],
pack [0x1269acdbbf111a6584a5a55],
pack [0x9555ab7774ab75fd25376b],
pack [0x4b2f96eff266ebfc9ceebf],
pack [0x3ffffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xe53ae553ae539752e9ca75caa75ca72e9d5553070d74e53ae5538e5ae9ca75ca72d2e87468d4ba7174e53ae5538e5d4ba7174e53ae5538e5d4ba7174e53ae5355527314594935d394eb954e396aa729c7294984e1616a5d38ba729d72a9c72d26a5d38ba729d72a9c72ea5d38ba729d7298a2a59aaaa660e0ea5d38ba729d72a9c72e9c72a52d26a5d38ba729d72a9c72ea5d38ba729d729aaaa670752e9c5d394eb954e396ba729d729cb4b0e8d1a974e2e9ca75caa71cbd5b96e3b54e39752e9c5d394eb94d5549cc5165309d4ba7174e53ae5538e5aa9ca71ca5249c2c2d4ba7174e53ae5538e5a4eadcb71daa71cba974e2e9ca75ca628a966aaa998e739,0x523cb4d218d4ba7174e53ae52e9ca75caa75ca72eb4e2e9ca75caa75ca72e8e5c5158a9628ac54b52e9c5d394eb94ba729d72a9d729cbad38ba729d72a9d729cba39755531a355531a352e9c5d394eb94ba729d72a9d729cbad38ba729d72a9d729cba39689e599b4e52587ca4b0f94961eb8a56251c52b128ea5d38ba729d72974e53ae553ae53975a7174e53ae553ae5397472ea5d38ba729d72974e53ae553ae53975a7174e53ae553ae5397472ea5d38ba729d72974],
pack [0xbb6fb636fb6edb91db76df6c6df6ddb73fddf957bcedbb6fb6ffdff9db66df6dfbfbcde6cdce76d8edbb6fb6ffdffce76d8edbb6fb6ffdffce76d8edbb6fb6a711d27f77cddf3b6edbedbff7fe76d9b7db7ef37cdcde73b6c76ddb7db7fefffbe73b6c76ddb7db7feffe73b6c76ddb7db5388d33fbbf2c5c5e73b6c76ddb7db7feffdb6db77bfbe73b6c76ddb7db7feffe73b6c76ddb7db5fbbf2d5f39db63b6edbedbff7fe76d9b7db7efefbcd9b9cedb1db76df6dffbffbbecfbefbff7ff39db63b6edbeda9c4749fddf36afce76d8edbb6fb6ffdff9db66df6dfbef9b9bce76d8edbb6fb6ffdfff7ddf67df7dffbff9cedb1db76df6d4e234cfeefcb1ce73,0x76f599b4abce76d8edbb6fb69db76df6c6df6ddb73ff1db76df6c6df6ddb73ff9c47573ce23ab9f39db63b6edbeda76ddb7db1b7db76dcffc76ddb7db1b7db76dcffe711eace711eacf39db63b6edbeda76ddb7db1b7db76dcffc76ddb7db1b7db76dcfff9fcd1339cc092f98125f3024bcf189d4e78c4ea73e73b6c76ddb7db4edbb6fb636fb6edb9ff8edbb6fb636fb6edb9ffe73b6c76ddb7db4edbb6fb636fb6edb9ff8edbb6fb636fb6edb9ffe73b6c76ddb7db4ed],
pack [0x8020080200802004010040100401004110661352c200802004904984010040020c0c964c9c210042008020049049c210042008020049049c210042008020024198224190c97080200801241261004010008325c9c9e108021004010024824c0e108021004010024824e1080210040100120c83120cc249c9e108021004010024824c0100040c0e108021004010024824e1080210040100120cc2597084010802008012412610040100083032c99384200840100400920938882208212412708401080200800906608906432cbc21004200802004904984010040020cb9393c21004200802004904981c44110410920938420084010040048320c48330924290,0x4676181189c210042008020004010040100401004124040100401004010040499064061c832030f084010802008001004010040100401049010040100401004010126419808641980870840108020080010040100401004010490100401004010040101263b80222080491d00923a012474920901c390480e1e10802100401000200802008020080209202008020080200802024e10802100401000200802008020080209202008020080200802024e1080210040100020],
pack [0xf7fdff7fdff7fde7bfeffbfeffbfeffbd6199e8917dff7fdff36db6fbfeffbfedb5b70b870bdeffbdff7fdff36db6bdeffbdff7fdff36db6bdeffbdff7fdff38667db866f289f7fdff7fcdb6dbeffbfeffb6dc270705ef7fdeffbfeff9b6db5b5ef7fdeffbfeff9b6db5ef7fdeffbfeff9c337cdc333d70705ef7fdeffbfeff9b6db7feffb5b5b5ef7fdeffbfeff9b6db5ef7fdeffbfeff9c333d60af7bfef7fdff7fcdb6dbeffbfeffb6d6d170e17bdff7bfeffbfe6db6d777ddf7dcdb6daf7bfef7fdff7fce199f6e19bcb04bdeffbdff7fdff36db6fbfeffbfedb44e0e0bdeffbdff7fdff36db6b6bbbeefbee6db6d7bdff7bfeffbfe70cdf370ccf5c731c,0x411827ee74bdeffbdff7fdff7bfeffbfeffbfeffbcdb7bfeffbfeffbfeffbdb6e19bf9c70cdfce2f7bfef7fdff7fdeffbfeffbfeffbfef36deffbfeffbfeffbfef6db8667f738667f72f7bfef7fdff7fdeffbfeffbfeffbfef36deffbfeffbfeffbfef6da00f1dddeb1b6c1636d82c6db071c36fe38e1b7f1c5ef7fdeffbfeffbdff7fdff7fdff7fde6dbdff7fdff7fdff7fdedb5ef7fdeffbfeffbdff7fdff7fdff7fde6dbdff7fdff7fdff7fdedb5ef7fdeffbfeffbdf]]; let ends := pivots (width 3515) 15 baseCode; let startsPilot := (width 3515) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3515 startsPilot (fun x => ([ pack [0x6df823c63a6191e31d35],
pack [0x36dfe33c73a7999e39d3f],
pack [0x30dfe31c4023898e2011f],
pack [0x261f60203385901019c2f],
pack [0x300003203022199018112],
pack [0x2202022191010110],
pack [0x36dfe11c5385808e29c2f],
pack [0x16c0e11c5385808e29c28],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 3515) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x1ffefffff65c78f20000000000000033ffffdfdff7fbf9ffdffffbfff9ff15a800000000002fffffffffd7fffdffffbfff5e5fb5000000000007ffffffebfffffffeffff7f86ff0be177fffeffff58e781000000000001fffbfbfffffdfc45dd8800000000007ffbfbfffffbe21de38000000000ffcfffffffefffc3e10a009b66116023b6fffd697e95b788aaa025443346beadd9fe10a009b66116023bfff37e2a5afdd44555012a219a35f56ee7fea085004da63003b751155404a88668cadfcffea085004db308b011db7ffad2fd2b6f212025443346beadd9ffea085004db308b011dffe6fc54b5fba909012a219a35f56ee7db6]; let hi := pack [0x100000803060001830800180c000000002020080402002000040002000001008004000000000000000000020000400020000002200001000000000000000000000000807900f0008000000000831800211000808006000404000002038220011200202001800404000004182200110004080000000000000000000c201b64982c001c000002860002085040048a3b4029400206004601b64982c001c0000c018004020180202245d8214a001018010630099240001e082e08809956488520223001060009120c16000e0000050c0004108246daaa4439400206001003008904c16000e0001803000804021236d4d221ca001018049]; let ij := (mergePlanes (inflate 1969 1073 (minus lo hi) (lookup2 1073 15 8 6 [ pack [0x87b],
pack [0x600],
pack [0x600],
pack [0x79ff],
pack [0x1b10],
pack [0x1fdc],
pack [0x580e],
pack [0x20]] [ pack [0x7],
pack [0xf],
pack [0x33],
pack [0x0],
pack [0x21],
pack [0x33],
pack [0x0],
pack [0x0]] [ pack [0x200092733e000018db0505f39f6d6b0c3e795272050cc94949c20ea5870e21a800650348db41800ebffedfbdfea033e819e36f00031b8686f9e7fe0018f8686fb9ff8003f1a37dc58117181b1a116034063f27f1339fbc6073b7b9ca29c0fc9fc4cf3b478c6607e4ff9e78878c0d8c22c0680c64fe2673fd1e3039ef7394538193f899e777],
pack [0x100000a4c06088018acfa003e1b77d493c2ffbf7e275fff96bf1000080000681e9407503600b420148012a2a0e20000000000ec8400077f060733612c0037f0606cd82c006fc301c7c106e40066800503a894d2803ffffb999fff4bfdff3e534a3bcf30037219f29a519e7003720032000a07517a5007ffdf0dcccffe97fbfe7de94779e600],
pack [0x1fea110fc2ee288910036fefe123b65469be23902f3000cc920092000034cf800005000002000021fe20908200201803020180391442314797919200eaed8879791a923aec28e5c8e3a7e0002600280c0000001053ecc63a00993f769c829000414fb30c90400000020a66198040130000180000000a7d98c7d1004c9eed3905200029f661915],
pack [0x1fe00000240058000188000002de01280000046108c0503368006edb5f0000137c961f50f81fe0fdfe4801282a0e0000000000024400001020207e1208000102020784800002081008080f878079bfe12f85f006000000041e00d48003006c40180000000003c06200c00001fc03c03cdfc25f0be0c0000006200f0061000600d883000000000]] [ pack [0xa9],
pack [0x3],
pack [0xc]])) (inflate 1969 302 (minus hi lo) [ pack [0x2331880d4028d284a50aa000e000000862a0f7d74438c9124948e00e000000086e0f7d158838],
pack [0x2ff7bf5d482bf7bdef7ff898fefbf0ff62a7f7df47fbfffeffffefcfefc4d63f7e7f7d15a9f8],
pack [0x100840a2a75000021080000000050070000000280380200120271230103b2df0918082ea7785],
pack [0x0],
pack [0x1ffffcf3c1d7fffffffffcdff7feffd762bfbff7febfdfbfdffdfdff7fe6ffd7effbfd15feb8],
pack [0x37d0000000000444140000008440a000000000a00000000140222000000a02220000],
pack [0x140000000000a000000000a00000000140000000000a00000000],
pack [0x3fffffffc82ffffffffffbbbebffffff7bbf5fffffffff5ffffffffebfdddffffff5fdddffff]])); let yx := (inflate 1969 302 (minus hi lo) [ pack [0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x3],
pack [0x3fffffffffffffffffffffffe3ffffffffff1fffffffff1ffffffffe3ffffffffff1ffffffff],
pack [0x1c0000000000e000000000e000000001c0000000000e00000000],
pack [0x764000100209d4000080100200020020200003b2020100002ea0100],
pack [0x180000000000c000000000c00000000180000000000c00000003],
pack [0x2007801040068e400c06700399800482401ccc00241680c00018480988000202404c40000810],
pack [0x37d000000000076404010b709d4020089b80202020270200403b25f0100202ea3780]]); Veto.mk 1969 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3,0x3,0x0,0x0],[0x3,0x3,0x3,0x0],[0x1,0x0,0x0,0x3],[0x0,0x3,0x3,0x0],[0x0,0x3,0x0,0x0],[0x3,0x0,0x0,0x0],[0x2,0x0,0x0,0x3]] [157]) (let caps := (lookup2 592 3 99 10 [ pack [0x3],
pack [0x4],
pack [0x1],
pack [0x7],
pack [0x1],
pack [0x3],
pack [0x4],
pack [0x1],
pack [0x7],
pack [0x1]] [ pack [0x4],
pack [0x84],
pack [0xa4],
pack [0x21],
pack [0x0],
pack [0x176],
pack [0x3ae],
pack [0x3c4],
pack [0x7b],
pack [0x40]] [ pack [0x1ffff7ffdfbb100fdfcdfcbcc980dff9bbcf9933f00fff9bf9f3201ffcdf9f32000040104437800000a0000080c0000040100020300000000000100004002800001800020010040007],
pack [0x1f7ba9d6a54490023233236335802246663466bbc00bbc77c78ed000237f7eef01ffbfefbbf7800000a0000080c0000040100020300000000000100004002800001800020010040007]] [ pack [0x111001010300080000d37bbde],
pack [0x511201010209094110c084420],
pack [0x11100002042008000004c6ca5],
pack [0x1c00000003800000]]); let marked := pack [0xa0000000c0000040100000300000000000100000002800001800000010040006]; Trim.mk 592 [caps.take 5,caps.drop 5] (inflate 592 260 (pack [0x1fffffffffff900ffffffffffd80ffffffffffbbf00ffffffffff01fffffffff01fffffffff78000000000000000000000000000000000000000000000000000000000000000000001]) [ pack [0xfffffffffffffffffffffffffffffffffffffffedfbfffffe838777fffffffff3],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xfef7fffffffffffffffffffffffffffffebffffffffffffffffffffffffffffff],
pack [0xdff7fffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffffffffffffffffa23f63f7efffffffffffffffffffe7],
pack [0x8e3038776040e40e8eee401c88e1ddff80072070ee801c838777ffffffffe3],
pack [0xc66d0db76effffffffffffffffffffffe37fffffffffffffffffffffffffffff],
pack [0xffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffe],
pack [0x56b3756ddbbfbdb7db7b77bfb6fbb76ef61eedbedbb77ff6feddbbfff7fdf77e1],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 592 17 (marked) [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]),(inflate 592 17 (marked) [ pack [0x1ffff],
pack [0x0],
pack [0x1ffff],
pack [0x0]])] (inflate 592 17 (marked) [ pack [0x0],
pack [0x1ffff],
pack [0x1f0f],
pack [0x1e0f0],
pack [0x1ffff],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0xae5722b298a354aa50da2c4b1468b14691a2e254d56258e3458e348d56b146aab50d4cb4b8d16698a359cb92b3533521a98a35e6d5b556db556d5b3f2aa9da90d698d16394442ab91a9a4aad56258e3458e348d56b146ad486f36adaab6daab6ad9fb6a93e46934b4b8d163a4e5c95594d2a455549842b89121154a479b56d55b6d55b56cfcaaa74d254949a4f2b915cae45653144a9108134589628d1628d2345c4a9a2c4b1468b14691a2d228951481299293122453144b3122422a94c512f36adaab6daab6ad9f9554e908aa56244a70808a572a42cc55534951484568b12c51a2c51a468b48a25e6d5b556db556d5b3f6d5278a6934989129a4d072a42ac,0x845534589628d1628d2345a4512b72acaea6caea6a9db9554e9a4adcab2ba9b2ba9aa76edaa4f4589628d1628d2345a4512a290268b12c51a2c51a468b895298a254884094c9498912298a25948455298a250857122422a9589129c202295ca44b2aaa692a4527122422a914d2a4a4d2794952e5254b29314e244a69293a0e5225594d2a4ad2a948b6aa9d271224a929349e5722b13134589628d1628d2345c4a92934589628d1628d2345c4a92934589628d1628d2345c954b4589628d1628d2345c4b94a972912a4e24495252a914d2a4a4d2794952c4d26552d252741a48895534a955a551a934a4f533521bcdab6aadb6aadab67e5553a692a4a4d2795c8,0x28a3510c4518971225146a2188a312ea66aaaea8d19d94e9268624e9268624f1225146a2188a312e244a28d443114625a483136a667526ba99aa9aa6a9e3453a488a313a488a313c52aa62c4e9268624e9268624e920c5a488a313a488a313a2692225557458d628d1628d6345ac51ad46b72acaea6caea6a9db9554ed486b72acaea6caea6a9db9554e9a4adcab2ba9b2ba9aa76edaa4f458d628d1628d6345ac51aaad4368b12c51a2c51a468b895298a354a950d4cb4ba99a698a359ca54b2d486a628d4a93c68b486b4c68b1ca2215546a692a552b51c68b486a695252693ca4a97292a594b4ba8ea668d2749ca54ab28c555b95657536575354edcaaa74,0xd24b6a643490da096948ad26b4a446925a296d4cc3521bcb3366278d168d234510d188f9666cc4f1a2ea8d234b13569551ae52548ae5110aa1ba1a46d0d46eaaa54d623904582082063050154b146b89131596269a34d2ac4d68a5e599b313e599b313d554d2a431aea64aad2caab8a2aa658a7a99b5552c69a326aaa8d68a5e599b313e599b313c515a4a4b157aaeda99d949ad24309c68b58a348d228d514b146b891],
pack [0x9cca5666faab71bad2f66559554f9554d5336a7db72acaea7caea6a9dbb556fb9d2f7ef1b0446efaab73992a66419535efaab7aac4b1c6ab1c691aaf6aadce9af3b0446fbcce8e6b7fb8dfbb72acaea7caea6a9dbb556e74d7d56258e3558e348d57f7e9bade371b1b0446fe5cc953d3df78df7f1bad2f20ca95fd8deab12c71aac71a46abdaab7dc6f1b1b8de652b3994accdf556e375a5eccab2aa9f2aa9aa66d4fb6e5595d4f95d4d53b76aadf73a5efde36088ddf556e641952bfb7d55bd56258e3558e348d57b556e74af9dc111bf799a3ce64a99adff71bf73a57db9565753e575354eddaab7aac4b1c6ab1c691aafefd375be371b0446f8df2e64a9e9,0xa57f6ccaf2aa9f2aa9ea66ed55b952348e2548e258953b556fb8de548d2389523896254fdfa6eccaf2aa9f2aa9ea66ed55bee74bd99565553e555354cda9f6faab71b9d2f7ef1b20caefaab733a57f6faab73a5e088d2be770446fde668f3981a67bfee378dc6e088d2be37df78d8dc6f30269cc09a663677c832be3637e5cc0d3d3df78dec6fb1bbeaadc6e0085e36371bcca5663636ccab2aa9f2aa9aa66d4e3636ccab2aa9f2aa9aa66d4e3636ccab2aa9f2aa9aa66ead1accab2aa9f2aa9aa66d4f3034e60698dc010bc6c6e37df78d8dc6f302698dc6eb46c6c6fcbbccecf77de37d8df7e375a6e419535f5589638d5638d2355ed55bee378d8dc6f3295,0x2041c52a11557e00840838a5422aafe254a38e2a99551be312156be312156be00840838a5422aafc010810714a84555f8c0aaf5a4556b6f895289225896a66f8c022aaf8c022aaf8c4e6d7abe312156be312156be302ab8c022aaf8c022aafe6ef33b3df6ccaf2aa9f2aa9ea66ed55b9df952348e2548e258953b556e74d7952348e2548e258953b556fb8de548d2389523896254fdfa6eccaf2aa9f2aa9ea66ed55bee74bd99565553e555354cda9f6faab71b9d2f7ef1b20caefaab73981a6674d7beaadce9b82234d79d82237de67473dfee378dc6e7782234d7efbc6c6e3798134e604d331b1b3bc832bc6fcb981a7a7b9dfca91a4712a4712c4a9daab73,0xf6bf3a30ad5afe85eb48a996f5a454cb7e77e7446aeb5f9a26755f044604011c52b557f344ceabf1aaea8d23595274cd75bcc09a5cef33a394beb6bff3bbfce23cdbd5fd6efdaab692b49d273b5d6fa9db5592b693349e6d6df9dfcd133aafcd133aaf9c47b5d2eacfadd7ff3bdff388e6df57fa9db557256933a4e6badf9dfcd133aafcd133aaf9c476bd2eae7615d69551adbc60a97d6efdaab6adeaa9d9bb5d6f004],
pack [0x890a0e2b05159a2f355112a4a2904a292a4414908c95255482554952606a2b22d355803835624705159521062aed5b7ab0515999aa6aab06aab2accadc76e9bd5a35624b5177122c4a3d1a28c95255482554952606a2b34deaccd5355583555956655392db174783a35624b0c90831151c6d144da3f37776adbad1d1666a9aaac1aaacab32b71db1e8da3a3d1c850712141c560a2b345e6aa225494520945254882921192a4aa904aa92a4c0d45645a6ab00706ac48e0a2b2aed5b75a3828acccd5355583555956656e3b74dd6d1d5892ea2ec4c48418ab1347a345a6eb464a92aa412aa4a9303515999aa6aab06aab2accaa725b62f47835624bd186484188a,0x6eb46225494520945254881a8ac8c95255482554952616e3b63c1a3254955209552549854e4b6225494520945254881a8ac8b4d5444a928a4128a4a91052430515982d355803a376ac7051591a6eb4705159a6eeac4b75b475624ba8bb131009022268f06c160eac4b75b051c6c1c1e0e0124080490234645ddab2f07070c80481111c6d08e8a3a2d1c76e0eac49b4747a390a0e24242225494520945254882934342225494520945254882930302225494520945254880c18222549452094525488292012040240c1d58936060b051c6c1c1e0e0124091e8f060e0e0e19413304471b451d144b47e6f6ed5b7ab3354d5560d55655995b8ed8f46d1d1e8e4283,0x45552a5199a034ac48aaa54a3334069589155545266621d45b28e1d45b28e1cac48aaa54a33340695891554a9466680d4134028499985b252205254952548874133340741333407104900e01d45b28e1d45b28e1d04d0141333407413334070e504cc1146225494520945254881a8ac9128c95255482554952616e3b74dea8c95255482554952616e3b63c1a3254955209552549854e4b6225494520945254881a8ac8b4d5444a928a4128a4a91052430515982d355803a376ac70515910090234deac145669bdab12dead1ab125a8bb891128f06c160a45ab12dea8e360e0f07009204024811a38322ddab2e0e1900902222913464a92aa412aa4a930b71dba,0x861aa6b9443d51225093320b2849990590e354d77447aa0044480e5624565592a51a02c0088901cac49c565594a49903aac8049038545dc48c90821286112883320100b3b56b71db4959264906aab276ace3495b24d9261ab6438d002224070022240710660081808420c2686189a20c900c02e76ace3a92b24dc921d56438d00222407002224071064018180c2054a1266216ca894412b12351595654526206aab2562],
pack [0x6a15f1b3cfbefc1c27bfffdffffdffffdfffbef1fbfeffbfeffbfeffbddf7de1e27be6de1fbb8bcfbef942f9b3b6624f7cfbef777ddf7dddf7ddf771b6db7127bc1fbb856199fdb0360e061fbfeffbfeffbfeffbddf7df893dbbbeefbeeefbeefbb8a49b6c0b81e1c1fbb8502a17cd19041e0c33c0c259db312f30e0dddf77df777df77ddc6db6d0703c1c0e050af8d42be3679f7df8384f7fffbffffbffffbfff7de3f7fdff7fdff7fdff7bbefbc3c4f7cdbc3f77179f7df3b6625e61e7df7bbbeefbeeefbeefbb8db6db8979e07eee12c337f350be6cc0cc1c0c3c4bcfdff7fdff7fdff7fdeefbef777ddf7dddf7ddf7714936d81381e1fbb84e08150be68c,0x4bcc3fffbffffbffffbfff77df7fbfeffbfeffbfeffbcdb6da0f07effbfeffbfeffbfef2926dbfffbffffbffffbfff77df78789effff7ffff7ffff7ffefbc7cfbefe1e27be6dc1db30bcfbefdc4bcc3cfbefc4b3f7725e781fbb84b0cdfcd636fba1983c1f0f83f7725e7c3041f0f0782c6dbeb1b6fbb838276cc13c3c102b1b7d1d041e187061c1e36db783f77078381c0a15f1b8787fffbffffbffffbfff7df8787fffbffffbffffbfff7dfc7c7fffbffffbffffbfff6f1e3fffbffffbffffbfff7dec6df58dbef07eee0f8f87c3041f0f0782c6dbee0703c78787820571ddf44107830e0c3781849bb6624f6eefbbefbbbefbbeee36db68381e0e0702857c,0x8fbefffeeeff8df771f7dfffdddff1beee3efbfffbbbfc586dff1c586dff1c5f771f7dfffdddff1beee3efbfffbbbfe371dff6e6eeef6deffbcffbfeffbfff171dddff171dddff161b7ff1fc586dff1c586dff1c5c77fd71dddff171dddff1015c777d0c3fffbffffbffffbfff77df7e0dfbfeffbfeffbfeffbcdb6db893dfbfeffbfeffbfeffbcdb6da0f07effbfeffbfeffbfef2926dbfffbffffbffffbfff77df78789effff7ffff7ffff7ffefbc7cfbefe1e27be6dc1db30bcfbefd636fbb893df3efbf126fddc93de0fddc2b0ccfed0d83c1f0f8782fddc93d820f8783c1636df58db7ddc1e1c176cc178205636fa3a1e0cfdff7fdff7fdff7fde6db6dc,0x81c6c4cffba7b19bdcdddfedee6eeff6f018d8999fb4f6e3bbbfe2fbb8fbbeefffeff95c7777fc5f7736fbbeefffeff6df7b1b6f8758667f63507dcd81ecdb0ccffefe56d986db6cffeffbfeddf7dedb31b6ffedff6ff9b7dbc06371dddff171dddff16199ff7c7f741f39981e666c337ff3f92db31b6dffdff67fdb6fbc06371dddff171dddff1619bfe7c7f3a8aab9bbbfdb7b0ffbb7ddcefbeefbbfffbfddf7defbb]]; let ends := pivots (width 7452) 15 baseCode; let startsPilot := (width 7452) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7452 startsPilot (fun x => ([ pack [0x3ffbbdbe407c7d4087cf7e3ffdbe9043e6ff8fff5f8ac006ddff3f8a10107e17aa968448083f378b26a],
pack [0xffffffffffffff56b7fffffeb7dfb35bffffffadf7dff5b6dfeabbdfddbd7ff7fadfefeedebff7ff37f],
pack [0xcfff3c7bfffffc569010bfcffce11351b6c1bdff9ff3ffb6cf7fefe3dfe02427f2e43a6ffc2db06e2df],
pack [0x95507bbf3fbfbb06a36f40f3ff3ea348093e76ff686c7f8016bfd47d1ff85bd038bbf78ff012479d3a0],
pack [0xe00cc241ce018f14b278cb80025532593dca6000a57f9e30800063fdc7fd13f2c0ebfbe3fe89f2f039f],
pack [0x3828c0404000050086c862000014104364e20000050a80000000038880151210808281400a89308020a],
pack [0xdff77fffbffffa5235b7957d5feba11adb15df57fab52bb65bd5dc374aed6de55a7d5ea576b6c5771f5],
pack [0x628f8784b7cff25635b7bfffffeba31adb3ffffffaf57fb6dffffc77dfed6de7fa7d7faff6b6c7ff1f5],
pack [0x85573fbc00020140000001080080900000804000400a01800000800a000000004040044000002010100],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 7452) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xd9f398320000000000023b3e730602c0000000003948804000002feffdffdef07f9f3f3c1febbbeffbac557096bfb403fe78cfffb493741f7d60000000000000000fe7f5ddfbffbf811eb67f3b9a320860000000021bec060000000000091d67a3701a9d025afdfff40bbd0ed96205400000000210a45bfbba1dffff7ff9f7a00040000000cda7de181086000000000abefed55a1e06ff183fe7ffda4b3a0f7c67d60000000000000000fe7f5ddfbffbf811eb67f3b9a320860000000021bec060000000000091d67a3701a9d025afe816f1436e315400000000040a822bfddd0effff7ffdffe7de9efa000800000036c30210c00000000157dfdab43e80dfe3,0xffff7ffffbffffdfffff7ffff5bffefffffbfffffdafed78020040000000cdf7d00af000000000084327de204180000000000003f9f0408c300000000055c31800000000000247acf477346410c00000000437811d6cfe6e0352e04b5fbff45de876f9255c0b7f7743bffffff9fe7e7f5c1f783fd777effeffaaefcc3f80dfe37f7d5603000000000205827be0100200000006d881060000000000000fe7c10230c000000001570c600000000000091eb3d1dcd190430000000010de0475b3f9b80d4b812d7a2de286df254b815feee877fffbfffff9fe7fae0f7f3c1febbbf7ff7fd77e61f5c06ff183fe719e33c000077bc1fd777dff719180000000000011,0xffe8bfbf7b80eeb6fffffeb6ffffffff47befbbf7fffe743dfffffffeffff9f07fffffffbff7f07bffff07fffffdffff7fc13bffffffffffffff9f07fffffffffffffff7ffffdffffbf07fffffdffff3f03fffffffffffffffefffffbffff7e05aa2dbbffdbf9fffef780f7ffdfffdfff3def3e1ffdffffffcf87fbffffffb8e0fffcffffffffbffffeffff9f0ffeffffffe7c3fdfffffff9fffe2dfbbfdbdc7079ffffffffffdf]; let hi := pack [0x20006000080c00000005a40000408c1801004033c6000800000014000000010400000003e014000004138007e9444bfc00020000416c89008200c618c000000ffff0100a0004000002c14800446000000c00000005e410180b0c00000006e2985486656290250000091440310680c218c600000def5aa40045220000000408020a0000000730502180210830000003f14100282520380027c0000020b4c4808100080c6180600000ffff0100a0004000002c14800446000000c00000005e410180b0c00000006e29854866562902501229060c81c0230c63000003f57d540022910000000000102141002140000001c80c0421003000007e2820054a40070004,0x400000000000000000000000000000002501283400a0000000730000f14014030180077bcd02058300a01800003fffc04038100400c00001f8a3800058600000001b8530a88c00000180000000bc802c2900090ccad1404a0000aa2018800daa11480082040000004000000a10087c02800100000501032800d00048000a1e01403018005fa7d040d0050000000390062c0280003000ffff010021c01000018007e28e000161800000006e14c2a23000000600000002f200b0a40024332b4501285520c19001ab422a00104080000000004000050808003e01400080000288194000680027c0004008001fff004100280000006000040600000002d,0x154040843810090000000900000000a8410440800008a42000000010000200800000004008078000000000000200000000c0000000000000002008000000000000000800002000040f8000002000040040000000000000001000004000081fa55c24400240000000003000000002000c210410002000000104004000000070d0003000000000000000000208001000000082002000000000001c2044024038686000000000000]; let ij := (mergePlanes (inflate 5436 2908 (minus lo hi) (lookup2 2908 15 275 12 [ pack [0x21c1],
pack [0x421e],
pack [0x4000],
pack [0x3fff],
pack [0x5b50],
pack [0x7fe0],
pack [0x12e2],
pack [0x19]] [ pack [0x4f0],
pack [0xc3f],
pack [0x331],
pack [0xce],
pack [0x222],
pack [0x33f],
pack [0x84],
pack [0x0]] [ pack [0x44842205eefdf80310800000801d8a4f511000012401717fe83fdffb911feff7fbbf824f5412401000f803108000038ffc127aa09203ffffcb1a8018005e084603f8f6987fe13e6c4424eeffc767bff0d5d9b68e003172cad8082da06ffff9e84858ba6ffffebd6b7821180fbcca81ff8738b22095a45ac82920056d77dfffc18bb75deb20b681bfffe7fcff62e822924a03082012c91f100de5030256dff7f8062eb2c82da07f27fddb6844920100a010011040104e5e3c6261ff84f3da4664eab688ecf4ff8d5d9b68f8000448c01000c07b60010116fd3fabd24004410041397f308a07fe13732a2995a08b5800120056d7756dff00265e958007f3efd008,0x57ff47473fffeb73fffc300297fa765b7f5a97ffbfd7049000208300000b7ffffffe00000597f3984cc21c6dc0073007005001400e141400b2dbfb04901fffffffb2fcf280940aab44dad002cb6fec12407fbe7ff7fe220fdf78abffffff77f3e22476293d44448004900],
pack [0x1c3ffffd000574a9c02554020dace0040041b55001001783c3c057d087e301800aae10040080102fc704a9c0255400f07880200400801dbb4142900002000000039ff6b9cfe1fc64cea5eba2ce0e2fa195d36df82010104248400080389e3f696912080a400010280000000e7fdae73f87f1933a97b70317d18ae9b7f874510080814881000200e878fe969248200e30c00603681fd2c79431c40c0096745d101202104000806357a9db681c301340e0878306d03ffffffe6ae73f87ffdacc45efebe9c1c7ff995d36df9880801a008600c54f255740701340e1061e0c1b40fffffff9ab9cfe1fff6b3117bae063ffd8ae9b7f8fd7c40400083430062a64baba,0xffd6fe7f1045067b045067b7febffbf0a00013e5b7b806fb6554b451a490fb017ffffe010024f1f05f26f95efffb70bfc25afd249fff0709ff850000fb655dc020049e7c0baafd24effc07a7fe140003ed9577448015f4effd994bfacefb9d55ff4836b380100106d540040],
pack [0x634420031103780310800c840019880c5180033203298000360037fc68031188066f000c500032c038000310800c84000000628001941dbb485a900042400459838f32204fe1cd22895d6014096980094a26db762001020b604822400080002951254d6fff9fbd0b0011660e3cc8813f87348a2575845ac00525136d77028fc00830e5e8208900080003fd7895342082080088900024275203d480fd360280a0082082082240008802fff8408210809090001120000003cd24813f84dcc8899d6014112d300014a26db778804442d091e0c48184a9a106fcbf9bd04000448000000f349204fe1373222675848b5800125136d77028ff0226de858f07f433c54d,0xffe0e499b8c506578c50657fff1194990480a689375028db6df5b555adb7b7816feff601002699fc1b4cda1c6ddb7735e7d65b6de92ef69fffc82404db6dfdffffffd37f0966ab6f54bbfd7fff2090136db7f705800dff000078dea6cefb9ccdfff02466203146048cc80ca],
pack [0x20c42001ee89f000000008840000000000800222022880001c3f9fc4181369b4033e0000000022800000000000088400000000000117ffffd043ffe7ab8000000397c4380000f040cc0180004e0e2fa195d36df9f8000402457000000080003fc780084fff9ebc080000000e5f10e00003c1033006170317d18ae9b7f8000fc0002045e0000000080003fc780020000000000000000000000000000000000000000000000000000000db680100fc3f8ae0000000000001f040e00004ef10cc01800009c1c4ff995d36df9fe000820ae000fe011e010004fc3f8bc000000000000007c103800013bc43300602e0627fd8ae9b7f8000ff00045e040007f023c008,0x20e43eefbd89acfbd89ac8011191ea400342813710120008a1210509276ce1efeff7fffffc91f07fb3fdfffffff8fbf88c564836dfede20052001a0008bdffffff927c02c4b641bb7f7e88014800680022f7bf7e27f100003e64a3fffbfe67ff10240000000204888808a]] [ pack [0x6feff74ebf4ff000083f3fff8318df9807f843f0830f7e4600000aa00382418000424],
pack [0x119108b1e0b0000008003fdff0e7e067815730ce7ff4854700000aaffc7d41c000635],
pack [0xf0000001e00cf0180040440000000800014000000210],
pack [0x80880000001000028000000420]])) (inflate 5436 926 (minus hi lo) (lookup2 926 3 485 28 [ pack [0x2],
pack [0x3],
pack [0x4],
pack [0x0],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x7]] [ pack [0xad38100],
pack [0xfffe360],
pack [0x978db2a],
pack [0x0],
pack [0x2b29f2],
pack [0x67adec4],
pack [0x6320040],
pack [0x9c5233f]] [ pack [0x3afd75d3bf4fffffff5e207f81ea49ffff0f33c3e3c3e0f8c65ffffffffffffff7e7dffd9fff3f37cf5ffffffffffff8e3dd3ffecfeb50e4c071f3e7f77c1cffe4fffffcd9ff7f6fcf8f0f83fffc3fffffffcafde4e6787dafffc632cabfd31ffffffff607e38f74f8140e6f37cf4075fffffc0b],
pack [0x107fa0ae3f0ff9ffff001fffffe1ffffff0301c143c3e0f8c651c7ba7ffd9fd6a322038dff3f0301c15ffc66738e2550e3dd3ffecfeb50e44071dfe7f21c03ffffffffffcfff7f6f440f0f83ffb3ff1c7ba7f5a0c06038285ffe8632f5fed11666738ff67fe38f74feb40e0301c142f5fca5575f]] [ pack [0x6a00212f40107cf29b119ae560000a07415cf91c00040200030015cfc0126880384087ff7dc9fecbffff202b9bf5bfffbfee0a6718cabfdfe1dfec940],
pack [0x90000010f87fdef2971198e56303f3c8bd38fefc229398e56203ea803d4c6b7e07bd680081c1fec9731cf9cc6009483f7fee5400078542000c20ec147],
pack [0x16800012fba0203f29f019ae57ddc1369c2e60000200002001edc05a143cf940e3847b981ee21fecb80802d4c201ec040c0100f9ce0a0a200bc21126bf],
pack [0x69fda1ff401004f8080000000020081600402800229398e560200d16014c940e0000067e101fffc0331c022004608009b5605598e111a0230c20126b7],
pack [0x94027e10f81206080010020002002ea0031d001c000c020003003ae882320000300a500002160100408014b840030840000e000400ef4300530101800]]))); let yx := (inflate 5436 926 (minus hi lo) (lookup2 926 3 250 10 [ pack [0x7],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x2],
pack [0x4],
pack [0x2]] [ pack [0x91],
pack [0x30e],
pack [0x11],
pack [0x3ee],
pack [0x109],
pack [0x364],
pack [0x24],
pack [0xdb]] [ pack [0x107d2028000100200f00007e01e1f9ffff0301c143c3e0f8c651c7ba07fd9fd6a322030dff3f0301c15ffc66738e2550e3dd03fecfeb50e44071dfe7f21c00c9e4fffffccfff7f6f440f0f83ffb03f1c7ba7f5a0c06038285ffe8632f5fed11666738ff607e38f74feb40e0301c142f5fca5575f],
pack [0x7d0079000100200000006f8001b9f00cc8f08010304006300836207ffd9ad683228e207f3eb0f080006218200198041b103ffecd6b40e451d40fe7c01c00f7e0fcfd24074f7b03440002001fb03f006206bfa0c0002000f818000077f05110004003f607e00c40d7f40e00010007c01800077f]] [ pack [0xb3001ee9d690de00169d690ef00071dc0287fe70d7510d9400f0d7510eca00],
pack [0x3430001f6ab00b200ff6ab0099003a2a8008000216aa80b1c16416aa8098e0b],
pack [0x3003e000000023fe000000010ff8000001ffe0000000013fe0000000009ff],
pack [0x1000000000000200000000000]])); Veto.mk 5436 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1d,0x1f,0x0,0x0],[0x1f,0x1f,0x1f,0x0],[0x1,0x2,0x0,0x1f],[0x0,0x1f,0x1f,0x0],[0x2,0x1d,0x0,0x3],[0x1e,0x3,0x0,0x0],[0x0,0x1c,0x0,0x1f]] [67, 157]) (let caps := (lookup2 1597 3 363 14 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x511],
pack [0x11d],
pack [0x44],
pack [0xd5f],
pack [0x0],
pack [0x2764],
pack [0x31d8],
pack [0x1024],
pack [0x2ffc],
pack [0x0]] [ pack [0x1ffb7ff7ef7fbfdddeefdffffffc2e001fffe181022ffff08000407ffe1408441ffffc00e02067fffc00e0206f773bda10e830ffff860408bfffe17000ffffe1004000fffc2844083ffff801c040cffff801c040deee77b422e224fffff50cfffff801c060defffff00300e1bdfff020b059bffe3c787e8fda9f51fff80002020fbbfffe00401c37fff00200e19cec6ffe004622d5fff8005c3ffffc010288a8ffa3bfff00004401f77fffc0080386fffe00401c339d1dffc008c45adfff800b87ffff0200a228bf],
pack [0x175f7ff7cf7e9f5ddeeedfbc003d2fc21f8019f1e32c000cd80c408001161944300007d0fc38700007d0fc3870117df0014024be0067c78cb001e97e10f800198c5800000229461860000fa1f870e0000fa1f870e022fde0004030bd55040c00000fa1f870e400001f4390f9c80002b0b859401e3fff7805580a0000078c060248080003e8721f38000f4390f9c5f07801ec4733d6007a045fbf0002850298e2bd010000cd80c4010100007d0e43e70001e8721f38be0f003d88e67a5007808bf7c0008b00a27a2f]] [ pack [0x3e7cf9fde7ffc7e41802360a0b1600221800474162c00442a5a2b09002220626180580023208626180580011a08],
pack [0x367d17ffe7ffc7e419c0000010000eccc03800020001d99808000001c000108000f801c0003308000f800e00033],
pack [0x7982100008201811ee00100000000023c00002000000047aa00000000000040000040000100f40000040000080f],
pack [0x802ee021600200a000000000000000000000000000000000000000000000000000000000000000000000000000]]); let marked := pack [0x20000000000000000000038000001000000000000000000000000000000100000000000000000000000000038d0000020a0000000000001c000000800000000000000000000200000000000000000000000000071a0000020a044040400000000000000000000000000000000000000001c0000000008020000000000000800000000000000000000000000e06800000000000070000002000000000020a001000000000001000000000000000000000000001c0d0000000000000700000040000000000828]; Trim.mk 1597 [caps.take 5,caps.drop 5] (inflate 1597 879 (pack [0x175ffdffdffedf7ffffeffbc0003d3ffe2001ffefdd0000fffffbf8001fbf7bbe00007ff7fdf980007ff7fdf9088c425ef17cf10007ffbf740001e9fff10001fffbfff0003f7bbf7c0000ffeffbf30000ffeffbf2111884bdd1ddb10000af300000ffeffbf2100001ffdff7e42000fdfcfe64001c78f89702560ae0007fffffdf0440003ffbfefc8000ffdff7e63139001ffbfdd2a0007ffa7c40003feff7757105c4000fffffbfe0880007ff7fdf90001ffbfefcc62e2003ff7fba520007ff4f88000fdffddd744]) [ pack [0x7fdfffffffeffffffecd3fffffffffffffffffffffffffffffffffffffffefadffffffffffffffffffffffffffffffffffffffffbee7ffffffdffffffc37fffe67f0bd1fffffbffffffff0dffffc3677ffc6c7ffe17fff7667fffff7fffffffe1bffff86cefff8d8fff85fffdd93],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fff7fffffff447a26ffffffffffffffffffedffffbdffffffffffffffbc0673fffffffe9f7ffffba7fff6c7ffffffffffffffff9c628ffffffffffffffffffff7ffd09cfff7ffeffffffffffffffecfffffe3fffffffffe67dffeffe87fffffffffffffffffffff74ffdfecff8c],
pack [0x7fff7fffffffffffffffffe9f7fffffffeffe9fedff1fffffffffffffffff38cffffffffffffffffffffbff7fffffffffffffef0739fffffffffffffffffffffffffff6ffff7fbc3fffffffffffffffffffffbd3ff7bf3f71b3fffffffffffffffffffffd9fffffcfffffffffdd3],
pack [0x7fffffffffdfff67fff3fe1ff78fbefeffffffefdfbdffc3ffbffc3ffb8f5ff3f1f7dfe1ff7bffffffbfbef7ff0ffefff0ffee3d7f9fefff87ff7ffbffffff3fff0fbefffffffff7ffffffffffffffffffffffffffffffff9ffffffffeffffffffffffffffffffffffffffffffed],
pack [0x49e088000180bbfddffec21e118186c6076376ebfbfe07c3e1a07c3e18c3fdf73030d821e118c61ddbbbdff81f0f8681f0f8630fefbd7c0f87c340f87c375fbf7800aff3063b1dbc03e1f0c0f87c373006c6dc3c212f7f7fece6076377807c3e181f0f86e600d8db8f084ebfdff7],
pack [0x7f7f7fffff7ff4ffa3fdfffdfffffffffffffdffffffffffffdfffffff3cb27fffffffffdffffffff7ffffffffffff7ffffffcf2d1ff9bffffffbffffffbfffff7fff3ecffffffeffffffffffffff8cffffffbfbffffffffff1ffffffdffffffffffffff19ffffff7effffffffff],
pack [0x3e9fffffffff4ffa7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fff7f7fffeffffffffffffffd5b6db56dd6df55b56eaaad576aaad577ffffffab6db7ffffd5adb77d556dbaaab55daaab55dffffffff5555aaed555aaeea6cdbfffffffad6eb77f5556abb555aaeffd6dadbfffffd6aeadfff56dd6dfeaaad576aab55dffadb5b7fffff55bab7f],
pack [0x7f7f02ffdfdfffbfff7fecf6eab6db6adbadbeab6ade595caee595caefffffff56db6ecf6eab5b6efaaadb796572bb96572bbffffffffcb2b95dcb2b95dd51a35f777fff5add6eff2cae576b2b95dffadb5b7eedcead5d5bffeadbadbfe595caed6572bbff5b6b6ffb73aab756ff],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1597 67 (marked) [ pack [0x2000800000020004],
pack [0x40000000000000000],
pack [0x40040010040000000],
pack [0x2000800800020004]]),(inflate 1597 67 (marked) [ pack [0x7dfff7ff7fffdfffb],
pack [0x2000800800020004],
pack [0x3dfff7ff7fffdfffb],
pack [0x42000800800020004]])] (inflate 1597 67 (marked) [ pack [0x0],
pack [0x3dfbf7ef3affddffb],
pack [0xf7ed380005ffb],
pack [0x7dfb000202ffd8000],
pack [0x3dfbf7ef3affddffb],
pack [0x0],
pack [0x2000800800020004],
pack [0x2000800800020004],
pack [0x42040810450022004],
pack [0x40010c50002000],
pack [0x40040010450002000]]))),
(let baseCode := [ pack [0x3142a4d0c26b6286d008196928044324034a4acd82bcfb5dbbb64dd9ce6ee29d8bb15a71ca72aaac2a4cb6c898b6156a448bbb39cddcf98b22dad3ba49120d481a96b8d589c71452569552a4ee37b485925b8a0289263510d2212244488e4b4eb116959c8d4351583515856264a904402608208822a93155141a289142289a725b6c262e642418844ac569c729caaaa86244cb54048c99518619e555354cd8e08208822831530c68e244931704104411418a0d2d2ab8fbba91db0ab0aa7daeddd1376739b6156156156154f6fb62bb36ae9c729caa98549b16db098ad4245e76edddbbbde555354cda458913b0491a6a222a299b6012077120601d360103b121,0x8b609234d454555376e2a51eea51c47a6e228f6a474c6888a5312a63767cd9acaf5a68634310d18a152686135b14300d31a22294c4afad5cec2b615beed973758955b05694959b056dedf6ab2bb37f3b15a71ca72aaac2a4cb6c898b6156a448b9db9de70c8a548736156156db29026222da52404914e64220c4c550b234831d31a22294c4a98ded059276855a165d39144a911b72ab49b8a762ae295c5146d8b616c2d85e6a991ca162a618d62dc90a4aca8c30d986cc7842244958955b056c14b0539aa8e3294265461866c558ab8a28db16c2ac9088ac558ab6c898b64811132a30c3330d98b112c2da524124540da01032c02056928044326b4d0c68621a,0x2de534364dd1db11476e228f6d384d4b66f92548b7227d69a18d0c434628549a184d5b11476da709a96c88eb12ab60af3ed76eed9376739bb8a762f6e3b4ed5ddc76db7dd973ec55855a9122eece73773e62c8b6b4d39eb1b8ea8e5bd6ae5cbdd6fedaf6df7565736ec6a31a5434da8b33d96bf732f3b76ab666a1aaac1aaac2b3335492311b24124491d59aba8e0d5468e91c5d3b2df7173f32932e4aaf62f6e3b4ed5dd635336dbb12ceceaacb2ef6aadab67d724124491c9cad86b575335b9f92092248e4c756d6b32a7cef9c65d8558553ed76ee89bb39cdb4bb4bdb8ed3b5778edb62df7173d8558556f7bb09e3a76a122edb6bed7cf7daab6ad9fea66c,0x1a18868c50a934309ac482851420143530da634545298d531a6344452989531ad34458a5a6d0c954d4d218229298d1514a6354c762a623a634545298d5d9f366b2bd69a18d0c434628549a184d5b9aaec2b615beed97375ad5db55ec5edc769dabbb8edb6fbb2e7d62556c15bdef75989e3eeec2ad48917b5f1f5cb21544ab6976976fb39a76aabde5344d936e74262c4c752b2b48b1d31a2a294c6a98ded059276855a165d39144a911b72ab49b8a762ae295c5146d8b616c2d85e6a991ca162a618d62dc90a4aca8c30d986cc784224495ad5db55ed56b55b9ab8e369caf5565976c558ab8a28db16d2ee98a9ec5d8bbeecb9f74c953baab2cbb30db9f53ad,0x4e394e556c2a4d8b7ac2d2f2350d4560d4561589aa41104c104110459951861b30dcb66f041044114da224a5544e9aa8e3284ca8c30d30dd6860c50a4306c74c6245ce3132e7b60b3334e433616e9c889522373db09b369c466c2dd4711551358b610eb4442911d152a62a631b5999c10411045cb66e08208822c34d0c252c6b147239518968a95315318dbda0b24f2350d4560d4561589aa41104c10411045974e4512a446deb0b4bc8d435158351585626a9044130410441165d47145544dd688852234d5323942c54c31b4e394e556c2a4d8436a848cd152a62a631bacccf041044114ca8c30dcb66f041044114c54c31b0d262d22267c94cf3a4265ad343,0xaea8d19d94b53356e9244835206a6344452989531d69a18d0c434628549a184d531a22294c4a181a690e69a888a8a66d80481dc4818074d8040ec487120a14508050d4c3762a623a634545298d531d8a180698d1114a6254c6c2ac2adad64268ada912121cb087ad3431a18868c50a934309aad34548a5b2dc53b1562ae28a36c5a7319da2e9c4656859751c5155136c5b0b616c2d3551c6509951861b4e394e556c2a4d8b7b41649e46a1a8ac1a8ac2b13548220982082208b261b8a986375999e082088229b44494aa89d354c8e50b1530c6986eb4306285218353b0ced174e432b42cba7228952236cb714ec558ab8a28db16c2d85b0b4d5323942c54c31b,0xb615b0adf76cb9bb4ab8a28df5ad6b9d85585535155c6edc91db4ab4aa5f673276aaaae9c729caa98549b16db098ad2ad2a9db6b76472db3adc451b9554d5336bcb5b6b6ddda36244ee528ee5569362ac55c5146d8aac4aad82b60a5829cd532394a162a618cd8b61564844562ac55b644c5b24088930dc54c31998b112e29d8ab8a571451b62deb0b4bb455a165d47145544db16c2d85b0bcd54719426546186b16e282892986e2a618d98f1104852c2ac2adad64268ada44a0090889cc9400c65128469a1060e98d1114a6254c6c2da44a02422281b4020658040ad25008864b5d8a1b402065a4a0110c900dbbbb6271bd69a18d0c434628549a184d6a66ea,0xeb4d0c68621a3142a4d0c26b53375575468ceca5a99aa98d1514a6354c698d1514a635ad3431a18868c50a934309a9645589569a8a8aaa6edc54a3dd4a388f4dc451ed48e9714ee5e9c729caaab0a932c55b644c5b456d94bcd3b6d6ecd9cb6cebb4ab8a28ddaf3172db3ae8db5da8e356271c51495a554a93b8d3b442c92ce46a1a8ac1a8ac2b13254822013041044115498aa886914489112234e4b7ac8b4ad8297240a4a635141a21228451392db6131732221844558ad38e53955550c48996a8091931530c679554d5336382082208a0ca8c30d1c489262e082088228312360ade25d6fad5ced15b652f34bece55a76aaab3d38e5395556152658ab6c898,0x768ade52eb5bade598ce8d4dd856c2b7ddb2e6ed2ae28a37abb1daee2ee2f4eb94e5d5d2e5dcb6f8ed7598a9eb5be1576956955bade619d1a9da55a553b6d6ec8e5b675b88a372ba9aa76f8d17732f6d56fae8db94a3b955a4d8ab1571451b72eb9abb72bdcad72b7354d8e5395aa9963b72dc5d9a395dcbb976f9bb5ecd172b4c375532c776be56b8a762ae295c5146d8b7ac2d2ed156859751c5155136c5b0b616c2f3551c6509951861ac5b8a0a24a61b8a9863663c441214b4bb4bbeb799ba6f6b138a74aab73350835946a95e6a4993a634545298d531b4b6b1389d2aae8ed88a3b71147b69c26a5b37c92a45b913dadb11476da709a96c88eddddb138d,0x8553a2c44c685a4640529d5a68d14a8d55d0d530df38a98a991ca31315541732ea60c679a945a8a130b15898ea2b25690b1a46425ddead3468a546aae86a986c88c0a5244625dddddd471494aa89b776b3af589d71472769752aceeb5ef19ba6b772b646a9a8ac1a8acab1335483211704904419559aba886b1468d11a2b4ecb7bcdf5bdcad7345e5b635151a21a694533b2dbe3b5f32323a455dcbd3ae53975754c68bb6b85d5b35532c7795d4d53b6b8248220ca4cacc34d5c68b76be09208832931674b8a7a75ca72eaed2e5db976f9bb5ec55a2b794bad3b6d6ecd9cb6cebb4ab8a28ddaf3172db3ae8db5b95ef9afba75ca72eaed2e5db976f9bb5edcd5,0xd7aba9a3452a86aae86e5e5d4c31b7636a9dc6b17766328954230675d3ce448564693c6918210840a],
pack [0xa9a68242b6bfcaaf88cab3c412cd2a4e57d3ee9f3bf199cd36fedacbbcff8a5f2fe5f10011040642b1a9ecbcb5fcdfdbe5df59779fdafb5f77d6c764a2e92896afb5b5acaf6ded798dacedd354fce3d6acfe71eb567c605a99d5b4d1575493d32d934d3a608824838248220cb24468b655628d63459267205a53dad8d0b669249ecb2d78d34b565b9f97c4004410190548329e23655937377d6fac51ac68bad628d6345d6b3edbbbc832b6beb146b1a2eb24ef4bbaf5af37dbfe6fe6f8cce69b7b6b2ef3fcdfcdfcdfcdfd5c75f3aeaebc40044101a5635e5fb2cb5fb72efab267acf37fac51ac68beef20cbeb4bbbf33b37afefd1d2afdd2af2bdfd1957ed2b,0xdfd69777e6766f5fdfa3a55fba55e57bfa32afda577d4cecd5f5bbebd559fbebbe3121510ac2b54d341215b5fe55795df533b357d6fb7f7dfbbfddfedbfbeffd3dd9e77fa7dd3e77fab8ebaf3aeaea7e5f10011040642b1a9ecbcb5fcdfdbe5df4cf5bef79a3cebffcdfcdfc6a13a7298bf5099cd4a7cdd6f7a9ab9320ed6eadf533b357d6efaf2844887c17f45cf36cae098c8f00422be297cbf8a5f2b933f2fc5f8bf178d9b556d2466db57cbf224923999b697b6bca7110508bd3dd9e77f9dfe77e367ab6f7ecdcddf5bf97f2fe57267e5f9bfb2cb5f97f2fecbcb5fd9796bee6efadf6d7b5f6bf9bf50993529d5f119567a32afc412cd2a4c6242a215856,0xbf50993529d5f119567a32afc412cd2a4d928ba4a25ab8c485442b0ad534d04856d7f11956788259a549cafa7bb3cefc66734dbfb6b2ef3fe297cbe20022080c856353d9796bf97f37f6f977d65de7f6bed7ddf5b1f6b595edbdaf31b59dba6a9f9c7ad59fce3d6acf8c0b533ab69a2aea927a65b269a7cefd30441241c12411065922345b2ab146b1a2c933902d29ed6c685b34924f6596bc69a5ab2dcfcbe20022080c82a4194f11b2ac9b9bbeb7d628d6345d6b146b1a2eb59f6ddde4195b5f58a358d1759276b7a5bb75b7376ff37f37c66734dbdb59779fe6fe6f8800882034ac6bcbf6596bf37f37f5636f9ad5b7db977d5939d739bf58a358d17c832d,0x885615aa69a090adaf9d24c99a2927176d7bea6766afaddf5bea6766afaddf5ede6776bf8c42aad1f188555a3efa99d9abeb77d7caaf2bbea6766afadf5567efaef8c485442b0ad534d04856d7f6fbefbbfddfedbfbeffd3dd9e77f97c4004410190ac6a7b2f2d7f4f7679dfeac6ddd9ad5b4f9bfb7cbbe9ceb7dde74735ffcdfcdfc6a13a7298bf5099cd4a7cdd6f7a9ab9320ed6eadf533b357d6efaf2844887c17f45cf36cae098c8f00422be297cbf8a5f2b933f2fc5f8bf178d9b556d2466db57cbf224923999b697b6bca7110508bd3dd9e77f9dfe77e367ab6f7ecdcddf5bf97f2fe57267e5f9bfb2cb5f97f2fecbcb5fd9796bee6efadf6d7b5f6bf9,0x200040a08f2fc89248e88220820e082088229112248a4512c48933336d2f6d78954e9144b1225f6b51213326366ab6b48999b6976d78c152a6880acb8cdad54f186aa78ca4892a3188a7c5f9b65413191c65248aa63094f8bf32da84cc9f2fc52d68893229b3366de6d6ae4951a4512c4898954d22896244cb182a5478d9555aadbb52599b36f36b57e508910e88220820e082088229112248a4512c4893cdb2b826323f224923a2088208382082208a44489229144b1224f32dae13327ad11264531b36aada48cdb6ae0000200040a08f14bc02449b3366de6d6af24a8e9144b1225999b6978954e9144b12258cdb6af2c052c052cc9529e64a94f1890a,0x8e2a99551bb12a7d928ba4a25abbea6766afaddf58c485442b0ad534d04856d7df533b357d6ef333dd7fefccecdebfbf474abf74abcaf7f4655fb4ae74932668a49c5db5fcaaf2bbea6766afaddf5f2abcaefa99d9abeb77d79bf9bfa84ce6a53f195b36b939af1890a885615aa69a090adafede7766bfebf14be5fcbf95c99f978c253f0be3094fd173ccb6b84cc9f97e2fc5f8bc6cd56d6913336d2e0000200040a08f2fca11221d10441041c10411045222449148a2589126daf19b6d5e4951d22896244bed6a242664c6cdaab692336dabb6bc60a953440565c6229f85f188a7e8b9e6d95c13191fafc52f97f2fe57267e5f8bf17e2f1b36aada48cdb6ae,0xfddfeeff6dfdf7feefeaf7bfa4eb5bbf57f57f535d79cab9d7feefeefe8d527af399abc01004010a3493edf965d6fbbfbbe3195954ee4caf3f56f7e91c4b12a794999532b9fefc111fbf7be008457cbf97f2b933f6feaeecf5bfd6ff5bf1b36eadbf64e6df57f6fd5fcb2eb7dbfb7f2ceeb7e59dd6f6d79cdbeafd6fadf8a5f2fe297cae4cfcbf224923e17f45cf32dae13327e5f8bf17e2f1b355b5a44ccdb4be5f9422443b6bc66db5794e044a0979bf9bfa84ce6a53f1a84e9ca62f99f675bd62ca9536aed56fa99d9abeb77d79bf1a84a7298babe232acf4655f88259a549adf2abe232acf104b34a9395f736fe6ebf8c485442b0ad534d04856d7e254a3,0xc6242a215856a9a68242b6bf12a51c7154caa8dd8953efa99d9abeb77d6fa99d9abeb71890a885615aa69a090adafbcce76bfefccecdebfbf474abf74abcaf7f4655fb4afbc52fb7c010040109069267b7f2ceeb7ef7fabee9c632b2a9fb932bcfeefeaf7bfd6fade4caf3fbfadf6dceb2adf6b5e4963b366953f4a96664a9d104c1041c10419045922254b2691c4b12a493390294ead6c5059992493c99dd33f5bfc99dd33c60535355b4914e924f2cbadc6954b32b9f6f80200802120682233c12dcd26736fabe91c4b12a6b48e258953599db6d77822375bd23896254d644fd6ff57767b7f7dfbdfeafba7d1aa4d7af399aa780200802120d24cf6fe59dd6,0x7deff57bb3d1954ddae66569f77fbbfdb7f7dffbbfabdefec9ad5efabfabe0080200851a49f6fcb2eb7d4aedce6acd7fddfddfd1954f5cccadf77f77c632b2a9dc995e7eadefd23896254f044725272a72b3fbfefdef802115f2fe5fcae4cfdbfabbb3d6ff5bfd6fc6cdbab6fd939b7d5fdbf57f2cbadf6fedfcb3badf96775bdb5e736fabf5beb7e297cbf8a5f2b933f2fc89248f85fd173ccb6b84cc9f97e2fc5f8bc6cd56d6913336d2f97e508910edaf19b6d5e538112825e6fe6fea1339a94fc6a13a7298be67d9d6f58b2a54dabb55bea6766afaddf5e6fc6a129ca62eaf88cab3d1957e209669526c945d2512d5d6f11956788259a549cafb9b7f375f,0xdc492691990eceaa96d5b9d24c99a089111c5d6d7c639b59b756dea6ae7e640546dbabf37199faef7bea7575727209dadeaeaa9abffce9264cd044888e2eb6bd156dab68ababfffff32daa242664fffdb73acab7dad79258ecd9a54fd2a59992a7d6fd104c1041c10419045922254b2691c4b12a493390294ead6c5059992493c99dd33f5bfc99dd33c60535355b4914e924f2cbadc6954b32b9f6f80200802120682233c12dcd26736fabe91c4b12a6b48e258953599db6d77822375bd23896254d644fde29700401004241a499edfcb3badfb7f7bfd5eecc632b2a9fb932bcfeefeaf7bfd6fade4caf3fbfadeb7fabbb300401004241a499edfcb3badfb7df,0xf73909326682c4888e249828db6afdd6f72fe6edbfdd6f72fe6edbfdc7981a5941daf9d95b699a74e],
pack [0x420e5b650e1a14626a966f34915b19f4cd3761fc687a14a664aaf2a719da1124418837df7cdf75f3153789256351831f6bb754e33b71ae35ede169041040628186585e62541042a0a86220492b904a5a65a8252d32d79aad248ac5bab133ed314aa92ae9db76df6c6df6ddb70fb2b32a98d55615996fbcfaa9a48562bd5126df689258dd099265313620df7df37dd7d61dab79aaab37d48c10c49aaac2b3274d55615993ac8821065dab7c6a6aab0acc9d45b4db07762666ccb8c18c1d0a53325bca9c67718318318318334d2537666dddf7df37dd662a68822496363e5db9a9530a666b9aaac2b327db76ad0d976c04cc40903215659a0659a66a1152cd0656,0xb61b2ed809988120642acb340cb34cd422a59a0cad829331020acc151110ab619b85b28d94651a1072db2870d0a313360a4cc4082b226b0ba287143892aac6d2642e8d0a6ec3f8d0e69a4a757666dde8837df7cdf75f3153789256351831f6bb76a6335da2c4c652718318302090ad1899442105b062810842020206048018060a4cc4082b305402084110404903400200204041df3584844910211241028844110220440c0402a00409004011040414108440040c106114ac89252642e8d0a3428d0b4115084089923043122044082051088230624963620c418925635124ac6a9182189820e35c6a30442106c18f34d52cde2a59b34915b19f70b651b28ca3,0x442106c18f34d52cde2a59b34915b19f41041018a061e16ca3651946841cb6ca1c34d52cde6922b633e99a6d87f1a1e8529992abca9c6768449106fbef9beebe62a6f124ac6a20c60c7daedd538cedc6b8d7b785a4bcc4a820854150c44092572094b4cb504a5a65af355a49158b756267da62955255d1a14edbb6fb636fb6edb87d959954c6aab0accb7de7d54d242b15ea8936fb4492c6e84c932989b106fbef9beebeb0ed5bcd5559bea4608624d55615993a6aab0acc9d64410832ed5be35355585664ea2db0a6d07b6326532c60c60e8529992de54e33b8c18c1befbe6fbacc54d104492c6c60c60cd2949b64d7b1f2edd34b486932b355585664ddab7,0x6ca328d08396d94386e2493220964889820c149988105660ac149988105660a960999243d165184a5a2ca3094b0526620415982a146266c149988105644442ad866e16ca3651946841cb6ca1c344a85a287143892aac6d2642e8d0a20df7df37dd7cc54de24958d4db0fe3439a52936b64d7ba3063ed76eda465b68b89129318318302090ad1899442105b062810842020206048018060a4cc4082b305402084110404903400200204041df3584844910211241028844110220440c0402a00409004011040414108440040c106114ac89252642e8d0a3428d0b4115084089923043122044082051088230624963620c418925635124ac6a9182189820e35c6a3,0xdbed9b6e31041441010504266ddb6db1b6db76cc6ca4c1112aa42930d0880081820940824aa90a4c2804020880834105080020440041820e128d0825942090010011808000d00810809a0209102001004080860041204301002204010022020441089601304444888900100802240492aa42930940849552149865a251028904a2854000040444800804008041082266ddb6db1b6db76cc6ca4c1112aa42930d00080081010404141099b76db6c6db6ddb31b2930444aa90a4c340100088080c026088898080540081200802dbed9b6e310414225310a26888900100801120224aa90a4c28440040940824aa90a4c2920080196c896c895083026841813c2d94,0x55452666218ac4b41041018a061c149988105660ae16ca3651946841cb6ca1c360a4cc4082b345d4cca4f013310240c8559668196699a8454b34195b8924c882592224002146266c149988105660a851899b0526620415982a30630621082d8314db576e77f39dc2d946ca328d08396d9438696099824380400080100200000220c0400440301001240d0040022020220881102206820a100040880082dbed9b6e3104144100821044cdbb6db636db6ed98d949822255485261a00124010022404495521498500804110106020150020480200800709468412ca10680822201a0208920680040040808201089220440820510882204408818080540081200802,0x51438a1c49556368c18ab59ba261197440c40cd303b90830c4b8c18c1984121ad1899ddb7db36dc6208288204142630630701414186c4a061c54b364aa90a4c19249402830be6d58943659bb6630100200400000441922174485121448580805400440900402441103020a1310620c082a1281054250009200804c2584a000400800100000110404141088049034010008808088220440881a08284001022002088201042088004900400c22aa9130a30630621082d831408242b462652041201008823101820c30526620415982a30408242d1899e69aa59bc54b366922b633ec285189aa59bcd2456c67d334664aadc76e16ca3651946841cb6ca1c3558915,0x70b651b28ca3420e5b650e1aac48aaaa2933310c5625b0526620415982b05266204159c2d946ca328d08396d94386d17692527013310240c8559668196699a8454b34195a5000220db7db36dc7c4105e20c082a128d0e6b61fe0282830ab1281868c18ab59bc2584a4a061b9bc2804698940400a8081080020ae4c08a420974cdbb6db636db6ed987d94985444aa90a4c37de7d529202b04aa808dbed01054114485010541171aa1a40ac45a820fb408284e041822810c41b6fb66db8fa42b12f311544fa48020124aa90a4c1d255485260e8440040cab12f094955214983a0451214910ba26b0ba3439ad87f308243aad1899deb6fb66db8f8820bc41810542,0xd1a1cd587f3090436aa224f7450e287125558da3062ad66ec4844da206206dbed9b6e31041441020a133481ec860844b18318330904354449ec60c60e0282830d8940c38a966c9552149835625249280682179b0d966ed98c04008010000011064885d121448512160201500110240100910440c08284c41883020a84a041509400248020130961280010020004000004410105042201240d0040022020220881102206820a1000408800822080410822001240100308aaa44c28c18c188420b60c502090ad18994810480402208c4060830c149988105660a8c102090b462679a6a966f152cd9a48ad8cfa082080c5030e14d52cde6922b633e99a332556e3b,0xcc90e6eee31c7330b48562493220426e66224000a02402402a008080808c266b0060120631161842180c04040e0490038073309088b12499102137331134106665690b332908888801000411010222011a62501002a0204200082b9302290825d1214cdbb6db636db6ed987d94985444aa90a4c37de7d529202b04aa808dbed01054114485010541171aa1a40ac45a820fb408284e041822810c41b6fb66db8fa42b12f311544fa48020124aa90a4c1d255485260e8440040cab12f094955214983a045280016df6cdb71f10417883020a84a20c6873561fe0282830ab1281868c18ab59bc2584a4a061b9bc2890a4885d6df6cdb71f10417883020a84a2542,0x8ac6d24c88111373311b6cd60080210842488d831210842488d83122a90090300900161b55b26c993],
pack [0xffc16dbfe1c6001265010d336d80c5bc21200164001c2f7b9b140578c606208c00801efbeefbb9b40a4686c8183001000001af18c0cc19830079f18befbe157c727e784ffbefb7db53dddbb6bf71b4819218da40c90f1bf7fb6f722fcccb7f26b30693dfbfeffbfeffbfeffbddf7ddcce3befbbeee7df8dbf6ff6fb927ecd7fbf86c060e1eec0bccc2007befbbeee6d836cc6994c086fbf3cf33f7df77ddcdfbefbbeee6f3f79eddf6cc5307df7ddf77378a048405981998004800800e17bdcd8015e3181001001001001232da40191167befbbeee481488021b01820000175ebcd79984f7df77ddca01db3100000f3777fb1cde0a00420004210b90a0210000,0x200001e6eeff639bc140084000842172140420001e7dddfe39f7f3f0eee501c47c6dff6ffbfeffe0b6dff0e300090879f777f8e7de18406600100086c503033083780064002c8002465b4da0191179801efbeefbb9b40a4686c81830010000019798c33c37f306190010011df6d10e664c3dee80f19b0f7b9fdfde1db7fc7f79f777f8e7dfcfc7d93b6b1a0cc83c7fdf6d7bbb7fbb9808823006208c6d865c0108210420f1ffdffe3b7ff3fb0047b83cdffbefbbbcddcbff7efd7308378006001800787eff7bb662fcf3cce00c018db0cb8020021b01820040086c81830d903077e79e6779b9833060043dee03c6484ca021a14041336d80c5bf8dbfedff7fd,0x43dee03c6484ca021a14041336d80c5be2fbef855f1cf1b7fdbfeffbff82db7fc38cca021a66db018b78424004d00070bdee6c5015e31818823003df7ddf77368148d0d90306004004000006bc630330660c01e7c4f09ff7df6fb6a7bbb76d7ee369032431b481921e37eff6dee45f9996fe4d660d27b000fdff7fdff7fdff7fdeefbeee671df7ddf773efc6dfb7fb7dc93f66bfdfc3603070f7605e661003df7ddf7736c1b6634ca60437df9e799fbefbbeee6fdf7ddf77379fbcf6efb662983efbeefbb9bc503ce4204d80d980140040070bdee6c00af18c0800800f7df77ddc902910043603040040048d6b201a24d00000aef4f69ecc5efbeefbb976cc4,0xb7fdff7ff05b6ff871f37fdffc5bfe6f79bf3eeeff1cfbf9ff3eeeff1cfbf9f9f8eee870e1bfe70c3c37fce187cfbbbfc73efe7e001210f3eeeff1cfbc3bb940711f1b7fdbfeffbff82db7fc38c3103600100086c50303308378006007befbbeee6d0291a1b2060c8009a00091ad66b01a24f600200000327b186f0cfec30d0010011df6d10e664c3dee80f19b0f7b9fdfde1db7fc7f79f777f8e7dfcfc7d93b6b1a0cc83c7fdf6d7bbb7fbb9808823006208c6d865c0108210420f1ffdffe3b7ff3fb0047b83cdffbefbbbcddcbff7efd7308378006001800787eff7bb662fcf3cce00c018db0cb8020021b01820040086c81830d903077e79e6779b9833060,0xff7fdff7b61b64011ee0f37fffbffffbffffbfff7dff79e7fdff7fdefff7df7779befe77ff7fdff7b87bbdc67e7b87fff7f9d7fbefbb79bf1ff7ff16ff9de1fefe23e37f19e1f727775c3d110823fef9af776f8fb85f3bc6e321047eff19f9ec0110478fde1bf2fff7ff7ff7f7fbbaffdff7fdeefe77feffbfef51c3fee31e1ffffbffdbfbbffbffbffbfb8fb276d7fffbffffbffffbfff7dff79e7fdff7fdef1ff7db5eeedc7b83cdfffeffffeffffefffdf7fde79ff7fdff7bc7eff667e7bf1fbc37e5e3ffbffc76ffe7f7ff7fdff7b61b6441136c197fff7ff7ff7f7fddd7ff7fdff7bffbefbbefe77ff7fdff7beffe7f7477e5f7e5e17cc430be621e36ff,0xfbfffbbbfc1f770e2fbef855f1cf3eeeff1cfbf9ff1b7fdbfeffbff82db7fc38f9f777f8e7df866f20c33cdddfec73782801080010842e4280840003cdff7ff16ff9bfeee001210f3eeeff1cfbf9f8004843cfbbbfc73efe7e0020021ef74078ccc4a40106d041e36ffb7fdff7ff05b6ff8719f8eef8708046358831063ed76e00f1b8cc307c6e33320f1fbfd99f9ee008410821070fffeff3aff7df77ff7fdff7b61b64011f64edaffff7ffff7ffff7ffefbfef3cffbfeffbdff77dffcfeffbbaffeffbfef70f77b8cfcf78ffefff1dbff9fdfddf8ffbff8b7fcef0f446183c3d1199078ffbedaf776e01104600c018db0cb80210420841e3ffbffc76ffe7f7,0x300080043628181800850040df9ce4cc2042048c82ce17ce08480080093beda10e66567feffbfef4c36c8023b8392002003c6fefef01b7f1c428083ff7fdff7aeff6fedfce4907eee400043ff7b0910620c7daedc009941bc203080c203e3ffbffdb3b7ff3f9c010811dc1c90020047741c98ee8393fbbeffe7f3b9372631ac418c6b1f6bb70047b83cd860cc83c7eff667e7b80210420841c3fffbfcebfdf7dd8023ec9db5fddf7ff3fbb97f7fddee0020021ef74078cc77db443999343bedbeff771cafe79f3bcfbbbfc73efe7e00477db10e6649099404342808266db018b7f380049940434cdb60316f08419b140301f1b7fdbfeffbff82db7fc38feee3e,0xf8dbfedff7fdffc16dbfe1c7f771f7dfffdddfe0fbb87cfbbbfc73efe7fcfbbbfc73efe36ffb7fdff7ff05b6ff871e199e861bcdddfec73782801080010842e4280840002718d6007feffbfef6d86d9a0047741c980024401678dfdfde506dfc71800850040b93727b7f1c640f3802713fffbfdf6f6ff7efdefdc9f6c9db5effff7ffff7ffff7ffeefbfef679ff7fdff7befc6dfffdf7ddaff776ff7f1ee83ccc2031ee83ccf9bfeffef736ff9edfc7707278fef0dfce400ffdff7fdedb87ddcd36d832dfbff9fcfff7fdff7b7ffbfeffbdbffbefbbbfddcae4ffeffbfef6f9b1080cca0de184066000910059277db6d10e66579ffdff7fdedb0db34008ee839,0xb00048804d276fb6b11d9a9ec0020010d8a06060021401033f73a36102103ff7fdff7a61b64011dc1c923413709f7085001001276fb423b35340040078dfdfde036fe38850107feffbfef5fbb9dbfdfd9fdca4100010ffdec24418831f6bb70026506f080c203080f8ffefff6cedffcfe7004204770724008011dd07263ba0e4feefbff9fcee4dc98c6b10631ac7daedc011ee0f36183320f1fbfd99f9ee008410821070fffeff3aff7df76008fb276d7f77dffcfeee5fdff77b80080087bdd01e331df6d10e664d0efb6fbfddc72bf9e7cef3eeeff1cfbf9f8011df6c4399924265010d0a02099b6c062df17df7c2af8e79cca021a66db018b78420cd8a0180,0xe336c17777fc33dded8e7737fdffdb177ff9befbbb8dffdffdffe7f7f7b63bbbfff1fcec1cee1e7bdc7f3fbfbc1db6ff87f3dde1c88b9bfeffed8bbffcde3cdfbb9b1cfddc1c888887eff7b8cfcf622009c4fffeff7dbdbfdfbf7bf727db276d7b080ffff7ffff7ffff7ffeefbfef679ff7fdff7befc6dfffdf7ddaff776ff7f1ee83ccc2031ee83ccf9bfeffef736ff9edfc7707278fef0dfce400ffdff7fdedb87ddcd36d832dfbff9fcfff7fdff7b7ffbfeffbdbffbefbbbfddcae4ffeffbfef6f9b138c6bffbfeffbdb61b668011dd07260040012201378dfdfde506dfc71800850040b93727b7f1c640f384066506fffbfeffbdb61b668011dd07261881,0x8ee7dff7ff6dcbbffcdfff7ffe7f60f7b9b36078ce0f7b9b36078ce3b1636f8e36ff9704a6dfb7efd]]; let ends := pivots (width 20804) 15 baseCode; let startsPilot := (width 20804) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 20804 startsPilot (fun x => ([ pack [0x7daffffc2fb03a290aa716a53861b003fe9f9df7dfff92a18bec0b49c54d5a186c00ffa7e77bf7ffeffff07fe44d57fecd697f14176179ff3e977f6f27ff6f7feffff6f7a1b514db7e3ffbcbf7b793ffb7bff7fffbbbdc2d452df72ff],
pack [0xffebdfff7fb2bbfffbfff7ff3bffffffffffffffffffdfffdfecafefffefdaffffffffffffffffffeffffffff6edfffeddbfffd7b77b7fbfffff7ffff7fffffffffffeffffbd95ff7f3ffffff7fffbffffffffffffbfffef657ff7aff],
pack [0xefffffb350a290fde0ffc1ff3b165fe3533c017ae3005ddf0fec2e8feccfca5fff76b5b0ffffffdff0ffff7df6e7f7bedcff77d7937b7bcf41f83f80a44cf5e2fe5eb87be1a514fc1f301fdf573fb1ad87d7fbffedbdd5c7614fe72ff],
pack [0x10d7bfb93fb0a3defb4fb66f197ffdd884c3fffffeff47ee5428a1e3f3e3dac597f8404f005cbca01f01f90000230480047c43d502793d73bfbf567f43130faff7ffdafd8e9d859f7a3fe63ce3c042027af17f2e5d1efc29453e71a80],
pack [0xc2f3cfbb52a28bef7b79f77d1bfdfefe5feb7fff7efedef754a8a6ee7eef4aff7fbf97fadfffdfdffffdffc5f6a3b83c90a79746a26a3fbfffe524f3f07ab80d817fe6205e1d81296b3ffff29279f83d5c06c0bff29033c76054a7aff],
pack [0xc4a0404e6ca01a200a30051118e9303ffec3dee71dff9201db28026802284a3a4c0fffb0f7bbc37fefffb4d726085a64c1019800b46000bf3e0528fbf7fb0a1981b9e6003f250040463ff9c2b07dfbfd850cc0ddf2800be94020152ff],
pack [0xff3ce2d55d3221d6f1cce0ca238e475ca174623a62004d5e974c8d87398290e391d7285d188c9c80100043aa50cfa9ca19faac8325324f40c0fa530c5385d3f23a8e98dfd6a991b61100023d458629c2e9f91d464d2ff6ca645b40800],
pack [0x3bdd35666712b9139192739222928ba5293ca010c3018938d9c4ad249f2490a4a2e94a4f280034a030024eba92efef525dfee8d3b51b57c0c1ca499494a4f4d45c060c8e7b3895672500062524ca4a527a6a2e0206273b6e257392800],
pack [0x380c004c2b102a290aa716a421165fe353398140800092a18ac40b49c54d104597f8d4ce6052200008860d5526a256a4cc5d53d592592000085a5b30a44ce5a2fe5018df1c1881296900012d6598522672d17f290d2f83862054a6800],
pack [0x102003108281d6d1d8e1da02e9a01cacc2660000004d5c4420a5a63ba280ba68072b3099800000100802aad04ca95a1192ac01251240400165244c53b30a5d018026200184147614000432922629d9852e80c012900021053b50000],
pack [0x87439fb0000010002000000000000000000018083d89000200000000000000000000000006040b710330300000000000000000020000063ff20000830000000000000000e000008000089840004180000000000000006c00000000044]][x]?).getD 0) (groupPaths 8 (width 20804) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xff7f7ffffff800082faff7ffafbfffefde1b7d7be604c984eb28010e6abffff6ef9ffffbffffa87ffbdffffffffffffdffdfbc00244810b77fb7fefffbfffffffffbfffffffffffffffff81fbffffffffffffbddb76f9ffff2ffff887ab5fa1800003f6c1ef7e7fdefcfae000408100074bffbff7b0680fbfffffffffff0dfffffffffffdfffffffffff87ffbffff7048480000015ffffe07f3798000fff7fffffffffff87fffffafffbbc7a004000bfa7305ffffff780018e00000000e70208000968401166001839c08200025f3fd7f7fffbbfff3fffe5fff8877ffbfffffffff98850000d950fffffff8b8138000470430000024ca07f30ffffffb1fffb7f,0xffff7bbaddf3fffe5ffff10f5f43000007ed83defcf6bfbdf9f5c0008102000eb7dfffffffffff86fffffffffffefffffffffffc3ffdffffafff048480000015ffffe07f3798000fff7fffffffffff87fffffafffbbc7a004000bfa7305ffffff780018e00000000e70208000968401166001839c08200025f007fdbf7fffbbfff3fffe5fff8877ff98850000d950fff7fffffffffffffa384980004704300001328027f30ffffffb1fffb7f323fffff776447fffffffbfffffffffffffffff81fe647ffffee6ffffffa6e97f8f8ee6aedfffbddbfffffffdff40000007ac00defcffbdf9f4000016ffbfdbffffffff77fedfbff003ff0189fffffbd72125f57,0xffe3dffffffffc0c604000de7c3ffffe1fe1720638e040003bc401bc031c7020001df000eec00ec21effdbff7bfffffffffffffffff81febffffffffc2e2991fffffb9b222647ffffee6c88c98776e6defffffbdfffff191fffffbbb223e647ffffee6ffffffffbfffffffffffffffff81ffffffd374bfc7c773576fe8000000f5801bdf9fffeeddffffffff7fdefcfa00000b7fefedffffffffbbff6fdff801ff80c4fffffdeb9092fabffbfbffffffc000417d7fbffd7dffff7ef0dbebdf30264c275940087355ffffb77cffffdffffd43ffdeffffffffffffeffefde001224085bbfdbff7ffdffffffffd7ff7fef60f7fffffffffffffffff03f7ffffffff,0xf736447cc8fffffdcd911ffffffff7ffffdbffdfffffffffffffffffc0f932ecdcd88ad7fffccfee7ffcfee77f7fffffffffebcfeffbcf818c00000aca07fffe980c00001f7ff813df6e0003c4be000b9011d70000017fff7ffffffff08befffffffff0f3fb9fff3fb9dfdffffff22b5ffffffffaf3ff7ef9e063000002b281ffffa243000007dffe04f7db8000f7880112f00471d000005fffdffffffffc22fbffffffffc3efffbdfff6afebc67ff6f7ffffeafedc67ff6f7ffffff67fffee30f1e38002e711c70c00017988e3860000feffffbbffffffff87fff460160000002f7ff813df6e0002ffffffffff422160000002f7ff813df6e0002fffffff7ff,0x24045830050e09c0800097c76e3b99fffdbbfff7fffffffdf818000005b480bedfd7a6ffffffffff5fe7c808001fffff7f7fffbbfffffffff90c50000d950fff7ffe77dfbffb7d0ffffe08e180000904bcc000048b40ffc00043fdeffb0e6abffff5ef9ff7ffffdfe87ffffffffffeffdfc49e0022044bebfc2fabffbfbfffffefff5f7fffdf7c36faf92fc81309ba5002fffffffefdfebf7fe007fe0313fffff7ae4277efd7fefffbffffffff80effffffffffffffffffffbfffffffffffffffff81fcb81fffffffffffeffc16bffbff7b0191fffffbbb223efffffffffffffffffe07991fffffb9bb7fefedcc3fffffec7ffedffd7ffffffff85c5f323ffff,0xff5ef9ff7ffffdfe87ffffffffffeffdfc49e0022044bebfc2fabffbfbfffffefff5f7fffdf7c36faf92fc81309ba5002fffffffefdfebf7fe007fe0313fffff7ae4277efd7fefffbffffffffaffeffdec003bfffffffffffffffffffefffffffffffffffffe07f2e07fffffffffffbff03991fffffbbb222647ffffee6fdfffffffffffffffffc0fb7ff7edcc3fffffec7ffedff556eae0000097de07fb7f5eddef75f3befdfffb7d0ffaff3e81049c000800fbfffffffffff0dff7fffed30090000002bffffc0fbf930001ffeffffffffffff0fffffffdfffffffefffffffffffc3ffffebffef71e0810002fe87c17fffffcf000600e000000382702000258,0xbfda2debfffff81ffff0b8fcfffffffff003ffefff83f7fff0001ffe07fff77fd7fffff03fffe171ff77b45bfffbbffffffffefffffffffffc37fdffffaffe980480000015ffffe07dfc98000fff7fffffffffff87ffffffeffffffff7ffffffffffe1fffff5fff7b8f04080017f43e0bfffffe780030070000001c138100012c12022c18028704e040004be6ad5c000012fbc0ff6febd6d7bdeede77dfbfff6fa1ff5fe7d02093800100176e3b99c0c000002da405f6febfffebdfffdffffffff7a6ffffffffff5fe7c408001ffe431400036543fffff7effff77fffffffff7ffe77dfbffb7d0ffffe08e1800008b409609cc00004ffc00043fdeffb0e6abff,0xdf67fffff81fffff0eff7ffe0ffffdfdffffbfeeb7f87fef7ffffffff0481fffff81b]; let hi := pack [0x80800000006072d05000005040001021e082040043361b000602a185400009104000040000540004200000000000020020407c5bb7ef4080400100040000000000000000000000000000804000000000000422489040000d000076054a0422a001c003010818021030507e7bf7eff98a00040004395304000000000007200000000000000000000000000040000808304000000a00000000084700000000000000000000000000000000002300014000c020000000090e7038ae001f181c570006978f0e80d067c007140001a000280800044000c0001a00077080040000000000042000100000000000747605ce3b81847000e18100808f0000004e000080,0x844522080001a0000ec0a08454003800602103094042060a0fcf7efdff31482000000000003900000000000000000000000000020000500008304000000a00000000084700000000000000000000000000000000002300014000c020000000090e7038ae001f181c570006978f0e80d067c007140001a02980240800044000c0001a000770800004200010000000800000000000005c7305e63b81847000e04021808f0000004e0000808d8000008893a800000004000000000000000003e011b800001180000005916807021095120004224000000020004500030414321030042060ae78fe900402400000000080100400ffc00fc7400000428068a088,0x200000000380030000200000000000008049c00138004403464024e0009c002201a30010301821000400040000000000000000076014000000003d1046e000004649dd1b800001192771020010021000004200000c6c000004449d411b80000118000000004000000000000000003e0000002c8b40381084a890008a00060828642060001122000000008021030579c7f4801012000000000400802007fe007e3a0000021403450440040400000003039682800002820000810f0410200219b0d80030150c2a000048820000200002a0002100000000000010010203e2ddbf7a040200080020000000000008000870000000000000000000100800000000,0x8c93b8237000002324ee000000008000024002000000000000000001f0204002007752800030000000001008080000000001430100430760006000510400001000200002080000c0001c00022400464026e0009c0020000800000000e4000000000000000000000040202000000dd4a0000000050c0081061d800180014410000040008000082000030000700008008c89009b8002700080002000000003900000000000000000420009501438000908000015012380009080000009800011cf0e1c78fd18ee1853c32686770839e11b010000000000000000000800010000004080000c0001c0010000000000800010000004080000c0001c0010000000000,0xc3c3a1841af07005000068089084260002440008000000020300c000384221412028590000000000a01827969fe000008080004400000000008020001000000080018820400482e00001f002380074f843270fc3100100050394021000a18540000a1040080000201400000000000100203b603c5dfbb41403504400404000000000a080002083c10406d0010c36000c0500000000020100801ff801f8e8000008500d0010200100040000000073100000000000000000000000000000000000000400347e000000000001003c8000400049c6c000004449d41000000000000000001d846e00000460480101223c0000013800020028000000007a2008dc0000,0xa1040080000201400000000000100203b603c5dfbb41403504400404000000000a080002083c10406d0010c36000c0500000000020100801ff801f8e8000008500d001020010004000000000001000127cc400000000000000000000000000000000000001000d1f800000000000400f446c000004449d51b8000011802000000000000000003b0480081223c00000138000200aa9140330006800c00480a122108a084102000482c00500c13efb60f3f7d30400000000000720080001200608000001400000004008e000000000000000000000000002000000000000000000000000000000000080c0005001800800000100439f802b8007c7c015c001a7,0x4025c214000005e0000f46000000000007e00010006000000fff8001f00008802800000ec0001e8c00884b8400044000000001000000000001c8020000500100304000000a00000002004700000000000000000000000000100000000000000000000000000000000004060002800c0040000008021cfc015c003e3e00ae000d3e1e1d0c20d78380280003401528066000d0018009014292842112108204000905800a0182fcf6c1e7efa6890842618060001c2110a090140001420002000000008590000000000a0182bc69fe000200800040000000008100008800000000080018820400482e00001f00238007100149f032787c300050394021000a185400,0x201800000280000001008001f00002020000401148078010800000000fffe000007e4]; let ij := (mergePlanes (inflate 14612 9929 (minus lo hi) (lookup2 9929 7 2665 25 [ pack [0x7a],
pack [0x7d],
pack [0x0],
pack [0x7f],
pack [0x44],
pack [0x20],
pack [0x10],
pack [0x67]] [ pack [0x150be03],
pack [0x193cf9a],
pack [0x10c0180],
pack [0xe1fe7f],
pack [0x649948],
pack [0x1ecbffd],
pack [0xe18205],
pack [0x2]] [ pack [0xfff81ff0448c34388428dfeefed78e3f0f1c7fccccf879fff7ff33339fff04020013248724390e1ce4921fffcccce7ffffe00000001ec74df78e9bfffc7fc05d8f8c7df18ffffffec8000801b8f63fff8fe66673ff7f6be5fd7febe3c4887ff7fe47f87c669fbf7ceec040e2d6fff9cddfb5021621fffec800803ef57ff5f8da37dfeb9fffff5ce931edee63c7b9a4c7f575373ffffed2bdc70dffffc8ffc04377ff1f58fbeb1ffdff7dfdfff7ffffffbffffe6f9f1bffc640213ff3601f9a7ffffff6fff7ffde7f6601e13ffd903ffa7e77efbecb5af167ffe5ffffffffffe5bfcfffffd0237fff81ff0448448dfef7f986871178e3f0f0e7fccccf879fff7f,0x39bb767ff7f0f7c3fb8f8786e71ffffffcc921c90e4387392487f9c93267249ffe66673fffcccce7ffffffff243f9f921fcfcccce7ffffcccce7fc0202004c921c90e4387392487ffff800000007b1d02ec7c637bb356fff9dfb9f7c63ffffffb20002006e3d8fffe3f9999cffdfdaf97f5ffaf8f1221ffdff91fe1f19a7efdf3bb01038b5bffe7377ed4085887fffb200200fbd5ffd7e368df7fae7ffffd7ff7dfdf334c7a63def1ee4d31fd5d4dcfffffb4aed9a37ffff0bff01bbff8fac23ef9c7ff7fbffffffdfffff37cf8dffe320109ff9b00fcd3fffff7ffedffefffbcfecc03c27ffb207ff4fcefdf7d96b5e2cfffcbffffffffffcbbf6fffffd0237,0x9ffffff9999cffdaff7d1beff5cfffffaeaea6e7ffffda401040027498f6f731e3dcd263ffbd61871bb33bd84f7fdf7f7f9999cfffcc921c90e4387392487ff33339ffffffffe6667c3cfffbfce49933924fbff33339ffffe66673ffc00d00004fa83a0fcc921c90e4387392487fffffe081441724002e680b5c2ab8dec1fdf82fcf8d00001139c0dc0a4e1ef0fff0c2416e012e643873921fdf3001bee02d77abe2302886f60bee01707c68000089ce06e812fbc787ffe618597611f321c39c90fefe31708b7c637cc05febe0f2a2e480bc55c686e0601f01e3c183c13c87e7bf6fc0ff80041c2e703f003825b09008345ce07e00704b613b703088c2416e01,0xffffe7fee3fc787b8f64000400fb7f3ffffff33339ffb5fefa37dfeb9fffff5ffdf7f7d5d4dcfffffb480082004cd31e98f7bc7b934c7ff70eb0e367677709ef33339ffff33339ff99243921c870e72490ffffffffccccf879fff7fe03cbbd4c4a4285ee20b046400e1d292003f7ffffffbffffe7fffffd6ff47ffe07f660109fffd807ffa601915ee4791900f09fcd903cd34299434252040b3fff282163d7158f0545b3ffea9bef37fff8ff800002420000000000e94100206ff3fffff040dfef7f80000000008000100185a38000001fc020621bb0103834aae013700d4dd9b6400400c729048910c9572febc7571fffffff3ff71fe3c3dc7b20002007dbf,0x1f73ff1f7fffddffb80f5f7ffacfbffd6f9f3f1fffffffffffffffff8ffe724c99e6667dc3f9f9b80defa0002c65b3801dd1e7f39264cf3333ffffffff779ff825827fdffffffefffff9fffffaffd6ff47ffe07f660109fffd807ffa601915ee4791900f09fcd903cd34299434252040b3fff282163d7158f0e7977a989480245db2012c6100e1d28a002a8b600001211fff4adeedbffe77ee0000000001d2820040000000dfb7ffffe041bfddfd8001000020030b470000003f8040c4376020706955c026e01a9bb36c8008018e5209122192ae5fd78eae3ff],
pack [0xfff71fc87dffbf7ff7bf5e16c2c1613fffff8011111e9e003802444427f6040200044928494250a10924a2bc911109dbffe007f1a396cdf5339befc0fe43f07ffe4b23c96ffffffedffffbf9f9f23fff8e488884fed641c7fe474903c4c87ff3ee46d850461fbf7ce6cffee7fdfffef7dfcb823f20c7d0dfffbf7ffb7ff5b9cb67dfdc200783d13a5abffeb56aeae96aabf7f867bf4fefbdcffbfffd3cfe3bfb7ffffed667dadfefff7dfdf9ffffffff6ffff79fe6e7fbb8954a4035caa03cbff3edddffffbff7ef8aaa0a41f725437c9dcdff7f21bf7e881a0efbdff7dd7fdfbfcfffffde7e7fff71fc87df7df5e17439f7effe1613fffff8011111e9e00380,0x193b688105f0f3c6f9878d826337fffff9124a12509428424928229244884926c488884ed8911109db1ffffc49402624a010911109fdbc911109d80202001124a125094284249286fff801fc68e5b37c3fff2594ab6fbf03dd0fc8f25bffffffb7fffefe7e7c8fffe39222213fb59071ff91d240f1321ffcfb91b6141187efdf39b3ffb9ff7fffbdf7f2e08fc831f437ffefdffedffd6e72d9f7f70801e0f5ff7dfde45d6aeb57ffaba975a9afdfe19efd3fbeedbfeffff2dbf8edbfffff6b7d5edb7fbeffffffffb7fffbcff373fddc4aa5201ae5501e5ff9f677bbbffff7fefdf15541483ee4a86f93b9bfefe437efd10341df7bfefbaffbdbf6fffffde7e7,0x9fffff9222213fb2fbf5b3efee1003c1e97eff0cf7e9fdffffe7f89d2d5fff5ab57574b5574feaabaef44eda937fdf7f79222213fb1124a12509428424928a24444276ffffff88888f4f001c0149224424932f24444276de488884ed83ff064f1f0124af9124a1250942842492823fffe09fe40500ff8a21ff921200423fbffe17e18d3ff7da7fe3ff154e1ef8fff0d00a02080889428424a09623ff2cc7fe4f490233fc8211f9fe06b08c69ffbeb3ff1ff0eafbc78fffe68a801680c44a142125028e10d167d8ce59af91d101b198a25f20200ebff1f3df0fefc78fc7712808bc9fc08787fbe9dff8f7c7f000200ff7d3bff1ef8fe0004007f8f978d00a0208,0xdf7fa6fc82f8787b8f6ffffdfcfffd3fffff2444427f65f7eb67dfdc200783d7fdf7f7afdfe19efd3fbffff6ff1175abad5ffeaea5d6a6e957f575c9e9d75262444427f6244442762249424a12850849250dffffff11111e9e00380c03cbbd5e420287ff80b000400008210001ffffffff6ffff7bff3ed9dffc7bf71ef8aaa5201f72a837c9060e569468e2550520d72541e42449a30505313440d070006396018ed14bffffe28d77d471f8478000f00000fffff4fe000002edeff3fffff6dd51d723932ab36d3a00410800405044651d200022f21ab3ffb97e6ae06df012e41806fffdfacf5904899080063ff202401ffefbfd37e417c3c3dc7b7fffefe7ffe,0x1bb77d1bbfeeeeffb804bffffddffffeeddf3f1fffffffffffffffff8ffca4912208889d8ffff9b01fefe007dcfdb7c07ff1ffe52489104444fdffffffffffffda7dfffffffffdbfffdeffcfb2bd9dffc7bf71ef8aaa5201f72a837c9060e569468e2550520d72541e42449a30505313440d070006396018edc7977abc8400247ff8002c0100004088000297f80078001fff0a6bbea38e722e01ffffe9fc000005db99559bdfb7ffffed7aa3ad459a740082100080a088d251c00045e43567ff72fcd5c0dbe025c8300dfffbf59eb2091321000c7fe404803ff],
pack [0xf00383d738b4773b7c7fefed6ef00f0e38000001819fffff2000007f604020000000000000000000002bc800001dbffe00000001ec34cf78698bffc7fc00001845c3083fffffec80008017ffe7ffbfe400000fec92ae5fd38eae004887ffc39ffe7fc3f80f687eec040e1d20007fdc07d020e2178eec8008007ed02957ff9e6ffc8000783502810adee2142a8a042a9bff027bf4ecfbdc3042403c801c00336ef0348b86900035bffeff9f7ffffff2ffff62041881a60000000314000183ff3ed7c1c7fae3fef02000001f500037823ba31e1e0850e001a040008f1c023dbbfcfffffce5d0000f00383d73d7c7ff7f87168ef6ef00f0f18000001819fffff,0x715e001040f083e04707c7918f2b6ab680000000000000000002080000000064400000ed8800001db1ffff0000000000000800001fdbc800001d802020000000000000000000006fff800000007b0d00000c233bb1562ff9dfb970c20ffffffb20002005fff9ffeff9000003fb24ab97f4e3ab801221fff0e7ff9ff0fe03da1fbb01038748001ff701f4083885e3bb2002001fb40a55ffe79bff20001e0d55bffefe01442a215ef0aa05109a6ffc09efd3b3eed8a10048f0807019b7781a402e194000efbffffff97fffb1020c40d3000000018a0000c1ff9f637af838ff5c7fde04000003ea0006f0477463c3c10a1c0034080011e38047b5bf6fffffce5d0,0x8ffea39000003fb2b4ecf37fe40003c1a937fe04f7e9d9e0104000140856f710a1545021504540010ab00ad00356fffbf9000003fb0000000000000000000a20000076ffffff80000c0cfffff840000000036f20000076de400000ed802bfc7c42fc3e0f800000000000000000023ffff1814432ec0065f97f4ffaf8bdff4207f83e6280000f063fa3ff59e10ffffc0020006018000000000049900093a5fd38eae0102885effe11ffcff31400007831fd1ffa05387fff800000000040000000000571efaffca7bd276fce3ae74f7e5fdf9ff7c9791f9fc0fe1c3e7c3ec0000143f03f78780007c18fe8fff0002000000f831fd1ffe000401c8fcffc00200060,0xa191ff07e134e7f47f64000400b4fb1ffd472000007f6569d9e6ffc8000783556fffbfa6ffc09efd3b3c00820000510a8857bc2a8144260802a0214161560062000007f6200000760000000000000000000dffffff00001819fffffc23fbff4cfac385ee6ffffe47fe1f7d63fdf7ffffff2ffff63ff3edfcffffbfffef02000001f50003782fc7876afef80000000c50000c1ffffffff0cfbf000d027deffbeebfef747b3ffee9bef37fff8ff8eec07c60000000000fbe31befeff3fffff7dfdfff7f9f7effef3fbffff8ffc5fbcfffffe03c21e21bb01038f5bfffff77ff4ffff6400401ffebff89107b5f2fe9ff5f1ffd0c8ff83f09a73fa3fb20002005a7d,0x1bf38fffffffffff87ffc9ffeec4fff76c77f7fffffffffffffffffffffc20000000001fb9071fffffee5fffedffff7fffffffe10000000000ec3fffc7fffff800007fdffffffcbfffd8ffcfb3bdfcffffbfffef02000001f50003782fc7876afef80000000c50000c1ffffffff0cfbf000d027deffbeebfefc7f7fe99f584345db6ffffe17fe1f7ce3fce8f677603e31fff6adeedbffe77ee0000000001f7c637dffbf7ffdfb7ffffef7fbffdfd9e7f7ffff1ff8bf79fffffc07843c437602071eb7ffffeeffe9fffec800803ffd7ff1220f6be5fd3febe3ff]] [ pack [0x38bfffc00ebef001cc9390000000000000000000200efffde077ffffffffc7fe001c7c030000020078060e1069b03c767000000000000408b80800001fec0f1ffc00000000000078cc3f7be22d7ffb3fdceb3e7fe032e38ae649cbe539e7fffffc3c0bdc9fefff70001ffc0007ff003e0e7cc004e5ffee00bc00fffffffffff7ffef03c5ffff000000000000010030070c03d7de003992720000000000000000000010c0003f1801e7807ffff6fff1fd918e70e4e6fe603e7fff86f977b80008000000fe7ffff866e3cef8000000000003f6780ffe085afff667fe032ff73acfffffffff324e6c7fe001c7c031b00000108e0307081e3b38808f0080003f,0x1f7ffbfff7d24104d23ce71e08ffe0043e020ffe24a87f119fffa397ff13fe8c88a007e00c0f03fffff6fffe3fd918e6b00f0e4e4000000003fffffffffffdfaa19affff02007e0e18000000000],
pack [0x3fade04031ed50e58336c6ffecfffff9bffffffe0d8d0c004200800000000c7fe001cfc0300000cff9ffa6e7196ffcf9b980000103c080408b8080f100000f200080000000000000793c08381f280300027d4c1865fcd1c7519b6379afe3800c7f3c2343f60100110000000000000000001833f1bfa0022834231fffbffffff8060213fd68e180c000000000000fb0400f107daa1cb066d8dff9bfffffb3fffffffffe9c00fff1c1fe727ffffcbdee3f9f1efc3898efee8feffff81e6887e000000081011806387c91c30e00000000000000010000407e500601865fcd009f53000000000cdb192001f81c83c30ff00006777fd3738e7cdcc0040e040623c,0x4ffb6feaf305820e0435acc25edc02f9c19d8065357ab277a009c680328027267bfffe00fff03ffffcbdff87f9f1ef964fc3898a000000003fffffffffffffeef9effff0df67881e2000000000],
pack [0x3c240000310410e5800000ff60acf999a0cb8e283002000042007ffffffff2801f81f03c3fffff10018039f9e00b00c1217ffffefc3f7fbf54635f0ee1bec0303cc00000000000078c80003e22821fb3fdceb3e7fe032e38a000003e1382000c7f000001c00000110000000000000000000000000e000220c000e00000000000000213c1200000c000000000000fb0400f1040821cb000001999a0cbfd82b3fffffffe73fffc003fe00000000000000000000000001019fc1800000f87039fff7fff7ef100063f8640000f8000000000001f61801e6085043f667fe032ff73acffffffff8000003801ffff03ffeb0ffff880601cfcf06090b7f70ff7f9dfc,0xdffbffebff05920f250420e40ffe4441e20080604a02b14020083940300020ccc000000000000000000000000000000000000001ffffffffc00000000000000000000000df60081e2000000000],
pack [0x3c9e041c0f94018000000001300000640000001f0729cde31fe7ffffffff00000000000000000cff83f800000200c0c4c00000103c08000000000f100000f808200000000000000713c08001d28000000000000000000000000000610119ba200c01c000200360880000000000000000000000e0001b117c01ce00000004084eee18c3e48e18700000000000000028020a03f280300000000064000004c00000000001000fc0e01e1858000000ceedfa0e104cd6d00088c080c47e18700000000008108dba1007891c30000000000000000040041007a500000000000000000000000000000002001f80003c000000006770fc00002062600040e0406203,0x47fb0fea01060008003de01c0801fc401e00ff9a017fe837eff6003fcd3fd800000000070000c000000cff9bfa0e1002b0ccd6d1ffffffffc0000081e0400000000078800007d0414000000000],
pack [0xd7fe07e07c3c000000000000000000000000000000000000040ab9ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063ff00003e000000000000000000000000001011701000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7fe00007c0000000000000000000000000808f00800000,0x9800f001fe0112022500000000000000000000004a00094000003940000000ccf5ff81f81f0f0000000000000000000000000000000000000000000000002055e6500000000000000000000000]])) (inflate 14612 2376 (minus hi lo) (lookup2 2376 15 393 27 [ pack [0x2],
pack [0x4003],
pack [0xa24],
pack [0x88],
pack [0x51b7],
pack [0x769f],
pack [0x4000],
pack [0xfff]] [ pack [0x2393060],
pack [0x23ff7f3],
pack [0x63c959d],
pack [0xc00800],
pack [0x7a09c7b],
pack [0x5fff4dc],
pack [0x5c86050],
pack [0x2071f23]] [ pack [0x9381c407f7c1f0e3440313506324907380003c30e0437f9ee559f2deff6dfffd7e802020148d803144bfc040cb8c00040020e1dfffc4119b6cce08086a7ee00004081c40800000000007380003c300003f794ab3e7bfdffffffffffddbf97f3cafec00f8000820646237fff00010402cc46ec01803fe000000038380262720481fe445b222dfffffbb7fffe7fffef71b6fc007fffffb99f9ff80e11be27ffe000ff0dffffffffff9ed9b2dffffb2baffb6dffffffffff7fff7fffffffffffa62c7dc671fffefaffbc7fff67dbeeffffc1c1fe00007e89fff8003fc3cecb8e7f6da48796fcce995d7fdb6ffeffedb47fac0c0c1820e1ffffc37ebe20080105fff,0xfc5d00f7eff50ffec0000f3bffdafff335e016fcfcf9ffffc1f5df9d5809148c823144bc5000006007],
pack [0x6074381008200c1804080000000007ff800ffc3c1c23f416e559f2fde3ffffffff4c74d08242db0c327fdb68b42c0c0c1820e127d77ee86493300607158100820306004080000000007ff800ffc3c1c23f414ab3e5bfde3ffffffffffe7fff3fe7fe04f80008207e6237e00ffffffffffffe001fffffe3f8e00383ffffff207fffe445bfffffffffffcf2fe7937fefffffe60c04b6c010000ff71effbff201fffc3fe000000000077f0000c0400000000004bfbb68ff5818183041c3fffff9f2dfc0000020e7fffbfffff98300096d880003fdc7bfeffc807fff0ff80000000001d8000600400000000025fffedb47fac0c0c1820e1ffffcfab7e00000104fff,0xffe137f7fff0bffff847019ffff85feeda2d0b030306083849f5de63a6d082436b0c327fecc9269300],
pack [0x607e38b0083800000408000000000073fff03ff3039f9077c1b6cc3900f607ceef4c74d08242db0c327fdb68ffac0c0c1820e1fffffee9ffffb406071f95008200000c408000000000073fff03ff3039f907036d99f390003dfcee433c411e20a00c00ffffffffe7ffffffb00010403cc46f3ff803fe1c071fffff802627ffc81fbffe4222015808678823c41379c807b00c56ffffea90303f88001c827200000c30f3b2e39fdb696d0b04cce9b0186db64b7f8840971800080041c3bffff802828300c00061dc720007b529beafffe80c0fe20007209c8000030c3cecb8e7f6da4858274ce980c36db25beffe0204b8c00040020e1dfffc0280a18060000cee,0xfc41c0ffeff0b401c018011e803823eeda3feb03030608387ffffe63a6d082436b0c327feffffe9720],
pack [0xac4a6001800003ffcecaf9cdb6ff3800f3c3000039396db1040311cd207ceee002000000080000007c0404b8c0004002000d828c4019b6c8400006a54a00000000fffcecaf9cdb6ff3800f3c300003939362081b311c034fcee4334479a23e01ffff8000820666221e0400010403cc442c01803fe0000000383802626204810a44402220140086688f3447f8188e6902a5c04b6c010000f80001c9e7ffe000ff0e000000000016d0000c04000000000000fb368ff581818304001f05189f2dfc0000020e1dc6238069cab00096d880003e00007279fff8003fc380000000000480006004000000000006e3edb47fac0c0c182000f828cfab7e00000104cee,0xfc5500f7eff04401c000011a80385fe01012e30001000800360a3e0100000000020000044336d80420]] [ pack [0x49ffffd2a0ff8fffe0f9025fcd26beb82420174808c44a2000000b125d26ff93fff07c3fffdf8240009a75c90fe0901000],
pack [0x3ffffb170810000f2e101e0b0d947f95b218128c49022804f75c18004a0ff938009483f3f9f85b7fc9f8a3f203f6fefcc],
pack [0xb5ffffb0608fafbd0d87c1e0fed94126fff982f200200100000000490bd1007c77d6fc20000007f803e58a2fd020f0100c],
pack [0x1be8c080310878b6aefe13da0005b569f80066801084448204f75cb1220080013eaa7f82000007800001baa86f000000033],
pack [0x1020000326f0050001000001f010000400000039ac4902280000000800e700000000803c0002000000000001007c0000000]]))); let yx := (inflate 14612 2376 (minus hi lo) (lookup2 2376 3 506 11 [ pack [0x7],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x4],
pack [0x2]] [ pack [0x6bf],
pack [0x5dc],
pack [0x3],
pack [0x7fc],
pack [0x709],
pack [0x686],
pack [0x404],
pack [0x3fb]] [ pack [0x607efcb608380c183ffcecaf9cdb6ff3e5cf3c33039ff797fffffe311cd207ceef4c74d08242db0c32441b687fac0c0c182000f828fee9ffffb406077fd5a08203060fffcecaf9cdb6ff3e5cf3c33039ff797ffffdf311c034fcee4334479a23e01ffffe5b0820666237fffcb610403cc46f32fe5ffe1f87ed8f8fb63e3f20481fe445b222dff8086688f3447f8188e6902e5effffea90303f981cffbe7fff970ff0f3b2e39fdb697f0b04cce9b0186db64ff83368ff581818304001f05189f2dfc300c020e1dc6238069dabbeafffe80c0fe6073fef9fffe5c3fc3cecb8e7f6da5858274ce980c36db27ffe20db47fac0c0c182000f828cfab7e18060104cee,0xa4b5e7fffff0f401c018011e80387e0cda1feb03030608003e0a3e63a6d082436b0c3247effffe9720],
pack [0x1000c40fc703cff80408004042000073fff03ff3039f9077c1efbefde3fffff39e232800018080a30007c0c7000f83870730100000440000000081006040fc70e7fe00408004042000073fff03ff3039f90703df7dffde3fffff394234411a20a00800dfffffffa7fdfe600cb6104034c06d3fe65c4e1f87fffeff363a3dffc81f3fbe4202011fffdfcf2fe79201880690000400000000000f98fdfc827201970c30e000000000017f0000c040000000000038084000b800080041c20faef990180300c00000506200069001000000000003e63f7f209c8065c30c38000000000058000600400000000001ffe0020005c00040020e107d74c814018060000028,0x2ce0effffff004010738ff7bffe003e031c003e0e1c1cc0400001f194000018002a300044000000004]] [ pack [0xc00810030163f00167f47fef680003fefd900167f47fed000d83fe10877fe6f7fcee000000000000057ea04201bfffb8fe877016401837fff71fd0c0db6003],
pack [0x100b4eefcedfff0017815001400007f07fff0017815001400007f07fbcf80f7180ef00000000000000787e7ef7f80005e02a4003fc01ff0000bc0548007f803],
pack [0x200b4eef0e1000006800a8003700000d8040006800a8002000d80d8043100481005000000000000000500001080760001015b6f1000000ec000202b3cd90000],
pack [0x4301080800000000000000000000200000000000000000000020000000000000000000000000000000000000080000000000000000010000000000000000]])); Veto.mk 14612 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1,0x3,0x3,0x0],[0x3,0x3,0x0,0x3],[0x3,0x0,0x0,0x3],[0x0,0x2,0x0,0x1],[0x0,0x1,0x1,0x2],[0x0,0x3,0x0,0x2],[0x2,0x3,0x0,0x1]] [3, 67]) (let caps := (lookup2 2305 7 292 15 [ pack [0xe],
pack [0x33],
pack [0x44],
pack [0x7f],
pack [0x4],
pack [0x24],
pack [0x10],
pack [0x4],
pack [0x34],
pack [0x4]] [ pack [0x715],
pack [0x613],
pack [0x4202],
pack [0x4f37],
pack [0x8],
pack [0x165c],
pack [0x3699],
pack [0x760a],
pack [0x4fdf],
pack [0x0]] [ pack [0x29d29de001631afec7a402014707b164023101140b0a08ec13925a128074b02b4cb8fc9c8fffca9cf62a2a69055a48690225923c0053a53bc002c635fd8f48051c400f62c0046202a81683017bf77f7900139a7b00f0040cb8fc9844621ca59a5e4004ee1ec03c40031e33f1a91a0702a650093060ce001a585da33e3ea0034bab1467c57fdffce63bcc995228804d510540272487fdfc7000d25cef04080f64420005906102054d1754801d0aac531e33e77dfe4f47b15aa304acc12350142c19e80161b2fe363b82440f8b001a4b9de08301ec884000b00c08153459505200742ab14c78cf9df7f93d1ec56a8c12b3048d4050b067802c365fc6c7704b903,0xfc6f8fd00e960569971f9391fff9539ec5454d20ab490d2044b24782724b4240],
pack [0xfe0205101ff0882e0c3a4000146f87fe42c10011f0708066bf04546127fe15140aca8580c1f7fe102800a2069041a48600005923f7fc040a203fe1105c18748051801f0ffc0582002be0e010c70f3fdbd3ff045d9ff8e38ec98108000201ca5002f4ffc117abfe38e3b1a0061200807028005093060defff0a8a85736149ffe15150ae741285ff01178cc8902288044110540012081eff736ff8022440f05f0f800001f90e006fc2251501ff850542b1a2143f9ff00940058230484c12300002c19e9ff080ae0361b82400763dff0044881e2be1f000003f0181bf0894150407fe14150ac68850fe7fc025001608c1213048c0000b067bfe1015c06c37049802,0xfc5f8f8ffc2a2815950b0183effc205001440d2083490c0000b247fe08a8c25b],
pack [0x20201f80010882ff00000000000071f0120000040371f87810457f0080614140ac3fffbde7ffe102fe000000000000000004000c8040403f00021105fe000000000000e3e024000008047f70f0abff39c010453f008e38ec3fff800000000043ce7004114fc0238e3b0fffe00000000010f00000003f0010a0a0530fffe00214140a61fffdfff0115f0000000000000000000000714ffc39008020fc040200e4000007c06eff04225e05e01850502b0fffef3fff0097f0000000000000000020006201080afe0000000001072010041f8080401c800000f80bfc108978171780614140ac3fffbcfffc025fc000000000000000008001c021015fc0000000002,0x1ffcfffb00c28281587fff7bcfffc205fc0000000000000000080018208afe004]] [ pack [0xf0be7800ff49200367800ff49001be4447088e1b8381ff3f0a00af003fd21a005f003fd21],
pack [0xff3ee0f3003b3031ee0f30039818f9ec4438887e0a040033de066c2e400f1e06cc2e400f1],
pack [0xf3f79a0000701e0401a000070f0201e6934d2681a1a00003c0010340001de0010340001de],
pack [0x1c0010000000002801000000001400000000018100800000400801000000400101000000]]); let marked := pack [0x2000000001000000000000000000000000000000010000681000000000600000000000000000000000000000000000000000000000400000000200000000000000000000000000000000010070a00000001000000080000000000000000000000000040000002000000000000000000000000000000000100000000000000200000000000000000000000000000000000000000001400030008000000000000000000000200004000000001800000000000000000000000000000000000000000000010000000000000001030010000000000000000000000000100000100000600000000000000000000000000000000000000000000020000000000000002,0x8000c000000000000000000000000000000000000000000000200000000]; Trim.mk 2305 [caps.take 5,caps.drop 5] (inflate 2305 1692 (pack [0x1fdfbf9e00f77f1ffbfffdfffe07b17fd3defff4f0fff9100fbafbff801ebebf5ff7ffffefc01efdffdff5fffebffff6fddffffc803fbf7f3c01eefe3ff7fffffbbe0f62ffa7bdffe9e3fef284587f6ac00fba770071c71ff7ffe7bbbdffff67dab003ee9dc01c71c7fdffef76edffffd9faffffffef000f5f5fabfdffe001ebebf57fbfffe00feebfffefaffffff6bfffffd9fbf8a1fc89007fddfcf4f20f67bdffe5ff1ffb03ddbfffe007afafd7fdffff7e00ff6ffefd7fffd7ffffafebfffffe00f7f71fffdffffbf614200ffbbf9e9e41ecf7bffcbfe7ec0f76ffefff801ebebf5ff7fffdf803fdbffbf5ffff5ffffebfafffffc01efee3fffbfffdefc,0x1ffcff7b003d7d7ebfefffffdf803dfbffbfebfffd7fffedfbbffff81f75f7fe4]) [ pack [0x7678dc77feff6e37dad8dff5c1e1dd58dd5997ffbffdfff6d7fff767fff8606aacbcafffd8206782019b7ffdb5ddffbfdb8df6b637fd70787756375665ffefff7ffdd9fffe181aab2be5fff60819e086ac1fffffffffe7cffeb81fc5fc1efeff6df8697f07f018340207fbf3083fffdffdffffff86dafe047fefbffffff8ff041240024a11137ffff0fff7ec00ff913ffcee3ffff0da7fc08fbfe7effc19011900091c5800c7fd2edc60b01b06ffffe1ffefd801ff27ff9dc20ffffc369ff023eff9fbff06404640024716003ffa5db8c1600d8],
pack [0xfffffffffffdffffffffffffffdfebffebffffffffffffbfffffffffffffffd5ffffffffffff5e7fffffffefffffffff7ffffffffffffff7fafffafffffffffffffffffffffff57fffffffffffd79fffffffffffffdfff7f8fffe63f97fffffffffffffffdefdfffafffec3ffeffffffebf5ffffffffffffffffffecbc5f88f7ffd7e3fffffffffffffbf9dffdfffffffffffffffffffffffffffffff7ffe7ffe7effffffffffffffffffc7ffffffffff7f3bffbfffffffffffffffffffffffffffffffdfff9fff9fbfffffffffffffffff8fff],
pack [0xffbfdefffffffffefffffffb7ffe77ff77fe6f8dfbfffffe50ffbfb97bffafffff7f7d7de7f8bdcffe20bfbe01fffbffeffafeb43f1fee77bff5dff5ff9c6f00bfe0dddfc1f3effeffdf9fc01eaee3feb934a9f7fffffffffdcff9fbee603efffffffffbfe133f7cdc07fff7fbbbffbffffbffdfffffff797ffffbd377b1f74ede6fdfffc5d0fbff6e87eeef67f3fc8bfff03ffffffffffffffffeffffbd5fdddf9defdfefc3fde6ff7ffffdf3f0ebbd0ffddd9f00367bfa1a7afdffffff5ffd0e3ff719efdf77df7fe4db8427877bfffbefaec],
pack [0xfff3ffffefffbfebfad0fc7fb9deffd77fd7fe71bc02fef9a7ff8377ff07cfbffbf3feff007ffbbfe9dfffffdc3fffffffffbffffffedfffddfffdff9be3feffffffee5effebffffdf3bff7fff7f7ff947eb7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbff875dffffffedf801377dfd4ebf7fffffd7ff438ffdc67bf7ddf7dff936e10bbc3bdfffdf7df8dfffeddffdffeefffc9ffffc78fffffffffffffffffbfffff77ff77e77bf7fbf7fbcdfeffffdff],
pack [0x7e9ffffe1fed7e1e47fffbdf7fe260e160e02c4de003fbb7787ffff87af7b19073637c7fffdf987bfe6efeedde3f87fb5f8791fffef7dff8983858380b137800dffffe1ebdec641cdf1b1ffff7e61ef97bf129f7dede3b57878fe03983d13fffffe7fffdf40fe7bbffffec1efffff0ff6af0f7effff7fffbff7f7fc0240f00ffffbffd257ffdff7ddf83f8d3ffedefdbfffbcbef7fffdeeff677fd726af7fe77fff7ffefff7bffdb27977fe7fbfefbbf07f1a7ffdbfb7fff7df2fbdffff7bbfd9dff5c9abdff9dfffdfffbffd7ffb64f2efff3f],
pack [0x58c506186c4014003f1b8447e108e888e98dcfc7711b06dd63764377f97000342c2472db0746701eff46c1b741861b1005000fc6e111f8423a223a6373f1dc58dd90fdfe5c000d09017cb6c1d19c03ffd92938da000300063be60c139fe71b4000600c05ecc18723ff0008047830c36000806186c0100fe3683bcc184e0830639020007911476c970391d1b86dfff86c2b400c30d802800fc76123f843a223a2637cf1dc6fbfdb03801823628ed92e0723a370dbff0d856fd0030c3600a003f1d848fe10e888e898df3c771f7fb607003041b],
pack [0xf9f7fffde7ffffffffcafdffbc9fffffffdfffbbbffefefbafffdfffffbfdffffffffffff7fffdafebc5bfbeebff79fffffffff2bf7fef27fffffff7ffeeefffbff7ffffeff7ffffffffffffffff6bff156effc7fdffffffffe7dffbff6038ffbffffffffb5bff7efc00fff7fba7ffffffffffffffffffff7ff7e67ff7fdf7ffdf7fdfff8ffefeffffffffff77fb922fdfd5fff3effffffff2fbffdd27ffffff7fffebefff9feffdfffffffffdfdfffffffffeefff45fbfaba3ffcfbfffffffcbefff749ffffffdffffafbffefdffbfffffffef],
pack [0xfff7fffffff3ffffffffffffff7ffffffffffffeffffffffffffffffffffffffeffffffffffdfffff7fbfffffffffffcffffffffffffffdfffffffffffffbffffffffffffffffffbffffffffff7fffffeefffffffffffcffffffffffffefffffffff9ffffffffffffdffffffffdfffff9fffffffff3fffffffffddffffffffffffffffffffffffffffffffffffffefdfffffffffffe7ffffffffffffdfffffffffffffbffffffffffffffffffffffffffffffffffffbfffffdfffffff9fffffffffffff7ffffffffffffeffffffffffffffffff],
pack [0xfff33f75f6d3ef77ffc0d775c035df1adf1fd3febffdffffffbffdbfbffefb6fcedc8bed24f8bfdfffffffffffdd7db4fbddfff035dd700d77c6b7c7f4ffafff6fff6fefffbedbf322f6fb493e2ff7fffffffffffffffcfffddff9ff6effffffffff9ffbfff73feddfffffffffcbafb69ffbbf5b7d3ff771ffffc8935fb3ff4afcefffffffffb6dff9ff6e2fef927ff75bd5dfeb6fa7deeff076dd700af6fe76fff6ffafff7dfff724d76ff6ff6dbff3fedc5fdf24feeb7abff7fadbe9f7bbfc1db75c02bdbf9dbffdbfebffdbffee49aedffb7],
pack [0xfff7fffffff3ffeffffffffbff7fb73fb73e73b65bffb6f9afd6dffcd5b956db3dbff7dffffffbbff7ffedbe6bfffffcfffbfffffffeffdfedcfedcf9ced96fff5b7ff356e55b6cffdedf7fffffeebfffef7d6cdb5fffcfffbf41ff6fd7fd9b6bfff9ff7fa1ffedbfff8058d3647ffff9fff7fffff3fefffd6d7c43febf7ffffadfffffff6effffb7ffefffedfffefffffffffffffe7fdfffffffeffdfecdfecdf9ce797effeaed9fbaeddadfffff6fffdfffdbffffffffffdfffffff9ff7fffffffbff7fb37fb37e739e5fbfd5db3f75dbb76f],
pack [0xf9d321daebb3bfebffff6dfbbfffbeffbefffffe5ffe6dfdffadbdbfab7ebfffdfdfdbbf3ffffffffff49b7f7ff6baeceffaffffdb7eefffefbfefbfffff97ffab6f6feadfaffff7f6feefcfffffffffd3eefffb6dfffcfff9fffffe7bffff6dbfff9ff3ffffffcff7ffffffffc6d75d9dff7daebb37efffadb7fffffbeeffffefbbffffeffedbbb6ffdff3fff9ffee5b7ffffb5d767fd7fffdbbedfffeffbeffbffffb7ffbd5de6fcffeffcfdb776dffbfe7fff3fdcb6ffffffed75d9ff5ffff6efb7fffbfefbfeffffedffeabbcdf9ffdfff7],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2305 47 (marked) [ pack [0x10080004010],
pack [0x10080004010],
pack [0x400000000000],
pack [0x10080004010]]),(inflate 2305 47 (marked) [ pack [0x7fffffffffff],
pack [0x0],
pack [0x7fffffffffff],
pack [0x0]])] (inflate 2305 47 (marked) [ pack [0x0],
pack [0x3eff7fffbfef],
pack [0x1f77f401ef],
pack [0x3ee0080bbe00],
pack [0x3eff7fffbfef],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x10080004010],
pack [0x410080004010],
pack [0x410080004010],
pack [0x400000000000]]))),
(let baseCode := [ pack [0x96d895e62018369506a921dec9675c55c5ae2ac5ae295f54db3616e2851a90db055b14b9a588a69a5a058a9b2901984494bb132958ab24222b5eaa43b514bcc224ea6f6a359b224088284b89226a4a544c688408c8a99a2b0a492098d0a1432ad22a4121a4ac8aac84110cb550945691090cb552128aa63e5486725897a631312a6342850cbc9650d728ad22830b74b48812198ec25c49135252a98d1022a6e5520ce294aa5f2a41b89354a0aa72a42c9554c7ca90ce4aab24223a631312a7f1ca555a544b6619bacccb710892b38844971c488909944458542442239b29066112b0aa5147362a18c4535aaa14a8bd3189894fc4e5254d0d4d29316d24b360ad,0x5fab53bd36becaaeea6f7a7d9a5ba9ab6e5adc6c6a8c88d8a99aab0ac962bcd2a54baaf2aac363b4ac8aac84110cbd58b4f7951b1ebd5a969eb6bed6a77678d7b635353b734a952ebc9650d769ed328b4b74bca9363dced2dd4d5b72d6ed8d54a2a6ed5aaee6b5ea5f6b55f9b7d5b2baf6b52d9dd6d7dad4eeceeba62a7b635353b7f9da5dda74db765dbedddf792abaf3c955d79d4ccb4bb664da5c2552279b69976557b4bad94fb6ab1cd4775bab14e9fdb1a9a9dfd4ed35dd4d4d29b3e7692568bdb12bcc40c6c8a8d5b682c8d3455b14b614b0aae452ac296816284b95489accb2b2ad4964b24222b5eaa43b514bf4e394e5555f60923b95b65149241141,0x88a12a22354c72c5894192c1c4ae295a2ab8a146ad42469c22654cd1456242c3450a353658b12192c1c90452e550c4e52557da8dc6850a1af259435e27292b7258356d08494aa44f3a62112dc712238e2446c2d8590452e550638a95358b62c822972a8627292b5bd543b51ff39ab537d9cacadd8e6373495734495b6ddb516da0b36c2d92ddb52fcd42c6caa8d7b6a2d8d345db15b756babaf577aead6a56aa5bb56adbcdb6f3af6d66ba62a7b5fab53bd36bf6e3b4ed5ddf72967bddb751592c3545d6da97e72899379526bda5dec9675c55c5ae2ac5ae295f54db3616e2851a90db55db15bdadaab6974583517ada95aa9b6995d955d4bf5b2d58aba62a7b,0x2e550c4e5255792943510ced46c3450a359183043042338e2a54d2364b06ace9b67201a909dceddb25f94cb3b257289685ad0b56a122ac558b5c52a7119a7119b509190452e550c4e52557ed46f2589ca4adb152eea66b509154a4504861531cb1625064b0712b8a571428d5a848da4424353658b12192c1c90452e550c4e52557ed46c6850a1ac8c18218211992943510cc4e525691b25835674b39035213db9dbb60b60b54d5714ad155c50a355a848ab48aae916142a91354c72c5894192c1c4ad42469c22654cd1456242c3450a353658b12192c1c90452e550638a952b92ca1af6a370d1428d7e38a9537258356d08494aa44f3a611155a848ab4455745,0xc3372d9adc222959c222979e29b14b614b40b1528165635c49135252b25852c2970525921114a555214a885fa631312a7d8248ee56e389112132888b0aa50a39b2906611258542422239b150c622b5aaa14a8bd3189894f1c54a93d0d3532d9aca8d9b8b5c55c558b5c52bea9b676296c156c52e697b259d616e2851a90db28a49208a0cb6c4af31031b22a35490ec4534d91204415895e6206364546adb41646c15b76d45b682cdb4b68b76c97e562cec95ca458ab16b8a568b5a2d5a848aa7119a7119b509190452e550c4e5255792fb51b8e2a54db15977533714ae2851aad42455d22c2855226a98e58b12832583895a848da4424353658b12192c1c9045,0xc53ed9687348d6e2e125113cd8e8eb157ad5d1b557e9ac4c6af8eaa56be969a9b6dde72a35c5ae2ae2ac5ae295f54db3bb6b72bb76d7b5bd92ceb0b71428d486d95524b165275b6a5f9a858d9551aed8f72ada5d160d45ed4bf350b1b2aa35eda8b6368bdb16b40b1424208858d71244d494ac964844529554852a21792e3114d2a259b5915590822190971244d494a898d088119153345158924161a28519569152090d256aa128ad2212196aa425154c7ca906e24c4b92ca1ae98c4c4a9868a1465f28ad22830b74b48812198ec25c49135252a94a05539520b12554c7ca906e24ab1a10454dcaa431ca5552f95219c96ac9088e98c4c4a9e714a55f4a896c,0x1be7e67d509b99f4c976b26d57ebaabd0e6aaf4ab53522c5a9c8ac6d53ed915590822192b71a55d594e8d8d28911b15334555892c569a2951d56b1562d2da56ba3aaed625a5d6ba5755d6d7cb94eea6c6b92ca1ae9ac4c6ada68a5475faaeda2934b74b5895a5daecadc69575653ad5b15d79729b535d6d7cb94eea6bb1a51454dcba575cad752f9d2bbcb7acd1cae9ac4c6ade754b5df6aab6ecbb76dbbdd22ad79d22ad6c5ad8ad50928a256bdc69575653b359a395ca55d2b6aa95e4bac55b6aab66fcf16ddb5bab5b15aab62b3b5ee34abab29d9aead756bcbbacd1cae52ae95b554afd35898d5bed37577bb75c68ab2b9c54dc5d6],
pack [0xe7f25fcd6bb555332dfdbcf2a93371771738bb97f0a59f029f7c5f9524cc9cfe779e557fef36ffbef0d7333040d54131d9c46a7672ee83297ce1019208bb3a098ee14c1169beb3e9aebef020c944148ea8c22aa99323449051964b36231e2dcf29d4935adb396f3a4a94d6e80ca2fd4e9ad7e80c945cddc0832505356710048419588c78b73c568d6745cc146d53fdea7735afdff781064a20a4651846a68c080caa0461cce0419541669d1afe8419214c9bb81064a0a64e83297100484197e8110c9822d3fdeff65b9fecb73fe765b9feb106dbde236ef37e711a763040d504c7e6fe8dece08194123631019045f8802420df900890df5f1f60abd47de7caff,0xe1019208bb3a098ee14c1169bef020c944148ea8c22aa99323449051964b36231e2dcf29d4935adb396f3a4a94d6e80ca2fd4e9ad7e80c945cddc0832505356710048419588c78b73c568d6745cc146d53fdea7735afdff781064a20a4651846a68c080caa0461cce0419541669d1afe8419214c9bb81064a0a64e83297100484197e8110c9822d3fdeff65b9fecb73fe765b9feb106dbde236ef37e711a763040d504c7e6fe8dece08194123631019045f8802420df900890df5f1f60abcea3efcaffe4bf99dbaa8399bffc2b9dc6179e557ddeeef3996f3bbdc35ccad02032510144693a35cae83297ce1019208bb3e20022080c9fd6957f7ffd8a32c93636,0x2548241919bb891222914918ab38a571bce5493338122630954f1a222208a48888d15e6002045100189a931800048000806700499108d12cf15a359c0004026003127a22a24243277ec92a3f8c00a718014f8bf17a93180004400040272fcbd498c00024000402660012009fc0004027000100902ee7e7247e7221fffffe15cf0ae7f9bf3bffe4bf99dbaa8399bffc2b9dc6179e557ddeeef3996f3bbdc35ccad02032510144693a35cae83297ce1019208bb3e20022080c9fd6957f7ffd8a32c93636e7f25fcd6bb555332dfdbcf2a93371771738bb97f0a59f029f7c5f9524cc9cfe779e557fef36ffbd67d35d7ef0d7333040d54131d9c46a7672ee83297c,0x80004800080678aa3594d680248888d15944489389295b000100912400624dfbf576698b64f9fffe17f309abe17e613c17382e78091339772e714a8c0538c053e0489a93180004800080678024f150001009e541ff8cfc04899e12a446366ee24488a452462ace295ca926670244f12a231e6002045100189a931800048000806780249108d12ca22449c494ad8aa3594d68000804892003126fdabb6b16c9ff3fffcafcafcfbdc52b8de72a4999e0244ce26f390a0a9090c99bb891222914918ab38122630954f1a222208a48888d15e6002045100189a93180004400040338ad1acc012622234567c0004026003127a22a24243277ec4aa7e0244ce2379c88,0xbdfe6573f995cff3995cfe30bdef67ddee2ae67455d24e802246042125777bbbdcd6f708b8de70084b206d9f008080897f36e6fdffce045777c12bdeafe8af670044c088af57e708a76300859018e3010b206f80404045e0102057f3f7c66573923f3e2e71771772fe14b3e053efdecfade7bd9ffbcaa4cdc5f9524cc9cfe471164ad1d73f92fe676eaa0e66fdbd7ab7fdf59f4d75f25fccedd541ccdffe15cef95ffff8573c2b9feefdafff85fcc46af85f988f2ee5ce295c2e70b9e0244c8c0538c053e0489a93180004800080678ae00930001009e540ffc67c52b9524ccf012267214152121933771224452292315670244f12a231e6002045100189a931,0x57b38022604457abf38453b18042c80c7180859037c0202022f008102bf9fbe332b9ce48ff1738bb8bb97f0a59f029f7ef67d6f3decffde55266e2fca92664e7f2388b2568eb9fc97f33b75507337edebd5bfef59f4d75f92fe676eaa0e66fff0ae77caffe5ce2ae66708a9d93a008918108495c22e379c0212c81b678ac80c6c81a9bef2de749529adbe0089181084d518225532646888c822c964c4478ae786aa4ace6d9c10b86f8d559cfc10970d9bb80124c092ab38ad1acc020202253111e2b9f86cc847553fde35759cfbfef802246042125d157f4024984949bb80124c0929230454d180109640186670084b20653845c6c02020225c042149f206a7f,0x1fad22a64d4a8a9945db35b65dce2331db48cc73fe7f7faebfeffbde6dff2de749529adbe0089181084d518225532646888c822c964c4478ae786aa4ace6d9c10b86f8d559cfc10970d9bb80124c092ab38ad1acc020202253111e2b9f86cc847553fde35759cfbfef802246042125d157f4024984949bb80124c0929230454d180109640186670084b20653845c6c02020225c042149f206a7fbdfe6573f995cff3995cff9738ab999c22a764e802246042125708b8de70084b206d9e2b2031b206a6fb185ef7b3eef715733a2ae927401123021092bbbdddee6b7b845c6f3804259036cf80404044bf9b737effe7022bbbe095ef57f4],
pack [0x5c46029118830108e01c84401000c20c20e106209912ffb971910208ca23c248d0f0a3149c621419cdb0ff46f6b6779b7e6ed99fc418da5cde35dd756e6ffbbcdbfcbedcdf488883619f36f6b99db1abff3759c67df433edace1f2659ec598b9a48be6c67de200e1312a218ee979b12436328eebaf37f3ebbaebdcafff7dee6ed7d67b1662ff2f621ff37edb18ee2089216c656479b7b5cced8d5fe6ed99d1beebb3bf3b7f35f576ef2df356199dd7572bfe7d775d7b95f8da5cd7dee6ed7fef7cebfdb9be30449531352a626a69531352c3b467e66a33c60f9bb19f46f699de6d8c19a83e8ddd27b9af85dd2b737bef7376bfbbbe5eb8682836c6d6ef691818,0x35dd756e6ffbbcdbfcbedcdf4f36f6b99db1abff3759c67df433edace1f2659ec598b9a48be6c67de200e1312a218ee979b12436328eebaf37f3ebbaebdcafff7dee6ed7d67b1662ff2f621ff37edb18ee2089216c656479b7b5cced8d5fe6ed99d1beebb3bf3b7f35f576ef2df356199dd7572bfe7d775d7b95f8da5cd7dee6ed7fef7cebfdb9be30449531352a626a69531352c3b467e66a33c60f9bb19f46f699de6d8c19a83e8ddd27b9af85dd2b737bef7376bfbbbe5eb8682836c6d2b77b18188c0503060012440313607868a0f0a311438a1e1725e28736c3ff36fbae67771d5fe6ac3f8da5cde35dd756e6ffefbef9beebfe1b2cd14c91659c3e6d8c,0xd030838087c6d26ccc64b2647de112c403823288e0851301400181999db30816662c079b6dd984fb646ed98db6e12bb64e3fb3278ce60c83fcbd887d5db271ff6c8dc19c041130829044808c90ac0921581210420ef9adb6e096f3269c411076cc6db7095db271f09b85664fd6f3269f576c9c7b15292182129104492489b03cd81e230470488c0503060012440313607868a0f0a311438a1e1725e28736c3ff36fbae67771d5fe6ac3f8da5cde35dd756e6ffefbef9beebfe1b2cd14c91659c3e6d8c5c46029118830108e01c84401000c20c20e106209912ffb971910208ca23c248d0f0a3149c6214111106c339cdb0ff46f6b6779b7e6ed99fc418da5cde,0xdb6e12bb64e3fa19807201d99396662c073336486494075bcc9a789fed91b841189104c410484488806010808804021040e081cc4289e20c41c225c0600c060082144ed98db6e12bb64e3fd993fcb576c9c70a284405262144f30819211bf1b49b33192c991f7844b046511c10a2408090879b6dd984fb646ed98db6e12bb64e3fd9938ce60c83999b24324a03e5d887a21abb64e3c4ff6c8dd2080c11882089489110110120030006001c018007310a278800e0c5b0644c207c6d26ccc64b2647de0851301400181999db30816662c079b6dd984fb646ef9adb6e096f3269fa1cc03ecc9e5998b01fd6f3269ff6c8dc19c04113082104a041310a2781007066,0x89250214940853094085304070a211439a61fcc4c3fe9b6b1c4cd091fc50e2870b25c2c2a4f1a6e3ab327ff6dea6ac7f824a24532485604f4c90278819881f46b608da29c40f1ac11f06ae11d4c784dc2b327b6f53563eb79934f8282025021931b0801c00c00c013001ff30e221442243c288527044a2310200c003c24832c61f24c42e230140c180049100f632210a0c4441b0cc60281830009220189b03c23031226c0f360788c1181222019013122012024018038003101c407310a27c0600c060082144ed98db6e12bb64e3fa1f664f5bcc9a70a2c220a1000600c003988513c18b60c89840f8da4d998c964c8fbc10a2408090879b6dd984fb646ed98,0x40fa35b046d14e2078d608f835708ea63c26e15993db7a9ab1f5bcc9a7c141012810c24c6c00e006006009800ff987110a21121e144293822511881006001e12419630f9262171180a060c00248807b191085044441b0ce30140c180049100c4d81e118188039a61ff1ac647fa6dac71334247f0b0a93c69b8eacc9ffa1cea63ecc9f09c001c2220403a6dac71334247fc6b4388fbe066676cc3e40b331605cc205f2423ef0dc2b2604048450dc7564fe7d6d1cab827ffa1cc03db7a9ab1f2ccc5817fb27ecb10ee20810148452469b6b1c4cd091f3130ccda391c13fe7d6d1cab827f8d6323836dc7476ce3f1ace3ab623e161525b7a9ab1fcdd8d3ffb327c6,0x11424cc983013327a22cdc5982b0ddd63937759c7cece61c249aa108c944001c2220403a6dac71334247fc6b4388fbe066676cc3e40b331605cc205f2423ef0dc2b2604048450dc7564fe7d6d1cab827ffa1cc03db7a9ab1f2ccc5817fb27ecb10ee20810148452469b6b1c4cd091f3130ccda391c13fe7d6d1cab827f8d6323836dc7476ce3f1ace3ab623e161525b7a9ab1fcdd8d3ffb327c6089250214940853094085200e6987fc6b191fe9b6b1c4cd091fc2c2a4f1a6e3ab327fe873a98fb327c27820385108a1cd30fe6261ff4db58e266848fe2871438592e1615278d371d5993ffb6f53563fc12512299242b027a64813c40cc],
pack [0x3c4181a0e67ce2ff9f8a7347daedc40c40e206009a08ffdc71108236e197b9480070009094180c194c20df87bb20bccc3c6b111bc0186c060f36ee61b70dfde661ee3f6e170877701c4c27db323b6b53de35e5646ff87f7fdf7bb98bf9f3e6799b6f70316fe1a1e3dd879b87701c10db018987730383e36f5cc27a4fbfef7b7b66efe7cf99fd8ef9bf383f6fc6be2086da031304613ed991db5a9bc6b111e1f77305f39c3e37ba60bc917224093ae60e937c6deb984f49b86c061ef7b7b66ff3ee737edc2e2f339bccc337998631bccc3306d80584d40340071ac11b87bb02f330800910370f6e09eccbc6ee0db83f7bdbdb2fedf7672808483b706b00310408,0x36ee61b70dfde661ee3f6e170c27db323b6b53de35e5646ff87f7fdf7bb98bf9f3e6799b6f70316fe1a1e3dd879b87701c10db018987730383e36f5cc27a4fbfef7b7b66efe7cf99fd8ef9bf383f6fc6be2086da031304613ed991db5a9bc6b111e1f77305f39c3e37ba60bc917224093ae60e937c6deb984f49b86c061ef7b7b66ff3ee737edc2e2f339bccc337998631bccc3306d80584d40340071ac11b87bb02f330800910370f6e09eccbc6ee0db83f7bdbdb2fedf7672808483b706358010408830360f1fc6dfff113106870c070009001800e2610e00330837c27ddcc8eeeba9ee4483d86c060f36ee61b70dffdf7ddf7737e0002118490fbef7703e3,0xefbb5f776fe7dff7ff72dff37fe208c2878db865e360cbc6fe33e3ffefffc76fff9fef9bfeffe2dff37ffdedff787dff77bfdf97ffdfbf77f63be6ffeffbbdfbfe6fc3ef7b8cfe7a107f775ce1f711c3ee2220440fddcdff793fdfbf5c01007fef6ffbc3effbbdf8fde1bf2fffdfbf5ffbfeef7dc4313979b31edac924898834c41a20040048830360f1fc6dfff113106870c070009001800e2610e00330837c27ddcc8eeeba9ee4483d86c060f36ee61b70dffdf7ddf7737e0002118490fbef7703e33c4181a0e67ce2ff9f8a7347daedc40c40e206009a08ffdc71108236e197b9480070009094180c10eee038994c20df87bb20bccc3c6b111bc0186c060f,0xdff787dff77bff5feeffbbefcbefff9fefffeffeffefefff7efd765f7fcdfa41163edab3cf4e448860ec6ef5860d8dd1a0e341cdb065e00c01c411f1b8cf1b8c8d832ffdedff787dff77bfefcbf63fbfeef7001e443626d832f377dc9cdff9f7fdffdcb7fcdff88231b70cbc6c19477c4e6f9bfeffe2dff37ffdedff787dff77bfefcbffdfbf77fff7ff7ff7f7b1be6f79bfdff77bb2fbfe6fc20f5bcd679e8988910c10c1fdef18d6343c7dd76f36c19787a1e3fbff733f9efe7dff7ff72dff37fe360cbc6fe33e3ffefffc76fff9fef9bfeffe2dff37fddcdff793fdfbf5ff5ff77f7e5fbffe7fbfffdfbf5fbfe6fc3ef7b8cfe7a9077f3b36c1978ed0f1ff,0xe673bf9ccefe731cefe733c70300190019941bc9a83df13fdd99fbdedec0060031210c7707279bf7b0df96ffff7f7f76f84819461270fb88b89ec468409341b87fb93f77542079b719bc7f786fe73c7ef0df93ffbfbfbaffefdfab84821bbf9cedc1c8c1c60c60c413635fffae320032101c0064251b61970823eebb7b948fdffbb93f39e20c0d83c7f1b7ffc418a1c060c3bb80e24181b078fe36fff88988342081122620d3106880104122183a1eac618343d4418838c6b0c1c30736c197f1b8cf1b8c8d832ffdedff787dff77bff5fbf2fff7efd7001f2213918d63eebb79b60cbc7f7fee67f3dfcfbfeffee5bfe6ffc6c19477c4e6f9bfeffe2dff37ffde,0xa0dc3fdc9fbbaa103cdb8cde3fbc37f39e3f786fc9ffdfdfdd7ff7efd5c2410ddfce73b70460e306306209b1afffd7190019080e0032128db0cb8411f75dbdca47effddc9f9cf10606c1e3f8dbffe20c50e03043bb80e260c0d83c7f1b7ffc44c41a104088839941bf9b7466fc4ff7667ef7b7b1dc1c9e6fdec37e5bff5f7f39f7e57494743c7fb5f77c4ff7667ef7b7be6dfaccdff8fffbfff773b7ffcff3cddf7b939b7f1ef07923be27331ef60f27c6dfed93f6d7dff5ff77ffdfdfddbdfff3fcff793f7fcebe208efa273344713fdd99fbdedb26a049fdb27b6b7c6dfed93f6d6fcdba33e3fef61bfe79f9bf7b0df9ae3b8397fdfdfddbffbdeb7fdf95c5,0x1173777ff8f1ddffff37f36fc3b8eeef843bbbfe130311e31b651ef73644743c7fb5f77c4ff7667ef7b7be6dfaccdff8fffbfff773b7ffcff3cddf7b939b7f1ef07923be27331ef60f27c6dfed93f6d7dff5ff77ffdfdfddbdfff3fcff793f7fcebe208efa273344713fdd99fbdedb26a049fdb27b6b7c6dfed93f6d6fcdba33e3fef61bfe79f9bf7b0df9ae3b8397fdfdfddbffbdeb7fdf95c5e673bf9ccefe731cefe73220e6506fe6dd19bf13fdd99fbdedec7707279bf7b0df96ffd7dfce7df95d25e381800c800cca0de4d41ef89feeccfdef6f6003001890863b8393cdfbd86fcb7fffbfbfbb7c240ca309387dc45c4f62342049]]; let ends := pivots (width 14261) 15 baseCode; let startsPilot := (width 14261) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 14261 startsPilot (fun x => ([ pack [0x1d3548807e6a012bb829dbc08077c827f821e8e5fdc14cd52201f9a804af6f0201df209fe087a38ffb7cc3f8134fe063d5559fe23aff88fd7be1fe0281f9ff20a5a41e019e7fffe85c03fc0c27f727050fe029781e05aa09e0267f42e01fe0613fb270547f014bc0f02d504f0133],
pack [0x3dffcac2fffe43fffe2bfff08fffc93ff86ffffdfff15fff2b0bfff90fffffc23fff24ffe1bfffeffb7dfff897ffe3f7eff7ffe23fff8eff7fdfff2a85ffff28a5f7fe09fffdbffffc23fffc37ff7f25ffe6297fff05ffffe43fffffe11fffe1bff7f25fff314bfff82fffff21ff],
pack [0x3feacac2c3d243d46a228e1086dec93f78610c1001b0587e010bd0f00befe7c0264f003c20390feffdfdf4f894ebe3f7db779be23bf78effcdf93f2a85799f28a5772609fb7efc007421a05c31946505576629615d05ea2be43f9ffe6013fc200333b21dce100ad7100bee79005f],
pack [0x61f8042b43c02fbb60b79f00993c00f080e43fdff5117ab2b0a0f490f5038421b7b24fde184304006f88090900b42531002104220a50a8c803132020109122001070209e0237fffcc027f8400673b21b9c2015ae2017dcf200be003a10d02e18ca65052bb314b0ae82f515f21fc],
pack [0x22c7ca02b1c4425466222c300f9e4110184f3f9d7f31131f280ac7110950b0c03e790440613cfe6dfffd7c9094bbc3c76af3704205e70c0f850f332a052f12280174e20893e5bef7e02007fc15197824e8a4201fa50015ff6413f7bf01003fe0a8c7824f452100fd2800affb209f],
pack [0x1c3540005fe80104f801af40043b0010e82ff0a17fc00cd500017fa00412bd0010ec0043a0bfc285fb7c5f90033fc003a4f17e400cff000e338ff200018ff2000180d8000485beeb700105f416786c00e8a0002fbc00825d8004775b80082fa0b3c6c00b4500017de00412ec0023],
pack [0x3fdd02c0983e42eb160b70b08be10928804e975880b05b740b0260f90badc2c22f8424a2013a5d6204816b6807d4e1b5bf85e5a0174b8676fe76cf2885d66f08a5d3fc00ffda411c8c22fa2022ee1b21be86084ce30575b4043808e46117d1011771b219f4304267182bada021c0],
pack [0x23facac2effe43bfde2bd7f08f6dc93ff061ffed82f15feb2b0bbff90eff5fc23db724ffc187ffae0c85bf6887f423b4fff6efa03f1886f3fffecd2884f6ed08a4f7fe09fffe4317bc23dff8379b5f25f7662977ff05dff6e43f98bde11effc1bcd5f25fbb314bbff82effb721fc],
pack [0x186548803e4e002b8c28f3e08864882778204c70806145952200f93800afcf822192209de08131c200009490902b02d21a221a4228b40aa8c8b9302200099020800702096020010c9c03e3dc11841f21caa4201f270015f244118864e01f1ee08c21f21a552100f93800af92208c],
pack [0x2ea8ac2439241d4560b34b00fe90138f02ff30c42b05baa2b090e490750d2c03fa404e3c0bfcc290485eb6807d4a124f597e5a0174a8453b67ecd2884f6ed08a4f3fc006d9a409fa82218a0267b5224574629215904ea34803c04fd4110c50133d52246ba31490ac82751a401e0],
pack [0x9a8242edb643ffe8200f4087dec83f804e3f6cff41026a090bb6d90ffe3d021f7b20fe0138fdabfb793f6083f403b06fe4ef802f1806e17fc6cc0880f66c0820f3d8007fddbde37021fb7817e3240435420976db05ffebe41fef1b810fdbc0bf124045aa104bb6d82fff5f20ff],
pack [0x1e000000000000000000c00000000000000080910000040000000000000100000000000000020244000000000000000000000000000000000000000000000000000000000000021000000400000c4000000000000000000000001080000020000064000000000000000000000000]][x]?).getD 0) (groupPaths 7 (width 14261) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x105fffff1fffc7fdff47fbffdfbffdffff7ffbfbfffff1ffffedffff7e3effffff1c711800990a001ffdb8fbff1fffffef83ffcdfdfeffbefffffffff7fdffffffe1ffffffffdffffffe3fce00000015ffffffffffbe1fff7fffffffffffdf0003ffeff6ffdffffe7fffff63fbfffbfffffefffffff1fdc00c30001dcffffffe2bfbffffdffe7ffffffffee1fffffffffffffffffffffffffffffe7ffffff87f3c08002de001a31a1600c0afffffff7bffffffc7fdfffde7fffff63fbffffffc7ffffffffff7ffffffc7fffe38028002c0417ffffc7fff1ff7fd1fefff7efff7fffdffefefffffc7ffffb7fffdf8fbfffffc71c460026428007ff6e3ffc77ff,0xea1dfffffffffffffcffffffffff83fffffffffdfff57bffff7df0f7ffffffff0e90ffffcbfff007ee22de2014614dc8802822c15fffb7685dffbbff520ffff97ffe00f483fffe5fff803bbfffff138c200d370200db066f7ff7f6fef7f7ffffbe0fff37f7fbfefbffffffffdff7ffffff87ffffffff7ffffff8ff3800000057fffffffffef87ffdffffffffffff7c000fffbfdbff7ffff9fffffd8fefffeffffffbffffffc7f70030c000773ffffff8afefffff7ff9fffffffffb87fffffffffffffffffffffffffffff9ffffffe1fcf02000b780068c68580302bffffffdefffffff1ff7fff79fffffd8fefffffff1ffffffffffdfffffff1ffff8e00a000b,0xffef8001fedfffff7fffffffffdf0fffbfffffdf0fff9bfbfffefef7f7ffff7f8fffbfffffffffffffd7feeffdffff87fffe7fff803e1b00538c0005ff8affdfff7ffffffcffffffffff83ffffffffff7ffffffff0ff0ffffcffff007c60c5f843be00187df000016738400e5900c13d8fff3fffbfc7ffdfffffffffffffebff77feffffc3ffff3fffc01fb00509b80002ffc77ffdffffffffcffffffffff83faffffffffffeffffffffe1fe1ffff9fffe00fdc43bc401878fa000163062cdc8801ab041827b1ffe7ffc07ffffbfffffffffffff9ffffffffff07fffff7ffd5effffdf7c3dffffffffc3a43ffff2fffc01f185f08b7c00539c200a40b057ffed,0xffffffe3fa070000015efff7efff7fffffb7fffbf8fffefff7efffffc77fffff8e11cc004435000ffffc77fe3fffffffff7c000ff6fffffbfffffffffef87ffdfffffef87ffcdfdfffffffffdfffdff3ffffff87fffefffffff1fc270086002dbfffffffe7ffffff15fdffffeffe7fffffff7fe1ffffffffffffffffffffff9ffffffe1fc634878000b3c0064430302bffffffdefffffff1ffffffffffdfffffff1ffbfffbcffffdfc7f7ffffff8ffff81c0810086105fffff1fffc7fdff47fdff7dfff7fffffdffffffe2ffffffffffbffffffc7f40e000002bdffefdffeffffff6ffff7f1fffdffefdfffff8effffff1c239800886a001ffff8ffc77ffffff,0x5afffffc17fefff7bfff7f7dffff83fffff7c1ff801fffffffe7ffffff15fdffffeffe7fffffff7fe1ffffffffffffffffffffff9ffffffe1fc634878000b3c0064430302bffffffdefffffff1ffffffffffdfffffff1ffbfffbcffffdfc7f7ffffff8ffff81c0810086105fffff1fffc7fdff47ffffffdfffdff3ffffff87fffefffffff1fc270086002dbeffbefffbfffffefffffff17fffffffffd]; let hi := pack [0x6c1a000008000200000000400204002000000000000000000001000008100000000038e87336284c06002430000c00000107c002202010041000000000800000000120000000000000000003072e07aaa000000000041f0008000000000002031d4001001002000000000009000000000000000000000020b32c6a1e0100000011400000000010000000001100000000000000000000000000000008000000080c0e5c0d203e254e5e8de03500000008400000018000000100000080000000000000000000000000000000000071d739d1b0680000200008000000010008100080000000000000000000040000204000000000e3a1ccd8a130180090c0030000,0x522000000000000010000000000040000000002000a840000820f0800000000d040000004000c000000201e281eb00660100802a0000814800000000010000080018000040000200060000000000c019802c01980200800000001010808000041f000880804010400000000200000000048000000000000000000c1cb81eaa8000000000107c00200000000000080c750004004008000000000024000000000000000000000082ccb1a8780400000045000000000040000000004400000000000000000000000000000020000000203039703480f895397a3780d4000000210000000600000004000002000000000000000000000000000000000001c75ce74,0x1028ea00200000800000000020f80040000020f800440400010108080000001000000000000000002801100200000000000000600020002c01180a0005002000800000010000000000040000000000800000000f000000000000c0039f2200004034678201fc7098023010a41402c0100000000008000000000000000014008801000000000000003000000216008c05000080020000000010000000000040500000000001000000001e00000000000180000004034678005fc0e9cf91300460214128058020000000200000400000000000002000000000008000008002a100002083c2000000003410000001000300007a00008078ac0198040200a80002,0x5e02e07aaa10008100080000040000404000000000000000000000001e83387ba02603000020001800000000081475001000004000000000107c00200000107c002202000000000000000040000004800000000000002d82970c1d040000000080000008a00000000010000000080100000000000000000000000200000002029cb7017034c0789bb8780d400000021000000060000000000000000000000000020000200000000000000000e0778e770c1a0000080002000000002008200080000000000001100000000000000000000bc05c0f55420010200100000080000808000000000000000000000003d0670f7404c060000400300000000,0x2500000368010008400080820000780000083e007fe0000000080000008a00000000010000000080100000000000000000000000200000002029cb7017034c0789bb8780d400000021000000060000000000000000000000000020000200000000000000000e0778e770c1a00000800020000000000000000000040000004800000000000002d82970c1d041004100040000000000000880000000000]; let ij := (mergePlanes (inflate 9443 7262 (minus lo hi) (lookup2 7262 15 623 22 [ pack [0x703a],
pack [0x301f],
pack [0xfc0],
pack [0x7fff],
pack [0x1311],
pack [0x7908],
pack [0x4080],
pack [0xf3f]] [ pack [0x280e18],
pack [0xe18b8],
pack [0xfe006],
pack [0x3187ff],
pack [0x34a384],
pack [0x3fe7e7],
pack [0x318011],
pack [0x0]] [ pack [0x7e001e400fe829efffff7f03000007ffff4a847a50f23031a38001c0673ff13fc0b6af6c400380392a41aa83af34b130322a112940c00009bfd124e24921fd267c639f98104df8cc403c07405d0433e519f6a8bea0e3b40b6407bd3fff0bf76fdc189edbf7eb939da60838607d0cb018a52231245803ed38f73ffa112ef88149600044638c1b4bd65e73190f805c4eac8900714a4d6248b002300ff03fdb55fdbb710000a3f000f2007f414f7ffffbf81800003ffffa5423d28791818d1c000e033ffffdfffdb57b62001c01c9520d541dfded8d8f95508d4a3e00004dfe8927124f0ffd3ffbffffec826fc66201e03a0beb319f28ffb545f5071de05b01cde9,0xdb543ded2543c3c0fc0f3388f86a009220049082f31bca05410c9de75eafbb6a87bda43076b0b7bc300000d094912201248408d5fe000009244884921f76d50f7b4878081f8007cce27e12f7aefefdbffdffe8f0d1c949122152487abffdeff023f00f01248910924561872878bacf8f87de80053fb7ffbffd1018392922442a490f77f7ebffdeff023f40f412489109247618728ecb8f8188fde80000f20c9064c60e41be4b18390fd9000e0d81a1d1ae7f8ffbf77e83ffe17eedfb83128b7efd72623441040c0180000314a446248b007da71ee7ff4225df10292c00088c7183697acbce6321f00b89d591200e2949ac4916004601fe07fb6abfb76e200014,0x8e209bd9b5ffffcffd51fd5fff54fcfffad6d6c48646f6944e307da71ee7ffc2fddfebffe17eedfbde9a51346fe6dae7ffd7f98fdb7ae95b569f6b7ffffbfb7fffffdf6d6bf6dbaffbf81ffe079003fa04f2f400007ffff4a907aa0f5ffbffb8001c067ffffbfffbfbdf1b1f2aa41aa87db5bb6bf39fe1c9508d4a1c003ffbfd994f329f1ffb6113d504d3ed7adf9f5e3f02eb40376deaa46d5a7dfff7ffffd905f59fffb8fa09bd9b5ffffcffd51fd5fff74fcffded6d6c48646f6944e307da71ee7ffc2fddfebffe17eedfbde9dfbbf4000940004a0540a2f31bd210c9de75f2fbb6a87bda4983012235bde3ed07b129224402490857f8000024912212487d,0x248892099a8818efe3b55776f5ddbd0003fffff7f6ffffffbedad7edb75ff7f03ffc0f2007f409e5e80000ffffe9520f541ebff7ff7000380cd7f1e7c715e69e2606454825501b6b76d7e73fc392a11a9438007ff7fb329e652637e6a51346fe6dae7ffd7f98fdb7ae95b569f6b6112850012e10a9f9e1e3802eb40376deaa46d5a7dd73535e741017417ffb],
pack [0xddfec8400de0292049ff3e3a80000001004a84325097f7eb5d000140273ff01fc08000013ff47e812a408a8280007a14022a1009404003f6012a00140011fc167ce39f9a4fb6af773fe3e03e8291fd5e0009df41df1c77e01bf000001205e00003eff44000eb840031ff21fc000001dca522012443e012ff0cc0240ec08dc4040408600c73eefdff0a305fff9f584eac8903f94a4d624887babff66fbfc0001c0304fffffeeff642006f0149024ff9f1d4000000080254219284bfbf5ae8000a0139ff80fe04000009ffa3f409520454140003d0a01150804a02001fb0095000a0008fe0b3e71cfcd27db57bb9ff1f01f4148feaf0004efa0ef8e3bf00fc3000,0xb6efd6dbd5edefff3ef798ef07a5fffffffffe7d0c976348a97ff23c3a3ad6ddfadb7afff95faeef5fffff689491223d249ea733b7ffffc92448849275adbbf5b6f5edfffe57bf663bc1e90bea0105d1c40005fb14094912239249cad3924097fffb7f91248910924b3fffdffac2be3f7f113ffff8ba388000bf628129224472493950082d3924097ffff7fd1248910924b3fffdefec3e3f57f113ffff473db9eefaffaebaabebfebf4a86ffecbfdfeffb80700000007c0240bc00007dfe88001d7080063fe43f8000003b94a44024887c025fe1980481d811b88080810c018e7ddfbfe1460bfff3eb09d591207f2949ac4910f757fecdf7f8000380609fffff,0x81f6d6edcf9edc013be13b72cdfdc36d840c2c48600ddfee1cf825fe19804817808fc0240bc000000051fdab7bf6de7fffff98fd9afdfedbb5fff024ff9f37fd9bfdf0000701827fffff77fb21003780492e40000001004a9032a095bfbf5d00014026bf8e1e3880007a14022a400a804000009fbe3f40950844a14003f6012900120011be16112ac7b2812861f9cbe2008ffc43766b77ab6ed7e573d35e764fa0a47d77081f6d6edcf9edc013be13b72cdfdc36cc40c2c48600ddfee1cf825fe19804817808fc0240bc0000000000003ffffffffffe8a87d0c95e357ff23c2e3ad6ddfadb7affffff9cd5ef812f8492922447a493d4bbfffff2491221249d6,0x488920198c81bf4efd6efff7bffdeffff049ff3e6ffb37fbe0000e0304fffffeeff642006f00925c8000000200952065412b7f7eba0002804d7f1c3c710000f42804548015008000013f7c7e812a1089428007ec0252002400237c251fdab7bf6de7fffff98fd9afdfedbb5fff6112ac7b2812861f9cbe2008ffc43766b77ab6ed7e573d35e764fa0a47d77],
pack [0x7ff80c800fe83ac0ec014038800004038295087ca1e7d7fbf98801c1e7dfffbfff2d5e593fc2fc125481350511a971b1e4d421b2879d3bfe855effbdfffffeffff7feffd800000013fc3e0012063fc0e060800400f1c38601bf0fd9ffe0df17fff008a800000088c25fe19f073edb9c44a44024883ec003c043ffc1ee2822c240d68a01c41ea08062a384ff49f00972d1253c8948d649107b88ff0ff8396abfd77e4fff883ffc064007f41d607600a01c40000201c14a843e50f3ebfdfcc400e0f3efffdfff96af2c9fe17e092a409a8288d4b8d8f26a10d943ce9dff42af7fdeffffff7fffbff7fec00000009fe1f0009031fe0703040020078e1c300fc37ec,0x20004080056d8fdf3ef600410020000020000020002500b2175c920428080400081001f7f0020a00000280012922442a491904028000001248910924500800102001e1fbfe55bf001040080004295052180a44715092922442e491b0503255979ff03f02491221248e1c77371832f6bffb418005f90a4301488e2a125244885c9236214a8503255979ff03f02491221248e1c7736e033cbfdfe418005f573db9ee38ee6e3058e3b9b70146ee6c1fafd7fe45c8bfffff83ffc1be2fffe011500000011184bfc33e0e7db73889488049107d80078087ff83dc50458481ad1403883d4100c54709fe93e012e5a24a791291ac9220f711fe1ff072d57faefc9fff10,0x980000004f9cdc0100010172c70dc36d84040528a01d411110780078087ff837c4803ffc1be2ffffec031110386006fff57f96b9002c140003f6307600a023f1bfc4e5ad7f5bf27f9f81ffe032003fa0d626400004038295207d41e5f7bff98801c1e7dfffbfff11a971b1e4d481b50796b72c9f397e092a1099429d3bfe855f7fbefffffefe2115084c50c727f8d5e27f5003ba64000010000fc7ff7feffd804818fc330980000004f9cdc0100010172c70dc36cc4040528a01d411110780078087ff837c4803ffc1be2ffffecfffffc0000020000121620002500b5c920428080400081001fbf00210050000020025244885492320a000000492244249140,0x511240198901be4ef94477671dd9c63fb0ec014047e37f89cb5afeb7e4ff3f03ffc064007f41ac4c80000807052a40fa83cbef7ff3100383cfbfff7ffe2352e363c9a9036a0f2d6e593e72fc12542132853a77fd0abeff7dfffffdf031110386006fff57f96b9002c140003f6362115084c50c727f8d5e27f5003ba64000010000fc7ff7feffd804818fc33],
pack [0xdc07e8000de02800480100477000000100000030008230210700014027dffe9fff000000803c03c000000000108b3e9fc0800080070000010120000000c1ff87ff7feffdae800000c03c1fbb206e33e5fe80000800e3b81f840f00201103860000008e800000279c3c09f86ff10cb23b800000000000003c040022010cf0129292971b8041ea1a069e70290f80f0062c000477000d60000000600f607f80001c03020007fee03f40006f0140024008023b80000008000001800411810838000a013efff4fff800000401e01e00000000008459f4fe040004003800000809000000060ffc3ffbff7fed7400000601e0fdd903719f2ff4000040071dc0fc03c801,0x224000c20933c07fd6000000000154004ade0000a36000d7e000000000000007e095bc0002800000000028001804157e00000000000000400000000000180001c080ccf01ff580000104ade000138f2e00000002800182afc00008600fc0f800000000098388c8e7c00900049f3ffa0695bc000271e5c000000050003000082afc00008600fc0f800000000098388c91fc03000019f3ffa0a8c24611871191cf861c4648fe391193e040200180300000007c022070c0000011d0000004f387813f0dfe219647700000000000000780800440219e02525252e370083d4340d3ce0521f01e00c580008ee001ac0000000c01ec0ff0000380604000ff,0xf7dd00000306323d00008008d37023c92729292971b814300107800780800440819f00022070c00000109d5003860032bcd177166c02c140000003024008018be587be0000701814de07f701fa00037804059b000000100000030008098810700014027dffe9fff108b7e9fc08000800700000040c601e0000000000000010120000000c1ff80011d275c10c73dff35fdf00000059b000000000007ff7feffdaec81bffcbf7dd00000306323d00008008d37023c93329292971b814300107800780800440819f00022070c000001000003e000000000000154004ade0a36000d7e000000000000007e0104ade000200000000050003055f80000000000000100,0x2400000982c01befefb7ffffffffff9c070480100317cb0f7c0000e03029bc0fee03f40006f0080b36000000200000060010131020e0002804fbffd3ffe2116fd3f810001000e000000818c03c000000000000002024000000183ff009d5003860032bcd177166c02c1400000030011d275c10c73dff35fdf00000059b000000000007ff7feffdaec81bffcb]] [ pack [0x7e7cffe7fcd037c01067c877e3c0307fffffff00172dc80400800000000ffe3d8f3ec800003c03ffc00007f040e400000000fe08331e83ffffc3ffffff1bfc0000001fc31e63f1081c3f1f4691bd],
pack [0xe3c3fe7fcd1ffc7b1e7d90000078000000001ffe00003f8207fffffff800000000003bf1e0180002e5b900bbd1fe0000000fe18f31f8bfffffbfffffffc03dfffffe000000000081c381f4691a1],
pack [0x49f3ffe7fcd037c01067c87ffff83f80000001001ffffc06000000000001be00833e43ffffc1fe003ffff80fbc0400000000fe08331e800000000000000083dfffffffc10663d077e3c060b96e42],
pack [0x8303fe7fcd0000000000077e3c0307ffffffe00172dc805de9fffffff800000000003bf1e0180002e5b900801201effffff0000000003bf1e0305cb721400000000000000000077e3c060b96e42],
pack [0x47cfc018032000006180010000000000000000000000000021000000000000030c00080000000000000000004200210000000030c000080000000000000004200000000618000100000000000000]])) (inflate 9443 1060 (minus hi lo) (lookup2 1060 7 276 37 [ pack [0x22],
pack [0x3],
pack [0x8],
pack [0x34],
pack [0x10],
pack [0x10],
pack [0x6f],
pack [0x7f]] [ pack [0x19c4810c21],
pack [0x1aa5bca680],
pack [0x10d074b0d8],
pack [0x100034821],
pack [0x193824c7cd],
pack [0x79ff7af51],
pack [0x105210000],
pack [0x1e208affff]] [ pack [0xffffef0ffdf87ffe34b4ef3ff3c8bfffcdfffffa7fffffdf7fefff07240400c01040002178000044700810780630007fcdf7120303ffcffe4ffff03efffedfffc9ffffffedf7f001e1aa840abffef7a9aec551e67fd3f8fffffffffffffffeffffc6c25a779ff9e45ffe7cfdf6ef18040aefff813ccc000820180042f0000088f0000000d],
pack [0xffffe701c21f8209cb4f3fc00c3fc1c933300815f80630203fddf7c724cc10fc104e5a79fe0061fe300815f80630203fddf7ebffdbfffffe4f0f0d80bffedfffc9e1e1ffec05ffffefaa9d8abffff7a9aec55fffffeb7fc020417ffc09e021004139fda79fe0061fe78183020e6ff804082fff813c042008273fb4f3fc00c3fcf0306041c],
pack [0xfeffe701c018020800042f00000881c901700810780000003fd9e007240400c01040002178000044700810780000003fd9e0020ffffffffdb0f0fffff0193ffe361e1fff93fff0d1fff77ffd7800f877f33ebf1fccc210c020573ff809e660004100c0021780000447818300064218040ae7ff013ccc000820180042f0000088f0306000c]] [ pack [0xa14424f03d1c023da79fb9847bcf0007ffe0e9ffb07e8237dfc42c000037f10b00f0c],
pack [0xa170a403f2f3ffe00000667bc03f074f07e0ffeff1feffc80e043f03c303800b000c0],
pack [0x2070b4000023021e180046003fce0005ff0016be01f17fdb81fbc0f030207ff47c0c0],
pack [0x408003f200c022401f818045cc00b23e000044bfa6c5db220002f3ff088100bcf3c],
pack [0x204bc90032c002005801800002010000c0800011000800244000130030100104c00c0],
pack [0x12000000000000000004000000000000000040000000000400000000000000000]]))); let yx := (inflate 9443 1060 (minus hi lo) (lookup2 1060 3 154 10 [ pack [0x7],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x6],
pack [0x4]] [ pack [0xb],
pack [0x20],
pack [0x3df],
pack [0x3f4],
pack [0x24d],
pack [0x3c3],
pack [0x300],
pack [0xff]] [ pack [0xfee7e701d08061c420000f00820034650145870079e7f319c21befd1940484030e21000078041001c5870079e7f319c21befc3ffda78300400000d80bf981f3e001e1e0081f7ffffee0019883f97f00000041f19c0eae800001638800126610000393da5887f861ba6018302085d000002c7100024cc20000727b4b10ff0c374c03060410],
pack [0xa0bfe701c018020800042000000881c901300810600630003fc1e707240400c01040002100000044300810600630003fc1e703f327f80ffdb0000241bf993fc0360001ff920dff2ff1f7667d7f97f877f33eb1064cc268c020403ff809e020004100c0021000000446018300004d18040807ff013c0400082018004200000088c03060000]] [ pack [0x13ffc7efe3f7f000200028000800083f87ffc3f],
pack [0x3fe01ff0083f383f3e000e000fc007e003f],
pack [0x2ffc0100008000160016a000a000e0078003c0],
pack [0x140000000000000080008100010000000000000]])); Veto.mk 9443 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x0,0x28,0x14],[0x0,0x0,0x3f,0x3f],[0x2b,0x0,0x3f,0x0],[0x3f,0x0,0x0,0x3f],[0x0,0x3f,0x0,0x3f],[0x14,0x0,0x14,0x2b],[0x3f,0x3f,0x0,0x3f]] [62, 69]) (let caps := (lookup2 1115 3 268 14 [ pack [0x2],
pack [0x7],
pack [0x0],
pack [0x7],
pack [0x0],
pack [0x4],
pack [0x0],
pack [0x0],
pack [0x4],
pack [0x0]] [ pack [0x6bc],
pack [0x65],
pack [0x244a],
pack [0x26ff],
pack [0x500],
pack [0x35a0],
pack [0x2825],
pack [0x500],
pack [0x3fa5],
pack [0x400]] [ pack [0x60f1e80c60292b8460002ee9c176e04a5dc02011c02ee9c00f1e80c60292b846000bb70252ee01008e017cfede7f8009edff73c0a0980fc0217cfdf3bf80096dfdcf0283580fc021fafb7fae7c580fe00b7dbfb9f17407f007ffcfffcfffb07d43f056fa04e0e2d9e00f8d80c700941c23000977608000b7d0270716cf007c6c06380480e118004bbb04000],
pack [0x6df7000000bbee0000007f8001fc804efb800010007f8000df7000000bbee000000fe40277dc000080007dfc90220007edfc410020000000006dfc81300007edfd04008000000000effb7f242800020007fdbf90a040040003fedffedffe201000401fe00400f7c0006fb8000005f77000000bfdc00000ff002007be00037dc000002fbb8000005fee00000]] [ pack [0x704529d0530453a0f09ef04dc07b806f4e05fa720fd0e00700ff4d4621229a8c448],
pack [0x740184001b400800d701c101de060a0088500441402fecff73002266800044cd000],
pack [0x900000008100000108808842200040104104020a000710388170000202000004080],
pack [0xc000000000000000000000000000000130000980000000000010020000000400000]]); Trim.mk 1115 [caps.take 5,caps.drop 5] [ pack [0x24e5c1d83b0bc13bfa0035e4f5bc154c57851ce1b035e4f44e5c1d83b0bc13bfa00de0aa62bc28e70d847de3c13ebe046cc3498130cbc408026d83db30300d6c83affffc820f0047699f7ce53c6fce280d0d9064fe61070003c7ffc6d809ffb001203bb364847f3680ff87f9fa07ff0fc20007e1088201dd9b2423f9b407fc3fcfd03ff87e10003f0844100],
pack [0x7ffffffffffffffffffffffbfffffffffffff7fff3fffbffffffffffffffffffffffffffffffffbfff9eff7fffe3ffebffffffffff7ffbffd7fffffffffffffffffefdffffffffffff9b87ffff9af3ffefcddbfffff5bfffffc7d3c7ffde7ffffffffffffefb7ffdffffffdfeffffffbffffffffffff7ffffff7dbffeffffffeff7fffffdffffffffffffbf],
pack [0x3feffe2bfdff7efc3fffffdfbb7ffafbfdfafbf56f3e0101c9f478440f889ff4000e9ef3f113ff7c06717ffed23f62ddfffc41ecb0f45fffa87ffd91bf61fbfffd0792d0f43fbf87731fffac3ff55fdff98fff90f77a5fcffbc7fdc7fed3a09c05c117dfa7b57fefdfff7be8bfefbbf7e3f18f777dbefce5ecfb2a14020727cb32082207ffc80504e5ffaf1],
pack [0x7c9f478440f889ffc0003e0101d3de7e227fef80ceffdffffeffe3bffff7efc3fffbffd7dfefd7df9b7dfffefe7ffbfffffff3ffffff7fffbdfffff3bffdffffffcfffffffbfffbfff9fffbe7fff7fffffcffff9ff7fdfffffc7ffc7ffdffefff7fdfcbd9f65428040e4fd66410444fffd00a09cbff5e5befd3dabff7ffffbff4dfffdffbf1fdefbbbedf7d],
pack [0x7ff47e7fa4a7fff825fffd3e8bf8f9c1f918205f0dfd3e8bff47e7fa4a7fff825fffc7ce0fc8c102f86bfd70fee3217b7d70f7ffff342bc0fdfff925ffaf02ff795604d37de0c43ff61b023aff9023c0f2cfef1bf1def4f207c6d087ffd6205ffedfdbe95ffb57dfff2f0d17b7f9e019fffff9dbe26fbedf4affdabefff97848bdbfcf00cfffffcedf137df],
pack [0x40e089dbbe01c139bd7f056cdc3825cc7704045fb0056cdc0e089dbbe01c139bd7f1c12e63b82022fd86ec639de19d206c437f9f061ba04057ec80efe19e006c01fe7c1b1bc0407fe09b00eff38aa060204d803fcfc5a03007c6c086c81e17617a72c3a27cda531fae070097bef0e009ceeef9db8203061d13e6d298fd703804bdf787004e7777cedc10183],
pack [0x3bfbf7f6cbfdbfffc280fedb77e7df7fffffffba5ffedb73bfbf7f6cbfdbfffc280f3efbfffffffde2fb7bfdf7bfe6dffbfddde9fffedfbfea7bffbd7ee3fffbff77a7fded7fbfc4ff1eff7ffa7fffdfff8f7fffe8ffffcfffc7bfc7bfdff9dfcdcf7e7ddf2f6ae971dfff7f6d3edffffd1fd7fffffdfff3eef97b574b8efffbfb69f6ffffe8febfffffeff],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7efffffffffffffffffffffffffffdfbfffffffffbff9fffffefffffffdfcfffffbfffffffffc7ffc7ffdfffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff],
pack [0x23f1605fef0fe307ee80f7a5ffbe917dd7c5beebeff7a5fe3f1605fef0fe307ee80df48beebe2df76f7dfffe9a7f7bf4fffe63fe90f777ffbdfffcd3bf7df2fffd8ffa42f7b7ffb9619fffac3ff77ffff0cfffb0ff7bdffffbc7fdc7fed3a6bc37f1be7ffff562e9711f8d11fb7bf0183f7f5f5be2efbbf3ffffab174b88fc688fdbdf80c1fbaafadf177de],
pack [0x67afba297f7f5e847fff3edb65e7ffde7fff553f723edb607afba297f7f5e847ffff3ffef3fffaa9fb977adff7bed6dfc25fdd41ff88dfbfef7a7fbdfecbffc25f7507ff487ffff8ff90af7be858dfffdfc85befa0f43ffffe47af47a7dffddfedcffbe9476f1fd2ff3d7aa897fbaff423fff9ffff595fdf4a3b78fe97f9ebf544bfdd7fa11fffcffffacaf],
pack [0x5c9fffa451f93ec6d37feffffb7feafbcceafbe6ddefffffc9fffa451f93ec6d37fbff57de6757df36ebfbbdefffeffffbbfbf72c9fdfffffafbff7f7ff7fffbfefdcb27feffffffff9efff7ec7ddfbfdfcf7fdfb1fe7ffffd87bfc7bfdffbffdffef7dea7bb7fffffe4ffee458c9ff6359fff3675beffbef53ddbffffff27ff722c64ffb1acfff9b3adf7f],
pack [0x5b9bffffffff3fffffffeeffff67eefbccfbffafffeeffffb9bffffffff3fffffffb3f77de67dffd7ffffa9fffffddfb7bbfffffcfffbff7fffa7fffffdefd7bffffff2fffdffbc7f69effffffffbff7fd4f7fffffffeffdfe87af47a7dfff7ffbff567ebfff6effffdcffffffff9ffffff127367dfdfbb3f5fffb77fffee7fffffffcffffff8939b3efefe],
pack [0x7fffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffff7fdffffffffffefffffffffffffffffedffffffffffbffffffffffff9f9fffdfdfffffffffcfffff7fbfffffffc7ffc7ffdffffffffffffffbff7fffffffffffffffffffffffffffffffffffffdffbfffffffffffffffffffffffffffffffff]] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 384 38 (pack [0x4100808480401040426000004000001c00000800000310000000200000006000000000003012008020840480200821]) [pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3ffc000000],
pack [0x3fffffffff],
pack [0x3f03ffffc0],
pack [0xfffff03f],
pack [0xfff],
pack [0x3fffffffff],
pack [0x3ef8000820],
pack [0x107fff418],
pack [0x107fff610],
pack [0x1c7],
pack [0x3ef8000bef],
pack [0x3fffffffff],
pack [0x107c00000],
pack [0x3080000190],
pack [0x860000406],
pack [0x4103c0a28],
pack [0x208000041],
pack [0xf9ffffe79],
pack [0x3fffffffff],
pack [0x306003f186],
pack [0x270000],
pack [0xe44000a44],
pack [0x2198000129],
pack [0x2428410],
pack [0x445000],
pack [0x1127303492],
pack [0x3ffd99efff],
pack [0xe9bfc3041],
pack [0x3060cfdbae],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffffffff],
pack [0x3fffbbefff],
pack [0x441000],
pack [0x3fffffffff],
pack [0x3fffffffff]]; compactArchive 13 384 [rows[0]?.getD 0,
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
0,
rows[10]?.getD 0,
0,
rows[11]?.getD 0,
rows[12]?.getD 0,
rows[13]?.getD 0,
0,
0,
rows[14]?.getD 0,
rows[15]?.getD 0,
rows[16]?.getD 0,
rows[17]?.getD 0,
rows[18]?.getD 0,
0,
rows[19]?.getD 0,
rows[20]?.getD 0,
0,
rows[21]?.getD 0,
rows[22]?.getD 0,
rows[23]?.getD 0,
0,
rows[24]?.getD 0,
rows[25]?.getD 0,
rows[26]?.getD 0,
0,
rows[27]?.getD 0,
rows[28]?.getD 0,
rows[29]?.getD 0,
rows[30]?.getD 0,
rows[31]?.getD 0,
rows[32]?.getD 0,
rows[33]?.getD 0,
rows[34]?.getD 0,
0,
rows[35]?.getD 0,
rows[36]?.getD 0,
rows[37]?.getD 0,
rows[38]?.getD 0,
rows[39]?.getD 0,
rows[40]?.getD 0,
rows[41]?.getD 0,
rows[42]?.getD 0,
pack [0x18000060000403f8060ff001f00180001803fc001fffc0003f000001987f1c4800661fc712],
0,
pack [0x8080727e60000000000000000000000000000000000000000000000000000000000000000027c0100238b],
pack [0x201c104fcc000000000000000000000000000000000000000000000000000000000000000009f004008e2c0000000000],
pack [0xdf388c00284637ce00142007f0301fe008000600000c00fc007f80000003001e003ff800fc0000000000000000000000],
pack [0x3fdf1f8f838fcff7c7c1e01fffc07ffff403fff80ffffef201ffffe403ffffe0000007fffff1fe1f9fef807f87e7fbe0],
pack [0x3c00000000000f0000000000000f9f1e08000001ff83c101fffc7003ffe3e02000000000000000001c80000000072000],
pack [0x1000000000000000000000],
pack [0xc3e763b017b1f0f9d80bffe00fcf80ddfffc01f9f063bf01fe03ffe3fc1cffe00000000003efffffe37397fffff8dce5],
pack [0xc3ffffffffc030fffffffffff06023f7fffffe001c7e0e00000ffc00001ff9fffffffffff60e638061fd8398e0187f],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffff],
pack [0x1040e00001100200100007078016c004c00101c9c3f3b0041308a598892735d4662249cd751],
0,
pack [0x510427ac240000000000000000000000000000000000000000000000000000000000000000029008420baa],
pack [0x109ea2584800000000000000000000000000000000000000000000000000000000000000000a4021082ea80000000000],
pack [0xcb7989462644b2de63131ce0010d80e2e39e00e1b00204000203a382cc00433e00a7308a613000000000000000000000],
pack [0xe42074b1713a790818b8bbf3a0dffe0c1f7dd41bff0d83c6ff78106dffc220def7deffc71ce625ece49071897b39241c],
pack [0x300080000000060040000c000200180010000000000000000000000000000000000000],
pack [0x20000000000000000000000000000000000000000000000000],
pack [0xdbf76b3c1fb5b6fdde0ff7db7d8b5bf9def9bfd16dfb37935befef46bb7fdb81aff5f8716409fe0cfb7b9e7f833edee7],
pack [0x26cf94cffaca49b3e7fd60befa71f776ac177eae3bbee94e0c595afc0ec876e202402fefdff7467306e7f9d19cc1b9fe],
pack [0x7d007fb385bfdf4019c2ef65e7f6ae0f7deef17ed705dffeb7bcb5bd75e7ad685dcbdfdfbff6bbffbd8005aeffef6001],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffff],
rows[43]?.getD 0,
0,
0,
0,
0,
0,
rows[44]?.getD 0,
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
0,
0,
0,
0,
0,
rows[48]?.getD 0,
0,
0,
0,
0,
0,
rows[49]?.getD 0,
0,
0,
0,
rows[50]?.getD 0,
0,
0,
0,
0,
rows[51]?.getD 0,
0,
0,
0,
0,
rows[52]?.getD 0,
rows[53]?.getD 0,
0,
0,
0,
pack [0xc020e0707070300838381fe0003f80000bfc0007f000010ffe00001ffc00001fffffffc0001e01e0601073807818041c],
pack [0x3fdf1f8f8f8fcff7c7c7e01fffc07ffff403fff80ffffef001ffffe003ffffe00000003fffe1fe1f9fef8c7f87e7fbe3],
0,
0,
0,
pack [0x3fdf1f8f0f8fcff7c787e017cfc07cfffc03e5f80e7fffc18173ffe3039effe1c038043cf391ef1f9fef8c7bc7e7fbe3],
pack [0xc020e0707070300838381fe0203f820003fc1007f100000e7e08001cfc40001e3fc7fbc30c6e00e0601073803818041c],
0,
0,
0,
pack [0xffdf7f9b1fbffff7cd8ffbf5eef9eefffffef4ff377fff8e4f5afdfc9ed6efea3fc7f9b77f72ef7fffef9cbbdffffbe7],
pack [0x7fdf3f9b1f9fdff7cd8fe1f5eef1eefffcbef4fe377fff8e0f5afdfc1ed6efebcbf97db77f72ee3fbfef9cbb8feffbe7],
pack [0x8020c064e060200832701e0a110e110003410b01c880007070a50200e1291015f43e8648808d11c04010634470100418],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffe7ffffffcffffffffffffffffffffffffffffffffffffffff],
pack [0x1800000030000000000000000000001000000000040000000],
pack [0x200000800000000000000000038200000710000000000001c0000001000000000040000000],
pack [0x4000201000101000080001e000118000003c0002300000060e00000c1c00000a03c079c0000200202000008008080000],
pack [0x1800000030000000000000000000001000000000040000000],
pack [0x4000201000101000080001e000118000003c0002300000078e00000f1c00000a03c079c0000201202000008048080000],
pack [0x1000000000040000000],
0,
pack [0x7fdf3f9f8f9fdff7cfc7e1ffffd1fffffc3ffffa3ffffff60fffffec1fffffea03c079fffff3fe3fbfef8cff8feffbe3],
pack [0x2000000000000c00000000000100000000000000002000000000001000000000000000000000],
0,
pack [0x80000000004000083000030000001a0001800031808c000300610001c03804030c6011000000000440000000],
pack [0xffffffffffffffffffffffffdffffdffffffeffffefffffffff7ffffffbffffffffffffcf39fffffffffffffffffffff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
0,
0,
0,
0,
0,
rows[54]?.getD 0,
0,
rows[55]?.getD 0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 13 checkpoint [] 7 (launchWindow 80 81) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xaffffdfffdf7ff6ff5fffff7dffd6cdc8229917fbbfbefd6cdff7effff67ad917f7f7b7fd9fdfbffff777dc53d5a68d1429343b3ff77ddfeffb8a7ab4d1a285268767fdf77df7ffd53a56cdd5149a1d9eb79faa74ad9baa29343b3d6f3f481f7dce52b7dce52b7fbfdfbeec6d1ac5daffaffffffbf7d98ca118334ff5fffff],
pack [0xf7ffff7fffffffdffefffffffffc8215498d89bfffffffc8217fffffff151989bfffffffc57fffffffffff14aee491222324918affffffffffe295dc9224446492315fffffffffff4ae4821ee19248c54663fe95c9043dc324918a8cc7fc89ff80008278000827fffffffa0089a14defff7fffffffff40113429bdffefffff],
pack [0x9ffffcfffce3ff3ff3fffff38fffa98f7cd7c4ff19f1e7fa98ff3c7fffcbc7c4ff3e313ff2fcf1ffff223c001f36dfbb89f6e8a1fe338cfe7f844be6dbf7713edd1cbfce338f3ffc018ba98f34fb7450f1f4f84b17531e69f6e8e5e3e1f154f3d7b611fd7b611ff9fcf1e3bde37ae79ff9ffffff9e3c77bc6f5cf3ff3fffff],
pack [0x9ffffcbffce3ff2ff3fffff38ffdfcefeee7b2ff19f1e7dfceff3c7fff63e7b2ff3e313fd8fcf1ffff223c635f37fdffc5bfe6f5fe338cfe7f8823e6ffbff8b7fcd63fce338f3ffc3581fcef32dff37af9f8f82303f9de65bfe6b1f3f9f032f3feff6dffeff6dff9fcf1e1ef701e3397f9ffffff9e3c3dee03c672ff3fffff],
pack [0x87fffc3ffce3ff0ff0fffff38ffc00040001803f19f1e7c0007f3c7fff0101803f3e313fc07cf1ffff223c000800000000000080fe338cfe7f8001000000000000101fce338f3ffc00800008000000404060f8010000100000008080c1f000f380000078000007f9fcf1e00000000187f87fffff9e3c0000000030ff0fffff]]; let ends := pivots (width 1016) 31 baseCode; let startsPilot := (width 1016) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 1016 startsPilot (fun x => ([ pack [0x800040040020200002003200010800000f410a01088001508005020381210000c03e8448808011404000000450100000],
pack [0x800040048020200002403a0a110811000f410b0108800171c0a5020381291001f43e8448808111404000004450100000],
pack [0x800040000000200002403a0a100811000f410a0108800170c0a0020181011000f41e8448808000404000004440100000],
pack [0x800000048020200000000202000010000041000008000060800000010000000040080448808111004000000010100000],
pack [0x800040008020200000402a0a100011000c40010000000141c0a000010008100174080448808100404000004010100000],
pack [0x800040040020200002002208110001000c400b0000800101808502030029100140280008800100404000004010100000],
pack [0x800000008000200000401a0801080000034003010000007140a5020281291001b4368440008011004000000440100000],
pack [0x4004802000000240380a110811000f010b0108800171c0a5020381291001f43e8448808111400000004450000000],
pack [0x48000000002400002100011000001080008800060802000010100000040080448808011000000000440000000],
pack [0x8000000000403a00010800000e4001010000013140a5000281290001a0340440008111000000004440000000],
pack [0x4004002000000200100a110811000b010b01088001114005020280281001b4368000000100400000004010000000],
pack [0x4800000000240300a1108110006010b010880005140a5020281291001a0340000000111000000004440000000],
pack [0x800040000020200000000800000000000100000000000000000000000000000014028000000000404000000010100000]][x]?).getD 0) (groupPaths 6 (width 1016) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0xffffffff07ffffeffff7fffffffffffffffffffffffffffffff65f9fffffff65f9fbfffc0ffffe077ffffffffffff]; let hi := pack [0x221100000008014810085000000000f02800000000780060003608000600036080000000000000000000044000022]; Veto.mk 372 [(inflate 372 339 (lo) [ pack [0x4fb65fdb3f7feafdfb2249933924c39124c99c9261bf264930dffc9924c37ffffff3fffe012c272096119],
pack [0x298d403fffe00aff853e49933924fc9f24c99c927e013e49361104f924e8440000080001012c26a096135],
pack [0x40423fc0001ff5007ac5b66cc6db0362db36636d81fec1b6c08efb06db163bffffe7fffcfe53c11f29e08],
pack [0x7ef7ffffffffeafffffbfffffffffffdfffffffffffffffff6ffffffffebfffffffffffffffffbfffffdf]]),(inflate 372 339 (lo) [ pack [0x37cda000005875417e4c92244249002649122124800054924eb30152493acc2109042120c0801cc000026],
pack [0x5e32c0091f20003c81e7ffffffffc2f3ffffffffe141f3fffe0207cffff80bc0848010905ffff96ffffcb],
pack [0x1080e00008380020010000000003c08000000001e2e08000100b8200004301872430e480000040000020],
pack [0x79cfe03ffff87fffffffffffffffffffffffffffffc1fffffff307ffffffcff9cfff39ffff7fe7ffbff3f]]),(inflate 372 39 (hi &&& lo) [ pack [0x7fffffffff],
pack [0x0],
pack [0x7fffffffff],
pack [0x4810400815]]),(inflate 372 39 (hi &&& lo) [ pack [0x4fd0411a35],
pack [0x810],
pack [0x7c0bff7e0],
pack [0x4fd043fff5]])] (minus hi lo) [[0x1,0x0,0x1,0x0],[0x1,0x1,0x0,0x1],[0x0,0x0,0x1,0x0],[0x1,0x0,0x1,0x1],[0x0,0x1,0x0,0x1],[0x0,0x0,0x1,0x1],[0x0,0x0,0x0,0x0]] [141]) (Trim.mk 32 [[ pack [0xb8000082],
pack [0xb8001ffe],
pack [0x47ffe001],
pack [0xffffffff],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x33f00c30],
pack [0xebaebbef],
pack [0x14514594],
pack [0xff7df7f7],
pack [0xec0ff34f],
pack [0xebaea80b],
pack [0x36db5ffc],
pack [0xffffffff],
pack [0xdd75e597],
pack [0x14f3dffc],
pack [0xffdf7fff],
pack [0x57ffeccb],
pack [0xeffff2b1],
pack [0xffffffff]] [[],[]] [])),
(let baseCode := [ pack [0x3fffff],
pack [0x3fffff],
pack [0x3fffff],
pack [0x3fffff],
pack [0x3fffff]]; let ends := pivots (width 22) 31 baseCode; let startsPilot := (width 22) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 5 22 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 22) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0x3]; let hi := pack [0x0]; Veto.mk 2 [(inflate 2 2 (lo) [ pack [0x3],
pack [0x0],
pack [0x3],
pack [0x3]]),(inflate 2 2 (lo) [ pack [0x2],
pack [0x2],
pack [0x1],
pack [0x3]]),[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 13 (unpack 13 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H32
namespace LaneCover.Pivot.Shores.H32
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 80 81) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H32

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 21474836480 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 21743271936 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 80 81) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H32.gone occ
