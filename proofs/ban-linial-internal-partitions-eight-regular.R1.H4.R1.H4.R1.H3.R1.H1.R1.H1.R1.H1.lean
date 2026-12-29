import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
namespace LaneCover.Pivot.Shores.H0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x15d329ac52ba65358a56306a958a34958a348d168d155d329ac95c723aa95c723aa9954e4e5d29c9ca933aab9c5fae59ca54cf38b35573921211659d6b3acca3c78f3468d55ce26a53172470c28e792a5662a94b4cb38],
pack [0x1c49248563892490ac70a1471caaa71caaa7a99aa99bc4a2509dc52290cdc52290cdb65bdb6e6b6b7da6f591376d64979b4dbab2aab226feaeb24cfb4ef69bd2a54aaa54ac89bb7666dbaa5ca8ed55b69df6cd3ac8ef4],
pack [0x1cc964a55b992c94ab72a54eddaeb6ddaeb6addcadddcca65299cd2692c9cd2692c947df5ff78bfbee3fa61d3ef5879de35feb3cb2c3a7d8fac34fdc7fb8fee6cd9b2cd9b0e9f658bfbd2cd9b3ce5938ff78edeb0efb9],
pack [0x13369b5a8266d36b504d5ab0125148125148522052213359ad6132d96d3132d96d3100202004040408002822c006086100a00c20c30458100304b01000200083060c3060c116024000013060c08861200040120c11020]]; let ends := pivots (width 689) 15 baseCode; let startsPilot := (width 689) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 689 startsPilot (fun x => ([ pack [0x1d77ffeeb],
pack [0x1800394],
pack [0x7c6e0063],
pack [0x78291fd18],
pack [0x7fb7ff3fd],
pack [0x600800c00],
pack [0x2c000006]][x]?).getD 0) (groupPaths 6 (width 689) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x6cf67bd8083f9ed207efc982080183f0000003ff02b707ddda7e1ddfb2fc377f760e79a6835c1dd3f6b3dfbb6956ffdffebf5b1ebf7ee5fb77ae817bfffffd89efffffb5d]; let hi := pack [0x35fafc898f1ebd20e077ee183ffc1bc000000000004800cd4160816d22a081d5451e4441ef923c908a0480b1d20a0000002052b0a972ca16240101c58005f4d000001b601d]; Veto.mk 552 [(inflate 552 335 (lo) [ pack [0x23ffadfff89fd5ffffffffffffffffffffffffffffffffffffe0007fffffffff7ffeff80ffffffffffff],
pack [0x228da543708240ffffbec7d7ea7ebf93f5d7e2fafaffe995fff9bc5eb14a2954d7ffa7ffc363fffe49f0],
pack [0x228fe743f08240ffffbec5d76a36bd92b5d7e2fafaffe995ffe643deb14a2954d7ffa79f4163fffe49f0],
pack [0x0]]),(inflate 552 335 (lo) [ pack [0x5d725a9c8df7ff0000413a28ffff477d7a281d2ffe20fc001be0006bffffbeaba8015480ffdd323ca64e],
pack [0x7fffffffff7dbf000059bba8f7cf477d7fd7ffffff003e6beaa201a54ffe7ffffff7ab88ffdd2231100f],
pack [0x5f7afbbebbefcf0000417e689df942efca2809050520d67e1140006bfeb5d6aa28485c00be9c100ffffd],
pack [0x0]]),(inflate 552 125 (hi &&& lo) [ pack [0x940211f7400008803c0003f950240],
pack [0x1ffe1ffffff1fffffffc20fffff],
pack [0x1ffffe001e884020820033e03ff289b0],
pack [0x0]]),(inflate 552 125 (hi &&& lo) [ pack [0x41ef600064207627c30e00704a4b],
pack [0x1fffffdefe985028ff77ffff0272abff],
pack [0x941bde030341afd77cc1f3ff02247],
pack [0x0]])] (minus hi lo) [[0x1e1da188042b31545,0x12103b5a003f00d45,0x12001e72152e357d2,0x0],[0x63f3c83ffffffffff,0x38000000000000,0x0,0x0],[0x6062bf7a780204292,0x7fff9ffe7fed344ed,0x64f3ffff803bef2d7,0x0],[0x7fee57c5e7c53bca8,0x6dec0085ffeefbee8,0x12006001e0017bb04,0x0],[0x34b3f8008214c5592,0x4631a016cf212,0x6dff99ce6aeff0da9,0x0],[0x494c1ffffffacab6f,0x120078001fbb05357,0x7fffc7ffffd0cfe2f,0x0],[0xd9d60850055caa7c,0x6dfffdefffc1fefbb,0x3fbfe6b41fd5104fc,0x0]] [2, 3, 6, 7, 20, 22, 28, 30, 32, 40, 42, 50, 51, 52, 53, 54, 55, 57, 58, 59, 65, 66, 68, 69, 71, 81, 82]) (Trim.mk 150 [[ pack [0x3efeff7fdfffffe83ffffffb2e6edd9730f010],
pack [0x1fe00000000000000000000010],
pack [0x3efeff7fdfffffe83ffffffb2e6edd9730f010],
pack [0x3efeff7fdfffe0183ffffffb2e6edd9738f400],
pack [0x3efeff7fdfffe0083ffffffb2e6edd9730f000]],[ pack [0x3fffffffffffffefbfffffffff6ffffff3fbff],
pack [0x1fe7800000048000000002031c],
pack [0x3fffffffffffffefbfffffffffeffffff3fbff],
pack [0x3fffffffffffe0187ffffffb7f7ffffffdfce3],
pack [0x3fffffffffffe0083ffffffb7f6ffffff1f8e3]]] (inflate 150 27 (pack [0x1ff7c0000004809000000e071c]) [ pack [0x7fffbff],
pack [0x7ffffff],
pack [0x777bbef],
pack [0x6ef7ffe],
pack [0x5deffff],
pack [0x7fff7bf],
pack [0x3bdebf1],
pack [0x7ffffff]]) [[],[]] [])),
(let baseCode := [ pack [0x490482d144a2192c5b95657533454a9995188ca8ca8ca88ca91a2caa482482482482444448228920b04104411441130410441144113041044114411304104411441130410441144113041044114411292929292412412412412412413208a2747138aa347138aa30a33148a2468e27154519a589c8d1a589c8d184231234b1391a234b1391a34b1391a208854511a589c8d11292848a5060858a34623128b14691a2f29ca84d2c4e469cb5149c69a31315329ca68b2594e499a389c552462c4a34316251a468b12c51a44a1a2c96539a2c965394292349a2c96538b14691a2e6425903454a99a589c8d34b1391a62c4a3458a348d17a313151628d2345c6250,0x1510c54431510c55a28a8a3510cdb553234598aa99a289443268a2510c94c11],
pack [0x6e3b6a8cce875ab36756e5b8edb33064b26532932932932eef2accdfcddb5db5db5db66665dbbaf76f6e3b6ed5ced5f6e3b6ed5ced5f6e3b6ed5ced5f6e3b6ed5ced5f6e3b6ed5ced5f6e3b6ed5ced5f8f8f8f8eedaedaedaedaedaedb76eebf32a154cb32a154cbaabb53515966542a995dd935095659350956556baa4b26a12acbb26a12acb26a12acaaed4a86593509565d6d7eddafd6dc35559faaa726aab0accee49f9ec9a84ab35993ed54d9aa2ae6e49f666834a4ecd9950aa67769a8d5934d46ace666a1aaace6d999a0d29399a0d293b37559d99a0d2926aab0accf7d77db333064b9350956726a12ace9a8d593555856679aa2ae4d5561599d54e4,0x13ad54eb553ad57299d26743ad5524c955998ae64b99d0eb5666743ad59d5b9],
pack [0x24924b3c4422109a4f324c9249311224924120920920920cce00889b84924924924924cccc9230d24b249244998499b249244998499b249244998499b249244998499b249244998499b249244998499a3a3a3a3a492492492492492492248c331209048312090483cb3391041062412090599910490419104904167320832209208332209208322092082cce482419104904198f6b09ed66491041072a0e020822088a869a34c88248216197496498a0a0c2869a622110844998904824266882c1074416084e220882084c938884421188844211264191b8884421020822088a51ee9271122499104904322092086882c101041104458a0a0c041044111541c1,0x110844421110847188862211084fbc4901110aa2498884421362211084dcc93],
pack [0xdb6d8c0bbbddef4384cdb36db62eeddb5db9dcedcedcedc889df7702776c76c76c76c444476cc31db2db6d9b661b662db6d9b661b662db6d9b661b662db6d9b661b662db6d9b661b662db6d9b661b66202020203b63b63b63b63b63b62db30c2edf6fb72edf6fb720c221efbee5dbedf6e6116efb6fb96efb6fb98423f72ddf6df722ddf6df72ddf6df7308877db96efb6fb91008c161185b6efbeea35f1ddf7ddf773096204b77db7dd82684987175f5f3b09625ddeef7b48976fb7dba4577d3eeabbe9f745ddf77df744e1777bbded777bbdedc3866e1777bbdeddf7ddf77240009c2eeddb56efb6fbaddf6df7577d3eeefbeefbb975f5f3bbefbbeee6be3a,0x1ef7a7bde9ef7a4e7779ddeef7a007b6beee353db5777bbde85ddeef7a1336c]]; let ends := pivots (width 2297) 15 baseCode; let startsPilot := (width 2297) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2297 startsPilot (fun x => ([ pack [0x80c0f00f0011848885c56acb9bc0],
pack [0x280c0f00f00799c9c80000c000000],
pack [0x8040300f0038800000df028b0000],
pack [0x20000f00300001c9cf50064409bc0],
pack [0x80c0400400481c8475de6acb9b00],
pack [0x2000000000079881cf000040000c0],
pack [0x20080800800611010001b00000000],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 2297) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x8e1147088e1102043a4408c800068c92cc8e111431238446c00180b0870a8902312daca3374000a014027e800010000090100078000010dfc2000003ff67b0400001ffab5080000ff9af0080001ffa5a020001ff29808001fe3fffff00000000000000000002f911dc0e1563ffec07411763ffc2aae0e1353fe0044b9fec899d070aa9ffe0708574f99efffc7e13fe1f20404000000000977cff8702e6f7fe18e02812a37eee552f9e24f87b5a681002800881cbe6e525adfffdf3549c7f645271dffdffffffef4fbc01c2000087fa00c52ffe2bf41ffcc1e9bff2792200000082836e8000000000000]; let hi := pack [0x414220a101422ddb050b34120cc84127da4102d9f6984bbff7381572109734e56e8afd5c5883d8000005000f8180008009a600816e078620300000040000480000020000a000001000108000002000240000020006000002000000000000000000000016e07906ae0141e818001158acc81c003544001eca800ada3440135620a0f454000a8b720b00000000438c01e0c1bf047a63000100008439c10000000081d7e80400862a10e27303960403abc00c811210191ad05000021ca0008878ac0e200000000010000609d7800000003e38d0001402a0020c044000822e00260a9d7c004a9318000f786]; let ij := (mergePlanes (inflate 1868 701 (minus lo hi) (lookup2 701 7 148 13 [ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x7f],
pack [0x64],
pack [0x2e],
pack [0x5c],
pack [0x0]] [ pack [0xaae],
pack [0xfaf],
pack [0x1bfb],
pack [0x0],
pack [0x360],
pack [0x134b],
pack [0xa2],
pack [0x0]] [ pack [0x1fffffbffffffffffff000069e480008000240008000a00080000000c0b238e03f963860d47000a0305a38000161ffffffefa73ff0c6800004d74c68101c1eaf58ecfffd83d5bebfffffffdfdffa7fff3fc7f3fbf37ffa18],
pack [0x38e7cf34d1d1c4ffd3ffffaf0020060400c600c10033006c03bdef7020043e94020fa0f218dbb5e04008694141a3fffc3efa701f01966078008a09540e3e00f0013fffc005422bfffffff1fd4fbff4f3fff33ffcf7ff0a5],
pack [0x3f8df9e08000080000000a000800100000000014c04e600093c67f4f091e433fa786063e43fffc3ffffc5f0c782019b20030280231fff181ffffc1028415fffffff1fd0747f033fc7f3fbf37ffde7]] [ pack [0xeeb558b55ffffebd72d527000178000000000],
pack [0x7ea14025400000810211205e3d05e3ef1f78f],
pack [0x6180000001fffe0000000021fc021fd0fe87f],
pack [0x9900000000000000080000800000000000000]])) (inflate 1868 431 (minus hi lo) [ pack [0x66407e2ddc0c00fc83f8f7ffc1eff7f83fff800000003019ce606160350e077f333f0000038012203000003e0ffe03df800000000000],
pack [0x5c8000b7d080fffff0000000000000315ffef075ffff0e57ff7bff0000038010003000003e06fe03dfc20000000000],
pack [0x7ff00387fe0e00a2001948084100080fffff800000030f440198141002c1d080cc000000000007f80001f000090000203ffff0000000],
pack [0x0],
pack [0x8010801626c00027e000000000000308000002000001c000000203034000200000000800c00000020302800000000101],
pack [0x180240002240000ebb00001f78000002000000800000020000c000200000180a02c00000020300800000000383],
pack [0x8010800e26c00027e00831c48000008000000e000001c000000e03038000004408000e06800000020302800008800282],
pack [0x7fffffffffff7fef7fe1d93fffd81ff7c0007fffe007fffe31fffff03fffff81fcfc3fffdfbbf7e7f1f83ffffffdfcfd7ffff77ffc7c]])); let yx := (inflate 1868 431 (minus hi lo) [ pack [0x19b08582220200461421880100900807cffffffffffbc7c6319000000000000000b01007006e6d9b40000105fffffda800000dce7080],
pack [0x1ffff00fff80001ffffffffffffffffffffffffc00fffffffffa67fffffffe4d4808a87fffffffffff],
pack [0x7fffffffffffffffffffffffffe0f037cffffffffffc3839ce6808cfcc00097e14b00000c89197fcb100bfffffffffffd04992318c00],
pack [0x83000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x10800181001081400111a82581ab83000090040000028102d2af00e000900144c25a9c888a262d1a83306022024555849f1121c54],
pack [0x7ffef7ffffef7ee77fe1c83dffc817fff0003f7de004fe38106a88c00c31890014002ffbdc99f7e5b1f83efbdf69ecec5849f33bbc7c],
pack [0x19b18d823a12014e1421991b82d81ff0c00064920000c6ac303faaf00e33ab801cfc1f7fdcaae663d0f801066ffc3cfd0801655e7c3c],
pack [0x8010801e26c00027e0000fff80001ff80001ce00000fc000007e0303c000204408180e07c00000020302800008800383]]); Veto.mk 1868 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x59f66cc110eb,0x4c8627c1204f,0x4863e481801f,0x800000000],[0x33939fbfcf34,0x33139e848a34,0x2503003,0x0],[0x46d80109000,0x15f988bb45a0,0x15fd88919020,0x6a0274442a5f],[0x6a6bf4fe6f5f,0x23a5500,0x40403810080,0x0],[0x37941b918081,0x486be5010081,0x33939c2e4f68,0x0],[0x403860e7f58,0x4040240b017,0x7bfbfc9e4f59,0x12100a0],[0x4808610120aa,0x220050640a7a,0x6a0a756120b4,0x15f58a9ad500]] [4, 5, 8, 10, 11, 12, 14, 15, 16, 17, 20, 22, 26, 30, 42, 45, 46, 48, 50, 59, 61, 66, 68]) (let caps := (lookup2 689 3 168 10 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x5],
pack [0x1],
pack [0x3],
pack [0x0],
pack [0x3],
pack [0x7],
pack [0x3]] [ pack [0x118],
pack [0x350],
pack [0x150],
pack [0x288],
pack [0x0],
pack [0x29e],
pack [0x1f2],
pack [0x1f2],
pack [0x20d],
pack [0x0]] [ pack [0x4281f000000000060000000c4e0000000010f803c91f006d45e015c4f006b86e016a570192ce00000000000000006000000000001863ffffffee7fc40fef8f9ffffffffffffffffffffffffffffffffffffff],
pack [0x2800000000000000000000c4000000000108003ffff007fffe01ffff007fffe01ffff01fffe000000000000010860000000000018001e7fffee0040002000000000000043ffffffc000007c7bf50b8ffffc0]] [ pack [0xd60e01c070260988c11b83731f9710244b507de1a8],
pack [0xd44ec5d9762ecbb9d8000401f820255b8402820206],
pack [0xd5f03e0781d8360700130000251400000000148000],
pack [0x280000000000000000000000000000040000000000]]); Trim.mk 689 [caps.take 5,caps.drop 5] (inflate 689 212 (pack [0x2800000000000000000000c4000000000108003ffff007fffe01ffff007fffe01ffff01fffe000000000000010860000000000018001e7fffee0040002000000000000043ffffffc000007c7bf50b8ffffc0]) [ pack [0xfffffffffffffffffffffffffffffffffffffffffffffffbfffff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xf7fbfffeffff7fffc3dfe1efe1efff8ffc1dffbffdffc1fbf7ff7],
pack [0xffdffff1ddf8eefeffff7fff1ddffe4fc3dfeeffffff7ffe27e1e],
pack [0xff36efdfffe6ddfbfffcdbbfffffef7ffbfd9ebeffffffffbffdf],
pack [0xffbffffbfffeffffeffffbfffdffe7ffffff92a6ddfffffffdfff],
pack [0xdeaddfab77fffff56efffffffffffce56efdefdffff96ebc32b77],
pack [0x5bbd96ef6b77b2dded6ef76ef61ad2ddffa74b77fada6ce96ef],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [[],[]] [])),
(let baseCode := [ pack [0xbb949248353d38f4e6ee53092d4e6ce548e365d38fb53ae52245365d38fb53ae5249365d38fb53ae530e2616a73672b4d974e3ed4eb9491646cba71f6a75ca4186186cba71f6a75ca46445caca618970c4b11122b29269c4aa25326672b16562cac5e5572ef2e695225092b6a3c6952247b6e3ebaf5ca9c7b6dcdae5ca66b6da9d31d32b1619da975c5d72bbcaec69874bd39bb958d6f69c5ca6b15729ac549255293a5d31ca6b14a9552493a974c5d329ac5158c66335998cc6671cec352c62c60d588da6273d6e7ced6cba71f6a75cad49b2e9c7da9d72b5eb73e76a6667ad99aaeb666aeb666abad99aaeb666adddba6562ba6562ba6562ba6562cac54b6d,0x6182a9389c9524d15271392a68d38e522149a3ab72dc76a4444d456118b676ddca4448edbb948ece533b6ee54edbb94ccac54eb94e5d4a476ddca44cf3b6ee5334911db772924d26932b122265624da4924926a2b1a4935158d24935158d24d456349a8ac6935158d24924a8aa54a94d4561351584d4561351585550542a2a45495150542a2a0a85422a2a4a8a82a15150a8454548a8a82a15150542a151522a4a8a854542a151522a4a8a82a2a1151522a4a8a82a1492492492492492492492492492492492492492492684e89d27499a8ac2b132b129a8ac2b132b129a8ac2b132b129a8ac2b132b129a9e9c7a73772b49a9e9c7a737729aac830d4f4e3d39,0x15a713b2b618495a713b2b54995a713b2b569c4ecad5a713b2b495a713b2b54995a713b2b569c4ecada49a54995a713b2b6a5a7569c4ecafbea5a7169c4ecadb5ca383268d49a66ac60d54eb94e5d43532254d59ab24c85158c1a926d8d9356306aeda6a2b0ad389d95ab4e27656b1830756e5b8ed492c549326a2b0a7252b4e27656a9389c95352d38b4e27656db4e394d3ae532350d4562646a1a8ac4888ae9ca75ca4],
pack [0xaedadb6eb39b6c6dbabb6beda6db2bb6cedb33b6c6ab6fb6bbd7733b6c6ab6fb6b6db33b6c6ab6fb6aadb6d36d95db66ccedb1aadbedaf5cf6676d8d56df6d55d75b6676d8d56df6d777f5dbe6fdddfeeefdfd76f9b6f5b776ce77ffe4eac9d593abbbb5cbd94f5b4cf5ffdf77975b4ceee4cacea6993b96e49998c19cecfff9cb68b6ceafd779ced63b5daf66bff5f3a9b6eaedbfefdf5b496dea925b7aa7ff7ffff93b6896deaffbffffff9ceda3b6db7abfb3fdce6737199cde79dd739eb1ebd73fbb7f7ef6fb3bbee676d8d56df6deff99db6355b7db7fb7d9ddf7ffff5f4f77d7d3ddd7d3ddf5f4f77d7d3ddfff96d9d596d9d596d9d596d9d593aa7fff,0x6caa9f6db7db36e93edb6fb674bedbea651bd377d9f7df66667befbdae6f55576d776eaaaedaeabb6baaabb6caaaedae93aadbedbb6e5cf55576d76edaaabb6bbdbdd555db5edf6fb64eabbb49d57ff6db6dafbefbb6d7df7ddb6d7df7ddb5f7df76befbeed7df7ddb6db6edfafdfbdf7df57df7d5f7df57df7d7ff37cbe7e6fcbf3f37cbe7e6f97c6be7e5f9f9be5f3f2f8d7cfcdf9f9be5f3f37cbe5f3f37e5f9f97cfcbe5f3f37e5f9f9be7e35f3f37e5f9f9be5edb6db6db6db6db6db6db6db6db6db6db6db6db6db7b7faff7fdfbefbeefbb6fbbbefbeefbb6fbbbefbeefbb6fbbbefbeefbb6fbbd9cdb636dd5db66d9cdb636dd5db5eb9dbece6db1b6e,0x13edf6fb76db6d3edf6fb75ccb3edf6fb74fb7dbedd3edf6fb76d3edf6fb75ccb3edf6fb74fb7dbeddd6dd5ccb3edf6fb7673ed8fb7dbeddb673ed8fb7dbeddb77d1b1b745c932d9ebd72dbedbb6e55c96e4db2b6575ef753d7ae5b5ef75acf5eb9bb6fbefa9f6fb7dba7dbedf6ed9b366efb3efbecdb65c996fbefaedf6a7dbedf6e9f6db7db339f6c7dbedf6edafb6faffdffb77d9f7df66efb3efbeccccfbfeffbff6],
pack [0x800924b3088022008200249220082000c93108022080200331f310802208020024931080220802002c9249100410004c420088200800c7c662100441004005965926210044100400659189c8649206490364627219b4126049c3b332480490092010820508144101856da943924101874809298c4907904819010891874b6d848048048049558420108040203a94126088020801286941249008012402006da55ad990804900806ad55b6d98420108040201512954a25152894524845b08408408112a935b4b2209208621004410040086d88401104010025910490433333442c22d10b08d10b08b442c22d10b08ccc90090090090090090090090092006b6c,0xc9b384020100a48308040201418820828539071104410434cce492490226410400664c820800c820032082000820800c92000080200818641040064c92082003319990410018cc663248033249006da49249220820a491041052491041052441041488208291041052492489a2d1a34410411041044104110410554651a8e8cd1b474651a8e8ca3512a8e8da3a328d4746a2551d19a3a328d474651a8d474668da3a351d1a8d474668da3a328e895474668da3a328d49249249249249249249249249249249249249249242542a86a1a8820802220222882080222022288208022202228820802220222984401100410004984401100410018f8924c22008802,0x108040201492490804020150c90804020142010080508040201490804020150c908040201420100805049050c9080402016108042010080a9e108042010080a9c10727241d0db24840810008020080049284c829052442110810212442112420408a922082084020100a1008040293264e220882086924d0d9220820804021008040284020100b08402100804054e20820c924931104410436220882086999e649924924],
pack [0xf7fc924c2f77fddff7dff3893dff7dff68e2ef7fddf7fdff2200aef7fddf7fdff2492ef7fddf7fdff30e271effbeffb4bbdff77dff7fc80345deffbbeffbfe61861c5deffbbeffbfe46661637971cdb8e6d99858de5279c5b863a2223b7f76feedfdf5c7af7eb79c675892e7a1c79c674737e3630b6f85e736eee376e7472497b7fb7fb7f71997bdfef7fbfdf8ce79c3cf7fdf7fdcf4e79c76ff7f7dbfdfdc93992916f7fb6ff7f4b19524917bdfef7fbfdfd9dce673b9d9cee7638e662f7bf7bf7edccda6272ddf6df75deffbbeffbfef4977bfeefbfeffb96efb6fba2222bbd3daaef4f6aef4f6abbd3daaef4f6888eff6feeff6feeff6feeff6feedfdca48,0x70c0fbfdfefd24f1f7fbfdfa78f7df730ac5e2eefbbefb84445b6db1fdb47efbfe4448fdf7fc8fdff23f7dff6fdf7fc8edfdff7fdff78747efbfe448e3f7dff220511fbeff9028140bb7f22276fe492492493df7dd249efbee9249efbee927befba4f7df749efbee924924862110207befb9efbee7befb9efbee55419048083104404190480832090d480822020c82404121a901062020c8240419048240418822020901048240418822020c8086a40418822020c8249249249249249249249249249249249249249249241841080200f7df77ddc7ddcf7df77ddc7ddcf7df77ddc7ddcf7df77ddc7ddc97bbfeeffbeffb497bbfeeffbeff9006e38bddff77fd,0x1f7fbfdfa71c49f7fbfdfa6135f7fbfdfa7dfeff7e9f7fbfdfa49f7fbfdfa6135f7fbfdfa7dfeff7e9e49e6135f7fbfdfa5ef7fbdfeff7e525ef7fbdfeff7e527ee1c12786124d6fbf7edff7fdff79fb6b0b2c558aa7bde9f7efd927bde937dfbf6cdbdf7dcfbfdfefd3eff7fbf4e1c385ddf77df709386126bdf7dcffbf3eff7fbf4fbfdfefd2f7bfdeff7fbf293df7dcb6db62eefbbefb85ddf77df7088899b66db6c4]]; let ends := pivots (width 5405) 15 baseCode; let startsPilot := (width 5405) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 5405 startsPilot (fun x => ([ pack [0xf469f1fde6dc77803a1a5cdea57bdddffdded5ffc3ffffffffffffffffffffffffffff037295b19561403b8e7cc3bddd7e7fdbfdffbf9f675e05c1f],
pack [0xf469f1fde6dc77803bbadcdea57bdddffdded5ffc3ffffffffffffffffffffffffffff0b77ddb7bd6f40c781fe207cde787fdffdffffdfe75e95c1f],
pack [0x1469f07cc2dc43802a3accc4243b0c4c4d12813cc2f9fafaff3f3a7d3f4fa7e9f4f4ff0b478000000000c4061ddffc513c0d0f80876986044095c0f],
pack [0xe00161b5e6cc34001bba9c980000c183f9ded5efc1cf239391e9ebc1e4793c8f27979300305db7bd6f7ffb89e620018a6233d1fdfdffdfe71e10000],
pack [0x216134c2dc43003a1a40dea57bdddd9044544901124d2c265644964992c93259292408115db7b8267f3f8e7ddc49dd7e77d6fdb08497e75e0100f],
pack [0xe04000c12400340001801c180000c180000000000000000000000000000000000000000b77d8020d6f7f0401e220540a404c0e01200058c14094c10],
pack [0xf46890c92410348011a0900681691456a4880092022494454a82952a92a452548a4a480b478c97bd4f00c281833fb8000832d96c5fff48a00e9581b],
pack [0x140890080000438020a08042a552181b7dded5f7c3fffffffdfdffffffffffffffffff00244124200800c5019a2064d0104804104a5241021080414],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 5405) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x59fa148fffffffe000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007c29e020fd3146b7ff4ab42cbfe28682cbfe8b009ff8c889fdfc52712df8518b12dfff0c083f1a135bf8a962cbfff1503165e707c6fc0ff7a7f7da0f9b7f8000002448600200201b41b7fbddc4a5fffc71c4b7ffb7a83beeb47f3d60d7afe370470abb329742759f574a64d3096fffad55f738816402ebfa4242016f248b2c34be4989e4f217ffff2ffffbb69000c0dc31ffefd312e6e869acafa6e62cfea5ec945f804878090c020c083021b64d4845046a4255080008a,0x1e3100c0fff24035878840300c200634c0358800d61e2100d030801aff7f19400d3000ca006930019400d2e7d0ff7fd8e441000000000e5d6fdfbc8008040046391047c72000c2006344035c8fffc4041161890e000601940035806118c04c034b208300108007010000640003a008027f9601806b7f80611aff9041a7f0000268e0018bf2804feb300300061009844b88a00000002eb300bff089fdf844b6f7b100207fffe363fe1f9ff9f3fa1c978]; let hi := pack [0x60000000000000d4f88ba8f51e0000000000000000000000000000000000000000000000000000000000000000000000000000000000156c000addc4d80016ee258001bb896000bb82d000c0028c300800a50110001160590000700b600537420202a9081001ac64810000b032c0c46800065011000008a18c8002001320166d2d5a100070c002080073b60d88c88a0100402520910a00033481066c9480042550e6c1001071148fb814040d483d0a6002e1c208e08000002808c11e91bd1405ada5ae10d95453cb4196641a0c280000100004492b7d3f23ce0010244c09171602505819500048136ba06f2586e4b2e970e7c69e4922b2aa3b01ad0ae6f8f35,0x1880600000101804063b183431e3042018064c609018806000c00c0000086006009f831e306cbf063c60d1807008020110200380c0381020000005de40816b0846d98084c7431fb0420180270006b0b0b9766c01ee98c023d827c18c12c23d834d860b600eb600f779a03dddcbeee47002df06304800018c0000d34580ec5879700e064044000044800f16800000a10100bc0037000448000014200002040000400020000000000000000000180602]; let ij := (mergePlanes (inflate 3452 1561 (minus lo hi) (lookup2 1561 15 94 11 [ pack [0x61fd],
pack [0x6000],
pack [0x6000],
pack [0x1fff],
pack [0x4546],
pack [0x7d1e],
pack [0x32d6],
pack [0x1]] [ pack [0x39],
pack [0x2b9],
pack [0x5b5],
pack [0x42],
pack [0x16],
pack [0x485],
pack [0x32],
pack [0x0]] [ pack [0x1c8ffe87c18e0e3e061debf0783e0e23fd7e6191500061803f1c33ffe03f31e38383edffc6bf877c17c340000003000018f830000000059e01220d0a1a08402010ccf02f94211ffa0004251f4fd3f47d1f47d0808508429fa120fa10a101400284fc29f84000000000000000003eeb7981be4f00f9c33a0cfc03208001800ffcafc80c4c0b24c8067d8f819f6147e7b34811e3e07ecfe0fe665c943718c5e0780cf385f0f486c08460077f2022faf6fff5e3321d020f3f20070400d961f9e6dbbd9ac60],
pack [0x1c8e31c1c182020e0620103c9e4790a38200e191500061803f860386009f10608007f9c2c90188000008c16a23688be8fea4bf5ead56d15bc28df285e509a1506872402280001ff83ff0041f0fc210041f07c0000000bc10803f082f000007c00084010800000000000000000005ec83a7f6bfb0e5ff45f2a18bdf79a05cf74570193ebcb24e29ee7d80019f6147e7b348e273a381301f07fffc9432bffdc07ffdea9ef704673084680507a6e6faf6f4f5e3321d00d40364cb84f1608079624b8fffff8],
pack [0x27a10302e30618178c68d030180611e81a1164a05551c5a80618e821f40cc0c1878094030d031a3fa33152023688a48daa43a082d56d10200095080a1080000014940228421010a02142501485214052148528ffd08bc90a1210a2f251f487e8487e90fc0000000000000000002080881a04900d8400262a483ae98019c0f44a0480c4c0b24c800000ffe609d47800008f073a040cfe006665c840700c5400720ea84f00406008460027886c4743634306c44ba3a0c0720070400c001f9e6db82ed7b8],
pack [0xe30000000000000068d000000000381a00000000000000000038600000000000009c000d001a01a0300000000000018a030000000055fa2adf28de504a85129fbf00f90841ff83ff0001f07c1f07c1f07c00ffc21bc0f801ff86f001f07fe007fe0ffc0000000000000000000000000380000e0000000a0430006000307400004000300000600000fbe000000000c10006ba000000000000000300005c00000e287fffbe7f10b8f008019003cc0ffc18c001e1804c33003070c46007f7b6f3000000]] [ pack [0x760067abed428063c9fff],
pack [0xf8005000203fefdbffc],
pack [0x800679412a5406f00000],
pack [0x600000001024000]])) (inflate 3452 857 (minus hi lo) (lookup2 857 15 116 25 [ pack [0x3639],
pack [0x22d1],
pack [0x526c],
pack [0x0],
pack [0x4edf],
pack [0x920],
pack [0x4030],
pack [0x36cf]] [ pack [0x125866],
pack [0xff5900],
pack [0x8cab6e],
pack [0x0],
pack [0x11401cc],
pack [0x150917c],
pack [0x1561097],
pack [0x280e00]] [ pack [0x189c00c04e0ff3803003fe05e73b6b7bf403f70042b634c19901fcf817fc7e1ef87ab603fe79b7db1a35264000808038fe9a67c0f783dc3dc7b906000f35852660ce00001fff3e11be1dfff95e22653033bcadff017adf39fff3ff81ffdfdf3f9fa0a0ecffbf5c3a00867f7],
pack [0x1ffc18c3726ffdfff0ec0618d3fff21ff413c703700630001f0c0f08603b8004001041e307bfff0311ed00080085fff77befa7c0f783dc3dc7cea59d30018ca9633083386fdf37ff7ff9ff53c50467fbeff80c038f308239ff901f831576e5d68827430326467dfd5e3fbe5],
pack [0x1387308d19c2000c1001820e000ff1f30bfcc085001d59e0820004080000dd0675000300214b0004053fc80085c038fe9a61c013804c04c088049411f18ca9620e01282bdffe1937f9ff4004006119f027fc0307afe0307f900ee1da41a0eff82743033151fdfd120643f],
pack [0x1000000c09c01fc02c000016000691f000cc00000014404000000000038004001041e30021030001d02640000000307a8a3fffffffffffff80040001300400000e000007cff611a7f9ff4006221919e0235c0301a5a0007f90000120889a06e82603afc8a8e022008602d]] [ pack [0x80f89b7ff0000077d5790c85f875d],
pack [0xbbcffc800000204fca86400c3ef7e],
pack [0xc7879b68a224a0400af81177980a0],
pack [0x80b0078000002f020ae07c46453c0],
pack [0x7c000000000010c424002081a0421]]))); let yx := (inflate 3452 857 (minus hi lo) (lookup2 857 31 30 10 [ pack [0x6e7e4006],
pack [0xfb47fd4],
pack [0x606bbd2f],
pack [0x10000000],
pack [0x57e1653c],
pack [0x14c70d83],
pack [0x17fd01a2],
pack [0x6000f21c]] [ pack [0x2b6],
pack [0x395],
pack [0x294],
pack [0x62],
pack [0x14a],
pack [0x106],
pack [0x205],
pack [0x78]] [ pack [0x763ff3fbdf9cc63cfd079fa0ec49254039ffcffbd79ff7fe6fe3317e8c981fd07f5087f1986cc18c4cfc3cbe0e5ffc6434d2000000000000049e3cf07f0000000fe20223bf1c00033fe88977fffe2c0039b527c36d5afc07f8aea7a0402d7906780a04004064a59abe9801],
pack [0x387308119c0000c1001820a000ff1f308fcc085487919e0820004080826dd1e751e170001ce0004020000c0000039febaffffffffffffffffe3cf060a02c181f1e7be3ff9c1e659077fdfe0d1fb230ffb53d088d53fc9f998086834e22852efc7f3ffecee4020c591fde],
pack [0x10600c0c880203030060600600000090870030087966000040301200c8260018001e141801ce1880023ff4df1800014228a0000000000000001c1017fbd6c181ffffbe27cffe19a719ff7344001918f39ffe5301ffe200781aea1befbf207ff7e1f0f0d577abff3a6fc36],
pack [0x10000000080200000000000200000090030000004860000000000000080000000008140001ce000005c3ff3fffc00042082000000000000049ffefe9f5fd3e7e0e3863e7c900a62bffffd744001fc60c4003acfe009ffff81a6a0a115cdf8008180c0c2a887420c581d57],
pack [0x1000000000020000000000000340009863000000000000000000000000260018001600000102243007000c0a85f241432ca00000000000007e859c18042d0e0a0020223ff115eed100083bfbf3e2e002880200001002007e1e6e8e000000000280a00000028bdf7e79bc8]] [ pack [0x3c3d07c0],
pack [0x3e827c],
pack [0x3fbc0],
pack [0x403]])); Veto.mk 3452 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x12c850008df77ff9,0x140bfffff1f77ffc,0x1af7fffffdf77ff8,0x100000000000000],[0x937affffffffffe,0x937ffff7e000004,0x3fffffffffffd,0x0],[0x17cc7e07800af879,0x6c4000000088002,0x6cc000000088001,0x193383fffff77ffc],[0x1bf783fffffffffa,0x88003,0x408000000000004,0x7c0000000000],[0x40800000b088000,0x1bf7fffff9000000,0x934000082000ffa,0x0],[0xd34000076f77ffb,0x40800008ff77ffd,0x1bf4000079088006,0x0],[0x1efffdf87ffd8787,0x10,0x1100000080000000,0xeffffff7fffffef]] [1, 3, 12, 13, 15, 20, 30, 39, 42, 43, 45, 49, 53, 55, 59, 61, 66]) (let caps := (lookup2 973 1 284 16 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x4848],
pack [0x5810],
pack [0x5804],
pack [0x1dc],
pack [0x0],
pack [0x70af],
pack [0xec96],
pack [0x7c81],
pack [0x837f],
pack [0x1]] [ pack [0x8000000000000000040000000000000005a92520fc00007e00000020140000000000000800000040000000000100000000000003a45c30000003800000000000000000000ffffc0ffff81fffe07fff00000000000000000000000003f2046410abfffffe7f395c25047ffffffffffffffffffffffffffff]] [ pack [0x28000003dfe9b33f555fad3fa5fc310100000211491f0000c00064407f0fb0000000000],
pack [0x3ff000fbfe69b3035541ad21a5c3cade0000021eb260c1f007800000000000000000000],
pack [0x3ff08001a7e24cdc2ab642da583a9420000001f00480000000000000000000000000000],
pack [0x1400259940020800810040206b4260000001214a0000000000000000000000000000]]); let marked := pack [0x2014000000000000080000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001420064102880000001295405005fc1f0c78064407f0fb0000000000]; Trim.mk 973 [caps.take 5,caps.drop 5] (inflate 973 112 (pack [0x5a925201c00000000000000000000000000000000000000000000000000000000000003a45c30000003800000000000000000000ffffc0ffff81fffe07fff00000000000000000000000002b0040000830000007e1008200420000000000000000000000000000]) [ pack [0xffffffffffffffffffffffffdfe5],
pack [0xffffffffffffffffffffffffffff],
pack [0xfff7c29ffffffffffffff077ffe0],
pack [0xffff7fffffffffff87b7fff987ff],
pack [0xfff7fffffffc776ffffffff807fb],
pack [0xffdb6ffffffffffffffffff83fff],
pack [0xffd8dd46ddbffffffffffffffff8],
pack [0x3fff35bb82ddc0ddc0bb87ffff],
pack [0x5ff800ffffffffffffffffff03e0],
pack [0xffffffffffffffffffffffffffff]]) [(inflate 973 61 (marked) [ pack [0x5ac00200ffc4c4],
pack [0x1fa2c0790035cf80],
pack [0x58007de445f480],
pack [0x50002008a0044]]),(inflate 973 61 (marked) [ pack [0x7fe7c03000],
pack [0x7ffff9bffc0ff],
pack [0x1f00000064003f00],
pack [0x0]])] (inflate 973 61 (marked) [ pack [0x1f02c01964320b00],
pack [0x1c5af7797f31c43b],
pack [0x7903000000],
pack [0x5837007c02343b],
pack [0x5affe21bf1c03b],
pack [0x50006808dc0c4],
pack [0x400],
pack [0x1ea5000000080044],
pack [0x1a0088680ce3bc4],
pack [0x3a5088480443b80]]))),
(let baseCode := [ pack [0x590455962ad69529ca529552942852a54aaa9646654aa50a54a1552c822e244a389a2a5a4d2552a5554a74b9094e512a65d26a9a4d5392a554a94b2aa95ac88aab54b21644642ea454adda5d480f66c65524caa6d4d954ca5bb4cece244a248e245456406404aa9600103210455901190128ad2481d53492055ad528aa5a4883491075555aa5aa910482118422d1122954954caa96aa963ab1571a58ac51a52949aa4aa5293255510cc4a2194ac595d4d52aaa16aa23094d4c4632952298422952248e24c104160402010a200218422d16258a34c0804021494ac51218cd4a318cad4a318cc51218cc5121918a2433144864c51219510cb9adcb91b536b95a92,0xb22ab54691a2d4a5aab8d1638d2355a54b52a52aad51a468b554a54aab5b3d5aa5ab56b54ba694a5aaa54b26c8ae9ba6c9592294a5294ab5294aabd53354894a96a5294a5647552b54894a55ad9eb554b24552a66a1296b592ad425295b3d52d648a16b5a53ad616b5ad6b5ad6b5a53ad71a2ea72a74a72a75a53a53a53ad6b5aeb0b5ac2d2aa9552a55550a9552aa854a55554a968c135446a93448d14d31a304d511aa4d1234534c68c135446a93448d14d31a304d511aa4d1234534c52d29d6a15569712250b1a2d3858844ab50a15aaa56a41158aad5552eaacad562c48962ab554b208aa54ab9252952952a22aa952aa5a99aa554b208a95552e58912aa,0x16d56258e3458e348d57ab5589638d1638d2355eaa52948a248912a4a522892244aa1556244aaa8b1451a2c51a468b50a8b1451a2c51a468b555458a28d1628d2345a958d169c2da9d1628a3458a348d16aaa8b1451a2c51a468b50a8b1451a2c51a468b58912942555294a85b5394904534a55558a348d16aa8555558a348d16aaaaaaaaa451244895628d2345aaa448922891228922448a52948a248912912248a2448a2489122948a248912ac51a468b5555292a94ac51a468b5522892244aaa94a521754285a90002162554255556a4000854a5a909558810aaaa1555628d2345aaaaa9494a45124489522892244aaaaaaaaa0c40a556b67ad4ac8ea52d4,0x295552bd5ab542c4894e16d50aaaac68b4e164115aac68b4e5712253aad48552a5712253a54aaaaa964115385ac2d55556b18b4eab52156a42aead56244a70bab0b6eaaad58c5a718b4eab5215562e244a772aad5baaddab8d169ee6f3aad4855a90aad56ad5d5b5385e2d29d4eaad5aba96a509c4a52a95553d5dac82289050d624958444aead62495a2da4ead6511ac4243145756aa51108c22471244a955418818c14a2c6b1468b146b1a2d44255554a212d4c46328b1c691aad52aa528b52aead2e8d4a952a5109442515ab528b4425ad4954a2d10952a54a94b689aaaab14691a2d552ab14ac592474e5556ac923a78b2b556b95b53aad48552958a348d,0x85ad6b5555248e9cac62d3aa95d4855a90ab124aaa8c5a72b558d169cac62d3aad48552a14a904561654],
pack [0xdf5ebcf6ee72f5697bdef75ef4e9debd7bbaf7d4d37bbd5bd7ab75efaf5eb77aba93bb3acd2f5eaddd7a77bdef6f4f9bf7de69bbcd3730d3d7af5a7baf56fadeead7bebfd6fd7faef7ab93df5d6fee55ffffff92bffff257ffac8a9eb77ab6aea776f7d6fd6fbe976ed49baab3df5bbf5beded66abf7759aaf56f56feadac8b75916fd7f56adefb7158b57d52ff552bfd79f7bfaf3baf7eb95c753ffe5753def7febcebdffffffc52b838a57f88291c4bffffef5ff2b4f7b6572b4fd76bb537b72acaea7c9049e5622635eb146bb537d56258e35cac44c6b5f5f9c51567938b567f938b5679c51567dd535fbbaa6bf754d7fdd535fc52bf3ff9f7f3195f7bfff,0xbe67b1d4f53b57bd8e3a9f2ba9ea76bd7bdebdeeec753d4ed777bd7bbb1aad4ebdebd7bd7bedf7bdeebd7bedf99fb7edfbbf75f7bdef7bbdef7bbb7499d6ef7af7bdef7bd2ab75ead6ef7bdd8d569dd7beebde933bdef7bdf66b7bdef4aaddef7dd6f7bdbd3ef6b7bdef7bdef7bdbd3ef71aaea73a75a77a7dbd3bd3bd3ef7bdefb7bdecedeee9d5ebdddd7af75eeebd7a75dd7af79db7ddefaf7dddf5df7be76df77bebdf777d77def9db7ddefaf7dddf5df7be76df77bebdf777d77dede5e973a7772f35bbd7b1aad2bdfb6b9bd7af5eebd7a499dfbaf775efaca6f77ed4ed7eebdd7bebd7a55bb72b2f5695e955baf5eebd8d569dd7bebd6f775edd20caeb,0xdab72bcaea7caea7a9dbbadcaf2ba9f2ba9ea76eee739daab7ad9ee5672ba9ea76baf776b77bbb995d553e5553d4cd53b995d553e5553d4cd5ddccaeaa9f2aa9ea66aada9da9ced69f32baaa7caaa7a99abbb995d553e5553d4cd53b995d553e5553d4cd58d5694e77569569dad3acc6ab35a5ddcaea7a9daeebdddddaeb7addeeeeeeeeee5753d4ed76badeb77bbadcab2ba9f2ba9aa768e739daab7ad9eb72acaea7caea6a9da39caea7a9daed75bd6ef77772f3b9ced75bd6ef776aadeb67bbb9ce7277b4e9dd920ca16e774e7777764832855a5d939dd99aa7bbab7772ba9ea76bbbbb979ced55bd6cf76aadeb67bbbbbbbbb25693f76355a77a556bdef7,0xeaddd5bb29ad4ec6ab4e76b53baeed4ed4e771aadeed4ed4eb71aad3eedceb35ab71aad3ad56ebba76499d39decef77777b0a34fbb73acee759d94de355a73bdb3b7eeeeed851a70a34fbb73acf6ee355a7df76f5fbafddba9da9eacf3eedceb3b9d66b55aedecad29cee56974bbab5dbd95a539dcad2e97771b029e355a349d4ee6739c539d94ee673edbedd94eb2a9c6ac3474eca7ad95cad3e5753d4ed5364ae4ad2766579554f9554f533546adddd7a356b6572b4f95d4f53b55eebd4ed5eed94edbb7af5ebd1ab46ad75ebd4ed46ad6dcccd3b51ab5ebd7af56dbb7bbbb5d6f5bbddd7bb756ddc6ab4eb7776e355a7bb5bddbbadad3eedceb359caea7a9,0xadef7bdddd8d569d6c28d3eeaddceb3b9d677339be851a75bdda9da9d6c28d3eedceb35a756c6ab676b4],
pack [0x103410c4884306126318c460c68d18c1a223051cc1a231e3183c46081a0958915524cc15166460d11184ba229214850c01a8b1951632048118346222306081888c1a28f40c51ea3c4430071478cb736855b66adb16cd5b6359413309589159554998440c40c42924d5624504111031d0310e8a8b19472a2c6460c68a8c141322826451f460c18a8caa55a1bef6cfaf5918358aa3062304a64aaaa45292aa4631888c18d1ad9a552a50aa54a169aa4aa915aaab58aa959188d2a95917bbdeefa8c9525548dbaed6cd57558a6aab1eefaccd535558d9aaeab1edeab2ada16ba55a16aba55a16b2ada16f3afa9de75f53cebea6f3afa92a50a1ad0a556ad8a51a92,0x28622aa90a4c1a315555209552549831a318d1888aaa4293044631a222ac4a68c18d2631828cc63188c1828ca18a328c831060c6318c623108422246d59b126346318c631b12460c1b1263115624d11820c118dab324c6314630649886c4910c41834631c258c706318c6318c631d258c6ac49cba6b84ba6b1c25c25d258c631863a318e8e888d368d1111a3446888d1a34d118304049210c42321088448610124843108c8422112184049210c42321088448610124843108c842211218786124234443c2ac49a2ac4a4d121c18d1a34688c1a2ed5922344460a3c834448ffde488d1182058249a224303069268d89230688c15624d11820683444609176ac8c,0x608c9525548255495260a232549552095525498288c633555856648e0c9552149823444558922244aa8a4128a4a9109a244aa8a4128a4a91091122554520945254884c152212e8e12c895514825149522122244aa8a4128a4a9109a244aa8a4128a4a910956252e8c4612e0d1c25c1ab12784b1125548526088d11113555856648888888892aa429304d55615992223254955209552549868c633555856648c9525548255495261a32554852609aaac2b3244447462319aaac2b3244d5561599222318c746068d10376adac8c468c44440ddab6b84b03a31121062223c444955214982222238319aaac2b324d556159922222222292b244455893463624d18c6,0x8c11183028c268ab12974709a2488a9109746ac4988a9109706ac4a58890c118306ac4a5c260922346ed5b5d18e8c444463a92d622430448608814555894ba303a3a288881d496ba92d6224304448d5894b0404c68a3450352212c20958890c112182309848181c25d1c8e12c962309030384ba391c2592c44702a895891592644843151618814484310890c814504c8aa49589440a2234aa56412aa4a930d0d25525648112a4a2924a292a4436a49111a35248d2a95904aa92a4c3688c191060881464a9a3460c1a926a49468d19106a49090c46441a9268c1830624a922226aab0acc911a2246091ab12d704440d5896b23831121c1c258890c11832554852,0xc18c6311115625ae0ea4b588c190c11218224218a8d496b831152212e0ea4b58890c1183460ab1274706],
pack [0x144bd18708c7c79bc2108478870e10f1c223c4033dc221821e30478a25ebeee3efff77d61b9478e111e6dc2f5c7bfaef36b0de561bcac37d1e3843a23c78a2688f1c200513400803463cda10063243bf55244aedd4895dba5171ddebeee3eefbfeef4513513629bda987fefbed144d144d888b0de500ac379478870c8f171ddae3bb400478f10afbfdfefd6b58baf5e51e15eca3c223c73dff7dff5cffdff7bdec8f08e1291365fffefdfffd4f7dff7fd52aab9eabfefdefbfdfefd62315b4cfbfeffbfeb6db65bbedbeebdf7dd5b4cbbbeefbeeb77db7dd898aeff6fdcedfefdcaedfefdceff6fdcaef4f515de9eabbd3d4aef4f5fffebd29eb99df6eb9d2da,0x209a3f7fdff79c21fbeffbfeffbfef21c210e1088fdff7fde44421c223f77370f10e3421e202842108f1e20282680a02a0d41e84210842218c622387661ddc43842108421ddc478f1ddc4211fbb8e11e283d10ecc2b8842101bc5710c7771188507b8210f36843c2108421084210e36843f7736dc4de6dc4d0f36f36e36842108a1c108707088e270e1111c3847088e1c38911e3c43b6a0f341ca0f683a81d0eda83cd07283da0ea0743b6a0f341ca0f683a81d0eda83cd07283da0ea0760f9bc63844707f771c3f7737e1423e6e1c38708f1c3b661c23844788037b8470a910708e11e28a7a6fc2387c7c71bf0eee23c708f1fbb8e11e2897b84478e1db308f,0xbcfbfeffbfeffbfeffbd23effbfeffbfeffbfef488421efbeefbb88787feffbfef238447eee223fff7fff7ffff7ffedc3fff7fff7ffff7ffed11fffbfffbffffbfff6f1ffbdb7079b7ffefffeffffefffda23fff7fff7ffff7ffedc3fff7fff7ffff7ffedfbb9b704479b78e0f36f0fddc1e6d11ffbfeffbc88e1111efbeefbb888888888ffdff7fde7befbbeee223effbfeffbfeffbfef48421efbeefbb8fbfeffbfeffbfeffbd21ffbfeffbcf7df77ddc4444382210f7df77ddc47befbbeee2221084383c70e1e1db31370447044447876cc4de6de1c11142f9a2230447feffbfef222221e10f7df77ddc7befbbeee222222223ffdff447eee3843bb8e1084,0xf111e1456f370fddcdb83cdc2688ffdedb83f77088ffdedbc3f773688a13ede3c3f7736f3789a2383b6626e08704444421f5c9a2284fb509f6a2b67eee6dc1e1c1c4888f0fae4df5c9a2284fb4707eee6dfbb84712389e1ffbdb7d72688a13ed427dbcde6f0f0f36e07079b4da23cde1e1e6dc0e0f369b44414556beee3effbb50bcd61be6a2b50bcd07502a2b5c776bd71efeb515a3eff7fbf7fdff7fde9fbffbffbfefffdffffdffffdfffa7d71111c3eb8fbfdfefdff7fdff7a708f1fde788a2b16cdc3878f1f5c7d71870e1fde7d718a13b7f79f5c70f1e3c7b6cda223df7ddf77111c23878e0fddc9bc44787eee4dc1e111c2f0f3688a13ede1ffbfeff,0xf084211111fbb93787d72688f0a13ed427da85e6c8fae4de111ffbdb787d72688a13ede3878fddc383c7]]; let ends := pivots (width 8528) 15 baseCode; let startsPilot := (width 8528) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 8528 startsPilot (fun x => ([ pack [0x1ffffffffffffffffffffffffffffff7efffffcfdfffffffffbff7facbdbd8d807e7d7bfc5c8febf4bdaf9b4f1fdffedfefffffffffffffffffffffffffffffffffffffffffefff7dfe579e77f1bbf7eff2dc0010fffff3fefdff1b003fe8cfbb47ff939fe50104aea13fef9],
pack [0x1ffe7efff70efd2fbff7f7fbffffffbffdffffcfdfffffffffbbfb7fcbdbd2ded7ffdfbfcdc9febffdfffff7f3fc5badcef7fdbd773e7d6cf41dbe5fffffffffffffffffffffbf6b3f3fc7fcb0fc7fb370ae0001080043bfefdc0a48040183fcb787f9bfff5e10faea93feff],
pack [0x7defffa578bc77df15f7caff87fff3fcfc5e810fe98ee7ec3d7effc89a98dac1edd2afcd89eead49aedca7e1fce90046c7ff1e781f61078fc1a7e3c331ec1b18492e38e38e2c49e7f8fc732713830c2605c000000043986accf5b7fbff81a327e239146e0a10a06001b8be],
pack [0x1fab917618f31ffe63bbecbda67ad848d23fefcfdffff3bf37969daf09d1caced41adebec9c934affeff4fe773fd16e9b80842ef9fe78efb51e651bffffe5fefe7bed6cb2cb2c1b6c8c53a8fdfef98ffdffbffffffffbc268d1b0a4804000e44979da9bbb954101aaa835666],
pack [0x398172b578ad72cd91e488a213c9f17c5e4e818eeb86a1e63d6ebd400bd85a40ae402bcdc9fe8d488a48a001fdffc0785b0e6288e1fffffffffff60c4e3e6c66b6d7555555c1bee8dfbfffffffe2ec66fdfffef7ffbca7cf9ff7b7fc000ffbb7fff0ac0054105aea926676],
pack [0x1f8210044a87728c366a0837046c100f83e1a14e5114791e198291020bd0028497519f9000000012b751b357f20116edbeac73ffffff8efb51f655a000010000000000000001ffffffffff3ba7f3fffffffffffef000009962c40a48040103a49382508e914e00f04092ca87],
pack [0xfc67e8f4a8ffa8f376e1b775fed3f9fe7f1b14ed0167d5859829947834042c6d7d9c930c0415832b7f5bf539265e46c94fb9001c140f200ae3aea483089c390df5569a69a693e49373ac698d8ec5d0399d200010800433ba5c40c4ffbff83002005899bef1a00b88801bcd9],
pack [0x14ffffd9fff543d1c8eebfd559800608020e9a0200c00040823d62f8cadbda1412361f9500800297b47527500288a9056a76adf026b815fc2a09081dfff6b1f7b9ebb9ffffff52b6152a8144486464f1895200010800439d62500a480401814020024827f70e00f242924889],
pack [0xb4068810000000100154348e15aa664190174c5083810c035a28550810000000000000b0d48a4084a2e46a45310138040100c00000061003001884dbff611fb31cb19fffffe2c00080500800008180040280000000000a68d180040000100409005d1300004004aaa91b660],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 8528) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xd22f02affffffffffffffffffffffffffffff4e2dbf4fa7e383efc3fedfe23dc23ec5ba1f447fbbf11fdd07d17f7bff6e5fb93bbefc4560fb17d78f01dfdeff11fafad0fef7fbcef777dfad97daafb6b11feefc47ddb5e7f7bfcad01556dd5200025c0120001000600000a00000000037e2e0007081002102000001bc3000000c000150002800400070ad015af55beaa54a04019c1b75fffbedeb9adbd2eb6fc852e7fd6efaddd2e449308e1500602bbcbf3bf5c163c6705cfcc173fdbcb0faacf4300a870e310b00fdfffe2019ea302e7bdfa1bc38a5fe0674f6fc783c5ce0b13d3db7b10000206001003000a000070181e03030181e03000183e7cf80c3e33,0x3660001c280e1400000001b9ceffe0000007e6ff800000faf8f06defefe6ffe0000007f040385000000006e73bff8000001fe20dbdfefebefeffdcfa01f7f00e1800065708010001f1e001000102400000300c60200000001ff00008000014060000007c80100020c0080007ffbff80810000800400001ffbfb8fbf7181beffbb7b8c0dfbff7ef8f83e03120007fffbc000d0000000900007fcd1afc780ef4e0ef6dbea8020002d95c10e00000001bbb77b00870001e6f5c7837b7577dbcdb2fbef7bd6def11092fb685706ef6db6ac1f727a0db8f01dfdef020080b62a030800161bfedfb7fffdbffe83dfdff7fdffdffb7fb7fffb7db81f1680fc1a81e0,0x87ffe834017dc00bfdcbc000dfbbc7836fb9c1fda38fb3e80f7d3dd7f7bc5befe20dbdc5b9fffc1ff73e80fc7836fbff07fb5fbff83f16fbfc80e000beffddffc00be5ff8836fbfbf713dee006ce0fe7bfc416dd031717ef8f05b383f82d15f7f715bcfee2b7fe2befee2b79fdc56fffbff4fa04fffef6ffdfffdfefcbfbff7ffdd05ff7df8d0000000000000032000180000000000000000100000200040060000000000000200001bc3f50000030008006003000c83328348000000ad7ffbf02100000060fde3ee1a06fbfb8340df7f7497bfbfdee02e0000040210e1800000000e1020c0000007fc0010001f7e1800]; let hi := pack [0x410c50000000000000000000000000000000a1c240a0501c34002000001cc01cc03841003980000e6002400e0000009180068440039a9a00e0206000000000e60405080000042108880040200540090e60000398204810000006012cab02244fc7af67eb1f3148635f9582e21f043e001d7b3f93b77fe76efffffe03fc8bbe73bde2a8edd475b2770060128012e0040000987863c48a2000001065242d149037ad18429105222d1bb6cf516afd8fd4424f4002788c218fa0010688000047015008c7b418c1cef06f020001dee215cf9080004e03865200f80b09030343211b4c82c240027af5de1bc69f0de74f5ef8f466068ccf0661e8ccf61000005a10100,0x800000303e1830000e0000021001000800011004008000006000200001100100080000c0f860c00038000008400400200001800400000000000030006000d0160000080018000020600f0000000e000004e609e0c000000201eea30000741c1000000801e0000041d6000080000040e800017300000020000000000c2240000480611200000005044180c00000000038a600001c0000002c022e5030000031a00920157dc248126a3ed1f5cfe192000800ff68011219023000008a800410450000042901080740009628f800900853400085c246000000006841380101706330016000204000004000002000000000000080080004020620083102206211,0x7380006001a80311400341e31200430001006220200000c001000000000030000180040300000000000c0000300010000000400000000c000035c180d4000000031141a006001000000ec2018893110100000012000e8e80000004c440580000808004001000800001010008002001000400300030001080000000010300000000024800820026e2da01300000f0cde0c3000e68030200f831a8c2ead1019b10d01004018fadac986be43c006bd7acc616301ffc6611648c689675ebd600000006df60000291000001c1890000783120000a280000201c01400002d07d1600000a0010875400010008020000000000a7a0]; let ij := (mergePlanes (inflate 6023 2769 (minus lo hi) (lookup2 2769 7 610 22 [ pack [0x9],
pack [0x72],
pack [0x0],
pack [0x7f],
pack [0x2e],
pack [0x6c],
pack [0x6c],
pack [0x13]] [ pack [0x3cb894],
pack [0x4b169],
pack [0x2de000],
pack [0x120fff],
pack [0x64ca8],
pack [0x8e69f],
pack [0x362926],
pack [0x0]] [ pack [0xa7f80e3ffff07c4003c03ed074248688c5e7fee8fdbf1aca4490d24800aa8124c892186a29124dd581280812400c1280bbcf33f8c5a79c4780c3ff87d21fb0f8e0fe8124fd81ff9200d0fb3688de9ec3fb2261fb3b33f5d0dd53b27a50a53ffffffffececf4a2a9fef6f42157fff8b57b17feef7bfbdae96eba972bcef7ff0b17ffffffffffffffffffffffffffffffffffffff0a82f06e5d2497d3a298e3a081c8fd3810ab8087d1c922a98637a10baa18f610aac7f0e4910a78de2081c8ef88215701c003f4ffffe1ce0703f5fe1555ffdffffffff27fffffffc619803300ffd8fde3f409f6e304d00ba000806f7fee8ffe60fff3e6e637bfffffffffffff6,0xf0f83d0a5250d00aad0080f018e2301290d71bab0a84125383002ab46490068a492b443fe1f8af0501dd5c3f611fc0087ef81888fc503d0a078f0187c02803c780c3e014000060f9703ff9ff0a9fe02a6b77b7649ffb1800fff3],
pack [0x5987163ff5feff963ff97fd2f4edbe87bbd3fee9ecace79eddb7d6db9e5f876ddbb6fb9e7b76dcbf8f6b9876dc27f6bf7694f1f0c707004504c27f8ff63fe5ffe27f976dff8f7f6220a082ec60ca8450f000218171710cf6cbd456de806f700100003e805f0021b80f6546804a0d0d2fd1a8a5fb91ffafb7ebfb797e5fbff8e1df278b9dc00000000000000000000000000000017c4f8e1cd6d97d321b8a381a1c0cc3834081537e23b6a1b8032a3408000f434080bf91db406e89801a1c02608681001c002bbaa80e1ce070035fe15008083000c0026e00000000619800200cdc09c00001a94e300c00980f8864a7b6e0ffe60fff3e4e6232dafbfdffcff7d0,0x1f0f1fd0a5255d2e5fd21bffc0fe3f092913f397f179df6d789f397f4edb7ce9edb5f5dffe1f88f0507cbfc7fe2cfea1bffd2af33ffa57f775fffab0feaebafffd587f575d5573e7f3feb79ff157ff055eb77a2601ffb7bd579ee],
pack [0x5987163021c66182041c30d1b400068f7a78c7e8e8ace88810008401cf60800082001fa320400ec18001c8000c17800756e03b7447c7de2340475f86921a2080e1e8c000d180007b04e87e2577ee9502cfffdf8c140210c0ec5080582980054faabfe9b3038536067cf7481fca0d09b39128b673df9dae02eba0559d673fd0a15f278b9dc0000000000000000000000000000008803047268009fff6604b26207f8de2640ffe0c5004007604f3ba40ffe3cbc40ffc2002002981ca72207f871cc81fffffffebbaa80fffffffc3fffffffabbfffffffe81fffffffcffdc23a24ddf8bfe3672094fb0be24dc4f9fe4a7b7ffffe60ffffffe6232dafbfdffcff7d1,0x1000fcd01d1f0d1f60d0007ec2f61d0ce8fc71d8308c0200385efd8344000e6880023403ce0187000ffec1c34613d000070f40eccd1e800088830410410004418208208003fffbf7fbfeb79ff157fffd5eb77aafb7fffffff79ee]] [ pack [0x2a5a09a155550a85ada1400016de0b6de0060000055b6db410001381835b4a5aafbfffffbfffe2009d55150441b1fdfff00000017f98040000fc000000038b00c03180040c300a78c673eb6bb],
pack [0x142402000222000042a080000000009201f801803554910800000010a00084044004c626db101fcddffffffeebdffffff000000985e81c0000fd2b8fc00007000b33e1cc3f399afef77b0868a],
pack [0x104220000502b5e140000921f40000000600c7f003400000200080a54a2ab7b939c924e7e230a155150457b1dffdf00000087830180000012b8fc0038800dfca79eb33cdd587398cf3935],
pack [0x8a150000a85ada1400016de0a00000000000550010010001000800b4a5aaf84c6269b10154142aaeabaa26a020001000b810487e07ff8000000000004fe14ca19ab30c5550108840c482],
pack [0x200104008000000000000000000000000000082400000000000000000000000040610c0022000000031a08]])) (inflate 6023 1359 (minus hi lo) (lookup2 1359 31 99 25 [ pack [0x407a0f4d],
pack [0x3ac88d57],
pack [0x69bb1e8b],
pack [0x0],
pack [0x77a36540],
pack [0x47a842bf],
pack [0x23284240],
pack [0x1057bdbf]] [ pack [0x1356210],
pack [0x13478e7],
pack [0xcd63b],
pack [0x0],
pack [0x2a4407],
pack [0xf51499],
pack [0x7a6b85],
pack [0x10022]] [ pack [0x5e0028020352e6f400580000800394bf2f41fc1607e27f802c78de11ee9c0063000805e9c538ce000000010fb838864e3f5fff9ffaffdefe1f1f7ffffffe000fffffff07ef0ea000423264ae1032028024c5d3396e2cfbc7f99cef3742040100801e08e210f04c020251ffefd924002e00060e6ea297c44a95dfe6b79feff2ffed437fe3cbfe37fcbecfecfc7e57607f3fffb9d8ff83900b61bf7fe9cdfff573fdcf7cf9700030301fbe],
pack [0x5dfff7ffffffffffffbe1fff807fb51fffc6006e78618671227e01b2111bb08421080019c5390840ffffffeff7f7ff803fffffffffffedd9f0e000000000e3f000013c006f11bb805bc118019fc033b5ac5f01440e6003c3a9109817421b06017067b60c2e6d0a05f0827fed3bf6c05f00084c06f21fe54894dde61f91221b7fc807808c3c3e07fdbec82c30505763ff3886914f2bbf91f9c0bef001c9c0f08fc20f007800040002073f],
pack [0x7c7cf61ccc840c3ff9b21ce7006614b077fe03e9e61c007fb39801b2111bbf9cfff80019813f39ff0d060760000100f1ce07552a703a9300733f9fec3de6021fffffc307ce00db80040082401f40080a471023829053003baf73887fed9f07ce8c79bf1e1019443a012cffa118041f8efff81c000203800800802537f56e52bfda837f6fefc037fc86cfecfebe413f0018869058f3c3ee0000be7011cbde013030c0ec027260c0c0673e],
pack [0x7e002803007b3734005de0007f8235102041780006000000a2180011801bf067000f7a00801e3980000001100000000e01e000c00f0060001c00600002180000010300004000a40442800000108007826551018009c00405e194a93f021fdf0e83603e0f11144f3a3882cfc3e052c05b000e4e60720fe54895c3e637f36edb3e4803000c2c000c02c6280132d05123009a06c6f0e7c38001c002800040010e7031c0e0878060c0c0677e],
pack [0x220038040400043400300802000394101040841006000000ee19205c607fb31cc000840080180800000001000000000180000000000000001300180001860000000100004000c000000000001940080a4510038016410021a11088081000f801738180002e8b2005c48237aedbf4c05f00064e662207c40811d9e607edff76af8807800008000c02c6280031114760803d064070f143400400320001402001000c00100040000000073e]] [ pack [0x791778fc07e100301fc1a3ec3],
pack [0x600f9c00077c47cfe7e019c22],
pack [0x19102203f8e5400fe76025edc],
pack [0x884000700000e1b5fe00dc],
pack [0x1c003c00018000004a044002]]))); let yx := (inflate 6023 1359 (minus hi lo) (lookup2 1359 31 103 22 [ pack [0x5f182438],
pack [0x5edd4b9a],
pack [0x5a63ced],
pack [0x20000000],
pack [0x64571c40],
pack [0x2244f4bf],
pack [0x33505460],
pack [0x44aba99b]] [ pack [0x105e50],
pack [0x1188ed],
pack [0x100e19],
pack [0x2a5084],
pack [0x20b465],
pack [0xe1979],
pack [0x7b841],
pack [0x384686]] [ pack [0x380704633434007008020003c21010019c10000000006c19205de075b37bc0008400381e39bff2787911cbfe3f304e6755ca733a803f80c000114000fde0000000c00ff17f8442046241efcfc4fd9bf5264681f207dff99ce9df2fc000b00c61ffffffffffffffd6ffffffffe0dfcf3fffe77f5fe57d95dbe667e76e9b9ffd003ee3d3fff3fd38d5cdcc6eb79c76da06c6f5f63068cffc3fdc63cd410ffc33c0e387cc7cfcfe675a],
pack [0x18321e03300c4c00651eb18ff983dffaf419c1619e3f9804c7ffe5deeec437bc00fffefc7fef7a80081808e3400c0707018aa1580c51ec0101f87eebc61000ffffef37fb37163ac00046241e80fc4fd9ae4264680bf6fe5ffffef5f6fc000b00c07c1f1018981003bd67f7fffafe0cecf3fbff15f50007d01200067e98f23403d385fd3c2d7e3ec109471c062981c198586970dfa3051c404c020121abefa0fcc3f9c7eb3e3c3c1e7da],
pack [0x18321e3306334340651eb187f99c21080380381981dbe0eb186000000104c001ef77a0038000828c2f9f991cffe7f304e6755ca733a803f80c000000000e9e000000cc00fee83ac04a0e00e18300783ef6401fe862c6bdff99ce9bfd23fff4ff38781f1018901003bd6fffffffec0dfcf3ffff05290007f012001f65891275ffd07df4d3d281d13ef6e73f3f3f86f99a50007011a3c07f004c00000083efa0fcc0f1c7cb000000019a4],
pack [0x200300633434005008000001801027780381819e478eb180de000e980c001ef801e9c520ce280000010000000030406000c0030000000003802e8400000380000c400371607bb95f7ff1e005c07c010efe0280330be5ffffff40ede000f00c0640e0c0e49ac0327dffbfdd7d3fbffffffff98dc000026b2419e00981205fe7c07fe1112f51112947fecc2e889c7f45512807003c06f2384d5eeead78c08f0e0c1f603c1c3c3e1880],
pack [0x38040400040000700802000200103740000000000000000000000001b00000080009c520003f30000001c8f81e30400000000000003e000000114000156000000040036e80280420e00e103a3803dfa401fff82dfbe5f99cf940e02000f00c1801f000800000337d001004081fa0fff9b18000b01ab7010001e80000402037f87ff3d3fff3fd39d7fecc2e809c7f40a81109083028c8078021101a86300cc0330018038303019881]] [ pack [0x1f1f21f000e047ffbf192e878],
pack [0x2e0801ff3b7e03002041f3f878],
pack [0x7007f3ffc48e0444403e6d1000],
pack [0x7ff80000000e3cc444006c0078],
pack [0x600000000c3003860000000]])); Veto.mk 6023 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x400a35c71,0x1ffbca380,0x36f3becfe0,0x90041101f],[0x3afe5fffff,0x3afe5fffff,0xfe5fffff,0x1a00000],[0x2503e2e001,0xc000d1c1e,0x40000002f,0x3bf3f3f3c0],[0x3ff111b3ce,0x1024011,0x101f000,0x1e0c0c3f],[0xc0c0c20,0x3ff3f0038e,0x3a00000000,0xc0ffc31],[0x3a000003ce,0xceffc71,0x3f0000339f,0xcee4c20],[0x100000030,0x36fff3ffef,0x90ce30c10,0x36f310a3ce]] [0, 2, 17, 24, 42, 45, 53, 54, 55, 56, 58, 59, 60, 61, 64, 66, 68]) (let caps := (lookup2 1857 3 509 22 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x378081],
pack [0x354205],
pack [0x1400c4],
pack [0x23c3d5],
pack [0x0],
pack [0x2232ee],
pack [0x396460],
pack [0x18208e],
pack [0x23dfee],
pack [0x2]] [ pack [0xf82e1e1062fa0ba6b5bc841dd22229e09e20cf02e4c37246f7b77bdbafffbfffa0001025fff0000000000078f71ffe0080c056e36ab8f1f1992adff8023ee60c14ffc1127fc00109027fca80013ffe244ff8404bff1ffc50028db7002376f8810b692a0010ff8a001176e000446b2105fc1046fff4203ff1027fff04c9ff0480408fe008ff882a027fa001fe0101ff8913ffe091bc61e077fa000ff0009ffe8047068c012246882038816d7490c419b8e4e871e84e01b5b5b5b4002040902004192100083fffffffffffffffffffffffffffffffffffffdfffffff7fffffffffffffffffffffffff],
pack [0x4011103b851051c5510f849cbc3c4100087485a0f0907b10800040017dfcc006d607824000f636018c00003004801e381e4490c704304866250f8078238803016003312022c310902004e84093fff264c06c0400018025902cd83d067f4f891f1603a191f004b2075707a0c56aa14020310c00006212009037fffccc800848240801c18c0087a0280300a01310000491a001991b1038240024600083080009846c2ea531be7d4b21f777f74b8fb09875cf608ea3e08004200000032bacead784fdf418ab7ff3fdffbfbfe4fe7fffffe5fffe7f7fffffe4fffffff7fffffffffffffffffffffffff]] [ pack [0x40200be8e10fe000000000000000000000000000000000000c000007270040090802807f89f3e40003fffe6817d3b8f7b0fff3fffffffffffffffffffffffff],
pack [0x108002304000d828401fff0000000000000023fff0000000211003b46dee3bde96bb5bf6feefeedad3bbfbd1bc06ffdd04e0008000000000d85644410221fcb4],
pack [0x8410d706104d814101fff04523200c1889103fff0800001c0205c4be0600020a85fec0f0110106d384000064579a267fce0f88ffff0ff9c0000000000000000],
pack [0x3ff80000000000000000000000000000000000000000000000000000017de0000100101000000000098686000000000000000000000000000000000000],
pack [0x40000000000000000000000000000000000000000000000000000000000010840000100040000000100000000000000000000000000000000000000]]); let marked := pack [0x1000000000040000000000000000000000020000000000000000000000000000000000000000000000000000000000000000600000000000c0000008000010000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000040000000000000000004000800000000000000695000c0018004e000680000000000000020008020000101000827a02000d3d97c4de776961c5bfbc407000ff24a0000000000000000d85644410221fcb4]; Trim.mk 1857 [caps.take 5,caps.drop 5] (inflate 1857 992 (pack [0x107d1e1efbd05f4595a437be32dddd61f61df78fd1f3c8fb90848842457dfc8007fffefda000fffffffffff8708e001ff7fbfa91c95470e0e66d52007fdc199f3ef003eed803ffefefd80357ffec001dbb007ffb400e003efff7649fffcc9077ff596d5ffff007dffeec93fffbbb4defa03eff9000bdfc00efd8000fb3600ff7fbf701ff70077d5fd805ffe01fefe0076ec001f6e539f9f8805fff00fff60017fb8f9f3feddb9f7dfdf7f96afff3be6471b178e17b1fe4a4a4a4bffdfbf6fdffbe6defff7d05f1e442822820200892962000003f0ffe0042100000080000000000000000000000000]) [ pack [0xffffdfffffefffbeffffefffeff7ffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffeffffffeff7ffffffffffffffffffffffffffffffffffffffffff77b367f766e77b3fffffffe84e57b5],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffff84ff9fe3faffcff1fe13ffc219bff7fffffffffffffffffffffffe6fa7bf9fe7ffff3f3ff9ffff7d9ffb71f7ffffffffd6fffdaf800bffe001fffeb7fffdaf2ffff07fcbfeffcfbffffffbfb3faff97ff5ff7fb3fd7ffc1fc3bc3bf9ff7efbff100678fe180ff704c6fff9ffd8f1f372f575ed6bffffffbffff4],
pack [0xffddffffffff8fffffeffdfff8ffffffffffffffffffffffffffe9fffffffb7cf85ffffefdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffdfffeffffffff7ffffe6fffff88bd1e7ff39fffdffff73a7efefddcecfb6b45982704e57bf],
pack [0xe35585f19ee38affeefbfeb7f0c28cfff4fbedf6dfdfdb7fb6fcebfffbff273d9937ffa8053fffffffffffdff9ffffbcfffb3efde7effe0bffffc1ffb3f7de7fada63ffbfffbebfffefd7d77ff8f39ef9f7ffefffffbbcfffffffffffffffffffffffffffffffffffff9f93d7fffdefdcffffffffffc0880104e57b5],
pack [0xfeeffbfef3fddd8e3f2f85ef0dfdf77f7cfffffffffffff7ffb799efdbda79e4e41fffdfffffdffdfcfbeb8f9ffffbfffdfffda3fbda7ffe571fffdfffda3fbef7dfdfcfbffffffffffffffffffffedffffffffffffcc393e3effffff7f7f9cf26f8fff88bd1e7ff39f8ff1d2fffffffffd8fc77fffc000017fdffff],
pack [0xfeabfbfee3fdff8e3fff87ef0ffdffff7cbdffdfffffffffffff9fffffff7ce7e7bf7fdffffefffffffffaeddffb71dbfdefdfe23857ffffb5dfffdefdfe2386d7ffdfffe377ff7bffffffeffffdeed8eef1bbfdbdfef3df3bffbf73f40ee7bdf5efe01fd62fdff0d7ff3f492e9c5a15149dca8df297ffffffffffdf],
pack [0x3dfff71f7f3ffff3f3dff7ffbfefffc0ab261b2da13036cc6d6b7618b4b5dfdb7ffcdb7fff57fedf7f7ffffffe56dfffdfffffdffffffff7fffffffffffdfffffefff7fffeecb6dff31696dcdb7ffffffdffff2b6ffffbffbffffffbeff9ffffffffffffffdbfff8eebffbf6d7ffff1f1f67fb8a53d7ffffffffffff],
pack [0xdfff7feffdff7bfffdff7afdff7ffff75795b69b74adadab5bdfff566e6ffffffffab6d7faeab72aabd77fffffffab77aa56eb7ffffffffdfffffea56eb7fffffbfdeabbffffffaabffffffab6ffffffffab6fffd56b7deffff56efffef74b62fb57fbeffefffdffffffdffffffffffefeffbfffffffffffdfffffff],
pack [0xbffeffdffbdef77dfbfefffeffbfffefff6f7f7feb7b7fdefffffebdfdfffffffff96dffffe56e96572ef576eead96ef652dd6eeddadeefbeaedde52dd6eeddb77fbe577cdbd5d9575ababb96df6d7737796df56cadffffcddf2ddcdddff3ef55f2b77fffffffbffffffbfffffefffffffff7ffffffffff0bfffbffb],
pack [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 1857 136 (marked) [ pack [0x8a052f5a745c08771cbfc010a0002e6000],
pack [0x55fdffeff5024008e37fd7fee0187fe7ff],
pack [0x41840f4a7ef9b7ffffc009110018798001],
pack [0xbe42d0b401064800000036ee400000003e]]),(inflate 1857 136 (marked) [ pack [0x5fc0003002a1b788c0001fff001800003e],
pack [0x1e07f3fffd064800003ffffeffffffffff],
pack [0xfff8123ff7a7ff8000000001e0002667c0],
pack [0xc0000000008e34000000000000000]])] (inflate 1857 136 (marked) [ pack [0x39200080000000003fc001a000006001],
pack [0x1200082f9b7f71cbfc001bffe79f801],
pack [0x1800000000000000000000000018000000],
pack [0xa1c0000002f9b7f71c8000011fe6001800],
pack [0x5800771cbfd6eebffe28783e],
pack [0x12c3000000000000020000000798000],
pack [0x640000002a1b780000000000000000000],
pack [0x22d08481064808e34020004000518001],
pack [0xde64d3ff7d064808c0001ffe40018607fe],
pack [0x759edfef7d02400023403ffe40018607fe],
pack [0xeb9e0f5b7c040808e340091000018607c0]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 875 108 (pack [0x61000801011008600200040020000000000000000a4000e5400112000000000000060000080000004020000024010002000000000000000200008000000314800020006205414402804421086a2e004000040020049008421000210858dd001d0011104050202010040205051]) [pack [0xfffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffffffff],
pack [0xfffffffffffffffffffffffffff],
pack [0xffffffffffffffe303fefffffff],
pack [0xfffffffffffffffffffffffffff],
pack [0xfffffffffffffc1ffc07c7c4001],
pack [0xfffffffffffffffffffffffffff],
pack [0xfffffffffffffffcc0000004000],
pack [0xfffffffffffffffffffffbfffff],
pack [0x3e303f83c3bffe],
pack [0xfffffffffffffc1ffc07ffc4001],
pack [0x3fcfffffffbfff],
pack [0xfffffc00000fffe003f0227801f],
pack [0xfffffffffffffffffffffdfffff],
pack [0x1c0c01218401e],
pack [0x3fffff00003fc0ede3ffe0],
pack [0xffc0300010000000],
pack [0xfffffffffff003fcc3f0c03bfe1],
pack [0xffc7fffff81ffffabc71229001f],
pack [0xffc7ffff879ffffffffff9fffff],
pack [0xe03803e0780800003f881e23000],
pack [0x1e38041f87f000000007c544000],
pack [0x67821440000a0bfe0],
pack [0x7800400103fff5fbfff],
pack [0x1f8000007e0200fff8e1fc4c00],
pack [0x30039c465000055871089c39f],
pack [0x2800003040000000000000000],
pack [0x9d87e613050413d03248120ca58],
pack [0xfbdf9d6abbb20ba000700808396],
pack [0x425040c88ffd6b807020927e7],
pack [0x40012a1000293c1ec387e5f7c61],
pack [0xb704fce5a88004e03d2c976113c],
pack [0x6efbf9af577fffffff9fff63cea],
pack [0x1fc00fdf83fe0],
pack [0xffffffffffffffe003f0207c01f],
pack [0xfffffffffffffffffffffffffff],
pack [0xfffffffffff003fc3c093b8401e],
pack [0x3e3c00ec43bfe0],
pack [0xfffffffffff000003c001a04000],
pack [0xffffffff83a3bffe],
pack [0xffc030007c5c0001],
pack [0xffc1fc00705c001e],
pack [0x1cc3f0e03bfe1],
pack [0xfffffffffff003e00c000004000],
pack [0xfff803ffffefe21fc000c8a3c00],
pack [0x3f8f1740000],
pack [0xfffc07ffffff221feb0dbfffc01],
pack [0x3f80000001de0107000003fe],
pack [0x3fffff003fccc091a43ffe],
pack [0xfffffc00000003e0f00e2387fe0],
pack [0x3ff000fc3f8000],
pack [0xfffffffffffffc00000ffc04000],
pack [0xffff8000],
pack [0xfffffffffffffffffff00000000]]; compactArchive 11 875 [rows[0]?.getD 0,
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
rows[13]?.getD 0,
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
pack [0x3c0000000000000000000000000000001fffffffff80000000000000000001ffffe13fe0001fffffff800000001fffffffe0001cfffc01fffc000000000000000000001f8000000001fec0000000000000780200000ffff80002c1f9f0f03e000000],
pack [0x1f8000000000000000000000000000000000000000000000000000000000000000000000000fffc000000000000000000007ffffffe0000001fff80000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x1cff07e0e0cf861fc007c03e18ffffffffff000007bfe058e000fc00000000000001ff0007ffffe03e000001ec01000000000007ff800000000000000001320000000060002c0200400318c6140007fe0003e0001067e6000f8000000054f000f00c0e38000000000001ffc38],
pack [0x7ffffcf61e1fbffffe3fffbffdffffffffff00fffff17c1f94ffffcffff0000007fffffefff800000021e000001000ffffffe00007ffffffffff000001fffe007fffe000018000c000003fffffc000000000000000000001210000000006300f83ff80400013e060f0fc1ff0000],
pack [0x200000000000400000000000008000000080fffc080000001ff8000000000000000000fff00000000000000000000000001ffff8007fe00000ff8000000000000000001ffffa3ffe7fc0000001f8000000000000000006def00000001180fff0000300060000000000000fff7],
pack [0x40000000000000002000000000007ffc0000600003000000000000000000000007fffc0000000000000000000000000000000000000000000000000000000000003fe0001c00c5f9f1be0000003fd6000000000000035819f9c07fffffbf8b000f000cfffffffffffffffe0000c],
pack [0x3e03e3e1fffe3001c1fc007c03f80003fff0dffffaf8c3fe2ffffc32000fff0000000201fff7fff01fde1fffe1effd000200000000007fe000000000000000fc00000000207f130008013cc631800007e1c0001fffee87e0060f8010f8084e0048007031c1c00000000000003c2],
pack [0x7fc31ffffdff7ffe000180000007fffffffffffffffe000163000703fffffffff80001ff000fffefffdfffffdfefff0000001ffff800001ffe00ff8001fffe03803fe0001dfffff80580bc210841c1ffdffffffffffdbff8003ffffffff9ef002c000031fe00000000000000001],
pack [0x1fc00180301c039fffe7fffffe70000000f3f0005ffffffff0003fc000000fffffffe000008001fffe1e0003e1002ffffffe00007ff801fffff007ffe0001fdffc01fffe2000fc7ffffc3fffffe3ff8ffffffe0001fffe7fff07fe0084611fff70ff3ce01fffffffffffffffff],
pack [0x7c0300000000000000000000000000000000000070260983000000001c0182b003c1f01400000000000000000000006800000000000000800010382201500000000006925130000c8e21000000],
0,
pack [0x80080014c00000000000007f803c008b0f02407220130182001f06f84f0f03e2980fc27840c1fc1ff081883e7fc0df09fc070c11e460de1f8fe183e1782fc43a0f9e2212c0106000235a82115980139301b9b881000000066400042a0cf040800000008800024118800300],
pack [0x7930000000200e6120420000000167933e0001cf100000208014162a00086288c00000000000000000000000000000c38a001838480000000000c64114000000000000001010802080201880041c0000000028014140081c94a080400000000000000a9492a01c1c020944008a4],
pack [0x40881801c20161149c02007803c6005c0104080000001100800000000000000000000042000047170c00808e2dc000000008c000002380012e11000000000154000000000400000810023440020844000000040020300819000000211010000000e6600248400000000001c0000],
pack [0x44682dc199c8048413b7703b810000000800000b88000108080009408505704b8000200000022c0c3bc604582181400000000000000000000000000000000000240000001ff00c04190000000000000000000000010a6a2021c0000000000c800dfd00000025a1a900001a0240],
pack [0x30000048010800000000000000001628b040402c4348c0084f2b8d43c71601432e319fbbe39e188ff2095c311e0300307f8667072ed8d034fb8f31b0cfb9cc0061f378c7a08813040000c00211622b50102482a0000100002000510440681120320005000000014101c4221a001],
pack [0x2000490540001bf46eb775a5811c0c22c4023a240884021f78012ea5382f518dfd749b751142a944b2228642d80b6467e4b6901f8de0c44c040dfe25a2001908063482043f860b494d0840822bffffd7dfffffeff7e0010fffffffa84f16dd018000000020800000000000a],
pack [0x2ffffffffefebbbff429d56aab5f4dfe6bff3f9bfdffffff7fe6fbfcb5f1cf320d6b462f56fbfff164fe09ffe1fcafa6d15d32edfdb47beb933aafaaa3577ffdd6aef5aa3ffff07ffffffffffffffe3dfffffd16f7fffd1ffffb8cbffeefffbdffb53ffffffdf7f77fbeff7fdff],
pack [0x5ffffffffffff7ffefdfbbdddefabae5d7ffff75cffbfffffde1fffe5bfabfddfad6fedf2df8efffffffe7dffffd7f5dbebbe95bfb6fa7ff7ef75bd77ecaffffafd5eb5fdffffffffefffffffffffeeb4a8bbf6feef64b7ffff7bffffdffff73ff7affffffffefefff7ffefffff],
rows[35]?.getD 0,
rows[36]?.getD 0,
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
rows[39]?.getD 0,
rows[40]?.getD 0,
0,
0,
0,
rows[41]?.getD 0,
rows[42]?.getD 0,
0,
0,
0,
rows[43]?.getD 0,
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
rows[47]?.getD 0,
0,
0,
0,
rows[48]?.getD 0,
rows[49]?.getD 0,
0,
0,
0,
pack [0x7ffffff7fffffffffffdffffffff0000000000000007ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff03bfdffbfffffd5d1ff3fc003e01ff3f807fffffff0f78fffffeffffffffffffffffffffffffff],
pack [0xfffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc00000000000000000c0000000000c07e00000000008000000000000000000000000000000000],
0,
0,
0,
pack [0x7dfe92951290af7dfd39777bbbd1ffe3ffeefcffc7effb9d7fbfc7ffff8ff8ff07ffc1fdffcff81810311ff0311bfbfff3ff1fff87fc7f1fc1feff7fe1ffe0ffffbfdffe71428fe3cdf9a3ffffd511e7d9be3f1dfdeff707b7bffbfbbc17feffebfffffffffbffdffffffffabef],
pack [0x848c90d4000000200000006001c00000000380000008000380000700700f8003e02003007c7efcce00f8ec004000c00e000780380e03e0100801e001f000040200182bd300402005c00002a2e1800018002021008180000040440680100140000000000000000000000000],
0,
0,
0,
pack [0x7fdfdff7ffdfffffdfbffffffffefffffffffeffffffffdfff3ffbfdffffbffff8003ffffffffffffffffffffffffffffdffe0007ffffffffffffffffffffffdffffffff99ffc0f1e9fc3fffffd5910e20a1c0d8181408d0000c440443680100040000000000000000000000000],
pack [0x200848c90d4000200000000000001c000000003800000000003c0200704700f8003e02003007c7efcce00f8ec004000e00e000780380e03e0100801e001f0200402001c2bd3f060601dc00002a2ef1015e0306061aef0000023c0884000100040000000000000000000000000],
pack [0x7fffd7bf36d2bfffffbffffffffeffe3fffffeffc7ffffdfff3fc7ffff8ff8ff07ffc1fdffcff83810331ff0713ffbfff3ff1fff87fc7f1fc1feff7fe1ffe0ffffbfdffe5b42fff7effde3ffffffbffffdffc3de1e0ff7d0000e781ccf684e00080000000000000000000000000],
pack [0x7fffdfffffdfffffffbffffffffefffffffffeffffffffdfff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffff7effdffffffffbffffdffc3de1e1fffd0000e7c1ccf684f000c0000000000000000000000000],
pack [0x7fdfd7b736d2bfffdfbffffffffeffe3fffffeffc7f9ffdffc3fc3fdff8fb8ff000001fdffcff83810331ff0713ffbfff1ff000007fc7f1fc1feff7fe1ffe0fdffbfdffe1942c031e87c23ffffd59106202040d8180000d0000c400003400000000000000000000000000000000],
pack [0x7ffff7bf36f2bfffffffffffffffffe3ffffffffc7ffffffffffc7ffff8ff8ff07ffc1fdffcff83810331ff0713ffbfff3ff1fff87fc7f1fc1feff7fe1ffe0ffffbfdffe7f42ffffffffe3ffffffffffffffffffffeff7fffffffffffffffefffbfffffffffffffffffffffffff],
pack [0x7ffc00000000000000000000000000000001fff80000000000000000000000000000000000000000000000000000000de00000000111800000187f00817ce0f88ffff0ff9c0000000000000000],
pack [0x7ffff7bf36f2bfffffffffffffffffe3ffffffffc7ffffffffffc7ffff8ff8ff000001fdffcff83810331ff0713ffbfff3ff000007fc7f1fc1feff7fe1ffe0ffffbfdffe7f42ffffffffe3ffffffffff21ffffffffeee7fffffe780ff7e830f0730000f0063ffffffffffffffff],
pack [0x7ffff7bf36f2bfffffffffffffffffe3ffffffffc7ffffffffffc7ffff8ff8ff07ffc1fdffcff83810331ff0713ffbfff3ff1fff87fc7f1fc1feff7fe1ffe0ffffbfdffe7f42ffffffffe3fffffffffffffffffffffffffffffffffffffffefffbfffffffffffffffffffffffff],
pack [0x7fdff7b736f2bfffdfffffffffffffe3ffffffffc7f9fffffcffc3fdff8fb8ff000001fdffcff83810331ff0713ffbfff1ff000007fc7f1fc1feff7fe1ffe0fdffbfdffe3d42c039f87e23ffffd5d106202040d8180000d2021c4000034030f0730000f006327a9bbbefdde034b],
pack [0x7ffffff000fff8000000001ff801fffffffffffffdfefff7ffefffc1ffffde03fcfffdfffffffffffffffffffffffffffe007fffffffa1ff00000000000000000000000000000000000606300000000780ff80ffff3fffc3ff9ffffffff03c0],
pack [0x2000002000000040000000010000000001000000002000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000008100200000000400002003c21e1e0002ffff183e33097b0fff3fffffffffffffffffffffffff],
0,
0,
pack [0x7dfe929d1290af7dfd3b777bbbceffe3ffeefcffc7effb9dff7fc7ffff8ff8ff07ffc1fdffcff81810311ff0311bfbfff3ff1fff87fc7f1fc1feff7fe1ffe0ffffbfdffe5342bfe7cff9e3ffffff3e18d981c302021fff00484004144c684e00080000000004002000000005410],
pack [0x7dfe9adddb9def7dfd3b777bbbc6ffffffeefcffffeffb9dff3fffffffffffffffffffffffffffdffffdffffbfdbffffffffffffffffffffffffffffffffffffffffffffd3ffbfe7cff9ffffffff3e18d9818302021fff00000004144c684f000c0000000000000000000000000],
pack [0x7dfe9adddb9def7dfd3b777bbbc6ffffffeefcffffeffb9dff3fffffffffffffffffffffffffffdffffdffffbfdbffffffffffffffffffffffffffffffffffffffffffffd3ffbfe7cff9ffffffff3e18d9818302021fff00000004144c684f000c0000000000000000000000000],
pack [0x7dfe9adddb9def7dfd3b777bbbc6ffffffeefcffffeffb9dff3fffffffffffffffffffffffffffdffffdffffbfdbffffffffffffffffffffffffffffffffffffffffffffd3ffbfe7cff9ffffffff3e18d9818302021fff00000004144c684f000c0000000000000000000000000],
pack [0x7dfe9adddb9def7dfd3b777bbbc6ffffffeefcffffeffb9dff3fffffffffffffffffffffffffffdffffdffffbfdbffffffffffffffffffffffffffffffffffffffffffffd3ffbfe7cff9ffffffff3e18d9818302021fff00000004144c684f000c0000000000000000000000000],
pack [0x20165222462108202c4888444390000001103000010046200c00000000000000000000000000020000200004024000000000000000000000000000000000000000000002c004018300600000000c1e7267e7cfdfde000fffffffbebb397b0fff3fffffffffffffffffffffffff],
rows[50]?.getD 0,
rows[51]?.getD 0,
rows[52]?.getD 0,
rows[53]?.getD 0,
rows[54]?.getD 0,
rows[55]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 0 43) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x180000c001cc02403610c00006000cc0201b4219b50ed430330411104041d8431b0860601a646e29a11a24941dc5379dd8430c66797c6f44d47b1a3a3a3e26a3e5f1bc147b086944706dce8e8ed1cc21d676752c38b4763c89385e20143c24a9582342d0b4723230d1d1d31126442321c8723881513c40a89ccfd39703293c4700c0438c0c47949c671b33c23d10792a0981b89d94e2191a2d949c6ce781b89d94e2191a2d828ce01949c47c4a8c30f4112a32cce03010f8951861c4700e886172938289e12a9527c4a8c30e11e2546187d49231272e0184632a4e549c47b71da54cd9574d1ae55952e23d38de76dcedbdb8ed2a66f9ace23d38be581851e147,0x3da6eada678d1c6455ccdd695b4cf18d12a293e3455b293da6eae66d2b9964eaa4be3455b293c8462c8e03234ca4891056671a5719c4a949e846a1a34d5225312b092e12bcd543712c95b4cf1a0c8c82b76b3e313731593dacf6acf8ce255b293b4cf9b27cd61e258f6acf6b3e338956ca4ed33e6c9f35878963ab913b4cf19c4a949dc451dc53714dc451dc53714e13714dc53ae91547b54eb52a8e27b42042187202e480b4eca0c5ccf11c47a72f08c47a737b8ed13363384623d397b8ac111633dca9dca9eb68aa6ae8f75318e61ee54f1901531307c6889262c4ba91190080202210a55215522600439011041e24e2113968210f5440e41d8439804806c2,0x6631dea261f66ab8eec35dcb62dcbb8db1769b621d604836cca1183ce53a5445e38df6b1b6d496db12d2ec621183b40c81599627554a52f18de6288a88bb67d592d9fb936c43ac09066288a88bb188460ed032054c51151179a9d2a22e147b6516db3e562d9fb46de5658f870d3b8ba72a33690486e228f6d96c87170c848869a2a14ee228f4d150a6c87170c848869a2a14ee228f4d150a6d0081b88a3dc5d3b219b6cbbac9b64488220e3092364488220f39a233730d6515313ce9c553a28442e0d8e799989ba2c455171d5488cc2931d5488ed59f18e37315e31a255b2a4f52230944380c8d3554b1311056d33c638c8aed59ed59f19255b127699e324a89,0xe748490065200ac0206c156000805891348a2489139205102c51222486808da4121b216d0b62d85b0081c6884102068365b2dc96d2de96cb62de5163c51a22ec2d96d2dc96cd12ca4ee4b610da5b88a3b88a3c489b1529c8e54762d8b610d96c2d82d82d8040d85b0b690486c02068389131289c903cebad0c14283076e2eb43050a0c1db488486d69c8a149c2f691090d725b8b691090d4e5336e25a93b92dc451eb5a28a68ec5ba2db168d96cb65b16c2d85b441206d17144889b2d8b65b16c5b0b690486c2d9082206c0206c8b68b891311213698744dca21925db328460f38b13aaaa94bc71beec9b7a89874e2f2236d4daa5094f94f4e2eadba4ef5130f,0x9694af5a52bb0b8e27224aa529527b88a3b0081b0bad391429385f527874c870e618aa28218ee228f1c4e44954a52a4fa93d30da4424351b22cc0313154280831da4121b528b032857b6652aa97516b5857716c5b92fbf53b6e25a93b2dc5a0dc451dd47115513596c5b4b6e25a93ba96f4b65b16c5b4b745151de5163c489b1529dac3a5b2e30046c0b648044038c011b16c2d8040d8040c8323910e9c729caae1526c2d96d2da5b92db896a4f4e394e5570a9362d843696d2de5163b88a3c489c51a22f14688bc489b2d80101c6008d95615616c15621102105ce909200ca4016244c288565b0b65b05b05b05b0081c489c9030d8040d8040f391222064882,0x293a36e25a93b2ed2ef32eedca9bd667e9c729caae15275aa56d2e3250aa8c128fd49f12269dc451c36734da6d65ce7de65de546c7dc451dc451db2f192855460947e244d628d2345c147c51a22fb1ecb62e9c729caae1526c21b16cb616c16d10481b0b616d2090d8040e244e244e2891138a2444c08d8b62d96c2f3e433690486c2d1ba2c1a8bc61365b2d85b0b616c5b16c5b08620c236904871a132d295e31094295c71391255294a93db896a4ed2090eb20c475a72285270bea4f474c870f70aa8cb0bb88a3c71391255294a93ea4f4d346c321c8eb4e450a4e17a752790e1a48591b482437458351747d1f38ac4c752a222c7ad391429385e990e1d70d,0x4e96d8bbcb696c4709d95364cf76cb37accfada8aa2a6a2fb94e96d8bcb62ee4b696d2eed966f599f62d8b696e451dc451dec59eda3ddb2cdeb33ed2dd1435177450d45ba61a97ada8aa2a6a2fb94e96d8bbd8b3dcbadcadc5dd1435177450d45d95364cf76cb37accfada8aa2a6a2fb94e96d8bb2a6c99eed966f599e4116482869208bdca74b6c5e5b177450d45ba61a97ada8aa2a6a2fb94e96d8b945ca154945d8b4d169a2ddb2cdeb33ef62cf79772eb62b00e883b8bb2d96c5b4b696d2dc451e78913051d85b0b745835176171a2888a0513b8d144450289dba2c1a8b9a64a144c31ee8b06a2ec2ecb6975aa56e4b7114762da5d6a95bca2c77114741f,0x99f7951b1fdd1528b54b6544bba2c1a8bef2aa5d4b6b15e5ac5768bba2c1a8bba2c1a8bef2aa5d4b6b15d843690487b85546585d85b220886d2090e60c4a8a0831dc2ec9442c88eca90b24f320c6c554a824c76dca9765fbc9766b29664f6b12d2f9906362aa541263b0b644110da4121cc1895141063b05590881101591204416601898aa140418ed9950cc3b692acc6508c1ad22121b300c4c550a020c7b4d53db2b6c577996db565b01bcb62d8b71764717616c2d85b0103711477450d45db47b4b696e2eca9b267b0b617726ee4d96310a185ddb2cdeb33dd143516e986a5ca2ed14154563452ae97dca9752db15d95364cf76cb37accfada8aa2a6a2fb9,0x58b61761734c94289863dd160d45f79552ea5b58aed41090ede546c7dd160d45d8b6a084876f2a363ee8b06a2ee8b06a2fbcaa9752dac5761730a826010c7711479f30c551410c774583517de554ba96d62bb482430f30c551410c7690486b422b68b98d41376e54deb33f9facef79552ea5b58aed2090dcc315450431dc451d6e8b06a2fbcaa9752dac5796b15dd160d45d1f10def2aa5d4b6b15d6d2090d6d8b98c6826c9764b9a64a144c31eedca9bd667f79552ea5b58aec5b504243b7951b1f7458351776e54deb33f1b8aab8a6acb55526a676a084876f2a363ee8b06a2ec5bccbbb72a6f5],
pack [0xdd2ab1f5abfb3a6d7d56e9558fad5fb336be1b71edbfb6fafeeaaea96eb4f55bbeab776b5feefaadc4dbb7c74f14bd56f55b6ef7fdb7bb77e7dffddddddbbf3ef6deef7bdeab6d6dfdffb66667eeff5cf5fdfcedbbbbbdeddb7efcc2b77aaeff7cf75ad6b7777776d5d5dbbbeeed776bdaf773097df984befebbb7fbbf96d6339df5b5defebadffedfd6eee57b35b24c7fdf824826015753b4dfff5bbddf824826015753b4e96773bdffe7757bbffbead76ff7eff57d7deaf77ff7e779dddafbfbffebefd57bffbf57bbffbf3babddffdf6ef37fafff3bcef799a7334e338208344a9d37c54e74df5675df5f775dbebb7c1241a355d56bf5df5f6f7dfeef7bbd,0x3f36e6f36f38496d35fadf7cde6de7045ba1b7ce77721b7f36e6fd6f9bf4d24af39ce77721b7d39d1a64a54b5d287cb4b7d25f367096e8dbf39cfacb5e61f2645bdce7b9b66335644a79e6de74952da5afdb7ce5b664dd7f6dfcedf384b7721b7e6decfaf662dc893fcedfdb7ce12ddc86df9b7b3ebd98b7224fa92d5e6de7096e8dbf4655f55bd56f4655f55bd56fdfd56f55b1a19117ed6e6d222f37ed76c6d976d6f5b5b24132b6ebbaeebbebdba6ebbebdd82418aaf6fd375df5ed82418aaf6ff5adf5adc6203a4042e04148e29fad6e7345d246579c98fa488ef926758da46ab6b2e7248920ccacd7b4594d5eacf25d7251779e48eaeebf55bf674dafaa,0x3deef5d7defddddb7bbeef6fdbf6feafedfddfdb79daebbcbad5b75f8c92debcf5777d25f38553f2aace79d55b75eeaebb5f4d525359ce7b777cb55bd79955852a557eabfb6f3b5d77cb55bd79e7556dd7babaed796ab7af3f6496f5e7bbd9d153caad14a557ed7f7fefffffbffeafad6ab7cfaef7bf7ff79df9d77779a7abef3bb57fab7bf79ddabf9d77779a7abef3bb57fab7bf79ddabf875ddefdfff57d6badbbcefe8a5fd2354a9a7ed6bfd2354a9a76c8ab7d69bd6956d5fa09c4926deb67ab6bdf532fe91aa54d3b4c5adfaf5fb4c5adf9dbe724b664dce08b77206df24ce831292952d72480664b4b79b79c92da6f9dbf9dbe313552167cdbc626a8b,0xbd6d69e8f5b66bb72ef95dd4e9ad5addfcaea7a9dbdbdd5eed55bb3c9dbabf3ebbde35f8afdbf57e75dd8c2b6b2af7ffd7ebf7dfbbf7dfafdbf7fbffd75bbbfbbf5fbbf7dfadfbefffbefddff77efdffefdffd6eff5defefff7fdbf6fddff5f9bf3bf3bf6e5df37e6fdde5efb72efffaddfd7efedefbab182b9aa4aea79bc60ae6a92ba9ea74d6aacb7cd5ab7b7d4e9ad5cd7e6fd4e9ad57bebfdbd376de6bf3aeece13b5b4f7b7e3bf0dfff5fafd7edf9bf37ef797df9df556ecfebf6fd7edfb7e6fdde5ef9bf5cf2bdfb72ef8efcefaddfd5b9fdef2fbc937aff6f2eb56dd7e26a929a6739eaeef8a5fd75f7bdbf64ce55ab8e9da7ba7bdbf63b7ebfaebef7,0xad5adeb56b7eaf3aadf524e3e6cd3e75dde75ddeaf596f9ab56f6eedbffbef7bedf572cb5f579d776755bea49c7cd9a776defbf53a6b54cb56db7ea6ae4c8d6eaf3ebbdedaefa76ed76f7fecb5b93456edbcdfb7e6bd6aeb7dbd376debf37fff3aeef3ade8cecd75fb7eefdff7fffebdfbefd7edfb7eefd77bdff7fbffd6eff5deff7797bebce9d5f9afd4f4d6db3a757edfabf3aeef3aeeeffbff9ee4924c933bdfffbbf5fbbf77efbf7fdffff24926499defffdbf77fddfbbf7fbffefdffd6efd75bbbf5d6eefd6efebf1ab9d9d3abf5dc5dcdf95dd31da69d57adad3d1eb6cd6b77daaedd7eefd7e77e77e77edcbbd6efedef6f3aeef3aeedef9b3b4f7cea,0xb6dffdbd376debfbbfaebf9f7757bddde4924c933bdffeb5d6fbbce69d3b5db4fbffff5bbfff3aeedeaf677d5faf7bdf5d7f5bafbdf3aeef7efff6be734e9daeda7deb77f2ba9ea76db7fd75bbbffffafdbe4924c933bdfffbbfedfafcdf9dfbde5f7e6fcdfbbcbdf6e5deb77eb77eaadd9faab767d58f2fcbf5fabd6aeb7cfaef7abffebbebefbbddfd7ebf77eefddfb7edfb7eefebfdbfcfaef6f15f5ab5bceaa339499d56fa9271f3669f6f4ddb79f5ded655ab6b2df356adedddb7ffbef7bededcaadede75dd9d56fa9271f3669ddb7bda7aefbde6d65be6ad5bdbdeedbdef7b4f5cde7d77bd77d7df7dff7f6ffabab972b5fab596f9ab56f6f7def7acab,0x24b7cf9eafddfad7bdf4ca73a7cf76af7bbb398e396b63e7ef24b7cf9ef3e79afd5fbbf9eed5ef777dbf6fd5f9aeef7efff56f7fffff3ddabdeeefbbf5dd7df7d775f7de92be77398e396b63e7ef24b7cf9eadeff6f39abf57f5dd7df7d775f7df4ca73a7cf76af7bbb398e396b63e7ef24b7cf9e994e74f9eed5ef7771aad1a4ea58d57f7925be7cf79f3d775f7de92be77398e396b63e7ef24b7cf9a7693a72a76f6f79def3bf3ddabdeeefab7bfd5fdbce6afaedaf5eafebf5fb7eefddfbbf7effffaddf6dff57eafd77d7df7d5e30a6d5254e9318536a92a749ebbebefbb6ded65dbeafaefafbefabfafd5eb5d6f9afcebbbdbf57ad75be7d77bcebbbffd,0x777d6ebef7b5df34d65aa67cdebbebefbdbfed6e5aadf6d2b7dbdafebbebefbebbebefbdbfed6e5aadf6f77fcfaef76f6e556f6f57e3b5cf79f5deedeaacb2d7aaf2bbbade9bb6bacfa6bab6dfa9ab93235babdab74edb5e35ddd6f4ddb5d4e9ad5b6fd4d5c991add5eafc76b9ef3ebbddbd55965af55e57775bd376d759f4d756dbf53572646b757b56e9db6bc6bbbade9bb6ba9d35ab6dfa9ab93235babefddfb7eaa7dbd75ef39d5f67eafcbf2fd5fcd777d5fabf57e6bbbdfbffd775f7dffffe2fc5fabfa6539d3eafd5ec95d92bac5cad2f6f3ddabdeeef5dd7df7a4af9dd3b5727272dbdc9f771bb7b5b96a9f6f4ca73a7cf76af7bbb398e396b63e7ef,0x76fd5fd5f6dbdacbb7d5f5df5f7dedff6b72d56fb783aace4f5bafbdf5df5f7df6fc1d56727add7defaefafbefaefafbef6ffb5b96ab7dbd5f6f2b5e9afabcebbb6f6fab965afabd77d7df7b7fdadcb55bede7d77bbf6fab965afabcfaef6e76afdafb795afcfbbabdeeef77db6edff6b72d56fb79f5defdbeae596beaf3aeef7aefafbef6ffb5b96ab7db4adf6f5df5f7df7fb6ddbfed6e5aadf6f79f5def7b6fb7aab5fa5fd2fb6ded65dbeaf9f7757bdddedff6b72d56fb7b7e0eab393d6ebef7d77d7df7cfbbabdeeef77fd9ed532a65cf9d9d3c1d56727add7defaefafbefb7ebafe7ddd5ef],
pack [0xae26156712826c98d18d7130ab3894264c69912d0094025250410403140c4635c8c6b138cebda31ab44c0908c463518d4635d4245990898188c94c4c4c4c0c4666422430c8c6baccd92482020262460478dcdc6418989c668e919735d8ef3debe9adc6719cdededd737375377b47ade779dededfb36f6fd9b48906b12510448933430c8494889cb4cd96264cd06b1fb34292efb6d9b5a0a4c29cb6588c92efb6d9b5a0a4c2cd112669cb4cde666496bd9d9e2999b990d3bcccc92d4cd3368f265396cf9b79e7936de666496a76f33324b5f4df91d24a669da100020004016db6c29109130402244842244c55124cb4996b6fb615896071a44c55264928c3230c,0x6824a24225c68856138095284844bc56537596b8666f996824a2404909004042208b8666f996ae688844498a5af6285932021213c494dccb4e68c08a59d8a1b999082210946111204830844b89260ac896012b0925b8492804a084ae24a66f996844a892546254091a084a012b89299be65a112a249518950246e5030844bc494dccb454b3463518d454b3463518d52518d4635c332b8d00d506571a6a8ce252935e32678c9db6c508489224898a49224898a44efb62c4a6691244c524efb62c4a66861a861ab0b32cb771b5c90ab25430d5859965bb8d71dedcbfedd6f9a356cab32b3ccedf77db771766d992b63665b6d5db6ce33b7644bc7463504d931a31,0x90044105045009125208444110441884883189112e10b090200481080490cc0c651131209a240a420242210048108c2a89140412131846331120a019818d8926016258812225c216120a0198188401204230aa2441403303102486606230cd190a6c499816258c24492b1ac9975881c04c01020a122a59ba28208513a2c985304cc0862a59b826604208513a2c985304cc0862a59b8266042621448a966c40e02400d1418c809111019862862091110198638c9a19104100330308248cc90e340e33b18cc730488880cc31c4cd8641a01c4cd864109584425b84b8aca66fb65adf3455a31126296df6dbb85932112e110ac2410941095c5a66fb2d08978b4dd9,0xd01492429851262a59a30312436335625255485261652ba95baac5cbd010240828485026811044082144e35182b422450080458230458201104492c6aaac4ca104023045821653565a2c10894608a9668a966ab12aae3371498d1044108940230450450454b34608c1124b1a2a59a4556256912b29589dc6512095421a007194482550868921b19c0411042408112436330408011243633808010082104820410a271a4c15912008404c031402010080230460829292a202eab1728040100802008c1124b1a3042b2552a2a59a30110156256ac6505252576c10040408012042802090986118ca2260809041411a043f34960b5722c99c89a043596f1a082822,0xc0400301000881a140400410800408214482144881808220848102208c996119408040820402085134280800821000811046594490d8ce25cd82a8080818281804082848c6220ee1ce0cc961842071501c10822082061080100821048040091410a2409042a224c02208c104a69968d822c100882208c11992e34492c6ab12aae334492c68068481208109208a09a120488220410a2410a2545c52225b7db36dc0820a10402304608b04129a65adbed9b6e04105104225182304492c68a966ab12aaac4caaab132ab128042c2a4d090240310318230314a60da33a029248530a24d58965f1b00841008a08a08a08a966ab12b295d410a2410a2602244c189119,0x504c5008210480630626060412168c4cdb7db36dc0820b010023070b264c1ad919ccb6ac4bac10a268128910591308cc4c0c490d8cc10a2454b346078593260d6c8cd5894955214986d8daaac4c9e3601105b7db36dc0820a112882011822820a4a4a8c118224963454b3558955895d562e57558b97374010040220610801020a12206288883619d08900804208410822088220844b516c5020a13410980800680821008d0a020020840020402084120414260112130104410902044118996119404102202082144d0a020020840020441196c89658462602088212040ca208c232d912c481050911106c33cd7360aa0202060a06018082208481032c232c080,0x243141888118204508c042208302122d1899c2924865a4620d24314188506208110230604245a31331044110208a2454b3454b364e6c0848b462663044446c331111b0c8923633c2924865a4620d24314188a966c41c284440c4446c331111b0cc042208302122d1899c2924865a4620d24314188084410604245a3132ac48ac93205625069218a0c428311111b0c8923633c2924865a4620d2431418c8824c90488441a28304040848b462662a59b1031070a1122425088180402208c118230454b3655625b6344088111106c331038d430116820dc6a1808b4106888836198008041008022220d86620201103010020810428910440c040081050904289228,0x13312436330665451818a88d088883619824a10818a0304280c11818888361988883619824a10818a0304225020a1202081101044084c15120414240903020814046062108360c62220d8660aa0202060a060119921dc73890310841b06312436330550101030503008810982a24082848120604102808c0c42106c18c4441b0cc15404040c140c0233243b8e712062108360c62486c660aa0202060a06010d8c10660a0c1130345a4294488100401103045131022044082289152cd1111b0cc9cd80100220602110418811020804100c0842141040848b462644446c32248d8ce440149490c085204421068420628304042208302122d1899c2924865a4620d,0x4411011010010082010044441b0cc1250840c5018261024234490d8cc4441b0cc413081211a2486c662220d8662220d86609284206280c11020a02021020104289020402041020111106c3304942103140608105099204020410201020a128620910105010102090b4626712c95c1250840c5018204142481008104080410a24e2220d86609284206280c10a03044441b0cf3592b824a10818a0304e041424e00100002020010008008041008020412168c4cc1250840c50182209840908d124363311106c3302090b46266412808042086103040c13081211a2486c662220d866008981810485a3],
pack [0x8596a40cca18026100042cb520666181309a08f0044011118befbf0abe3400108002ca628202000b32f36fe3400100040010423106e75e67e298b2b2b2f33f141b9d64e280020421024ebdbda5965f34e1213175656531711ec67b66e0c12040841314c52101010484841080388c11044101cd2c88e69644465c00d112dac650864e28444658244210999421c00ddfb2c88fdfffdf6fdff7b8244267288fdfffdf6fdff7b82cea1082442181d9a69360ae15e66201928303b34d242108711d19048804460984c9181d9a69200c0ecd3499824ea3db21080213f7a7ef4edffffe7fde8ca1abda32c29a32820ea3244648ffdff3eee799c232820d4088c38b0e2,0x8848194411e6f61bcaa100b72882387ba05e48b0880de48848195082e547bdb15e6b0880de48bd71f7bb7ef423dfd76fcb1d85cb876817245d710f7423bf5ddfe5979b2e589eceb9b78e8823cdfbc37e5a008b8e41df28880221022c3b480de488823111189d2736c21022008b0ed2037922208c44462749cdb092f8e8823876817244280840010004280840010004b90004001e1c0ce100058019c2020319ad60818d40635fffe7ef46519465043519465043afdff3772108ca32821afdff37721080008000b8ddc03bbc3fb6b52d240005c6ee01dde1616300337017ddc6fb77ddcdc700fbbeffbbd9b8eee0db85922d221dbf18c39fb3230400143004c200,0xef7b46e0f340f6e18de7b40100401040802001008f0c1e51dfe27cea336c23e342cea0d81c3b8c45f139a2fe27ce831166b03bed8ca739a0ceb15f847c6eee3bf1bb90702011e183cb15f847c68bf89f3a0c459ae2bf08f8d41b611f1b0e2e0e8c7770ef1bb902043640c1a3440840f1b7191dc1ca14041c302360c9c37e463c7778e214041e3bbc72360c9c37e463c7778e214041e3bbc726d8328501042078df8ce181037810eef8471b09d110eef8471a0365010fbeff08f8ea1b6336c14be1a04c7280cc08777c238d0332406258903324042045c7b41df2b0f7480df922fbb8fefdedfbd08fbffddf6fca208f1ec37942044204586480dc9110470c8164,0xe1fb7fb127ecd2140420810db0189fbb9ffbfeffbd9e91748edf7672e1ec44770728e82641004208d832f37ef0df9ba9008042020042020100436030fdf7772204020042023ba039221011044008501085010fddcdf39c5c76e10040110440200420420428084008010d80c214043a9fbb99ecccf49657e6fefc5bf9de3079bfbf16fe7786d80c4f1fefe2dfe7b0db01891a08c10db0189e37191f64eda8d046c1979bf786fca208f04d82c4020100882004008d60692183b7dd9c8044100882208010d80c200475c0e92140421c10c1fbb99f7391ac0d27fe6fdbf477f89f3a0ddf6c659ce6859d437811b83cd7f3bbb8ebc479fb7e57e57f3be489c237079b,0xf1bc67c6f19841c3ffbe7b7f7dfbd8d8328d832841e3fdfc5bfcf7db5a345cb4513fbc75f3fa360cb87ff7cf6fefbf7bedad14436c06259320a147f7f78757c7f477072839ddc01c2283361e7bde0aafc3d102008d079b7191f64eda80460ea46c19476fb11d9a402008011b40648860210100802008010ee038436030fddcdf39c4360308070f6223411fd93db5c3d888021046c1946c197a971df97feffbfef30db2204020040084046d01923ff7fdff7986d90044110020043603085010fddcfdf7773f7dddcfddc80477072e1ec44010810020810f7bc0789c3f6ff624fd9a7eee509c1008810084084084085010fddccf49046c1946c1978dfbf7836fc4,0xedab11f64eda80200219023bed8873327feffbfef30db3c6e320078dfbf7836fc4b243f772046c1970fdfeee22fce724320436c06246c19428084103c6fdfbc1b7e27eee7feffbfef76e0fdf777298201007feffbfef30db2208802010021023581a48010021b018428087eee7eee76fbb39dbeece485c41104021079b7191dc1ca1058877701c4e101008044088110200802008823ea7711dc1cb8681e378cf0f4ceef6e1ffdf3dbfbefdec7d93b6a3b83978e85cbc7fbf8b7f9efb6b6345cb4519ef15f9e8d832e1ffdf3dbfbefdefb6b477e5d172d978ff7f16ff3da3db5b968efcbb28ee0e50eee038920c82851fdfde1d5f1fde3fdfc5bfcf68b968f144,0xdb0abc68410023a0e647b19e791ded10e665e37df616df1a80db0abc6caf1a3410820023bda21ccc900401082341942808428082490477b44399920043ba03890ee80e286d0189e37df616df1a80db0abc685010401e34642043ba03890ee80e247b19e791ded10e665e37df616df1a80db0abc68f633cf23bda21cccbf771f7fdd8fbb9406d855e36578d0ee80e286d0189e37df616df1a80db0abc6fef3f7ec7ef401c303c70477b4439992140410810078d1919610e8408040200801002004280851fbb9db84208410eee0389083cdfdf8dbf9efe6fefc6dfcf7877701c4c7f7e3afe7f61ddc071210601083c6e323411b06500420f1b8c8ee0e51b065d4f,0xcc90db018943b8fbef855fe3e877701c4a1b1ef7855f8f657e3d040877701c4877701c4a1b1ef7855f8f44111dc1ca8cf78afcf4208f783ca3b839513fdf1d7cff41021ef701e321ddc0712851fdfde1d5f1fd066d8030886810f7b80f190db0189428fefef0eaf8fe8411ef079477072a27fbe3af9fe82043dee03c643bb80e250a3fbfbc3abe3fa0cdb006110d021ef701e321b60312851fdfde1d5f1fd0003940115e3d0c83867a3188841104410811a0c9082104208d0650a0210ee80e249208c11821023d8cf3c84108316262c4f1fb16fcf477b44399943ba038a1b40627f79efefec2f7bfbbbfd407bde1578f47b19e791ded10e665e37df616df1a80,0x4010830838fefc75fcfec3bb80e250d8f7bc2afc7a6ef139bc36c06243bb80e240137789cde1b603121ddc07121ddc071286c7bde157e3d08281c5f32f9fd1b065d689fde3af9fd0eee03894363def0abf1e8ee0e54689fde3af9fd1dc1cb09d110c140e2f91df6c439992c9b4950d8f7bc2afc7a3b8394a27f78ebe7f46c194a1ddc071286c7bde157e3d95f8f43bb80e2483692a1b1ef7855f8f4a3b8394a3c145fc5f23831c1c7f7e3afe7f63bed88733250d8f7bc2afc7a009bbc4e6f0db01890eee03891df6c43999286d3f7fbdc79afcf3f3d37789cde1b603121ddc07122086408efb621c]]; let ends := pivots (width 18239) 15 baseCode; let startsPilot := (width 18239) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 18239 startsPilot (fun x => ([ pack [0x7ffffffffffffffffffffefd7fffffffffffffffffffffffffffeffff7ffadff3e7fcffbfffffffffbf9fc3121ffaffff768efdbb4fd9f67cff2ffffaf7fe614dd53f4febffffffffffffffffffdf400202824016173fffbfbdefc7dd86adbcdddffffdffbf6fd68b45d2f6fd7b],
pack [0x79b8742e5f057e71b42a2ffff7e7ffdfbe23c7effa360ce7e3ddeeebfffd3dff3effcffefff73bf3ffc7ffffff63ffefd7ffefdfb7fdff7fceffdfe7eff7f7fffffdffbee6fd3fce1781fded6efe7c0020282c016172401bfbd183e33057acffb3ffffffffffffebb7fffbafe7c],
pack [0x7ffff7fe7ffff2f9e7ffffdffefa27fc3ef3476fdbf8cc7fafe7cffedf92399f3ef3c2ff63da3bf3fbfffef7e77d5a63f30f671fb6b8d13dc0be97b1e7f3e0fdcfff5fee3596d7fcddfffde73fd6840020282c0161724019fbd181fccfefb33bfae7ffd1c7c67d68926c77e5c7f],
pack [0x6cf8bd1a0fa819edffdd562ab1d986cc1ffff34efffffff7f2be9158d779d773ef7cd07b1fdd74f8dbe13cede9e54be75f7efd7b7d5f97ecf4d79beeb99f7eb67bfffe6e86c3a11284e275ffb89fffffffff7febebfffe2021e7ea33051d4d45718756ffdfd83a30dd3a20b343],
pack [0x375783d031fe80a943fdf503a8183fa0bef3470803f8ccffafe78f964a1231003ef3c3ad739e38e0f3fd7e51821d500a67672696b6dc583ec0ec84b4cfb1c0a802575fee39ffc5f3efffcabffd579bfffffffbffdfdffffa2b5fff1eefeffbbfef199c6ffbfbffcbbddfae2f75f],
pack [0x1981801ca014d379c0000680347c003410fbff744373f6650182061b5ad88fb00080c508c25c51f2c4081aa3dc2abd580988848012126410f136a4b004e1757fda82010ee6c3a1d384e0820047efffffffff3fe9e8e401bfbd181022057b477f2ffb3bfffc9b5c12fb07eeff37],
pack [0x49b87c2fcf057f77bc020afc57e7fbd74d0fbfd3bc373f66d0d862e938ed94bc00ce4c541c61c55fadc6a3eeffe0ffdfc0fb88da81252f5b4f77ee4f604e33f7beacaf385b03ede3e7b09f7086f71a0000000c002030001bd1d002e33792a00b80fe4f3e3c3d82a20e33d1e0834],
pack [0x7fffefffb6fabfffeddf93dc9efc443bf3dc389835c9f3981c37cffef7dbadff2e7fc3abfffaeebc563b4d1d78bfa7f593980b4905e0360101b37b7b815f55ffa2d7dbca57fbc02ed231729ad53f7a00202828014152401bfa8183e1105620e9b11815cff9fbdf4bbbaeddeef28],
pack [0x5e03ffe7b4fe37465bfffeb7f5b9bac59400c065ca01f3181cd9a41b4a063000029480d0ad85fe8c1219f7dfde8d501826f7cdd7835def5ecccd59144ca8800a3951c054dd90c038d83036929101c00000000c0160000000000183e3001500464062ea2004066aabbbefddc0343],
pack [0x204400104000888812206d236905453a6bfc389a35c80000002e0105a57d85620c29012f520a0020442608200172adae7564e6840699d8208548a46eafb5f600512a14b680030001204e014002800000000000000160000008400300300010bc228540900201140004902305414],
pack [0x80901400000000000000200000000000000000081e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020005060601c02d686a2e0000000000000008000000000000000000010000000000000000000000008]][x]?).getD 0) (groupPaths 7 (width 18239) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0x5e09700aeba3fc782a7849c02bae8ff0e60f54fa71ffffffffffff883c0517d580000000000000000010214081000000000202000000001c3817ff811f8ffe8f71afff1bfb12fff1b2709fc7fffffffc9e789fff9fffe64ffff9a47ffffc3ffa3fff63c7fe1d1b1e3ff0e84a8bfefffd6efebbaa00c1fffffbfffffe0ffffff7ffff0fffe1effffffe1ff83b87fe7fc3ff79701fffffffff87ffff0efd1ffffffffffffb7c7fffffff87ffff080b050409550050520470016000000500004000000d28e0a00004000000eb013f0ffff87bff38007af83fffe10ffff87ef83ffc3fffe10ffff87defe8007c3ffc4081060040080201ff8404180dbc0807bfc3f0,0xfffffffff0240010fffcfaffc00ffffb801f8015affc00560ffe3ffe000270262a44a3ff001ffe81e004a129fa2a8ffffb801f8015ac69c08fffff800006fff06506aaca09403efff255507ffffd2ea80000030d71940d5b28253ffff82eab76bffe070547780dfd640776d9fa9dd6af01bfac80eedb3f53bad53ffc2a0f55b74a3b7fbffffff7fbffffff7feffffff7fe0003ff000b5d7fffffeffdbfdbff08d5f1bb8947f89a784fe37ffffc99f89e7ffff927c4623c88102047c01e040814180c84008280060005010101940600300101900004f96b881800805645f499c0295a92600000070200682dc00377615c550ba1fe1fff1fffffe0c2cf1778e1e6,0x14001fffcfffffff0cffffffa00003ffffffffbff0001ff805fffdffefffff8fffffffffffffffffffffffffe2080101ffffcffcfffff7ff7ffffffff80010868200001f341ffffffff30130000f970fffffffffff080012000004800001003df9f7ff7ffffffffffbffffffffe18640837ffffff804080007fffffe6f7ffff7df87dfffffffff0fffffffffe1183e1006000304866008c0073ffbffffffffffffdfffffe23fffffffffc6004007ffffffffffffffffe01000000221effffffffffffffffffe02000002081fff7ffffffe1fffdfffffff87ffffff7ffffff87ffffffffffffff7ff7ffffffffbfffffc7fffe3fffffffffc003400ffffffffff,0xfd8d79ff63c05c00541941df2b65029d4ffffffffff2f9ee707f6ffffffc04000403fffffffffefffffffc3fdfffffff87ffffefffffc3ffffffffebfebfffffffbffbfffffe01010fcfffffffff841600001f2c1dffdff7ffffffffc300981fffd5fffff5ff0fffffffffffffff7ffffffffc308c180b83000110c21206002bf840ca0003e6c3ffffffffffffffff804000810004004001001e72ffff7ffbffff8ffff57dffffffffc0000fffe7f35ffd7c7fe8f7ffffff87fffffe9fbe3dffffffe1b5a0a82e0787fffbffffffc33ffff1fcfffbffffffc3f3cffffc7ffffffff400006bffffffc39fd3d3dfff7efffbff3ffffffc3ffffffffbffffffc30a,0x7f827ffcb81fffe3fffdf0fffff7e007f83ffffffffffffffffffdf801fe0ffffffffffffffffffffffffffbf003fc1ffffbf003fc1ff83fffffffffdf801fe07e7b81f87ffffff001faff5ffff80007fffffffbff3fffff0000ffffffe003f5febffff0000ffffffff7fe7ffffe0001ffc1f80f9473d4f7fc020397f89e31121ffffc01f000ffff02f49d57fffb0ffffffffffee1fffefe1fbf780002e00783ffffff63fe7ff8f017001507ffffffffffd8ff9ffe3c05c00540aa0fe4107fffff83c6224072803ffffffffffffffffd8ff9ffe3c05c00541ffcbfffffffffffffffffffffb1ff35fc680b800a83ffffff8b00afffdeaf405c00540aa0fffff,0x3fffc7fff7e1ffffefc00ff07fffffffffffffffffffffffffffffffffefc00ff07c01fff8007fffefc00ff07ff8007ff59a703fffd00df801fe0ffe000fffcffffefc00ff07fe0ffff4037e0]; let hi := pack [0xa07681f414480207d181b607d051200819b083018000000000000077c3f860000ec78aff5efdfbd813fffe9ffffbf77d033fffefddf40cc000e0000ee000010000400004040c00004d80603600000002df7860006000176f00065900000000040000141780a2c0a0bc05161424010000110154553000000004000001e00000080000f0001c00000001c007843001803c00868fe00000000060000001024000000000000481000000000000000070ba6af6aa63a6adbb86160f5e7f1ab879bfb7b312d71d578b9bfb7b3114fac0f000060400cbdb8507c00018f000030107c001800018f0000602101ef703c001165cb0833ff5ed7e003372c20242f6f040380e,0xc181f680003000001a000047ee07bea5003ec29c0000001f7dc8bd1952b1800fe00017c1c020081e0d15000047fa07bea5312266000007ffff8000c9ad94431a4a753087daaaf800002c147bffffcd2086b7280c6928000045154894001f8eab887f2008b58892005622950fe40516b112400ac4520c003d5d0aa48b5c4804000000804000000000000000801fff400fbf4a28000000000000000112202440638016580301b800002dff861800005b7fb99c3712247980fe03be9fbfc7ffbe36d6c89fffa3efd7e7aff1f79ffc7fffff953f51fbcffe1eadb29bfd8f7b536e7ffff7dff8bf87fd8ffffe6a8ea344e016000600000033d1008801e18,0xa3ffe00000000000820000004ffffc00000000400f7fc007c80000000000004000000000000000000000000019803cf000000002000000000000000007fbe029400000004000000000001c40000000000000000000b4016f1800dbd680306002060000000000000000000000000048007800000005180ff8480000018080000820000000000000000000000010600187f80001e90bbec30018800000000000000000000000800000000029eb001800000000000000001b803df1ffc010000000000000000001f0e07de3f601a000000000000000000000000000000000000200000000000000000000000000000000000000080000000003ab88010000000000,0x1086000c0da3ffabe6be20c498f542a000000000004e138f80000000025b007fc0000000000000000000000000000000000000000030000000000001000000000000000001fec0f03000000000502900000040000000000000000000f42000002200000a0000000000000000000000000000054007d4700000be05afa000dc0134100000000000000000000000002a006301c3b800f2ee8021a400000000000040000a00000000003e1b80000804000000801400000000400000002040800000000842114451f87800000000002080000001000000000010081000000000000009ffff80000000102004040000000000000000000200000000000000001085,0xb0079800347e0000000020c0000001f780540000000000000000002077801e0000000000000000000000000040ffc03e000040ffc03e007c000000000207fe01f00847e078000000ffe0500a00007fff80000000600c00000ffff0000001ffc0a0140000ffff00000000c01800001fffe003e07b06b8c2b0803fdfc680761ceede00002fe0fff0000fd0b628000006000000000011400010000408557e81fb858000000040180030368ffeaf8000000000001006000c0da3ffabf55f01bef8000007c39ddbf8d3fc000000000000000001006000c0da3ffabe0001384c000000000000000000200c20181b47ff57c00000074ef50002150afa3ffabf55f00000,0x8180000103f600f0000000000000000000000000000000000103b600f03fe0003ff8000103f600f0003ff800a658fc000227007fe017000fff00030000103f600f001f000089c81d]; let ij := (mergePlanes (inflate 10850 6803 (minus lo hi) (lookup2 6803 7 1930 25 [ pack [0x6b],
pack [0x7e],
pack [0x0],
pack [0x7f],
pack [0x6],
pack [0x48],
pack [0x40],
pack [0x3f]] [ pack [0x159768f],
pack [0x317bc3],
pack [0x1561000],
pack [0xa9edff],
pack [0x8d00e6],
pack [0x19d9d7f],
pack [0x7028fe],
pack [0x0]] [ pack [0x1f07bff77ea7fffffffffffffffffffffffffffffffffffffffffffc03fffffffc00fffff00ffffffffdfffdaffe000efb7fffffe6fffb7fffffe6fff800397fffffe000001ff8000007fffffffffffffff8000007fffffffffffffffff80000004400003fffffe8fffffffffffefc00000007fffffffffffffffffffffdffff001fff800fffffffffffffffffffffffffffffffe03f1fb80e40710000fffffeff13ffe9fffffffffffe771ffffffffc03fff3d92407ffffc000008880fe01910000fff8007c01800f806325000097fef0003fffffbffe0000004200085c1e0fe03c1e03bffefffffff7ffc0fff07ffffdfff77ffdfffc1ffffffffffc0000,0xda3fff8fffe003b91714bd1c67ff8ff8afffff10015e7f77cefffd80073ffeffd541b6e0a06beffefdc1541b6e0000f69e9455bb8a941807045abdd80dfff3ffaf7ffff02bcfeef9de001df2b7fdaa3feffc007dfa7cf78a941ded6eeefffc003ffffdff7fef83b83fffc007bff56ffbfffe20407efbc000bdfffbe1fffff7ffdffffffffffd54c408a0003fed5d8a020012803b3ffffef5f78001bebf54fea45010009400003fbff7cefededffaffdf000fdff800000017bdffafffffed7fff82fff7de001f8bfff5bf7feffffffffc20000020030080000100180000400002000000037c080040d9934dfbf77e000000007c0175ed77ffeff7ee0ed56bfffc,0x400003ffbff00002fea7fabaf4a2a8ffdaba0000d4a3fef4ffffc007fffe0000000000fed9600007fffc007fffe0000000000fed9600007bca9fffffe002f3f77fdf000001ded4f5cdf7fffff80077cfcfaf79ffa003effffffbfffffe000007dffffff7ffffef77fdf01fb05ff7cfbfef9fffc007fffbfffe00100017fdf2ffbe000fbfffffbfffc007dff47e7cd73ffffff800fffdfffe679a7ffdff7c0000300fff87fffff7c0800001000002003000000800c0000000100000002bfe488feeffff0163ffc2c7bbfc07ffbbfdd60163f88346ef20d76eff2f3d02b87e00102163163fc00d1bb8035f47fff7fffff0fbfffe0ff4e001e141ff6b77ffffffff,0x4053ba7eef69e7452000414000040000000106000010000f69e7452efdfffd3cf8a5d3a003fff7ff7f53ffe0013fa79f14952f69eba29000061014ef9fbbeffda94400105000010000fbffffff0004180000],
pack [0x3f05fff98f58cb0cf9447a238d1a220453a58ddfff89e19d68ff0003fd555ce33bfffe000ffe7ffce33a1f0dfffffff3078424813f10078424813f1007ffcffff056c000001550000005f127e7a37b7d5a80000005f15d57c50100171601254a100c9222210fffff3ffffffffffd225488a4980001ffffffffffffffffeaffff0002040001021fffe7ffffffffffc7ef0e03fe7004bf5fba4e49722444fde67fffbbff3dfd57ff55fffef7400185410f03fff7d92427ffffc078008888fc01ffd0004bf8007c09981fe0632d08a2d7eef0003fffffffde000114e2229c43ffff1ffffffeff1fdfc7feeffd3fbd9fef7c77f8feffd3df73fffff1fffff80f3c,0xff3ffffff82001fff7ffbd1c7fffffff908210f871fffffffe248a0007fffefff541b6e0a07feffffdc1541b6e00002961ffd5bffa94ffc7465fffffffffe3fe21e356303fffffffda001ff6b7fdaa113c3c0002a58309756ffffffffd5ffd003ffff221ebdf83523fffc005fffd7fdbffffed707ff79e9c395bfbffffbfb5efca7ffffffffd7ffdaea7f03fffffff5b491fd6a13fffefdbcc3d397d5feabd57fada48feb4003ffff7e8f898dd23d39f200ffff92a109407bdffafef7fffffff8143ffbd0007fd4fffffc59ffffffffc22250228a380912811451c00007fb523f6a00003fd0a0041f26c7a73fffe252212407c8075ef7f7effc8d4897af7fffd,0x7da783f16a200003fffe65452b5d577e6545ed3d2b5dff5bbffffa77fbdc0000000000ffb7c00007ffffa77fbdc0000000000ffb7c0000443560001fe082f6417fdf0000012fe70a300800800000da723554d6a040001006a454b501fe000000200d48a96a002f77fdf012005ff7cfbfef84000006a454b500002ffffffffffffffff0401ca3f3e03ff8200b8fa328c0008007fffccaf9019d658007ffffffffeff3fdffff297fd080000122a08294388a820a50ef69efb49f680003ffffff7ffb33fffffffffffffffffffdffbafdfffff77ffffedffed303fdeffff7fe80107fffffffbffffffffff9f932fe5a8f60fffffe0ffff000017fffffffb9ffffff,0x47ffe5b3639619bad10041400004000004010700001000039619bad1260652c3175aac60012a1ac389ac4200010a5862eb6ad2961c5d68000a11fff66cd8378676b8401050000100000de18fb910041c0000],
pack [0x1fefbff4fffccb0cf9f92117cea1223e2a458ddff689e19d7ffb000000000ce33800000000000fbce3385f0fa000000203000401260003000401260000000900007fe000001ff8000007ffa7e7a37b7d5ff8000007ffffffffd3ecdf9f8a4a94205524443ffc10e83c00404012e8208910490439300100025d004000974a0080001fff800fffc00807efdd39fe59f7ffeedbfff7293f9fbc8e52754888fffffeff13ff2882aac400b10128be1ffffff80200083fffc000000703f6fff0ac019123f6fc00e000010010007ff5114495e1a00000000032f8000229424528400000001008023f088f854247e1009980213c11f8447e105e301fd0f1f27db02000,0xbfff7f7ff69d38ffefffffffe7ff8ff8d08210ffff5e7f77cf24ff80073ffeffd541b6e0a06beffefdc1541b6e074e2961e7d5bc7a94fffffffabdd80dffeffe71e3563febcfeef9fa0019f6b7e4aa3fffffa702a58309756c136d6ed327fc003fffe89e2a4ff7103ef6ba77bff74f9bfffe30407ce60000b7f4bfdff2e5dfffbd7fffffffff7b4608f0003f57aa8a829012a028fff7a749cc0000295fea29445414809500003fbff7ccfc9cbff8c41f400f9dca5421281c4a2254443fca7ffff4ebe730e9dff3afe33e2e4ffffffffc244a04314300a250218a18000070c043180000037c080040efff1283e3e64a4424807d01ca92882813a2c4078a93edd8,0x400003f16a200003fffe65452b5d577e654400012b5dad7bffffc007f3d9ed3c000000ff37800007fffc007f3d9ed3c000000ff378000044357f1a9e1ffffdbffffffffffef13fffffffffffffffadfdfafbaf5ffffffff97baf4afe01fffffffff2f75e95ffffffffffedfffffff0fffffffffff97baf4affffe00017fdf2ffbe000040008040000000200b8f8328c0008000000802000198658005ff7c00002001fe7ffee237c0fb4f01454103283115040ca0c00000001003da782bff977fc74bff8973ffc2c7ef7c07f36e6bfd8973f89366ef24d6c74af5effdd7fe00102163163fe24d9bbc935dfdbbcbbff7c0cdfffe0f8f1001e141d56b76e23fffff,0x7f853f5b1339619bad20041c00007da7808010600001f69e39619bad1268652c3175aac7d3bf81ac38bad5200010a5862eb6ad2961c5d69d389fe14f76c4c3787fffc8010700001f69e0de18fb92004180000]] [ pack [0x861ec0080580041002080f081efe023f8aff841a1715ff08342e0000000f9fffffff80003fffffff000003e7fe7cff8000000000008000017000000800000000000148bb80000070800007fff8fc17f80700000200afffffe18202c002adff7fffb65580b807fff854b90befffffff08458037c2800000000000fffffff000000075e00000ff87a0e9c003c01ecd50001ee0000f400021e00013fafc0000083c2000000000007ffc0117e0fffffc18001ffffffffffffffffffffffef9ffffef00077fdff7a03b01947ffffffffffdbf1ffeb7e03d83ffc00fc0fffde0400007ebeb37a659e6f261bcc277b79617f81ff],
pack [0x3851e02c2010078280f00000f400003d0074007a01e8e800f403d00000000f9fffffff80003fffffff03fffbfffe7f0054103e0f001f4170008ffffff50001ffc0fffeb4440000000e7ff3fffff8fc17f800004bfc3f0fffdffe25fd07fd527ffb1ff9aa5747c67fdc54b10c007ffefff03a07c0217ffffe12c20000007ff00000007400c000007bbfe9dffc001e8000000000000f7fffc00000e8000000000000180003e003ff8003fee80000000007ff0f90901fffc1b90ffffffffe6fffffd007f377a2407fc0fe0000000000000240e001481c0070003f003800021f3ff610000000588009058c400d88080868781ff],
pack [0x1e00000080000000000ffc10003f007c007e03f9f800fc07f21ffffe0f9fffffffffff00000000000000180000ffbbe101f8ffe003c080080490800004003f9210034461152fa05a43d000003c10000300000200000020008202c002ad8004e0065580b807802054b9082080010008458020c02d21e800001fdf00000c03fffc0800fff000004016200030610007c400000000800000001ff80000617ff7c3dfc27fbfffa71ffc00f81f01be03e0000f90901fffc1b90ffffffffe3000003d07f377a2407fc0ff947ffffffffff0001e0000000000000000000000001ff610000107d881e9058c400d8808087ff81ff],
pack [0x1e000000f9fffffff80000000000003fffba0000000280f80000000028fc000000000007e0000000000000ffff000000007b4f03c78000000fffdfe098213007dfc3fc000260013000000000e2913fff7f8004c10980000000000000001fffe1f0000000003fffc740001f00003a0e9c000001e8007fe0000000f400000001f0000000ffff000001f000000000003e0000000000007ff0000000000000000000000000000003d07f00020005fc0ff947ffffffffff9381ffca70031038e000e00f381c01ff6100001307ed80ff7edfccfffbf9e0087c00],
pack [0x1f000003e00000000000000000000000000169ffffc0000880000800040000000000000006c7e00358ffccf071ff71ff0c7e3fe000000000c801261008120330004061ff01000]])) (inflate 10850 2531 (minus hi lo) (lookup2 2531 15 503 44 [ pack [0x6252],
pack [0x3359],
pack [0x5a13],
pack [0xa4],
pack [0xcdf],
pack [0x6e7f],
pack [0x4000],
pack [0x3fff]] [ pack [0x850a8965061],
pack [0xa2f70c95233],
pack [0xf5ac11e5a58],
pack [0x6000580],
pack [0x691de28447f],
pack [0xc32df2f8b80],
pack [0xaf134480481],
pack [0x1000895fa7e]] [ pack [0xefff7f2efff7fbfeff7b5ceffae1dffeffbfffffffff77fffdbfdfeffff6fc30e3fe757f83fd6381e7febf15040702c8011fe0ff3dfffcb7e199defffe71fbc09005e21e027c3fc2a042d00f800070c400d81fdf0003807828000000149336e04428022c07cfffe40661f17d3f7a90040ffc47e8e039cee0341f16ff38ffcc4c5fff31017f60f71f102c60cf07ff3586000079c7806dc8092620200026544aca9600400401534400c90000005451824e00084ff0ffffc4ffffe2477e9ff7bf1008c257fffefffd787beffd797be3cc7f3414007070c517b0481e7df987dcfb6febf77de7cef8bfbcd6d7fcffde7b568e059e5020400011c2775fafec13ffe49,0x62001006efff9003cda37ee8fbfffe4005f8803ffe4494e4fffffbbbdfdddb76fffefffffff77ffe3dfbefbd5803f7febb6bff7ffaf8c5cff94a89400],
pack [0xfd10080fd10080406ff7b5ceffaffa00101f5feafd3feabffd5bb97bafb56e90a800260ffe1714281e570abd5f6ff0ecfb3dfe0501f80027818428fc001de040c0c21f29e1f7c3ff2b843f03fb387fbd7db5f1fff81e38379a8e04300b0935ee044a94a2f4fc80fe40661fffefffd0e763ff84068e039cff4f47f7f7fc5ffcc4c5fff31314ffbf8bffc2e68ef07ff3787fd6bf9e7fe6dcfdfeff5f9ed7ffffffffffff3f737fffd9ccb7877f9ffffe27e1ddfdff0ffffffffffffc8fa27eeeb944cffffffd10f450784ff450784f3cc7f3e1db07071cd27b6048e49c78e3f0fa6de9e639da98770403fe7cff8601d9efe159fdc01ce2e13ffe156a4efeee2700,0x40040000000200007f83e18140060001fc203c040800000000c9198e68cc00000f481041020003d204104080038c1fbb7ffffffaf8e580003008080],
pack [0x28eff7f28eff7fbfeffff5cefffe51ffeffc1ec8793fe23fd94b35fb0f256cae75effe0c060028000000148dafc000008010000401f80027818428fc00050002a0ca81df00e03c0335fc100000283f00800a7f02080600000541b005b5bffdfe20083ce5fcfd80ffdefe5fbfefefdf9dfeff8486be039cefbbfdf88ffff3c4c5ff9e1304efffc07e756fdeaff00000000000079c7806dd82926202000a64040c00000400400000400080000001001804008170ff0f003fb7801fdb707dfeeeba55dc257fffefffd787bfffff97bf3cc000000000000c54e67b58e52c38e1ffb37dffee1e7df99f0833fefccf8419937a22aff77fb742fbdc27f5fefac13efff6,0x862ee6800004314002383e18140070455ff737c040800000000c919ce68cc89000f481041020002500000000413f3f7bb7fbce6fff8edb000b516080],
pack [0xc000002c00000006ffff5ceffae1800001b5eea7d002003dd4bb5faafb56e80080026840010000000000081004000c0e01e000f21f80027800038fc001de043760c800100e000002004120303383e313c30010000000030180e04300109314a00000020c07c80fe4066161000a0800040ff407800038cee0341f167f8004004c582c01010ff0f019b82e608b0000000000007fff81fff82936222000a64040c00000400400000000080008021001004000000ff0f003c07801e0200207eeeb1008c257f4500460787bf460797bfffc000000007070c524a0000dc9c5861b0fa39a9661e7cf99f08036c7ccf8401d9c12109e8020820001c26816240c13e2200,0xda6ea6800006d34000182f6854007b4ddff537c04b04b1bdfffdbbbdedddc00477f58b2431651dfd62c90c59633801fffffbce6faffdfb0000008b04]] [ pack [0x18065bfdbe200000ffd27ffaddaf2f60e60711538720d410400000c80020000039ffdffe00be4007f89cffff806f7f33ff8823f221fa060007fffefff7e9],
pack [0x4398025bffbf25b57fffd017ea9dae2f60040000d38774ff3b000180c001ddfffc0622a04a0355bff9121800007fc1c3000e86dc075807f9fff9cfa1840b02],
pack [0x31801a60040a5b57f00001400000000200400c473f7ace020337e18f7fe08796bc002a00bfcbdbffdfedcffff801001000fbac0fd19fa000007fffe87f114],
pack [0x71805a601fe800000ffd268106251c01319f82ac0086c3434806f8003e5d5fe943e201f410b1400ca032307ff804001009047c0f93800060001cfa1f95c02],
pack [0x449803ffffffc24a80000d88002250c0000000004000780b0f801000f01a02060001dfdfbef4a9bffcea848000000000009e04003146020000000001015802],
pack [0x40000000000000000000000000000000000800000c00033000000000000000000200000000000000078000041c2cc00411c06a00000000000000000e8]]))); let yx := (inflate 10850 2531 (minus hi lo) (decodeSymbols 2531 64 [ pack [0xeadf8b05825118b4],
pack [0xfce99eb5dfb0c464],
pack [0x3005053801755bbf],
pack [0xc33a520040000000],
pack [0x256a48be575d615c],
pack [0x5032497db4ab4df7],
pack [0xa401881b32001498],
pack [0x43fe76c4c9fd6b66]] [ pack [0x26100000610000000000000000104c200017e3f7963feefe7fd2edf9f0ff03ac39c001d0041f17efffd70b7e5f117a2e0080000f2d586410c3f7daae3b87e3dff7ffab2e0110280301a0000000004080818074b66c873b4be2f002887d0931a5cb8d67183f0380814166a9efc3670019bdc0ff7fce1eb980b0b9f670002fec01127f7004580030801d07cf130dbcfca79ffff87df81fbe876f9d76c7e83efb770693f63c733e6fbbc06f86fe2ffff20101ddd0fffff7ffe07be1f08ac9811bec6ee3da800000b0582840b9d02840000000a0817fffe3afa4a02d608447000f000056800000000000009000000000003bdfdfff3eff7f17c3581e0b0b2ac15f40,0x1dffeffdde3beffe3b805d373663b9bfff877fc281bb6b1b0000cd5dee6ae8bb0000e855dd0aa0003a157742aeba0400000043190100200fddffffbb6],
pack [0x20100000010000006ea5b5ceddba402000160d0ce9002003a1d93cd907276cac39c0024bffd00002e00000080c0185111461fffb2c00001001e652800000e042e0fb810a0115fd570bf800145c0040808181fe020804000000714bca7dfffd5abbbd6728ff7df2ffbc7336ffdbe7c401613f59f82117adee0340006bf82c68c5126363045f7f0001897ad3ffc04103607000087dffffbefa03422b5928240004f12c0480c88000401280188061001854062210f000000007801e00007ffff55deeeffffffffff62fafffffa7bfff0037c3417a7fffff70460002dc603fe3ffff7fe9ee3e7dfd9fcb33fffecfe599fffa3e21f75ff25ffc9ca69f6241ebff7864,0x187beff9100043dc320001010000010f76037fc0010fb0000000854d666aea8d00000810410a800002041042a49a0405aa5dfffffba0200004b5760b2],
pack [0x60000006000000010000a3100100c200003ec3b4f3fcefd862dd200f7d8bf7f9fffc13004100000000000080c0185111460000100059b00000000000000000080c2150aff1a2aabc1a3efe9a2d7c0decfc4744b9b64c484084148003709318230000020c07d80fe406620ffe7ff99e7633cdd7e8ee3dec94e040ef007ffbf1bdffd7c7f7800f0fbff87ef1b8fb2c0381ffff80207e0007d6cdfddbec0010081fb6ff2fcbf9f35cc7f91fe7e46556bfdfffe3f0ff0ef801ff7de0c7569feaeb42aabfbad4500f2572bc5f257fff7003b70a0bfffcf60507c76cae39fdd5fffb2fdfff5fe7cfb9f38cffc7dcf9c67917bffdfff3eff7f17c3d81ddb0aaac00749,0xc9800000000000000004900000000000000002cd80000000000000000000000001440008000000000100000fdbcf8f049],
pack [0x5000000204000000081c0849000001814930520f252c8000000404000f17efffd70b7753507a2e8092000401fd9b278000287c000400022008aa2500e000002004100000283f00000801b464833b4be280000000f7cc35cfffffdf3f82f2ebbd73a9103ca8cd58dc14228161ffefd0b0ba798004501028280080a0a000cf0e007811e74ff3c3586ffff002000000000cdfd061f58100800843fb7f375fb5c84d91877f96556c2ee1dc2600f0ef801ff7de0d755fdd114bf5d96ba4baffb0287840b9a0bc72000cbf5f44cf7ff3ffc09265436ba7dbcfff5e4099a6256788fbf093e3c07df8ffd21e21f247724be880001f4301bec1d924,0x822ea6800004114000182e0c9c00704507f537c04049000000081090648ce448009000000000002400000000410801255a20000005f5600000000000],
pack [0x800000280000000010a40002000100000100c08490020038009100807002c53863fe00bfbc0000000000080000085111461fffa200000000000108000000000000000000005d5540a5800145c00000000018a00000000000001494201f971b5ffffffdf3f83f2816167a907f7ef89ffbec0220143ebded1fcbf800403804000c5820003008000719d12c65470000c87800007fdf81fff87ffbd7686dffebf5f06902dabfbe0ca3ff26ffdd5f9aa97d31ffe09ff0f003c000000030800011befdf714a80baff0070784000206840fff340003a003083afa0b26f430b821a4000040011a182026034c00001301a60002c8096059884941523d815030abec08300,0x4900000000000000002040000000000000000000000000001000800000000000089b0000000000],
pack [0x10000001000000000000000000000000100104800020022090080800020000000000422100000000000000000000000001294e215d9b00800018ac00040000000000000000000000000000000000000000000000000000001003ca480002483000000000010d60828856e80010320001c35978101421260141f100000040202002808080000f05e2952844404d33406000000007e000780000091800004020f12c00000000000420006000000001801801c90ffff7ffe7cabff182c9dc4aa63bb290000000bd880008bd88000800048fffc130800f279b5fd340904004400084160041820060040c00003002060005414808a009a0027081eab5f5000179db,0x20c9c0000000040000000000000000000000000040800000000000000000000000000204000000431900000000000000000]])); Veto.mk 10850 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x322031ec502fc78000062fcff7ffffff3f73ae7f8,0x3ddc3000fffffffffff9d1fffffffffed5ffff803,0x3f1f8502fc780e03800ffcf8ffffe0173ae7fb,0x3ffc0e07afd0387f1fc7ff0030700001fe8c51800],[0x2003ce13f010387f0000000000000000008c51fff,0x3c6100000000000000000000000000000007ff,0x7fc,0xffc0807ffffffffffffffffffffffffffffff800],[0xbb23fe8afd0387fffc00eb2c8885c92008c51f83,0x3ffc3fe8aa3fffff1fffff7d3f77a36d81ffff803,0x22c01e805c0000000000000000000007e0000000,0x993f610fa10387ffffe2eb2c88fffff008c51fff],[0x344ff7f8afffffffffffff7d3f700001ebffff87f,0xffc080755d0387ffffe2e30080000017e8c51800,0x30100000aa10387ffffe2e3008000001008c51800,0x66c080755efc7800001d14d37700000ff73ae7f8],[0x1ddc0000ffc000001e01d10030700000d40000004,0x223ffffa02fc780e1ffffffffffffffab73ae7f8,0x3ce10f00000000001d10030700000800000004,0xddc00000fffffff1e00004d070000007fffffff8],[0xddfce105fefc7800001d0cfc78ffffeff73ae7fc,0x3ddc00005fffffff1e01d1cff7fffffefffffffff,0x3fffffff0fd0387f1e00000000000000008c51800,0xa02fc7800001d1cff7fffffe8173ae7f8],[0x23ff9ffffc00000e1fe20000003a12507ffff804,0x223c9ffffc0000fe03e2eb2c88c5edb7e00007fc,0x3ddc36000000000000000082c08c5eda1fffffffb,0x223c9ff50000000e1fe2e300803a125000000004]] [4, 5, 17, 24, 35, 45, 49, 52, 54, 55, 58, 59, 61, 62, 64, 66]) (let caps := (lookup2 1354 15 83 12 [ pack [0x5ac8],
pack [0x70b1],
pack [0x2900],
pack [0x7bf9],
pack [0x800],
pack [0x1862],
pack [0x5014],
pack [0x2c00],
pack [0x7e76],
pack [0x800]] [ pack [0x219],
pack [0x209],
pack [0x11],
pack [0xb99],
pack [0x4],
pack [0x6e5],
pack [0x2a5],
pack [0x6fd],
pack [0x77f],
pack [0x40]] [ pack [0x3802398d073c2e9777faf173ed9ba79e801a7a9920ffe40342c012385a00d95096840020f40b4524834002009598225e5c0168b0f6c4bba36897389208001242200049748a0290408222440102062482690302a86800a60284d28221c7e3303000e71701bfc117ea082b84816a0096c419870c324c99862250dcec5b6c7d3ffea9cc674cedce8aaacc3e61e61ffdc7f70e2fc7fc68d654e46d7f38ebf7bbe006140614e28780a5e0a6c],
pack [0x3dbfb9357fa3e617011932f04c21803c801a7009308004034c6012342a00d95096840020f4254524834002008498228280010880f0c081230e87389308001242500049751a02904082224601020624c9290302a86800be0284d28221c64005f000e717fe3fc117954524c921531090c40a823bcfa3d119a86a3a13a4db239ccd5cb398b315a3335033e79f39f3fe38f8f1f238039724c73bb680c7943865fff9ebf9eb5d79ff5a1f593],
pack [0x1e46718c0de45cf02f3bf7f7dcfb9f7d40023c7e507fe4035faf1036f200000002000020747e00040240020055884c9c9c0180c058753b818955000500001242fc004933f2009000800002f1010020fbc80000000800b8000400020003cd65c000200300867000bf3ced358fecc7c539fdd6ef9d3777738c1f174771b9aedcdc068738270574f61d8026012013fe38f8f1d23802c583ddac240000803021e0000000004001800000000],
pack [0x300001000e283200515830305c01801dc0001281007fe098980000180000000000007f820260000000000000c0002b434000603026a0850260c0001007ff048cc3fc1203000000000000000003000000000000000000a000000000000062100000000300004000ff0c20000040000084002a4800081320538c90ca12a8703cec018a0000010c6a303027813813fc00f00003c60000084528240001943865e3f803f80040019e001e000]] [ pack [0x6a4c467c7eeef1b0f],
pack [0x5c000a78b29001ffe04f0],
pack [0x81a730a114a0007379],
pack [0x588000c000000480]]); let marked := pack [0x1000010004200000011830300c0180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000110000000000000000180c00800000000002000020010012200080000000000000400020000000300020000000000000800000000]; Trim.mk 1354 [caps.take 5,caps.drop 5] [ pack [0xffff4fe79dfddff7ee7cfcf93fe7ff957d7fffef6801fffffffffffff5d7dffbfff007fffffffffff3c99e57fefddfdbaadfbecdd7f7f79ff7fff40f800fffffc03ffffffffffffbffffffffdfff3defffffff93ffffdeff70dfffc1bfffffde47fe8579678b2d5f7dfffffbfffff7bfaecffffffe67fae7fefbfefdfffe7f3cf7fff3fe0f9f5f80fde7ee7eddc0770000001e13261335a811d3e6bc79a1c077c07ffd97c21ffe1fef],
pack [0xffffefff9dfddfffee7cfcfb3fe7ffb7f6bed6af9801fffffffff7dffe7fb79fdfc807ffffff63fdffbff7f7fba9d91d57f9fdfdb7f26ed9f7fc1ef8800fffffc03fffffffbefe77ebea7fff9f13ffffe9ff2aff6bbff3f8ef7b753ff9ccff3dff83cffffffffd5f7dfffffbfffff7bfffdffffffeeffae7fefbfefdfffe7f3ff7ff9ff3efbfdffcfde7ee7eddfff7fffffffffdfb7bbdfdff7fe6bc79a1c07fc07ffffff61ffe1fff],
pack [0x9fbfabe79dfd96776e7cbc233be345178fd1b94cf801ffab700f4be0cbed7e748bb007ff25deffd2bffe79a537addfd928dfbcc597f7e79ff6ebdef8000ffdff803ff03cc7b0f847cbc876c79f01ea7fe1e6007de25a7db29f7a743df000b23c47e3cff85c44711f000dc7f8000222942a9f7ffffeeffae7fefbfefdfffe7f3ef7ffeffdafbfdf80bdc3c03c1dff97ffffffe0000003041809d246b00000803400347d98261fbe1fd4],
pack [0xffffef7f9dfddffdce7844db3f66bbb7fffbffe2f801fffffffffdfdffffffe6fff807fffffffffffffffff7fffddfdfffbfdffdf7f7fddfe7fffef7800fffffc03fffffffffefbeffffffffd7ffdfffdf7fffffffffefdfffb7bfffffff7effffffcf9fe030fd5d75fd877b77bff52bf79dc50b46eea0c3f673ecf8fbcc7f3f67ea794f4704157cd9e4ae4addc06700002001ffff783de06f6ca6bc71a1c07fc07ff9e7d61dd21ccf],
pack [0xfbbbef6799fc86754e08040311620117bbdbffe0f801fffb38035be00ba57e6601b007bd2de29d56a6eb7de3b7215fd12856b8850437e796e784c4f0000deeee4035fbba11866622ab6260e59311c113e97d087deadeaeea9312153de800b02c4161c19ffffefd5f7dfffffbfffd612b7f95040902aa8042d21368d8e9847b1527680d01a1165dfcfde7ee7eddc0470000201fd6ad38bdfdfebfe6bc79a0c07fc07ffffff61fd61fbf],
pack [0xffff4bff9df9df7dce0000d91066bab4743ec6af0001dbfde67ef487fe5f839ffcc806b7f69d62ad59988657da79d11fd7305bbd67f278d0f3bf3e0f800fffdbc03faf6dfe7fdfdf749f893e5cff37803ebdff923fb5919d6cffefc2bfff4fd7fe9e805fe3bbfd5f7dff87fb7ffc210af3c0000000000000400120484080310003200801403fdffcfde7ee7eddff87ffffffffffff78bdcdffffc6b069a1c07f807fbffff617a417b7],
pack [0xffff4bdf91f9dfffee04f8f914e7feb6f63e46af9001fdfffffcf7fffe7e229fbe8807e1efbb63bddbbfd7d6fafdd91fd7395ffdf7f27cd9f57f3ecf800ffbdbc03faf6df57fffcd77ff80f55dfebf837ffdffeb7fb553ddeefffffe8fffcfefffffcfe3bd5f00407c303801fffcb7bebfdffffffeeffae7befbfefdfffe7f3ff7ffffffefbfdf807427ec361dfff7ffffffe0bdfb7bb9fdef6c000061a1402ac02a8267d21efe1ff3],
pack [0x5fffefff897d418aa07cfcfb2f85ffb7eee4b14ff801efffdfffae5ff5fbfff9fff8077fff7feffbff77fbb7ed5c9fdfffffef7df787fb5ff79b7e0f000f7ffec03fffff6ed9ddfffc9d9f3edeef3fecb6a2d51095609dbf7cffeac38bdeeceffb6dcf3d7fefad5f7df7fffbdfffd7bfffdffffffeeffae7fefbfefdfffe7f3ff7ffffffefbfdffc6c03627eddfff7ffffffffffff7bb9fdffff208c1820c0778077bffff0032c032f],
pack [0xbfffe7cf95fddfffee7cfcfb3fe7ffb55d7fffe0f0017fffb9f3dff82ba46866233807ffffe29d77a6ef7ff5def5d6d6ffe6f3bc63c5c946f5d4e0ff800bfffdc02ffff7fdffbbfddffbfff9dddef5ffcfdfffefffffbf77d387bdfffffffdfbba9c0ffc7beefd5f7dfffffbfffff7bfffdffffffeeffae7fefbfefdfffe7f3ff7fff7ffefbfdffcfde7ee7eddff97ffffdfe03dff7bb9fdfeffe6bc79a1c05fc05ffffff61ffe1fff],
pack [0xffff2fff9c3ddf8aea7cfcfb3fe7fe37bbfbffef6800addfdffdbe3f75d2ddfbf77802b7768dbcef6ddcae777ffc9bdbffffef7df637ffdff77cf2f780056eee4015bbba3bcf67babd77ffdbd3bfdffddf4bf7ffddefeeeff3cddbe77fff7fd7fd9e0effffff8d5f7dfffffbfffff7bfffcffffffeeffae7fefbfe053c7e003ff7fffffeefbfdffcbde5ee5eddfff7ffffdffffffb7bbdf5bfbfe6bc79a1c05fc05ffffff61dfe1dff],
pack [0xa023e47814015f8aa07cfcfb2f85f437ffee5feff8005bbda7fffe3ffffbfffffdf8016eff7fffffff77fff6edddd6d6fff97cf597f5cfd986fffeff8002ddfd800b77f7ffffbbffdfffffffdffffa7fffdffffffff57f77fffdffff71ffb3fbbfffcfe6e3ffd1575dc7fbfbddffd295cfdf7ffffe67fae7fef81efd3c7e003ff01fffffefbfc07c9984ac4addfff7ffffdfffffff7bbdfdb0ade63c7981c05fc05ff3ffa61cfa1cdb],
pack [0xffdcefbf9dfddfffee7cfcfb3fe7ffb7ffffffeff801fffffffffffffffffffffff807fffffffffffffffff7fffddfdffffffff9f7f7ffdf77fffeff800fffffc03fffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffcffffffffd5f7dfffffbfffff7bfffdffffffeeffae7fefbfefdfffe7f3ff7ffffffefbfdffcfde7ee7eddfff7ffffffffffff7bbdfdffffe6bc79a1c07fc07ffffff61ffe1fff]] [(inflate 1354 36 (marked) [ pack [0x555ffe3d],
pack [0xfffe0103e],
pack [0x7801fe1c2],
pack [0x7fe00e31]]),(inflate 1354 36 (marked) [ pack [0x7ffe003c1],
pack [0x7fe01e3f],
pack [0xfffe007fc],
pack [0x0]])] (inflate 1354 36 (marked) [ pack [0xa000011c0],
pack [0xa001ff1c2],
pack [0x0],
pack [0x1fe1c0],
pack [0x1ff000],
pack [0x2],
pack [0x0],
pack [0xa00000002],
pack [0x1ffe00e3d],
pack [0x47fe00030],
pack [0x5d5400e3d],
pack [0x5aaa00e0d]]))),
(let baseCode := [ pack [0x49688f4c64cafd1d1b6c0c81b45e8b6d9174080b88a3cd60040617b64a0887b0bd175176e9c352fb7a5ea5b60bbbbbbb525dda2348e9c9e31169c9529e9bb8eeca24ed49691e98c4c4b80fd1b6d1d8ed817481db6ec21e8c17a719da699da719da699da60503b10ed2ed2fb76e37574edc6eae9db8dd5d3ecab9d8b2afabeafba5b8eaed33db4cf6d33b4cf9dc4abd49f6b5877352c773b19db509a738ecad3c4661e9b38890f75773733d9f77633a3eaac67b8a947a47748ee91ddc54a3d23ba47748eee2a51e91dd23ba476c41b33608c34d01883b4d01883b1cfcf5de738d5a64690cc630303476188ad0e8fb6188b49d0e8f88eb3d9d9feeed67b3b3fddd,0xba8bb217ddd8d4a08eed98bb22f68b645e2216c88221da2da2eed369a2d36b294db9458d252372e968bbb4db9458d252372e968ba51f68b62d96d0b685b0b7141449bc2d85bc9088da848e9ece56563127a7a6ddbb8eca24eed],
pack [0xdffeff294e9fffff7ffdddf7e77f9fff5dfee9de75ddb5c6ae7777fcfbadefeaff7cedff9f75bdffcd7f9ffd6ffffffff7ffffbfffffeff95de49264ffbffffffeffffdffffe4a5656fdfff7ffffffff5dfdbbffffe9cfa7cfcdd3fcdd3fcdd3fcdd3fcdae3bedbfbbfbbfffc4b737df896e6fbf12dcdf7c81b991202f9be6bfef12e6f9b7fe6dff9b7e6df7096ee8dbdb98b6e5c49ee6253fb76dcc12c86e686445fbf68c92feeeadbaeeecaaf6fdd955edfe8e957e56fcadf95bf474abf2b7e56fcadfa3a55f95bf2b7e56e88bea2c9aab9a19117f9a19117fab7bbdf7eddf7deaf95fef7bfbfbbffefbe7774fffefab6e7774c669acccce254f3dddddc6ab,0xe76feedffffb9df6bfff76febbfdafd77febbf9eeb7bf6bf6bd94af75beea5e5bfecd7b99cafdbfbdaf652becd7b99cafdbfbdefefffdefdbf5fbefdf7eefd5f7dffebbf77eaddeff7effffd649b9ea7ffffeffffffffefffff],
pack [0xa23526d7b1647e285127364a80040924401a20882144830b0a932f102024218818502012040484310404149181111111a8888d49a260d0cea63b7d9b4c111244518246a2344db7a9ab1b1785127371a43020e6c92648442243f10c8f18c8f10c8f18c8f10b8988963063079204251204084a24081094481bec9b7cfb6689a2710410a261128844a2112844ac494cdccb50189420048c202008ec18f190be278ecbf34118d979a20342122626c4a66c4d894cd0ab2cd0cc2198433085596686610cc219842acb3433086610cc37e688883619e3b2fcd1e3b2fcd12958915320840cb9a2b642125258932d2669312932d2682693128024040405488688c4c4ab12,0x81008801888a10602444400880318110048092040908c60460414024104828602488c0a10c091041181050088c0a10c0910411010737101104020810408810a82304920440916152410a272abb64e35c13cb044c91245182446],
pack [0x79a397fefdfb7d88112485a48e0c292438319368d832eb1dc1ca8f11df139b841811d8323be273711a0c2490c11111111e6888e5197afaf7f3bfefdfac111444676d4479a32ffdfdfddea78112484c24682090c9264736193bf08c8f00c8f08c8f00c8f0c1e58046002003921b40ca04368194086d0328137e546edf94651951046c1922088882222088822876901724602748381b6038d8c883c6f1ec37978703384118604c23dbfbd1959777210b2eee4210500210202040408082801081010202040414008408081010202670877701c5e1c0ce11e1c0ce111496500a3a840a24200442111116528b965cacb928b976d5cacb9dbf77b7b7fef5e6b2b2fddc,0x8ec18783888c2f9c44443c187070410e0d0f523bc4e6c1041062b1386070df98c48720c2f31100410418ac48720c2f31100410c104870c1004023411a08411f64eda9904209bb83946c1968fdff77bfb6ba3044c9144676d444]]; let ends := pivots (width 2764) 15 baseCode; let startsPilot := (width 2764) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2764 startsPilot (fun x => ([ pack [0x1bfd77ffff3fab977f487ffde21dffff56ffd47fef73feb2fce80ebf6dfffe85fddbf7ee],
pack [0x1bbdd7dff91ffb935fe86ffb66bdbfff56ffd45feb72aab0fcf80f1b6dfff57fffffffee],
pack [0xbbdb7019f317b1271e07ef766ad1dff04e5c05f2271deb0fcf80d9b2dffffe1f5dbf76e],
pack [0x41e7ffff25fb967fe87f1786a45dba563b947e2e42a833fffd77ec6dfff01e0b3d3ae6],
pack [0x205f7c19e317b0271e03ef662a815ca1490141d0a7156b1fffd79776dfffffffee7cfe6],
pack [0x1140003e600a0095080840098014e205424e4020c532a803ffed70416dfff17bf6e7cf66],
pack [0x1bf8103e610ff88706a00f0b86b5f28f524e443ced737683006002814500011a033d3b08],
pack [0x1bfcb0e0073faa975f486ffee61dea35426fc062c7015433fcf80f9b68fff47ffee5cbee],
pack [0x7144000034d30037e0315ce2a44afa54bb945fe80000000c880e01240f0144090a14ee],
pack [0x188cf339e62fa88768a850e7e419ff4510d454210f715400f0100d9a00f0f423c5d22888],
pack [0x3a062f1471a50157f403fb804a1b5fa04bb807fef4154310010011a00000560023cf400],
pack [0x185d85c8a000000000000000001800000000000000000002000002800000000408000000]][x]?).getD 0) (groupPaths 6 (width 2764) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0xffbfedffa9fffffbfdfffffffeff4a653de5feff7ffdfefeff7fffffffffffffffffffff111600040403faffff041b0047fffffffffffff7ffbfffffffffffffffffffe224000d20007e7fff83058023ffffffffee075e39f1df8e7cb3de1ffffffffffffa4a0370007ffffff000f00000412837e5a13a48505d140000ffe0ffffc1ffff83ffffffffffffffffffffece15b6ac33ae68ff7f81dffffff7fffffffff07ffffe0]; let hi := pack [0x120054000004020000000100a11082100100800201010080000000000000000000000aa90003b3140400006b440008000000000000080040000000000000000000015b98d2c000010000547800040000000011e1228a1448a285576c20000000000004940006fc0000000fbe0d9f1faad7c81a464480a3822077f500000000000000000000000000000000000017400084000108000807e2000000800000000000000000]; let ij := (mergePlanes (inflate 1328 932 (minus lo hi) (lookup2 932 15 94 20 [ pack [0x2d24],
pack [0x2907],
pack [0x52d8],
pack [0x7fff],
pack [0x329],
pack [0x20fc],
pack [0x4060],
pack [0x1f1f]] [ pack [0xe8d81],
pack [0xb585],
pack [0xd043a],
pack [0x3fae7],
pack [0x8ab6],
pack [0xafe57],
pack [0x6e2a7],
pack [0x0]] [ pack [0x41c1bfff8341f40007fffe00000403f80360001f803ffdc0ff4feeddffdffffff2feffbf8680fffe17fffffb5284a8affc25457fe0fbfffe7fff7f9c7fe07fc007fffff83f66e9cfff00000000000000554000000000000000003ffffff6801087a777bd1fffffe0e0e90400c00000f00803c0200],
pack [0x3a3a2b98743a03bf940001fbfffffffbffffde7fbaffed7a094066d400400000281f6fff86ff2ffde8000002a102585bf012c28bfd76000e0f7ec19381f0774007fffff83f66fff0000000000220430faa8201005084122104885a004216801087ffffff1fffffe000180302000090f00a93c02a4],
pack [0x80006b9800800800000001fc03fe2dfc009fe01fc0090600fef0376de0dffc006f99a25fffc0fff600000006ad04a8abf025457fa0e5780fa22481f3fff053fff9041047c066000000000ff8000000ffaabffff00000000000001a004216801085a00421e400400000020000010000f00803c0200],
pack [0x8000546700807c000400000000000200000000000000ee81feb01806006000003508921fee3ffff6000000000002585bf012c2ffa068000c800501d001eedbc18904104000eefff0000000000400000fff420100a000240009001a004216801087ffffff04004001e1e55404d4c100f00d23c0348]] [ pack [0x2e0205f030db827fd24921ff],
pack [0x1dfdc00fc0000d83d24923de],
pack [0xd0005cfcf0008bc0c30c1ef],
pack [0x1d0045d03f800dc3e1861000],
pack [0x200000200000000000000e10]])) (inflate 1328 180 (minus hi lo) [ pack [0x19fffd000007df035c081f80000002cc01f5a76fc2166],
pack [0x6785ffe8023fff7bfe9240001ffffffe1268589015ee4],
pack [0x7ffffe8023fdf035c124a001ff80101ec20109015e82],
pack [0x98000017fdc00084016db580000000000195a76fea100],
pack [0x20000000000000001920a601f000180004a501004618],
pack [0x2000000000600000000406000f80100004a400004065],
pack [0x9dfffffffff9fffffe6db59fe007feffffb5a76fea182],
pack [0xffffffffffffffffffffffffffffff7ffffdf77feffff]])); let yx := (inflate 1328 180 (minus hi lo) [ pack [0x87806268d21914a415349e7fe0f8404fbf82080020000],
pack [0x10fff9e3f00010000003ffffdfff],
pack [0xfffffffffffffffffff001e1c000404fbf82000000064],
pack [0x600000000001e3ff801000000000002000],
pack [0x90000000021eab7aabf12001c0052a208440000002000],
pack [0xffffff7ffdc154a555fda01fe00294116980002560182],
pack [0x1806000000114a4146eca601ff843ee124a589017e7f],
pack [0xfe0002e8d23eab5aab925fffffffbd91adbffffff5ffd]]); Veto.mk 1328 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x1fffc,0x1ff03,0x1ffff,0x0],[0x1fff,0x1e000,0x0,0x1ffff],[0xff,0xff,0xfc,0x1ff03],[0x1e003,0x1fff,0x3,0x1fffc],[0x1fffc,0x1ffff,0x0,0x1ffff],[0x0,0x0,0x1fffc,0x1ffff],[0x0,0x1ff00,0x6303,0xff]] [59, 67, 69]) (Trim.mk 199 [[ pack [0x127dc0560f855d87050f85400000526004401000000c462000],
pack [0x1b5fefffff7affff7fff7aeffffba1fce2df5fc00072793c00],
pack [0x12001000000000008000000924040c0004222000000c864000],
pack [0x1b7fffffffffffffffffffeffffffffce6ff7fc0007eff7c00],
pack [0x60000000000000000000000000000000000000000000000000]],[ pack [0x72200000000000000000000249000000104c1652a501b0d908],
pack [0x4400000000000000000001000700007e9d0d8bfff80c867ff],
pack [0x72000000000000000000000000000000002020000000000000],
pack [0x76e00000000000000000001249700007f9fcfeffff81f8ffff],
pack [0x0]]] [ pack [0xdffbb9ffff5ffffffffdfb6dbfff3c7ebdcf8b3ad0180c2f7],
pack [0xdffeffff9effffd7b7aff76dbfff3fffbfdfffffff3f9ffff],
pack [0xdf3de47dffe5e491b9efe761807f3e7f3fddfed080000033e],
pack [0x9bfffffffffbffffffff7f000fe63f819f0200ef7f3f9ffc1],
pack [0x900d0c51ebe5cc461f04206db2421600060303fff91c8e7df],
pack [0x93f2f3b5160817bbe1ff9c000f000380021fffffff3f9ff39],
pack [0xdfe8eb13dfbf1ffbc5ff9d0c30ff3fffbfdffe3fd73f9fcfe],
pack [0x44bfffea9c52b73861deff6dbfff3fffbfdfff3aff3f9fe31],
pack [0xde4d0c5febfe7afffea9536dbf7f3fffa1d0ffffff3f97fff],
pack [0xdffbbba322a9df6e5f14a96dbfff3f7ebfdfffffff2f9ffff],
pack [0x45d757fcf55fe8ddbef37f6dbfff0effbfdffdef7f3f9fdef],
pack [0x45fff7eef5affbffdef3ae6dbff801ffbfdffdcf7f2f97dce],
pack [0xdfffffffffffffffffffff6dbfff3fffbfdfffffff3f9ffff]] [[],[]] [])),
(let baseCode := [ pack [0x592d92d96e2ff91ffffc47fd5ab56aeeefc8af562441e9ff0d443bc3400ef],
pack [0x77bf7bf5fabfffffffff7fff7efdfbffffec6fcf6665fbff6d997fdb665ff],
pack [0x440440402207fc4ffffe93fc0810204447be26078bf341fed6fcd1b5bf347],
pack [0x430430402107fb2ffffdcbfc0810204447379617833841fe04ce118133847],
pack [0x400400402007f80ffffc03fc0810204447000604000041fe0400118100047]]; let ends := pivots (width 243) 31 baseCode; let startsPilot := (width 243) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 243 startsPilot (fun x => ([ pack [0xf0100004078060330],
pack [0xf010000407f0a0088],
pack [0xc010000402e0003b8],
pack [0x3010000407d2c0000],
pack [0x301000040062e03b8],
pack [0x7f220088],
pack [0xc0100004055080000],
pack [0xf01000000070a0088],
pack [0x40070a0008],
pack [0xc0100000003080080],
pack [0x300000040030a0088],
pack [0xf0100004000020088],
pack [0x0]][x]?).getD 0) (groupPaths 5 (width 243) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x1fffff87ffcff7fd57f8aff1]; let hi := pack [0x800011447a88f]; Veto.mk 93 [(inflate 93 74 (lo) [ pack [0xff938c8ccc0000],
pack [0x3ffff0093cc8ce04411],
pack [0xf6c337313b8ee],
pack [0x3ffffffffffffffffff]]),(inflate 93 74 (lo) [ pack [0xf02471513ffffe],
pack [0xffffbfffdbbaee],
pack [0xf0004000244110],
pack [0x3ffff0fffffffffffff]]),(inflate 93 10 (hi &&& lo) [ pack [0x300],
pack [0x1ff],
pack [0x233],
pack [0x0]]),(inflate 93 10 (hi &&& lo) [ pack [0xb9],
pack [0x0],
pack [0x99],
pack [0x3bb]])] (minus hi lo) [[0x0,0x0,0x3f,0x3f],[0x0,0x3f,0x0,0x3f],[0x7,0x0,0x0,0x3f],[0x3f,0x0,0x3f,0x3f],[0x3f,0x3f,0x0,0x3f],[0x38,0x0,0x0,0x3f],[0x0,0x3f,0x3f,0x0]] [45]) (Trim.mk 13 [[ pack [0xbfa],
pack [0x15f0],
pack [0x1e0f],
pack [0x1fff],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] (inflate 13 7 (pack [0x1f5]) [ pack [0x60],
pack [0x7f],
pack [0x7c],
pack [0x3],
pack [0x3],
pack [0x1f],
pack [0x7f],
pack [0x7f],
pack [0x7f],
pack [0x7f],
pack [0x7f],
pack [0x7f],
pack [0x7f],
pack [0x7f]]) [[],[]] [])),
(let baseCode := [ pack [0x6eeeff7b],
pack [0x7fffffff],
pack [0x44447e31],
pack [0x44447e31],
pack [0x44447e31]]; let ends := pivots (width 31) 31 baseCode; let startsPilot := (width 31) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 5 31 startsPilot (fun x => ([ pack [0x1e00],
pack [0x1e00],
pack [0x600],
pack [0x1e00],
pack [0x0],
pack [0x1e00],
pack [0x1800],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 3 (width 31) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0xfa]; let hi := pack [0x0]; Veto.mk 8 [(inflate 8 6 (lo) [ pack [0x0],
pack [0x3f],
pack [0x3f],
pack [0x3f]]),(inflate 8 6 (lo) [ pack [0x3f],
pack [0x0],
pack [0x3f],
pack [0x3f]]),[],[]] (minus hi lo) [] []) (Trim.mk 2 [[ pack [0x0],
pack [0x0],
pack [0x3],
pack [0x3],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x3],
pack [0x0],
pack [0x0],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x0],
pack [0x3],
pack [0x0],
pack [0x3],
pack [0x3],
pack [0x0],
pack [0x3],
pack [0x3],
pack [0x3]] [[],[]] [])),
(let baseCode := [ pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3],
pack [0x3]]; let ends := pivots (width 2) 31 baseCode; let startsPilot := (width 2) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 2 2 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 2) startsPilot baseCode [15, 16, 17, 18, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H0
namespace LaneCover.Pivot.Shores.H0
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 0 43) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H0

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 0 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 11542724608 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 0 43) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H0.gone occ
