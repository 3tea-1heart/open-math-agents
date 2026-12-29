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
namespace LaneCover.Pivot.Shores.H1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0xae9ca75ca95d329ac4ab18354],
pack [0xe248920931c49248573850a38],
pack [0xe64992492dcc964a55b952a76],
pack [0x99b66db6c13369b5a826ad580]]; let ends := pivots (width 100) 15 baseCode; let startsPilot := (width 100) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 100 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 100) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x3ff5bcb7622dc023c0043ea2]; let hi := pack [0x6d2649800609b1f82b410b783]; Veto.mk 99 [(inflate 99 46 (lo) [ pack [0x2d9fffbaebff],
pack [0x2d953f9aeb22],
pack [0x2d953f9aff22],
pack [0x0]]),(inflate 99 46 (lo) [ pack [0x12fbe3e5145d],
pack [0x16efdf657edd],
pack [0x127ae0e57fbe],
pack [0x0]]),(inflate 99 20 (hi &&& lo) [ pack [0x3c4],
pack [0xffc3f],
pack [0xfffc0],
pack [0x0]]),(inflate 99 20 (hi &&& lo) [ pack [0x66039],
pack [0xddffb],
pack [0x223f7],
pack [0x0]])] (minus hi lo) [[0x84f0,0x690e,0xedf6,0x0],[0xffff3,0x0,0x0,0x0],[0xf700e,0x296ff,0xde4ff,0x0],[0xf0bad,0xf96f1,0xe0900,0x0],[0x62101,0xd6901,0x2120f,0x0],[0x7b0f,0xf690e,0xffff1,0x0],[0x996f0,0xf96ff,0x1fff8,0x0]] [4, 58, 59, 65, 66, 68, 73, 76, 77]) (Trim.mk 33 [[ pack [0x1ff7fffff],
pack [0x0],
pack [0x1ff7fffff],
pack [0x1ff7fffff],
pack [0x1ff7fffff]],[ pack [0x1ffffffff],
pack [0x0],
pack [0x1ffffffff],
pack [0x1ffffffff],
pack [0x1ffffffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x158a3468b12c51a0d16258a341a2c4b14682858a162b14691a2d1a2ab1469510c9510c92093a289443272aa99255a28a8a3510c72d49a54e29515144538a5494e2952538a54425162323128b14691a2ca2cb4a],
pack [0x135559666a1aaac8ccd435559199a86aab23e6cd9b26aab2acccacce6aab33ad5d3ad5d76d999d0eb576dc76db7299d26743ad5db5c9372542652a1949509912542644950996b546bbaaa726aab0accdc7dac7],
pack [0x1104106220882082c441104105888220820acc99326208200888088a208211084d1084d24938884421364924927188862211084fbd0db5241241209049049052412414904907259f332a0e02082208898ee3de],
pack [0x1efbee5ddf77df74bbbeefbee9777ddf7dd3070e1c3df7ddf771f773df7ddef7a1ef7a1db11777bbde85b6db124e7779ddeef7a0061249dbedb9df6e76fb6e9dbedba76fb6e426042235f1ddf7ddf770708020]]; let ends := pivots (width 661) 15 baseCode; let startsPilot := (width 661) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 10 661 startsPilot (fun x => ([ pack [0x1e01a00c],
pack [0x1e09a0fd],
pack [0xa09a075],
pack [0x4000080],
pack [0x1e0000d1],
pack [0x100800fd],
pack [0x9a028],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 661) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x4aab3ffdff7de77fbfdd59bfbf5779bfffe6f7e0001fe6b5f14e771ca7a6d0aaf85298fb6f3e3ca5383f4df87cdeffcbb56fda305de77efffe68834c2f81b9]; let hi := pack [0x188cf22883438d8000a98d0200a0000252a0000aa252b18c5718c5a6d266184210d127042c8429b9ff087efefdfb856ffa005fc30e7837e08f4c6f81b7]; Veto.mk 505 [(inflate 505 318 (lo) [ pack [0x6024000000000288000000000000000000000400954560600080fc000000000800000007f0],
pack [0x64a40002c0000288000000000000000000000000000000001080fc000000000c00000007f0],
pack [0x5509584152000000000cc0000040000000000],
pack [0x3fe7721b5b8f193fe59977e7fffd55555b44a05402b8a96a3a8a860f00002030006033887c840002]]),(inflate 505 318 (lo) [ pack [0x3e032081b81180be19807e2faf81f8183c30c201800000000000c0c5026c0c3e01c23e765000009],
pack [0x3f83301b5a0d013f85817787f777fe7fff9ffffffc08a96b8a8abc0c7827c0c3e01c23e76700000d],
pack [0x70020801801808601801622aa801800064e05c0408a96a0a8a960f28fd2030006033ea7e840007],
pack [0x88de4a470e6c01a668818000000000000000001475694457541f087001f0c1f83cc10807bfff0]]),(inflate 505 177 (hi &&& lo) [ pack [0x7ffe00000de043c120a0010c060440083800],
pack [0xfffffffffffe00000000000fffffffffffffffffffff],
pack [0xfffffffffffffffffffffff000038000000180000418],
pack [0x100000000000000000000000000000000000000000000]]),(inflate 505 177 (hi &&& lo) [ pack [0x168f19c4200000000001bc412502006001809b8934d59],
pack [0x1d70f7bbd800000000dfbc3d2d06006cc198bb897dff9],
pack [0x128f08442000000000dfbc7d1f0e001cc0787c00efff8],
pack [0x7ffffffff000000c0f1ff833e07007600006]])] (minus hi lo) [[0xe6423d,0xd8bfe3,0xfebfe3,0x10000],[0x37e0000,0xc00000,0x0,0x0],[0x319400c,0x327401c,0x33f401c,0xc0bfe3],[0x1e3ffff,0x327401c,0x0,0x0],[0x92800,0x182800,0x300ffff,0x0],[0x9fe3,0xbfe3,0xe70000,0x318401c],[0xc02000,0x301ffff,0x3d80004,0x260000]] [2, 4, 48, 50, 58, 61, 64, 68]) (Trim.mk 161 [[ pack [0x1fffffffff6dde0fffffdfffbffff7ffffffeffbf],
pack [0x4000000000000000000000000025284],
pack [0x1fffffffff6dde0fffffdfffbffff7ffffffeffbf],
pack [0x1fffffffffbffe0fffffdfffbffff7ffffffdad7b],
pack [0x1fffffffff2dde0fffffdfffbffff7ffffffcad3b]],[ pack [0x1fffffffffbfffffffffffffffffffffffffdad7b],
pack [0xd2210000000000000000000000352c4],
pack [0x1ffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffff2ddeffffffffffffffffffffffcad3b],
pack [0x1fffffffff2ddeffffffffffffffffffffffcad3b]]] (inflate 161 14 (pack [0xd2210000000000000000000000352c4]) [ pack [0x3fff],
pack [0x3fff],
pack [0x3fe6],
pack [0x3fff],
pack [0x3fff],
pack [0x2fff],
pack [0x3f5b],
pack [0x0],
pack [0x3fff]]) [[],[]] [])),
(let baseCode := [ pack [0x2969932ba6535895d329ac495d329ac492ba65358924a5a9695a713b2b6d5a713b2b6d2b4e27656da569c4ecadb44a92b4e27656dab4e27656da569c4ecadb4ad389d95b6a9326a2b126a2b1249a9a654a24d4b4e2d389d95b6d4b4e2d389d95b69352d38b4e27656da4d4b4e2d389d95b6882a54932bab72dc76a4934b52d38b4e27656db52d38b4e27656dbab72dc76a5dadf5dadf49a5269440aa549a65659e9cdb772a44767293b6ee56b3d39b6ee52459e9cdb7729a99db772b4459e9cdb77296a736729967a736ddcadb659e9cdb77294e992b12e9ca75caa75ca72ea9589488b3d39b6ee54990cd4cd4cc626562631318995894e992b148894e992b14,0xa2ca28ae9ca75ca94595d394eb952cae9ca75ca97db7c574e53ae5488d4ba7174e53ae52925490cae9ca75ca916352e9c5d394eb94a4b1a254934ae9ca75ca94352e9c5d394eb94a4a11a254934a42a65a64ca4d],
pack [0x5bbae5676db6f553b6db7aad3b6db7aada76db6f55b6fef7bd3edf6fb7ef3edf6fb7efa7dbedf6fdf4fb7dbedfbdc9ba7dbedf6fde7dbedf6fdf4fb7dbedfbe9f6fb7dbf7b996fbefbafbefbb6cb932def76ce7db1f6fb7dbf7ce7db1f6fb7dbf7db39f6c7dbedf6fdf6ce7db1f6fb7dbf7b926dc996f77d9f7df76d9e739f6c7dbedf6fdf39f6c7dbedf6fdf77d9f7df777ddbf7ddbedd3b74dc926dc932df4cdb6555db47755db5aaabb6c99b6caabb6b64cdb6555db5eb3555db6774cdb6555db536d95db5d336d95576d5274cdb6555db525b44ea9db76df6c6df6ddb7227539ee99b6caabb68cf59f59f599d549d54eaa755275525b44ea8eed25b44ea8,0xfb6fb69db76df6d9b6d3b6edbedb369db76df6d9355594edbb6fb6cccce76d8edbb6fb6a937dbd59db76df6d99b339db63b6edbedaa4d9d36d2d99db76df6d9b339db63b6edbedaa4d99d36d2d9fd592eeb95dd6],
pack [0x1920c121008040108040200908040200921008040124b4a52908040202a708040202a72100804054e42010080a9d0992100804054e100804054e42010080a9c8402010153a19220821a20821a49a1b254e64c21008402010153c210084020101539308402100804054e4c21008402010153a1a650d92b110441043493cf08402100804054f08402100804054f1104410434104dc104dc907241d0da650db2564440104100166410012082000888020820024c44010410018f10410006644401041001100410019110041040020e44401041001240248004010040100401004024070cc888020820029c78c78c7890049004802401240124024802cc924024802,0xb24b24840100400124908020080024840100400110410420080200099c210042008020010650d848401004001327084010802008004193064049084010040012708401080200800419330640490b009248304904],
pack [0xe5c33ebeff7fbf9f7fbfdfc9f7fbfdfc93eff7fbf924c739c9f7fbfdf949f7fbfdf9493eff7fbf2927dfeff7e5261653eff7fbf293eff7fbf2927dfeff7e524fbfdfefca4c26bdf7dc3df7dc248c24d64224bdeff7bfdfefca4bdeff7bfdfefca492f7bfdeff7fbf2924bdeff7bfdfefca4c2596126b2eefbbefb849042f7bfdeff7fbf292f7bfdeff7fbf292eefbbefb87ee927ee9249e1278612596124d647bbfefbeffa447eff93f7dff6f77fdf7dff247bbfefbeff900dfbeffb447bbfefbeff9effbeff91eeffbefbfedb47bbfefbeff9dbfdb7f7bfeffbfeffbfeffbcdbf8e88f77fdf7dff48806806806efe76fe77f3bf9dbf9dbfdb7f4889dbfdb7f4,0xc38c38fbfeffbfedc71f7fdff7fdb8fbfeffbfedefbee7dff7fdff688bdeffbdff7fdff6da6127afbfeffbfed1c2f7bfef7fdff7fdb6e1e271b6efbfeffbfedc2f7bfef7fdff7fdb6e11e271b6ec1f6d70cfae1b]]; let ends := pivots (width 2720) 15 baseCode; let startsPilot := (width 2720) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2720 startsPilot (fun x => ([ pack [0x7b46dbd7fcb7f95953666dd83ffda6b299c0e],
pack [0x7b46dbd7fcb7f95953fe6dde3ffda6b29bc0e],
pack [0x2142cbc3d4975848536e0cda37dc268282c02],
pack [0xa0411d5c83321110390611c0ee180001800c],
pack [0x7b46dbd7fcb7f1004300240036c180001800c],
pack [0x5006d00220a480000098481e0905a6b29bc0e],
pack [0x95950fe6dc6093826b003402],
pack [0x7b400a143c00f859107e01c6003c003281800],
pack [0x8000000000000000000]][x]?).getD 0) (groupPaths 7 (width 2720) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0x7fff070c0c7fc307063e3181cc00070e0c7fe2073838beff170c0e7fea05c3838bfffbfc18b839fc803970717ffff7ffbfff7ffefffdff842082208110808841fffe0a0100c0010000c2600034b00034b008140300000803098000d2c000d2c0000000000d0440f10100806000c00000309850001a58500034b0200068ca519000006899900000693098820d1068c00d737fdff30860407802084041c0b8087c211adc2000fe05c0000000c008102f0844a10500000000000001abe1042c8fdfbf7800800000100010000200]; let hi := pack [0x9800008020180040000010009830008019a8400241008800008011d20c00240004020040020274c0800480000800000080000000005ad855585a885c542e00011d8e070ff9e3070d9621c34a21c34c703b1c3fe60f1c3650870d28c70d238e3b98c773fbbf0e0ec76307bf3c78f183672300c126a031814cd98c173de868f00304626801e302c56469a2ec06ff80ac80200cef0982876d3401803603300388c000000001b018036e653b406090e03012408d3802f000dc1f401ce110500000076e10a9cfc31dc32bb865]; let ij := (mergePlanes (inflate 1631 534 (minus lo hi) [ pack [0x3fffff3fff3ff3fc00ffc7ffff81fffe150fffff3fffc20a1fffffffffffffffffffffffff1c71f8e38cfff8f8f8fcfc7e3fff864321fff3f87ff3ffe3fffffc3fffff],
pack [0x50000000000000a000000000000000000000000000000000000000000000c0000000002412000000000000000000000000000],
pack [0x50000000000000a000000000000000000000000000000000000000000000c0000000002412000000000000000000000000000],
pack [0x3ffffffffffffffffffffffffffffffffafffffffffffff5fffffffffffffffffffffffffffffffffffffffffffff3fffffffffdbedfffffffffffffffffffffffffff],
pack [0x6c88fcd9bd9ecffff9fbfdf9fff7cefffffbe7fc51ffdffff7c403b0b4403b0b5b6c6c6c0e38e071c7300070707130783c000fcbe5e4a1c1f89ac001c07d5afc00000],
pack [0x2e9d6cd578d78ff3ff7e3ffffcff57e3d0fa7bf9eade7af1f4f6eafabb2adaabb36daeaabffbefffdf731f9f7777ff3f9ffffffffffe4a1c1f89ac001c07d5afc00000],
pack [0x4083c883c86c9fff93bd1593fe2c8fefffae4fc513fdffff5c000100440110049240447ffbefffdf731f9f7777ff3f9fffffffffff6a3c3fa9fd435e47f5efd5aaaf],
pack [0x11221022042010000000400000008010000000001020000000011504449124444800111100041000208c00000808000000000000000095c3c05602bca1b80a102a5550]]) (inflate 1631 517 (minus hi lo) [ pack [0x1c98280163048c726405a0000000000000478329c2802c3800000c6cf03e18b81e2081f9b95033003bce64a3e3c5021e380c0c30fe000c81ffc0047f277800000],
pack [0x1dcf839c1e7079ff3e795a3c0c3704f0a00c78329c2802c3800000f6fc7fe7fe1fe7f67d9e001b479e3ce0243dfff021e380c0c30fe000c81ffc0067fe7f800008],
pack [0x23000100040010000000000000000000000000000000000000001000300180180180982619fe030618306ffc00000581c7031000000e000000000a0058870701c],
pack [0x0],
pack [0x1dffbfedffb7ff7fffbfdfff9fffcfb9f4ac793a9ca928cb8e5194fe7fffffffffff9fe7f9f75f7fffffff7ebfff0ffe7f7ffffff01ffffffffffff80d887fffff],
pack [0x23000100040010000042043f3c8fb0f5ffb87cd63d7fd3cffffff490000000000000000000ae48000000091c00008466340090080109c00000210980000484e13],
pack [0x10400200080000c182858078903807038807288380e03881c070f6000000000000000000001b000000000000000001e38000000980000000000005c214000000],
pack [0x1dcfbfedffb7feff3e795a3c042704f0a00478121c2802c300000000fffffffffffffffffff5007fffffff6e3ffff7b81c3ff6ff766f63fffffdef623debb7b1ec]])); let yx := (inflate 1631 517 (minus hi lo) [ pack [0x230400200080000c187a780000000000008000000000000800001400080180060180180604ae00860430091c00002181cb4321040046120e000c4216ded32308c],
pack [0x1dcfbfedffb7feffffffff80000000000000000000000000000000000000000000000000000000000000000000000fffff7ffffffffffff7efd7ffffffffffffff],
pack [0x1dcfbfedffb7fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000030000c001e000c000540141e067800000],
pack [0x230401200480100000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000008102800000000000000],
pack [0x1cc7919c8e56393fdfbebdcffbdbfb5f5ff39fedefd7ff7c7fffffbf000c600006602208803fff81800c0091f0180ce7f3480d208ff89e0c102b19dff377dcdf37],
pack [0x11083e7971e5c7c92a6848000000000000000000000000000000000000801800601801806075000860430000000005b81c3b342c300b621f73292b40018035b164],
pack [0xcc781948e52393f1e18180c00030050000018000c00024000000000008c780066782388e0750009e04f0000301803b81c37321c7007613bf328e7600d8833b0ec],
pack [0x230400200080000c186a5c3fbd8fb0f5ffb87ede3d7fd3cffffffff0000000000000000000aff80000019ffc0000847e3c0c9c38ff09cc00cd6109ff277c84e13]]); Veto.mk 1631 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xffc,0xf03,0xfff,0x0],[0x3fc,0xf00,0x0,0x0],[0xf03,0xfc,0xfc,0xf03],[0xf3f,0xfc,0x0,0x0],[0x2,0x2,0x3,0x0],[0x1,0x3,0xffc,0x0],[0xffe,0x3,0xf00,0xfc]] [50, 68]) (let caps := (lookup2 568 1 21 5 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x6],
pack [0x4],
pack [0x4],
pack [0x13],
pack [0x0],
pack [0x9],
pack [0xd],
pack [0xd],
pack [0x12],
pack [0x0]] [ pack [0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a91a45c3007000000000]] [ pack [0xc0618],
pack [0x18118],
pack [0x1]]); Trim.mk 568 [caps.take 5,caps.drop 5] (inflate 568 21 (pack [0x1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a91a45c3007000000000]) [ pack [0x1fffff],
pack [0x1fffff],
pack [0x1e1e14],
pack [0x1fffff],
pack [0x1fffff],
pack [0xfffff],
pack [0x1c66ea],
pack [0x3fff9],
pack [0x1c0007],
pack [0x1fffff]]) [[],[]] [])),
(let baseCode := [ pack [0xad292a44a925d4b2954aa94a955556d4e96a94e97454a95552d29129524b54a52b4aa4a952952aaac51c4891c4912a54ad6a94e96ad54ba4952aa24514489144912254a5a952515228a3890a91247122471244a94a94aaa8914512245124489954a245144891449122552a94e54954cb1268b14691a2e254a52a52a5909aa5294a54954ba4e93213213a91908b211294ab5296a5294a8a94a552960694aa44a55694aa4ea5962510c58a348d16b128862c51a468b562510c58a348d16c51a886516358a3458a358d16b552c95894431628d2345aa86468b62510c58a348d16c4a218b14691a2d894431628d2345a952b54a592a552d2129642aa5094b4a96422,0x638a34a2c6b1468b146b1a2f2aa9c215884856d4a52a554a4e10ad2949ca6949d2949ca6949d4a52534a4e8b1451a2c51a468b894a54aa54a54892389123892254c4a54a94a4a529296a56a54a4a52929484caa2c51468b14691a2d4a95959594949485529eab5ad9f554e8b1451a2c51a468b5458a28d1628d2345ab5395a9da94a54aab534e532b4a72b53a531a2d2729c68b49d56a48555b2994aa929c68b49d294a54aab1044aaa96a56a54a4a529294e9ea756d4f5694ea74a529a994ee6f6755a92156a48555ba9d4b52aaaa55a994ec666ba94a552aac4112aaa5dabedd2ab1556258e34aac4b1c68b1c691aaf6d4a4a5255542aaeaed6aa554d552aa,0x4a50a50ad2d2535252a95a954a14a5292a52546a2491c5298d1692ad490aa10a10a92921294a5a92956ad4aa10a129495145292d448228a531a2d255882254a5568a2a28d44328b1ac51a2c51ac68b16a316d8b31345556a95af5ad52ab4515146a219458d628d1628d63458b56a95ad0934c45568a2a28d44328b1ac51a2c51ac68b14a56ad5ad8b313452b458e28d1628d6345d4e5656565694924749ca6549d4a6d4ed4ed4e56a74a5545891638a34a2c6b1468b146b1a2f2aa9ca938c5a4ea949cad1638a3458a358d175395a9d2949ca6949d4a93a4a6949d2949ca6949d4a51628a3458a348d171294aa9208a1594c215949494a94da95a95555545891,0x158e348d56ab5589638d1638d2355ad56258e3458e348d56ad2d24114d56258e3458e348d56a176aadab67aaab52ad56258e3458e348d56a92924114ac51a468b55aac4b1c68b1c691aad4aed55b56cf5556a55490a92d4a55a5a96345a95555555555555555294a94a5568b1516358a34a2c6b1468b146b1a2e252956b1a2d294a9494944a31a2d2528a531a2d255a9269529],
pack [0xaf39eb77af3df529f77baf7af7777270af7af4af7d4faf7772f2ddef5e7bd7bdebcebcef5ef5eeeec71d4f95d4f53b54ef7af4af7af57bedf5eeae551d4f95d4d53b57bdef5e5572a8e3a9db95e575365753d4ed7af7bbab954753e575354ed9dcae551d4f95d4d53b5d3af4bd79dcdb536fb5d6d5bbe25cbdebd2bdf5bebdef7bd79d7bedfb7eb7eb7ebbf5d7ebbef7bbdef7bdef7bcef7bddef756f4eb77bdd79cebcfa94c1c52bcaaa7a99a20e295e5553d4cd741c52bcaaa7a99a820e295b32bcaaa7caaa7a99a3ddefb30714af2aa9ea66ba55d4ed41c52bcaaa7a99a838a579554f53350714af2aa9ea668f469c7bdf67ddef3def7d67bdef7bcef7d75,0x2baaa766579554f9554f53376aadce97851a5eb4eb7a7d7a6e74bf6f4dd6ef4df6f4dd6ef4df56f6b77a6f995d553e5553d4cda9d6f4faf4edcaf2ba9f2ba9ea76d4ef4fbdbdef6f7b7a77a7dbdef6f7bdadd6e655554f9554d533556adadadadadadadd5bd8538d57556f9955553e555354cd5ccaaaa9f2aa9aa66aad3ade9d69d6f4fbbb7deb75b5a75bd3ef753b5375bd4ed4df76e4eb3df5badefb5bd4ed4dd69d6f4fbb726b9efb7a77a7dbdef6f7bdfbf6fb6b4fb6b4fa7def7bdbadeacf77ddb93acee4eb3dfdbedad3efbef7dbadeacf6fdb5a7d3eedc9ae7bef7ddefb5b95372bcaea76e5795d4d95d4f53b7efdbdedef3cc679d814f66cf49f33bb,0x4a70a70b7372f3b2b3af56974e15e5e92bd25c7631aac739adde92efdbd6670a70b7372f397a5d959d7ab4ba70af2f4971c5e92ec63558e735bbd25dfb75cfbd3598b662f14ad995e5553e5553d4cd17abdefef7f6ebdd5af5efdeb3e9acc5b3178a56ccaf2aa9f2aa9ea668dd5af56fef7dbeb3598b662f14ad995e5553e5553d4cd1bbd5af56fef7f6eb5bccaeaa9f2aa9ea66d4eb6b6b6b7bdc6ab4dd6e74df56eb4eb4eb4eb7a7decdccaf32baaa766579554f9554f53376aadce9b851a6faf4dd6f32baaa7caaa7a99b53ade9f6f4dd6ef4df4e9bed6ef4df6f4dd6ef4df56f32baaa7caaa7a99b53adefb8d5697adce97adadadeadd69d69f7dcdccaf3,0x1caea7a9dabadcaf2ba9f2ba9ea76ab72bcaea7caea7a9dab73735bbcb72bcaea7caea7a9daaf5638d6355bbaad2eb72bcaea7caea7a9dab73735bbce5753d4ed5d6e5795d4f95d4f53b55eac71ac6ab7755a5df97b72b4af6e5696a76aadddd7777777777772f4b97a535995b32bcaaa766579554f9554f53362559d7b5bbd2aceacacac56353b52558e735bbd25dda5b2f2f],
pack [0x34638d8934714720c46234634444434930634930514634444747624c68e318318d18c18c68c68888aaaa904aa92a4c268c6349306349828cc688992aaa904aa92a4c1a318c68ccc9555552064a92aa492aa4a930634622264aaaa412aa4a930511992aaa904aa92a4c11a30931a311b6adb06aab2acc9cb1c18d25c14798c18c631831828ca328f28f28f103820718c6231886210c63acc631188624868d89311a318c1a390552a502514952212a9528128a4a9104552a50251495220aaa95280895251492514952213110a3154a9409452548823682930552a50251495220aa54a04a292a44154a940945254884c60d2421463118c724c51e221924318840e0,0x955148112a4a2924a292a442dc76e9bbd496ef097064b184b74ddc7096e0f096c7096e0f096c60c70784b644aa8a4128a4a91072e0c9634de325495520955254987df4de31c18c7063a6fa6f1c18c70631c1e0912aa2904a292a44260c1c1c1c1c1c1d118381515624e3b644aa8a4128a4a910922554520945254884c25c192e12e0c96220717078384b83258c6a4425b83a91096c4486c111783c18e383a91096e12e0c9622434188e3a6fa6f1c18c7063162c0e07096070964b18c6303c1c2093b1121b04486c11170381c258e38c703c1c209370384b258890d06238c101278c64a8c9525548192a4aa924aa92a4c2a71c18e0c71e8e3815440e1c96c7a22,0x93493492424342030234612469268612cc259140aac4946356252c890d823493492424342184901811a3092349343096451612c81558928c6ac4a59121a0c4210c4551154a94044a928a4928a4a9109a3524892140411183c6890c1108622a88aa54a02254945249452548849183460892101410c4551154a94044a928a4928a4a910922183460892140418322554520945254883970707070631ab12dee0f4dec60f097097097064b18c322548955148112a4a2924a292a442dc76e9bdd496f63096e0c8955148251495220e5c192c7096e0f096c69bd8e0f096c7096e0f096c60c8955148251495220e5c18e35625bbc1e9bbc1c1c18c1e12e12c71c322548,0x1255485261223254955209552549848c952554825549526124242ed588c9525548255495261344d5561599224c2488c952554825549526124242ed5892aa4293091192a4aa904aa92a4c2689aaac2b32449849161a24309344861254884c1112444444444444309218490c44a889525148112a4a2924a292a44149811a2ac4a4c08c0c0c160aa44259828c6ac4a59100920430],
pack [0x38210eee382100de844238438444478dfc438dfc40b438444383bb8870421e210e08f08870870888fdf7fdff7fdff7b708438dfc438de2028708f7fdf7fdff7fdff79c2108707bbfefbeffbdff7fdff7fdff7fde4384223dff7dff7fdff7fde910f7fdf7fdff7fdff791c3cde1c110edf6dddf7ddf7736d0f10e36f10050f108421e11e20280a00a00a00d447a88d0842210c431884230842110c5b8c70eee211c108f0806f7efffeffffefffdbf7fff7ffff7ffe47efffeffffefffcfdf7fff7ffeffffeffffefffda11880dfbfffbffffbfff23bf7fde7efffeffffefffcfdfffdffffdfff9fbfffbffffbfff6878e363101a11082b88401a315c6208c511e,0xfefffefffdffffdffffdfff9b6db712cfae4b3cdbc26d1e6db89643cdb783cdb43cdb783cdb47843c1e6dbfff7fff7ffff7ffedb784da3893effbfeffbfeffbfef29389210f0843c21c49c490f0843c210f078fffdfffdffffdfffb78f0f0f0f0f0f0e11e0a2adfbb9b6dbfff7fff7ffff7ffedfffbfffbffffbfff6f36f09b79b784da23c10bc1e1e6de136843ff7b6de0ffdedb445093ed09e0f0821e0ffdedb79b784da2284be6821c49c490f0843c210a1783c3cdbc3cda6d08421e0f07d724d11424fb5093ed09e0f0f36820841e0f07d7259e1e6d3688a12f9a087eee497bdff7bfeffbfef7fdff7fdff7fdff79490f08784107020a2ab78304db41c22,0xdf8df8df878787c7c63879bc71bf0f9b7f36f0f87f770c21fbb9b78a127db8df8df8787863e6fe3e31c3cde38df87cdbc30f9b7f0feee1843f7736f1425f3631fbffefffbfffbfff7ffff7ffff7ffedc3eb8b5c6bfbd11e3070a13ed8fdfff7ffdfffdfffbffffbffffbfff6e1e3878b5c6febdfbffefffbfffbfff7ffff7ffff7ffedc31e3878b5c6bfbde1fffbfffbffffbfff6dbc3c3c3c210fddc937838934783cdbcdbcdbc26d087efffbffefffefffdffffdffffdfff9b6db7126fae49a3cdb787ffefffeffffefffdb6f09b43cdb783cdb471268783cdb43cdb783cdb4787ffefffeffffefffdb6f0821fbb92cf0712cf0f0f08f079b79b4107efffbf,0x1ffbfeffbda3effbfeffbfeffbfef6fbfeffbfeffbfeffbdb8787b661fbfeffbfeffbfeffbdb87befbbeee226f378fbfeffbfeffbfeffbdb8787b661ffdff7fded1f7fdff7fdff7fdff7b70f7df77ddc44de6f183c387cdf870f9bffef6f11134444444444447cde3e6ffbfff7ffeffffefffdffffdffffdfffbefe31c3f7737f18f1f1f0f87ff7b6fe1843f7736f1636df47c]]; let ends := pivots (width 7317) 15 baseCode; let startsPilot := (width 7317) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 7317 startsPilot (fun x => ([ pack [0x275aeadedefffe74ffe6b4ffcdda7ffdc4aad6ff7fcd756adf7fcf955e7bfffebfbcff9ffe7ff3fc7fff9fffcbf7effa8b80ff3feceed7de6defefffd66ffeff27a0c3fbf],
pack [0x275eeafffffffeffeb7ffffffffffffdffbefeff9fdf6b9fdff3dffeb97bffffbfc4ff7f5fe7ffffffefffdffbfff7dfffff7df9fefff71f6f6f777f7ffbfff927a1fdcf8],
pack [0x60e0af1ffd7e6ff7f9fef7fc1fe1d65db347c0fe0de1fffd57f07dfff7bffffa3fc1fe1fedfe7ff83ffb96f9bfff70a8fec70cf0eef81036e6cb0f9c6f02f3f0720f08df],
pack [0x205ec0773fbaf88fb5e0fc94be77e7b8289eaaf57f077f7f8f8cd8fff711fcff1c78e3befdbc78fcfcb667f1e3c628f550598f76501936dc0387dfe6f9bddac623813e767],
pack [0x706e03b70db3effffe7fdffcffefffdffbefef77f077f7fd77f07dfff7bfffebfbcfdb6f4dda000f4b2396a883768f5f47f8ff67e1ff6df0b87fffefdfddac623813f777],
pack [0x215a2adc85ed5e740b7917e3f38bf8fdf78a540081122a950080116aa12000010040264a0902cfff0c04400733c85fffff7fffff927121c522a09a80a99645ff27a13ffff],
pack [0x200c08612100000000180a00300500003b1428089ddc21808883dda0103003240004b74b0f22ff272f4fce97f008df2afb93f209fa9274496ce900170a02a13924a1cfb88],
pack [0x2750ea8eca7fa08bd49f432a7e21a290042082ffe2d954ea5ffcda354e4a9001bff04875a3f91c030351c6a0701e950f24a605b0a4e4c396656a6f09374f75290020c0000],
pack [0x600c00a400014400846a0140d5015000020800800c000000800c00000012492000800c103201c93d3e9f7d8782120900b006000806001000000000000000040040000000],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 7317) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0xb6fbffc1ff83dfaefbffc1ff16df7ff1220024fefff7f107bf5c56fdc56ff97bf5e705fc0f7eb8ad97bf5e705ff715bff120d026100000c50000000000000003fdffdfffc7f7ffef1ffff5e21fb383bebf35ddcf6f836ed77fe4f7f885706ef97bd843efcecf760c04200000000daf6efdd5dfc9ef005401000000005b9b778115c21c00000000000006ef3800008400000000f04010e00000007afdfcf700001000000001b7ddaeff8bded97bfdadbd3efdfef142242020a02ade83443fef7c00000000000008440000000000000000000200000000000000000189600000000000048000211000000058000000000000000000000010002200004048200004,0x400006030030000000000000001c000a40490180c00c000000000000000700001480926800001c000000000025d7d1f7ae834002fbc15fde2da2b62dbaffc0000001c2800000000000000031b416ce0bff7fd70000e3c000000006df7fff6dbeff7fc09bfbfdfffb6df7fbffa00000700000000000975d068009f7827e8fbd7f78b68ad80000001c2800000000000000031b415ce0be2dbafffdfc097fb6df7fbfff6dbeff7ff5feff7fc00071e0000000036fbff100000000000000000000049fcdfe6f10012737f9bfcbf470801c0000000000baf47debe8fbd72f7df7f037fe0003810000000037000c08000000162dbaffc5b75fffbc3dfae2dbeffde3c1,0x1c702000370783ae0400000000d1d338100000002fb9f0e1e1c74200000000de610020007fefc64ee040000000bee7c38e3810001b87079d08000000037980208001ffbfee7deff9f7bffc41beffffff8adf8ad81f07c00e840000000000000001b79f2ff83fefe7efcfe7fe20db7dfff07ff7ffe2b601a46fbbbfbf3e5fbf91bee2b6c5b6ffdefc0fff83ffbff00d237dddfc56fdf9f2fdfc8df716dbff8adbf7bf03ffe0ffeffc001830030000000000000000320404900001]; let hi := pack [0x9000000007c000100000000c000000ec0fe0b0000000ef840a001000000068000188a03f081400268000188a00000000ed80059ed38702800006000000000fc00000000000800000000001ce00c70010000223010649128000b00073a8f800280039c00113009e3719f000700000000022a001600ff2bee3c0004902400807eca3da339e009f79f86480047f9ff78e00000010fb7ed0600804480000000fe37cf8e0380064822000014010000005202c002000c3dd15f0b5f802170b9c000029e2200180007e6228470000e7958002000101e01780010f030000002068880060001880602088801800001ee6211c00043d4c0030000e199c001a79c001734e0,0x1bf9d98cc00c06006300630000a187d03eb6e6633003018018c018c000284f0fa07d6d81fe07c0070000e001ca000200016001bd0022a00180404980400033c1e07c30001800060001c003c64a293114000000c03e1800000e0018200000024000003164000000001200000007f81f001c000380072802c0037600458010000006010126781e07c30001800060001c003c64a2a311418040000003168001200000000240000000000000301f0c000007000c1000007f1c0e07c0000000007fc16000000007f05800000030000f4700070380e00000008000010000c00208004801f8f860e0701c0000f180060c0600018040003008000003c000180000021800,0x1c00008f81c003071c070000e0c0003180c000002081e00001871c00000001ec4800000003830000c6030000008200000e0000460180061c001c0000062da00000000000000000000030000000000712071266018020030181071820e3000040800c00600000000201001800480000c0000001c480c409000000001800002401c49384900010180000000400062048000038900000c00001200e124007124004060001800100273a64c00c18018c018c0000f8593eb6dbc1c]; let ij := (mergePlanes (inflate 5584 2241 (minus lo hi) (lookup2 2241 3 865 15 [ pack [0x5],
pack [0x0],
pack [0x0],
pack [0x7],
pack [0x6],
pack [0x6],
pack [0x6],
pack [0x1]] [ pack [0x2d00],
pack [0x3a7f],
pack [0x2800],
pack [0x57ff],
pack [0x643a],
pack [0x9ec],
pack [0x6f9c],
pack [0x3]] [ pack [0x7c93fef3e7db0751d7fffd79fc9261f30f1e3feaf0f2427ffe3adaff0f1e7f24eb0eaea8787f1e484fffed7f8475e3cfe49d61d50875787f1e484ffffffffffffffff8e3b463cd00686baebcc9fd528272079ff5d327f57464265e8c927f5746427f8e3cd00768c686bafeaa423af30e40a7f5746493faba3213e7a3249ff5d30f18c631c711c421ff9ced18ed18e87f2493fefeebcc9d79878283ceba64ffd5d1c909d079e8e49275d30e63e23e2083ceba7593d1e209d079d7a3c423a758738f8780f00061fffd11c92ce1fc83f99fce15fc933930ff20c99c8ff9ffddf24fc99c9ff3e47ffc84cbf3649ced47f219c9e6464fffffffffff9f30c8ffffffff,0x1febfff7ffbfd0fffdefcc87ffdfe87fd7ffef7e643fdf24f],
pack [0x3a49fd7151daba0e83fffab8e6492071070e1fd57079291fffd0287f07ee3892210405503fbf0f2523ffd43f83a0fdc7124420aa07a03fbf0f2523ffffffffffffffffe3f467fd02e8d5055c24faa00109538fead093eab412900e82493eab41291ffe3fd04fe8ce8d507d50011570a12a03eab41249f55a0948e3a0924fead0a318c631c701c063fffcfd19fd19e8fe9249fd7c55c24ab850fc81c55a127faad0a4a41038e852492ad0a063e03e02fdf41fa049fee1f41fbe83fdc3d5fa050ffffffffff063ffffe0249ce1fe0ff91ca3e0e64894ffff9ca79a7fd447acf927644a7ffff3fffe63fbef124a2a839944a7e53d3fffffffffff9ff0a0ffffffff,0x1fd1ffebff1fd07ffae6a251ff8fe83fa3ffd735128fce927]] [ pack [0x1c43c438d90e308e091023879523a0a2fc1fc6740005140815b4e5b8db2a88538a834000cf799b0327600140a69180b4b54b4001450c392d2d0a169bab6000050507d020990682d02b6d6855a45a68815400058fe33ffb1d4fffffe84b51fbff5f53ffffffffffef233ffffff],
pack [0x78070002e01cb004ae3c0212dc503e00f8c2300001f0200a0861404080752199612eab008600fc109fef67a6eeee7475477fcf7d8dde1d1dcbcec888071fbdbd87f1e6eef6b9df2f6e73d5bbdbabfb305d5d0d800293040c28804848000882120355d05555bb43200000000],
pack [0x1fbbbb366fefcc3666ffdfb983cb2e5400e73987bb72a6ea84f704bb1baa275c12ec6eabf9e7ecffd9e00140a40000141541400145080005050a02888000e00505040e18000280502940000000000000030000000000000000000000000000000000000000000000000000000],
pack [0x14501c000000000000e0000a1c00e000005070038000000000000000000080480000080880800082100002020401001000e00202080e18000100201088401ce00e3800030007800300000001065400020180010000800a800044a0030600000]])) (inflate 5584 1208 (minus hi lo) (lookup2 1208 7 372 29 [ pack [0x45],
pack [0x4f],
pack [0x6c],
pack [0x0],
pack [0x0],
pack [0x3f],
pack [0x0],
pack [0x7f]] [ pack [0x580303b],
pack [0x132c3479],
pack [0x7e30292],
pack [0x0],
pack [0xe373cdc],
pack [0x7c35d06],
pack [0x1795bd20],
pack [0x82802db]] [ pack [0xf38470c30f7ffc6187820003ff980300c313ffff4dfffccdf79fdc678464103f401de19e1ff7ffbc33c3fc408081f1c907094cf0639f3883f1ff1affffffffbeffc18e7ceffbffbe3f9ee3f9e679fcfc749e3af1f3cd3f6ddbf3cffd307d5fff8ee73974ff83e017787e1d7b8e0203e100602520039bb0e07fec707e40c0f4007841fc9ef3ffbffffffffffff9ffff9fffffffffffffff],
pack [0xf00c000000c003000786010fff81ccf3cfdfff3f7dfffcfdf7ffc060047c103f001c01801f1820003003fc608081f00900035c00fe000001fffd0240f8040003a003f800000701bfff9003e100407c1c008e07f030c36df9dff20377b03dec0f80e13847f773f817ee7f9fc601820fff1fe0d5e10996f3e0fc1c71ffcfc1fc007e7787e8beb5ffc33df37fff19ce33f7ffffcff9ffdbff],
pack [0xf00c000000c0000007860007ff800000c333ff3fcffffccfff9fc0600440003f001c01801f1000003003fc400081f1c900035c00661c0001831d0240f8e40003a0019870000701b0639003e100407ffff38fffffffff6df9dff20375303d4c0f80d81e44f063f017807f1fff8f03f3e1e17f141ef00000ff7feffe7c30fffffc7c659a4ee9507fff3df07354e033f39e1d413f3fffc01f]] [ pack [0xb1001360fe01f427c9c399e0fc3fc720008e40011cffe7f3a804fde00bfdf011c3f8300c0e233ec4b3fe09884ffbd],
pack [0xf10f93ffa7f01f27c81f879c00f847a8df8f43ef1e8000002fba01fdf402f1150514c07064dcc900019a00000ffff],
pack [0x4c326fa4a6403fde363c6e1f07c0805121018eff0400180fd0e6fc01cc0070103aea350d150ae844b26009884f9ad],
pack [0xdef1ba7b014de3620100008017f2601ff72eefb8000038006fe020c3d0000000000000a2016800000000000000],
pack [0xb000000058000b01c0206803c7c0800000000001068000000711021e20100eeac0080000000320000006000000000]]))); let yx := (inflate 5584 1208 (minus hi lo) (lookup2 1208 15 223 19 [ pack [0x5600],
pack [0x7cf6],
pack [0x13bf],
pack [0x0],
pack [0x194],
pack [0x36ea],
pack [0x6384],
pack [0x1c5a]] [ pack [0x729c2],
pack [0x2ffd],
pack [0x2b203],
pack [0x54404],
pack [0x6e93d],
pack [0x4415b],
pack [0x44148],
pack [0x3bea6]] [ pack [0xfc0f810c3cf8c0861fe7c607ffe1fcf3cfffff3ffffffcffffffed999f3ede3f971e66667fc5bc4ccccfff16f081f1c900035c00661c0001831d0240f8e40003a0019870000701b0639003e1004063e3f381ff8fcf3f6dd8d6f20377800de00780193e47071e10e86d80f03fff0c7cfffe998bbf35f6c08783ff8301703e0fff859a7ff7fd7fc03ce00300a8ff3dcc69a6be3afe001be0],
pack [0x3f07ef3cf3ff079e01838c0001e033fcc1c1f3000ff80f000701f87ff3ed2c31161fe1fffcdbdbfc3ff1f369681f00900035c0066000001831d0240f8040003a0019800000701b0639003e1004060000380078000036dd8d6f20375000d400780193847f73de0ffedffeff98e0f8f1e1ffebfb9f7f6f078fff07d7f40f1f31c79fffdbff7fffffcfd037caffffdcc19e2bff0e7fbdbef],
pack [0xc03810c3c38cf861861c7380061fcf3fcfc1ff0b2ff83f20bf02df99fffff03ff8267e67ff7fe4cfccf1fdff8000000000318000600000003000000000000018000180000060000601000010040000003800180000360180002000100004000001938472ffc0f029385ef39fef3f70ae17f705efb893f7ffff3ffffffff83ffebddf9bee7ffc2fffffffffffffffffffbfff5e60cbff2],
pack [0xc38c0000000000000000033cc1c1f3000ff80f000700060047c1000000001801910380030030440800e0fc06003183307fc001803e0000707e0600180cc1ff0006600007c100001004003e3f3c1f98fcf3f6018000200038300e0c0601ffe47d71de0fd6dfae0f9fe0dfc1efedfafbff7f6f01f83f38f03703e73ff91fafdb7f7f5fd3f20f30ffbfffdf3effbfef5e7f75bfd]] [ pack [0x13107fffc6ff6027ff00e011f80fff97bc1f0700ffcdff],
pack [0xc9fc3f820e380003f00804700e7e19ff87234bbc33f070cc18fed],
pack [0x1310400006001f98e7ff1ffffff234fbff00380c3e4012],
pack [0xc940280131040003e009f801800e000000dcb2c40c6c0f3003181],
pack [0x4004000000001000020000000000000000000000000000000]])); Veto.mk 5584 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [] []) (let caps := (lookup2 2135 3 195 5 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x11],
pack [0x5],
pack [0x4],
pack [0x17],
pack [0x0],
pack [0x1c],
pack [0x0],
pack [0xc],
pack [0x1c],
pack [0x8]] [ pack [0xaa3ff28100c1bf2011ff62040aa3fe080bff2806041bf2101888a3ffff1a0a30518065e042085efa478403df447840afffcc582582054e8fb5bfff800000000022d4ffff800000000022b537fff0c00220d5782cbd6ffffc0828002800441c17fe0000000c984bfff86001106f05aa5effffe0414001400220e166448ff8000000377ffffc0010040ddb776cbfff8600883aaa807f8c00103ffec00101b58ad040405bb8ebb43a83bf07ffe00008000804083340d20003e000c00c06110002460000100c1300040c0401024f8c0001111e8b41ffc0000007c800007f00000007ffe0000000000edffc0014447e207f8845001f8008203fc0008002fd7752ee2d,0x7fc1017f8c4081bff62040],
pack [0xa300029982c4003012007a952a30010e88002c166440031031108000011b2a3951c165020c01417a0f82882f40f82a00000d5835830d483012000052a41a4180a022000052a41a4180a00880000cf2062000040200000005492c812c81440120004100033a059000067903100080400000002a496409640a20080991000104000ce8000007cb30cc0c0480121000668188000009004f87180000f831400000400603084410118430108000150a082848240800008102401a60fba321d724861139cc7053dfecc5a29e8511006fb834061e99010075a950001b140040a101000000050809020002e0075a95cc0329001ac76a80510a64002840ed50280302840d,0x21d1004e74e98007a952]] [ pack [0x1820848084f44000000b30247463a30c65e0f3ac024e07788],
pack [0x79dce000200000000801e10002fcf0000ff],
pack [0x1000000000]]); let marked := pack [0x40700700000e00700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000001689010000000000000000400000000000000000000000c000000000000000000000000000000000000000000102800d,0x0]; Trim.mk 2135 [caps.take 5,caps.drop 5] (inflate 2135 1389 (pack [0x55c00f7eff3e40ffee00bdfbf55c01f7f400f7f9fbe40fefe777dc0001fdfdcfee7f9a1fbdf7a105b87bfc20bb87bf50003bf7df7dfab1704a40007fffffffffdd2b00007fffffffffdd4ac8000fbffddf2a87d342900007fff7fff7ffbbe3e801fffffffb67b40007dffeef90fa55a100003fffbfffbffddf1e99bb7007ffffffe8800007ffeffbf224889340007dff77c5557f807fffefc0017ffefe4a752fbfbfa447144bc57c40f8001ffff7fff7fbf7ccbf2dfffc1ffffff3f9fffffdb9ffffeff3fffffbf3fffefdb07ffffeeee974be007ffffff837ffff80fffffff8001ffffffffff12007ffffbb81df8077bfffe07fffdfc03ffffffd2a88ad11d2,0x3efe807fbf7e400bdfbf]) [ pack [0x1fffffffffffffffffff7fffffffffffffffffdfffffffffffffffffff355df3a5bf397fffffffffffffffffffffffffffffffffffffffffbfffffffffbfff7faffffffff9ffffffffefffffffffbfff7fafffffffffff3fffffffd33ffffea95ffffffffffffe978424337043fffffffffebeb3ffffffffffffffffffffffffffffdffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffbffffffff7fff6c3ff4e30fffffff7de78b0ff4e3fd9ffffffff7df7afffffff6ef6d7ffffffffffe1fffffffffffffffffffffffffffffffffebffffffffcffffffffffffff9f3fffffb30ffffffffbbffffffffffffffffffffffffedfdefffefffffffffffffefff5f67fff00013eadffbbf6bfdfff003fe0f807f07c07f0671733ffffddbffb5fffffdaa7fffff6ed51fffd6dfc1ff8001ffd6dffff80010fd8],
pack [0x1ffdffffffffffffdbff0fef3fffffffffffffffffe1fbffffdfffffff7fef9ffff4e3fffdfffffff7ffffffffffc7fffb7fff7b75fffffffbfbbfffffffffffff7ffffd9879fffffffffffffffffffffffff5fffffffffffffffff77fffffffffffffffffffffebfffefddffffffffffffffffdfc9fa9fffdfffffffffff7dfd37c5fffffffffffffbfffdfb8f9cffffffffebff4fffffffff7bbfffffeffffffbffff7ffffebfa9fff7ffffe67],
pack [0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffaffffeffffeffffffffffffffffffffffffffffffffffffffffecfe2b1b3feffd9ffb3f8f3ffecff8083ffb3f8e34ffeffd9ffb3f8f1007ffd9ff0ffbf9fcd33fecfe295fffeffaff3fc80584042f7557ffffffdfffbfb3fcffedfffffffffffefeefdbf3f75ffffffff7ffcfbfffffb9f9cffffffffebff4ffddfffffffffffffeffffffbffff7ffffebfe9ffffffffe67],
pack [0x1f0ee30c3461868deff7fc76e30c347c3b7f7bff1bbfff1cf5fd7fef87ff15f3e0bf3c1bafebff786fdfbefbefd77fefdf7df7ebbffbfff7fff7dfbefffdfffdfb7fbfff9ef4befffdffefdfbefffdfffdfbc5bff7fff3dfffffffffdf7ff7ffbde3f7df8fdf7ffbffffd0dbeefff7ef5f7efefc7fffedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fefe3efbc7df7bddfefbdffa3efbdffbf7ef7ef7fedbbdefddf77deeffbb7defafdeefbedfb7df6afdfb6fb6ef6d7efdb7db77b75fbdfbffff4d7bef7fdefdff8fffffffff7fef7efffef17bef7fdefdff8effffffffffaf7dfeffcff5fbfffe0e070dd81c377ffff7f737863ffffffffffffffe7625f838e1dd641c773dcef7fbfa0e3b8dd5efefec070eedfcefcc62c776df7fffbffffffffffffffff318b1b43bbbefffeffbbff7b7ffe31bf],
pack [0x1fffffffffdf7dfffffffffffefbefffffffffffffffffffffffffff7d3eff7e3ff7e3e4160586afd860d90d936dbc306c86c9b6df5effffd5effffffffffffff7ffffffffffd7bffff3dbfffffffffffff7fffffffffff5beff7fefebffffd6fffffffffffefffffffffffffff81835a18b4b6fdf9ffffffffffffffffffffffffffffffffffffffffffffffffffc31936ed34dbb0c6a6dd818d41936ef0c64d6ffe449b76334d7618c9b773fff],
pack [0xabb56baefffff7ab55afaddfffffbaaee95adbeb6ffefe92aaaaab5ffeffafdff6fdfffffffffffffffffffffffffffffffffffffa95badfeffe9552b6a56eb7fe555bb77ffea56eb7dffe9552b6a56eb7ffffcaab76efa5556abbff55badffff56ddb7ffffffff7fffffafbd07ffffffffffffbbfffff55bb77bf2ada5bb36bcdff556d5b7ad7d7ff6ddbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x5772d75d9aebbf56cb5f5bbcd75df95dd4b5b7d6dffdfd49565596bffdfffffdffffffaabaaeb5f7ab56f56f5bbf95ab7ab7addfe94b75bfdffd4b296e52dd6ffd2cb76efffe52dd6fbffd4b296e52dd6fffffa596eddf92cae577ff2b75bffef2dbb6f36edbffefbfbffffff7aad5aead5d5dfffffffecb76effee5b9f7eed6fabeb2dcb6f5adab7edbb77fffffd5af5bbe9d6ef56b6b77ead6daf5bbf56bd6dddfabadde99d6dead7addfffff],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2135 30 (marked) [ pack [0x207e45ad],
pack [0x1fff7fff],
pack [0x200103ad],
pack [0xb852]]),(inflate 2135 30 (marked) [ pack [0x0],
pack [0x3fffffff],
pack [0x3ffe10c7],
pack [0x0]])] (inflate 2135 30 (marked) [ pack [0x14600],
pack [0x1fff4600],
pack [0x0],
pack [0x0],
pack [0x4400],
pack [0x1ffe0000],
pack [0x0],
pack [0x1fffba52],
pack [0x200039ff],
pack [0x2000b9ff],
pack [0x200081ad]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 746 50 (pack [0x800000000000210000000220042004200000010100000200000200000004000000040024000000080000000440080000000200800000080000001044100401000005560408201814000800000200000010002040201]) [pack [0x3ffffffffffff],
pack [0x3ffffffffffff],
pack [0x3ffffffffffff],
pack [0x3ffffffffffff],
pack [0x3ffffffffffff],
pack [0x3ffffffffffff],
pack [0x3ffffffffffff],
pack [0x3fffffffe0000],
pack [0x3ffffffffffff],
pack [0x3ffe000000000],
pack [0x3ffffffffffff],
pack [0x1fffffffff],
pack [0x1fffffffff],
pack [0x1ffff],
pack [0x1fffffffff],
pack [0x3ffffffffffff],
pack [0x3ffe000000000],
pack [0x3ffe000000000],
pack [0x3ffffffffffff],
pack [0x381fff801ffff],
pack [0x3ffffffc1ffff],
pack [0x781e07bf0000],
pack [0x6601e7be8000],
pack [0x3800000404000],
pack [0x1e0018003f00],
pack [0x7e0080],
pack [0x54000000e07c],
pack [0x380000],
pack [0x203dddf661062],
pack [0x109bbbed60858],
pack [0x3ff6000098497],
pack [0xa0e000017f87],
pack [0x17758c0229],
pack [0x3ffeeebf3ffff],
pack [0x3fffffffe0000],
pack [0x1ffff],
pack [0x3ffffffffffff],
pack [0x3ffe000000000],
pack [0x1ffffe0000],
pack [0x3ffe000000000],
pack [0x1ffffe0000],
pack [0x1ffff],
pack [0x3ffe000000000],
pack [0x3ffe00001ffff],
pack [0x1ffff],
pack [0x1ffffe0000],
pack [0x3fe1fffffff80],
pack [0x3fe1ffffffe80],
pack [0x1e00000007f],
pack [0x3ffe00001ffff],
pack [0x1ffff],
pack [0x3fffffffe0000],
pack [0x3ffffffffffff],
pack [0x3ffffffffffff]]; compactArchive 11 746 [rows[0]?.getD 0,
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
pack [0x10003c003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000010018800000000000000000000003c1e0],
0,
pack [0x3ff80000000000007fff80000000180000000000001ff81000000080800001ffff81fffffe03fc000003ffdbffffffc7ffffffe3a007fffffff9fe7fffffc7ffffff8f23fffbe0fffffc0800000805400004000001ffe0000fe01002010],
pack [0x7ffffffc0000000007ff0000014000000001ff8000008000000407fffc0000041fffff1ffe3fffffe003fffffe03fc000001f7fffffffffe7f9fffffe3ffffffc78ffff07dfffffffc003800000200003f0000000000000000c00000],
pack [0x3fffffffffbfffffffff7fffffffeffffffffffff7fff7fffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000003fc4707c823fe000ffff8001fc0001fe201008],
pack [0x7fffc00000800ffff003fffffffec00c200c27fffffc3c000038000038000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffe7fffffffffffffe03ffffffffffff],
pack [0x3f80000000000fe00000000000000000000000000000000000000180000df01ffffffdffe700001f303ffffffcdfff0000000007f00001b0000003f7dc00fc3f000000c40038e0229001f800000400003ff0000100804],
pack [0x3fffffc0003fffbf80007fffffefe3fffffffcdf001f0000000002020000040000047fffefff1bfffff1ffe4ffffdffe3fffff98dff8ffffff1fc00ffffdfffe000367df800000f0000301fbbfe7c7d00000000002001fc000000080402],
pack [0x3fffc000407fff800000101c0000000320ffe0fffffffffffffffffffffffe0000120ce400000e0018000020c9c00000672000000000fe3f8000024801fffc98207fffff0ffffffe04401839fffffffffffffffffffffffffffff],
pack [0xe00400701c0100000000000080022000226870000000000000000000000000000000],
0,
pack [0x6042018300c006030fe2f838f30e000780000001cdb46001c0000600003c000000000000003f801000000fc021c803fc008421fc0ff8008000000000000000000000400000107e01005000120bd4200080c00010018f038180060600],
pack [0x3f118218144f8b3c902800006240101c0047001cdb400001801303031c00003800027e0101c80307e089fe1000000000303f04000007e07e04e1f8000000000000000103f00800e61e0830840810000c000003000000000000000000000],
pack [0xdbfc24c81af3daf3c57f0ac8045bf801b7f0000101c004000011e401080203804000008f21002000010f000001c07000843818041000e01c000001906198600025c18b80e000f0400e27270800000],
pack [0x38f877871f4c60338e3ef1fc180ce0038300202008000800608020200304a406092500e09a22f4000843808201c1222dc00042143810000000000040382368400702d8a00e07a010013c420000000003bd737adf29cf36a9ded6ee04020],
pack [0x900e240124001c4800005101e006092b3a00c200c201840b00000c280018500701c018000c706007000e03818000e38300006061c70e2de07800700003c00f80000000000c110840810c108529032404018820ce5c100208080103],
pack [0x26cd60becfa3450a7d9f4d9350c280021a09500000000018063ff1d18031920063524cda4000c034c4204c0099b4800189a621000180934cd11fb79db6980631b6cc00036ddb5bb8cdfc0040040607d0082c200644226004b0a05153a9d],
pack [0x15bbdfd5a11affefcb422b7abffbefb557fff7f7b6f7b6fad5e557ffb6af7f6d5effabb7ff7fbeaabfff2bff576ff7ff6555fffff57d4aabbfb56d7b6dfffdef6da3fffedaa6b404aa43fffffbfdfe2d66d6f5b5dfb98b574d4d3ffffff],
pack [0xb7ebfeb7ff5bfd5b6ff96f5eff57f6cadffffef7def7dffabffffffed5ffedabfff976ffeff7d597bfe97ff2edfeffed2cbdfffeafb25977f6adaf6dbf7fbdedb7ffffdb77def7b77ffffbffffbfffedfbd9f6bfe57fffaf3fbf7fffff],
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
rows[37]?.getD 0,
rows[38]?.getD 0,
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
0,
0,
0,
0,
rows[47]?.getD 0,
rows[48]?.getD 0,
0,
0,
0,
pack [0x3fffffffffffffffffffffffffffffffffffffdffffffffffffffefefffffdfffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffee0bffffffffffffffffffffffbfdfe],
pack [0x1f0000000000000000000000000000],
0,
0,
0,
pack [0x3fe7f83fe03ff07f7fc07fcffc1fceffff80039ee7bee7bfffe002f2ffff35fffe757ffe1beef7fffe0fff9afffc3eedfffff0773ff7fffff0ffffcfff836ff9ffe2dcb3fee7bcffffc3eff776dfe9fbfff7ffffc7ff9f3fcfdfffb3d9e],
pack [0x1807801f400f00803e803003c03000007ff02018401840001ff1010000820001020001c000000001e000000003800000000f00000000000f000000007000040018000000000000003c10008920160400080000000060c030200040201],
0,
0,
0,
pack [0x3fffffffffffffffffffffffffffffffffffffdf1c7f1c7ffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffefbfff7feffffffeffffffff82bfffbfffff1fffffffffffff99d8],
pack [0x1807801f400f00803e803003c03000007ff020fbc0fbc0001ff0000000800001000001c000000001e000000003800000000f00000000000f000000007000040018000000000000003c1000892007d4000c0000060060c030200002607],
pack [0x3fe7f87fe0bff0ff7fc17fcffc3fcfffff800fffe7bfe7bfffe00ffbffff7ffffefffffe3ffffffffe1ffffffffc7ffffffff0fffffffffff0ffffefff8ffffbffe7fefbfff7feffffc3ffff76dffffffff7fffff7ff9f3fcfdffffbfdf],
pack [0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffefbfff7fefffffffffffffffffffffffffff7fffffffffffffbfdf],
pack [0x3fe7f87fe0bff0ff7fc17fcffc3fcfffff800fdf043f043fffe00ffbffff7ffffefffffe3ffffffffe1ffffffffc7ffffffff0fffffffffff0ffffefff8ffffbffe7fefbfff7feffffc3efff76dff82bfff3fffff1ff9f3fcfdffff99d8],
pack [0x3fe7f87fe0bff0ff7fc17fcffc3fcfffff800fffe7bfe7bfffe00fffffff7ffffefffffe3ffffffffe1ffffffffc7ffffffff0fffffffffff0ffffffff8ffffbffe7ffffffffffffffc3ffff76dffffffff7ffffffff9f3fcfdffffffff],
0,
pack [0x3fe7f87fe0bff0ff7fc17fcffc3fcfffff800fffe7bfe7bfffe00fffffff7ffffefffffe3ffffffffe1ffffffffc7ffffffff0fffffffffff0ffffffff8ffffbffe7ffffffffffffffc3ffff76dffffffff7ffffffff9f3fcfdffffffff],
pack [0x3fe7f87fe0bff0ff7fc17fcffc3fcfffff800fffe7bfe7bfffe00fffffff7ffffefffffe3ffffffffe1ffffffffc7ffffffff0fffffffffff0ffffffff8ffffbffe7ffffffffffffffc3ffff76dffffffff7ffffffff9f3fcfdffffffff],
pack [0x3fe7f87fe0bff0ff7fc17fcffc3fcfffff800fdf043f043fffe00fffffff7ffffefffffe3ffffffffe1ffffffffc7ffffffff0fffffffffff0ffffffff8ffffbffe7ffffffffffffffc3efff76dff82bfff3fffff9ff9f3fcfdffffd9f8],
pack [0x3fffffffffbfffbfffff7fffffefe0fffffffc0000000007fffffc007fffc1ffff807fffe00003fffff1ffc0ffffc0003fffff801ff8ffffff00000ffffc07fffffc00000000000ffffc01fbbfe7c003fffbfffff9ffffffffffe000000],
pack [0x400000000000000000000000000000000000000000000000000000000000000100000000000000104000801000000000000000000000000000800000000000004020],
0,
0,
pack [0x3fe7f83fe03ff07f7fc07fcffc1fceffff8003bee7bee7bfffe003f3ffff37fffe777ffe1beef7fffe0fff9afffc3eedfffff0773ff7fffff0ffffcfff836ff9ffe2dcb3fee7bcffffc3fff776dffffffff7ffffc7ff9f3fcfdffff3f9f],
pack [0x3fffffbfff7fff7ffffeffffffdffefffffff3befffefffffffff3f3ffffb7ffff777fffdbeef7ffffefff9affffbeedffffff773ff7ffffffffffcffff36ffdfffadcb3fee7bcfffffffff7ffffffffffffffffc7fffffffffffff3f9f],
pack [0x3fffffbfff7fff7ffffeffffffdffefffffff3befffefffffffff3f3ffffb7ffff777fffdbeef7ffffefff9affffbeedffffff773ff7ffffffffffcffff36ffdfffadcb3fee7bcfffffffff7ffffffffffffffffc7fffffffffffff3f9f],
pack [0x3fffffbfff7fff7ffffeffffffdffefffffff3befffefffffffff3f3ffffb7ffff777fffdbeef7ffffefff9affffbeedffffff773ff7ffffffffffcffff36ffdfffadcb3fee7bcfffffffff7ffffffffffffffffc7fffffffffffff3f9f],
pack [0x3fffffbfff7fff7ffffeffffffdffefffffff3befffefffffffff3f3ffffb7ffff777fffdbeef7ffffefff9affffbeedffffff773ff7ffffffffffcffff36ffdfffadcb3fee7bcfffffffff7ffffffffffffffffc7fffffffffffff3f9f],
pack [0x4000800080000100000020010000000c410001000000000c0c000048000088800024110800001000650000411200000088c008000000000030000c90020005234c01184300000000080000000000000000380000000000000c060],
rows[49]?.getD 0,
rows[50]?.getD 0,
rows[51]?.getD 0,
rows[52]?.getD 0,
0,
rows[53]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 43 46) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0xa3eaae3114a9938b9c88948c739112911eb188498739112918f254e84951d92d27309b228f59131cc27254e2672225231ce444a463b228f2ab2264bb228ec848cc44210f58c424c3c953a1254771147a7169c4eca5d394eb954eb94e5d5c62395554ca71cbeaad0c45324629c5e34624acaa549ce444a4478c221021d24f5568622992314e2f1a31256552a4ed228ed9147b228f642479c3115944f5a310930ecc5115117621b02075a8a398a22a22e652668936c4b4bd9621a6857d954746942b84165949259d8a3658ce9aa4622a8a8a5ca2e51592517c5f3938b58c352cc51151179a9d2a22e1059a20a214442e6a28628753448a651728562517c5f1c716,0x484564121b2240880c49041b2090d3448a6c5b16d161e76214b0c6db88670b53450a662269a28537228ed048de3ab68a3b914760206d048daca130ed0848771147691476c8a3d9147d38b4e27652e9ca75caa75ca72eae311caaaa6538e5f5568622992314e2f9c3115944f5a310930ee38622928cfaab43114c918a7178e188a4a33b21233110843c69112244711dd2f38c4294c31dc622aa277188aa89d859893ac621261eb58969976c4b4bb8c45544ee3115513f7a876c35db51dc5f6a3b8bed1758b0d4cb3293b9bc53113a9e52b959e55688c45443115176c61a966288a88bed564e352756a2acf353a5445c222ec8b3226e228ed2d914795592d9cec8,0x942306cc0313154280831c00831d85585598ca1183592acc6508c1ad4884872d1774260d427745835179c56263a9511163b65dd8da358bde546c7e715898ea544458e04458ed4a2c0ca15b05590881101591204416601898aa140418ed4a2c0ca15b25598ca11835a442436601898aa140418e00418ecab0abc97592af2a8d8eda5b4b6976cbbca8d8fb65d85592ad22121ac95691090edb684c6db32a8661da8da3c0a45b8a59b496ba2c455175c85482a44d6b284c3b42121e345142050f1a28a102878d4547672811a60c16c824362da2c3ecb03342bd9498c82b64121b2090d912044061284d3448a765819a15c88c5088a0980508042584a13621b2090c,0x56e42a2348ada15b90a88d22b6559568ab2ad1568596856e42a2348ada15b90a88d22b61730a826010c764bf7a9db712a93d92da5b88a3b0b616c02065a52bd694ab2d391429385f57534450a4d0ee78746e61504e618aa28218ec2dd160d45e715898ea544458ee8b06a2ec890220b300c4c550a020c76448110565b2dd2ed96d16c2d85d5d4d11429343b58a348d16e63504daf2dba5eb4cadb2db2da5b2da2d85d694abad1a228523416eb43050a0c1de7ac51a468b731a826e8b06a2f38ac4c752a222c774583517644811059806262a8501063b2240882ba2c1a8bbb1b46b17ce2b131d4a888b1c088b1da94581942bdb329554ba8b5ac2bb2240882b31,0x2df7a60a439307ae785ac51a468b8ec494a22761572bdcaf6ac5b6a67dd160d45738b29a9a24676a89ad2edbe6d1b8eda41216c494a22769048568acc6a09b2ad156156b53b6c9771772afadaaaf7177176ac5b6a67d854b4a2aeb4a2ad855856aea688a42934372de546c76e8b06a2b68575b4e2762b654d38adf3f30d9875d9b9c594d4d1233b544d6976df368dc76d2090b30c551410c76904856a89ad2edbe6d1b8ee7165353448cf38b29a9a246769048561561560ad82b615615aba9a2290a4d0dcb78ab456631a09b2acab0558b62d8b65dc5dc5dc5dc5d90e2ecab0ab0ab0ab0ab00815c451da15b42b74588d456e088d0ae7856368db2ac15685968,0xbb21c5cb6aabfbfab77d969d8ad5a72bfde9a29af4c9fb9f3eb1c691aaebb5356c99dc5dac3a5ed4d5b2676b0e9760ad82b6a4514a26dd160d45738b29a9a24676a09090e5be6d1b8ede2f3baa26cbbc5dc5dac3a5e698eaaa258ed61d2ed6a76d92e5b555f5b555ee2ee2f57535453569a5bb6c2ac4575a5156c2ac2ad48a2944dbca8d8edd160d456d0aeb69c4ec56ca9a715bd97d1b30ebb3738b29a9a24676a09090e5be6d1b8edac3a5dc5dc5dcbb95ee57b8bb8bd5d4d514d5a696edbc5da2f318d44e7165353448ced412121cb7cda371dce2ca6a68919d856c544cb26e5a95d92ec973127712a93dc451ac2ac2ac02052d28abefca9dd65a722a149c,0xd0b2cc925964492dc106855bb34c8d886eb342bee2a74b762f2ec5db664b7bd93b2cc925b6a79ed625a5ae228ee228ed22121adee9dbb8d475c5ef4b7ee2f3dbdd3bad386a3a4e37bb8d475c5edfc6634c45df189add6f06746dbf8cc6988bbe313a657b8a46a5df313b820d0aa767918b12af654a5f7153a5bb171098c43112213dfc9dba9e7ba9e7b589696b4b6c451da442435bdd3b76ca9bd667b65bfb2f6ddbdd3b8d332a6d4b39eed9537accf6fe331a622ef8c4d6fb389daaadbf8cc6988bbe313a657b8a46a5df313964492dc106855bb34c8d886eb342bee2a74b762e3171821a2462fbd93b717bb5932c9b96a5764bb25cc49dc4aa4f753cfb8bb8,0xb556ccf6ceb2b46da6acebb3e54ba953562bbb3e1acabb3e1acab5acf832c535ad67c5552ea2a4d58572c895c4ab4bb4bb6654261b76e54deb33f5d9f2a5d4a9ab15db11476e228f6e546c7b46d6ecf86b2ad2ed88a3b6e546c7b46dad67c196297977976dca96cb6ee3a8eb8bf5d9f2a5d4a9ab15db53cf6ea79f6e546c7bced6ecf86b2af2eda9e7b6e546c7bcedad67c196296e30ed38833753cf6b12d2d71147691090d4eca72eb6d8d4abd5b1c76eec6a358bb7b9dbee2e7afcd4778f7951b1f5ad8d469b1fdfc6634c45df189aecf86b2fbf8cc6988bbe313a886468b2a3191aaf4b54432345c86eece9b1e995df32b737363fb8a46a5df31386104684,0xdd8b3b4babada3551a6d1eda5f7f993547bcc5dbee2e7679bfbeef7becf5f76ae69d8ddf7173b72da5b2db2d8b7dc5cfaf9f2d2ef178e511daf7a76eaeb68d5469b47bad4706a8e91c5ed96f4b6cbcf739bc88d096fb777a6d1dc7acd5acda7165aa57ad52bb2d971a111b62d8bae71454e2f223425b208b4f734ce9ee699dbb167697575b46aa34da3db16f28b1ed2fbfcc9aa3de62edf7173b2ccfddef7d9d3afbb5734ec6efb8b9df4b696cb7a5b16fb8b9fb7776fb8b9df7173bee2e7afbb5734ec6ef2ef2edb952d96da5da5db32a130dd766da976a5dbdceda5b762ced96dca8d8f6d15ada9c53b38a8a9a9c56dd9f0d655628d2345c79faaeaa8f22c8,0x5bcb2dd2bd6e95d96cb8d288db96e5d73aa6e737931a1ad9247b2de2ecb68bb4b697575b46aa34da3db65b9cdea717ebe7ecf5b2d4dceb9c570c2ed176bde9dbabada3551a6d1eeb51c1aa3a4717b65b65b65e7931a1ada9c5faf9fa6d1dd6cb53736e5bda7cfb79da776f3b4ee],
pack [0xdd9558ea9a9366edf15452673e2a8a4ccce5556973e2a8a4ce6de766bd9cf69adbeefed77676baefbbede77ffc551499cf8aa29339ed7764ced7dfded77792e6f9aabae672aab4b9b79d9af673ca9330070482413c4912412724124491c1d56db92db6df6d95585aa6a18dcb76ce1d524859b34f8aa2933339555a5cc92caac2d5350c6e5bb670ea9242cd9a78d77476bbaed775c9736b1aaa753a670aaad2e4796ab7af3dbfed77671dfff2d56f5e7ccbfdd5fcaab39f2554b2733f4caa52d399eef6b252abf35d2f36baf1915526c669ccaac5054a557d5b34bab7297cef96ab7af3f6496f5e7bbdf752d536eb67dd74f76d4e21a9e5562914a557d5b39756,0x6e75cebbdeeae9bb6d4f6dde75dede65abfb7edfbbfffdf73efdfef7dcefdf5e6dabfd6bef36d5fd32afb65df4b9bddefe9957db2efb65df16d59e7ab4d6bca933c6bba3b5dd76bba8038241209e2489209392092248e0eab6dc96db6fb6caac2d5350c6e5bb6b1aaa753a670aaad2e4562d54e676655616a9a86372ddb58b55399d9e4b9be6aaeb99c2a8a1333acf4bc63aacadbeaf1d54d9d3c7553674f57f25f39555a5cce5556973caab39e3aa9b3a78eaa6ce99c75bbbee8eeaebb5dd5d76bb5e72a5f4bbe65f2ab11aaa930d4eed34c99c2aaadd4addd9a394be77cb55bd79facd3b5952659d9a7ec92debcf75e79afe6bf95267abf6bbb26769b777b5,0x7a6edbdb7ea6ae4c8d6ead0d6eaf37f37f75bd376df2bfbade9bb6f8a74d6a795fdd6f4ddb7d67d35d7b6fd4d5c991add5e57f75bd376df53a6b5edbf53572646b75686b757b6bbe9dbb7e57f75bd376df59f4d75edbf53572646b757b6bbe9dbb7e57f75bd376df53a6b5edbf53572646b75686b757afe6fe95df3bfadddf7bf17e2fcdfcafea74d6be57f37f2bfa9d35af95fddf9bdfb2bcdaff6addcedb7effbbddeefe6575e35de553a32caf2d67d1972bc5b5679ead35ace299ab49e6714cd5a4f338ef7e7d6d35b6ddb79d77bdbf77fff9babb7bbf5ddaebbbcebbde75def7574ddb736eede65abfcdd5dbdd933874cab4ba874ecd3dcdbbbdb7e75dee,0x7fa73b77cfbf6dfe9ceddf3efd7f5fdafebfb5fc573db7fa73b77cfbf6dfe9ceddf3efc5f65295e8adabd2fad35b3da8e69f2bf17e5499e2fc5f95266b46b7ed1adb596d9a316e6e72126668a49c4dbb732eca52bed7532495b578bf59f4d75edbf53572646b757acfa6bafacfa6baf6dfa9ab93235babd67d35d7d7ebf4bf95f95f8bf179c84999a292713caaa7a99aeca52bd6ab9e97c60a99ebf2bf17ebf2bf17ed1adbd95333462a71ac60aa6882b29bbe5553d4cd765295facfa6baf6dfa9ab93235babd67d35d7d67d35d7b6fd4d5c991add5eb3e9aebeb3e9aebeeb7a6edbdb7ea6ae4c8d6ead0d6eaf6d77d3b76fb7bff65adc9a2b76deb3e9aebeeb,0xb7ad35cd6b5aeacdbffe5753d4edafba6539d3d5fd6ff5bfd9eba79d3f5df5f7df6fe94cb2b3d3c1d5ace49ebbebefbf3ebbdfba6539d3cfaef7dafdbcad7ebfb5fd5f5a6b67a5fd5fd9bf5ab6dfd5fd5fd9eba79d3f57d6adb7d6adb7f57f57ce424ecd6ad27924f5bafbdfaefafbefdb7eb55badf37edb56fb7eefef7fffdf7fb7f4a65959e9e0ead6724f5df5f7df9f5def6fab965afabcfaef7c1d5ace49ebbebefbedfd2996567a76fe94cb2b3d3cfaef7d5fd5fd6ff5bfd5fd5f39093b35ab49e493cefe77edeaad7ebfafed7f2fcbf2fd7f57f57f57f57f3aeefafeafeafeafeafe75ddf7efff6dfedbfd77ddf7dfadddf7bfffffffffebfb5fc573db,0xfe75ddd6adb7d6ab76d9acb7cdd6adedeb4d735ad6bab36fff95d4f53b6bee994e74f57f3ebbdfba6539d3cfaef7d6ff5bfd9eba79d3f5df5f7df6fe94cb2b3d3c1d5ace49ebbebefbf6bf6f2b5fafed7f57f3ebbdedf572cb5f579f5deeb4d6cf4beb56dbeb56dbfabfabe7212766b5693c927abfb37eb56dbfabfabfb3d74f3a7eb75f7bf5df5f7dfb6fd6ab75be6fdb6adf6ff7beeffffbeff6fe94cb2b3d3c1d5ace49ebbebefbf3ebbdf57f57f6feb7fadfeafeaf9c849d9ad5a4f249e77f3bf6f556bedfd2996567a783ab59c93d77d7df7dbfa532cacf4f57fb973d655eb35bf4bfa5f6aafda8e69f3aeefabfabf9d7775ab6df5aaddb66b2df375ab7,0xbef5952abaca955f5bafbd5eab3aab552fab399fab925bf5e7bebcd654aaf6b2b75952abe1d7778d559cb9d7779d7778d559cab5b5be77babbbb7aefcdb76dd6b6b77a76dd5f9ddde77babbbb6b595caeaadb657ab8caa57332d6b2b95d55b6caf5e5d76aeab2db66f5eb75f7abd575566aa6f5739cfd5c92dfaf35ef2d4afaabdfb595be75dde75dde355672eafc3aeef1aab3956b6b7cfb757bdddeb7e75bddbd6b6b77a76dd5f9eef79f6eaf7bbb5acae57556db2bd5c6a92bce66d6b2b95d55b6caf5e5d76aeab2db66f5aca955f5bafbd5eab3aab552fab399fab925bf5e6bde5ea57557bf6b2b7d5fee5cf5957acd6fd2fe97daabf6a39a7cebbbeafea,0xb1c6aab7bfaebdef7efbf6aacdadcb6d9dedeaacbebaeaacbebaed2ab276ad3b69559d96b726cb676db388c494eeafeafe3b6cb3cbcfbbabdeeefb5566d6e5b6cef6f0ebba79d777c5bafbd3baf7aab2faebabf875dd3c5bafbd3baf695593b569d5fd5fc76d967979def57776fb5566d6e5b6cef6f0ebba79d777c5bafbd3baf7aab2faebabf875dd3c5bafbd3baf695593b5697ab6fdeadbfcebbbc6aace5cebbbc6aace52413248e1f7baddbbef7df7bbdd7f7dbdedfedb7df3bbbaff7bd6ebef670d6baedaf6b595caeaadb657abaab2faed6b2b95d55b6caf5e295d4cd38b5753b739716aea76e72dabedaf7975b62ebdeb7def6aeab2db66f5bd3b7ff7,0x8adefeef390d3a76bb69f4f77ad5d7adaf6ebe9edb7dfaeeef7ab6b5fbfb6df76f6f7ef6dbefedbf77ebf7bf6fdb6fbee7777bbfbdf7afdfd6add6cce434e9daeda7d33816d4f56c5bb4f5fbefdef77b6fde3a9d5ad9eefb69f5fdffdefbfdcdeb5d6f5aeb7ebf5e70dd73dbf6f5addaedbf78ea756b8d57b9dfabf73bf57f15bdfdde721a74ed76d3e9edf9f5defbbd6aebd6d7b75f4f6dbefd777756d6bf7efdb6fbb7b7bf7b6df7f6efddfafdf7edfb6df7d9eeffb6df7f6dbefedb7dfdb6fbb7b7bf7abfabf8edb2cf2f57f57f1db659e5acb5f75fdd7def6ff77e2b7bfadf8b75f7a7b5d5acb796f6cd9b6cb7daf5565f5d72aa9ea66c7779ae6b779ae6,0x6e6f5aeb7ad75bf5faf386eb9edfb7ad6ed76dfbc753ab5c6abebf7bfafdefeefdde721a74ed76d3e9ef7db7ef6dfbb9ddfbff7fdf7bdebf7f7bbfbdf5ab75b3390d3a76bb69f4ce05b53d5b16ed3d7ef7ef7bbc753ab5db7eee777b69f5fdff7deffb7e7d77bdcf7d5fb9efabf],
pack [0x44d8908002100020c100420118200840470601321182008402280924002444120988488513842c2420280930b0401080460802100888513b30850108851210a24100902383009908a024900091000016dcdb6db6c336cdb6dadb6d9b662100002020000400d8926000851004106890004240010608021011c1804c844826c49300042880208344800212000826851344288885110851301402220838cc026423414033031112885138d9668280660630c121801080908c240492111404821250888c3304e010c3386db199c18940666618c6c496660162589260112c286c641403303102486606230c860a8071c0e218e1ce1ce8b9853624b398162589270225,0x2113082848848360c5a41088414268b98522088232a530ae5b5255c539ba32e09e0431e1304f0211659a3cbb4428919668b2cd1659a3cbb41004822261b190000134289a214444288b6e6db6db619b66db6d6db6cdb310800010100002006c49300042880208301402220838cc02642360300448103624980021440104180c0112040842890402408f120095011004406020082008041004404104011010440c209c1804c8470601321108090882008808208022020d2612a08468c2a891185512230382c1b9198609b1219402114880c21076632d00ce9426621a1436320a019818a00420104224040820490cc0c460621818612000022044289f9a41201221,0x20d83182a808081828180428180460c60c42106c18c6062108360c66921b19e30310841b06311106c330550101030503008c0c42106c18c490d8cc15404040c140c02140c02318883b8738c0c42106c18c4441b0cc15404040c140c02318883b8738c0c42106c18c490d8cc15404040c140c02140c02018c19302c706248db19c408811831818921b198c0c60c6062486c663031b5373a36adb9dc6648ddc73f1be6f37db8c30e8e038cc90ee39c63110770e704012088986c670322099223819104c911c6cb8db0481512049210509104654a6120a908940512a889082848414244241b062681868b985309054844fcd2b932c1b76b91764c9a061112841427,0xe294c36d19c6438a530db46700c03101806203340f190e294c36d19c6438a530db4671020a020210201000c2000d0000004404408214488110208513010008040058082208481038da498825922340c9894140404080408204022044441b0cc15404040c140c022220d8662220d8660aa0202060a060111106c330080400220220220440e369262096488d25548526141404061006800719046804404408044044080400500a4c410948a17194482550868092aa42930a0a02022220d8660aa0202060a060111106c3311106c33055010103050300888836198888361988420d83182a808081828180428180463110770e70664b0c21038a80e088883619884,0x82c20890a84421740ca92aa42930741041104110312144850080a204144441b0ce0aa10830a0c13082a423e88883619c08284c10411041020a1310182808080620310384001a00110310858082051031030080a2041440e02081602081440c40f1b49310a96488df4490d8ce2220d867190f012090442ac248183625822c95b73705508418506098415211f44441b0ce04142604020410201020a133082a423e88883619c1542106141820aa10830a0c1020a131031031214485103103c6d24c42a592237d001800c00008080601880c010040100c40c40c40c40c10a260188188188188182144c54b346438c871110db0ce248db19e5cbc6f9b806203340f19,0x182144e020816108102ec04110509020b082242a11085d032a4aa90a4c1d04104410440c08284c10411041020a1312144850080a204144441b0ce0aa10830a0c13082a423e88883619c4060a020201880c40c08284c0804082040204142708003400301040b01040a2062078da498854b2446fa206210b01040a2062060101440828921b19c4441b0ce321e02412088558490306c1162592b6e6e0aa10830a0c13082a423e88883619c08284c40c40c41890a242881881e369262152c911be800c006000040415421061418261054847d11106c3382a8420c2830440c282060003000040020010001000000410a2620620608513808205842040bb0104414240,0x81826010c130084490d8c6805111101230508882a9218a062140c6098042020018260109885120404842085120851204048430120081210a88922c1052525602401a0930853244481210a8893010884500c2421820482151126021108a01848430e8c40aa220c240308921b18d00a222202620b08c415490c5031a9256945015250100082144821448101210881310a240809086024010212168c4c8a082534cb602401a09848592623204242d189980844228061210c102090b46266021108a01848430e8c40aa220c24030c130084490d8c6805111101230508882a9218a063524ab4a202a4a020011030a0818000c0001000800400040000010428988188,0x2aab132b9b861cc86c60408884210309006088883618888836188c6220ee1ca063110c30840e12401c1a2ee882988088080800904102090b462620444210818480304c4289a085113490d8cd894a2220d86220262144d3490d8cd89463110770e510110101001208204821511220444210818480304c4289a085113490d8cd894a2220d86220262144d3490d8cd89463110770e5a0502681409042890202421042890202421db6cdb3184210110880104221086c18d0c8489258dc1110ca1912436338d6310d6c33010884500c2421822220d866021108a0184843095282910a55a0a4c3084ab41498610931b6c33a31244621aa6c640aa220c24030d0481249,0x6a9668c1c6d64c9835b233460c2122460c490c689258d1202329921539a049444c48184492c689046080450441124b1ad225a102201a1204610900371b593260d6c8cde6aa69215ea8934022c1141012810555226154c4cdb23291698418490830100180800804038d608d10441810608a041554898556252106022420c044d52cd1838dac99306b646688204142230610912306248634492c6890113242a7365024a226240c22496344c1182011608822496354c4d2249634492c689258d024a226240c220220202002410440440404004820c0a04601180686424609aa59a2826921b19a30180841082810184840c044441b0c4945214882b1188623118862,0x484180800c040040201c6b04688220c083045020aaa44c2ab12804402011008c11838dac99306b64668a0940825020b48939a4548608684811a102201842400dc6d64c9835b23379aa9a4857aa24d008a08a080aaa44c294082d224db2329152182122081050890c10112182022],
pack [0x32eee37f3d6fdfde86f9added0df35bbb78bf89fcd0df35bbdb77ebbeffb4325b5040860cbc3079611377eab21be6b77b437cd6ef6860cbfbc60f6e860ca2c1962fc4f9bc5fc4fe6ddfaefbfed1f2edffbffffffeffffffffdffffffffb6fe7fdedfeffbfeeee3bfcf5eff7fef70efe7b7bf7ef437cd6eede2fe27f376d7771dfe7af7fbff7b877f3dbdfbf7a660cbc3065860cb160cbc6ff19fe7bcd7f13f9be2bf08f8d008860cbcc010c57e11f1a1303078917c4e685be34dced03b7d8d2e76c38bc73f1c84c6104c648676be1919c737771bbbf1bb96e19f0dc45603162bf08f8d41b611f1b0e2c1f57e0a3e1b071811c270ce463bb8dcef1bb96e18e1b8,0xdce91707287b701e367bcf68b83970ce462008020052615020a9a882c0058c78e3c720103c71e390804200004306500108402108042000046fe279a1980c51f2ed33065e1832c3065ffdfffffff7fffffffeffffffffdb7f3fef6ff7fdff7771dfe7af7fbff7bc6ff19fe7bcd7f13f9bf8dfe33fcfbbb8eff3d7bfdffbde37f8cff3e8b0658bf13e6e1df35eeedfb43078dfc75fe7f46fe33f3d1bf8cfcf4208581e2fe27f378bf89fcd17c4e68dfc67e7a37f19f9ee318c5e7b7831166b0622cd6083c5780fc50981ddc6eff1ecf7fb3fef7f7b57fc23ffbbbfde2b018b15f847c681fbdfee3d9bf3f7a836c23e361f1a24109023e5da1043065ddc325dea18,0xdc078ca147f7f78757c7f657c7f40040043dee03c641021ef701e3266d80c5a0810f7b80f190eee0389428fefef0eaf8fe82043dee03c6436c06250a3fbfbc3abe3fb2be3fa0e7770070882043dee03c643bb80e250a3fbfbc3abe3fa0e7770070882043dee03c6436c06250a3fbfbc3abe3fb2be3fa00800988340021b600c442084100104086d80c482040041021b6031208104a00820940040419b6003089c090482008380381808336c018441ceee00e111bf89e686603178dffc4ff9bc6ffe27fcde600e1e1b66a6dbb6a2e0e500400a4c2dc46e7503ae11675170728b83943db80f1b9fc770ce46216e2373aeee3cfdd7845bcfd9bf2e7f1d0088b8394,0x21ef7803c4410087bde00f11004010c0802181320d04021ef7803c4410087bde00f1108281c5f32f9fd1c1f378cf1f37dec304208d832841082360cbc6f19f1bc67e3fdfc5bfcf7cfbfeff16ff9bf5a365d038be513fbc75f3fa1043bb80e250a3fbfbc3abe3fa1ddc07121ddc0712851fdfde1d5f1fd0eee03890080470618218210420f3effbfc5bfe6fffbfeffbdd038be79b078e0f9bc678043042080430420f1bc67e3ff7f8b7fe7df9bfbf16fe77f5ffdff7fdee81c5f21ddc0712851fdfde1d5f1fd0eee03890eee0389428fefef0eaf8fe877701c4877701c487bdc078ca147f7f78757c7f657c7f41ceee00e11419b0f3def0557e1e877701c487b,0x79f37f7ec5bf9dbf5a1ffdff7fdedc27b8cf3d081080c2031f7d19f3cc3bb80e22851ef70d5e3d377b139b7877701c4477072427b8cf3d1dc1c90c0a0717c802181081e6f19e3830810e03e378630810811f7d19f3cc2078de18f8de18c2042079f7fdfec5bfe6fbc36c06221ddc07110403c6ff7fbf942dbfc78d93799b486c81428f7b86af1e9bbd89cdbc3bb80e223b839289fde3af9fd1dc1c9377b139b7877701c450a3dee1abc7a851ef70d5e3d1dc1c9081081080c203081081e7dff7fb16ff9bef1c08e0517f17c80200860441104410042042042042046c192008408408408408d83242808410082010eee00e221b600c450a130240802181320d04,0x8d83278de18f9b7a337f1fefe8b7f9e7cdfdfb16fe76fd687ff7fdff7b709ee33cf420477072427b8cf3d1dc1c9080c2031f7d19f3cc3bb80e22851ef70d5e3d377b139b7877701c4430281c5f200860420477072513fbc75f3fa3b8393cde33c707c6f0c7c6f0c6102103cfbfeff62dff37de1021c07c6f0c61021023efa33e7986d80c443bb80e2208078dfeff7f285b7f8f1bccd93690d902851ef70d5e3d377b139b7877701c44770724204204008406101840840f3effbfd8b7fcdf78e047028bf8be50a3dee1abc7a6ef62736f0eee0388a147bdc3578f4204061e78e27c78cc7063838f131f37dec6c192102102360c9e37863e6de8cdfc7fbfa2dfe,0x341e3bf1cf1df8e436c062f0feeffef8d4fee76a146d855f1b2be378efc738df19e3bf1c9b60ca3be2736360ca360ca3be2737c6d8c8edec4766a1011ac0d278db19c3edf624fb3a8edec4766bc6ff7fbfc2dbfc763b7d88ecd78dfeff7f85b7f8e9e2d851ddc2dbf8e86d80c5e1fdffddf195fce7350a36c2af8df5c7bffaf1eb9c6f8c8d8328d8328ef89cd84136c19477c4e6f8db191ded8873328408da032478db19c3efb622f99ca3bdb10e665e37fbfdfe16dfe3b1df6c4399978dfeff7f85b7f8e9e2d851ddc2dbf8ef1df8e436c062f0feeffef8d4fee76a146d855f1beb8f5ffde3d738df1908101879e389f1e331c18e0e3c4c7cdf7b1b06484084,0x7f7dddce42717218001e587773def0b6ff1e877701c5877701c5839ddc01c26c1ceee3cf7bc16dbfc3dc333f6308418418f7f64f371df6c439996c3bb9ef785b7f8f4db065e360cb336c062f65ce1ddc07161066d832f336c062f65c1ceee00e130830831efec9e6e3b7d88ecd6c3bb9ef785b7f8f4db065e360cb336c062f65ce1ddc07161066d832f336c062f65c1ceee00e13c3ec470fb111b0651df139b1b0651df139bfffefffdbbdecee777befba1ef603c6e130886c061e2eec15c50db018bcdbdec1b78bc6ff7fbfc2dbfc761ddc07178dfeff7f85b7f8effff7ffeffefdff7ae6ffdfbfef5cdedc3b78a78bdbf160140315851ddc2dbf8ee1f623ae,0x65010801e7dbf7ef06df8bc00f36fdfbc1b7e3786c061fddd68f6d6a642c363b81b7c7436030860400804204010d80c33d99c206183c3d88f9b6e33f9f6fdfbc1b7e2fc6fdbfd893f66bc02101081ebdfcefeffbbdef331edf8ba0860be64e103c6e33e371980403cdb8cf00401e3fbc37f3bfbfeef7fbb9c2f9c4785f388cca021003cfb7efde0dbf178023b83960079b7efde0dbf1bc36030feeebedad4c85161b1dc0dbe3a1b0184301002010808021b0186f33121b01843603086c06161b1dc0dbe3a1061063dfd93cdc20c20c7bfb279bf1424183060f098440099404210266d80c5e083e37feffdffec5b7fe3dc3bb80e2fffffbfff7ecb65d96cb65d9,0x7081e3719f1b8cc0201e6dc6780200f1fde1bf9dfdff77bfddc804306010c1801003cfb7efde0dbf17840efe77bf9dcf6664282309f670f623c206183e6db8cfe7dbf7ef06df8bf1bf6ff624fd9af00840840f5fdff77befe773d99edf8ba08c27d92008ee0e5e13ee23c27dc46]]; let ends := pivots (width 19307) 15 baseCode; let startsPilot := (width 19307) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 19307 startsPilot (fun x => ([ pack [0x3ff79ffbfffe9ffff7ffffeee7ffff027980d3e46ea46ea05d40f3ecc0d2ac31a56d64fe9babfef9cb4bbed2c9fd3aafe39f565e3fdffffffffffff5ffbffefb7fe7fffffffffff7ffddde21d968fe775ffefdbfdffbffdffbfdef03fff],
pack [0x3ff7ffffdfffef3effbfffeffbcfb0fffe3ffc3bfbdbfbdfffa5ffdffffddffffbdeffffa5dffbfff5fdff7dffff5dd7ffffaffbdfefffffcfffffbfedfc97cbff37671ffdff7fefffbbffffffffffff9fdf7edffffd76ef7b7efefe607],
pack [0x2001fbcf678ff1ff8f4a3fe3fcf6df1fff87fffdffe32cb1ffe1fc7f1f7fea3d4bff7e011bfc0507fefe41bf43fd637fe83ff7bdfffff07ff7ffffffffff7ffbfff4f8fffa07ffff1feffeffaed76abdcee3d3fbf8d1070fc047ff5c7fb],
pack [0x1ff674868933f5d32c97400f9cbdefe3b7b8ffc32cbdffee6fe4fdafe2a5ffc6ffab81febe37fefc1f37ffeebc023fe81fe0f9e7e0301fc1fb1e07c01203e83000d39fe00ffea019f1f44e40500e3fd0112c6c1dde2eebf4b2b013e79fc],
pack [0x3ff56734be6d7efbd97cffed5f7eff26439bb7c50c250c3ad0e5b7ffa627fe4c4fff60fe1ba8b6fdce0bfe92c1fc3aa96bbf70563fd6fffef0bfafc43f836e3945e2d8e00a06a09000246fde779e3fda157c7c1ddf2febf5faf0b5ff9fc],
pack [0x7c798fbf1f28f0c77e38f82e3c300fc5c3f403ef3def3df97054b1c7dda1dfbb41c9b01245c012e34bc433d360245d01c65a9e3c06000000000000ac0d00108a810000350a0142ffec2bddebfb7c18fcefdff7ffff7fffff9eff3fdffb],
pack [0x70870103e1000e020003988000d99e2d481af3daf3dfa7a54c1f7f2d5bde5a9a9f6ba45beb3af1f80e753ed74597f5c78fcac1c9a79f1d61f83fc8fc97cbff25271ff5f95f6eef5b912144699567cc13bfe623f31a0a498f6a99e03],
pack [0x39328f79fedc1af5f3fdf26c273d7ffda5b62ffff7fff7e5284002e0d9da21b3b461ffb5bfef7dc32bcfb1dbff6b7efed6585e7f3e3f48202ee0587b6d6ff9c2db37fffcb77def4f77d8ffbfbbf1c02fd3d783e025dc943b0b5f8c22004],
pack [0x2a64ab6876ad30f5b0b554cd4c3d634aa9801acc442c44252ae0bc201d5aa1c2b521964b88f35d557af4d5e72c970f269aead9bc8abbb5d7dd5ed7f69275b3f292d7f7ddad5f6bf0003f6023a893c008dbab83e2200efdf0b3bb453c000],
pack [0x34834414801c4e2a4940690c334a8cb5423f25130213021a9005221022a5d02d4b906994370482a285032808d32870592514260175045a68e29f2789370a4c3124d008224a829090882401dc0764000000006414d8900002000010019f8],
pack [0x40000000008000000010000000002008000800000001c3800006000046000000000000000000000000000000000000000000000000000000000000000000000000000000030000400838000004000006000000000000c2607]][x]?).getD 0) (groupPaths 8 (width 19307) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xcf26003effffc09019f04348000dbfaf8001bffc000a0102a0e00000007fffffe08d0000000009e180043ffffff0000001fffe0053860046ae1f7f0f3fc0000000d2f202c000000c8275505003c00000075f800090ac0a7200aa0f30ec801bffc37ff8018080037ff86000e00003f7be82486f0a0021bffc37ff8089580c6c00006fff00014020140015000000aa000000000000000000000003800001c000000040077816c000033fcfe1bffc00c04001c0600f783ec000077fffe00001fe591dffff8019e4c00695540000101dffe046800b79c0000000001011a9810e3a381941b793650406880009554000000b5555404aaa0000081941b5cb650406880,0x607bfeefdffbfbffeeffbffeebffff7fc3efffffff87c01c08000a0ffff0000ffffffff0000ffffffff7fe7000007fffffbff0001ff81fffeffce00000ff7ff9fffdffe7ffffffff7bf3ffff0000ffbff3fffff000007ffffffbdf9ffff80007fffffff7fe7ffffe00000fa5fffffffffff7bffffffffffffffffffffffffffffffffffffffffffe4003ffeffffffffffffffffffff7fffffe1effffffc3dfff1f3ffc1dfffafff0001fddffff800167fff17ff8560ffffff09fffc000144c1d8007ffffe0003fbbfffdff7f9fde0bf7c1dfffea7567fff000003c3ffff3900000ff00201018000000000000000004a000012400000140df823e4000effffc0,0xafd00df07f4fabdffb7b7bdfedf7ffffffefffdfbfffdff7ffffffe1fbfffffffc3f9401c000000bfffffeffdfffffafc207b07ffffffffffffffff303e6ff15fcbdeee8bdfdfffbffffbff7f74d6ffafefffdffffcfffffffffc1fffffffffffffbfffffffffff83d220042fc20f83fffffffffffffc007fffffffffffffafc207f02fc207f07ffffffffffffffcfffffffffc0ffff07eb777ffffffffffffffffffffffffffffffffffffffffffffff00003eb7fffffffffffffffadfd6fffffffffffffffe007bf7ff7bef37ffffffffff7ffdf7ffdf7ffffff87efffffffff0fa040001fffff0000ffffffff0000ffffff76f77ff9ffffffffc3e00e0400,0xffff83ffaadeb3fffffe0ffff800b0bdb802c07fffeadedff7b6f4000b00020fffeaaebbffeaef02fc005506906b5bf76900007fffcc1f4422080040ffff83ffaadeb3fffffe0ffff800b8b5b802c07fffeadfdef7b6f4000b00020c373c3fffaabbddffb5dc0bf001541a41af5bdda40007f4fabdffb7b7bdfedf7ffffffefffdfbfffdff7ffffffe1fbfffffffc3f9401c000000bfffffffffffbff7ffffebf4036c1fffffffffff303e6ffffe003ff8afe5ef7adff5fdfffbffff9fffffffff81fdd17bfbfff7ffff7fefffffffffffffdfffffffffffc1e8900217e807c1ffffffffffffffff87fffffffff9fffffffff81fffe05fa01be0fffffffffff,0x97e07c3ffffffffffe000fffffffffbf03fc3fdfffdfffbfffbfe3f1fffff2dbafebfffffffffffff7fffffffffffff07ffff803a100003489030ca00c00203feffc00fc1fffffffffffffefffe0003ffc031997cdfffffffd7fe7f7fe007fe0efffbffffffe377fffff7fffffffff8dfffffffffffffaffcfeffc00ffc1dfff7ffffffc6efffffeffffffffff1bfffffaaee9577580c1c060f040000019ef600cce00003fffe0001ffd8aefa90ffe0439d80c0f7fffffffffe0fffffbfffffffffc100c00000463000000118c000000000000000000017e00741859d20261b9e186e787fff5577bbff6bb817e002a815502957500186e780fa21104ffff8004,0x77e7ff3e7ff3ff17ffbffff3fffffc7370200d3601ffffffffff9fffffffff87fef015e0202040b8fb3ffbeffffdfffeff6fffffffff87f7ffffffffe1ffff19f81005bc02020690216e3f7fffffefffbbffeafffffcfffffffffc3fff3ffffffffe1fffee416020205f81f0fffffffffff8003bfffcffefdfffeff6fffffffff87f7ffffffffe1ffff1bc033f0200a0404d0216e3f7df9ffcf9ffcffc5ffeffffcffffff1cdc08034d8077ffddfff57ffffe7ffffffffe1ffffffffcfffffffff87fffb90401081]; let hi := pack [0x1305918c0000021096608bc01a63040504372000233e5f89d5ff4ffffe08000001f72f3efedcf961e6c3bc000000e7fb01e0001fcac79a1b951408000c03ef75b31250c1529be44737d8aaf8fdc2defffffb95fbd2353d40d5f51a0c8003300000800016279788400011ffc1fffe000011080807577d6000080001246a7b092defe80008c6e2f10ebbbeaeddcf3403f1a0f810080f4001004018c6f00001a6930032658862132698c4030080000b937b6e63f0aa08601337988000008ee7e00a6600000162219263968a3effc64000018b07ff4863fffffaeef6d6e147af1c5c7e6b6686418d3fb67eed68a3dff3dd6aaaabfb451e77be726b66a3018d3fb67e,0x1f8001100000040011000000100000803000000000003f02070005f0000ffff00000000ffff00000000c018fffff800000400ff6c007c00018031fffff0020060000801800000000840c0000ffff00600c00000fffff8000000420600007fff80000000c01800001fffff05a000000000008400000000000000000000000000000000000000000001ff8000000000000000000000008000000e10000001c000000c003e20005000fffe0220000ffe090000e8007a9c0000000600033efbba1a27fc000001ffc0044000200806021f4083e2000158a90000d100101000004677b9f00de5c08060c060ef000000000fa50001c8293801c152045c02f310000023,0x503ffa0f8000000000000000000800000000000000000000000000080000000000006b80100000f400000000200000503ffa4f80000000000000000cfc19008202000116400000000000000808b0100000000000001000000000020000000000000000000000000102d50fbd03ff07c00000000000003ff80000000000000503ffa0fd03ffa0f8000000000000001000000000030000f8048880000000000000000000000000000000000000000000000f2e5c048000000000000000120090000000000000001ff8400000410c80000000000000000000000000006000000000000054bfffe00000ffff00000000ffff0000008908800200000000001f818380,0x500007c00552148000001e000057f4f4207f5028000152120004903dff4ef7de000155140001500f503ffaaf96f94840892effd8000332093d5d6bfb500007c00552148000001e000057f474a07f5028000152021004903dff4fd7de3c041c000554420004a03d40ffeabe5be5084224bbff0000000000000000000800000000000000000000000000080000000000006b80100000f40000000000000080000140ffe93e00000000000cfc1900001ffc0041010000020000000000000200000000006022c80000000000000100000000000000000000000000815687de81ff83e0000000000000000780000000002000000000060001fa07ff41f00000000000,0x681f83c00000000001ff000000000040f8038020002000400040040200000c244014000000000000000000000000000c000000800c00018162dc7000020c5cc01003ff03e000000000000010001fff0003ece668320000000080180801ff801f100040000000488000008000000000100000000000000100301003ff003e200080000000910000010000000000200000055116a88a7e3a3f1d0e067000c610800220c92440001effc002751056f0018bc626d0000000000000020000000000000000480310060398c719874e631c661d7fa3b601ffee86004a8847a62dfd9e420e790838000aa8840009407a81ffd57eaafd6a087fc780839049eaeb00006bfb,0x100081000800e0000000080000000c01d8020082000000000020000000000001038a071fc020470480041000000000000000000000000000000000000000e600ac0240e5f808014001c08000000000000005000001000000000000004000000000000010389fc810207e0f000000000007fc040002001000000000000000000000000000000040000e40e4c015805f208014001c08004002040020038000000020000000300760080208000000002800000800000000000000000010000000000000040e3f2040]; let ij := (mergePlanes (inflate 11839 7546 (minus lo hi) (lookup2 7546 7 2202 14 [ pack [0x39],
pack [0x2f],
pack [0x0],
pack [0x7f],
pack [0x43],
pack [0x48],
pack [0x40],
pack [0x3f]] [ pack [0x366f],
pack [0x38fe],
pack [0x0],
pack [0x3fff],
pack [0xa5d],
pack [0x5f7],
pack [0x1f9f],
pack [0x0]] [ pack [0xd6db2fa942d124443c0180ff877ffff7fea4a0411417c7830f69e7830f69e0000b7d7c4b86f2fad0000b7d0fdbd6003b76840000bdfae0000006df00000fbb4fbdfae0000fbb4f801b7c00003f7ffffd2578bfd2a2fff4958b42d17ffa4ac5a162544897c3d0001c0ff7ffde0000007dda7dd3bf90488248412209211010b7ff70eefbf806f57d88811cd13dd9be77bb21711feff30220407e6af5af504108fc4109fd3bf87ffff90a7a2149c13a41519b316d6c55540fffffffe00000000ffff41fa742f27411b3cc00d331c7471d1c708e383eaf0542e38b8e0355555000003c68f8f471c0e42e6906c3fc28852704ffeaaa87fffffff338cffffffff338cf,0xadb33f4b6ca5f60fffdf807fc98704f080080003fffffffd3fffeb16510020097b4f000fbc00fbc03ff5b6efe96db494216288010048000058a2fff5dd377bffeadfffaf6af5abffffff5e7f4df31fffffbfffefe0043ff954e0961161100280d00000b100082009f4abfb07ffefc03fe4c3bfdfcc7ffefc3ff5b667e96d94827840040001fffffffe9ffff60b28801004bda780874e100200900000b17ffe003ef003ef00ffd6dbbfa5b6d25087b7dc8f744ddd3fe820bba26ee9ff4104043ffeffc7c7ffcfea6840bffffffffffc7b034205efffffbfffea7bffffd5bffaf7ffebdabddbffffaf3fbbe67dfffffffff703cb880003cb8800007dbeefebefdf,0x1fedbed9001fffffffffe7fffe1220f50f5087ffffda780001f36e1be6df56fffe17fff3f9bf73fffff9fbc508000149ed3c05f090800014fbb4f82fffe7f37ee7fffff3f78a10000293da780be121000029f769f7ffffef7fffffffffe003fffead931fffffffffffe00016dcdce6b6e7ffe003fffffffffffffffcf7fe0000047ffaafffff5244800ffeb3cb6ca9227c7fe0001fff8ffff0fffffff3fbff0019b6d2cfffff55d4912003ffaccbd66a4898fff80007f8fffffc3ffffffffff3dff800cd6d960bffd774ddefffab7ffebdabd6affffffd79fd37cc7ffffeffffbf8058800043ff954e0961161100280d0000208000874e9f4abefe63fff7e1ff,0x3fefecffef0fbff901ffeff7eb7f7fe001fc03feb6fcffacb640fbf44b79da21fc949085d6ff9ff79b492a829012a0403b779f1a11d7e0003fffffffc001ff5b7e7fd6cb201ffffffbffe4243ee165e9dff8d835ec43faf3b25242175b3fffd3ed24aa0a404a810005f77838475ff7f67ff787dffc80fff7fbf5bfbfffffffff0007fd6cfbff5b2cbf000003ffffff7ffc8187d62cbd3bff1b06bd800000163175a16ffc780b7fe3c7fef4fdf7f0800],
pack [0xe493fffffe524899fc1f81ffffffffffffc940862867a7830000078300000f69eb7d7c4b86f2fadf69eb7df05bf5fd9b760800013ffaef69effedf00001000003ffaef69e000003ffb7c00007e3dfdfc015808820031b08581000018d842c08002040096c240000c03877c0e00000080000000002091049082441242212327da5f13f36e66f47d11021cd028d11c651a20511d4f400c408f837af5af518211008211e00000007ff90a7a2149800a41519b316d6c55540fffffffe00000000000041fa742f2640033cc00d331c7471d1c708e383eaf0542e38b8e0355555000003c68f8f471c0e42e6906c000288526003f8aaa87fffffff338cffffffff338cf,0x31223ff248dffffd5eb57f8009e584f0c0083ffeaf9f9fd7edf33f1652004816000074e7bfff04bfc02624cffe493bd42162900240b3da7858a2ffffffd6bc2c82e2ff067ffffed776ddfffffffff6dbf7f76efffdffc1215cb096102020068177b4f0b1e9cfe017ffcefffeaf5abfc004f2ffffffeaf5abc0262447fe491bc27860041fff57cfcfebf6f99f8b2900240b000000800020048167b4f0b1458bd39efffc12ff0098933ff924ef50b82fa207ff087fee80107ff843ff740082003ffffffffdffbf9f20813fffffffffff82f90409ffffffffffeabf6def05fffa655fe19ffffffefffffffffff6db777db6ffebcb8fb4f3cb8fb4f781fefecdcf9f,0xe035bfdffff9b7cdf3e7bedbe31220f7ff788091100003da79f36e1be6df568121ec001c0fbffe256ae2f432100106240001c1e861001062000003d800381f7ffc4ad5c5e86420020c48000383d0c20020c4000007ffff801fffffefffc003fffead130cdbdbdedb6f000016dcdce6b6e7ffe003fffffffe0003fffcf7fe0000047ff28000011244000ffeb3cb6c89223c7dc0001fff8ffff00001fff3fbff0019b6d2c000065044910003ffaccbd6624888ff700007f8fffffc3ff8000ffff3dff800cd6d960bffffff5af0b20b8bfc19fffffb5ddb77ffffffffdb6fdfddbbfff458f4effc1215cb096102020068177b4f3f804080007ffcefffff57ad5e01,0x3fffffeffef0dffffe06efffebfffe1ffe07fc04c078ffc027e0fff40939dbfc05fffffcd26f9ffe9b7a55052065419801775f0111c01ffffffffff7fffe02603c7fe083fff9be7cf76f9e043fd024001fffdff1eff80a73b7fffff3493f7ff36de9541481950660edf77404471ffffff7ff786fffff0377fff5ffffffffffbffff80980f1ff900fc0ffffff37cf9eedf3c087ee048003fffbfe9d3a774e163175bedfbfeff6fdff7fffffbfaff8bff],
pack [0xf249effb5f1c933bffff3fffbfefddfef5921f3cc3eff7830096178300961096193c7c4b86f2fad096193c0049d0bf527c73fffe7ff2c0961ffc9e7ffff044b07ff2c0961044b07ff279fffffe3dfdfc25588fc2001ff09589bd000ff84ac4de82544096c26fffeff38f7c2fffffff8225822c7fcf2679273c99e49ccfcf57ad60127b91920120e67cdcc11509be72a1216102a88cb99f3803206006073ce7ff3ce6a2c7f800000000000000000000000000000000000000000020000000000004010700e00400000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000031000003338cf0000003338cf,0x84933fd9249df6ad5eb5000001a104f0c0080002af9f9fd56df32f165cffdfe684b08b1fbc120480003092effb24b3942162e7feff34258458a2fff5dd16782c8a5ffca96af5aad776dd5e7f4df316dbf7b76eefe20401205420961161cffbfe584b08b11627cffdff8efb56af5a800000d0bf9fdd6af5a800309267fb249382786004000157cfcfeab6f9978b2e7feff342584080b1cffdfe684b08b17ffe2c7ef048120000c24bbfec92ce508007dc0374081d2e80201ba040e9740100043ffeffc7c5ff8f8a873e7ffffffffffc005439f3ffffffffffea7b6def14bfca97ff6a5abddbfeffaf3fbbe674db777db6f713cb884b0bcb884b0800be6ee1e7cf,0x1bf0f0019b7cdf3e7aedbe21220f7ff7887fffc25842585f36e1be6df56fffecc001409b7ebfffffdfffae7fffefe12c2e9f8ee7fffef044b05980028136fd7fffffbfff5cffffdfc2585d3f1dcffffde0896088020001fffffefffc000250000130cdbdbdedb6f0000000808420043ffe003ffffbff60000204880400000047fb28000011244000022b3cb6c89222449000000410880800000112200400019b652c00006504491000008accbd662488892400000102220203fd800008122010000cd6c960bffd77459e0b2297ff2a5abd6ab5ddb7579fd37cc5b6fdeddbbbf88588b10401205420961161cffbfe584b09f3fc080b1dff8ecfeeb57ad4001,0x1bcbfacbfa001bf70004e7fde17ffe004004000616fcffec93c0fff44b39de2607b5b7bf9adf9ffd927c80784fc81fa005f7ffbb91d800109ffffff7c000030b7e7ff649e019be7cf76f9c243ff1651620100004844c0e73bed6defe6b3efff2c9f201e13f207e8017ff7ebe476de5fd65fd000dfb800273fef0bfff7fffffbf00000c2cfbffcb278000840337cf9eedf38187fe2ca2c402000030c588b1163175accfdef2667ef797fcfebfbff8800]] [ pack [0xd9dbfbae0e1ffffffc0a83fc00381c027fdbff3f97dbfe7df9fffbffffdc1c3ffffff9fd3fee0e5fdfefff80110ffffffeffe1e001faffebf782b50baa840217113ffb7dffffdbffffffff7e3ffffc7fff871f717c718bdffff7ffff9f7ef7ffe0704fd49140000522000025044a000000007bc47e0607f75241c1f949010a61820a6101fe5753909fa92280000a4400004a089400000000f08fc3d81f94907ffba920e0214c30414c10084ff2ba9c208020803d0000000000f40003d000007b4f03da7b0000101a06a4488084a0894000000003ffff7ff7e70f01f8845edcf8ff7df7fffffff7df41e7d079f400000634711cc0040000000000000000000000,0x1733991da0e1c38338381fe0358007038047f83],
pack [0x3fff76f1ffd54a4551fff83402c7fffbf1e573f9f1fa0f9c3c3667b6cd63ffaa948aa217ffdeffc1efbfe03fefeab16310ab0ff7df3ffcffefe14bf7ddc3ffefffdf37f7c0003752488548fff1834fff1f7fffef83cf77bc000c584070c1efc7df8ff0209108040522000025044a0000000000000019d008ffee3407ffa6ffffffcffc3e00a8886f60412210080a4400004a08940000000000000027407ffa00047ff71adffffff9ff8ff7b0054443c07800783d0000000000f40003d000007fff83fffc8000080100a4400004a08940000000000000000818e080000001230600820800000008208018200608000000000000000000251b36ff7e0000000000,0x3fffff7fbfffdfdf47ff7ce7fc0058ffff7f3ff],
pack [0xe624844ee000000000f41fcbfd39c0058e1a8c060601f061c1c99c49109dc000000001e80030f09e10500000140000000000000000c003001802b40c220568184460cc8a00006c0000000181ce7cb380e0f8e09effbefc63fffba7bfefbf18383fffb0029102000522d92aa5044a560893140000000000005240000149000a61820a60000000000000052204000a45b2554a0894ac112628000000000014900000292000014c30414c000000000000000000003df400000000f7da7bdf69effb4f7fda782a890000eca4577874a08945a92154410080040700003e177bb0000104100080000000003fe40ff903c205e9cb8ee33ff8001a64c90001ffffffffff,0x28c060601f061c1c3b806307cbffa73800b8c34],
pack [0xb7ba0001ffffffc00000000000000000000000000000000000016ef40003ffffff8000000000000001f80000ffffffeffe00000c003000000000000000000000000003fff81fffffffe000000000000000000000000000000000000000000000000016c800002d900001afb3580000000000000000000ada00002b680059e7dc59c00000000000002d9000005b2000035f66b0000000000000000002b68000056d00000b3cfb8b38000000000001f001f000203fffc000308000020000004b080258400000000045b2000035f66b000000001008004070000001000100000041000800000000001e40079000000000000000000001a64c90001ffffffffff,0x0]])) (inflate 11839 2733 (minus hi lo) (lookup2 2733 15 472 34 [ pack [0x6a13],
pack [0x7a36],
pack [0x5055],
pack [0x488],
pack [0x4d7f],
pack [0x1ff],
pack [0x2000],
pack [0x5fff]] [ pack [0x259226088],
pack [0x300482cad],
pack [0x1597e6b28],
pack [0x20010012],
pack [0x352515a43],
pack [0xdafb85f8],
pack [0x366219012],
pack [0x1866fad]] [ pack [0x7ca4253ffe07ff3f9d6eff4ef23221357ffff9921f7e67c8a253ffe07ff3f975f6efbcef23621356fddc20c1d1c004bedfffc2007100000010417eee4060e8f3beafffe40000008080000041feeff803c1b000007080708dc0841b802200708070800000b0140000002d7c1c2000002fc1c2000002ebfffff7b3b37901f9c60a922ae1be3f3e3fe70ffffff4fe3fefbbfffdbfffffbeac3fbffff0278fc1fffffffffcdbffffffe4893fbc415ffffd9ffffbc0023f7beffffabc7c981ef780000007e2491ec7abff7ddf89385215815603f042186680f8a292c002002fff79dbfc5ff2f2bb7f2dcfbff11f381ff4de648e100000000004017801ffff4cd10200,0x1fffffffffffffffffefffffffff7fffffffffffefffffffff407e7a07f6e7eda31c408d195dfc63ff7f18fefdffffff843f94fffdbf73fff0060c15830548c00249f2fbd32bd5ebeddff9dee69a35577fff9921f7e6],
pack [0x600001381e0635cfd82efbe6fb3869b57ff9b98060678600001381e0636cfffd82eff6afb3869b57a2174c73414005092a827d9df1434c65a633d10b9639a0b64915493bcec0032c65963250eb22a913c3f000000c400c4dc0c41b902200000000000988f0018802623c24000002623e4000002623e32a7fc8cc4c90ffe63a3541861d81fc044ff7078a480febcc1c650002466f004153c68060a038ff7ffefedfbffbbfffffffe4cd3f03183fffffffffffffffffffefff923c7b7fdfffe91549179834f3d7ab7f77fe0000003f7fffffdfffff997f05ffffc0fdffdfff53ffffdffff3ffe50a3b49f0fffcbfb8d621065297ff3ffffcef7e23fffe44d04a52,0x1fe73dad030bccb40e1edc0c77006f68103811881e00259b00407f0607f026701cf0008e80a20117e88045fec58e2f8b8c60411027c7ff0010000014000500c00009cff0411eff7b05df6c5f97d8317ffe6f98060678],
pack [0x60a02123410088242541ff4ef4e7374ffffff99000903608021224100bc26002001fb4af4e1374fea23fd9774140074fcbe37d9dff07d9efecb77ffbfcfbe8fe4fe7f9bfcec007f9efbcf7c1eebbf803c1f000000000708dc0c41b902200000070800000b83a3400002d64000000002fc1c2000002ebaf7fc8c04c8919e04602aa7681b8ec040f6f07880b931432d35a7cada8003f14a830571a4fff30acff232040fabbfffcffffffff43e680610003fd03fd363f7bfccb9dc39ca0271896eab6eae7cb122857d49e63ffffffc08e000035100862007a20007f00000e4fd46437bf0cfdffe5da3b4d90f7395ff5f18371e7fb80c0000401f80dbfeeb0fefcff,0x1fe73db223088cc8881edc2fff20b76e73a380631f20a59b3ec07f867fff27674218008e80a4e2c82038b2fd02762fff842510122410031997f9f3fffffff7ff07bfe2fffeead084003fe95ed7a7cfd77e6e19017901],
pack [0x25050000fb46f00000057fe998006000000000000000034063fc000fb4af00000056a2149145414005090a82790d79039169c8b5510a28a2a0b64905493a8680035168288440ea22a803c5f020060006000dc7fd1ba1fe8600060000c000bfea7430002c25800030002e5800030002e32a7fc080001f012003c0060be3fe2cc58f79fffdbf600003e28087d01190c3ba04192f9d102780c185c7a150f89b03fcfe1fbbee00000061000300040000c08430cbf000180004008000000280001e0003d41802002000008000003000086680f820004002002e4ffc40341ff351f8400000009e17febfbad0180008047138099f157ff3bfee03d00100,0x1fe73dad0309ccb4081edc0c7700276990207f9cfed03d9b00407f0607f02660001380cc60000003f00000fc00022689884041102640040010000000000000c00009c250401eff78001f685e8680017ffa6780060000]] [ pack [0x230f83fe07c003c3540004d7ee0f4f760007a3d4fb107a7d6bfe515ff5b43ff7eff1f373bfe11f00c000b565e0000303e1778fb600303ff80f3],
pack [0xdcbdff67ffe033fcfffa021cc800e00b0880b105c28fb1005c2a0541f02b0281fd60cb390ec43ff875f01ff0000000030f380000f8783fcbffb8f8],
pack [0x2009800204ffc303542137fffe00b08804e85c20fff105c2205a0f02c42c1fc6ed5c3d13bc2f80501e00029bfff003007e01f00803dfc003f0f],
pack [0x2089800004c03c3ca3e17b281000b0880ff8582004e105c2375bb1bace7bf88a744f8ce003c11f0ac044fd6400000303e1fe0071801000180f0],
pack [0x30003fc003ff024a3e100000000000000000008000000408ba0405d00bc27658b0def6fc00040a0200000000808fffc6000000820034004704],
pack [0x80000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000]]))); let yx := (inflate 11839 2733 (minus hi lo) (lookup2 2733 31 66 10 [ pack [0x771a2204],
pack [0x1ddfefdd],
pack [0x622d936f],
pack [0x1804000],
pack [0x58bf1f19],
pack [0x6e738bde],
pack [0x24023981],
pack [0x53fcc61e]] [ pack [0x1fd],
pack [0xaf],
pack [0x308],
pack [0xd5],
pack [0x191],
pack [0x194],
pack [0x180],
pack [0x277]] [ pack [0x60000120003825050000fb46f33869b57ff9b980710006000012000383406174000fb4af33869b5661ef93fdeffffa7ec57f806237bcb39a49cd30f7a9fef7ebbe68bfc0313ffc539a69cdefd5ddfeeffdafffff833f833fff3bff7fdfff8f7f8f7ff677bfea77fd9deebfe3dffd9deffe3dffd9ded7ffc00cbff37ee3c639fd65891e41c8e37016f782409ffffe1d7f792fe66f226153c6c060a8246f19781c7efe7abbfc0301fc678043be1e1effe0fffbffff3f7bcffc600104b97bff426012657fffec80403be7fc1604ac155e4670255240558a8212c2000204a09029ae802073ab4b65cbebc98e160340032ffa7d9d67ce8ffff39881c82001ff2fb3ac,0x1fe73dad0009ccb4080edc000000276990207f9ceed0180000407e4a03600040001c008e80a04003f00200fc00062f8b8c6041302e40070010000014000500c03809c2f0410ad568001f685e979831577e6f98071000],
pack [0x1f40c01c1ebf35cbfabffbe2fffdffb57fa808601967d1f40c01c1ebf36cbffdf6eff62fb3e69bd4020348320000050808003d9dc8034865a4320101941900160801001bcec003286594320041000000004000000000000040c0008020000000000000000000000000000000000000000000000000272a7ffffbfffa43ddfdfff8fd0e00dbfbfe8e05024094fffe0d3f782fee6f3e04f826d062e7e40f0078185eae0d45fc0301e00000bfc1fe1eff80fffffc13ffffcc480fffe7c7e0007ffffff87fffe17ffc008001ffdbffea21b9fc2aade7c8ff87cd3d3ffdfff12002110ffe5e0f7fffbfdba9effec7f04ffe758e100471ff8ddf77ffee60114e010200,0x1fe73dadc18bccb70f0edfc477c3a7699c247f9ceedf1f9bc6f97e6b7b68105a1cfc78af99fb4117f6c245fec78a02808018202c09a7f8e00000000264c8a030bd000df47fdeff7beddf6c5f97dc397fea038601967c],
pack [0x1f40c00400b925012291fb42f4c5960540000060190051f40c00400b93402000740fb42f006000d77fef6cf3d1c007fefd7fbf9dff474ce7b673bff7d679e8ffbefbbfdfcec007ace79673d1d5ddfb33d7e41881fdc1fdcdfff81bfffe01f181f18439a9c6d5c90e6a73fc7c610e6a73c7c610e6a73fffc3f737b367ffe23bcd6783ffffef3e3f7ff87dbff81433e39afefdb190e3db07d96f9d181fdaf6fdc395088544fffeffe3986e403e1875a903fef802caffffff1390011c9024c4826012628582120043e699121624ac00d0000030000873007a304040fdfb5e4fd44030218059c0004080001e01384fb0218ef1effc4e8849939881c99feeb1fefdff,0x400c1820083070e03c477c000001c0400000e0f079bc079426b7808105a1cfc78ae98bb411406c24502020000000018202c082000e00000000264c8a030bd0000042c400000e81f685e97840940000006019004],
pack [0xe0a527e00038250500000d5d100000054055f793f3000e08b27e00038340600000009dd1000000559e10fd06100005893a807f9dc843dd6dfeb6cf087e8308164997403fcec003fd6dbeb6106b320110065000007cc07cc047fc00b1fc007080708009884efffc026211401c2002621001c20026212f2a7c087fcee4ff06383d65841c41d8c3f090f282409cfffe0d3f792fe66f226153c68060a81c5537023c6af7709a0001001c239143be878a569c0103fed900000390654287d7c2d47d9fed9800006c00003205500004002a71b9ffeaadf7dd7f05dd7dbf020481202811479e2da577a5db5f9f61e0030003059b77effc4e4fcdd4eb78140000b32efdff,0x40003000080001e000c77000000100000001e00259b0040434e049026701cfc008e80a241140082450000057d5f7fe7d7f27e40070bf8000014000500c03809c200000000000001bba268800140157c793f3000],
pack [0x1a1800007800000540f202e33a69bd4000000c000000034180000780000002091f202e7f9ffb56a2179175414005090a824000790091084885510ba8baa0b6490549200000005108288440eb32a803c5f000000000000dc7fc1bb1fe000000000000000eea740000002400000000024000000000272a43fb484c805e1dfc3ff8f40c00c7ddce080008080300021040000000001e04a820100247dc302e00000000076403f46400cc0003808000006000003d35c0840027900018281d2b80000007fa7d92a8170972afe9db53d50f5600355208400000a29240fdfb5fff85ffb3810c56048092304000e0011045da7588729b8044322000000440214e514e53,0x40002000080001e000a0003c800101800001e0020000686838684912e6040000713e7e0000008000001000000000000080000000000000993200000140c78a000a013800004123e405c97183140000000c00001]] [ pack [0x39c7004efffe0],
pack [0x2663f9c7008e0000f],
pack [0x3c638e00e001e0],
pack [0x14000000]])); Veto.mk 11839 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xfffc03ffb,0x4a97ff81f,0x4a97fc01f,0x3fe0],[0x1fff0000,0xfffc00000,0x0,0x3fe0],[0xfffffc0ff,0x4a940ffff,0xb56bf3fe0,0x4a940c01f],[0x4a940c01f,0x3fe0,0x0,0x3fe0],[0xb56a23fe0,0xb56bf07e0,0xb5680c01f,0x3fe0],[0xb56bfc01f,0xb56bfffff,0x4a9400000,0xb56bf0000],[0x4a9403f00,0xffff,0xfffff3fe0,0x0]] [4, 24, 40, 50, 68]) (let caps := (lookup2 1524 7 168 16 [ pack [0x6c],
pack [0x33],
pack [0x8],
pack [0x7f],
pack [0x8],
pack [0x58],
pack [0x2],
pack [0x8],
pack [0x5a],
pack [0x8]] [ pack [0xf094],
pack [0xf0b0],
pack [0xe060],
pack [0x95fc],
pack [0x200],
pack [0xd612],
pack [0xc691],
pack [0xd620],
pack [0x9abf],
pack [0x1000]] [ pack [0x2b200001e000063ef800000087002004301f78000000865640000202800861d920140007e200193d75d7f01c800fff3013de000007000a001400103f87fdf947dbfa7e51f5fef3ef3c867081000077d00dcc1bbcf219c2040001dfba01306e0712857c080016cc04003b1e61c4000dbdd6dbfffe120580002008b0401f5bb703b5f6f7f07fd7eab7bb6a7dff3200e315facdb2e3daffbbfe06ed43ff46fdef077fff8000014022412f0005ffd4bc1fbdeedf03b5fa7ddfe15fddd76bbee5d],
pack [0x400001c88030fc5c18a0bc62863d0d807e2d4180bc620080000114ba1b015122c24d000044c0369a57f0048880003660001052c019843309b3803f8548d96b4a9ade5ad1a6d6ed78833820325077508cb807b5e20ce080c941dd9a10e41fb7403ab80610801402687bd81d3f12eedbbb59ffff091149000000144884044b2a083400e42020c0a1814204010056e30100cd80830001b00082c22006020d80467fffc8080058840209002e40003a084002874240320d02e082db1029b2c40],
pack [0x1c00001d000066dd800000087af78043036e800000086038000035cf0086113e0140007e200193165f8001c00300047e800000007000a001400101ffd4ac79eee9fd9e7bba7dec5512ffc810000061af478171544bff204000018835fe05c004739780800037404003c0080c7c006dbbb2c0000120580002008b04004a448024805001020205d28045480004e0f030b05fad1632410341002d20042c981900280000000014022412f0004402b44084030a00248150122ae82db103df2d40]] [ pack [0x4e461301fd67567c601300f8758085910010f40c8],
pack [0xffafa308006c3ec0e7a73d3f800208211011000000],
pack [0x90080708000000001c58e2c0075a68619013404008],
pack [0x5050000048248089004800080080701024060000]]); let marked := pack [0x20000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000002000000000000000000000000000000000000000000000000000000000000a00000000000000]; Trim.mk 1524 [caps.take 5,caps.drop 5] [ pack [0x80ceefffecc23beeef3bfaff7dffb9d7d8f77ff3baff7d019ddfffffb36fb1953a1aab4ffeaaef73eff80dfd3bf7fecef7ff46676fd2ffa5fc3bf01ffabf67bcff7ff9ef3fdf7fd0d27f4b83b7190c2f96389d4349fd2e0edc6430c5f2e275b0c56263b7fc716393f838c7e6cb08336eedae0001ffffffffffffbff79ffff8ffffcfff1fffff5f7e7efdfbfeffff1f7fff7aff7ffffe7ffffdfffffbfdf3fffa80007fffff7ffffffffb7dff7fc7fffffdf8ffffddf3ff1fffbffffffdfff],
pack [0xffff7fffffffffefffdffffffdfffe7dfff7fffdfffffdfffefffffffcfbffbfffffd5f7fffffffbeff80fff7fffffcffffffffcf7ffffffffffffdfffffe7befffff9efbfffffd6d77ffffff8fe8ebff77fff5b5dffffffe3fa3ae7fffffdf8fffdfc7e1ffffc7e6ffce7fefffff36eedae0001fffffffeffbffbfdfffedcffff4ff51fbef57f7e7efdbbfeefff1fffff7aff7ffffe7ffffdfffffbfdf3fffb80007fefefffffffffbfdff5ffc7eff57df8fffd5db3ff1fffbffffffdfff],
pack [0xfff1fc3fdb196769d4ff0124cd22c7ef3596ed2e1db0cdfd3bcf6bf88ffe6f17dfe7fffff1fa9833eae00c1c7ee334c74801fbffff3fff5fb525321fc74ac68e4e9bf845ba278016d77fffffffef8ebff377775b5c1ffff5fff63ae23defe168ffffffcffdefffff9efca280bf87f30e0c2c0001fffffda68bb11ffd81fa90d4f545651b8fd5506e1a51c11a40a80b6b927adb77fbfe35de0ca43ffb280140fb80007fffffa56b75bfed91ffd487f3f7f1b8f7f7d8018009013fffc001100],
pack [0xfe9de7b5f1fddf2ffae1fddbbdfd37fef7b3f85ff10fbdffe7f8fe476fbdebbfffffffffebbf7dbaaf980fbe6fdb7fcfb9cfffffffafdafffedefddfbdf58116e5bc01a393eeffd6d707fffd7ffd8e91e77bf85b5dffffffffbe3a67ffdfdcd8fffffffffffffffffffc607e003cf008802e0001ffdffffffdeeffffff5ff4bfbfcfef17ffff6a367a607aba1bff02d0927afe7e5ffe7fdff5d77ffaf5f197fb00007ffef8fffe8f4dffff1fffc6ffffc0d8dcffd5f12c1fdc397bebf5def],
pack [0xffffffffffffffefffe7df7ffdfffffffff7fefe7f7ffdffffffffffffffffbfffffffdffffffffbeff80fff773fffcffffffffffffffffffffffcdffd5be7bef3fff1efbcffff80970013727ffd8880440094025c004dc9fff62280080751b0855293f7fdc133f3fef8077ec0fcf12cc4ae0001ffdffffffdeeffdbffdff4ffffcfef1effff64367e607bfe1bff02d0ba7aff7e7ffe7fdffdfffffbfdf197fb00007ffefbffffef7fffffffffc7bfffd0d8fcffddf12c1fdcbfffebfdfff],
pack [0xf9ee7b7b2ee78ae2a71effc715e2f8005e7157f1efc715f3dcf6f7c7f000bdb9fc1a8067e6cd2ff965800fff777fff0017ff826027406a80d7c85fdfffffa438bffc290e2fffa156c37ffc0c380e0e3e237fe25b0dfff030e0383867c5ff8848ff8d4c4e0f7ffc6e07bce7fefffff36eedae0001ffffffffffffffbffffffcffffcfff1fffff7f7e7efdfbfeffff1efeff7aff7ffffe7fff75ff7ffbfdf3ffbb80007ffffffffffffffffbffffc7fffffdf8ffffddf3ff1fffbffffffdfff],
pack [0xffe07031133dc721909c3dc085e010283790c109cd8085ffc0e063c220906fbfcf0784e7e1dd1cb820800e1e6ecb35c10800e160a7214a4297c41fdf854080060498000182268016d07fcb83b00a043e177c8f5b41ff2e0ec02810e7c3f23dc03f8544380e1fc81c673ce7fe7f5f0060e18a0000d7aff2ff7fdffab77f7bbcffbc049f1fdeff7f7e7efcbbbaf6ac1fffff78a57fdfe0123ff049fffaddf3ff0280007e6f6c7bbe9fcdbb7e157fc5e7bd6df8bfbd5533ff047fa2003ffdfff],
pack [0x81dfeffffee6bfef6ffbeebffdfffff7faf7bfffbefffd03bfdfffffffeff5bff1f77fffffbbfbf965f801dd19c4cac8f7fe5c9f5fdebfbd7c3bf31ffabf63acdf7ff8eb37df7fd6077d7fffefff8ebff77f7f581df5ffffbffe3ae7fff9fc38ffffffffffefbffffffce166ffeb336eed80000030610e38ee3ba16484a4480243ca700120000f00048d3844af5315656d081e09241e69e1fdd7c00074f2aff800000383870e31d8ea124c402b4048003c000a0800f25f13fe9dfffffceff],
pack [0x673bdeefff5a7eeffd67423ffd3fcffff977fad6727ffcce77bdde7f5ffff3972abd7b9fff32ff7beff80fff7fffffcfffff7fdffffffffffe7fffdfffffe7befffff9efbfffffd4d467c7dfd5ab8eb9f5477f53519f1f7f56ae3aa73f1ffdc837fdffedfbfffff799fc07e0ffe7f36eedae0001fffffffffffffffffffffc97f5cfff13ffdf7b7e7efdfbfefeac1fffff7aff7ffefe7ffffdffdbfbfdf3fffb80007fffffffffffffffffffffc4ffbfedf89fbfdd73ff1fffbffffffdfff],
pack [0x1ff7bddff5ffff2ffbe7df7bfcdffad3ff97febe7f7bfc3fef7bbdbff567ffb9f57cb67ffeeffbfbeff80b77773fff0fffffafadbff77feeffffffdfffffe796f1fff1e5bc7fff86171cfcfdcff78497f77fff185c73f3f73fde12e2fff8fc78daffffdbf7b6ffed99fc27fefff9036eedae00016ad7a555b56eff9bffdff4ffffcfff1fffff7f7e7afdfbfeffff1ebeff7afb77fbfe7ffe0dffc7fbddf3ff038000215155a56b75bfed91ffd487fffffdf8ffffddf3ff1fffbffffffdfff],
pack [0xff3f9fcf2fffffe2a7fffffffd5dcffbfff157fffffffdfe7f3f9eb95ff7fe3f3ffdffbfff77ffc3eff806ef773fffcfffffffbfdfffbfff7fffffc002b566bcb163a9af2c587d56d77cc7ffcff78ebff647f85b5df31fff3fde3ac7ff1fe1f8faffc7f9e3fecbfdf7c0e7fac0ffd36eedae0000962d92cb72ddfab77f7bbc7fbfcfff1effff7f7e7efdc3fef7531ebeff02fe7fdffe7ffffdfffffbf5f3fffb800014b4bb92d6eb7ffffbffffc7bffffdf877f7ddf3ff1fff9ddffe3ce7f],
pack [0xfffffffffffffdeffffffffff9ffffffeff7fffffffff9ffffffffffffffdfbffffffff81ffff7fbcf780fff7fffffcffffffffff8fff5ffebffefdfffffe7befffff9efbfffffd6d77fffffffff8ebff77fff5b5dfffffffffe3ae7fffffdf8fffffffffffffffffffce7fefffff36eedae0001fffffffffffffffffffffcffffcfff1fffff7f7e7efdfbfeffff1fffff7aff7ffffe7ffffdfffffbfdf3fffb80007fffffffffffffffffffffc7fffffdf8ffffddf3ff1fffbffffffdfff]] [(inflate 1524 6 (marked) [ pack [0x24],
pack [0x3b],
pack [0xb],
pack [0x4]]),(inflate 1524 6 (marked) [ pack [0x4],
pack [0x3f],
pack [0x34],
pack [0x0]])] (inflate 1524 6 (marked) [ pack [0xb],
pack [0x3],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0xb],
pack [0xc],
pack [0x30],
pack [0x34],
pack [0x34]]))),
(let baseCode := [ pack [0xa1b2969e107305a6c218c1dd30d4bac8a37616c2d8246d2da5b986a5d8b64246c85b05b05b0b6102116c2f391a5184d9924ad91090fc44aff4082c848d3240a48bc831b2918dac88486e9c8324b6424699205245e6c848ec88487616c20422d91090f5ea6356d683546ae7aace5da7b1565f223656246446d6311545bb30d4b71147ae5866a5ec20422fb40838e5231b22121ed9171f5cb0cd4bd9091e3448c6c8848771147616d2d8b6091b0b696d2dcc352ec16c0b642d85b05b0804111a7234a309b32495b22121ff4529f90041682469c41a24d384034223cec8848768246c2d384034223c82b228ddad84c7c6a24636b22121bb10ed06486d68a3b45b25,0x1bb57bb76afaf6bb6727566d39699dddb4bbb72abaf6bb6727566d39699dddbcbddb4ba2e9c8e36eeeeeedcf774e471be79d2bf9775bb7cb3a53726eb76d2da5b4b696f6bb1b67dbe691a6585ee6926d7951b1feed4bbdd34c3565ee549badab2e35af2a363eeeeeeeeeeec6daeecb62fddabab7775b4bb820d0ad2eeca627dcaaab6355b4bb820d0ada2f64d55d169555ade2f6e2ee2fb6d15b0b617a2e2ee8bf8a22d8ad468ad15ed17b26aae8b4aaad6f17b717717db78bd85b0bd17177c5fe75578bd915a040765582acab256e9a37a36c15641565b65b30a54557cc295155a7841cc169b0863074da25ca5d31],
pack [0xbe077345a6235cd87318bf36c4e6f35dd9cdfbbf77ffabf57e76b7b76fcd777bb7eb7ed7eafcb6b3dfabd60c8956a748ba9f2aace7e963bfeeb79aeeee4dad1efdb67004d38f155673371b28efcd777726d68f7ff92e6f955673ddf96d67bf2aace6b50dab379ef9ffc9c06a9cf12ab73ca4ce00c8b499c78aab73cceed6f7ca9333996b53b796d67bffeeb73809a7e5559cf76baee732d6a76f25cdce9169f955673ca933cdf8bf6fddffeefd5fabf3b5bdb95f96fddbf57ed7e3b34bbbec1912ad4e91753e5559cff118cbb5b5bdb2ef70d30b6ee1d9a1777ff955673db2efabee1d9a1777db7cd77671556729c48b4e3c5559ccedffbdf6f7f9dffe57e77,0x1c6abff8d57db39aededdaf6db3fb7ffeefff8d57db39aededdaf6db3fb7ffeefffeefefeddae3ffffffffbfff6ed71e4f31cad3de7ffc9e6395a7bcfffbbf77eefddfb39abf3ef6b25c9696edb25f5f96ebef7da47abb49ebadaedb4fd738304da7f2dd7defffffffffbeb7ef1413d9a297773dd6feefeb75f7aef1413d9a297773dd6feefeb75f7af3bfda5cff3bb3b34f3bff9bf9bfffadfeafcdfe79bfaeffba77aeffba77adff9dfed2e7f9dd9d9a79dffcdfcdfffd6ff57e6ff3cdfd77fdd3bd6ff5dff74efd7f5bfafeb7fe93979979dfdddfd77d77e2bd677ff8af59dfcd16988d7361cc62f9915581ce65],
pack [0xc37b33c730df8cf1ee6fe740000009a144d002204451220440840908441085122008808808810c0944220604b562082344904202423c2843fa22210a2707026621023cdb40e69901211b86013010851383813310c210a261012111021812884202423063010bcd8af127d136052c120330c3f35b6f303e6b4ca0330c688121100001c16098c8618128871a223e3681c8404847842c2782c13190c2144f0e6062101211000010020044111448811022042048421021011004408808a011808c096ac4104689208404847f32143a411100003c682b8278d0097011a6101211000022078d0097011022685134101210e373031a64048468896315d2a4d9668c08e0,0x1ab129156250294c505060c0948340c88819156250294c505060c0948340c8881c88c10a648a952444444719232454a832c6324c41c910658c649883922304608c1182294c368c602d2b4b60c12d2684d24363393a9c606d51460c12a1a1e6fdb41c9a486c6444444444140079ab6d00957011e14208c18921b18f9ab6d00957011e14208c18921b18c00200000810000004002200200392202801001020022016882220168822202e001000004080000020011001001c910140080081001100b44111014402d104700c606018c0e7644bc4a303130300d00e898c3303a2630cc0f1cc37e33c7b9bf9de1c04ec4785],
pack [0xf01f8bc3cc19e2f0700c7047f9bdd99832f18210420ca104208bc4e6c01160ca1e086086084117c4f3a1078f7fffc79ffe7f45f139bffdf7f191a2c1978bf13f9d61b8dfb8c79af89cdfc7e5fdd160cbc5f89fced22c1962f89cd0822f89e745f139bc3ff1cf8c446cd7e1f9c63c6df08e37bb9bf3fe3773cd5f08e378789cd1f2ede2fc4fe6e2f89e771191bc3f7188be2737c30797c5f89fcdc5832f87fc722f89cd1f2ed1823040108328410821045e27362822c10f04208608de6b776f1effff8f3ffcfe8be2737fef7b7cb68d1e5db8764f6d70ef35eeed862f89cd1e5da1070ef35eeed61a660cbc6f89cdf33fe39e6be27378044088b9d4c010820800,0x1fddc91fbb961ef73fbfbc3b6ff8fec884191fbb961ef73fbfbc3b6ff8fec8841c8801025b653f24444444c322db29f8fdffb93f3bc911fbff727e77922004008010021ef701e378dff7fdfc36dff1f4cdb018bedfc76c363efbc36dfc7dc6cffb1899b60314444444462be271bffef35feeede021c80186d80c5f1bffef35feeede021c80186d80c5c706178fc8503f7e347062306307921818c11830a3061c0c64da1c0c64da181e3830bc7e4281fbf1a3831183183c90c0c608c1851830e06326d0c0c3818c9b70043020086067bf2fb2e0810c8100300204720cf3811c833cf0f30678bc1c031c1e2fe27f378a]]; let ends := pivots (width 3957) 15 baseCode; let startsPilot := (width 3957) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 3957 startsPilot (fun x => ([ pack [0xfbbdcf483488e9600aaaa40760a4070cf53539ffffe20ffb7f769b55ffffc09ebfff],
pack [0xf3b9cdbfdbffd9fffeba5f3fbc5f3ff4f13e1fff7fe20ff97f7e9b55ffbfc09e3fff],
pack [0xfb840ff4fdf3f9fdba9af93f5cae17ccf53e0aafffe00f5b7a5e9955cfcec0002bfc],
pack [0x83dc2c3271ff9a256aaae10f0f9387854013fd00002063a057000402020008e9487],
pack [0xf83c0ffffffff19ff492a01360a0130c05013fd06ba20efb5d768b55f035409ebcf3],
pack [0x63b1cd3fda64c87ffc305b389c5b38f0012b2663c6e201c3487e1355d9c6c080abff],
pack [0x20080318fffeba572fac572fb4b13e156f944001c16a1e1354dfdb801ab73c],
pack [0x9b8dc2dfe7fc28600aaaff2ffcff2ffce03d207fffa00ef87f789b01bfff401e3de4],
pack [0xfb8dc348344431980820fc34d8fc34e8540a005cb9420f3a374888002679809e9688],
pack [0x8340fbfcbb9719fe69afb0ff4fb0fdcf41120016b220801200498047eea80000003],
pack [0x63318c37fbfe8007e4100630080630200526001e94c0010210020010011540908a1b],
pack [0x90080080000000401000010804010810a01f20000000008005200201000000000040]][x]?).getD 0) (groupPaths 7 (width 3957) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x13f03a7e077fe007fe0dfd3f03bff003ff06feffffeffffff7ffffffffffffffff10bfffddfffffffffe0bfffe004017e002b80c7ffffefffff4aabdffffffffe1fffbffffffffc3fffffffe5ffffffffffffffe5fffffffffffffffe3ffffffffe0ffb07fce76f741c6be783bffff0717cfe0e77ffc1c6be787ffffbff77cffffffffefffffffc1feb03fffeffffe1ee63fffc7fffffd7ff71fffbffff8719ffff99fffe67fff913fcf0733fffcfffffe4c07ffff7f01fffffff9933ffbf83ffecfffe7ffff7fe267ff7f04cd9fffcfffe6507fbffe3fffdfffffff80cf807fff5ffbc7bffff877fffffcff7ffff0f7bff7ffffe63fffc7fffff77e1ff]; let hi := pack [0xc0e8581d0801ff801f202c0e8400ffc00f9010000100000080000000000000000ef4000200000000000400001ff30e81ffd47e380000100000b554000000000080000000000001000000001a000000000000001a00000000000000000000000001f804fc0229919905943910935268169324829919905943910000040088300000000100000003e014fc0000000010119c00038000002000800000000050660000660001980006e403008cc0003000001b3f8000080fe000000066c4004044001300018000000158800802b326000300019af804001c000200000007f307f80008004000000030000000300000004084008000019c0003800000881e00]; let ij := (mergePlanes (inflate 2025 1565 (minus lo hi) (lookup2 1565 7 177 12 [ pack [0x12],
pack [0x53],
pack [0x2c],
pack [0x7f],
pack [0x35],
pack [0xe],
pack [0x0],
pack [0x7f]] [ pack [0x826],
pack [0x2],
pack [0x7c9],
pack [0xfff],
pack [0xa71],
pack [0x3f0],
pack [0xeb1],
pack [0xe]] [ pack [0x1fdff7ffffffffefffffffff2000dff002ff69bdbfb4ded81fffffe95e5e7e4af0b6c8fff844902040007e45524015405d1154900550175ffd002043d003d2ffe801021e97a000e8ef6dff4007ffe0481208008040040008008000000802e01ffdfffaf5f62d63fffffc820242009010100017ffffff28809102001e2001088104004240200000004844120200005e008413fde240440025044084122110440023ffffffffaf3ee2ce27fffffffe5402822001fffc880502020080000022080800080020],
pack [0x1dc777fbffe13eefbfffc27ff002ffd002fffffffffffff8007fffffefefefff7e7ffefff80000000000000000000000000000000000001fe0e3fffc2ffc2fff071fffe1785fff0706dbff7807fffffffffffffffffffffffffe000027786000781f7d0a09d29f7fa0000000000000000000015acfff0000003800038000000013df00000000000000000000000001c00001ffc00000000000000001c00000001e0002f9c07dfffffff80ffca74e0000000000000000000009de00000000000000020000],
pack [0x1f9fe44ed75fffc8d5aebfe23002ffffffffffffffffffffe0612c20525276029136c98b2889204080007e8aa4802a808022a9200aa02006e0ffdffc2ffc2f3707feffe1785fff07076dfff807fffffffe0800804004000800808020d0859fff87e082f5f62d60805ffd240484012020200026a53000410120000000000011062820a480c40000009088240400009e3b03e0002480800008083b03e0222080000001fd023f8200000007f00358b08805000000fffd300a04042150041844101000119440]] [ pack [0x3c1e0783c7feffcf4ff3d00000000f9f3ec002fc00],
pack [0x1ce351606a2c1e40000000000010020078f3c3dfd03ff],
pack [0x1ce010000200c118030800c2001002007efe18202fc00],
pack [0xa09c14101e000000000000400800810020000003f]])) (inflate 2025 330 (minus hi lo) [ pack [0x3ffe8a115a8e10e45ffc3fffffbffda000781824087fdf7fcd82e01701c9c0895840a0003f0ff3d0dbf],
pack [0x12a5fabba5debbfff93fc000000680079008ffe4797fdff6f3e900088000090200130fe3fffffc3003f],
pack [0x1008a01008a733ffffffffc0685a79000e7c077bfdf4032690fc880000624013f00fffffffc3c00c],
pack [0x2d5a05445a2144000000000003f978104e700000000020090c16f0377ffff0d9fec0f000000003c3fc0],
pack [0x5440121ce132003db646c0005b04e04e00206bf00400002ad95000000034001a0023f000c1c020],
pack [0x105ce0121ce132003c000037967f0000407c2703f00490242f27d61f9f9014012af1e3f000c50b40],
pack [0x3ffefa31fede31ecdffc249b90869a5fb1fb183d8900ff803dbd10227e3636d8becc50e1c0fff3a36df],
pack [0x3ffeff75feff75fffffffffffffffdaffffbfffdfffffffffe7fefdd9fcfcfff5fffafffffffffff93f]])); let yx := (inflate 2025 330 (minus hi lo) [ pack [0x1008a01008a132003c00003600000000121409680800903e80fc201c9cf76a7bf5f1c0000000fff7],
pack [0x3ffffffffffffffffffffffffffff81ffff7e7dbf7fffffffffffffffffffffffffffffffffffffffff],
pack [0x3ffeff75feff75ffffffffffffffffe000000000003f5fc907c0001501c9c9020853af0000000080933],
pack [0x1008a01008a000000000000000000000818240800000000000000000000000000000000000000000],
pack [0x3ffe7a31a47f758cd8fc3bfdffbbf017912a1835090020093420000001c9c6db5ecda0e1fffff18091b],
pack [0x2d5a85445aa1446cc7e03fffff26181ffffa183d093f7fc93c17a0151fcfc6db5ecda080000003b391f],
pack [0x12a47a31a45e319ff81fe01890d9e7e820d5e7caf6c0a036cfdc5feafe363ffdfffeff1e00000f4f6e4],
pack [0x1008a01008a132003db646f6007f3ce0cffe67fff5ffff3e3ffffe1f9f926a1335ffffffffcfcff3]]); Veto.mk 2025 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0xbfffffff,0x3fffffff,0x3fffffff,0xc0000000],[0x7fffff,0x3f800000,0xc0000000,0xffffffff],[0x80000000,0xc0000000,0x40000000,0xbfffffff],[0x7f800000,0x807fffff,0x0,0xffffffff],[0x3fffffff,0x7fffffff,0x0,0xffffffff],[0x0,0xc0000000,0x3fffffff,0x3fffffff],[0x40000000,0xffffffff,0x83803c07,0x40000000]] [24, 69]) (let marked := pack [0x100000000000000000000]; Trim.mk 98 [[ pack [0x96400800000000704a0ae00],
pack [0x3febbff37bfff7bfdffffdbff],
pack [0x400018c4218c0000000000],
pack [0x3fffeffffffffffffffffffff],
pack [0x4100000000000000000000]],[ pack [0x74111042082422220102444],
pack [0x806603194c319993cd5323],
pack [0x4000000000000000000000],
pack [0x7c0770739ce73bbb3dd7767],
pack [0x4100000000000000000000]]] [ pack [0x3ff9eff0f7bdef7ffffffffff],
pack [0x3ffbeffef7bdef7f764fffece],
pack [0x410ffef13c0f10502184fff],
pack [0x8228ffe84000847afff305ff],
pack [0x3ffbeffaa4800a4ffffe79fff],
pack [0x3ffbe004f7bdef7fffffdffff],
pack [0x200001781e17fffd086a00],
pack [0x3ff9e00ef7bdef78000bff000],
pack [0xf3cffef7bdef7889ffff131],
pack [0x3f8a2ffef7bdef7ffffffffff],
pack [0x3ffbeffaf7bdef7ffffe79fff],
pack [0x378a2ff2c63dec67564638ace],
pack [0x3ffbeffef7bdef7ffffffffff]] [(inflate 98 1 (marked) [ pack [0x0],
pack [0x1],
pack [0x0],
pack [0x0]]),(inflate 98 1 (marked) [ pack [0x0],
pack [0x1],
pack [0x1],
pack [0x0]])] (inflate 98 1 (marked) [ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0xfb4b777aed16947a48ebab4a3a51e923ff],
pack [0xf6fd6da7fadf957e5dfb9bdefe55f977ff],
pack [0xc0d8095062022cd8bb62891668b362edff],
pack [0xd80636fe618202180060650108086001ff],
pack [0xc0000000600200180060010008006001ff]]; let ends := pivots (width 136) 31 baseCode; let startsPilot := (width 136) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 136 startsPilot (fun x => ([ pack [0x68a00],
pack [0x16ba00],
pack [0x149200],
pack [0x12ba00],
pack [0x16ba00],
pack [0x43000],
pack [0x122800],
pack [0x0],
pack [0x100000],
pack [0x140000],
pack [0x40000],
pack [0x140000],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 136) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x1ffffca6fffff]; let hi := pack [0x147d04a600000]; Veto.mk 49 [(inflate 49 43 (lo) [ pack [0x2e7fe0fffff],
pack [0x51801000000],
pack [0x2e5fe0fffff],
pack [0x7fabfffffff]]),(inflate 49 43 (lo) [ pack [0x42554f00000],
pack [0x2c0aaffffff],
pack [0x53f55000000],
pack [0x7dfebffffff]]),(inflate 49 13 (hi &&& lo) [ pack [0x9],
pack [0x1fff],
pack [0x1ff4],
pack [0x0]]),(inflate 49 13 (hi &&& lo) [ pack [0x1fbf],
pack [0x160],
pack [0x1f9f],
pack [0xf]])] (minus hi lo) [] []) (Trim.mk 6 [[ pack [0x12],
pack [0x36],
pack [0x2d],
pack [0x3f],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] (inflate 6 4 (pack [0x1b]) [ pack [0xf],
pack [0xf],
pack [0xc],
pack [0x0],
pack [0x5],
pack [0xf],
pack [0x3],
pack [0xf],
pack [0xf],
pack [0xf],
pack [0xf],
pack [0xf],
pack [0xf],
pack [0xf]]) [[],[]] [])),
(let baseCode := [ pack [0xa8fa47],
pack [0xaafaef],
pack [0xd9bddb],
pack [0x843803],
pack [0x803803]]; let ends := pivots (width 24) 31 baseCode; let startsPilot := (width 24) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 5 24 startsPilot (fun x => ([ pack [0x24],
pack [0x24],
pack [0x4],
pack [0x24],
pack [0x24],
pack [0x0],
pack [0x20],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 4 (width 24) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack [0xff]; let hi := pack [0x0]; Veto.mk 8 [(inflate 8 8 (lo) [ pack [0x0],
pack [0xff],
pack [0xff],
pack [0xff]]),(inflate 8 8 (lo) [ pack [0xff],
pack [0x0],
pack [0xff],
pack [0xff]]),[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H1
namespace LaneCover.Pivot.Shores.H1
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 43 46) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H1

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 11542724608 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 12348030976 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 43 46) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H1.gone occ
