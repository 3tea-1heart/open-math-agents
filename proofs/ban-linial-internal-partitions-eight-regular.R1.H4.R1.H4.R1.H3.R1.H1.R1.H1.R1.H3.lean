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
namespace LaneCover.Pivot.Shores.H2
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def start : List Wave := [(let baseCode := [ pack [0x2b153ae56ae9ca75cadb574e53ae56dab8e47552],
pack [0x39549049ce2489209352712449049a938a452198],
pack [0x3b5c92496e64992492fbf324c92497df9a4d2592],
pack [0x24a36db6099b66db6c004cdb36db600265b2da64]]; let ends := pivots (width 158) 15 baseCode; let startsPilot := (width 158) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 8 158 startsPilot (fun x => ([ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]][x]?).getD 0) (groupPaths 6 (width 158) startsPilot (baseCode ++ [ends]) [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6])) (let lo := pack [0x37891d59d05af6babaf98294a5159502df86ce6d]; let hi := pack [0x144d0d10d96e7b9800f00b73dcc0078dc3068e0d]; Veto.mk 158 [(inflate 158 82 (lo) [ pack [0x3ffffa4fff985ffbfffff],
pack [0x2722c2449f8755f93f178],
pack [0x2727c2449f8755f939118],
pack [0x0]]),(inflate 158 82 (lo) [ pack [0xdd05bb617faa06c7fff],
pack [0x3fdd3fbf7d7feee6c7fff],
pack [0xffc5fbe2f8bb1ec6ee7],
pack [0x0]]),(inflate 158 44 (hi &&& lo) [ pack [0x81ffffe000],
pack [0x1fff],
pack [0x81ffffe040],
pack [0x0]]),(inflate 158 44 (hi &&& lo) [ pack [0xc4e00000040],
pack [0xf3fdeffe060],
pack [0xcce21000020],
pack [0x0]])] (minus hi lo) [[0x51880,0x8f35bf,0x6720,0x0],[0xf383eb,0x0,0x0,0x0],[0x1ff7a0,0x5ff7be,0x3ffffe,0x0],[0x7cf41e,0x708840,0xa0085f,0x0],[0x800015,0xa06f61,0x5f9080,0x0],[0xffffe0,0x800001,0xffffff,0x0],[0xea085f,0x7fdadf,0xc06f7f,0x0]] [4, 26, 30, 44, 57, 59, 78, 93, 94]) (Trim.mk 52 [[ pack [0xfffffe7ffcfff],
pack [0x0],
pack [0xfffffe7ffcfff],
pack [0xfffffe7ffcfff],
pack [0xfffffe7ffcfff]],[ pack [0xfffffffffffff],
pack [0x0],
pack [0xfffffffffffff],
pack [0xfffffffffffff],
pack [0xfffffffffffff]]] [] [[],[]] [])),
(let baseCode := [ pack [0x1821628d1118208260858a3458208260858a3450698228b1ac51a54f0e99292ac51a2ac51a2ac51a29392c1ab458a8b1ac51a65553c19594e468b4e556539594e5628d15628d15628d15628d168b1ac51a54f4589628d225834383a32b29c8d169cad55755594e56539a589c8d156962a58dc8d1cb10a8a22a28934b1391a4d2c4e46889890a],
pack [0x1b70d556555b71db6dc35559db71db6dc35559d53ab7266a1aaaceda64cd64b9aaace9aaace9aaacef6f698e5335266a1aaacb6db698d34a4ab33249cd29334a4cd55674d55674d55674d5567666a1aaacedb3350d55676d31b13131a694956664939c446734a4cd29393509565ca4d49350956401da950ca5432326a12ac8c9a84ab2ecef57],
pack [0x1924410419992492649104105924926491041056799262208820854e4c998fa882082882082882082939393e31106220882086d55b9391084022204944211108444104144104144104144104162208820854f110441042a72727272722108044409290666510844421191049041c644191049040839c904824120322092080c8824820c9cc7e],
pack [0x16dbbefb9116db6c5b6efbee96db6c5b6efbee98266d9ddf77df72938709004f7df74f7df74f7df74a4a4e09ceef9ddf77df7128a4e09ef7b7ddc7b67bdedef7b7befba7befba7befba7befba5ddf77df7292eefbbefb949c1c1c1c13def6fbb8f6ce19999ef7b7bded6efb6fb939bbe6efb6fbb6d10efb73beddaddf6df76b77db7dc888800]]; let ends := pivots (width 1069) 15 baseCode; let startsPilot := (width 1069) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 11 1069 startsPilot (fun x => ([ pack [0x706c01f420f],
pack [0x6178ac01f430f],
pack [0x6038c40024004],
pack [0x21402801d030b],
pack [0x4018c40090100],
pack [0x100c0000030f],
pack [0x6168280164000],
pack [0x0]][x]?).getD 0) (groupPaths 7 (width 1069) startsPilot (baseCode ++ [ends]) [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7])) (let lo := pack [0x7bf3eabdffde1fd9f6d9bdd15c06f65fc5e3decdfbfe4dfe6e7dc64868e5ffffdfffe7fffbfe92c40003abd97e0efcfe0c049a8c5cfa8c00e0c38a0e9cef283a73ffffffe928400012afeb2bc19fff3e6f578bded6ffeabbeaebff0ef6afb2ffff]; let hi := pack [0x931628c87da13d8b3c1a5d15406f05145e2de0dc2fc0030043000000000000017af0000600000000000008008008860000000000860000000009e000091780002000000000000000004000100103d1408568bd456f80a8b8aebf30ea2ab9058fd]; Veto.mk 775 [(inflate 775 484 (lo) [ pack [0x46450f84c46e73fdfcf5f9f9f77e030800001367950ff4a8dfc000080820000060001f01f800faafe7e00200210015102f005c039e3091400224010],
pack [0x10068c00e723d3cf10478975e031c00303fffd50a1cfccfe204080802600060001800f800faffe7e0000000029500010000039e30914002a4000],
pack [0x14d6cc0f843d6001c0c03801800e00001e60303fffd50a1cfccfe204000020000073001800f800faffefe002002102800000e9a300004f68ba79818ed],
pack [0xeb2932f01302918c02030202060081fce19fcfc00028000303001dfbf7f7dd9fff8cffe0fe00fe0500101ffdffdefc2aee101600fc61800605845a702]]),(inflate 775 484 (lo) [ pack [0xb00028c84c000724500c10000905c0c9c02322edd41020c7c0ab215323440000260000018a818a8008de005d450082ae4101601a064009205805a707],
pack [0xff0002bc9730000c42002e02016c2dec9d9a3f3fffe90a1ffccffbd7f7b5d59c7a6cc398f8f8f8fd7fedfe77df56a82ae410d623a0640cfa35985a72f],
pack [0xb2932c380c291f3c503d1000692dc106005c1d12294081083c5542800429c0385803cf82e502e528f121188208ae0206000c023a07e0cf830184072f],
pack [0xd6cd00680d6e0038fc00fdf8010203026000000002f5e00030000008082260001300070107010000000000002103d511ef29dc00004301ca63a58d0]]),(inflate 775 189 (hi &&& lo) [ pack [0x20e00401c30193000fffffffffe000000000000000000],
pack [0x4000fffffffffffffffffff],
pack [0x20e00401c30193000fffffffffeac10601fec240c12c3],
pack [0x0]]),(inflate 775 189 (hi &&& lo) [ pack [0x3c0a0030140c060c110000000004ac10601000000c12c3],
pack [0x7fc0a0f8014c020c0000f39e47bbeaddc781010c08f13e3],
pack [0x3e0e00701c3c1f3c11f0c61f844aadcc180010c08313a0],
pack [0x1801f1f00fe303c003ee00000000000001822fef3e30c014]])] (minus hi lo) [[0x22,0x2d,0x29,0x0],[0x3c,0x20,0x0,0x0],[0x0,0x4,0x16,0x29],[0x25,0x12,0x16,0x0],[0x0,0x1b,0x20,0x0],[0x3b,0x0,0x3f,0x0],[0x0,0x0,0x9,0x16]] [26, 30, 44, 61]) (Trim.mk 285 [[ pack [0x1fffffffffffffffffffff7ff5bfc001ffeffffffdfffffffffffebf7c0000ffffffffff],
pack [0x100400000000000000000000000002080000000000000000],
pack [0x1fffffffffffffffffffff7ff5bfc001ffeffffffdfffffffffffebf7c0000ffffffffff],
pack [0x1fffffffffffffffffffff7feffbc001ffeffffffdfffffffffffdf7fc0000ffffffffff],
pack [0x1fffffffffffffffffffff7fe5bbc001ffeffffffdfffffffffffcb77c0000ffffffffff]],[ pack [0x1fffffffffffffffffffffffeffbfffffffffffffffffffffffffdf7ffffffffffffffff],
pack [0x1a4400000000000000000000000003488200000000000000],
pack [0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x1fffffffffffffffffffffffe5bbfffffffffffffffffffffffffcb77dffffffffffffff],
pack [0x1fffffffffffffffffffffffe5bbfffffffffffffffffffffffffcb77dffffffffffffff]]] (inflate 285 11 (pack [0x1a4400000000000000000000000003488200000000000000]) [ pack [0x7ff],
pack [0x7ff],
pack [0x7bf],
pack [0x7fb],
pack [0x7ff],
pack [0x7ff],
pack [0x3df],
pack [0x0],
pack [0x7ff]]) [[],[]] [])),
(let baseCode := [ pack [0x8787a599d4ba7574e53ae55b8ed95d394eb94e5ae9ca75ca72d0ea5d38ba729d72a9c72e0e0e862352e9c5d394eb954e39662a96526a99753154b329665d4d549cca5952ae994d654eb94e5d54d64ce652cae994d64a574ca6b252ba65359292ba6535929a8ac29cba93ccccd53199acc66335911365d38fb53ae54bed4eb953d6efced7de65eb73e76b7adcf9da7adcf9dadb2e9c7da9d72b6d879be8e82265696a73672a6184b539b39539cd5b9cd5ad4e6ce56dad4e6ce54e7356f5b9f3b5a1b2e9c7da9d72b6d0d974e3ed4eb952d4e6ce56dbd6e7ced6d974e3ed4eb94d2e98e5358974e53ae553ae53975394d62a634d974e3ed4eb953d6e7ced239cd4,0x4e59a8ac3554cae9ca75ca72d74e53ae5396ba729d729cb2574e53ae539666aa4e652cae9ca75ca72d74e53ae53970e1ae9ca75ca72e8c95d394eb94e59aa9395d394eb94e5c1e0f3154b2ba6535953ae5397554d64ce65d4c552cca599753296516aa9994b2ba65359295d329ac94ae994d64a4ae994d64a6a2b0a66658cccd663326747464ae9ca75ca72d74e53ae539665d4d549ccba99868d74e53ae53970e1a3a32574e53ae5396ba729d729cb32ea65d4a35d394eb94e5a3192ba729d729cb332ea6aa4e652cca35d394eb94e5c38747464ae9ca75ca72d74e53ae539665d4d549cae9ca75ca72d74e53ae5396ba729d729cb47a974eae9ca75cab71db,0x2646a2e9ca75ca58612646a2e9ca75ca522326a2b0a4c8d43515853235174e53ae529294e39524a538e54c8d45d394eb94e59294e395266496494521251484991a86a2b0a4a29091191a8ba729d729494a71ca92529c72a61c391a8ba729d729cb2529c72a646a2e9ca75ca72cd2e463864a538e54c8d45d394eb94e59a94eb94e599ea5a90e4b2d49d38e54d38e54c386ba729d729cb5d394eb9],
pack [0x333333ccce76d8edbb6fb6f7df7d3b6edbedbf79db76df6dfbece73b6c76ddb7db7befbccccccf3339db63b6edbedbdf7df4e34ceeb1b723671a66624dc8d9c7499893d79daed7b2dbedbb6e4d7b364cc499daed7b3b4ed76bd9da76bb5eceda76bb5ecebefbeedb91b79b99dee73739fdce673ddb33b6c6ab6fb689aadbeda36fb3bbea9331b7d9ddf66df6777d6df6777d999db6355b7db549d3324e7db6ac3b36d95db475d69b6caeda2f6bb2f6bb26db2bb6a926db2bb68bdaecdbeceefb3599db6355b7db549accedb1aadbeda26db2bb6a936fb3bbecccedb1aadbedac9db44b6f54edbb6fb636fb6edb912dbd43d59ccedb1aadbeda36fb3bbebaf6ba,0xbf7befbebf7e59db76df6dfbcedbb6fb6fde76ddb7db7efb4edbb6fb6fdf74e3a4cc499db76df6dfbcedbb6fb6fde6cd9db76df6dfbcded3b6edbedbf7d38e933b6edbedbf798cc6e71a6676bb5ecb6fb6edb9cd7b364dc8d9c69998937236624f5fefcb312676bb5eced3b5daf6769daed7b3b69daed7b3afbefbb4dcf39b9fdce67766e6f69db76df6dfbcedbb6fb6fdf5c8d9c749b91b7376cedbb6fb6fde6cddb37b4edbb6fb6fde76ddb7db7efae46dc8ddb3b6edbedbf7dbbda76ddb7db7efbae46ce3a4cc499db3b6edbedbf79b366e6f69db76df6dfbcedbb6fb6fdf5c8d9c7499db76df6dfbcedbb6fb6fde76ddb7db7efb39cedb1db76df6defbef,0x36efb1db76df6ddd75b6efb1db76df6dd6a96fb6fbb6ddf67df7ddb77d8edbb6fb6ebecdbedbafb36fb6eddf63b6edbedbf7becdbedbb74c24df6df57db7d6dbbecfbefbafb6fad55bbec76ddb7db75f66df6dd7d9b7db74d9bbbec76ddb7db7ef7d9b7db76efb1db76df6dfbeb14d29d2fb36fb6eddf63b6edbedbf7b6cdb6dbb6ccf76b9675964dcb6fb6eb6fb6e9b3676ddb7db7ef3b6edbed],
pack [0x27272599c21004200802004904990802008004184010040020c9e108021004010024824c9c9c966708401080200801241264820c48219423241062024508c9060880911684020100008020080010204404884020100a42010080521008040292100804028820829211968a8894a51528954a2519931080220802000882008003220920810665910490406441241064412410188401104010000166408cd338ecf9100410005964880208002412024120220082000022008200090480c882482039884011040100001cc4200882008002200820000322092080c420088200800c8402480400200802008020080201201013010c42008820080032209208324120,0x41882082418484010040020c20080200106100401000832420080200106648304404884010040020c200802001064c984010040020c8c908020080041920c110802008004193c9ea4106210080400020080204010204508c90418809142320244548309012210080402908040201484020100a484020100a20820a454528a8954a22664646484010040020c20080200106508c90608a1195264c200802001064c993232420080200106100401000832846508c93080200800419319210040100083328464830440488930802008004193264646484010040020c20080200106508c9060884010040020c2008020010610040100083278420084010040092093,0x2622084010040056592622084010040058b9220820a4c4411041053110420080200288200800220802000c44108020080041882008002641244410411041049888220820a20820999888210040100144100400110401000499388821004010008310401000622084010040020c8546736620802000c44108020080041882008004199c01924e637cc980200080200093261004010008308020080],
pack [0xc1c1c288bdeffbdff7fdff36db69f7fdff7fdb6fbfeffbfedb705ef7fdeffbfeff9b6db707070a22f7bfef7fdff7fcdb6da70df370de585cb86f9b8db6172e19f6e36d08fbfdfefdff7fdff79fefdfb71b6fbfdfefd27dfeff7e93eff7fbf493eff7fbf4f7df74942e48eceee739d9cee673b9d112ef7fddf7fdff6f7dff7fdaddf6df76da236efb6fbb5bbedbee5bbedbeed77bfeefbfeffbef839b786c201305effbeffb6184f7fdf7fdbbeddbbeddbdff7dff7dfdff7dff6efb76b77db7dda177bfeefbfeffbef0bbdff77dff7fdbdff7dff7deddf6df76bbdff77dff7fcb7bfdb7fbfbdff7fdff7fdff7fde6dfefecfeebbdff77dff7fdaddf6df723bedc,0xdb6f7df73867afbfeffbfedb7dff7fdff6dbeffbfeffb6d27dff7fdff6da270cfb71b6fbfeffbfedb7dff7fdff6db870fbfeffbfedb7149f7fdff7fdb69c33edf7fdff7fdb6e0703386f9beff7fbf7fdff7fde9fefdfb6172e1be6e36d85cb8db4270cf5c6dbeff7fbf49f7fbfdfa4fbfdfefd24fbfdfefd3df7dd27675cecee673ba238b8a4fbfeffbfedb7dff7fdff6da6172e19f6c2e59c387dff7fdff6db870e1c527dff7fdff6dbeffbfeffb6d30b96172e1f7fdff7fdb6e1293effbfeffb6d130b970cfb71b6ee1f7fdff7fdb6e1c38b8a4fbfeffbfedb7dff7fdff6da6172e19f6fbfeffbfedb7dff7fdff6dbeffbfeffb6dc17bdff7bfeffbfe6db6d,0x25ddf7bfeffbfe986125ddf7bfeffbfe9046bdf7dd24bbbeefbee92eefbdff7fdff4f7dff7fdbdf7fdff6bbbef7fdff7fdb6f7dff7fda270db7befb9efbee49777ddf7dd3df7dc911777deffbfeffa7beffbfedefbfeffb70e1777deffbfeffb6defbfeffb5ddf7bfeffbfedb4c2b42183df7fdff6bbbef7fdff7fdb6f7dff7fdb6887b6ed82408328ffdff6ffdff6e1c3effbfeffb6df7fdff7f]]; let ends := pivots (width 5330) 15 baseCode; let startsPilot := (width 5330) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 13 5330 startsPilot (fun x => ([ pack [0x31a0e6418c02a62379bb7bfd59ffffe7f7e7bdfdf9c5f4beffd567ffffe002080002],
pack [0x2f5a0e6718f8fe62379bb7bfd59ffffe7f7e7bdfdf9c5f4beffd567ffffe30fb80a02],
pack [0x235a0e2700f02a023783b00bc49b5998100a015b86940540a85912572c72004000000],
pack [0xc0a0e6718f85c60169827be551ef7e66f747addd9185a4b4fed547ef7dc30bb80a02],
pack [0x2d40000000c8ec020000212591052c666d147a84411842484b244428930c10db00a02],
pack [0xc0000000008d4020000000080010800000000000000000000000001020e30bb80a02],
pack [0x2e5a0e671838d660379b97be559ef7ba5e6a015b9e841d03a5f9525f7df030cb00000],
pack [0x2350004318300060211b96910080825c337e7b865f8c5f0be6940620c8a2000080a00],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 5330) startsPilot (baseCode ++ [ends]) [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8])) (let lo := pack [0xeffeff7fbfff7ffbf20101102022040890204002fffffffffffff9e703dcf162ff7f7dffff9bff939ffffffbfe4ff9a6c5fefeffe9bc39097fff34e47bff7f7dffe9f4381dffffff3dffff9effdfefef03e63f03efceffc9ef9e7ff7ffe81cfffc9b7fffff867bff37f9dff93df3cffefffd039fff936ffffff0cf7fe6ffdfffbfff7fdffdfeffbffeffcf394000000ddf7fbf20100102002040004080000378ffffffffffffd140c490024c128200098001fff00098038204ca82060382018004fa533f6fe002a000fd01000c00010803820002705801001e10301f82018004f81b1800800009c0181c4049410c5000000000000118a1ee280624889669e412,0x3950c0007003f0880120000000180800f60024180c0e0020c3903822090270120ff7d600c0201c12002104ff6002018040e002043803fe0882009c0403820240b25ffc1070070041004c0001c0003fe0b9fd7fc75d2a99c99fe59e05f92ec5f067dffd1d7bfa557a671e427cb148bfedfb5fffbefa3ab7f4aef4ca7c0effe79ffdfff9effdfdf1dafc9affffbffa357fac00000000eff5fffbf]; let hi := pack [0x1000040000000043aa40340940103234906bc0000000000000200000100000080820000600000000000000000020000010000060000000000400000008082000600000000000000000020000010009009c018000000000000000000178300000408000058800088000000000000000002f06000008100000b10001100000000000000020100000100008080040450000000540a02400148107e802012f88700000000000028b2220bfd93207dcdf003fe000cd8002464c1204d00004d880c1b00ac00100dbd134d023434d2613630980d06998301a662406800000d880c1b040080c11a197621002219a02cf3a80100863119cae75e101631985449140209,0x46853dfc0b540f6330957ffc0766a40700c601a7138000183000061180098980000028003dc02341a1da110004603a01b803340b00000104603360206461303340a0000e0000863019b3fff0067fc01944008000000500006000600202100200800000e00400080180c000010000001000000040000048011000058000000000000002000002000500040000000000800000007000100000000]; let ij := (mergePlanes (inflate 3275 1653 (minus lo hi) (lookup2 1653 15 60 3 [ pack [0x4dce],
pack [0x700],
pack [0x700],
pack [0x78ff],
pack [0x6d1],
pack [0x2ff3],
pack [0x1965],
pack [0x8]] [ pack [0x0],
pack [0x1],
pack [0x7],
pack [0x0],
pack [0x2],
pack [0x7],
pack [0x0],
pack [0x0]] [ pack [0x1822d8df9a2c1c10003fdeebee386dc22402b608000048241e3f806df36d3d6eeff7cb0eefb833cda332d68b61beb0e73fc0cda912591391251b6180336ab46bd63b5bf6fffe7e38ff867eeeee36dd9be775e4d0820b751c7abff6357d380000dbf8260021c7afffff7ec03f0be5117fec2f9fe006d041ea244191251ffbfec440e0000148924fc0f000001b40ac892a0e0000148924fc0f000001b40ac892a2b46fffeffdfd71ff89e033ff7fffae355f9a67f3c7fcc1431ffc005c7e618200a001204438389c2fc18fa1141c1f20],
pack [0x7ddb7b7e5d7870c0fdc45fdf1ce48611c7fd9c63800385a01c0305afe13f8bfffe0207004ff01f808050007ff00070027f80b4040010224001f8e710a94302000c0000002ad8defaa8600001be9220e5dc0dc00820dfc07f0553fc85082ae0a3508622c0a7f1557b423f8100dfc00aafffa12fc01b04188800024000abf1ffe2a2ab8140200aa02255c0146c181200122ab8140200aa02255c0146c18120010302a5b854256df0389e033dff6dffbeaaa86650e4f13c1fffffc01ffffe78f01ffffffcc7cf9fc7fe39fffffffffff],
pack [0x7812520200081040d40600000007e00007409040000105a023e00002908845557c8948f983188143dcbf18f784548f4828c20091241ee91241b080000657bb4a93ea4e930000000007f819920000061800e03f2fff4c3720ac437caff415024c3ff98d06510a8401fc08dbff48b71886f1fc046361ffeaa24cc9125021b07415105408848924fe902a048987e64892a105408848924fe902a048987e64892a17bbffff00dfd00fffffffc04100e00000279fff1f3cc7ebffe3c01ffb9e78d015ffedf8844d96c50e3947fffefe3df],
pack [0x600000007e00000000000000000000000000107101a2a8304b0060003041803006000182b00b4102d012249b5002496097cfbc6173b856015816c8000000007ffe66c00499e000300300a289000400110002f082a80ac30a62280a401517bc00003009000022802e22014e1451044912024868a01806ae2aa0569124be122550257851801241e2aa0569124be122550257851801241d73be7f800dfc00ffabebffd00490000008f9ef31d38c5610000001a38104080106624b8844c1605022100200c04008]] [ pack [0x1fe20c9e000ffc9],
pack [0xe00000000000000]])) (inflate 3275 613 (minus hi lo) [ pack [0x1872f3fe77c038fbdf873bf3fcffdbdce07e5c5cbbb9781f98e13fb8cc6f7fc79f0bbfcc228967cf60000fc00367ff5230183fe31d1f3e641300018c60f9c18cde482431a7cfdefc9ffb04c133],
pack [0x190ef0fe31ffffe74c8009f0034f40e71f97fbcfecdfe7e0671e7fb8cc7f7fc79f0baca38067f83000c0201994000072301800600119fe640200018c60f9c18cde480431a6ce086c14e10cc1ff],
pack [0x6f10f01ce000018b37ff60ffcb0bf38ff69a7b353268000600e80473390803860f4535c7f9e980080025fe66bffffadc06600000006c003fcc03e7398000e732007fbce5931f793eb1efb3e8c],
pack [0x0],
pack [0x19fffffaffa178ef7f8f3bf68f5f5dfff5ff5e5ebffd60bfc5182bffffffbfde7d6768b1dd77ffffffff9fffb81801773afffff7bff9fffdd13fcf91e7fff783c7fb878607dfffffffff7df9fc],
pack [0x6000001002140088070c4088c90b82015010222000418a05df9e8000090401100001006018000000000300000040008ca81c014a20000023cc031e278f9c9f0e6045848592000000000820600],
pack [0x80000da01af40f9c0800871fcf1da2415115a42a08567a045186800009040010000020a230800000000200000010e08ca81c014a20000023ce031e278f9c9f0e6045848592000000000820600],
pack [0x11ffff24fe50bf063f0f3386030e05dbeaeea59d5f7a805fa20617ffff6fbfeeffffedf1dc77ffffffffcffffffaf1f7357e3feb5df9fffdc31fce118706360301fb8787a6dfffffffff7df9ff]])); let yx := (inflate 3275 613 (minus hi lo) [ pack [0x100280002040380688000100038e86a31f85a38b4456801c600e3fffffffbffffffffff3dd77fffffffffffffffff1000000000000060000100000000000000000002000010000000000000000],
pack [0x11820897400000000000003fc00367f1fffffffffffff9ffffefdfffffffffffffffffdffffefe296f74e5ffffff],
pack [0x100280002040380608000100030e04a31f85a38b4456801c600e03ffffffbffffffffff3dd77fffffffffffffffff10600780c0000000c010200019c60f9c18cde020231a01c2820740061e873],
pack [0x8000000000808200000000000000000000007c00000040000000000c228800000000000000000e0000000000000600001020000000000000000020000101d6908b1a000000],
pack [0xf0d7fff1fbfc7f944f0ccf9fc777c641f13fbe7e88fffe3ffffd00000104001e238d74c220800000000001e9feffe0ecfe1cc1ce20600032eea71fe78f9c9fcfe065a79f831f690eb1ae3ee73],
pack [0x1fd0f00ce000000300f320600060500e06804101320000000007c473300c02860f4401c7e9e9ccdf337c03efc980e8700660f8000e60199c03fce118706360301b383860011f79feb1e71f870],
pack [0x110fff243e4038060c000180030e04c30086000c0c58001f80007fb8cc6f7fc67d3368a580e163320cc8001f9c8800830006038000e60198c03fce018706360301b181860001d79f8b1e10f870],
pack [0xe0000db01bfc7f9c3f0cc79fcf1fa3c1f11fbe3e087ffe07fff800000900011820897420100000000003fc00367f108cf99c01ce2000c023ec031ee78f9c9fcfe047879f92c0820140082060b]]); Veto.mk 3275 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x3,0x0,0x0],[0x2,0x0,0x0,0x0],[0x0,0x3,0x3,0x0],[0x3,0x0,0x3,0x0],[0x1,0x0,0x0,0x0],[0x0,0x0,0x3,0x0],[0x3,0x0,0x0,0x3]] [44]) (let caps := (lookup2 1007 1 57 9 [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1]] [ pack [0x131],
pack [0x158],
pack [0x1d0],
pack [0xad],
pack [0x0],
pack [0x1e6],
pack [0x19c],
pack [0x156],
pack [0xab],
pack [0x2]] [ pack [0x4000000000000000000000000000000000000000000000000000000000020000000000000000000805aaa4488fe000000000000008000000000020080000000000000000001f0044893e00100020020010000000000000000000000000000000000000000000000000000000000028aa44926000000]] [ pack [0x18003af27ffe000],
pack [0xe9002097e012f4],
pack [0x80008820020507],
pack [0x1000000000]]); let marked := pack [0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 1007 [caps.take 5,caps.drop 5] (inflate 1007 43 (pack [0x805aaa44883e000000000000000000000000000000000000000000000001f0044892200000000000000000000000000000000000000000000000000000000000000000000000028aa44926000000]) [ pack [0x7fffffffff8],
pack [0x7ffffffffff],
pack [0x7fff9fff838],
pack [0x7ffffdfdfff],
pack [0x7fffbffffff],
pack [0x7fffbffffff],
pack [0x3ffdebfeacb],
pack [0x2e4fffff],
pack [0x56fffffe000],
pack [0x7ffffffffff]]) [(inflate 1007 1 (marked) [ pack [0x0],
pack [0x1],
pack [0x0],
pack [0x0]]),(inflate 1007 1 (marked) [ pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0]])] (inflate 1007 1 (marked) [ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]))),
(let baseCode := [ pack [0x68b14691a2d4aa002c489312415624498954a952a549b4c6553ad712250a14a94f15154eb4a142854a7888ab4a4e9c489212138b1551a2c51a468ba9d29d29d25293c49050a1212a94a94a9294e94e54a54a79054a75a50a17162aa3458a348d1753ac2d2954a74b22da916ad4a9a152258923890a91247122471244a990a1289145122451244898952135554a74a154a9428514a12aaa4e2c55468b14691a2d2a54a552ad2135264492244aaa53a245144891449122654aa8a2c5962aa53e2c55468b14691a2d2aa94a8589294a9556a45b208a514a5552a94a50052a94a52954a52aa4a4a14a92955262aa4ac48942850a97162aa3458a348d16a142942952,0xd2a58d16b146b122628d6345ac4b146b1224a9a794e4ac68baa35891254f292a5b4caab8a9494b49152e52a5a48a96345ad6244a41154b1225208aaaac68b6345a952a54b3335ad358d16c68b46a9ad6aa9af5ad5cbb2b2b5aea6a41141aa6b29045072aa5eb5ab976566b5a6a41141aa6b5aaa6baa9565cbb2b31a2d1a5ca9ac68b46d6b554d7ad6ae5d9594b5ad34834b5549891295252a54aa93208aed2ed4b1c68b1c691aaf555255556b5aeaaa72aaab8b142aaacb8b1551a2c51a468b55ab45a916ae754a58b9d54b22d5aca162e73e73c5952a53a5916c5b2d5a96296252891451224512448989532ab5714aa52aa6aa6b16965d51a468b554ae2c554,0x35ade555a5a296ad43538913146b122628d482282b5335355ad729559045056a66a6ad4d56b5e52a55b1a2ea8d6244aad797595cb92b158d17546b1a2d0d5ae244ac48955c68b435a9aad6bca54a15a9aad5ae345d51ac68b43554aad6ba99a9ae52a5cb92b31a2d0da99a9aa71a2ea8d556a1ab5ae5a9ad4d4d7122628d6345a1b122628d6244ac48955ad797256345a1b154e244aaf2952954c4a98962b158913146ada9db53c68baa356ae922a58ac552d8d16b146b1a2ea8d56bcbacac4898a358ad4d4f5534a96345ac51ac4898a358d16b12c71ac4896aebe5792b1a2ea8d6244b57caca962b154b6345ac51ac68baa355af2eb2b122628d62b5353d54,0xad6b5ad2842904522354aaaaad794a972e4aa52d4cd4d52a94aaa556b5d4cd4d72952e5c954ad4cd4d53571a2d628d6a66a6aaa556b5e5c95a99a9aaab5aa4c5c562ada9d2ada9e345a1ab9442aa94b154ad4cd4d52b1a2d628d6244ac48955ad7972552b15a9abcb92b12255794a952962b1572ab2ac68b58a35db32b55af554aae522e2a5252f2952e2a5252f2e4ae5c95ca54b94a96862311458a348d162a914ab56862a18cc4528b1ac51a2c51ac68b20d535ad71a2c8348a545515951c68b20d20e652cb1225ca96b4aa9af4d6b7952a58b54d72a32820320e54aa9ae52caa9ad535ca9a820320d535ac2aa6baa9565e9ad6f2a54a080c83951ad2aa6bd,0xa96b08ad2d6b0002912248a2448a2489122155554a16d4285a459554d9554d53350a952952d4a52850a5554a459554d9554d533542a4aa590294a94a152952448a8b12c51a516258a3458a348d1712a4a52aaaa52c81640a5850b4a9d6954a94ad4e17122556a72858b12962522caaa6caaa6a99aa91655536555354cd54a5554b1692171548b2aa9b2aa9aa66aa52e55b556db556d5b3ea75ad4eb4552962858a94a9112448a8b12c51a516258a3458a348d1712a52ac554a5902c808a5b52d2b53aa5498b4a74aad4eaaa95ac2ab53ad4f175c4c4c4842a4842a4aac4c4a52a4a52a4aaa4a56a66a6b1a2d628d6244ac48954cb5ad26244ac48956a6a96b5a,0xaa44b1468b14691a2c5565128a50b58912f4baa858912e2d2a54ad6952e48aa28aac2d696a9552c891245122451244891455696b5a96244b0b0b4a952acb54b0002852842a529094aaa942e9574ab205294a1529529495554a5902c8142c2d294d5522454589628d28b12c51a2c51a468b894a1529556a6ab4b5d4cd4d74baa54a50a94a9489628d1628d2345c4aaaa94b205555891285550002aa8545554000aa110a],
pack [0x4f95d4d53b47baadad4ed3b124f6a769d9d7af5ebd79ac94bc2e7241955ab7a30bb2af4b97ab56ad7a5db5797a4b8d4ed2b2b2b954753e575354ed894615e95e5e92ec4935ab2b3af7af7af230af4bd7bd7a5f5b7a5cbd5ab572a8ea7caea6a9db12e565ebd7a57bebbfb6de74b9ab72a58f2ba9db95e575365753d4ed95ab2b954753e575354ed8972b1d757a57ab74af56adb7ab3bbbceed55d6fb5d6d5bbdebd7bddee72b1de6d4deb67aebd2ae551d4f95d4d53b674badb6ecf76ebd2eed55d6fb5d6d5bbdeeaf5eadd9ef7af777edb7ebd7db7bdddeef7bddb5eef7bdef77bdeebce7ab7af2f75e769959d4ed56ad5af572a8ea7caea6a9da2b56f56f5e,0xb5d3addfb556f5bbeaadeb77ed5b556e088cf9e7724b9c6abaab704467ce604d3bce8e738cd7a779dd9cc4d3bceece355af6b77b1aad5b5bbd8d56eeec6ab4111af5ebd7ae66def7d8d5682234e356b7a252fde73b91e6fadecefb1aad38d5a6c6ab4e6ebdfbce7723cddbdefb1aad38d5ade894b38ecd3b91e6f1aad3ddbbbe82234ef5bd1297ef39dc8f377bdef77a75bdd79a9daf5e5ebd7baf3ebd7c9eac795d4f95d4f53b6775e75d739ce3bba57bbb9dbb56eee7bbb5575bed75b56ef75fbcffb6dede77bddb39d7bebbce7ab76ce2ce2ecf5ebd2bdf5ded6bbce976f7672b954753e575354ed8971eebf3b7ba57ba4ba4bb2f3cc753d4ed1dceae551d,0xa494b3ddbdeab7a74bf7addf556f5bbeaade355a6f1aad37def6e37dc6ab4de355a6eb4df7bdcc4d3df1aaeaadc111bef7726f3b92e6778d57556e088d2fdec111b82237d82234bd69bef7b989a6f569befdee355d55b82234bf73bef7b89529bcc4d3b92e66088d2f89529bef1aaeaadf73a5fbdecd69b9dfdf75bbeaadc111a5f5bbeaadc111b82237def7725cc111a5e77dc111bee62699d7d4efa9cee77addf556efa9df53c6abaab77bef3bb33b9deefaddfb556f1aaeaadf7bb9379d6efaab73b9dfde71ed74eb77ed55bd6efaab7addfb56d55b82233e79dc92e71aaeaadc1119f398134cee77bbeb77ed55bc6abaab7deee4de75bbeaadcee77f79c7,0xef7bdedebd3d6efaab73befbef73134ee4b9bd3c6ab4dceeb4fb9df7bdc4a94de6269dc9733bc6ab4df7f75bbf6aade254a6fb9df7bddc97389529befbde9d9d9dceefa9ceefa9c111a5fbbce8e6f4e773bc6ab4dcef5bbf6aadc111b82237def7725ccee773bfbb92e6088df73134de9cee77df77bbd6efdaab75666ff7eff7e39dc59ce335e9e6269ce335e9ee4b9dc973989a73134d92b9527caaa7a99abaf57bb3592b64ae549d995e5553e5553d4cda9c6adef75bbea77aadd775d9d3d6efa9de9ccd6ba088dba35b5a252d29252cdebd3b1ab6eea6c6aba9cd7a356fdfe6356c6adbbbec6aba9c6ad6d6894b38ecd3a524a59bd5b1aaea77756de894b4,0xab7b7aed6f7b20cab72acaea7caea6a9daa777775ab6b56adac491c4a91c4912a55ab56b56f5ad6ad5addddac491c4a91c4912a5568de9db49b5ab5ab569f6dca9995e5553b32bcaaa6caaa7a99b538dad3eeead3da4ed26dad5bde9f6f53ab4eb4eb6088df7a76adda76776d6248e2548e248952ab124712a471244a955a7dd5bb636b7b75892389523892254aad3ed4b1c6ab1c691aaea7def4fbcfd6b76addbbdb9756dca9995e5553b32bcaaa6caaa7a99b53ad3efdd5a7b49d9866dad6f7bd3ebd5bdb7a71bef4faebbce4679d2e74bb3c9d9d9dbd39dad38dee9d9dbd39dad38dee9d9de355a6f5bbf6aadc111b822377efdec6c111b822375a6eb7bde,0xee559554f9554d5335776b55aad5bda9daec51eada9daf6d6ad5ab6b56ed99ebaeec6f6b7ab756db9565753e575354ed5d776b7bdeb6a76b5b5b5ab56edbd5ba9daad6ad3ef7b5bdeeead3d88ec476936b5ab569f7b3bddd5a7b49da4d6d6f6b4df76e54ccaf2aa9d995e555365553d4cda9d69d69f75a6fb5bdc4a94dec51ad5ab4eb4fbdab2ba9f2ba9aa76d4fbbab4f693ddda9daaddd20caeeadd7774832baf55b],
pack [0x904aa92a4c2623dacbb562c11445dab1611a3468c1a14138124842ed59e3c63492c264921a3c78d1a4922321a4920bb563c3c264aaaa412aa4a93052692692606124b0451e3c3c23463463434934931a31a49471a490d1e3c4c955548255495260a486860d1a49828f921c48492198c953549552064a92aa492aa4a9301e3c264aaaa412aa4a930524341249a4983c493078f1c63c22230d9aaeab06aab2acc98d18311884341185ab6159948d24992aaa904aa92a4c04924e38b0c588d24d9aaeab06aab2acc9893068f1618c630444871206831c6311108c421b5988c6318c463108d0863c630304605898d8bb5678f1e344c9555482554952613478c78c60,0x8156246a2b2ac4945655891a86aab2ac49a38e43418ab1271595624d1c0248151712220a030282660804814133055893455892ac4982ac495624888ab1255893060c182a2218c315624ab12d752486342090c1121062a218c862ac4a5d4920ab129608c121822420c5431862ac4a5d49218d08220c04121062aac4b591a218ab12d74431a1048608908315a318c384b8311a176acc6060c18230206820189aa4aa904aa92a4c0446849242318a224ba222162c788886366abaac1aaacab3249221d21c4890463162411828f90863c5890490490c60d24c147cb167909258c584264aaaa412aa4a930524189242c6249a24b24b2c7071aaa429309108992aaa,0x40108111d1930634d5435624a2b2ac4945655894b2ac4a5918c6b051ab129655894b309646318048112ac49c56558928c64203121062455624e2b2ac4b5518d5892ab1251ab12d5612c8c63009034612c8918d58938acab12d545a28c6352212c80481210622ac4b5552212c86ac49c5645a6aa318c612c9050c6ac4945655896aaac4945655892ab12518c6420c55896aa450d58928c0240d1829305248a455624a2b3472e8e5ab127159a0d04cc1229148956246a2b2ac49c5646321018ab125159229050c41802055891a8acab12515956246a1aaacab1268e390d062ac49c5655893470092048a452255891a8acab12715918c84062ac4945648a4143106,0x8c6318e0d24bb567159a28a28c6012048418d24ab129668b0922d14631a910964024090831a2ab12964146ac48d45654884b22d146319083152212c8a318d0919148b472e8b472d5896aa351712349245a2ab129668aac48d45655892ab12518c6420c68a4520a321062ac4946012069248a4504040cab12351590404a418c41848900888280c0c024088280c0c84189083100902012044954a482514952212309a230c4951255292044a928a4928a4a91072ea498c6ac49cb84c124491d35ab1272e12c460a2ac49a304383420810042068d123a9268920ab1272c18352480483524ea49a218ab1272ea490e0d08220c0410200840d182ac49cb4490e0d0820,0x3463a48e0c6376ac8c952554825549526134444463c7078f19aa4aa904aa92a4c1e3468c68c6318f1e311109aa4aa904aa92a4c278c08d1458c63463c69242325444a928a4089525149251495220a4c0d24888d24a2c51631f1e3092c749a3493097c6ac49464b8f162434584d52554825549526126a92aa412aa4a9309a491262c703c6c535495520955254984d24dba6aab06aab2acc9cb18c9621d18c58f1621092462325444a928a4089525149251495220a4d248911a49458a0a231c18c23258d26163a4b828c96492118e8a3258c96c71909090d24d0c24c0889090d24d0c24c088d0d155894b2ac48d45655892ab12580318e055892ab12584b306318,0x892a4a2904a292a4424470984d1e3176acc1508f176acd8e8d1a307068d1b892488e8c74634468c64a92aa412aa4a9309244706318c5dab3e3e3a34688e31a376acf18d248421e10888c2482841428b1b463c692421a1111a49458a2c78f8c349645192a22549452044a928a4928a4a910526126924584b23831a910964150d1a3093492135495520955254982922234928b111176acf11176ac88f124445dab2349e2],
pack [0xfdff7fdff7b423630ed98606eb476cc3831c3870f1c371cfd378c7b661830438de0594de3c3060e1c6f41ca3c6fe3ed9870707dff7dff7fdff7fdefbf1bf1bf8f9bf81bad8307063843843878df8de1c21c6f00dc6f1e18307bfefbfeffbfeffbdf78f0f8e1c6fe2005423a8cde377bfeefbfeffbdff7fdff7fdff7fded8307dff7dff7fdff7fdefbc78734dc6fe304dfc60c1043062221b77db7dddf7ddf7710e1e21108c78710f7dbbeee68e37f7fdf7fdff7fdff7b4de6820c18608e37b77db7dddf7ddf77109bc70c1830843c44508ea897a104211188863146108842108442188e18c3043c7c478c06726ed9860c18387bfefbfeffbfeffbdb860860878,0xff7dfbb9df7dff773efbfeee77ddf7dff770608284be6fddcdbeffbb83058db7d619fdac37fcfae3bbeb1b7d71ddf7eee387eee3f771e3f771fbb8888fddc7eee3c78f1e33bb08451fbb8fddc9beb8c23fbca13ed42f9b230870a3f7736fae38fddcdb88f1427da85f366108a3f7736fae308fef2c33fbd42f9b3f7726e0c228fddc9b8611fde509f6a17cd9c10845e6de111c3db30878f8f1e23c6897a6f0f7dff7fdff7fdff7b4470cd3461086226dc222383060888c2ddf6df777df77ddc4dc201423a8e34421838d1e200518c3060e37e37e1878e37f10028098519be0860c7dff7dff7fdff7fdefbc709b870426fc26de6df03c20fdff7fded118f7fdf7,0x79ef7d10e09bc2389ec5fbb9f7dff773efbfeee6dff7736f08433c30fddcdbfeee6dfcdbc210b1b7d0ff7736fbfeee184285fcd42f9b83fbb9b7dff7727b087eee1fddc30fddc9ef9b78421636fb879b787087eee6df7fddc9ec3c18421ffbdb7b1b7d42f9bbf7727bffbdb78bf7736fbc3c4f6108779b7e1b143f773efbfeee4f7f773efbfeee1fddc3084285f37eee4f78317eee1858dbee1e7dfcfbf0783fbb9f7df8db71b6fddcdbefc35c777dc1e0f07fbb9df7dff7736fbc2142fe6fddcfbefc1e1b15867fdf7eee77df7fddcfbeffbb9df77df7fddc1820a12f9bf7736fbfeee0c1636df70783c1feee77df7fddcdbef0850bf9bf773efbf0786c5619,0x84210878e37ed98dbefc1861842c6df50be6e37fddcdbf07cde1e0c210ffdedbd8dbea17cdc1fddcdbc6c3f773befbffef6de1e0c210a17cdffbdb786108e1e0e0f078db7078db7eee4f61619fdb8df83c1fddcdbf07f773befbfeee1fddc3084285f370783c36142f9bf770c2c6df71bf0783fbb9b7fddcefbeffbb878685867f6a1f6b0dff3e58dbeb0dff3e50be6a17cd636fac6df7ffefffeffffefffda3cdc21fbffefffbfffbfff7ffff7ffff7ffedb7d70843f7736de6f1344d0e26fddcdb79b7778c3f770c3c61e3fbcbde7bdf70e1c1f5c309b8fddcdb71e3eb8b1b7beb87d70c228fddcdb7d71878fef2c33fbd7bcf7bee1e3f7736d84d878fef2f,0x3821c6878421db30fbfeffbfeffbfeffbdb844444303c60c0f7dff7fdff7fdff798387087044210c1821111f7dff7fdff7fdff7b60f18e1026843843071bc7effbfff7ffff7ffeffffeffffefffdf7f1e37888e37813409a0c18119b438dc38dfcdb03f770c26d0c18387860fbeffbfeffbfeffbdbdf7fdff7fdff7fdedc6f134303c70303efbfeffbfeffbfef6e37b6ddf7dddf7ddf7736d084da20110860c18231ed987effbfff7ffff7ffeffffeffffefffdf7e378e11c6f026835da0f10461368e34381c6de184da69a30870613684db010e1e1e1e37e1f37f188e1e1e37e1f37f188e1e0feee6dff773befbfeee1fddc3e6d0878feee1fddc3e6dfc2108,0x8ffdffffdffffdfffb443cde6e1811db3050ae8c1db306070e1c3c3c7040469a688704382384707dff7fdff7fdff7fded3443c2108876cc18181c38708411c1db30c10e378c63831888f37a1750ba04d3843071bc63c3111c6f0268136060478dbc3f7fdfffbffffbfff7ffff7ffff7ffefbf9bf1bc3e6de1e10ffdedbd0aee1c3cdf8de3efbfeffbfeffbfef7de2238de04d111db30c111db3088c1344476cc238d82]]; let ends := pivots (width 11544) 15 baseCode; let startsPilot := (width 11544) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 14 11544 startsPilot (fun x => ([ pack [0xca033d53f00a02ee03a00bf95ce6d6d3e78804045005407ae30c83f00384f3f077ffffffffffffffffffffffffffffffef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1fe802201bc6720f847bac189fc084401c3f7e45f803d8bdfccb12f3feefbfb8be08b],
pack [0xbfeff3ffbf7feffffffffefffdffffffff7fef7fefff7fffffb1ecbfed7ecfe77fffffefffeff75bdcdfdffb7de99ffffef7fffffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffffbffffffffff1beffb7bfffaff9b3d7ddfffffffffbffdfff7ff6ff7fdffdbd6fbfbfffffff9fbf],
pack [0xeb1ffd73fc7f22ffe2fc0fffdfc6c691e3e87f906f87fc06701e8bfc06ee29c0b41c1c249e9c7434c5d1f0b41208c2a4650fff8f83e8efb7e74012e81877174dfed9015f1f183d0b183d0bbe43fb3d60cac32c9f60f0ff06e7073c0a0751159e808816858b02c008007ab0f5818579304707c3d90481e021],
pack [0x91f63c7a8fb8fdbc01ba363f854f7fbeff7debfec9661077bff8f63fff11fd7ff7f8181df7ff8fedffafff749eff7dd5fe1702777dd7f1ecbdb3ffff7e7dff9ff4be6feb8e1e7c2f7e7c2f779fc7fc3df3fbcfb61df7f7ebf1df8abf7f8ffe373dd76e17a74f93de7ff17763ffe1f809faeff7c7e7bfefe8b],
pack [0xbeffcf8bb1ff1fc3ffc5fec0f8b1cfc7e22fefc7eb9f3fbff6d9f68f3e7f7fe7efc6667e701678bc33b0e08eef3e626f18e7dcc506e3f104d2cbfcd13c608e83201269e033b378770378770abbc7cc2bf35fcd362bd478f1fddfe0328df07f47f4c771fe79bfaee38112036c7bfc7bd2ec0f35d8d9c3f7bbf],
pack [0xb35fcc2880bf1dd00dc1be4068319292c1056ec6e817233f52c956883f471d67f5850502000070120010000a610002220060e4880228820340030000810000400100280033d188708188708ad2100082000c00082200ffeb9224996f7f9fe66a9ddfff9bbfff9fff7df7fc248dc58d48fab5ceeb6ebffffbf],
pack [0xb35ffcff9ffff6fd1ffffe7f6d7ffefbdf7b24b926ff6fd84d699a90ff4fb0989ababffdbfff8fffffeffff5bedfff95feb72b3fffd57dbeafbc6f7ed79f75ffffefd6ffcc6c878bfc878bfd64387bf66da4b6cbf66be012fddfe2b98de27b1571c37ef7774fb3f5d7f0576bb670921b2e4c1154226741f94],
pack [0xbda8032420584fd3f3547a80908293966153693fefed48fa99b02c30d201b018b83ffab9be7fb8a4b362e0f5dadffd80a081150281280e51414c938f7efefaab2a51d7ffcc0e778f7e778f7409e807499e537975c9b8800016a480020500644285dd803febb5a3caaab68d6c27cd2fd0d49b8bb25dd541734],
pack [0x200500a00a02c002a002a05462028140000380060104001681200ed308ac040b818000000074144450e70102181dffe12023501541c1081043c112a60831452bd810c0c0e77840e77840500e077099cb3717789b8101b091b797ddaf88b2c10002000000000000000000001000000e80400000000a000a],
pack [0x0]][x]?).getD 0) (groupPaths 8 (width 11544) startsPilot (baseCode ++ [ends]) [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) (let lo := pack [0x62e51bfef3facbf5572ea80860000001f5efe03cdc8d6def2b91d02dba77dff97df6fa77c4000800000016fe3df7c5ff6dbfffef7d300000003ff0030000000000001be85a1efb9d07ee8d7dbbb98e682ffe18077245efedf77ddddfa7f16dbfe383f76080004000000006d46fbf77f7fdfeeedb9deee46fdfcf577eb45b7ddf76080004000000006d76eeebbff2cf7ffdbf81159c0020000000000000007dd820001000000001b7dbfbbefdde7feeedbbdb00af0200000000ceddbe7f6f6c00200035f7f88021c00000007fef6ef39f7f88061c0000000aff6b3becbdfeff7fa1149404208b887eedafafef7fab07757622020d00000000009f7ab7b,0xefe82dffbc1ff3f03df0fde1ff16dff7fc85befffe83cfffe1fffe7ffc3fefeffff07fffc1ffff41e7ffecefe2df7bff781dfffe1fff781dff783df0ff7fff07ffa7e07f7fd3597da3fdd7e06ffa97d87fb81bfefbfffeeefff8277ffec0bffdfef82bffeefdfffc13bffef837ffff04ebdff783fdfff60dff9f81fefffbbbffe09dfffb02fff7fbe0afffbbf7fff04efffbe0dffffc13af7fde0ff7ffd837fe7e07fbfff7ffff7fffbfffdffeffff490122920200095240400000a4801009122448fc2ffa9404813e400f2095bf0bfbf0027c83600575495be17ff0027c801e42fbe8004ddf7e409d40f2095be05ff04e0362f8e0dafa35fbfbeff2630310a0,0x7772f7ffffefeeef6fefadf9ffbbdbfbeb7e7ff7f7fc41b7fbc07bdef87be1feffcef87be1e2dbe5ffed69f7f05bffeffffbfbfedbf106ffdfadffcfff87fdfdffbfe20dbffefc0fbffff07fffdff7fff83ffffc7ddde97f7fa5f703ff7fff6def7fd41bff7fbc13bfef07be1ff7fefeefeff3f03fbffd7fbb90bfef037fdf0fefdfff7fdfffdffdfffbff7feffdfe68684a0000000024d241470aef0940000000000000014f8018ea00f490726487a80743f80ca01d0820c80005500e80076ec8057032095c005000effa837e4008642f000aa004005bb410640002880e80fdfffbc1e7ffde0f7fff83fff83fff9ffe0ffff07fc5b7fdffffe82dff783fbfbf,0x61d2eebe307ed1afb17977dfe03f2f2fbb8be0030020000000007e6ffcea83f75bb1dfcf7d800e800bfff5fe0170253abb9c2dbfe9ef7eb77778b6dfe02098c008000000000000001b40df7ff15b797fe1fe975dfa06fbff800020000000b77dfadff541dda1f03fce1d1f710f4737ff2180c2104000000001dffe70beeea0302000000073bb73bfdb73a1ff060d000000000b5e726d9dce16dfc0613080100000000000000036e7efd7dfa9dbbbfb7cb53efc5b6bde1fffb3b93ef8106840000000d84244000000befff9dcf5fbe00d10000002fbfc0000200000001b7ffffedd9def38782484020000000000002df7e87efd4f7f0bcff6dcaf7af2b7dffca3,0x526f00000000000001fc00075d76]; let hi := pack [0x10a039c0a64010c053402a85010830c4040300a1019c302120210d44220d20500000282090008188c33000c002901800030009240001000cc180003c003e04187c00000090014a1010060c000100040067193d000c198000a101208800000580e12401c34000706830e0000001020900080000200002400000090000000014b84822000706238e0000000928811140005308002405eea61759bd9c00075d2f0008001c7b8e3800380064820000002200000024020c45099880079200022008080838dc0000800012f4a0c01308980009000400072f0e3c21308d00014040000010080446b6bfb85607380024000008054a800001899021c0010602f4000080,0x100042200c060208021000e1200800384100000010001000010002001010000c000030000000080011101c208000002000010000002000820208008000c000180c00800006801c000000900068038000240000000000000018000001000200001000000200000c0000000000000306200820020000000060300100000000006000000400080000400000080000300000000000000c18802080080000000180c004000000000000000000000000b496dd4d1d7e36a9a3afc7db5a4be636eddbb7025005615a1040b330536a009400066081640cc00016a412800660816660a40416c01000010820130536a41aa00d31ac9c070c2400400000000590b8a006,0x888c08000010000010000200000004000080000008030008000180210404100000010404101c2418000006000020000000000400240c00000002002000400000000018000000001000000c00000008000600000080000680001a084400800012008020000000000c001040410000000000100c060040008000400000040020a0002000000000200000000080000001931300e04c13001b21a298650060800c098300009800a04603040608688d91781030ac0631042214de14befa0620630880000887852003180c6010000000b3370a407df40c500084026f0a5f7d76b16b000000000800000000006000060000400180000c00384802000000100082000040,0x902d1000cc0002000e0600000f40c0c0407019b04c018000001e818003155800240200300033307cf4000000e28fdac54461c2401410014880070920199c041f07830000c000260060b120000e2486001001688001890000043e10000001480000200aac021003c02100200e7008c00090660088300000001e00018f00014709c739600000048c00248c1e00c180078c060000000c126230e1203318002e0f0600018000000041000008005624000480020003008021000040460007ac033c60000004200310000000000620000011800c4000000003c631c630000064800001206210c6041001018400080000004200050002b080b03009200005000800014c,0x2d909be0b9a600001e031b880000]; let ij := (mergePlanes (inflate 8303 4515 (minus lo hi) (lookup2 4515 15 324 9 [ pack [0x885],
pack [0x7178],
pack [0x0],
pack [0x7fff],
pack [0x1a56],
pack [0x3ee6],
pack [0x25c6],
pack [0x19]] [ pack [0x2b],
pack [0x87],
pack [0x1c7],
pack [0x38],
pack [0x46],
pack [0x1df],
pack [0x21],
pack [0x0]] [ pack [0x83bea31d45fff3bb7ffc5ffbb77f1e0bbffc2fab8adc524c862528f82e0e20f16b8ab4bffffbfef6ffff6d4fd5fc07ffdfffeefffffbbff87ffc9f3f712d7152ffffeffbdbfffdb53f57f01fff7fffbbffffeeffe1fff27cfdc4b5c5ef7f94f317f1790294443ffff77fe7ff01f301fbffbf87c81fffdfcc03f7fef1e603fbffe202100926422a038000000000000000e0008181201684724ccc750026a1741108d5c9213c002004827020410848f700012426a88d0449f155091d02ad4927c84ce48624882c9298936a88d02a908c24c8114552201a05590574923619248007048281104152480e1d0041248053240132200000000004104c88e31090000024,0x6b3a0284a010844eaa423c69f0c989100d40381808034547a1509279250582a9ad24ab900f094e61c163493ca131837a49d514300128260c3524f9251f1c2755a18b50284000003f27212c4a601400ad77e76f1ff1e1ead729bd60301a704c0602b5b006409ebea6410105e557aafe7178f7408f82ffcbd52fffeb7ea92711c11dfa494463896aab25548a76fcabae5e95fceddddfc782f7fe5dffdae2b7156dcafffdddf07fbfffad4f382037fc55bff9004060003bf02ed6c003b660acc22ee2e4ffdefff9004fde17dd7de537d729bab92d6488a15e49ac938a94387fbddffc7ffff57bbea87be2b01827ab58e1ebdf841dffe2fe3dd023e0bfbe17d4928c,0x4000018a1de22202121218d0000191821087c1a639022328000c000d868a88c84942c1550f82aa490ea9e0427b3cd4923d512757e],
pack [0x9d55de12fab7e1fed5d84a9feab90801b8a825420b54a1ff17001adedd0c62bf5c59c03fbb95dcc0ee808e9fe1fc05dcb77084773b955dc82f400a7f81355280feee577303ba023a7f87f01772ddc211dcee557720bd0029fe04d54a4a22100012312003deeeff76e77fe7ff01e20003ff8f01c0007fc7880007fcf1e4000bffe233f1f88507bff3ef878154c7577414fdfcefbe0be87849227e20cfdc00a1eca080249e80e03e15c3f2e3ff2060ffc073657f50134524f0aa07234f5424842527f6cff3a702484249f50134f500109227dd42a1e0269ea802a2484d44b6a79f1e6660000e89261148af9c92608886fd29d98aabffc41df1ca0ffbd9cef106d0,0xa10200842210880832007fa07367fcec005040681a040a8022a0490492e10150d492548000a03e1e0282248219007c71242a028fe047c0b120920492f3901a0b1e76000530f0154090dc0d3fe77f1f8c0b641610f2e225f8e77f804029b85008057ed801bf4d7d7e3fffc35ca895362eb792ca5361e3cc4af7fffef7c493ef02889924bbdc6065571aaa0dedbb970e036aec4febae4200771e6dfe8d02d52a4cc07f7d9dcbefffff0000000037fc001ff8000013ffc4c3dd2dbffd6dd008c004e0e0029efff100079e07c92a9ceab8e755cb6b9257796adbf249f57a287f302e64240500605dc07482c0282fd7e0a1952fc4eaa6c255e4b294d878d412a24974,0x7c0010861dc1a1fe423837f000019070110cde87fcff9c0b01f47d5dc815074724bc80aa009d4124f40715293b220249c82c92fe6],
pack [0x7c008210d8350b3a41c000b3a23a4a0107000019c0090e4c866df4d90c8c5cb2f7f77dbfbb91dcc8eeff5c06cd4bbddc977634773b911dd22829601b38002436feee477323bbfd701b352ef7725dd8d1dcee447748a0a5806ce0009000000cff0dcedb849444208918006ef0fc3f7ffdf479efdfffbc3cfdeff8ff0c3efff7e2703c61f00005d40c1000008303fc0fe31f0378401e400380003200f91800020e0400001800e01e1b6183c23e018008003ed8190072ca00008006e2cd00001800031b4900408001040090072cd000730007ee8201dfe59a00020001c800db6618f01d00800e0007f000f830007fa01b820047ffffffc43a6180071ce90ff90f00,0xd64c0648c2030076dc00565982804002afa03890815cc8038604000003f68100400041000005cf20c62400006018810000e00003f5f802c540000003ecc0000200c400000001080003036cca6094406cc364865070e0dcd3dd3d20100730040201345187403c3c260102c62b8370362e30a28003631dc1b8211c72708000014097600000579b600300002824b8736e0c80ec59c98e928060ee0d51707002438cdbff7e9dd06fbfffffcff870f7fc7ffffb86e1e00018c00c8480012445eedbefebeffde56ddf7b7ffedfe0007ba013dd109929200068064824000412121f320e692bf8ac641c8071f0100403134848700fdbe006000428a000d8c74000000003,0x3c00190d0033c27c00202f22630601f0600b3161000103f4000804107990000400ff4080071c00000006000000c00000102001af9],
pack [0x233f400e01f7f8307f9e5f0305709088007f2fc63323ae6e971220fd2e8e80f863a632715f22f9e07c7b8e9fe3fffef91be220be5f222f844083427f86328e89c57c8be781f1ee3a7f8ffffbe46f8882f97c88be11020d09fe18ca3aef7f9300e5c65c794aaac0810880770fc7c19fda1fd61229fdc3eb067fbfc0ffc33fba3d802000000000400c00000002025005020a0040000a00000000300088100002080400001800001811018202000000000032401800024000000006024c00000000031240000000000000800024c0000200022e8001c1c498000000000800922018e00000000c00060000a810006c001a800005d04104000800000718490c010200,0x80010000000001000014000c0000015000070100a0000058080000000800000000000a00020e003818000006000080000000000a0001028000000000200000000008000000000000009f35656a971e0060008072e200eb0a3e884422b99108843a1806bacfded660003c9000028640000410081e05cc0057df0c775003a002020401680044faab3555cb3fff031e4005cc9191dc2422602e6ffc250cc8e80ce45e7c1d846fbfff0030078f3fff001ffc791e1fffe7ffff7ffffffffa1126101650f21ff2e09fcb01301d7ee147eb0a2b4246800d066093d001d0284780f897024b9203f12f5c3d0cc4252fc3a91e63801919f0f2f801040207803f97e802d7,0x3c000000200000000000000000000000000000000000000000000220000000000000000006000000000080004000000000000060]] [ pack [0xb7dc966f05201c004400b46463252489eebfa00003fff100033e3667863e733333667863e733333de],
pack [0x35dc9190fd2ffdfc4460ba6884084971eebfaffffc00020000003000004000000300000400000032f],
pack [0x8223680002d00200a2014c000000000011405000000003000000100000600000010000060000000f7],
pack [0x480000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 8303 1528 (minus hi lo) (lookup2 1528 15 320 30 [ pack [0x50e],
pack [0x57da],
pack [0x1b1d],
pack [0x0],
pack [0x4e00],
pack [0x7f],
pack [0x0],
pack [0x7fff]] [ pack [0x3aaca89b],
pack [0xcd5d883],
pack [0x34ef273a],
pack [0x0],
pack [0x562c1ce],
pack [0x36e75ba4],
pack [0x21f2fa84],
pack [0x200045b]] [ pack [0xf410016a66804fff79f6802c00b7f00692ed2fd1b8074ff9db9ee86bb7c3f3c28d16538780134be9a01d1cced08103069f3fc36867a1fffef3e01f3ddffede4c21e7800037b0c83187f7fffe47e280310f14016e10003f8a00dff38c7fcf81fffffdee838522dadac86dac87bfe8000e800067fdda00a00fff6e8440c0210374c77421fc7fdd7fffffdffcfbffc2f81fee197fdffffff1fe01ffff7ffbf7ffdc7de870bb7ff88bfffc71fa071b77bffdfdf7593feeecfffb48b017e7f3e3f2],
pack [0xfc4c0fe01f7dcb7ffff21bebf3ffc067dffd7fd7999f01f9e85fefef9f83f3ff3ffbdfffe67f7fef26653effd699af56e7cff772a7fffffefa001e37fefc90e421879c0e3cf301c07c15cd1a63c3c107f41ffffe3820230f041fd30e7f88007ff3cdfe0205b00050c84500850208020e8020e6a02200a03a80fffbc1e1d707fe607fd7ec7f27f601f5b1c30007cce3eee261fdcba0383a42ff407c4200878fdfa10d8f2200088a0004711a181e69391dbdf7593f888049244807d20c93e3f2],
pack [0xfc2001f59e3e0b7ffe0b03c0fcffcfae83e43fd04018b1b8cc2c7faf9f83c3ca8104006780700fe920640cd0d0810106850f3720bfc3effefa0016350025b16421829c0e3ce301c07c15c11a43020007f4f1ff0240002078001fd3738788005e70c3ff42076d2575c8575c850217fdf17fdffe8207fffffa000201fe1e0ff81140900fee7ffd7701ffd9fc0607f9f813ee1951dfffffffff01ffff3ffb747fcc7ce8708037e8007fc001fa071b200802fdfb4e071083002527efcfe7effc7e],
pack [0xe830009fe60244d7f80f84140c48fc8ea10e90f06000fff8cfbef824a843c3ca4100238180138479e01ed1caf1810107870fcf2867a3eda9fe001e373025b1f421c300003fb008008ef7edbe61c200010090000e00002348001fd3020788007e12c1d20205b1b050c84500850204000e4000fe800210a43a000e3bc001df00716071d9fc7f07f701fff9c30007cee7e2f261d1fff838304201f87f97e40c0fec7e1f8f44b00c040000011e381eb84800bff3c8070190002a901067fc83e073]] [ pack [0x1338ff8fffffefff9b48507c3614fffda4000000038863800003400001c7a77db4edbfe9e9d33c0],
pack [0x2cc88100000115037eb7bf7ba3a6fffda400c70006186200003dbffffe385ffdf56dc011c00cbc0],
pack [0xe7f306100ffe6d1cf1b619f981412000003ff0838c65c004c7fe40000d2200ff0dd1cc010000cbc0],
pack [0x2f10010001e001037e019f63b7bcb6011060ffffe1e6005e800040000007200202021ee1c190400],
pack [0xfd0e70eff8680100000b6208001a200000060001005900000000000000000200e22630001c0007c0]]))); let yx := (inflate 8303 1528 (minus hi lo) (lookup2 1528 15 289 19 [ pack [0x5247],
pack [0x4f90],
pack [0x5347],
pack [0x0],
pack [0x7840],
pack [0x3fd],
pack [0xc2],
pack [0x7b1c]] [ pack [0x38018],
pack [0x45f55],
pack [0x40311],
pack [0x3f80c],
pack [0x5bea1],
pack [0x7ee20],
pack [0x6eca0],
pack [0x115f]] [ pack [0xffcfffe01ffdab7ffff21ffbf3ffc067fff7ffff9fff0011f8410fffdf8ffffdfefffffffffffffe1fe7fe7ffe7ffffff8fdfff787ffbffff9e0013fefffffec20a2000037a0c83187f5f3fa652280310b90000010003cca00dff380004781818dbc008181b3fada002da003bfe7830078307ffdfb9ce7069f00be0001f00004e705f1fc70f900fe00063c33f8391c151d9e022007c7fbfffe07d4781bf3fe5b81e070ba47e3fa7ffffee1c7e16131ff400431fb8860fff56ebfd817700381],
pack [0xfffffffffeffeffff80fffff0cfffc8ea3eebff06060fff8dfbeefefbff3c3f74f9bfc0781908ff9e19ecdc0f187110f9f3f07296583effef6001e373025b1d420c29f8ff8e331ce781e0c05e3d96d0ff40bff9e2da5e305b4200c020700007c7281fe0001b1b05000050000f183830038308058618c4339609f41c1200f04fb187a0e0180fd08fe00063cfff8397c1f1d9e2ea007c7fffffe07d4781bf3fe5b81e070bb4ff3fbfffffee1c7e177b7ff400c37fbfe6fffff6fffd8177c1f8d],
pack [0x3cffe001ffdb00000327bebf3008377dc11400e07e00006f84117d0403c0ff53efbdff87f8f70061f81322f0e7efef878f0f8d71a7c1001f00000f72025b1c421829f8ff8e331ce781c0c01e31d7f0ff46bff91efe7e035fc200c000088000200c0000205b1b05008450084f183830038308058618c4301609140012008048b180a0e018f2177ffffdfc033ffca8014ef9f435c7fc7fbfffef857afe47ffe7bfef870bcf38f7039fb8fffc7fb6171ff4307f1ff09e0fff56ebfffe7f38380],
pack [0x3cffe001efdb00000021bebf3008336dc01400000600006d80017c0000003f50e9bdc78018470000181200400061e0818303801185c0001f00000f72025b1c42182800037a0080086f5e1ba6307530104fa0191ea62207d4c1fd3000088000200c0000205b1b05008450085b387830078307ed8639c4703609140012008048b600a09fc70ff88ce00263ffef83d7fef1060bea380f8ffffff07fc501b838fdf81078f7b4c738fc7c47e003804ffbf1fbcfc1f3bfe7fcfffffffd81f7c7c7f]] [ pack [0x1ffffffeffffff87ffffffe04150c006efc0000000008000103f9e270ff40006000065920],
pack [0x700e01003ff0580003fffffbfeff43ffc000000600007e7fffd1b70003fc0000051a0ff],
pack [0x1ffff3fe000320200003ffe1501420f8003ffffff8000000000020580003fc0000057f9df],
pack [0x200020000000015154a0faec00000001f082786f402e480ff4000600fae5f00],
pack [0x401000400000000040000000000000000000000000000000]])); Veto.mk 8303 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x0,0x3,0x0,0x0],[0x2,0x0,0x0,0x0],[0x0,0x3,0x3,0x0],[0x3,0x0,0x3,0x0],[0x1,0x0,0x0,0x0],[0x0,0x0,0x3,0x0],[0x0,0x3,0x0,0x3]] [44]) (let caps := (lookup2 2258 3 209 14 [ pack [0x6],
pack [0x1],
pack [0x2],
pack [0x7],
pack [0x2],
pack [0x2],
pack [0x0],
pack [0x2],
pack [0x2],
pack [0x2]] [ pack [0x2589],
pack [0x2c45],
pack [0x140c],
pack [0x39cf],
pack [0x0],
pack [0x32fc],
pack [0x3800],
pack [0x21c],
pack [0x3bfc],
pack [0x10]] [ pack [0x70133ff8280010b10c6323fff041380201f8000369ffe01004751ffff0000841005488e46cb0a7f008018fff01002153ff0100217fc0080181ffff80140000000165ad6070720df010074152d8683be0206082bf0260c3247ffe000012b7fc000000040012f1e0fbe2ce3a476b8de093fc7c78324bf7f8591a4182000418e08801d04001044110600c7a20a8140c183030418830818306060831063f11111c451c65338c71bdc653c19c7d2a058eff9090005b7fd404a3bdf90bff02004028fe0007fff1020089e918587c2c00fff82600091e021c907ff826000911f9490806114ff04c0090d03fc111036078004bf8480b9579405d2254c1027ff810002844,0x3fc003002fd58a160e1ffe0042000414e15c03fff000084100244],
pack [0x8000028291f820080000008613fb30600852b58000016cc0060000041087df67d9803810048000bd9f00001123e000001123e00000bd9f20000001414a4522008000d252021e00006200a892093c80952083c024288787e00d60c124803f0c6061c0c12001b262d00001b18261007e021240011c40810600e20000200474011c80000380e040008750f53d471e3d1c78003c08e3c7a38f000782e260801808000000180b800000080384410080014934a040035acb0b84410004bcc490001f814001b62d8880200010482080007bfd98b410042000007bfd98b4007edaba755400f7fb8b400002573434204da50057d2be005e95e44d4640d00041f602c13,0x3b072462e125897840000843ecc009101100000041087df66cc]] [ pack [0x1809f20e56f6ac2104206701e79e33409dc10398f7be477422885],
pack [0x1e401000100000010022e02dc19b342d9a00c000000000000078],
pack [0x208002b0003e00002e20000000000000000000],
pack [0x10000020000150020030001000000000000000000000]]); let marked := pack [0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000002000000000000000000000000000000000000020000000308040003000000000184001000000000000000000180000000000000006000001000000000000000000000000000000000000000000000000030000000003000000800000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000544000000000000000,0xc100000800000000000000001000000000000000000]; Trim.mk 2258 [caps.take 5,caps.drop 5] (inflate 2258 1492 (pack [0x8fecc007d7ffff4ef39cdc000fbecffffe07fffe9e001fefff8ae0000ffff7ffffffff1b934f580ff7fff000fefffeac00fefffe803ff7fffe00007febfffffffe9a529f8f8df30feffabead2797c61fdf9f7d60fd9f3cfbfe01ffffed4803fffffffbffed0e1f043d31c5b894721f6ce38387cdb4480fa6e5be7dfffbe71f77fe2fbffefbbeef9ff385df57ebf3e7cfcfbe77cf7e7cf9f9f7cef9eeeeeee3bae39acc738e4a39ac3e638ad5fa71006f6fffa4802ffb5c4a46f400ffffbfd701fff8001ffdff7616e7a787d3ff0007fffff7e1fde36f8007fffff7ee07fff7fbeeb00fffff7f2fc03ffefe9f87ffb407bff4ea86ffa6ddab3efd8007ffffdfbb,0x3fffffd02a75e9f1e001ffbffffbeb1ea3fc000ffff7fffffff]) [ pack [0xfff36ebffe7ffff0000fffb7fffff800000020dffe0007fe67fff0000ffeb77ffe0013fffff00000000f28bff0003fe000bff8003ffc000dfffe000000169fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefeffffffffffffffffffffffffffffffffffdffffffefffffffffffff7fffffffffeffd77fffffff7ffffffffffffffeffdffff54bffeffff17ffca5cffefffffdfe],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffd],
pack [0xfffffffbf03fffffffff1ffffffffffffdbbff3fffff07fffffffffdfff7ff67fffefffffffffff56efffffffff83fffe0fffff83ffffe0fffffffffffffffbdfdfff8fff8fe1ff8ffb7fff0defffffffffffffffffffe11f87f7dffffd3be0bef6ddbff81f87ffffc3fbffdfffc83c43effbfe1fc43effbfe1eb7ffcfffffffffffe13c1ffc007c078817e00fc15fff7dffffdbff7f6ffe007fc09fdfff003fe05acb7fdb7fc00fc0dff56fdf7f0ef8071f01cbdee3ffc00fc0e],
pack [0xffffffffbff7fffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffc60207ffffe3eff7fed8bf1f3ffffffffffffffffffffffffffcfe3f9ffefff7fb93fdffffc7ffc38ffffb83fff3ffffffff7ffffffffff7ffff7fefffff1fdcfc7effd3fffbffbfffffffffffffefffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffcfffffffffffffc7d7e3fffffff7],
pack [0xffffffd803a3dfcffffa5fca7bffe7ffffffdf6ffffffe7f9ffffffff1dff9cffffffcfffffffffffff8df5fffffffffffddfffffffffffffffffffffff97e72c7fbfeffcf63fee770ff7a1ffffffbfe3ffffefffdff5271ffecfe3d9fbefff58fffffffffeffb7aeedc5fff79c3feffe1c43ffbeffe1c43ffbcfcffffffef3efff7fe7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0xffdff75003a3dfcffff852c87befe7ffffffdf64f1fffa0fd8fffffff9dfdd8f6dfffcf7dfcffffffff0d75b6fffe4dfff4937ffdedbfffe94f1ffffffebeef7edfffe63ddf6bfeb7b9fdbb0fff7dbb63f7df6efeddb5211ff6dffbdbfbbbfdf8c7fb78786fbf0fdfc7c3c7ed9c087c421c430e0fc421c430e0c94f3cf9fffbefbd3ec3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffff7fffbfffffff7],
pack [0xffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffff7ffffffffffffffffffffffffffffffffffffffeffbcfffc5c7fc7ffff1fffff8ffff2ffbffffffffffffffffeffeff9ffffeff7e7dfffffceaffff3f9fff7ffffffdffffe3fffffffffdffffffffffdff7fffe7cffff77ffefd3fffbff95fbfa6a18e1bbfe3b871b8dbc00811001c771ba628a00e3b8dda038c046c038e1bb63ce31ebf8ed2efbe9befde35e1fbfff3f5],
pack [0x81b36eae7fdfffffffffed7fffffffffffffffffdfffff00f8fffffffffffffbffffefffffffffffffffffffffffffbfffffefffffffffffffdffffffffff5fffe3e3fbfe77fff5fffefe7fbf3cc346dc0d30d9a5a36bdef87f383fb60ef83ffffef5ff9ffffff3effffefffa77fffffffffff3f3ffffffff3f3ef1c71e3f0e38fed1ffff455bdfb6d77fdffff7fb9b75dfeffe3ffdaffffffffffff7dffffffffffffffffffffffffbffffffffffffffffffff7bfdf5fffffffd],
pack [0x5b6addfffffeaab56ef7ffffd5555aaaddbbfffffffffdffff52a56eff2ab77edb6effaaaab555b56efffff6daddfffffffffffff5b6b771fffffffffffff3dfbdffffdfbfdeff3fafbffdffe4ab6edbeaaadb55376dffdf7fff7fffffffffff7bffff7f7fffeffffbebfbfffefffdbfffbfefffdbfffbfeffff7befbfffffdfffffffffefffffcffffafbfffffef56eeab55b7fffffffeaadab6ffffff556d5b7fd55b7edbd55bb6ffe956adfd5bbd57dfedf7fffbdf555baefb],
pack [0x36e5bbfffffd6572ddffefffacb2b965bb77fffb2eb77fffff2952ddfefd6efdb6ddff596572cb72ddffffedb5bbdb76eff6ddbbeb6d6eff6b2eb5baddffffff7bffffbf7fbdffffdf7fffefffdefdffd5f7bfbefeffffffffbfbfc7effdbfeef7fffefeffffdffff7f7f7ffffbf7f7bdf7bdfdff7bdf7bdfdffffffff7fffffffbfffeffaaef7f5babfff6b76dff2ddd96cb6ffffdffdd65b96dfffffeb2dcb6fe2cb6a9b7acb76dffe72dfbfcb77aada7d369ffffff2cb75dff],
pack [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]) [(inflate 2258 35 (marked) [ pack [0xe1553ac0],
pack [0x79aaafd77],
pack [0x8082c870],
pack [0x677d0787]]),(inflate 2258 35 (marked) [ pack [0x7b3c0f80],
pack [0x7ff07ff],
pack [0x7b3c07c1],
pack [0x4c3f800]])] (inflate 2258 35 (marked) [ pack [0x0],
pack [0x700000030],
pack [0x30cc000],
pack [0x4c30180],
pack [0x700003030],
pack [0x0],
pack [0x64710e00],
pack [0x700000007],
pack [0xfbff0fff],
pack [0x9eaaf54f],
pack [0xf914fac8]])))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def checkpoint : Batch := (let rows := strip 767 91 (pack [0x105000501000040000c500002010000400001020000020000020000040a481c404048070800000000008014000400014001444ca8720448489090040100080400244000a0002104001000000042040001840010000020020001001438001]) [pack [0x7ffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffff],
pack [0x7ffffffffffffffffffffff],
pack [0x3fffffffffff800000],
pack [0x7ffffffffffffffffffffff],
pack [0x7ffffc000000000007fffff],
pack [0x7ffffffffffffffffffffff],
pack [0x3fffffffffffffffff],
pack [0x7ffffffffffffffffffffff],
pack [0x3fffffffffff800000],
pack [0x7ffffc000000000007fffff],
pack [0x7ffffffffffffffffffffff],
pack [0x3fffffffffff800000],
pack [0x7ffffffffffffffffffffff],
pack [0x7ffffc00001ffffff800000],
pack [0x7fffffffffe0000007fffff],
pack [0x7fffff],
pack [0x7ffffc00000000000000000],
pack [0x600003ffdfffffe1fff0000],
pack [0x7fffe3ffdffffc1ffc0ffff],
pack [0x18001c0020100000000c000],
pack [0x7ffffe0200f03fe000fc00],
pack [0x6780001c0000c00003f3fff],
pack [0x187800000000000003f03f8],
pack [0x7fc03e0003ffe0400007],
pack [0x444000020000018030b304],
pack [0x18002000038002f0000],
pack [0x5333879f9f88a044e000882],
pack [0x7aeb571b1e7cf755d800041],
pack [0x8204049420822b5ee623],
pack [0x4a000000d9fdfc],
pack [0x7fb6eef6d3f75aab7a40010],
pack [0x2dddf9edeffffdfffc35fff],
pack [0x7fffff],
pack [0x3fffffffffff800000],
pack [0x7ffffffffffffffffffffff],
pack [0x7ffffffffffffffff800000],
pack [0x3fffffffffffffffff],
pack [0x7ffffc00000000000000000],
pack [0x7ffffffffffffffff800000],
pack [0x7fffff],
pack [0x7fffff],
pack [0x3fffffffffff800000],
pack [0x7ffffc00000000000000000],
pack [0x7fffffffe01ffffe07fffff],
pack [0x7fffffdff01efbff07ffff7],
pack [0xfe00000f800000],
pack [0x7ffffc00001ffffff800000],
pack [0x1ffffffffffff],
pack [0x1ffffffffffff],
pack [0x1ffffffffffff],
pack [0x7fffffffffe000000000000],
pack [0x7ffffffffffffffffffffff]]; compactArchive 11 767 [rows[0]?.getD 0,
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
pack [0xe0000020000008000000000000000001000000000000000002000000000000000000000000000000000000000000000000000000000e6000000000000000000000001800000ff0000031000000700000000000000000800b07ffe],
pack [0x6000000000000000000000000000000000000000000000000000730000000000000000000000060000000000000000000000000000000000000000000000000000],
pack [0x7fc00c0000010000018000207fffe0000000000000080000180000000000000060bbc382601e3ffffffff007e0ff803ff00fff080278031c2380c701fe200800403e010000000000002000000000000e0000008000ffe0000000000400380001],
pack [0x7fff8bbffff00ffffc00000300001ff0000000000f00000017ff800000001c0000e0307e00303ffe00000f861838403e0f2380830047e1f80303860771ff8fc07e7ff982000100006f9ffc00000000000000003fff001ff00000000200048000],
pack [0x400000008000007ffc500000000ffffbffffe0e7ffffe0007fffffff039f9f0000019fa9fff1ffff0f7804003e0000800044fb801ee3bc8c7918cdc0403e01000479fff80000000002fffffffae03ffff8000000000dffff8000004f0000],
pack [0x20000000400000000200000000000000000010000000000000000000c0000000000000000000000080400000000000000000003800e000000000030000000000003ffffffffffffffffffffff5ffffffffffffffffffffffffffffe5ffff],
pack [0x7fff77fffffffffffffffffffffffffffff7ffffffffffffeffffffffffffffbff5ffffd7fc78009fff0fcf9ff07ffc1fed07ffffdbffc031c7c38f83edf77bfbd81e6c00000fffe0040010000000001000000400000000200007ff1ff020000],
pack [0x3c932fff8f3ffff000002c7fffffefffefffffdec7fc0000007fe00000805f7f7ffbffff007ffffffffff802c00100014c0023f587f816d04820902890a04182801a33000480007c000000ffffccdeffffc03ffffffff9ffdf7ff1fe1a7ffe],
pack [0x3fcd00070f0000fffffdf80000010001c0000213803ffffff801fffff7fa480c0040080ffc006000f73bffffffffffffffffc0a7807edefb7df6fd76fffffffffffccfffb7fff93ffff0000003f21c0003fc0000000060020800e01ff8001],
pack [0xdece00a88e0022780d907001e00e0093800100240b804f01403e00060000000000000000000000000000000000000000000000000000000000000000000000000000000170204b1c0000e0040008bc00263c00821e01f11cf8839024fc01],
0,
pack [0x1c00401e00007804a8f811e11c00078000c13807000e03e01c0005b000031040000483005c008800100e40121010c000a8638520422a04540be0094602200010080708e3c800385001c0225a50381004382010112000304f05fd80384],
pack [0x31c0000000001c1000f11c210001208040200000200010206000000000a300000000010800020061180060400110000000000000000000000000006080000c80000028000000],
pack [0x700000003880001c00000000007099c0300007c00000600c001000003c00001b0004380000284c0018000244930018000c721c34230502e0a8825104c1d4200000d0824000000000001070000000000000000000009858e00000634000000000],
pack [0x86a00000000200229000c00000000600e8c003121881803d00f002003c62004c0878e02c0fc433006e4000048020010802000000e4007002084c1098002121010404002de280001ee8000f8dbe1801ef37cb7337d000000000000000000737a],
pack [0x6719203db74f5d99c4c47a2f6e6e40000003672e9000000000000011323c80080a6000280a002aa094400400000814c20800da00042800184000000002001109880200ad1110008810600cc503171a00006308806207e011c3e1002404030044],
pack [0x6c000400630004182336580090c252dad40148c1803436f66dd8d8c8db3f6e1064498590606c0fa21e2ed72059100c8409900500000000dcf331e6600204801410814072df7edffb5cb6e3300c8000008180008585024c528581219221a4830],
pack [0x5dfffffb6dcffb377faad3f5d5dbf2fb7bfecafbe7fefeda9daa6b6a6b68297fff8bf7ffffd1157e4bff3f9fffffffffffdff7fff9dffd76d04ca0997cffefffffbffffc0a865bc60066d9afb6bf7fff66d75de6b7fff3ba97f7dff7ffe5aead],
pack [0x3bfffff6dbf3f6eefdddbeffb2b7eff6d7bdb9577ffdbdb5fb77d6f7d4dfdfffffffffbfffffffdfff3fffffff7fef7ff7f7affffffffffb7ffffffffffffffeffffeffff7ffb67dffbdb75f6d7ffff3ddaffbdd8e2fef7e7fefadfedfff95df],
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
0,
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
0,
0,
0,
0,
rows[47]?.getD 0,
rows[48]?.getD 0,
0,
0,
0,
pack [0x7fffffbffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffbbf3ffffbfc00000000007feffff3fffcfffeffbc7ff1fbfffffff803fefffffbffffbffffffffffffffffffffffffffffffffffffffffffffffffffc1ffff],
pack [0x40000000003ffffffffff80000000000000000003800e0000000007fc0000000000000000000000000000000000000000000000000000000000000003e0000],
0,
0,
0,
pack [0x7fb3febfff6fffffcffff37ffffe1f9fff1ffffe3dbff3ff9ffe7fdffff8fb76d0f22242d0953fcfff0eeb77def73db9cdcf7e6ea97555df8a26944d7ffeef79fbb9dfebff87ffc17ffff9fefff83fbffffe3ffffcfc1fe3fe3eff07e1fffff9],
pack [0x4800400080000020000c800001e060008000010000080040010020000600090e059c390e68403000e004000100004000300010060802206080410080001000004000040070003c8000040100070000000100000203e01001c100f01e000004],
0,
0,
0,
pack [0x7ffcdfbfffffbffffffffdffffffffffffffffffffffffffffffffffffffffffffbffb7fffbfffffffffff7ffff7bf7defff7f7ffffffffffffffffffffffffdfffdfffbffffffff9fffffffffffffffffffffffffffffffffffffffffc5ffff],
pack [0x4b20400080400020000e000001e060008000010000080040010020000600090e0194390e68403000e004800000408000000080020802202080410000000000000000040070003ce000040100070000000100000203e01001c100f01e3a0004],
pack [0x7fb7ffffff7fffffdffff3fffffe1f9fff7ffffefffff7ffbffeffdffff9fff6f1fe6f46f1d7bfcfff1ffbfffff7fffdefff7ffffdf7fddfdf7fbefffffffffdfffdffffff8fffc37ffffbfefff8fffffffefffffdfc1feffe3eff0fe1fffffb],
pack [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffff7fffdefff7ffffffffffffffffffffffffffdfffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
pack [0x7fb4dfbfff7fbfffdffff1fffffe1f9fff7ffffefffff7ffbffeffdffff9fff6f1be6b46f197bfcfff1ffb7fff37bf3deff37f7ffdc7fd1f9f7fbefffffffffc7ffde7fbff8fffc31ffffbfefff8fffffffefffffdfc1feffe3eff0fe1c5fffb],
pack [0x7fb7ffffff7fffffdffff3fffffe1f9fff7ffffefffff7ffbffeffdffff9fff6f1fe6fc6f1d7ffcfff1ffbfffffffffffffffffffdf7fddfdf7fbeffffffffffffffffffff8fffc37ffffbfefff8fffffffefffffdfc1feffe3eff0fe1fffffb],
pack [0x400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
pack [0x7fb7ffffff7fffffdffff3fffffe1f9fff7ffffefffff7ffbffeffdffff9fff6f1be6fc6f1d7bfcfff1ffbfffffffffffffffffffdf7fddfdf7fbeffffffffffffffffffff8fffc37ffffbfefff8fffffffefffffdfc1feffe3eff0fe1fffffb],
pack [0x7fb7ffffff7fffffdffff3fffffe1f9fff7ffffefffff7ffbffeffdffff9fff6f1fe6fc6f1d7ffcfff1ffbfffffffffffffffffffdf7fddfdf7fbeffffffffffffffffffff8fffc37ffffbfefff8fffffffefffffdfc1feffe3eff0fe1fffffb],
pack [0x7fb4dfbfff7fbfffdffff1fffffe1f9fff7ffffefffff7ffbffeffdffff9fff6f1be6bc6f197bfcfff1ffb7fff37bf3ffff37f7ffdc7fd1f9f7fbefffffffffe7fffe7fbff8fffc31ffffbfefff8fffffffefffffdfc1feffe3eff0fe1c5fffb],
pack [0x7fc0000fff800ffff07ffc007fffffefffe3ffffc007ffffe7ffffffffff00000000000000003ff1fff00000000000000000000000000000000000000000000000000000fff87ffe001ffcffffffc0003fffc03ffffffff1ffdf7ff1fe007ffe],
pack [0x80000000000000000000080002100080000000000000000000000000020002000000000000000000000000000000000000000000000000000000000000],
0,
0,
pack [0x7fb3feffff6fffffcffff2fffffe1f9fff1ffffe3dbff3ff9ffe7fdffff8fb76d0f62e42d0d57fcfff0eeb77dff73d79cdff7e7ead7555dfca26944dfffeff79fbf9dfefff87ffc17ffff9fefff83fbffffe3ffffcfc1fe3fe3eff07e1fffff9],
pack [0x7ffbfeffffefffffeffffeffffffffffff9fffff3dbffbffdfff7ffffffefb7fdef7be7bdefd7fffffeeef77dff73d79cdff7e7eaf7d57ffeaa6d54dfffeff79fbf9dfeffff7fffdfffffdffffff3fbfffff3ffffefffff3fffffff7fffffffd],
pack [0x7ffbfeffffefffffeffffeffffffffffff9fffff3dbffbffdfff7ffffffefb7fdef7be7bdefd7fffffeeef77dff73d79cdff7e7eaf7d57ffeaa6d54dfffeff79fbf9dfeffff7fffdfffffdffffff3fbfffff3ffffefffff3fffffff7fffffffd],
pack [0x7ffbfeffffefffffeffffeffffffffffff9fffff3dbffbffdfff7ffffffefb7fdef7be7bdefd7fffffeeef77dff73d79cdff7e7eaf7d57ffeaa6d54dfffeff79fbf9dfeffff7fffdfffffdffffff3fbfffff3ffffefffff3fffffff7fffffffd],
pack [0x7ffbfeffffefffffeffffeffffffffffff9fffff3dbffbffdfff7ffffffefb7fdef7be7bdefd7fffffeeef77dff73d79cdff7e7eaf7d57ffeaa6d54dfffeff79fbf9dfeffff7fffdfffffdffffff3fbfffff3ffffefffff3fffffff7fffffffd],
pack [0x4010000100000100001000000000000600000c240040020008000000104802108418421028000001110882008c286320081815082a80015592ab2000100860406201000080002000002000000c0400000c0000100000c0000000800000002],
rows[49]?.getD 0,
rows[50]?.getD 0,
rows[51]?.getD 0,
rows[52]?.getD 0,
rows[53]?.getD 0,
rows[54]?.getD 0,
0])
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def reached : PLift (route 11 checkpoint [] 7 (launchWindow 46 50) start = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def itinerary : List Wave := [(let baseCode := [ pack [0x86e96c2da50008800ac2f3d46459a89cea8e2c132a8a5d529551512114d8ce43b1762ec55911216692404484562d8b68121c4845ce2a210f38a8843a685429b0b329332936161d4e6495cad2a4ec5b4090cf66a29b19f196c6599c86461aa521b0b62dd01201f3406206513872029223b0b616c05b4a00110014d24808908d8b68121a120402944c8140e71510870d5290e39014911d85d5a68ca149a1cf66a29b19d8bc65b19667289b4b233d9a8a6c674d0a8533d9a8a6c675aa40c582b7516eacb9b71805411b41236db098f18a4a1028762ed2ee9762eea2c787a5238f4a461d4e6495cad2a4ec2d85d85f3ed1cd4265461877352f1c9575538c52508143,0x8526f91476f16f0b6db098ef16d8b621dd5963ed0243b259d51c58265514b621d911216c8890b30129a490112115800402b0ada048768121d82a2422e7292a528a74d0a85365b2d8b62da2da5e6c97527d4d1a6d8b62dd458f62d8b71147304cc13605b0b68081b654261f354943150f63d8f91248913b287715121dc9619091a68d29b488486a68d29b488486b88a3dc54487711476886d8b62dd012019949b4436d01036c5d8bb1775658f870236179ea322cd44f4e0ccc1362d8b74048074d5250c543cd8cfd9439c54421da21b68081b6ca84c3b4436c43b4040da68d299ecd453633b1762ec5dd5963e1c08d859ecd453633d8b616c5b16d02439b19fb2,0x265253b9525792753a724213e9445db4e1a96f7153a5bb176d552d772a4af24eba1306a13b69c352dee2a74b762f2ec5dc451eb6a5c34d4b4d4929ee5495e49d4ec89283964276d386a5bdc54e96ec5d536aca4aa6ea9b32475ba68bb4b6a4848737a2c9da2ec68b71a1114931a2cf7153a5bb179762ed49090e6f4593b45d4ec8928396427dc54e96ec5da848eb54a42950e52472534d1653b21716b6228edc49475b6c263cf6e6dae6cd8e7b6d84c733313785d6cb74b62dd458f62dd2db25a93b4b7b1678f15518947ea4fa93f6df6ad3cf64ba93b8d64aa93b628e6526e96e451dd2cca4cea8ca2954539949b0b617569a32852687d99ca26d2c0a28053d,0x31d4acad22c7ad434628695a193b2f3a1316263a9595a458f9a9a130b1d898eaab65692b1ed3042e8aed6b1835434698c5d9799a841aca354af3524c9da6085d15d9de66a106b28d52bcd4932776369c6b1779d098b131d4acad22c766b29cb327799a841aca354af3524c9e779d098b131d4acad22c7ad434628695a193b2f3a1316263a9595a458f9a8a130b15898ea2b25690b1ad1040c82ad6b1835434698c5d9799a841aca354af3524c9da2081905572f7a2c768bee5497927dca92f24fb9525e49f72a4bc93da67610ef458ed17de8b1da2f54ded53adef458ed17b5242439bd164ed1753b224a0e5909f7153a5bb176d95a6c994ea9b594e55377165,0x60d88cca4929a68bce2d9a8429ca22d716f7e9b31534bf4c9fd7ada44a8a74b575a2fdfa6cc54d2fd327f5e74262c4c752b2b48b1dd8da71ac5de74262c4c752b2b48b1dc10685ae2d2ec6d38d62ef3a1316263a9595a458ee08342d699e30a86425cfdfe64d54d1ef317f5e66a106b28d52bcd49327eff326aa68f798bfaf5b489514e96aeb45d9aca72cc9de66a106b28d52bcd4932766b29cb32779d098b131d4acad22c77041a16a5c10685ac21d631450c386d42476a122eb66b29cbcc9d96d42476a122eb76369c76c5d96db2c5b9de66a106b28d52bcd4932776369c6b1779d098b131d4acad22c766b29cb327799a841aca354af3524c9e779d098b1,0x8d61da5c240a4875b5455a454d517ee2a74b762ed4b2a9bd2a75b654959276f4593b45d66a109ca22fb8a9d2dd8bb6451cb482434d9329d536b29caa6f3e666e5d6d15da4486a68894e561d9525649d66a109ca22e411492414329208a7b8a9d2dd8be60c55162a18f9948642c290c6bd8b3dd164d45d6d386a5bdc54e96ec5d345494f9c9bdab662d9525649d66a109ca22f1227191114931227dc54e96ec5e5d8bb2a4ac93acd42139445e244e32222926244fb8a9d2dd8bcbb17697bd164ed1777153a5bb1754daa565255374d9329d34594ec5ddcdb4cf5a543692ed914729a125395876169e5148b3289b766ef62cfbd164ed175b4e1a96f7153a5bb17c,0x5946a95e6a4993c73524c9da2a4749546f3350835946a95e6a4993b500900adc10685acd42139445b99a841aca354af3524c9d354c8e542c54c31b697008947e74262c4c752b2b48b1dc10685a9a2a14db820d0b56cd42139445b99a841aca354af3524c9e362a498b1e74262c4c752b2b48b1e4b4e458e5a4486b4ab4890d60b6904879c9334e5290c943ac9028482890da4486a68894da4486b8bb2a4ac93b9c9336974cb31655e552cbad2d9a8427288baa6f1999149524afc65c9f4c9dbe9445b9908d651aa57954993b2a4ac93acd42139445e244e32222926244fb8a9d2dd8bb8b8482890eb6a8ab48a9aa2fdc54e96ec5c240a486db228e53424a7b0a,0xbb917ad4d9cc49b1db62d8b66131d9279a8d80918c7190448a62241862822106060d4e94912211a91086b90524ec9224489119b522892446d984c766131f331193619508c1b690486c1560008056000805cd6196c1982185e696cc14b63721c20027b0044a1520762da80480564b6308c5b90524f30d841046370ec66996db8e69d555fd98a1c38d86d3683bef18598dd68c24c6db2a261b5b00815b2a261b4b008159a8427288b73350835946a95e6a4993e6a991ca858a98636d2e92a8de74262c4c752b2b48b1d8040ac5b22b645799a841aca354af3524c9da5b35084e5116c5b43b99a841aca354af3524c9db2a261b4b169a2a14d9a8427288b7335083,0x2015a4121980998099928632822218306b0bb05d82ad48a24911b51ca72ab441b0bb0bb05586542306d85b000402b05b0baba91330524c362002e60505cc031944a1101060ec00100ac5b16cc263cc36104118da4121b6650987e6e2b47c64ddd4b5a5a34d14bd613304930da41219a8d80918c6c05b01757522660a4986d8b66131da4121900f30d84104638d08469c9140691119a8d80918c71a108b8e24a68414252524bad099824986d2e0cdb3098ec2da4121b008192447985082088d80020152d1a68a5e342119a8d80918c66a36024631c68422e38929a1050949492eb426609261b66131d85b4824360103201e61b08208c67b7712ce73d85d85dc8,0x6d626290b4c1ab64a0008800ac2d82d86c118710017300c651284404183b000402b428221b64b600080568504436cc2634e8994d46509230c34d46509230c3634c4cb5aba5d14cabcd11ca852a618de688e5429530c6d2e0cdb3098ed212361c805b0081ec0aab3b54dd6922440a4906c21b00b610da0103610da0103ad2448814920c000c9080803cea0671a44a28002422040361560ab02ac558040ac2ac2ac0205615615ad491220524832402a2420a42449092224090d08471b6c46c161c53684144c9926c175e91330524c32180eb09982498660271a108cd46c048c6361760ad984c761766131d85b0b60103ef19982d986c807981417601110cc04d80,0x596cb64ab05b05b05b42f392444d2446c892244b211022034d166c0ab31981cc031944a1101060ec16d05b4884876a5d92dd1622a8bda44243ba2c45517b48848798063289422020c1da442438645290d84368b616c2d928002200362d8b60102b0b616c8440880ac5b16aa729c72a9c729caad89104522892244c9229124912448968040da44243cc031944a1101060ed0b6166a36024631b4848d9824ac2d8002015a14110d8684238d084664a18ca088860c1ac2ec1760ab522892446dad8eda911b312b5ab],
pack [0xbfbdf9bf3d9a9daeab9bdede7e7dbeffaecebe97aeebdddef55d59b9d6fefed7edfdbfb773b3bd7cdae8e6e75cbf2fdd97be6e75faee77dfebb9df7bcd76afe6febdfebdfcdeb57f7ef7defff7f97eecbdfbf7f3dfdff7b7fefdfdeeeeb2f7abeafcbf7b5efbde7673df7dfadb6bb7f7e6fcdf937e7b353b5d579b5d1cdcef2fdd97bab36e9adf7cd355fd773bef597bd5d6db5dbfbf379d36cef34dbbfbf7f3dfdff2fdedffbf7fbefbef77efdfcf7f7f79aed5fefdfcf7f7ff3eeaf7bbbd15f9c6b567b6d7dfbed977d959b5e7532d354ebdbbabb95ddbb9d77aacd2b759a56eb47b5a63566dd379bf37737462756bacdcddf5a3a69bb1635b2f3a9969aa75,0x2d7fafbfffadfa6fd959b5fadcf2fdbff3b3bd7bb2f7e77f5d9d7d2f5dd7bdbff3b3bd79d9debe95ef36ba39b9d7534d6ae6ef765efdd97bf2bb373afd6f3e7bebf79aed5fd7ebf6fdbf1bf57bcb4e6dac69d3a76fdbf3aef5cbf2fca933eb7fadfdb7e6fc6cbbeb3a6badee65a7b9d5bd4e5b537ad9feabfc6335af25eb655bbccaafe254462bccaafe254462e5499f18cd6bca933c6fcf6fcbf7b5efbf4afe37e78d9767b7f6feddcecef5addb7cdef4d2d1e9b357b6ffadfcbf2fded7bef7b9969ee7566e75f55ff18cedaf1bf3c6cbb3d674d75e37e7b7fe365d9bccaaff36ba39b9dedfdbfb773b3bd6b76df37f36ba39b9d72fcdf97e5fbb2f7cdcebea,0x4a8ab762e9d52ebdeb7a7757eddddf124be74fd5c92df9f3791cafec5d3aa5d7eef7afefbe2497ce9fab925bf3e7be7cf56f7ce694976d3b1854a3d8ba754baf5aebd6d7b75f7c492f9d3f5724b7e7cc4a42532894e3569bb5b7bcefeefc1a56726cddbbadf78223408c52d4a088dfd5c92df9f3df3e7834ace4d9bb775bef5aebd6d7b75f7f5724b7e7cf12e6ce4732ad1e6b4aaab779dd5fe77777e2b7bcf7fbfff6566d7fa3bc7d65eb6bdecacdafea65fd575d6fdefdbf3aef5dbf7bf3f7bffeefd5bdf3aa76bda7d4db5bffddbbdeff7a7efbff3387eebff3dbffd7bfbdfbefff7bfaf7faecef3d775ff5efe6fcde74db3bcd36effffefbefbd4b6ecdff,0xeae5c93b5fab180ad5356d4857524e6ef7bd5d5cb9276bf5737aef7bea7575727209dadeabb56e9db6b8c156adab6e4abe92773eeeb7ad5956a6f5dbaf6add3b6d7ffdcfbbadeb5655a9bd76ebddef7efefbf377bdeaeae5c93b5fabcdeb7eb6ebf73eeeb7ad5956a6f5dbafff377bdeaeae5c93b5fab180ad5356d4857524e6ef7bd5d5cb9276bf5737aef7bea7575727209dadeabb56e9db6b8c156adab6e4abe92773eeeb7ad5956a6f5dbaf6add3b6d7dbecddaeb7dd8ba552ebb174aa5d762e954baec5d2a975f36fddfd9bb5d6fbb376badf7129244a99d9bb5d6fbe0d2b39366eddd6fbd6baf5b5edd7dfd5c92df9f379df9c5753e3561a7546afd5eb,0xca5327df53bbbceffbbf3eeeebdeeefddfad4d7a9bb6b66bab6739a74ed925a6643e6b535ea6edad9aead9cddef7abab9724ed7eaf77bdfbfbefcddef7abab9724ed7eaf5bafbdfabf7bbdefdfdf7e6ef7bd5d5cb9276bf57add7defcdbce4ed6d3ddeb575eb6edbdbafad9dcfbbadeb5655a9bd76eb5abaf5b76dedd7d6ce734e9db24b4cc87cf37adfadbafdcfbbadeb5655a9bd76ebcdeb7eb6ebf377bdeaeae5c93b5fabd6ebef7ef5bafbdfbbf9cbdedaffff89737c4b9ac60deb7ea9ba92789737c4b9ac61def7eebbe926f3a55fffdcfbbadeb5655a9bd76ebddef7efefbf377bdeaeae5c93b5fabcdeb7eb6ebf73eeeb7ad5956a6f5dbafff377bdea,0xaf3cf77d69532ae73474732d6d1f3fab925bf3e78ae6252489533cba75aebd9bb775befcfbbabdeeefeae496fcf9e1aee9e7d77b38aea7c6ac34ea8d5ee5d5fb79cd57f5256b9c1653f73cf2e9d6bafcfbbabdeeef1aad471275458d56feae496fcf9cd7ab964d9f5634d6b2c99afabeadeff6eddfbefc492f9d3f5724b7e7cde77657f77ba8e7d2bf2e9d6bafcfbbabdeeee088c0c52c54a088ff5724b7e7cf7cf9e5d3ad75f9f7757bdddc111818a58a94111feae496fcf9ef9f3ddf66eddd6fbfd5c92df9f312909129944a738aea7de7757fb7b2abe6de7276b69ef86bba630a947dcf3d5eb34e6535a74ecb5fab7bf66eddd6fbf124be74fd5c92df9f39,0xf5ab2ad4debb75b26f5dbaf4bf37a67deee7ddd6f5ab2ad4debb75ede9bb6ff5bafbdf9f7757bdddf73eeeb7ad5956a6f5dbac6cdbab6ec9cdbeafa67696bdfcddef7abab9724ed7eaf5bafbdef3bb57feb75f7bf79f7757bdddf73eeeb7ad5956a6f5dbaf7b732dd95cddef7abab9724ed7eafefd324e4f5256beafeb5ef7dafcfaef6f7cbf7b1ccafc79fdd7bbd24e57f5256b9c1653f5256beafe5d3ad75ef7cbfddf3a75eddbb3efbdfbbf3eeeaf7bbb8d594dcd272e956b5369766baffeddddf73adbd6acab52f3b75e5d3ad75f9f7757bdddc111818a58a94111feae496fcf9eafbd24e57ce68e8e65ada3e7f5724b7e7cd69532aff0d774c61528fe64,0xfeddf18c556cc4ab93cbf2fd596bfbefb38b29d5697b3a32decba6575354b555d5575ade98d545ed4e53e84510fa99560a8c8ded95c16323f565afd596bee6ed7bdb7b9bb6fd965af95fd4e9ad7d4e9ad7b85577a15269558d92a93195676beabab76768b2525abcbf6d459a7cefc248a5e84510f66b0d3934bd0a966956f384e9d4c5f71ab942a99662652b5a1251498c0920a4f6f77defde75ddf6f77defde75ddf3eeeaf7bbbee7ddd6f5ab2ad4debb758d9b756dd939b7d5f4cf4cfbdcddef7abab9724ed7eaf3aeef97e5bfcb7f73eeeb7ad5956a6f5dbaf77e7ddd5ef777ddfeff73eeeb7ad5956a6f5dbaf6f77defdedeb2ab55f3eeeaf7bbbee7ddd6,0xa6b5f6596bb4abb4abb3ecdeb54b6b76abe2fe17f0bfb657058c8f2011040615de6fe6feb7f6dee6edbf37ea74d6beb7e6f390d12a4d34aa76babedcd93d9d6f58b2a5aaed57a9d35af97e5f89253d9ac34e4d2f6596bee6d9bafdcebac5965c972adbd334b57b8d02a4c42af6596bb38b29d5697937e4de721a2549a6954f2fd596bf6596bd59f66b0d3934bd9856eb4d094f94c5b38b29d5697b30adbda34252235219182b18815262154d6b6d9eacb5f9bf6596be8cabb2dcfb321a7262f53a6b5de99a5abdf6615bb38b29d5696ce2ca755a5ecc2b6f68d09488d486460ac62054988553d596bf37ecb2d7d1957ab3ecd61a72696df6db7dde7f37f37f6e,0x6b5b5b59aeb6b3cfb3a9daeaf9bf5bf4593557b5d5f675bd62ca96abb55ea74d6be2126953d2fd4e9ad7c424d2a7ab2d75bd5bdbedeb3eefaddbedeb3eefadd66b2d9ac7ad7aedb33bd57dcb67db779deabee5b3edbbd6b6d9eacb5f899566dfbefe8cabdaaa4df622b9cd32769a69d78a5eaafc52f11957c52f1195739a64ed34d3ac8329f5bac6b5bb56eb657b6f4c6d676e9bc5fcafe4bf97f2a4cf9bf9bfb72efcdfcdf386993b4d34ea6cd3eeffbedad5debb3ad5b59856e71595fadeb47152235464c17ade74d12a4d34ab6bcec6815262156d2afb30add9c594eab4bc5fc2ef124a7cdfd596bf37e6fd19575a91526b154eacfb7364fce334ada55f53,0x75fafcafe57e17e17e0bd6d32a0da323ca93a65eeb7a6edb399259189a95abd9d6f58b2a5aaed5795f857e355673dd7f3bf4cd56e79f1aab39e99aadcf3e355673b3adeb1654b55daaf1aab39bcd1e57f14bc2fcdf9bf3ecea76babcbf2fca933e6fcdfbade9bb6f97e5e98220920e0920883288d1655628d6345db2a95a795a64ebc4655f1aab39d9d6f58b2a5aaed578afc5ece2ca755a5e02449b6d5f9bf53a6b5f10934a9acc2b759856ecfb37ad52daddaaf8bf85fc2fed95c16323d696d990651acb9ac6],
pack [0x623823041050b4626230686db4e6d9b626248836e618ccc231c31c8447b19bce88110220420284304482b211110441132c672110837ccd3a0df334ec1398108c18f898f89183c3a4b4beb9b26da208996362cb2776336d4d8533371bdbc76f1c8c110426699668ac9d2ba24d0ccd4c4c8c1182160820a168c4c6089056422441132c69890248e8964a7341be669de3b78e68666a626460e25b3726b6c762cb277633441b53614ccdd12edded8b2c9dd8cd82730218b2c9dd8cd43042a08891302094d32d459a3268f2ed1b5373b864b06b91910220210110210508f04a19e09433c2a0902a3120492304604606912a12099230431aca52c22a08a1c325835c8c,0x58e24d2cd24824c11b5373a48344111242028422658c8e0c4c49106dcc31911242028421014218d08c1120ac84444a1b188c144cb19132c64603908851b3ccef9cd82730210080441104d0440d1208a08ab224944110420a1110441042898e263891608c13596688a0d86608960c6231846116ad8566504620aa6c6410344b04d172148101210d1721481012108214482a9b1904289344b441104266996c6849a25a6b2cda20440881080a10f0b19183414c853289180c0638910441099a659822583188c72110823102a99864d12d35966d1141b0c9a25a2249acb36d17214c1120ac844881102204202843c2c6460c1120ac844441182208822658ce422104,0x93010b004051021680a4921642c4ccd243633c15490c5031a2241460080a204288420d8319a486c6782a9218a062140c454b370b1886b619826010c01014408580912306248633490d8cf055243140c684146405087524450085c1018c13081211a0888b2862ab12cacaa4600ac4ac15490c50310a062610242341111650c58091230624863055243140c410a270894096223093210b8264218215129aa59bc54acd46d4dcea2a8d114dbb18c8da9b9d8e60924091411c110420a111047045a6d968c1152cdc2c9836c8c5411d96ccb20c71a4b4cd96de6b4dd96d11131f1238234b347063e263737277b8e6c7c48c1183896cdc9adb1db13744bb77bdb17668,0x808181200601c6946842b12ca10fb40842101010302400c02061842180c04040e04900380633243b8e6e35a346158d6d0c7da4082402011046203041846648771cd949020900804411880c1061108408d8312042108080818120060100800890212408240201104620304186520421080808181200601c6946842b12ca10fb40842101010302400c02061842180c04040e04900380633243b8e6e35a346158d6d0c7da4082402011046203041846648771cd1060888ca18c0101102180202204300404408600808810c225089411119431822232863a10068000c111194319840908d044459431602448c189218c15490c5031a281d1630a7524ac942a4b1030,0x100dc068e505c101800408242b46265102c2022420588410859ac2c99309219bb8c63080890816210421668108420202060480180442102360c481084202020604801804490d8ca204a210811b06240842101010302400c022486c65089709305644cb084891816312431669020900804411880c1061842448c0b189218b35859326124337718c402002240849020900804411880c1061008008902120421080808181200601124363294490d8ca112f1564bd4aca08511042897180800888087da085110428971908408ca0c7db45c429949020900804411880c1061108408d8312042108080818120060100800890212408240201104620304186520421080,0x2204460e126404385898940cb623182a9218a062681b4200d00010101482141111650c502090b462660aa4862818988a26810509a2c614ea495928549684c1220e1608c00000d1220a420440405208502090b46266ac4a2aa49980562560aa4862818804020408040302030081402008a966c4445b0c53490d8cf055243140c6099808646b086112040405208502090b46266ac48aaa46600ac4b055243140c428188080a410a0412168c4cd58915548cc0158960aa486281885031183044459431415490c5031a1051a3202843a2c614e099086208280844b84982b22662289b04c02108111030084810441020a062a59b0444594314d243633c15490c50316,0x402208c4060830a2030418440311821cdc810480402208c4060830804108224490d8ca0412168c4ca4082402011046203041860201500081200801821b225cd81084202020604801804490d8cb04cc0848921b194a0412168c4ca40824020110462030418400441006a81084202020604801806c1200003400000880811421101020a1301001802502108889210d24920a400000d1220a4000008818080a410b01001183a118445328c218a30408242d1899d49022a24904046108a8041184942c4ca4128100882310308308080a410a0412168c4cd58915548cc0158960aa4862818881d24920a70b13128196c463055243140c612640424c45136098042044,0x18f83c6f6655b6c77d10441192c6777ac1220b4c232c091063054922841192c848c1a02924404c42c2308208822124082140428040041010464b19192c648840451420360c1124b1a3011243631124363122104a2a60da32c128306940c1c665898a022220ca06110402084111c10c15128208822842296b1191530ada3341242b4c4ca42b2a54b13564a3498460a226e33059134040504128214440405041282144408242d18994810480402208c4060830c0402a001024010030430439b8108420202060480180410a22008001000240824020110462030418460810485a3132c49c6a4082402011046203041840405041288304cc08408242d18994810480,0xd8c4492c6c584c584c08208011918106088084042020100104041ff7cdf75a368c08c08e045080d8304608921b188e08c1c6d664c1ad919b18985158b0a080402208c9820c22486c622088210508a108a5ac464492c68cc9371d904a8d114da8318cd25d930a5e164c1b6464492c6c1220b4c2321a086838dacc9835b233441192c64492c6ccb2842296b11960a43341648592c4cc1220b4c232c1486561594902a35282925c6b260db233691c268c9632304492c68a966a989942252d6264490d8c692ec9852d8290cc1220b4c23304882d308cb0521958565240a8d4a0a4971ac9836c8cd192c646089258d152cd996508452d623315c93db8cec6046047c,0xb0948c23490c4d02090b462623047045106c318c4c282010088232608308921b189a90d8cd10112436313521b19a3258da130460908269821860908269821878b2334854d226024da0aa1012910420d0550809488210691c268c96326d2cdba66588a96682614010a00e164c9835b23211289810894d52cd0894d52cdc2c99306b6465dab0421054da10c13c12a0820543110249081100820220410a223023022a599181181c6b264c1ad919a2089921523122404889735e0a432441012383c2a4102a322049238389664c1ad919c6db70b260db2331612c1486609105a6119101081420a11181192c64608c1152cd84a260d223366594562c20aa6c662c2449,0x402011008808408409a0682480205010a56449288420d831a0a890544844e6a080402208c9820c23026c08101211180c70444406618c08090888880cc31810121141008044119304184080908d16260a422534118230408242d189910441042888c11822108360c22088276ddb7db1b7db76dc6566498d556159946954ac84ac9925354b34080908a080402208c9820c208110304882d308c990a26c5822304490d8c4d486c66f05219e0a43302082004646041822021010808040041010612406ffdecc8d4855],
pack [0x120020046fac4399960070b2c809644419db770819c72b39cb38b373ac4c622080300600c5d872e1bb710dceb004010c030cdceba000128280004a0f1cef1c8010001000100306db4840664992200860184134c0098c5af26bccc4c203059010801004580648f0d02692599e1700f3318010022808df5887332c376e21b9d4010c030f76ddb59665a4c85000094182c80870b807998c00f36dd9c0db704134c0098c4016bc9af3312cc9010104d3002631e39de3904d300263184fb11f6750c823680c918201c988000104a0083c3f5e0cfc50061062830062e0e5c1b501836a0307df6cd4eedbb6a00400c00f1bdfedc62fcf3cdf3d2604d43759e1faf067e2,0x1262021260260104a0082603c01008c5d872e18061800833b6ee10338e5008c5d872e2ec397028186edc4373ac3580c5801c300c30c030c1066e75c01c7000471e39de390080401004c0420e1d93db5fdfbf5c010045c1cb004011b065000400108080132010875c071787ebc19f8b72dcbdf6efbb90012114031468383c88e19d188ef89cde19d188ef89cd8d83284500c51b0653023c0100458064881409811e64021e00c018031761cbc140100387b7624f66be3064001004011601923e1faf067e2cdceb800944502714c08f32010f0eb80e29811e011990087e19d1886edc4373a80300600c5d872f050040086edc4373ac0100200802180619b9d700,0xddf1cd8fbe8af9cf0fdfed88bf3324cdb018b50a36c2af8dc3fb18b1f7d15f3987bdc078c99b60316a146d855f1b2be34280878def60dbc5e3bf1c63efa2be73e37efde0dbf19336c062d428db0abe37f79fbfc7ef3eb8fee358f1c080137789cdf177505719fddc9f77ffbf1f77350a36c2af8d95f1a6ef139be2eea0ae33e37efde0dbf19428db0abe346c1978fefc5bf9bcddd1cde3ba388da0c9994043429020c12802081472ee8204c72825004101981320f0810010045c1cb0040046406488010a021e17ef037e2fb6b648b2460009c6c81648fc6c81648f00c6000200208084004000419d9c00ce388000801003cdb767036dc14cc4b32406d6dd9b88,0x7f7876dff1fde6ffbffbdcb7fcedfd87bdcfefef0edbfe3fac1e7bdc7f3fbfbc1db6ff87f20cdb00611f36fdfbdee1b7e36fe877db7dfeee395fcf3e7419b600c2343a1df6df7fbb8e57f3cf9d0f7bb6078cec3dee7f7f7876dff1fd1f7fb64f9ce877db7dfeee395fcf3e750ec3dee7f7f7876dff1fde6ffbffbdcb7fcedfd87bdcfefef0edbfe3fac1e7bdc7f3fbfbc1db6ff87f20cdb00611f36fdfbdee1b7e36fe877db7dfeee395fcf3e7419b600c23003177415c663ef8af9cc7df15f398fbe2be731f7c57ce441110462ee82b8cc5dd05719fde7bf1ee62ee82b8c9bbc4e6f8bba82b8cf8dfbf7836fc650a36c2af8dc302e1bc8c3eb8f7ea3d71083c,0x1d8efe71b606f1c0e30477db4439993081f37fdffdee5bfe76fee37efde6d85ddff1bcdff7ff7b96ff9dbfb0f7b9fdfde1db7fc7f43deed81e33b0f7b9fdfde1db7fc7f436c0626104e1ef76c0f19d87bdcfefef0edbfe3fa1b6031310478fde1bf2a3cdbf7ef7b86df8dbfa1df6df7fbb8e57f3cf9de6dfbf7bdc36fc6dfdc6fdfbcdb0bbbfe347dfed93e73a1df6df7fbb8e57f3cf9d1f7fb64f9cec3dee7f7f7876dff1fd0db01899c36c0626208e1eb827a4a2360cb1b065f9bf7fb657e76fe360cb1b065f9af7bb615e36ff867a3143a1df6df7fbb8e57f3cf9d0f7bb6078cec3dee7f7f7876dff1fd1f7fb64f9ce877db7dfeee395fcf3e750ec3dee7f,0x15f340079bbfc73c6fefefc2dbf8ca146d855f1a641ffbcf7e3dd1efa279ce2eea0ae331df6c439992851b6157c69b41978ee0e5c379187d71efd47ae30b22200f1b8c47cbdde1fd8c65f347be89e731df6c439993f7737dffeef8fbb9a851b6157c6b19fde3b7f3fbc7fdfc76ff9fd8501043ba80e33336c062d428db0abe378eef8e280417990d047be89e731df6c439993f771f7ffbbf1f771428db0abe3657c68f7d13ce63bed8873327eee3efff77e3eee2851b6157c6caf8d0018bba82b8cd0a36c2af8dfde7efdfe3f79c3791878ee8e200c5448823c7ef0df926d065fc77e3997cd083c7fbf8dbfcf71422140418bba82b8cccdb018b50a36c2af8d7,0xbfddc72bf9e7cec5fcf3e74306cb79b2150efb6fbfddc72bf9e7ce8fb276d6436c06263bed8873326877db7dfeee395fcf3e778ffefff676ffe7f779bdf9720b0f7b9fdfde1db7fc7f436c0627c7778e486d80c4ce3bed8873326877db7dfeee395fcf3e779bbfdce7fb0f7b9fdfde1db7fc7f50137cbdbc7cbdd8418e839b0c11dc1cbc6f19e3fbf16fe69efcde37fd8c47cbdde1fd8c47cbdd8408f7d13ce7c6f19001c3efba8c5f39e6600477db10e664fae3ff7ffefbe396ffd7dbfe749bf332686d3eff771cafce7ce8f7d13ce63bed8873327eee3efff77e3eee2851b6157c6840e37fd8c78dfdfdf85b7f19428db0abe379bbfc724da0cbf8efc7289b,0x8001e61bb981b706f0040106030c80186ddc4339cb076ec061efefdff8e4f3f3f3bc3f7fbbe32bf39cd8d936d63fbeed7bbb78fbedaeeedc180c306030f07b48f0bdd81e370d80c20830db018b0db018bc1e88e17bc078bf0dfde06fe3b30de665e8d9ddc25f1d0047d93b6b0011783cb8d936d609dd084ce50bdec0789c6db4433326875c7af5e089fd8f5e6bc1f97f35e0fcbc7bb0f3738d832c7bb0f3738d832c77db10e664d0efb6fbfddc72bf9e7cef1ffdffecedffcfeef36f3642b0f7b9fdfde1db7fc7f46c196208e871d0e877db7dfeee395fcf3e74008efb621ccc9b27306877db7dfeee395fcf3e747bb0f373803c7778e477db10e664d0efb6f,0xc062c3603082408240877df7f8e4e7cf9d8418a0c5063efb6bbbb7dbeefbb9800801801800c2f76078dc0086d80c5800801e7dbbf7836fc5ee665c0204c836fbfddc72679f3a1b60316008022e0e58277421339436030833600c0a1b472ee8217cc72e366fc8c6f0bf781bf143603086ddc4339ca2408903cfb77ef06df8bc0106030c36030b24609dd084ce5835a0387bb622f33286ddc4339cb06b40783eefecd4eef6f6d7e65fbc0df8bf1a0478301860043603085010de66304da10999436c062f1b37e46360d68086ddc4339ca1b7710ce72c1ad01e0fbbfb353bbdbdb5f997ef037e2f06030c0086c0610a021648c13ba1099ca0a36004630400c00c00,0xfccbf7b837e37f1df6c4399960040042ee038b7332e0dbeff771c99e7ce86d80c5996c062f0c10db018b32d80c5e0c061c2c88c36f718679e6c36f718679e6e0cc46b5a9e359647fc35feecc7ef3dbe1aff7663f79edf1a04783018662021e0d92385010a110bf985c4f1bf7ef06df8a20886411044ca0211044ca021e37efde0dbf176cc3bdec291c2f22307fdf7d9a9eeeddb51030c18d0600c6c19600600614043003003e6dfbf7836fc5fdb5f6d6a7efdfbbf775c87835a0383ee2200307dbecd4eddbb6a003cdbbf7836fc530a0785fbc0df8a090306b40436ee219ce5083141c5c1cb00306030c008010a021e65fbc0df8bd9230081321140314120436,0x402010c18608a08a099070ff7cd7eeedffbf7eb87bdc078dc35fee23f73a90836fbfddc72679f3a0826208ef89cd06040043bbe11c6477c4e68777c238c8ef89cd06df7fbb8e4cf3e7477c4e6e1bf98c441130100200477db10e665004011b0658010021ef701e3600803effbfeffbfeffbfef6fbb8e3befbbeee7dfeff7eff7efd732808477c4e6836fbfddc72679f3a3410821b7710ce729ac1978260600436c062ccb60317c1ad01835a021df7dfe3939f3e761062831418fbedaeeedf99867ed98d310b5a9]]; let ends := pivots (width 22071) 15 baseCode; let startsPilot := (width 22071) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 15 22071 startsPilot (fun x => ([ pack [0x193b203dfe4571154dc1bbef85fe28d17f2c437635f8b017983e32403ffdb2fffffffffffffffffffffffffffffffffffffffffffffffff6fff7df5dfffffffffffffffcb1988fde34e3ff041f7acfe541fbd9c1ff5de1ffeecb6779efc38875],
pack [0x7fff617ffeffffdfffffffffeffefffb7fffebfff7fcfd9ffb3ff3ffbfffd6ff9ee4bc599cf97ffbbde3fffebfd9f7ce7fbffff38e7d87ede0aee1efffffffaffffffc97ffff2fffeffdf7fffffefffeffffffb7fffafbffffefeffffeb6ffff],
pack [0x182fff9fbe72f257fffa7fffa17e25fa3fff83fff39cfd9ff33ff3f637dfa4ff9fc4bc799fd18ff034c13ffeb808ff463f73fff579c58dfbcc5e98bdc1ff81df9efffeeb738121c3ffdcf93ce0fc505afc567f357d703aaf24cce91b82a7ec79],
pack [0x67d3feec76afbdbd0dddbc4dfffffab5d50971063cf3b277dcea4e397a2c7b64e39fcf8ee3fec014df7fb0dbe7ef9fbffffc9f3fffffff04bffffffffef77fbfffd6e7fc9fbefeef346203cb1f228a0543a991ca509f64cffb7b125df7db5976],
pack [0x67dfbffff6ff7febffa653ffbb8f77bfc3fbf89ffe77cffabfe38d9fc1f3dfede2fb53aee6de31efe7fdf0996aff87f7b24cc3bb8e7af71f5325a64b3e09bfefada73bab5e67f275ffbf8dfbe0cc35bbbe56667f8ee7bf1211349cb69bfdffaf],
pack [0x67c19ec000ad1de886a650005a01d7848000388e0823c3682cc00d8bc00009090e4010790e4120c820017ebc300887463a42e3f10000801b40000000000981cf8ca73a3d21d7dfbc116f7e07371e7fe50cfb48cce34fc77dcfd3f7ea7d7ffff7],
pack [0x18e6df8248b0a276bb3bc450ffffad6eacde9af9eb0f4fea77ddffeecdc36d16f5bfefd6f1bede174bbfb3dff7feea3ff7afb50ff9c7fde4fffffffffdfff6f6777ff942ce6e7043ee1080fbcce0afbafb8cb7ba18b83cc0383e1a95a218138a],
pack [0x7f3f6173887fffaa7dddbfb75651da5b7effeb61e7dc3c95d33ff271760c6d36f9bb63a7f9b6ff2fda1e4f255d377cf9c0934acc7ffa7ff6bfffffff03084918482905d4f39bd23c13bfbcfcfbb6f05ff725bf77a7a7db30d7a5ede65d74b78b],
pack [0x3aa4d306da1286c2f05dac0a3aa5cd44950131441b83326547d5dcfdbe3ed6d27d3febb26b078e90b4208041482678318000080ef58508092fd95fb20310001000000173ec7daf39efbd76564d5ac4c119a98a5d8e0fcf7d6edb31621d08555e],
pack [0x44100ca9240c09350222403045581a2feaf6dab9cc4f4fea24c82d0ec9f33b8000000044100031654bdc0002800000000c0074000002701b100020007ce606203110c0090c605d8200424aa0b284312e2656402a71f014809114de89606d2aa0],
pack [0x4000000000000001800000000000000000002000000800000000000009000014010069400a00024d20071101c841f1007002000200400000008000f84042c80604000000008000010000000a0000000080000000020020000400900000]][x]?).getD 0) (groupPaths 8 (width 22071) startsPilot (baseCode ++ [ends]) [11, 12, 13, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) (let lo := pack [0xffd3ffaf4bd7fffffffffdffffffe1800e0600000fbbffbdfffdfffff7fff7fffffffffbfff4fffdfedfeffffffffffffbfdfdffffff85dff57affffffeffffffc3000ae0786ffffffffffeff7fffff77fff77ffff87fbfbfdfe29dff761ffdf7c002ffffffff67fffefe1dfffffff83e01170178087fbfbf3bfeec3fbef8004b80f82e03e0effffefeff2ff7bffffff0f7bafffdf0f81e000057bfff7ffffefffe3008dffbf1bfffffffe77fdd87fff000e6204b80f87bfff1bff7e3f9ffffffff0cfffbf0ff88380033103bffffc2cffffcdffffe1bffc0093003ffffdffffffc2016fffffffae7aeffeafdffe7c3ffffe8fefffe3cc1f81058fdeffffffe1,0x700040000d6800017e002a8147186fb874835ddda4000fc81825cd9001003031200009ffff6bf001540a3be70106ec800ffffcffff35f800aa05540242c6f7edbe187f58825cd9001000035a00009ffff6bf001541a41bfaad20d20f636414713fffcc2d51c001a300affef7f4af00cbf001540aa827fffd858bb800200006b40000bf001540502c77beddd005eba95477ce3fcfffbfffffe0001fffeb1d7fffff7dfeaacfffffefffffff0c0007bffff8ff7ffff1effbfcffffff3fd3ffff437f9fffbffffffff08e3311a0660003fbffcdfffffffefffefefbefffdfffffff83dfdfffff7fa77fdd87fffffdf7ffffc001000effffeaffffaffdf8e600001f,0xffbff003ff07fffffff56ef6d8a15ffdffdffdbf0b7f7fe007fe015ffdffdffdbf0b7fdfffff801ffff83ffffffeffc00ffc1fffffff7fe007fe0fffffdfffffffeabded70dfe2dbffefbbc36fff16feff7f5e1b7fbfff0effc00ffc1fffffff7fe007fe0fffffffbff003ff00effc00ffc02bfffffffef7e1efeffc00ffc1bfff8000fff03ffffff8affffffffeef85ffbff003ff07ffffff1dff801ff83ffffffeffc00ffc1fffffff7fe007fe01dff801ff8057fffffffdefc3dfdff801ff837fff0001ffe07ffffff15ffffffffddf0bff7fe007fe0fffffffebfffec17fffd82ffffb05ffff60bfffec017fffd82ffffb0d20cf96417fffd84ffffb0b17,0x3c1afc007704a5ffe50bfadc3ffc570170fca4ffe563ffffffff3c1afc007700c8f4837e590ffffc2d0fc001ffff5f800aa01dcaffff86fb874835ddda412e07fffffffc3fee1543ffffffffe800bbeffafeed41abf001541b81f873ffffff83321ffffcffff35f800aa051fdfba80a807ffffffff36017f7fffa5f8097e002a815507ffffffff36017f7ff3f5f8057e002a815500c059ff8002bf021dc1a41bf7f55a4186fb85477ee96a01ffffffff8f30787f582a80046ed88004200ffe1687e000cffff35f800aa0b1cddf2225d51e4fffffff15effffdfefbf0b7fdfffff801ffff8057bffff7f9efc2dfdff801ff83ffffffeffc00ffc1ffffffdfffff,0xfffc72fff6dfedfffff5ebffffffffffb7fedbfffefffffff0d582bf003e03e7ffffffe003ffffffffd7e003983dffffc7fbffff8fffffcbfffffffcbfffffffdff801ff839fffffffffc3b4d00dff801ff83fff0ffffff7fe007fe0fffffb02dff801ff81ffffab5ffedffffbff003ff07ff83ff348b7fe007fe0ffe7ffffffffeffc00ffc1efffffffffe1da494237fe007fe0ffffff7fffdfffffeffffeffc00ffc1adfffff7fdff801ff83f7ffdffce8f893ffd5ffdeffffffc2000094bffdbfff0fff93f471ffffabffa719fffffff0727ffff43fffffffff0ffffec00000000017e007c1ffffffffcd806feffffdbe035f800ee0fca4ffe563ffffffff,0xddffffffffc003ffffffffffffffff7ffffffffe0e07840f804400000077ff77ff7fbffffff0ff9ffffffff087fbffffff867f3bffa7fffe87ffffff7bffe6ff7ffffffc3e006ff7fffffff3f93b93ffffffb07fbdfffffc0000000400f7ffffffff9bffffffe7ffffffff0f82000007ffffffe003ffffffafc007b05afffffd7effffffe1fff3fffdc3ffcffffffffe1fffffffe2001dffddffffff877ffff877ffdd7ffffdf87efffffff87f7ff7ffffffffffe0a1b81e1ffffcd7ffffebeffe9fffee1bffffc3bffeebffffefc3f7ffffffc3df7fdf9fffc20027eff983dbdff8bfffffe7c1fffefbe14feff50efffd3ffffffb077fffffffff82fdffffff,0x7756a555ffadfffd7f0e4c000016f8c9ffffd74200000fffffffffffffffffffffffffffffff0000ffff3123e6fffffffffffffffffffffffc007800000ffff81e3cfe0003f00418080000007fffffff0000ff3fffdc2ffffdfefffffffffffff7ff67ee4ffefffac1eb7ffffff8ade5f0003ee4480f27bfffd9f07defcfffdfefc100007ffffffffffffffffffffff99f7ff73f7fcc37ffff857ffbc7dfffefe9f7ffebd876f7fff3fc3f7ff7befffffb07ffeb83f93abdffffffffe1fffffffffffffbffffffffc3c87ffbbd077ff]; let hi := pack [0x2c0050b4280000000000000000082ff1f0cf8300440042000200000800080000000004000b0000002010000000000000000000000042000000000000000000000a5011e0710000000000100800000880008000004004040000d4200890002082bc50000000098000101e00000000781fec8fe87f18040408401130041077cb47b0751fc1f1000010100d0080000000e084500020e07e1bf9fa8400080000000000dc700040840000000188022700004e919d9347f0784000e00081002000000001300040e0075c3cdccecc0000031200003200001c4003f56ceec000020000003dfe9000000051850000502001838000001010001000207c1a30210000001e,0x8fd1bdfff297ffc280ebc55eb0e780438b7c82224bbff017675a226f06f7cfcedfff060000940fdeabf5c4107af913793000030000ca076f51eaabe4840908124267802375a326f26f7ffca5fff060000940ed6a3c5be404525d2df08c9beb0ec0003352ae3f465cff50010803507f340f5e2af557d800026a5447e0defff94bffe140fdeabe84808841221bfa1456ab8820c030004000001fffe00014e280000082015530000000000000c3fff800000000000000100001000000c02c0000b8002000400000000e71cce85f99dcdc0400120000000100010104100000000000702020000080508022700000020800003be6fff10000150000400200191830e0,0xffc00f800007340110021de2002002002400480001ff801be200200200240048000000012a0000080000000003ff003e0000000801ff801f00000200000e680420083a01c24001044009000e1010080a00480000061003ff003e0000000001ff801e0000000000ffc00f61003ff003fc4000000010800101003ff003e40007fff000fc00000071000000001100200400ffc00f8000000c2007fe007c0000000003ff003c0000000001ff801ec2007fe007f88000000021000202007fe007c8000fffe001f8000000e2000000002200400801ff801f00000001400013e800027d00004fa00009f400013d6800027d00004f2df3029be800027b00004d4e8,0x404503ff88f81a0000540423c001a8fe8f001b00000400000000404503ff88fb230b7c80a6f0000352f03f460000a07ff55f62110000780438b7c82224bad18272138003c011eabc0000000017ef4410050112ae540ffeabe47e078000000028cde000030000ca076f51eae220017f57e800000000c9fe8080001a03f681ffd57eaaf800000000c9fe8080040a03fa81ffd57eaaff3ea6007e0d40ffe23e5be40808a4ba78043ab8800695009c88248fb0c9878023d477ab91275a4b5fb001a9781f8330000ca076b51e4e3a20ddd82ae1b0000000e210000201040048000000012a00000b88400008061001200007fe005c0000001003ff003e000000200000,0x38d0008201000000a14000000000040010400000000000c227d40ffc1fc180000001ffc00000000281ffc67c00000000000000000001400000001400000002007780078000000000020410062007fe007c0000000000801ff001e000004652007f8007a000054a00120000400ef000f0007c004214001ff801f0008000000001003ff003c0000000000102100058801ff801f0000008000200000100001003ff003e0200000002007fe007c0800200317076c002a002000000009fb630340000000f0006c0b8e0000400018e4000000090d80000a400000000000000126b1ff76f0e017f83c00000000327f9010000240fca07ff11f001b00000400000000,0x23fc000000000000000000000000001158203072803001c388008800800000000600200000000860040000007980c40058000178000000840019000000000001ff90080000000c06c46c0000004f804200000071dc003a230800000000640000000800000000007dfffff80000001ffc000000503ff84fa4000002810000001e000c00023c001000000000000000001dffe200220000007880000780000200000206000000000000000000000000001f1247e1e00003200000141001600011e400003c00001000001030000000000820802060003dffd810067c24200700000018020001041eb0100af10002c0000004f880000000007902000000,0x88a95aaa0042000280c1b38301e90730000028b01ffff0000000000000000000000000000000ffff0000cedc190000000000000000000000033202000000000001c30130000f33830798000380000000ffff00c00023d000020100000000000000001811b00100053e14800000071218000041029400c8400026008210300000103effff800000000000000000000006600000c08033c800007800002000000014080014240808000c0200000041000004f800147c06c542000000001e00000000000004000000001c36000402c8000]; let ij := (mergePlanes (inflate 13948 9688 (minus lo hi) (lookup2 9688 15 749 12 [ pack [0x32f6],
pack [0xafb],
pack [0x0],
pack [0x7fff],
pack [0x5943],
pack [0x7dd0],
pack [0x3f40],
pack [0xaf]] [ pack [0xdf],
pack [0xd6f],
pack [0x268],
pack [0xd97],
pack [0x72],
pack [0xbfe],
pack [0xc0c],
pack [0x0]] [ pack [0x910a485140502a280a065c007ffffbdffcfef8017ba724442491fffe06ffe710000020000f344e0000000000079a0003ebf76fc0001ca4e001da21108199fd178f467fffffefbf60377fffe12086243ceff2e08820000008821ed3dd3ba76dd7fff80137040024807d7bf9f7ff74ffcec673f07e7bffae7fe59937020000005dc010001110400000090759fceff6ffee336fbfffcfdffba7fcfffefbffffff90759ff6ff0336ce02a211087fd7eb7ffedffc1b7fdbfffdca0239f9eff1fcbd06a35bfff9fbfdbffefefc159404020405fff773ffcffb7fffffe00000484423da4f6f6f67da7909042242e01fc10fd7febffeb7fe1fe017deb5ffbdbf4a410891,0xf9082ff94c7fbc5b21438417fda43fde2fcf7f2bf8bdffc37d5b7943ffe1bebedcf6800010001041fddf97777f2d3b025dd44eb46c0955f512b845010d80deecfe802780a6cc505eecf6c4e7731dc7b865eecfefdddb7b40010014201665f873304fd8a2800040425708a021b01bdd9fd004f014d98a0bdd9ed89cee63b8f70cbdd9fdfbbb6f680020028402ccbf0e6609fb1450000809f4ff7fffffffffffffffffffff4ff7f4ff7ffffe9fefc004187e7ffffe039323f3ffffefc0041bfffffff6ffff00001fffec00000fffffefc0041bfffffff98fbf800001e3e92ffffffdffe0020c3f3fffec000008fffffda00432ae68ef69efe409df1fbffe03ffc0,0x1c02001c9b8e4cb27cbff76cfffb3fedcf6800013bfbde001049fbbafdca2fe667d3f3df9fd34003a54410006485694a5a504284d2a10c4916945392107203201854656ea685c294a262e669274a29a32b1803851a4e5292a0140d72a754eb529481350488e4d6ccc81a835ca9d53ad4a5223d7fc02821e9ffffffcfefff80e4c8fcc5010000473e01417fff8c631ffe3fffffbfc39febfc0028200001fffffff000c13fffc691e3ff4fffff00a0bfffc691e3ff4fffffc7fcffff9bfffe039ffff78008034cbff7fe0001e800003ffffffffffbffbf453fffbb49ffbc5c92ffd1f77a7fbf7613fe31f7e7fc043602ffb3fe0100558021a017fd9ff000041fdb,0x209215ad59c77dffbf37dfcc00809091024857b600003a756d587cff3ffd50ff5f43100ff00404b29e7e3c39771ffe1000007dd0017dbf62784490202448824874e8df3f207870ee3ffc3f0037bc6ecf0184360f4d3b9dd8d602080aa909102480de18801017bc000c10000002248101bb38df3f000001dd8d602080aa9091024806775ec0008de7f140832fdc2ff43f03348ff7d9ee70a83a6af59c8ed1f9e3b3fd7df41d34003faba01012f0000007b4f3fd36315808204c060013ffbf778c7fafbe83a0042220485444090c0102800000c16001734f39a28dc1c7fb45ffddfff9ff0000020047a45181e93d5e91464d9eedfb5fa4f3d228ca8df57dfb947e,0xa15a33d094f0ba064e29fd7e004000000082000007b4f7dda7de92ded3dfff208421f3f2d3ce1813ddfb8780e2071e8008007b4f5f87fbfdd7a800840000100004624d10c2eff3fc8003fd7da8082106bee17f441cff01f3a0000020000000000008000076f0c46f3e0000021e1e6fc26650ded1fd014002006f0c4ce40000400775fd1244884921fb7e200010004c91221248b87826f3c33003e181efef0078041f807f83c3f4ee7ffd4207fbffffc0c0c307703877ee7ff86812],
pack [0xb77edb5140502eebfaff760057fffff57fdbf0299c6f6dddedb791d9fea74010000006802ba6ab00044b2c1115d31a27ebfadebfffdcaab18bddaf77b79bff7fff7e7ff000dfd6a0349b8b612086243ffff7ffbbee12c3fbbeffffe2c7ffe197388828803df7ac807d7b777f7c9bd92cbf7ff03943b053c63466801efbc458b008f7de2d77d825b0990349bbbf1bd7de096fbf782853e47e027f01ef0d0e2290349f1bd7009635ff5af77b7bbbdd6ffb3fa00d7d3f2fc5fafef9edaeef8abf76f685ffa5dbc674f11e8bfbf5fd86e4ae7f89fc922f8fecffa4412d84bbddefffffffffffffff5b7deedbe01fc10fff79eff95f95ffe007e15fc1ba78dedf7bb7,0xfe003147e001704944000018a7fa00b83077f3fc4f67ff9e7f491000ffcf3fa018007fffe7fb5f6ffffff7ed90df84fadfb0737e13ebbbfecf13000187006338010037c0b29600a038002b7c022f9823063380100070003f779f6210a577fc0abc652c017eed7ee9e2600030e00c67002006f81652c0140700056f8045f30460c67002000e0007eef3ec4214aeff81578ca5802fddafdc008000c0000c0000c0000c000008000080006cec10000000000460300003000300038083000418601800002000000002008000000184808c000418600380018fb0000000212803e028610020000002301800000000801801a0043007971ffff40409dd132177780057,0xc1ffffc0100008001cbfd648cbfa00018007fffe777779fb5f626100308005a67f93c02d402cffffffdcdffffffff7bfefffa77bffe09236effffffffb3bcdfa27ef9a8af7c6a77f7b435bdecbffff7cd403454ae701af6fff3fffa77fbf5ffd7b7ecffd77813933ffe7ffe9dfefd7ff5ed80d4ec0200020400008000000004000000401000000020100100000401180030200000000000000200000000801811000c1180000808061010c010080080000008002000404c7984cc008e000010062370008000004100000002000000100000d607bff9f0018a04ff4017063e3e67e98cc00409d68050118b00006180088c001f79e9d6030d00446800ffffeffff,0xefb6d66d59c401cfbf37dfac00a09091024857ffffffbffd9cb84601b47d48ff5f42900ff0040509617e4c0408c40313ffff7dd16200400406ddb7ed6fdbbedb7ff824a92098083189063f0020406ecf827b3defffffddd8d6051c1bbb7b776db1de18c0180043ff83efffffb6edbf69bb38a8b20b2c45dd8d6071c1bbb7b776db155f55bff986b57960833e672f9c3f0194800219ee70ddc77df5bdbffdfbf007fd7dff5f42007faba01818000bbff7fffbdd36cad0296e04a92feeb7bf77eeffafbfebedfba220485dddfb7e0480bffe00005e9c18000c000000000da0009000cc00fff8520a0152003e440004400002049257e1100088000201ef0c544000,0xe97eb7f7fbfffbecfa000007ffdf84b085fe08960fffffffffe16d3fffe003ef7be15b702e2bf3d287ab898033817381fbff84b08308001d272849ffffff77fdf543291ac3b01b4ca003fd7d36885882413902c4367f0008a7fffeeffbe201ffffbbfef886f0c45ab416588a080cefc36670f5b9e98356d224ef0c6abdf78dfff3050356ddbbdb6dfe01effef7ffddb76ef6dbb06c5661ffa0023041a09b0078041f3a7f84c01811c8074002ffdfffc040218050480831824c1af6],
pack [0x262f8bd0000000000a280000ff7fdbf000cf800000000091d9fcaf12e7c25856900000a800000000000000000000fade8000000a80000800000613bf7f7f38000880ffdbd7a7b9ab4a5758ca9f044098000000018000000002c40043a8dff00008c00850100001ffff7cdbdd2eff7e005f79fefbffb7fe31000000004dc000000000000000002082ffff5bd7f819b000bfef83e67e427f41ef0d0e2202082f5bd4019b35ffc000007fffff7ffffffc0dfd7f6fffc000297de6efaac0000085b7f5f3ef7e011e8bff80000000035fcdfedb2fdffe0fa440000040000000000ffffc00000000000100000007ff79effd7fdde00007e95ec11a7800000000,0xfeb7f567ed857cbfffff5bfab7f4c2be5b7ffbfeeff600ff023fffff007f8103ff1b80003000104fffffe811f1ff6fe5204ffffdff95ffffbfbbed018f808339010027808bb4af83fd1b8b7c023fd823603b901077f88dc4470430cb0465f9823015395d00004047f77da031f01067202004f0117695f07fa3716f8047fb046c0772020eff11b888e08619608cbf304602a72ba0000809fffffffcfdffcfdffcfdffcfdffffffffffe6ced701000041b87603001ff7cdf0c0380c300041860180004200000000200900000018480cc00041860038007fff000000e293ed3e028630020020dc3b0181000000f819801a00432a79710000ff9f22d1d8094000000,0xa24708a7fcf3ff5f8340abfd0000fe3ff1b800037ffffe001048654532b5d5e667d3f02d602b4002002720006485694a5a505a84001f69c029c6899217dfb3b7dd3f677ffffddafe27fefa7d74e344fb3be7fbb6c2f976f3a0d40ffaff94ff5bb7810502881e10cce80283febfe53fd6ede00fcec0282e2c4000081fefffff5f37033e010007b8c20141100077dcf181c38202d41c603405c0282000000801811f00c1180039ee9c61b10c0100a08800396e9c02b10404fffe5ed86ce001fd70623f00080403441804800e2c00000106bb7f707bffbf449aa06fe8057cb7fff77fdded0540dfd015b21cb804063e030ad4024708dd8031e01856a0100004ffff,0x1f72267ce3e840c820701162272abc95a80000004007debfefe3fec00a00003d802000080bffff0069e6d8d6cb2800000000008241fff800000000000000000facfbddd3cfb1ad96400048429013fe7bfde0000022010dfdfdff80000000000000000008400031fe000000000002404fe8f20000022010dfffdff80000000005403dc002f6bd586b767f774fd840019bf21a26009fdfc7fdca100002a000800000000034000000000007500ffff000000001cac010000000bffc000000000000000007fbccd795a00000000143400100c1a0011cb0ce5d721e780dca00e241ce0100000b016959ae7a56c3e56eb97fb77fdff95b0cadd7377210bffffff1,0x4934a7b7fbeff9fdfdd762f400000000000000000000000000016d20001ffc00fbff5f402c25e3d6a6a81d3fbffdfb7fc00004b0fc7844192f500000000080020affffffffb21f48280000009e95fb95f7ba7b8bf7400048d80000000000000000000000200007daf4000006faec00000017f5a3e80000000000000a800002000450dc000000000000000000000000000000007fffffefffeffebe7fb174000000003a00069edb9bacb63dfbffffffc1fffffff06bd8b1db6fe000],
pack [0x800776fdbf0000006540a17ffc0443c1a100110040000000191d8022050f7c25851708b6412ff0000000045b2010014700800003fe120402840000800000000000000004102178400002b77daee9c0000000000000000000000000000022818800008c0085330028531107c00c01100a00018c42000000e0008c00430000232002182000400000660a2988700800004b040381823e026013e00e2080e22660a270080004b04020400009110884ff81f0000bc1a27c7c000286310e181c0080821a70305c020001f881180000010001f8070001783440fa440000000000000000b2b0000000000000000000005c53825f80780000007c000c0183800000000,0x58802141fe003f8900004010a5ff001fc0477328482400ff82891c00007fc1577e7f00003e0df1f1b9d709631e0fd07f2580423f01fd11f40f5f12019fc0d67a7c003fe0a28700137e5f0f7feefffe477d23a5c4eefe3f84cf64b814edfffe0cfdc50e000337c371ebe24033f81acf4f8007fc1450e0026fcbe1effddfffc8efa474b89ddfc7f099ec97029dbfffc19fb8a1c00066f86e008000c3020c3020c3020c302008000080019310100000041806603000021003001dcce3000418601803866708000003008800000fbbccec00041860679c60000000000023e80f61d9e10020020c03301808000008819801a00432a6000000041dfbf0022162000000,0x4057aae6dcc36e1b6000abfe3405ff77e7f00003b373580df1f46100308005e667f3fa8f0f8cfffe5a9ccfff9b7a96b5a5afa57b2d40963ff9efac6deb1bcdfa27af9a807742257fd9011d9ec8f7d67cd41b444bfd07af6d5f2bf2855feb14ad7b7efaf97761ef3337fd7ca157fac52b5ed83031002820284000080fefff8004000004010000010201411000044001f003820a9d801c238400282000001801811000c11800068000ee070c0100a08800060000f8070404c7fc5ede01e718001062370008000c3b10c600002800000106bb7f707bffbf44b8bf0bfe603f8082e6509049703e17fd80beb3a3e0067f0359c9f04f69ff4033f81acecf8000071adb,0x8d7d80181057f820181102b7bbbedde000000040002040001c01028600a08060a0000a080000800001072000e400008220000c10000100000280000000800013040000000e4001c00441916bec0004001000001d7ef2000200600000800cb5f78117e190004800000048000015afb01304000001d7ef2000200600000800c09082000400000618000000d001c000490160997f6000380200000000000843ffff00a088083effe01410aff000080007fbfe3538000148044002b05ffc117fffe01410046ef7dde000000c05c3454b01e1a16390000800018007e971e06b68e8f8000c5b0b6142000c4001c400004dd36073410000800002001afc508000,0x400000200281908000000000000000000000000000880000000000000000000000000005040000000000000000002000001304048500000000080020a0000000009c02318000282417004700006803800000136480001000419fe00004001060dafb8000000000001005abeddc0001401000008005afbc12008600008aa200000000000000000000000000000000000000000000000000000000000000000000000040000000002fbdfffc00000000000070e00030000]] [ pack [0x4427840d9825ff0a0adffffdfffffffc50d1cfb495139852e7ffffc0be60800000061b023e67fefffca7fd222e8185e19e488ba06178679fe1a001ce61ebf2680021b0e000000000000207b907500003a1c00000008071d0cfe00000000],
pack [0x80819f367c0fdf5f9bffffbe0000003af2e000b000067ad1fff7c30419f7ffefff804c1c19e760003dc03fea3fffeed86ffa8ffffbb61a01c5c62300200011700000000000000000000000000000000000000000000000000000000000],
pack [0x801f0000076000061ffffffc50d1f0447ffc1852e7fffc0f000036350001e03c00000100010802c9d1762a1e61b2745d8a87984002039c019c140c80fc000000000000000000000000000000000000000000000000000000000],
pack [0x1ffffff010000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]])) (inflate 13948 3266 (minus hi lo) (lookup2 3266 31 189 26 [ pack [0x8e0c815],
pack [0x2df4845c],
pack [0x788ca1b],
pack [0x311a0],
pack [0x41ad21df],
pack [0x6a13fb7f],
pack [0x68001000],
pack [0x15fce7ff]] [ pack [0x2caf6a0],
pack [0x189df61],
pack [0x2493e9d],
pack [0x40000],
pack [0x227f906],
pack [0x5fbd2d],
pack [0x6de1c8],
pack [0x2120233]] [ pack [0x11efd08f6151b450f8b82b52f04009fff6fb0b99a70fffdbfc2e76d99eff724db482442fff6debc447fdfebc6f0a670044177e27b8350065f42be3dfe2cbc203bce2d40d35bfffe086bfaadffde042cd5d073832000bfc7dfd37ee2dffde042cd5d073832000bfc7dfd37ee500000004e8500435287e00e7b7c0f0f80441c3fc10d2de754931036230c2600000e02c665c1589198c02ad6ee5edfbbdbe701100430813d4ff9c20c47391070044038fed99effc3e3e00420780ffffefbe15656000025ff7e411116021f73ffbf5ff0ebd2004a3fff9805b96e7ffffea2bbefff7ffffff855843fd6abfbf7f3af7ff74db8c1f7ac9e1449f493fc1fd63fffeffff,0x9d26b1e3f00050805084e161c1fe3820f14100008446a426400e100000110203777fdd1640fffef32fe004fc09800201c77fc04070800000001e6130190013b924008109cbc064007f34809f781cc79afefffd8296ffbfa80073e3dd3d44a392d93933b7d6a00c3af8f7371effaf73fffeb0040001dc40c003002f5daebddf7f7e83dfdfbad3defb8f7f7ff04a27087385c6dffb020a4bf2],
pack [0x48efe78f9e0640509ff62922001016738438f0220881ce10e3c0883383008c4c8480200ff04d81e402020147b0f59ac0081b3fe800350065040a1fbc1eabd0e80420fc19f3a1fbfedff7fc51ec1c267cdffffef7f18fc3fbf79062451ec1c267cdffffef7f18e03f3f79062081000000c20004d10241ff18483f0f0620803ffc0080398e1fd7ffffffffd081001b8422981ca1319c03d83229120c4241c08400000013d41f03cf1bffcddf8f09090d1f77120fc3c180000300fffc6febd76d7fcfff6ffe1fff6f6f9c18009856770ebd2ff4a39f39861b16ec00312c31dcbbfec00e2b19c2887e7ff9f8ff3f0faffff9d5217fdfcfffe7d1802c0ffc42afffec,0x303ff3e1c00340000000f83f1f03800a0104026c0060080093e800000001102fc000002edfede62f020018043c00000114568be0000040087e3e4002e00000206800f80010038000a7ff7c01f7a1cc0157efffd9296ffbfffff8e1fbee3bbdc6d02c6eee614bfffcf87ef3ffff87efc001ec0f6079c23a0007817d8f62288508000e0200028520002000001204220ff8c7819087f801004e2],
pack [0xe4efc48f040600508019c02cfc140073843c20341c61ce10e0808031922041a88ace16eabfc495e7b6601015228e833d1b933e07dfca879a0408000202880d1584ad0094c68000002000021064028db3b2c081058b25c008340c1921064028db3b2c081058b25c008340c1908a942a5084009c370475d530483109062081c2ae73eede75e468fc9d7f3fe2a188e472112ce826319fd2af819212044241ffc6e9cffa70dce1eb5530738107420a1dee52a0100040419104437d1897819428a7764fbbf803edec1d033fe23aed9dff1fc3fffb5c60c199edffe3ffdefbc40100016eb6cfe77d77fdf88607081df803bbffae9f802c37b61e413fc1ffffbd59ff7b,0x1263000003400000a200c7ffe39c720104006c00da88a593e800000000000ff777ffaec40fe62fc73e18003c18000200000be0000040000001ee02e003e8206cad0e001003800006e27c01f7a3000157effffd296ffbfd27200000001000001800022241088ed0e00003dffe02a200010cff2006003a93a7cfed0e622885fff7e63ffdf8053def80f7f7f29c262c698101808514e6dc9e3],
pack [0xa4102840000000000001c00c01032000000400041060000000000015a8d03bec8ea1000090767e03b00201684d40743d13a88050200000000912039e02982200000200000021fbc1000802106401100014073e80044bc079fc00002106401100014073e80044bc079fc00007700bc02be87f422ca80a00c440000006000000250890c67102041000300382208804000080e006118000241008100040418f42e4220108b2007430e4000000400215e8a00c1204020191044005008401940035f67fbbe802040080905c20daa815ffffc3a0030060c671c0e9f04d400200000001469408e658407d68860708c0f003209b8c5e0000200024272f000563bd58ff28,0x283b63a1540100000000b02e1c1f800e0104020000646a42f7e000000000000fc0000000441ffe3d328000097c00000108212fe0000000087e3e4003e0000033e80008001997800006e27c01f7d500313fefffd8296ffbf858d82039ee3b0d86e02c6eeaa35361eca80e7371ef82e7ffe10c0fdff97dd20007816c85451422000819800206fac0106600080d4211508620000058021021001],
pack [0x191030007b53f40018a0296202f8c8004003da93a58801001f6a5ed7a40f084ca4800005d05600200002014100c4900008080060008001080d1800020298100184a0000404800000f816021064011081100001000441c00834040821064011081100001000440000034040800a142850800000240000110000010101d23a01740080e779a64c000070060d4475005399a3149157ec2576911a0000000000000002400090000041000020003d21a1881224000040406a29ab0022a411800025764fbbf802040000001dc220499000ffc3f0035c00001f897febb29ee8000000006826cf6300007c688000081d080330d9842100080104240100000ffc0009ff68,0x1016f340940000000000b02e1c1f800e0000000000c008006400000000011020000002005ffffe3fc2800005400000021456ac000000000000004803000000138000f8000814000007f348018003cc302fc0003c0000000780000000021000001a40022ae35a00c0e0000f71ef000000010800c0062000000000008540000000001800000680000060000000000000c81ed4bd22a00000210]] [ pack [0x4c59cff401807dc291ee429e2823e00f8bfb7067fffc06],
pack [0x1fffa6a30a0e3fdd02919fe2a02a3f9cfe0300f022e10000],
pack [0x1fcc6fff0bfe01b0c000601fc1fde3e0019c000064000007],
pack [0x33d94cfe0ffe4c3f698e5fc03c00000000040201100400],
pack [0x2000000003009000001e00000030140082200006c7]]))); let yx := (inflate 13948 3266 (minus hi lo) (lookup2 3266 15 523 27 [ pack [0x34f],
pack [0x78c8],
pack [0x34f],
pack [0x880],
pack [0x45c4],
pack [0x677d],
pack [0x2102],
pack [0x4eec]] [ pack [0x572e401],
pack [0x7b65777],
pack [0x2046033],
pack [0x5f38500],
pack [0x5c72bdb],
pack [0x5f58b26],
pack [0x1118b08],
pack [0x26a74f7]] [ pack [0xbfefdffffbf9ffff8747fd8ff7fbfe73cd3bdec3f1f9cf34ff7b5fd7e10085fecfffbffa2f0901fdb8000002903108ffb3f3ff9f980078000fde1fbc1fbfedfdc7bd2bf6cee1fbde01405530661fbdb3a6fff84dffffc3fbc2cc19d30661fbdb3a6fff84dffffc3fbc2cc19805e01780d380ffdbd3802a08800e0649db3ffe899c43188610822c1c87081f7efffb800000f6c7d7f09a880000200100920f6afffdbd9c67e0008a0bffefffbdb1f4f00042200381927fbdf82a18138075fbd0e0300017efebec8f9fc1efff63a388e03c7ffc7c78f7ee65fe1bffced3dffb776fbff1d7fffffc11f98787ed0dfe588b2fffffe6243eb37aff6f1e0a9fbd59017f,0x7c00c1e210bc7efc7eff83943000c038fdf9def2f1a80a50018fdf397b800003f7707ae80034028c501ff7282e7efbc00005817c7efceea7e3e3f9e19dffdc004fff79ee120677cb80c032f807c0048c0000003128000057ff8e1fbee3bbdc6deec6eeee3dffffcf87efdffff854d0012f07060008201607800908542288500000e40000285220021080000ff7f83105ef63f055b3987ffe],
pack [0xb7fff8ff61fbbfff98b9d4edf3fbe873cd3f0ed5f579cf34fc3b57c47eff7bfeefb38d3fff7fffffbe62117d6fcef73fbbfbbe77b88079080fde039e039fd201c7b203660ce1fbdef81e03306601108114073f88045a0071fc4408b306601108114073f88045a0071fc4408d0f743dd0fbd0673dfbfe11e440010107db3fc3fd9cd3ff7de66c10007007ef7effe47399afe256c66c2fff919a10004041ff6af6734d9cf7e1fc71e473a32770b2f476f2ac12044241ffbdfb073ab791b41175f65fbbffe7edec9f93fdc2e0499200fffffff77c78f7ffed7ffbb29efbc5993367e826cf6bedbc10f887876d1d0e0bbbfdb7e1e22c37b7266f401e0fffbd59ff7f,0x3effffffd40905aa05aaf83e1c1f800e0fd79e0008e46a42f7e0e1000001102fff7707805ffffe3f0780004d7c8000231c77afe40708000000007e13e1900133e840081098978640a7ff7c080003cc31bfc0003c0000000780002039c21008403ec0002ae3de10c0e80e7e21458045ffe1fc0fc07f7dd3605f816c85422885000018400006ad22006108001f677bf0cf3876afffb338a7fff],
pack [0x110030006153b7060019c06cf3fbe80040070a95a50801001c2a56c4362f49ecaeb38d300f4994220662115522ce933d1b88004798000000000000000003c000431000020840001e00000000000110810000000804500000004408800000110810000000804500000004408805601580d380000013f4112040010107d23bc0019c430000466410007007ef64fde421888fe01600002c01108810004041ff42e6710c0000e1e851200020007022a00652a412044241fb2de8070003903ffffffffffffffffffffffffffffffffffffffffffffffffffffee9fffffffffffffffffffffefeffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x6c00c1e0afdfffffffffff8a0e073f3fffffdffff011518081ffffffffeefd03fffffffa00341e83d7ffff003fffffce388081fffffffffffffbffe1fffffcc17fff7ffe6487ffff80c83fffffc3386803fffc3fffffffd00000000000008001ec0002a21c600c0e0000c214580450001040fc00020120007816c0000000000001800000680000060000012000020c91854ada0033887f11],
pack [0x480010001e04400020002b12f3fbe8004000f12a0a80010013c4a82ea000000110338d300f09002041818e800000000044004007980078000fde039c039fc00184a0036404a1fbde0000013066039983240738000e6e0071c00c1913066039983240738000e6e0071c00c192f56bd5afd3af00001381c4138830c8f824c1c0019c4300000000e0810c38008100e00844401da9288008004c44e207b3be009506710c0000e00304100020000f4d0a800000e000303e004200020003803ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedf,0x37fffffff50905aa05aaf83e1c1f80020fd79e0008e00800f7e0e1000000000fff7707805fefde2807800043fc80002300007fe40708000000007e13e1900133e840081098378640a00e7c0800030078bfc0003c0000000558d82039ee3b0dc6deec6ceac21b712ce80e7d71ab8045001600004000002c000000018f6000000800080200028000002000000000000c2087895000033887f10]] [ pack [0x7ff7ffffbffffffffd3ffffffff07f0c00000981733e00070000000000000000002001a020002079f1fffffffff80fff800003f975bb8009e0189b0000006fc00e0],
pack [0x7fffff807ffffffffafeffeffff2acdc07c00c01f346000000000003fef000000001fe5fc00000060e0000000007f0007ffffc068a4000401c07647201fe003ff1f],
pack [0x7f801b07fff80107d000057c2c00000c05f346000600000003fdf00000000006001fffdf801003fc000f0018007ffffc0155bcffb603e89e8dfe0000000bf],
pack [0x7ff9a07fc000000002c00000000af8dfffc00801730000060003fffffef00000000000000000000001e0028ff0c000000000000000047fb60000000000006000000],
pack [0x760000005310010000d072080000584807e000103fc00000300000000200040000000000000000000030000000000000800004000000002003df000080]])); Veto.mk 13948 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x861006008c,0x379eff9ffff,0x80014600,0x3ff7ffeb973],[0x8000fffc,0x80000000,0x0,0x3ffffffffff],[0x2f7dfc7b971,0x3feffffbb73,0x8610060006,0x2714fc0fdf8],[0x10920390003,0x3ff7ffffc8b,0x170,0x18fb03f468f],[0x378eff90173,0x871006ff74,0x10000b888,0x378eff90207],[0x3ff7ffe468f,0x379eff90207,0x3fe7ffe448b,0x8001bb74],[0x3fffffffffc,0x879007448a,0x379eff9bb75,0x8610064488]] [24, 39, 44, 45, 61, 62, 67]) (let caps := (lookup2 952 7 196 17 [ pack [0x38],
pack [0x17],
pack [0x0],
pack [0x3f],
pack [0x0],
pack [0x24],
pack [0x42],
pack [0x0],
pack [0x66],
pack [0x0]] [ pack [0xcb99],
pack [0x14a90],
pack [0x1cb05],
pack [0x197dd],
pack [0x21],
pack [0x8ea3],
pack [0xeb0],
pack [0x18f21],
pack [0x1a3fb],
pack [0x1]] [ pack [0x2201adfce0003a01f800006c17f82f59ed877265ce06002430048ffc003f7dfa79a177978cc0f823d04014d02773ebb9de476edbfb3efbbbffe92e6fdffd3befb1f8e181b6bfc70603ffbdfbcf73cf77bfc1fcbde8e1affb7c1f3c0bdebbf3557dbb528381c5e8556d60844c83140e2a798373011fdee2],
pack [0x4201cdfce0003a7e0000006c03f82da22550045010060024303391fc0032041303ab0042110ff023f1fc11102603e701d387763a1aa6185f495f619a8a93f65f5b37eefeffff19bbfefe111a800a800fe73faee9555fdf2debf767ed8df7882211b811038345e80228808ea70218621209800b07fcc503],
pack [0x8101a1ffefc018010100000003faa5002500000780200000040421fc7852040e00250000000ef28ff9fa32808d8062c41200661bba26b8bb694f21eeaeb1f35fb177f0ffb6b7e543fbefd30eb086b087b7b9adbbf2d9edeb7b97b59bbffae400080084008500010828003c0402104200000002015ac401]] [ pack [0x80000300213320e633670dd7827bd7ec7f87f9260f6c91801],
pack [0x40f00300257d0180201813005e1f04c4407c4f85f49e157c1],
pack [0x800c02203401c161300c520ca580de2fbf280494a0905d0c9],
pack [0xc00000000202603008020102031180004034c1007380c0],
pack [0x10]]); let marked := pack [0x100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040180020180008000000000002040000008000a001020040000280028006000000000000000000000000000000000000000000000000000000000000000000000000000000]; Trim.mk 952 [caps.take 5,caps.drop 5] [ pack [0xe008d007fe001c6c07c1b60030079de21b700befc1f6f43d84641003f830001e04940040110f72ecfdfea799fb999dfff7fdb9e7e7d9e7aff7f7dffffffefdfbffffff7fff4ffefdff9fdfbd77ed77e9fffffffffffefafffbffffffff7d7fff04888783be59b13fdde43e1f02587bb8efd7f7506f3de9],
pack [0xfffafe07ffffffffffffffff7c079dfbdb7f7ffffffffeffffbffe03ff73fbffffdfffffffff7ffcffffeffffbff9dffffffb9e7e7d9e7eff7f7dffffffefdfbffffff7fff4ffefdff9ffffd7ffd7ff9fffffffffffefaffffffffffff7d7fffffffeffff7bf7fffdfffffffffffeffefefffffeee2fff],
pack [0xd396f807fffe1cfcf8e0767f2c07dffbc3fff9d3cfff1e33ba743e03ffff3bfffc1fffbdbfcf42c47bfe85980847987fffbf31c10601000b95f7c7928858fc132147dd7f1d4ff8b9fc0c7c047f447f4096bf5f7fffd8a26ff78b85ea111000fffbf5ef83a20905ff1c9df9fffe1fda7e1de00baee7050f],
pack [0xfffefe07fffffffffffffffffc07dfffdbfffffffffffffffffffe03fffffbff3edf33fffffe7fbcfdfb6ff7fbfc1df9fb60b9e6e7d9e7ef6755dfefb4b611fbfff7fe7ff8473ef9ff9fa3dd6cfd6cf9ed7fa5a3389e589a53f5fffd2b7d7f7704499fff7ff6fb3fdff7fe1f5e79eff9ebdff2504f37f9],
pack [0x5df6c604e1e3ddeefeffffffec03d65ddb8ffff20e7981b1392bfe03ffdffbe4ffd4ffbfddfe7f9cfffb6be7fbbf90f9e337390247d9e347f7a2dfe3fff689f3bfffee7e5e4536edf91f83e524fd24f9fff9b490923e481a7ffdff97ff695fffff7fffffefffcfffdfffffffffbffefffdeffefecf3fff],
pack [0x5ff6fe04e1e3ffefff1fbfffcc00105fd00ff679bf06d5f9fdabfe007763f8e0fbc0ffbfffcf728c7ffe2781880f907df3373100060100037102df82ae10c8132777df7e1e4dfef9f81ddf0577cd77c8bef9053e92f8000b4781bd93b10007ffe6ffffffffffffffdfff3fbffffffdfdfffffdfeef3ffd],
pack [0xfffefe07ffffe7fffffffffffc07dfffdbffffbdbf56fffffffffe03fffffbffff5fffffffff7ffcfdffef7ffbf81dffffd8b1e7e7d9e7ef2755dffef7be75fbdf9fff7fff4fdcfdff8e7cfd7f757f7094bf4fdefffefaedfff315faf7543f229d4799784ff6ebc2dff7ffe75fb9e793e00f52480803ff],
pack [0xed68c207ffffbffdf90c36fffc07cfbfd9bf7e7fffafffeefffffe03fffffbff3fdf33fdfeff7ffcffffeffffafb8d860cff88e7e3d8e7e9f2f701fd7feefcfa7fffff7fff433efdff867ffd7bbd7bb9fffffbfffffefafffbfffbffff7d7ffde63af7e73782573fcbfbfe5ffbff7dff76fbfdf6e83fff],
pack [0xbbdefe07ffffe3dbfdbf6ddbfc06cfbfd8f7fff27ea9abd24fff6e036efffbfffe5effffefff4ffcfbffefffdbf41c7fffc8b9e7e7d947eff7f7dffffffefdfbfffff17ff10be2c5ff97fffd7ff57ff1fffffffffffefaffffffffffff7d7fdf7ff766defcffbffdcbea3ffca3f67d6dfffffcfee93ef3],
pack [0xf7bebe07ffffe7b7fb7edbb7d407defdcbcff61fffff7fcfffdffe02dddffbe5fb4fffd7ffff7ffcffffee6efbff9dfe2dff99e7e7d9e7ef97f7dffff1fefdfbc98fff7fff4ffe7dff9ffffd7ffd7ff9cc7effc63f3efafcc7fecffc637d7fffffcfffbdffbf5fdf5f7fffeffffffcfff23ffdfeef3ffd],
pack [0xbffebe07efdde393ffffc980fc03d65ddbfffdae7ff9ffdfc7dbee01bbdffbfdffdfffffeef04ffcce03ea7ff9ff8dfe0cff88e7e3d8e7e596a71e15714efdebcf883100110be2440017fffc3bbc3bb9cc40f3460f00fafcc40aca14607d7fddfffffefc5cfffffddf7ff1fcfff79defff7ffdbeef3ef6],
pack [0xfffefe07fffffffffffffffffc07dfffdbfffffffffffffffffffe03fffffbffffdfffffffff7d78f7fdeffff3ff9dffffffb9e7e7d9e7eff7f7dffffffefdfbffffff7fff4ffefdff9ffff95ff95ff9fffffffffffefaffffffffffff7d7ffffffffffffffffeffdfffcffffffffffffffffffeef3fff]] [(inflate 952 23 (marked) [ pack [0x90000],
pack [0x7ff157],
pack [0x628],
pack [0xd8883]]),(inflate 952 23 (marked) [ pack [0x3ff77f],
pack [0xd8883],
pack [0x3ff77c],
pack [0x883]])] (inflate 952 23 (marked) [ pack [0x27000],
pack [0x427000],
pack [0x2],
pack [0x1],
pack [0x400001],
pack [0x0],
pack [0x2],
pack [0x427880],
pack [0x3d8140],
pack [0xd8ebf],
pack [0x39077c],
pack [0x348ffc]]))),
(let baseCode := [ pack [0xd64844549282215694904915a92957920d8a272912b76d9caccadfc0cd32738acc651659f34c9db575cc959eb6ad6b5dad45bb1daf614ee41642e71598ca2cb3f3b760b60b616c558ab15590915fd179b0ea96cef9d45aaeb2eec94110b7ddbbcee563aebb75d5d51af76cc556d2d91564bdc2f72d9154d169b56529e9b4b68ad2d255a5b455ca2e7c94cecab69572ed9282216d33db4ab4890d76f79f25336cc56cc569cba3b2ae721ba2f9ca933745d39543251c8679da6dba70d4bb351653df6e9c352ecd4594f7da6eaec1246df711479b88a3e68fe34fb55d6df6a1239b5091ec2a3587fb9944f286ca3b6e68a54aab4d6ab0c5a3dae848aaca822158a0,0x7480564a0886d928221b2504436aa128],
pack [0x9c4a465e53a6b59d94d4d9b589395704598a320d14a628c834529feedb6af6aa6acf33cb76dabf2de74a94d6e5bd9cc8ca4c51b6cfdb5bed7c6bed54d59e6796f7ffd6fd6fcdf9772ee5de4cab9ff3f375ca264bf75d56a496bf9f75bdfdffff9fecefbeffe71991d3fffbbdf78bf2dfd2ff5becbf2dfbadf758bcb7f7eafd6ff7ad7f57eb7f56bdc972bfaffd5fdbff3eeb7bf9b7feafeb5ef7ffff725caffbf7fbf7f3032b20eef63ebbf3134a7d77e6267649fd9efbffffeffdfffe7dd6f7fffbff7fff9f75bdfff36eefbf7ffffd5bdfbeadefdce54b5d1ccb7ffc4b9bfe25cdf992bcf3fff5f7fedfd95fffcabd6bbf9a43198917ff3effcf3be6f79dbb,0x769a7d4e9ad7f53a6b5ea74d6bc2290c],
pack [0x70b0a933490d8cf14a61b46366848fb737555db2671d5576c99c7fe262c11875309ae8a618b044401c312a218803c6b6719b6c637e163051d12030ea6135d14c29931c11c118220c4188336966ff852063812520644cc6144e060404841288916450514511386ee60c7222000e004001101c40600400120824110c04c488110082040440880446050830260091011044080908611288808114212263420c09224062407c6dc2fb252898807012001100f8db85f64a35395ea88921b1981012118e22486c6604048463824a24125124f152cd08a96690c98a590c5324f0428948214481108811f1c682487474c925198c3981e3f7d37fce8990a279a50d8cf616,0x6141112436324490d8c8921b190dc2b2],
pack [0x71dc1cb336c062f0f7b80f1bfdef6fdb87fbeffbbbdfefbfeeef7fd9413030dbdc619e79b04c0c343c5d879b8687e65fbdc1bf1bfe000e4010d061b7b8c33cf3619300100100200c0180331010ff812c1870dbfe6832390bf9e63be27373889164515965913c777f8e3221ec3e3047830c1c303104783c30386ff318588410c1823a0c20860c390617cc42019083004477c4e6e20888418e839b226385f31121a0a1a0bc7ef0df9528d8703c6df190e078fde1bf2a2534381886d80c48ef89cc8e21b603123be27323848194240ca4f0a021485010a11ef422f33ca4f1b06508d832a26c57cdf18160508442292404720679e1b8e066e089ac19799ac062f028,0x7fb6b0db018a436c06286d80c51ef079]]; let ends := pivots (width 2175) 15 baseCode; let startsPilot := (width 2175) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 12 2175 startsPilot (fun x => ([ pack [0x5f8e0079403e02bfffbb9ffffefebfafaf9e78fc785e32],
pack [0xffce07f9f4fe0ebfffbb9ffffefebfafac9278fc784fdf],
pack [0x598e0789b4e20e3fffba8076723e8c0b8a0820e458421e],
pack [0xff4e01f8763e06af1db01b89def6b3ac2f9e58fc201cbb],
pack [0xff000649c6e208a0fca39f818ec033a4210440b07813ef],
pack [0xa040000002e20810fc82807600000000000000a0585bf1],
pack [0x86ce07b0b6dc0c370f991c2ffefebc0baf9e385c780d4f],
pack [0x79c007f9f21c06a8120907d8220a0fa7879e780c0055e7],
pack [0x8aca07b9b63e06bf033a10760200202c2f9e6040205d47],
pack [0x754401f040cc0c0000018409f03c9c00000018582012a8],
pack [0x86c00641b6d00a8f0b3b0fd10014000000000010004e09],
pack [0x200000004000001014809baef02abc2c2800180c0001e0]][x]?).getD 0) (groupPaths 6 (width 2175) startsPilot (baseCode ++ [ends]) [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])) (let lo := pack [0x15f8fffff7ffffffffffffffffffffffffff8002181201e0006048078001cff4fdff30dfeffdfdffffdffffffff0ffbfffbffffc37fff3b76efffef9bc1ff9781df7ffffed6fb7ddd3dfffff6fffcefff82ffc3387ddfc5e3ffffff7fe7fffffffdbff7ffec7ff6fc36ffeffdfd8ffedf86fb9e7fffffffffffffffffffffffbff800fffbffff57fbbfddfe0b03ff3bbcff7f0b7ffbffffffff]; let hi := pack [0xa04000008000000000000000000000000007ec027cd7000009f35c00002300b0200cf2010020200000000000000004000400003c8000c489100010643e00687e2080000129308200c2000009000310006d0004408220020c00000080180000000240080015a44b485200100202b489690a08618000000000000000000000000007ff00000011f81e000201f4fc00884b219200800400000020]; let ij := (mergePlanes (inflate 1225 929 (minus lo hi) (lookup2 929 15 53 11 [ pack [0x4990],
pack [0x193],
pack [0x166c],
pack [0x7fff],
pack [0x20cd],
pack [0x2a78],
pack [0x3840],
pack [0x45bf]] [ pack [0x5c1],
pack [0x550],
pack [0x372],
pack [0x6af],
pack [0x4d7],
pack [0x5ff],
pack [0x529],
pack [0x0]] [ pack [0x177ffffffff800042e2fa7a9ffff5f69f5a1a1b01e53f80012064040885087250c0020fd34ee0fffc40ddd79c00000c00000e83fc00016160b08ce25f897ffc4f0ec7fffc00f80002ff55d40ff92c9802c0ff92cb0444740a1c011d028703ffffde800f7f800000000007f77ffffc57710020e00],
pack [0x1ff000000000000000007a3a000001f68f41e1e2ff1acd00000120000885081250c00403d34ee3bbfc40dcf799115a32c0000dbf6ffffffffff1ae02400904a0490100000000f80002ff2a6bffc6d37ff5cdfc6d34fffffbfffbfffefffefc000ede800d7e80000000007808fffff8a8810000400],
pack [0x1e9000000000000000007a3a200001f68f519190000522fb61246675ccc78c7378e001dbd34ee00004637600121ed822c00004808401117c183126e25f8904a3f9febffc07ff0000000000400ffffffc08f213fffcffc6744a5c419d129713fff021000080000001f5c8100890000d7b418000490],
pack [0x80000000000003d1d0000400008000002424100f290001f7ae9040000007000cc040800000044039c0128661ec82e40000c8015b4abe3e581ae1fe07ffffc6f014003f8000000020055f3ffc000182af6fc00030444740a1c011d0287000001210002810000000000680890000800000000000]] [ pack [0x7bc081e27677],
pack [0x7fc07e018584],
pack [0x383f88034340],
pack [0x4000010080b]])) (inflate 1225 173 (minus hi lo) [ pack [0x119e19ffffdfe01cdffc00442471a99d7fff004b0],
pack [0x1b0119e19e0001000010000103bfe760007ffff80c3c],
pack [0x4ffffeffeffffffffa0a1bdc8077e80602ffff00a0c],
pack [0x1001000000004f5e423440001f9f80000791c0],
pack [0x9e0001001000001d3800023020538000000000f9143],
pack [0x118f81f810002002d825e63360218000000000f808c],
pack [0x15e607e07efffdfe0020a19cf800c7fffffffff06e30],
pack [0xe0707f07ffffffffffffffecfffffffffffffffffff]])); let yx := (inflate 1225 173 (minus hi lo) [ pack [0x100e00e000301fe00003ecffffffffffffff00000],
pack [0x1344520000000000fffff],
pack [0x100e00e000301fe00003ecffffffffffffff80000],
pack [0x130000000000000000000],
pack [0x400000000f97cde0020000030000000000000300000],
pack [0x406070070fffcfe005fffdec80046e8e62fffb87740],
pack [0x1ff9f8ff8f000301ffa0002007ffb90508d00040060f],
pack [0x1bf9f81f81f97edfffdd002137ff387271000038714f]]); Veto.mk 1225 [ij.take 4,ij.drop 4,yx.take 4,yx.drop 4] (lo &&& hi) [[0x3ffe,0x3ff803ffe,0x7fc07f,0x300003f81],[0x3ffffc07f,0x3f80,0x0,0x3ffffffff],[0x3007fc000,0x3ffffc000,0x3ff803f80,0x3ffe],[0x1,0xffffc07f,0x300000000,0x3ffffffff],[0x3fffffffe,0x3ffffc07f,0x0,0x3ffffffff],[0x3f81,0x3f80,0xffffffff,0x3ffffc07e],[0x3f80,0x300003fff,0x30000007e,0xffffc000]] [5, 17, 65, 67, 69, 87]) (Trim.mk 89 [[ pack [0x7c5422360889c335000000],
pack [0x1ffffdddff7725fbcffffff],
pack [0x42332000040],
pack [0x1ffffffffffffffbfffffff],
pack [0x0]],[ pack [0x10333000000],
pack [0x2404638e09e],
pack [0x330000000],
pack [0x3c37738e09e],
pack [0x0]]] [ pack [0x42434010d0023ccffffe00],
pack [0x1efffffffffff3ccfffffbf],
pack [0x612034080d073ccffa0380],
pack [0x192ffeffffbffe08901c406],
pack [0x13ffffbdffef7e08805fdbf],
pack [0x1bcdeeff7bbfffc8b75e9bf],
pack [0x1fffdbfff6ffffccffe13bf],
pack [0x1fd0276a09dccfc468e3e3f],
pack [0x98ffffe601cc64cffffe3f],
pack [0x1f79406bffffffccffff9bf],
pack [0x1fffd9dff677ff046fbffbf],
pack [0xff7fd95ff6344846fbc7bf],
pack [0x1fffffffffffffccfffffbf]] [[],[]] [])),
(let baseCode := [ pack [0x1fffdb2d96e2d97b491],
pack [0x1ffffebf5fabf5ffcbb],
pack [0x1fff880402204031176],
pack [0x1fff880402104031000],
pack [0x1fff880402004031000]]; let ends := pivots (width 73) 31 baseCode; let startsPilot := (width 73) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 7 73 startsPilot (fun x => ([ pack [0xfb],
pack [0xfb],
pack [0x83],
pack [0x73],
pack [0xfa],
pack [0x89],
pack [0x0],
pack [0x78],
pack [0x2],
pack [0x0],
pack [0x7a],
pack [0x7a],
pack [0x8]][x]?).getD 0) (groupPaths 4 (width 73) startsPilot baseCode [13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])) (let lo := pack [0x5f]; let hi := pack [0x0]; Veto.mk 7 [(inflate 7 6 (lo) [ pack [0x3f],
pack [0x0],
pack [0x3f],
pack [0x3f]]),(inflate 7 6 (lo) [ pack [0x0],
pack [0x3f],
pack [0x0],
pack [0x3f]]),[],[]] (minus hi lo) [] []) (Trim.mk 1 [[ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0]],[ pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0],
pack [0x0]]] [ pack [0x1],
pack [0x1],
pack [0x0],
pack [0x1],
pack [0x0],
pack [0x0],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1]] [[],[]] [])),
(let baseCode := [ pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1],
pack [0x1]]; let ends := pivots (width 1) 31 baseCode; let startsPilot := (width 1) &&& (1 ||| (ends <<< 1));  Wave.mk (SpreadInput.mk 1 1 startsPilot (fun x => ([ pack [0x0],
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
pack [0x0]][x]?).getD 0) (groupPaths 1 (width 1) startsPilot baseCode [14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) (let lo := pack []; let hi := pack []; Veto.mk 0 [[],[],[],[]] (minus hi lo) [] []) (Trim.mk 0 [[],[]] [] [[],[]] []))]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def outs : Mask := fun _ => 0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 300000000 in
def passed : PLift (road 0 outs [] 11 (unpack 11 checkpoint) itinerary = true) := ⟨by decide +kernel⟩
end LaneCover.Pivot.Shores.H2
namespace LaneCover.Pivot.Shores.H2
lemma gone {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {τ : ℕ} :
    ¬ Scheduled G A τ 7 [] (launchWindow 46 50) := by
  intro occ
  exact prevent (valid_launchWindow _ _) reached.down passed.down occ
end LaneCover.Pivot.Shores.H2

end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular OMA.S_ban_linial_internal_partitions_eight_regular.Orbit OMA.S_ban_linial_internal_partitions_eight_regular.LaneCover.Pivot Finset
open scoped Classical

theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro V _ _ G _ A t
  dsimp only
  intro h ord low high small count cap strict twin j jk H f ok prev _ pref lb ub
  by_contra hn
  have card : A.card=(Fintype.card V+1)/2 := by omega
  have p : Platform G A t := ⟨h,hn,⟨card,cap⟩,ord,count,low,high,small,
    fun {K} => strict K,
    fun {B i j x y} s a b d e i6 j6 x6 y6 =>
      twin B s.size s.edges i j x y ⟨a,i6⟩ ⟨b,j6⟩ ⟨d,x6⟩ ⟨e,y6⟩⟩
  change 12348030976 ≤ (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 at lb
  change (j*16384+trackTag G H f 7)*16384+trackTag G H f 8 < 13421772800 at ub
  have z7 := tag_lt p.eight H f 7 (by decide)
  have z8 := tag_lt p.eight H f 8 (by decide)
  have occ : Scheduled G A t 7 [] (launchWindow 46 50) := by
    apply enter p jk ok prev pref
    simp only [FitsSteps,and_true]
    omega
  exact Shores.H2.gone occ
