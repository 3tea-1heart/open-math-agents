import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1_H1_R1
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

lemma core_cap (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (S : Finset V) (hs : Strong G S) (hc : 3 ≤ Sᶜ.card) :
    twice G S + 2 * Fintype.card V + 12 ≤ 10 * S.card := by
  have w : Weak G Sᶜ := fun h' => hn (disjoint_cores G h hs h')
  have h₁ := weak_cap G Sᶜ w hc
  have h₂ := degree_count G h S
  have h₃ := degree_count G h Sᶜ
  rw [cut_symm] at h₃
  rw [card_compl] at h₁ h₃ hc
  omega

def Densest (S : Finset V) : Prop := ∀ T : Finset V, T.card = S.card → twice G T ≤ twice G S

lemma inside_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (hx : x ∈ S) (y : V) :
    inside G S y = (if G.Adj x y then 1 else 0) + inside G (S.erase x) y := by
  conv => lhs; rw [← insert_erase hx, inside, sum_insert (notMem_erase x S)]
  simp only [G.adj_comm y x,inside]

lemma swap_bound (h : Eight G) {S : Finset V} (hm : Densest G S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ Sᶜ) :
    8 ≤ inside G S x + inside G Sᶜ y + if G.Adj x y then 1 else 0 := by
  have ha := mem_compl.mp hy
  have he : y ∉ S.erase x := fun e => ha (mem_erase.mp e).2
  have hp := card_pos.mpr (show S.Nonempty from ⟨_,hx⟩)
  have hv : (insert y (S.erase x)).card = S.card := by
    rw [card_insert_of_notMem he, card_erase_of_mem hx]
    omega
  have hi := hm _ hv
  rw [twice_insert G he] at hi
  have er := twice_insert G (notMem_erase x S)
  rw [insert_erase hx] at er
  have a := inside_erase G hx y
  have b := inside_mono G (erase_subset x S) x
  have c := inside_add G h y S
  omega

lemma densest_compl (h : Eight G) {S : Finset V} (hm : Densest G S) : Densest G Sᶜ := by
  intro T ht
  have hs : Tᶜ.card = S.card := by
    have e : Tᶜ.card = Sᶜᶜ.card := by rw [card_compl T, ht, card_compl Sᶜ]
    simpa using e
  have hh := hm _ hs
  have a := degree_count G h S
  have b := degree_count G h T
  have c := degree_count G h Sᶜ
  have d := degree_count G h Tᶜ
  rw [cut_symm] at c d
  omega

lemma dense_exists {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ Densest G S := by
  obtain ⟨X,_,hX⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := k) (by simpa)
  obtain ⟨S,hS,hmax⟩ := exists_max_image (univ.filter (fun A : Finset V => A.card = k))
    (twice G) ⟨X, mem_filter.mpr ⟨mem_univ _, hX⟩⟩
  have he := (mem_filter.mp hS).2
  exact ⟨S, he, fun T ht => hmax _ (mem_filter.mpr ⟨mem_univ _, ht.trans he⟩)⟩

lemma bisection (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = (Fintype.card V + 1) / 2 ∧ Densest G S ∧
      Core G S ∧ Weak G Sᶜ := by
  obtain ⟨A,ha,hm⟩ := dense_exists G ((Fintype.card V + 1) / 2) (by omega)
  have aux : ∀ S : Finset V, Core G S → Weak G Sᶜ :=
    fun S hs hw => hn (disjoint_cores G h ⟨S, Subset.rfl, hs⟩ hw)
  by_cases hc : Core G A
  · exact ⟨A,ha,hm,hc,aux A hc⟩
  have hne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,bad⟩ : ∃ x ∈ A, inside G A x < 4 := by
    by_contra! e
    exact hc ⟨hne,e⟩
  have hb : Aᶜ.card = Fintype.card V - A.card := card_compl A
  have cb : Core G Aᶜ := by
    refine ⟨card_pos.mp (by omega), fun y hy => ?_⟩
    have e := swap_bound G h hm hx hy
    split at e <;> omega
  have eq : Aᶜ.card = A.card := by
    by_contra ne
    have h' : (A.erase x).card = Aᶜ.card := by rw [card_erase_of_mem hx]; omega
    have e := densest_compl G h hm _ h'
    have a := degree_count G h (A.erase x)
    have b := degree_count G h Aᶜ
    have d := cut_drop G h hx bad
    rw [cut_symm] at b
    omega
  exact ⟨Aᶜ,eq.trans ha,densest_compl G h hm,cb,aux Aᶜ cb⟩

lemma extend_small (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part) {T : Finset V}
    (ht : 5 ≤ T.card) (hle : T.card ≤ Tᶜ.card) (hgap : Tᶜ.card ≤ T.card + 5) :
    ∃ x ∈ Tᶜ, 3 ≤ inside G T x := by
  by_contra! bad
  have e : cut G Tᶜ ≤ Tᶜ.card • (2:ℕ) := by
    unfold cut
    rw [compl_compl]
    exact sum_le_card_nsmul _ _ _ fun x hx => by have := bad x hx; omega
  rw [cut_symm, smul_eq_mul] at e
  have := small_set_cap G h hn T ht hle
  have := degree_count G h T
  omega

lemma densest_step (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hm : Densest G S) (hs : 6 ≤ S.card)
    (hle : S.card ≤ Sᶜ.card) (hgap : Sᶜ.card ≤ S.card + 3) :
    ∀ T : Finset V, T.card + 1 = S.card → twice G T + 6 ≤ twice G S := by
  intro T ht
  have eq := card_compl T
  have eq' := card_compl S
  obtain ⟨x,hx,hd⟩ := extend_small G h hn (T := T) (by omega) (by omega) (by omega)
  have ha := mem_compl.mp hx
  have e := hm (insert x T) (by rw [card_insert_of_notMem ha, ht])
  rw [twice_insert G ha] at e
  omega

lemma layer_bound (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hm : Densest G S) (hs : 6 ≤ Sᶜ.card)
    (hle : Sᶜ.card ≤ S.card) (hgap : S.card ≤ Sᶜ.card + 3) :
    ∀ T : Finset V, T.card = S.card + 1 → twice G T ≤ twice G S + 10 := by
  intro T ht
  have h₁ := degree_count G h T
  have h₂ := degree_count G h Tᶜ
  have h₃ := degree_count G h S
  have h₄ := degree_count G h Sᶜ
  rw [cut_symm] at h₂ h₄
  have hd : Tᶜ.card + 1 = Sᶜ.card := by
    rw [card_compl] at hs
    rw [card_compl, card_compl]
    omega
  have a : Sᶜ.card ≤ Sᶜᶜ.card := by simpa using hle
  have b : Sᶜᶜ.card ≤ Sᶜ.card + 3 := by simpa using hgap
  have := densest_step G h hn (densest_compl G h hm) hs a b _ hd
  omega

lemma strong_weak (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hs : Core G S) : Weak G Sᶜ :=
  fun e => hn (disjoint_cores G h ⟨S,Subset.rfl,hs⟩ e)

lemma layer_next (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {S : Finset V} (hm : Densest G S) (hc : Core G S)
    (hs : 6 ≤ Sᶜ.card) (hle : Sᶜ.card ≤ S.card) (hgap : S.card ≤ Sᶜ.card + 3) :
    ∃ y ∈ Sᶜ, Densest G (insert y S) ∧ Core G (insert y S) ∧
      twice G (insert y S) = twice G S + 10 ∧
      ∀ x ∈ insert y S, 5 ≤ inside G (insert y S) x := by
  obtain ⟨y,hy,h₀⟩ := weak_point G (strong_weak G h hn hc) (card_pos.mp (by omega))
  have he := mem_compl.mp hy
  have h₁ := inside_add G h y S
  have hc' := card_insert_of_notMem he
  have hl := layer_bound G h hn hm hs hle hgap _ hc'
  have hi := twice_insert G he
  have ht : twice G (insert y S) = twice G S + 10 := by omega
  have hd : Densest G (insert y S) := by
    intro T hT
    rw [ht]
    exact layer_bound G h hn hm hs hle hgap _ (hT.trans hc')
  have hm' : ∀ x ∈ insert y S, 5 ≤ inside G (insert y S) x := by
    intro x hx
    have er := twice_insert G (notMem_erase x (insert y S))
    rw [insert_erase hx] at er
    have h' := hm ((insert y S).erase x) (by rw [card_erase_of_mem hx, hc']; omega)
    have he' := inside_mono G (erase_subset x (insert y S)) x
    omega
  exact ⟨y,hy,hd,⟨⟨y,mem_insert_self _ _⟩,fun x hx => (by decide : 4 ≤ 5).trans (hm' x hx)⟩,ht,hm'⟩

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

lemma independent_roots {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A J : Finset V} (hm : Densest G A)

    (hj : J.card = A.card + 2) (he : twice G J = twice G A + 20)
    {x y : V} (hx : x ∈ J) (hy : y ∈ J)
    (hl : inside G J x = 5) (hr : inside G J y = 5) : ¬ G.Adj x y := by
  intro hxy
  have hy' : y ∈ J.erase x := mem_erase.mpr ⟨hxy.ne.symm, hy⟩
  have c : ((J.erase x).erase y).card = A.card := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have cap := hm _ c
  have e₁ := twice_insert G (notMem_erase x J)
  rw [insert_erase hx] at e₁
  have e₂ := twice_insert G (notMem_erase y (J.erase x))
  rw [insert_erase hy'] at e₂
  have d₁ := inside_erase G hx x
  have d₂ := inside_erase G hy' y
  have d₃ := inside_erase G hx y
  simp only [G.loopless.irrefl, hxy, ↓reduceIte] at d₁ d₂ d₃
  omega

/-- Necessary first and second layer conditions in a counterexample. -/
structure Layers (A U J : Finset V) : Prop where
  order : A.card = (Fintype.card V + 1) / 2
  first : U.card = A.card + 1
  second : J.card = A.card + 2
  step₁ : A ⊆ U
  step₂ : U ⊆ J
  max₀ : Densest G A
  max₁ : Densest G U
  max₂ : Densest G J
  core : Core G A
  weak : Weak G Aᶜ
  edges₁ : twice G U = twice G A + 10
  edges₂ : twice G J = twice G A + 20
  deg₁ : ∀ x ∈ U, 5 ≤ inside G U x
  deg₂ : ∀ x ∈ J, 5 ≤ inside G J x
  triangle : ∀ x ∈ U, ∀ y ∈ U, inside G U x = 5 → inside G U y = 5 → G.Adj x y →
    ∃ z ∈ U, inside G U z = 5 ∧ G.Adj x z ∧ G.Adj y z
  independent : ∀ x ∈ J, ∀ y ∈ J, inside G J x = 5 → inside G J y = 5 → ¬ G.Adj x y

lemma layers_of_no_internal (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) : ∃ A U J, Layers G A U J := by
  obtain ⟨A,ha,hm,hc,hw⟩ := bisection G h hn n
  have a := card_compl A
  obtain ⟨x,hx,hu,cu,eu,du⟩ := layer_next G h hn hm hc (by omega) (by omega) (by omega)
  have ux := card_insert_of_notMem (mem_compl.mp hx)
  have b := card_compl (insert x A)
  obtain ⟨y,hy,hj,_,ej,dj⟩ := layer_next G h hn hu cu (by omega) (by omega) (by omega)
  have jy := card_insert_of_notMem (mem_compl.mp hy)
  have cj : (insert y (insert x A)).card = A.card + 2 := by omega
  have e : twice G (insert y (insert x A)) = twice G A + 20 := by omega
  refine ⟨A,insert x A,insert y (insert x A),ha,ux,cj,subset_insert _ _,subset_insert _ _,
      hm,hu,hj,hc,hw,eu,e,du,dj,?_,?_⟩
  · intro u h₁ v h₂
    exact low_triangle G h hn hm (by omega) (by omega) ux eu du h₁ h₂
  · intro u h₁ v h₂
    exact independent_roots G hm cj e h₁ h₂

lemma tight_third (h : Eight G)
    (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    {A J : Finset V} (hc : Core G J)
    (ht : twice G Aᶜ + 12 = 6 * Aᶜ.card)
    (hb : 8 ≤ Aᶜ.card) (ha : Aᶜ.card ≤ A.card)
    (hj : J.card = A.card + 2)
    (he : twice G J = twice G A + 20) :
    ∃ y ∈ Jᶜ, twice G (insert y J) = twice G J + 10 ∧ Densest G (insert y J) := by
  have b := card_compl A
  have c := card_compl J
  have upper : ∀ H : Finset V, H.card = A.card + 3 → twice G H ≤ twice G J + 10 := by
    intro H size
    have d := card_compl H
    have a₁ := degree_count G h H
    have a₂ := degree_count G h Hᶜ
    have b₁ := degree_count G h A
    have b₂ := degree_count G h Aᶜ
    rw [cut_symm] at a₂ b₂
    have e := small_set_cap G h hn Hᶜ (by omega) (by rw [compl_compl]; omega)
    omega
  obtain ⟨y,hy,deg⟩ := weak_point G (strong_weak G h hn hc) (card_pos.mp (by omega))
  have ne := mem_compl.mp hy
  have d := inside_add G h y J
  have e := twice_insert G ne
  have hc' := card_insert_of_notMem ne
  have le := upper (insert y J) (by omega)
  have eq : twice G (insert y J) = twice G J + 10 := by omega
  refine ⟨y,hy,eq,?_⟩
  intro T hT
  rw [eq]
  exact upper _ (by omega)

lemma min_five_count {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (h : ∀ x ∈ S, 5 ≤ inside G S x) :
    6*S.card ≤ twice G S + (S.filter fun x => inside G S x = 5).card := by
  have b : ∀ x ∈ S, 6 ≤ inside G S x + if inside G S x = 5 then 1 else 0 := by
    intro x hx
    have := h x hx
    split <;> omega
  have d := sum_le_sum b
  rw [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_comm] at d
  exact d

lemma complete_links {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (adj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∀ x ∈ X, inside G Y x = Y.card := by
  intro x hx
  have a : Y.filter (fun y => G.Adj x y) = Y := by ext y; simp; exact fun hy => adj x hx y hy
  rw [inside, sum_boole, Nat.cast_id,a]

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

lemma independent_count {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S R : Finset V} (hr : R ⊆ S)
    (deg : ∀ x ∈ R, inside G S x = 5)
    (ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y) : 10*R.card ≤ twice G S := by
  have c : ∑ x ∈ R, inside G S x = R.card * 5 := by
    rw [sum_congr rfl deg,sum_const,smul_eq_mul]
  have d : ∑ x ∈ R, inside G (S \ R) x = R.card * 5 := by
    rw [← c]
    apply sum_congr rfl
    intro x hx
    have z : inside G R x = 0 := by
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact ind x hx y hy xy
    rw [inside_split G hr x,z,add_zero]
  rw [cross_sum] at d
  have e : ∑ x ∈ S \ R, inside G R x ≤ ∑ x ∈ S \ R, inside G S x :=
    sum_le_sum fun x _ => inside_mono G hr x
  have b := sum_sdiff (f := inside G S) hr
  unfold twice
  omega

def roots (S : Finset V) : Finset V := S.filter fun x => inside G S x = 5

lemma six_roots {A U J : Finset V} (l : Layers G A U J)
    (size : J.card ≤ 12) (cap : twice G J + 6 ≤ 6*J.card) :
    (roots G J).card = 6 ∧
    ∀ x ∈ J, x ∉ roots G J → inside G J x = 6 := by
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have deg : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
    fun x hx y hy => l.independent _ (sub hx) _ (sub hy) (deg _ hx) (deg _ hy)
  have k := independent_count G sub deg ind
  have k' : 6*J.card ≤ twice G J + R.card := min_five_count G l.deg₂
  have eq : R.card = 6 := by omega
  refine ⟨eq,?_⟩
  intro x hx nx
  have lo : ∀ y ∈ J \ R, 6 ≤ inside G J y := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    have c := l.deg₂ y a
    have d : inside G J y ≠ 5 := fun e => b (mem_filter.mpr ⟨a,e⟩)
    omega
  have xs : x ∈ J \ R := mem_sdiff.mpr ⟨hx,nx⟩
  have low := lo x xs
  have c : ∑ y ∈ R, inside G J y = R.card * 5 := by
    rw [sum_congr rfl deg,sum_const,smul_eq_mul]
  have d := sum_sdiff (f := inside G J) sub
  have e := sum_erase_add (J \ R) (inside G J) xs
  have f : ∑ _y ∈ (J \ R).erase x, 6 ≤ ∑ y ∈ (J \ R).erase x, inside G J y :=
    sum_le_sum fun y hy => lo y (mem_erase.mp hy).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem xs,card_sdiff_of_subset sub] at f
  unfold twice at cap
  have := card_le_card sub
  omega

def links (S : Finset V) (x : V) : Finset V := S.filter (fun y => G.Adj x y)

lemma pair_witness (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    {r z x : V} (hr : r ∈ roots G J) (hz : z ∈ roots G J) (zn : z ≠ r)
    (xj : x ∈ J) (dx : inside G J x = 6) (rx : G.Adj r x) (xz : G.Adj x z) :
    ∃ y ∈ J, inside G J y = 6 ∧ G.Adj r y ∧ G.Adj z y ∧ G.Adj x y := by
  obtain ⟨rj,dr⟩ := mem_filter.mp hr
  obtain ⟨zj,dz⟩ := mem_filter.mp hz
  have ze : z ∈ J.erase r := mem_erase.mpr ⟨zn,zj⟩
  have xe : x ∈ J.erase r := mem_erase.mpr ⟨rx.ne.symm,xj⟩
  have xd := inside_erase G rj x
  have zd := inside_erase G rj z
  rw [if_pos rx] at xd
  rw [if_neg (l.independent r rj z zj dr dz)] at zd
  have dd : ∀ w ∈ J.erase r, 5 ≤ inside G (J.erase r) w := by
    intro w hw
    have wj := (mem_erase.mp hw).2
    have wd := inside_erase G rj w
    split at wd
    · rename_i rw'
      have c : inside G J w ≠ 5 := fun a => l.independent _ rj _ wj dr a rw'
      have := l.deg₂ w wj
      omega
    · have := l.deg₂ w wj
      omega
  have ord := l.order
  have size := l.second
  have cnt := l.edges₂
  have e := twice_insert G (notMem_erase r J)
  rw [insert_erase rj] at e
  have rd := inside_erase G rj r
  simp at rd
  obtain ⟨y,hy,dy,xy,zy⟩ := low_triangle G h hn l.max₀ (by omega)
    (by rw [card_compl];omega) (by rw [card_erase_of_mem rj];omega)
    (by omega) dd xe ze (by omega) (by omega) xz
  have yj := (mem_erase.mp hy).2
  have ey : inside G J y ≠ 5 := fun a => l.independent _ zj _ yj dz a zy
  have yd := inside_erase G rj y
  split at yd
  · exact ⟨_,yj,by omega,by assumption,zy,xy⟩
  · omega

lemma root_link (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (six : ∀ x ∈ J, x ∉ roots G J → inside G J x = 6)
    {r : V} (hr : r ∈ roots G J)
    {x : V} (hx : x ∈ links G J r) (deg : 2 ≤ inside G (roots G J) x) :
    0 < inside G (links G J r) x := by
  obtain ⟨rj,dr⟩ := mem_filter.mp hr
  obtain ⟨xj,rx⟩ := mem_filter.mp hx
  have xn : x ∉ roots G J := fun a => l.independent _ rj _ xj dr (mem_filter.mp a).2 rx
  have dx := six _ xj xn
  have ed := inside_erase G hr x
  rw [if_pos rx] at ed
  obtain ⟨z,hz,xz⟩ := (inside_pos G).mp (show 0 < inside G ((roots G J).erase r) x by omega)
  obtain ⟨zn,zr⟩ := mem_erase.mp hz
  obtain ⟨y,yj,_,ry,_,xy⟩ := pair_witness G h hn n l hr zr zn xj dx rx xz
  exact (inside_pos G).mpr ⟨y,mem_filter.mpr ⟨yj,ry⟩,xy⟩

lemma small_second (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (size : J.card ≤ 12) : 6*J.card < twice G J + 6 := by
  by_contra! bad
  obtain ⟨rc,six⟩ := six_roots G l size bad
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have deg : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
    fun x hx y hy => l.independent _ (sub hx) _ (sub hy) (deg _ hx) (deg _ hy)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by rw [show R.card = 6 from rc]; decide)
  let N := links G J r
  have nc : N.card = 5 := by
    have d := deg _ hr
    rwa [inside,sum_boole,Nat.cast_id] at d
  have ns : N ⊆ J \ R := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun a => ind r hr x a (mem_filter.mp hx).2⟩
  have loc : ∀ x ∈ N, inside G R x + inside G N x ≤ 6 ∧
      (2 ≤ inside G R x → 0 < inside G N x) := by
    intro x hx
    obtain ⟨xj,xr⟩ := mem_sdiff.mp (ns hx)
    have a := six x xj xr
    have b := inside_split G sub x
    have c := inside_mono G ns x
    exact ⟨by omega,root_link G h hn n l six hr hx⟩
  have top : ∀ x ∈ N, inside G R x ≤ 5 := by
    intro x hx
    obtain ⟨a,b⟩ := loc x hx
    by_contra! z
    have := b (by omega)
    omega
  have bot : ∀ y ∈ R, 4 ≤ inside G N y := by
    intro y hy
    have a := deg y hy
    have b := inside_split G sub y
    have c := inside_split G ns y
    have d := inside_card G ((J \ R) \ N) y
    rw [card_sdiff_of_subset ns,card_sdiff_of_subset sub,nc,show R.card = 6 from rc] at d
    have z : inside G R y = 0 := by
      by_contra zz
      obtain ⟨u,hu,yu⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero zz)
      exact ind y hy u hu yu
    omega
  have nr : inside G N r = 5 := by
    rw [inside,sum_boole,Nat.cast_id]
    have eq : N.filter (fun y => G.Adj r y) = N := by
      ext y
      exact ⟨fun a => (mem_filter.mp a).1,fun a => mem_filter.mpr ⟨a,(mem_filter.mp a).2⟩⟩
    rw [eq,nc]
  have quota : 25 ≤ ∑ x ∈ N, inside G R x := by
    have b : ∑ _y ∈ R.erase r, 4 ≤ ∑ y ∈ R.erase r, inside G N y :=
      sum_le_sum fun y hy => bot _ (mem_erase.mp hy).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hr,show R.card = 6 from rc] at b
    have a := sum_erase_add R (inside G N) hr
    rw [cross_sum]
    omega
  have match1 : ∀ x ∈ N, inside G N x = 1 := by
    intro x hx
    have b : ∑ y ∈ N.erase x, inside G R y ≤ ∑ _y ∈ N.erase x, 5 :=
      sum_le_sum fun y hy => top _ (mem_erase.mp hy).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,nc] at b
    have a := sum_erase_add N (inside G R) hx
    obtain ⟨d,e⟩ := loc x hx
    have := e (by omega)
    omega
  have total : twice G N = 5 := by
    unfold twice
    rw [sum_congr rfl match1,sum_const,smul_eq_mul,nc]
  obtain ⟨k,hk⟩ := twice_even G N
  omega

section Arithmetic
end Arithmetic
lemma small_edges (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) (m : Fintype.card V ≤ 20)
    {A U J : Finset V} (l : Layers G A U J) :
    twice G A + 12 = 6*A.card ∨
    (Fintype.card V + 1 = 2*A.card ∧ twice G A + 10 = 6*A.card) := by
  have ord := l.order
  have size := l.second
  have lo := small_second G h hn n l (by omega)
  have eq := l.edges₂
  have hi := core_cap G h hn A ⟨_,Subset.rfl,l.core⟩ (by rw [card_compl];omega)
  obtain ⟨k,hk⟩ := twice_even G A
  omega

lemma no_seven (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {K : Finset V} (le : K.card ≤ 7) (c : Core G K) : False := by
  have top := core_cap G h hn K ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have b := sum_le_sum c.2
  rw [sum_const,smul_eq_mul] at b
  unfold twice at top
  omega

lemma sixteen_counts (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) {A U J : Finset V} (l : Layers G A U J) :
    J.card = 10 ∧ twice G J = 56 ∧ 4 ≤ (roots G J).card ∧ (roots G J).card ≤ 5 ∧
    ∃ x ∈ Jᶜ, inside G J x = 5 ∧ Densest G (insert x J) := by
  have ord := l.order
  have size := l.second
  have e := small_edges G h hn (by omega) (by omega) l
  have eq := l.edges₂
  have aa := degree_count G h A
  have ab := degree_count G h Aᶜ
  rw [cut_symm,card_compl] at ab
  have jt : Core G J := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro x hx
    exact le_trans (by decide : 4 ≤ 5) (l.deg₂ x hx)
  obtain ⟨x,hx,tx,mx⟩ := tight_third G h hn (A := A) jt (by rw [card_compl];omega)
    (by rw [card_compl];omega) (by rw [card_compl];omega) size eq
  rw [twice_insert G (mem_compl.mp hx)] at tx
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have deg : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
    fun x hx y hy => l.independent _ (sub hx) _ (sub hy) (deg _ hx) (deg _ hy)
  have k := independent_count G sub deg ind
  have k' : 6*J.card ≤ twice G J + R.card := min_five_count G l.deg₂
  change J.card = 10 ∧ twice G J = 56 ∧ 4 ≤ R.card ∧ R.card ≤ 5 ∧ _
  exact ⟨by omega,by omega,by omega,by omega,x,hx,by omega,mx⟩

lemma regular_lower {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {f : V → ℕ} {d : ℕ} (h : ∀ x ∈ S, d ≤ f x)
    (eq : ∑ x ∈ S, f x = S.card*d) : ∀ x ∈ S, f x = d := by
  intro x hx
  have b : ∑ _y ∈ S.erase x, d ≤ ∑ y ∈ S.erase x, f y :=
    sum_le_sum fun _ hy => h _ (mem_erase.mp hy).2
  have a := sum_erase_add S f hx
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at b
  have z := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have c : S.card*d = (S.card-1)*d+d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel z]
  have := h x hx
  omega

lemma almost_regular {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {f : V → ℕ} {d : ℕ} (h : ∀ x ∈ S, d ≤ f x)
    (eq : ∑ x ∈ S, f x = S.card*d+1) :
    ∃ x ∈ S, f x = d+1 ∧ ∀ y ∈ S.erase x, f y = d := by
  have a : ∃ x ∈ S, f x ≠ d := by
    by_contra! bad
    rw [sum_congr rfl bad,sum_const,smul_eq_mul] at eq
    omega
  obtain ⟨x,hx,ne⟩ := a
  have l : ∀ y ∈ S.erase x, d ≤ f y := fun _ hy => h _ (mem_erase.mp hy).2
  have b := sum_le_sum l
  rw [sum_const,smul_eq_mul] at b
  have a := sum_erase_add S f hx
  have z := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have c : S.card*d = (S.erase x).card*d+d := by
    rw [card_erase_of_mem hx,← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel z]
  have := h x hx
  exact ⟨_,hx,by omega,regular_lower G l (by omega)⟩

lemma roots_split {A U J : Finset V} (l : Layers G A U J)
    {R B : Finset V} (r : R = roots G J) (b : B = J \ R) :
    (∀ x ∈ R, inside G B x = 5) ∧
    (∀ y ∈ B, 6 ≤ inside G J y) ∧
    (∑ y ∈ B, inside G J y) + R.card * 5 = twice G J := by
  subst B R
  let R := roots G J
  have sub : R ⊆ J := filter_subset _ _
  have deg : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have e := inside_split G sub x
    have z : inside G R x = 0 := by
      by_contra bad
      obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact l.independent _ (sub hx) _ (sub hy) (deg _ hx) (deg _ hy) xy
    rw [z,add_zero] at e
    exact e.symm.trans (deg _ hx)
  · intro y hy
    obtain ⟨yJ,yr⟩ := mem_sdiff.mp hy
    have a := l.deg₂ y yJ
    have b : inside G J y ≠ 5 := fun h' => yr (mem_filter.mpr ⟨yJ,h'⟩)
    omega
  · have e := sum_sdiff (f := inside G J) sub
    rw [sum_congr rfl deg,sum_const,smul_eq_mul] at e
    exact e

lemma all_links {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V} (eq : inside G S x = S.card) :
    ∀ y ∈ S, G.Adj x y := by
  rw [inside,sum_boole,Nat.cast_id] at eq
  have e := eq_of_subset_of_card_le (filter_subset (fun y => G.Adj x y) S) eq.ge
  intro y hy
  rw [← e] at hy
  exact (mem_filter.mp hy).2

lemma two_in {W : Type} [DecidableEq W] {S : Finset W} (size : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, y ≠ x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx];omega)
  exact ⟨x,hx,y,(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩

lemma sixteen_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 16) {A U J : Finset V} (l : Layers G A U J) :
    (roots G J).card = 4 ∧ ∀ x ∈ J \ roots G J, inside G J x = 6 := by
  obtain ⟨jc,je,lo,up,_⟩ := sixteen_counts G h hn n l
  let R := roots G J
  let B := J \ R
  have sub : R ⊆ J := filter_subset _ _
  have bc : B.card = J.card-R.card := card_sdiff_of_subset sub
  obtain ⟨deg,lb,s⟩ := roots_split G l (R := R) (B := B) rfl rfl
  change 4 ≤ R.card at lo
  change R.card ≤ 5 at up
  by_cases c : R.card = 4
  · exact ⟨c,regular_lower G (S := B) lb (by omega)⟩
  have rc : R.card = 5 := by omega
  have full : ∀ r ∈ R, ∀ x ∈ B, G.Adj r x := by
    intro r hr
    apply all_links G
    rw [deg r hr]
    omega
  have bdeg : ∀ x ∈ B, inside G R x = 5 := by
    intro x hx
    rw [complete_links G (X := B) (Y := R) (fun u hu v hv => (full v hv u hu).symm) x hx,rc]
  obtain ⟨w,hw,dw,other⟩ := almost_regular G lb (by omega)
  have wd : inside G J w = inside G B w + inside G R w := inside_split G sub w
  have dwr := bdeg _ hw
  obtain ⟨x,hx,wx⟩ := (inside_pos G).mp (show 0 < inside G B w by omega)
  have dx := other _ (mem_erase.mpr ⟨wx.ne.symm,hx⟩)
  obtain ⟨r,hr,z,hz,ne⟩ := two_in (S := R) (by omega)
  obtain ⟨y,yj,dy,_,_,xy⟩ := pair_witness G h hn (by omega) l hr hz ne
    (mem_sdiff.mp hx).1 dx (full _ hr _ hx) (full _ hz _ hx).symm
  have yb : y ∈ B := mem_sdiff.mpr ⟨yj,fun a => by
    have d := (mem_filter.mp a).2
    omega⟩
  have yw : y ≠ w := by intro e; subst y; omega
  have pos := (inside_pos G).mpr (show ∃ z ∈ B.erase w, G.Adj x z from
    ⟨y,mem_erase.mpr ⟨yw,yb⟩,xy⟩)
  have a := inside_erase G hw x
  rw [if_pos wx] at a
  have b : inside G J x = inside G B x + inside G R x := inside_split G sub x
  have := bdeg x hx
  omega

lemma independence_after {A U J : Finset V} (l : Layers G A U J)
    {x r : V} (xj : x ∉ J) (dx : inside G J x = 5)
    (rr : r ∈ roots G J) (rx : ¬ G.Adj r x)
    {y z : V} (yj : y ∈ J) (zj : z ∈ J) (yr : y ≠ r) (zr : z ≠ r)
    (yx : ¬ G.Adj y x) (zx : ¬ G.Adj z x)
    (dy : inside G (J.erase r) y = 5) (dz : inside G (J.erase r) z = 5) :
    ¬ G.Adj y z := by
  obtain ⟨rj,dr⟩ := mem_filter.mp rr
  have xn : x ∉ J.erase r := fun e => xj (mem_erase.mp e).2
  have sz := l.second
  have cnt := l.edges₂
  have er := twice_insert G (notMem_erase r J)
  rw [insert_erase rj] at er
  have dd := inside_erase G rj r
  simp at dd
  have xd := inside_erase G rj x
  rw [if_neg rx] at xd
  have c : (insert x (J.erase r)).card = A.card + 2 := by
    rw [card_insert_of_notMem xn,card_erase_of_mem rj]; omega
  have e : twice G (insert x (J.erase r)) = twice G A + 20 := by
    rw [twice_insert G xn];omega
  apply independent_roots G l.max₀ c e (mem_insert_of_mem (mem_erase.mpr ⟨yr,yj⟩))
    (mem_insert_of_mem (mem_erase.mpr ⟨zr,zj⟩))
  · have a := inside_erase G (mem_insert_self x (J.erase r)) y
    rwa [erase_insert xn,if_neg (fun b => yx b.symm),zero_add,dy] at a
  · have a := inside_erase G (mem_insert_self x (J.erase r)) z
    rwa [erase_insert xn,if_neg (fun b => zx b.symm),zero_add,dz] at a

lemma lower_inside {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (sub : T ⊆ S) (x : V) :
    inside G S x + T.card ≤ inside G T x + S.card := by
  have a := inside_split G sub x
  have b := inside_card G (S \ T) x
  rw [card_sdiff_of_subset sub] at b
  have := card_le_card sub
  omega

lemma sixteen_x {A U J : Finset V} (l : Layers G A U J)
    {R B : Finset V} (r : R = roots G J) (b : B = J \ R)
    (rc : R.card = 4) (bc : B.card = 6)
    (rb : ∀ r ∈ R, inside G B r = 5)
    (bd : ∀ w ∈ B, inside G J w = 6)
    (br : ∀ w ∈ B, 3 ≤ inside G R w)
    (no3 : ∀ I ⊆ B, I.card = 3 → ∃ i ∈ I, ∃ j ∈ I, G.Adj i j)
    {x : V} (xj : x ∉ J) (dx : inside G J x = 5) :
    ∀ y ∈ R, G.Adj x y := by
  let T := R \ links G R x
  let I := B \ links G B x
  have sub : R ⊆ J := by rw [r]; exact filter_subset _ _
  have inB : ∀ y ∈ B, y ∈ J ∧ y ∉ R := by rw [b];exact fun _ hy => mem_sdiff.mp hy
  have tsub : T ⊆ R := fun _ ht => (mem_sdiff.mp ht).1
  have isub : I ⊆ B := fun _ hi => (mem_sdiff.mp hi).1
  have out : ∀ y ∈ T, ¬ G.Adj y x :=
    fun _ hy h' => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨tsub hy,h'.symm⟩)
  have un : ∀ y ∈ I, ¬ G.Adj y x :=
    fun _ hy h' => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨isub hy,h'.symm⟩)
  have sum : I.card + T.card = 5 := by
    have e := inside_split G sub x
    rw [← b] at e
    have vl : ∀ S, (S \ links G S x).card = S.card - inside G S x := by
      intro S
      rw [card_sdiff_of_subset (show links G S x ⊆ S from filter_subset _ _),
        inside,sum_boole,Nat.cast_id]
      rfl
    have a := vl R
    have d := vl B
    have i := inside_card G R x
    have j := inside_card G B x
    unfold I T
    omega
  have contact : ∀ w ∈ I, ∀ y ∈ T, G.Adj y w →
      w ≠ y ∧ inside G (J.erase y) w = 5 := by
    intro w hw y hy yw
    have a := inside_erase G (sub (tsub hy)) w
    rw [if_pos yw] at a
    have := bd w (isub hw)
    exact ⟨yw.ne.symm,by omega⟩
  have one : ∀ w ∈ I, inside G T w ≤ 1 := by
    intro w hw
    by_contra! bad
    rw [inside,sum_boole,Nat.cast_id] at bad
    obtain ⟨y,hy,z,hz,ne⟩ := two_in (S := T.filter fun a => G.Adj w a) bad
    obtain ⟨yt,wy⟩ := mem_filter.mp hy
    obtain ⟨zt,wz⟩ := mem_filter.mp hz
    obtain ⟨wr,dw⟩ := contact _ hw _ yt wy.symm
    have yr : y ∈ roots G J := by rw [← r];exact tsub yt
    have zr : z ∈ roots G J := by rw [← r];exact tsub zt
    obtain ⟨yj,dy⟩ := mem_filter.mp yr
    obtain ⟨zj,dz⟩ := mem_filter.mp zr
    have d := inside_erase G yj z
    rw [if_neg (l.independent _ yj _ zj dy dz)] at d
    exact independence_after G l xj dx yr (out _ yt) (inB _ (isub hw)).1 zj wr ne
      (un _ hw) (out _ zt) dw (by omega) wz
  have tc : T.card ≤ 2 := by
    have := card_le_card tsub
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < I.card by omega)
    have a := lower_inside G tsub w
    have c := br w (isub hw)
    have d := one w hw
    omega
  have small : T.card ≤ 1 := by
    by_contra! bad
    have a : ∀ y ∈ T, 2 ≤ inside G I y := by
      intro y hy
      have c := lower_inside G isub y
      have d := rb y (tsub hy)
      omega
    have d := sum_le_sum a
    have e := sum_le_sum one
    rw [sum_const,smul_eq_mul,cross_sum] at d
    rw [sum_const,smul_eq_mul] at e
    omega
  intro y hy
  by_contra bad
  have yt : y ∈ T := mem_sdiff.mpr ⟨hy,fun a => bad (mem_filter.mp a).2⟩
  have yr : y ∈ roots G J := by rw [← r]; exact hy
  have a := lower_inside G isub y
  have d := rb y hy
  have c : 3 ≤ inside G I y := by omega
  rw [inside,sum_boole,Nat.cast_id] at c
  obtain ⟨K,ks,kc⟩ := exists_subset_card_eq c
  have subk : K ⊆ I := fun _ hk => (mem_filter.mp (ks hk)).1
  obtain ⟨u,hu,v,hv,uv⟩ := no3 K (Subset.trans subk isub) kc
  obtain ⟨ur,du⟩ := contact _ (subk hu) _ yt (mem_filter.mp (ks hu)).2
  obtain ⟨vr,dv⟩ := contact _ (subk hv) _ yt (mem_filter.mp (ks hv)).2
  exact independence_after G l xj dx yr (out _ yt)
    (inB _ (isub (subk hu))).1 (inB _ (isub (subk hv))).1 ur vr
    (un _ (subk hu)) (un _ (subk hv)) du dv uv

lemma sixteen_geometry {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {R B : Finset V} (cr : R.card = 4) (cb : B.card = 6)
    (rb : ∀ r ∈ R, inside G B r = 5)
    (br : ∀ w ∈ B, inside G B w + inside G R w = 6)
    (wit : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ w ∈ B, G.Adj r w → G.Adj s w →
      ∃ z ∈ B, G.Adj r z ∧ G.Adj s z ∧ G.Adj w z) :
    ∃ Z ⊆ B, Z.card = 2 ∧ (∀ z ∈ Z, inside G R z = 4 ∧ inside G Z z = 1) ∧
      (∀ w ∈ B \ Z, inside G R w = 3) ∧
      (∀ I ⊆ B, I.card = 3 → ∃ i ∈ I, ∃ j ∈ I, G.Adj i j) := by
  let Z := B.filter (fun w => inside G R w = 4)
  let C := B \ Z
  have zb : Z ⊆ B := filter_subset _ _
  have sub : C ⊆ B := sdiff_subset
  have parts : C.card + Z.card = 6 := by
    have h := card_le_card zb
    have e : C.card = B.card - Z.card := card_sdiff_of_subset zb
    omega
  have zr : ∀ z ∈ Z, inside G R z = 4 := fun _ hz => (mem_filter.mp hz).2
  have zb2 : ∀ z ∈ Z, inside G B z = 2 := by
    intro z hz
    have := br z (zb hz)
    have := zr z hz
    omega
  have miss : ∀ c ∈ C, inside G R c ≤ 3 := by
    intro c hc
    have h : inside G R c ≠ 4 := fun e => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨sub hc,e⟩)
    have := inside_card G R c
    omega
  have lacks : ∀ c ∈ C, ∃ r ∈ R, ¬ G.Adj r c := by
    intro c hc
    by_contra! bad
    have h : R.filter (G.Adj c) = R := by
      ext r
      simp only [mem_filter,and_iff_left_iff_imp]
      exact fun hr => (bad r hr).symm
    have h' := miss c hc
    rw [inside,sum_boole,Nat.cast_id,h,cr] at h'
    omega
  have zz : ∀ z ∈ Z, 1 ≤ inside G Z z := by
    intro z hz
    by_contra! bad
    have ec : inside G C z = 2 := by
      have e := inside_split G zb z
      have d := zb2 z hz
      change inside G (B \ Z) z = 2
      omega
    rw [inside,sum_boole,Nat.cast_id] at ec
    obtain ⟨a,b,ne,ab⟩ := card_eq_two.mp ec
    have ac : a ∈ C := (mem_filter.mp (show a ∈ C.filter (G.Adj z) by simp [ab])).1
    have bc : b ∈ C := (mem_filter.mp (show b ∈ C.filter (G.Adj z) by simp [ab])).1
    obtain ⟨r,hr,ra⟩ := lacks a ac
    obtain ⟨s,hs,sb⟩ := lacks b bc
    have rs : r ≠ s := by
      intro e
      subst s
      have d := rb r hr
      rw [inside,sum_boole,Nat.cast_id] at d
      have bound : (B \ B.filter (G.Adj r)).card ≤ 1 := by
        rw [card_sdiff_of_subset (filter_subset _ _),cb,d]
      apply ne
      exact card_le_one.mp bound a (mem_sdiff.mpr ⟨sub ac,fun k => ra (mem_filter.mp k).2⟩)
        b (mem_sdiff.mpr ⟨sub bc,fun k => sb (mem_filter.mp k).2⟩)
    have allR := all_links G ((zr z hz).trans cr.symm)
    obtain ⟨w,wb,rw',sw,zw⟩ := wit r hr s hs rs z (zb hz) (allR r hr).symm (allR s hs).symm
    have wn : w ∉ Z := fun h => (Nat.not_lt_of_le ((inside_pos G).mpr ⟨w,h,zw⟩)) bad
    have wc : w ∈ C := mem_sdiff.mpr ⟨wb,wn⟩
    have hw : w ∈ C.filter (G.Adj z) := mem_filter.mpr ⟨wc,zw⟩
    rw [ab,mem_insert,mem_singleton] at hw
    rcases hw with h|h
    · exact ra (h ▸ rw')
    · exact sb (h ▸ sw)
  have total : ∑ w ∈ B, inside G R w = 20 := by
    rw [cross_sum,sum_congr rfl rb,sum_const,smul_eq_mul,cr]
  have sumC : (∑ w ∈ C, inside G R w) + 4*Z.card = 20 := by
    have e := sum_sdiff (f := inside G R) zb
    rw [sum_congr rfl zr,sum_const,smul_eq_mul,total] at e
    unfold C
    omega
  have lo := sum_le_sum miss
  rw [sum_const,smul_eq_mul] at lo
  have vs : ∀ z ∈ Z, inside G C z ≤ 1 := by
    intro z hz
    have d := zb2 z hz
    have l := zz z hz
    have t := inside_split G zb z
    unfold C
    omega
  have hi := sum_le_sum vs
  rw [cross_sum,sum_const,smul_eq_mul] at hi
  have sums : ∑ w ∈ C, (inside G B w + inside G R w) = C.card * 6 := by
    rw [sum_congr rfl (show ∀ w ∈ C, inside G B w + inside G R w = 6 from
      fun w hw => br w (sub hw)),sum_const,smul_eq_mul]
  have splitB : ∑ w ∈ C, inside G B w = twice G C + ∑ w ∈ C, inside G Z w := by
    unfold twice
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => inside_split G zb x
  rw [sum_add_distrib,splitB] at sums
  have cap := twice_cap G C
  have cz : C.card = 4 ∧ Z.card = 2 := by
    have d : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 ∨ C.card = 4 := by omega
    rcases d with h|h|h|h|h <;> rw [h] at cap <;> omega
  have rc3 : ∀ c ∈ C, inside G R c = 3 := by
    intro c hc
    by_contra h
    have t := sum_lt_sum miss ⟨c,hc,by have := miss c hc; omega⟩
    rw [sum_const,smul_eq_mul] at t
    omega
  refine ⟨Z,zb,cz.2,?_,rc3,?_⟩
  · intro z hz
    refine ⟨zr z hz,?_⟩
    have e := inside_erase G hz z
    simp at e
    have b := inside_card G (Z.erase z) z
    rw [card_erase_of_mem hz] at b
    have := zz z hz
    omega
  intro I ib ci
  by_contra! ind
  have ns : ¬ Z ⊆ I := by
    intro sub'
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by omega)
    obtain ⟨y,hy,zy⟩ := (inside_pos G).mp (zz z hz)
    exact ind z (sub' hz) y (sub' hy) zy
  obtain ⟨z,hz,zi⟩ := not_subset.mp ns
  have many : 2 ≤ (I \ (Z.erase z)).card := by
    have h := le_card_sdiff (Z.erase z) I
    rw [card_erase_of_mem hz] at h
    omega
  have incl : I \ (Z.erase z) ⊆ C.filter (G.Adj z) := by
    intro c hc
    obtain ⟨hi,ne⟩ := mem_sdiff.mp hc
    have cc : c ∈ C := mem_sdiff.mpr ⟨ib hi,fun x => ne
      (mem_erase.mpr ⟨fun e => zi (e ▸ hi),x⟩)⟩
    have b := br c (ib hi)
    have d := rc3 c cc
    have e : inside G I c = 0 := by
      by_contra! h
      obtain ⟨j,hj,cj⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero h)
      exact ind c hi j hj cj
    have sp := inside_split G ib c
    have eq : inside G (B \ I) c = (B \ I).card := by rw [card_sdiff_of_subset ib]; omega
    exact mem_filter.mpr ⟨cc,(all_links G eq z (mem_sdiff.mpr ⟨zb hz,zi⟩)).symm⟩
  have h := vs z hz
  rw [inside,sum_boole,Nat.cast_id] at h
  exact absurd (le_trans many (le_trans (card_le_card incl) h)) (by decide)

lemma sixteen_finish (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {R B Z : Finset V} {x : V}
    (cr : R.card = 4) (br : ∀ w ∈ B, inside G B w + inside G R w = 6)
    (zb : Z ⊆ B) (cz : Z.card = 2)
    (zz : ∀ z ∈ Z, inside G R z = 4 ∧ inside G Z z = 1)
    (rc : ∀ w ∈ B \ Z, inside G R w = 3)
    (xb : x ∉ B) (xr : ∀ r ∈ R, G.Adj x r) (xl : 1 ≤ inside G B x) : False := by
  obtain ⟨m,mb,xm⟩ := (inside_pos G).mp xl
  have aux : ∃ c ∈ B \ Z, (m = c ∨ m ∈ Z) ∧ (G.Adj c x ∨ ∃ z ∈ Z, G.Adj c z) := by
    by_cases mz : m ∈ Z
    · obtain ⟨a,b⟩ := zz m mz
      have d := br m mb
      have t := inside_split G zb m
      obtain ⟨c,hc,mc⟩ := (inside_pos G).mp (show 0 < inside G (B \ Z) m by omega)
      exact ⟨c,hc,.inr mz,.inr ⟨m,mz,mc.symm⟩⟩
    · exact ⟨m,mem_sdiff.mpr ⟨mb,mz⟩,.inl rfl,.inl xm.symm⟩
  obtain ⟨c,hc,hm,cn⟩ := aux
  obtain ⟨cb,cnz⟩ := mem_sdiff.mp hc
  let P := insert x (insert c Z)
  let T := R.filter (G.Adj c)
  have ct : T.card = 3 := by
    have d := rc c hc
    rw [inside,sum_boole,Nat.cast_id] at d
    exact d
  have xp : x ∈ P := mem_insert_self _ _
  have cp : c ∈ P := mem_insert_of_mem (mem_insert_self _ _)
  have zp : Z ⊆ P := fun _ u => mem_insert_of_mem (mem_insert_of_mem u)
  have mp : m ∈ P := hm.elim (fun e => e.symm ▸ cp) (fun u => zp u)
  have ps : P.card = 4 := by
    have ex : x ∉ insert c Z := fun u => xb ((mem_insert.mp u).elim
      (fun e => e.symm ▸ cb) (fun u => zb u))
    rw [show P = insert x (insert c Z) from rfl,card_insert_of_notMem ex,
      card_insert_of_notMem cnz,cz]
  have pn : ∀ p ∈ P, 0 < inside G P p := by
    intro p hp
    rcases mem_insert.mp hp with e | h'
    · exact (inside_pos G).mpr ⟨m,mp,e.symm ▸ xm⟩
    rcases mem_insert.mp h' with e | hz
    · subst p
      rcases cn with a | ⟨z,hz,b⟩
      · exact (inside_pos G).mpr ⟨x,xp,a⟩
      · exact (inside_pos G).mpr ⟨z,zp hz,b⟩
    · have a := inside_mono G zp p
      have b := (zz p hz).2
      omega
  have adj : ∀ p ∈ P, ∀ r ∈ T, G.Adj p r := by
    intro p hp r hr
    obtain ⟨rr,u⟩ := mem_filter.mp hr
    rcases mem_insert.mp hp with e | h'
    · exact e.symm ▸ xr r rr
    rcases mem_insert.mp h' with e | hz
    · exact e.symm ▸ u
    · exact all_links G ((zz p hz).1.trans cr.symm) r rr
  have rev : ∀ r ∈ T, ∀ p ∈ P, G.Adj r p := fun r hr p hp => (adj p hp r hr).symm
  have dis : Disjoint P T := disjoint_left.mpr fun p hp ht => (adj p hp p ht).ne rfl
  have card : (P ∪ T).card = 7 := by rw [card_union_of_disjoint dis,ps,ct]
  apply no_seven G h hn n card.le
  refine ⟨card_pos.mp (by omega),?_⟩
  intro v hv
  rcases mem_union.mp hv with vp|vt
  · have e : inside G (P ∪ T) v = inside G P v + inside G T v := by
      unfold inside
      rw [sum_union dis]
    have a := pn v vp
    rw [e,complete_links G adj v vp,ct]
    omega
  · have b := inside_mono G (show P ⊆ P ∪ T from fun _ u => mem_union.mpr (.inl u)) v
    rw [complete_links G rev v vt,ps] at b
    exact b

lemma internal_sixteen (h : Eight G) (n : Fintype.card V = 16) :
    ∃ part : V → Bool, IsInternal G part := by
  by_contra hn
  obtain ⟨A,U,J,l⟩ := layers_of_no_internal G h hn (by omega)
  obtain ⟨jc,_,_,_,x,hx,dx,_⟩ := sixteen_counts G h hn n l
  let R := roots G J
  let B := J \ R
  have sub : R ⊆ J := filter_subset _ _
  obtain ⟨cr,bd⟩ := sixteen_four G h hn n l
  change R.card = 4 at cr
  change ∀ w ∈ B, inside G J w = 6 at bd
  obtain ⟨rb,_,_⟩ := roots_split G l (R := R) (B := B) rfl rfl
  have cb : B.card = 6 := by
    unfold B
    rw [card_sdiff_of_subset sub,cr,jc]
  have br : ∀ w ∈ B, inside G B w + inside G R w = 6 := by
    intro w hw
    exact (inside_split G sub w).symm.trans (bd _ hw)
  have wit : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ w ∈ B, G.Adj r w → G.Adj s w →
      ∃ z ∈ B, G.Adj r z ∧ G.Adj s z ∧ G.Adj w z := by
    intro r hr s hs ne w hw rw' sw
    obtain ⟨z,zj,dz,rz,sz,wz⟩ := pair_witness G h hn (by omega) l hr hs ne.symm
      (mem_sdiff.mp hw).1 (bd _ hw) rw' sw.symm
    have zb : z ∈ B := mem_sdiff.mpr ⟨zj,fun zr => by
      have a := (mem_filter.mp zr).2
      omega⟩
    exact ⟨z,zb,rz,sz,wz⟩
  obtain ⟨Z,zb,cz,zz,rc,no3⟩ := sixteen_geometry G cr cb rb br wit
  have lb : ∀ w ∈ B, 3 ≤ inside G R w := by
    intro w hw
    by_cases wz : w ∈ Z
    · rw [(zz w wz).1];decide
    · rw [rc _ (mem_sdiff.mpr ⟨hw,wz⟩)]
  have xj := mem_compl.mp hx
  have xr := sixteen_x G l rfl rfl cr cb rb bd lb no3 xj dx
  have xl : 1 ≤ inside G B x := by
    have a : inside G J x = inside G B x + inside G R x := inside_split G sub x
    have := inside_card G R x
    omega
  exact sixteen_finish G h hn (by omega) cr br zb cz zz rc
    (fun xb => xj (mem_sdiff.mp xb).1) xr xl

theorem degree_eight_order_sixteen (W : Type) [Finite W] (K : SimpleGraph W)
    (n : Nat.card W = 16)
    (h : ∀ x, Nat.card {y : W // K.Adj x y} = 8) :
    ∃ part : W → Bool, IsInternal K part := by
  let _ := Fintype.ofFinite W
  exact internal_sixteen K (eight_of_card K h)
    (by simpa only [Nat.card_eq_fintype_card] using n)

lemma card_two_unique {W : Type} [DecidableEq W] {S : Finset W} (hc : S.card ≤ 2)
    {a b c : W} (ha : a ∈ S) (hb : b ∈ S) (hba : b ≠ a) (hc' : c ∈ S) (hca : c ≠ a) :
    b = c := by
  by_contra ne
  have be : b ∈ S.erase a := mem_erase.mpr ⟨hba,hb⟩
  have ce : c ∈ (S.erase a).erase b := mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr ⟨hca,hc'⟩⟩
  have lc := card_pos.mpr (show ((S.erase a).erase b).Nonempty from ⟨_,ce⟩)
  rw [card_erase_of_mem be,card_erase_of_mem ha] at lc
  omega

lemma two_cover {R L : Finset V} (cr : 2 ≤ R.card) (cl : L.card ≤ 2)
    (pair : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∃ z ∈ L, G.Adj r z ∧ G.Adj s z) :
    ∃ z ∈ L, ∀ r ∈ R, G.Adj r z := by
  obtain ⟨x,hx,y,hy,yx⟩ := two_in cr
  obtain ⟨a,ha,_⟩ := pair _ hy _ hx yx
  by_cases all : ∀ r ∈ R, G.Adj r a
  · exact ⟨a,ha,all⟩
  push Not at all
  obtain ⟨r,hr,ra⟩ := all
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (R.erase r).card by rw [card_erase_of_mem hr];omega)
  obtain ⟨sr,hs'⟩ := mem_erase.mp hs
  obtain ⟨b,hb,rb,_⟩ := pair _ hr _ hs' sr.symm
  have ba : b ≠ a := fun eq => ra (eq ▸ rb)
  refine ⟨b,hb,?_⟩
  intro t ht
  by_cases rt : r = t
  · exact rt ▸ rb
  obtain ⟨c,hc,rc,tc⟩ := pair _ hr _ ht rt
  have ca : c ≠ a := fun eq => ra (eq ▸ rc)
  rw [card_two_unique cl ha hb ba hc ca]
  exact tc

lemma inside_universal {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x : V}
    (a : ∀ r ∈ S, G.Adj r x) : inside G S x = S.card := by
  rw [inside,sum_boole,Nat.cast_id]
  congr 1
  ext y
  exact ⟨fun t => (mem_filter.mp t).1,fun hy => mem_filter.mpr ⟨hy,(a y hy).symm⟩⟩

lemma adjacent_unique {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {x y z : V} (d : inside G S x ≤ 1)
    (hy : y ∈ S) (hz : z ∈ S) (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
  by_contra ne
  have e := inside_erase G hy x
  rw [if_pos xy.symm] at e
  have a := (inside_pos G).mpr (show ∃ v ∈ S.erase y, G.Adj x v from
    ⟨z,mem_erase.mpr ⟨Ne.symm ne,hz⟩,xz⟩)
  omega

lemma link_card {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : (links G S x).card = inside G S x := by
  rw [inside,sum_boole,Nat.cast_id]
  rfl

structure PairLayer (R B : Finset V) : Prop where
  roots : ∀ r ∈ R, inside G B r = 5
  pairs : ∀ x ∈ B, inside G B x + inside G R x = 6 →
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → G.Adj r x → G.Adj s x →
      ∃ y ∈ B, inside G B y + inside G R y = 6 ∧ G.Adj x y ∧ G.Adj r y ∧ G.Adj s y

lemma pair_mate {R B : Finset V} (p : PairLayer G R B) {x : V}
    (xb : x ∈ B) (light : inside G B x + inside G R x = 6)
    (many : 4 ≤ inside G R x) :
    ∃ y ∈ B, inside G B y + inside G R y = 6 ∧ G.Adj x y ∧
      ∀ r ∈ R, G.Adj r x → G.Adj r y := by
  let L := (links G B x).filter (fun y => inside G B y + inside G R y = 6)
  have c : L.card ≤ 2 := by
    have d : L.card ≤ (links G B x).card := card_filter_le _ _
    rw [link_card] at d
    omega
  have ht : 2 ≤ (links G R x).card := by rw [link_card];omega
  have pair : ∀ r ∈ links G R x, ∀ s ∈ links G R x, r ≠ s →
      ∃ z ∈ L, G.Adj r z ∧ G.Adj s z := by
    intro r hr s hs ne
    obtain ⟨yr,rx⟩ := mem_filter.mp hr
    obtain ⟨ys,sx⟩ := mem_filter.mp hs
    obtain ⟨y,hy,d,xy,ry,sy⟩ := p.pairs x xb light r yr s ys ne rx.symm sx.symm
    exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,xy⟩,d⟩,ry,sy⟩
  obtain ⟨y,hy,d⟩ := two_cover G ht c pair
  obtain ⟨yn,dy⟩ := mem_filter.mp hy
  obtain ⟨yb,xy⟩ := mem_filter.mp yn
  exact ⟨y,yb,dy,xy,fun r hr rx => d r (mem_filter.mpr ⟨hr,rx.symm⟩)⟩

lemma five_universal {R B : Finset V} (p : PairLayer G R B) (rc : R.card = 5)
    {x : V} (xb : x ∈ B) (light : inside G B x + inside G R x = 6)
    (all : inside G R x = 5) :
    ∀ y ∈ B, G.Adj x y → inside G R y = 5 ∧ inside G B y = 1 := by
  obtain ⟨z,zb,dz,xz,cover⟩ := pair_mate G p xb light (by omega)
  intro y yb xy
  have eq := adjacent_unique G (show inside G B x ≤ 1 by omega) yb zb xy xz
  have c : inside G R z = R.card := inside_universal G fun r hr =>
    cover r hr (all_links G (all.trans rc.symm) _ hr).symm
  rw [eq]
  omega

lemma five_low {R B : Finset V} (p : PairLayer G R B) (rc : R.card = 5) (bc : B.card = 6)
    {x : V} (xb : x ∈ B) (light : inside G B x + inside G R x = 6)
    (miss : inside G R x ≠ 5) : inside G R x ≤ 3 := by
  by_contra! bad
  obtain ⟨y,yb,dy,xy,cover⟩ := pair_mate G p xb light bad
  have all : inside G R y = R.card := by
    apply inside_universal G
    intro r hr
    by_cases a : G.Adj r x
    · exact cover _ hr a
    have e := inside_erase G xb r
    rw [if_neg (fun b => a b.symm)] at e
    have f := p.roots _ hr
    have t : inside G (B.erase x) r = (B.erase x).card := by rw [card_erase_of_mem xb];omega
    exact all_links G t _ (mem_erase.mpr ⟨xy.ne.symm,yb⟩)
  exact miss (five_universal G p rc yb dy (all.trans rc) x xb xy.symm).1

lemma five_exclude {R B : Finset V} (p : PairLayer G R B) (rc : R.card = 5) (bc : B.card = 6)
    {z : V} (zb : z ∈ B) (heavy : inside G B z + inside G R z = 7)
    (rest : ∀ y ∈ B.erase z, inside G B y + inside G R y = 6) : False := by
  let C := (B.erase z).filter (fun w => inside G R w ≠ 5)
  have sz : C.card ≤ 2 := by
    have small : ∀ y ∈ C, inside G R y ≤ 3 := by
      intro y hy
      obtain ⟨h,ne⟩ := mem_filter.mp hy
      exact five_low G p rc bc (mem_erase.mp h).2 (rest y h) ne
    have sub : C ⊆ B := fun _ hy => (mem_erase.mp (mem_filter.mp hy).1).2
    have a := sum_le_sum small
    have b : ∑ w ∈ B \ C, inside G R w ≤ ∑ _w ∈ B \ C, 5 :=
      sum_le_sum fun w _ => (inside_card G R w).trans rc.le
    have d := sum_sdiff (f := inside G R) sub
    rw [cross_sum G B R, sum_congr rfl p.roots,sum_const,smul_eq_mul,rc] at d
    rw [sum_const,smul_eq_mul] at a
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,bc] at b
    have := card_le_card sub
    omega
  have pz : 0 < inside G B z := by
    have := inside_card G R z
    omega
  obtain ⟨x,xb,zx⟩ := (inside_pos G).mp pz
  have xz : x ∈ B.erase z := mem_erase.mpr ⟨zx.ne.symm,xb⟩
  have dx := rest x xz
  have nx : inside G R x ≠ 5 := by
    intro d
    obtain ⟨a,b⟩ := five_universal G p rc xb dx d _ zb zx.symm
    omega
  have xc : x ∈ C := mem_filter.mpr ⟨xz,nx⟩
  have sub : links G (B.erase z) x ⊆ C.erase x := by
    intro y hy
    obtain ⟨yz,xy⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨xy.ne.symm,mem_filter.mpr ⟨yz,?_⟩⟩
    intro a
    exact nx (five_universal G p rc (mem_erase.mp yz).2 (rest _ yz) a _ xb xy.symm).1
  have le := card_le_card sub
  rw [link_card,card_erase_of_mem xc] at le
  have d := inside_erase G zb x
  rw [if_pos zx] at d
  have := five_low G p rc bc xb dx nx
  omega

lemma pair_layer (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {A U J : Finset V} (l : Layers G A U J) :
    PairLayer G (roots G J) (J \ roots G J) := by
  have sub : roots G J ⊆ J := filter_subset _ _
  refine ⟨(roots_split G l rfl rfl).1,?_⟩
  intro x xb dx r hr s hs ne rx sx
  obtain ⟨y,yj,dy,ry,sy,xy⟩ := pair_witness G h hn n l hr hs ne.symm
    (mem_sdiff.mp xb).1 ((inside_split G sub x).trans dx) rx sx.symm
  have out : y ∉ roots G J := by
    intro a
    have d := (mem_filter.mp a).2
    omega
  exact ⟨y,mem_sdiff.mpr ⟨yj,out⟩,(inside_split G sub y).symm.trans dy,xy,ry,sy⟩

lemma eleven_four (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) :
    (roots G J).card = 4 ∧ ∀ x ∈ J \ roots G J, inside G J x = 6 := by
  let R := roots G J
  let B := J \ R
  have sub : R ⊆ J := filter_subset _ _
  have bc : B.card = J.card-R.card := card_sdiff_of_subset sub
  have p : PairLayer G R B := pair_layer G h hn n l
  obtain ⟨deg,lb,s⟩ := roots_split G l (R := R) (B := B) rfl rfl
  have rd : ∀ x ∈ R, inside G J x = 5 := fun x hx => (mem_filter.mp hx).2
  have ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
    fun x hx y hy => l.independent _ (sub hx) _ (sub hy) (rd _ hx) (rd _ hy)
  have hi := independent_count G sub rd ind
  have lo : 6 * J.card ≤ twice G J + R.card := min_five_count G l.deg₂
  by_cases c : R.card = 4
  · exact ⟨c,regular_lower G (S := B) lb (by omega)⟩
  exfalso
  have sp : ∀ x, inside G B x + inside G R x = inside G J x :=
    fun x => (inside_split G sub x).symm
  by_cases d : R.card = 5
  · obtain ⟨z,zb,dz,rest⟩ := almost_regular G (S := B) lb (by omega)
    exact five_exclude G p d (by omega) zb ((sp z).trans dz) (fun y hy => (sp y).trans (rest y hy))
  have rc : R.card = 6 := by omega
  have ex : ∃ x ∈ B, inside G J x = 6 := by
    by_contra! bad
    have l7 : ∀ x ∈ B, 7 ≤ inside G J x := by
      intro x xb
      have := lb x xb
      have := bad x xb
      omega
    have a := sum_le_sum l7
    rw [sum_const,smul_eq_mul] at a
    omega
  obtain ⟨x,xb,dx⟩ := ex
  have all : inside G R x = 6 := by
    rw [← rc]
    apply inside_universal G
    intro r hr
    exact all_links G ((deg _ hr).trans (by omega : 5 = B.card)) _ xb
  have eq := (sp x).trans dx
  obtain ⟨y,yb,_,xy,_⟩ := pair_mate G p xb eq (by omega)
  have := (inside_pos G).mpr (show ∃ z ∈ B, G.Adj x z from ⟨y,yb,xy⟩)
  omega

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

lemma optimum_move {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} (hm : Densest G A)
    {T : Finset V} (size : T.card = A.card) (e : twice G T = twice G A) :
    Densest G T := by
  intro U hu
  rw [e]
  exact hm U (hu.trans size)

lemma optimum_degrees {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} (hm : Densest G A)
    {T : Finset V} (size : T.card = A.card+1) (e : twice G T = twice G A + 10) :
    ∀ x ∈ T, 5 ≤ inside G T x := by
  intro x hx
  obtain ⟨s,t⟩ := delete_data G hx
  have := hm (T.erase x) (by omega)
  omega

lemma any_second (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (_n : 16 ≤ Fintype.card V)
    {A U J T : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    (tc : T.card = 11) (te : twice G T = 62) :
    ∃ X Y, Layers G X Y T := by
  have ord := l.order
  have sz := l.second
  have sz' := l.first
  have e := l.edges₂
  have e' := l.edges₁
  have d := optimum_degrees G (T := T) l.max₁ (by omega) (by omega)
  have tr : 0 < (roots G T).card := by
    have a : 6*T.card ≤ twice G T + (roots G T).card := min_five_count G d
    omega
  obtain ⟨x,hx⟩ := card_pos.mp tr
  obtain ⟨xt,dx⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := delete_data G xt
  have d' := optimum_degrees G (T := T.erase x) l.max₀ (by omega) (by omega)
  have ur : 0 < (roots G (T.erase x)).card := by
    have c : 6*(T.erase x).card ≤ twice G (T.erase x) + (roots G (T.erase x)).card :=
      min_five_count G d'
    omega
  obtain ⟨y,hy⟩ := card_pos.mp ur
  obtain ⟨yu,dy⟩ := mem_filter.mp hy
  obtain ⟨c,f⟩ := delete_data G yu
  have core : Core G ((T.erase x).erase y) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro z hz
    have d₀ := d' z (mem_erase.mp hz).2
    have d₁ := inside_erase G yu z
    split at d₁ <;> omega
  refine ⟨(T.erase x).erase y,T.erase x,by omega,by omega,by omega,erase_subset y (T.erase x),erase_subset x T,
    optimum_move G l.max₀ (by omega) (by omega),optimum_move G l.max₁ (by omega) (by omega),
    optimum_move G l.max₂ (by omega) (by omega),core,strong_weak G h hn core,by omega,by omega,
    d',d,?_,?_⟩
  · intro z hz w hw dz dw zw
    exact low_triangle G h hn l.max₀ (by omega) (by rw [card_compl];omega)
      (by omega) (by omega) d' hz hw dz dw zw
  · intro z hz w hw dz dw
    exact independent_roots G l.max₀ (by omega) (by omega) hz hw dz dw

lemma twelve_cap (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (H : Finset V) (hc : H.card = 12) :
    twice G H ≤ 72 := by
  by_contra! bad
  have ord := l.order
  have j := l.second
  have size := card_compl H
  have a := degree_count G h H
  have b := degree_count G h Hᶜ
  rw [cut_symm] at b
  have upper := small_set_cap G h hn Hᶜ (by omega) (by rw [compl_compl];omega)
  obtain ⟨k,hk⟩ := twice_even G H
  have he : twice G H = 74 := by omega
  have low : ∀ x ∈ H, 6 ≤ inside G H x := by
    intro x hx
    obtain ⟨c,d⟩ := delete_data G hx
    have := l.max₂ (H.erase x) (by omega)
    omega
  let C := H.filter (fun x => inside G H x = 6)
  have many : 10 ≤ C.card := by
    have aux : ∀ x ∈ H, 7 ≤ inside G H x + if inside G H x = 6 then 1 else 0 := by
      intro x hx
      have := low _ hx
      split <;> omega
    have q := sum_le_sum aux
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,smul_eq_mul] at q
    unfold C
    unfold twice at he
    omega
  have heavy : ∃ y ∈ H, inside G H y ≠ 6 := by
    by_contra! all
    unfold twice at he
    rw [sum_congr rfl all,sum_const,smul_eq_mul,hc] at he
    omega
  obtain ⟨y,hy,ne⟩ := heavy
  have dy := low _ hy
  have adjacent : ∀ x ∈ C, G.Adj x y := by
    intro x hx
    obtain ⟨xh,dx⟩ := mem_filter.mp hx
    have yx : y ≠ x := by intro eq;subst y;exact ne dx
    obtain ⟨c,d⟩ := delete_data G xh
    obtain ⟨X,Y,t⟩ := any_second G h hn (by omega) l jc je
      (T := H.erase x) (by omega) (by omega)
    obtain ⟨_,s⟩ := eleven_four G h hn (by omega) t (by omega) (by omega)
    by_contra miss
    have e := inside_erase G xh y
    rw [if_neg miss] at e
    have q : y ∉ roots G (H.erase x) := by
      intro r
      have := (mem_filter.mp r).2
      omega
    have := s y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨yx,hy⟩,q⟩)
    omega
  have t := inside_universal G adjacent
  have m := inside_mono G (subset_univ C) y
  rw [h y] at m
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

structure FourBySeven (R B : Finset V) : Prop extends PairLayer G R B where
  rc : R.card = 4
  bc : B.card = 7
  deg : ∀ w ∈ B, inside G B w + inside G R w = 6

def fullPoints (R B : Finset V) := B.filter (fun w => inside G R w = 4)

lemma internal_bound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {x : V} (hx : x ∈ S) : inside G S x + 1 ≤ S.card := by
  have a := inside_erase G hx x
  simp at a
  have b := inside_card G (S.erase x) x
  rw [card_erase_of_mem hx] at b
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

lemma full_mate {R B : Finset V} (p : FourBySeven G R B)
    {x : V} (xh : x ∈ fullPoints G R B) :
    1 ≤ inside G (fullPoints G R B) x := by
  obtain ⟨xb,d⟩ := mem_filter.mp xh
  obtain ⟨y,yb,_,xy,cover⟩ := pair_mate G p.toPairLayer xb (p.deg _ xb) d.ge
  have e : inside G R y = R.card := inside_universal G fun r hr =>
    cover _ hr (all_links G (d.trans p.rc.symm) _ hr).symm
  exact (inside_pos G).mpr ⟨y,mem_filter.mpr ⟨yb,e.trans p.rc⟩,xy⟩

lemma full_count {R B : Finset V} (p : FourBySeven G R B)
    {Z C : Finset V} (z : Z = fullPoints G R B) (c : C = B \ Z) :
    (Z.card = 0 ∨ Z.card = 2) ∧ across G C Z ≤ Z.card := by
  have sub : Z ⊆ B := by rw [z];exact filter_subset _ _
  have deg : ∀ x ∈ Z, inside G R x = 4 := by
    rw [z]
    exact fun _ a => (mem_filter.mp a).2
  have high : ∀ x ∈ Z, 1 ≤ inside G Z x := by
    rw [z];exact fun _ hx => full_mate G p hx
  have bound : ∀ x ∈ Z, inside G C x ≤ 1 := by
    intro x hx
    have a := inside_split G sub x
    rw [← c] at a
    have b := p.deg _ (sub hx)
    have d := deg _ hx
    have e := high _ hx
    omega
  have bz : across G C Z ≤ Z.card := by
    have a := sum_le_sum bound
    rw [sum_const,smul_eq_mul,mul_one] at a
    rw [across_sym]
    exact a
  refine ⟨?_,bz⟩
  have nz : Z.card ≠ 1 := by
    intro eq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Z.card by omega)
    have a := high _ hx
    have := internal_bound G hx
    omega
  have cr := p.rc
  have bc := p.bc
  have cc : C.card = B.card - Z.card := by rw [c,card_sdiff_of_subset sub]
  have a := across_diff G sub R
  rw [← c,across_sym G R Z,across_sym G R C] at a
  have b : across G Z R = Z.card * 4 := by
    unfold across
    rw [sum_congr rfl deg,sum_const,smul_eq_mul]
  have d : across G R B = R.card * 5 := by
    unfold across
    rw [sum_congr rfl p.roots,sum_const,smul_eq_mul]
  have e : ∀ x ∈ C, inside G C x + inside G Z x + inside G R x = 6 := by
    intro x hx
    rw [c, ← inside_split G sub]
    rw [c] at hx
    exact p.deg _ (mem_sdiff.mp hx).1
  have sum : twice G C + across G C Z + across G C R = C.card*6 := by
    unfold twice across
    rw [← sum_add_distrib,← sum_add_distrib,sum_congr rfl e,sum_const,smul_eq_mul]
  have q := twice_cap G C
  have := card_le_card sub
  have low : 5 ≤ C.card := by
    by_contra! bad
    have cap : C.card * (C.card - 1) ≤ C.card * 3 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  omega

structure FiveDiagram (R B Z C : Finset V) : Prop extends FourBySeven G R B where
  full : Z = fullPoints G R B
  split : C = B \ Z
  two : Z.card = 2
  five : C.card = 5
  ext : across G C Z ≤ 2
  rdeg : ∀ r ∈ R, inside G C r = 3
  limit : ∀ x ∈ C, inside G R x ≤ 3
  total : ∀ x ∈ C, inside G C x + inside G Z x + inside G R x = 6

lemma five_diagram {R B Z C : Finset V} (p : FourBySeven G R B)
    (z : Z = fullPoints G R B) (c : C = B \ Z) (two : Z.card = 2) :
    FiveDiagram G R B Z C := by
  have sub : Z ⊆ B := by rw [z];exact filter_subset _ _
  have five : C.card = 5 := by rw [c,card_sdiff_of_subset sub,p.bc,two]
  refine ⟨p,z,c,two,five,by rw [← two];exact (full_count G p z c).2,?_,?_,?_⟩
  · intro r hr
    have a := inside_split G sub r
    have d : inside G Z r = Z.card := by
      apply inside_universal G
      intro x hx
      rw [z] at hx
      exact all_links G ((mem_filter.mp hx).2.trans p.rc.symm) _ hr
    rw [← c,d,two,p.roots _ hr] at a
    omega
  · intro x hx
    rw [c,z] at hx
    obtain ⟨xb,no⟩ := mem_sdiff.mp hx
    have ne : inside G R x ≠ 4 := fun e => no (mem_filter.mpr ⟨xb,e⟩)
    have := inside_card G R x
    rw [p.rc] at this
    omega
  · intro x hx
    rw [c,← inside_split G sub]
    rw [c] at hx
    exact p.deg _ (mem_sdiff.mp hx).1

lemma diagram_free {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {D : Finset V} (sub : D ⊆ C) (size : 3 ≤ D.card) :
    ∃ v ∈ D, inside G Z v = 0 := by
  by_contra! bad
  have lo : ∀ v ∈ D, 1 ≤ inside G Z v := by
    intro v hv
    have := bad v hv
    omega
  have a := sum_le_sum lo
  rw [sum_const,smul_eq_mul,mul_one] at a
  have e := sum_sdiff (f := inside G Z) sub
  have f := p.ext
  unfold across at f
  omega

lemma diagram_witness {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x : V} (xc : x ∈ C) (free : inside G Z x = 0)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s) (rx : G.Adj r x) (sx : G.Adj s x) :
    ∃ y ∈ C, G.Adj x y ∧ G.Adj r y ∧ G.Adj s y := by
  rw [p.split] at xc ⊢
  have xb := (mem_sdiff.mp xc).1
  obtain ⟨y,yb,_,xy,ry,sy⟩ := p.pairs _ xb (p.deg _ xb) _ hr _ hs ne rx sx
  have yz : y ∉ Z := by
    intro hz
    have t := (inside_pos G).mpr (show ∃ u ∈ Z, G.Adj x u from ⟨_,hz,xy⟩)
    omega
  exact ⟨y,mem_sdiff.mpr ⟨yb,yz⟩,xy,ry,sy⟩

lemma no_duplicate {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x y : V} (xc : x ∈ C) (yc : y ∈ C) (ne : x ≠ y)
    (dx : inside G R x = 3)
    (share : ∀ r ∈ R, G.Adj x r → G.Adj y r) : False := by
  let D := (C.erase x).erase y
  have ye : y ∈ C.erase x := mem_erase.mpr ⟨ne.symm,yc⟩
  have dc : D ⊆ C := fun _ a => (mem_erase.mp (mem_erase.mp a).2).2
  have ds : D.card = 3 := by
    unfold D
    rw [card_erase_of_mem ye,card_erase_of_mem xc,p.five]
  obtain ⟨v,vd,free⟩ := diagram_free G p dc ds.ge
  have vc := dc vd
  have d := p.total v vc
  have dc' := internal_bound G vc
  rw [p.five] at dc'
  let L := links G R x
  have lc : L.card = 3 := (link_card G R x).trans dx
  have sub : L ⊆ R := filter_subset _ _
  have c := lower_inside G sub v
  rw [lc,p.rc] at c
  obtain ⟨r,rl,vr⟩ := (inside_pos G).mp (show 0 < inside G L v by omega)
  obtain ⟨hr,xr⟩ := mem_filter.mp rl
  have yr := share _ hr xr
  obtain ⟨s,ss⟩ := card_pos.mp (show 0 < (R \ L).card by
    rw [card_sdiff_of_subset sub,p.rc,lc];decide)
  obtain ⟨hs,out⟩ := mem_sdiff.mp ss
  have xs : ¬ G.Adj x s := fun e => out (mem_filter.mpr ⟨hs,e⟩)
  have ys : ¬ G.Adj y s := by
    intro ys'
    have l : L ⊆ links G R y := by
      intro t ht
      obtain ⟨a,b⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨a,share _ a b⟩
    have eq : L = links G R y := eq_of_subset_of_card_le l (by
      rw [lc, link_card];exact p.limit y yc)
    exact out (by rw [eq];exact mem_filter.mpr ⟨hs,ys'⟩)
  have a := inside_erase G xc s
  have b := inside_erase G ye s
  rw [if_neg xs,p.rdeg s hs] at a
  rw [if_neg ys] at b
  have sd : inside G D s = D.card := by rw [ds];unfold D;omega
  have rs : r ≠ s := fun e => out (e ▸ rl)
  obtain ⟨w,wc,vw,rw',sw⟩ := diagram_witness G p vc free hr hs rs vr.symm (all_links G sd v vd)
  have wd : w ∈ D := mem_erase.mpr ⟨fun e => ys (e ▸ sw.symm),
    mem_erase.mpr ⟨fun e => xs (e ▸ sw.symm),wc⟩⟩
  have dr : inside G D r ≤ 1 := by
    have j := inside_erase G xc r
    have k := inside_erase G ye r
    rw [p.rdeg r hr,if_pos xr] at j
    rw [if_pos yr] at k
    unfold D
    omega
  exact vw.ne (adjacent_unique G dr vd wd vr.symm rw')

lemma many_shared {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x : V} (xc : x ∈ C) (free : inside G Z x = 0) (dx : inside G R x = 3)
    {r : V} (rl : r ∈ links G R x) : 2 ≤ inside G (links G C x) r := by
  obtain ⟨hr,xr⟩ := mem_filter.mp rl
  by_contra! bad
  have c : (links G R x).card = 3 := (link_card G R x).trans dx
  obtain ⟨s,ss⟩ := card_pos.mp (show 0 < ((links G R x).erase r).card by
    rw [card_erase_of_mem rl,c];decide)
  obtain ⟨sr,sl⟩ := mem_erase.mp ss
  obtain ⟨hs,xs⟩ := mem_filter.mp sl
  obtain ⟨y,yc,xy,ry,_⟩ := diagram_witness G p xc free hr hs sr.symm xr.symm xs.symm
  apply no_duplicate G p xc yc xy.ne dx
  intro t ht xt
  by_cases eq : r = t
  · exact eq ▸ ry.symm
  obtain ⟨z,zc,xz,rz,tz⟩ := diagram_witness G p xc free hr ht eq xr.symm xt.symm
  have le : inside G (links G C x) r ≤ 1 := by omega
  rw [adjacent_unique G le (mem_filter.mpr ⟨yc,xy⟩) (mem_filter.mpr ⟨zc,xz⟩) ry rz]
  exact tz.symm

lemma triple_miss {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x w : V} (xc : x ∈ C) (free : inside G Z x = 0) (dx : inside G R x = 3)
    (wc : w ∈ C) (ne : w ≠ x) (miss : ¬ G.Adj x w) :
    inside G R w ≤ 1 ∧ 2 ≤ inside G Z w := by
  have none : inside G (links G R x) w = 0 := by
    by_contra bad
    obtain ⟨r,rl,wr⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    obtain ⟨hr,xr⟩ := mem_filter.mp rl
    have a := inside_erase G xc r
    have b := inside_erase G (mem_erase.mpr ⟨ne,wc⟩ : w ∈ C.erase x) r
    rw [if_pos xr,p.rdeg _ hr] at a
    rw [if_pos wr] at b
    have l : links G C x ⊆ (C.erase x).erase w := by
      intro v hv
      obtain ⟨vc,xv⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun e => miss (e ▸ xv),mem_erase.mpr ⟨xv.ne.symm,vc⟩⟩
    have t := inside_mono G l r
    have := many_shared G p xc free dx rl
    omega
  have low := lower_inside G (show links G R x ⊆ R from filter_subset _ _) w
  rw [link_card,dx,p.rc,none] at low
  have a := inside_erase G xc w
  rw [if_neg miss] at a
  have d := internal_bound G (mem_erase.mpr ⟨ne,wc⟩ : w ∈ C.erase x)
  rw [card_erase_of_mem xc,p.five] at d
  have := p.total w wc
  omega

lemma missing_other {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} {x : V} (xc : x ∈ C)
    (gap : inside G C x + 1 < C.card) :
    ∃ w ∈ C, w ≠ x ∧ ¬ G.Adj x w := by
  by_contra! bad
  have a := inside_universal G (S := C.erase x) (x := x) (fun v hv =>
    (bad _ (mem_erase.mp hv).2 (mem_erase.mp hv).1).symm)
  rw [card_erase_of_mem xc] at a
  have b := inside_erase G xc x
  simp at b
  omega

lemma five_contact {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C)
    {x : V} (xc : x ∈ C) (dx : inside G R x = 3) : 1 ≤ inside G Z x := by
  by_contra! bad
  have free : inside G Z x = 0 := by omega
  obtain ⟨w,wc,ne,miss⟩ := missing_other G xc (by
    have := p.total _ xc
    rw [p.five];omega)
  obtain ⟨low,two⟩ := triple_miss G p xc free dx wc ne miss
  have only : ∀ z ∈ C, 2 ≤ inside G Z z → z = w := by
    intro z zc high
    by_contra no
    have a := sum_erase_add C (inside G Z) wc
    have b := sum_erase_add (C.erase w) (inside G Z) (mem_erase.mpr ⟨no,zc⟩)
    have e := p.ext
    unfold across at e
    omega
  have c : w ∈ C.erase x := mem_erase.mpr ⟨ne,wc⟩
  let D := (C.erase x).erase w
  have dc : D.card = 3 := by
    unfold D;rw [card_erase_of_mem c,card_erase_of_mem xc,p.five]
  have rest : ∀ y ∈ D, inside G R y ≤ 2 := by
    intro y hy
    obtain ⟨yw,ye⟩ := mem_erase.mp hy
    obtain ⟨yx,yc⟩ := mem_erase.mp ye
    have dy : inside G Z y = 0 := by
      have a := sum_erase_add C (inside G Z) wc
      have b := sum_erase_add (C.erase w) (inside G Z) (mem_erase.mpr ⟨yw,yc⟩)
      have e := p.ext
      unfold across at e
      omega
    by_contra! high
    have triple : inside G R y = 3 := by have := p.limit _ yc;omega
    obtain ⟨t,tc,ty,yt⟩ := missing_other G yc (by
      have := p.total _ yc
      rw [p.five];omega)
    have tw := only t tc (triple_miss G p yc dy triple tc ty yt).2
    subst t
    have h1 := inside_erase G xc w
    have h2 := inside_erase G ye w
    rw [if_neg miss] at h1
    rw [if_neg yt] at h2
    have h3 := internal_bound G (mem_erase.mpr ⟨yw.symm,c⟩ : w ∈ (C.erase x).erase y)
    rw [card_erase_of_mem ye,card_erase_of_mem xc,p.five] at h3
    have h4 := inside_card G Z w
    rw [p.two] at h4
    have := p.total _ wc
    omega
  have a := sum_le_sum rest
  rw [sum_const,smul_eq_mul,dc] at a
  have b := sum_erase_add C (inside G R) xc
  have e := sum_erase_add (C.erase x) (inside G R) c
  rw [cross_sum G C R,sum_congr rfl p.rdeg,sum_const,smul_eq_mul,p.rc] at b
  unfold D at a
  omega

lemma diagram_false {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B Z C : Finset V} (p : FiveDiagram G R B Z C) : False := by
  let D := C.filter (fun x => inside G R x = 3)
  let E := C \ D
  have sub : D ⊆ C := filter_subset _ _
  have lo : ∀ x ∈ D, 1 ≤ inside G Z x :=
    fun _ hx => five_contact G p (sub hx) (mem_filter.mp hx).2
  have top : ∀ x ∈ E, inside G R x ≤ 2 := by
    intro x hx
    obtain ⟨xc,ne⟩ := mem_sdiff.mp hx
    have d : inside G R x ≠ 3 := fun a => ne (mem_filter.mpr ⟨xc,a⟩)
    have := p.limit _ xc
    omega
  have cr : across G C R = 12 := by
    rw [across_sym]
    unfold across
    rw [sum_congr rfl p.rdeg,sum_const,smul_eq_mul,p.rc]
  have dr : across G D R = D.card * 3 := by
    have a : ∀ x ∈ D, inside G R x = 3 := fun _ hx => (mem_filter.mp hx).2
    unfold across
    rw [sum_congr rfl a,sum_const,smul_eq_mul]
  have e := p.ext
  have cs := p.five
  have ec : E.card = C.card - D.card := card_sdiff_of_subset sub
  have a : across G D Z + across G E Z = across G C Z := by
    rw [across_sym G D Z,across_sym G E Z,across_sym G C Z]
    exact (across_diff G sub Z).symm
  have b : across G D R + across G E R = across G C R := by
    rw [across_sym G D R,across_sym G E R,across_sym G C R]
    exact (across_diff G sub R).symm
  have c : D.card ≤ across G D Z := by
    have := sum_le_sum lo
    rwa [sum_const,smul_eq_mul,mul_one] at this
  have d : across G E R ≤ E.card * 2 := by
    have := sum_le_sum top
    rwa [sum_const,smul_eq_mul] at this
  have nd : D.card = 2 := by omega
  have ne : E.card = 3 := by omega
  have ez : ∀ y ∈ E, inside G Z y = 0 := by
    intro y hy
    have t := sum_erase_add E (inside G Z) hy
    change _ + _ = across G E Z at t
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  have all : E ⊆ links G C x := by
    intro y hy
    obtain ⟨yc,out⟩ := mem_sdiff.mp hy
    have xy : x ≠ y := fun eq => out (eq ▸ hx)
    have t := p.total _ yc
    have u := top y hy
    have v := ez y hy
    have w := inside_erase G yc y
    simp at w
    have k := internal_bound G yc
    have s : inside G (C.erase y) y = (C.erase y).card := by rw [card_erase_of_mem yc];omega
    exact mem_filter.mpr ⟨yc,(all_links G s x (mem_erase.mpr ⟨xy,sub hx⟩)).symm⟩
  have f := card_le_card all
  rw [link_card] at f
  have j := lo x hx
  have k := p.total x (sub hx)
  have m := (mem_filter.mp hx).2
  omega

lemma no_full {R B : Finset V} (p : FourBySeven G R B) :
    ∀ x ∈ B, inside G R x ≤ 3 := by
  intro x hx
  have a := inside_card G R x
  rw [p.rc] at a
  by_contra! bad
  have t : x ∈ fullPoints G R B := mem_filter.mpr ⟨hx,by omega⟩
  have c := card_pos.mpr (show (fullPoints G R B).Nonempty from ⟨_,t⟩)
  have e := (full_count G p rfl rfl).1
  exact diagram_false G (five_diagram G p rfl rfl (by omega))

lemma four_seven (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) :
    FourBySeven G (roots G J) (J \ roots G J) := by
  obtain ⟨rc,bd⟩ := eleven_four G h hn n l jc je
  have sub : roots G J ⊆ J := filter_subset _ _
  exact ⟨pair_layer G h hn n l,rc,by rw [card_sdiff_of_subset sub,jc,rc],
    fun _ hw => (inside_split G sub _).symm.trans (bd _ hw)⟩

lemma nonuniversal (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) :
    ∀ z ∈ J \ roots G J, inside G (roots G J) z ≤ 3 :=
  no_full G (four_seven G h hn n l jc je)

lemma seven_bounds {R B : Finset V} (p : FourBySeven G R B) (D : Finset V)
    (sub : D ⊆ B) : across G D R ≤ 3*D.card ∧ 3*D.card ≤ across G D R + 1 ∧
      across G D B + across G D R = 6*D.card := by
  have up : ∀ S ⊆ B, across G S R ≤ 3*S.card := by
    intro S sb
    have a := sum_le_sum (show ∀ x ∈ S, inside G R x ≤ 3 from fun _ hx => no_full G p _ (sb hx))
    rw [sum_const,smul_eq_mul,mul_comm] at a
    exact a
  have total : across G B R = 20 := by
    rw [across_sym]
    unfold across
    rw [sum_congr rfl p.roots,sum_const,smul_eq_mul,p.rc]
  have d := up (B \ D) (fun _ hz => (mem_sdiff.mp hz).1)
  rw [card_sdiff_of_subset sub,p.bc] at d
  have c : across G B R = across G D R + across G (B \ D) R :=
    sum_sdiff (f := inside G R) sub |>.symm.trans (Nat.add_comm _ _)
  have size := card_le_card sub
  rw [p.bc] at size
  refine ⟨up D sub,by omega,?_⟩
  unfold across
  rw [← sum_add_distrib,sum_congr rfl (show ∀ x ∈ D,
      inside G B x + inside G R x = 6 from fun _ hx => p.deg _ (sub hx)),sum_const,smul_eq_mul,mul_comm]

lemma seven_four_cap {R B : Finset V} (p : FourBySeven G R B)
    {D : Finset V} (sub : D ⊆ B) (sz : D.card = 4) : twice G D ≤ 10 := by
  have bc := p.bc
  have total := seven_bounds G p B Subset.rfl
  have rr : across G B R = 20 := by
    rw [across_sym]
    unfold across
    rw [sum_congr rfl p.roots,sum_const,smul_eq_mul,p.rc]
  have c := seven_bounds G p D sub
  have d := twice_diff G sub
  have e := twice_cap G (B \ D)
  rw [card_sdiff_of_subset sub,bc,sz] at e
  have bb : twice G B = 22 := by
    change across G B B = 22
    omega
  obtain ⟨k,hk⟩ := twice_even G D
  omega

lemma common_four {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {D : Finset V} (sub : D ⊆ B) (size : D.card = 4)
    (shared : ∀ w ∈ D, G.Adj r w ∧ G.Adj s w) :
    (∀ w ∈ D, inside G R w = 3) ∧
    ∀ t ∈ R, t ≠ r → t ≠ s → inside G D t = 2 := by
  let L := (R.erase r).erase s
  have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
  have lc : L.card = 2 := by
    unfold L;rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc]
  have deg : ∀ w ∈ D, inside G R w = 2 + inside G L w := by
    intro w hw
    obtain ⟨a,b⟩ := shared _ hw
    unfold L
    rw [inside_erase G hr w,inside_erase G sr w,if_pos a,if_pos b]
    omega
  have lo : ∀ t ∈ L, 2 ≤ inside G D t := by
    intro t ht
    have a := lower_inside G sub t
    rw [p.roots _ (mem_erase.mp (mem_erase.mp ht).2).2,p.bc,size] at a
    omega
  have a : ∀ w ∈ D, inside G L w ≤ 1 := by
    intro w hw
    have u := no_full G p w (sub hw)
    have d := deg w hw
    omega
  have t := sum_le_sum a
  rw [sum_const,smul_eq_mul,mul_one,size,cross_sum] at t
  have u := sum_le_sum lo
  rw [sum_const,smul_eq_mul,lc] at u
  have eq : ∀ t ∈ L, inside G D t = 2 := regular_lower G lo (by rw [lc];omega)
  refine ⟨?_,fun t ht tr ts => eq t (mem_erase.mpr ⟨ts,mem_erase.mpr ⟨tr,ht⟩⟩)⟩
  intro w hw
  have b : ∑ z ∈ D.erase w, inside G L z ≤ ∑ _z ∈ D.erase w, 1 :=
    sum_le_sum fun z hz => a z (mem_erase.mp hz).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hw,size] at b
  have c := sum_erase_add D (inside G L) hw
  rw [cross_sum G D L] at c
  have := deg w hw
  have := a w hw
  omega

lemma common_cross {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {D : Finset V} (sub : D ⊆ B) (size : D.card = 4)
    (shared : ∀ w ∈ D, G.Adj r w ∧ G.Adj s w)
    {x : V} (xc : x ∈ B \ D) (rx : G.Adj r x) :
    2 ≤ inside G D x := by
  obtain ⟨full,each⟩ := common_four G p hr hs ne sub size shared
  let L := (R.erase r).erase s
  have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
  have lc : L.card = 2 := by
    unfold L;rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc]
  have rd : inside G D r = 4 := (inside_universal G (fun z hz => (shared z hz).1.symm)).trans size
  have rb := inside_split G sub r
  rw [rd,p.roots _ hr] at rb
  have witness : ∀ t ∈ L, ∃ y ∈ D, G.Adj x y ∧ G.Adj t y := by
    intro t ht
    obtain ⟨ts,h⟩ := mem_erase.mp ht
    obtain ⟨tr,rt⟩ := mem_erase.mp h
    have a := inside_split G sub t
    rw [each _ rt tr ts,p.roots _ rt] at a
    have z : inside G (B \ D) t = (B \ D).card := by
      rw [card_sdiff_of_subset sub,p.bc,size];omega
    have xb := (mem_sdiff.mp xc).1
    obtain ⟨y,yb,_,xy,ry,ty⟩ := p.pairs x xb (p.deg x xb) r hr t rt tr.symm rx
      (all_links G z x xc)
    refine ⟨y,?_,xy,ty⟩
    by_contra bad
    exact xy.ne (adjacent_unique G (show inside G (B \ D) r ≤ 1 by omega) xc
      (mem_sdiff.mpr ⟨yb,bad⟩) rx ry)
  by_contra! bad
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨y,yd,xy,ty⟩ := witness _ ht
  have yl : inside G L y = L.card := by
    apply inside_universal G
    intro z hz
    obtain ⟨w,wd,xw,zw⟩ := witness _ hz
    rw [adjacent_unique G (show inside G D x ≤ 1 by omega) yd wd xy xw]
    exact zw
  have a := inside_erase G hr y
  have b := inside_erase G sr y
  rw [if_pos (shared y yd).1,full y yd] at a
  rw [if_pos (shared y yd).2] at b
  rw [lc] at yl
  unfold L at yl
  omega

lemma common_sparse {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {D : Finset V} (sub : D ⊆ B) (size : D.card = 4)
    (shared : ∀ w ∈ D, G.Adj r w ∧ G.Adj s w) :
    twice G D ≤ 6 := by
  have all : ∀ x ∈ B \ D, 2 ≤ inside G D x := by
    intro x xc
    by_cases rx : G.Adj r x
    · exact common_cross G p hr hs ne sub size shared xc rx
    by_cases sx : G.Adj s x
    · exact common_cross G p hs hr ne.symm sub size (fun _ hw => (shared _ hw).symm) xc sx
    have a := p.deg _ (mem_sdiff.mp xc).1
    have b := inside_split G sub x
    have c := internal_bound G xc
    rw [card_sdiff_of_subset sub,p.bc,size] at c
    have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
    have d := inside_card G ((R.erase r).erase s) x
    rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc] at d
    rw [inside_erase G hr x,inside_erase G sr x,if_neg rx,if_neg sx] at a
    omega
  have a := sum_le_sum all
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,p.bc,size,cross_sum] at a
  have e : ∀ x ∈ D, inside G (B \ D) x + inside G D x = 3 := by
    intro x hx
    have d := p.deg x (sub hx)
    rw [inside_split G sub x,(common_four G p hr hs ne sub size shared).1 x hx] at d
    omega
  have f := sum_congr rfl e
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at f
  unfold twice
  omega

lemma fourth_common {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {T : Finset V} (sub : T ⊆ B) (size : T.card = 3)
    (shared : ∀ w ∈ T, G.Adj r w ∧ G.Adj s w)
    (tri : ∀ w ∈ T, inside G T w = 2)
    {y : V} (yb : y ∈ B) (ry : G.Adj r y) (sy : G.Adj s y)
    (hit : 0 < inside G T y) : y ∈ T := by
  by_contra bad
  have e := common_sparse G p hr hs ne (D := insert y T)
    (by intro v hv;rcases mem_insert.mp hv with rfl|b;exact yb;exact sub b)
    (by rw [card_insert_of_notMem bad,size]) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|b
      · exact ⟨ry,sy⟩
      · exact shared v b)
  rw [twice_insert G bad] at e
  have d : twice G T = 6 := by
    unfold twice
    rw [sum_congr rfl tri,sum_const,smul_eq_mul,size]
  omega

lemma common_triangle_false {R B : Finset V} (p : FourBySeven G R B)
    {r s : V} (hr : r ∈ R) (hs : s ∈ R) (ne : r ≠ s)
    {T : Finset V} (sub : T ⊆ B) (size : T.card = 3)
    (shared : ∀ w ∈ T, G.Adj r w ∧ G.Adj s w)
    (tri : ∀ w ∈ T, inside G T w = 2) : False := by
  let L := (R.erase r).erase s
  have sr : s ∈ R.erase r := mem_erase.mpr ⟨ne.symm,hs⟩
  have lc : L.card = 2 := by
    unfold L;rw [card_erase_of_mem sr,card_erase_of_mem hr,p.rc]
  have bound : ∀ w ∈ T, inside G L w ≤ 1 := by
    intro w hw
    have d := no_full G p w (sub hw)
    rw [inside_erase G hr w,inside_erase G sr w,if_pos (shared w hw).1,if_pos (shared w hw).2] at d
    unfold L
    omega
  have a := sum_le_sum bound
  rw [sum_const,smul_eq_mul,size,cross_sum] at a
  have ex : ∃ t ∈ L, inside G T t ≤ 1 := by
    by_contra! bad
    have two : ∀ t ∈ L, 2 ≤ inside G T t := fun t ht => bad t ht
    have := sum_le_sum two
    rw [sum_const,smul_eq_mul,lc] at this
    omega
  obtain ⟨t,ht,td⟩ := ex
  obtain ⟨ts,et⟩ := mem_erase.mp ht
  obtain ⟨tr,rt⟩ := mem_erase.mp et
  have c := lower_inside G sub t
  rw [p.roots _ rt,p.bc,size] at c
  obtain ⟨w,wt,tw⟩ := (inside_pos G).mp (show 0 < inside G T t by omega)
  obtain ⟨rw',sw⟩ := shared w wt
  have wb := sub wt
  obtain ⟨y,yb,_,wy,ty,ry⟩ := p.pairs w wb (p.deg w wb) t rt r hr tr tw rw'
  obtain ⟨z,zb,_,wz,tz,sz⟩ := p.pairs w wb (p.deg w wb) t rt s hs ts tw sw
  have yo : y ∈ B \ T := mem_sdiff.mpr ⟨yb,fun yt =>
    wy.ne (adjacent_unique G td wt yt tw ty)⟩
  have zo : z ∈ B \ T := mem_sdiff.mpr ⟨zb,fun zt =>
    wz.ne (adjacent_unique G td wt zt tw tz)⟩
  have one : inside G (B \ T) w ≤ 1 := by
    have d := p.deg w wb
    rw [inside_split G sub w,tri w wt,inside_erase G hr w,inside_erase G sr w,
        if_pos rw',if_pos sw] at d
    have e := (inside_pos G).mpr (show ∃ u ∈ L, G.Adj w u from ⟨_,ht,tw.symm⟩)
    unfold L at e
    omega
  have yz := adjacent_unique G one yo zo wy wz
  subst z
  exact (mem_sdiff.mp yo).2 (fourth_common G p hr hs ne sub size shared tri yb ry sz
    ((inside_pos G).mpr ⟨_,wt,wy.symm⟩))

lemma low_four_false (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    {S K : Finset V} (sc : S.card = 10) (se : twice G S = 52)
    (sub : K ⊆ S) (kc : K.card = 4)
    (low : ∀ z ∈ K, inside G S z = 5) (clique : ∀ z ∈ K, inside G K z = 3) : False := by
  have a := l.order
  have b := l.first
  have c := l.second
  have d := l.edges₁
  have e := l.edges₂
  have ds := optimum_degrees G (T := S) l.max₀ (by omega) (by omega)
  have ms := optimum_move G (T := S) l.max₁ (by omega) (by omega)
  have co : Core G S := ⟨card_pos.mp (by omega),fun z hz => le_trans (by decide : 4 ≤ 5) (ds _ hz)⟩
  obtain ⟨x,hx,_,_,ei,_⟩ := layer_next G h hn ms co (by rw [card_compl];omega)
    (by rw [card_compl];omega) (by rw [card_compl];omega)
  let L := insert x S
  have xs := mem_compl.mp hx
  have lc : L.card = 11 := by unfold L;rw [card_insert_of_notMem xs,sc]
  have le : twice G L = 62 := by rw [show L = insert x S from rfl,ei,se]
  obtain ⟨P,Q,l'⟩ := any_second G h hn (by omega) l jc je lc le
  have p := four_seven G h hn (by omega) l' lc le
  have xr : x ∈ roots G L := by
    have dx := inside_erase G (mem_insert_self x S) x
    rw [erase_insert xs] at dx
    simp at dx
    rw [twice_insert G xs] at ei
    exact mem_filter.mpr ⟨mem_insert_self _ _,dx.trans (by omega)⟩
  have member : K ⊆ L := Subset.trans sub (subset_insert x S)
  have common : ∀ z ∈ K, z ∉ roots G L → G.Adj x z := by
    intro z hz nz
    by_contra miss
    apply nz
    have dz := inside_erase G (mem_insert_self x S) z
    rw [if_neg miss,erase_insert xs,low z hz] at dz
    exact mem_filter.mpr ⟨member hz,dz⟩
  by_cases full : K ⊆ L \ roots G L
  · have cap := seven_four_cap G p full kc
    unfold twice at cap
    rw [sum_congr rfl clique,sum_const,smul_eq_mul,kc] at cap
    omega
  have ex : ∃ z ∈ K, z ∈ roots G L := by
    by_contra! bad
    exact full (fun z hz => mem_sdiff.mpr ⟨member hz,bad _ hz⟩)
  obtain ⟨y,hy,yr⟩ := ex
  have xy : x ≠ y := fun eq => xs (eq.symm ▸ sub hy)
  have adj : ∀ z ∈ K.erase y, G.Adj y z := by
    apply all_links G
    have q := inside_erase G hy y
    simp at q
    rw [card_erase_of_mem hy,kc,← q,clique y hy]
  have all : K.erase y ⊆ L \ roots G L := by
    intro z hz
    have zj := member (mem_erase.mp hz).2
    exact mem_sdiff.mpr ⟨zj,fun zr => l'.independent y (member hy) z zj
      (mem_filter.mp yr).2 (mem_filter.mp zr).2 (adj z hz)⟩
  apply common_triangle_false G p xr yr xy all (by rw [card_erase_of_mem hy,kc])
  · intro z hz
    exact ⟨common z (mem_erase.mp hz).2 (mem_sdiff.mp (all hz)).2,adj z hz⟩
  · intro z hz
    have t := inside_erase G hy z
    rw [if_pos (adj z hz),clique z (mem_erase.mp hz).2] at t
    omega

lemma light_four_false (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    {H : Finset V} (hc : H.card = 12) (he : twice G H = 72) :
    ∀ K : Finset V, K ⊆ H → K.card = 4 → (∀ z ∈ K, inside G H z = 6) →
      (∀ z ∈ K, inside G K z = 3) → False := by
  intro K sub kc d k
  have r := twice_diff G sub
  unfold across at r
  have ek : twice G K = 12 := by
    unfold twice
    rw [sum_congr rfl k,sum_const,smul_eq_mul,kc]
  rw [sum_congr rfl d,sum_const,smul_eq_mul,kc,ek,he] at r
  have size : (H \ K).card = 8 := by rw [card_sdiff_of_subset sub,kc,hc]
  have comp := card_compl (H \ K)
  have a := degree_count G h (H \ K)
  have b := degree_count G h (H \ K)ᶜ
  rw [cut_symm] at b
  have ord := l.order
  have j := l.second
  have v := l.edges₂
  have large : Fintype.card V = 18 := by
    by_contra bad
    have t := l.max₀ (H \ K)ᶜ (by omega)
    omega
  have s : K ⊆ (H \ K)ᶜ := fun _ hz => mem_compl.mpr fun t => (mem_sdiff.mp t).2 hz
  apply low_four_false G h hn n l jc je (by omega) (by omega) s kc _ k
  intro z hz
  have t := inside_add G h z (H \ K)
  have u := inside_split G sub z
  rw [d z hz,k z hz] at u
  omega

structure ThirdView (H R B L : Finset V) : Prop where
  rc : 2 ≤ R.card
  bc : B.card = R.card
  lc : L.card + B.card + R.card = 12
  rs : R ⊆ H
  bs : B ⊆ H \ R
  ls : L = (H \ R) \ B
  rd : ∀ r ∈ R, inside G H r = 5
  bd : ∀ b ∈ B, inside G H b = 7
  ld : ∀ a ∈ L, inside G H a = 6
  join : ∀ r ∈ R, ∀ b ∈ B, G.Adj r b
  ind : ∀ r ∈ R, ∀ s ∈ R, ¬ G.Adj r s
  privateChild : ∀ a ∈ L, inside G R a ≤ 1
  siblings : ∀ r ∈ R, ∀ a ∈ L, ∀ b ∈ L, G.Adj r a → G.Adj r b → ¬ G.Adj a b
  mate : 3 ≤ R.card → ∀ b ∈ B, 0 < inside G B b
  support : ∀ a ∈ L, ∀ b ∈ L, G.Adj a b → ∀ r ∈ R, ∀ s ∈ R,
    G.Adj r a → G.Adj s b → ∃ w ∈ B, G.Adj a w ∧ G.Adj b w

lemma third_view (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J H : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12)
    (he : twice G H = 72) (rc : 2 ≤ (roots G H).card) :
    ∃ B L, ThirdView G H (roots G H) B L := by
  let R := roots G H
  let B := (H \ R).filter (fun x => inside G H x = 7)
  let L := (H \ R) \ B
  change 2 ≤ R.card at rc
  have rs : R ⊆ H := filter_subset _ _
  have bs : B ⊆ H \ R := filter_subset _ _
  have bh : B ⊆ H := fun _ hx => (mem_sdiff.mp (bs hx)).1
  have lh : L ⊆ H := fun _ hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have rd : ∀ r ∈ R, inside G H r = 5 := fun _ hr => (mem_filter.mp hr).2
  have bd : ∀ b ∈ B, inside G H b = 7 := fun _ hb => (mem_filter.mp hb).2
  have del : ∀ r ∈ R, ∃ X Y, Layers G X Y (H.erase r) ∧
      ∀ x ∈ H.erase r, inside G (H.erase r) x ≤ 6 := by
    intro r hr
    obtain ⟨c,e⟩ := delete_data G (rs hr)
    have d := rd r hr
    obtain ⟨X,Y,ll⟩ := any_second G h hn n l jc je (T := H.erase r) (by omega) (by omega)
    have six := (eleven_four G h hn n ll (by omega) (by omega)).2
    refine ⟨X,Y,ll,?_⟩
    intro x hx
    by_cases t : inside G (H.erase r) x = 5
    · omega
    · exact (six x (mem_sdiff.mpr ⟨hx,fun z => t (mem_filter.mp z).2⟩)).le
  have ind : ∀ r ∈ R, ∀ s ∈ R, ¬ G.Adj r s := by
    intro r hr s hs adj
    obtain ⟨X,Y,ll,_⟩ := del r hr
    have a := ll.deg₂ s (mem_erase.mpr ⟨adj.ne.symm,rs hs⟩)
    have d := inside_erase G (rs hr) s
    rw [if_pos adj,rd s hs] at d
    omega
  have join : ∀ r ∈ R, ∀ b ∈ B, G.Adj r b := by
    intro r hr b hb
    obtain ⟨X,Y,ll,up⟩ := del r hr
    have ne : b ≠ r := fun eq => (mem_sdiff.mp (bs hb)).2 (eq.symm ▸ hr)
    have a := up b (mem_erase.mpr ⟨ne,bh hb⟩)
    have d := inside_erase G (rs hr) b
    rw [bd b hb] at d
    by_contra bad
    rw [if_neg bad] at d
    omega
  have ld : ∀ a ∈ L, inside G H a = 6 := by
    intro a ha
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨X,Y,ll,up⟩ := del r hr
    obtain ⟨ar,ab⟩ := mem_sdiff.mp ha
    have five : inside G H a ≠ 5 := fun z => (mem_sdiff.mp ar).2 (mem_filter.mpr ⟨lh ha,z⟩)
    have seven : inside G H a ≠ 7 := fun z => ab (mem_filter.mpr ⟨ar,z⟩)
    have ne : a ≠ r := fun eq => (mem_sdiff.mp ar).2 (eq.symm ▸ hr)
    have am : a ∈ H.erase r := mem_erase.mpr ⟨ne,lh ha⟩
    have low := ll.deg₂ a am
    have high := up a am
    have d := inside_erase G (rs hr) a
    split at d <;> omega
  have lc : L.card + B.card + R.card = 12 := by
    have c := card_le_card bs
    have d := card_le_card rs
    unfold L
    rw [card_sdiff_of_subset bs,card_sdiff_of_subset rs]
    rw [card_sdiff_of_subset rs] at c
    omega
  have bc : B.card = R.card := by
    have u := sum_sdiff (f := inside G H) rs
    have v := sum_sdiff (f := inside G H) bs
    change (∑ x ∈ H \ R, inside G H x) + (∑ x ∈ R, inside G H x) = twice G H at u
    rw [sum_congr rfl rd,sum_const,smul_eq_mul] at u
    rw [sum_congr rfl ld,sum_congr rfl bd,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at v
    omega
  have rem : ∀ r ∈ R, ∀ s ∈ R, s ≠ r → s ∈ roots G (H.erase r) := by
    intro r hr s hs ne
    have d := inside_erase G (rs hr) s
    rw [if_neg (ind r hr s hs),rd s hs,zero_add] at d
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,rs hs⟩,d.symm⟩
  have kid : ∀ r ∈ R, ∀ a ∈ L, G.Adj r a → a ∈ roots G (H.erase r) := by
    intro r hr a ha adj
    have d := inside_erase G (rs hr) a
    rw [if_pos adj,ld a ha] at d
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.ne.symm,lh ha⟩,by omega⟩
  have priv : ∀ a ∈ L, inside G R a ≤ 1 := by
    intro a ha
    by_contra! t
    obtain ⟨r,rk,s,sk,ne⟩ := two_in (show 2 ≤ (links G R a).card by rw [link_card];omega)
    obtain ⟨hr,ar⟩ := mem_filter.mp rk
    obtain ⟨hs,as'⟩ := mem_filter.mp sk
    obtain ⟨X,Y,ll,_⟩ := del r hr
    obtain ⟨aj,da⟩ := mem_filter.mp (kid r hr a ha ar.symm)
    obtain ⟨sj,ds⟩ := mem_filter.mp (rem r hr s hs ne)
    exact ll.independent a aj s sj da ds as'
  have sib : ∀ r ∈ R, ∀ a ∈ L, ∀ b ∈ L, G.Adj r a → G.Adj r b → ¬ G.Adj a b := by
    intro r hr a ha b hb ra rb
    obtain ⟨X,Y,ll,_⟩ := del r hr
    obtain ⟨aj,da⟩ := mem_filter.mp (kid r hr a ha ra)
    obtain ⟨bj,db⟩ := mem_filter.mp (kid r hr b hb rb)
    exact ll.independent a aj b bj da db
  refine ⟨B,L,rc,bc,lc,rs,bs,rfl,rd,bd,ld,join,ind,priv,sib,?_,?_⟩
  · intro hi b hb
    change 3 ≤ R.card at hi
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨s,sm,t,tm,ne⟩ := two_in (show 2 ≤ (R.erase r).card by rw [card_erase_of_mem hr];omega)
    obtain ⟨sr,hs⟩ := mem_erase.mp sm
    obtain ⟨tr,ht⟩ := mem_erase.mp tm
    obtain ⟨X,Y,ll,_⟩ := del r hr
    have d := inside_erase G (rs hr) b
    rw [bd b hb,if_pos (join r hr b hb)] at d
    obtain ⟨y,yj,dy,sy,ty,by'⟩ := pair_witness G h hn n ll (rem r hr s hs sr)
      (rem r hr t ht tr) ne (mem_erase.mpr ⟨(join r hr b hb).ne.symm,bh hb⟩)
      (by omega) (join s hs b hb) (join t ht b hb).symm
    have yh := (mem_erase.mp yj).2
    have yr : y ∈ H \ R := mem_sdiff.mpr ⟨yh,fun z => ind s hs y z sy⟩
    have yb : y ∈ B := by
      by_contra bad
      have yl : y ∈ L := mem_sdiff.mpr ⟨yr,bad⟩
      exact ne (adjacent_unique G (priv y yl) ht hs ty.symm sy.symm)
    exact (inside_pos G).mpr ⟨y,yb,by'⟩
  · intro a ha b hb ab r hr s hs ra sb
    have ne : s ≠ r := by
      intro eq
      subst s
      exact sib r hr a ha b hb ra sb ab
    obtain ⟨X,Y,ll,_⟩ := del r hr
    have rb : ¬ G.Adj r b := fun z => sib r hr a ha b hb ra z ab
    have d := inside_erase G (rs hr) b
    rw [ld b hb,if_neg rb,zero_add] at d
    have na : s ≠ a := fun eq => (mem_sdiff.mp (mem_sdiff.mp ha).1).2 (eq ▸ hs)
    have nr : b ≠ r := fun eq => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (eq.symm ▸ hr)
    obtain ⟨y,yj,dy,ay,sy,by'⟩ := pair_witness G h hn n ll (kid r hr a ha ra)
      (rem r hr s hs ne) na (mem_erase.mpr ⟨nr,lh hb⟩) d.symm ab sb.symm
    have yh := (mem_erase.mp yj).2
    have yr : y ∈ H \ R := mem_sdiff.mpr ⟨yh,fun z => ind s hs y z sy⟩
    have yb : y ∈ B := by
      by_contra bad
      exact sib s hs b hb y (mem_sdiff.mpr ⟨yr,bad⟩) sb sy by'
    exact ⟨y,yb,ay,by'⟩

lemma third_three (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {H R B L : Finset V} (v : ThirdView G H R B L) :
    3 ≤ R.card → R.card = 3 := by
  intro rc
  have bc := v.bc
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
  have max : R.card ≤ 5 := by
    have a := inside_mono G (show B ⊆ H from fun _ hb => (mem_sdiff.mp (v.bs hb)).1) r
    rw [complete_links G v.join r hr,v.rd r hr] at a
    omega
  by_contra bad
  have dis : Disjoint R B := disjoint_left.mpr fun _ u w => (mem_sdiff.mp (v.bs w)).2 u
  have sz : (R ∪ B).card = R.card + R.card := by rw [card_union_of_disjoint dis,bc]
  have inv : ∀ b ∈ B, ∀ a ∈ R, G.Adj b a := fun b hb a ha => (v.join a ha b hb).symm
  have lower : ∀ x ∈ R, R.card ≤ inside G (R ∪ B) x := by
    intro x hx
    have a := inside_mono G (show B ⊆ R ∪ B from fun _ h' => mem_union.mpr (.inr h')) x
    rw [complete_links G v.join x hx,bc] at a
    exact a
  have upper : ∀ x ∈ B, R.card + 1 ≤ inside G (R ∪ B) x := by
    intro x hx
    have a := complete_links G inv x hx
    have b := v.mate rc x hx
    unfold inside at a b ⊢
    rw [sum_union dis]
    omega
  have c : Core G (R ∪ B) := by
    refine ⟨card_pos.mp (by omega),?_⟩
    intro x hx
    rcases mem_union.mp hx with u|w
    · exact le_trans (by omega) (lower x u)
    · exact le_trans (by omega) (upper x w)
  have bound := core_cap G h hn (R ∪ B) ⟨_,Subset.rfl,c⟩ (by rw [card_compl];omega)
  have t := add_le_add (sum_le_sum lower) (sum_le_sum upper)
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,bc,← sum_union dis] at t
  unfold twice at bound
  rcases (show R.card = 4 ∨ R.card = 5 by omega) with e|e <;> rw [e] at t <;> omega

lemma third_impossible {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H R B L : Finset V} (v : ThirdView G H R B L) (rc : R.card = 3) :
    False := by
  have bc : B.card = 3 := v.bc.trans rc
  have lc : L.card = 6 := by have := v.lc; omega
  have splitD : ∀ x, inside G H x = inside G L x + inside G B x + inside G R x := by
    intro x
    rw [v.ls,inside_split G v.rs x,inside_split G v.bs x]
  have br : ∀ b ∈ B, inside G L b ≤ 3 := by
    intro b hb
    have a := complete_links G (X := B) (Y := R)
      (fun b hb r hr => (v.join r hr b hb).symm) b hb
    have d := splitD b
    have e := v.bd b hb
    have f := v.mate rc.ge b hb
    omega
  have rl : ∀ r ∈ R, inside G L r = 2 := by
    intro r hr
    have a := complete_links G v.join r hr
    have d := splitD r
    have e := v.rd r hr
    have f : inside G R r = 0 := by
      by_contra! bad
      obtain ⟨x,hx,rx⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact v.ind r hr x hx rx
    omega
  have parent : ∀ a ∈ L, ∃ r ∈ R, G.Adj r a := by
    intro a ha
    have total := cross_sum G L R
    rw [sum_congr rfl rl,sum_const,smul_eq_mul] at total
    have e := sum_erase_add L (inside G R) ha
    have bound : (∑ x ∈ L.erase a, inside G R x) ≤ ∑ _x ∈ L.erase a, 1 :=
      sum_le_sum fun x hx => v.privateChild x (mem_erase.mp hx).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha] at bound
    obtain ⟨r,hr,ar⟩ := (inside_pos G).mp (show 0 < inside G R a by omega)
    exact ⟨r,hr,ar.symm⟩
  have light : ∃ a ∈ L, inside G B a ≤ 1 := by
    by_contra! bad
    have low : (∑ _x ∈ L, 2) ≤ ∑ x ∈ L, inside G B x :=
      sum_le_sum fun x hx => bad x hx
    have up := sum_le_sum br
    rw [sum_const,smul_eq_mul,cross_sum] at low
    rw [sum_const,smul_eq_mul] at up
    omega
  obtain ⟨a,ha,ad⟩ := light
  obtain ⟨r,hr,ra⟩ := parent a ha
  have four : 4 ≤ inside G L a := by
    have := splitD a
    have d := v.ld a ha
    have f := v.privateChild a ha
    omega
  have all : ∀ b ∈ links G L a, ∃ w ∈ B, G.Adj a w ∧ G.Adj b w := by
    intro b hb
    obtain ⟨bl,ab⟩ := mem_filter.mp hb
    obtain ⟨s,hs,sb⟩ := parent b bl
    exact v.support a ha b bl ab r hr s hs ra sb
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (links G L a).card by rw [link_card];omega)
  obtain ⟨w,hw,aw,_⟩ := all b hb
  have sub : links G L a ⊆ links G L w := by
    intro x hx
    obtain ⟨y,hy,ay,xy⟩ := all x hx
    have eq := adjacent_unique G ad hy hw ay aw
    subst y
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,xy.symm⟩
  have t := card_le_card sub
  rw [link_card,link_card] at t
  have := br w hw
  omega

lemma twelve_two (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J H : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12)
    (he : twice G H = 72) : (roots G H).card ≤ 2 := by
  by_contra! bad
  obtain ⟨B,L,v⟩ := third_view G h hn (by omega) l jc je hc he (by omega)
  exact third_impossible G v (third_three G h hn n v bad)

structure Wing (A D B M : Finset V) : Prop where
  ac : A.card = 3
  dc : D.card = 3
  bc : B.card = 2
  mc : M.card = 2
  splitD : ∀ a ∈ A, inside G M a + inside G D a + inside G B a = 5
  limit : ∀ z ∈ B ∪ D, inside G A z ≤ 2
  support : ∀ a ∈ A, ∀ d ∈ D, G.Adj a d → ∃ w ∈ B, G.Adj a w ∧ G.Adj d w
  witness : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → ∀ m ∈ M, G.Adj a m → G.Adj b m →
    ∃ z ∈ B ∪ D ∪ M, G.Adj m z ∧ G.Adj a z ∧ G.Adj b z

lemma wing_card {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H R B L : Finset V} (v : ThirdView G H R B L) (bc : B.card = 2)
    {x : V} (hx : x ∈ R) : (links G L x).card = 3 := by
  have dz : inside G R x = 0 := by
    by_contra bad
    obtain ⟨y,hy,xy⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
    exact v.ind x hx y hy xy
  have d := v.rd x hx
  rw [inside_split G v.rs x,inside_split G v.bs x,← v.ls,complete_links G v.join x hx] at d
  rw [link_card]
  omega

lemma wing_disj {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H R B L : Finset V} (v : ThirdView G H R B L)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (ne : y ≠ x) :
    Disjoint (links G L x) (links G L y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨zl,xz⟩ := mem_filter.mp hz
  exact ne (adjacent_unique G (v.privateChild z zl) hy hx (mem_filter.mp hz').2.symm xz.symm)

lemma make_wing (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V)
    (nu : ∀ {X Y T : Finset V}, Layers G X Y T → T.card = 11 → twice G T = 62 →
      ∀ z ∈ T \ roots G T, inside G (roots G T) z ≤ 3)
    {P U J H R B L M : Finset V} (l : Layers G P U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12) (he : twice G H = 72)
    (v : ThirdView G H R B L) (rc : R.card = 2) {x y : V} (hx : x ∈ R)
    (hy : y ∈ R) (ne : y ≠ x) (me : M = (L \ links G L x) \ links G L y) :
    Wing G (links G L x) (links G L y) B M := by
  let A := links G L x
  let D := links G L y
  let T := H.erase x
  change M = (L \ A) \ D at me
  have bc := v.bc.trans rc
  have ac : A.card = 3 := wing_card G v bc hx
  have dc : D.card = 3 := wing_card G v bc hy
  have dis : Disjoint A D := wing_disj G v hx hy ne
  have al : A ⊆ L := filter_subset _ _
  have dl : D ⊆ L := filter_subset _ _
  have da : D ⊆ L \ A := fun _ hd => mem_sdiff.mpr ⟨dl hd,fun ha => disjoint_left.mp dis ha hd⟩
  have mc : M.card = 2 := by
    have lc := v.lc
    rw [me,card_sdiff_of_subset da,card_sdiff_of_subset al]
    omega
  have ll : L ⊆ H \ R := by rw [v.ls]; exact sdiff_subset
  have rem : H \ R ⊆ T := fun z hz =>
    mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hz).2 (eq.symm ▸ hx),(mem_sdiff.mp hz).1⟩
  have xt := v.rs hx
  have rd := v.rd x hx
  obtain ⟨c,e⟩ := delete_data G xt
  have tc : T.card = 11 := by unfold T; omega
  have te : twice G T = 62 := by unfold T; omega
  obtain ⟨X,Y,ly⟩ := any_second G h hn n l jc je tc te
  obtain ⟨fc,six⟩ := eleven_four G h hn n ly tc te
  have yt : y ∈ roots G T := by
    have d := inside_erase G xt y
    rw [if_neg (v.ind x hx y hy),zero_add,v.rd y hy] at d
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,v.rs hy⟩,d.symm⟩
  have at' : A ⊆ roots G T := by
    intro a ha
    have d := inside_erase G xt a
    rw [if_pos (mem_filter.mp ha).2,v.ld a (al ha)] at d
    exact mem_filter.mpr ⟨rem (ll (al ha)),by unfold T; omega⟩
  have yn : y ∉ A := fun ha => (mem_sdiff.mp (ll (al ha))).2 hy
  have rt : insert y A = roots G T := by
    apply eq_of_subset_of_card_le (insert_subset yt at')
    rw [card_insert_of_notMem yn,ac,fc]
  have bh : ∀ z ∈ B ∪ D, z ∈ H \ R ∧ G.Adj y z := by
    intro z hz
    rcases mem_union.mp hz with hb|hd
    · exact ⟨v.bs hb,v.join y hy z hb⟩
    · exact ⟨ll (dl hd),(mem_filter.mp hd).2⟩
  refine ⟨ac,dc,bc,mc,?_,?_,?_,?_⟩
  · intro a ha
    have ax := (mem_filter.mp ha).2
    have ar := v.privateChild a (al ha)
    have ap := (inside_pos G).mpr (show ∃ r ∈ R, G.Adj a r from ⟨x,hx,ax.symm⟩)
    have aa : inside G A a = 0 := by
      by_contra bad
      obtain ⟨b,hb,ab⟩ := (inside_pos G).mp (Nat.pos_of_ne_zero bad)
      exact v.siblings x hx a (al ha) b (al hb) ax (mem_filter.mp hb).2 ab
    have d := v.ld a (al ha)
    rw [inside_split G v.rs a,inside_split G v.bs a,← v.ls,inside_split G al a,
      inside_split G da a,← me,aa] at d
    change inside G M a + inside G D a + inside G B a = 5
    omega
  · intro z hz
    obtain ⟨zr,yz⟩ := bh z hz
    have zn : z ∉ roots G T := by
      intro a
      exact ly.independent y (mem_filter.mp yt).1 z (rem zr) (mem_filter.mp yt).2 (mem_filter.mp a).2 yz
    have up := nu ly tc te z (mem_sdiff.mpr ⟨rem zr,zn⟩)
    rw [← rt,inside,sum_insert yn,if_pos yz.symm] at up
    change inside G A z ≤ 2
    unfold inside
    omega
  · intro a ha d hd ad
    exact v.support a (al ha) d (dl hd) ad x hx y hy (mem_filter.mp ha).2 (mem_filter.mp hd).2
  · intro a ha b hb ba m hm am bm
    have ms : m ∈ L \ A := (mem_sdiff.mp (me ▸ hm : m ∈ (L \ A) \ D)).1
    have mt := rem (ll (mem_sdiff.mp ms).1)
    have md : inside G T m = 6 := by
      apply six m (mem_sdiff.mpr ⟨mt,?_⟩)
      intro t
      rw [← rt] at t
      rcases mem_insert.mp t with eq|ma
      · exact (mem_sdiff.mp (ll (mem_sdiff.mp ms).1)).2 (eq.symm ▸ hy)
      · exact (mem_sdiff.mp ms).2 ma
    obtain ⟨z,zt,dz,az,bz,mz⟩ := pair_witness G h hn n ly (at' ha) (at' hb) ba mt md am bm.symm
    refine ⟨z,?_,mz,az,bz⟩
    have zh := (mem_erase.mp zt).2
    have zr : z ∉ R := by
      intro hr
      have d := inside_erase G xt z
      rw [v.rd z hr] at d
      unfold T at dz
      omega
    have za : z ∉ A := by
      intro t
      have d : inside G T z = 5 := (mem_filter.mp (at' t)).2
      omega
    by_cases zb : z ∈ B
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl zb)))
    by_cases zd : z ∈ D
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr zd)))
    have zl : z ∈ L := by rw [v.ls]; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zh,zr⟩,zb⟩
    exact mem_union.mpr (.inr (me.symm ▸ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zl,za⟩,zd⟩ :
      z ∈ (L \ A) \ D)))

lemma wing_miss {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M : Finset V} (v : Wing G A D B M) {k : V} (hk : k ∈ B) :
    ∃ a ∈ A, ¬ G.Adj a k := by
  by_contra! bad
  have d := v.limit k (mem_union.mpr (.inl hk))
  rw [inside_universal G bad,v.ac] at d
  omega

lemma wing_only {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M : Finset V} (v : Wing G A D B M) (u : Wing G D A B M)
    {h k a : V} (hh : h ∈ B) (hk : k ∈ B) (ne : k ≠ h)
    (ha : a ∈ A) (na : ¬ G.Adj a k) :
    G.Adj a h ∧ inside G D a = 2 ∧ (∀ m ∈ M, G.Adj a m) ∧
    (∀ d ∈ D, G.Adj a d ↔ G.Adj d h) := by
  have d := v.splitD a ha
  have p := u.limit a (mem_union.mpr (.inr ha))
  have q := inside_card G M a
  have z := v.mc
  have s : inside G B a ≠ 2 := fun t => na (all_links G (t.trans v.bc.symm) k hk)
  have t := inside_card G B a
  rw [v.bc] at t
  have ah : ∀ w ∈ B, G.Adj a w → w = h := by
    intro w hw aw
    exact card_two_unique v.bc.le hk hh ne.symm hw (fun eq => na (eq ▸ aw)) |>.symm
  obtain ⟨w,hw,aw⟩ := (inside_pos G).mp (show 0 < inside G B a by omega)
  refine ⟨(ah w hw aw) ▸ aw,by omega,all_links G (show inside G M a = M.card by omega),?_⟩
  have sub : links G D a ⊆ links G D h := by
    intro x hx
    obtain ⟨xd,ax⟩ := mem_filter.mp hx
    obtain ⟨b,hb,ab,xb⟩ := v.support a ha x xd ax
    exact mem_filter.mpr ⟨xd,(ah b hb ab) ▸ xb.symm⟩
  have eq : links G D a = links G D h := by
    apply eq_of_subset_of_card_le sub
    rw [link_card,link_card]
    have := u.limit h (mem_union.mpr (.inl hh))
    omega
  intro x hx
  constructor
  · intro ax
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨hx,ax⟩))).2.symm
  · intro xh
    have b : x ∈ links G D h := mem_filter.mpr ⟨hx,xh.symm⟩
    rw [← eq] at b
    exact (mem_filter.mp b).2

lemma wing_edge {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M : Finset V} (v : Wing G A D B M) (u : Wing G D A B M) :
    ∃ m ∈ M, ∃ n ∈ M, G.Adj m n := by
  by_contra bad
  obtain ⟨h,hh,k,hk,ne⟩ := two_in v.bc.ge
  obtain ⟨a,ha,na⟩ := wing_miss G v hk
  obtain ⟨b,hb,nb⟩ := wing_miss G v hh
  obtain ⟨d,hd,nd⟩ := wing_miss G u hk
  obtain ⟨ah,da,am,ae⟩ := wing_only G v u hh hk ne ha na
  obtain ⟨bk,db,bm,be⟩ := wing_only G v u hk hh ne.symm hb nb
  obtain ⟨dh,_,_,_⟩ := wing_only G u v hh hk ne hd nd
  have ba : b ≠ a := fun eq => na (eq ▸ bk)
  have w : ∀ m ∈ M, ∃ z ∈ D, G.Adj m z ∧ G.Adj a z ∧ G.Adj b z := by
    intro m hm
    obtain ⟨z,hz,mz,az,bz⟩ := v.witness a ha b hb ba m hm (am m hm) (bm m hm)
    refine ⟨z,?_,mz,az,bz⟩
    rcases mem_union.mp hz with t|t
    · rcases mem_union.mp t with zb|zd
      · have eq := card_two_unique v.bc.le hk hh ne.symm zb (fun e => na (e ▸ az))
        exact False.elim (nb (eq.symm ▸ bz))
      · exact zd
    · exact False.elim (bad ⟨m,hm,z,t,mz⟩)
  obtain ⟨m,hm,n,hn,nm⟩ := two_in v.mc.ge
  obtain ⟨x,hx,mx,ax,bx⟩ := w m hm
  obtain ⟨y,hy,ny,ay,by'⟩ := w n hn
  have xd : x ≠ d := fun e => nd (e ▸ (be x hx).mp bx)
  have yd : y ≠ d := fun e => nd (e ▸ (be y hy).mp by')
  have ad := (ae d hd).mpr dh
  have xy : x = y := card_two_unique (show (links G D a).card ≤ 2 by rw [link_card,da])
    (mem_filter.mpr ⟨hd,ad⟩) (mem_filter.mpr ⟨hx,ax⟩) xd (mem_filter.mpr ⟨hy,ay⟩) yd
  subst y
  have t := u.splitD x hx
  have xa : 1 < inside G A x := by
    by_contra! le
    exact ba (adjacent_unique G le hb ha bx.symm ax.symm)
  have xb : 1 < inside G B x := by
    by_contra! le
    exact ne (adjacent_unique G le hk hh ((be x hx).mp bx) ((ae x hx).mp ax))
  exact nm (adjacent_unique G (show inside G M x ≤ 1 by omega) hn hm ny.symm mx.symm)

lemma wing_clique {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A D B M L : Finset V} (v : Wing G A D B M)
    (u : Wing G D A B M) (al : A ⊆ L) (dl : D ⊆ L) (dis : Disjoint A D)
    (me : M = (L \ A) \ D) :
    ∃ K ⊆ L, K.card = 4 ∧ ∀ z ∈ K, inside G K z = 3 := by
  obtain ⟨h,hh,k,hk,ne⟩ := two_in v.bc.ge
  obtain ⟨a,ha,na⟩ := wing_miss G v hk
  obtain ⟨d,hd,nd⟩ := wing_miss G u hk
  obtain ⟨_,_,am,ae⟩ := wing_only G v u hh hk ne ha na
  obtain ⟨dh,_,dm,_⟩ := wing_only G u v hh hk ne hd nd
  have ad := (ae d hd).mpr dh
  obtain ⟨m,hm,n,hn,mn⟩ := wing_edge G v u
  have ml : M ⊆ L := fun z hz => (mem_sdiff.mp (mem_sdiff.mp
    (me ▸ hz : z ∈ (L \ A) \ D)).1).1
  have dne : d ∉ M := fun t => (mem_sdiff.mp (me ▸ t : d ∈ (L \ A) \ D)).2 hd
  have ane : a ∉ insert d M := by
    intro t
    rcases mem_insert.mp t with e|t
    · exact disjoint_left.mp dis ha (e.symm ▸ hd)
    · exact (mem_sdiff.mp (mem_sdiff.mp (me ▸ t : a ∈ (L \ A) \ D)).1).2 ha
  have inner : ∀ z ∈ M, inside G M z = 1 := by
    intro z hz
    have lower : 0 < inside G M z := by
      apply (inside_pos G).mpr
      by_cases e : z = m
      · exact ⟨n,hn,e.symm ▸ mn⟩
      have eq := card_two_unique v.mc.le hm hn mn.ne.symm hz e
      exact ⟨m,hm,eq ▸ mn.symm⟩
    have t := inside_erase G hz z
    simp at t
    have b := inside_card G (M.erase z) z
    rw [card_erase_of_mem hz,v.mc] at b
    omega
  refine ⟨insert a (insert d M),insert_subset (al ha) (insert_subset (dl hd) ml),?_,?_⟩
  · rw [card_insert_of_notMem ane,card_insert_of_notMem dne,v.mc]
  intro z hz
  have de : inside G (insert a (insert d M)) z = (if G.Adj z a then 1 else 0) +
      ((if G.Adj z d then 1 else 0) + inside G M z) := by
    rw [inside,sum_insert ane,sum_insert dne]
    rfl
  rw [de]
  rcases mem_insert.mp hz with e|t
  · subst z
    have f := inside_universal G (S := M) (x := a) (fun y hy => (am y hy).symm)
    simp [ad,f,v.mc]
  rcases mem_insert.mp t with e|t
  · subst z
    have f := inside_universal G (S := M) (x := d) (fun y hy => (dm y hy).symm)
    simp [ad.symm,f,v.mc]
  rw [if_pos (am z t).symm,if_pos (dm z t).symm,inner z t]

lemma twelve_one (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J H : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62) (hc : H.card = 12) (he : twice G H = 72)
    (nu : ∀ {X Y T : Finset V}, Layers G X Y T → T.card = 11 → twice G T = 62 →
      ∀ z ∈ T \ roots G T, inside G (roots G T) z ≤ 3)
    (nk : ∀ K : Finset V, K ⊆ H → K.card = 4 → (∀ z ∈ K, inside G H z = 6) →
      (∀ z ∈ K, inside G K z = 3) → False) :
    (roots G H).card ≤ 1 := by
  by_contra! bad
  have rc : (roots G H).card = 2 := le_antisymm (twelve_two G h hn n l jc je hc he) bad
  obtain ⟨B,L,v⟩ := third_view G h hn (by omega) l jc je hc he bad
  obtain ⟨x,hx,y,hy,ne⟩ := two_in rc.ge
  let M := (L \ links G L x) \ links G L y
  have me : M = (L \ links G L y) \ links G L x := by
    ext z
    simp only [M,mem_sdiff]
    exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩
  have w := make_wing G h hn (by omega) nu l jc je hc he v rc hx hy ne (M := M) rfl
  have u := make_wing G h hn (by omega) nu l jc je hc he v rc hy hx ne.symm me
  obtain ⟨K,kl,kc,kd⟩ := wing_clique G w u (filter_subset _ _) (filter_subset _ _)
    (wing_disj G v hx hy ne) rfl
  have lh : L ⊆ H := by
    rw [v.ls]
    exact fun z hz => (mem_sdiff.mp (mem_sdiff.mp hz).1).1
  exact nk K (Subset.trans kl lh) kc (fun z hz => v.ld z (kl hz)) kd

lemma at_most_one_root (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 17 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    (jc : J.card = 11) (je : twice G J = 62)
    (H : Finset V) (hc : H.card = 12) (he : twice G H = 72) : (roots G H).card ≤ 1 := by
  apply twelve_one G h hn n l jc je hc he
  · intro X Y T lt tc te
    exact nonuniversal G h hn (by omega) lt tc te
  · exact light_four_false G h hn n l jc je hc he

lemma seven_dense {R B : Finset V} (p : FourBySeven G R B)
    {D : Finset V} (sub : D ⊆ B) (size : 2 ≤ D.card) :
    ∃ x ∈ D, inside G R x = 3 := by
  by_contra! bad
  have a : ∀ x ∈ D, inside G R x ≤ 2 := by
    intro x hx
    have := no_full G p x (sub hx)
    have := bad x hx
    omega
  have b := sum_le_sum a
  rw [sum_const,smul_eq_mul] at b
  have c := (seven_bounds G p D sub).2.1
  unfold across at c
  omega

theorem eighteen_counts (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 18) {A U J : Finset V} (l : Layers G A U J) :
    twice G A = 42 ∧ twice G U = 52 ∧ twice G J = 62 ∧
    ∀ H : Finset V, H.card = 12 → twice G H = 72 → (roots G H).card ≤ 1 := by
  have a := l.order
  have b := l.second
  have c := l.edges₁
  have d := l.edges₂
  have e := small_edges G h hn (by omega) (by omega) l
  exact ⟨by omega,by omega,by omega,at_most_one_root G h hn (by omega) l (by omega) (by omega)⟩

lemma pair_missing {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} (p : FourBySeven G R B) {r : V} (hr : r ∈ R) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ∀ z ∈ B, (¬ G.Adj r z ↔ z = x ∨ z = y) := by
  let M := B \ links G B r
  have sub : links G B r ⊆ B := filter_subset _ _
  have sz : M.card = 2 := by
    unfold M;rw [card_sdiff_of_subset sub,link_card,p.roots _ hr,p.bc]
  obtain ⟨x,hx,y,hy,yx⟩ := two_in sz.ge
  have aux : ∀ z ∈ B, ¬ G.Adj r z ↔ z ∈ M := by
    intro z hz
    exact ⟨fun out => mem_sdiff.mpr ⟨hz,fun t => out (mem_filter.mp t).2⟩,
      fun a b => (mem_sdiff.mp a).2 (mem_filter.mpr ⟨hz,b⟩)⟩
  refine ⟨x,(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).1,yx.symm,?_⟩
  intro z hz
  rw [aux z hz]
  exact ⟨fun h => or_iff_not_imp_left.mpr (fun ne =>
    card_two_unique sz.le hx h ne hy yx),fun h => h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩

lemma defect_point {R B : Finset V} (p : FourBySeven G R B) :
    ∃ w ∈ B, inside G R w = 2 ∧ ∀ x ∈ B, x ≠ w → inside G R x = 3 := by
  have exist : ∃ w ∈ B, inside G R w ≤ 2 := by
    by_contra! bad
    have lo : ∀ w ∈ B, 3 ≤ inside G R w := fun _ a => bad _ a
    have d := sum_le_sum lo
    rw [sum_const,smul_eq_mul,p.bc,cross_sum G B R,sum_congr rfl p.roots,
        sum_const,smul_eq_mul,p.rc] at d
    omega
  obtain ⟨w,wb,low⟩ := exist
  have e := sum_erase_add B (inside G R) wb
  rw [cross_sum G B R,sum_congr rfl p.roots,sum_const,smul_eq_mul,p.rc] at e
  have b := sum_le_sum (show ∀ y ∈ B.erase w, inside G R y ≤ 3 from
    fun _ hy => no_full G p _ (mem_erase.mp hy).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem wb,p.bc] at b
  refine ⟨w,wb,by omega,?_⟩
  intro x xb xw
  obtain ⟨z,hz,d⟩ := seven_dense G p
    (show ({x,w} : Finset V) ⊆ B by intro v hv; simp at hv;grind) (by simp [xw])
  simp at hz
  grind

structure Labels (R B : Finset V) (r s t u z a b c d e f : V) : Prop where
  p : FourBySeven G R B
  ro : R = {r,s,t,u}
  bo : B = {z,a,b,c,d,e,f}
  rnd : [r,s,t,u].Nodup
  bnd : [z,a,b,c,d,e,f].Nodup
  rm : ∀ v ∈ B, (¬ G.Adj r v ↔ v = z ∨ v = a)
  sm : ∀ v ∈ B, (¬ G.Adj s v ↔ v = z ∨ v = b)
  tm : ∀ v ∈ B, (¬ G.Adj t v ↔ v = c ∨ v = d)
  um : ∀ v ∈ B, (¬ G.Adj u v ↔ v = e ∨ v = f)

lemma pick_labels {R B : Finset V} (p : FourBySeven G R B) :
    ∃ r s t u z a b c d e f, Labels G R B r s t u z a b c d e f := by
  obtain ⟨z,zb,dz,rest⟩ := defect_point G p
  have m : (R \ links G R z).card = 2 := by
    rw [card_sdiff_of_subset (show links G R z ⊆ R from filter_subset _ _),link_card,p.rc,dz]
  obtain ⟨r,rm,s,sm,sr⟩ := two_in m.ge
  obtain ⟨t,tm,u,um,ut⟩ := two_in (S := links G R z) (by rw [link_card,dz])
  obtain ⟨rr,rn⟩ := mem_sdiff.mp rm
  obtain ⟨rs,sn⟩ := mem_sdiff.mp sm
  obtain ⟨rt,zt⟩ := mem_filter.mp tm
  obtain ⟨ru,zu⟩ := mem_filter.mp um
  have nr : ¬ G.Adj r z := fun e => rn (mem_filter.mpr ⟨rr,e.symm⟩)
  have ns : ¬ G.Adj s z := fun e => sn (mem_filter.mpr ⟨rs,e.symm⟩)
  have tr : t ≠ r := fun eq => rn (eq ▸ tm)
  have ts : t ≠ s := fun eq => sn (eq ▸ tm)
  have ur : u ≠ r := fun eq => rn (eq ▸ um)
  have us : u ≠ s := fun eq => sn (eq ▸ um)
  have nd : [r,s,t,u].Nodup := by simp;grind
  have ro : R = {r,s,t,u} := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv; simp at hv;grind
    · rw [p.rc]
      simp [sr.symm,tr.symm,ts.symm,ur.symm,us.symm,ut.symm]
  have anchored : ∀ i ∈ R, ¬ G.Adj i z → ∃ x ∈ B, x ≠ z ∧
      ∀ v ∈ B, (¬ G.Adj i v ↔ v = z ∨ v = x) := by
    intro i hi iz
    obtain ⟨x,hx,y,hy,xy,w⟩ := pair_missing G p hi
    rcases (w z zb).mp iz with eq|eq
    · subst x; exact ⟨y,hy,xy.symm,w⟩
    · subst y
      exact ⟨x,hx,xy,fun v hv => (w v hv).trans or_comm⟩
  obtain ⟨a,ab,az,am⟩ := anchored _ rr nr
  obtain ⟨b,bb,bz,bm⟩ := anchored _ rs ns
  obtain ⟨c,cb,d,db,cd,cm⟩ := pair_missing G p rt
  obtain ⟨e,eb,f,fb,ef,em⟩ := pair_missing G p ru
  have unique : ∀ v ∈ B, v ≠ z → ∀ i ∈ R, ∀ j ∈ R,
      ¬ G.Adj i v → ¬ G.Adj j v → i = j := by
    intro v vb vz i hi j hj nv mv
    have a := inside_erase G hi v
    rw [if_neg nv,rest v vb vz] at a
    have all : inside G (R.erase i) v = (R.erase i).card := by
      rw [card_erase_of_mem hi,p.rc];omega
    by_contra ne
    exact mv (all_links G all j (mem_erase.mpr ⟨Ne.symm ne,hj⟩)).symm
  have cz : c ≠ z := fun eq => (cm z zb).mpr (.inl eq.symm) zt.symm
  have dz' : d ≠ z := fun eq => (cm z zb).mpr (.inr eq.symm) zt.symm
  have ez : e ≠ z := fun eq => (em z zb).mpr (.inl eq.symm) zu.symm
  have fz : f ≠ z := fun eq => (em z zb).mpr (.inr eq.symm) zu.symm
  have bn : [z,a,b,c,d,e,f].Nodup := by
    have ra := (am a ab).mpr (.inr rfl)
    have sb := (bm b bb).mpr (.inr rfl)
    have tc := (cm c cb).mpr (.inl rfl)
    have td := (cm d db).mpr (.inr rfl)
    have ue := (em e eb).mpr (.inl rfl)
    have uf := (em f fb).mpr (.inr rfl)
    simp
    grind
  refine ⟨r,s,t,u,z,a,b,c,d,e,f,p,ro,?_,nd,bn,am,bm,cm,em⟩
  symm
  apply eq_of_subset_of_card_le
  · intro v hv; simp at hv;grind
  · rw [p.bc]
    simp at bn
    simp [bn]

set_option maxHeartbeats 4000000 in
lemma label_support {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) :
    (G.Adj z a ∨ G.Adj z b) ∧
    (G.Adj a e ∨ G.Adj a f) ∧
    (G.Adj a c ∨ G.Adj a d) ∧
    (G.Adj a z ∨ G.Adj a b) ∧
    (G.Adj b e ∨ G.Adj b f) ∧
    (G.Adj b c ∨ G.Adj b d) ∧
    (G.Adj b z ∨ G.Adj b a) ∧
    (G.Adj c b ∨ G.Adj c d) ∧
    (G.Adj c a ∨ G.Adj c d) ∧
    (G.Adj d b ∨ G.Adj d c) ∧
    (G.Adj d a ∨ G.Adj d c) ∧
    (G.Adj e b ∨ G.Adj e f) ∧
    (G.Adj e a ∨ G.Adj e f) ∧
    (G.Adj f b ∨ G.Adj f e) ∧
    (G.Adj f a ∨ G.Adj f e) := by
  obtain ⟨p,ro,bo,rn,bn,rm,sm,tm,um⟩ := l
  simp at rn bn
  have rr : r ∈ R := by rw [ro];simp
  have sr : s ∈ R := by rw [ro];simp
  have tr : t ∈ R := by rw [ro];simp
  have ur : u ∈ R := by rw [ro];simp
  have zb : z ∈ B := by rw [bo];simp
  have ab : a ∈ B := by rw [bo];simp
  have bb : b ∈ B := by rw [bo];simp
  have cb : c ∈ B := by rw [bo];simp
  have db : d ∈ B := by rw [bo];simp
  have eb : e ∈ B := by rw [bo];simp
  have fb : f ∈ B := by rw [bo];simp
  have mb : ∀ y ∈ B, y = z ∨ y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = e ∨ y = f := by
    rw [bo];simp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs z zb (p.deg _ zb) t tr u ur
      (by grind) (by have := tm _ zb;grind) (by have := um _ zb;grind)
    have := mb _ hy
    have := tm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs a ab (p.deg _ ab) s sr t tr
      (by grind) (by have := sm _ ab;grind) (by have := tm _ ab;grind)
    have := mb _ hy
    have := sm _ hy
    have := tm _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs a ab (p.deg _ ab) s sr u ur
      (by grind) (by have := sm _ ab;grind) (by have := um _ ab;grind)
    have := mb _ hy
    have := sm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs a ab (p.deg _ ab) t tr u ur
      (by grind) (by have := tm _ ab;grind) (by have := um _ ab;grind)
    have := mb _ hy
    have := tm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs b bb (p.deg _ bb) r rr t tr
      (by grind) (by have := rm _ bb;grind) (by have := tm _ bb;grind)
    have := mb _ hy
    have := rm _ hy
    have := tm _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs b bb (p.deg _ bb) r rr u ur
      (by grind) (by have := rm _ bb;grind) (by have := um _ bb;grind)
    have := mb _ hy
    have := rm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs b bb (p.deg _ bb) t tr u ur
      (by grind) (by have := tm _ bb;grind) (by have := um _ bb;grind)
    have := mb _ hy
    have := tm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs c cb (p.deg _ cb) r rr u ur
      (by grind) (by have := rm _ cb;grind) (by have := um _ cb;grind)
    have := mb _ hy
    have := rm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs c cb (p.deg _ cb) s sr u ur
      (by grind) (by have := sm _ cb;grind) (by have := um _ cb;grind)
    have := mb _ hy
    have := sm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs d db (p.deg _ db) r rr u ur
      (by grind) (by have := rm _ db;grind) (by have := um _ db;grind)
    have := mb _ hy
    have := rm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs d db (p.deg _ db) s sr u ur
      (by grind) (by have := sm _ db;grind) (by have := um _ db;grind)
    have := mb _ hy
    have := sm _ hy
    have := um _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs e eb (p.deg _ eb) r rr t tr
      (by grind) (by have := rm _ eb;grind) (by have := tm _ eb;grind)
    have := mb _ hy
    have := rm _ hy
    have := tm _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs e eb (p.deg _ eb) s sr t tr
      (by grind) (by have := sm _ eb;grind) (by have := tm _ eb;grind)
    have := mb _ hy
    have := sm _ hy
    have := tm _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs f fb (p.deg _ fb) r rr t tr
      (by grind) (by have := rm _ fb;grind) (by have := tm _ fb;grind)
    have := mb _ hy
    have := rm _ hy
    have := tm _ hy
    have := xy.ne
    grind
  · obtain ⟨y,hy,_,xy,iy,jy⟩ := p.pairs f fb (p.deg _ fb) s sr t tr
      (by grind) (by have := sm _ fb;grind) (by have := tm _ fb;grind)
    have := mb _ hy
    have := sm _ hy
    have := tm _ hy
    have := xy.ne
    grind

set_option maxHeartbeats 4000000 in
lemma label_rows {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) :
    ((if G.Adj z a then 1 else 0) + (if G.Adj z b then 1 else 0) + (if G.Adj z c then 1 else 0) + (if G.Adj z d then 1 else 0) + (if G.Adj z e then 1 else 0) + (if G.Adj z f then 1 else 0) = 4) ∧
    ((if G.Adj z a then 1 else 0) + (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) + (if G.Adj a e then 1 else 0) + (if G.Adj a f then 1 else 0) = 3) ∧
    ((if G.Adj z b then 1 else 0) + (if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) + (if G.Adj b e then 1 else 0) + (if G.Adj b f then 1 else 0) = 3) ∧
    ((if G.Adj z c then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj c d then 1 else 0) + (if G.Adj c e then 1 else 0) + (if G.Adj c f then 1 else 0) = 3) ∧
    ((if G.Adj z d then 1 else 0) + (if G.Adj a d then 1 else 0) + (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0) + (if G.Adj d e then 1 else 0) + (if G.Adj d f then 1 else 0) = 3) ∧
    ((if G.Adj z e then 1 else 0) + (if G.Adj a e then 1 else 0) + (if G.Adj b e then 1 else 0) + (if G.Adj c e then 1 else 0) + (if G.Adj d e then 1 else 0) + (if G.Adj e f then 1 else 0) = 3) ∧
    ((if G.Adj z f then 1 else 0) + (if G.Adj a f then 1 else 0) + (if G.Adj b f then 1 else 0) + (if G.Adj c f then 1 else 0) + (if G.Adj d f then 1 else 0) + (if G.Adj e f then 1 else 0) = 3) := by
  obtain ⟨p,ro,bo,rn,bn,rm,sm,tm,um⟩ := l
  simp at rn bn
  have rr : r ∈ R := by rw [ro];simp
  have sr : s ∈ R := by rw [ro];simp
  have tr : t ∈ R := by rw [ro];simp
  have ur : u ∈ R := by rw [ro];simp
  have zb : z ∈ B := by rw [bo];simp
  have ab : a ∈ B := by rw [bo];simp
  have bb : b ∈ B := by rw [bo];simp
  have cb : c ∈ B := by rw [bo];simp
  have db : d ∈ B := by rw [bo];simp
  have eb : e ∈ B := by rw [bo];simp
  have fb : f ∈ B := by rw [bo];simp
  have h_rz : ¬ G.Adj r z := by have := rm _ zb;grind
  have h_sz : ¬ G.Adj s z := by have := sm _ zb;grind
  have h_tz : G.Adj t z := by have := tm _ zb;grind
  have h_uz : G.Adj u z := by have := um _ zb;grind
  have h_ra : ¬ G.Adj r a := by have := rm _ ab;grind
  have h_sa : G.Adj s a := by have := sm _ ab;grind
  have h_ta : G.Adj t a := by have := tm _ ab;grind
  have h_ua : G.Adj u a := by have := um _ ab;grind
  have h_rb : G.Adj r b := by have := rm _ bb;grind
  have h_sb : ¬ G.Adj s b := by have := sm _ bb;grind
  have h_tb : G.Adj t b := by have := tm _ bb;grind
  have h_ub : G.Adj u b := by have := um _ bb;grind
  have h_rc : G.Adj r c := by have := rm _ cb;grind
  have h_sc : G.Adj s c := by have := sm _ cb;grind
  have h_tc : ¬ G.Adj t c := by have := tm _ cb;grind
  have h_uc : G.Adj u c := by have := um _ cb;grind
  have h_rd : G.Adj r d := by have := rm _ db;grind
  have h_sd : G.Adj s d := by have := sm _ db;grind
  have h_td : ¬ G.Adj t d := by have := tm _ db;grind
  have h_ud : G.Adj u d := by have := um _ db;grind
  have h_re : G.Adj r e := by have := rm _ eb;grind
  have h_se : G.Adj s e := by have := sm _ eb;grind
  have h_te : G.Adj t e := by have := tm _ eb;grind
  have h_ue : ¬ G.Adj u e := by have := um _ eb;grind
  have h_rf : G.Adj r f := by have := rm _ fb;grind
  have h_sf : G.Adj s f := by have := sm _ fb;grind
  have h_tf : G.Adj t f := by have := tm _ fb;grind
  have h_uf : ¬ G.Adj u f := by have := um _ fb;grind
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have d₀ := p.deg _ zb
    simp [-sum_boole,inside,bo,ro,rn,bn,G.adj_comm z r, G.adj_comm z s, G.adj_comm z t, G.adj_comm z u,h_rz, h_sz, h_tz, h_uz] at d₀
    omega
  · have d₀ := p.deg _ ab
    simp [-sum_boole,inside,bo,ro,rn,bn,G.adj_comm a r, G.adj_comm a s, G.adj_comm a t, G.adj_comm a u, G.adj_comm a z,h_ra, h_sa, h_ta, h_ua] at d₀
    omega
  · have d₀ := p.deg _ bb
    simp [-sum_boole,inside,bo,ro,rn,bn,G.adj_comm b r, G.adj_comm b s, G.adj_comm b t, G.adj_comm b u, G.adj_comm b z, G.adj_comm b a,h_rb, h_sb, h_tb, h_ub] at d₀
    omega
  · have d₀ := p.deg _ cb
    simp [-sum_boole,inside,bo,ro,rn,bn,G.adj_comm c r, G.adj_comm c s, G.adj_comm c t, G.adj_comm c u, G.adj_comm c z, G.adj_comm c a, G.adj_comm c b,h_rc, h_sc, h_tc, h_uc] at d₀
    omega
  · have d₀ := p.deg _ db
    simp [-sum_boole,inside,bo,ro,rn,bn,G.adj_comm d r, G.adj_comm d s, G.adj_comm d t, G.adj_comm d u, G.adj_comm d z, G.adj_comm d a, G.adj_comm d b, G.adj_comm d c,h_rd, h_sd, h_td, h_ud] at d₀
    omega
  · have d₀ := p.deg _ eb
    simp [-sum_boole,inside,bo,ro,rn,bn,G.adj_comm e r, G.adj_comm e s, G.adj_comm e t, G.adj_comm e u, G.adj_comm e z, G.adj_comm e a, G.adj_comm e b, G.adj_comm e c, G.adj_comm e d,h_re, h_se, h_te, h_ue] at d₀
    omega
  · have d₀ := p.deg _ fb
    simp [-sum_boole,inside,bo,ro,rn,bn,G.adj_comm f r, G.adj_comm f s, G.adj_comm f t, G.adj_comm f u, G.adj_comm f z, G.adj_comm f a, G.adj_comm f b, G.adj_comm f c, G.adj_comm f d, G.adj_comm f e,h_rf, h_sf, h_tf, h_uf] at d₀
    omega

lemma support_lb {P Q : Prop} [Decidable P] [Decidable Q] (h : P ∨ Q) :
    1 ≤ (if P then 1 else 0) + (if Q then 1 else 0 : ℕ) := by
  rcases h with h|h <;> rw [if_pos h] <;> omega

lemma bitle (P : Prop) [Decidable P] : (if P then 1 else 0 : ℕ) ≤ 1 := by
  split <;> decide

set_option maxHeartbeats 4000000 in
lemma shape_rows {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) :
    (G.Adj z a) ∧
    (G.Adj z b) ∧
    (G.Adj c d) ∧
    (G.Adj e f) ∧
    ((if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) = 1) ∧
    ((if G.Adj a e then 1 else 0) + (if G.Adj a f then 1 else 0) = 1) ∧
    ((if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) = 1) ∧
    ((if G.Adj b e then 1 else 0) + (if G.Adj b f then 1 else 0) = 1) ∧
    ((if G.Adj z c then 1 else 0) + (if G.Adj z d then 1 else 0) = 1) ∧
    ((if G.Adj z e then 1 else 0) + (if G.Adj z f then 1 else 0) = 1) ∧
    ((if G.Adj c e then 1 else 0) + (if G.Adj c f then 1 else 0) + (if G.Adj d e then 1 else 0) + (if G.Adj d f then 1 else 0) = 1) := by
  obtain ⟨rowz,rowa,rowb,rowc,rowd,rowe,rowf⟩ := label_rows G l
  obtain ⟨sup0,sup1,sup2,sup3,sup4,sup5,sup6,sup7,sup8,sup9,sup10,sup11,sup12,sup13,sup14⟩ := label_support G l
  have lb0 := support_lb sup0
  have lb1 := support_lb sup1
  have lb2 := support_lb sup2
  rw [G.adj_comm a z] at sup3
  have lb3 := support_lb sup3
  have lb4 := support_lb sup4
  have lb5 := support_lb sup5
  rw [G.adj_comm b z, G.adj_comm b a] at sup6
  have lb6 := support_lb sup6
  rw [G.adj_comm c b] at sup7
  have lb7 := support_lb sup7
  rw [G.adj_comm c a] at sup8
  have lb8 := support_lb sup8
  rw [G.adj_comm d b, G.adj_comm d c] at sup9
  have lb9 := support_lb sup9
  rw [G.adj_comm d a, G.adj_comm d c] at sup10
  have lb10 := support_lb sup10
  rw [G.adj_comm e b] at sup11
  have lb11 := support_lb sup11
  rw [G.adj_comm e a] at sup12
  have lb12 := support_lb sup12
  rw [G.adj_comm f b, G.adj_comm f e] at sup13
  have lb13 := support_lb sup13
  rw [G.adj_comm f a, G.adj_comm f e] at sup14
  have lb14 := support_lb sup14
  have hiza := bitle (G.Adj z a)
  have hizb := bitle (G.Adj z b)
  have hizc := bitle (G.Adj z c)
  have hizd := bitle (G.Adj z d)
  have hize := bitle (G.Adj z e)
  have hizf := bitle (G.Adj z f)
  have hiab := bitle (G.Adj a b)
  have hiac := bitle (G.Adj a c)
  have hiad := bitle (G.Adj a d)
  have hiae := bitle (G.Adj a e)
  have hiaf := bitle (G.Adj a f)
  have hibc := bitle (G.Adj b c)
  have hibd := bitle (G.Adj b d)
  have hibe := bitle (G.Adj b e)
  have hibf := bitle (G.Adj b f)
  have hicd := bitle (G.Adj c d)
  have hice := bitle (G.Adj c e)
  have hicf := bitle (G.Adj c f)
  have hide := bitle (G.Adj d e)
  have hidf := bitle (G.Adj d f)
  have hief := bitle (G.Adj e f)
  have vcd : (if G.Adj c d then 1 else 0) = 1 := by omega
  have vef : (if G.Adj e f then 1 else 0) = 1 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra h; have ht : (if G.Adj z a then 1 else 0) = 0 := if_neg h; omega
  · by_contra h; have ht : (if G.Adj z b then 1 else 0) = 0 := if_neg h; omega
  · by_contra h; have ht : (if G.Adj c d then 1 else 0) = 0 := if_neg h; omega
  · by_contra h; have ht : (if G.Adj e f then 1 else 0) = 0 := if_neg h; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxHeartbeats 4000000 in
lemma swap_cd {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) :
    Labels G R B r s t u z a b d c e f := by
  obtain ⟨p,ro,bo,rn,bn,rm,sm,tm,um⟩ := l
  simp at rn bn
  refine ⟨p,?_,?_,?_,?_,rm,sm,?_,?_⟩
  · exact ro
  · rw [bo]; ext; simp only [mem_insert,mem_singleton];grind
  · simp;grind
  · simp;grind
  · intro v hv; have := tm v hv;grind
  · intro v hv; have := um v hv;grind

set_option maxHeartbeats 4000000 in
lemma swap_ef {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) :
    Labels G R B r s t u z a b c d f e := by
  obtain ⟨p,ro,bo,rn,bn,rm,sm,tm,um⟩ := l
  simp at rn bn
  refine ⟨p,?_,?_,?_,?_,rm,sm,?_,?_⟩
  · exact ro
  · rw [bo]; ext; simp only [mem_insert,mem_singleton];grind
  · simp;grind
  · simp;grind
  · intro v hv; have := tm v hv;grind
  · intro v hv; have := um v hv;grind

set_option maxHeartbeats 4000000 in
lemma swap_ab {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) :
    Labels G R B s r t u z b a c d e f := by
  obtain ⟨p,ro,bo,rn,bn,rm,sm,tm,um⟩ := l
  simp at rn bn
  refine ⟨p,?_,?_,?_,?_,sm,rm,?_,?_⟩
  · rw [ro]; ext; simp only [mem_insert,mem_singleton];grind
  · rw [bo]; ext; simp only [mem_insert,mem_singleton];grind
  · simp;grind
  · simp;grind
  · intro v hv; have := tm v hv;grind
  · intro v hv; have := um v hv;grind

set_option maxHeartbeats 4000000 in
lemma orient_both {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) :
    ∃ c₁ d₁ e₁ f₁, Labels G R B r s t u z a b c₁ d₁ e₁ f₁ ∧ G.Adj z c₁ ∧ G.Adj z e₁ := by
  obtain ⟨za,zb,cd,ef,oneac,oneae,onebc,onebe,onezc,oneze,onece⟩ := shape_rows G l
  have vc : G.Adj z c ∨ G.Adj z d := by by_contra! h;simp [h] at onezc
  have ve : G.Adj z e ∨ G.Adj z f := by by_contra! h;simp [h] at oneze
  rcases vc with vc|vc <;> rcases ve with ve|ve
  · exact ⟨_,_,_,_,l,vc,ve⟩
  · exact ⟨_,_,_,_,swap_ef G l,vc,ve⟩
  · exact ⟨_,_,_,_,swap_cd G l,vc,ve⟩
  · exact ⟨_,_,_,_,swap_cd G (swap_ef G l),vc,ve⟩
lemma neighbor_triangle (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (l : Layers G A U J)
    {r z x : V} (hr : r ∈ roots G J) (zj : z ∈ J) (dz : inside G J z = 6)
    (xj : x ∈ J) (dx : inside G J x = 6) (rx : G.Adj r x) (rz : G.Adj r z) (xz : G.Adj x z) :
    ∃ y ∈ J, y ≠ r ∧ G.Adj x y ∧ G.Adj z y ∧ (y ∈ roots G J ∨ G.Adj r y) := by
  obtain ⟨rj,dr⟩ := mem_filter.mp hr
  have ze : z ∈ J.erase r := mem_erase.mpr ⟨rz.ne.symm,zj⟩
  have xe : x ∈ J.erase r := mem_erase.mpr ⟨rx.ne.symm,xj⟩
  have xd := inside_erase G rj x
  have zd := inside_erase G rj z
  rw [if_pos rx] at xd
  rw [if_pos rz] at zd
  have dd : ∀ w ∈ J.erase r, 5 ≤ inside G (J.erase r) w := by
    intro w hw
    have wj := (mem_erase.mp hw).2
    have wd := inside_erase G rj w
    split at wd
    · rename_i rw'
      have c : inside G J w ≠ 5 := fun a => l.independent _ rj _ wj dr a rw'
      have := l.deg₂ w wj
      omega
    · have := l.deg₂ w wj
      omega
  have ord := l.order
  have size := l.second
  have cnt := l.edges₂
  have e := twice_insert G (notMem_erase r J)
  rw [insert_erase rj] at e
  have rd := inside_erase G rj r
  simp at rd
  obtain ⟨y,hy,dy,xy,zy⟩ := low_triangle G h hn l.max₀ (by omega)
    (by rw [card_compl];omega) (by rw [card_erase_of_mem rj];omega)
    (by omega) dd xe ze (by omega) (by omega) xz
  have yj := (mem_erase.mp hy).2
  have yd := inside_erase G rj y
  refine ⟨_,yj,(mem_erase.mp hy).1,xy,zy,?_⟩
  by_cases ry : G.Adj r y
  · exact .inr ry
  · rw [if_neg ry] at yd
    exact .inl (mem_filter.mpr ⟨yj,by omega⟩)

set_option maxHeartbeats 4000000 in
lemma common_both (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : 16 ≤ Fintype.card V) {A U J : Finset V} (L : Layers G A U J)
    {r s t u z a b c d e f : V}
    (l : Labels G (roots G J) (J \ roots G J) r s t u z a b c d e f) (zc : G.Adj z c) (ze : G.Adj z e) :
    (G.Adj a c ∨ G.Adj b c) ∧ (G.Adj a e ∨ G.Adj b e) := by
  obtain ⟨za,zb,cd,ef,oneac,oneae,onebc,onebe,onezc,oneze,onece⟩ := shape_rows G l
  have rn := l.rnd
  have bn := l.bnd
  simp at rn bn
  have ri : r ∈ roots G J := by rw [l.ro];simp
  have rj : r ∈ J := (mem_filter.mp ri).1
  have si : s ∈ roots G J := by rw [l.ro];simp
  have sj : s ∈ J := (mem_filter.mp si).1
  have ti : t ∈ roots G J := by rw [l.ro];simp
  have tj : t ∈ J := (mem_filter.mp ti).1
  have ui : u ∈ roots G J := by rw [l.ro];simp
  have uj : u ∈ J := (mem_filter.mp ui).1
  have zi : z ∈ J \ roots G J := by rw [l.bo];simp
  have zj : z ∈ J := (mem_sdiff.mp zi).1
  have ai : a ∈ J \ roots G J := by rw [l.bo];simp
  have aj : a ∈ J := (mem_sdiff.mp ai).1
  have bi : b ∈ J \ roots G J := by rw [l.bo];simp
  have bj : b ∈ J := (mem_sdiff.mp bi).1
  have ci : c ∈ J \ roots G J := by rw [l.bo];simp
  have cj : c ∈ J := (mem_sdiff.mp ci).1
  have di : d ∈ J \ roots G J := by rw [l.bo];simp
  have dj : d ∈ J := (mem_sdiff.mp di).1
  have ei : e ∈ J \ roots G J := by rw [l.bo];simp
  have ej : e ∈ J := (mem_sdiff.mp ei).1
  have fi : f ∈ J \ roots G J := by rw [l.bo];simp
  have fj : f ∈ J := (mem_sdiff.mp fi).1
  have h_rz : ¬ G.Adj r z := by have := l.rm _ zi;grind
  have h_sz : ¬ G.Adj s z := by have := l.sm _ zi;grind
  have h_tz : G.Adj t z := by have := l.tm _ zi;grind
  have h_uz : G.Adj u z := by have := l.um _ zi;grind
  have h_rc : G.Adj r c := by have := l.rm _ ci;grind
  have h_sc : G.Adj s c := by have := l.sm _ ci;grind
  have h_tc : ¬ G.Adj t c := by have := l.tm _ ci;grind
  have h_uc : G.Adj u c := by have := l.um _ ci;grind
  have h_re : G.Adj r e := by have := l.rm _ ei;grind
  have h_se : G.Adj s e := by have := l.sm _ ei;grind
  have h_te : G.Adj t e := by have := l.tm _ ei;grind
  have h_ue : ¬ G.Adj u e := by have := l.um _ ei;grind
  have deg : ∀ v ∈ J \ roots G J, inside G J v = 6 := by
    intro v hv
    rw [inside_split G (show roots G J ⊆ J from filter_subset _ _)]
    exact l.p.deg _ hv
  have zd : ¬ G.Adj z d := by intro p;simp [zc,p] at onezc
  have zf : ¬ G.Adj z f := by intro p;simp [ze,p] at oneze
  constructor
  · obtain ⟨w,wj,wi,zw,xw,alt⟩ := neighbor_triangle G h hn n L ui cj (deg _ ci)
      zj (deg _ zi) h_uz h_uc zc
    have wx := xw.ne
    have wz := zw.ne
    have xw' := xw.symm
    have wz' := zw.symm
    by_cases wr : w ∈ roots G J
    · rw [l.ro] at wr
      simp at wr
      grind
    · have wb := mem_sdiff.mpr ⟨wj,wr⟩
      rw [l.bo] at wb
      simp at wb
      grind
  · obtain ⟨w,wj,wi,zw,xw,alt⟩ := neighbor_triangle G h hn n L ti ej (deg _ ei)
      zj (deg _ zi) h_tz h_te ze
    have wx := xw.ne
    have wz := zw.ne
    have xw' := xw.symm
    have wz' := zw.symm
    by_cases wr : w ∈ roots G J
    · rw [l.ro] at wr
      simp at wr
      grind
    · have wb := mem_sdiff.mpr ⟨wj,wr⟩
      rw [l.bo] at wb
      simp at wb
      grind

set_option maxHeartbeats 4000000 in
lemma shape_last {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {R B : Finset V} {r s t u z a b c d e f : V}
    (l : Labels G R B r s t u z a b c d e f) (zc : G.Adj z c) (ze : G.Adj z e) (ac : G.Adj a c) (se : G.Adj a e ∨ G.Adj b e) :
    G.Adj d f ∧ G.Adj b d ∧ ((G.Adj a e ∧ G.Adj b f) ∨ (G.Adj a f ∧ G.Adj b e)) := by
  obtain ⟨za,zb,cd,ef,oneac,oneae,onebc,onebe,onezc,oneze,onece⟩ := shape_rows G l
  obtain ⟨rowz,rowa,rowb,rowc,rowd,rowe,rowf⟩ := label_rows G l
  have lb := support_lb se
  rw [if_pos zc,if_pos ac,if_pos cd] at rowc
  rw [if_pos ze,if_pos ef] at rowe
  have hdf := bitle (G.Adj d f)
  have hbc : ¬ G.Adj b c := by intro v;rw [if_pos v] at rowc;omega
  have bd : G.Adj b d := by by_contra v;simp [hbc,v] at onebc
  have df : G.Adj d f := by
    by_contra v
    rw [if_neg v] at onece
    omega
  refine ⟨df,bd,?_⟩
  rcases se with ae|be
  · left
    rw [if_pos ae] at rowe
    refine ⟨ae,?_⟩
    by_contra v
    rw [if_neg v] at onebe
    omega
  · right
    rw [if_pos be] at rowe
    refine ⟨?_,be⟩
    by_contra v
    rw [if_neg v] at oneae
    omega

lemma buildH (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 18) {A U J : Finset V} (l : Layers G A U J) :
    ∃ (H : Finset V) (y m : V), H.card = 12 ∧ twice G H = 72 ∧ y ∈ H ∧
      inside G H y = 5 ∧ m ∈ J \ roots G J ∧ J ⊆ H ∧ (∀ v ∈ J, v ≠ m → inside G H v = 6) ∧
      (∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, ∀ d ∈ J, G.Adj a b → G.Adj a c → G.Adj a d →
        G.Adj b c → G.Adj b d → G.Adj c d → m = a ∨ m = b ∨ m = c ∨ m = d) := by
  obtain ⟨_,_,je,one⟩ := eighteen_counts G h hn n l
  have jc : J.card = 11 := by have := l.order; have := l.second; omega
  have w : Weak G Jᶜ := by
    intro s
    apply l.weak
    exact strong_mono G s (fun _ hz => mem_compl.mpr
      (fun t => mem_compl.mp hz (l.step₂ (l.step₁ t))))
  obtain ⟨y,hy,low⟩ := weak_point G w (card_pos.mp (by rw [card_compl];omega))
  have yj := mem_compl.mp hy
  let H := insert y J
  have yh : y ∈ H := mem_insert_self _ _
  have jh : J ⊆ H := fun _ hz => mem_insert_of_mem hz
  have hc : H.card = 12 := by unfold H; rw [card_insert_of_notMem yj,jc]
  have up := twelve_cap G h hn (by omega) l jc je H hc
  have e : twice G H = twice G J + 2*inside G J y := twice_insert G yj
  have i := inside_add G h y J
  have he : twice G H = 72 := by omega
  have d : ∀ z, inside G H z = (if G.Adj z y then 1 else 0) + inside G J z := by
    intro z
    unfold H inside
    rw [sum_insert yj]
  have dy : inside G H y = 5 := by
    rw [d]
    simp only [G.loopless.irrefl,↓reduceIte,zero_add]
    omega
  have yr : y ∈ roots G H := mem_filter.mpr ⟨yh,dy⟩
  obtain ⟨rc,six⟩ := eleven_four G h hn (by omega) l jc je
  have join : ∀ z ∈ roots G J, G.Adj z y := by
    intro z hz
    by_contra bad
    obtain ⟨zj,dz⟩ := mem_filter.mp hz
    have dr : inside G H z = 5 := by rw [d,if_neg bad,zero_add,dz]
    have eq := card_le_one.mp (one H hc he) z (mem_filter.mpr ⟨jh zj,dr⟩) y yr
    exact yj (eq ▸ zj)
  have lone : inside G (J \ roots G J) y = 1 := by
    have a := inside_split G (show roots G J ⊆ J from filter_subset _ _) y
    rw [inside_universal G join,rc] at a
    omega
  obtain ⟨m,hm,ym⟩ := (inside_pos G).mp (show 0 < inside G (J \ roots G J) y by omega)
  have light : ∀ v ∈ J, v ≠ m → inside G H v = 6 := by
    intro v hv ne
    rw [d]
    by_cases vr : v ∈ roots G J
    · rw [if_pos (join v vr),(show inside G J v = 5 from (mem_filter.mp vr).2)]
    · have vb : v ∈ J \ roots G J := mem_sdiff.mpr ⟨hv,vr⟩
      have no : ¬ G.Adj v y := fun t => ne (adjacent_unique G lone.le vb hm t.symm ym)
      rw [if_neg no,six v vb]
  refine ⟨H,y,m,hc,he,yh,dy,hm,jh,light,?_⟩
  intro a ha b hb c hc' d hd ab ac ad bc bd cd
  let K : Finset V := {a,b,c,d}
  have na : a ∉ ({b,c,d} : Finset V) := by simp [ab.ne,ac.ne,ad.ne]
  have nb : b ∉ ({c,d} : Finset V) := by simp [bc.ne,bd.ne]
  have nc : c ∉ ({d} : Finset V) := by simp [cd.ne]
  have kc : K.card = 4 := by
    unfold K
    rw [card_insert_of_notMem na,card_insert_of_notMem nb,card_insert_of_notMem nc,card_singleton]
  have kj : K ⊆ J := insert_subset ha (insert_subset hb
    (insert_subset hc' (singleton_subset_iff.mpr hd)))
  have ki : ∀ z ∈ K, inside G K z = 3 := by
    intro z hz
    simp only [K,mem_insert,mem_singleton] at hz
    unfold K inside
    rw [sum_insert na,sum_insert nb,sum_insert nc,sum_singleton]
    rcases hz with eq|eq|eq|eq <;> subst z <;>
      simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  have mk : m ∈ K := by
    by_contra bad
    exact light_four_false G h hn (by omega) l jc je hc he K (Subset.trans kj jh) kc
      (fun z hz => light z (kj hz) (fun eq => bad (eq ▸ hz))) ki
  simpa only [K,mem_insert,mem_singleton] using mk

lemma color_min {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset V} (fc : 4 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (w : Weak G F) {x : V} (hx : x ∈ F) : 3 ≤ inside G F x := by
  obtain ⟨c,e⟩ := delete_data G hx
  have cap := weak_cap G (F.erase x) (fun s => w (strong_mono G s (erase_subset _ _))) (by omega)
  omega

lemma color_peel {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F T : Finset V} (fc : 3 ≤ F.card) (fe : twice G F + 12 = 6*F.card)
    (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (tri : ∀ z ∈ T, inside G T z = 2) (extD : ∀ z ∈ T, inside G F z = 2) :
    ∃ P ⊆ F, P.card = 3 ∧ (∀ x ∈ P, 2 ≤ inside G P x) ∧
      (∀ z ∈ T, inside G P z = 2) ∧ ∃ x ∈ P, inside G T x ≤ 1 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have sub : F ⊆ F ∪ T := fun _ hz => mem_union.mpr (.inl hz)
    have ne : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx,dx⟩ := weak_point G w (ne.mono sub)
    have add : inside G (F ∪ T) x = inside G F x + inside G T x := by
      unfold inside
      rw [sum_union dis]
    have xf : x ∈ F := by
      rcases mem_union.mp hx with xf|xt
      · exact xf
      · rw [extD x xt,tri x xt] at add
        omega
    by_cases c : F.card = 3
    · have deg : ∀ y ∈ F, 2 ≤ inside G F y := by
        intro y hy
        obtain ⟨d,e⟩ := delete_data G hy
        have cap := twice_cap G (F.erase y)
        rw [show (F.erase y).card = 2 by omega] at cap
        omega
      have low := deg x xf
      exact ⟨F,Subset.rfl,c,deg,extD,x,xf,by omega⟩
    have low := color_min G (by omega : 4 ≤ F.card) fe (fun s => w (strong_mono G s sub)) xf
    obtain ⟨d,e⟩ := delete_data G xf
    have sub' : F.erase x ∪ T ⊆ F ∪ T := union_subset_union (erase_subset _ _) Subset.rfl
    have de : ∀ z ∈ T, inside G (F.erase x) z = 2 := by
      intro z hz
      have nx : ¬ G.Adj x z := by
        intro xz
        have a := (inside_pos G).mpr (show ∃ y ∈ T, G.Adj x y from ⟨z,hz,xz⟩)
        omega
      have a := inside_erase G xf z
      rw [if_neg nx,zero_add,extD z hz] at a
      exact a.symm
    obtain ⟨P,hp,rest⟩ := ih (F.erase x) (erase_ssubset xf) (by omega) (by omega)
      (Disjoint.mono_left (erase_subset _ _) dis) (fun s => w (strong_mono G s sub')) de
    exact ⟨P,Subset.trans hp (erase_subset _ _),rest⟩

lemma color_pair {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F T P : Finset V} (pf : P ⊆ F) (pc : P.card = 3)
    (tc : T.card = 3) (dp : ∀ z ∈ T, inside G P z = 2)
    (df : ∀ z ∈ T, inside G F z = 2)
    {r : V} (hr : r ∈ P) (dr : inside G T r ≤ 1) :
    (∃ x ∈ T, ∃ y ∈ T, y ≠ x ∧ links G F x = links G F y) ∧
    ∃ p ∈ P, ∀ z ∈ T, G.Adj z p := by
  constructor
  · let Q := T \ links G T r
    have c : 2 ≤ Q.card := by
      unfold Q
      rw [card_sdiff_of_subset (show links G T r ⊆ T from filter_subset _ _),link_card,tc]
      omega
    have same : ∀ x ∈ Q, links G F x = P.erase r := by
      intro x hx
      obtain ⟨xt,xr⟩ := mem_sdiff.mp hx
      have np : ¬ G.Adj r x := fun t => xr (mem_filter.mpr ⟨xt,t⟩)
      have eq : links G P x = links G F x := by
        apply eq_of_subset_of_card_le (show links G P x ⊆ links G F x from filter_subset_filter _ pf)
        rw [link_card,link_card,dp _ xt,df _ xt]
      rw [← eq]
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨zp,xz⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨fun e => np (e ▸ xz.symm),zp⟩
      · rw [card_erase_of_mem hr,pc,link_card,dp _ xt]
    obtain ⟨x,hx,y,hy,ne⟩ := two_in c
    exact ⟨x,(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).1,ne,(same x hx).trans (same y hy).symm⟩
  · have hi : ∃ p ∈ P, inside G T p = T.card := by
      by_contra! bad
      have b : (∑ p ∈ P.erase r, inside G T p) ≤ ∑ _p ∈ P.erase r, 2 := by
        apply sum_le_sum
        intro x hx
        have := bad x (mem_erase.mp hx).2
        have a := inside_card G T x
        omega
      rw [sum_const,smul_eq_mul,card_erase_of_mem hr,pc] at b
      have a := sum_erase_add P (inside G T) hr
      have t := cross_sum G T P
      rw [sum_congr rfl dp,sum_const,smul_eq_mul,tc] at t
      omega
    obtain ⟨p,hp,d⟩ := hi
    exact ⟨p,hp,fun z hz => (all_links G d z hz).symm⟩

lemma color_not_constant {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {F T P : Finset V} (dis : Disjoint F T) (w : Weak G (F ∪ T))
    (pf : P ⊆ F) (pc : P.card = 3) (tc : T.card = 3)
    (pd : ∀ x ∈ P, 2 ≤ inside G P x) (dp : ∀ z ∈ T, inside G P z = 2)
    (tri : ∀ z ∈ T, inside G T z = 2) {a : V} (ha : a ∈ T)
    (mono : ∀ z ∈ T, links G F z = links G F a) : False := by
  let C := links G P a
  have cp : C ⊆ P := filter_subset _ _
  have cc : C.card = 2 := (link_card G P a).trans (dp _ ha)
  have d : Disjoint C T := dis.mono_left (Subset.trans cp pf)
  have all : ∀ z ∈ T, ∀ u ∈ C, G.Adj z u := by
    intro z hz u hu
    obtain ⟨up,au⟩ := mem_filter.mp hu
    have uf : u ∈ links G F a := mem_filter.mpr ⟨pf up,au⟩
    rw [← mono z hz] at uf
    exact (mem_filter.mp uf).2
  apply w
  refine ⟨C ∪ T,union_subset_union (Subset.trans cp pf) Subset.rfl,⟨a,mem_union.mpr (.inr ha)⟩,?_⟩
  intro x hx
  have add : inside G (C ∪ T) x = inside G C x + inside G T x := by
    unfold inside
    rw [sum_union d]
  rcases mem_union.mp hx with u|t
  · have l := pd x (cp u)
    have i := inside_split G cp x
    have b := inside_card G (P \ C) x
    rw [card_sdiff_of_subset cp,pc,cc] at b
    have j := inside_universal G (S := T) (x := x) (fun z hz => all z hz x u)
    omega
  · rw [add,complete_links G all x t,tri x t,cc]

lemma color_law (h : Eight G) {H T : Finset V} (fc : Hᶜ.card = 6)
    (fe : twice G Hᶜ = 24) (tu : T ⊆ H) (tc : T.card = 3)
    (tri : ∀ z ∈ T, inside G T z = 2) (df : ∀ z ∈ T, inside G Hᶜ z = 2)
    (w : Weak G (Hᶜ ∪ T)) :
    (∃ x ∈ T, ∃ y ∈ T, y ≠ x ∧ links G Hᶜ x = links G Hᶜ y) ∧
    (∀ a ∈ T, ¬ ∀ z ∈ T, links G Hᶜ z = links G Hᶜ a) ∧
    ∀ S ⊆ H, (∀ x ∈ S, ∃ z ∈ T, links G Hᶜ x = links G Hᶜ z) → S.card ≤ 5 := by
  have dis : Disjoint Hᶜ T := disjoint_left.mpr fun _ u t => mem_compl.mp u (tu t)
  obtain ⟨P,pf,pc,pd,dp,r,hr,dr⟩ := color_peel G (by omega : 3 ≤ Hᶜ.card) (by omega)
    dis w tri df
  obtain ⟨pair,p,hp,all⟩ := color_pair G pf pc tc dp df hr dr
  refine ⟨pair,fun a ha => color_not_constant G dis w pf pc tc pd dp tri ha,?_⟩
  intro S sub col
  have full : inside G S p = S.card := by
    apply inside_universal
    intro x hx
    obtain ⟨z,hz,e⟩ := col x hx
    have t : p ∈ links G Hᶜ z := mem_filter.mpr ⟨pf hp,all z hz⟩
    rw [← e] at t
    exact (mem_filter.mp t).2
  have wf : Weak G Hᶜ := fun s => w (strong_mono G s (fun _ t => mem_union.mpr (.inl t)))
  have l := color_min G (by omega : 4 ≤ Hᶜ.card) (by omega) wf (pf hp)
  have a := inside_mono G sub p
  have b := inside_add G h p H
  omega

lemma color_weak (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 18) {A U J H T : Finset V} (l : Layers G A U J)
    (hc : H.card = 12) (he : twice G H = 72) (tu : T ⊆ H) (tc : T.card = 3)
    (tri : ∀ z ∈ T, inside G T z = 2) (dt : ∀ z ∈ T, inside G H z = 6) :
    Weak G (Hᶜ ∪ T) := by
  obtain ⟨ae,_,je,_⟩ := eighteen_counts G h hn n l
  have ac := l.order
  have js := l.second
  have jc : J.card = 11 := by omega
  have low := optimum_degrees G (T := H) l.max₂ (by omega) (by omega)
  have co : Core G (H \ T) := by
    refine ⟨card_pos.mp (by rw [card_sdiff_of_subset tu];omega),?_⟩
    intro x hx
    obtain ⟨xh,xt⟩ := mem_sdiff.mp hx
    have de := inside_split G tu x
    have up := inside_card G T x
    have lo := low x xh
    by_contra! bad
    by_cases five : inside G H x = 5
    · obtain ⟨a,ha,b,hb,ne⟩ := two_in (show 2 ≤ (links G T x).card by rw [link_card];omega)
      obtain ⟨at',xa⟩ := mem_filter.mp ha
      obtain ⟨bt,xb⟩ := mem_filter.mp hb
      have ab : G.Adj a b := by
        have d := inside_erase G at' a
        simp only [G.loopless.irrefl,↓reduceIte,zero_add] at d
        rw [tri _ at'] at d
        exact all_links G (show inside G (T.erase a) a = (T.erase a).card by
          rw [card_erase_of_mem at'];omega) b (mem_erase.mpr ⟨ne,bt⟩)
      have da := inside_erase G xh a
      have db := inside_erase G xh b
      rw [if_pos xa,dt _ at'] at da
      rw [if_pos xb,dt _ bt] at db
      obtain ⟨c,e⟩ := delete_data G xh
      exact independent_roots G (J := H.erase x) l.max₀ (by omega) (by omega)
        (mem_erase.mpr ⟨xa.ne.symm,tu at'⟩) (mem_erase.mpr ⟨xb.ne.symm,tu bt⟩)
        (by omega) (by omega) ab
    have six : inside G H x = 6 := by omega
    have all := all_links G (show inside G T x = T.card by omega)
    apply light_four_false G h hn (by omega) l jc je hc he (insert x T) (insert_subset xh tu)
      (by rw [card_insert_of_notMem xt];omega)
    · intro z hz
      rcases mem_insert.mp hz with eq|zt
      · exact eq.symm ▸ six
      · exact dt z zt
    · intro z hz
      have d : inside G (insert x T) z = (if G.Adj z x then 1 else 0) + inside G T z := by
        rw [inside,sum_insert xt]
        rfl
      rw [d]
      rcases mem_insert.mp hz with eq|zt
      · subst z
        simp only [G.loopless.irrefl,↓reduceIte,zero_add]
        omega
      · rw [if_pos (all z zt).symm,tri z zt]
  intro s
  apply hn
  apply disjoint_cores G h (A := H \ T) ⟨_,Subset.rfl,co⟩
  apply strong_mono G s
  intro x hx
  apply mem_compl.mpr
  intro t
  obtain ⟨xh,xt⟩ := mem_sdiff.mp t
  exact (mem_union.mp hx).elim (fun xc => mem_compl.mp xc xh) xt

lemma eighteen_color (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 18) {A U J H : Finset V} (l : Layers G A U J)
    (hc : H.card = 12) (he : twice G H = 72) {y : V}
    (_hy : y ∈ H) (_dy : inside G H y = 5) :
    ∃ c : V → Finset V, ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H,
      inside G H a = 6 → inside G H b = 6 → inside G H d = 6 →
      G.Adj a b → G.Adj a d → G.Adj b d →
      (c a = c b ∨ c a = c d ∨ c b = c d) ∧ ¬ (c a = c b ∧ c a = c d) ∧
      ∀ S ⊆ H, (∀ x ∈ S, c x = c a ∨ c x = c b ∨ c x = c d) → S.card ≤ 5 := by
  have fc : Hᶜ.card = 6 := by rw [card_compl,n,hc]
  have fe : twice G Hᶜ = 24 := by
    have p := degree_count G h H
    have q := degree_count G h Hᶜ
    rw [cut_symm] at q
    omega
  refine ⟨links G Hᶜ,?_⟩
  intro a ha b hb d hd da db dd ab ad bd
  let T : Finset V := {a,b,d}
  have na : a ∉ ({b,d} : Finset V) := by simp [ab.ne,ad.ne]
  have nb : b ∉ ({d} : Finset V) := by simp [bd.ne]
  have tc : T.card = 3 := by
    unfold T
    rw [card_insert_of_notMem na,card_insert_of_notMem nb,card_singleton]
  have tu : T ⊆ H := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have dt : ∀ z ∈ T, inside G H z = 6 := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with e|e|e <;> subst z <;> assumption
  have tri : ∀ z ∈ T, inside G T z = 2 := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    unfold T inside
    rw [sum_insert na,sum_insert nb,sum_singleton]
    rcases hz with e|e|e <;> subst z <;> simp [ab,ad,bd,ab.symm,ad.symm,bd.symm]
  have df : ∀ z ∈ T, inside G Hᶜ z = 2 := by
    intro z hz
    have := inside_add G h z H
    have := dt z hz
    omega
  have w := color_weak G h hn n l hc he tu tc tri dt
  obtain ⟨⟨x,hx,z,hz,ne,same⟩,mono,limit⟩ := color_law G h fc fe tu tc tri df w
  refine ⟨?_,?_,?_⟩
  · simp only [T,mem_insert,mem_singleton] at hx hz
    rcases hx with e|e|e <;> subst x <;> rcases hz with f|f|f <;> subst z
    · exact False.elim (ne rfl)
    · exact .inl same
    · exact .inr (.inl same)
    · exact .inl same.symm
    · exact False.elim (ne rfl)
    · exact .inr (.inr same)
    · exact .inr (.inl same.symm)
    · exact .inr (.inr same.symm)
    · exact False.elim (ne rfl)
  · intro p
    apply mono a (mem_insert_self _ _)
    intro u hu
    simp only [T,mem_insert,mem_singleton] at hu
    rcases hu with e|e|e <;> subst u
    · rfl
    · exact p.1.symm
    · exact p.2.symm
  · intro S sub col
    apply limit S sub
    intro u hu
    rcases col u hu with f|f|f
    · exact ⟨a,by simp [T],f⟩
    · exact ⟨b,by simp [T],f⟩
    · exact ⟨d,by simp [T],f⟩

lemma color_six {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {C : V → Finset V} {L : List V}
    (nd : L.Nodup) (lt : ∀ z ∈ L, z ∈ H ∧ inside G H z = 6)
    {x y z : V} (lim : ∀ S ⊆ H, (∀ p ∈ S, C p = C x ∨ C p = C y ∨ C p = C z) → S.card ≤ 5)
    (i j k l m o : V) (sub : [i,j,k,l,m,o].Sublist L)
    (cols : (C i = C x ∨ C i = C y ∨ C i = C z) ∧
      (C j = C x ∨ C j = C y ∨ C j = C z) ∧
      (C k = C x ∨ C k = C y ∨ C k = C z) ∧
      (C l = C x ∨ C l = C y ∨ C l = C z) ∧
      (C m = C x ∨ C m = C y ∨ C m = C z) ∧
      (C o = C x ∨ C o = C y ∨ C o = C z)) : False := by
  have n := List.Nodup.sublist sub nd
  have s : [i,j,k,l,m,o].toFinset ⊆ H :=
    fun a ha => (lt a (sub.subset (List.mem_toFinset.mp ha))).1
  have b : [i,j,k,l,m,o].toFinset.card ≤ 5 := by
    apply lim _ s
    intro a ha
    rw [List.mem_toFinset] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with e|e|e|e|e|e <;> subst a
    · exact cols.1
    · exact cols.2.1
    · exact cols.2.2.1
    · exact cols.2.2.2.1
    · exact cols.2.2.2.2.1
    · exact cols.2.2.2.2.2
  rw [List.toFinset_card_of_nodup n] at b
  exact (by decide : ¬ (6 : ℕ) ≤ 5) b

lemma color_final (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 18) {A U J H : Finset V} (l : Layers G A U J)
    (hc : H.card = 12) (he : twice G H = 72) {y : V}
    (hy : y ∈ H) (dy : inside G H y = 5)
    {a b c d e f r s t u : V}
    (nd : [a,b,c,d,e,f,r,s,t,u].Nodup)
    (lt : ∀ z ∈ [a,b,c,d,e,f,r,s,t,u], z ∈ H ∧ inside G H z = 6)
    (ef : G.Adj e f) (er : G.Adj e r) (es : G.Adj e s) (et : G.Adj e t)
    (fr : G.Adj f r) (fs : G.Adj f s) (ft : G.Adj f t)
    (be : G.Adj b e) (br : G.Adj b r) (df : G.Adj d f) (dr : G.Adj d r) (ds : G.Adj d s)
    (cd : G.Adj c d) (cr : G.Adj c r) (cs : G.Adj c s) (cu : G.Adj c u) (du : G.Adj d u)
    (ac : G.Adj a c) (as' : G.Adj a s) : False := by
  obtain ⟨C,rule⟩ := eighteen_color G h hn n l hc he hy dy
  have tri : ∀ x ∈ [a,b,c,d,e,f,r,s,t,u], ∀ z ∈ [a,b,c,d,e,f,r,s,t,u],
      ∀ w ∈ [a,b,c,d,e,f,r,s,t,u], G.Adj x z → G.Adj x w → G.Adj z w →
      (C x ≠ C z → C w = C x ∨ C w = C z) ∧
      ∀ S ⊆ H, (∀ p ∈ S, C p = C x ∨ C p = C z ∨ C p = C w) → S.card ≤ 5 := by
    intro x hx z hz w hw xz xw zw
    obtain ⟨p,_,q⟩ := rule x (lt x hx).1 z (lt z hz).1 w (lt w hw).1
      (lt x hx).2 (lt z hz).2 (lt w hw).2 xz xw zw
    exact ⟨fun ne => ((p.resolve_left ne).imp Eq.symm Eq.symm),q⟩
  have efr := tri e (by simp) f (by simp) r (by simp) ef er fr
  have efs := tri e (by simp) f (by simp) s (by simp) ef es fs
  have eft := tri e (by simp) f (by simp) t (by simp) ef et ft
  have erb := tri e (by simp) r (by simp) b (by simp) er be.symm br.symm
  have frd := tri f (by simp) r (by simp) d (by simp) fr df.symm dr.symm
  have cdr := tri c (by simp) d (by simp) r (by simp) cd cr dr
  have cds := tri c (by simp) d (by simp) s (by simp) cd cs ds
  have cdu := tri c (by simp) d (by simp) u (by simp) cd cu du
  have csa := tri c (by simp) s (by simp) a (by simp) cs ac.symm as'.symm
  have dsf := tri d (by simp) s (by simp) f (by simp) ds df fs.symm
  have dfr := tri d (by simp) f (by simp) r (by simp) df dr fr
  have dfs := tri d (by simp) f (by simp) s (by simp) df ds fs
  have ber := tri b (by simp) e (by simp) r (by simp) be br er
  have eqef : C e = C f := by
    by_contra ne
    have hr := efr.1 ne
    have hs := efs.1 ne
    have ht := eft.1 ne
    have fst : C e = C r := by
      by_contra diff
      have own := erb.1 diff
      apply color_six G nd lt efr.2 b e f r s t
      · repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      · exact ⟨own.imp_right Or.inr, .inl rfl, .inr (.inl rfl), .inr (.inr rfl), hs.imp_right Or.inl, ht.imp_right Or.inl⟩
    have snd : C f = C r := by
      by_contra diff
      have own := frd.1 diff
      apply color_six G nd lt efr.2 d e f r s t
      · repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      · exact ⟨.inr own, .inl rfl, .inr (.inl rfl), .inr (.inr rfl), hs.imp_right Or.inl, ht.imp_right Or.inl⟩
    exact ne (fst.trans snd.symm)
  have eqcd : C c = C d := by
    by_contra ne
    have hs := cds.1 ne
    have hr := cdr.1 ne
    have hu := cdu.1 ne
    have fst : C c = C s := by
      by_contra diff
      have own := csa.1 diff
      apply color_six G nd lt cds.2 a c d r s u
      · repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      · exact ⟨own.imp_right Or.inr, .inl rfl, .inr (.inl rfl), hr.imp_right Or.inl, .inr (.inr rfl), hu.imp_right Or.inl⟩
    have snd : C d = C s := by
      by_contra diff
      have own := dsf.1 diff
      apply color_six G nd lt cds.2 c d f r s u
      · repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
      · exact ⟨.inl rfl, .inr (.inl rfl), .inr own, hr.imp_right Or.inl, .inr (.inr rfl), hu.imp_right Or.inl⟩
    exact ne (fst.trans snd.symm)
  have same : C d = C f := by
    by_contra ne
    have hs := dfs.1 ne
    apply color_six G nd lt dfr.2 c d e f r s
    · repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
    · exact ⟨.inl eqcd, .inl rfl, .inr (.inl eqef), .inr (.inl rfl), .inr (.inr rfl), hs.imp_right Or.inl⟩
  apply color_six G nd lt ber.2 b c d e f r
  · repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · exact ⟨.inl rfl, .inr (.inl (eqcd.trans (same.trans eqef.symm))), .inr (.inl (same.trans eqef.symm)), .inr (.inl rfl), .inr (.inl eqef.symm), .inr (.inr rfl)⟩

set_option maxHeartbeats 5000000 in
lemma last_impossible (h : Eight G) (hn : ¬ ∃ part : V → Bool, IsInternal G part)
    (n : Fintype.card V = 18) {A U J : Finset V} (L : Layers G A U J)
    {r s t u z a b c d e f : V}
    (l : Labels G (roots G J) (J \ roots G J) r s t u z a b c d e f)
    (zc : G.Adj z c) (ze : G.Adj z e) (ac : G.Adj a c) : False := by
  have se := (common_both G h hn (by omega) L l zc ze).2
  obtain ⟨df,bd,opt⟩ := shape_last G l zc ze ac se
  obtain ⟨za,zb,cd,ef,oneac,oneae,onebc,onebe,onezc,oneze,onece⟩ := shape_rows G l
  have rn := l.rnd
  have bn := l.bnd
  simp at rn bn
  have ri : r ∈ roots G J := by rw [l.ro];simp
  have rj : r ∈ J := (mem_filter.mp ri).1
  have si : s ∈ roots G J := by rw [l.ro];simp
  have sj : s ∈ J := (mem_filter.mp si).1
  have ti : t ∈ roots G J := by rw [l.ro];simp
  have tj : t ∈ J := (mem_filter.mp ti).1
  have ui : u ∈ roots G J := by rw [l.ro];simp
  have uj : u ∈ J := (mem_filter.mp ui).1
  have zi : z ∈ J \ roots G J := by rw [l.bo];simp
  have zj : z ∈ J := (mem_sdiff.mp zi).1
  have ai : a ∈ J \ roots G J := by rw [l.bo];simp
  have aj : a ∈ J := (mem_sdiff.mp ai).1
  have bi : b ∈ J \ roots G J := by rw [l.bo];simp
  have bj : b ∈ J := (mem_sdiff.mp bi).1
  have ci : c ∈ J \ roots G J := by rw [l.bo];simp
  have cj : c ∈ J := (mem_sdiff.mp ci).1
  have di : d ∈ J \ roots G J := by rw [l.bo];simp
  have dj : d ∈ J := (mem_sdiff.mp di).1
  have ei : e ∈ J \ roots G J := by rw [l.bo];simp
  have ej : e ∈ J := (mem_sdiff.mp ei).1
  have fi : f ∈ J \ roots G J := by rw [l.bo];simp
  have fj : f ∈ J := (mem_sdiff.mp fi).1
  have h_rz : ¬ G.Adj r z := by have := l.rm _ zi;grind
  have h_sz : ¬ G.Adj s z := by have := l.sm _ zi;grind
  have h_tz : G.Adj t z := by have := l.tm _ zi;grind
  have h_uz : G.Adj u z := by have := l.um _ zi;grind
  have h_ra : ¬ G.Adj r a := by have := l.rm _ ai;grind
  have h_sa : G.Adj s a := by have := l.sm _ ai;grind
  have h_ta : G.Adj t a := by have := l.tm _ ai;grind
  have h_ua : G.Adj u a := by have := l.um _ ai;grind
  have h_rb : G.Adj r b := by have := l.rm _ bi;grind
  have h_sb : ¬ G.Adj s b := by have := l.sm _ bi;grind
  have h_tb : G.Adj t b := by have := l.tm _ bi;grind
  have h_ub : G.Adj u b := by have := l.um _ bi;grind
  have h_rc : G.Adj r c := by have := l.rm _ ci;grind
  have h_sc : G.Adj s c := by have := l.sm _ ci;grind
  have h_tc : ¬ G.Adj t c := by have := l.tm _ ci;grind
  have h_uc : G.Adj u c := by have := l.um _ ci;grind
  have h_rd : G.Adj r d := by have := l.rm _ di;grind
  have h_sd : G.Adj s d := by have := l.sm _ di;grind
  have h_td : ¬ G.Adj t d := by have := l.tm _ di;grind
  have h_ud : G.Adj u d := by have := l.um _ di;grind
  have h_re : G.Adj r e := by have := l.rm _ ei;grind
  have h_se : G.Adj s e := by have := l.sm _ ei;grind
  have h_te : G.Adj t e := by have := l.tm _ ei;grind
  have h_ue : ¬ G.Adj u e := by have := l.um _ ei;grind
  have h_rf : G.Adj r f := by have := l.rm _ fi;grind
  have h_sf : G.Adj s f := by have := l.sm _ fi;grind
  have h_tf : G.Adj t f := by have := l.tm _ fi;grind
  have h_uf : ¬ G.Adj u f := by have := l.um _ fi;grind
  obtain ⟨H,y,m,hc,he,hy,dy,mi,jh,light,touch⟩ := buildH G h hn n L
  have sep : ∀ v ∈ J \ roots G J, ∀ w ∈ roots G J, v ≠ w :=
    fun _ vi _ wi eq => (mem_sdiff.mp vi).2 (eq.symm ▸ wi)
  have first := touch _ zj _ aj _ cj _ uj za zc h_uz.symm ac h_ua.symm h_uc.symm
  rcases opt with ⟨_,bf⟩|⟨_,be⟩
  · have next := touch _ bj _ dj _ fj _ rj bd bf h_rb.symm df h_rd.symm h_rf.symm
    have := sep _ mi _ ui
    clear touch sep jh light
    have mr := (mem_sdiff.mp mi).2
    have nmr : m ≠ r := fun e => mr (e.symm ▸ ri)
    grind
  have next := touch _ zj _ bj _ ej _ tj zb ze h_tz.symm be h_tb.symm h_te.symm
  clear touch
  have mz : m = z := by
    have := sep _ mi _ ui
    have := sep _ mi _ ti
    grind
  have nd : [a,b,c,d,e,f,r,s,t,u].Nodup := by
    simp [bn,rn,sep _ ai _ ri, sep _ ai _ si, sep _ ai _ ti, sep _ ai _ ui, sep _ bi _ ri, sep _ bi _ si, sep _ bi _ ti, sep _ bi _ ui, sep _ ci _ ri, sep _ ci _ si, sep _ ci _ ti, sep _ ci _ ui, sep _ di _ ri, sep _ di _ si, sep _ di _ ti, sep _ di _ ui, sep _ ei _ ri, sep _ ei _ si, sep _ ei _ ti, sep _ ei _ ui, sep _ fi _ ri, sep _ fi _ si, sep _ fi _ ti, sep _ fi _ ui]
  have lt : ∀ x ∈ [a,b,c,d,e,f,r,s,t,u], x ∈ H ∧ inside G H x = 6 := by
    intro x hx
    simp at hx
    have xj : x ∈ J := by grind
    exact ⟨jh xj,light _ xj (by grind)⟩
  exact color_final G h hn n L hc he hy dy nd lt ef h_re.symm h_se.symm h_te.symm
    h_rf.symm h_sf.symm h_tf.symm be h_rb.symm df h_rd.symm h_sd.symm
    cd h_rc.symm h_sc.symm h_uc.symm h_ud.symm ac h_sa.symm

lemma internal_eighteen (h : Eight G) (n : Fintype.card V = 18) :
    ∃ part : V → Bool, IsInternal G part := by
  by_contra hn
  obtain ⟨A,U,J,L⟩ := layers_of_no_internal G h hn (by omega)
  obtain ⟨_,_,je,_⟩ := eighteen_counts G h hn n L
  have jc : J.card = 11 := by have := L.order;have := L.second;omega
  obtain ⟨r,s,t,u,z,a,b,c',d',e',f',p⟩ := pick_labels G (four_seven G h hn (by omega) L jc je)
  obtain ⟨c,d,e,f,l,zc,ze⟩ := orient_both G p
  rcases (common_both G h hn (by omega) L l zc ze).1 with ac|bc
  · exact last_impossible G h hn n L l zc ze ac
  · exact last_impossible G h hn n L (swap_ab G l) zc ze bc

theorem degree_eight_order_eighteen (W : Type) [Finite W] (K : SimpleGraph W)
    (n : Nat.card W = 18)
    (h : ∀ x, Nat.card {y : W // K.Adj x y} = 8) :
    ∃ part : W → Bool, IsInternal K part := by
  let _ := Fintype.ofFinite W
  exact internal_eighteen K (eight_of_card K h)
    (by simpa only [Nat.card_eq_fintype_card] using n)

namespace Seventeen
end Seventeen

end
end OMA.S_ban_linial_internal_partitions_eight_regular

open OMA.S_ban_linial_internal_partitions_eight_regular
theorem OMA.solution : OMA.R_ban_linial_internal_partitions_eight_regular_R1_H1_R1.H1 := by
  intro V _ G p h
  rcases p with a|b
  · exact degree_eight_order_sixteen V G a h
  exact degree_eight_order_eighteen V G b h
